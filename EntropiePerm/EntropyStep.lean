import EntropiePerm.Statements

open Finset

namespace EntropiePerm

/-- Mutual information of the uniform choice of a row, when all rows have entropy h. -/
theorem info_rows {Y : Type*} [Fintype Y] {q : ℕ} (hq : 1 ≤ q)
    (K : ℕ → Y → ℝ) (hK : ∀ i ∈ Icc 1 q, IsLaw (K i))
    (h : ℝ) (he : ∀ i ∈ Icc 1 q, entropy (K i) = h) :
    mutualInfo q K = entropy (marg q K) - h := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : ∀ i ∈ Icc 1 q, ∀ y, 0 ≤ joint q K i y :=
    fun i hi y => div_nonneg ((hK i hi).1 y) hqpos.le
  have term (i : ℕ) (hi : i ∈ Icc 1 q) (y : Y) :
      joint q K i y * Real.log (K i y / marg q K y) =
        -(Real.negMulLog (K i y)) / q - joint q K i y * Real.log (marg q K y) := by
    rcases ((hK i hi).1 y).eq_or_lt with hz | hp
    · simp [joint, ← hz]
    · have hm := single_le_sum (f := fun j => joint q K j y) (fun j hj => hn j hj y) hi
      have hpos : 0 < marg q K y := lt_of_lt_of_le (div_pos hp hqpos) hm
      rw [Real.log_div hp.ne' hpos.ne']
      simp only [joint, Real.negMulLog_def]
      ring
  have hrows : ∑ i ∈ Icc 1 q, ∑ y, -(Real.negMulLog (K i y)) / q = -h := by
    simp only [← sum_div, sum_neg_distrib]
    change -(∑ i ∈ Icc 1 q, entropy (K i)) / q = -h
    rw [sum_congr rfl (fun i hi => by rw [he i hi])]
    simp
    field_simp
  have hcol : ∑ i ∈ Icc 1 q, ∑ y, joint q K i y * Real.log (marg q K y) =
      -entropy (marg q K) := by
    rw [sum_comm]
    simp only [← sum_mul, entropy]
    simp [marg, Real.negMulLog_def, ← sum_neg_distrib]
  unfold mutualInfo
  rw [sum_congr rfl (fun i hi => sum_congr rfl (fun y _ => term i hi y))]
  simp only [sum_sub_distrib]
  rw [hrows, hcol]
  ring

theorem marg_law {Y : Type*} [Fintype Y] {q : ℕ} (hq : 1 ≤ q)
    (K : ℕ → Y → ℝ) (hK : ∀ i ∈ Icc 1 q, IsLaw (K i)) : IsLaw (marg q K) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · intro y
    exact sum_nonneg (fun i hi => div_nonneg ((hK i hi).1 y) hqpos.le)
  · simp only [marg, joint]
    rw [sum_comm]
    simp only [← sum_div]
    rw [sum_congr rfl (fun i hi => by rw [(hK i hi).2])]
    simp [hqpos.ne']

/-- Removing one coordinate with q possible values costs at most log q of entropy. -/
theorem entropy_forget {q : ℕ} {Y : Type*} [Fintype Y] (hq : 0 < q)
    (w : Fin q → Y → ℝ) (hw : ∀ i y, 0 ≤ w i y)
    (ht : ∑ y, ∑ i, w i y = 1) :
    (∑ y, ∑ i, Real.negMulLog (w i y)) ≤
      entropy (fun y => ∑ i, w i y) + Real.log q := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have row (y : Y) : ∑ i, Real.negMulLog (w i y) ≤
      Real.negMulLog (∑ i, w i y) + (∑ i, w i y) * Real.log q := by
    set m := ∑ i, w i y with hm
    have hm0 : 0 ≤ m := sum_nonneg (fun i _ => hw i y)
    rcases hm0.eq_or_lt with hz | hmpos
    · have hzero (i : Fin q) : w i y = 0 :=
        le_antisymm ((single_le_sum (f := fun j => w j y) (fun j _ => hw j y) (mem_univ i)).trans hz.ge) (hw i y)
      simp [hzero, ← hz]
    · let r := m / (q : ℝ)
      have hr : 0 < r := div_pos hmpos hqpos
      have hterm (i : Fin q) : Real.negMulLog (w i y) ≤ r - w i y - w i y * Real.log r := by
        have hlin := mul_le_mul_of_nonneg_left
          (Real.negMulLog_le_one_sub_self (div_nonneg (hw i y) hr.le)) hr.le
        rcases (hw i y).eq_or_lt with hz | hpos
        · simp [← hz, hr.le]
        · simp only [Real.negMulLog_def] at hlin
          rw [Real.log_div hpos.ne' hr.ne'] at hlin
          have hc : r * (-(w i y / r) * (Real.log (w i y) - Real.log r)) =
              -(w i y) * (Real.log (w i y) - Real.log r) := by field_simp
          have hd : r * (1 - w i y / r) = r - w i y := by field_simp
          rw [hc, hd] at hlin
          change -(w i y) * Real.log (w i y) ≤ _
          linarith
      have hs := sum_le_sum (s := (univ : Finset (Fin q))) (fun i _ => hterm i)
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, ← hm] at hs
      have hqr : (q : ℝ) * r = m := by dsimp [r]; field_simp
      rw [hqr, sub_self, zero_sub, show Real.log r = Real.log m - Real.log q from
        Real.log_div hmpos.ne' hqpos.ne'] at hs
      calc _ ≤ _ := hs
           _ = _ := by change -(m * (Real.log m - Real.log q)) = -m * Real.log m + m * Real.log q; ring
  have hs := sum_le_sum (s := (univ : Finset Y)) (fun y _ => row y)
  rwa [sum_add_distrib, ← sum_mul, ht, one_mul] at hs

end EntropiePerm
