import EntropiePerm.DeleteName
import EntropiePerm.EntropyStep

open Finset
namespace EntropiePerm
open DeleteName

/-- The contribution of deleting one endpoint, with the actual inversion probability. -/
noncomputable def deletedPairError {n : ℕ} (p : Word (n+2) → ℝ)
    (i : Fin (n+2)) (j : Fin (n+1)) : ℝ :=
  prBefore p (max i (i.succAbove j)) (min i (i.succAbove j))

private theorem row_error_eq {n : ℕ} (p : Word (n+2) → ℝ)
    (r : ℕ) (hr : r ∈ Icc 1 (n+2)) (j : ℕ) (hj : j ∈ Icc 1 (n+2-1)) :
    ∑ y ∈ univ.filter (fun y : Word (n+2) => bits y j ≠ decide (j < r)), rows p r y =
      deletedPairError p (idx (n+1) r) (idx n j) := by
  classical
  have hj' : j ∈ Icc 1 (n+1) := by simpa using hj
  let i := idx (n+1) r
  let t := idx n j
  have hi : i.val = r-1 := idx_val r hr
  have ht : t.val = j-1 := idx_val j hj'
  have h1 := (mem_Icc.mp hr).1
  have h2 := (mem_Icc.mp hj').1
  by_cases h : j < r
  · have hh : i.succAbove t < i := (Fin.succAbove_lt_iff_castSucc_lt ..).2 (by
        change t.val < i.val
        omega)
    have heq : univ.filter (fun y : Word (n+2) => bits y j ≠ decide (j < r)) =
        univ.filter (fun y : Word (n+2) => y 0 < y t.succ) := by
      ext y
      simp only [mem_filter, mem_univ, true_and]
      change (decide (y t.succ < y 0) ≠ decide (j < r)) ↔ y 0 < y t.succ
      have hne : y 0 ≠ y t.succ := y.injective.ne (Fin.succ_ne_zero _).symm
      rcases lt_or_gt_of_ne hne with hy | hy
      · simp [h, hy, not_lt_of_gt hy]
      · simp [h, hy, not_lt_of_gt hy]
    rw [heq]
    change prBefore (rows p r) 0 t.succ = prBefore p (max i (i.succAbove t)) (min i (i.succAbove t))
    rw [row_comparison, max_eq_left hh.le, min_eq_right hh.le]
    simp [names, i]
  · have hh : i < i.succAbove t := (Fin.lt_succAbove_iff_le_castSucc ..).2 (by
        change i.val ≤ t.val
        omega)
    have heq : univ.filter (fun y : Word (n+2) => bits y j ≠ decide (j < r)) =
        univ.filter (fun y : Word (n+2) => y t.succ < y 0) := by
      ext y
      simp [bits, h, t]
    rw [heq]
    change prBefore (rows p r) t.succ 0 = prBefore p (max i (i.succAbove t)) (min i (i.succAbove t))
    rw [row_comparison, max_eq_right hh.le, min_eq_left hh.le]
    simp [names, i]

private theorem information_with_errors {Y : Type*} [Fintype Y]
    (q : ℕ) (hq : 1 ≤ q) (a : ℝ) (ha : 0 < a) (ha' : a < 1/2)
    (K : ℕ → Y → ℝ) (hK : ∀ r ∈ Icc 1 q, IsLaw (K r))
    (D : Y → ℕ → Bool) (e : ℕ → ℕ → ℝ)
    (herr : ∀ r ∈ Icc 1 q, ∀ j ∈ Icc 1 (q-1),
      ∑ y ∈ univ.filter (fun y => D y j ≠ decide (j < r)), K r y ≤ e r j) :
    Real.log (q : ℝ) + (∑ r ∈ Icc 1 q, ∑ j ∈ Icc 1 (q-1), g a (e r j) (dist r j)) / q
      ≤ mutualInfo q K := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hjoint0 : ∀ r ∈ Icc 1 q, ∀ y, 0 ≤ joint q K r y := fun r hr y =>
    div_nonneg ((hK r hr).1 y) hqpos.le
  -- Schritt A: relative Entropie gegen die Ranggewichte, für jedes feste `y`
  have hA : ∀ y, ∑ r ∈ Icc 1 q,
      joint q K r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) ≤
        ∑ r ∈ Icc 1 q, joint q K r y * Real.log (K r y / marg q K y) := by
    intro y
    have hterm : ∀ r ∈ Icc 1 q,
        joint q K r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) +
          (joint q K r y - rankWeight q a (D y) r * marg q K y) ≤
            joint q K r y * Real.log (K r y / marg q K y) := by
      intro r hr
      have hm : K r y / (q : ℝ) ≤ marg q K y :=
        Finset.single_le_sum (f := fun r => joint q K r y) (fun i hi => hjoint0 i hi y) hr
      exact term_bound (q : ℝ) (K r y) (marg q K y) (rankWeight q a (D y) r) hqpos
        ((hK r hr).1 y) hm (rankWeight_pos q a ha (by linarith) (D y) r hr)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_rankWeight q hq a (D y), one_mul] at hsum
    have hz : ∑ r ∈ Icc 1 q, joint q K r y - marg q K y = 0 := by simp [marg]
    linarith
  have hB (r : ℕ) (hr : r ∈ Icc 1 q) :
      (Real.log (q : ℝ) + ∑ j ∈ Icc 1 (q-1), g a (e r j) (dist r j)) / (q : ℝ) ≤
      ∑ y, joint q K r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) := by
    have hE : ∑ j ∈ Icc 1 (q-1), g a (e r j) (dist r j) ≤
        ∑ y, K r y * Real.log (rankWeight q a (D y) r) := by
      calc _ ≤ ∑ j ∈ Icc 1 (q-1), ∑ y, K r y * Real.log (factor a (D y) r j) :=
              sum_le_sum fun j hj =>
                expected_log_factor a (e r j) ha ha' (K r) (hK r hr).2 D r j (herr r hr j hj)
           _ = _ := by
              rw [sum_comm]
              refine sum_congr rfl fun y _ => ?_
              rw [rankWeight_eq_prod_factor q a (D y) r hr, Real.log_prod
                (fun j _ => (factor_pos a ha (by linarith) (D y) r j).ne'), Finset.mul_sum]
    have hrew : ∑ y, joint q K r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) =
        (Real.log (q : ℝ) * ∑ y, K r y +
          ∑ y, K r y * Real.log (rankWeight q a (D y) r)) / (q : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [joint]
      ring
    rw [hrew, (hK r hr).2, mul_one]
    exact div_le_div_of_nonneg_right (by linarith) hqpos.le
  calc _ = ∑ r ∈ Icc 1 q,
         (Real.log (q : ℝ) + ∑ j ∈ Icc 1 (q-1), g a (e r j) (dist r j)) / q := by
            rw [← sum_div, sum_add_distrib]
            simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
            field_simp [hqpos.ne']
       _ ≤ _ := sum_le_sum hB
       _ = ∑ y, ∑ r ∈ Icc 1 q,
             joint q K r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) :=
             sum_comm
       _ ≤ ∑ y, ∑ r ∈ Icc 1 q, joint q K r y * Real.log (K r y / marg q K y) :=
             sum_le_sum fun y _ => hA y
       _ = mutualInfo q K := by rw [mutualInfo, sum_comm]

private theorem sum_ranks {n : ℕ} (f : ℕ → ℝ) :
    ∑ r ∈ Icc 1 (n+1), f r = ∑ i : Fin (n+1), f (i.val+1) := by
  classical
  refine sum_nbij' (fun r => idx n r) (fun i : Fin (n+1) => i.val+1) ?_ ?_ ?_ ?_ ?_
  · intro r hr; exact mem_univ _
  · intro i _; exact mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
  · intro r hr
    have hr0 := (mem_Icc.mp hr).1
    rw [idx_val r hr]
    omega
  · intro i _
    apply Fin.ext
    have hi : i.val+1 ∈ Icc 1 (n+1) := mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
    rw [idx_val _ hi]
    omega
  · intro r hr
    have hr0 := (mem_Icc.mp hr).1
    rw [idx_val r hr]
    congr 1
    omega

private theorem idx_succ {n : ℕ} (i : Fin (n+1)) : idx n (i.val+1) = i := by
  apply Fin.ext
  simp [idx, Nat.mod_eq_of_lt i.isLt]

private theorem dist_succAbove {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    dist (i.val+1) (j.val+1) = Nat.dist i.val (i.succAbove j).val := by
  by_cases h : j.castSucc < i
  · have hj : j.val < i.val := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [Fin.val_castSucc, dist, Nat.dist]
    split <;> omega
  · have h' : i ≤ j.castSucc := le_of_not_gt h
    have hj : i.val ≤ j.val := h'
    rw [Fin.succAbove_of_le_castSucc _ _ h']
    simp only [Fin.val_succ, dist, Nat.dist]
    split <;> omega

/-- Entropy lost under uniform deletion, resolved by the exact probability of each inverted pair. -/
theorem lemma2_deletion_step {n : ℕ} {p : Word (n+2) → ℝ} (hp : IsLaw p)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) :
    entropy p ≤ entropy (shorter (marg (n+2) (rows p))) +
      (∑ i : Fin (n+2), ∑ j : Fin (n+1),
        -g a (prBefore p (max i (i.succAbove j)) (min i (i.succAbove j)))
          (Nat.dist i.val (i.succAbove j).val)) / (n+2 : ℕ) := by
  classical
  let K := rows p
  let w := marg (n+2) K
  let E (r j : ℕ) := deletedPairError p (idx (n+1) r) (idx n j)
  have hK : ∀ r ∈ Icc 1 (n+2), IsLaw (K r) := fun r _ => row_law hp r
  have hw : IsLaw w := marg_law (by omega) K hK
  have hI := information_with_errors (n+2) (by omega) a ha ha' K hK bits E
    (fun r hr j hj => (row_error_eq p r hr j hj).le)
  rw [info_rows (by omega) K hK (entropy p) (fun r _ => row_entropy p r)] at hI
  have hE := entropy_forget (q := n+2) (by omega)
    (fun s b => w (Equiv.Perm.decomposeFin'Symm s b)) (fun _ _ => hw.1 _)
    ((split_sum w).trans hw.2)
  rw [split_sum (fun y => Real.negMulLog (w y))] at hE
  change entropy w ≤ entropy (shorter w) + Real.log (n+2 : ℕ) at hE
  have hind : (∑ r ∈ Icc 1 (n+2), ∑ j ∈ Icc 1 (n+2-1), g a (E r j) (dist r j)) =
      ∑ i : Fin (n+2), ∑ j : Fin (n+1),
        g a (deletedPairError p i j) (Nat.dist i.val (i.succAbove j).val) := by
    rw [sum_ranks]
    refine sum_congr rfl fun i _ => ?_
    rw [show n+2-1 = n+1 by omega, sum_ranks]
    refine sum_congr rfl fun j _ => ?_
    simp only [E, idx_succ, dist_succAbove]
  rw [hind] at hI
  change entropy p ≤ entropy (shorter w) + _
  simp only [sum_neg_distrib, neg_div]
  change Real.log (n+2 : ℕ) + _ ≤ entropy w - entropy p at hI
  unfold deletedPairError at hI
  linarith

end EntropiePerm

