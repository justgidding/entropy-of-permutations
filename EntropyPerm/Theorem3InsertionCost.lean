import EntropyPerm.Statements

/-! # Entropy cost of a recoverable insertion position -/

open Finset Real

namespace EntropyPerm.Theorem3Proof

/-- Weight at unsigned rank distance i+1. -/
private noncomputable def distanceMass (M : ℝ) (i : ℕ) : ℝ := exp (-((i:ℝ)+1)/M)/M

private theorem sum_distanceMass_le_one (M : ℝ) (_hM : 0 < M) (n : ℕ) :
    ∑ i : Fin n, distanceMass M i.val ≤ 1 := by
  let g (i : ℕ) := exp (-(i:ℝ)/M)
  have hstep (i : ℕ) : distanceMass M i ≤ g i - g (i+1) := by
    have hid : exp (1/M) * g (i+1) = g i := by
      dsimp [g]
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/M)) (le_of_lt (exp_pos (-((i+1:ℕ):ℝ)/M)))
    change (1/M + 1)*g (i+1) ≤ exp (1/M)*g (i+1) at hh
    rw [hid] at hh
    have he : distanceMass M i = g (i+1)/M := by simp [distanceMass,g]
    rw [he, div_eq_mul_inv]
    simp only [one_div] at hh
    linarith
  rw [Fin.sum_univ_eq_sum_range]
  have hs := sum_le_sum (s := range n) (fun i _ => hstep i)
  rw [sum_range_sub' g] at hs
  exact hs.trans (by simp [g]; positivity)

/-- Real-valued pushforward law after forgetting the insertion position. -/
noncomputable def pushforwardLaw {X Y : Type*} [Fintype X] [DecidableEq Y]
    (p : X → ℝ) (c : X → Y) (y : Y) : ℝ :=
  ∑ x ∈ univ.filter (fun x => c x = y), p x

/-- A sign and a positive integer distance of mean at most M cost at most log 2 + 1 + log M in
entropy. Reconstruction need only be injective on words of positive mass. -/
theorem entropy_le_after_deletion {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {n : ℕ} (p : X → ℝ) (hp : IsLaw p) (c : X → Y) (sign : X → Bool) (i : X → Fin n)
    (hcode : Set.InjOn (fun x => (c x, sign x, i x)) {x | 0 < p x})
    {M : ℝ} (hM : 0 < M) (hmean : ∑ x, p x * (((i x).val : ℝ)+1) ≤ M) :
    entropy p ≤ entropy (pushforwardLaw p c) + log 2 + 1 + log M := by
  classical
  let s := univ.filter (fun x => 0 < p x)
  let w (z : Bool × Fin n) := distanceMass M z.2.val / 2
  let v (x : X) := (sign x, i x)
  let m := pushforwardLaw p c
  have hpos (z) : 0 < w z := by dsimp [w,distanceMass]; positivity
  have hw : ∑ z, w z ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, Fintype.sum_bool, ← sum_div]
    linarith [sum_distanceMass_le_one M hM n]
  have support (x : X) (hx : x ∉ s) : p x = 0 := by
    apply le_antisymm _ (hp.1 x)
    simpa [s] using hx
  have sum_s (f : X → ℝ) (hf : ∀ x, p x = 0 → f x = 0) : ∑ x ∈ s, f x = ∑ x, f x :=
    sum_subset (subset_univ _) (fun x _ hx => hf x (support x hx))
  have mass (y : Y) : ∑ x ∈ s.filter (fun x => c x = y), p x = m y := by
    apply sum_subset
    · exact filter_subset_filter _ (subset_univ s)
    · intro x hx h
      apply support x
      simpa [(mem_filter.mp hx).2] using h
  have mf (x : X) : p x ≤ m (c x) :=
    single_le_sum (fun j _ => hp.1 j) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  have mn (y : Y) : 0 ≤ m y := sum_nonneg (fun x _ => hp.1 x)
  have bound (y : Y) : ∑ x ∈ s.filter (fun x => c x = y), w (v x) ≤ 1 := by
    refine le_trans (sum_le_sum_of_injOn (g := w) v ?_ (subset_univ _) (fun _ _ => le_rfl)
      (fun z _ _ => (hpos z).le)) hw
    intro a ha b hb hab
    have ha' := mem_filter.mp ha
    have hb' := mem_filter.mp hb
    apply hcode (show 0 < p a by simpa [s] using ha'.1) (show 0 < p b by simpa [s] using hb'.1)
    exact Prod.ext (ha'.2.trans hb'.2.symm) hab
  have hn : ∑ x ∈ s, m (c x)*w (v x) ≤ 1 := by
    rw [← sum_fiberwise s c]
    calc
      _ = ∑ y, m y * ∑ x ∈ s.filter (fun x => c x=y), w (v x) := by
        apply sum_congr rfl
        intro y _
        rw [mul_sum]
        exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
      _ ≤ ∑ y, m y := sum_le_sum (fun y _ => by simpa using mul_le_mul_of_nonneg_left (bound y) (mn y))
      _ = 1 := by simpa only [m, pushforwardLaw, sum_fiberwise] using hp.2
  have logm : ∑ x ∈ s, -(p x * log (m (c x))) = entropy m := by
    rw [← sum_fiberwise s c]
    apply sum_congr rfl
    intro y _
    calc
      _ = ∑ x ∈ s.filter (fun x => c x=y), -(p x * log (m y)) :=
        sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
      _ = Real.negMulLog (m y) := by rw [sum_neg_distrib, ← sum_mul, mass]; simp [negMulLog]
  have point (x : X) (hx : x ∈ s) :
      negMulLog (p x) ≤ m (c x)*w (v x) - p x + -(p x*log (m (c x))) +
        p x*(log 2 + log M) + p x*(((i x).val:ℝ)+1)/M := by
    have hpx : 0 < p x := by simpa [s] using hx
    have hm := hpx.trans_le (mf x)
    have hq := mul_pos hm (hpos (v x))
    have hh := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hq hpx)) hpx.le
    rw [Real.log_div hq.ne' hpx.ne', Real.log_mul hm.ne' (hpos _).ne'] at hh
    have hwlog : log (w (v x)) = -(((i x).val:ℝ)+1)/M - log M - log 2 := by
      dsimp [w,v,distanceMass]
      rw [Real.log_div (by positivity) (by norm_num), Real.log_div (exp_ne_zero _) hM.ne', Real.log_exp]
    simp only [hwlog, sub_mul, div_mul_cancel₀ _ hpx.ne', one_mul] at hh
    unfold negMulLog
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  have hh := sum_le_sum (s := s) (fun x hx => point x hx)
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, logm] at hh
  rw [sum_s _ (fun _ h => by rw [h, negMulLog_zero]),
      sum_s p (fun _ h => h), hp.2, one_mul,
      sum_s (fun x => p x*(((i x).val:ℝ)+1)) (fun _ h => by rw [h,zero_mul])] at hh
  have he : (∑ x, p x*(((i x).val:ℝ)+1))/M ≤ 1 := (div_le_iff₀ hM).2 (by simpa using hmean)
  change ∑ x, negMulLog (p x) ≤ entropy m + log 2 + 1 + log M
  linarith only [hh,he,hn]

end EntropyPerm.Theorem3Proof
