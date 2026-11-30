import EntropyPerm.DistanceWeights

/-!
# The finite entropy bound for Theorem 2

The logarithmic term in `vWeight` has nonnegative, nonincreasing successive drops. The
recurrence for its weighted average transfers both properties to the distance weight. Inequality
(8) then supplies the probabilistic bound with a single Kemeny reference order.
-/

namespace EntropyPerm
open Finset

private noncomputable def logKernel (a x : ℝ) : ℝ :=
  Real.log ((x - a) / (x - 1 + a))

private lemma logKernel_difference (a x : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (hx : 1 ≤ x) :
    logKernel a x - logKernel a (x + 1) =
      Real.log (1 + (1 - 2 * a) / ((x - 1 + a) * (x + 1 - a))) := by
  have h₁ : 0 < x - a := by linarith
  have h₂ : 0 < x - 1 + a := by linarith
  have h₃ : 0 < x + 1 - a := by linarith
  have h₄ : 0 < x + 1 - 1 + a := by linarith
  unfold logKernel
  rw [← Real.log_div (div_pos h₁ h₂).ne' (div_pos h₃ h₄).ne']
  congr 1
  field_simp
  ring

private lemma logKernel_differences (a x : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (hx : 1 ≤ x) :
    0 ≤ logKernel a x - logKernel a (x + 1) ∧
    logKernel a (x + 1) - logKernel a (x + 2) ≤ logKernel a x - logKernel a (x + 1) := by
  have hc : 0 ≤ 1 - 2 * a := by linarith
  have hd : 0 < (x - 1 + a) * (x + 1 - a) := mul_pos (by linarith) (by linarith)
  have hd' : (x - 1 + a) * (x + 1 - a) ≤ (x + 1 - 1 + a) * (x + 1 + 1 - a) := by nlinarith
  rw [show x + 2 = x + 1 + 1 by ring, logKernel_difference a x ha ha' hx,
    logKernel_difference a (x + 1) ha ha' (by linarith)]
  constructor
  · exact Real.log_nonneg (by linarith [div_nonneg hc hd.le])
  · apply Real.log_le_log
    · have := div_nonneg hc (le_trans hd.le hd')
      linarith
    · exact add_le_add_right (div_le_div_of_nonneg_left hc hd hd') 1

/-- The distance weight is nonnegative. At distance zero it vanishes by definition. -/
theorem vWeight_nonneg (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (D : ℕ) :
    0 ≤ vWeight a D := by
  unfold vWeight
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro d hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  apply (le_div_iff₀ (by linarith : 0 < (d : ℝ) - 1 + a)).2
  linarith

/-- Recurrence for the rank-weighted average. -/
private lemma weight_step (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 2) * vWeight a (n + 1) =
      (n : ℝ) * vWeight a n + 2 * logKernel a ((n : ℝ) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold vWeight logKernel
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  push_cast
  field_simp
  ring

private lemma weight_gaps (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 3) * (vWeight a (n + 1) - vWeight a (n + 2)) =
      (n : ℝ) * (vWeight a n - vWeight a (n + 1)) +
        2 * (logKernel a ((n : ℝ) + 1) - logKernel a ((n : ℝ) + 2)) := by
  have h := weight_step a (n + 1) (by omega)
  push_cast at h
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at h
  linarith [weight_step a n hn]

/-- The drop in the average is at least two thirds of the next drop in the kernel. This stronger
induction hypothesis closes the argument. -/
private lemma gap_dominates (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (n : ℕ) (hn : 1 ≤ n) :
    2 * (logKernel a ((n : ℝ) + 1) - logKernel a ((n : ℝ) + 2)) ≤
      3 * (vWeight a n - vWeight a (n + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := weight_step a 1 (by omega)
    have h₁ : vWeight a 1 = logKernel a 1 := by norm_num [vWeight, logKernel]
    have h₂ := (logKernel_differences a 1 ha ha' le_rfl).2
    norm_num at h h₂ ⊢
    linarith
  | succ n hn ih =>
    have h := weight_gaps a n hn
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hc := (logKernel_differences a ((n : ℝ) + 1) ha ha' (by linarith)).2
    have hm := mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr ih)
    have haux : 2 * (logKernel a ((n : ℝ) + 1) - logKernel a ((n : ℝ) + 2)) ≤
        3 * (vWeight a (n + 1) - vWeight a (n + 2)) := by
      apply le_of_mul_le_mul_left (a := (n : ℝ) + 3) _ (by linarith)
      nlinarith only [h, hm]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at hc ⊢
    exact le_trans (mul_le_mul_of_nonneg_left hc (by norm_num)) haux

theorem vWeight_nonincreasing (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (D : ℕ) (hD : 1 ≤ D) :
    vWeight a (D + 1) ≤ vWeight a D := by
  have hc := (logKernel_differences a ((D : ℝ) + 1) ha ha' (by linarith [Nat.cast_nonneg (α := ℝ) D])).1
  have h := gap_dominates a ha ha' D hD
  rw [show (D : ℝ) + 1 + 1 = D + 2 by ring] at hc
  linarith

theorem vWeight_convex (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (D : ℕ) (hD : 1 ≤ D) :
    vWeight a (D + 1) - vWeight a (D + 2) ≤ vWeight a D - vWeight a (D + 1) := by
  apply le_of_mul_le_mul_left (a := (D : ℝ) + 3) _ (by positivity)
  nlinarith only [weight_gaps a D hD, gap_dominates a ha ha' D hD]

private noncomputable def forwardSum {k : ℕ} (f : Fin k → Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

private lemma forwardSum_add {k : ℕ} (f g : Fin k → Fin k → ℝ) :
    forwardSum (fun i j => f i j + g i j) = forwardSum f + forwardSum g := by
  simp only [forwardSum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [h]

private lemma forwardSum_mul {k : ℕ} (c : ℝ) (f : Fin k → Fin k → ℝ) :
    forwardSum (fun i j => c * f i j) = c * forwardSum f := by
  simp only [forwardSum, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [h]

private lemma forwardSum_mono {k : ℕ} {f g : Fin k → Fin k → ℝ}
    (h : ∀ i j, i < j → f i j ≤ g i j) : forwardSum f ≤ forwardSum g := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hij : i < j <;> simp [hij, h i j]

private lemma sum_positions (k : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin k, f (i.val + 1) = ∑ i ∈ Icc 1 k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simpa only [Fin.val_castSucc, Fin.val_last] using congrArg (· + f (k + 1)) ih

private lemma forwardSum_by_distance (k : ℕ) (f : ℕ → ℝ) :
    forwardSum (fun i j : Fin k => f (j.val - i.val)) =
      ∑ i ∈ Icc 1 k, ∑ j ∈ Ioc i k, f (j - i) := by
  let g (i j : ℕ) : ℝ := if i < j then f (j - i) else 0
  have row (i : ℕ) (hi : 1 ≤ i) : ∑ j ∈ Icc 1 k, g i j = ∑ j ∈ Ioc i k, f (j - i) := by
    have hs : (Icc 1 k).filter (fun j => i < j) = Ioc i k := by
      ext j
      simp only [mem_filter, mem_Icc, mem_Ioc]
      omega
    simpa only [g, sum_filter] using congrArg (fun s : Finset ℕ => ∑ j ∈ s, f (j - i)) hs
  calc
    _ = ∑ i : Fin k, ∑ j : Fin k, g (i.val + 1) (j.val + 1) := by
      unfold forwardSum
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [g, Nat.add_lt_add_iff_right, Nat.add_sub_add_right, Fin.lt_def]
    _ = ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, g i j := by
      rw [← sum_positions k (fun i => ∑ j ∈ Icc 1 k, g i j)]
      exact sum_congr rfl fun i _ => sum_positions k (g (i.val + 1))
    _ = _ := sum_congr rfl fun i hi => row i (mem_Icc.mp hi).1

/-- The pair-sum entropy bound on page 6 with e* = 1/2 - 2δ². Choose the reference order from the
law before applying (8) to the weight. -/
theorem theorem2_pairSum (k : ℕ) (p : Word k → ℝ) (hp : IsLaw p)
    (δ a : ℝ) (hδ : 0 ≤ δ) (hb : PairBiased δ p) (ha : 0 < a) (ha' : a < 1 / 2) :
    entropy p ≤ pairSum k a (1 / 2 - 2 * δ ^ 2) := by
  obtain ⟨ρ, _, hρ⟩ := Kemeny.inequality8_manuscript p hp
  let b := Kemeny.deviation p ρ
  let v (i j : Fin k) := vWeight a (j.val - i.val)
  let u (i j : Fin k) := uWeight a (j.val - i.val)
  have h8 := hρ (vWeight a) (vWeight_nonneg a ha ha') (vWeight_nonincreasing a ha ha')
    (vWeight_convex a ha ha')
  change 2 * forwardSum (k := k) (fun i j => b i j ^ 2 * v i j) ≤
    forwardSum (k := k) (fun i j => b i j * v i j) at h8
  have hsq : δ ^ 2 * forwardSum v ≤ forwardSum (fun i j => b i j ^ 2 * v i j) := by
    rw [← forwardSum_mul]
    apply forwardSum_mono
    intro i j hij
    apply mul_le_mul_of_nonneg_right _ (vWeight_nonneg a ha ha' _)
    have hab : δ ≤ |b i j| := hb (ρ i) (ρ j) (ρ.injective.ne hij.ne)
    simpa only [sq_abs] using pow_le_pow_left₀ hδ hab 2
  have h6 : entropy p ≤ forwardSum (fun i j => u i j + (1 / 2 * v i j + (-1) * (b i j * v i j))) := by
    apply (Kemeny.lemma2_for_reference k p hp ρ a ha ha').trans
    apply forwardSum_mono
    intro i j hij
    rw [Kemeny.reversal_probability_eq p hp ρ hij.ne]
    dsimp [u, v, b]
    exact le_of_eq (by ring)
  rw [forwardSum_add, forwardSum_add, forwardSum_mul, forwardSum_mul] at h6
  have heq : pairSum k a (1 / 2 - 2 * δ ^ 2) =
      forwardSum u + (1 / 2 - 2 * δ ^ 2) * forwardSum v := by
    unfold pairSum
    rw [← forwardSum_by_distance k (fun D => uWeight a D + (1 / 2 - 2 * δ ^ 2) * vWeight a D)]
    exact (forwardSum_add u (fun i j => (1 / 2 - 2 * δ ^ 2) * v i j)).trans
      (congrArg (forwardSum u + ·) (forwardSum_mul (1 / 2 - 2 * δ ^ 2) v))
  rw [heq]
  linarith only [h6, h8, hsq]

/-- Inequality (5) with the quadratic error term from Theorem 2, for every k ≥ 1. -/
theorem theorem2_inequality5 (k : ℕ) (hk : 1 ≤ k) (p : Word k → ℝ) (hp : IsLaw p)
    (δ a : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hb : PairBiased δ p)
    (ha : 0 < a) (ha' : a < 1 / 2) :
    let e := 1 / 2 - 2 * δ ^ 2
    (1 - 2 * e) * (1 - 2 * a) * Real.log (k.factorial : ℝ) -
      2 * (cConst a e - betaConst a e) * ((k : ℝ) - 1) ≤ deficit p := by
  dsimp only
  apply inequality5_of_pairSum k hk p a _ ha (by linarith)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hδ') (add_nonneg hδ (by norm_num : (0:ℝ) ≤ 1 / 2))]
  · nlinarith [sq_nonneg δ]
  · exact theorem2_pairSum k p hp δ a hδ hb ha ha'

#print axioms vWeight_nonneg
#print axioms vWeight_nonincreasing
#print axioms vWeight_convex
#print axioms theorem2_pairSum
#print axioms theorem2_inequality5

end EntropyPerm
