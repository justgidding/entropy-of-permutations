/-
The finite sum identity on page 6:

`∑_{1 ≤ i < j ≤ k} [u_a(j - i) + e v_a(j - i)] = -∑_{q=2}^{k} (2/q) ∑_{s=0}^{q-1} T_s`.

The left side counts pairs and the right side counts insertions. The identity holds for every
real `e` and `0 < a < 1`. Given the pair-sum upper bound on entropy, the identity yields (5)
with the same `e` in its admissible range.
-/
import EntropyPerm.Statements

open Finset

namespace EntropyPerm

/-- `u_a(D) = 2/(D(D+1)) ∑_{d=1}^{D} d ln(d/(d - a))` (page 4). -/
noncomputable def uWeight (a : ℝ) (D : ℕ) : ℝ :=
  2 / ((D : ℝ) * ((D : ℝ) + 1)) *
    ∑ d ∈ Icc 1 D, (d : ℝ) * Real.log ((d : ℝ) / ((d : ℝ) - a))

/-- `v_a(D) = 2/(D(D+1)) ∑_{d=1}^{D} d ln((d - a)/(d - 1 + a))` (page 4). -/
noncomputable def vWeight (a : ℝ) (D : ℕ) : ℝ :=
  2 / ((D : ℝ) * ((D : ℝ) + 1)) *
    ∑ d ∈ Icc 1 D, (d : ℝ) * Real.log (((d : ℝ) - a) / ((d : ℝ) - 1 + a))

/-- Pair sum `∑_{1 ≤ i < j ≤ k} [u_a(j - i) + e v_a(j - i)]`. -/
noncomputable def pairSum (k : ℕ) (a e : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 k, ∑ j ∈ Ioc i k, (uWeight a (j - i) + e * vWeight a (j - i))

/-- Insertion sum `-∑_{q=2}^{k} (2/q) ∑_{s=0}^{q-1} T_s`, with `T_s` from Lemma 1. -/
noncomputable def insertionSum (k : ℕ) (a e : ℝ) : ℝ :=
  -∑ q ∈ Icc 2 k, 2 / (q : ℝ) * ∑ s ∈ range q, T a e s

/-- The pair contribution at denominator magnitude `d` is the negative of the corresponding term of
`T`. This accounts for the minus sign before `T_s`. -/
theorem log_pair_eq_neg_g (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (d : ℕ) (hd : 1 ≤ d) :
    Real.log ((d : ℝ) / ((d : ℝ) - a)) + e * Real.log (((d : ℝ) - a) / ((d : ℝ) - 1 + a)) =
      -g a e d := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h0 : (0 : ℝ) < (d : ℝ) := by linarith
  have h1 : (0 : ℝ) < (d : ℝ) - a := by linarith
  have h2 : (0 : ℝ) < (d : ℝ) - 1 + a := by linarith
  have e1 : 1 - a / (d : ℝ) = ((d : ℝ) - a) / (d : ℝ) := by field_simp
  have e2 : 1 - (1 - a) / (d : ℝ) = ((d : ℝ) - 1 + a) / (d : ℝ) := by
    field_simp
    ring
  simp only [g]
  rw [e1, e2, Real.log_div h0.ne' h1.ne', Real.log_div h1.ne' h2.ne', Real.log_div h1.ne' h0.ne',
    Real.log_div h2.ne' h0.ne']
  ring

/-- `u_a(D) + e v_a(D) = -(2/(D(D+1))) ∑_{d=1}^{D} d g(d)`. -/
theorem pairWeight_eq (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (D : ℕ) :
    uWeight a D + e * vWeight a D =
      -(2 / ((D : ℝ) * ((D : ℝ) + 1)) * ∑ d ∈ Icc 1 D, (d : ℝ) * g a e d) := by
  have key : (∑ d ∈ Icc 1 D, (d : ℝ) * Real.log ((d : ℝ) / ((d : ℝ) - a))) +
      e * ∑ d ∈ Icc 1 D, (d : ℝ) * Real.log (((d : ℝ) - a) / ((d : ℝ) - 1 + a)) =
      -∑ d ∈ Icc 1 D, (d : ℝ) * g a e d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h := log_pair_eq_neg_g a e ha ha' d (mem_Icc.mp hd).1
    linear_combination (d : ℝ) * h
  simp only [uWeight, vWeight]
  linear_combination (2 / ((D : ℝ) * ((D : ℝ) + 1))) * key

/-- Summation by parts: `∑_{d=1}^{m} d g(d) = m T_m - ∑_{s=0}^{m-1} T_s`. -/
theorem sum_mul_g (a e : ℝ) (m : ℕ) :
    ∑ d ∈ Icc 1 m, (d : ℝ) * g a e d = (m : ℝ) * T a e m - ∑ s ∈ range m, T a e s := by
  induction m with
  | zero => simp [T]
  | succ n ih =>
    have hT : T a e (n + 1) = T a e n + g a e (n + 1) := by
      simp only [T]
      exact Finset.sum_Icc_succ_top (by omega) _
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, hT]
    push_cast
    ring

/-- Increase in the pair sum from `n` to `n + 1` labels, expressed in terms of `T`. -/
theorem sum_pairWeight (a e : ℝ) (n : ℕ) :
    ∑ D ∈ Icc 1 n, 2 / ((D : ℝ) * ((D : ℝ) + 1)) * ∑ d ∈ Icc 1 D, (d : ℝ) * g a e d =
      2 / ((n : ℝ) + 1) * ∑ s ∈ range (n + 1), T a e s := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, sum_mul_g a e (n + 1),
      Finset.sum_range_succ (fun s => T a e s) (n + 1)]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    push_cast
    field_simp
    ring

/-- Adding one label adds exactly one pair at each distance `D = 1, …, k`. -/
theorem pairSum_succ (k : ℕ) (a e : ℝ) :
    pairSum (k + 1) a e =
      pairSum k a e + ∑ D ∈ Icc 1 k, (uWeight a D + e * vWeight a D) := by
  simp only [pairSum]
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hlast : ∑ j ∈ Ioc (k + 1) (k + 1),
      (uWeight a (j - (k + 1)) + e * vWeight a (j - (k + 1))) = 0 := by simp
  rw [hlast, add_zero]
  have hrow : ∀ i ∈ Icc 1 k,
      ∑ j ∈ Ioc i (k + 1), (uWeight a (j - i) + e * vWeight a (j - i)) =
        ∑ j ∈ Ioc i k, (uWeight a (j - i) + e * vWeight a (j - i)) +
          (uWeight a (k + 1 - i) + e * vWeight a (k + 1 - i)) := by
    intro i hi
    exact Finset.sum_Ioc_succ_top (mem_Icc.mp hi).2 _
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij' (fun i => k + 1 - i) (fun D => k + 1 - D) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  · intro D hD
    simp only [mem_Icc] at hD ⊢
    omega
  · intro i hi
    simp only [mem_Icc] at hi
    omega
  · intro D hD
    simp only [mem_Icc] at hD
    omega
  · intro i _
    rfl

/-- Grouping the pair sum by distance gives `k - D` pairs at distance `D`, here with `k = n + 1`. -/
theorem pairSum_by_distance (n : ℕ) (a e : ℝ) :
    pairSum (n + 1) a e =
      ∑ D ∈ Icc 1 n, ((n : ℝ) + 1 - (D : ℝ)) * (uWeight a D + e * vWeight a D) := by
  induction n with
  | zero => simp [pairSum]
  | succ n ih =>
    have hsplit : ∑ D ∈ Icc 1 n, ((n : ℝ) + 1 + 1 - (D : ℝ)) * (uWeight a D + e * vWeight a D) =
        ∑ D ∈ Icc 1 n, ((n : ℝ) + 1 - (D : ℝ)) * (uWeight a D + e * vWeight a D) +
          ∑ D ∈ Icc 1 n, (uWeight a D + e * vWeight a D) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun D _ => ?_
      ring
    rw [pairSum_succ, ih]
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
    push_cast
    rw [hsplit]
    ring

theorem insertionSum_succ (k : ℕ) (hk : 1 ≤ k) (a e : ℝ) :
    insertionSum (k + 1) a e =
      insertionSum k a e - 2 / ((k : ℝ) + 1) * ∑ s ∈ range (k + 1), T a e s := by
  simp only [insertionSum]
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  ring

/-- **Sum identity (page 6).** For any `k`, any real `e` and `0 < a < 1`,
`∑_{1 ≤ i < j ≤ k} [u_a(j-i) + e v_a(j-i)] = -∑_{q=2}^{k} (2/q) ∑_{s=0}^{q-1} T_s`. -/
theorem pairSum_eq_insertionSum (k : ℕ) (a e : ℝ) (ha : 0 < a) (ha' : a < 1) :
    pairSum k a e = insertionSum k a e := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [pairSum, insertionSum]
  · induction k, (hk : 1 ≤ k) using Nat.le_induction with
    | base => simp [pairSum, insertionSum]
    | succ n hn ih =>
      rw [pairSum_succ, insertionSum_succ n hn, ih,
        Finset.sum_congr rfl (fun D _ => pairWeight_eq a e ha ha' D), Finset.sum_neg_distrib,
        sum_pairWeight a e n]
      ring

/-- `∑_{q=2}^{k} ln q = ln(k!)`. -/
theorem sum_log_Icc_two (k : ℕ) :
    ∑ q ∈ Icc 2 k, Real.log (q : ℝ) = Real.log (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by positivity)]
      ring

/-- The sum of the `J_q` equals `ln(k!)` minus the pair sum. -/
theorem sum_J_eq (k : ℕ) (a e : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∑ q ∈ Icc 2 k, J q a e = Real.log (k.factorial : ℝ) - pairSum k a e := by
  rw [pairSum_eq_insertionSum k a e ha ha']
  simp only [J, insertionSum, Finset.sum_add_distrib, sum_log_Icc_two]
  ring

/-- **Deduction of (5) on page 6.** Suppose the entropy of a law on `S_k` is bounded by the pair sum
with error parameter `e ∈ [0, 1]`. Then (5) holds for this same `e`. For Theorem 2, take
`e = e_* = 1/2 - 2δ²`. The hypothesis `h` is the bound
`H(X) ≤ ∑_{i<j} [u_a(j-i) + e_* v_a(j-i)]` established in `EntropyPerm.Theorem2Finite`. -/
theorem inequality5_of_pairSum (k : ℕ) (hk : 1 ≤ k) (p : Word k → ℝ) (a e : ℝ)
    (ha : 0 < a) (ha' : a < 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (h : entropy p ≤ pairSum k a e) :
    (1 - 2 * e) * (1 - 2 * a) * Real.log (k.factorial : ℝ) -
        2 * (cConst a e - betaConst a e) * ((k : ℝ) - 1) ≤ deficit p := by
  have h1 := sum_J_ge a e ha ha' he he' k hk
  rw [sum_J_eq k a e ha ha'] at h1
  simp only [deficit]
  linarith

/-- Check at the smallest nontrivial size, `k = 2`: one pair at distance one. -/
example (a e : ℝ) :
    pairSum 2 a e = Real.log (1 / (1 - a)) + e * Real.log ((1 - a) / a) := by
  have h1 : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have h2 : Ioc 1 2 = ({2} : Finset ℕ) := by decide
  simp [pairSum, uWeight, vWeight, h1, h2]
  ring

#print axioms pairSum_eq_insertionSum
#print axioms pairSum_by_distance
#print axioms sum_J_eq
#print axioms inequality5_of_pairSum

end EntropyPerm
