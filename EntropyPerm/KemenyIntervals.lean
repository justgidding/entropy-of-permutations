import EntropyPerm.Lemma2
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Inequality (7): a single Kemeny reference order for every interval

A word `σ : Word k` maps each label `a` to its position. A reference order
`ρ : Equiv.Perm (Fin k)` maps each reference position `i` to the **label at that position**.
Thus `deviation p ρ i j` is the probability that label `ρ i` precedes label `ρ j` in the sampled
word, minus `1/2`. This is the signed deviation `b_ij` in Section 4.

Theorem `inequality7` chooses one reference order for each law. In that order every interval
satisfies `0 ≤ ∑_{lo ≤ i < j ≤ hi} (b_ij - 2 b_ij²)`. The quantifiers are `∃ ρ, ∀ lo hi`.
-/

open Finset

namespace EntropyPerm
namespace Kemeny

variable {k : ℕ}

/-! ## Definitions -/

/-- Signed deviation `b_ij` for the labels `ρ i` and `ρ j` at reference positions `i` and `j`. -/
noncomputable def deviation (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) (i j : Fin k) : ℝ :=
  prBefore p (ρ i) (ρ j) - 1 / 2

/-- Sum of the deviations of the pairs pointing forward in the reference order. -/
noncomputable def score (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, if i < j then deviation p ρ i j else 0

/-- A weighted Kemeny order maximizes the score over reference orders. -/
def IsKemeny (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) : Prop :=
  ∀ ρ' : Equiv.Perm (Fin k), score p ρ' ≤ score p ρ

/-- Left-hand side of (7) on the interval of reference positions from `lo` to `hi`. -/
noncomputable def intervalSum (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) (lo hi : Fin k) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k,
    if lo ≤ i ∧ i < j ∧ j ≤ hi then deviation p ρ i j - 2 * deviation p ρ i j ^ 2 else 0

/-- Both reference positions lie in the interval. -/
def bothInInterval (lo hi x y : Fin k) : Prop := (lo ≤ x ∧ x ≤ hi) ∧ (lo ≤ y ∧ y ≤ hi)

instance (lo hi x y : Fin k) : Decidable (bothInInterval lo hi x y) := by
  unfold bothInInterval; infer_instance

/-! ## Comparison probabilities -/

theorem prBefore_self (p : Word k → ℝ) (a : Fin k) : prBefore p a a = 0 := by
  simp [prBefore]

theorem prBefore_add (p : Word k → ℝ) (hp : IsLaw p) {a b : Fin k} (h : a ≠ b) :
    prBefore p a b + prBefore p b a = 1 := by
  classical
  unfold prBefore
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← hp.2]
  refine sum_congr rfl fun σ _ => ?_
  have hne : σ a ≠ σ b := σ.injective.ne h
  rcases lt_or_gt_of_ne hne with h1 | h1
  · simp [h1, not_lt_of_gt h1]
  · simp [h1, not_lt_of_gt h1]

/-- Swapping two distinct reference positions negates the deviation. -/
theorem deviation_swap (p : Word k → ℝ) (hp : IsLaw p) (ρ : Equiv.Perm (Fin k))
    {i j : Fin k} (h : i ≠ j) : deviation p ρ j i = -deviation p ρ i j := by
  have := prBefore_add p hp (ρ.injective.ne h)
  unfold deviation
  linarith

/-- The inversion probability `p_ij` from Lemma 2 equals `1/2 - b_ij`. -/
theorem reversal_probability_eq (p : Word k → ℝ) (hp : IsLaw p) (ρ : Equiv.Perm (Fin k))
    {i j : Fin k} (h : i ≠ j) : prBefore p (ρ j) (ρ i) = 1 / 2 - deviation p ρ i j := by
  have := prBefore_add p hp (ρ.injective.ne h)
  unfold deviation
  linarith

/-! ## Existence of a Kemeny order -/

theorem exists_kemeny (p : Word k → ℝ) : ∃ ρ : Equiv.Perm (Fin k), IsKemeny p ρ := by
  obtain ⟨ρ, -, h⟩ := Finset.exists_max_image (univ : Finset (Equiv.Perm (Fin k)))
    (score p) univ_nonempty
  exact ⟨ρ, fun ρ' => h ρ' (mem_univ _)⟩

/-! ## Reordering by an injective key -/

/-- After sorting the reference positions by an injective key `K`, the new score counts exactly the
pairs pointing forward according to `K`. -/
theorem score_sort (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) (K : Fin k → ℕ)
    (hK : Function.Injective K) :
    score p (ρ * Tuple.sort K) =
      ∑ x : Fin k, ∑ y : Fin k, if K x < K y then deviation p ρ x y else 0 := by
  have hs : StrictMono (K ∘ Tuple.sort K) :=
    (Tuple.monotone_sort K).strictMono_of_injective (hK.comp (Tuple.sort K).injective)
  have hlt : ∀ i j : Fin k, K (Tuple.sort K i) < K (Tuple.sort K j) ↔ i < j :=
    fun i j => hs.lt_iff_lt
  calc score p (ρ * Tuple.sort K)
      = ∑ i : Fin k, ∑ j : Fin k, if K (Tuple.sort K i) < K (Tuple.sort K j) then
          deviation p ρ (Tuple.sort K i) (Tuple.sort K j) else 0 := by
        unfold score
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [hlt, deviation, Equiv.Perm.mul_apply]
    _ = ∑ x : Fin k, ∑ j : Fin k, if K x < K (Tuple.sort K j) then
          deviation p ρ x (Tuple.sort K j) else 0 :=
        Equiv.sum_comp (Tuple.sort K) (fun x => ∑ j : Fin k,
          if K x < K (Tuple.sort K j) then deviation p ρ x (Tuple.sort K j) else 0)
    _ = _ := sum_congr rfl fun x _ =>
        Equiv.sum_comp (Tuple.sort K) (fun y => if K x < K y then deviation p ρ x y else 0)

theorem kemeny_sortKey {p : Word k → ℝ} {ρ : Equiv.Perm (Fin k)} (hρ : IsKemeny p ρ)
    (K : Fin k → ℕ) (hK : Function.Injective K) :
    (∑ x : Fin k, ∑ y : Fin k, if K x < K y then deviation p ρ x y else 0) ≤ score p ρ := by
  rw [← score_sort p ρ K hK]
  exact hρ _

/-- Sorting key for the word `σ`. Inside the interval, sort by the word position of the label.
Positions to the left and right keep their order. -/
def intervalSortKey (ρ : Equiv.Perm (Fin k)) (lo hi : Fin k) (σ : Word k) (x : Fin k) : ℕ :=
  if x.val < lo.val then x.val
  else if x.val ≤ hi.val then k + (σ (ρ x)).val
  else 2 * k + x.val

theorem intervalSortKey_injective (ρ : Equiv.Perm (Fin k)) (lo hi : Fin k) (σ : Word k) :
    Function.Injective (intervalSortKey ρ lo hi σ) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  have hsx := (σ (ρ x)).isLt
  have hsy := (σ (ρ y)).isLt
  unfold intervalSortKey at h
  split_ifs at h <;>
    first
    | exact Fin.ext (by omega)
    | exact ρ.injective (σ.injective (Fin.ext (by omega)))

/-- Two positions inside the interval are ordered as their labels appear in the word. All other
pairs retain their original reference order. -/
theorem intervalSortKey_lt (ρ : Equiv.Perm (Fin k)) (lo hi : Fin k) (σ : Word k) (x y : Fin k) :
    intervalSortKey ρ lo hi σ x < intervalSortKey ρ lo hi σ y ↔
      if bothInInterval lo hi x y then σ (ρ x) < σ (ρ y) else x < y := by
  have hx := x.isLt
  have hy := y.isLt
  have hsx := (σ (ρ x)).isLt
  have hsy := (σ (ρ y)).isLt
  unfold intervalSortKey bothInInterval
  simp only [Fin.lt_def, Fin.le_def]
  split_ifs <;> omega

/-! ## Symmetrizing a double sum -/

theorem sum_sym (G : Fin k → Fin k → ℝ) (h0 : ∀ x, G x x = 0) :
    ∑ x : Fin k, ∑ y : Fin k, G x y =
      ∑ x : Fin k, ∑ y : Fin k, if x < y then G x y + G y x else 0 := by
  have h : ∀ x y : Fin k,
      G x y = (if x < y then G x y else 0) + (if y < x then G x y else 0) := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst h
      simp [h0]
    · simp [h, not_lt_of_gt h]
  calc ∑ x : Fin k, ∑ y : Fin k, G x y
      = ∑ x : Fin k, ∑ y : Fin k,
          ((if x < y then G x y else 0) + (if y < x then G x y else 0)) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => h x y
    _ = (∑ x : Fin k, ∑ y : Fin k, if x < y then G x y else 0) +
          ∑ x : Fin k, ∑ y : Fin k, if y < x then G x y else 0 := by
        simp only [sum_add_distrib]
    _ = (∑ x : Fin k, ∑ y : Fin k, if x < y then G x y else 0) +
          ∑ x : Fin k, ∑ y : Fin k, if x < y then G y x else 0 := by
        congr 1
        exact sum_comm
    _ = _ := by
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        split_ifs <;> simp

/-! ## The interval inequality for every Kemeny order -/

/-- Every Kemeny order satisfies (7) on each of its intervals. -/
theorem interval_inequality (p : Word k → ℝ) (hp : IsLaw p) (ρ : Equiv.Perm (Fin k))
    (hρ : IsKemeny p ρ) (lo hi : Fin k) : 0 ≤ intervalSum p ρ lo hi := by
  classical
  -- Reordering the interval according to any word σ cannot increase the score.
  have h1 : ∀ σ : Word k,
      (∑ x : Fin k, ∑ y : Fin k, if bothInInterval lo hi x y then
          (if σ (ρ x) < σ (ρ y) then deviation p ρ x y else 0)
        else (if x < y then deviation p ρ x y else 0)) ≤ score p ρ := by
    intro σ
    have h := kemeny_sortKey hρ (intervalSortKey ρ lo hi σ) (intervalSortKey_injective ρ lo hi σ)
    refine le_of_eq_of_le (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_) h
    simp only [intervalSortKey_lt]
    by_cases hA : bothInInterval lo hi x y
    · simp only [ite_eq_left hA]
    · simp only [ite_eq_right hA]
  -- Average over an independent word σ drawn from the law.
  have h2 : (∑ x : Fin k, ∑ y : Fin k, if bothInInterval lo hi x y then
          prBefore p (ρ x) (ρ y) * deviation p ρ x y
        else (if x < y then deviation p ρ x y else 0)) ≤ score p ρ := by
    have hsum : (∑ σ : Word k, p σ * ∑ x : Fin k, ∑ y : Fin k, if bothInInterval lo hi x y then
          (if σ (ρ x) < σ (ρ y) then deviation p ρ x y else 0)
        else (if x < y then deviation p ρ x y else 0)) ≤ score p ρ := by
      calc _ ≤ ∑ σ : Word k, p σ * score p ρ :=
            sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h1 σ) (hp.1 σ)
        _ = score p ρ := by rw [← sum_mul, hp.2, one_mul]
    refine le_of_eq_of_le (Eq.symm ?_) hsum
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    by_cases hA : bothInInterval lo hi x y
    · simp only [ite_eq_left hA]
      rw [prBefore, sum_filter, sum_mul]
      refine sum_congr rfl fun σ _ => ?_
      split_ifs <;> simp
    · simp only [ite_eq_right hA]
      rw [← sum_mul, hp.2, one_mul]
  -- Inside the interval, the two orientations of each pair contribute 2 b² in total.
  have h3 : (∑ x : Fin k, ∑ y : Fin k, if bothInInterval lo hi x y then
          prBefore p (ρ x) (ρ y) * deviation p ρ x y else 0) =
      ∑ x : Fin k, ∑ y : Fin k, if x < y then
          (if bothInInterval lo hi x y then 2 * deviation p ρ x y ^ 2 else 0) else 0 := by
    rw [sum_sym _ (fun x => by simp [prBefore_self])]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : x < y
    · have hadd := prBefore_add p hp (ρ.injective.ne hxy.ne)
      by_cases hA : bothInInterval lo hi x y
      · have hA' : bothInInterval lo hi y x := ⟨hA.2, hA.1⟩
        simp only [ite_eq_left hxy, ite_eq_left hA, ite_eq_left hA', deviation]
        have hrev : prBefore p (ρ y) (ρ x) = 1 - prBefore p (ρ x) (ρ y) := by linarith
        rw [hrev]
        ring
      · have hA' : ¬bothInInterval lo hi y x := fun h => hA ⟨h.2, h.1⟩
        simp only [ite_eq_left hxy, ite_eq_right hA, ite_eq_right hA', add_zero]
    · simp only [ite_eq_right hxy]
  -- Combine the score bound and the two sums.
  have h4 : intervalSum p ρ lo hi =
      (score p ρ - ∑ x : Fin k, ∑ y : Fin k, if bothInInterval lo hi x y then
          prBefore p (ρ x) (ρ y) * deviation p ρ x y
        else (if x < y then deviation p ρ x y else 0)) +
      ((∑ x : Fin k, ∑ y : Fin k, if bothInInterval lo hi x y then
          prBefore p (ρ x) (ρ y) * deviation p ρ x y else 0) -
        ∑ x : Fin k, ∑ y : Fin k, if x < y then
          (if bothInInterval lo hi x y then 2 * deviation p ρ x y ^ 2 else 0) else 0) := by
    unfold intervalSum score
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : x < y
    · by_cases hA : bothInInterval lo hi x y
      · have hc : lo ≤ x ∧ x < y ∧ y ≤ hi := ⟨hA.1.1, hxy, hA.2.2⟩
        simp only [ite_eq_left hxy, ite_eq_left hA, ite_eq_left hc]
        ring
      · have hc : ¬(lo ≤ x ∧ x < y ∧ y ≤ hi) := fun h =>
          hA ⟨⟨h.1, h.2.1.le.trans h.2.2⟩, ⟨h.1.trans h.2.1.le, h.2.2⟩⟩
        simp only [ite_eq_left hxy, ite_eq_right hA, ite_eq_right hc]
        ring
    · have hc : ¬(lo ≤ x ∧ x < y ∧ y ≤ hi) := fun h => hxy h.2.1
      by_cases hA : bothInInterval lo hi x y
      · simp only [ite_eq_right hxy, ite_eq_left hA, ite_eq_right hc]
        ring
      · simp only [ite_eq_right hxy, ite_eq_right hA, ite_eq_right hc]
        ring
  rw [h4, h3, sub_self, add_zero]
  linarith

/-! ## The common reference order -/

/-- Inequality (7) in the notation of the paper. The same reference order works for all contiguous
intervals of its positions. -/
def Inequality7 : Prop :=
  ∀ (k : ℕ) (p : Word k → ℝ), IsLaw p →
    ∃ ρ : Equiv.Perm (Fin k), ∀ lo hi : Fin k,
      0 ≤ ∑ i : Fin k, ∑ j : Fin k,
        if lo ≤ i ∧ i < j ∧ j ≤ hi then
          (prBefore p (ρ i) (ρ j) - 1 / 2) - 2 * (prBefore p (ρ i) (ρ j) - 1 / 2) ^ 2
        else 0

theorem inequality7 : Inequality7 := by
  intro k p hp
  obtain ⟨ρ, hρ⟩ := exists_kemeny p
  exact ⟨ρ, fun lo hi => interval_inequality p hp ρ hρ lo hi⟩

/-- The reference order both maximizes the score and satisfies (7) on every interval. -/
theorem inequality7_kemeny (p : Word k → ℝ) (hp : IsLaw p) :
    ∃ ρ : Equiv.Perm (Fin k), IsKemeny p ρ ∧ ∀ lo hi : Fin k, 0 ≤ intervalSum p ρ lo hi := by
  obtain ⟨ρ, hρ⟩ := exists_kemeny p
  exact ⟨ρ, hρ, fun lo hi => interval_inequality p hp ρ hρ lo hi⟩

/-!
## Lemma 2 for an arbitrary reference order

The statement of `lemma2` uses the reference order `(0, …, k-1)`. Relabeling gives the same
bound for the reference order `ρ` used in (7).
-/

/-- The relabeled law assigns new label `i` to old label `ρ i`. -/
noncomputable def relabeledLaw (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) : Word k → ℝ :=
  fun σ => p (σ * ρ⁻¹)

theorem relabeledLaw_isLaw {p : Word k → ℝ} (hp : IsLaw p) (ρ : Equiv.Perm (Fin k)) :
    IsLaw (relabeledLaw p ρ) := by
  refine ⟨fun σ => hp.1 _, ?_⟩
  rw [← hp.2]
  exact Equiv.sum_comp (Equiv.mulRight ρ⁻¹) p

theorem entropy_relabeledLaw (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) :
    entropy (relabeledLaw p ρ) = entropy p :=
  Equiv.sum_comp (Equiv.mulRight ρ⁻¹) (fun σ => Real.negMulLog (p σ))

theorem prBefore_relabeledLaw (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) (i j : Fin k) :
    prBefore (relabeledLaw p ρ) i j = prBefore p (ρ i) (ρ j) := by
  classical
  unfold prBefore relabeledLaw
  rw [sum_filter, sum_filter]
  rw [← Equiv.sum_comp (Equiv.mulRight ρ)
    (fun σ : Word k => if σ i < σ j then p (σ * ρ⁻¹) else 0)]
  refine sum_congr rfl fun σ _ => ?_
  simp [Equiv.Perm.mul_apply]

/-- Lemma 2, equation (6), for the reference order `ρ`. The coefficient of `v_a` is the probability
that the label at the later position `j` precedes the label at the earlier position `i` in the
word. -/
theorem lemma2_for_reference (k : ℕ) (p : Word k → ℝ) (hp : IsLaw p) (ρ : Equiv.Perm (Fin k))
    (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) :
    entropy p ≤ ∑ i : Fin k, ∑ j : Fin k,
      if i < j then
        uWeight a (j.val - i.val) + prBefore p (ρ j) (ρ i) * vWeight a (j.val - i.val)
      else 0 := by
  have h := lemma2 k (relabeledLaw p ρ) (relabeledLaw_isLaw hp ρ) a ha ha'
  rw [entropy_relabeledLaw] at h
  simpa only [prBefore_relabeledLaw] using h

#print axioms inequality7
#print axioms inequality7_kemeny
#print axioms interval_inequality
#print axioms lemma2_for_reference

end Kemeny
end EntropyPerm
