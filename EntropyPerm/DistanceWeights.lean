import EntropyPerm.KemenyIntervals

/-!
# Inequality (8): from intervals to distance weights

Remove `l` positions on the left and `r` on the right to obtain a window. Its coefficient is the
mixed backward difference of the distance kernel. On either outer edge this becomes a first
difference, and at their common corner it is the value of the kernel itself. Telescoping twice
recovers the weight at the distance of each pair.
-/

namespace EntropyPerm

open Finset

private def boundaryDifference (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0
  | n + 1 => g (n + 1) - g n

private lemma sum_boundaryDifference (g : ℕ → ℝ) (n : ℕ) :
    ∑ u ∈ range (n + 1), boundaryDifference g u = g n := by
  induction n with
  | zero => simp [boundaryDifference]
  | succ n ih => rw [sum_range_succ, ih, boundaryDifference]; ring

private lemma sum_truncated_range (g : ℕ → ℝ) {n k : ℕ} (hn : n < k) :
    (∑ u ∈ range k, if u ≤ n then g u else 0) = ∑ u ∈ range (n + 1), g u := by
  rw [← sum_filter]
  have heq : (range k).filter (· ≤ n) = range (n + 1) := by
    ext u
    simp only [mem_filter, mem_range]
    omega
  rw [heq]

private def windowWeight (k : ℕ) (f : ℕ → ℝ) (l r : ℕ) : ℝ :=
  boundaryDifference (fun u => boundaryDifference (fun v => f (k - 1 - v - u)) r) l

private lemma windowWeight_nonneg {k l r : ℕ} (h : l + r + 1 < k) (f : ℕ → ℝ)
    (hpos : ∀ d, 0 ≤ f d)
    (hdecreasing : ∀ d, 1 ≤ d → f (d + 1) ≤ f d)
    (hconvex : ∀ d, 1 ≤ d → f (d + 1) - f (d + 2) ≤ f d - f (d + 1)) :
    0 ≤ windowWeight k f l r := by
  cases l with
  | zero =>
    cases r with
    | zero => exact hpos _
    | succ r =>
      simp only [windowWeight, boundaryDifference, Nat.sub_zero]
      have heq : k - 1 - r = (k - 1 - (r + 1)) + 1 := by omega
      rw [heq]
      exact sub_nonneg.mpr (hdecreasing _ (by omega))
  | succ l =>
    cases r with
    | zero =>
      simp only [windowWeight, boundaryDifference, Nat.sub_zero]
      have heq : k - 1 - l = (k - 1 - (l + 1)) + 1 := by omega
      rw [heq]
      exact sub_nonneg.mpr (hdecreasing _ (by omega))
    | succ r =>
      simp only [windowWeight, boundaryDifference]
      let d := k - 1 - (r + 1) - (l + 1)
      have h1 : k - 1 - r - (l + 1) = d + 1 := by dsimp [d]; omega
      have h2 : k - 1 - (r + 1) - l = d + 1 := by dsimp [d]; omega
      have h3 : k - 1 - r - l = d + 2 := by dsimp [d]; omega
      rw [h1, h2, h3]
      exact sub_nonneg.mpr (hconvex d (by dsimp [d]; omega))

private lemma recover_distance_weights (k : ℕ) (f : ℕ → ℝ) (i j : Fin k) :
    (∑ r ∈ range k, if r ≤ k - 1 - j.val then
      ∑ l ∈ range k, if l ≤ i.val then windowWeight k f l r else 0
      else 0) = f (j.val - i.val) := by
  rw [sum_truncated_range _ (by have := j.isLt; omega)]
  simp only [sum_truncated_range _ i.isLt, windowWeight, sum_boundaryDifference]
  congr 1
  have := j.isLt
  omega

/-- Finite interval decomposition for any nonnegative, discretely convex weight that is
nonincreasing from distance one onward. -/
theorem inequality8 (k : ℕ) (c : Fin k → Fin k → ℝ) (f : ℕ → ℝ)
    (hint : ∀ lo hi : Fin k, 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      if lo ≤ i ∧ i < j ∧ j ≤ hi then c i j else 0)
    (hpos : ∀ D, 0 ≤ f D)
    (hdecreasing : ∀ D, 1 ≤ D → f (D + 1) ≤ f D)
    (hconvex : ∀ D, 1 ≤ D → f (D + 1) - f (D + 2) ≤ f D - f (D + 1)) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, if i < j then c i j * f (j.val - i.val) else 0 := by
  let term (r l : ℕ) (i j : Fin k) : ℝ :=
    if l ≤ i.val ∧ i < j ∧ r ≤ k - 1 - j.val then c i j * windowWeight k f l r else 0
  have hwindow (r l : ℕ) (hr : r < k) (hl : l < k) :
      0 ≤ ∑ i, ∑ j, term r l i j := by
    by_cases h : l + r + 1 < k
    · let lo : Fin k := ⟨l, hl⟩
      let hi : Fin k := ⟨k - 1 - r, by omega⟩
      have eq : (∑ i, ∑ j, term r l i j) =
          (∑ i, ∑ j, if lo ≤ i ∧ i < j ∧ j ≤ hi then c i j else 0) *
          windowWeight k f l r := by
        simp only [sum_mul]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have hright : r ≤ k - 1 - j.val ↔ j ≤ hi := by
          change _ ↔ j.val ≤ k - 1 - r
          have := j.isLt
          omega
        change (if l ≤ i.val ∧ i < j ∧ r ≤ k - 1 - j.val then _ else _) = _
        have hcut : (l ≤ i.val ∧ i < j ∧ r ≤ k - 1 - j.val) ↔
            lo ≤ i ∧ i < j ∧ j ≤ hi :=
          and_congr Iff.rfl (and_congr Iff.rfl hright)
        by_cases hmem : lo ≤ i ∧ i < j ∧ j ≤ hi
        · simp [hcut.mpr hmem, hmem]
        · have hnot : ¬ (l ≤ i.val ∧ i < j ∧ r ≤ k - 1 - j.val) :=
            fun h' => hmem (hcut.mp h')
          simp only [hnot, hmem, ↓reduceIte, zero_mul]
      rw [eq]
      exact mul_nonneg (hint lo hi) (windowWeight_nonneg h f hpos hdecreasing hconvex)
    · have hempty (i j : Fin k) : ¬ (l ≤ i.val ∧ i < j ∧ r ≤ k - 1 - j.val) := by
        have := j.isLt
        simp only [Fin.lt_def]
        omega
      simp [term, hempty]
  have hpair (i j : Fin k) : (∑ r ∈ range k, ∑ l ∈ range k, term r l i j) =
      if i < j then c i j * f (j.val - i.val) else 0 := by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      rw [← recover_distance_weights k f i j, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r ≤ k - 1 - j.val
      · simp only [hr, ↓reduceIte, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        by_cases hl : l ≤ i.val <;> simp [term, hl, hij, hr]
      · simp [term, hr]
    · simp [term, hij]
  have hsum : 0 ≤ ∑ r ∈ range k, ∑ l ∈ range k, ∑ i, ∑ j, term r l i j :=
    sum_nonneg fun r hr => sum_nonneg fun l hl => hwindow r l (mem_range.mp hr) (mem_range.mp hl)
  calc
    0 ≤ ∑ r ∈ range k, ∑ l ∈ range k, ∑ i, ∑ j, term r l i j := hsum
    _ = ∑ r ∈ range k, ∑ i, ∑ j, ∑ l ∈ range k, term r l i j := by
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm (s := range k) (t := univ)]
      exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ j, ∑ r ∈ range k, ∑ l ∈ range k, term r l i j := by
      rw [sum_comm (s := range k) (t := univ)]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => hpair i j

namespace Kemeny

/-- A single Kemeny reference order gives (8) for every admissible distance weight. -/
theorem inequality8_kemeny {k : ℕ} (p : Word k → ℝ) (hp : IsLaw p) :
    ∃ ρ : Equiv.Perm (Fin k), IsKemeny p ρ ∧
      ∀ f : ℕ → ℝ, (∀ d, 0 ≤ f d) → (∀ d, 1 ≤ d → f (d + 1) ≤ f d) →
      (∀ d, 1 ≤ d → f (d + 1) - f (d + 2) ≤ f d - f (d + 1)) →
      0 ≤ ∑ i : Fin k, ∑ j : Fin k, if i < j then
        (deviation p ρ i j - 2 * deviation p ρ i j ^ 2) * f (j.val - i.val) else 0 := by
  obtain ⟨ρ, hρ⟩ := exists_kemeny p
  refine ⟨ρ, hρ, fun f hpos hdecreasing hconvex => ?_⟩
  exact inequality8 k _ f (interval_inequality p hp ρ hρ) hpos hdecreasing hconvex

/-- Inequality (8) with the two sums written separately, as in the paper. -/
theorem inequality8_manuscript {k : ℕ} (p : Word k → ℝ) (hp : IsLaw p) :
    ∃ ρ : Equiv.Perm (Fin k), IsKemeny p ρ ∧
      ∀ f : ℕ → ℝ, (∀ d, 0 ≤ f d) → (∀ d, 1 ≤ d → f (d + 1) ≤ f d) →
      (∀ d, 1 ≤ d → f (d + 1) - f (d + 2) ≤ f d - f (d + 1)) →
      2 * (∑ i : Fin k, ∑ j : Fin k, if i < j then
        deviation p ρ i j ^ 2 * f (j.val - i.val) else 0) ≤
          ∑ i : Fin k, ∑ j : Fin k, if i < j then
            deviation p ρ i j * f (j.val - i.val) else 0 := by
  obtain ⟨ρ, hρ, hf⟩ := inequality8_kemeny p hp
  refine ⟨ρ, hρ, fun f hpos hdecreasing hconvex => sub_nonneg.mp ?_⟩
  apply le_of_le_of_eq (hf f hpos hdecreasing hconvex)
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    ring
  · simp [hij]

end Kemeny

#print axioms inequality8
#print axioms Kemeny.inequality8_kemeny
#print axioms Kemeny.inequality8_manuscript

end EntropyPerm
