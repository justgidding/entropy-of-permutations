/-
The triangle argument on page 6. If every majority probability is strictly greater than `2/3`,
the majority orientation has no directed triangle.
-/
import EntropyPerm.Statements

open Finset

namespace EntropyPerm

/-- Each word satisfies at most two of the three comparisons `i → j → l → i`, so their probabilities
sum to at most two. -/
theorem prBefore_cycle_le {k : ℕ} (p : Word k → ℝ) (hp : IsLaw p) (i j l : Fin k) :
    prBefore p i j + prBefore p j l + prBefore p l i ≤ 2 := by
  classical
  simp only [prBefore, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ σ ∈ (univ : Finset (Word k)),
      ((if σ i < σ j then p σ else 0) + (if σ j < σ l then p σ else 0) +
        (if σ l < σ i then p σ else 0)) ≤ 2 * p σ := by
    intro σ _
    have h0 := hp.1 σ
    by_cases h1 : σ i < σ j
    · by_cases h2 : σ j < σ l
      · have h3 : ¬ σ l < σ i := fun h => lt_irrefl _ (h1.trans (h2.trans h))
        simp only [h1, h2, h3, ite_true, ite_false]
        linarith
      · simp only [h1, h2, ite_true, ite_false]
        split_ifs <;> linarith
    · simp only [h1, ite_false]
      split_ifs <;> linarith
  calc _ ≤ ∑ σ : Word k, 2 * p σ := Finset.sum_le_sum hterm
    _ = 2 := by rw [← Finset.mul_sum, hp.2, mul_one]

/-- Three comparisons of probability strictly greater than `2/3` cannot form a directed triangle. -/
theorem no_directed_triangle {k : ℕ} (p : Word k → ℝ) (hp : IsLaw p) (i j l : Fin k)
    (h1 : 2 / 3 < prBefore p i j) (h2 : 2 / 3 < prBefore p j l) : prBefore p l i ≤ 2 / 3 := by
  have := prBefore_cycle_le p hp i j l
  linarith

end EntropyPerm
