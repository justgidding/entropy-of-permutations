/-
Der Dreiecksschritt aus der Anwendung auf Seite 6: Liegt jede Mehrheit strikt über `2/3`,
enthält die Mehrheitsorientierung kein gerichtetes Dreieck.
-/
import EntropiePerm.Statements

open Finset

namespace EntropiePerm

/-- In jedem Wort sind höchstens zwei der drei Bögen `i → j → l → i` erfüllt. Die drei
Wahrscheinlichkeiten summieren sich daher zu höchstens zwei. -/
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

/-- Kein gerichtetes Dreieck, wenn alle drei Bögen Wahrscheinlichkeit strikt über `2/3` hätten. -/
theorem no_directed_triangle {k : ℕ} (p : Word k → ℝ) (hp : IsLaw p) (i j l : Fin k)
    (h1 : 2 / 3 < prBefore p i j) (h2 : 2 / 3 < prBefore p j l) : prBefore p l i ≤ 2 / 3 := by
  have := prBefore_cycle_le p hp i j l
  linarith

end EntropiePerm
