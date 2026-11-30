import EntropyPerm.Statements

/-!
# Local deletion and the uniform bound (10)

The induction takes a uniform one-step deletion estimate as its hypothesis. Later modules derive
it from a bound on the mean rank distance.
-/

open Finset

namespace EntropyPerm.Theorem3Proof

noncomputable def deletionCost (k : ℕ) : ℝ := 1 + Real.log (Real.log ((k : ℝ) + 2))

def RareOrientation {α : Type} [Fintype α] [PartialOrder α] {k : ℕ} (q : ℝ) (m : Fin k → α) : Prop :=
  ∀ i j : Fin k, i ≠ j → min (prMark m i j) (prMark m j i) ≤ q

/-- Remove the mark while keeping the type α and the law on its linear extensions fixed. -/
def omitMark {α : Type} {k : ℕ} (m : Fin (k+1) → α) (x : Fin (k+1)) : Fin k → α :=
  m ∘ x.succAbove

theorem rareOrientation_omitMark {α : Type} [Fintype α] [PartialOrder α] {k : ℕ} {q : ℝ}
    {m : Fin (k+1) → α} (h : RareOrientation q m) (x : Fin (k+1)) : RareOrientation q (omitMark m x) := by
  intro i j hij
  exact h _ _ (x.succAbove_right_injective.ne hij)

/-- Local estimate for each number of marks ≥ 2, with B independent of α, n and m. -/
def DeletionStep (q B : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (n : ℕ) (m : Fin (n+2) → α),
    Function.Injective m → RareOrientation q m → ∃ x : Fin (n+2),
      entropy (markLaw m) ≤ entropy (markLaw (omitMark m x)) + B * deletionCost (n+2)

private theorem deletionCost_one_nonneg : 0 ≤ deletionCost 1 := by
  have h : (1:ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have := Real.log_nonneg h
  norm_num [deletionCost] at *; linarith

private theorem deletionCost_mono {n k : ℕ} (hn : 1 ≤ n) (h : n ≤ k) : deletionCost n ≤ deletionCost k := by
  apply add_le_add_right
  apply Real.log_le_log (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.add_le_add_right h 2

private theorem single_mark_entropy_eq_zero {α : Type} [Fintype α] [PartialOrder α] (m : Fin 1 → α) :
    entropy (markLaw m) = 0 := by
  classical
  apply sum_eq_zero
  intro w _
  let w₀ : Fin 1 → Fin 1 → Bool := fun _ _ => false
  have hw (f : LinExt α) : markWord m f = w₀ := by
    funext i j
    have he := Subsingleton.elim i j
    simp [markWord,w₀,he]
  by_cases h : w = w₀
  · subst w
    simp only [markLaw, hw]
    by_cases hn : Fintype.card (LinExt α) = 0 <;> simp [hn]
  · simp [markLaw, hw, Ne.symm h]

/-- Inequality (10) under the hypotheses of Theorem 3 and the uniform local deletion estimate. -/
theorem bound10 (h : ∀ q : ℝ, 0 < q → q < Real.exp (-1) →
    ∃ B : ℝ, 0 ≤ B ∧ DeletionStep q B) : Theorem3 := by
  intro q hq hq'
  obtain ⟨B, hB, hstep⟩ := h q hq hq'
  refine ⟨B, ?_⟩
  intro α _ _ k m hk hm hb
  have H (n : ℕ) (v : Fin (n+1) → α) (hv : Function.Injective v) (hs : RareOrientation q v) :
      entropy (markLaw v) ≤ B * ((n+1 : ℕ) : ℝ) * deletionCost (n+1) := by
    induction n with
    | zero =>
      change entropy (markLaw (k := 1) v) ≤ B*(1:ℝ)*deletionCost 1
      rw [single_mark_entropy_eq_zero, mul_one]
      exact mul_nonneg hB deletionCost_one_nonneg
    | succ n ih =>
      obtain ⟨x,hx⟩ := hstep α n v hv hs
      have hr := ih (omitMark v x) (hv.comp x.succAbove_right_injective) (rareOrientation_omitMark hs x)
      have hm' := mul_le_mul_of_nonneg_left (deletionCost_mono (n := n+1) (k := n+2) (by omega) (by omega))
        (show 0 ≤ B * ((n+1:ℕ):ℝ) by positivity)
      change entropy (markLaw v) ≤ B * ((n+2:ℕ):ℝ) * deletionCost (n+2)
      push_cast at hr hm' ⊢
      linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact H n m hm hb

end EntropyPerm.Theorem3Proof
