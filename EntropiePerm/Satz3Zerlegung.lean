import EntropiePerm.Statements

/-! # Die lokale Löschung und die uniforme Schranke (10)

Die offene geometrisch-kombinatorische Verbindung wird als Prädikat
formuliert. Das Induktionslemma hat dieses Prädikat als Hypothese.
-/

open Finset

namespace EntropiePerm.Satz3Beweis

noncomputable def kosten (k : ℕ) : ℝ := 1 + Real.log (Real.log ((k : ℝ) + 2))

def Selten {α : Type} [Fintype α] [PartialOrder α] {k : ℕ} (q : ℝ) (m : Fin k → α) : Prop :=
  ∀ i j : Fin k, i ≠ j → min (prMark m i j) (prMark m j i) ≤ q

/-- Entfernt nur die Markierung. Der Typ α und sein Erweiterungsgesetz bleiben fest. -/
def ohne {α : Type} {k : ℕ} (m : Fin (k+1) → α) (x : Fin (k+1)) : Fin k → α :=
  m ∘ x.succAbove

theorem selten_ohne {α : Type} [Fintype α] [PartialOrder α] {k : ℕ} {q : ℝ}
    {m : Fin (k+1) → α} (h : Selten q m) (x : Fin (k+1)) : Selten q (ohne m x) := by
  intro i j hij
  exact h _ _ (x.succAbove_right_injective.ne hij)

/-- Lokales Ziel für jede Markenzahl ≥ 2. B ist von α, n und m unabhängig. -/
def Einzelschritt (q B : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (n : ℕ) (m : Fin (n+2) → α),
    Function.Injective m → Selten q m → ∃ x : Fin (n+2),
      entropy (markLaw m) ≤ entropy (markLaw (ohne m x)) + B * kosten (n+2)

private theorem kosten_eins : 0 ≤ kosten 1 := by
  have h : (1:ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have := Real.log_nonneg h
  norm_num [kosten] at *; linarith

private theorem kosten_mono {n k : ℕ} (hn : 1 ≤ n) (h : n ≤ k) : kosten n ≤ kosten k := by
  apply add_le_add_right
  apply Real.log_le_log (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.add_le_add_right h 2

private theorem mark_eins {α : Type} [Fintype α] [PartialOrder α] (m : Fin 1 → α) :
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

/-- Gleichung (10) in genau der Reichweite von Statements.Satz3, unter der
einzigen zusätzlichen Annahme der uniformen lokalen Löschung. -/
theorem schranke10 (h : ∀ q : ℝ, 0 < q → q < Real.exp (-1) →
    ∃ B : ℝ, 0 ≤ B ∧ Einzelschritt q B) : Satz3 := by
  intro q hq hq'
  obtain ⟨B, hB, hstep⟩ := h q hq hq'
  refine ⟨B, ?_⟩
  intro α _ _ k m hk hm hb
  have H (n : ℕ) (v : Fin (n+1) → α) (hv : Function.Injective v) (hs : Selten q v) :
      entropy (markLaw v) ≤ B * ((n+1 : ℕ) : ℝ) * kosten (n+1) := by
    induction n with
    | zero =>
      change entropy (markLaw (k := 1) v) ≤ B*(1:ℝ)*kosten 1
      rw [mark_eins, mul_one]
      exact mul_nonneg hB kosten_eins
    | succ n ih =>
      obtain ⟨x,hx⟩ := hstep α n v hv hs
      have hr := ih (ohne v x) (hv.comp x.succAbove_right_injective) (selten_ohne hs x)
      have hm' := mul_le_mul_of_nonneg_left (kosten_mono (n := n+1) (k := n+2) (by omega) (by omega))
        (show 0 ≤ B * ((n+1:ℕ):ℝ) by positivity)
      change entropy (markLaw v) ≤ B * ((n+2:ℕ):ℝ) * kosten (n+2)
      push_cast at hr hm' ⊢
      linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact H n m hm hb

end EntropiePerm.Satz3Beweis
