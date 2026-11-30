/-
Ungleichung (4) in der Fassung des Manuskripts: der Parameter `a_q ∈ (0, 1/2)` darf bei jeder
Einfügung neu gewählt werden. Folgt durch dieselbe Induktion wie `ungleichung4`, weil
`deletion_step` in jedem Schritt ein beliebiges `a` zulässt.
-/
import EntropiePerm.InequalityFour

open Finset

namespace EntropiePerm

/-- **Gleichung (4) von Seite 3 mit schrittabhängigem Parameter.** Für jedes `k ≥ 1`, jedes
Gesetz auf `S_k`, das jedes Referenzpaar höchstens mit Wahrscheinlichkeit `e` umkehrt, und jede
Wahl `a_q ∈ (0, 1/2)` für `q = 2, …, k` gilt `𝒟_k(X) ≥ ∑_{q=2}^{k} J_q(a_q, e)`.
An `e` wird nichts weiter vorausgesetzt. -/
theorem ungleichung4_var :
    ∀ (k : ℕ) (p : Word k → ℝ) (a : ℕ → ℝ) (e : ℝ), 1 ≤ k → IsLaw p →
      (∀ q ∈ Icc 2 k, 0 < a q ∧ a q < 1 / 2) → RefBiased e p →
        ∑ q ∈ Icc 2 k, J q (a q) e ≤ deficit p := by
  intro k
  induction k with
  | zero => intro p a e hk; omega
  | succ k ih =>
    intro p a e hk hp ha hb
    cases k with
    | zero =>
      have hp1 : p (1 : Word 1) = 1 := by simpa using hp.2
      simp [deficit, entropy, hp1]
    | succ n =>
      have hmem : n + 2 ∈ Icc 2 (n + 2) := by simp
      obtain ⟨v, hv, hvb, hs⟩ := deletion_step hp (ha (n + 2) hmem).1 (ha (n + 2) hmem).2 hb
      have hh := ih v a e (by omega) hv
        (fun q hq => ha q (by simp only [mem_Icc] at hq ⊢; omega)) hvb
      have hset : Icc 2 (n + 2) = insert (n + 2) (Icc 2 (n + 1)) := by
        ext m
        simp only [mem_Icc, mem_insert]
        omega
      change ∑ q ∈ Icc 2 (n + 2), J q (a q) e ≤ deficit p
      rw [hset, sum_insert (by simp)]
      linarith

/-- Die Fassung mit festem `a` als Spezialfall, ohne die Voraussetzungen `0 ≤ e < 1/2`. -/
theorem ungleichung4_fest (k : ℕ) (p : Word k → ℝ) (a e : ℝ) (hk : 1 ≤ k) (hp : IsLaw p)
    (ha : 0 < a) (ha' : a < 1 / 2) (hb : RefBiased e p) :
    ∑ q ∈ Icc 2 k, J q a e ≤ deficit p :=
  ungleichung4_var k p (fun _ => a) e hk hp (fun _ _ => ⟨ha, ha'⟩) hb

/-- Gleichung (5) mit dem Fehleranteil `e ∈ [0, 1]`, wie sie auch auf Seite 6 mit `e_*`
gebraucht wird. -/
theorem ungleichung5_allgemein (k : ℕ) (p : Word k → ℝ) (a e : ℝ) (hk : 1 ≤ k) (hp : IsLaw p)
    (ha : 0 < a) (ha' : a < 1 / 2) (he : 0 ≤ e) (he' : e ≤ 1) (hb : RefBiased e p) :
    (1 - 2 * e) * (1 - 2 * a) * Real.log (k.factorial : ℝ) -
        2 * (cConst a e - betaConst a e) * ((k : ℝ) - 1) ≤ deficit p :=
  le_trans (sum_J_ge a e ha (by linarith) he he' k hk) (ungleichung4_fest k p a e hk hp ha ha' hb)

#print axioms deletion_step
#print axioms ungleichung4_var
#print axioms ungleichung4_fest
#print axioms ungleichung5_allgemein

end EntropiePerm
