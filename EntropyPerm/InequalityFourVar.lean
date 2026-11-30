/-
Inequality (4) with a separate `a_q ∈ (0, 1/2)` at each insertion. The induction for
`inequality4` still applies because `deletion_step` accepts any admissible `a` at each step.
-/
import EntropyPerm.InequalityFour

open Finset

namespace EntropyPerm

/-- **Inequality (4) with a step-dependent parameter (page 3).** For `k ≥ 1`, suppose a law on `S_k`
reverses each reference pair with probability at most `e`. Any choice of `a_q ∈ (0, 1/2)` for
`q = 2, …, k` gives `𝒟_k(X) ≥ ∑_{q=2}^{k} J_q(a_q, e)`. No further restriction on `e` is needed. -/
theorem inequality4_varying :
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

/-- Taking `a` constant gives the fixed-parameter statement without imposing `0 ≤ e < 1/2`. -/
theorem inequality4_fixed (k : ℕ) (p : Word k → ℝ) (a e : ℝ) (hk : 1 ≤ k) (hp : IsLaw p)
    (ha : 0 < a) (ha' : a < 1 / 2) (hb : RefBiased e p) :
    ∑ q ∈ Icc 2 k, J q a e ≤ deficit p :=
  inequality4_varying k p (fun _ => a) e hk hp (fun _ _ => ⟨ha, ha'⟩) hb

/-- Inequality (5) for an error bound `e ∈ [0, 1]`. This includes the choice `e_*` on page 6. -/
theorem inequality5_general (k : ℕ) (p : Word k → ℝ) (a e : ℝ) (hk : 1 ≤ k) (hp : IsLaw p)
    (ha : 0 < a) (ha' : a < 1 / 2) (he : 0 ≤ e) (he' : e ≤ 1) (hb : RefBiased e p) :
    (1 - 2 * e) * (1 - 2 * a) * Real.log (k.factorial : ℝ) -
        2 * (cConst a e - betaConst a e) * ((k : ℝ) - 1) ≤ deficit p :=
  le_trans (sum_J_ge a e ha (by linarith) he he' k hk) (inequality4_fixed k p a e hk hp ha ha' hb)

#print axioms deletion_step
#print axioms inequality4_varying
#print axioms inequality4_fixed
#print axioms inequality5_general

end EntropyPerm
