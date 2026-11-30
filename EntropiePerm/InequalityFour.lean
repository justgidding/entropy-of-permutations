import EntropiePerm.DeleteName
import EntropiePerm.EntropyStep

open Finset
namespace EntropiePerm
open DeleteName

/-- One deletion, with the name chosen uniformly in the reference order. -/
theorem deletion_step {n : ℕ} {p : Word (n+2) → ℝ} (hp : IsLaw p)
    {a e : ℝ} (ha : 0 < a) (ha' : a < 1/2) (hb : RefBiased e p) :
    ∃ v : Word (n+1) → ℝ, IsLaw v ∧ RefBiased e v ∧
      J (n+2) a e + deficit v ≤ deficit p := by
  classical
  let K := rows p
  let w := marg (n+2) K
  have hK : ∀ r ∈ Icc 1 (n+2), IsLaw (K r) := fun r _ => row_law hp r
  have hw : IsLaw w := marg_law (by omega) K hK
  refine ⟨shorter w, shorter_law hw, shorter_biased p hb, ?_⟩
  have hI := lemma1 (n+2) (by omega) a e ha ha' K
    (fun r hr => (hK r hr).1) (fun r hr => (hK r hr).2) bits (errors hb)
  rw [info_rows (by omega) K hK (entropy p) (fun r _ => row_entropy p r)] at hI
  change J (n+2) a e ≤ entropy w - entropy p at hI
  have hE := entropy_forget (q := n+2) (by omega)
    (fun s b => w (Equiv.Perm.decomposeFin'Symm s b)) (fun _ _ => hw.1 _)
    ((split_sum w).trans hw.2)
  rw [split_sum (fun y => Real.negMulLog (w y))] at hE
  change entropy w ≤ entropy (shorter w) + Real.log (n+2 : ℕ) at hE
  have hlog : Real.log ((n+2).factorial : ℝ) =
      Real.log (n+2 : ℕ) + Real.log ((n+1).factorial : ℝ) := by
    rw [Nat.factorial_succ (n+1), Nat.cast_mul, Real.log_mul]
    · positivity
    · positivity
  unfold deficit
  rw [hlog]
  linarith

/-- Manuscript (4), on the original permutation space. -/
theorem ungleichung4 : Ungleichung4 := by
  intro k
  induction k with
  | zero => intro p a e hk; omega
  | succ k ih =>
    intro p a e hk hp ha ha' he he' hb
    cases k with
    | zero =>
      have hp1 : p (1 : Word 1) = 1 := by simpa using hp.2
      simp [deficit, entropy, hp1]
    | succ n =>
      obtain ⟨v, hv, hvb, hs⟩ := deletion_step hp ha ha' hb
      have hh := ih v a e (by omega) hv ha ha' he he' hvb
      have hset : Icc 2 (n+2) = insert (n+2) (Icc 2 (n+1)) := by
        ext m
        simp only [mem_Icc, mem_insert]
        omega
      change ∑ q ∈ Icc 2 (n+2), J q a e ≤ deficit p
      rw [hset, sum_insert (by simp)]
      linarith

/-- Manuscript (5), now unconditional. -/
theorem ungleichung5 : Ungleichung5 := ungleichung5_of_ungleichung4 ungleichung4

#print axioms ungleichung4
#print axioms ungleichung5

end EntropiePerm
