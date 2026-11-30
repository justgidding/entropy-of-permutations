import EntropiePerm.L2Deletion
import EntropiePerm.L2Pairs

open Finset
namespace EntropiePerm
open DeleteName

/-- Lemma 2, equation (6). The law is arbitrary; each reference pair contributes
its own inversion probability. -/
theorem lemma2 (k : ℕ) (p : Word k → ℝ) (hp : IsLaw p) (a : ℝ)
    (ha : 0 < a) (ha' : a < 1 / 2) :
    entropy p ≤ ∑ i : Fin k, ∑ j : Fin k,
      if i < j then uGewicht a (j.val - i.val) + prBefore p j i * vGewicht a (j.val - i.val)
      else 0 := by
  classical
  revert p
  induction k with
  | zero =>
    intro p hp
    have h : p (1 : Word 0) = 1 := by simpa using hp.2
    simp [entropy, h]
  | succ k ih =>
    intro p hp
    cases k with
    | zero =>
      have h : p (1 : Word 1) = 1 := by simpa using hp.2
      simp [entropy, h]
    | succ n =>
      let v := shorter (marg (n+2) (rows p))
      have hv : IsLaw v := shorter_law (marg_law (by omega) (rows p)
        (fun r _ => row_law hp r))
      have hind : entropy v ≤ PairDeletion.pairCost v a := ih v hv
      have hdel := lemma2_deletion_step hp ha ha'
      change entropy p ≤ PairDeletion.pairCost p a
      rw [← PairDeletion.pair_budget p a ha (by linarith)]
      exact hdel.trans (add_le_add hind le_rfl)

#print axioms lemma2

end EntropiePerm
