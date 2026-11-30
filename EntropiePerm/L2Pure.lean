import EntropiePerm.L2Weights
import Mathlib.Order.Interval.Finset.Fin

open Finset
namespace EntropiePerm

/-- Summing over all choices of a deleted name preserves the total cost of a fixed
pair. Its two endpoints pay the exact comparison cost; its interior names shorten
the distance by one. -/
theorem pairDeletion_fixed {N : ℕ} (i j : Fin N) (hij : i < j) (a e : ℝ)
    (ha : 0 < a) (ha' : a < 1) :
    (∑ x : Fin N,
      ((if i ≠ x ∧ j ≠ x then
        uGewicht a (j.val - i.val - (if i < x ∧ x < j then 1 else 0)) +
        e * vGewicht a (j.val - i.val - (if i < x ∧ x < j then 1 else 0))
       else 0) +
      ((if x = i then -g a e (j.val - i.val) else 0) +
       (if x = j then -g a e (j.val - i.val) else 0)))) =
    (N : ℝ) * (uGewicht a (j.val - i.val) + e * vGewicht a (j.val - i.val)) := by
  classical
  let D := j.val - i.val
  let W := fun d => uGewicht a d + e * vGewicht a d
  let C := -g a e D
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hr : ((D : ℝ) + 1) * W D = ((D : ℝ) - 1) * W (D - 1) + 2 * C :=
    paarGewicht_rec a e ha ha' D hD
  have hcard : ((Ioo i j).card : ℝ) = (D : ℝ) - 1 := by
    rw [Fin.card_Ioo, Nat.cast_sub hD]
    simp [D]
  have step (x : Fin N) :
      (if i ≠ x ∧ j ≠ x then W (D - (if i < x ∧ x < j then 1 else 0)) else 0) +
        ((if x = i then C else 0) + (if x = j then C else 0)) =
      W D + (if i < x ∧ x < j then W (D - 1) - W D else 0) +
        ((if x = i then C - W D else 0) + (if x = j then C - W D else 0)) := by
    by_cases hi : x = i
    · subst x
      simp [ne_of_lt hij]
    by_cases hj : x = j
    · subst x
      simp [ne_of_lt hij, ne_of_gt hij]
    by_cases h : i < x ∧ x < j <;> simp [hi, hj, Ne.symm hi, Ne.symm hj, h]
  have filt : univ.filter (fun x : Fin N => i < x ∧ x < j) = Ioo i j := by
    ext x
    simp
  have interior :
      (∑ x : Fin N, if i < x ∧ x < j then W (D-1) - W D else 0) =
      ((D : ℝ) - 1) * (W (D-1) - W D) := by
    rw [← sum_filter, filt, sum_const, nsmul_eq_mul, hcard]
  change (∑ x : Fin N,
    ((if i ≠ x ∧ j ≠ x then W (D - (if i < x ∧ x < j then 1 else 0)) else 0) +
    ((if x = i then C else 0) + (if x = j then C else 0)))) = (N : ℝ) * W D
  simp_rw [step]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, interior]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_add_distrib]
  simp
  dsimp [W] at hr ⊢
  linear_combination -hr

end EntropiePerm
