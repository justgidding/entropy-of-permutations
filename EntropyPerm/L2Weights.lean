import EntropyPerm.PairSumIdentity

open Finset

namespace EntropyPerm

/-- The recurrence for an arbitrary local pair weight. Distance one is treated separately because
the formula for the weight has a zero denominator at distance zero. -/
private theorem scaledWeight_rec (c : ℕ → ℝ) (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) + 1) *
        (2 / ((D : ℝ) * ((D : ℝ) + 1)) *
          ∑ d ∈ Icc 1 D, (d : ℝ) * c d) =
      ((D : ℝ) - 1) *
        (2 / (((D - 1 : ℕ) : ℝ) * (((D - 1 : ℕ) : ℝ) + 1)) *
          ∑ d ∈ Icc 1 (D - 1), (d : ℝ) * c d) + 2 * c D := by
  cases D with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.cast_succ]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [hm0, hm1, hm2]

theorem uWeight_rec (a : ℝ) (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) + 1) * uWeight a D =
      ((D : ℝ) - 1) * uWeight a (D - 1) +
        2 * Real.log ((D : ℝ) / ((D : ℝ) - a)) := by
  exact scaledWeight_rec (fun d => Real.log ((d : ℝ) / ((d : ℝ) - a))) D hD

theorem vWeight_rec (a : ℝ) (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) + 1) * vWeight a D =
      ((D : ℝ) - 1) * vWeight a (D - 1) +
        2 * Real.log (((D : ℝ) - a) / ((D : ℝ) - 1 + a)) := by
  exact scaledWeight_rec (fun d => Real.log (((d : ℝ) - a) / ((d : ℝ) - 1 + a))) D hD

/-- The recurrence for a pair weight holds for any real coefficient, in particular for the actual
inversion probability. -/
theorem pairWeight_rec (a p : ℝ) (ha : 0 < a) (ha' : a < 1) (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) + 1) * (uWeight a D + p * vWeight a D) =
      ((D : ℝ) - 1) * (uWeight a (D - 1) + p * vWeight a (D - 1)) +
        2 * (-g a p D) := by
  linear_combination uWeight_rec a D hD + p * vWeight_rec a D hD +
    2 * log_pair_eq_neg_g a p ha ha' D hD

end EntropyPerm
