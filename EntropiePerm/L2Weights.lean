import EntropiePerm.Summenidentitaet

open Finset

namespace EntropiePerm

/-- Die Rekursion für ein beliebiges lokales Paargewicht. Der erste Abstand
    wird separat behandelt, da die Darstellung des Gewichts bei null durch null teilt. -/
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

theorem uGewicht_rec (a : ℝ) (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) + 1) * uGewicht a D =
      ((D : ℝ) - 1) * uGewicht a (D - 1) +
        2 * Real.log ((D : ℝ) / ((D : ℝ) - a)) := by
  exact scaledWeight_rec (fun d => Real.log ((d : ℝ) / ((d : ℝ) - a))) D hD

theorem vGewicht_rec (a : ℝ) (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) + 1) * vGewicht a D =
      ((D : ℝ) - 1) * vGewicht a (D - 1) +
        2 * Real.log (((D : ℝ) - a) / ((D : ℝ) - 1 + a)) := by
  exact scaledWeight_rec (fun d => Real.log (((d : ℝ) - a) / ((d : ℝ) - 1 + a))) D hD

/-- Das Paargewicht mit seiner tatsächlichen Umkehrwahrscheinlichkeit.
    Diese Rekursion gilt für jeden reellen Koeffizienten, insbesondere für jede Paarwahrscheinlichkeit. -/
theorem paarGewicht_rec (a p : ℝ) (ha : 0 < a) (ha' : a < 1) (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) + 1) * (uGewicht a D + p * vGewicht a D) =
      ((D : ℝ) - 1) * (uGewicht a (D - 1) + p * vGewicht a (D - 1)) +
        2 * (-g a p D) := by
  linear_combination uGewicht_rec a D hD + p * vGewicht_rec a D hD +
    2 * log_paar_eq_neg_g a p ha ha' D hD

end EntropiePerm
