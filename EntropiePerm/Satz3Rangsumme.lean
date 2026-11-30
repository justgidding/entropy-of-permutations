import EntropiePerm.Satz3Analysis

/-! # Zwischenereignisse und Summe über die Rangabstände -/

open MeasureTheory Set Real Finset

namespace EntropiePerm.Satz3Beweis

/-- Abhängige Differenzen sind erlaubt. Für jedes u>0 gilt dieselbe
Einzelschranke, bei jd ≤ 2ud bereits durch die triviale Wahrscheinlichkeit eins. -/
theorem zwischen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V W : Ω → ℝ) (E : Set Ω) (hE : E ⊆ {ω | |W ω| ≤ |V ω|})
    {d ν j κ lam u : ℝ} (hd : 0 < d) (hj : 0 < j) (hu : 0 < u) (hk : 0 ≤ κ)
    (hgap : j*d ≤ ν) (hV : P.real {ω | u*d < |V ω|} ≤ κ*exp (-lam*u))
    (hW : ∀ h : ℝ, 0 < h → h < ν → P.real {ω | |W ω| ≤ h} ≤ 2*h/(ν-h)) :
    P.real E ≤ κ*exp (-lam*u) + 4*u/j := by
  have he := mul_nonneg hk (exp_pos (-lam*u)).le
  by_cases h : 2*u < j
  · have hjd := mul_lt_mul_of_pos_right h hd
    have hud : 0 < u*d := mul_pos hu hd
    have huν : u*d < ν := by linarith
    have hsub : E ⊆ {ω | u*d < |V ω|} ∪ {ω | |W ω| ≤ u*d} := by
      intro ω hw
      rcases lt_or_ge (u*d) |V ω| with hh | hh
      · exact Or.inl hh
      · exact Or.inr ((hE hw).trans hh)
    have hfrac : 2*(u*d)/(ν-u*d) ≤ 4*u/j := by
      apply (div_le_div_iff₀ (sub_pos.mpr huν) hj).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hgap) hu.le, mul_nonneg (sub_nonneg.mpr hjd.le) hu.le]
    exact (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <|
      add_le_add hV ((hW _ hud huν).trans hfrac)
  · have h1 : P.real E ≤ 1 := by simp
    have h2 : 1 ≤ 4*u/j := (le_div_iff₀ hj).2 (by linarith [le_of_not_gt h])
    linarith

/-- Summation über Abstandsklassen mit höchstens zwei Namen pro Klasse.
Ein gemeinsames u = log(m+2)/λ genügt in allen Klassen. -/
theorem rangsumme {κ lam D : ℝ} (hk : 0 ≤ κ) (hl : 0 < lam) (m : ℕ) (hm : 2 ≤ m)
    (h : ∀ u : ℝ, 0 < u → D ≤ 1 + 2 * ∑ j ∈ Finset.Icc 1 m,
      (κ*exp (-lam*u) + 4*u/(j:ℝ))) :
    D ≤ (1+2*κ+16/lam)*(1+log ((m:ℝ)+2)^2) := by
  let L := log ((m:ℝ)+2)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hL : 1 ≤ L := (show 1 ≤ log 3 by linarith [log_three_gt_d9]).trans
    (log_le_log (by norm_num) (by linarith))
  have hL0 : 0 < L := by linarith
  have hlog : log (m:ℝ) ≤ L := log_le_log (by positivity) (by linarith)
  let u := L/lam
  have hexp : exp (-lam*u) = ((m:ℝ)+2)⁻¹ := by
    have h' : -lam*u = -L := by dsimp [u]; field_simp
    rw [h',exp_neg,exp_log (by positivity)]
  have hharm : (∑ j ∈ Finset.Icc 1 m, (j:ℝ)⁻¹) ≤ 1+L := by
    have hh := harmonic_le_one_add_log m
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
    linarith
  have hs := h u (div_pos hL0 hl)
  rw [hexp,sum_add_distrib,sum_const, Nat.card_Icc] at hs
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, div_eq_mul_inv, ← mul_sum] at hs
  have hsmall : (m:ℝ)*(κ*((m:ℝ)+2)⁻¹) ≤ κ := by
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hsum := mul_le_mul_of_nonneg_left hharm (show 0 ≤ 4*u by dsimp [u]; positivity)
  have hcost : 8*u*(1+L) ≤ 16/lam * L^2 := by
    dsimp [u]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) hL0.le]
  change D ≤ (1+2*κ+16/lam)*(1+L^2)
  nlinarith [mul_nonneg hk (sq_nonneg L), (show 0 ≤ 16/lam by positivity), sq_nonneg L]

end EntropiePerm.Satz3Beweis
