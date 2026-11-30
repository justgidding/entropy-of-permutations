import EntropiePerm.Satz3Vorzeichen

/-! # Kleine Kugeln aus einer Sekante der Überlebensfunktion -/

open Real MeasureTheory Set Filter
open scoped Topology

namespace EntropiePerm.Satz3Beweis

/-- Die übersetzte Schichtdarstellung kontrolliert den Mittelwert von unten. -/
private theorem mittel_unter_schwanz {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Ω → ℝ) (hi : Integrable W P) (s : ℝ) :
    (∫ ω, W ω ∂P)-s ≤ ∫ u in Ioi (0:ℝ), surv P W (s+u) := by
  let T (ω : Ω) := max (W ω-s) 0
  have ha : Integrable (fun ω => W ω-s) P := hi.sub (integrable_const s)
  have ht : Integrable T P := ha.pos_part
  calc
    _ = ∫ ω, W ω-s ∂P := by rw [integral_sub hi (integrable_const s), integral_const]; simp
    _ ≤ ∫ ω, T ω ∂P := integral_mono ha ht (fun _ => le_max_left _ _)
    _ = ∫ u in Ioi (0:ℝ), P.real {ω | u < T ω} :=
      ht.integral_eq_integral_meas_lt (.of_forall fun _ => le_max_right _ _)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      apply congrArg P.real
      ext ω
      change u < max (W ω-s) 0 ↔ s+u < W ω
      have h0 : 0 < u := hu
      simp [lt_max_iff, h0.not_gt, lt_sub_iff_add_lt, add_comm]

private theorem sekante_halboffen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Ω → ℝ) (hm : Measurable W) (hi : Integrable W P)
    (hc : LogForm (surv P W)) {h ν : ℝ} (hν : (∫ t, W t ∂P) = ν) (hh : 0 < h) (hhν : h < ν) :
    P.real {t | -h < W t ∧ W t ≤ h} ≤ 2*h/(ν-h) := by
  let S := surv P W
  have hmon : Antitone S := fun _ _ hab => measureReal_mono (fun _ ht => lt_of_le_of_lt hab ht)
  have hpos : 0 < S h := by
    by_contra! hzero
    have hz := (measureReal_eq_zero_iff (measure_ne_top P _)).mp (le_antisymm hzero measureReal_nonneg)
    have hae := measure_eq_zero_iff_ae_notMem.mp hz
    have hle : (∫ t, W t ∂P) ≤ ∫ _ : Ω, h ∂P :=
      integral_mono_ae hi (integrable_const _) (hae.mono fun _ ht => le_of_not_gt ht)
    simp [hν, hhν.not_ge] at hle
  have hleft := hmon (show -h ≤ h by linarith)
  have hmE : P.real {t | -h < W t ∧ W t ≤ h} = S (-h)-S h := by
    change _ = P.real {t | -h < W t} - P.real {t | h < W t}
    rw [← measureReal_sdiff (μ := P) (s₁ := {t | -h < W t}) (s₂ := {t | h < W t})
      (fun t ht => lt_trans (show -h < h by linarith) ht) (measurableSet_lt measurable_const hm)]
    congr 1; ext t; simp
  rw [hmE]
  rcases eq_or_lt_of_le hleft with he | hlt
  · rw [he,sub_self]; positivity
  have hp := hpos.trans hlt
  let r := (log (S (-h))-log (S h))/(2*h)
  have hr : 0 < r := div_pos (sub_pos.mpr (log_lt_log hpos hlt)) (by positivity)
  have hsec (u : ℝ) (hu : 0 < u) : S (h+u) ≤ S h*exp (-r*u) := by
    by_cases hz : 0 < S (h+u)
    · have hh' := hc.slope_anti_adjacent (x := -h) (y := h) (z := h+u) hp hz
          (by linarith) (by linarith)
      change (log (S (h+u))-log (S h))/(h+u-h) ≤ (log (S h)-log (S (-h)))/(h- -h) at hh'
      have ha : (log (S (h+u))-log (S h))/u ≤ -r := by
        rw [show h+u-h = u by ring, show h- -h = 2*h by ring] at hh'
        convert hh' using 1; dsimp [r]; ring
      have hb := (div_le_iff₀ hu).mp ha
      simpa only [exp_add,exp_log hpos,exp_log hz] using
        (exp_le_exp.mpr (show log (S (h+u)) ≤ log (S h)+(-r*u) by linarith))
    · exact (le_of_not_gt hz).trans (mul_pos hpos (exp_pos _)).le
  have hmean := mittel_unter_schwanz P W hi h
  rw [hν] at hmean
  have hI : IntegrableOn (fun u => S (h+u)) (Ioi (0:ℝ)) := by
    by_contra hn
    rw [integral_undef hn] at hmean
    linarith
  have htail : (∫ u in Ioi (0:ℝ), S (h+u)) ≤ ∫ u in Ioi (0:ℝ), S h*exp (-r*u) :=
    integral_mono_ae hI ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul (S h))
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => hsec u hu)
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hr)] at htail
  have hbound : (ν-h)*r ≤ S h := (le_div_iff₀ hr).mp <| hmean.trans <| by
    simpa [div_eq_mul_inv] using htail
  have hab := Real.log_le_sub_one_of_pos (div_pos hpos hp)
  rw [Real.log_div hpos.ne' hp.ne'] at hab
  have hlog : S (-h)-S h ≤ S (-h)*(log (S (-h))-log (S h)) := by
    have hm' := mul_le_mul_of_nonneg_right hab hp.le
    simp only [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hm'
    linarith
  have hr' : log (S (-h))-log (S h) = 2*h*r := by dsimp [r]; field_simp
  rw [hr'] at hlog
  have hle (x : ℝ) : S x ≤ 1 := by simp [S,surv]
  have hmass : S (-h)-S h ≤ 2*h*r := hlog.trans (mul_le_of_le_one_left (by positivity) (hle _))
  apply (le_div_iff₀ (sub_pos.mpr hhν)).mpr
  calc
    _ ≤ (2*h*r)*(ν-h) := mul_le_mul_of_nonneg_right hmass (sub_pos.mpr hhν).le
    _ = (2*h)*((ν-h)*r) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (hbound.trans (hle _))

/-- Sekantenargument für die geschlossene Kugel. Der Übergang von rechts
benötigt auch bei Massenpunkten an den Endpunkten keine Dichte. -/
theorem kleineKugeln_sekante {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Ω → ℝ) (hm : Measurable W) (hi : Integrable W P)
    (hc : LogForm (surv P W)) {h ν : ℝ} (hν : (∫ t, W t ∂P) = ν) (hh : 0 < h) (hhν : h < ν) :
    P.real {t | |W t| ≤ h} ≤ 2*h/(ν-h) := by
  have cont : ContinuousAt (fun x : ℝ => 2*x/(ν-x)) h := by fun_prop (disch := linarith)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi h)))
  filter_upwards [Ioo_mem_nhdsGT hhν] with x hx
  exact (measureReal_mono (show {t | |W t| ≤ h} ⊆ {t | -x < W t ∧ W t ≤ x} from
    fun t (ht : |W t| ≤ h) => ⟨by linarith [(abs_le.mp ht).1,hx.1], (abs_le.mp ht).2.trans hx.1.le⟩)).trans
    (sekante_halboffen P W hm hi hc hν (hh.trans hx.1) hx.2)

end EntropiePerm.Satz3Beweis
