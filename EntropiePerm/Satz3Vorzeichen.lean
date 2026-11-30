import EntropiePerm.Satz3Analysis

open Real Set MeasureTheory
open scoped Interval

namespace EntropiePerm.Satz3Beweis

/-- Die beiden integrierten Tangentenabschätzungen auf Seite 7. Als
Eingang dienen Integrale der Verteilungsfunktion (Schichtdarstellung). -/
theorem tangentenIntegrale {F : ℝ → ℝ} {ρ d : ℝ} (hc : LogForm F)
    (hF : F 0 = ρ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d)
    (hD : HasDerivAt F d 0) (hi : IntegrableOn F (Iic 0))
    (hj : IntervalIntegrable F volume 0 (log (1/ρ)/(d/ρ))) :
    let t := d/ρ
    let b := log (1/ρ)/t
    (∫ s in Iic (0:ℝ), F s) ≤ ρ/t ∧
      (log (1/ρ)-1+ρ)/t ≤ ∫ s in 0..b, 1-F s := by
  let t := d/ρ
  let b := log (1/ρ)/t
  have ht : 0 < t := div_pos hd hρ
  have hb : 0 ≤ b := div_nonneg (log_nonneg ((le_div_iff₀ hρ).2 (by simpa))) ht.le
  have hf (s : ℝ) : F s ≤ ρ*exp (t*s) := by
    simpa only [hF, sub_zero] using tangente hc (hF.symm ▸ hρ) hD s
  constructor
  · have h := integral_mono_ae hi ((integrableOn_exp_mul_Iic ht 0).const_mul ρ)
      (Filter.Eventually.of_forall hf)
    rw [integral_const_mul, integral_exp_mul_Iic ht] at h
    simpa [t, div_eq_mul_inv] using h
  · have hexp : IntervalIntegrable (fun s : ℝ => exp (t*s)) volume 0 b :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable ..
    have hu := intervalIntegral.integral_mono_on hb hj (hexp.const_mul ρ) (fun s _ => hf s)
    rw [intervalIntegral.integral_const_mul] at hu
    have hc' := intervalIntegral.mul_integral_comp_mul_left (f := exp) (a := 0) (b := b) t
    rw [integral_exp, mul_zero, Real.exp_zero, show t*b = log (1/ρ) by dsimp [b]; field_simp,
      Real.exp_log (by positivity)] at hc'
    change (log (1/ρ)-1+ρ)/t ≤ ∫ s in 0..b, 1-F s
    rw [intervalIntegral.integral_sub intervalIntegrable_const hj, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_one]
    have hprod := mul_le_mul_of_nonneg_left hu ht.le
    have heq : t * (ρ * ∫ s in 0..b, exp (t*s)) = 1-ρ := by
      calc _ = ρ * (t * ∫ s in 0..b, exp (t*s)) := by ring
           _ = _ := by rw [hc']; field_simp
    rw [heq] at hprod
    apply (div_le_iff₀ ht).2
    have htb : b*t = log (1/ρ) := div_mul_cancel₀ _ ht.ne'
    change log (1/ρ)-1+ρ ≤ (b-(∫ s in 0..b, F s))*t
    linarith only [htb,hprod]

/-- Vorzeichen und uniforme Kontrolle des Absolutmittels für ρ > 0.
N und P sind die Erwartungen des negativen bzw. positiven Teils. -/
theorem vorzeichenMoment {q ρ t N P : ℝ} (hq : 0 < q) (hq' : q < exp (-1))
    (hr : 0 < ρ) (hrq : ρ ≤ q) (ht : 0 < t) (hN : 0 ≤ N)
    (hn : N ≤ ρ/t) (hp : (log (1/ρ)-1+ρ)/t ≤ P) :
    0 < P-N ∧ P+N ≤ (1+2*q/(log (1/q)-1))*(P-N) := by
  have hqlog := Real.log_lt_log hq hq'
  rw [log_exp] at hqlog
  have hd : 0 < log (1/q)-1 := by rw [one_div,log_inv]; linarith
  have hlr : log (1/q) ≤ log (1/ρ) := by
    simp only [one_div,log_inv,neg_le_neg_iff]
    exact Real.log_le_log hr hrq
  have hn' := (le_div_iff₀ ht).1 hn
  have hp' := (div_le_iff₀ ht).1 hp
  have hlow : log (1/q)-1 ≤ (P-N)*t := by linarith
  have hm : 0 < P-N := pos_of_mul_pos_left (hd.trans_le hlow) ht.le
  refine ⟨hm, ?_⟩
  have hprod : N*(log (1/q)-1) ≤ q*(P-N) := by
    calc N*(log (1/q)-1) ≤ N*((P-N)*t) := mul_le_mul_of_nonneg_left hlow hN
         _ = (N*t)*(P-N) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (hn'.trans hrq) hm.le
  have hdiv : N ≤ (q*(P-N))/(log (1/q)-1) := (le_div_iff₀ hd).2 hprod
  simp only [div_eq_mul_inv] at hdiv ⊢
  linarith only [hdiv]

/-- Strikte Verteilungsfunktion, passend zum seltenen Ereignis V < 0. -/
noncomputable def verteilung {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Ω → ℝ) (s : ℝ) : ℝ := P.real {ω | V ω < s}

/-- Der Vorzeichenschritt für eine Zufallsvariable einschließlich ρ=0.
Die Nichtentartung wird nur benötigt, um bei ρ=0 ein strikt positives Mittel
zu folgern. Bei positiver seltener Masse genügt die reguläre CDF-Tangente. -/
theorem vorzeichen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (hm : Measurable V) (hi : Integrable V P) (hne : 0 < ∫ ω, |V ω| ∂P)
    {q : ℝ} (hq : 0 < q) (hq' : q < exp (-1)) (hrq : verteilung P V 0 ≤ q)
    (hc : LogForm (verteilung P V)) (hD : 0 < verteilung P V 0 →
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (verteilung P V) d 0) :
    0 < (∫ ω, V ω ∂P) ∧ (∫ ω, |V ω| ∂P) ≤ (1+2*q/(log (1/q)-1))*(∫ ω, V ω ∂P) := by
  let F := verteilung P V
  let ρ := F 0
  have hr : 0 ≤ ρ := measureReal_nonneg
  rcases hr.eq_or_lt with hz | hp
  · have hzero : P {ω | V ω < 0} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hz.symm
    have hpos := measure_eq_zero_iff_ae_notMem.mp hzero
    have he : (∫ ω, |V ω| ∂P) = ∫ ω, V ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hpos] with ω h
      exact abs_of_nonneg (le_of_not_gt h)
    have hqlog := log_lt_log hq hq'
    rw [log_exp] at hqlog
    have hd : 0 < log (1/q)-1 := by rw [one_div,log_inv]; linarith
    rw [he] at hne ⊢
    exact ⟨hne, by nlinarith [mul_nonneg (show 0 ≤ 2*q/(log (1/q)-1) by positivity) hne.le]⟩
  · obtain ⟨d,hd,hder⟩ := hD hp
    let t := d/ρ
    let b := log (1/ρ)/t
    have ht : 0 < t := div_pos hd hp
    have hr1 : ρ ≤ 1 := by simp [ρ,F,verteilung]
    have hb : 0 ≤ b := div_nonneg (log_nonneg ((le_div_iff₀ hp).2 (by simpa))) ht.le
    have hfmon : Monotone F := fun a b h => measureReal_mono (fun _ hv => lt_of_lt_of_le hv h)
    have hiF : IntegrableOn F (Iic 0) := by
      apply ((integrableOn_exp_mul_Iic ht 0).const_mul ρ).mono' hfmon.measurable.aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro s
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F s from measureReal_nonneg)]
      simpa only [sub_zero] using tangente hc hp hder s
    obtain ⟨hneg,hplus⟩ := tangentenIntegrale (F := F) hc rfl hp hr1 hd hder hiF
      (hfmon.intervalIntegrable ..)
    let N (ω : Ω) := max (-V ω) 0
    let A (ω : Ω) := max (V ω) 0
    have iN : Integrable N P := hi.neg_part
    have iA : Integrable A P := hi.pos_part
    have hn : (∫ ω, N ω ∂P) = ∫ s in Iic (0:ℝ), F s := by
      rw [iN.integral_eq_integral_meas_lt (Filter.Eventually.of_forall (fun _ => le_max_right _ _)),
        ← neg_zero (G := ℝ), ← integral_comp_neg_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      apply congrArg P.real
      ext ω
      change u < max (-V ω) 0 ↔ V ω < -u
      have hu' : 0 < u := hu
      rw [lt_max_iff]
      constructor
      · rintro (hh|hh) <;> linarith
      · intro hh; left; linarith
    let T (ω : Ω) := min (A ω) b
    have iT : Integrable T P := iA.inf (integrable_const b)
    have hpos : (∫ s in 0..b, 1-F s) ≤ ∫ ω, A ω ∂P := by
      apply le_trans _ (integral_mono iT iA (fun _ => min_le_left _ _))
      apply le_of_eq
      rw [intervalIntegral.integral_of_le hb,iT.integral_eq_integral_Ioc_meas_le
        (Filter.Eventually.of_forall (fun _ => le_min (le_max_right _ _) hb))
        (Filter.Eventually.of_forall (fun _ => min_le_right _ _))]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hcompl := probReal_compl_eq_one_sub (μ := P) (measurableSet_lt hm (measurable_const (a := u)))
      change 1-P.real {ω | V ω < u} = _
      rw [← hcompl]
      apply congrArg P.real
      ext ω
      change (¬ V ω < u) ↔ u ≤ min (max (V ω) 0) b
      simp [le_min_iff, le_max_iff, hu.1.not_ge, hu.2]
    have H := vorzeichenMoment hq hq' hp hrq ht (integral_nonneg (fun ω => le_max_right _ _))
      (hn.trans_le hneg) (hplus.trans hpos)
    have eV : (∫ ω, V ω ∂P) = (∫ ω, A ω ∂P) - ∫ ω, N ω ∂P := by
      rw [← integral_sub iA iN]
      apply integral_congr_ae (Filter.Eventually.of_forall (fun ω => by
        rcases le_total 0 (V ω) with hv | hv <;> simp [A,N,hv,neg_nonpos.mpr,neg_nonneg.mpr]))
    have eabs : (∫ ω, |V ω| ∂P) = (∫ ω, A ω ∂P) + ∫ ω, N ω ∂P := by
      rw [← integral_add iA iN]
      apply integral_congr_ae (Filter.Eventually.of_forall (fun ω => by
        rcases le_total 0 (V ω) with hv | hv
        · simp [A,N,abs_of_nonneg hv,hv]
        · simp [A,N,abs_of_nonpos hv,hv]))
    rwa [eV,eabs]

/-- Direkte Form der kleinen Kugel für die Wahrscheinlichkeit eines Ereignisses.
Der erste Moment der verschobenen Überlebensfunktion folgt hier aus der
Schichtdarstellung. Die verbleibenden Eingänge betreffen nur die Dichte. -/
theorem kleineKugeln_wahrscheinlichkeit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ) (hi : Integrable W P)
    {ν h : ℝ} (hν : (∫ ω, W ω ∂P) = ν) (hh : 0 < h) (hhν : h < ν)
    (f : ℝ → ℝ) (hc : LogForm (surv P W)) (hf : IntervalIntegrable f volume (-h) h)
    (hmass : P.real {ω | |W ω| ≤ h} = ∫ s in -h..h, f s)
    (hd : ∀ᵐ s ∂volume.restrict (Icc (-h) h), 0 < f s →
      0 < surv P W s ∧ HasDerivAt (surv P W) (-f s) s) :
    P.real {ω | |W ω| ≤ h} ≤ 2*h/(ν-h) := by
  have hmean (s : ℝ) : ν-s ≤ ∫ u in Ioi (0:ℝ), surv P W (s+u) := by
    let T (ω : Ω) := max (W ω-s) 0
    have ha : Integrable (fun ω => W ω-s) P := hi.sub (integrable_const s)
    have ht : Integrable T P := ha.pos_part
    calc
      ν-s = ∫ ω, W ω-s ∂P := by rw [integral_sub hi (integrable_const s), integral_const, hν]; simp
      _ ≤ ∫ ω, T ω ∂P := integral_mono ha ht (fun ω => le_max_left _ _)
      _ = ∫ u in Ioi (0:ℝ), P.real {ω | u < T ω} :=
        ht.integral_eq_integral_meas_lt (Filter.Eventually.of_forall (fun _ => le_max_right _ _))
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro u hu
        apply congrArg P.real
        ext ω
        change u < max (W ω-s) 0 ↔ s+u < W ω
        rw [lt_max_iff]
        have hu' : 0 < u := hu
        constructor
        · rintro (a|a) <;> linarith
        · intro a; left; linarith
  rw [hmass]
  apply kleineKugeln hh hhν hc (fun s => by
    simp [surv]) hf
    (fun s _ => hmean s) _ hd
  intro s hs
  by_contra hn
  have hz := integral_undef hn
  linarith [hmean s]

end EntropiePerm.Satz3Beweis
