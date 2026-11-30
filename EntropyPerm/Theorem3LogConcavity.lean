import EntropyPerm.Theorem3RankBound
import EntropyPerm.Theorem3Chambers
import EntropyPerm.Theorem3Secant

/-! # Theorem 3 from log-concavity of the two half-space probabilities -/

open Real MeasureTheory Set Filter

namespace EntropyPerm.Theorem3Proof

/-- The right secant slopes have a finite positive supremum if there is positive mass on the left
and a strict increase on the right. -/
private theorem exponential_support {F : ℝ → ℝ} (hc : LogForm F) (hm : Monotone F)
    (h0 : 0 < F 0) (hL : ∃ l < 0, 0 < F l) (hR : ∃ b > 0, F 0 < F b) :
    ∃ d > 0, ∀ s, F s ≤ F 0 * exp (d*s) := by
  obtain ⟨l,hl,hlF⟩ := hL
  obtain ⟨b,hb,hbF⟩ := hR
  let m (u : ℝ) := (log (F u)-log (F 0))/u
  let U := m '' Ioi (0:ℝ)
  have nonempty : U.Nonempty := ⟨m b,b,hb,rfl⟩
  have upper (x : ℝ) (hx : x < 0) (hp : 0 < F x) : (log (F 0)-log (F x))/(-x) ∈ upperBounds U := by
    rintro _ ⟨u,hu,rfl⟩
    have hpos : 0 < F u := h0.trans_le (hm (le_of_lt hu))
    simpa only [m, sub_zero,zero_sub] using hc.slope_anti_adjacent hp hpos hx hu
  have hbound : BddAbove U := ⟨_,upper l hl hlF⟩
  have hd : 0 < sSup U := lt_csSup_of_lt hbound (show m b ∈ U from ⟨b,hb,rfl⟩)
    (div_pos (sub_pos.mpr (log_lt_log h0 hbF)) hb)
  refine ⟨sSup U,hd, fun s => ?_⟩
  by_cases hs : 0 < F s
  · have H : log (F s) ≤ log (F 0)+sSup U*s := by
      rcases lt_trichotomy s 0 with hx | rfl | hx
      · have hh := (le_div_iff₀ (neg_pos.mpr hx)).mp (csSup_le nonempty (upper s hx hs))
        linarith
      · simp
      · have hh := (div_le_iff₀ hx).mp (le_csSup hbound (show m s ∈ U from ⟨s,hx,rfl⟩))
        linarith
    simpa only [exp_add,exp_log hs,exp_log h0] using exp_le_exp.mpr H
  · exact (le_of_not_gt hs).trans (mul_pos h0 (exp_pos _)).le

private theorem hasDerivAt_of_sandwich {F L U : ℝ → ℝ} {d : ℝ}
    (hL : HasDerivAt L d 0) (hU : HasDerivAt U d 0)
    (h0 : L 0 = F 0) (h0' : U 0 = F 0) (hl : ∀ s, L s ≤ F s) (hu : ∀ s, F s ≤ U s) :
    HasDerivAt F d 0 := by
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [hL.isLittleO.bound hc,hU.isLittleO.bound hc] with x hx hx'
  simp only [Real.norm_eq_abs, h0, h0', sub_zero, smul_eq_mul] at hx hx' ⊢
  rw [abs_le] at hx hx' ⊢
  constructor <;> linarith [hx.1,hx'.2,hl x,hu x]

/-- Two complementary exponential supports force differentiability, giving the derivative required
for the sign bound. -/
private theorem derivative_of_supports {F R : ℝ → ℝ} {a b : ℝ}
    (hc : ∀ s, F s + R (-s) = 1) (h0 : 0 < F 0) (ha : 0 < a)
    (hf : ∀ s, F s ≤ F 0 * exp (a*s)) (hr : ∀ s, R s ≤ R 0 * exp (b*s)) :
    ∃ d > 0, HasDerivAt F d 0 := by
  let U (s : ℝ) := F 0 * exp (a*s)
  let L (s : ℝ) := 1-R 0 * exp (b*(-s))
  have hu (s) : F s ≤ U s := hf s
  have hl (s) : L s ≤ F s := by dsimp [L]; linarith [hc s,hr (-s)]
  have hu0 : U 0 = F 0 := by simp [U]
  have hl0 : L 0 = F 0 := by have := hc 0; simp [L] at *; linarith
  have hu' : HasDerivAt U (F 0*a) 0 := by
    simpa [U,mul_comm] using (((hasDerivAt_id (0:ℝ)).const_mul a).exp.const_mul (F 0))
  have hl' : HasDerivAt L (R 0*b) 0 := by
    convert (((((hasDerivAt_id (0:ℝ)).neg.const_mul b).exp.const_mul (R 0)).const_sub 1)) using 1 <;> simp [L]
  have hmin : IsLocalMin (fun s => U s-L s) 0 := by
    apply Filter.Eventually.of_forall
    intro s
    change U 0-L 0 ≤ U s-L s
    rw [hu0,hl0]; linarith [hu s,hl s]
  have he := hmin.hasDerivAt_eq_zero (hu'.sub hl')
  have he' : R 0*b = F 0*a := by linarith
  exact ⟨_,mul_pos h0 ha,hasDerivAt_of_sandwich (he' ▸ hl') hu' hl0 hu0 hl hu⟩

/-- Absolute moments and expectations are taken with respect to the normalized volume of the full
polytope. -/
def CutLogConcavity : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (a b : α), a ≠ b →
    let P := polytopeMeasure α
    let V : (α → ℝ) → ℝ := fun t => t b-t a
    LogForm (strictCDF P V) ∧ LogForm (surv P V)

private theorem left_mass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (V : Ω → ℝ) (h : 0 < strictCDF P V 0) :
    ∃ l < 0, 0 < strictCDF P V l := by
  by_contra! hn
  have hall (r : ℚ) : ∀ᵐ t ∂P, (r:ℝ) < 0 → ¬ V t < r := by
    by_cases hr : (r:ℝ) < 0
    · have he : P {t | V t < r} = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).mp
        (le_antisymm (hn r hr) measureReal_nonneg)
      exact (measure_eq_zero_iff_ae_notMem.mp he).mono fun _ ht _ => ht
    · exact .of_forall fun _ hh => False.elim (hr hh)
  have hzero : P {t | V t < 0} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_all_iff.mpr hall] with t ht
    intro hv
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show V t < 0 from hv)
    exact ht r hr' hr
  simp [strictCDF, measureReal_def, hzero] at h

private theorem difference_cdf_at_two {α : Type} [Fintype α] [PartialOrder α] (a b : α) :
    strictCDF (polytopeMeasure α) (fun t => t b-t a) 2 = 1 := by
  let _ := (patternCoupling α).1
  calc
    _ = (polytopeMeasure α).real Set.univ := by
      apply measureReal_congr
      filter_upwards [mem_orderPolytope_ae α] with t ht
      have ha := (ht.1 a).1
      have hb := (ht.1 b).2
      change t b-t a < 2 ↔ True
      simp [show t b-t a < 2 by linarith]
    _ = _ := probReal_univ

theorem difference_derivative_of_cutLogConcavity {α : Type} [Fintype α] [PartialOrder α] (H : CutLogConcavity)
    (a b : α) (hab : a ≠ b) :
    let F := strictCDF (polytopeMeasure α) (fun t => t b-t a)
    0 < F 0 → F 0 < 1 → ∃ d > 0, HasDerivAt F d 0 := by
  let P := polytopeMeasure α
  let _ : IsProbabilityMeasure P := (patternCoupling α).1
  let F (a b : α) := strictCDF P (fun t => t b-t a)
  change 0 < F a b 0 → F a b 0 < 1 → _
  intro hp h1
  have comp (s : ℝ) : F a b s + F b a (-s) = 1 := by
    have he : F b a (-s) = P.real {t : α → ℝ | t b-t a < s}ᶜ := by
      apply measureReal_congr
      filter_upwards [ae_difference_ne a b hab s] with t ht
      change t a-t b < -s ↔ ¬ t b-t a < s
      rcases lt_or_gt_of_ne ht with h | h <;> constructor <;> intro hv <;> linarith
    have hm : Measurable (fun t : α → ℝ => t b-t a) := (measurable_pi_apply b).sub (measurable_pi_apply a)
    rw [he,probReal_compl_eq_one_sub (measurableSet_lt hm (measurable_const (a := s)))]
    change F a b s+(1-F a b s)=1
    ring
  have expSupport (i j : α) (hij : i ≠ j) (hp' : 0 < F i j 0) (h1' : F i j 0 < 1) :=
    exponential_support (H α i j hij).1
      (show Monotone (F i j) from fun _ _ hh => measureReal_mono fun _ ht => lt_of_lt_of_le ht hh)
      hp' (left_mass P _ hp') ⟨2,by norm_num, (difference_cdf_at_two i j) ▸ h1'⟩
  have hc := comp 0
  rw [neg_zero] at hc
  obtain ⟨a',ha',hf⟩ := expSupport a b hab hp h1
  obtain ⟨b',_,hr⟩ := expSupport b a hab.symm (by linarith) (by linarith)
  exact derivative_of_supports comp hp ha' hf hr

/-- Density-free reduction of Theorem 3 to log-concavity of the two half-space cut volumes. -/
theorem theorem3_of_cutLogConcavity (H : CutLogConcavity) : Theorem3 := by
  apply theorem3_of_rankDistanceBound
  intro q hq hq'
  apply rankDistanceBound_of_profile patternCoupling q hq hq'
  intro α _ _ a b hab
  let P := polytopeMeasure α
  let V (t : α → ℝ) := t b-t a
  let _ : IsProbabilityMeasure P := (patternCoupling α).1
  have hm : Measurable V := (measurable_pi_apply b).sub (measurable_pi_apply a)
  obtain ⟨hI,hN⟩ := difference_moments a b hab
  obtain ⟨hF,hS⟩ := H α a b hab
  refine ⟨hI, fun hr => ?_⟩
  have hminor := hr.trans_lt (hq'.trans (exp_lt_one_iff.mpr (by norm_num)))
  obtain ⟨hp,hM⟩ := sign_bound P V hm hI hN hq hq' hr hF (fun hx => difference_derivative_of_cutLogConcavity H a b hab hx hminor)
  change PairProfile P V |∫ t, V t ∂P| _
  rw [abs_of_pos hp]
  have hrev : LogForm (surv P (fun t => -V t)) := by simpa only [V, neg_sub] using (H α b a hab.symm).2
  exact ⟨hp, fun _ hu => tail_bound11 P V hm (momentFactor_pos hq hq') hp hI.abs hM hS hrev hu,
    fun _ hh hd => small_ball_bound_of_secant P V hm hI hS rfl hh hd⟩

end EntropyPerm.Theorem3Proof
