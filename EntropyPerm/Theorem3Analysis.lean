import Mathlib

/-!
# One-dimensional estimates for pages 7 and 8

Probabilities are real-valued. Concavity of log F or log S is required only where the respective
function is positive, allowing bounded supports and survival functions that vanish.
-/

open MeasureTheory Set Real
open scoped Interval

namespace EntropyPerm.Theorem3Proof

def LogForm (F : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ {x | 0 < F x} (fun x => Real.log (F x))

/-- Supporting tangent to the logarithm of a distribution or survival function. -/
theorem supporting_tangent {F : ℝ → ℝ} {a d : ℝ} (hc : LogForm F)
    (ha : 0 < F a) (hd : HasDerivAt F d a) (s : ℝ) :
    F s ≤ F a * exp ((d / F a) * (s - a)) := by
  by_cases hs : 0 < F s
  · have hd' := (hd.log ha.ne').neg
    have hb : log (F s) ≤ log (F a) + (d / F a) * (s - a) := by
      rcases lt_trichotomy a s with h | rfl | h
      · have ht := hc.neg.le_slope_of_hasDerivAt ha hs h hd'
        simp only [slope_def_field, Pi.neg_apply] at ht
        have hh := (le_div_iff₀ (sub_pos.mpr h)).1 ht
        linarith
      · simp
      · have ht := hc.neg.slope_le_of_hasDerivAt hs ha h hd'
        simp only [slope_def_field, Pi.neg_apply] at ht
        have hh := (div_le_iff₀ (sub_pos.mpr h)).1 ht
        linarith
    simpa only [Real.exp_add, Real.exp_log hs, Real.exp_log ha] using Real.exp_le_exp.mpr hb
  · exact (le_of_not_gt hs).trans (mul_pos ha (exp_pos _)).le

/-- Extend the exponential tail bound using the two Markov thresholds. -/
private theorem survival_tail {S : ℝ → ℝ} (hc : LogForm S) (hmon : Antitone S)
    (h1 : ∀ x, S x ≤ 1) {K μ : ℝ} (hK : 0 < K) (hμ : 0 < μ)
    (hl : 3/4 ≤ S (-(4*K*μ))) (hr : S (4*K*μ) ≤ 1/4)
    {u : ℝ} (_hu : 0 ≤ u) :
    S (u*μ) ≤ 2 * exp (-(log 2 / (8*K)) * u) := by
  let b := 4*K*μ
  let t := log 2 / (8*K)
  have hb : 0 < b := by dsimp [b]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have htb : t * (4*K) = log 2 / 2 := by dsimp [t]; field_simp; ring
  have hconv : 2 * exp (-t*u) = exp (log 2 - t*u) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
    congr 2; ring
  rw [show -(log 2 / (8*K)) = -t by rfl, hconv]
  by_cases hu' : u ≤ 4*K
  · apply (h1 _).trans
    apply Real.one_le_exp
    have ht' := mul_le_mul_of_nonneg_left hu' ht.le
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  · have hbu : b < u*μ := mul_lt_mul_of_pos_right (lt_of_not_ge hu') hμ
    by_cases hs : 0 < S (u*μ)
    · have hmid : 0 < S b := hs.trans_le (hmon hbu.le)
      have hleft : 0 < S (-b) := by change 3/4 ≤ S (-b) at hl; linarith
      have hd : log (S b) - log (S (-b)) ≤ -log 2 := by
        have hx : 2*S b ≤ S (-b) := by change S b ≤ 1/4 at hr; change 3/4 ≤ S (-b) at hl; linarith
        have hy := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<2) hmid) hx
        rw [Real.log_mul (by norm_num) hmid.ne'] at hy
        linarith
      have hsec := hc.slope_anti_adjacent hleft hs (show -b < b by linarith) hbu
      have hdec : (log (S b) - log (S (-b))) / (b - -b) ≤ -(t / μ) := by
        apply (div_le_iff₀ (by linarith)).2
        convert hd using 1
        dsimp [b,t]
        field_simp
        ring
      have h3 := (div_le_iff₀ (sub_pos.mpr hbu)).1 (hsec.trans hdec)
      have heq : -(t/μ)*(u*μ-b) = -t*u + log 2 / 2 := by
        dsimp [b,t]
        field_simp
        ring
      have hslog := Real.log_nonpos hmid.le (h1 b)
      apply (Real.log_le_iff_le_exp hs).1
      linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    · exact (le_of_not_gt hs).trans (exp_pos _).le

/-- Strict survival function on the common probability space. -/
noncomputable def surv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (V : Ω → ℝ) (s : ℝ) : ℝ :=
  P.real {ω | s < V ω}

/-- Inequality (11) from a first-moment bound and log-concavity of both tails. The constants 4 and
log(2)/(8K) apply uniformly over the admissible means μ. -/
theorem tail_bound11 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (hV : Measurable V) {K μ : ℝ} (hK : 0 < K) (hμ : 0 < μ)
    (hi : Integrable (fun ω => |V ω|) P) (hm : (∫ ω, |V ω| ∂P) ≤ K*μ)
    (hc : LogForm (surv P V)) (hc' : LogForm (surv P (fun ω => -V ω)))
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u*μ < |V ω|} ≤ 4 * exp (-(log 2 / (8*K)) * u) := by
  let b := 4*K*μ
  have hb : 0 < b := by dsimp [b]; positivity
  have hM := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun ω => abs_nonneg (V ω))) hi b).trans hm
  have hprob : P.real {ω | b ≤ |V ω|} ≤ 1/4 := by
    apply (le_of_mul_le_mul_left _ hb)
    calc b * _ ≤ K*μ := hM
      _ = b * (1/4) := by dsimp [b]; ring
  have side (W : Ω → ℝ) (hw : Measurable W) (hwabs : ∀ ω, |W ω| = |V ω|)
      (hs : LogForm (surv P W)) :
      surv P W (u*μ) ≤ 2 * exp (-(log 2 / (8*K)) * u) := by
    apply survival_tail hs (fun _ _ h => measureReal_mono (fun _ hx => lt_of_le_of_lt h hx))
      (fun x => by simpa only [surv, probReal_univ] using measureReal_mono (μ := P) (subset_univ {ω | x < W ω})) hK hμ _ _ hu
    · have hl : P.real {ω | W ω ≤ -b} ≤ 1/4 := by
        apply le_trans (measureReal_mono (μ := P) (s₂ := {ω | b ≤ |V ω|}) _) hprob
        intro ω h
        change W ω ≤ -b at h
        change b ≤ |V ω|
        rw [← hwabs]
        exact (show b ≤ -W ω by linarith).trans (neg_le_abs _)
      have hcompl := probReal_compl_eq_one_sub (μ := P) (measurableSet_le hw (measurable_const (a := -b)))
      have heq : {ω | W ω ≤ -b}ᶜ = {ω | -b < W ω} := by ext; simp
      rw [heq] at hcompl
      change 3/4 ≤ P.real {ω | -b < W ω}
      linarith
    · apply le_trans (measureReal_mono (μ := P) (s₂ := {ω | b ≤ |V ω|}) _) hprob
      intro ω h
      change b < W ω at h
      exact h.le.trans ((le_abs_self _).trans_eq (hwabs ω))
  have hp := side V hV (fun _ => rfl) hc
  have hn := side _ hV.neg (fun _ => abs_neg _) hc'
  have heq : {ω | u*μ < |V ω|} = {ω | u*μ < V ω} ∪ {ω | u*μ < -V ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, lt_abs]
  rw [heq]
  have hU := measureReal_union_le (μ := P) {ω | u*μ < V ω} {ω | u*μ < -V ω}
  apply hU.trans
  calc _ ≤ 2*exp (-(log 2/(8*K))*u) + 2*exp (-(log 2/(8*K))*u) := add_le_add hp hn
       _ = _ := by ring

/-- Small-ball estimate. The hypothesis `hmean` follows from the layer-cake formula for the shifted
positive part and E(W-s) ≤ E(W-s)₊. The derivative is needed only almost everywhere on the set
of positive density. -/
theorem small_ball_bound {S f : ℝ → ℝ} {ν h : ℝ} (hh : 0 < h) (hhν : h < ν)
    (hc : LogForm S) (hS : ∀ s, S s ≤ 1)
    (hi : IntervalIntegrable f volume (-h) h)
    (hmean : ∀ s < ν, ν-s ≤ ∫ u in Ioi (0:ℝ), S (s+u))
    (hint : ∀ s < ν, IntegrableOn (fun u => S (s+u)) (Ioi 0))
    (hd : ∀ᵐ s ∂volume.restrict (Icc (-h) h), 0 < f s →
      0 < S s ∧ HasDerivAt S (-f s) s) :
    (∫ s in -h..h, f s) ≤ 2*h/(ν-h) := by
  have hbound : ∀ᵐ s ∂volume.restrict (Icc (-h) h), f s ≤ 1/(ν-h) := by
    filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with s hs hsI
    have hsν : s < ν := hsI.2.trans_lt hhν
    by_cases hf : 0 < f s
    · obtain ⟨hs0, hsD⟩ := hs hf
      let c := -f s / S s
      have hc0 : c < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hf) hs0
      have he : (∫ u in Ioi (0:ℝ), S (s+u)) ≤ ∫ u in Ioi (0:ℝ), S s * exp (c*u) := by
        apply integral_mono_ae (hint s hsν) ((integrableOn_exp_mul_Ioi hc0 0).const_mul (S s))
        exact Filter.Eventually.of_forall (fun u => by
          simpa only [add_sub_cancel_left] using supporting_tangent hc hs0 hsD (s+u))
      rw [integral_const_mul, integral_exp_mul_Ioi hc0] at he
      have hform : S s * (-exp (c*0)/c) = S s ^ 2 / f s := by
        dsimp [c]
        simp only [mul_zero, Real.exp_zero]
        field_simp
      rw [hform] at he
      have hsq : S s ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr (hS s)) (by linarith : 0 ≤ 1+S s)]
      apply (le_div_iff₀ (sub_pos.mpr hhν)).2
      have hh' := (le_div_iff₀ hf).1 ((hmean s hsν).trans he)
      nlinarith [mul_nonneg (sub_nonneg.mpr hsI.2) hf.le]
    · exact (le_of_not_gt hf).trans (by positivity)
  have H := intervalIntegral.integral_mono_ae_restrict (show -h ≤ h by linarith) hi
    (intervalIntegrable_const (b := h) (a := -h)) hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at H
  convert H using 1; ring

end EntropyPerm.Theorem3Proof
