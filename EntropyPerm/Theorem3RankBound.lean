import EntropyPerm.Theorem3DistanceClasses
import EntropyPerm.Theorem3OrderPolytope
import EntropyPerm.Theorem3RankSum

/-! # From the geometric hypotheses to the uniform rank-distance bound -/

open MeasureTheory Real Finset Set
open scoped Interval

namespace EntropyPerm.Theorem3Proof

private noncomputable def bits {α : Type} {k : ℕ} (m : Fin k → α) (t : α → ℝ) : ComparisonPattern k :=
  fun i j => decide (t (m i) < t (m j))

private theorem measurableSet_pattern_fiber {α : Type} [Fintype α] {k : ℕ} (m : Fin k → α) (w : ComparisonPattern k) :
    MeasurableSet ((bits m) ⁻¹' {w}) := by
  change MeasurableSet {t | bits m t = w}
  simp only [funext_iff, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  have h : MeasurableSet {t : α → ℝ | t (m i) < t (m j)} := measurableSet_lt (measurable_pi_apply (m i)) (measurable_pi_apply (m j))
  cases hv : w i j
  · simpa only [bits, decide_eq_false_iff_not, not_lt] using
      (measurableSet_le (measurable_pi_apply (m j)) (measurable_pi_apply (m i)) :
        MeasurableSet {t : α → ℝ | t (m j) ≤ t (m i)})
  · simpa [bits] using h

/-- The joint pattern coupling transfers every Boolean event, even when some marks coincide. -/
private theorem pattern_event {α : Type} [Fintype α] [PartialOrder α] (hk : PatternCoupling)
    {k : ℕ} (m : Fin k → α) (A : ComparisonPattern k → Bool) :
    (∑ w ∈ univ.filter (fun w => A w = true), markLaw m w) =
      (polytopeMeasure α).real {t | A (bits m t) = true} := by
  classical
  let _ := (hk α).1
  let s := univ.filter (fun w => A w = true)
  calc
    _ = ∑ w ∈ s, (polytopeMeasure α).real ((bits m) ⁻¹' {w}) := by
      apply Finset.sum_congr rfl
      intro w _
      exact ((hk α).2 k m w).symm
    _ = (polytopeMeasure α).real ((bits m) ⁻¹' (↑s : Set _)) :=
      sum_measureReal_preimage_singleton s (fun w _ => measurableSet_pattern_fiber m w)
    _ = _ := by congr 1; ext t; simp [s]

private theorem pair_event {α : Type} [Fintype α] [PartialOrder α] (hk : PatternCoupling)
    {k : ℕ} (m : Fin k → α) (a b : Fin k) :
    strictCDF (polytopeMeasure α) (fun t => t (m b) - t (m a)) 0 = prMark m b a := by
  classical
  have he := pattern_event hk m (fun w => w b a)
  have eqset : {t : α → ℝ | bits m t b a = true} = {t | t (m b) - t (m a) < 0} := by
    ext t; simp [bits, sub_neg]
  rw [eqset] at he
  change (polytopeMeasure α).real {t | t (m b) - t (m a) < 0} = _
  rw [← he]
  unfold prMark markLaw
  rw [← sum_div]
  congr 1
  exact_mod_cast (show (∑ w ∈ univ.filter (fun w : ComparisonPattern k => w b a = true),
      (univ.filter (fun f : LinExt α => markWord m f = w)).card) =
      (univ.filter (fun f : LinExt α => f.1 (m b) < f.1 (m a))).card by
    rw [sum_card_fiberwise_eq_card_filter]
    simp [markWord])

noncomputable def momentFactor (q : ℝ) := 1+2*q/(log (1/q)-1)

theorem momentFactor_pos {q : ℝ} (hq : 0 < q) (hq' : q < exp (-1)) :
    0 < momentFactor q := by
  have hh := log_lt_log hq hq'
  rw [log_exp] at hh
  have hden : 0 < log (1/q)-1 := by rw [one_div,log_inv]; linarith
  unfold momentFactor
  positivity

/-- The bounds are invariant under simultaneous sign reversal of the difference and its mean. -/
structure PairProfile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Ω → ℝ) (d lam : ℝ) : Prop where
  pos : 0 < d
  tailBound : ∀ u : ℝ, 0 ≤ u → P.real {t | u*d < |V t|} ≤ 4*exp (-lam*u)
  smallBallBound : ∀ h : ℝ, 0 < h → h < d → P.real {t | |V t| ≤ h} ≤ 2*h/(d-h)

private theorem oriented_pair_profile {α : Type} [Fintype α] [PartialOrder α]
    [IsProbabilityMeasure (polytopeMeasure α)] (hd : DifferenceData)
    {q : ℝ} (hq : 0 < q) (hq' : q < exp (-1)) (a b : α) (hab : a ≠ b)
    (hr : strictCDF (polytopeMeasure α) (fun t => t b - t a) 0 ≤ q) :
    PairProfile (polytopeMeasure α) (fun t => t b-t a) |∫ t, t b-t a ∂polytopeMeasure α|
      (log 2 / (8*momentFactor q)) := by
  let P := polytopeMeasure α
  let V (t : α → ℝ) := t b-t a
  have hm : Measurable V := (measurable_pi_apply b).sub (measurable_pi_apply a)
  obtain ⟨hI,hN,hF,hS,hDer,f,hf,hfd⟩ := hd α a b hab
  have hminor : strictCDF P V 0 < 1 := hr.trans_lt <| hq'.trans (exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨hp,hM⟩ := sign_bound P V hm hI hN hq hq' hr hF (fun h => hDer h hminor)
  have hrev : LogForm (surv P (fun t => -V t)) := by
    simpa only [V, neg_sub] using (hd α b a hab.symm).2.2.2.1
  change PairProfile P V |∫ t, V t ∂P| _
  rw [abs_of_pos hp]
  refine ⟨hp, fun u hu => tail_bound11 P V hm (momentFactor_pos hq hq') hp hI.abs hM hS hrev hu, ?_⟩
  intro h hh hd'
  exact small_ball_probability P V hI rfl hh hd' f hS (hf h hh).1 (hf h hh).2
    (ae_restrict_of_ae hfd)

private theorem reverse_pair_profile {α : Type} [Fintype α] [PartialOrder α]
    (a b : α) {d lam : ℝ}
    (H : PairProfile (polytopeMeasure α) (fun t => t a-t b) d lam) :
    PairProfile (polytopeMeasure α) (fun t => t b-t a) d lam := by
  refine ⟨H.pos, ?_, ?_⟩
  · intro u hu; convert H.tailBound u hu using 3; ext t; simp [abs_sub_comm (t a) (t b)]
  · intro h hh hh'; convert H.smallBallBound h hh hh' using 3; ext t; simp [abs_sub_comm (t a) (t b)]

private theorem sum_by_distance_class {ι : Type*} [Fintype ι] {N : ℕ} (j : ι → ℕ)
    (hdomain : ∀ z, j z ∈ Finset.Icc 1 N) (hcountBound : ∀ i, (univ.filter (j · = i)).card ≤ 2)
    (f : ℕ → ℝ) (hf : ∀ i ∈ Finset.Icc 1 N, 0 ≤ f i) :
    (∑ z, f (j z)) ≤ 2 * ∑ i ∈ Finset.Icc 1 N, f i := by
  rw [← sum_fiberwise_of_maps_to' (fun z (_ : z ∈ Finset.univ) => hdomain z) f, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcountBound i) (hf i hi)

private theorem between_subset {α : Type} {k : ℕ} (m : Fin (k+1) → α)
    (x : Fin (k+1)) (y z : Fin k) :
    {t : α → ℝ | liesBetween x y z (bits m t) = true} ⊆
      {t | |t (m (x.succAbove z))-t (m x)| ≤ |t (m (x.succAbove y))-t (m x)|} := by
  intro t ht
  simp [liesBetween, bits] at ht
  change |t (m (x.succAbove z)) - t (m x)| ≤ |t (m (x.succAbove y)) - t (m x)|
  rcases ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁.le), abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂).le)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h₂.le), abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂).le)]
    linarith

/-- Both analytic arguments give this profile after orienting the pair in its rare direction. -/
def ProfileData (q : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (a b : α), a ≠ b →
    let P := polytopeMeasure α
    let V : (α → ℝ) → ℝ := fun t => t b-t a
    Integrable V P ∧ (strictCDF P V 0 ≤ q →
      PairProfile P V |∫ t, V t ∂P| (log 2/(8*momentFactor q)))

/-- Choose the constant before choosing the poset or the marks. -/
theorem rankDistanceBound_of_profile (hk : PatternCoupling)
    (q : ℝ) (hq : 0 < q) (hq' : q < exp (-1)) (hd : ProfileData q) :
    ∃ G : ℝ, 0 < G ∧ RankDistanceBound q G := by
  classical
  let lam := log 2 / (8 * momentFactor q)
  have hl : 0 < lam := div_pos (log_pos (by norm_num)) (mul_pos (by norm_num) (momentFactor_pos hq hq'))
  refine ⟨1+2*4+16/lam, by positivity, ?_⟩
  intro α _ _ n m hm hs
  let P := polytopeMeasure α
  let _ : IsProbabilityMeasure P := (hk α).1
  let R (i : Fin (n+2)) (t : α → ℝ) := t (m i)-t (m 0)
  have hI (i) : Integrable (R i) P := by
    by_cases h : i = 0
    · subst i; simp [R]
    · exact (hd α _ _ (hm.ne (Ne.symm h))).1
  let τ (i : Fin (n+2)) := ∫ t, R i t ∂P
  have hmean (a b) : (∫ t, t (m b)-t (m a) ∂P) = τ b-τ a := by
    rw [show τ b-τ a = ∫ t, R b t-R a t ∂P from (integral_sub (hI b) (hI a)).symm]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by dsimp [R]; ring)
  have prof (a b : Fin (n+2)) (hab : a ≠ b) :
      PairProfile P (fun t => t (m b)-t (m a)) |τ b-τ a| lam := by
    rcases min_le_iff.mp (hs a b hab) with h | h
    · have H := (hd α (m b) (m a) (hm.ne hab.symm)).2
        ((pair_event hk m b a).trans_le h)
      rw [hmean b a, abs_sub_comm (τ a) (τ b)] at H
      exact reverse_pair_profile _ _ H
    · have H := (hd α (m a) (m b) (hm.ne hab)).2
        ((pair_event hk m a b).trans_le h)
      rw [hmean] at H
      exact H
  have ht : Function.Injective τ := by
    intro a b he
    by_contra hn
    have hp := (prof a b hn).pos
    simp [he] at hp
  obtain ⟨x, y, j, hj, hcard⟩ := distance_classes n τ ht
  refine ⟨x, y, rank_sum_bound (κ := 4) (by norm_num) hl (n+2) (by omega) ?_⟩
  intro u hu
  let f (i : ℕ) := 4*exp (-lam*u)+4*u/(i:ℝ)
  have hy := prof x (x.succAbove y) (Fin.succAbove_ne x y).symm
  rw [meanRankDistance_eq_sum m hm x y]
  apply add_le_add_right
  calc
    _ ≤ ∑ z, f (j z) := by
      apply sum_le_sum
      intro z _
      rw [pattern_event hk m (liesBetween x y z)]
      have hz := prof x (x.succAbove z) (Fin.succAbove_ne x z).symm
      exact between_probability_bound P _ _ _ (between_subset m x y z) hy.pos
        (by exact_mod_cast (hj z).1 : (0:ℝ) < j z) hu (by norm_num : (0:ℝ) ≤ 4)
        (hj z).2.2 (hy.tailBound u hu.le) hz.smallBallBound
    _ ≤ _ := sum_by_distance_class j (fun z => Finset.mem_Icc.mpr ⟨(hj z).1, by have := (hj z).2.1; omega⟩)
      hcard f (by intro i _; dsimp [f]; positivity)

theorem rankDistanceBound_of_geometry (hk : PatternCoupling) (hd : DifferenceData)
    (q : ℝ) (hq : 0 < q) (hq' : q < exp (-1)) :
    ∃ G : ℝ, 0 < G ∧ RankDistanceBound q G := by
  apply rankDistanceBound_of_profile hk q hq hq'
  intro α _ _ a b hab
  let _ := (hk α).1
  exact ⟨(hd α a b hab).1, oriented_pair_profile hd hq hq' a b hab⟩

/-- The entropy conclusion under the two geometric hypotheses. -/
theorem theorem3_of_geometry (hk : PatternCoupling) (hd : DifferenceData) : Theorem3 :=
  theorem3_of_rankDistanceBound (rankDistanceBound_of_geometry hk hd)

end EntropyPerm.Theorem3Proof
