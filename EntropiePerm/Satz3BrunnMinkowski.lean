import EntropiePerm.Satz3Logform

/-! # Anwendung der multiplikativen Brunn–Minkowski-Ungleichung auf Polytope -/

open Real MeasureTheory Set

open scoped Pointwise
namespace EntropiePerm.Satz3Beweis

/-- Multiplikative Brunn–Minkowski-Ungleichung für kompakte konvexe Mengen
positiven Volumens. Die Aussage enthält weder Ordnungen noch Rang- oder Entropiedaten. -/
def BrunnMinkowskiKompakt : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A B : Set (ι → ℝ)),
    IsCompact A → IsCompact B → Convex ℝ A → Convex ℝ B →
    0 < volume.real A → 0 < volume.real B →
    ∀ u v : ℝ, 0 < u → 0 < v → u+v=1 →
      volume.real A ^ u * volume.real B ^ v ≤ volume.real (u • A + v • B)

private def schnitt {α : Type} [PartialOrder α] (a b : α) (s : ℝ) : Set (α → ℝ) :=
  ordnungspolytop α ∩ {t | t b-t a ≤ s}

private theorem polytop_kompakt (α : Type) [Fintype α] [PartialOrder α] :
    IsCompact (ordnungspolytop α) := by
  have hc : IsCompact (Set.univ.pi (fun _ : α => Icc (0:ℝ) 1)) := isCompact_univ_pi fun _ => isCompact_Icc
  have he : ordnungspolytop α = (Set.univ.pi (fun _ : α => Icc (0:ℝ) 1)) ∩
      {t : α → ℝ | ∀ a b, a < b → t a ≤ t b} := by
    ext t
    exact and_congr (Set.mem_univ_pi).symm Iff.rfl
  rw [he]
  apply hc.inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply a) (continuous_apply b)

private theorem polytop_konvex (α : Type) [PartialOrder α] : Convex ℝ (ordnungspolytop α) := by
  intro x hx y hy u v hu hv huv
  constructor
  · intro a
    exact convex_Icc (𝕜 := ℝ) 0 1 (hx.1 a) (hy.1 a) hu hv huv
  · intro a b hab
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 a b hab) hu) (mul_le_mul_of_nonneg_left (hy.2 a b hab) hv)

private theorem schnitt_kompakt {α : Type} [Fintype α] [PartialOrder α] (a b : α) (s : ℝ) :
    IsCompact (schnitt a b s) :=
  (polytop_kompakt α).inter_right (isClosed_le ((continuous_apply b).sub (continuous_apply a)) continuous_const)

private theorem schnitt_mischung {α : Type} [PartialOrder α] (a b : α) {s r u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    u • schnitt a b s + v • schnitt a b r ⊆ schnitt a b (u*s+v*r) := by
  rintro t ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  refine ⟨polytop_konvex α hx.1 hy.1 hu hv huv, ?_⟩
  change u*x b + v*y b - (u*x a + v*y a) ≤ u*s + v*r
  have h₁ : x b-x a ≤ s := hx.2
  have h₂ : y b-y a ≤ r := hy.2
  nlinarith [mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₂ hv]

private theorem schnitt_konvex {α : Type} [PartialOrder α] (a b : α) (s : ℝ) :
    Convex ℝ (schnitt a b s) := by
  intro x hx y hy u v hu hv huv
  have he : u*s+v*s = s := by linear_combination s*huv
  rw [← he]
  exact schnitt_mischung a b hu hv huv ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩

private theorem polytop_real_pos (α : Type) [Fintype α] [PartialOrder α] :
    0 < volume.real (ordnungspolytop α) := by
  have hfinite := (polytop_kompakt α).measure_ne_top (μ := volume)
  apply ENNReal.toReal_pos _ hfinite
  intro hz
  have hone := (musterKopplung α).1.measure_univ
  simp [polytopMass,hz] at hone

private theorem cdf_schnitt {α : Type} [Fintype α] [PartialOrder α] (a b : α) (hab : a ≠ b) (s : ℝ) :
    verteilung (polytopMass α) (fun t => t b-t a) s =
      volume.real (schnitt a b s) / volume.real (ordnungspolytop α) := by
  have hm : Measurable (fun t : α → ℝ => t b-t a) := (measurable_pi_apply b).sub (measurable_pi_apply a)
  have he : verteilung (polytopMass α) (fun t => t b-t a) s =
      (polytopMass α).real {t | t b-t a ≤ s} := by
    apply measureReal_congr
    filter_upwards [differenzniveau_fast_nie a b hab s] with t ht
    exact lt_iff_le_and_ne.trans (and_iff_left ht)
  rw [he]
  simp only [measureReal_def,polytopMass,smul_apply,smul_eq_mul,
    Measure.restrict_apply (measurableSet_le hm measurable_const), ENNReal.toReal_mul, ENNReal.toReal_inv,
    schnitt, inter_comm {t : α → ℝ | t b-t a ≤ s}, div_eq_inv_mul]

private theorem logform_cdf_aus_bm {α : Type} [Fintype α] [PartialOrder α]
    (H : BrunnMinkowskiKompakt) (a b : α) (hab : a ≠ b) :
    LogForm (verteilung (polytopMass α) (fun t => t b-t a)) := by
  let _ : Nonempty α := ⟨a⟩
  let D := volume.real (ordnungspolytop α)
  let V (s : ℝ) := volume.real (schnitt a b s)
  have hD : 0 < D := polytop_real_pos α
  have he : verteilung (polytopMass α) (fun t => t b-t a) = fun s => V s / D :=
    funext (cdf_schnitt a b hab)
  rw [he]
  have interpolate (s r : ℝ) (hs : 0 < V s/D) (hr : 0 < V r/D) (u v : ℝ)
      (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
      0 < V (u*s+v*r)/D ∧
      u*log (V s/D)+v*log (V r/D) ≤ log (V (u*s+v*r)/D) := by
    rcases hu.eq_or_lt with h | hu
    · subst u
      have hv1 : v = 1 := by linarith
      simp [hv1,hr]
    rcases hv.eq_or_lt with h | hv
    · subst v
      have hu1 : u = 1 := by linarith
      simp [hu1,hs]
    have hp : 0 < V s := (div_pos_iff_of_pos_right hD).mp hs
    have hp' : 0 < V r := (div_pos_iff_of_pos_right hD).mp hr
    have hle := (H α _ _ (schnitt_kompakt a b s) (schnitt_kompakt a b r)
      (schnitt_konvex a b s) (schnitt_konvex a b r) hp hp' u v hu hv huv).trans
      (measureReal_mono (schnitt_mischung a b hu.le hv.le huv) (schnitt_kompakt a b _).measure_ne_top)
    change V s ^ u * V r ^ v ≤ V (u*s+v*r) at hle
    have hpos := mul_pos (rpow_pos_of_pos hp u) (rpow_pos_of_pos hp' v)
    have hz := hpos.trans_le hle
    refine ⟨div_pos hz hD, ?_⟩
    have hlog := log_le_log hpos hle
    rw [log_mul (rpow_pos_of_pos hp u).ne' (rpow_pos_of_pos hp' v).ne',log_rpow hp,log_rpow hp'] at hlog
    rw [log_div hp.ne' hD.ne', log_div hp'.ne' hD.ne', log_div hz.ne' hD.ne']
    linarith [show u*log D+v*log D=log D by linear_combination log D*huv]
  exact ⟨fun _ hx _ hy _ _ hu hv huv => (interpolate _ _ hx hy _ _ hu hv huv).1,
    fun _ hx _ hy _ _ hu hv huv => (interpolate _ _ hx hy _ _ hu hv huv).2⟩

theorem schnittlogform_aus_brunn_minkowski (H : BrunnMinkowskiKompakt) : SchnittLogform := by
  intro α _ _ a b hab
  refine ⟨logform_cdf_aus_bm H a b hab, ?_⟩
  let F := verteilung (polytopMass α) (fun t => t a-t b)
  have hc : LogForm F := logform_cdf_aus_bm H b a hab.symm
  have he : surv (polytopMass α) (fun t => t b-t a) = fun s => F (-s) := by
    funext s
    apply congrArg (polytopMass α).real
    ext t; change s < t b-t a ↔ t a-t b < -s; constructor <;> intro h <;> linarith
  rw [he]
  have negmix (u v x y : ℝ) : -(u • x + v • y) = u • (-x) + v • (-y) := by simp; ring
  constructor
  · intro x hx y hy u v hu hv huv
    change 0 < F (-(u • x + v • y))
    rw [negmix]
    exact hc.1 hx hy hu hv huv
  · intro x hx y hy u v hu hv huv
    change _ ≤ log (F (-(u • x + v • y)))
    rw [negmix]
    exact hc.2 hx hy hu hv huv

/-- Alle posetspezifischen Schritte des Entropiesatzes sind abgeschlossen.
Offener Eingang ist ein allgemeiner, klassischer Volumensatz in endlicher Dimension. -/
theorem satz3_aus_brunn_minkowski (H : BrunnMinkowskiKompakt) : Satz3 :=
  satz3_aus_schnittlogform (schnittlogform_aus_brunn_minkowski H)

end EntropiePerm.Satz3Beweis
