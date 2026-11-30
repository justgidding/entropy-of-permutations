import EntropiePerm.Satz3Geometrie

/-! # Die uniforme lineare Erweiterung als Kammer des Ordnungspolytops -/

open MeasureTheory Set Finset

namespace EntropiePerm.Satz3Beweis

/-- Auch die verschobenen Schnitthyperebenen haben Volumen null. -/
theorem differenzniveau_null {α : Type} [Fintype α] (a b : α) (hab : a ≠ b) (s : ℝ) :
    volume {t : α → ℝ | t b-t a = s} = 0 := by
  classical
  let A : AffineSubspace ℝ (α → ℝ) := {
    carrier := {t | t b-t a = s}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      change x b-x a = s at hx
      change y b-y a = s at hy
      change z b-z a = s at hz
      change c*(x b-y b)+z b - (c*(x a-y a)+z a) = s
      linear_combination c*hx-c*hy+hz }
  change volume (A : Set (α → ℝ)) = 0
  apply Measure.addHaar_affineSubspace
  intro he
  let t (i : α) := if i = b then s+1 else 0
  have ht : t ∈ A := he ▸ AffineSubspace.mem_top _ _ _
  change t b-t a = s at ht
  simp [t,hab] at ht

private theorem inj_fast_ueberall {α : Type} [Fintype α] :
    ∀ᵐ t : α → ℝ ∂volume, Function.Injective t := by
  have h (a b : α) : ∀ᵐ t : α → ℝ ∂volume, t a = t b → a = b := by
    by_cases hab : a = b
    · exact .of_forall (fun _ _ => hab)
    · have hz := measure_eq_zero_iff_ae_notMem.mp (differenzniveau_null a b hab 0)
      filter_upwards [hz] with t ht
      intro h
      exact False.elim (ht (by simp [h]))
  simpa only [Function.Injective, ae_all_iff] using (fun a b => h a b)

private theorem messbar_polytop (α : Type) [Fintype α] [PartialOrder α] :
    MeasurableSet (ordnungspolytop α) := by
  unfold ordnungspolytop
  simp only [ofPred_and, ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Icc
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

private theorem messbar_kammer (n : ℕ) : MeasurableSet (kammer n) := by
  unfold kammer StrictMono
  simp only [ofPred_and, ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Icc
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private theorem zelle_messbar {α : Type} [Fintype α] [PartialOrder α] (f : LinExt α) :
    MeasurableSet (zelle f) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card α) => ℝ) f.1).measurable (messbar_kammer _)

private theorem kammer_pos (n : ℕ) : 0 < volume (kammer n) := by
  let l (i : Fin n) : ℝ := i.val/((n:ℝ)+1)
  let r (i : Fin n) : ℝ := (i.val+1)/((n:ℝ)+1)
  let U := Set.univ.pi fun i => Ioo (l i) (r i)
  have hd : 0 < (n:ℝ)+1 := by positivity
  have hvol : 0 < volume U := by
    rw [show volume U = ∏ i, volume (Ioo (l i) (r i)) from volume_pi_pi _]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply ne_of_gt
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr ((div_lt_div_iff_of_pos_right hd).mpr (by linarith))
  apply lt_of_lt_of_le hvol (measure_mono ?_)
  intro t ht
  have hi (i : Fin n) : t i ∈ Ioo (l i) (r i) := ht i trivial
  constructor
  · intro i
    have hcast : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨(show 0 ≤ l i by dsimp [l]; positivity).trans (hi i).1.le,
      (hi i).2.le.trans ((div_le_one hd).mpr (by linarith))⟩
  · intro i j hij
    have hc : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
    exact (hi i).2.trans_le (((div_le_div_iff_of_pos_right hd).mpr hc).trans (hi j).1.le)

private theorem kammer_endlich (n : ℕ) : volume (kammer n) ≠ ⊤ := by
  have h : kammer n ⊆ Set.univ.pi (fun _ => Icc (0:ℝ) 1) := fun _ ht i _ => ht.1 i
  apply ne_top_of_le_ne_top _ (measure_mono h)
  rw [volume_pi_pi]; simp

private theorem mem_zelle_iff {α : Type} [Fintype α] [PartialOrder α] (f : LinExt α) (t : α → ℝ) :
    t ∈ zelle f ↔ (∀ i, t i ∈ Set.Icc 0 1) ∧ (∀ i j, f.1 i < f.1 j ↔ t i < t j) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card α) => ℝ) f.1
  have he (i) : e t (f.1 i) = t i := MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  change ((∀ i, e t i ∈ Set.Icc 0 1) ∧ StrictMono (e t)) ↔ _
  constructor
  · rintro ⟨hc,hm⟩
    exact ⟨fun i => he i ▸ hc (f.1 i), fun i j => by rw [← he i, ← he j]; exact hm.lt_iff_lt.symm⟩
  · rintro ⟨hc,hm⟩
    constructor
    · intro k; obtain ⟨i,rfl⟩ := f.1.surjective k; rw [he]; exact hc i
    · intro k l hkl
      obtain ⟨i,rfl⟩ := f.1.surjective k
      obtain ⟨j,rfl⟩ := f.1.surjective l
      rw [he,he]
      exact (hm i j).mp hkl

private theorem zellen_disjunkt {α : Type} [Fintype α] [PartialOrder α]
    {f g : LinExt α} {t : α → ℝ} (hf : t ∈ zelle f) (hg : t ∈ zelle g) : f = g := by
  have hf' := ((mem_zelle_iff f t).mp hf).2
  have hg' := ((mem_zelle_iff g t).mp hg).2
  let h := f.1.symm.trans g.1
  have hmono : StrictMono h := by
    intro i j hij
    obtain ⟨a,rfl⟩ := f.1.surjective i
    obtain ⟨b,rfl⟩ := f.1.surjective j
    simpa [h] using (hg' a b).mpr ((hf' a b).mp hij)
  apply Subtype.ext
  apply Equiv.ext
  intro a
  simpa [h] using (congrFun hmono.eq_id (f.1 a)).symm

private theorem zelle_deckt {α : Type} [Fintype α] [PartialOrder α]
    (t : α → ℝ) (ht : t ∈ ordnungspolytop α) (hi : Function.Injective t) :
    ∃ f : LinExt α, t ∈ zelle f := by
  classical
  let e := Fintype.equivFin α
  let v := t ∘ e.symm
  let σ := Tuple.sort v
  let g := e.trans σ.symm
  have hmono : StrictMono (v ∘ σ) :=
    (Tuple.monotone_sort v).strictMono_of_injective ((hi.comp e.symm.injective).comp σ.injective)
  have he (a) : (v ∘ σ) (g a) = t a := by simp [g,v, Function.comp_def]
  have rel (a b) : g a < g b ↔ t a < t b := by
    rw [← he a, ← he b]; exact hmono.lt_iff_lt.symm
  let f : LinExt α := ⟨g,fun a b hab => (rel a b).mpr <| lt_of_le_of_ne (ht.2 a b hab) (hi.ne hab.ne)⟩
  exact ⟨f, (mem_zelle_iff f t).mpr ⟨ht.1,rel⟩⟩

private theorem zellmass {α : Type} [Fintype α] [PartialOrder α] (s : Finset (LinExt α)) :
    volume (⋃ f ∈ s, zelle f) = s.card * volume (kammer (Fintype.card α)) := by
  rw [measure_biUnion_finset]
  · simp [zellvolumen]
  · intro f _ g _ h
    exact Set.disjoint_left.mpr (fun _ hf hg => h (zellen_disjunkt hf hg))
  · exact fun f _ => zelle_messbar f

private theorem zelle_im_polytop {α : Type} [Fintype α] [PartialOrder α] {t : α → ℝ}
    {f : LinExt α} (h : t ∈ zelle f) : t ∈ ordnungspolytop α := by
  obtain ⟨hc,hr⟩ := (mem_zelle_iff f t).mp h
  exact ⟨hc,fun a b hab => ((hr a b).mp (f.2 a b hab)).le⟩

theorem ordnungspolytop_volumen (α : Type) [Fintype α] [PartialOrder α] :
    volume (ordnungspolytop α) = Fintype.card (LinExt α) * volume (kammer (Fintype.card α)) := by
  classical
  rw [← Finset.card_univ, ← zellmass]
  apply measure_congr
  filter_upwards [inj_fast_ueberall (α := α)] with t hi
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop_of_true]
  exact ⟨fun ht => zelle_deckt t ht hi, fun ⟨_,hf⟩ => zelle_im_polytop hf⟩

/-- Die Musterkopplung gilt für alle Karten m, einschließlich wiederholter Namen. -/
theorem musterKopplung : MusterKopplung := by
  intro α _ _
  classical
  let : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  let L := (Fintype.orderIsoFinOfCardEq (LinearExtension α) (k := Fintype.card α) rfl).symm
  let : Nonempty (LinExt α) := ⟨⟨L.toEquiv, fun a b h =>
    L.strictMono (lt_of_le_of_ne (toLinearExtension.monotone h.le) h.ne)⟩⟩
  let C := volume (kammer (Fintype.card α))
  let N := Fintype.card (LinExt α)
  have hC := kammer_pos (Fintype.card α)
  have hCt := kammer_endlich (Fintype.card α)
  have hN : 0 < N := Fintype.card_pos
  have hO : volume (ordnungspolytop α) = (N : ENNReal)*C := ordnungspolytop_volumen α
  have hO₀ : volume (ordnungspolytop α) ≠ 0 := by rw [hO]; exact mul_ne_zero (by positivity) hC.ne'
  have hO₁ : volume (ordnungspolytop α) ≠ ⊤ := by rw [hO]; exact ENNReal.mul_ne_top (by simp) hCt
  constructor
  · constructor
    simp [polytopMass, ENNReal.inv_mul_cancel hO₀ hO₁]
  · intro k m w
    let E := {t : α → ℝ | (fun i j => decide (t (m i) < t (m j))) = w}
    let s := Finset.univ.filter (fun f : LinExt α => markWord m f = w)
    have pattern (t : α → ℝ) (f : LinExt α) (ht : t ∈ zelle f) : t ∈ E ↔ markWord m f = w := by
      have H : (fun i j => decide (t (m i) < t (m j))) = markWord m f := by
        funext i j
        exact decide_eq_decide.mpr (((mem_zelle_iff f t).mp ht).2 (m i) (m j)).symm
      exact H ▸ Iff.rfl
    have hcount : volume (E ∩ ordnungspolytop α) = (s.card:ENNReal)*C := by
      rw [← show volume (⋃ f ∈ s, zelle f) = (s.card:ENNReal)*C from zellmass s]
      apply measure_congr
      filter_upwards [inj_fast_ueberall (α := α)] with t hi
      simp only [mem_inter_iff, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hw,ho⟩
        obtain ⟨f,hf⟩ := zelle_deckt t ho hi
        exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pattern _ _ hf).mp hw⟩, hf⟩
      · rintro ⟨f,hs,hf⟩
        exact ⟨(pattern _ _ hf).mpr (Finset.mem_filter.mp hs).2, zelle_im_polytop hf⟩
    change ((polytopMass α) E).toReal = (s.card:ℝ)/(N:ℝ)
    rw [polytopMass, smul_apply, Measure.restrict_apply' (messbar_polytop α), hcount, hO]
    have hc : C.toReal ≠ 0 := (ENNReal.toReal_pos hC.ne' hCt).ne'
    simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    field_simp

theorem polytop_fast_ueberall (α : Type) [Fintype α] [PartialOrder α] :
    ∀ᵐ t ∂polytopMass α, t ∈ ordnungspolytop α :=
  Measure.ae_smul_measure (ae_restrict_mem (messbar_polytop α)) _

theorem differenzniveau_fast_nie {α : Type} [Fintype α] [PartialOrder α]
    (a b : α) (hab : a ≠ b) (s : ℝ) : ∀ᵐ t ∂polytopMass α, t b-t a ≠ s :=
  Measure.ae_smul_measure (ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (differenzniveau_null a b hab s))) _

set_option maxHeartbeats 800000 in
theorem differenz_momente {α : Type} [Fintype α] [PartialOrder α] (a b : α) (hab : a ≠ b) :
    Integrable (fun t => t b-t a) (polytopMass α) ∧
      0 < ∫ t, |t b-t a| ∂polytopMass α := by
  let _ := (musterKopplung α).1
  have hi : Integrable (fun t => t b-t a) (polytopMass α) := by
    have hm : Measurable (fun t : α → ℝ => t b-t a) := (measurable_pi_apply b).sub (measurable_pi_apply a)
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [polytop_fast_ueberall α] with t ht
    have ha := ht.1 a
    have hb := ht.1 b
    change |t b-t a| ≤ 1
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  refine ⟨hi, lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) ?_⟩
  intro hn
  have he := (integral_eq_zero_iff_of_nonneg (fun t : α → ℝ => abs_nonneg (t b-t a)) hi.abs).mp hn.symm
  have H : ∀ᵐ t ∂polytopMass α, False := by
    filter_upwards [he, differenzniveau_fast_nie a b hab 0] with t ht hv
    exact hv (abs_eq_zero.mp ht)
  exact H.exists.elim fun _ hf => hf

end EntropiePerm.Satz3Beweis
