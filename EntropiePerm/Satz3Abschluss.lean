import EntropiePerm.Ho.Indicator
import EntropiePerm.Satz3BrunnMinkowski

/-! # Reindexierung und Normierung der Indikatorform von Prékopa–Leindler -/

open Real MeasureTheory Set
open scoped Pointwise

namespace EntropiePerm.Satz3Beweis

private theorem indikator_reindiziert {ι : Type} [Fintype ι] [Nonempty ι]
    (A B : Set (ι → ℝ)) (hA : IsCompact A) (hB : IsCompact B)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u+v=1) :
    ENNReal.ofReal ((u^((Fintype.card ι:ℝ)*u)) * v^((Fintype.card ι:ℝ)*v))⁻¹ *
      volume A^u * volume B^v ≤ volume (A+B) := by
  classical
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e := Fintype.equivFinOfCardEq hd
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin (d+1) => ℝ) e
  have ht (x : ι → ℝ) (i) : T x (e i) = x i := MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  have hcont : Continuous T := by
    apply continuous_pi
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    simpa only [ht] using (continuous_apply i : Continuous (fun x : ι → ℝ => x i))
  have hm (K : Set (ι → ℝ)) : volume (T '' K) = volume K := by
    have H := (volume_measurePreserving_piCongrLeft _ e).measure_preimage_emb T.measurableEmbedding (T '' K)
    change volume (T ⁻¹' (T '' K)) = _ at H
    simpa only [Set.preimage_image_eq _ T.injective] using H.symm
  have hadd (x y : ι → ℝ) : T (x+y) = T x+T y := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp only [Pi.add_apply,ht]
  have he : T '' A + T '' B = T '' (A+B) := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨x+y,Set.add_mem_add hx hy,hadd x y⟩
    · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨T x,⟨x,hx,rfl⟩,T y,⟨y,hy,rfl⟩,(hadd x y).symm⟩
  have hA' := hA.image hcont
  have hB' := hB.image hcont
  have H := EntropiePerm.Ho.prekopa_leindler_indicator hv (show v < 1 by linarith)
    hA'.measurableSet hB'.measurableSet (hA'.add hB').measurableSet
  rw [he,hm,hm,hm,show 1-v=u by linarith] at H
  simpa only [hd,Nat.cast_succ] using H

/-- Aus der Indikatorform für die bereits skalierten Mengen. Der
Dimensionsfaktor gleicht die beiden Volumenskalierungen genau aus. -/
theorem brunn_minkowski_gewichtet {ι : Type} [Fintype ι] [Nonempty ι]
    (A B : Set (ι → ℝ)) (hA : IsCompact A) (hB : IsCompact B)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u+v=1) :
    volume.real A ^ u * volume.real B ^ v ≤ volume.real (u • A + v • B) := by
  let n := Fintype.card ι
  have HA := hA.smul u
  have HB := hB.smul v
  have H := indikator_reindiziert _ _ HA HB hu hv huv
  have H' := ENNReal.toReal_mono (HA.add HB).measure_ne_top H
  rw [Measure.addHaar_smul_of_nonneg volume hu.le,Measure.addHaar_smul_of_nonneg volume hv.le,
    Module.finrank_fintype_fun_eq_card] at H'
  let C := u^((n:ℝ)*u) * v^((n:ℝ)*v)
  have hC : 0 < C := mul_pos (rpow_pos_of_pos hu _) (rpow_pos_of_pos hv _)
  change (ENNReal.ofReal C⁻¹ * (ENNReal.ofReal (u^n) * volume A)^u *
    (ENNReal.ofReal (v^n) * volume B)^v).toReal ≤ _ at H'
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (inv_nonneg.mpr hC.le),
    ENNReal.toReal_ofReal (pow_nonneg hu.le n), ENNReal.toReal_ofReal (pow_nonneg hv.le n),
    Real.mul_rpow (pow_nonneg hu.le n) ENNReal.toReal_nonneg, Real.mul_rpow (pow_nonneg hv.le n) ENNReal.toReal_nonneg] at H'
  have pow_id (w : ℝ) (hw : 0 < w) (r : ℝ) : (w ^ n) ^ r = w ^ ((n:ℝ)*r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]
  rw [pow_id u hu, pow_id v hv] at H'
  apply le_trans (le_of_eq ?_) H'
  change _ = C⁻¹ * (u^((n:ℝ)*u) * (volume A).toReal^u) * (v^((n:ℝ)*v) * (volume B).toReal^v)
  calc
    _ = (C⁻¹*C) * ((volume A).toReal^u * (volume B).toReal^v) := by rw [inv_mul_cancel₀ hC.ne',one_mul]; rfl
    _ = _ := by dsimp [C]; ring

theorem brunnMinkowskiKompakt : BrunnMinkowskiKompakt := by
  intro ι _ _ A B hA hB _ _ _ _ u v hu hv huv
  exact brunn_minkowski_gewichtet A B hA hB u v hu hv huv

end EntropiePerm.Satz3Beweis

namespace EntropiePerm

/-- Satz 3 des Manuskripts, über das gesamte normierte Ordnungspolytop. -/
theorem satz3 : Satz3 :=
  Satz3Beweis.satz3_aus_brunn_minkowski Satz3Beweis.brunnMinkowskiKompakt

end EntropiePerm
