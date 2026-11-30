import EntropyPerm.Statements
import EntropyPerm.Theorem3Sign

/-! # Cells of the order polytope and geometric hypotheses for Theorem 3 -/

open MeasureTheory Set
open scoped Interval

namespace EntropyPerm.Theorem3Proof

/-- In the chamber, the coordinates are indexed by rank. -/
def chamber (n : ℕ) : Set (Fin n → ℝ) :=
  {t | (∀ i, t i ∈ Set.Icc 0 1) ∧ StrictMono t}

/-- Reindex coordinates from labels to ranks using the given linear extension. -/
def cell {α : Type} [Fintype α] [PartialOrder α] (f : LinExt α) : Set (α → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card α) => ℝ) f.1) ⁻¹' chamber _

theorem cell_volume {α : Type} [Fintype α] [PartialOrder α] (f : LinExt α) :
    volume (cell f) = volume (chamber (Fintype.card α)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card α) => ℝ) f.1
  exact (volume_measurePreserving_piCongrLeft _ f.1).measure_preimage_emb
    e.measurableEmbedding _

/-- The order polytope of the full poset. -/
def orderPolytope (α : Type) [PartialOrder α] : Set (α → ℝ) :=
  {t | (∀ a, t a ∈ Set.Icc 0 1) ∧ ∀ a b, a < b → t a ≤ t b}

noncomputable def polytopeMeasure (α : Type) [Fintype α] [PartialOrder α] : Measure (α → ℝ) :=
  (volume (orderPolytope α))⁻¹ • volume.restrict (orderPolytope α)

/-- Coupling with `markLaw`. The equality gives the joint law of all comparison bits and hence every
event that a mark lies between two others. -/
def PatternCoupling : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α], IsProbabilityMeasure (polytopeMeasure α) ∧
    ∀ (k : ℕ) (m : Fin k → α) (w : Fin k → Fin k → Bool),
      (polytopeMeasure α).real {t | (fun i j => decide (t (m i) < t (m j))) = w} = markLaw m w

/-- Geometric hypotheses for a single coordinate difference. The CDF derivative at zero is required
only when both sides have positive mass, so the formulation also covers comparable marks. -/
def DifferenceData : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (a b : α), a ≠ b →
    let P := polytopeMeasure α
    let V : (α → ℝ) → ℝ := fun t => t b - t a
    Integrable V P ∧ (0 < ∫ t, |V t| ∂P) ∧
      LogForm (strictCDF P V) ∧ LogForm (surv P V) ∧
      (0 < strictCDF P V 0 → strictCDF P V 0 < 1 →
        ∃ d : ℝ, 0 < d ∧ HasDerivAt (strictCDF P V) d 0) ∧
      ∃ f : ℝ → ℝ, (∀ h : ℝ, 0 < h → IntervalIntegrable f volume (-h) h ∧
        P.real {t | |V t| ≤ h} = ∫ s in -h..h, f s) ∧
        (∀ᵐ s ∂volume, 0 < f s → 0 < surv P V s ∧ HasDerivAt (surv P V) (-f s) s)

end EntropyPerm.Theorem3Proof
