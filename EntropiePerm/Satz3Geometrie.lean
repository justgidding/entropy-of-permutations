import EntropiePerm.Statements
import EntropiePerm.Satz3Vorzeichen

/-! # Zellen und offene Eingänge des Ordnungspolytops -/

open MeasureTheory Set
open scoped Interval

namespace EntropiePerm.Satz3Beweis

/-- In der Kammer sind die Koordinaten bereits nach ihrem Rang benannt. -/
def kammer (n : ℕ) : Set (Fin n → ℝ) :=
  {t | (∀ i, t i ∈ Set.Icc 0 1) ∧ StrictMono t}

/-- Der Punkt wird mit seiner linearen Erweiterung von Namen auf Ränge umindiziert. -/
def zelle {α : Type} [Fintype α] [PartialOrder α] (f : LinExt α) : Set (α → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card α) => ℝ) f.1) ⁻¹' kammer _

theorem zellvolumen {α : Type} [Fintype α] [PartialOrder α] (f : LinExt α) :
    volume (zelle f) = volume (kammer (Fintype.card α)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card α) => ℝ) f.1
  exact (volume_measurePreserving_piCongrLeft _ f.1).measure_preimage_emb
    e.measurableEmbedding _

/-- Normiertes Lebesguemaß des Ordnungspolytops der vollen Ordnung. -/
def ordnungspolytop (α : Type) [PartialOrder α] : Set (α → ℝ) :=
  {t | (∀ a, t a ∈ Set.Icc 0 1) ∧ ∀ a b, a < b → t a ≤ t b}

noncomputable def polytopMass (α : Type) [Fintype α] [PartialOrder α] : Measure (α → ℝ) :=
  (volume (ordnungspolytop α))⁻¹ • volume.restrict (ordnungspolytop α)

/-- Offene Schnittstelle zu markLaw. Die Gleichung umfasst die gemeinsame
Verteilung aller Bits, also auch jedes Zwischenereignis. -/
def MusterKopplung : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α], IsProbabilityMeasure (polytopMass α) ∧
    ∀ (k : ℕ) (m : Fin k → α) (w : Fin k → Fin k → Bool),
      (polytopMass α).real {t | (fun i j => decide (t (m i) < t (m j))) = w} = markLaw m w

/-- Offenes geometrisches Eingangsziel. Alle Bedingungen betreffen nur
eine Koordinatendifferenz. Bei der Ableitung der CDF bei null werden
beide Seitenmassen als positiv vorausgesetzt (auch vergleichbare Marken). -/
def Differenzdaten : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (a b : α), a ≠ b →
    let P := polytopMass α
    let V : (α → ℝ) → ℝ := fun t => t b - t a
    Integrable V P ∧ (0 < ∫ t, |V t| ∂P) ∧
      LogForm (verteilung P V) ∧ LogForm (surv P V) ∧
      (0 < verteilung P V 0 → verteilung P V 0 < 1 →
        ∃ d : ℝ, 0 < d ∧ HasDerivAt (verteilung P V) d 0) ∧
      ∃ f : ℝ → ℝ, (∀ h : ℝ, 0 < h → IntervalIntegrable f volume (-h) h ∧
        P.real {t | |V t| ≤ h} = ∫ s in -h..h, f s) ∧
        (∀ᵐ s ∂volume, 0 < f s → 0 < surv P V s ∧ HasDerivAt (surv P V) (-f s) s)

end EntropiePerm.Satz3Beweis
