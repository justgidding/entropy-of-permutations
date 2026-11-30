import EntropiePerm.Satz3Abstandsklassen
import EntropiePerm.Satz3Geometrie
import EntropiePerm.Satz3Rangsumme

/-! # Von den beiden geometrischen Eingängen zur uniformen Rangschranke -/

open MeasureTheory Real Finset Set
open scoped Interval

namespace EntropiePerm.Satz3Beweis

private noncomputable def bits {α : Type} {k : ℕ} (m : Fin k → α) (t : α → ℝ) : Muster k :=
  fun i j => decide (t (m i) < t (m j))

private theorem messbare_faser {α : Type} [Fintype α] {k : ℕ} (m : Fin k → α) (w : Muster k) :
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

/-- Auch bei wiederholten Marken überträgt die gemeinsame Musterkopplung
jedes Boolesche Ereignis in den Musterraum. -/
private theorem ereignis {α : Type} [Fintype α] [PartialOrder α] (hk : MusterKopplung)
    {k : ℕ} (m : Fin k → α) (A : Muster k → Bool) :
    (∑ w ∈ univ.filter (fun w => A w = true), markLaw m w) =
      (polytopMass α).real {t | A (bits m t) = true} := by
  classical
  let _ := (hk α).1
  let s := univ.filter (fun w => A w = true)
  calc
    _ = ∑ w ∈ s, (polytopMass α).real ((bits m) ⁻¹' {w}) := by
      apply Finset.sum_congr rfl
      intro w _
      exact ((hk α).2 k m w).symm
    _ = (polytopMass α).real ((bits m) ⁻¹' (↑s : Set _)) :=
      sum_measureReal_preimage_singleton s (fun w _ => messbare_faser m w)
    _ = _ := by congr 1; ext t; simp [s]

private theorem paarereignis {α : Type} [Fintype α] [PartialOrder α] (hk : MusterKopplung)
    {k : ℕ} (m : Fin k → α) (a b : Fin k) :
    verteilung (polytopMass α) (fun t => t (m b) - t (m a)) 0 = prMark m b a := by
  classical
  have he := ereignis hk m (fun w => w b a)
  have eqset : {t : α → ℝ | bits m t b a = true} = {t | t (m b) - t (m a) < 0} := by
    ext t; simp [bits, sub_neg]
  rw [eqset] at he
  change (polytopMass α).real {t | t (m b) - t (m a) < 0} = _
  rw [← he]
  unfold prMark markLaw
  rw [← sum_div]
  congr 1
  exact_mod_cast (show (∑ w ∈ univ.filter (fun w : Muster k => w b a = true),
      (univ.filter (fun f : LinExt α => markWord m f = w)).card) =
      (univ.filter (fun f : LinExt α => f.1 (m b) < f.1 (m a))).card by
    rw [sum_card_fiberwise_eq_card_filter]
    simp [markWord])

noncomputable def momentFaktor (q : ℝ) := 1+2*q/(log (1/q)-1)

theorem momentFaktor_pos {q : ℝ} (hq : 0 < q) (hq' : q < exp (-1)) :
    0 < momentFaktor q := by
  have hh := log_lt_log hq hq'
  rw [log_exp] at hh
  have hden : 0 < log (1/q)-1 := by rw [one_div,log_inv]; linarith
  unfold momentFaktor
  positivity

/-- Alle Größen sind invariant beim gleichzeitigen Vorzeichenwechsel der Differenz
und ihres Erwartungswertes. -/
structure PaarProfil {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Ω → ℝ) (d lam : ℝ) : Prop where
  pos : 0 < d
  schwanz : ∀ u : ℝ, 0 ≤ u → P.real {t | u*d < |V t|} ≤ 4*exp (-lam*u)
  kugel : ∀ h : ℝ, 0 < h → h < d → P.real {t | |V t| ≤ h} ≤ 2*h/(d-h)

private theorem profil_gerichtet {α : Type} [Fintype α] [PartialOrder α]
    [IsProbabilityMeasure (polytopMass α)] (hd : Differenzdaten)
    {q : ℝ} (hq : 0 < q) (hq' : q < exp (-1)) (a b : α) (hab : a ≠ b)
    (hr : verteilung (polytopMass α) (fun t => t b - t a) 0 ≤ q) :
    PaarProfil (polytopMass α) (fun t => t b-t a) |∫ t, t b-t a ∂polytopMass α|
      (log 2 / (8*momentFaktor q)) := by
  let P := polytopMass α
  let V (t : α → ℝ) := t b-t a
  have hm : Measurable V := (measurable_pi_apply b).sub (measurable_pi_apply a)
  obtain ⟨hI,hN,hF,hS,hDer,f,hf,hfd⟩ := hd α a b hab
  have hminor : verteilung P V 0 < 1 := hr.trans_lt <| hq'.trans (exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨hp,hM⟩ := vorzeichen P V hm hI hN hq hq' hr hF (fun h => hDer h hminor)
  have hrev : LogForm (surv P (fun t => -V t)) := by
    simpa only [V, neg_sub] using (hd α b a hab.symm).2.2.2.1
  change PaarProfil P V |∫ t, V t ∂P| _
  rw [abs_of_pos hp]
  refine ⟨hp, fun u hu => schwanz11 P V hm (momentFaktor_pos hq hq') hp hI.abs hM hS hrev hu, ?_⟩
  intro h hh hd'
  exact kleineKugeln_wahrscheinlichkeit P V hI rfl hh hd' f hS (hf h hh).1 (hf h hh).2
    (ae_restrict_of_ae hfd)

private theorem profil_umkehren {α : Type} [Fintype α] [PartialOrder α]
    (a b : α) {d lam : ℝ}
    (H : PaarProfil (polytopMass α) (fun t => t a-t b) d lam) :
    PaarProfil (polytopMass α) (fun t => t b-t a) d lam := by
  refine ⟨H.pos, ?_, ?_⟩
  · intro u hu; convert H.schwanz u hu using 3; ext t; simp [abs_sub_comm (t a) (t b)]
  · intro h hh hh'; convert H.kugel h hh hh' using 3; ext t; simp [abs_sub_comm (t a) (t b)]

private theorem klassensumme {ι : Type*} [Fintype ι] {N : ℕ} (j : ι → ℕ)
    (hbereich : ∀ z, j z ∈ Finset.Icc 1 N) (hzahl : ∀ i, (univ.filter (j · = i)).card ≤ 2)
    (f : ℕ → ℝ) (hf : ∀ i ∈ Finset.Icc 1 N, 0 ≤ f i) :
    (∑ z, f (j z)) ≤ 2 * ∑ i ∈ Finset.Icc 1 N, f i := by
  rw [← sum_fiberwise_of_maps_to' (fun z (_ : z ∈ Finset.univ) => hbereich z) f, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hzahl i) (hf i hi)

private theorem zwischen_teilmenge {α : Type} {k : ℕ} (m : Fin (k+1) → α)
    (x : Fin (k+1)) (y z : Fin k) :
    {t : α → ℝ | liegtZwischen x y z (bits m t) = true} ⊆
      {t | |t (m (x.succAbove z))-t (m x)| ≤ |t (m (x.succAbove y))-t (m x)|} := by
  intro t ht
  simp [liegtZwischen, bits] at ht
  change |t (m (x.succAbove z)) - t (m x)| ≤ |t (m (x.succAbove y)) - t (m x)|
  rcases ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁.le), abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂).le)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h₂.le), abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂).le)]
    linarith

/-- Schnittstelle für beide analytischen Wege, jeweils in der seltenen Orientierung. -/
def Profildaten (q : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (a b : α), a ≠ b →
    let P := polytopMass α
    let V : (α → ℝ) → ℝ := fun t => t b-t a
    Integrable V P ∧ (verteilung P V 0 ≤ q →
      PaarProfil P V |∫ t, V t ∂P| (log 2/(8*momentFaktor q)))

/-- Die Konstante wird vor der Wahl der Ordnung und aller Marken festgelegt. -/
theorem rangabstand_aus_profil (hk : MusterKopplung)
    (q : ℝ) (hq : 0 < q) (hq' : q < exp (-1)) (hd : Profildaten q) :
    ∃ G : ℝ, 0 < G ∧ Rangabstandsschranke q G := by
  classical
  let lam := log 2 / (8 * momentFaktor q)
  have hl : 0 < lam := div_pos (log_pos (by norm_num)) (mul_pos (by norm_num) (momentFaktor_pos hq hq'))
  refine ⟨1+2*4+16/lam, by positivity, ?_⟩
  intro α _ _ n m hm hs
  let P := polytopMass α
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
      PaarProfil P (fun t => t (m b)-t (m a)) |τ b-τ a| lam := by
    rcases min_le_iff.mp (hs a b hab) with h | h
    · have H := (hd α (m b) (m a) (hm.ne hab.symm)).2
        ((paarereignis hk m b a).trans_le h)
      rw [hmean b a, abs_sub_comm (τ a) (τ b)] at H
      exact profil_umkehren _ _ H
    · have H := (hd α (m a) (m b) (hm.ne hab)).2
        ((paarereignis hk m a b).trans_le h)
      rw [hmean] at H
      exact H
  have ht : Function.Injective τ := by
    intro a b he
    by_contra hn
    have hp := (prof a b hn).pos
    simp [he] at hp
  obtain ⟨x, y, j, hj, hcard⟩ := abstandsklassen n τ ht
  refine ⟨x, y, rangsumme (κ := 4) (by norm_num) hl (n+2) (by omega) ?_⟩
  intro u hu
  let f (i : ℕ) := 4*exp (-lam*u)+4*u/(i:ℝ)
  have hy := prof x (x.succAbove y) (Fin.succAbove_ne x y).symm
  rw [mittlererAbstand_eq_summe m hm x y]
  apply add_le_add_right
  calc
    _ ≤ ∑ z, f (j z) := by
      apply sum_le_sum
      intro z _
      rw [ereignis hk m (liegtZwischen x y z)]
      have hz := prof x (x.succAbove z) (Fin.succAbove_ne x z).symm
      exact zwischen P _ _ _ (zwischen_teilmenge m x y z) hy.pos
        (by exact_mod_cast (hj z).1 : (0:ℝ) < j z) hu (by norm_num : (0:ℝ) ≤ 4)
        (hj z).2.2 (hy.schwanz u hu.le) hz.kugel
    _ ≤ _ := klassensumme j (fun z => Finset.mem_Icc.mpr ⟨(hj z).1, by have := (hj z).2.1; omega⟩)
      hcard f (by intro i _; dsimp [f]; positivity)

theorem rangabstand_aus_geometrie (hk : MusterKopplung) (hd : Differenzdaten)
    (q : ℝ) (hq : 0 < q) (hq' : q < exp (-1)) :
    ∃ G : ℝ, 0 < G ∧ Rangabstandsschranke q G := by
  apply rangabstand_aus_profil hk q hq hq'
  intro α _ _ a b hab
  let _ := (hk α).1
  exact ⟨(hd α a b hab).1, profil_gerichtet hd hq hq' a b hab⟩

/-- Der vollständige entropische Schluss unter genau den beiden geometrischen Prädikaten. -/
theorem satz3_aus_geometrie (hk : MusterKopplung) (hd : Differenzdaten) : Satz3 :=
  satz3_aus_rangabstand (rangabstand_aus_geometrie hk hd)

end EntropiePerm.Satz3Beweis
