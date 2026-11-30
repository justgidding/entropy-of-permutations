import EntropiePerm.Lemma2
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ungleichung (7): eine Kemeny-Referenz für alle Intervalle zugleich

Bezeichnungen. Ein Wort ist `σ : Word k`, und `σ a` ist die Position des Namens `a`
im gezogenen Wort. Eine Referenz ist `ρ : Equiv.Perm (Fin k)`, und `ρ i` ist der
**Name an der Referenzposition `i`**. Für Referenzpositionen `i, j` ist

  `abweichung p ρ i j = P(Name ρ i steht im Wort vor Name ρ j) - 1/2`,

also die gerichtete Abweichung `b_ij` des Manuskripts (Abschnitt 4).

Hauptaussage `ungleichung7`: zu jedem Gesetz gibt es **eine** Referenz `ρ`, so dass
für alle `lo hi : Fin k` gleichzeitig
  `0 ≤ ∑_{lo ≤ i < j ≤ hi} (b_ij - 2 b_ij²)`.
Die Referenz wird vor den Intervallen gewählt (`∃ ρ, ∀ lo hi`).
-/

open Finset

namespace EntropiePerm
namespace Kemeny

variable {k : ℕ}

/-! ## Begriffe -/

/-- Gerichtete Abweichung `b_ij`; `i`, `j` sind Referenzpositionen, `ρ i`, `ρ j` die Namen dort. -/
noncomputable def abweichung (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) (i j : Fin k) : ℝ :=
  prBefore p (ρ i) (ρ j) - 1 / 2

/-- Summe der Abweichungen aller in der Referenz vorwärts gerichteten Paare. -/
noncomputable def punktzahl (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, if i < j then abweichung p ρ i j else 0

/-- Gewichtete Kemeny-Ordnung: die Referenz maximiert die Punktzahl. -/
def IstKemeny (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) : Prop :=
  ∀ ρ' : Equiv.Perm (Fin k), punktzahl p ρ' ≤ punktzahl p ρ

/-- Linke Seite von (7) für das Intervall der Referenzpositionen `lo, …, hi`. -/
noncomputable def intervallSumme (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) (lo hi : Fin k) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k,
    if lo ≤ i ∧ i < j ∧ j ≤ hi then abweichung p ρ i j - 2 * abweichung p ρ i j ^ 2 else 0

/-- Beide Referenzpositionen liegen im Intervall. -/
def beide (lo hi x y : Fin k) : Prop := (lo ≤ x ∧ x ≤ hi) ∧ (lo ≤ y ∧ y ≤ hi)

instance (lo hi x y : Fin k) : Decidable (beide lo hi x y) := by
  unfold beide; infer_instance

/-! ## Vergleichswahrscheinlichkeiten -/

theorem prBefore_self (p : Word k → ℝ) (a : Fin k) : prBefore p a a = 0 := by
  simp [prBefore]

theorem prBefore_add (p : Word k → ℝ) (hp : IsLaw p) {a b : Fin k} (h : a ≠ b) :
    prBefore p a b + prBefore p b a = 1 := by
  classical
  unfold prBefore
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← hp.2]
  refine sum_congr rfl fun σ _ => ?_
  have hne : σ a ≠ σ b := σ.injective.ne h
  rcases lt_or_gt_of_ne hne with h1 | h1
  · simp [h1, not_lt_of_gt h1]
  · simp [h1, not_lt_of_gt h1]

/-- Antisymmetrie der Abweichung für verschiedene Referenzpositionen. -/
theorem abweichung_swap (p : Word k → ℝ) (hp : IsLaw p) (ρ : Equiv.Perm (Fin k))
    {i j : Fin k} (h : i ≠ j) : abweichung p ρ j i = -abweichung p ρ i j := by
  have := prBefore_add p hp (ρ.injective.ne h)
  unfold abweichung
  linarith

/-- Umkehrwahrscheinlichkeit `p_ij` aus Lemma 2 gleich `1/2 - b_ij`. -/
theorem umkehr_eq (p : Word k → ℝ) (hp : IsLaw p) (ρ : Equiv.Perm (Fin k))
    {i j : Fin k} (h : i ≠ j) : prBefore p (ρ j) (ρ i) = 1 / 2 - abweichung p ρ i j := by
  have := prBefore_add p hp (ρ.injective.ne h)
  unfold abweichung
  linarith

/-! ## Existenz einer Kemeny-Ordnung -/

theorem exists_kemeny (p : Word k → ℝ) : ∃ ρ : Equiv.Perm (Fin k), IstKemeny p ρ := by
  obtain ⟨ρ, -, h⟩ := Finset.exists_max_image (univ : Finset (Equiv.Perm (Fin k)))
    (punktzahl p) univ_nonempty
  exact ⟨ρ, fun ρ' => h ρ' (mem_univ _)⟩

/-! ## Umsortieren nach einem injektiven Schlüssel -/

/-- Sortiert man die Referenzpositionen nach einem injektiven Schlüssel `K` um, so zählt
die Punktzahl der neuen Referenz genau die Paare, die `K` vorwärts richtet. -/
theorem punktzahl_sort (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) (K : Fin k → ℕ)
    (hK : Function.Injective K) :
    punktzahl p (ρ * Tuple.sort K) =
      ∑ x : Fin k, ∑ y : Fin k, if K x < K y then abweichung p ρ x y else 0 := by
  have hs : StrictMono (K ∘ Tuple.sort K) :=
    (Tuple.monotone_sort K).strictMono_of_injective (hK.comp (Tuple.sort K).injective)
  have hlt : ∀ i j : Fin k, K (Tuple.sort K i) < K (Tuple.sort K j) ↔ i < j :=
    fun i j => hs.lt_iff_lt
  calc punktzahl p (ρ * Tuple.sort K)
      = ∑ i : Fin k, ∑ j : Fin k, if K (Tuple.sort K i) < K (Tuple.sort K j) then
          abweichung p ρ (Tuple.sort K i) (Tuple.sort K j) else 0 := by
        unfold punktzahl
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [hlt, abweichung, Equiv.Perm.mul_apply]
    _ = ∑ x : Fin k, ∑ j : Fin k, if K x < K (Tuple.sort K j) then
          abweichung p ρ x (Tuple.sort K j) else 0 :=
        Equiv.sum_comp (Tuple.sort K) (fun x => ∑ j : Fin k,
          if K x < K (Tuple.sort K j) then abweichung p ρ x (Tuple.sort K j) else 0)
    _ = _ := sum_congr rfl fun x _ =>
        Equiv.sum_comp (Tuple.sort K) (fun y => if K x < K y then abweichung p ρ x y else 0)

theorem kemeny_schluessel {p : Word k → ℝ} {ρ : Equiv.Perm (Fin k)} (hρ : IstKemeny p ρ)
    (K : Fin k → ℕ) (hK : Function.Injective K) :
    (∑ x : Fin k, ∑ y : Fin k, if K x < K y then abweichung p ρ x y else 0) ≤ punktzahl p ρ := by
  rw [← punktzahl_sort p ρ K hK]
  exact hρ _

/-- Schlüssel zum Wort `σ`: Positionen links vom Intervall behalten ihren Platz,
im Intervall entscheidet die Wortposition des dortigen Namens, rechts bleibt alles stehen. -/
def schluessel (ρ : Equiv.Perm (Fin k)) (lo hi : Fin k) (σ : Word k) (x : Fin k) : ℕ :=
  if x.val < lo.val then x.val
  else if x.val ≤ hi.val then k + (σ (ρ x)).val
  else 2 * k + x.val

theorem schluessel_injective (ρ : Equiv.Perm (Fin k)) (lo hi : Fin k) (σ : Word k) :
    Function.Injective (schluessel ρ lo hi σ) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  have hsx := (σ (ρ x)).isLt
  have hsy := (σ (ρ y)).isLt
  unfold schluessel at h
  split_ifs at h <;>
    first
    | exact Fin.ext (by omega)
    | exact ρ.injective (σ.injective (Fin.ext (by omega)))

/-- Der Schlüssel ordnet zwei Positionen des Intervalls wie das Wort die Namen dort,
und jedes andere Paar wie die alte Referenz. -/
theorem schluessel_lt (ρ : Equiv.Perm (Fin k)) (lo hi : Fin k) (σ : Word k) (x y : Fin k) :
    schluessel ρ lo hi σ x < schluessel ρ lo hi σ y ↔
      if beide lo hi x y then σ (ρ x) < σ (ρ y) else x < y := by
  have hx := x.isLt
  have hy := y.isLt
  have hsx := (σ (ρ x)).isLt
  have hsy := (σ (ρ y)).isLt
  unfold schluessel beide
  simp only [Fin.lt_def, Fin.le_def]
  split_ifs <;> omega

/-! ## Symmetrisieren einer Doppelsumme -/

theorem sum_sym (G : Fin k → Fin k → ℝ) (h0 : ∀ x, G x x = 0) :
    ∑ x : Fin k, ∑ y : Fin k, G x y =
      ∑ x : Fin k, ∑ y : Fin k, if x < y then G x y + G y x else 0 := by
  have h : ∀ x y : Fin k,
      G x y = (if x < y then G x y else 0) + (if y < x then G x y else 0) := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst h
      simp [h0]
    · simp [h, not_lt_of_gt h]
  calc ∑ x : Fin k, ∑ y : Fin k, G x y
      = ∑ x : Fin k, ∑ y : Fin k,
          ((if x < y then G x y else 0) + (if y < x then G x y else 0)) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => h x y
    _ = (∑ x : Fin k, ∑ y : Fin k, if x < y then G x y else 0) +
          ∑ x : Fin k, ∑ y : Fin k, if y < x then G x y else 0 := by
        simp only [sum_add_distrib]
    _ = (∑ x : Fin k, ∑ y : Fin k, if x < y then G x y else 0) +
          ∑ x : Fin k, ∑ y : Fin k, if x < y then G y x else 0 := by
        congr 1
        exact sum_comm
    _ = _ := by
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        split_ifs <;> simp

/-! ## Die Intervallungleichung für jede Kemeny-Ordnung -/

/-- Jede Kemeny-Ordnung erfüllt (7) auf jedem ihrer Intervalle. -/
theorem intervall_ungleichung (p : Word k → ℝ) (hp : IsLaw p) (ρ : Equiv.Perm (Fin k))
    (hρ : IstKemeny p ρ) (lo hi : Fin k) : 0 ≤ intervallSumme p ρ lo hi := by
  classical
  -- Schritt 1: für jedes Wort σ ist die nach σ im Intervall umsortierte Referenz nicht besser.
  have h1 : ∀ σ : Word k,
      (∑ x : Fin k, ∑ y : Fin k, if beide lo hi x y then
          (if σ (ρ x) < σ (ρ y) then abweichung p ρ x y else 0)
        else (if x < y then abweichung p ρ x y else 0)) ≤ punktzahl p ρ := by
    intro σ
    have h := kemeny_schluessel hρ (schluessel ρ lo hi σ) (schluessel_injective ρ lo hi σ)
    refine le_of_eq_of_le (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_) h
    simp only [schluessel_lt]
    by_cases hA : beide lo hi x y
    · simp only [ite_eq_left hA]
    · simp only [ite_eq_right hA]
  -- Schritt 2: Mittelung über eine unabhängige Ziehung σ aus dem Gesetz.
  have h2 : (∑ x : Fin k, ∑ y : Fin k, if beide lo hi x y then
          prBefore p (ρ x) (ρ y) * abweichung p ρ x y
        else (if x < y then abweichung p ρ x y else 0)) ≤ punktzahl p ρ := by
    have hsum : (∑ σ : Word k, p σ * ∑ x : Fin k, ∑ y : Fin k, if beide lo hi x y then
          (if σ (ρ x) < σ (ρ y) then abweichung p ρ x y else 0)
        else (if x < y then abweichung p ρ x y else 0)) ≤ punktzahl p ρ := by
      calc _ ≤ ∑ σ : Word k, p σ * punktzahl p ρ :=
            sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h1 σ) (hp.1 σ)
        _ = punktzahl p ρ := by rw [← sum_mul, hp.2, one_mul]
    refine le_of_eq_of_le (Eq.symm ?_) hsum
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    by_cases hA : beide lo hi x y
    · simp only [ite_eq_left hA]
      rw [prBefore, sum_filter, sum_mul]
      refine sum_congr rfl fun σ _ => ?_
      split_ifs <;> simp
    · simp only [ite_eq_right hA]
      rw [← sum_mul, hp.2, one_mul]
  -- Schritt 3: innerhalb des Intervalls liefert jedes Paar zusammen 2 b².
  have h3 : (∑ x : Fin k, ∑ y : Fin k, if beide lo hi x y then
          prBefore p (ρ x) (ρ y) * abweichung p ρ x y else 0) =
      ∑ x : Fin k, ∑ y : Fin k, if x < y then
          (if beide lo hi x y then 2 * abweichung p ρ x y ^ 2 else 0) else 0 := by
    rw [sum_sym _ (fun x => by simp [prBefore_self])]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : x < y
    · have hadd := prBefore_add p hp (ρ.injective.ne hxy.ne)
      by_cases hA : beide lo hi x y
      · have hA' : beide lo hi y x := ⟨hA.2, hA.1⟩
        simp only [ite_eq_left hxy, ite_eq_left hA, ite_eq_left hA', abweichung]
        have hrev : prBefore p (ρ y) (ρ x) = 1 - prBefore p (ρ x) (ρ y) := by linarith
        rw [hrev]
        ring
      · have hA' : ¬beide lo hi y x := fun h => hA ⟨h.2, h.1⟩
        simp only [ite_eq_left hxy, ite_eq_right hA, ite_eq_right hA', add_zero]
    · simp only [ite_eq_right hxy]
  -- Schritt 4: Zusammensetzen.
  have h4 : intervallSumme p ρ lo hi =
      (punktzahl p ρ - ∑ x : Fin k, ∑ y : Fin k, if beide lo hi x y then
          prBefore p (ρ x) (ρ y) * abweichung p ρ x y
        else (if x < y then abweichung p ρ x y else 0)) +
      ((∑ x : Fin k, ∑ y : Fin k, if beide lo hi x y then
          prBefore p (ρ x) (ρ y) * abweichung p ρ x y else 0) -
        ∑ x : Fin k, ∑ y : Fin k, if x < y then
          (if beide lo hi x y then 2 * abweichung p ρ x y ^ 2 else 0) else 0) := by
    unfold intervallSumme punktzahl
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : x < y
    · by_cases hA : beide lo hi x y
      · have hc : lo ≤ x ∧ x < y ∧ y ≤ hi := ⟨hA.1.1, hxy, hA.2.2⟩
        simp only [ite_eq_left hxy, ite_eq_left hA, ite_eq_left hc]
        ring
      · have hc : ¬(lo ≤ x ∧ x < y ∧ y ≤ hi) := fun h =>
          hA ⟨⟨h.1, h.2.1.le.trans h.2.2⟩, ⟨h.1.trans h.2.1.le, h.2.2⟩⟩
        simp only [ite_eq_left hxy, ite_eq_right hA, ite_eq_right hc]
        ring
    · have hc : ¬(lo ≤ x ∧ x < y ∧ y ≤ hi) := fun h => hxy h.2.1
      by_cases hA : beide lo hi x y
      · simp only [ite_eq_right hxy, ite_eq_left hA, ite_eq_right hc]
        ring
      · simp only [ite_eq_right hxy, ite_eq_right hA, ite_eq_right hc]
        ring
  rw [h4, h3, sub_self, add_zero]
  linarith

/-! ## Hauptaussage -/

/-- Manuskript (7): eine einzige Referenz, die für alle zusammenhängenden Intervalle
ihrer Positionen zugleich funktioniert. Ausgeschrieben ohne Hilfsbegriffe. -/
def Ungleichung7 : Prop :=
  ∀ (k : ℕ) (p : Word k → ℝ), IsLaw p →
    ∃ ρ : Equiv.Perm (Fin k), ∀ lo hi : Fin k,
      0 ≤ ∑ i : Fin k, ∑ j : Fin k,
        if lo ≤ i ∧ i < j ∧ j ≤ hi then
          (prBefore p (ρ i) (ρ j) - 1 / 2) - 2 * (prBefore p (ρ i) (ρ j) - 1 / 2) ^ 2
        else 0

theorem ungleichung7 : Ungleichung7 := by
  intro k p hp
  obtain ⟨ρ, hρ⟩ := exists_kemeny p
  exact ⟨ρ, fun lo hi => intervall_ungleichung p hp ρ hρ lo hi⟩

/-- Dieselbe Aussage mit benannter Kemeny-Eigenschaft: die Referenz maximiert die
Punktzahl, und (7) gilt für alle Intervalle zugleich. -/
theorem ungleichung7_kemeny (p : Word k → ℝ) (hp : IsLaw p) :
    ∃ ρ : Equiv.Perm (Fin k), IstKemeny p ρ ∧ ∀ lo hi : Fin k, 0 ≤ intervallSumme p ρ lo hi := by
  obtain ⟨ρ, hρ⟩ := exists_kemeny p
  exact ⟨ρ, hρ, fun lo hi => intervall_ungleichung p hp ρ hρ lo hi⟩

/-! ## Lemma 2 für eine beliebige Referenz

`lemma2` ist für die Referenz `(0, …, k-1)` formuliert. Für den Anschluss an (7) wird
dieselbe Schranke für die Referenz `ρ` gebraucht. Sie folgt durch Umbenennen. -/

/-- Gesetz nach Umbenennen: der neue Name `i` ist der alte Name `ρ i`. -/
noncomputable def umbenannt (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) : Word k → ℝ :=
  fun σ => p (σ * ρ⁻¹)

theorem umbenannt_law {p : Word k → ℝ} (hp : IsLaw p) (ρ : Equiv.Perm (Fin k)) :
    IsLaw (umbenannt p ρ) := by
  refine ⟨fun σ => hp.1 _, ?_⟩
  rw [← hp.2]
  exact Equiv.sum_comp (Equiv.mulRight ρ⁻¹) p

theorem entropy_umbenannt (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) :
    entropy (umbenannt p ρ) = entropy p :=
  Equiv.sum_comp (Equiv.mulRight ρ⁻¹) (fun σ => Real.negMulLog (p σ))

theorem prBefore_umbenannt (p : Word k → ℝ) (ρ : Equiv.Perm (Fin k)) (i j : Fin k) :
    prBefore (umbenannt p ρ) i j = prBefore p (ρ i) (ρ j) := by
  classical
  unfold prBefore umbenannt
  rw [sum_filter, sum_filter]
  rw [← Equiv.sum_comp (Equiv.mulRight ρ)
    (fun σ : Word k => if σ i < σ j then p (σ * ρ⁻¹) else 0)]
  refine sum_congr rfl fun σ _ => ?_
  simp [Equiv.Perm.mul_apply]

/-- Lemma 2, Gleichung (6), für die Referenz `ρ`. Der Faktor vor `v_a` ist die
Wahrscheinlichkeit, dass der Name an der späteren Referenzposition `j` im Wort vor
dem Namen an der früheren Position `i` steht. -/
theorem lemma2_referenz (k : ℕ) (p : Word k → ℝ) (hp : IsLaw p) (ρ : Equiv.Perm (Fin k))
    (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) :
    entropy p ≤ ∑ i : Fin k, ∑ j : Fin k,
      if i < j then
        uGewicht a (j.val - i.val) + prBefore p (ρ j) (ρ i) * vGewicht a (j.val - i.val)
      else 0 := by
  have h := lemma2 k (umbenannt p ρ) (umbenannt_law hp ρ) a ha ha'
  rw [entropy_umbenannt] at h
  simpa only [prBefore_umbenannt] using h

#print axioms ungleichung7
#print axioms ungleichung7_kemeny
#print axioms intervall_ungleichung
#print axioms lemma2_referenz

end Kemeny
end EntropiePerm
