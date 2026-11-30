import EntropiePerm.KemenyIntervalle

/-! # Ungleichung (8): von Intervallen zu Abstandsgewichten

Ein Fenster entsteht durch Abschneiden von `l` Positionen links und `r` rechts.
Sein Koeffizient ist die gemischte Rückwärtsdifferenz des Abstandskerns. An
den beiden Außenkanten reduziert sie sich auf eine erste Differenz, an der
gemeinsamen Ecke auf den Funktionswert. Zweimaliges Teleskopieren rekonstruiert
für jedes Paar das Gewicht seines Abstands.
-/

namespace EntropiePerm

open Finset

private def randDifferenz (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0
  | n + 1 => g (n + 1) - g n

private lemma sum_randDifferenz (g : ℕ → ℝ) (n : ℕ) :
    ∑ u ∈ range (n + 1), randDifferenz g u = g n := by
  induction n with
  | zero => simp [randDifferenz]
  | succ n ih => rw [sum_range_succ, ih, randDifferenz]; ring

private lemma sum_bis (g : ℕ → ℝ) {n k : ℕ} (hn : n < k) :
    (∑ u ∈ range k, if u ≤ n then g u else 0) = ∑ u ∈ range (n + 1), g u := by
  rw [← sum_filter]
  have heq : (range k).filter (· ≤ n) = range (n + 1) := by
    ext u
    simp only [mem_filter, mem_range]
    omega
  rw [heq]

private def fensterGewicht (k : ℕ) (f : ℕ → ℝ) (l r : ℕ) : ℝ :=
  randDifferenz (fun u => randDifferenz (fun v => f (k - 1 - v - u)) r) l

private lemma fensterGewicht_nonneg {k l r : ℕ} (h : l + r + 1 < k) (f : ℕ → ℝ)
    (hpos : ∀ d, 0 ≤ f d)
    (hfall : ∀ d, 1 ≤ d → f (d + 1) ≤ f d)
    (hkonv : ∀ d, 1 ≤ d → f (d + 1) - f (d + 2) ≤ f d - f (d + 1)) :
    0 ≤ fensterGewicht k f l r := by
  cases l with
  | zero =>
    cases r with
    | zero => exact hpos _
    | succ r =>
      simp only [fensterGewicht, randDifferenz, Nat.sub_zero]
      have heq : k - 1 - r = (k - 1 - (r + 1)) + 1 := by omega
      rw [heq]
      exact sub_nonneg.mpr (hfall _ (by omega))
  | succ l =>
    cases r with
    | zero =>
      simp only [fensterGewicht, randDifferenz, Nat.sub_zero]
      have heq : k - 1 - l = (k - 1 - (l + 1)) + 1 := by omega
      rw [heq]
      exact sub_nonneg.mpr (hfall _ (by omega))
    | succ r =>
      simp only [fensterGewicht, randDifferenz]
      let d := k - 1 - (r + 1) - (l + 1)
      have h1 : k - 1 - r - (l + 1) = d + 1 := by dsimp [d]; omega
      have h2 : k - 1 - (r + 1) - l = d + 1 := by dsimp [d]; omega
      have h3 : k - 1 - r - l = d + 2 := by dsimp [d]; omega
      rw [h1, h2, h3]
      exact sub_nonneg.mpr (hkonv d (by dsimp [d]; omega))

private lemma gewichte_rekonstruieren (k : ℕ) (f : ℕ → ℝ) (i j : Fin k) :
    (∑ r ∈ range k, if r ≤ k - 1 - j.val then
      ∑ l ∈ range k, if l ≤ i.val then fensterGewicht k f l r else 0
      else 0) = f (j.val - i.val) := by
  rw [sum_bis _ (by have := j.isLt; omega)]
  simp only [sum_bis _ i.isLt, fensterGewicht, sum_randDifferenz]
  congr 1
  have := j.isLt
  omega

/-- Endliche Intervallzerlegung für jedes nichtnegative, ab Abstand eins fallende
und diskret konvexe Gewicht. -/
theorem ungleichung8 (k : ℕ) (c : Fin k → Fin k → ℝ) (f : ℕ → ℝ)
    (hint : ∀ lo hi : Fin k, 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      if lo ≤ i ∧ i < j ∧ j ≤ hi then c i j else 0)
    (hpos : ∀ D, 0 ≤ f D)
    (hfall : ∀ D, 1 ≤ D → f (D + 1) ≤ f D)
    (hkonv : ∀ D, 1 ≤ D → f (D + 1) - f (D + 2) ≤ f D - f (D + 1)) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, if i < j then c i j * f (j.val - i.val) else 0 := by
  let term (r l : ℕ) (i j : Fin k) : ℝ :=
    if l ≤ i.val ∧ i < j ∧ r ≤ k - 1 - j.val then c i j * fensterGewicht k f l r else 0
  have hwindow (r l : ℕ) (hr : r < k) (hl : l < k) :
      0 ≤ ∑ i, ∑ j, term r l i j := by
    by_cases h : l + r + 1 < k
    · let lo : Fin k := ⟨l, hl⟩
      let hi : Fin k := ⟨k - 1 - r, by omega⟩
      have eq : (∑ i, ∑ j, term r l i j) =
          (∑ i, ∑ j, if lo ≤ i ∧ i < j ∧ j ≤ hi then c i j else 0) *
          fensterGewicht k f l r := by
        simp only [sum_mul]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have hright : r ≤ k - 1 - j.val ↔ j ≤ hi := by
          change _ ↔ j.val ≤ k - 1 - r
          have := j.isLt
          omega
        change (if l ≤ i.val ∧ i < j ∧ r ≤ k - 1 - j.val then _ else _) = _
        have hcut : (l ≤ i.val ∧ i < j ∧ r ≤ k - 1 - j.val) ↔
            lo ≤ i ∧ i < j ∧ j ≤ hi :=
          and_congr Iff.rfl (and_congr Iff.rfl hright)
        by_cases hmem : lo ≤ i ∧ i < j ∧ j ≤ hi
        · simp [hcut.mpr hmem, hmem]
        · have hnot : ¬ (l ≤ i.val ∧ i < j ∧ r ≤ k - 1 - j.val) :=
            fun h' => hmem (hcut.mp h')
          simp only [hnot, hmem, ↓reduceIte, zero_mul]
      rw [eq]
      exact mul_nonneg (hint lo hi) (fensterGewicht_nonneg h f hpos hfall hkonv)
    · have hempty (i j : Fin k) : ¬ (l ≤ i.val ∧ i < j ∧ r ≤ k - 1 - j.val) := by
        have := j.isLt
        simp only [Fin.lt_def]
        omega
      simp [term, hempty]
  have hpair (i j : Fin k) : (∑ r ∈ range k, ∑ l ∈ range k, term r l i j) =
      if i < j then c i j * f (j.val - i.val) else 0 := by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      rw [← gewichte_rekonstruieren k f i j, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r ≤ k - 1 - j.val
      · simp only [hr, ↓reduceIte, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        by_cases hl : l ≤ i.val <;> simp [term, hl, hij, hr]
      · simp [term, hr]
    · simp [term, hij]
  have hsum : 0 ≤ ∑ r ∈ range k, ∑ l ∈ range k, ∑ i, ∑ j, term r l i j :=
    sum_nonneg fun r hr => sum_nonneg fun l hl => hwindow r l (mem_range.mp hr) (mem_range.mp hl)
  calc
    0 ≤ ∑ r ∈ range k, ∑ l ∈ range k, ∑ i, ∑ j, term r l i j := hsum
    _ = ∑ r ∈ range k, ∑ i, ∑ j, ∑ l ∈ range k, term r l i j := by
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm (s := range k) (t := univ)]
      exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ j, ∑ r ∈ range k, ∑ l ∈ range k, term r l i j := by
      rw [sum_comm (s := range k) (t := univ)]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => hpair i j

namespace Kemeny

/-- Eine einzige Kemeny-Referenz liefert (8) für alle geeigneten Abstandsgewichte. -/
theorem ungleichung8_kemeny {k : ℕ} (p : Word k → ℝ) (hp : IsLaw p) :
    ∃ ρ : Equiv.Perm (Fin k), IstKemeny p ρ ∧
      ∀ f : ℕ → ℝ, (∀ d, 0 ≤ f d) → (∀ d, 1 ≤ d → f (d + 1) ≤ f d) →
      (∀ d, 1 ≤ d → f (d + 1) - f (d + 2) ≤ f d - f (d + 1)) →
      0 ≤ ∑ i : Fin k, ∑ j : Fin k, if i < j then
        (abweichung p ρ i j - 2 * abweichung p ρ i j ^ 2) * f (j.val - i.val) else 0 := by
  obtain ⟨ρ, hρ⟩ := exists_kemeny p
  refine ⟨ρ, hρ, fun f hpos hfall hkonv => ?_⟩
  exact ungleichung8 k _ f (intervall_ungleichung p hp ρ hρ) hpos hfall hkonv

/-- Gleichung (8) in der zweiseitigen Schreibweise des Manuskripts. -/
theorem ungleichung8_manuskript {k : ℕ} (p : Word k → ℝ) (hp : IsLaw p) :
    ∃ ρ : Equiv.Perm (Fin k), IstKemeny p ρ ∧
      ∀ f : ℕ → ℝ, (∀ d, 0 ≤ f d) → (∀ d, 1 ≤ d → f (d + 1) ≤ f d) →
      (∀ d, 1 ≤ d → f (d + 1) - f (d + 2) ≤ f d - f (d + 1)) →
      2 * (∑ i : Fin k, ∑ j : Fin k, if i < j then
        abweichung p ρ i j ^ 2 * f (j.val - i.val) else 0) ≤
          ∑ i : Fin k, ∑ j : Fin k, if i < j then
            abweichung p ρ i j * f (j.val - i.val) else 0 := by
  obtain ⟨ρ, hρ, hf⟩ := ungleichung8_kemeny p hp
  refine ⟨ρ, hρ, fun f hpos hfall hkonv => sub_nonneg.mp ?_⟩
  apply le_of_le_of_eq (hf f hpos hfall hkonv)
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    ring
  · simp [hij]

end Kemeny

#print axioms ungleichung8
#print axioms Kemeny.ungleichung8_kemeny
#print axioms Kemeny.ungleichung8_manuskript

end EntropiePerm
