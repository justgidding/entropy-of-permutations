/-
Ranggewichte aus Abschnitt 1 (Seite 2) des Manuskripts „Entropie verzerrter Permutationen“.

Ränge sind `r ∈ Finset.Icc 1 q`, Schwellen `j ∈ Finset.Icc 1 (q - 1)`, wie im Manuskript.
Die beobachteten Bits sind `D : ℕ → Bool`; `D j = true` steht für die Antwort „R > j“.
-/
import Mathlib

open Finset Polynomial

namespace EntropiePerm

/-- Zwischenpunkt `x_j`: `j + a` bei `D_j = 1`, sonst `j + 1 - a`. -/
noncomputable def node (a : ℝ) (D : ℕ → Bool) (j : ℕ) : ℝ :=
  if D j then (j : ℝ) + a else (j : ℝ) + 1 - a

/-- Ranggewicht `v_r = ∏_{j=1}^{q-1} (r - x_j) / ∏_{i ≠ r} (r - i)`. -/
noncomputable def rankWeight (q : ℕ) (a : ℝ) (D : ℕ → Bool) (r : ℕ) : ℝ :=
  (∏ j ∈ Icc 1 (q - 1), ((r : ℝ) - node a D j)) /
    ∏ i ∈ (Icc 1 q).erase r, ((r : ℝ) - (i : ℝ))

/-- Die ganze Zahl, mit der der Zählerfaktor zur Schwelle `j` gepaart wird:
`j` für `j < r`, sonst `j + 1`. -/
def partner (r j : ℕ) : ℕ := if j < r then j else j + 1

/-- Nennerbetrag `d` des Faktors zur Schwelle `j`. -/
def dist (r j : ℕ) : ℕ := if j < r then r - j else j + 1 - r

/-- Einzelfaktor von `v_r` zur Schwelle `j`. -/
noncomputable def factor (a : ℝ) (D : ℕ → Bool) (r j : ℕ) : ℝ :=
  ((r : ℝ) - node a D j) / ((r : ℝ) - (partner r j : ℝ))

/-- **Normierung** für jedes `q ≥ 1` und beliebige Bits: die Ranggewichte summieren sich zu eins.
Es wird weder `0 < a < 1/2` noch eine Annahme an die Bits gebraucht. -/
theorem sum_rankWeight (q : ℕ) (hq : 1 ≤ q) (a : ℝ) (D : ℕ → Bool) :
    ∑ r ∈ Icc 1 q, rankWeight q a D r = 1 := by
  classical
  set P : ℝ[X] := ∏ j ∈ Icc 1 (q - 1), (X - C (node a D j)) with hP
  have hmonic : P.Monic := monic_prod_X_sub_C _ _
  have hnat : P.natDegree = q - 1 := by
    rw [hP, natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C _)]
    simp
  have hcard : (Icc 1 q).card = q := by simp
  have hdeg : P.degree < ((Icc 1 q).card : WithBot ℕ) := by
    rw [degree_eq_natDegree hmonic.ne_zero, hnat, hcard]
    exact_mod_cast Nat.sub_lt hq Nat.one_pos
  have hinj : Set.InjOn (fun i : ℕ => (i : ℝ)) (Icc 1 q : Finset ℕ) :=
    Nat.cast_injective.injOn
  have key := Lagrange.coeff_eq_sum (s := Icc 1 q) (v := fun i : ℕ => (i : ℝ)) hinj hdeg
  rw [hcard] at key
  have hcoeff : P.coeff (q - 1) = 1 := by
    have := hmonic.coeff_natDegree
    rwa [hnat] at this
  rw [hcoeff] at key
  rw [key]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [rankWeight, hP, eval_prod]

/-- Der Nenner von `v_r`, nach Schwellen umsortiert: `i = j` für `j < r`, `i = j + 1` sonst. -/
theorem prod_erase_eq_prod_partner (q r : ℕ) (hr : r ∈ Icc 1 q) :
    ∏ i ∈ (Icc 1 q).erase r, ((r : ℝ) - (i : ℝ)) =
      ∏ j ∈ Icc 1 (q - 1), ((r : ℝ) - (partner r j : ℝ)) := by
  rw [mem_Icc] at hr
  symm
  refine Finset.prod_nbij' (fun j => partner r j) (fun i => if i < r then i else i - 1)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc] at hj
    simp only [partner, mem_erase, mem_Icc]
    split_ifs <;> omega
  · intro i hi
    simp only [mem_erase, mem_Icc] at hi
    simp only [mem_Icc]
    split_ifs <;> omega
  · intro j hj
    simp only [mem_Icc] at hj
    simp only [partner]
    split_ifs <;> omega
  · intro i hi
    simp only [mem_erase, mem_Icc] at hi
    simp only [partner]
    split_ifs <;> omega
  · intro j _
    rfl

/-- `v_r` ist das Produkt der Einzelfaktoren über alle Schwellen. -/
theorem rankWeight_eq_prod_factor (q : ℕ) (a : ℝ) (D : ℕ → Bool) (r : ℕ) (hr : r ∈ Icc 1 q) :
    rankWeight q a D r = ∏ j ∈ Icc 1 (q - 1), factor a D r j := by
  simp only [rankWeight, factor]
  rw [prod_erase_eq_prod_partner q r hr, Finset.prod_div_distrib]

theorem one_le_dist (r j : ℕ) : 1 ≤ dist r j := by
  simp only [dist]
  split_ifs <;> omega

/-- **Zuordnung der Faktoren zu richtigen und falschen Bits.** Die richtige Antwort zur Schwelle
`j` beim wahren Rang `r` ist `decide (j < r)`. Bei richtiger Antwort ist der Faktor `1 - a/d`,
bei falscher `1 - (1 - a)/d`, mit `d = dist r j`. -/
theorem factor_eq (a : ℝ) (D : ℕ → Bool) (r j : ℕ) :
    factor a D r j =
      if D j = decide (j < r) then 1 - a / (dist r j : ℝ) else 1 - (1 - a) / (dist r j : ℝ) := by
  have hd := one_le_dist r j
  have hd0 : (dist r j : ℝ) ≠ 0 := by positivity
  by_cases hjr : j < r
  · have hcast : (dist r j : ℝ) = (r : ℝ) - (j : ℝ) := by
      simp only [dist, hjr, ite_true]
      exact Nat.cast_sub hjr.le
    have hne : (r : ℝ) - (j : ℝ) ≠ 0 := by rw [← hcast]; exact hd0
    cases hD : D j
    · have h1 : factor a D r j = ((r : ℝ) - ((j : ℝ) + 1 - a)) / ((r : ℝ) - (j : ℝ)) := by
        simp [factor, node, partner, hD, hjr]
      have h2 : (if false = decide (j < r) then 1 - a / (dist r j : ℝ)
          else 1 - (1 - a) / (dist r j : ℝ)) = 1 - (1 - a) / ((r : ℝ) - (j : ℝ)) := by
        simp [hjr, hcast]
      rw [h1, h2]
      field_simp
      ring
    · have h1 : factor a D r j = ((r : ℝ) - ((j : ℝ) + a)) / ((r : ℝ) - (j : ℝ)) := by
        simp [factor, node, partner, hD, hjr]
      have h2 : (if true = decide (j < r) then 1 - a / (dist r j : ℝ)
          else 1 - (1 - a) / (dist r j : ℝ)) = 1 - a / ((r : ℝ) - (j : ℝ)) := by
        simp [hjr, hcast]
      rw [h1, h2]
      field_simp
      ring
  · have hrj : r ≤ j := not_lt.mp hjr
    have hcast : (dist r j : ℝ) = (j : ℝ) + 1 - (r : ℝ) := by
      simp only [dist, hjr, ite_false]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hne : (j : ℝ) + 1 - (r : ℝ) ≠ 0 := by rw [← hcast]; exact hd0
    have hne' : (r : ℝ) - ((j : ℝ) + 1) ≠ 0 := by
      intro h; apply hne; linarith
    cases hD : D j
    · have h1 : factor a D r j = ((r : ℝ) - ((j : ℝ) + 1 - a)) / ((r : ℝ) - ((j : ℝ) + 1)) := by
        simp [factor, node, partner, hD, hjr]
      have h2 : (if false = decide (j < r) then 1 - a / (dist r j : ℝ)
          else 1 - (1 - a) / (dist r j : ℝ)) = 1 - a / ((j : ℝ) + 1 - (r : ℝ)) := by
        simp [hjr, hcast]
      rw [h1, h2]
      field_simp
      ring
    · have h1 : factor a D r j = ((r : ℝ) - ((j : ℝ) + a)) / ((r : ℝ) - ((j : ℝ) + 1)) := by
        simp [factor, node, partner, hD, hjr]
      have h2 : (if true = decide (j < r) then 1 - a / (dist r j : ℝ)
          else 1 - (1 - a) / (dist r j : ℝ)) = 1 - (1 - a) / ((j : ℝ) + 1 - (r : ℝ)) := by
        simp [hjr, hcast]
      rw [h1, h2]
      field_simp
      ring

theorem factor_pos (a : ℝ) (ha : 0 < a) (ha' : a < 1) (D : ℕ → Bool) (r j : ℕ) :
    0 < factor a D r j := by
  rw [factor_eq a D r j]
  have hd : (1 : ℝ) ≤ (dist r j : ℝ) := by exact_mod_cast one_le_dist r j
  have hdpos : (0 : ℝ) < (dist r j : ℝ) := by linarith
  split_ifs
  · have : a / (dist r j : ℝ) < 1 := by
      rw [div_lt_one hdpos]; linarith
    linarith
  · have : (1 - a) / (dist r j : ℝ) < 1 := by
      rw [div_lt_one hdpos]; linarith
    linarith

/-- **Positivität** für jedes `q ≥ 1`, jeden Rang `r ∈ {1, …, q}` und beliebige Bits.
Es genügt `0 < a < 1`. -/
theorem rankWeight_pos (q : ℕ) (a : ℝ) (ha : 0 < a) (ha' : a < 1) (D : ℕ → Bool) (r : ℕ)
    (hr : r ∈ Icc 1 q) : 0 < rankWeight q a D r := by
  rw [rankWeight_eq_prod_factor q a D r hr]
  exact Finset.prod_pos fun j _ => factor_pos a ha ha' D r j

/-- Das Zahlenbeispiel von Seite 2: `q = 3`, `a = 1/4`, Bits `(D_1, D_2) = (0, 1)`. -/
example :
    let D : ℕ → Bool := fun j => decide (j = 2)
    rankWeight 3 (1/4) D 1 = 15/32 ∧ rankWeight 3 (1/4) D 2 = 1/16 ∧
      rankWeight 3 (1/4) D 3 = 15/32 := by
  have h2 : Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  have e1 : (Icc 1 3).erase 1 = ({2, 3} : Finset ℕ) := by decide
  have e2 : (Icc 1 3).erase 2 = ({1, 3} : Finset ℕ) := by decide
  have e3 : (Icc 1 3).erase 3 = ({1, 2} : Finset ℕ) := by decide
  refine ⟨?_, ?_, ?_⟩ <;> simp [rankWeight, node, h2, e1, e2, e3] <;> norm_num

end EntropiePerm
