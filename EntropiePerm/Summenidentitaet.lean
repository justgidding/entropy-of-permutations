/-
Die endliche Summenidentität von Seite 6 des Manuskripts:

  ∑_{1 ≤ i < j ≤ k} [u_a(j - i) + e v_a(j - i)] = -∑_{q=2}^{k} (2/q) ∑_{s=0}^{q-1} T_s .

Links wird nach Paaren gezählt, rechts nach Einfügungen. Reine Zahlenidentität, gültig für
jedes reelle `e` und `0 < a < 1`. Daraus folgt der Schritt von Seite 6: Wer die Entropie durch
die Paarsumme beschränkt hat, erhält Ungleichung (5) mit demselben `e`.
-/
import EntropiePerm.Statements

open Finset

namespace EntropiePerm

/-- `u_a(D) = 2/(D(D+1)) ∑_{d=1}^{D} d ln(d/(d - a))`, Seite 4. -/
noncomputable def uGewicht (a : ℝ) (D : ℕ) : ℝ :=
  2 / ((D : ℝ) * ((D : ℝ) + 1)) *
    ∑ d ∈ Icc 1 D, (d : ℝ) * Real.log ((d : ℝ) / ((d : ℝ) - a))

/-- `v_a(D) = 2/(D(D+1)) ∑_{d=1}^{D} d ln((d - a)/(d - 1 + a))`, Seite 4. -/
noncomputable def vGewicht (a : ℝ) (D : ℕ) : ℝ :=
  2 / ((D : ℝ) * ((D : ℝ) + 1)) *
    ∑ d ∈ Icc 1 D, (d : ℝ) * Real.log (((d : ℝ) - a) / ((d : ℝ) - 1 + a))

/-- Linke Seite: `∑_{1 ≤ i < j ≤ k} [u_a(j - i) + e v_a(j - i)]`. -/
noncomputable def paarSumme (k : ℕ) (a e : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 k, ∑ j ∈ Ioc i k, (uGewicht a (j - i) + e * vGewicht a (j - i))

/-- Rechte Seite: `-∑_{q=2}^{k} (2/q) ∑_{s=0}^{q-1} T_s`, mit `T_s` aus Lemma 1. -/
noncomputable def einfuegeSumme (k : ℕ) (a e : ℝ) : ℝ :=
  -∑ q ∈ Icc 2 k, 2 / (q : ℝ) * ∑ s ∈ range q, T a e s

/-- Zuordnung der Logarithmen: der Paarbeitrag zum Nennerbetrag `d` ist das Negative des
Summanden von `T`. Hier entsteht das Minuszeichen vor `T_s`. -/
theorem log_paar_eq_neg_g (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (d : ℕ) (hd : 1 ≤ d) :
    Real.log ((d : ℝ) / ((d : ℝ) - a)) + e * Real.log (((d : ℝ) - a) / ((d : ℝ) - 1 + a)) =
      -g a e d := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h0 : (0 : ℝ) < (d : ℝ) := by linarith
  have h1 : (0 : ℝ) < (d : ℝ) - a := by linarith
  have h2 : (0 : ℝ) < (d : ℝ) - 1 + a := by linarith
  have e1 : 1 - a / (d : ℝ) = ((d : ℝ) - a) / (d : ℝ) := by field_simp
  have e2 : 1 - (1 - a) / (d : ℝ) = ((d : ℝ) - 1 + a) / (d : ℝ) := by
    field_simp
    ring
  simp only [g]
  rw [e1, e2, Real.log_div h0.ne' h1.ne', Real.log_div h1.ne' h2.ne', Real.log_div h1.ne' h0.ne',
    Real.log_div h2.ne' h0.ne']
  ring

/-- `u_a(D) + e v_a(D) = -(2/(D(D+1))) ∑_{d=1}^{D} d g(d)`. -/
theorem gewicht_eq (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (D : ℕ) :
    uGewicht a D + e * vGewicht a D =
      -(2 / ((D : ℝ) * ((D : ℝ) + 1)) * ∑ d ∈ Icc 1 D, (d : ℝ) * g a e d) := by
  have key : (∑ d ∈ Icc 1 D, (d : ℝ) * Real.log ((d : ℝ) / ((d : ℝ) - a))) +
      e * ∑ d ∈ Icc 1 D, (d : ℝ) * Real.log (((d : ℝ) - a) / ((d : ℝ) - 1 + a)) =
      -∑ d ∈ Icc 1 D, (d : ℝ) * g a e d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h := log_paar_eq_neg_g a e ha ha' d (mem_Icc.mp hd).1
    linear_combination (d : ℝ) * h
  simp only [uGewicht, vGewicht]
  linear_combination (2 / ((D : ℝ) * ((D : ℝ) + 1))) * key

/-- Partielle Summation: `∑_{d=1}^{m} d g(d) = m T_m - ∑_{s=0}^{m-1} T_s`. -/
theorem sum_mul_g (a e : ℝ) (m : ℕ) :
    ∑ d ∈ Icc 1 m, (d : ℝ) * g a e d = (m : ℝ) * T a e m - ∑ s ∈ range m, T a e s := by
  induction m with
  | zero => simp [T]
  | succ n ih =>
    have hT : T a e (n + 1) = T a e n + g a e (n + 1) := by
      simp only [T]
      exact Finset.sum_Icc_succ_top (by omega) _
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, hT]
    push_cast
    ring

/-- Zuwachs der Paarsumme beim Übergang von `n` auf `n + 1` Namen, ausgedrückt durch `T`. -/
theorem sum_gewicht (a e : ℝ) (n : ℕ) :
    ∑ D ∈ Icc 1 n, 2 / ((D : ℝ) * ((D : ℝ) + 1)) * ∑ d ∈ Icc 1 D, (d : ℝ) * g a e d =
      2 / ((n : ℝ) + 1) * ∑ s ∈ range (n + 1), T a e s := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, sum_mul_g a e (n + 1),
      Finset.sum_range_succ (fun s => T a e s) (n + 1)]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    push_cast
    field_simp
    ring

/-- Ein weiterer Name bringt zu jedem Abstand `D = 1, …, k` genau ein neues Paar. -/
theorem paarSumme_succ (k : ℕ) (a e : ℝ) :
    paarSumme (k + 1) a e =
      paarSumme k a e + ∑ D ∈ Icc 1 k, (uGewicht a D + e * vGewicht a D) := by
  simp only [paarSumme]
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hlast : ∑ j ∈ Ioc (k + 1) (k + 1),
      (uGewicht a (j - (k + 1)) + e * vGewicht a (j - (k + 1))) = 0 := by simp
  rw [hlast, add_zero]
  have hrow : ∀ i ∈ Icc 1 k,
      ∑ j ∈ Ioc i (k + 1), (uGewicht a (j - i) + e * vGewicht a (j - i)) =
        ∑ j ∈ Ioc i k, (uGewicht a (j - i) + e * vGewicht a (j - i)) +
          (uGewicht a (k + 1 - i) + e * vGewicht a (k + 1 - i)) := by
    intro i hi
    exact Finset.sum_Ioc_succ_top (mem_Icc.mp hi).2 _
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij' (fun i => k + 1 - i) (fun D => k + 1 - D) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  · intro D hD
    simp only [mem_Icc] at hD ⊢
    omega
  · intro i hi
    simp only [mem_Icc] at hi
    omega
  · intro D hD
    simp only [mem_Icc] at hD
    omega
  · intro i _
    rfl

/-- Die Paarsumme nach Abständen: zum Abstand `D` gibt es `k - D` Paare (hier `k = n + 1`). -/
theorem paarSumme_nach_abstand (n : ℕ) (a e : ℝ) :
    paarSumme (n + 1) a e =
      ∑ D ∈ Icc 1 n, ((n : ℝ) + 1 - (D : ℝ)) * (uGewicht a D + e * vGewicht a D) := by
  induction n with
  | zero => simp [paarSumme]
  | succ n ih =>
    have hsplit : ∑ D ∈ Icc 1 n, ((n : ℝ) + 1 + 1 - (D : ℝ)) * (uGewicht a D + e * vGewicht a D) =
        ∑ D ∈ Icc 1 n, ((n : ℝ) + 1 - (D : ℝ)) * (uGewicht a D + e * vGewicht a D) +
          ∑ D ∈ Icc 1 n, (uGewicht a D + e * vGewicht a D) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun D _ => ?_
      ring
    rw [paarSumme_succ, ih]
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
    push_cast
    rw [hsplit]
    ring

theorem einfuegeSumme_succ (k : ℕ) (hk : 1 ≤ k) (a e : ℝ) :
    einfuegeSumme (k + 1) a e =
      einfuegeSumme k a e - 2 / ((k : ℝ) + 1) * ∑ s ∈ range (k + 1), T a e s := by
  simp only [einfuegeSumme]
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  ring

/-- **Summenidentität von Seite 6.** Für jedes `k`, jedes reelle `e` und `0 < a < 1`:
`∑_{1 ≤ i < j ≤ k} [u_a(j-i) + e v_a(j-i)] = -∑_{q=2}^{k} (2/q) ∑_{s=0}^{q-1} T_s`. -/
theorem paarSumme_eq_einfuegeSumme (k : ℕ) (a e : ℝ) (ha : 0 < a) (ha' : a < 1) :
    paarSumme k a e = einfuegeSumme k a e := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [paarSumme, einfuegeSumme]
  · induction k, (hk : 1 ≤ k) using Nat.le_induction with
    | base => simp [paarSumme, einfuegeSumme]
    | succ n hn ih =>
      rw [paarSumme_succ, einfuegeSumme_succ n hn, ih,
        Finset.sum_congr rfl (fun D _ => gewicht_eq a e ha ha' D), Finset.sum_neg_distrib,
        sum_gewicht a e n]
      ring

/-- `∑_{q=2}^{k} ln q = ln(k!)`. -/
theorem sum_log_Icc_two (k : ℕ) :
    ∑ q ∈ Icc 2 k, Real.log (q : ℝ) = Real.log (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by positivity)]
      ring

/-- Die Summe der `J_q` ist `ln(k!)` minus die Paarsumme. -/
theorem sum_J_eq (k : ℕ) (a e : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∑ q ∈ Icc 2 k, J q a e = Real.log (k.factorial : ℝ) - paarSumme k a e := by
  rw [paarSumme_eq_einfuegeSumme k a e ha ha']
  simp only [J, einfuegeSumme, Finset.sum_add_distrib, sum_log_Icc_two]
  ring

/-- **Der Schritt von Seite 6 zu (5).** Ist die Entropie eines Gesetzes auf `S_k` durch die
Paarsumme mit Fehleranteil `e ∈ [0, 1]` beschränkt, so gilt Ungleichung (5) mit diesem `e`.
Für Satz 2 ist `e = e_* = 1/2 - 2δ²`. Die Voraussetzung `h` ist dort die abgesetzte Formel
`H(X) ≤ ∑_{i<j} [u_a(j-i) + e_* v_a(j-i)]`, die hier nicht bewiesen wird. -/
theorem ungleichung5_aus_paarSumme (k : ℕ) (hk : 1 ≤ k) (p : Word k → ℝ) (a e : ℝ)
    (ha : 0 < a) (ha' : a < 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (h : entropy p ≤ paarSumme k a e) :
    (1 - 2 * e) * (1 - 2 * a) * Real.log (k.factorial : ℝ) -
        2 * (cConst a e - betaConst a e) * ((k : ℝ) - 1) ≤ deficit p := by
  have h1 := sum_J_ge a e ha ha' he he' k hk
  rw [sum_J_eq k a e ha ha'] at h1
  simp only [deficit]
  linarith

/-- Kontrolle der Definitionen am kleinsten Fall `k = 2`: ein Paar im Abstand eins. -/
example (a e : ℝ) :
    paarSumme 2 a e = Real.log (1 / (1 - a)) + e * Real.log ((1 - a) / a) := by
  have h1 : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have h2 : Ioc 1 2 = ({2} : Finset ℕ) := by decide
  simp [paarSumme, uGewicht, vGewicht, h1, h2]
  ring

#print axioms paarSumme_eq_einfuegeSumme
#print axioms paarSumme_nach_abstand
#print axioms sum_J_eq
#print axioms ungleichung5_aus_paarSumme

end EntropiePerm
