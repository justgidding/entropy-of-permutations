/-
Die endliche Abschätzung von Seite 3: aus der Summe der `J_q` folgt Ungleichung (5),
`∑_{q=2}^{k} J_q(a, e) ≥ (1 - 2e)(1 - 2a) ln(k!) - 2(C - β)(k - 1)`.
Rein analytischer Teil, ohne Wahrscheinlichkeitstheorie.
-/
import EntropiePerm.Lemma1

open Finset

namespace EntropiePerm

/-- `β = (1 - e) a + e (1 - a)`. -/
noncomputable def betaConst (a e : ℝ) : ℝ := (1 - e) * a + e * (1 - a)

/-- `C = -(1 - e) ln(1 - a) - e ln a`. -/
noncomputable def cConst (a e : ℝ) : ℝ := -(1 - e) * Real.log (1 - a) - e * Real.log a

theorem one_sub_two_betaConst (a e : ℝ) : 1 - 2 * betaConst a e = (1 - 2 * e) * (1 - 2 * a) := by
  simp only [betaConst]; ring

theorem betaConst_nonneg (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    0 ≤ betaConst a e := by
  have h1 : 0 ≤ (1 - e) * a := mul_nonneg (by linarith) ha.le
  have h2 : 0 ≤ e * (1 - a) := mul_nonneg he (by linarith)
  simp only [betaConst]; linarith

/-- `C ≥ β`, benutzt `ln x ≤ x - 1`. -/
theorem betaConst_le_cConst (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    betaConst a e ≤ cConst a e := by
  have h1 : Real.log (1 - a) ≤ (1 - a) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha
  have h3 : (1 - e) * Real.log (1 - a) ≤ (1 - e) * ((1 - a) - 1) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : e * Real.log a ≤ e * (a - 1) := mul_le_mul_of_nonneg_left h2 he
  simp only [betaConst, cConst]
  linarith

/-- Der erste Faktor jeder Seite kostet genau `C`. -/
theorem g_one (a e : ℝ) : g a e 1 = -cConst a e := by
  simp [g, cConst]
  ring

/-- Konvexitätsschritt: `-ln(1 - x/d) ≤ x ln(d/(d-1))` für `x ∈ [0, 1]`, `d ≥ 2`. -/
theorem log_one_sub_div_ge (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) (hd : 2 ≤ d) :
    x * (Real.log ((d : ℝ) - 1) - Real.log (d : ℝ)) ≤ Real.log (1 - x / (d : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hy : (0 : ℝ) < ((d : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) hdpos
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos)
    (Set.mem_Ioi.mpr hy) (sub_nonneg.mpr hx1) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have harg : (1 - x) * 1 + x * (((d : ℝ) - 1) / (d : ℝ)) = 1 - x / (d : ℝ) := by
    field_simp
    ring
  rw [harg, Real.log_div (by linarith) hdpos.ne'] at hconc
  exact hconc

/-- Jeder weitere Faktor kostet höchstens `β ln(d/(d-1))`. -/
theorem g_ge (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (he : 0 ≤ e) (he' : e ≤ 1) (d : ℕ)
    (hd : 2 ≤ d) :
    betaConst a e * (Real.log ((d : ℝ) - 1) - Real.log (d : ℝ)) ≤ g a e d := by
  have h1 := log_one_sub_div_ge a ha.le ha'.le d hd
  have h2 := log_one_sub_div_ge (1 - a) (by linarith) (by linarith) d hd
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr he')
  have h4 := mul_le_mul_of_nonneg_left h2 he
  simp only [g, betaConst]
  nlinarith [h3, h4]

/-- Eine Seite der Länge `s ≥ 1` kostet höchstens `C + β ln s`. -/
theorem T_ge (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (he : 0 ≤ e) (he' : e ≤ 1) (s : ℕ)
    (hs : 1 ≤ s) :
    -cConst a e - betaConst a e * Real.log (s : ℝ) ≤ T a e s := by
  induction s, hs using Nat.le_induction with
  | base => simp [T, g_one]
  | succ n hn ih =>
    have hT : T a e (n + 1) = T a e n + g a e (n + 1) := by
      simp only [T]
      exact Finset.sum_Icc_succ_top (by omega) _
    have hg := g_ge a e ha ha' he he' (n + 1) (by omega)
    have hcast : (((n + 1 : ℕ) : ℝ)) - 1 = (n : ℝ) := by push_cast; ring
    rw [hcast] at hg
    rw [hT]
    nlinarith [hg, ih]

/-- `ln(n!) ≤ (n + 1) ln(n + 1) - n`, die Schranke `ln((q-1)!) ≤ ∫_1^q ln x dx` mit `q = n + 1`. -/
theorem log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfac : Real.log ((n + 1).factorial : ℝ) =
        Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul hpos.ne' (by positivity)]
    have hx : (0 : ℝ) < ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos hx
    rw [Real.log_div (by positivity) hpos.ne', inv_div] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
    have hsimp : ((n : ℝ) + 2) * (1 - ((n : ℝ) + 1) / ((n : ℝ) + 2)) = 1 := by
      field_simp
      ring
    rw [hsimp] at hmul
    rw [hfac]
    push_cast
    have e1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [e1]
    nlinarith [hmul, ih]

/-- Summe der Seitenkosten über alle Ränge. -/
theorem sum_T_ge (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (he : 0 ≤ e) (he' : e ≤ 1) (n : ℕ) :
    -(n : ℝ) * cConst a e - betaConst a e * Real.log (n.factorial : ℝ) ≤
      ∑ s ∈ range (n + 1), T a e s := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hT := T_ge a e ha ha' he he' (n + 1) (by omega)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfac : Real.log ((n + 1).factorial : ℝ) =
        Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul hpos.ne' (by positivity)]
    rw [hfac]
    push_cast at hT ⊢
    nlinarith [hT, ih]

/-- Untere Schranke für ein einzelnes `J_q`, mit `q = n + 1`:
`J_q ≥ (1 - 2e)(1 - 2a) ln q - 2(C - β)(1 - 1/q)`. -/
theorem J_ge (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (he : 0 ≤ e) (he' : e ≤ 1) (n : ℕ) :
    (1 - 2 * e) * (1 - 2 * a) * Real.log ((n : ℝ) + 1) -
        2 * (cConst a e - betaConst a e) * ((n : ℝ) / ((n : ℝ) + 1)) ≤ J (n + 1) a e := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum := sum_T_ge a e ha ha' he he' n
  have hfac := log_factorial_le n
  have hβ := betaConst_nonneg a e ha ha' he he'
  have hβfac := mul_le_mul_of_nonneg_left hfac hβ
  have hlow : -(n : ℝ) * cConst a e -
      betaConst a e * (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ)) ≤
        ∑ s ∈ range (n + 1), T a e s := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1))
  rw [← one_sub_two_betaConst]
  simp only [J]
  push_cast
  have hrew : 2 / ((n : ℝ) + 1) * (-(n : ℝ) * cConst a e -
      betaConst a e * (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ))) =
      -2 * betaConst a e * Real.log ((n : ℝ) + 1) -
        2 * (cConst a e - betaConst a e) * ((n : ℝ) / ((n : ℝ) + 1)) := by
    field_simp
    ring
  rw [hrew] at hdiv
  linarith

/-- **Ungleichung (5) aus der Summe in (4).** Für `k ≥ 1`, `0 < a < 1`, `0 ≤ e ≤ 1`:
`∑_{q=2}^{k} J_q(a, e) ≥ (1 - 2e)(1 - 2a) ln(k!) - 2(C - β)(k - 1)`. -/
theorem sum_J_ge (a e : ℝ) (ha : 0 < a) (ha' : a < 1) (he : 0 ≤ e) (he' : e ≤ 1) (k : ℕ)
    (hk : 1 ≤ k) :
    (1 - 2 * e) * (1 - 2 * a) * Real.log (k.factorial : ℝ) -
        2 * (cConst a e - betaConst a e) * ((k : ℝ) - 1) ≤ ∑ q ∈ Icc 2 k, J q a e := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hJ := J_ge a e ha ha' he he' n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfac : Real.log ((n + 1).factorial : ℝ) =
        Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul hpos.ne' (by positivity)]
    have hCβ : 0 ≤ cConst a e - betaConst a e :=
      sub_nonneg.mpr (betaConst_le_cConst a e ha ha' he he')
    have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    have hprod := mul_le_mul_of_nonneg_left hfrac hCβ
    rw [hfac]
    push_cast
    nlinarith [hJ, ih, hprod]

end EntropiePerm
