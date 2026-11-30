import EntropiePerm.InequalityFourVar
import EntropiePerm.Satz2Abschluss

/-! # Satz 1: das Supremum bei transitiver Referenz

Das Schärfebeispiel mischt die Referenz mit der Gleichverteilung. Konkavität
liefert die endliche Untergrenze von Seite 4. Für den oberen Grenzwert gilt
eine gemeinsame Schwelle für sämtliche Gesetze in der Definition von `supEntropy`.
-/

open Finset

namespace EntropiePerm

namespace Satz1Beweis

/-- Punktmasse auf der Referenzreihenfolge. -/
noncomputable def referenz (k : ℕ) (σ : Word k) : ℝ := if σ = 1 then 1 else 0

/-- Gleichverteilung auf allen k! Wörtern. -/
noncomputable def uniform (k : ℕ) (_ : Word k) : ℝ := (k.factorial : ℝ)⁻¹

/-- Mit Wahrscheinlichkeit 2e wird ein uniformes Wort gezogen. -/
noncomputable def mischung (e : ℝ) (k : ℕ) (σ : Word k) : ℝ :=
  (1 - 2 * e) * referenz k σ + (2 * e) * uniform k σ

private theorem card_word (k : ℕ) : Fintype.card (Word k) = k.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

theorem referenz_law (k : ℕ) : IsLaw (referenz k) := by
  classical
  constructor
  · intro σ
    unfold referenz
    split <;> norm_num
  · simp [referenz]

theorem uniform_law (k : ℕ) : IsLaw (uniform k) := by
  constructor
  · intro σ
    unfold uniform
    positivity
  · have h : (k.factorial : ℝ) ≠ 0 := by positivity
    simp [uniform, card_word, h]

theorem referenz_umkehr {k : ℕ} {i j : Fin k} (hij : i < j) :
    prBefore (referenz k) j i = 0 := by
  classical
  apply sum_eq_zero
  intro σ hσ
  have hinv := (mem_filter.mp hσ).2
  have hne : σ ≠ 1 := by
    rintro rfl
    exact (not_lt_of_ge hij.le) hinv
  simp [referenz, hne]

theorem uniform_paar {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    prBefore (uniform k) i j = 1 / 2 := by
  have h := Kemeny.prBefore_umbenannt (uniform k) (Equiv.swap i j) i j
  change prBefore (uniform k) i j = _ at h
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  linarith [Kemeny.prBefore_add (uniform k) (uniform_law k) hij]

theorem mischung_law (e : ℝ) (k : ℕ) (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    IsLaw (mischung e k) := by
  constructor
  · intro σ
    exact add_nonneg (mul_nonneg (by linarith) ((referenz_law k).1 σ))
      (mul_nonneg (by linarith) ((uniform_law k).1 σ))
  · simp only [mischung, sum_add_distrib, ← mul_sum, (referenz_law k).2, (uniform_law k).2]
    ring

theorem mischung_umkehr (e : ℝ) {k : ℕ} {i j : Fin k} (hij : i < j) :
    prBefore (mischung e k) j i = e := by
  unfold prBefore mischung
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  change (1 - 2 * e) * prBefore (referenz k) j i + 2 * e * prBefore (uniform k) j i = e
  rw [referenz_umkehr hij, uniform_paar hij.ne.symm]
  ring

theorem entropy_referenz (k : ℕ) : entropy (referenz k) = 0 := by
  apply sum_eq_zero
  intro σ _
  unfold referenz
  split <;> simp

theorem entropy_uniform (k : ℕ) : entropy (uniform k) = Real.log (k.factorial : ℝ) := by
  have h : (k.factorial : ℝ) ≠ 0 := by positivity
  simp [entropy, uniform, Real.negMulLog, card_word, Real.log_inv, h]

theorem entropy_mischung (e : ℝ) (k : ℕ) (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    2 * e * Real.log (k.factorial : ℝ) ≤ entropy (mischung e k) := by
  have h σ := Real.concaveOn_negMulLog.2 ((referenz_law k).1 σ) ((uniform_law k).1 σ)
    (show 0 ≤ 1 - 2 * e by linarith) (show 0 ≤ 2 * e by linarith)
    (show (1 - 2 * e) + 2 * e = 1 by ring)
  have hs := sum_le_sum (s := univ) (fun σ _ => h σ)
  simp only [smul_eq_mul, sum_add_distrib, ← mul_sum] at hs
  change (1 - 2 * e) * entropy (referenz k) + 2 * e * entropy (uniform k) ≤
    entropy (mischung e k) at hs
  simpa only [entropy_referenz, entropy_uniform, mul_zero, zero_add] using hs

private abbrev werte (e : ℝ) (k : ℕ) :=
  {h : ℝ | ∃ p : Word k → ℝ, IsLaw p ∧ RefBiased e p ∧ h = entropy p}

private theorem werte_nichtleer (e : ℝ) (k : ℕ) (he : 0 ≤ e) : (werte e k).Nonempty :=
  ⟨entropy (referenz k), referenz k, referenz_law k, fun _ _ hij => (referenz_umkehr hij).le.trans he, rfl⟩

private theorem werte_beschraenkt (e : ℝ) (k : ℕ) : BddAbove (werte e k) := by
  refine ⟨∑ _σ : Word k, (1 : ℝ), ?_⟩
  rintro _ ⟨p, hp, _, rfl⟩
  apply sum_le_sum
  intro σ _
  exact (Real.negMulLog_le_one_sub_self (hp.1 σ)).trans (by linarith [hp.1 σ])

theorem supEntropy_unten (e : ℝ) (k : ℕ) (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    2 * e * Real.log (k.factorial : ℝ) ≤ supEntropy e k :=
  (entropy_mischung e k he he').trans <| le_csSup (werte_beschraenkt e k)
    ⟨mischung e k, mischung_law e k he he', fun _ _ hij => (mischung_umkehr e hij).le, rfl⟩

/-- Bei Fehlerwahrscheinlichkeit null hat nur die Referenz positive Masse. -/
theorem law_null_eq_referenz {k : ℕ} (p : Word k → ℝ) (hp : IsLaw p) (hb : RefBiased 0 p) :
    p = referenz k := by
  classical
  have hzero (σ : Word k) (hne : σ ≠ 1) : p σ = 0 := by
    by_contra hn
    have hmono : StrictMono σ := by
      intro i j hij
      by_contra! hji
      have hinv := lt_of_le_of_ne hji (σ.injective.ne hij.ne.symm)
      have hle : p σ ≤ prBefore p j i := single_le_sum (fun π _ => hp.1 π)
        (mem_filter.mpr ⟨mem_univ _, hinv⟩)
      exact hn (le_antisymm (hle.trans (hb i j hij)) (hp.1 σ))
    have hid : (σ : Fin k → Fin k) = id :=
      hmono.eq_of_range_eq strictMono_id (by rw [σ.surjective.range_eq, Set.range_id])
    exact hne (Equiv.ext (fun i => congrFun hid i))
  have hone : p 1 = 1 := by
    rw [← hp.2]
    exact (sum_eq_single 1 (fun σ _ hne => hzero σ hne) (by simp)).symm
  funext σ
  by_cases h : σ = 1
  · simpa [referenz, h] using hone
  · simpa [referenz, h] using hzero σ h

theorem supEntropy_null (k : ℕ) : supEntropy 0 k = 0 := by
  apply le_antisymm
  · apply csSup_le (werte_nichtleer 0 k le_rfl)
    rintro _ ⟨p, hp, hb, rfl⟩
    rw [law_null_eq_referenz p hp hb, entropy_referenz]
  · exact (entropy_referenz k).ge.trans <| le_csSup (werte_beschraenkt 0 k)
      ⟨referenz k, referenz_law k, fun _ _ hij => (referenz_umkehr hij).le, rfl⟩

theorem supEntropy_oben (e : ℝ) (he : 0 ≤ e) (he' : e < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      supEntropy e k ≤ (2 * e + ε) * Real.log (k.factorial : ℝ) := by
  let a := min (1 / 4 : ℝ) (ε / 4)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha' : a < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have haε : a ≤ ε / 4 := min_le_right _ _
  have hcoef : 2 * a * (1 - 2 * e) ≤ ε / 2 := by nlinarith [mul_nonneg ha.le he]
  obtain ⟨N, hN⟩ := linear_gegen_log_factorial (2 * (cConst a e - betaConst a e))
    (ε / 2) (by positivity)
  refine ⟨max 1 N, fun k hk => csSup_le (werte_nichtleer e k he) ?_⟩
  rintro _ ⟨p, hp, hb, rfl⟩
  have hf := ungleichung5_allgemein k p a e ((le_max_left 1 N).trans hk)
    hp ha ha' he (by linarith) hb
  unfold deficit at hf
  have hlog : 0 ≤ Real.log (k.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos k)
  linarith only [hf, hN k ((le_max_right 1 N).trans hk), mul_le_mul_of_nonneg_right hcoef hlog]

end Satz1Beweis

/-- Satz 1 mit dem exakten Grenzwert für das Supremum über alle zulässigen Gesetze. -/
theorem satz1 : Satz1 := by
  intro e he he'
  rcases he.eq_or_lt with h | h
  · subst e
    simpa only [Satz1Beweis.supEntropy_null, zero_div, mul_zero] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Satz1Beweis.supEntropy_oben e he he' (ε / 2) (by positivity)
    refine ⟨max 2 N, fun k hk => ?_⟩
    have hlog : 0 < Real.log (k.factorial : ℝ) := Real.log_pos (by
      exact_mod_cast Nat.one_lt_factorial.mpr ((le_max_left 2 N).trans hk))
    have hl := (le_div_iff₀ hlog).2 (Satz1Beweis.supEntropy_unten e k he he'.le)
    have hu := (div_le_iff₀ hlog).2 (hN k ((le_max_right 2 N).trans hk))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith

#print axioms Satz1Beweis.mischung_law
#print axioms Satz1Beweis.mischung_umkehr
#print axioms Satz1Beweis.entropy_mischung
#print axioms Satz1Beweis.supEntropy_null
#print axioms Satz1Beweis.supEntropy_oben
#print axioms satz1

end EntropiePerm
