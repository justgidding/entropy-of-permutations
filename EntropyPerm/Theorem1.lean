import EntropyPerm.InequalityFourVar
import EntropyPerm.Theorem2

/-!
# Theorem 1: the supremum for a fixed reference order

The sharpness example mixes a point mass on the reference order with the uniform law. Concavity
gives the finite lower bound on page 4. The upper limit uses one threshold for all laws in the
definition of `supEntropy`.
-/

open Finset

namespace EntropyPerm

namespace Theorem1Proof

/-- Point mass on the reference order. -/
noncomputable def referenceLaw (k : ℕ) (σ : Word k) : ℝ := if σ = 1 then 1 else 0

/-- Uniform law on all `k!` words. -/
noncomputable def uniform (k : ℕ) (_ : Word k) : ℝ := (k.factorial : ℝ)⁻¹

/-- Draw a uniform word with probability `2e` and take the reference order otherwise. -/
noncomputable def mixture (e : ℝ) (k : ℕ) (σ : Word k) : ℝ :=
  (1 - 2 * e) * referenceLaw k σ + (2 * e) * uniform k σ

private theorem card_word (k : ℕ) : Fintype.card (Word k) = k.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

theorem referenceLaw_isLaw (k : ℕ) : IsLaw (referenceLaw k) := by
  classical
  constructor
  · intro σ
    unfold referenceLaw
    split <;> norm_num
  · simp [referenceLaw]

theorem uniform_law (k : ℕ) : IsLaw (uniform k) := by
  constructor
  · intro σ
    unfold uniform
    positivity
  · have h : (k.factorial : ℝ) ≠ 0 := by positivity
    simp [uniform, card_word, h]

theorem referenceLaw_reversal {k : ℕ} {i j : Fin k} (hij : i < j) :
    prBefore (referenceLaw k) j i = 0 := by
  classical
  apply sum_eq_zero
  intro σ hσ
  have hinv := (mem_filter.mp hσ).2
  have hne : σ ≠ 1 := by
    rintro rfl
    exact (not_lt_of_ge hij.le) hinv
  simp [referenceLaw, hne]

theorem uniform_pair {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    prBefore (uniform k) i j = 1 / 2 := by
  have h := Kemeny.prBefore_relabeledLaw (uniform k) (Equiv.swap i j) i j
  change prBefore (uniform k) i j = _ at h
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  linarith [Kemeny.prBefore_add (uniform k) (uniform_law k) hij]

theorem mixture_isLaw (e : ℝ) (k : ℕ) (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    IsLaw (mixture e k) := by
  constructor
  · intro σ
    exact add_nonneg (mul_nonneg (by linarith) ((referenceLaw_isLaw k).1 σ))
      (mul_nonneg (by linarith) ((uniform_law k).1 σ))
  · simp only [mixture, sum_add_distrib, ← mul_sum, (referenceLaw_isLaw k).2, (uniform_law k).2]
    ring

theorem mixture_reversal (e : ℝ) {k : ℕ} {i j : Fin k} (hij : i < j) :
    prBefore (mixture e k) j i = e := by
  unfold prBefore mixture
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  change (1 - 2 * e) * prBefore (referenceLaw k) j i + 2 * e * prBefore (uniform k) j i = e
  rw [referenceLaw_reversal hij, uniform_pair hij.ne.symm]
  ring

theorem entropy_referenceLaw (k : ℕ) : entropy (referenceLaw k) = 0 := by
  apply sum_eq_zero
  intro σ _
  unfold referenceLaw
  split <;> simp

theorem entropy_uniform (k : ℕ) : entropy (uniform k) = Real.log (k.factorial : ℝ) := by
  have h : (k.factorial : ℝ) ≠ 0 := by positivity
  simp [entropy, uniform, Real.negMulLog, card_word, Real.log_inv, h]

theorem entropy_mixture (e : ℝ) (k : ℕ) (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    2 * e * Real.log (k.factorial : ℝ) ≤ entropy (mixture e k) := by
  have h σ := Real.concaveOn_negMulLog.2 ((referenceLaw_isLaw k).1 σ) ((uniform_law k).1 σ)
    (show 0 ≤ 1 - 2 * e by linarith) (show 0 ≤ 2 * e by linarith)
    (show (1 - 2 * e) + 2 * e = 1 by ring)
  have hs := sum_le_sum (s := univ) (fun σ _ => h σ)
  simp only [smul_eq_mul, sum_add_distrib, ← mul_sum] at hs
  change (1 - 2 * e) * entropy (referenceLaw k) + 2 * e * entropy (uniform k) ≤
    entropy (mixture e k) at hs
  simpa only [entropy_referenceLaw, entropy_uniform, mul_zero, zero_add] using hs

private abbrev attainableEntropies (e : ℝ) (k : ℕ) :=
  {h : ℝ | ∃ p : Word k → ℝ, IsLaw p ∧ RefBiased e p ∧ h = entropy p}

private theorem attainableEntropies_nonempty (e : ℝ) (k : ℕ) (he : 0 ≤ e) : (attainableEntropies e k).Nonempty :=
  ⟨entropy (referenceLaw k), referenceLaw k, referenceLaw_isLaw k, fun _ _ hij => (referenceLaw_reversal hij).le.trans he, rfl⟩

private theorem attainableEntropies_bddAbove (e : ℝ) (k : ℕ) : BddAbove (attainableEntropies e k) := by
  refine ⟨∑ _σ : Word k, (1 : ℝ), ?_⟩
  rintro _ ⟨p, hp, _, rfl⟩
  apply sum_le_sum
  intro σ _
  exact (Real.negMulLog_le_one_sub_self (hp.1 σ)).trans (by linarith [hp.1 σ])

theorem supEntropy_lower_bound (e : ℝ) (k : ℕ) (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    2 * e * Real.log (k.factorial : ℝ) ≤ supEntropy e k :=
  (entropy_mixture e k he he').trans <| le_csSup (attainableEntropies_bddAbove e k)
    ⟨mixture e k, mixture_isLaw e k he he', fun _ _ hij => (mixture_reversal e hij).le, rfl⟩

/-- At zero error probability, only the reference order can have positive mass. -/
theorem law_of_zero_error_eq_referenceLaw {k : ℕ} (p : Word k → ℝ) (hp : IsLaw p) (hb : RefBiased 0 p) :
    p = referenceLaw k := by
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
  · simpa [referenceLaw, h] using hone
  · simpa [referenceLaw, h] using hzero σ h

theorem supEntropy_zero (k : ℕ) : supEntropy 0 k = 0 := by
  apply le_antisymm
  · apply csSup_le (attainableEntropies_nonempty 0 k le_rfl)
    rintro _ ⟨p, hp, hb, rfl⟩
    rw [law_of_zero_error_eq_referenceLaw p hp hb, entropy_referenceLaw]
  · exact (entropy_referenceLaw k).ge.trans <| le_csSup (attainableEntropies_bddAbove 0 k)
      ⟨referenceLaw k, referenceLaw_isLaw k, fun _ _ hij => (referenceLaw_reversal hij).le, rfl⟩

theorem supEntropy_upper_bound (e : ℝ) (he : 0 ≤ e) (he' : e < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      supEntropy e k ≤ (2 * e + ε) * Real.log (k.factorial : ℝ) := by
  let a := min (1 / 4 : ℝ) (ε / 4)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha' : a < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have haε : a ≤ ε / 4 := min_le_right _ _
  have hcoef : 2 * a * (1 - 2 * e) ≤ ε / 2 := by nlinarith [mul_nonneg ha.le he]
  obtain ⟨N, hN⟩ := linear_le_log_factorial_eventually (2 * (cConst a e - betaConst a e))
    (ε / 2) (by positivity)
  refine ⟨max 1 N, fun k hk => csSup_le (attainableEntropies_nonempty e k he) ?_⟩
  rintro _ ⟨p, hp, hb, rfl⟩
  have hf := inequality5_general k p a e ((le_max_left 1 N).trans hk)
    hp ha ha' he (by linarith) hb
  unfold deficit at hf
  have hlog : 0 ≤ Real.log (k.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos k)
  linarith only [hf, hN k ((le_max_right 1 N).trans hk), mul_le_mul_of_nonneg_right hcoef hlog]

end Theorem1Proof

/-- Theorem 1 gives the exact limit for the supremum over all admissible laws. -/
theorem theorem1 : Theorem1 := by
  intro e he he'
  rcases he.eq_or_lt with h | h
  · subst e
    simpa only [Theorem1Proof.supEntropy_zero, zero_div, mul_zero] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Theorem1Proof.supEntropy_upper_bound e he he' (ε / 2) (by positivity)
    refine ⟨max 2 N, fun k hk => ?_⟩
    have hlog : 0 < Real.log (k.factorial : ℝ) := Real.log_pos (by
      exact_mod_cast Nat.one_lt_factorial.mpr ((le_max_left 2 N).trans hk))
    have hl := (le_div_iff₀ hlog).2 (Theorem1Proof.supEntropy_lower_bound e k he he'.le)
    have hu := (div_le_iff₀ hlog).2 (hN k ((le_max_right 2 N).trans hk))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith

#print axioms Theorem1Proof.mixture_isLaw
#print axioms Theorem1Proof.mixture_reversal
#print axioms Theorem1Proof.entropy_mixture
#print axioms Theorem1Proof.supEntropy_zero
#print axioms Theorem1Proof.supEntropy_upper_bound
#print axioms theorem1

end EntropyPerm
