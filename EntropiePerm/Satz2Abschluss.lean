import EntropiePerm.Satz2Endlich

/-! # Satz 2 und die endliche Ungleichung (9)

Der lineare Rest aus (5) lässt sich für festes δ und a gleichmäßig in allen
Gesetzen absorbieren. Bei a = 1/4 wird sein Koeffizient durch eine explizite
rationale Zahl beschränkt.
-/

namespace EntropiePerm

/-- Ein linearer Fehler ist ab einer nur von M und ε abhängigen Größe
höchstens ε log(k!). Auch negative Koeffizienten sind zugelassen. -/
theorem linear_gegen_log_factorial (M ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M * ((k : ℝ) - 1) ≤ ε * Real.log (k.factorial : ℝ) := by
  have hev := FloorSemiring.eventually_mul_pow_lt_factorial_sub (1 : ℝ) (Real.exp (|M| / ε)) 0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max 1 N, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_left 1 N).trans hk
  have hpow : Real.exp (|M| / ε) ^ k < (k.factorial : ℝ) := by
    simpa only [one_mul, Nat.sub_zero] using hN k ((le_max_right 1 N).trans hk)
  have hlog := Real.log_le_log (pow_pos (Real.exp_pos _) k) hpow.le
  rw [Real.log_pow, Real.log_exp] at hlog
  calc
    M * ((k : ℝ) - 1) ≤ |M| * ((k : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) (sub_nonneg.mpr hk1)
    _ ≤ |M| * k := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg M)
    _ = ε * ((k : ℝ) * (|M| / ε)) := by
      field_simp
    _ ≤ ε * Real.log (k.factorial : ℝ) := mul_le_mul_of_nonneg_left hlog hε.le

/-- Satz 2, mit einer einzigen Größenschwelle für alle zulässigen Gesetze. -/
theorem satz2 : Satz2 := by
  intro δ hδ hδ' ε hε
  let a := min (1 / 4 : ℝ) (ε / (16 * δ ^ 2))
  let e := 1 / 2 - 2 * δ ^ 2
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha' : a < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have haε : a * (16 * δ ^ 2) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨N, hN⟩ := linear_gegen_log_factorial (2 * (cConst a e - betaConst a e))
    (ε / 2) (by positivity)
  refine ⟨max 1 N, ?_⟩
  intro k hk p hp hb
  have hk1 := (le_max_left 1 N).trans hk
  have herr := hN k ((le_max_right 1 N).trans hk)
  have hfinite := satz2_ungleichung5 k hk1 p hp δ a hδ.le hδ' hb ha ha'
  change (1 - 2 * e) * (1 - 2 * a) * Real.log (k.factorial : ℝ) -
    2 * (cConst a e - betaConst a e) * ((k : ℝ) - 1) ≤ Real.log (k.factorial : ℝ) - entropy p at hfinite
  rw [show 1 - 2 * e = 4 * δ ^ 2 by dsimp [e]; ring] at hfinite
  have hlog : 0 ≤ Real.log (k.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos k)
  have hcoef := mul_le_mul_of_nonneg_right haε hlog
  linarith only [hfinite, herr, hcoef]

/-- Bei a = 1/4 ist der Restkoeffizient affin in e. Sein Maximum auf
[0, 1/2] ist 4 log 2 - log 3 - 1. Die rationalen Logarithmusschranken
von mathlib liefern die im Manuskript verwendete Konstante. -/
theorem konstante_viertel (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    2 * (cConst (1 / 4) e - betaConst (1 / 4) e) ≤ 0.68 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h34 : Real.log (1 - 1 / 4 : ℝ) = Real.log 3 - Real.log 4 := by
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have h14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
  have h0 : 4 * Real.log 2 - 2 * Real.log 3 - 1 / 2 ≤ 0.68 := by
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have hhalf : 4 * Real.log 2 - Real.log 3 - 1 ≤ 0.68 := by
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  unfold cConst betaConst
  rw [h34, h14, h4]
  linarith only [mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - 2 * e),
    mul_le_mul_of_nonneg_left hhalf (by linarith : 0 ≤ 2 * e)]

/-- Ungleichung (9) mit dem rationalen Restkoeffizienten 0,68. -/
theorem ungleichung9 : Ungleichung9 := by
  intro δ k p hδ hδ' hk hp hb
  let e := 1 / 2 - 2 * δ ^ 2
  have he : 0 ≤ e := by
    dsimp [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ') (by linarith : 0 ≤ 1 / 2 + δ)]
  have he' : e ≤ 1 / 2 := by dsimp [e]; nlinarith [sq_nonneg δ]
  have hf := satz2_ungleichung5 k (by omega) p hp δ (1 / 4) hδ.le hδ' hb
    (by norm_num) (by norm_num)
  change (1 - 2 * e) * (1 - 2 * (1 / 4)) * Real.log (k.factorial : ℝ) -
    2 * (cConst (1 / 4) e - betaConst (1 / 4) e) * ((k : ℝ) - 1) ≤ deficit p at hf
  rw [show (1 - 2 * e) * (1 - 2 * (1 / 4)) = 2 * δ ^ 2 by dsimp [e]; ring] at hf
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  linarith only [hf, mul_le_mul_of_nonneg_right (konstante_viertel e he he') (sub_nonneg.mpr hk1)]

#print axioms linear_gegen_log_factorial
#print axioms satz2
#print axioms konstante_viertel
#print axioms ungleichung9

end EntropiePerm
