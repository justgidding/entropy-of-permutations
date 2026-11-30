/-
Lemma 1 (Seite 2) des Manuskripts: untere Schranke für die gegenseitige Information zwischen
einem uniformen Rang und einer Beobachtung mit fehlerhaften Schwellenbits.

Modell. Der Rang `R` ist uniform auf `{1, …, q}`. Die Beobachtung `Y` nimmt Werte in einem
endlichen Typ an, `κ r y = ℙ(Y = y ∣ R = r)`. Aus `y` werden die Bits `D y j` abgelesen.
-/
import EntropiePerm.RankWeights

open Finset

namespace EntropiePerm

/-- Summand von `T_s` zum Nennerbetrag `d`:
`(1 - e) ln(1 - a/d) + e ln(1 - (1 - a)/d)`. -/
noncomputable def g (a e : ℝ) (d : ℕ) : ℝ :=
  (1 - e) * Real.log (1 - a / (d : ℝ)) + e * Real.log (1 - (1 - a) / (d : ℝ))

/-- `T_s = ∑_{d=1}^{s} [(1 - e) ln(1 - a/d) + e ln(1 - (1 - a)/d)]`, insbesondere `T_0 = 0`. -/
noncomputable def T (a e : ℝ) (s : ℕ) : ℝ := ∑ d ∈ Icc 1 s, g a e d

/-- `J_q(a, e) = ln q + (2/q) ∑_{s=0}^{q-1} T_s`. -/
noncomputable def J (q : ℕ) (a e : ℝ) : ℝ :=
  Real.log (q : ℝ) + 2 / (q : ℝ) * ∑ s ∈ range q, T a e s

section MutualInformation

variable {Y : Type*} [Fintype Y]

/-- Gemeinsame Masse `ℙ(R = r, Y = y) = κ r y / q` bei uniformem Rang. -/
noncomputable def joint (q : ℕ) (κ : ℕ → Y → ℝ) (r : ℕ) (y : Y) : ℝ := κ r y / (q : ℝ)

/-- Randmasse `ℙ(Y = y)`. -/
noncomputable def marg (q : ℕ) (κ : ℕ → Y → ℝ) (y : Y) : ℝ := ∑ r ∈ Icc 1 q, joint q κ r y

/-- Gegenseitige Information `I(R; Y) = ∑_{r,y} ℙ(r, y) ln(ℙ(y ∣ r) / ℙ(y))`.
Terme mit Masse null tragen null bei, da `0 * Real.log _ = 0`. -/
noncomputable def mutualInfo (q : ℕ) (κ : ℕ → Y → ℝ) : ℝ :=
  ∑ r ∈ Icc 1 q, ∑ y, joint q κ r y * Real.log (κ r y / marg q κ y)

end MutualInformation

/-- Punktweise Form der Nichtnegativität der relativen Entropie. -/
theorem term_bound (qr k m V : ℝ) (hq : 0 < qr) (hk : 0 ≤ k) (hm : k / qr ≤ m) (hV : 0 < V) :
    k / qr * (Real.log qr + Real.log V) + (k / qr - V * m) ≤ k / qr * Real.log (k / m) := by
  rcases hk.eq_or_lt with hk0 | hkpos
  · subst hk0
    have hm0 : 0 ≤ m := by simpa using hm
    have : 0 ≤ V * m := mul_nonneg hV.le hm0
    simp
    linarith
  · have hw : 0 < k / qr := div_pos hkpos hq
    have hmpos : 0 < m := lt_of_lt_of_le hw hm
    have hx : 0 < V * m * qr / k := by positivity
    have hlog := Real.log_le_sub_one_of_pos hx
    have hexp : Real.log (V * m * qr / k) =
        Real.log V + Real.log m + Real.log qr - Real.log k := by
      rw [Real.log_div (by positivity) hkpos.ne', Real.log_mul (by positivity) hq.ne',
        Real.log_mul hV.ne' hmpos.ne']
    rw [hexp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hw.le
    have hsimp : k / qr * (V * m * qr / k - 1) = V * m - k / qr := by
      field_simp
    rw [hsimp] at hmul
    rw [Real.log_div hkpos.ne' hmpos.ne']
    nlinarith [hmul]

/-- Reindizierung: die Schwellen links und rechts des Rangs liefern `T_{r-1} + T_{q-r}`. -/
theorem sum_g_dist (a e : ℝ) (q r : ℕ) (hr : r ∈ Icc 1 q) :
    ∑ j ∈ Icc 1 (q - 1), g a e (dist r j) = T a e (r - 1) + T a e (q - r) := by
  rw [mem_Icc] at hr
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 (q - 1)) (fun j => j < r)]
  congr 1
  · refine Finset.sum_nbij' (fun j => r - j) (fun d => r - d) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      simp only [mem_Icc]
      omega
    · intro d hd
      simp only [mem_Icc] at hd
      simp only [mem_filter, mem_Icc]
      omega
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      omega
    · intro d hd
      simp only [mem_Icc] at hd
      omega
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      simp [dist, hj.2]
  · refine Finset.sum_nbij' (fun j => j + 1 - r) (fun d => d + r - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      simp only [mem_Icc]
      omega
    · intro d hd
      simp only [mem_Icc] at hd
      simp only [mem_filter, mem_Icc]
      omega
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      omega
    · intro d hd
      simp only [mem_Icc] at hd
      omega
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      simp [dist, hj.2]

/-- Mittelung über den uniformen Rang: `∑_r (T_{r-1} + T_{q-r}) = 2 ∑_{s<q} T_s`. -/
theorem sum_T_both (a e : ℝ) (q : ℕ) :
    ∑ r ∈ Icc 1 q, (T a e (r - 1) + T a e (q - r)) = 2 * ∑ s ∈ range q, T a e s := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  · refine Finset.sum_nbij' (fun r => r - 1) (fun s => s + 1) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_Icc] at hr
      simp only [mem_range]
      omega
    · intro s hs
      simp only [mem_range] at hs
      simp only [mem_Icc]
      omega
    · intro r hr
      simp only [mem_Icc] at hr
      omega
    · intro s _
      omega
    · intro r _
      rfl
  · refine Finset.sum_nbij' (fun r => q - r) (fun s => q - s) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_Icc] at hr
      simp only [mem_range]
      omega
    · intro s hs
      simp only [mem_range] at hs
      simp only [mem_Icc]
      omega
    · intro r hr
      simp only [mem_Icc] at hr
      omega
    · intro s hs
      simp only [mem_range] at hs
      omega
    · intro r _
      rfl

section Main

variable {Y : Type*} [Fintype Y]

/-- Erwarteter Logarithmus eines Einzelfaktors bei wahrem Rang `r`: mindestens der Summand
von `T` zum Nennerbetrag `dist r j`. Hier geht die Fehlerannahme (1) des Manuskripts ein. -/
theorem expected_log_factor (a e : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (κr : Y → ℝ) (hκ1 : ∑ y, κr y = 1)
    (D : Y → ℕ → Bool) (r j : ℕ)
    (herr : ∑ y ∈ univ.filter (fun y => D y j ≠ decide (j < r)), κr y ≤ e) :
    g a e (dist r j) ≤ ∑ y, κr y * Real.log (factor a (D y) r j) := by
  have hd : (1 : ℝ) ≤ (dist r j : ℝ) := by exact_mod_cast one_le_dist r j
  have hdpos : (0 : ℝ) < (dist r j : ℝ) := by linarith
  set A : ℝ := 1 - a / (dist r j : ℝ) with hA
  set B : ℝ := 1 - (1 - a) / (dist r j : ℝ) with hB
  have hBpos : 0 < B := by
    have : (1 - a) / (dist r j : ℝ) < 1 := by rw [div_lt_one hdpos]; linarith
    rw [hB]; linarith
  have hBA : B ≤ A := by
    rw [hA, hB]
    have : a / (dist r j : ℝ) ≤ (1 - a) / (dist r j : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hdpos.le
    linarith
  have hlog : Real.log B ≤ Real.log A := Real.log_le_log hBpos hBA
  have hterm : ∀ y, κr y * Real.log (factor a (D y) r j) =
      κr y * Real.log A -
        (if D y j ≠ decide (j < r) then κr y else 0) * (Real.log A - Real.log B) := by
    intro y
    rw [factor_eq a (D y) r j]
    by_cases h : D y j = decide (j < r)
    · simp [h, hA]
    · simp [h, hA, hB]
      ring
  have hsum : ∑ y, κr y * Real.log (factor a (D y) r j) =
      Real.log A -
        (∑ y ∈ univ.filter (fun y => D y j ≠ decide (j < r)), κr y) *
          (Real.log A - Real.log B) := by
    rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, hκ1, one_mul, Finset.sum_filter]
  rw [hsum]
  have hnn : 0 ≤ Real.log A - Real.log B := by linarith
  have := mul_le_mul_of_nonneg_right herr hnn
  simp only [g]
  rw [← hA, ← hB]
  linarith

/-- Erwarteter Logarithmus des Ranggewichts bei wahrem Rang `r`. -/
theorem expected_log_rankWeight (q : ℕ) (a e : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (κr : Y → ℝ) (hκ1 : ∑ y, κr y = 1)
    (D : Y → ℕ → Bool) (r : ℕ) (hr : r ∈ Icc 1 q)
    (herr : ∀ j ∈ Icc 1 (q - 1),
      ∑ y ∈ univ.filter (fun y => D y j ≠ decide (j < r)), κr y ≤ e) :
    T a e (r - 1) + T a e (q - r) ≤ ∑ y, κr y * Real.log (rankWeight q a (D y) r) := by
  have hlogprod : ∀ y, Real.log (rankWeight q a (D y) r) =
      ∑ j ∈ Icc 1 (q - 1), Real.log (factor a (D y) r j) := by
    intro y
    rw [rankWeight_eq_prod_factor q a (D y) r hr, Real.log_prod]
    intro j _
    exact (factor_pos a ha (by linarith) (D y) r j).ne'
  calc T a e (r - 1) + T a e (q - r)
      = ∑ j ∈ Icc 1 (q - 1), g a e (dist r j) := (sum_g_dist a e q r hr).symm
    _ ≤ ∑ j ∈ Icc 1 (q - 1), ∑ y, κr y * Real.log (factor a (D y) r j) :=
        Finset.sum_le_sum fun j hj =>
          expected_log_factor a e ha ha' κr hκ1 D r j (herr j hj)
    _ = ∑ y, κr y * Real.log (rankWeight q a (D y) r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hlogprod y, Finset.mul_sum]

/-- **Lemma 1.** Sei `q ≥ 1`, `0 < a < 1/2`, der Rang uniform auf `{1, …, q}` und
`κ r` das bedingte Gesetz der Beobachtung bei Rang `r`. Gilt für jeden wahren Rang `r` und jede
Schwelle `j`, dass das Bit `D_j` mit Wahrscheinlichkeit höchstens `e` von `1_{R > j}` abweicht,
dann ist `I(R; Y) ≥ J_q(a, e)`. Die Fehler dürfen beliebig voneinander abhängen. -/
theorem lemma1 (q : ℕ) (hq : 1 ≤ q) (a e : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (κ : ℕ → Y → ℝ) (hκ0 : ∀ r ∈ Icc 1 q, ∀ y, 0 ≤ κ r y)
    (hκ1 : ∀ r ∈ Icc 1 q, ∑ y, κ r y = 1)
    (D : Y → ℕ → Bool)
    (herr : ∀ r ∈ Icc 1 q, ∀ j ∈ Icc 1 (q - 1),
      ∑ y ∈ univ.filter (fun y => D y j ≠ decide (j < r)), κ r y ≤ e) :
    J q a e ≤ mutualInfo q κ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hjoint0 : ∀ r ∈ Icc 1 q, ∀ y, 0 ≤ joint q κ r y := fun r hr y =>
    div_nonneg (hκ0 r hr y) hqpos.le
  -- Schritt A: relative Entropie gegen die Ranggewichte, für jedes feste `y`
  have hA : ∀ y, ∑ r ∈ Icc 1 q,
      joint q κ r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) ≤
        ∑ r ∈ Icc 1 q, joint q κ r y * Real.log (κ r y / marg q κ y) := by
    intro y
    have hterm : ∀ r ∈ Icc 1 q,
        joint q κ r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) +
          (joint q κ r y - rankWeight q a (D y) r * marg q κ y) ≤
            joint q κ r y * Real.log (κ r y / marg q κ y) := by
      intro r hr
      have hm : κ r y / (q : ℝ) ≤ marg q κ y :=
        Finset.single_le_sum (f := fun r => joint q κ r y) (fun i hi => hjoint0 i hi y) hr
      exact term_bound (q : ℝ) (κ r y) (marg q κ y) (rankWeight q a (D y) r) hqpos
        (hκ0 r hr y) hm (rankWeight_pos q a ha (by linarith) (D y) r hr)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_rankWeight q hq a (D y), one_mul] at hsum
    have hz : ∑ r ∈ Icc 1 q, joint q κ r y - marg q κ y = 0 := by simp [marg]
    linarith
  -- Schritt B: Summe über `y` und Auswertung der erwarteten Logarithmen
  have hB : ∀ r ∈ Icc 1 q,
      (Real.log (q : ℝ) + (T a e (r - 1) + T a e (q - r))) / (q : ℝ) ≤
        ∑ y, joint q κ r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) := by
    intro r hr
    have hE := expected_log_rankWeight q a e ha ha' (κ r) (hκ1 r hr) D r hr (herr r hr)
    have hrew : ∑ y, joint q κ r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) =
        (Real.log (q : ℝ) * ∑ y, κ r y +
          ∑ y, κ r y * Real.log (rankWeight q a (D y) r)) / (q : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [joint]
      ring
    rw [hrew, hκ1 r hr, mul_one]
    exact div_le_div_of_nonneg_right (by linarith) hqpos.le
  calc J q a e
      = ∑ r ∈ Icc 1 q, (Real.log (q : ℝ) + (T a e (r - 1) + T a e (q - r))) / (q : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, sum_T_both]
        simp only [J, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : ((q + 1 - 1 : ℕ) : ℝ) = (q : ℝ) := by simp
        rw [this]
        field_simp
    _ ≤ ∑ r ∈ Icc 1 q, ∑ y,
          joint q κ r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) :=
        Finset.sum_le_sum hB
    _ = ∑ y, ∑ r ∈ Icc 1 q,
          joint q κ r y * (Real.log (q : ℝ) + Real.log (rankWeight q a (D y) r)) :=
        Finset.sum_comm
    _ ≤ ∑ y, ∑ r ∈ Icc 1 q, joint q κ r y * Real.log (κ r y / marg q κ y) :=
        Finset.sum_le_sum fun y _ => hA y
    _ = mutualInfo q κ := by
        rw [mutualInfo, Finset.sum_comm]

/-- Bedingte Entropie `H(R ∣ Y) = -∑_{r,y} ℙ(r, y) ln ℙ(r ∣ y)`. -/
noncomputable def condEntropy (q : ℕ) (κ : ℕ → Y → ℝ) : ℝ :=
  -∑ r ∈ Icc 1 q, ∑ y, joint q κ r y * Real.log (joint q κ r y / marg q κ y)

/-- Übereinstimmung mit der Definition des Manuskripts: `I(R; Y) = H(R) - H(R ∣ Y)` mit
`H(R) = ln q` für den uniformen Rang. -/
theorem mutualInfo_eq (q : ℕ) (hq : 1 ≤ q) (κ : ℕ → Y → ℝ)
    (hκ0 : ∀ r ∈ Icc 1 q, ∀ y, 0 ≤ κ r y) (hκ1 : ∀ r ∈ Icc 1 q, ∑ y, κ r y = 1) :
    mutualInfo q κ = Real.log (q : ℝ) - condEntropy q κ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hjoint0 : ∀ r ∈ Icc 1 q, ∀ y, 0 ≤ joint q κ r y := fun r hr y =>
    div_nonneg (hκ0 r hr y) hqpos.le
  have hterm : ∀ r ∈ Icc 1 q, ∀ y, joint q κ r y * Real.log (κ r y / marg q κ y) =
      joint q κ r y * Real.log (q : ℝ) +
        joint q κ r y * Real.log (joint q κ r y / marg q κ y) := by
    intro r hr y
    rcases (hjoint0 r hr y).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hm : joint q κ r y ≤ marg q κ y :=
        Finset.single_le_sum (f := fun r => joint q κ r y) (fun i hi => hjoint0 i hi y) hr
      have hmpos : 0 < marg q κ y := lt_of_lt_of_le hpos hm
      have hk : κ r y / marg q κ y = (q : ℝ) * (joint q κ r y / marg q κ y) := by
        simp only [joint]
        field_simp
      rw [hk, Real.log_mul hqpos.ne' (div_pos hpos hmpos).ne']
      ring
  have hone : ∑ r ∈ Icc 1 q, ∑ y, joint q κ r y = 1 := by
    have : ∀ r ∈ Icc 1 q, ∑ y, joint q κ r y = 1 / (q : ℝ) := by
      intro r hr
      simp only [joint]
      rw [← Finset.sum_div, hκ1 r hr]
    rw [Finset.sum_congr rfl this]
    simp
    field_simp
  simp only [mutualInfo, condEntropy]
  rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun y _ => hterm r hr y]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hone]
  ring

end Main

end EntropiePerm
