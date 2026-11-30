import EntropiePerm.Abstandsgewichte

/-! # Die endliche Entropieschranke zu Satz 2

Der logarithmische Summand von `vGewicht` hat nichtnegative, fallende erste
Differenzen. Die Rekursion seines gewichteten Mittels überträgt beide
Eigenschaften auf das Abstandsgewicht. Den probabilistischen Teil liefert
anschließend (8) für eine einzige Kemeny-Referenz.
-/

namespace EntropiePerm
open Finset

private noncomputable def kern (a x : ℝ) : ℝ :=
  Real.log ((x - a) / (x - 1 + a))

private lemma kern_differenz (a x : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (hx : 1 ≤ x) :
    kern a x - kern a (x + 1) =
      Real.log (1 + (1 - 2 * a) / ((x - 1 + a) * (x + 1 - a))) := by
  have h₁ : 0 < x - a := by linarith
  have h₂ : 0 < x - 1 + a := by linarith
  have h₃ : 0 < x + 1 - a := by linarith
  have h₄ : 0 < x + 1 - 1 + a := by linarith
  unfold kern
  rw [← Real.log_div (div_pos h₁ h₂).ne' (div_pos h₃ h₄).ne']
  congr 1
  field_simp
  ring

private lemma kern_differenzen (a x : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (hx : 1 ≤ x) :
    0 ≤ kern a x - kern a (x + 1) ∧
    kern a (x + 1) - kern a (x + 2) ≤ kern a x - kern a (x + 1) := by
  have hc : 0 ≤ 1 - 2 * a := by linarith
  have hd : 0 < (x - 1 + a) * (x + 1 - a) := mul_pos (by linarith) (by linarith)
  have hd' : (x - 1 + a) * (x + 1 - a) ≤ (x + 1 - 1 + a) * (x + 1 + 1 - a) := by nlinarith
  rw [show x + 2 = x + 1 + 1 by ring, kern_differenz a x ha ha' hx,
    kern_differenz a (x + 1) ha ha' (by linarith)]
  constructor
  · exact Real.log_nonneg (by linarith [div_nonneg hc hd.le])
  · apply Real.log_le_log
    · have := div_nonneg hc (le_trans hd.le hd')
      linarith
    · exact add_le_add_right (div_le_div_of_nonneg_left hc hd hd') 1

/-- Das Gewicht am Abstand null ist definitionsgemäß null. -/
theorem vGewicht_nonneg (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (D : ℕ) :
    0 ≤ vGewicht a D := by
  unfold vGewicht
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro d hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  apply (le_div_iff₀ (by linarith : 0 < (d : ℝ) - 1 + a)).2
  linarith

/-- Rekursion des mit den Rängen gewichteten Mittels. -/
private lemma gewicht_schritt (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 2) * vGewicht a (n + 1) =
      (n : ℝ) * vGewicht a n + 2 * kern a ((n : ℝ) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold vGewicht kern
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  push_cast
  field_simp
  ring

private lemma gewicht_luecken (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 3) * (vGewicht a (n + 1) - vGewicht a (n + 2)) =
      (n : ℝ) * (vGewicht a n - vGewicht a (n + 1)) +
        2 * (kern a ((n : ℝ) + 1) - kern a ((n : ℝ) + 2)) := by
  have h := gewicht_schritt a (n + 1) (by omega)
  push_cast at h
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at h
  linarith [gewicht_schritt a n hn]

/-- Die erste Differenz des Mittels dominiert zwei Drittel der nächsten
ersten Differenz des Kerns. Diese stärkere Invariante schließt die Induktion. -/
private lemma luecke_dominiert (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (n : ℕ) (hn : 1 ≤ n) :
    2 * (kern a ((n : ℝ) + 1) - kern a ((n : ℝ) + 2)) ≤
      3 * (vGewicht a n - vGewicht a (n + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := gewicht_schritt a 1 (by omega)
    have h₁ : vGewicht a 1 = kern a 1 := by norm_num [vGewicht, kern]
    have h₂ := (kern_differenzen a 1 ha ha' le_rfl).2
    norm_num at h h₂ ⊢
    linarith
  | succ n hn ih =>
    have h := gewicht_luecken a n hn
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hc := (kern_differenzen a ((n : ℝ) + 1) ha ha' (by linarith)).2
    have hm := mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr ih)
    have haux : 2 * (kern a ((n : ℝ) + 1) - kern a ((n : ℝ) + 2)) ≤
        3 * (vGewicht a (n + 1) - vGewicht a (n + 2)) := by
      apply le_of_mul_le_mul_left (a := (n : ℝ) + 3) _ (by linarith)
      nlinarith only [h, hm]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at hc ⊢
    exact le_trans (mul_le_mul_of_nonneg_left hc (by norm_num)) haux

theorem vGewicht_fallend (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (D : ℕ) (hD : 1 ≤ D) :
    vGewicht a (D + 1) ≤ vGewicht a D := by
  have hc := (kern_differenzen a ((D : ℝ) + 1) ha ha' (by linarith [Nat.cast_nonneg (α := ℝ) D])).1
  have h := luecke_dominiert a ha ha' D hD
  rw [show (D : ℝ) + 1 + 1 = D + 2 by ring] at hc
  linarith

theorem vGewicht_konvex (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (D : ℕ) (hD : 1 ≤ D) :
    vGewicht a (D + 1) - vGewicht a (D + 2) ≤ vGewicht a D - vGewicht a (D + 1) := by
  apply le_of_mul_le_mul_left (a := (D : ℝ) + 3) _ (by positivity)
  nlinarith only [gewicht_luecken a D hD, luecke_dominiert a ha ha' D hD]

private noncomputable def vorwaerts {k : ℕ} (f : Fin k → Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

private lemma vorwaerts_add {k : ℕ} (f g : Fin k → Fin k → ℝ) :
    vorwaerts (fun i j => f i j + g i j) = vorwaerts f + vorwaerts g := by
  simp only [vorwaerts, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [h]

private lemma vorwaerts_mul {k : ℕ} (c : ℝ) (f : Fin k → Fin k → ℝ) :
    vorwaerts (fun i j => c * f i j) = c * vorwaerts f := by
  simp only [vorwaerts, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [h]

private lemma vorwaerts_mono {k : ℕ} {f g : Fin k → Fin k → ℝ}
    (h : ∀ i j, i < j → f i j ≤ g i j) : vorwaerts f ≤ vorwaerts g := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hij : i < j <;> simp [hij, h i j]

private lemma sum_positionen (k : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin k, f (i.val + 1) = ∑ i ∈ Icc 1 k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simpa only [Fin.val_castSucc, Fin.val_last] using congrArg (· + f (k + 1)) ih

private lemma vorwaerts_abstand (k : ℕ) (f : ℕ → ℝ) :
    vorwaerts (fun i j : Fin k => f (j.val - i.val)) =
      ∑ i ∈ Icc 1 k, ∑ j ∈ Ioc i k, f (j - i) := by
  let g (i j : ℕ) : ℝ := if i < j then f (j - i) else 0
  have row (i : ℕ) (hi : 1 ≤ i) : ∑ j ∈ Icc 1 k, g i j = ∑ j ∈ Ioc i k, f (j - i) := by
    have hs : (Icc 1 k).filter (fun j => i < j) = Ioc i k := by
      ext j
      simp only [mem_filter, mem_Icc, mem_Ioc]
      omega
    simpa only [g, sum_filter] using congrArg (fun s : Finset ℕ => ∑ j ∈ s, f (j - i)) hs
  calc
    _ = ∑ i : Fin k, ∑ j : Fin k, g (i.val + 1) (j.val + 1) := by
      unfold vorwaerts
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [g, Nat.add_lt_add_iff_right, Nat.add_sub_add_right, Fin.lt_def]
    _ = ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, g i j := by
      rw [← sum_positionen k (fun i => ∑ j ∈ Icc 1 k, g i j)]
      exact sum_congr rfl fun i _ => sum_positionen k (g (i.val + 1))
    _ = _ := sum_congr rfl fun i hi => row i (mem_Icc.mp hi).1

/-- Die Paarentropieschranke von Seite 6 für e* = 1/2 - 2δ².
Die Referenz wird aus dem Gesetz gewählt, bevor (8) auf das Gewicht wirkt. -/
theorem satz2_paarSumme (k : ℕ) (p : Word k → ℝ) (hp : IsLaw p)
    (δ a : ℝ) (hδ : 0 ≤ δ) (hb : PairBiased δ p) (ha : 0 < a) (ha' : a < 1 / 2) :
    entropy p ≤ paarSumme k a (1 / 2 - 2 * δ ^ 2) := by
  obtain ⟨ρ, _, hρ⟩ := Kemeny.ungleichung8_manuskript p hp
  let b := Kemeny.abweichung p ρ
  let v (i j : Fin k) := vGewicht a (j.val - i.val)
  let u (i j : Fin k) := uGewicht a (j.val - i.val)
  have h8 := hρ (vGewicht a) (vGewicht_nonneg a ha ha') (vGewicht_fallend a ha ha')
    (vGewicht_konvex a ha ha')
  change 2 * vorwaerts (k := k) (fun i j => b i j ^ 2 * v i j) ≤
    vorwaerts (k := k) (fun i j => b i j * v i j) at h8
  have hsq : δ ^ 2 * vorwaerts v ≤ vorwaerts (fun i j => b i j ^ 2 * v i j) := by
    rw [← vorwaerts_mul]
    apply vorwaerts_mono
    intro i j hij
    apply mul_le_mul_of_nonneg_right _ (vGewicht_nonneg a ha ha' _)
    have hab : δ ≤ |b i j| := hb (ρ i) (ρ j) (ρ.injective.ne hij.ne)
    simpa only [sq_abs] using pow_le_pow_left₀ hδ hab 2
  have h6 : entropy p ≤ vorwaerts (fun i j => u i j + (1 / 2 * v i j + (-1) * (b i j * v i j))) := by
    apply (Kemeny.lemma2_referenz k p hp ρ a ha ha').trans
    apply vorwaerts_mono
    intro i j hij
    rw [Kemeny.umkehr_eq p hp ρ hij.ne]
    dsimp [u, v, b]
    exact le_of_eq (by ring)
  rw [vorwaerts_add, vorwaerts_add, vorwaerts_mul, vorwaerts_mul] at h6
  have heq : paarSumme k a (1 / 2 - 2 * δ ^ 2) =
      vorwaerts u + (1 / 2 - 2 * δ ^ 2) * vorwaerts v := by
    unfold paarSumme
    rw [← vorwaerts_abstand k (fun D => uGewicht a D + (1 / 2 - 2 * δ ^ 2) * vGewicht a D)]
    exact (vorwaerts_add u (fun i j => (1 / 2 - 2 * δ ^ 2) * v i j)).trans
      (congrArg (vorwaerts u + ·) (vorwaerts_mul (1 / 2 - 2 * δ ^ 2) v))
  rw [heq]
  linarith only [h6, h8, hsq]

/-- (5) mit dem quadratischen Fehleranteil aus Satz 2, für jedes k ≥ 1. -/
theorem satz2_ungleichung5 (k : ℕ) (hk : 1 ≤ k) (p : Word k → ℝ) (hp : IsLaw p)
    (δ a : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hb : PairBiased δ p)
    (ha : 0 < a) (ha' : a < 1 / 2) :
    let e := 1 / 2 - 2 * δ ^ 2
    (1 - 2 * e) * (1 - 2 * a) * Real.log (k.factorial : ℝ) -
      2 * (cConst a e - betaConst a e) * ((k : ℝ) - 1) ≤ deficit p := by
  dsimp only
  apply ungleichung5_aus_paarSumme k hk p a _ ha (by linarith)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hδ') (add_nonneg hδ (by norm_num : (0:ℝ) ≤ 1 / 2))]
  · nlinarith [sq_nonneg δ]
  · exact satz2_paarSumme k p hp δ a hδ hb ha ha'

#print axioms vGewicht_nonneg
#print axioms vGewicht_fallend
#print axioms vGewicht_konvex
#print axioms satz2_paarSumme
#print axioms satz2_ungleichung5

end EntropiePerm
