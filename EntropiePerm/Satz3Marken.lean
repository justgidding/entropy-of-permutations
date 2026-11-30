import EntropiePerm.Satz3Entfernen
import EntropiePerm.Satz3Zerlegung

/-! # Entfernen einer Markierung im konkreten Gesetz markLaw -/

open Finset Real

namespace EntropiePerm.Satz3Beweis

abbrev Muster (k : ℕ) := Fin k → Fin k → Bool

def streiche {k : ℕ} (x : Fin (k+1)) (w : Muster (k+1)) : Muster k :=
  fun a b => w (x.succAbove a) (x.succAbove b)

theorem bildgesetz {α : Type} [Fintype α] [PartialOrder α] {k : ℕ} (m : Fin (k+1) → α)
    (x : Fin (k+1)) : kuerzer (markLaw m) (streiche x) = markLaw (ohne m x) := by
  classical
  funext w
  unfold kuerzer markLaw
  rw [← sum_div]
  congr 1
  exact_mod_cast (show (∑ j ∈ univ.filter (fun v => streiche x v = w),
      (univ.filter (fun f : LinExt α => markWord m f = j)).card) =
      (univ.filter (fun f : LinExt α => markWord (ohne m x) f = w)).card by
    rw [sum_card_fiberwise_eq_card_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl)

theorem markLaw_gesetz {α : Type} [Fintype α] [PartialOrder α] {k : ℕ} (m : Fin k → α) :
    IsLaw (markLaw m) := by
  classical
  let : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  let L := (Fintype.orderIsoFinOfCardEq (LinearExtension α) (k := Fintype.card α) rfl).symm
  let : Nonempty (LinExt α) := ⟨⟨L.toEquiv, fun a b h =>
    L.strictMono (lt_of_le_of_ne (toLinearExtension.monotone h.le) h.ne)⟩⟩
  have hcard : (Fintype.card (LinExt α) : ℝ) ≠ 0 := by positivity
  constructor
  · intro w; unfold markLaw; positivity
  · unfold markLaw
    rw [← sum_div, ← Nat.cast_sum]
    simp [sum_card_fiberwise_eq_card_filter, hcard]

private def vor {k : ℕ} (x : Fin (k+1)) (w : Muster (k+1)) :=
  univ.filter (fun j : Fin k => w (x.succAbove j) x = true)

private def anker {k : ℕ} (y : Fin k) (v : Muster k) :=
  (univ.filter (fun j : Fin k => v j y = true)).card

/-- Zwischen x und dem Anker liegen i.val andere Marken.
1+i.val ist der absolute Abstand der beiden Positionen unter den Marken. -/
def abstandsIndex {k : ℕ} (x : Fin (k+1)) (y : Fin k) (w : Muster (k+1)) : Fin (k+1) :=
  let r := (vor x w).card
  let a := anker y (streiche x w)
  ⟨if r ≤ a then a-r else r-a-1, by
    have ha : a ≤ k := by simpa [a,anker] using (card_filter_le (s := (univ : Finset (Fin k))) (fun j => streiche x w j y = true))
    have hr : r ≤ k := by simpa [r,vor] using (card_filter_le (s := (univ : Finset (Fin k))) (fun j => w (x.succAbove j) x = true))
    split <;> omega⟩

private def seite {k : ℕ} (x : Fin (k+1)) (y : Fin k) (w : Muster (k+1)) : Bool :=
  decide ((vor x w).card ≤ anker y (streiche x w))

private theorem realisiert {α : Type} [Fintype α] [PartialOrder α] {k : ℕ} (m : Fin k → α)
    {w : Muster k} (h : 0 < markLaw m w) : ∃ f, markWord m f = w := by
  classical
  by_contra! hn
  simp [markLaw,hn] at h

private theorem rekonstruieren {α : Type} [Fintype α] [PartialOrder α] {k : ℕ}
    (m : Fin (k+1) → α) (hm : Function.Injective m) (x : Fin (k+1)) (y : Fin k) :
    Set.InjOn (fun w => (streiche x w, seite x y w, abstandsIndex x y w))
      {w | 0 < markLaw m w} := by
  rintro v hv w hw hcode
  obtain ⟨f,rfl⟩ := realisiert m hv
  obtain ⟨g,rfl⟩ := realisiert m hw
  let A := vor x (markWord m f)
  let B := vor x (markWord m g)
  have hshort := congrArg Prod.fst hcode
  change streiche x (markWord m f) = streiche x (markWord m g) at hshort
  have hs := congrArg (fun z : Muster k × Bool × Fin (k+1) => z.2.1) hcode
  have hd := congrArg (fun z : Muster k × Bool × Fin (k+1) => z.2.2.val) hcode
  simp only [seite,abstandsIndex,hshort] at hs hd
  have hcard : A.card = B.card := by
    dsimp [A,B]
    split at hd <;> split at hd <;> simp_all <;> omega
  have hab (i j : Fin k) :
      f.1 (m (x.succAbove i)) < f.1 (m (x.succAbove j)) ↔
      g.1 (m (x.succAbove i)) < g.1 (m (x.succAbove j)) := by
    simpa [streiche,markWord] using congrFun (congrFun hshort i) j
  have hmem (j : Fin k) : j ∈ A ↔ f.1 (m (x.succAbove j)) < f.1 (m x) := by simp [A,vor,markWord]
  have hmem' (j : Fin k) : j ∈ B ↔ g.1 (m (x.succAbove j)) < g.1 (m x) := by simp [B,vor,markWord]
  have hAB : A = B := by
    by_cases h : A ⊆ B
    · exact eq_of_subset_of_card_le h hcard.ge
    · apply Eq.symm
      apply eq_of_subset_of_card_le _ hcard.le
      obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp h
      intro j hj
      by_contra hj'
      have hf := lt_of_lt_of_le ((hmem i).1 hi) (le_of_not_gt fun h => hj' ((hmem j).2 h))
      have hg := lt_of_lt_of_le ((hmem' j).1 hj) (le_of_not_gt fun h => hi' ((hmem' i).2 h))
      exact (not_lt_of_gt ((hab i j).1 hf)) hg
  have hxj (j : Fin k) : f.1 (m (x.succAbove j)) < f.1 (m x) ↔
      g.1 (m (x.succAbove j)) < g.1 (m x) := by rw [← hmem, ← hmem', hAB]
  funext i j
  by_cases hi : i = x
  · subst i
    by_cases hj : j = x
    · simp [hj,markWord]
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      have hf := f.1.injective.ne (hm.ne (x.succAbove_ne l))
      have hg := g.1.injective.ne (hm.ne (x.succAbove_ne l))
      apply decide_eq_decide.mpr
      simpa only [not_lt, le_iff_lt_or_eq, hf.symm, hg.symm, or_false] using not_congr (hxj l)
  · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hi
    by_cases hj : j = x
    · subst j
      exact decide_eq_decide.mpr (hxj l)
    · obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hj
      exact congrFun (congrFun hshort l) t

noncomputable def mittlererAbstand {α : Type} [Fintype α] [PartialOrder α] {k : ℕ}
    (m : Fin (k+1) → α) (x : Fin (k+1)) (y : Fin k) : ℝ :=
  ∑ w, markLaw m w * (((abstandsIndex x y w).val : ℝ) + 1)

/-- Die kürzere Liste enthält sämtliche möglichen dritten Marken. -/
def liegtZwischen {k : ℕ} (x : Fin (k+1)) (y z : Fin k) (w : Muster (k+1)) : Bool :=
  let a := x.succAbove y
  let b := x.succAbove z
  (w x b && w b a) || (w a b && w b x)

theorem index_zaehlt_zwischen {α : Type} [Fintype α] [PartialOrder α] {k : ℕ}
    (m : Fin (k+1) → α) (hm : Function.Injective m) (x : Fin (k+1)) (y : Fin k)
    (f : LinExt α) :
    (abstandsIndex x y (markWord m f)).val =
      (univ.filter (fun z => liegtZwischen x y z (markWord m f) = true)).card := by
  let L (j : Fin k) := f.1 (m (x.succAbove j))
  let X := f.1 (m x)
  let A := univ.filter (fun j => L j < X)
  let B := univ.filter (fun j => L j < L y)
  let C := univ.filter (fun j => (X < L j ∧ L j < L y) ∨ (L y < L j ∧ L j < X))
  have hL : Function.Injective L := f.1.injective.comp (hm.comp x.succAbove_right_injective)
  have hX (j) : L j ≠ X := f.1.injective.ne (hm.ne (x.succAbove_ne j))
  have hA : vor x (markWord m f) = A := by ext j; simp [vor,A,L,X,markWord]
  have hB : anker y (streiche x (markWord m f)) = B.card := by simp [anker,B,streiche,markWord,L]
  have hC : (univ.filter (fun z => liegtZwischen x y z (markWord m f) = true)) = C := by
    ext j; simp [liegtZwischen,markWord,C,L,X]
  simp only [abstandsIndex,hA,hB,hC]
  rcases lt_or_gt_of_ne (hX y) with h | h
  · have hsub : B ⊆ A := by intro j hj; exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hj).2).trans h⟩
    have hy : y ∈ A \ B := by simp [A,B,h]
    have heq : C = (A \ B).erase y := by
      ext j
      simp only [C,A,B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,Finset.mem_sdiff]
      have := hL.ne (a₁ := j) (a₂ := y)
      have := hX j
      grind
    have hcard := card_sdiff_of_subset hsub
    have hpos := card_pos.mpr ⟨y,hy⟩
    have hlt : B.card < A.card := by omega
    simp only [hlt.not_ge, ↓reduceIte, heq, card_erase_of_mem hy, hcard]
  · have hsub : A ⊆ B := by intro j hj; exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hj).2).trans h⟩
    have heq : C = B \ A := by
      ext j
      simp only [C,A,B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
      have := hX j
      grind
    simp only [Finset.card_le_card hsub, ↓reduceIte, heq, card_sdiff_of_subset hsub]

/-- Linearität des Erwartungswerts. Die Summe läuft über die übrigen
Marken einschließlich des Ankers, dessen Zwischenereignis leer ist. -/
theorem mittlererAbstand_eq_summe {α : Type} [Fintype α] [PartialOrder α] {k : ℕ}
    (m : Fin (k+1) → α) (hm : Function.Injective m) (x : Fin (k+1)) (y : Fin k) :
    mittlererAbstand m x y = 1 + ∑ z, ∑ w ∈ univ.filter
      (fun w => liegtZwischen x y z w = true), markLaw m w := by
  classical
  let p := markLaw m
  let E (z : Fin k) (w : Muster (k+1)) := liegtZwischen x y z w = true
  have hw (w : Muster (k+1)) : p w * ((abstandsIndex x y w).val : ℝ) =
      ∑ z, if E z w then p w else 0 := by
    by_cases h : 0 < p w
    · obtain ⟨f,rfl⟩ := realisiert m h
      rw [index_zaehlt_zwischen m hm x y f, ← sum_filter]
      simp [E,mul_comm]
    · have hz := le_antisymm (le_of_not_gt h) ((markLaw_gesetz m).1 w)
      simp [hz]
  unfold mittlererAbstand
  change (∑ w, p w * _) = _
  simp_rw [mul_add,mul_one]
  rw [sum_add_distrib,(markLaw_gesetz m).2,add_comm]
  congr 1
  rw [sum_congr rfl (fun w _ => hw w),sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_filter]

/-- Entropiekosten für die Vergleichsmuster aus Statements.lean, auf dem
unveränderten Raum der linearen Erweiterungen der vollen Ordnung. -/
theorem markierungEntfernen {α : Type} [Fintype α] [PartialOrder α] {k : ℕ}
    (m : Fin (k+1) → α) (hm : Function.Injective m) (x : Fin (k+1)) (y : Fin k)
    {M : ℝ} (hM : 0 < M) (hD : mittlererAbstand m x y ≤ M) :
    entropy (markLaw m) ≤ entropy (markLaw (ohne m x)) + log 2 + 1 + log M := by
  have h := entropieEntfernen _ (markLaw_gesetz m) (streiche x) (seite x y)
    (abstandsIndex x y) (rekonstruieren m hm x y) hM hD
  rwa [bildgesetz] at h

/-- Offene Brücke von der Geometrie zur diskreten Entropie. Die Markenwahl
darf von der Ordnung und m abhängen, aber nicht von der gezogenen Erweiterung. -/
def Rangabstandsschranke (q G : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (n : ℕ) (m : Fin (n+2) → α),
    Function.Injective m → Selten q m → ∃ (x : Fin (n+2)) (y : Fin (n+1)),
      mittlererAbstand m x y ≤ G * (1 + (log (((n+2 : ℕ) : ℝ)+2))^2)

theorem einzelschritt_aus_abstand {q G : ℝ} (hG : 0 < G) (h : Rangabstandsschranke q G) :
    Einzelschritt q (3 + |log G|) := by
  intro α _ _ n m hm hs
  obtain ⟨x,y,hxy⟩ := h α n m hm hs
  let L := log (((n+2 : ℕ) : ℝ)+2)
  have hL : 1 ≤ L := by
    have h3 : 1 ≤ log 3 := by linarith [Real.log_three_gt_d9]
    exact h3.trans (log_le_log (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hl := log_nonneg hL
  have hM : 0 < G*(1+L^2) := by positivity
  have hl2 : log (1+L^2) ≤ log 2 + 2*log L := by
    calc
      _ ≤ log (2*L^2) := log_le_log (by positivity) (by nlinarith [sq_nonneg (L-1)])
      _ = _ := by rw [log_mul (by norm_num) (by positivity), log_pow]; norm_num
  refine ⟨x, (markierungEntfernen m hm x y hM hxy).trans ?_⟩
  change _ ≤ _ + (3+|log G|)*(1+log L)
  rw [log_mul hG.ne' (by positivity)]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), le_abs_self (log G),
    mul_nonneg (abs_nonneg (log G)) hl]

/-- Eine einzige uniforme Rangabstandsschranke genügt für Satz 3 aus Statements. -/
theorem satz3_aus_rangabstand (h : ∀ q : ℝ, 0 < q → q < exp (-1) →
    ∃ G : ℝ, 0 < G ∧ Rangabstandsschranke q G) : Satz3 := by
  apply schranke10
  intro q hq hq'
  obtain ⟨G,hG,hD⟩ := h q hq hq'
  exact ⟨_, by positivity, einzelschritt_aus_abstand hG hD⟩

end EntropiePerm.Satz3Beweis
