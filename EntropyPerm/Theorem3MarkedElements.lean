import EntropyPerm.Theorem3InsertionCost
import EntropyPerm.Theorem3Deletion

/-! # Removing a mark from the law `markLaw` -/

open Finset Real

namespace EntropyPerm.Theorem3Proof

abbrev ComparisonPattern (k : ℕ) := Fin k → Fin k → Bool

def eraseMark {k : ℕ} (x : Fin (k+1)) (w : ComparisonPattern (k+1)) : ComparisonPattern k :=
  fun a b => w (x.succAbove a) (x.succAbove b)

theorem markLaw_pushforward {α : Type} [Fintype α] [PartialOrder α] {k : ℕ} (m : Fin (k+1) → α)
    (x : Fin (k+1)) : pushforwardLaw (markLaw m) (eraseMark x) = markLaw (omitMark m x) := by
  classical
  funext w
  unfold pushforwardLaw markLaw
  rw [← sum_div]
  congr 1
  exact_mod_cast (show (∑ j ∈ univ.filter (fun v => eraseMark x v = w),
      (univ.filter (fun f : LinExt α => markWord m f = j)).card) =
      (univ.filter (fun f : LinExt α => markWord (omitMark m x) f = w)).card by
    rw [sum_card_fiberwise_eq_card_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl)

theorem markLaw_isLaw {α : Type} [Fintype α] [PartialOrder α] {k : ℕ} (m : Fin k → α) :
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

private def predecessors {k : ℕ} (x : Fin (k+1)) (w : ComparisonPattern (k+1)) :=
  univ.filter (fun j : Fin k => w (x.succAbove j) x = true)

private def anchorPredecessorCount {k : ℕ} (y : Fin k) (v : ComparisonPattern k) :=
  (univ.filter (fun j : Fin k => v j y = true)).card

/-- If i.val other marks lie between x and the anchor, their absolute rank distance among the marks
is 1+i.val. -/
def distanceIndex {k : ℕ} (x : Fin (k+1)) (y : Fin k) (w : ComparisonPattern (k+1)) : Fin (k+1) :=
  let r := (predecessors x w).card
  let a := anchorPredecessorCount y (eraseMark x w)
  ⟨if r ≤ a then a-r else r-a-1, by
    have ha : a ≤ k := by simpa [a,anchorPredecessorCount] using (card_filter_le (s := (univ : Finset (Fin k))) (fun j => eraseMark x w j y = true))
    have hr : r ≤ k := by simpa [r,predecessors] using (card_filter_le (s := (univ : Finset (Fin k))) (fun j => w (x.succAbove j) x = true))
    split <;> omega⟩

private def insertionSide {k : ℕ} (x : Fin (k+1)) (y : Fin k) (w : ComparisonPattern (k+1)) : Bool :=
  decide ((predecessors x w).card ≤ anchorPredecessorCount y (eraseMark x w))

private theorem realized_pattern {α : Type} [Fintype α] [PartialOrder α] {k : ℕ} (m : Fin k → α)
    {w : ComparisonPattern k} (h : 0 < markLaw m w) : ∃ f, markWord m f = w := by
  classical
  by_contra! hn
  simp [markLaw,hn] at h

private theorem reconstruct_pattern {α : Type} [Fintype α] [PartialOrder α] {k : ℕ}
    (m : Fin (k+1) → α) (hm : Function.Injective m) (x : Fin (k+1)) (y : Fin k) :
    Set.InjOn (fun w => (eraseMark x w, insertionSide x y w, distanceIndex x y w))
      {w | 0 < markLaw m w} := by
  rintro v hv w hw hcode
  obtain ⟨f,rfl⟩ := realized_pattern m hv
  obtain ⟨g,rfl⟩ := realized_pattern m hw
  let A := predecessors x (markWord m f)
  let B := predecessors x (markWord m g)
  have hshort := congrArg Prod.fst hcode
  change eraseMark x (markWord m f) = eraseMark x (markWord m g) at hshort
  have hs := congrArg (fun z : ComparisonPattern k × Bool × Fin (k+1) => z.2.1) hcode
  have hd := congrArg (fun z : ComparisonPattern k × Bool × Fin (k+1) => z.2.2.val) hcode
  simp only [insertionSide,distanceIndex,hshort] at hs hd
  have hcard : A.card = B.card := by
    dsimp [A,B]
    split at hd <;> split at hd <;> simp_all <;> omega
  have hab (i j : Fin k) :
      f.1 (m (x.succAbove i)) < f.1 (m (x.succAbove j)) ↔
      g.1 (m (x.succAbove i)) < g.1 (m (x.succAbove j)) := by
    simpa [eraseMark,markWord] using congrFun (congrFun hshort i) j
  have hmem (j : Fin k) : j ∈ A ↔ f.1 (m (x.succAbove j)) < f.1 (m x) := by simp [A,predecessors,markWord]
  have hmem' (j : Fin k) : j ∈ B ↔ g.1 (m (x.succAbove j)) < g.1 (m x) := by simp [B,predecessors,markWord]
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

noncomputable def meanRankDistance {α : Type} [Fintype α] [PartialOrder α] {k : ℕ}
    (m : Fin (k+1) → α) (x : Fin (k+1)) (y : Fin k) : ℝ :=
  ∑ w, markLaw m w * (((distanceIndex x y w).val : ℝ) + 1)

/-- The shorter list contains all candidates for a third mark. -/
def liesBetween {k : ℕ} (x : Fin (k+1)) (y z : Fin k) (w : ComparisonPattern (k+1)) : Bool :=
  let a := x.succAbove y
  let b := x.succAbove z
  (w x b && w b a) || (w a b && w b x)

theorem distanceIndex_counts_between {α : Type} [Fintype α] [PartialOrder α] {k : ℕ}
    (m : Fin (k+1) → α) (hm : Function.Injective m) (x : Fin (k+1)) (y : Fin k)
    (f : LinExt α) :
    (distanceIndex x y (markWord m f)).val =
      (univ.filter (fun z => liesBetween x y z (markWord m f) = true)).card := by
  let L (j : Fin k) := f.1 (m (x.succAbove j))
  let X := f.1 (m x)
  let A := univ.filter (fun j => L j < X)
  let B := univ.filter (fun j => L j < L y)
  let C := univ.filter (fun j => (X < L j ∧ L j < L y) ∨ (L y < L j ∧ L j < X))
  have hL : Function.Injective L := f.1.injective.comp (hm.comp x.succAbove_right_injective)
  have hX (j) : L j ≠ X := f.1.injective.ne (hm.ne (x.succAbove_ne j))
  have hA : predecessors x (markWord m f) = A := by ext j; simp [predecessors,A,L,X,markWord]
  have hB : anchorPredecessorCount y (eraseMark x (markWord m f)) = B.card := by simp [anchorPredecessorCount,B,eraseMark,markWord,L]
  have hC : (univ.filter (fun z => liesBetween x y z (markWord m f) = true)) = C := by
    ext j; simp [liesBetween,markWord,C,L,X]
  simp only [distanceIndex,hA,hB,hC]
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

/-- By linearity of expectation, sum over the remaining marks. The anchor itself contributes zero
because its between-event is empty. -/
theorem meanRankDistance_eq_sum {α : Type} [Fintype α] [PartialOrder α] {k : ℕ}
    (m : Fin (k+1) → α) (hm : Function.Injective m) (x : Fin (k+1)) (y : Fin k) :
    meanRankDistance m x y = 1 + ∑ z, ∑ w ∈ univ.filter
      (fun w => liesBetween x y z w = true), markLaw m w := by
  classical
  let p := markLaw m
  let E (z : Fin k) (w : ComparisonPattern (k+1)) := liesBetween x y z w = true
  have hw (w : ComparisonPattern (k+1)) : p w * ((distanceIndex x y w).val : ℝ) =
      ∑ z, if E z w then p w else 0 := by
    by_cases h : 0 < p w
    · obtain ⟨f,rfl⟩ := realized_pattern m h
      rw [distanceIndex_counts_between m hm x y f, ← sum_filter]
      simp [E,mul_comm]
    · have hz := le_antisymm (le_of_not_gt h) ((markLaw_isLaw m).1 w)
      simp [hz]
  unfold meanRankDistance
  change (∑ w, p w * _) = _
  simp_rw [mul_add,mul_one]
  rw [sum_add_distrib,(markLaw_isLaw m).2,add_comm]
  congr 1
  rw [sum_congr rfl (fun w _ => hw w),sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_filter]

/-- Entropy cost for the comparison patterns in `Statements.lean`, measured on linear extensions of
the original full poset. -/
theorem entropy_bound_for_removing_mark {α : Type} [Fintype α] [PartialOrder α] {k : ℕ}
    (m : Fin (k+1) → α) (hm : Function.Injective m) (x : Fin (k+1)) (y : Fin k)
    {M : ℝ} (hM : 0 < M) (hD : meanRankDistance m x y ≤ M) :
    entropy (markLaw m) ≤ entropy (markLaw (omitMark m x)) + log 2 + 1 + log M := by
  have h := entropy_le_after_deletion _ (markLaw_isLaw m) (eraseMark x) (insertionSide x y)
    (distanceIndex x y) (reconstruct_pattern m hm x y) hM hD
  rwa [markLaw_pushforward] at h

/-- Geometric bound used by the discrete entropy argument. The choice of marks may depend on the
poset and m but must be made before sampling the extension. -/
def RankDistanceBound (q G : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (n : ℕ) (m : Fin (n+2) → α),
    Function.Injective m → RareOrientation q m → ∃ (x : Fin (n+2)) (y : Fin (n+1)),
      meanRankDistance m x y ≤ G * (1 + (log (((n+2 : ℕ) : ℝ)+2))^2)

theorem deletionStep_of_rankDistanceBound {q G : ℝ} (hG : 0 < G) (h : RankDistanceBound q G) :
    DeletionStep q (3 + |log G|) := by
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
  refine ⟨x, (entropy_bound_for_removing_mark m hm x y hM hxy).trans ?_⟩
  change _ ≤ _ + (3+|log G|)*(1+log L)
  rw [log_mul hG.ne' (by positivity)]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), le_abs_self (log G),
    mul_nonneg (abs_nonneg (log G)) hl]

/-- A single uniform bound on the mean rank distance suffices for Theorem 3. -/
theorem theorem3_of_rankDistanceBound (h : ∀ q : ℝ, 0 < q → q < exp (-1) →
    ∃ G : ℝ, 0 < G ∧ RankDistanceBound q G) : Theorem3 := by
  apply bound10
  intro q hq hq'
  obtain ⟨G,hG,hD⟩ := h q hq hq'
  exact ⟨_, by positivity, deletionStep_of_rankDistanceBound hG hD⟩

end EntropyPerm.Theorem3Proof
