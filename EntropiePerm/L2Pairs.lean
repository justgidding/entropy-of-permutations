import EntropiePerm.DeleteName
import EntropiePerm.L2Pure

open Finset
open EntropiePerm.DeleteName

namespace EntropiePerm
namespace PairDeletion

/-- The cost of the surviving pair at reference distance d. -/
noncomputable def weight (a e : ℝ) (d : ℕ) : ℝ :=
  uGewicht a d + e * vGewicht a d

/-- The right side of Manuscript (6), with separate inversion probabilities. -/
noncomputable def pairCost {k : ℕ} (p : Word k → ℝ) (a : ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, if i < j then weight a (prBefore p j i) (j.val-i.val) else 0

/-- The row index in DeleteName is one-based; reference names are zero-based. -/
private theorem sum_idx (n : ℕ) (f : Fin (n+1) → ℝ) :
    ∑ r ∈ Icc 1 (n+1), f (idx n r) = ∑ x, f x := by
  classical
  apply Finset.sum_bij (fun r _ => idx n r)
  · simp
  · intro r hr s hs h
    have he := congrArg Fin.val h
    rw [idx_val r hr, idx_val s hs] at he
    have := (mem_Icc.mp hr).1
    have := (mem_Icc.mp hs).1
    omega
  · intro x _
    have hx : x.val + 1 ∈ Icc 1 (n+1) := mem_Icc.mpr ⟨by omega, by omega⟩
    exact ⟨x.val+1, hx, Fin.ext (by rw [idx_val _ hx]; omega)⟩
  · simp

theorem shorter_comparison_exact {n : ℕ} (p : Word (n+2) → ℝ) (i j : Fin (n+1)) :
    prBefore (shorter (marg (n+2) (rows p))) j i =
      (∑ x : Fin (n+2), prBefore p (x.succAbove j) (x.succAbove i)) / (n+2 : ℕ) := by
  classical
  rw [shorter_comparison]
  have havg : prBefore (marg (n+2) (rows p)) j.succ i.succ =
      (∑ r ∈ Icc 1 (n+2), prBefore (rows p r) j.succ i.succ) / (n+2 : ℕ) := by
    simp only [prBefore, marg, joint]
    rw [sum_comm]
    simp [sum_div]
  rw [havg]
  congr 1
  simp only [row_comparison]
  simpa [names] using
    sum_idx (n+1) (fun x => prBefore p (x.succAbove j) (x.succAbove i))

private theorem omit_twice {n : ℕ} (r : Fin (n+1)) (f : Fin (n+1) → Fin (n+1) → ℝ)
    (hf : ∀ x, f r x = 0) (hf' : ∀ x, f x r = 0) :
    ∑ i, ∑ j, f i j = ∑ i : Fin n, ∑ j : Fin n, f (r.succAbove i) (r.succAbove j) := by
  classical
  rw [Fin.sum_univ_succAbove (fun i => ∑ j, f i j) r]
  simp only [hf, sum_const_zero, zero_add]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succAbove (f (r.succAbove i)) r, hf', zero_add]

/-- Distance in an ordered pair after deletion, if both endpoints survive. -/
private def residualDistance {N : ℕ} (x i j : Fin N) : ℕ :=
  j.val-i.val-(if i < x ∧ x < j then 1 else 0)

private theorem residualDistance_succAbove {n : ℕ} (x : Fin (n+1)) (i j : Fin n)
    (h : i < j) : residualDistance x (x.succAbove i) (x.succAbove j) = j.val-i.val := by
  have hc : i.castSucc < j.castSucc := h
  by_cases hj : j.castSucc < x
  · have hi := lt_trans hc hj
    rw [Fin.succAbove_of_castSucc_lt x i hi, Fin.succAbove_of_castSucc_lt x j hj]
    simp [residualDistance, not_lt_of_gt hj]
  · have hxj : x ≤ j.castSucc := le_of_not_gt hj
    rw [Fin.succAbove_of_le_castSucc x j hxj]
    by_cases hx : x ≤ i.castSucc
    · rw [Fin.succAbove_of_le_castSucc x i hx]
      have hn : ¬i.succ < x := by
        change ¬i.val+1 < x.val
        change x.val ≤ i.val at hx
        omega
      simp [residualDistance, hn]
    · have hi : i.castSucc < x := lt_of_not_ge hx
      rw [Fin.succAbove_of_castSucc_lt x i hi]
      have hj' : x < j.succ := by
        change x.val < j.val+1
        change x.val ≤ j.val at hxj
        omega
      simp only [residualDistance, hi, hj', and_self, ite_true, Fin.val_castSucc, Fin.val_succ]
      have hij : i.val < j.val := h
      omega

private noncomputable def surviving {n : ℕ} (p : Word n → ℝ) (a : ℝ)
    (x i j : Fin n) : ℝ :=
  if i < j ∧ i ≠ x ∧ j ≠ x then weight a (prBefore p j i) (residualDistance x i j) else 0

private theorem survivor_sum {n : ℕ} (p : Word (n+2) → ℝ) (a : ℝ) (x : Fin (n+2)) :
    ∑ i, ∑ j, surviving p a x i j =
      ∑ i : Fin (n+1), ∑ j : Fin (n+1), if i < j then
        weight a (prBefore p (x.succAbove j) (x.succAbove i)) (j.val-i.val) else 0 := by
  classical
  rw [omit_twice x (surviving p a x) (by simp [surviving]) (by simp [surviving])]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have h := Fin.strictMono_succAbove x hij
    simp [surviving, hij, h, Fin.succAbove_ne, residualDistance_succAbove x i j hij]
  · have h : ¬x.succAbove i < x.succAbove j :=
      fun hh => hij ((Fin.strictMono_succAbove x).lt_iff_lt.mp hh)
    simp [surviving, hij, h]

private theorem weight_average {n : ℕ} (a : ℝ) (e : Fin (n+2) → ℝ) (d : ℕ) :
    (n+2 : ℕ) * weight a ((∑ x, e x)/(n+2 : ℕ)) d =
      ∑ x, weight a (e x) d := by
  classical
  simp only [weight, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul]
  have hn : ((n+2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn]

/-- Cost of the shorter mixture is the average surviving cost before deletion. -/
theorem average_survivors {n : ℕ} (p : Word (n+2) → ℝ) (a : ℝ) :
    (n+2 : ℕ) * pairCost (shorter (marg (n+2) (rows p))) a =
      ∑ x : Fin (n+2), ∑ i, ∑ j, surviving p a x i j := by
  classical
  simp_rw [survivor_sum]
  unfold pairCost
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    rw [shorter_comparison_exact]
    apply weight_average
  · simp [h]

private noncomputable def directed {N : ℕ} (p : Word N → ℝ) (a : ℝ) (i j : Fin N) : ℝ :=
  if i < j then -g a (prBefore p j i) (j.val-i.val) else 0

private noncomputable def ends {N : ℕ} (p : Word N → ℝ) (a : ℝ) (x i j : Fin N) : ℝ :=
  (if x = i then directed p a i j else 0) + (if x = j then directed p a i j else 0)

private theorem endpoint_sum {n : ℕ} (p : Word (n+2) → ℝ) (a : ℝ) (x : Fin (n+2)) :
    ∑ i, ∑ j, ends p a x i j =
      ∑ j : Fin (n+1), -g a (prBefore p (max x (x.succAbove j)) (min x (x.succAbove j)))
        (Nat.dist x.val (x.succAbove j).val) := by
  classical
  unfold ends
  simp only [sum_add_distrib]
  have hfirst : (∑ i, ∑ j, (if x = i then directed p a i j else 0)) =
      ∑ j, directed p a x j := by
    calc _ = ∑ i, (if i = x then ∑ j, directed p a x j else 0) := by
           refine sum_congr rfl fun i _ => ?_
           by_cases h : i = x
           · subst i
             simp
           · simp [h, Ne.symm h]
         _ = _ := by simp
  rw [hfirst]
  have hlast : (∑ i, ∑ j, (if x = j then directed p a i j else 0)) =
      ∑ i, directed p a i x := by simp
  rw [hlast, ← sum_add_distrib,
    Fin.sum_univ_succAbove (fun j => directed p a x j + directed p a j x) x]
  have hdiag : directed p a x x = 0 := by simp [directed]
  simp only [hdiag, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_gt_of_ne (Fin.ne_succAbove x j) with h | h
  · have hd : x.val ≤ (x.succAbove j).val := h.le
    simp [directed, h, not_lt_of_gt h, max_eq_right h.le, min_eq_left h.le,
      Nat.dist_eq_sub_of_le hd]
  · have hd : (x.succAbove j).val ≤ x.val := h.le
    simp [directed, h, not_lt_of_gt h, max_eq_left h.le, min_eq_right h.le,
      Nat.dist_eq_sub_of_le_right hd]

/-- Conservation of the weighted pair cost, including the contribution of the
two deletions in which one endpoint of a pair is the omitted name. -/
theorem pair_budget {n : ℕ} (p : Word (n+2) → ℝ) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    pairCost (shorter (marg (n+2) (rows p))) a +
      (∑ x : Fin (n+2), ∑ j : Fin (n+1),
        -g a (prBefore p (max x (x.succAbove j)) (min x (x.succAbove j)))
          (Nat.dist x.val (x.succAbove j).val)) / (n+2 : ℕ) = pairCost p a := by
  classical
  let f := fun x i j => surviving p a x i j + ends p a x i j
  have hsum : (∑ x, ∑ i, ∑ j, f x i j) = (n+2 : ℕ) * pairCost p a := by
    calc _ = ∑ i, ∑ x, ∑ j, f x i j := sum_comm
         _ = ∑ i, ∑ j, ∑ x, f x i j := sum_congr rfl fun _ _ => sum_comm
         _ = (n+2 : ℕ) * pairCost p a := by
           unfold pairCost
           rw [mul_sum]
           refine sum_congr rfl fun i _ => ?_
           rw [mul_sum]
           refine sum_congr rfl fun j _ => ?_
           by_cases h : i < j
           · simpa [f, surviving, ends, directed, residualDistance, weight, h] using
               (pairDeletion_fixed i j h a (prBefore p j i) ha ha')
           · simp [f, surviving, ends, directed, h]
  simp only [f, sum_add_distrib] at hsum
  rw [← average_survivors] at hsum
  simp_rw [endpoint_sum] at hsum
  have hn : (0 : ℝ) < (n+2 : ℕ) := by positivity
  calc _ = ((n+2 : ℕ) * pairCost (shorter (marg (n+2) (rows p))) a +
        (∑ x : Fin (n+2), ∑ j : Fin (n+1),
           -g a (prBefore p (max x (x.succAbove j)) (min x (x.succAbove j)))
             (Nat.dist x.val (x.succAbove j).val))) / (n+2 : ℕ) := by
          field_simp [ne_of_gt hn]
       _ = _ := (div_eq_iff (ne_of_gt hn)).2 (hsum.trans (mul_comm ..))

end PairDeletion

end EntropiePerm
