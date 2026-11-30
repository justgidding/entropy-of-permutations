import EntropiePerm.Statements

open Finset
open Equiv.Perm (decomposeFin' decomposeFin'Symm)

namespace EntropiePerm
namespace DeleteName

variable {n : ℕ}

-- Name zero is new. All remaining names are relabelled in increasing order.
noncomputable def names (i : Fin (n + 2)) : Word (n + 2) :=
  decomposeFin'Symm i (Equiv.refl _)

noncomputable def original (i : Fin (n + 2)) : Word (n+2) ≃ Word (n+2) :=
  (names i).equivCongr (Equiv.refl _)

theorem original_at (i : Fin (n+2)) (y : Word (n+2)) (j : Fin (n+2)) :
    original i y (names i j) = y j := by simp [original]

def idx (n r : ℕ) : Fin (n+1) := ⟨(r-1) % (n+1), Nat.mod_lt _ (by omega)⟩

theorem idx_val (r : ℕ) (hr : r ∈ Icc 1 (n+1)) : (idx n r).val = r-1 := by
  have := mem_Icc.mp hr
  exact Nat.mod_eq_of_lt (by omega)

noncomputable def rows (p : Word (n+2) → ℝ) (r : ℕ) (y : Word (n+2)) :=
  p (original (idx (n+1) r) y)

theorem row_law {p : Word (n+2) → ℝ} (hp : IsLaw p) (r : ℕ) : IsLaw (rows p r) :=
  ⟨fun _ => hp.1 _, ((original (idx (n+1) r)).sum_comp p).trans hp.2⟩

theorem row_entropy (p : Word (n+2) → ℝ) (r : ℕ) : entropy (rows p r) = entropy p :=
  (original (idx (n+1) r)).sum_comp (fun y => Real.negMulLog (p y))

theorem row_comparison (p : Word (n+2) → ℝ) (r : ℕ) (a b : Fin (n+2)) :
    prBefore (rows p r) a b = prBefore p (names (idx (n+1) r) a) (names (idx (n+1) r) b) := by
  classical
  simp only [prBefore, sum_filter]
  apply Fintype.sum_equiv (original (idx (n+1) r))
  intro y
  simp only [original_at, rows]

def bits (y : Word (n+2)) (j : ℕ) : Bool := decide (y (idx n j).succ < y 0)

theorem errors {e : ℝ} {p : Word (n+2) → ℝ} (hb : RefBiased e p)
    (r : ℕ) (hr : r ∈ Icc 1 (n+2)) (j : ℕ) (hj : j ∈ Icc 1 (n+2-1)) :
    ∑ y ∈ univ.filter (fun y : Word (n+2) => bits y j ≠ decide (j < r)), rows p r y ≤ e := by
  classical
  have hj' : j ∈ Icc 1 (n+1) := by simpa using hj
  let i := idx (n+1) r
  let t := idx n j
  have hi : i.val = r-1 := idx_val r hr
  have ht : t.val = j-1 := idx_val j hj'
  have h1 := (mem_Icc.mp hr).1
  have h2 := (mem_Icc.mp hj').1
  by_cases h : j < r
  · have hh : i.succAbove t < i := (Fin.succAbove_lt_iff_castSucc_lt ..).2 (by
        change t.val < i.val
        omega)
    have heq : univ.filter (fun y : Word (n+2) => bits y j ≠ decide (j < r)) =
        univ.filter (fun y : Word (n+2) => y 0 < y t.succ) := by
      ext y
      simp only [mem_filter, mem_univ, true_and]
      change (decide (y t.succ < y 0) ≠ decide (j < r)) ↔ y 0 < y t.succ
      have hne : y 0 ≠ y t.succ := y.injective.ne (Fin.succ_ne_zero _).symm
      rcases lt_or_gt_of_ne hne with hy | hy
      · simp [h, hy, not_lt_of_gt hy]
      · simp [h, hy, not_lt_of_gt hy]
    rw [heq]
    change prBefore (rows p r) 0 t.succ ≤ e
    rw [row_comparison]
    simpa [names, i] using hb _ _ hh
  · have hh : i < i.succAbove t := (Fin.lt_succAbove_iff_le_castSucc ..).2 (by
        change i.val ≤ t.val
        omega)
    have heq : univ.filter (fun y : Word (n+2) => bits y j ≠ decide (j < r)) =
        univ.filter (fun y : Word (n+2) => y t.succ < y 0) := by
      ext y
      simp [bits, h, t]
    rw [heq]
    change prBefore (rows p r) t.succ 0 ≤ e
    rw [row_comparison]
    simpa [names, i] using hb _ _ hh

/-- Split a relabelled word into physical rank of the new name and the shorter word. -/
theorem split_sum (f : Word (n+2) → ℝ) :
    ∑ b : Word (n+1), ∑ s : Fin (n+2), f (decomposeFin'Symm s b) = ∑ y, f y := by
  rw [sum_comm]
  have h := decomposeFin'.symm.sum_comp f
  rwa [Fintype.sum_prod_type] at h

noncomputable def shorter (w : Word (n+2) → ℝ) (b : Word (n+1)) :=
  ∑ s : Fin (n+2), w (decomposeFin'Symm s b)

theorem shorter_law {w : Word (n+2) → ℝ} (hw : IsLaw w) : IsLaw (shorter w) :=
  ⟨fun _ => sum_nonneg (fun _ _ => hw.1 _), (split_sum w).trans hw.2⟩

theorem shorter_comparison (w : Word (n+2) → ℝ) (a b : Fin (n+1)) :
    prBefore (shorter w) a b = prBefore w a.succ b.succ := by
  classical
  simp only [prBefore, sum_filter]
  rw [← split_sum (fun y : Word (n+2) => if y a.succ < y b.succ then w y else 0)]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y a < y b <;> simp [shorter, h]

theorem shorter_biased (p : Word (n+2) → ℝ) {e : ℝ} (hb : RefBiased e p) :
    RefBiased e (shorter (marg (n+2) (rows p))) := by
  classical
  intro a b hab
  rw [shorter_comparison]
  have havg : prBefore (marg (n+2) (rows p)) b.succ a.succ =
      (∑ r ∈ Icc 1 (n+2), prBefore (rows p r) b.succ a.succ) / (n+2 : ℕ) := by
    simp only [prBefore, marg, joint]
    rw [sum_comm]
    simp [sum_div]
  have hrow (r : ℕ) : prBefore (rows p r) b.succ a.succ ≤ e := by
    rw [row_comparison]
    apply hb
    simpa [names] using (Fin.strictMono_succAbove (idx (n+1) r) hab)
  rw [havg, div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ _r ∈ Icc 1 (n+2), e := sum_le_sum (fun r _ => hrow r)
       _ = _ := by simp [mul_comm]

end DeleteName
end EntropiePerm
