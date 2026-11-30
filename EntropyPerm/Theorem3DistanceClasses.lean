import EntropyPerm.Theorem3MarkedElements

/-! # Distance classes of a sorted sequence of distinct real numbers -/

open Finset

namespace EntropyPerm.Theorem3Proof

/-- The distance between two sorted values is at least their index difference times the smallest
adjacent gap. For each index difference, a fixed index has at most one neighbor on either side. -/
theorem distance_classes (n : ℕ) (τ : Fin (n+2) → ℝ) (hτ : Function.Injective τ) :
    ∃ (x : Fin (n+2)) (y : Fin (n+1)) (j : Fin (n+1) → ℕ),
      (∀ z, 1 ≤ j z ∧ j z ≤ n+1 ∧
        (j z : ℝ) * |τ (x.succAbove y) - τ x| ≤ |τ (x.succAbove z) - τ x|) ∧
      (∀ i : ℕ, (Finset.univ.filter (fun z => j z = i)).card ≤ 2) := by
  classical
  let σ := Tuple.sort τ
  let s := τ ∘ σ
  have hs : StrictMono s := (Tuple.monotone_sort τ).strictMono_of_injective (hτ.comp σ.injective)
  let gap (r : Fin (n+1)) := s r.succ - s r.castSucc
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image univ gap univ_nonempty
  let p := r.castSucc
  let x := σ p
  obtain ⟨y,hy⟩ := Fin.exists_succAbove_eq (σ.injective.ne (show r.succ ≠ p by
    intro he; have := congrArg Fin.val he; simp [p] at this))
  let idx (z : Fin (n+1)) := σ.symm (x.succAbove z)
  have hi : Function.Injective idx := σ.symm.injective.comp x.succAbove_right_injective
  have hn (z) : (idx z).val ≠ p.val := by
    intro he
    have he' : idx z = p := Fin.ext he
    exact Fin.succAbove_ne x z (by simpa [idx, x] using congrArg σ he')
  let j (z : Fin (n+1)) := Nat.dist (idx z).val p.val
  have hres : Monotone (fun i : Fin (n+2) => s i - (i.val : ℝ) * gap r) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hh := hr i (mem_univ i)
    change gap r ≤ s i.succ - s i.castSucc at hh
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith
  have step (a b : Fin (n+2)) (hab : a ≤ b) :
      ((b.val-a.val : ℕ) : ℝ)*gap r ≤ |s b-s a| := by
    rw [Nat.cast_sub hab, abs_of_nonneg (sub_nonneg.mpr (hs.monotone hab))]
    linarith [hres hab]
  have anchor : |τ (x.succAbove y) - τ x| = gap r := by
    rw [hy]
    exact abs_of_nonneg (sub_nonneg.mpr (hs.monotone r.castSucc_le_succ))
  refine ⟨x, y, j, ?_, ?_⟩
  · intro z
    have hne := hn z
    have hz := (idx z).isLt
    have hp := p.isLt
    refine ⟨by dsimp [j, Nat.dist]; omega, by dsimp [j, Nat.dist]; omega, ?_⟩
    rw [anchor]
    have hid : s (idx z) = τ (x.succAbove z) := by simp [s, idx, Function.comp_def]
    rw [← hid]
    change (Nat.dist (idx z).val p.val : ℝ) * gap r ≤ |s (idx z) - s p|
    rcases le_total (idx z) p with hh | hh
    · rw [Nat.dist_eq_sub_of_le hh, abs_sub_comm]
      exact step _ _ hh
    · rw [Nat.dist_eq_sub_of_le_right hh]
      exact step _ _ hh
  · intro i
    let side (z : Fin (n+1)) := decide ((idx z).val < p.val)
    have hinj : Set.InjOn side (↑(univ.filter fun z => j z = i) : Set (Fin (n+1))) := by
      intro a ha b hb he
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      have same : (idx a).val < p.val ↔ (idx b).val < p.val := by simpa [side] using he
      apply hi
      apply Fin.ext
      dsimp [j, Nat.dist] at ha' hb'
      omega
    simpa using (card_le_card_of_injOn (t := (univ : Finset Bool)) side (fun z _ => mem_univ (side z)) hinj)

end EntropyPerm.Theorem3Proof
