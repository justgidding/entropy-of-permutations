/-
Statements and quantifiers of the three main theorems and inequalities (4), (5) and (9). This
module proves the analytic implication `inequality5_of_inequality4`. The proof terms for the
three main statements are in `EntropyPerm.Theorem1`, `EntropyPerm.Theorem2` and
`EntropyPerm.Theorem3`.

An order on `k` labels is a permutation `σ : Equiv.Perm (Fin k)`. Its value `σ i` is the
position of label `i`. The reference order is the natural order on `Fin k`. A probability law is
a nonnegative function `p` whose values sum to one.
-/
import EntropyPerm.Finite

open Finset

namespace EntropyPerm

/-- A probability mass function on a finite type. -/
def IsLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Shannon entropy `H = -∑ p ln p`, with natural logarithms and `0 ln 0 = 0`. -/
noncomputable def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (p x)

/-- Orders on `k` labels. -/
abbrev Word (k : ℕ) := Equiv.Perm (Fin k)

/-- The probability `ℙ(i ≺_X j)` that label `i` precedes label `j`. -/
noncomputable def prBefore {k : ℕ} (p : Word k → ℝ) (i j : Fin k) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : Word k => σ i < σ j), p σ

/-- Entropy deficit `𝒟_k(X) = ln(k!) - H(X)`. -/
noncomputable def deficit {k : ℕ} (p : Word k → ℝ) : ℝ :=
  Real.log (k.factorial : ℝ) - entropy p

/-- Each pair in the reference order is reversed with probability at most `e`. -/
def RefBiased (e : ℝ) {k : ℕ} (p : Word k → ℝ) : Prop :=
  ∀ i j : Fin k, i < j → prBefore p j i ≤ e

/-- Each pair probability differs from `1/2` by at least `δ`. The majority directions may form
directed cycles. -/
def PairBiased (δ : ℝ) {k : ℕ} (p : Word k → ℝ) : Prop :=
  ∀ i j : Fin k, i ≠ j → δ ≤ |prBefore p i j - 1 / 2|

/-- Supremum of the entropy over all laws that reverse each reference pair with probability at most
`e`. -/
noncomputable def supEntropy (e : ℝ) (k : ℕ) : ℝ :=
  sSup {h : ℝ | ∃ p : Word k → ℝ, IsLaw p ∧ RefBiased e p ∧ h = entropy p}

/-- **Theorem 1.** For fixed `0 ≤ e < 1/2`, `lim_{k→∞} sup_X H(X) / ln(k!) = 2e`. -/
def Theorem1 : Prop :=
  ∀ e : ℝ, 0 ≤ e → e < 1 / 2 →
    Filter.Tendsto (fun k : ℕ => supEntropy e k / Real.log (k.factorial : ℝ))
      Filter.atTop (nhds (2 * e))

/-- Inequality (4) for fixed `a`: `𝒟_k(X) ≥ ∑_{q=2}^{k} J_q(a, e)`. -/
def Inequality4 : Prop :=
  ∀ (k : ℕ) (p : Word k → ℝ) (a e : ℝ), 1 ≤ k → IsLaw p → 0 < a → a < 1 / 2 → 0 ≤ e →
    e < 1 / 2 → RefBiased e p → ∑ q ∈ Icc 2 k, J q a e ≤ deficit p

/-- Inequality (5): `𝒟_k(X) ≥ (1 - 2e)(1 - 2a) ln(k!) - 2(C - β)(k - 1)`. -/
def Inequality5 : Prop :=
  ∀ (k : ℕ) (p : Word k → ℝ) (a e : ℝ), 1 ≤ k → IsLaw p → 0 < a → a < 1 / 2 → 0 ≤ e →
    e < 1 / 2 → RefBiased e p →
      (1 - 2 * e) * (1 - 2 * a) * Real.log (k.factorial : ℝ) -
        2 * (cConst a e - betaConst a e) * ((k : ℝ) - 1) ≤ deficit p

/-- Deduce (5) from (4) using the finite bound on the sum of the `J_q`. -/
theorem inequality5_of_inequality4 (h : Inequality4) : Inequality5 := by
  intro k p a e hk hp ha ha' he he' hb
  exact le_trans (sum_J_ge a e ha (by linarith) he (by linarith) k hk)
    (h k p a e hk hp ha ha' he he' hb)

/-- **Theorem 2.** For fixed `0 < δ ≤ 1/2`, `limsup_k sup_X H(X)/ln(k!) ≤ 1 - 4δ²`, uniformly over
laws whose pair probabilities all differ from `1/2` by at least `δ`. -/
def Theorem2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ p : Word k → ℝ, IsLaw p → PairBiased δ p →
      entropy p ≤ (1 - 4 * δ ^ 2 + ε) * Real.log (k.factorial : ℝ)

/-- Inequality (9): `𝒟_k(X) ≥ 2δ² ln(k!) - 0.68 (k - 1)` for every `k ≥ 2`. -/
def Inequality9 : Prop :=
  ∀ (δ : ℝ) (k : ℕ) (p : Word k → ℝ), 0 < δ → δ ≤ 1 / 2 → 2 ≤ k → IsLaw p → PairBiased δ p →
    2 * δ ^ 2 * Real.log (k.factorial : ℝ) - 0.68 * ((k : ℝ) - 1) ≤ deficit p

section Poset

variable (α : Type) [Fintype α] [PartialOrder α]

/-- Linear extensions of `α`, represented by order-preserving bijections from elements to positions. -/
def LinExt : Type :=
  {f : α ≃ Fin (Fintype.card α) // ∀ a b : α, a < b → f a < f b}

noncomputable instance LinExt.instFintype : Fintype (LinExt α) := by
  classical
  unfold LinExt
  infer_instance

variable {α} {k : ℕ}

/-- Comparison pattern of the `k` marked elements in a linear extension. For distinct marks the
pattern and their relative order determine each other. -/
def markWord (m : Fin k → α) (f : LinExt α) : Fin k → Fin k → Bool :=
  fun i j => decide (f.1 (m i) < f.1 (m j))

/-- Law of the marked comparison pattern under a uniformly sampled linear extension of the **full**
poset. -/
noncomputable def markLaw (m : Fin k → α) : (Fin k → Fin k → Bool) → ℝ := by
  classical
  exact fun w =>
    ((univ.filter (fun f : LinExt α => markWord m f = w)).card : ℝ) / (Fintype.card (LinExt α) : ℝ)

/-- Probability that mark `i` precedes mark `j`. -/
noncomputable def prMark (m : Fin k → α) (i j : Fin k) : ℝ :=
  ((univ.filter (fun f : LinExt α => f.1 (m i) < f.1 (m j))).card : ℝ) /
    (Fintype.card (LinExt α) : ℝ)

end Poset

/-- **Theorem 3.** For each fixed `0 < q₀ < exp(-1)` there is a constant `C` depending only on `q₀`.
In any finite poset, take `k ≥ 2` distinct marks and sample a linear extension uniformly. If the
less likely orientation of every marked pair has probability at most `q₀`, then
`H(X_A) ≤ C k (1 + ln ln(k + 2))`. -/
def Theorem3 : Prop :=
  ∀ q₀ : ℝ, 0 < q₀ → q₀ < Real.exp (-1) → ∃ C : ℝ,
    ∀ (α : Type) [Fintype α] [PartialOrder α] (k : ℕ) (m : Fin k → α), 2 ≤ k →
      Function.Injective m →
      (∀ i j : Fin k, i ≠ j → min (prMark m i j) (prMark m j i) ≤ q₀) →
        entropy (markLaw m) ≤ C * (k : ℝ) * (1 + Real.log (Real.log ((k : ℝ) + 2)))

end EntropyPerm
