/-
Die drei Hauptaussagen des Manuskripts als Lean-Aussagen (`Prop`), dazu die Zwischenaussagen
(4), (5) und (9). Diese Datei **beweist die Sätze nicht**. Sie legt Wortlaut und Quantoren fest.
Bewiesen ist hier nur `ungleichung5_of_ungleichung4`: der analytische Schritt von (4) nach (5).

Kodierung. Eine Reihenfolge von `k` Namen ist eine Permutation `σ : Equiv.Perm (Fin k)`;
`σ i` ist die Position des Namens `i`. Die Referenzreihenfolge ist die natürliche Ordnung von
`Fin k`. Ein Gesetz ist eine Funktion `p` mit nichtnegativen Werten und Summe eins.
-/
import EntropiePerm.Finite

open Finset

namespace EntropiePerm

/-- `p` ist ein Wahrscheinlichkeitsgesetz auf einem endlichen Typ. -/
def IsLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Shannon-Entropie `H = -∑ p ln p` mit natürlichem Logarithmus und `0 ln 0 = 0`. -/
noncomputable def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (p x)

/-- Reihenfolgen von `k` Namen. -/
abbrev Word (k : ℕ) := Equiv.Perm (Fin k)

/-- `ℙ(i ≺_X j)`: der Name `i` steht vor dem Namen `j`. -/
noncomputable def prBefore {k : ℕ} (p : Word k → ℝ) (i j : Fin k) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : Word k => σ i < σ j), p σ

/-- Entropiedefizit `𝒟_k(X) = ln(k!) - H(X)`. -/
noncomputable def deficit {k : ℕ} (p : Word k → ℝ) : ℝ :=
  Real.log (k.factorial : ℝ) - entropy p

/-- Jedes Paar der Referenzreihenfolge wird mit Wahrscheinlichkeit höchstens `e` umgekehrt. -/
def RefBiased (e : ℝ) {k : ℕ} (p : Word k → ℝ) : Prop :=
  ∀ i j : Fin k, i < j → prBefore p j i ≤ e

/-- Jedes Paar hat Abstand mindestens `δ` von der fairen Wahrscheinlichkeit `1/2`.
Die Mehrheitsrichtungen dürfen gerichtete Kreise bilden. -/
def PairBiased (δ : ℝ) {k : ℕ} (p : Word k → ℝ) : Prop :=
  ∀ i j : Fin k, i ≠ j → δ ≤ |prBefore p i j - 1 / 2|

/-- `sup_X H(X)` über alle Gesetze, die jedes Referenzpaar höchstens mit Wahrscheinlichkeit `e`
umkehren. -/
noncomputable def supEntropy (e : ℝ) (k : ℕ) : ℝ :=
  sSup {h : ℝ | ∃ p : Word k → ℝ, IsLaw p ∧ RefBiased e p ∧ h = entropy p}

/-- **Satz 1.** Für festes `0 ≤ e < 1/2` gilt `lim_{k→∞} sup_X H(X) / ln(k!) = 2e`. -/
def Satz1 : Prop :=
  ∀ e : ℝ, 0 ≤ e → e < 1 / 2 →
    Filter.Tendsto (fun k : ℕ => supEntropy e k / Real.log (k.factorial : ℝ))
      Filter.atTop (nhds (2 * e))

/-- Ungleichung (4) mit festem `a`: `𝒟_k(X) ≥ ∑_{q=2}^{k} J_q(a, e)`. -/
def Ungleichung4 : Prop :=
  ∀ (k : ℕ) (p : Word k → ℝ) (a e : ℝ), 1 ≤ k → IsLaw p → 0 < a → a < 1 / 2 → 0 ≤ e →
    e < 1 / 2 → RefBiased e p → ∑ q ∈ Icc 2 k, J q a e ≤ deficit p

/-- Ungleichung (5): `𝒟_k(X) ≥ (1 - 2e)(1 - 2a) ln(k!) - 2(C - β)(k - 1)`. -/
def Ungleichung5 : Prop :=
  ∀ (k : ℕ) (p : Word k → ℝ) (a e : ℝ), 1 ≤ k → IsLaw p → 0 < a → a < 1 / 2 → 0 ≤ e →
    e < 1 / 2 → RefBiased e p →
      (1 - 2 * e) * (1 - 2 * a) * Real.log (k.factorial : ℝ) -
        2 * (cConst a e - betaConst a e) * ((k : ℝ) - 1) ≤ deficit p

/-- Der analytische Schritt von (4) nach (5) ist vollständig bewiesen. -/
theorem ungleichung5_of_ungleichung4 (h : Ungleichung4) : Ungleichung5 := by
  intro k p a e hk hp ha ha' he he' hb
  exact le_trans (sum_J_ge a e ha (by linarith) he (by linarith) k hk)
    (h k p a e hk hp ha ha' he he' hb)

/-- **Satz 2.** Für festes `0 < δ ≤ 1/2`: `limsup_k sup_X H(X)/ln(k!) ≤ 1 - 4δ²`, gleichmäßig
in allen Gesetzen, deren Paarwahrscheinlichkeiten sämtlich Abstand `≥ δ` von `1/2` haben. -/
def Satz2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ p : Word k → ℝ, IsLaw p → PairBiased δ p →
      entropy p ≤ (1 - 4 * δ ^ 2 + ε) * Real.log (k.factorial : ℝ)

/-- Ungleichung (9): `𝒟_k(X) ≥ 2δ² ln(k!) - 0,68 (k - 1)` für jedes `k ≥ 2`. -/
def Ungleichung9 : Prop :=
  ∀ (δ : ℝ) (k : ℕ) (p : Word k → ℝ), 0 < δ → δ ≤ 1 / 2 → 2 ≤ k → IsLaw p → PairBiased δ p →
    2 * δ ^ 2 * Real.log (k.factorial : ℝ) - 0.68 * ((k : ℝ) - 1) ≤ deficit p

section Poset

variable (α : Type) [Fintype α] [PartialOrder α]

/-- Lineare Erweiterungen von `α`: ordnungserhaltende Bijektionen auf die Positionen. -/
def LinExt : Type :=
  {f : α ≃ Fin (Fintype.card α) // ∀ a b : α, a < b → f a < f b}

noncomputable instance LinExt.instFintype : Fintype (LinExt α) := by
  classical
  unfold LinExt
  infer_instance

variable {α} {k : ℕ}

/-- Das Markenwort: das Vergleichsmuster der `k` markierten Elemente in einer linearen
Erweiterung. Es bestimmt ihre Reihenfolge und umgekehrt. -/
def markWord (m : Fin k → α) (f : LinExt α) : Fin k → Fin k → Bool :=
  fun i j => decide (f.1 (m i) < f.1 (m j))

/-- Gesetz des Markenworts unter der uniformen linearen Erweiterung der **ganzen** Ordnung. -/
noncomputable def markLaw (m : Fin k → α) : (Fin k → Fin k → Bool) → ℝ := by
  classical
  exact fun w =>
    ((univ.filter (fun f : LinExt α => markWord m f = w)).card : ℝ) / (Fintype.card (LinExt α) : ℝ)

/-- Wahrscheinlichkeit, dass die Marke `i` vor der Marke `j` steht. -/
noncomputable def prMark (m : Fin k → α) (i j : Fin k) : ℝ :=
  ((univ.filter (fun f : LinExt α => f.1 (m i) < f.1 (m j))).card : ℝ) /
    (Fintype.card (LinExt α) : ℝ)

end Poset

/-- **Satz 3.** Zu jedem festen `0 < q₀ < e⁻¹` gibt es eine Konstante `C`, die nur von `q₀`
abhängt: Für jede endliche partielle Ordnung, jede Zahl `k ≥ 2` und je `k` verschiedene markierte
Elemente, bei denen die seltenere Orientierung jedes markierten Paars Wahrscheinlichkeit
höchstens `q₀` hat, gilt `H(X_A) ≤ C k (1 + ln ln(k + 2))`. -/
def Satz3 : Prop :=
  ∀ q₀ : ℝ, 0 < q₀ → q₀ < Real.exp (-1) → ∃ C : ℝ,
    ∀ (α : Type) [Fintype α] [PartialOrder α] (k : ℕ) (m : Fin k → α), 2 ≤ k →
      Function.Injective m →
      (∀ i j : Fin k, i ≠ j → min (prMark m i j) (prMark m j i) ≤ q₀) →
        entropy (markLaw m) ≤ C * (k : ℝ) * (1 + Real.log (Real.log ((k : ℝ) + 2)))

end EntropiePerm
