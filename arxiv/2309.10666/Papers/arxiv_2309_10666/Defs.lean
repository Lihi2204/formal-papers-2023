module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotaro Takazawa, "Precomputable Trade-off
   Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions",
   arXiv:2309.10666, https://arxiv.org/abs/2309.10666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Increasing
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Core Definitions for Piecewise Linear Approximation of First-Order Loss Functions

Foundational definitions for the piecewise linear approximation framework of Takazawa (2023),
`arXiv:2309.10666`: partial expectations, the first-order min-loss function `expectedMin`,
general affine first-order loss functions, interval partitions of `(a, b]`, conditional
cell expectations, the induced discrete approximating law, cell/interval approximation errors,
and the three error-bound functionals `boundExact`, `boundQuarter`, and `boundEighth`.

## Main declarations

* `partExpectation`: partial expectation $\mathbb{E}_I[g(X)] = \int_I g(x)\,\mathrm{d}\mu(x)$.
* `expectedMin`: univariate min-loss function $f_X(s) = \mathbb{E}[\min(s, X)]$.
* `generalLoss`, `generalMaxLoss`: general two-piece affine first-order loss functions.
* `IntervalPartition`, `HasPosCellProb`: ordered partition $(I_0, I_1, \dots, I_n, I_{n+1})$ of
  $\mathbb{R}$ refining $(a, b]$ with positive probability on each cell.
* `cellMean`, `condIntervalMeasure`, `inducedMeasure`: conditional cell mean $\mu_j$,
  conditional cell law, and induced discrete law $\tilde{X}$.
* `partitionCellError`, `intervalError`, `approxError`, `oneBreakError`: interval and supremum
  approximation errors.
* `boundExact`, `boundQuarter`, `boundEighth`: error bound functions $B_{\mathrm{exact}}$,
  $B_{1/4}$, and $B_{1/8}$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2309.10666`):
* Section 1, Eq. `\label{expectation_function}` & Appendix A.1 `\label{sec_reduction}`:
  `generalLoss`, `generalMaxLoss`.
* Section 2.1 & Section 2.3: `partExpectation`, `expectedMin`.
* Section 3.1, `\label{def_generation}` & `\label{def_f_tilde}`: `IntervalPartition`,
  `HasPosCellProb`, `cellMean`, `condIntervalMeasure`, `inducedMeasure`.
* Section 3.2 & 3.3, `\label{def:approximation_error}` & `\label{def_delta}`:
  `partitionCellError`, `intervalError`, `approxError`, `oneBreakError`.
* Section 4, Eq. `\label{def_B}`: `boundExact`, `boundQuarter`, `boundEighth`.

## Formalization Notes

None in the definitions of this module; see `README.md#formalization-notes` for the sign
discrepancy in Section 5, Eq. `\label{def:N}`.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_10666

/-! ### Partial expectations and first-order loss functions -/

section Expectations

/-- Partial expectation $\mathbb{E}_I[g(X)] = \int_I g(x)\,\mathrm{d}\mu(x)$ of `g` under a
Borel measure `μ` restricted to `I : Set ℝ`. -/
noncomputable def partExpectation (μ : Measure ℝ) (I : Set ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in I, g x ∂μ

/-- Definitional expansion of `partExpectation`. -/
theorem partExpectation_def (μ : Measure ℝ) (I : Set ℝ) (g : ℝ → ℝ) :
    partExpectation μ I g = ∫ x in I, g x ∂μ := by
  unfold partExpectation; rfl

/-- Evaluation lemma for `partExpectation`. -/
@[simp, grind =]
theorem partExpectation_apply (μ : Measure ℝ) (I : Set ℝ) (g : ℝ → ℝ) :
    partExpectation μ I g = ∫ x in I, g x ∂μ := by
  unfold partExpectation; rfl

/-- Partial expectation over the empty set vanishes. -/
theorem partExpectation_empty (μ : Measure ℝ) (g : ℝ → ℝ) :
    partExpectation μ ∅ g = 0 := by
  simp

/-- Partial expectation over `Set.univ` equals the full expectation. -/
theorem partExpectation_univ (μ : Measure ℝ) (g : ℝ → ℝ) :
    partExpectation μ Set.univ g = ∫ x, g x ∂μ := by
  simp

/-- Univariate min-loss function $f_X(s) = \mathbb{E}[\min(s, X)]$ of a real law `μ`. -/
noncomputable def expectedMin (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x, min s x ∂μ

/-- Definitional expansion of `expectedMin`. -/
theorem expectedMin_def (μ : Measure ℝ) (s : ℝ) :
    expectedMin μ s = ∫ x, min s x ∂μ := by
  unfold expectedMin; rfl

/-- Evaluation lemma for `expectedMin`. -/
@[simp, grind =]
theorem expectedMin_apply (μ : Measure ℝ) (s : ℝ) :
    expectedMin μ s = ∫ x, min s x ∂μ := by
  unfold expectedMin; rfl

/-- Min-loss function of a Dirac mass at `c` equals `min s c`. -/
theorem expectedMin_dirac (c s : ℝ) :
    expectedMin (Measure.dirac c) s = min s c := by
  rw [expectedMin_def, integral_dirac]

/-- General two-piece affine min-loss function
$\ell_X(s) = \mathbb{E}[\min(a_1 s + b_1 X + c_1, a_2 s + b_2 X + c_2)]$. -/
noncomputable def generalLoss (μ : Measure ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ s : ℝ) : ℝ :=
  ∫ x, min (a₁ * s + b₁ * x + c₁) (a₂ * s + b₂ * x + c₂) ∂μ

/-- Definitional expansion of `generalLoss`. -/
theorem generalLoss_def (μ : Measure ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ s : ℝ) :
    generalLoss μ a₁ b₁ c₁ a₂ b₂ c₂ s =
      ∫ x, min (a₁ * s + b₁ * x + c₁) (a₂ * s + b₂ * x + c₂) ∂μ := by
  unfold generalLoss; rfl

/-- Evaluation lemma for `generalLoss`. -/
@[simp, grind =]
theorem generalLoss_apply (μ : Measure ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ s : ℝ) :
    generalLoss μ a₁ b₁ c₁ a₂ b₂ c₂ s =
      ∫ x, min (a₁ * s + b₁ * x + c₁) (a₂ * s + b₂ * x + c₂) ∂μ := by
  unfold generalLoss; rfl

/-- General two-piece affine max-loss function
$\mathbb{E}[\max(a_1 s + b_1 X + c_1, a_2 s + b_2 X + c_2)]$. -/
noncomputable def generalMaxLoss (μ : Measure ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ s : ℝ) : ℝ :=
  ∫ x, max (a₁ * s + b₁ * x + c₁) (a₂ * s + b₂ * x + c₂) ∂μ

/-- Definitional expansion of `generalMaxLoss`. -/
theorem generalMaxLoss_def (μ : Measure ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ s : ℝ) :
    generalMaxLoss μ a₁ b₁ c₁ a₂ b₂ c₂ s =
      ∫ x, max (a₁ * s + b₁ * x + c₁) (a₂ * s + b₂ * x + c₂) ∂μ := by
  unfold generalMaxLoss; rfl

/-- Evaluation lemma for `generalMaxLoss`. -/
@[simp, grind =]
theorem generalMaxLoss_apply (μ : Measure ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ s : ℝ) :
    generalMaxLoss μ a₁ b₁ c₁ a₂ b₂ c₂ s =
      ∫ x, max (a₁ * s + b₁ * x + c₁) (a₂ * s + b₂ * x + c₂) ∂μ := by
  unfold generalMaxLoss; rfl

end Expectations

/-! ### Interval partitions and induced discrete distributions -/

section Partitions

/-- Ordered partition $\mathcal{I} = (I_0, I_1, \dots, I_n, I_{n+1})$ of $\mathbb{R}$ induced
by $n + 1$ strictly increasing breakpoints $a = t_0 < t_1 < \dots < t_n = b$ ($n \ge 1$). -/
@[ext]
structure IntervalPartition (a b : ℝ) (n : ℕ) where
  /-- Number of inner intervals on `(a, b]` is positive (`1 ≤ n`). -/
  one_le : 1 ≤ n
  /-- Strictly increasing sequence of $n + 1$ endpoints $a = t_0 < t_1 < \dots < t_n = b$. -/
  breakpoints : Fin (n + 1) → ℝ
  /-- Breakpoints are strictly increasing. -/
  strictMono : StrictMono breakpoints
  /-- Left endpoint equals `a`. -/
  left_eq : breakpoints 0 = a
  /-- Right endpoint equals `b`. -/
  right_eq : breakpoints (Fin.last n) = b

namespace IntervalPartition

variable {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)

/-- Left endpoint $a_{j+1} = t_j$ of the `j`-th inner interval ($j \in \{0, \dots, n - 1\}$). -/
def leftEnd (j : Fin n) : ℝ :=
  P.breakpoints j.castSucc

/-- Right endpoint $b_{j+1} = t_{j+1}$ of the `j`-th inner interval
($j \in \{0, \dots, n - 1\}$). -/
def rightEnd (j : Fin n) : ℝ :=
  P.breakpoints j.succ

/-- Inner half-open interval $I_{j+1} = (a_{j+1}, b_{j+1}]$ for `j : Fin n`. -/
def innerInterval (j : Fin n) : Set ℝ :=
  Set.Ioc (P.leftEnd j) (P.rightEnd j)

/-- Full family of $n + 2$ partition cells $I_0 = (-\infty, a]$, $I_1, \dots, I_n$, and
$I_{n+1} = (b, \infty)$. -/
def fullInterval : Fin (n + 2) → Set ℝ := fun j ↦
  if h0 : j.1 = 0 then Set.Iic a
  else if h : j.1 ≤ n then P.innerInterval ⟨j.1 - 1, by omega⟩
  else Set.Ioi b

/-- Definitional equation for `leftEnd`. -/
theorem leftEnd_def (j : Fin n) : P.leftEnd j = P.breakpoints j.castSucc := by
  unfold leftEnd; rfl

/-- Definitional equation for `rightEnd`. -/
theorem rightEnd_def (j : Fin n) : P.rightEnd j = P.breakpoints j.succ := by
  unfold rightEnd; rfl

/-- Definitional equation for `innerInterval`. -/
theorem innerInterval_def (j : Fin n) :
    P.innerInterval j = Set.Ioc (P.leftEnd j) (P.rightEnd j) := by
  unfold innerInterval; rfl

/-- Definitional equation for `fullInterval`. -/
theorem fullInterval_def (j : Fin (n + 2)) :
    P.fullInterval j =
      if h0 : j.1 = 0 then Set.Iic a
      else if h : j.1 ≤ n then P.innerInterval ⟨j.1 - 1, by omega⟩
      else Set.Ioi b := by
  unfold fullInterval; rfl

/-- The `0`-th full interval is `(-∞, a]`. -/
@[simp]
theorem fullInterval_zero : P.fullInterval 0 = Set.Iic a := by
  unfold fullInterval; simp

/-- The `(n + 1)`-st full interval is `(b, ∞)`. -/
@[simp]
theorem fullInterval_last : P.fullInterval (Fin.last (n + 1)) = Set.Ioi b := by
  unfold fullInterval; simp

/-- Inner full intervals coincide with `P.innerInterval j`. -/
theorem fullInterval_succ_castSucc (j : Fin n) :
    P.fullInterval j.succ.castSucc = P.innerInterval j := by
  unfold fullInterval
  simp

/-- Inner full intervals in `simp` normal form `j.castSucc.succ` coincide with
`P.innerInterval j`. -/
@[simp]
theorem fullInterval_castSucc_succ (j : Fin n) :
    P.fullInterval j.castSucc.succ = P.innerInterval j := by
  rw [← Fin.castSucc_succ]
  exact P.fullInterval_succ_castSucc j

/-- Each inner interval has `leftEnd j < rightEnd j`. -/
theorem leftEnd_lt_rightEnd (j : Fin n) : P.leftEnd j < P.rightEnd j := by
  rw [leftEnd_def, rightEnd_def]
  exact P.strictMono Fin.castSucc_lt_succ

/-- Each inner interval is nonempty. -/
theorem nonempty_innerInterval (j : Fin n) : (P.innerInterval j).Nonempty :=
  ⟨P.rightEnd j, right_mem_Ioc.mpr (P.leftEnd_lt_rightEnd j)⟩

/-- Left endpoint of any inner interval is at least `a`. -/
theorem left_le_leftEnd (j : Fin n) : a ≤ P.leftEnd j := by
  rw [leftEnd_def]
  exact P.left_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le _))

/-- Right endpoint of any inner interval is at most `b`. -/
theorem rightEnd_le_right (j : Fin n) : P.rightEnd j ≤ b := by
  rw [rightEnd_def]
  exact (P.strictMono.monotone (Fin.le_last _)).trans_eq P.right_eq

/-- Every inner interval is contained in `(a, b]`. -/
theorem innerInterval_subset_Ioc (j : Fin n) : P.innerInterval j ⊆ Set.Ioc a b := by
  rw [innerInterval_def]
  exact Set.Ioc_subset_Ioc (P.left_le_leftEnd j) (P.rightEnd_le_right j)

/-- Left endpoint of the `0`-th inner interval equals `a`. -/
@[simp]
theorem leftEnd_zero : P.leftEnd ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le⟩ = a := by
  rw [leftEnd_def]
  exact P.left_eq

/-- Right endpoint of the `(n - 1)`-st inner interval equals `b`. -/
theorem rightEnd_last : P.rightEnd ⟨n - 1, Nat.sub_lt P.one_le Nat.zero_lt_one⟩ = b := by
  have hidx : (⟨n - 1, Nat.sub_lt P.one_le Nat.zero_lt_one⟩ : Fin n).succ = Fin.last n := by
    ext
    simp [Nat.sub_add_cancel P.one_le]
  rw [rightEnd_def, hidx, P.right_eq]

/-- Interval endpoints satisfy `a < b`. -/
theorem left_lt_right {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) : a < b := by
  have h0 : (0 : Fin (n + 1)) < Fin.last n := by
    rw [Fin.lt_def]
    have hpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le
    simpa using hpos
  exact P.left_eq.symm.trans_lt ((P.strictMono h0).trans_eq P.right_eq)

end IntervalPartition

/-- Standing positivity condition of Section 3.1: every cell $I_j$ ($j \in \{0, \dots, n+1\}$)
has strictly positive probability $P(X \in I_j) > 0$. -/
def HasPosCellProb (μ : Measure ℝ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) : Prop :=
  ∀ j : Fin (n + 2), 0 < μ.real (P.fullInterval j)

/-- Unfolding equivalence for `HasPosCellProb`. -/
theorem hasPosCellProb_iff (μ : Measure ℝ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) :
    HasPosCellProb μ P ↔ ∀ j : Fin (n + 2), 0 < μ.real (P.fullInterval j) := by
  unfold HasPosCellProb; rfl

/-- Conditional expectation $\mu_I = \mathbb{E}[X \mid X \in I] =
\mu(I)^{-1} \int_I x\,\mathrm{d}\mu$ (totalized to `0` when $\mu(I) = 0$). -/
noncomputable def cellMean (μ : Measure ℝ) (I : Set ℝ) : ℝ :=
  (μ.real I)⁻¹ * ∫ x in I, x ∂μ

/-- Definitional expansion of `cellMean`. -/
theorem cellMean_def (μ : Measure ℝ) (I : Set ℝ) :
    cellMean μ I = (μ.real I)⁻¹ * ∫ x in I, x ∂μ := by
  unfold cellMean; rfl

/-- Evaluation lemma for `cellMean`. -/
@[simp, grind =]
theorem cellMean_apply (μ : Measure ℝ) (I : Set ℝ) :
    cellMean μ I = (μ.real I)⁻¹ * ∫ x in I, x ∂μ := by
  unfold cellMean; rfl

/-- Conditional probability measure $X_I = (X \mid X \in I) = \mu(I)^{-1} \mu|_I$. -/
noncomputable def condIntervalMeasure (μ : Measure ℝ) (I : Set ℝ) : Measure ℝ :=
  (μ I)⁻¹ • μ.restrict I

/-- Definitional expansion of `condIntervalMeasure`. -/
theorem condIntervalMeasure_def (μ : Measure ℝ) (I : Set ℝ) :
    condIntervalMeasure μ I = (μ I)⁻¹ • μ.restrict I := by
  unfold condIntervalMeasure; rfl

/-- Discrete probability law $\tilde{X}$ induced by `μ` and partition `P`, placing mass
$P(X \in I_j)$ at $\mu_j = \mathbb{E}[X \mid X \in I_j]$ for each $j \in \{0, \dots, n+1\}$. -/
noncomputable def inducedMeasure (μ : Measure ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) : Measure ℝ :=
  ∑ j : Fin (n + 2),
    ENNReal.ofReal (μ.real (P.fullInterval j)) • Measure.dirac (cellMean μ (P.fullInterval j))

/-- Definitional expansion of `inducedMeasure`. -/
theorem inducedMeasure_def (μ : Measure ℝ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) :
    inducedMeasure μ P = ∑ j : Fin (n + 2),
      ENNReal.ofReal (μ.real (P.fullInterval j)) •
        Measure.dirac (cellMean μ (P.fullInterval j)) := by
  unfold inducedMeasure; rfl

end Partitions

/-! ### Approximation errors and bound functions -/

section ErrorsAndBounds

/-- Cell approximation error $\Delta_X(I_j) = \sup_{s \in I_j} |f_{\tilde{X}}(s) - f_X(s)|$
of Eq. `\label{def_delta}`. -/
noncomputable def partitionCellError (μ : Measure ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) (j : Fin n) : ℝ :=
  sSup ((fun s ↦ |expectedMin (inducedMeasure μ P) s - expectedMin μ s|) '' P.innerInterval j)

/-- Definitional expansion of `partitionCellError`. -/
theorem partitionCellError_def (μ : Measure ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) (j : Fin n) :
    partitionCellError μ P j =
      sSup ((fun s ↦ |expectedMin (inducedMeasure μ P) s - expectedMin μ s|) ''
        P.innerInterval j) := by
  unfold partitionCellError; rfl

/-- Intrinsic interval approximation error $\Delta_X((u, v])$ on `(u, v]`, defined as
$\sup_{s \in (u, v]} (\mu((u, v]) \min(s, \mu_{(u, v]}) -
\int_{(u, v]} \min(s, x)\,\mathrm{d}\mu)$. -/
noncomputable def intervalError (μ : Measure ℝ) (u v : ℝ) : ℝ :=
  sSup ((fun s ↦ μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
    ∫ x in Set.Ioc u v, min s x ∂μ) '' Set.Ioc u v)

/-- Definitional expansion of `intervalError`. -/
theorem intervalError_def (μ : Measure ℝ) (u v : ℝ) :
    intervalError μ u v =
      sSup ((fun s ↦ μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
        ∫ x in Set.Ioc u v, min s x ∂μ) '' Set.Ioc u v) := by
  unfold intervalError; rfl

/-- Uniform approximation error $e_{X, \tilde{X}} = \sup_{s \in (a, b]} |f_{\tilde{X}}(s) - f_X(s)|$
of Eq. `\label{def:approximation_error}`. -/
noncomputable def approxError (μ : Measure ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) : ℝ :=
  sSup ((fun s ↦ |expectedMin (inducedMeasure μ P) s - expectedMin μ s|) '' Set.Ioc a b)

/-- Definitional expansion of `approxError`. -/
theorem approxError_def (μ : Measure ℝ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) :
    approxError μ P =
      sSup ((fun s ↦ |expectedMin (inducedMeasure μ P) s - expectedMin μ s|) '' Set.Ioc a b) := by
  unfold approxError; rfl

/-- Single-breakpoint approximation error $\delta_Y(s) = |\min(s, \mathbb{E}[Y]) - f_Y(s)|$
for a random variable $Y$ with law `ν` supported on `(a, b]`. -/
noncomputable def oneBreakError (ν : Measure ℝ) (s : ℝ) : ℝ :=
  |min s (∫ x, x ∂ν) - expectedMin ν s|

/-- Definitional expansion of `oneBreakError`. -/
theorem oneBreakError_def (ν : Measure ℝ) (s : ℝ) :
    oneBreakError ν s = |min s (∫ x, x ∂ν) - expectedMin ν s| := by
  unfold oneBreakError; rfl

/-- Exact interval error bound $B_{\mathrm{exact}}(x, y) = \Delta_X((x, y])$
of Eq. `\label{def_B}`. -/
noncomputable def boundExact (μ : Measure ℝ) (x y : ℝ) : ℝ :=
  intervalError μ x y

/-- Definitional expansion of `boundExact`. -/
theorem boundExact_def (μ : Measure ℝ) (x y : ℝ) :
    boundExact μ x y = intervalError μ x y := by
  unfold boundExact; rfl

/-- Quarter-width upper-bound function $B_{1/4}(x, y) = P(X \in (x, y]) \cdot \frac{y - x}{4}$
of Eq. `\label{def_B}`. -/
noncomputable def boundQuarter (μ : Measure ℝ) (x y : ℝ) : ℝ :=
  μ.real (Set.Ioc x y) * ((y - x) / 4)

/-- Definitional expansion of `boundQuarter`. -/
theorem boundQuarter_def (μ : Measure ℝ) (x y : ℝ) :
    boundQuarter μ x y = μ.real (Set.Ioc x y) * ((y - x) / 4) := by
  unfold boundQuarter; rfl

/-- Eighth-width heuristic bound function $B_{1/8}(x, y) = P(X \in (x, y]) \cdot \frac{y - x}{8}$
of Eq. `\label{def_B}`. -/
noncomputable def boundEighth (μ : Measure ℝ) (x y : ℝ) : ℝ :=
  μ.real (Set.Ioc x y) * ((y - x) / 8)

/-- Definitional expansion of `boundEighth`. -/
theorem boundEighth_def (μ : Measure ℝ) (x y : ℝ) :
    boundEighth μ x y = μ.real (Set.Ioc x y) * ((y - x) / 8) := by
  unfold boundEighth; rfl

/-- Pointwise relation $B_{1/4}(x, y) = 2 B_{1/8}(x, y)$. -/
theorem boundQuarter_eq_two_mul_boundEighth (μ : Measure ℝ) (x y : ℝ) :
    boundQuarter μ x y = 2 * boundEighth μ x y := by
  rw [boundQuarter_def, boundEighth_def]
  ring

end ErrorsAndBounds

end Papers.arxiv_2309_10666
