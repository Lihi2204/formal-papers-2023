module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kronqvist, Boda Li, Jan Rolfes, "A
   mixed-integer approximation of robust optimization problems with mixed-integer adjustments",
   arXiv:2302.13962, https://arxiv.org/abs/2302.13962v1, DOI:
   https://doi.org/10.1007/s11081-023-09843-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import PaperLib.Optimization.Convex.McCormick.Envelope
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Adjustable Robust Optimization with Mixed-Integer Adjustments: Core Definitions

This module formalizes the mathematical problem formulations and core building blocks from Section 2
(`math_theory.tex`) of Jan Kronqvist, Boda Li, and Jan Rolfes, *"A mixed-integer approximation of
robust optimization problems with mixed-integer adjustments"* (`arXiv:2302.13962v1`).

## Main declarations

- `Papers.arxiv_2302_13962.IsAmbiguityWitness`, `Papers.arxiv_2302_13962.ambiguityPolytope`:
  polytope ambiguity set $\Omega = \{h \in \mathbb{R}^I : A_\Omega^\top h + B_\Omega^\top \eta =
  b_\Omega, \eta \geq 0\}$ (`math_theory.tex:50`, `math_theory.tex:105`).
- `Papers.arxiv_2302_13962.exists_box_bounds_of_isCompact`: compactness of $\Omega \subseteq
  \mathbb{R}^I$ implies coordinatewise box bounds $h^- \leq h \leq h^+$ (`math_theory.tex:47`).
- `Papers.arxiv_2302_13962.IsWeaklyConnectedThirdLevel`,
  `Papers.arxiv_2302_13962.weaklyConnectedSet`,
  `Papers.arxiv_2302_13962.weaklyConnectedFixedSlice`: weakly connected third-level mixed-integer
  feasible sets $\mathcal{Y}(x, h)$ and $\mathcal{Y}(x, h, y')$ (`math_theory.tex:14-16`,
  `math_theory.tex:133`).
- `Papers.arxiv_2302_13962.binaryFixingMatrix`, `Papers.arxiv_2302_13962.binaryFixingRhs`,
  `Papers.arxiv_2302_13962.isUnrestrictedIneqPrimalFeasible_binaryFixing_iff`: linear inequality
  representation $A_f y \geq b_f$ fixing the binary components $(y_{n+1}, \dots, y_{n+l})^\top = y'$
  (`math_theory.tex:21`, `math_theory.tex:126`).
- `Papers.arxiv_2302_13962.affineDecisionRuleMatrixB`,
  `Papers.arxiv_2302_13962.affineDecisionRuleMatrixBh`,
  `Papers.arxiv_2302_13962.affineDecisionRuleRhs`,
  `Papers.arxiv_2302_13962.isUnrestrictedIneqPrimalFeasible_affineDecisionRule_iff`: encoding of
  affine decision rules $y = Q h + q$ as a weakly connected problem (`math_theory.tex:16`).
- `Papers.arxiv_2302_13962.IsThirdLevelPrimalFeasible`,
  `Papers.arxiv_2302_13962.IsThirdLevelPrimalOptimal`,
  `Papers.arxiv_2302_13962.IsThirdLevelDualFeasible`,
  `Papers.arxiv_2302_13962.IsThirdLevelDualOptimal`,
  `Papers.arxiv_2302_13962.thirdLevelDualObj`,
  `Papers.arxiv_2302_13962.thirdLevelDualObj_eq_linear_add_bilinear`: third-level primal LP
  (`Prob: third_level_primal_general`, Eq. (3)) and dual LP (`Prob: third_level_dual_general`,
  Eq. (4)) with bilinear objective decomposition (`math_theory.tex:22-39`).
- `Papers.arxiv_2302_13962.IsBoxBounded`,
  `Papers.arxiv_2302_13962.IsBoundedSecondLevelFeasible`,
  `Papers.arxiv_2302_13962.SatisfiesHAndBetaBounds`: Assumption 1 (`Ass: bounds_on_h_and_beta`)
  and bounded second-level dual formulation (`Obj: second-level_with_beta_bounds`, Eq. (6)).
- `Papers.arxiv_2302_13962.IsMcCormickSlackWitness`,
  `Papers.arxiv_2302_13962.exists_isMcCormickSlackWitness_iff_inBilinearMcCormick`,
  `Papers.arxiv_2302_13962.IsSecondLevelMcCormickPrimalFeasible`,
  `Papers.arxiv_2302_13962.secondLevelMcCormickPrimalObj`: McCormick envelope relaxation of the
  bilinear terms $\kappa_{ij} = h_i \beta_j$ (`Prob: second_level_primal_relaxed_general`, Eq. (7)).

## Source correspondence

- `math_theory.tex:3-9` (`Prob: entire_adjustable_DRO`, `Prob: entire_adjustable_RO`)
- `math_theory.tex:14-39` (`Prob: third_level_primal_general`, `Prob: third_level_dual_general`)
- `math_theory.tex:42-47` (`Ass: bounds_on_h_and_beta`)
- `math_theory.tex:70-95` (`Obj: second-level_with_beta_bounds`,
  `Prob: second_level_primal_relaxed_general`)
-/

public section

namespace Papers.arxiv_2302_13962

open Matrix LinearProgramming Optimization PaperLib.Optimization

/-! ### 1. Polytope Ambiguity Set and Box Bounds -/

section AmbiguitySet

variable {I k ιEta : Type*}

/-- Witness predicate for the polytope ambiguity set
$\Omega = \{h \in \mathbb{R}^I : A_\Omega^\top h + B_\Omega^\top \eta = b_\Omega, \eta \geq 0\}$
with nonnegative slack vector $\eta \in \mathbb{R}^{\iota_\eta}_{\geq 0}$. -/
def IsAmbiguityWitness [Fintype I] [Fintype ιEta]
    (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ) (bΩ : k → ℝ)
    (h : I → ℝ) (η : ιEta → ℝ) : Prop :=
  AΩᵀ *ᵥ h + BΩᵀ *ᵥ η = bΩ ∧ ∀ r : ιEta, 0 ≤ η r

lemma isAmbiguityWitness_iff [Fintype I] [Fintype ιEta]
    {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {h : I → ℝ} {η : ιEta → ℝ} :
    IsAmbiguityWitness AΩ BΩ bΩ h η ↔ AΩᵀ *ᵥ h + BΩᵀ *ᵥ η = bΩ ∧ ∀ r : ιEta, 0 ≤ η r := by
  rfl

/-- The polytope ambiguity set
$\Omega = \{h \in \mathbb{R}^I : \exists \eta \geq 0, A_\Omega^\top h + B_\Omega^\top \eta =
b_\Omega\}$. -/
def ambiguityPolytope [Fintype I] [Fintype ιEta]
    (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ) (bΩ : k → ℝ) : Set (I → ℝ) :=
  {h | ∃ η : ιEta → ℝ, IsAmbiguityWitness AΩ BΩ bΩ h η}

lemma mem_ambiguityPolytope_iff [Fintype I] [Fintype ιEta]
    {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ} {h : I → ℝ} :
    h ∈ ambiguityPolytope AΩ BΩ bΩ ↔ ∃ η : ιEta → ℝ, IsAmbiguityWitness AΩ BΩ bΩ h η := by
  rfl

/-- The ambiguity set $\Omega$ defined by linear equations with nonnegative slacks is convex. -/
theorem convex_ambiguityPolytope [Fintype I] [Fintype ιEta]
    (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ) (bΩ : k → ℝ) :
    Convex ℝ (ambiguityPolytope AΩ BΩ bΩ) := by
  rintro h₁ ⟨η₁, heq₁, hη₁⟩ h₂ ⟨η₂, heq₂, hη₂⟩ a b ha hb hab
  refine ⟨a • η₁ + b • η₂,
    ⟨?_, fun r ↦ add_nonneg (mul_nonneg ha (hη₁ r)) (mul_nonneg hb (hη₂ r))⟩⟩
  calc
    AΩᵀ *ᵥ (a • h₁ + b • h₂) + BΩᵀ *ᵥ (a • η₁ + b • η₂)
      = a • (AΩᵀ *ᵥ h₁ + BΩᵀ *ᵥ η₁) + b • (AΩᵀ *ᵥ h₂ + BΩᵀ *ᵥ η₂) := by
        simp only [mulVec_add, mulVec_smul, smul_add]
        abel
    _ = a • bΩ + b • bΩ := by rw [heq₁, heq₂]
    _ = bΩ := by rw [← add_smul, hab, one_smul]

/-- Coordinatewise box-boundedness predicate $v^- \leq v \leq v^+$ on $\mathbb{R}^\iota$. -/
def IsBoxBounded {ι : Type*} (lo hi v : ι → ℝ) : Prop :=
  ∀ i : ι, lo i ≤ v i ∧ v i ≤ hi i

lemma isBoxBounded_iff {ι : Type*} {lo hi v : ι → ℝ} :
    IsBoxBounded lo hi v ↔ ∀ i : ι, lo i ≤ v i ∧ v i ≤ hi i := by
  rfl

/-- A compact uncertainty set $\Omega \subseteq \mathbb{R}^I$ is contained in a finite coordinate
box $[h^-, h^+]$ (`math_theory.tex:47`). -/
theorem exists_box_bounds_of_isCompact {ι : Type*} {Ω : Set (ι → ℝ)} (hΩ : IsCompact Ω) :
    ∃ hMinus hPlus : ι → ℝ, ∀ h ∈ Ω, IsBoxBounded hMinus hPlus h := by
  have hBdd : ∀ i : ι, ∃ lo hi : ℝ, ∀ h ∈ Ω, lo ≤ h i ∧ h i ≤ hi := by
    intro i
    have hComp_i : IsCompact ((fun h : ι → ℝ ↦ h i) '' Ω) :=
      hΩ.image (continuous_apply i)
    obtain ⟨R, hR⟩ := hComp_i.isBounded.subset_ball (0 : ℝ)
    refine ⟨-max R 0, max R 0, fun h hh ↦ ?_⟩
    have hmem : h i ∈ Metric.ball (0 : ℝ) R := hR ⟨h, hh, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hmem
    exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
  choose hMinus hPlus hBounds using hBdd
  exact ⟨hMinus, hPlus, fun h hh i ↦ hBounds i h hh⟩

end AmbiguitySet

/-! ### 2. Weakly Connected Third-Level Programs and Affine Decision Rules -/

section WeaklyConnected

variable {ιX I J m m' n l Y : Type*}

/-- The coupled right-hand side vector $B_x x + B_h^\top h + b_0 \in \mathbb{R}^J$ of the entangled
third-level constraints (`Constr: third_level_entangled`, `math_theory.tex:27`). Here $B_h$ is
indexed by $(i, j) \in I \times J$ matching $(B_h)_{ij}$ in `math_theory.tex:60,72,84`. -/
def thirdLevelRhs [Fintype ιX] [Fintype I] (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) : J → ℝ :=
  Bx *ᵥ x + Bhᵀ *ᵥ h + b0

lemma thirdLevelRhs_def [Fintype ιX] [Fintype I] (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ)
    (b0 : J → ℝ) (x : ιX → ℝ) (h : I → ℝ) :
    thirdLevelRhs Bx Bh b0 x h = Bx *ᵥ x + Bhᵀ *ᵥ h + b0 := by
  rfl

lemma thirdLevelRhs_apply [Fintype ιX] [Fintype I] (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ)
    (b0 : J → ℝ) (x : ιX → ℝ) (h : I → ℝ) (j : J) :
    thirdLevelRhs Bx Bh b0 x h j = (Bx *ᵥ x) j + (Bhᵀ *ᵥ h) j + b0 j := by
  rfl

/-- Feasibility predicate for the weakly connected mixed-integer third-level set
$\mathcal{Y}(x, h) = \{y \in \mathbb{R}^n \times \{0, 1\}^l : A' y \geq b', B y \geq B_x x +
B_h^\top h + b_0\}$ (`math_theory.tex:15`). -/
def IsWeaklyConnectedThirdLevel [Fintype ιX] [Fintype I] [Fintype n] [Fintype l]
    (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) (y : (n ⊕ l) → ℝ) : Prop :=
  IsBinaryVec (y ∘ Sum.inr) ∧
    (∀ i : m', b' i ≤ (A' *ᵥ y) i) ∧
    ∀ j : J, thirdLevelRhs Bx Bh b0 x h j ≤ (B *ᵥ y) j

lemma isWeaklyConnectedThirdLevel_iff [Fintype ιX] [Fintype I] [Fintype n] [Fintype l]
    {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ} {B : Matrix J (n ⊕ l) ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ}
    {x : ιX → ℝ} {h : I → ℝ} {y : (n ⊕ l) → ℝ} :
    IsWeaklyConnectedThirdLevel A' b' B Bx Bh b0 x h y ↔
      IsBinaryVec (y ∘ Sum.inr) ∧
        (∀ i : m', b' i ≤ (A' *ᵥ y) i) ∧
        ∀ j : J, thirdLevelRhs Bx Bh b0 x h j ≤ (B *ᵥ y) j := by
  rfl

/-- The weakly connected mixed-integer third-level feasible set $\mathcal{Y}(x, h)$
(`math_theory.tex:15`). -/
def weaklyConnectedSet [Fintype ιX] [Fintype I] [Fintype n] [Fintype l]
    (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) : Set ((n ⊕ l) → ℝ) :=
  {y | IsWeaklyConnectedThirdLevel A' b' B Bx Bh b0 x h y}

@[simp]
lemma mem_weaklyConnectedSet_iff [Fintype ιX] [Fintype I] [Fintype n] [Fintype l]
    {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ} {B : Matrix J (n ⊕ l) ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ}
    {x : ιX → ℝ} {h : I → ℝ} {y : (n ⊕ l) → ℝ} :
    y ∈ weaklyConnectedSet A' b' B Bx Bh b0 x h ↔
      IsWeaklyConnectedThirdLevel A' b' B Bx Bh b0 x h y := by
  rfl

/-- The fixed-binary slice
$\mathcal{Y}(x, h, y') = \{y \in \mathcal{Y}(x, h) : (y_{n+1}, \dots, y_{n+l})^\top = y'\}$
from the proof of Theorem 2 (`math_theory.tex:133`). -/
def weaklyConnectedFixedSlice [Fintype ιX] [Fintype I] [Fintype n] [Fintype l]
    (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) (y' : l → ℝ) : Set ((n ⊕ l) → ℝ) :=
  {y ∈ weaklyConnectedSet A' b' B Bx Bh b0 x h | y ∘ Sum.inr = y'}

lemma mem_weaklyConnectedFixedSlice_iff [Fintype ιX] [Fintype I] [Fintype n] [Fintype l]
    {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ} {B : Matrix J (n ⊕ l) ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ}
    {x : ιX → ℝ} {h : I → ℝ} {y' : l → ℝ} {y : (n ⊕ l) → ℝ} :
    y ∈ weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h y' ↔
      y ∈ weaklyConnectedSet A' b' B Bx Bh b0 x h ∧ y ∘ Sum.inr = y' := by
  rfl

/-- The weakly connected feasible set decomposes as the union of its fixed-binary slices over all
binary assignments $y' \in \{0, 1\}^l$ (`math_theory.tex:102,133-137`). -/
theorem weaklyConnectedSet_eq_biUnion_fixedSlice [Fintype ιX] [Fintype I] [Fintype n] [Fintype l]
    (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) :
    weaklyConnectedSet A' b' B Bx Bh b0 x h =
      ⋃ (y' : l → ℝ) (_ : IsBinaryVec y'),
        weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h y' := by
  ext y
  simp only [Set.mem_iUnion, mem_weaklyConnectedFixedSlice_iff, mem_weaklyConnectedSet_iff,
    isWeaklyConnectedThirdLevel_iff]
  constructor
  · rintro ⟨hbin, hA', hB⟩
    exact ⟨y ∘ Sum.inr, hbin, ⟨hbin, hA', hB⟩, rfl⟩
  · rintro ⟨y', _, ⟨hbin, hA', hB⟩, _⟩
    exact ⟨hbin, hA', hB⟩

/-- Constraint matrix $A_f \in \mathbb{R}^{(l \oplus l) \times (n \oplus l)}$ encoding the fixing of
the binary coordinates $(y_{n+1}, \dots, y_{n+l})^\top = y'$ via $A_f y \geq b_f(y')$
(`Constr: third_level_non-entangled2`, `math_theory.tex:21,26,126`). -/
def binaryFixingMatrix (n l : Type*) [DecidableEq l] : Matrix (l ⊕ l) (n ⊕ l) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl r, Sum.inr c => if r = c then 1 else 0
    | Sum.inr r, Sum.inr c => if r = c then -1 else 0
    | _, Sum.inl _ => 0

lemma binaryFixingMatrix_def (n l : Type*) [DecidableEq l] :
    binaryFixingMatrix n l =
      Matrix.of fun row col ↦
        match row, col with
        | Sum.inl r, Sum.inr c => if r = c then 1 else 0
        | Sum.inr r, Sum.inr c => if r = c then -1 else 0
        | _, Sum.inl _ => 0 := by
  rfl

/-- Right-hand side vector $b_f(y') = (y', -y')^\top \in \mathbb{R}^{l \oplus l}$ for the binary
fixing constraints $A_f y \geq b_f(y')$ (`math_theory.tex:21,26,126`). -/
def binaryFixingRhs (y' : l → ℝ) : (l ⊕ l) → ℝ :=
  Sum.elim y' (-y')

@[simp]
lemma binaryFixingRhs_inl (y' : l → ℝ) (r : l) :
    binaryFixingRhs y' (Sum.inl r) = y' r := by
  rfl

@[simp]
lemma binaryFixingRhs_inr (y' : l → ℝ) (r : l) :
    binaryFixingRhs y' (Sum.inr r) = -y' r := by
  rfl

@[simp]
lemma binaryFixingMatrix_mulVec_inl [Fintype n] [Fintype l] [DecidableEq l]
    (y : (n ⊕ l) → ℝ) (r : l) :
    (binaryFixingMatrix n l *ᵥ y) (Sum.inl r) = y (Sum.inr r) := by
  simp [binaryFixingMatrix, mulVec, dotProduct]

@[simp]
lemma binaryFixingMatrix_mulVec_inr [Fintype n] [Fintype l] [DecidableEq l]
    (y : (n ⊕ l) → ℝ) (r : l) :
    (binaryFixingMatrix n l *ᵥ y) (Sum.inr r) = -y (Sum.inr r) := by
  simp [binaryFixingMatrix, mulVec, dotProduct]

/-- The linear inequality system $A_f y \geq b_f(y')$ holds if and only if the binary block
$y \circ \mathrm{Sum.inr}$ equals $y'$ (`math_theory.tex:21,26,126`). -/
theorem isUnrestrictedIneqPrimalFeasible_binaryFixing_iff [Fintype n] [Fintype l] [DecidableEq l]
    (y' : l → ℝ) (y : (n ⊕ l) → ℝ) :
    IsUnrestrictedIneqPrimalFeasible (binaryFixingMatrix n l) (binaryFixingRhs y') y ↔
      y ∘ Sum.inr = y' := by
  rw [isUnrestrictedIneqPrimalFeasible_iff, Sum.forall, funext_iff]
  simp only [binaryFixingRhs_inl, binaryFixingMatrix_mulVec_inl, binaryFixingRhs_inr,
    binaryFixingMatrix_mulVec_inr, Function.comp_apply]
  constructor
  · rintro ⟨hge, hle⟩ r
    linarith [hge r, hle r]
  · intro heq
    refine ⟨fun r ↦ by linarith [heq r], fun r ↦ by linarith [heq r]⟩

/-- Matrix $B$ with $B^\top = (I_n, -I_n)$ for the affine decision rule specialization
(`math_theory.tex:16`). -/
def affineDecisionRuleMatrixB (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) n ℝ :=
  Matrix.fromRows (1 : Matrix n n ℝ) (-(1 : Matrix n n ℝ))

/-- Matrix $B_h \in \mathbb{R}^{I \times (n \oplus n)}$ with $B_h = (Q^\top, -Q^\top)$ for the
affine decision rule specialization (`math_theory.tex:16`). -/
def affineDecisionRuleMatrixBh (Q : Matrix n I ℝ) : Matrix I (n ⊕ n) ℝ :=
  Matrix.fromCols Qᵀ (-Qᵀ)

/-- Constant right-hand side $b_0 = (q, -q)$ for the affine decision rule specialization
(`math_theory.tex:16`). -/
def affineDecisionRuleRhs (q : n → ℝ) : (n ⊕ n) → ℝ :=
  Sum.elim q (-q)

/-- Weakly connected constraints with $B^\top = (I_n, -I_n)$, $B_x = 0$,
$B_h = (Q^\top, -Q^\top)$, and $b_0 = (q^\top, -q^\top)^\top$ characterize the affine decision rule
$y = Q h + q$ (`math_theory.tex:16`). -/
theorem isUnrestrictedIneqPrimalFeasible_affineDecisionRule_iff
    [Fintype ιX] [Fintype I] [Fintype n] [DecidableEq n]
    (Q : Matrix n I ℝ) (q : n → ℝ) (x : ιX → ℝ) (h : I → ℝ) (y : n → ℝ) :
    IsUnrestrictedIneqPrimalFeasible (affineDecisionRuleMatrixB n)
      (thirdLevelRhs (0 : Matrix (n ⊕ n) ιX ℝ) (affineDecisionRuleMatrixBh Q)
        (affineDecisionRuleRhs q) x h) y ↔
      y = Q *ᵥ h + q := by
  rw [isUnrestrictedIneqPrimalFeasible_iff, Sum.forall, funext_iff]
  have hInl : ∀ i : n,
      thirdLevelRhs (0 : Matrix (n ⊕ n) ιX ℝ) (affineDecisionRuleMatrixBh Q)
        (affineDecisionRuleRhs q) x h (Sum.inl i) = (Q *ᵥ h + q) i := by
    intro i
    simp [thirdLevelRhs, affineDecisionRuleMatrixBh, affineDecisionRuleRhs, mulVec, dotProduct]
  have hInr : ∀ i : n,
      thirdLevelRhs (0 : Matrix (n ⊕ n) ιX ℝ) (affineDecisionRuleMatrixBh Q)
        (affineDecisionRuleRhs q) x h (Sum.inr i) = -(Q *ᵥ h + q) i := by
    intro i
    simp [thirdLevelRhs, affineDecisionRuleMatrixBh, affineDecisionRuleRhs, mulVec, dotProduct]
    ring
  have hBInl : ∀ i : n, (affineDecisionRuleMatrixB n *ᵥ y) (Sum.inl i) = y i := by
    intro i
    simp [affineDecisionRuleMatrixB]
  have hBInr : ∀ i : n, (affineDecisionRuleMatrixB n *ᵥ y) (Sum.inr i) = -y i := by
    intro i
    simp [affineDecisionRuleMatrixB, neg_mulVec]
  simp only [hInl, hInr, hBInl, hBInr]
  constructor
  · rintro ⟨hge, hle⟩ i
    linarith [hge i, hle i]
  · intro heq
    refine ⟨fun i ↦ by linarith [heq i], fun i ↦ by linarith [heq i]⟩

/-- Tri-level adjustable robust third-level worst-case value for fixed first-level decision $x$:
$\sup_{h \in \Omega} \inf_{y \in \mathcal{Y}(x, h)} c^\top y$ in `EReal`
(`Prob: entire_adjustable_RO`, `math_theory.tex:7-9`). -/
noncomputable def triLevelWorstCaseValue {k ιEta : Type*}
    [Fintype ιX] [Fintype I] [Fintype ιEta] [Fintype n] [Fintype l]
    (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (c : (n ⊕ l) → ℝ)
    (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ) (bΩ : k → ℝ) (x : ιX → ℝ) : EReal :=
  ⨆ h ∈ ambiguityPolytope AΩ BΩ bΩ,
    ⨅ y ∈ weaklyConnectedSet A' b' B Bx Bh b0 x h, ((c ⬝ᵥ y : ℝ) : EReal)

lemma triLevelWorstCaseValue_apply {k ιEta : Type*}
    [Fintype ιX] [Fintype I] [Fintype ιEta] [Fintype n] [Fintype l]
    (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (c : (n ⊕ l) → ℝ)
    (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ) (bΩ : k → ℝ) (x : ιX → ℝ) :
    triLevelWorstCaseValue A' b' B Bx Bh b0 c AΩ BΩ bΩ x =
      ⨆ h ∈ ambiguityPolytope AΩ BΩ bΩ,
        ⨅ y ∈ weaklyConnectedSet A' b' B Bx Bh b0 x h, ((c ⬝ᵥ y : ℝ) : EReal) := by
  rfl

/-- Tri-level adjustable robust optimization value
$\inf_{x \in \mathcal{X}} \left(G(x) + \sup_{h \in \Omega} \inf_{y \in \mathcal{Y}(x, h)}
c^\top y\right)$ in `EReal` (`Prob: entire_adjustable_RO`, `math_theory.tex:7-9`). -/
noncomputable def triLevelRobustOptValue {k ιEta : Type*}
    [Fintype ιX] [Fintype I] [Fintype ιEta] [Fintype n] [Fintype l]
    (Xcal : Set (ιX → ℝ)) (G : (ιX → ℝ) → ℝ)
    (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (c : (n ⊕ l) → ℝ)
    (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ) (bΩ : k → ℝ) : EReal :=
  ⨅ x ∈ Xcal, (G x : EReal) +
    triLevelWorstCaseValue A' b' B Bx Bh b0 c AΩ BΩ bΩ x

lemma triLevelRobustOptValue_apply {k ιEta : Type*}
    [Fintype ιX] [Fintype I] [Fintype ιEta] [Fintype n] [Fintype l]
    (Xcal : Set (ιX → ℝ)) (G : (ιX → ℝ) → ℝ)
    (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (c : (n ⊕ l) → ℝ)
    (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ) (bΩ : k → ℝ) :
    triLevelRobustOptValue Xcal G A' b' B Bx Bh b0 c AΩ BΩ bΩ =
      ⨅ x ∈ Xcal, (G x : EReal) +
        triLevelWorstCaseValue A' b' B Bx Bh b0 c AΩ BΩ bΩ x := by
  rfl

end WeaklyConnected

/-! ### 3. Third-Level Primal LP (3) and Dual LP (4) -/

section ThirdLevelDuality

variable {ιX I J m Y : Type*}

/-- Primal feasibility for the third-level LP (`Prob: third_level_primal_general`, Eq. (3),
`math_theory.tex:22-30`): $A y \geq b$ and $B y \geq B_x x + B_h^\top h + b_0$. -/
def IsThirdLevelPrimalFeasible [Fintype ιX] [Fintype I] [Fintype Y]
    (A : Matrix m Y ℝ) (b : m → ℝ) (B : Matrix J Y ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) (y : Y → ℝ) : Prop :=
  (∀ i : m, b i ≤ (A *ᵥ y) i) ∧ ∀ j : J, thirdLevelRhs Bx Bh b0 x h j ≤ (B *ᵥ y) j

lemma isThirdLevelPrimalFeasible_iff [Fintype ιX] [Fintype I] [Fintype Y]
    {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ}
    {x : ιX → ℝ} {h : I → ℝ} {y : Y → ℝ} :
    IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h y ↔
      (∀ i : m, b i ≤ (A *ᵥ y) i) ∧ ∀ j : J, thirdLevelRhs Bx Bh b0 x h j ≤ (B *ᵥ y) j := by
  rfl

/-- Equivalence between `IsThirdLevelPrimalFeasible` and canonical
`LinearProgramming.IsUnrestrictedIneqPrimalFeasible` on the block-row matrix
`Matrix.fromRows A B`. -/
theorem isThirdLevelPrimalFeasible_iff_isUnrestrictedIneqPrimalFeasible
    [Fintype ιX] [Fintype I] [Fintype Y]
    (A : Matrix m Y ℝ) (b : m → ℝ) (B : Matrix J Y ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) (y : Y → ℝ) :
    IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h y ↔
      IsUnrestrictedIneqPrimalFeasible (Matrix.fromRows A B)
        (Sum.elim b (thirdLevelRhs Bx Bh b0 x h)) y := by
  rw [isUnrestrictedIneqPrimalFeasible_fromRows_iff]
  simp only [isThirdLevelPrimalFeasible_iff, isUnrestrictedIneqPrimalFeasible_iff]

/-- Primal optimality for the third-level LP (`Prob: third_level_primal_general`, Eq. (3)). -/
def IsThirdLevelPrimalOptimal [Fintype ιX] [Fintype I] [Fintype Y]
    (A : Matrix m Y ℝ) (b : m → ℝ) (B : Matrix J Y ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (c : Y → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) (y : Y → ℝ) : Prop :=
  IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h y ∧
    ∀ y' : Y → ℝ, IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h y' → c ⬝ᵥ y ≤ c ⬝ᵥ y'

lemma isThirdLevelPrimalOptimal_iff [Fintype ιX] [Fintype I] [Fintype Y]
    {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ}
    {x : ιX → ℝ} {h : I → ℝ} {y : Y → ℝ} :
    IsThirdLevelPrimalOptimal A b B Bx Bh b0 c x h y ↔
      IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h y ∧
        ∀ y' : Y → ℝ, IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h y' → c ⬝ᵥ y ≤ c ⬝ᵥ y' := by
  rfl

/-- Dual feasibility for the third-level LP (`Prob: third_level_dual_general`, Eq. (4),
`math_theory.tex:31-37`): $A^\top \alpha + B^\top \beta = c$ and $\alpha, \beta \geq 0$. -/
def IsThirdLevelDualFeasible [Fintype J] [Fintype m]
    (A : Matrix m Y ℝ) (B : Matrix J Y ℝ) (c : Y → ℝ)
    (α : m → ℝ) (β : J → ℝ) : Prop :=
  Aᵀ *ᵥ α + Bᵀ *ᵥ β = c ∧ (∀ i : m, 0 ≤ α i) ∧ ∀ j : J, 0 ≤ β j

lemma isThirdLevelDualFeasible_iff [Fintype J] [Fintype m]
    {A : Matrix m Y ℝ} {B : Matrix J Y ℝ} {c : Y → ℝ}
    {α : m → ℝ} {β : J → ℝ} :
    IsThirdLevelDualFeasible A B c α β ↔
      Aᵀ *ᵥ α + Bᵀ *ᵥ β = c ∧ (∀ i : m, 0 ≤ α i) ∧ ∀ j : J, 0 ≤ β j := by
  rfl

/-- Equivalence between `IsThirdLevelDualFeasible` and canonical
`LinearProgramming.IsUnrestrictedIneqDualFeasible` on `Matrix.fromRows A B`. -/
theorem isThirdLevelDualFeasible_iff_isUnrestrictedIneqDualFeasible [Fintype J] [Fintype m]
    (A : Matrix m Y ℝ) (B : Matrix J Y ℝ) (c : Y → ℝ) (α : m → ℝ) (β : J → ℝ) :
    IsThirdLevelDualFeasible A B c α β ↔
      IsUnrestrictedIneqDualFeasible (Matrix.fromRows A B) c (Sum.elim α β) := by
  rw [isUnrestrictedIneqDualFeasible_fromRows_iff, isThirdLevelDualFeasible_iff]

/-- Objective function $b^\top \alpha + (B_x x + B_h^\top h + b_0)^\top \beta$ of the third-level
dual LP (`Prob: third_level_dual_general`, Eq. (4), `math_theory.tex:33`). -/
def thirdLevelDualObj [Fintype ιX] [Fintype I] [Fintype J] [Fintype m]
    (b : m → ℝ) (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) (α : m → ℝ) (β : J → ℝ) : ℝ :=
  b ⬝ᵥ α + thirdLevelRhs Bx Bh b0 x h ⬝ᵥ β

lemma thirdLevelDualObj_def [Fintype ιX] [Fintype I] [Fintype J] [Fintype m]
    (b : m → ℝ) (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) (α : m → ℝ) (β : J → ℝ) :
    thirdLevelDualObj b Bx Bh b0 x h α β = b ⬝ᵥ α + thirdLevelRhs Bx Bh b0 x h ⬝ᵥ β := by
  rfl

lemma thirdLevelDualObj_apply [Fintype ιX] [Fintype I] [Fintype J] [Fintype m]
    (b : m → ℝ) (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) (α : m → ℝ) (β : J → ℝ) :
    thirdLevelDualObj b Bx Bh b0 x h α β = b ⬝ᵥ α + thirdLevelRhs Bx Bh b0 x h ⬝ᵥ β := by
  rfl

/-- Dual optimality for the third-level LP (`Prob: third_level_dual_general`, Eq. (4)). -/
def IsThirdLevelDualOptimal [Fintype ιX] [Fintype I] [Fintype J] [Fintype m]
    (A : Matrix m Y ℝ) (b : m → ℝ) (B : Matrix J Y ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (c : Y → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) (α : m → ℝ) (β : J → ℝ) : Prop :=
  IsThirdLevelDualFeasible A B c α β ∧
    ∀ (α' : m → ℝ) (β' : J → ℝ), IsThirdLevelDualFeasible A B c α' β' →
      thirdLevelDualObj b Bx Bh b0 x h α' β' ≤ thirdLevelDualObj b Bx Bh b0 x h α β

lemma isThirdLevelDualOptimal_iff [Fintype ιX] [Fintype I] [Fintype J] [Fintype m]
    {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ}
    {x : ιX → ℝ} {h : I → ℝ} {α : m → ℝ} {β : J → ℝ} :
    IsThirdLevelDualOptimal A b B Bx Bh b0 c x h α β ↔
      IsThirdLevelDualFeasible A B c α β ∧
        ∀ (α' : m → ℝ) (β' : J → ℝ), IsThirdLevelDualFeasible A B c α' β' →
          thirdLevelDualObj b Bx Bh b0 x h α' β' ≤ thirdLevelDualObj b Bx Bh b0 x h α β := by
  rfl

/-- Decomposition of the third-level dual objective into the linear part
$b^\top \alpha + (B_x x + b_0)^\top \beta$ and the bilinear part
$\sum_{i \in I, j \in J} (B_h)_{ij} h_i \beta_j$ (`math_theory.tex:39,72`). -/
theorem thirdLevelDualObj_eq_linear_add_bilinear [Fintype ιX] [Fintype I] [Fintype J] [Fintype m]
    (b : m → ℝ) (Bx : Matrix J ιX ℝ)
    (Bh : Matrix I J ℝ) (b0 : J → ℝ) (x : ιX → ℝ) (h : I → ℝ) (α : m → ℝ) (β : J → ℝ) :
    thirdLevelDualObj b Bx Bh b0 x h α β =
      b ⬝ᵥ α + (Bx *ᵥ x + b0) ⬝ᵥ β + ∑ i : I, ∑ j : J, Bh i j * (h i * β j) := by
  have hBilin : (Bhᵀ *ᵥ h) ⬝ᵥ β = ∑ i : I, ∑ j : J, Bh i j * (h i * β j) := by
    simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    thirdLevelDualObj b Bx Bh b0 x h α β
      = b ⬝ᵥ α + ((Bx *ᵥ x + b0) + Bhᵀ *ᵥ h) ⬝ᵥ β := by
        simp only [thirdLevelDualObj_apply, thirdLevelRhs_def]
        congr 2
        abel
    _ = b ⬝ᵥ α + (Bx *ᵥ x + b0) ⬝ᵥ β + (Bhᵀ *ᵥ h) ⬝ᵥ β := by
        rw [add_dotProduct, add_assoc]
    _ = b ⬝ᵥ α + (Bx *ᵥ x + b0) ⬝ᵥ β + ∑ i : I, ∑ j : J, Bh i j * (h i * β j) := by
        rw [hBilin]

/-- Weak duality between the third-level primal LP (3) and third-level dual LP (4)
(`math_theory.tex:22-37`). -/
theorem thirdLevel_weak_duality [Fintype ιX] [Fintype I] [Fintype J] [Fintype m] [Fintype Y]
    {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ}
    {x : ιX → ℝ} {h : I → ℝ} {y : Y → ℝ} {α : m → ℝ} {β : J → ℝ}
    (hy : IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h y)
    (hαβ : IsThirdLevelDualFeasible A B c α β) :
    thirdLevelDualObj b Bx Bh b0 x h α β ≤ c ⬝ᵥ y := by
  rw [isThirdLevelPrimalFeasible_iff_isUnrestrictedIneqPrimalFeasible] at hy
  rw [isThirdLevelDualFeasible_iff_isUnrestrictedIneqDualFeasible] at hαβ
  have hwd := unrestrictedIneq_weak_duality hy hαβ
  simpa [thirdLevelDualObj_def] using hwd

/-- Strong duality between the third-level primal LP (3) and third-level dual LP (4): if the
primal has an optimal solution, there exists an optimal dual solution attaining the same value. -/
theorem exists_isThirdLevelDualOptimal_of_isThirdLevelPrimalOptimal
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype m] [Fintype Y]
    {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ}
    {x : ιX → ℝ} {h : I → ℝ} {y : Y → ℝ}
    (hy : IsThirdLevelPrimalOptimal A b B Bx Bh b0 c x h y) :
    ∃ (α : m → ℝ) (β : J → ℝ),
      IsThirdLevelDualOptimal A b B Bx Bh b0 c x h α β ∧
        thirdLevelDualObj b Bx Bh b0 x h α β = c ⬝ᵥ y := by
  have hyOpt : IsUnrestrictedIneqPrimalOptimal (Matrix.fromRows A B)
      (Sum.elim b (thirdLevelRhs Bx Bh b0 x h)) c y := by
    rw [isUnrestrictedIneqPrimalOptimal_iff]
    refine ⟨(isThirdLevelPrimalFeasible_iff_isUnrestrictedIneqPrimalFeasible
      A b B Bx Bh b0 x h y).mp hy.1, fun y' hy' ↦ hy.2 y'
        ((isThirdLevelPrimalFeasible_iff_isUnrestrictedIneqPrimalFeasible
          A b B Bx Bh b0 x h y').mpr hy')⟩
  obtain ⟨w, hwOpt, hwEq⟩ := exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
    hyOpt
  have hwSum : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := Sum.elim_comp_inl_inr w
  have hwDot :
      (Sum.elim b (thirdLevelRhs Bx Bh b0 x h)) ⬝ᵥ w =
        thirdLevelDualObj b Bx Bh b0 x h (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    rw [thirdLevelDualObj_apply]
    simp [dotProduct]
  refine ⟨w ∘ Sum.inl, w ∘ Sum.inr, ?_, ?_⟩
  · rw [isThirdLevelDualOptimal_iff]
    have hwFeas : IsThirdLevelDualFeasible A B c (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      rw [isThirdLevelDualFeasible_iff_isUnrestrictedIneqDualFeasible, hwSum]
      exact hwOpt.isUnrestrictedIneqDualFeasible
    refine ⟨hwFeas, fun α' β' hFeas' ↦ ?_⟩
    have hFeasSum : IsUnrestrictedIneqDualFeasible (Matrix.fromRows A B) c (Sum.elim α' β') :=
      (isThirdLevelDualFeasible_iff_isUnrestrictedIneqDualFeasible A B c α' β').mp hFeas'
    have hle := hwOpt.dotProduct_le hFeasSum
    rw [hwDot] at hle
    simpa [thirdLevelDualObj_def] using hle
  · rw [← hwDot, hwEq]

end ThirdLevelDuality

/-! ### 4. Assumption 1 (`Ass: bounds_on_h_and_beta`) and Second-Level Bounded Formulation (6) -/

section BoundedSecondLevel

variable {ιX I J k ιEta m Y : Type*}

/-- Feasibility predicate for the bounded second-level maximization problem
(`Obj: second-level_with_beta_bounds`, Eq. (6), `math_theory.tex:71-79`):
$A^\top \alpha + B^\top \beta = c$, $\beta + \gamma = \beta^+$, $\beta - \delta = \beta^-$,
$A_\Omega^\top h + B_\Omega^\top \eta = b_\Omega$, $h^- \leq h \leq h^+$, and
$\alpha, \beta, \gamma, \delta, h, \eta \geq 0$. -/
def IsBoundedSecondLevelFeasible [Fintype I] [Fintype J] [Fintype ιEta] [Fintype m]
    (A : Matrix m Y ℝ) (B : Matrix J Y ℝ) (c : Y → ℝ)
    (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ) (bΩ : k → ℝ)
    (hMinus hPlus : I → ℝ) (βMinus βPlus : J → ℝ)
    (α : m → ℝ) (β γ δ : J → ℝ) (h : I → ℝ) (η : ιEta → ℝ) : Prop :=
  Aᵀ *ᵥ α + Bᵀ *ᵥ β = c ∧
    β + γ = βPlus ∧
    β - δ = βMinus ∧
    AΩᵀ *ᵥ h + BΩᵀ *ᵥ η = bΩ ∧
    IsBoxBounded hMinus hPlus h ∧
    (∀ i : m, 0 ≤ α i) ∧
    (∀ j : J, 0 ≤ β j) ∧
    (∀ j : J, 0 ≤ γ j) ∧
    (∀ j : J, 0 ≤ δ j) ∧
    (∀ i : I, 0 ≤ h i) ∧
    ∀ r : ιEta, 0 ≤ η r

lemma isBoundedSecondLevelFeasible_iff [Fintype I] [Fintype J] [Fintype ιEta] [Fintype m]
    {A : Matrix m Y ℝ} {B : Matrix J Y ℝ} {c : Y → ℝ}
    {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ}
    {α : m → ℝ} {β γ δ : J → ℝ} {h : I → ℝ} {η : ιEta → ℝ} :
    IsBoundedSecondLevelFeasible A B c AΩ BΩ bΩ hMinus hPlus βMinus βPlus α β γ δ h η ↔
      Aᵀ *ᵥ α + Bᵀ *ᵥ β = c ∧
        β + γ = βPlus ∧
        β - δ = βMinus ∧
        AΩᵀ *ᵥ h + BΩᵀ *ᵥ η = bΩ ∧
        IsBoxBounded hMinus hPlus h ∧
        (∀ i : m, 0 ≤ α i) ∧
        (∀ j : J, 0 ≤ β j) ∧
        (∀ j : J, 0 ≤ γ j) ∧
        (∀ j : J, 0 ≤ δ j) ∧
        (∀ i : I, 0 ≤ h i) ∧
        ∀ r : ιEta, 0 ≤ η r := by
  rfl

/-- Slack-variable characterization of $\beta^- \leq \beta \leq \beta^+$ via
$\beta + \gamma = \beta^+$ and $\beta - \delta = \beta^-$ with $\gamma, \delta \geq 0$
(`math_theory.tex:74-75,77`). -/
theorem exists_slacks_iff_isBoxBounded {βMinus βPlus β : J → ℝ} :
    (∃ γ δ : J → ℝ, β + γ = βPlus ∧ β - δ = βMinus ∧ (∀ j, 0 ≤ γ j) ∧ ∀ j, 0 ≤ δ j) ↔
      IsBoxBounded βMinus βPlus β := by
  constructor
  · rintro ⟨γ, δ, hγeq, hδeq, hγ, hδ⟩ j
    have h1 : β j + γ j = βPlus j := congrFun hγeq j
    have h2 : β j - δ j = βMinus j := congrFun hδeq j
    exact ⟨by linarith [hδ j], by linarith [hγ j]⟩
  · intro hBox
    refine ⟨βPlus - β, β - βMinus, by ext j; simp, by ext j; simp,
      fun j ↦ sub_nonneg.mpr (hBox j).2, fun j ↦ sub_nonneg.mpr (hBox j).1⟩

/-- Assumption 1 (`Ass: bounds_on_h_and_beta`, `math_theory.tex:42-46`): every $h \in \Omega$ is
box-bounded by $h^- \leq h \leq h^+$, and for every $x \in \mathcal{X}$ and
$h \in \Omega$, any third-level primal value is matched or exceeded (via strong duality with valid
dual bounds $\beta^- \leq \beta \leq \beta^+$) by a dual-feasible pair $(\alpha, \beta)$ satisfying
$\beta^- \leq \beta \leq \beta^+$. -/
def SatisfiesHAndBetaBounds [Fintype ιX] [Fintype I] [Fintype J] [Fintype ιEta]
    [Fintype m] [Fintype Y]
    (Xcal : Set (ιX → ℝ))
    (A : Matrix m Y ℝ) (b : m → ℝ) (B : Matrix J Y ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (c : Y → ℝ)
    (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ) (bΩ : k → ℝ)
    (hMinus hPlus : I → ℝ) (βMinus βPlus : J → ℝ) : Prop :=
  (∀ h ∈ ambiguityPolytope AΩ BΩ bΩ, IsBoxBounded hMinus hPlus h) ∧
    ∀ x ∈ Xcal, ∀ h ∈ ambiguityPolytope AΩ BΩ bΩ,
      ∀ v : ℝ, (∀ y : Y → ℝ, IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h y → v ≤ c ⬝ᵥ y) →
        ∃ (α : m → ℝ) (β : J → ℝ),
          IsThirdLevelDualFeasible A B c α β ∧
            IsBoxBounded βMinus βPlus β ∧
            v ≤ thirdLevelDualObj b Bx Bh b0 x h α β

lemma satisfiesHAndBetaBounds_iff [Fintype ιX] [Fintype I] [Fintype J] [Fintype ιEta]
    [Fintype m] [Fintype Y]
    {Xcal : Set (ιX → ℝ)}
    {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ}
    {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} :
    SatisfiesHAndBetaBounds Xcal A b B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus ↔
      (∀ h ∈ ambiguityPolytope AΩ BΩ bΩ, IsBoxBounded hMinus hPlus h) ∧
        ∀ x ∈ Xcal, ∀ h ∈ ambiguityPolytope AΩ BΩ bΩ,
          ∀ v : ℝ, (∀ y : Y → ℝ, IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h y → v ≤ c ⬝ᵥ y) →
            ∃ (α : m → ℝ) (β : J → ℝ),
              IsThirdLevelDualFeasible A B c α β ∧
                IsBoxBounded βMinus βPlus β ∧
                v ≤ thirdLevelDualObj b Bx Bh b0 x h α β := by
  rfl

end BoundedSecondLevel

/-! ### 5. McCormick Envelope Relaxation of the Second-Level Problem (7) -/

section McCormickRelaxation

variable {ιX I J k ιEta m Y : Type*}

/-- Scalar McCormick envelope equation system with nonnegative slacks
$(\rho^1, \rho^2, \rho^3, \rho^4) \geq 0$ for a bilinear product $\kappa \approx h \beta$ on
$[h^-, h^+] \times [\beta^-, \beta^+]$ (`Prob: second_level_primal_relaxed_general`,
`math_theory.tex:89-93`). -/
def IsMcCormickSlackWitness (hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4 : ℝ) : Prop :=
  κVal = hLo * βVal + hVal * βLo - hLo * βLo + ρ1 ∧
    κVal = hHi * βVal + hVal * βHi - hHi * βHi + ρ2 ∧
    κVal = hHi * βVal + hVal * βLo - hHi * βLo - ρ3 ∧
    κVal = hVal * βHi + hLo * βVal - hLo * βHi - ρ4 ∧
    0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧ 0 ≤ ρ3 ∧ 0 ≤ ρ4

lemma isMcCormickSlackWitness_iff {hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4 : ℝ} :
    IsMcCormickSlackWitness hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4 ↔
      κVal = hLo * βVal + hVal * βLo - hLo * βLo + ρ1 ∧
        κVal = hHi * βVal + hVal * βHi - hHi * βHi + ρ2 ∧
        κVal = hHi * βVal + hVal * βLo - hHi * βLo - ρ3 ∧
        κVal = hVal * βHi + hLo * βVal - hLo * βHi - ρ4 ∧
        0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧ 0 ≤ ρ3 ∧ 0 ≤ ρ4 := by
  rfl

/-- Existence of nonnegative McCormick slacks $(\rho^1, \rho^2, \rho^3, \rho^4)$ is equivalent to
the four standard McCormick envelope inequalities (`math_theory.tex:89-93`). -/
theorem exists_isMcCormickSlackWitness_iff {hLo hHi βLo βHi hVal βVal κVal : ℝ} :
    (∃ ρ1 ρ2 ρ3 ρ4 : ℝ, IsMcCormickSlackWitness hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4) ↔
      hLo * βVal + hVal * βLo - hLo * βLo ≤ κVal ∧
        hHi * βVal + hVal * βHi - hHi * βHi ≤ κVal ∧
        κVal ≤ hHi * βVal + hVal * βLo - hHi * βLo ∧
        κVal ≤ hVal * βHi + hLo * βVal - hLo * βHi := by
  constructor
  · rintro ⟨ρ1, ρ2, ρ3, ρ4, h1, h2, h3, h4, hρ1, hρ2, hρ3, hρ4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hle1, hle2, hle3, hle4⟩
    refine ⟨κVal - (hLo * βVal + hVal * βLo - hLo * βLo),
      κVal - (hHi * βVal + hVal * βHi - hHi * βHi),
      (hHi * βVal + hVal * βLo - hHi * βLo) - κVal,
      (hVal * βHi + hLo * βVal - hLo * βHi) - κVal, ?_⟩
    rw [isMcCormickSlackWitness_iff]
    exact ⟨by ring, by ring, by ring, by ring,
      by linarith, by linarith, by linarith, by linarith⟩

/-- Existence of nonnegative McCormick slack variables $(\rho^1, \rho^2, \rho^3, \rho^4)$ is
equivalent to membership in the canonical `Optimization.InBilinearMcCormick` envelope from
`PaperLib.Optimization.McCormick.Envelope`. -/
theorem exists_isMcCormickSlackWitness_iff_inBilinearMcCormick
    {hLo hHi βLo βHi hVal βVal κVal : ℝ} :
    (∃ ρ1 ρ2 ρ3 ρ4 : ℝ, IsMcCormickSlackWitness hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4) ↔
      InBilinearMcCormick hLo hHi βLo βHi hVal βVal κVal := by
  rw [exists_isMcCormickSlackWitness_iff, inBilinearMcCormick_iff]
  simp only [mccormickLower₁_apply, mccormickLower₂_apply,
    mccormickUpper₁_apply, mccormickUpper₂_apply]
  refine ⟨fun ⟨_h1, _h2, _h3, _h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun ⟨_h1, _h2, _h3, _h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩ <;> linarith

/-- Every exact bilinear product $\kappa = h \cdot \beta$ with $(h, \beta) \in [h^-, h^+] \times
[\beta^-, \beta^+]$ satisfies the McCormick envelope system (`math_theory.tex:81-94`). -/
theorem isMcCormickSlackWitness_mul {hLo hHi βLo βHi hVal βVal : ℝ}
    (hhLo : hLo ≤ hVal) (hhHi : hVal ≤ hHi) (hβLo : βLo ≤ βVal) (hβHi : βVal ≤ βHi) :
    IsMcCormickSlackWitness hLo hHi βLo βHi hVal βVal (hVal * βVal)
      ((hVal - hLo) * (βVal - βLo))
      ((hHi - hVal) * (βHi - βVal))
      ((hHi - hVal) * (βVal - βLo))
      ((hVal - hLo) * (βHi - βVal)) := by
  rw [isMcCormickSlackWitness_iff]
  refine ⟨by ring, by ring, by ring, by ring,
    mul_nonneg (sub_nonneg.mpr hhLo) (sub_nonneg.mpr hβLo),
    mul_nonneg (sub_nonneg.mpr hhHi) (sub_nonneg.mpr hβHi),
    mul_nonneg (sub_nonneg.mpr hhHi) (sub_nonneg.mpr hβLo),
    mul_nonneg (sub_nonneg.mpr hhLo) (sub_nonneg.mpr hβHi)⟩

/-- Exactness of the McCormick envelope when the dual interval collapses ($\beta^- = \beta^+$)
(`powersystems_theory.tex:185-190`): if $\beta^- = \beta^+$ and $\beta \in [\beta^-, \beta^+]$,
then any McCormick envelope point satisfies $\kappa = h \cdot \beta$. -/
theorem IsMcCormickSlackWitness.eq_mul_of_beta_eq
    {hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4 : ℝ}
    (hmc : IsMcCormickSlackWitness hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4)
    (hβLo : βLo ≤ βVal) (hβHi : βVal ≤ βHi) (hβEq : βLo = βHi) :
    κVal = hVal * βVal := by
  rcases hmc with ⟨h1, _, _, h4, hρ1, _, _, hρ4⟩
  have hβVal : βVal = βLo := by linarith
  subst hβEq hβVal
  linarith [h1, h4, hρ1, hρ4]

/-- Exactness of the McCormick envelope when the uncertainty interval collapses ($h^- = h^+$)
(`computational_results.tex:88`): if $h^- = h^+$ and $h \in [h^-, h^+]$, then any McCormick
envelope point satisfies $\kappa = h \cdot \beta$. -/
theorem IsMcCormickSlackWitness.eq_mul_of_h_eq
    {hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4 : ℝ}
    (hmc : IsMcCormickSlackWitness hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4)
    (hhLo : hLo ≤ hVal) (hhHi : hVal ≤ hHi) (hhEq : hLo = hHi) :
    κVal = hVal * βVal := by
  rcases hmc with ⟨h1, _, h3, _, hρ1, _, hρ3, _⟩
  have hhVal : hVal = hLo := by linarith
  subst hhEq hhVal
  linarith [h1, h3, hρ1, hρ3]

/-- Feasibility predicate for the McCormick-relaxed second-level primal LP
(`Prob: second_level_primal_relaxed_general`, Eq. (7), `math_theory.tex:82-95`). -/
def IsSecondLevelMcCormickPrimalFeasible [Fintype I] [Fintype J] [Fintype ιEta] [Fintype m]
    (A : Matrix m Y ℝ) (B : Matrix J Y ℝ) (c : Y → ℝ)
    (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ) (bΩ : k → ℝ)
    (hMinus hPlus : I → ℝ) (βMinus βPlus : J → ℝ)
    (α : m → ℝ) (β γ δ : J → ℝ) (h : I → ℝ) (η : ιEta → ℝ)
    (κ ρ1 ρ2 ρ3 ρ4 : Matrix I J ℝ) : Prop :=
  Aᵀ *ᵥ α + Bᵀ *ᵥ β = c ∧
    β + γ = βPlus ∧
    β - δ = βMinus ∧
    AΩᵀ *ᵥ h + BΩᵀ *ᵥ η = bΩ ∧
    (∀ i : I, ∀ j : J,
      IsMcCormickSlackWitness (hMinus i) (hPlus i) (βMinus j) (βPlus j) (h i) (β j)
        (κ i j) (ρ1 i j) (ρ2 i j) (ρ3 i j) (ρ4 i j)) ∧
    (∀ i : m, 0 ≤ α i) ∧
    (∀ j : J, 0 ≤ β j) ∧
    (∀ j : J, 0 ≤ γ j) ∧
    (∀ j : J, 0 ≤ δ j) ∧
    (∀ i : I, 0 ≤ h i) ∧
    (∀ r : ιEta, 0 ≤ η r) ∧
    ∀ i : I, ∀ j : J, 0 ≤ κ i j

lemma isSecondLevelMcCormickPrimalFeasible_iff [Fintype I] [Fintype J] [Fintype ιEta] [Fintype m]
    {A : Matrix m Y ℝ} {B : Matrix J Y ℝ} {c : Y → ℝ}
    {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ}
    {α : m → ℝ} {β γ δ : J → ℝ} {h : I → ℝ} {η : ιEta → ℝ}
    {κ ρ1 ρ2 ρ3 ρ4 : Matrix I J ℝ} :
    IsSecondLevelMcCormickPrimalFeasible A B c AΩ BΩ bΩ hMinus hPlus βMinus βPlus
      α β γ δ h η κ ρ1 ρ2 ρ3 ρ4 ↔
      Aᵀ *ᵥ α + Bᵀ *ᵥ β = c ∧
        β + γ = βPlus ∧
        β - δ = βMinus ∧
        AΩᵀ *ᵥ h + BΩᵀ *ᵥ η = bΩ ∧
        (∀ i : I, ∀ j : J,
          IsMcCormickSlackWitness (hMinus i) (hPlus i) (βMinus j) (βPlus j) (h i) (β j)
            (κ i j) (ρ1 i j) (ρ2 i j) (ρ3 i j) (ρ4 i j)) ∧
        (∀ i : m, 0 ≤ α i) ∧
        (∀ j : J, 0 ≤ β j) ∧
        (∀ j : J, 0 ≤ γ j) ∧
        (∀ j : J, 0 ≤ δ j) ∧
        (∀ i : I, 0 ≤ h i) ∧
        (∀ r : ιEta, 0 ≤ η r) ∧
        ∀ i : I, ∀ j : J, 0 ≤ κ i j := by
  rfl

/-- Objective function
$b^\top \alpha + (B_x x + b_0)^\top \beta + \sum_{i \in I, j \in J} (B_h)_{ij} \kappa_{ij}$ of the
McCormick-relaxed second-level primal LP (`Prob: second_level_primal_relaxed_general`, Eq. (7),
`math_theory.tex:84`). -/
def secondLevelMcCormickPrimalObj [Fintype ιX] [Fintype I] [Fintype J] [Fintype m]
    (b : m → ℝ) (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ)
    (b0 : J → ℝ) (x : ιX → ℝ) (α : m → ℝ) (β : J → ℝ) (κ : Matrix I J ℝ) : ℝ :=
  b ⬝ᵥ α + (Bx *ᵥ x + b0) ⬝ᵥ β + ∑ i : I, ∑ j : J, Bh i j * κ i j

lemma secondLevelMcCormickPrimalObj_apply [Fintype ιX] [Fintype I] [Fintype J] [Fintype m]
    (b : m → ℝ) (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ)
    (b0 : J → ℝ) (x : ιX → ℝ) (α : m → ℝ) (β : J → ℝ) (κ : Matrix I J ℝ) :
    secondLevelMcCormickPrimalObj b Bx Bh b0 x α β κ =
      b ⬝ᵥ α + (Bx *ᵥ x + b0) ⬝ᵥ β + ∑ i : I, ∑ j : J, Bh i j * κ i j := by
  rfl

/-- Any feasible solution $(\alpha, \beta, \gamma, \delta, h, \eta)$ of the bounded second-level
problem (6) (`Obj: second-level_with_beta_bounds`) lifts via $\kappa_{ij} = h_i \beta_j$ to a
feasible solution of the McCormick-relaxed second-level primal LP (7)
(`Prob: second_level_primal_relaxed_general`) with identical objective value
(`math_theory.tex:81-95`). -/
theorem exists_isSecondLevelMcCormickPrimalFeasible_of_isBoundedSecondLevelFeasible
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype ιEta] [Fintype m]
    {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ}
    {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ}
    {x : ιX → ℝ} {α : m → ℝ} {β γ δ : J → ℝ} {h : I → ℝ} {η : ιEta → ℝ}
    (hFeas : IsBoundedSecondLevelFeasible A B c AΩ BΩ bΩ hMinus hPlus βMinus βPlus α β γ δ h η) :
    ∃ κ ρ1 ρ2 ρ3 ρ4 : Matrix I J ℝ,
      IsSecondLevelMcCormickPrimalFeasible A B c AΩ BΩ bΩ hMinus hPlus βMinus βPlus
        α β γ δ h η κ ρ1 ρ2 ρ3 ρ4 ∧
      secondLevelMcCormickPrimalObj b Bx Bh b0 x α β κ =
        thirdLevelDualObj b Bx Bh b0 x h α β := by
  rcases hFeas with ⟨hc, hγeq, hδeq, hΩeq, hhBox, hα, hβ, hγ, hδ, hh, hη⟩
  have hβBox : IsBoxBounded βMinus βPlus β :=
    exists_slacks_iff_isBoxBounded.mp ⟨γ, δ, hγeq, hδeq, hγ, hδ⟩
  refine ⟨Matrix.of (fun i j ↦ h i * β j),
    Matrix.of (fun i j ↦ (h i - hMinus i) * (β j - βMinus j)),
    Matrix.of (fun i j ↦ (hPlus i - h i) * (βPlus j - β j)),
    Matrix.of (fun i j ↦ (hPlus i - h i) * (β j - βMinus j)),
    Matrix.of (fun i j ↦ (h i - hMinus i) * (βPlus j - β j)), ?_, ?_⟩
  · rw [isSecondLevelMcCormickPrimalFeasible_iff]
    refine ⟨hc, hγeq, hδeq, hΩeq, fun i j ↦ ?_, hα, hβ, hγ, hδ, hh, hη,
      fun i j ↦ mul_nonneg (hh i) (hβ j)⟩
    exact isMcCormickSlackWitness_mul (hhBox i).1 (hhBox i).2 (hβBox j).1 (hβBox j).2
  · rw [secondLevelMcCormickPrimalObj_apply, thirdLevelDualObj_eq_linear_add_bilinear]
    rfl

end McCormickRelaxation

end Papers.arxiv_2302_13962
