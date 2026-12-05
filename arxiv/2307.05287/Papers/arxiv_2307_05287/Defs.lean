module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Convex.Strong

/-!
# Problem Formulation, Standing Assumptions, and the STiBPALM Algorithm

This module formalizes the two-block Hilbert product space, boundary-clamped history indexing,
composite finite-sum optimization problem, standing structural assumptions (Assumption 3.1),
inertial step-size schedule and STiBPALM algorithm (Algorithm 3.1), and trajectory partial-gradient
Lipschitz bounds (Assumption 3.2) of Chenzheng Guo, Jing Zhao, and Qiao-Li Dong, *"A stochastic
two-step inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
nonsmooth problems"*, `arXiv:2307.05287v1` (Sections 1 and 3).

## Main declarations

- **Two-block Hilbert product space and history indexing**: `BlockSpace`, `EuclideanBlock`,
  `mkBlock`, `norm_mkBlock_sq`, `norm_block_sub_sq`, `norm_fst_le_block`, `norm_snd_le_block`,
  `norm_block_le_add`, `add_norm_le_two_mul_norm_block`, `histAt`, `StronglyMeasurable.histAt`.
- **Composite finite-sum problem and standing assumptions**: `finiteSumCoupling`, `compositeObj`,
  `compositeObj_ne_bot`, `compositeObj_toReal`, `StandingAssumptions`, `StandingAssumptions.fullH`,
  `StandingAssumptions.fullGradHX`, `StandingAssumptions.fullGradHY`,
  `StandingAssumptions.fullObj`, first-order derivative/gradient and `C¹` lemmas, and
  `StandingAssumptions.lipOn_fullGradH`.
- **STiBPALM algorithm and Assumption 3.2**: `InertialSchedule`, `extrapX`, `extrapY`,
  `norm_extrapX_sub_le`, `norm_extrapX_sub_sq_le`, `norm_extrapY_sub_le`,
  `norm_extrapY_sub_sq_le`, `stibpalmXObj`, `stibpalmYObj`, `IsSTiBPALMRun`, `Assumption41`.

## Source correspondence

Anchored to the compiled LaTeX source of `arXiv:2307.05287v1`:
- Section 1 (`\label{MP}`, lines 65–70): `BlockSpace`, `EuclideanBlock`, `finiteSumCoupling`,
  `compositeObj`, `StandingAssumptions`.
- Section 3, Assumption 3.1 (`\label{Assumption21}`, lines 305–330): `StandingAssumptions` and its
  calculus, `C¹`, Bregman, and bounded-set Lipschitz lemmas.
- Section 3, Algorithm 3.1 (`\label{alg1}`, lines 333–350): `histAt`,
  `InertialSchedule`, `extrapX`, `extrapY`, `stibpalmXObj`, `stibpalmYObj`, `IsSTiBPALMRun`.
- Section 3, Assumption 3.2 (`\label{Assumption41}`, lines 456–462): `Assumption41`.
-/

public section

open Filter InnerProductSpace MeasureTheory Optimization Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2307_05287

/-! ### 1. Two-Block Hilbert Product Space and History Indexing -/

/-- Two-block product space `WithLp 2 (Ex × Ey)` with the `ℓ²` product norm and inner product. -/
abbrev BlockSpace (Ex Ey : Type*) := WithLp 2 (Ex × Ey)

/-- Finite-dimensional Euclidean two-block space `ℝ^l × ℝ^m` equipped with the `ℓ²` norm. -/
abbrev EuclideanBlock (l m : ℕ) :=
  BlockSpace (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))

/-- Canonical constructor pairing `x : Ex` and `y : Ey` into `BlockSpace Ex Ey`. -/
def mkBlock {Ex Ey : Type*} (x : Ex) (y : Ey) : BlockSpace Ex Ey := WithLp.toLp 2 (x, y)

/-- Definitional unfolding of `mkBlock`. -/
theorem mkBlock_def {Ex Ey : Type*} (x : Ex) (y : Ey) : mkBlock x y = WithLp.toLp 2 (x, y) := by rfl

@[simp, grind =] theorem mkBlock_fst {Ex Ey : Type*} (x : Ex) (y : Ey) :
    (mkBlock x y).fst = x := by rfl
@[simp, grind =] theorem mkBlock_snd {Ex Ey : Type*} (x : Ex) (y : Ey) :
    (mkBlock x y).snd = y := by rfl
@[simp, grind =] theorem mkBlock_eta {Ex Ey : Type*} (z : BlockSpace Ex Ey) :
    mkBlock z.fst z.snd = z := by apply WithLp.ofLp_injective 2; ext <;> rfl

section BlockNorms

variable {Ex Ey : Type*} [SeminormedAddCommGroup Ex] [SeminormedAddCommGroup Ey]

@[simp, grind =] theorem norm_mkBlock_sq (x : Ex) (y : Ey) :
    ‖mkBlock x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (mkBlock x y)

theorem norm_block_sub_sq (z w : BlockSpace Ex Ey) :
    ‖z - w‖ ^ 2 = ‖z.fst - w.fst‖ ^ 2 + ‖z.snd - w.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (z - w)

/-- First-coordinate projection norm bound `‖z.fst‖ ≤ ‖z‖` on `BlockSpace Ex Ey`. -/
theorem norm_fst_le_block (z : BlockSpace Ex Ey) : ‖z.fst‖ ≤ ‖z‖ :=
  WithLp.norm_fst_le (p := 2) (α := Ex) (β := Ey) z

/-- Second-coordinate projection norm bound `‖z.snd‖ ≤ ‖z‖` on `BlockSpace Ex Ey`. -/
theorem norm_snd_le_block (z : BlockSpace Ex Ey) : ‖z.snd‖ ≤ ‖z‖ :=
  WithLp.norm_snd_le (p := 2) (α := Ex) (β := Ey) z

/-- Triangle-type upper bound `‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖` on `BlockSpace Ex Ey`. -/
theorem norm_block_le_add (z : BlockSpace Ex Ey) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  have hsq : ‖z‖ ^ 2 ≤ (‖z.fst‖ + ‖z.snd‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [norm_nonneg z.fst, norm_nonneg z.snd]
  exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg z.fst) (norm_nonneg z.snd))

/-- Coordinate-sum upper bound `‖z.fst‖ + ‖z.snd‖ ≤ 2 * ‖z‖` on `BlockSpace Ex Ey`. -/
theorem add_norm_le_two_mul_norm_block (z : BlockSpace Ex Ey) : ‖z.fst‖ + ‖z.snd‖ ≤ 2 * ‖z‖ := by
  linarith [norm_fst_le_block z, norm_snd_le_block z]

end BlockNorms

section BlockInner

variable {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]

/-- Inner product on `BlockSpace Ex Ey` splits into the sum of coordinate inner products. -/
theorem inner_mkBlock (x₁ x₂ : Ex) (y₁ y₂ : Ey) :
    ⟪mkBlock x₁ y₁, mkBlock x₂ y₂⟫ = ⟪x₁, x₂⟫ + ⟪y₁, y₂⟫ := by rfl

end BlockInner

/-- Integer-indexed boundary-clamped history lookup `histAt z k`: returns `z 0` for `k ≤ 0` and
`z k.toNat` for `k > 0`, modeling `(x_{-i}, y_{-i}) = (x_0, y_0)` without `ℕ` subtraction. -/
def histAt {α : Type*} (z : ℕ → α) (k : ℤ) : α := if k ≤ 0 then z 0 else z k.toNat

/-- Definitional unfolding of `histAt`. -/
theorem histAt_def {α : Type*} (z : ℕ → α) (k : ℤ) :
    histAt z k = if k ≤ 0 then z 0 else z k.toNat := by rfl

@[simp, grind =] theorem histAt_natCast {α : Type*} (z : ℕ → α) (k : ℕ) :
    histAt z (k : ℤ) = z k := by rcases k with _ | k <;> simp [histAt]

/-- For nonpositive integer indices `k ≤ 0`, `histAt z k` evaluates to `z 0`. -/
theorem histAt_of_nonpos {α : Type*} (z : ℕ → α) {k : ℤ} (hk : k ≤ 0) : histAt z k = z 0 :=
  ite_eq_left hk

@[simp, grind =] theorem histAt_zero {α : Type*} (z : ℕ → α) : histAt z 0 = z 0 := by rfl
@[simp, grind =] theorem histAt_neg_one {α : Type*} (z : ℕ → α) : histAt z (-1) = z 0 := by rfl
@[simp, grind =] theorem histAt_neg_two {α : Type*} (z : ℕ → α) : histAt z (-2) = z 0 := by rfl
@[simp, grind =] theorem histAt_neg_three {α : Type*} (z : ℕ → α) : histAt z (-3) = z 0 := by rfl

/-- Adaptedness preservation under `histAt`: if `z : ℕ → Ω → α` is strongly adapted to `ℱ`, then
`ω ↦ histAt (fun m ↦ z m ω) ((k : ℤ) - j)` is `ℱ k`-strongly measurable for every `k, j : ℕ`. -/
theorem StronglyMeasurable.histAt {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace α] {ℱ : Filtration ℕ mΩ} {z : ℕ → Ω → α}
    (hz : StronglyAdapted ℱ z) (k j : ℕ) :
    StronglyMeasurable[ℱ k]
      (fun ω ↦ Papers.arxiv_2307_05287.histAt (fun m ↦ z m ω) ((k : ℤ) - (j : ℤ))) := by
  by_cases hle : (k : ℤ) - (j : ℤ) ≤ 0
  · have heq : (fun ω ↦ Papers.arxiv_2307_05287.histAt (fun m ↦ z m ω) ((k : ℤ) - (j : ℤ))) =
        z 0 := funext fun _ ↦ histAt_of_nonpos _ hle
    exact heq ▸ hz.stronglyMeasurable_le (Nat.zero_le k)
  · have hkj : ((k : ℤ) - (j : ℤ)).toNat ≤ k := by omega
    have heq : (fun ω ↦ Papers.arxiv_2307_05287.histAt (fun m ↦ z m ω) ((k : ℤ) - (j : ℤ))) =
        z ((k : ℤ) - (j : ℤ)).toNat := funext fun _ ↦ ite_eq_right hle
    exact heq ▸ hz.stronglyMeasurable_le hkj

/-! ### 2. Composite Finite-Sum Problem and Standing Assumptions -/

/-- Finite-sum smooth coupling function `H(x, y) = (1 / n) * ∑ i : Fin n, H_i i x y`. -/
noncomputable def finiteSumCoupling {n : ℕ} {Ex Ey : Type*}
    (H_i : Fin n → Ex → Ey → ℝ) (x : Ex) (y : Ey) : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, H_i i x y

/-- Definitional unfolding of `finiteSumCoupling`. -/
theorem finiteSumCoupling_def {n : ℕ} {Ex Ey : Type*}
    (H_i : Fin n → Ex → Ey → ℝ) (x : Ex) (y : Ey) :
    finiteSumCoupling H_i x y = (1 / (n : ℝ)) * ∑ i : Fin n, H_i i x y := by rfl

@[simp, grind =] theorem finiteSumCoupling_apply {n : ℕ} {Ex Ey : Type*}
    (H_i : Fin n → Ex → Ey → ℝ) (x : Ex) (y : Ey) :
    finiteSumCoupling H_i x y = (n : ℝ)⁻¹ * ∑ i : Fin n, H_i i x y := by
  rw [finiteSumCoupling_def, one_div]

/-- Extended-real two-block composite objective `Φ(x, y) = f x + (H x y : EReal) + g y`. -/
noncomputable def compositeObj {Ex Ey : Type*}
    (f : Ex → EReal) (H : Ex → Ey → ℝ) (g : Ey → EReal) (z : BlockSpace Ex Ey) : EReal :=
  f z.fst + (H z.fst z.snd : EReal) + g z.snd

/-- Definitional unfolding of `compositeObj`. -/
theorem compositeObj_def {Ex Ey : Type*}
    (f : Ex → EReal) (H : Ex → Ey → ℝ) (g : Ey → EReal) (z : BlockSpace Ex Ey) :
    compositeObj f H g z = f z.fst + (H z.fst z.snd : EReal) + g z.snd := by rfl

@[simp, grind =] theorem compositeObj_apply {Ex Ey : Type*}
    (f : Ex → EReal) (H : Ex → Ey → ℝ) (g : Ey → EReal) (x : Ex) (y : Ey) :
    compositeObj f H g (mkBlock x y) = f x + (H x y : EReal) + g y := by rfl

/-- When `f` and `g` never take the value `⊥`, `compositeObj f H g z ≠ ⊥` for every `z`. -/
theorem compositeObj_ne_bot {Ex Ey : Type*} {f : Ex → EReal} {H : Ex → Ey → ℝ} {g : Ey → EReal}
    (hf : ∀ x, f x ≠ ⊥) (hg : ∀ y, g y ≠ ⊥) (z : BlockSpace Ex Ey) :
    compositeObj f H g z ≠ ⊥ := by
  rw [compositeObj_def]
  have h1 : f z.fst + (H z.fst z.snd : EReal) ≠ ⊥ :=
    fun h ↦ (EReal.add_eq_bot_iff.mp h).elim (hf z.fst) (EReal.coe_ne_bot _)
  exact fun h ↦ (EReal.add_eq_bot_iff.mp h).elim h1 (hg z.snd)

/-- When `f z.fst` and `g z.snd` are finite, `(compositeObj f H g z).toReal` splits as the real sum
`(f z.fst).toReal + H z.fst z.snd + (g z.snd).toReal`. -/
theorem compositeObj_toReal {Ex Ey : Type*} {f : Ex → EReal} {H : Ex → Ey → ℝ} {g : Ey → EReal}
    {z : BlockSpace Ex Ey} (hf_bot : f z.fst ≠ ⊥) (hf_top : f z.fst ≠ ⊤)
    (hg_bot : g z.snd ≠ ⊥) (hg_top : g z.snd ≠ ⊤) :
    (compositeObj f H g z).toReal = (f z.fst).toReal + H z.fst z.snd + (g z.snd).toReal := by
  have hc : compositeObj f H g z =
      (((f z.fst).toReal + H z.fst z.snd + (g z.snd).toReal : ℝ) : EReal) := by
    rw [compositeObj_def, EReal.coe_add, EReal.coe_add,
      EReal.coe_toReal hf_top hf_bot, EReal.coe_toReal hg_top hg_bot]
  rw [hc, EReal.toReal_coe]

/-- Standing structural assumptions on the two-block composite finite-sum problem
`min_{x, y} Φ(x, y) = f(x) + (1 / n) ∑_{i=1}^n H_i(x, y) + g(y)` and Bregman potentials `ϕ₁, ϕ₂`
on complete real inner product spaces `Ex` and `Ey`. -/
structure StandingAssumptions (n : ℕ) (Ex Ey : Type*)
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey] where
  /-- Nonsmooth first-block regularizer `f : Ex → (-∞, +∞]`. -/
  f : Ex → EReal
  /-- Nonsmooth second-block regularizer `g : Ey → (-∞, +∞]`. -/
  g : Ey → EReal
  /-- Component coupling functions `H_i : Ex → Ey → ℝ` (`i ∈ Fin n`). -/
  hTerm : Fin n → Ex → Ey → ℝ
  /-- Partial gradient `∇_x H_i(x, y)` of the `i`-th coupling component with respect to `x`. -/
  gradHX : Fin n → Ex → Ey → Ex
  /-- Partial gradient `∇_y H_i(x, y)` of the `i`-th coupling component with respect to `y`. -/
  gradHY : Fin n → Ex → Ey → Ey
  /-- First-block Bregman kernel `ϕ₁ : Ex → ℝ`. -/
  ϕ₁ : Ex → ℝ
  /-- Second-block Bregman kernel `ϕ₂ : Ey → ℝ`. -/
  ϕ₂ : Ey → ℝ
  /-- Gradient map `∇ϕ₁ : Ex → Ex` of the first Bregman kernel. -/
  gradPhi₁ : Ex → Ex
  /-- Gradient map `∇ϕ₂ : Ey → Ey` of the second Bregman kernel. -/
  gradPhi₂ : Ey → Ey
  /-- Global lower bound `Φ_low` of the composite objective `Φ`. -/
  phiLow : ℝ
  /-- Strong convexity modulus `θ₁` of `ϕ₁`. -/
  θ₁ : ℝ
  /-- Strong convexity modulus `θ₂` of `ϕ₂`. -/
  θ₂ : ℝ
  /-- Gradient Lipschitz modulus `η₁` of `∇ϕ₁`. -/
  η₁ : ℝ
  /-- Gradient Lipschitz modulus `η₂` of `∇ϕ₂`. -/
  η₂ : ℝ
  /-- Pointwise partial-gradient Lipschitz modulus `L_y(y)` of `x ↦ ∇_x H_i(x, y)`. -/
  lipY : Ey → ℝ
  /-- Pointwise partial-gradient Lipschitz modulus `L_x(x)` of `y ↦ ∇_y H_i(x, y)`. -/
  lipX : Ex → ℝ
  /-- Nonempty finite-sum index set (`n > 0`). -/
  hn : 0 < n
  /-- `f` never takes the value `-∞`. -/
  f_ne_bot : ∀ x, f x ≠ ⊥
  /-- `f` is proper (`dom f ≠ ∅`). -/
  f_proper : ∃ x, f x ≠ ⊤
  /-- `f` is lower semicontinuous. -/
  f_lsc : LowerSemicontinuous f
  /-- `g` never takes the value `-∞`. -/
  g_ne_bot : ∀ y, g y ≠ ⊥
  /-- `g` is proper (`dom g ≠ ∅`). -/
  g_proper : ∃ y, g y ≠ ⊤
  /-- `g` is lower semicontinuous. -/
  g_lsc : LowerSemicontinuous g
  /-- Joint Fréchet differentiability of each component `H_i` on `BlockSpace Ex Ey` with Riesz
  gradient `(gradHX i x y, gradHY i x y)`. -/
  hasFDerivAt_hTerm : ∀ i (z : BlockSpace Ex Ey),
    HasFDerivAt (fun w : BlockSpace Ex Ey ↦ hTerm i w.fst w.snd)
      (InnerProductSpace.toDual ℝ (BlockSpace Ex Ey)
        (mkBlock (gradHX i z.fst z.snd) (gradHY i z.fst z.snd))) z
  /-- Global lower boundedness `Φ_low ≤ Φ(z)` on `BlockSpace Ex Ey`. -/
  obj_bddBelow : ∀ z, (phiLow : EReal) ≤ compositeObj f (finiteSumCoupling hTerm) g z
  /-- Partial-gradient Lipschitz continuity of `x ↦ gradHX i x y` with modulus `L_y y`. -/
  lip_gradHX : ∀ i y x₁ x₂, ‖gradHX i x₁ y - gradHX i x₂ y‖ ≤ lipY y * ‖x₁ - x₂‖
  /-- Nonnegativity of the partial Lipschitz modulus `L_y y`. -/
  lipY_nonneg : ∀ y, 0 ≤ lipY y
  /-- Partial-gradient Lipschitz continuity of `y ↦ gradHY i x y` with modulus `lipX x`. -/
  lip_gradHY : ∀ i x y₁ y₂, ‖gradHY i x y₁ - gradHY i x y₂‖ ≤ lipX x * ‖y₁ - y₂‖
  /-- Nonnegativity of the partial Lipschitz modulus `lipX x`. -/
  lipX_nonneg : ∀ x, 0 ≤ lipX x
  /-- Local Lipschitz continuity of the joint component gradients `∇H_i` on every bounded product
  subset `B₁ × B₂` of `BlockSpace Ex Ey`. -/
  lipOn_gradHTerm : ∀ (B₁ : Set Ex) (B₂ : Set Ey),
    Bornology.IsBounded B₁ → Bornology.IsBounded B₂ →
    ∃ M > 0, ∀ i,
      ∀ z₁ ∈ {z : BlockSpace Ex Ey | z.fst ∈ B₁ ∧ z.snd ∈ B₂},
      ∀ z₂ ∈ {z : BlockSpace Ex Ey | z.fst ∈ B₁ ∧ z.snd ∈ B₂},
        ‖mkBlock (gradHX i z₁.fst z₁.snd) (gradHY i z₁.fst z₁.snd) -
          mkBlock (gradHX i z₂.fst z₂.snd) (gradHY i z₂.fst z₂.snd)‖ ≤ M * ‖z₁ - z₂‖
  /-- Strict positivity of `θ₁`. -/
  θ₁_pos : 0 < θ₁
  /-- Strict positivity of `θ₂`. -/
  θ₂_pos : 0 < θ₂
  /-- Nonnegativity of `η₁`. -/
  η₁_nonneg : 0 ≤ η₁
  /-- Nonnegativity of `η₂`. -/
  η₂_nonneg : 0 ≤ η₂
  /-- Global gradient relation `HasGradientAt ϕ₁ (gradPhi₁ x) x`. -/
  hasGradientAt_ϕ₁ : ∀ x, HasGradientAt ϕ₁ (gradPhi₁ x) x
  /-- Global gradient relation `HasGradientAt ϕ₂ (gradPhi₂ y) y`. -/
  hasGradientAt_ϕ₂ : ∀ y, HasGradientAt ϕ₂ (gradPhi₂ y) y
  /-- `θ₁`-strong convexity of `ϕ₁` on `Set.univ`. -/
  strongConvex_ϕ₁ : StrongConvexOn Set.univ θ₁ ϕ₁
  /-- `θ₂`-strong convexity of `ϕ₂` on `Set.univ`. -/
  strongConvex_ϕ₂ : StrongConvexOn Set.univ θ₂ ϕ₂
  /-- Global `η₁`-Lipschitz continuity of `gradPhi₁`. -/
  lip_gradPhi₁ : ∀ x₁ x₂, ‖gradPhi₁ x₁ - gradPhi₁ x₂‖ ≤ η₁ * ‖x₁ - x₂‖
  /-- Global `η₂`-Lipschitz continuity of `gradPhi₂`. -/
  lip_gradPhi₂ : ∀ y₁ y₂, ‖gradPhi₂ y₁ - gradPhi₂ y₂‖ ≤ η₂ * ‖y₁ - y₂‖

namespace StandingAssumptions

section Calculus

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  (P : StandingAssumptions n Ex Ey)

/-- Full finite-sum coupling `H(x, y) = (1 / n) ∑_{i=1}^n H_i(x, y)`. -/
noncomputable def fullH (x : Ex) (y : Ey) : ℝ := finiteSumCoupling P.hTerm x y

/-- Definitional unfolding of `StandingAssumptions.fullH`. -/
theorem fullH_def (x : Ex) (y : Ey) : P.fullH x y = finiteSumCoupling P.hTerm x y := by rfl

@[simp, grind =] theorem fullH_apply (x : Ex) (y : Ey) :
    P.fullH x y = (n : ℝ)⁻¹ * ∑ i : Fin n, P.hTerm i x y := finiteSumCoupling_apply P.hTerm x y

/-- Full partial gradient `∇_x H(x, y) = (1 / n) • ∑_{i=1}^n ∇_x H_i(x, y)`. -/
noncomputable def fullGradHX (x : Ex) (y : Ey) : Ex := (1 / (n : ℝ)) • ∑ i : Fin n, P.gradHX i x y

/-- Definitional unfolding of `StandingAssumptions.fullGradHX`. -/
theorem fullGradHX_def (x : Ex) (y : Ey) :
    P.fullGradHX x y = (1 / (n : ℝ)) • ∑ i : Fin n, P.gradHX i x y := by rfl

@[simp, grind =] theorem fullGradHX_apply (x : Ex) (y : Ey) :
    P.fullGradHX x y = (n : ℝ)⁻¹ • ∑ i : Fin n, P.gradHX i x y := by rw [fullGradHX_def, one_div]

/-- Full partial gradient `∇_y H(x, y) = (1 / n) • ∑_{i=1}^n ∇_y H_i(x, y)`. -/
noncomputable def fullGradHY (x : Ex) (y : Ey) : Ey := (1 / (n : ℝ)) • ∑ i : Fin n, P.gradHY i x y

/-- Definitional unfolding of `StandingAssumptions.fullGradHY`. -/
theorem fullGradHY_def (x : Ex) (y : Ey) :
    P.fullGradHY x y = (1 / (n : ℝ)) • ∑ i : Fin n, P.gradHY i x y := by rfl

@[simp, grind =] theorem fullGradHY_apply (x : Ex) (y : Ey) :
    P.fullGradHY x y = (n : ℝ)⁻¹ • ∑ i : Fin n, P.gradHY i x y := by rw [fullGradHY_def, one_div]

/-- Full composite objective `Φ(z) = f(z.fst) + H(z.fst, z.snd) + g(z.snd)`. -/
noncomputable def fullObj (z : BlockSpace Ex Ey) : EReal := compositeObj P.f P.fullH P.g z

/-- Definitional unfolding of `StandingAssumptions.fullObj`. -/
theorem fullObj_def (z : BlockSpace Ex Ey) : P.fullObj z = compositeObj P.f P.fullH P.g z := by rfl

@[simp, grind =] theorem fullObj_apply (x : Ex) (y : Ey) :
    P.fullObj (mkBlock x y) = P.f x + (P.fullH x y : EReal) + P.g y := by rfl

/-- `P.fullObj z` never takes the value `⊥`. -/
theorem fullObj_ne_bot (z : BlockSpace Ex Ey) : P.fullObj z ≠ ⊥ :=
  compositeObj_ne_bot P.f_ne_bot P.g_ne_bot z

/-- Global lower bound `(P.phiLow : EReal) ≤ P.fullObj z`. -/
theorem fullObj_bddBelow (z : BlockSpace Ex Ey) : (P.phiLow : EReal) ≤ P.fullObj z :=
  P.obj_bddBelow z

end Calculus

section BlockHelpers

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]

private noncomputable def inlBlockCLM : Ex →L[ℝ] BlockSpace Ex Ey :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ mkBlock x 0
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [mkBlock]
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [mkBlock] }
    1 fun x ↦ by
      have hsq : ‖mkBlock x (0 : Ey)‖ ^ 2 = ‖x‖ ^ 2 := by simp
      simp [show ‖mkBlock x (0 : Ey)‖ = ‖x‖ by
        nlinarith [norm_nonneg (mkBlock x (0 : Ey)), norm_nonneg x]]

private noncomputable def inrBlockCLM : Ey →L[ℝ] BlockSpace Ex Ey :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ mkBlock 0 y
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [mkBlock]
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [mkBlock] }
    1 fun y ↦ by
      have hsq : ‖mkBlock (0 : Ex) y‖ ^ 2 = ‖y‖ ^ 2 := by simp
      simp [show ‖mkBlock (0 : Ex) y‖ = ‖y‖ by
        nlinarith [norm_nonneg (mkBlock (0 : Ex) y), norm_nonneg y]]

private lemma hasFDerivAt_mkBlock_left (x : Ex) (y : Ey) :
    HasFDerivAt (fun x' : Ex ↦ mkBlock x' y) inlBlockCLM x := by
  have heq : (fun x' : Ex ↦ mkBlock x' y) = fun x' : Ex ↦ inlBlockCLM x' + mkBlock (0 : Ex) y := by
    ext x'; apply WithLp.ofLp_injective 2; ext <;> simp [inlBlockCLM, mkBlock]
  exact heq ▸ inlBlockCLM.hasFDerivAt.add_const _

private lemma hasFDerivAt_mkBlock_right (x : Ex) (y : Ey) :
    HasFDerivAt (fun y' : Ey ↦ mkBlock x y') inrBlockCLM y := by
  have heq : (fun y' : Ey ↦ mkBlock x y') = fun y' : Ey ↦ inrBlockCLM y' + mkBlock x (0 : Ey) := by
    ext y'; apply WithLp.ofLp_injective 2; ext <;> simp [inrBlockCLM, mkBlock]
  exact heq ▸ inrBlockCLM.hasFDerivAt.add_const _

private lemma fst_sum_block (gX : Fin n → Ex) (gY : Fin n → Ey) :
    (∑ i : Fin n, mkBlock (gX i) (gY i)).fst = ∑ i : Fin n, gX i :=
  map_sum (WithLp.fstₗ 2 ℝ Ex Ey) _ _

private lemma snd_sum_block (gX : Fin n → Ex) (gY : Fin n → Ey) :
    (∑ i : Fin n, mkBlock (gX i) (gY i)).snd = ∑ i : Fin n, gY i :=
  map_sum (WithLp.sndₗ 2 ℝ Ex Ey) _ _

end BlockHelpers

section CalculusProps

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  (P : StandingAssumptions n Ex Ey)

/-- Partial gradient of `H_i` with respect to `x` for fixed `y`. -/
theorem hasGradientAt_hTerm_fst (i : Fin n) (x : Ex) (y : Ey) :
    HasGradientAt (fun x' : Ex ↦ P.hTerm i x' y) (P.gradHX i x y) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((P.hasFDerivAt_hTerm i (mkBlock x y)).comp x
    (hasFDerivAt_mkBlock_left x y)).congr_fderiv ?_
  ext v; simp [inlBlockCLM]

/-- Partial gradient of `H_i` with respect to `y` for fixed `x`. -/
theorem hasGradientAt_hTerm_snd (i : Fin n) (x : Ex) (y : Ey) :
    HasGradientAt (fun y' : Ey ↦ P.hTerm i x y') (P.gradHY i x y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((P.hasFDerivAt_hTerm i (mkBlock x y)).comp y
    (hasFDerivAt_mkBlock_right x y)).congr_fderiv ?_
  ext v; simp [inrBlockCLM]

/-- Joint Fréchet derivative of the finite-sum coupling `P.fullH` on `BlockSpace Ex Ey`. -/
theorem hasFDerivAt_fullH (z : BlockSpace Ex Ey) :
    HasFDerivAt (fun w : BlockSpace Ex Ey ↦ P.fullH w.fst w.snd)
      (InnerProductSpace.toDual ℝ (BlockSpace Ex Ey)
        (mkBlock (P.fullGradHX z.fst z.snd) (P.fullGradHY z.fst z.snd))) z := by
  have hsum : HasFDerivAt (fun w : BlockSpace Ex Ey ↦ ∑ i ∈ Finset.univ, P.hTerm i w.fst w.snd)
      (∑ i ∈ Finset.univ, InnerProductSpace.toDual ℝ (BlockSpace Ex Ey)
        (mkBlock (P.gradHX i z.fst z.snd) (P.gradHY i z.fst z.snd))) z :=
    HasFDerivAt.fun_sum fun i _ ↦ P.hasFDerivAt_hTerm i z
  refine (hsum.const_mul (1 / (n : ℝ))).congr_fderiv ?_; ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, toDual_apply_apply, smul_eq_mul, WithLp.prod_inner_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd, mkBlock_fst, mkBlock_snd, fullGradHX_def, fullGradHY_def,
    real_inner_smul_left, sum_inner, Finset.mul_sum, mul_add, Finset.sum_add_distrib]

/-- Partial gradient of `P.fullH` with respect to `x` for fixed `y`. -/
theorem hasGradientAt_fullH_fst (x : Ex) (y : Ey) :
    HasGradientAt (fun x' : Ex ↦ P.fullH x' y) (P.fullGradHX x y) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((P.hasFDerivAt_fullH (mkBlock x y)).comp x (hasFDerivAt_mkBlock_left x y)).congr_fderiv ?_
  ext v; simp [inlBlockCLM, real_inner_smul_left, sum_inner]

/-- Partial gradient of `P.fullH` with respect to `y` for fixed `x`. -/
theorem hasGradientAt_fullH_snd (x : Ex) (y : Ey) :
    HasGradientAt (fun y' : Ey ↦ P.fullH x y') (P.fullGradHY x y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((P.hasFDerivAt_fullH (mkBlock x y)).comp y
    (hasFDerivAt_mkBlock_right x y)).congr_fderiv ?_
  ext v; simp [inrBlockCLM, real_inner_smul_left, sum_inner]

private lemma norm_inv_sum_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 0 < n) {B : ℝ} {g : Fin n → F} (hg : ∀ i, ‖g i‖ ≤ B) :
    ‖(1 / (n : ℝ)) • ∑ i : Fin n, g i‖ ≤ B := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / (n : ℝ)) * ‖∑ i : Fin n, g i‖
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ‖g i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hg i) (by positivity)
    _ = B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

/-- Partial-gradient Lipschitz continuity of `P.fullGradHX` in `x` with modulus `P.lipY y`. -/
theorem lip_fullGradHX (y : Ey) (x₁ x₂ : Ex) :
    ‖P.fullGradHX x₁ y - P.fullGradHX x₂ y‖ ≤ P.lipY y * ‖x₁ - x₂‖ := by
  rw [fullGradHX_def, fullGradHX_def, ← smul_sub, ← Finset.sum_sub_distrib]
  exact norm_inv_sum_le P.hn fun i ↦ P.lip_gradHX i y x₁ x₂

/-- Partial-gradient Lipschitz continuity of `P.fullGradHY` in `y` with modulus `P.lipX x`. -/
theorem lip_fullGradHY (x : Ex) (y₁ y₂ : Ey) :
    ‖P.fullGradHY x y₁ - P.fullGradHY x y₂‖ ≤ P.lipX x * ‖y₁ - y₂‖ := by
  rw [fullGradHY_def, fullGradHY_def, ← smul_sub, ← Finset.sum_sub_distrib]
  exact norm_inv_sum_le P.hn fun i ↦ P.lip_gradHY i x y₁ y₂

/-- If every component gradient `(gradHX i, gradHY i)` is `M`-Lipschitz between `z₁` and `z₂`, then
the full coupling gradient `(fullGradHX, fullGradHY)` and its coordinate blocks `fullGradHX` and
`fullGradHY` satisfy the same `M`-Lipschitz bound. -/
theorem norm_fullGradH_sub_le_of_forall {M : ℝ} {z₁ z₂ : BlockSpace Ex Ey}
    (h_i : ∀ i, ‖mkBlock (P.gradHX i z₁.fst z₁.snd) (P.gradHY i z₁.fst z₁.snd) -
      mkBlock (P.gradHX i z₂.fst z₂.snd) (P.gradHY i z₂.fst z₂.snd)‖ ≤ M * ‖z₁ - z₂‖) :
    ‖mkBlock (P.fullGradHX z₁.fst z₁.snd) (P.fullGradHY z₁.fst z₁.snd) -
        mkBlock (P.fullGradHX z₂.fst z₂.snd) (P.fullGradHY z₂.fst z₂.snd)‖ ≤ M * ‖z₁ - z₂‖ ∧
      ‖P.fullGradHX z₁.fst z₁.snd - P.fullGradHX z₂.fst z₂.snd‖ ≤ M * ‖z₁ - z₂‖ ∧
      ‖P.fullGradHY z₁.fst z₁.snd - P.fullGradHY z₂.fst z₂.snd‖ ≤ M * ‖z₁ - z₂‖ := by
  have hblock_eq : mkBlock (P.fullGradHX z₁.fst z₁.snd) (P.fullGradHY z₁.fst z₁.snd) -
      mkBlock (P.fullGradHX z₂.fst z₂.snd) (P.fullGradHY z₂.fst z₂.snd) =
      (1 / (n : ℝ)) • ∑ i : Fin n,
        (mkBlock (P.gradHX i z₁.fst z₁.snd) (P.gradHY i z₁.fst z₁.snd) -
          mkBlock (P.gradHX i z₂.fst z₂.snd) (P.gradHY i z₂.fst z₂.snd)) := by
    apply WithLp.ofLp_injective 2; ext
    · simp only [WithLp.ofLp_fst, WithLp.sub_fst, WithLp.smul_fst, mkBlock_fst,
        fullGradHX_def, ← smul_sub, ← Finset.sum_sub_distrib, one_div]
      rw [← fst_sum_block (fun i ↦ P.gradHX i z₁.fst z₁.snd - P.gradHX i z₂.fst z₂.snd)
        (fun i ↦ P.gradHY i z₁.fst z₁.snd - P.gradHY i z₂.fst z₂.snd)]; rfl
    · simp only [WithLp.ofLp_snd, WithLp.sub_snd, WithLp.smul_snd, mkBlock_snd,
        fullGradHY_def, ← smul_sub, ← Finset.sum_sub_distrib, one_div]
      rw [← snd_sum_block (fun i ↦ P.gradHX i z₁.fst z₁.snd - P.gradHX i z₂.fst z₂.snd)
        (fun i ↦ P.gradHY i z₁.fst z₁.snd - P.gradHY i z₂.fst z₂.snd)]; rfl
  have hjoint : ‖mkBlock (P.fullGradHX z₁.fst z₁.snd) (P.fullGradHY z₁.fst z₁.snd) -
      mkBlock (P.fullGradHX z₂.fst z₂.snd) (P.fullGradHY z₂.fst z₂.snd)‖ ≤ M * ‖z₁ - z₂‖ :=
    hblock_eq ▸ norm_inv_sum_le P.hn h_i
  exact ⟨hjoint, (norm_fst_le_block _).trans hjoint, (norm_snd_le_block _).trans hjoint⟩

/-- Bounded-set Lipschitz continuity of the full coupling gradient `(fullGradHX, fullGradHY)` and
its partial components `fullGradHX`, `fullGradHY` with the same constant `M > 0` from
`P.lipOn_gradHTerm`. -/
theorem lipOn_fullGradH {B₁ : Set Ex} {B₂ : Set Ey}
    (hB₁ : Bornology.IsBounded B₁) (hB₂ : Bornology.IsBounded B₂) :
    ∃ M > 0, ∀ z₁ ∈ {z : BlockSpace Ex Ey | z.fst ∈ B₁ ∧ z.snd ∈ B₂},
      ∀ z₂ ∈ {z : BlockSpace Ex Ey | z.fst ∈ B₁ ∧ z.snd ∈ B₂},
        (∀ i, ‖mkBlock (P.gradHX i z₁.fst z₁.snd) (P.gradHY i z₁.fst z₁.snd) -
            mkBlock (P.gradHX i z₂.fst z₂.snd) (P.gradHY i z₂.fst z₂.snd)‖ ≤ M * ‖z₁ - z₂‖) ∧
        ‖mkBlock (P.fullGradHX z₁.fst z₁.snd) (P.fullGradHY z₁.fst z₁.snd) -
            mkBlock (P.fullGradHX z₂.fst z₂.snd) (P.fullGradHY z₂.fst z₂.snd)‖ ≤ M * ‖z₁ - z₂‖ ∧
        ‖P.fullGradHX z₁.fst z₁.snd - P.fullGradHX z₂.fst z₂.snd‖ ≤ M * ‖z₁ - z₂‖ ∧
        ‖P.fullGradHY z₁.fst z₁.snd - P.fullGradHY z₂.fst z₂.snd‖ ≤ M * ‖z₁ - z₂‖ := by
  obtain ⟨M, hM_pos, hM⟩ := P.lipOn_gradHTerm B₁ B₂ hB₁ hB₂
  exact ⟨M, hM_pos, fun z₁ hz₁ z₂ hz₂ ↦
    ⟨fun i ↦ hM i z₁ hz₁ z₂ hz₂, P.norm_fullGradH_sub_le_of_forall fun i ↦ hM i z₁ hz₁ z₂ hz₂⟩⟩

/-- Continuity of the joint component gradient map `z ↦ mkBlock (gradHX i z.fst z.snd)
(gradHY i z.fst z.snd)` on `BlockSpace Ex Ey`. -/
theorem continuous_gradHTerm (i : Fin n) :
    Continuous (fun z : BlockSpace Ex Ey ↦
      mkBlock (P.gradHX i z.fst z.snd) (P.gradHY i z.fst z.snd)) := by
  rw [continuous_iff_continuousAt]; intro z₀
  obtain ⟨M, hM_pos, hM⟩ := P.lipOn_gradHTerm (Metric.ball z₀.fst 1) (Metric.ball z₀.snd 1)
    Metric.isBounded_ball Metric.isBounded_ball
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min (1 / 2) (ε / (2 * M)), lt_min (by positivity) (div_pos hε (by positivity)),
    fun z hz ↦ ?_⟩
  have hz_lt1 : ‖z - z₀‖ < 1 := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hz ((min_le_left _ _).trans (by norm_num))
  have hz₁_mem : z ∈ {w : BlockSpace Ex Ey |
      w.fst ∈ Metric.ball z₀.fst 1 ∧ w.snd ∈ Metric.ball z₀.snd 1} :=
    ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact (norm_fst_le_block (z - z₀)).trans_lt hz_lt1,
     by rw [Metric.mem_ball, dist_eq_norm]; exact (norm_snd_le_block (z - z₀)).trans_lt hz_lt1⟩
  have hz₀_mem : z₀ ∈ {w : BlockSpace Ex Ey |
      w.fst ∈ Metric.ball z₀.fst 1 ∧ w.snd ∈ Metric.ball z₀.snd 1} :=
    ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩
  have hz_eps : ‖z - z₀‖ < ε / (2 * M) := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hz (min_le_right _ _)
  rw [dist_eq_norm]
  calc ‖mkBlock (P.gradHX i z.fst z.snd) (P.gradHY i z.fst z.snd) -
          mkBlock (P.gradHX i z₀.fst z₀.snd) (P.gradHY i z₀.fst z₀.snd)‖
      ≤ M * ‖z - z₀‖ := hM i z hz₁_mem z₀ hz₀_mem
    _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hz_eps hM_pos
    _ = ε / 2 := by field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

/-- Every component coupling `w ↦ P.hTerm i w.fst w.snd` is `C¹` on `BlockSpace Ex Ey`. -/
theorem contDiff_hTerm (i : Fin n) :
    ContDiff ℝ 1 (fun w : BlockSpace Ex Ey ↦ P.hTerm i w.fst w.snd) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_,
    (InnerProductSpace.toDual ℝ (BlockSpace Ex Ey)).continuous.comp (P.continuous_gradHTerm i),
    P.hasFDerivAt_hTerm i⟩

/-- Continuity of the full coupling gradient map `z ↦ mkBlock (fullGradHX z.fst z.snd)
(fullGradHY z.fst z.snd)` on `BlockSpace Ex Ey`. -/
theorem continuous_fullGradH :
    Continuous (fun z : BlockSpace Ex Ey ↦
      mkBlock (P.fullGradHX z.fst z.snd) (P.fullGradHY z.fst z.snd)) := by
  have heq : (fun z : BlockSpace Ex Ey ↦
      mkBlock (P.fullGradHX z.fst z.snd) (P.fullGradHY z.fst z.snd)) =
      fun z ↦ (1 / (n : ℝ)) • ∑ i : Fin n,
        mkBlock (P.gradHX i z.fst z.snd) (P.gradHY i z.fst z.snd) := by
    ext z; apply WithLp.ofLp_injective 2; ext
    · simp only [WithLp.ofLp_fst, WithLp.smul_fst, mkBlock_fst, fullGradHX_apply, one_div]
      rw [← fst_sum_block (fun i ↦ P.gradHX i z.fst z.snd) (fun i ↦ P.gradHY i z.fst z.snd)]
    · simp only [WithLp.ofLp_snd, WithLp.smul_snd, mkBlock_snd, fullGradHY_apply, one_div]
      rw [← snd_sum_block (fun i ↦ P.gradHX i z.fst z.snd) (fun i ↦ P.gradHY i z.fst z.snd)]
  rw [heq]
  have hsum : Continuous (fun z : BlockSpace Ex Ey ↦
      ∑ i : Fin n, mkBlock (P.gradHX i z.fst z.snd) (P.gradHY i z.fst z.snd)) := by
    have := fun i : Fin n ↦ P.continuous_gradHTerm i; fun_prop
  exact hsum.const_smul (1 / (n : ℝ))

/-- The full finite-sum coupling `w ↦ P.fullH w.fst w.snd` is `C¹` on `BlockSpace Ex Ey`. -/
theorem contDiff_fullH : ContDiff ℝ 1 (fun w : BlockSpace Ex Ey ↦ P.fullH w.fst w.snd) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_,
    (InnerProductSpace.toDual ℝ (BlockSpace Ex Ey)).continuous.comp P.continuous_fullGradH,
    P.hasFDerivAt_fullH⟩

private lemma continuous_of_lip {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {g : E → F} {η : ℝ} (hη : 0 ≤ η) (hlip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ η * ‖x₁ - x₂‖) :
    Continuous g := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε / (η + 1), div_pos hε (by linarith), fun x' hx' ↦ ?_⟩
  rw [dist_eq_norm] at hx' ⊢
  calc ‖g x' - g x‖ ≤ η * ‖x' - x‖ := hlip x' x
    _ ≤ (η + 1) * ‖x' - x‖ := by nlinarith [norm_nonneg (x' - x)]
    _ < (η + 1) * (ε / (η + 1)) := mul_lt_mul_of_pos_left hx' (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- The first Bregman potential `P.ϕ₁` is `C¹` on `Ex`. -/
theorem contDiff_ϕ₁ : ContDiff ℝ 1 P.ϕ₁ :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_,
    (InnerProductSpace.toDual ℝ Ex).continuous.comp (continuous_of_lip P.η₁_nonneg P.lip_gradPhi₁),
    fun x ↦ (P.hasGradientAt_ϕ₁ x).hasFDerivAt⟩

/-- The second Bregman potential `P.ϕ₂` is `C¹` on `Ey`. -/
theorem contDiff_ϕ₂ : ContDiff ℝ 1 P.ϕ₂ :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_,
    (InnerProductSpace.toDual ℝ Ey).continuous.comp (continuous_of_lip P.η₂_nonneg P.lip_gradPhi₂),
    fun y ↦ (P.hasGradientAt_ϕ₂ y).hasFDerivAt⟩

/-- Explicit formula `bregmanDivergence P.ϕ₁ x x' = P.ϕ₁ x - P.ϕ₁ x' - ⟪P.gradPhi₁ x', x - x'⟫`. -/
theorem bregmanDivergence_ϕ₁_eq (x x' : Ex) :
    bregmanDivergence P.ϕ₁ x x' = P.ϕ₁ x - P.ϕ₁ x' - ⟪P.gradPhi₁ x', x - x'⟫ := by
  rw [(P.hasGradientAt_ϕ₁ x').hasFDerivAt.bregmanDivergence_eq, toDual_apply_apply]

/-- Explicit formula `bregmanDivergence P.ϕ₂ y y' = P.ϕ₂ y - P.ϕ₂ y' - ⟪P.gradPhi₂ y', y - y'⟫`. -/
theorem bregmanDivergence_ϕ₂_eq (y y' : Ey) :
    bregmanDivergence P.ϕ₂ y y' = P.ϕ₂ y - P.ϕ₂ y' - ⟪P.gradPhi₂ y', y - y'⟫ := by
  rw [(P.hasGradientAt_ϕ₂ y').hasFDerivAt.bregmanDivergence_eq, toDual_apply_apply]

/-- Quadratic lower bound `(P.θ₁ / 2) * ‖x - x'‖ ^ 2 ≤ bregmanDivergence P.ϕ₁ x x'`. -/
theorem bregmanDivergence_ϕ₁_ge (x x' : Ex) :
    P.θ₁ / 2 * ‖x - x'‖ ^ 2 ≤ bregmanDivergence P.ϕ₁ x x' := by
  have h := StrongConvexOn.add_add_le_of_hasFDerivWithinAt P.strongConvex_ϕ₁ (mem_univ x')
    (mem_univ x) (P.hasGradientAt_ϕ₁ x').hasFDerivAt.hasFDerivWithinAt
  rw [(P.hasGradientAt_ϕ₁ x').hasFDerivAt.bregmanDivergence_eq]; linarith

/-- Quadratic lower bound `(P.θ₂ / 2) * ‖y - y'‖ ^ 2 ≤ bregmanDivergence P.ϕ₂ y y'`. -/
theorem bregmanDivergence_ϕ₂_ge (y y' : Ey) :
    P.θ₂ / 2 * ‖y - y'‖ ^ 2 ≤ bregmanDivergence P.ϕ₂ y y' := by
  have h := StrongConvexOn.add_add_le_of_hasFDerivWithinAt P.strongConvex_ϕ₂ (mem_univ y')
    (mem_univ y) (P.hasGradientAt_ϕ₂ y').hasFDerivAt.hasFDerivWithinAt
  rw [(P.hasGradientAt_ϕ₂ y').hasFDerivAt.bregmanDivergence_eq]; linarith

end CalculusProps

end StandingAssumptions

/-! ### 3. Algorithm 3.1 (STiBPALM) and Assumption 3.2 -/

/-- Inertial extrapolation sequences and uniform upper bounds for the two-step inertial Bregman
proximal alternating linearized minimization (STiBPALM) algorithm. -/
structure InertialSchedule where
  /-- First-step extrapolation sequence `{γ_{1k}}` for `u_k`. -/
  γ₁seq : ℕ → ℝ
  /-- First-step extrapolation sequence `{μ_{1k}}` for `v_k`. -/
  μ₁seq : ℕ → ℝ
  /-- Second-step extrapolation sequence `{γ_{2k}}` for `u_k`. -/
  γ₂seq : ℕ → ℝ
  /-- Second-step extrapolation sequence `{μ_{2k}}` for `v_k`. -/
  μ₂seq : ℕ → ℝ
  /-- First-step proximal inertial sequence `{α_{1k}}` for the `x`-subproblem. -/
  α₁seq : ℕ → ℝ
  /-- First-step proximal inertial sequence `{β_{1k}}` for the `y`-subproblem. -/
  β₁seq : ℕ → ℝ
  /-- Second-step proximal inertial sequence `{α_{2k}}` for the `x`-subproblem. -/
  α₂seq : ℕ → ℝ
  /-- Second-step proximal inertial sequence `{β_{2k}}` for the `y`-subproblem. -/
  β₂seq : ℕ → ℝ
  /-- Uniform upper bound `γ₁` for `γ₁seq` and `μ₁seq`. -/
  γ₁ : ℝ
  /-- Uniform upper bound `γ₂` for `γ₂seq` and `μ₂seq`. -/
  γ₂ : ℝ
  /-- Uniform upper bound `α₁` for `α₁seq` and `β₁seq`. -/
  α₁ : ℝ
  /-- Uniform upper bound `α₂` for `α₂seq` and `β₂seq`. -/
  α₂ : ℝ
  /-- Nonnegativity `0 ≤ γ₁`. -/
  γ₁_nonneg : 0 ≤ γ₁
  /-- Nonnegativity `0 ≤ γ₂`. -/
  γ₂_nonneg : 0 ≤ γ₂
  /-- Nonnegativity `0 ≤ α₁`. -/
  α₁_nonneg : 0 ≤ α₁
  /-- Nonnegativity `0 ≤ α₂`. -/
  α₂_nonneg : 0 ≤ α₂
  /-- Range condition `γ₁seq k ∈ [0, γ₁]`. -/
  γ₁seq_mem : ∀ k, γ₁seq k ∈ Set.Icc 0 γ₁
  /-- Range condition `μ₁seq k ∈ [0, γ₁]`. -/
  μ₁seq_mem : ∀ k, μ₁seq k ∈ Set.Icc 0 γ₁
  /-- Range condition `γ₂seq k ∈ [0, γ₂]`. -/
  γ₂seq_mem : ∀ k, γ₂seq k ∈ Set.Icc 0 γ₂
  /-- Range condition `μ₂seq k ∈ [0, γ₂]`. -/
  μ₂seq_mem : ∀ k, μ₂seq k ∈ Set.Icc 0 γ₂
  /-- Range condition `α₁seq k ∈ [0, α₁]`. -/
  α₁seq_mem : ∀ k, α₁seq k ∈ Set.Icc 0 α₁
  /-- Range condition `β₁seq k ∈ [0, α₁]`. -/
  β₁seq_mem : ∀ k, β₁seq k ∈ Set.Icc 0 α₁
  /-- Range condition `α₂seq k ∈ [0, α₂]`. -/
  α₂seq_mem : ∀ k, α₂seq k ∈ Set.Icc 0 α₂
  /-- Range condition `β₂seq k ∈ [0, α₂]`. -/
  β₂seq_mem : ∀ k, β₂seq k ∈ Set.Icc 0 α₂

section Extrapolation

private lemma norm_two_step_combo_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c₁ c₂ b₁ b₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hb₁ : c₁ ≤ b₁) (hb₂ : c₂ ≤ b₂)
    (v₁ v₂ : E) : ‖c₁ • v₁ + c₂ • v₂‖ ≤ b₁ * ‖v₁‖ + b₂ * ‖v₂‖ := by
  calc ‖c₁ • v₁ + c₂ • v₂‖ ≤ ‖c₁ • v₁‖ + ‖c₂ • v₂‖ := norm_add_le _ _
    _ = c₁ * ‖v₁‖ + c₂ * ‖v₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
    _ ≤ b₁ * ‖v₁‖ + b₂ * ‖v₂‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hb₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hb₂ (norm_nonneg _))

private lemma norm_two_step_combo_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c₁ c₂ b₁ b₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hb₁ : c₁ ≤ b₁) (hb₂ : c₂ ≤ b₂)
    (v₁ v₂ : E) : ‖c₁ • v₁ + c₂ • v₂‖ ^ 2 ≤ 2 * b₁ ^ 2 * ‖v₁‖ ^ 2 + 2 * b₂ ^ 2 * ‖v₂‖ ^ 2 := by
  have hle := norm_two_step_combo_le hc₁ hc₂ hb₁ hb₂ v₁ v₂
  have hsq := sq_le_sq' (by linarith [norm_nonneg (c₁ • v₁ + c₂ • v₂)]) hle
  set a := b₁ * ‖v₁‖; set b := b₂ * ‖v₂‖
  calc ‖c₁ • v₁ + c₂ • v₂‖ ^ 2 ≤ (a + b) ^ 2 := hsq
    _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    _ = 2 * b₁ ^ 2 * ‖v₁‖ ^ 2 + 2 * b₂ ^ 2 * ‖v₂‖ ^ 2 := by simp only [a, b]; ring

section ExtrapX

variable {Ex : Type*} [SeminormedAddCommGroup Ex] [NormedSpace ℝ Ex]

/-- Two-step extrapolated `x`-point `u_k` using boundary-clamped `histAt`. -/
def extrapX (sched : InertialSchedule) (x : ℕ → Ex) (k : ℕ) : Ex :=
  x k + sched.γ₁seq k • (x k - histAt x ((k : ℤ) - 1)) +
    sched.γ₂seq k • (histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2))

/-- Definitional unfolding of `extrapX`. -/
theorem extrapX_def (sched : InertialSchedule) (x : ℕ → Ex) (k : ℕ) :
    extrapX sched x k = x k + sched.γ₁seq k • (x k - histAt x ((k : ℤ) - 1)) +
      sched.γ₂seq k • (histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)) := by rfl

@[simp, grind =] theorem extrapX_zero (sched : InertialSchedule) (x : ℕ → Ex) :
    extrapX sched x 0 = x 0 := by simp [extrapX]

/-- Norm bound `‖u_k - x_k‖ ≤ γ₁ * ‖x_k - x_{k-1}‖ + γ₂ * ‖x_{k-1} - x_{k-2}‖`. -/
theorem norm_extrapX_sub_le (sched : InertialSchedule) (x : ℕ → Ex) (k : ℕ) :
    ‖extrapX sched x k - x k‖ ≤ sched.γ₁ * ‖x k - histAt x ((k : ℤ) - 1)‖ +
      sched.γ₂ * ‖histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)‖ := by
  rw [show extrapX sched x k - x k = sched.γ₁seq k • (x k - histAt x ((k : ℤ) - 1)) +
      sched.γ₂seq k • (histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)) by rw [extrapX_def]; abel]
  exact norm_two_step_combo_le (sched.γ₁seq_mem k).1 (sched.γ₂seq_mem k).1
    (sched.γ₁seq_mem k).2 (sched.γ₂seq_mem k).2 _ _

/-- Squared-norm bound for `u_k - x_k` in terms of `γ₁` and `γ₂`. -/
theorem norm_extrapX_sub_sq_le (sched : InertialSchedule) (x : ℕ → Ex) (k : ℕ) :
    ‖extrapX sched x k - x k‖ ^ 2 ≤ 2 * sched.γ₁ ^ 2 * ‖x k - histAt x ((k : ℤ) - 1)‖ ^ 2 +
      2 * sched.γ₂ ^ 2 * ‖histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)‖ ^ 2 := by
  rw [show extrapX sched x k - x k = sched.γ₁seq k • (x k - histAt x ((k : ℤ) - 1)) +
      sched.γ₂seq k • (histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)) by rw [extrapX_def]; abel]
  exact norm_two_step_combo_sq_le (sched.γ₁seq_mem k).1 (sched.γ₂seq_mem k).1
    (sched.γ₁seq_mem k).2 (sched.γ₂seq_mem k).2 _ _

/-- Sequence-level squared-norm bound for `u_k - x_k` in terms of `γ₁seq k` and `γ₂seq k`. -/
theorem norm_extrapX_sub_sq_le_seq (sched : InertialSchedule) (x : ℕ → Ex) (k : ℕ) :
    ‖extrapX sched x k - x k‖ ^ 2 ≤
      2 * (sched.γ₁seq k) ^ 2 * ‖x k - histAt x ((k : ℤ) - 1)‖ ^ 2 +
        2 * (sched.γ₂seq k) ^ 2 * ‖histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)‖ ^ 2 := by
  rw [show extrapX sched x k - x k = sched.γ₁seq k • (x k - histAt x ((k : ℤ) - 1)) +
      sched.γ₂seq k • (histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)) by rw [extrapX_def]; abel]
  exact norm_two_step_combo_sq_le (sched.γ₁seq_mem k).1 (sched.γ₂seq_mem k).1 le_rfl le_rfl _ _

end ExtrapX

section ExtrapY

variable {Ey : Type*} [SeminormedAddCommGroup Ey] [NormedSpace ℝ Ey]

/-- Two-step extrapolated `y`-point `v_k` using boundary-clamped `histAt`. -/
def extrapY (sched : InertialSchedule) (y : ℕ → Ey) (k : ℕ) : Ey :=
  y k + sched.μ₁seq k • (y k - histAt y ((k : ℤ) - 1)) +
    sched.μ₂seq k • (histAt y ((k : ℤ) - 1) - histAt y ((k : ℤ) - 2))

/-- Definitional unfolding of `extrapY`. -/
theorem extrapY_def (sched : InertialSchedule) (y : ℕ → Ey) (k : ℕ) :
    extrapY sched y k = y k + sched.μ₁seq k • (y k - histAt y ((k : ℤ) - 1)) +
      sched.μ₂seq k • (histAt y ((k : ℤ) - 1) - histAt y ((k : ℤ) - 2)) := by rfl

@[simp, grind =] theorem extrapY_zero (sched : InertialSchedule) (y : ℕ → Ey) :
    extrapY sched y 0 = y 0 := by simp [extrapY]

/-- Norm bound `‖v_k - y_k‖ ≤ γ₁ * ‖y_k - y_{k-1}‖ + γ₂ * ‖y_{k-1} - y_{k-2}‖`. -/
theorem norm_extrapY_sub_le (sched : InertialSchedule) (y : ℕ → Ey) (k : ℕ) :
    ‖extrapY sched y k - y k‖ ≤ sched.γ₁ * ‖y k - histAt y ((k : ℤ) - 1)‖ +
      sched.γ₂ * ‖histAt y ((k : ℤ) - 1) - histAt y ((k : ℤ) - 2)‖ := by
  rw [show extrapY sched y k - y k = sched.μ₁seq k • (y k - histAt y ((k : ℤ) - 1)) +
      sched.μ₂seq k • (histAt y ((k : ℤ) - 1) - histAt y ((k : ℤ) - 2)) by rw [extrapY_def]; abel]
  exact norm_two_step_combo_le (sched.μ₁seq_mem k).1 (sched.μ₂seq_mem k).1
    (sched.μ₁seq_mem k).2 (sched.μ₂seq_mem k).2 _ _

/-- Squared-norm bound for `v_k - y_k` in terms of `γ₁` and `γ₂`. -/
theorem norm_extrapY_sub_sq_le (sched : InertialSchedule) (y : ℕ → Ey) (k : ℕ) :
    ‖extrapY sched y k - y k‖ ^ 2 ≤ 2 * sched.γ₁ ^ 2 * ‖y k - histAt y ((k : ℤ) - 1)‖ ^ 2 +
      2 * sched.γ₂ ^ 2 * ‖histAt y ((k : ℤ) - 1) - histAt y ((k : ℤ) - 2)‖ ^ 2 := by
  rw [show extrapY sched y k - y k = sched.μ₁seq k • (y k - histAt y ((k : ℤ) - 1)) +
      sched.μ₂seq k • (histAt y ((k : ℤ) - 1) - histAt y ((k : ℤ) - 2)) by rw [extrapY_def]; abel]
  exact norm_two_step_combo_sq_le (sched.μ₁seq_mem k).1 (sched.μ₂seq_mem k).1
    (sched.μ₁seq_mem k).2 (sched.μ₂seq_mem k).2 _ _

/-- Sequence-level squared-norm bound for `v_k - y_k` in terms of `μ₁seq k` and `μ₂seq k`. -/
theorem norm_extrapY_sub_sq_le_seq (sched : InertialSchedule) (y : ℕ → Ey) (k : ℕ) :
    ‖extrapY sched y k - y k‖ ^ 2 ≤
      2 * (sched.μ₁seq k) ^ 2 * ‖y k - histAt y ((k : ℤ) - 1)‖ ^ 2 +
        2 * (sched.μ₂seq k) ^ 2 * ‖histAt y ((k : ℤ) - 1) - histAt y ((k : ℤ) - 2)‖ ^ 2 := by
  rw [show extrapY sched y k - y k = sched.μ₁seq k • (y k - histAt y ((k : ℤ) - 1)) +
      sched.μ₂seq k • (histAt y ((k : ℤ) - 1) - histAt y ((k : ℤ) - 2)) by rw [extrapY_def]; abel]
  exact norm_two_step_combo_sq_le (sched.μ₁seq_mem k).1 (sched.μ₂seq_mem k).1 le_rfl le_rfl _ _

end ExtrapY

end Extrapolation

section STiBPALMSubproblems

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]

/-- First-block STiBPALM subproblem objective at step `k`. -/
noncomputable def stibpalmXObj (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (xSeq : ℕ → Ex) (dX : Ex) (k : ℕ) (x : Ex) : EReal :=
  P.f x + ((⟪x, dX⟫ + bregmanDivergence P.ϕ₁ x (xSeq k) +
    sched.α₁seq k * ⟪x, histAt xSeq ((k : ℤ) - 1) - xSeq k⟫ +
    sched.α₂seq k * ⟪x, histAt xSeq ((k : ℤ) - 2) - histAt xSeq ((k : ℤ) - 1)⟫ : ℝ) : EReal)

/-- Definitional unfolding of `stibpalmXObj`. -/
theorem stibpalmXObj_def (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (xSeq : ℕ → Ex) (dX : Ex) (k : ℕ) (x : Ex) :
    stibpalmXObj P sched xSeq dX k x = P.f x + ((⟪x, dX⟫ + bregmanDivergence P.ϕ₁ x (xSeq k) +
      sched.α₁seq k * ⟪x, histAt xSeq ((k : ℤ) - 1) - xSeq k⟫ +
      sched.α₂seq k *
        ⟪x, histAt xSeq ((k : ℤ) - 2) - histAt xSeq ((k : ℤ) - 1)⟫ : ℝ) : EReal) := by rfl

/-- Second-block STiBPALM subproblem objective at step `k`. -/
noncomputable def stibpalmYObj (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (ySeq : ℕ → Ey) (dY : Ey) (k : ℕ) (y : Ey) : EReal :=
  P.g y + ((⟪y, dY⟫ + bregmanDivergence P.ϕ₂ y (ySeq k) +
    sched.β₁seq k * ⟪y, histAt ySeq ((k : ℤ) - 1) - ySeq k⟫ +
    sched.β₂seq k * ⟪y, histAt ySeq ((k : ℤ) - 2) - histAt ySeq ((k : ℤ) - 1)⟫ : ℝ) : EReal)

/-- Definitional unfolding of `stibpalmYObj`. -/
theorem stibpalmYObj_def (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (ySeq : ℕ → Ey) (dY : Ey) (k : ℕ) (y : Ey) :
    stibpalmYObj P sched ySeq dY k y = P.g y + ((⟪y, dY⟫ + bregmanDivergence P.ϕ₂ y (ySeq k) +
      sched.β₁seq k * ⟪y, histAt ySeq ((k : ℤ) - 1) - ySeq k⟫ +
      sched.β₂seq k *
        ⟪y, histAt ySeq ((k : ℤ) - 2) - histAt ySeq ((k : ℤ) - 1)⟫ : ℝ) : EReal) := by rfl

/-- Stochastic execution predicate `IsSTiBPALMRun` for a trajectory `z : ℕ → Ω → BlockSpace Ex Ey`
driven by stochastic gradient estimators `estX` and `estY` with respect to `ℱ`. -/
structure IsSTiBPALMRun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule) (ℱ : Filtration ℕ mΩ)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (estY : ℕ → Ω → Ey) : Prop where
  /-- Strong adaptedness of the iterate sequence `z` to `ℱ`. -/
  adapted_z : StronglyAdapted ℱ z
  /-- `estX k` is `ℱ (k + 1)`-strongly measurable. -/
  stronglyMeasurable_estX : ∀ k, StronglyMeasurable[ℱ (k + 1)] (estX k)
  /-- `estY k` is `ℱ (k + 1)`-strongly measurable. -/
  stronglyMeasurable_estY : ∀ k, StronglyMeasurable[ℱ (k + 1)] (estY k)
  /-- Every iterate `x_k(ω)` lies in the effective domain `dom f`. -/
  f_ne_top : ∀ k ω, P.f (z k ω).fst ≠ ⊤
  /-- Every iterate `y_k(ω)` lies in the effective domain `dom g`. -/
  g_ne_top : ∀ k ω, P.g (z k ω).snd ≠ ⊤
  /-- Global optimality of `x_{k+1}(ω)` for the `x`-subproblem at step `k`. -/
  x_opt : ∀ k ω, IsMinOn (stibpalmXObj P sched (fun m ↦ (z m ω).fst) (estX k ω) k)
    Set.univ (z (k + 1) ω).fst
  /-- Global optimality of `y_{k+1}(ω)` for the `y`-subproblem at step `k`. -/
  y_opt : ∀ k ω, IsMinOn (stibpalmYObj P sched (fun m ↦ (z m ω).snd) (estY k ω) k)
    Set.univ (z (k + 1) ω).snd

/-- First-coordinate adaptedness `StronglyAdapted ℱ (fun k ω ↦ (z k ω).fst)` of a STiBPALM run. -/
theorem IsSTiBPALMRun.adapted_fst {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : StandingAssumptions n Ex Ey} {sched : InertialSchedule} {ℱ : Filtration ℕ mΩ}
    {z : ℕ → Ω → BlockSpace Ex Ey} {estX : ℕ → Ω → Ex} {estY : ℕ → Ω → Ey}
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY) : StronglyAdapted ℱ (fun k ω ↦ (z k ω).fst) :=
  fun k ↦ (WithLp.continuous_fst 2 Ex Ey).comp_stronglyMeasurable (hrun.adapted_z k)

/-- Second-coordinate adaptedness `StronglyAdapted ℱ (fun k ω ↦ (z k ω).snd)` of a STiBPALM run. -/
theorem IsSTiBPALMRun.adapted_snd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : StandingAssumptions n Ex Ey} {sched : InertialSchedule} {ℱ : Filtration ℕ mΩ}
    {z : ℕ → Ω → BlockSpace Ex Ey} {estX : ℕ → Ω → Ex} {estY : ℕ → Ω → Ey}
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY) : StronglyAdapted ℱ (fun k ω ↦ (z k ω).snd) :=
  fun k ↦ (WithLp.continuous_snd 2 Ex Ey).comp_stronglyMeasurable (hrun.adapted_z k)

/-- Uniform upper bound `L > 0` on the partial-gradient Lipschitz moduli `L_y(y_k)`, `L_x(x_k)`,
and `L_x(x_{k+1})` along an iterate sequence `z : ℕ → Ω → BlockSpace Ex Ey`. -/
structure Assumption41 {Ω : Type*} (P : StandingAssumptions n Ex Ey)
    (z : ℕ → Ω → BlockSpace Ex Ey) (L : ℝ) : Prop where
  /-- Strict positivity `0 < L`. -/
  L_pos : 0 < L
  /-- Uniform bound `L_y(y_k) ≤ L`, `L_x(x_k) ≤ L`, and `L_x(x_{k+1}) ≤ L` for all `k, ω`. -/
  lip_le : ∀ k ω, P.lipY (z k ω).snd ≤ L ∧ P.lipX (z k ω).fst ≤ L ∧ P.lipX (z (k + 1) ω).fst ≤ L

end STiBPALMSubproblems

end Papers.arxiv_2307_05287
