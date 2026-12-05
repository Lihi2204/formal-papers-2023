module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Minimax.ParametricEnvelope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Moreau Envelope Properties and Basic Inequalities for Meta-Learning

This module formalizes the Moreau-envelope meta-learning formulation and smoothness, convexity,
strong-convexity, and implicit-gradient properties on a general real Hilbert space `H` from
Mishchenko, Hanzely, and Richtárik, *Convergence of First-Order Algorithms for Meta-Learning with
Moreau Envelopes* (`arXiv:2301.06806v1`).

## Main declarations

- **Canonical Moreau and meta-loss definitions**:
  - `Papers.arxiv_2301_06806.moreauObj`, `Papers.arxiv_2301_06806.moreauEnv`,
    `Papers.arxiv_2301_06806.moreauProx`: inner penalized objective, Moreau envelope, and proximal
    solution map `z_i(x)`, with `_def`, `moreauObj_apply`, `moreauEnv_eq_moreauObj`,
    `moreauEnv_le_moreauObj`, `moreauEnv_le_self`, `isMinOn_moreauObj_moreauProx`, and
    `eq_moreauProx_iff_isMinOn_moreauObj`.
  - `Papers.arxiv_2301_06806.metaLoss`, `Papers.arxiv_2301_06806.gradVarianceAt`: empirical
    meta-objective `F` over a task finset `S` and optimal gradient-variance measure `σ_*^2`, with
    `_def` and `_apply`.
- **Convex and nonsmooth Moreau envelope smoothness**:
  - `Papers.arxiv_2301_06806.hasGradientAt_moreauEnvelope_ereal`,
    `Papers.arxiv_2301_06806.hasLipschitzGrad_moreauEnvelope_ereal`: extended-real proper convex
    lower semicontinuous Moreau–Yosida smoothness.
  - `Papers.arxiv_2301_06806.hasGradientAt_moreauEnv_of_convexOn`,
    `Papers.arxiv_2301_06806.gradient_moreauEnv_of_convexOn`,
    `Papers.arxiv_2301_06806.hasLipschitzGrad_moreauEnv_of_convexOn`,
    `Papers.arxiv_2301_06806.gradient_moreauEnv_eq_grad_moreauProx_of_convexOn`: convex
    real-valued `(1 / α)`-smoothness and implicit-gradient identity.
- **Refined smoothness and strong convexity of Moreau envelopes**:
  - `Papers.arxiv_2301_06806.hasGradientAt_moreauEnv_of_hasLipschitzGrad`,
    `Papers.arxiv_2301_06806.gradient_moreauEnv_of_hasLipschitzGrad`,
    `Papers.arxiv_2301_06806.gradient_moreauEnv_eq_grad_moreauProx_of_hasLipschitzGrad`,
    `Papers.arxiv_2301_06806.hasLipschitzGrad_moreauEnv_of_hasLipschitzGrad`,
    `Papers.arxiv_2301_06806.hasLipschitzGrad_two_mul_moreauEnv_of_hasLipschitzGrad`: nonconvex
    `L / (1 - α * L)`- and `(2 * L)`-smoothness for `α * L < 1` and `α * L ≤ 1 / 2`.
  - `Papers.arxiv_2301_06806.convexOn_moreauEnv_of_convexOn`,
    `Papers.arxiv_2301_06806.cocoercive_gradient_moreauEnv_of_convexOn_of_hasLipschitzGrad`,
    `Papers.arxiv_2301_06806.hasLipschitzGrad_moreauEnv_of_convexOn_of_hasLipschitzGrad`,
    `Papers.arxiv_2301_06806.hasLipschitzGrad_le_moreauEnv_of_convexOn_of_hasLipschitzGrad`:
    convex cocoercivity and `L / (1 + α * L)`- / `L`-smoothness.
  - `Papers.arxiv_2301_06806.strongConvexOn_moreauEnv_of_strongConvexOn`,
    `Papers.arxiv_2301_06806.strongConvexOn_half_moreauEnv_of_strongConvexOn`:
    `μ / (1 + α * μ)`- and `(μ / 2)`-strong convexity.
- **Explicit-to-implicit gradient equivalence**:
  - `Papers.arxiv_2301_06806.eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_convexOn`,
    `Papers.arxiv_2301_06806.grad_eq_gradient_moreauEnv_of_eq_add_smul_of_convexOn`,
    `Papers.arxiv_2301_06806.grad_eq_gradient_moreauEnv_of_eq_add_smul_of_hasLipschitzGrad`, and
Papers.arxiv_2301_06806.eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad.
- **Three-point Bregman identity, basic inequalities, and meta-loss aggregation**:
  - `Papers.arxiv_2301_06806.bregman_three_point_inner`,
    `Papers.arxiv_2301_06806.young_inner_le`,
    `Papers.arxiv_2301_06806.norm_add_sq_le`, `Papers.arxiv_2301_06806.norm_avg_sq_le`,
    `Papers.arxiv_2301_06806.apply_le_add_inner_add_half_norm_sq_of_hasLipschitzGrad`,
    `Papers.arxiv_2301_06806.sub_le_bregman_of_hasLipschitzGrad_convex`.
  - `Papers.arxiv_2301_06806.hasGradientAt_metaLoss`,
    `Papers.arxiv_2301_06806.gradient_metaLoss`,
    `Papers.arxiv_2301_06806.hasLipschitzGrad_metaLoss`,
    `Papers.arxiv_2301_06806.convexOn_metaLoss`,
    `Papers.arxiv_2301_06806.strongConvexOn_metaLoss`,
    `Papers.arxiv_2301_06806.existsUnique_isMinOn_metaLoss`,
    `Papers.arxiv_2301_06806.gradient_metaLoss_eq_zero_of_isMinOn`,
    `Papers.arxiv_2301_06806.gradVarianceAt_eq_variance_of_isMinOn`.
  - `Papers.arxiv_2301_06806.moreauEnv_and_moreauProx_half_norm_sq`,
    `Papers.arxiv_2301_06806.exists_nontrivial_metaLoss_witness`: closed-form quadratic evaluation
    and non-vacuity witness on nontrivial Hilbert spaces.

## Source correspondence

- `\label{sec:our_reformulation}`, `\label{eq:z_i}`:
  `Papers.arxiv_2301_06806.moreauObj`, `Papers.arxiv_2301_06806.moreauEnv`,
  `Papers.arxiv_2301_06806.moreauProx`, `Papers.arxiv_2301_06806.metaLoss`.
- `\label{sec:our_formulation}`, `\label{eq:def_sigma}`:
  `Papers.arxiv_2301_06806.gradVarianceAt`,
  `Papers.arxiv_2301_06806.gradVarianceAt_eq_variance_of_isMinOn`.
- `\label{pr:moreau_is_smooth}`, `\label{eq:implicit}`:
  `Papers.arxiv_2301_06806.hasGradientAt_moreauEnvelope_ereal`,
  `Papers.arxiv_2301_06806.hasLipschitzGrad_moreauEnvelope_ereal`,
  `Papers.arxiv_2301_06806.hasGradientAt_moreauEnv_of_convexOn`,
  `Papers.arxiv_2301_06806.gradient_moreauEnv_of_convexOn`,
  `Papers.arxiv_2301_06806.hasLipschitzGrad_moreauEnv_of_convexOn`,
  `Papers.arxiv_2301_06806.gradient_moreauEnv_eq_grad_moreauProx_of_convexOn`.
- `\label{lem:moreau_is_str_cvx_and_smooth}`:
  `Papers.arxiv_2301_06806.hasGradientAt_moreauEnv_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.gradient_moreauEnv_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.gradient_moreauEnv_eq_grad_moreauProx_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.hasLipschitzGrad_moreauEnv_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.hasLipschitzGrad_two_mul_moreauEnv_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.convexOn_moreauEnv_of_convexOn`,
  `Papers.arxiv_2301_06806.cocoercive_gradient_moreauEnv_of_convexOn_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.hasLipschitzGrad_moreauEnv_of_convexOn_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.hasLipschitzGrad_le_moreauEnv_of_convexOn_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.strongConvexOn_moreauEnv_of_strongConvexOn`,
  `Papers.arxiv_2301_06806.strongConvexOn_half_moreauEnv_of_strongConvexOn`.
- `\label{lem:explicit_grad_to_implicit}`:
  `Papers.arxiv_2301_06806.eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_convexOn`,
  `Papers.arxiv_2301_06806.grad_eq_gradient_moreauEnv_of_eq_add_smul_of_convexOn`,
Papers.arxiv_2301_06806.eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad,
  `Papers.arxiv_2301_06806.grad_eq_gradient_moreauEnv_of_eq_add_smul_of_hasLipschitzGrad`.
- `\label{eq:young}`, `\label{pr:three_point}`:
  `Papers.arxiv_2301_06806.young_inner_le`, `Papers.arxiv_2301_06806.norm_add_sq_le`,
  `Papers.arxiv_2301_06806.norm_avg_sq_le`,
  `Papers.arxiv_2301_06806.apply_le_add_inner_add_half_norm_sq_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.sub_le_bregman_of_hasLipschitzGrad_convex`,
  `Papers.arxiv_2301_06806.bregman_three_point_inner`.

## Formalization Notes

- In the notation section, the display defining `\Phi(x)` writes `\varphi(x)` inside `\min_{z}` in
  place of `\varphi(z)`; `Papers.arxiv_2301_06806.moreauObj` and
  `Papers.arxiv_2301_06806.moreauEnv` use the intended inner evaluation
  `f z + (1 / (2 * α)) * ‖z - x‖ ^ 2` matching `\label{eq:new_pb}`.
- In `\label{pr:moreau_is_smooth}`, the second equality `(1 / α) • (x - z_i(x)) = ∇ f_i(z_i(x))`
  requires differentiability of `f_i` at `z_i(x)` (for general nonsmooth proper closed convex
  functions `(1 / α) • (x - z_i(x))` belongs to the subdifferential `\partial f_i(z_i(x))`). Both
  the general subdifferential-free smoothness result and the differentiable specialization are
  formalized explicitly.
- In `\label{lem:explicit_grad_to_implicit}`, the equivalence `y = z + α • ∇ f_i(z) ↔
  z = y - α • ∇ F_i(y)` uses convexity of `f_i` (with `0 < α`) or `L`-smoothness of `f_i` with
  `0 < α` and `α * L < 1` from `\label{lem:moreau_is_str_cvx_and_smooth}`; those hypotheses are made
  explicit.
-/

@[expose] public section

noncomputable section

open Finset Filter Set Topology PaperLib PaperLib.Optimization.FirstOrder
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_06806

/-! ### Canonical Moreau envelope, proximal operator, and meta-loss definitions -/

section NormedDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- The inner quadratically penalized Moreau objective
`f z + (1 / (2 * α)) * ‖z - x‖ ^ 2` at outer parameter `x` and inner variable `z`. -/
def moreauObj (f : H → ℝ) (α : ℝ) (x z : H) : ℝ :=
  f z + (1 / (2 * α)) * ‖z - x‖ ^ 2

/-- Definitional unfolding of `moreauObj`. -/
theorem moreauObj_def (f : H → ℝ) (α : ℝ) :
    moreauObj f α = fun x z ↦ f z + (1 / (2 * α)) * ‖z - x‖ ^ 2 := rfl

@[simp, grind =]
theorem moreauObj_apply (f : H → ℝ) (α : ℝ) (x z : H) :
    moreauObj f α x z = f z + (1 / (2 * α)) * ‖z - x‖ ^ 2 := rfl

/-- Evaluating `moreauObj` on the diagonal `z = x` recovers `f x`. -/
theorem moreauObj_self (f : H → ℝ) (α : ℝ) (x : H) :
    moreauObj f α x x = f x := by
  simp [moreauObj]

/-- The Moreau envelope `F_i(x)` of a real-valued task loss `f : H → ℝ` with regularization
parameter `α : ℝ`, defined via `TauCeti.moreauEnvelope` at `α.toNNReal`. -/
def moreauEnv (f : H → ℝ) (α : ℝ) (x : H) : ℝ :=
  TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) α.toNNReal x

/-- Definitional unfolding of `moreauEnv`. -/
theorem moreauEnv_def (f : H → ℝ) (α : ℝ) (x : H) :
    moreauEnv f α x = TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) α.toNNReal x := rfl

/-- The proximal solution operator `z_i(x)` of a real-valued task loss `f : H → ℝ` with parameter
`α : ℝ`, defined via `TauCeti.proximalMap` at `α.toNNReal`. -/
def moreauProx (f : H → ℝ) (α : ℝ) (x : H) : H :=
  TauCeti.proximalMap (fun z ↦ (f z : EReal)) α.toNNReal x

/-- Definitional unfolding of `moreauProx`. -/
theorem moreauProx_def (f : H → ℝ) (α : ℝ) (x : H) :
    moreauProx f α x = TauCeti.proximalMap (fun z ↦ (f z : EReal)) α.toNNReal x := rfl

/-- The empirical meta-learning objective `F(x) = (#S)⁻¹ * ∑ i ∈ S, moreauEnv (f i) α x` averaging
the Moreau envelopes of task losses `f i` over a finite task set `S`. -/
def metaLoss {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) (x : H) : ℝ :=
  (#S : ℝ)⁻¹ * ∑ i ∈ S, moreauEnv (f i) α x

/-- Definitional unfolding of `metaLoss`. -/
theorem metaLoss_def {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) :
    metaLoss S f α = fun x ↦ (#S : ℝ)⁻¹ * ∑ i ∈ S, moreauEnv (f i) α x := rfl

@[simp, grind =]
theorem metaLoss_apply {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) (x : H) :
    metaLoss S f α x = (#S : ℝ)⁻¹ * ∑ i ∈ S, moreauEnv (f i) α x := rfl

private lemma penalized_ereal_eq_coe_moreauObj (f : H → ℝ) {α : ℝ} (hα : 0 < α) (x z : H) :
    (f z : EReal) + ((edist x z ^ 2 / (2 * (α.toNNReal : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
      (moreauObj f α x z : EReal) := by
  have hτ : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, Real.coe_toNNReal α hα.le,
    ← EReal.coe_add, EReal.coe_eq_coe_iff, moreauObj_apply, norm_sub_rev x z]
  ring

private lemma mem_resolvent_iff_isMinOn_moreauObj {f : H → ℝ} {α : ℝ} (hα : 0 < α) {x p : H} :
    p ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) α.toNNReal x ↔
      IsMinOn (moreauObj f α x) univ p := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [penalized_ereal_eq_coe_moreauObj f hα x p, penalized_ereal_eq_coe_moreauObj f hα x z,
    EReal.coe_le_coe_iff]

end NormedDefs

private lemma lowerSemicontinuous_ereal_coe {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hlsc : LowerSemicontinuous f) : LowerSemicontinuous (fun z ↦ (f z : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage] at hlsc ⊢
  intro y
  induction y with
  | bot =>
    convert isOpen_univ using 1
    ext x
    simp [EReal.bot_lt_coe]
  | coe r =>
    convert hlsc r using 1
    ext x
    simp
  | top =>
    convert isOpen_empty using 1
    ext x
    simp

section HilbertDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The average squared Moreau-envelope gradient norm
`(#S)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) x‖ ^ 2`, which at the meta-optimum `x*` equals the task
gradient-variance difficulty parameter `σ_*^2`. -/
def gradVarianceAt {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) (x : H) : ℝ :=
  (#S : ℝ)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) x‖ ^ 2

/-- Definitional unfolding of `gradVarianceAt`. -/
theorem gradVarianceAt_def {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) :
    gradVarianceAt S f α = fun x ↦ (#S : ℝ)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) x‖ ^ 2 := rfl

@[simp, grind =]
theorem gradVarianceAt_apply {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) (x : H) :
    gradVarianceAt S f α x = (#S : ℝ)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) x‖ ^ 2 := rfl

/-- Nonnegativity of `gradVarianceAt`. -/
theorem gradVarianceAt_nonneg {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) (x : H) :
    0 ≤ gradVarianceAt S f α x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

end HilbertDefs

/-! ### Private Hilbert bridges and epigraph helpers -/

section PrivateHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma convex_epigraph_of_convexOn {f : H → ℝ} (hf : ConvexOn ℝ univ f) :
    Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := hf.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hc
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma norm_convex_combo_sq (u v : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖u‖ ^ 2), ← mul_one (b * ‖v‖ ^ 2), ← hab]
  ring

private lemma norm_convex_combo_sub_sq (u v y : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖a • u + b • v - y‖ ^ 2 = a * ‖u - y‖ ^ 2 + b * ‖v - y‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  have hshift : a • u + b • v - y = a • (u - y) + b • (v - y) := by
    calc a • u + b • v - y = a • u + b • v - (a + b) • y := by rw [hab, one_smul]
      _ = a • (u - y) + b • (v - y) := by module
  rw [hshift, norm_convex_combo_sq (u - y) (v - y) ha hb hab,
    show (u - y) - (v - y) = u - v by abel]

private lemma hasFDerivAt_moreauObj {f : H → ℝ} {gf : H → H} {α : ℝ} (hα : 0 < α)
    (x z : H) (hdf : HasFDerivAt f (innerSL ℝ (gf z)) z) :
    HasFDerivAt (moreauObj f α x) (innerSL ℝ (gf z + (1 / α) • (z - x))) z := by
  have hshift : HasFDerivAt (fun w : H ↦ w - x) (ContinuousLinearMap.id ℝ H) z :=
    (hasFDerivAt_id z).sub_const x
  have hcomp := (hasStrictFDerivAt_norm_sq (z - x)).hasFDerivAt.comp z hshift
  have hsq : HasFDerivAt (fun w : H ↦ ‖w - x‖ ^ 2)
      ((2 • innerSL ℝ (z - x)).comp (ContinuousLinearMap.id ℝ H)) z := hcomp
  have hpen : HasFDerivAt (fun w : H ↦ (1 / (2 * α)) * ‖w - x‖ ^ 2)
      ((1 / (2 * α)) • ((2 • innerSL ℝ (z - x)).comp (ContinuousLinearMap.id ℝ H))) z :=
    hsq.const_mul (1 / (2 * α))
  refine (hdf.add hpen).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, inner_add_left, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
  have hα0 : α ≠ 0 := hα.ne'
  field_simp
  ring

private lemma fermat_eq_zero_of_isMinOn {φ : H → ℝ} {v z₀ : H}
    (hmin : IsMinOn φ univ z₀) (hd : HasFDerivAt φ (innerSL ℝ v) z₀) : v = 0 := by
  have hloc : IsLocalMin φ z₀ := Eventually.of_forall fun w ↦ hmin (mem_univ w)
  exact innerSL_inj.1 ((IsLocalMin.hasFDerivAt_eq_zero hloc hd).trans (map_zero (innerSL ℝ)).symm)

private lemma isWeaklyConvex_and_pos_of_hasLipschitzGrad [CompleteSpace H]
    {L : ℝ} {f : H → ℝ} {gf : H → H} (hf : TauCeti.HasLipschitzGrad L f gf)
    {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) :
    NonsmoothOptimization.IsWeaklyConvex L f ∧
      0 < α.toNNReal ∧ 0 < 1 - L * (α.toNNReal : ℝ) :=
  ⟨NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad
      (fun w ↦ hasGradientAt_iff_hasFDerivAt_innerSL.2 (hf.hasFDerivAt w)) hf.lipschitz,
    Real.toNNReal_pos.2 hα,
    by rw [Real.coe_toNNReal α hα.le]; linarith⟩

end PrivateHelpers

/-! ### Attainment, optimality, and Proposition 1 (convex Moreau envelope smoothness) -/

section ConvexMoreau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Extended-real Moreau–Yosida gradient formula**: for proper, lower semicontinuous
`φ : H → EReal` with convex real epigraph and `0 < α`, `TauCeti.moreauEnvelope φ α.toNNReal` has
gradient `(1 / α) • (x - TauCeti.proximalMap φ α.toNNReal x)` at every `x : H`. -/
theorem hasGradientAt_moreauEnvelope_ereal {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {α : ℝ} (hα : 0 < α) (x : H) :
    HasGradientAt (TauCeti.moreauEnvelope φ α.toNNReal)
      ((1 / α) • (x - TauCeti.proximalMap φ α.toNNReal x)) x := by
  have hτ : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  simpa [Real.coe_toNNReal α hα.le, one_div] using
    TauCeti.hasGradientAt_moreauEnvelope hφ hconv hlsc hτ x

/-- **Extended-real Moreau–Yosida `(1 / α)`-smoothness**: for proper, lower semicontinuous
`φ : H → EReal` with convex real epigraph and `0 < α`, `TauCeti.moreauEnvelope φ α.toNNReal`
satisfies `TauCeti.HasLipschitzGrad (1 / α)` with gradient
`∇ (TauCeti.moreauEnvelope φ α.toNNReal)`. -/
theorem hasLipschitzGrad_moreauEnvelope_ereal {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {α : ℝ} (hα : 0 < α) :
    TauCeti.HasLipschitzGrad (1 / α) (TauCeti.moreauEnvelope φ α.toNNReal)
      (∇ (TauCeti.moreauEnvelope φ α.toNNReal)) := by
  have hτ : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact hasGradientAt_iff_hasFDerivAt_innerSL.1
      ((TauCeti.differentiable_moreauEnvelope hφ hconv hlsc hτ x).hasGradientAt)
  · have hlip := (TauCeti.lipschitzWith_gradient_moreauEnvelope hφ hconv hlsc hτ).dist_le_mul x y
    simpa [dist_eq_norm, NNReal.coe_inv, Real.coe_toNNReal α hα.le, one_div] using hlip

/-- Attainment of `moreauEnv f α x` at `moreauProx f α x` for convex lower semicontinuous `f` and
`0 < α`. -/
theorem moreauEnv_eq_moreauObj {f : H → ℝ} (hf : ConvexOn ℝ univ f) (hlsc : LowerSemicontinuous f)
    {α : ℝ} (hα : 0 < α) (x : H) :
    moreauEnv f α x = moreauObj f α x (moreauProx f α x) := by
  have hτ : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  rw [moreauEnv_def, moreauProx_def,
    TauCeti.moreauEnvelope_eq_toReal_add_div (TauCeti.isProper_coe f)
      (convex_epigraph_of_convexOn hf) (lowerSemicontinuous_ereal_coe hlsc) hτ x,
    EReal.toReal_coe, Real.coe_toNNReal α hα.le, moreauObj_apply, norm_sub_rev]
  ring

/-- Upper bound `moreauEnv f α x ≤ moreauObj f α x z` for convex lower semicontinuous `f` and
`0 < α`. -/
theorem moreauEnv_le_moreauObj {f : H → ℝ} (hf : ConvexOn ℝ univ f) (hlsc : LowerSemicontinuous f)
    {α : ℝ} (hα : 0 < α) (x z : H) :
    moreauEnv f α x ≤ moreauObj f α x z := by
  have hτ : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  have hle := TauCeti.moreauEnvelope_le_toReal_add_div (TauCeti.isProper_coe f)
    (convex_epigraph_of_convexOn hf) (lowerSemicontinuous_ereal_coe hlsc) hτ x
    (EReal.coe_ne_top (f z))
  rw [EReal.toReal_coe, Real.coe_toNNReal α hα.le, norm_sub_rev x z] at hle
  rw [moreauEnv_def, moreauObj_apply]
  linarith [show ‖z - x‖ ^ 2 / (2 * α) = 1 / (2 * α) * ‖z - x‖ ^ 2 by ring]

/-- Pointwise dominance `moreauEnv f α x ≤ f x` for convex lower semicontinuous `f` and `0 < α`. -/
theorem moreauEnv_le_self {f : H → ℝ} (hf : ConvexOn ℝ univ f) (hlsc : LowerSemicontinuous f)
    {α : ℝ} (hα : 0 < α) (x : H) :
    moreauEnv f α x ≤ f x := by
  simpa using moreauEnv_le_moreauObj hf hlsc hα x x

/-- For convex lower semicontinuous `f` and `0 < α`, `moreauProx f α x` globally minimizes
`moreauObj f α x`. -/
theorem isMinOn_moreauObj_moreauProx {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) {α : ℝ} (hα : 0 < α) (x : H) :
    IsMinOn (moreauObj f α x) univ (moreauProx f α x) := by
  rw [← mem_resolvent_iff_isMinOn_moreauObj hα, moreauProx_def]
  exact TauCeti.proximalMap_mem_moreauYosidaResolvent (TauCeti.isProper_coe f)
    (convex_epigraph_of_convexOn hf) (lowerSemicontinuous_ereal_coe hlsc)
    (Real.toNNReal_pos.2 hα) x

/-- Characterization of the unique inner minimizer `z = moreauProx f α x` via global minimality of
`moreauObj f α x` for convex lower semicontinuous `f` and `0 < α`. -/
theorem eq_moreauProx_iff_isMinOn_moreauObj {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) {α : ℝ} (hα : 0 < α) {x z : H} :
    z = moreauProx f α x ↔ IsMinOn (moreauObj f α x) univ z := by
  rw [moreauProx_def,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe f)
      (convex_epigraph_of_convexOn hf) (lowerSemicontinuous_ereal_coe hlsc)
      (Real.toNNReal_pos.2 hα),
    mem_resolvent_iff_isMinOn_moreauObj hα]

/-- **Convexity preservation of the Moreau envelope**: if `f : H → ℝ` is convex and lower
semicontinuous and `0 < α`, then `moreauEnv f α` is convex on `Set.univ`. -/
theorem convexOn_moreauEnv_of_convexOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ univ (moreauEnv f α) :=
  TauCeti.convexOn_moreauEnvelope (TauCeti.isProper_coe f) (convex_epigraph_of_convexOn hf)
    (lowerSemicontinuous_ereal_coe hlsc) (Real.toNNReal_pos.2 hα)

/-- **Gradient of the convex Moreau envelope**: if `f : H → ℝ` is convex and lower semicontinuous
and `0 < α`, then `moreauEnv f α` has gradient `(1 / α) • (x - moreauProx f α x)` at every `x : H`.
-/
theorem hasGradientAt_moreauEnv_of_convexOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) {α : ℝ} (hα : 0 < α) (x : H) :
    HasGradientAt (moreauEnv f α) ((1 / α) • (x - moreauProx f α x)) x :=
  hasGradientAt_moreauEnvelope_ereal (TauCeti.isProper_coe f) (convex_epigraph_of_convexOn hf)
    (lowerSemicontinuous_ereal_coe hlsc) hα x

/-- Explicit formula `∇ (moreauEnv f α) x = (1 / α) • (x - moreauProx f α x)` for convex lower
semicontinuous `f` and `0 < α`. -/
theorem gradient_moreauEnv_of_convexOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) {α : ℝ} (hα : 0 < α) (x : H) :
    ∇ (moreauEnv f α) x = (1 / α) • (x - moreauProx f α x) :=
  (hasGradientAt_moreauEnv_of_convexOn hf hlsc hα x).gradient

/-- **`(1 / α)`-smoothness of the convex Moreau envelope**: if `f : H → ℝ` is convex and lower
semicontinuous and `0 < α`, then `moreauEnv f α` has `(1 / α)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_moreauEnv_of_convexOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) {α : ℝ} (hα : 0 < α) :
    TauCeti.HasLipschitzGrad (1 / α) (moreauEnv f α) (∇ (moreauEnv f α)) :=
  hasLipschitzGrad_moreauEnvelope_ereal (TauCeti.isProper_coe f) (convex_epigraph_of_convexOn hf)
    (lowerSemicontinuous_ereal_coe hlsc) hα

/-- **Implicit gradient formula for differentiable convex task losses**: if `f : H → ℝ` is convex
with Fréchet derivative `innerSL ℝ (gf z)` at every `z : H` and `0 < α`, then
`∇ (moreauEnv f α) x = gf (moreauProx f α x)` and `(1 / α) • (x - moreauProx f α x) =
gf (moreauProx f α x)`. -/
theorem gradient_moreauEnv_eq_grad_moreauProx_of_convexOn {f : H → ℝ} {gf : H → H}
    (hf : ConvexOn ℝ univ f) (hdf : ∀ z, HasFDerivAt f (innerSL ℝ (gf z)) z)
    {α : ℝ} (hα : 0 < α) (x : H) :
    ∇ (moreauEnv f α) x = gf (moreauProx f α x) := by
  have hlsc : LowerSemicontinuous f :=
    (continuous_iff_continuousAt.2 fun z ↦ (hdf z).continuousAt).lowerSemicontinuous
  rw [gradient_moreauEnv_of_convexOn hf hlsc hα x]
  set p := moreauProx f α x
  have hstat : gf p + (1 / α) • (p - x) = 0 :=
    fermat_eq_zero_of_isMinOn (isMinOn_moreauObj_moreauProx hf hlsc hα x)
      (hasFDerivAt_moreauObj hα x p (hdf p))
  calc (1 / α) • (x - p)
      = -((1 / α) • (p - x)) := by rw [← smul_neg, neg_sub]
    _ = gf p := (eq_neg_of_add_eq_zero_left hstat).symm

end ConvexMoreau

/-! ### Lemma 1: Smoothness and strong convexity of Moreau envelopes -/

section SmoothAndStronglyConvexMoreau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Attainment of `moreauEnv f α x` at `moreauProx f α x` for `L`-smooth (possibly nonconvex) `f`
with `0 < α` and `α * L < 1`. -/
theorem moreauEnv_eq_moreauObj_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) (x : H) :
    moreauEnv f α x = moreauObj f α x (moreauProx f α x) := by
  obtain ⟨hwc, hτ, hργ⟩ := isWeaklyConvex_and_pos_of_hasLipschitzGrad hf hα hαL
  rw [moreauEnv_def, moreauProx_def,
    NonsmoothOptimization.moreauEnvelope_eq_of_isWeaklyConvex hwc hf.continuous hτ hργ x,
    Real.coe_toNNReal α hα.le, moreauObj_apply, norm_sub_rev]
  ring

/-- Upper bound `moreauEnv f α x ≤ moreauObj f α x z` for `L`-smooth `f` with `0 < α` and
`α * L < 1`. -/
theorem moreauEnv_le_moreauObj_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) (x z : H) :
    moreauEnv f α x ≤ moreauObj f α x z := by
  obtain ⟨hwc, hτ, hργ⟩ := isWeaklyConvex_and_pos_of_hasLipschitzGrad hf hα hαL
  have hle := NonsmoothOptimization.moreauEnvelope_le_of_isWeaklyConvex hwc hf.continuous hτ hργ x z
  rw [Real.coe_toNNReal α hα.le, norm_sub_rev x z] at hle
  rw [moreauEnv_def, moreauObj_apply]
  linarith [show ‖z - x‖ ^ 2 / (2 * α) = 1 / (2 * α) * ‖z - x‖ ^ 2 by ring]

/-- For `L`-smooth `f` with `0 < α` and `α * L < 1`, `moreauProx f α x` is the unique global
minimizer of `moreauObj f α x`. -/
theorem eq_moreauProx_iff_isMinOn_moreauObj_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) {x z : H} :
    z = moreauProx f α x ↔ IsMinOn (moreauObj f α x) univ z := by
  obtain ⟨hwc, hτ, hργ⟩ := isWeaklyConvex_and_pos_of_hasLipschitzGrad hf hα hαL
  have huniq := NonsmoothOptimization.existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvex
    hwc hf.continuous hτ hργ x
  have hp_mem := NonsmoothOptimization.proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex
    hwc hf.continuous hτ hργ x
  rw [← mem_resolvent_iff_isMinOn_moreauObj hα, moreauProx_def]
  exact ⟨fun h ↦ h ▸ hp_mem, fun hz ↦ huniq.unique hz hp_mem⟩

/-- Global minimality of `moreauProx f α x` for `moreauObj f α x` when `f` is `L`-smooth,
`0 < α`, and `α * L < 1`. -/
theorem isMinOn_moreauObj_moreauProx_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) (x : H) :
    IsMinOn (moreauObj f α x) univ (moreauProx f α x) :=
  (eq_moreauProx_iff_isMinOn_moreauObj_of_hasLipschitzGrad hf hα hαL).1 rfl

/-- **Gradient of the nonconvex Moreau envelope**: if `f : H → ℝ` has `L`-Lipschitz gradient `gf`,
`0 < α`, and `α * L < 1`, then `moreauEnv f α` has gradient `(1 / α) • (x - moreauProx f α x)` at
every `x : H`. -/
theorem hasGradientAt_moreauEnv_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) (x : H) :
    HasGradientAt (moreauEnv f α) ((1 / α) • (x - moreauProx f α x)) x := by
  obtain ⟨hwc, hτ, hργ⟩ := isWeaklyConvex_and_pos_of_hasLipschitzGrad hf hα hαL
  have heq : moreauEnv f α = TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) α.toNNReal :=
    funext (moreauEnv_def f α)
  rw [heq, moreauProx_def]
  simpa [Real.coe_toNNReal α hα.le, one_div] using
    NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isWeaklyConvex hwc hf.continuous hτ hργ x

/-- Explicit gradient formula `∇ (moreauEnv f α) x = (1 / α) • (x - moreauProx f α x)` for
`L`-smooth `f` with `0 < α` and `α * L < 1`. -/
theorem gradient_moreauEnv_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) (x : H) :
    ∇ (moreauEnv f α) x = (1 / α) • (x - moreauProx f α x) :=
  (hasGradientAt_moreauEnv_of_hasLipschitzGrad hf hα hαL x).gradient

/-- **Implicit gradient identity for `L`-smooth nonconvex task losses**: if `f : H → ℝ` has
`L`-Lipschitz gradient `gf`, `0 < α`, and `α * L < 1`, then
`∇ (moreauEnv f α) x = gf (moreauProx f α x)`. -/
theorem gradient_moreauEnv_eq_grad_moreauProx_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) (x : H) :
    ∇ (moreauEnv f α) x = gf (moreauProx f α x) := by
  rw [gradient_moreauEnv_of_hasLipschitzGrad hf hα hαL x]
  set p := moreauProx f α x
  have hstat : gf p + (1 / α) • (p - x) = 0 :=
    fermat_eq_zero_of_isMinOn (isMinOn_moreauObj_moreauProx_of_hasLipschitzGrad hf hα hαL x)
      (hasFDerivAt_moreauObj hα x p (hf.hasFDerivAt p))
  calc (1 / α) • (x - p)
      = -((1 / α) • (p - x)) := by rw [← smul_neg, neg_sub]
    _ = gf p := (eq_neg_of_add_eq_zero_left hstat).symm

/-- Proximal fixed-point relation `moreauProx f α x = x - α • ∇ (moreauEnv f α) x` for `L`-smooth
`f` with `0 < α` and `α * L < 1`. -/
theorem moreauProx_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    {gf : H → H} (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1)
    (x : H) :
    moreauProx f α x = x - α • ∇ (moreauEnv f α) x := by
  rw [gradient_moreauEnv_of_hasLipschitzGrad hf hα hαL x, smul_smul, mul_one_div_cancel hα.ne',
    one_smul, sub_sub_cancel]

/-- **Nonconvex Moreau envelope `L / (1 - α * L)`-smoothness**: if `f : H → ℝ` has `L`-Lipschitz
gradient `gf`, `0 < α`, and `α * L < 1`, then `moreauEnv f α` has `L / (1 - α * L)`-Lipschitz
gradient `∇ (moreauEnv f α)`. -/
theorem hasLipschitzGrad_moreauEnv_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) :
    TauCeti.HasLipschitzGrad (L / (1 - α * L)) (moreauEnv f α) (∇ (moreauEnv f α)) := by
  have h1αL : 0 < 1 - α * L := sub_pos.2 hαL
  have hL : 0 ≤ L := hf.nonneg
  refine ⟨div_nonneg hL h1αL.le, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1
    ((hasGradientAt_moreauEnv_of_hasLipschitzGrad hf hα hαL x).differentiableAt.hasGradientAt),
    fun x y ↦ ?_⟩
  set gx := ∇ (moreauEnv f α) x
  set gy := ∇ (moreauEnv f α) y
  have hzx := moreauProx_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad hf hα hαL x
  have hzy := moreauProx_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad hf hα hαL y
  have hgx := gradient_moreauEnv_eq_grad_moreauProx_of_hasLipschitzGrad hf hα hαL x
  have hgy := gradient_moreauEnv_eq_grad_moreauProx_of_hasLipschitzGrad hf hα hαL y
  have hstep : ‖gx - gy‖ ≤ L * ‖x - y‖ + α * L * ‖gx - gy‖ := by
    calc ‖gx - gy‖
        = ‖gf (moreauProx f α x) - gf (moreauProx f α y)‖ := by rw [← hgx, ← hgy]
      _ ≤ L * ‖moreauProx f α x - moreauProx f α y‖ := hf.lipschitz _ _
      _ = L * ‖(x - y) - α • (gx - gy)‖ := by
          rw [hzx, hzy, show (x - α • gx) - (y - α • gy) = (x - y) - α • (gx - gy) by module]
      _ ≤ L * (‖x - y‖ + ‖α • (gx - gy)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hL
      _ = L * ‖x - y‖ + α * L * ‖gx - gy‖ := by
          rw [norm_smul, Real.norm_of_nonneg hα.le]; ring
  have hmul : (1 - α * L) * ‖gx - gy‖ ≤ L * ‖x - y‖ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1αL]
  linarith

/-- **Nonconvex Moreau envelope `(2 * L)`-smoothness**: if `f : H → ℝ` has `L`-Lipschitz gradient
`gf`, `0 < α`, and `α * L ≤ 1 / 2`, then `moreauEnv f α` has `(2 * L)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_two_mul_moreauEnv_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L ≤ 1 / 2) :
    TauCeti.HasLipschitzGrad (2 * L) (moreauEnv f α) (∇ (moreauEnv f α)) := by
  have hlt : α * L < 1 := by linarith
  refine (hasLipschitzGrad_moreauEnv_of_hasLipschitzGrad hf hα hlt).mono ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - α * L)]
  nlinarith [hf.nonneg]

/-- **Cocoercivity of the convex `L`-smooth Moreau envelope gradient**: if `f : H → ℝ` is convex
and `L`-smooth (`0 < L`, `0 < α`), then `∇ (moreauEnv f α)` is `((1 + α * L) / L)`-cocoercive:
`(1 + α * L) / L * ‖∇ F x - ∇ F y‖ ^ 2 ≤ ⟪∇ F x - ∇ F y, x - y⟫`. -/
theorem cocoercive_gradient_moreauEnv_of_convexOn_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    {gf : H → H} (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf)
    {α : ℝ} (hα : 0 < α) (x y : H) :
    (1 + α * L) / L * ‖∇ (moreauEnv f α) x - ∇ (moreauEnv f α) y‖ ^ 2 ≤
      ⟪∇ (moreauEnv f α) x - ∇ (moreauEnv f α) y, x - y⟫ := by
  have hlsc : LowerSemicontinuous f := hf.continuous.lowerSemicontinuous
  set gx := ∇ (moreauEnv f α) x
  set gy := ∇ (moreauEnv f α) y
  set zx := moreauProx f α x
  set zy := moreauProx f α y
  have hgx_impl : gx = gf zx :=
    gradient_moreauEnv_eq_grad_moreauProx_of_convexOn hf_conv hf.hasFDerivAt hα x
  have hgy_impl : gy = gf zy :=
    gradient_moreauEnv_eq_grad_moreauProx_of_convexOn hf_conv hf.hasFDerivAt hα y
  have hzx_eq : zx = x - α • gx := by
    dsimp only [gx, zx]
    rw [gradient_moreauEnv_of_convexOn hf_conv hlsc hα x, smul_smul, mul_one_div_cancel hα.ne',
      one_smul, sub_sub_cancel]
  have hzy_eq : zy = y - α • gy := by
    dsimp only [gy, zy]
    rw [gradient_moreauEnv_of_convexOn hf_conv hlsc hα y, smul_smul, mul_one_div_cancel hα.ne',
      one_smul, sub_sub_cancel]
  have hbh : (1 / L) * ‖gf zx - gf zy‖ ^ 2 ≤ ⟪gf zx - gf zy, zx - zy⟫ :=
    (baillon_haddad_iff hL hf.hasFDerivAt).1 ⟨hf_conv, hf.lipschitz⟩ zx zy
  rw [← hgx_impl, ← hgy_impl, hzx_eq, hzy_eq,
    show (x - α • gx) - (y - α • gy) = (x - y) - α • (gx - gy) by module,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hbh
  have hcoef : (1 + α * L) / L = 1 / L + α := by field_simp
  rw [hcoef, add_mul]
  linarith

/-- **Convex `L`-smooth Moreau envelope `L / (1 + α * L)`-smoothness**: if `f : H → ℝ` is convex
and `L`-smooth (`0 < α`), then `moreauEnv f α` has `L / (1 + α * L)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_moreauEnv_of_convexOn_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf)
    {α : ℝ} (hα : 0 < α) :
    TauCeti.HasLipschitzGrad (L / (1 + α * L)) (moreauEnv f α) (∇ (moreauEnv f α)) := by
  have hlsc : LowerSemicontinuous f := hf.continuous.lowerSemicontinuous
  rcases hf.nonneg.eq_or_lt with hL0 | hL
  · rw [← hL0, zero_div]
    refine ⟨le_rfl, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1
      ((hasGradientAt_moreauEnv_of_convexOn hf_conv hlsc hα x).differentiableAt.hasGradientAt),
      fun x y ↦ ?_⟩
    rw [gradient_moreauEnv_eq_grad_moreauProx_of_convexOn hf_conv hf.hasFDerivAt hα x,
      gradient_moreauEnv_eq_grad_moreauProx_of_convexOn hf_conv hf.hasFDerivAt hα y, zero_mul]
    have hlip := hf.lipschitz (moreauProx f α x) (moreauProx f α y)
    rwa [← hL0, zero_mul] at hlip
  · have hpos : 0 < 1 + α * L := by positivity
    refine ⟨by positivity, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1
      ((hasGradientAt_moreauEnv_of_convexOn hf_conv hlsc hα x).differentiableAt.hasGradientAt),
      fun x y ↦ ?_⟩
    set d := ∇ (moreauEnv f α) x - ∇ (moreauEnv f α) y
    by_cases hd0 : ‖d‖ = 0
    · rw [hd0]; positivity
    · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
      have hcoco := cocoercive_gradient_moreauEnv_of_convexOn_of_hasLipschitzGrad hL hf_conv hf hα
        x y
      have hcs : (1 + α * L) / L * ‖d‖ ^ 2 ≤ ‖d‖ * ‖x - y‖ :=
        hcoco.trans (real_inner_le_norm d (x - y))
      have hdiv : (1 + α * L) / L * ‖d‖ ≤ ‖x - y‖ :=
        le_of_mul_le_mul_right (by linarith [show (1 + α * L) / L * ‖d‖ * ‖d‖ =
          (1 + α * L) / L * ‖d‖ ^ 2 by ring]) hd_pos
      have hmul := mul_le_mul_of_nonneg_left hdiv (div_pos hL hpos).le
      have hcancel : L / (1 + α * L) * ((1 + α * L) / L * ‖d‖) = ‖d‖ := by
        have hL_ne : L ≠ 0 := hL.ne'
        have hp0 : 1 + α * L ≠ 0 := hpos.ne'
        field_simp
      rwa [hcancel] at hmul

/-- **Convex `L`-smooth Moreau envelope `L`-smoothness**: for any `0 ≤ L` and `0 < α`, if `f` is
convex and `L`-smooth, then `moreauEnv f α` is also `L`-smooth. -/
theorem hasLipschitzGrad_le_moreauEnv_of_convexOn_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    {gf : H → H} (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf)
    {α : ℝ} (hα : 0 < α) :
    TauCeti.HasLipschitzGrad L (moreauEnv f α) (∇ (moreauEnv f α)) :=
  (hasLipschitzGrad_moreauEnv_of_convexOn_of_hasLipschitzGrad hf_conv hf hα).mono
    (div_le_self hf.nonneg (by linarith [mul_nonneg hα.le hf.nonneg]))

/-- **Strong convexity of the Moreau envelope**: if `f : H → ℝ` is `μ`-strongly convex (`0 ≤ μ`)
and lower semicontinuous and `0 < α`, then `moreauEnv f α` is `μ / (1 + α * μ)`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_moreauEnv_of_strongConvexOn {μ : ℝ} {f : H → ℝ} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn univ μ f) (hlsc : LowerSemicontinuous f) {α : ℝ} (hα : 0 < α) :
    StrongConvexOn univ (μ / (1 + α * μ)) (moreauEnv f α) := by
  have hf_conv : ConvexOn ℝ univ f := ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
    have hsc := hf.2 hx hy ha hb hab
    have hnn : 0 ≤ a * b * (μ / 2 * ‖x - y‖ ^ 2) := by positivity
    simp only [smul_eq_mul] at hsc ⊢
    linarith⟩
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · simpa [strongConvexOn_zero] using convexOn_moreauEnv_of_convexOn hf_conv hlsc hα
  · rw [strongConvexOn_iff_convex]
    have hdenom : 0 < 1 + α * μ := by positivity
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set x₀ := a • x + b • y
    set zx := moreauProx f α x
    set zy := moreauProx f α y
    set z₀ := a • zx + b • zy
    have hex := moreauEnv_eq_moreauObj hf_conv hlsc hα x
    have hey := moreauEnv_eq_moreauObj hf_conv hlsc hα y
    have he0 := moreauEnv_le_moreauObj hf_conv hlsc hα x₀ z₀
    have hsc := hf.2 (mem_univ zx) (mem_univ zy) ha hb hab
    simp only [smul_eq_mul] at hsc
    have hdiff_z0 : z₀ - x₀ = a • (zx - x) + b • (zy - y) := by
      simp only [z₀, x₀]; module
    have hz0_sq : ‖z₀ - x₀‖ ^ 2 =
        a * ‖zx - x‖ ^ 2 + b * ‖zy - y‖ ^ 2 - a * b * ‖(zx - x) - (zy - y)‖ ^ 2 := by
      rw [hdiff_z0]; exact norm_convex_combo_sq (zx - x) (zy - y) ha hb hab
    have hx0_sq : ‖x₀‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 :=
      norm_convex_combo_sq x y ha hb hab
    set u := zx - zy
    set v := x - y
    have huv : (zx - x) - (zy - y) = u - v := by simp only [u, v]; abel
    have hcomp_sq : (μ / (1 + α * μ)) / 2 * ‖v‖ ^ 2 ≤
        μ / 2 * ‖u‖ ^ 2 + 1 / (2 * α) * ‖v - u‖ ^ 2 := by
      have hab_sum : μ / 2 + 1 / (2 * α) = (1 + α * μ) / (2 * α) := by field_simp; ring
      have hab_ne : μ / 2 + 1 / (2 * α) ≠ 0 := by rw [hab_sum]; positivity
      have hcs := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (a := μ / 2) (b := 1 / (2 * α))
        hab_ne v u
      have hcoef : (μ / 2) * (1 / (2 * α)) / (μ / 2 + 1 / (2 * α)) =
          (μ / (1 + α * μ)) / 2 := by
        rw [hab_sum]; field_simp
      rw [hcoef] at hcs
      have hnn : 0 ≤ (μ / 2 + 1 / (2 * α)) *
          ‖u - (1 / (2 * α) / (μ / 2 + 1 / (2 * α))) • v‖ ^ 2 := by positivity
      linarith
    rw [norm_sub_rev v u] at hcomp_sq
    rw [moreauObj_apply] at hex hey he0
    have hpen_le : moreauEnv f α x₀ - (μ / (1 + α * μ)) / 2 * ‖x₀‖ ^ 2 ≤
        a * (moreauEnv f α x - (μ / (1 + α * μ)) / 2 * ‖x‖ ^ 2) +
          b * (moreauEnv f α y - (μ / (1 + α * μ)) / 2 * ‖y‖ ^ 2) -
        a * b * (μ / 2 * ‖u‖ ^ 2 + 1 / (2 * α) * ‖u - v‖ ^ 2 -
          (μ / (1 + α * μ)) / 2 * ‖v‖ ^ 2) := by
      rw [hex, hey, hx0_sq]
      linarith [he0, hsc, show 1 / (2 * α) * ‖z₀ - x₀‖ ^ 2 =
        a * (1 / (2 * α) * ‖zx - x‖ ^ 2) + b * (1 / (2 * α) * ‖zy - y‖ ^ 2) -
          a * b * (1 / (2 * α) * ‖u - v‖ ^ 2) by rw [hz0_sq, huv]; ring]
    nlinarith [mul_nonneg ha hb]

/-- **`(μ / 2)`-strong convexity of the Moreau envelope** when `0 ≤ μ`, `0 < α`, and `α * μ ≤ 1`. -/
theorem strongConvexOn_half_moreauEnv_of_strongConvexOn {μ : ℝ} {f : H → ℝ} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn univ μ f) (hlsc : LowerSemicontinuous f) {α : ℝ} (hα : 0 < α)
    (hαμ : α * μ ≤ 1) :
    StrongConvexOn univ (μ / 2) (moreauEnv f α) := by
  have hsc := strongConvexOn_moreauEnv_of_strongConvexOn hμ hf hlsc hα
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := hsc.2 hx hy ha hb hab
  have hcoef : μ / 2 ≤ μ / (1 + α * μ) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith [mul_nonneg hα.le hμ])]
    nlinarith
  have hprod : 0 ≤ a * b * (‖x - y‖ ^ 2 / 2) := by positivity
  simp only [smul_eq_mul] at hle ⊢
  nlinarith

end SmoothAndStronglyConvexMoreau

/-! ### Lemma 3: Explicit-to-implicit gradient equivalence -/

section ExplicitToImplicit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Explicit-to-implicit gradient equivalence (convex case)**: for convex differentiable
`f : H → ℝ` with gradient `gf` and `0 < α`, `y = z + α • gf z` holds if and only if
`z = y - α • ∇ (moreauEnv f α) y` (equivalently `z = moreauProx f α y`). -/
theorem eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_convexOn {f : H → ℝ} {gf : H → H}
    (hf : ConvexOn ℝ univ f) (hdf : ∀ w, HasFDerivAt f (innerSL ℝ (gf w)) w)
    {α : ℝ} (hα : 0 < α) (y z : H) :
    y = z + α • gf z ↔ z = y - α • ∇ (moreauEnv f α) y := by
  have hlsc : LowerSemicontinuous f :=
    (continuous_iff_continuousAt.2 fun w ↦ (hdf w).continuousAt).lowerSemicontinuous
  have hprox : y - α • ∇ (moreauEnv f α) y = moreauProx f α y := by
    rw [gradient_moreauEnv_of_convexOn hf hlsc hα y, smul_smul, mul_one_div_cancel hα.ne',
      one_smul, sub_sub_cancel]
  rw [hprox, eq_moreauProx_iff_isMinOn_moreauObj hf hlsc hα]
  have hobj_conv : ConvexOn ℝ univ (moreauObj f α y) := by
    refine hf.add ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [norm_convex_combo_sub_sq u v y ha hb hab]
    have hnn : 0 ≤ (1 / (2 * α)) * (a * b * ‖u - v‖ ^ 2) := by positivity
    linarith
  have hobj_grad : ∀ w, HasGradientAt (moreauObj f α y) (gf w + (1 / α) • (w - y)) w :=
    fun w ↦ hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_moreauObj hα y w (hdf w))
  rw [isMinOn_iff_gradient_eq_zero_of_convexOn hobj_conv hobj_grad z]
  constructor
  · intro hy
    have hzy : z - y = -(α • gf z) := by rw [hy]; abel
    rw [hzy, smul_neg, smul_smul, one_div_mul_cancel hα.ne', one_smul, add_neg_cancel]
  · intro h0
    have hgf : gf z = -((1 / α) • (z - y)) := eq_neg_of_add_eq_zero_left h0
    rw [hgf, smul_neg, smul_smul, mul_one_div_cancel hα.ne', one_smul]
    abel

/-- **Virtual iterate gradient identity (convex case)**: if `f : H → ℝ` is convex with gradient
`gf`, `0 < α`, and `y = z + α • gf z`, then `gf z = ∇ (moreauEnv f α) y`. -/
theorem grad_eq_gradient_moreauEnv_of_eq_add_smul_of_convexOn {f : H → ℝ} {gf : H → H}
    (hf : ConvexOn ℝ univ f) (hdf : ∀ w, HasFDerivAt f (innerSL ℝ (gf w)) w)
    {α : ℝ} (hα : 0 < α) {y z : H} (hy : y = z + α • gf z) :
    gf z = ∇ (moreauEnv f α) y := by
  have hz := (eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_convexOn hf hdf hα y z).1 hy
  have hsmul : α • gf z = α • ∇ (moreauEnv f α) y := by
    calc α • gf z = y - z := by rw [hy]; abel
      _ = α • ∇ (moreauEnv f α) y := by rw [hz]; abel
  exact smul_right_injective H hα.ne' hsmul

/-- **Explicit-to-implicit gradient equivalence (nonconvex `L`-smooth case)**: if `f : H → ℝ` has
`L`-Lipschitz gradient `gf`, `0 < α`, and `α * L < 1`, then `y = z + α • gf z` holds if and only if
`z = y - α • ∇ (moreauEnv f α) y`. -/
theorem eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    {gf : H → H} (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1)
    (y z : H) :
    y = z + α • gf z ↔ z = y - α • ∇ (moreauEnv f α) y := by
  rw [← moreauProx_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad hf hα hαL y,
    eq_moreauProx_iff_isMinOn_moreauObj_of_hasLipschitzGrad hf hα hαL]
  obtain ⟨hwc, -, -⟩ := isWeaklyConvex_and_pos_of_hasLipschitzGrad hf hα hαL
  have hobj_conv : ConvexOn ℝ univ (moreauObj f α y) := by
    have hshift : ConvexOn ℝ univ (fun w : H ↦ f w + (L / 2) * ‖w‖ ^ 2) :=
      NonsmoothOptimization.isWeaklyConvex_iff.1 hwc
    have hrem : ConvexOn ℝ univ
        (fun w : H ↦ (1 / (2 * α)) * ‖w - y‖ ^ 2 - (L / 2) * ‖w‖ ^ 2) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      rw [norm_convex_combo_sub_sq u v y ha hb hab, norm_convex_combo_sq u v ha hb hab]
      have hcoef : 0 ≤ 1 / (2 * α) - L / 2 := by
        have : L < 1 / α := (lt_div_iff₀' hα).2 hαL
        linarith [show (1 / α) / 2 = 1 / (2 * α) by ring]
      have hnn : 0 ≤ (1 / (2 * α) - L / 2) * (a * b * ‖u - v‖ ^ 2) :=
        mul_nonneg hcoef (by positivity)
      linarith
    convert hshift.add hrem using 1
    ext w
    simp only [Pi.add_apply, moreauObj_apply]
    ring
  have hobj_grad : ∀ w, HasGradientAt (moreauObj f α y) (gf w + (1 / α) • (w - y)) w := fun w ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_moreauObj hα y w (hf.hasFDerivAt w))
  rw [isMinOn_iff_gradient_eq_zero_of_convexOn hobj_conv hobj_grad z]
  constructor
  · intro hy
    have hzy : z - y = -(α • gf z) := by rw [hy]; abel
    rw [hzy, smul_neg, smul_smul, one_div_mul_cancel hα.ne', one_smul, add_neg_cancel]
  · intro h0
    have hgf : gf z = -((1 / α) • (z - y)) := eq_neg_of_add_eq_zero_left h0
    rw [hgf, smul_neg, smul_smul, mul_one_div_cancel hα.ne', one_smul]
    abel

/-- **Virtual iterate gradient identity (nonconvex `L`-smooth case)**: if `f : H → ℝ` has
`L`-Lipschitz gradient `gf`, `0 < α`, `α * L < 1`, and `y = z + α • gf z`, then
`gf z = ∇ (moreauEnv f α) y`. -/
theorem grad_eq_gradient_moreauEnv_of_eq_add_smul_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    {gf : H → H} (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1)
    {y z : H} (hy : y = z + α • gf z) :
    gf z = ∇ (moreauEnv f α) y := by
  have hz :=
    (eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad hf hα hαL y z).1 hy
  have hsmul : α • gf z = α • ∇ (moreauEnv f α) y := by
    calc α • gf z = y - z := by rw [hy]; abel
      _ = α • ∇ (moreauEnv f α) y := by rw [hz]; abel
  exact smul_right_injective H hα.ne' hsmul

end ExplicitToImplicit

/-! ### Proposition 2 (three-point identity) and basic inequalities -/

section BasicInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Bregman three-point inner-product identity**: if `f : H → ℝ` has Fréchet derivatives
`innerSL ℝ (g u)` at `u` and `innerSL ℝ (g v)` at `v`, then
`⟪g u - g v, w - v⟫ = bregmanDivergence f v u + bregmanDivergence f w v - bregmanDivergence f w u`.
-/
theorem bregman_three_point_inner {f : H → ℝ} {g : H → H} {u v : H}
    (hu : HasFDerivAt f (innerSL ℝ (g u)) u) (hv : HasFDerivAt f (innerSL ℝ (g v)) v) (w : H) :
    ⟪g u - g v, w - v⟫ =
      bregmanDivergence f v u + bregmanDivergence f w v - bregmanDivergence f w u := by
  have h3 := hv.bregmanDivergence_three_point hu w
  have hin : (innerSL ℝ (g v) - innerSL ℝ (g u)) (w - v) = -⟪g u - g v, w - v⟫ := by
    simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
    ring
  linarith

/-- **Young's inner-product inequality**: for any `a, b : H` and `0 < ν`,
`2 * ⟪a, b⟫ ≤ ν * ‖a‖ ^ 2 + ν⁻¹ * ‖b‖ ^ 2`. -/
theorem young_inner_le {ν : ℝ} (hν : 0 < ν) (a b : H) :
    2 * ⟪a, b⟫ ≤ ν * ‖a‖ ^ 2 + ν⁻¹ * ‖b‖ ^ 2 := by
  have hcs : 2 * ⟪a, b⟫ ≤ 2 * (‖a‖ * ‖b‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm a b) (by norm_num)
  have hsq : 0 ≤ ν * (‖a‖ - ν⁻¹ * ‖b‖) ^ 2 := by positivity
  have hexp : ν * (‖a‖ - ν⁻¹ * ‖b‖) ^ 2 =
      ν * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + ν⁻¹ * ‖b‖ ^ 2 := by
    have hν0 : ν ≠ 0 := hν.ne'
    field_simp
    ring
  linarith

/-- **Squared norm of a sum**: `‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2` for all `a, b : H`. -/
theorem norm_add_sq_le (a b : H) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  linarith [sq_nonneg ‖a - b‖]

/-- **Jensen's inequality for squared norms of a finite average**: for any finset `T` and vectors
`a : ι → H`, `‖(#T : ℝ)⁻¹ • ∑ i ∈ T, a i‖ ^ 2 ≤ (#T : ℝ)⁻¹ * ∑ i ∈ T, ‖a i‖ ^ 2`. -/
theorem norm_avg_sq_le {ι : Type*} (T : Finset ι) (a : ι → H) :
    ‖(#T : ℝ)⁻¹ • ∑ i ∈ T, a i‖ ^ 2 ≤ (#T : ℝ)⁻¹ * ∑ i ∈ T, ‖a i‖ ^ 2 := by
  by_cases hT : T = ∅
  · subst hT; simp
  · have hne : T.Nonempty := nonempty_iff_ne_empty.2 hT
    have hc_pos : (0 : ℝ) < #T := Nat.cast_pos.2 hne.card_pos
    have hw_sum : ∑ _i ∈ T, (#T : ℝ)⁻¹ = 1 := by
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_pos.ne']
    have hvar := Finset.sum_mul_norm_sub_sq_eq T hw_sum (0 : H) a
    simp only [zero_sub, norm_neg] at hvar
    have hsum_smul : ∑ i ∈ T, (#T : ℝ)⁻¹ • a i = (#T : ℝ)⁻¹ • ∑ i ∈ T, a i :=
      (smul_sum).symm
    rw [← mul_sum, hsum_smul] at hvar
    have hrem : 0 ≤ ∑ i ∈ T, (#T : ℝ)⁻¹ * ‖(#T : ℝ)⁻¹ • ∑ j ∈ T, a j - a i‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.2 hc_pos.le) (sq_nonneg _)
    linarith

/-- **`L`-smooth quadratic upper bound**: if `f : H → ℝ` has `L`-Lipschitz gradient `gf`, then
`f y ≤ f x + ⟪gf x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_add_half_norm_sq_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) (x y : H) :
    f y ≤ f x + ⟪gf x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  hf.apply_le_add_inner_add_div_norm_sq x y

/-- **Convex `L`-smooth Bregman co-coercivity bound**: if `0 < L`, `f : H → ℝ` is convex on
`Set.univ`, and `f` has `L`-Lipschitz gradient `gf`, then
`f x ≤ f y + ⟪gf x, x - y⟫ - (1 / (2 * L)) * ‖gf x - gf y‖ ^ 2`. -/
theorem sub_le_bregman_of_hasLipschitzGrad_convex {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf) (x y : H) :
    f x ≤ f y + ⟪gf x, x - y⟫ - (1 / (2 * L)) * ‖gf x - gf y‖ ^ 2 := by
  have hb := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf_conv hf.hasFDerivAt
    hf.apply_le_add_inner_add_div_norm_sq x y
  rw [norm_sub_rev (gf y) (gf x), show y - x = -(x - y) by abel, inner_neg_right] at hb
  linarith

end BasicInequalities

/-! ### Meta-loss aggregate properties, unique optimum, and optimal gradient variance -/

section MetaLossProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Gradient linearity of `metaLoss`**: if each task envelope `moreauEnv (f i) α` (`i ∈ S`) has
gradient `g i x` at `x`, then `metaLoss S f α` has gradient `(#S)⁻¹ • ∑ i ∈ S, g i x` at `x`. -/
theorem hasGradientAt_metaLoss {ι : Type*} {S : Finset ι} {f : ι → H → ℝ} {g : ι → H → H}
    {α : ℝ} {x : H} (hg : ∀ i ∈ S, HasGradientAt (moreauEnv (f i) α) (g i x) x) :
    HasGradientAt (metaLoss S f α) ((#S : ℝ)⁻¹ • ∑ i ∈ S, g i x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum : HasFDerivAt (fun y ↦ ∑ i ∈ S, moreauEnv (f i) α y)
      (∑ i ∈ S, innerSL ℝ (g i x)) x :=
    HasFDerivAt.fun_sum fun i hi ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 (hg i hi)
  have hsmul : HasFDerivAt (metaLoss S f α) ((#S : ℝ)⁻¹ • ∑ i ∈ S, innerSL ℝ (g i x)) x :=
    hsum.const_mul (#S : ℝ)⁻¹
  refine hsmul.congr_fderiv ?_
  ext v
  simp [mul_sum]

/-- **Explicit gradient of `metaLoss`**: if each `moreauEnv (f i) α` (`i ∈ S`) is differentiable at
`x`, then `∇ (metaLoss S f α) x = (#S : ℝ)⁻¹ • ∑ i ∈ S, ∇ (moreauEnv (f i) α) x`. -/
theorem gradient_metaLoss {ι : Type*} {S : Finset ι} {f : ι → H → ℝ} {α : ℝ} {x : H}
    (hd : ∀ i ∈ S, DifferentiableAt ℝ (moreauEnv (f i) α) x) :
    ∇ (metaLoss S f α) x = (#S : ℝ)⁻¹ • ∑ i ∈ S, ∇ (moreauEnv (f i) α) x :=
  (hasGradientAt_metaLoss fun i hi ↦ (hd i hi).hasGradientAt).gradient

/-- **`L_F`-smoothness of `metaLoss`**: if `0 ≤ L_F` and every task Moreau envelope
`moreauEnv (f i) α` (`i ∈ S`) is `L_F`-smooth, then `metaLoss S f α` is `L_F`-smooth with gradient
`∇ (metaLoss S f α)`. -/
theorem hasLipschitzGrad_metaLoss {ι : Type*} {S : Finset ι} {f : ι → H → ℝ} {α L_F : ℝ}
    (hL : 0 ≤ L_F)
    (hsmooth : ∀ i ∈ S, TauCeti.HasLipschitzGrad L_F (moreauEnv (f i) α) (∇ (moreauEnv (f i) α))) :
    TauCeti.HasLipschitzGrad L_F (metaLoss S f α) (∇ (metaLoss S f α)) := by
  have hgrad_all (x : H) : HasGradientAt (metaLoss S f α)
      ((#S : ℝ)⁻¹ • ∑ i ∈ S, ∇ (moreauEnv (f i) α) x) x :=
    hasGradientAt_metaLoss fun i hi ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.2 ((hsmooth i hi).hasFDerivAt x)
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [(hgrad_all x).gradient]
    exact hasGradientAt_iff_hasFDerivAt_innerSL.1 (hgrad_all x)
  · rw [(hgrad_all x).gradient, (hgrad_all y).gradient]
    by_cases hS : S = ∅
    · subst hS; simp [mul_nonneg hL (norm_nonneg _)]
    · have hne : S.Nonempty := nonempty_iff_ne_empty.2 hS
      have hc_pos : (0 : ℝ) < #S := Nat.cast_pos.2 hne.card_pos
      rw [← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le)]
      calc (#S : ℝ)⁻¹ * ‖∑ i ∈ S, (∇ (moreauEnv (f i) α) x - ∇ (moreauEnv (f i) α) y)‖
          ≤ (#S : ℝ)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) x - ∇ (moreauEnv (f i) α) y‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le S _) (inv_nonneg.2 hc_pos.le)
        _ ≤ (#S : ℝ)⁻¹ * ∑ _i ∈ S, (L_F * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦ (hsmooth i hi).lipschitz x y)
              (inv_nonneg.2 hc_pos.le)
        _ = L_F * ‖x - y‖ := by
            rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]

end MetaLossProperties

section MetaLossConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma convexOn_finset_sum {ι : Type*} (S : Finset ι) {g : ι → H → ℝ}
    (hg : ∀ i ∈ S, ConvexOn ℝ univ (g i)) :
    ConvexOn ℝ univ (fun x ↦ ∑ i ∈ S, g i x) := by
  classical
  revert hg
  refine Finset.induction_on S (fun _ ↦ by simpa using convexOn_const (0 : ℝ) convex_univ) ?_
  intro a s ha ih hs
  have h_a := hs a (mem_insert_self a s)
  have h_s := ih fun i hi ↦ hs i (mem_insert_of_mem hi)
  convert h_a.add h_s using 1
  ext x
  simp [sum_insert ha]

/-- **Convexity of `metaLoss`**: if every `moreauEnv (f i) α` (`i ∈ S`) is convex on `Set.univ`,
then `metaLoss S f α` is convex on `Set.univ`. -/
theorem convexOn_metaLoss {ι : Type*} {S : Finset ι} {f : ι → H → ℝ} {α : ℝ}
    (hconv : ∀ i ∈ S, ConvexOn ℝ univ (moreauEnv (f i) α)) :
    ConvexOn ℝ univ (metaLoss S f α) := by
  have hsum : ConvexOn ℝ univ (fun x ↦ ∑ i ∈ S, moreauEnv (f i) α x) :=
    convexOn_finset_sum S hconv
  convert hsum.smul (inv_nonneg.2 (Nat.cast_nonneg #S)) using 1
  ext x
  simp [metaLoss_apply, smul_eq_mul]

/-- **Strong convexity of `metaLoss`**: if `S` is nonempty and every `moreauEnv (f i) α` (`i ∈ S`)
is `μ_F`-strongly convex on `Set.univ`, then `metaLoss S f α` is `μ_F`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_metaLoss {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {f : ι → H → ℝ}
    {α μ_F : ℝ} (hsc : ∀ i ∈ S, StrongConvexOn univ μ_F (moreauEnv (f i) α)) :
    StrongConvexOn univ μ_F (metaLoss S f α) := by
  rw [strongConvexOn_iff_convex]
  have hc_pos : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  have hshift_each : ∀ i ∈ S,
      ConvexOn ℝ univ (fun x ↦ moreauEnv (f i) α x - μ_F / 2 * ‖x‖ ^ 2) :=
    fun i hi ↦ strongConvexOn_iff_convex.1 (hsc i hi)
  have hsum : ConvexOn ℝ univ (fun x ↦ ∑ i ∈ S, (moreauEnv (f i) α x - μ_F / 2 * ‖x‖ ^ 2)) :=
    convexOn_finset_sum S hshift_each
  have havg := hsum.smul (inv_nonneg.2 hc_pos.le)
  convert havg using 1
  ext x
  change metaLoss S f α x - μ_F / 2 * ‖x‖ ^ 2 =
    (#S : ℝ)⁻¹ * ∑ i ∈ S, (moreauEnv (f i) α x - μ_F / 2 * ‖x‖ ^ 2)
  rw [metaLoss_apply, sum_sub_distrib, sum_const, nsmul_eq_mul]
  field_simp

end MetaLossConvexity

section MetaLossOptimum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence and uniqueness of the meta-loss global minimizer `x*`**: if `S` is nonempty,
`0 < μ_F`, and every `moreauEnv (f i) α` (`i ∈ S`) is `μ_F`-strongly convex and lower
semicontinuous, then `metaLoss S f α` admits a unique global minimizer `xStar : H`. -/
theorem existsUnique_isMinOn_metaLoss {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f : ι → H → ℝ} {α μ_F : ℝ} (hμ : 0 < μ_F)
    (hsc : ∀ i ∈ S, StrongConvexOn univ μ_F (moreauEnv (f i) α))
    (hlsc : ∀ i ∈ S, LowerSemicontinuous (moreauEnv (f i) α)) :
    ∃! xStar : H, IsMinOn (metaLoss S f α) univ xStar := by
  have hmeta_sc := strongConvexOn_metaLoss hS hsc
  have hsum_lsc : LowerSemicontinuous (fun x ↦ ∑ i ∈ S, moreauEnv (f i) α x) := by
    classical
    revert hlsc
    refine Finset.induction_on S (fun _ ↦ continuous_const.lowerSemicontinuous) ?_
    intro a s ha ih hs
    have h_a := hs a (mem_insert_self a s)
    have h_s := ih fun i hi ↦ hs i (mem_insert_of_mem hi)
    convert h_a.add h_s using 1
    ext x
    simp [sum_insert ha]
  have hmeta_lsc : LowerSemicontinuousOn (metaLoss S f α) univ := by
    have hl : LowerSemicontinuous (metaLoss S f α) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro c
      have hc_pos : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
      have hpre : metaLoss S f α ⁻¹' Set.Ioi c =
          (fun x ↦ ∑ i ∈ S, moreauEnv (f i) α x) ⁻¹' Set.Ioi ((#S : ℝ) * c) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, metaLoss_apply]
        constructor
        · intro hx
          have hmul := mul_lt_mul_of_pos_left hx hc_pos
          rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
        · intro hx
          have hmul := mul_lt_mul_of_pos_left hx (inv_pos.2 hc_pos)
          rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
      rw [hpre]
      exact (lowerSemicontinuous_iff_isOpen_preimage.1 hsum_lsc) ((#S : ℝ) * c)
    exact hl.lowerSemicontinuousOn univ
  obtain ⟨xStar, ⟨-, hmin⟩, huniq⟩ := Optimization.existsUnique_isMinOn_of_strongConvexOn_closed
    isClosed_univ univ_nonempty hμ hmeta_sc hmeta_lsc
  exact ⟨xStar, hmin, fun y hy ↦ huniq y ⟨mem_univ y, hy⟩⟩

/-- **First-order optimality `∇ F(x*) = 0` for `metaLoss`**: if `xStar` globally minimizes
`metaLoss S f α` and every `moreauEnv (f i) α` (`i ∈ S`) is differentiable at `xStar`, then
`∇ (metaLoss S f α) xStar = 0`. -/
theorem gradient_metaLoss_eq_zero_of_isMinOn {ι : Type*} {S : Finset ι} {f : ι → H → ℝ} {α : ℝ}
    {xStar : H} (hmin : IsMinOn (metaLoss S f α) univ xStar)
    (hd : ∀ i ∈ S, DifferentiableAt ℝ (moreauEnv (f i) α) xStar) :
    ∇ (metaLoss S f α) xStar = 0 := by
  have hg : HasGradientAt (metaLoss S f α)
      ((#S : ℝ)⁻¹ • ∑ i ∈ S, ∇ (moreauEnv (f i) α) xStar) xStar :=
    hasGradientAt_metaLoss fun i hi ↦ (hd i hi).hasGradientAt
  rw [hg.gradient]
  exact fermat_eq_zero_of_isMinOn hmin (hasGradientAt_iff_hasFDerivAt_innerSL.1 hg)

/-- At any global minimizer `xStar` of `metaLoss S f α` where the task envelopes are differentiable,
`gradVarianceAt S f α xStar` equals the centered variance
`(#S)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) xStar - ∇ (metaLoss S f α) xStar‖ ^ 2`. -/
theorem gradVarianceAt_eq_variance_of_isMinOn {ι : Type*} {S : Finset ι} {f : ι → H → ℝ} {α : ℝ}
    {xStar : H} (hmin : IsMinOn (metaLoss S f α) univ xStar)
    (hd : ∀ i ∈ S, DifferentiableAt ℝ (moreauEnv (f i) α) xStar) :
    gradVarianceAt S f α xStar =
      (#S : ℝ)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) xStar - ∇ (metaLoss S f α) xStar‖ ^ 2 := by
  rw [gradient_metaLoss_eq_zero_of_isMinOn hmin hd]
  simp [gradVarianceAt]

end MetaLossOptimum

/-! ### Non-vacuity and sharpness witnesses on nontrivial Hilbert spaces -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Concrete closed-form evaluation of `moreauEnv` and `moreauProx` on the `1`-strongly convex,
`1`-smooth quadratic task loss `f y = ‖y‖ ^ 2 / 2` for `0 < α`:
`moreauEnv f α x = ‖x‖ ^ 2 / (2 * (1 + α))` and `moreauProx f α x = (1 + α)⁻¹ • x`. -/
theorem moreauEnv_and_moreauProx_half_norm_sq {α : ℝ} (hα : 0 < α) (x : H) :
    moreauEnv (fun y : H ↦ ‖y‖ ^ 2 / 2) α x = ‖x‖ ^ 2 / (2 * (1 + α)) ∧
      moreauProx (fun y : H ↦ ‖y‖ ^ 2 / 2) α x = (1 + α)⁻¹ • x := by
  rw [moreauEnv_def, moreauProx_def, TauCeti.moreauEnvelope_half_norm_sq,
    TauCeti.proximalMap_half_norm_sq, Real.coe_toNNReal α hα.le]
  exact ⟨rfl, rfl⟩

section CompleteWitness

variable [CompleteSpace H]

/-- Non-vacuity witness on any nontrivial real Hilbert space `H`: for `0 < α`, there exist two
`1`-strongly convex, `1`-smooth task losses `f : Fin 2 → H → ℝ` and a unique meta-optimum `xStar`
minimizing `metaLoss Finset.univ f α` such that `∇ (metaLoss Finset.univ f α) xStar = 0` and
`0 < gradVarianceAt Finset.univ f α xStar`. -/
theorem exists_nontrivial_metaLoss_witness [Nontrivial H] {α : ℝ} (hα : 0 < α) :
    ∃ (f : Fin 2 → H → ℝ) (gf : Fin 2 → H → H) (xStar : H),
      (∀ i, StrongConvexOn univ 1 (f i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad 1 (f i) (gf i)) ∧
      IsMinOn (metaLoss Finset.univ f α) univ xStar ∧
      ∇ (metaLoss Finset.univ f α) xStar = 0 ∧
      0 < gradVarianceAt Finset.univ f α xStar := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let c : Fin 2 → H := fun i ↦ if i = 0 then 0 else v₀
  let f : Fin 2 → H → ℝ := fun i z ↦ 1 / 2 * ‖z - c i‖ ^ 2
  let gf : Fin 2 → H → H := fun i z ↦ z - c i
  have hsc : ∀ i, StrongConvexOn univ 1 (f i) := fun i ↦ by
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, f]
    rw [norm_convex_combo_sub_sq u v (c i) ha hb hab, norm_convex_combo_sq u v ha hb hab]
    linarith
  have hconv : ∀ i, ConvexOn ℝ univ (f i) := fun i ↦
    ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
      have h := (hsc i).2 hx hy ha hb hab
      simp only [smul_eq_mul] at h ⊢
      nlinarith [mul_nonneg ha hb, sq_nonneg ‖x - y‖]⟩
  have hsm : ∀ i, TauCeti.HasLipschitzGrad 1 (f i) (gf i) := fun i ↦ by
    refine ⟨zero_le_one, fun z ↦ ?_, fun x y ↦ by
      simp [gf, show (x - c i) - (y - c i) = x - y by abel]⟩
    have hshift : HasFDerivAt (fun w : H ↦ w - c i) (ContinuousLinearMap.id ℝ H) z :=
      (hasFDerivAt_id z).sub_const (c i)
    have hcomp := (hasStrictFDerivAt_norm_sq (z - c i)).hasFDerivAt.comp z hshift
    have hpen : HasFDerivAt (f i)
        ((1 / 2 : ℝ) • ((2 • innerSL ℝ (z - c i)).comp (ContinuousLinearMap.id ℝ H))) z :=
      hcomp.const_mul (1 / 2 : ℝ)
    refine hpen.congr_fderiv ?_
    ext w
    simp [gf, nsmul_eq_mul]
  have hF_sc : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      StrongConvexOn univ (1 / (1 + α * 1)) (moreauEnv (f i) α) := fun i _ ↦
    strongConvexOn_moreauEnv_of_strongConvexOn zero_le_one (hsc i)
      (hsm i).continuous.lowerSemicontinuous hα
  have hF_sm : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      TauCeti.HasLipschitzGrad (1 / (1 + α * 1)) (moreauEnv (f i) α) (∇ (moreauEnv (f i) α)) :=
    fun i _ ↦ hasLipschitzGrad_moreauEnv_of_convexOn_of_hasLipschitzGrad (hconv i) (hsm i) hα
  obtain ⟨xStar, hmin, -⟩ := existsUnique_isMinOn_metaLoss Finset.univ_nonempty (by positivity)
    hF_sc (fun i hi ↦ (hF_sm i hi).continuous.lowerSemicontinuous)
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      DifferentiableAt ℝ (moreauEnv (f i) α) xStar := fun i hi ↦
    ((hF_sm i hi).hasFDerivAt xStar).differentiableAt
  have hg0 : ∇ (metaLoss Finset.univ f α) xStar = 0 := gradient_metaLoss_eq_zero_of_isMinOn hmin hd
  refine ⟨f, gf, xStar, hsc, hsm, hmin, hg0, ?_⟩
  rw [gradVarianceAt_apply, Fin.sum_univ_two]
  have hcard : (#(Finset.univ : Finset (Fin 2)) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by simp
  rw [hcard]
  have hnot_both_zero : ∇ (moreauEnv (f 0) α) xStar ≠ 0 ∨ ∇ (moreauEnv (f 1) α) xStar ≠ 0 := by
    by_contra! hboth
    rcases hboth with ⟨h0, h1⟩
    have hc_eq (i : Fin 2) (hi : ∇ (moreauEnv (f i) α) xStar = 0) : xStar = c i := by
      have hp_eq : moreauProx (f i) α xStar = xStar := by
        have hg_eq := gradient_moreauEnv_of_convexOn (hconv i)
          (hsm i).continuous.lowerSemicontinuous hα xStar
        rw [hi] at hg_eq
        have hsmul := smul_eq_zero.1 hg_eq.symm
        have hsub : xStar - moreauProx (f i) α xStar = 0 :=
          hsmul.resolve_left (one_div_ne_zero hα.ne')
        exact (sub_eq_zero.1 hsub).symm
      have himpl := gradient_moreauEnv_eq_grad_moreauProx_of_convexOn (hconv i)
        (hsm i).hasFDerivAt hα xStar
      rw [hi, hp_eq] at himpl
      exact sub_eq_zero.1 himpl.symm
    have hx0 : xStar = 0 := by simpa [c] using hc_eq 0 h0
    have hx1 : xStar = v₀ := by simpa [c] using hc_eq 1 h1
    exact hv₀ (hx1.symm.trans hx0)
  rcases hnot_both_zero with h0 | h1
  · have hpos : 0 < ‖∇ (moreauEnv (f 0) α) xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 h0)
    nlinarith [sq_nonneg ‖∇ (moreauEnv (f 1) α) xStar‖]
  · have hpos : 0 < ‖∇ (moreauEnv (f 1) α) xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 h1)
    nlinarith [sq_nonneg ‖∇ (moreauEnv (f 0) α) xStar‖]

end CompleteWitness

end Witnesses

end Papers.arxiv_2301_06806

end
