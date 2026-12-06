module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "A Note on the Convergence of
   the OGAProx", arXiv:2310.20146 (v1), https://arxiv.org/abs/2310.20146v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2310_20146.SaddleAndErgodic

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# OGAProx Coupling Assumptions, Iteration, and Master One-Step Descent Inequality

Formalizes the coupling saddle-point objective `f(x, y) = Φ(x, y) - g(y)` on real Hilbert spaces
(Assumption 1), the Optimistic Gradient Ascent-Proximal Point Algorithm (OGAProx) with domain
invariance, the Lyapunov quantities `a_k`, `b_{k+1}`, `c_k`, and the master one-step descent
inequality (covering both `μ = 0` and `μ > 0`) of `arXiv:2310.20146v1` in Lean with standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20146.saddleObj`, `Papers.arxiv_2310_20146.domPhi`,
  `Papers.arxiv_2310_20146.domPhiProj`, `Papers.arxiv_2310_20146.gradYPhi`,
  `Papers.arxiv_2310_20146.IsOGAProxCoupling`: coupling saddle-point objective, effective
  domains, partial `y`-gradient, and convex-concave regularity assumptions.
* `Papers.arxiv_2310_20146.prevIdx`, `Papers.arxiv_2310_20146.ogaProxState`,
  `Papers.arxiv_2310_20146.ogaProxIter`, `Papers.arxiv_2310_20146.ogaProxX`,
  `Papers.arxiv_2310_20146.ogaProxY`, `Papers.arxiv_2310_20146.ogaProxWeight`,
  `Papers.arxiv_2310_20146.ogaProxGradDiff`: OGAProx iteration, step weights, gradient
  differences, and domain invariance.
* `Papers.arxiv_2310_20146.ogaProxA`, `Papers.arxiv_2310_20146.ogaProxB`,
  `Papers.arxiv_2310_20146.ogaProxC`, `Papers.arxiv_2310_20146.abs_inner_ogaProxGradDiff_le`,
  `Papers.arxiv_2310_20146.ogaProx_oneStep_toReal_le`,
  `Papers.arxiv_2310_20146.ogaProx_oneStep_ereal_le`: Lyapunov quantities, gradient-difference
  estimate, and master one-step descent inequality for `μ ≥ 0`.

## Source correspondence

Read against `fconvergence.tex`:

* Section 3, Assumption 1 (lines 621–662):
  `saddleObj`, `domPhi`, `domPhiProj`, `gradYPhi`, `IsOGAProxCoupling`, and structural domain
  lemmas.
* Section 3, OGAProx (Eq. (3.4), lines 664–695):
  `prevIdx`, `ogaProxIter`, `ogaProxX`, `ogaProxY`, `ogaProxWeight`, `ogaProxGradDiff`, and domain
  preservation.
* Section 3.1, Lyapunov definitions (`a_k`, `b_{k+1}`, `c_k`, lines 709–727): `ogaProxA`,
  `ogaProxB`, `ogaProxC`, `abs_inner_ogaProxGradDiff_le`, `ogaProx_oneStep_toReal_le`,
  `ogaProx_oneStep_ereal_le`.

## Formalization notes

* In `arXiv:2310.20146v1`, Assumption 1(iii) (line 652) writes that `Φ(x, ·) : H₂ → ℝ` is
  "convex and Fréchet differentiable", copying a typographical slip where concavity in `y` is
  intended (matching line 699, "the coupling function `Φ` is convex-concave", and
  Boț–Csetnek–Sedlmayer, *SIAM J. Optim.* 33 (2023)). `IsOGAProxCoupling` uses the mathematically
  intended `ConcaveOn ℝ Set.univ (fun y ↦ (Φ x y).toReal)`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators Gradient

namespace Papers.arxiv_2310_20146

/-! ### 1. Coupling saddle-point objective, domains, and `IsOGAProxCoupling` -/

/-- Coupling saddle-point objective `f(x, y) := Φ(x, y) - g(y)`. -/
@[expose, nolint defsWithUnderscore]
def saddleObj {H₁ H₂ : Type*} (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (x : H₁) (y : H₂) : EReal :=
  Φ x y - g y

/-- Definitional unfolding of `saddleObj`. -/
theorem saddleObj_def {H₁ H₂ : Type*} (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (x : H₁) (y : H₂) :
    saddleObj Φ g x y = Φ x y - g y := rfl

/-- Evaluation formula for `saddleObj`. -/
@[simp, grind =]
theorem saddleObj_apply {H₁ H₂ : Type*} (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (x : H₁) (y : H₂) :
    saddleObj Φ g x y = Φ x y - g y := rfl

/-- Effective domain `{(x, y) | Φ x y ≠ ⊤}` of `Φ`. -/
@[expose, nolint defsWithUnderscore]
def domPhi {H₁ H₂ : Type*} (Φ : H₁ → H₂ → EReal) : Set (H₁ × H₂) := {p | Φ p.1 p.2 ≠ ⊤}

/-- Definitional unfolding of `domPhi`. -/
theorem domPhi_def {H₁ H₂ : Type*} (Φ : H₁ → H₂ → EReal) : domPhi Φ = {p | Φ p.1 p.2 ≠ ⊤} := rfl

/-- Membership in `domPhi Φ`. -/
@[simp, grind =]
theorem mem_domPhi {H₁ H₂ : Type*} {Φ : H₁ → H₂ → EReal} {p : H₁ × H₂} :
    p ∈ domPhi Φ ↔ Φ p.1 p.2 ≠ ⊤ := Iff.rfl

/-- First-coordinate projection `{u | ∃ y, Φ u y ≠ ⊤}` of `domPhi Φ`. -/
@[expose, nolint defsWithUnderscore]
def domPhiProj {H₁ H₂ : Type*} (Φ : H₁ → H₂ → EReal) : Set H₁ := {u | ∃ y : H₂, Φ u y ≠ ⊤}

/-- Definitional unfolding of `domPhiProj`. -/
theorem domPhiProj_def {H₁ H₂ : Type*} (Φ : H₁ → H₂ → EReal) :
    domPhiProj Φ = {u | ∃ y : H₂, Φ u y ≠ ⊤} := rfl

/-- Membership in `domPhiProj Φ`. -/
@[simp, grind =]
theorem mem_domPhiProj {H₁ H₂ : Type*} {Φ : H₁ → H₂ → EReal} {u : H₁} :
    u ∈ domPhiProj Φ ↔ ∃ y : H₂, Φ u y ≠ ⊤ := Iff.rfl

/-- Partial `y`-gradient `∇_y Φ(x, y)` of the real-valued slice `z ↦ (Φ x z).toReal`. -/
@[expose, nolint defsWithUnderscore]
def gradYPhi {H₁ H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (x : H₁) (y : H₂) : H₂ :=
  gradient (fun z ↦ (Φ x z).toReal) y

/-- Definitional unfolding of `gradYPhi`. -/
theorem gradYPhi_def {H₁ H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] (Φ : H₁ → H₂ → EReal) (x : H₁) (y : H₂) :
    gradYPhi Φ x y = gradient (fun z ↦ (Φ x z).toReal) y := rfl

/-- Convex-concave coupling regularity conditions for `f(x, y) = Φ(x, y) - g(y)` on real Hilbert
spaces (Assumption 1, with `y ↦ (Φ x y).toReal` concave on `H₂`). -/
@[expose, nolint defsWithUnderscore]
def IsOGAProxCoupling {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (ν L_yx L_yy : ℝ) : Prop :=
  (∀ x y, Φ x y ≠ ⊥) ∧
  (domPhi Φ).Nonempty ∧
  0 ≤ ν ∧
  0 ≤ L_yx ∧
  0 ≤ L_yy ∧
  TauCeti.IsProper g ∧
  LowerSemicontinuous g ∧
  VariationalAnalysis.IsStronglyConvexWith ν g ∧
  (∀ y, g y ≠ ⊤ → TauCeti.IsProper (fun x ↦ Φ x y)) ∧
  (∀ y, g y ≠ ⊤ → Convex ℝ {p : H₁ × ℝ | Φ p.1 y ≤ p.2}) ∧
  (∀ y, g y ≠ ⊤ → LowerSemicontinuous (fun x ↦ Φ x y)) ∧
  IsClosed (domPhiProj Φ) ∧
  (∀ x ∈ domPhiProj Φ, ∀ y : H₂, Φ x y ≠ ⊤) ∧
  (∀ x ∈ domPhiProj Φ, ConcaveOn ℝ Set.univ (fun y ↦ (Φ x y).toReal)) ∧
  (∀ x ∈ domPhiProj Φ, Differentiable ℝ (fun y ↦ (Φ x y).toReal)) ∧
  (∀ ⦃x x' : H₁⦄, x ∈ domPhiProj Φ → x' ∈ domPhiProj Φ →
    ∀ ⦃y y' : H₂⦄, g y ≠ ⊤ → g y' ≠ ⊤ →
      ‖gradYPhi Φ x y - gradYPhi Φ x' y'‖ ≤ L_yx * ‖x - x'‖ + L_yy * ‖y - y'‖)

/-- Definitional unfolding of `IsOGAProxCoupling`. -/
theorem isOGAProxCoupling_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (ν L_yx L_yy : ℝ) :
    IsOGAProxCoupling Φ g ν L_yx L_yy ↔
      (∀ x y, Φ x y ≠ ⊥) ∧ (domPhi Φ).Nonempty ∧ 0 ≤ ν ∧ 0 ≤ L_yx ∧ 0 ≤ L_yy ∧
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ VariationalAnalysis.IsStronglyConvexWith ν g ∧
      (∀ y, g y ≠ ⊤ → TauCeti.IsProper (fun x ↦ Φ x y)) ∧
      (∀ y, g y ≠ ⊤ → Convex ℝ {p : H₁ × ℝ | Φ p.1 y ≤ p.2}) ∧
      (∀ y, g y ≠ ⊤ → LowerSemicontinuous (fun x ↦ Φ x y)) ∧
      IsClosed (domPhiProj Φ) ∧ (∀ x ∈ domPhiProj Φ, ∀ y : H₂, Φ x y ≠ ⊤) ∧
      (∀ x ∈ domPhiProj Φ, ConcaveOn ℝ Set.univ (fun y ↦ (Φ x y).toReal)) ∧
      (∀ x ∈ domPhiProj Φ, Differentiable ℝ (fun y ↦ (Φ x y).toReal)) ∧
      (∀ ⦃x x' : H₁⦄, x ∈ domPhiProj Φ → x' ∈ domPhiProj Φ →
        ∀ ⦃y y' : H₂⦄, g y ≠ ⊤ → g y' ≠ ⊤ →
          ‖gradYPhi Φ x y - gradYPhi Φ x' y'‖ ≤ L_yx * ‖x - x'‖ + L_yy * ‖y - y'‖) := Iff.rfl

namespace IsOGAProxCoupling

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy : ℝ}

/-- `Φ` never takes the value `⊥`. -/
theorem phi_ne_bot (h : IsOGAProxCoupling Φ g ν L_yx L_yy) (x : H₁) (y : H₂) : Φ x y ≠ ⊥ := h.1 x y
/-- `domPhi Φ` is nonempty. -/
theorem domPhi_nonempty (h : IsOGAProxCoupling Φ g ν L_yx L_yy) : (domPhi Φ).Nonempty := h.2.1
/-- Nonnegativity of `ν`. -/
theorem nu_nonneg (h : IsOGAProxCoupling Φ g ν L_yx L_yy) : 0 ≤ ν := h.2.2.1
/-- Nonnegativity of `L_yx`. -/
theorem L_yx_nonneg (h : IsOGAProxCoupling Φ g ν L_yx L_yy) : 0 ≤ L_yx := h.2.2.2.1
/-- Nonnegativity of `L_yy`. -/
theorem L_yy_nonneg (h : IsOGAProxCoupling Φ g ν L_yx L_yy) : 0 ≤ L_yy := h.2.2.2.2.1
/-- Properness of `g`. -/
theorem g_proper (h : IsOGAProxCoupling Φ g ν L_yx L_yy) : TauCeti.IsProper g := h.2.2.2.2.2.1
/-- Lower semicontinuity of `g`. -/
theorem g_lsc (h : IsOGAProxCoupling Φ g ν L_yx L_yy) : LowerSemicontinuous g := h.2.2.2.2.2.2.1
/-- `ν`-strong convexity of `g`. -/
theorem g_strongConvex (h : IsOGAProxCoupling Φ g ν L_yx L_yy) :
    VariationalAnalysis.IsStronglyConvexWith ν g := h.2.2.2.2.2.2.2.1
/-- Convexity of the real epigraph of `g`. -/
theorem g_convex_epigraph (h : IsOGAProxCoupling Φ g ν L_yx L_yy) :
    Convex ℝ {p : H₂ × ℝ | g p.1 ≤ p.2} := h.g_strongConvex.convex_epigraph h.nu_nonneg
/-- Properness of `x ↦ Φ x y` for `g y ≠ ⊤`. -/
theorem phi_x_proper (h : IsOGAProxCoupling Φ g ν L_yx L_yy) {y : H₂} (hy : g y ≠ ⊤) :
    TauCeti.IsProper (fun x ↦ Φ x y) := h.2.2.2.2.2.2.2.2.1 y hy
/-- Convexity of the real epigraph of `x ↦ Φ x y` for `g y ≠ ⊤`. -/
theorem phi_x_convex (h : IsOGAProxCoupling Φ g ν L_yx L_yy) {y : H₂} (hy : g y ≠ ⊤) :
    Convex ℝ {p : H₁ × ℝ | Φ p.1 y ≤ p.2} := h.2.2.2.2.2.2.2.2.2.1 y hy
/-- Lower semicontinuity of `x ↦ Φ x y` for `g y ≠ ⊤`. -/
theorem phi_x_lsc (h : IsOGAProxCoupling Φ g ν L_yx L_yy) {y : H₂} (hy : g y ≠ ⊤) :
    LowerSemicontinuous (fun x ↦ Φ x y) := h.2.2.2.2.2.2.2.2.2.2.1 y hy
/-- Closedness of `domPhiProj Φ`. -/
theorem domPhiProj_closed (h : IsOGAProxCoupling Φ g ν L_yx L_yy) : IsClosed (domPhiProj Φ) :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
/-- For `x ∈ domPhiProj Φ`, `Φ x y ≠ ⊤` for all `y`. -/
theorem phi_y_ne_top (h : IsOGAProxCoupling Φ g ν L_yx L_yy) {x : H₁} (hx : x ∈ domPhiProj Φ)
    (y : H₂) : Φ x y ≠ ⊤ := h.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx y
/-- Concavity of `y ↦ (Φ x y).toReal` on `Set.univ` for `x ∈ domPhiProj Φ`. -/
theorem phi_y_concave (h : IsOGAProxCoupling Φ g ν L_yx L_yy) {x : H₁} (hx : x ∈ domPhiProj Φ) :
    ConcaveOn ℝ Set.univ (fun y ↦ (Φ x y).toReal) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx
/-- Differentiability of `y ↦ (Φ x y).toReal` for `x ∈ domPhiProj Φ`. -/
theorem phi_y_diff (h : IsOGAProxCoupling Φ g ν L_yx L_yy) {x : H₁} (hx : x ∈ domPhiProj Φ) :
    Differentiable ℝ (fun y ↦ (Φ x y).toReal) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx
/-- Block-Lipschitz continuity of `gradYPhi Φ` on `domPhiProj Φ × {y | g y ≠ ⊤}`. -/
theorem gradYPhi_lipschitz (h : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {x x' : H₁} (hx : x ∈ domPhiProj Φ) (hx' : x' ∈ domPhiProj Φ)
    {y y' : H₂} (hy : g y ≠ ⊤) (hy' : g y' ≠ ⊤) :
    ‖gradYPhi Φ x y - gradYPhi Φ x' y'‖ ≤ L_yx * ‖x - x'‖ + L_yy * ‖y - y'‖ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hx hx' hy hy'

/-- `domPhiProj Φ` is nonempty. -/
theorem domPhiProj_nonempty (h : IsOGAProxCoupling Φ g ν L_yx L_yy) : (domPhiProj Φ).Nonempty :=
  let ⟨⟨x₀, y₀⟩, hp⟩ := h.domPhi_nonempty; ⟨x₀, y₀, hp⟩

/-- For every `y : H₂`, `{x | Φ x y ≠ ⊤} = domPhiProj Φ`. -/
theorem setOf_phi_ne_top_eq_domPhiProj (h : IsOGAProxCoupling Φ g ν L_yx L_yy) (y : H₂) :
    {x : H₁ | Φ x y ≠ ⊤} = domPhiProj Φ := by
  ext x; exact ⟨fun hx ↦ ⟨y, hx⟩, fun hx ↦ h.phi_y_ne_top hx y⟩

/-- `domPhiProj Φ` is convex. -/
theorem domPhiProj_convex (h : IsOGAProxCoupling Φ g ν L_yx L_yy) : Convex ℝ (domPhiProj Φ) := by
  obtain ⟨y₀, hy₀⟩ := h.g_proper.exists_ne_top
  rw [← h.setOf_phi_ne_top_eq_domPhiProj y₀]
  exact TauCeti.convex_setOf_ne_top (h.phi_x_convex hy₀)

/-- `{y | g y ≠ ⊤}` is convex. -/
theorem dom_g_convex (h : IsOGAProxCoupling Φ g ν L_yx L_yy) : Convex ℝ {y : H₂ | g y ≠ ⊤} :=
  TauCeti.convex_setOf_ne_top h.g_convex_epigraph

/-- Outside `domPhiProj Φ`, `Φ x y = ⊤`. -/
theorem phi_eq_top_of_not_mem {E F : Type*} {Φ : E → F → EReal} (x : E) (hx : x ∉ domPhiProj Φ)
    (y : F) : Φ x y = ⊤ := by
  by_contra hne; exact hx ⟨y, hne⟩

/-- On `domPhiProj Φ × {y | g y ≠ ⊤}`, `saddleObj Φ g x y` equals `((Φ x y).toReal - (g y).toReal)`.
-/
theorem saddleObj_eq_coe (h : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) :
    saddleObj Φ g x y = (((Φ x y).toReal - (g y).toReal : ℝ) : EReal) := by
  rw [saddleObj, EReal.coe_sub, EReal.coe_toReal (h.phi_y_ne_top hx y) (h.phi_ne_bot x y),
    EReal.coe_toReal hy (h.g_proper.ne_bot y)]

/-- On `domPhiProj Φ × {y | g y ≠ ⊤}`, `saddleObj Φ g x y ≠ ⊥`. -/
theorem saddleObj_ne_bot (h : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) : saddleObj Φ g x y ≠ ⊥ := by
  rw [h.saddleObj_eq_coe hx hy]; exact EReal.coe_ne_bot _

/-- On `domPhiProj Φ × {y | g y ≠ ⊤}`, `saddleObj Φ g x y ≠ ⊤`. -/
theorem saddleObj_ne_top (h : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) : saddleObj Φ g x y ≠ ⊤ := by
  rw [h.saddleObj_eq_coe hx hy]; exact EReal.coe_ne_top _

/-- Real-value decomposition `(saddleObj Φ g x y).toReal = (Φ x y).toReal - (g y).toReal`. -/
theorem toReal_saddleObj (h : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) :
    (saddleObj Φ g x y).toReal = (Φ x y).toReal - (g y).toReal := by
  rw [h.saddleObj_eq_coe hx hy, EReal.toReal_coe]

/-- For `g y ≠ ⊤`, `x ↦ saddleObj Φ g x y` is proper, lower semicontinuous, and has convex real
epigraph. -/
theorem saddleObj_x_regularity (h : IsOGAProxCoupling Φ g ν L_yx L_yy) {y : H₂} (hy : g y ≠ ⊤) :
    TauCeti.IsProper (fun x ↦ saddleObj Φ g x y) ∧
    Convex ℝ {p : H₁ × ℝ | saddleObj Φ g p.1 y ≤ p.2} ∧
    LowerSemicontinuous (fun x ↦ saddleObj Φ g x y) := by
  set c : ℝ := (g y).toReal
  have hc : g y = (c : EReal) := (EReal.coe_toReal hy (h.g_proper.ne_bot y)).symm
  have hval : ∀ x, saddleObj Φ g x y = Φ x y + ((-c : ℝ) : EReal) := fun x ↦ by
    simp [saddleObj, hc, sub_eq_add_neg]
  obtain ⟨x₀, hx₀⟩ := (h.phi_x_proper hy).exists_ne_top
  refine ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ ?_, x₀, ?_⟩, ?_, ?_⟩
  · rw [hval x]; exact EReal.add_ne_bot_iff.2 ⟨h.phi_ne_bot x y, EReal.coe_ne_bot _⟩
  · rw [hval x₀]; exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, saddleObj, hc] at hp hq ⊢
    have hp' : Φ p.1 y ≤ ((p.2 + c : ℝ) : EReal) := by
      rw [EReal.coe_add]
      exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hp
    have hq' : Φ q.1 y ≤ ((q.2 + c : ℝ) : EReal) := by
      rw [EReal.coe_add]
      exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hq
    have hcomb := (h.phi_x_convex hy) (x := (p.1, p.2 + c)) (y := (q.1, q.2 + c)) hp' hq' ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hcomb ⊢
    have hlin : a * (p.2 + c) + b * (q.2 + c) = (a * p.2 + b * q.2) + c := by
      linear_combination c * hab
    rw [hlin, EReal.coe_add] at hcomb
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 hcomb
  · intro x r hr
    change r < saddleObj Φ g x y at hr
    rw [hval x] at hr
    induction hr_eq : r with
    | bot =>
      filter_upwards with z
      change ⊥ < saddleObj Φ g z y
      rw [hval z]
      exact bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨h.phi_ne_bot z y, EReal.coe_ne_bot _⟩)
    | top => rw [hr_eq] at hr; exact absurd hr not_top_lt
    | coe rv =>
      rw [hr_eq] at hr
      have hr' : ((rv + c : ℝ) : EReal) < Φ x y := by
        induction hφ : Φ x y with
        | bot => rw [hφ] at hr; simp at hr
        | top => exact EReal.coe_lt_top _
        | coe s =>
          rw [hφ, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hr
          exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [h.phi_x_lsc hy x ((rv + c : ℝ) : EReal) hr'] with z hz
      change (rv : EReal) < saddleObj Φ g z y
      rw [hval z]
      induction hφz : Φ z y with
      | bot => rw [hφz] at hz; exact absurd hz not_lt_bot
      | top => simp
      | coe s =>
        have hlt : rv + c < s := EReal.coe_lt_coe_iff.1 (hφz ▸ hz)
        rw [← EReal.coe_add]
        exact EReal.coe_lt_coe_iff.2 (by linarith)

/-- For `x ∈ domPhiProj Φ`, `y ↦ -saddleObj Φ g x y` is proper and has convex real epigraph. -/
theorem neg_saddleObj_y_regularity (h : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {x : H₁} (hx : x ∈ domPhiProj Φ) :
    TauCeti.IsProper (fun y ↦ -saddleObj Φ g x y) ∧
    Convex ℝ {p : H₂ × ℝ | -saddleObj Φ g x p.1 ≤ p.2} := by
  have hident : ∀ y : H₂, -saddleObj Φ g x y = g y - ((Φ x y).toReal : EReal) := fun y ↦ by
    rw [saddleObj, ← EReal.coe_toReal (h.phi_y_ne_top hx y) (h.phi_ne_bot x y)]
    induction hgy : g y with
    | bot => exact absurd hgy (h.g_proper.ne_bot y)
    | top => simp [sub_eq_add_neg]
    | coe s => simp [← EReal.coe_sub, ← EReal.coe_neg]
  obtain ⟨y₀, hy₀⟩ := h.g_proper.exists_ne_top
  refine ⟨TauCeti.isProper_iff.2 ⟨fun y ↦ ?_, y₀, ?_⟩, ?_⟩
  · rw [hident y]; exact EReal.add_ne_bot_iff.2 ⟨h.g_proper.ne_bot y, EReal.coe_ne_bot _⟩
  · rw [hident y₀]; exact EReal.add_ne_top hy₀ (EReal.coe_ne_top _)
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, hident, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    have hp_top : g p.1 ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_sub_coe] at hp; exact EReal.coe_ne_top _ (top_le_iff.mp hp)
    have hq_top : g q.1 ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_sub_coe] at hq; exact EReal.coe_ne_top _ (top_le_iff.mp hq)
    have hp' : g p.1 ≤ ((p.2 + (Φ x p.1).toReal : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hp_top (h.g_proper.ne_bot _), ← EReal.coe_sub, EReal.coe_le_coe_iff]
        at hp
      rw [← EReal.coe_toReal hp_top (h.g_proper.ne_bot _), EReal.coe_le_coe_iff]; linarith
    have hq' : g q.1 ≤ ((q.2 + (Φ x q.1).toReal : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hq_top (h.g_proper.ne_bot _), ← EReal.coe_sub, EReal.coe_le_coe_iff]
        at hq
      rw [← EReal.coe_toReal hq_top (h.g_proper.ne_bot _), EReal.coe_le_coe_iff]; linarith
    have hg_comb := h.g_convex_epigraph
      (x := (p.1, p.2 + (Φ x p.1).toReal)) (y := (q.1, q.2 + (Φ x q.1).toReal)) hp' hq' ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hg_comb
    have hφ_conc := (h.phi_y_concave hx).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hφ_conc
    have hgm_top : g (a • p.1 + b • q.1) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hg_comb
    rw [← EReal.coe_toReal hgm_top (h.g_proper.ne_bot _), EReal.coe_le_coe_iff] at hg_comb
    rw [← EReal.coe_toReal hgm_top (h.g_proper.ne_bot _), ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- Every global saddle point `(xStar, yStar)` of `saddleObj Φ g` automatically lies in
`domPhiProj Φ × {y | g y ≠ ⊤}` and has finite saddle value. -/
theorem saddlePoint_mem_domains (h : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar) :
    xStar ∈ domPhiProj Φ ∧ g yStar ≠ ⊤ ∧
      saddleObj Φ g xStar yStar ≠ ⊥ ∧ saddleObj Φ g xStar yStar ≠ ⊤ := by
  rw [isSaddlePointOn_univ_iff_forall_le] at hsad
  obtain ⟨x₀, hx₀⟩ := h.domPhiProj_nonempty
  obtain ⟨y₀, hy₀⟩ := h.g_proper.exists_ne_top
  have hchain : saddleObj Φ g xStar y₀ ≤ saddleObj Φ g x₀ yStar :=
    (hsad x₀ y₀).1.trans (hsad x₀ y₀).2
  have hxStar : xStar ∈ domPhiProj Φ := by
    by_contra hnot
    have htopL : saddleObj Φ g xStar y₀ = ⊤ := by
      rw [saddleObj, phi_eq_top_of_not_mem xStar hnot y₀,
        ← EReal.coe_toReal hy₀ (h.g_proper.ne_bot y₀), EReal.top_sub_coe]
    rw [htopL, top_le_iff] at hchain
    have hne : saddleObj Φ g x₀ yStar ≠ ⊤ := by
      rw [saddleObj, ← EReal.coe_toReal (h.phi_y_ne_top hx₀ yStar) (h.phi_ne_bot x₀ yStar)]
      induction hgy : g yStar with
      | bot => exact absurd hgy (h.g_proper.ne_bot yStar)
      | top => simp
      | coe r => rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
    exact hne hchain
  have hyStar : g yStar ≠ ⊤ := by
    intro htopG
    have hbotR : saddleObj Φ g x₀ yStar = ⊥ := by
      rw [saddleObj, htopG,
        ← EReal.coe_toReal (h.phi_y_ne_top hx₀ yStar) (h.phi_ne_bot x₀ yStar)]
      rfl
    rw [hbotR, le_bot_iff] at hchain
    exact h.saddleObj_ne_bot hxStar hy₀ hchain
  exact ⟨hxStar, hyStar, h.saddleObj_ne_bot hxStar hyStar, h.saddleObj_ne_top hxStar hyStar⟩

/-- Subtracting the constant `(g y)` in `x ↦ saddleObj Φ g x y` leaves the Moreau–Yosida resolvent
unchanged whenever `g y ≠ ⊤`. -/
theorem moreauYosidaResolvent_saddleObj_eq (h : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {y : H₂} (hy : g y ≠ ⊤) (τ : ℝ≥0) (x : H₁) :
    TauCeti.moreauYosidaResolvent (fun u ↦ saddleObj Φ g u y) τ x =
      TauCeti.moreauYosidaResolvent (fun u ↦ Φ u y) τ x := by
  set c : ℝ := (g y).toReal
  have hc : g y = (c : EReal) := (EReal.coe_toReal hy (h.g_proper.ne_bot y)).symm
  ext p
  simp only [TauCeti.mem_moreauYosidaResolvent_iff, saddleObj, hc]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  have hshift : ∀ u : H₁, Φ u y - (c : EReal) + (edist x u ^ 2 / (2 * τ) : ℝ≥0∞) =
      (Φ u y + (edist x u ^ 2 / (2 * τ) : ℝ≥0∞)) + ((-c : ℝ) : EReal) := fun u ↦ by
    rw [sub_eq_add_neg, add_right_comm, EReal.coe_neg]
  rw [hshift p, hshift z]
  exact (EReal.addLECancellable_coe (-c)).add_le_add_iff_right

/-- For `g y ≠ ⊤`, `prox_{τ f(·, y)} = prox_{τ Φ(·, y)}`. -/
theorem proximalMap_saddleObj_eq (h : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {y : H₂} (hy : g y ≠ ⊤) (τ : ℝ≥0) :
    TauCeti.proximalMap (fun u ↦ saddleObj Φ g u y) τ =
      TauCeti.proximalMap (fun u ↦ Φ u y) τ := by
  ext x
  have hres := h.moreauYosidaResolvent_saddleObj_eq hy τ x
  rw [TauCeti.proximalMap_def, TauCeti.proximalMap_def, hres]

/-- First-order concavity inequality for `y ↦ (Φ x y).toReal` (`x ∈ domPhiProj Φ`):
`(Φ x y).toReal ≤ (Φ x y₀).toReal + ⟪gradYPhi Φ x y₀, y - y₀⟫_ℝ`. -/
theorem toReal_phi_le_add_inner_gradYPhi (h : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {x : H₁} (hx : x ∈ domPhiProj Φ) (y₀ y : H₂) :
    (Φ x y).toReal ≤ (Φ x y₀).toReal + ⟪gradYPhi Φ x y₀, y - y₀⟫_ℝ := by
  have hd : HasGradientAt (fun z ↦ (Φ x z).toReal) (gradYPhi Φ x y₀) y₀ :=
    ((h.phi_y_diff hx) y₀).hasGradientAt
  have hfd : HasFDerivAt (fun z ↦ -(Φ x z).toReal) (innerSL ℝ (-gradYPhi Φ x y₀)) y₀ := by
    have hf0 : HasFDerivAt (fun z ↦ (Φ x z).toReal)
        (InnerProductSpace.toDual ℝ H₂ (gradYPhi Φ x y₀)) y₀ := hd.hasFDerivAt
    convert hf0.neg using 1
    ext v; simp
  have hconv : ConvexOn ℝ Set.univ (fun z ↦ -(Φ x z).toReal) := (h.phi_y_concave hx).neg
  have hle := hconv.add_inner_le_of_hasFDerivAt (g := fun z ↦ -gradYPhi Φ x z) hfd y
  simp only [inner_neg_left] at hle
  linarith

end IsOGAProxCoupling

/-! ### 2. OGAProx iteration, weights, gradient differences, and domain invariance -/

/-- Shifted-back index sequence `(z^{-1}, z^0, z^1, …)` with `z^{-1} := z 0`, i.e.,
`prevIdx z 0 = z 0` and `prevIdx z (k + 1) = z k`. -/
@[expose, nolint defsWithUnderscore]
def prevIdx {α : Type*} (z : ℕ → α) : ℕ → α
  | 0 => z 0
  | k + 1 => z k

/-- At `0`, `prevIdx z 0 = z 0`. -/
@[simp, grind =]
theorem prevIdx_zero {α : Type*} (z : ℕ → α) : prevIdx z 0 = z 0 := rfl

/-- At `k + 1`, `prevIdx z (k + 1) = z k`. -/
@[simp, grind =]
theorem prevIdx_succ {α : Type*} (z : ℕ → α) (k : ℕ) : prevIdx z (k + 1) = z k := rfl

/-- Auxiliary `(k, (x^k, y^k), (x^{k-1}, y^{k-1}))` state recursion for OGAProx. -/
@[expose, nolint defsWithUnderscore]
def ogaProxState {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) :
    ℕ → (H₁ × H₂) × (H₁ × H₂)
  | 0 => ((x0, y0), (x0, y0))
  | k + 1 =>
    let cur := (ogaProxState Φ g σ τ θ x0 y0 k).1
    let prv := (ogaProxState Φ g σ τ θ x0 y0 k).2
    let yNext := TauCeti.proximalMap g ⟨max (σ k) 0, le_max_right _ _⟩
      (cur.2 + σ k • ((1 + θ k) • gradYPhi Φ cur.1 cur.2 - θ k • gradYPhi Φ prv.1 prv.2))
    let xNext := TauCeti.proximalMap (fun x ↦ saddleObj Φ g x yNext)
      ⟨max (τ k) 0, le_max_right _ _⟩ cur.1
    ((xNext, yNext), cur)

/-- Iterate sequence `k ↦ (x^k, y^k)` of the Optimistic Gradient Ascent-Proximal Point Algorithm
(OGAProx). -/
@[expose, nolint defsWithUnderscore]
def ogaProxIter {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) (k : ℕ) :
    H₁ × H₂ :=
  (ogaProxState Φ g σ τ θ x0 y0 k).1

/-- Primal `x^k` iterate of OGAProx. -/
@[expose, nolint defsWithUnderscore]
def ogaProxX {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) (k : ℕ) : H₁ :=
  (ogaProxIter Φ g σ τ θ x0 y0 k).1

/-- Dual `y^k` iterate of OGAProx. -/
@[expose, nolint defsWithUnderscore]
def ogaProxY {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) (k : ℕ) : H₂ :=
  (ogaProxIter Φ g σ τ θ x0 y0 k).2

/-- Initial iterate `ogaProxIter Φ g σ τ θ x0 y0 0 = (x0, y0)`. -/
@[simp, grind =]
theorem ogaProxIter_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) :
    ogaProxIter Φ g σ τ θ x0 y0 0 = (x0, y0) := by
  simp [ogaProxIter, ogaProxState]

/-- Initial primal iterate `ogaProxX Φ g σ τ θ x0 y0 0 = x0`. -/
@[simp, grind =]
theorem ogaProxX_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) :
    ogaProxX Φ g σ τ θ x0 y0 0 = x0 := by
  simp [ogaProxX]

/-- Initial dual iterate `ogaProxY Φ g σ τ θ x0 y0 0 = y0`. -/
@[simp, grind =]
theorem ogaProxY_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) :
    ogaProxY Φ g σ τ θ x0 y0 0 = y0 := by
  simp [ogaProxY]

/-- Pair decomposition of `ogaProxIter`. -/
theorem ogaProxIter_eq_mk {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) (k : ℕ) :
    ogaProxIter Φ g σ τ θ x0 y0 k =
      (ogaProxX Φ g σ τ θ x0 y0 k, ogaProxY Φ g σ τ θ x0 y0 k) := rfl

private lemma ogaProxState_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) (k : ℕ) :
    (ogaProxState Φ g σ τ θ x0 y0 k).2 =
      (prevIdx (ogaProxX Φ g σ τ θ x0 y0) k, prevIdx (ogaProxY Φ g σ τ θ x0 y0) k) := by
  cases k with
  | zero => simp [ogaProxState]
  | succ k => simp [ogaProxState, ogaProxX, ogaProxY, ogaProxIter]

/-- Dual update step `(3.4a)` of OGAProx. -/
theorem ogaProxY_succ {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) (k : ℕ) :
    ogaProxY Φ g σ τ θ x0 y0 (k + 1) =
      TauCeti.proximalMap g ⟨max (σ k) 0, le_max_right _ _⟩
        (ogaProxY Φ g σ τ θ x0 y0 k +
          σ k • ((1 + θ k) • gradYPhi Φ (ogaProxX Φ g σ τ θ x0 y0 k)
              (ogaProxY Φ g σ τ θ x0 y0 k) -
            θ k • gradYPhi Φ (prevIdx (ogaProxX Φ g σ τ θ x0 y0) k)
              (prevIdx (ogaProxY Φ g σ τ θ x0 y0) k))) := by
  simp only [ogaProxY, ogaProxIter, ogaProxState, ogaProxState_snd, ogaProxX]

/-- Dual update step `(3.4a)` when `0 ≤ σ k`. -/
@[simp]
theorem ogaProxY_succ_of_nonneg {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) {σ : ℕ → ℝ} (τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂)
    {k : ℕ} (hσ : 0 ≤ σ k) :
    ogaProxY Φ g σ τ θ x0 y0 (k + 1) =
      TauCeti.proximalMap g (⟨σ k, hσ⟩ : ℝ≥0)
        (ogaProxY Φ g σ τ θ x0 y0 k +
          σ k • ((1 + θ k) • gradYPhi Φ (ogaProxX Φ g σ τ θ x0 y0 k)
              (ogaProxY Φ g σ τ θ x0 y0 k) -
            θ k • gradYPhi Φ (prevIdx (ogaProxX Φ g σ τ θ x0 y0) k)
              (prevIdx (ogaProxY Φ g σ τ θ x0 y0) k))) := by
  rw [ogaProxY_succ]
  have hnn : (⟨max (σ k) 0, le_max_right _ _⟩ : ℝ≥0) = ⟨σ k, hσ⟩ := NNReal.eq (max_eq_left hσ)
  rw [hnn]

/-- Primal update step `(3.4b)` of OGAProx. -/
theorem ogaProxX_succ {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) (k : ℕ) :
    ogaProxX Φ g σ τ θ x0 y0 (k + 1) =
      TauCeti.proximalMap (fun x ↦ saddleObj Φ g x (ogaProxY Φ g σ τ θ x0 y0 (k + 1)))
        ⟨max (τ k) 0, le_max_right _ _⟩ (ogaProxX Φ g σ τ θ x0 y0 k) := by
  simp only [ogaProxX, ogaProxY, ogaProxIter, ogaProxState]

/-- Primal update step `(3.4b)` when `0 ≤ τ k`. -/
@[simp]
theorem ogaProxX_succ_of_nonneg {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ : ℕ → ℝ) {τ : ℕ → ℝ} (θ : ℕ → ℝ)
    (x0 : H₁) (y0 : H₂) {k : ℕ} (hτ : 0 ≤ τ k) :
    ogaProxX Φ g σ τ θ x0 y0 (k + 1) =
      TauCeti.proximalMap (fun x ↦ saddleObj Φ g x (ogaProxY Φ g σ τ θ x0 y0 (k + 1)))
        (⟨τ k, hτ⟩ : ℝ≥0) (ogaProxX Φ g σ τ θ x0 y0 k) := by
  rw [ogaProxX_succ]
  have hnn : (⟨max (τ k) 0, le_max_right _ _⟩ : ℝ≥0) = ⟨τ k, hτ⟩ := NNReal.eq (max_eq_left hτ)
  rw [hnn]

/-- Domain invariance of OGAProx: for `(x^0, y^0) ∈ domPhiProj Φ × {y | g y ≠ ⊤}` and positive step
sizes `σ_k, τ_k > 0`, every iterate `(x^k, y^k)` remains in `domPhiProj Φ × {y | g y ≠ ⊤}`. -/
theorem ogaProx_mem_domains {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {σ τ : ℕ → ℝ} (θ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤) (k : ℕ) :
    ogaProxX Φ g σ τ θ x0 y0 k ∈ domPhiProj Φ ∧ g (ogaProxY Φ g σ τ θ x0 y0 k) ≠ ⊤ := by
  induction k with
  | zero => simpa using ⟨hx0, hy0⟩
  | succ k _ =>
    have hy_next : g (ogaProxY Φ g σ τ θ x0 y0 (k + 1)) ≠ ⊤ := by
      rw [ogaProxY_succ_of_nonneg Φ g τ θ x0 y0 (hσ k).le]
      exact TauCeti.apply_proximalMap_ne_top hc.g_proper hc.g_convex_epigraph hc.g_lsc
        (show (0 : ℝ≥0) < ⟨σ k, (hσ k).le⟩ from hσ k) _
    have hx_next : ogaProxX Φ g σ τ θ x0 y0 (k + 1) ∈ domPhiProj Φ := by
      rw [ogaProxX_succ_of_nonneg Φ g σ θ x0 y0 (hτ k).le,
        hc.proximalMap_saddleObj_eq hy_next (⟨τ k, (hτ k).le⟩ : ℝ≥0)]
      have hne := TauCeti.apply_proximalMap_ne_top (hc.phi_x_proper hy_next)
        (hc.phi_x_convex hy_next) (hc.phi_x_lsc hy_next)
        (show (0 : ℝ≥0) < ⟨τ k, (hτ k).le⟩ from hτ k) (ogaProxX Φ g σ τ θ x0 y0 k)
      exact ⟨ogaProxY Φ g σ τ θ x0 y0 (k + 1), hne⟩
    exact ⟨hx_next, hy_next⟩

/-- Domain invariance for `prevIdx` of OGAProx iterates. -/
theorem ogaProx_prevIdx_mem_domains {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {σ τ : ℕ → ℝ} (θ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤) (k : ℕ) :
    prevIdx (ogaProxX Φ g σ τ θ x0 y0) k ∈ domPhiProj Φ ∧
      g (prevIdx (ogaProxY Φ g σ τ θ x0 y0) k) ≠ ⊤ := by
  cases k with
  | zero => simpa using ⟨hx0, hy0⟩
  | succ k => exact ogaProx_mem_domains hc θ hσ hτ hx0 hy0 k

/-- Domain invariance for the ergodic averages `ergodicAvg t (ogaProxX ...)` and
`ergodicAvg t (ogaProxY ...)` for all `0 < k`. -/
theorem ogaProx_ergodicAvg_mem_domains {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {σ τ : ℕ → ℝ} (θ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0) {k : ℕ} (hk : 0 < k) :
    ergodicAvg t (ogaProxX Φ g σ τ θ x0 y0) k ∈ domPhiProj Φ ∧
      g (ergodicAvg t (ogaProxY Φ g σ τ θ x0 y0) k) ≠ ⊤ :=
  ⟨ergodicAvg_mem_of_convex hc.domPhiProj_convex ht ht0
      (fun j ↦ (ogaProx_mem_domains hc θ hσ hτ hx0 hy0 (j + 1)).1) hk,
    ergodicAvg_mem_of_convex hc.dom_g_convex ht ht0
      (fun j ↦ (ogaProx_mem_domains hc θ hσ hτ hx0 hy0 (j + 1)).2) hk⟩

/-- Direct instantiation of Fact 3.1 (`(3.2a)` and `(3.2b)` in `.toReal` form) along OGAProx
iterates under `IsOGAProxCoupling`. -/
theorem ogaProx_ergodic_sub_saddle_bounds {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {σ τ : ℕ → ℝ} (θ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0) {k : ℕ} (hk : 0 < k) :
    let x := ogaProxX Φ g σ τ θ x0 y0
    let y := ogaProxY Φ g σ τ θ x0 y0
    (saddleObj Φ g (ergodicAvg t x k) (ergodicAvg t y k)).toReal -
        (saddleObj Φ g xStar yStar).toReal ≤
      (∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k,
          t j * ((saddleObj Φ g (x (j + 1)) (ergodicAvg t y k)).toReal -
            (saddleObj Φ g xStar (y (j + 1))).toReal) ∧
    (saddleObj Φ g xStar yStar).toReal -
        (saddleObj Φ g (ergodicAvg t x k) (ergodicAvg t y k)).toReal ≤
      (∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k,
          t j * ((saddleObj Φ g (x (j + 1)) yStar).toReal -
            (saddleObj Φ g (ergodicAvg t x k) (y (j + 1))).toReal) := by
  obtain ⟨hxStar, hyStar, -, -⟩ := hc.saddlePoint_mem_domains hsad
  have hfX : ∀ y ∈ {z : H₂ | g z ≠ ⊤}, TauCeti.IsProper (fun x ↦ saddleObj Φ g x y) ∧
      Convex ℝ {p : H₁ × ℝ | saddleObj Φ g p.1 y ≤ p.2} := fun y hy ↦
    ⟨(hc.saddleObj_x_regularity hy).1, (hc.saddleObj_x_regularity hy).2.1⟩
  have hfY : ∀ x ∈ domPhiProj Φ, TauCeti.IsProper (fun y ↦ -saddleObj Φ g x y) ∧
      Convex ℝ {p : H₂ × ℝ | -saddleObj Φ g x p.1 ≤ p.2} := fun x hx ↦
    hc.neg_saddleObj_y_regularity hx
  have hxy : ∀ j, ogaProxX Φ g σ τ θ x0 y0 (j + 1) ∈ domPhiProj Φ ∧
      ogaProxY Φ g σ τ θ x0 y0 (j + 1) ∈ {z : H₂ | g z ≠ ⊤} := fun j ↦
    ogaProx_mem_domains hc θ hσ hτ hx0 hy0 (j + 1)
  obtain ⟨hx_hat, hy_hat⟩ := ogaProx_ergodicAvg_mem_domains hc θ hσ hτ hx0 hy0 ht ht0 hk
  exact ⟨toReal_ergodic_sub_saddle_le hc.domPhiProj_convex hc.dom_g_convex hfX hfY hsad
      hxStar hyStar ht ht0 hxy hk
      (fun j _ ↦ hc.saddleObj_ne_top (hxy j).1 hy_hat)
      (fun j _ ↦ hc.saddleObj_ne_bot hxStar (hxy j).2),
    toReal_saddle_sub_ergodic_le hc.domPhiProj_convex hc.dom_g_convex hfX hfY hsad
      hxStar hyStar ht ht0 hxy hk
      (fun j _ ↦ hc.saddleObj_ne_top (hxy j).1 hyStar)
      (fun j _ ↦ hc.saddleObj_ne_bot hx_hat (hxy j).2)⟩

/-- Cumulative step weight `t_k := θ_0 / ∏_{i = 0}^k θ_i` (line 681). -/
@[expose, nolint defsWithUnderscore]
def ogaProxWeight (θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  θ 0 / ∏ i ∈ Finset.range (k + 1), θ i

/-- Definitional unfolding of `ogaProxWeight`. -/
theorem ogaProxWeight_def (θ : ℕ → ℝ) (k : ℕ) :
    ogaProxWeight θ k = θ 0 / ∏ i ∈ Finset.range (k + 1), θ i := rfl

/-- At `k = 0` with `θ 0 ≠ 0`, `ogaProxWeight θ 0 = 1`. -/
@[simp]
theorem ogaProxWeight_zero {θ : ℕ → ℝ} (hθ0 : θ 0 ≠ 0) : ogaProxWeight θ 0 = 1 := by
  simp [ogaProxWeight, div_self hθ0]

/-- Multiplicative recurrence `ogaProxWeight θ (k + 1) = ogaProxWeight θ k / θ (k + 1)`. -/
@[simp]
theorem ogaProxWeight_succ (θ : ℕ → ℝ) (k : ℕ) :
    ogaProxWeight θ (k + 1) = ogaProxWeight θ k / θ (k + 1) := by
  rw [ogaProxWeight, ogaProxWeight, Finset.prod_range_succ, div_div]

/-- When `∀ i, 0 < θ i`, `0 < ogaProxWeight θ k` for all `k`. -/
theorem ogaProxWeight_pos {θ : ℕ → ℝ} (hθ : ∀ i, 0 < θ i) (k : ℕ) : 0 < ogaProxWeight θ k :=
  div_pos (hθ 0) (Finset.prod_pos fun i _ ↦ hθ i)

/-- Partial-gradient difference `q_k := ∇_y Φ(x^k, y^k) - ∇_y Φ(x^{k-1}, y^{k-1})`. -/
@[expose, nolint defsWithUnderscore]
def ogaProxGradDiff {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) (k : ℕ) : H₂ :=
  gradYPhi Φ (ogaProxX Φ g σ τ θ x0 y0 k) (ogaProxY Φ g σ τ θ x0 y0 k) -
    gradYPhi Φ (prevIdx (ogaProxX Φ g σ τ θ x0 y0) k) (prevIdx (ogaProxY Φ g σ τ θ x0 y0) k)

/-- Definitional unfolding of `ogaProxGradDiff`. -/
theorem ogaProxGradDiff_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) (k : ℕ) :
    ogaProxGradDiff Φ g σ τ θ x0 y0 k =
      gradYPhi Φ (ogaProxX Φ g σ τ θ x0 y0 k) (ogaProxY Φ g σ τ θ x0 y0 k) -
        gradYPhi Φ (prevIdx (ogaProxX Φ g σ τ θ x0 y0) k)
          (prevIdx (ogaProxY Φ g σ τ θ x0 y0) k) := rfl

/-- Since `(x^{-1}, y^{-1}) = (x^0, y^0)`, `q_0 = 0`. -/
@[simp, grind =]
theorem ogaProxGradDiff_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (σ τ θ : ℕ → ℝ) (x0 : H₁) (y0 : H₂) :
    ogaProxGradDiff Φ g σ τ θ x0 y0 0 = 0 := by
  simp [ogaProxGradDiff]

/-! ### 3. Lyapunov terms, `q_k` Cauchy–Schwarz bound, and master one-step inequality -/

/-- Energy quantity `a_k(x, y)` (lines 713–717). -/
@[expose, nolint defsWithUnderscore]
def ogaProxA {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (L_yx L_yy : ℝ) (σ τ θ α : ℕ → ℝ)
    (x0 : H₁) (y0 : H₂) (k : ℕ) (x : H₁) (y : H₂) : ℝ :=
  let xk := ogaProxX Φ g σ τ θ x0 y0 k
  let yk := ogaProxY Φ g σ τ θ x0 y0 k
  let xPrev := prevIdx (ogaProxX Φ g σ τ θ x0 y0) k
  let yPrev := prevIdx (ogaProxY Φ g σ τ θ x0 y0) k
  let qk := ogaProxGradDiff Φ g σ τ θ x0 y0 k
  (1 / (2 * τ k)) * ‖x - xk‖ ^ 2 + (1 / (2 * σ k)) * ‖y - yk‖ ^ 2 +
    θ k * ⟪qk, yk - y⟫_ℝ + θ k * (L_yx / (2 * α k)) * ‖xk - xPrev‖ ^ 2 +
    θ k * (L_yy / 2) * ‖yk - yPrev‖ ^ 2

/-- Energy quantity `b_{k+1}(x, y)` (lines 718–722; indexed by `k` so `ogaProxB ... k x y` denotes
`b_{k+1}(x, y)`). -/
@[expose, nolint defsWithUnderscore]
def ogaProxB {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (ν L_yx L_yy : ℝ) (σ τ θ α : ℕ → ℝ)
    (x0 : H₁) (y0 : H₂) (k : ℕ) (x : H₁) (y : H₂) : ℝ :=
  let xk := ogaProxX Φ g σ τ θ x0 y0 k
  let yk := ogaProxY Φ g σ τ θ x0 y0 k
  let x1 := ogaProxX Φ g σ τ θ x0 y0 (k + 1)
  let y1 := ogaProxY Φ g σ τ θ x0 y0 (k + 1)
  let q1 := ogaProxGradDiff Φ g σ τ θ x0 y0 (k + 1)
  (1 / (2 * τ k)) * ‖x - x1‖ ^ 2 + (1 / 2) * (1 / σ k + ν) * ‖y - y1‖ ^ 2 +
    ⟪q1, y1 - y⟫_ℝ + (L_yx / (2 * α (k + 1))) * ‖x1 - xk‖ ^ 2 + (L_yy / 2) * ‖y1 - yk‖ ^ 2

/-- Dissipation quantity `c_k` (lines 723–726). -/
@[expose, nolint defsWithUnderscore]
def ogaProxC {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (L_yx L_yy : ℝ) (σ τ θ α : ℕ → ℝ)
    (x0 : H₁) (y0 : H₂) (k : ℕ) : ℝ :=
  let xk := ogaProxX Φ g σ τ θ x0 y0 k
  let yk := ogaProxY Φ g σ τ θ x0 y0 k
  let x1 := ogaProxX Φ g σ τ θ x0 y0 (k + 1)
  let y1 := ogaProxY Φ g σ τ θ x0 y0 (k + 1)
  (1 / 2) * (1 / τ k - L_yx / α (k + 1)) * ‖x1 - xk‖ ^ 2 +
    (1 / 2) * (1 / σ k - L_yy - θ k * (L_yx * α k + L_yy)) * ‖y1 - yk‖ ^ 2

/-- Definitional unfolding of `ogaProxA`. -/
theorem ogaProxA_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (L_yx L_yy : ℝ) (σ τ θ α : ℕ → ℝ)
    (x0 : H₁) (y0 : H₂) (k : ℕ) (x : H₁) (y : H₂) :
    ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 k x y =
      (1 / (2 * τ k)) * ‖x - ogaProxX Φ g σ τ θ x0 y0 k‖ ^ 2 +
        (1 / (2 * σ k)) * ‖y - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2 +
        θ k * ⟪ogaProxGradDiff Φ g σ τ θ x0 y0 k, ogaProxY Φ g σ τ θ x0 y0 k - y⟫_ℝ +
        θ k * (L_yx / (2 * α k)) *
          ‖ogaProxX Φ g σ τ θ x0 y0 k - prevIdx (ogaProxX Φ g σ τ θ x0 y0) k‖ ^ 2 +
        θ k * (L_yy / 2) *
          ‖ogaProxY Φ g σ τ θ x0 y0 k - prevIdx (ogaProxY Φ g σ τ θ x0 y0) k‖ ^ 2 := rfl

/-- Definitional unfolding of `ogaProxB`. -/
theorem ogaProxB_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (ν L_yx L_yy : ℝ) (σ τ θ α : ℕ → ℝ)
    (x0 : H₁) (y0 : H₂) (k : ℕ) (x : H₁) (y : H₂) :
    ogaProxB Φ g ν L_yx L_yy σ τ θ α x0 y0 k x y =
      (1 / (2 * τ k)) * ‖x - ogaProxX Φ g σ τ θ x0 y0 (k + 1)‖ ^ 2 +
        (1 / 2) * (1 / σ k + ν) * ‖y - ogaProxY Φ g σ τ θ x0 y0 (k + 1)‖ ^ 2 +
        ⟪ogaProxGradDiff Φ g σ τ θ x0 y0 (k + 1), ogaProxY Φ g σ τ θ x0 y0 (k + 1) - y⟫_ℝ +
        (L_yx / (2 * α (k + 1))) *
          ‖ogaProxX Φ g σ τ θ x0 y0 (k + 1) - ogaProxX Φ g σ τ θ x0 y0 k‖ ^ 2 +
        (L_yy / 2) *
          ‖ogaProxY Φ g σ τ θ x0 y0 (k + 1) - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2 := rfl

/-- Definitional unfolding of `ogaProxC`. -/
theorem ogaProxC_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (L_yx L_yy : ℝ) (σ τ θ α : ℕ → ℝ)
    (x0 : H₁) (y0 : H₂) (k : ℕ) :
    ogaProxC Φ g L_yx L_yy σ τ θ α x0 y0 k =
      (1 / 2) * (1 / τ k - L_yx / α (k + 1)) *
          ‖ogaProxX Φ g σ τ θ x0 y0 (k + 1) - ogaProxX Φ g σ τ θ x0 y0 k‖ ^ 2 +
        (1 / 2) * (1 / σ k - L_yy - θ k * (L_yx * α k + L_yy)) *
          ‖ogaProxY Φ g σ τ θ x0 y0 (k + 1) - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2 := rfl

/-- Simplification of `a_0(x, y)` using `(x^{-1}, y^{-1}) = (x^0, y^0)` and `q_0 = 0`. -/
@[simp]
theorem ogaProxA_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) (L_yx L_yy : ℝ) (σ τ θ α : ℕ → ℝ)
    (x0 : H₁) (y0 : H₂) (x : H₁) (y : H₂) :
    ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 0 x y =
      (1 / (2 * τ 0)) * ‖x - x0‖ ^ 2 + (1 / (2 * σ 0)) * ‖y - y0‖ ^ 2 := by
  simp [ogaProxA]

/-- **Gradient-difference inner-product bound** (Fact 3.2(iii) for general
positive `α_k > 0`). -/
theorem abs_inner_ogaProxGradDiff_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {σ τ : ℕ → ℝ} (θ : ℕ → ℝ) {α : ℕ → ℝ} (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k)
    (hα : ∀ k, 0 < α k) {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    (y : H₂) (k : ℕ) :
    |⟪ogaProxGradDiff Φ g σ τ θ x0 y0 k, ogaProxY Φ g σ τ θ x0 y0 k - y⟫_ℝ| ≤
      (L_yx / 2) * (α k * ‖y - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2 +
          (1 / α k) * ‖ogaProxX Φ g σ τ θ x0 y0 k - prevIdx (ogaProxX Φ g σ τ θ x0 y0) k‖ ^ 2) +
        (L_yy / 2) * (‖y - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2 +
          ‖ogaProxY Φ g σ τ θ x0 y0 k - prevIdx (ogaProxY Φ g σ τ θ x0 y0) k‖ ^ 2) := by
  obtain ⟨hxk, hyk⟩ := ogaProx_mem_domains hc θ hσ hτ hx0 hy0 k
  obtain ⟨hxp, hyp⟩ := ogaProx_prevIdx_mem_domains hc θ hσ hτ hx0 hy0 k
  set qk := ogaProxGradDiff Φ g σ τ θ x0 y0 k
  set xk := ogaProxX Φ g σ τ θ x0 y0 k
  set yk := ogaProxY Φ g σ τ θ x0 y0 k
  set xp := prevIdx (ogaProxX Φ g σ τ θ x0 y0) k
  set yp := prevIdx (ogaProxY Φ g σ τ θ x0 y0) k
  have hlip : ‖qk‖ ≤ L_yx * ‖xk - xp‖ + L_yy * ‖yk - yp‖ :=
    hc.gradYPhi_lipschitz hxk hxp hyk hyp
  have hcs : |⟪qk, yk - y⟫_ℝ| ≤ (L_yx * ‖xk - xp‖ + L_yy * ‖yk - yp‖) * ‖y - yk‖ := by
    calc |⟪qk, yk - y⟫_ℝ|
        ≤ ‖qk‖ * ‖yk - y‖ := abs_real_inner_le_norm _ _
      _ = ‖qk‖ * ‖y - yk‖ := by rw [norm_sub_rev]
      _ ≤ (L_yx * ‖xk - xp‖ + L_yy * ‖yk - yp‖) * ‖y - yk‖ :=
        mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
  have hα_pos := hα k
  have hamgm1 : 2 * ‖xk - xp‖ * ‖y - yk‖ ≤
      α k * ‖y - yk‖ ^ 2 + (1 / α k) * ‖xk - xp‖ ^ 2 := by
    have hdiv := div_nonneg (sq_nonneg (α k * ‖y - yk‖ - ‖xk - xp‖)) hα_pos.le
    have hid : (α k * ‖y - yk‖ - ‖xk - xp‖) ^ 2 / α k =
        α k * ‖y - yk‖ ^ 2 + (1 / α k) * ‖xk - xp‖ ^ 2 - 2 * ‖xk - xp‖ * ‖y - yk‖ := by
      field_simp [hα_pos.ne']; ring
    linarith
  have hamgm2 : 2 * ‖yk - yp‖ * ‖y - yk‖ ≤ ‖y - yk‖ ^ 2 + ‖yk - yp‖ ^ 2 := by
    nlinarith [sq_nonneg (‖y - yk‖ - ‖yk - yp‖)]
  nlinarith [mul_le_mul_of_nonneg_left hamgm1 hc.L_yx_nonneg,
    mul_le_mul_of_nonneg_left hamgm2 hc.L_yy_nonneg]

private lemma three_point_norm_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u u1 uk : H) :
    2 * ⟪u - u1, uk - u1⟫_ℝ = ‖u - u1‖ ^ 2 + ‖u1 - uk‖ ^ 2 - ‖u - uk‖ ^ 2 := by
  have h := norm_sub_sq_real (u - u1) (uk - u1)
  have hsub : (u - u1) - (uk - u1) = u - uk := by abel
  rw [hsub, norm_sub_rev uk u1] at h
  linarith

/-- **Master one-step OGAProx descent inequality (`.toReal` form)** for any `μ ≥ 0` on
`domPhiProj Φ × {y | g y ≠ ⊤}` (specializes at `μ = 0` to `Fact 3.2(iv)` and at `μ > 0` to
`Lemma 3.6(ii)`). -/
theorem ogaProx_oneStep_toReal_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy μ : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hφ_sconv : ∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith μ (fun x ↦ Φ x y))
    {σ τ θ α : ℕ → ℝ} (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k) (hθ : ∀ k, 0 ≤ θ k)
    (hα : ∀ k, 0 < α k) {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) (k : ℕ) :
    (saddleObj Φ g (ogaProxX Φ g σ τ θ x0 y0 (k + 1)) y).toReal -
        (saddleObj Φ g x (ogaProxY Φ g σ τ θ x0 y0 (k + 1))).toReal ≤
      ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 k x y -
        (ogaProxB Φ g ν L_yx L_yy σ τ θ α x0 y0 k x y +
          (μ / 2) * ‖x - ogaProxX Φ g σ τ θ x0 y0 (k + 1)‖ ^ 2) -
        ogaProxC Φ g L_yx L_yy σ τ θ α x0 y0 k := by
  obtain ⟨hxk, hyk⟩ := ogaProx_mem_domains hc θ hσ hτ hx0 hy0 k
  obtain ⟨hx1, hy1⟩ := ogaProx_mem_domains hc θ hσ hτ hx0 hy0 (k + 1)
  set xk := ogaProxX Φ g σ τ θ x0 y0 k
  set yk := ogaProxY Φ g σ τ θ x0 y0 k
  set x1 := ogaProxX Φ g σ τ θ x0 y0 (k + 1)
  set y1 := ogaProxY Φ g σ τ θ x0 y0 (k + 1)
  set xp := prevIdx (ogaProxX Φ g σ τ θ x0 y0) k
  set yp := prevIdx (ogaProxY Φ g σ τ θ x0 y0) k
  set qk := ogaProxGradDiff Φ g σ τ θ x0 y0 k
  set q1 := ogaProxGradDiff Φ g σ τ θ x0 y0 (k + 1)
  have hτk := hτ k
  have hσk := hσ k
  have hx1_eq : x1 = TauCeti.proximalMap (fun u ↦ Φ u y1) (⟨τ k, hτk.le⟩ : ℝ≥0) xk := by
    change ogaProxX Φ g σ τ θ x0 y0 (k + 1) = _
    rw [ogaProxX_succ_of_nonneg Φ g σ θ x0 y0 hτk.le,
      hc.proximalMap_saddleObj_eq hy1 (⟨τ k, hτk.le⟩ : ℝ≥0)]
  have hx1_sub : (τ k)⁻¹ • (xk - x1) ∈ TauCeti.subdifferential (innerₗ H₁) (fun u ↦ Φ u y1) x1 := by
    rw [hx1_eq]
    exact TauCeti.smul_sub_proximalMap_mem_subdifferential (hc.phi_x_proper hy1)
      (hc.phi_x_convex hy1) (hc.phi_x_lsc hy1) (show (0 : ℝ≥0) < ⟨τ k, hτk.le⟩ from hτk) xk
  have hstepA_raw := (hφ_sconv y1 hy1).toReal_add_inner_add_sq_le hx1_sub (hc.phi_y_ne_top hx y1)
  rw [real_inner_smul_right] at hstepA_raw
  have h3x := three_point_norm_identity x x1 xk
  have hstepA : (Φ x1 y1).toReal - (Φ x y1).toReal ≤
      (1 / (2 * τ k)) * ‖x - xk‖ ^ 2 - (1 / (2 * τ k) + μ / 2) * ‖x - x1‖ ^ 2 -
        (1 / (2 * τ k)) * ‖x1 - xk‖ ^ 2 := by
    have hid : (τ k)⁻¹ * ⟪x - x1, xk - x1⟫_ℝ =
        (1 / (2 * τ k)) * ‖x - x1‖ ^ 2 + (1 / (2 * τ k)) * ‖x1 - xk‖ ^ 2 -
          (1 / (2 * τ k)) * ‖x - xk‖ ^ 2 := by
      have := congrArg ((1 / (2 * τ k)) * ·) h3x
      field_simp [hτk.ne'] at this ⊢; linarith
    linarith
  set v_k : H₂ := (1 + θ k) • gradYPhi Φ xk yk - θ k • gradYPhi Φ xp yp
  have hv_k : v_k = gradYPhi Φ xk yk + θ k • qk := by
    simp only [v_k, qk, ogaProxGradDiff_def, xk, yk, xp, yp]; module
  have hy1_eq : y1 = TauCeti.proximalMap g (⟨σ k, hσk.le⟩ : ℝ≥0) (yk + σ k • v_k) := by
    change ogaProxY Φ g σ τ θ x0 y0 (k + 1) = _
    exact ogaProxY_succ_of_nonneg Φ g τ θ x0 y0 hσk.le
  have hy1_sub : (σ k)⁻¹ • ((yk + σ k • v_k) - y1) ∈
      TauCeti.subdifferential (innerₗ H₂) g y1 := by
    rw [hy1_eq]
    exact TauCeti.smul_sub_proximalMap_mem_subdifferential hc.g_proper hc.g_convex_epigraph
      hc.g_lsc (show (0 : ℝ≥0) < ⟨σ k, hσk.le⟩ from hσk) (yk + σ k • v_k)
  have hsub_vec : (σ k)⁻¹ • ((yk + σ k • v_k) - y1) = (σ k)⁻¹ • (yk - y1) + v_k := by
    calc (σ k)⁻¹ • ((yk + σ k • v_k) - y1)
        = (σ k)⁻¹ • (yk - y1) + ((σ k)⁻¹ * σ k) • v_k := by
          rw [show (yk + σ k • v_k) - y1 = (yk - y1) + σ k • v_k by abel, smul_add, smul_smul]
      _ = (σ k)⁻¹ • (yk - y1) + v_k := by rw [inv_mul_cancel₀ hσk.ne', one_smul]
  rw [hsub_vec] at hy1_sub
  have hstepB_raw := hc.g_strongConvex.toReal_add_inner_add_sq_le hy1_sub hy
  rw [inner_add_right, real_inner_smul_right] at hstepB_raw
  have h3y := three_point_norm_identity y y1 yk
  have hstepB : (g y1).toReal - (g y).toReal ≤
      (1 / (2 * σ k)) * ‖y - yk‖ ^ 2 - (1 / 2) * (1 / σ k + ν) * ‖y - y1‖ ^ 2 -
        (1 / (2 * σ k)) * ‖y1 - yk‖ ^ 2 - ⟪y - y1, v_k⟫_ℝ := by
    have hid : (σ k)⁻¹ * ⟪y - y1, yk - y1⟫_ℝ =
        (1 / (2 * σ k)) * ‖y - y1‖ ^ 2 + (1 / (2 * σ k)) * ‖y1 - yk‖ ^ 2 -
          (1 / (2 * σ k)) * ‖y - yk‖ ^ 2 := by
      have := congrArg ((1 / (2 * σ k)) * ·) h3y
      field_simp [hσk.ne'] at this ⊢; linarith
    have hnu : (1 / 2) * (1 / σ k + ν) * ‖y - y1‖ ^ 2 =
        (1 / (2 * σ k)) * ‖y - y1‖ ^ 2 + (ν / 2) * ‖y - y1‖ ^ 2 := by ring
    linarith
  have hstepC := hc.toReal_phi_le_add_inner_gradYPhi hx1 y1 y
  have hq1_def : q1 = gradYPhi Φ x1 y1 - gradYPhi Φ xk yk := by
    simp [q1, ogaProxGradDiff_def, x1, y1, xk, yk]
  have hinner_split : ⟪gradYPhi Φ x1 y1, y - y1⟫_ℝ - ⟪y - y1, v_k⟫_ℝ =
      -⟪q1, y1 - y⟫_ℝ + θ k * ⟪qk, yk - y⟫_ℝ + θ k * ⟪qk, y1 - yk⟫_ℝ := by
    have hq1_in : ⟪gradYPhi Φ x1 y1, y - y1⟫_ℝ - ⟪gradYPhi Φ xk yk, y - y1⟫_ℝ =
        -⟪q1, y1 - y⟫_ℝ := by
      rw [← inner_sub_left, ← hq1_def, show y - y1 = -(y1 - y) by abel, inner_neg_right]
    have hqk_in : -⟪qk, y - y1⟫_ℝ = ⟪qk, yk - y⟫_ℝ + ⟪qk, y1 - yk⟫_ℝ := by
      rw [← inner_neg_right, show -(y - y1) = (yk - y) + (y1 - yk) by abel, inner_add_right]
    rw [hv_k, real_inner_comm (gradYPhi Φ xk yk + θ k • qk) (y - y1), inner_add_left,
      real_inner_smul_left]
    linear_combination hq1_in + θ k * hqk_in
  have hqk_y1 := abs_inner_ogaProxGradDiff_le hc θ hσ hτ hα hx0 hy0 y1 k
  have hqk_neg : ⟪qk, y1 - yk⟫_ℝ ≤ |⟪qk, yk - y1⟫_ℝ| := by
    rw [show y1 - yk = -(yk - y1) by abel, inner_neg_right]; exact neg_le_abs _
  have hstepE : θ k * ⟪qk, y1 - yk⟫_ℝ ≤
      θ k * ((L_yx / 2) * (α k * ‖y1 - yk‖ ^ 2 + (1 / α k) * ‖xk - xp‖ ^ 2) +
        (L_yy / 2) * (‖y1 - yk‖ ^ 2 + ‖yk - yp‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hqk_neg.trans hqk_y1) (hθ k)
  have hf1 := hc.toReal_saddleObj hx1 hy
  have hf2 := hc.toReal_saddleObj hx hy1
  change (saddleObj Φ g x1 y).toReal - (saddleObj Φ g x y1).toReal ≤
    ((1 / (2 * τ k)) * ‖x - xk‖ ^ 2 + (1 / (2 * σ k)) * ‖y - yk‖ ^ 2 +
      θ k * ⟪qk, yk - y⟫_ℝ + θ k * (L_yx / (2 * α k)) * ‖xk - xp‖ ^ 2 +
      θ k * (L_yy / 2) * ‖yk - yp‖ ^ 2) -
    (((1 / (2 * τ k)) * ‖x - x1‖ ^ 2 + (1 / 2) * (1 / σ k + ν) * ‖y - y1‖ ^ 2 +
      ⟪q1, y1 - y⟫_ℝ + (L_yx / (2 * α (k + 1))) * ‖x1 - xk‖ ^ 2 +
      (L_yy / 2) * ‖y1 - yk‖ ^ 2) + (μ / 2) * ‖x - x1‖ ^ 2) -
    ((1 / 2) * (1 / τ k - L_yx / α (k + 1)) * ‖x1 - xk‖ ^ 2 +
      (1 / 2) * (1 / σ k - L_yy - θ k * (L_yx * α k + L_yy)) * ‖y1 - yk‖ ^ 2)
  have hring_c :
      (L_yx / (2 * α (k + 1))) * ‖x1 - xk‖ ^ 2 +
        (1 / 2) * (1 / τ k - L_yx / α (k + 1)) * ‖x1 - xk‖ ^ 2 =
      (1 / (2 * τ k)) * ‖x1 - xk‖ ^ 2 := by
    field_simp [(hα (k + 1)).ne', hτk.ne']; ring
  have hring_y :
      (L_yy / 2) * ‖y1 - yk‖ ^ 2 +
        (1 / 2) * (1 / σ k - L_yy - θ k * (L_yx * α k + L_yy)) * ‖y1 - yk‖ ^ 2 +
        (1 / 2) * (θ k * (L_yx * α k + L_yy)) * ‖y1 - yk‖ ^ 2 =
      (1 / (2 * σ k)) * ‖y1 - yk‖ ^ 2 := by
    field_simp [hσk.ne']; ring
  have hring_a :
      θ k * ((L_yx / 2) * (α k * ‖y1 - yk‖ ^ 2 + (1 / α k) * ‖xk - xp‖ ^ 2) +
        (L_yy / 2) * (‖y1 - yk‖ ^ 2 + ‖yk - yp‖ ^ 2)) =
      θ k * (L_yx / (2 * α k)) * ‖xk - xp‖ ^ 2 + θ k * (L_yy / 2) * ‖yk - yp‖ ^ 2 +
        (1 / 2) * (θ k * (L_yx * α k + L_yy)) * ‖y1 - yk‖ ^ 2 := by
    field_simp [(hα k).ne']; ring
  have hring_x : (1 / (2 * τ k) + μ / 2) * ‖x - x1‖ ^ 2 =
      (1 / (2 * τ k)) * ‖x - x1‖ ^ 2 + (μ / 2) * ‖x - x1‖ ^ 2 := by ring
  linarith

/-- **Master one-step OGAProx descent inequality (`EReal` form)** for ALL `(x, y) ∈ H₁ × H₂` and
any `μ ≥ 0` (outside `domPhiProj Φ × {y | g y ≠ ⊤}`, the LHS is `⊥`). -/
theorem ogaProx_oneStep_ereal_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy μ : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hφ_sconv : ∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith μ (fun x ↦ Φ x y))
    {σ τ θ α : ℕ → ℝ} (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k) (hθ : ∀ k, 0 ≤ θ k)
    (hα : ∀ k, 0 < α k) {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    (x : H₁) (y : H₂) (k : ℕ) :
    saddleObj Φ g (ogaProxX Φ g σ τ θ x0 y0 (k + 1)) y -
        saddleObj Φ g x (ogaProxY Φ g σ τ θ x0 y0 (k + 1)) ≤
      ((ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 k x y -
        (ogaProxB Φ g ν L_yx L_yy σ τ θ α x0 y0 k x y +
          (μ / 2) * ‖x - ogaProxX Φ g σ τ θ x0 y0 (k + 1)‖ ^ 2) -
        ogaProxC Φ g L_yx L_yy σ τ θ α x0 y0 k : ℝ) : EReal) := by
  obtain ⟨hx1, hy1⟩ := ogaProx_mem_domains hc θ hσ hτ hx0 hy0 (k + 1)
  by_cases hx : x ∈ domPhiProj Φ
  · by_cases hy : g y ≠ ⊤
    · have hreal := ogaProx_oneStep_toReal_le hc hφ_sconv hσ hτ hθ hα hx0 hy0 hx hy k
      rw [← EReal.coe_toReal (hc.saddleObj_ne_top hx1 hy) (hc.saddleObj_ne_bot hx1 hy),
        ← EReal.coe_toReal (hc.saddleObj_ne_top hx hy1) (hc.saddleObj_ne_bot hx hy1),
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hreal
    · push Not at hy
      have hbot1 : saddleObj Φ g (ogaProxX Φ g σ τ θ x0 y0 (k + 1)) y = ⊥ := by
        rw [saddleObj, hy, ← EReal.coe_toReal (hc.phi_y_ne_top hx1 y) (hc.phi_ne_bot _ y)]
        rfl
      rw [hbot1, sub_eq_add_neg, EReal.bot_add]
      exact bot_le
  · have htop2 : saddleObj Φ g x (ogaProxY Φ g σ τ θ x0 y0 (k + 1)) = ⊤ := by
      rw [saddleObj, IsOGAProxCoupling.phi_eq_top_of_not_mem x hx,
        ← EReal.coe_toReal hy1 (hc.g_proper.ne_bot _), EReal.top_sub_coe]
    have hntop1 : saddleObj Φ g (ogaProxX Φ g σ τ θ x0 y0 (k + 1)) y ≠ ⊤ := by
      rw [saddleObj, ← EReal.coe_toReal (hc.phi_y_ne_top hx1 y) (hc.phi_ne_bot _ y)]
      induction hgy : g y with
      | bot => exact absurd hgy (hc.g_proper.ne_bot y)
      | top => simp
      | coe r => rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
    rw [htop2, sub_eq_add_neg, EReal.neg_top]
    induction hs1 : saddleObj Φ g (ogaProxX Φ g σ τ θ x0 y0 (k + 1)) y with
    | bot => simp
    | top => exact absurd hs1 hntop1
    | coe r => simp

end Papers.arxiv_2310_20146
