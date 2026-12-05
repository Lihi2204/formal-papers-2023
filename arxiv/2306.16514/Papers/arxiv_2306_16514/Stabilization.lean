module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Paulina Sepulveda-Salas, Maciej
   Paszyński, "Solver algorithm for stabilized space-time formulation of advection-dominated
   diffusion problem", arXiv:2306.16514, https://arxiv.org/abs/2306.16514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16514.Defs
public import Papers.arxiv_2306_16514.Formulation
import all Papers.arxiv_2306_16514.Defs
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Constrained Least-Squares Saddle-Point Optimality and Brezzi Well-Posedness

Formalizes the continuous variational results in Section 4 (`\label{Sec:Stabilization}`) of
`arXiv:2306.16514` (*Solver algorithm for stabilized space-time formulation of
advection-dominated diffusion problem*):

1. Saddle-point characterization of `SolvesSaddlePointSystem` (`\eqref{eq:system}`) for the
   Lagrangian `lagrangianG` (`solvesSaddlePointSystem_iff_saddlePoint`).
2. Equivalence between constrained minimization of `leastSquaresJ` (`\eqref{eq:stab}`) and
   existence of a discrete Lagrange multiplier `lam ∈ Qₕ`
   (`solvesSaddlePointSystem_implies_constrained_min`, `constrained_min_iff_exists_multiplier`).
3. Equivalence between the condensed saddle-point formulation `\eqref{eq:system}` on
   `HDivSpace.hDivOfW1pVecSubmodule Uₕ` and the expanded four-equation system
   `\eqref{eq:constraint-problem}` (`solvesSaddlePointSystem_iff_expanded`).
4. Continuous well-posedness of `\eqref{eq:system}` on `(HDivSpace ΩT × V₀) × L²(Ω_T)` via
   Brezzi's saddle-point splitting theorem `ContinuousLinearMap.existsUnique_saddlePoint`
   (`lsPrimalForm`, `lsConstraintForm`, `existsUnique_continuous_saddlePoint`).

## Main declarations

* `solvesSaddlePointSystem_iff_saddlePoint`
* `solvesSaddlePointSystem_implies_constrained_min`
* `constrained_min_iff_exists_multiplier`
* `solvesSaddlePointSystem_iff_expanded`
* `lsPrimalForm`, `lsPrimalForm_apply`, `lsConstraintForm`, `lsConstraintForm_apply`
* `existsUnique_continuous_saddlePoint`

## Source correspondence

* `camwa.tex` (`arXiv:2306.16514`), Section 4
  (`\label{Sec:Stabilization}`, eqs. `\eqref{eq:stab}`, `\eqref{eq:system}`,
  `\eqref{eq:constraint-problem}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16514

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal

section Section4Stabilization

private def l2Inner {ΩT : Opens SpaceTimePoint}
    (u v : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) : ℝ := ⟪u, v⟫_ℝ

private lemma l2Inner_add_left {ΩT : Opens SpaceTimePoint}
    (u₁ u₂ v : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    l2Inner (u₁ + u₂) v = l2Inner u₁ v + l2Inner u₂ v := inner_add_left u₁ u₂ v

private lemma l2Inner_add_right {ΩT : Opens SpaceTimePoint}
    (u v₁ v₂ : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    l2Inner u (v₁ + v₂) = l2Inner u v₁ + l2Inner u v₂ := inner_add_right u v₁ v₂

private lemma l2Inner_sub_left {ΩT : Opens SpaceTimePoint}
    (u₁ u₂ v : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    l2Inner (u₁ - u₂) v = l2Inner u₁ v - l2Inner u₂ v := inner_sub_left u₁ u₂ v

private lemma l2Inner_sub_right {ΩT : Opens SpaceTimePoint}
    (u v₁ v₂ : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    l2Inner u (v₁ - v₂) = l2Inner u v₁ - l2Inner u v₂ := inner_sub_right u v₁ v₂

private lemma l2Inner_smul_left {ΩT : Opens SpaceTimePoint} (c : ℝ)
    (u v : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    l2Inner (c • u) v = c * l2Inner u v := real_inner_smul_left u v c

private lemma l2Inner_zero_left {ΩT : Opens SpaceTimePoint}
    (v : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) : l2Inner 0 v = 0 := inner_zero_left v

private lemma l2Inner_zero_right {ΩT : Opens SpaceTimePoint}
    (u : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) : l2Inner u 0 = 0 := inner_zero_right u

private lemma l2Inner_comm {ΩT : Opens SpaceTimePoint}
    (u v : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    l2Inner u v = l2Inner v u := real_inner_comm v u

private lemma l2Inner_sub_add_sub_left {ΩT : Opens SpaceTimePoint}
    (a₁ a₂ b₁ b₂ c : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    l2Inner ((a₁ + a₂) - (b₁ + b₂)) c = l2Inner (a₁ - b₁) c + l2Inner (a₂ - b₂) c := by
  have heq : (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) := by abel
  exact (congrArg (fun x ↦ l2Inner x c) heq).trans (l2Inner_add_left _ _ c)

private def lsBilinear {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2)
    (τ : HDivSpace ΩT) (w : W1p volume ΩT 2) : ℝ :=
  l2Inner (σ.spatialX - advDiffOpX ε β φ) (τ.spatialX - advDiffOpX ε β w) +
    l2Inner (σ.spatialY - advDiffOpY ε β φ) (τ.spatialY - advDiffOpY ε β w) +
    l2Inner (σ.timeComp - W1p.value φ) (τ.timeComp - W1p.value w)

private lemma lsBilinear_eq_inner {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2)
    (τ : HDivSpace ΩT) (w : W1p volume ΩT 2) :
    lsBilinear ε β σ φ τ w =
      ⟪σ.spatialX - advDiffOpX ε β φ, τ.spatialX - advDiffOpX ε β w⟫_ℝ +
        ⟪σ.spatialY - advDiffOpY ε β φ, τ.spatialY - advDiffOpY ε β w⟫_ℝ +
        ⟪σ.timeComp - W1p.value φ, τ.timeComp - W1p.value w⟫_ℝ := rfl

private lemma lsBilinear_self_eq {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2) :
    lsBilinear ε β σ φ σ φ = 2 * leastSquaresJ ε β σ φ := by
  rw [lsBilinear_eq_inner, leastSquaresJ_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private lemma lsBilinear_comm {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2)
    (τ : HDivSpace ΩT) (w : W1p volume ΩT 2) :
    lsBilinear ε β σ φ τ w = lsBilinear ε β τ w σ φ := by
  rw [lsBilinear, lsBilinear, l2Inner_comm (σ.spatialX - advDiffOpX ε β φ),
    l2Inner_comm (σ.spatialY - advDiffOpY ε β φ), l2Inner_comm (σ.timeComp - W1p.value φ)]

private lemma lsBilinear_add_left {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (σ₁ σ₂ : HDivSpace ΩT) (φ₁ φ₂ : W1p volume ΩT 2)
    (τ : HDivSpace ΩT) (w : W1p volume ΩT 2) :
    lsBilinear ε β (σ₁ + σ₂) (φ₁ + φ₂) τ w =
      lsBilinear ε β σ₁ φ₁ τ w + lsBilinear ε β σ₂ φ₂ τ w := by
  have hval_add : W1p.value (φ₁ + φ₂) = W1p.value φ₁ + W1p.value φ₂ := by
    simp only [← W1p.valueL_apply, map_add]
  have hx :
      l2Inner ((σ₁ + σ₂).spatialX - advDiffOpX ε β (φ₁ + φ₂)) (τ.spatialX - advDiffOpX ε β w) =
        l2Inner (σ₁.spatialX - advDiffOpX ε β φ₁) (τ.spatialX - advDiffOpX ε β w) +
          l2Inner (σ₂.spatialX - advDiffOpX ε β φ₂) (τ.spatialX - advDiffOpX ε β w) :=
    (congrArg₂ (fun a b ↦ l2Inner (a - b) _) (HDivSpace.spatialX_add σ₁ σ₂)
      (map_add (advDiffOpX ε β) φ₁ φ₂)).trans (l2Inner_sub_add_sub_left _ _ _ _ _)
  have hy :
      l2Inner ((σ₁ + σ₂).spatialY - advDiffOpY ε β (φ₁ + φ₂)) (τ.spatialY - advDiffOpY ε β w) =
        l2Inner (σ₁.spatialY - advDiffOpY ε β φ₁) (τ.spatialY - advDiffOpY ε β w) +
          l2Inner (σ₂.spatialY - advDiffOpY ε β φ₂) (τ.spatialY - advDiffOpY ε β w) :=
    (congrArg₂ (fun a b ↦ l2Inner (a - b) _) (HDivSpace.spatialY_add σ₁ σ₂)
      (map_add (advDiffOpY ε β) φ₁ φ₂)).trans (l2Inner_sub_add_sub_left _ _ _ _ _)
  have ht :
      l2Inner ((σ₁ + σ₂).timeComp - W1p.value (φ₁ + φ₂)) (τ.timeComp - W1p.value w) =
        l2Inner (σ₁.timeComp - W1p.value φ₁) (τ.timeComp - W1p.value w) +
          l2Inner (σ₂.timeComp - W1p.value φ₂) (τ.timeComp - W1p.value w) :=
    (congrArg₂ (fun a b ↦ l2Inner (a - b) _) (HDivSpace.timeComp_add σ₁ σ₂) hval_add).trans
      (l2Inner_sub_add_sub_left _ _ _ _ _)
  rw [lsBilinear, lsBilinear, lsBilinear]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) hx hy) ht).trans (by ring)

private lemma lsBilinear_add_right {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2)
    (τ₁ τ₂ : HDivSpace ΩT) (w₁ w₂ : W1p volume ΩT 2) :
    lsBilinear ε β σ φ (τ₁ + τ₂) (w₁ + w₂) =
      lsBilinear ε β σ φ τ₁ w₁ + lsBilinear ε β σ φ τ₂ w₂ := by
  rw [lsBilinear_comm, lsBilinear_add_left, lsBilinear_comm ε β τ₁ w₁, lsBilinear_comm ε β τ₂ w₂]

private lemma lsBilinear_smul_left {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (c : ℝ) (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2)
    (τ : HDivSpace ΩT) (w : W1p volume ΩT 2) :
    lsBilinear ε β (c • σ) (c • φ) τ w = c * lsBilinear ε β σ φ τ w := by
  simp only [lsBilinear, HDivSpace.spatialX_smul, HDivSpace.spatialY_smul, HDivSpace.timeComp_smul,
    map_smul, ← W1p.valueL_apply, ← smul_sub, l2Inner_smul_left]
  ring

private lemma lsBilinear_smul_right {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (c : ℝ) (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2)
    (τ : HDivSpace ΩT) (w : W1p volume ΩT 2) :
    lsBilinear ε β σ φ (c • τ) (c • w) = c * lsBilinear ε β σ φ τ w := by
  rw [lsBilinear_comm, lsBilinear_smul_left, lsBilinear_comm]

private lemma leastSquaresJ_add {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (σ δσ : HDivSpace ΩT) (φ w : W1p volume ΩT 2) :
    leastSquaresJ ε β (σ + δσ) (φ + w) =
      leastSquaresJ ε β σ φ + lsBilinear ε β σ φ δσ w + leastSquaresJ ε β δσ w := by
  have h2 :
      2 * leastSquaresJ ε β (σ + δσ) (φ + w) =
        2 * (leastSquaresJ ε β σ φ + lsBilinear ε β σ φ δσ w + leastSquaresJ ε β δσ w) := by
    rw [← lsBilinear_self_eq, lsBilinear_add_left, lsBilinear_add_right, lsBilinear_add_right,
      lsBilinear_comm ε β δσ w σ φ, lsBilinear_self_eq, lsBilinear_self_eq]
    ring
  linarith

private lemma leastSquaresJ_smul {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (t : ℝ) (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2) :
    leastSquaresJ ε β (t • σ) (t • φ) = t ^ 2 * leastSquaresJ ε β σ φ := by
  have h2 :
      2 * leastSquaresJ ε β (t • σ) (t • φ) = 2 * (t ^ 2 * leastSquaresJ ε β σ φ) := by
    rw [← lsBilinear_self_eq, lsBilinear_smul_left, lsBilinear_smul_right, lsBilinear_self_eq]
    ring
  linarith

private lemma lagrangianG_add {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (σ δσ : HDivSpace ΩT) (φ w : W1p volume ΩT 2)
    (lam : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    lagrangianG ε β f (σ + δσ) (φ + w) lam =
      lagrangianG ε β f σ φ lam +
        (lsBilinear ε β σ φ δσ w + ⟪δσ.div, lam⟫_ℝ) +
        leastSquaresJ ε β δσ w := by
  rw [lagrangianG_def, lagrangianG_def, leastSquaresJ_add, HDivSpace.div_add]
  have hdiv : ⟪σ.div + δσ.div - f, lam⟫_ℝ = ⟪σ.div - f, lam⟫_ℝ + ⟪δσ.div, lam⟫_ℝ := by
    have heq : σ.div + δσ.div - f = (σ.div - f) + δσ.div := by abel
    exact (congrArg (fun x ↦ ⟪x, lam⟫_ℝ) heq).trans (inner_add_left _ _ _)
  rw [hdiv]
  ring

private lemma solvesSaddlePointSystem_iff_split {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (SigmaH : Submodule ℝ (HDivSpace ΩT))
    (V₀ : Submodule ℝ (W1p volume ΩT 2))
    (Qₕ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))))
    (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2)
    (lam : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    SolvesSaddlePointSystem ε β f SigmaH V₀ Qₕ σ φ lam ↔
      (∀ τ ∈ SigmaH, ∀ w ∈ V₀, lsBilinear ε β σ φ τ w + ⟪τ.div, lam⟫_ℝ = 0) ∧
        (∀ μ ∈ Qₕ, ⟪σ.div - f, μ⟫_ℝ = 0) := by
  constructor
  · intro h
    refine ⟨fun τ hτ w hw ↦ ?_, fun μ hμ ↦ ?_⟩
    · have h0 := h τ hτ w hw 0 Qₕ.zero_mem
      simpa only [lsBilinear_eq_inner, inner_zero_right, add_zero] using h0
    · have h0 := h 0 SigmaH.zero_mem 0 V₀.zero_mem μ hμ
      have hls0 : lsBilinear ε β σ φ 0 0 = 0 := by
        simpa using lsBilinear_smul_right ε β 0 σ φ 0 0
      change lsBilinear ε β σ φ 0 0 + ⟪(0 : HDivSpace ΩT).div, lam⟫_ℝ + ⟪σ.div - f, μ⟫_ℝ = 0 at h0
      rw [hls0, HDivSpace.div_zero, inner_zero_left, zero_add, zero_add] at h0
      exact h0
  · rintro ⟨h1, h2⟩
    intro τ hτ w hw μ hμ
    have ha := h1 τ hτ w hw
    have hb := h2 μ hμ
    change lsBilinear ε β σ φ τ w + ⟪τ.div, lam⟫_ℝ + ⟪σ.div - f, μ⟫_ℝ = 0
    linarith

private lemma linear_eq_zero_of_quadratic_nonneg {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * b) : a = 0 := by
  by_contra ha
  let t : ℝ := -a / (2 * (b + 1))
  have hquad := h t
  have hval : t * a + t ^ 2 * b = -a ^ 2 * (b + 2) / (4 * (b + 1) ^ 2) := by
    dsimp only [t]; field_simp; ring
  rw [hval] at hquad
  have hnum : -a ^ 2 * (b + 2) < 0 := by nlinarith [sq_pos_of_ne_zero ha]
  have hden : 0 < 4 * (b + 1) ^ 2 := by positivity
  linarith [div_neg_of_neg_of_pos hnum hden]

/-- Saddle-point characterization of `SolvesSaddlePointSystem`: `(σ, φ, lam)` solves
`\eqref{eq:system}` if and only if `(σ.div - f, μ)_{L²} = 0` for all `μ ∈ Qₕ` and
`G(σ, φ, lam) ≤ G(τ, φ + w, lam)` for all `(τ, w) ∈ SigmaH × V₀`. -/
theorem solvesSaddlePointSystem_iff_saddlePoint {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (SigmaH : Submodule ℝ (HDivSpace ΩT)) (V₀ : Submodule ℝ (W1p volume ΩT 2))
    (Qₕ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))))
    {σ : HDivSpace ΩT} (hσ : σ ∈ SigmaH) (φ : W1p volume ΩT 2)
    (lam : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    SolvesSaddlePointSystem ε β f SigmaH V₀ Qₕ σ φ lam ↔
      (∀ μ ∈ Qₕ, ⟪σ.div - f, μ⟫_ℝ = 0) ∧
        ∀ τ ∈ SigmaH, ∀ w ∈ V₀,
          lagrangianG ε β f σ φ lam ≤ lagrangianG ε β f τ (φ + w) lam := by
  rw [solvesSaddlePointSystem_iff_split]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun τ hτ w hw ↦ ?_⟩, fun ⟨h2, hmin⟩ ↦ ⟨fun δσ hδσ w hw ↦ ?_, h2⟩⟩
  · have hdecomp : τ = σ + (τ - σ) := (add_sub_cancel σ τ).symm
    rw [hdecomp, lagrangianG_add, h1 (τ - σ) (SigmaH.sub_mem hτ hσ) w hw]
    linarith [leastSquaresJ_nonneg ε β (τ - σ) w]
  · refine linear_eq_zero_of_quadratic_nonneg (leastSquaresJ_nonneg ε β δσ w) fun t ↦ ?_
    have hle := hmin (σ + t • δσ) (SigmaH.add_mem hσ (SigmaH.smul_mem t hδσ))
      (t • w) (V₀.smul_mem t hw)
    rw [lagrangianG_add, lsBilinear_smul_right, leastSquaresJ_smul, HDivSpace.div_smul,
      real_inner_smul_left] at hle
    linarith

/-- Constrained least-squares optimality: any solution `(σ, φ, lam)` of `SolvesSaddlePointSystem`
with `σ ∈ SigmaH` and `lam ∈ Qₕ` minimizes `leastSquaresJ` over all `(τ, φ + w)` satisfying
the discrete divergence constraint `(τ.div - f, μ)_{L²} = 0` for all `μ ∈ Qₕ`. -/
theorem solvesSaddlePointSystem_implies_constrained_min {ΩT : Opens SpaceTimePoint}
    (ε : ℝ) (β : SpacePoint) (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (SigmaH : Submodule ℝ (HDivSpace ΩT)) (V₀ : Submodule ℝ (W1p volume ΩT 2))
    (Qₕ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))))
    {σ : HDivSpace ΩT} (hσ : σ ∈ SigmaH) (φ : W1p volume ΩT 2)
    {lam : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))} (hlam : lam ∈ Qₕ)
    (hsol : SolvesSaddlePointSystem ε β f SigmaH V₀ Qₕ σ φ lam) :
    (∀ μ ∈ Qₕ, ⟪σ.div - f, μ⟫_ℝ = 0) ∧
      ∀ τ ∈ SigmaH, ∀ w ∈ V₀,
        (∀ μ ∈ Qₕ, ⟪τ.div - f, μ⟫_ℝ = 0) →
          leastSquaresJ ε β σ φ ≤ leastSquaresJ ε β τ (φ + w) := by
  rw [solvesSaddlePointSystem_iff_split] at hsol
  refine ⟨hsol.2, fun τ hτ w hw hτdiv ↦ ?_⟩
  have hδdiv : ⟪(τ - σ).div, lam⟫_ℝ = 0 := by
    have heq : (τ - σ).div = (τ.div - f) - (σ.div - f) := by
      rw [sub_eq_add_neg, HDivSpace.div_add]
      have hneg : (-σ).div = -σ.div := by simpa using HDivSpace.div_smul (-1 : ℝ) σ
      rw [hneg]; abel
    rw [heq, inner_sub_left, hτdiv lam hlam, hsol.2 lam hlam, sub_zero]
  have hlin : lsBilinear ε β σ φ (τ - σ) w = 0 := by
    linarith [hsol.1 (τ - σ) (SigmaH.sub_mem hτ hσ) w hw, hδdiv]
  have hdecomp : τ = σ + (τ - σ) := (add_sub_cancel σ τ).symm
  rw [hdecomp, leastSquaresJ_add, hlin]
  linarith [leastSquaresJ_nonneg ε β (τ - σ) w]

/-- Equivalence between constrained least-squares minimization and existence of a discrete
Lagrange multiplier `lam ∈ Qₕ` solving `SolvesSaddlePointSystem` when `Qₕ` is finite-dimensional.
-/
theorem constrained_min_iff_exists_multiplier {ΩT : Opens SpaceTimePoint}
    (ε : ℝ) (β : SpacePoint) (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (SigmaH : Submodule ℝ (HDivSpace ΩT)) (V₀ : Submodule ℝ (W1p volume ΩT 2))
    (Qₕ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))))
    [FiniteDimensional ℝ Qₕ] {σ : HDivSpace ΩT} (hσ : σ ∈ SigmaH) (φ : W1p volume ΩT 2) :
    ((∀ μ ∈ Qₕ, ⟪σ.div - f, μ⟫_ℝ = 0) ∧
        ∀ τ ∈ SigmaH, ∀ w ∈ V₀,
          (∀ μ ∈ Qₕ, ⟪τ.div - f, μ⟫_ℝ = 0) →
            leastSquaresJ ε β σ φ ≤ leastSquaresJ ε β τ (φ + w)) ↔
      ∃ lam ∈ Qₕ, SolvesSaddlePointSystem ε β f SigmaH V₀ Qₕ σ φ lam := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hσdiv, hmin⟩
    have hker_vanish : ∀ δσ ∈ SigmaH, ∀ w ∈ V₀,
        (∀ μ ∈ Qₕ, ⟪δσ.div, μ⟫_ℝ = 0) → lsBilinear ε β σ φ δσ w = 0 := by
      intro δσ hδσ w hw hδdiv
      refine linear_eq_zero_of_quadratic_nonneg (leastSquaresJ_nonneg ε β δσ w) fun t ↦ ?_
      have hτdiv : ∀ μ ∈ Qₕ, ⟪(σ + t • δσ).div - f, μ⟫_ℝ = 0 := by
        intro μ hμ
        have heq : (σ + t • δσ).div - f = (σ.div - f) + t • δσ.div := by
          rw [HDivSpace.div_add, HDivSpace.div_smul]; abel
        rw [heq, inner_add_left, real_inner_smul_left, hσdiv μ hμ, hδdiv μ hμ, mul_zero, add_zero]
      have hle := hmin (σ + t • δσ) (SigmaH.add_mem hσ (SigmaH.smul_mem t hδσ))
        (t • w) (V₀.smul_mem t hw) hτdiv
      rw [leastSquaresJ_add, lsBilinear_smul_right, leastSquaresJ_smul] at hle; linarith
    obtain ⟨B, hB⟩ :
        ∃ B : SigmaH →ₗ[ℝ] (Qₕ →ₗ[ℝ] ℝ), ∀ δσ : SigmaH, ∀ q : Qₕ, B δσ q = ⟪δσ.1.div, q.1⟫_ℝ :=
      ⟨{ toFun := fun δσ ↦ ((innerSL ℝ δσ.1.div).toLinearMap).comp Qₕ.subtype
         map_add' := fun x y ↦ by ext q; simp [HDivSpace.div_add]
         map_smul' := fun c x ↦ by ext q; simp [HDivSpace.div_smul] }, fun _ _ ↦ rfl⟩
    obtain ⟨L, hL⟩ :
        ∃ L : SigmaH →ₗ[ℝ] ℝ, ∀ δσ : SigmaH, L δσ = -lsBilinear ε β σ φ δσ.1 0 :=
      ⟨{ toFun := fun δσ ↦ -lsBilinear ε β σ φ δσ.1 0
         map_add' := fun x y ↦ by
           have hadd := lsBilinear_add_right ε β σ φ x.1 y.1 (0 : W1p volume ΩT 2) 0
           rw [add_zero] at hadd
           change -lsBilinear ε β σ φ (x.1 + y.1) 0 =
             -lsBilinear ε β σ φ x.1 0 + -lsBilinear ε β σ φ y.1 0
           rw [hadd]; ring
         map_smul' := fun c x ↦ by
           have hsm := lsBilinear_smul_right ε β c σ φ x.1 (0 : W1p volume ΩT 2)
           rw [smul_zero] at hsm
           change -lsBilinear ε β σ φ (c • x.1) 0 =
             (RingHom.id ℝ) c • -lsBilinear ε β σ φ x.1 0
           rw [hsm, RingHom.id_apply, smul_eq_mul]; ring }, fun _ ↦ rfl⟩
    have hker_le : LinearMap.ker B ≤ LinearMap.ker L := by
      intro δσ hδσ
      rw [LinearMap.mem_ker] at hδσ ⊢
      have horth : ∀ μ ∈ Qₕ, ⟪δσ.1.div, μ⟫_ℝ = 0 := fun μ hμ ↦ by
        rw [← hB δσ ⟨μ, hμ⟩]; exact congrFun (congrArg DFunLike.coe hδσ) ⟨μ, hμ⟩
      rw [hL, neg_eq_zero]; exact hker_vanish δσ.1 δσ.2 0 V₀.zero_mem horth
    let Lq : LinearMap.range B →ₗ[ℝ] ℝ :=
      (LinearMap.ker B).liftQ L hker_le ∘ₗ (LinearMap.quotKerEquivRange B).symm.toLinearMap
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range B)
    let ψ : (Qₕ →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ := Lq.comp (Submodule.projectionOnto (LinearMap.range B) K hK)
    have hψB : ∀ δσ : SigmaH, ψ (B δσ) = L δσ := by
      intro δσ
      have hmem : B δσ ∈ LinearMap.range B := ⟨δσ, rfl⟩
      simp only [ψ, Lq, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hK ⟨B δσ, hmem⟩]
      change (LinearMap.ker B).liftQ L hker_le
        ((LinearMap.quotKerEquivRange B).symm ⟨B δσ, hmem⟩) = L δσ
      have hquot :
          (LinearMap.quotKerEquivRange B).symm ⟨B δσ, hmem⟩ = Submodule.Quotient.mk δσ := by
        apply (LinearMap.quotKerEquivRange B).injective
        simp only [LinearEquiv.apply_symm_apply]; rfl
      exact congrArg ((LinearMap.ker B).liftQ L hker_le) hquot
    let lam₀ : Qₕ := (Module.evalEquiv ℝ Qₕ).symm ψ
    refine ⟨lam₀.1, lam₀.2, ?_⟩
    rw [solvesSaddlePointSystem_iff_split]
    refine ⟨fun δσ hδσ w hw ↦ ?_, hσdiv⟩
    have hw0 : lsBilinear ε β σ φ 0 w = 0 :=
      hker_vanish 0 SigmaH.zero_mem w hw (fun _ _ ↦ by simp)
    have hsplit : lsBilinear ε β σ φ δσ w = lsBilinear ε β σ φ δσ 0 + lsBilinear ε β σ φ 0 w := by
      have hadd := lsBilinear_add_right ε β σ φ δσ 0 (0 : W1p volume ΩT 2) w
      rwa [add_zero, zero_add] at hadd
    have hdiv_lam : ⟪δσ.div, lam₀.1⟫_ℝ = -lsBilinear ε β σ φ δσ 0 := by
      calc ⟪δσ.div, lam₀.1⟫_ℝ = (B ⟨δσ, hδσ⟩) lam₀ := (hB ⟨δσ, hδσ⟩ lam₀).symm
        _ = (Module.evalEquiv ℝ Qₕ lam₀) (B ⟨δσ, hδσ⟩) := rfl
        _ = ψ (B ⟨δσ, hδσ⟩) :=
          DFunLike.congr_fun (LinearEquiv.apply_symm_apply (Module.evalEquiv ℝ Qₕ) ψ) (B ⟨δσ, hδσ⟩)
        _ = L ⟨δσ, hδσ⟩ := hψB ⟨δσ, hδσ⟩
        _ = -lsBilinear ε β σ φ δσ 0 := hL ⟨δσ, hδσ⟩
    linarith
  · rintro ⟨lam, hlam, hsol⟩
    exact solvesSaddlePointSystem_implies_constrained_min ε β f SigmaH V₀ Qₕ hσ φ hlam hsol

/-- Equivalence between the condensed saddle-point formulation `\eqref{eq:system}` on
`HDivSpace.hDivOfW1pVecSubmodule Uₕ` and the expanded four-equation system
`\eqref{eq:constraint-problem}`. -/
theorem solvesSaddlePointSystem_iff_expanded {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (Uₕ V₀ : Submodule ℝ (W1p volume ΩT 2))
    (Qₕ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))))
    (σ : Fin 3 → W1p volume ΩT 2) (φ : W1p volume ΩT 2)
    (lam : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    SolvesSaddlePointSystem ε β f (HDivSpace.hDivOfW1pVecSubmodule Uₕ) V₀ Qₕ
        (HDivSpace.ofW1pVec σ) φ lam ↔
      SolvesExpandedConstraintSystem ε β f Uₕ V₀ Qₕ σ φ lam := by
  rw [solvesSaddlePointSystem_iff_split]
  let eq1Expr (w : W1p volume ΩT 2) : ℝ :=
    l2Inner (W1p.value φ) (W1p.value w) +
      (l2Inner (advDiffOpX ε β φ) (advDiffOpX ε β w) +
        l2Inner (advDiffOpY ε β φ) (advDiffOpY ε β w)) -
      l2Inner (W1p.value (σ 2)) (W1p.value w) -
      (l2Inner (W1p.value (σ 0)) (advDiffOpX ε β w) +
        l2Inner (W1p.value (σ 1)) (advDiffOpY ε β w))
  let eq2Expr (τstar : W1p volume ΩT 2) : ℝ :=
    -l2Inner (W1p.value φ) (W1p.value τstar) +
      l2Inner (W1p.value (σ 2)) (W1p.value τstar) +
      l2Inner lam (w1pPartialL volume ΩT 2 τstar)
  let eq3Expr (τx τy : W1p volume ΩT 2) : ℝ :=
    -(l2Inner (advDiffOpX ε β φ) (W1p.value τx) + l2Inner (advDiffOpY ε β φ) (W1p.value τy)) +
      (l2Inner (W1p.value (σ 0)) (W1p.value τx) + l2Inner (W1p.value (σ 1)) (W1p.value τy)) +
      l2Inner lam (w1pPartialL volume ΩT 0 τx + w1pPartialL volume ΩT 1 τy)
  let rhsExpr (τx τy τstar w : W1p volume ΩT 2) : ℝ :=
    eq1Expr w + eq2Expr τstar + eq3Expr τx τy
  change ((∀ τ ∈ HDivSpace.hDivOfW1pVecSubmodule Uₕ, ∀ w ∈ V₀,
        lsBilinear ε β (HDivSpace.ofW1pVec σ) φ τ w + l2Inner τ.div lam = 0) ∧
      ∀ μ ∈ Qₕ, l2Inner ((HDivSpace.ofW1pVec σ).div - f) μ = 0) ↔
    (∀ w ∈ V₀, eq1Expr w = 0) ∧ (∀ τstar ∈ Uₕ, eq2Expr τstar = 0) ∧
      (∀ τx ∈ Uₕ, ∀ τy ∈ Uₕ, eq3Expr τx τy = 0) ∧
      (∀ μ ∈ Qₕ, l2Inner (w1pPartialL volume ΩT 2 (σ 2)) μ +
        l2Inner (w1pPartialL volume ΩT 0 (σ 0) + w1pPartialL volume ΩT 1 (σ 1)) μ = l2Inner f μ)
  have hvec_eq (τ : Fin 3 → W1p volume ΩT 2) : ![τ 0, τ 1, τ 2] = τ := by
    ext j; fin_cases j <;> rfl
  have hdiv_ofVec (τ : Fin 3 → W1p volume ΩT 2) :
      (HDivSpace.ofW1pVec τ).div =
        w1pPartialL volume ΩT 2 (τ 2) + w1pPartialL volume ΩT 0 (τ 0) +
          w1pPartialL volume ΩT 1 (τ 1) := by
    conv_lhs => rw [← hvec_eq τ]
    exact div_ofW1pVec_eq_sum_partials (τ 2) (τ 0) (τ 1)
  have hdiv_eq :
      (∀ μ ∈ Qₕ, l2Inner ((HDivSpace.ofW1pVec σ).div - f) μ = 0) ↔
        ∀ μ ∈ Qₕ, l2Inner (w1pPartialL volume ΩT 2 (σ 2)) μ +
          l2Inner (w1pPartialL volume ΩT 0 (σ 0) + w1pPartialL volume ΩT 1 (σ 1)) μ =
          l2Inner f μ := by
    refine forall₂_congr fun μ _ ↦ ?_
    rw [hdiv_ofVec σ]
    have heq : w1pPartialL volume ΩT 2 (σ 2) + w1pPartialL volume ΩT 0 (σ 0) +
        w1pPartialL volume ΩT 1 (σ 1) - f =
        (w1pPartialL volume ΩT 2 (σ 2) +
          (w1pPartialL volume ΩT 0 (σ 0) + w1pPartialL volume ΩT 1 (σ 1))) - f := by abel
    exact iff_of_eq ((congrArg (fun x ↦ l2Inner x μ = 0) heq).trans
      (by rw [l2Inner_sub_left, sub_eq_zero, l2Inner_add_left]))
  have hform_eval (τvec : Fin 3 → W1p volume ΩT 2) (w : W1p volume ΩT 2) :
      lsBilinear ε β (HDivSpace.ofW1pVec σ) φ (HDivSpace.ofW1pVec τvec) w +
          l2Inner (HDivSpace.ofW1pVec τvec).div lam = rhsExpr (τvec 0) (τvec 1) (τvec 2) w := by
    have hix : l2Inner ((HDivSpace.ofW1pVec σ).spatialX - advDiffOpX ε β φ)
          ((HDivSpace.ofW1pVec τvec).spatialX - advDiffOpX ε β w) =
        l2Inner (W1p.value (σ 0) - advDiffOpX ε β φ) (W1p.value (τvec 0) - advDiffOpX ε β w) :=
      congrArg₂ (fun a b ↦ l2Inner (a - advDiffOpX ε β φ) (b - advDiffOpX ε β w))
        (HDivSpace.spatialX_ofW1pVec σ) (HDivSpace.spatialX_ofW1pVec τvec)
    have hiy : l2Inner ((HDivSpace.ofW1pVec σ).spatialY - advDiffOpY ε β φ)
          ((HDivSpace.ofW1pVec τvec).spatialY - advDiffOpY ε β w) =
        l2Inner (W1p.value (σ 1) - advDiffOpY ε β φ) (W1p.value (τvec 1) - advDiffOpY ε β w) :=
      congrArg₂ (fun a b ↦ l2Inner (a - advDiffOpY ε β φ) (b - advDiffOpY ε β w))
        (HDivSpace.spatialY_ofW1pVec σ) (HDivSpace.spatialY_ofW1pVec τvec)
    have hit : l2Inner ((HDivSpace.ofW1pVec σ).timeComp - W1p.value φ)
          ((HDivSpace.ofW1pVec τvec).timeComp - W1p.value w) =
        l2Inner (W1p.value (σ 2) - W1p.value φ) (W1p.value (τvec 2) - W1p.value w) :=
      congrArg₂ (fun a b ↦ l2Inner (a - W1p.value φ) (b - W1p.value w))
        (HDivSpace.timeComp_ofW1pVec σ) (HDivSpace.timeComp_ofW1pVec τvec)
    have hid : l2Inner (HDivSpace.ofW1pVec τvec).div lam =
        l2Inner lam (w1pPartialL volume ΩT 2 (τvec 2)) +
          l2Inner lam (w1pPartialL volume ΩT 0 (τvec 0) + w1pPartialL volume ΩT 1 (τvec 1)) := by
      rw [hdiv_ofVec τvec]
      simp only [l2Inner_add_left, l2Inner_add_right, l2Inner_comm (w1pPartialL volume ΩT _ _) lam]
      ring
    have hsum : lsBilinear ε β (HDivSpace.ofW1pVec σ) φ (HDivSpace.ofW1pVec τvec) w +
          l2Inner (HDivSpace.ofW1pVec τvec).div lam =
        (l2Inner (W1p.value (σ 0) - advDiffOpX ε β φ) (W1p.value (τvec 0) - advDiffOpX ε β w) +
          l2Inner (W1p.value (σ 1) - advDiffOpY ε β φ) (W1p.value (τvec 1) - advDiffOpY ε β w) +
          l2Inner (W1p.value (σ 2) - W1p.value φ) (W1p.value (τvec 2) - W1p.value w)) +
          (l2Inner lam (w1pPartialL volume ΩT 2 (τvec 2)) +
            l2Inner lam (w1pPartialL volume ΩT 0 (τvec 0) + w1pPartialL volume ΩT 1 (τvec 1))) :=
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hix hiy) hit) hid
    have hrearr14 : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ d₁ d₂ : ℝ,
        ((a₁ - a₃ - (a₂ - a₄)) + (b₁ - b₃ - (b₂ - b₄)) + (c₁ - c₃ - (c₂ - c₄))) + (d₁ + d₂) =
          (c₄ + (a₄ + b₄) - c₂ - (a₂ + b₂)) + (-c₃ + c₁ + d₁) +
            (-(a₃ + b₃) + (a₁ + b₁) + d₂) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
    have hlin :
        (l2Inner (W1p.value (σ 0) - advDiffOpX ε β φ) (W1p.value (τvec 0) - advDiffOpX ε β w) +
          l2Inner (W1p.value (σ 1) - advDiffOpY ε β φ) (W1p.value (τvec 1) - advDiffOpY ε β w) +
          l2Inner (W1p.value (σ 2) - W1p.value φ) (W1p.value (τvec 2) - W1p.value w)) +
          (l2Inner lam (w1pPartialL volume ΩT 2 (τvec 2)) +
            l2Inner lam (w1pPartialL volume ΩT 0 (τvec 0) + w1pPartialL volume ΩT 1 (τvec 1))) =
          rhsExpr (τvec 0) (τvec 1) (τvec 2) w := by
      dsimp only [rhsExpr, eq1Expr, eq2Expr, eq3Expr]
      simp only [l2Inner_sub_left, l2Inner_sub_right]
      exact hrearr14 (l2Inner (W1p.value (σ 0)) (W1p.value (τvec 0)))
        (l2Inner (W1p.value (σ 0)) (advDiffOpX ε β w))
        (l2Inner (advDiffOpX ε β φ) (W1p.value (τvec 0)))
        (l2Inner (advDiffOpX ε β φ) (advDiffOpX ε β w))
        (l2Inner (W1p.value (σ 1)) (W1p.value (τvec 1)))
        (l2Inner (W1p.value (σ 1)) (advDiffOpY ε β w))
        (l2Inner (advDiffOpY ε β φ) (W1p.value (τvec 1)))
        (l2Inner (advDiffOpY ε β φ) (advDiffOpY ε β w))
        (l2Inner (W1p.value (σ 2)) (W1p.value (τvec 2)))
        (l2Inner (W1p.value (σ 2)) (W1p.value w))
        (l2Inner (W1p.value φ) (W1p.value (τvec 2)))
        (l2Inner (W1p.value φ) (W1p.value w))
        (l2Inner lam (w1pPartialL volume ΩT 2 (τvec 2)))
        (l2Inner lam (w1pPartialL volume ΩT 0 (τvec 0) + w1pPartialL volume ΩT 1 (τvec 1)))
    exact hsum.trans hlin
  have hv0 : W1p.value (0 : W1p volume ΩT 2) = 0 := by simp only [← W1p.valueL_apply, map_zero]
  have hzVal (u : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
      l2Inner u (W1p.value (0 : W1p volume ΩT 2)) = 0 :=
    (congrArg (l2Inner u) hv0).trans (l2Inner_zero_right u)
  have hzOpX (u : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
      l2Inner u (advDiffOpX ε β (0 : W1p volume ΩT 2)) = 0 :=
    (congrArg (l2Inner u) (map_zero (advDiffOpX ε β))).trans (l2Inner_zero_right u)
  have hzOpY (u : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
      l2Inner u (advDiffOpY ε β (0 : W1p volume ΩT 2)) = 0 :=
    (congrArg (l2Inner u) (ContinuousLinearMap.map_zero (advDiffOpY ε β))).trans
      (l2Inner_zero_right u)
  have heq10 : eq1Expr 0 = 0 := by
    have h6 : ∀ a b c d e f : ℝ, a = 0 → b = 0 → c = 0 → d = 0 → e = 0 → f = 0 →
        a + (b + c) - d - (e + f) = 0 := by intros; subst_vars; ring
    exact h6 _ _ _ _ _ _ (hzVal _) (hzOpX _) (hzOpY _) (hzVal _) (hzOpX _) (hzOpY _)
  have heq20 : eq2Expr 0 = 0 := by
    have h3 : ∀ a b c : ℝ, a = 0 → b = 0 → c = 0 → -a + b + c = 0 := by intros; subst_vars; ring
    exact h3 _ _ _ (hzVal _) (hzVal _)
      ((congrArg (l2Inner lam) (ContinuousLinearMap.map_zero (w1pPartialL volume ΩT 2))).trans
        (l2Inner_zero_right lam))
  have heq30 : eq3Expr 0 0 = 0 := by
    have hp01 : w1pPartialL volume ΩT 0 (0 : W1p volume ΩT 2) +
        w1pPartialL volume ΩT 1 (0 : W1p volume ΩT 2) = 0 :=
      (congrArg₂ (· + ·) (ContinuousLinearMap.map_zero (w1pPartialL volume ΩT 0))
        (ContinuousLinearMap.map_zero (w1pPartialL volume ΩT 1))).trans
        (add_zero (0 : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))))
    have h5 : ∀ a b c d e : ℝ, a = 0 → b = 0 → c = 0 → d = 0 → e = 0 →
        -(a + b) + (c + d) + e = 0 := by intros; subst_vars; ring
    exact h5 _ _ _ _ _ (hzVal _) (hzVal _) (hzVal _) (hzVal _)
      ((congrArg (l2Inner lam) hp01).trans (l2Inner_zero_right lam))
  have hform_args (τx τy τstar w : W1p volume ΩT 2) :
      lsBilinear ε β (HDivSpace.ofW1pVec σ) φ (HDivSpace.ofW1pVec ![τx, τy, τstar]) w +
          l2Inner (HDivSpace.ofW1pVec ![τx, τy, τstar]).div lam =
        eq1Expr w + eq2Expr τstar + eq3Expr τx τy :=
    hform_eval ![τx, τy, τstar] w
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, hdiv_eq.mp h2⟩
    · intro w hw
      have hz : (![0, 0, 0] : Fin 3 → W1p volume ΩT 2) = 0 := by ext j; fin_cases j <;> rfl
      have h0 : lsBilinear ε β (HDivSpace.ofW1pVec σ) φ (HDivSpace.ofW1pVec ![0, 0, 0]) w +
          l2Inner (HDivSpace.ofW1pVec ![0, 0, 0]).div lam = 0 := by
        rw [hz, HDivSpace.ofW1pVec_zero]; exact h1 0 (Submodule.zero_mem _) w hw
      have h0' := (hform_args 0 0 0 w).symm.trans h0
      linarith [heq20, heq30, h0']
    · intro τstar hτstar
      have hmem : HDivSpace.ofW1pVec ![0, 0, τstar] ∈ HDivSpace.hDivOfW1pVecSubmodule Uₕ := by
        rw [HDivSpace.ofW1pVec_mem_hDivOfW1pVecSubmodule_iff]
        intro j; fin_cases j <;> simp [Uₕ.zero_mem, hτstar]
      have h0' := (hform_args 0 0 τstar 0).symm.trans (h1 _ hmem 0 V₀.zero_mem)
      linarith [heq10, heq30, h0']
    · intro τx hτx τy hτy
      have hmem : HDivSpace.ofW1pVec ![τx, τy, 0] ∈ HDivSpace.hDivOfW1pVecSubmodule Uₕ := by
        rw [HDivSpace.ofW1pVec_mem_hDivOfW1pVecSubmodule_iff]
        intro j; fin_cases j <;> simp [Uₕ.zero_mem, hτx, hτy]
      have h0' := (hform_args τx τy 0 0).symm.trans (h1 _ hmem 0 V₀.zero_mem)
      linarith [heq10, heq20, h0']
  · rintro ⟨heq1, heq2, heq3, heq4⟩
    refine ⟨?_, hdiv_eq.mpr heq4⟩
    intro τ hτ w hw
    rw [HDivSpace.mem_hDivOfW1pVecSubmodule_iff] at hτ
    obtain ⟨τvec, hτvec, rfl⟩ := hτ
    have hev := hform_eval τvec w
    linarith [hev, heq1 w hw, heq2 (τvec 2) (hτvec 2),
      heq3 (τvec 0) (hτvec 0) (τvec 1) (hτvec 1)]

private def lsPrimalFormAux {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (V₀ : Submodule ℝ (W1p volume ΩT 2)) :
    WithLp 2 (HDivSpace ΩT × V₀) →L[ℝ] WithLp 2 (HDivSpace ΩT × V₀) →L[ℝ] ℝ :=
  let fstL := WithLp.fstL 2 ℝ (HDivSpace ΩT) V₀
  let sndL := V₀.subtypeL.comp (WithLp.sndL 2 ℝ (HDivSpace ΩT) V₀)
  let rx := (HDivSpace.coordL ΩT 0).comp fstL - (advDiffOpX ε β).comp sndL
  let ry := (HDivSpace.coordL ΩT 1).comp fstL - (advDiffOpY ε β).comp sndL
  let rt := (HDivSpace.coordL ΩT 2).comp fstL - W1p.valueL.comp sndL
  (innerSL ℝ).bilinearComp rx rx + (innerSL ℝ).bilinearComp ry ry + (innerSL ℝ).bilinearComp rt rt

/-- Continuous least-squares primal bilinear form
`a((σ, φ), (τ, w)) = (σ_x - ℒ_x φ, τ_x - ℒ_x w)_{L²} + (σ_y - ℒ_y φ, τ_y - ℒ_y w)_{L²}`
`+ (σ_* - φ, τ_* - w)_{L²}` on `WithLp 2 (HDivSpace ΩT × V₀)`. -/
def lsPrimalForm {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (V₀ : Submodule ℝ (W1p volume ΩT 2)) :
    WithLp 2 (HDivSpace ΩT × V₀) →L[ℝ] WithLp 2 (HDivSpace ΩT × V₀) →L[ℝ] ℝ :=
  lsPrimalFormAux ε β V₀

@[simp]
theorem lsPrimalForm_apply {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (V₀ : Submodule ℝ (W1p volume ΩT 2)) (u v : WithLp 2 (HDivSpace ΩT × V₀)) :
    lsPrimalForm ε β V₀ u v =
      ⟪(WithLp.ofLp u).1.spatialX - advDiffOpX ε β (WithLp.ofLp u).2.1,
          (WithLp.ofLp v).1.spatialX - advDiffOpX ε β (WithLp.ofLp v).2.1⟫_ℝ +
        ⟪(WithLp.ofLp u).1.spatialY - advDiffOpY ε β (WithLp.ofLp u).2.1,
          (WithLp.ofLp v).1.spatialY - advDiffOpY ε β (WithLp.ofLp v).2.1⟫_ℝ +
        ⟪(WithLp.ofLp u).1.timeComp - W1p.value (WithLp.ofLp u).2.1,
          (WithLp.ofLp v).1.timeComp - W1p.value (WithLp.ofLp v).2.1⟫_ℝ := by
  simp only [lsPrimalForm, lsPrimalFormAux, add_apply, ContinuousLinearMap.bilinearComp_apply,
    sub_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, innerSL_apply_apply, W1p.valueL_apply]; rfl

/-- Continuous space-time divergence constraint form `b((σ, φ), μ) = (div_{x,t} σ, μ)_{L²}`
on `WithLp 2 (HDivSpace ΩT × V₀) × L²(Ω_T)`. -/
def lsConstraintForm {ΩT : Opens SpaceTimePoint} (V₀ : Submodule ℝ (W1p volume ΩT 2)) :
    WithLp 2 (HDivSpace ΩT × V₀) →L[ℝ]
      Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) →L[ℝ] ℝ :=
  (innerSL ℝ).comp ((HDivSpace.divL ΩT).comp (WithLp.fstL 2 ℝ (HDivSpace ΩT) V₀))

@[simp]
theorem lsConstraintForm_apply {ΩT : Opens SpaceTimePoint} (V₀ : Submodule ℝ (W1p volume ΩT 2))
    (u : WithLp 2 (HDivSpace ΩT × V₀))
    (μ : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    lsConstraintForm V₀ u μ = ⟪(WithLp.ofLp u).1.div, μ⟫_ℝ := by
  simp [lsConstraintForm]

/-- Well-posedness (existence and uniqueness) of the continuous constrained least-squares
saddle-point system `\eqref{eq:system}` on `(HDivSpace ΩT × V₀) × L²(Ω_T)` via Brezzi's
saddle-point splitting theorem (`ContinuousLinearMap.existsUnique_saddlePoint`). -/
theorem existsUnique_continuous_saddlePoint {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (V₀ : Submodule ℝ (W1p volume ΩT 2)) [CompleteSpace V₀]
    {α β₀ : ℝ} (hα : 0 < α)
    (ha : ∀ u ∈ (lsConstraintForm V₀).ker, α * ‖u‖ ^ 2 ≤ lsPrimalForm ε β V₀ u u)
    (hb : (lsConstraintForm V₀).flip.SatisfiesInfSupWith β₀) :
    ∃! sol : HDivSpace ΩT × V₀ × Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)),
      SolvesSaddlePointSystem ε β f ⊤ V₀ ⊤ sol.1 sol.2.1.1 sol.2.2 := by
  let : CompleteSpace (HDivJetLp ΩT) := WithLp.instProdCompleteSpace 2 _ _
  let : CompleteSpace (HDivSpace ΩT) := (hDivSubmodule ΩT).isClosed.completeSpace_coe
  let : CompleteSpace (WithLp 2 (HDivSpace ΩT × V₀)) :=
    WithLp.instProdCompleteSpace 2 (HDivSpace ΩT) V₀
  obtain ⟨up, hup, huniq⟩ := ContinuousLinearMap.existsUnique_saddlePoint
    (a := lsPrimalForm ε β V₀) (b := lsConstraintForm V₀) hα ha hb
    (0 : StrongDual ℝ (WithLp 2 (HDivSpace ΩT × V₀))) (innerSL ℝ f)
  have hrel
      (p : WithLp 2 (HDivSpace ΩT × V₀) × Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
      SolvesSaddlePointSystem ε β f ⊤ V₀ ⊤ (WithLp.ofLp p.1).1 (WithLp.ofLp p.1).2.1 p.2 ↔
        (∀ v : WithLp 2 (HDivSpace ΩT × V₀),
            lsPrimalForm ε β V₀ p.1 v + lsConstraintForm V₀ v p.2 =
              (0 : StrongDual ℝ (WithLp 2 (HDivSpace ΩT × V₀))) v) ∧
          ∀ q : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)),
            lsConstraintForm V₀ p.1 q = innerSL ℝ f q := by
    constructor
    · intro hsol
      have hq_all : ∀ q : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)),
          lsConstraintForm V₀ p.1 q = innerSL ℝ f q := by
        intro q
        have h0 := hsol 0 trivial 0 V₀.zero_mem q trivial
        simp only [HDivSpace.spatialX_zero, HDivSpace.spatialY_zero, HDivSpace.timeComp_zero,
          ← W1p.valueL_apply, map_zero, sub_self, inner_zero_right, HDivSpace.div_zero,
          inner_zero_left, add_zero, zero_add] at h0
        rw [inner_sub_left] at h0
        simp only [lsConstraintForm_apply, innerSL_apply_apply]
        exact sub_eq_zero.mp h0
      refine ⟨fun v ↦ ?_, hq_all⟩
      have h0 := hsol (WithLp.ofLp v).1 trivial (WithLp.ofLp v).2.1 (WithLp.ofLp v).2.2 p.2 trivial
      let lhs :=
        (l2Inner ((WithLp.ofLp p.1).1.spatialX - advDiffOpX ε β (WithLp.ofLp p.1).2.1)
            ((WithLp.ofLp v).1.spatialX - advDiffOpX ε β (WithLp.ofLp v).2.1) +
          l2Inner ((WithLp.ofLp p.1).1.spatialY - advDiffOpY ε β (WithLp.ofLp p.1).2.1)
            ((WithLp.ofLp v).1.spatialY - advDiffOpY ε β (WithLp.ofLp v).2.1) +
          l2Inner ((WithLp.ofLp p.1).1.timeComp - W1p.value (WithLp.ofLp p.1).2.1)
            ((WithLp.ofLp v).1.timeComp - W1p.value (WithLp.ofLp v).2.1)) +
          l2Inner (WithLp.ofLp v).1.div p.2
      have hqp2 : l2Inner (WithLp.ofLp p.1).1.div p.2 = l2Inner f p.2 :=
        (lsConstraintForm_apply V₀ p.1 p.2).symm.trans
          ((hq_all p.2).trans (innerSL_apply_apply ℝ f p.2))
      have hz : l2Inner ((WithLp.ofLp p.1).1.div - f) p.2 = 0 :=
        (l2Inner_sub_left (WithLp.ofLp p.1).1.div f p.2).trans (sub_eq_zero.mpr hqp2)
      have h01 : lhs + l2Inner ((WithLp.ofLp p.1).1.div - f) p.2 = 0 := h0
      rw [hz, add_zero] at h01
      exact (congrArg₂ (· + ·) (lsPrimalForm_apply ε β V₀ p.1 v)
        (lsConstraintForm_apply V₀ v p.2)).trans (h01.trans (zero_apply v).symm)
    · rintro ⟨h1, h2⟩ τ _ w hw μ _
      have hv := (h1 (WithLp.toLp 2 (τ, ⟨w, hw⟩))).trans (zero_apply _)
      have hq := (lsConstraintForm_apply V₀ p.1 μ).symm.trans
        ((h2 μ).trans (innerSL_apply_apply ℝ f μ))
      have hv' :
          l2Inner ((WithLp.ofLp p.1).1.spatialX - advDiffOpX ε β (WithLp.ofLp p.1).2.1)
              (τ.spatialX - advDiffOpX ε β w) +
            l2Inner ((WithLp.ofLp p.1).1.spatialY - advDiffOpY ε β (WithLp.ofLp p.1).2.1)
              (τ.spatialY - advDiffOpY ε β w) +
            l2Inner ((WithLp.ofLp p.1).1.timeComp - W1p.value (WithLp.ofLp p.1).2.1)
              (τ.timeComp - W1p.value w) +
            l2Inner τ.div p.2 = 0 :=
        (congrArg₂ (· + ·) (lsPrimalForm_apply ε β V₀ p.1 (WithLp.toLp 2 (τ, ⟨w, hw⟩)))
          (lsConstraintForm_apply V₀ (WithLp.toLp 2 (τ, ⟨w, hw⟩)) p.2)).symm.trans hv
      have hsub0 : l2Inner ((WithLp.ofLp p.1).1.div - f) μ = 0 :=
        (l2Inner_sub_left (WithLp.ofLp p.1).1.div f μ).trans (sub_eq_zero.mpr hq)
      exact (congrArg (· + l2Inner ((WithLp.ofLp p.1).1.div - f) μ) hv').trans
        (by rw [hsub0, add_zero])
  let sol₀ : HDivSpace ΩT × V₀ × Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
    ((WithLp.ofLp up.1).1, (WithLp.ofLp up.1).2, up.2)
  refine ⟨sol₀, (hrel up).mpr hup, fun sol hsol ↦ ?_⟩
  have hsol' : SolvesSaddlePointSystem ε β f ⊤ V₀ ⊤
      (WithLp.ofLp (WithLp.toLp 2 (sol.1, sol.2.1))).1
      (WithLp.ofLp (WithLp.toLp 2 (sol.1, sol.2.1))).2.1 sol.2.2 := hsol
  have heq := huniq (WithLp.toLp 2 (sol.1, sol.2.1), sol.2.2) ((hrel _).mp hsol')
  have h1' : (sol.1, sol.2.1) = WithLp.ofLp up.1 := congrArg WithLp.ofLp (congrArg Prod.fst heq)
  have ha : sol.1 = sol₀.1 := congrArg (fun p : HDivSpace ΩT × V₀ ↦ p.1) h1'
  have hb : sol.2.1 = sol₀.2.1 := congrArg (fun p : HDivSpace ΩT × V₀ ↦ p.2) h1'
  have hc : sol.2.2 = sol₀.2.2 :=
    congrArg (fun p : WithLp 2 (HDivSpace ΩT × V₀) ×
      Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) ↦ p.2) heq
  exact Prod.ext ha (Prod.ext hb hc)

end Section4Stabilization
end Papers.arxiv_2306_16514
end
