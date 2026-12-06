module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs
public import Papers.arxiv_2308_13308.DConnection

import Papers.arxiv_2308_13308.AdaptedCalculus
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Curvature d-Tensors and Exact Curvature Decompositions

Formalizes the curvature d-tensor components `(R_ν^μ_{ρσ}, R_b^a_{ρσ}, P_ν^μ_{ρd}, P_b^a_{ρd},
S_ν^μ_{ab}, S_b^a_{cd})` of the metrical d-connection `D` and proves the exact curvature
decompositions in terms of the base Riemannian curvature `K_ν^μ_{ρσ}` and the conformal factor
`f` under standard Lean axioms, from Section 2 (Eqs. (208)--(235)) of
*Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime* (`arXiv:2308.13308v1`).

## Main declarations

* Curvature d-tensors (Eqs. (208)--(213)): `horizCurvR`, `mixedCurvR`, `mixedTorsionP`,
  `tildeCHorizCovDeriv`, `dConnCHorizCovDeriv`, `horizCurvP`, `vertCurvP`, `horizCurvS`,
  `vertCurvS`.
* Decomposition pieces (Eqs. (227)--(235)): `baseRiemannK`, `curvDecompL`, `curvDecompM`,
  `curvDecompTildeL`, `curvDecompTildeM`.
* Exact decompositions (Eqs. (217)--(223)): `horizCurvR_eq_decomp`, `mixedCurvR_eq_decomp`,
  `horizCurvS_eq_zero`, `vertCurvS_eq_decomp`.
* Antisymmetry and Riemannian limit theorems: `horizCurvR_antisymm`, `mixedCurvR_antisymm`,
  `horizCurvS_antisymm`, `vertCurvS_antisymm`, `baseRiemannK_antisymm`,
  `horizCurvR_const_factor`, `horizCurvR_riemannianLimit`, `vertCurvS_base_factor`,
  `vertCurvS_const_factor`, `horizCurvP_const_factor`.

## Source correspondence

* `apssamp.tex` (Sec. 2, Eqs. (208)--(235)): curvature d-tensors of `D`, exact curvature
  decompositions `(R_ν^μ_{ρσ}, R_b^a_{ρσ}, S_ν^μ_{ab}, S_b^a_{cd})`, and base Riemann curvature `K`.

## Formalization Notes

None in the curvature d-tensor definitions or decompositions (Eqs. (208)--(235)).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology FinslerGeometry
open scoped ContDiff

/-! ### 1. Curvature d-Tensor Components (Eqs. (208)--(213)) -/

section CurvatureDefs

private lemma sum_sub_swap_neg {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∑ k : ι, (a k - b k) = -∑ k : ι, (b k - a k) := by
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {n : ℕ}
variable (γ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
  (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Horizontal curvature d-tensor `R_ν^μ_{ρσ}` (Eq. (208)). -/
@[nolint defsWithUnderscore] def horizCurvR (nu mu rho sigma : Fin n) : ℝ :=
  adaptedDeriv N (fun q ↦ dConnL γ N f q mu nu rho) sigma p -
    adaptedDeriv N (fun q ↦ dConnL γ N f q mu nu sigma) rho p +
    ∑ k : Fin n, (dConnL γ N f p k nu rho * dConnL γ N f p mu k sigma -
      dConnL γ N f p k nu sigma * dConnL γ N f p mu k rho) +
    ∑ c : Fin n, dConnTildeC f p mu nu c * nonlinIntegrability N p c rho sigma

/-- Definitional formula for `horizCurvR`. -/
theorem horizCurvR_def (nu mu rho sigma : Fin n) : horizCurvR γ N f p nu mu rho sigma =
    adaptedDeriv N (fun q ↦ dConnL γ N f q mu nu rho) sigma p -
      adaptedDeriv N (fun q ↦ dConnL γ N f q mu nu sigma) rho p +
      ∑ k : Fin n, (dConnL γ N f p k nu rho * dConnL γ N f p mu k sigma -
        dConnL γ N f p k nu sigma * dConnL γ N f p mu k rho) +
      ∑ c : Fin n, dConnTildeC f p mu nu c * nonlinIntegrability N p c rho sigma := by rfl

/-- Antisymmetry of `horizCurvR` in `(rho, sigma)`. -/
theorem horizCurvR_antisymm (nu mu rho sigma : Fin n) :
    horizCurvR γ N f p nu mu rho sigma = -horizCurvR γ N f p nu mu sigma rho := by
  simp only [horizCurvR_def, nonlinIntegrability_antisymm N p _ rho sigma, mul_neg,
    Finset.sum_neg_distrib]; rw [sum_sub_swap_neg]; ring

/-- Mixed horizontal-vertical curvature d-tensor `R_b^a_{ρσ}` (Eq. (209)). -/
@[nolint defsWithUnderscore] def mixedCurvR (b a rho sigma : Fin n) : ℝ :=
  adaptedDeriv N (fun q ↦ dConnTildeL γ N f q a b rho) sigma p -
    adaptedDeriv N (fun q ↦ dConnTildeL γ N f q a b sigma) rho p +
    ∑ c : Fin n, (dConnTildeL γ N f p c b rho * dConnTildeL γ N f p a c sigma -
      dConnTildeL γ N f p c b sigma * dConnTildeL γ N f p a c rho) +
    ∑ c : Fin n, dConnC γ f p a b c * nonlinIntegrability N p c rho sigma

/-- Definitional formula for `mixedCurvR`. -/
theorem mixedCurvR_def (b a rho sigma : Fin n) : mixedCurvR γ N f p b a rho sigma =
    adaptedDeriv N (fun q ↦ dConnTildeL γ N f q a b rho) sigma p -
      adaptedDeriv N (fun q ↦ dConnTildeL γ N f q a b sigma) rho p +
      ∑ c : Fin n, (dConnTildeL γ N f p c b rho * dConnTildeL γ N f p a c sigma -
        dConnTildeL γ N f p c b sigma * dConnTildeL γ N f p a c rho) +
      ∑ c : Fin n, dConnC γ f p a b c * nonlinIntegrability N p c rho sigma := by rfl

/-- Antisymmetry of `mixedCurvR` in `(rho, sigma)`. -/
theorem mixedCurvR_antisymm (b a rho sigma : Fin n) :
    mixedCurvR γ N f p b a rho sigma = -mixedCurvR γ N f p b a sigma rho := by
  simp only [mixedCurvR_def, nonlinIntegrability_antisymm N p _ rho sigma, mul_neg,
    Finset.sum_neg_distrib]; rw [sum_sub_swap_neg]; ring

/-- Mixed torsion d-tensor `P^b_{ρd} = ∂̄_d N^b_ρ - L̃^b_{dρ}` appearing in Eqs. (210)--(211). -/
@[nolint defsWithUnderscore] def mixedTorsionP (b rho d : Fin n) : ℝ :=
  vertPartial (fun q ↦ N q b rho) d p - dConnTildeL γ N f p b d rho

/-- Definitional formula for `mixedTorsionP`. -/
theorem mixedTorsionP_def (b rho d : Fin n) : mixedTorsionP γ N f p b rho d =
    vertPartial (fun q ↦ N q b rho) d p - dConnTildeL γ N f p b d rho := by rfl

/-- Horizontal covariant derivative `C̃^μ_{νd|ρ}` of `C̃` (Eq. (210)). -/
@[nolint defsWithUnderscore] def tildeCHorizCovDeriv (mu nu d rho : Fin n) : ℝ :=
  adaptedDeriv N (fun q ↦ dConnTildeC f q mu nu d) rho p +
    ∑ k : Fin n, dConnL γ N f p mu k rho * dConnTildeC f p k nu d -
    ∑ k : Fin n, dConnL γ N f p k nu rho * dConnTildeC f p mu k d -
    ∑ b : Fin n, dConnTildeL γ N f p b d rho * dConnTildeC f p mu nu b

/-- Definitional formula for `tildeCHorizCovDeriv`. -/
theorem tildeCHorizCovDeriv_def (mu nu d rho : Fin n) : tildeCHorizCovDeriv γ N f p mu nu d rho =
    adaptedDeriv N (fun q ↦ dConnTildeC f q mu nu d) rho p +
      ∑ k : Fin n, dConnL γ N f p mu k rho * dConnTildeC f p k nu d -
      ∑ k : Fin n, dConnL γ N f p k nu rho * dConnTildeC f p mu k d -
      ∑ b : Fin n, dConnTildeL γ N f p b d rho * dConnTildeC f p mu nu b := by rfl

/-- Horizontal covariant derivative `C^a_{bd|ρ}` of `C` (Eq. (211)). -/
@[nolint defsWithUnderscore] def dConnCHorizCovDeriv (a b d rho : Fin n) : ℝ :=
  adaptedDeriv N (fun q ↦ dConnC γ f q a b d) rho p +
    ∑ e : Fin n, dConnTildeL γ N f p a e rho * dConnC γ f p e b d -
    ∑ e : Fin n, dConnTildeL γ N f p e b rho * dConnC γ f p a e d -
    ∑ e : Fin n, dConnTildeL γ N f p e d rho * dConnC γ f p a b e

/-- Definitional formula for `dConnCHorizCovDeriv`. -/
theorem dConnCHorizCovDeriv_def (a b d rho : Fin n) : dConnCHorizCovDeriv γ N f p a b d rho =
    adaptedDeriv N (fun q ↦ dConnC γ f q a b d) rho p +
      ∑ e : Fin n, dConnTildeL γ N f p a e rho * dConnC γ f p e b d -
      ∑ e : Fin n, dConnTildeL γ N f p e b rho * dConnC γ f p a e d -
      ∑ e : Fin n, dConnTildeL γ N f p e d rho * dConnC γ f p a b e := by rfl

/-- Mixed horizontal curvature d-tensor `P_ν^μ_{ρd}` (Eq. (210)). -/
@[nolint defsWithUnderscore] def horizCurvP (nu mu rho d : Fin n) : ℝ :=
  vertPartial (fun q ↦ dConnL γ N f q mu nu rho) d p - tildeCHorizCovDeriv γ N f p mu nu d rho +
    ∑ b : Fin n, dConnTildeC f p mu nu b * mixedTorsionP γ N f p b rho d

/-- Definitional formula for `horizCurvP`. -/
theorem horizCurvP_def (nu mu rho d : Fin n) : horizCurvP γ N f p nu mu rho d =
    vertPartial (fun q ↦ dConnL γ N f q mu nu rho) d p - tildeCHorizCovDeriv γ N f p mu nu d rho +
      ∑ b : Fin n, dConnTildeC f p mu nu b * mixedTorsionP γ N f p b rho d := by rfl

/-- Mixed vertical curvature d-tensor `P_b^a_{ρd}` (Eq. (211)). -/
@[nolint defsWithUnderscore] def vertCurvP (b a rho d : Fin n) : ℝ :=
  vertPartial (fun q ↦ dConnTildeL γ N f q a b rho) d p - dConnCHorizCovDeriv γ N f p a b d rho +
    ∑ c : Fin n, dConnC γ f p a b c * mixedTorsionP γ N f p c rho d

/-- Definitional formula for `vertCurvP`. -/
theorem vertCurvP_def (b a rho d : Fin n) : vertCurvP γ N f p b a rho d =
    vertPartial (fun q ↦ dConnTildeL γ N f q a b rho) d p - dConnCHorizCovDeriv γ N f p a b d rho +
      ∑ c : Fin n, dConnC γ f p a b c * mixedTorsionP γ N f p c rho d := by rfl

/-- Mixed vertical-horizontal curvature d-tensor `S_ν^μ_{ab}` (Eq. (212)). -/
@[nolint defsWithUnderscore]
def horizCurvS (nu mu a b : Fin n) : ℝ :=
  vertPartial (fun q ↦ dConnTildeC f q mu nu a) b p -
    vertPartial (fun q ↦ dConnTildeC f q mu nu b) a p +
    ∑ lam : Fin n, (dConnTildeC f p lam nu a * dConnTildeC f p mu lam b -
      dConnTildeC f p lam nu b * dConnTildeC f p mu lam a)

/-- Definitional formula for `horizCurvS`. -/
theorem horizCurvS_def (nu mu a b : Fin n) : horizCurvS f p nu mu a b =
    vertPartial (fun q ↦ dConnTildeC f q mu nu a) b p -
      vertPartial (fun q ↦ dConnTildeC f q mu nu b) a p +
      ∑ lam : Fin n, (dConnTildeC f p lam nu a * dConnTildeC f p mu lam b -
        dConnTildeC f p lam nu b * dConnTildeC f p mu lam a) := by rfl

/-- Antisymmetry of `horizCurvS` in `(a, b)`. -/
theorem horizCurvS_antisymm (nu mu a b : Fin n) :
    horizCurvS f p nu mu a b = -horizCurvS f p nu mu b a := by
  simp only [horizCurvS_def]; rw [sum_sub_swap_neg]; ring

/-- Vertical curvature d-tensor `S_b^a_{cd}` (Eq. (213)). -/
@[nolint defsWithUnderscore]
def vertCurvS (b a c d : Fin n) : ℝ :=
  vertPartial (fun q ↦ dConnC γ f q a b c) d p - vertPartial (fun q ↦ dConnC γ f q a b d) c p +
    ∑ e : Fin n, (dConnC γ f p e b c * dConnC γ f p a e d -
      dConnC γ f p e b d * dConnC γ f p a e c)

/-- Definitional formula for `vertCurvS`. -/
theorem vertCurvS_def (b a c d : Fin n) : vertCurvS γ f p b a c d =
    vertPartial (fun q ↦ dConnC γ f q a b c) d p - vertPartial (fun q ↦ dConnC γ f q a b d) c p +
      ∑ e : Fin n, (dConnC γ f p e b c * dConnC γ f p a e d -
        dConnC γ f p e b d * dConnC γ f p a e c) := by rfl

/-- Antisymmetry of `vertCurvS` in `(c, d)`. -/
theorem vertCurvS_antisymm (b a c d : Fin n) :
    vertCurvS γ f p b a c d = -vertCurvS γ f p b a d c := by
  simp only [vertCurvS_def]; rw [sum_sub_swap_neg]; ring

end CurvatureDefs

/-! ### 2. Curvature Decomposition Pieces (Eqs. (227)--(235)) -/

section BaseRiemann

variable {n : ℕ}
variable (γ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  (x : EuclideanSpace ℝ (Fin n))

/-- Riemann curvature tensor `K_ν^μ_{ρσ}` of the base metric `γ` (Eq. (227)). -/
@[nolint defsWithUnderscore]
def baseRiemannK (nu mu rho sigma : Fin n) : ℝ :=
  partialDeriv (fun z ↦ baseChristoffel γ z mu rho nu) x sigma -
    partialDeriv (fun z ↦ baseChristoffel γ z mu sigma nu) x rho +
    ∑ k : Fin n, (baseChristoffel γ x k nu rho * baseChristoffel γ x mu sigma k -
      baseChristoffel γ x k nu sigma * baseChristoffel γ x mu rho k)

/-- Definitional formula for `baseRiemannK`. -/
theorem baseRiemannK_def (nu mu rho sigma : Fin n) : baseRiemannK γ x nu mu rho sigma =
    partialDeriv (fun z ↦ baseChristoffel γ z mu rho nu) x sigma -
      partialDeriv (fun z ↦ baseChristoffel γ z mu sigma nu) x rho +
      ∑ k : Fin n, (baseChristoffel γ x k nu rho * baseChristoffel γ x mu sigma k -
        baseChristoffel γ x k nu sigma * baseChristoffel γ x mu rho k) := by rfl

/-- Antisymmetry of `baseRiemannK` in `(rho, sigma)`. -/
theorem baseRiemannK_antisymm (nu mu rho sigma : Fin n) :
    baseRiemannK γ x nu mu rho sigma = -baseRiemannK γ x nu mu sigma rho := by
  simp only [baseRiemannK_def]; rw [sum_sub_swap_neg]; ring

end BaseRiemann

section CurvatureDecompDefs

variable {n : ℕ}
variable (γ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
  (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Linear conformal curvature correction `𝓛_ν^μ_{ρσ}` (Eqs. (228)--(229)). -/
@[nolint defsWithUnderscore]
def curvDecompL (nu mu rho sigma : Fin n) : ℝ :=
  ((if mu = rho then 1 else 0) * adaptedDeriv N (adaptedDeriv N f nu) sigma p -
      (if mu = sigma then 1 else 0) * adaptedDeriv N (adaptedDeriv N f nu) rho p) +
    (if mu = nu then 1 else 0) * (adaptedDeriv N (adaptedDeriv N f rho) sigma p -
      adaptedDeriv N (adaptedDeriv N f sigma) rho p) +
    (partialDeriv (fun z ↦ metricMatrix γ z sigma nu) p.1 rho - partialDeriv (fun z ↦
      metricMatrix γ z rho nu) p.1 sigma) * ∑ lam : Fin n, metricInv γ p.1 mu lam *
      adaptedDeriv N f lam p + ∑ lam : Fin n, (metricMatrix γ p.1 nu sigma * partialDeriv (fun z ↦
        metricInv γ z mu lam) p.1 rho - metricMatrix γ p.1 nu rho * partialDeriv (fun z ↦
      metricInv γ z mu lam) p.1 sigma) * adaptedDeriv N f lam p +
    ∑ lam : Fin n, (metricMatrix γ p.1 nu sigma * metricInv γ p.1 mu lam *
        adaptedDeriv N (adaptedDeriv N f lam) rho p - metricMatrix γ p.1 nu rho *
      metricInv γ p.1 mu lam * adaptedDeriv N (adaptedDeriv N f lam) sigma p) +
    ∑ k : Fin n, (baseChristoffel γ p.1 k nu rho * (if mu = sigma then 1 else 0) -
      baseChristoffel γ p.1 k nu sigma * (if mu = rho then 1 else 0)) * adaptedDeriv N f k p +
    ∑ k : Fin n, ∑ lam : Fin n, (baseChristoffel γ p.1 k nu sigma * metricMatrix γ p.1 rho k -
        baseChristoffel γ p.1 k nu rho * metricMatrix γ p.1 sigma k) * metricInv γ p.1 mu lam *
      adaptedDeriv N f lam p + ∑ k : Fin n, ∑ lam : Fin n, (baseChristoffel γ p.1 mu k rho *
        metricMatrix γ p.1 sigma nu - baseChristoffel γ p.1 mu k sigma *
      metricMatrix γ p.1 rho nu) * metricInv γ p.1 k lam * adaptedDeriv N f lam p +
    (if mu = nu then 1 else 0) * ∑ c : Fin n, nonlinIntegrability N p c rho sigma *
      vertPartial f c p

/-- Definitional formula for `curvDecompL`. -/
theorem curvDecompL_def (nu mu rho sigma : Fin n) : curvDecompL γ N f p nu mu rho sigma =
    ((if mu = rho then 1 else 0) * adaptedDeriv N (adaptedDeriv N f nu) sigma p -
        (if mu = sigma then 1 else 0) * adaptedDeriv N (adaptedDeriv N f nu) rho p) +
      (if mu = nu then 1 else 0) * (adaptedDeriv N (adaptedDeriv N f rho) sigma p -
        adaptedDeriv N (adaptedDeriv N f sigma) rho p) +
      (partialDeriv (fun z ↦ metricMatrix γ z sigma nu) p.1 rho - partialDeriv (fun z ↦
        metricMatrix γ z rho nu) p.1 sigma) * ∑ lam : Fin n, metricInv γ p.1 mu lam *
        adaptedDeriv N f lam p + ∑ lam : Fin n, (metricMatrix γ p.1 nu sigma * partialDeriv
          (fun z ↦ metricInv γ z mu lam) p.1 rho - metricMatrix γ p.1 nu rho * partialDeriv
        (fun z ↦ metricInv γ z mu lam) p.1 sigma) * adaptedDeriv N f lam p +
      ∑ lam : Fin n, (metricMatrix γ p.1 nu sigma * metricInv γ p.1 mu lam *
          adaptedDeriv N (adaptedDeriv N f lam) rho p - metricMatrix γ p.1 nu rho *
        metricInv γ p.1 mu lam * adaptedDeriv N (adaptedDeriv N f lam) sigma p) +
      ∑ k : Fin n, (baseChristoffel γ p.1 k nu rho * (if mu = sigma then 1 else 0) -
        baseChristoffel γ p.1 k nu sigma * (if mu = rho then 1 else 0)) * adaptedDeriv N f k p +
      ∑ k : Fin n, ∑ lam : Fin n, (baseChristoffel γ p.1 k nu sigma * metricMatrix γ p.1 rho k -
          baseChristoffel γ p.1 k nu rho * metricMatrix γ p.1 sigma k) * metricInv γ p.1 mu lam *
        adaptedDeriv N f lam p + ∑ k : Fin n, ∑ lam : Fin n, (baseChristoffel γ p.1 mu k rho *
          metricMatrix γ p.1 sigma nu - baseChristoffel γ p.1 mu k sigma *
        metricMatrix γ p.1 rho nu) * metricInv γ p.1 k lam * adaptedDeriv N f lam p +
      (if mu = nu then 1 else 0) * ∑ c : Fin n, nonlinIntegrability N p c rho sigma *
        vertPartial f c p := by rfl

/-- Quadratic conformal curvature correction `M_ν^μ_{ρσ}` (Eq. (230)). -/
@[nolint defsWithUnderscore]
def curvDecompM (nu mu rho sigma : Fin n) : ℝ :=
  ((if mu = sigma then 1 else 0) * adaptedDeriv N f rho p -
      (if mu = rho then 1 else 0) * adaptedDeriv N f sigma p) * adaptedDeriv N f nu p +
    ∑ lam : Fin n, (metricMatrix γ p.1 nu rho * adaptedDeriv N f sigma p -
        metricMatrix γ p.1 nu sigma * adaptedDeriv N f rho p) *
      metricInv γ p.1 mu lam * adaptedDeriv N f lam p +
    ((if mu = rho then 1 else 0) * metricMatrix γ p.1 sigma nu -
      (if mu = sigma then 1 else 0) * metricMatrix γ p.1 rho nu) *
      ∑ k : Fin n, ∑ lam : Fin n,
        metricInv γ p.1 k lam * adaptedDeriv N f k p * adaptedDeriv N f lam p

/-- Definitional formula for `curvDecompM`. -/
theorem curvDecompM_def (nu mu rho sigma : Fin n) : curvDecompM γ N f p nu mu rho sigma =
    ((if mu = sigma then 1 else 0) * adaptedDeriv N f rho p -
        (if mu = rho then 1 else 0) * adaptedDeriv N f sigma p) * adaptedDeriv N f nu p +
      ∑ lam : Fin n, (metricMatrix γ p.1 nu rho * adaptedDeriv N f sigma p -
          metricMatrix γ p.1 nu sigma * adaptedDeriv N f rho p) *
        metricInv γ p.1 mu lam * adaptedDeriv N f lam p +
      ((if mu = rho then 1 else 0) * metricMatrix γ p.1 sigma nu -
        (if mu = sigma then 1 else 0) * metricMatrix γ p.1 rho nu) *
        ∑ k : Fin n, ∑ lam : Fin n,
          metricInv γ p.1 k lam * adaptedDeriv N f k p * adaptedDeriv N f lam p := by rfl

/-- Linear mixed curvature decomposition piece `𝓛̃_b^a_{ρσ}` (Eqs. (231)--(232)). -/
@[nolint defsWithUnderscore]
def curvDecompTildeL (b a rho sigma : Fin n) : ℝ :=
  (adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r a rho) b q) sigma p -
      adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r a sigma) b q) rho p) +
    ∑ c : Fin n, (partialDeriv (fun z ↦ metricInv γ z a c) p.1 sigma *
        partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 rho - partialDeriv (fun z ↦
        metricInv γ z a c) p.1 rho * partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 sigma) +
    (if a = b then 1 else 0) * (adaptedDeriv N (adaptedDeriv N f rho) sigma p -
      adaptedDeriv N (adaptedDeriv N f sigma) rho p) + ∑ c : Fin n, ∑ d : Fin n,
      metricInv γ p.1 a c * (partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 rho * vertPartial
        (fun r ↦ N r d sigma) c p - partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 sigma *
        vertPartial (fun r ↦ N r d rho) c p) + ∑ c : Fin n, ∑ d : Fin n,
      metricMatrix γ p.1 b d * (partialDeriv (fun z ↦ metricInv γ z a c) p.1 rho * vertPartial
        (fun r ↦ N r d sigma) c p - partialDeriv (fun z ↦ metricInv γ z a c) p.1 sigma *
        vertPartial (fun r ↦ N r d rho) c p) + ∑ c : Fin n, ∑ d : Fin n,
      metricMatrix γ p.1 b d * metricInv γ p.1 a c * (adaptedDeriv N (fun q ↦ vertPartial (fun r ↦
        N r d sigma) c q) rho p - adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r d rho) c q)
        sigma p) + nonlinIntegrability N p a rho sigma * vertPartial f b p +
    (if a = b then 1 else 0) * ∑ c : Fin n, nonlinIntegrability N p c rho sigma *
      vertPartial f c p - ∑ c : Fin n, ∑ d : Fin n, nonlinIntegrability N p c rho sigma *
      metricMatrix γ p.1 b c * metricInv γ p.1 a d * vertPartial f d p

/-- Definitional formula for `curvDecompTildeL`. -/
theorem curvDecompTildeL_def (b a rho sigma : Fin n) : curvDecompTildeL γ N f p b a rho sigma =
    (adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r a rho) b q) sigma p -
        adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r a sigma) b q) rho p) +
      ∑ c : Fin n, (partialDeriv (fun z ↦ metricInv γ z a c) p.1 sigma *
          partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 rho - partialDeriv (fun z ↦
          metricInv γ z a c) p.1 rho * partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 sigma) +
      (if a = b then 1 else 0) * (adaptedDeriv N (adaptedDeriv N f rho) sigma p -
        adaptedDeriv N (adaptedDeriv N f sigma) rho p) + ∑ c : Fin n, ∑ d : Fin n,
        metricInv γ p.1 a c * (partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 rho * vertPartial
          (fun r ↦ N r d sigma) c p - partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 sigma *
          vertPartial (fun r ↦ N r d rho) c p) + ∑ c : Fin n, ∑ d : Fin n,
        metricMatrix γ p.1 b d * (partialDeriv (fun z ↦ metricInv γ z a c) p.1 rho * vertPartial
          (fun r ↦ N r d sigma) c p - partialDeriv (fun z ↦ metricInv γ z a c) p.1 sigma *
          vertPartial (fun r ↦ N r d rho) c p) + ∑ c : Fin n, ∑ d : Fin n,
        metricMatrix γ p.1 b d * metricInv γ p.1 a c * (adaptedDeriv N (fun q ↦ vertPartial (fun r ↦
          N r d sigma) c q) rho p - adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r d rho) c q)
          sigma p) + nonlinIntegrability N p a rho sigma * vertPartial f b p +
      (if a = b then 1 else 0) * ∑ c : Fin n, nonlinIntegrability N p c rho sigma *
        vertPartial f c p - ∑ c : Fin n, ∑ d : Fin n, nonlinIntegrability N p c rho sigma *
        metricMatrix γ p.1 b c * metricInv γ p.1 a d * vertPartial f d p := by rfl

/-- Quadratic mixed curvature decomposition piece `M̃_b^a_{ρσ}` (Eqs. (233)--(235)). -/
@[nolint defsWithUnderscore]
def curvDecompTildeM (b a rho sigma : Fin n) : ℝ :=
  ∑ c : Fin n, (vertPartial (fun r ↦ N r c rho) b p * vertPartial (fun r ↦ N r a sigma) c p -
      vertPartial (fun r ↦ N r c sigma) b p * vertPartial (fun r ↦ N r a rho) c p) +
    ∑ c : Fin n, ∑ d : Fin n, metricInv γ p.1 c d * (vertPartial (fun r ↦ N r a sigma) c p *
        partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 rho - vertPartial (fun r ↦
        N r a rho) c p * partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 sigma) +
    ∑ c : Fin n, ∑ d : Fin n, metricInv γ p.1 a d * (vertPartial (fun r ↦ N r c rho) b p *
        partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 sigma - vertPartial (fun r ↦
        N r c sigma) b p * partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 rho) +
    ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, metricMatrix γ p.1 b d * metricInv γ p.1 c e *
      (vertPartial (fun r ↦ N r d sigma) e p * vertPartial (fun r ↦ N r a rho) c p -
        vertPartial (fun r ↦ N r d rho) e p * vertPartial (fun r ↦ N r a sigma) c p) +
    ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, metricInv γ p.1 a e * metricInv γ p.1 c d *
      (partialDeriv (fun z ↦ metricMatrix γ z c e) p.1 sigma * partialDeriv (fun z ↦
          metricMatrix γ z b d) p.1 rho - partialDeriv (fun z ↦ metricMatrix γ z c e) p.1 rho *
        partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 sigma) +
    ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, ∑ k : Fin n, metricMatrix γ p.1 b d *
      metricInv γ p.1 a k * metricInv γ p.1 c e * (vertPartial (fun r ↦ N r d sigma) e p *
        partialDeriv (fun z ↦ metricMatrix γ z c k) p.1 rho - vertPartial (fun r ↦ N r d rho)
        e p * partialDeriv (fun z ↦ metricMatrix γ z c k) p.1 sigma) +
    ∑ c : Fin n, ∑ d : Fin n, metricMatrix γ p.1 b d * metricInv γ p.1 a c *
      (vertPartial (fun r ↦ N r d sigma) c p * adaptedDeriv N f rho p -
        vertPartial (fun r ↦ N r d rho) c p * adaptedDeriv N f sigma p) +
    ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, metricMatrix γ p.1 c d * metricInv γ p.1 a e *
      (vertPartial (fun r ↦ N r d rho) e p * vertPartial (fun r ↦ N r c sigma) b p -
        vertPartial (fun r ↦ N r d sigma) e p * vertPartial (fun r ↦ N r c rho) b p) +
    ∑ c : Fin n, ∑ d : Fin n, metricInv γ p.1 a c * (vertPartial (fun r ↦ N r d rho) c p *
        partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 sigma - vertPartial (fun r ↦
        N r d sigma) c p * partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 rho) +
    ∑ c : Fin n, ∑ d : Fin n, metricMatrix γ p.1 b c * metricInv γ p.1 a d *
      (vertPartial (fun r ↦ N r c rho) d p * adaptedDeriv N f sigma p -
        vertPartial (fun r ↦ N r c sigma) d p * adaptedDeriv N f rho p) +
    ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, metricMatrix γ p.1 b d * metricInv γ p.1 a e *
      (vertPartial (fun r ↦ N r d rho) c p * vertPartial (fun r ↦ N r c sigma) e p -
        vertPartial (fun r ↦ N r d sigma) c p * vertPartial (fun r ↦ N r c rho) e p)

/-- Definitional formula for `curvDecompTildeM`. -/
theorem curvDecompTildeM_def (b a rho sigma : Fin n) : curvDecompTildeM γ N f p b a rho sigma =
    ∑ c : Fin n, (vertPartial (fun r ↦ N r c rho) b p * vertPartial (fun r ↦ N r a sigma) c p -
        vertPartial (fun r ↦ N r c sigma) b p * vertPartial (fun r ↦ N r a rho) c p) +
      ∑ c : Fin n, ∑ d : Fin n, metricInv γ p.1 c d * (vertPartial (fun r ↦ N r a sigma) c p *
          partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 rho - vertPartial (fun r ↦
          N r a rho) c p * partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 sigma) +
      ∑ c : Fin n, ∑ d : Fin n, metricInv γ p.1 a d * (vertPartial (fun r ↦ N r c rho) b p *
          partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 sigma - vertPartial (fun r ↦
          N r c sigma) b p * partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 rho) +
      ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, metricMatrix γ p.1 b d * metricInv γ p.1 c e *
        (vertPartial (fun r ↦ N r d sigma) e p * vertPartial (fun r ↦ N r a rho) c p -
          vertPartial (fun r ↦ N r d rho) e p * vertPartial (fun r ↦ N r a sigma) c p) +
      ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, metricInv γ p.1 a e * metricInv γ p.1 c d *
        (partialDeriv (fun z ↦ metricMatrix γ z c e) p.1 sigma * partialDeriv (fun z ↦
            metricMatrix γ z b d) p.1 rho - partialDeriv (fun z ↦ metricMatrix γ z c e) p.1 rho *
          partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 sigma) +
      ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, ∑ k : Fin n, metricMatrix γ p.1 b d *
        metricInv γ p.1 a k * metricInv γ p.1 c e * (vertPartial (fun r ↦ N r d sigma) e p *
          partialDeriv (fun z ↦ metricMatrix γ z c k) p.1 rho - vertPartial (fun r ↦ N r d rho)
          e p * partialDeriv (fun z ↦ metricMatrix γ z c k) p.1 sigma) +
      ∑ c : Fin n, ∑ d : Fin n, metricMatrix γ p.1 b d * metricInv γ p.1 a c *
        (vertPartial (fun r ↦ N r d sigma) c p * adaptedDeriv N f rho p -
          vertPartial (fun r ↦ N r d rho) c p * adaptedDeriv N f sigma p) +
      ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, metricMatrix γ p.1 c d * metricInv γ p.1 a e *
        (vertPartial (fun r ↦ N r d rho) e p * vertPartial (fun r ↦ N r c sigma) b p -
          vertPartial (fun r ↦ N r d sigma) e p * vertPartial (fun r ↦ N r c rho) b p) +
      ∑ c : Fin n, ∑ d : Fin n, metricInv γ p.1 a c * (vertPartial (fun r ↦ N r d rho) c p *
          partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 sigma - vertPartial (fun r ↦
          N r d sigma) c p * partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 rho) +
      ∑ c : Fin n, ∑ d : Fin n, metricMatrix γ p.1 b c * metricInv γ p.1 a d *
        (vertPartial (fun r ↦ N r c rho) d p * adaptedDeriv N f sigma p -
          vertPartial (fun r ↦ N r c sigma) d p * adaptedDeriv N f rho p) +
      ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, metricMatrix γ p.1 b d * metricInv γ p.1 a e *
        (vertPartial (fun r ↦ N r d rho) c p * vertPartial (fun r ↦ N r c sigma) e p -
          vertPartial (fun r ↦ N r d sigma) c p * vertPartial (fun r ↦ N r c rho) e p) := by rfl

end CurvatureDecompDefs

/-! ### 3. Private Calculus and Metric Derivative Helpers -/

section PrivateCalculusHelpers

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ProdVec (n : ℕ) := Vec n × Vec n
private abbrev MetricField (n : ℕ) := Vec n → Vec n →L[ℝ] Vec n →L[ℝ] ℝ
private abbrev NConn (n : ℕ) := ProdVec n → Fin n → Fin n → ℝ

variable {n : ℕ}

private lemma vertPartial_congr_vert {φ ψ : ProdVec n → ℝ} {p : ProdVec n}
    (h : ∀ w, φ (p.1, w) = ψ (p.1, w)) (d : Fin n) :
    vertPartial φ d p = vertPartial ψ d p := by
  simp only [vertPartial_apply]; congr 2; ext w; exact h w

private lemma vertPartial_add {f g : ProdVec n → ℝ} {p : ProdVec n}
    (hf : DifferentiableAt ℝ (fun w ↦ f (p.1, w)) p.2)
    (hg : DifferentiableAt ℝ (fun w ↦ g (p.1, w)) p.2) (a : Fin n) :
    vertPartial (fun q ↦ f q + g q) a p = vertPartial f a p + vertPartial g a p := by
  simp only [vertPartial_apply]
  change fderiv ℝ ((fun w ↦ f (p.1, w)) + fun w ↦ g (p.1, w)) p.2 (EuclideanSpace.single a 1) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv, add_apply]

private lemma vertPartial_const_mul {f : ProdVec n → ℝ} {p : ProdVec n} (c : ℝ)
    (hf : DifferentiableAt ℝ (fun w ↦ f (p.1, w)) p.2) (a : Fin n) :
    vertPartial (fun q ↦ c * f q) a p = c * vertPartial f a p := by
  simp only [vertPartial_apply]; rw [(hf.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]

private lemma vertPartial_sum {ι : Type*} [Fintype ι] {a : ι → ProdVec n → ℝ} {p : ProdVec n}
    (ha : ∀ i, DifferentiableAt ℝ (fun w ↦ a i (p.1, w)) p.2) (d : Fin n) :
    vertPartial (fun q ↦ ∑ i : ι, a i q) d p = ∑ i : ι, vertPartial (a i) d p := by
  simp only [vertPartial_apply]
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (ha i).hasFDerivAt).fderiv,
    FunLike.coe_sum, Finset.sum_apply]

private lemma differentiableAt_comp_fst {ψ : Vec n → ℝ} {p : ProdVec n}
    (hψ : DifferentiableAt ℝ ψ p.1) : DifferentiableAt ℝ (fun q : ProdVec n ↦ ψ q.1) p :=
  hψ.comp p differentiableAt_fst

private lemma adaptedDeriv_add (N : NConn n) {f g : ProdVec n → ℝ} {p : ProdVec n}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (mu : Fin n) :
    adaptedDeriv N (fun q ↦ f q + g q) mu p = adaptedDeriv N f mu p + adaptedDeriv N g mu p := by
  rw [adaptedDeriv_eq_fderiv N (hf.fun_add hg), adaptedDeriv_eq_fderiv N hf,
    adaptedDeriv_eq_fderiv N hg, (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  simp only [add_apply, mul_add, Finset.sum_add_distrib]; ring

private lemma adaptedDeriv_sub (N : NConn n) {f g : ProdVec n → ℝ} {p : ProdVec n}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (mu : Fin n) :
    adaptedDeriv N (fun q ↦ f q - g q) mu p = adaptedDeriv N f mu p - adaptedDeriv N g mu p := by
  rw [adaptedDeriv_eq_fderiv N (hf.fun_sub hg), adaptedDeriv_eq_fderiv N hf,
    adaptedDeriv_eq_fderiv N hg, (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  simp only [sub_apply, mul_sub, Finset.sum_sub_distrib]; ring

private lemma adaptedDeriv_const_mul (N : NConn n) {f : ProdVec n → ℝ} {p : ProdVec n} (c : ℝ)
    (hf : DifferentiableAt ℝ f p) (mu : Fin n) :
    adaptedDeriv N (fun q ↦ c * f q) mu p = c * adaptedDeriv N f mu p := by
  rw [adaptedDeriv_eq_fderiv N (hf.const_mul c), adaptedDeriv_eq_fderiv N hf,
    (hf.hasFDerivAt.const_mul c).fderiv]
  simp only [smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma adaptedDeriv_mul (N : NConn n) {f g : ProdVec n → ℝ} {p : ProdVec n}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (mu : Fin n) :
    adaptedDeriv N (fun q ↦ f q * g q) mu p =
      adaptedDeriv N f mu p * g p + f p * adaptedDeriv N g mu p := by
  rw [adaptedDeriv_eq_fderiv N (hf.fun_mul hg), adaptedDeriv_eq_fderiv N hf,
    adaptedDeriv_eq_fderiv N hg, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hs : ∑ c : Fin n, N p c mu * (f p * fderiv ℝ g p (0, EuclideanSpace.single c 1) +
        g p * fderiv ℝ f p (0, EuclideanSpace.single c 1)) =
      (∑ c : Fin n, N p c mu * fderiv ℝ f p (0, EuclideanSpace.single c 1)) * g p +
        f p * ∑ c : Fin n, N p c mu * fderiv ℝ g p (0, EuclideanSpace.single c 1) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [add_comm]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs]; ring

private lemma adaptedDeriv_sum {ι : Type*} [Fintype ι] (N : NConn n) {a : ι → ProdVec n → ℝ}
    {p : ProdVec n} (ha : ∀ i, DifferentiableAt ℝ (a i) p) (mu : Fin n) :
    adaptedDeriv N (fun q ↦ ∑ i : ι, a i q) mu p = ∑ i : ι, adaptedDeriv N (a i) mu p := by
  rw [adaptedDeriv_eq_fderiv N (DifferentiableAt.fun_sum fun i _ ↦ ha i),
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (ha i).hasFDerivAt).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, adaptedDeriv_eq_fderiv N (ha _),
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]

private lemma contDiffAt_metricMatrix {γ : MetricField n} {x : Vec n} {m : WithTop ℕ∞}
    (hγ : ContDiffAt ℝ m γ x) (i j : Fin n) :
    ContDiffAt ℝ m (fun z ↦ metricMatrix γ z i j) x := by
  let ev : (Vec n →L[ℝ] Vec n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ (Vec n →L[ℝ] ℝ) (EuclideanSpace.single i 1))
  have hfun : (fun z ↦ metricMatrix γ z i j) = ev ∘ γ := by ext z; simp [ev, metricMatrix_apply]
  rw [hfun]; exact ev.contDiff.contDiffAt.comp x hγ

private lemma differentiableAt_metricMatrix {γ : MetricField n} {x : Vec n}
    (hγ : DifferentiableAt ℝ γ x) (i j : Fin n) :
    DifferentiableAt ℝ (fun z ↦ metricMatrix γ z i j) x := by
  have hfun : (fun z ↦ metricMatrix γ z i j) =
      fun z ↦ γ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    ext z; simp [metricMatrix_apply]
  rw [hfun]; exact (hγ.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)

private lemma differentiableAt_det_of_entries' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hM : ∀ i j : Fin n, DifferentiableAt ℝ (fun z ↦ M z i j) x) :
    DifferentiableAt ℝ (fun z ↦ (M z).det) x := by
  have hprod (σ : Equiv.Perm (Fin n)) :
      DifferentiableAt ℝ (fun z ↦ ∏ i : Fin n, M z (σ i) i) x := by
    suffices ∀ s : Finset (Fin n), DifferentiableAt ℝ (fun z ↦ ∏ i ∈ s, M z (σ i) i) x from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun z ↦ ∏ i ∈ insert a s, M z (σ i) i) =
          fun z ↦ M z (σ a) a * ∏ i ∈ s, M z (σ i) i := by ext z; rw [Finset.prod_insert ha]
      rw [heq]; exact (hM (σ a) a).mul ih
  have hfun : (fun z ↦ (M z).det) = fun z ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M z (σ i) i := by
    ext z; simp only [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hfun]; exact DifferentiableAt.fun_sum fun σ _ ↦ (hprod σ).const_mul _

private lemma differentiableAt_metricInv {γ : MetricField n} {x : Vec n}
    (hγ : DifferentiableAt ℝ γ x) (hnd : (γ x).toBilinForm.Nondegenerate) (i j : Fin n) :
    DifferentiableAt ℝ (fun z ↦ metricInv γ z i j) x := by
  have hmat := fun a b ↦ differentiableAt_metricMatrix hγ a b
  have hdet := differentiableAt_det_of_entries' hmat
  have hdet_ne : (metricMatrix γ x).det ≠ 0 := (isUnit_det_metricMatrix hnd).ne_zero
  have hadj : DifferentiableAt ℝ (fun z ↦ (metricMatrix γ z).adjugate i j) x := by
    have hfun : (fun z ↦ (metricMatrix γ z).adjugate i j) =
        fun z ↦ ((metricMatrix γ z).updateRow j (Pi.single i (1 : ℝ))).det := by
      ext z; simp [Matrix.adjugate_apply]
    rw [hfun]; refine differentiableAt_det_of_entries' fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha; simp [Matrix.updateRow_self, differentiableAt_const]
    · simp only [Matrix.updateRow_ne ha]; exact hmat a b
  have heq : (fun z ↦ metricInv γ z i j) =ᶠ[𝓝 x]
      fun z ↦ (metricMatrix γ z).det⁻¹ * (metricMatrix γ z).adjugate i j := by
    refine (hdet.continuousAt.eventually_ne hdet_ne).mono fun z hz ↦ ?_
    have hinv : (metricMatrix γ z)⁻¹ = (metricMatrix γ z).det⁻¹ • (metricMatrix γ z).adjugate :=
      Matrix.inv_eq_left_inv
        (by rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hz, one_smul])
    simpa [metricInv_def, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hinv
  exact ((hdet.inv hdet_ne).mul hadj).congr_of_eventuallyEq heq

private lemma differentiableAt_baseChristoffel {γ : MetricField n} {x : Vec n}
    (hγ : ContDiffAt ℝ 2 γ x) (hnd : (γ x).toBilinForm.Nondegenerate) (lam mu nu : Fin n) :
    DifferentiableAt ℝ (fun z ↦ baseChristoffel γ z lam mu nu) x := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hfun : (fun z ↦ baseChristoffel γ z lam mu nu) =
      fun z ↦ b.repr (TauCeti.Manifold.christoffelSecondKind γ z (b mu) (b nu)) lam := by
    ext z; simp [baseChristoffel_def, b, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [hfun]; exact (TauCeti.Manifold.hasFDerivAt_repr_christoffelSecondKind
    b hγ hnd mu nu lam).differentiableAt

private lemma differentiableAt_adaptedDeriv (N : NConn n) {f : ProdVec n → ℝ} {p : ProdVec n}
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p)
    (alpha : Fin n) : DifferentiableAt ℝ (adaptedDeriv N f alpha) p := by
  have hfun : adaptedDeriv N f alpha = fun q ↦ horizPartial f alpha q -
      ∑ c : Fin n, N q c alpha * vertPartial f c q := by ext q; exact adaptedDeriv_def N f alpha q
  rw [hfun]; exact (differentiableAt_horizPartial hf alpha).sub
    (DifferentiableAt.fun_sum fun c _ ↦ (hN c alpha).mul (differentiableAt_vertPartial hf c))

private lemma differentiableAt_partialDeriv_of_contDiffAt {g : Vec n → ℝ} {x : Vec n}
    (hg : ContDiffAt ℝ 2 g x) (mu : Fin n) :
    DifferentiableAt ℝ (fun z ↦ partialDeriv g z mu) x := by
  have hd := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfun : (fun z ↦ partialDeriv g z mu) = fun z ↦ fderiv ℝ g z (EuclideanSpace.single mu 1) :=
    by ext z; rfl
  rw [hfun]; exact hd.clm_apply (differentiableAt_const _)

private lemma partialDeriv_partialDeriv_comm {g : Vec n → ℝ} {x : Vec n}
    (hg : ContDiffAt ℝ 2 g x) (rho sigma : Fin n) :
    partialDeriv (fun z ↦ partialDeriv g z rho) x sigma =
      partialDeriv (fun z ↦ partialDeriv g z sigma) x rho := by
  have hd := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcalc (r s : Fin n) : partialDeriv (fun z ↦ partialDeriv g z r) x s =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single s 1) (EuclideanSpace.single r 1) := by
    rw [partialDeriv_apply]
    let ev : (Vec n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)
    have hcomp : (fun z ↦ partialDeriv g z r) = ev ∘ fderiv ℝ g := rfl
    rw [hcomp, (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]; rfl
  rw [hcalc rho sigma, hcalc sigma rho]; exact (hg.isSymmSndFDerivAt (by simp)).eq _ _

private lemma vertPartial_vertPartial_comm_of_vert {f : ProdVec n → ℝ} {p : ProdVec n}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) (a b : Fin n) :
    vertPartial (vertPartial f a) b p = vertPartial (vertPartial f b) a p := by
  have h1 (r s : Fin n) : vertPartial (vertPartial f r) s p =
      partialDeriv (fun w ↦ partialDeriv (fun u ↦ f (p.1, u)) w r) p.2 s := by
    simp only [vertPartial_apply, partialDeriv_apply]
  rw [h1 a b, h1 b a, partialDeriv_partialDeriv_comm hf a b]

private lemma differentiableAt_vertPartial_of_vert {f : ProdVec n → ℝ} {p : ProdVec n}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) (a : Fin n) :
    DifferentiableAt ℝ (fun w ↦ vertPartial f a (p.1, w)) p.2 := by
  have hfun : (fun w ↦ vertPartial f a (p.1, w)) = fun w ↦ partialDeriv (fun u ↦ f (p.1, u)) w a :=
    by ext w; simp [vertPartial_apply, partialDeriv_apply]
  rw [hfun]; exact differentiableAt_partialDeriv_of_contDiffAt hf a

private lemma sum_mul_ite_left {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (c : ι → ℝ)
    (b : ℝ) : ∑ k : ι, c k * ((if a = k then (1 : ℝ) else 0) * b) = c a * b := by
  have h : ∀ k : ι, c k * ((if a = k then (1 : ℝ) else 0) * b) = if k = a then c k * b else 0 :=
    fun k ↦ by split_ifs with h1 h2 <;> simp_all [eq_comm]
  simp_rw [h]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_ite_mul_right {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (b : ℝ)
    (c : ι → ℝ) : ∑ k : ι, ((if k = a then (1 : ℝ) else 0) * b) * c k = b * c a := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_ite_left_mul_fn {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (F : ι → ℝ) :
    ∑ k : ι, (if a = k then (1 : ℝ) else 0) * F k = F a := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_metricInv_col_mul_metricMatrix {γ : MetricField n} {x : Vec n}
    (hsymm : (γ x).toBilinForm.IsSymm) (hnd : (γ x).toBilinForm.Nondegenerate) (d f' : Fin n) :
    ∑ c : Fin n, metricInv γ x c d * metricMatrix γ x c f' = if d = f' then 1 else 0 := by
  calc ∑ c : Fin n, metricInv γ x c d * metricMatrix γ x c f'
      = ∑ c : Fin n, metricInv γ x d c * metricMatrix γ x c f' :=
        Finset.sum_congr rfl fun c _ ↦ by rw [metricInv_comm hsymm c d]
    _ = if d = f' then 1 else 0 := sum_metricInv_mul_metricMatrix hnd d f'

private lemma sum2_sub_eq {ι : Type*} [Fintype ι] {f g h : ι → ι → ℝ}
    (hfg : ∀ i j, f i j - g i j = h i j) : ∑ i : ι, ∑ j : ι, f i j - ∑ i : ι, ∑ j : ι, g i j =
      ∑ i : ι, ∑ j : ι, h i j := by simp_rw [← Finset.sum_sub_distrib, hfg]

private lemma sum3_sub_eq {ι : Type*} [Fintype ι] {f g h : ι → ι → ι → ℝ}
    (hfg : ∀ i j k, f i j k - g i j k = h i j k) : ∑ i : ι, ∑ j : ι, ∑ k : ι, f i j k -
      ∑ i : ι, ∑ j : ι, ∑ k : ι, g i j k = ∑ i : ι, ∑ j : ι, ∑ k : ι, h i j k := by
  simp_rw [← Finset.sum_sub_distrib, hfg]

private lemma sum4_sub_eq {ι : Type*} [Fintype ι] {f g h : ι → ι → ι → ι → ℝ}
    (hfg : ∀ i j k l, f i j k l - g i j k l = h i j k l) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, f i j k l - ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      g i j k l = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, h i j k l := by
  simp_rw [← Finset.sum_sub_distrib, hfg]

end PrivateCalculusHelpers

/-! ### 4. Exact Curvature Decompositions and Riemannian Limit (Eqs. (217)--(223)) -/

section CurvatureDecompProofs

variable {n : ℕ}

private def confConnTerm (g gi : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (lam mu nu : Fin n) : ℝ :=
  2⁻¹ * ((if lam = nu then 1 else 0) * v mu + (if lam = mu then 1 else 0) * v nu -
    g mu nu * ∑ rho : Fin n, gi lam rho * v rho)

private lemma sum_confConnTerm_mul_sub (g gi : Matrix (Fin n) (Fin n) ℝ)
    (hg_symm : ∀ i j, g i j = g j i)
    (hinv : ∀ i j, ∑ k : Fin n, g i k * gi k j = if i = j then 1 else 0)
    (v : Fin n → ℝ) (nu mu rho sigma : Fin n) :
    ∑ k : Fin n, (confConnTerm g gi v k nu rho * confConnTerm g gi v mu k sigma -
        confConnTerm g gi v k nu sigma * confConnTerm g gi v mu k rho) =
      4⁻¹ * (((if mu = sigma then 1 else 0) * v rho - (if mu = rho then 1 else 0) * v sigma) *
          v nu + ∑ lam : Fin n, (g nu rho * v sigma - g nu sigma * v rho) * gi mu lam * v lam +
        ((if mu = rho then 1 else 0) * g sigma nu - (if mu = sigma then 1 else 0) * g rho nu) *
          ∑ k : Fin n, ∑ lam : Fin n, gi k lam * v k * v lam) := by
  let S : Fin n → ℝ := fun k ↦ ∑ lam : Fin n, gi k lam * v lam
  have hS_comm (a : Fin n) : ∑ k : Fin n, S k * g k a = v a := by
    simp only [S, Finset.sum_mul]; rw [Finset.sum_comm]
    have hs (lam : Fin n) : ∑ k : Fin n, gi k lam * v lam * g k a =
        (∑ k : Fin n, g a k * gi k lam) * v lam := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hg_symm a k]; ring
    refine (Finset.sum_congr rfl fun lam _ ↦ hs lam).trans ?_
    simp_rw [hinv a]; exact sum_ite_left_mul_fn a v
  have hpart (r s : Fin n) : ∑ k : Fin n, confConnTerm g gi v k nu r * confConnTerm g gi v mu k s =
      4⁻¹ * (((if mu = s then 1 else 0) * v r * v nu + (if mu = r then 1 else 0) * v s * v nu -
          g r s * S mu * v nu) + ((if mu = s then 1 else 0) * v nu * v r +
          (if mu = nu then 1 else 0) * v s * v r - g nu s * S mu * v r) -
        g nu r * (if mu = s then 1 else 0) * ∑ k : Fin n, S k * v k) := by
    simp only [confConnTerm]
    have hexp (k : Fin n) : 2⁻¹ * ((if k = r then 1 else 0) * v nu + (if k = nu then 1 else 0) *
          v r - g nu r * S k) * (2⁻¹ * ((if mu = s then 1 else 0) * v k +
            (if mu = k then 1 else 0) * v s - g k s * S mu)) =
        4⁻¹ * (((if k = r then 1 else 0) * v nu) * ((if mu = s then 1 else 0) * v k +
            (if mu = k then 1 else 0) * v s - g k s * S mu) + ((if k = nu then 1 else 0) * v r) *
            ((if mu = s then 1 else 0) * v k + (if mu = k then 1 else 0) * v s - g k s * S mu) -
          g nu r * (if mu = s then 1 else 0) * (S k * v k) -
          g nu r * (S k * ((if mu = k then 1 else 0) * v s)) +
          g nu r * S mu * (S k * g k s)) := by dsimp only [S]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hexp k, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; simp_rw [← Finset.mul_sum]
    rw [sum_ite_mul_right r (v nu), sum_ite_mul_right nu (v r), sum_mul_ite_left mu S (v s),
      hS_comm s]; ring
  rw [Finset.sum_sub_distrib, hpart rho sigma, hpart sigma rho]
  have hS_sq : ∑ k : Fin n, S k * v k = ∑ k : Fin n, ∑ lam : Fin n, gi k lam * v k * v lam :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [S, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hm2 : ∑ lam : Fin n, (g nu rho * v sigma - g nu sigma * v rho) * gi mu lam * v lam =
      (g nu rho * v sigma - g nu sigma * v rho) * S mu := by
    simp only [S, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hS_sq, hm2, hg_symm rho sigma, hg_symm sigma nu, hg_symm rho nu]; ring

private def dConnLConf (γ : MetricField n) (N : NConn n) (f : ProdVec n → ℝ) (p : ProdVec n)
    (lam mu nu : Fin n) : ℝ :=
  confConnTerm (metricMatrix γ p.1) (metricInv γ p.1) (fun i ↦ adaptedDeriv N f i p) lam mu nu

private lemma adaptedDeriv_dConnL {γ : MetricField n} (N : NConn n) {f : ProdVec n → ℝ}
    {p : ProdVec n} (hγ : ContDiffAt ℝ 2 γ p.1) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p)
    (mu nu rho sigma : Fin n) :
    adaptedDeriv N (fun q ↦ dConnL γ N f q mu nu rho) sigma p =
      partialDeriv (fun z ↦ baseChristoffel γ z mu nu rho) p.1 sigma +
        2⁻¹ * ((if mu = rho then 1 else 0) * adaptedDeriv N (adaptedDeriv N f nu) sigma p +
          (if mu = nu then 1 else 0) * adaptedDeriv N (adaptedDeriv N f rho) sigma p -
          (partialDeriv (fun z ↦ metricMatrix γ z nu rho) p.1 sigma *
              ∑ lam : Fin n, metricInv γ p.1 mu lam * adaptedDeriv N f lam p +
            metricMatrix γ p.1 nu rho * ∑ lam : Fin n,
              (partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 sigma * adaptedDeriv N f lam p +
                metricInv γ p.1 mu lam * adaptedDeriv N (adaptedDeriv N f lam) sigma p))) := by
  have hdγ := hγ.differentiableAt (by norm_num)
  have hd_chr := differentiableAt_comp_fst (differentiableAt_baseChristoffel hγ hnd mu nu rho)
  have hd_df (k : Fin n) := differentiableAt_adaptedDeriv N hf hN k
  have hd_g := differentiableAt_comp_fst (differentiableAt_metricMatrix hdγ nu rho)
  have hd_gi (lam : Fin n) := differentiableAt_comp_fst (differentiableAt_metricInv hdγ hnd mu lam)
  have hd_sum : DifferentiableAt ℝ
      (fun q ↦ ∑ lam : Fin n, metricInv γ q.1 mu lam * adaptedDeriv N f lam q) p :=
    DifferentiableAt.fun_sum fun lam _ ↦ (hd_gi lam).fun_mul (hd_df lam)
  have hd_conf : DifferentiableAt ℝ (fun q ↦ dConnLConf γ N f q mu nu rho) p :=
    ((((hd_df nu).const_mul _).fun_add ((hd_df rho).const_mul _)).fun_sub
      (hd_g.fun_mul hd_sum)).const_mul _
  have hfun : (fun q ↦ dConnL γ N f q mu nu rho) =
      fun q ↦ baseChristoffel γ q.1 mu nu rho + dConnLConf γ N f q mu nu rho := by
    ext q; rw [dConnL_def]; rfl
  have hs : ∑ lam : Fin n, adaptedDeriv N (fun q ↦ metricInv γ q.1 mu lam * adaptedDeriv N f lam q)
        sigma p = ∑ lam : Fin n, (partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 sigma *
          adaptedDeriv N f lam p + metricInv γ p.1 mu lam * adaptedDeriv N (adaptedDeriv N f lam)
          sigma p) := Finset.sum_congr rfl fun lam _ ↦ by
    rw [adaptedDeriv_mul N (hd_gi lam) (hd_df lam) sigma,
      adaptedDeriv_base N (fun z ↦ metricInv γ z mu lam) sigma p]
  rw [hfun, adaptedDeriv_add N hd_chr hd_conf sigma,
    adaptedDeriv_base N (fun z ↦ baseChristoffel γ z mu nu rho) sigma p]
  congr 1
  change adaptedDeriv N (fun q ↦ 2⁻¹ * ((if mu = rho then 1 else 0) * adaptedDeriv N f nu q +
    (if mu = nu then 1 else 0) * adaptedDeriv N f rho q - metricMatrix γ q.1 nu rho *
      ∑ lam : Fin n, metricInv γ q.1 mu lam * adaptedDeriv N f lam q)) sigma p = _
  rw [adaptedDeriv_const_mul N _ ((((hd_df nu).const_mul _).fun_add
        ((hd_df rho).const_mul _)).fun_sub (hd_g.fun_mul hd_sum)) sigma,
    adaptedDeriv_sub N (((hd_df nu).const_mul _).fun_add ((hd_df rho).const_mul _))
      (hd_g.fun_mul hd_sum) sigma,
    adaptedDeriv_add N ((hd_df nu).const_mul _) ((hd_df rho).const_mul _) sigma,
    adaptedDeriv_const_mul N _ (hd_df nu) sigma, adaptedDeriv_const_mul N _ (hd_df rho) sigma,
    adaptedDeriv_mul N hd_g hd_sum sigma,
    adaptedDeriv_base N (fun z ↦ metricMatrix γ z nu rho) sigma p,
    adaptedDeriv_sum N (fun lam ↦ (hd_gi lam).fun_mul (hd_df lam)) sigma, hs]

private lemma sum_chr_mul_conf {γ : MetricField n} (N : NConn n) (f : ProdVec n → ℝ)
    {p : ProdVec n} (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm) (nu mu rho sigma : Fin n) :
    ∑ k : Fin n, (baseChristoffel γ p.1 k nu rho * dConnLConf γ N f p mu k sigma +
        dConnLConf γ N f p k nu rho * baseChristoffel γ p.1 mu k sigma) -
      ∑ k : Fin n, (baseChristoffel γ p.1 k nu sigma * dConnLConf γ N f p mu k rho +
        dConnLConf γ N f p k nu sigma * baseChristoffel γ p.1 mu k rho) =
      2⁻¹ * (∑ k : Fin n, (baseChristoffel γ p.1 k nu rho * (if mu = sigma then 1 else 0) -
          baseChristoffel γ p.1 k nu sigma * (if mu = rho then 1 else 0)) * adaptedDeriv N f k p +
        ∑ k : Fin n, ∑ lam : Fin n, (baseChristoffel γ p.1 k nu sigma * metricMatrix γ p.1 rho k -
            baseChristoffel γ p.1 k nu rho * metricMatrix γ p.1 sigma k) *
          metricInv γ p.1 mu lam * adaptedDeriv N f lam p +
        ∑ k : Fin n, ∑ lam : Fin n, (baseChristoffel γ p.1 mu k rho * metricMatrix γ p.1 sigma nu -
            baseChristoffel γ p.1 mu k sigma * metricMatrix γ p.1 rho nu) *
          metricInv γ p.1 k lam * adaptedDeriv N f lam p) := by
  have hs0 := hsymm.self_of_nhds
  have hpart (r s : Fin n) :
      ∑ k : Fin n, (baseChristoffel γ p.1 k nu r * dConnLConf γ N f p mu k s +
          dConnLConf γ N f p k nu r * baseChristoffel γ p.1 mu k s) =
        2⁻¹ * (∑ k : Fin n, baseChristoffel γ p.1 k nu r *
            ((if mu = s then 1 else 0) * adaptedDeriv N f k p) +
          baseChristoffel γ p.1 mu nu r * adaptedDeriv N f s p -
          ∑ k : Fin n, baseChristoffel γ p.1 k nu r * metricMatrix γ p.1 k s *
            ∑ lam : Fin n, metricInv γ p.1 mu lam * adaptedDeriv N f lam p +
          adaptedDeriv N f nu p * baseChristoffel γ p.1 mu r s +
          adaptedDeriv N f r p * baseChristoffel γ p.1 mu nu s -
          ∑ k : Fin n, metricMatrix γ p.1 nu r *
            (∑ lam : Fin n, metricInv γ p.1 k lam * adaptedDeriv N f lam p) *
            baseChristoffel γ p.1 mu k s) := by
    simp only [dConnLConf, confConnTerm]
    have hexp (k : Fin n) : baseChristoffel γ p.1 k nu r * (2⁻¹ * ((if mu = s then 1 else 0) *
          adaptedDeriv N f k p + (if mu = k then 1 else 0) * adaptedDeriv N f s p -
          metricMatrix γ p.1 k s * ∑ lam : Fin n, metricInv γ p.1 mu lam *
          adaptedDeriv N f lam p)) + 2⁻¹ * ((if k = r then 1 else 0) * adaptedDeriv N f nu p +
          (if k = nu then 1 else 0) * adaptedDeriv N f r p - metricMatrix γ p.1 nu r *
          ∑ lam : Fin n, metricInv γ p.1 k lam * adaptedDeriv N f lam p) *
          baseChristoffel γ p.1 mu k s =
        2⁻¹ * (baseChristoffel γ p.1 k nu r * ((if mu = s then 1 else 0) * adaptedDeriv N f k p) +
          baseChristoffel γ p.1 k nu r * ((if mu = k then 1 else 0) * adaptedDeriv N f s p) -
          baseChristoffel γ p.1 k nu r * metricMatrix γ p.1 k s *
            ∑ lam : Fin n, metricInv γ p.1 mu lam * adaptedDeriv N f lam p +
          ((if k = r then 1 else 0) * adaptedDeriv N f nu p) * baseChristoffel γ p.1 mu k s +
          ((if k = nu then 1 else 0) * adaptedDeriv N f r p) * baseChristoffel γ p.1 mu k s -
          metricMatrix γ p.1 nu r * (∑ lam : Fin n, metricInv γ p.1 k lam *
            adaptedDeriv N f lam p) * baseChristoffel γ p.1 mu k s) := by ring
    simp_rw [hexp, ← Finset.mul_sum]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_mul_ite_left mu (fun k ↦ baseChristoffel γ p.1 k nu r) (adaptedDeriv N f s p),
      sum_ite_mul_right r (adaptedDeriv N f nu p) (fun k ↦ baseChristoffel γ p.1 mu k s),
      sum_ite_mul_right nu (adaptedDeriv N f r p) (fun k ↦ baseChristoffel γ p.1 mu k s)]
  rw [hpart rho sigma, hpart sigma rho, baseChristoffel_comm hsymm mu rho sigma]
  have hs6 : ∑ k : Fin n, (baseChristoffel γ p.1 k nu rho * (if mu = sigma then 1 else 0) -
        baseChristoffel γ p.1 k nu sigma * (if mu = rho then 1 else 0)) * adaptedDeriv N f k p =
      ∑ k : Fin n, baseChristoffel γ p.1 k nu rho * ((if mu = sigma then 1 else 0) *
          adaptedDeriv N f k p) - ∑ k : Fin n, baseChristoffel γ p.1 k nu sigma *
        ((if mu = rho then 1 else 0) * adaptedDeriv N f k p) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs7 : ∑ k : Fin n, ∑ lam : Fin n, (baseChristoffel γ p.1 k nu sigma *
          metricMatrix γ p.1 rho k - baseChristoffel γ p.1 k nu rho * metricMatrix γ p.1 sigma k) *
        metricInv γ p.1 mu lam * adaptedDeriv N f lam p =
      ∑ k : Fin n, baseChristoffel γ p.1 k nu sigma * metricMatrix γ p.1 k rho *
          ∑ lam : Fin n, metricInv γ p.1 mu lam * adaptedDeriv N f lam p -
        ∑ k : Fin n, baseChristoffel γ p.1 k nu rho * metricMatrix γ p.1 k sigma *
          ∑ lam : Fin n, metricInv γ p.1 mu lam * adaptedDeriv N f lam p := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [metricMatrix_comm hs0 rho k, metricMatrix_comm hs0 sigma k]; ring
  have hs8 : ∑ k : Fin n, ∑ lam : Fin n, (baseChristoffel γ p.1 mu k rho *
          metricMatrix γ p.1 sigma nu - baseChristoffel γ p.1 mu k sigma *
          metricMatrix γ p.1 rho nu) * metricInv γ p.1 k lam * adaptedDeriv N f lam p =
      ∑ k : Fin n, metricMatrix γ p.1 nu sigma * (∑ lam : Fin n, metricInv γ p.1 k lam *
          adaptedDeriv N f lam p) * baseChristoffel γ p.1 mu k rho -
        ∑ k : Fin n, metricMatrix γ p.1 nu rho * (∑ lam : Fin n, metricInv γ p.1 k lam *
          adaptedDeriv N f lam p) * baseChristoffel γ p.1 mu k sigma := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [metricMatrix_comm hs0 sigma nu, metricMatrix_comm hs0 rho nu]; ring
  rw [hs6, hs7, hs8]; ring

private lemma sum_conf_mul_conf {γ : MetricField n} (N : NConn n) (f : ProdVec n → ℝ)
    {p : ProdVec n} (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (nu mu rho sigma : Fin n) :
    ∑ k : Fin n, (dConnLConf γ N f p k nu rho * dConnLConf γ N f p mu k sigma -
        dConnLConf γ N f p k nu sigma * dConnLConf γ N f p mu k rho) =
      4⁻¹ * curvDecompM γ N f p nu mu rho sigma := by
  simpa only [dConnLConf, curvDecompM_def] using sum_confConnTerm_mul_sub
    (metricMatrix γ p.1) (metricInv γ p.1) (metricMatrix_comm hsymm)
    (sum_metricMatrix_mul_metricInv hnd) (fun i ↦ adaptedDeriv N f i p) nu mu rho sigma

/-- Exact decomposition of the horizontal curvature d-tensor `R_ν^μ_{ρσ}` (Eq. (217)). -/
theorem horizCurvR_eq_decomp
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffAt ℝ 2 γ p.1) (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (hf : ContDiffAt ℝ 2 f p)
    (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) (nu mu rho sigma : Fin n) :
    horizCurvR γ N f p nu mu rho sigma =
      baseRiemannK γ p.1 nu mu rho sigma + 2⁻¹ * curvDecompL γ N f p nu mu rho sigma +
        4⁻¹ * curvDecompM γ N f p nu mu rho sigma := by
  have hs0 := hsymm.self_of_nhds
  have hd_chr (r s : Fin n) : partialDeriv (fun z ↦ baseChristoffel γ z mu nu r) p.1 s =
      partialDeriv (fun z ↦ baseChristoffel γ z mu r nu) p.1 s := by
    have heq : (fun z ↦ baseChristoffel γ z mu nu r) =ᶠ[𝓝 p.1]
        fun z ↦ baseChristoffel γ z mu r nu :=
      hsymm.eventually_nhds.mono fun z hz ↦ baseChristoffel_comm hz mu nu r
    simp only [partialDeriv_apply, heq.fderiv_eq]
  have hd_g (r s : Fin n) : partialDeriv (fun z ↦ metricMatrix γ z nu r) p.1 s =
      partialDeriv (fun z ↦ metricMatrix γ z r nu) p.1 s := by
    have heq : (fun z ↦ metricMatrix γ z nu r) =ᶠ[𝓝 p.1] fun z ↦ metricMatrix γ z r nu :=
      hsymm.mono fun z hz ↦ metricMatrix_comm hz nu r
    simp only [partialDeriv_apply, heq.fderiv_eq]
  have hL_quad : ∑ k : Fin n, (dConnL γ N f p k nu rho * dConnL γ N f p mu k sigma -
        dConnL γ N f p k nu sigma * dConnL γ N f p mu k rho) =
      ∑ k : Fin n, (baseChristoffel γ p.1 k nu rho * baseChristoffel γ p.1 mu sigma k -
          baseChristoffel γ p.1 k nu sigma * baseChristoffel γ p.1 mu rho k) +
        (∑ k : Fin n, (baseChristoffel γ p.1 k nu rho * dConnLConf γ N f p mu k sigma +
            dConnLConf γ N f p k nu rho * baseChristoffel γ p.1 mu k sigma) -
          ∑ k : Fin n, (baseChristoffel γ p.1 k nu sigma * dConnLConf γ N f p mu k rho +
            dConnLConf γ N f p k nu sigma * baseChristoffel γ p.1 mu k rho)) +
        ∑ k : Fin n, (dConnLConf γ N f p k nu rho * dConnLConf γ N f p mu k sigma -
          dConnLConf γ N f p k nu sigma * dConnLConf γ N f p mu k rho) := by
    have hL (i j k : Fin n) : dConnL γ N f p i j k =
        baseChristoffel γ p.1 i j k + dConnLConf γ N f p i j k := by rw [dConnL_def]; rfl
    have hexp (k : Fin n) : dConnL γ N f p k nu rho * dConnL γ N f p mu k sigma -
          dConnL γ N f p k nu sigma * dConnL γ N f p mu k rho =
        (baseChristoffel γ p.1 k nu rho * baseChristoffel γ p.1 mu k sigma -
            baseChristoffel γ p.1 k nu sigma * baseChristoffel γ p.1 mu k rho) +
          ((baseChristoffel γ p.1 k nu rho * dConnLConf γ N f p mu k sigma +
              dConnLConf γ N f p k nu rho * baseChristoffel γ p.1 mu k sigma) -
            (baseChristoffel γ p.1 k nu sigma * dConnLConf γ N f p mu k rho +
              dConnLConf γ N f p k nu sigma * baseChristoffel γ p.1 mu k rho)) +
          (dConnLConf γ N f p k nu rho * dConnLConf γ N f p mu k sigma -
            dConnLConf γ N f p k nu sigma * dConnLConf γ N f p mu k rho) := by
      rw [hL k nu rho, hL mu k sigma, hL k nu sigma, hL mu k rho]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hexp k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [baseChristoffel_comm hsymm mu _ sigma, baseChristoffel_comm hsymm mu _ rho]
  have hC : ∑ c : Fin n, dConnTildeC f p mu nu c * nonlinIntegrability N p c rho sigma = 2⁻¹ *
      ((if mu = nu then 1 else 0) * ∑ c : Fin n, nonlinIntegrability N p c rho sigma *
        vertPartial f c p) := by
    simp_rw [dConnTildeC_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : ∑ lam : Fin n, (metricMatrix γ p.1 nu sigma * partialDeriv (fun z ↦ metricInv γ z mu
          lam) p.1 rho - metricMatrix γ p.1 nu rho * partialDeriv (fun z ↦ metricInv γ z mu lam)
          p.1 sigma) * adaptedDeriv N f lam p =
      metricMatrix γ p.1 nu sigma * ∑ lam : Fin n, partialDeriv (fun z ↦ metricInv γ z mu lam) p.1
          rho * adaptedDeriv N f lam p - metricMatrix γ p.1 nu rho * ∑ lam : Fin n,
        partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 sigma * adaptedDeriv N f lam p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h5 : ∑ lam : Fin n, (metricMatrix γ p.1 nu sigma * metricInv γ p.1 mu lam *
          adaptedDeriv N (adaptedDeriv N f lam) rho p - metricMatrix γ p.1 nu rho *
          metricInv γ p.1 mu lam * adaptedDeriv N (adaptedDeriv N f lam) sigma p) =
      metricMatrix γ p.1 nu sigma * ∑ lam : Fin n, metricInv γ p.1 mu lam *
          adaptedDeriv N (adaptedDeriv N f lam) rho p - metricMatrix γ p.1 nu rho *
        ∑ lam : Fin n, metricInv γ p.1 mu lam * adaptedDeriv N (adaptedDeriv N f lam) sigma p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [horizCurvR_def, adaptedDeriv_dConnL N hγ hnd hf hN mu nu rho sigma,
    adaptedDeriv_dConnL N hγ hnd hf hN mu nu sigma rho, hd_chr rho sigma, hd_chr sigma rho,
    hL_quad, sum_chr_mul_conf N f hsymm nu mu rho sigma,
    sum_conf_mul_conf N f hs0 hnd nu mu rho sigma, hC, baseRiemannK_def, curvDecompL_def,
    hd_g sigma rho, hd_g rho sigma, h4, h5]; simp only [Finset.sum_add_distrib]; ring

private def dConnTildeLB (γ : MetricField n) (N : NConn n) (p : ProdVec n) (a b mu : Fin n) : ℝ :=
  vertPartial (fun q ↦ N q a mu) b p +
    ∑ c : Fin n, metricInv γ p.1 a c * partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 mu -
    ∑ d : Fin n, ∑ c : Fin n,
      metricMatrix γ p.1 b d * metricInv γ p.1 a c * vertPartial (fun q ↦ N q d mu) c p

private lemma dConnTildeL_eq_dConnTildeLB (γ : MetricField n) (N : NConn n) (f : ProdVec n → ℝ)
    (p : ProdVec n) (a b mu : Fin n) :
    dConnTildeL γ N f p a b mu =
      2⁻¹ * (dConnTildeLB γ N p a b mu + (if a = b then 1 else 0) * adaptedDeriv N f mu p) := by
  rw [dConnTildeL_def, dConnTildeLB]; ring

private lemma differentiableAt_dConnTildeLB {γ : MetricField n} (N : NConn n) {p : ProdVec n}
    (hγ : ContDiffAt ℝ 2 γ p.1) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hN : ∀ c k, ContDiffAt ℝ 2 (fun q ↦ N q c k) p) (a b k : Fin n) :
    DifferentiableAt ℝ (fun q ↦ dConnTildeLB γ N q a b k) p := by
  have hdγ := hγ.differentiableAt (by norm_num)
  have hv (d c : Fin n) := differentiableAt_vertPartial (hN d k) c
  have hg (d : Fin n) := differentiableAt_comp_fst (differentiableAt_metricMatrix hdγ b d)
  have hgi (c : Fin n) := differentiableAt_comp_fst (differentiableAt_metricInv hdγ hnd a c)
  have hdg (c : Fin n) := differentiableAt_comp_fst
    (differentiableAt_partialDeriv_of_contDiffAt (contDiffAt_metricMatrix hγ b c) k)
  exact ((hv a b).fun_add (DifferentiableAt.fun_sum fun c _ ↦ (hgi c).fun_mul (hdg c))).fun_sub
    (DifferentiableAt.fun_sum fun d _ ↦ DifferentiableAt.fun_sum fun c _ ↦
      ((hg d).fun_mul (hgi c)).fun_mul (hv d c))

private lemma adaptedDeriv_dConnTildeLB_sub {γ : MetricField n} (N : NConn n) {p : ProdVec n}
    (hγ : ContDiffAt ℝ 2 γ p.1) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hN : ∀ c k, ContDiffAt ℝ 2 (fun q ↦ N q c k) p) (a b rho sigma : Fin n) :
    adaptedDeriv N (fun q ↦ dConnTildeLB γ N q a b rho) sigma p -
      adaptedDeriv N (fun q ↦ dConnTildeLB γ N q a b sigma) rho p =
      (adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r a rho) b q) sigma p -
          adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r a sigma) b q) rho p) +
        ∑ c : Fin n, (partialDeriv (fun z ↦ metricInv γ z a c) p.1 sigma *
            partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 rho -
          partialDeriv (fun z ↦ metricInv γ z a c) p.1 rho *
            partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 sigma) +
        ∑ c : Fin n, ∑ d : Fin n, metricInv γ p.1 a c *
          (partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 rho * vertPartial (fun r ↦
              N r d sigma) c p - partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 sigma *
            vertPartial (fun r ↦ N r d rho) c p) +
        ∑ c : Fin n, ∑ d : Fin n, metricMatrix γ p.1 b d *
          (partialDeriv (fun z ↦ metricInv γ z a c) p.1 rho * vertPartial (fun r ↦
              N r d sigma) c p - partialDeriv (fun z ↦ metricInv γ z a c) p.1 sigma *
            vertPartial (fun r ↦ N r d rho) c p) +
        ∑ c : Fin n, ∑ d : Fin n, metricMatrix γ p.1 b d * metricInv γ p.1 a c *
          (adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r d sigma) c q) rho p -
            adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r d rho) c q) sigma p) := by
  have hdγ := hγ.differentiableAt (by norm_num)
  have h1_part (k s : Fin n) : adaptedDeriv N (fun q ↦ dConnTildeLB γ N q a b k) s p =
      adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r a k) b q) s p +
        ∑ c : Fin n, (partialDeriv (fun z ↦ metricInv γ z a c) p.1 s * partialDeriv (fun z ↦
            metricMatrix γ z b c) p.1 k + metricInv γ p.1 a c *
          partialDeriv (fun z ↦ partialDeriv (fun w ↦ metricMatrix γ w b c) z k) p.1 s) -
        ∑ d : Fin n, ∑ c : Fin n, ((partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 s *
              metricInv γ p.1 a c + metricMatrix γ p.1 b d *
              partialDeriv (fun z ↦ metricInv γ z a c) p.1 s) * vertPartial (fun r ↦ N r d k) c p +
            metricMatrix γ p.1 b d * metricInv γ p.1 a c *
              adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r d k) c q) s p) := by
    have hv (d c : Fin n) := differentiableAt_vertPartial (hN d k) c
    have hg (d : Fin n) := differentiableAt_comp_fst (differentiableAt_metricMatrix hdγ b d)
    have hgi (c : Fin n) := differentiableAt_comp_fst (differentiableAt_metricInv hdγ hnd a c)
    have hdg (c : Fin n) := differentiableAt_comp_fst
      (differentiableAt_partialDeriv_of_contDiffAt (contDiffAt_metricMatrix hγ b c) k)
    have ht2 := DifferentiableAt.fun_sum (u := Finset.univ) fun c _ ↦ (hgi c).fun_mul (hdg c)
    have ht3 := DifferentiableAt.fun_sum (u := Finset.univ) fun d _ ↦
      DifferentiableAt.fun_sum (u := Finset.univ) fun c _ ↦
        ((hg d).fun_mul (hgi c)).fun_mul (hv d c)
    change adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r a k) b q +
        ∑ c : Fin n, metricInv γ q.1 a c * partialDeriv (fun z ↦ metricMatrix γ z b c) q.1 k -
        ∑ d : Fin n, ∑ c : Fin n, metricMatrix γ q.1 b d * metricInv γ q.1 a c *
          vertPartial (fun r ↦ N r d k) c q) s p = _
    rw [adaptedDeriv_sub N ((hv a b).fun_add ht2) ht3 s, adaptedDeriv_add N (hv a b) ht2 s,
      adaptedDeriv_sum N (fun c ↦ (hgi c).fun_mul (hdg c)) s,
      adaptedDeriv_sum N (fun d ↦ DifferentiableAt.fun_sum fun c _ ↦
        ((hg d).fun_mul (hgi c)).fun_mul (hv d c)) s]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun c _ ↦ by
        rw [adaptedDeriv_mul N (hgi c) (hdg c) s,
          adaptedDeriv_base N (fun z ↦ metricInv γ z a c) s p,
          adaptedDeriv_base N (fun z ↦ partialDeriv (fun w ↦ metricMatrix γ w b c) z k) s p]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [adaptedDeriv_sum N (fun c ↦ ((hg d).fun_mul (hgi c)).fun_mul (hv d c)) s]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [adaptedDeriv_mul N ((hg d).fun_mul (hgi c)) (hv d c) s,
        adaptedDeriv_mul N (hg d) (hgi c) s, adaptedDeriv_base N (fun z ↦ metricMatrix γ z b d) s p,
        adaptedDeriv_base N (fun z ↦ metricInv γ z a c) s p]
  have h2_comm (c : Fin n) :=
    partialDeriv_partialDeriv_comm (contDiffAt_metricMatrix hγ b c) rho sigma
  rw [h1_part rho sigma, h1_part sigma rho]
  have hs_d2g' : ∑ c : Fin n, (partialDeriv (fun z ↦ metricInv γ z a c) p.1 sigma *
          partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 rho + metricInv γ p.1 a c *
          partialDeriv (fun z ↦ partialDeriv (fun w ↦ metricMatrix γ w b c) z rho) p.1 sigma) -
        ∑ c : Fin n, (partialDeriv (fun z ↦ metricInv γ z a c) p.1 rho *
          partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 sigma + metricInv γ p.1 a c *
          partialDeriv (fun z ↦ partialDeriv (fun w ↦ metricMatrix γ w b c) z sigma) p.1 rho) =
      ∑ c : Fin n, (partialDeriv (fun z ↦ metricInv γ z a c) p.1 sigma * partialDeriv (fun z ↦
          metricMatrix γ z b c) p.1 rho - partialDeriv (fun z ↦ metricInv γ z a c) p.1 rho *
        partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 sigma) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by rw [h2_comm c]; ring
  have hs_456 : -(∑ d : Fin n, ∑ c : Fin n, ((partialDeriv (fun z ↦ metricMatrix γ z b d) p.1
            sigma * metricInv γ p.1 a c + metricMatrix γ p.1 b d *
            partialDeriv (fun z ↦ metricInv γ z a c) p.1 sigma) * vertPartial (fun r ↦ N r d rho)
            c p + metricMatrix γ p.1 b d * metricInv γ p.1 a c *
            adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r d rho) c q) sigma p) -
        ∑ d : Fin n, ∑ c : Fin n, ((partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 rho *
            metricInv γ p.1 a c + metricMatrix γ p.1 b d *
            partialDeriv (fun z ↦ metricInv γ z a c) p.1 rho) * vertPartial (fun r ↦ N r d sigma)
            c p + metricMatrix γ p.1 b d * metricInv γ p.1 a c *
            adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r d sigma) c q) rho p)) =
      ∑ c : Fin n, ∑ d : Fin n, metricInv γ p.1 a c * (partialDeriv (fun z ↦
          metricMatrix γ z b d) p.1 rho * vertPartial (fun r ↦ N r d sigma) c p -
        partialDeriv (fun z ↦ metricMatrix γ z b d) p.1 sigma *
          vertPartial (fun r ↦ N r d rho) c p) +
        ∑ c : Fin n, ∑ d : Fin n, metricMatrix γ p.1 b d * (partialDeriv (fun z ↦
            metricInv γ z a c) p.1 rho * vertPartial (fun r ↦ N r d sigma) c p -
          partialDeriv (fun z ↦ metricInv γ z a c) p.1 sigma *
            vertPartial (fun r ↦ N r d rho) c p) +
        ∑ c : Fin n, ∑ d : Fin n, metricMatrix γ p.1 b d * metricInv γ p.1 a c *
          (adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r d sigma) c q) rho p -
            adaptedDeriv N (fun q ↦ vertPartial (fun r ↦ N r d rho) c q) sigma p) := by
    symm; simp_rw [← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm]; arg 1; arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  linarith [hs_d2g', hs_456]

private lemma sum_dConnTildeL_mul_sub {γ : MetricField n} (N : NConn n) (f : ProdVec n → ℝ)
    {p : ProdVec n} (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (b a rho sigma : Fin n) :
    ∑ c : Fin n, (dConnTildeL γ N f p c b rho * dConnTildeL γ N f p a c sigma -
        dConnTildeL γ N f p c b sigma * dConnTildeL γ N f p a c rho) =
      4⁻¹ * curvDecompTildeM γ N f p b a rho sigma := by
  let B := fun x y m ↦ dConnTildeLB γ N p x y m
  let df := fun m ↦ adaptedDeriv N f m p
  let vN := fun x y m ↦ vertPartial (fun r ↦ N r x m) y p
  let dg := fun x y m ↦ partialDeriv (fun z ↦ metricMatrix γ z x y) p.1 m
  let g := metricMatrix γ p.1
  let gi := metricInv γ p.1
  have hcross : ∑ c : Fin n, (dConnTildeL γ N f p c b rho * dConnTildeL γ N f p a c sigma -
        dConnTildeL γ N f p c b sigma * dConnTildeL γ N f p a c rho) =
      4⁻¹ * ∑ c : Fin n, (B c b rho * B a c sigma - B c b sigma * B a c rho) := by
    simp_rw [dConnTildeL_eq_dConnTildeLB γ N f p]
    have hsplit (c : Fin n) : 2⁻¹ * (B c b rho + (if c = b then 1 else 0) * df rho) *
          (2⁻¹ * (B a c sigma + (if a = c then 1 else 0) * df sigma)) -
        2⁻¹ * (B c b sigma + (if c = b then 1 else 0) * df sigma) *
          (2⁻¹ * (B a c rho + (if a = c then 1 else 0) * df rho)) =
        4⁻¹ * ((B c b rho * B a c sigma - B c b sigma * B a c rho) +
          (B c b rho * ((if a = c then 1 else 0) * df sigma) -
            B c b sigma * ((if a = c then 1 else 0) * df rho)) +
          (((if c = b then 1 else 0) * df rho) * B a c sigma -
            ((if c = b then 1 else 0) * df sigma) * B a c rho) +
          (((if c = b then 1 else 0) * df rho) * ((if a = c then 1 else 0) * df sigma) -
            ((if c = b then 1 else 0) * df sigma) * ((if a = c then 1 else 0) * df rho))) := by
      ring
    rw [Finset.sum_congr rfl fun c _ ↦ hsplit c, ← Finset.mul_sum]; congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_mul_ite_left a (fun c ↦ B c b rho) (df sigma),
      sum_mul_ite_left a (fun c ↦ B c b sigma) (df rho),
      sum_ite_mul_right b (df rho) (fun c ↦ B a c sigma),
      sum_ite_mul_right b (df sigma) (fun c ↦ B a c rho)]
    have h4zero : ∑ c : Fin n, ((if c = b then (1 : ℝ) else 0) * df rho) *
          ((if a = c then 1 else 0) * df sigma) - ∑ c : Fin n, ((if c = b then (1 : ℝ) else 0) *
          df sigma) * ((if a = c then 1 else 0) * df rho) = 0 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
    linarith [h4zero]
  have h23 (m s : Fin n) : ∑ c : Fin n, (∑ d : Fin n, gi c d * dg b d m) *
        (∑ f' : Fin n, ∑ e : Fin n, g c f' * gi a e * vN f' e s) =
      ∑ e : Fin n, ∑ d : Fin n, gi a e * vN d e s * dg b d m := by
    trans ∑ d : Fin n, ∑ f' : Fin n, (∑ c : Fin n, gi c d * g c f') *
        (dg b d m * ∑ e : Fin n, gi a e * vN f' e s)
    · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · trans ∑ d : Fin n, ∑ e : Fin n, gi a e * vN d e s * dg b d m
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp_rw [show ∀ f', ∑ c : Fin n, gi c d * g c f' = if d = f' then 1 else 0 from
          sum_metricInv_col_mul_metricMatrix hsymm hnd d]
        rw [sum_ite_left_mul_fn d (fun f' ↦ dg b d m * ∑ e : Fin n, gi a e * vN f' e s),
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_comm]
  have h33 (m s : Fin n) : ∑ c : Fin n, (∑ d : Fin n, ∑ e : Fin n, g b d * gi c e * vN d e m) *
        (∑ f' : Fin n, ∑ k : Fin n, g c f' * gi a k * vN f' k s) =
      ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, g b d * gi a e * vN d c m * vN c e s := by
    trans ∑ d : Fin n, ∑ e : Fin n, ∑ f' : Fin n, (∑ c : Fin n, gi c e * g c f') *
        (g b d * vN d e m * ∑ k : Fin n, gi a k * vN f' k s)
    · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · trans ∑ d : Fin n, ∑ e : Fin n, ∑ k : Fin n, g b d * gi a k * vN d e m * vN e k s
      · refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
        simp_rw [show ∀ f', ∑ c : Fin n, gi c e * g c f' = if e = f' then 1 else 0 from
          sum_metricInv_col_mul_metricMatrix hsymm hnd e]
        rw [sum_ite_left_mul_fn e (fun f' ↦ g b d * vN d e m * ∑ k : Fin n, gi a k * vN f' k s),
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_comm]
  have hBB (m s : Fin n) : ∑ c : Fin n, B c b m * B a c s =
      ∑ c : Fin n, vN c b m * vN a c s + ∑ c : Fin n, ∑ d : Fin n, gi c d * vN a c s * dg b d m +
        ∑ c : Fin n, ∑ d : Fin n, gi a d * vN c b m * dg c d s -
        ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, g b d * gi c e * vN d e m * vN a c s +
        ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, gi a e * gi c d * dg c e s * dg b d m -
        ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, ∑ k : Fin n,
          g b d * gi a k * gi c e * vN d e m * dg c k s -
        ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, g c d * gi a e * vN d e s * vN c b m -
        ∑ c : Fin n, ∑ d : Fin n, gi a c * vN d c s * dg b d m +
        ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, g b d * gi a e * vN d c m * vN c e s := by
    have hexp (c : Fin n) : B c b m * B a c s = vN c b m * vN a c s +
        (∑ d : Fin n, gi c d * dg b d m) * vN a c s + vN c b m * (∑ d : Fin n, gi a d * dg c d s) -
        (∑ d : Fin n, ∑ e : Fin n, g b d * gi c e * vN d e m) * vN a c s +
        (∑ d : Fin n, gi c d * dg b d m) * (∑ e : Fin n, gi a e * dg c e s) -
        (∑ d : Fin n, ∑ e : Fin n, g b d * gi c e * vN d e m) * (∑ k : Fin n, gi a k * dg c k s) -
        vN c b m * (∑ d : Fin n, ∑ e : Fin n, g c d * gi a e * vN d e s) -
        (∑ d : Fin n, gi c d * dg b d m) *
          (∑ f' : Fin n, ∑ e : Fin n, g c f' * gi a e * vN f' e s) +
        (∑ d : Fin n, ∑ e : Fin n, g b d * gi c e * vN d e m) *
          (∑ f' : Fin n, ∑ k : Fin n, g c f' * gi a k * vN f' k s) := by
      dsimp only [B, dConnTildeLB, vN, dg, g, gi]; ring
    rw [Finset.sum_congr rfl fun c _ ↦ hexp c]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h23 m s, h33 m s]
    have ht5 (c : Fin n) : (∑ d : Fin n, gi c d * dg b d m) * (∑ e : Fin n, gi a e * dg c e s) =
        ∑ d : Fin n, ∑ e : Fin n, gi a e * gi c d * dg c e s * dg b d m := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have ht6 (c : Fin n) : (∑ d : Fin n, ∑ e : Fin n, g b d * gi c e * vN d e m) *
          (∑ k : Fin n, gi a k * dg c k s) =
        ∑ d : Fin n, ∑ e : Fin n, ∑ k : Fin n, g b d * gi a k * gi c e * vN d e m * dg c k s := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [ht5, ht6, Finset.sum_mul, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) rfl) rfl) rfl) ?_) rfl) rfl
    · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcross]; congr 1
  rw [Finset.sum_sub_distrib, hBB rho sigma, hBB sigma rho, curvDecompTildeM_def]
  have h7_10 : ∑ c : Fin n, ∑ d : Fin n, g b d * gi a c * (vN d c sigma * df rho -
        vN d c rho * df sigma) + ∑ c : Fin n, ∑ d : Fin n, g b c * gi a d *
        (vN c d rho * df sigma - vN c d sigma * df rho) = 0 := by
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun d _ ↦ by ring
  have hsub9 (a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℝ) :
      (a1 + a2 + a3 - a4 + a5 - a6 - a7 - a8 + a9) -
        (b1 + b2 + b3 - b4 + b5 - b6 - b7 - b8 + b9) = (a1 - b1) + (a2 - b2) + (a3 - b3) +
        (b4 - a4) + (a5 - b5) + (b6 - a6) + (b7 - a7) + (b8 - a8) + (a9 - b9) := by ring
  rw [hsub9, show ∑ c : Fin n, vN c b rho * vN a c sigma - ∑ c : Fin n, vN c b sigma * vN a c rho =
      ∑ c : Fin n, (vN c b rho * vN a c sigma - vN c b sigma * vN a c rho) from
    (Finset.sum_sub_distrib _ _).symm,
    sum2_sub_eq (fun c d ↦ show gi c d * vN a c sigma * dg b d rho - gi c d * vN a c rho *
      dg b d sigma = gi c d * (vN a c sigma * dg b d rho - vN a c rho * dg b d sigma) by ring),
    sum2_sub_eq (fun c d ↦ show gi a d * vN c b rho * dg c d sigma - gi a d * vN c b sigma *
      dg c d rho = gi a d * (vN c b rho * dg c d sigma - vN c b sigma * dg c d rho) by ring),
    sum3_sub_eq (fun c d e ↦ show g b d * gi c e * vN d e sigma * vN a c rho - g b d * gi c e *
      vN d e rho * vN a c sigma = g b d * gi c e * (vN d e sigma * vN a c rho -
        vN d e rho * vN a c sigma) by ring),
    sum3_sub_eq (fun c d e ↦ show gi a e * gi c d * dg c e sigma * dg b d rho - gi a e * gi c d *
      dg c e rho * dg b d sigma = gi a e * gi c d * (dg c e sigma * dg b d rho -
        dg c e rho * dg b d sigma) by ring),
    sum4_sub_eq (fun c d e k ↦ show g b d * gi a k * gi c e * vN d e sigma * dg c k rho - g b d *
      gi a k * gi c e * vN d e rho * dg c k sigma = g b d * gi a k * gi c e *
        (vN d e sigma * dg c k rho - vN d e rho * dg c k sigma) by ring),
    sum3_sub_eq (fun c d e ↦ show g c d * gi a e * vN d e rho * vN c b sigma - g c d * gi a e *
      vN d e sigma * vN c b rho = g c d * gi a e * (vN d e rho * vN c b sigma -
        vN d e sigma * vN c b rho) by ring),
    sum2_sub_eq (fun c d ↦ show gi a c * vN d c rho * dg b d sigma - gi a c * vN d c sigma *
      dg b d rho = gi a c * (vN d c rho * dg b d sigma - vN d c sigma * dg b d rho) by ring),
    sum3_sub_eq (fun c d e ↦ show g b d * gi a e * vN d c rho * vN c e sigma - g b d * gi a e *
      vN d c sigma * vN c e rho = g b d * gi a e * (vN d c rho * vN c e sigma -
        vN d c sigma * vN c e rho) by ring)]
  dsimp only [vN, dg, df, g, gi] at h7_10 ⊢; linarith [h7_10]

/-- Exact decomposition of the mixed curvature d-tensor `R_b^a_{ρσ}` (Eq. (218)). -/
theorem mixedCurvR_eq_decomp
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffAt ℝ 2 γ p.1) (hsymm : (γ p.1).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (hf : ContDiffAt ℝ 2 f p)
    (hN : ∀ c k, ContDiffAt ℝ 2 (fun q ↦ N q c k) p) (b a rho sigma : Fin n) :
    mixedCurvR γ N f p b a rho sigma =
      2⁻¹ * curvDecompTildeL γ N f p b a rho sigma +
        4⁻¹ * curvDecompTildeM γ N f p b a rho sigma := by
  have hN_diff : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p :=
    fun c k ↦ (hN c k).differentiableAt (by norm_num)
  have hd_tildeL (k s : Fin n) : adaptedDeriv N (fun q ↦ dConnTildeL γ N f q a b k) s p =
      2⁻¹ * (adaptedDeriv N (fun q ↦ dConnTildeLB γ N q a b k) s p +
        (if a = b then 1 else 0) * adaptedDeriv N (adaptedDeriv N f k) s p) := by
    have hd_B := differentiableAt_dConnTildeLB N hγ hnd hN a b k
    have hd_f := differentiableAt_adaptedDeriv N hf hN_diff k
    have hfun : (fun q ↦ dConnTildeL γ N f q a b k) = fun q ↦ 2⁻¹ *
        (dConnTildeLB γ N q a b k + (if a = b then 1 else 0) * adaptedDeriv N f k q) := by
      ext q; exact dConnTildeL_eq_dConnTildeLB γ N f q a b k
    rw [hfun, adaptedDeriv_const_mul N _ (hd_B.fun_add (hd_f.const_mul _)) s,
      adaptedDeriv_add N hd_B (hd_f.const_mul _) s, adaptedDeriv_const_mul N _ hd_f s]
  have hC : ∑ c : Fin n, dConnC γ f p a b c * nonlinIntegrability N p c rho sigma =
      2⁻¹ * (nonlinIntegrability N p a rho sigma * vertPartial f b p +
        (if a = b then 1 else 0) * ∑ c : Fin n, nonlinIntegrability N p c rho sigma *
          vertPartial f c p - ∑ c : Fin n, ∑ d : Fin n, nonlinIntegrability N p c rho sigma *
          metricMatrix γ p.1 b c * metricInv γ p.1 a d * vertPartial f d p) := by
    simp_rw [dConnC_def]
    have hexp (c : Fin n) : 2⁻¹ * ((if a = c then 1 else 0) * vertPartial f b p +
          (if a = b then 1 else 0) * vertPartial f c p - metricMatrix γ p.1 b c *
            ∑ d : Fin n, metricInv γ p.1 a d * vertPartial f d p) *
          nonlinIntegrability N p c rho sigma =
        2⁻¹ * ((if a = c then 1 else 0) * (vertPartial f b p *
            nonlinIntegrability N p c rho sigma) +
          (if a = b then 1 else 0) * (nonlinIntegrability N p c rho sigma * vertPartial f c p) -
          ∑ d : Fin n, nonlinIntegrability N p c rho sigma * metricMatrix γ p.1 b c *
            metricInv γ p.1 a d * vertPartial f d p) := by
      have hsub : metricMatrix γ p.1 b c * (∑ d : Fin n, metricInv γ p.1 a d * vertPartial f d p) *
            nonlinIntegrability N p c rho sigma = ∑ d : Fin n, nonlinIntegrability N p c rho sigma *
            metricMatrix γ p.1 b c * metricInv γ p.1 a d * vertPartial f d p := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← hsub]; ring
    rw [Finset.sum_congr rfl fun c _ ↦ hexp c, ← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ite_left_mul_fn a (fun c ↦ vertPartial f b p * nonlinIntegrability N p c rho sigma)]
    ring
  rw [mixedCurvR_def, hd_tildeL rho sigma, hd_tildeL sigma rho,
    sum_dConnTildeL_mul_sub N f hsymm hnd b a rho sigma, hC, curvDecompTildeL_def]
  linarith [adaptedDeriv_dConnTildeLB_sub N hγ hnd hN a b rho sigma]

/-- Vanishing of the mixed vertical-horizontal curvature d-tensor `S_ν^μ_{ab}` (Eq. (219)). -/
theorem horizCurvS_eq_zero {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) (nu mu a b : Fin n) :
    horizCurvS f p nu mu a b = 0 := by
  have h1 (r s : Fin n) : vertPartial (fun q ↦ dConnTildeC f q mu nu r) s p =
      2⁻¹ * ((if mu = nu then 1 else 0) * vertPartial (vertPartial f r) s p) := by
    have hfun : (fun q ↦ dConnTildeC f q mu nu r) =
        fun q ↦ (2⁻¹ * if mu = nu then (1 : ℝ) else 0) * vertPartial f r q := by
      ext q; rw [dConnTildeC_def]; ring
    rw [hfun, vertPartial_const_mul _ (differentiableAt_vertPartial_of_vert hf r) s]; ring
  have hquad : ∑ lam : Fin n, (dConnTildeC f p lam nu a * dConnTildeC f p mu lam b -
      dConnTildeC f p lam nu b * dConnTildeC f p mu lam a) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp only [dConnTildeC_def]; ring
  rw [horizCurvS_def, h1 a b, h1 b a, vertPartial_vertPartial_comm_of_vert hf a b, hquad]; ring

/-- Exact decomposition of the vertical curvature d-tensor `S_b^a_{cd}` (Eqs. (220)--(223)). -/
theorem vertCurvS_eq_decomp
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) (b a c d : Fin n) :
    vertCurvS γ f p b a c d =
      2⁻¹ * (((if a = c then 1 else 0) * vertPartial (vertPartial f b) d p -
            (if a = d then 1 else 0) * vertPartial (vertPartial f b) c p) +
          ∑ e : Fin n, (metricMatrix γ p.1 b d * metricInv γ p.1 a e *
              vertPartial (vertPartial f e) c p -
            metricMatrix γ p.1 b c * metricInv γ p.1 a e *
              vertPartial (vertPartial f e) d p)) +
        4⁻¹ * (((if a = d then 1 else 0) * vertPartial f b p * vertPartial f c p -
            (if a = c then 1 else 0) * vertPartial f b p * vertPartial f d p) +
          ((if a = c then 1 else 0) * metricMatrix γ p.1 d b -
              (if a = d then 1 else 0) * metricMatrix γ p.1 c b) *
            ∑ e : Fin n, ∑ k : Fin n, metricInv γ p.1 e k * vertPartial f e p *
              vertPartial f k p +
          ∑ e : Fin n, (metricMatrix γ p.1 b c * metricInv γ p.1 a e *
              vertPartial f d p * vertPartial f e p -
            metricMatrix γ p.1 b d * metricInv γ p.1 a e *
              vertPartial f c p * vertPartial f e p)) := by
  have h1 (r s : Fin n) : vertPartial (fun q ↦ dConnC γ f q a b r) s p =
      2⁻¹ * ((if a = r then 1 else 0) * vertPartial (vertPartial f b) s p +
        (if a = b then 1 else 0) * vertPartial (vertPartial f r) s p -
        metricMatrix γ p.1 b r *
          ∑ e : Fin n, metricInv γ p.1 a e * vertPartial (vertPartial f e) s p) := by
    have hcongr : vertPartial (fun q ↦ dConnC γ f q a b r) s p = vertPartial (fun q ↦ 2⁻¹ *
        ((if a = r then 1 else 0) * vertPartial f b q + (if a = b then 1 else 0) *
          vertPartial f r q - metricMatrix γ p.1 b r * ∑ e : Fin n, metricInv γ p.1 a e *
          vertPartial f e q)) s p := vertPartial_congr_vert (fun w ↦ by rw [dConnC_def]) s
    have hv (k : Fin n) := differentiableAt_vertPartial_of_vert hf k
    have hsum : DifferentiableAt ℝ (fun w ↦ ∑ e : Fin n,
        metricInv γ p.1 a e * vertPartial f e (p.1, w)) p.2 :=
      DifferentiableAt.fun_sum fun e _ ↦ (hv e).const_mul _
    have hs_e : ∑ e : Fin n, vertPartial (fun q ↦ metricInv γ p.1 a e * vertPartial f e q) s p =
        ∑ e : Fin n, metricInv γ p.1 a e * vertPartial (vertPartial f e) s p :=
      Finset.sum_congr rfl fun e _ ↦ vertPartial_const_mul _ (hv e) s
    rw [hcongr, vertPartial_const_mul _ ((((hv b).const_mul _).fun_add
          ((hv r).const_mul _)).fun_sub (hsum.const_mul _)) s,
      vertPartial_sub (((hv b).const_mul _).fun_add ((hv r).const_mul _)) (hsum.const_mul _) s,
      vertPartial_add ((hv b).const_mul _) ((hv r).const_mul _) s,
      vertPartial_const_mul _ (hv b) s, vertPartial_const_mul _ (hv r) s,
      vertPartial_const_mul _ hsum s, vertPartial_sum (fun e ↦ (hv e).const_mul _) s, hs_e]
  have hlin : vertPartial (fun q ↦ dConnC γ f q a b c) d p -
        vertPartial (fun q ↦ dConnC γ f q a b d) c p =
      2⁻¹ * (((if a = c then 1 else 0) * vertPartial (vertPartial f b) d p -
          (if a = d then 1 else 0) * vertPartial (vertPartial f b) c p) +
        ∑ e : Fin n, (metricMatrix γ p.1 b d * metricInv γ p.1 a e *
            vertPartial (vertPartial f e) c p -
          metricMatrix γ p.1 b c * metricInv γ p.1 a e *
            vertPartial (vertPartial f e) d p)) := by
    rw [h1 c d, h1 d c, vertPartial_vertPartial_comm_of_vert hf c d]
    have hsum_sub : metricMatrix γ p.1 b d * ∑ e : Fin n, metricInv γ p.1 a e *
            vertPartial (vertPartial f e) c p -
          metricMatrix γ p.1 b c * ∑ e : Fin n, metricInv γ p.1 a e *
            vertPartial (vertPartial f e) d p =
        ∑ e : Fin n, (metricMatrix γ p.1 b d * metricInv γ p.1 a e *
            vertPartial (vertPartial f e) c p -
          metricMatrix γ p.1 b c * metricInv γ p.1 a e *
            vertPartial (vertPartial f e) d p) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hsum_sub]; ring
  have hquad : ∑ e : Fin n, (dConnC γ f p e b c * dConnC γ f p a e d -
        dConnC γ f p e b d * dConnC γ f p a e c) =
      4⁻¹ * (((if a = d then 1 else 0) * vertPartial f b p * vertPartial f c p -
          (if a = c then 1 else 0) * vertPartial f b p * vertPartial f d p) +
        ((if a = c then 1 else 0) * metricMatrix γ p.1 d b -
            (if a = d then 1 else 0) * metricMatrix γ p.1 c b) *
          ∑ e : Fin n, ∑ k : Fin n, metricInv γ p.1 e k * vertPartial f e p * vertPartial f k p +
        ∑ e : Fin n, (metricMatrix γ p.1 b c * metricInv γ p.1 a e * vertPartial f d p *
            vertPartial f e p -
          metricMatrix γ p.1 b d * metricInv γ p.1 a e * vertPartial f c p *
            vertPartial f e p)) := by
    have hC_eq (i j k : Fin n) : dConnC γ f p i j k = confConnTerm (metricMatrix γ p.1)
        (metricInv γ p.1) (fun r ↦ vertPartial f r p) i j k := by rw [dConnC_def]; rfl
    simp_rw [hC_eq]
    rw [sum_confConnTerm_mul_sub (metricMatrix γ p.1) (metricInv γ p.1) (metricMatrix_comm hsymm)
      (sum_metricMatrix_mul_metricInv hnd) (fun r ↦ vertPartial f r p) b a c d]
    have hs : ∑ lam : Fin n, (metricMatrix γ p.1 b c * vertPartial f d p -
          metricMatrix γ p.1 b d * vertPartial f c p) * metricInv γ p.1 a lam *
          vertPartial f lam p =
        ∑ e : Fin n, (metricMatrix γ p.1 b c * metricInv γ p.1 a e * vertPartial f d p *
            vertPartial f e p -
          metricMatrix γ p.1 b d * metricInv γ p.1 a e * vertPartial f c p *
            vertPartial f e p) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  rw [vertCurvS_def, hlin, hquad]

/-- For a constant conformal factor `f = const`, `horizCurvR` reduces to `baseRiemannK`. -/
theorem horizCurvR_const_factor
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm) (nu mu rho sigma : Fin n) :
    horizCurvR γ N (fun _ ↦ c) p nu mu rho sigma = baseRiemannK γ p.1 nu mu rho sigma := by
  have hd_const (r : Fin n) (q : ProdVec n) : adaptedDeriv N (fun _ ↦ c) r q = 0 := by
    simp [adaptedDeriv_def, horizPartial_apply, vertPartial_apply]
  have hdL (lam i j : Fin n) (q : ProdVec n) :
      dConnL γ N (fun _ ↦ c) q lam i j = baseChristoffel γ q.1 lam i j := by
    simp [dConnL_def, hd_const]
  have hC (d : Fin n) : dConnTildeC (fun _ ↦ c) p mu nu d = 0 := by
    simp [dConnTildeC_def, vertPartial_apply]
  have heq_chr (r : Fin n) : partialDeriv (fun z ↦ baseChristoffel γ z mu nu r) p.1 =
      partialDeriv (fun z ↦ baseChristoffel γ z mu r nu) p.1 := by
    have heq : (fun z ↦ baseChristoffel γ z mu nu r) =ᶠ[𝓝 p.1]
        fun z ↦ baseChristoffel γ z mu r nu :=
      hsymm.eventually_nhds.mono fun z hz ↦ baseChristoffel_comm hz mu nu r
    ext s; simp only [partialDeriv_apply, heq.fderiv_eq]
  rw [horizCurvR_def]; simp_rw [hdL, hC, zero_mul, Finset.sum_const_zero, add_zero]
  rw [adaptedDeriv_base N (fun z ↦ baseChristoffel γ z mu nu rho) sigma p,
    adaptedDeriv_base N (fun z ↦ baseChristoffel γ z mu nu sigma) rho p,
    heq_chr rho, heq_chr sigma, baseRiemannK_def]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [baseChristoffel_comm hsymm mu k sigma, baseChristoffel_comm hsymm mu k rho]

/-- In the Riemannian limit (`N = 0`, `f = 0`), `horizCurvR` reduces to `baseRiemannK`. -/
theorem horizCurvR_riemannianLimit
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm) (nu mu rho sigma : Fin n) :
    horizCurvR γ (fun _ _ _ ↦ 0) (fun _ ↦ 0) p nu mu rho sigma =
      baseRiemannK γ p.1 nu mu rho sigma :=
  horizCurvR_const_factor (fun _ _ _ ↦ 0) 0 hsymm nu mu rho sigma

/-- For a direction-independent conformal factor `f(x, y) = f₀(x)`, `vertCurvS = 0`. -/
theorem vertCurvS_base_factor
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (b a c d : Fin n) :
    vertCurvS γ (fun q ↦ f₀ q.1) p b a c d = 0 := by
  have hdC (x y z : Fin n) (q : ProdVec n) :
      dConnC γ (fun r ↦ f₀ r.1) q x y z = 0 := by simp [dConnC_def]
  simp_rw [vertCurvS_def, hdC]; simp [vertPartial_apply]

/-- For a constant conformal factor `f = const`, `vertCurvS = 0`. -/
theorem vertCurvS_const_factor
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (k : ℝ) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (b a c d : Fin n) :
    vertCurvS γ (fun _ ↦ k) p b a c d = 0 :=
  vertCurvS_base_factor γ (fun _ ↦ k) p b a c d

/-- For a constant conformal factor `f = const`, `horizCurvP = 0`. -/
theorem horizCurvP_const_factor
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (nu mu rho d : Fin n) :
    horizCurvP γ N (fun _ ↦ c) p nu mu rho d = 0 := by
  have hd_const (r : Fin n) (q : ProdVec n) : adaptedDeriv N (fun _ ↦ c) r q = 0 := by
    simp [adaptedDeriv_def, horizPartial_apply, vertPartial_apply]
  have hdL (i j k : Fin n) (q : ProdVec n) :
      dConnL γ N (fun _ ↦ c) q i j k = baseChristoffel γ q.1 i j k := by
    simp [dConnL_def, hd_const]
  have hC (i j r : Fin n) (q : ProdVec n) : dConnTildeC (fun _ ↦ c) q i j r = 0 := by
    simp [dConnTildeC_def, vertPartial_apply]
  simp only [horizCurvP_def, tildeCHorizCovDeriv_def]; simp_rw [hdL, hC]
  rw [vertPartial_base (fun z ↦ baseChristoffel γ z mu nu rho) d p]
  simp [adaptedDeriv_def, horizPartial_apply, vertPartial_apply]

end CurvatureDecompProofs

end Papers.arxiv_2308_13308
