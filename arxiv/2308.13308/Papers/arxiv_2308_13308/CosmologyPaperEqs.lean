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
public import Papers.arxiv_2308_13308.FLRWBase
public import Papers.arxiv_2308_13308.FLRWConformalRicci
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2308_13308.AdaptedCalculus
import Papers.arxiv_2308_13308.FLRWRicci

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Paper's Printed FLRW Friedmann-Like Equations and Reductions

Formalizes the printed Section 5.1 generalized Friedmann-like system from `apssamp.tex` (lines
514--575, Eqs. (515)--(574)) of *Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle
Spacetime* (`arXiv:2308.13308v1`) under standard Lean axioms, together with its derivation from
the stated Section 5 curvature expressions, Hubble-parameter formulation, general-relativity limit,
dynamical-`Λ` reduction, and isotropic logarithmic Eq. (546).

## Main declarations

* `paperFRWX`, `paperFRWPhi`, `paperFRWX1`..`3`, `paperFRWPhi1`..`3`, `paperFRWPsi`,
  `paperFRWD`, `paperFRWRhoDE`, `paperFRWPDE`.
* `PaperPreHorizFriedmann`, `PaperHorizFriedmann`, `paperFRW_X_sum`, `paperFRW_Phi_sum`,
  `paperHorizFriedmann_of_pre`, `paperPreHorizFriedmann_from_curvatures`.
* `paperHorizFriedmann_hubble_iff`, `paperHorizFriedmann_grLimit_of_vanishing`,
  `paperHorizFriedmann_grLimit`, `paperHorizFriedmann_dynamicalLambda`,
  `paper_isotropic_vertEq00_log`.

## Source correspondence

* `apssamp.tex` (Sec. 5.1, lines 514--575): pre-averaged and averaged Friedmann-like equations,
  Hubble dark-energy terms, GR/`Λ` reductions, and isotropic Eq. (546).

## Formalization Notes

* Eqs. (515)--(540) and (564)--(574) inherit the Section 2 and Section 5 preamble Ricci/scalar
  discrepancies; `paperPreHorizFriedmann_from_curvatures` uses `-cot θ δ_2 f` for the misprinted
  `-cot θ δ_3 f`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology

/-! ### Private Helpers -/

private lemma deriv_div_self {a : ℝ → ℝ} {t : ℝ} (ha2 : ContDiffAt ℝ 2 a t) (ha : a t ≠ 0) :
    deriv (fun s ↦ deriv a s / a s) t = deriv (deriv a) t / a t - (deriv a t / a t) ^ 2 := by
  rw [(ha2.differentiableAt_deriv_two.hasDerivAt.fun_div
    (ha2.differentiableAt (by norm_num)).hasDerivAt ha).deriv]; field_simp [ha]

private lemma exp_neg_mul_exp (r : ℝ) : Real.exp (-r) * Real.exp r = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma scale_einstein_diag {ef R B g ginv pr : ℝ} (hg : ginv * g = 1)
    (h : R - 2⁻¹ * (Real.exp (-ef) * B) * (Real.exp ef * g) = Real.exp ef * g * pr) :
    ginv * R - 2⁻¹ * B = Real.exp ef * pr := by
  have h1 : Real.exp (-ef) * Real.exp ef * (ginv * g) = 1 := by
    rw [exp_neg_mul_exp, hg, one_mul]
  linear_combination ginv * h + (2⁻¹ * B) * h1 + (Real.exp ef * pr) * hg

private lemma adaptedDeriv_const_zero
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (mu : Fin 4) (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    adaptedDeriv N (fun _ ↦ (0 : ℝ)) mu q = 0 := by
  simp [adaptedDeriv_def, horizPartial_apply, vertPartial_apply]

/-! ### Paper's Printed Generalized Friedmann-Like Equations (`apssamp.tex` lines 514--575) -/

section PaperFLRWFriedmann

section PaperFriedmannDefs
variable (a : ℝ → ℝ) (κ : ℝ)
  (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
  (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
  (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))

/-- Paper's stated coefficient `X` in `apssamp.tex` Eq. (521). -/
@[nolint defsWithUnderscore]
def paperFRWX : ℝ := ((3 + 4 * κ * a (p.1 0) ^ 2 * p.1 1 - 6 * κ * p.1 1 ^ 2 +
    3 * κ ^ 2 * p.1 1 ^ 4) / (1 - κ * p.1 1 ^ 2) ^ 2) *
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
  ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
  adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2 -
  adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
    (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 +
  3 * (deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p -
  ((2 - 7 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p -
  ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p

/-- Definitional formula for `paperFRWX`. -/
theorem paperFRW_X_def : paperFRWX a κ N f p = ((3 + 4 * κ * a (p.1 0) ^ 2 * p.1 1 -
    6 * κ * p.1 1 ^ 2 + 3 * κ ^ 2 * p.1 1 ^ 4) / (1 - κ * p.1 1 ^ 2) ^ 2) *
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
  ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
  adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2 -
  adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
    (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 +
  3 * (deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p -
  ((2 - 7 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p -
  ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 * a (p.1 0)) ^ 2) *
    adaptedDeriv N f 2 p := by rfl

/-- Paper's stated quadratic term `Φ` in `apssamp.tex` Eq. (522). -/
@[nolint defsWithUnderscore]
def paperFRWPhi : ℝ := adaptedDeriv N f 0 p ^ 2 +
  ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 +
  adaptedDeriv N f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2 +
  adaptedDeriv N f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2

/-- Definitional formula for `paperFRWPhi`. -/
theorem paperFRW_Phi_def : paperFRWPhi a κ N f p = adaptedDeriv N f 0 p ^ 2 +
    ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 +
    adaptedDeriv N f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2 +
    adaptedDeriv N f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 := by rfl

/-- Paper's stated spatial term `X_1` in `apssamp.tex` Eq. (523). -/
@[nolint defsWithUnderscore]
def paperFRWX1 : ℝ := (2 * κ * a (p.1 0) ^ 2 * p.1 1 / (1 - κ * p.1 1 ^ 2) ^ 2) *
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
  4 * ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
  adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2 +
  adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
    (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 +
  ((2 - 4 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
  ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p

/-- Definitional formula for `paperFRWX1`. -/
theorem paperFRW_X1_def : paperFRWX1 a κ N f p =
    (2 * κ * a (p.1 0) ^ 2 * p.1 1 / (1 - κ * p.1 1 ^ 2) ^ 2) *
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
    4 * ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) *
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2 +
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
      (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 +
    ((2 - 4 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
    ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p := by
  rfl

/-- Paper's stated spatial term `Φ_1` in `apssamp.tex` Eq. (524). -/
@[nolint defsWithUnderscore]
def paperFRWPhi1 : ℝ := 2 * adaptedDeriv N f 0 p ^ 2 +
  2 * ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 -
  adaptedDeriv N f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2 -
  adaptedDeriv N f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2

/-- Definitional formula for `paperFRWPhi1`. -/
theorem paperFRW_Phi1_def : paperFRWPhi1 a κ N f p = 2 * adaptedDeriv N f 0 p ^ 2 +
    2 * ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 -
    adaptedDeriv N f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2 -
    adaptedDeriv N f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 := by rfl

/-- Paper's stated spatial term `X_2` in `apssamp.tex` Eq. (525). -/
@[nolint defsWithUnderscore]
def paperFRWX2 : ℝ := (2 * κ * a (p.1 0) ^ 2 * p.1 1 / (1 - κ * p.1 1 ^ 2) ^ 2) *
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
  ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
  4 * (adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2) +
  adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
    (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 -
  ((1 - 2 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
  ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p

/-- Definitional formula for `paperFRWX2`. -/
theorem paperFRW_X2_def : paperFRWX2 a κ N f p =
    (2 * κ * a (p.1 0) ^ 2 * p.1 1 / (1 - κ * p.1 1 ^ 2) ^ 2) *
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
    ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
    4 * (adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2) +
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
      (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 -
    ((1 - 2 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
    ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p := by
  rfl

/-- Paper's stated spatial term `Φ_2` in `apssamp.tex` Eq. (526). -/
@[nolint defsWithUnderscore]
def paperFRWPhi2 : ℝ := 2 * adaptedDeriv N f 0 p ^ 2 -
  ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 +
  2 * (adaptedDeriv N f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2) -
  adaptedDeriv N f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2

/-- Definitional formula for `paperFRWPhi2`. -/
theorem paperFRW_Phi2_def : paperFRWPhi2 a κ N f p = 2 * adaptedDeriv N f 0 p ^ 2 -
    ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 +
    2 * (adaptedDeriv N f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2) -
    adaptedDeriv N f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 := by rfl

/-- Paper's stated spatial term `X_3` in `apssamp.tex` Eq. (527). -/
@[nolint defsWithUnderscore]
def paperFRWX3 : ℝ := (2 * κ * a (p.1 0) ^ 2 * p.1 1 / (1 - κ * p.1 1 ^ 2) ^ 2) *
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
  ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
  adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2 +
  4 * (adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
    (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) -
  ((1 - 2 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p -
  2 * ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p

/-- Definitional formula for `paperFRWX3`. -/
theorem paperFRW_X3_def : paperFRWX3 a κ N f p =
    (2 * κ * a (p.1 0) ^ 2 * p.1 1 / (1 - κ * p.1 1 ^ 2) ^ 2) *
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
    ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2 +
    4 * (adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
      (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) -
    ((1 - 2 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p -
    2 * ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 * a (p.1 0)) ^ 2) *
      adaptedDeriv N f 2 p := by rfl

/-- Paper's stated spatial term `Φ_3` in `apssamp.tex` Eq. (528). -/
@[nolint defsWithUnderscore]
def paperFRWPhi3 : ℝ := 2 * adaptedDeriv N f 0 p ^ 2 -
  ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 -
  adaptedDeriv N f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2 +
  2 * (adaptedDeriv N f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2)

/-- Definitional formula for `paperFRWPhi3`. -/
theorem paperFRW_Phi3_def : paperFRWPhi3 a κ N f p = 2 * adaptedDeriv N f 0 p ^ 2 -
    ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 -
    adaptedDeriv N f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2 +
    2 * (adaptedDeriv N f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) := by rfl

/-- Paper's stated averaged term `Ψ` in `apssamp.tex` Eq. (538). -/
@[nolint defsWithUnderscore]
def paperFRWPsi : ℝ := (κ * a (p.1 0) ^ 2 * p.1 1 / (1 - κ * p.1 1 ^ 2) ^ 2) *
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
  ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
  adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2 +
  adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2

/-- Definitional formula for `paperFRWPsi`. -/
theorem paperFRW_Psi_def : paperFRWPsi a κ N f p =
    (κ * a (p.1 0) ^ 2 * p.1 1 / (1 - κ * p.1 1 ^ 2) ^ 2) *
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
    ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2 +
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
      (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 := by rfl

/-- Paper's stated quadratic time-derivative term `𝔇 = (δ_0 f)²` in `apssamp.tex` Eq. (539). -/
@[nolint defsWithUnderscore]
def paperFRWD (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  adaptedDeriv N f 0 p ^ 2

/-- Definitional formula for `paperFRWD`. -/
theorem paperFRW_D_def
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWD N f p = adaptedDeriv N f 0 p ^ 2 := by rfl

/-- Paper's stated effective dark energy density `ρ_DE` in `apssamp.tex` Eq. (570). -/
@[nolint defsWithUnderscore]
def paperFRWRhoDE : ℝ := -(3 / 8 : ℝ) * paperFRWSTilde a κ f p -
  4⁻¹ * paperFRWX a κ N f p - 8⁻¹ * paperFRWPhi a κ N f p

/-- Definitional formula for `paperFRWRhoDE`. -/
theorem paperFRW_rhoDE_def : paperFRWRhoDE a κ N f p = -(3 / 8 : ℝ) * paperFRWSTilde a κ f p -
    4⁻¹ * paperFRWX a κ N f p - 8⁻¹ * paperFRWPhi a κ N f p := by rfl

/-- Paper's stated effective dark energy pressure `p_DE` in `apssamp.tex` Eq. (572). -/
@[nolint defsWithUnderscore]
def paperFRWPDE : ℝ := (3 / 8 : ℝ) * paperFRWSTilde a κ f p + 12⁻¹ * paperFRWX a κ N f p +
  24⁻¹ * paperFRWPhi a κ N f p - paperFRWPsi a κ N f p / 3 - 6⁻¹ * paperFRWD N f p

/-- Definitional formula for `paperFRWPDE`. -/
theorem paperFRW_pDE_def : paperFRWPDE a κ N f p = (3 / 8 : ℝ) * paperFRWSTilde a κ f p +
    12⁻¹ * paperFRWX a κ N f p + 24⁻¹ * paperFRWPhi a κ N f p -
    paperFRWPsi a κ N f p / 3 - 6⁻¹ * paperFRWD N f p := by rfl

/-- Paper's pre-averaged horizontal Friedmann-like system (Eqs. (515)--(517)). -/
@[nolint defsWithUnderscore]
def PaperPreHorizFriedmann (rho pr : ℝ) : Prop :=
  ((deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 + 8⁻¹ * paperFRWSTilde a κ f p +
    12⁻¹ * paperFRWX a κ N f p + 24⁻¹ * paperFRWPhi a κ N f p = rho / 3) ∧
  (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p - 12⁻¹ * paperFRWX1 a
    κ N f p - 24⁻¹ * paperFRWPhi1 a κ N f p = -(rho + 3 * Real.exp (f p) * pr) / 6) ∧
  (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p - 12⁻¹ * paperFRWX2 a
    κ N f p - 24⁻¹ * paperFRWPhi2 a κ N f p = -(rho + 3 * Real.exp (f p) * pr) / 6) ∧
  (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p - 12⁻¹ * paperFRWX3 a
    κ N f p - 24⁻¹ * paperFRWPhi3 a κ N f p = -(rho + 3 * Real.exp (f p) * pr) / 6)

/-- Definitional formula for `PaperPreHorizFriedmann`. -/
theorem paperPreHorizFriedmann_def (rho pr : ℝ) : PaperPreHorizFriedmann a κ N f p rho pr =
  (((deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 + 8⁻¹ * paperFRWSTilde a κ f p +
      12⁻¹ * paperFRWX a κ N f p + 24⁻¹ * paperFRWPhi a κ N f p = rho / 3) ∧
    (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p - 12⁻¹ * paperFRWX1 a
      κ N f p - 24⁻¹ * paperFRWPhi1 a κ N f p = -(rho + 3 * Real.exp (f p) * pr) / 6) ∧
    (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p - 12⁻¹ * paperFRWX2 a
      κ N f p - 24⁻¹ * paperFRWPhi2 a κ N f p = -(rho + 3 * Real.exp (f p) * pr) / 6) ∧
    (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p - 12⁻¹ * paperFRWX3 a
      κ N f p - 24⁻¹ * paperFRWPhi3 a κ N f p = -(rho + 3 * Real.exp (f p) * pr) / 6)) := by rfl

/-- Unfolding equivalence for `PaperPreHorizFriedmann`. -/
theorem paperPreHorizFriedmann_iff (rho pr : ℝ) :
  PaperPreHorizFriedmann a κ N f p rho pr ↔
    ((deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 + 8⁻¹ * paperFRWSTilde a κ f p +
      12⁻¹ * paperFRWX a κ N f p + 24⁻¹ * paperFRWPhi a κ N f p = rho / 3) ∧
    (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p - 12⁻¹ * paperFRWX1 a
      κ N f p - 24⁻¹ * paperFRWPhi1 a κ N f p = -(rho + 3 * Real.exp (f p) * pr) / 6) ∧
    (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p - 12⁻¹ * paperFRWX2 a
      κ N f p - 24⁻¹ * paperFRWPhi2 a κ N f p = -(rho + 3 * Real.exp (f p) * pr) / 6) ∧
    (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p - 12⁻¹ * paperFRWX3 a
      κ N f p - 24⁻¹ * paperFRWPhi3 a κ N f p = -(rho + 3 * Real.exp (f p) * pr) / 6) := by rfl

/-- Paper's averaged generalized horizontal Friedmann-like system (Eqs. (532)--(534)). -/
@[nolint defsWithUnderscore]
def PaperHorizFriedmann (rho pr : ℝ) : Prop :=
  ((deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 + 8⁻¹ * paperFRWSTilde a κ f p +
      12⁻¹ * paperFRWX a κ N f p + 24⁻¹ * paperFRWPhi a κ N f p = rho / 3) ∧
    (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p -
      6⁻¹ * paperFRWPsi a κ N f p - 12⁻¹ * paperFRWD N f p =
      -(rho + 3 * Real.exp (f p) * pr) / 6)

/-- Definitional formula for `PaperHorizFriedmann`. -/
theorem paperHorizFriedmann_def (rho pr : ℝ) : PaperHorizFriedmann a κ N f p rho pr =
    (((deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 + 8⁻¹ * paperFRWSTilde a κ f p +
        12⁻¹ * paperFRWX a κ N f p + 24⁻¹ * paperFRWPhi a κ N f p = rho / 3) ∧
      (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p -
        6⁻¹ * paperFRWPsi a κ N f p - 12⁻¹ * paperFRWD N f p =
        -(rho + 3 * Real.exp (f p) * pr) / 6)) := by rfl

/-- Unfolding equivalence for `PaperHorizFriedmann`. -/
theorem paperHorizFriedmann_iff (rho pr : ℝ) :
    PaperHorizFriedmann a κ N f p rho pr ↔
      ((deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 + 8⁻¹ * paperFRWSTilde a κ f p +
          12⁻¹ * paperFRWX a κ N f p + 24⁻¹ * paperFRWPhi a κ N f p = rho / 3) ∧
        (deriv (deriv a) (p.1 0) / a (p.1 0) + 8⁻¹ * paperFRWSTilde a κ f p -
          6⁻¹ * paperFRWPsi a κ N f p - 12⁻¹ * paperFRWD N f p =
          -(rho + 3 * Real.exp (f p) * pr) / 6) := by rfl
end PaperFriedmannDefs

section PaperFriedmannTheorems

/-- Sum identity `X_1 + X_2 + X_3 = 6 Ψ` linking Eqs. (523)--(527) to Eq. (538). -/
theorem paperFRW_X_sum (a : ℝ → ℝ) (κ : ℝ)
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWX1 a κ N f p + paperFRWX2 a κ N f p + paperFRWX3 a κ N f p =
      6 * paperFRWPsi a κ N f p := by
  rw [paperFRW_X1_def, paperFRW_X2_def, paperFRW_X3_def, paperFRW_Psi_def]; ring

/-- Sum identity `Φ_1 + Φ_2 + Φ_3 = 6 𝔇` linking Eqs. (524)--(528) to Eq. (539). -/
theorem paperFRW_Phi_sum (a : ℝ → ℝ) (κ : ℝ)
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWPhi1 a κ N f p + paperFRWPhi2 a κ N f p + paperFRWPhi3 a κ N f p =
      6 * paperFRWD N f p := by
  rw [paperFRW_Phi1_def, paperFRW_Phi2_def, paperFRW_Phi3_def, paperFRW_D_def]; ring

/-- Averaging the three spatial equations of `PaperPreHorizFriedmann` gives
`PaperHorizFriedmann`. -/
theorem paperHorizFriedmann_of_pre {a : ℝ → ℝ} {κ : ℝ}
    {N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr : ℝ}
    (hpre : PaperPreHorizFriedmann a κ N f p rho pr) :
    PaperHorizFriedmann a κ N f p rho pr := by
  rcases (paperPreHorizFriedmann_iff a κ N f p rho pr).mp hpre with ⟨h0, h1, h2, h3⟩
  exact ⟨h0, by linarith [paperFRW_X_sum a κ N f p, paperFRW_Phi_sum a κ N f p]⟩

/-- Derivation of `PaperPreHorizFriedmann` (Eqs. (515)--(528)) from `paperFRWR00..33` (with
corrected `-cot θ δ_2 f` in `L_{22}`) and `paperFRWR`, `paperFRWS` (Eqs. (457)--(497)). -/
theorem paperPreHorizFriedmann_from_curvatures {a : ℝ → ℝ} {κ : ℝ}
    {N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr : ℝ}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0)
    (h00 : paperFRWR00 a κ N f p -
      2⁻¹ * (paperFRWR a κ N f p + paperFRWS a κ f p) * (-Real.exp (f p)) = rho)
    (h11 : paperFRWR11 a κ N f p - 2⁻¹ * (paperFRWR a κ N f p + paperFRWS a κ f p) *
        (Real.exp (f p) * flrwCoordMatrix a κ p.1 1 1) =
      Real.exp (f p) * flrwCoordMatrix a κ p.1 1 1 * pr)
    (h22 : paperFRWR22 a κ N f p + 2⁻¹ * ((Real.cos (p.1 2) / Real.sin (p.1 2)) *
          (adaptedDeriv N f 3 p - adaptedDeriv N f 2 p)) -
        2⁻¹ * (paperFRWR a κ N f p + paperFRWS a κ f p) *
          (Real.exp (f p) * flrwCoordMatrix a κ p.1 2 2) =
      Real.exp (f p) * flrwCoordMatrix a κ p.1 2 2 * pr)
    (h33 : paperFRWR33 a κ N f p - 2⁻¹ * (paperFRWR a κ N f p + paperFRWS a κ f p) *
        (Real.exp (f p) * flrwCoordMatrix a κ p.1 3 3) =
      Real.exp (f p) * flrwCoordMatrix a κ p.1 3 3 * pr) :
    PaperPreHorizFriedmann a κ N f p rho pr := by
  have hX_eq : paperFRWX a κ N f p = 2 * paperFRWL00 a κ N f p + paperFRWL a κ N f p := by
    rw [paperFRW_X_def, paperFRW_L00_def, paperFRW_L_def]; field_simp [ha, hk, hr, hsin]; ring
  have hPhi_eq : paperFRWPhi a κ N f p = 2 * paperFRWM00 a κ N f p + paperFRWM a κ N f p := by
    rw [paperFRW_Phi_def, paperFRW_M00_def, paperFRW_M_def]; field_simp [ha, hk, hr, hsin]; ring
  rw [show paperFRWR a κ N f p + paperFRWS a κ f p = Real.exp (-f p) * (paperFRWK a κ p.1 +
      2⁻¹ * paperFRWL a κ N f p + 4⁻¹ * paperFRWM a κ N f p +
      (3 / 4 : ℝ) * paperFRWSTilde a κ f p) by rw [paperFRW_R_def, paperFRW_S_def]; ring,
    paperFRW_K_def] at h00 h11 h22 h33
  rw [paperFRW_R00_def, mul_div_assoc (-3 : ℝ)] at h00
  rw [paperFRW_R11_def, flrwCoordMatrix_one_one] at h11
  rw [paperFRW_R22_def, flrwCoordMatrix_two_two] at h22
  rw [paperFRW_R33_def, flrwCoordMatrix_three_three] at h33
  have h0_eq : (deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 +
      8⁻¹ * paperFRWSTilde a κ f p + 12⁻¹ * paperFRWX a κ N f p +
      24⁻¹ * paperFRWPhi a κ N f p = rho / 3 := by
    rw [hX_eq, hPhi_eq]
    linear_combination (h00 - 2⁻¹ * (6 * (deriv (deriv a) (p.1 0) / a (p.1 0) +
        (deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2) + 2⁻¹ * paperFRWL a κ N f p +
      4⁻¹ * paperFRWM a κ N f p + (3 / 4 : ℝ) * paperFRWSTilde a κ f p) *
      exp_neg_mul_exp (f p)) / 3
  have h11' := scale_einstein_diag (by field_simp [ha, hk] :
    ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * (a (p.1 0) ^ 2 / (1 - κ * p.1 1 ^ 2)) = 1) h11
  have h22' := scale_einstein_diag (by field_simp [ha, hr] :
    (1 / (p.1 1 * a (p.1 0)) ^ 2) * (p.1 1 * a (p.1 0)) ^ 2 = 1) h22
  have h33' := scale_einstein_diag (by field_simp [ha, hr, hsin] :
    (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) *
      (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 = 1) h33
  have hrhs_eq (X Y : ℝ) (hX : X = rho / 3) (hY : Y = Real.exp (f p) * pr) :
      -(rho + 3 * Real.exp (f p) * pr) / 6 = -(3 * X + 3 * Y) / 6 := by rw [hX, hY]; ring
  refine ⟨h0_eq, ?_, ?_, ?_⟩
  · rw [hrhs_eq _ _ h0_eq h11', hX_eq, hPhi_eq, paperFRW_X1_def, paperFRW_Phi1_def,
      paperFRW_L00_def, paperFRW_L_def, paperFRW_L11_def, paperFRW_M00_def, paperFRW_M_def,
      paperFRW_M11_def]; field_simp [ha, hk, hr, hsin]; ring
  · rw [hrhs_eq _ _ h0_eq h22', hX_eq, hPhi_eq, paperFRW_X2_def, paperFRW_Phi2_def,
      paperFRW_L00_def, paperFRW_L_def, paperFRW_L22_def, paperFRW_M00_def, paperFRW_M_def,
      paperFRW_M22_def]; field_simp [ha, hr, hsin]; ring
  · rw [hrhs_eq _ _ h0_eq h33', hX_eq, hPhi_eq, paperFRW_X3_def, paperFRW_Phi3_def,
      paperFRW_L00_def, paperFRW_L_def, paperFRW_L33_def, paperFRW_M00_def, paperFRW_M_def,
      paperFRW_M33_def]; field_simp [ha, hr, hsin]; ring

/-- Equivalence between `PaperHorizFriedmann` and the Hubble parameter form
`3 H² + 3 κ / a² = ρ + ρ_DE`, `2 Ḣ + 3 H² + κ / a² = -(e^f p + p_DE)` (Eqs. (564)--(566)). -/
theorem paperHorizFriedmann_hubble_iff {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr : ℝ}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) :
    PaperHorizFriedmann a κ N f p rho pr ↔
      (3 * (deriv a (p.1 0) / a (p.1 0)) ^ 2 + 3 * κ / a (p.1 0) ^ 2 =
          rho + paperFRWRhoDE a κ N f p) ∧
        (2 * deriv (fun t ↦ deriv a t / a t) (p.1 0) +
            3 * (deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 =
          -(Real.exp (f p) * pr + paperFRWPDE a κ N f p)) := by
  rw [paperHorizFriedmann_iff, paperFRW_rhoDE_def, paperFRW_pDE_def,
    deriv_div_self ha2 ha, mul_div_assoc 3 κ _]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- General-relativity limit of `PaperHorizFriedmann` when `X, Φ, S̃, Ψ, 𝔇` and `f(p)` vanish. -/
theorem paperHorizFriedmann_grLimit_of_vanishing {a : ℝ → ℝ} {κ : ℝ}
    {N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr : ℝ}
    (hX : paperFRWX a κ N f p = 0) (hPhi : paperFRWPhi a κ N f p = 0)
    (hS : paperFRWSTilde a κ f p = 0) (hPsi : paperFRWPsi a κ N f p = 0)
    (hD : paperFRWD N f p = 0) (hf0 : f p = 0) :
    PaperHorizFriedmann a κ N f p rho pr ↔
      ((deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 = rho / 3) ∧
        (deriv (deriv a) (p.1 0) / a (p.1 0) = -(rho + 3 * pr) / 6) := by
  rw [paperHorizFriedmann_iff, hX, hPhi, hS, hPsi, hD, hf0, Real.exp_zero]; norm_num

/-- General-relativity limit of `PaperHorizFriedmann` for vanishing conformal factor `f = 0`. -/
theorem paperHorizFriedmann_grLimit (a : ℝ → ℝ) (κ : ℝ)
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (rho pr : ℝ) :
    PaperHorizFriedmann a κ N (fun _ ↦ 0) p rho pr ↔
      ((deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 = rho / 3) ∧
        (deriv (deriv a) (p.1 0) / a (p.1 0) = -(rho + 3 * pr) / 6) := by
  have had2 (mu : Fin 4) : adaptedDeriv N
      (fun q ↦ adaptedDeriv N (fun _ ↦ (0 : ℝ)) mu q) mu p = 0 := by
    rw [show (fun q ↦ adaptedDeriv N (fun _ ↦ (0 : ℝ)) mu q) = fun _ ↦ 0 from
      funext (adaptedDeriv_const_zero N mu)]; exact adaptedDeriv_const_zero N mu p
  refine paperHorizFriedmann_grLimit_of_vanishing ?_ ?_ ?_ ?_ ?_ rfl
  · rw [paperFRW_X_def]; simp [adaptedDeriv_const_zero]
  · simp [paperFRW_Phi_def, adaptedDeriv_const_zero]
  · simp [paperFRW_STilde_def]
  · simp [paperFRW_Psi_def, had2]
  · simp [paperFRW_D_def, adaptedDeriv_const_zero]

/-- Dynamical `Λ` reduction (`apssamp.tex` l. 541): when `X = Φ = Ψ = 𝔇 = 0` and
`S̃ = -(8/3) Λ`, `PaperHorizFriedmann` reduces to Friedmann with `Λ` and `S = -2 e^{-f} Λ`. -/
theorem paperHorizFriedmann_dynamicalLambda {a : ℝ → ℝ} {κ : ℝ}
    {N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr Λ : ℝ}
    (hX : paperFRWX a κ N f p = 0) (hPhi : paperFRWPhi a κ N f p = 0)
    (hPsi : paperFRWPsi a κ N f p = 0) (hD : paperFRWD N f p = 0)
    (hS : paperFRWSTilde a κ f p = -(8 / 3 : ℝ) * Λ) :
    (PaperHorizFriedmann a κ N f p rho pr ↔
      ((deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 - Λ / 3 = rho / 3) ∧
        (deriv (deriv a) (p.1 0) / a (p.1 0) - Λ / 3 =
          -(rho + 3 * Real.exp (f p) * pr) / 6)) ∧
      paperFRWS a κ f p = -2 * Real.exp (-f p) * Λ := by
  refine ⟨?_, by rw [paperFRW_S_def, hS]; ring⟩
  rw [paperHorizFriedmann_iff, hX, hPhi, hPsi, hD, hS]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Logarithmic Eq. (546): from `ρ - 5 φ = 3 e^f (p + ψ)` and `p + ψ ≠ 0`, one obtains
`0 < (ρ - 5 φ) / (3 (p + ψ))` and `f = ln ((ρ - 5 φ) / (3 (p + ψ)))`. -/
theorem paper_isotropic_vertEq00_log
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr phi ps : ℝ}
    (h : rho - 5 * phi = 3 * Real.exp (f p) * (pr + ps)) (hne : pr + ps ≠ 0) :
    0 < (rho - 5 * phi) / (3 * (pr + ps)) ∧
      f p = Real.log ((rho - 5 * phi) / (3 * (pr + ps))) := by
  have hdiv : (rho - 5 * phi) / (3 * (pr + ps)) = Real.exp (f p) := by field_simp [hne]; linarith
  rw [hdiv, Real.log_exp]; exact ⟨Real.exp_pos (f p), rfl⟩

end PaperFriedmannTheorems

end PaperFLRWFriedmann

end Papers.arxiv_2308_13308
