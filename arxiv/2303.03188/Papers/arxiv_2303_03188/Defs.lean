module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. S. Fa, C. -L. Ho, Y. B. Matos, M. G. E
   da Luz, "Asymmetric space-dependent systems: Partial stabilization through the addition of
   noise and exact solutions for the corresponding nonlinear Langevin equations",
   arXiv:2303.03188 (v2), https://arxiv.org/abs/2303.03188. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymmetric Space-Dependent Nonlinear Langevin & Fokker-Planck Models: Core Definitions

Core definitions and elementary calculus API for K. S. Fa, C.-L. Ho, Y. B. Matos, and
M. G. E. da Luz, *"Asymmetric space-dependent systems: Partial stabilization through the
addition of noise and exact solutions for the corresponding nonlinear Langevin equations"*,
`arXiv:2303.03188v2`.

## Main declarations

- `signReal`: real-valued sign function taking values `1`, `-1`, `0`.
- `detDrift`: deterministic drift field (Eq. `eq1-det`).
- `stratonovichDrift`, `diffusionCoeff`, `fokkerPlanckRhs`: Stratonovich Fokker-Planck
  operator (Eq. `eq2x`).
- `reducedFokkerPlanckRhs`: transformed Fokker-Planck operator in `x̄ = G(x)` (Eq. `eq2z`).
- `similarityLhs`, `similarityProfile`, `similarityPdf`, `similarityNormConst`,
  `generalizedMomentFormula`: similarity ODE, profile, PDF, normalization constant, and
  generalized `n`-moment for `μ ≠ 2` (Eqs. `eq3`, `Phi`, `eq1D3`, `eqCN2`, `eq1D4`).
- `muTwoH`, `muTwoPdf`: transformed diffusion `H(x)` and shifted-Gaussian PDF for `μ = 2`
  (Eqs. `eqSol2a`, `eqSol2c`).
- `qualitativeF`, `qualitativeG`: noise-factorized Langevin decomposition (Eq. `eq:teste`).
- `unitDiffusionPdf`, `symmetricUnitPdf`, `prescriptionPdf`, `prescriptionMoment`:
  `D(x) = 1` specialization and `λ`-prescription comparison PDFs (Eqs. `eqPDF2`–`eqPDF5`).
- `sakanoueH`, `sakanoueD`, `sakanoueG`, `sakanoueXStar`, `sakanouePdf`: generalized logistic
  growth model functions and PDF for `μ = 2` (Eqs. `eqMod2a`–`eqAp25`).
- `implicitSolPos`, `implicitSolNeg`: implicit analytic solutions on `I^{(+)}` and `I^{(-)}`
  (Appendix A).

## Source correspondence

Corresponds to `Langevin_KHML_v2.tex` (Sections 2–4 and Appendix A).
-/

namespace Papers.arxiv_2303_03188

public section

/-- Real-valued sign function returning `1` for `x > 0`, `-1` for `x < 0`, and `0` at `0`. -/
noncomputable def signReal (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

lemma signReal_def (x : ℝ) :
    signReal x = if 0 < x then 1 else if x < 0 then -1 else 0 := by
  unfold signReal; rfl

@[simp]
lemma signReal_of_pos {x : ℝ} (hx : 0 < x) : signReal x = 1 := by
  simp [signReal, hx]

@[simp]
lemma signReal_of_neg {x : ℝ} (hx : x < 0) : signReal x = -1 := by
  have hnot : ¬ (0 < x) := not_lt.mpr hx.le
  simp [signReal, hnot, hx]

@[simp]
lemma signReal_zero : signReal 0 = 0 := by
  simp [signReal]

lemma signReal_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : (signReal x) ^ 2 = 1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [hneg]
  · exact absurd rfl hx
  · simp [hpos]

lemma signReal_mul_abs (x : ℝ) : signReal x * |x| = x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [hneg, abs_of_neg hneg]
  · simp
  · simp [hpos, abs_of_pos hpos]

lemma abs_mul_signReal (x : ℝ) : |x| * signReal x = x := by
  rw [mul_comm, signReal_mul_abs]

lemma hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ |y|) (signReal x) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [signReal_of_neg hneg]
    exact (hasDerivAt_neg x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun y hy ↦ abs_of_neg hy)
  · exact absurd rfl hx
  · rw [signReal_of_pos hpos]
    exact (hasDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun y hy ↦ abs_of_pos hy)

lemma hasDerivAt_abs_rpow_of_ne_zero (p : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * |x| ^ (p - 1) * signReal x) x := by
  have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hcomp := (Real.hasDerivAt_rpow_const (p := p) (Or.inl habs)).comp x
    (hasDerivAt_abs_of_ne_zero hx)
  exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq rfl)

lemma deriv_abs_rpow_of_ne_zero (p : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (fun y : ℝ ↦ |y| ^ p) x = p * |x| ^ (p - 1) * signReal x :=
  (hasDerivAt_abs_rpow_of_ne_zero p hx).deriv

/-- Right-hand side of the deterministic ODE (Eq. `eq1-det`). -/
noncomputable def detDrift (a b μ : ℝ) (D G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a - b * μ * (signReal (G x) / 2)) * |G x| ^ (μ - 1) * D x

@[simp]
lemma detDrift_apply (a b μ : ℝ) (D G : ℝ → ℝ) (x : ℝ) :
    detDrift a b μ D G x = (a - b * μ * (signReal (G x) / 2)) * |G x| ^ (μ - 1) * D x := by
  unfold detDrift; rfl

/-- Stratonovich drift coefficient inside the Fokker-Planck equation (Eq. `eq2x`). -/
noncomputable def stratonovichDrift (a b μ : ℝ) (D G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a * |G x| ^ (μ - 1) + b * |G x| ^ μ * deriv D x) * D x

@[simp]
lemma stratonovichDrift_apply (a b μ : ℝ) (D G : ℝ → ℝ) (x : ℝ) :
    stratonovichDrift a b μ D G x =
      (a * |G x| ^ (μ - 1) + b * |G x| ^ μ * deriv D x) * D x := by
  unfold stratonovichDrift; rfl

/-- Diffusion coefficient inside the Fokker-Planck equation (Eq. `eq2x`). -/
noncomputable def diffusionCoeff (b μ : ℝ) (D G : ℝ → ℝ) (x : ℝ) : ℝ :=
  b * |G x| ^ μ * (D x) ^ 2

@[simp]
lemma diffusionCoeff_apply (b μ : ℝ) (D G : ℝ → ℝ) (x : ℝ) :
    diffusionCoeff b μ D G x = b * |G x| ^ μ * (D x) ^ 2 := by
  unfold diffusionCoeff; rfl

/-- Spatial operator on the right-hand side of the Fokker-Planck PDE (Eq. `eq2x`). -/
noncomputable def fokkerPlanckRhs (a b μ : ℝ) (D G : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -deriv (fun y ↦ stratonovichDrift a b μ D G y * ρ y t) x +
    deriv (deriv (fun y ↦ diffusionCoeff b μ D G y * ρ y t)) x

@[simp]
lemma fokkerPlanckRhs_apply (a b μ : ℝ) (D G : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (x t : ℝ) :
    fokkerPlanckRhs a b μ D G ρ x t =
      -deriv (fun y ↦ stratonovichDrift a b μ D G y * ρ y t) x +
        deriv (deriv (fun y ↦ diffusionCoeff b μ D G y * ρ y t)) x := by
  unfold fokkerPlanckRhs; rfl

/-- Reduced Fokker-Planck spatial operator in coordinates `x̄ = G(x)` (Eq. `eq2z`). -/
noncomputable def reducedFokkerPlanckRhs (a b μ : ℝ) (ρBar : ℝ → ℝ → ℝ) (xBar t : ℝ) : ℝ :=
  -a * deriv (fun y ↦ |y| ^ (μ - 1) * ρBar y t) xBar +
    b * deriv (deriv (fun y ↦ |y| ^ μ * ρBar y t)) xBar

@[simp]
lemma reducedFokkerPlanckRhs_apply (a b μ : ℝ) (ρBar : ℝ → ℝ → ℝ) (xBar t : ℝ) :
    reducedFokkerPlanckRhs a b μ ρBar xBar t =
      -a * deriv (fun y ↦ |y| ^ (μ - 1) * ρBar y t) xBar +
        b * deriv (deriv (fun y ↦ |y| ^ μ * ρBar y t)) xBar := by
  unfold reducedFokkerPlanckRhs; rfl

/-- Left-hand side of the similarity ordinary differential equation (Eq. `eq3`). -/
noncomputable def similarityLhs (a b μ : ℝ) (Φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  b * deriv (fun y ↦ |y| ^ μ * Φ y) z + (z / (2 - μ) - a * |z| ^ (μ - 1)) * Φ z

@[simp]
lemma similarityLhs_apply (a b μ : ℝ) (Φ : ℝ → ℝ) (z : ℝ) :
    similarityLhs a b μ Φ z =
      b * deriv (fun y ↦ |y| ^ μ * Φ y) z + (z / (2 - μ) - a * |z| ^ (μ - 1)) * Φ z := by
  unfold similarityLhs; rfl

/-- Similarity profile `Φ(z)` for `μ ≠ 2` (Eq. `Phi`). -/
noncomputable def similarityProfile (a b μ C z : ℝ) : ℝ :=
  C * (|z| ^ (a / b * signReal z - μ) / b) * Real.exp (-|z| ^ (2 - μ) / (b * (2 - μ) ^ 2))

@[simp]
lemma similarityProfile_apply (a b μ C z : ℝ) :
    similarityProfile a b μ C z =
      C * (|z| ^ (a / b * signReal z - μ) / b) *
        Real.exp (-|z| ^ (2 - μ) / (b * (2 - μ) ^ 2)) := by
  unfold similarityProfile; rfl

/-- Exact probability density function `ρ(x, t)` for `μ ≠ 2` (Eq. `eq1D3`). -/
noncomputable def similarityPdf (a b μ C : ℝ) (D G : ℝ → ℝ) (x t : ℝ) : ℝ :=
  C * (|G x| ^ (a / b * signReal (G x) - μ) /
    (b * D x * t ^ ((1 - μ + a / b * signReal (G x)) / (2 - μ)))) *
    Real.exp (-|G x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t))

@[simp]
lemma similarityPdf_apply (a b μ C : ℝ) (D G : ℝ → ℝ) (x t : ℝ) :
    similarityPdf a b μ C D G x t =
      C * (|G x| ^ (a / b * signReal (G x) - μ) /
        (b * D x * t ^ ((1 - μ + a / b * signReal (G x)) / (2 - μ)))) *
        Real.exp (-|G x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t)) := by
  unfold similarityPdf; rfl

/-- Normalization constant `C` for `μ ≠ 2` (Eq. `eqCN2`). -/
noncomputable def similarityNormConst (a b μ : ℝ) : ℝ :=
  (b * (2 - μ) ^ 2) ^ ((1 : ℝ) / (2 - μ)) /
    (|2 - μ| *
      ((b * (2 - μ) ^ 2) ^ (-a / (b * (2 - μ))) * Real.Gamma ((1 - μ - a / b) / (2 - μ)) +
        (b * (2 - μ) ^ 2) ^ (a / (b * (2 - μ))) * Real.Gamma ((1 - μ + a / b) / (2 - μ))))

lemma similarityNormConst_def (a b μ : ℝ) :
    similarityNormConst a b μ =
      (b * (2 - μ) ^ 2) ^ ((1 : ℝ) / (2 - μ)) /
        (|2 - μ| *
          ((b * (2 - μ) ^ 2) ^ (-a / (b * (2 - μ))) * Real.Gamma ((1 - μ - a / b) / (2 - μ)) +
            (b * (2 - μ) ^ 2) ^ (a / (b * (2 - μ))) *
              Real.Gamma ((1 - μ + a / b) / (2 - μ)))) := by
  unfold similarityNormConst; rfl

/-- Closed-form generalized `n`-moment `⟨G^n(x)⟩` for `μ ≠ 2` (Eq. `eq1D4`). -/
noncomputable def generalizedMomentFormula (a b μ C t : ℝ) (n : ℕ) : ℝ :=
  C * |2 - μ| * (b * (2 - μ) ^ 2) ^ (((n : ℝ) - 1 - a / b) / (2 - μ)) *
    t ^ ((n : ℝ) / (2 - μ)) *
    ((-1 : ℝ) ^ n * Real.Gamma (((n : ℝ) + 1 - μ - a / b) / (2 - μ)) +
      (b * (2 - μ) ^ 2) ^ (2 * (a / b) / (2 - μ)) *
        Real.Gamma (((n : ℝ) + 1 - μ + a / b) / (2 - μ)))

lemma generalizedMomentFormula_def (a b μ C t : ℝ) (n : ℕ) :
    generalizedMomentFormula a b μ C t n =
      C * |2 - μ| * (b * (2 - μ) ^ 2) ^ (((n : ℝ) - 1 - a / b) / (2 - μ)) *
        t ^ ((n : ℝ) / (2 - μ)) *
        ((-1 : ℝ) ^ n * Real.Gamma (((n : ℝ) + 1 - μ - a / b) / (2 - μ)) +
          (b * (2 - μ) ^ 2) ^ (2 * (a / b) / (2 - μ)) *
            Real.Gamma (((n : ℝ) + 1 - μ + a / b) / (2 - μ))) := by
  unfold generalizedMomentFormula; rfl

/-- Auxiliary function `H(x) = |G(x)| D(x)` in the `μ = 2` analysis (Eq. `eqSol2a`). -/
noncomputable def muTwoH (D G : ℝ → ℝ) (x : ℝ) : ℝ :=
  |G x| * D x

@[simp]
lemma muTwoH_apply (D G : ℝ → ℝ) (x : ℝ) : muTwoH D G x = |G x| * D x := by
  unfold muTwoH; rfl

/-- Exact probability density function `ρ(x, t)` for `μ = 2` (Eq. `eqSol2c`). -/
noncomputable def muTwoPdf (a b C x0Star : ℝ) (D G xStar : ℝ → ℝ) (x t : ℝ) : ℝ :=
  C / (Real.sqrt (4 * Real.pi * b * t) * muTwoH D G x) *
    Real.exp (-(xStar x - x0Star - (a - b * signReal (G x)) * t) ^ 2 / (4 * b * t))

@[simp]
lemma muTwoPdf_apply (a b C x0Star : ℝ) (D G xStar : ℝ → ℝ) (x t : ℝ) :
    muTwoPdf a b C x0Star D G xStar x t =
      C / (Real.sqrt (4 * Real.pi * b * t) * muTwoH D G x) *
        Real.exp (-(xStar x - x0Star - (a - b * signReal (G x)) * t) ^ 2 / (4 * b * t)) := by
  unfold muTwoPdf; rfl

/-- Multiplicative amplitude `ℱ(x) = b |G(x)|^{μ/2} D(x)` (Eq. `eq:teste`). -/
noncomputable def qualitativeF (b μ : ℝ) (D G : ℝ → ℝ) (x : ℝ) : ℝ :=
  b * |G x| ^ (μ / 2) * D x

@[simp]
lemma qualitativeF_apply (b μ : ℝ) (D G : ℝ → ℝ) (x : ℝ) :
    qualitativeF b μ D G x = b * |G x| ^ (μ / 2) * D x := by
  unfold qualitativeF; rfl

/-- Effective drift ratio `𝒢(x) = (a/b - (μ/2) sign(G(x))) |G(x)|^{μ/2 - 1}` (Eq. `eq:teste`). -/
noncomputable def qualitativeG (a b μ : ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a / b - μ / 2 * signReal (G x)) * |G x| ^ (μ / 2 - 1)

@[simp]
lemma qualitativeG_apply (a b μ : ℝ) (G : ℝ → ℝ) (x : ℝ) :
    qualitativeG a b μ G x = (a / b - μ / 2 * signReal (G x)) * |G x| ^ (μ / 2 - 1) := by
  unfold qualitativeG; rfl

/-- Exact PDF for `D(x) = 1`, `G(x) = x`, and `μ ≠ 2` (Eq. `eqPDF2`). -/
noncomputable def unitDiffusionPdf (a b μ C x t : ℝ) : ℝ :=
  C * (|x| ^ (a / b * signReal x - μ) /
    (b * t ^ ((1 - μ + a / b * signReal x) / (2 - μ)))) *
    Real.exp (-|x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t))

@[simp]
lemma unitDiffusionPdf_apply (a b μ C x t : ℝ) :
    unitDiffusionPdf a b μ C x t =
      C * (|x| ^ (a / b * signReal x - μ) /
        (b * t ^ ((1 - μ + a / b * signReal x) / (2 - μ)))) *
        Real.exp (-|x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t)) := by
  unfold unitDiffusionPdf; rfl

/-- Symmetric PDF for `D(x) = 1`, `G(x) = x`, `a = 0`, and `μ ≠ 2` (Eq. `eqPDF3`). -/
noncomputable def symmetricUnitPdf (b μ x t : ℝ) : ℝ :=
  ((b * (2 - μ) ^ 2) ^ ((1 : ℝ) / (2 - μ)) * |x| ^ (-μ)) /
    (2 * b * |2 - μ| * Real.Gamma ((1 - μ) / (2 - μ)) * t ^ ((1 - μ) / (2 - μ))) *
    Real.exp (-|x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t))

@[simp]
lemma symmetricUnitPdf_apply (b μ x t : ℝ) :
    symmetricUnitPdf b μ x t =
      ((b * (2 - μ) ^ 2) ^ ((1 : ℝ) / (2 - μ)) * |x| ^ (-μ)) /
        (2 * b * |2 - μ| * Real.Gamma ((1 - μ) / (2 - μ)) * t ^ ((1 - μ) / (2 - μ))) *
        Real.exp (-|x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t)) := by
  unfold symmetricUnitPdf; rfl

/-- Drift-free PDF in the `λ`-stochastic calculus prescription (Eq. `eqPDF4`). -/
noncomputable def prescriptionPdf (b μ lam x t : ℝ) : ℝ :=
  |x| ^ (-(1 - lam) * μ) /
    (2 * |2 - μ| ^ (-(1 - 2 * lam) * μ / (2 - μ)) *
      Real.Gamma ((1 - (1 - lam) * μ) / (2 - μ)) *
      (b * t) ^ ((1 - (1 - lam) * μ) / (2 - μ))) *
    Real.exp (-|x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t))

@[simp]
lemma prescriptionPdf_apply (b μ lam x t : ℝ) :
    prescriptionPdf b μ lam x t =
      |x| ^ (-(1 - lam) * μ) /
        (2 * |2 - μ| ^ (-(1 - 2 * lam) * μ / (2 - μ)) *
          Real.Gamma ((1 - (1 - lam) * μ) / (2 - μ)) *
          (b * t) ^ ((1 - (1 - lam) * μ) / (2 - μ))) *
        Real.exp (-|x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t)) := by
  unfold prescriptionPdf; rfl

/-- Even `n`-moment for the `λ`-prescription PDF (Eq. `eqPDF5`). -/
noncomputable def prescriptionMoment (b μ lam t : ℝ) (n : ℕ) : ℝ :=
  (b * (2 - μ) ^ 2) ^ ((n : ℝ) / (2 - μ)) *
    Real.Gamma (((n : ℝ) + 1 - (1 - lam) * μ) / (2 - μ)) *
    t ^ ((n : ℝ) / (2 - μ)) /
    Real.Gamma ((1 - (1 - lam) * μ) / (2 - μ))

lemma prescriptionMoment_def (b μ lam t : ℝ) (n : ℕ) :
    prescriptionMoment b μ lam t n =
      (b * (2 - μ) ^ 2) ^ ((n : ℝ) / (2 - μ)) *
        Real.Gamma (((n : ℝ) + 1 - (1 - lam) * μ) / (2 - μ)) *
        t ^ ((n : ℝ) / (2 - μ)) /
        Real.Gamma ((1 - (1 - lam) * μ) / (2 - μ)) := by
  unfold prescriptionMoment; rfl

/-- Generalized logistic / Sakanoue `H(x)` function (Eq. `eqMod2a`). -/
noncomputable def sakanoueH (K α β x : ℝ) : ℝ :=
  (K ^ α - x ^ α) * x / (β * K ^ α - (β - α) * x ^ α)

@[simp]
lemma sakanoueH_apply (K α β x : ℝ) :
    sakanoueH K α β x = (K ^ α - x ^ α) * x / (β * K ^ α - (β - α) * x ^ α) := by
  unfold sakanoueH; rfl

/-- Generalized logistic / Sakanoue diffusion `D(x)` (Eq. `eqAp24`). -/
noncomputable def sakanoueD (K α β x : ℝ) : ℝ :=
  K ^ β / K ^ α * ((K ^ α - x ^ α) ^ 2 * x ^ (1 - β) / (β * K ^ α - (β - α) * x ^ α))

@[simp]
lemma sakanoueD_apply (K α β x : ℝ) :
    sakanoueD K α β x =
      K ^ β / K ^ α * ((K ^ α - x ^ α) ^ 2 * x ^ (1 - β) / (β * K ^ α - (β - α) * x ^ α)) := by
  unfold sakanoueD; rfl

/-- Generalized logistic / Sakanoue primitive `G(x)` (Eq. `eqAp24`). -/
noncomputable def sakanoueG (K α β x : ℝ) : ℝ :=
  (x / K) ^ β / (1 - (x / K) ^ α)

@[simp]
lemma sakanoueG_apply (K α β x : ℝ) :
    sakanoueG K α β x = (x / K) ^ β / (1 - (x / K) ^ α) := by
  unfold sakanoueG; rfl

/-- Transformed coordinate `x^*(x)` in the Sakanoue population growth model (Eq. `eqAp21`). -/
noncomputable def sakanoueXStar (K α β x : ℝ) : ℝ :=
  Real.log ((x / K) ^ β / (1 - (x / K) ^ α))

@[simp]
lemma sakanoueXStar_apply (K α β x : ℝ) :
    sakanoueXStar K α β x = Real.log ((x / K) ^ β / (1 - (x / K) ^ α)) := by
  unfold sakanoueXStar; rfl

/-- Normalized PDF for the Sakanoue population growth model on `(0, K)` (Eq. `eqAp25`). -/
noncomputable def sakanouePdf (a b K α β x0Star x t : ℝ) : ℝ :=
  1 / (Real.sqrt (4 * Real.pi * b * t) * sakanoueH K α β x) *
    Real.exp (-(sakanoueXStar K α β x - x0Star - (a - b) * t) ^ 2 / (4 * b * t))

@[simp]
lemma sakanouePdf_apply (a b K α β x0Star x t : ℝ) :
    sakanouePdf a b K α β x0Star x t =
      1 / (Real.sqrt (4 * Real.pi * b * t) * sakanoueH K α β x) *
        Real.exp (-(sakanoueXStar K α β x - x0Star - (a - b) * t) ^ 2 / (4 * b * t)) := by
  unfold sakanouePdf; rfl

/-- Implicit analytic trajectory on `I^{(+)}` (`G(x) > 0`) (Appendix A, Eq. `1302–1309`). -/
noncomputable def implicitSolPos (a b μ G0 t0 : ℝ) (GInv : ℝ → ℝ) (t : ℝ) : ℝ :=
  let c := a - b * μ / 2
  if μ = 2 then
    GInv (G0 * Real.exp (c * (t - t0)))
  else
    GInv ((c * (2 - μ) * (t - t0) + G0 ^ (2 - μ)) ^ ((1 : ℝ) / (2 - μ)))

lemma implicitSolPos_of_ne_two (a b μ G0 t0 : ℝ) (GInv : ℝ → ℝ) (t : ℝ) (hμ : μ ≠ 2) :
    implicitSolPos a b μ G0 t0 GInv t =
      GInv (((a - b * μ / 2) * (2 - μ) * (t - t0) + G0 ^ (2 - μ)) ^ ((1 : ℝ) / (2 - μ))) := by
  simp [implicitSolPos, hμ]

lemma implicitSolPos_of_eq_two (a b G0 t0 : ℝ) (GInv : ℝ → ℝ) (t : ℝ) :
    implicitSolPos a b 2 G0 t0 GInv t = GInv (G0 * Real.exp ((a - b) * (t - t0))) := by
  have h : a - b * (2 : ℝ) / 2 = a - b := by ring
  simp only [implicitSolPos, ↓reduceIte]
  rw [h]

/-- Implicit analytic trajectory on `I^{(-)}` (`G(x) < 0`) (Appendix A, Eq. `1326–1333`). -/
noncomputable def implicitSolNeg (a b μ G0 t0 : ℝ) (GInv : ℝ → ℝ) (t : ℝ) : ℝ :=
  let d := a + b * μ / 2
  if μ = 2 then
    GInv (G0 * Real.exp (-d * (t - t0)))
  else
    GInv (-((d * (μ - 2) * (t - t0) + (-G0) ^ (2 - μ)) ^ ((1 : ℝ) / (2 - μ))))

lemma implicitSolNeg_of_ne_two (a b μ G0 t0 : ℝ) (GInv : ℝ → ℝ) (t : ℝ) (hμ : μ ≠ 2) :
    implicitSolNeg a b μ G0 t0 GInv t =
      GInv (-(((a + b * μ / 2) * (μ - 2) * (t - t0) + (-G0) ^ (2 - μ)) ^
        ((1 : ℝ) / (2 - μ)))) := by
  simp [implicitSolNeg, hμ]

lemma implicitSolNeg_of_eq_two (a b G0 t0 : ℝ) (GInv : ℝ → ℝ) (t : ℝ) :
    implicitSolNeg a b 2 G0 t0 GInv t = GInv (G0 * Real.exp (-(a + b) * (t - t0))) := by
  have h : -(a + b * (2 : ℝ) / 2) = -(a + b) := by ring
  simp only [implicitSolNeg, ↓reduceIte]
  rw [h]

end

end Papers.arxiv_2303_03188
