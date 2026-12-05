module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Coeurjolly, Ismaïla Ba, and
   Achmad Choiruddin, "Regularization techniques for inhomogeneous (spatial) point processes
   intensity and conditional intensity estimation", arXiv:2305.13470 (v1, 2023-05-22),
   https://arxiv.org/abs/2305.13470v1. Original paper copyright (c) 2023 Jean-François Coeurjolly,
   Ismaïla Ba, and Achmad Choiruddin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_13470.RegularizedCalculus
public import Papers.arxiv_2305_13470.SpatialPointProcesses

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Low-Dimensional Inference: Log-(Pseudo)Likelihoods, Score Unbiasedness, and Berman–Turner

This module formalizes Section 3 of Coeurjolly, Ba, and Choiruddin (2023):

1. **Eroded observation domains** (`erodedDomain`):
   $D \ominus R = \{u : \bar{B}(u, R) \subseteq D\}$ with inclusion, boundedness, and closedness
   properties.
2. **Poisson log-likelihood and log-pseudolikelihood** (`\label{sec:est}`, `\eqref{eq:lrho}`,
   `\eqref{eq:llambda}`): `poissonLogLik`, `pseudoLogLik`, score vectors `poissonScore` and
   `pseudoScore`, Hessian matrices `poissonHessian`, `pseudoHessianSample`, and `pseudoHessianMean`,
   global concavity, Fréchet and coordinate derivatives, quadratic-form positive semidefiniteness,
   and score unbiasedness (`integral_poissonScore_coord_eq_zero`,
   `integral_pseudoScore_coord_eq_zero`, line 288).
3. **Berman–Turner quadrature approximation** (`\eqref{eq:appx:pois}`, `\eqref{eq:appx:pseudo}`):
   `bermanTurnerResponse`, `bermanTurnerLogLik`, `weightedPoissonQuasiLogLik`, and exact algebraic
   equivalence with weighted Poisson GLM quasi-likelihood
   (`bermanTurnerLogLik_eq_weightedPoissonQuasiLogLik`).

## Main declarations

* `Papers.arxiv_2305_13470.erodedDomain`, `Papers.arxiv_2305_13470.erodedDomain_def`,
  `Papers.arxiv_2305_13470.mem_erodedDomain`, `Papers.arxiv_2305_13470.erodedDomain_subset`,
  `Papers.arxiv_2305_13470.isBounded_erodedDomain`,
  `Papers.arxiv_2305_13470.isClosed_erodedDomain`
* `Papers.arxiv_2305_13470.poissonLogLik`, `Papers.arxiv_2305_13470.poissonLogLik_def`,
  `Papers.arxiv_2305_13470.poissonLogLik_apply`,
  `Papers.arxiv_2305_13470.poissonLogLik_eq_log_expIntensity`,
  `Papers.arxiv_2305_13470.pseudoLogLik`, `Papers.arxiv_2305_13470.pseudoLogLik_def`,
  `Papers.arxiv_2305_13470.pseudoLogLik_apply`,
  `Papers.arxiv_2305_13470.pseudoLogLik_eq_log_expCondIntensity`
* `Papers.arxiv_2305_13470.poissonScore`, `Papers.arxiv_2305_13470.poissonScore_def`,
  `Papers.arxiv_2305_13470.poissonScore_apply`, `Papers.arxiv_2305_13470.pseudoScore`,
  `Papers.arxiv_2305_13470.pseudoScore_def`, `Papers.arxiv_2305_13470.pseudoScore_apply`
* `Papers.arxiv_2305_13470.poissonHessian`, `Papers.arxiv_2305_13470.poissonHessian_def`,
  `Papers.arxiv_2305_13470.pseudoHessianSample`,
  `Papers.arxiv_2305_13470.pseudoHessianSample_def`,
  `Papers.arxiv_2305_13470.pseudoHessianMean`, `Papers.arxiv_2305_13470.pseudoHessianMean_def`
* `Papers.arxiv_2305_13470.hasFDerivAt_poissonLogLik`,
  `Papers.arxiv_2305_13470.hasDerivAt_poissonLogLik_coordUpdate`,
  `Papers.arxiv_2305_13470.hasFDerivAt_pseudoLogLik`,
  `Papers.arxiv_2305_13470.hasDerivAt_pseudoLogLik_coordUpdate`,
  `Papers.arxiv_2305_13470.continuous_poissonLogLik`,
  `Papers.arxiv_2305_13470.continuous_pseudoLogLik`,
  `Papers.arxiv_2305_13470.concaveOn_poissonLogLik`,
  `Papers.arxiv_2305_13470.concaveOn_pseudoLogLik`
* `Papers.arxiv_2305_13470.quadForm_poissonHessian_eq`,
  `Papers.arxiv_2305_13470.posSemidef_poissonHessian`,
  `Papers.arxiv_2305_13470.quadForm_pseudoHessianSample_eq`,
  `Papers.arxiv_2305_13470.posSemidef_pseudoHessianSample`,
  `Papers.arxiv_2305_13470.quadForm_pseudoHessianMean_eq`,
  `Papers.arxiv_2305_13470.posSemidef_pseudoHessianMean`
* `Papers.arxiv_2305_13470.integral_poissonScore_coord_eq_zero`,
  `Papers.arxiv_2305_13470.integral_pseudoScore_coord_eq_zero`
* `Papers.arxiv_2305_13470.bermanTurnerResponse`,
  `Papers.arxiv_2305_13470.bermanTurnerLogLik`,
  `Papers.arxiv_2305_13470.weightedPoissonQuasiLogLik`,
  `Papers.arxiv_2305_13470.bermanTurnerLogLik_eq_weightedPoissonQuasiLogLik`

## Source correspondence

Formalizes Section 3, Section 3.1 (`\label{sec:est}`, `\eqref{eq:lrho}`,
`\eqref{eq:llambda}`, lines 280–288), and Section 3.2 (`\eqref{eq:appx:pois}`,
`\eqref{eq:appx:pseudo}`) of `main.tex` (`arXiv:2305.13470v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2305_13470

open ProbabilityTheory

/-! ### 1. Eroded Observation Domains and Bounded-Measure Helpers -/

section ErodedDomain

variable {d : ℕ}

/-- Eroded domain `D \ominus R := \{u : \bar{B}(u, R) \subseteq D\}` used in pseudolikelihood
integration (`\eqref{eq:llambda}`). -/
@[expose]
def erodedDomain (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u | Metric.closedBall u R ⊆ D}

theorem erodedDomain_def (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    erodedDomain D R = {u | Metric.closedBall u R ⊆ D} :=
  rfl

@[simp, grind =]
theorem mem_erodedDomain {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ erodedDomain D R ↔ Metric.closedBall u R ⊆ D :=
  Iff.rfl

/-- For `R ≥ 0`, the eroded domain `erodedDomain D R` is contained in `D`. -/
theorem erodedDomain_subset (D : Set (EuclideanSpace ℝ (Fin d))) {R : ℝ} (hR : 0 ≤ R) :
    erodedDomain D R ⊆ D := fun _ hu ↦ hu (Metric.mem_closedBall_self hR)

/-- If `D` is bounded and `R ≥ 0`, then `erodedDomain D R` is bounded. -/
theorem isBounded_erodedDomain {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D)
    {R : ℝ} (hR : 0 ≤ R) : IsBounded (erodedDomain D R) :=
  hDb.subset (erodedDomain_subset D hR)

/-- If `D` is closed, then `erodedDomain D R` is closed (and hence Borel measurable). -/
theorem isClosed_erodedDomain {D : Set (EuclideanSpace ℝ (Fin d))} (hDc : IsClosed D) (R : ℝ) :
    IsClosed (erodedDomain D R) := by
  have heq : erodedDomain D R =
      ⋂ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (fun u : EuclideanSpace ℝ (Fin d) ↦ u + v) ⁻¹' D := by
    ext u
    simp only [mem_erodedDomain, mem_iInter, mem_preimage, Metric.mem_closedBall,
      dist_zero_right]
    constructor
    · intro h v hv
      exact h (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
    · intro h x hx
      have hsub : ‖x - u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      simpa only [add_sub_cancel] using h (x - u) hsub
  rw [heq]
  exact isClosed_biInter fun _ _ ↦ hDc.preimage (continuous_id.add continuous_const)

private lemma isFiniteMeasure_restrict_of_isBounded
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) :
    IsFiniteMeasure (volume.restrict W) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  by_cases hne : Nonempty (EuclideanSpace ℝ (Fin d))
  · obtain ⟨x₀⟩ := hne
    obtain ⟨r, hr⟩ := hWb.subset_closedBall x₀
    exact (measure_mono hr).trans_lt (isCompact_closedBall x₀ r).measure_lt_top
  · have : IsEmpty (EuclideanSpace ℝ (Fin d)) := not_nonempty_iff.mp hne
    rw [eq_empty_of_isEmpty W, measure_empty]
    exact ENNReal.zero_lt_top

end ErodedDomain

/-! ### 2. Log-(Pseudo)Likelihoods, Scores, and Hessians -/

section LikelihoodAndPseudolikelihood

variable {d p : ℕ}

/-- Composite Poisson log-likelihood `\ell_\rho(\beta; \mathbf{x})` for exponential intensity
`\rho(u; \beta) = \exp(\beta^\top z(u))` (`\eqref{eq:lrho}`). -/
@[expose]
def poissonLogLik (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∑' u : ↑(ω.pts ∩ D), ⟪β, z u.1⟫_ℝ) - intExp (volume.restrict D) z β

theorem poissonLogLik_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    poissonLogLik D z β ω =
      (∑' u : ↑(ω.pts ∩ D), ⟪β, z u.1⟫_ℝ) - intExp (volume.restrict D) z β :=
  rfl

@[simp, grind =]
theorem poissonLogLik_apply (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    poissonLogLik D z β ω =
      (∑' u : ↑(ω.pts ∩ D), ⟪β, z u.1⟫_ℝ) - intExp (volume.restrict D) z β :=
  rfl

/-- Agreement of `poissonLogLik` with the literal log-intensity formula `\eqref{eq:lrho}`. -/
theorem poissonLogLik_eq_log_expIntensity (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    poissonLogLik D z β ω =
      (∑' u : ↑(ω.pts ∩ D), Real.log (expIntensity z β u.1)) -
        ∫ u in D, expIntensity z β u := by
  simp [intExp_def]

/-- Log-pseudolikelihood `\ell_\lambda(\beta; \mathbf{x})` for exponential Papangelou conditional
intensity `\lambda(u, \mathbf{x}; \beta) = \exp(\beta^\top z(u, \mathbf{x}))` on the eroded
window `D \ominus R` (`\eqref{eq:llambda}`). -/
@[expose]
def pseudoLogLik (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∑' u : ↑(ω.pts ∩ erodedDomain D R), ⟪β, z u.1 (ω.erasePt u.1)⟫_ℝ) -
    intExp (volume.restrict (erodedDomain D R)) (fun u ↦ z u ω) β

theorem pseudoLogLik_def (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    pseudoLogLik D R z β ω =
      (∑' u : ↑(ω.pts ∩ erodedDomain D R), ⟪β, z u.1 (ω.erasePt u.1)⟫_ℝ) -
        intExp (volume.restrict (erodedDomain D R)) (fun u ↦ z u ω) β :=
  rfl

@[simp, grind =]
theorem pseudoLogLik_apply (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    pseudoLogLik D R z β ω =
      (∑' u : ↑(ω.pts ∩ erodedDomain D R), ⟪β, z u.1 (ω.erasePt u.1)⟫_ℝ) -
        intExp (volume.restrict (erodedDomain D R)) (fun u ↦ z u ω) β :=
  rfl

/-- Agreement of `pseudoLogLik` with the literal log-conditional-intensity formula
`\eqref{eq:llambda}`. -/
theorem pseudoLogLik_eq_log_expCondIntensity (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    pseudoLogLik D R z β ω =
      (∑' u : ↑(ω.pts ∩ erodedDomain D R),
          Real.log (expCondIntensity z β u.1 (ω.erasePt u.1))) -
        ∫ u in erodedDomain D R, expCondIntensity z β u ω := by
  simp [intExp_def]

/-- Poisson score vector `\ell_\rho^{(1)}(\beta; \mathbf{x})`. -/
@[expose]
def poissonScore (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin p) :=
  (∑' u : ↑(ω.pts ∩ D), z u.1) - ∫ u in D, Real.exp ⟪β, z u⟫_ℝ • z u

theorem poissonScore_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    poissonScore D z β ω =
      (∑' u : ↑(ω.pts ∩ D), z u.1) - ∫ u in D, Real.exp ⟪β, z u⟫_ℝ • z u :=
  rfl

@[simp, grind =]
theorem poissonScore_apply (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    poissonScore D z β ω =
      (∑' u : ↑(ω.pts ∩ D), z u.1) - ∫ u in D, Real.exp ⟪β, z u⟫_ℝ • z u :=
  rfl

/-- Pseudolikelihood score vector `\ell_\lambda^{(1)}(\beta; \mathbf{x})`. -/
@[expose]
def pseudoScore (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin p) :=
  (∑' u : ↑(ω.pts ∩ erodedDomain D R), z u.1 (ω.erasePt u.1)) -
    ∫ u in erodedDomain D R, Real.exp ⟪β, z u ω⟫_ℝ • z u ω

theorem pseudoScore_def (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    pseudoScore D R z β ω =
      (∑' u : ↑(ω.pts ∩ erodedDomain D R), z u.1 (ω.erasePt u.1)) -
        ∫ u in erodedDomain D R, Real.exp ⟪β, z u ω⟫_ℝ • z u ω :=
  rfl

@[simp, grind =]
theorem pseudoScore_apply (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    pseudoScore D R z β ω =
      (∑' u : ↑(ω.pts ∩ erodedDomain D R), z u.1 (ω.erasePt u.1)) -
        ∫ u in erodedDomain D R, Real.exp ⟪β, z u ω⟫_ℝ • z u ω :=
  rfl

/-- Poisson negative Hessian matrix `\mathbf{H}_\rho(\beta) = -\ell_\rho^{(2)}(\beta)`. -/
@[expose]
def poissonHessian (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ u in D, z u i * z u j * expIntensity z β u

theorem poissonHessian_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) :
    poissonHessian D z β =
      Matrix.of fun i j ↦ ∫ u in D, z u i * z u j * expIntensity z β u :=
  rfl

@[simp, grind =]
theorem poissonHessian_apply (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    poissonHessian D z β i j = ∫ u in D, z u i * z u j * expIntensity z β u :=
  rfl

/-- Sample negative Hessian matrix `\mathbf{H}_\lambda(\beta; \mathbf{x}) =
-\ell_\lambda^{(2)}(\beta; \mathbf{x})`. -/
@[expose]
def pseudoHessianSample (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ u in erodedDomain D R, z u ω i * z u ω j * expCondIntensity z β u ω

theorem pseudoHessianSample_def (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    pseudoHessianSample D R z β ω =
      Matrix.of fun i j ↦ ∫ u in erodedDomain D R, z u ω i * z u ω j * expCondIntensity z β u ω :=
  rfl

@[simp, grind =]
theorem pseudoHessianSample_apply (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (i j : Fin p) :
    pseudoHessianSample D R z β ω i j =
      ∫ u in erodedDomain D R, z u ω i * z u ω j * expCondIntensity z β u ω :=
  rfl

/-- Expected negative Hessian matrix `\mathbf{H}_\lambda(\beta) =
\mathbb{E}[\mathbf{H}_\lambda(\beta; \mathbf{X})]` (line 285). -/
@[expose]
def pseudoHessianMean (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, pseudoHessianSample D R z β ω i j ∂P

theorem pseudoHessianMean_def (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) :
    pseudoHessianMean P D R z β =
      Matrix.of fun i j ↦ ∫ ω, pseudoHessianSample D R z β ω i j ∂P :=
  rfl

@[simp, grind =]
theorem pseudoHessianMean_apply (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    pseudoHessianMean P D R z β i j = ∫ ω, pseudoHessianSample D R z β ω i j ∂P :=
  rfl

private lemma intExp_restrict_indicator
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) :
    intExp (volume.restrict W) z β = intExp (volume.restrict W) (W.indicator z) β := by
  simp only [intExp_def]
  refine setIntegral_congr_fun hWm fun u hu ↦ ?_
  rw [indicator_of_mem hu]

private lemma integral_exp_smul_restrict_indicator
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) :
    (∫ u in W, Real.exp ⟪β, z u⟫_ℝ • z u) =
      ∫ u in W, Real.exp ⟪β, (W.indicator z) u⟫_ℝ • (W.indicator z) u := by
  refine setIntegral_congr_fun hWm fun u hu ↦ ?_
  rw [indicator_of_mem hu]

private lemma integrable_exp_smul_on
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun u ↦ Real.exp ⟪β, z u⟫_ℝ • z u) (volume.restrict W) := by
  have := isFiniteMeasure_restrict_of_isBounded hWb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hm : AEStronglyMeasurable (fun u ↦ Real.exp ⟪β, z u⟫_ℝ • z u) (volume.restrict W) :=
    ((Real.continuous_exp.measurable.comp
      ((continuous_const.inner continuous_id).measurable.comp hz_meas)).aestronglyMeasurable).smul
      hz_meas.aestronglyMeasurable
  refine Integrable.of_bound hm (Real.exp (‖β‖ * B) * B) ?_
  filter_upwards [ae_restrict_mem hWm] with u hu
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr ((real_inner_le_norm β (z u)).trans
    (mul_le_mul_of_nonneg_left (hzB u hu) (norm_nonneg β)))) (hzB u hu) (norm_nonneg (z u))
    (Real.exp_pos _).le

private lemma integrable_coord_mul_exp_on
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    Integrable (fun u ↦ z u i * z u j * Real.exp ⟪β, z u⟫_ℝ) (volume.restrict W) := by
  have := isFiniteMeasure_restrict_of_isBounded hWb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hcm (k : Fin p) : Measurable fun u ↦ z u k :=
    (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) k).measurable.comp hz_meas
  have hm : AEStronglyMeasurable
      (fun u ↦ z u i * z u j * Real.exp ⟪β, z u⟫_ℝ) (volume.restrict W) :=
    (((hcm i).mul (hcm j)).mul (Real.continuous_exp.measurable.comp
      ((continuous_const.inner continuous_id).measurable.comp hz_meas))).aestronglyMeasurable
  refine Integrable.of_bound hm (B * B * Real.exp (‖β‖ * B)) ?_
  filter_upwards [ae_restrict_mem hWm] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hi : |z u i| ≤ B :=
    (show |z u i| ≤ ‖z u‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z u) i).trans
      (hzB u hu)
  have hj : |z u j| ≤ B :=
    (show |z u j| ≤ ‖z u‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z u) j).trans
      (hzB u hu)
  exact mul_le_mul (mul_le_mul hi hj (abs_nonneg _) hB)
    (Real.exp_le_exp.mpr ((real_inner_le_norm β (z u)).trans
      (mul_le_mul_of_nonneg_left (hzB u hu) (norm_nonneg β))))
    (Real.exp_pos _).le (mul_nonneg hB hB)

private lemma linear_sum_inner_eq_inner_sum
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    (∑' u : ↑(ω.pts ∩ W), ⟪β, z u.1⟫_ℝ) = ⟪β, ∑' u : ↑(ω.pts ∩ W), z u.1⟫_ℝ := by
  have := (ω.finite_inter hWb).fintype
  rw [tsum_fintype, tsum_fintype, inner_sum]

private lemma linear_sum_erasePt_inner_eq_inner_sum
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    (∑' u : ↑(ω.pts ∩ W), ⟪β, z u.1 (ω.erasePt u.1)⟫_ℝ) =
      ⟪β, ∑' u : ↑(ω.pts ∩ W), z u.1 (ω.erasePt u.1)⟫_ℝ := by
  have := (ω.finite_inter hWb).fintype
  rw [tsum_fintype, tsum_fintype, inner_sum]

private lemma hasFDerivAt_inner_sub_intExp
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (S : EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, S⟫_ℝ - intExp (volume.restrict W) z x)
      (innerSL ℝ (S - ∫ u in W, Real.exp ⟪β, z u⟫_ℝ • z u)) β := by
  have := isFiniteMeasure_restrict_of_isBounded hWb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hzW_bdd : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ u, ‖W.indicator z u‖ ≤ B' :=
    ⟨B, hB, fun u ↦ by by_cases hu : u ∈ W <;> simp [hu, hB, hzB]⟩
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, S⟫_ℝ) (innerSL ℝ S) β := by
    have heq : (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, S⟫_ℝ) = ⇑(innerSL ℝ S) := by
      ext x
      simp only [innerSL_apply_apply]
      exact real_inner_comm S x
    rw [heq]
    exact (innerSL ℝ S).hasFDerivAt
  have hexp : HasFDerivAt (intExp (volume.restrict W) (W.indicator z))
      (innerSL ℝ (∫ u in W, Real.exp ⟪β, (W.indicator z) u⟫_ℝ • (W.indicator z) u)) β :=
    hasFDerivAt_intExp (volume.restrict W) (hz_meas.indicator hWm) hzW_bdd β
  rw [← integral_exp_smul_restrict_indicator hWm] at hexp
  have heq_fn : (fun x ↦ ⟪x, S⟫_ℝ - intExp (volume.restrict W) z x) =
      fun x ↦ ⟪x, S⟫_ℝ - intExp (volume.restrict W) (W.indicator z) x :=
    funext fun x ↦ by rw [intExp_restrict_indicator hWm]
  rw [heq_fn]
  convert hlin.sub hexp using 1
  ext k
  simp [innerSL_apply_apply]

/-- Fréchet derivative of `poissonLogLik D z · ω` equals `innerSL ℝ (poissonScore D z β ω)`. -/
theorem hasFDerivAt_poissonLogLik
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (β : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun x ↦ poissonLogLik D z x ω) (innerSL ℝ (poissonScore D z β ω)) β := by
  have heq : (fun x ↦ poissonLogLik D z x ω) =
      fun x ↦ ⟪x, ∑' u : ↑(ω.pts ∩ D), z u.1⟫_ℝ - intExp (volume.restrict D) z x :=
    funext fun x ↦ by rw [poissonLogLik_apply, linear_sum_inner_eq_inner_sum hDb z x ω]
  rw [heq, poissonScore_apply]
  exact hasFDerivAt_inner_sub_intExp hDb hDm hz_meas hz_bdd _ β

/-- Fréchet derivative of `pseudoLogLik D R z · ω` equals
`innerSL ℝ (pseudoScore D R z β ω)`. -/
theorem hasFDerivAt_pseudoLogLik
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hWb : IsBounded (erodedDomain D R)) (hWm : MeasurableSet (erodedDomain D R))
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (hz_meas : Measurable fun u ↦ z u ω)
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ erodedDomain D R, ‖z u ω‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun x ↦ pseudoLogLik D R z x ω)
      (innerSL ℝ (pseudoScore D R z β ω)) β := by
  have heq : (fun x ↦ pseudoLogLik D R z x ω) =
      fun x ↦ ⟪x, ∑' u : ↑(ω.pts ∩ erodedDomain D R), z u.1 (ω.erasePt u.1)⟫_ℝ -
        intExp (volume.restrict (erodedDomain D R)) (fun u ↦ z u ω) x :=
    funext fun x ↦ by
      rw [pseudoLogLik_apply, linear_sum_erasePt_inner_eq_inner_sum hWb z x ω]
  rw [heq, pseudoScore_apply]
  exact hasFDerivAt_inner_sub_intExp hWb hWm hz_meas hz_bdd _ β

private lemma hasDerivAt_inner_coordUpdate (S β : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    HasDerivAt (fun t : ℝ ↦ ⟪coordUpdate β j t, S⟫_ℝ) (S j) (β j) := by
  classical
  have heq : (fun t : ℝ ↦ ⟪coordUpdate β j t, S⟫_ℝ) =
      fun t ↦ ⟪β, S⟫_ℝ + (t - β j) * S j := funext fun t ↦ by
    have hcu : coordUpdate β j t = β + (t - β j) • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    rw [hcu, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left j (1 : ℝ) S]
    simp
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ t - β j) 1 (β j) := (hasDerivAt_id' (β j)).sub_const (β j)
  simpa using (h1.mul_const (S j)).const_add ⟪β, S⟫_ℝ

private lemma inner_sub_integral_coord_eq
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (S β : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    S j - ∫ u in W, z u j * Real.exp ⟪β, z u⟫_ℝ =
      (S - ∫ u in W, Real.exp ⟪β, z u⟫_ℝ • z u) j := by
  have hint := integrable_exp_smul_on hWb hWm hz_meas hz_bdd β
  let pj : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) j
  have hpj := pj.integral_comp_comm hint
  simp only [pj, PiLp.proj_apply, PiLp.sub_apply, sub_right_inj] at hpj ⊢
  rw [← hpj]
  refine setIntegral_congr_fun hWm fun u _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Coordinate partial derivative of `poissonLogLik D z · ω` at `β j` equals
`poissonScore D z β ω j`. -/
theorem hasDerivAt_poissonLogLik_coordUpdate
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    HasDerivAt (fun t : ℝ ↦ poissonLogLik D z (coordUpdate β j t) ω)
      (poissonScore D z β ω j) (β j) := by
  have := isFiniteMeasure_restrict_of_isBounded hDb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hzD_bdd : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ u, ‖D.indicator z u‖ ≤ B' :=
    ⟨B, hB, fun u ↦ by by_cases hu : u ∈ D <;> simp [hu, hB, hzB]⟩
  have heq : (fun t : ℝ ↦ poissonLogLik D z (coordUpdate β j t) ω) =
      fun t ↦ ⟪coordUpdate β j t, ∑' u : ↑(ω.pts ∩ D), z u.1⟫_ℝ -
        intExp (volume.restrict D) (D.indicator z) (coordUpdate β j t) := funext fun t ↦ by
    rw [poissonLogLik_apply, linear_sum_inner_eq_inner_sum hDb z (coordUpdate β j t) ω,
      intExp_restrict_indicator hDm]
  have hexp := hasDerivAt_intExp_coordUpdate (volume.restrict D) (hz_meas.indicator hDm)
    hzD_bdd β j
  have hint_eq : ∫ u in D, (D.indicator z u) j * Real.exp ⟪β, D.indicator z u⟫_ℝ =
      ∫ u in D, z u j * Real.exp ⟪β, z u⟫_ℝ := by
    refine setIntegral_congr_fun hDm fun u hu ↦ ?_
    rw [indicator_of_mem hu]
  rw [hint_eq] at hexp
  have hdiff := (hasDerivAt_inner_coordUpdate (∑' u : ↑(ω.pts ∩ D), z u.1) β j).sub hexp
  rw [inner_sub_integral_coord_eq hDb hDm hz_meas ⟨B, hB, hzB⟩ _ β j] at hdiff
  rwa [heq]

/-- Coordinate partial derivative of `pseudoLogLik D R z · ω` at `β j` equals
`pseudoScore D R z β ω j`. -/
theorem hasDerivAt_pseudoLogLik_coordUpdate
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hWb : IsBounded (erodedDomain D R)) (hWm : MeasurableSet (erodedDomain D R))
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (hz_meas : Measurable fun u ↦ z u ω)
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ erodedDomain D R, ‖z u ω‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    HasDerivAt (fun t : ℝ ↦ pseudoLogLik D R z (coordUpdate β j t) ω)
      (pseudoScore D R z β ω j) (β j) := by
  have := isFiniteMeasure_restrict_of_isBounded hWb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  let W := erodedDomain D R
  have hzW_bdd : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ u, ‖W.indicator (fun u' ↦ z u' ω) u‖ ≤ B' :=
    ⟨B, hB, fun u ↦ by
      by_cases hu : u ∈ W
      · rw [indicator_of_mem hu]
        exact hzB u hu
      · rw [indicator_of_notMem hu, norm_zero]
        exact hB⟩
  have heq : (fun t : ℝ ↦ pseudoLogLik D R z (coordUpdate β j t) ω) =
      fun t ↦ ⟪coordUpdate β j t,
          ∑' u : ↑(ω.pts ∩ W), z u.1 (ω.erasePt u.1)⟫_ℝ -
        intExp (volume.restrict W) (W.indicator fun u' ↦ z u' ω) (coordUpdate β j t) :=
    funext fun t ↦ by
      rw [pseudoLogLik_apply, linear_sum_erasePt_inner_eq_inner_sum hWb z (coordUpdate β j t) ω,
        intExp_restrict_indicator hWm]
  have hexp := hasDerivAt_intExp_coordUpdate (volume.restrict W) (hz_meas.indicator hWm)
    hzW_bdd β j
  have hint_eq :
      ∫ u in W, (W.indicator (fun u' ↦ z u' ω) u) j *
          Real.exp ⟪β, W.indicator (fun u' ↦ z u' ω) u⟫_ℝ =
        ∫ u in W, z u ω j * Real.exp ⟪β, z u ω⟫_ℝ := by
    refine setIntegral_congr_fun hWm fun u hu ↦ ?_
    rw [indicator_of_mem hu]
  rw [hint_eq] at hexp
  have hdiff := (hasDerivAt_inner_coordUpdate
    (∑' u : ↑(ω.pts ∩ W), z u.1 (ω.erasePt u.1)) β j).sub hexp
  rw [inner_sub_integral_coord_eq hWb hWm hz_meas ⟨B, hB, hzB⟩ _ β j] at hdiff
  rwa [heq]

/-- Continuity of `β ↦ poissonLogLik D z β ω`. -/
theorem continuous_poissonLogLik
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    Continuous (fun β ↦ poissonLogLik D z β ω) :=
  continuous_iff_continuousAt.mpr fun β ↦
    (hasFDerivAt_poissonLogLik hDb hDm hz_meas hz_bdd ω β).continuousAt

/-- Continuity of `β ↦ pseudoLogLik D R z β ω`. -/
theorem continuous_pseudoLogLik
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hWb : IsBounded (erodedDomain D R)) (hWm : MeasurableSet (erodedDomain D R))
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (hz_meas : Measurable fun u ↦ z u ω)
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ erodedDomain D R, ‖z u ω‖ ≤ B) :
    Continuous (fun β ↦ pseudoLogLik D R z β ω) :=
  continuous_iff_continuousAt.mpr fun β ↦
    (hasFDerivAt_pseudoLogLik hWb hWm ω hz_meas hz_bdd β).continuousAt

private lemma concaveOn_inner_sub_intExp
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (S : EuclideanSpace ℝ (Fin p)) :
    ConcaveOn ℝ univ
      (fun β : EuclideanSpace ℝ (Fin p) ↦ ⟪β, S⟫_ℝ - intExp (volume.restrict W) z β) := by
  have := isFiniteMeasure_restrict_of_isBounded hWb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hzW_bdd : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ u, ‖W.indicator z u‖ ≤ B' :=
    ⟨B, hB, fun u ↦ by by_cases hu : u ∈ W <;> simp [hu, hB, hzB]⟩
  have hconv := convexOn_intExp (volume.restrict W) (hz_meas.indicator hWm) hzW_bdd
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [intExp_restrict_indicator hWm z β₁, intExp_restrict_indicator hWm z β₂,
    intExp_restrict_indicator hWm z (a • β₁ + b • β₂)]
  have hc := hconv.2 (mem_univ β₁) (mem_univ β₂) ha hb hab
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left] at hc ⊢
  linarith

/-- Global concavity of `β ↦ poissonLogLik D z β ω`. -/
theorem concaveOn_poissonLogLik
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    ConcaveOn ℝ univ (fun β ↦ poissonLogLik D z β ω) := by
  have heq : (fun β ↦ poissonLogLik D z β ω) =
      fun β ↦ ⟪β, ∑' u : ↑(ω.pts ∩ D), z u.1⟫_ℝ - intExp (volume.restrict D) z β :=
    funext fun β ↦ by rw [poissonLogLik_apply, linear_sum_inner_eq_inner_sum hDb z β ω]
  rw [heq]
  exact concaveOn_inner_sub_intExp hDb hDm hz_meas hz_bdd _

/-- Global concavity of `β ↦ pseudoLogLik D R z β ω`. -/
theorem concaveOn_pseudoLogLik
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hWb : IsBounded (erodedDomain D R)) (hWm : MeasurableSet (erodedDomain D R))
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (hz_meas : Measurable fun u ↦ z u ω)
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ erodedDomain D R, ‖z u ω‖ ≤ B) :
    ConcaveOn ℝ univ (fun β ↦ pseudoLogLik D R z β ω) := by
  have heq : (fun β ↦ pseudoLogLik D R z β ω) =
      fun β ↦ ⟪β, ∑' u : ↑(ω.pts ∩ erodedDomain D R), z u.1 (ω.erasePt u.1)⟫_ℝ -
        intExp (volume.restrict (erodedDomain D R)) (fun u ↦ z u ω) β :=
    funext fun β ↦ by
      rw [pseudoLogLik_apply, linear_sum_erasePt_inner_eq_inner_sum hWb z β ω]
  rw [heq]
  exact concaveOn_inner_sub_intExp hWb hWm hz_meas hz_bdd _

private lemma quadForm_matrixIntegral_eq
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (β ϕ : EuclideanSpace ℝ (Fin p)) :
    ϕ.ofLp ⬝ᵥ (Matrix.of (fun i j ↦ ∫ u in W, z u i * z u j * Real.exp ⟪β, z u⟫_ℝ)).mulVec
        ϕ.ofLp =
      ∫ u in W, ⟪ϕ, z u⟫_ℝ ^ 2 * Real.exp ⟪β, z u⟫_ℝ := by
  have hint (i j : Fin p) :
      Integrable (fun u ↦ z u i * z u j * Real.exp ⟪β, z u⟫_ℝ) (volume.restrict W) :=
    integrable_coord_mul_exp_on hWb hWm hz_meas hz_bdd β i j
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  have hinner (i : Fin p) :
      ϕ.ofLp i * (∑ j : Fin p, (∫ u in W, z u i * z u j * Real.exp ⟪β, z u⟫_ℝ) * ϕ.ofLp j) =
        ∫ u in W, ∑ j : Fin p, ϕ.ofLp i * (z u i * z u j * Real.exp ⟪β, z u⟫_ℝ * ϕ.ofLp j) := by
    rw [Finset.mul_sum]
    have hterm (j : Fin p) :
        ϕ.ofLp i * ((∫ u in W, z u i * z u j * Real.exp ⟪β, z u⟫_ℝ) * ϕ.ofLp j) =
          ∫ u in W, ϕ.ofLp i * (z u i * z u j * Real.exp ⟪β, z u⟫_ℝ * ϕ.ofLp j) := by
      rw [← integral_mul_const, ← integral_const_mul]
    simp_rw [hterm]
    exact (integral_finsetSum _ fun j _ ↦
      ((hint i j).mul_const (ϕ.ofLp j)).const_mul (ϕ.ofLp i)).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ ((hint i j).mul_const (ϕ.ofLp j)).const_mul (ϕ.ofLp i)]
  refine setIntegral_congr_fun hWm fun u _ ↦ ?_
  have hip : ⟪ϕ, z u⟫_ℝ = ∑ i : Fin p, ϕ.ofLp i * z u i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hip, sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic form identity for `poissonHessian`:
`\phi^\top \mathbf{H}_\rho(\beta) \phi = \int_D (\phi^\top z(u))^2 \rho(u; \beta) \,\mathrm{d}u`. -/
theorem quadForm_poissonHessian_eq
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    (β ϕ : EuclideanSpace ℝ (Fin p)) :
    ϕ.ofLp ⬝ᵥ (poissonHessian D z β).mulVec ϕ.ofLp =
      ∫ u in D, ⟪ϕ, z u⟫_ℝ ^ 2 * expIntensity z β u :=
  quadForm_matrixIntegral_eq hDb hDm hz_meas hz_bdd β ϕ

/-- Positive semidefiniteness of `poissonHessian D z β`. -/
theorem posSemidef_poissonHessian
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) :
    (poissonHessian D z β).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, poissonHessian_apply, star_trivial]
    refine setIntegral_congr_fun hDm fun u _ ↦ ?_
    ring
  · have hq := quadForm_poissonHessian_eq hDb hDm hz_meas hz_bdd β (WithLp.toLp 2 x)
    simp only [star_trivial] at hq ⊢
    rw [hq]
    exact setIntegral_nonneg hDm fun u _ ↦ mul_nonneg (sq_nonneg _) (expIntensity_nonneg z β u)

/-- Quadratic form identity for `pseudoHessianSample`. -/
theorem quadForm_pseudoHessianSample_eq
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hWb : IsBounded (erodedDomain D R)) (hWm : MeasurableSet (erodedDomain D R))
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (hz_meas : Measurable fun u ↦ z u ω)
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ erodedDomain D R, ‖z u ω‖ ≤ B)
    (β ϕ : EuclideanSpace ℝ (Fin p)) :
    ϕ.ofLp ⬝ᵥ (pseudoHessianSample D R z β ω).mulVec ϕ.ofLp =
      ∫ u in erodedDomain D R, ⟪ϕ, z u ω⟫_ℝ ^ 2 * expCondIntensity z β u ω :=
  quadForm_matrixIntegral_eq hWb hWm hz_meas hz_bdd β ϕ

/-- Positive semidefiniteness of `pseudoHessianSample D R z β ω`. -/
theorem posSemidef_pseudoHessianSample
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hWb : IsBounded (erodedDomain D R)) (hWm : MeasurableSet (erodedDomain D R))
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (hz_meas : Measurable fun u ↦ z u ω)
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ erodedDomain D R, ‖z u ω‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) :
    (pseudoHessianSample D R z β ω).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, pseudoHessianSample_apply, star_trivial]
    refine setIntegral_congr_fun hWm fun u _ ↦ ?_
    ring
  · have hq := quadForm_pseudoHessianSample_eq hWb hWm ω hz_meas hz_bdd β (WithLp.toLp 2 x)
    simp only [star_trivial] at hq ⊢
    rw [hq]
    exact setIntegral_nonneg hWm fun u _ ↦
      mul_nonneg (sq_nonneg _) (expCondIntensity_nonneg z β u ω)

/-- Quadratic form identity for `pseudoHessianMean P D R z β`. -/
theorem quadForm_pseudoHessianMean_eq
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (β ϕ : EuclideanSpace ℝ (Fin p))
    (hint : ∀ i j, Integrable (fun ω ↦ pseudoHessianSample D R z β ω i j) P) :
    ϕ.ofLp ⬝ᵥ (pseudoHessianMean P D R z β).mulVec ϕ.ofLp =
      ∫ ω, ϕ.ofLp ⬝ᵥ (pseudoHessianSample D R z β ω).mulVec ϕ.ofLp ∂P := by
  simp only [dotProduct, Matrix.mulVec, pseudoHessianMean_apply]
  have hinner (i : Fin p) :
      ϕ.ofLp i * (∑ j : Fin p, (∫ ω, pseudoHessianSample D R z β ω i j ∂P) * ϕ.ofLp j) =
        ∫ ω, ∑ j : Fin p, ϕ.ofLp i * (pseudoHessianSample D R z β ω i j * ϕ.ofLp j) ∂P := by
    rw [Finset.mul_sum]
    have hterm (j : Fin p) :
        ϕ.ofLp i * ((∫ ω, pseudoHessianSample D R z β ω i j ∂P) * ϕ.ofLp j) =
          ∫ ω, ϕ.ofLp i * (pseudoHessianSample D R z β ω i j * ϕ.ofLp j) ∂P := by
      rw [← integral_mul_const, ← integral_const_mul]
    simp_rw [hterm]
    exact (integral_finsetSum _ fun j _ ↦
      ((hint i j).mul_const (ϕ.ofLp j)).const_mul (ϕ.ofLp i)).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ ((hint i j).mul_const (ϕ.ofLp j)).const_mul (ϕ.ofLp i)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [Finset.mul_sum]

/-- Positive semidefiniteness of `pseudoHessianMean P D R z β`. -/
theorem posSemidef_pseudoHessianMean
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hWb : IsBounded (erodedDomain D R)) (hWm : MeasurableSet (erodedDomain D R))
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (β : EuclideanSpace ℝ (Fin p))
    (hz_meas : ∀ ω, Measurable fun u ↦ z u ω)
    (hz_bdd : ∀ ω, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ erodedDomain D R, ‖z u ω‖ ≤ B)
    (hint : ∀ i j, Integrable (fun ω ↦ pseudoHessianSample D R z β ω i j) P) :
    (pseudoHessianMean P D R z β).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, pseudoHessianMean_apply, star_trivial]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [pseudoHessianSample_apply]
    refine setIntegral_congr_fun hWm fun u _ ↦ ?_
    ring
  · rw [star_trivial, quadForm_pseudoHessianMean_eq β (WithLp.toLp 2 x) hint]
    refine integral_nonneg fun ω ↦ ?_
    have hpsd := posSemidef_pseudoHessianSample hWb hWm ω (hz_meas ω) (hz_bdd ω) β
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg x

/-- Unbiasedness of the Poisson score estimating equation
`\mathbb{E}[\ell_\rho^{(1)}(\beta_0)_j] = 0` via Campbell's theorem (line 288). -/
theorem integral_poissonScore_coord_eq_zero
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    {β₀ : EuclideanSpace ℝ (Fin p)}
    (hP : HasIntensityFun P 1 (fun v ↦ ENNReal.ofReal (expIntensity z β₀ (v 0))))
    (j : Fin p) :
    ∫ ω, poissonScore D z β₀ ω j ∂P = 0 := by
  have := hP.isProbabilityMeasure
  have := isFiniteMeasure_restrict_of_isBounded hDb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hzj_m : Measurable fun u ↦ z u j :=
    (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp hz_meas
  have hint_prod : Integrable (fun u ↦ z u j * expIntensity z β₀ u) (volume.restrict D) := by
    refine Integrable.of_bound
      ((hzj_m.mul (measurable_expIntensity hz_meas β₀)).aestronglyMeasurable)
      (B * Real.exp (‖β₀‖ * B)) ?_
    filter_upwards [ae_restrict_mem hDm] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (expIntensity_pos z β₀ u)]
    have hj : |z u j| ≤ B :=
      (show |z u j| ≤ ‖z u‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z u) j).trans
        (hzB u hu)
    exact mul_le_mul hj (Real.exp_le_exp.mpr ((real_inner_le_norm β₀ (z u)).trans
      (mul_le_mul_of_nonneg_left (hzB u hu) (norm_nonneg β₀))))
      (expIntensity_nonneg z β₀ u) hB
  obtain ⟨_, hcamp⟩ := hP.integral_tsum_one_eq (expIntensity_nonneg z β₀) hDb hDm hzj_m hint_prod
  have hscore (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      poissonScore D z β₀ ω j =
        (∑' u : ↑(ω.pts ∩ D), z u.1 j) - ∫ u in D, z u j * expIntensity z β₀ u := by
    have := (ω.finite_inter hDb).fintype
    have hint_smul := integrable_exp_smul_on hDb hDm hz_meas ⟨B, hB, hzB⟩ β₀
    let pj : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) j
    have hpj := pj.integral_comp_comm hint_smul
    simp only [pj, PiLp.proj_apply] at hpj
    rw [poissonScore_apply, PiLp.sub_apply]
    congr 1
    · rw [tsum_fintype, tsum_fintype]
      simpa only [pj, PiLp.proj_apply] using
        map_sum pj (fun b : ↑(ω.pts ∩ D) ↦ z b.1) Finset.univ
    · rw [← hpj]
      refine setIntegral_congr_fun hDm fun u _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, expIntensity_apply, mul_comm]
  simp_rw [hscore]
  rw [integral_sub _ (integrable_const _), integral_const, probReal_univ, one_smul, hcamp,
    sub_self]
  exact (hP.integral_tsum_one_eq (expIntensity_nonneg z β₀) hDb hDm hzj_m hint_prod).1

/-- Unbiasedness of the pseudolikelihood score estimating equation
`\mathbb{E}[\ell_\lambda^{(1)}(\beta_0)_j] = 0` via the GNZ equation (line 288). -/
theorem integral_pseudoScore_coord_eq_zero
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hWb : IsBounded (erodedDomain D R)) (hWm : MeasurableSet (erodedDomain D R))
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable (Function.uncurry z))
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ ω, ∀ u ∈ erodedDomain D R, ‖z u ω‖ ≤ B)
    {β₀ : EuclideanSpace ℝ (Fin p)}
    (hP : HasPapangelouIntensity P 1
      (fun v ω ↦ ENNReal.ofReal (expCondIntensity z β₀ (v 0) ω)))
    (j : Fin p) :
    ∫ ω, pseudoScore D R z β₀ ω j ∂P = 0 := by
  have := hP.isProbabilityMeasure
  let W := erodedDomain D R
  have := isFiniteMeasure_restrict_of_isBounded hWb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hzj_m : Measurable (Function.uncurry fun u ω ↦ z u ω j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp hz_meas
  have hlam_m : Measurable (Function.uncurry (expCondIntensity z β₀)) :=
    measurable_expCondIntensity hz_meas β₀
  have hprod_int : Integrable
      (fun q : PointConfig (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        z q.2 q.1 j * expCondIntensity z β₀ q.2 q.1)
      (P.prod (volume.restrict W)) := by
    refine Integrable.of_bound
      (((hzj_m.comp measurable_swap).mul (hlam_m.comp measurable_swap)).aestronglyMeasurable)
      (B * Real.exp (‖β₀‖ * B)) ?_
    have hae : ∀ᵐ q ∂(P.prod (volume.restrict W)), q.2 ∈ W := by
      rw [ae_iff]
      have hcomp : {q : PointConfig (EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) | q.2 ∉ W} = univ ×ˢ Wᶜ := by
        ext q; simp
      rw [hcomp, Measure.prod_prod, Measure.restrict_apply hWm.compl, compl_inter_self,
        measure_empty, mul_zero]
    filter_upwards [hae] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (expCondIntensity_pos z β₀ q.2 q.1)]
    have hj : |z q.2 q.1 j| ≤ B :=
      (show |z q.2 q.1 j| ≤ ‖z q.2 q.1‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z q.2 q.1) j).trans (hzB q.1 q.2 hq)
    exact mul_le_mul hj (Real.exp_le_exp.mpr ((real_inner_le_norm β₀ (z q.2 q.1)).trans
      (mul_le_mul_of_nonneg_left (hzB q.1 q.2 hq) (norm_nonneg β₀))))
      (expCondIntensity_nonneg z β₀ q.2 q.1) hB
  obtain ⟨hint_sum, hgnz⟩ := hP.integral_tsum_one_eq hlam_m (expCondIntensity_nonneg z β₀)
    hWb hWm hzj_m hprod_int
  have hint_prod_int :
      Integrable (fun ω ↦ ∫ u in W, z u ω j * expCondIntensity z β₀ u ω) P :=
    hprod_int.integral_prod_left
  have hscore (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      pseudoScore D R z β₀ ω j =
        (∑' u : ↑(ω.pts ∩ W), z u.1 (ω.erasePt u.1) j) -
          ∫ u in W, z u ω j * expCondIntensity z β₀ u ω := by
    have := (ω.finite_inter hWb).fintype
    have hzw_m : Measurable fun u ↦ z u ω :=
      hz_meas.comp (measurable_id.prodMk measurable_const)
    have hint_smul := integrable_exp_smul_on hWb hWm hzw_m ⟨B, hB, hzB ω⟩ β₀
    let pj : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) j
    have hpj := pj.integral_comp_comm hint_smul
    simp only [pj, PiLp.proj_apply] at hpj
    rw [pseudoScore_apply, PiLp.sub_apply]
    congr 1
    · rw [tsum_fintype, tsum_fintype]
      simpa only [pj, PiLp.proj_apply] using
        map_sum pj (fun b : ↑(ω.pts ∩ W) ↦ z b.1 (ω.erasePt b.1)) Finset.univ
    · rw [← hpj]
      refine setIntegral_congr_fun hWm fun u _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, expCondIntensity_apply, mul_comm]
  simp_rw [hscore]
  rw [integral_sub hint_sum hint_prod_int, hgnz, integral_prod _ hprod_int, sub_self]

end LikelihoodAndPseudolikelihood

/-! ### 3. Berman–Turner Quadrature (`\eqref{eq:appx:pois}`–`\eqref{eq:appx:pseudo}`) -/

section BermanTurner

variable {d : ℕ}

/-- Berman–Turner binary/weighted Poisson pseudo-response
`y_i = w_i^{-1} \mathbf{1}(u_i \in \mathbf{x} \cap D)` (line 316). -/
@[expose]
def bermanTurnerResponse {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n → ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (i : Fin n) : ℝ :=
  (ω.pts ∩ D).indicator (fun _ ↦ (w i)⁻¹) (u i)

theorem bermanTurnerResponse_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n → ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (i : Fin n) :
    bermanTurnerResponse D u w ω i = (ω.pts ∩ D).indicator (fun _ ↦ (w i)⁻¹) (u i) :=
  rfl

@[simp, grind =]
theorem bermanTurnerResponse_apply {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n → ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (i : Fin n) :
    bermanTurnerResponse D u w ω i = (ω.pts ∩ D).indicator (fun _ ↦ (w i)⁻¹) (u i) :=
  rfl

/-- Quadrature-discretized Berman–Turner log-(pseudo)likelihood on quadrature nodes `u` with
weights `w` and intensity/conditional-intensity evaluator `lam`. -/
@[expose]
def bermanTurnerLogLik {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n → ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∑ i : Fin n, (ω.pts ∩ D).indicator (fun x ↦ Real.log (lam x)) (u i)) -
    ∑ i : Fin n, w i * lam (u i)

theorem bermanTurnerLogLik_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n → ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    bermanTurnerLogLik D u w lam ω =
      (∑ i : Fin n, (ω.pts ∩ D).indicator (fun x ↦ Real.log (lam x)) (u i)) -
        ∑ i : Fin n, w i * lam (u i) :=
  rfl

@[simp, grind =]
theorem bermanTurnerLogLik_apply {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n → ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    bermanTurnerLogLik D u w lam ω =
      (∑ i : Fin n, (ω.pts ∩ D).indicator (fun x ↦ Real.log (lam x)) (u i)) -
        ∑ i : Fin n, w i * lam (u i) :=
  rfl

/-- Weighted Poisson GLM quasi-likelihood `\sum_{i=1}^{n} w_i \{y_i \log \mu_i - \mu_i\}`
(`\eqref{eq:appx:pois}`, `\eqref{eq:appx:pseudo}`). -/
@[expose]
def weightedPoissonQuasiLogLik {n : ℕ} (w y μ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i * (y i * Real.log (μ i) - μ i)

theorem weightedPoissonQuasiLogLik_def {n : ℕ} (w y μ : Fin n → ℝ) :
    weightedPoissonQuasiLogLik w y μ = ∑ i : Fin n, w i * (y i * Real.log (μ i) - μ i) :=
  rfl

@[simp, grind =]
theorem weightedPoissonQuasiLogLik_apply {n : ℕ} (w y μ : Fin n → ℝ) :
    weightedPoissonQuasiLogLik w y μ = ∑ i : Fin n, w i * (y i * Real.log (μ i) - μ i) :=
  rfl

/-- Exact algebraic equivalence between the Berman–Turner discretized log-(pseudo)likelihood and the
weighted Poisson GLM quasi-likelihood (`\eqref{eq:appx:pois}` and `\eqref{eq:appx:pseudo}`). -/
theorem bermanTurnerLogLik_eq_weightedPoissonQuasiLogLik {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) (u : Fin n → EuclideanSpace ℝ (Fin d))
    {w : Fin n → ℝ} (hw : ∀ i, w i ≠ 0) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    bermanTurnerLogLik D u w lam ω =
      weightedPoissonQuasiLogLik w (bermanTurnerResponse D u w ω) (lam ∘ u) := by
  rw [bermanTurnerLogLik_apply, weightedPoissonQuasiLogLik_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : u i ∈ ω.pts ∩ D
  · simp only [bermanTurnerResponse_apply, Function.comp_apply, indicator_of_mem hi]
    have hwi : w i ≠ 0 := hw i
    field_simp
  · simp only [bermanTurnerResponse_apply, Function.comp_apply, indicator_of_notMem hi, zero_mul,
      zero_sub]
    ring

end BermanTurner

end Papers.arxiv_2305_13470

end
