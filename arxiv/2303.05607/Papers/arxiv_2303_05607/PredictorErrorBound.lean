module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "An Improved Data
   Augmentation Scheme for Model Predictive Control Policy Approximation", arXiv:2303.05607
   (v2), https://arxiv.org/abs/2303.05607v2, DOI: https://doi.org/10.1109/LCSYS.2023.3282383.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05607.SensitivityTheorems
public import PaperLib.Statistics.Asymptotic.MEstimator

/-!
# Piecewise-Affine Predictor Solution Manifold and Policy Approximation Error Bound

Formalization of Section II.B of `arXiv:2303.05607v2`, characterizing the approximation error
incurred when training a parametric policy on samples generated purely by the first-order
sensitivity predictor without Newton/SQP corrector iterations:

1. **Piecewise-affine inexact solution manifold**: active-chart restriction `activeProjection`,
   piecewise-affine primal-dual predictor manifold `piecewiseAffineState`, induced inexact
   augmented action policy `piecewiseAffineAction`, and constructive existence of region selectors
   `exists_regionIdx_of_cover`.
2. **Uniform manifold approximation bounds (`asm:inexactManifold`)**: local quadratic predictor
   error predicate `HasQuadraticPredictorError`, Lipschitz-derivative certification
   `hasQuadraticPredictorError_of_lipschitzDerivative` from Theorem 1
   (`linearPredictor_quadratic_error_of_lipschitzDerivative`), worst-case region bound
   `maxPredictorActionBound`, and uniform bounds `norm_piecewiseAffineState_sub_le`,
   `norm_toPrimalDual_piecewiseAffineState_sub_le`, and `norm_piecewiseAffineAction_sub_le`.
3. **Predictor-only policy approximation error (`thm:MaxD`, `Eq:Errorbound0`)**:
   - Deterministic realization bound `predictor_only_policy_error_deterministic` under
     `HasRichParametrization` (`asm:RichParametrization`).
   - Asymptotic in-probability bounds `predictor_only_policy_error_in_prob`,
     `predictor_only_policy_error_in_prob_le`, and the end-to-end Lipschitz-derivative Theorem 2
     bound `predictor_only_policy_error_in_prob_of_lipschitzDerivative` for consistent parameter
     estimators.
   - Empirical least-squares M-estimation consistency bridge (`Eq:LSE`)
     `predictor_only_policy_error_of_wellSeparated_lse` connecting `ParametricPolicy.empiricalLSE`
     with `ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxMaximizer`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_05607.activeProjection`,
  `Papers.arxiv_2303_05607.piecewiseAffineState`,
  `Papers.arxiv_2303_05607.piecewiseAffineAction`,
  `Papers.arxiv_2303_05607.exists_regionIdx_of_cover`.
- `Papers.arxiv_2303_05607.HasQuadraticPredictorError`,
  `Papers.arxiv_2303_05607.hasQuadraticPredictorError_of_lipschitzDerivative`,
  `Papers.arxiv_2303_05607.maxPredictorActionBound`,
  `Papers.arxiv_2303_05607.norm_piecewiseAffineState_sub_le`,
  `Papers.arxiv_2303_05607.norm_toPrimalDual_piecewiseAffineState_sub_le`,
  `Papers.arxiv_2303_05607.norm_piecewiseAffineAction_sub_le`.
- `Papers.arxiv_2303_05607.HasRichParametrization`,
  `Papers.arxiv_2303_05607.predictor_only_policy_error_deterministic`,
  `Papers.arxiv_2303_05607.predictor_only_policy_error_in_prob`,
  `Papers.arxiv_2303_05607.predictor_only_policy_error_in_prob_le`,
  `Papers.arxiv_2303_05607.predictor_only_policy_error_in_prob_of_lipschitzDerivative`,
  `Papers.arxiv_2303_05607.predictor_only_policy_error_of_wellSeparated_lse`.

## Source correspondence

Anchored to `main_PredCorrDataAug.tex` (`arXiv:2303.05607v2`,
lines 261–301):
- `\label{asm:inexactManifold}`: `piecewiseAffineState`, `piecewiseAffineAction`,
  `HasQuadraticPredictorError`, `hasQuadraticPredictorError_of_lipschitzDerivative`.
- `\label{Eq:LSE}`: `ParametricPolicy.normalizedEmpiricalLSE`,
  `isApproxMaximizer_neg_normalizedEmpiricalLSE_of_argmin`.
- `\label{asm:RichParametrization}`: `HasRichParametrization`,
  `empiricalLSE_eq_zero_of_richParametrization`.
- `\label{thm:MaxD}`, `\label{Eq:Errorbound0}`: `maxPredictorActionBound`,
  `norm_piecewiseAffineState_sub_le`, `norm_piecewiseAffineAction_sub_le`,
  `predictor_only_policy_error_deterministic`, `predictor_only_policy_error_in_prob`,
  `predictor_only_policy_error_in_prob_le`,
  `predictor_only_policy_error_in_prob_of_lipschitzDerivative`,
  `predictor_only_policy_error_of_wellSeparated_lse`.

## Formalization notes

See `Papers/arxiv_2303_05607/README.md` (`## Formalization Notes`) for verified mathematical
discrepancies in `arXiv:2303.05607v2`.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_05607

/-! ### 1. Piecewise-Affine Inexact Solution Manifold -/

section PiecewiseAffineManifold

variable {n_w n_p n_c n_g n_u n_theta N_s : ℕ}

/-- Restrict a full primal-dual vector `(w, λ, μ) : PrimalDual n_w n_c n_g` to the active
inequality index finset `A : Finset (Fin n_g)`. -/
@[expose] def activeProjection (A : Finset (Fin n_g)) (s : PrimalDual n_w n_c n_g) :
    ActiveState n_w n_c A :=
  ofPrimalDual A s.1 s.2.1 s.2.2

theorem activeProjection_def (A : Finset (Fin n_g)) (s : PrimalDual n_w n_c n_g) :
    activeProjection A s = ofPrimalDual A s.1 s.2.1 s.2.2 := rfl

@[simp, grind =]
theorem stateW_activeProjection (A : Finset (Fin n_g)) (s : PrimalDual n_w n_c n_g) :
    stateW (activeProjection A s) = s.1 :=
  stateW_ofPrimalDual A s.1 s.2.1 s.2.2

@[simp, grind =]
theorem stateLam_activeProjection (A : Finset (Fin n_g)) (s : PrimalDual n_w n_c n_g) :
    stateLam (activeProjection A s) = s.2.1 :=
  stateLam_ofPrimalDual A s.1 s.2.1 s.2.2

@[simp, grind =]
theorem stateMuA_activeProjection (A : Finset (Fin n_g)) (s : PrimalDual n_w n_c n_g) :
    stateMuA (activeProjection A s) = fun j : {j : Fin n_g // j ∈ A} ↦ s.2.2 j.1 :=
  stateMuA_ofPrimalDual A s.1 s.2.1 s.2.2

@[simp, grind =]
theorem toPrimalDual_activeProjection (A : Finset (Fin n_g)) (s : PrimalDual n_w n_c n_g)
    (hzero : ∀ j ∉ A, s.2.2 j = 0) :
    toPrimalDual (activeProjection A s) = s :=
  toPrimalDual_ofPrimalDual A s.1 s.2.1 s.2.2 hzero

@[simp, grind =]
theorem extractActiveAction_activeProjection (π : ParametricPolicy n_w n_p n_u n_theta)
    (A : Finset (Fin n_g)) (s : PrimalDual n_w n_c n_g) :
    π.extractActiveAction (activeProjection A s) = π.extractAction s.1 := rfl

/-- Piecewise-affine inexact solution manifold `ŝ(p) = s_A^*(p_i) + H_i (p - p_i)` obtained by
evaluating the first-order sensitivity predictor (`Eq:SensitivityUpdate1`) on the region
`regionIdx p` around base sample `C.basePoints (regionIdx p)`. -/
@[expose] noncomputable def piecewiseAffineState
    (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
    (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
    (regionIdx : EuclideanSpace ℝ (Fin n_p) → Fin N_s) (p : EuclideanSpace ℝ (Fin n_p)) :
    ActiveState n_w n_c (A (regionIdx p)) :=
  linearPredictor P (A (regionIdx p)) (wBase (regionIdx p)) (lamBase (regionIdx p))
    (muBase (regionIdx p)) (C.basePoints (regionIdx p)) (p - C.basePoints (regionIdx p))

theorem piecewiseAffineState_def
    (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
    (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
    (regionIdx : EuclideanSpace ℝ (Fin n_p) → Fin N_s) :
    piecewiseAffineState P C A wBase lamBase muBase regionIdx = fun p ↦
      linearPredictor P (A (regionIdx p)) (wBase (regionIdx p)) (lamBase (regionIdx p))
        (muBase (regionIdx p)) (C.basePoints (regionIdx p)) (p - C.basePoints (regionIdx p)) :=
  rfl

@[simp, grind =]
theorem piecewiseAffineState_apply
    (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
    (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
    (regionIdx : EuclideanSpace ℝ (Fin n_p) → Fin N_s) (p : EuclideanSpace ℝ (Fin n_p)) :
    piecewiseAffineState P C A wBase lamBase muBase regionIdx p =
      linearPredictor P (A (regionIdx p)) (wBase (regionIdx p)) (lamBase (regionIdx p))
        (muBase (regionIdx p)) (C.basePoints (regionIdx p)) (p - C.basePoints (regionIdx p)) :=
  rfl

/-- Inexact augmented control policy `û(p) ⊂ ŝ(p)` extracted from the piecewise-affine inexact
solution manifold via `π.extractActiveAction`. -/
@[expose] noncomputable def piecewiseAffineAction
    (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
    (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
    (regionIdx : EuclideanSpace ℝ (Fin n_p) → Fin N_s)
    (π : ParametricPolicy n_w n_p n_u n_theta) (p : EuclideanSpace ℝ (Fin n_p)) :
    EuclideanSpace ℝ (Fin n_u) :=
  π.extractActiveAction (piecewiseAffineState P C A wBase lamBase muBase regionIdx p)

theorem piecewiseAffineAction_def
    (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
    (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
    (regionIdx : EuclideanSpace ℝ (Fin n_p) → Fin N_s)
    (π : ParametricPolicy n_w n_p n_u n_theta) :
    piecewiseAffineAction P C A wBase lamBase muBase regionIdx π = fun p ↦
      π.extractActiveAction (piecewiseAffineState P C A wBase lamBase muBase regionIdx p) :=
  rfl

@[simp, grind =]
theorem piecewiseAffineAction_apply
    (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
    (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
    (regionIdx : EuclideanSpace ℝ (Fin n_p) → Fin N_s)
    (π : ParametricPolicy n_w n_p n_u n_theta) (p : EuclideanSpace ℝ (Fin n_p)) :
    piecewiseAffineAction P C A wBase lamBase muBase regionIdx π p =
      π.extractActiveAction (piecewiseAffineState P C A wBase lamBase muBase regionIdx p) :=
  rfl

/-- Whenever `0 < N_s`, there exists a region selector `regionIdx : EuclideanSpace ℝ (Fin n_p) →
Fin N_s` mapping every `p ∈ C.paramSet` to a neighborhood `C.regions (regionIdx p)` containing
`p - C.basePoints (regionIdx p)`. -/
theorem exists_regionIdx_of_cover (C : SampleRegionCover n_p N_s) (hN : 0 < N_s) :
    ∃ regionIdx : EuclideanSpace ℝ (Fin n_p) → Fin N_s,
      ∀ p ∈ C.paramSet, p - C.basePoints (regionIdx p) ∈ C.regions (regionIdx p) := by
  classical
  have hmem (p : EuclideanSpace ℝ (Fin n_p)) (hp : p ∈ C.paramSet) :
      ∃ i : Fin N_s, p - C.basePoints i ∈ C.regions i := by
    obtain ⟨i, Δp, hΔp, hp_eq⟩ := C.exists_region_of_mem_paramSet hp
    exact ⟨i, by simpa only [hp_eq, add_sub_cancel_left] using hΔp⟩
  refine ⟨fun p ↦ if hp : p ∈ C.paramSet then Classical.choose (hmem p hp) else ⟨0, hN⟩, ?_⟩
  intro p hp
  simp only [hp, ↓reduceDIte]
  exact Classical.choose_spec (hmem p hp)

end PiecewiseAffineManifold

/-! ### 2. Quadratic Local Predictor Error and Uniform Manifold Bounds (`asm:inexactManifold`) -/

section UniformManifoldBounds

variable {n_w n_p n_c n_g n_u n_theta N_s : ℕ}

/-- Local quadratic Taylor remainder bound (`asm:inexactManifold`, `thm:MaxD`) on each
neighborhood `C.regions i`: for every `Δp ∈ C.regions i`, the active set stays constant (`sStar`
has zero multipliers outside `A i`) and the linear predictor deviates from the active-chart true
KKT solution by at most `L_p i * ‖Δp‖ ^ 2` with `0 ≤ L_p i`. -/
@[expose] def HasQuadraticPredictorError
    (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
    (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_p : Fin N_s → ℝ) : Prop :=
  ∀ i : Fin N_s, 0 ≤ L_p i ∧
    ∀ Δp ∈ C.regions i,
      (∀ j ∉ A i, (sStar (C.basePoints i + Δp)).2.2 j = 0) ∧
        ‖linearPredictor P (A i) (wBase i) (lamBase i) (muBase i) (C.basePoints i) Δp -
            activeProjection (A i) (sStar (C.basePoints i + Δp))‖ ≤
          L_p i * ‖Δp‖ ^ 2

theorem hasQuadraticPredictorError_def
    (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
    (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_p : Fin N_s → ℝ) :
    HasQuadraticPredictorError P C A wBase lamBase muBase sStar L_p =
      (∀ i : Fin N_s, 0 ≤ L_p i ∧
        ∀ Δp ∈ C.regions i,
          (∀ j ∉ A i, (sStar (C.basePoints i + Δp)).2.2 j = 0) ∧
            ‖linearPredictor P (A i) (wBase i) (lamBase i) (muBase i) (C.basePoints i) Δp -
                activeProjection (A i) (sStar (C.basePoints i + Δp))‖ ≤
              L_p i * ‖Δp‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem hasQuadraticPredictorError_iff
    {P : ParametricNLP n_w n_p n_c n_g} {C : SampleRegionCover n_p N_s}
    {A : Fin N_s → Finset (Fin n_g)} {wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w)}
    {lamBase : Fin N_s → (Fin n_c → ℝ)} {muBase : Fin N_s → (Fin n_g → ℝ)}
    {sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g}
    {L_p : Fin N_s → ℝ} :
    HasQuadraticPredictorError P C A wBase lamBase muBase sStar L_p ↔
      ∀ i : Fin N_s, 0 ≤ L_p i ∧
        ∀ Δp ∈ C.regions i,
          (∀ j ∉ A i, (sStar (C.basePoints i + Δp)).2.2 j = 0) ∧
            ‖linearPredictor P (A i) (wBase i) (lamBase i) (muBase i) (C.basePoints i) Δp -
                activeProjection (A i) (sStar (C.basePoints i + Δp))‖ ≤
              L_p i * ‖Δp‖ ^ 2 :=
  Iff.rfl

/-- **Lipschitz-derivative certification of `HasQuadraticPredictorError` (`asm:inexactManifold`,
`thm:MaxD`)**: if each perturbation region `C.regions i` is convex, inactive multipliers vanish
on `C.basePoints i + C.regions i`, and the local active branch
`Δp ↦ activeProjection (A i) (sStar (C.basePoints i + Δp))` matches `(wBase i, lamBase i, muBase i)`
at `0`, is differentiable on `C.regions i` with Fréchet derivative
`sensitivityMatrix P (A i) (wBase i) (lamBase i) (muBase i) (C.basePoints i)` at `0`, and has
`L_d i`-Lipschitz derivative on `C.regions i`, then `HasQuadraticPredictorError` holds with
constants `fun i ↦ (L_d i : ℝ) / 2`. -/
theorem hasQuadraticPredictorError_of_lipschitzDerivative
    (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
    (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_d : Fin N_s → NNReal)
    (hconv : ∀ i : Fin N_s, Convex ℝ (C.regions i))
    (hinact : ∀ (i : Fin N_s), ∀ Δp ∈ C.regions i,
      ∀ j ∉ A i, (sStar (C.basePoints i + Δp)).2.2 j = 0)
    (hs₀ : ∀ i : Fin N_s,
      activeProjection (A i) (sStar (C.basePoints i)) =
        ofPrimalDual (A i) (wBase i) (lamBase i) (muBase i))
    (hdiff : ∀ (i : Fin N_s), ∀ Δp ∈ C.regions i,
      DifferentiableAt ℝ
        (fun δ : EuclideanSpace ℝ (Fin n_p) ↦ activeProjection (A i) (sStar (C.basePoints i + δ)))
        Δp)
    (hfderiv₀ : ∀ i : Fin N_s,
      fderiv ℝ
        (fun δ : EuclideanSpace ℝ (Fin n_p) ↦ activeProjection (A i) (sStar (C.basePoints i + δ)))
        0 =
        (sensitivityMatrix P (A i) (wBase i) (lamBase i) (muBase i)
          (C.basePoints i)).toEuclideanLin.toContinuousLinearMap)
    (hlip : ∀ i : Fin N_s,
      LipschitzOnWith (L_d i)
        (fderiv ℝ
          (fun δ : EuclideanSpace ℝ (Fin n_p) ↦ activeProjection (A i) (sStar (C.basePoints i +
            δ))))
        (C.regions i)) :
    HasQuadraticPredictorError P C A wBase lamBase muBase sStar (fun i ↦ (L_d i : ℝ) / 2) := by
  refine fun i ↦ ⟨by positivity, fun Δp hΔp ↦ ⟨hinact i Δp hΔp, ?_⟩⟩
  let branch : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c (A i) :=
    fun p ↦ activeProjection (A i) (sStar p)
  let S : Set (EuclideanSpace ℝ (Fin n_p)) := (fun δ ↦ C.basePoints i + δ) '' C.regions i
  have hconvS : Convex ℝ S := (hconv i).translate (C.basePoints i)
  have hp₀ : C.basePoints i ∈ S := ⟨0, C.zero_mem_region i, add_zero _⟩
  have hp : C.basePoints i + Δp ∈ S := ⟨Δp, hΔp, rfl⟩
  have hcomp : branch = (fun d ↦ activeProjection (A i) (sStar (C.basePoints i + d))) ∘
      fun p ↦ p - C.basePoints i :=
    funext fun q ↦ by simp only [branch, Function.comp_apply, add_sub_cancel]
  have hdiffS : ∀ p ∈ S, DifferentiableAt ℝ branch p := by
    rintro _ ⟨δ, hδ, rfl⟩
    rw [hcomp]
    exact (by simpa only [add_sub_cancel_left] using hdiff i δ hδ :
      DifferentiableAt ℝ (fun d ↦ activeProjection (A i) (sStar (C.basePoints i + d)))
        ((C.basePoints i + δ) - C.basePoints i)).comp
      (C.basePoints i + δ) (differentiableAt_id.sub_const (C.basePoints i))
  have hbranch_fderiv : ∀ p ∈ S, fderiv ℝ branch p =
      fderiv ℝ (fun d ↦ activeProjection (A i) (sStar (C.basePoints i + d)))
        (p - C.basePoints i) := by
    rintro _ ⟨δ, hδ, rfl⟩
    have hdiff_at : DifferentiableAt ℝ
        (fun d ↦ activeProjection (A i) (sStar (C.basePoints i + d)))
        ((C.basePoints i + δ) - C.basePoints i) := by
      simpa only [add_sub_cancel_left] using hdiff i δ hδ
    rw [hcomp]
    exact (hdiff_at.hasFDerivAt.comp (C.basePoints i + δ)
      ((hasFDerivAt_id (C.basePoints i + δ)).sub_const (C.basePoints i))).fderiv
  have hlipS : LipschitzOnWith (L_d i) (fderiv ℝ branch) S := by
    rintro _ ⟨δ₁, hδ₁, rfl⟩ _ ⟨δ₂, hδ₂, rfl⟩
    rw [hbranch_fderiv _ ⟨δ₁, hδ₁, rfl⟩, hbranch_fderiv _ ⟨δ₂, hδ₂, rfl⟩]
    simpa only [add_sub_cancel_left, edist_add_left] using hlip i hδ₁ hδ₂
  have hfderivS : fderiv ℝ branch (C.basePoints i) =
      (sensitivityMatrix P (A i) (wBase i) (lamBase i) (muBase i)
        (C.basePoints i)).toEuclideanLin.toContinuousLinearMap := by
    rw [hbranch_fderiv (C.basePoints i) hp₀, sub_self]
    exact hfderiv₀ i
  simpa only [branch, norm_sub_rev] using linearPredictor_quadratic_error_of_lipschitzDerivative
    P (A i) hconvS hp₀ hp (hs₀ i) hdiffS hfderivS hlipS

/-- Worst-case predictor action error bound `max_{i=1,...,N_s} (L_{p_i} * R_i^2)` in
`thm:MaxD` (`Eq:Errorbound0`). -/
@[expose] noncomputable def maxPredictorActionBound
    (C : SampleRegionCover n_p N_s) (L_p : Fin N_s → ℝ) (hN : 0 < N_s) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hN))
    fun i : Fin N_s ↦ L_p i * (C.regionRadius i) ^ 2

theorem maxPredictorActionBound_def
    (C : SampleRegionCover n_p N_s) (L_p : Fin N_s → ℝ) (hN : 0 < N_s) :
    maxPredictorActionBound C L_p hN =
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hN))
        fun i : Fin N_s ↦ L_p i * (C.regionRadius i) ^ 2 :=
  rfl

/-- Nonnegativity of `maxPredictorActionBound` whenever all quadratic error constants `L_p i`
are nonnegative. -/
theorem maxPredictorActionBound_nonneg
    (C : SampleRegionCover n_p N_s) (L_p : Fin N_s → ℝ) (hN : 0 < N_s)
    (hL : ∀ i : Fin N_s, 0 ≤ L_p i) :
    0 ≤ maxPredictorActionBound C L_p hN := by
  let i₀ : Fin N_s := ⟨0, hN⟩
  exact (mul_nonneg (hL i₀) (sq_nonneg _)).trans
    (Finset.le_sup' (fun i : Fin N_s ↦ L_p i * (C.regionRadius i) ^ 2) (Finset.mem_univ i₀))

section UniformBounds

variable (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
  (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
  (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
  (regionIdx : EuclideanSpace ℝ (Fin n_p) → Fin N_s)

/-- **Uniform active-chart manifold approximation bound (`thm:MaxD`)**: for every `p ∈ C.paramSet`,
the piecewise-affine predictor manifold `piecewiseAffineState` approximates the active-chart
projection of `sStar p` within `maxPredictorActionBound C L_p hN`. -/
theorem norm_piecewiseAffineState_sub_le
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_p : Fin N_s → ℝ) (hN : 0 < N_s)
    (hreg : ∀ p ∈ C.paramSet, p - C.basePoints (regionIdx p) ∈ C.regions (regionIdx p))
    (hbdd : ∀ i : Fin N_s, BddAbove ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i))
    (hquad : HasQuadraticPredictorError P C A wBase lamBase muBase sStar L_p)
    (p : EuclideanSpace ℝ (Fin n_p)) (hp : p ∈ C.paramSet) :
    ‖piecewiseAffineState P C A wBase lamBase muBase regionIdx p -
        activeProjection (A (regionIdx p)) (sStar p)‖ ≤
      maxPredictorActionBound C L_p hN := by
  let i := regionIdx p
  let Δp := p - C.basePoints i
  have hΔp : Δp ∈ C.regions i := hreg p hp
  have hp_eq : C.basePoints i + Δp = p := add_sub_cancel (C.basePoints i) p
  obtain ⟨hLi, hloc⟩ := hquad i
  have hloc_p :
      ‖linearPredictor P (A i) (wBase i) (lamBase i) (muBase i) (C.basePoints i) Δp -
          activeProjection (A i) (sStar p)‖ ≤ L_p i * ‖Δp‖ ^ 2 := by
    simpa only [hp_eq] using (hloc Δp hΔp).2
  have hsq_le : ‖Δp‖ ^ 2 ≤ (C.regionRadius i) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg Δp) (C.norm_le_regionRadius (hbdd i) hΔp) 2
  rw [piecewiseAffineState_apply, maxPredictorActionBound_def]
  exact hloc_p.trans ((mul_le_mul_of_nonneg_left hsq_le hLi).trans
    (Finset.le_sup' (fun k : Fin N_s ↦ L_p k * (C.regionRadius k) ^ 2) (Finset.mem_univ i)))

/-- **Uniform full primal-dual manifold approximation bound (`thm:MaxD`)**: under
`HasQuadraticPredictorError`, the zero-extended embedding `toPrimalDual` of
`piecewiseAffineState` approximates `sStar p` in `PrimalDual n_w n_c n_g` within
`maxPredictorActionBound C L_p hN` for every `p ∈ C.paramSet`. -/
theorem norm_toPrimalDual_piecewiseAffineState_sub_le
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_p : Fin N_s → ℝ) (hN : 0 < N_s)
    (hreg : ∀ p ∈ C.paramSet, p - C.basePoints (regionIdx p) ∈ C.regions (regionIdx p))
    (hbdd : ∀ i : Fin N_s, BddAbove ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i))
    (hquad : HasQuadraticPredictorError P C A wBase lamBase muBase sStar L_p)
    (p : EuclideanSpace ℝ (Fin n_p)) (hp : p ∈ C.paramSet) :
    ‖toPrimalDual (piecewiseAffineState P C A wBase lamBase muBase regionIdx p) - sStar p‖ ≤
      maxPredictorActionBound C L_p hN := by
  let i := regionIdx p
  have hp_eq : C.basePoints i + (p - C.basePoints i) = p := add_sub_cancel (C.basePoints i) p
  have hzero : ∀ j ∉ A i, (sStar p).2.2 j = 0 := by
    simpa only [hp_eq] using ((hquad i).2 (p - C.basePoints i) (hreg p hp)).1
  rw [← toPrimalDual_activeProjection (A i) (sStar p) hzero]
  exact (norm_toPrimalDual_sub_le _ _).trans
    (norm_piecewiseAffineState_sub_le P C A wBase lamBase muBase regionIdx sStar L_p hN
      hreg hbdd hquad p hp)

/-- **Uniform inexact policy action approximation bound (`thm:MaxD`)**: for every `p ∈ C.paramSet`,
the augmented action `piecewiseAffineAction ... p` approximates the optimal control action
`π.extractAction (sStar p).1` within `maxPredictorActionBound C L_p hN`. -/
theorem norm_piecewiseAffineAction_sub_le
    (π : ParametricPolicy n_w n_p n_u n_theta)
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_p : Fin N_s → ℝ) (hN : 0 < N_s)
    (hreg : ∀ p ∈ C.paramSet, p - C.basePoints (regionIdx p) ∈ C.regions (regionIdx p))
    (hbdd : ∀ i : Fin N_s, BddAbove ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i))
    (hquad : HasQuadraticPredictorError P C A wBase lamBase muBase sStar L_p)
    (p : EuclideanSpace ℝ (Fin n_p)) (hp : p ∈ C.paramSet) :
    ‖piecewiseAffineAction P C A wBase lamBase muBase regionIdx π p -
        π.extractAction (sStar p).1‖ ≤
      maxPredictorActionBound C L_p hN := by
  rw [piecewiseAffineAction_apply,
    ← extractActiveAction_activeProjection π (A (regionIdx p)) (sStar p)]
  exact (π.norm_extractActiveAction_sub_le _ _).trans
    (norm_piecewiseAffineState_sub_le P C A wBase lamBase muBase regionIdx sStar L_p hN
      hreg hbdd hquad p hp)

end UniformBounds

end UniformManifoldBounds

/-! ### 3. Rich Parametrization and Theorem 2 (`asm:RichParametrization`, `Eq:LSE`, `thm:MaxD`) -/

section TheoremTwo

variable {n_w n_p n_c n_g n_u n_theta N_s : ℕ}

/-- Rich-parametrization assumption (`asm:RichParametrization`): there exists a parameter vector
`θ_hat` such that `π.eval p θ_hat` reproduces the target policy `uTarget p` on `paramSet`. -/
@[expose] def HasRichParametrization
    (π : ParametricPolicy n_w n_p n_u n_theta)
    (paramSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (uTarget : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_u)) : Prop :=
  ∃ θ_hat : EuclideanSpace ℝ (Fin n_theta), ∀ p ∈ paramSet, π.eval p θ_hat = uTarget p

theorem hasRichParametrization_def
    (π : ParametricPolicy n_w n_p n_u n_theta)
    (paramSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (uTarget : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_u)) :
    HasRichParametrization π paramSet uTarget =
      ∃ θ_hat : EuclideanSpace ℝ (Fin n_theta), ∀ p ∈ paramSet, π.eval p θ_hat = uTarget p :=
  rfl

@[simp, grind =]
theorem hasRichParametrization_iff
    {π : ParametricPolicy n_w n_p n_u n_theta}
    {paramSet : Set (EuclideanSpace ℝ (Fin n_p))}
    {uTarget : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_u)} :
    HasRichParametrization π paramSet uTarget ↔
      ∃ θ_hat : EuclideanSpace ℝ (Fin n_theta), ∀ p ∈ paramSet, π.eval p θ_hat = uTarget p :=
  Iff.rfl

/-- Under `HasRichParametrization`, any realizing parameter `θ_hat` achieves zero empirical
least-squares loss (`Eq:LSE`) whenever all training samples lie in `paramSet`. -/
theorem empiricalLSE_eq_zero_of_richParametrization
    (π : ParametricPolicy n_w n_p n_u n_theta)
    {paramSet : Set (EuclideanSpace ℝ (Fin n_p))}
    {uTarget : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_u)}
    {θ_hat : EuclideanSpace ℝ (Fin n_theta)}
    (hreal : ∀ p ∈ paramSet, π.eval p θ_hat = uTarget p)
    {K : ℕ} (samples : Fin K → EuclideanSpace ℝ (Fin n_p))
    (hsamp : ∀ k : Fin K, samples k ∈ paramSet) :
    π.empiricalLSE samples (fun k ↦ uTarget (samples k)) θ_hat = 0 :=
  (π.empiricalLSE_eq_zero_iff samples (fun k ↦ uTarget (samples k)) θ_hat).2 fun k ↦
    hreal (samples k) (hsamp k)

section ErrorBounds

variable (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
  (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
  (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
  (regionIdx : EuclideanSpace ℝ (Fin n_p) → Fin N_s)

/-- **Deterministic rich-parametrization bound (`thm:MaxD`, `Eq:Errorbound0`)**: under
`HasQuadraticPredictorError` (`asm:inexactManifold`), bounded cover regions, and
`HasRichParametrization` (`asm:RichParametrization`), there exists a realizing parameter `θ_hat`
such that `‖π.eval p θ_hat - π.extractAction (sStar p).1‖ ≤ maxPredictorActionBound C L_p hN` for
all `p ∈ C.paramSet`. -/
theorem predictor_only_policy_error_deterministic
    (π : ParametricPolicy n_w n_p n_u n_theta)
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_p : Fin N_s → ℝ) (hN : 0 < N_s)
    (hreg : ∀ p ∈ C.paramSet, p - C.basePoints (regionIdx p) ∈ C.regions (regionIdx p))
    (hbdd : ∀ i : Fin N_s, BddAbove ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i))
    (hquad : HasQuadraticPredictorError P C A wBase lamBase muBase sStar L_p)
    (hrich : HasRichParametrization π C.paramSet
      (piecewiseAffineAction P C A wBase lamBase muBase regionIdx π)) :
    ∃ θ_hat : EuclideanSpace ℝ (Fin n_theta), ∀ p ∈ C.paramSet,
      ‖π.eval p θ_hat - π.extractAction (sStar p).1‖ ≤ maxPredictorActionBound C L_p hN := by
  obtain ⟨θ_hat, hθ⟩ := hrich
  refine ⟨θ_hat, fun p hp ↦ ?_⟩
  rw [hθ p hp]
  exact norm_piecewiseAffineAction_sub_le P C A wBase lamBase muBase regionIdx π sStar L_p hN
    hreg hbdd hquad p hp

/-- **Theorem 2 (`thm:MaxD`, `Eq:Errorbound0`, in-probability error bound)**: if `θ_hat` realizes
`piecewiseAffineAction` on `C.paramSet` (`asm:RichParametrization`), `θ₁ M` converges in
probability to `θ_hat` as `M → ∞`, and `θ ↦ π.eval p θ` is continuous, then for every
`p ∈ C.paramSet` and every `δ > 0`, the probability that
`‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖` exceeds `maxPredictorActionBound C L_p hN + δ`
converges to `0` as `M → ∞`. -/
theorem predictor_only_policy_error_in_prob
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (π : ParametricPolicy n_w n_p n_u n_theta)
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_p : Fin N_s → ℝ) (hN : 0 < N_s)
    {θ_hat : EuclideanSpace ℝ (Fin n_theta)} {θ₁ : ℕ → Ω → EuclideanSpace ℝ (Fin n_theta)}
    (hreg : ∀ p ∈ C.paramSet, p - C.basePoints (regionIdx p) ∈ C.regions (regionIdx p))
    (hbdd : ∀ i : Fin N_s, BddAbove ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i))
    (hquad : HasQuadraticPredictorError P C A wBase lamBase muBase sStar L_p)
    (hθ : ∀ p ∈ C.paramSet,
      π.eval p θ_hat = piecewiseAffineAction P C A wBase lamBase muBase regionIdx π p)
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun M ↦ P_meas.real {ω | ε ≤ ‖θ₁ M ω - θ_hat‖}) atTop (𝓝 0))
    {p : EuclideanSpace ℝ (Fin n_p)} (hp : p ∈ C.paramSet)
    (hcont : Continuous (fun θ ↦ π.eval p θ)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun M ↦ P_meas.real
        {ω | maxPredictorActionBound C L_p hN + δ <
          ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖})
      atTop (𝓝 0) := by
  obtain ⟨ε, hε, hcont_ε⟩ := Metric.continuous_iff.mp hcont θ_hat δ hδ
  have hact := norm_piecewiseAffineAction_sub_le P C A wBase lamBase muBase regionIdx π sStar L_p
    hN hreg hbdd hquad p hp
  have hsub (M : ℕ) :
      {ω | maxPredictorActionBound C L_p hN + δ <
        ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖} ⊆
      {ω | ε ≤ ‖θ₁ M ω - θ_hat‖} := by
    intro ω hω
    change maxPredictorActionBound C L_p hN + δ <
      ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖ at hω
    by_cases hge : ε ≤ ‖θ₁ M ω - θ_hat‖
    · exact hge
    · exfalso
      have hdist : dist (θ₁ M ω) θ_hat < ε := by
        rw [dist_eq_norm]
        exact not_le.mp hge
      have heval : ‖π.eval p (θ₁ M ω) - π.eval p θ_hat‖ < δ := by
        simpa only [dist_eq_norm] using hcont_ε (θ₁ M ω) hdist
      have hact_hat : ‖π.eval p θ_hat - π.extractAction (sStar p).1‖ ≤
          maxPredictorActionBound C L_p hN := by
        rwa [hθ p hp]
      have htri : ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖ ≤
          ‖π.eval p (θ₁ M ω) - π.eval p θ_hat‖ +
            ‖π.eval p θ_hat - π.extractAction (sStar p).1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun M ↦ measureReal_mono (hsub M))
    (hcons ε hε)

/-- Complementary probability-1 formulation of `predictor_only_policy_error_in_prob` when the
estimators `θ₁ M` are measurable. -/
theorem predictor_only_policy_error_in_prob_le
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (π : ParametricPolicy n_w n_p n_u n_theta)
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_p : Fin N_s → ℝ) (hN : 0 < N_s)
    {θ_hat : EuclideanSpace ℝ (Fin n_theta)} {θ₁ : ℕ → Ω → EuclideanSpace ℝ (Fin n_theta)}
    (hmeas : ∀ M : ℕ, Measurable (θ₁ M))
    (hreg : ∀ p ∈ C.paramSet, p - C.basePoints (regionIdx p) ∈ C.regions (regionIdx p))
    (hbdd : ∀ i : Fin N_s, BddAbove ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i))
    (hquad : HasQuadraticPredictorError P C A wBase lamBase muBase sStar L_p)
    (hθ : ∀ p ∈ C.paramSet,
      π.eval p θ_hat = piecewiseAffineAction P C A wBase lamBase muBase regionIdx π p)
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun M ↦ P_meas.real {ω | ε ≤ ‖θ₁ M ω - θ_hat‖}) atTop (𝓝 0))
    {p : EuclideanSpace ℝ (Fin n_p)} (hp : p ∈ C.paramSet)
    (hcont : Continuous (fun θ ↦ π.eval p θ)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun M ↦ P_meas.real
        {ω | ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖ ≤
          maxPredictorActionBound C L_p hN + δ})
      atTop (𝓝 1) := by
  have htail := predictor_only_policy_error_in_prob P C A wBase lamBase muBase regionIdx π sStar
    L_p hN hreg hbdd hquad hθ hcons hp hcont hδ
  have hmeas_set (M : ℕ) :
      MeasurableSet
        {ω | ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖ ≤
          maxPredictorActionBound C L_p hN + δ} :=
    isClosed_Iic.measurableSet.preimage
      ((hcont.sub continuous_const).norm.measurable.comp (hmeas M))
  have hcompl (M : ℕ) :
      P_meas.real
        {ω | ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖ ≤
          maxPredictorActionBound C L_p hN + δ} =
      1 - P_meas.real
        {ω | maxPredictorActionBound C L_p hN + δ <
          ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖} := by
    have hset :
        {ω | maxPredictorActionBound C L_p hN + δ <
          ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖} =
        {ω | ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖ ≤
          maxPredictorActionBound C L_p hN + δ}ᶜ := by
      ext ω; simp [not_le]
    have hsum := measureReal_add_measureReal_compl (μ := P_meas) (hmeas_set M)
    rw [probReal_univ, ← hset] at hsum
    linarith
  simp_rw [hcompl]
  simpa only [sub_zero] using tendsto_const_nhds.sub htail

/-- **End-to-end Lipschitz-derivative Theorem 2 (`thm:MaxD`, `Eq:Errorbound0`)**: combining
`hasQuadraticPredictorError_of_lipschitzDerivative` with `predictor_only_policy_error_in_prob`, if
each perturbation region `C.regions i` is convex and bounded, inactive multipliers vanish on
`C.basePoints i + C.regions i`, each local active branch
`δ ↦ activeProjection (A i) (sStar (C.basePoints i + δ))` matches `(wBase i, lamBase i, muBase i)`
at `0`, is differentiable on `C.regions i` with sensitivity derivative at `0`, and has
`L_d i`-Lipschitz derivative on `C.regions i`, then any consistent estimator `θ₁ M → θ_hat` of a
realizing parameter `θ_hat` satisfies the in-probability policy approximation error bound with
radius `maxPredictorActionBound C (fun i ↦ (L_d i : ℝ) / 2) hN + δ`. -/
theorem predictor_only_policy_error_in_prob_of_lipschitzDerivative
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (π : ParametricPolicy n_w n_p n_u n_theta)
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_d : Fin N_s → NNReal) (hN : 0 < N_s)
    {θ_hat : EuclideanSpace ℝ (Fin n_theta)} {θ₁ : ℕ → Ω → EuclideanSpace ℝ (Fin n_theta)}
    (hconv : ∀ i : Fin N_s, Convex ℝ (C.regions i))
    (hinact : ∀ (i : Fin N_s), ∀ Δp ∈ C.regions i,
      ∀ j ∉ A i, (sStar (C.basePoints i + Δp)).2.2 j = 0)
    (hs₀ : ∀ i : Fin N_s,
      activeProjection (A i) (sStar (C.basePoints i)) =
        ofPrimalDual (A i) (wBase i) (lamBase i) (muBase i))
    (hdiff : ∀ (i : Fin N_s), ∀ Δp ∈ C.regions i,
      DifferentiableAt ℝ
        (fun δ : EuclideanSpace ℝ (Fin n_p) ↦ activeProjection (A i) (sStar (C.basePoints i + δ)))
        Δp)
    (hfderiv₀ : ∀ i : Fin N_s,
      fderiv ℝ
        (fun δ : EuclideanSpace ℝ (Fin n_p) ↦ activeProjection (A i) (sStar (C.basePoints i + δ)))
        0 =
        (sensitivityMatrix P (A i) (wBase i) (lamBase i) (muBase i)
          (C.basePoints i)).toEuclideanLin.toContinuousLinearMap)
    (hlip : ∀ i : Fin N_s,
      LipschitzOnWith (L_d i)
        (fderiv ℝ
          (fun δ : EuclideanSpace ℝ (Fin n_p) ↦ activeProjection (A i) (sStar (C.basePoints i +
            δ))))
        (C.regions i))
    (hreg : ∀ p ∈ C.paramSet, p - C.basePoints (regionIdx p) ∈ C.regions (regionIdx p))
    (hbdd : ∀ i : Fin N_s, BddAbove ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i))
    (hθ : ∀ p ∈ C.paramSet,
      π.eval p θ_hat = piecewiseAffineAction P C A wBase lamBase muBase regionIdx π p)
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun M ↦ P_meas.real {ω | ε ≤ ‖θ₁ M ω - θ_hat‖}) atTop (𝓝 0))
    {p : EuclideanSpace ℝ (Fin n_p)} (hp : p ∈ C.paramSet)
    (hcont : Continuous (fun θ ↦ π.eval p θ)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun M ↦ P_meas.real
        {ω | maxPredictorActionBound C (fun i ↦ (L_d i : ℝ) / 2) hN + δ <
          ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖})
      atTop (𝓝 0) :=
  predictor_only_policy_error_in_prob P C A wBase lamBase muBase regionIdx π sStar
    (fun i ↦ (L_d i : ℝ) / 2) hN hreg hbdd
    (hasQuadraticPredictorError_of_lipschitzDerivative P C A wBase lamBase muBase sStar L_d
      hconv hinact hs₀ hdiff hfderiv₀ hlip)
    hθ hcons hp hcont hδ

end ErrorBounds

/-- Sample-averaged empirical least-squares risk `(K : ℝ)⁻¹ * π.empiricalLSE samples targets θ`
for `Eq:LSE`. -/
@[expose] noncomputable def ParametricPolicy.normalizedEmpiricalLSE
    (π : ParametricPolicy n_w n_p n_u n_theta) {K : ℕ}
    (samples : Fin K → EuclideanSpace ℝ (Fin n_p))
    (targets : Fin K → EuclideanSpace ℝ (Fin n_u))
    (θ : EuclideanSpace ℝ (Fin n_theta)) : ℝ :=
  (K : ℝ)⁻¹ * π.empiricalLSE samples targets θ

theorem ParametricPolicy.normalizedEmpiricalLSE_def
    (π : ParametricPolicy n_w n_p n_u n_theta) {K : ℕ}
    (samples : Fin K → EuclideanSpace ℝ (Fin n_p))
    (targets : Fin K → EuclideanSpace ℝ (Fin n_u))
    (θ : EuclideanSpace ℝ (Fin n_theta)) :
    π.normalizedEmpiricalLSE samples targets θ =
      (K : ℝ)⁻¹ * π.empiricalLSE samples targets θ :=
  rfl

/-- Any exact global minimizer `θ₁ M ω` of `π.empiricalLSE` (`Eq:LSE`) is an exact (hence
approximate) maximizer of the negated normalized empirical least-squares criterion. -/
theorem isApproxMaximizer_neg_normalizedEmpiricalLSE_of_argmin
    {Ω : Type*} [MeasurableSpace Ω] (P_meas : Measure Ω)
    (π : ParametricPolicy n_w n_p n_u n_theta) {K : ℕ → ℕ}
    (samples : (M : ℕ) → Ω → Fin (K M) → EuclideanSpace ℝ (Fin n_p))
    (targets : (M : ℕ) → Ω → Fin (K M) → EuclideanSpace ℝ (Fin n_u))
    (θ_hat : EuclideanSpace ℝ (Fin n_theta))
    (θ₁ : ℕ → Ω → EuclideanSpace ℝ (Fin n_theta))
    (hargmin : ∀ (M : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin n_theta)),
      π.empiricalLSE (samples M ω) (targets M ω) (θ₁ M ω) ≤
        π.empiricalLSE (samples M ω) (targets M ω) θ) :
    IsApproxMaximizer atTop (fun _ : ℕ ↦ P_meas)
      (fun M ω θ ↦ -π.normalizedEmpiricalLSE (samples M ω) (targets M ω) θ)
      θ_hat θ₁ := by
  rw [isApproxMaximizer_iff]
  refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl, ?_, fun M ω ↦ ?_⟩
  · intro c hc
    have hemp : {ω : Ω | c ≤ (0 : ℝ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ (hge : c ≤ 0) ↦ not_lt_of_ge hge hc
    simp_rw [hemp, measureReal_empty]
    exact tendsto_const_nhds
  · rw [sub_zero, ParametricPolicy.normalizedEmpiricalLSE_def,
      ParametricPolicy.normalizedEmpiricalLSE_def, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (hargmin M ω θ_hat) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- **M-estimator LSE consistency bridge (`Eq:LSE` + `thm:MaxD`)**: if `θ_hat` is a well-separated
minimizer of the population least-squares risk `R_pop` and realizes `piecewiseAffineAction` on
`C.paramSet`, and `θ₁ M` is an approximate minimizer of `π.normalizedEmpiricalLSE` (`Eq:LSE`)
with a measurable uniform risk convergence envelope `U M → 0` in probability, then `θ₁ M` is
consistent for `θ_hat` and satisfies the in-probability policy error bound `Eq:Errorbound0`. -/
theorem predictor_only_policy_error_of_wellSeparated_lse
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (P : ParametricNLP n_w n_p n_c n_g) (C : SampleRegionCover n_p N_s)
    (A : Fin N_s → Finset (Fin n_g)) (wBase : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lamBase : Fin N_s → (Fin n_c → ℝ)) (muBase : Fin N_s → (Fin n_g → ℝ))
    (regionIdx : EuclideanSpace ℝ (Fin n_p) → Fin N_s)
    (π : ParametricPolicy n_w n_p n_u n_theta)
    (sStar : EuclideanSpace ℝ (Fin n_p) → PrimalDual n_w n_c n_g)
    (L_p : Fin N_s → ℝ) (hN : 0 < N_s) {K : ℕ → ℕ}
    {samples : (M : ℕ) → Ω → Fin (K M) → EuclideanSpace ℝ (Fin n_p)}
    {targets : (M : ℕ) → Ω → Fin (K M) → EuclideanSpace ℝ (Fin n_u)}
    {R_pop : EuclideanSpace ℝ (Fin n_theta) → ℝ}
    {θ_hat : EuclideanSpace ℝ (Fin n_theta)} {θ₁ : ℕ → Ω → EuclideanSpace ℝ (Fin n_theta)}
    {U : ℕ → Ω → ℝ}
    (hreg : ∀ p ∈ C.paramSet, p - C.basePoints (regionIdx p) ∈ C.regions (regionIdx p))
    (hbdd : ∀ i : Fin N_s, BddAbove ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i))
    (hquad : HasQuadraticPredictorError P C A wBase lamBase muBase sStar L_p)
    (hθ : ∀ p ∈ C.paramSet,
      π.eval p θ_hat = piecewiseAffineAction P C A wBase lamBase muBase regionIdx π p)
    (hsep : IsWellSeparatedMaximizer (fun θ ↦ -R_pop θ) θ_hat)
    (hmax : IsApproxMaximizer atTop (fun _ : ℕ ↦ P_meas)
      (fun M ω θ ↦ -π.normalizedEmpiricalLSE (samples M ω) (targets M ω) θ)
      θ_hat θ₁)
    (hU_meas : ∀ M : ℕ, Measurable (U M))
    (hU_bound : ∀ (M : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin n_theta)),
      |π.normalizedEmpiricalLSE (samples M ω) (targets M ω) θ - R_pop θ| ≤ U M ω)
    (hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun M ↦ P_meas.real {ω | c ≤ U M ω}) atTop (𝓝 0))
    {p : EuclideanSpace ℝ (Fin n_p)} (hp : p ∈ C.paramSet)
    (hcont : Continuous (fun θ ↦ π.eval p θ)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun M ↦ P_meas.real
        {ω | maxPredictorActionBound C L_p hN + δ <
          ‖π.eval p (θ₁ M ω) - π.extractAction (sStar p).1‖})
      atTop (𝓝 0) := by
  have hU_bound_neg :
      ∀ (M : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin n_theta)),
        |-π.normalizedEmpiricalLSE (samples M ω) (targets M ω) θ - (-R_pop θ)| ≤ U M ω := by
    intro M ω θ
    rw [neg_sub_neg, abs_sub_comm]
    exact hU_bound M ω θ
  have hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun M ↦ P_meas.real {ω | ε ≤ ‖θ₁ M ω - θ_hat‖}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [dist_eq_norm] using
      tendsto_measureReal_dist_ge_of_isApproxMaximizer hsep hmax hU_meas hU_bound_neg hU_tend hε
  exact predictor_only_policy_error_in_prob P C A wBase lamBase muBase regionIdx π sStar L_p
    hN hreg hbdd hquad hθ hcons hp hcont hδ

end TheoremTwo

end Papers.arxiv_2303_05607
