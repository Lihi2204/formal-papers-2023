module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.EulerLagrangeDerivation

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothness Infrastructure, Proposition 2.3 (Noether Identity), and Appendix B (B.9)–(B.10)

This module establishes analyticity and $C^n$-regularity for the universal Poisson gauge model
matrices `universalGamma` and `universalRho`, differentiability and $C^n$-regularity for
`covFieldStrength`, `covFieldStrengthUp`, `covDeriv`, and `covEOM`, Proposition 2.3 transforming
the Euler-Lagrange Noether identity (2.14) into the gauge-covariant identity (2.15), and the
Seiberg-Witten invariance of Eq. (2.19) in Appendix B (Eqs. (B.9)–(B.10)).

## Main declarations

* `Papers.«arxiv-2304.04857».contDiffAt_universalGamma` and
  `Papers.«arxiv-2304.04857».contDiff_universalRho`: Smoothness ($C^n$ for all
  $n \in \mathbb{N}^\infty_\omega$) of `universalGamma sc` on `universalDomain sc` and of
  `universalRho sc` globally.
* `Papers.«arxiv-2304.04857».contDiffAt_covFieldStrength`,
  `Papers.«arxiv-2304.04857».contDiffAt_covFieldStrengthUp`,
  `Papers.«arxiv-2304.04857».differentiableAt_covDeriv`, and
  `Papers.«arxiv-2304.04857».differentiableAt_covEOM`: Higher-order regularity and
  differentiability propagation from $(A, \gamma, \rho)$ to $\mathcal{F}_{ab}$, $\mathcal{F}^{ab}$,
  $\mathcal{D}_a \psi$, and $\mathcal{E}_C^a$.
* `Papers.«arxiv-2304.04857».eulerLagrangeNoetherLHS`,
  `Papers.«arxiv-2304.04857».covariantNoetherLHS`,
  `Papers.«arxiv-2304.04857».eulerLagrangeNoetherLHS_eq_covariantNoetherLHS`, and
  `Papers.«arxiv-2304.04857».eulerLagrangeNoether_iff_covariantNoether_universal`: Proposition 2.3
  (Eqs. (2.14) and (2.15)).
* `Papers.«arxiv-2304.04857».appendixB_gamma_rho_div_eq_sw` and
  `Papers.«arxiv-2304.04857».appendixB_div_swTransformed_gamma_rho`: Appendix B, Eqs.
  (B.9)–(B.10) (lines 945–954), invariance of Eq. (2.19) under Seiberg-Witten maps.

## Source correspondence

* Section 2.1.1, Proposition 2.3, Eqs. (2.14)–(2.15)
  (lines 382–414): `eulerLagrangeNoetherLHS`, `covariantNoetherLHS`,
  `eulerLagrangeNoetherLHS_eq_covariantNoetherLHS`, `eulerLagrangeNoether_iff_covariantNoether`,
  `eulerLagrangeNoether_iff_covariantNoether_universal`
* Appendix B, Eqs. (B.9)–(B.10) (lines 945–954):
  `appendixB_gamma_rho_div_eq_sw`, `appendixB_div_swTransformed_gamma_rho`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section SmoothnessInfrastructure

variable {d : ℕ}

section MatrixPowerSeriesSmoothness

open scoped Matrix.Norms.Operator

private lemma norm_matrix_eq_matInfNorm (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ = matInfNorm M := by
  rw [Matrix.linfty_opNorm_def, matInfNorm_def]

private noncomputable def adjMatrixCLM (sc : LieStructureConstants d) :
    (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin d,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).smulRight
      (adjBasisMatrix sc k)

private lemma adjMatrixCLM_apply (sc : LieStructureConstants d) (A : Fin d → ℝ) :
    adjMatrixCLM sc A = adjMatrix sc A := by
  rw [adjMatrix_eq_sum_adjBasisMatrix, adjMatrixCLM]
  simp only [FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

private noncomputable def entryCLM (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun M ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm M i j)

private lemma entryCLM_apply (i j : Fin d) (M : Matrix (Fin d) (Fin d) ℝ) :
    entryCLM i j M = M i j := rfl

private lemma analyticAt_ofScalars_entry {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    (c : ℕ → ℝ) (f : E →L[ℝ] ℝ) (r : NNReal)
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * (r : ℝ) ^ n)
    {M : E} (hM : ‖M‖ < r) :
    AnalyticAt ℝ (fun N : E ↦ ∑' n : ℕ, f (c n • N ^ n)) M := by
  let p := FormalMultilinearSeries.ofScalars E c
  let q := f.compFormalMultilinearSeries p
  have hp_summable : Summable fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n := by
    rw [← summable_nat_add_iff 1]
    have hs1 : Summable fun n : ℕ ↦ ‖c (n + 1)‖ * (r : ℝ) ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr hs
    refine .of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))
      (fun n ↦ ?_) hs1
    exact mul_le_mul_of_nonneg_right
      (FormalMultilinearSeries.ofScalars_norm_le E c (n + 1) (Nat.succ_pos n))
      (pow_nonneg r.coe_nonneg _)
  have hr_le : (r : ENNReal) ≤ q.radius :=
    (p.le_radius_of_summable_norm hp_summable).trans
      (p.radius_le_radius_continuousLinearMap_comp f)
  have hmem : M ∈ Metric.eball (0 : E) q.radius := by
    rw [Metric.mem_eball, edist_nndist, nndist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hM) hr_le
  have han_q : AnalyticAt ℝ q.sum M := q.analyticOnNhd M hmem
  have hfun : q.sum = fun N : E ↦ ∑' n : ℕ, f (c n • N ^ n) := by
    ext N
    simp only [FormalMultilinearSeries.sum, q, p,
      ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      FormalMultilinearSeries.ofScalars_apply_eq]
  rwa [← hfun]

private lemma analyticAt_matrixPowerSeries_entry (sc : LieStructureConstants d)
    (c : ℕ → ℝ) (i j : Fin d) (r : NNReal)
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * (r : ℝ) ^ n)
    {A : Fin d → ℝ} (hA : matInfNorm (adjMatrix sc A) < r) :
    AnalyticAt ℝ (fun A' : Fin d → ℝ ↦ ∑' n : ℕ, c n * ((adjMatrix sc A') ^ n) i j) A := by
  have hnorm : ‖adjMatrixCLM sc A‖ < r := by
    rw [adjMatrixCLM_apply, norm_matrix_eq_matInfNorm]
    exact hA
  have han_q := analyticAt_ofScalars_entry c (entryCLM i j) r hs hnorm
  have han_comp := han_q.compContinuousLinearMap (u := adjMatrixCLM sc)
  have hfun :
      (fun A' : Fin d → ℝ ↦ ∑' n : ℕ, c n * ((adjMatrix sc A') ^ n) i j) =
        (fun N : Matrix (Fin d) (Fin d) ℝ ↦ ∑' n : ℕ, entryCLM i j (c n • N ^ n)) ∘
          adjMatrixCLM sc := by
    ext A'
    simp only [Function.comp_apply, adjMatrixCLM_apply, entryCLM_apply, Matrix.smul_apply,
      smul_eq_mul]
  rw [hfun]
  exact han_comp

end MatrixPowerSeriesSmoothness

/-- For every `i j : Fin d`, the `(i, j)` entry of `universalGamma sc` is $C^n$-smooth
(for all $n : \mathbb{N}^\infty_\omega$) at every $A \in \mathrm{universalDomain}(sc)$. -/
theorem contDiffAt_universalGamma (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) (n : WithTop ℕ∞) (i j : Fin d) :
    ContDiffAt ℝ n (fun A' : Fin d → ℝ ↦ universalGamma sc A' i j) A := by
  rw [mem_universalDomain_iff] at hA
  let R : ℝ := (matInfNorm (adjMatrix sc A) + 2 * Real.pi) / 2
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    have h0 := matInfNorm_nonneg (adjMatrix sc A)
    have hpi := Real.pi_pos
    linarith
  let r : NNReal := ⟨R, hR_nn⟩
  have hA_lt : matInfNorm (adjMatrix sc A) < r := by
    change matInfNorm (adjMatrix sc A) < (matInfNorm (adjMatrix sc A) + 2 * Real.pi) / 2
    linarith
  have hr_lt : (r : ℝ) < 2 * Real.pi := by
    change (matInfNorm (adjMatrix sc A) + 2 * Real.pi) / 2 < 2 * Real.pi
    linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hratio_nn : 0 ≤ (r : ℝ) / (2 * Real.pi) := div_nonneg r.coe_nonneg hpi.le
  have hratio_lt : (r : ℝ) / (2 * Real.pi) < 1 := (div_lt_one hpi).mpr hr_lt
  have hs : Summable fun m : ℕ ↦ ‖universalSeriesCoeff m‖ * (r : ℝ) ^ m := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hratio_nn hratio_lt).mul_left 4)
    rw [Real.norm_eq_abs, div_pow]
    calc
      |universalSeriesCoeff m| * (r : ℝ) ^ m
        ≤ (4 / (2 * Real.pi) ^ m) * (r : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (abs_universalSeriesCoeff_le m) (by positivity)
      _ = 4 * ((r : ℝ) ^ m / (2 * Real.pi) ^ m) := by ring
  have han := analyticAt_matrixPowerSeries_entry sc universalSeriesCoeff i j r hs hA_lt
  have hfun :
      (fun A' : Fin d → ℝ ↦ universalGamma sc A' i j) =
        fun A' ↦ ∑' m : ℕ, universalSeriesCoeff m * ((adjMatrix sc A') ^ m) i j := by
    ext A'; simp [universalGamma_apply]
  rw [hfun]
  exact han.contDiffAt

/-- For every `i j : Fin d`, the `(i, j)` entry of `universalRho sc` is globally $C^n$-smooth
(for all $n : \mathbb{N}^\infty_\omega$) on $\mathbb{R}^d$. -/
theorem contDiff_universalRho (sc : LieStructureConstants d) (n : WithTop ℕ∞) (i j : Fin d) :
    ContDiff ℝ n (fun A' : Fin d → ℝ ↦ universalRho sc A' i j) := by
  rw [contDiff_iff_contDiffAt]
  intro A
  let r : NNReal := ⟨matInfNorm (adjMatrix sc A) + 1, by
    linarith [matInfNorm_nonneg (adjMatrix sc A)]⟩
  have hA_lt : matInfNorm (adjMatrix sc A) < r := by
    change matInfNorm (adjMatrix sc A) < matInfNorm (adjMatrix sc A) + 1
    linarith
  have hs : Summable fun m : ℕ ↦ ‖universalRhoCoeff m‖ * (r : ℝ) ^ m := by
    have hexp : Summable fun m : ℕ ↦ (r : ℝ) ^ m / (Nat.factorial m : ℝ) := by
      simpa only [div_eq_mul_inv, mul_comm] using
        (NormedSpace.expSeries_div_hasSum_exp (x := (r : ℝ))).summable
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hexp
    rw [Real.norm_eq_abs, abs_of_nonneg (universalRhoCoeff_nonneg m)]
    calc
      universalRhoCoeff m * (r : ℝ) ^ m
        ≤ (1 / (Nat.factorial m : ℝ)) * (r : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (universalRhoCoeff_le_inv_factorial m) (by positivity)
      _ = (r : ℝ) ^ m / (Nat.factorial m : ℝ) := by ring
  have han := analyticAt_matrixPowerSeries_entry sc universalRhoCoeff i j r hs hA_lt
  have hfun :
      (fun A' : Fin d → ℝ ↦ universalRho sc A' i j) =
        fun A' ↦ ∑' m : ℕ, universalRhoCoeff m * ((adjMatrix sc A') ^ m) i j := by
    ext A'; simp [universalRho_apply]
  rw [hfun]
  exact han.contDiffAt

/-- Pointwise $C^n$-smoothness of `universalRho sc`. -/
theorem contDiffAt_universalRho (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (n : WithTop ℕ∞) (i j : Fin d) :
    ContDiffAt ℝ n (fun A' : Fin d → ℝ ↦ universalRho sc A' i j) A :=
  (contDiff_universalRho sc n i j).contDiffAt

/-- If $f$ is $C^{n+1}$ at $x$, then every partial derivative $\partial_i f$ is $C^n$ at $x$. -/
theorem contDiffAt_partialDeriv {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ (n + 1) f x) (i : Fin d) :
    ContDiffAt ℝ n (partialDeriv i f) x := by
  have hfun : partialDeriv i f = fun y ↦ fderiv ℝ f y (Pi.single i (1 : ℝ)) := by
    ext y; exact Dynamics.partialDeriv_apply i f y
  rw [hfun]
  exact hf.fderiv_right_succ.clm_apply contDiffAt_const

/-- The Lie-Poisson bivector $\Theta^{ab}(x) = f^{ab}_c x^c$ is $C^n$-smooth for every $n$. -/
theorem contDiffAt_liePoissonBivector (sc : LieStructureConstants d)
    (a b : Fin d) (n : WithTop ℕ∞) (x : Fin d → ℝ) :
    ContDiffAt ℝ n (fun y ↦ liePoissonBivector sc y a b) x := by
  have hfun : (fun y : Fin d → ℝ ↦ liePoissonBivector sc y a b) =
      fun y ↦ ∑ c : Fin d, sc.f a b c * y c := by
    ext y; exact liePoissonBivector_apply sc y a b
  rw [hfun]
  exact ContDiffAt.sum fun c _ ↦
    contDiffAt_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) c).contDiff.contDiffAt

/-- If $\gamma, \rho$ are $C^n$ at $A(x)$ and $A$ is $C^{n+1}$ at $x$, then the deformed field
strength $\mathcal{F}_{ab}$ is $C^n$ at $x$. -/
theorem contDiffAt_covFieldStrength (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (n : WithTop ℕ∞)
    (hγ : ∀ r s : Fin d, ContDiffAt ℝ n (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, ContDiffAt ℝ n (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ (n + 1) (fun y ↦ A y i) x)
    (a b : Fin d) :
    ContDiffAt ℝ n (fun y ↦ covFieldStrength sc γ ρ A y a b) x := by
  have hA_c : ContDiffAt ℝ n A x :=
    (contDiffAt_pi.mpr hA).of_le le_self_add
  have hγA : ∀ l m : Fin d, ContDiffAt ℝ n (fun y ↦ γ (A y) l m) x :=
    fun l m ↦ (hγ l m).comp x hA_c
  have hρA : ∀ m c : Fin d, ContDiffAt ℝ n (fun y ↦ ρ (A y) m c) x :=
    fun m c ↦ (hρ m c).comp x hA_c
  have hdA : ∀ l m : Fin d, ContDiffAt ℝ n (partialDeriv l (fun z ↦ A z m)) x :=
    fun l m ↦ contDiffAt_partialDeriv (hA m) l
  have hfun :
      (fun y ↦ covFieldStrength sc γ ρ A y a b) =
        fun y ↦ ∑ m : Fin d, ∑ n' : Fin d,
          ρ (A y) m a * ρ (A y) n' b *
            ((∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n') y) -
              (∑ l : Fin d, γ (A y) l n' * partialDeriv l (fun z ↦ A z m) y) +
              ∑ r : Fin d, ∑ s : Fin d,
                liePoissonBivector sc y r s *
                  partialDeriv r (fun z ↦ A z m) y *
                  partialDeriv s (fun z ↦ A z n') y) := by
    ext y
    simp only [covFieldStrength_def, liePoissonBracket_apply, liePoissonBivector_apply]
  rw [hfun]
  refine ContDiffAt.sum fun m _ ↦ ContDiffAt.sum fun n' _ ↦
    ((hρA m a).mul (hρA n' b)).mul ?_
  refine ((ContDiffAt.sum fun l _ ↦ (hγA l m).mul (hdA l n')).sub
    (ContDiffAt.sum fun l _ ↦ (hγA l n').mul (hdA l m))).add
    (ContDiffAt.sum fun r _ ↦ ContDiffAt.sum fun s _ ↦ ?_)
  exact ((contDiffAt_liePoissonBivector sc r s n x).mul (hdA r m)).mul (hdA s n')

/-- If $\gamma, \rho$ are $C^n$ at $A(x)$ and $A$ is $C^{n+1}$ at $x$, then the raised deformed
field strength $\mathcal{F}^{ab}$ is $C^n$ at $x$. -/
theorem contDiffAt_covFieldStrengthUp (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (n : WithTop ℕ∞)
    (hγ : ∀ r s : Fin d, ContDiffAt ℝ n (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, ContDiffAt ℝ n (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ (n + 1) (fun y ↦ A y i) x)
    (a b : Fin d) :
    ContDiffAt ℝ n (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x := by
  have hfun : (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) =
      fun y ↦ ∑ c : Fin d, ∑ d' : Fin d, η a c * η b d' * covFieldStrength sc γ ρ A y c d' := by
    ext y; exact covFieldStrengthUp_def sc η γ ρ A y a b
  rw [hfun]
  exact ContDiffAt.sum fun c _ ↦ ContDiffAt.sum fun d' _ ↦
    contDiffAt_const.mul (contDiffAt_covFieldStrength sc γ ρ A x n hγ hρ hA c d')

/-- Pointwise differentiability of $\mathcal{F}_{ab}$ from differentiability of $\gamma, \rho$ at
$A(x)$ and $C^2$-regularity of $A$ at $x$. -/
theorem differentiableAt_covFieldStrength (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (a b : Fin d) :
    DifferentiableAt ℝ (fun y ↦ covFieldStrength sc γ ρ A y a b) x := by
  have hA_diff : DifferentiableAt ℝ A x :=
    differentiableAt_pi.mpr fun i ↦ (hA i).differentiableAt (by simp)
  have hγA : ∀ l m : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) l m) x :=
    fun l m ↦ (hγ l m).comp x hA_diff
  have hρA : ∀ m c : Fin d, DifferentiableAt ℝ (fun y ↦ ρ (A y) m c) x :=
    fun m c ↦ (hρ m c).comp x hA_diff
  have hdA : ∀ l m : Fin d, DifferentiableAt ℝ (partialDeriv l (fun z ↦ A z m)) x :=
    fun l m ↦ Dynamics.differentiableAt_partialDeriv (hA m) l
  have hfun :
      (fun y ↦ covFieldStrength sc γ ρ A y a b) =
        fun y ↦ ∑ m : Fin d, ∑ n' : Fin d,
          ρ (A y) m a * ρ (A y) n' b *
            ((∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n') y) -
              (∑ l : Fin d, γ (A y) l n' * partialDeriv l (fun z ↦ A z m) y) +
              ∑ r : Fin d, ∑ s : Fin d,
                liePoissonBivector sc y r s *
                  partialDeriv r (fun z ↦ A z m) y *
                  partialDeriv s (fun z ↦ A z n') y) := by
    ext y
    simp only [covFieldStrength_def, liePoissonBracket_apply, liePoissonBivector_apply]
  rw [hfun]
  refine DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun n' _ ↦
    ((hρA m a).fun_mul (hρA n' b)).fun_mul ?_
  refine ((DifferentiableAt.fun_sum fun l _ ↦ (hγA l m).fun_mul (hdA l n')).fun_sub
    (DifferentiableAt.fun_sum fun l _ ↦ (hγA l n').fun_mul (hdA l m))).fun_add
    (DifferentiableAt.fun_sum fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ ?_)
  exact ((differentiableAt_liePoissonBivector sc r s x).fun_mul (hdA r m)).fun_mul (hdA s n')

/-- Pointwise differentiability of $\mathcal{F}^{ab}$ from differentiability of $\gamma, \rho$ at
$A(x)$ and $C^2$-regularity of $A$ at $x$. -/
theorem differentiableAt_covFieldStrengthUp (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (a b : Fin d) :
    DifferentiableAt ℝ (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x := by
  have hfun : (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) =
      fun y ↦ ∑ c : Fin d, ∑ d' : Fin d, η a c * η b d' * covFieldStrength sc γ ρ A y c d' := by
    ext y; exact covFieldStrengthUp_def sc η γ ρ A y a b
  rw [hfun]
  exact DifferentiableAt.fun_sum fun c _ ↦ DifferentiableAt.fun_sum fun d' _ ↦
    (differentiableAt_const _).mul (differentiableAt_covFieldStrength sc γ ρ A x hγ hρ hA c d')

/-- Pointwise differentiability of $\mathcal{D}_a \psi$ from differentiability of $\gamma, \rho$ at
$A(x)$ and $C^2$-regularity of $A$ and $\psi$ at $x$. -/
theorem differentiableAt_covDeriv (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a : Fin d) (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (hψ : ContDiffAt ℝ 2 ψ x) :
    DifferentiableAt ℝ (covDeriv sc γ ρ A a ψ) x := by
  have hA_diff : DifferentiableAt ℝ A x :=
    differentiableAt_pi.mpr fun i ↦ (hA i).differentiableAt (by simp)
  have hγA : ∀ l m : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) l m) x :=
    fun l m ↦ (hγ l m).comp x hA_diff
  have hρA : ∀ m c : Fin d, DifferentiableAt ℝ (fun y ↦ ρ (A y) m c) x :=
    fun m c ↦ (hρ m c).comp x hA_diff
  have hdA : ∀ l m : Fin d, DifferentiableAt ℝ (partialDeriv l (fun z ↦ A z m)) x :=
    fun l m ↦ Dynamics.differentiableAt_partialDeriv (hA m) l
  have hdψ : ∀ l : Fin d, DifferentiableAt ℝ (partialDeriv l ψ) x :=
    fun l ↦ Dynamics.differentiableAt_partialDeriv hψ l
  have hfun :
      covDeriv sc γ ρ A a ψ = fun y ↦ ∑ m : Fin d, ρ (A y) m a *
        ((∑ l : Fin d, γ (A y) l m * partialDeriv l ψ y) +
          ∑ r : Fin d, ∑ s : Fin d,
            liePoissonBivector sc y r s * partialDeriv r (fun z ↦ A z m) y *
              partialDeriv s ψ y) := by
    ext y
    simp only [covDeriv_def, liePoissonBracket_apply, liePoissonBivector_apply]
  rw [hfun]
  refine DifferentiableAt.fun_sum fun m _ ↦ (hρA m a).fun_mul ?_
  refine (DifferentiableAt.fun_sum fun l _ ↦ (hγA l m).fun_mul (hdψ l)).fun_add
    (DifferentiableAt.fun_sum fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ ?_)
  exact ((differentiableAt_liePoissonBivector sc r s x).fun_mul (hdA r m)).fun_mul (hdψ s)

/-- Pointwise differentiability of $\mathcal{D}_c \mathcal{F}^{ca}$ when $\gamma, \rho$ are $C^2$
at $A(x)$ and $A$ is $C^3$ at $x$. -/
theorem differentiableAt_covDeriv_covFieldStrengthUp (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A y i) x)
    (c a : Fin d) :
    DifferentiableAt ℝ (covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a)) x := by
  have hγ_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x) :=
    fun r s ↦ (hγ r s).differentiableAt (by simp)
  have hρ_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x) :=
    fun r s ↦ (hρ r s).differentiableAt (by simp)
  have hA_c2 : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x :=
    fun i ↦ (hA i).of_le (by norm_num)
  have hFUp_c2 : ContDiffAt ℝ 2 (fun y ↦ covFieldStrengthUp sc η γ ρ A y c a) x :=
    contDiffAt_covFieldStrengthUp sc η γ ρ A x 2 hγ hρ
      (fun i ↦ by simpa [show (2 : WithTop ℕ∞) + 1 = 3 from by norm_num] using hA i) c a
  exact differentiableAt_covDeriv sc γ ρ A c _ x hγ_diff hρ_diff hA_c2 hFUp_c2

/-- Pointwise differentiability of the covariant equations of motion $\mathcal{E}_C^a$ when
$\gamma, \rho$ are $C^2$ at $A(x)$ and $A$ is $C^3$ at $x$. -/
theorem differentiableAt_covEOM (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A y i) x)
    (a : Fin d) :
    DifferentiableAt ℝ (fun y ↦ covEOM sc η γ ρ A y a) x := by
  have hγ_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x) :=
    fun r s ↦ (hγ r s).differentiableAt (by simp)
  have hρ_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x) :=
    fun r s ↦ (hρ r s).differentiableAt (by simp)
  have hA_c2 : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x :=
    fun i ↦ (hA i).of_le (by norm_num)
  have hF_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun y ↦ covFieldStrength sc γ ρ A y r s) x :=
    fun r s ↦ differentiableAt_covFieldStrength sc γ ρ A x hγ_diff hρ_diff hA_c2 r s
  have hFUp_diff : ∀ r s : Fin d,
      DifferentiableAt ℝ (fun y ↦ covFieldStrengthUp sc η γ ρ A y r s) x :=
    fun r s ↦ differentiableAt_covFieldStrengthUp sc η γ ρ A x hγ_diff hρ_diff hA_c2 r s
  have hfun :
      (fun y ↦ covEOM sc η γ ρ A y a) =
        fun y ↦ (∑ c : Fin d,
            covDeriv sc γ ρ A c (fun z ↦ covFieldStrengthUp sc η γ ρ A z c a) y) +
          (1 / 2 : ℝ) *
            (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A y d' e * sc.f d' e b *
                covFieldStrengthUp sc η γ ρ A y a b) -
          (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A y d' e * sc.f a e b *
              covFieldStrengthUp sc η γ ρ A y d' b) := by
    ext y; exact covEOM_def sc η γ ρ A y a
  rw [hfun]
  refine ((DifferentiableAt.fun_sum fun c _ ↦
      differentiableAt_covDeriv_covFieldStrengthUp sc η γ ρ A x hγ hρ hA c a).fun_add
    ((differentiableAt_const _).mul (DifferentiableAt.fun_sum fun b _ ↦
      DifferentiableAt.fun_sum fun d' _ ↦ DifferentiableAt.fun_sum fun e _ ↦
        ((hF_diff d' e).fun_mul (differentiableAt_const _)).fun_mul (hFUp_diff a b)))).fun_sub
    (DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun d' _ ↦
      DifferentiableAt.fun_sum fun e _ ↦
        ((hF_diff d' e).fun_mul (differentiableAt_const _)).fun_mul (hFUp_diff d' b))

end SmoothnessInfrastructure

section Prop3NoetherIdentity

variable {d : ℕ}

/-- The left-hand side of the Euler-Lagrange Noether identity (Eq. (2.14), line 385):
$\partial_l (\mathcal{E}_{EL}^a \gamma^l_a(A)) + \{A_a, \mathcal{E}_{EL}^a\}$. -/
noncomputable def eulerLagrangeNoetherLHS (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  (∑ a : Fin d, ∑ l : Fin d,
      partialDeriv l (fun y ↦ eulerLagrangeEOM sc η γ ρ A y a * γ (A y) l a) x) +
    ∑ a : Fin d,
      liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ eulerLagrangeEOM sc η γ ρ A y a) x

lemma eulerLagrangeNoetherLHS_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    eulerLagrangeNoetherLHS sc η γ ρ A x =
      (∑ a : Fin d, ∑ l : Fin d,
          partialDeriv l (fun y ↦ eulerLagrangeEOM sc η γ ρ A y a * γ (A y) l a) x) +
        ∑ a : Fin d,
          liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ eulerLagrangeEOM sc η γ ρ A y a) x := by
  rw [eulerLagrangeNoetherLHS]

/-- The left-hand side of the gauge-covariant Noether identity (Eq. (2.15),
line 389): $\mathcal{D}_a \mathcal{E}_C^a - \frac{1}{2} f^{rt}_b \mathcal{F}_{rt}
\mathcal{E}_C^b$. -/
noncomputable def covariantNoetherLHS (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ covEOM sc η γ ρ A y a) x) -
    (1 / 2 : ℝ) *
      ∑ b : Fin d, ∑ r : Fin d, ∑ t : Fin d,
        sc.f r t b * covFieldStrength sc γ ρ A x r t * covEOM sc η γ ρ A x b

lemma covariantNoetherLHS_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    covariantNoetherLHS sc η γ ρ A x =
      (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ covEOM sc η γ ρ A y a) x) -
        (1 / 2 : ℝ) *
          ∑ b : Fin d, ∑ r : Fin d, ∑ t : Fin d,
            sc.f r t b * covFieldStrength sc γ ρ A x r t * covEOM sc η γ ρ A x b := by
  rw [covariantNoetherLHS]

/-- Proposition 2.3 (lines 382–414): under admissible Lagrangian assumptions on an
open domain $U \ni A(x)$, the Euler-Lagrange Noether identity left-hand side (2.14) equals
the gauge-covariant Noether expression (2.15):
$\partial_l(\mathcal{E}_{EL}^a \gamma^l_a) + \{A_a, \mathcal{E}_{EL}^a\} =
\mathcal{D}_a \mathcal{E}_C^a - \frac{1}{2} f^{rt}_b \mathcal{F}_{rt} \mathcal{E}_C^b$. -/
theorem eulerLagrangeNoetherLHS_eq_covariantNoetherLHS (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ p q : Fin d, η p q = η q p)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (h_div : IsBivectorDivergenceFree (liePoissonBivector sc))
    (h2 : SecondMasterEquationOn U γ ρ)
    (hB : ∀ B ∈ U, ∀ b l q : Fin d, bianchiTensorB ρ ρInv B b l q = sc.f l q b)
    (h_inv : ∀ B ∈ U, ρInv B * ρ B = 1)
    (hγ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A y i) x) :
    eulerLagrangeNoetherLHS sc η γ ρ A x = covariantNoetherLHS sc η γ ρ A x := by
  have hA_c3 : ContDiffAt ℝ 3 A x := contDiffAt_pi.mpr hA
  have hA_cont : ContinuousAt A x := hA_c3.continuousAt
  have hγ_near : ∀ r s : Fin d, ∀ᶠ B in nhds (A x), ContDiffAt ℝ 2 (fun A' ↦ γ A' r s) B :=
    fun r s ↦ (hγ r s).eventually (by simp)
  have hρ_near : ∀ r s : Fin d, ∀ᶠ B in nhds (A x), ContDiffAt ℝ 2 (fun A' ↦ ρ A' r s) B :=
    fun r s ↦ (hρ r s).eventually (by simp)
  have hA_near : ∀ i : Fin d, ∀ᶠ y in nhds x, ContDiffAt ℝ 3 (fun z ↦ A z i) y :=
    fun i ↦ (hA i).eventually (by simp)
  have h_mem_near : ∀ᶠ y in nhds x, A y ∈ U :=
    hA_cont.preimage_mem_nhds (hU.mem_nhds hAx)
  have hγ_near_y : ∀ᶠ y in nhds x, ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ γ A' r s) (A y) :=
    Filter.eventually_all.mpr fun r ↦ Filter.eventually_all.mpr fun s ↦
      hA_cont.eventually (hγ_near r s)
  have hρ_near_y : ∀ᶠ y in nhds x, ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ ρ A' r s) (A y) :=
    Filter.eventually_all.mpr fun r ↦ Filter.eventually_all.mpr fun s ↦
      hA_cont.eventually (hρ_near r s)
  have hA_near_y : ∀ᶠ y in nhds x, ∀ i : Fin d, ContDiffAt ℝ 3 (fun z ↦ A z i) y :=
    Filter.eventually_all.mpr hA_near
  have hEL_near :
      ∀ᶠ y in nhds x, ∀ a : Fin d,
        eulerLagrangeEOM sc η γ ρ A y a = ∑ b : Fin d, ρ (A y) a b * covEOM sc η γ ρ A y b := by
    filter_upwards [h_mem_near, hγ_near_y, hρ_near_y, hA_near_y] with y hyU hyγ hyρ hyA a
    exact eulerLagrangeEOM_eq_covEOM sc η hη γ ρ ρInv A y hyU h_div h2
      (hB (A y) hyU) (h_inv (A y) hyU)
      (fun r s ↦ (hyγ r s).differentiableAt (by simp))
      (fun r s ↦ (hyρ r s).differentiableAt (by simp))
      (fun i ↦ (hyA i).of_le (by norm_num)) a
  have hA_diff : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ A y s) x :=
    fun s ↦ (hA s).differentiableAt (by simp)
  have hγ_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x) :=
    fun r s ↦ (hγ r s).differentiableAt (by simp)
  have hρ_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x) :=
    fun r s ↦ (hρ r s).differentiableAt (by simp)
  have hγA_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) r s) x :=
    fun r s ↦ (hγ_diff r s).comp x (differentiableAt_pi.mpr hA_diff)
  have hρA_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun y ↦ ρ (A y) r s) x :=
    fun r s ↦ (hρ_diff r s).comp x (differentiableAt_pi.mpr hA_diff)
  have hEC_diff : ∀ b : Fin d, DifferentiableAt ℝ (fun y ↦ covEOM sc η γ ρ A y b) x :=
    fun b ↦ differentiableAt_covEOM sc η γ ρ A x hγ hρ hA b
  have h_pd_term :
      ∀ a l : Fin d,
        partialDeriv l (fun y ↦ eulerLagrangeEOM sc η γ ρ A y a * γ (A y) l a) x =
          ∑ b : Fin d,
            (partialDeriv l (fun y ↦ covEOM sc η γ ρ A y b) x *
                (γ (A x) l a * ρ (A x) a b) +
              covEOM sc η γ ρ A x b *
                partialDeriv l (fun y ↦ γ (A y) l a * ρ (A y) a b) x) := by
    intro a l
    have h_ev :
        (fun y ↦ eulerLagrangeEOM sc η γ ρ A y a * γ (A y) l a) =ᶠ[nhds x]
          fun y ↦ ∑ b : Fin d, covEOM sc η γ ρ A y b * (γ (A y) l a * ρ (A y) a b) := by
      filter_upwards [hEL_near] with y hy
      rw [hy a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [Dynamics.partialDeriv_congr_eventuallyEq l h_ev]
    rw [Dynamics.partialDeriv_finset_sum Finset.univ l
      (fun b _ ↦ (hEC_diff b).fun_mul ((hγA_diff l a).fun_mul (hρA_diff a b)))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact Dynamics.partialDeriv_mul l (hEC_diff b) ((hγA_diff l a).fun_mul (hρA_diff a b))
  have h_pb_term :
      ∀ a : Fin d,
        liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ eulerLagrangeEOM sc η γ ρ A y a) x =
          ∑ b : Fin d,
            (ρ (A x) a b *
                liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ covEOM sc η γ ρ A y b) x +
              liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ρ (A y) a b) x *
                covEOM sc η γ ρ A x b) := by
    intro a
    have h_pd_ev :
        ∀ j : Fin d,
          partialDeriv j (fun y ↦ eulerLagrangeEOM sc η γ ρ A y a) x =
            partialDeriv j (fun y ↦ ∑ b : Fin d, ρ (A y) a b * covEOM sc η γ ρ A y b) x := by
      intro j
      exact Dynamics.partialDeriv_congr_eventuallyEq j (hEL_near.mono fun y hy ↦ hy a)
    have hpb_eq :
        liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ eulerLagrangeEOM sc η γ ρ A y a) x =
          liePoissonBracket sc (fun y ↦ A y a)
            (fun y ↦ ∑ b : Fin d, ρ (A y) a b * covEOM sc η γ ρ A y b) x := by
      simp only [liePoissonBracket_apply, h_pd_ev]
    rw [hpb_eq]
    have hsum_pb :
        ∀ (s : Finset (Fin d)) (g : Fin d → (Fin d → ℝ) → ℝ),
          (∀ b ∈ s, DifferentiableAt ℝ (g b) x) →
          liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ∑ b ∈ s, g b y) x =
            ∑ b ∈ s, liePoissonBracket sc (fun y ↦ A y a) (g b) x := by
      classical
      intro s g hg
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact liePoissonBracket_const_right sc (fun y ↦ A y a) 0 x
      | insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        have h1 := hg k (Finset.mem_insert_self k s)
        have h2 : DifferentiableAt ℝ (fun y ↦ ∑ b ∈ s, g b y) x :=
          DifferentiableAt.fun_sum fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
        rw [liePoissonBracket_add_right sc (fun y ↦ A y a) h1 h2,
          ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]
    rw [hsum_pb Finset.univ (fun b y ↦ ρ (A y) a b * covEOM sc η γ ρ A y b)
      (fun b _ ↦ (hρA_diff a b).fun_mul (hEC_diff b))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [liePoissonBracket_mul_right sc (fun y ↦ A y a) (hρA_diff a b) (hEC_diff b)]
    ring
  rw [eulerLagrangeNoetherLHS_def, covariantNoetherLHS_def]
  simp_rw [h_pd_term, h_pb_term]
  have hstep1 :
      (∑ a : Fin d, ∑ l : Fin d, ∑ b : Fin d,
          (partialDeriv l (fun y ↦ covEOM sc η γ ρ A y b) x * (γ (A x) l a * ρ (A x) a b) +
            covEOM sc η γ ρ A x b *
              partialDeriv l (fun y ↦ γ (A y) l a * ρ (A y) a b) x)) +
        ∑ a : Fin d, ∑ b : Fin d,
          (ρ (A x) a b *
              liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ covEOM sc η γ ρ A y b) x +
            liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ρ (A y) a b) x *
              covEOM sc η γ ρ A x b) =
      (∑ b : Fin d, covDeriv sc γ ρ A b (fun y ↦ covEOM sc η γ ρ A y b) x) +
        ∑ b : Fin d,
          ((∑ l : Fin d, partialDeriv l (fun y ↦ ∑ a : Fin d, γ (A y) l a * ρ (A y) a b) x) +
            ∑ a : Fin d, liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ρ (A y) a b) x) *
          covEOM sc η γ ρ A x b := by
    have hpd_split :
        (∑ a : Fin d, ∑ l : Fin d, ∑ b : Fin d,
            (partialDeriv l (fun y ↦ covEOM sc η γ ρ A y b) x * (γ (A x) l a * ρ (A x) a b) +
              covEOM sc η γ ρ A x b *
                partialDeriv l (fun y ↦ γ (A y) l a * ρ (A y) a b) x)) =
          (∑ b : Fin d, ∑ a : Fin d, ρ (A x) a b *
              ∑ l : Fin d, γ (A x) l a * partialDeriv l (fun y ↦ covEOM sc η γ ρ A y b) x) +
            ∑ b : Fin d,
              (∑ l : Fin d, partialDeriv l (fun y ↦ ∑ a : Fin d, γ (A y) l a * ρ (A y) a b) x) *
                covEOM sc η γ ρ A x b := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      · conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Dynamics.partialDeriv_finset_sum Finset.univ l
          (fun a _ ↦ (hγA_diff l a).fun_mul (hρA_diff a b)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hpb_split :
        (∑ a : Fin d, ∑ b : Fin d,
            (ρ (A x) a b *
                liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ covEOM sc η γ ρ A y b) x +
              liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ρ (A y) a b) x *
                covEOM sc η γ ρ A x b)) =
          (∑ b : Fin d, ∑ a : Fin d, ρ (A x) a b *
              liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ covEOM sc η γ ρ A y b) x) +
            ∑ b : Fin d,
              (∑ a : Fin d, liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ρ (A y) a b) x) *
                covEOM sc η γ ρ A x b := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hpd_split, hpb_split]
    have hcov_comb :
        (∑ b : Fin d, ∑ a : Fin d, ρ (A x) a b *
            ∑ l : Fin d, γ (A x) l a * partialDeriv l (fun y ↦ covEOM sc η γ ρ A y b) x) +
          (∑ b : Fin d, ∑ a : Fin d, ρ (A x) a b *
            liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ covEOM sc η γ ρ A y b) x) =
          ∑ b : Fin d, covDeriv sc γ ρ A b (fun y ↦ covEOM sc η γ ρ A y b) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [covDeriv_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hrem_comb :
        (∑ b : Fin d,
            (∑ l : Fin d, partialDeriv l (fun y ↦ ∑ a : Fin d, γ (A y) l a * ρ (A y) a b) x) *
              covEOM sc η γ ρ A x b) +
          (∑ b : Fin d,
            (∑ a : Fin d, liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ρ (A y) a b) x) *
              covEOM sc η γ ρ A x b) =
          ∑ b : Fin d,
            ((∑ l : Fin d, partialDeriv l (fun y ↦ ∑ a : Fin d, γ (A y) l a * ρ (A y) a b) x) +
              ∑ a : Fin d, liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ρ (A y) a b) x) *
            covEOM sc η γ ρ A x b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    linarith
  rw [hstep1]
  have hPC :
      ∀ b : Fin d,
        ((∑ l : Fin d,
              partialDeriv l (fun y ↦ ∑ a : Fin d, γ (A y) l a * ρ (A y) a b) x) +
            ∑ a : Fin d, liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ρ (A y) a b) x) =
          -(1 / 2 : ℝ) *
            ∑ r : Fin d, ∑ t : Fin d, sc.f r t b * covFieldStrength sc γ ρ A x r t := by
    intro b
    rw [appendixB_div_gamma_rho_of_masterEquations sc γ ρ ρInv A x hAx h2 (hB (A x) hAx)
        (h_inv (A x) hAx) hγ_diff hρ_diff hA_diff b,
      appendixB_poissonBracket_rho sc ρ ρInv A x (hB (A x) hAx) (h_inv (A x) hAx)
        hρ_diff hA_diff b]
    have hsum_F :
        (∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
            sc.f q l b * ρ (A x) r q * ρ (A x) s l *
              (γ (A x) p r * partialDeriv p (fun y ↦ A y s) x -
                γ (A x) p s * partialDeriv p (fun y ↦ A y r) x)) +
          ∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d, ∑ l : Fin d,
            sc.f r t b * ρ (A x) q r * ρ (A x) l t *
              liePoissonBracket sc (fun y ↦ A y q) (fun y ↦ A y l) x =
          ∑ r : Fin d, ∑ t : Fin d, sc.f r t b * covFieldStrength sc γ ρ A x r t := by
      have hreorder :
          (∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
              sc.f q l b * ρ (A x) r q * ρ (A x) s l *
                (γ (A x) p r * partialDeriv p (fun y ↦ A y s) x -
                  γ (A x) p s * partialDeriv p (fun y ↦ A y r) x)) =
            ∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d, ∑ l : Fin d,
              sc.f r t b * ρ (A x) q r * ρ (A x) l t *
                ∑ p : Fin d, (γ (A x) p q * partialDeriv p (fun y ↦ A y l) x -
                  γ (A x) p l * partialDeriv p (fun y ↦ A y q) x) := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hreorder, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_add_distrib, covFieldStrength_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_sub_distrib, mul_sub]
      ring
    linarith
  simp_rw [hPC]
  rw [sub_eq_add_neg]
  congr 1
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]

/-- Equivalence of the Euler-Lagrange Noether identity (`eulerLagrangeNoetherLHS = 0`, Eq.
(2.14)) and the gauge-covariant Noether identity (`covariantNoetherLHS = 0`, Eq.
(2.15)) (Proposition 2.3). -/
theorem eulerLagrangeNoether_iff_covariantNoether (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ p q : Fin d, η p q = η q p)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (h_div : IsBivectorDivergenceFree (liePoissonBivector sc))
    (h2 : SecondMasterEquationOn U γ ρ)
    (hB : ∀ B ∈ U, ∀ b l q : Fin d, bianchiTensorB ρ ρInv B b l q = sc.f l q b)
    (h_inv : ∀ B ∈ U, ρInv B * ρ B = 1)
    (hγ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A y i) x) :
    eulerLagrangeNoetherLHS sc η γ ρ A x = 0 ↔ covariantNoetherLHS sc η γ ρ A x = 0 := by
  rw [eulerLagrangeNoetherLHS_eq_covariantNoetherLHS sc η hη hU γ ρ ρInv A x hAx h_div h2
    hB h_inv hγ hρ hA]

/-- Unconditional Proposition 2.3 for the universal Poisson gauge model on
`universalDomain sc`. -/
theorem eulerLagrangeNoether_iff_covariantNoether_universal {sc : LieStructureConstants d}
    (h_adm : IsAdmissibleLieStructure sc)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ p q : Fin d, η p q = η q p)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ universalDomain sc)
    (hA : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A y i) x) :
    eulerLagrangeNoetherLHS sc η (universalGamma sc) (universalRho sc) A x = 0 ↔
      covariantNoetherLHS sc η (universalGamma sc) (universalRho sc) A x = 0 :=
  eulerLagrangeNoether_iff_covariantNoether sc η hη (isOpen_universalDomain_set sc)
    (universalGamma sc) (universalRho sc) (universalRhoInv sc (universalGamma sc)) A x hAx
    ((isBivectorDivergenceFree_liePoisson_iff sc).mpr h_adm)
    (secondMasterEquationOn_universal sc)
    (fun _ hB ↦ universal_bianchiTensorB_eq_structureConstants sc hB)
    (fun _ hB ↦ universalRhoInv_mul_universalRho sc hB)
    (fun r s ↦ contDiffAt_universalGamma sc hAx 2 r s)
    (fun r s ↦ contDiffAt_universalRho sc (A x) 2 r s)
    hA

end Prop3NoetherIdentity

section AppendixBSeibergWitten

variable {d : ℕ}

private lemma sum_sub_prod_collapse {ι : Type*} [Fintype ι] (c : ℝ)
    (f : ι → ι → ℝ) (g h : ι → ℝ) (dx : ι → ι → ℝ) :
    (∑ q : ι, ∑ l : ι, ∑ p : ι,
      c * g q * h l * (f p q * dx p l - f p l * dx p q)) =
    ∑ p : ι, c *
      ((∑ q : ι, f p q * g q) * (∑ l : ι, h l * dx p l) -
       (∑ l : ι, f p l * h l) * (∑ q : ι, g q * dx p q)) := by
  conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- Appendix B, Eq. (B.9) (lines 946–949): under any $C^1$ locally invertible Seiberg-Witten
field redefinition $\tilde{A}(A) \leftrightarrow A(\tilde{A})$, the combination appearing in Eq.
(2.19) is invariant: evaluating it on $(\tilde{\gamma}, \tilde{\rho}, \tilde{A})$
equals evaluating it on $(\gamma, \rho, A(\tilde{A}))$. -/
theorem appendixB_gamma_rho_div_eq_sw (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (Atilde : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hinv_c1 : ∀ s : Fin d, ContDiffAt ℝ 1 (fun Btilde ↦ invTilde Btilde s) (Atilde x))
    (hto_c1 : ∀ m : Fin d, ContDiffAt ℝ 1 (fun B ↦ toTilde B m) (invTilde (Atilde x)))
    (h_rt : ∀ᶠ Btilde in nhds (Atilde x), toTilde (invTilde Btilde) = Btilde)
    (h_comp : ∀ᶠ B in nhds (invTilde (Atilde x)), invTilde (toTilde B) = B)
    (hAtilde : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ Atilde y s) x)
    (b : Fin d) :
    (∑ l : Fin d,
        partialDeriv l (fun y ↦ ∑ a : Fin d,
          swTransformedGamma γ toTilde invTilde (Atilde y) l a *
            swTransformedRho ρ invTilde (Atilde y) a b) x) +
      (1 / 2 : ℝ) *
        ∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d, ∑ l : Fin d, ∑ p : Fin d,
          sc.f r t b *
            swTransformedRho ρ invTilde (Atilde x) q r *
            swTransformedRho ρ invTilde (Atilde x) l t *
            (swTransformedGamma γ toTilde invTilde (Atilde x) p q *
                partialDeriv p (fun y ↦ Atilde y l) x -
              swTransformedGamma γ toTilde invTilde (Atilde x) p l *
                partialDeriv p (fun y ↦ Atilde y q) x) =
      (∑ l : Fin d,
          partialDeriv l (fun y ↦ ∑ k : Fin d,
            γ (invTilde (Atilde y)) l k * ρ (invTilde (Atilde y)) k b) x) +
        (1 / 2 : ℝ) *
          ∑ r : Fin d, ∑ t : Fin d, ∑ k : Fin d, ∑ s : Fin d, ∑ p : Fin d,
            sc.f r t b * ρ (invTilde (Atilde x)) k r * ρ (invTilde (Atilde x)) s t *
              (γ (invTilde (Atilde x)) p k * partialDeriv p (fun y ↦ invTilde (Atilde y) s) x -
                γ (invTilde (Atilde x)) p s *
                  partialDeriv p (fun y ↦ invTilde (Atilde y) k) x) := by
  have hAtilde_diff : DifferentiableAt ℝ Atilde x := differentiableAt_pi.mpr hAtilde
  have hAtilde_cont : ContinuousAt Atilde x := hAtilde_diff.continuousAt
  have hinv_cont : ContinuousAt invTilde (Atilde x) :=
    (contDiffAt_pi.mpr hinv_c1).continuousAt
  have hinv_near : ∀ s : Fin d, ∀ᶠ Btilde in nhds (Atilde x),
      DifferentiableAt ℝ (fun B' ↦ invTilde B' s) Btilde :=
    fun s ↦ ((hinv_c1 s).eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
  have hto_near : ∀ m : Fin d, ∀ᶠ B in nhds (invTilde (Atilde x)),
      DifferentiableAt ℝ (fun B' ↦ toTilde B' m) B :=
    fun m ↦ ((hto_c1 m).eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
  have h_comp_ev : ∀ᶠ B in nhds (invTilde (Atilde x)),
      ∀ᶠ B' in nhds B, invTilde (toTilde B') = B' :=
    eventually_eventually_nhds.mpr h_comp
  have hjac_inv_near :
      ∀ᶠ Btilde in nhds (Atilde x),
        ∀ k s : Fin d,
          ∑ a : Fin d,
            partialDeriv k (fun B ↦ toTilde B a) (invTilde Btilde) *
              partialDeriv a (fun B' ↦ invTilde B' s) Btilde =
            if k = s then 1 else 0 := by
    have hinv_all := Filter.eventually_all.mpr hinv_near
    have hto_all := hinv_cont.eventually (Filter.eventually_all.mpr hto_near)
    have hcomp_all := hinv_cont.eventually h_comp_ev
    filter_upwards [h_rt, hinv_all, hto_all, hcomp_all] with Btilde hrt hinvd htod hcmp k s
    have hcomp_s : (fun B ↦ invTilde (toTilde B) s) =ᶠ[nhds (invTilde Btilde)] fun B ↦ B s :=
      hcmp.mono fun B hB ↦ congr_fun hB s
    have h1 := Dynamics.partialDeriv_congr_eventuallyEq k hcomp_s
    rw [partialDeriv_coord] at h1
    have hchain := Dynamics.partialDeriv_comp_vec
      (g := fun B' ↦ invTilde B' s) (φ := toTilde) (x := invTilde Btilde)
      (by simpa only [hrt] using hinvd s) (differentiableAt_pi.mpr htod) k
    have h2 :
        ∑ a : Fin d,
          partialDeriv k (fun B ↦ toTilde B a) (invTilde Btilde) *
            partialDeriv a (fun B' ↦ invTilde B' s) Btilde =
          partialDeriv k ((fun B' ↦ invTilde B' s) ∘ toTilde) (invTilde Btilde) := by
      rw [hchain, hrt]
      refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [h2]
    change partialDeriv k (fun B ↦ invTilde (toTilde B) s) (invTilde Btilde) =
      if k = s then 1 else 0
    rw [h1]
    by_cases hks : k = s
    · subst hks; simp
    · have hsk : s ≠ k := Ne.symm hks
      simp [hks, hsk]
  have hprod_eq :
      ∀ Btilde : Fin d → ℝ,
        (∀ k s : Fin d,
          ∑ a : Fin d,
            partialDeriv k (fun B ↦ toTilde B a) (invTilde Btilde) *
              partialDeriv a (fun B' ↦ invTilde B' s) Btilde =
            if k = s then 1 else 0) →
        ∀ l j : Fin d,
          (∑ a : Fin d,
            swTransformedGamma γ toTilde invTilde Btilde l a *
              swTransformedRho ρ invTilde Btilde a j) =
            ∑ k : Fin d, γ (invTilde Btilde) l k * ρ (invTilde Btilde) k j := by
    intro Btilde hjac l j
    have hexp :
        (∑ a : Fin d,
          swTransformedGamma γ toTilde invTilde Btilde l a *
            swTransformedRho ρ invTilde Btilde a j) =
        ∑ a : Fin d, ∑ k : Fin d, ∑ s : Fin d,
          γ (invTilde Btilde) l k *
            partialDeriv k (fun B ↦ toTilde B a) (invTilde Btilde) *
            (partialDeriv a (fun B' ↦ invTilde B' s) Btilde * ρ (invTilde Btilde) s j) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [swTransformedGamma_apply, swTransformedRho_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    have hcollapse :
        (∑ s : Fin d, ∑ a : Fin d,
          γ (invTilde Btilde) l k *
            partialDeriv k (fun B ↦ toTilde B a) (invTilde Btilde) *
            (partialDeriv a (fun B' ↦ invTilde B' s) Btilde * ρ (invTilde Btilde) s j)) =
        ∑ s : Fin d,
          γ (invTilde Btilde) l k *
            (∑ a : Fin d,
              partialDeriv k (fun B ↦ toTilde B a) (invTilde Btilde) *
                partialDeriv a (fun B' ↦ invTilde B' s) Btilde) *
            ρ (invTilde Btilde) s j := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hcollapse]
    simp_rw [hjac k]
    simp [ite_mul]
  have hdiv_eq :
      (∑ l : Fin d,
          partialDeriv l (fun y ↦ ∑ a : Fin d,
            swTransformedGamma γ toTilde invTilde (Atilde y) l a *
              swTransformedRho ρ invTilde (Atilde y) a b) x) =
        ∑ l : Fin d,
          partialDeriv l (fun y ↦ ∑ k : Fin d,
            γ (invTilde (Atilde y)) l k * ρ (invTilde (Atilde y)) k b) x := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Dynamics.partialDeriv_congr_eventuallyEq l ?_
    filter_upwards [hAtilde_cont.eventually hjac_inv_near] with y hy
    exact hprod_eq (Atilde y) hy l b
  have hjac_x :
      ∀ k s : Fin d,
        ∑ a : Fin d,
          partialDeriv k (fun B ↦ toTilde B a) (invTilde (Atilde x)) *
            partialDeriv a (fun B' ↦ invTilde B' s) (Atilde x) =
          if k = s then 1 else 0 := by
    have hx_self := hjac_inv_near.self_of_nhds
    exact hx_self
  have h_deriv_invAtilde :
      ∀ p s : Fin d,
        (∑ l : Fin d,
          partialDeriv l (fun B' ↦ invTilde B' s) (Atilde x) *
            partialDeriv p (fun y ↦ Atilde y l) x) =
          partialDeriv p (fun y ↦ invTilde (Atilde y) s) x := by
    intro p s
    have hcomp := Dynamics.partialDeriv_comp_vec
      (g := fun B' ↦ invTilde B' s) (φ := Atilde) (x := x)
      ((hinv_c1 s).differentiableAt (by simp)) hAtilde_diff p
    rw [← hcomp]
    rfl
  have h_rho_deriv_collapse :
      ∀ p t : Fin d,
        (∑ l : Fin d,
          swTransformedRho ρ invTilde (Atilde x) l t *
            partialDeriv p (fun y ↦ Atilde y l) x) =
          ∑ s : Fin d,
            ρ (invTilde (Atilde x)) s t *
              partialDeriv p (fun y ↦ invTilde (Atilde y) s) x := by
    intro p t
    simp only [swTransformedRho_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← h_deriv_invAtilde p s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h_second_eq :
      (∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d, ∑ l : Fin d, ∑ p : Fin d,
          sc.f r t b *
            swTransformedRho ρ invTilde (Atilde x) q r *
            swTransformedRho ρ invTilde (Atilde x) l t *
            (swTransformedGamma γ toTilde invTilde (Atilde x) p q *
                partialDeriv p (fun y ↦ Atilde y l) x -
              swTransformedGamma γ toTilde invTilde (Atilde x) p l *
                partialDeriv p (fun y ↦ Atilde y q) x)) =
        ∑ r : Fin d, ∑ t : Fin d, ∑ k : Fin d, ∑ s : Fin d, ∑ p : Fin d,
          sc.f r t b * ρ (invTilde (Atilde x)) k r * ρ (invTilde (Atilde x)) s t *
            (γ (invTilde (Atilde x)) p k * partialDeriv p (fun y ↦ invTilde (Atilde y) s) x -
              γ (invTilde (Atilde x)) p s * partialDeriv p (fun y ↦ invTilde (Atilde y) k) x) := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sum_sub_prod_collapse (sc.f r t b)
      (swTransformedGamma γ toTilde invTilde (Atilde x))
      (fun q ↦ swTransformedRho ρ invTilde (Atilde x) q r)
      (fun l ↦ swTransformedRho ρ invTilde (Atilde x) l t)
      (fun p l ↦ partialDeriv p (fun y ↦ Atilde y l) x)]
    rw [sum_sub_prod_collapse (sc.f r t b)
      (γ (invTilde (Atilde x)))
      (fun k ↦ ρ (invTilde (Atilde x)) k r)
      (fun s ↦ ρ (invTilde (Atilde x)) s t)
      (fun p s ↦ partialDeriv p (fun y ↦ invTilde (Atilde y) s) x)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hprod_eq (Atilde x) hjac_x p r, hprod_eq (Atilde x) hjac_x p t,
      h_rho_deriv_collapse p t, h_rho_deriv_collapse p r]
  rw [hdiv_eq, h_second_eq]

/-- Appendix B, Eq. (B.10) (lines 950–954): any Seiberg-Witten image of the universal
Poisson gauge model on `universalDomain sc` satisfies Eq. (2.19). -/
theorem appendixB_div_swTransformed_gamma_rho (sc : LieStructureConstants d)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (Atilde : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hdom : invTilde (Atilde x) ∈ universalDomain sc)
    (hinv_c1 : ∀ s : Fin d, ContDiffAt ℝ 1 (fun Btilde ↦ invTilde Btilde s) (Atilde x))
    (hto_c1 : ∀ m : Fin d, ContDiffAt ℝ 1 (fun B ↦ toTilde B m) (invTilde (Atilde x)))
    (h_rt : ∀ᶠ Btilde in nhds (Atilde x), toTilde (invTilde Btilde) = Btilde)
    (h_comp : ∀ᶠ B in nhds (invTilde (Atilde x)), invTilde (toTilde B) = B)
    (hAtilde : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ Atilde y s) x)
    (b : Fin d) :
    (∑ l : Fin d,
        partialDeriv l (fun y ↦ ∑ a : Fin d,
          swTransformedGamma (universalGamma sc) toTilde invTilde (Atilde y) l a *
            swTransformedRho (universalRho sc) invTilde (Atilde y) a b) x) =
      -(1 / 2 : ℝ) *
        ∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d, ∑ l : Fin d, ∑ p : Fin d,
          sc.f r t b *
            swTransformedRho (universalRho sc) invTilde (Atilde x) q r *
            swTransformedRho (universalRho sc) invTilde (Atilde x) l t *
            (swTransformedGamma (universalGamma sc) toTilde invTilde (Atilde x) p q *
                partialDeriv p (fun y ↦ Atilde y l) x -
              swTransformedGamma (universalGamma sc) toTilde invTilde (Atilde x) p l *
                partialDeriv p (fun y ↦ Atilde y q) x) := by
  have hAtilde_diff : DifferentiableAt ℝ Atilde x := differentiableAt_pi.mpr hAtilde
  have hinv_diff : DifferentiableAt ℝ invTilde (Atilde x) :=
    differentiableAt_pi.mpr fun s ↦ (hinv_c1 s).differentiableAt (by simp)
  have hA_diff : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ invTilde (Atilde y) s) x :=
    fun s ↦ ((hinv_c1 s).differentiableAt (by simp)).comp x hAtilde_diff
  have heq := appendixB_gamma_rho_div_eq_sw sc (universalGamma sc) (universalRho sc)
    toTilde invTilde Atilde x hinv_c1 hto_c1 h_rt h_comp hAtilde b
  have huniv := universal_appendixB_div_gamma_rho sc (fun y ↦ invTilde (Atilde y)) x hdom hA_diff b
  have huniv0 :
      (∑ l : Fin d,
          partialDeriv l (fun y ↦ ∑ k : Fin d,
            universalGamma sc (invTilde (Atilde y)) l k *
              universalRho sc (invTilde (Atilde y)) k b) x) +
        (1 / 2 : ℝ) *
          ∑ r : Fin d, ∑ t : Fin d, ∑ k : Fin d, ∑ s : Fin d, ∑ p : Fin d,
            sc.f r t b * universalRho sc (invTilde (Atilde x)) k r *
              universalRho sc (invTilde (Atilde x)) s t *
              (universalGamma sc (invTilde (Atilde x)) p k *
                  partialDeriv p (fun y ↦ invTilde (Atilde y) s) x -
                universalGamma sc (invTilde (Atilde x)) p s *
                  partialDeriv p (fun y ↦ invTilde (Atilde y) k) x) = 0 := by
    linarith
  linarith

end AppendixBSeibergWitten

end Papers.arxiv_2304_04857
