module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Fan Liu, "SNR-Adaptive
   Ranging Waveform Design Based on Ziv-Zakai Bound Optimization", arXiv:2310.02963 (v1),
   https://arxiv.org/abs/2310.02963v1, DOI: https://doi.org/10.1109/LSP.2023.3320893. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02963.VariationalConvexity
public import PaperLib.Optimization.FirstOrder.Dykstra
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Convexity, Projections, and Dykstra/Projected-Gradient Algorithm for Discretized ZZB Design

This module formalizes Proposition 2, the closed-form temporal and DCT-IV
frequency metric projections (Eq. (13)), Dykstra's alternating projection subproblem
(Eqs. (11a)–(11b)), and the outer projected-gradient algorithm with Armijo line search
(Eqs. (9a)–(9b) and Algorithm 1, ) from Yifeng Xiong and Fan Liu,
"SNR-Adaptive Ranging Waveform Design Based on Ziv-Zakai Bound Optimization"
(`arXiv:2310.02963v1`).

## Main declarations

* `Papers.arxiv_2310_02963.zzbDiscreteGrad`,
  `Papers.arxiv_2310_02963.zzbDiscreteHessDiag`,
  `Papers.arxiv_2310_02963.zzbDiscreteHessian`,
  `Papers.arxiv_2310_02963.zzbDiscreteHessianCLM`,
  `Papers.arxiv_2310_02963.posSemidef_zzbDiscreteHessian`,
  `Papers.arxiv_2310_02963.hasFDerivAt_zzbDiscreteObj`,
  `Papers.arxiv_2310_02963.hasFDerivAt_zzbDiscreteGrad`,
  `Papers.arxiv_2310_02963.convexOn_zzbDiscreteObj`: gradient, diagonal Hessian operator and
  matrix, positive semi-definiteness, Fréchet differentiability of the objective and gradient,
  and convexity of the discretized ZZB objective (Proposition 2).
* `Papers.arxiv_2310_02963.convex_temporalFeasibleSet`,
  `Papers.arxiv_2310_02963.isClosed_temporalFeasibleSet`,
  `Papers.arxiv_2310_02963.convex_frequencyFeasibleSet`,
  `Papers.arxiv_2310_02963.isClosed_frequencyFeasibleSet`,
  `Papers.arxiv_2310_02963.convex_discreteFeasibleSet`,
  `Papers.arxiv_2310_02963.isClosed_discreteFeasibleSet`,
  `Papers.arxiv_2310_02963.exists_feasible_strict_tail_lt_one`,
  `Papers.arxiv_2310_02963.isCompact_discreteFeasibleSet`,
  `Papers.arxiv_2310_02963.convexOn_zzbDiscreteObj_discreteFeasibleSet`,
  `Papers.arxiv_2310_02963.strictConvexOn_zzbDiscreteObj_discreteFeasibleSet`,
  `Papers.arxiv_2310_02963.exists_isMinOn_zzbDiscreteObj`,
  `Papers.arxiv_2310_02963.eq_of_isMinOn_discreteFeasibleSet`,
  `Papers.arxiv_2310_02963.isMinOn_discreteFeasibleSet_of_isLocalMinOn`: convexity,
  compactness, joint strict-tail non-vacuity, strict convexity on $\mathcal{S}$, global optimum
  existence/uniqueness, and local-to-global optimality (Proposition 2).
* `Papers.arxiv_2310_02963.temporalProj`,
  `Papers.arxiv_2310_02963.temporalProj_eq_metricProj`,
  `Papers.arxiv_2310_02963.frequencyProj`,
  `Papers.arxiv_2310_02963.frequencyProj_eq_metricProj`: closed-form Euclidean metric
  projections onto $\mathcal{T}$ and $\mathcal{F}$ (Eq. (13)).
* `Papers.arxiv_2310_02963.dykstraProjectionX`,
  `Papers.arxiv_2310_02963.dykstraProjectionA`,
  `Papers.arxiv_2310_02963.dykstraProjectionP`,
  `Papers.arxiv_2310_02963.dykstraProjectionQ`,
  `Papers.arxiv_2310_02963.tendsto_dykstraProjectionX`: Dykstra's alternating projection
  iterates (Eqs. (11a)–(11b)) and strong convergence to $\mathcal{P}_{\mathcal{S}}(\mathbf{x})$.
* `Papers.arxiv_2310_02963.zzbProjectedGradientStep`,
  `Papers.arxiv_2310_02963.zzbArmijoCondition`,
  `Papers.arxiv_2310_02963.inner_zzbDiscreteGrad_proj_sub_le`,
  `Papers.arxiv_2310_02963.isMinOn_discreteFeasibleSet_of_proj_eq_self`,
  `Papers.arxiv_2310_02963.exists_zzbArmijoCondition`,
  `Papers.arxiv_2310_02963.zzbAlgorithmStep`,
  `Papers.arxiv_2310_02963.zzbAlgorithmIter`,
  `Papers.arxiv_2310_02963.tendsto_zzbAlgorithmStep`: outer projected-gradient descent,
  fixed-point global optimality, Armijo step-size existence (Eqs. (9a)–(9b)), and Algorithm 1.

## Source correspondence

Anchored to `ZZB.tex` (`arXiv:2310.02963v1`):
* Section III, Proposition 2 (, lines 113–118): `zzbDiscreteGrad`,
  `zzbDiscreteHessDiag`, `zzbDiscreteHessian`, `zzbDiscreteHessianCLM`,
  `posSemidef_zzbDiscreteHessian`, `hasFDerivAt_zzbDiscreteObj`, `hasFDerivAt_zzbDiscreteGrad`,
  `convexOn_zzbDiscreteObj`, `convex_discreteFeasibleSet`, `isCompact_discreteFeasibleSet`,
  `strictConvexOn_zzbDiscreteObj_discreteFeasibleSet`, `exists_isMinOn_zzbDiscreteObj`,
  `eq_of_isMinOn_discreteFeasibleSet`, `isMinOn_discreteFeasibleSet_of_isLocalMinOn`.
* Section III, Eqs. (9a)–(9b) & Eq. (10) (, lines 121–134):
  `zzbProjectedGradientStep`, `zzbArmijoCondition`, `zzbProjectedGradientStep_mem_feasible`,
  `inner_zzbDiscreteGrad_proj_sub_le`, `isMinOn_discreteFeasibleSet_of_proj_eq_self`,
  `exists_zzbArmijoCondition`.
* Section III, Eqs. (11a)–(11b) & Eq. (12) (lines 138–149): `dykstraProjectionX`,
  `dykstraProjectionA`, `dykstraProjectionP`, `dykstraProjectionQ`, `dykstraProjectionA_eq`,
  `dykstraProjectionP_succ`, `dykstraProjectionX_succ`, `dykstraProjectionQ_succ`,
  `tendsto_dykstraProjectionX`.
* Section III, Eq. (13) (lines 152–165): `temporalProj`, `temporalProj_eq_metricProj`,
  `frequencyProj`, `frequencyProj_eq_metricProj`.
* Section III, Algorithm 1 (, lines 173–188): `zzbAlgorithmStep`,
  `zzbAlgorithmIter`, `tendsto_zzbAlgorithmStep`.

## Formalization Notes

None in the results of this module; see `README.md#formalization-notes` for discrepancies in
`ZZB.tex:78`, Eq. (15), and Eqs. (17)–(18).
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2310_02963

/-! ### 1. Discretized Objective Gradient, Diagonal Hessian, and Proposition 2 Convexity -/

section DiscreteObjectiveConvexity

/-- Gradient $\nabla \zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r}) \in \mathbb{R}^N$ of the discretized
ZZB objective on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def zzbDiscreteGrad (snrD εMax : ℝ) (N : ℕ)
    (r : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ samplePoint εMax N i * zzbScalarKernelDeriv snrD (r i)

/-- Vector-level definitional formula for `zzbDiscreteGrad`. -/
theorem zzbDiscreteGrad_def (snrD εMax : ℝ) (N : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    zzbDiscreteGrad snrD εMax N r =
      WithLp.toLp 2 fun i : Fin N ↦ samplePoint εMax N i * zzbScalarKernelDeriv snrD (r i) := by
  rfl

/-- Entrywise evaluation of `zzbDiscreteGrad`. -/
@[simp, grind =]
theorem zzbDiscreteGrad_apply (snrD εMax : ℝ) (N : ℕ)
    (r : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    zzbDiscreteGrad snrD εMax N r i =
      samplePoint εMax N i * zzbScalarKernelDeriv snrD (r i) := by
  rfl

/-- Diagonal entry $[\nabla^2 \zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r})]_{i, i}$ of the diagonal
Hessian matrix of the discretized ZZB objective. -/
noncomputable def zzbDiscreteHessDiag (snrD εMax : ℝ) (N : ℕ)
    (r : EuclideanSpace ℝ (Fin N)) (i : Fin N) : ℝ :=
  samplePoint εMax N i * zzbScalarKernelSecondDeriv snrD (r i)

/-- Definitional formula for `zzbDiscreteHessDiag`. -/
theorem zzbDiscreteHessDiag_def (snrD εMax : ℝ) (N : ℕ)
    (r : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    zzbDiscreteHessDiag snrD εMax N r i =
      samplePoint εMax N i * zzbScalarKernelSecondDeriv snrD (r i) := by
  rfl

/-- At coordinate `0`, the gradient entry vanishes because `samplePoint εMax N 0 = 0`. -/
theorem zzbDiscreteGrad_zero (snrD εMax : ℝ) (N : ℕ) [NeZero N]
    (r : EuclideanSpace ℝ (Fin N)) :
    zzbDiscreteGrad snrD εMax N r 0 = 0 := by
  rw [zzbDiscreteGrad_apply, samplePoint_zero, zero_mul]

/-- At coordinate `0`, the diagonal Hessian entry vanishes because `samplePoint εMax N 0 = 0`. -/
@[simp, grind =]
theorem zzbDiscreteHessDiag_zero (snrD εMax : ℝ) (N : ℕ) [NeZero N]
    (r : EuclideanSpace ℝ (Fin N)) :
    zzbDiscreteHessDiag snrD εMax N r 0 = 0 := by
  rw [zzbDiscreteHessDiag_def, samplePoint_zero, zero_mul]

/-- Non-negativity of the diagonal Hessian entries (Proposition 2 positive semi-definiteness)
whenever $\mathrm{SNR}_{\rm D} \ge 0$, $\epsilon_{\max} \ge 0$, and $r_i < 1$ for $i \ne 0$. -/
theorem zzbDiscreteHessDiag_nonneg {snrD εMax : ℝ} (hsnr : 0 ≤ snrD) (hε : 0 ≤ εMax)
    (N : ℕ) [NeZero N] (r : EuclideanSpace ℝ (Fin N)) (i : Fin N)
    (hri : i ≠ 0 → r i < 1) :
    0 ≤ zzbDiscreteHessDiag snrD εMax N r i := by
  by_cases hi : i = 0
  · subst hi
    rw [zzbDiscreteHessDiag_zero]
  · rw [zzbDiscreteHessDiag_def]
    have h1r : 0 < 1 - r i := sub_pos.mpr (hri hi)
    have h2 : 0 ≤ zzbScalarKernelSecondDeriv snrD (r i) := by
      rw [zzbScalarKernelSecondDeriv_def]
      positivity
    exact mul_nonneg (samplePoint_nonneg hε N i) h2

/-- Full $N \times N$ Hessian matrix $\nabla^2 \zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r})$ of the
discretized ZZB objective, given by the diagonal matrix with entries `zzbDiscreteHessDiag`
(Proposition 2). -/
noncomputable def zzbDiscreteHessian (snrD εMax : ℝ) (N : ℕ)
    (r : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (zzbDiscreteHessDiag snrD εMax N r)

/-- Matrix-level definitional formula for `zzbDiscreteHessian`. -/
theorem zzbDiscreteHessian_def (snrD εMax : ℝ) (N : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    zzbDiscreteHessian snrD εMax N r = Matrix.diagonal (zzbDiscreteHessDiag snrD εMax N r) := by
  rfl

/-- Entrywise evaluation of `zzbDiscreteHessian`. -/
theorem zzbDiscreteHessian_apply (snrD εMax : ℝ) (N : ℕ)
    (r : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    zzbDiscreteHessian snrD εMax N r i j =
      if i = j then zzbDiscreteHessDiag snrD εMax N r i else 0 :=
  Matrix.diagonal_apply _ _ _

/-- Off-diagonal vanishing of the Hessian matrix:
$\frac{\partial^2 \zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r})}{\partial r_i \partial r_j} = 0$ for
$i \ne j$ (Proposition 2, line 116). -/
theorem zzbDiscreteHessian_of_ne (snrD εMax : ℝ) (N : ℕ)
    (r : EuclideanSpace ℝ (Fin N)) {i j : Fin N} (hij : i ≠ j) :
    zzbDiscreteHessian snrD εMax N r i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- Symmetry of the $N \times N$ Hessian matrix `zzbDiscreteHessian`. -/
theorem isSymm_zzbDiscreteHessian (snrD εMax : ℝ) (N : ℕ)
    (r : EuclideanSpace ℝ (Fin N)) :
    (zzbDiscreteHessian snrD εMax N r).IsSymm :=
  Matrix.isSymm_diagonal _

/-- **Proposition 2 — Hessian Positive Semi-Definiteness**: whenever
$\mathrm{SNR}_{\rm D} \ge 0$, $\epsilon_{\max} \ge 0$, and $r_i < 1$ for all $i \ne 0$, the full
$N \times N$ Hessian matrix $\nabla^2 \zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r})$ is positive
semi-definite. -/
theorem posSemidef_zzbDiscreteHessian {snrD εMax : ℝ} (hsnr : 0 ≤ snrD) (hε : 0 ≤ εMax)
    (N : ℕ) [NeZero N] {r : EuclideanSpace ℝ (Fin N)}
    (hr : ∀ i : Fin N, i ≠ 0 → r i < 1) :
    (zzbDiscreteHessian snrD εMax N r).PosSemidef := by
  refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ rfl), fun x ↦ ?_⟩
  refine Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [zzbDiscreteHessian_apply, ↓reduceIte, star_trivial]
    have hd : 0 ≤ zzbDiscreteHessDiag snrD εMax N r i :=
      zzbDiscreteHessDiag_nonneg hsnr hε N r i (hr i)
    have hmul : x i * zzbDiscreteHessDiag snrD εMax N r i * x i =
        zzbDiscreteHessDiag snrD εMax N r i * (x i) ^ 2 := by ring
    rw [hmul]
    exact mul_nonneg hd (sq_nonneg _)
  · simp [zzbDiscreteHessian_apply, hij]

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin N)` induced by the diagonal Hessian
matrix `zzbDiscreteHessian snrD εMax N r`. -/
noncomputable def zzbDiscreteHessianCLM (snrD εMax : ℝ) (N : ℕ)
    (r : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (zzbDiscreteHessian snrD εMax N r).toEuclideanLin.toContinuousLinearMap

/-- Operator-level definitional formula for `zzbDiscreteHessianCLM`. -/
theorem zzbDiscreteHessianCLM_def (snrD εMax : ℝ) (N : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    zzbDiscreteHessianCLM snrD εMax N r =
      (zzbDiscreteHessian snrD εMax N r).toEuclideanLin.toContinuousLinearMap := by
  rfl

/-- Entrywise action of `zzbDiscreteHessianCLM`. -/
@[simp, grind =]
theorem zzbDiscreteHessianCLM_apply (snrD εMax : ℝ) (N : ℕ)
    (r v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    zzbDiscreteHessianCLM snrD εMax N r v i = zzbDiscreteHessDiag snrD εMax N r i * v i := by
  rw [zzbDiscreteHessianCLM_def, LinearMap.coe_toContinuousLinearMap', zzbDiscreteHessian_def,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  change (Matrix.diagonal (zzbDiscreteHessDiag snrD εMax N r)).mulVec v.ofLp i = _
  rw [Matrix.mulVec_diagonal]

/-- Positive semi-definiteness of the continuous linear Hessian operator
`zzbDiscreteHessianCLM` in the Hilbert inner product. -/
theorem inner_zzbDiscreteHessianCLM_nonneg {snrD εMax : ℝ} (hsnr : 0 ≤ snrD)
    (hε : 0 ≤ εMax) (N : ℕ) [NeZero N] {r : EuclideanSpace ℝ (Fin N)}
    (hr : ∀ i : Fin N, i ≠ 0 → r i < 1) (v : EuclideanSpace ℝ (Fin N)) :
    0 ≤ ⟪v, zzbDiscreteHessianCLM snrD εMax N r v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, zzbDiscreteHessianCLM_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hd : 0 ≤ zzbDiscreteHessDiag snrD εMax N r i :=
    zzbDiscreteHessDiag_nonneg hsnr hε N r i (hr i)
  have hmul : zzbDiscreteHessDiag snrD εMax N r i * v i * v i =
      zzbDiscreteHessDiag snrD εMax N r i * v i ^ 2 := by ring
  rw [hmul]
  exact mul_nonneg hd (sq_nonneg _)

/-- Fréchet differentiability of `zzbDiscreteObj snrD εMax N` at every $\mathbf{r}$ with
$r_i < 1$ for all $i \ne 0$ when $\mathrm{SNR}_{\rm D} > 0$, with gradient `zzbDiscreteGrad`. -/
theorem hasFDerivAt_zzbDiscreteObj {snrD : ℝ} (hsnr : 0 < snrD) (εMax : ℝ) (N : ℕ) [NeZero N]
    {r : EuclideanSpace ℝ (Fin N)} (hr : ∀ i : Fin N, i ≠ 0 → r i < 1) :
    HasFDerivAt (zzbDiscreteObj snrD εMax N)
      (innerSL ℝ (zzbDiscreteGrad snrD εMax N r)) r := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦
        samplePoint εMax N i * zzbScalarKernel snrD (x i))
        (samplePoint εMax N i • (zzbScalarKernelDeriv snrD (r i) •
          PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin N ↦ ℝ) i)) r := by
    intro i _
    by_cases hi : i = 0
    · subst hi
      have hfun0 :
          (fun x : EuclideanSpace ℝ (Fin N) ↦
            samplePoint εMax N 0 * zzbScalarKernel snrD (x 0)) =
            fun _ ↦ (0 : ℝ) := by
        ext x
        rw [samplePoint_zero, zero_mul]
      rw [hfun0, samplePoint_zero, zero_smul]
      exact hasFDerivAt_const 0 r
    · have hcoord : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ x i)
          (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin N ↦ ℝ) i) r :=
        (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
      exact ((hasDerivAt_zzbScalarKernel hsnr (hr i hi)).comp_hasFDerivAt r hcoord).const_mul
        (samplePoint εMax N i)
  have hsum : HasFDerivAt (zzbDiscreteObj snrD εMax N)
      (∑ i ∈ (Finset.univ : Finset (Fin N)),
        samplePoint εMax N i • (zzbScalarKernelDeriv snrD (r i) •
          PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin N ↦ ℝ) i)) r := by
    convert HasFDerivAt.sum hterm using 1
    ext x
    simp [zzbDiscreteObj_def]
  convert hsum using 1
  ext v
  simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    zzbDiscreteGrad_apply, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Second-order Fréchet differentiability of the discretized ZZB objective: the gradient map
`zzbDiscreteGrad snrD εMax N` is Fréchet differentiable at every $\mathbf{r}$ with $r_i < 1$
for all $i \ne 0$, with derivative equal to `zzbDiscreteHessianCLM snrD εMax N r`. -/
theorem hasFDerivAt_zzbDiscreteGrad (snrD εMax : ℝ) (N : ℕ) [NeZero N]
    {r : EuclideanSpace ℝ (Fin N)} (hr : ∀ i : Fin N, i ≠ 0 → r i < 1) :
    HasFDerivAt (zzbDiscreteGrad snrD εMax N) (zzbDiscreteHessianCLM snrD εMax N r) r := by
  have hcoord : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin N) ↦ (zzbDiscreteGrad snrD εMax N x).ofLp)
      (ContinuousLinearMap.pi fun i : Fin N ↦
        zzbDiscreteHessDiag snrD εMax N r i •
          PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin N ↦ ℝ) i) r := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    by_cases hi : i = 0
    · subst hi
      have hfun0 :
          (fun x : EuclideanSpace ℝ (Fin N) ↦ (zzbDiscreteGrad snrD εMax N x).ofLp 0) =
            fun _ ↦ (0 : ℝ) := by
        ext x
        exact zzbDiscreteGrad_zero snrD εMax N x
      rw [hfun0, zzbDiscreteHessDiag_zero, zero_smul]
      exact hasFDerivAt_const 0 r
    · have hfun :
          (fun x : EuclideanSpace ℝ (Fin N) ↦ (zzbDiscreteGrad snrD εMax N x).ofLp i) =
            fun x ↦ samplePoint εMax N i * zzbScalarKernelDeriv snrD (x i) :=
        funext fun x ↦ zzbDiscreteGrad_apply snrD εMax N x i
      have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ x i)
          (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin N ↦ ℝ) i) r :=
        (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
      rw [hfun, zzbDiscreteHessDiag_def, mul_smul]
      exact ((hasDerivAt_zzbScalarKernelDeriv snrD (hr i hi)).comp_hasFDerivAt r hproj).const_mul
        (samplePoint εMax N i)
  let equivCLM : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap
  have hcomp : HasFDerivAt (zzbDiscreteGrad snrD εMax N)
      (equivCLM.comp (ContinuousLinearMap.pi fun i : Fin N ↦
        zzbDiscreteHessDiag snrD εMax N r i •
          PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin N ↦ ℝ) i)) r := by
    simpa [Function.comp_def, equivCLM] using equivCLM.hasFDerivAt.comp r hcoord
  convert hcomp using 1
  ext v i
  simp [equivCLM]

/-- Exact identification of the Fréchet derivative of `zzbDiscreteGrad` with the Hessian operator
`zzbDiscreteHessianCLM`. -/
theorem fderiv_zzbDiscreteGrad_eq (snrD εMax : ℝ) (N : ℕ) [NeZero N]
    {r : EuclideanSpace ℝ (Fin N)} (hr : ∀ i : Fin N, i ≠ 0 → r i < 1) :
    fderiv ℝ (zzbDiscreteGrad snrD εMax N) r = zzbDiscreteHessianCLM snrD εMax N r :=
  (hasFDerivAt_zzbDiscreteGrad snrD εMax N hr).fderiv

/-- Continuity of the discretized ZZB objective `zzbDiscreteObj snrD εMax N` on
`EuclideanSpace ℝ (Fin N)`. -/
theorem continuous_zzbDiscreteObj (snrD εMax : ℝ) (N : ℕ) :
    Continuous (zzbDiscreteObj snrD εMax N) := by
  rw [show zzbDiscreteObj snrD εMax N =
      ∑ i : Fin N, fun r : EuclideanSpace ℝ (Fin N) ↦
        samplePoint εMax N i * zzbScalarKernel snrD (r i) from
    funext fun r ↦ by rw [zzbDiscreteObj_def, Finset.sum_apply]]
  refine Finset.sum_induction _ Continuous (fun _ _ ha hb ↦ ha.add hb) continuous_zero
    fun i _ ↦ continuous_const.mul ?_
  exact (continuous_zzbScalarKernel snrD).comp (PiLp.continuous_apply 2 _ i)

/-- **Proposition 2 — Objective Convexity**: for
$\mathrm{SNR}_{\rm D} \ge 0$ and $\epsilon_{\max} \ge 0$, the discretized ZZB objective
$\zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r})$ is convex on
$\{\mathbf{r} \in \mathbb{R}^N \mid \forall i,\, r_i \le 1\}$. -/
theorem convexOn_zzbDiscreteObj {snrD εMax : ℝ} (hsnr : 0 ≤ snrD) (hε : 0 ≤ εMax) (N : ℕ) :
    ConvexOn ℝ {r : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, r i ≤ 1}
      (zzbDiscreteObj snrD εMax N) := by
  have hscalar := convexOn_zzbScalarKernel_Iic hsnr
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx i, hy i]
  · intro x hx y hy a b ha hb hab
    simp only [zzbDiscreteObj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi : x i ∈ Set.Iic (1 : ℝ) := hx i
    have hyi : y i ∈ Set.Iic (1 : ℝ) := hy i
    have hconv_i := hscalar.2 hxi hyi ha hb hab
    have hwi : 0 ≤ samplePoint εMax N i := samplePoint_nonneg hε N i
    calc
      samplePoint εMax N i * zzbScalarKernel snrD (a * x i + b * y i)
        ≤ samplePoint εMax N i *
            (a * zzbScalarKernel snrD (x i) + b * zzbScalarKernel snrD (y i)) :=
          mul_le_mul_of_nonneg_left hconv_i hwi
      _ = a * (samplePoint εMax N i * zzbScalarKernel snrD (x i)) +
            b * (samplePoint εMax N i * zzbScalarKernel snrD (y i)) := by
          ring

end DiscreteObjectiveConvexity

/-! ### 2. Feasible Polyhedra, Compactness, Strict Convexity, and Global Optimality -/

section FeasiblePolyhedra

/-- The temporal-domain feasible set $\mathcal{T}$ is convex. -/
theorem convex_temporalFeasibleSet (N : ℕ) [NeZero N] :
    Convex ℝ (temporalFeasibleSet N) := by
  intro x hx y hy a b ha hb hab
  rw [mem_temporalFeasibleSet_iff] at hx hy ⊢
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.1, hy.1]
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx.2 i, hy.2 i]

/-- The temporal-domain feasible set $\mathcal{T}$ is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_temporalFeasibleSet (N : ℕ) [NeZero N] :
    IsClosed (temporalFeasibleSet N) := by
  have heq : temporalFeasibleSet N =
      {r : EuclideanSpace ℝ (Fin N) | r 0 = 1} ∩
        ⋂ i : Fin N, {r : EuclideanSpace ℝ (Fin N) | r i ≤ 1} := by
    ext r
    simp [mem_temporalFeasibleSet_iff]
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_iInter fun i ↦ ?_)
  · exact isClosed_singleton.preimage (PiLp.continuous_apply 2 _ (0 : Fin N))
  · exact isClosed_Iic.preimage (PiLp.continuous_apply 2 _ i)

/-- The temporal-domain feasible set $\mathcal{T}$ is nonempty (containing the constant-one
vector). -/
theorem temporalFeasibleSet_nonempty (N : ℕ) [NeZero N] :
    (temporalFeasibleSet N).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)), ?_⟩
  rw [mem_temporalFeasibleSet_iff]
  exact ⟨rfl, fun _ ↦ le_rfl⟩

/-- The frequency-domain feasible set $\mathcal{F}$ is convex. -/
theorem convex_frequencyFeasibleSet (N Bdis : ℕ) [NeZero N] :
    Convex ℝ (frequencyFeasibleSet N Bdis) := by
  intro x hx y hy a b ha hb hab
  rw [mem_frequencyFeasibleSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hxi := hx.1 i
    have hyi := hy.1 i
    positivity
  · simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hx.2 i hi, hy.2 i hi, mul_zero, add_zero]

/-- The frequency-domain feasible set $\mathcal{F}$ is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_frequencyFeasibleSet (N Bdis : ℕ) [NeZero N] :
    IsClosed (frequencyFeasibleSet N Bdis) := by
  have heq : frequencyFeasibleSet N Bdis =
      (⋂ i : Fin N, {r : EuclideanSpace ℝ (Fin N) | 0 ≤ (Matrix.dctIVEquiv N r) i}) ∩
        (⋂ (i : Fin N) (_ : Bdis ≤ i.1),
          {r : EuclideanSpace ℝ (Fin N) | (Matrix.dctIVEquiv N r) i = 0}) := by
    ext r
    simp [mem_frequencyFeasibleSet_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_)
      (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_)
  · exact isClosed_Ici.preimage
      ((PiLp.continuous_apply 2 _ i).comp (Matrix.continuous_dctIVEquiv N))
  · exact isClosed_singleton.preimage
      ((PiLp.continuous_apply 2 _ i).comp (Matrix.continuous_dctIVEquiv N))

/-- The frequency-domain feasible set $\mathcal{F}$ is nonempty (containing the zero vector). -/
theorem frequencyFeasibleSet_nonempty (N Bdis : ℕ) [NeZero N] :
    (frequencyFeasibleSet N Bdis).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_frequencyFeasibleSet_iff]
  simp

/-- **Proposition 2 — Feasible Polytope Convexity**: the discretized
feasible set $\mathcal{S} = \mathcal{T} \cap \mathcal{F}$ is convex. -/
theorem convex_discreteFeasibleSet (N Bdis : ℕ) [NeZero N] :
    Convex ℝ (discreteFeasibleSet N Bdis) := by
  rw [discreteFeasibleSet_def]
  exact (convex_temporalFeasibleSet N).inter (convex_frequencyFeasibleSet N Bdis)

/-- The discretized feasible set $\mathcal{S} = \mathcal{T} \cap \mathcal{F}$ is closed in
`EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_discreteFeasibleSet (N Bdis : ℕ) [NeZero N] :
    IsClosed (discreteFeasibleSet N Bdis) := by
  rw [discreteFeasibleSet_def]
  exact (isClosed_temporalFeasibleSet N).inter (isClosed_frequencyFeasibleSet N Bdis)

/-- Joint strict-tail non-vacuity of the discretized feasible polyhedron: for every $N \ge 1$ and
$B_{\rm dis} \ge 1$, the fundamental DCT-IV mode
$r_n = [\mathbf{C}_N]_{0,n} / [\mathbf{C}_N]_{0,0}$ belongs to $\mathcal{S}$ and satisfies
$r_n < 1$ for every $n \ne 0$. -/
theorem exists_feasible_strict_tail_lt_one {N Bdis : ℕ} [NeZero N] (hB : 1 ≤ Bdis) :
    ∃ r ∈ discreteFeasibleSet N Bdis, ∀ i : Fin N, i ≠ 0 → r i < 1 := by
  have hc00_pos : 0 < Matrix.dctIV N 0 0 := Matrix.dctIV_zero_pos N 0
  have hc00_ne : Matrix.dctIV N 0 0 ≠ 0 := hc00_pos.ne'
  have hc00_inv : 0 ≤ (Matrix.dctIV N 0 0)⁻¹ := inv_nonneg.mpr hc00_pos.le
  let c₀ : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun k : Fin N ↦ if k = 0 then (Matrix.dctIV N 0 0)⁻¹ else 0
  refine ⟨Matrix.dctIVEquiv N c₀, ?_, ?_⟩
  · have hcc : Matrix.dctIVEquiv N (Matrix.dctIVEquiv N c₀) = c₀ :=
      Matrix.dctIVEquiv_dctIVEquiv N c₀
    have hcoord : ∀ n : Fin N,
        (Matrix.dctIVEquiv N c₀) n = Matrix.dctIV N 0 n / Matrix.dctIV N 0 0 := by
      intro n
      rw [Matrix.dctIVEquiv_apply]
      simp [c₀, div_eq_mul_inv, mul_comm]
    rw [mem_discreteFeasibleSet_iff, hcc]
    refine ⟨⟨?_, fun n ↦ ?_⟩, fun k ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hcoord 0, div_self hc00_ne]
    · rw [hcoord n, div_le_one hc00_pos]
      exact Matrix.dctIV_zero_le_zero_zero N n
    · dsimp [c₀]
      split_ifs
      · exact hc00_inv
      · exact le_rfl
    · have hk0 : k ≠ 0 := by
        intro hk_eq
        subst hk_eq
        simp only [Fin.val_zero] at hk
        omega
      simp [c₀, hk0]
  · intro i hi
    have hcoord :
        (Matrix.dctIVEquiv N c₀) i = Matrix.dctIV N 0 i / Matrix.dctIV N 0 0 := by
      rw [Matrix.dctIVEquiv_apply]
      simp [c₀, div_eq_mul_inv, mul_comm]
    rw [hcoord, div_lt_one hc00_pos]
    exact Matrix.dctIV_zero_strictAnti N (Fin.pos_iff_ne_zero.mpr hi)

/-- Joint non-vacuity of the discretized feasible polyhedron for every $N \ge 1$ and
$B_{\rm dis} \ge 1$. -/
theorem nonempty_discreteFeasibleSet_of_one_le {N Bdis : ℕ} [NeZero N] (hB : 1 ≤ Bdis) :
    (discreteFeasibleSet N Bdis).Nonempty :=
  let ⟨r, hr, _⟩ := exists_feasible_strict_tail_lt_one hB
  ⟨r, hr⟩

/-- Joint non-vacuity witness demonstrating that for every $N \ge 1$, $B_{\rm dis} \ge 1$,
$\mathrm{SNR}_{\rm D} > 0$, and $\epsilon_{\max} \ge 0$, there exists a feasible point
$\mathbf{r} \in \mathcal{S}$ where `zzbDiscreteObj` and `zzbDiscreteGrad` are Fréchet
differentiable and `zzbDiscreteHessian` is positive semi-definite. -/
theorem exists_feasible_zzb_diff_witness {N Bdis : ℕ} [NeZero N] (hB : 1 ≤ Bdis)
    {snrD εMax : ℝ} (hsnr : 0 < snrD) (hε : 0 ≤ εMax) :
    ∃ r ∈ discreteFeasibleSet N Bdis,
      (∀ i : Fin N, i ≠ 0 → r i < 1) ∧
      (zzbDiscreteHessian snrD εMax N r).PosSemidef ∧
      HasFDerivAt (zzbDiscreteObj snrD εMax N) (innerSL ℝ (zzbDiscreteGrad snrD εMax N r)) r ∧
      HasFDerivAt (zzbDiscreteGrad snrD εMax N) (zzbDiscreteHessianCLM snrD εMax N r) r := by
  obtain ⟨r, hr_mem, hr_lt⟩ := exists_feasible_strict_tail_lt_one (N := N) (Bdis := Bdis) hB
  exact ⟨r, hr_mem, hr_lt,
    posSemidef_zzbDiscreteHessian hsnr.le hε N hr_lt,
    hasFDerivAt_zzbDiscreteObj hsnr εMax N hr_lt,
    hasFDerivAt_zzbDiscreteGrad snrD εMax N hr_lt⟩

/-- **Proposition 2** — objective convexity restricted to the discretized
feasible set $\mathcal{S} = \mathcal{T} \cap \mathcal{F}$. -/
theorem convexOn_zzbDiscreteObj_discreteFeasibleSet {snrD εMax : ℝ} (hsnr : 0 ≤ snrD)
    (hε : 0 ≤ εMax) (N Bdis : ℕ) [NeZero N] :
    ConvexOn ℝ (discreteFeasibleSet N Bdis) (zzbDiscreteObj snrD εMax N) := by
  have hsub : discreteFeasibleSet N Bdis ⊆
      {r : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, r i ≤ 1} := by
    intro r hr
    exact (mem_discreteFeasibleSet_iff.mp hr).1.2
  exact (convexOn_zzbDiscreteObj hsnr hε N).subset hsub (convex_discreteFeasibleSet N Bdis)

/-- Strict convexity of `zzbDiscreteObj snrD εMax N` on `discreteFeasibleSet N Bdis` whenever
$\mathrm{SNR}_{\rm D} > 0$ and $\epsilon_{\max} > 0$: because $r_0 = 1$ is fixed on $\mathcal{S}$,
any two distinct feasible vectors differ at some lag $i \ne 0$ with $x_i > 0$. -/
theorem strictConvexOn_zzbDiscreteObj_discreteFeasibleSet {snrD εMax : ℝ} (hsnr : 0 < snrD)
    (hε : 0 < εMax) (N Bdis : ℕ) [NeZero N] :
    StrictConvexOn ℝ (discreteFeasibleSet N Bdis) (zzbDiscreteObj snrD εMax N) := by
  refine ⟨convex_discreteFeasibleSet N Bdis, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hscalar := convexOn_zzbScalarKernel_Iic hsnr.le
  have hscalar_strict := strictConvexOn_zzbScalarKernel_Iic hsnr
  have hx_mem := mem_discreteFeasibleSet_iff.mp hx
  have hy_mem := mem_discreteFeasibleSet_iff.mp hy
  have hne_coord : ∃ i : Fin N, x i ≠ y i := by
    by_contra! hall
    exact hxy (WithLp.equiv 2 (Fin N → ℝ) |>.injective (funext hall))
  obtain ⟨i₀, hi₀_ne⟩ := hne_coord
  have hi₀_nz : i₀ ≠ 0 := by
    intro h0
    subst h0
    exact hi₀_ne (hx_mem.1.1.trans hy_mem.1.1.symm)
  have hi₀_val : i₀.1 ≠ 0 := Fin.val_ne_of_ne hi₀_nz
  have hN2 : 2 ≤ N := by
    have hlt := i₀.isLt
    omega
  simp only [zzbDiscreteObj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hconv := hscalar.2 (hx_mem.1.2 i) (hy_mem.1.2 i) ha.le hb.le hab
    simp only [smul_eq_mul] at hconv
    calc samplePoint εMax N i * zzbScalarKernel snrD (a * x i + b * y i)
        ≤ samplePoint εMax N i *
            (a * zzbScalarKernel snrD (x i) + b * zzbScalarKernel snrD (y i)) :=
          mul_le_mul_of_nonneg_left hconv (samplePoint_nonneg hε.le N i)
      _ = a * (samplePoint εMax N i * zzbScalarKernel snrD (x i)) +
            b * (samplePoint εMax N i * zzbScalarKernel snrD (y i)) := by ring
  · have hstrict := hscalar_strict.2 (hx_mem.1.2 i₀) (hy_mem.1.2 i₀) hi₀_ne ha hb hab
    have hwi : 0 < samplePoint εMax N i₀ := samplePoint_pos hε hN2 hi₀_val
    simp only [smul_eq_mul] at hstrict
    calc samplePoint εMax N i₀ * zzbScalarKernel snrD (a * x i₀ + b * y i₀)
        < samplePoint εMax N i₀ *
            (a * zzbScalarKernel snrD (x i₀) + b * zzbScalarKernel snrD (y i₀)) :=
          mul_lt_mul_of_pos_left hstrict hwi
      _ = a * (samplePoint εMax N i₀ * zzbScalarKernel snrD (x i₀)) +
            b * (samplePoint εMax N i₀ * zzbScalarKernel snrD (y i₀)) := by ring

/-- Uniform Euclidean norm bound on `discreteFeasibleSet N Bdis`: every $\mathbf{r} \in \mathcal{S}$
has non-negative DCT-IV spectrum summing against row $0$ to $r_0 = 1$, hence satisfies
$\|\mathbf{r}\| \le \sqrt{\sum_{k=0}^{N-1} [\mathbf{C}_N]_{0,k}^{-2}}$. -/
theorem norm_le_of_mem_discreteFeasibleSet {N Bdis : ℕ} [NeZero N]
    {r : EuclideanSpace ℝ (Fin N)} (hr : r ∈ discreteFeasibleSet N Bdis) :
    ‖r‖ ≤ Real.sqrt (∑ k : Fin N, (Matrix.dctIV N 0 k)⁻¹ ^ 2) := by
  have hr_mem := mem_discreteFeasibleSet_iff.mp hr
  let c : EuclideanSpace ℝ (Fin N) := Matrix.dctIVEquiv N r
  have hc_nonneg : ∀ k : Fin N, 0 ≤ c k := hr_mem.2.1
  have hr_eq : Matrix.dctIVEquiv N c = r := Matrix.dctIVEquiv_dctIVEquiv N r
  have hsum_one : ∑ k : Fin N, Matrix.dctIV N 0 k * c k = 1 := by
    have h0 : (Matrix.dctIVEquiv N c) 0 = 1 := by rw [hr_eq, hr_mem.1.1]
    simpa [Matrix.dctIVEquiv_apply] using h0
  have hc_le : ∀ k : Fin N, c k ≤ (Matrix.dctIV N 0 k)⁻¹ := by
    intro k
    have hpos : 0 < Matrix.dctIV N 0 k := Matrix.dctIV_zero_pos N k
    have hterm_le : Matrix.dctIV N 0 k * c k ≤ ∑ j : Fin N, Matrix.dctIV N 0 j * c j :=
      Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (Matrix.dctIV_zero_pos N j).le (hc_nonneg j))
        (Finset.mem_univ k)
    rw [hsum_one] at hterm_le
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    linarith
  have hnorm_sq : ‖r‖ ^ 2 ≤ ∑ k : Fin N, (Matrix.dctIV N 0 k)⁻¹ ^ 2 := by
    rw [← Matrix.norm_dctIVEquiv N r, show Matrix.dctIVEquiv N r = c from rfl,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact pow_le_pow_left₀ (hc_nonneg k) (hc_le k) 2
  exact Real.le_sqrt_of_sq_le hnorm_sq

/-- Boundedness of the discretized feasible polytope $\mathcal{S}$ in
`EuclideanSpace ℝ (Fin N)`. -/
theorem isBounded_discreteFeasibleSet (N Bdis : ℕ) [NeZero N] :
    Bornology.IsBounded (discreteFeasibleSet N Bdis) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N)))
    (r := Real.sqrt (∑ k : Fin N, (Matrix.dctIV N 0 k)⁻¹ ^ 2))).subset fun r hr ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_discreteFeasibleSet hr

/-- Compactness of the discretized feasible polytope $\mathcal{S}$ in
`EuclideanSpace ℝ (Fin N)`. -/
theorem isCompact_discreteFeasibleSet (N Bdis : ℕ) [NeZero N] :
    IsCompact (discreteFeasibleSet N Bdis) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_discreteFeasibleSet N Bdis)
    (isBounded_discreteFeasibleSet N Bdis)

/-- **Proposition 2 — Achievability of Global Optimum**: for every $N \ge 1$, $B_{\rm dis} \ge 1$,
$\mathrm{SNR}_{\rm D} \in \mathbb{R}$, and $\epsilon_{\max} \in \mathbb{R}$, the discretized ZZB
objective attains a global minimum on $\mathcal{S}$. -/
theorem exists_isMinOn_zzbDiscreteObj {N Bdis : ℕ} [NeZero N] (hB : 1 ≤ Bdis)
    (snrD εMax : ℝ) :
    ∃ rStar ∈ discreteFeasibleSet N Bdis,
      IsMinOn (zzbDiscreteObj snrD εMax N) (discreteFeasibleSet N Bdis) rStar :=
  (isCompact_discreteFeasibleSet N Bdis).exists_isMinOn
    (nonempty_discreteFeasibleSet_of_one_le hB)
    (continuous_zzbDiscreteObj snrD εMax N).continuousOn

/-- **Proposition 2 — Uniqueness of Global Optimum**: for $\mathrm{SNR}_{\rm D} > 0$ and
$\epsilon_{\max} > 0$, any two global minimizers of `zzbDiscreteObj snrD εMax N` on $\mathcal{S}$
coincide. -/
theorem eq_of_isMinOn_discreteFeasibleSet {N Bdis : ℕ} [NeZero N] {snrD εMax : ℝ}
    (hsnr : 0 < snrD) (hε : 0 < εMax) {r₁ r₂ : EuclideanSpace ℝ (Fin N)}
    (hr₁ : r₁ ∈ discreteFeasibleSet N Bdis) (hr₂ : r₂ ∈ discreteFeasibleSet N Bdis)
    (hmin₁ : IsMinOn (zzbDiscreteObj snrD εMax N) (discreteFeasibleSet N Bdis) r₁)
    (hmin₂ : IsMinOn (zzbDiscreteObj snrD εMax N) (discreteFeasibleSet N Bdis) r₂) :
    r₁ = r₂ :=
  (strictConvexOn_zzbDiscreteObj_discreteFeasibleSet hsnr hε N Bdis).eq_of_isMinOn
    hmin₁ hmin₂ hr₁ hr₂

/-- **Proposition 2 — Local-to-Global Optimality**: every local minimizer on the convex feasible
polytope $\mathcal{S}$ is a global minimizer on $\mathcal{S}$ whenever $\mathrm{SNR}_{\rm D} \ge 0$
and $\epsilon_{\max} \ge 0$. -/
theorem isMinOn_discreteFeasibleSet_of_isLocalMinOn {N Bdis : ℕ} [NeZero N] {snrD εMax : ℝ}
    (hsnr : 0 ≤ snrD) (hε : 0 ≤ εMax) {r : EuclideanSpace ℝ (Fin N)}
    (hr : r ∈ discreteFeasibleSet N Bdis)
    (hloc : IsLocalMinOn (zzbDiscreteObj snrD εMax N) (discreteFeasibleSet N Bdis) r) :
    IsMinOn (zzbDiscreteObj snrD εMax N) (discreteFeasibleSet N Bdis) r := by
  intro y hy
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ (1 - t) • r + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ discreteFeasibleSet N Bdis := fun t ht ↦
    convex_discreteFeasibleSet N Bdis hr hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_tend : Tendsto γ (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝[discreteFeasibleSet N Bdis] r) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : γ 0 = r := by simp [γ]
      rw [← h0]
      exact (hγ_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht ↦ hγ_mem t (Ioc_subset_Icc_self ht)
  have hev : ∀ᶠ t in 𝓝[Set.Ioc (0 : ℝ) 1] 0,
      zzbDiscreteObj snrD εMax N r ≤ zzbDiscreteObj snrD εMax N (γ t) :=
    hloc.filter_mono hγ_tend
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hδ⟩
  let t : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have ht_pos : 0 < t := by positivity
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_lt_δ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hle_γ := hδ ht_lt_δ ⟨ht_pos, ht_le_one⟩
  have hconv := (convexOn_zzbDiscreteObj_discreteFeasibleSet hsnr hε N Bdis).2 hr hy
    (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconv
  change zzbDiscreteObj snrD εMax N r ≤ zzbDiscreteObj snrD εMax N (γ t) at hle_γ
  dsimp [γ] at hle_γ
  have hle_lin : zzbDiscreteObj snrD εMax N r ≤
      (1 - t) * zzbDiscreteObj snrD εMax N r + t * zzbDiscreteObj snrD εMax N y :=
    hle_γ.trans hconv
  have hmul_nonneg : 0 ≤ t * (zzbDiscreteObj snrD εMax N y - zzbDiscreteObj snrD εMax N r) := by
    linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul_nonneg ht_pos)

end FeasiblePolyhedra

/-! ### 3. Closed-Form Temporal and Frequency Projections (Eq. (13)) -/

section ClosedFormProjections

/-- Closed-form Euclidean projection $\mathcal{P}_{\mathcal{T}}(\mathbf{x})$ onto the temporal
feasible set $\mathcal{T}$ (Eq. (13a)): sets the zero-lag entry to $1$ and clips entries $> 1$
to $1$. -/
noncomputable def temporalProj (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ if i.1 = 0 ∨ 1 < x i then 1 else x i

/-- Vector-level definitional formula for `temporalProj`. -/
theorem temporalProj_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    temporalProj N x =
      WithLp.toLp 2 fun i : Fin N ↦ if i.1 = 0 ∨ 1 < x i then 1 else x i := by
  rfl

/-- Entrywise evaluation of `temporalProj`. -/
@[simp, grind =]
theorem temporalProj_apply (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    temporalProj N x i = if i.1 = 0 ∨ 1 < x i then 1 else x i := by
  rfl

/-- `temporalProj N x` belongs to `temporalFeasibleSet N`. -/
theorem temporalProj_mem (N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    temporalProj N x ∈ temporalFeasibleSet N := by
  rw [mem_temporalFeasibleSet_iff]
  refine ⟨by simp, fun i ↦ ?_⟩
  rw [temporalProj_apply]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    exact h.2

/-- Exactness of the closed-form temporal projection (Eq. (13a)): `temporalProj N x` equals the
Hilbert-space metric projection `Optimization.metricProj (temporalFeasibleSet N) x`. -/
theorem temporalProj_eq_metricProj (N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    temporalProj N x = Optimization.metricProj (temporalFeasibleSet N) x := by
  rw [Optimization.eq_metricProj_iff (temporalFeasibleSet_nonempty N)
    (isClosed_temporalFeasibleSet N) (convex_temporalFeasibleSet N)]
  refine ⟨temporalProj_mem N x, fun y hy ↦ ?_⟩
  rw [mem_temporalFeasibleSet_iff] at hy
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [temporalProj_apply]
  split_ifs with h
  · rcases h with hi0 | hxi
    · have hi : i = 0 := Fin.ext hi0
      subst hi
      simp [hy.1]
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hy.2 i]) (by linarith)
  · simp

/-- Closed-form Euclidean projection $\mathcal{P}_{\mathcal{F}}(\mathbf{x})$ onto the frequency
feasible set $\mathcal{F}$ (Eq. (13b)): zeros negative spectral components and components above
$B_{\rm dis}$ in the DCT-IV domain and transforms back via $\mathbf{C}^{-1} = \mathbf{C}$. -/
noncomputable def frequencyProj (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Matrix.dctIVEquiv N
    (WithLp.toLp 2 fun i : Fin N ↦
      if Bdis ≤ i.1 ∨ (Matrix.dctIVEquiv N x) i < 0 then 0 else (Matrix.dctIVEquiv N x) i)

/-- Vector-level definitional formula for `frequencyProj`. -/
theorem frequencyProj_def (N Bdis : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    frequencyProj N Bdis x =
      Matrix.dctIVEquiv N
        (WithLp.toLp 2 fun i : Fin N ↦
          if Bdis ≤ i.1 ∨ (Matrix.dctIVEquiv N x) i < 0 then 0 else (Matrix.dctIVEquiv N x) i) := by
  rfl

/-- DCT-IV spectral coordinate formula for `frequencyProj`. -/
theorem dctIVEquiv_frequencyProj_apply (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (Matrix.dctIVEquiv N (frequencyProj N Bdis x)) i =
      if Bdis ≤ i.1 ∨ (Matrix.dctIVEquiv N x) i < 0 then 0 else (Matrix.dctIVEquiv N x) i := by
  rw [frequencyProj_def, Matrix.dctIVEquiv_dctIVEquiv]

/-- `frequencyProj N Bdis x` belongs to `frequencyFeasibleSet N Bdis`. -/
theorem frequencyProj_mem (N Bdis : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    frequencyProj N Bdis x ∈ frequencyFeasibleSet N Bdis := by
  rw [mem_frequencyFeasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [dctIVEquiv_frequencyProj_apply]
    split_ifs with h
    · exact le_rfl
    · push Not at h
      exact h.2
  · rw [dctIVEquiv_frequencyProj_apply]
    simp [hi]

/-- Exactness of the closed-form frequency projection (Eq. (13b)): `frequencyProj N Bdis x`
equals the Hilbert-space metric projection
`Optimization.metricProj (frequencyFeasibleSet N Bdis) x`. -/
theorem frequencyProj_eq_metricProj (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) :
    frequencyProj N Bdis x = Optimization.metricProj (frequencyFeasibleSet N Bdis) x := by
  rw [Optimization.eq_metricProj_iff (frequencyFeasibleSet_nonempty N Bdis)
    (isClosed_frequencyFeasibleSet N Bdis) (convex_frequencyFeasibleSet N Bdis)]
  refine ⟨frequencyProj_mem N Bdis x, fun y hy ↦ ?_⟩
  rw [mem_frequencyFeasibleSet_iff] at hy
  rw [← Matrix.inner_dctIVEquiv N (x - frequencyProj N Bdis x) (y - frequencyProj N Bdis x)]
  simp only [map_sub, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [dctIVEquiv_frequencyProj_apply]
  split_ifs with h
  · rcases h with hB | hcx
    · simp [hy.2 i hB]
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.1 i]) (by linarith)
  · simp

end ClosedFormProjections

/-! ### 4. Dykstra's Projection Subproblem (Eqs. (11a)–(11b)) -/

section DykstraProjection

/-- Primary Dykstra iterate $\mathbf{x}_k$ for projecting $\mathbf{x}$ onto
$\mathcal{S} = \mathcal{T} \cap \mathcal{F}$. -/
noncomputable def dykstraProjectionX (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  Optimization.dykstraX (temporalFeasibleSet N) (frequencyFeasibleSet N Bdis) x k

/-- Definitional formula for `dykstraProjectionX`. -/
theorem dykstraProjectionX_def (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    dykstraProjectionX N Bdis x k =
      Optimization.dykstraX (temporalFeasibleSet N) (frequencyFeasibleSet N Bdis) x k := by
  rfl

/-- Intermediate temporal-projection iterate $\mathbf{a}_k$ in Dykstra's subproblem. -/
noncomputable def dykstraProjectionA (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  Optimization.dykstraA (temporalFeasibleSet N) (frequencyFeasibleSet N Bdis) x k

/-- Definitional formula for `dykstraProjectionA`. -/
theorem dykstraProjectionA_def (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    dykstraProjectionA N Bdis x k =
      Optimization.dykstraA (temporalFeasibleSet N) (frequencyFeasibleSet N Bdis) x k := by
  rfl

/-- Temporal normal-cone increment $\mathbf{p}_k$ in Dykstra's subproblem. -/
noncomputable def dykstraProjectionP (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  Optimization.dykstraP (temporalFeasibleSet N) (frequencyFeasibleSet N Bdis) x k

/-- Definitional formula for `dykstraProjectionP`. -/
theorem dykstraProjectionP_def (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    dykstraProjectionP N Bdis x k =
      Optimization.dykstraP (temporalFeasibleSet N) (frequencyFeasibleSet N Bdis) x k := by
  rfl

/-- Frequency normal-cone increment $\mathbf{q}_k$ in Dykstra's subproblem. -/
noncomputable def dykstraProjectionQ (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  Optimization.dykstraQ (temporalFeasibleSet N) (frequencyFeasibleSet N Bdis) x k

/-- Definitional formula for `dykstraProjectionQ`. -/
theorem dykstraProjectionQ_def (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    dykstraProjectionQ N Bdis x k =
      Optimization.dykstraQ (temporalFeasibleSet N) (frequencyFeasibleSet N Bdis) x k := by
  rfl

/-- Initial primary iterate $\mathbf{x}_0 = \mathbf{x}$. -/
@[simp, grind =]
theorem dykstraProjectionX_zero (N Bdis : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    dykstraProjectionX N Bdis x 0 = x :=
  Optimization.dykstraX_zero _ _ x

/-- Initial temporal increment $\mathbf{p}_0 = \mathbf{0}$. -/
@[simp, grind =]
theorem dykstraProjectionP_zero (N Bdis : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    dykstraProjectionP N Bdis x 0 = 0 :=
  Optimization.dykstraP_zero _ _ x

/-- Initial frequency increment $\mathbf{q}_0 = \mathbf{0}$. -/
@[simp, grind =]
theorem dykstraProjectionQ_zero (N Bdis : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    dykstraProjectionQ N Bdis x 0 = 0 :=
  Optimization.dykstraQ_zero _ _ x

/-- **Eq. (11a) first relation**:
$\mathbf{a}_k = \mathcal{P}_{\mathcal{T}}(\mathbf{x}_k + \mathbf{p}_k)$ expressed via the
closed-form temporal projection `temporalProj`. -/
theorem dykstraProjectionA_eq (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    dykstraProjectionA N Bdis x k =
      temporalProj N (dykstraProjectionX N Bdis x k + dykstraProjectionP N Bdis x k) := by
  rw [dykstraProjectionA_def, Optimization.dykstraA_eq, ← temporalProj_eq_metricProj]
  rfl

/-- **Eq. (11a) second relation**:
$\mathbf{p}_{k+1} = \mathbf{x}_k + \mathbf{p}_k - \mathbf{a}_k$. -/
theorem dykstraProjectionP_succ (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    dykstraProjectionP N Bdis x (k + 1) =
      dykstraProjectionX N Bdis x k + dykstraProjectionP N Bdis x k -
        dykstraProjectionA N Bdis x k :=
  Optimization.dykstraP_succ _ _ x k

/-- **Eq. (11b) first relation**:
$\mathbf{x}_{k+1} = \mathcal{P}_{\mathcal{F}}(\mathbf{a}_k + \mathbf{q}_k)$ expressed via the
closed-form frequency projection `frequencyProj`. -/
theorem dykstraProjectionX_succ (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    dykstraProjectionX N Bdis x (k + 1) =
      frequencyProj N Bdis (dykstraProjectionA N Bdis x k + dykstraProjectionQ N Bdis x k) := by
  rw [dykstraProjectionX_def, Optimization.dykstraX_succ, ← frequencyProj_eq_metricProj]
  rfl

/-- **Eq. (11b) second relation**:
$\mathbf{q}_{k+1} = \mathbf{a}_k + \mathbf{q}_k - \mathbf{x}_{k+1}$. -/
theorem dykstraProjectionQ_succ (N Bdis : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    dykstraProjectionQ N Bdis x (k + 1) =
      dykstraProjectionA N Bdis x k + dykstraProjectionQ N Bdis x k -
        dykstraProjectionX N Bdis x (k + 1) :=
  Optimization.dykstraQ_succ _ _ x k

/-- Strong Boyle–Dykstra convergence of $\mathbf{x}_k$ to $\mathcal{P}_{\mathcal{S}}(\mathbf{x})$
whenever $\mathcal{S} = \mathcal{T} \cap \mathcal{F}$ is nonempty. -/
theorem tendsto_dykstraProjectionX {N Bdis : ℕ} [NeZero N]
    (hS : (discreteFeasibleSet N Bdis).Nonempty)
    (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (dykstraProjectionX N Bdis x) atTop
      (𝓝 (Optimization.metricProj (discreteFeasibleSet N Bdis) x)) := by
  rw [discreteFeasibleSet_def] at hS ⊢
  exact Optimization.tendsto_dykstraX hS (isClosed_temporalFeasibleSet N)
    (convex_temporalFeasibleSet N) (isClosed_frequencyFeasibleSet N Bdis)
    (convex_frequencyFeasibleSet N Bdis) x

end DykstraProjection

/-! ### 5. Projected-Gradient Method and Algorithm 1 (, Eqs. (9a)–(9b)) -/

section ProjectedGradientAlgorithm

/-- Exact outer projected-gradient step (Eqs. (9a)–(9b)):
$\mathbf{r}^{(l)} = \mathbf{r}^{(l-1)} +
\alpha_{l-1}\big(\mathcal{P}_{\mathcal{S}}(\mathbf{r}^{(l-1)} -
\sigma \nabla \zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r}^{(l-1)})) - \mathbf{r}^{(l-1)}\big)$. -/
noncomputable def zzbProjectedGradientStep (N Bdis : ℕ) [NeZero N]
    (snrD εMax σ α : ℝ) (r : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  r + α • (Optimization.metricProj (discreteFeasibleSet N Bdis)
    (r - σ • zzbDiscreteGrad snrD εMax N r) - r)

/-- Definitional formula for `zzbProjectedGradientStep`. -/
theorem zzbProjectedGradientStep_def (N Bdis : ℕ) [NeZero N]
    (snrD εMax σ α : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    zzbProjectedGradientStep N Bdis snrD εMax σ α r =
      r + α • (Optimization.metricProj (discreteFeasibleSet N Bdis)
        (r - σ • zzbDiscreteGrad snrD εMax N r) - r) := by
  rfl

/-- Armijo sufficient-decrease condition along the feasible direction
$\mathbf{u} - \mathbf{r}$ with
$\mathbf{u} = \mathcal{P}_{\mathcal{S}}(\mathbf{r} -
\sigma \nabla \zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r}))$. -/
noncomputable def zzbArmijoCondition (N Bdis : ℕ) [NeZero N]
    (snrD εMax σ c₁ α : ℝ) (r : EuclideanSpace ℝ (Fin N)) : Prop :=
  let u := Optimization.metricProj (discreteFeasibleSet N Bdis)
    (r - σ • zzbDiscreteGrad snrD εMax N r)
  Optimization.SatisfiesArmijo
    (fun t : ℝ ↦ zzbDiscreteObj snrD εMax N (r + t • (u - r))) c₁ α

/-- Definitional formula for `zzbArmijoCondition`. -/
theorem zzbArmijoCondition_def (N Bdis : ℕ) [NeZero N]
    (snrD εMax σ c₁ α : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    zzbArmijoCondition N Bdis snrD εMax σ c₁ α r =
      let u := Optimization.metricProj (discreteFeasibleSet N Bdis)
        (r - σ • zzbDiscreteGrad snrD εMax N r)
      Optimization.SatisfiesArmijo
        (fun t : ℝ ↦ zzbDiscreteObj snrD εMax N (r + t • (u - r))) c₁ α := by
  rfl

/-- Expanded equivalence for `zzbArmijoCondition`. -/
@[simp, grind =]
theorem zzbArmijoCondition_iff (N Bdis : ℕ) [NeZero N]
    (snrD εMax σ c₁ α : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    zzbArmijoCondition N Bdis snrD εMax σ c₁ α r ↔
      let u := Optimization.metricProj (discreteFeasibleSet N Bdis)
        (r - σ • zzbDiscreteGrad snrD εMax N r)
      0 < α ∧ zzbDiscreteObj snrD εMax N (r + α • (u - r)) ≤
        zzbDiscreteObj snrD εMax N r +
          c₁ * α * deriv (fun t : ℝ ↦ zzbDiscreteObj snrD εMax N (r + t • (u - r))) 0 := by
  rw [zzbArmijoCondition_def]
  dsimp only
  rw [Optimization.satisfiesArmijo_iff]
  simp

/-- Feasibility preservation of `zzbProjectedGradientStep`: for $\mathbf{r} \in \mathcal{S}$,
$\alpha \in [0, 1]$, and $\mathcal{S} \ne \emptyset$, the updated iterate remains in
$\mathcal{S}$. -/
theorem zzbProjectedGradientStep_mem_feasible {N Bdis : ℕ} [NeZero N]
    (hS : (discreteFeasibleSet N Bdis).Nonempty)
    {snrD εMax σ α : ℝ} {r : EuclideanSpace ℝ (Fin N)}
    (hr : r ∈ discreteFeasibleSet N Bdis) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    zzbProjectedGradientStep N Bdis snrD εMax σ α r ∈ discreteFeasibleSet N Bdis := by
  rw [zzbProjectedGradientStep_def]
  set u := Optimization.metricProj (discreteFeasibleSet N Bdis)
    (r - σ • zzbDiscreteGrad snrD εMax N r)
  have hu : u ∈ discreteFeasibleSet N Bdis :=
    Optimization.metricProj_mem hS (isClosed_discreteFeasibleSet N Bdis)
      (convex_discreteFeasibleSet N Bdis) _
  have hcomb : r + α • (u - r) = (1 - α) • r + α • u := by
    module
  rw [hcomb]
  exact convex_discreteFeasibleSet N Bdis hr hu (by linarith [hα.2]) hα.1 (by ring)

/-- Directional derivative of `zzbDiscreteObj snrD εMax N` along `r + t • v` at `t = 0`. -/
theorem hasDerivAt_zzbDiscreteObj_line {snrD : ℝ} (hsnr : 0 < snrD) (εMax : ℝ)
    {N : ℕ} [NeZero N] {r v : EuclideanSpace ℝ (Fin N)}
    (hr : ∀ i : Fin N, i ≠ 0 → r i < 1) :
    HasDerivAt (fun t : ℝ ↦ zzbDiscreteObj snrD εMax N (r + t • v))
      ⟪zzbDiscreteGrad snrD εMax N r, v⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ r + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add r
  have hf : HasFDerivAt (zzbDiscreteObj snrD εMax N)
      (innerSL ℝ (zzbDiscreteGrad snrD εMax N r)) (r + (0 : ℝ) • v) := by
    simpa using hasFDerivAt_zzbDiscreteObj hsnr εMax N hr
  have hcomp := hf.comp_hasDerivAt 0 hline
  simpa [Function.comp_def] using hcomp

/-- Projected-gradient descent inequality: for $\mathbf{r} \in \mathcal{S}$, $\sigma > 0$, and
$\mathbf{u} = \mathcal{P}_{\mathcal{S}}(\mathbf{r} -
\sigma \nabla \zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r}))$, the directional inner product satisfies
$\langle \nabla \zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r}), \mathbf{u} - \mathbf{r}\rangle \le
-\frac{1}{\sigma}\|\mathbf{u} - \mathbf{r}\|^2$. -/
theorem inner_zzbDiscreteGrad_proj_sub_le {N Bdis : ℕ} [NeZero N] (snrD εMax : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {r : EuclideanSpace ℝ (Fin N)}
    (hr : r ∈ discreteFeasibleSet N Bdis) :
    let u := Optimization.metricProj (discreteFeasibleSet N Bdis)
      (r - σ • zzbDiscreteGrad snrD εMax N r)
    ⟪zzbDiscreteGrad snrD εMax N r, u - r⟫_ℝ ≤ -(1 / σ) * ‖u - r‖ ^ 2 :=
  Optimization.inner_neg_smul_metricProj_le (isClosed_discreteFeasibleSet N Bdis)
    (convex_discreteFeasibleSet N Bdis) hr (zzbDiscreteGrad snrD εMax N r) hσ

/-- Strict negativity of the directional gradient when the projected-gradient iterate $\mathbf{u}$
differs from $\mathbf{r}$. -/
theorem inner_zzbDiscreteGrad_proj_sub_lt_zero {N Bdis : ℕ} [NeZero N] (snrD εMax : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {r : EuclideanSpace ℝ (Fin N)}
    (hr : r ∈ discreteFeasibleSet N Bdis)
    (hne : Optimization.metricProj (discreteFeasibleSet N Bdis)
      (r - σ • zzbDiscreteGrad snrD εMax N r) ≠ r) :
    let u := Optimization.metricProj (discreteFeasibleSet N Bdis)
      (r - σ • zzbDiscreteGrad snrD εMax N r)
    ⟪zzbDiscreteGrad snrD εMax N r, u - r⟫_ℝ < 0 := by
  have hle := inner_zzbDiscreteGrad_proj_sub_le snrD εMax hσ hr
  have hnorm_pos : 0 <
      ‖Optimization.metricProj (discreteFeasibleSet N Bdis)
        (r - σ • zzbDiscreteGrad snrD εMax N r) - r‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hneg : -(1 / σ) *
      ‖Optimization.metricProj (discreteFeasibleSet N Bdis)
        (r - σ • zzbDiscreteGrad snrD εMax N r) - r‖ ^ 2 < 0 := by
    nlinarith [one_div_pos.mpr hσ, sq_pos_of_pos hnorm_pos]
  exact lt_of_le_of_lt hle hneg

/-- Fixed-point optimality of the projected-gradient update: if
$\mathcal{P}_{\mathcal{S}}(\mathbf{r} - \sigma \nabla \zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r}))
= \mathbf{r}$ at a differentiable feasible point $\mathbf{r} \in \mathcal{S}$, then $\mathbf{r}$
is a global minimizer of `zzbDiscreteObj snrD εMax N` on $\mathcal{S}$. -/
theorem isMinOn_discreteFeasibleSet_of_proj_eq_self {N Bdis : ℕ} [NeZero N]
    {snrD εMax σ : ℝ} (hsnr : 0 < snrD) (hε : 0 ≤ εMax) (hσ : 0 < σ)
    {r : EuclideanSpace ℝ (Fin N)} (hr : r ∈ discreteFeasibleSet N Bdis)
    (hr_lt : ∀ i : Fin N, i ≠ 0 → r i < 1)
    (hfix : Optimization.metricProj (discreteFeasibleSet N Bdis)
      (r - σ • zzbDiscreteGrad snrD εMax N r) = r) :
    IsMinOn (zzbDiscreteObj snrD εMax N) (discreteFeasibleSet N Bdis) r := by
  intro y hy
  have hvi : ⟪(r - σ • zzbDiscreteGrad snrD εMax N r) - r, y - r⟫_ℝ ≤ 0 := by
    simpa only [hfix] using Optimization.inner_sub_metricProj_le_zero ⟨r, hr⟩
      (isClosed_discreteFeasibleSet N Bdis) (convex_discreteFeasibleSet N Bdis)
      (r - σ • zzbDiscreteGrad snrD εMax N r) hy
  have hdir_nonneg : 0 ≤ ⟪zzbDiscreteGrad snrD εMax N r, y - r⟫_ℝ := by
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left] at hvi
    have hmul : 0 ≤ σ * ⟪zzbDiscreteGrad snrD εMax N r, y - r⟫_ℝ := by linarith
    exact nonneg_of_mul_nonneg_right hmul hσ
  let ψ : ℝ → ℝ := fun t ↦ zzbDiscreteObj snrD εMax N (r + t • (y - r))
  have hψ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hmem₁ : r + t₁ • (y - r) ∈ discreteFeasibleSet N Bdis := by
      have hcomb : r + t₁ • (y - r) = (1 - t₁) • r + t₁ • y := by module
      rw [hcomb]
      exact convex_discreteFeasibleSet N Bdis hr hy (sub_nonneg.mpr ht₁.2) ht₁.1
        (sub_add_cancel 1 t₁)
    have hmem₂ : r + t₂ • (y - r) ∈ discreteFeasibleSet N Bdis := by
      have hcomb : r + t₂ • (y - r) = (1 - t₂) • r + t₂ • y := by module
      rw [hcomb]
      exact convex_discreteFeasibleSet N Bdis hr hy (sub_nonneg.mpr ht₂.2) ht₂.1
        (sub_add_cancel 1 t₂)
    have hlin : r + (a * t₁ + b * t₂) • (y - r) =
        a • (r + t₁ • (y - r)) + b • (r + t₂ • (y - r)) := by
      calc r + (a * t₁ + b * t₂) • (y - r)
          = (a + b) • r + (a * t₁ + b * t₂) • (y - r) := by rw [hab, one_smul]
        _ = a • (r + t₁ • (y - r)) + b • (r + t₂ • (y - r)) := by module
    dsimp [ψ]
    rw [hlin]
    exact (convexOn_zzbDiscreteObj_discreteFeasibleSet hsnr.le hε N Bdis).2
      hmem₁ hmem₂ ha hb hab
  have hψ_diff0 : HasDerivAt ψ ⟪zzbDiscreteGrad snrD εMax N r, y - r⟫_ℝ 0 :=
    hasDerivAt_zzbDiscreteObj_line hsnr εMax hr_lt
  have hslope := hψ_conv.deriv_le_slope (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hψ_diff0.differentiableAt
  rw [hψ_diff0.deriv, slope_def_field] at hslope
  have hψ0 : ψ 0 = zzbDiscreteObj snrD εMax N r := by simp [ψ]
  have hψ1 : ψ 1 = zzbDiscreteObj snrD εMax N y := by simp [ψ]
  rw [hψ0, hψ1, sub_zero, div_one] at hslope
  exact sub_nonneg.mp (hdir_nonneg.trans hslope)

/-- Existence of an Armijo backtracking step size $\alpha \in (0, 1]$ whenever the projected
gradient direction is non-zero at a differentiable feasible iterate $\mathbf{r} \in \mathcal{S}$
with $r_i < 1$ for $i \ne 0$. -/
theorem exists_zzbArmijoCondition {N Bdis : ℕ} [NeZero N]
    {snrD εMax σ c₁ : ℝ} (hsnr : 0 < snrD) (hσ : 0 < σ) (hc₁ : c₁ < 1)
    {r : EuclideanSpace ℝ (Fin N)} (hr : r ∈ discreteFeasibleSet N Bdis)
    (hr_lt : ∀ i : Fin N, i ≠ 0 → r i < 1)
    (hne : Optimization.metricProj (discreteFeasibleSet N Bdis)
      (r - σ • zzbDiscreteGrad snrD εMax N r) ≠ r) :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1, zzbArmijoCondition N Bdis snrD εMax σ c₁ α r := by
  set u := Optimization.metricProj (discreteFeasibleSet N Bdis)
    (r - σ • zzbDiscreteGrad snrD εMax N r)
  let φ : ℝ → ℝ := fun t ↦ zzbDiscreteObj snrD εMax N (r + t • (u - r))
  have hu_mem : u ∈ discreteFeasibleSet N Bdis :=
    Optimization.metricProj_mem ⟨r, hr⟩ (isClosed_discreteFeasibleSet N Bdis)
      (convex_discreteFeasibleSet N Bdis) _
  have hu_le : ∀ i : Fin N, u i ≤ 1 := (mem_discreteFeasibleSet_iff.mp hu_mem).1.2
  have hφ_deriv0 : HasDerivAt φ ⟪zzbDiscreteGrad snrD εMax N r, u - r⟫_ℝ 0 :=
    hasDerivAt_zzbDiscreteObj_line hsnr εMax hr_lt
  have hd0_neg : deriv φ 0 < 0 := by
    rw [hφ_deriv0.deriv]
    exact inner_zzbDiscreteGrad_proj_sub_lt_zero snrD εMax hσ hr hne
  by_cases hfull : φ 1 ≤ φ 0 + c₁ * 1 * deriv φ 0
  · refine ⟨1, right_mem_Ioc.mpr zero_lt_one, ?_⟩
    rw [zzbArmijoCondition_iff]
    refine ⟨zero_lt_one, ?_⟩
    simpa [φ] using hfull
  · push Not at hfull
    have hcont : ContinuousOn φ (Set.Icc 0 1) :=
      ((continuous_zzbDiscreteObj snrD εMax N).comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hdiff_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ φ t := by
      intro t ht
      have ht_lt : ∀ i : Fin N, i ≠ 0 → (r + t • (u - r)) i < 1 := by
        intro i hi
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hri : r i < 1 := hr_lt i hi
        have hui : u i ≤ 1 := hu_le i
        have hcomb : (r + t • (u - r)) i = (1 - t) * r i + t * u i := by
          change r i + t * (u i - r i) = _
          ring
        rw [hcomb]
        linarith [mul_lt_mul_of_pos_left hri h1t, mul_le_mul_of_nonneg_left hui ht.1.le]
      have hline : HasDerivAt (fun s : ℝ ↦ r + s • (u - r)) (u - r) t := by
        simpa using ((hasDerivAt_id t).smul_const (u - r)).const_add r
      exact ((hasFDerivAt_zzbDiscreteObj hsnr εMax N ht_lt).comp_hasDerivAt t
        hline).differentiableAt
    obtain ⟨α, hα_mem, harm, _⟩ :=
      Optimization.exists_strictArmijo_and_deriv_eq_in_Ioo zero_lt_one hcont
        hφ_deriv0.differentiableAt hdiff_Ioo hd0_neg hc₁ hfull.le
    refine ⟨α, Ioo_subset_Ioc_self hα_mem, ?_⟩
    rw [zzbArmijoCondition_iff]
    refine ⟨hα_mem.1, ?_⟩
    simpa [φ] using harm.le

/-- Combined Armijo descent and feasibility theorem for Algorithm 1's outer projected-gradient
update: when $0 < c_1 < 1$, $\mathrm{SNR}_{\rm D} > 0$, $\sigma > 0$, and $\mathbf{r} \in
\mathcal{S}$ is non-stationary with $r_i < 1$ for $i \ne 0$, there exists a step size
$\alpha \in (0, 1]$ keeping the updated iterate inside $\mathcal{S}$ and strictly decreasing
`zzbDiscreteObj`. -/
theorem zzbProjectedGradientStep_armijo_mem_and_lt {N Bdis : ℕ} [NeZero N]
    {snrD εMax σ c₁ : ℝ} (hsnr : 0 < snrD) (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1)
    {r : EuclideanSpace ℝ (Fin N)} (hr : r ∈ discreteFeasibleSet N Bdis)
    (hr_lt : ∀ i : Fin N, i ≠ 0 → r i < 1)
    (hne : Optimization.metricProj (discreteFeasibleSet N Bdis)
      (r - σ • zzbDiscreteGrad snrD εMax N r) ≠ r) :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1,
      zzbArmijoCondition N Bdis snrD εMax σ c₁ α r ∧
      zzbProjectedGradientStep N Bdis snrD εMax σ α r ∈ discreteFeasibleSet N Bdis ∧
      zzbDiscreteObj snrD εMax N (zzbProjectedGradientStep N Bdis snrD εMax σ α r) <
        zzbDiscreteObj snrD εMax N r := by
  obtain ⟨α, hα_ioc, harm⟩ := exists_zzbArmijoCondition hsnr hσ hc₁_lt hr hr_lt hne
  have hmem := zzbProjectedGradientStep_mem_feasible (snrD := snrD) (εMax := εMax) (σ := σ)
    ⟨r, hr⟩ hr (Ioc_subset_Icc_self hα_ioc)
  have hharm := (zzbArmijoCondition_iff N Bdis snrD εMax σ c₁ α r).mp harm
  set u := Optimization.metricProj (discreteFeasibleSet N Bdis)
    (r - σ • zzbDiscreteGrad snrD εMax N r)
  have hderiv0 :
      deriv (fun t : ℝ ↦ zzbDiscreteObj snrD εMax N (r + t • (u - r))) 0 =
        ⟪zzbDiscreteGrad snrD εMax N r, u - r⟫_ℝ :=
    (hasDerivAt_zzbDiscreteObj_line hsnr εMax hr_lt).deriv
  have hd0_neg :
      deriv (fun t : ℝ ↦ zzbDiscreteObj snrD εMax N (r + t • (u - r))) 0 < 0 := by
    rw [hderiv0]
    exact inner_zzbDiscreteGrad_proj_sub_lt_zero snrD εMax hσ hr hne
  have hterm_neg :
      c₁ * α * deriv (fun t : ℝ ↦ zzbDiscreteObj snrD εMax N (r + t • (u - r))) 0 < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hc₁_pos hα_ioc.1) hd0_neg
  have hlt : zzbDiscreteObj snrD εMax N (zzbProjectedGradientStep N Bdis snrD εMax σ α r) <
      zzbDiscreteObj snrD εMax N r := by
    rw [zzbProjectedGradientStep_def]
    exact lt_of_le_of_lt hharm.2 (by linarith)
  exact ⟨α, hα_ioc, harm, hmem, hlt⟩

/-- Single outer step of **Algorithm 1** using $K$ inner Dykstra projection
iterations to approximate $\mathbf{u}^{(l)} = \mathbf{x}_K$. -/
noncomputable def zzbAlgorithmStep (N Bdis K : ℕ) [NeZero N]
    (snrD εMax σ α : ℝ) (r : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  let u := dykstraProjectionX N Bdis (r - σ • zzbDiscreteGrad snrD εMax N r) K
  r + α • (u - r)

/-- Definitional formula for `zzbAlgorithmStep`. -/
theorem zzbAlgorithmStep_def (N Bdis K : ℕ) [NeZero N]
    (snrD εMax σ α : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    zzbAlgorithmStep N Bdis K snrD εMax σ α r =
      let u := dykstraProjectionX N Bdis (r - σ • zzbDiscreteGrad snrD εMax N r) K
      r + α • (u - r) := by
  rfl

/-- Iterated trajectory $\mathbf{r}^{(l)}$ of **Algorithm 1** starting from
initial guess $\mathbf{r}^{(0)}$ with step sizes $\{\alpha_l\}_{l \ge 0}$ and $K$ inner Dykstra
cycles per outer step. -/
noncomputable def zzbAlgorithmIter (N Bdis K : ℕ) [NeZero N]
    (snrD εMax σ : ℝ) (α : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => r₀
  | l + 1 => zzbAlgorithmStep N Bdis K snrD εMax σ (α l)
      (zzbAlgorithmIter N Bdis K snrD εMax σ α r₀ l)

/-- Initial iterate $\mathbf{r}^{(0)}$ of Algorithm 1. -/
@[simp, grind =]
theorem zzbAlgorithmIter_zero (N Bdis K : ℕ) [NeZero N]
    (snrD εMax σ : ℝ) (α : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin N)) :
    zzbAlgorithmIter N Bdis K snrD εMax σ α r₀ 0 = r₀ := by
  rfl

/-- Outer loop recurrence of Algorithm 1 (, lines 3–10). -/
@[simp, grind =]
theorem zzbAlgorithmIter_succ (N Bdis K : ℕ) [NeZero N]
    (snrD εMax σ : ℝ) (α : ℕ → ℝ) (r₀ : EuclideanSpace ℝ (Fin N)) (l : ℕ) :
    zzbAlgorithmIter N Bdis K snrD εMax σ α r₀ (l + 1) =
      zzbAlgorithmStep N Bdis K snrD εMax σ (α l)
        (zzbAlgorithmIter N Bdis K snrD εMax σ α r₀ l) := by
  rfl

/-- As the inner Dykstra iteration count $K \to \infty$, `zzbAlgorithmStep` converges strongly to
the exact outer projected-gradient step `zzbProjectedGradientStep`. -/
theorem tendsto_zzbAlgorithmStep {N Bdis : ℕ} [NeZero N]
    (hS : (discreteFeasibleSet N Bdis).Nonempty)
    (snrD εMax σ α : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun K : ℕ ↦ zzbAlgorithmStep N Bdis K snrD εMax σ α r) atTop
      (𝓝 (zzbProjectedGradientStep N Bdis snrD εMax σ α r)) := by
  have hdyk := tendsto_dykstraProjectionX hS (r - σ • zzbDiscreteGrad snrD εMax N r)
  exact tendsto_const_nhds.add ((hdyk.sub tendsto_const_nhds).const_smul α)

end ProjectedGradientAlgorithm

end Papers.arxiv_2310_02963
