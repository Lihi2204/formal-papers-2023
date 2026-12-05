module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Christian Moya, Wing Tat
   Leung, Guang Lin, Hayden Schaeffer, "Bayesian deep operator learning for homogenized to
   fine-scale maps for multiscale PDE", arXiv:2308.14188 (v1), https://arxiv.org/abs/2308.14188.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Papers.arxiv_2308_14188.BayesianDON
public import Papers.arxiv_2308_14188.DeepONet
public import Papers.arxiv_2308_14188.EllipticBenchmarks
public import Papers.arxiv_2308_14188.PatchOperatorLearning
public import Papers.arxiv_2308_14188.RadiativeTransfer
public import Papers.arxiv_2308_14188.TwoScaleHomogenization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# 2D Eight-Scale Elliptic Benchmark, MsFEM Projection, RTE Ensemble Bridge, and 2D Master Witness

This module formalizes the 2D non-separable eight-scale elliptic multiscale benchmark, the
single-local-basis multiscale finite element (MsFEM) Galerkin coarse projection, the radiative
transfer equation (RTE) test-mesh and `50`-model ensemble bridge, and an end-to-end two-dimensional
Bayesian patch DeepONet master witness for Zecheng Zhang, Christian Moya, Wing Tat Leung, Guang
Lin, and Hayden Schaeffer, *Bayesian deep operator learning for homogenized to fine-scale maps for
multiscale PDE*, `arXiv:2308.14188v1`, under standard Lean axioms.

1. **2D Eight-Scale Non-Separable Elliptic Benchmark**: eight positive scale parameters
   `\varepsilon_0, \dots, \varepsilon_7`, smooth rational oscillatory terms bounded in `[-1, 1]`,
   baseline-shifted permeability `\kappa_c(x, y) = c + T_1(x, y) + T_2(x, y)`, interior sign
   reversal and vanishing locus for the literal baseline `c = 1`, uniform ellipticity on `[c - 2,
   c + 2]` for `c > 2`, single-basis MsFEM Galerkin projection with Rayleigh–Ritz formula and
   symmetric Céa quasi-optimality, and simultaneous infimum empirical loss and test relative
   `\ell^2` error monotonicity across the five patch sizes `1\times 1, 3\times 3, 5\times 5,
   9\times 9, 16\times 16`.
2. **2D Radiative Transfer Test Mesh and `50`-Model Ensemble Bridge**: uniform `51 \times 51` test
   grid on `[0, 1]^2`, `50`-member ensemble size, five observation counts `9, 16, 25, 36, 49`, and
   simultaneous inflow Dirichlet boundary satisfaction, multiscale RTE and diffusion PDE
   satisfaction, and `50`-model ensemble relative `\ell^2` error convexity on the `51 \times 51`
   mesh.
3. **End-to-End `d = 2` Joint Intended-Domain Master Witness**: concrete parameterized `3 \times 3`
   (`9`-sensor) `StackedDeepONet 9 2 3` family `d2ParamPatchDON` and operator `d2ParamPatchOp` on
   `unitCube 2` at `\varepsilon = 1/8`, step `h = 1/16`, noise `\sigma = 1/200`, and standard
   Gaussian prior `\mathcal{N}(0, 1)`, simultaneously witnessing two-scale cell-corrector cascade
   identities, exact zero-error `3 \times 3` Patch-DON recovery of nontrivial fine-scale
   oscillations, Bayesian posterior and predictive probability measures with exact variance
   decomposition, and strict `2`-member ensemble squared-error reduction.

## Main declarations

* **Eight-scale 2D elliptic benchmark** (`Papers.arxiv_2308_14188`): `bench2DMultiScaleEps`,
  `bench2DMultiScaleEps_pos`, `bench2DMultiScaleTerm1`, `bench2DMultiScaleTerm2`,
  `bench2DMultiScaleShiftedKappa`, `bench2DMultiScaleLiteralKappa`,
  `abs_bench2DMultiScaleTerm1_le_one`, `abs_bench2DMultiScaleTerm2_le_one`,
  `contDiff_bench2DMultiScaleShiftedKappa`, `contDiff_bench2DMultiScaleLiteralKappa`,
  `bench2DMultiScaleShiftedKappa_bounds`, `bench2DMultiScaleLiteralKappa_bounds`,
  `bench2DMultiScaleLiteralKappa_interior_neg_and_zero`, `bench2DMultiScaleMatrix`,
  `bench2DMultiScaleMatrix_coercive`.
* **MsFEM single-local-basis Galerkin projection & five-size patch hierarchy**
  (`Papers.arxiv_2308_14188`): `msfem_single_basis_coeff_eq`, `msfem_single_basis_galerkin_cea`,
  `msfem_single_basis_laxMilgram_galerkin`, `patchStencil2D_16`, `patchStencil2D_16_center`,
  `patchEmbed2D_9_to_16`, `injective_patchEmbed2D_9_to_16`,
  `patchStencil2D_16_comp_patchEmbed2D_9_to_16`, `bench2DMultiScalePatchCounts`,
  `bench2DMultiScale_patchInfError_five_sizes_chain`.
* **RTE `51 \times 51` mesh & `50`-model ensemble bridge** (`Papers.arxiv_2308_14188`):
  `rteTestMeshGrid`, `mem_rteUnitSquare_rteTestMeshGrid`, `injective_rteTestMeshGrid`,
  `rteEnsembleSize`, `rteObsCounts`, `rte_channel_inflow_and_ensemble_bridge`.
* **End-to-end `d = 2` master witness** (`Papers.arxiv_2308_14188`): `d2TrigPermeabilityMatrix`,
  `isPeriodicCellCorrector_patchTrigCorrector_two`, `d2GenParamPatchDON`, `d2ParamPatchDON`,
  `d2ParamPatchOp`, `d2ParamPatchOp_eq`, `measurable_d2ParamPatchOp`,
  `d2ParamPatchOp_quadratic_eq`, `d2_multiscale_bdon_master_witness`.

## Source correspondence

* `main.tex` (`arXiv:2308.14188v1`), Section 6.3 (lines 415–444):
  eight-scale non-separable permeability `\kappa(x, y)` and scale tuple
  `(\epsilon_0, \dots, \epsilon_7)` (lines 417–421) -> `bench2DMultiScaleEps`,
  `bench2DMultiScaleTerm1`, `bench2DMultiScaleTerm2`, `bench2DMultiScaleShiftedKappa`,
  `bench2DMultiScaleLiteralKappa`, `bench2DMultiScaleMatrix`, `bench2DMultiScaleMatrix_coercive`;
  coarse-scale multiscale finite element projection with one local basis (line 431) ->
  `msfem_single_basis_coeff_eq`, `msfem_single_basis_galerkin_cea`,
  `msfem_single_basis_laxMilgram_galerkin`; five patch sizes `1\times 1, 3\times 3, 5\times 5,
  9\times 9, 16\times 16` (lines 431–435) -> `patchStencil2D_16`, `patchStencil2D_16_center`,
  `patchEmbed2D_9_to_16`, `bench2DMultiScalePatchCounts`,
  `bench2DMultiScale_patchInfError_five_sizes_chain`.
* `main.tex` (`arXiv:2308.14188v1`), Section 6.4 (lines 465–471):
  `51 \times 51` test mesh, `50` independent models, and observation counts `9` to `49` ->
  `rteTestMeshGrid`, `mem_rteUnitSquare_rteTestMeshGrid`, `rteEnsembleSize`, `rteObsCounts`,
  `rte_channel_inflow_and_ensemble_bridge`.
* Synthesis across Sections 2–6 (`arXiv:2308.14188v1`) on `d = 2`, `\Omega = [0, 1]^2`:
  `d2ParamPatchDON`, `d2ParamPatchOp`, `d2_multiscale_bdon_master_witness`.

## Formalization Notes

* **Section 6.3 baseline constant (`main.tex` lines 418–419, `arXiv:2308.14188v1`)**: The printed
  eight-scale formula `\kappa(x, y) = 1 + T_1(x, y) + T_2(x, y)` (`bench2DMultiScaleLiteralKappa`)
  attains `1` at `(1/2, 1/2) \in (0, 1)^2` and `1 - 3\sqrt{3}/4 < 0` at
  `(1/6, 1/4) \in (0, 1)^2`, and therefore vanishes inside `(0, 1)^2` by the intermediate value
  theorem (`bench2DMultiScaleLiteralKappa_interior_neg_and_zero`), violating uniform ellipticity of
  `-\nabla \cdot (\kappa \nabla u) = f` on `[0, 1]^2` (contrast Figure 6 left, where `\kappa > 0`
  throughout `[0, 1]^2`). Shifting the additive baseline to `c > 2`
  (`bench2DMultiScaleShiftedKappa c`) restores uniform positive ellipticity on `[c - 2, c + 2]`
  (`bench2DMultiScaleMatrix_coercive`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_14188

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### Part 1: 2D Eight-Scale Non-Separable Elliptic Benchmark and MsFEM Coarse Projection -/

section EightScaleEllipticBenchmark

/-- Eight positive spatial oscillation scales
`(1/5, 1/4, 1/25, 1/16, 1/16, 1/32, 1/3, 1/9)` for the two-dimensional non-separable multiscale
permeability field. -/
def bench2DMultiScaleEps : Fin 8 → ℝ :=
  ![1 / 5, 1 / 4, 1 / 25, 1 / 16, 1 / 16, 1 / 32, 1 / 3, 1 / 9]

/-- Definitional unfolding of `bench2DMultiScaleEps`. -/
theorem bench2DMultiScaleEps_def :
    bench2DMultiScaleEps = ![1 / 5, 1 / 4, 1 / 25, 1 / 16, 1 / 16, 1 / 32, 1 / 3, 1 / 9] := rfl

/-- Componentwise values of `bench2DMultiScaleEps`. -/
theorem bench2DMultiScaleEps_vals :
    bench2DMultiScaleEps 0 = 1 / 5 ∧ bench2DMultiScaleEps 1 = 1 / 4 ∧
      bench2DMultiScaleEps 2 = 1 / 25 ∧ bench2DMultiScaleEps 3 = 1 / 16 ∧
      bench2DMultiScaleEps 4 = 1 / 16 ∧ bench2DMultiScaleEps 5 = 1 / 32 ∧
      bench2DMultiScaleEps 6 = 1 / 3 ∧ bench2DMultiScaleEps 7 = 1 / 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Strict positivity of all eight scale parameters `bench2DMultiScaleEps k`. -/
theorem bench2DMultiScaleEps_pos : ∀ k : Fin 8, 0 < bench2DMultiScaleEps k := fun k ↦ by
  fin_cases k <;> norm_num [bench2DMultiScaleEps]

/-- Non-vanishing of all eight scale parameters `bench2DMultiScaleEps k`. -/
theorem bench2DMultiScaleEps_ne_zero (k : Fin 8) : bench2DMultiScaleEps k ≠ 0 :=
  (bench2DMultiScaleEps_pos k).ne'

/-- First rational non-separable oscillatory permeability summand
`\frac{\sin(2\pi x/\varepsilon_0)\cos(2\pi y/\varepsilon_1)}{2 + \cos(2\pi x/\varepsilon_2)
\sin(2\pi y/\varepsilon_3)}` on `EuclideanSpace ℝ (Fin 2)`. -/
def bench2DMultiScaleTerm1 (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.sin (2 * Real.pi * (z.ofLp 0 / bench2DMultiScaleEps 0)) *
      Real.cos (2 * Real.pi * (z.ofLp 1 / bench2DMultiScaleEps 1))) /
    (2 + Real.cos (2 * Real.pi * (z.ofLp 0 / bench2DMultiScaleEps 2)) *
      Real.sin (2 * Real.pi * (z.ofLp 1 / bench2DMultiScaleEps 3)))

/-- Definitional unfolding of `bench2DMultiScaleTerm1`. -/
theorem bench2DMultiScaleTerm1_def (z : EuclideanSpace ℝ (Fin 2)) :
    bench2DMultiScaleTerm1 z =
      (Real.sin (2 * Real.pi * (z.ofLp 0 / bench2DMultiScaleEps 0)) *
          Real.cos (2 * Real.pi * (z.ofLp 1 / bench2DMultiScaleEps 1))) /
        (2 + Real.cos (2 * Real.pi * (z.ofLp 0 / bench2DMultiScaleEps 2)) *
          Real.sin (2 * Real.pi * (z.ofLp 1 / bench2DMultiScaleEps 3))) := rfl

/-- Second rational non-separable oscillatory permeability summand
`\frac{\sin(2\pi x/\varepsilon_4)\cos(2\pi y/\varepsilon_5)}{2 + \cos(2\pi x/\varepsilon_6)
\sin(2\pi y/\varepsilon_7)}` on `EuclideanSpace ℝ (Fin 2)`. -/
def bench2DMultiScaleTerm2 (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.sin (2 * Real.pi * (z.ofLp 0 / bench2DMultiScaleEps 4)) *
      Real.cos (2 * Real.pi * (z.ofLp 1 / bench2DMultiScaleEps 5))) /
    (2 + Real.cos (2 * Real.pi * (z.ofLp 0 / bench2DMultiScaleEps 6)) *
      Real.sin (2 * Real.pi * (z.ofLp 1 / bench2DMultiScaleEps 7)))

/-- Definitional unfolding of `bench2DMultiScaleTerm2`. -/
theorem bench2DMultiScaleTerm2_def (z : EuclideanSpace ℝ (Fin 2)) :
    bench2DMultiScaleTerm2 z =
      (Real.sin (2 * Real.pi * (z.ofLp 0 / bench2DMultiScaleEps 4)) *
          Real.cos (2 * Real.pi * (z.ofLp 1 / bench2DMultiScaleEps 5))) /
        (2 + Real.cos (2 * Real.pi * (z.ofLp 0 / bench2DMultiScaleEps 6)) *
          Real.sin (2 * Real.pi * (z.ofLp 1 / bench2DMultiScaleEps 7))) := rfl

/-- Baseline-shifted eight-scale permeability field
`\kappa_c(z) = c + \mathrm{term}_1(z) + \mathrm{term}_2(z)` with additive baseline `c : ℝ`. -/
def bench2DMultiScaleShiftedKappa (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c + bench2DMultiScaleTerm1 z + bench2DMultiScaleTerm2 z

/-- Definitional unfolding of `bench2DMultiScaleShiftedKappa`. -/
theorem bench2DMultiScaleShiftedKappa_def (c : ℝ) :
    bench2DMultiScaleShiftedKappa c =
      fun z ↦ c + bench2DMultiScaleTerm1 z + bench2DMultiScaleTerm2 z := rfl

/-- Pointwise evaluation of `bench2DMultiScaleShiftedKappa`. -/
@[simp, grind =]
theorem bench2DMultiScaleShiftedKappa_apply (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bench2DMultiScaleShiftedKappa c z =
      c + bench2DMultiScaleTerm1 z + bench2DMultiScaleTerm2 z := rfl

/-- Eight-scale oscillatory scalar field `\kappa_1(z) = 1 + \mathrm{term}_1(z) + \mathrm{term}_2(z)`
at unit additive baseline `c = 1`. -/
def bench2DMultiScaleLiteralKappa (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bench2DMultiScaleShiftedKappa 1 z

/-- Definitional unfolding of `bench2DMultiScaleLiteralKappa`. -/
theorem bench2DMultiScaleLiteralKappa_def (z : EuclideanSpace ℝ (Fin 2)) :
    bench2DMultiScaleLiteralKappa z = bench2DMultiScaleShiftedKappa 1 z := rfl

private lemma one_le_two_add_cos_mul_sin (a b : ℝ) :
    1 ≤ 2 + Real.cos a * Real.sin b := by
  have h := (abs_le.mp (abs_mul_le_one_of_le_one (Real.abs_cos_le_one a) (Real.abs_sin_le_one b))).1
  linarith

private lemma two_add_cos_mul_sin_pos (a b : ℝ) :
    0 < 2 + Real.cos a * Real.sin b :=
  zero_lt_one.trans_le (one_le_two_add_cos_mul_sin a b)

private lemma abs_sin_mul_cos_div_two_add_le_one (a b c d : ℝ) :
    |(Real.sin a * Real.cos b) / (2 + Real.cos c * Real.sin d)| ≤ 1 := by
  have hnum : |Real.sin a * Real.cos b| ≤ 1 :=
    abs_mul_le_one_of_le_one (Real.abs_sin_le_one a) (Real.abs_cos_le_one b)
  have hden1 : 1 ≤ 2 + Real.cos c * Real.sin d := one_le_two_add_cos_mul_sin c d
  have hden0 : 0 < 2 + Real.cos c * Real.sin d := two_add_cos_mul_sin_pos c d
  rw [abs_div, abs_of_pos hden0]
  exact div_le_one_of_le₀ (hnum.trans hden1) hden0.le

/-- Global unit bound `|bench2DMultiScaleTerm1 z| ≤ 1` for all `z ∈ ℝ^2`. -/
theorem abs_bench2DMultiScaleTerm1_le_one (z : EuclideanSpace ℝ (Fin 2)) :
    |bench2DMultiScaleTerm1 z| ≤ 1 :=
  abs_sin_mul_cos_div_two_add_le_one _ _ _ _

/-- Global unit bound `|bench2DMultiScaleTerm2 z| ≤ 1` for all `z ∈ ℝ^2`. -/
theorem abs_bench2DMultiScaleTerm2_le_one (z : EuclideanSpace ℝ (Fin 2)) :
    |bench2DMultiScaleTerm2 z| ≤ 1 :=
  abs_sin_mul_cos_div_two_add_le_one _ _ _ _

private lemma contDiff_sin_cos_rational (e0 e1 e2 e3 : ℝ) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (Real.sin (2 * Real.pi * (z.ofLp 0 / e0)) *
          Real.cos (2 * Real.pi * (z.ofLp 1 / e1))) /
        (2 + Real.cos (2 * Real.pi * (z.ofLp 0 / e2)) *
          Real.sin (2 * Real.pi * (z.ofLp 1 / e3)))) := by
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hnum : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (2 * Real.pi * (P0 z / e0)) * Real.cos (2 * Real.pi * (P1 z / e1))) :=
    (Real.contDiff_sin.comp (contDiff_const.mul (P0.contDiff.div_const e0))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul (P1.contDiff.div_const e1)))
  have hden : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      2 + Real.cos (2 * Real.pi * (P0 z / e2)) * Real.sin (2 * Real.pi * (P1 z / e3))) :=
    contDiff_const.add
      ((Real.contDiff_cos.comp (contDiff_const.mul (P0.contDiff.div_const e2))).mul
        (Real.contDiff_sin.comp (contDiff_const.mul (P1.contDiff.div_const e3))))
  exact hnum.div hden fun z ↦ (two_add_cos_mul_sin_pos _ _).ne'

/-- Smoothness (`C^\infty`) of `bench2DMultiScaleTerm1` on `ℝ^2`. -/
theorem contDiff_bench2DMultiScaleTerm1 : ContDiff ℝ ⊤ bench2DMultiScaleTerm1 :=
  contDiff_sin_cos_rational _ _ _ _

/-- Smoothness (`C^\infty`) of `bench2DMultiScaleTerm2` on `ℝ^2`. -/
theorem contDiff_bench2DMultiScaleTerm2 : ContDiff ℝ ⊤ bench2DMultiScaleTerm2 :=
  contDiff_sin_cos_rational _ _ _ _

/-- Smoothness (`C^\infty`) of `bench2DMultiScaleShiftedKappa c` on `ℝ^2` for every `c : ℝ`. -/
theorem contDiff_bench2DMultiScaleShiftedKappa (c : ℝ) :
    ContDiff ℝ ⊤ (bench2DMultiScaleShiftedKappa c) :=
  (contDiff_const.add contDiff_bench2DMultiScaleTerm1).add contDiff_bench2DMultiScaleTerm2

/-- Smoothness (`C^\infty`) of `bench2DMultiScaleLiteralKappa` on `ℝ^2`. -/
theorem contDiff_bench2DMultiScaleLiteralKappa : ContDiff ℝ ⊤ bench2DMultiScaleLiteralKappa :=
  contDiff_bench2DMultiScaleShiftedKappa 1

/-- Global two-sided range `c - 2 ≤ bench2DMultiScaleShiftedKappa c z ≤ c + 2` on `ℝ^2`. -/
theorem bench2DMultiScaleShiftedKappa_bounds (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    c - 2 ≤ bench2DMultiScaleShiftedKappa c z ∧ bench2DMultiScaleShiftedKappa c z ≤ c + 2 := by
  obtain ⟨h1l, h1u⟩ := abs_le.mp (abs_bench2DMultiScaleTerm1_le_one z)
  obtain ⟨h2l, h2u⟩ := abs_le.mp (abs_bench2DMultiScaleTerm2_le_one z)
  rw [bench2DMultiScaleShiftedKappa_apply]
  exact ⟨by linarith, by linarith⟩

/-- Global two-sided range `-1 ≤ bench2DMultiScaleLiteralKappa z ≤ 3` at baseline `c = 1`. -/
theorem bench2DMultiScaleLiteralKappa_bounds (z : EuclideanSpace ℝ (Fin 2)) :
    -1 ≤ bench2DMultiScaleLiteralKappa z ∧ bench2DMultiScaleLiteralKappa z ≤ 3 := by
  obtain ⟨hl, hu⟩ := bench2DMultiScaleShiftedKappa_bounds 1 z
  rw [bench2DMultiScaleLiteralKappa_def]
  exact ⟨by linarith, by linarith⟩

/-- Strict pointwise positivity of `bench2DMultiScaleShiftedKappa c` when `2 < c`. -/
theorem bench2DMultiScaleShiftedKappa_pos {c : ℝ} (hc : 2 < c) (z : EuclideanSpace ℝ (Fin 2)) :
    0 < bench2DMultiScaleShiftedKappa c z := by
  linarith [(bench2DMultiScaleShiftedKappa_bounds c z).1]

/-- **Interior sign reversal and vanishing of `bench2DMultiScaleLiteralKappa` on `(0, 1)^2`**:
at `z_{\mathrm{pos}} = (1/2, 1/2) \in \mathrm{int}([0, 1]^2)`, `bench2DMultiScaleLiteralKappa`
evaluates to `1 > 0`, whereas at `z_{\mathrm{neg}} = (1/6, 1/4) \in \mathrm{int}([0, 1]^2)` it
evaluates to `1 - 3\sqrt{3}/4 < 0`; consequently, by the intermediate value theorem along the
interior segment joining `z_{\mathrm{pos}}` and `z_{\mathrm{neg}}`, there exists an interior point
`z_0 \in \mathrm{int}([0, 1]^2)` at which `bench2DMultiScaleLiteralKappa z₀ = 0`. -/
theorem bench2DMultiScaleLiteralKappa_interior_neg_and_zero :
    let z_pos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let z_neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 6, 1 / 4]
    z_pos ∈ interior (unitCube 2) ∧
      bench2DMultiScaleLiteralKappa z_pos = 1 ∧
      z_neg ∈ interior (unitCube 2) ∧
      bench2DMultiScaleLiteralKappa z_neg = 1 - 3 * Real.sqrt 3 / 4 ∧
      bench2DMultiScaleLiteralKappa z_neg < 0 ∧
      ∃ z₀ ∈ interior (unitCube 2), bench2DMultiScaleLiteralKappa z₀ = 0 := by
  intro z_pos z_neg
  have hz_pos_mem : z_pos ∈ interior (unitCube 2) := by
    rw [interior_unitCube_two]
    simp only [z_pos, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo]
    norm_num
  have hz_neg_mem : z_neg ∈ interior (unitCube 2) := by
    rw [interior_unitCube_two]
    simp only [z_neg, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo]
    norm_num
  have hz_pos_val : bench2DMultiScaleLiteralKappa z_pos = 1 := by
    have hz0 : z_pos.ofLp 0 = 1 / 2 := by simp [z_pos]
    have ht1 : bench2DMultiScaleTerm1 z_pos = 0 := by
      have he0 : bench2DMultiScaleEps 0 = 1 / 5 := rfl
      rw [bench2DMultiScaleTerm1_def, he0, hz0,
        show 2 * Real.pi * ((1 / 2 : ℝ) / (1 / 5)) = (5 : ℕ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi, zero_mul, zero_div]
    have ht2 : bench2DMultiScaleTerm2 z_pos = 0 := by
      have he4 : bench2DMultiScaleEps 4 = 1 / 16 := rfl
      rw [bench2DMultiScaleTerm2_def, he4, hz0,
        show 2 * Real.pi * ((1 / 2 : ℝ) / (1 / 16)) = (16 : ℕ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi, zero_mul, zero_div]
    rw [bench2DMultiScaleLiteralKappa_def, bench2DMultiScaleShiftedKappa_apply, ht1, ht2]
    ring
  have hz_neg_val : bench2DMultiScaleLiteralKappa z_neg = 1 - 3 * Real.sqrt 3 / 4 := by
    have ht1 : bench2DMultiScaleTerm1 z_neg = -Real.sqrt 3 / 4 := by
      rw [bench2DMultiScaleTerm1_def]
      have he0 : bench2DMultiScaleEps 0 = 1 / 5 := rfl
      have he1 : bench2DMultiScaleEps 1 = 1 / 4 := rfl
      have he3 : bench2DMultiScaleEps 3 = 1 / 16 := rfl
      have hx0 : z_neg.ofLp 0 = 1 / 6 := by simp [z_neg]
      have hx1 : z_neg.ofLp 1 = 1 / 4 := by simp [z_neg]
      rw [he0, he1, he3, hx0, hx1,
        show 2 * Real.pi * ((1 / 6 : ℝ) / (1 / 5)) = 2 * Real.pi - Real.pi / 3 by ring,
        Real.sin_two_pi_sub, Real.sin_pi_div_three,
        show 2 * Real.pi * ((1 / 4 : ℝ) / (1 / 4)) = 2 * Real.pi by ring, Real.cos_two_pi,
        show 2 * Real.pi * ((1 / 4 : ℝ) / (1 / 16)) = (8 : ℕ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
      ring
    have ht2 : bench2DMultiScaleTerm2 z_neg = -Real.sqrt 3 / 2 := by
      rw [bench2DMultiScaleTerm2_def]
      have he4 : bench2DMultiScaleEps 4 = 1 / 16 := rfl
      have he5 : bench2DMultiScaleEps 5 = 1 / 32 := rfl
      have he6 : bench2DMultiScaleEps 6 = 1 / 3 := rfl
      have he7 : bench2DMultiScaleEps 7 = 1 / 9 := rfl
      have hx0 : z_neg.ofLp 0 = 1 / 6 := by simp [z_neg]
      have hx1 : z_neg.ofLp 1 = 1 / 4 := by simp [z_neg]
      rw [he4, he5, he6, he7, hx0, hx1,
        show 2 * Real.pi * ((1 / 6 : ℝ) / (1 / 16)) =
          (Real.pi / 3 + Real.pi) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_three,
        show 2 * Real.pi * ((1 / 4 : ℝ) / (1 / 32)) =
          0 + (8 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero,
        show 2 * Real.pi * ((1 / 6 : ℝ) / (1 / 3)) = Real.pi by ring, Real.cos_pi,
        show 2 * Real.pi * ((1 / 4 : ℝ) / (1 / 9)) =
          Real.pi / 2 + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      ring
    rw [bench2DMultiScaleLiteralKappa_def, bench2DMultiScaleShiftedKappa_apply, ht1, ht2]
    ring
  have hz_neg_lt : bench2DMultiScaleLiteralKappa z_neg < 0 := by
    rw [hz_neg_val]
    have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlt : (4 : ℝ) < 3 * Real.sqrt 3 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    linarith
  let seg : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • z_pos + t • z_neg
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hseg_int : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ interior (unitCube 2) := fun t ht ↦ by
    rw [interior_unitCube_two]
    simp only [seg, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z_pos, z_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
      ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  have hcont_comp : ContinuousOn (fun t : ℝ ↦ bench2DMultiScaleLiteralKappa (seg t)) (Icc 0 1) :=
    (contDiff_bench2DMultiScaleLiteralKappa.continuous.comp hseg_cont).continuousOn
  have hzero_mem : (0 : ℝ) ∈
      Icc (bench2DMultiScaleLiteralKappa (seg 1)) (bench2DMultiScaleLiteralKappa (seg 0)) := by
    have hs0 : seg 0 = z_pos := by simp [seg]
    have hs1 : seg 1 = z_neg := by simp [seg]
    rw [hs0, hs1, hz_pos_val]
    exact ⟨hz_neg_lt.le, zero_le_one⟩
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' zero_le_one hcont_comp hzero_mem
  exact ⟨hz_pos_mem, hz_pos_val, hz_neg_mem, hz_neg_val, hz_neg_lt,
    seg t₀, hseg_int t₀ ht₀, ht₀_eq⟩

/-- Isotropic `2 \times 2` baseline-shifted eight-scale diffusion matrix `\kappa_c(z)\, I_2`. -/
def bench2DMultiScaleMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Matrix.of fun i j z ↦ if i = j then bench2DMultiScaleShiftedKappa c z else 0

/-- Definitional unfolding of `bench2DMultiScaleMatrix`. -/
theorem bench2DMultiScaleMatrix_def (c : ℝ) :
    bench2DMultiScaleMatrix c =
      Matrix.of fun i j z ↦ if i = j then bench2DMultiScaleShiftedKappa c z else 0 := rfl

/-- Entrywise evaluation of `bench2DMultiScaleMatrix`. -/
@[simp, grind =]
theorem bench2DMultiScaleMatrix_apply (c : ℝ) (i j : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    bench2DMultiScaleMatrix c i j z =
      if i = j then bench2DMultiScaleShiftedKappa c z else 0 := rfl

/-- Smoothness of every matrix entry of `bench2DMultiScaleMatrix c`. -/
theorem contDiff_bench2DMultiScaleMatrix (c : ℝ) (i j : Fin 2) :
    ContDiff ℝ ⊤ (bench2DMultiScaleMatrix c i j) := by
  by_cases hij : i = j
  · have hfun : bench2DMultiScaleMatrix c i j = bench2DMultiScaleShiftedKappa c := by
      ext z; simp [hij]
    rw [hfun]; exact contDiff_bench2DMultiScaleShiftedKappa c
  · have hfun : bench2DMultiScaleMatrix c i j = fun _ ↦ 0 := by ext z; simp [hij]
    rw [hfun]; exact contDiff_const

/-- Symmetry `bench2DMultiScaleMatrix c i j z = bench2DMultiScaleMatrix c j i z`. -/
theorem bench2DMultiScaleMatrix_symm (c : ℝ) (i j : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    bench2DMultiScaleMatrix c i j z = bench2DMultiScaleMatrix c j i z := by
  simp [eq_comm]

/-- **Uniform ellipticity and boundedness of `bench2DMultiScaleMatrix c` for `2 < c`**:
the quadratic form `\sum_{i, j} A_{ij}(z)\,\xi_i\,\xi_j` satisfies sharp uniform coercivity with
positive constant `c - 2 > 0` and upper bound `c + 2` across all `z, \xi \in \mathbb{R}^2`. -/
theorem bench2DMultiScaleMatrix_coercive {c : ℝ} (hc : 2 < c)
    (z ξ : EuclideanSpace ℝ (Fin 2)) :
    0 < c - 2 ∧
      (c - 2) * ‖ξ‖ ^ 2 ≤
        ∑ i : Fin 2, ∑ j : Fin 2, bench2DMultiScaleMatrix c i j z * ξ.ofLp i * ξ.ofLp j ∧
      ∑ i : Fin 2, ∑ j : Fin 2, bench2DMultiScaleMatrix c i j z * ξ.ofLp i * ξ.ofLp j ≤
        (c + 2) * ‖ξ‖ ^ 2 := by
  have hnorm : ‖ξ‖ ^ 2 = ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hform : ∑ i : Fin 2, ∑ j : Fin 2, bench2DMultiScaleMatrix c i j z * ξ.ofLp i * ξ.ofLp j =
      bench2DMultiScaleShiftedKappa c z * (ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2) := by
    simp [Fin.sum_univ_two]; ring
  obtain ⟨hlo, hhi⟩ := bench2DMultiScaleShiftedKappa_bounds c z
  have hsq : 0 ≤ ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hform, hnorm]
  exact ⟨by linarith, by nlinarith, by nlinarith⟩

end EightScaleEllipticBenchmark

/-! ### MsFEM Single-Local-Basis Galerkin Projection and Five-Size Patch Hierarchy -/

section MsFEMAndPatchHierarchy

/-- Explicit Rayleigh–Ritz closed-form coefficient formula for the Galerkin projection onto the
one-dimensional local multiscale subspace `\mathrm{span}_{\mathbb{R}}\{\varphi_{\mathrm{ms}}\}`:
for every `u, \varphi_{\mathrm{ms}} \in V`, the Galerkin projection `P_W u` equals
`(B u \varphi_{\mathrm{ms}} / B \varphi_{\mathrm{ms}} \varphi_{\mathrm{ms}}) \cdot
\varphi_{\mathrm{ms}}`. -/
theorem msfem_single_basis_coeff_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (φ_ms u : V) :
    let W : Submodule ℝ V := Submodule.span ℝ ({φ_ms} : Set V)
    hB.galerkinProjector W u = (B u φ_ms / B φ_ms φ_ms) • φ_ms := by
  intro W
  symm
  refine hB.eq_galerkinProjector W (Submodule.smul_mem W _ (Submodule.subset_span rfl)) ?_
  intro w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  by_cases hφ : φ_ms = 0
  · simp [hφ]
  · have hpos : (B φ_ms φ_ms) ≠ 0 := (IsCoercive.apply_self_pos hB hφ).ne'
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp [hpos]

/-- **Single-local-basis multiscale finite element (MsFEM) Galerkin projection and symmetric Céa
quasi-optimality**: for any real Hilbert space `V`, coercive symmetric continuous bilinear form
`B : V →L[ℝ] V →L[ℝ] ℝ`, local multiscale basis function `φ_ms : V`, and target `u : V`, letting
`W = \mathrm{span}_{\mathbb{R}}\{\varphi_{\mathrm{ms}}\}` and
`u_{\mathrm{ms}} = P_W u`, the coarse approximation `u_{\mathrm{ms}}` lies in `W` (`u_{\mathrm{ms}}
= \alpha \cdot \varphi_{\mathrm{ms}}`), satisfies exact Galerkin orthogonality against every scalar
multiple of `\varphi_{\mathrm{ms}}`, and obeys the symmetric Céa quasi-optimality bound
`‖u - u_{\mathrm{ms}}‖ \le \sqrt{‖B‖ / \gamma}\, ‖u - \alpha \cdot \varphi_{\mathrm{ms}}‖` for
every coercivity constant `\gamma > 0` of `B` (with such a `\gamma > 0` guaranteed by `hB`). -/
theorem msfem_single_basis_galerkin_cea {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (hsym : ∀ u v : V, B u v = B v u) (φ_ms u : V) :
    let W : Submodule ℝ V := Submodule.span ℝ ({φ_ms} : Set V)
    let u_ms : V := hB.galerkinProjector W u
    u_ms ∈ W ∧
      (∃ α : ℝ, u_ms = α • φ_ms) ∧
      (∀ α : ℝ, B (u - u_ms) (α • φ_ms) = 0) ∧
      (∀ {γ : ℝ}, 0 < γ → (∀ v : V, γ * ‖v‖ ^ 2 ≤ B v v) →
        ∀ α : ℝ, ‖u - u_ms‖ ≤ Real.sqrt (‖B‖ / γ) * ‖u - α • φ_ms‖) ∧
      (∃ γ > 0, (∀ v : V, γ * ‖v‖ ^ 2 ≤ B v v) ∧
        ∀ α : ℝ, ‖u - u_ms‖ ≤ Real.sqrt (‖B‖ / γ) * ‖u - α • φ_ms‖) := by
  intro W u_ms
  have hmem_span : ∀ α : ℝ, α • φ_ms ∈ W :=
    fun α ↦ Submodule.smul_mem W α (Submodule.subset_span rfl)
  have hu_mem : u_ms ∈ W := hB.galerkinProjector_mem W u
  obtain ⟨α₀, hα₀⟩ := Submodule.mem_span_singleton.mp hu_mem
  have horth : ∀ α : ℝ, B (u - u_ms) (α • φ_ms) = 0 :=
    fun α ↦ hB.apply_sub_galerkinProjector_eq_zero W u (hmem_span α)
  have hcea_all : ∀ {γ : ℝ}, 0 < γ → (∀ v : V, γ * ‖v‖ ^ 2 ≤ B v v) →
      ∀ α : ℝ, ‖u - u_ms‖ ≤ Real.sqrt (‖B‖ / γ) * ‖u - α • φ_ms‖ :=
    fun hγ hcoer α ↦ hB.norm_sub_galerkinProjector_le_sqrt W hsym hγ hcoer u (hmem_span α)
  obtain ⟨γ₀, hγ₀_pos, hγ₀_coer⟩ := id hB
  have hγ₀_sq : ∀ v : V, γ₀ * ‖v‖ ^ 2 ≤ B v v := fun v ↦ by
    simpa only [sq, mul_assoc] using hγ₀_coer v
  exact ⟨hu_mem, ⟨α₀, hα₀.symm⟩, horth,
    hcea_all, ⟨γ₀, hγ₀_pos, hγ₀_sq, hcea_all hγ₀_pos hγ₀_sq⟩⟩

/-- On a complete Hilbert space `V`, the single-local-basis discrete Galerkin solution
`hB.galerkinSolution W ℓ` for any continuous linear functional `ℓ : StrongDual ℝ V` coincides with
the Galerkin projection of the exact Lax–Milgram solution `u = hB.solutionOfFunctional ℓ` and
minimizes the quadratic Dirichlet energy over `\mathrm{span}_{\mathbb{R}}\{\varphi_{\mathrm{ms}}\}`.
-/
theorem msfem_single_basis_laxMilgram_galerkin {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (hsym : ∀ u v : V, B u v = B v u) (φ_ms : V) (ℓ : StrongDual ℝ V) :
    let W : Submodule ℝ V := Submodule.span ℝ ({φ_ms} : Set V)
    let u_exact : V := hB.solutionOfFunctional ℓ
    let u_ms : W := hB.galerkinSolution W ℓ
    (u_ms : V) = hB.galerkinProjector W u_exact ∧
      (∀ α : ℝ, B (u_exact - u_ms) (α • φ_ms) = 0) ∧
      (∀ α : ℝ, B.dirichletEnergy ℓ u_ms ≤ B.dirichletEnergy ℓ (α • φ_ms)) := by
  intro W u_exact u_ms
  have hmem_span : ∀ α : ℝ, α • φ_ms ∈ W :=
    fun α ↦ Submodule.smul_mem W α (Submodule.subset_span rfl)
  exact ⟨hB.coe_galerkinSolution_eq_galerkinProjector W ℓ,
    fun α ↦ hB.apply_solutionOfFunctional_sub_galerkinSolution_eq_zero W ℓ (hmem_span α),
    fun α ↦ hB.dirichletEnergy_galerkinSolution_le W hsym ℓ (hmem_span α)⟩

/-- `16 \times 16` (`256`-sensor) Cartesian grid patch stencil on `ℝ^2` with step `h`, indexed via
`finProdFinEquiv` with grid node `(7, 7)` anchored at offset `0`. -/
def patchStencil2D_16 (h : ℝ) : PatchStencil (16 * 16) 2 := fun idx ↦
  let ij := finProdFinEquiv.symm idx
  WithLp.toLp 2 ![((ij.1 : ℝ) - 7) * h, ((ij.2 : ℝ) - 7) * h]

/-- Definitional unfolding of `patchStencil2D_16`. -/
theorem patchStencil2D_16_def (h : ℝ) (idx : Fin (16 * 16)) :
    patchStencil2D_16 h idx =
      let ij := finProdFinEquiv.symm idx
      WithLp.toLp 2 ![((ij.1 : ℝ) - 7) * h, ((ij.2 : ℝ) - 7) * h] := rfl

/-- First coordinate of `patchStencil2D_16` at Cartesian index `(i, j)`. -/
@[simp, grind =]
theorem patchStencil2D_16_ofLp_zero (h : ℝ) (i j : Fin 16) :
    (patchStencil2D_16 h (finProdFinEquiv (i, j))).ofLp 0 = ((i : ℝ) - 7) * h := by
  simp [patchStencil2D_16]

/-- Second coordinate of `patchStencil2D_16` at Cartesian index `(i, j)`. -/
@[simp, grind =]
theorem patchStencil2D_16_ofLp_one (h : ℝ) (i j : Fin 16) :
    (patchStencil2D_16 h (finProdFinEquiv (i, j))).ofLp 1 = ((j : ℝ) - 7) * h := by
  simp [patchStencil2D_16]

/-- The central grid index `(7, 7)` of `patchStencil2D_16 h` corresponds to zero spatial offset
(so the query point `x` itself belongs to the `16 \times 16` patch). -/
theorem patchStencil2D_16_center (h : ℝ) :
    patchStencil2D_16 h (finProdFinEquiv (7, 7)) = 0 := by
  ext k; fin_cases k <;> simp [patchStencil2D_16]

/-- Canonical index embedding `Fin (9 * 9) → Fin (16 * 16)` mapping `(i, j)` in the centered
`9 \times 9` Cartesian patch (`r = 4`) to `(i + 3, j + 3)` in `patchStencil2D_16`. -/
def patchEmbed2D_9_to_16 (idx : Fin (9 * 9)) : Fin (16 * 16) :=
  let ij := finProdFinEquiv.symm idx
  finProdFinEquiv (⟨ij.1.1 + 3, by omega⟩, ⟨ij.2.1 + 3, by omega⟩)

/-- Definitional unfolding of `patchEmbed2D_9_to_16`. -/
theorem patchEmbed2D_9_to_16_def (idx : Fin (9 * 9)) :
    patchEmbed2D_9_to_16 idx =
      let ij := finProdFinEquiv.symm idx
      finProdFinEquiv (⟨ij.1.1 + 3, by omega⟩, ⟨ij.2.1 + 3, by omega⟩) := rfl

/-- Injectivity of `patchEmbed2D_9_to_16`. -/
theorem injective_patchEmbed2D_9_to_16 : Function.Injective patchEmbed2D_9_to_16 := by
  intro a b hab
  simp only [patchEmbed2D_9_to_16, Equiv.apply_eq_iff_eq, Prod.mk.injEq, Fin.mk.injEq] at hab
  apply finProdFinEquiv.symm.injective
  ext <;> omega

/-- Exact stencil compatibility `patchStencil2D_16 h ∘ patchEmbed2D_9_to_16 = patchStencil2D 4 h`
embedding the `9 \times 9` centered Cartesian stencil into the `16 \times 16` Cartesian stencil. -/
theorem patchStencil2D_16_comp_patchEmbed2D_9_to_16 (h : ℝ) (idx : Fin (9 * 9)) :
    patchStencil2D_16 h (patchEmbed2D_9_to_16 idx) = patchStencil2D 4 h idx := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  ext k
  have h16_0 := patchStencil2D_16_ofLp_zero h ⟨i.1 + 3, by omega⟩ ⟨j.1 + 3, by omega⟩
  have h16_1 := patchStencil2D_16_ofLp_one h ⟨i.1 + 3, by omega⟩ ⟨j.1 + 3, by omega⟩
  have h9_0 := patchStencil2D_ofLp_zero 4 h i j
  have h9_1 := patchStencil2D_ofLp_one 4 h i j
  simp only [patchEmbed2D_9_to_16, Equiv.symm_apply_apply]
  fin_cases k
  · erw [h16_0, h9_0]; push_cast; ring
  · erw [h16_1, h9_1]; push_cast; ring

/-- Five Cartesian patch sensor counts `1, 9, 25, 81, 256` corresponding to `1\times 1`,
`3\times 3`, `5\times 5`, `9\times 9`, and `16\times 16` stencils. -/
def bench2DMultiScalePatchCounts : Fin 5 → ℕ := ![1 * 1, 3 * 3, 5 * 5, 9 * 9, 16 * 16]

/-- Explicit values and strict monotonicity of `bench2DMultiScalePatchCounts`. -/
theorem bench2DMultiScalePatchCounts_vals_and_strictMono :
    bench2DMultiScalePatchCounts 0 = 1 ∧ bench2DMultiScalePatchCounts 1 = 9 ∧
      bench2DMultiScalePatchCounts 2 = 25 ∧ bench2DMultiScalePatchCounts 3 = 81 ∧
      bench2DMultiScalePatchCounts 4 = 256 ∧ StrictMono bench2DMultiScalePatchCounts := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [bench2DMultiScalePatchCounts]

/-- **Simultaneous five-size patch hierarchy monotonicity (`1×1`, `3×3`, `5×5`, `9×9`, `16×16`)**:
both `patchInfEmpiricalLoss` and `patchInfTestRelL2Error` decrease monotonically along the nested
chain `patchStencil2D 0 h` (`1`) `→` `patchStencil2D 1 h` (`9`) `→` `patchStencil2D 2 h` (`25`)
`→` `patchStencil2D 4 h` (`81`) `→` `patchStencil2D_16 h` (`256`). -/
theorem bench2DMultiScale_patchInfError_five_sizes_chain (K N_p M_t : ℕ) (h : ℝ)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin 2)) (u_obs : Fin N_p → ℝ)
    (u_test : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_test : Fin M_t → EuclideanSpace ℝ (Fin 2)) (u_ref : Fin M_t → ℝ) :
    (patchInfEmpiricalLoss (16 * 16) 2 K N_p (patchStencil2D_16 h) u₀ x_obs u_obs ≤
        patchInfEmpiricalLoss (9 * 9) 2 K N_p (patchStencil2D 4 h) u₀ x_obs u_obs ∧
      patchInfEmpiricalLoss (9 * 9) 2 K N_p (patchStencil2D 4 h) u₀ x_obs u_obs ≤
        patchInfEmpiricalLoss (5 * 5) 2 K N_p (patchStencil2D 2 h) u₀ x_obs u_obs ∧
      patchInfEmpiricalLoss (5 * 5) 2 K N_p (patchStencil2D 2 h) u₀ x_obs u_obs ≤
        patchInfEmpiricalLoss (3 * 3) 2 K N_p (patchStencil2D 1 h) u₀ x_obs u_obs ∧
      patchInfEmpiricalLoss (3 * 3) 2 K N_p (patchStencil2D 1 h) u₀ x_obs u_obs ≤
        patchInfEmpiricalLoss (1 * 1) 2 K N_p (patchStencil2D 0 h) u₀ x_obs u_obs) ∧
    (patchInfTestRelL2Error (16 * 16) 2 K M_t (patchStencil2D_16 h) u_test x_test u_ref ≤
        patchInfTestRelL2Error (9 * 9) 2 K M_t (patchStencil2D 4 h) u_test x_test u_ref ∧
      patchInfTestRelL2Error (9 * 9) 2 K M_t (patchStencil2D 4 h) u_test x_test u_ref ≤
        patchInfTestRelL2Error (5 * 5) 2 K M_t (patchStencil2D 2 h) u_test x_test u_ref ∧
      patchInfTestRelL2Error (5 * 5) 2 K M_t (patchStencil2D 2 h) u_test x_test u_ref ≤
        patchInfTestRelL2Error (3 * 3) 2 K M_t (patchStencil2D 1 h) u_test x_test u_ref ∧
      patchInfTestRelL2Error (3 * 3) 2 K M_t (patchStencil2D 1 h) u_test x_test u_ref ≤
        patchInfTestRelL2Error (1 * 1) 2 K M_t (patchStencil2D 0 h) u_test x_test u_ref) := by
  have h01 : (0 : ℕ) ≤ 1 := by omega
  have h12 : (1 : ℕ) ≤ 2 := by omega
  have h24 : (2 : ℕ) ≤ 4 := by omega
  refine ⟨⟨patchInfEmpiricalLoss_antitone patchEmbed2D_9_to_16
      (patchStencil2D_16_comp_patchEmbed2D_9_to_16 h) u₀ x_obs u_obs,
    patchInfEmpiricalLoss_antitone (patchEmbed2D h24)
      (patchStencil2D_comp_patchEmbed2D h24 h) u₀ x_obs u_obs,
    patchInfEmpiricalLoss_antitone (patchEmbed2D h12)
      (patchStencil2D_comp_patchEmbed2D h12 h) u₀ x_obs u_obs,
    patchInfEmpiricalLoss_antitone (patchEmbed2D h01)
      (patchStencil2D_comp_patchEmbed2D h01 h) u₀ x_obs u_obs⟩,
    ⟨patchInfTestRelL2Error_antitone patchEmbed2D_9_to_16
      (patchStencil2D_16_comp_patchEmbed2D_9_to_16 h) u_test x_test u_ref,
    patchInfTestRelL2Error_antitone (patchEmbed2D h24)
      (patchStencil2D_comp_patchEmbed2D h24 h) u_test x_test u_ref,
    patchInfTestRelL2Error_antitone (patchEmbed2D h12)
      (patchStencil2D_comp_patchEmbed2D h12 h) u_test x_test u_ref,
    patchInfTestRelL2Error_antitone (patchEmbed2D h01)
      (patchStencil2D_comp_patchEmbed2D h01 h) u_test x_test u_ref⟩⟩

end MsFEMAndPatchHierarchy

/-! ### Part 2: Radiative Transfer `51 × 51` Test Mesh and `50`-Model Ensemble Bridge -/

section RTEMeshAndEnsembleBridge

/-- Uniform `51 \times 51` Cartesian evaluation mesh `(i / 50, j / 50)` on `[0, 1]^2`. -/
def rteTestMeshGrid (p : Fin 51 × Fin 51) : RTESpace 2 :=
  WithLp.toLp 2 ![(p.1 : ℝ) / 50, (p.2 : ℝ) / 50]

/-- Definitional unfolding of `rteTestMeshGrid`. -/
theorem rteTestMeshGrid_def (p : Fin 51 × Fin 51) :
    rteTestMeshGrid p = WithLp.toLp 2 ![(p.1 : ℝ) / 50, (p.2 : ℝ) / 50] := rfl

/-- First coordinate of `rteTestMeshGrid p`. -/
@[simp, grind =]
theorem rteTestMeshGrid_ofLp_zero (p : Fin 51 × Fin 51) :
    (rteTestMeshGrid p).ofLp 0 = (p.1 : ℝ) / 50 := by
  simp [rteTestMeshGrid]

/-- Second coordinate of `rteTestMeshGrid p`. -/
@[simp, grind =]
theorem rteTestMeshGrid_ofLp_one (p : Fin 51 × Fin 51) :
    (rteTestMeshGrid p).ofLp 1 = (p.2 : ℝ) / 50 := by
  simp [rteTestMeshGrid]

/-- Every node of `rteTestMeshGrid` belongs to `rteUnitSquare = [0, 1]^2`. -/
theorem mem_rteUnitSquare_rteTestMeshGrid (p : Fin 51 × Fin 51) :
    rteTestMeshGrid p ∈ rteUnitSquare := by
  rw [mem_rteUnitSquare_iff, rteTestMeshGrid_ofLp_zero, rteTestMeshGrid_ofLp_one]
  have hp1 : (p.1 : ℝ) ≤ 50 := by exact_mod_cast Nat.le_pred_of_lt p.1.isLt
  have hp2 : (p.2 : ℝ) ≤ 50 := by exact_mod_cast Nat.le_pred_of_lt p.2.isLt
  exact ⟨⟨by positivity, div_le_one_of_le₀ hp1 (by norm_num)⟩,
    ⟨by positivity, div_le_one_of_le₀ hp2 (by norm_num)⟩⟩

/-- All `2601` nodes of `rteTestMeshGrid` are pairwise distinct. -/
theorem injective_rteTestMeshGrid : Function.Injective rteTestMeshGrid := by
  intro p q hpq
  have h0 := congrArg (fun x : RTESpace 2 ↦ x.ofLp 0) hpq
  have h1 := congrArg (fun x : RTESpace 2 ↦ x.ofLp 1) hpq
  simp only [rteTestMeshGrid_ofLp_zero, rteTestMeshGrid_ofLp_one] at h0 h1
  ext
  · exact Nat.cast_injective (by linarith : (p.1 : ℝ) = (q.1 : ℝ))
  · exact Nat.cast_injective (by linarith : (p.2 : ℝ) = (q.2 : ℝ))

/-- Ensemble size `M = 50` for radiative transfer downscaling model averaging. -/
def rteEnsembleSize : ℕ := 50

instance : NeZero rteEnsembleSize := ⟨by norm_num [rteEnsembleSize]⟩

/-- Five uniform observation counts `9, 16, 25, 36, 49` (`3^2` through `7^2`) for radiative
transfer downscaling experiments. -/
def rteObsCounts : Fin 5 → ℕ := ![9, 16, 25, 36, 49]

/-- Explicit values and strict monotonicity of `rteObsCounts`. -/
theorem rteObsCounts_vals_and_strictMono :
    rteObsCounts 0 = 9 ∧ rteObsCounts 1 = 16 ∧ rteObsCounts 2 = 25 ∧
      rteObsCounts 3 = 36 ∧ rteObsCounts 4 = 49 ∧ StrictMono rteObsCounts := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [rteObsCounts]

/-- **Radiative transfer inflow Dirichlet boundary and `50`-model ensemble relative `\ell^2`
bridge**: for every high-contrast parameter `\omega : \mathbb{R}`, `rteChannelIntensity` at
`\varepsilon = 1/1000` satisfies `HasRTEInflowDirichletBC` on `rteUnitSquare` alongside both
`IsMultiscaleRTESolution` and `IsRTEDiffusionSolution`, and for every `50`-member ensemble `θEns`
of downscaling models `G_θ` evaluated on `rteTestMeshGrid`, the ensemble-mean relative `\ell^2`
error never exceeds the average single-model relative `\ell^2` error. -/
theorem rte_channel_inflow_and_ensemble_bridge {Θ U : Type*} (ω : ℝ)
    (G_θ : Θ → U → RTESpace 2 → ℝ) (θEns : Fin rteEnsembleSize → Θ) (u_coarse : U)
    (u_ref : Fin 51 × Fin 51 → ℝ) :
    HasRTEInflowDirichletBC rteUnitSquare rteSquareOutwardNormal
        (rteChannelIntensity rteBenchmarkEpsilon ω)
        (rteChannelIntensity rteBenchmarkEpsilon ω) ∧
      IsMultiscaleRTESolution rteUnitSquare rteChannelScattering ω rteBenchmarkEpsilon
        (rteChannelIntensity rteBenchmarkEpsilon ω) ∧
      IsRTEDiffusionSolution rteUnitSquare rteChannelScattering ω
        (fun x ↦ rteChannelDiffusionSol x ω) ∧
      NumericalAnalysis.relativeL2Error u_ref
          (bdonMeshEnsembleMean G_θ θEns u_coarse rteTestMeshGrid) ≤
        (rteEnsembleSize : ℝ)⁻¹ * ∑ k : Fin rteEnsembleSize,
          NumericalAnalysis.relativeL2Error u_ref
            (fun p ↦ G_θ (θEns k) u_coarse (rteTestMeshGrid p)) :=
  ⟨hasRTEInflowDirichletBC_iff.mpr fun _ _ _ _ ↦ rfl,
    isMultiscaleRTESolution_channel rteUnitSquare rteBenchmarkEpsilon_ne_zero ω,
    isRTEDiffusionSolution_channel rteUnitSquare ω,
    relativeL2Error_bdonMeshEnsembleMean_le G_θ θEns u_coarse rteTestMeshGrid u_ref⟩

end RTEMeshAndEnsembleBridge

/-! ### Part 3: End-to-End `d = 2` Joint Intended-Domain Master Witness -/

section MasterWitness2D

private lemma two_add_cos_pos_2d (θ : ℝ) : 0 < 2 + Real.cos θ := by
  linarith [Real.neg_one_le_cos θ]

/-- Diagonal `2 \times 2` oscillatory unit-cell permeability tensor
`a_{ij}(y) = (2 + \cos(2\pi y_0))^{-1}\,\delta_{ij}` on `EuclideanSpace ℝ (Fin 2)`. -/
def d2TrigPermeabilityMatrix : Matrix (Fin 2) (Fin 2) (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Matrix.of fun i j y ↦ if i = j then (2 + Real.cos (2 * Real.pi * y.ofLp 0))⁻¹ else 0

/-- Entrywise evaluation of `d2TrigPermeabilityMatrix`. -/
@[simp, grind =]
theorem d2TrigPermeabilityMatrix_apply (i j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    d2TrigPermeabilityMatrix i j y =
      if i = j then (2 + Real.cos (2 * Real.pi * y.ofLp 0))⁻¹ else 0 := rfl

/-- Smoothness of every entry of `d2TrigPermeabilityMatrix`. -/
theorem contDiff_d2TrigPermeabilityMatrix (i j : Fin 2) :
    ContDiff ℝ ⊤ (d2TrigPermeabilityMatrix i j) := by
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  by_cases hij : i = j
  · have hfun : d2TrigPermeabilityMatrix i j =
        fun y ↦ (2 + Real.cos (2 * Real.pi * P0 y))⁻¹ := by ext y; simp [hij, P0]
    rw [hfun]
    exact (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul P0.contDiff))).inv
      fun _ ↦ (two_add_cos_pos_2d _).ne'
  · have hfun : d2TrigPermeabilityMatrix i j = fun _ ↦ 0 := by ext y; simp [hij]
    rw [hfun]; exact contDiff_const

private lemma coordPartial_comp_proj0_2d {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    coordPartial (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z.ofLp 0)) i y =
      if i = 0 then deriv g (y.ofLp 0) else 0 := by
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (P z))
      ((fderiv ℝ g (P y)).comp P) y := (hg (P y)).hasFDerivAt.comp y P.hasFDerivAt
  rw [coordPartial_apply]
  change fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (P z)) y (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul]
  have hPi : P (EuclideanSpace.single i 1) = if i = 0 then 1 else 0 := by simp [P, eq_comm]
  have hPy : P y = y.ofLp 0 := rfl
  rw [hPi, hPy]; split_ifs <;> ring

private lemma hasZeroUnitCellMean_comp_proj0_2d {g : ℝ → ℝ}
    (hg : Continuous g) (hmean : ∫ t in (0 : ℝ)..1, g t = 0) :
    HasZeroUnitCellMean (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y.ofLp 0)) := by
  rw [hasZeroUnitCellMean_iff]
  let S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
  have hS_mem : ∀ x : Fin 2 → ℝ, x ∈ S ↔ ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ↦ Set.mem_univ_pi
  have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' S = unitCell 2 := by
    ext y; rw [mem_unitCell_iff]; exact hS_mem y.ofLp
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hcompact : IsCompact (unitCell 2) := by
    have heq : unitCell 2 = (@WithLp.toLp 2 (Fin 2 → ℝ)) '' S := by
      ext y; rw [mem_unitCell_iff]
      exact ⟨fun hy ↦ ⟨y.ofLp, (hS_mem y.ofLp).mpr hy, @WithLp.toLp_ofLp 2 (Fin 2 → ℝ) y⟩,
        fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hS_mem x).mp hx⟩
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))
  refine ⟨(hg.comp P0.continuous).continuousOn.integrableOn_compact hcompact, ?_⟩
  let μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsProbabilityMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
  have htrans : ∫ y in unitCell 2, g (y.ofLp 0) = ∫ z in S, g (z 0) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]
  have hvol_pi : (volume : Measure (Fin 2 → ℝ)).restrict S = Measure.pi (fun _ ↦ μI) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ))
      (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
  have hIcc : ∫ t : ℝ, g t ∂μI = ∫ t in (0 : ℝ)..1, g t := by
    change ∫ t in Set.Icc (0 : ℝ) 1, g t = ∫ t in (0 : ℝ)..1, g t
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [htrans, hvol_pi,
    MeasureTheory.integral_comp_eval (μ := fun _ : Fin 2 ↦ μI) (i := 0) hg.aestronglyMeasurable,
    hIcc, hmean]

private lemma fin_two_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by omega

/-- `patchTrigCorrector 2` is a genuine periodic zero-mean unit-cell corrector for
`d2TrigPermeabilityMatrix`. -/
theorem isPeriodicCellCorrector_patchTrigCorrector_two :
    IsPeriodicCellCorrector d2TrigPermeabilityMatrix (patchTrigCorrector 2) := by
  let g0 : ℝ → ℝ := fun t ↦ (2 + Real.cos (2 * Real.pi * t))⁻¹
  let c0 : ℝ → ℝ := fun s ↦ (4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s)
  have hg0_smooth : ContDiff ℝ ⊤ g0 :=
    (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).inv
      fun _ ↦ (two_add_cos_pos_2d _).ne'
  have hg0_diff : Differentiable ℝ g0 :=
    (hg0_smooth.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).differentiable one_ne_zero
  have hc0_smooth : ContDiff ℝ ⊤ c0 :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hc0_diff : Differentiable ℝ c0 :=
    (hc0_smooth.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).differentiable one_ne_zero
  have hg0_deriv : ∀ t : ℝ, HasDerivAt g0
      (2 * Real.pi * Real.sin (2 * Real.pi * t) / (2 + Real.cos (2 * Real.pi * t)) ^ 2) t :=
    fun t ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hden : HasDerivAt (fun s : ℝ ↦ 2 + Real.cos (2 * Real.pi * s))
          (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
        simpa using ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t harg).const_add 2
      exact (hden.inv (two_add_cos_pos_2d _).ne').congr_deriv (by ring)
  have hc0_deriv : ∀ t : ℝ, HasDerivAt c0 ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * t)) t :=
    fun t ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      exact (((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t harg).const_mul
        (4 * Real.pi)⁻¹).congr_deriv (by field_simp [Real.pi_ne_zero]; ring)
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; rcases fin_two_eq_zero_or_one j with rfl | rfl
    · have hfun : patchTrigCorrector 2 0 = fun y ↦ c0 (P0 y) := by ext y; simp [c0, P0]
      rw [hfun]; exact (hc0_smooth.comp P0.contDiff).of_le le_top
    · have hfun : patchTrigCorrector 2 1 = fun _ ↦ 0 := by ext y; simp
      rw [hfun]; exact contDiff_const
  · intro j; rw [isUnitCellPeriodic_iff]; intro y k
    rcases fin_two_eq_zero_or_one j with rfl | rfl
    · simp only [patchTrigCorrector_apply, ↓reduceIte, PiLp.add_apply]
      rw [show 2 * Real.pi * (y.ofLp 0 + (k 0 : ℝ)) =
        2 * Real.pi * y.ofLp 0 + (k 0) * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
    · simp
  · intro j; rcases fin_two_eq_zero_or_one j with rfl | rfl
    · have hfun : patchTrigCorrector 2 0 = fun y ↦ c0 (y.ofLp 0) := by ext y; simp [c0]
      rw [hfun]; refine hasZeroUnitCellMean_comp_proj0_2d hc0_smooth.continuous ?_
      have hprim : ∀ t : ℝ, HasDerivAt
          (fun s : ℝ ↦ -(8 * Real.pi ^ 2)⁻¹ * Real.cos (2 * Real.pi * s)) (c0 t) t := fun t ↦ by
        have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        exact (((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t harg).const_mul
          (-(8 * Real.pi ^ 2)⁻¹)).congr_deriv (by
            simp only [c0]; field_simp [Real.pi_ne_zero]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
        (hc0_smooth.continuous.intervalIntegrable 0 1)]
      simp [Real.cos_two_pi]
    · have hfun : patchTrigCorrector 2 1 = fun _ ↦ (0 : ℝ) := by ext y; simp
      rw [hfun]; exact hasZeroUnitCellMean_comp_proj0_2d continuous_const (by simp)
  · intro j y; rcases fin_two_eq_zero_or_one j with rfl | rfl
    · have hχ0 : patchTrigCorrector 2 0 = fun z ↦ c0 (z.ofLp 0) := by ext z; simp [c0]
      let q : ℝ → ℝ := fun s ↦ g0 s * ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * s))
      have hq_eq : ∀ s : ℝ, q s = (1 / 2 : ℝ) - g0 s := fun s ↦ by
        have hpos : 2 + Real.cos (2 * Real.pi * s) ≠ 0 := (two_add_cos_pos_2d _).ne'
        simp only [q, g0]; field_simp [hpos]; ring
      have hq_diff : Differentiable ℝ q := by
        rw [funext hq_eq]; exact (differentiable_const _).sub hg0_diff
      have hq_deriv : deriv q (y.ofLp 0) =
          -(2 * Real.pi * Real.sin (2 * Real.pi * y.ofLp 0) /
            (2 + Real.cos (2 * Real.pi * y.ofLp 0)) ^ 2) := by
        have hd : HasDerivAt q
            (0 - 2 * Real.pi * Real.sin (2 * Real.pi * y.ofLp 0) /
              (2 + Real.cos (2 * Real.pi * y.ofLp 0)) ^ 2) (y.ofLp 0) := by
          rw [funext hq_eq]
          exact (hasDerivAt_const (y.ofLp 0) (1 / 2 : ℝ)).sub (hg0_deriv (y.ofLp 0))
        simpa using hd.deriv
      have hflux00 : (fun y' : EuclideanSpace ℝ (Fin 2) ↦
          d2TrigPermeabilityMatrix 0 0 y' * coordPartial (patchTrigCorrector 2 0) 0 y') =
          fun y' ↦ q (y'.ofLp 0) := by
        ext y'; rw [hχ0, coordPartial_comp_proj0_2d hc0_diff 0 y', (hc0_deriv (y'.ofLp 0)).deriv]
        simp [q, g0]
      have h01 : (fun y' : EuclideanSpace ℝ (Fin 2) ↦
          d2TrigPermeabilityMatrix 0 1 y' * coordPartial (patchTrigCorrector 2 0) 1 y') =
          fun _ ↦ 0 := by ext y'; simp
      have h10 : (fun y' : EuclideanSpace ℝ (Fin 2) ↦
          d2TrigPermeabilityMatrix 1 0 y' * coordPartial (patchTrigCorrector 2 0) 0 y') =
          fun _ ↦ 0 := by ext y'; simp
      have h11 : (fun y' : EuclideanSpace ℝ (Fin 2) ↦
          d2TrigPermeabilityMatrix 1 1 y' * coordPartial (patchTrigCorrector 2 0) 1 y') =
          fun _ ↦ 0 := by ext y'; rw [hχ0, coordPartial_comp_proj0_2d hc0_diff 1 y']; simp
      have ha00 : d2TrigPermeabilityMatrix 0 0 = fun z ↦ g0 (z.ofLp 0) := by ext z; simp [g0]
      have ha10 : d2TrigPermeabilityMatrix 1 0 = fun _ ↦ 0 := by ext z; simp
      rw [cellEllipticOp_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, hflux00, h01, h10, h11, ha00, ha10,
        coordPartial_comp_proj0_2d hq_diff 0 y, coordPartial_comp_proj0_2d hg0_diff 0 y,
        coordPartial_const, hq_deriv, (hg0_deriv (y.ofLp 0)).deriv]
      simp
    · have hχ1 : patchTrigCorrector 2 1 = fun _ ↦ 0 := by ext z; simp
      have ha01 : d2TrigPermeabilityMatrix 0 1 = fun _ ↦ 0 := by ext z; simp
      have ha11 : d2TrigPermeabilityMatrix 1 1 = fun z ↦ g0 (z.ofLp 0) := by ext z; simp [g0]
      rw [hχ1, cellEllipticOp_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, ha01, ha11, coordPartial_comp_proj0_2d hg0_diff 1 y]
      simp

/-- Generic `9`-sensor (`3 \times 3`) two-dimensional `StackedDeepONet 9 2 3` family lifting the
central-difference network for `\theta \cdot \chi` onto `patchStencil2D 1 h`. -/
def d2GenParamPatchDON (χ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (ε h θ : ℝ) :
    StackedDeepONet 9 2 3 :=
  (finiteDiffPatchDON 2 (fun j y ↦ θ * χ j y) ε h).liftPatch (centeredCrossEmbed2D 1 le_rfl)

/-- Parameterized `9`-sensor (`3 \times 3`) two-dimensional `StackedDeepONet 9 2 3` family obtained
by lifting the central-difference network for `\theta \cdot \chi_{\mathrm{trig}, 2}` from the
`5`-point cross stencil onto `patchStencil2D 1 h`. -/
def d2ParamPatchDON (ε h θ : ℝ) : StackedDeepONet 9 2 3 :=
  (finiteDiffPatchDON 2 (fun j y ↦ θ * patchTrigCorrector 2 j y) ε h).liftPatch
    (centeredCrossEmbed2D 1 le_rfl)

/-- Definitional unfolding of `d2ParamPatchDON`. -/
theorem d2ParamPatchDON_def (ε h θ : ℝ) :
    d2ParamPatchDON ε h θ =
      (finiteDiffPatchDON 2 (fun j y ↦ θ * patchTrigCorrector 2 j y) ε h).liftPatch
        (centeredCrossEmbed2D 1 le_rfl) := rfl

/-- Parameterized two-dimensional `3 \times 3` patch operator mapping parameter `θ`, coarse profile
`u`, and query point `x` to `patchDONEval (d2ParamPatchDON ε h θ) (patchStencil2D 1 h) u x`. -/
def d2ParamPatchOp (ε h : ℝ) (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  patchDONEval (d2ParamPatchDON ε h θ) (patchStencil2D 1 h) u x

/-- Definitional unfolding of `d2ParamPatchOp`. -/
theorem d2ParamPatchOp_def (ε h θ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    d2ParamPatchOp ε h θ u x =
      patchDONEval (d2ParamPatchDON ε h θ) (patchStencil2D 1 h) u x := rfl

/-- Explicit affine-in-`\theta` central-difference formula for `d2ParamPatchOp`. -/
theorem d2ParamPatchOp_eq (ε h θ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    d2ParamPatchOp ε h θ u x =
      u x + θ * (ε * ∑ j : Fin 2, patchTrigCorrector 2 j (ε⁻¹ • x) *
        ((u (x + EuclideanSpace.single j h) - u (x - EuclideanSpace.single j h)) / (2 * h))) := by
  rw [d2ParamPatchOp_def, d2ParamPatchDON_def,
    patchDONEval_liftPatch _ (centeredCrossEmbed2D 1 le_rfl)
      (patchStencil2D_comp_centeredCrossEmbed2D 1 le_rfl h),
    patchDONEval_finiteDiffPatchDON_eq]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Measurability of the parameter map `\theta \mapsto d2ParamPatchOp ε h θ u x` for every coarse
input `u` and query location `x`. -/
@[fun_prop]
theorem measurable_d2ParamPatchOp (ε h : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun θ : ℝ ↦ d2ParamPatchOp ε h θ u x) := by
  have hfun : (fun θ : ℝ ↦ d2ParamPatchOp ε h θ u x) = fun θ : ℝ ↦
      u x + θ * (ε * ∑ j : Fin 2, patchTrigCorrector 2 j (ε⁻¹ • x) *
        ((u (x + EuclideanSpace.single j h) - u (x - EuclideanSpace.single j h)) / (2 * h))) :=
    funext fun θ ↦ d2ParamPatchOp_eq ε h θ u x
  rw [hfun]
  fun_prop

/-- Exact evaluation of `d2ParamPatchOp` on any two-dimensional quadratic polynomial for `h ≠ 0`:
central finite differences on the `3 \times 3` patch recover the exact first-order partial
derivatives of `u₀` for every parameter `\theta : \mathbb{R}`. -/
theorem d2ParamPatchOp_quadratic_eq (ε : ℝ) {h : ℝ} (hh : h ≠ 0) (θ : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c : ℝ)
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₀ : u₀ = fun z ↦ (∑ p : Fin 2, ∑ q : Fin 2, A p q * z.ofLp p * z.ofLp q) +
      (∑ p : Fin 2, b p * z.ofLp p) + c)
    (x : EuclideanSpace ℝ (Fin 2)) :
    d2ParamPatchOp ε h θ u₀ x =
      downscalingOperator (fun j y ↦ θ * patchTrigCorrector 2 j y) ε u₀ x := by
  subst hu₀
  exact patchDONEval_finiteDiffPatchDON2D_quadratic_eq 1 le_rfl
    (fun j y ↦ θ * patchTrigCorrector 2 j y) ε h hh A b c x

/-- **End-to-end two-dimensional multiscale Bayesian Patch-DeepONet master witness**:
on `d = 2`, `\Omega = [0, 1]^2` (`unitCube 2`), `\varepsilon = 1/8` (`bench2DSingleFastEpsilon`),
patch step `h = 1/16`, quadratic homogenized profile `u_0(z) = z_0 (1 - z_0) + z_1 (1 - z_1)`,
interior query `x_0 = (1/32, 1/4) \in \mathrm{int}(\Omega)`, `9`-node interior observation grid
`x_obs` on `\Omega`, noise `\sigma = 1/200` (`bench2DNoisySigma`), prior `\mathcal{N}(0, 1)`, and
`2`-member ensemble `\theta_{\mathrm{ens}} = (0, 2)`:
1. Both `(trigPermeabilityMatrix 2, trigCellCorrector 2)` and
   `(d2TrigPermeabilityMatrix, patchTrigCorrector 2)` satisfy `IsPeriodicCellCorrector`,
   `A_1(u_0) = 0`, and `A_1(u_1) + A_2(u_0) = 0` everywhere on `\mathbb{R}^2 \times \mathbb{R}^2`;
2. At `\theta = 1`, the `3 \times 3` Patch-DeepONet `d2ParamPatchOp` recovers
   `downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀` with **zero error**
   everywhere on `\mathbb{R}^2`, while the fine-scale correction at `x_0 \in \mathrm{int}(\Omega)`
   is strictly nonzero (`downscalingOperator ... u₀ x₀ ≠ u₀ x₀`);
3. `bdonMarginalEvidence` is strictly positive, both `bdonPosteriorMeasure` and
   `bdonPredictiveMeasure` are genuine probability measures, the posterior evaluation lies in `L^2`,
   and the predictive variance splits into `\sigma^2 + \mathrm{bdonPosteriorEpistemicVar}`;
4. `bdonEnsembleEpistemicVar > 0`, `bdonEnsembleMean` recovers the exact downscaled value at `x₀`,
   and the ensemble mean achieves strictly smaller squared error than the ensemble average squared
   error. -/
theorem d2_multiscale_bdon_master_witness :
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ z.ofLp 0 * (1 - z.ofLp 0) + z.ofLp 1 * (1 - z.ofLp 1)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 32, 1 / 4]
    let prior : Measure ℝ := gaussianReal 0 1
    let x_obs : Fin 9 → EuclideanSpace ℝ (Fin 2) := fun idx ↦
      let ij := (finProdFinEquiv (m := 3) (n := 3)).symm idx
      WithLp.toLp 2 ![((ij.1 : ℝ) + 1) / 4, ((ij.2 : ℝ) + 1) / 4]
    let u_obs : Fin 9 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ u₀
    let g_obs : Fin 9 → ℝ :=
      fun j ↦ downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ (x_obs j)
    let θEns : Fin 2 → ℝ := ![0, 2]
    let G_op := d2ParamPatchOp bench2DSingleFastEpsilon (1 / 16)
    x₀ ∈ interior (unitCube 2) ∧
      (∀ j : Fin 9, x_obs j ∈ unitCube 2) ∧
      (IsPeriodicCellCorrector (trigPermeabilityMatrix 2) (trigCellCorrector 2) ∧
        IsPeriodicCellCorrector d2TrigPermeabilityMatrix (patchTrigCorrector 2) ∧
        twoScaleOpA1 d2TrigPermeabilityMatrix (slowScaleLift u₀) = 0 ∧
        ∀ x y : EuclideanSpace ℝ (Fin 2),
          twoScaleOpA1 d2TrigPermeabilityMatrix
              (firstOrderCorrectorProfile (patchTrigCorrector 2) u₀) x y +
            twoScaleOpA2 d2TrigPermeabilityMatrix (slowScaleLift u₀) x y = 0) ∧
      ((∀ x : EuclideanSpace ℝ (Fin 2),
          G_op 1 u₀ x = downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ x) ∧
        downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ x₀ ≠ u₀ x₀) ∧
      (0 < bdonMarginalEvidence G_op u_obs x_obs g_obs bench2DNoisySigma prior ∧
        IsProbabilityMeasure
          (bdonPosteriorMeasure G_op u_obs x_obs g_obs bench2DNoisySigma prior) ∧
        IsProbabilityMeasure
          (bdonPredictiveMeasure G_op u_obs x_obs g_obs bench2DNoisySigma prior u₀ x₀) ∧
        MemLp (fun θ ↦ G_op θ u₀ x₀) 2
          (bdonPosteriorMeasure G_op u_obs x_obs g_obs bench2DNoisySigma prior) ∧
        Var[id; bdonPredictiveMeasure G_op u_obs x_obs g_obs bench2DNoisySigma prior u₀ x₀] =
          bench2DNoisySigma ^ 2 +
            bdonPosteriorEpistemicVar G_op u_obs x_obs g_obs bench2DNoisySigma prior u₀ x₀) ∧
      (0 < bdonEnsembleEpistemicVar G_op θEns u₀ x₀ ∧
        bdonEnsembleMean G_op θEns u₀ x₀ =
          downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ x₀ ∧
        (downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ x₀ -
            bdonEnsembleMean G_op θEns u₀ x₀) ^ 2 <
          (2 : ℝ)⁻¹ * ∑ k : Fin 2,
            (downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ x₀ -
              G_op (θEns k) u₀ x₀) ^ 2) := by
  intro u₀ x₀ prior x_obs u_obs g_obs θEns G_op
  have hx₀_int : x₀ ∈ interior (unitCube 2) := by
    rw [interior_unitCube_two]
    simp only [x₀, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo]
    norm_num
  have hx_obs_mem : ∀ j : Fin 9, x_obs j ∈ unitCube 2 := fun j ↦ by
    obtain ⟨⟨i1, i2⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 3)).surjective j
    rw [mem_unitCube_two_iff]
    simp only [x_obs, Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_Icc]
    have hi1 : (i1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_pred_of_lt i1.isLt
    have hi2 : (i2 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_pred_of_lt i2.isLt
    exact ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩
  have ha_diff : ∀ i k : Fin 2, Differentiable ℝ (d2TrigPermeabilityMatrix i k) :=
    fun i k ↦ ((contDiff_d2TrigPermeabilityMatrix i k).of_le
      (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).differentiable one_ne_zero
  have hχ : IsPeriodicCellCorrector d2TrigPermeabilityMatrix (patchTrigCorrector 2) :=
    isPeriodicCellCorrector_patchTrigCorrector_two
  have hA1_zero : twoScaleOpA1 d2TrigPermeabilityMatrix (slowScaleLift u₀) = 0 :=
    funext₂ fun x y ↦ twoScaleOpA1_slowScaleLift d2TrigPermeabilityMatrix u₀ x y
  have hA1_A2 : ∀ x y : EuclideanSpace ℝ (Fin 2),
      twoScaleOpA1 d2TrigPermeabilityMatrix
          (firstOrderCorrectorProfile (patchTrigCorrector 2) u₀) x y +
        twoScaleOpA2 d2TrigPermeabilityMatrix (slowScaleLift u₀) x y = 0 :=
    twoScaleOpA1_add_twoScaleOpA2_firstOrderCorrectorProfile ha_diff hχ u₀
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun p q ↦ if p = q then (-1 : ℝ) else 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  have hu₀_quad : u₀ = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (∑ p : Fin 2, ∑ q : Fin 2, A p q * z.ofLp p * z.ofLp q) +
        (∑ p : Fin 2, b p * z.ofLp p) + 0 := by
    ext z; simp [u₀, A, b, Fin.sum_univ_two]; ring
  have hG_theta : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      G_op θ u₀ x = u₀ x + θ * (bench2DSingleFastEpsilon *
        ∑ j : Fin 2, patchTrigCorrector 2 j (bench2DSingleFastEpsilon⁻¹ • x) *
          coordPartial u₀ j x) := fun θ x ↦ by
    dsimp only [G_op]
    rw [d2ParamPatchOp_quadratic_eq bench2DSingleFastEpsilon (by norm_num : (1 / 16 : ℝ) ≠ 0)
      θ A b 0 hu₀_quad x, downscalingOperator_apply]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hG_one : ∀ x : EuclideanSpace ℝ (Fin 2),
      G_op 1 u₀ x = downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ x :=
    fun x ↦ by rw [hG_theta 1 x, one_mul, downscalingOperator_apply]
  have hu₀_diff : Differentiable ℝ u₀ := by
    let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    exact (P0.differentiable.mul ((differentiable_const 1).sub P0.differentiable)).add
      (P1.differentiable.mul ((differentiable_const 1).sub P1.differentiable))
  have hdu₀_x0 : coordPartial u₀ 0 x₀ = 15 / 16 := by
    rw [coordPartial_eq_deriv_slice hu₀_diff x₀ 0]
    have hslice : (fun t : ℝ ↦ u₀ (x₀ + EuclideanSpace.single 0 t)) =
        fun t : ℝ ↦ (1 / 32 + t) * (1 - (1 / 32 + t)) + (1 / 4 : ℝ) * (1 - 1 / 4) := by
      ext t; simp [u₀, x₀, EuclideanSpace.single]
    have hd : HasDerivAt
        (fun t : ℝ ↦ (1 / 32 + t) * (1 - (1 / 32 + t)) + (1 / 4 : ℝ) * (1 - 1 / 4))
        (15 / 16) 0 := by
      have hpoly : (fun t : ℝ ↦ (1 / 32 + t) * (1 - (1 / 32 + t)) + (1 / 4 : ℝ) * (1 - 1 / 4)) =
          fun t : ℝ ↦ (-1 : ℝ) * t ^ 2 + (15 / 16 : ℝ) * t + 223 / 1024 := by
        ext t; ring
      rw [hpoly]
      exact (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-1)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (15 / 16))).add
        (hasDerivAt_const (0 : ℝ) (223 / 1024 : ℝ)) |>.congr_deriv (by ring)
    rw [hslice, hd.deriv]
  have hε_val : bench2DSingleFastEpsilon = 1 / 8 := rfl
  have hχ_x0 : patchTrigCorrector 2 0 (bench2DSingleFastEpsilon⁻¹ • x₀) = (4 * Real.pi)⁻¹ := by
    have hcoord : (bench2DSingleFastEpsilon⁻¹ • x₀).ofLp 0 = 1 / 4 := by
      rw [hε_val]; simp [x₀]; norm_num
    rw [patchTrigCorrector_apply]
    simp only [↓reduceIte, hcoord, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one]
  let δ₀ : ℝ := bench2DSingleFastEpsilon *
    ∑ j : Fin 2, patchTrigCorrector 2 j (bench2DSingleFastEpsilon⁻¹ • x₀) * coordPartial u₀ j x₀
  have hδ₀_val : δ₀ = 15 / (512 * Real.pi) := by
    dsimp only [δ₀]
    rw [Fin.sum_univ_two, hχ_x0, hdu₀_x0]
    have hχ1 : patchTrigCorrector 2 1 (bench2DSingleFastEpsilon⁻¹ • x₀) = 0 := by simp
    rw [hχ1, hε_val]
    field_simp [Real.pi_ne_zero]
    ring
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀_val]; positivity
  have hdown_eq :
      downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ x₀ = u₀ x₀ + δ₀ :=
    downscalingOperator_apply (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ x₀
  have hdown_ne :
      downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ x₀ ≠ u₀ x₀ := by
    rw [hdown_eq]; linarith
  have hmeas : ∀ j : Fin 9, Measurable (fun θ : ℝ ↦ G_op θ (u_obs j) (x_obs j)) :=
    fun j ↦ measurable_d2ParamPatchOp _ _ _ _
  have hmeas_new : Measurable (fun θ : ℝ ↦ G_op θ u₀ x₀) :=
    measurable_d2ParamPatchOp _ _ _ _
  have hprior_L2 : MemLp (fun θ : ℝ ↦ G_op θ u₀ x₀) 2 prior := by
    have hfun : (fun θ : ℝ ↦ G_op θ u₀ x₀) = fun θ : ℝ ↦ u₀ x₀ + θ * δ₀ :=
      funext fun θ ↦ hG_theta θ x₀
    rw [hfun]
    exact (memLp_const (u₀ x₀)).add ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).mul_const δ₀)
  have hpost_L2 : MemLp (fun θ : ℝ ↦ G_op θ u₀ x₀) 2
      (bdonPosteriorMeasure G_op u_obs x_obs g_obs bench2DNoisySigma prior) :=
    memLp_two_bdonPosteriorMeasure_of_memLp_prior bench2DNoisySigma_pos hmeas hmeas_new hprior_L2
  have hens_0 : G_op (θEns 0) u₀ x₀ = u₀ x₀ := by
    have h := hG_theta 0 x₀
    have hθ0 : θEns 0 = 0 := rfl
    rw [hθ0, h, zero_mul, add_zero]
  have hens_1 : G_op (θEns 1) u₀ x₀ = u₀ x₀ + 2 * δ₀ := by
    have h := hG_theta 2 x₀
    have hθ1 : θEns 1 = 2 := rfl
    rw [hθ1, h]
  have hmean_ens : bdonEnsembleMean G_op θEns u₀ x₀ = u₀ x₀ + δ₀ := by
    rw [bdonEnsembleMean_def, Fin.sum_univ_two, hens_0, hens_1]; ring
  have hvar_pos : 0 < bdonEnsembleEpistemicVar G_op θEns u₀ x₀ := by
    rw [bdonEnsembleEpistemicVar_pos_iff]
    exact ⟨0, 1, by rw [hens_0, hens_1]; linarith⟩
  have hlt_ens := (sq_sub_bdonEnsembleMean_lt_iff G_op θEns u₀ x₀
    (downscalingOperator (patchTrigCorrector 2) bench2DSingleFastEpsilon u₀ x₀)).mpr hvar_pos
  refine ⟨hx₀_int, hx_obs_mem, ⟨isPeriodicCellCorrector_trig 2, hχ, hA1_zero, hA1_A2⟩,
    ⟨hG_one, hdown_ne⟩,
    ⟨bdonMarginalEvidence_pos G_op u_obs x_obs g_obs bench2DNoisySigma_pos prior hmeas,
      isProbabilityMeasure_bdonPosteriorMeasure G_op u_obs x_obs g_obs bench2DNoisySigma_pos prior
        hmeas,
      isProbabilityMeasure_bdonPredictiveMeasure G_op u_obs x_obs g_obs bench2DNoisySigma_pos prior
        hmeas hmeas_new,
      hpost_L2,
      variance_id_bdonPredictiveMeasure G_op u_obs x_obs g_obs bench2DNoisySigma_pos prior hmeas
        hmeas_new hpost_L2⟩,
    ⟨hvar_pos, by rw [hmean_ens, hdown_eq], by simpa using hlt_ens⟩⟩

end MasterWitness2D

end Papers.arxiv_2308_14188

end
