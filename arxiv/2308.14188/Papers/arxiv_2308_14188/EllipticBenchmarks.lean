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

public import PaperLib.Analysis.EllipticPDE.OneDimHomogenization
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2308_14188.BayesianDON
public import Papers.arxiv_2308_14188.DeepONet
public import Papers.arxiv_2308_14188.PatchOperatorLearning
public import Papers.arxiv_2308_14188.TwoScaleHomogenization

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# 1D and 2D Elliptic Multiscale Benchmarks

This module formalizes the 1D periodic elliptic homogenization benchmark and the 2D
single-fast-variable elliptic benchmark of Zecheng Zhang, Christian Moya, Wing Tat Leung, Guang
Lin, and Hayden Schaeffer, *Bayesian deep operator learning for homogenized to fine-scale maps for
multiscale PDE*, `arXiv:2308.14188v1`, under standard Lean axioms.

1. **1D Elliptic Benchmark**: closed-form unit-cell harmonic average `\bar{a} = \sqrt{39}/10` and
   strict harmonic–arithmetic mean gap `\sqrt{39}/10 < 0.8`, exact homogenized and fine-scale
   Dirichlet solutions, periodic zero-mean unit-cell corrector `\chi_{1\mathrm{D}}`, exact
   zero-error finite-difference patch recovery, the `16`-node uniform observation grid on `[0, 1]`,
   and monotone infimum empirical loss and test relative `\ell^2` error across the five centered
   patch sizes `1, 3, 5, 7, 9`.
2. **2D Single-Fast-Scale Elliptic Benchmark**: periodic unit-cell permeability
   `\kappa_{\mathrm{unit}}(z) = 2 + \sin(2\pi z_0)\cos(2\pi z_1)` with sharp coercivity range
   `[1, 3]`, physics-informed neural network collocation residual equivalence, monotone infimum
   loss and test relative `\ell^2` error across the five Cartesian patch sizes
   `1\times 1, 3\times 3, 5\times 5, 7\times 7, 9\times 9`, observation-subset refinement
   monotonicity, and noisy Bayesian DeepONet posterior, predictive variance decomposition, and
   `100 \times 100` mesh ensemble relative `\ell^2` error bound at `\sigma = 0.005` and `M = 100`.

## Main declarations

* 1D elliptic benchmark (`Papers.arxiv_2308_14188`): `bench1DEpsilon`, `bench1DUnitPermeability`,
  `bench1DPermeability`, `bench1DLiteralPermeability`, `bench1DForcing`, `bench1DHomogCoeff`,
  `bench1D_double_vs_single_scale_ne`, `integral_inv_bench1DUnitPermeability`,
  `harmonicAverage_bench1DUnitPermeability`, `harmonicAverage_lt_complianceAverage_bench1D`,
  `bench1DHomogenizedSol`, `isClassicalMixedEllipticSolution_bench1DHomogenizedSol`,
  `bench1DFineSol`, `isMultiscaleEllipticDirichletSol_bench1DFineSol`, `bench1DCorrector`,
  `isPeriodicCellCorrector_bench1D`, `patchDONEval_finiteDiffPatchDON1D_bench1D_eq`,
  `bench1DObsGrid`, `mem_unitCube_bench1DObsGrid`, `injective_bench1DObsGrid`, `bench1DPatchRadii`,
  `bench1DPatchCounts`, `bench1D_patchInfError_five_sizes_antitone`.
* 2D single-fast-variable benchmark (`Papers.arxiv_2308_14188`): `bench2DSingleFastEpsilon`,
  `bench2DSingleFastUnitKappa`, `bench2DSingleFastKappa`, `bench2DSingleFastMatrix`,
  `bench2DUnitSquare`, `bench2DSingleFastUnitKappa_bounds`, `bench2DSingleFastMatrix_coercive`,
  `bench2DNHPinnEllipticOp`, `bench2D_nhpinn_loss_zero_iff`, `bench2DPatchRadii`,
  `bench2DPatchCounts`, `bench2D_patchInfError_five_sizes_antitone`,
  `bench2D_obsSubset_likelihood_and_loss`, `bench2DNoisySigma`, `bench2DEnsembleSize`,
  `bench2DTestMeshGrid`, `mem_unitSquare_bench2DTestMeshGrid`,
  `bench2D_bdon_noisy_posterior_and_ensemble`.

## Source correspondence

* `main.tex` (`arXiv:2308.14188v1`), Section 6.1 (lines 333–369):
  1D permeability, forcing, `\varepsilon = 1/16`, homogenized and fine-scale Dirichlet solutions,
  `N_p = 16` uniform training observations on `[0, 1]`, and patch sizes `1, 3, 5, 7, 9` ->
  `bench1DEpsilon`, `bench1DPermeability`, `bench1DHomogCoeff`, `bench1DHomogenizedSol`,
  `bench1DFineSol`, `bench1DCorrector`, `patchDONEval_finiteDiffPatchDON1D_bench1D_eq`,
  `bench1DObsGrid`, `bench1DPatchCounts`, `bench1D_patchInfError_five_sizes_antitone`.
* `main.tex` (`arXiv:2308.14188v1`), Section 6.2 (lines 370–415):
  `\varepsilon = 1/8`, permeability `2 + \sin(2\pi x_1/\varepsilon)\cos(2\pi x_2/\varepsilon)`,
  NH-PINN surrogate, `1\times 1` to `9\times 9` patches, `N_{\mathrm{obs}}` refinement (`9` to
  `49`), and noisy B-DON (`\sigma = 0.005`, `M = 100`, `100\times 100` mesh) ->
  `bench2DSingleFastEpsilon`, `bench2DSingleFastKappa`, `bench2D_nhpinn_loss_zero_iff`,
  `bench2D_patchInfError_five_sizes_antitone`, `bench2D_obsSubset_likelihood_and_loss`,
  `bench2D_bdon_noisy_posterior_and_ensemble`.

## Formalization Notes

* **Erratum 3 (`main.tex` Section 6.1, lines 335 & 338, `arXiv:2308.14188v1`)**: Substituting
  line 338 (`a(x) = 0.5\sin(2\pi x/\varepsilon) + 0.8`) into `a(x/\varepsilon)` on line 335
  produces the double-scaled `0.5\sin(2\pi x/\varepsilon^2) + 0.8` (`bench1DLiteralPermeability`)
  of period `\varepsilon^2 = 1/256` at `\varepsilon = 1/16`, whereas the unit-cell profile
  `a_{\mathrm{unit}}(x/\varepsilon)` (`bench1DPermeability`) has minimal positive period `1/16`
  (`bench1D_double_vs_single_scale_ne`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_14188

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### Shared Cube-Frontier and Derivative Helpers -/

section Helpers

private def cubeOneHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun x := x.ofLp 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by ext i; fin_cases i; simp
  right_inv t := by simp
  continuous_toFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)

private def cubeTwoHomeomorph : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun x := (x.ofLp 0, x.ofLp 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd])

lemma mem_unitCube_one_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitCube 1 ↔ x.ofLp 0 ∈ Icc (0 : ℝ) 1 := by
  rw [mem_unitCube_iff]; exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

lemma mem_unitCube_two_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitCube 2 ↔ x.ofLp 0 ∈ Icc (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Icc (0 : ℝ) 1 := by
  rw [mem_unitCube_iff]; exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

lemma interior_unitCube_one :
    interior (unitCube 1) = {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Ioo (0 : ℝ) 1} := by
  have hpre : unitCube 1 = cubeOneHomeomorph ⁻¹' Icc (0 : ℝ) 1 := by
    ext x; exact mem_unitCube_one_iff
  rw [hpre, ← cubeOneHomeomorph.preimage_interior, interior_Icc]; rfl

lemma frontier_unitCube_one :
    frontier (unitCube 1) = {x ∈ unitCube 1 | x.ofLp 0 = 0 ∨ x.ofLp 0 = 1} := by
  have hpre : unitCube 1 = cubeOneHomeomorph ⁻¹' Icc (0 : ℝ) 1 := by
    ext x; exact mem_unitCube_one_iff
  have hclosed : IsClosed (unitCube 1) := by
    rw [hpre]; exact isClosed_Icc.preimage cubeOneHomeomorph.continuous
  rw [frontier, hclosed.closure_eq, interior_unitCube_one]; ext x
  simp only [Set.mem_sdiff, mem_unitCube_one_iff, Set.mem_Icc, Set.mem_Ioo, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hbd⟩ ↦ ⟨hx, fun ⟨h0, h1⟩ ↦ ?_⟩⟩
  · by_contra hne; push Not at hne
    exact hnot ⟨lt_of_le_of_ne hx.1 hne.1.symm, lt_of_le_of_ne hx.2 hne.2⟩
  · rcases hbd with h | h <;> linarith

lemma interior_unitCube_two :
    interior (unitCube 2) =
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ Ioo (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Ioo (0 : ℝ) 1} := by
  have hpre : unitCube 2 = cubeTwoHomeomorph ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext x; exact mem_unitCube_two_iff
  rw [hpre, ← cubeTwoHomeomorph.preimage_interior, interior_prod_eq, interior_Icc]; rfl

lemma frontier_unitCube_two :
    frontier (unitCube 2) =
      {x ∈ unitCube 2 | x.ofLp 0 = 0 ∨ x.ofLp 0 = 1 ∨ x.ofLp 1 = 0 ∨ x.ofLp 1 = 1} := by
  have hpre : unitCube 2 = cubeTwoHomeomorph ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext x; exact mem_unitCube_two_iff
  have hclosed : IsClosed (unitCube 2) := by
    rw [hpre]; exact (isClosed_Icc.prod isClosed_Icc).preimage cubeTwoHomeomorph.continuous
  rw [frontier, hclosed.closure_eq, interior_unitCube_two]; ext x
  simp only [Set.mem_sdiff, mem_unitCube_two_iff, Set.mem_Icc, Set.mem_Ioo, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hbd⟩ ↦ ⟨hx, fun ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩ ↦ ?_⟩⟩
  · by_contra hne; push Not at hne
    exact hnot ⟨⟨lt_of_le_of_ne hx.1.1 hne.1.symm, lt_of_le_of_ne hx.1.2 hne.2.1⟩,
      ⟨lt_of_le_of_ne hx.2.1 hne.2.2.1.symm, lt_of_le_of_ne hx.2.2 hne.2.2.2⟩⟩
  · rcases hbd with h | h | h | h <;> linarith

lemma abs_mul_le_one_of_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  calc |x| * |y| ≤ 1 * 1 := mul_le_mul hx hy (abs_nonneg y) zero_le_one
    _ = 1 := one_mul 1

lemma coordPartial_eq_deriv_slice {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordPartial u j x = deriv (fun t : ℝ ↦ u (x + EuclideanSpace.single j t)) 0 := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))
  have hL : (fun t : ℝ ↦ u (x + EuclideanSpace.single j t)) = fun t ↦ u (x + L t) := by
    ext t; congr 1; ext i; simp [L, EuclideanSpace.single, PiLp.single_apply]
  have hs : HasDerivAt (fun t : ℝ ↦ x + L t) (L 1) 0 :=
    ((hasDerivAt_const (0 : ℝ) x).add L.hasDerivAt).congr_deriv (zero_add _)
  have hc : HasDerivAt (fun t : ℝ ↦ u (x + L t)) (fderiv ℝ u (x + L 0) (L 1)) 0 :=
    (hu (x + L 0)).hasFDerivAt.comp_hasDerivAt 0 hs
  rw [hL, hc.deriv, coordPartial_apply]; simp [L]

private lemma periodic_sin_affine_iff {a b T p : ℝ} (hb : b ≠ 0) (hT : 0 < T) :
    Function.Periodic (fun x : ℝ ↦ a + b * Real.sin (2 * Real.pi * x / T)) p ↔
      ∃ k : ℤ, p = k * T := by
  constructor
  · intro hp
    have h0 := hp 0; have hq := hp (T / 4); dsimp only at h0 hq
    simp only [zero_add, mul_zero, zero_div, Real.sin_zero, add_right_inj, mul_eq_zero, hb,
      false_or] at h0
    rw [show 2 * Real.pi * (T / 4 + p) / T = 2 * Real.pi * p / T + Real.pi / 2 by
        field_simp [hT.ne']; ring,
      show 2 * Real.pi * (T / 4) / T = Real.pi / 2 by field_simp [hT.ne']; ring,
      Real.sin_add_pi_div_two, Real.sin_pi_div_two] at hq
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (2 * Real.pi * p / T)).mp
      (mul_left_cancel₀ hb (by linarith))
    refine ⟨k, mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_⟩
    calc 2 * Real.pi * p = (2 * Real.pi * p / T) * T := by field_simp [hT.ne']
      _ = ((k : ℝ) * (2 * Real.pi)) * T := by rw [← hk]
      _ = 2 * Real.pi * (k * T) := by ring
  · rintro ⟨k, rfl⟩ x; dsimp only
    rw [show 2 * Real.pi * (x + (k : ℝ) * T) / T =
      2 * Real.pi * x / T + (k : ℤ) * (2 * Real.pi) by field_simp [hT.ne']]
    rw [Real.sin_add_int_mul_two_pi]

end Helpers

/-! ### Part 1: Section 6.1 — 1D Elliptic Benchmark, Homogenization, and Erratum 3 -/

section Benchmark1D

/-- Scale parameter `\varepsilon = 1/16` in the 1D elliptic benchmark. -/
def bench1DEpsilon : ℝ := 1 / 16
theorem bench1DEpsilon_pos : 0 < bench1DEpsilon := by norm_num [bench1DEpsilon]
theorem bench1DEpsilon_ne_zero : bench1DEpsilon ≠ 0 := bench1DEpsilon_pos.ne'

/-- Unit-cell `1`-periodic permeability `a_{\mathrm{unit}}(y) = 0.5\sin(2\pi y) + 0.8`. -/
def bench1DUnitPermeability (y : ℝ) : ℝ := 0.5 * Real.sin (2 * Real.pi * y) + 0.8
/-- Single-scale oscillatory permeability `a(x/\varepsilon) = a_{\mathrm{unit}}(x/\varepsilon)`. -/
def bench1DPermeability (ε x : ℝ) : ℝ := bench1DUnitPermeability (x / ε)
/-- Double-scaled oscillatory permeability `0.5\sin(2\pi x/\varepsilon^2) + 0.8` obtained by
composing `bench1DPermeability ε` with `x \mapsto x / \varepsilon`. -/
def bench1DLiteralPermeability (ε x : ℝ) : ℝ := bench1DPermeability ε (x / ε)
/-- Constant forcing `f(x) = 0.5` in the 1D elliptic benchmark. -/
def bench1DForcing (_x : ℝ) : ℝ := 0.5
/-- Exact closed-form 1D homogenized effective permeability `\bar{a} = \sqrt{39}/10`. -/
def bench1DHomogCoeff : ℝ := Real.sqrt (39 / 100)

theorem bench1DUnitPermeability_def (y : ℝ) :
    bench1DUnitPermeability y = 0.5 * Real.sin (2 * Real.pi * y) + 0.8 := rfl
theorem bench1DPermeability_def (ε x : ℝ) :
    bench1DPermeability ε x = 0.5 * Real.sin (2 * Real.pi * (x / ε)) + 0.8 := rfl
theorem bench1DLiteralPermeability_def (ε x : ℝ) :
    bench1DLiteralPermeability ε x = 0.5 * Real.sin (2 * Real.pi * (x / ε ^ 2)) + 0.8 := by
  simp [bench1DLiteralPermeability, bench1DPermeability, bench1DUnitPermeability, div_div, sq]
theorem bench1DHomogCoeff_eq : bench1DHomogCoeff = Real.sqrt 39 / 10 := by
  rw [bench1DHomogCoeff, Real.sqrt_div (by norm_num),
    show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
theorem bench1DHomogCoeff_sq : bench1DHomogCoeff ^ 2 = 39 / 100 := Real.sq_sqrt (by norm_num)
theorem bench1DHomogCoeff_pos : 0 < bench1DHomogCoeff := by
  rw [bench1DHomogCoeff, Real.sqrt_pos]; norm_num

/-- Sharp uniform ellipticity and upper bound `0.3 \le a_{\mathrm{unit}}(y) \le 1.3`. -/
theorem bench1DUnitPermeability_bounds (y : ℝ) :
    0.3 ≤ bench1DUnitPermeability y ∧ bench1DUnitPermeability y ≤ 1.3 := by
  have hs1 := Real.neg_one_le_sin (2 * Real.pi * y)
  have hs2 := Real.sin_le_one (2 * Real.pi * y)
  rw [bench1DUnitPermeability_def]; constructor <;> linarith

theorem bench1DUnitPermeability_pos (y : ℝ) : 0 < bench1DUnitPermeability y := by
  linarith [(bench1DUnitPermeability_bounds y).1]
theorem bench1DPermeability_bounds (ε x : ℝ) :
    0.3 ≤ bench1DPermeability ε x ∧ bench1DPermeability ε x ≤ 1.3 :=
  bench1DUnitPermeability_bounds (x / ε)
theorem bench1DPermeability_pos (ε x : ℝ) : 0 < bench1DPermeability ε x :=
  bench1DUnitPermeability_pos (x / ε)
theorem contDiff_bench1DUnitPermeability : ContDiff ℝ ⊤ bench1DUnitPermeability :=
  (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add contDiff_const
theorem contDiff_bench1DPermeability (ε : ℝ) : ContDiff ℝ ⊤ (bench1DPermeability ε) :=
  contDiff_bench1DUnitPermeability.comp (contDiff_id.div_const ε)
theorem periodic_bench1DUnitPermeability : Function.Periodic bench1DUnitPermeability 1 := fun y ↦ by
  simp only [bench1DUnitPermeability, mul_add, mul_one, Real.sin_add_two_pi]

theorem periodic_bench1DPermeability_iff {ε p : ℝ} (hε : 0 < ε) :
    Function.Periodic (bench1DPermeability ε) p ↔ ∃ k : ℤ, p = k * ε := by
  rw [show bench1DPermeability ε = fun x ↦ 0.8 + 0.5 * Real.sin (2 * Real.pi * x / ε) from
    funext fun x ↦ by simp [bench1DPermeability, bench1DUnitPermeability, mul_div_assoc]; ring]
  exact periodic_sin_affine_iff (by norm_num) hε

theorem periodic_bench1DLiteralPermeability_iff {ε p : ℝ} (hε : 0 < ε) :
    Function.Periodic (bench1DLiteralPermeability ε) p ↔ ∃ k : ℤ, p = k * ε ^ 2 := by
  rw [show bench1DLiteralPermeability ε = fun x ↦ 0.8 + 0.5 * Real.sin (2 * Real.pi * x / ε ^ 2)
    from funext fun x ↦ by rw [bench1DLiteralPermeability_def]; simp [mul_div_assoc]; ring]
  exact periodic_sin_affine_iff (by norm_num) (sq_pos_of_pos hε)

/-- **Double-scaled versus single-scale permeability discrepancy**: at `\varepsilon = 1/16` and
`x = 1/1024 \in [0, 1]`, `bench1DLiteralPermeability` evaluates to `1.3 ≠ 0.5\sin(\pi/32) + 0.8`
and has period `1/256`, whereas `bench1DPermeability` has minimal positive period `1/16`. -/
theorem bench1D_double_vs_single_scale_ne :
    let x : ℝ := 1 / 1024
    x ∈ Icc (0 : ℝ) 1 ∧ bench1DLiteralPermeability bench1DEpsilon x = 1.3 ∧
      bench1DPermeability bench1DEpsilon x = 0.5 * Real.sin (Real.pi / 32) + 0.8 ∧
      bench1DLiteralPermeability bench1DEpsilon x ≠ bench1DPermeability bench1DEpsilon x ∧
      Function.Periodic (bench1DLiteralPermeability bench1DEpsilon) (1 / 256) ∧
      Function.Periodic (bench1DPermeability bench1DEpsilon) (1 / 16) ∧
      ¬ Function.Periodic (bench1DPermeability bench1DEpsilon) (1 / 256) ∧
      (∀ p : ℝ, 0 < p → Function.Periodic (bench1DPermeability bench1DEpsilon) p →
        1 / 16 ≤ p) := by
  intro x
  have hlit : bench1DLiteralPermeability bench1DEpsilon x = 1.3 := by
    rw [bench1DLiteralPermeability_def, bench1DEpsilon,
      show 2 * Real.pi * (x / (1 / 16 : ℝ) ^ 2) = Real.pi / 2 by norm_num [x]; ring,
      Real.sin_pi_div_two]; norm_num
  have hsing : bench1DPermeability bench1DEpsilon x = 0.5 * Real.sin (Real.pi / 32) + 0.8 := by
    rw [bench1DPermeability_def, bench1DEpsilon,
      show 2 * Real.pi * (x / (1 / 16 : ℝ)) = Real.pi / 32 by norm_num [x]; ring]
  have hne : bench1DLiteralPermeability bench1DEpsilon x ≠
      bench1DPermeability bench1DEpsilon x := by
    rw [hlit, hsing]
    have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl
      (by linarith [Real.pi_pos] : Real.pi / 32 < Real.pi / 2)
    rw [Real.sin_pi_div_two] at hlt; linarith
  have hmin : ∀ p : ℝ, 0 < p → Function.Periodic (bench1DPermeability bench1DEpsilon) p →
      1 / 16 ≤ p := fun p hp hper ↦ by
    obtain ⟨k, rfl⟩ := (periodic_bench1DPermeability_iff bench1DEpsilon_pos).mp hper
    have hk_pos : (0 : ℝ) < (k : ℝ) := by have hε := bench1DEpsilon_pos; nlinarith
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr (by exact_mod_cast hk_pos : (0 : ℤ) < k))
    rw [bench1DEpsilon]; linarith
  exact ⟨by norm_num [x], hlit, hsing, hne,
    (periodic_bench1DLiteralPermeability_iff bench1DEpsilon_pos).mpr
      ⟨1, by norm_num [bench1DEpsilon]⟩,
    (periodic_bench1DPermeability_iff bench1DEpsilon_pos).mpr ⟨1, by norm_num [bench1DEpsilon]⟩,
    fun h ↦ by have := hmin (1 / 256) (by norm_num) h; norm_num at this, hmin⟩

private lemma two_sub_half_cos_pos (θ : ℝ) : 0 < 0.8 - 0.5 * Real.cos θ := by
  linarith [Real.cos_le_one θ]

private lemma inv_bench1DUnitPermeability_sub_quarter (y : ℝ) :
    (bench1DUnitPermeability (y - 1 / 4))⁻¹ = (0.8 - 0.5 * Real.cos (2 * Real.pi * y))⁻¹ := by
  rw [bench1DUnitPermeability_def,
    show 2 * Real.pi * (y - 1 / 4) = 2 * Real.pi * y - Real.pi / 2 by ring,
    Real.sin_sub_pi_div_two]; ring_nf

private lemma integral_half_sub_cos_eq_arctan {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) :
    ∫ y in (0 : ℝ)..b, (0.8 - 0.5 * Real.cos (2 * Real.pi * y))⁻¹ =
      (10 / (Real.pi * Real.sqrt 39)) *
        Real.arctan (Real.sqrt (13 / 3) * Real.tan (Real.pi * b)) := by
  let k : ℝ := Real.sqrt (13 / 3); let c : ℝ := 10 / (Real.pi * Real.sqrt 39)
  let F : ℝ → ℝ := fun y ↦ c * Real.arctan (k * Real.tan (Real.pi * y))
  have hk_sq : k ^ 2 = 13 / 3 := Real.sq_sqrt (by norm_num)
  have h39 : Real.sqrt 39 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hck_pi : c * (k * Real.pi) = 10 / 3 := by
    have hsqrt_rel : Real.sqrt (13 / 3) * 3 = Real.sqrt 39 := by
      calc Real.sqrt (13 / 3) * 3 = Real.sqrt (13 / 3) * Real.sqrt (3 ^ 2) := by
            rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (13 / 3 * 3 ^ 2) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt 39 := by norm_num
    calc c * (k * Real.pi) = (10 * Real.sqrt (13 / 3)) / Real.sqrt 39 := by
          dsimp only [c, k]; field_simp [Real.pi_ne_zero, h39]
      _ = (10 * (Real.sqrt (13 / 3) * 3)) / (3 * Real.sqrt 39) := by ring
      _ = 10 / 3 := by rw [hsqrt_rel]; field_simp [h39]
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) b,
      HasDerivAt F (0.8 - 0.5 * Real.cos (2 * Real.pi * y))⁻¹ y := fun y hy ↦ by
    rw [uIcc_of_le hb0.le] at hy
    have hcos_ne : Real.cos (Real.pi * y) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hy.1],
        by nlinarith [Real.pi_pos, hy.2, hb1]⟩).ne'
    have htan : HasDerivAt (fun t : ℝ ↦ Real.tan (Real.pi * t))
        ((Real.cos (Real.pi * y) ^ 2)⁻¹ * Real.pi) y :=
      ((Real.hasDerivAt_tan hcos_ne).comp y
        (by simpa using (hasDerivAt_id y).const_mul Real.pi)).congr_deriv (by ring)
    have hF : HasDerivAt F (c * ((1 + (k * Real.tan (Real.pi * y)) ^ 2)⁻¹ *
        (k * ((Real.cos (Real.pi * y) ^ 2)⁻¹ * Real.pi)))) y := by
      simpa only [F, Function.comp_def, one_div] using
        ((Real.hasDerivAt_arctan _).comp y (htan.const_mul k)).const_mul c
    refine hF.congr_deriv ?_
    have h2pi : Real.cos (2 * Real.pi * y) =
        Real.cos (Real.pi * y) ^ 2 - Real.sin (Real.pi * y) ^ 2 := by
      rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul']
    have hcomb : Real.cos (Real.pi * y) ^ 2 + 13 / 3 * Real.sin (Real.pi * y) ^ 2 =
        (10 / 3 : ℝ) * (0.8 - 0.5 * Real.cos (2 * Real.pi * y)) := by
      rw [h2pi]; linear_combination (8 / 3 : ℝ) * Real.cos_sq_add_sin_sq (Real.pi * y)
    have hden_pos : (0.8 : ℝ) - 0.5 * Real.cos (2 * Real.pi * y) ≠ 0 :=
      (two_sub_half_cos_pos _).ne'
    have hquad_pos : Real.cos (Real.pi * y) ^ 2 + 13 / 3 * Real.sin (Real.pi * y) ^ 2 ≠ 0 := by
      rw [hcomb]; exact mul_ne_zero (by norm_num) hden_pos
    rw [show 1 + (k * Real.tan (Real.pi * y)) ^ 2 =
        (Real.cos (Real.pi * y) ^ 2 + 13 / 3 * Real.sin (Real.pi * y) ^ 2) /
          Real.cos (Real.pi * y) ^ 2 by
      rw [Real.tan_eq_sin_div_cos, mul_pow, hk_sq, div_pow]; field_simp [hcos_ne]]
    calc c * (((Real.cos (Real.pi * y) ^ 2 + 13 / 3 * Real.sin (Real.pi * y) ^ 2) /
          Real.cos (Real.pi * y) ^ 2)⁻¹ * (k * ((Real.cos (Real.pi * y) ^ 2)⁻¹ * Real.pi)))
        = c * (k * Real.pi) /
            (Real.cos (Real.pi * y) ^ 2 + 13 / 3 * Real.sin (Real.pi * y) ^ 2) := by
          field_simp [hcos_ne, hquad_pos]
      _ = (0.8 - 0.5 * Real.cos (2 * Real.pi * y))⁻¹ := by
          rw [hck_pi, hcomb]; field_simp [hden_pos]
  have hcont : Continuous fun y : ℝ ↦ (0.8 - 0.5 * Real.cos (2 * Real.pi * y))⁻¹ :=
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).inv₀
      fun _ ↦ (two_sub_half_cos_pos _).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 b)]
  simp [F, c, k, Real.tan_zero, Real.arctan_zero]

private lemma integral_half_sub_cos_eq :
    ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (0.8 - 0.5 * Real.cos (2 * Real.pi * y))⁻¹ = 5 / Real.sqrt 39 := by
  let h : ℝ → ℝ := fun y ↦ (0.8 - 0.5 * Real.cos (2 * Real.pi * y))⁻¹
  have hcont : Continuous h :=
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).inv₀
      fun _ ↦ (two_sub_half_cos_pos _).ne'
  have ht_left : Tendsto (fun b : ℝ ↦ ∫ y in (0 : ℝ)..b, h y) (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (∫ y in (0 : ℝ)..(1 / 2 : ℝ), h y)) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b)
      0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have harg_lim : Tendsto (fun b : ℝ ↦ Real.pi * b) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (Real.pi / 2)) :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by simp [div_eq_mul_inv])
  have hsin_lim : Tendsto (fun b : ℝ ↦ Real.sin (Real.pi * b)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, Real.sin_pi_div_two] using
      (Real.continuous_sin.tendsto (Real.pi / 2)).comp harg_lim
  have hcos_lim : Tendsto (fun b : ℝ ↦ Real.cos (Real.pi * b)) (𝓝[<] (1 / 2 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [Function.comp_def, Real.cos_pi_div_two] using
          (Real.continuous_cos.tendsto (Real.pi / 2)).comp harg_lim,
       by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with b hb
          exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hb.1],
            by nlinarith [Real.pi_pos, hb.2]⟩⟩
  have htan_lim : Tendsto (fun b : ℝ ↦ Real.tan (Real.pi * b)) (𝓝[<] (1 / 2 : ℝ)) atTop := by
    rw [show (fun b : ℝ ↦ Real.tan (Real.pi * b)) =
        fun b ↦ Real.sin (Real.pi * b) * (Real.cos (Real.pi * b))⁻¹ from
      funext fun b ↦ by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]]
    exact hsin_lim.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hcos_lim)
  have harc_lim : Tendsto (fun b : ℝ ↦ (10 / (Real.pi * Real.sqrt 39)) *
      Real.arctan (Real.sqrt (13 / 3) * Real.tan (Real.pi * b)))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (5 / Real.sqrt 39)) := by
    have h2 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (htan_lim.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 13 / 3)))).const_mul
      (10 / (Real.pi * Real.sqrt 39))
    rwa [show (10 / (Real.pi * Real.sqrt 39)) * (Real.pi / 2) = 5 / Real.sqrt 39 by
      field_simp [Real.pi_ne_zero]; ring] at h2
  have hev : (fun b : ℝ ↦ ∫ y in (0 : ℝ)..b, h y) =ᶠ[𝓝[<] (1 / 2 : ℝ)] fun b : ℝ ↦
      (10 / (Real.pi * Real.sqrt 39)) *
        Real.arctan (Real.sqrt (13 / 3) * Real.tan (Real.pi * b)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with b hb
    exact integral_half_sub_cos_eq_arctan hb.1 hb.2
  exact tendsto_nhds_unique (ht_left.congr' hev) harc_lim

/-- **Exact closed-form 1D unit-cell harmonic integral**:
`\int_0^1 (0.5\sin(2\pi y) + 0.8)^{-1}\,dy = 10/\sqrt{39}`. -/
theorem integral_inv_bench1DUnitPermeability :
    ∫ y in (0 : ℝ)..1, (bench1DUnitPermeability y)⁻¹ = 10 / Real.sqrt 39 := by
  let g : ℝ → ℝ := fun y ↦ (bench1DUnitPermeability y)⁻¹
  let h : ℝ → ℝ := fun y ↦ (0.8 - 0.5 * Real.cos (2 * Real.pi * y))⁻¹
  have hg_per : Function.Periodic g 1 := fun y ↦ by
    simp only [g, periodic_bench1DUnitPermeability y]
  have hshift : ∫ y in (0 : ℝ)..1, g y = ∫ y in (0 : ℝ)..1, h y := by
    have h1 := intervalIntegral.integral_comp_sub_right g (1 / 4) (a := (0 : ℝ)) (b := 1)
    have h2 := hg_per.intervalIntegral_add_eq (-1 / 4) 0
    rw [show (fun y : ℝ ↦ g (y - 1 / 4)) = h from funext inv_bench1DUnitPermeability_sub_quarter]
      at h1
    norm_num at h1 h2; linarith
  have hcont_h : Continuous h :=
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).inv₀
      fun _ ↦ (two_sub_half_cos_pos _).ne'
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_h.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hcont_h.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
  have hsym : ∫ y in (1 / 2 : ℝ)..1, h y = ∫ y in (0 : ℝ)..(1 / 2 : ℝ), h y := by
    have h1 := intervalIntegral.integral_comp_sub_left h 1 (a := (0 : ℝ)) (b := 1 / 2)
    rw [show (fun y : ℝ ↦ h (1 - y)) = h from funext fun y ↦ by
      simp only [h, show 2 * Real.pi * (1 - y) = 2 * Real.pi - 2 * Real.pi * y by ring,
        Real.cos_two_pi_sub]] at h1
    norm_num at h1; exact h1.symm
  change ∫ y in (0 : ℝ)..1, g y = 10 / Real.sqrt 39
  rw [hshift, hsplit, hsym, integral_half_sub_cos_eq]; ring

/-- Mean arithmetic permeability `\int_0^1 (0.5\sin(2\pi y) + 0.8)\,dy = 0.8`. -/
theorem integral_bench1DUnitPermeability :
    ∫ y in (0 : ℝ)..1, bench1DUnitPermeability y = 0.8 := by
  have hprim : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(4 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * t) + 0.8 * t)
        (bench1DUnitPermeability y) y := fun y _ ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
    refine (((Real.hasDerivAt_cos (2 * Real.pi * y)).comp y harg).const_mul
      (-(4 * Real.pi)⁻¹) |>.add ((hasDerivAt_id y).const_mul (0.8 : ℝ))).congr_deriv ?_
    rw [bench1DUnitPermeability_def]; field_simp [Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (contDiff_bench1DUnitPermeability.continuous.intervalIntegrable 0 1)]
  simp [Real.cos_two_pi]

theorem complianceAverage_bench1DUnitPermeability :
    TauCeti.PDE.complianceAverageInterval bench1DUnitPermeability 0 1 = 0.8 := by
  rw [TauCeti.PDE.complianceAverageInterval_def, integral_bench1DUnitPermeability]; norm_num

theorem harmonicAverage_bench1DUnitPermeability :
    TauCeti.PDE.harmonicAverageInterval bench1DUnitPermeability 0 1 = bench1DHomogCoeff := by
  rw [TauCeti.PDE.harmonicAverageInterval_eq_div, integral_inv_bench1DUnitPermeability,
    bench1DHomogCoeff_eq]; norm_num [div_div]

/-- Strict harmonic–arithmetic mean gap on `[0, 1]`: `\bar{a} = \sqrt{39}/10 < 0.8`. -/
theorem harmonicAverage_lt_complianceAverage_bench1D :
    TauCeti.PDE.harmonicAverageInterval bench1DUnitPermeability 0 1 <
      TauCeti.PDE.complianceAverageInterval bench1DUnitPermeability 0 1 := by
  rw [harmonicAverage_bench1DUnitPermeability, complianceAverage_bench1DUnitPermeability]
  have hsq : bench1DHomogCoeff ^ 2 < (0.8 : ℝ) ^ 2 := by rw [bench1DHomogCoeff_sq]; norm_num
  nlinarith [bench1DHomogCoeff_pos]

/-- Exact 1D homogenized solution `u_0(x) = \frac{0.5}{2\bar{a}} x (1 - x)`. -/
def bench1DHomogenizedSol (x : ℝ) : ℝ := (0.5 / (2 * bench1DHomogCoeff)) * x * (1 - x)
theorem bench1DHomogenizedSol_def (x : ℝ) :
    bench1DHomogenizedSol x = (0.5 / (2 * bench1DHomogCoeff)) * x * (1 - x) := rfl
@[simp] theorem bench1DHomogenizedSol_zero : bench1DHomogenizedSol 0 = 0 := by
  simp [bench1DHomogenizedSol]
@[simp] theorem bench1DHomogenizedSol_one : bench1DHomogenizedSol 1 = 0 := by
  simp [bench1DHomogenizedSol]
theorem contDiff_bench1DHomogenizedSol : ContDiff ℝ ⊤ bench1DHomogenizedSol :=
  (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)

private lemma hasDerivAt_bench1DHomogenizedSol (x : ℝ) :
    HasDerivAt bench1DHomogenizedSol ((0.5 / (2 * bench1DHomogCoeff)) * (1 - 2 * x)) x := by
  rw [show bench1DHomogenizedSol = fun t : ℝ ↦ (0.5 / (2 * bench1DHomogCoeff)) * (t - t ^ 2) from
    funext fun t ↦ by simp [bench1DHomogenizedSol]; ring]
  exact ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).congr_deriv (by ring))).const_mul _

/-- `bench1DHomogenizedSol` satisfies `-\bar{a} u_0''(x) = 0.5` and bridges to
`TauCeti.PDE.IsClassicalMixedEllipticSolution`. -/
theorem isClassicalMixedEllipticSolution_bench1DHomogenizedSol :
    (∀ x : ℝ, -deriv (fun t ↦ bench1DHomogCoeff * deriv bench1DHomogenizedSol t) x =
        bench1DForcing x) ∧
      TauCeti.PDE.IsClassicalMixedEllipticSolution (fun _ ↦ bench1DHomogCoeff)
        (fun x ↦ -bench1DForcing x) 0 1 0 (-0.25) bench1DHomogenizedSol := by
  have hfl : (fun t : ℝ ↦ bench1DHomogCoeff * deriv bench1DHomogenizedSol t) =
      fun t ↦ 0.25 - 0.5 * t := funext fun t ↦ by
    rw [(hasDerivAt_bench1DHomogenizedSol t).deriv]
    field_simp [bench1DHomogCoeff_pos.ne']; ring
  have hflux_eq : TauCeti.PDE.ellipticFlux (fun _ ↦ bench1DHomogCoeff)
      (fun t ↦ (0.5 / (2 * bench1DHomogCoeff)) * (1 - 2 * t)) = fun t ↦ 0.25 - 0.5 * t :=
    funext fun t ↦ by
      rw [TauCeti.PDE.ellipticFlux_def]; field_simp [bench1DHomogCoeff_pos.ne']; ring
  have hd_lin : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (0.25 : ℝ) - 0.5 * t) (-0.5) x := fun x ↦ by
    have h := (hasDerivAt_const x (0.25 : ℝ)).sub ((hasDerivAt_id x).const_mul (0.5 : ℝ))
    rw [show (fun _ : ℝ ↦ (0.25 : ℝ)) - (fun t : ℝ ↦ (0.5 : ℝ) * id t) =
      fun t : ℝ ↦ 0.25 - 0.5 * t from funext fun _ ↦ rfl] at h
    exact h.congr_deriv (by ring)
  refine ⟨fun x ↦ by rw [hfl, bench1DForcing, (hd_lin x).deriv]; norm_num,
    ⟨bench1DHomogenizedSol_zero, fun t ↦ (0.5 / (2 * bench1DHomogCoeff)) * (1 - 2 * t),
      fun x _ ↦ (hasDerivAt_bench1DHomogenizedSol x).hasDerivWithinAt,
      by rw [hflux_eq]
         exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn,
      fun x _ ↦ by rw [hflux_eq, bench1DForcing]; exact hd_lin x,
      by rw [TauCeti.PDE.ellipticFlux_def]; field_simp [bench1DHomogCoeff_pos.ne']; norm_num⟩⟩

/-- Exact Dirichlet integration constant `c_\varepsilon` ensuring `u_\varepsilon(1) = 0`. -/
def bench1DFineFluxConst (ε : ℝ) : ℝ :=
  (∫ ξ in (0 : ℝ)..1, (0.5 * ξ) / bench1DPermeability ε ξ) /
    (∫ ξ in (0 : ℝ)..1, (bench1DPermeability ε ξ)⁻¹)

/-- Exact fine-scale 1D Dirichlet solution
`u_\varepsilon(x) = \int_0^x (c_\varepsilon - 0.5\xi) / a(\xi/\varepsilon)\,d\xi`. -/
def bench1DFineSol (ε x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, (bench1DFineFluxConst ε - 0.5 * ξ) / bench1DPermeability ε ξ

@[simp] theorem bench1DFineSol_zero (ε : ℝ) : bench1DFineSol ε 0 = 0 := by simp [bench1DFineSol]

private lemma integral_inv_bench1DPermeability_pos (ε : ℝ) :
    0 < ∫ ξ in (0 : ℝ)..1, (bench1DPermeability ε ξ)⁻¹ := by
  have hcont : Continuous (fun ξ : ℝ ↦ (bench1DPermeability ε ξ)⁻¹) :=
    (contDiff_bench1DPermeability ε).continuous.inv₀ fun ξ ↦ (bench1DPermeability_pos ε ξ).ne'
  have hle : ∫ _ in (0 : ℝ)..1, (1.3 : ℝ)⁻¹ ≤ ∫ ξ in (0 : ℝ)..1, (bench1DPermeability ε ξ)⁻¹ :=
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hcont.intervalIntegrable 0 1) fun ξ _ ↦
        inv_anti₀ (bench1DPermeability_pos ε ξ) (bench1DPermeability_bounds ε ξ).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith

@[simp] theorem bench1DFineSol_one (ε : ℝ) : bench1DFineSol ε 1 = 0 := by
  have h1 : IntervalIntegrable (fun ξ ↦ bench1DFineFluxConst ε * (bench1DPermeability ε ξ)⁻¹)
      volume 0 1 := (((contDiff_bench1DPermeability ε).continuous.inv₀
        fun ξ ↦ (bench1DPermeability_pos ε ξ).ne').const_mul _).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun ξ ↦ (0.5 * ξ) / bench1DPermeability ε ξ) volume 0 1 :=
    ((continuous_const.mul continuous_id).div (contDiff_bench1DPermeability ε).continuous
      fun ξ ↦ (bench1DPermeability_pos ε ξ).ne').intervalIntegrable 0 1
  have hfun : (fun ξ ↦ (bench1DFineFluxConst ε - 0.5 * ξ) / bench1DPermeability ε ξ) =
      fun ξ ↦ bench1DFineFluxConst ε * (bench1DPermeability ε ξ)⁻¹ -
        (0.5 * ξ) / bench1DPermeability ε ξ := funext fun ξ ↦ by ring
  rw [bench1DFineSol, hfun, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, bench1DFineFluxConst,
    div_mul_cancel₀ _ (integral_inv_bench1DPermeability_pos ε).ne', sub_self]

theorem contDiff_bench1DFineSol (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bench1DFineSol ε) := by
  let g : ℝ → ℝ := fun ξ ↦ (bench1DFineFluxConst ε - 0.5 * ξ) / bench1DPermeability ε ξ
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).div
      ((contDiff_bench1DPermeability ε).of_le (mod_cast le_top))
      fun ξ ↦ (bench1DPermeability_pos ε ξ).ne'
  have hderiv : ∀ x : ℝ, HasDerivAt (bench1DFineSol ε) (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg_smooth.continuous.intervalIntegrable 0 x)
      (hg_smooth.continuous.stronglyMeasurableAtFilter _ _) hg_smooth.continuous.continuousAt
  refine contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
  rwa [show deriv (bench1DFineSol ε) = g from funext fun x ↦ (hderiv x).deriv]

/-- Classical ODE, `TauCeti.PDE.IsClassicalMixedEllipticSolution`, and
`IsMultiscaleEllipticDirichletSol` satisfaction for `bench1DFineSol ε` (`ε ≠ 0`). -/
theorem isMultiscaleEllipticDirichletSol_bench1DFineSol {ε : ℝ} (_hε : ε ≠ 0) :
    (∀ x : ℝ, -deriv (fun t ↦ bench1DPermeability ε t * deriv (bench1DFineSol ε) t) x =
        bench1DForcing x) ∧
      TauCeti.PDE.IsClassicalMixedEllipticSolution (bench1DPermeability ε)
        (fun x ↦ -bench1DForcing x) 0 1 0 (bench1DFineFluxConst ε - 0.5) (bench1DFineSol ε) ∧
      IsMultiscaleEllipticDirichletSol (unitCube 1)
        (Matrix.of fun _ _ y ↦ bench1DUnitPermeability (y.ofLp 0)) ε
        (fun z ↦ bench1DForcing (z.ofLp 0)) (fun z ↦ bench1DFineSol ε (z.ofLp 0)) := by
  let g : ℝ → ℝ := fun ξ ↦ (bench1DFineFluxConst ε - 0.5 * ξ) / bench1DPermeability ε ξ
  have hg_cont : Continuous g :=
    (continuous_const.sub (continuous_const.mul continuous_id)).div
      (contDiff_bench1DPermeability ε).continuous fun ξ ↦ (bench1DPermeability_pos ε ξ).ne'
  have hderiv : ∀ x : ℝ, HasDerivAt (bench1DFineSol ε) (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hflux_eq : (fun t : ℝ ↦ bench1DPermeability ε t * deriv (bench1DFineSol ε) t) =
      fun t ↦ bench1DFineFluxConst ε - 0.5 * t := funext fun t ↦ by
    rw [(hderiv t).deriv]; exact mul_div_cancel₀ _ (bench1DPermeability_pos ε t).ne'
  have hd_lin : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ bench1DFineFluxConst ε - 0.5 * t) (-0.5) x :=
    fun x ↦ by
      have h := (hasDerivAt_const x (bench1DFineFluxConst ε)).sub
        ((hasDerivAt_id x).const_mul (0.5 : ℝ))
      rw [show (fun _ : ℝ ↦ bench1DFineFluxConst ε) - (fun t : ℝ ↦ (0.5 : ℝ) * id t) =
        fun t : ℝ ↦ bench1DFineFluxConst ε - 0.5 * t from funext fun _ ↦ rfl] at h
      exact h.congr_deriv (by ring)
  have hode : ∀ x : ℝ, -deriv (fun t ↦ bench1DPermeability ε t * deriv (bench1DFineSol ε) t) x =
      bench1DForcing x := fun x ↦ by rw [hflux_eq, bench1DForcing, (hd_lin x).deriv]; norm_num
  have hfe : TauCeti.PDE.ellipticFlux (bench1DPermeability ε) g =
      fun t ↦ bench1DFineFluxConst ε - 0.5 * t := funext fun t ↦ by
    rw [TauCeti.PDE.ellipticFlux_def]; exact mul_div_cancel₀ _ (bench1DPermeability_pos ε t).ne'
  refine ⟨hode, ⟨bench1DFineSol_zero ε, g, fun x _ ↦ (hderiv x).hasDerivWithinAt,
    by rw [hfe]; exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn,
    fun x _ ↦ by rw [hfe, bench1DForcing]; exact hd_lin x,
    by rw [TauCeti.PDE.ellipticFlux_def]; dsimp only [g]
       rw [mul_div_cancel₀ _ (bench1DPermeability_pos ε 1).ne', mul_one]⟩,
    (isMultiscaleEllipticDirichletSol_iff _ _ _ _ _).mpr ⟨fun z _ ↦ ?_, fun z hz ↦ ?_⟩⟩
  · rw [multiscaleEllipticOp_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    let aMat : Matrix (Fin 1) (Fin 1) (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      Matrix.of fun _ _ (y : EuclideanSpace ℝ (Fin 1)) ↦ bench1DUnitPermeability (y.ofLp 0)
    have hinner : (fun w : EuclideanSpace ℝ (Fin 1) ↦
        aMat 0 0 (ε⁻¹ • w) * coordPartial (fun z' ↦ bench1DFineSol ε (z'.ofLp 0)) 0 w) =
        fun w ↦ bench1DPermeability ε (w.ofLp 0) * deriv (bench1DFineSol ε) (w.ofLp 0) :=
      funext fun w ↦ by
        rw [coordPartial_fin1_comp_ofLp]; simp [aMat, bench1DPermeability, div_eq_inv_mul]
    change -coordPartial (fun w ↦ aMat 0 0 (ε⁻¹ • w) *
      coordPartial (fun z' ↦ bench1DFineSol ε (z'.ofLp 0)) 0 w) 0 z = bench1DForcing (z.ofLp 0)
    rw [hinner]
    exact (coordPartial_fin1_comp_ofLp
      (fun t ↦ bench1DPermeability ε t * deriv (bench1DFineSol ε) t) z ▸ hode (z.ofLp 0))
  · rw [frontier_unitCube_one] at hz; rcases hz.2 with h0 | h1
    · rw [h0, bench1DFineSol_zero]
    · rw [h1, bench1DFineSol_one]

/-- Antiderivative of `\bar{a} / a_{\mathrm{unit}}(s) - 1` used to build `\chi_{1\mathrm{D}}`. -/
def bench1DCorrectorPrim (y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, (bench1DHomogCoeff / bench1DUnitPermeability s - 1)
/-- Exact zero-mean periodic 1D cell corrector `y \mapsto \chi_{1\mathrm{D}}(y)`. -/
def bench1DCorrectorScalar (y : ℝ) : ℝ :=
  bench1DCorrectorPrim y - ∫ t in (0 : ℝ)..1, bench1DCorrectorPrim t
/-- Vector-lifted 1D periodic cell corrector on `EuclideanSpace ℝ (Fin 1)`. -/
def bench1DCorrector (_j : Fin 1) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  bench1DCorrectorScalar (y.ofLp 0)

private lemma cont_integrand_bench1DCorrector :
    Continuous (fun s : ℝ ↦ bench1DHomogCoeff / bench1DUnitPermeability s - 1) :=
  (continuous_const.div contDiff_bench1DUnitPermeability.continuous
    fun s ↦ (bench1DUnitPermeability_pos s).ne').sub continuous_const

private lemma hasDerivAt_bench1DCorrectorScalar (y : ℝ) :
    HasDerivAt bench1DCorrectorScalar (bench1DHomogCoeff / bench1DUnitPermeability y - 1) y := by
  have hp := intervalIntegral.integral_hasDerivAt_right
    (cont_integrand_bench1DCorrector.intervalIntegrable 0 y)
    (cont_integrand_bench1DCorrector.stronglyMeasurableAtFilter _ _)
    cont_integrand_bench1DCorrector.continuousAt
  have h := hp.sub (hasDerivAt_const y (∫ t in (0 : ℝ)..1, bench1DCorrectorPrim t))
  have hfun : (fun u : ℝ ↦ bench1DCorrectorPrim u - ∫ t in (0 : ℝ)..1, bench1DCorrectorPrim t) =
      bench1DCorrectorScalar := funext fun _ ↦ rfl
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (sub_zero _)

private lemma contDiff_bench1DCorrectorScalar : ContDiff ℝ (⊤ : ℕ∞) bench1DCorrectorScalar := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ bench1DHomogCoeff / bench1DUnitPermeability s - 1) :=
    (contDiff_const.div (contDiff_bench1DUnitPermeability.of_le (mod_cast le_top))
      fun s ↦ (bench1DUnitPermeability_pos s).ne').sub contDiff_const
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun y ↦ (hasDerivAt_bench1DCorrectorScalar y).differentiableAt, ?_⟩
  rwa [show deriv bench1DCorrectorScalar = fun s ↦ bench1DHomogCoeff / bench1DUnitPermeability s - 1
    from funext fun y ↦ (hasDerivAt_bench1DCorrectorScalar y).deriv]

private lemma periodic_bench1DCorrectorScalar : Function.Periodic bench1DCorrectorScalar 1 := by
  let q : ℝ → ℝ := fun s ↦ bench1DHomogCoeff / bench1DUnitPermeability s - 1
  have hq_per : Function.Periodic q 1 := fun s ↦ by
    simp only [q, periodic_bench1DUnitPermeability s]
  have hq_int : ∫ s in (0 : ℝ)..1, q s = 0 := by
    have h1 : IntervalIntegrable (fun s ↦ bench1DHomogCoeff * (bench1DUnitPermeability s)⁻¹)
        volume 0 1 := ((contDiff_bench1DUnitPermeability.continuous.inv₀
          fun s ↦ (bench1DUnitPermeability_pos s).ne').const_mul _).intervalIntegrable 0 1
    have hq_eq : q = fun s ↦ bench1DHomogCoeff * (bench1DUnitPermeability s)⁻¹ - 1 :=
      funext fun s ↦ by simp only [q, div_eq_mul_inv]
    rw [hq_eq, intervalIntegral.integral_sub h1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_inv_bench1DUnitPermeability,
      intervalIntegral.integral_const, bench1DHomogCoeff_eq, smul_eq_mul, sub_zero, mul_one]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 39)).ne']; norm_num
  intro y
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (cont_integrand_bench1DCorrector.intervalIntegrable (μ := volume) 0 y)
    (cont_integrand_bench1DCorrector.intervalIntegrable (μ := volume) y (y + 1))
  have hper_int := hq_per.intervalIntegral_add_eq y 0
  rw [zero_add, hq_int] at hper_int
  change bench1DCorrectorPrim (y + 1) - ∫ t in (0 : ℝ)..1, bench1DCorrectorPrim t =
    bench1DCorrectorPrim y - ∫ t in (0 : ℝ)..1, bench1DCorrectorPrim t
  simp only [bench1DCorrectorPrim] at hadd hper_int ⊢; linarith

private lemma integral_bench1DCorrectorScalar_eq_zero :
    ∫ y in (0 : ℝ)..1, bench1DCorrectorScalar y = 0 := by
  have hc_prim : Continuous bench1DCorrectorPrim :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ cont_integrand_bench1DCorrector.intervalIntegrable a b) 0
  have hfun : bench1DCorrectorScalar =
      fun y ↦ bench1DCorrectorPrim y - ∫ t in (0 : ℝ)..1, bench1DCorrectorPrim t := rfl
  rw [hfun, intervalIntegral.integral_sub (hc_prim.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]; ring

/-- `bench1DCorrector` is a genuine non-constant periodic zero-mean unit-cell corrector
(`IsPeriodicCellCorrector`) for `bench1DUnitPermeability`. -/
theorem isPeriodicCellCorrector_bench1D :
    IsPeriodicCellCorrector
      (Matrix.of fun _ _ (y : EuclideanSpace ℝ (Fin 1)) ↦ bench1DUnitPermeability (y.ofLp 0))
      bench1DCorrector ∧
      deriv bench1DCorrectorScalar 0 ≠ 0 := by
  let aMat : Matrix (Fin 1) (Fin 1) (EuclideanSpace ℝ (Fin 1) → ℝ) :=
    Matrix.of fun _ _ y ↦ bench1DUnitPermeability (y.ofLp 0)
  have hP0_contDiff : ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j; fin_cases j
    exact (contDiff_bench1DCorrectorScalar.comp hP0_contDiff).of_le (by norm_cast)
  · intro j; fin_cases j; dsimp; rw [isUnitCellPeriodic_iff]; intro y k
    simp only [bench1DCorrector, PiLp.add_apply]
    simpa [mul_one] using (periodic_bench1DCorrectorScalar.zsmul (k 0)) (y.ofLp 0)
  · intro j; fin_cases j; dsimp; rw [hasZeroUnitCellMean_iff]
    let S : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 ↦ Icc (0 : ℝ) 1
    have hpre : (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' S = unitCell 1 := by
      ext y; simp [S, mem_unitCell_iff, Pi.le_def, Fin.forall_fin_one]
    have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 1 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 1)
    have hcont : Continuous (bench1DCorrector 0) :=
      contDiff_bench1DCorrectorScalar.continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    have hcompact : IsCompact (unitCell 1) := by
      rw [show unitCell 1 = unitCube 1 from by ext y; simp [mem_unitCell_iff, mem_unitCube_iff]]
      exact isCompact_unitCube 1
    refine ⟨hcont.continuousOn.integrableOn_compact hcompact, ?_⟩
    let μI : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    have _ : IsProbabilityMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
    have htrans : ∫ y in unitCell 1, bench1DCorrector 0 y =
        ∫ z in S, bench1DCorrectorScalar (z 0) := by
      rw [← hpre, ← hmp.setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding]; rfl
    have hvol_pi : (volume : Measure (Fin 1 → ℝ)).restrict S = Measure.pi (fun _ ↦ μI) :=
      Measure.restrict_pi_pi (μ := fun _ : Fin 1 ↦ (volume : Measure ℝ))
        (fun _ : Fin 1 ↦ Icc (0 : ℝ) 1)
    have hIcc : ∫ t : ℝ, bench1DCorrectorScalar t ∂μI =
        ∫ t in (0 : ℝ)..1, bench1DCorrectorScalar t := by
      change ∫ t in Icc (0 : ℝ) 1, bench1DCorrectorScalar t = _
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [htrans, hvol_pi,
      MeasureTheory.integral_comp_eval (μ := fun _ : Fin 1 ↦ μI) (i := 0)
        contDiff_bench1DCorrectorScalar.continuous.aestronglyMeasurable,
      hIcc, integral_bench1DCorrectorScalar_eq_zero]
  · intro j y; fin_cases j; dsimp
    rw [cellEllipticOp_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    have hflux_eq : (fun y' : EuclideanSpace ℝ (Fin 1) ↦
        aMat 0 0 y' * coordPartial (bench1DCorrector 0) 0 y') =
        fun y' ↦ bench1DHomogCoeff - bench1DUnitPermeability (y'.ofLp 0) := funext fun y' ↦ by
      change bench1DUnitPermeability (y'.ofLp 0) *
        coordPartial (fun z ↦ bench1DCorrectorScalar (z.ofLp 0)) 0 y' = _
      rw [coordPartial_fin1_comp_ofLp, (hasDerivAt_bench1DCorrectorScalar (y'.ofLp 0)).deriv]
      field_simp [(bench1DUnitPermeability_pos (y'.ofLp 0)).ne']
    have ha_diff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦
        bench1DUnitPermeability (z.ofLp 0)) y :=
      (contDiff_bench1DUnitPermeability.differentiable (by norm_num) _).comp y
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
    change -coordPartial (fun y' ↦ aMat 0 0 y' * coordPartial (bench1DCorrector 0) 0 y') 0 y =
      coordPartial (fun z : EuclideanSpace ℝ (Fin 1) ↦ bench1DUnitPermeability (z.ofLp 0)) 0 y
    rw [hflux_eq, coordPartial_sub (differentiableAt_const _) ha_diff, coordPartial_const,
      zero_sub, neg_neg]
  · rw [(hasDerivAt_bench1DCorrectorScalar 0).deriv,
      show bench1DUnitPermeability 0 = 0.8 by simp [bench1DUnitPermeability]]
    intro h0
    have heq : bench1DHomogCoeff = 0.8 := (div_eq_one_iff_eq (by norm_num)).mp (sub_eq_zero.mp h0)
    have hsq := congrArg (· ^ 2) heq; rw [bench1DHomogCoeff_sq] at hsq; norm_num at hsq

/-- Exact zero-error recovery of `downscalingOperator bench1DCorrector bench1DEpsilon` on
`bench1DHomogenizedSol` using `finiteDiffPatchDON1D` on `patchStencil1D r h` (`1 ≤ r`, `h ≠ 0`). -/
theorem patchDONEval_finiteDiffPatchDON1D_bench1D_eq {r : ℕ} (hr : 1 ≤ r) {h : ℝ} (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin 1)) :
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ bench1DHomogenizedSol (z.ofLp 0)
    patchDONEval (finiteDiffPatchDON1D r hr bench1DCorrector bench1DEpsilon h)
        (patchStencil1D r h) u₀ x =
      downscalingOperator bench1DCorrector bench1DEpsilon u₀ x :=
  patchDONEval_finiteDiffPatchDON1D_homog1D_eq hr bench1DCorrector bench1DEpsilon h hh
    0.5 bench1DHomogCoeff x

/-- Uniform `16`-node coarse observation grid `x_i = i / 15` (`i = 0, \dots, 15`) on `[0, 1]`. -/
def bench1DObsGrid (i : Fin 16) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 ((i : ℝ) / 15)

theorem bench1DObsGrid_def (i : Fin 16) :
    bench1DObsGrid i = EuclideanSpace.single 0 ((i : ℝ) / 15) := rfl

@[simp, grind =] theorem bench1DObsGrid_ofLp (i : Fin 16) :
    (bench1DObsGrid i).ofLp 0 = (i : ℝ) / 15 := by simp [bench1DObsGrid]

/-- Every node of `bench1DObsGrid` lies in `unitCube 1 = [0, 1]`. -/
theorem mem_unitCube_bench1DObsGrid : ∀ i : Fin 16, bench1DObsGrid i ∈ unitCube 1 := fun i ↦ by
  rw [mem_unitCube_one_iff, bench1DObsGrid_ofLp, mem_Icc]
  have hi : (i : ℝ) ≤ 15 := by exact_mod_cast Nat.le_pred_of_lt i.isLt
  exact ⟨by positivity, div_le_one_of_le₀ hi (by norm_num)⟩

/-- The `16` observation nodes of `bench1DObsGrid` are pairwise distinct. -/
theorem injective_bench1DObsGrid : Function.Injective bench1DObsGrid := fun i j hij ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) hij
  simp only [bench1DObsGrid_ofLp] at h0
  exact Fin.ext (Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ)))

/-- Five centered 1D patch radii `r ∈ {0, 1, 2, 3, 4}` corresponding to sensor counts
`1, 3, 5, 7, 9`. -/
def bench1DPatchRadii : Fin 5 → ℕ := ![0, 1, 2, 3, 4]

/-- Sensor counts `2r + 1 = 1, 3, 5, 7, 9` for the five centered 1D patch radii. -/
def bench1DPatchCounts : Fin 5 → ℕ := fun i ↦ 2 * bench1DPatchRadii i + 1

theorem bench1DPatchCounts_eq :
    bench1DPatchCounts 0 = 1 ∧ bench1DPatchCounts 1 = 3 ∧ bench1DPatchCounts 2 = 5 ∧
      bench1DPatchCounts 3 = 7 ∧ bench1DPatchCounts 4 = 9 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Monotone infimum empirical loss and test relative `\ell^2` error chain across the five 1D
centered patch sizes `1, 3, 5, 7, 9`. -/
theorem bench1D_patchInfError_five_sizes_antitone (K N_p M_t : ℕ) (h : ℝ)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin 1) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin 1)) (u_obs : Fin N_p → ℝ)
    (u_test : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x_test : Fin M_t → EuclideanSpace ℝ (Fin 1)) (u_ref : Fin M_t → ℝ) :
    (∀ i j : Fin 5, i ≤ j →
      patchInfEmpiricalLoss (bench1DPatchCounts j) 1 K N_p
          (patchStencil1D (bench1DPatchRadii j) h) u₀ x_obs u_obs ≤
        patchInfEmpiricalLoss (bench1DPatchCounts i) 1 K N_p
          (patchStencil1D (bench1DPatchRadii i) h) u₀ x_obs u_obs) ∧
    (∀ i j : Fin 5, i ≤ j →
      patchInfTestRelL2Error (bench1DPatchCounts j) 1 K M_t
          (patchStencil1D (bench1DPatchRadii j) h) u_test x_test u_ref ≤
        patchInfTestRelL2Error (bench1DPatchCounts i) 1 K M_t
          (patchStencil1D (bench1DPatchRadii i) h) u_test x_test u_ref) := by
  have hmono : ∀ i j : Fin 5, i ≤ j → bench1DPatchRadii i ≤ bench1DPatchRadii j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bench1DPatchRadii]
  refine ⟨fun i j hij ↦ patchInfEmpiricalLoss_antitone (patchEmbed1D (hmono i j hij))
      (patchStencil1D_comp_patchEmbed1D (hmono i j hij) h) u₀ x_obs u_obs,
    fun i j hij ↦ patchInfTestRelL2Error_antitone (patchEmbed1D (hmono i j hij))
      (patchStencil1D_comp_patchEmbed1D (hmono i j hij) h) u_test x_test u_ref⟩

end Benchmark1D

/-! ### Part 2: Section 6.2 — 2D Elliptic Equation with 1 Fast Variable -/

section Benchmark2DSingleFast

/-- Scale parameter `\varepsilon = 1/8` for the 2D single-fast-variable elliptic benchmark. -/
def bench2DSingleFastEpsilon : ℝ := 1 / 8
theorem bench2DSingleFastEpsilon_pos : 0 < bench2DSingleFastEpsilon := by
  norm_num [bench2DSingleFastEpsilon]

/-- Unit-cell periodic permeability
`\kappa_{\mathrm{unit}}(z) = 2 + \sin(2\pi z_0)\cos(2\pi z_1)`. -/
def bench2DSingleFastUnitKappa (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 + Real.sin (2 * Real.pi * z.ofLp 0) * Real.cos (2 * Real.pi * z.ofLp 1)
/-- Rescaled 2D oscillatory permeability `\kappa_{\mathrm{unit}}(\varepsilon^{-1} x)`. -/
def bench2DSingleFastKappa (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bench2DSingleFastUnitKappa (ε⁻¹ • x)
/-- Isotropic `2 \times 2` unit-cell diffusion tensor `\kappa_{\mathrm{unit}}(y) I_2`. -/
def bench2DSingleFastMatrix : Matrix (Fin 2) (Fin 2) (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Matrix.of fun i j z ↦ if i = j then bench2DSingleFastUnitKappa z else 0
/-- Benchmark spatial domain `\Omega = [0, 1]^2`. -/
def bench2DUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) := unitCube 2

theorem contDiff_bench2DSingleFastUnitKappa : ContDiff ℝ ⊤ bench2DSingleFastUnitKappa := by
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  exact contDiff_const.add ((Real.contDiff_sin.comp (contDiff_const.mul P0.contDiff)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul P1.contDiff)))

theorem isUnitCellPeriodic_bench2DSingleFastUnitKappa :
    IsUnitCellPeriodic bench2DSingleFastUnitKappa := by
  rw [isUnitCellPeriodic_iff]; intro y k
  simp only [bench2DSingleFastUnitKappa, PiLp.add_apply]
  rw [show 2 * Real.pi * (y.ofLp 0 + (k 0 : ℝ)) =
      2 * Real.pi * y.ofLp 0 + (k 0) * (2 * Real.pi) by ring,
    show 2 * Real.pi * (y.ofLp 1 + (k 1 : ℝ)) =
      2 * Real.pi * y.ofLp 1 + (k 1) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- Sharp uniform ellipticity and global range `[1, 3]` for `bench2DSingleFastUnitKappa`. -/
theorem bench2DSingleFastUnitKappa_bounds :
    (∀ z : EuclideanSpace ℝ (Fin 2),
      1 ≤ bench2DSingleFastUnitKappa z ∧ bench2DSingleFastUnitKappa z ≤ 3) ∧
      bench2DSingleFastUnitKappa (WithLp.toLp 2 ![1 / 4, 0]) = 3 ∧
      bench2DSingleFastUnitKappa (WithLp.toLp 2 ![-(1 / 4), 0]) = 1 := by
  refine ⟨fun z ↦ ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.mp (abs_mul_le_one_of_le_one
      (Real.abs_sin_le_one (2 * Real.pi * z.ofLp 0))
      (Real.abs_cos_le_one (2 * Real.pi * z.ofLp 1)))
    rw [bench2DSingleFastUnitKappa]; constructor <;> linarith
  · simp only [bench2DSingleFastUnitKappa, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      Real.cos_zero, mul_one]
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  · simp only [bench2DSingleFastUnitKappa, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      Real.cos_zero, mul_one]
    rw [show 2 * Real.pi * (-(1 / 4 : ℝ)) = -(Real.pi / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two]; norm_num

/-- Uniform coercivity and boundedness of `bench2DSingleFastMatrix` on `ℝ^2`. -/
theorem bench2DSingleFastMatrix_coercive (z ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖ξ‖ ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, bench2DSingleFastMatrix i j z * ξ.ofLp i * ξ.ofLp j ∧
      ∑ i : Fin 2, ∑ j : Fin 2, bench2DSingleFastMatrix i j z * ξ.ofLp i * ξ.ofLp j ≤
        3 * ‖ξ‖ ^ 2 := by
  have hnorm : ‖ξ‖ ^ 2 = ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hform : ∑ i : Fin 2, ∑ j : Fin 2, bench2DSingleFastMatrix i j z * ξ.ofLp i * ξ.ofLp j =
      bench2DSingleFastUnitKappa z * (ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2) := by
    simp [bench2DSingleFastMatrix, Fin.sum_univ_two]; ring
  obtain ⟨hlo, hhi⟩ := bench2DSingleFastUnitKappa_bounds.1 z
  have hsq : 0 ≤ ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hform, hnorm]; exact ⟨by nlinarith, by nlinarith⟩

/-- Divergence-form 2D elliptic operator `-\nabla \cdot (a_{\mathrm{eff}} \nabla u)`. -/
def bench2DNHPinnEllipticOp (a_eff u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -∑ i : Fin 2, coordPartial (fun z ↦ a_eff z * coordPartial u i z) i x

/-- Any `Real.tanh`-activated `NeuralNetwork.ANN` (`2 → 1`) gives a smooth surrogate whose
`NeuralNetwork.pinnLoss` vanishes iff both PDE and Dirichlet BCs hold at all collocation nodes. -/
theorem bench2D_nhpinn_loss_zero_iff (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2)
    (hout : Φ.outDim = 1) {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    [Nonempty ι_p] [Nonempty ι_b] {w_p w_b : ℝ} (hwp : 0 < w_p) (hwb : 0 < w_b)
    (a_eff f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pts_p : ι_p → EuclideanSpace ℝ (Fin 2)) (pts_b : ι_b → EuclideanSpace ℝ (Fin 2)) :
    let u_net := Φ.realizeEuclidScalar Real.tanh hin hout
    ContDiff ℝ ⊤ u_net ∧
      (NeuralNetwork.pinnLoss w_p w_b (bench2DNHPinnEllipticOp a_eff) f id (fun _ ↦ 0)
        pts_p pts_b u_net = 0 ↔
        (∀ i : ι_p, bench2DNHPinnEllipticOp a_eff u_net (pts_p i) = f (pts_p i)) ∧
        (∀ j : ι_b, u_net (pts_b j) = 0)) :=
  ⟨Φ.contDiff_realizeEuclidScalar_tanh hin hout,
    NeuralNetwork.pinnLoss_eq_zero_iff hwp hwb (bench2DNHPinnEllipticOp a_eff) f id
      (fun _ ↦ 0) pts_p pts_b _⟩

/-- Five 2D Cartesian patch radii `r ∈ {0, 1, 2, 3, 4}` (`1×1`, `3×3`, `5×5`, `7×7`, `9×9`). -/
def bench2DPatchRadii : Fin 5 → ℕ := ![0, 1, 2, 3, 4]
/-- Sensor counts `(2r + 1)^2 = 1, 9, 25, 49, 81` for the five 2D Cartesian patch radii. -/
def bench2DPatchCounts : Fin 5 → ℕ :=
  fun i ↦ (2 * bench2DPatchRadii i + 1) * (2 * bench2DPatchRadii i + 1)
theorem bench2DPatchCounts_eq :
    bench2DPatchCounts 0 = 1 ∧ bench2DPatchCounts 1 = 9 ∧ bench2DPatchCounts 2 = 25 ∧
      bench2DPatchCounts 3 = 49 ∧ bench2DPatchCounts 4 = 81 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Monotone infimum empirical loss and test relative `\ell^2` error chain across the five 2D
Cartesian patch sizes `1×1`, `3×3`, `5×5`, `7×7`, and `9×9`. -/
theorem bench2D_patchInfError_five_sizes_antitone (K N_p M_t : ℕ) (h : ℝ)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin 2)) (u_obs : Fin N_p → ℝ)
    (u_test : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_test : Fin M_t → EuclideanSpace ℝ (Fin 2)) (u_ref : Fin M_t → ℝ) :
    (∀ i j : Fin 5, i ≤ j →
      patchInfEmpiricalLoss (bench2DPatchCounts j) 2 K N_p
          (patchStencil2D (bench2DPatchRadii j) h) u₀ x_obs u_obs ≤
        patchInfEmpiricalLoss (bench2DPatchCounts i) 2 K N_p
          (patchStencil2D (bench2DPatchRadii i) h) u₀ x_obs u_obs) ∧
    (∀ i j : Fin 5, i ≤ j →
      patchInfTestRelL2Error (bench2DPatchCounts j) 2 K M_t
          (patchStencil2D (bench2DPatchRadii j) h) u_test x_test u_ref ≤
        patchInfTestRelL2Error (bench2DPatchCounts i) 2 K M_t
          (patchStencil2D (bench2DPatchRadii i) h) u_test x_test u_ref) := by
  have hmono : ∀ i j : Fin 5, i ≤ j → bench2DPatchRadii i ≤ bench2DPatchRadii j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bench2DPatchRadii]
  refine ⟨fun i j hij ↦ (patchInfError_antitone_cartesian (hmono i j hij) h (fun _ _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) u₀ x_obs u_obs u_test x_test u_ref).2.1,
    fun i j hij ↦ (patchInfError_antitone_cartesian (hmono i j hij) h (fun _ _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) u₀ x_obs u_obs u_test x_test u_ref).2.2⟩

/-- Observation-set refinement monotonicity of squared residual sums and exact interpolation under
an injective sensor-subset embedding `ι : Fin N₁ → Fin N₂`. -/
theorem bench2D_obsSubset_likelihood_and_loss {Θ U X : Type*} {N₁ N₂ : ℕ}
    (G_θ : Θ → U → X → ℝ) (ι : Fin N₁ → Fin N₂) (hι : Function.Injective ι)
    (u₁ : Fin N₁ → U) (x₁ : Fin N₁ → X) (g₁ : Fin N₁ → ℝ)
    (u₂ : Fin N₂ → U) (x₂ : Fin N₂ → X) (g₂ : Fin N₂ → ℝ)
    (hu : ∀ j, u₂ (ι j) = u₁ j) (hx : ∀ j, x₂ (ι j) = x₁ j) (hg : ∀ j, g₂ (ι j) = g₁ j)
    (θ : Θ) :
    (∑ j : Fin N₁, (g₁ j - G_θ θ (u₁ j) (x₁ j)) ^ 2 ≤
      ∑ k : Fin N₂, (g₂ k - G_θ θ (u₂ k) (x₂ k)) ^ 2) ∧
    ((∀ k : Fin N₂, G_θ θ (u₂ k) (x₂ k) = g₂ k) →
      ∀ j : Fin N₁, G_θ θ (u₁ j) (x₁ j) = g₁ j) := by
  refine ⟨?_, fun hall j ↦ by simpa [hu j, hx j, hg j] using hall (ι j)⟩
  have hsum_img : (∑ j : Fin N₁, (g₁ j - G_θ θ (u₁ j) (x₁ j)) ^ 2) =
      ∑ k ∈ Finset.image ι Finset.univ, (g₂ k - G_θ θ (u₂ k) (x₂ k)) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hι hab)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hu j, hx j, hg j]
  rw [hsum_img]; exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg _

/-- Additive Gaussian observation noise standard deviation `\sigma = 0.005 = 1/200`. -/
def bench2DNoisySigma : ℝ := 1 / 200
theorem bench2DNoisySigma_pos : 0 < bench2DNoisySigma := by norm_num [bench2DNoisySigma]
theorem bench2DNoisySigma_sq : bench2DNoisySigma ^ 2 = (5 / 1000 : ℝ) ^ 2 := by
  norm_num [bench2DNoisySigma]
/-- Posterior ensemble size `M = 100` for Bayesian DeepONet predictive averaging. -/
def bench2DEnsembleSize : ℕ := 100
instance : NeZero bench2DEnsembleSize := ⟨by norm_num [bench2DEnsembleSize]⟩
/-- Uniform `100 \times 100` test mesh `X_{\mathrm{test}}` on `[0, 1]^2` (`10000` nodes). -/
def bench2DTestMeshGrid (p : Fin 100 × Fin 100) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ) / 99, (p.2 : ℝ) / 99]

theorem mem_unitSquare_bench2DTestMeshGrid (p : Fin 100 × Fin 100) :
    bench2DTestMeshGrid p ∈ bench2DUnitSquare := by
  rw [bench2DUnitSquare, mem_unitCube_two_iff]
  simp only [bench2DTestMeshGrid, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_Icc]
  have hp1 : (p.1 : ℝ) ≤ 99 := by exact_mod_cast Nat.le_pred_of_lt p.1.isLt
  have hp2 : (p.2 : ℝ) ≤ 99 := by exact_mod_cast Nat.le_pred_of_lt p.2.isLt
  exact ⟨⟨by positivity, div_le_one_of_le₀ hp1 (by norm_num)⟩,
    ⟨by positivity, div_le_one_of_le₀ hp2 (by norm_num)⟩⟩

/-- Noisy Bayesian DeepONet posterior probability measure, predictive variance decomposition into
aleatoric plus epistemic variance, and `100 \times 100` mesh ensemble relative `\ell^2` error bound
at `\sigma = 0.005` and `M = 100`. -/
theorem bench2D_bdon_noisy_posterior_and_ensemble {Θ U : Type*} [MeasurableSpace Θ] {N : ℕ}
    (G_θ : Θ → U → EuclideanSpace ℝ (Fin 2) → ℝ) (u_obs : Fin N → U)
    (x_obs : Fin N → EuclideanSpace ℝ (Fin 2)) (g_obs : Fin N → ℝ) (prior : Measure Θ)
    [IsProbabilityMeasure prior]
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u_obs j) (x_obs j)))
    (u_new : U) {x_new : EuclideanSpace ℝ (Fin 2)}
    (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new))
    (hL2 : MemLp (fun θ ↦ G_θ θ u_new x_new) 2
      (bdonPosteriorMeasure G_θ u_obs x_obs g_obs bench2DNoisySigma prior))
    (θEns : Fin bench2DEnsembleSize → Θ) (u_ref : Fin 100 × Fin 100 → ℝ) :
    IsProbabilityMeasure (bdonPosteriorMeasure G_θ u_obs x_obs g_obs bench2DNoisySigma prior) ∧
      IsProbabilityMeasure
        (bdonPredictiveMeasure G_θ u_obs x_obs g_obs bench2DNoisySigma prior u_new x_new) ∧
      Var[id; bdonPredictiveMeasure G_θ u_obs x_obs g_obs bench2DNoisySigma prior u_new x_new] =
        bench2DNoisySigma ^ 2 +
          bdonPosteriorEpistemicVar G_θ u_obs x_obs g_obs bench2DNoisySigma prior u_new x_new ∧
      NumericalAnalysis.relativeL2Error u_ref
          (bdonMeshEnsembleMean G_θ θEns u_new bench2DTestMeshGrid) ≤
        (bench2DEnsembleSize : ℝ)⁻¹ * ∑ k : Fin bench2DEnsembleSize,
          NumericalAnalysis.relativeL2Error u_ref
            (fun p ↦ G_θ (θEns k) u_new (bench2DTestMeshGrid p)) :=
  ⟨isProbabilityMeasure_bdonPosteriorMeasure G_θ u_obs x_obs g_obs
      bench2DNoisySigma_pos prior hmeas,
    isProbabilityMeasure_bdonPredictiveMeasure G_θ u_obs x_obs g_obs bench2DNoisySigma_pos prior
      hmeas hmeas_new,
    variance_id_bdonPredictiveMeasure G_θ u_obs x_obs g_obs bench2DNoisySigma_pos prior hmeas
      hmeas_new hL2,
    relativeL2Error_bdonMeshEnsembleMean_le G_θ θEns u_new bench2DTestMeshGrid u_ref⟩

end Benchmark2DSingleFast

end Papers.arxiv_2308_14188

end
