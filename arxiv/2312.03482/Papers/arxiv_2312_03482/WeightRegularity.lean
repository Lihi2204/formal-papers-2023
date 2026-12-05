module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Lefèvre, Daniel Li, Hervé Queffélec,
   Luis Rodríguez-Piazza, "Characterization of weighted Hardy spaces on which all composition
   operators are bounded", arXiv:2312.03482, https://arxiv.org/abs/2312.03482, DOI:
   https://doi.org/10.2140/apde.2025.18.1921. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedHardy.Composition

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.Compact

/-!
# Weight Regularity Classes and Reproducing-Kernel Growth on Weighted Hardy Spaces

This module formalizes characterizations of positive weight sequences $\beta = (\beta_n)_{n \ge 0}$,
classical weighted Hardy spaces, unilateral shift operators, slowly oscillating ratio bounds,
regularity separations, composition matrix entries, and reproducing-kernel slow growth on
$H^2(\beta)$ (`Complex.WeightedHardySpace β`).

## Main declarations

- **Hadamard holomorphic inclusion** (`summable_testSeries_coeff`, `isDiscWeight_hadamard_tfae`,
  `one_le_liminf_rpow_iff_holomorphic`, `isDiscWeight_iff_holomorphic`,
  `isDiscWeight_iff_summable_testSeries`): equivalence of
  $\liminf_{n \to \infty} \beta_n^{1/n} \ge 1$ (`Complex.IsDiscWeight β`), convergence and
  holomorphicity of $\sum_{n=0}^\infty a_n z^n$ on $\mathbb{D}$ for all
  $\sum_{n=0}^\infty |a_n|^2 \beta_n < \infty$, and convergence of the test series
  $\sum_{n=1}^\infty \frac{1}{n \sqrt{\beta_n}} z^n$ on $\mathbb{D}$.
- **Classical spaces, rotations, kernel expansion, and $H^2 \hookrightarrow H^2(\beta)$**
  (`hardyWeight`, `bergmanWeight`, `dirichletWeight`, `hardySpaceIso`, `rotationMap`,
  `rotationUnitaryEquiv`, `reproducingKernel_eq_tsum_hilbertBasis`, `hardyEmbedding_tfae`,
  `continuousEmbedding_hardy_iff_bddAbove`, `exists_hardyEmbeddingCLM_iff_bddAbove`): classical
  weights, surjective isometric rotations $R_\theta(z) = e^{i\theta} z$, orthonormal kernel series,
  and equivalence between continuous embedding $H^2 \hookrightarrow H^2(\beta)$ and boundedness
  above of $\beta$.
- **Unilateral shift power-boundedness and tail-supremum envelope** (`IsWeightedShiftBounded`,
  `shiftCLM`, `isWeightedShiftBounded_iff_exists_step_le`,
  `isEssentiallyDecreasing_iff_shiftCLM_power_bounded`,
  `isDiscWeight_supTailWeight_of_isEssentiallyDecreasing`,
  `supTailWeight_bounds_of_isEssentiallyDecreasing`,
  `supTailWeightEquiv`,
  `exists_hardyEmbeddingCLM_of_isEssentiallyDecreasing`): boundedness and power-boundedness of the
  unilateral shift on $H^2(\beta)$ characterizing `Complex.IsEssentiallyDecreasing β`, and
  equivalence with `Complex.supTailWeight β`.
- **Compact-ratio characterization of slow oscillation** (`isSlowlyOscillating_compact_ratio_tfae`,
  `isSlowlyOscillating_iff_exists_compact_ratio_bound`): equivalence of
  `Complex.IsSlowlyOscillating` with locally bounded positive ratio majorants
  $\rho \colon (0, \infty) \to (0, \infty)$ satisfying
  $\rho(n/m)^{-1} \le \beta_m / \beta_n \le \rho(m/n)$.
- **Regularity relations, matrix entries, and reproducing-kernel slow growth**
  (`isSlowlyOscillating_imp_decay_and_growth`, `factorialStepWeight_separates`,
  `exists_isEssentiallyDecreasing_hasPolynomialDecay_not_isSlowlyOscillating`,
  `dyadicOscillatingWeight_separates`,
  `exists_bddAbove_isSlowlyOscillating_not_isEssentiallyDecreasing`,
  `compositionCLM_matrix_entry`, `compositionCLM_matrix_entry_eq_fourierCoeff`,
  `HasSlowKernelGrowth`, `hasPolynomialDecay_iff_hasSlowKernelGrowth`,
  `hasSlowKernelGrowth_hardyWeight`, `not_hasSlowKernelGrowth_inv_two_pow_sqrt`): regularity
  separations, matrix entries of $C_\varphi$ in the canonical orthonormal basis, and equivalence
  between polynomial decay of $\beta$ and slow growth $\|K_w\| \le C / (1 - |w|)^s$.

## Source correspondence

All anchors refer to `main.tex`:

- `\label{sec: intro}`, `\label{duo}`: `summable_testSeries_coeff`,
  `isDiscWeight_hadamard_tfae`, `one_le_liminf_rpow_iff_holomorphic`,
  `isDiscWeight_iff_holomorphic`, `isDiscWeight_iff_summable_testSeries`, `hardyWeight`,
  `bergmanWeight`, `dirichletWeight`, `hardySpaceIso`, `rotationMap`, `rotationUnitaryEquiv`,
  `compositionCLM_rotationMap`.
- `\label{sec: def}`, `\label{tres}`: `reproducingKernel_eq_tsum_hilbertBasis`,
  `reproducingKernel_eq_tsum_conj_pow`, `hardyEmbedding_tfae`,
  `continuousEmbedding_hardy_iff_bddAbove`, `exists_hardyEmbeddingCLM_iff_bddAbove`,
  `exists_hardyEmbeddingCLM_of_antitone`.
- `\label{def: essentially decreasing}`: `IsWeightedShiftBounded`, `shiftCLM`,
  `isWeightedShiftBounded_iff_exists_step_le`, `isEssentiallyDecreasing_iff_shiftCLM_power_bounded`,
  `isDiscWeight_supTailWeight_of_isEssentiallyDecreasing`,
  `supTailWeight_bounds_of_isEssentiallyDecreasing`,
  `supTailWeightEquiv`,
  `exists_hardyEmbeddingCLM_of_isEssentiallyDecreasing`.
- `\label{def: SO}`: `isSlowlyOscillating_compact_ratio_tfae`,
  `isSlowlyOscillating_iff_exists_compact_ratio_bound`.
- `\label{def: polynomial minoration}`, `\label{simple proposition polynomial minoration}`:
  `isSlowlyOscillating_imp_decay_and_growth`, `factorialStepWeight_separates`,
  `exists_isEssentiallyDecreasing_hasPolynomialDecay_not_isSlowlyOscillating`,
  `dyadicOscillatingWeight_separates`,
  `exists_bddAbove_isSlowlyOscillating_not_isEssentiallyDecreasing`,
  `compositionCLM_matrix_entry`, `compositionCLM_matrix_entry_eq_fourierCoeff`.
- `\label{reproducing kernel polynomial decay}`: `HasSlowKernelGrowth`,
  `hasPolynomialDecay_iff_hasSlowKernelGrowth`, `hasSlowKernelGrowth_hardyWeight`,
  `not_hasSlowKernelGrowth_inv_two_pow_sqrt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_03482

/-! ### Hadamard Holomorphic Inclusion Characterization -/

/-- For any positive weight sequence `β`, the harmonic-root test coefficients
`1 / ((n + 1) * √(β (n + 1)))` are square-summable against `β`. -/
theorem summable_testSeries_coeff {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    Summable (fun n : ℕ ↦
      ‖((1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (β (n + 1))) : ℝ) : ℂ)‖ ^ 2 * β (n + 1)) := by
  have hp : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv (p := 2) |>.mpr one_lt_two)
  refine hp.congr fun n ↦ ?_
  have hβ : 0 < β (n + 1) := hpos (n + 1)
  have hprod : 0 < ((n + 1 : ℕ) : ℝ) * Real.sqrt (β (n + 1)) :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (Real.sqrt_pos.mpr hβ)
  rw [Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hprod.le), div_pow, one_pow,
    mul_pow, Real.sq_sqrt hβ.le]
  field_simp [hβ.ne']

private lemma isDiscWeight_of_summable_testSeries {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (htest : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦
      ((1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (β (n + 1))) : ℝ) : ℂ) * z ^ (n + 1))) :
    IsDiscWeight β := by
  rw [Complex.isDiscWeight_iff_eventually_pow_le]
  refine ⟨hpos, fun r₀ hr₀ ↦ ?_⟩
  rcases eq_or_lt_of_le hr₀.1 with rfl | hr₀_pos
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega)]; exact (hpos n).le
  · have hs_pos : 0 < (r₀ + 1) / 2 := by linarith
    have hs_lt : (r₀ + 1) / 2 < 1 := by linarith [hr₀.2]
    let r : ℝ := Real.sqrt ((r₀ + 1) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
    have hr_lt : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs_pos.le hs_lt
    have hz_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hr_lt]
    let c : ℕ → ℂ := fun n ↦
      if n = 0 then 0 else ((1 / ((n : ℝ) * Real.sqrt (β n)) : ℝ) : ℂ) * (r : ℂ) ^ n
    have hc_sum : Summable c :=
      (summable_nat_add_iff 1).mp ((htest (r : ℂ) hz_mem).congr fun n ↦ by simp [c])
    have hc_zero : Tendsto (fun n : ℕ ↦ ‖c n‖) atTop (𝓝 0) :=
      tendsto_norm_zero.comp hc_sum.tendsto_atTop_zero
    have hpoly_geom := tendsto_pow_const_div_const_pow_of_one_lt 2
      ((one_lt_div hr₀_pos).mpr (by linarith [hr₀.2] : r₀ < (r₀ + 1) / 2))
    filter_upwards [eventually_ge_atTop 1, hc_zero.eventually (gt_mem_nhds zero_lt_one),
      hpoly_geom.eventually (gt_mem_nhds zero_lt_one)] with n hn1 hterm hpg
    have hβn : 0 < β n := hpos n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hprod_pos : 0 < (n : ℝ) * Real.sqrt (β n) := mul_pos hn_pos (Real.sqrt_pos.mpr hβn)
    have hr_le : r ^ n ≤ (n : ℝ) * Real.sqrt (β n) := by
      have hc_eq : c n = ((1 / ((n : ℝ) * Real.sqrt (β n)) : ℝ) : ℂ) * (r : ℂ) ^ n := by
        rcases n with _ | k
        · omega
        · simp [c]
      have h1 : ‖((1 / ((n : ℝ) * Real.sqrt (β n)) : ℝ) : ℂ) * (r : ℂ) ^ n‖ ≤ 1 :=
        hc_eq ▸ hterm.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hprod_pos.le),
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, one_div_mul_eq_div] at h1
      exact (div_le_one hprod_pos).mp h1
    have hs_le : ((r₀ + 1) / 2) ^ n ≤ (n : ℝ) ^ 2 * β n := by
      have hsq := pow_le_pow_left₀ (pow_nonneg hr_pos.le n) hr_le 2
      have hrs : (r ^ n) ^ 2 = ((r₀ + 1) / 2) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hs_pos.le]
      rwa [hrs, mul_pow, Real.sq_sqrt hβn.le] at hsq
    have hpg' : (n : ℝ) ^ 2 * r₀ ^ n ≤ ((r₀ + 1) / 2) ^ n := by
      have hle1 := (div_le_one (pow_pos (div_pos hs_pos hr₀_pos) n)).mp hpg.le
      rw [div_pow] at hle1; exact (le_div_iff₀ (pow_pos hr₀_pos n)).mp hle1
    exact le_of_mul_le_mul_left (hpg'.trans hs_le) (pow_pos hn_pos 2)

/-- Four-way Hadamard equivalence for a positive sequence `β : ℕ → ℝ` connecting `IsDiscWeight β`,
the root-test bound `1 ≤ liminf β_n^{1/n}`, convergence and holomorphicity of weighted
$\ell^2(\beta)$ power series on `Metric.ball (0 : ℂ) 1`, and convergence of the test series. -/
theorem isDiscWeight_hadamard_tfae {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    List.TFAE
      [IsDiscWeight β,
       (1 : ℝ≥0∞) ≤ Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((β n) ^ ((n : ℝ)⁻¹))) Filter.atTop,
       ∀ a : ℕ → ℂ, Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n) →
         (∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ a n * z ^ n)) ∧
           DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n) (Metric.ball (0 : ℂ) 1),
       ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦
         ((1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (β (n + 1))) : ℝ) : ℂ) * z ^ (n + 1))] := by
  tfae_have 1 ↔ 2 := by rw [Complex.isDiscWeight_iff, and_iff_right hpos]
  tfae_have 1 → 3 := fun hβ a ha ↦ ⟨fun z hz ↦ @IsDiscWeight.summable_mul_pow β hβ a ha z hz,
    (@WeightedHardySpace.differentiableOn β hβ (WeightedHardySpace.ofCoeff a ha)).congr
      fun z hz ↦ (@WeightedHardySpace.ofCoeff_apply_of_mem β hβ a ha z hz).symm⟩
  tfae_have 3 → 4 := fun hhol z hz ↦ by
    let a : ℕ → ℂ := fun n ↦
      if n = 0 then 0 else ((1 / ((n : ℝ) * Real.sqrt (β n)) : ℝ) : ℂ)
    have ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n) :=
      (summable_nat_add_iff 1).mp ((summable_testSeries_coeff hpos).congr fun n ↦ by simp [a])
    exact ((summable_nat_add_iff 1).mpr ((hhol a ha).1 z hz)).congr fun n ↦ by simp [a]
  tfae_have 4 → 1 := isDiscWeight_of_summable_testSeries hpos
  tfae_finish

/-- For any positive weight sequence `β`, `1 ≤ liminf β_n^{1/n}` holds iff every weighted
$\ell^2(\beta)$ power series converges on `Metric.ball (0 : ℂ) 1` to a holomorphic function. -/
theorem one_le_liminf_rpow_iff_holomorphic {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    (1 : ℝ≥0∞) ≤ Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((β n) ^ ((n : ℝ)⁻¹))) Filter.atTop ↔
      ∀ a : ℕ → ℂ, Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ a n * z ^ n)) ∧
          DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n) (Metric.ball (0 : ℂ) 1) :=
  (isDiscWeight_hadamard_tfae hpos).out 2 3

/-- For any positive weight sequence `β`, `IsDiscWeight β` holds iff every weighted $\ell^2(\beta)$
power series converges on `Metric.ball (0 : ℂ) 1` to a holomorphic function. -/
theorem isDiscWeight_iff_holomorphic {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    IsDiscWeight β ↔
      ∀ a : ℕ → ℂ, Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ a n * z ^ n)) ∧
          DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n) (Metric.ball (0 : ℂ) 1) :=
  (isDiscWeight_hadamard_tfae hpos).out 1 3

/-- For any positive weight sequence `β`, `IsDiscWeight β` holds iff the test power series
`∑' n, (1 / ((n + 1) * √(β (n + 1)))) * z ^ (n + 1)` converges on `Metric.ball (0 : ℂ) 1`. -/
theorem isDiscWeight_iff_summable_testSeries {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    IsDiscWeight β ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦
        ((1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (β (n + 1))) : ℝ) : ℂ) * z ^ (n + 1)) :=
  (isDiscWeight_hadamard_tfae hpos).out 1 4

/-! ### Classical Spaces, Rotation Unitary Operators, and $H^2 \hookrightarrow H^2(\beta)$ -/

/-- The classical Hardy weight sequence `β_n = 1`. -/
def hardyWeight : ℕ → ℝ := Function.const ℕ (1 : ℝ)

theorem hardyWeight_def : hardyWeight = Function.const ℕ (1 : ℝ) := rfl
@[simp, grind =] theorem hardyWeight_apply (n : ℕ) : hardyWeight n = 1 := rfl

/-- `hardyWeight` is a positive disc weight. -/
instance instIsDiscWeightHardyWeight : IsDiscWeight hardyWeight := Complex.instIsDiscWeightConstOne

/-- The classical Bergman weight sequence `β_n = 1 / (n + 1)`. -/
def bergmanWeight : ℕ → ℝ := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)

theorem bergmanWeight_def : bergmanWeight = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := rfl
@[simp, grind =] theorem bergmanWeight_apply (n : ℕ) : bergmanWeight n = 1 / ((n : ℝ) + 1) := rfl

/-- `bergmanWeight` is a positive disc weight. -/
instance instIsDiscWeightBergmanWeight : IsDiscWeight bergmanWeight := Complex.isDiscWeight_bergman

/-- The classical Dirichlet weight sequence `β_n = n + 1`. -/
def dirichletWeight : ℕ → ℝ := fun n : ℕ ↦ (n : ℝ) + 1

theorem dirichletWeight_def : dirichletWeight = fun n : ℕ ↦ (n : ℝ) + 1 := rfl
@[simp, grind =] theorem dirichletWeight_apply (n : ℕ) : dirichletWeight n = (n : ℝ) + 1 := rfl

/-- `dirichletWeight` is a positive disc weight. -/
instance instIsDiscWeightDirichletWeight : IsDiscWeight dirichletWeight :=
  Complex.isDiscWeight_dirichlet

/-- Canonical linear isometric identification of `WeightedHardySpace hardyWeight` with
`TauCeti.HardySpace`. -/
def hardySpaceIso : WeightedHardySpace hardyWeight ≃ₗᵢ[ℂ] TauCeti.HardySpace :=
  WeightedHardySpace.hardySpaceIso

theorem hardySpaceIso_def : hardySpaceIso = WeightedHardySpace.hardySpaceIso := rfl

@[simp, grind =] theorem diskFunction_hardySpaceIso_of_mem
    (f : WeightedHardySpace hardyWeight) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (hardySpaceIso f).diskFunction z = f z :=
  WeightedHardySpace.diskFunction_hardySpaceIso_of_mem f hz

@[simp, grind =] theorem hardySpaceIso_symm_apply_of_mem
    (x : TauCeti.HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySpaceIso.symm x z = x.diskFunction z :=
  WeightedHardySpace.hardySpaceIso_symm_apply_of_mem x hz

/-- Planar rotation `R_θ(z) = exp(I * θ) * z` on `ℂ` by angle `θ : ℝ`. -/
def rotationMap (θ : ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * z

theorem rotationMap_def (θ : ℝ) (z : ℂ) :
    rotationMap θ z = Complex.exp (Complex.I * (θ : ℂ)) * z := rfl

@[simp, grind =] theorem rotationMap_apply (θ : ℝ) (z : ℂ) :
    rotationMap θ z = Complex.exp (Complex.I * (θ : ℂ)) * z := rfl

private lemma rotationMap_eq_circleExp_mul (θ : ℝ) (z : ℂ) :
    rotationMap θ z = (Circle.exp θ : ℂ) * z := by
  rw [rotationMap_apply, Circle.coe_exp, mul_comm Complex.I (θ : ℂ)]

/-- Every rotation `rotationMap θ` is a holomorphic self-map of `Metric.ball (0 : ℂ) 1`. -/
theorem isDiscSelfMap_rotationMap (θ : ℝ) : IsDiscSelfMap (rotationMap θ) := by
  simpa only [funext (rotationMap_eq_circleExp_mul θ)] using isDiscSelfMap_rotation (Circle.exp θ)

/-- Surjective linear isometric equivalence on `WeightedHardySpace β` induced by the rotation
`R_θ(z) = exp(I * θ) * z`. -/
def rotationUnitaryEquiv (β : ℕ → ℝ) [IsDiscWeight β] (θ : ℝ) :
    WeightedHardySpace β ≃ₗᵢ[ℂ] WeightedHardySpace β :=
  WeightedHardySpace.rotationIso β (Circle.exp θ)

theorem rotationUnitaryEquiv_def (β : ℕ → ℝ) [IsDiscWeight β] (θ : ℝ) :
    rotationUnitaryEquiv β θ = WeightedHardySpace.rotationIso β (Circle.exp θ) := rfl

@[simp, grind =] theorem rotationUnitaryEquiv_apply (β : ℕ → ℝ) [IsDiscWeight β] (θ : ℝ)
    (f : WeightedHardySpace β) (z : ℂ) :
    rotationUnitaryEquiv β θ f z = f (Complex.exp (Complex.I * (θ : ℂ)) * z) := by
  rw [rotationUnitaryEquiv_def, WeightedHardySpace.rotationIso_apply,
    ← rotationMap_eq_circleExp_mul, rotationMap_apply]

/-- Every rotation unitary operator `rotationUnitaryEquiv β θ` is surjective on `H^2(β)`. -/
theorem surjective_rotationUnitaryEquiv (β : ℕ → ℝ) [IsDiscWeight β] (θ : ℝ) :
    Function.Surjective (rotationUnitaryEquiv β θ) :=
  (rotationUnitaryEquiv β θ).surjective

/-- Precomposition by `rotationMap θ` preserves `WeightedHardySpace β`. -/
theorem mapsToWeightedHardy_rotationMap (β : ℕ → ℝ) [IsDiscWeight β] (θ : ℝ) :
    MapsToWeightedHardy β (rotationMap θ) := fun f ↦
  ⟨rotationUnitaryEquiv β θ f, fun z _ ↦ by
    rw [rotationUnitaryEquiv_apply, Function.comp_apply, rotationMap_apply]⟩

/-- The composition operator `C_{R_θ}` on `WeightedHardySpace β` coincides with
`rotationUnitaryEquiv β θ`. -/
theorem compositionCLM_rotationMap (β : ℕ → ℝ) [IsDiscWeight β] (θ : ℝ) :
    WeightedHardySpace.compositionCLM β (isDiscSelfMap_rotationMap θ)
      (mapsToWeightedHardy_rotationMap β θ) =
        (rotationUnitaryEquiv β θ).toLinearIsometry.toContinuousLinearMap := by
  ext f z hz; simp [hz]

/-- Orthonormal-basis expansion `K_w(z) = ∑' n, e_n^β(z) * conj (e_n^β(w))` of the reproducing
kernel on `Metric.ball (0 : ℂ) 1`. -/
theorem reproducingKernel_eq_tsum_hilbertBasis (β : ℕ → ℝ) [IsDiscWeight β] {w z : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    WeightedHardySpace.reproducingKernel β hw z =
      ∑' n : ℕ, WeightedHardySpace.hilbertBasis β n z *
        starRingEnd ℂ (WeightedHardySpace.hilbertBasis β n w) := by
  rw [WeightedHardySpace.reproducingKernel_apply_of_mem β hw hz]
  refine tsum_congr fun n ↦ ?_
  have hpos : 0 < β n := IsDiscWeight.pos n
  have hinv : ((β n : ℂ))⁻¹ = ((Real.sqrt (β n))⁻¹ : ℂ) * ((Real.sqrt (β n))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hpos.le]
  rw [WeightedHardySpace.hilbertBasis_apply, WeightedHardySpace.smul_apply,
    WeightedHardySpace.smul_apply, WeightedHardySpace.monomial_apply_of_mem β n hz,
    WeightedHardySpace.monomial_apply_of_mem β n hw, map_mul, map_inv₀, map_pow,
    Complex.conj_ofReal, mul_pow, div_eq_mul_inv, hinv]
  ring

/-- Power-series expansion `K_w(z) = ∑' n, (β n)⁻¹ * conj w ^ n * z ^ n` on `ball 0 1`. -/
theorem reproducingKernel_eq_tsum_conj_pow (β : ℕ → ℝ) [IsDiscWeight β] {w z : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    WeightedHardySpace.reproducingKernel β hw z =
      ∑' n : ℕ, ((β n : ℂ))⁻¹ * (starRingEnd ℂ w) ^ n * z ^ n := by
  rw [WeightedHardySpace.reproducingKernel_apply_of_mem β hw hz]
  exact tsum_congr fun n ↦ by rw [mul_pow, div_eq_mul_inv]; ring

/-- Three-way equivalence between setwise inclusion $H^2 \subseteq H^2(\beta)$, continuous linear
embedding $H^2 \hookrightarrow H^2(\beta)$, and boundedness above of $\beta$. -/
theorem hardyEmbedding_tfae (β : ℕ → ℝ) [IsDiscWeight β] :
    List.TFAE
      [∀ f : WeightedHardySpace (fun _ ↦ 1),
         ∃ g : WeightedHardySpace β, Set.EqOn g f (Metric.ball (0 : ℂ) 1),
       ∃ T : WeightedHardySpace (fun _ ↦ 1) →L[ℂ] WeightedHardySpace β,
         ∀ f : WeightedHardySpace (fun _ ↦ 1), ∀ z ∈ Metric.ball (0 : ℂ) 1, T f z = f z,
       BddAbove (Set.range β)] := by
  tfae_have 3 → 2 := fun ⟨C, hC⟩ ↦ by
    have hle : ∀ n : ℕ, β n ≤ C * (1 : ℝ) := fun n ↦ by simpa using hC (Set.mem_range_self n)
    exact ⟨WeightedHardySpace.inclusionCLM hle, fun _ _ _ ↦ rfl⟩
  tfae_have 2 → 1 := fun ⟨T, hT⟩ f ↦ ⟨T f, fun _ hz ↦ hT f _ hz⟩
  tfae_have 1 → 3 := fun hincl ↦ by
    let L : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) →ₗ[ℂ] WeightedHardySpace β :=
      { toFun := fun f ↦ (hincl f).choose
        map_add' := fun f₁ f₂ ↦ WeightedHardySpace.ext fun z hz ↦ by
          rw [WeightedHardySpace.add_apply, (hincl (f₁ + f₂)).choose_spec hz,
            (hincl f₁).choose_spec hz, (hincl f₂).choose_spec hz, WeightedHardySpace.add_apply]
        map_smul' := fun c f ↦ WeightedHardySpace.ext fun z hz ↦ by
          rw [RingHom.id_apply, WeightedHardySpace.smul_apply, (hincl (c • f)).choose_spec hz,
            (hincl f).choose_spec hz, WeightedHardySpace.smul_apply] }
    have hcont : Continuous L := L.continuous_of_seq_closed_graph fun u f g hu hLu ↦ by
      refine WeightedHardySpace.ext fun z hz ↦ ?_
      have h1 : Tendsto (fun k ↦ L (u k) z) atTop (𝓝 (g z)) := by
        simpa only [Function.comp_def, WeightedHardySpace.evalCLM_apply] using
          ((WeightedHardySpace.evalCLM β hz).continuous.tendsto g).comp hLu
      have h2 : Tendsto (fun k ↦ u k z) atTop (𝓝 (f z)) := by
        simpa only [Function.comp_def, WeightedHardySpace.evalCLM_apply] using
          ((WeightedHardySpace.evalCLM (fun _ : ℕ ↦ (1 : ℝ)) hz).continuous.tendsto f).comp hu
      have heq : (fun k ↦ L (u k) z) = fun k ↦ u k z :=
        funext fun k ↦ (hincl (u k)).choose_spec hz
      rw [heq] at h1
      exact (tendsto_nhds_unique h1 h2).trans ((hincl f).choose_spec hz).symm
    let T : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) →L[ℂ] WeightedHardySpace β := ⟨L, hcont⟩
    refine ⟨‖T‖ ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hmon : T (WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) n) =
        WeightedHardySpace.monomial β n :=
      WeightedHardySpace.ext fun z hz ↦ ((hincl _).choose_spec hz).trans
        ((WeightedHardySpace.monomial_apply_of_mem (fun _ : ℕ ↦ (1 : ℝ)) n hz).trans
          (WeightedHardySpace.monomial_apply_of_mem β n hz).symm)
    have hnorm : Real.sqrt (β n) ≤ ‖T‖ := by
      have hle := T.le_opNorm (WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) n)
      rwa [hmon, WeightedHardySpace.norm_monomial, WeightedHardySpace.norm_monomial,
        Real.sqrt_one, mul_one] at hle
    exact (Real.sq_sqrt (IsDiscWeight.nonneg (β := β) n)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2)
  tfae_finish

/-- The unweighted Hardy space $H^2 = H^2(1)$ is continuously embedded in $H^2(\beta)$ (both
set-theoretically and via a continuous linear map) if and only if $\beta$ is bounded above. -/
theorem continuousEmbedding_hardy_iff_bddAbove (β : ℕ → ℝ) [IsDiscWeight β] :
    ((∀ f : WeightedHardySpace (fun _ ↦ 1),
        ∃ g : WeightedHardySpace β, Set.EqOn g f (Metric.ball (0 : ℂ) 1)) ∧
      (∃ T : WeightedHardySpace (fun _ ↦ 1) →L[ℂ] WeightedHardySpace β,
        ∀ f : WeightedHardySpace (fun _ ↦ 1),
          ∀ z ∈ Metric.ball (0 : ℂ) 1, T f z = f z)) ↔
      BddAbove (Set.range β) :=
  ⟨fun h ↦ ((hardyEmbedding_tfae β).out 1 3).mp h.1,
   fun h ↦ ⟨((hardyEmbedding_tfae β).out 3 1).mp h, ((hardyEmbedding_tfae β).out 3 2).mp h⟩⟩

/-- Existence of a continuous linear embedding $H^2 \hookrightarrow H^2(\beta)$ preserving pointwise
evaluation on `Metric.ball (0 : ℂ) 1` is equivalent to `BddAbove (Set.range β)`. -/
theorem exists_hardyEmbeddingCLM_iff_bddAbove (β : ℕ → ℝ) [IsDiscWeight β] :
    (∃ T : WeightedHardySpace (fun _ ↦ 1) →L[ℂ] WeightedHardySpace β,
      ∀ f : WeightedHardySpace (fun _ ↦ 1), ∀ z ∈ Metric.ball (0 : ℂ) 1, T f z = f z) ↔
      BddAbove (Set.range β) :=
  (hardyEmbedding_tfae β).out 2 3

/-- Whenever a disc weight `β` is antitone, $H^2$ embeds continuously into $H^2(\beta)$. -/
theorem exists_hardyEmbeddingCLM_of_antitone {β : ℕ → ℝ} [IsDiscWeight β] (hβ : Antitone β) :
    ∃ T : WeightedHardySpace (fun _ ↦ 1) →L[ℂ] WeightedHardySpace β,
      ∀ f : WeightedHardySpace (fun _ ↦ 1), ∀ z ∈ Metric.ball (0 : ℂ) 1, T f z = f z :=
  (exists_hardyEmbeddingCLM_iff_bddAbove β).mpr hβ.isEssentiallyDecreasing.bddAbove

/-! ### Unilateral Shift Power-Boundedness and Tail-Supremum Equivalence -/

/-- `IsWeightedShiftBounded β` asserts that multiplication by the coordinate `z` maps
`WeightedHardySpace β` into itself on `Metric.ball (0 : ℂ) 1`. -/
def IsWeightedShiftBounded (β : ℕ → ℝ) [IsDiscWeight β] : Prop :=
  ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β, ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = z * f z

theorem isWeightedShiftBounded_def (β : ℕ → ℝ) [IsDiscWeight β] :
    IsWeightedShiftBounded β = (∀ f : WeightedHardySpace β,
      ∃ g : WeightedHardySpace β, ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = z * f z) := rfl

@[simp, grind =] theorem isWeightedShiftBounded_iff {β : ℕ → ℝ} [IsDiscWeight β] :
    IsWeightedShiftBounded β ↔ ∀ f : WeightedHardySpace β,
      ∃ g : WeightedHardySpace β, ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = z * f z := Iff.rfl

/-- Continuous unilateral shift operator `S f (z) = z * f z` on `WeightedHardySpace β`, constructed
via the Closed Graph Theorem when `IsWeightedShiftBounded β` holds. -/
def shiftCLM (β : ℕ → ℝ) [IsDiscWeight β] (h : IsWeightedShiftBounded β) :
    WeightedHardySpace β →L[ℂ] WeightedHardySpace β :=
  WeightedHardySpace.weightedCompCLM (φ := id) (w := id) β (mapsTo_id _) h

theorem shiftCLM_def (β : ℕ → ℝ) [IsDiscWeight β] (h : IsWeightedShiftBounded β)
    (f : WeightedHardySpace β) (z : ℂ) :
    shiftCLM β h f z = (Metric.ball (0 : ℂ) 1).indicator (fun ζ ↦ ζ * f ζ) z :=
  WeightedHardySpace.weightedCompCLM_def β (mapsTo_id _) h f z

@[simp, grind =] theorem shiftCLM_apply_of_mem (β : ℕ → ℝ) [IsDiscWeight β]
    (h : IsWeightedShiftBounded β) (f : WeightedHardySpace β) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    shiftCLM β h f z = z * f z :=
  WeightedHardySpace.weightedCompCLM_apply_of_mem β (mapsTo_id _) h f hz

@[simp, grind =] theorem shiftCLM_monomial (β : ℕ → ℝ) [IsDiscWeight β]
    (h : IsWeightedShiftBounded β) (n : ℕ) :
    shiftCLM β h (WeightedHardySpace.monomial β n) = WeightedHardySpace.monomial β (n + 1) := by
  ext z hz
  rw [shiftCLM_apply_of_mem β h _ hz, WeightedHardySpace.monomial_apply_of_mem β n hz,
    WeightedHardySpace.monomial_apply_of_mem β (n + 1) hz, pow_succ']

/-- Iterates of `shiftCLM` shift analytic monomials by `(shiftCLM β h ^ k) (z^n) = z^(n + k)`. -/
@[simp, grind =] theorem shiftCLM_pow_monomial (β : ℕ → ℝ) [IsDiscWeight β]
    (h : IsWeightedShiftBounded β) (k n : ℕ) :
    ((shiftCLM β h) ^ k) (WeightedHardySpace.monomial β n) =
      WeightedHardySpace.monomial β (n + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, shiftCLM_monomial, Nat.add_assoc]

private lemma shift_ofCoeff_eq {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hle : ∀ n : ℕ, β (n + 1) ≤ C * β n) (f : WeightedHardySpace β) :
    ∃ g : WeightedHardySpace β,
      (∀ z ∈ Metric.ball (0 : ℂ) 1, g z = z * f z) ∧
        g.coeff 0 = 0 ∧ ∀ n : ℕ, g.coeff (n + 1) = f.coeff n := by
  let b : ℕ → ℂ := fun m ↦ if m = 0 then 0 else f.coeff (m - 1)
  have hb_sum : Summable (fun m : ℕ ↦ ‖b m‖ ^ 2 * β m) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg (n + 1))) (fun n ↦ ?_)
      (f.summable_norm_sq_mul.mul_left C)
    simp only [b, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    calc
      ‖f.coeff n‖ ^ 2 * β (n + 1) ≤ ‖f.coeff n‖ ^ 2 * (C * β n) :=
        mul_le_mul_of_nonneg_left (hle n) (sq_nonneg ‖f.coeff n‖)
      _ = C * (‖f.coeff n‖ ^ 2 * β n) := by ring
  refine ⟨WeightedHardySpace.ofCoeff b hb_sum, fun z hz ↦ ?_, by simp [b], fun n ↦ by simp [b]⟩
  rw [WeightedHardySpace.ofCoeff_apply_of_mem b hb_sum hz, f.apply_of_mem hz,
    (IsDiscWeight.summable_mul_pow hb_sum hz).tsum_eq_zero_add]
  simp only [b, ↓reduceIte, zero_mul, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel,
    ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [pow_succ']; ring

/-- The unilateral shift is bounded on `WeightedHardySpace β` iff `β (n + 1) ≤ C * β n` for some
constant `C > 0`. -/
theorem isWeightedShiftBounded_iff_exists_step_le (β : ℕ → ℝ) [IsDiscWeight β] :
    IsWeightedShiftBounded β ↔ ∃ C > (0 : ℝ), ∀ n : ℕ, β (n + 1) ≤ C * β n := by
  refine ⟨fun h ↦ ?_, fun ⟨C, _, hle⟩ f ↦ ?_⟩
  · let S := shiftCLM β h
    refine ⟨max (‖S‖ ^ 2) 1, by positivity, fun n ↦ ?_⟩
    have hnorm : Real.sqrt (β (n + 1)) ≤ ‖S‖ * Real.sqrt (β n) := by
      have hle := S.le_opNorm (WeightedHardySpace.monomial β n)
      rwa [shiftCLM_monomial, WeightedHardySpace.norm_monomial,
        WeightedHardySpace.norm_monomial] at hle
    have hsq : β (n + 1) ≤ ‖S‖ ^ 2 * β n := by
      calc
        β (n + 1) = (Real.sqrt (β (n + 1))) ^ 2 :=
          (Real.sq_sqrt (IsDiscWeight.nonneg (n + 1))).symm
        _ ≤ (‖S‖ * Real.sqrt (β n)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
        _ = ‖S‖ ^ 2 * β n := by rw [mul_pow, Real.sq_sqrt (IsDiscWeight.nonneg n)]
    exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (IsDiscWeight.nonneg n))
  · obtain ⟨g, hg, _, _⟩ := shift_ofCoeff_eq hle f
    exact ⟨g, hg⟩

/-- Positive witness: `hardyWeight` has a bounded unilateral shift. -/
theorem isWeightedShiftBounded_hardyWeight : IsWeightedShiftBounded hardyWeight :=
  (isWeightedShiftBounded_iff_exists_step_le hardyWeight).mpr ⟨1, zero_lt_one, fun _ ↦ by simp⟩

/-- The factorial weight `n ↦ n!` is a positive disc weight. -/
theorem isDiscWeight_factorial : IsDiscWeight (fun n : ℕ ↦ (n.factorial : ℝ)) :=
  Complex.isDiscWeight_iff_eventually_pow_le.mpr ⟨fun n ↦ Nat.cast_pos.mpr (Nat.factorial_pos n),
    fun r hr ↦ Eventually.of_forall fun n ↦
      (pow_le_one₀ hr.1 hr.2.le).trans (by exact_mod_cast Nat.factorial_pos n)⟩

/-- Negative witness: the factorial disc weight `n ↦ n!` does not have a bounded unilateral
shift. -/
theorem not_isWeightedShiftBounded_factorial :
    @IsWeightedShiftBounded (fun n : ℕ ↦ (n.factorial : ℝ)) isDiscWeight_factorial → False := by
  let hdisc := isDiscWeight_factorial
  intro hshift
  obtain ⟨C, _, hle⟩ := (@isWeightedShiftBounded_iff_exists_step_le _ hdisc).mp hshift
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hstep := hle n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hstep
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  linarith [le_of_mul_le_mul_right hstep hfac_pos]

private lemma coeff_shiftCLM {β : ℕ → ℝ} [IsDiscWeight β] (h : IsWeightedShiftBounded β)
    (f : WeightedHardySpace β) :
    (shiftCLM β h f).coeff 0 = 0 ∧ ∀ n : ℕ, (shiftCLM β h f).coeff (n + 1) = f.coeff n := by
  obtain ⟨C, _, hle⟩ := (isWeightedShiftBounded_iff_exists_step_le β).mp h
  obtain ⟨g, hg, hg0, hgn⟩ := shift_ofCoeff_eq hle f
  have heq : shiftCLM β h f = g :=
    WeightedHardySpace.ext fun z hz ↦ (shiftCLM_apply_of_mem β h f hz).trans (hg z hz).symm
  rw [heq]; exact ⟨hg0, hgn⟩

private lemma coeff_shiftCLM_pow {β : ℕ → ℝ} [IsDiscWeight β] (h : IsWeightedShiftBounded β)
    (k : ℕ) (f : WeightedHardySpace β) :
    (∀ i < k, (((shiftCLM β h) ^ k) f).coeff i = 0) ∧
      ∀ n : ℕ, (((shiftCLM β h) ^ k) f).coeff (n + k) = f.coeff n := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hpow : ((shiftCLM β h) ^ (k + 1)) f = shiftCLM β h (((shiftCLM β h) ^ k) f) := by
      rw [pow_succ', mul_apply_eq_comp]
    obtain ⟨hc0, hcs⟩ := coeff_shiftCLM h (((shiftCLM β h) ^ k) f)
    obtain ⟨ih_lt, ih_add⟩ := ih f
    refine ⟨fun i hi ↦ ?_, fun n ↦ ?_⟩
    · rcases i with _ | j
      · rw [hpow]; exact hc0
      · rw [hpow, hcs]; exact ih_lt j (by omega)
    · rw [hpow, show n + (k + 1) = (n + k) + 1 by omega, hcs, ih_add]

/-- A disc weight `β` is essentially decreasing if and only if the unilateral shift operator on
`WeightedHardySpace β` is bounded and power-bounded. -/
theorem isEssentiallyDecreasing_iff_shiftCLM_power_bounded (β : ℕ → ℝ) [IsDiscWeight β] :
    IsEssentiallyDecreasing β ↔
      ∃ h : IsWeightedShiftBounded β, ∃ M : ℝ, ∀ k : ℕ, ‖(shiftCLM β h) ^ k‖ ≤ M := by
  refine ⟨fun hβ ↦ ?_, fun ⟨h, M, hM⟩ ↦ ?_⟩
  · obtain ⟨C, h1C, hle⟩ := Complex.isEssentiallyDecreasing_iff.mp hβ
    have hshift : IsWeightedShiftBounded β :=
      (isWeightedShiftBounded_iff_exists_step_le β).mpr
        ⟨C, zero_lt_one.trans_le h1C, fun n ↦ hle (Nat.le_succ n)⟩
    refine ⟨hshift, Real.sqrt C, fun k ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) fun f ↦ ?_
    let fk := ((shiftCLM β hshift) ^ k) f
    obtain ⟨hlt, hadd⟩ := coeff_shiftCLM_pow hshift k f
    have hfin : ∑ i ∈ Finset.range k, ‖fk.coeff i‖ ^ 2 * β i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hlt i (Finset.mem_range.mp hi)]; simp
    have hshift_sum : Summable (fun n : ℕ ↦ ‖f.coeff n‖ ^ 2 * β (n + k)) :=
      ((summable_nat_add_iff k).mpr fk.summable_norm_sq_mul).congr fun n ↦ by rw [hadd n]
    have hsq_le : ‖fk‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
      rw [WeightedHardySpace.norm_sq_eq_tsum fk,
        ← fk.summable_norm_sq_mul.sum_add_tsum_nat_add k, hfin, zero_add,
        WeightedHardySpace.norm_sq_eq_tsum f, ← tsum_mul_left]
      have hcongr : (∑' n : ℕ, ‖fk.coeff (n + k)‖ ^ 2 * β (n + k)) =
          ∑' n : ℕ, ‖f.coeff n‖ ^ 2 * β (n + k) := tsum_congr fun n ↦ by rw [hadd n]
      rw [hcongr]
      refine hshift_sum.tsum_le_tsum (fun n ↦ ?_) (f.summable_norm_sq_mul.mul_left C)
      calc
        ‖f.coeff n‖ ^ 2 * β (n + k) ≤ ‖f.coeff n‖ ^ 2 * (C * β n) :=
          mul_le_mul_of_nonneg_left (hle (Nat.le_add_right n k)) (sq_nonneg ‖f.coeff n‖)
        _ = C * (‖f.coeff n‖ ^ 2 * β n) := by ring
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    change ‖fk‖ ≤ Real.sqrt C * ‖f‖
    rwa [Real.sqrt_sq (norm_nonneg fk), Real.sqrt_mul (zero_le_one.trans h1C),
      Real.sqrt_sq (norm_nonneg f)] at hsqrt
  · have hM0 : 0 ≤ M := (norm_nonneg ((shiftCLM β h) ^ 0)).trans (hM 0)
    rw [Complex.isEssentiallyDecreasing_iff]
    refine ⟨max (M ^ 2) 1, le_max_right _ _, fun n m hnm ↦ ?_⟩
    let k : ℕ := m - n
    have hnk : n + k = m := Nat.add_sub_of_le hnm
    have hnorm : Real.sqrt (β m) ≤ M * Real.sqrt (β n) := by
      have h1 := ((shiftCLM β h) ^ k).le_opNorm (WeightedHardySpace.monomial β n)
      rw [shiftCLM_pow_monomial, hnk, WeightedHardySpace.norm_monomial,
        WeightedHardySpace.norm_monomial] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hM k) (Real.sqrt_nonneg _))
    have hsq : β m ≤ M ^ 2 * β n := by
      calc
        β m = (Real.sqrt (β m)) ^ 2 := (Real.sq_sqrt (IsDiscWeight.nonneg m)).symm
        _ ≤ (M * Real.sqrt (β n)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
        _ = M ^ 2 * β n := by rw [mul_pow, Real.sq_sqrt (IsDiscWeight.nonneg n)]
    exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (IsDiscWeight.nonneg n))

/-- If `β` is an essentially decreasing disc weight, its tail-supremum envelope `supTailWeight β`
is also a disc weight. -/
theorem isDiscWeight_supTailWeight_of_isEssentiallyDecreasing {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : IsEssentiallyDecreasing β) : IsDiscWeight (supTailWeight β) :=
  IsDiscWeight.supTailWeight hβ.bddAbove

/-- When `IsEssentiallyDecreasing β`, `supTailWeight β` is antitone and satisfies
`β n ≤ supTailWeight β n ≤ C * β n` for some `C ≥ 1`. -/
theorem supTailWeight_bounds_of_isEssentiallyDecreasing {β : ℕ → ℝ}
    (hβ : IsEssentiallyDecreasing β) :
    Antitone (supTailWeight β) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, β n ≤ supTailWeight β n ∧ supTailWeight β n ≤ C * β n := by
  obtain ⟨hbdd, C, h1C, hhi⟩ := Complex.isEssentiallyDecreasing_iff_supTailWeight_le.mp hβ
  exact ⟨Complex.antitone_supTailWeight β, C, h1C, fun n ↦ ⟨Complex.le_supTailWeight hbdd n, hhi n⟩⟩

/-- Continuous linear equivalence `H^2(β) ≃L[ℂ] H^2(supTailWeight β)` for an essentially decreasing
disc weight `β`. -/
def supTailWeightEquiv {β : ℕ → ℝ} [IsDiscWeight β] (hβ : IsEssentiallyDecreasing β) :
    let _ : IsDiscWeight (supTailWeight β) := IsDiscWeight.supTailWeight hβ.bddAbove
    WeightedHardySpace β ≃L[ℂ] WeightedHardySpace (supTailWeight β) :=
  WeightedHardySpace.equivSupTailWeight hβ

theorem supTailWeightEquiv_def {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : IsEssentiallyDecreasing β) :
    supTailWeightEquiv hβ = WeightedHardySpace.equivSupTailWeight hβ := rfl

theorem supTailWeightEquiv_apply {β : ℕ → ℝ}
    [IsDiscWeight β] (hβ : IsEssentiallyDecreasing β)
    (f : WeightedHardySpace β) (z : ℂ) :
    let _ : IsDiscWeight (supTailWeight β) := IsDiscWeight.supTailWeight hβ.bddAbove
    supTailWeightEquiv hβ f z = f z := rfl

/-- For every essentially decreasing disc weight `β`, $H^2$ embeds continuously into
$H^2(\beta)$. -/
theorem exists_hardyEmbeddingCLM_of_isEssentiallyDecreasing {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : IsEssentiallyDecreasing β) :
    ∃ T : WeightedHardySpace (fun _ ↦ 1) →L[ℂ] WeightedHardySpace β,
      ∀ f : WeightedHardySpace (fun _ ↦ 1), ∀ z ∈ Metric.ball (0 : ℂ) 1, T f z = f z :=
  (exists_hardyEmbeddingCLM_iff_bddAbove β).mpr hβ.bddAbove

/-! ### Slowly Oscillating Compact-Ratio Characterization -/

private lemma ratio_le_pow_of_step_two {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) {C : ℝ} (h1C : 1 < C)
    (hstep : ∀ m n : ℕ, (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) → β m ≤ C * β n) :
    let γ := Real.log C / Real.log 2
    ∀ ⦃u v : ℕ⦄, 1 ≤ u → u ≤ v →
      β v ≤ C * ((v : ℝ) / (u : ℝ)) ^ γ * β u ∧ β u ≤ C * ((v : ℝ) / (u : ℝ)) ^ γ * β v := by
  intro γ u v hu1 huv
  have hC0 : 0 < C := zero_lt_one.trans h1C
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_pos : 0 < γ := div_pos (Real.log_pos h1C) hlog2
  have h2γ : (2 : ℝ) ^ γ = C := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ hlog2.ne', Real.exp_log hC0]
  have hdyad : ∀ k : ℕ, β (2 ^ k * u) ≤ C ^ k * β u ∧ β u ≤ C ^ k * β (2 ^ k * u) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k_eq : ((2 ^ (k + 1) * u : ℕ) : ℝ) = 2 * ((2 ^ k * u : ℕ) : ℝ) := by
        rw [pow_succ', mul_assoc]; push_cast; ring
      have hs₁ := hstep (2 ^ (k + 1) * u) (2 ^ k * u)
        (by rw [h2k_eq]; linarith [Nat.cast_nonneg (α := ℝ) (2 ^ k * u)]) (by rw [h2k_eq])
      have hs₂ := hstep (2 ^ k * u) (2 ^ (k + 1) * u)
        (by rw [h2k_eq]; linarith) (by rw [h2k_eq]; linarith [Nat.cast_nonneg (α := ℝ) (2 ^ k * u)])
      refine ⟨?_, ?_⟩
      · calc
          β (2 ^ (k + 1) * u) ≤ C * β (2 ^ k * u) := hs₁
          _ ≤ C * (C ^ k * β u) := mul_le_mul_of_nonneg_left ih.1 hC0.le
          _ = C ^ (k + 1) * β u := by rw [pow_succ']; ring
      · calc
          β u ≤ C ^ k * β (2 ^ k * u) := ih.2
          _ ≤ C ^ k * (C * β (2 ^ (k + 1) * u)) :=
            mul_le_mul_of_nonneg_left hs₂ (pow_nonneg hC0.le k)
          _ = C ^ (k + 1) * β (2 ^ (k + 1) * u) := by rw [pow_succ']; ring
  let k : ℕ := Nat.log 2 (v / u)
  have hdiv_pos : 0 < v / u := Nat.div_pos huv hu1
  have hk_lo : 2 ^ k * u ≤ v :=
    (Nat.mul_le_mul_right u (Nat.pow_log_le_self 2 hdiv_pos.ne')).trans (Nat.div_mul_le_self v u)
  have hk_hi : v < 2 * (2 ^ k * u) := by
    have hlt := (Nat.div_lt_iff_lt_mul hu1).mp (Nat.lt_pow_succ_log_self one_lt_two (v / u))
    rwa [pow_succ', mul_assoc] at hlt
  have hlo_r : ((2 ^ k * u : ℕ) : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hk_lo
  have hhi_r : (v : ℝ) ≤ 2 * ((2 ^ k * u : ℕ) : ℝ) := by exact_mod_cast hk_hi.le
  have htop₁ := hstep v (2 ^ k * u) (by linarith [Nat.cast_nonneg (α := ℝ) (2 ^ k * u)]) hhi_r
  have htop₂ := hstep (2 ^ k * u) v (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) v])
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
  have h2k_le_div : ((2 ^ k : ℕ) : ℝ) ≤ (v : ℝ) / (u : ℝ) := by
    rw [le_div_iff₀ hu_pos]; exact_mod_cast hk_lo
  have hCk_le : C ^ k ≤ ((v : ℝ) / (u : ℝ)) ^ γ := by
    calc
      C ^ k = (((2 ^ k : ℕ) : ℝ)) ^ γ := by
        rw [← h2γ, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      _ ≤ ((v : ℝ) / (u : ℝ)) ^ γ := Real.rpow_le_rpow (by positivity) h2k_le_div hγ_pos.le
  refine ⟨?_, ?_⟩
  · calc
      β v ≤ C * β (2 ^ k * u) := htop₁
      _ ≤ C * (C ^ k * β u) := mul_le_mul_of_nonneg_left (hdyad k).1 hC0.le
      _ = C * C ^ k * β u := by ring
      _ ≤ C * ((v : ℝ) / (u : ℝ)) ^ γ * β u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCk_le hC0.le) (hpos u).le
  · calc
      β u ≤ C ^ k * β (2 ^ k * u) := (hdyad k).2
      _ ≤ C ^ k * (C * β v) := mul_le_mul_of_nonneg_left htop₂ (pow_nonneg hC0.le k)
      _ = C * C ^ k * β v := by ring
      _ ≤ C * ((v : ℝ) / (u : ℝ)) ^ γ * β v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCk_le hC0.le) (hpos v).le

/-- Three-way equivalence for a positive sequence `β`: `IsSlowlyOscillating β`, existence of a
locally bounded positive ratio majorant `β m / β n ≤ ρ (m / n)`, and the two-sided form
`(ρ (n / m))⁻¹ ≤ β m / β n ≤ ρ (m / n)`. -/
theorem isSlowlyOscillating_compact_ratio_tfae {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    List.TFAE
      [IsSlowlyOscillating β,
       ∃ ρ : ℝ → ℝ, (∀ t > 0, 0 < ρ t) ∧
         (∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 → BddAbove (ρ '' K)) ∧
         ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → β m / β n ≤ ρ ((m : ℝ) / (n : ℝ)),
       ∃ ρ : ℝ → ℝ, (∀ t > 0, 0 < ρ t) ∧
         (∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 → BddAbove (ρ '' K)) ∧
         ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
           (ρ ((n : ℝ) / (m : ℝ)))⁻¹ ≤ β m / β n ∧ β m / β n ≤ ρ ((m : ℝ) / (n : ℝ))] := by
  tfae_have 1 → 2 := fun hSO ↦ by
    obtain ⟨C, h1C, hstep⟩ := (Complex.isSlowlyOscillating_iff_exists_le_mul hpos).mp hSO
    have hC0 : 0 < C := zero_lt_one.trans h1C
    let γ : ℝ := Real.log C / Real.log 2
    let ρ : ℝ → ℝ := fun t ↦ C * (t ^ γ + t ^ (-γ))
    refine ⟨ρ, fun t ht ↦ mul_pos hC0 (add_pos (Real.rpow_pos_of_pos ht γ)
      (Real.rpow_pos_of_pos ht (-γ))), fun K hK hK_sub ↦ ?_, fun m n hm1 hn1 ↦ ?_⟩
    · have hcont : ContinuousOn ρ K :=
        continuousOn_const.mul ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (hK_sub hx).ne').add
          (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hK_sub hx).ne'))
      exact (hK.image_of_continuousOn hcont).bddAbove
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hdiv_pos : 0 < (m : ℝ) / (n : ℝ) := div_pos hm_pos hn_pos
      rcases le_total n m with hnm | hmn
      · have h1 := (div_le_iff₀ (hpos n)).mpr
          ((ratio_le_pow_of_step_two hpos h1C hstep hn1 hnm).1)
        exact h1.trans (by
          dsimp [ρ]; linarith [mul_nonneg hC0.le (Real.rpow_nonneg hdiv_pos.le (-γ))])
      · have h1 := (div_le_iff₀ (hpos n)).mpr
          ((ratio_le_pow_of_step_two hpos h1C hstep hm1 hmn).2)
        have hinv_eq : ((n : ℝ) / (m : ℝ)) ^ γ = ((m : ℝ) / (n : ℝ)) ^ (-γ) := by
          rw [Real.rpow_neg hdiv_pos.le, ← Real.inv_rpow hdiv_pos.le, inv_div]
        rw [hinv_eq] at h1
        exact h1.trans (by
          dsimp [ρ]; linarith [mul_nonneg hC0.le (Real.rpow_nonneg hdiv_pos.le γ)])
  tfae_have 2 → 3 := fun ⟨ρ, hρ_pos, hρ_cpt, hρ_le⟩ ↦ by
    refine ⟨ρ, hρ_pos, hρ_cpt, fun m n hm1 hn1 ↦ ⟨?_, hρ_le m n hm1 hn1⟩⟩
    simpa only [inv_div] using inv_anti₀ (div_pos (hpos n) (hpos m)) (hρ_le n m hn1 hm1)
  tfae_have 3 → 1 := fun ⟨ρ, _, hρ_cpt, hρ_bd⟩ ↦ by
    have hsub : Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ioi 0 :=
      fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
    obtain ⟨B, hB⟩ := hρ_cpt (Set.Icc (1 / 2 : ℝ) 2) isCompact_Icc hsub
    rw [Complex.isSlowlyOscillating_iff_exists_le_mul hpos]
    refine ⟨max B 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun m n hlo hhi ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · have hm0 : m = 0 := Nat.cast_nonpos.mp (by simpa using hhi : (m : ℝ) ≤ 0)
      subst hm0
      have h1 : 1 ≤ max B 2 := le_trans (by norm_num) (le_max_right B 2)
      nlinarith [hpos 0]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hm1 : 1 ≤ m := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (m : ℝ))
      have hmem : (m : ℝ) / (n : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 :=
        ⟨(le_div_iff₀ hn_pos).mpr (by linarith), (div_le_iff₀ hn_pos).mpr hhi⟩
      have hle_B : β m / β n ≤ B :=
        (hρ_bd m n hm1 hn1).2.trans (hB (Set.mem_image_of_mem ρ hmem))
      exact ((div_le_iff₀ (hpos n)).mp hle_B).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos n).le)
  tfae_finish

/-- A positive sequence `β : ℕ → ℝ` is slowly oscillating iff there exists `ρ : ℝ → ℝ` positive on
`(0, ∞)` and bounded above on every compact subset of `(0, ∞)` such that
`(ρ (n / m))⁻¹ ≤ β m / β n ≤ ρ (m / n)` for all `m, n ≥ 1`. -/
theorem isSlowlyOscillating_iff_exists_compact_ratio_bound {β : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 0 < β n) :
    IsSlowlyOscillating β ↔
      ∃ ρ : ℝ → ℝ, (∀ t > 0, 0 < ρ t) ∧
        (∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 → BddAbove (ρ '' K)) ∧
        ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
          (ρ ((n : ℝ) / (m : ℝ)))⁻¹ ≤ β m / β n ∧ β m / β n ≤ ρ ((m : ℝ) / (n : ℝ)) :=
  (isSlowlyOscillating_compact_ratio_tfae hpos).out 1 3

/-! ### Regularity Relations, Matrix Entries, and Reproducing-Kernel Slow Growth -/

/-- Every positive slowly oscillating sequence has both polynomial decay and polynomial growth. -/
theorem isSlowlyOscillating_imp_decay_and_growth {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hβ : IsSlowlyOscillating β) :
    HasPolynomialDecay β ∧ HasPolynomialGrowth β :=
  hβ.hasPolynomialDecay_and_hasPolynomialGrowth hpos

/-- For every `δ > 0`, `factorialStepWeight δ` is an antitone (hence essentially decreasing) disc
weight satisfying `n ^ (-δ) ≤ factorialStepWeight δ n` for `n ≥ 1`, yet is not slowly
oscillating. -/
theorem factorialStepWeight_separates {δ : ℝ} (hδ : 0 < δ) :
    IsDiscWeight (factorialStepWeight δ) ∧
      Antitone (factorialStepWeight δ) ∧
      IsEssentiallyDecreasing (factorialStepWeight δ) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (-δ) ≤ factorialStepWeight δ n) ∧
      HasPolynomialDecay (factorialStepWeight δ) ∧
      ¬ IsSlowlyOscillating (factorialStepWeight δ) := by
  refine ⟨Complex.isDiscWeight_factorialStepWeight hδ,
    Complex.antitone_factorialStepWeight hδ.le,
    Complex.isEssentiallyDecreasing_factorialStepWeight hδ.le, fun n hn1 ↦ ?_,
    Complex.hasPolynomialDecay_factorialStepWeight hδ,
    Complex.not_isSlowlyOscillating_factorialStepWeight hδ⟩
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp
  · have hex : ∃ k : ℕ, n ≤ (k + 1).factorial :=
      ⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩
    let k := Nat.find hex
    have hk_le : n ≤ (k + 1).factorial := Nat.find_spec hex
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
      have : n ≤ 1 := by simpa [k, hk0] using hk_le
      omega
    have hk_lt : k.factorial < n := by
      have hmin := Nat.find_min hex (m := k - 1) (by omega)
      rw [Nat.sub_add_cancel hk_pos] at hmin; exact not_le.mp hmin
    rw [Complex.factorialStepWeight_of_factorial_lt_of_le δ hk_lt hk_le]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.factorial_pos k))
      (Nat.cast_le.mpr hk_lt.le) (neg_nonpos.mpr hδ.le)

/-- There exist essentially decreasing disc weights with polynomial decay that are not slowly
oscillating. -/
theorem exists_isEssentiallyDecreasing_hasPolynomialDecay_not_isSlowlyOscillating :
    ∃ β : ℕ → ℝ, IsDiscWeight β ∧ IsEssentiallyDecreasing β ∧ HasPolynomialDecay β ∧
      ¬ IsSlowlyOscillating β :=
  Complex.exists_isEssentiallyDecreasing_hasPolynomialDecay_not_isSlowlyOscillating

/-- `dyadicOscillatingWeight` is a bounded (`≤ 1`) slowly oscillating disc weight that is not
essentially decreasing. -/
theorem dyadicOscillatingWeight_separates :
    IsDiscWeight dyadicOscillatingWeight ∧
      (∀ n : ℕ, 0 < dyadicOscillatingWeight n ∧ dyadicOscillatingWeight n ≤ 1) ∧
      BddAbove (Set.range dyadicOscillatingWeight) ∧
      IsSlowlyOscillating dyadicOscillatingWeight ∧
      ¬ IsEssentiallyDecreasing dyadicOscillatingWeight :=
  ⟨Complex.isDiscWeight_dyadicOscillatingWeight,
    fun n ↦ ⟨Complex.dyadicOscillatingWeight_pos n, Complex.dyadicOscillatingWeight_le_one n⟩,
    Complex.bddAbove_range_dyadicOscillatingWeight,
    Complex.isSlowlyOscillating_dyadicOscillatingWeight,
    Complex.not_isEssentiallyDecreasing_dyadicOscillatingWeight⟩

/-- There exist bounded slowly oscillating disc weights that are not essentially decreasing. -/
theorem exists_bddAbove_isSlowlyOscillating_not_isEssentiallyDecreasing :
    ∃ β : ℕ → ℝ, IsDiscWeight β ∧ BddAbove (Set.range β) ∧ IsSlowlyOscillating β ∧
      ¬ IsEssentiallyDecreasing β :=
  Complex.exists_bddAbove_isSlowlyOscillating_not_isEssentiallyDecreasing

/-- Matrix entry formula for `compositionCLM` in the canonical orthonormal basis `hilbertBasis β`
in terms of the `m`-th Taylor coefficient of `φ ^ n` at `0`. -/
theorem compositionCLM_matrix_entry (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ) (m n : ℕ) :
    ⟪WeightedHardySpace.hilbertBasis β m,
        WeightedHardySpace.compositionCLM β hφ hmap (WeightedHardySpace.hilbertBasis β n)⟫_ℂ =
      (Real.sqrt (β m) / Real.sqrt (β n) : ℂ) *
        (iteratedDeriv m (fun z : ℂ ↦ (φ z) ^ n) 0 / (m.factorial : ℂ)) := by
  simpa only [Complex.ofReal_div] using
    WeightedHardySpace.inner_hilbertBasis_compositionCLM β hφ hmap m n

/-- Matrix entry formula for `compositionCLM` in terms of the `m`-th boundary Fourier coefficient
of `φ ^ n ∈ H^2`. -/
theorem compositionCLM_matrix_entry_eq_fourierCoeff (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ) (m n : ℕ) :
    ⟪WeightedHardySpace.hilbertBasis β m,
        WeightedHardySpace.compositionCLM β hφ hmap (WeightedHardySpace.hilbertBasis β n)⟫_ℂ =
      (Real.sqrt (β m) / Real.sqrt (β n) : ℂ) *
        fourierCoeff
          (WeightedHardySpace.hardySpaceIso
            (WeightedHardySpace.compositionCLM (fun _ ↦ 1) hφ
              (WeightedHardySpace.mapsToWeightedHardy_const_one hφ)
              (WeightedHardySpace.monomial (fun _ ↦ 1) n)) :
            MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) m := by
  rw [compositionCLM_matrix_entry β hφ hmap m n, WeightedHardySpace.fourierCoeff_hardySpaceIso,
    WeightedHardySpace.coeff_compositionCLM_monomial]

/-- The reproducing kernels of `WeightedHardySpace β` have *slow growth* if
`‖reproducingKernel β hw‖ ≤ C / (1 - ‖w‖) ^ s` on `Metric.ball (0 : ℂ) 1` for some `C, s > 0`. -/
def HasSlowKernelGrowth (β : ℕ → ℝ) [IsDiscWeight β] : Prop :=
  ∃ C > (0 : ℝ), ∃ s > (0 : ℝ), ∀ (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1),
    ‖WeightedHardySpace.reproducingKernel β hw‖ ≤ C / (1 - ‖w‖) ^ s

theorem hasSlowKernelGrowth_def (β : ℕ → ℝ) [IsDiscWeight β] :
    HasSlowKernelGrowth β = (∃ C > (0 : ℝ), ∃ s > (0 : ℝ),
      ∀ (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1),
        ‖WeightedHardySpace.reproducingKernel β hw‖ ≤ C / (1 - ‖w‖) ^ s) := rfl

@[simp, grind =] theorem hasSlowKernelGrowth_iff {β : ℕ → ℝ} [IsDiscWeight β] :
    HasSlowKernelGrowth β ↔
      ∃ C > (0 : ℝ), ∃ s > (0 : ℝ), ∀ (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1),
        ‖WeightedHardySpace.reproducingKernel β hw‖ ≤ C / (1 - ‖w‖) ^ s := Iff.rfl

/-- A disc weight `β` has polynomial decay if and only if the reproducing kernels of
`WeightedHardySpace β` have slow growth. -/
theorem hasPolynomialDecay_iff_hasSlowKernelGrowth {β : ℕ → ℝ} [IsDiscWeight β] :
    HasPolynomialDecay β ↔ HasSlowKernelGrowth β := by
  rw [hasSlowKernelGrowth_iff, Complex.hasPolynomialDecay_iff_norm_reproducingKernel_le]

/-- Positive witness: `hardyWeight` has slow reproducing-kernel growth. -/
theorem hasSlowKernelGrowth_hardyWeight : HasSlowKernelGrowth hardyWeight := by
  rw [← hasPolynomialDecay_iff_hasSlowKernelGrowth, Complex.hasPolynomialDecay_iff]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn1 ↦ ?_⟩
  rw [one_mul, hardyWeight_apply]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)

/-- Subexponential decay `n ↦ ((2 : ℝ) ^ Nat.sqrt n)⁻¹` is a positive disc weight. -/
theorem isDiscWeight_inv_two_pow_sqrt :
    IsDiscWeight (fun n : ℕ ↦ ((2 : ℝ) ^ Nat.sqrt n)⁻¹) := by
  rw [Complex.isDiscWeight_iff_eventually_pow_le]
  refine ⟨fun _ ↦ by positivity, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega)]; positivity
  · have hlim := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hr0).mpr hr.2)
    obtain ⟨M, _, hM2⟩ := (eventually_ge_atTop 1 |>.and (hlim.eventually_ge_atTop 2)).exists
    have hrM : r ^ M ≤ 1 / 2 := by
      rw [inv_pow] at hM2
      have hmul := mul_le_mul_of_nonneg_right hM2 (pow_nonneg hr0.le M)
      rw [inv_mul_cancel₀ (pow_pos hr0 M).ne'] at hmul; linarith
    filter_upwards [eventually_ge_atTop (M ^ 2)] with n hn
    let k := Nat.sqrt n
    have hMk : M ≤ k := by simpa [k, sq] using Nat.sqrt_le_sqrt hn
    have hkn : M * k ≤ n := (Nat.mul_le_mul_right k hMk).trans (Nat.sqrt_le n)
    calc
      r ^ n ≤ r ^ (M * k) := pow_le_pow_of_le_one hr0.le hr.2.le hkn
      _ = (r ^ M) ^ k := pow_mul r M k
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (pow_nonneg hr0.le M) hrM k
      _ = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]

/-- Negative witness: the subexponential disc weight `n ↦ ((2 : ℝ) ^ Nat.sqrt n)⁻¹` does not have
slow reproducing-kernel growth. -/
theorem not_hasSlowKernelGrowth_inv_two_pow_sqrt :
    @HasSlowKernelGrowth (fun n : ℕ ↦ ((2 : ℝ) ^ Nat.sqrt n)⁻¹) isDiscWeight_inv_two_pow_sqrt →
      False := by
  let hdisc := isDiscWeight_inv_two_pow_sqrt
  intro hslow
  have hdec : HasPolynomialDecay (fun n : ℕ ↦ ((2 : ℝ) ^ Nat.sqrt n)⁻¹) :=
    (@hasPolynomialDecay_iff_hasSlowKernelGrowth _ hdisc).mpr hslow
  obtain ⟨c, hc, α, _, hle⟩ := Complex.hasPolynomialDecay_iff.mp hdec
  obtain ⟨m, hm⟩ := exists_nat_ge α
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (2 * m) one_lt_two
  obtain ⟨k, hk1, hlt⟩ := (eventually_ge_atTop 1 |>.and
    (hlim.eventually (gt_mem_nhds hc))).exists
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk_one
  have hk2_one : (1 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
  have hpow_le : (((k ^ 2 : ℕ) : ℝ)) ^ α ≤ (k : ℝ) ^ (2 * m) := by
    calc
      (((k ^ 2 : ℕ) : ℝ)) ^ α ≤ (((k ^ 2 : ℕ) : ℝ)) ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk2_one hm
      _ = (k : ℝ) ^ (2 * m) := by rw [Real.rpow_natCast, Nat.cast_pow, ← pow_mul]
  have hrpow_ge : ((k : ℝ) ^ (2 * m))⁻¹ ≤ (((k ^ 2 : ℕ) : ℝ)) ^ (-α) := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α) hpow_le
  have hstep := (mul_le_mul_of_nonneg_left hrpow_ge hc.le).trans (hle (k ^ 2) (by nlinarith))
  have hsqrt : Nat.sqrt (k ^ 2) = k := by simp [sq]
  rw [hsqrt] at hstep
  have h1 : (k : ℝ) ^ (2 * m) < c * (2 : ℝ) ^ k := (div_lt_iff₀ (by positivity)).mp hlt
  have h2 : c * (2 : ℝ) ^ k ≤ (k : ℝ) ^ (2 * m) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hstep (pow_nonneg zero_le_two k)) (pow_nonneg hk_pos.le (2 * m))
    have hne1 : (k : ℝ) ^ (2 * m) ≠ 0 := (pow_pos hk_pos (2 * m)).ne'
    have hne2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hne1, hne2] at hmul; linarith
  linarith

end Papers.arxiv_2312_03482
