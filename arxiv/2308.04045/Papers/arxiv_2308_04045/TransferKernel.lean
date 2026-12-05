module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Froyland, Dimitrios Giannakis, Edoardo
   Luna, Joanna Slawinska, "Revealing trends and persistent cycles of non-autonomous systems
   with operator-theoretic techniques: Applications to past and present climate dynamics",
   arXiv:2308.04045 (v1), https://arxiv.org/abs/2308.04045. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2308_04045.DelayEmbedding
public import Papers.arxiv_2308_04045.NonautonomousModels
public import Papers.arxiv_2308_04045.ProjectionReconstruction

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Koopman/Transfer Duality, Variable-Bandwidth Gaussian Kernels, and Spectral Separation

This module formalizes from `arXiv:2308.04045v1` the $L^2(\mu)$ Koopman/transfer adjoint duality,
the data-driven variable-bandwidth Gaussian kernel `S` and Markov transition matrix `P`,
Perron–Frobenius spectral localization and unique stationary distributions, disconnected two-regime
block spectral separation, and an end-to-end pipeline witness connecting all four modules of
`Papers.«arxiv-2308.04045»`.

## Main declarations

- **Koopman/transfer duality**: `transferL2`, `inner_koopmanL2CLM_eq_transferL2`,
  `transferL2_norm_le_one`, `transferL2_eq_koopmanL2CLM_inv`,
  `transferL2_eigenfunction_of_koopman_eigenfunction`,
  `koopmanL2CLM_and_transferL2_modelFPrimeMap_fst`,
  `koopmanL2CLM_and_transferL2_modelFPrimeMap_snd`.
- **Kernel `S` and Markov matrix `P`**: `kthNeighborDist`, `kthNeighborDist_nonneg`,
  `kthNeighborDist_pos_of_injective`, `kernelMatrix`, `kernelMatrix_pos`,
  `rowSum_kernelMatrix_pos`, `kernelMatrix_transpose_eq_self_of_zero`, `transitionMatrix`,
  `transitionMatrix_pos`, `transitionMatrix_mem_rowStochastic`, `transitionMatrix_mulVec_one`,
  `eigenvalue_norm_le_one_of_mem_rowStochastic`, `transitionMatrix_eq_one_of_norm_eq_one`,
  `existsUnique_stationaryDist_transitionMatrix`.
- **Disconnected two-regime blocks**: `fromBlocks_zero_mem_rowStochastic`,
  `eigenvector_fromBlocks_zero_inl`, `eigenvector_fromBlocks_zero_inr`,
  `hasEigenvalue_fromBlocks_zero_iff`, `eq_sum_elim_zero_of_not_hasEigenvalue_snd`,
  `eq_zero_sum_elim_of_not_hasEigenvalue_fst`.
- **Pipeline witness**: `endToEnd_pipeline_witness`.

## Source correspondence (`main.tex`)

- Abstract Koopman/transfer operators (lines 254–256): `transferL2`,
  `inner_koopmanL2CLM_eq_transferL2`, `transferL2_eq_koopmanL2CLM_inv`,
  `transferL2_eigenfunction_of_koopman_eigenfunction`.
- Kernel `S` and Markov matrix `P` (`\eqref{Seqn}`, `\eqref{Peqn}`, lines 265–282):
  `kthNeighborDist`, `kernelMatrix`, `kernelMatrix_transpose_eq_self_of_zero`, `transitionMatrix`,
  `transitionMatrix_mem_rowStochastic`, `transitionMatrix_mulVec_one`,
  `transitionMatrix_eq_one_of_norm_eq_one`, `existsUnique_stationaryDist_transitionMatrix`.
- Disconnected two-regime block separation (lines 377–381): `fromBlocks_zero_mem_rowStochastic`,
  `eigenvector_fromBlocks_zero_inl`, `eigenvector_fromBlocks_zero_inr`,
  `hasEigenvalue_fromBlocks_zero_iff`.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2308_04045

local instance instFactTwoPiPosTK : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOnePosTK : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### 1. Abstract $L^2(\mu)$ Koopman and transfer operators -/

section KoopmanTransfer
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The **$L^2(\mu)$ transfer operator** of a measure-preserving map `f : X → X`, defined as the
Hilbert-space adjoint of `MeasureTheory.koopmanL2CLM f hf`. -/
noncomputable def transferL2 (f : X → X) (hf : MeasurePreserving f μ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ContinuousLinearMap.adjoint (MeasureTheory.koopmanL2CLM f hf)

/-- Definitional unfolding of `transferL2`. -/
lemma transferL2_def (f : X → X) (hf : MeasurePreserving f μ μ) :
    transferL2 f hf = ContinuousLinearMap.adjoint (MeasureTheory.koopmanL2CLM f hf) := by rfl

/-- Hilbert-space adjoint duality: `⟪U_f φ, ψ⟫ = ⟪φ, L_f ψ⟫`. -/
theorem inner_koopmanL2CLM_eq_transferL2 (f : X → X) (hf : MeasurePreserving f μ μ)
    (φ ψ : Lp ℂ 2 μ) : ⟪MeasureTheory.koopmanL2CLM f hf φ, ψ⟫_ℂ = ⟪φ, transferL2 f hf ψ⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right (MeasureTheory.koopmanL2CLM f hf) φ ψ).symm

/-- Adjoint duality in the first slot: `⟪L_f φ, ψ⟫ = ⟪φ, U_f ψ⟫`. -/
theorem inner_transferL2_eq_koopmanL2CLM (f : X → X) (hf : MeasurePreserving f μ μ)
    (φ ψ : Lp ℂ 2 μ) : ⟪transferL2 f hf φ, ψ⟫_ℂ = ⟪φ, MeasureTheory.koopmanL2CLM f hf ψ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left (MeasureTheory.koopmanL2CLM f hf) ψ φ

/-- Operator norm identity `‖transferL2 f hf‖ = ‖MeasureTheory.koopmanL2CLM f hf‖`. -/
theorem transferL2_norm_eq (f : X → X) (hf : MeasurePreserving f μ μ) :
    ‖transferL2 f hf‖ = ‖MeasureTheory.koopmanL2CLM f hf‖ :=
  ContinuousLinearMap.adjoint.norm_map (MeasureTheory.koopmanL2CLM f hf)

/-- The $L^2(\mu)$ transfer operator is a contraction: `‖transferL2 f hf‖ ≤ 1`. -/
theorem transferL2_norm_le_one (f : X → X) (hf : MeasurePreserving f μ μ) : ‖transferL2 f hf‖ ≤ 1 :=
  (transferL2_norm_eq f hf).symm ▸ MeasureTheory.norm_koopmanL2CLM_le f hf

/-- Pointwise norm contraction for `transferL2`: `‖transferL2 f hf φ‖ ≤ ‖φ‖`. -/
theorem norm_transferL2_apply_le (f : X → X) (hf : MeasurePreserving f μ μ) (φ : Lp ℂ 2 μ) :
    ‖transferL2 f hf φ‖ ≤ ‖φ‖ :=
  (ContinuousLinearMap.le_opNorm (transferL2 f hf) φ).trans
    (mul_le_of_le_one_left (norm_nonneg φ) (transferL2_norm_le_one f hf))

/-- The identity map induces the identity transfer operator on `Lp ℂ 2 μ`. -/
@[simp]
theorem transferL2_id :
    transferL2 (id : X → X) (MeasurePreserving.id μ) = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  rw [transferL2_def, MeasureTheory.koopmanL2CLM_id]
  exact ContinuousLinearMap.ext fun φ ↦ ext_inner_right ℂ fun ψ ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]; rfl

/-- Covariant composition law for `transferL2`: `L_{f ∘ g} = L_f ∘ L_g`. -/
theorem transferL2_comp {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) :
    transferL2 (f ∘ g) (hf.comp hg) = (transferL2 f hf).comp (transferL2 g hg) := by
  rw [transferL2_def, MeasureTheory.koopmanL2CLM_comp hf hg, ContinuousLinearMap.adjoint_comp]; rfl

/-- Powers of `transferL2` equal the adjoint of powers of `MeasureTheory.koopmanL2CLM`. -/
theorem transferL2_pow_eq_adjoint_pow (f : X → X) (hf : MeasurePreserving f μ μ) (s : ℕ) :
    transferL2 f hf ^ s = ContinuousLinearMap.adjoint (MeasureTheory.koopmanL2CLM f hf ^ s) := by
  rw [transferL2_def, ← ContinuousLinearMap.star_eq_adjoint, ← star_pow,
    ContinuousLinearMap.star_eq_adjoint]

/-- Multi-step $L^2(\mu)$ adjoint duality: `⟪U_f^s φ, ψ⟫ = ⟪φ, L_f^s ψ⟫`. -/
theorem inner_koopmanL2CLM_pow_eq_transferL2_pow (f : X → X) (hf : MeasurePreserving f μ μ)
    (s : ℕ) (φ ψ : Lp ℂ 2 μ) :
    ⟪(MeasureTheory.koopmanL2CLM f hf ^ s) φ, ψ⟫_ℂ = ⟪φ, (transferL2 f hf ^ s) ψ⟫_ℂ := by
  rw [transferL2_pow_eq_adjoint_pow, ContinuousLinearMap.adjoint_inner_right]

/-- When `f` is `μ`-a.e. inverted by a measure-preserving map `g` (`f ∘ g =ᵐ[μ] id`),
`transferL2 f hf` coincides with `MeasureTheory.koopmanL2CLM g hg`. -/
theorem transferL2_eq_koopmanL2CLM_inv {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    transferL2 f hf = MeasureTheory.koopmanL2CLM g hg :=
  MeasureTheory.continuousLinearMap_adjoint_koopmanL2CLM hf hg hfg

/-- For any measure-preserving map `f` (even non-injective), if `φ` is a square-integrable
Koopman eigenfunction with `‖c‖ = 1`, then `hφ2.toLp φ` is an eigenvector of `transferL2 f hf`
with eigenvalue `star c`. -/
theorem transferL2_eigenfunction_of_koopman_eigenfunction (f : X → X)
    (hf : MeasurePreserving f μ μ) {c : ℂ} {φ : X → ℂ} (hφ : IsKoopmanEigenfunction f μ c φ)
    (hφ2 : MemLp φ 2 μ) (hc : ‖c‖ = 1) :
    transferL2 f hf (hφ2.toLp φ) = star c • hφ2.toLp φ := by
  set u := hφ2.toLp φ; set v := transferL2 f hf u; set w := star c • u
  have hu : MeasureTheory.koopmanL2CLM f hf u = c • u :=
    (MeasureTheory.koopmanL2CLM_toLp_of_isKoopmanEigenfunction f hf hφ hφ2).2
  have hv_le : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg v) (norm_transferL2_apply_le f hf u) 2
  have hw_norm : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by rw [norm_smul, norm_star, hc, one_mul]
  have hinner_vw : ⟪v, w⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    calc ⟪v, w⟫_ℂ = star c * ⟪transferL2 f hf u, u⟫_ℂ := inner_smul_right v u (star c)
      _ = star c * ⟪u, MeasureTheory.koopmanL2CLM f hf u⟫_ℂ := by
          rw [inner_transferL2_eq_koopmanL2CLM]
      _ = (star c * c) * ⟪u, u⟫_ℂ := by rw [hu, inner_smul_right, mul_assoc]
      _ = ((‖c‖ : ℂ) ^ 2) * ((‖u‖ : ℂ) ^ 2) := by
          rw [Complex.star_def, Complex.conj_mul', inner_self_eq_norm_sq_to_K]; simp
      _ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [hc]; norm_num
  have hdiff_sq : ‖v - w‖ ^ 2 ≤ 0 := by
    have hre' := congrArg Complex.re <| show ⟪v - w, v - w⟫_ℂ =
        ⟪v, v⟫_ℂ - ⟪v, w⟫_ℂ - ⟪w, v⟫_ℂ + ⟪w, w⟫_ℂ by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    have hself : ∀ z : Lp ℂ 2 μ, (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 :=
      fun z ↦ inner_self_eq_norm_sq (𝕜 := ℂ) z
    have hvw : (⟪v, w⟫_ℂ).re = ‖u‖ ^ 2 := by rw [hinner_vw, Complex.ofReal_re]
    have hwv : (⟪w, v⟫_ℂ).re = ‖u‖ ^ 2 := by rw [← inner_conj_symm w v, Complex.conj_re, hvw]
    rw [hself (v - w), Complex.add_re, Complex.sub_re, Complex.sub_re, hself v, hself w,
      hvw, hwv] at hre'; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v - w‖, norm_nonneg (v - w)]))

end KoopmanTransfer

section ModelsFFPrime

private lemma memLp_of_continuous_bound {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → ℂ} (hf : Continuous f)
    (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) : MemLp f 2 μ :=
  (memLp_top_of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)).mono_exponent le_top

/-- Multi-step Koopman/transfer duality for Model F on `[0, 1] × AddCircle (2 * π)`. -/
theorem inner_koopmanL2CLM_modelFMap_pow_eq_transferL2_pow (δ c α₁ α₂ : ℝ) (s : ℕ)
    (φ ψ : Lp ℂ 2 (unitIccMeasure.prod AddCircle.haarAddCircle)) :
    ⟪(MeasureTheory.koopmanL2CLM (modelFMap δ c α₁ α₂)
        (measurePreserving_modelFMap δ c α₁ α₂) ^ s) φ, ψ⟫_ℂ =
      ⟪φ, (transferL2 (modelFMap δ c α₁ α₂)
        (measurePreserving_modelFMap δ c α₁ α₂) ^ s) ψ⟫_ℂ :=
  inner_koopmanL2CLM_pow_eq_transferL2_pow _ (measurePreserving_modelFMap δ c α₁ α₂) s φ ψ

/-- Single-step Koopman/transfer duality for Model F. -/
theorem inner_koopmanL2CLM_modelFMap_eq_transferL2 (δ c α₁ α₂ : ℝ)
    (φ ψ : Lp ℂ 2 (unitIccMeasure.prod AddCircle.haarAddCircle)) :
    ⟪MeasureTheory.koopmanL2CLM (modelFMap δ c α₁ α₂)
        (measurePreserving_modelFMap δ c α₁ α₂) φ, ψ⟫_ℂ =
      ⟪φ, transferL2 (modelFMap δ c α₁ α₂) (measurePreserving_modelFMap δ c α₁ α₂) ψ⟫_ℂ :=
  inner_koopmanL2CLM_eq_transferL2 _ (measurePreserving_modelFMap δ c α₁ α₂) φ ψ

/-- Contractivity of the Model F $L^2$ transfer operator. -/
theorem transferL2_modelFMap_norm_le_one (δ c α₁ α₂ : ℝ) :
    ‖transferL2 (modelFMap δ c α₁ α₂) (measurePreserving_modelFMap δ c α₁ α₂)‖ ≤ 1 :=
  transferL2_norm_le_one _ (measurePreserving_modelFMap δ c α₁ α₂)

/-- The Model F observation `modelFObs` lifted to `ℂ` belongs to `L²`. -/
theorem memLp_complex_modelFObs :
    MemLp (fun p ↦ (modelFObs p : ℂ)) 2 (unitIccMeasure.prod AddCircle.haarAddCircle) :=
  memLp_of_continuous_bound _ (Complex.continuous_ofReal.comp continuous_modelFObs) 1 fun p ↦ by
    rw [modelFObs_apply, Complex.norm_real, Real.norm_eq_abs]; exact abs_cosCircle_le_one p.2

/-- The constant observable `1` on `[0, 1] × AddCircle (2 * π)` belongs to `L²`. -/
theorem memLp_const_one_modelF :
    MemLp (fun _ : Set.Icc (0 : ℝ) 1 × AddCircle (2 * Real.pi) ↦ (1 : ℂ)) 2
      (unitIccMeasure.prod AddCircle.haarAddCircle) := memLp_const (1 : ℂ)

/-- Both `koopmanL2CLM` and `transferL2` of `modelFMap` fix the `L²` constant function `1`. -/
theorem koopmanL2CLM_and_transferL2_modelFMap_const_one (δ c α₁ α₂ : ℝ) :
    let u := memLp_const_one_modelF.toLp (fun _ ↦ (1 : ℂ))
    u ≠ 0 ∧ MeasureTheory.koopmanL2CLM (modelFMap δ c α₁ α₂)
        (measurePreserving_modelFMap δ c α₁ α₂) u = u ∧
      transferL2 (modelFMap δ c α₁ α₂) (measurePreserving_modelFMap δ c α₁ α₂) u = u := by
  intro u
  set μ := unitIccMeasure.prod (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))
  have heig : IsKoopmanEigenfunction (modelFMap δ c α₁ α₂) μ 1 (fun _ ↦ 1) :=
    isKoopmanEigenfunction_const_one _ (IsProbabilityMeasure.ne_zero μ)
  have hU := MeasureTheory.koopmanL2CLM_toLp_of_isKoopmanEigenfunction (modelFMap δ c α₁ α₂)
    (measurePreserving_modelFMap δ c α₁ α₂) heig memLp_const_one_modelF
  have hL := transferL2_eigenfunction_of_koopman_eigenfunction (modelFMap δ c α₁ α₂)
    (measurePreserving_modelFMap δ c α₁ α₂) heig memLp_const_one_modelF (by simp)
  rw [one_smul] at hU; rw [star_one, one_smul] at hL; exact ⟨hU.1, hU.2, hL⟩

/-- Square-integrability of `fourier n p.2.1` on Model F' phase space. -/
theorem memLp_modelFPrime_fourier_fst (n : ℤ) :
    MemLp (fun p : Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
        (fourier n p.2.1 : ℂ)) 2
      (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :=
  memLp_of_continuous_bound _ ((fourier n).continuous.comp (continuous_fst.comp continuous_snd))
    1 fun p ↦ by rw [fourier_apply]; exact (Circle.norm_coe _).le

/-- Square-integrability of `fourier n p.2.2` on Model F' phase space. -/
theorem memLp_modelFPrime_fourier_snd (n : ℤ) :
    MemLp (fun p : Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
        (fourier n p.2.2 : ℂ)) 2
      (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :=
  memLp_of_continuous_bound _ ((fourier n).continuous.comp (continuous_snd.comp continuous_snd))
    1 fun p ↦ by rw [fourier_apply]; exact (Circle.norm_coe _).le

/-- For Model F' (whose `fDeltaIcc δ` component is non-injective), `fourier n p.2.1` yields a
nonzero $L^2$ eigenfunction of both `koopmanL2CLM` and `transferL2` with eigenvalues `fourier n α₁`
and `star (fourier n α₁)`. -/
theorem koopmanL2CLM_and_transferL2_modelFPrimeMap_fst (δ α₁ α₂ : ℝ) (n : ℤ) :
    let u := (memLp_modelFPrime_fourier_fst n).toLp
      (fun p : Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (fourier n p.2.1 : ℂ))
    u ≠ 0 ∧ MeasureTheory.koopmanL2CLM (modelFPrimeMap δ α₁ α₂)
        (measurePreserving_modelFPrimeMap δ α₁ α₂) u =
        (fourier n (α₁ : AddCircle (1 : ℝ)) : ℂ) • u ∧
      transferL2 (modelFPrimeMap δ α₁ α₂) (measurePreserving_modelFPrimeMap δ α₁ α₂) u =
        star (fourier n (α₁ : AddCircle (1 : ℝ)) : ℂ) • u := by
  intro u; have heig := isKoopmanEigenfunction_modelFPrimeMap_fst δ α₁ α₂ n
  have hU := MeasureTheory.koopmanL2CLM_toLp_of_isKoopmanEigenfunction (modelFPrimeMap δ α₁ α₂)
    (measurePreserving_modelFPrimeMap δ α₁ α₂) heig (memLp_modelFPrime_fourier_fst n)
  have hL := transferL2_eigenfunction_of_koopman_eigenfunction (modelFPrimeMap δ α₁ α₂)
    (measurePreserving_modelFPrimeMap δ α₁ α₂) heig (memLp_modelFPrime_fourier_fst n)
    (by rw [fourier_apply]; exact Circle.norm_coe _)
  exact ⟨hU.1, hU.2, hL⟩

/-- For Model F', `fourier n p.2.2` yields a nonzero $L^2$ eigenfunction of both `koopmanL2CLM` and
`transferL2` with eigenvalues `fourier n α₂` and `star (fourier n α₂)`. -/
theorem koopmanL2CLM_and_transferL2_modelFPrimeMap_snd (δ α₁ α₂ : ℝ) (n : ℤ) :
    let u := (memLp_modelFPrime_fourier_snd n).toLp
      (fun p : Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (fourier n p.2.2 : ℂ))
    u ≠ 0 ∧ MeasureTheory.koopmanL2CLM (modelFPrimeMap δ α₁ α₂)
        (measurePreserving_modelFPrimeMap δ α₁ α₂) u =
        (fourier n (α₂ : AddCircle (1 : ℝ)) : ℂ) • u ∧
      transferL2 (modelFPrimeMap δ α₁ α₂) (measurePreserving_modelFPrimeMap δ α₁ α₂) u =
        star (fourier n (α₂ : AddCircle (1 : ℝ)) : ℂ) • u := by
  intro u; have heig := isKoopmanEigenfunction_modelFPrimeMap_snd δ α₁ α₂ n
  have hU := MeasureTheory.koopmanL2CLM_toLp_of_isKoopmanEigenfunction (modelFPrimeMap δ α₁ α₂)
    (measurePreserving_modelFPrimeMap δ α₁ α₂) heig (memLp_modelFPrime_fourier_snd n)
  have hL := transferL2_eigenfunction_of_koopman_eigenfunction (modelFPrimeMap δ α₁ α₂)
    (measurePreserving_modelFPrimeMap δ α₁ α₂) heig (memLp_modelFPrime_fourier_snd n)
    (by rw [fourier_apply]; exact Circle.norm_coe _)
  exact ⟨hU.1, hU.2, hL⟩

end ModelsFFPrime

/-! ### 2. Variable-bandwidth Gaussian kernel `S` and Markov transition matrix `P` -/

section KernelAndTransition

/-- Distance from `h i` to its `K`-th nearest neighbor among `{h j : j ≠ i}` (1-indexed for
`K ≥ 1`, returning `0` when `K = 0` or `K ≥ N`). -/
noncomputable def kthNeighborDist {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (i : Fin N) : ℝ :=
  if K = 0 then 0
  else (((Finset.univ.erase i).toList.map (fun j ↦ dist (h i) (h j))).mergeSort (· ≤ ·)).getD
    (K - 1) 0

/-- Definitional unfolding of `kthNeighborDist`. -/
lemma kthNeighborDist_def {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (i : Fin N) : kthNeighborDist h K i = if K = 0 then 0
      else (((Finset.univ.erase i).toList.map (fun j ↦ dist (h i) (h j))).mergeSort
        (· ≤ ·)).getD (K - 1) 0 := by rfl

/-- At `K = 0`, `kthNeighborDist` returns `0`. -/
@[simp] lemma kthNeighborDist_zero {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    kthNeighborDist h 0 i = 0 := by rfl

private lemma length_sortedNeighborDists {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    (((Finset.univ.erase i).toList.map (fun j ↦ dist (h i) (h j))).mergeSort (· ≤ ·)).length =
      N - 1 := by
  rw [List.length_mergeSort, List.length_map, Finset.length_toList,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- Every $K$-th nearest-neighbor distance `kthNeighborDist h K i` is nonnegative. -/
theorem kthNeighborDist_nonneg {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (i : Fin N) : 0 ≤ kthNeighborDist h K i := by
  classical
  rw [kthNeighborDist_def]; split_ifs with hK
  · exact le_rfl
  · set L := ((Finset.univ.erase i).toList.map (fun j ↦ dist (h i) (h j))).mergeSort (· ≤ ·)
    by_cases hlen : K - 1 < L.length
    · rw [show L.getD (K - 1) 0 = L[K - 1] by simp [List.getD, List.getElem?_eq_getElem hlen]]
      have hmem := List.getElem_mem hlen; rw [List.mem_mergeSort, List.mem_map] at hmem
      obtain ⟨j, _, hj⟩ := hmem; exact hj ▸ dist_nonneg
    · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hlen)]

/-- When `h` is injective and `1 ≤ K < N`, every `kthNeighborDist h K i` is strictly positive. -/
theorem kthNeighborDist_pos_of_injective {N d : ℕ} {h : Fin N → EuclideanSpace ℝ (Fin d)}
    (hh : Function.Injective h) {K : ℕ} (hK1 : 1 ≤ K) (hKN : K < N) (i : Fin N) :
    0 < kthNeighborDist h K i := by
  classical
  rw [kthNeighborDist_def, ite_eq_right (Nat.pos_iff_ne_zero.mp hK1)]
  set L := ((Finset.univ.erase i).toList.map (fun j ↦ dist (h i) (h j))).mergeSort (· ≤ ·)
  have hlen : K - 1 < L.length := by rw [length_sortedNeighborDists]; omega
  rw [show L.getD (K - 1) 0 = L[K - 1] by simp [List.getD, List.getElem?_eq_getElem hlen]]
  have hmem := List.getElem_mem hlen; rw [List.mem_mergeSort, List.mem_map] at hmem
  obtain ⟨j, hj_mem, hj_eq⟩ := hmem; rw [Finset.mem_toList, Finset.mem_erase] at hj_mem
  exact hj_eq ▸ dist_pos.mpr (hh.ne hj_mem.1.symm)

/-- Monotonicity of `kthNeighborDist` in `1 ≤ K₁ ≤ K₂ < N`. -/
theorem kthNeighborDist_mono {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d))
    {K₁ K₂ : ℕ} (hK1 : 1 ≤ K₁) (hK12 : K₁ ≤ K₂) (hK2N : K₂ < N) (i : Fin N) :
    kthNeighborDist h K₁ i ≤ kthNeighborDist h K₂ i := by
  classical
  rw [kthNeighborDist_def, kthNeighborDist_def, ite_eq_right (by omega : K₁ ≠ 0),
    ite_eq_right (by omega : K₂ ≠ 0)]
  set L := ((Finset.univ.erase i).toList.map (fun j ↦ dist (h i) (h j))).mergeSort (· ≤ ·)
  have h1 : K₁ - 1 < L.length := by rw [length_sortedNeighborDists]; omega
  have h2 : K₂ - 1 < L.length := by rw [length_sortedNeighborDists]; omega
  simp only [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]
  exact List.sortedLE_mergeSort.monotone_get
    (show (⟨K₁ - 1, h1⟩ : Fin L.length) ≤ ⟨K₂ - 1, h2⟩ by change K₁ - 1 ≤ K₂ - 1; omega)

/-- For `K = 1` and `1 < N`, `kthNeighborDist h 1 i ≤ dist (h i) (h j)` for all `j ≠ i`. -/
theorem kthNeighborDist_one_le_dist {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d))
    (hN : 1 < N) {i j : Fin N} (hij : j ≠ i) : kthNeighborDist h 1 i ≤ dist (h i) (h j) := by
  classical
  rw [kthNeighborDist_def, ite_eq_right (by decide : 1 ≠ 0)]
  set L := ((Finset.univ.erase i).toList.map (fun j ↦ dist (h i) (h j))).mergeSort (· ≤ ·)
  have hlen : 0 < L.length := by rw [length_sortedNeighborDists]; omega
  simp only [Nat.sub_self, List.getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hmem : dist (h i) (h j) ∈ L := by
    rw [List.mem_mergeSort, List.mem_map]
    exact ⟨j, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩), rfl⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem
  exact hk_eq ▸ List.sortedLE_mergeSort.monotone_get
    (show (⟨0, hlen⟩ : Fin L.length) ≤ ⟨k, hk_lt⟩ from Nat.zero_le k)

/-- Variable-bandwidth Gaussian kernel matrix `S` of size `(N - s) × (N - s)`:
`S i j = exp (-‖h_i - h_{j+s}‖² / (bw_i · bw_{j+s}))`. -/
noncomputable def kernelMatrix {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) (bw : Fin N → ℝ) : Matrix (Fin (N - s)) (Fin (N - s)) ℝ :=
  Matrix.of fun i j ↦ Real.exp (- ‖h ⟨i.1, by omega⟩ - h ⟨j.1 + s, by omega⟩‖ ^ 2 /
    (bw ⟨i.1, by omega⟩ * bw ⟨j.1 + s, by omega⟩))

/-- Definitional unfolding of `kernelMatrix`. -/
lemma kernelMatrix_def {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ) (hs : s < N)
    (bw : Fin N → ℝ) : kernelMatrix h s hs bw = Matrix.of fun i j ↦ Real.exp
      (- ‖h ⟨i.1, by omega⟩ - h ⟨j.1 + s, by omega⟩‖ ^ 2 /
        (bw ⟨i.1, by omega⟩ * bw ⟨j.1 + s, by omega⟩)) := by rfl

/-- Entrywise evaluation of `kernelMatrix`. -/
@[simp, grind =] lemma kernelMatrix_apply {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) (bw : Fin N → ℝ) (i j : Fin (N - s)) : kernelMatrix h s hs bw i j = Real.exp
      (- ‖h ⟨i.1, by omega⟩ - h ⟨j.1 + s, by omega⟩‖ ^ 2 /
        (bw ⟨i.1, by omega⟩ * bw ⟨j.1 + s, by omega⟩)) := by rfl

/-- Every entry of `kernelMatrix` is strictly positive. -/
theorem kernelMatrix_pos {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ) (hs : s < N)
    (bw : Fin N → ℝ) (i j : Fin (N - s)) : 0 < kernelMatrix h s hs bw i j := Real.exp_pos _

/-- Under positive bandwidths `∀ k, 0 < bw k`, every entry of `kernelMatrix` is at most `1`. -/
theorem kernelMatrix_le_one_of_pos {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) {bw : Fin N → ℝ} (hbw : ∀ k, 0 < bw k) (i j : Fin (N - s)) :
    kernelMatrix h s hs bw i j ≤ 1 := by
  rw [kernelMatrix_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (mul_pos (hbw _) (hbw _)).le

/-- Under positive bandwidths `∀ k, 0 < bw k`, `kernelMatrix h s hs bw i j = 1` iff
`h ⟨i.1, _⟩ = h ⟨j.1 + s, _⟩`. -/
theorem kernelMatrix_eq_one_iff_of_pos {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) {bw : Fin N → ℝ} (hbw : ∀ k, 0 < bw k) (i j : Fin (N - s)) :
    kernelMatrix h s hs bw i j = 1 ↔ h ⟨i.1, by omega⟩ = h ⟨j.1 + s, by omega⟩ := by
  rw [kernelMatrix_apply, Real.exp_eq_one_iff,
    div_eq_zero_iff.trans (or_iff_left (mul_pos (hbw _) (hbw _)).ne'),
    neg_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Under positive bandwidths `∀ k, 0 < bw k`, `kernelMatrix h s hs bw i j < 1` iff
`h ⟨i.1, _⟩ ≠ h ⟨j.1 + s, _⟩`. -/
theorem kernelMatrix_lt_one_iff_of_pos {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) {bw : Fin N → ℝ} (hbw : ∀ k, 0 < bw k) (i j : Fin (N - s)) :
    kernelMatrix h s hs bw i j < 1 ↔ h ⟨i.1, by omega⟩ ≠ h ⟨j.1 + s, by omega⟩ := by
  rw [lt_iff_le_and_ne, and_iff_right (kernelMatrix_le_one_of_pos h s hs hbw i j), ne_eq,
    kernelMatrix_eq_one_iff_of_pos h s hs hbw i j]

/-- Every row sum of `kernelMatrix` is strictly positive whenever `s < N`. -/
theorem rowSum_kernelMatrix_pos {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) (bw : Fin N → ℝ) (i : Fin (N - s)) :
    0 < ∑ k : Fin (N - s), kernelMatrix h s hs bw i k :=
  Finset.sum_pos (fun k _ ↦ kernelMatrix_pos h s hs bw i k)
    ⟨⟨0, Nat.sub_pos_of_lt hs⟩, Finset.mem_univ _⟩

/-- At lag `s = 0`, `kernelMatrix` is symmetric (`Sᵀ = S`). -/
theorem kernelMatrix_transpose_eq_self_of_zero {N d : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (hs : 0 < N) (bw : Fin N → ℝ) :
    (kernelMatrix h 0 hs bw)ᵀ = kernelMatrix h 0 hs bw := by
  ext i j; simp only [Matrix.transpose_apply, kernelMatrix_apply, Nat.add_zero]
  rw [norm_sub_rev, mul_comm (bw ⟨j.1, _⟩) (bw ⟨i.1, _⟩)]

/-- Row-stochastic Markov transition matrix `P` normalized from `kernelMatrix S`:
`P i j = S i j / ∑ k, S i k`. -/
noncomputable def transitionMatrix {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) (bw : Fin N → ℝ) : Matrix (Fin (N - s)) (Fin (N - s)) ℝ :=
  Matrix.of fun i j ↦ kernelMatrix h s hs bw i j / ∑ k : Fin (N - s), kernelMatrix h s hs bw i k

/-- Definitional unfolding of `transitionMatrix`. -/
lemma transitionMatrix_def {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) (bw : Fin N → ℝ) : transitionMatrix h s hs bw = Matrix.of fun i j ↦
      kernelMatrix h s hs bw i j / ∑ k : Fin (N - s), kernelMatrix h s hs bw i k := by rfl

/-- Entrywise evaluation of `transitionMatrix`. -/
@[simp, grind =] lemma transitionMatrix_apply {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (hs : s < N) (bw : Fin N → ℝ) (i j : Fin (N - s)) : transitionMatrix h s hs bw i j =
      kernelMatrix h s hs bw i j / ∑ k : Fin (N - s), kernelMatrix h s hs bw i k := by rfl

/-- Every entry of `transitionMatrix` is strictly positive. -/
theorem transitionMatrix_pos {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) (bw : Fin N → ℝ) (i j : Fin (N - s)) :
    0 < transitionMatrix h s hs bw i j :=
  div_pos (kernelMatrix_pos h s hs bw i j) (rowSum_kernelMatrix_pos h s hs bw i)

/-- Every row of `transitionMatrix` sums to `1`. -/
theorem transitionMatrix_sum_row {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) (bw : Fin N → ℝ) (i : Fin (N - s)) :
    ∑ j : Fin (N - s), transitionMatrix h s hs bw i j = 1 := by
  simp only [transitionMatrix_apply, ← Finset.sum_div]
  exact div_self (rowSum_kernelMatrix_pos h s hs bw i).ne'

/-- `transitionMatrix h s hs bw` belongs to `Matrix.rowStochastic ℝ (Fin (N - s))`. -/
theorem transitionMatrix_mem_rowStochastic {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (hs : s < N) (bw : Fin N → ℝ) :
    transitionMatrix h s hs bw ∈ Matrix.rowStochastic ℝ (Fin (N - s)) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ (transitionMatrix_pos h s hs bw i j).le, transitionMatrix_sum_row h s hs bw⟩

/-- Constant vectors are fixed by `transitionMatrix`: `P *ᵥ 1 = 1`. -/
theorem transitionMatrix_mulVec_one {N d : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (hs : s < N) (bw : Fin N → ℝ) : transitionMatrix h s hs bw *ᵥ 1 = 1 :=
  Matrix.one_vecMul_of_mem_rowStochastic (transitionMatrix_mem_rowStochastic h s hs bw)

/-- Every complex eigenvalue `μ` of a finite row-stochastic real matrix satisfies `‖μ‖ ≤ 1`. -/
theorem eigenvalue_norm_le_one_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ Matrix.rowStochastic ℝ ι) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hMv : (M.map Complex.ofReal) *ᵥ v = μ • v) : ‖μ‖ ≤ 1 := by
  have h1 : M *ᵥ (1 : ι → ℝ) ≤ (1 : ℝ) • (1 : ι → ℝ) := fun i ↦ by
    rw [Matrix.one_vecMul_of_mem_rowStochastic hM, one_smul]
  exact Matrix.norm_le_of_mulVec_le_smul (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hM)
    (fun _ ↦ zero_lt_one) h1 hv hMv

/-- By Perron–Frobenius for strictly positive matrices, `1` is the unique complex eigenvalue of
`transitionMatrix` on the unit circle (`‖μ‖ = 1 → μ = 1`). -/
theorem transitionMatrix_eq_one_of_norm_eq_one {N d : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin d)) {s : ℕ} (hs : s < N) (bw : Fin N → ℝ)
    {μ : ℂ} {v : Fin (N - s) → ℂ} (hv : v ≠ 0)
    (hPv : ((transitionMatrix h s hs bw).map Complex.ofReal) *ᵥ v = μ • v) (hμ : ‖μ‖ = 1) :
    μ = 1 := by
  have h1 : transitionMatrix h s hs bw *ᵥ (1 : Fin (N - s) → ℝ) =
      (1 : ℝ) • (1 : Fin (N - s) → ℝ) := by rw [transitionMatrix_mulVec_one, one_smul]
  simpa using Matrix.eq_of_norm_eq_of_mulVec_eq_smul
    (transitionMatrix_pos h s hs bw) (fun _ ↦ zero_lt_one) h1 hv hPv hμ

/-- Every eigenvalue `μ ≠ 1` of `transitionMatrix` satisfies `‖μ‖ < 1`. -/
theorem norm_lt_one_of_ne_one_transitionMatrix {N d : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin d)) {s : ℕ} (hs : s < N) (bw : Fin N → ℝ)
    {μ : ℂ} {v : Fin (N - s) → ℂ} (hv : v ≠ 0)
    (hPv : ((transitionMatrix h s hs bw).map Complex.ofReal) *ᵥ v = μ • v) (hμ : μ ≠ 1) :
    ‖μ‖ < 1 :=
  lt_of_le_of_ne (eigenvalue_norm_le_one_of_mem_rowStochastic
    (transitionMatrix_mem_rowStochastic h s hs bw) hv hPv)
    (fun heq ↦ hμ (transitionMatrix_eq_one_of_norm_eq_one h hs bw hv hPv heq))

/-- Any stationary probability distribution `π` of `transitionMatrix` is strictly positive
everywhere (`∀ i, 0 < π i`). -/
theorem stationaryDist_pos_of_transitionMatrix {N d : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin d)) {s : ℕ} (hs : s < N) (bw : Fin N → ℝ)
    {π : Fin (N - s) → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (hπ_stat : π ᵥ* transitionMatrix h s hs bw = π) (i : Fin (N - s)) : 0 < π i := by
  have hne : π ≠ 0 := fun h0 ↦ by simp [h0] at hπ_sum
  have hPT : ∀ j k, 0 < (transitionMatrix h s hs bw)ᵀ j k :=
    fun j k ↦ transitionMatrix_pos h s hs bw k j
  exact Matrix.pos_of_mulVec_eq_smul hPT hπ_nonneg hne
    (by rw [Matrix.mulVec_transpose, hπ_stat, one_smul]) i

/-- Existence and uniqueness of the stationary probability distribution `π` (`π ᵥ* P = π`) of
`transitionMatrix` whenever `s < N`. -/
theorem existsUnique_stationaryDist_transitionMatrix {N d : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin d)) {s : ℕ} (hs : s < N) (bw : Fin N → ℝ) :
    ∃! π : Fin (N - s) → ℝ,
      (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* transitionMatrix h s hs bw = π := by
  let P := transitionMatrix h s hs bw
  have hPT_pos : ∀ i j, 0 < Pᵀ i j := fun i j ↦ transitionMatrix_pos h s hs bw j i
  obtain ⟨r, -, w, hw_pos, hw_eig⟩ := Matrix.exists_mulVec_eq_smul_of_pos hPT_pos
  have hw_sum_pos : 0 < ∑ i, w i :=
    Finset.sum_pos (fun i _ ↦ hw_pos i) ⟨⟨0, Nat.sub_pos_of_lt hs⟩, Finset.mem_univ _⟩
  have hsum_eq : ∑ i, (Pᵀ *ᵥ w) i = ∑ i, w i := by
    have hdot := Matrix.dotProduct_mulVec (1 : Fin (N - s) → ℝ) Pᵀ w
    have h1P : (1 : Fin (N - s) → ℝ) ᵥ* Pᵀ = 1 := by
      rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      exact transitionMatrix_mulVec_one h s hs bw
    rw [h1P] at hdot; simpa [dotProduct] using hdot
  have hr : r = 1 := mul_right_cancel₀ hw_sum_pos.ne' <| by
    calc r * ∑ i, w i = ∑ i, (r • w) i := by
            simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      _ = ∑ i, (Pᵀ *ᵥ w) i := by rw [hw_eig]
      _ = 1 * ∑ i, w i := by rw [hsum_eq, one_mul]
  let π₀ : Fin (N - s) → ℝ := (∑ i, w i)⁻¹ • w
  have hπ₀_pos : ∀ i, 0 < π₀ i := fun i ↦ mul_pos (inv_pos.mpr hw_sum_pos) (hw_pos i)
  have hπ₀_sum : ∑ i, π₀ i = 1 := by
    simp only [π₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hw_sum_pos.ne'
  have hπ₀_stat : π₀ ᵥ* P = π₀ := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_smul, hw_eig, hr, one_smul]
  refine ⟨π₀, ⟨fun i ↦ (hπ₀_pos i).le, hπ₀_sum, hπ₀_stat⟩, fun π ⟨_, hπ_sum, hπ_stat⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := Matrix.exists_eq_smul_of_mulVec_eq_smul hPT_pos hπ₀_pos
    (by rw [Matrix.mulVec_transpose, hπ₀_stat, one_smul])
    (by rw [Matrix.mulVec_transpose, hπ_stat, one_smul])
  have hc1 : c = 1 := by
    have hsum := congrArg (fun u : Fin (N - s) → ℝ ↦ ∑ i, u i) hc
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ₀_sum, hπ_sum, mul_one] at hsum
    exact hsum.symm
  rw [hc, hc1, one_smul]

end KernelAndTransition

/-! ### 3. Disconnected two-regime block spectral separation -/

section DisconnectedBlocks

/-- `Matrix.fromBlocks P₁ 0 0 P₂` preserves row-stochasticity on `ι₁ ⊕ ι₂`. -/
theorem fromBlocks_zero_mem_rowStochastic {R ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {P₁ : Matrix ι₁ ι₁ R} {P₂ : Matrix ι₂ ι₂ R}
    (hP₁ : P₁ ∈ Matrix.rowStochastic R ι₁) (hP₂ : P₂ ∈ Matrix.rowStochastic R ι₂) :
    Matrix.fromBlocks P₁ 0 0 P₂ ∈ Matrix.rowStochastic R (ι₁ ⊕ ι₂) := by
  refine Matrix.mem_rowStochastic.mpr ⟨fun i j ↦ ?_, ?_⟩
  · rcases i with i | i <;> rcases j with j | j <;>
      [exact Matrix.nonneg_of_mem_rowStochastic hP₁; simp; simp;
        exact Matrix.nonneg_of_mem_rowStochastic hP₂]
  · rw [Matrix.fromBlocks_mulVec, show ((1 : ι₁ ⊕ ι₂ → R) ∘ Sum.inl) = 1 from rfl,
      show ((1 : ι₁ ⊕ ι₂ → R) ∘ Sum.inr) = 1 from rfl, Matrix.zero_mulVec, Matrix.zero_mulVec,
      add_zero, zero_add, Matrix.one_vecMul_of_mem_rowStochastic hP₁,
      Matrix.one_vecMul_of_mem_rowStochastic hP₂]; ext (i | i) <;> rfl

private lemma fromBlocks_zero_mulVec_elim {R ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [NonUnitalNonAssocSemiring R] (A₁ : Matrix ι₁ ι₁ R) (A₂ : Matrix ι₂ ι₂ R)
    (v₁ : ι₁ → R) (v₂ : ι₂ → R) :
    (Matrix.fromBlocks A₁ 0 0 A₂) *ᵥ Sum.elim v₁ v₂ = Sum.elim (A₁ *ᵥ v₁) (A₂ *ᵥ v₂) := by
  rw [Matrix.fromBlocks_mulVec, show (Sum.elim v₁ v₂ ∘ Sum.inl) = v₁ from rfl,
    show (Sum.elim v₁ v₂ ∘ Sum.inr) = v₂ from rfl, Matrix.zero_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add]

private lemma fromBlocks_zero_mulVec_inl {R ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [NonUnitalNonAssocSemiring R] (A₁ : Matrix ι₁ ι₁ R) (A₂ : Matrix ι₂ ι₂ R) (v₁ : ι₁ → R) :
    (Matrix.fromBlocks A₁ 0 0 A₂) *ᵥ Sum.elim v₁ (0 : ι₂ → R) =
      Sum.elim (A₁ *ᵥ v₁) (0 : ι₂ → R) := by simpa using fromBlocks_zero_mulVec_elim A₁ A₂ v₁ 0

private lemma fromBlocks_zero_mulVec_inr {R ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [NonUnitalNonAssocSemiring R] (A₁ : Matrix ι₁ ι₁ R) (A₂ : Matrix ι₂ ι₂ R) (v₂ : ι₂ → R) :
    (Matrix.fromBlocks A₁ 0 0 A₂) *ᵥ Sum.elim (0 : ι₁ → R) v₂ =
      Sum.elim (0 : ι₁ → R) (A₂ *ᵥ v₂) := by simpa using fromBlocks_zero_mulVec_elim A₁ A₂ 0 v₂

private lemma fromBlocks_zero_map_ofReal {ι₁ ι₂ : Type*} (P₁ : Matrix ι₁ ι₁ ℝ)
    (P₂ : Matrix ι₂ ι₂ ℝ) : (Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal =
      Matrix.fromBlocks (P₁.map Complex.ofReal) 0 0 (P₂.map Complex.ofReal) := by
  rw [Matrix.fromBlocks_map]; simp

private lemma sum_elim_smul {R S ι₁ ι₂ : Type*} [SMul R S] (c : R) (v₁ : ι₁ → S)
    (v₂ : ι₂ → S) : c • Sum.elim v₁ v₂ = Sum.elim (c • v₁) (c • v₂) := by ext (i | i) <;> rfl

/-- Regime-1 eigenvector embedding for `Matrix.fromBlocks P₁ 0 0 P₂`. -/
theorem eigenvector_fromBlocks_zero_inl {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P₁ : Matrix ι₁ ι₁ ℝ} (P₂ : Matrix ι₂ ι₂ ℝ) {μ : ℂ} {v₁ : ι₁ → ℂ}
    (hv₁ : (P₁.map Complex.ofReal) *ᵥ v₁ = μ • v₁) :
    ((Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal) *ᵥ Sum.elim v₁ (0 : ι₂ → ℂ) =
      μ • Sum.elim v₁ (0 : ι₂ → ℂ) := by
  rw [fromBlocks_zero_map_ofReal, fromBlocks_zero_mulVec_inl, hv₁, sum_elim_smul, smul_zero]

/-- Regime-2 eigenvector embedding for `Matrix.fromBlocks P₁ 0 0 P₂`. -/
theorem eigenvector_fromBlocks_zero_inr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P₁ : Matrix ι₁ ι₁ ℝ) {P₂ : Matrix ι₂ ι₂ ℝ} {μ : ℂ} {v₂ : ι₂ → ℂ}
    (hv₂ : (P₂.map Complex.ofReal) *ᵥ v₂ = μ • v₂) :
    ((Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal) *ᵥ Sum.elim (0 : ι₁ → ℂ) v₂ =
      μ • Sum.elim (0 : ι₁ → ℂ) v₂ := by
  rw [fromBlocks_zero_map_ofReal, fromBlocks_zero_mulVec_inr, hv₂, sum_elim_smul, smul_zero]

private lemma fromBlocks_eigvec_split {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P₁ : Matrix ι₁ ι₁ ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {μ : ℂ} {v : ι₁ ⊕ ι₂ → ℂ}
    (hv : ((Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal) *ᵥ v = μ • v) :
    (P₁.map Complex.ofReal) *ᵥ (v ∘ Sum.inl) = μ • (v ∘ Sum.inl) ∧
      (P₂.map Complex.ofReal) *ᵥ (v ∘ Sum.inr) = μ • (v ∘ Sum.inr) := by
  have hsplit : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [hsplit, fromBlocks_zero_map_ofReal, fromBlocks_zero_mulVec_elim, sum_elim_smul] at hv
  exact ⟨by ext i; simpa using congrFun hv (Sum.inl i),
    by ext i; simpa using congrFun hv (Sum.inr i)⟩

/-- Existence of a nonzero eigenvector for `μ` on `Matrix.fromBlocks P₁ 0 0 P₂` splits into an
eigenvector for `P₁` or for `P₂`. -/
theorem exists_mulVec_eq_smul_fromBlocks_zero_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P₁ : Matrix ι₁ ι₁ ℝ) (P₂ : Matrix ι₂ ι₂ ℝ) (μ : ℂ) :
    (∃ v : ι₁ ⊕ ι₂ → ℂ, v ≠ 0 ∧
        ((Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal) *ᵥ v = μ • v) ↔
      (∃ v₁ : ι₁ → ℂ, v₁ ≠ 0 ∧ (P₁.map Complex.ofReal) *ᵥ v₁ = μ • v₁) ∨
        (∃ v₂ : ι₂ → ℂ, v₂ ≠ 0 ∧ (P₂.map Complex.ofReal) *ᵥ v₂ = μ • v₂) := by
  constructor
  · rintro ⟨v, hv0, hv⟩; obtain ⟨h1, h2⟩ := fromBlocks_eigvec_split hv
    by_cases hv1 : v ∘ Sum.inl = 0
    · refine Or.inr ⟨v ∘ Sum.inr, fun hv2 ↦ hv0 ?_, h2⟩
      ext x; rcases x with i | i <;> [exact congrFun hv1 i; exact congrFun hv2 i]
    · exact Or.inl ⟨v ∘ Sum.inl, hv1, h1⟩
  · rintro (⟨v₁, hv₁0, hv₁⟩ | ⟨v₂, hv₂0, hv₂⟩)
    · exact ⟨Sum.elim v₁ 0, fun h0 ↦ hv₁0 (by ext i; simpa using congrFun h0 (Sum.inl i)),
        eigenvector_fromBlocks_zero_inl P₂ hv₁⟩
    · exact ⟨Sum.elim 0 v₂, fun h0 ↦ hv₂0 (by ext i; simpa using congrFun h0 (Sum.inr i)),
        eigenvector_fromBlocks_zero_inr P₁ hv₂⟩

/-- `μ : ℂ` is an eigenvalue of `(Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal` if and only
if it is an eigenvalue of `P₁.map Complex.ofReal` or of `P₂.map Complex.ofReal`. -/
theorem hasEigenvalue_fromBlocks_zero_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (P₁ : Matrix ι₁ ι₁ ℝ) (P₂ : Matrix ι₂ ι₂ ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue ((Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal).toLin' μ ↔
      Module.End.HasEigenvalue (P₁.map Complex.ofReal).toLin' μ ∨
        Module.End.HasEigenvalue (P₂.map Complex.ofReal).toLin' μ := by
  simp only [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  exact exists_mulVec_eq_smul_fromBlocks_zero_iff P₁ P₂ μ

/-- If `μ` is not an eigenvalue of `P₂.map Complex.ofReal`, every `μ`-eigenvector of
`Matrix.fromBlocks P₁ 0 0 P₂` vanishes on the second regime. -/
theorem eq_sum_elim_zero_of_not_hasEigenvalue_snd {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {P₁ : Matrix ι₁ ι₁ ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {μ : ℂ}
    (hnot : ¬ Module.End.HasEigenvalue (P₂.map Complex.ofReal).toLin' μ) {v : ι₁ ⊕ ι₂ → ℂ}
    (hv : ((Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal) *ᵥ v = μ • v) :
    v = Sum.elim (v ∘ Sum.inl) (0 : ι₂ → ℂ) := by
  have h0 : v ∘ Sum.inr = 0 := by
    by_contra hne; apply hnot
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨v ∘ Sum.inr, hne, (fromBlocks_eigvec_split hv).2⟩
  ext x; rcases x with i | i <;> [rfl; exact congrFun h0 i]

/-- If `μ` is not an eigenvalue of `P₁.map Complex.ofReal`, every `μ`-eigenvector of
`Matrix.fromBlocks P₁ 0 0 P₂` vanishes on the first regime. -/
theorem eq_zero_sum_elim_of_not_hasEigenvalue_fst {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] {P₁ : Matrix ι₁ ι₁ ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {μ : ℂ}
    (hnot : ¬ Module.End.HasEigenvalue (P₁.map Complex.ofReal).toLin' μ) {v : ι₁ ⊕ ι₂ → ℂ}
    (hv : ((Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal) *ᵥ v = μ • v) :
    v = Sum.elim (0 : ι₁ → ℂ) (v ∘ Sum.inr) := by
  have h0 : v ∘ Sum.inl = 0 := by
    by_contra hne; apply hnot
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨v ∘ Sum.inl, hne, (fromBlocks_eigvec_split hv).1⟩
  ext x; rcases x with i | i <;> [exact congrFun h0 i; rfl]

/-- Regime-1 adjoint eigenvector localization for `Matrix.fromBlocks P₁ 0 0 P₂`. -/
theorem conjTranspose_eigenvector_fromBlocks_zero_inl {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P₁ : Matrix ι₁ ι₁ ℝ} (P₂ : Matrix ι₂ ι₂ ℝ) {μ : ℂ} {v₁' : ι₁ → ℂ}
    (hv₁' : (P₁.map Complex.ofReal)ᴴ *ᵥ v₁' = star μ • v₁') :
    ((Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal)ᴴ *ᵥ Sum.elim v₁' (0 : ι₂ → ℂ) =
      star μ • Sum.elim v₁' (0 : ι₂ → ℂ) := by
  rw [fromBlocks_zero_map_ofReal, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_zero, fromBlocks_zero_mulVec_inl, hv₁', sum_elim_smul, smul_zero]

/-- Regime-2 adjoint eigenvector localization for `Matrix.fromBlocks P₁ 0 0 P₂`. -/
theorem conjTranspose_eigenvector_fromBlocks_zero_inr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P₁ : Matrix ι₁ ι₁ ℝ) {P₂ : Matrix ι₂ ι₂ ℝ} {μ : ℂ} {v₂' : ι₂ → ℂ}
    (hv₂' : (P₂.map Complex.ofReal)ᴴ *ᵥ v₂' = star μ • v₂') :
    ((Matrix.fromBlocks P₁ 0 0 P₂).map Complex.ofReal)ᴴ *ᵥ Sum.elim (0 : ι₁ → ℂ) v₂' =
      star μ • Sum.elim (0 : ι₁ → ℂ) v₂' := by
  rw [fromBlocks_zero_map_ofReal, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_zero, fromBlocks_zero_mulVec_inr, hv₂', sum_elim_smul, smul_zero]

end DisconnectedBlocks

/-! ### 4. End-to-end pipeline intended-domain witness -/

section PipelineWitness

/-- A 6-point frequency-switching trajectory in `ℝ³`: a 3-point lag-1 burst along
`gammaCurve (π / 6)` (`0, 1, 2`) followed by a 3-point lag-1 burst along `gammaCurve (π / 3)`
(`3, 4, 5`). -/
noncomputable def burstTrajectory (i : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  if i.1 < 3 then gammaCurve (Real.pi / 6) ((i.1 : ℝ) * (Real.pi / 6))
  else gammaCurve (Real.pi / 3) (((i.1 - 3 : ℕ) : ℝ) * (Real.pi / 3))

/-- The 6 × 3 real trajectory-observation matrix associated with `burstTrajectory`. -/
noncomputable def burstObsMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i k ↦ burstTrajectory i k

/-- Two-regime disconnected `3 × 3` rotation-perturbation block matrix (`π / 6` and `π / 3`). -/
noncomputable def burstBlockMatrix : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (witnessMatrix (Real.pi / 6)) 0 0 (witnessMatrix (Real.pi / 3))

/-- Canonical equivalence `Fin 3 ⊕ Fin 3 ≃ Fin 6` embedding block eigenvectors into `Fin 6`. -/
def burstSumEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv (m := 3) (n := 3)

/-- Right eigenvectors of `burstBlockMatrix` reindexed to `Fin 6` via `burstSumEquiv`. -/
def burstBlockRightVec : Fin 3 ⊕ Fin 3 → Fin 6 → ℂ
  | Sum.inl j => Sum.elim (witnessRightVec j) (0 : Fin 3 → ℂ) ∘ burstSumEquiv.symm
  | Sum.inr j => Sum.elim (0 : Fin 3 → ℂ) (witnessRightVec j) ∘ burstSumEquiv.symm

/-- Adjoint eigenvectors of `burstBlockMatrix` reindexed to `Fin 6` via `burstSumEquiv`. -/
noncomputable def burstBlockLeftVec : Fin 3 ⊕ Fin 3 → Fin 6 → ℂ
  | Sum.inl j => Sum.elim (witnessLeftVec j) (0 : Fin 3 → ℂ) ∘ burstSumEquiv.symm
  | Sum.inr j => Sum.elim (0 : Fin 3 → ℂ) (witnessLeftVec j) ∘ burstSumEquiv.symm

private lemma burst_disjoint_ranges :
    Disjoint (Set.range (gammaCurve (Real.pi / 6))) (Set.range (gammaCurve (Real.pi / 3))) :=
  disjoint_range_gammaCurve_of_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])

/-- Injectivity of `burstTrajectory` via `injOn_gammaCurve_Ico` and
`disjoint_range_gammaCurve_of_Icc`. -/
theorem burstTrajectory_injective : Function.Injective burstTrajectory := by
  have hinj1 := injOn_gammaCurve_Ico (by rw [Real.sin_pi_div_six]; norm_num)
  have hinj2 := injOn_gammaCurve_Ico (by rw [Real.sin_pi_div_three]; positivity)
  have hico : ∀ (m : ℕ) (c : ℝ), m ≤ 2 → 0 < c → c ≤ Real.pi / 3 →
      (m : ℝ) * c ∈ Set.Ico 0 (2 * Real.pi) := fun m c hm hc0 hc ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) hc0.le,
      by nlinarith [show (m : ℝ) ≤ 2 from by exact_mod_cast hm, Real.pi_pos]⟩
  intro i j hij; by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
  · dsimp only [burstTrajectory] at hij; rw [ite_eq_left hi, ite_eq_left hj] at hij
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (div_pos Real.pi_pos (by norm_num)).ne'
      (hinj1 (hico i.1 _ (by omega) (by positivity) (by linarith [Real.pi_pos]))
        (hico j.1 _ (by omega) (by positivity) (by linarith [Real.pi_pos])) hij)))
  · dsimp only [burstTrajectory] at hij; rw [ite_eq_left hi, ite_eq_right hj] at hij
    exact absurd ⟨_, hij.symm⟩ (Set.disjoint_left.mp burst_disjoint_ranges ⟨_, rfl⟩)
  · dsimp only [burstTrajectory] at hij; rw [ite_eq_right hi, ite_eq_left hj] at hij
    exact absurd ⟨_, hij⟩ (Set.disjoint_left.mp burst_disjoint_ranges ⟨_, rfl⟩)
  · dsimp only [burstTrajectory] at hij; rw [ite_eq_right hi, ite_eq_right hj] at hij
    have hsub : i.1 - 3 = j.1 - 3 := Nat.cast_injective (mul_right_cancel₀
      (div_pos Real.pi_pos (by norm_num)).ne' (hinj2 (hico _ _ (by omega) (by positivity) le_rfl)
        (hico _ _ (by omega) (by positivity) le_rfl) hij))
    exact Fin.ext (by omega)

private lemma conjInner_e6 (u₁ u₂ v₁ v₂ : Fin 3 → ℂ) :
    conjInner (Sum.elim u₁ u₂ ∘ burstSumEquiv.symm)
        (Sum.elim v₁ v₂ ∘ burstSumEquiv.symm) = conjInner u₁ v₁ + conjInner u₂ v₂ := by
  simp only [conjInner_def, Function.comp_apply]
  rw [Fintype.sum_equiv burstSumEquiv.symm _
      (fun x ↦ star (Sum.elim u₁ u₂ x) * Sum.elim v₁ v₂ x) fun _ ↦ rfl,
    Fintype.sum_sum_type]; rfl

/-- Biorthonormality of `(burstBlockRightVec, burstBlockLeftVec)`. -/
theorem burstBlock_isBiorthonormal :
    IsBiorthonormal Finset.univ burstBlockRightVec burstBlockLeftVec := by
  rw [isBiorthonormal_def]
  intro a _ b _; rcases a with i | i <;> rcases b with j | j <;>
    simp only [burstBlockLeftVec, burstBlockRightVec, conjInner_e6, conjInner_zero_left,
      conjInner_zero_right, add_zero, zero_add]
  · simpa using
      (isBiorthonormal_def _ _ _).mp witness_isBiorthonormal i (Finset.mem_univ i)
        j (Finset.mem_univ j)
  · simp
  · simp
  · simpa using
      (isBiorthonormal_def _ _ _).mp witness_isBiorthonormal i (Finset.mem_univ i)
        j (Finset.mem_univ j)

private lemma witnessRightVec_entry (j m : Fin 3) : witnessRightVec j m = match j, m with
    | 0, 0 => 1 | 0, _ => 0 | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => -Complex.I
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => Complex.I := by fin_cases j <;> fin_cases m <;> rfl

private lemma witnessLeftVec_entry (j m : Fin 3) : witnessLeftVec j m = match j, m with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 / 2 | 1, 2 => -(Complex.I / 2)
    | 2, 0 => 0 | 2, 1 => 1 / 2 | 2, 2 => Complex.I / 2 := by fin_cases j <;> fin_cases m <;> rfl

private lemma burstBlock_isConjClosedPair_of_inv (s : Finset (Fin 3 ⊕ Fin 3))
    (hs : ∀ a ∈ s, Equiv.sumCongr (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (1 : Fin 3) 2) a ∈ s) :
    IsConjClosedPair s burstBlockRightVec burstBlockLeftVec := by
  rw [isConjClosedPair_def]
  let σ := Equiv.sumCongr (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (1 : Fin 3) 2)
  have hr : ∀ j, witnessRightVec (Equiv.swap (1 : Fin 3) 2 j) = star ∘ witnessRightVec j :=
    fun j ↦ by ext m; fin_cases j <;> fin_cases m <;>
      simp [Equiv.swap_apply_def, witnessRightVec_entry]
  have hl : ∀ j, witnessLeftVec (Equiv.swap (1 : Fin 3) 2 j) = star ∘ witnessLeftVec j :=
    fun j ↦ by ext m; fin_cases j <;> fin_cases m <;>
      simp [Equiv.swap_apply_def, witnessLeftVec_entry, map_ofNat, neg_div]
  refine ⟨σ, hs, fun a _ ↦ ?_, fun a _ ↦ ?_⟩
  · rcases a with j | j <;> simp [σ]
  · rcases a with j | j <;> refine ⟨funext fun m ↦ ?_, funext fun m ↦ ?_⟩
    · simp only [σ, Equiv.sumCongr_apply, Sum.map_inl, burstBlockRightVec, Function.comp_apply]
      cases burstSumEquiv.symm m with | inl k => simp [congrFun (hr j) k] | inr k => simp
    · simp only [σ, Equiv.sumCongr_apply, Sum.map_inl, burstBlockLeftVec, Function.comp_apply]
      cases burstSumEquiv.symm m with | inl k => simp [congrFun (hl j) k] | inr k => simp
    · simp only [σ, Equiv.sumCongr_apply, Sum.map_inr, burstBlockRightVec, Function.comp_apply]
      cases burstSumEquiv.symm m with | inl k => simp | inr k => simp [congrFun (hr j) k]
    · simp only [σ, Equiv.sumCongr_apply, Sum.map_inr, burstBlockLeftVec, Function.comp_apply]
      cases burstSumEquiv.symm m with | inl k => simp | inr k => simp [congrFun (hl j) k]

private lemma burst_eigvals_distinct :
    witnessEigval (Real.pi / 6) 1 ≠ witnessEigval (Real.pi / 3) 1 ∧
      witnessEigval (Real.pi / 6) 1 ≠ witnessEigval (Real.pi / 3) 2 ∧
      witnessEigval (Real.pi / 6) 1 ≠ 1 ∧ witnessEigval (Real.pi / 3) 1 ≠ 1 := by
  have hre (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
      Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have him (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
      Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have he1 (α : ℝ) : witnessEigval α 1 = Complex.exp ((α : ℂ) * Complex.I) := rfl
  have he2 (α : ℝ) : witnessEigval α 2 = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
    change Complex.exp (-(α * Complex.I)) = _; congr 1; push_cast; ring
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg Complex.re h
    rw [he1, he1, hre, hre, Real.cos_pi_div_six, Real.cos_pi_div_three] at this; nlinarith
  · have := congrArg Complex.re h
    rw [he1, he2, hre, hre, Real.cos_neg, Real.cos_pi_div_six, Real.cos_pi_div_three] at this
    nlinarith
  · have := congrArg Complex.im h
    rw [he1, him, Real.sin_pi_div_six, Complex.one_im] at this; norm_num at this
  · have := congrArg Complex.im h
    rw [he1, him, Real.sin_pi_div_three, Complex.one_im] at this; linarith

private lemma burstBlock_hasEigenvalues (j : Fin 3) :
    Module.End.HasEigenvalue (burstBlockMatrix.map Complex.ofReal).toLin'
        (witnessEigval (Real.pi / 6) j) ∧
      Module.End.HasEigenvalue (burstBlockMatrix.map Complex.ofReal).toLin'
        (witnessEigval (Real.pi / 3) j) := by
  have heig (α : ℝ) : Module.End.HasEigenvalue ((witnessMatrix α).map Complex.ofReal).toLin'
      (witnessEigval α j) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨witnessRightVec j, witness_isBiorthonormal.ne_zero_left (Finset.mem_univ j),
      witness_right_eigenvector α j⟩
  exact ⟨(hasEigenvalue_fromBlocks_zero_iff _ _ _).mpr (Or.inl (heig _)),
    (hasEigenvalue_fromBlocks_zero_iff _ _ _).mpr (Or.inr (heig _))⟩

private lemma burstReg1_reconstruct_nonzero :
    reconstructObs (rankRProj ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Fin 3))
        burstBlockRightVec burstBlockLeftVec) burstObsMatrix (burstSumEquiv (Sum.inl 1)) 0 ≠ 0 := by
  rw [reconstructObs_rankRProj_apply,
    Finset.sum_insert (by decide : Sum.inl (1 : Fin 3) ∉ ({Sum.inl 2} : Finset _)),
    Finset.sum_singleton, show burstBlockRightVec (Sum.inl 1) (burstSumEquiv (Sum.inl 1)) = 1 by
      simp [burstBlockRightVec, Equiv.symm_apply_apply, witnessRightVec_entry],
    show burstBlockRightVec (Sum.inl 2) (burstSumEquiv (Sum.inl 1)) = 1 by
      simp [burstBlockRightVec, Equiv.symm_apply_apply, witnessRightVec_entry],
    one_mul, one_mul, ← Finset.sum_add_distrib]
  have hsplit_sum :
      (∑ n : Fin 6, (star (burstBlockLeftVec (Sum.inl 1) n) * (burstObsMatrix n 0 : ℂ) +
            star (burstBlockLeftVec (Sum.inl 2) n) * (burstObsMatrix n 0 : ℂ))) =
        burstObsMatrix (burstSumEquiv (Sum.inl 1)) 0 := by
    rw [Fintype.sum_equiv burstSumEquiv.symm _
      (fun x ↦ star (burstBlockLeftVec (Sum.inl 1) (burstSumEquiv x)) *
          (burstObsMatrix (burstSumEquiv x) 0 : ℂ) +
        star (burstBlockLeftVec (Sum.inl 2) (burstSumEquiv x)) *
          (burstObsMatrix (burstSumEquiv x) 0 : ℂ)) fun m ↦ by simp,
      Fintype.sum_sum_type, Fin.sum_univ_three,
      Finset.sum_eq_zero (fun x _ ↦ by simp [burstBlockLeftVec, Equiv.symm_apply_apply]),
      add_zero]
    simp only [burstBlockLeftVec, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    linear_combination (burstObsMatrix (burstSumEquiv (Sum.inl 0)) 0 : ℂ) *
        (by simp [witnessLeftVec_entry] :
          star (witnessLeftVec 1 0) + star (witnessLeftVec 2 0) = 0) +
      (burstObsMatrix (burstSumEquiv (Sum.inl 1)) 0 : ℂ) *
        (by simp [witnessLeftVec_entry]; norm_num :
          star (witnessLeftVec 1 1) + star (witnessLeftVec 2 1) = 1) +
      (burstObsMatrix (burstSumEquiv (Sum.inl 2)) 0 : ℂ) *
        (by simp [witnessLeftVec_entry, neg_div] :
          star (witnessLeftVec 1 2) + star (witnessLeftVec 2 2) = 0)
  have hi1 : (burstSumEquiv (Sum.inl 1)).1 = 1 := rfl
  have hval : burstObsMatrix (burstSumEquiv (Sum.inl 1)) 0 = Real.cos (Real.pi / 6) := by
    simp [burstObsMatrix, burstTrajectory, hi1, gammaCurve_apply_zero]
  rw [hsplit_sum, hval, Real.cos_pi_div_six]
  exact_mod_cast (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num : (0 : ℝ) < 2)).ne'

/-- **End-to-end pipeline intended-domain witness**: links `DelayEmbedding` (`gammaCurve`,
disjoint ellipses at `π/6` and `π/3`), `TransferKernel` (`kthNeighborDist` positivity,
`transitionMatrix` row-stochasticity and unique stationary distribution at `s = 1, K = 1, N = 6`,
`fromBlocks` row-stochasticity and regime-separated eigenvalues), `ProjectionReconstruction`
(biorthonormal rank-4 and rank-2 real reconstructions of `burstObsMatrix`), and
`NonautonomousModels` (`koopmanL2CLM` and `transferL2` Fourier eigenfunctions for Model F' at
matching frequencies `1/12` and `1/6`). -/
theorem endToEnd_pipeline_witness :
    let bw := fun i ↦ kthNeighborDist burstTrajectory 1 i
    let P := transitionMatrix burstTrajectory 1 (by decide : 1 < 6) bw
    let P₁ := transitionMatrix (fun k : Fin 3 ↦ burstTrajectory (burstSumEquiv (Sum.inl k))) 1
      (by decide : 1 < 3) (fun k ↦ bw (burstSumEquiv (Sum.inl k)))
    let P₂ := transitionMatrix (fun k : Fin 3 ↦ burstTrajectory (burstSumEquiv (Sum.inr k))) 1
      (by decide : 1 < 3) (fun k ↦ bw (burstSumEquiv (Sum.inr k)))
    let sOsc : Finset (Fin 3 ⊕ Fin 3) := {Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2}
    let sReg₁ : Finset (Fin 3 ⊕ Fin 3) := {Sum.inl 1, Sum.inl 2}
    let projOsc := rankRProj sOsc burstBlockRightVec burstBlockLeftVec
    let projReg₁ := rankRProj sReg₁ burstBlockRightVec burstBlockLeftVec
    let u₁ := (memLp_modelFPrime_fourier_fst 1).toLp
      (fun p : Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (fourier 1 p.2.1 : ℂ))
    Disjoint (Set.range (gammaCurve (Real.pi / 6))) (Set.range (gammaCurve (Real.pi / 3))) ∧
      (∀ i, 0 < bw i) ∧ (P ∈ Matrix.rowStochastic ℝ (Fin 5) ∧ P *ᵥ 1 = 1) ∧
      (Matrix.fromBlocks P₁ 0 0 P₂ ∈ Matrix.rowStochastic ℝ (Fin 2 ⊕ Fin 2)) ∧
      (∃! π : Fin 5 → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* P = π) ∧
      (∀ (μ : ℂ) (v : Fin 5 → ℂ), v ≠ 0 →
        (P.map Complex.ofReal) *ᵥ v = μ • v → ‖μ‖ = 1 → μ = 1) ∧
      (∀ j : Fin 3, Module.End.HasEigenvalue (burstBlockMatrix.map Complex.ofReal).toLin'
          (witnessEigval (Real.pi / 6) j) ∧
        Module.End.HasEigenvalue (burstBlockMatrix.map Complex.ofReal).toLin'
          (witnessEigval (Real.pi / 3) j)) ∧
      (witnessEigval (Real.pi / 6) 1 ≠ witnessEigval (Real.pi / 3) 1 ∧
        witnessEigval (Real.pi / 6) 1 ≠ witnessEigval (Real.pi / 3) 2 ∧
        witnessEigval (Real.pi / 6) 1 ≠ 1 ∧ witnessEigval (Real.pi / 3) 1 ≠ 1) ∧
      IsBiorthonormal Finset.univ burstBlockRightVec burstBlockLeftVec ∧
      Module.finrank ℂ (LinearMap.range projOsc.mulVecLin) = 4 ∧
      (∀ m k, (reconstructObs projOsc burstObsMatrix m k).im = 0) ∧
      (∀ m k, (reconstructObs projReg₁ burstObsMatrix m k).im = 0) ∧
      (∀ (j : Fin 3) (k : Fin 3),
        reconstructObs projReg₁ burstObsMatrix (burstSumEquiv (Sum.inr j)) k = 0) ∧
      reconstructObs projReg₁ burstObsMatrix (burstSumEquiv (Sum.inl 1)) 0 ≠ 0 ∧
      (u₁ ≠ 0 ∧ transferL2 (modelFPrimeMap (7.5e-4) (1 / 12) (1 / 6))
            (measurePreserving_modelFPrimeMap (7.5e-4) (1 / 12) (1 / 6)) u₁ =
          star (fourier 1 ((1 / 12 : ℝ) : AddCircle (1 : ℝ)) : ℂ) • u₁) := by
  intro bw P P₁ P₂ sOsc sReg₁ projOsc projReg₁ u₁
  have hsOsc : IsConjClosedPair sOsc burstBlockRightVec burstBlockLeftVec :=
    burstBlock_isConjClosedPair_of_inv sOsc fun a ha ↦ by
      simp only [sOsc, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl <;> simp
  have hsReg₁ : IsConjClosedPair sReg₁ burstBlockRightVec burstBlockLeftVec :=
    burstBlock_isConjClosedPair_of_inv sReg₁ fun a ha ↦ by
      simp only [sReg₁, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl <;> simp
  have hfp := koopmanL2CLM_and_transferL2_modelFPrimeMap_fst (7.5e-4) (1 / 12) (1 / 6) 1
  exact ⟨burst_disjoint_ranges,
    fun i ↦ kthNeighborDist_pos_of_injective burstTrajectory_injective (le_refl 1) (by decide) i,
    ⟨transitionMatrix_mem_rowStochastic burstTrajectory 1 (by decide : 1 < 6) bw,
      transitionMatrix_mulVec_one burstTrajectory 1 (by decide : 1 < 6) bw⟩,
    fromBlocks_zero_mem_rowStochastic
      (transitionMatrix_mem_rowStochastic _ 1 (by decide : 1 < 3) _)
      (transitionMatrix_mem_rowStochastic _ 1 (by decide : 1 < 3) _),
    existsUnique_stationaryDist_transitionMatrix burstTrajectory (by decide : 1 < 6) bw,
    fun μ v hv hPv hμ ↦
      transitionMatrix_eq_one_of_norm_eq_one burstTrajectory (by decide : 1 < 6) bw hv hPv hμ,
    burstBlock_hasEigenvalues, burst_eigvals_distinct, burstBlock_isBiorthonormal,
    by rw [finrank_range_rankRProj_eq_card
         (burstBlock_isBiorthonormal.subset (Finset.subset_univ _))]
       decide,
    reconstructObs_im_eq_zero_of_isConjClosedPair hsOsc burstObsMatrix,
    reconstructObs_im_eq_zero_of_isConjClosedPair hsReg₁ burstObsMatrix,
    fun j k ↦ by
      rw [reconstructObs_rankRProj_apply]; refine Finset.sum_eq_zero fun a ha ↦ ?_
      rcases (by simpa [sReg₁] using ha : a = Sum.inl 1 ∨ a = Sum.inl 2) with rfl | rfl <;>
        simp [burstBlockRightVec, Equiv.symm_apply_apply],
    burstReg1_reconstruct_nonzero, ⟨hfp.1, hfp.2.2⟩⟩

end PipelineWitness

end Papers.arxiv_2308_04045

end
