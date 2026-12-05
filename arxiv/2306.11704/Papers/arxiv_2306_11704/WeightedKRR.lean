module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2306_11704.Setup

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# IPCW Vector-Valued Kernel Ridge Regression and Covariance Operators

Formalization of Section 4, Section 5.1, and the corresponding Appendix proofs of *Causal survival
embeddings: non-parametric counterfactual inference under censoring* (`arXiv:2306.11704v1`,
`Chapter1.tex` lines 374--506 and 916--956) under standard Lean axioms:

- Vector-valued RKHSs (`RKHS ℝ F 𝒳 H`), operator-valued positive semidefinite kernels
  (`Matrix.PosSemidef`), Moore--Aronszajn existence/uniqueness (`RKHS.OfKernel`, `RKHS.equiv`),
  and scalar-identity kernels `scalarIdOpKernel H k` (`Γ(x, x') = k(x, x') Id_H`).
- Theoretical risk (`theoreticalRisk`) vs. surrogate risk (`surrogateRisk`) via exact conditional
  Hilbert bias--variance and Jensen inequality (`theoreticalRisk_le_surrogateRisk`).
- IPCW measure and Bochner-integral identities (`uncensoredControlLaw`, `censoringPropensity`,
  `ipcw_measure_eq`, `ipcw_integral_eq`) and conditional-independence propensity reduction.
- Regularized weighted empirical risk minimization (`empiricalWeightedRisk`,
  `weightedKRREstimator`), unique optimality/representer solvability, and Gram-matrix closed form.
- Population and IPCW empirical covariance operators (`covOp`, `covOpSelf`, `empCovOpXX`,
  `empCovOpTX`, `empCovResolventEquiv`) and the operator-resolvent identity (`Lemma 3`).

## Main declarations

- `Papers.arxiv_2306_11704.scalarIdOpKernel`, `IsScalarIdRKHS`,
  `posSemidef_scalarIdOpKernel_iff`, `rkhs_reproducing_and_kernel_inner`,
  `exists_rkhs_of_posSemidef_and_unique`
- `Papers.arxiv_2306_11704.theoreticalRisk`, `surrogateRisk`,
  `surrogateRisk_sub_theoreticalRisk`, `theoreticalRisk_le_surrogateRisk`
- `Papers.arxiv_2306_11704.uncensoredControlLaw`, `censoringPropensity`,
  `uncensoredControlLaw_eq_withDensity`, `ipcw_measure_eq`, `ipcw_integral_eq`,
  `censoringPropensity_eq_arm_censoring_ge`, `censoringPropensity_ae_eq_survivalFun`
- `Papers.arxiv_2306_11704.empiricalWeightedRisk`, `weightedKRREstimator`,
  `existsUnique_isMinOn_empiricalWeightedRisk`, `existsUnique_representer_empiricalWeightedRisk`,
  `gramMatrix`, `crossGramMatrix`, `counterfactualWeights`,
  `isUnit_diag_mul_gramMatrix_add_smul_one`, `isUnit_gramMatrix_mul_diag_add_smul_one`,
  `counterfactualEstimator_eq_weighted_sum`
- `Papers.arxiv_2306_11704.covOp`, `covOpSelf`, `covOpResolventEquiv`, `empCovOpXX`,
  `empCovOpTX`, `empCovResolventEquiv`, `empMeanEmbedding`,
  `counterfactualEstimator_eq_empCovOpTX_resolvent`,
  `counterfactualEstimator_weightedKRR_eq_empCovOpTX_resolvent`

## Source correspondence

- `Chapter1.tex` L380--400: `rkhs_exists_pos_norm_eval_le`, `rkhs_reproducing_and_kernel_inner`,
  `posSemidef_implies_vectorwise_pos`, `exists_rkhs_of_posSemidef_and_unique`, `scalarIdOpKernel`,
  `posSemidef_scalarIdOpKernel_iff`, `IsScalarIdRKHS`
- `Chapter1.tex` L398--407: `theoreticalRisk`, `surrogateRisk`,
  `surrogateRisk_sub_theoreticalRisk`, `theoreticalRisk_le_surrogateRisk`
- `Chapter1.tex` L412--428, 540--542: `uncensoredControlLaw`, `censoringPropensity`,
  `uncensoredControlLaw_eq_map_latent`, `uncensoredControlLaw_eq_withDensity`, `ipcw_measure_eq`,
  `ipcw_integral_eq`, `censoringPropensity_eq_arm_censoring_ge`,
  `arm_censoring_ge_eq_survivalFun`, `censoringPropensity_ae_eq_survivalFun`
- `Chapter1.tex` L434--476, 916--952: `empiricalWeightedRisk`,
  `weightedKRREstimator`, `existsUnique_isMinOn_empiricalWeightedRisk`,
  `isMinOn_empiricalWeightedRisk_iff_eulerLagrange`,
  `existsUnique_representer_empiricalWeightedRisk`, `gramMatrix`, `crossGramMatrix`,
  `counterfactualWeights`, `isUnit_diag_mul_gramMatrix_add_smul_one`,
  `isUnit_gramMatrix_mul_diag_add_smul_one`, `weightedKRREstimator_scalarId_closed_form`,
  `counterfactualEstimator_eq_weighted_sum`
- `Chapter1.tex` L484--505, 953--956: `covOp`, `covOpSelf`,
  `covOpResolventEquiv`, `empCovOpXX`, `empCovOpTX`, `empCovResolventEquiv`, `empMeanEmbedding`,
  `counterfactualEstimator_eq_empCovOpTX_resolvent`,
  `counterfactualEstimator_weightedKRR_eq_empCovOpTX_resolvent`

## Formalization Notes

- `Chapter1.tex` L388--392: single-vector quadratic positivity on `Γ(x_j, x_i)` does not yield
  Hermitian symmetry or joint `Matrix.PosSemidef Γ` when `dim H ≥ 2` (`Errata.lean`,
  `README.md#formalization-notes`).
- `Chapter1.tex` L426, 542: `P(Δ = 1 | T = t, Z = 0) = P(C ≥ t | Z = 0)` under `C ⟂ T | Z = 0`,
  matching `P(C > t | Z = 0)` under `[NullSingletonClass ((armMeasure P Z false).map C)]`.
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace BigOperators

/-! ### Section 4.1: Vector-Valued RKHS, Operator Kernels, and Scalar-Identity Kernels -/

section VectorValuedRKHS

section
variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Boundedness of point evaluation in an `H`-valued RKHS: for every `x : 𝒳`, there exists `C > 0`
such that `‖f x‖ ≤ C * ‖f‖` for all `f : F`. -/
theorem rkhs_exists_pos_norm_eval_le (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [RKHS ℝ F 𝒳 H] (x : 𝒳) : ∃ C > 0, ∀ f : F, ‖f x‖ ≤ C * ‖f‖ :=
  ⟨‖RKHS.eval F x‖ + 1, by positivity, fun f ↦ by
    rw [← RKHS.eval_apply x f]
    exact ((RKHS.eval F x).le_opNorm f).trans (by nlinarith [norm_nonneg f])⟩

/-- Reproducing and kernel inner-product identities in a complete `H`-valued RKHS. -/
theorem rkhs_reproducing_and_kernel_inner (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [CompleteSpace H] [RKHS ℝ F 𝒳 H]
    (x x' : 𝒳) (h h' : H) (f : F) :
    ⟪f x, h⟫_ℝ = ⟪f, RKHS.kerFun F x h⟫_ℝ ∧
      ⟪h, RKHS.kernel F x x' h'⟫_ℝ = ⟪RKHS.kerFun F x h, RKHS.kerFun F x' h'⟫_ℝ :=
  ⟨(RKHS.inner_kerFun x h f).symm,
    (real_inner_comm _ _).trans ((RKHS.kernel_inner F x x' h' h).trans (real_inner_comm _ _))⟩

/-- Every positive semidefinite operator-valued kernel `Γ : Matrix 𝒳 𝒳 (H →L[ℝ] H)` satisfies the
vectorwise positive-type inequality `0 ≤ ∑_{i, j} c_i c_j ⟪Γ(x_j, x_i) h, h⟫_ℝ`. -/
theorem posSemidef_implies_vectorwise_pos [CompleteSpace H] {Γ : Matrix 𝒳 𝒳 (H →L[ℝ] H)}
    (hΓ : Γ.PosSemidef) {N : ℕ} (x : Fin N → 𝒳) (c : Fin N → ℝ) (h : H) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j * ⟪Γ (x j) (x i) h, h⟫_ℝ := by
  let _ : Fact Γ.PosSemidef := ⟨hΓ⟩
  have hker : RKHS.kernel (RKHS.OfKernel Γ) = Γ := RKHS.OfKernel.kernel_ofKernel
  have hterm : ∀ i j : Fin N, c i * c j * ⟪Γ (x j) (x i) h, h⟫_ℝ =
      ⟪c i • RKHS.kerFun (RKHS.OfKernel Γ) (x i) h,
        c j • RKHS.kerFun (RKHS.OfKernel Γ) (x j) h⟫_ℝ := fun i j ↦ by
    have hij : Γ (x j) (x i) h = RKHS.kernel (RKHS.OfKernel Γ) (x j) (x i) h := by rw [hker]
    rw [hij, RKHS.kernel_inner, real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hterm, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]; positivity

/-- Moore--Aronszajn existence and isometric uniqueness for positive semidefinite operator-valued
kernels `Γ`. -/
theorem exists_rkhs_of_posSemidef_and_unique [CompleteSpace H] {Γ : Matrix 𝒳 𝒳 (H →L[ℝ] H)}
    (hΓ : Γ.PosSemidef) :
    (let _ : Fact Γ.PosSemidef := ⟨hΓ⟩; RKHS.kernel (RKHS.OfKernel Γ) = Γ) ∧
      (∀ (F F' : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
        [RKHS ℝ F 𝒳 H] [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
        [RKHS ℝ F' 𝒳 H], RKHS.kernel F = Γ → RKHS.kernel F' = Γ →
          ∃ e : F ≃ₗᵢ[ℝ] F', (∀ f : F, ⇑(e f) = ⇑f) ∧
            ∀ (x : 𝒳) (h : H), e (RKHS.kerFun F x h) = RKHS.kerFun F' x h) := by
  refine ⟨by let _ : Fact Γ.PosSemidef := ⟨hΓ⟩; exact RKHS.OfKernel.kernel_ofKernel, ?_⟩
  intro F F' _ _ _ _ _ _ _ _ hF hF'
  exact ⟨RKHS.equiv (hF.trans hF'.symm), RKHS.coe_equiv _, RKHS.equiv_kerFun _⟩

end

/-- Scalar-identity operator kernel `Γ(x, x') = k(x, x') • id_H` associated with a scalar kernel
`k : Matrix 𝒳 𝒳 ℝ` and target Hilbert space `H`. -/
def scalarIdOpKernel (H : Type*) {𝒳 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : Matrix 𝒳 𝒳 ℝ) : Matrix 𝒳 𝒳 (H →L[ℝ] H) :=
  Matrix.of fun x x' ↦ k x x' • ContinuousLinearMap.id ℝ H

/-- Definitional equality for `scalarIdOpKernel`. -/
theorem scalarIdOpKernel_def (H : Type*) {𝒳 : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (k : Matrix 𝒳 𝒳 ℝ) :
    scalarIdOpKernel H k = Matrix.of fun x x' ↦ k x x' • ContinuousLinearMap.id ℝ H := by rfl

@[simp, grind =]
theorem scalarIdOpKernel_apply (H : Type*) {𝒳 : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (k : Matrix 𝒳 𝒳 ℝ) (x x' : 𝒳) :
    scalarIdOpKernel H k x x' = k x x' • ContinuousLinearMap.id ℝ H := by rfl

/-- If a scalar kernel `k : Matrix 𝒳 𝒳 ℝ` is positive semidefinite, then `scalarIdOpKernel H k` is
positive semidefinite on any complete real Hilbert space `H`. -/
theorem posSemidef_scalarIdOpKernel_of_posSemidef {𝒳 H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k : Matrix 𝒳 𝒳 ℝ} (hk : k.PosSemidef) :
    (scalarIdOpKernel H k).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  have hsymm : ∀ x x' : 𝒳, k x' x = k x x' := fun x x' ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hk.isHermitian x) x'
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x x' v; refine ext_inner_right ℝ fun w ↦ ?_
    simp [Matrix.conjTranspose_apply, star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      real_inner_smul_left, hsymm x x']
  · classical
    let U : Submodule ℝ H := Submodule.span ℝ ((vv : 𝒳 → H) '' (vv.support : Set 𝒳))
    have : FiniteDimensional ℝ U :=
      FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)
    let b := stdOrthonormalBasis ℝ U
    have hmem : ∀ x : 𝒳, vv x ∈ U := fun x ↦
      if hx : x ∈ vv.support then Submodule.subset_span ⟨x, hx, rfl⟩
      else by rw [Finsupp.notMem_support_iff.mp hx]; exact U.zero_mem
    have hinner : ∀ x x' : 𝒳, ⟪(scalarIdOpKernel H k x' x) (vv x), vv x'⟫_ℝ =
        ∑ r : Fin (Module.finrank ℝ U),
          ⟪(⟨vv x', hmem x'⟩ : U), b r⟫_ℝ * k x' x * ⟪(⟨vv x, hmem x⟩ : U), b r⟫_ℝ :=
      fun x x' ↦ by
        have hb := b.sum_inner_mul_inner ⟨vv x', hmem x'⟩ ⟨vv x, hmem x⟩
        have hb' : ⟪vv x, vv x'⟫_ℝ = ∑ r : Fin (Module.finrank ℝ U),
            ⟪(⟨vv x', hmem x'⟩ : U), b r⟫_ℝ * ⟪(⟨vv x, hmem x⟩ : U), b r⟫_ℝ := by
          rw [real_inner_comm]; change ⟪(⟨vv x', hmem x'⟩ : U), (⟨vv x, hmem x⟩ : U)⟫_ℝ = _
          rw [← hb]; exact Finset.sum_congr rfl fun r _ ↦ by
            rw [real_inner_comm (b r) ⟨vv x, hmem x⟩]
        rw [show (scalarIdOpKernel H k x' x) (vv x) = k x' x • vv x by simp,
          real_inner_smul_left, hb', Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [RCLike.re_to_real]; simp_rw [Finsupp.sum, hinner]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    let cr : 𝒳 →₀ ℝ := vv.mapRange (fun w ↦ ⟪w, (b r : H)⟫_ℝ) (inner_zero_left _)
    have hcr := hk.2 cr; have hsub : cr.support ⊆ vv.support := Finsupp.support_mapRange
    rw [Finsupp.sum_of_support_subset cr hsub _ (fun _ _ ↦ by simp)] at hcr
    refine (hcr.trans_eq (Finset.sum_congr rfl fun _ _ ↦
      Finsupp.sum_of_support_subset cr hsub _ (fun _ _ ↦ by simp))).trans_eq ?_
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ by
      simp [cr, Submodule.coe_inner, hsymm x x']; ring

/-- When `H` is nontrivial and complete, `scalarIdOpKernel H k` is positive semidefinite iff the
scalar kernel `k` is positive semidefinite. -/
theorem posSemidef_scalarIdOpKernel_iff {𝒳 H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {k : Matrix 𝒳 𝒳 ℝ} :
    (scalarIdOpKernel H k).PosSemidef ↔ k.PosSemidef := by
  refine ⟨fun hΓ ↦ ?_, posSemidef_scalarIdOpKernel_of_posSemidef⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H); let u : H := ‖v‖⁻¹ • v; have hu : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_pow]
  have hsymm : k.IsHermitian := by
    ext x x'; have h1 := congr_arg (fun T : H →L[ℝ] H ↦ ⟪T u, u⟫_ℝ)
      (congr_fun (congr_fun hΓ.isHermitian x) x')
    have hL : ⟪((scalarIdOpKernel H k)ᴴ x x') u, u⟫_ℝ = k x' x := by
      change ⟪(star (scalarIdOpKernel H k x' x)) u, u⟫_ℝ = k x' x
      rw [star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, scalarIdOpKernel_apply,
        smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right, hu, mul_one]
    have hR : ⟪(scalarIdOpKernel H k x x') u, u⟫_ℝ = k x x' := by
      rw [scalarIdOpKernel_apply, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        hu, mul_one]
    rw [hL, hR] at h1; simpa [Matrix.conjTranspose_apply] using h1
  refine ⟨hsymm, fun c ↦ ?_⟩; classical
  let vv : 𝒳 →₀ H := c.mapRange (fun r : ℝ ↦ r • u) (zero_smul ℝ u)
  have hvv := hΓ.re_sum_kernel' vv; have hsub : vv.support ⊆ c.support := Finsupp.support_mapRange
  rw [RCLike.re_to_real, Finsupp.sum_of_support_subset vv hsub _ (fun _ _ ↦ by simp)] at hvv
  refine (hvv.trans_eq (Finset.sum_congr rfl fun _ _ ↦
    Finsupp.sum_of_support_subset vv hsub _ (fun _ _ ↦ by simp))).trans_eq ?_
  simp_rw [Finsupp.sum]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  have hkxx : k x' x = k x x' := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hsymm x) x'
  change ⟪(scalarIdOpKernel H k x' x) (c x • u), c x' • u⟫_ℝ = _
  rw [scalarIdOpKernel_apply, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, hu, hkxx, star_trivial]; ring

/-- Predicate asserting that an `H`-valued RKHS `F` on `𝒳` has the scalar-identity operator kernel
induced by a scalar RKHS `G` on `𝒳`, i.e., `Γ(x, x') = k(x, x') • id_H`. -/
def IsScalarIdRKHS (G F : Type*) {𝒳 H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ F 𝒳 H] : Prop :=
  ∀ x x' : 𝒳, RKHS.kernel F x x' = (RKHS.kernel G x x' 1) • ContinuousLinearMap.id ℝ H

/-- Definitional equality for `IsScalarIdRKHS`. -/
theorem isScalarIdRKHS_def (G F : Type*) {𝒳 H : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ F 𝒳 H] :
    IsScalarIdRKHS G F = (∀ x x' : 𝒳,
      RKHS.kernel F x x' = (RKHS.kernel G x x' 1) • ContinuousLinearMap.id ℝ H) := by rfl

end VectorValuedRKHS

/-! ### Section 4.2: Theoretical Risk vs. Surrogate Risk via Conditional Jensen -/

section TheoreticalAndSurrogateRisk

/-- Surrogate unconditional risk `R(F) = ∫ ‖l(T(ω), ·) - F(X(ω))‖_H^2 dP_0(ω)`. -/
noncomputable def surrogateRisk (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P0 : Measure Ω) (T : Ω → ℝ) (X : Ω → 𝒳) (F : 𝒳 → H) : ℝ :=
  ∫ ω, ‖RKHS.kerFun H (T ω) 1 - F (X ω)‖ ^ 2 ∂P0

/-- Definitional equality for `surrogateRisk`. -/
theorem surrogateRisk_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P0 : Measure Ω) (T : Ω → ℝ) (X : Ω → 𝒳) (F : 𝒳 → H) :
    surrogateRisk H P0 T X F = ∫ ω, ‖RKHS.kerFun H (T ω) 1 - F (X ω)‖ ^ 2 ∂P0 := by rfl

/-- Theoretical conditional-mean-embedding risk
`R̃(F) = ∫ ‖(∫ l(t, ·) dP_{T|X=x}(t)) - F(x)‖_H^2 dP_X(x)`. -/
noncomputable def theoreticalRisk (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P0 : Measure Ω) [IsFiniteMeasure P0] (T : Ω → ℝ) (X : Ω → 𝒳) (F : 𝒳 → H) : ℝ :=
  ∫ x, ‖(∫ t, RKHS.kerFun H t 1 ∂(ProbabilityTheory.condDistrib T X P0 x)) - F x‖ ^ 2 ∂(P0.map X)

/-- Definitional equality for `theoreticalRisk`. -/
theorem theoreticalRisk_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P0 : Measure Ω) [IsFiniteMeasure P0] (T : Ω → ℝ) (X : Ω → 𝒳) (F : 𝒳 → H) :
    theoreticalRisk H P0 T X F =
      ∫ x, ‖(∫ t, RKHS.kerFun H t 1 ∂(ProbabilityTheory.condDistrib T X P0 x)) - F x‖ ^ 2
        ∂(P0.map X) := by rfl

private lemma hilbert_bias_variance_prob {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {φ : ℝ → H} (v : H) (hφ : Integrable φ ν) (hφ2 : Integrable (fun t ↦ ‖φ t - v‖ ^ 2) ν) :
    (∫ t, ‖φ t - v‖ ^ 2 ∂ν) =
      (∫ t, ‖φ t - ∫ s, φ s ∂ν‖ ^ 2 ∂ν) + ‖(∫ s, φ s ∂ν) - v‖ ^ 2 := by
  set m : H := ∫ s, φ s ∂ν; have hm_int : Integrable (fun _ : ℝ ↦ m) ν := integrable_const m
  have hsub_int : Integrable (fun t ↦ φ t - m) ν := hφ.sub hm_int
  have hcross_int : Integrable (fun t ↦ 2 * ⟪φ t - m, m - v⟫_ℝ) ν :=
    (((innerSL ℝ (m - v)).integrable_comp hsub_int).const_mul 2).congr
      (Filter.Eventually.of_forall fun t ↦ by
        change 2 * ⟪m - v, φ t - m⟫_ℝ = 2 * ⟪φ t - m, m - v⟫_ℝ; rw [real_inner_comm])
  have hconst_int : Integrable (fun _ : ℝ ↦ ‖m - v‖ ^ 2) ν := integrable_const _
  have hexp : ∀ t : ℝ, ‖φ t - v‖ ^ 2 = ‖φ t - m‖ ^ 2 + 2 * ⟪φ t - m, m - v⟫_ℝ + ‖m - v‖ ^ 2 :=
    fun t ↦ by rw [show φ t - v = (φ t - m) + (m - v) by abel, norm_add_sq_real]
  have hvar_int : Integrable (fun t ↦ ‖φ t - m‖ ^ 2) ν := by
    refine ((hφ2.sub hcross_int).sub hconst_int).congr (Filter.Eventually.of_forall fun t ↦ ?_)
    have := hexp t; dsimp; linarith
  have hcross_zero : ∫ t, (2 * ⟪φ t - m, m - v⟫_ℝ) ∂ν = 0 := by
    rw [integral_const_mul]
    have hclm : (fun t ↦ ⟪φ t - m, m - v⟫_ℝ) = fun t ↦ innerSL ℝ (m - v) (φ t - m) :=
      funext fun t ↦ by rw [innerSL_apply_apply, real_inner_comm]
    rw [hclm, (innerSL ℝ (m - v)).integral_comp_comm hsub_int, integral_sub hφ hm_int,
      integral_const, probReal_univ, one_smul, sub_self, map_zero, mul_zero]
  simp_rw [hexp]
  have h1 : (∫ t, ‖φ t - m‖ ^ 2 + 2 * ⟪φ t - m, m - v⟫_ℝ + ‖m - v‖ ^ 2 ∂ν) =
      (∫ t, ‖φ t - m‖ ^ 2 + 2 * ⟪φ t - m, m - v⟫_ℝ ∂ν) + ∫ t, ‖m - v‖ ^ 2 ∂ν :=
    integral_add (hvar_int.add hcross_int) hconst_int
  have h2 : (∫ t, ‖φ t - m‖ ^ 2 + 2 * ⟪φ t - m, m - v⟫_ℝ ∂ν) =
      (∫ t, ‖φ t - m‖ ^ 2 ∂ν) + ∫ t, 2 * ⟪φ t - m, m - v⟫_ℝ ∂ν :=
    integral_add hvar_int hcross_int
  rw [h1, h2, hcross_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Exact conditional Hilbert bias--variance decomposition between `surrogateRisk` and
`theoreticalRisk`. -/
theorem surrogateRisk_sub_theoreticalRisk {Ω 𝒳 H : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P0 : Measure Ω}
    [IsFiniteMeasure P0] {T : Ω → ℝ} {X : Ω → 𝒳} {F : 𝒳 → H}
    (hT : Measurable T) (hX : Measurable X) (hF : Measurable F)
    (hker : Measurable (fun t : ℝ ↦ RKHS.kerFun H t 1))
    (hφ_L2 : MemLp (fun ω ↦ RKHS.kerFun H (T ω) 1) 2 P0)
    (hF_L2 : MemLp (fun ω ↦ F (X ω)) 2 P0) :
    surrogateRisk H P0 T X F - theoreticalRisk H P0 T X F =
      ∫ x, (∫ t,
        ‖RKHS.kerFun H t 1 - ∫ s, RKHS.kerFun H s 1 ∂(ProbabilityTheory.condDistrib T X P0 x)‖ ^ 2
        ∂(ProbabilityTheory.condDistrib T X P0 x)) ∂(P0.map X) := by
  let φ : ℝ → H := fun t ↦ RKHS.kerFun H t 1; let κ := ProbabilityTheory.condDistrib T X P0
  let g : 𝒳 × ℝ → ℝ := fun xt ↦ ‖φ xt.2 - F xt.1‖ ^ 2
  have hg_meas : Measurable g :=
    (((hker.comp measurable_snd).sub (hF.comp measurable_fst)).norm).pow_const 2
  have hmap_eq : (P0.map X) ⊗ₘ κ = P0.map (fun ω ↦ (X ω, T ω)) :=
    ProbabilityTheory.compProd_map_condDistrib hX.aemeasurable hT.aemeasurable
  have hg_joint : Integrable g (P0.map (fun ω ↦ (X ω, T ω))) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable (hX.prodMk hT).aemeasurable).mpr
      ((hφ_L2.sub hF_L2).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  have hφ_joint : Integrable (fun xt : 𝒳 × ℝ ↦ φ xt.2) (P0.map (fun ω ↦ (X ω, T ω))) :=
    (integrable_map_measure (hker.comp measurable_snd).aestronglyMeasurable
      (hX.prodMk hT).aemeasurable).mpr (hφ_L2.integrable one_le_two)
  have hsurr : surrogateRisk H P0 T X F = ∫ x, (∫ t, g (x, t) ∂(κ x)) ∂(P0.map X) := by
    rw [surrogateRisk_def]; change ∫ ω, g (X ω, T ω) ∂P0 = _
    rw [← integral_map (hX.prodMk hT).aemeasurable hg_meas.aestronglyMeasurable, ← hmap_eq,
      Measure.integral_compProd (hmap_eq.symm ▸ hg_joint)]
  let m : 𝒳 → H := fun x ↦ ∫ s, φ s ∂(κ x)
  have hm_sm : StronglyMeasurable m :=
    StronglyMeasurable.integral_condDistrib (hker.comp measurable_snd).stronglyMeasurable
  have hae_split : ∀ᵐ x ∂(P0.map X),
      (∫ t, g (x, t) ∂(κ x)) = (∫ t, ‖φ t - m x‖ ^ 2 ∂(κ x)) + ‖m x - F x‖ ^ 2 := by
    filter_upwards [hφ_joint.condDistrib_ae_map hX.aemeasurable hT.aemeasurable,
      hg_joint.condDistrib_ae_map hX.aemeasurable hT.aemeasurable] with x hxφ hxg
    exact hilbert_bias_variance_prob (F x) hxφ hxg
  have hint_outer : Integrable (fun x ↦ ∫ t, g (x, t) ∂(κ x)) (P0.map X) :=
    (hg_joint.integral_norm_condDistrib_map hX.aemeasurable hT.aemeasurable).congr
      (Filter.Eventually.of_forall fun _ ↦
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)))
  have hint_theo : Integrable (fun x ↦ ‖m x - F x‖ ^ 2) (P0.map X) := by
    refine hint_outer.mono'
      (((hm_sm.sub hF.stronglyMeasurable).norm).pow 2).aestronglyMeasurable ?_
    filter_upwards [hae_split] with x hx; rw [Real.norm_of_nonneg (sq_nonneg _), hx]
    linarith [integral_nonneg (μ := κ x) fun t ↦ sq_nonneg ‖φ t - m x‖]
  have hint_var : Integrable (fun x ↦ ∫ t, ‖φ t - m x‖ ^ 2 ∂(κ x)) (P0.map X) := by
    refine hint_outer.mono' (StronglyMeasurable.integral_condDistrib
      ((((hker.comp measurable_snd).stronglyMeasurable).sub
        (hm_sm.comp_measurable measurable_fst)).norm.pow 2)).aestronglyMeasurable ?_
    filter_upwards [hae_split] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hx]
    linarith [sq_nonneg ‖m x - F x‖]
  rw [hsurr, theoreticalRisk_def, integral_congr_ae hae_split, integral_add hint_var hint_theo]
  change (∫ x, (∫ t, ‖φ t - m x‖ ^ 2 ∂(κ x)) ∂(P0.map X)) + (∫ x, ‖m x - F x‖ ^ 2 ∂(P0.map X)) -
      (∫ x, ‖m x - F x‖ ^ 2 ∂(P0.map X)) = _; ring

/-- Conditional Jensen inequality for Hilbert-valued risk:
`theoreticalRisk H P0 T X F ≤ surrogateRisk H P0 T X F`. -/
theorem theoreticalRisk_le_surrogateRisk {Ω 𝒳 H : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P0 : Measure Ω}
    [IsFiniteMeasure P0] {T : Ω → ℝ} {X : Ω → 𝒳} {F : 𝒳 → H}
    (hT : Measurable T) (hX : Measurable X) (hF : Measurable F)
    (hker : Measurable (fun t : ℝ ↦ RKHS.kerFun H t 1))
    (hφ_L2 : MemLp (fun ω ↦ RKHS.kerFun H (T ω) 1) 2 P0)
    (hF_L2 : MemLp (fun ω ↦ F (X ω)) 2 P0) :
    theoreticalRisk H P0 T X F ≤ surrogateRisk H P0 T X F := by
  linarith [surrogateRisk_sub_theoreticalRisk hT hX hF hker hφ_L2 hF_L2,
    integral_nonneg (μ := P0.map X) fun x ↦ integral_nonneg
      (μ := ProbabilityTheory.condDistrib T X P0 x) fun t ↦
        sq_nonneg ‖RKHS.kerFun H t 1 - ∫ s, RKHS.kerFun H s 1
          ∂(ProbabilityTheory.condDistrib T X P0 x)‖]

end TheoreticalAndSurrogateRisk

/-! ### Section 4.3: IPCW Measure Identity and Censoring Survival Propensity -/

section IPCWAndPropensity

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- Control-arm uncensored sub-distribution measure `dF_0^{(*)}(t, x)` on `ℝ × 𝒳`. -/
noncomputable def uncensoredControlLaw (P : Measure Ω) (Z : Ω → Bool) (T C : Ω → ℝ)
    (X : Ω → 𝒳) : Measure (ℝ × 𝒳) :=
  ((armMeasure P Z false).restrict {ω | ProbabilityTheory.eventIndicator T C ω = true}).map
    (fun ω ↦ (ProbabilityTheory.censoredTime T C ω, X ω))

/-- Definitional equality for `uncensoredControlLaw`. -/
theorem uncensoredControlLaw_def (P : Measure Ω) (Z : Ω → Bool) (T C : Ω → ℝ) (X : Ω → 𝒳) :
    uncensoredControlLaw P Z T C X =
      ((armMeasure P Z false).restrict {ω | ProbabilityTheory.eventIndicator T C ω = true}).map
        (fun ω ↦ (ProbabilityTheory.censoredTime T C ω, X ω)) := by rfl

/-- On `{eventIndicator T C = true}`, `censoredTime T C = T`. -/
theorem uncensoredControlLaw_eq_map_latent (P : Measure Ω) (Z : Ω → Bool)
    {T C : Ω → ℝ} (hT : Measurable T) (hC : Measurable C) (X : Ω → 𝒳) :
    uncensoredControlLaw P Z T C X =
      ((armMeasure P Z false).restrict {ω | ProbabilityTheory.eventIndicator T C ω = true}).map
        (fun ω ↦ (T ω, X ω)) := by
  rw [uncensoredControlLaw_def]; refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem
    (ProbabilityTheory.measurable_eventIndicator hT hC (measurableSet_singleton true))] with ω hω
  simp [ProbabilityTheory.censoredTime_apply,
    min_eq_left (ProbabilityTheory.eventIndicator_eq_true_iff.mp hω)]

/-- Control-arm censoring propensity `G_0(t, x) = P(Δ = true | T = t, X = x, Z = false)`. -/
noncomputable def censoringPropensity (P : Measure Ω) (Z : Ω → Bool) (T C : Ω → ℝ)
    (X : Ω → 𝒳) (tx : ℝ × 𝒳) : ℝ :=
  (ProbabilityTheory.condDistrib (fun ω ↦ ProbabilityTheory.eventIndicator T C ω)
    (fun ω ↦ (T ω, X ω)) (armMeasure P Z false) tx).real {true}

/-- Definitional equality for `censoringPropensity`. -/
theorem censoringPropensity_def (P : Measure Ω) (Z : Ω → Bool) (T C : Ω → ℝ)
    (X : Ω → 𝒳) (tx : ℝ × 𝒳) :
    censoringPropensity P Z T C X tx =
      (ProbabilityTheory.condDistrib (fun ω ↦ ProbabilityTheory.eventIndicator T C ω)
        (fun ω ↦ (T ω, X ω)) (armMeasure P Z false) tx).real {true} := by rfl

theorem censoringPropensity_nonneg (P : Measure Ω) (Z : Ω → Bool) (T C : Ω → ℝ)
    (X : Ω → 𝒳) (tx : ℝ × 𝒳) : 0 ≤ censoringPropensity P Z T C X tx := measureReal_nonneg

theorem censoringPropensity_le_one (P : Measure Ω) (Z : Ω → Bool) (T C : Ω → ℝ)
    (X : Ω → 𝒳) (tx : ℝ × 𝒳) : censoringPropensity P Z T C X tx ≤ 1 := measureReal_le_one

theorem measurable_censoringPropensity (P : Measure Ω) (Z : Ω → Bool) (T C : Ω → ℝ)
    (X : Ω → 𝒳) : Measurable (censoringPropensity P Z T C X) := by
  change Measurable fun tx ↦ (ProbabilityTheory.condDistrib
    (fun ω ↦ ProbabilityTheory.eventIndicator T C ω) (fun ω ↦ (T ω, X ω))
    (armMeasure P Z false) tx {true}).toReal
  exact (ProbabilityTheory.Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal

/-- Forward Radon--Nikodym identity `dF_0^{(*)}(t, x) = G_0(t, x) dF_{T^0, X^0}(t, x)`. -/
theorem uncensoredControlLaw_eq_withDensity (P : Measure Ω) (Z : Ω → Bool)
    {T C : Ω → ℝ} {X : Ω → 𝒳} (hT : Measurable T) (hC : Measurable C) (hX : Measurable X) :
    uncensoredControlLaw P Z T C X =
      ((armMeasure P Z false).map (fun ω ↦ (T ω, X ω))).withDensity
        (fun tx ↦ ENNReal.ofReal (censoringPropensity P Z T C X tx)) := by
  rw [uncensoredControlLaw_eq_map_latent P Z hT hC X]
  have hY : Measurable (fun ω ↦ (T ω, X ω)) := hT.prodMk hX
  have hΔ : Measurable (ProbabilityTheory.eventIndicator T C) :=
    ProbabilityTheory.measurable_eventIndicator hT hC
  ext B hB; rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB), withDensity_apply _ hB]
  simp_rw [show ∀ tx : ℝ × 𝒳, ENNReal.ofReal (censoringPropensity P Z T C X tx) =
    ProbabilityTheory.condDistrib (ProbabilityTheory.eventIndicator T C) (fun ω ↦ (T ω, X ω))
      (armMeasure P Z false) tx {true} from fun _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [setLIntegral_map hB
    (ProbabilityTheory.Kernel.measurable_coe _ (measurableSet_singleton true)) hY,
    ProbabilityTheory.setLIntegral_preimage_condDistrib hY hΔ.aemeasurable
    (measurableSet_singleton true) hB]; rfl

/-- Inverse probability of censoring weighting (IPCW) measure identity
`dF_{T^0, X^0}(t, x) = (G_0(t, x))⁻¹ dF_0^{(*)}(t, x)` under a.e. positivity of `G_0`. -/
theorem ipcw_measure_eq {P : Measure Ω} {Z : Ω → Bool} {T C : Ω → ℝ} {X : Ω → 𝒳}
    (hT : Measurable T) (hC : Measurable C) (hX : Measurable X)
    (hpos : ∀ᵐ tx ∂((armMeasure P Z false).map (fun ω ↦ (T ω, X ω))),
      0 < censoringPropensity P Z T C X tx) :
    (armMeasure P Z false).map (fun ω ↦ (T ω, X ω)) =
      (uncensoredControlLaw P Z T C X).withDensity
        (fun tx ↦ ENNReal.ofReal ((censoringPropensity P Z T C X tx)⁻¹)) := by
  let f₁ : ℝ × 𝒳 → ℝ≥0∞ := fun tx ↦ ENNReal.ofReal (censoringPropensity P Z T C X tx)
  let f₂ : ℝ × 𝒳 → ℝ≥0∞ := fun tx ↦ ENNReal.ofReal ((censoringPropensity P Z T C X tx)⁻¹)
  have hf₁ : Measurable f₁ := (measurable_censoringPropensity P Z T C X).ennreal_ofReal
  have hf₂ : Measurable f₂ := (measurable_censoringPropensity P Z T C X).inv.ennreal_ofReal
  rw [uncensoredControlLaw_eq_withDensity P Z hT hC hX]
  change _ = (((armMeasure P Z false).map fun ω ↦ (T ω, X ω)).withDensity f₁).withDensity f₂
  rw [← withDensity_mul _ hf₁ hf₂]
  have hae : f₁ * f₂ =ᵐ[(armMeasure P Z false).map (fun ω ↦ (T ω, X ω))] 1 := by
    filter_upwards [hpos] with tx htx
    rw [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_mul htx.le, mul_inv_cancel₀ htx.ne',
      ENNReal.ofReal_one]
  rw [withDensity_congr_ae hae, withDensity_one]

/-- IPCW Bochner integral identity: for any integrable `φ : ℝ × 𝒳 → E` under the latent
control-arm law, `∫ φ(T, X) dP_{Z=0} = ∫ G_0(t, x)⁻¹ • φ(t, x) dF_0^{(*)}(t, x)`. -/
theorem ipcw_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {Z : Ω → Bool} {T C : Ω → ℝ} {X : Ω → 𝒳}
    (hT : Measurable T) (hC : Measurable C) (hX : Measurable X)
    (hpos : ∀ᵐ tx ∂((armMeasure P Z false).map (fun ω ↦ (T ω, X ω))),
      0 < censoringPropensity P Z T C X tx)
    {φ : ℝ × 𝒳 → E} (hφ : Integrable φ ((armMeasure P Z false).map (fun ω ↦ (T ω, X ω)))) :
    ∫ ω, φ (T ω, X ω) ∂(armMeasure P Z false) =
      ∫ tx, (censoringPropensity P Z T C X tx)⁻¹ • φ tx ∂(uncensoredControlLaw P Z T C X) := by
  have hf₂ : Measurable fun tx : ℝ × 𝒳 ↦ ENNReal.ofReal ((censoringPropensity P Z T C X tx)⁻¹) :=
    (measurable_censoringPropensity P Z T C X).inv.ennreal_ofReal
  rw [← integral_map (hT.prodMk hX).aemeasurable hφ.aestronglyMeasurable,
    ipcw_measure_eq hT hC hX hpos, integral_withDensity_eq_integral_toReal_smul hf₂
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun tx ↦ ?_); dsimp
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (censoringPropensity_nonneg P Z T C X tx))]

private lemma condExp_eventIndicator_eq_censoring_ge {P0 : Measure Ω} [IsProbabilityMeasure P0]
    {T C : Ω → ℝ} (hT : Measurable T) (hC : Measurable C) (hInd : IndepFun C T P0) :
    P0⟦{ω | ProbabilityTheory.eventIndicator T C ω = true} |
      MeasurableSpace.comap T inferInstance⟧ =ᵐ[P0] fun ω ↦ P0.real {ω' | T ω ≤ C ω'} := by
  let g : ℝ → ℝ := fun t ↦ (P0.map C).real (Set.Ici t); have hg_meas : Measurable g :=
    Antitone.measurable fun _ _ hab ↦ measureReal_mono (Set.Ici_subset_Ici.mpr hab)
  have hg_eq : ∀ t : ℝ, g t = P0.real {ω' | t ≤ C ω'} := fun _ ↦
    map_measureReal_apply hC measurableSet_Ici
  have hmT : MeasurableSpace.comap T inferInstance ≤ ‹MeasurableSpace Ω› := hT.comap_le
  have hgT_sm : StronglyMeasurable[MeasurableSpace.comap T inferInstance]
      (fun ω ↦ P0.real {ω' | T ω ≤ C ω'}) := by
    rw [show (fun ω ↦ P0.real {ω' | T ω ≤ C ω'}) = g ∘ T from funext fun ω ↦ (hg_eq (T ω)).symm]
    exact (hg_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hgT_int : Integrable (fun ω ↦ P0.real {ω' | T ω ≤ C ω'}) P0 :=
    Integrable.of_bound (hgT_sm.mono hmT).aestronglyMeasurable 1 (Filter.Eventually.of_forall
      fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hsΔ : MeasurableSet {ω | ProbabilityTheory.eventIndicator T C ω = true} :=
    ProbabilityTheory.measurable_eventIndicator hT hC (measurableSet_singleton true)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmT ((integrable_const (1 : ℝ)).indicator hsΔ)
    (fun _ _ _ ↦ hgT_int.integrableOn) (fun s hs _ ↦ ?_) hgT_sm.aestronglyMeasurable).symm
  rcases hs with ⟨E, hE, rfl⟩
  rw [setIntegral_indicator hsΔ, setIntegral_const, smul_eq_mul, mul_one]
  have hprod : HasLaw (fun ω ↦ (T ω, C ω)) ((P0.map T).prod (P0.map C)) P0 :=
    hInd.symm.hasLaw_prod ⟨hT.aemeasurable, rfl⟩ ⟨hC.aemeasurable, rfl⟩
  let U : Set (ℝ × ℝ) := {tc | tc.1 ∈ E ∧ tc.1 ≤ tc.2}; have hU_meas : MeasurableSet U :=
    (hE.preimage measurable_fst).inter (measurableSet_le measurable_fst measurable_snd)
  symm; have hpre : T ⁻¹' E ∩ {ω | ProbabilityTheory.eventIndicator T C ω = true} =
      (fun ω ↦ (T ω, C ω)) ⁻¹' U := by ext ω; simp [U]
  have hUeq : P0 ((fun ω ↦ (T ω, C ω)) ⁻¹' U) = ((P0.map T).prod (P0.map C)) U :=
    hprod.measure_eq hU_meas
  rw [measureReal_def, hpre, hUeq, ← measureReal_def, ← integral_indicator_one hU_meas,
    show (1 : ℝ × ℝ → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
    integral_prod _ ((integrable_const (1 : ℝ)).indicator hU_meas)]
  have hinner : ∀ t : ℝ, (∫ c : ℝ, U.indicator (fun _ ↦ (1 : ℝ)) (t, c) ∂(P0.map C)) =
      E.indicator g t := fun t ↦ by
    by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ht]; dsimp [g]; rw [← integral_indicator_one measurableSet_Ici]
      exact integral_congr_ae (Filter.Eventually.of_forall fun c ↦ by
        by_cases htc : t ≤ c <;> simp [U, ht, htc])
    · rw [Set.indicator_of_notMem ht]; convert integral_zero ℝ ℝ using 2 with c; simp [U, ht]
  simp_rw [hinner]
  rw [integral_indicator hE, setIntegral_map hE hg_meas.aestronglyMeasurable hT.aemeasurable]
  exact setIntegral_congr_fun (hT hE) fun ω _ ↦ hg_eq (T ω)

/-- Conditional independence reduction of the censoring propensity: under `C ⟂ T | Z = false` and
`Δ ⟂ X | T, Z = false` (with positive control-arm mass), `censoringPropensity P Z T C X (t, x)`
equals `(armMeasure P Z false).real {ω | t ≤ C ω}` almost everywhere under the control-arm law of
`(T, X)`. -/
theorem censoringPropensity_eq_arm_censoring_ge [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → Bool} {T C : Ω → ℝ} {X : Ω → 𝒳}
    (hZ0 : P {ω | Z ω = false} ≠ 0) (hT : Measurable T) (hC : Measurable C) (hX : Measurable X)
    (hIndCT : IndepFun C T (armMeasure P Z false))
    (hCondΔX : (ProbabilityTheory.eventIndicator T C) ⟂ᵢ[T, hT; armMeasure P Z false] X) :
    ∀ᵐ tx ∂((armMeasure P Z false).map (fun ω ↦ (T ω, X ω))),
      censoringPropensity P Z T C X tx = (armMeasure P Z false).real {ω | tx.1 ≤ C ω} := by
  let P0 := armMeasure P Z false
  have : IsProbabilityMeasure P0 := isProbabilityMeasure_armMeasure hZ0
  let Y := fun ω ↦ (T ω, X ω); have hY : Measurable Y := hT.prodMk hX
  have : IsProbabilityMeasure (P0.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let g : ℝ → ℝ := fun t ↦ P0.real {ω | t ≤ C ω}; have hg_meas : Measurable g := by
    rw [show g = fun t ↦ (P0.map C).real (Set.Ici t) from
      funext fun _ ↦ (map_measureReal_apply hC measurableSet_Ici).symm]
    exact Antitone.measurable fun _ _ hab ↦ measureReal_mono (Set.Ici_subset_Ici.mpr hab)
  let f₁ : ℝ × 𝒳 → ℝ≥0∞ := fun tx ↦ ENNReal.ofReal (censoringPropensity P Z T C X tx)
  let f₂ : ℝ × 𝒳 → ℝ≥0∞ := fun tx ↦ ENNReal.ofReal (g tx.1)
  have hf₁ : Measurable f₁ := (measurable_censoringPropensity P Z T C X).ennreal_ofReal
  have hf₂ : Measurable f₂ := (hg_meas.comp measurable_fst).ennreal_ofReal
  have hd_eq : (P0.map Y).withDensity f₁ = (P0.map Y).withDensity f₂ := by
    rw [← uncensoredControlLaw_eq_withDensity P Z hT hC hX,
      uncensoredControlLaw_eq_map_latent P Z hT hC X]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_; let Δ := ProbabilityTheory.eventIndicator T C
    have hΔ : Measurable Δ := ProbabilityTheory.measurable_eventIndicator hT hC
    have hsΔ : MeasurableSet {ω | Δ ω = true} := hΔ (measurableSet_singleton true)
    have hsB : MeasurableSet (X ⁻¹' B) := hX hB
    have hmT : MeasurableSpace.comap T inferInstance ≤ ‹MeasurableSpace Ω› := hT.comap_le
    rw [Measure.map_apply hY (hA.prod hB), Measure.restrict_apply (hY (hA.prod hB)),
      Set.mk_preimage_prod, withDensity_apply _ (hA.prod hB)]
    have hfinR : ∫⁻ tx in A ×ˢ B, f₂ tx ∂(P0.map Y) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (setLIntegral_mono' (g := fun _ ↦ 1) (hA.prod hB)
        fun _ _ ↦ ENNReal.ofReal_le_one.mpr measureReal_le_one) (by simp [measure_lt_top]))
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top P0 _) hfinR]
    have hce_prod := (condIndepSet_iff _ hmT _ _ hsΔ hsB P0).mp
      ((condIndepFun_iff_condIndepSet_preimage hΔ hX).mp hCondΔX {true} B
        (measurableSet_singleton true) hB)
    have hgT_sm : StronglyMeasurable[MeasurableSpace.comap T inferInstance] (g ∘ T) :=
      (hg_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hindB_int : Integrable ((X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) P0 :=
      (integrable_const 1).indicator hsB
    have hindΔB_int : Integrable (({ω | Δ ω = true} ∩ X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) P0 :=
      (integrable_const 1).indicator (hsΔ.inter hsB)
    have hgTB_int : Integrable ((g ∘ T) * (X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) P0 :=
      hindB_int.bdd_mul (hgT_sm.mono hmT).aestronglyMeasurable (c := 1)
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Function.comp_apply, Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    have hae_ce := hce_prod.trans ((EventuallyEq.mul (condExp_eventIndicator_eq_censoring_ge hT hC
      hIndCT) EventuallyEq.rfl).trans (condExp_mul_of_stronglyMeasurable_left hgT_sm hgTB_int
      hindB_int).symm)
    have hL : (P0 ((T ⁻¹' A ∩ X ⁻¹' B) ∩ {ω | Δ ω = true})).toReal =
        ∫ ω in T ⁻¹' A, (({ω | Δ ω = true} ∩ X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) ω ∂P0 := by
      rw [setIntegral_indicator (hsΔ.inter hsB), setIntegral_const, Measure.real, smul_eq_mul,
        mul_one]; congr 2; ext ω; simp only [Set.mem_inter_iff]; tauto
    have h_int_eq :
        ∫ ω in T ⁻¹' A, (({ω | Δ ω = true} ∩ X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) ω ∂P0 =
        ∫ ω in T ⁻¹' A, ((g ∘ T) * (X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) ω ∂P0 := by
      rw [← setIntegral_condExp hmT hindΔB_int ⟨A, hA, rfl⟩,
        ← setIntegral_condExp hmT hgTB_int ⟨A, hA, rfl⟩]
      exact setIntegral_congr_ae (hT hA) (hae_ce.mono fun _ hω _ ↦ hω)
    have hmul_ind : (fun ω ↦ ((g ∘ T) * (X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) ω) =
        (X ⁻¹' B).indicator (g ∘ T) := by ext ω; by_cases hω : ω ∈ X ⁻¹' B <;> simp [hω]
    have hR : (∫⁻ tx in A ×ˢ B, f₂ tx ∂(P0.map Y)).toReal =
        ∫ ω in T ⁻¹' A ∩ X ⁻¹' B, (g ∘ T) ω ∂P0 := by
      rw [← integral_toReal hf₂.aemeasurable.restrict
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        show (fun tx : ℝ × 𝒳 ↦ (f₂ tx).toReal) = g ∘ Prod.fst from
          funext fun _ ↦ ENNReal.toReal_ofReal measureReal_nonneg,
        setIntegral_map (hA.prod hB) (hg_meas.comp measurable_fst).aestronglyMeasurable
          hY.aemeasurable]; rfl
    rw [hL, h_int_eq, hmul_ind, setIntegral_indicator hsB, ← hR]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hf₁.aemeasurable hf₂.aemeasurable).mp hd_eq]
    with tx htx
  have htr := congr_arg ENNReal.toReal htx; dsimp [f₁, f₂, g, P0] at htr
  rwa [ENNReal.toReal_ofReal (censoringPropensity_nonneg P Z T C X tx),
    ENNReal.toReal_ofReal measureReal_nonneg] at htr

/-- When `(armMeasure P Z false).map C` has no atoms, `(armMeasure P Z false).real {ω | t ≤ C ω}`
equals `survivalFun ((armMeasure P Z false).map C) t`. -/
theorem arm_censoring_ge_eq_survivalFun {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → Bool}
    {C : Ω → ℝ} (hZ0 : P {ω | Z ω = false} ≠ 0) (hC : Measurable C)
    [NullSingletonClass ((armMeasure P Z false).map C)] (t : ℝ) :
    (armMeasure P Z false).real {ω | t ≤ C ω} =
      ProbabilityTheory.survivalFun ((armMeasure P Z false).map C) t := by
  have : IsProbabilityMeasure (armMeasure P Z false) := isProbabilityMeasure_armMeasure hZ0
  have : IsProbabilityMeasure ((armMeasure P Z false).map C) :=
    (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).mpr inferInstance
  have hsing := ProbabilityTheory.measureReal_singleton_eq_sub_survivalFun
    ((armMeasure P Z false).map C) t
  rw [measureReal_def, measure_singleton, ENNReal.toReal_zero] at hsing
  change (armMeasure P Z false).real (C ⁻¹' Set.Ici t) = _
  rw [← map_measureReal_apply hC measurableSet_Ici, sub_eq_zero.mp hsing.symm]

/-- Under `C ⟂ T | Z = false`, `Δ ⟂ X | T, Z = false`, and continuous control-arm censoring,
`censoringPropensity P Z T C X (t, x)` matches `survivalFun ((armMeasure P Z false).map C) t`. -/
theorem censoringPropensity_ae_eq_survivalFun [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → Bool} {T C : Ω → ℝ} {X : Ω → 𝒳}
    (hZ0 : P {ω | Z ω = false} ≠ 0) (hT : Measurable T) (hC : Measurable C) (hX : Measurable X)
    [NullSingletonClass ((armMeasure P Z false).map C)]
    (hIndCT : IndepFun C T (armMeasure P Z false))
    (hCondΔX : (ProbabilityTheory.eventIndicator T C) ⟂ᵢ[T, hT; armMeasure P Z false] X) :
    ∀ᵐ tx ∂((armMeasure P Z false).map (fun ω ↦ (T ω, X ω))),
      censoringPropensity P Z T C X tx =
        ProbabilityTheory.survivalFun ((armMeasure P Z false).map C) tx.1 := by
  filter_upwards [censoringPropensity_eq_arm_censoring_ge hZ0 hT hC hX hIndCT hCondΔX] with tx htx
  rw [htx, arm_censoring_ge_eq_survivalFun hZ0 hC tx.1]

end IPCWAndPropensity

/-! ### Section 4.4: Regularized Weighted Empirical Risk, Representer System, and Closed Form -/

section WeightedRiskObjective

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [RKHS ℝ F 𝒳 H]

/-- Regularized IPCW empirical risk
`R̂_{ε,n}(f) = n⁻¹ ∑_{i=1}^n W_i ‖h_i - f(x_i)‖_H^2 + ε ‖f‖_F^2` on an `H`-valued RKHS `F`. -/
noncomputable def empiricalWeightedRisk {n : ℕ} (x : Fin n → 𝒳) (h : Fin n → H) (W : Fin n → ℝ)
    (ε : ℝ) (f : F) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, W i * ‖h i - f (x i)‖ ^ 2) + ε * ‖f‖ ^ 2

/-- Definitional equality for `empiricalWeightedRisk`. -/
theorem empiricalWeightedRisk_def {n : ℕ} (x : Fin n → 𝒳) (h : Fin n → H) (W : Fin n → ℝ)
    (ε : ℝ) (f : F) :
    empiricalWeightedRisk F x h W ε f =
      (n : ℝ)⁻¹ * (∑ i : Fin n, W i * ‖h i - f (x i)‖ ^ 2) + ε * ‖f‖ ^ 2 := by rfl

private noncomputable def weightedSampleEvalOp {n : ℕ} (x : Fin n → 𝒳) (W : Fin n → ℝ) :
    F →L[ℝ] PiLp 2 (fun _ : Fin n ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ √((n : ℝ)⁻¹ * W i) • RKHS.eval F (x i))

private lemma empiricalWeightedRisk_eq_tikhonovQuadObjective {n : ℕ} (x : Fin n → 𝒳)
    (h : Fin n → H) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) (ε : ℝ) (f : F) :
    empiricalWeightedRisk F x h W ε f =
      (weightedSampleEvalOp F x W).tikhonovQuadObjective ε
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ H)).symm
          (fun i ↦ √((n : ℝ)⁻¹ * W i) • h i)) f := by
  rw [empiricalWeightedRisk_def, ContinuousLinearMap.tikhonovQuadObjective_def,
    PiLp.norm_sq_eq_of_L2]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hWi : 0 ≤ (n : ℝ)⁻¹ * W i := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (hW i)
  have hcoord : (weightedSampleEvalOp F x W f -
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ H)).symm
        (fun j ↦ √((n : ℝ)⁻¹ * W j) • h j)).ofLp i =
      √((n : ℝ)⁻¹ * W i) • (f (x i) - h i) := by simp [weightedSampleEvalOp, smul_sub]
  rw [hcoord, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hWi,
    norm_sub_rev]; ring

end WeightedRiskObjective

section WeightedRiskMinimizer

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F 𝒳 H]

/-- Unique global minimizer `μ̂_{ε,n} ∈ F` of `empiricalWeightedRisk F x h W ε` for `0 < ε`. -/
noncomputable def weightedKRREstimator {n : ℕ} (x : Fin n → 𝒳) (h : Fin n → H) (W : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) : F :=
  (weightedSampleEvalOp F x W).tikhonovOp hε
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ H)).symm
      (fun i ↦ √((n : ℝ)⁻¹ * W i) • h i))

/-- Global optimality of `weightedKRREstimator` on `Set.univ` for `0 < ε` and `∀ i, 0 ≤ W i`. -/
theorem isMinOn_empiricalWeightedRisk_weightedKRREstimator {n : ℕ} (x : Fin n → 𝒳)
    (h : Fin n → H) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (empiricalWeightedRisk F x h W ε) Set.univ (weightedKRREstimator F x h W hε) := by
  intro f _; dsimp [IsMinOn, IsMinFilter]
  rw [empiricalWeightedRisk_eq_tikhonovQuadObjective F x h hW ε,
    empiricalWeightedRisk_eq_tikhonovQuadObjective F x h hW ε]
  exact (weightedSampleEvalOp F x W).tikhonovQuadObjective_tikhonovOp_le hε _ f

/-- Uniqueness of the global minimizer of `empiricalWeightedRisk F x h W ε`. -/
theorem eq_weightedKRREstimator_of_isMinOn {n : ℕ} (x : Fin n → 𝒳) (h : Fin n → H)
    {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) {f : F}
    (hf : IsMinOn (empiricalWeightedRisk F x h W ε) Set.univ f) :
    f = weightedKRREstimator F x h W hε := by
  refine (weightedSampleEvalOp F x W).eq_tikhonovOp_of_isMinOn hε _ fun g hg ↦ ?_
  have := hf hg; dsimp at this ⊢
  rwa [empiricalWeightedRisk_eq_tikhonovQuadObjective F x h hW ε,
    empiricalWeightedRisk_eq_tikhonovQuadObjective F x h hW ε] at this

/-- Existence and uniqueness of the global minimizer of `empiricalWeightedRisk` on `Set.univ`. -/
theorem existsUnique_isMinOn_empiricalWeightedRisk {n : ℕ} (x : Fin n → 𝒳) (h : Fin n → H)
    {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    ∃! f : F, IsMinOn (empiricalWeightedRisk F x h W ε) Set.univ f :=
  ⟨weightedKRREstimator F x h W hε,
    isMinOn_empiricalWeightedRisk_weightedKRREstimator F x h hW hε,
    fun _ hf ↦ eq_weightedKRREstimator_of_isMinOn F x h hW hε hf⟩

/-- First-order Euler--Lagrange variational characterization of the unique minimizer of
`empiricalWeightedRisk F x h W ε`. -/
theorem isMinOn_empiricalWeightedRisk_iff_eulerLagrange {n : ℕ} (x : Fin n → 𝒳) (h : Fin n → H)
    {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) (f : F) :
    IsMinOn (empiricalWeightedRisk F x h W ε) Set.univ f ↔
      ∀ g : F, (n : ℝ)⁻¹ * (∑ i : Fin n, W i * ⟪h i - f (x i), g (x i)⟫_ℝ) = ε * ⟪f, g⟫_ℝ := by
  let T := weightedSampleEvalOp F x W
  let y := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ H)).symm
    (fun i ↦ √((n : ℝ)⁻¹ * W i) • h i)
  have hinner_T : ∀ u g : F, ⟪T u - y, T g⟫_ℝ =
      -(n : ℝ)⁻¹ * (∑ i : Fin n, W i * ⟪h i - u (x i), g (x i)⟫_ℝ) := fun u g ↦ by
    rw [PiLp.inner_apply, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hWi : 0 ≤ (n : ℝ)⁻¹ * W i := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (hW i)
    have hc1 : (T u - y).ofLp i = √((n : ℝ)⁻¹ * W i) • (u (x i) - h i) := by
      simp [T, y, weightedSampleEvalOp, smul_sub]
    have hc2 : (T g).ofLp i = √((n : ℝ)⁻¹ * W i) • g (x i) := by simp [T, weightedSampleEvalOp]
    rw [hc1, hc2, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sq_sqrt hWi, show u (x i) - h i = -(h i - u (x i)) by abel, inner_neg_left]; ring
  refine ⟨fun hf g ↦ ?_, fun hel ↦ ?_⟩
  · rw [eq_weightedKRREstimator_of_isMinOn F x h hW hε hf]
    have h0 := T.inner_sub_add_tikhonovOp_eq_zero hε y g
    change ⟪T (weightedKRREstimator F x h W hε) - y, T g⟫_ℝ +
      ε * ⟪weightedKRREstimator F x h W hε, g⟫_ℝ = 0 at h0; rw [hinner_T] at h0; linarith
  · have hfeq : f = weightedKRREstimator F x h W hε := by
      refine (T.eq_tikhonovOp_iff_normal_eq hε y f).mpr (ext_inner_right ℝ fun g ↦ ?_)
      rw [T.inner_tikhonovNormalOp_left, T.adjoint_inner_left]
      have h1 := hinner_T f g; rw [inner_sub_left] at h1
      change ⟪T f, T g⟫_ℝ + ε * ⟪f, g⟫_ℝ = ⟪y, T g⟫_ℝ; linarith [hel g]
    rw [hfeq]; exact isMinOn_empiricalWeightedRisk_weightedKRREstimator F x h hW hε

/-- Every solution `c` of `∑_j W_i Γ(x_i, x_j) c_j + n ε c_i = W_i h_i` yields
`weightedKRREstimator` via `∑_j Γ(·, x_j) c_j`. -/
theorem weightedKRREstimator_eq_of_representer_eq {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳)
    (h : Fin n → H) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) {c : Fin n → H}
    (hc : ∀ i : Fin n,
      (∑ j : Fin n, W i • RKHS.kernel F (x i) (x j) (c j)) + ((n : ℝ) * ε) • c i = W i • h i) :
    weightedKRREstimator F x h W hε = ∑ j : Fin n, RKHS.kerFun F (x j) (c j) := by
  symm; refine eq_weightedKRREstimator_of_isMinOn F x h hW hε ?_
  rw [isMinOn_empiricalWeightedRisk_iff_eulerLagrange F x h hW hε]; intro g
  set f₀ : F := ∑ j : Fin n, RKHS.kerFun F (x j) (c j)
  have hf₀_eval : ∀ i : Fin n,
      f₀ (x i) = ∑ j : Fin n, RKHS.kernel F (x i) (x j) (c j) := fun i ↦ by
    rw [← RKHS.eval_apply (x i) f₀, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hf₀_inner : ⟪f₀, g⟫_ℝ = ∑ i : Fin n, ⟪c i, g (x i)⟫_ℝ := by
    rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ RKHS.kerFun_inner (x i) (c i) g
  have hrow : ∀ i : Fin n, W i * ⟪h i - f₀ (x i), g (x i)⟫_ℝ = ((n : ℝ) * ε) * ⟪c i, g (x i)⟫_ℝ :=
    fun i ↦ by
      have hi := hc i; rw [← Finset.smul_sum, ← hf₀_eval i] at hi
      have hsub : W i • (h i - f₀ (x i)) = ((n : ℝ) * ε) • c i := by
        rw [smul_sub, ← hi, add_sub_cancel_left]
      simpa [real_inner_smul_left] using congr_arg (fun v : H ↦ ⟪v, g (x i)⟫_ℝ) hsub
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [hrow, ← Finset.mul_sum, hf₀_inner]; field_simp [hn0]

/-- Existence and uniqueness of `c : Fin n → H` solving the weighted representer linear system
`∑_j W_i Γ(x_i, x_j) c_j + n ε c_i = W_i h_i`, yielding `weightedKRREstimator`. -/
theorem existsUnique_representer_empiricalWeightedRisk {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳)
    (h : Fin n → H) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    ∃! c : Fin n → H,
      (∀ i : Fin n,
        (∑ j : Fin n, W i • RKHS.kernel F (x i) (x j) (c j)) + ((n : ℝ) * ε) • c i = W i • h i) ∧
      weightedKRREstimator F x h W hε = ∑ j : Fin n, RKHS.kerFun F (x j) (c j) := by
  have hnε : 0 < (n : ℝ) * ε := mul_pos (Nat.cast_pos.mpr hn) hε
  let En := PiLp 2 (fun _ : Fin n ↦ H)
  let A : En →L[ℝ] F := ∑ j : Fin n, √(W j) • (RKHS.kerFun F (x j)).comp
    ((ContinuousLinearMap.proj j).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ H)).toContinuousLinearMap)
  have hA_apply : ∀ d : En, A d = ∑ j : Fin n, √(W j) • RKHS.kerFun F (x j) (d.ofLp j) :=
    fun _ ↦ by rw [sum_apply]; rfl
  have hA_adj : ∀ (f : F) (i : Fin n), (A.adjoint f).ofLp i = √(W i) • f (x i) := fun f i ↦ by
    have hadj_eq : A.adjoint f = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ H)).symm
        (fun j ↦ √(W j) • f (x j)) := by
      refine ext_inner_left ℝ fun d ↦ ?_
      rw [A.adjoint_inner_right, hA_apply, sum_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [real_inner_smul_left, RKHS.kerFun_inner]
      change √(W j) * ⟪d.ofLp j, f (x j)⟫_ℝ = ⟪d.ofLp j, √(W j) • f (x j)⟫_ℝ
      rw [real_inner_smul_right]
    rw [hadj_eq]; rfl
  let rhs : En := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ H)).symm
    (fun i ↦ √(W i) • h i)
  let d : En := (A.tikhonovNormalEquiv hnε).symm rhs
  let c₀ : Fin n → H := fun i ↦ √(W i) • d.ofLp i
  have hc₀_sys : ∀ i : Fin n, (∑ j : Fin n, W i • RKHS.kernel F (x i) (x j) (c₀ j)) +
      ((n : ℝ) * ε) • c₀ i = W i • h i := by
    intro i; have hi := congr_arg (fun z : En ↦ √(W i) • z.ofLp i)
      (A.tikhonovNormalOp_tikhonovNormalEquiv_symm hnε rhs)
    rw [ContinuousLinearMap.tikhonovNormalOp_apply] at hi
    change √(W i) • ((A.adjoint (A d)).ofLp i + (((n : ℝ) * ε) • d.ofLp i)) =
      √(W i) • (√(W i) • h i) at hi
    have hAd_eval : (A d) (x i) = ∑ j : Fin n, RKHS.kernel F (x i) (x j) (c₀ j) := by
      rw [← RKHS.eval_apply (x i) (A d), hA_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply, ← map_smul]
    have h1 : √(W i) • ((A.adjoint (A d)).ofLp i + ((n : ℝ) * ε) • d.ofLp i) =
        (∑ j : Fin n, W i • RKHS.kernel F (x i) (x j) (c₀ j)) + ((n : ℝ) * ε) • c₀ i := by
      rw [hA_adj (A d) i, hAd_eval, smul_add, smul_smul, Real.mul_self_sqrt (hW i),
        Finset.smul_sum, smul_smul, mul_comm √(W i) ((n : ℝ) * ε), ← smul_smul]
    rwa [h1, show √(W i) • (√(W i) • h i) = W i • h i by
      rw [smul_smul, Real.mul_self_sqrt (hW i)]] at hi
  refine ⟨c₀, ⟨hc₀_sys, weightedKRREstimator_eq_of_representer_eq F hn x h hW hε hc₀_sys⟩, ?_⟩
  rintro c ⟨hc_sys, _⟩; funext i
  let u : Fin n → H := c - c₀; let g : F := ∑ j : Fin n, RKHS.kerFun F (x j) (u j)
  have hu_eq : ∀ k : Fin n, u k = (-(((n : ℝ) * ε)⁻¹ * W k)) • g (x k) := fun k ↦ by
    have hk : ((∑ j : Fin n, W k • RKHS.kernel F (x k) (x j) (c j)) + ((n : ℝ) * ε) • c k) -
        ((∑ j : Fin n, W k • RKHS.kernel F (x k) (x j) (c₀ j)) + ((n : ℝ) * ε) • c₀ k) = 0 := by
      rw [hc_sys k, hc₀_sys k, sub_self]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib] at hk
    have hsum_u : (∑ j : Fin n,
        (W k • RKHS.kernel F (x k) (x j) (c j) - W k • RKHS.kernel F (x k) (x j) (c₀ j))) =
        W k • g (x k) := by
      rw [show g (x k) = ∑ j : Fin n, RKHS.kernel F (x k) (x j) (u j) by
        rw [← RKHS.eval_apply (x k) g, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← smul_sub, ← map_sub]; rfl
    rw [hsum_u, ← smul_sub] at hk
    have hk' := congr_arg (fun v : H ↦ ((n : ℝ) * ε)⁻¹ • v) (eq_neg_of_add_eq_zero_right hk)
    change ((n : ℝ) * ε)⁻¹ • (((n : ℝ) * ε) • u k) = ((n : ℝ) * ε)⁻¹ • -(W k • g (x k)) at hk'
    rwa [smul_smul, inv_mul_cancel₀ hnε.ne', one_smul, smul_neg, smul_smul, ← neg_smul] at hk'
  have hgnorm : ‖g‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_nonpos fun k _ ↦ ?_
    rw [RKHS.kerFun_inner, hu_eq k, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [mul_nonneg (mul_nonneg (inv_nonneg.mpr hnε.le) (hW k)) (sq_nonneg ‖g (x k)‖)]
  have hg0 : g = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hgnorm (sq_nonneg _)))
  exact sub_eq_zero.mp (by simpa [u, hg0] using hu_eq i)

end WeightedRiskMinimizer

/-! ### Section 4.5: Scalar-Identity Gram Matrix Closed-Form Estimator -/

section GramMatrices

variable {𝒳 : Type*} (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G] [RKHS ℝ G 𝒳 ℝ]

private lemma scalarKernel_symm (a b : 𝒳) : RKHS.kernel G a b 1 = RKHS.kernel G b a 1 := by
  have h1 := RKHS.kernel_inner (H := G) a b (1 : ℝ) 1
  have h2 := RKHS.kernel_inner (H := G) b a (1 : ℝ) 1
  simp only [RCLike.inner_apply, conj_trivial, one_mul] at h1 h2; rw [h1, real_inner_comm, ← h2]

/-- Control-sample covariate Gram matrix `K_{ij} = k(x_i, x_j)` for a scalar RKHS `G` on `𝒳`. -/
noncomputable def gramMatrix {n : ℕ} (x : Fin n → 𝒳) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ RKHS.kernel G (x i) (x j) 1

/-- Definitional equality for `gramMatrix`. -/
theorem gramMatrix_def {n : ℕ} (x : Fin n → 𝒳) :
    gramMatrix G x = Matrix.of fun i j ↦ RKHS.kernel G (x i) (x j) 1 := by rfl

@[simp, grind =]
theorem gramMatrix_apply {n : ℕ} (x : Fin n → 𝒳) (i j : Fin n) :
    gramMatrix G x i j = RKHS.kernel G (x i) (x j) 1 := by rfl

theorem transpose_gramMatrix {n : ℕ} (x : Fin n → 𝒳) : (gramMatrix G x)ᵀ = gramMatrix G x := by
  ext i j; exact scalarKernel_symm G (x j) (x i)

/-- Control-to-treated cross-Gram matrix `K̃_{ij} = k(x_i, x1_j)` for a scalar RKHS `G` on `𝒳`. -/
noncomputable def crossGramMatrix {n m : ℕ} (x : Fin n → 𝒳) (x1 : Fin m → 𝒳) :
    Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ RKHS.kernel G (x i) (x1 j) 1

/-- Definitional equality for `crossGramMatrix`. -/
theorem crossGramMatrix_def {n m : ℕ} (x : Fin n → 𝒳) (x1 : Fin m → 𝒳) :
    crossGramMatrix G x x1 = Matrix.of fun i j ↦ RKHS.kernel G (x i) (x1 j) 1 := by rfl

@[simp, grind =]
theorem crossGramMatrix_apply {n m : ℕ} (x : Fin n → 𝒳) (x1 : Fin m → 𝒳) (i : Fin n) (j : Fin m) :
    crossGramMatrix G x x1 i j = RKHS.kernel G (x i) (x1 j) 1 := by rfl

/-- Invertibility of `Matrix.diagonal W * gramMatrix G x + (n * ε) • 1`. -/
theorem isUnit_diag_mul_gramMatrix_add_smul_one {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳)
    {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (Matrix.diagonal W * gramMatrix G x +
      ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  let M := Matrix.diagonal W * gramMatrix G x + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hnε : 0 < (n : ℝ) * ε := mul_pos (Nat.cast_pos.mpr hn) hε
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin M)).mpr fun v hv ↦ ?_
  let g : G := ∑ j : Fin n, v j • RKHS.kerFun G (x j) 1
  have hv_eq : ∀ i : Fin n, v i = -(((n : ℝ) * ε)⁻¹ * W i) * g (x i) := fun i ↦ by
    have hi : (M *ᵥ v) i = 0 := congr_fun hv i
    have hMi : (M *ᵥ v) i = W i * g (x i) + ((n : ℝ) * ε) * v i := by
      rw [show g (x i) = (gramMatrix G x *ᵥ v) i by
        rw [← RKHS.eval_apply (x i) g, map_sum, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]]
      simp only [M, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hMi] at hi; calc v i = ((n : ℝ) * ε)⁻¹ * (((n : ℝ) * ε) * v i) := by field_simp [hnε.ne']
      _ = ((n : ℝ) * ε)⁻¹ * (-(W i * g (x i))) := by congr 1; linarith
      _ = -(((n : ℝ) * ε)⁻¹ * W i) * g (x i) := by ring
  have hgnorm : ‖g‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [real_inner_smul_left, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one,
      hv_eq i]
    linarith [mul_nonneg (mul_nonneg (inv_nonneg.mpr hnε.le) (hW i)) (sq_nonneg (g (x i)))]
  have hg0 : g = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hgnorm (sq_nonneg _)))
  funext i; simp [hv_eq i, hg0]

/-- Invertibility of `gramMatrix G x * Matrix.diagonal W + (n * ε) • 1`. -/
theorem isUnit_gramMatrix_mul_diag_add_smul_one {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳)
    {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (gramMatrix G x * Matrix.diagonal W +
      ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have htr : (Matrix.diagonal W * gramMatrix G x +
      ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      gramMatrix G x * Matrix.diagonal W + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, transpose_gramMatrix,
      Matrix.diagonal_transpose, Matrix.transpose_smul, Matrix.transpose_one]
  rw [← htr, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_diag_mul_gramMatrix_add_smul_one G hn x hW hε

/-- Scalar counterfactual weight vector `β = (K W + n ε I)⁻¹ (K̃ 1_m)`. -/
noncomputable def counterfactualWeights {n m : ℕ} (x : Fin n → 𝒳) (x1 : Fin m → 𝒳)
    (W : Fin n → ℝ) (ε : ℝ) : Fin n → ℝ :=
  (gramMatrix G x * Matrix.diagonal W + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
    (crossGramMatrix G x x1 *ᵥ fun _ : Fin m ↦ (m : ℝ)⁻¹)

/-- Definitional equality for `counterfactualWeights`. -/
theorem counterfactualWeights_def {n m : ℕ} (x : Fin n → 𝒳) (x1 : Fin m → 𝒳)
    (W : Fin n → ℝ) (ε : ℝ) :
    counterfactualWeights G x x1 W ε =
      (gramMatrix G x * Matrix.diagonal W + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        (crossGramMatrix G x x1 *ᵥ fun _ : Fin m ↦ (m : ℝ)⁻¹) := by rfl
end GramMatrices

section ClosedFormEstimator

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (G F : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ F 𝒳 H]

/-- Closed-form matrix solution `C = (W K + n ε I)⁻¹ W H` for `weightedKRREstimator`. -/
theorem weightedKRREstimator_scalarId_closed_form (hΓ : IsScalarIdRKHS G F) {n : ℕ} (hn : 0 < n)
    (x : Fin n → 𝒳) (h : Fin n → H) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    weightedKRREstimator F x h W hε = ∑ i : Fin n, RKHS.kerFun F (x i)
      (∑ r : Fin n, (((Matrix.diagonal W * gramMatrix G x +
        ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ i r) * W r) • h r) := by
  let M₁ := Matrix.diagonal W * gramMatrix G x + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hu : IsUnit M₁.det :=
    (Matrix.isUnit_iff_isUnit_det M₁).mp (isUnit_diag_mul_gramMatrix_add_smul_one G hn x hW hε)
  refine weightedKRREstimator_eq_of_representer_eq F hn x h hW hε fun i ↦ ?_
  have hL : ∑ j : Fin n, W i • RKHS.kernel F (x i) (x j) (∑ r : Fin n, (M₁⁻¹ j r * W r) • h r) =
      ∑ r : Fin n, (∑ j : Fin n, (W i * gramMatrix G x i j) * M₁⁻¹ j r * W r) • h r := by
    have hj : ∀ j : Fin n, W i • RKHS.kernel F (x i) (x j) (∑ r : Fin n, (M₁⁻¹ j r * W r) • h r) =
        ∑ r : Fin n, ((W i * gramMatrix G x i j) * M₁⁻¹ j r * W r) • h r := fun j ↦ by
      rw [show (RKHS.kernel F (x i) (x j)) (∑ r : Fin n, (M₁⁻¹ j r * W r) • h r) =
          gramMatrix G x i j • ∑ r : Fin n, (M₁⁻¹ j r * W r) • h r by
        rw [hΓ (x i) (x j), smul_apply, ContinuousLinearMap.id_apply, gramMatrix_apply],
        smul_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]; ring_nf
    simp_rw [hj]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul ..).symm
  have hR : ((n : ℝ) * ε) • (∑ r : Fin n, (M₁⁻¹ i r * W r) • h r) =
      ∑ r : Fin n, (((n : ℝ) * ε) * M₁⁻¹ i r * W r) • h r := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, ← mul_assoc]
  have hterm : (∑ j : Fin n, W i • RKHS.kernel F (x i) (x j)
        (∑ r : Fin n, (M₁⁻¹ j r * W r) • h r)) +
      ((n : ℝ) * ε) • (∑ r : Fin n, (M₁⁻¹ i r * W r) • h r) =
      ∑ r : Fin n, ((M₁ * M₁⁻¹) i r * W r) • h r := by
    rw [hL, hR, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← add_smul]; congr 1
    have hMij : ∀ j : Fin n, M₁ i j = W i * gramMatrix G x i j +
        ((n : ℝ) * ε) * (1 : Matrix (Fin n) (Fin n) ℝ) i j := fun _ ↦ by
      simp [M₁, Matrix.diagonal_mul]
    calc (∑ j : Fin n, W i * gramMatrix G x i j * M₁⁻¹ j r * W r) + (n : ℝ) * ε * M₁⁻¹ i r * W r
        = (∑ j : Fin n, (W i * gramMatrix G x i j +
            ((n : ℝ) * ε) * (1 : Matrix (Fin n) (Fin n) ℝ) i j) * M₁⁻¹ j r) * W r := by
          simp [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Matrix.one_apply]
      _ = (M₁ * M₁⁻¹) i r * W r := by simp_rw [← hMij, Matrix.mul_apply]
  rw [hterm, Matrix.mul_nonsing_inv M₁ hu]; simp [Matrix.one_apply]

/-- Closed-form identity `m⁻¹ ∑_{j=1}^m f̂(x1_j) = ∑_{r=1}^n (W_r β_r) • h_r`. -/
theorem counterfactualEstimator_eq_weighted_sum (hΓ : IsScalarIdRKHS G F) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (x : Fin n → 𝒳) (x1 : Fin m → 𝒳) (h : Fin n → H)
    {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    let _ := hm
    (m : ℝ)⁻¹ • (∑ j : Fin m, weightedKRREstimator F x h W hε (x1 j)) =
      ∑ r : Fin n, (W r * counterfactualWeights G x x1 W ε r) • h r := by
  let M₁ := Matrix.diagonal W * gramMatrix G x + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let M₂ := gramMatrix G x * Matrix.diagonal W + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hinv_tr : (M₁⁻¹)ᵀ = M₂⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]; simp [M₁, M₂, Matrix.transpose_add, Matrix.transpose_mul,
      transpose_gramMatrix, Matrix.diagonal_transpose]
  let c : Fin n → H := fun i ↦ ∑ r : Fin n, (M₁⁻¹ i r * W r) • h r
  have heval : ∀ j : Fin m, weightedKRREstimator F x h W hε (x1 j) =
      ∑ i : Fin n, crossGramMatrix G x x1 i j • c i := fun j ↦ by
    rw [← RKHS.eval_apply (x1 j), weightedKRREstimator_scalarId_closed_form G F hΓ hn x h hW hε,
      map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RKHS.eval_apply, RKHS.kerFun_apply, hΓ (x1 j) (x i), smul_apply,
      ContinuousLinearMap.id_apply, scalarKernel_symm G (x1 j) (x i), crossGramMatrix_apply]
  let μvec : Fin n → ℝ := crossGramMatrix G x x1 *ᵥ fun _ : Fin m ↦ (m : ℝ)⁻¹
  have hrow : (m : ℝ)⁻¹ • (∑ j : Fin m, weightedKRREstimator F x h W hε (x1 j)) =
      ∑ i : Fin n, μvec i • c i := by
    simp_rw [heval, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1; simp [μvec, Matrix.mulVec, dotProduct, mul_comm]
  rw [hrow]; simp_rw [c, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.sum_smul]; congr 1
  have hβr : counterfactualWeights G x x1 W ε r = ∑ i : Fin n, M₁⁻¹ i r * μvec i := by
    rw [counterfactualWeights_def, show gramMatrix G x * Matrix.diagonal W +
      ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ) = M₂ from rfl, ← hinv_tr]
    simp [Matrix.mulVec, dotProduct, μvec]
  rw [hβr, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
end ClosedFormEstimator

/-! ### Section 5.1: Population and Weighted Empirical Covariance Operators -/

section RankOneHelper
private noncomputable def rankOneOuterCLM (G H : Type*) [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    G →L[ℝ] H →L[ℝ] (G →L[ℝ] H) := (ContinuousLinearMap.smulRightL ℝ G H).comp (innerSL ℝ)

private lemma rankOneOuterCLM_kerFun {𝒳 𝒯 G H : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H 𝒯 ℝ] (x : 𝒳) (t : 𝒯) :
    rankOneOuterCLM G H (RKHS.kerFun G x 1) (RKHS.kerFun H t 1) =
      (RKHS.kerFun H t).comp (RKHS.eval G x) := by
  ext f; have h1 : ⟪RKHS.kerFun G x 1, f⟫_ℝ = f x := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  have h2 : RKHS.kerFun H t (f x) = f x • RKHS.kerFun H t 1 := by
    simpa using (RKHS.kerFun H t).map_smul (f x) (1 : ℝ)
  simp [rankOneOuterCLM, h1, h2]
end RankOneHelper

section PopulationCovariance
variable {𝒳 𝒯 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
  (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H 𝒯 ℝ]

/-- Population cross-covariance operator `𝒞_{TX} : G →L[ℝ] H` with respect to `μ`. -/
noncomputable def covOp (μ : Measure (𝒳 × 𝒯)) : G →L[ℝ] H :=
  ∫ xt, (RKHS.kerFun H xt.2).comp (RKHS.eval G xt.1) ∂μ

/-- Definitional equality for `covOp`. -/
theorem covOp_def (μ : Measure (𝒳 × 𝒯)) :
    covOp G H μ = ∫ xt, (RKHS.kerFun H xt.2).comp (RKHS.eval G xt.1) ∂μ := by rfl

private lemma integrable_covOp_integrand [CompleteSpace G] {μ : Measure (𝒳 × 𝒯)}
    (hG : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun G xt.1 1) μ)
    (hH : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun H xt.2 1) μ)
    (hint : Integrable (fun xt : 𝒳 × 𝒯 ↦ ‖RKHS.kerFun H xt.2 1‖ * ‖RKHS.kerFun G xt.1 1‖) μ) :
    Integrable (fun xt : 𝒳 × 𝒯 ↦ (RKHS.kerFun H xt.2).comp (RKHS.eval G xt.1)) μ := by
  rw [show (fun xt : 𝒳 × 𝒯 ↦ (RKHS.kerFun H xt.2).comp (RKHS.eval G xt.1)) =
    fun xt ↦ rankOneOuterCLM G H (RKHS.kerFun G xt.1 1) (RKHS.kerFun H xt.2 1) from
    funext fun xt ↦ (rankOneOuterCLM_kerFun xt.1 xt.2).symm]
  refine hint.mono' ((rankOneOuterCLM G H).aestronglyMeasurable_comp₂ hG hH)
    (Filter.Eventually.of_forall fun xt ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun f ↦ ?_)
  simp only [rankOneOuterCLM_kerFun, ContinuousLinearMap.comp_apply, RKHS.eval_apply]
  have h1 : |f xt.1| ≤ ‖RKHS.kerFun G xt.1 1‖ * ‖f‖ := by
    rw [show f xt.1 = ⟪RKHS.kerFun G xt.1 1, f⟫_ℝ by
      rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]]
    exact abs_real_inner_le_norm _ _
  rw [show RKHS.kerFun H xt.2 (f xt.1) = f xt.1 • RKHS.kerFun H xt.2 1 by
    simpa using (RKHS.kerFun H xt.2).map_smul (f xt.1) (1 : ℝ), norm_smul, Real.norm_eq_abs]
  calc |f xt.1| * ‖RKHS.kerFun H xt.2 1‖ ≤ (‖RKHS.kerFun G xt.1 1‖ * ‖f‖) *
        ‖RKHS.kerFun H xt.2 1‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = (‖RKHS.kerFun H xt.2 1‖ * ‖RKHS.kerFun G xt.1 1‖) * ‖f‖ := by ring

/-- Action of `covOp`: `covOp G H μ f = ∫ f(x) • l(·, t) dμ(x, t)`. -/
theorem covOp_apply [CompleteSpace G] {μ : Measure (𝒳 × 𝒯)}
    (hG : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun G xt.1 1) μ)
    (hH : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun H xt.2 1) μ)
    (hint : Integrable (fun xt : 𝒳 × 𝒯 ↦ ‖RKHS.kerFun H xt.2 1‖ * ‖RKHS.kerFun G xt.1 1‖) μ)
    (f : G) : covOp G H μ f = ∫ xt, f xt.1 • RKHS.kerFun H xt.2 1 ∂μ := by
  rw [covOp_def, ContinuousLinearMap.integral_apply (integrable_covOp_integrand G H hG hH hint) f]
  exact integral_congr_ae (Filter.Eventually.of_forall fun xt ↦ by
    simpa using (RKHS.kerFun H xt.2).map_smul (f xt.1) (1 : ℝ))

/-- Inner-product covariance identity `⟪h, covOp G H μ f⟫_ℝ = ∫ h(t) * f(x) dμ(x, t)`. -/
theorem inner_covOp [CompleteSpace G] {μ : Measure (𝒳 × 𝒯)}
    (hG : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun G xt.1 1) μ)
    (hH : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun H xt.2 1) μ)
    (hint : Integrable (fun xt : 𝒳 × 𝒯 ↦ ‖RKHS.kerFun H xt.2 1‖ * ‖RKHS.kerFun G xt.1 1‖) μ)
    (h : H) (f : G) : ⟪h, covOp G H μ f⟫_ℝ = ∫ xt, h xt.2 * f xt.1 ∂μ := by
  have hint_f : Integrable (fun xt : 𝒳 × 𝒯 ↦ f xt.1 • RKHS.kerFun H xt.2 1) μ :=
    ((ContinuousLinearMap.apply ℝ H f).integrable_comp
      (integrable_covOp_integrand G H hG hH hint)).congr (Filter.Eventually.of_forall fun xt ↦ by
        simpa using (RKHS.kerFun H xt.2).map_smul (f xt.1) (1 : ℝ))
  rw [covOp_apply G H hG hH hint f]
  have hclm := (innerSL ℝ h).integral_comp_comm hint_f; dsimp at hclm; rw [← hclm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xt ↦ ?_); dsimp
  rw [real_inner_smul_right, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul,
    mul_comm]
end PopulationCovariance

section PopulationAutoCovariance
variable {𝒳 : Type*} [MeasurableSpace 𝒳] (G : Type*) [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] [CompleteSpace G] [RKHS ℝ G 𝒳 ℝ]

/-- Population marginal auto-covariance operator `𝒞_{XX} : G →L[ℝ] G` with respect to `μX`. -/
noncomputable def covOpSelf (μX : Measure 𝒳) : G →L[ℝ] G :=
  ∫ x, (RKHS.kerFun G x).comp (RKHS.eval G x) ∂μX

/-- Definitional equality for `covOpSelf`. -/
theorem covOpSelf_def (μX : Measure 𝒳) :
    covOpSelf G μX = ∫ x, (RKHS.kerFun G x).comp (RKHS.eval G x) ∂μX := by rfl

/-- `covOpSelf G μX` equals `covOp G G (μX.map (fun x ↦ (x, x)))`. -/
theorem covOpSelf_eq_covOp_diag {μX : Measure 𝒳}
    (hG : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) μX) :
    covOpSelf G μX = covOp G G (μX.map fun x ↦ (x, x)) := by
  rw [covOp_def, covOpSelf_def]
  have hdiag : Measurable (fun x : 𝒳 ↦ (x, x)) := measurable_id.prodMk measurable_id
  let μdiag := μX.map fun x ↦ (x, x)
  have h1 : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) (μdiag.map Prod.fst) := by
    rwa [Measure.map_map measurable_fst hdiag, show Prod.fst ∘ (fun x : 𝒳 ↦ (x, x)) = id from rfl,
      Measure.map_id]
  have h2 : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) (μdiag.map Prod.snd) := by
    rwa [Measure.map_map measurable_snd hdiag, show Prod.snd ∘ (fun x : 𝒳 ↦ (x, x)) = id from rfl,
      Measure.map_id]
  have hasm_map : AEStronglyMeasurable
      (fun xx : 𝒳 × 𝒳 ↦ (RKHS.kerFun G xx.2).comp (RKHS.eval G xx.1)) μdiag := by
    rw [show (fun xx : 𝒳 × 𝒳 ↦ (RKHS.kerFun G xx.2).comp (RKHS.eval G xx.1)) =
      fun xx ↦ rankOneOuterCLM G G (RKHS.kerFun G xx.1 1) (RKHS.kerFun G xx.2 1) from
      funext fun xx ↦ (rankOneOuterCLM_kerFun xx.1 xx.2).symm]
    exact (rankOneOuterCLM G G).aestronglyMeasurable_comp₂
      (h1.comp_measurable measurable_fst) (h2.comp_measurable measurable_snd)
  exact (integral_map hdiag.aemeasurable hasm_map).symm

/-- Self-adjointness and positivity of `covOpSelf G μX`. -/
theorem isPositive_covOpSelf {μX : Measure 𝒳}
    (hG : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) μX)
    (hint : Integrable (fun x : 𝒳 ↦ ‖RKHS.kerFun G x 1‖ ^ 2) μX) :
    (covOpSelf G μX).IsPositive := by
  have hasm_op :
      AEStronglyMeasurable (fun x : 𝒳 ↦ (RKHS.kerFun G x).comp (RKHS.eval G x)) μX := by
    rw [show (fun x : 𝒳 ↦ (RKHS.kerFun G x).comp (RKHS.eval G x)) =
      fun x ↦ rankOneOuterCLM G G (RKHS.kerFun G x 1) (RKHS.kerFun G x 1) from
      funext fun x ↦ (rankOneOuterCLM_kerFun x x).symm]
    exact (rankOneOuterCLM G G).aestronglyMeasurable_comp₂ hG hG
  have hint_op : Integrable (fun x : 𝒳 ↦ (RKHS.kerFun G x).comp (RKHS.eval G x)) μX := by
    refine hint.mono' hasm_op (Filter.Eventually.of_forall fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun f ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, RKHS.eval_apply,
      show RKHS.kerFun G x (f x) = f x • RKHS.kerFun G x 1 by
        simpa using (RKHS.kerFun G x).map_smul (f x) (1 : ℝ), norm_smul, Real.norm_eq_abs]
    have hfx : |f x| ≤ ‖RKHS.kerFun G x 1‖ * ‖f‖ := by
      rw [show f x = ⟪RKHS.kerFun G x 1, f⟫_ℝ by
        rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]]
      exact abs_real_inner_le_norm _ _
    calc |f x| * ‖RKHS.kerFun G x 1‖ ≤ (‖RKHS.kerFun G x 1‖ * ‖f‖) * ‖RKHS.kerFun G x 1‖ :=
          mul_le_mul_of_nonneg_right hfx (norm_nonneg _)
      _ = ‖RKHS.kerFun G x 1‖ ^ 2 * ‖f‖ := by ring
  have hinner : ∀ g f : G, ⟪g, covOpSelf G μX f⟫_ℝ = ∫ x, g x * f x ∂μX := fun g f ↦ by
    have hint_f : Integrable (fun x : 𝒳 ↦ ((RKHS.kerFun G x).comp (RKHS.eval G x)) f) μX :=
      (ContinuousLinearMap.apply ℝ G f).integrable_comp hint_op
    rw [covOpSelf_def, ContinuousLinearMap.integral_apply hint_op f,
      show (∫ x, ((RKHS.kerFun G x).comp (RKHS.eval G x)) f ∂μX) = _ from rfl]
    have hcomm := ((innerSL ℝ g).integral_comp_comm hint_f).symm
    change (innerSL ℝ g) (∫ x, ((RKHS.kerFun G x).comp (RKHS.eval G x)) f ∂μX) = _
    rw [hcomm]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, RKHS.eval_apply]
    rw [show RKHS.kerFun G x (f x) = f x • RKHS.kerFun G x 1 by
      simpa using (RKHS.kerFun G x).map_smul (f x) (1 : ℝ), real_inner_smul_right,
      RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul, mul_comm]
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_, fun f ↦ ?_⟩
  · change ⟪covOpSelf G μX f, g⟫_ℝ = ⟪f, covOpSelf G μX g⟫_ℝ
    rw [real_inner_comm, hinner g f, hinner f g]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
      hinner f f]; exact integral_nonneg fun x ↦ mul_self_nonneg (f x)

/-- Topological linear isomorphism `(covOpSelf G μX + ε • id_G) : G ≃L[ℝ] G` for `0 < ε`. -/
noncomputable def covOpResolventEquiv (μX : Measure 𝒳)
    (hG : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) μX)
    (hint : Integrable (fun x : 𝒳 ↦ ‖RKHS.kerFun G x 1‖ ^ 2) μX) {ε : ℝ} (hε : 0 < ε) :
    G ≃L[ℝ] G := by
  let S := covOpSelf G μX + ε • ContinuousLinearMap.id ℝ G
  have hpos := isPositive_covOpSelf G hG hint
  have hu : IsUnit S := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map S
    (c := ⟨ε, hε.le⟩) (by exact_mod_cast hε) fun f ↦ by
      have hnn : 0 ≤ ⟪covOpSelf G μX f, f⟫_ℝ := by simpa using hpos.re_inner_nonneg_left f
      calc ‖f‖ ^ 2 * (⟨ε, hε.le⟩ : ℝ≥0) = ε * ‖f‖ ^ 2 := by simp [mul_comm]
        _ ≤ ⟪covOpSelf G μX f, f⟫_ℝ + ε * ‖f‖ ^ 2 := by linarith
        _ = ⟪S f, f⟫_ℝ := by
          rw [show S f = covOpSelf G μX f + ε • f from rfl, inner_add_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq]
        _ ≤ ‖⟪S f, f⟫_ℝ‖ := le_abs_self _
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  exact ContinuousLinearEquiv.ofBijective S
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp]
theorem covOpResolventEquiv_apply (μX : Measure 𝒳)
    (hG : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) μX)
    (hint : Integrable (fun x : 𝒳 ↦ ‖RKHS.kerFun G x 1‖ ^ 2) μX) {ε : ℝ} (hε : 0 < ε) (f : G) :
    covOpResolventEquiv G μX hG hint hε f = covOpSelf G μX f + ε • f := by rfl

/-- Operator norm bound `‖(𝒞_{XX} + ε I)⁻¹‖ ≤ ε⁻¹` for `0 < ε`. -/
theorem norm_covOpResolventEquiv_symm_le (μX : Measure 𝒳)
    (hG : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) μX)
    (hint : Integrable (fun x : 𝒳 ↦ ‖RKHS.kerFun G x 1‖ ^ 2) μX) {ε : ℝ} (hε : 0 < ε) :
    ‖(covOpResolventEquiv G μX hG hint hε).symm.toContinuousLinearMap‖ ≤ ε⁻¹ := by
  let e := covOpResolventEquiv G μX hG hint hε; have hpos := isPositive_covOpSelf G hG hint
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hε.le) fun x ↦ ?_
  change ‖e.symm x‖ ≤ ε⁻¹ * ‖x‖; set y := e.symm x
  by_cases hy : y = 0; · rw [hy, norm_zero]; positivity
  have hnn : 0 ≤ ⟪covOpSelf G μX y, y⟫_ℝ := by simpa using hpos.re_inner_nonneg_left y
  have h1 : ε * ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
    calc ε * ‖y‖ * ‖y‖ = ε * ‖y‖ ^ 2 := by ring
      _ ≤ ⟪covOpSelf G μX y, y⟫_ℝ + ε * ‖y‖ ^ 2 := by linarith
      _ = ⟪x, y⟫_ℝ := by
        rw [← e.apply_symm_apply x]; change _ = ⟪covOpSelf G μX y + ε • y, y⟫_ℝ
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  exact (le_inv_mul_iff₀ hε).mpr (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hy))

end PopulationAutoCovariance

section EmpiricalCrossCovariance

variable {𝒳 𝒯 : Type*} (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H 𝒯 ℝ]

/-- Weighted empirical cross-covariance operator `𝒞̂*_{TX} : G →L[ℝ] H`. -/
noncomputable def empCovOpTX {n : ℕ} (x : Fin n → 𝒳) (tStar : Fin n → 𝒯) (W : Fin n → ℝ) :
    G →L[ℝ] H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, W i • (RKHS.kerFun H (tStar i)).comp (RKHS.eval G (x i))

/-- Definitional equality for `empCovOpTX`. -/
theorem empCovOpTX_def {n : ℕ} (x : Fin n → 𝒳) (tStar : Fin n → 𝒯) (W : Fin n → ℝ) :
    empCovOpTX G H x tStar W =
      (n : ℝ)⁻¹ • ∑ i : Fin n, W i • (RKHS.kerFun H (tStar i)).comp (RKHS.eval G (x i)) := by rfl

@[simp, grind =]
theorem empCovOpTX_apply {n : ℕ} (x : Fin n → 𝒳) (tStar : Fin n → 𝒯) (W : Fin n → ℝ) (f : G) :
    empCovOpTX G H x tStar W f =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (W i * f (x i)) • RKHS.kerFun H (tStar i) 1 := by
  rw [empCovOpTX_def, smul_apply, sum_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, RKHS.eval_apply]
  rw [show RKHS.kerFun H (tStar i) (f (x i)) = f (x i) • RKHS.kerFun H (tStar i) 1 by
    simpa using (RKHS.kerFun H (tStar i)).map_smul (f (x i)) (1 : ℝ), smul_smul]
end EmpiricalCrossCovariance

section EmpiricalEvalAndAutoCovariance
variable {𝒳 : Type*} (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [RKHS ℝ G 𝒳 ℝ]

/-- Scaled empirical covariate evaluation operator `A : G →L[ℝ] EuclideanSpace ℝ (Fin n)` with
`(A f)_i = √(n⁻¹ W_i) f(x_i)` satisfying `A^* A = empCovOpXX G x W`. -/
noncomputable def empEvalOp {n : ℕ} (x : Fin n → 𝒳) (W : Fin n → ℝ) :
    G →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ √((n : ℝ)⁻¹ * W i) • RKHS.eval G (x i))

/-- Weighted empirical auto-covariance operator `𝒞̂*_{XX} : G →L[ℝ] G`. -/
noncomputable def empCovOpXX [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳) (W : Fin n → ℝ) :
    G →L[ℝ] G :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, W i • (RKHS.kerFun G (x i)).comp (RKHS.eval G (x i))

/-- Definitional equality for `empCovOpXX`. -/
theorem empCovOpXX_def [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳) (W : Fin n → ℝ) :
    empCovOpXX G x W =
      (n : ℝ)⁻¹ • ∑ i : Fin n, W i • (RKHS.kerFun G (x i)).comp (RKHS.eval G (x i)) := by rfl

@[simp, grind =]
theorem empCovOpXX_apply [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳) (W : Fin n → ℝ) (f : G) :
    empCovOpXX G x W f = (n : ℝ)⁻¹ • ∑ i : Fin n, (W i * f (x i)) • RKHS.kerFun G (x i) 1 := by
  rw [empCovOpXX_def, smul_apply, sum_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [smul_apply, ContinuousLinearMap.comp_apply,
    RKHS.eval_apply]
  rw [show RKHS.kerFun G (x i) (f (x i)) = f (x i) • RKHS.kerFun G (x i) 1 by
    simpa using (RKHS.kerFun G (x i)).map_smul (f (x i)) (1 : ℝ), smul_smul]

/-- Normal factorization `(empEvalOp G x W)^* ∘ (empEvalOp G x W) = empCovOpXX G x W`. -/
theorem adjoint_comp_empEvalOp [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳) {W : Fin n → ℝ}
    (hW : ∀ i, 0 ≤ W i) :
    (empEvalOp G x W).adjoint.comp (empEvalOp G x W) = empCovOpXX G x W := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply,
    empCovOpXX_apply, real_inner_smul_left, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : ∀ u : G, (empEvalOp G x W u).ofLp i = √((n : ℝ)⁻¹ * W i) * u (x i) := fun _ ↦ by
    simp [empEvalOp]
  rw [hc f, hc g, real_inner_smul_left, RKHS.kerFun_inner]
  simp only [RCLike.inner_apply, conj_trivial, mul_one]
  calc (√((n : ℝ)⁻¹ * W i) * g (x i)) * (√((n : ℝ)⁻¹ * W i) * f (x i))
      = (√((n : ℝ)⁻¹ * W i)) ^ 2 * (f (x i) * g (x i)) := by ring
    _ = (n : ℝ)⁻¹ * (W i * f (x i) * g (x i)) := by
      rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (hW i))]; ring

/-- Self-adjointness of `empCovOpXX G x W` for `∀ i, 0 ≤ W i`. -/
theorem isSelfAdjoint_empCovOpXX [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳) {W : Fin n → ℝ}
    (hW : ∀ i, 0 ≤ W i) : IsSelfAdjoint (empCovOpXX G x W) := by
  rw [← show (empEvalOp G x W).tikhonovNormalOp 0 = empCovOpXX G x W by
    simp [ContinuousLinearMap.tikhonovNormalOp_def, adjoint_comp_empEvalOp G x hW]]
  exact (empEvalOp G x W).isSelfAdjoint_tikhonovNormalOp 0

/-- Positivity of `empCovOpXX G x W` for `∀ i, 0 ≤ W i`. -/
theorem isPositive_empCovOpXX [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳) {W : Fin n → ℝ}
    (hW : ∀ i, 0 ≤ W i) : (empCovOpXX G x W).IsPositive := by
  rw [← show (empEvalOp G x W).tikhonovNormalOp 0 = empCovOpXX G x W by
    simp [ContinuousLinearMap.tikhonovNormalOp_def, adjoint_comp_empEvalOp G x hW]]
  exact (empEvalOp G x W).isPositive_tikhonovNormalOp le_rfl

/-- Topological linear isomorphism `(empCovOpXX G x W + ε • id_G) : G ≃L[ℝ] G`. -/
noncomputable def empCovResolventEquiv [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳) (W : Fin n → ℝ)
    (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) : G ≃L[ℝ] G :=
  let _ := hW; (empEvalOp G x W).tikhonovNormalEquiv hε

/-- Definitional equality for `empCovResolventEquiv`. -/
theorem empCovResolventEquiv_def [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳) (W : Fin n → ℝ)
    (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    empCovResolventEquiv G x W hW hε = (empEvalOp G x W).tikhonovNormalEquiv hε := by rfl

@[simp]
theorem empCovResolventEquiv_apply [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳) (W : Fin n → ℝ)
    (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) (f : G) :
    empCovResolventEquiv G x W hW hε f = empCovOpXX G x W f + ε • f := by
  rw [empCovResolventEquiv_def, ContinuousLinearMap.tikhonovNormalEquiv_apply,
    ContinuousLinearMap.tikhonovNormalOp_def, adjoint_comp_empEvalOp G x hW]; rfl

/-- Operator norm bound `‖(𝒞̂*_{XX} + ε I)⁻¹‖ ≤ ε⁻¹` for `0 < ε` and `∀ i, 0 ≤ W i`. -/
theorem norm_empCovResolventEquiv_symm_le [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳)
    (W : Fin n → ℝ) (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    ‖(empCovResolventEquiv G x W hW hε).symm.toContinuousLinearMap‖ ≤ ε⁻¹ :=
  (empEvalOp G x W).norm_tikhonovNormalEquiv_symm_le hε

/-- Empirical Tikhonov norm bound `‖(𝒞̂*_{XX} + ε I)⁻¹ ∘ (empEvalOp G x W)^*‖ ≤ (2 √ε)⁻¹`. -/
theorem norm_empCovResolventEquiv_symm_comp_empEvalOp_adjoint_le [CompleteSpace G] {n : ℕ}
    (x : Fin n → 𝒳) (W : Fin n → ℝ) (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    ‖(empCovResolventEquiv G x W hW hε).symm.toContinuousLinearMap.comp
      (empEvalOp G x W).adjoint‖ ≤ (2 * √ε)⁻¹ := by
  rw [empCovResolventEquiv_def, ← ContinuousLinearMap.tikhonovOp_def]
  exact (empEvalOp G x W).norm_tikhonovOp_le hε

/-- Treated-sample covariate kernel mean embedding `μ̂_{X_1} = m⁻¹ ∑_{j=1}^m k(·, x1_j)`. -/
noncomputable def empMeanEmbedding [CompleteSpace G] {m : ℕ} (x1 : Fin m → 𝒳) : G :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, RKHS.kerFun G (x1 j) 1

/-- Definitional equality for `empMeanEmbedding`. -/
theorem empMeanEmbedding_def [CompleteSpace G] {m : ℕ} (x1 : Fin m → 𝒳) :
    empMeanEmbedding G x1 = (m : ℝ)⁻¹ • ∑ j : Fin m, RKHS.kerFun G (x1 j) 1 := by rfl

@[simp, grind =]
theorem empMeanEmbedding_apply [CompleteSpace G] {m : ℕ} (x1 : Fin m → 𝒳) (z : 𝒳) :
    empMeanEmbedding G x1 z = (m : ℝ)⁻¹ * ∑ j : Fin m, RKHS.kernel G z (x1 j) 1 := by
  rw [← RKHS.eval_apply z, empMeanEmbedding_def, map_smul, map_sum, smul_eq_mul]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp
end EmpiricalEvalAndAutoCovariance

section Lemma3Resolvent
variable {𝒳 𝒯 : Type*} (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H 𝒯 ℝ]

/-- Covariance-operator resolvent representation of the counterfactual survival embedding
estimator: `𝒞̂*_{TX} (𝒞̂*_{XX} + ε I)⁻¹ μ̂_{X_1} = ∑_{i=1}^n (W_i β_i) l(·, tStar_i)`. -/
theorem counterfactualEstimator_eq_empCovOpTX_resolvent {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → 𝒳) (tStar : Fin n → 𝒯) (x1 : Fin m → 𝒳) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i)
    {ε : ℝ} (hε : 0 < ε) :
    let _ := hm
    empCovOpTX G H x tStar W ((empCovResolventEquiv G x W hW hε).symm (empMeanEmbedding G x1)) =
      ∑ i : Fin n, (W i * counterfactualWeights G x x1 W ε i) • RKHS.kerFun H (tStar i) 1 := by
  let g : G := (empCovResolventEquiv G x W hW hε).symm (empMeanEmbedding G x1)
  have hg_eq : empCovOpXX G x W g + ε • g = empMeanEmbedding G x1 := by
    rw [← empCovResolventEquiv_apply G x W hW hε g]
    exact (empCovResolventEquiv G x W hW hε).apply_symm_apply (empMeanEmbedding G x1)
  let M₂ := gramMatrix G x * Matrix.diagonal W + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsys : M₂ *ᵥ (fun j : Fin n ↦ (n : ℝ)⁻¹ * g (x j)) =
      crossGramMatrix G x x1 *ᵥ fun _ : Fin m ↦ (m : ℝ)⁻¹ := by
    funext l; have hl := congr_arg (fun u : G ↦ u (x l)) hg_eq
    have hl_lhs : (empCovOpXX G x W g + ε • g) (x l) =
        (n : ℝ)⁻¹ * (∑ j : Fin n, RKHS.kernel G (x l) (x j) 1 * W j * g (x j)) + ε * g (x l) := by
      rw [← RKHS.eval_apply (x l), map_add, empCovOpXX_apply, map_smul, map_sum, map_smul,
        RKHS.eval_apply, smul_eq_mul, smul_eq_mul]
      congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
    have hl_rhs : empMeanEmbedding G x1 (x l) =
        (crossGramMatrix G x x1 *ᵥ fun _ : Fin m ↦ (m : ℝ)⁻¹) l := by
      rw [empMeanEmbedding_apply]
      simp [Matrix.mulVec, dotProduct, crossGramMatrix_apply, Finset.mul_sum, mul_comm]
    rw [hl_lhs, hl_rhs] at hl
    have hM₂l : (M₂ *ᵥ fun j : Fin n ↦ (n : ℝ)⁻¹ * g (x j)) l =
        (∑ j : Fin n, RKHS.kernel G (x l) (x j) 1 * W j * ((n : ℝ)⁻¹ * g (x j))) +
          ((n : ℝ) * ε) * ((n : ℝ)⁻¹ * g (x l)) := by
      simp only [M₂, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_diagonal,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, gramMatrix_apply, add_mul,
        Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hM₂l, ← hl, show ∑ j : Fin n, RKHS.kernel G (x l) (x j) 1 * W j * ((n : ℝ)⁻¹ * g (x j)) =
        (n : ℝ)⁻¹ * ∑ j : Fin n, RKHS.kernel G (x l) (x j) 1 * W j * g (x j) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ((n : ℝ) * ε) * ((n : ℝ)⁻¹ * g (x l)) = ε * g (x l) by field_simp [hn0]]
  have hu : IsUnit M₂.det :=
    (Matrix.isUnit_iff_isUnit_det M₂).mp (isUnit_gramMatrix_mul_diag_add_smul_one G hn x hW hε)
  have hβ : (fun i : Fin n ↦ (n : ℝ)⁻¹ * g (x i)) = counterfactualWeights G x x1 W ε := by
    rw [counterfactualWeights_def, show gramMatrix G x * Matrix.diagonal W +
      ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ) = M₂ from rfl, ← hsys,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₂ hu, Matrix.one_mulVec]
  rw [empCovOpTX_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc, congr_fun hβ i]

/-- Combined operator-resolvent and weighted-KRR representation of the counterfactual survival
embedding estimator under `IsScalarIdRKHS G F`. -/
theorem counterfactualEstimator_weightedKRR_eq_empCovOpTX_resolvent (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F 𝒳 H]
    (hΓ : IsScalarIdRKHS G F) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → 𝒳) (tStar : Fin n → 𝒯) (x1 : Fin m → 𝒳) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i)
    {ε : ℝ} (hε : 0 < ε) :
    empCovOpTX G H x tStar W ((empCovResolventEquiv G x W hW hε).symm (empMeanEmbedding G x1)) =
      (m : ℝ)⁻¹ • ∑ j : Fin m,
        weightedKRREstimator F x (fun i ↦ RKHS.kerFun H (tStar i) 1) W hε (x1 j) := by
  rw [counterfactualEstimator_eq_empCovOpTX_resolvent G H hn hm x tStar x1 hW hε,
    counterfactualEstimator_eq_weighted_sum G F hΓ hn hm x x1
      (fun i ↦ RKHS.kerFun H (tStar i) 1) hW hε]
end Lemma3Resolvent
end
end Papers.arxiv_2306_11704
