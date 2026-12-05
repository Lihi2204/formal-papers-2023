module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushik Mohanta, Jagmohan Tyagi, "Improved
   Hardy inequalities on Riemannian Manifolds", arXiv:2308.10303,
   https://arxiv.org/abs/2308.10303v1, DOI: https://doi.org/10.1080/17476933.2023.2247998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2308_10303.SharpnessAndEuclidean
import PaperLib.Geometry.Riemannian.BallAnnulusBounds
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Corollary 7: Half-Space Improved Hardy Inequalities

This module formalizes **Corollary 7** (`\label{cor4}`, `main.tex:287-306`) on the upper
half-space $\mathbb{H}^N = \mathbb{R}^{N-1} \times (0, \infty)$ ($1 \le N$) with coordinate
weight $\rho(x) = x_N$ and a positive weakly $p$-harmonic function $\varphi$:

* Half-space definitions and differential identities: `lastCoord`, `halfSpace`, `lastBasisVec`,
  `gradient_lastCoord_eq`, `norm_mgradient_lastCoord`, and `pLaplaceBeltrami_lastCoord_eq_zero`.
* Weak $p$-harmonicity (`IsWeaklyPHarmonic`) and weak weight/remainder criteria
  (`weakSuperharmonicWeight_halfSpace`, `weakSubquadraticWeight_halfSpace`,
  `weakRemainderSubsolution_halfSpace_of_weaklyPHarmonic`).
* **Corollary 7** (`corollary6_halfSpace_cc1`), proved for all $1 < p < \infty$ and all
  $\alpha, \beta \in \mathbb{R}$ (both $p - 1 + \beta \neq 0$ and the degenerate case
  $p - 1 + \beta = 0$), with the repaired exponent $x_N^{\alpha - 1}$ documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Distributions ENNReal Manifold Topology

section Corollary6

variable {N : ℕ}

/-- The last coordinate functional `x ↦ x_N` on `ℝ^N` (`1 ≤ N`). -/
def lastCoord (N : ℕ) (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  x ⟨N - 1, by omega⟩

theorem lastCoord_def (N : ℕ) (hN : 1 ≤ N) :
    lastCoord N hN = fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨N - 1, by omega⟩ := by
  rfl

@[simp]
theorem lastCoord_apply (N : ℕ) (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord N hN x = x ⟨N - 1, by omega⟩ := by
  rfl

/-- The upper half-space `ℍ^N := {x ∈ ℝ^N | x_N > 0}` (`main.tex:287`). -/
def halfSpace (N : ℕ) (hN : 1 ≤ N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | 0 < lastCoord N hN x}

theorem halfSpace_def (N : ℕ) (hN : 1 ≤ N) :
    halfSpace N hN = {x : EuclideanSpace ℝ (Fin N) | 0 < lastCoord N hN x} := by
  rfl

@[simp]
theorem mem_halfSpace_iff (N : ℕ) (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ halfSpace N hN ↔ 0 < lastCoord N hN x := by
  rfl

theorem isOpen_halfSpace (N : ℕ) (hN : 1 ≤ N) : IsOpen (halfSpace N hN) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous

/-- The `N`-th standard unit basis vector `e_N` in `ℝ^N` (`1 ≤ N`). -/
def lastBasisVec (N : ℕ) (hN : 1 ≤ N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)

theorem lastBasisVec_def (N : ℕ) (hN : 1 ≤ N) :
    lastBasisVec N hN = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ) := by
  rfl

private theorem norm_lastBasisVec (N : ℕ) (hN : 1 ≤ N) : ‖lastBasisVec N hN‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).1 ⟨N - 1, by omega⟩

private theorem lastCoord_lastBasisVec (N : ℕ) (hN : 1 ≤ N) :
    lastCoord N hN (lastBasisVec N hN) = 1 := by
  have h1 : inner ℝ (lastBasisVec N hN) (lastBasisVec N hN) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_lastBasisVec, one_pow]
  rw [lastBasisVec_def, EuclideanSpace.inner_single_left, map_one, one_mul] at h1
  exact h1

theorem contDiff_lastCoord (N : ℕ) (hN : 1 ≤ N) : ContDiff ℝ 1 (lastCoord N hN) := by
  rw [lastCoord_def]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).contDiff

theorem gradient_lastCoord_eq (N : ℕ) (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    gradient (lastCoord N hN) x = lastBasisVec N hN := by
  have hfd : HasFDerivAt (lastCoord N hN)
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)) x := by
    rw [lastCoord_def]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).hasFDerivAt
  rw [gradient, hfd.fderiv]
  apply ext_inner_right ℝ; intro v
  rw [InnerProductSpace.toDual_symm_apply, lastBasisVec_def,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

theorem norm_mgradient_lastCoord (N : ℕ) (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖mgradient (𝓡 N) (lastCoord N hN) x‖ = 1 := by
  rw [norm_mgradient_euclidean, gradient_lastCoord_eq, norm_lastBasisVec]

theorem pLaplaceBeltrami_lastCoord_eq_zero (N : ℕ) (hN : 1 ≤ N) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    pLaplaceBeltrami (𝓡 N) p (lastCoord N hN) x = 0 := by
  have hfield : pGradientField (𝓡 N) p (lastCoord N hN) =
      fun y : EuclideanSpace ℝ (Fin N) ↦ (lastBasisVec N hN : TangentSpace (𝓡 N) y) := by
    ext y
    rw [pGradientField_euclidean_eq, gradient_lastCoord_eq, norm_lastBasisVec,
      Real.one_rpow, one_smul]
  rw [pLaplaceBeltrami_apply, hfield,
    divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin N))
      (differentiableAt_const (lastBasisVec N hN)),
    fderiv_const_apply]
  simp

/-- A `C^1` function `φ` on an open set `Ω ⊆ ℝ^N` is weakly `p`-harmonic if
`∫_Ω ⟨|∇ φ|^{p-2} ∇ φ, ∇ ψ⟩ = 0` for all `ψ ∈ C_c^1(Ω)`. -/
def IsWeaklyPHarmonic (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, IsCc1On (𝓡 N) Ω ψ →
    ∫ x in Ω, inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) ψ x) ∂volume = 0

theorem isWeaklyPHarmonic_def (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsWeaklyPHarmonic Ω p φ =
      (∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, IsCc1On (𝓡 N) Ω ψ →
        ∫ x in Ω, inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) ψ x) ∂volume = 0) := by
  rfl

@[simp]
theorem isWeaklyPHarmonic_iff (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsWeaklyPHarmonic Ω p φ ↔
      ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, IsCc1On (𝓡 N) Ω ψ →
        ∫ x in Ω, inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) ψ x) ∂volume = 0 := by
  rfl

/-- Any `C^1` function with `C^1` `p`-gradient and `Δ_p φ = 0` on `Ω` is weakly `p`-harmonic. -/
theorem isWeaklyPHarmonic_of_pLaplaceBeltrami_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {p : ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hXφ : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖gradient φ x‖ ^ (p - 2) • gradient φ x) Ω)
    (hΔ : ∀ x ∈ Ω, pLaplaceBeltrami (𝓡 N) p φ x = 0) :
    IsWeaklyPHarmonic Ω p φ := by
  intro ψ hψ
  have hgreen := greens_formula_euclidean_on_open hΩ hψ hXφ
  have h1 : ∫ x in Ω, inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) ψ x) ∂volume =
      ∫ x in Ω, inner ℝ (gradient ψ x) (‖gradient φ x‖ ^ (p - 2) • gradient φ x) ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
      mgradient_euclidean_eq_gradient, real_inner_comm]
    rfl
  rw [h1, hgreen]
  have h0 : ∫ x in Ω, ψ x * divergence (𝓡 N)
      (fun y ↦ ((‖gradient φ y‖ ^ (p - 2) • gradient φ y) : TangentSpace (𝓡 N) y)) x
      ∂volume = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦
        ((‖gradient φ y‖ ^ (p - 2) • gradient φ y) : TangentSpace (𝓡 N) y)) =
        pGradientField (𝓡 N) p φ := funext fun y ↦ (pGradientField_euclidean_eq p φ y).symm
    rw [heq, ← pLaplaceBeltrami_apply, hΔ x hx, mul_zero]
  rw [h0, neg_zero]

/-- Helper: divergence of `x ↦ x_N^γ • e_N` at `x ∈ ℍ^N` equals `γ * x_N^(γ - 1)`. -/
private theorem divergence_lastCoord_rpow_smul (hN : 1 ≤ N) (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ halfSpace N hN) :
    divergence (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦
        ((lastCoord N hN y ^ γ) • lastBasisVec N hN : TangentSpace (𝓡 N) y)) x =
      γ * lastCoord N hN x ^ (γ - 1) := by
  have hxpos : 0 < lastCoord N hN x := hx
  let ℓ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    (γ * lastCoord N hN x ^ (γ - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)
  have hf_hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ lastCoord N hN y ^ γ) ℓ x :=
    (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')).comp_hasFDerivAt x
      (by
        rw [lastCoord_def]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).hasFDerivAt)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦
      lastCoord N hN y ^ γ • lastBasisVec N hN) (ℓ.smulRight (lastBasisVec N hN)) x :=
    hf_hfd.smul_const (lastBasisVec N hN)
  rw [divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin N)) hfd.differentiableAt,
    hfd.fderiv]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
      (ℓ.smulRight (lastBasisVec N hN) :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) = ℓ (lastBasisVec N hN) := by
    let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply]
    calc ∑ i, (b.repr (ℓ (b i) • lastBasisVec N hN)) i
        = ∑ i, (b.repr (lastBasisVec N hN)) i * ℓ (b i) := by
          simp [map_smul, smul_eq_mul, mul_comm]
      _ = ℓ (∑ i, (b.repr (lastBasisVec N hN)) i • b i) := by
          rw [map_sum]; simp [map_smul, smul_eq_mul]
      _ = ℓ (lastBasisVec N hN) := by rw [b.sum_repr (lastBasisVec N hN)]
  rw [htr]
  change (γ * lastCoord N hN x ^ (γ - 1)) * lastCoord N hN (lastBasisVec N hN) = _
  rw [lastCoord_lastBasisVec, mul_one]

/-- On `ℍ^N`, `ρ(x) = x_N` satisfies `WeakSuperharmonicWeight` whenever `p - 1 + β ≠ 0` and
`(α + β)(p - 1 + β) ≤ 0`. -/
theorem weakSuperharmonicWeight_halfSpace (hN : 1 ≤ N) {p α β : ℝ}
    (hβ : p - 1 + β ≠ 0) (h1 : (α + β) * (p - 1 + β) ≤ 0) :
    WeakSuperharmonicWeight (𝓡 N) (halfSpace N hN) p α β (lastCoord N hN) := by
  have hΩ := isOpen_halfSpace N hN
  rw [weakSuperharmonicWeight_iff]
  intro ξ hξ hξ_nonneg
  rw [riemannianVolume_euclideanSpace]
  let γ : ℝ := -p + 1 + α
  let Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ lastCoord N hN x ^ γ • lastBasisVec N hN
  have hZ_cd : ContDiffOn ℝ 1 Z (halfSpace N hN) := fun x hx ↦
    ((((contDiff_lastCoord N hN).contDiffAt).rpow contDiffAt_const
      (mem_halfSpace_iff N hN x |>.mp hx).ne').smul contDiffAt_const).contDiffWithinAt
  have hgreen := greens_formula_euclidean_on_open hΩ hξ hZ_cd
  have hlhs : ∫ x in halfSpace N hN, inner ℝ (mgradient (𝓡 N) ξ x)
        (pGradientField (𝓡 N) p (lastCoord N hN) x) * lastCoord N hN x ^ γ ∂volume =
      ∫ x in halfSpace N hN, inner ℝ (gradient ξ x) (Z x) ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
      mgradient_euclidean_eq_gradient, gradient_lastCoord_eq, norm_lastBasisVec,
      Real.one_rpow, one_smul]
    change inner ℝ (gradient ξ x) (lastBasisVec N hN) * lastCoord N hN x ^ γ =
      inner ℝ (gradient ξ x) (lastCoord N hN x ^ γ • lastBasisVec N hN)
    rw [real_inner_smul_right, mul_comm]
  rw [hlhs, hgreen, mul_neg, ← neg_mul, ← integral_const_mul]
  have hRHS_eq : ∫ x in halfSpace N hN, -(1 / (p - 1 + β)) *
        (ξ x * divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x) ∂volume =
      ∫ x in halfSpace N hN, ((p - 1 - α) / (p - 1 + β)) *
        (lastCoord N hN x ^ (-p + α) * ξ x) ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    rw [divergence_lastCoord_rpow_smul hN γ hx, show γ - 1 = -p + α by simp only [γ]; ring]
    simp only [γ]; ring
  have hLHS_eq : ∫ x in halfSpace N hN, (‖mgradient (𝓡 N) (lastCoord N hN) x‖ ^ p /
        lastCoord N hN x ^ (p - α)) * ξ x ∂volume =
      ∫ x in halfSpace N hN, lastCoord N hN x ^ (-p + α) * ξ x ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hxpos : 0 < lastCoord N hN x := hx
    rw [norm_mgradient_lastCoord, Real.one_rpow, one_div, ← Real.rpow_neg hxpos.le,
      show -(p - α) = -p + α by ring]
  rw [hLHS_eq, hRHS_eq]
  have hint_base : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
      lastCoord N hN x ^ (-p + α) * ξ x) (halfSpace N hN) volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x : EuclideanSpace ℝ (Fin N) ↦ lastCoord N hN x ^ (-p + α) * ξ x) hξ
      (fun x hx ↦ (((contDiff_lastCoord N hN).continuous.continuousAt).rpow_const
        (Or.inl (mem_halfSpace_iff N hN x |>.mp hx).ne')).mul hξ.continuous.continuousAt)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hdiv_le : (α + β) / (p - 1 + β) ≤ 0 := by
    have hsq : 0 < (p - 1 + β) ^ 2 := sq_pos_of_ne_zero hβ
    have hEq : (α + β) / (p - 1 + β) = ((α + β) * (p - 1 + β)) / (p - 1 + β) ^ 2 := by
      field_simp [hβ]
    rw [hEq]; exact div_nonpos_of_nonpos_of_nonneg h1 hsq.le
  have hconst_le : 1 ≤ (p - 1 - α) / (p - 1 + β) := by
    have hsplit : (p - 1 - α) / (p - 1 + β) = 1 - (α + β) / (p - 1 + β) := by
      field_simp [hβ]; ring
    linarith
  refine MeasureTheory.setIntegral_mono_on hint_base (hint_base.const_mul _) hΩ.measurableSet
    fun x hx ↦ ?_
  have hnn : 0 ≤ lastCoord N hN x ^ (-p + α) * ξ x :=
    mul_nonneg (Real.rpow_nonneg (mem_halfSpace_iff N hN x |>.mp hx).le _) (hξ_nonneg x hx)
  nlinarith

/-- On `ℍ^N`, `ρ(x) = x_N` satisfies `WeakSubquadraticWeight` whenever `p - 1 + β ≠ 0` and
`(p - 1 + α + 2 β)(p - 1 + β) ≤ 0`. -/
theorem weakSubquadraticWeight_halfSpace (hN : 1 ≤ N) {p α β : ℝ}
    (hβ : p - 1 + β ≠ 0) (h2 : (p - 1 + α + 2 * β) * (p - 1 + β) ≤ 0) :
    WeakSubquadraticWeight (𝓡 N) (halfSpace N hN) p α β (lastCoord N hN) := by
  rw [weakSubquadraticWeight_iff_weakSuperharmonicWeight (isOpen_halfSpace N hN).measurableSet
    (fun x hx ↦ hx)]
  exact weakSuperharmonicWeight_halfSpace hN hβ (by linarith)

/-- Continuity of `y ↦ ‖∇ φ(y)‖^{p-2} ∇ φ(y)` on an open set `Ω` for `C^1` `φ` and `p > 1`. -/
private theorem continuousAt_pGradient_vec {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p) {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ContinuousAt (fun y ↦ ‖gradient φ y‖ ^ (p - 2) • gradient φ y) x := by
  have hgm_cont : ContinuousAt (fun y ↦ gradient φ y) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.continuousAt.comp
      ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv one_ne_zero)
  by_cases hg0 : ‖gradient φ x‖ = 0
  · have h0v : ‖gradient φ x‖ ^ (p - 2) • gradient φ x = 0 := by
      rw [norm_eq_zero.mp hg0, smul_zero]
    rw [ContinuousAt, h0v]
    have hp1 : 0 < p - 1 := by linarith
    have ht : Tendsto (fun y ↦ ‖gradient φ y‖ ^ (p - 1)) (𝓝 x) (𝓝 0) := by
      simpa only [Function.comp_def, hg0, Real.zero_rpow hp1.ne'] using
        ((Real.continuous_rpow_const hp1.le).continuousAt.tendsto).comp
          (hgm_cont.norm.tendsto)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ht.congr fun y ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hy0 : ‖gradient φ y‖ = 0
    · rw [hy0, mul_zero, Real.zero_rpow hp1.ne']
    · rw [← Real.rpow_add_one hy0, show p - 2 + 1 = p - 1 by ring]
  · exact (hgm_cont.norm.rpow_const (Or.inl hg0)).smul hgm_cont

/-- Weak `p`-harmonicity of a positive `C^1` function `φ` on `ℍ^N` implies
`WeakRemainderSubsolution` with the repaired potential
`V(x) = -C(p)(p - 1 + α + β) (∂ φ / ∂ x_N) |∇ φ|^{p-2} φ^{-(p-1)} x_N^{-1}`. -/
theorem weakRemainderSubsolution_halfSpace_of_weaklyPHarmonic (hN : 1 ≤ N) {p α β : ℝ} (hp : 1 < p)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 1 φ (halfSpace N hN))
    (hφ_pos : ∀ x ∈ halfSpace N hN, 0 < φ x) (hharm : IsWeaklyPHarmonic (halfSpace N hN) p φ) :
    WeakRemainderSubsolution (𝓡 N) (halfSpace N hN) p α β (lastCoord N hN)
      (fun x ↦ -hardyConstantC p * (p - 1 + α + β) *
        (inner ℝ (gradient φ x) (lastBasisVec N hN) * ‖gradient φ x‖ ^ (p - 2) /
          φ x ^ (p - 1)) * (lastCoord N hN x)⁻¹) φ := by
  have hΩ := isOpen_halfSpace N hN
  rw [weakRemainderSubsolution_iff]
  intro ξ hξ _
  rw [riemannianVolume_euclideanSpace]
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ x ^ (-p + 1) * lastCoord N hN x ^ α
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ξ x * g x
  have hξ_cd : ContDiff ℝ 1 ξ := ((isCc1On_euclidean_iff (halfSpace N hN) ξ).1 hξ).1
  have hξ_cs : HasCompactSupport ξ := ((isCc1On_euclidean_iff (halfSpace N hN) ξ).1 hξ).2.1
  have hξ_ts : tsupport ξ ⊆ halfSpace N hN := ((isCc1On_euclidean_iff (halfSpace N hN) ξ).1 hξ).2.2
  have hg_cd : ContDiffOn ℝ 1 g (halfSpace N hN) := fun x hx ↦
    (((hφ.contDiffAt (hΩ.mem_nhds hx)).rpow contDiffAt_const (hφ_pos x hx).ne').mul
      (((contDiff_lastCoord N hN).contDiffAt).rpow contDiffAt_const
        (mem_halfSpace_iff N hN x |>.mp hx).ne')).contDiffWithinAt
  have hψ_cc1 : IsCc1On (𝓡 N) (halfSpace N hN) ψ := by
    rw [isCc1On_euclidean_iff]
    have hψ_ts : tsupport ψ ⊆ halfSpace N hN := by
      refine (closure_minimal ?_ (isClosed_tsupport ξ)).trans hξ_ts
      intro x hx
      refine subset_tsupport ξ fun h0 ↦ hx ?_
      change ξ x * g x = 0; rw [h0, zero_mul]
    refine ⟨?_, hξ_cs.mul_right, hψ_ts⟩
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ halfSpace N hN
    · exact hξ_cd.contDiffAt.mul (hg_cd.contDiffAt (hΩ.mem_nhds hx))
    · have hnot : x ∉ tsupport ξ := fun h ↦ hx (hξ_ts h)
      have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        ((isClosed_tsupport ξ).isOpen_compl.mem_nhds hnot) fun y hy ↦ by
          simp [ψ, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have h0 := hharm ψ hψ_cc1
  have hgrad_ψ : ∀ x ∈ halfSpace N hN,
      inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) ψ x) =
        inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) ξ x) *
            φ x ^ (-p + 1) * lastCoord N hN x ^ α -
          (p - 1) * (‖mgradient (𝓡 N) φ x‖ ^ p * ξ x *
            lastCoord N hN x ^ α * φ x ^ (-p)) +
          α * (inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) (lastCoord N hN) x) *
            ξ x * φ x ^ (-p + 1) * lastCoord N hN x ^ (-1 + α)) := by
    intro x hx
    have hxpos : 0 < lastCoord N hN x := hx
    have hξd : MDifferentiableAt (𝓡 N) 𝓘(ℝ) ξ x := (hξ.contMDiff x).mdifferentiableAt one_ne_zero
    have hgd : MDifferentiableAt (𝓡 N) 𝓘(ℝ) g x :=
      (contMDiffAt_iff_contDiffAt.mpr (hg_cd.contDiffAt (hΩ.mem_nhds hx))).mdifferentiableAt
        one_ne_zero
    have hφd : MDifferentiableAt (𝓡 N) 𝓘(ℝ) φ x :=
      (contMDiffAt_iff_contDiffAt.mpr (hφ.contDiffAt (hΩ.mem_nhds hx))).mdifferentiableAt
        one_ne_zero
    have hρd : MDifferentiableAt (𝓡 N) 𝓘(ℝ) (lastCoord N hN) x :=
      (contMDiff_iff_contDiff.mpr (contDiff_lastCoord N hN) x).mdifferentiableAt one_ne_zero
    have hmg_g : mgradient (𝓡 N) g x =
        ((-p + 1) * φ x ^ (-p) * lastCoord N hN x ^ α) • mgradient (𝓡 N) φ x +
          (φ x ^ (-p + 1) * (α * lastCoord N hN x ^ (α - 1))) •
            mgradient (𝓡 N) (lastCoord N hN) x := by
      have hmul := mgradient_mul_apply (I := 𝓡 N)
        (mdifferentiableAt_rpow_of_pos hφd (hφ_pos x hx) (-p + 1))
        (mdifferentiableAt_rpow_of_pos hρd hxpos α)
      rw [mgradient_rpow_of_pos hφd (hφ_pos x hx) (-p + 1),
        mgradient_rpow_of_pos hρd hxpos α,
        show -p + 1 - 1 = -p by ring, smul_smul, smul_smul] at hmul
      simpa only [g, add_comm, mul_comm, mul_assoc, mul_left_comm] using hmul
    rw [show ψ = fun y ↦ ξ y * g y from rfl, mgradient_mul_apply hξd hgd, hmg_g,
      smul_add, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      inner_pGradientField_self (𝓡 N) hp φ x, show α - 1 = -1 + α by ring]
    simp only [g]; ring
  have hgm_cont : ∀ x ∈ halfSpace N hN, ContinuousAt (fun y ↦ gradient φ y) x := fun x hx ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.continuousAt.comp
      ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv one_ne_zero)
  have hXφ_cont : ∀ x ∈ halfSpace N hN, ContinuousAt
      (fun y ↦ ‖gradient φ y‖ ^ (p - 2) • gradient φ y) x := fun x hx ↦
    continuousAt_pGradient_vec hΩ hp hφ hx
  have hint1 : IntegrableOn (fun x ↦ inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) ξ x) *
      φ x ^ (-p + 1) * lastCoord N hN x ^ α) (halfSpace N hN) volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) ξ x) *
        φ x ^ (-p + 1) * lastCoord N hN x ^ α) hξ
      (fun x hx ↦ by
        have hin_cont : ContinuousAt
            (fun y ↦ inner ℝ (pGradientField (𝓡 N) p φ y) (mgradient (𝓡 N) ξ y)) x := by
          refine ((hXφ_cont x hx).inner
            (hξ_cd.continuous_gradient one_ne_zero).continuousAt).congr
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
            mgradient_euclidean_eq_gradient]
          rfl
        exact (hin_cont.mul ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
          (Or.inl (hφ_pos x hx).ne'))).mul
          ((contDiff_lastCoord N hN).continuous.continuousAt.rpow_const
            (Or.inl (mem_halfSpace_iff N hN x |>.mp hx).ne')))
      (fun x hx ↦ by simp [mgradient_eq_zero_of_notMem_tsupport (𝓡 N) hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hint2 : IntegrableOn (fun x ↦ (p - 1) * (‖mgradient (𝓡 N) φ x‖ ^ p * ξ x *
      lastCoord N hN x ^ α * φ x ^ (-p))) (halfSpace N hN) volume := by
    have h := (integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ ‖mgradient (𝓡 N) φ x‖ ^ p * ξ x * lastCoord N hN x ^ α * φ x ^ (-p)) hξ
      (fun x hx ↦ by
        have hgm : ContinuousAt (fun y ↦ ‖mgradient (𝓡 N) φ y‖) x := by
          simpa only [norm_mgradient_euclidean] using (hgm_cont x hx).norm
        exact (((hgm.rpow_const (Or.inr (by linarith))).mul hξ.continuous.continuousAt).mul
          ((contDiff_lastCoord N hN).continuous.continuousAt.rpow_const
            (Or.inl (mem_halfSpace_iff N hN x |>.mp hx).ne'))).mul
          ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
            (Or.inl (hφ_pos x hx).ne')))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])).const_mul (p - 1)
    rwa [riemannianVolume_euclideanSpace] at h
  have hint3_base : IntegrableOn (fun x ↦ inner ℝ (pGradientField (𝓡 N) p φ x)
      (mgradient (𝓡 N) (lastCoord N hN) x) * ξ x * φ x ^ (-p + 1) *
      lastCoord N hN x ^ (-1 + α)) (halfSpace N hN) volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) (lastCoord N hN) x) *
        ξ x * φ x ^ (-p + 1) * lastCoord N hN x ^ (-1 + α)) hξ
      (fun x hx ↦ by
        have hin_cont : ContinuousAt (fun y ↦ inner ℝ (pGradientField (𝓡 N) p φ y)
            (mgradient (𝓡 N) (lastCoord N hN) y)) x := by
          refine ((hXφ_cont x hx).inner (continuousAt_const (y := lastBasisVec N hN))).congr
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
            mgradient_euclidean_eq_gradient, gradient_lastCoord_eq]
          rfl
        exact ((hin_cont.mul hξ.continuous.continuousAt).mul
          ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
            (Or.inl (hφ_pos x hx).ne'))).mul
          ((contDiff_lastCoord N hN).continuous.continuousAt.rpow_const
            (Or.inl (mem_halfSpace_iff N hN x |>.mp hx).ne')))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hint12 : IntegrableOn (fun x ↦
      inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) ξ x) *
          φ x ^ (-p + 1) * lastCoord N hN x ^ α -
        (p - 1) * (‖mgradient (𝓡 N) φ x‖ ^ p * ξ x *
          lastCoord N hN x ^ α * φ x ^ (-p))) (halfSpace N hN) volume :=
    hint1.sub hint2
  rw [setIntegral_congr_fun hΩ.measurableSet hgrad_ψ,
    integral_add hint12 (hint3_base.const_mul α),
    integral_sub hint1 hint2, integral_const_mul, integral_const_mul] at h0
  have hV_eq : ∫ x in halfSpace N hN,
        (-hardyConstantC p * (p - 1 + α + β) *
          (inner ℝ (gradient φ x) (lastBasisVec N hN) * ‖gradient φ x‖ ^ (p - 2) /
            φ x ^ (p - 1)) * (lastCoord N hN x)⁻¹ / hardyConstantC p) *
          ξ x * lastCoord N hN x ^ α ∂volume =
      -(p - 1 + α + β) * ∫ x in halfSpace N hN, inner ℝ (pGradientField (𝓡 N) p φ x)
        (mgradient (𝓡 N) (lastCoord N hN) x) * ξ x * φ x ^ (-p + 1) *
        lastCoord N hN x ^ (-1 + α) ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hxpos : 0 < lastCoord N hN x := hx
    have hCne : hardyConstantC p ≠ 0 := hardyConstantC_ne_zero hp
    have hin_eq : inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) (lastCoord N hN) x) =
        ‖gradient φ x‖ ^ (p - 2) * inner ℝ (gradient φ x) (lastBasisVec N hN) := by
      rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
        mgradient_euclidean_eq_gradient, gradient_lastCoord_eq]
      change inner ℝ (‖gradient φ x‖ ^ (p - 2) • gradient φ x) (lastBasisVec N hN) = _
      rw [real_inner_smul_left]
    rw [hin_eq, show (-p + 1 : ℝ) = -(p - 1) by ring, Real.rpow_neg (hφ_pos x hx).le,
      Real.rpow_add hxpos, Real.rpow_neg_one]
    field_simp [hCne]
  rw [hV_eq]
  linarith

/-- The constant `C(p)` from Theorem 2 satisfies `C(p) ≤ 1` for all `p > 1`. -/
theorem hardyConstantC_le_one {p : ℝ} (hp : 1 < p) : hardyConstantC p ≤ 1 := by
  rw [hardyConstantC_def]
  split_ifs with hlt
  · have h2 : (2 : ℝ) ^ (p - 3) ≤ 2 ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h2' : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
    have hp2 : p * (p - 1) ≤ 2 := by nlinarith
    calc (2 : ℝ) ^ (p - 3) * p * (p - 1)
        = (2 : ℝ) ^ (p - 3) * (p * (p - 1)) := by ring
      _ ≤ (1 / 2) * 2 := mul_le_mul (h2.trans_eq h2') hp2 (by nlinarith) (by norm_num)
      _ = 1 := by norm_num
  · push Not at hlt
    have h4 : (4 : ℝ) ^ p = (2 : ℝ) ^ (2 * p) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    have hlog4 : 1 < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have h2p : p < (2 : ℝ) ^ (2 * p) := by
      rw [← h4, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hexp := Real.add_one_le_exp (Real.log 4 * p)
      nlinarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * p + 1) := Real.rpow_pos_of_pos two_pos _
    rw [show -2 * p - 1 = -(2 * p + 1) by ring, Real.rpow_neg two_pos.le,
      ← div_eq_inv_mul, div_le_one hpos]
    rw [Real.rpow_add two_pos, Real.rpow_one]
    linarith

/-- Degenerate case `p - 1 + β = 0` of the improved Hardy inequality on `C_c^1(Ω)`:
when `p - 1 + β = 0`, the principal Hardy constant vanishes and the Picone inequality directly
yields `∫ V |u|^p ρ^α ≤ ∫ |∇ u|^p ρ^α` from `WeakRemainderSubsolution`. -/
private theorem improved_hardy_cc1_of_zero_coeff {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {p α β : ℝ} (hp : 1 < p) (hβ0 : p - 1 + β = 0)
    {ρ V φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_cont : ∀ x ∈ Ω, ContinuousAt ρ x)
    (hφ : ContDiffOn ℝ 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x) (hV_cont : ∀ x ∈ Ω, ContinuousAt V x)
    (hode : WeakRemainderSubsolution (𝓡 N) Ω p α β ρ V φ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsCc1On (𝓡 N) Ω u) :
    ∫ x in Ω, V x * |u x| ^ p * ρ x ^ α ∂volume ≤
      ∫ x in Ω, ‖gradient u x‖ ^ p * ρ x ^ α ∂volume := by
  have hCpos : 0 < hardyConstantC p := hardyConstantC_pos hp
  have hCle1 : hardyConstantC p ≤ 1 := hardyConstantC_le_one hp
  have hp0 : 0 < p := by linarith
  have hup_cc1 : IsCc1On (𝓡 N) Ω (fun x ↦ |u x| ^ p) := hu.abs_rpow hp
  rw [weakRemainderSubsolution_iff] at hode
  have hsub := hode (fun x ↦ |u x| ^ p) hup_cc1 (fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  rw [riemannianVolume_euclideanSpace, hβ0, zero_mul, sub_zero] at hsub
  have hu_cd : ContDiff ℝ 1 u := ((isCc1On_euclidean_iff Ω u).1 hu).1
  have hgm_cont : ∀ x ∈ Ω, ContinuousAt (fun y ↦ gradient φ y) x := fun x hx ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.continuousAt.comp
      ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv one_ne_zero)
  have hXφ_cont : ∀ x ∈ Ω, ContinuousAt (fun y ↦ ‖gradient φ y‖ ^ (p - 2) • gradient φ y) x :=
    fun x hx ↦ continuousAt_pGradient_vec hΩ hp hφ hx
  have hint_V : IntegrableOn (fun x ↦ V x * |u x| ^ p * ρ x ^ α) Ω volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ V x * |u x| ^ p * ρ x ^ α) hup_cc1
      (fun x hx ↦ ((hV_cont x hx).mul hup_cc1.continuous.continuousAt).mul
        ((hρ_cont x hx).rpow_const (Or.inl (hρ_pos x hx).ne')))
      (fun x hx ↦ by
        have : |u x| ^ p = 0 := image_eq_zero_of_notMem_tsupport (f := fun z ↦ |u z| ^ p) hx
        simp [this])
    rwa [riemannianVolume_euclideanSpace] at h
  have hint_lhs : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ p * ρ x ^ α) Ω volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ ‖gradient u x‖ ^ p * ρ x ^ α) hu
      (fun x hx ↦ ((hu_cd.continuous_gradient one_ne_zero).continuousAt.norm.rpow_const
        (Or.inr hp0.le)).mul ((hρ_cont x hx).rpow_const (Or.inl (hρ_pos x hx).ne')))
      (fun x hx ↦ by
        have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
          ((isClosed_tsupport u).isOpen_compl.mem_nhds hx) fun y hy ↦
          image_eq_zero_of_notMem_tsupport hy
        have h0g : gradient u x = 0 := by rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
        simp [h0g, Real.zero_rpow hp0.ne'])
    rwa [riemannianVolume_euclideanSpace] at h
  have hint1 : IntegrableOn (fun x ↦ inner ℝ (pGradientField (𝓡 N) p φ x)
      (mgradient (𝓡 N) (fun y ↦ |u y| ^ p) x) * φ x ^ (-p + 1) * ρ x ^ α) Ω volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ inner ℝ (pGradientField (𝓡 N) p φ x)
        (mgradient (𝓡 N) (fun y ↦ |u y| ^ p) x) * φ x ^ (-p + 1) * ρ x ^ α) hup_cc1
      (fun x hx ↦ by
        have hup_grad_cont : ContinuousAt (fun y ↦ gradient (fun z ↦ |u z| ^ p) y) x :=
          (((isCc1On_euclidean_iff Ω _).1 hup_cc1).1.continuous_gradient one_ne_zero).continuousAt
        have hin_cont : ContinuousAt (fun y ↦ inner ℝ (pGradientField (𝓡 N) p φ y)
            (mgradient (𝓡 N) (fun z ↦ |u z| ^ p) y)) x := by
          refine ((hXφ_cont x hx).inner hup_grad_cont).congr (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
            mgradient_euclidean_eq_gradient]
          rfl
        exact (hin_cont.mul ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
          (Or.inl (hφ_pos x hx).ne'))).mul
          ((hρ_cont x hx).rpow_const (Or.inl (hρ_pos x hx).ne')))
      (fun x hx ↦ by simp [mgradient_eq_zero_of_notMem_tsupport (𝓡 N) hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hint2 : IntegrableOn (fun x ↦ (p - 1) * (‖mgradient (𝓡 N) φ x‖ ^ p * |u x| ^ p *
      ρ x ^ α * φ x ^ (-p))) Ω volume := by
    have h := (integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ ‖mgradient (𝓡 N) φ x‖ ^ p * |u x| ^ p * ρ x ^ α * φ x ^ (-p)) hup_cc1
      (fun x hx ↦ by
        have hgm : ContinuousAt (fun y ↦ ‖mgradient (𝓡 N) φ y‖) x := by
          simpa only [norm_mgradient_euclidean] using (hgm_cont x hx).norm
        exact (((hgm.rpow_const (Or.inr hp0.le)).mul hup_cc1.continuous.continuousAt).mul
          ((hρ_cont x hx).rpow_const (Or.inl (hρ_pos x hx).ne'))).mul
          ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
            (Or.inl (hφ_pos x hx).ne')))
      (fun x hx ↦ by
        have : |u x| ^ p = 0 := image_eq_zero_of_notMem_tsupport (f := fun z ↦ |u z| ^ p) hx
        simp [this])).const_mul (p - 1)
    rwa [riemannianVolume_euclideanSpace] at h
  have hpicone : ∫ x in Ω, inner ℝ (pGradientField (𝓡 N) p φ x)
        (mgradient (𝓡 N) (fun y ↦ |u y| ^ p) x) * φ x ^ (-p + 1) * ρ x ^ α ∂volume -
      (p - 1) * ∫ x in Ω, ‖mgradient (𝓡 N) φ x‖ ^ p * |u x| ^ p *
        ρ x ^ α * φ x ^ (-p) ∂volume ≤
      ∫ x in Ω, ‖gradient u x‖ ^ p * ρ x ^ α ∂volume := by
    rw [← integral_const_mul, ← integral_sub hint1 hint2]
    refine MeasureTheory.setIntegral_mono_on (hint1.sub hint2) hint_lhs hΩ.measurableSet
      fun x hx ↦ ?_
    have hφx : 0 < φ x := hφ_pos x hx
    have hρx : 0 ≤ ρ x ^ α := Real.rpow_nonneg (hρ_pos x hx).le α
    have hmg_up := mgradient_abs_rpow (I := 𝓡 N) (hu.mdifferentiable x) hp
    rw [hmg_up, real_inner_smul_right, norm_mgradient_euclidean]
    have hcs_abs : |inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x)| ≤
        ‖gradient φ x‖ ^ (p - 1) * ‖gradient u x‖ := by
      calc |inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x)|
          ≤ ‖pGradientField (𝓡 N) p φ x‖ * ‖mgradient (𝓡 N) u x‖ := abs_real_inner_le_norm _ _
        _ = ‖gradient φ x‖ ^ (p - 1) * ‖gradient u x‖ := by
            rw [norm_pGradientField (𝓡 N) hp, norm_mgradient_euclidean, norm_mgradient_euclidean]
    let a : ℝ := ‖gradient u x‖
    let b : ℝ := |u x| * ‖gradient φ x‖ / φ x
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := div_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hφx.le
    have hq_conj : p.HolderConjugate (p / (p - 1)) := by
      rw [Real.holderConjugate_iff]
      exact ⟨hp, by field_simp [(show p - 1 ≠ 0 by linarith)]; ring⟩
    have hyoung : a * b ^ (p - 1) ≤ a ^ p / p + (b ^ (p - 1)) ^ (p / (p - 1)) / (p / (p - 1)) :=
      Real.young_inequality_of_nonneg ha (Real.rpow_nonneg hb _) hq_conj
    have hb_pow : (b ^ (p - 1)) ^ (p / (p - 1)) = b ^ p := by
      rw [← Real.rpow_mul hb, mul_div_cancel₀ _ (show p - 1 ≠ 0 by linarith)]
    rw [hb_pow] at hyoung
    have hpt_young : p * (a * b ^ (p - 1)) - (p - 1) * b ^ p ≤ a ^ p := by
      have hpne : p ≠ 0 := hp0.ne'
      have hmul := mul_le_mul_of_nonneg_left hyoung hp0.le
      have h1 : p * (a ^ p / p + b ^ p / (p / (p - 1))) = a ^ p + (p - 1) * b ^ p := by
        field_simp [hpne, (show p - 1 ≠ 0 by linarith)]
      linarith
    have hterm1 : (p * |u x| ^ (p - 2) * u x) *
          inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x) * φ x ^ (-p + 1) ≤
        p * (a * b ^ (p - 1)) := by
      have habs_le : (p * |u x| ^ (p - 2) * u x) *
            inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x) ≤
          p * |u x| ^ (p - 1) * (‖gradient φ x‖ ^ (p - 1) * ‖gradient u x‖) := by
        calc (p * |u x| ^ (p - 2) * u x) *
              inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x)
            ≤ |(p * |u x| ^ (p - 2) * u x) *
                inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x)| := le_abs_self _
          _ = p * |u x| ^ (p - 2) * |u x| *
                |inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp0,
                abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          _ = p * |u x| ^ (p - 1) *
                |inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x)| := by
              congr 1; rw [mul_assoc]; congr 1
              by_cases hu0 : u x = 0
              · rw [hu0, abs_zero, mul_zero, Real.zero_rpow (by linarith)]
              · rw [← Real.rpow_add_one (abs_pos.mpr hu0).ne', show p - 2 + 1 = p - 1 by ring]
          _ ≤ p * |u x| ^ (p - 1) * (‖gradient φ x‖ ^ (p - 1) * ‖gradient u x‖) :=
              mul_le_mul_of_nonneg_left hcs_abs
                (mul_nonneg hp0.le (Real.rpow_nonneg (abs_nonneg _) _))
      have hb_eq : b ^ (p - 1) = |u x| ^ (p - 1) * ‖gradient φ x‖ ^ (p - 1) * φ x ^ (-p + 1) := by
        simp only [b]
        rw [Real.div_rpow (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hφx.le,
          Real.mul_rpow (abs_nonneg _) (norm_nonneg _), div_eq_mul_inv,
          ← Real.rpow_neg hφx.le, show -(p - 1) = -p + 1 by ring]
      calc (p * |u x| ^ (p - 2) * u x) *
            inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x) * φ x ^ (-p + 1)
          ≤ (p * |u x| ^ (p - 1) * (‖gradient φ x‖ ^ (p - 1) * ‖gradient u x‖)) *
              φ x ^ (-p + 1) :=
            mul_le_mul_of_nonneg_right habs_le (Real.rpow_nonneg hφx.le _)
        _ = p * (a * b ^ (p - 1)) := by rw [hb_eq]; simp only [a]; ring
    have hterm2 : ‖gradient φ x‖ ^ p * |u x| ^ p * φ x ^ (-p) = b ^ p := by
      simp only [b]
      rw [Real.div_rpow (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hφx.le,
        Real.mul_rpow (abs_nonneg _) (norm_nonneg _), div_eq_mul_inv,
        ← Real.rpow_neg hφx.le]
      ring
    have hcomb : ((p * |u x| ^ (p - 2) * u x) *
            inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x) * φ x ^ (-p + 1) -
          (p - 1) * (‖gradient φ x‖ ^ p * |u x| ^ p * φ x ^ (-p))) * ρ x ^ α ≤
        a ^ p * ρ x ^ α := by
      refine mul_le_mul_of_nonneg_right ?_ hρx
      rw [hterm2]; linarith
    calc (p * |u x| ^ (p - 2) * u x) *
            inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x) * φ x ^ (-p + 1) *
            ρ x ^ α -
          (p - 1) * (‖gradient φ x‖ ^ p * |u x| ^ p * ρ x ^ α * φ x ^ (-p))
        = ((p * |u x| ^ (p - 2) * u x) *
            inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) u x) * φ x ^ (-p + 1) -
          (p - 1) * (‖gradient φ x‖ ^ p * |u x| ^ p * φ x ^ (-p))) * ρ x ^ α := by ring
      _ ≤ ‖gradient u x‖ ^ p * ρ x ^ α := hcomb
  have hV_scale : ∫ x in Ω, V x * |u x| ^ p * ρ x ^ α ∂volume ≤
      ∫ x in Ω, V x / hardyConstantC p * |u x| ^ p * ρ x ^ α ∂volume := by
    have heq : (fun x ↦ V x / hardyConstantC p * |u x| ^ p * ρ x ^ α) =
        fun x ↦ (hardyConstantC p)⁻¹ * (V x * |u x| ^ p * ρ x ^ α) := by ext x; ring
    rw [heq, integral_const_mul]
    have hnn : 0 ≤ ∫ x in Ω, V x * |u x| ^ p * ρ x ^ α ∂volume :=
      setIntegral_nonneg hΩ.measurableSet fun x hx ↦
        mul_nonneg (mul_nonneg (hV_nonneg x hx) (Real.rpow_nonneg (abs_nonneg _) p))
          (Real.rpow_nonneg (hρ_pos x hx).le _)
    have h1_le : 1 ≤ (hardyConstantC p)⁻¹ := (one_le_inv₀ hCpos).mpr hCle1
    nlinarith
  exact hV_scale.trans (hsub.trans hpicone)

/-- **Corollary 7** (`\label{cor4}`, `main.tex:288-305`, repaired exponent `x_N^(α - 1)`):
improved Hardy inequality on the upper half-space `ℍ^N = ℝ^{N-1} × (0, ∞)` (`1 ≤ N`) for any
`1 < p < ∞`, `α, β ∈ ℝ`, positive weakly `p`-harmonic `φ ∈ C^1(ℍ^N)` satisfying
`(p - 1 + α + β) (∂ φ / ∂ x_N) ≤ 0`, and `u ∈ C_c^1(ℍ^N)`. Handles both `p - 1 + β ≠ 0` and
`p - 1 + β = 0`. -/
theorem corollary6_halfSpace_cc1 (hN : 1 ≤ N) {p α β : ℝ} (hp : 1 < p)
    (h1 : (α + β) * (p - 1 + β) ≤ 0)
    (h2 : p < 2 → (p - 1 + α + 2 * β) * (p - 1 + β) ≤ 0)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 1 φ (halfSpace N hN))
    (hφ_pos : ∀ x ∈ halfSpace N hN, 0 < φ x) (hharm : IsWeaklyPHarmonic (halfSpace N hN) p φ)
    (hsign : ∀ x ∈ halfSpace N hN,
      (p - 1 + α + β) * inner ℝ (gradient φ x) (lastBasisVec N hN) ≤ 0)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsCc1On (𝓡 N) (halfSpace N hN) u) :
    (|p - 1 + β| / p) ^ p *
        ∫ x in halfSpace N hN, |u x| ^ p / lastCoord N hN x ^ (p - α) ∂volume +
      (-hardyConstantC p * (p - 1 + α + β)) *
        ∫ x in halfSpace N hN,
          (inner ℝ (gradient φ x) (lastBasisVec N hN) * ‖gradient φ x‖ ^ (p - 2) /
            φ x ^ (p - 1)) * lastCoord N hN x ^ (α - 1) * |u x| ^ p ∂volume ≤
      ∫ x in halfSpace N hN, ‖gradient u x‖ ^ p * lastCoord N hN x ^ α ∂volume := by
  have hΩ := isOpen_halfSpace N hN
  have hp0 : 0 < p := by linarith
  have hode := weakRemainderSubsolution_halfSpace_of_weaklyPHarmonic hN (α := α) (β := β)
    hp hφ hφ_pos hharm
  let V : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    -hardyConstantC p * (p - 1 + α + β) *
      (inner ℝ (gradient φ x) (lastBasisVec N hN) * ‖gradient φ x‖ ^ (p - 2) /
        φ x ^ (p - 1)) * (lastCoord N hN x)⁻¹
  have hrem_eq : ∫ x in halfSpace N hN, V x * |u x| ^ p * lastCoord N hN x ^ α ∂volume =
      (-hardyConstantC p * (p - 1 + α + β)) *
        ∫ x in halfSpace N hN,
          (inner ℝ (gradient φ x) (lastBasisVec N hN) * ‖gradient φ x‖ ^ (p - 2) /
            φ x ^ (p - 1)) * lastCoord N hN x ^ (α - 1) * |u x| ^ p ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hxpos : 0 < lastCoord N hN x := hx
    simp only [V]
    rw [Real.rpow_sub hxpos, Real.rpow_one, div_eq_mul_inv]
    ring
  by_cases hβ : p - 1 + β = 0
  · have hcoeff0 : (|p - 1 + β| / p) ^ p = 0 := by
      rw [hβ, abs_zero, zero_div, Real.zero_rpow hp0.ne']
    rw [hcoeff0, zero_mul, zero_add, ← hrem_eq]
    have hV_nn : ∀ x ∈ halfSpace N hN, 0 ≤ V x := fun x hx ↦ by
      have hxpos : 0 < lastCoord N hN x := hx
      have hCpos : 0 < hardyConstantC p := hardyConstantC_pos hp
      have hfac : 0 ≤ -(hardyConstantC p *
          ((p - 1 + α + β) * inner ℝ (gradient φ x) (lastBasisVec N hN))) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hCpos.le (hsign x hx))
      have h1 : V x = (-(hardyConstantC p *
            ((p - 1 + α + β) * inner ℝ (gradient φ x) (lastBasisVec N hN)))) *
          (‖gradient φ x‖ ^ (p - 2) / φ x ^ (p - 1) * (lastCoord N hN x)⁻¹) := by
        simp only [V]; ring
      rw [h1]
      exact mul_nonneg hfac (mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (hφ_pos x hx).le _)) (inv_nonneg.mpr hxpos.le))
    have hV_cont : ∀ x ∈ halfSpace N hN, ContinuousAt V x := fun x hx ↦ by
      have hX_cont := continuousAt_pGradient_vec hΩ hp hφ hx
      have hnum : (fun y ↦ inner ℝ (gradient φ y) (lastBasisVec N hN) * ‖gradient φ y‖ ^ (p - 2)) =
          fun y ↦ inner ℝ (‖gradient φ y‖ ^ (p - 2) • gradient φ y) (lastBasisVec N hN) := by
        ext y; rw [real_inner_smul_left]; ring
      have hnum_cont : ContinuousAt
          (fun y ↦ inner ℝ (gradient φ y) (lastBasisVec N hN) * ‖gradient φ y‖ ^ (p - 2)) x := by
        rw [hnum]; exact hX_cont.inner continuousAt_const
      exact ((continuousAt_const.mul (hnum_cont.div
        ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hφ_pos x hx).ne'))
        (Real.rpow_pos_of_pos (hφ_pos x hx) _).ne')).mul
        ((contDiff_lastCoord N hN).continuous.continuousAt.inv₀
          (mem_halfSpace_iff N hN x |>.mp hx).ne'))
    exact improved_hardy_cc1_of_zero_coeff hΩ hp hβ (fun x hx ↦ hx)
      (fun x _ ↦ (contDiff_lastCoord N hN).continuous.continuousAt) hφ hφ_pos hV_nn hV_cont hode hu
  · have hsup := weakSuperharmonicWeight_halfSpace hN hβ h1
    have hsub : p < 2 → WeakSubquadraticWeight (𝓡 N) (halfSpace N hN) p α β (lastCoord N hN) :=
      fun hlt ↦ weakSubquadraticWeight_halfSpace hN hβ (h2 hlt)
    have hρ_md : ContMDiffOn (𝓡 N) 𝓘(ℝ) 1 (lastCoord N hN) (halfSpace N hN) :=
      (contMDiff_iff_contDiff.mpr (contDiff_lastCoord N hN)).contMDiffOn
    have hφ_md : ContMDiffOn (𝓡 N) 𝓘(ℝ) 1 φ (halfSpace N hN) := contMDiffOn_iff_contDiffOn.mpr hφ
    have hthm := theorem2_improved_hardy_cc1 (I := 𝓡 N) hΩ hp hρ_md (fun x hx ↦ hx) hφ_md hφ_pos
      hsup hsub hode hu
    rw [riemannianVolume_euclideanSpace] at hthm
    have hlhs : ∫ x in halfSpace N hN, ‖mgradient (𝓡 N) u x‖ ^ p *
          lastCoord N hN x ^ α ∂volume =
        ∫ x in halfSpace N hN, ‖gradient u x‖ ^ p * lastCoord N hN x ^ α ∂volume :=
      setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by rw [norm_mgradient_euclidean]
    have hhardy : hardyBestCoeff p β *
          ∫ x in halfSpace N hN, (|u x| ^ p * ‖mgradient (𝓡 N) (lastCoord N hN) x‖ ^ p /
            |lastCoord N hN x| ^ p) * lastCoord N hN x ^ α ∂volume =
        (|p - 1 + β| / p) ^ p *
          ∫ x in halfSpace N hN, |u x| ^ p / lastCoord N hN x ^ (p - α) ∂volume := by
      rw [hardyBestCoeff_def]
      congr 1
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
      have hxpos : 0 < lastCoord N hN x := hx
      rw [norm_mgradient_lastCoord, Real.one_rpow, mul_one, abs_of_pos hxpos,
        Real.rpow_sub hxpos]
      have h1 : lastCoord N hN x ^ p ≠ 0 := (Real.rpow_pos_of_pos hxpos p).ne'
      have h2 : lastCoord N hN x ^ α ≠ 0 := (Real.rpow_pos_of_pos hxpos α).ne'
      field_simp [h1, h2]
    rw [hlhs, hrem_eq, hhardy] at hthm
    exact hthm

end Corollary6

end Papers.arxiv_2308_10303
