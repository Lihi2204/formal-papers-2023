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
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Corollary 5: Euclidean Power-Weight Improved Hardy Inequalities

This module formalizes **Corollary 5** (`\label{cor2}`, `main.tex:237-266`) for the Euclidean
power weight $\rho(x) = |x|^d$ ($d \neq 0$) on domains $\Omega \subseteq \mathbb{R}^N$:

* Exact radial differential identities on $\mathbb{R}^N \setminus \{0\}$:
  `gradient_norm_rpow_eq`, `mgradient_norm_rpow_eq`, `norm_mgradient_norm_rpow`,
  `divergence_radial_smul_eq`, and `pLaplaceBeltrami_norm_rpow_eq` showing
  $\Delta_p(|x|^d) = |d|^{p-2} d (N - 1 + (d - 1)(p - 1)) |x|^{(d - 1)(p - 1) - 1}$ (note the
  repaired coefficient $N - 1 + (d - 1)(p - 1)$, documented in `README.md#formalization-notes`).
* Weak weight and remainder criteria: `weakSuperharmonicWeight_norm_rpow`,
  `weakSubquadraticWeight_norm_rpow`, and `weakRemainderSubsolution_norm_rpow_of_pde`
  (`\eqref{eq6}`, `main.tex:250`).
* **Corollary 5, Case (ii)** (`corollary4_euclidean_punctured_cc1`): open domains
  $\Omega \subseteq \mathbb{R}^N \setminus \{0\}$.
* **Corollary 5, Case (i)** (`corollary4_euclidean_cc1`): open domains
  $\Omega \subseteq \mathbb{R}^N$ ($1 \le N$, allowing $0 \in \Omega$) with $p < N + \alpha d$,
  proved via smooth radial cutoff approximation near the origin.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Distributions ENNReal Manifold Topology

section Corollary4

variable {N : ℕ}

/-- Smoothness (`C^1`) of `x ↦ ‖x‖^d` at any `x ≠ 0` in `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiffAt_norm_rpow_ne_zero (d : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x := by
  have hxsq : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ (‖y‖ ^ 2) ^ (d / 2)) x :=
    (((contDiff_norm_sq ℝ).of_le le_top).contDiffAt).rpow contDiffAt_const hxsq
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
  congr 1; ring

/-- Gradient of `x ↦ ‖x‖^d` at `x ≠ 0` in `EuclideanSpace ℝ (Fin N)`. -/
theorem gradient_norm_rpow_eq (d : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x = (d * ‖x‖ ^ (d - 2)) • x := by
  have hfd := TauCeti.hasFDerivAt_norm_rpow_of_ne d hx
  rw [gradient, hfd.fderiv]
  apply ext_inner_right ℝ; intro v
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]

/-- Manifold gradient of `x ↦ ‖x‖^d` at `x ≠ 0` in `EuclideanSpace ℝ (Fin N)`. -/
theorem mgradient_norm_rpow_eq (d : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x =
      (d * ‖x‖ ^ (d - 2)) • x := by
  rw [mgradient_euclidean_eq_gradient, gradient_norm_rpow_eq d hx]

/-- Norm of the gradient of `x ↦ ‖x‖^d` at `x ≠ 0` in `EuclideanSpace ℝ (Fin N)`. -/
theorem norm_mgradient_norm_rpow (d : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ‖mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x‖ = |d| * ‖x‖ ^ (d - 1) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_mgradient_euclidean, gradient_norm_rpow_eq d hx, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hxpos _), mul_assoc, ← Real.rpow_add_one hxpos.ne',
    show d - 2 + 1 = d - 1 by ring]

/-- Divergence of the radial vector field `x ↦ c * ‖x‖^γ • x` at `x ≠ 0` in `ℝ^N`. -/
theorem divergence_radial_smul_eq (c γ : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    divergence (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦
        ((c * ‖y‖ ^ γ) • y : TangentSpace (𝓡 N) y)) x =
      c * ((N : ℝ) + γ) * ‖x‖ ^ γ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let ℓ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := c • (γ * ‖x‖ ^ (γ - 2)) • innerSL ℝ x
  have hf_hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ c * ‖y‖ ^ γ) ℓ x :=
    (TauCeti.hasFDerivAt_norm_rpow_of_ne γ hx).const_mul c
  have hV_diff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin N) ↦ (c * ‖y‖ ^ γ) • y) x :=
    hf_hfd.differentiableAt.smul differentiableAt_id
  rw [divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin N)) hV_diff]
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (c * ‖y‖ ^ γ) • y)
      ((c * ‖x‖ ^ γ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + ℓ.smulRight x) x := by
    have hsm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (c * ‖y‖ ^ γ) • y)
        ((c * ‖x‖ ^ γ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + ℓ.smulRight x) x :=
      hf_hfd.smul (hasFDerivAt_id x)
    exact hsm
  rw [hfd.fderiv, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, show (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) = LinearMap.id from rfl,
    LinearMap.trace_id]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have hrank1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
      (ℓ.smulRight x : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
      c * γ * ‖x‖ ^ γ := by
    have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (ℓ.smulRight x : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) = ℓ x := by
      let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
      rw [LinearMap.trace_eq_matrix_trace ℝ b]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply]
      calc ∑ i, (b.repr (ℓ (b i) • x)) i
          = ∑ i, (b.repr x) i * ℓ (b i) := by simp [map_smul, smul_eq_mul, mul_comm]
        _ = ℓ (∑ i, (b.repr x) i • b i) := by rw [map_sum]; simp [map_smul, smul_eq_mul]
        _ = ℓ x := by rw [b.sum_repr x]
    rw [htr]
    simp only [ℓ, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
    rw [← Real.rpow_natCast ‖x‖ 2, show (2 : ℕ) = (2 : ℝ) by norm_num]
    calc c * (γ * ‖x‖ ^ (γ - 2) * ‖x‖ ^ (2 : ℝ))
        = c * γ * (‖x‖ ^ (γ - 2) * ‖x‖ ^ (2 : ℝ)) := by ring
      _ = c * γ * ‖x‖ ^ γ := by rw [← Real.rpow_add hxpos, sub_add_cancel]
  rw [hfin, hrank1, smul_eq_mul]
  ring

/-- Exact `p`-Laplacian of `ρ(x) = ‖x‖^d` at `x ≠ 0` in `ℝ^N`:
`Δ_p(‖x‖^d) = |d|^(p - 2) * d * (N - 1 + (d - 1)(p - 1)) * ‖x‖^((d - 1)(p - 1) - 1)`.
Note the repaired coefficient `N - 1 + (d - 1)(p - 1)` (cf. `main.tex:242, 246` and
`README.md#formalization-notes`). -/
theorem pLaplaceBeltrami_norm_rpow_eq {p d : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    pLaplaceBeltrami (𝓡 N) p (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x =
      |d| ^ (p - 2) * d * ((N : ℝ) - 1 + (d - 1) * (p - 1)) *
        ‖x‖ ^ ((d - 1) * (p - 1) - 1) := by
  have hne_open : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := isClosed_singleton.isOpen_compl
  have hev : pGradientField (𝓡 N) p (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin N) ↦
        (((|d| ^ (p - 2) * d) * ‖y‖ ^ ((d - 1) * (p - 1) - 1)) • y : TangentSpace (𝓡 N) y) := by
    filter_upwards [hne_open.mem_nhds hx] with y hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [pGradientField_apply, norm_mgradient_norm_rpow d hy, mgradient_norm_rpow_eq d hy]
    change (|d| * ‖y‖ ^ (d - 1)) ^ (p - 2) • ((d * ‖y‖ ^ (d - 2)) • y) =
      (|d| ^ (p - 2) * d * ‖y‖ ^ ((d - 1) * (p - 1) - 1)) • y
    rw [smul_smul, Real.mul_rpow (abs_nonneg d) (Real.rpow_nonneg hypos.le _),
      ← Real.rpow_mul hypos.le]
    congr 1
    calc |d| ^ (p - 2) * ‖y‖ ^ ((d - 1) * (p - 2)) * (d * ‖y‖ ^ (d - 2))
        = |d| ^ (p - 2) * d * (‖y‖ ^ ((d - 1) * (p - 2)) * ‖y‖ ^ (d - 2)) := by ring
      _ = |d| ^ (p - 2) * d * ‖y‖ ^ ((d - 1) * (p - 1) - 1) := by
        rw [← Real.rpow_add hypos]; congr 2; ring
  have hdiv_eq : divergence (𝓡 N)
      (pGradientField (𝓡 N) p (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d)) x =
      divergence (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦
        (((|d| ^ (p - 2) * d) * ‖y‖ ^ ((d - 1) * (p - 1) - 1)) • y : TangentSpace (𝓡 N) y)) x := by
    have hdiff_r : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦
        (|d| ^ (p - 2) * d * ‖y‖ ^ ((d - 1) * (p - 1) - 1)) • y) x :=
      ((TauCeti.hasFDerivAt_norm_rpow_of_ne _ hx).const_mul _).differentiableAt.smul
        differentiableAt_id
    have hdiff_l : DifferentiableAt ℝ
        (pGradientField (𝓡 N) p (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d)) x :=
      hdiff_r.congr_of_eventuallyEq hev
    rw [divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin N)) hdiff_l,
      divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin N)) hdiff_r,
      hev.fderiv_eq]
  rw [pLaplaceBeltrami_apply, hdiv_eq, divergence_radial_smul_eq _ _ hx]
  congr 1; ring

/-- Helper: general weighted weak-superharmonic inequality for `ρ(x) = ‖x‖^d` on `Ω ⊆ ℝ^N \ {0}`
via `greens_formula_euclidean_on_open`. -/
private theorem weakSuperharmonicWeight_norm_rpow_aux {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ Ω) {p α β d : ℝ} (hd : d ≠ 0)
    (hβ : p - 1 + β ≠ 0)
    (hineq : (α + β) / (p - 1 + β) +
      ((N : ℝ) - 1 + (d - 1) * (p - 1)) / (d * (p - 1 + β)) ≤ 0) :
    WeakSuperharmonicWeight (𝓡 N) Ω p α β (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ d) := by
  have hne : ∀ x ∈ Ω, x ≠ 0 := fun x hx h ↦ h0 (h ▸ hx)
  rw [weakSuperharmonicWeight_iff]
  intro ξ hξ hξ_nonneg
  rw [riemannianVolume_euclideanSpace]
  let c : ℝ := |d| ^ (p - 2) * d
  let γ : ℝ := (d - 1) * (p - 1) - 1 + (-p + 1 + α) * d
  let Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ (c * ‖x‖ ^ γ) • x
  have hZ_cd : ContDiffOn ℝ 1 Z Ω := fun x hx ↦
    ((contDiffAt_const.mul (contDiffAt_norm_rpow_ne_zero γ (hne x hx))).smul
      contDiffAt_id).contDiffWithinAt
  have hgreen := greens_formula_euclidean_on_open hΩ hξ hZ_cd
  have hlhs_eq : ∫ x in Ω, inner ℝ (mgradient (𝓡 N) ξ x)
        (pGradientField (𝓡 N) p (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x) *
        (‖x‖ ^ d) ^ (-p + 1 + α) ∂volume =
      ∫ x in Ω, inner ℝ (gradient ξ x) (Z x) ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hx0 := hne x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [inner_tangentSpace_vectorSpace, pGradientField_apply, norm_mgradient_norm_rpow d hx0,
      mgradient_norm_rpow_eq d hx0, mgradient_euclidean_eq_gradient]
    change inner ℝ (gradient ξ x) ((|d| * ‖x‖ ^ (d - 1)) ^ (p - 2) • ((d * ‖x‖ ^ (d - 2)) • x)) *
        (‖x‖ ^ d) ^ (-p + 1 + α) = inner ℝ (gradient ξ x) ((c * ‖x‖ ^ γ) • x)
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      Real.mul_rpow (abs_nonneg d) (Real.rpow_nonneg hxpos.le _),
      ← Real.rpow_mul hxpos.le, ← Real.rpow_mul hxpos.le]
    have hpow : ‖x‖ ^ ((d - 1) * (p - 2)) * ‖x‖ ^ (d - 2) * ‖x‖ ^ (d * (-p + 1 + α)) =
        ‖x‖ ^ γ := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      congr 1; simp only [γ]; ring
    calc |d| ^ (p - 2) * ‖x‖ ^ ((d - 1) * (p - 2)) *
          (d * ‖x‖ ^ (d - 2) * inner ℝ (gradient ξ x) x) *
          ‖x‖ ^ (d * (-p + 1 + α))
        = c * (‖x‖ ^ ((d - 1) * (p - 2)) * ‖x‖ ^ (d - 2) * ‖x‖ ^ (d * (-p + 1 + α))) *
            inner ℝ (gradient ξ x) x := by simp only [c]; ring
      _ = c * ‖x‖ ^ γ * inner ℝ (gradient ξ x) x := by rw [hpow]
  rw [hlhs_eq, hgreen, mul_neg, ← neg_mul, ← integral_const_mul]
  have hd_id : c = |d| ^ p / d := by
    have hdp : |d| ^ (p - 2) * |d| ^ (2 : ℝ) = |d| ^ p := by
      rw [← Real.rpow_add (abs_pos.mpr hd), sub_add_cancel]
    have hsq : |d| ^ (2 : ℝ) = d * d := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs, sq]
    simp only [c]; rw [eq_div_iff hd, mul_assoc, ← hsq, hdp]
  have hRHS_eq : ∫ x in Ω, -(1 / (p - 1 + β)) *
        (ξ x * divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x) ∂volume =
      ∫ x in Ω, (-(1 / (p - 1 + β)) * (((N : ℝ) + γ) / d)) *
        ((|d| ^ p * ‖x‖ ^ γ) * ξ x) ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    rw [divergence_radial_smul_eq c γ (hne x hx), hd_id]
    ring
  have hLHS_eq : ∫ x in Ω, (‖mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x‖ ^ p /
        (‖x‖ ^ d) ^ (p - α)) * ξ x ∂volume =
      ∫ x in Ω, (|d| ^ p * ‖x‖ ^ γ) * ξ x ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hx0 := hne x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [norm_mgradient_norm_rpow d hx0, Real.mul_rpow (abs_nonneg d) (Real.rpow_nonneg hxpos.le _),
      ← Real.rpow_mul hxpos.le, ← Real.rpow_mul hxpos.le, mul_div_assoc, ← Real.rpow_sub hxpos]
    congr 2; congr 1; simp only [γ]; ring
  rw [hLHS_eq, hRHS_eq]
  have hint_base : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (|d| ^ p * ‖x‖ ^ γ) * ξ x)
      Ω volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x : EuclideanSpace ℝ (Fin N) ↦ (|d| ^ p * ‖x‖ ^ γ) * ξ x) hξ
      (fun x hx ↦ (continuousAt_const.mul
        (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr (hne x hx))))).mul
        hξ.continuous.continuousAt)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hconst_le : 1 ≤ -(1 / (p - 1 + β)) * (((N : ℝ) + γ) / d) := by
    have hγ_id : (N : ℝ) + γ =
        ((N : ℝ) - 1 + (d - 1) * (p - 1)) + d * (-p + 1 + α) := by simp only [γ]; ring
    have hsplit : -(1 / (p - 1 + β)) * (((N : ℝ) + γ) / d) =
        1 - ((α + β) / (p - 1 + β) +
          ((N : ℝ) - 1 + (d - 1) * (p - 1)) / (d * (p - 1 + β))) := by
      rw [hγ_id]; field_simp [hd, hβ]; ring
    linarith
  refine MeasureTheory.setIntegral_mono_on hint_base (hint_base.const_mul _) hΩ.measurableSet
    fun x hx ↦ ?_
  have hnn : 0 ≤ (|d| ^ p * ‖x‖ ^ γ) * ξ x :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg d) p)
      (Real.rpow_nonneg (norm_nonneg x) _)) (hξ_nonneg x hx)
  nlinarith

/-- On `Ω ⊆ ℝ^N \ {0}`, the power weight `ρ(x) = ‖x‖^d` satisfies `WeakSuperharmonicWeight`
under the repaired algebraic conditions (`main.tex:241-242` with `N - 1`). -/
theorem weakSuperharmonicWeight_norm_rpow {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ Ω) {p α β d : ℝ} (hd : d ≠ 0) (hβ : p - 1 + β ≠ 0)
    (h1 : (α + β) / (p - 1 + β) ≤ 0)
    (h2 : ((N : ℝ) - 1 + (d - 1) * (p - 1)) / (d * (p - 1 + β)) ≤ 0) :
    WeakSuperharmonicWeight (𝓡 N) Ω p α β (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ d) :=
  weakSuperharmonicWeight_norm_rpow_aux hΩ h0 hd hβ (by linarith)

/-- On `Ω ⊆ ℝ^N \ {0}`, the power weight `ρ(x) = ‖x‖^d` satisfies `WeakSubquadraticWeight`
under the repaired algebraic conditions (`main.tex:241, 246` with `N - 1`). -/
theorem weakSubquadraticWeight_norm_rpow {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ Ω) {p α β d : ℝ} (hd : d ≠ 0) (hβ : p - 1 + β ≠ 0)
    (h1 : (α + β) / (p - 1 + β) ≤ 0)
    (h3 : ((N : ℝ) - 1 + (d - 1) * (p - 1)) / (d * (p - 1 + β)) ≤ -1) :
    WeakSubquadraticWeight (𝓡 N) Ω p α β (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ d) := by
  have hρ_pos : ∀ x ∈ Ω, 0 < ‖x‖ ^ d := fun x hx ↦
    Real.rpow_pos_of_pos (norm_pos_iff.mpr fun h ↦ h0 (h ▸ hx)) d
  rw [weakSubquadraticWeight_iff_weakSuperharmonicWeight hΩ.measurableSet hρ_pos]
  refine weakSuperharmonicWeight_norm_rpow_aux hΩ h0 hd hβ ?_
  have hshift : (p - 1 + α + β + β) / (p - 1 + β) = 1 + (α + β) / (p - 1 + β) := by
    field_simp [hβ]; ring
  linarith

/-- Pointwise differential inequality `\eqref{eq6}` (`main.tex:250`) implies
`WeakRemainderSubsolution` for `ρ(x) = ‖x‖^d` on `Ω ⊆ ℝ^N \ {0}`. -/
theorem weakRemainderSubsolution_norm_rpow_of_pde {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ Ω) {p α β d : ℝ} (hp : 1 < p)
    {V φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hXφ : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖gradient φ x‖ ^ (p - 2) • gradient φ x) Ω)
    (hV_cont : ∀ x ∈ Ω, ContinuousAt V x)
    (hpde : ∀ x ∈ Ω,
      pLaplaceBeltrami (𝓡 N) p φ x +
        (d * (p - 1 + α + β) / ‖x‖ ^ 2) * ‖gradient φ x‖ ^ (p - 2) * inner ℝ (gradient φ x) x +
        (V x / hardyConstantC p) * φ x ^ (p - 1) ≤ 0) :
    WeakRemainderSubsolution (𝓡 N) Ω p α β (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ d) V φ := by
  have hne : ∀ x ∈ Ω, x ≠ 0 := fun x hx h ↦ h0 (h ▸ hx)
  rw [weakRemainderSubsolution_iff]
  intro ξ hξ hξ_nonneg
  rw [riemannianVolume_euclideanSpace]
  let Xφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ ‖gradient φ x‖ ^ (p - 2) • gradient φ x
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α
  let Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ g x • Xφ x
  have hφ_rpow : ContDiffOn ℝ 1 (fun x ↦ φ x ^ (-p + 1)) Ω := fun x hx ↦
    ((hφ.contDiffAt (hΩ.mem_nhds hx)).rpow contDiffAt_const (hφ_pos x hx).ne').contDiffWithinAt
  have hρ_rpow : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ (‖x‖ ^ d) ^ α) Ω := fun x hx ↦
    ((contDiffAt_norm_rpow_ne_zero d (hne x hx)).rpow contDiffAt_const
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne x hx)) d).ne').contDiffWithinAt
  have hg_cd : ContDiffOn ℝ 1 g Ω := hφ_rpow.mul hρ_rpow
  have hZ_cd : ContDiffOn ℝ 1 Z Ω := hg_cd.smul hXφ
  have hgreen := greens_formula_euclidean_on_open hΩ hξ hZ_cd
  have hglhs : ∫ x in Ω, inner ℝ (pGradientField (𝓡 N) p φ x) (mgradient (𝓡 N) ξ x) *
        φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α ∂volume =
      ∫ x in Ω, inner ℝ (gradient ξ x) (Z x) ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
      mgradient_euclidean_eq_gradient]
    change inner ℝ (Xφ x) (gradient ξ x) * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α =
      inner ℝ (gradient ξ x) (g x • Xφ x)
    rw [real_inner_smul_right, real_inner_comm (Xφ x)]; simp only [g]; ring
  have hdivZ : ∀ x ∈ Ω, divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x =
      φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α * pLaplaceBeltrami (𝓡 N) p φ x +
        (d * α / ‖x‖ ^ 2) * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α * ‖gradient φ x‖ ^ (p - 2) *
          inner ℝ (gradient φ x) x -
        (p - 1) * ‖gradient φ x‖ ^ p * (‖x‖ ^ d) ^ α * φ x ^ (-p) := by
    intro x hx
    have hx0 := hne x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hgd : MDifferentiableAt (𝓡 N) 𝓘(ℝ) g x :=
      (contMDiffAt_iff_contDiffAt.mpr (hg_cd.contDiffAt (hΩ.mem_nhds hx))).mdifferentiableAt
        one_ne_zero
    let Xφ' : (y : EuclideanSpace ℝ (Fin N)) → TangentSpace (𝓡 N) y := fun y ↦ Xφ y
    have hXd : MDifferentiableAt (𝓡 N) (𝓡 N).tangent (T% Xφ') x := by
      have hpair : ContMDiffAt (𝓡 N) (𝓡 N).tangent 1 (fun y ↦ (y, Xφ y)) x :=
        contMDiffAt_id.prodMk (contMDiffAt_iff_contDiffAt.mpr (hXφ.contDiffAt (hΩ.mem_nhds hx)))
      rw [chartedSpaceSelf_prod] at hpair
      exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.contMDiffAt.comp x
        hpair).mdifferentiableAt one_ne_zero
    have hdivX : divergence (𝓡 N) Xφ' x = pLaplaceBeltrami (𝓡 N) p φ x := by
      rw [pLaplaceBeltrami_apply]
      have hev : Xφ' = pGradientField (𝓡 N) p φ :=
        funext fun y ↦ (pGradientField_euclidean_eq p φ y).symm
      rw [hev]
    have h1 := divergence_smul_eq_add_inner_mgradient (I := 𝓡 N) g Xφ' x hgd hXd
    have hgrad_g : mgradient (𝓡 N) g x =
        ((-p + 1) * φ x ^ (-p) * (‖x‖ ^ d) ^ α) • mgradient (𝓡 N) φ x +
          (φ x ^ (-p + 1) * (α * (‖x‖ ^ d) ^ (α - 1))) •
            mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x := by
      have hφ1d : MDifferentiableAt (𝓡 N) 𝓘(ℝ) φ x :=
        (contMDiffAt_iff_contDiffAt.mpr (hφ.contDiffAt (hΩ.mem_nhds hx))).mdifferentiableAt
          one_ne_zero
      have hρ1d : MDifferentiableAt (𝓡 N) 𝓘(ℝ)
          (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x :=
        (contMDiffAt_iff_contDiffAt.mpr
          (contDiffAt_norm_rpow_ne_zero d hx0)).mdifferentiableAt one_ne_zero
      have hmul := mgradient_mul_apply (I := 𝓡 N)
        (mdifferentiableAt_rpow_of_pos hφ1d (hφ_pos x hx) (-p + 1))
        (mdifferentiableAt_rpow_of_pos hρ1d (Real.rpow_pos_of_pos hxpos d) α)
      rw [mgradient_rpow_of_pos hφ1d (hφ_pos x hx) (-p + 1),
        mgradient_rpow_of_pos hρ1d (Real.rpow_pos_of_pos hxpos d) α,
        show -p + 1 - 1 = -p by ring, smul_smul, smul_smul] at hmul
      simpa only [g, add_comm, mul_comm, mul_assoc, mul_left_comm] using hmul
    have hZ_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ (Z y : TangentSpace (𝓡 N) y)) = g • Xφ' := rfl
    rw [hZ_eq, h1, hdivX, hgrad_g, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hself : inner ℝ (mgradient (𝓡 N) φ x) (Xφ' x) = ‖gradient φ x‖ ^ p := by
      have heq : Xφ' x = pGradientField (𝓡 N) p φ x :=
        (pGradientField_euclidean_eq p φ x).symm
      rw [heq, inner_self_pGradientField (𝓡 N) hp φ x, norm_mgradient_euclidean]
    have hcross : inner ℝ (mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x)
        (Xφ' x) =
        d * ‖x‖ ^ (d - 2) * ‖gradient φ x‖ ^ (p - 2) * inner ℝ (gradient φ x) x := by
      rw [inner_tangentSpace_vectorSpace, mgradient_norm_rpow_eq d hx0]
      change inner ℝ ((d * ‖x‖ ^ (d - 2)) • x) (‖gradient φ x‖ ^ (p - 2) • gradient φ x) = _
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x (gradient φ x)]; ring
    have hρfac : (‖x‖ ^ d) ^ (α - 1) * ‖x‖ ^ (d - 2) = (‖x‖ ^ d) ^ α / ‖x‖ ^ 2 := by
      rw [← Real.rpow_mul hxpos.le, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos,
        ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_sub hxpos]
      congr 1; push_cast; ring
    rw [hself, hcross]
    simp only [g]
    calc φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α * pLaplaceBeltrami (𝓡 N) p φ x +
          ((-p + 1) * φ x ^ (-p) * (‖x‖ ^ d) ^ α * ‖gradient φ x‖ ^ p +
            φ x ^ (-p + 1) * (α * (‖x‖ ^ d) ^ (α - 1)) *
              (d * ‖x‖ ^ (d - 2) * ‖gradient φ x‖ ^ (p - 2) * inner ℝ (gradient φ x) x))
        = φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α * pLaplaceBeltrami (𝓡 N) p φ x +
            d * α * φ x ^ (-p + 1) * ((‖x‖ ^ d) ^ (α - 1) * ‖x‖ ^ (d - 2)) *
              ‖gradient φ x‖ ^ (p - 2) * inner ℝ (gradient φ x) x -
            (p - 1) * ‖gradient φ x‖ ^ p * (‖x‖ ^ d) ^ α * φ x ^ (-p) := by ring
      _ = _ := by rw [hρfac]; ring
  rw [hglhs, hgreen]
  have hdivZ_cont : ContinuousOn
      (fun x ↦ divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x) Ω := by
    intro x hx
    let trCLM : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))).comp (ContinuousLinearMap.coeLM ℝ)
    have hev : (fun y ↦ divergence (𝓡 N) (fun z ↦ (Z z : TangentSpace (𝓡 N) z)) y) =ᶠ[𝓝 x]
        fun y ↦ trCLM (fderiv ℝ Z y) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin N))
        ((hZ_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero)
    exact (ContinuousAt.congr
      ((LinearMap.continuous_of_finiteDimensional trCLM).continuousAt.comp
        ((hZ_cd.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv one_ne_zero))
      hev.symm).continuousWithinAt
  have hint0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
      V x / hardyConstantC p * ξ x * (‖x‖ ^ d) ^ α) Ω volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x : EuclideanSpace ℝ (Fin N) ↦ V x / hardyConstantC p * ξ x * (‖x‖ ^ d) ^ α) hξ
      (fun x hx ↦ (((hV_cont x hx).div_const _).mul hξ.continuous.continuousAt).mul
        ((hρ_rpow.contDiffAt (hΩ.mem_nhds hx)).continuousAt))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hint1 : IntegrableOn (fun x ↦ -(ξ x *
      divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x)) Ω volume := by
    have h := (integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ ξ x * divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x) hξ
      (fun x hx ↦ hξ.continuous.continuousAt.mul (hdivZ_cont.continuousAt (hΩ.mem_nhds hx)))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])).neg
    rwa [riemannianVolume_euclideanSpace] at h
  have hint2 : IntegrableOn (fun x ↦ (p - 1) * (‖mgradient (𝓡 N) φ x‖ ^ p * ξ x *
      (‖x‖ ^ d) ^ α * φ x ^ (-p))) Ω volume := by
    have h := (integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ ‖mgradient (𝓡 N) φ x‖ ^ p * ξ x * (‖x‖ ^ d) ^ α * φ x ^ (-p)) hξ
      (fun x hx ↦ by
        have hgm : ContinuousAt (fun y ↦ ‖mgradient (𝓡 N) φ y‖) x := by
          have hev : (fun y ↦ ‖mgradient (𝓡 N) φ y‖) = fun y ↦ ‖gradient φ y‖ :=
            funext fun y ↦ norm_mgradient_euclidean φ y
          rw [hev]
          have hf1 := ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv one_ne_zero)
          exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
            continuous_id).continuousAt.comp hf1 |>.norm
        exact (((hgm.rpow_const (Or.inr (by linarith))).mul hξ.continuous.continuousAt).mul
          (hρ_rpow.contDiffAt (hΩ.mem_nhds hx)).continuousAt).mul
          (((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt).rpow_const
            (Or.inl (hφ_pos x hx).ne')))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])).const_mul (p - 1)
    rwa [riemannianVolume_euclideanSpace] at h
  have hint3 : IntegrableOn (fun x ↦ (p - 1 + β) *
      (inner ℝ (pGradientField (𝓡 N) p φ x)
        (mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x) *
        ξ x * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ (-1 + α))) Ω volume := by
    have h := (integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ inner ℝ (pGradientField (𝓡 N) p φ x)
        (mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x) *
        ξ x * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ (-1 + α)) hξ
      (fun x hx ↦ by
        have hX_cont : ContinuousAt Xφ x := (hXφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt
        have hρg_cont : ContinuousAt
            (fun y : EuclideanSpace ℝ (Fin N) ↦ (d * ‖y‖ ^ (d - 2)) • y) x :=
          (continuousAt_const.mul
            (continuous_norm.continuousAt.rpow_const
              (Or.inl (norm_ne_zero_iff.mpr (hne x hx))))).smul continuousAt_id
        have hev_in : (fun y ↦ inner ℝ (pGradientField (𝓡 N) p φ y)
            (mgradient (𝓡 N) (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ d) y)) =ᶠ[𝓝 x]
            fun y ↦ inner ℝ (Xφ y) ((d * ‖y‖ ^ (d - 2)) • y) := by
          filter_upwards [hΩ.mem_nhds hx] with y hy
          rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
            mgradient_norm_rpow_eq d (hne y hy)]; rfl
        exact ((((hX_cont.inner hρg_cont).congr hev_in.symm).mul hξ.continuous.continuousAt).mul
          ((hφ_rpow.contDiffAt (hΩ.mem_nhds hx)).continuousAt)).mul
          ((contDiffAt_norm_rpow_ne_zero d (hne x hx)).continuousAt.rpow_const
            (Or.inl (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne x hx)) d).ne')))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])).const_mul (p - 1 + β)
    rwa [riemannianVolume_euclideanSpace] at h
  have hint12 : IntegrableOn (fun x ↦ -(ξ x *
      divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x) -
      (p - 1) * (‖mgradient (𝓡 N) φ x‖ ^ p * ξ x * (‖x‖ ^ d) ^ α * φ x ^ (-p))) Ω volume :=
    hint1.sub hint2
  rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hint1 hint2, ← integral_sub hint12 hint3]
  refine MeasureTheory.setIntegral_mono_on hint0 (hint12.sub hint3) hΩ.measurableSet fun x hx ↦ ?_
  have hx0 := hne x hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hscale : 0 ≤ ξ x * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α :=
    mul_nonneg (mul_nonneg (hξ_nonneg x hx) (Real.rpow_nonneg (hφ_pos x hx).le _))
      (Real.rpow_nonneg (Real.rpow_nonneg hxpos.le d) α)
  have hineq := mul_nonpos_of_nonneg_of_nonpos hscale (hpde x hx)
  have hφ1 : φ x ^ (-p + 1) * φ x ^ (p - 1) = 1 := by
    rw [← Real.rpow_add (hφ_pos x hx), show -p + 1 + (p - 1) = 0 by ring, Real.rpow_zero]
  have hcross : inner ℝ (pGradientField (𝓡 N) p φ x)
      (mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x) *
      (‖x‖ ^ d) ^ (-1 + α) =
      (d / ‖x‖ ^ 2) * (‖x‖ ^ d) ^ α * ‖gradient φ x‖ ^ (p - 2) * inner ℝ (gradient φ x) x := by
    rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq, mgradient_norm_rpow_eq d hx0]
    change inner ℝ (‖gradient φ x‖ ^ (p - 2) • gradient φ x) ((d * ‖x‖ ^ (d - 2)) • x) *
      (‖x‖ ^ d) ^ (-1 + α) = _
    rw [real_inner_smul_left, real_inner_smul_right]
    have hpow : ‖x‖ ^ (d - 2) * (‖x‖ ^ d) ^ (-1 + α) = (‖x‖ ^ d) ^ α / ‖x‖ ^ 2 := by
      rw [← Real.rpow_mul hxpos.le, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos,
        ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_sub hxpos]
      congr 1; push_cast; ring
    calc ‖gradient φ x‖ ^ (p - 2) * (d * ‖x‖ ^ (d - 2) * inner ℝ (gradient φ x) x) *
          (‖x‖ ^ d) ^ (-1 + α)
        = d * (‖x‖ ^ (d - 2) * (‖x‖ ^ d) ^ (-1 + α)) * ‖gradient φ x‖ ^ (p - 2) *
            inner ℝ (gradient φ x) x := by ring
      _ = _ := by rw [hpow]; ring
  rw [hdivZ x hx, norm_mgradient_euclidean]
  have hterm3 : (p - 1 + β) * (inner ℝ (pGradientField (𝓡 N) p φ x)
        (mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x) *
        ξ x * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ (-1 + α)) =
      (p - 1 + β) * (d / ‖x‖ ^ 2) * ξ x * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α *
        ‖gradient φ x‖ ^ (p - 2) * inner ℝ (gradient φ x) x := by
    have h1 := congrArg (fun t ↦ (p - 1 + β) * (ξ x * φ x ^ (-p + 1)) * t) hcross
    linarith
  rw [hterm3]
  have hVterm : V x / hardyConstantC p * ξ x * (‖x‖ ^ d) ^ α =
      ξ x * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α * ((V x / hardyConstantC p) * φ x ^ (p - 1)) := by
    calc V x / hardyConstantC p * ξ x * (‖x‖ ^ d) ^ α
        = V x / hardyConstantC p * ξ x * (‖x‖ ^ d) ^ α * (φ x ^ (-p + 1) * φ x ^ (p - 1)) := by
          rw [hφ1, mul_one]
      _ = _ := by ring
  rw [hVterm]
  have hdiff : -(ξ x * (φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α * pLaplaceBeltrami (𝓡 N) p φ x +
          d * α / ‖x‖ ^ 2 * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α * ‖gradient φ x‖ ^ (p - 2) *
            inner ℝ (gradient φ x) x -
          (p - 1) * ‖gradient φ x‖ ^ p * (‖x‖ ^ d) ^ α * φ x ^ (-p))) -
        (p - 1) * (‖gradient φ x‖ ^ p * ξ x * (‖x‖ ^ d) ^ α * φ x ^ (-p)) -
        (p - 1 + β) * (d / ‖x‖ ^ 2) * ξ x * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α *
          ‖gradient φ x‖ ^ (p - 2) * inner ℝ (gradient φ x) x -
        ξ x * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α * (V x / hardyConstantC p * φ x ^ (p - 1)) =
      -(ξ x * φ x ^ (-p + 1) * (‖x‖ ^ d) ^ α *
        (pLaplaceBeltrami (𝓡 N) p φ x +
          d * (p - 1 + α + β) / ‖x‖ ^ 2 * ‖gradient φ x‖ ^ (p - 2) * inner ℝ (gradient φ x) x +
          V x / hardyConstantC p * φ x ^ (p - 1))) := by ring
  linarith

/-- **Corollary 5, Case (ii)** (`\label{cor2}`, `main.tex:238-264`): Euclidean power-weight improved
Hardy inequality on an open domain `Ω ⊆ ℝ^N \ {0}` for all `u ∈ C_c^1(Ω)`, with repaired dimension
coefficient `N - 1 + (d - 1)(p - 1)`. -/
theorem corollary4_euclidean_punctured_cc1 {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ Ω) {p α β d : ℝ} (hp : 1 < p) (hd : d ≠ 0)
    (hβ : p - 1 + β ≠ 0)
    (h1 : (α + β) / (p - 1 + β) ≤ 0)
    (h2 : ((N : ℝ) - 1 + (d - 1) * (p - 1)) / (d * (p - 1 + β)) ≤ 0)
    (h3 : p < 2 → ((N : ℝ) - 1 + (d - 1) * (p - 1)) / (d * (p - 1 + β)) ≤ -1)
    {V φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hode : WeakRemainderSubsolution (𝓡 N) Ω p α β
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ d) V φ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsCc1On (𝓡 N) Ω u) :
    (|d * (p - 1 + β)| / p) ^ p *
        ∫ x in Ω, |u x| ^ p / ‖x‖ ^ (p - α * d) ∂volume +
      ∫ x in Ω, V x * |u x| ^ p * ‖x‖ ^ (α * d) ∂volume ≤
      ∫ x in Ω, ‖gradient u x‖ ^ p * ‖x‖ ^ (α * d) ∂volume := by
  have hne : ∀ x ∈ Ω, x ≠ 0 := fun x hx h ↦ h0 (h ▸ hx)
  have hρ_cd : ContMDiffOn (𝓡 N) 𝓘(ℝ) 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ d) Ω :=
    contMDiffOn_iff_contDiffOn.mpr fun x hx ↦
      (contDiffAt_norm_rpow_ne_zero d (hne x hx)).contDiffWithinAt
  have hρ_pos : ∀ x ∈ Ω, 0 < ‖x‖ ^ d := fun x hx ↦
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne x hx)) d
  have hsup := weakSuperharmonicWeight_norm_rpow hΩ h0 hd hβ h1 h2
  have hsub : p < 2 → WeakSubquadraticWeight (𝓡 N) Ω p α β
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ d) :=
    fun hp2 ↦ weakSubquadraticWeight_norm_rpow hΩ h0 hd hβ h1 (h3 hp2)
  have hthm := theorem2_improved_hardy_cc1 hΩ hp hρ_cd hρ_pos
    (contMDiffOn_iff_contDiffOn.mpr hφ) hφ_pos hsup hsub hode hu
  rw [riemannianVolume_euclideanSpace] at hthm
  have hp0 : 0 < p := by linarith
  have hlhs : ∫ x in Ω, ‖mgradient (𝓡 N) u x‖ ^ p * (‖x‖ ^ d) ^ α ∂volume =
      ∫ x in Ω, ‖gradient u x‖ ^ p * ‖x‖ ^ (α * d) ∂volume :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
      rw [norm_mgradient_euclidean, ← Real.rpow_mul (norm_nonneg x), mul_comm d α]
  have hrem : ∫ x in Ω, V x * |u x| ^ p * (‖x‖ ^ d) ^ α ∂volume =
      ∫ x in Ω, V x * |u x| ^ p * ‖x‖ ^ (α * d) ∂volume :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
      rw [← Real.rpow_mul (norm_nonneg x), mul_comm d α]
  have hhardy : hardyBestCoeff p β *
        ∫ x in Ω, (|u x| ^ p *
          ‖mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ d) x‖ ^ p /
          |‖x‖ ^ d| ^ p) * (‖x‖ ^ d) ^ α ∂volume =
      (|d * (p - 1 + β)| / p) ^ p *
        ∫ x in Ω, |u x| ^ p / ‖x‖ ^ (p - α * d) ∂volume := by
    have hcoeff : (|d * (p - 1 + β)| / p) ^ p = hardyBestCoeff p β * |d| ^ p := by
      rw [hardyBestCoeff_def, abs_mul, mul_div_assoc,
        Real.mul_rpow (abs_nonneg d) (div_nonneg (abs_nonneg _) hp0.le), mul_comm]
    rw [hcoeff, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hx0 := hne x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [norm_mgradient_norm_rpow d hx0, abs_of_pos (Real.rpow_pos_of_pos hxpos d),
      Real.mul_rpow (abs_nonneg d) (Real.rpow_nonneg hxpos.le _),
      ← Real.rpow_mul hxpos.le, ← Real.rpow_mul hxpos.le, ← Real.rpow_mul hxpos.le]
    have hpow : ‖x‖ ^ ((d - 1) * p) / ‖x‖ ^ (d * p) * ‖x‖ ^ (d * α) =
        (‖x‖ ^ (p - α * d))⁻¹ := by
      rw [← Real.rpow_sub hxpos, ← Real.rpow_add hxpos, ← Real.rpow_neg hxpos.le]
      congr 1; ring
    rw [div_eq_mul_inv]
    calc |u x| ^ p * (|d| ^ p * ‖x‖ ^ ((d - 1) * p)) * (‖x‖ ^ (d * p))⁻¹ * ‖x‖ ^ (d * α)
        = |d| ^ p * (|u x| ^ p * (‖x‖ ^ ((d - 1) * p) / ‖x‖ ^ (d * p) * ‖x‖ ^ (d * α))) := by
          rw [div_eq_mul_inv]; ring
      _ = |d| ^ p * (|u x| ^ p * (‖x‖ ^ (p - α * d))⁻¹) := by rw [hpow]
  rw [hlhs, hrem, hhardy] at hthm
  exact hthm

/-- **Corollary 5, Case (i)** (`\label{cor2}`, `main.tex:238-264`): Euclidean power-weight improved
Hardy inequality on any open domain `Ω ⊆ ℝ^N` (`1 ≤ N`, allowing `0 ∈ Ω`) with `p < N + α d`,
proved from Case (ii) via smooth radial cutoff approximation near the origin. -/
theorem corollary4_euclidean_cc1 (hN : 1 ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {p α β d : ℝ} (hp : 1 < p) (hd : d ≠ 0) (hβ : p - 1 + β ≠ 0)
    (hpN : p < (N : ℝ) + α * d)
    (h1 : (α + β) / (p - 1 + β) ≤ 0)
    (h2 : ((N : ℝ) - 1 + (d - 1) * (p - 1)) / (d * (p - 1 + β)) ≤ 0)
    (h3 : p < 2 → ((N : ℝ) - 1 + (d - 1) * (p - 1)) / (d * (p - 1 + β)) ≤ -1)
    {V φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV_nonneg : ∀ x ∈ Ω \ {0}, 0 ≤ V x) (hV_cont : ∀ x ∈ Ω \ {0}, ContinuousAt V x)
    (hφ : ContDiffOn ℝ 1 φ (Ω \ {0})) (hφ_pos : ∀ x ∈ Ω \ {0}, 0 < φ x)
    (hode : WeakRemainderSubsolution (𝓡 N) (Ω \ {0}) p α β
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ d) V φ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsCc1On (𝓡 N) Ω u) :
    ENNReal.ofReal ((|d * (p - 1 + β)| / p) ^ p) *
        ∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ p / ‖x‖ ^ (p - α * d)) ∂volume +
      ∫⁻ x in Ω, ENNReal.ofReal (V x * |u x| ^ p * ‖x‖ ^ (α * d)) ∂volume ≤
      ∫⁻ x in Ω, ENNReal.ofReal (‖gradient u x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume := by
  have hNonempty : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin N)) := inferInstance
  set Ω₀ : Set (EuclideanSpace ℝ (Fin N)) := Ω \ {0}
  have hΩ₀ : IsOpen Ω₀ := hΩ.sdiff isClosed_singleton
  have h0_not : (0 : EuclideanSpace ℝ (Fin N)) ∉ Ω₀ := fun h ↦ h.2 rfl
  have hsing_null : (volume : Measure (EuclideanSpace ℝ (Fin N))) {0} = 0 := by simp
  have hdiff_ae : (volume.restrict Ω₀) = (volume.restrict Ω) := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun x hx ↦ False.elim (hx.2 hx.1.1)) measure_empty,
      measure_mono_null (fun x hx ↦ by
        by_contra hx0
        exact hx.2 ⟨hx.1, hx0⟩) hsing_null⟩
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hf_cd : ContDiff ℝ 1 f := f.contDiff (n := (1 : ℕ∞))
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  let η : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ 1 - f ((ε n)⁻¹ • x)
  let u_n : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ η n x * u x
  have hu_cd : ContDiff ℝ 1 u := ((isCc1On_euclidean_iff Ω u).1 hu).1
  have hu_cs : HasCompactSupport u := ((isCc1On_euclidean_iff Ω u).1 hu).2.1
  have hu_ts : tsupport u ⊆ Ω := ((isCc1On_euclidean_iff Ω u).1 hu).2.2
  have hη_cd : ∀ n, ContDiff ℝ 1 (η n) := fun n ↦
    contDiff_const.sub (hf_cd.comp (contDiff_id.const_smul (ε n)⁻¹))
  have hun_cc1 : ∀ n, IsCc1On (𝓡 N) Ω₀ (u_n n) := by
    intro n
    rw [isCc1On_euclidean_iff]
    have hts : tsupport (u_n n) ⊆ Ω₀ := by
      have hsub : Function.support (u_n n) ⊆
          tsupport u ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (ε n))ᶜ := by
        intro x hx
        refine ⟨subset_tsupport u (fun hu0 ↦ hx (by simp [u_n, hu0])), fun hball ↦ hx ?_⟩
        simp only [u_n, η]
        have hmem : (ε n)⁻¹ • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (hε_pos n))]
          rw [Metric.mem_ball, dist_zero_right] at hball
          exact le_of_lt ((inv_mul_lt_iff₀ (hε_pos n)).mpr (by simpa only [mul_one] using hball))
        simp [f.one_of_mem_closedBall hmem]
      have hcl : tsupport (u_n n) ⊆
          tsupport u ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (ε n))ᶜ :=
        closure_minimal hsub
          ((isClosed_tsupport u).inter (isClosed_compl_iff.mpr Metric.isOpen_ball))
      intro x hx
      rcases hcl hx with ⟨hxu, hxnot⟩
      refine ⟨hu_ts hxu, fun hx0 ↦ hxnot ?_⟩
      rw [hx0]; exact Metric.mem_ball_self (hε_pos n)
    exact ⟨(hη_cd n).mul hu_cd, hu_cs.mul_left, hts⟩
  have hp0 : 0 < p := by linarith
  have hu_pt : ∀ x ∈ Ω₀, Tendsto (fun n ↦ u_n n x) atTop (𝓝 (u x)) := by
    intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (2 / ‖x‖)) fun n hn ↦ ?_
    have hgt : 2 * ε n < ‖x‖ := by
      have hn1 : 2 / ‖x‖ < (n : ℝ) + 1 :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_of_le hn)
      have : 2 < ((n : ℝ) + 1) * ‖x‖ := (div_lt_iff₀ hxpos).mp hn1
      simp only [ε]
      calc 2 * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) := by ring
        _ < ‖x‖ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hnot : (ε n)⁻¹ • x ∉ Function.support f := by
      rw [f.support_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hε_pos n)), not_lt]
      exact le_of_lt ((lt_inv_mul_iff₀ (hε_pos n)).mpr (by simpa only [mul_comm] using hgt))
    simp only [u_n, η, Function.notMem_support.mp hnot, sub_zero, one_mul]
  obtain ⟨Mu, hMu_nonneg, hMu⟩ : ∃ Mu ≥ 0, ∀ x, |u x| ≤ Mu := by
    obtain ⟨C, hC⟩ := hu_cs.exists_bound_of_continuous hu_cd.continuous
    exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  obtain ⟨Mg, hMg_nonneg, hMg⟩ : ∃ Mg ≥ 0, ∀ x, ‖gradient u x‖ ≤ Mg := by
    have hgrad_cs : HasCompactSupport (gradient u) := by
      refine hu_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ ?_)
        (isClosed_tsupport u))
      by_contra hnot
      have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        ((isClosed_tsupport u).isOpen_compl.mem_nhds hnot) fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy
      have h0g : gradient u x = 0 := by rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
      exact hx h0g
    obtain ⟨C, hC⟩ := hgrad_cs.exists_bound_of_continuous (hu_cd.continuous_gradient one_ne_zero)
    exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  obtain ⟨Mf, hMf_nonneg, hMf⟩ : ∃ Mf ≥ 0, ∀ x, ‖gradient f x‖ ≤ Mf := by
    have hgrad_cs : HasCompactSupport (gradient f) := by
      refine f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f))
      by_contra hnot
      have hev : (f : _ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        ((isClosed_tsupport f).isOpen_compl.mem_nhds hnot) fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy
      have h0g : gradient f x = 0 := by rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
      exact hx h0g
    obtain ⟨C, hC⟩ := hgrad_cs.exists_bound_of_continuous (hf_cd.continuous_gradient one_ne_zero)
    exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  set C_grad : ℝ := Mg + Mu * Mf
  have hC_grad_nonneg : 0 ≤ C_grad := by positivity
  set C_wt : ℝ := max 1 ((2 : ℝ) ^ (α * d))
  have hC_wt_nonneg : 0 ≤ C_wt := le_trans zero_le_one (le_max_left _ _)
  set C_err : ℝ := C_grad ^ p * C_wt * (2 : ℝ) ^ N
  have hC_err_nonneg : 0 ≤ C_err := by positivity
  let err : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (C_err * (ε n) ^ ((N : ℝ) + α * d - p)) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hexp_pos : 0 < (N : ℝ) + α * d - p := by linarith
    have hrpow_tend : Tendsto (fun n ↦ (ε n) ^ ((N : ℝ) + α * d - p)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using
        (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp hε_tend
    have hmul_tend : Tendsto (fun n ↦ C_err * (ε n) ^ ((N : ℝ) + α * d - p)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hrpow_tend.const_mul C_err
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal (C_err * (ε n) ^ ((N : ℝ) + α * d - p)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hmul_tend
    simpa only [err, zero_mul] using
      ENNReal.Tendsto.mul_const hofReal (Or.inr measure_ball_lt_top.ne)
  have hint_rem : ∀ n, IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
      V x * |u_n n x| ^ p * ‖x‖ ^ (α * d)) Ω₀ volume := fun n ↦ by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x : EuclideanSpace ℝ (Fin N) ↦ V x * |u_n n x| ^ p * ‖x‖ ^ (α * d)) (hun_cc1 n)
      (fun x hx ↦ ((hV_cont x hx).mul
        ((hun_cc1 n).continuous.abs.continuousAt.rpow_const (Or.inr hp0.le))).mul
        (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx.2))))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne'])
    rwa [riemannianVolume_euclideanSpace] at h
  have hstep : ∀ n,
      ENNReal.ofReal ((|d * (p - 1 + β)| / p) ^ p) *
          ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ p / ‖x‖ ^ (p - α * d)) ∂volume +
        ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u_n n x| ^ p * ‖x‖ ^ (α * d)) ∂volume ≤
      ∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient u x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume + err n := by
    intro n
    have hcc := corollary4_euclidean_punctured_cc1 hΩ₀ h0_not hp hd hβ h1 h2 h3
      hφ hφ_pos hode (hun_cc1 n)
    have hint_lhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        ‖gradient (u_n n) x‖ ^ p * ‖x‖ ^ (α * d)) Ω₀ volume := by
      have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
        (F := fun x : EuclideanSpace ℝ (Fin N) ↦ ‖gradient (u_n n) x‖ ^ p * ‖x‖ ^ (α * d))
        (hun_cc1 n)
        (fun x hx ↦ ((((isCc1On_euclidean_iff Ω₀ (u_n n)).1 (hun_cc1 n)).1.continuous_gradient
          one_ne_zero).continuousAt.norm.rpow_const (Or.inr hp0.le)).mul
          (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx.2))))
        (fun x hx ↦ by
          have hev : u_n n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
            ((isClosed_tsupport (u_n n)).isOpen_compl.mem_nhds hx) fun y hy ↦
            image_eq_zero_of_notMem_tsupport hy
          have h0g : gradient (u_n n) x = 0 := by
            rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
          simp [h0g, Real.zero_rpow hp0.ne'])
      rwa [riemannianVolume_euclideanSpace] at h
    have hint_hardy : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        |u_n n x| ^ p / ‖x‖ ^ (p - α * d)) Ω₀ volume := by
      have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
        (F := fun x : EuclideanSpace ℝ (Fin N) ↦ |u_n n x| ^ p / ‖x‖ ^ (p - α * d)) (hun_cc1 n)
        (fun x hx ↦ ((hun_cc1 n).continuous.abs.continuousAt.rpow_const (Or.inr hp0.le)).div
          (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx.2)))
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx.2) _).ne')
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne'])
      rwa [riemannianVolume_euclideanSpace] at h
    have hnn_lhs : 0 ≤ᵐ[volume.restrict Ω₀] fun x ↦ ‖gradient (u_n n) x‖ ^ p * ‖x‖ ^ (α * d) :=
      (ae_restrict_iff' hΩ₀.measurableSet).2 (Eventually.of_forall fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (norm_nonneg x) _))
    have hnn_hardy : 0 ≤ᵐ[volume.restrict Ω₀] fun x ↦ |u_n n x| ^ p / ‖x‖ ^ (p - α * d) :=
      (ae_restrict_iff' hΩ₀.measurableSet).2 (Eventually.of_forall fun x _ ↦
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg x) _))
    have hnn_rem : 0 ≤ᵐ[volume.restrict Ω₀] fun x ↦ V x * |u_n n x| ^ p * ‖x‖ ^ (α * d) :=
      (ae_restrict_iff' hΩ₀.measurableSet).2 (Eventually.of_forall fun x hx ↦
        mul_nonneg (mul_nonneg (hV_nonneg x hx) (Real.rpow_nonneg (abs_nonneg _) p))
          (Real.rpow_nonneg (norm_nonneg x) _))
    have hlint_cc :
        ENNReal.ofReal ((|d * (p - 1 + β)| / p) ^ p) *
            ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ p / ‖x‖ ^ (p - α * d)) ∂volume +
          ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u_n n x| ^ p * ‖x‖ ^ (α * d)) ∂volume ≤
        ∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient (u_n n) x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_hardy hnn_hardy,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_rem n) hnn_rem,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hp0.le) p),
        ← ENNReal.ofReal_add
          (mul_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hp0.le) p)
            (setIntegral_nonneg hΩ₀.measurableSet fun x _ ↦
              div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg x) _)))
          (setIntegral_nonneg hΩ₀.measurableSet fun x hx ↦
            mul_nonneg (mul_nonneg (hV_nonneg x hx) (Real.rpow_nonneg (abs_nonneg _) p))
              (Real.rpow_nonneg (norm_nonneg x) _))]
      exact ENNReal.ofReal_le_ofReal hcc
    refine hlint_cc.trans ?_
    set B : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 (2 * ε n)
    have hsplit : ∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient (u_n n) x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume =
        ∫⁻ x in Ω₀ ∩ Bᶜ, ENNReal.ofReal (‖gradient (u_n n) x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume +
        ∫⁻ x in Ω₀ ∩ B, ENNReal.ofReal (‖gradient (u_n n) x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume := by
      rw [← lintegral_union (hΩ₀.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
          (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_left),
        union_comm, inter_union_compl]
    rw [hsplit]
    refine add_le_add ?_ ?_
    · have hout : ∀ x ∈ Ω₀ ∩ Bᶜ, gradient (u_n n) x = gradient u x := by
        intro x hx
        have hopen : IsOpen Bᶜ := Metric.isClosed_closedBall.isOpen_compl
        have hev : u_n n =ᶠ[𝓝 x] u := Filter.eventually_of_mem (hopen.mem_nhds hx.2) fun y hy ↦ by
          have hgt : 2 * ε n < ‖y‖ := by
            simpa only [B, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hy
          have hnot : (ε n)⁻¹ • y ∉ Function.support f := by
            rw [f.support_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (hε_pos n)), not_lt]
            exact le_of_lt ((lt_inv_mul_iff₀ (hε_pos n)).mpr (by simpa only [mul_comm] using hgt))
          simp only [u_n, η, Function.notMem_support.mp hnot, sub_zero, one_mul]
        rw [gradient, gradient, hev.fderiv_eq]
      rw [setLIntegral_congr_fun (hΩ₀.measurableSet.inter
        Metric.isClosed_closedBall.isOpen_compl.measurableSet) fun x hx ↦ by rw [hout x hx]]
      exact lintegral_mono_set inter_subset_left
    · have hpt_B : ∀ x ∈ Ω₀ ∩ B,
          ENNReal.ofReal (‖gradient (u_n n) x‖ ^ p * ‖x‖ ^ (α * d)) ≤
            ENNReal.ofReal (C_grad ^ p * C_wt * (ε n) ^ (α * d - p)) := by
        intro x hx
        by_cases hlt : ‖x‖ < ε n
        · have hev : u_n n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
            (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])) fun y hy ↦ by
              have hmem : (ε n)⁻¹ • y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
                rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
                  abs_of_pos (inv_pos.mpr (hε_pos n))]
                rw [Metric.mem_ball, dist_zero_right] at hy
                exact le_of_lt ((inv_mul_lt_iff₀ (hε_pos n)).mpr (by simpa only [mul_one] using hy))
              simp only [u_n, η, f.one_of_mem_closedBall hmem, sub_self, zero_mul]
          have h0g : gradient (u_n n) x = 0 := by
            rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
          rw [h0g, norm_zero, Real.zero_rpow hp0.ne', zero_mul, ENNReal.ofReal_zero]
          exact zero_le
        · push Not at hlt
          have hle2 : ‖x‖ ≤ 2 * ε n := by
            simpa only [B, Metric.mem_closedBall, dist_zero_right] using hx.2
          have hε_le1 : ε n ≤ 1 := by
            simp only [ε]
            exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          have h1_le_inv : 1 ≤ (ε n)⁻¹ := (one_le_inv₀ (hε_pos n)).mpr hε_le1
          have hgrad_η : ‖gradient (η n) x‖ ≤ Mf * (ε n)⁻¹ := by
            have hfd_f := hf_cd.differentiable one_ne_zero ((ε n)⁻¹ • x)
            have hfd_η : HasFDerivAt (η n)
                (-(fderiv ℝ f ((ε n)⁻¹ • x)).comp
                  ((ε n)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) x := by
              have h1 := (hfd_f.hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul (ε n)⁻¹)
              have hsub := (hasFDerivAt_const (1 : ℝ) x).sub h1
              rw [zero_sub] at hsub
              exact hsub
            have hgrad_eq : gradient (η n) x = -((ε n)⁻¹ • gradient f ((ε n)⁻¹ • x)) := by
              rw [gradient, hfd_η.fderiv]
              apply ext_inner_right ℝ; intro v
              rw [InnerProductSpace.toDual_symm_apply]
              simp only [neg_apply, ContinuousLinearMap.comp_apply,
                smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, inner_neg_left,
                real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply]
            rw [hgrad_eq, norm_neg, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (hε_pos n)), mul_comm]
            exact mul_le_mul_of_nonneg_right (hMf _) (inv_nonneg.mpr (hε_pos n).le)
          have hgrad_un : gradient (u_n n) x = η n x • gradient u x + u x • gradient (η n) x := by
            have h1 := ((hη_cd n).differentiable one_ne_zero x).hasFDerivAt.mul
              (hu_cd.differentiable one_ne_zero x).hasFDerivAt
            rw [gradient, show u_n n = η n * u from rfl, h1.fderiv]
            apply ext_inner_right ℝ; intro v
            rw [InnerProductSpace.toDual_symm_apply]
            simp only [add_apply, smul_apply, smul_eq_mul,
              inner_add_left, real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply]
          have hη_le1 : |η n x| ≤ 1 := by
            rw [abs_le]
            exact ⟨by simp only [η]; linarith [f.le_one (x := (ε n)⁻¹ • x)],
              by simp only [η]; linarith [f.nonneg (x := (ε n)⁻¹ • x)]⟩
          have hgn_le : ‖gradient (u_n n) x‖ ≤ C_grad * (ε n)⁻¹ := by
            rw [hgrad_un]
            calc ‖η n x • gradient u x + u x • gradient (η n) x‖
                ≤ ‖η n x • gradient u x‖ + ‖u x • gradient (η n) x‖ := norm_add_le _ _
              _ = |η n x| * ‖gradient u x‖ + |u x| * ‖gradient (η n) x‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ 1 * Mg + Mu * (Mf * (ε n)⁻¹) := add_le_add
                  (mul_le_mul hη_le1 (hMg x) (norm_nonneg _) zero_le_one)
                  (mul_le_mul (hMu x) hgrad_η (norm_nonneg _) hMu_nonneg)
              _ ≤ Mg * (ε n)⁻¹ + Mu * (Mf * (ε n)⁻¹) := by nlinarith
              _ = C_grad * (ε n)⁻¹ := by simp only [C_grad]; ring
          have hwt_le : ‖x‖ ^ (α * d) ≤ C_wt * (ε n) ^ (α * d) := by
            by_cases had : 0 ≤ α * d
            · calc ‖x‖ ^ (α * d) ≤ (2 * ε n) ^ (α * d) :=
                    Real.rpow_le_rpow (norm_nonneg x) hle2 had
                _ = (2 : ℝ) ^ (α * d) * (ε n) ^ (α * d) := Real.mul_rpow two_pos.le (hε_pos n).le
                _ ≤ C_wt * (ε n) ^ (α * d) := mul_le_mul_of_nonneg_right (le_max_right _ _)
                    (Real.rpow_nonneg (hε_pos n).le _)
            · push Not at had
              calc ‖x‖ ^ (α * d) ≤ (ε n) ^ (α * d) :=
                    Real.rpow_le_rpow_of_nonpos (hε_pos n) hlt had.le
                _ = 1 * (ε n) ^ (α * d) := (one_mul _).symm
                _ ≤ C_wt * (ε n) ^ (α * d) := mul_le_mul_of_nonneg_right (le_max_left _ _)
                    (Real.rpow_nonneg (hε_pos n).le _)
          refine ENNReal.ofReal_le_ofReal ?_
          have hp_le : ‖gradient (u_n n) x‖ ^ p ≤ C_grad ^ p * (ε n) ^ (-p) := by
            calc ‖gradient (u_n n) x‖ ^ p ≤ (C_grad * (ε n)⁻¹) ^ p :=
                  Real.rpow_le_rpow (norm_nonneg _) hgn_le hp0.le
              _ = C_grad ^ p * ((ε n)⁻¹) ^ p :=
                  Real.mul_rpow hC_grad_nonneg (inv_nonneg.mpr (hε_pos n).le)
              _ = C_grad ^ p * (ε n) ^ (-p) := by
                  rw [Real.inv_rpow (hε_pos n).le, ← Real.rpow_neg (hε_pos n).le]
          calc ‖gradient (u_n n) x‖ ^ p * ‖x‖ ^ (α * d)
              ≤ (C_grad ^ p * (ε n) ^ (-p)) * (C_wt * (ε n) ^ (α * d)) :=
                mul_le_mul hp_le hwt_le (Real.rpow_nonneg (norm_nonneg x) _)
                  (mul_nonneg (Real.rpow_nonneg hC_grad_nonneg p)
                    (Real.rpow_nonneg (hε_pos n).le _))
            _ = C_grad ^ p * C_wt * ((ε n) ^ (α * d) * (ε n) ^ (-p)) := by ring
            _ = C_grad ^ p * C_wt * (ε n) ^ (α * d - p) := by
                rw [← Real.rpow_add (hε_pos n), sub_eq_add_neg]
      calc ∫⁻ x in Ω₀ ∩ B, ENNReal.ofReal (‖gradient (u_n n) x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume
          ≤ ∫⁻ _ in Ω₀ ∩ B, ENNReal.ofReal (C_grad ^ p * C_wt * (ε n) ^ (α * d - p)) ∂volume :=
            setLIntegral_mono' (hΩ₀.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
              hpt_B
        _ = ENNReal.ofReal (C_grad ^ p * C_wt * (ε n) ^ (α * d - p)) * volume (Ω₀ ∩ B) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (C_grad ^ p * C_wt * (ε n) ^ (α * d - p)) * volume B :=
            mul_le_mul_of_nonneg_left (measure_mono inter_subset_right) zero_le
        _ = err n := by
            have hvolB : (volume : Measure (EuclideanSpace ℝ (Fin N))) B =
                ENNReal.ofReal ((2 * ε n) ^ N) *
                  volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
              rw [show B = Metric.closedBall 0 (2 * ε n) from rfl,
                Measure.addHaar_closedBall_eq_addHaar_ball,
                Measure.addHaar_ball (μ := volume) (0 : EuclideanSpace ℝ (Fin N))
                  (by positivity : 0 ≤ 2 * ε n), finrank_euclideanSpace_fin]
            rw [hvolB, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            simp only [err]
            congr 2
            rw [mul_pow, ← Real.rpow_natCast (ε n) N]
            calc C_grad ^ p * C_wt * (ε n) ^ (α * d - p) * (2 ^ N * (ε n) ^ (N : ℝ))
                = C_err * ((ε n) ^ (N : ℝ) * (ε n) ^ (α * d - p)) := by simp only [C_err]; ring
              _ = C_err * (ε n) ^ ((N : ℝ) + α * d - p) := by
                  rw [← Real.rpow_add (hε_pos n)]; congr 2; ring
  have hfatou1 : ∫⁻ x in Ω₀, ENNReal.ofReal (|u x| ^ p / ‖x‖ ^ (p - α * d)) ∂volume ≤
      liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ p / ‖x‖ ^ (p - α * d)) ∂volume)
        atTop := by
    have hmeas : ∀ n, AEMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (|u_n n x| ^ p / ‖x‖ ^ (p - α * d))) (volume.restrict Ω₀) := fun n ↦
      ((((hun_cc1 n).continuous.abs.measurable.pow_const p).div
        (continuous_norm.measurable.pow_const _)).aemeasurable).ennreal_ofReal
    refine le_trans ?_ (MeasureTheory.lintegral_liminf_le' hmeas)
    refine setLIntegral_mono_ae' hΩ₀.measurableSet (Eventually.of_forall fun x hx ↦ ?_)
    have ht : Tendsto (fun n ↦ ENNReal.ofReal (|u_n n x| ^ p / ‖x‖ ^ (p - α * d))) atTop
        (𝓝 (ENNReal.ofReal (|u x| ^ p / ‖x‖ ^ (p - α * d)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
          (continuous_abs.continuousAt.tendsto.comp (hu_pt x hx)))).div_const _)
    exact le_of_eq ht.liminf_eq.symm
  have hfatou2 : ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u x| ^ p * ‖x‖ ^ (α * d)) ∂volume ≤
      liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u_n n x| ^ p * ‖x‖ ^ (α * d)) ∂volume)
        atTop := by
    have hmeas : ∀ n, AEMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (V x * |u_n n x| ^ p * ‖x‖ ^ (α * d))) (volume.restrict Ω₀) := fun n ↦
      (hint_rem n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    refine le_trans ?_ (MeasureTheory.lintegral_liminf_le' hmeas)
    refine setLIntegral_mono_ae' hΩ₀.measurableSet (Eventually.of_forall fun x hx ↦ ?_)
    have ht : Tendsto (fun n ↦ ENNReal.ofReal (V x * |u_n n x| ^ p * ‖x‖ ^ (α * d))) atTop
        (𝓝 (ENNReal.ofReal (V x * |u x| ^ p * ‖x‖ ^ (α * d)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
          (continuous_abs.continuousAt.tendsto.comp (hu_pt x hx))).const_mul (V x)).mul_const _)
    exact le_of_eq ht.liminf_eq.symm
  have hRHS_tend : Tendsto (fun n ↦
      ∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient u x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume + err n) atTop
      (𝓝 (∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient u x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume)) := by
    simpa only [add_zero] using tendsto_const_nhds.add herr_tend
  have hfinal :
      ENNReal.ofReal ((|d * (p - 1 + β)| / p) ^ p) *
          ∫⁻ x in Ω₀, ENNReal.ofReal (|u x| ^ p / ‖x‖ ^ (p - α * d)) ∂volume +
        ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u x| ^ p * ‖x‖ ^ (α * d)) ∂volume ≤
      ∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient u x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume := by
    calc ENNReal.ofReal ((|d * (p - 1 + β)| / p) ^ p) *
            ∫⁻ x in Ω₀, ENNReal.ofReal (|u x| ^ p / ‖x‖ ^ (p - α * d)) ∂volume +
          ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u x| ^ p * ‖x‖ ^ (α * d)) ∂volume
        ≤ ENNReal.ofReal ((|d * (p - 1 + β)| / p) ^ p) *
            liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ p / ‖x‖ ^ (p - α * d)) ∂volume)
              atTop +
          liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u_n n x| ^ p * ‖x‖ ^ (α * d)) ∂volume)
            atTop := add_le_add (mul_le_mul_of_nonneg_left hfatou1 zero_le) hfatou2
      _ = liminf (fun n ↦ ENNReal.ofReal ((|d * (p - 1 + β)| / p) ^ p) *
            ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ p / ‖x‖ ^ (p - α * d)) ∂volume) atTop +
          liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u_n n x| ^ p * ‖x‖ ^ (α * d)) ∂volume)
            atTop := by rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
      _ ≤ liminf (fun n ↦ ENNReal.ofReal ((|d * (p - 1 + β)| / p) ^ p) *
              ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ p / ‖x‖ ^ (p - α * d)) ∂volume +
            ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u_n n x| ^ p * ‖x‖ ^ (α * d)) ∂volume) atTop :=
          ENNReal.le_liminf_add _ _
      _ ≤ liminf (fun n ↦
            ∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient u x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume + err n)
            atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hstep)
      _ = ∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient u x‖ ^ p * ‖x‖ ^ (α * d)) ∂volume :=
          hRHS_tend.liminf_eq
  simpa only [hdiff_ae] using hfinal

end Corollary4

end Papers.arxiv_2308_10303
