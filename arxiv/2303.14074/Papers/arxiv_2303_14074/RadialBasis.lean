module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Random sampling and unisolvent interpolation by almost everywhere analytic
   functions", arXiv:2303.14074, https://arxiv.org/abs/2303.14074. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14074.UnivariateTPS

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Probability.ProductMeasure

/-!
# Almost Sure Unisolvency for Radial Basis Function Interpolation

This module formalizes Corollary 0.1, Remark 0.3, and Remark 0.4 of Dell'Accio, Sommariva, and
Vianello (`arXiv:2303.14074`, lines 208–257), establishing almost sure unisolvency for random
sampling interpolation with radial basis functions (RBFs) without polynomial augmentation:

1. **Corollary 0.1 for all five classical RBF families**:
   * Gaussians $\phi(r) = e^{-r^2}$ (`ae_isUnit_vandermondeLike_gaussian`, $d \ge 0$).
   * Multiquadrics $\phi(r) = (1 + r^2)^{1/2}$ (`ae_isUnit_vandermondeLike_multiquadric`,
     $d \ge 0$).
   * Inverse multiquadrics $\phi(r) = (1 + r^2)^{-1/2}$
     (`ae_isUnit_vandermondeLike_inverseMultiquadric`, $d \ge 0$).
   * Radial powers $\phi(r) = r^k$ with $k \ge 1$ odd (`ae_isUnit_vandermondeLike_radialPower`,
     $d \ge 2$).
   * Thin-plate splines $\phi(r) = r^k \log r$ with $k \ge 2$ even
     (`ae_isUnit_vandermondeLike_thinPlateSpline`, $d \ge 1$).
2. **Remark 0.3 (`exists_linearDependent_radialPower_oneDim`)**:
   in dimension $d = 1$, for odd $k \ge 1$ and $m > k + 1$, radial powers are linearly dependent on
   every connected component of $\Omega \setminus \{\xi_0, \dots, \xi_{m-1}\}$, because on each
   component they restrict to polynomials of degree $\le k$.
3. **Remark 0.4 (`ae_isUnit_vandermondeLike_rbf_twoSample`,
   `ae_isUnit_vandermondeLike_tps_twoSample`, `ae_isUnit_vandermondeLike_rp_twoSample`)**:
   drawing centers $\Xi_0, \dots, \Xi_{m-1}$ independently at random on $\Omega$ with respect to
   any probability density produces almost surely pairwise distinct centers and an almost surely
   nonsingular interpolation matrix $[\phi(\|X_i - \Xi_j\|_2)]_{i,j < m}$ without polynomial
   augmentation.
4. **Intended-domain non-vacuity witness (`rbf_unisolvency_nonvacuity_witness`)**:
   instantiates Corollary 0.1 concretely on the open disk $\Omega = B(0, 2) \subset \mathbb{R}^2$
   with $m = 3$ distinct centers for both thin-plate splines and radial powers.

## Main declarations

* `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_gaussian`,
  `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_multiquadric`,
  `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_inverseMultiquadric`,
  `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_radialPower`,
  `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_thinPlateSpline`: Corollary 0.1 for all
  five RBF families.
* `Papers.arxiv_2303_14074.exists_linearDependent_radialPower_oneDim`: Remark 0.3 obstruction to
  univariate radial-power unisolvency for $m > k + 1$.
* `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_rbf_twoSample`,
  `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_tps_twoSample`,
  `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_rp_twoSample`: Remark 0.4 two-sample
  random center and random node unisolvency.
* `Papers.arxiv_2303_14074.rbf_unisolvency_nonvacuity_witness`: concrete non-vacuity witness.

## Source correspondence

`mainAML.tex` (`arXiv:2303.14074`):
* Lines 208–236 (Corollary 0.1 and proof): `ae_isUnit_vandermondeLike_gaussian`,
  `ae_isUnit_vandermondeLike_multiquadric`, `ae_isUnit_vandermondeLike_inverseMultiquadric`,
  `ae_isUnit_vandermondeLike_radialPower`, `ae_isUnit_vandermondeLike_thinPlateSpline`.
* Lines 239–243 (Remark 0.3): `exists_linearDependent_radialPower_oneDim`.
* Lines 245–257 (Remark 0.4): `ae_isUnit_vandermondeLike_rbf_twoSample`,
  `ae_isUnit_vandermondeLike_tps_twoSample`, `ae_isUnit_vandermondeLike_rp_twoSample`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology Matrix Filter ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2303_14074

/-! ### 1. Corollary 0.1 for Gaussians, Multiquadrics, IMQ, RP, and TPS -/

/-- **Corollary 0.1 (Gaussian RBFs)**: for any $d \ge 0$, $m \ge 1$, open connected
$\Omega \subseteq \mathbb{R}^d$, pairwise distinct centers $\xi_0, \dots, \xi_{m-1} \in \Omega$, and
i.i.d. random sequence $X_i$ on $\Omega$ with density $\sigma$, the Gaussian RBF matrix
$[\exp(-\|X_i - \xi_j\|_2^2)]_{i,j < m}$ is almost surely nonsingular. -/
theorem ae_isUnit_vandermondeLike_gaussian {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hξ : Function.Injective ξ) (hξΩ : ∀ j : Fin m, ξ j ∈ Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀,
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.gaussianKernel 1 x (ξ j))
        (fun i : Fin m ↦ X i.1 ω)) := by
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x ↦ if hj : j < m then RadialBasis.gaussianKernel 1 x (ξ ⟨j, hj⟩) else 0
  have hf_meas : ∀ j : ℕ, Measurable (f j) := by
    intro j
    dsimp [f]
    split_ifs with hj
    · exact (continuousOn_univ.mp
        (analyticOnNhd_gaussianKernel (ξ ⟨j, hj⟩)).continuousOn).measurable
    · exact measurable_const
  have hf_an : ∀ j : Fin m, AnalyticOnNhd ℝ (f j.1) Ω := fun j ↦ by
    have heq : f j.1 = fun x ↦ RadialBasis.gaussianKernel 1 x (ξ j) := by
      ext x; simp [f, j.2]
    rw [heq]
    exact (analyticOnNhd_gaussianKernel (ξ j)).mono (Set.subset_univ Ω)
  have hU_posdef :
      (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) ξ).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun c hc ↦ ?_⟩
    · ext i j
      simp [f, Matrix.conjTranspose_apply, RadialBasis.gaussianKernel_symm]
    · cases m with
      | zero => omega
      | succ N =>
        have hcpd :=
          (Matrix.isStrictlyCPD_iff.mp
            (RadialBasis.isStrictlyCPD_bot_gaussianKernel
              (V := EuclideanSpace ℝ (Fin d)) zero_lt_one)).2
            N ξ hξ c hc (by simp)
        have hquad :
            star c ⬝ᵥ ((vandermondeLikeMatrix (fun j : Fin (N + 1) ↦ f j.1) ξ) *ᵥ c) =
              ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
                c i * c j * RadialBasis.gaussianKernel 1 (ξ i) (ξ j) := by
          simp only [f, dotProduct, star_trivial, Matrix.mulVec, vandermondeLikeMatrix_apply,
            Finset.mul_sum, Fin.is_lt, dite_true]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rwa [hquad]
  have hlin : LinearIndependent ℝ (fun j : Fin m ↦ fun x : Ω ↦ f j.1 x.1) :=
    linearIndependent_of_isUnit_vandermondeLike_centers hξΩ hU_posdef.isUnit
  have hind_an : IsAEAnalyticIndependent Ω f m :=
    isAEAnalyticIndependent_of_analyticOnNhd hΩ_open hΩ_conn hf_an hlin
  filter_upwards [ae_isUnit_vandermondeLike hΩ_open hf_meas hm hind_an hX_meas hindep hlaw]
    with ω hω
  have hmat :
      vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.gaussianKernel 1 x (ξ j))
        (fun i : Fin m ↦ X i.1 ω) =
      vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω) := by
    ext i j; simp [f, vandermondeLikeMatrix_apply]
  rw [hmat]; exact hω.2

/-- **Corollary 0.1 (Multiquadric RBFs)**: for any $d \ge 0$, $m \ge 1$, open connected
$\Omega \subseteq \mathbb{R}^d$, pairwise distinct centers $\xi_0, \dots, \xi_{m-1} \in \Omega$, and
i.i.d. random sequence $X_i$ on $\Omega$ with density $\sigma$, the multiquadric matrix
$[(1 + \|X_i - \xi_j\|_2^2)^{1/2}]_{i,j < m}$ is almost surely nonsingular. -/
theorem ae_isUnit_vandermondeLike_multiquadric {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hξ : Function.Injective ξ) (hξΩ : ∀ j : Fin m, ξ j ∈ Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀,
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.unnormalizedMultiquadric 1 1 ‖x - ξ j‖)
        (fun i : Fin m ↦ X i.1 ω)) := by
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x ↦ if hj : j < m then RadialBasis.unnormalizedMultiquadric 1 1 ‖x - ξ ⟨j, hj⟩‖ else 0
  have hf_meas : ∀ j : ℕ, Measurable (f j) := by
    intro j
    dsimp [f]
    split_ifs with hj
    · exact (continuousOn_univ.mp
        (analyticOnNhd_unnormalizedMultiquadric (ξ ⟨j, hj⟩)).continuousOn).measurable
    · exact measurable_const
  have hf_an : ∀ j : Fin m, AnalyticOnNhd ℝ (f j.1) Ω := fun j ↦ by
    have heq : f j.1 = fun x ↦ RadialBasis.unnormalizedMultiquadric 1 1 ‖x - ξ j‖ := by
      ext x; simp [f, j.2]
    rw [heq]
    exact (analyticOnNhd_unnormalizedMultiquadric (ξ j)).mono (Set.subset_univ Ω)
  have hU_unit : IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) ξ) := by
    have hmat : vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) ξ =
        vandermondeLikeMatrix
          (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
            RadialBasis.unnormalizedMultiquadric 1 1 ‖x - ξ j‖) ξ := by
      ext i j; simp [f, vandermondeLikeMatrix_apply]
    rw [hmat]
    exact isUnit_vandermondeLike_unnormalizedMultiquadric hm hξ
  have hlin : LinearIndependent ℝ (fun j : Fin m ↦ fun x : Ω ↦ f j.1 x.1) :=
    linearIndependent_of_isUnit_vandermondeLike_centers hξΩ hU_unit
  have hind_an : IsAEAnalyticIndependent Ω f m :=
    isAEAnalyticIndependent_of_analyticOnNhd hΩ_open hΩ_conn hf_an hlin
  filter_upwards [ae_isUnit_vandermondeLike hΩ_open hf_meas hm hind_an hX_meas hindep hlaw]
    with ω hω
  have hmat :
      vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.unnormalizedMultiquadric 1 1 ‖x - ξ j‖)
        (fun i : Fin m ↦ X i.1 ω) =
      vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω) := by
    ext i j; simp [f, vandermondeLikeMatrix_apply]
  rw [hmat]; exact hω.2

/-- **Corollary 0.1 (Inverse Multiquadric RBFs)**: for any $d \ge 0$, $m \ge 1$, open connected
$\Omega \subseteq \mathbb{R}^d$, pairwise distinct centers $\xi_0, \dots, \xi_{m-1} \in \Omega$, and
i.i.d. random sequence $X_i$ on $\Omega$ with density $\sigma$, the inverse multiquadric matrix
$[(1 + \|X_i - \xi_j\|_2^2)^{-1/2}]_{i,j < m}$ is almost surely nonsingular. -/
theorem ae_isUnit_vandermondeLike_inverseMultiquadric {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hξ : Function.Injective ξ) (hξΩ : ∀ j : Fin m, ξ j ∈ Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀,
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.inverseMultiquadric 1 ‖x - ξ j‖)
        (fun i : Fin m ↦ X i.1 ω)) := by
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x ↦ if hj : j < m then RadialBasis.inverseMultiquadric 1 ‖x - ξ ⟨j, hj⟩‖ else 0
  have hf_meas : ∀ j : ℕ, Measurable (f j) := by
    intro j
    dsimp [f]
    split_ifs with hj
    · exact (continuousOn_univ.mp
        (analyticOnNhd_inverseMultiquadric (ξ ⟨j, hj⟩)).continuousOn).measurable
    · exact measurable_const
  have hf_an : ∀ j : Fin m, AnalyticOnNhd ℝ (f j.1) Ω := fun j ↦ by
    have heq : f j.1 = fun x ↦ RadialBasis.inverseMultiquadric 1 ‖x - ξ j‖ := by
      ext x; simp [f, j.2]
    rw [heq]
    exact (analyticOnNhd_inverseMultiquadric (ξ j)).mono (Set.subset_univ Ω)
  have hU_unit : IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) ξ) := by
    have hmat : vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) ξ =
        vandermondeLikeMatrix
          (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
            RadialBasis.inverseMultiquadric 1 ‖x - ξ j‖) ξ := by
      ext i j; simp [f, vandermondeLikeMatrix_apply]
    rw [hmat]
    exact (posDef_vandermondeLike_inverseMultiquadric hξ).isUnit
  have hlin : LinearIndependent ℝ (fun j : Fin m ↦ fun x : Ω ↦ f j.1 x.1) :=
    linearIndependent_of_isUnit_vandermondeLike_centers hξΩ hU_unit
  have hind_an : IsAEAnalyticIndependent Ω f m :=
    isAEAnalyticIndependent_of_analyticOnNhd hΩ_open hΩ_conn hf_an hlin
  filter_upwards [ae_isUnit_vandermondeLike hΩ_open hf_meas hm hind_an hX_meas hindep hlaw]
    with ω hω
  have hmat :
      vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.inverseMultiquadric 1 ‖x - ξ j‖)
        (fun i : Fin m ↦ X i.1 ω) =
      vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω) := by
    ext i j; simp [f, vandermondeLikeMatrix_apply]
  rw [hmat]; exact hω.2

private lemma continuous_polyharmonicKernel {d : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.polyharmonicKernel k x ξ) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.polyharmonicKernel k x ξ) =
      (RadialBasis.polyharmonicProfile k) ∘ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - ξ‖) := by
    ext x; simp [RadialBasis.polyharmonicKernel_def]
  rw [heq]
  exact (RadialBasis.continuous_polyharmonicProfile hk).comp
    (continuous_norm.comp (continuous_id.sub continuous_const))

private lemma iUnion_singleton_eq_image {α β : Type*} [Fintype α] [DecidableEq β] (ξ : α → β) :
    (⋃ j : α, ({ξ j} : Set β)) = (Finset.univ.image ξ : Set β) := by
  ext x
  simp

private theorem isAEAnalyticIndependent_polyharmonic_of_two_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {k : ℕ} (hk : 1 ≤ k) {m : ℕ}
    {ξ : Fin m → EuclideanSpace ℝ (Fin d)} (hξ : Function.Injective ξ)
    (hξΩ : ∀ j : Fin m, ξ j ∈ Ω) :
    IsAEAnalyticIndependent Ω
      (fun j x ↦ if hj : j < m then RadialBasis.polyharmonicKernel k x (ξ ⟨j, hj⟩) else 0) m := by
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x ↦ if hj : j < m then RadialBasis.polyharmonicKernel k x (ξ ⟨j, hj⟩) else 0
  let I : Fin m → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ {ξ j}
  have hI_union : (⋃ j : Fin m, I j) = (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin d))) :=
    iUnion_singleton_eq_image ξ
  have hconn_punct :
      IsConnected (Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isConnected_sdiff_finset_of_two_le hd hΩ_open hΩ_conn (Finset.univ.image ξ)
  have hlin_punct :
      LinearIndependent ℝ
        (fun j : Fin m ↦
          fun x : (Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin d))) : Set _) ↦
            f j.1 x.1) :=
    linearIndependent_of_not_analyticAt_center (by omega : 1 ≤ d) hΩ_open hξ hξΩ
      (f := f)
      (fun j ↦ by
        have heq : f j.1 = fun x ↦ RadialBasis.polyharmonicKernel k x (ξ j) := by
          ext x; simp [f, j.2]
        rw [heq]; exact continuous_polyharmonicKernel k hk (ξ j))
      (fun j x hx ↦ by
        have heq : f j.1 = fun z ↦ RadialBasis.polyharmonicKernel k z (ξ j) := by
          ext z; simp [f, j.2]
        rw [heq]; exact analyticAt_polyharmonicKernel_of_ne k hx)
      (fun j ↦ by
        have heq : f j.1 = fun z ↦ RadialBasis.polyharmonicKernel k z (ξ j) := by
          ext z; simp [f, j.2]
        rw [heq]; exact not_analyticAt_polyharmonicKernel_self (by omega : 1 ≤ d) hk (ξ j))
  have : NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have : NeZero d := ⟨by omega⟩
    infer_instance
  refine ⟨I, fun j ↦ Set.singleton_subset_iff.mpr (hξΩ j),
    fun j ↦ hΩ_open.sdiff isClosed_singleton,
    fun j ↦ MeasureTheory.measure_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ξ j),
    fun j x hx ↦ ?_, fun u hu ↦ ?_⟩
  · have hxne : x ≠ ξ j := by simpa [I] using hx.2
    dsimp only [f]
    simp only [j.2, dite_true]
    exact analyticAt_polyharmonicKernel_of_ne k hxne
  · have hu' : u ∈ Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin d))) := by
      rwa [← hI_union]
    have hcomp_eq :
        connectedComponentIn (Ω \ ⋃ j : Fin m, I j) u =
          (Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [hI_union]
      exact hconn_punct.isPreconnected.connectedComponentIn hu'
    rw [Fintype.linearIndependent_iff] at hlin_punct ⊢
    intro c hc
    refine hlin_punct c ?_
    ext ⟨x, hx⟩
    have hxC : x ∈ connectedComponentIn (Ω \ ⋃ j : Fin m, I j) u := by rwa [hcomp_eq]
    have h0 := congrFun hc ⟨x, hxC⟩
    simpa [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0

private theorem isAEAnalyticIndependent_thinPlateSpline {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) {m : ℕ}
    {ξ : Fin m → EuclideanSpace ℝ (Fin d)} (hξ : Function.Injective ξ)
    (hξΩ : ∀ j : Fin m, ξ j ∈ Ω) :
    IsAEAnalyticIndependent Ω
      (fun j x ↦ if hj : j < m then RadialBasis.polyharmonicKernel k x (ξ ⟨j, hj⟩) else 0) m := by
  rcases lt_or_ge d 2 with hd1 | hd2
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun j x ↦ if hj : j < m then RadialBasis.polyharmonicKernel k x (ξ ⟨j, hj⟩) else 0
    let I : Fin m → Set (EuclideanSpace ℝ (Fin 1)) := fun j ↦ {ξ j}
    have hI_union : (⋃ j : Fin m, I j) = (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin 1))) :=
      iUnion_singleton_eq_image ξ
    refine ⟨I, fun j ↦ Set.singleton_subset_iff.mpr (hξΩ j),
      fun j ↦ hΩ_open.sdiff isClosed_singleton,
      fun j ↦ MeasureTheory.measure_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
        (ξ j),
      fun j x hx ↦ ?_, fun u hu ↦ ?_⟩
    · have hxne : x ≠ ξ j := by simpa [I] using hx.2
      dsimp only [f]
      simp only [j.2, dite_true]
      exact analyticAt_polyharmonicKernel_of_ne k hxne
    · have hu' : u ∈ Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin 1))) := by
        rwa [← hI_union]
      have hlin1 := linearIndependent_polyharmonicKernel_oneDim_component hΩ_open hΩ_conn hξ hξΩ
        hk_even hk hu'
      rw [Fintype.linearIndependent_iff] at hlin1 ⊢
      intro c hc
      refine hlin1 c ?_
      ext ⟨x, hx⟩
      have hxC : x ∈ connectedComponentIn (Ω \ ⋃ j : Fin m, I j) u := by rwa [hI_union]
      have h0 := congrFun hc ⟨x, hxC⟩
      simpa [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  · exact isAEAnalyticIndependent_polyharmonic_of_two_le hd2 hΩ_open hΩ_conn (by omega : 1 ≤ k)
      hξ hξΩ

/-- **Corollary 0.1 (Radial Power RBFs, $d \ge 2$)**: for $d \ge 2$, odd $k \ge 1$, $m \ge 1$,
open connected $\Omega \subseteq \mathbb{R}^d$, pairwise distinct centers
$\xi_0, \dots, \xi_{m-1} \in \Omega$, and i.i.d. random sequence $X_i$ on $\Omega$ with density
$\sigma$, the radial power matrix $[\|X_i - \xi_j\|_2^k]_{i,j < m}$ is almost surely nonsingular. -/
theorem ae_isUnit_vandermondeLike_radialPower {d : ℕ} (hd : 2 ≤ d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {k : ℕ} (_hk_odd : Odd k) (hk : 1 ≤ k)
    {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hξ : Function.Injective ξ) (hξΩ : ∀ j : Fin m, ξ j ∈ Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀,
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.polyharmonicKernel k x (ξ j))
        (fun i : Fin m ↦ X i.1 ω)) := by
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x ↦ if hj : j < m then RadialBasis.polyharmonicKernel k x (ξ ⟨j, hj⟩) else 0
  have hf_meas : ∀ j : ℕ, Measurable (f j) := by
    intro j; dsimp [f]
    split_ifs with hj
    · exact (continuous_polyharmonicKernel k hk (ξ ⟨j, hj⟩)).measurable
    · exact measurable_const
  have hind_an := isAEAnalyticIndependent_polyharmonic_of_two_le hd hΩ_open hΩ_conn hk hξ hξΩ
  filter_upwards [ae_isUnit_vandermondeLike hΩ_open hf_meas hm hind_an hX_meas hindep hlaw]
    with ω hω
  have hmat :
      vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.polyharmonicKernel k x (ξ j))
        (fun i : Fin m ↦ X i.1 ω) =
      vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω) := by
    ext i j; simp [f, vandermondeLikeMatrix_apply]
  rw [hmat]; exact hω.2

/-- **Corollary 0.1 (Thin-Plate Spline RBFs, $d \ge 1$)**: for $d \ge 1$, even $k \ge 2$, $m \ge 1$,
open connected $\Omega \subseteq \mathbb{R}^d$, pairwise distinct centers
$\xi_0, \dots, \xi_{m-1} \in \Omega$, and i.i.d. random sequence $X_i$ on $\Omega$ with density
$\sigma$, the thin-plate spline matrix $[\|X_i - \xi_j\|_2^k \log \|X_i - \xi_j\|_2]_{i,j < m}$ is
almost surely nonsingular. -/
theorem ae_isUnit_vandermondeLike_thinPlateSpline {d : ℕ} (hd : 1 ≤ d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k)
    {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hξ : Function.Injective ξ) (hξΩ : ∀ j : Fin m, ξ j ∈ Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀,
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.polyharmonicKernel k x (ξ j))
        (fun i : Fin m ↦ X i.1 ω)) := by
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x ↦ if hj : j < m then RadialBasis.polyharmonicKernel k x (ξ ⟨j, hj⟩) else 0
  have hf_meas : ∀ j : ℕ, Measurable (f j) := by
    intro j; dsimp [f]
    split_ifs with hj
    · exact (continuous_polyharmonicKernel k (by omega : 1 ≤ k) (ξ ⟨j, hj⟩)).measurable
    · exact measurable_const
  have hind_an := isAEAnalyticIndependent_thinPlateSpline hd hΩ_open hΩ_conn hk_even hk hξ hξΩ
  filter_upwards [ae_isUnit_vandermondeLike hΩ_open hf_meas hm hind_an hX_meas hindep hlaw]
    with ω hω
  have hmat :
      vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.polyharmonicKernel k x (ξ j))
        (fun i : Fin m ↦ X i.1 ω) =
      vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω) := by
    ext i j; simp [f, vandermondeLikeMatrix_apply]
  rw [hmat]; exact hω.2

/-! ### 2. Remark 0.3: Univariate Radial Powers Fail Linear Independence for $m > k + 1$ -/

/-- **Remark 0.3 (Univariate radial power obstruction)**: in dimension $d = 1$, for any odd
$k \ge 1$, any $m > k + 1$, and any centers $\xi_0, \dots, \xi_{m-1}$, the radial power functions
$x \mapsto \|x - \xi_j\|_2^k = |x - \xi_j|^k$ are linearly dependent on every connected component
`connectedComponentIn (Ω \ {ξ_0, ..., ξ_{m-1}}) u` of the punctured domain, because on each
component they restrict to polynomials of degree $\le k$. -/
theorem exists_linearDependent_radialPower_oneDim
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} {k m : ℕ} (hk_odd : Odd k) (hm : k + 1 < m)
    {ξ : Fin m → EuclideanSpace ℝ (Fin 1)}
    {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin 1)))) :
    ¬ LinearIndependent ℝ
      (fun j : Fin m ↦
        fun x : connectedComponentIn
            (Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin 1)))) u ↦
          RadialBasis.polyharmonicKernel k x.1 (ξ j)) := by
  intro hlin
  let U : Set (EuclideanSpace ℝ (Fin 1)) :=
    Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin 1)))
  let C := connectedComponentIn U u
  have : ConnectedSpace C := Subtype.connectedSpace (isConnected_connectedComponentIn_iff.mpr hu)
  let V : Submodule ℝ (C → ℝ) :=
    Submodule.span ℝ (Set.range fun r : Fin (k + 1) ↦ fun x : C ↦ (x.1 0) ^ r.1)
  have hmem_V : ∀ j : Fin m,
      (fun x : C ↦ RadialBasis.polyharmonicKernel k x.1 (ξ j)) ∈ V := by
    intro j
    have hnot_mem : ∀ x : C, x.1 0 ≠ ξ j 0 := by
      intro x heq
      have hvec : x.1 = ξ j := by ext i; fin_cases i; exact heq
      have hxU : x.1 ∈ U := connectedComponentIn_subset U u x.2
      exact hxU.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hvec.symm⟩))
    have hconn_im : IsConnected ((fun x : C ↦ x.1 0) '' Set.univ) :=
      isConnected_univ.image _
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
          continuous_subtype_val).continuousOn
    have huC : u ∈ C := mem_connectedComponentIn hu
    have hsign : (∀ x : C, ξ j 0 < x.1 0) ∨ (∀ x : C, x.1 0 < ξ j 0) := by
      rcases lt_or_gt_of_ne (hnot_mem ⟨u, huC⟩) with hlt0 | hgt0
      · right
        intro x
        by_contra hle
        have hmem_icc : ξ j 0 ∈ Set.Icc (u 0) (x.1 0) := ⟨hlt0.le, not_lt.mp hle⟩
        obtain ⟨y, _, hy⟩ := hconn_im.isPreconnected.Icc_subset
          ⟨⟨u, huC⟩, Set.mem_univ _, rfl⟩ ⟨x, Set.mem_univ _, rfl⟩ hmem_icc
        exact hnot_mem y hy
      · left
        intro x
        by_contra hle
        have hmem_icc : ξ j 0 ∈ Set.Icc (x.1 0) (u 0) := ⟨not_lt.mp hle, hgt0.le⟩
        obtain ⟨y, _, hy⟩ := hconn_im.isPreconnected.Icc_subset
          ⟨x, Set.mem_univ _, rfl⟩ ⟨⟨u, huC⟩, Set.mem_univ _, rfl⟩ hmem_icc
        exact hnot_mem y hy
    have hpoly_mem : ∀ c₀ : ℝ, (fun x : C ↦ (x.1 0 - c₀) ^ k) ∈ V := by
      intro c₀
      have heq_sub :
          (fun x : C ↦ (x.1 0 - c₀) ^ k) =
            ∑ r ∈ Finset.range (k + 1), fun x : C ↦
              (x.1 0) ^ r * (-c₀) ^ (k - r) * (Nat.choose k r : ℝ) := by
        ext x
        rw [sub_eq_add_neg, add_pow, Finset.sum_apply]
      rw [heq_sub]
      refine Submodule.sum_mem V fun r hr ↦ ?_
      have hr' : r < k + 1 := Finset.mem_range.mp hr
      have hterm :
          (fun x : C ↦ (x.1 0) ^ r * (-c₀) ^ (k - r) * (Nat.choose k r : ℝ)) =
          ((-c₀) ^ (k - r) * (Nat.choose k r : ℝ)) • (fun x : C ↦ (x.1 0) ^ r) := by
        ext x; simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [hterm]
      exact Submodule.smul_mem V _ (Submodule.subset_span ⟨⟨r, hr'⟩, rfl⟩)
    have habs_fn : ∀ x : C, RadialBasis.polyharmonicKernel k x.1 (ξ j) = |x.1 0 - ξ j 0| ^ k := by
      intro x
      have hnorm : ‖x.1 - ξ j‖ = |x.1 0 - ξ j 0| := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      rw [RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicProfile_of_odd hk_odd, hnorm]
    rcases hsign with hpos | hneg
    · have heq : (fun x : C ↦ RadialBasis.polyharmonicKernel k x.1 (ξ j)) =
          fun x : C ↦ (x.1 0 - ξ j 0) ^ k := by
        ext x; rw [habs_fn x, abs_of_pos (sub_pos.mpr (hpos x))]
      rw [heq]; exact hpoly_mem (ξ j 0)
    · have heq : (fun x : C ↦ RadialBasis.polyharmonicKernel k x.1 (ξ j)) =
          (-1 : ℝ) • fun x : C ↦ (x.1 0 - ξ j 0) ^ k := by
        ext x; rw [habs_fn x, abs_of_neg (sub_neg.mpr (hneg x)), hk_odd.neg_pow]; simp
      rw [heq]; exact Submodule.smul_mem V (-1 : ℝ) (hpoly_mem (ξ j 0))
  let v : Fin m → V := fun j ↦ ⟨fun x : C ↦ RadialBasis.polyharmonicKernel k x.1 (ξ j), hmem_V j⟩
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff] at hlin ⊢
    intro c hc
    refine hlin c ?_
    ext x
    have h0 := congrFun (congrArg Subtype.val hc) x
    simpa [v] using h0
  classical
  have : Module.Finite ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hcard_le : Fintype.card (Fin m) ≤ Module.finrank ℝ V := hv_lin.fintype_card_le_finrank
  have hfin_le : Module.finrank ℝ V ≤ k + 1 :=
    (finrank_span_le_card _).trans
      (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
  simp only [Fintype.card_fin] at hcard_le
  omega

/-! ### 3. Remark 0.4: Random Centers and Random Nodes Without Polynomial Augmentation -/

/-- **Remark 0.4 (Two-sample random center and random node unisolvency)**: if $X_0, X_1, \dots$ and
$\Xi_0, \Xi_1, \dots$ are two mutually independent i.i.d. random sequences on $\Omega$ with
densities $\sigma_1, \sigma_2$, and for every tuple of $m$ pairwise distinct centers
$\xi_0, \dots, \xi_{m-1} \in \Omega$ the kernel sections $x \mapsto K(\xi_j, x)$ are a.e.
analytic independent on $\Omega$, then almost surely $\Xi_0, \dots, \Xi_{m-1} \in \Omega$ are
pairwise distinct and the interpolation matrix $[K(\Xi_j, X_i)]_{i,j < m}$ is nonsingular. -/
theorem ae_isUnit_vandermondeLike_rbf_twoSample {d : ℕ} (hd : 1 ≤ d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {m : ℕ} (hm : 1 ≤ m)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_ind : ∀ ξ : Fin m → EuclideanSpace ℝ (Fin d),
      Function.Injective ξ → (∀ j : Fin m, ξ j ∈ Ω) →
      IsAEAnalyticIndependent Ω (fun j x ↦ if hj : j < m then K (ξ ⟨j, hj⟩) x else 0) m)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X Ξ : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i : ℕ, Measurable (X i)) (hΞ_meas : ∀ j : ℕ, Measurable (Ξ j))
    (hindep_X : iIndepFun X μ₀) (hindep_Ξ : iIndepFun Ξ μ₀)
    (hindep_pair : IndepFun (fun ω (i : Fin m) ↦ X i.1 ω) (fun ω (j : Fin m) ↦ Ξ j.1 ω) μ₀)
    (hlaw_X : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ₁))
    (hlaw_Ξ : ∀ j : ℕ, μ₀.map (Ξ j) = volume.withDensity (Ω.indicator σ₂)) :
    ∀ᵐ ω ∂μ₀,
      (∀ j : Fin m, Ξ j.1 ω ∈ Ω) ∧
      Function.Injective (fun j : Fin m ↦ Ξ j.1 ω) ∧
      IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ K (Ξ j.1 ω)) (fun i : Fin m ↦ X i.1 ω)) := by
  have : NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have : NeZero d := ⟨by omega⟩
    infer_instance
  let Xv : Ω₀ → (Fin m → EuclideanSpace ℝ (Fin d)) := fun ω i ↦ X i.1 ω
  let Ξv : Ω₀ → (Fin m → EuclideanSpace ℝ (Fin d)) := fun ω j ↦ Ξ j.1 ω
  have hXv_meas : Measurable Xv := Measurable.of_eval fun i : Fin m ↦ hX_meas i.1
  have hΞv_meas : Measurable Ξv := Measurable.of_eval fun j : Fin m ↦ hΞ_meas j.1
  have hΞ_mem_zero : ∀ j : Fin m, (μ₀.map Ξv) {ξv | ξv j ∈ Ω}ᶜ = 0 := by
    intro j
    have hmeas_j : MeasurableSet {ξv : Fin m → EuclideanSpace ℝ (Fin d) | ξv j ∈ Ω} :=
      hΩ_open.measurableSet.preimage (measurable_pi_apply j)
    rw [Measure.map_apply hΞv_meas hmeas_j.compl]
    have hpre : Ξv ⁻¹' {ξv | ξv j ∈ Ω}ᶜ = Ξ j.1 ⁻¹' Ωᶜ := rfl
    rw [hpre, ← Measure.map_apply (hΞ_meas j.1) hΩ_open.measurableSet.compl,
      hlaw_Ξ j.1, withDensity_apply _ hΩ_open.measurableSet.compl,
      setLIntegral_congr_fun hΩ_open.measurableSet.compl
        (fun x hx ↦ Set.indicator_of_notMem hx σ₂)]
    simp
  have hΞ_inj_zero : (μ₀.map Ξv) {ξv | Function.Injective ξv}ᶜ = 0 := by
    have heq_union :
        ({ξv : Fin m → EuclideanSpace ℝ (Fin d) | Function.Injective ξv}ᶜ) =
          ⋃ (j₁ : Fin m) (j₂ : Fin m) (_ : j₁ ≠ j₂), {ξv | ξv j₁ = ξv j₂} := by
      ext ξv; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Function.Injective]
      push Not
      exact ⟨fun ⟨a, b, hab, hne⟩ ↦ ⟨a, b, hne, hab⟩, fun ⟨a, b, hne, hab⟩ ↦ ⟨a, b, hab, hne⟩⟩
    rw [heq_union]
    refine measure_iUnion_null fun j₁ ↦ measure_iUnion_null fun j₂ ↦
      measure_iUnion_null fun hne ↦ ?_
    rw [Measure.map_apply hΞv_meas
      (isClosed_eq (continuous_apply j₁) (continuous_apply j₂)).measurableSet]
    have hind12 : IndepFun (Ξ j₁.1) (Ξ j₂.1) μ₀ :=
      hindep_Ξ.indepFun (Fin.val_ne_of_ne hne)
    have hprod12 :=
      (indepFun_iff_map_prod_eq_prod_map_map (hΞ_meas j₁.1).aemeasurable
        (hΞ_meas j₂.1).aemeasurable).mp hind12
    have hmeas_diag :
        MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    have hpre : Ξv ⁻¹' {ξv | ξv j₁ = ξv j₂} =
        (fun ω ↦ (Ξ j₁.1 ω, Ξ j₂.1 ω)) ⁻¹'
          {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 = p.2} := rfl
    rw [hpre, ← Measure.map_apply ((hΞ_meas j₁.1).prodMk (hΞ_meas j₂.1)) hmeas_diag,
      hprod12, Measure.prod_apply hmeas_diag, hlaw_Ξ j₁.1, hlaw_Ξ j₂.1]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hsec :
        Prod.mk y ⁻¹' {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 = p.2} =
          {y} := by
      ext z; simp [eq_comm]
    rw [hsec, withDensity_apply _ (measurableSet_singleton y)]
    exact setLIntegral_measure_zero _ _
      (MeasureTheory.measure_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) y)
  have hinner_zero : ∀ ξv : Fin m → EuclideanSpace ℝ (Fin d),
      (∀ j : Fin m, ξv j ∈ Ω) → Function.Injective ξv →
      (μ₀.map Xv) {xv | IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ K (ξv j)) xv)}ᶜ = 0 := by
    intro ξv hξvΩ hξv_inj
    let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun j x ↦ if hj : j < m then K (ξv ⟨j, hj⟩) x else 0
    have hf_meas : ∀ j : ℕ, Measurable (f j) := by
      intro j; dsimp [f]
      split_ifs with hj
      · exact hK_meas.comp (measurable_const.prodMk measurable_id)
      · exact measurable_const
    have hdet_meas :
        Measurable (fun xv : Fin m → EuclideanSpace ℝ (Fin d) ↦
          (vandermondeLikeMatrix (fun j : Fin m ↦ K (ξv j)) xv).det) := by
      simp only [Matrix.det_apply, vandermondeLikeMatrix_apply]
      refine Finset.measurable_sum Finset.univ fun σ _ ↦
        Measurable.const_smul (Finset.measurable_prod Finset.univ fun i _ ↦ ?_) _
      exact (hK_meas.comp (measurable_const.prodMk measurable_id)).comp
        (measurable_pi_apply (σ i))
    have hset_meas :
        MeasurableSet {xv : Fin m → EuclideanSpace ℝ (Fin d) |
          IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ K (ξv j)) xv)} := by
      have h1 : ∀ xv : Fin m → EuclideanSpace ℝ (Fin d),
          IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ K (ξv j)) xv) ↔
            (vandermondeLikeMatrix (fun j : Fin m ↦ K (ξv j)) xv).det ≠ 0 :=
        fun xv ↦ (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
      simp_rw [h1]
      exact (measurableSet_eq_fun hdet_meas measurable_const).compl
    rw [Measure.map_apply hXv_meas hset_meas.compl]
    have hae_omega := ae_isUnit_vandermondeLike hΩ_open hf_meas hm
      (hK_ind ξv hξv_inj hξvΩ) hX_meas hindep_X hlaw_X
    have hsub : Xv ⁻¹' {xv | IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ K (ξv j)) xv)}ᶜ ⊆
        {ω | ¬ ((∀ i : Fin m, X i.1 ω ∈ Ω) ∧
          IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω)))} := by
      intro ω hω hgood
      apply hω
      dsimp only [Set.mem_ofPred_eq]
      have hmat :
          vandermondeLikeMatrix (fun j : Fin m ↦ K (ξv j)) (Xv ω) =
          vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω) := by
        ext i j; simp [f, Xv, vandermondeLikeMatrix_apply]
      rw [hmat]; exact hgood.2
    exact measure_mono_null hsub (ae_iff.mp hae_omega)
  let B : Set ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) :=
    {p | ¬ ((∀ j : Fin m, p.2 j ∈ Ω) ∧
      Function.Injective p.2 ∧
      IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ K (p.2 j)) p.1))}
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet {p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) | ∀ j : Fin m, p.2 j ∈ Ω} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ hΩ_open.measurableSet.preimage
        ((measurable_pi_apply j).comp measurable_snd)
    have h2 : MeasurableSet {p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) | Function.Injective p.2} := by
      have heq : {p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
          (Fin m → EuclideanSpace ℝ (Fin d)) | Function.Injective p.2} =
          ⋂ (j₁ : Fin m) (j₂ : Fin m) (_ : j₁ ≠ j₂),
            {p | p.2 j₁ ≠ p.2 j₂} := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Function.Injective]
        exact ⟨fun h j₁ j₂ hne heq ↦ hne (h heq), fun h j₁ j₂ heq ↦ by
          by_contra hne; exact h j₁ j₂ hne heq⟩
      rw [heq]
      refine MeasurableSet.iInter fun j₁ ↦ MeasurableSet.iInter fun j₂ ↦
        MeasurableSet.iInter fun _ ↦ ?_
      exact (isClosed_eq ((continuous_apply j₁).comp continuous_snd)
        ((continuous_apply j₂).comp continuous_snd)).measurableSet.compl
    have h3 : MeasurableSet {p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) |
          IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ K (p.2 j)) p.1)} := by
      have hdet_p :
          Measurable (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
              (Fin m → EuclideanSpace ℝ (Fin d)) ↦
            (vandermondeLikeMatrix (fun j : Fin m ↦ K (p.2 j)) p.1).det) := by
        simp only [Matrix.det_apply, vandermondeLikeMatrix_apply]
        refine Finset.measurable_sum Finset.univ fun σ _ ↦
          Measurable.const_smul (Finset.measurable_prod Finset.univ fun i _ ↦ ?_) _
        exact hK_meas.comp
          (Measurable.prodMk ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_pi_apply (σ i)).comp measurable_fst))
      have hiff : ∀ p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
          (Fin m → EuclideanSpace ℝ (Fin d)),
          IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ K (p.2 j)) p.1) ↔
            (vandermondeLikeMatrix (fun j : Fin m ↦ K (p.2 j)) p.1).det ≠ 0 :=
        fun p ↦ (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
      simp_rw [hiff]
      exact (measurableSet_eq_fun hdet_p measurable_const).compl
    exact (h1.inter (h2.inter h3)).compl
  have hpair_law : μ₀.map (fun ω ↦ (Xv ω, Ξv ω)) = (μ₀.map Xv).prod (μ₀.map Ξv) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXv_meas.aemeasurable hΞv_meas.aemeasurable).mp
      hindep_pair
  have hB_zero : (μ₀.map (fun ω ↦ (Xv ω, Ξv ω))) B = 0 := by
    rw [hpair_law, Measure.prod_apply_symm hB_meas]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hall_good : ∀ᵐ ξv ∂(μ₀.map Ξv),
        (∀ j : Fin m, ξv j ∈ Ω) ∧ Function.Injective ξv := by
      refine ae_iff.mpr ?_
      have hunion : {ξv : Fin m → EuclideanSpace ℝ (Fin d) |
          ¬ ((∀ j : Fin m, ξv j ∈ Ω) ∧ Function.Injective ξv)} =
          (⋃ j : Fin m, {ξv | ξv j ∈ Ω}ᶜ) ∪ {ξv | Function.Injective ξv}ᶜ := by
        ext ξv; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff]
        by_cases h : ∀ j : Fin m, ξv j ∈ Ω
        · simp [h]
        · push Not at h; simp [h]
      rw [hunion]
      exact measure_union_null (measure_iUnion_null hΞ_mem_zero) hΞ_inj_zero
    filter_upwards [hall_good] with ξv ⟨hξvΩ, hξv_inj⟩
    dsimp only [Pi.zero_apply]
    have hslice : (fun xv ↦ (xv, ξv)) ⁻¹' B =
        {xv | IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ K (ξv j)) xv)}ᶜ := by
      ext xv
      simp [B, hξvΩ, hξv_inj]
    rw [hslice]
    exact hinner_zero ξv hξvΩ hξv_inj
  have hpre : (fun ω ↦ (Xv ω, Ξv ω)) ⁻¹' B =
      {ω | ¬ ((∀ j : Fin m, Ξ j.1 ω ∈ Ω) ∧ Function.Injective (fun j : Fin m ↦ Ξ j.1 ω) ∧
        IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ K (Ξ j.1 ω))
          (fun i : Fin m ↦ X i.1 ω)))} := by
    ext ω; simp [B, Xv, Ξv]
  rw [Measure.map_apply (hXv_meas.prodMk hΞv_meas) hB_meas, hpre] at hB_zero
  exact ae_iff.mpr hB_zero

private lemma measurable_uncurry_polyharmonicKernel {d k : ℕ} (hk : 1 ≤ k) :
    Measurable (Function.uncurry
      (fun ξ x : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.polyharmonicKernel k ξ x)) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      RadialBasis.polyharmonicKernel k p.1 p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        RadialBasis.polyharmonicKernel k p.1 p.2) =
        (RadialBasis.polyharmonicProfile k) ∘
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖) := by
      ext p; simp [RadialBasis.polyharmonicKernel_def]
    rw [heq]
    exact (RadialBasis.continuous_polyharmonicProfile hk).comp
      (continuous_norm.comp (continuous_fst.sub continuous_snd))
  exact hcont.measurable

/-- **Remark 0.4 (Two-sample Thin-Plate Spline interpolation without polynomial augmentation)**:
for $d \ge 1$ and even $k \ge 2$, two independent random samples $X_0, \dots, X_{m-1}$ and
$\Xi_0, \dots, \Xi_{m-1}$ on an open connected $\Omega \subseteq \mathbb{R}^d$ yield almost surely
pairwise distinct centers and a nonsingular thin-plate spline interpolation matrix
$[\|X_i - \Xi_j\|_2^k \log \|X_i - \Xi_j\|_2]_{i,j < m}$. -/
theorem ae_isUnit_vandermondeLike_tps_twoSample {d : ℕ} (hd : 1 ≤ d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X Ξ : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i : ℕ, Measurable (X i)) (hΞ_meas : ∀ j : ℕ, Measurable (Ξ j))
    (hindep_X : iIndepFun X μ₀) (hindep_Ξ : iIndepFun Ξ μ₀)
    (hindep_pair : IndepFun (fun ω (i : Fin m) ↦ X i.1 ω) (fun ω (j : Fin m) ↦ Ξ j.1 ω) μ₀)
    (hlaw_X : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ₁))
    (hlaw_Ξ : ∀ j : ℕ, μ₀.map (Ξ j) = volume.withDensity (Ω.indicator σ₂)) :
    ∀ᵐ ω ∂μ₀,
      (∀ j : Fin m, Ξ j.1 ω ∈ Ω) ∧
      Function.Injective (fun j : Fin m ↦ Ξ j.1 ω) ∧
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.polyharmonicKernel k x (Ξ j.1 ω))
        (fun i : Fin m ↦ X i.1 ω)) := by
  have hmain := ae_isUnit_vandermondeLike_rbf_twoSample hd hΩ_open hm
    (measurable_uncurry_polyharmonicKernel (d := d) (by omega : 1 ≤ k))
    (fun ξ hξ hξΩ ↦ by
      have hind := isAEAnalyticIndependent_thinPlateSpline hd hΩ_open hΩ_conn hk_even hk hξ hξΩ
      have hsymm :
          (fun j x ↦ if hj : j < m then RadialBasis.polyharmonicKernel k (ξ ⟨j, hj⟩) x else 0) =
          (fun j x ↦ if hj : j < m then RadialBasis.polyharmonicKernel k x (ξ ⟨j, hj⟩) else 0) := by
        ext j x; split_ifs <;> simp [RadialBasis.polyharmonicKernel_symm]
      rwa [hsymm])
    hX_meas hΞ_meas hindep_X hindep_Ξ hindep_pair hlaw_X hlaw_Ξ
  filter_upwards [hmain] with ω ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  have hmat :
      vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.polyharmonicKernel k x (Ξ j.1 ω))
        (fun i : Fin m ↦ X i.1 ω) =
      vandermondeLikeMatrix
        (fun j : Fin m ↦ RadialBasis.polyharmonicKernel k (Ξ j.1 ω))
        (fun i : Fin m ↦ X i.1 ω) := by
    ext i j; simp [vandermondeLikeMatrix_apply, RadialBasis.polyharmonicKernel_symm]
  rwa [hmat]

/-- **Remark 0.4 (Two-sample Radial Power interpolation without polynomial augmentation)**:
for $d \ge 2$ and odd $k \ge 1$, two independent random samples $X_0, \dots, X_{m-1}$ and
$\Xi_0, \dots, \Xi_{m-1}$ on an open connected $\Omega \subseteq \mathbb{R}^d$ yield almost surely
pairwise distinct centers and a nonsingular radial power interpolation matrix
$[\|X_i - \Xi_j\|_2^k]_{i,j < m}$. -/
theorem ae_isUnit_vandermondeLike_rp_twoSample {d : ℕ} (hd : 2 ≤ d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {k : ℕ} (_hk_odd : Odd k) (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X Ξ : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i : ℕ, Measurable (X i)) (hΞ_meas : ∀ j : ℕ, Measurable (Ξ j))
    (hindep_X : iIndepFun X μ₀) (hindep_Ξ : iIndepFun Ξ μ₀)
    (hindep_pair : IndepFun (fun ω (i : Fin m) ↦ X i.1 ω) (fun ω (j : Fin m) ↦ Ξ j.1 ω) μ₀)
    (hlaw_X : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ₁))
    (hlaw_Ξ : ∀ j : ℕ, μ₀.map (Ξ j) = volume.withDensity (Ω.indicator σ₂)) :
    ∀ᵐ ω ∂μ₀,
      (∀ j : Fin m, Ξ j.1 ω ∈ Ω) ∧
      Function.Injective (fun j : Fin m ↦ Ξ j.1 ω) ∧
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.polyharmonicKernel k x (Ξ j.1 ω))
        (fun i : Fin m ↦ X i.1 ω)) := by
  have hmain := ae_isUnit_vandermondeLike_rbf_twoSample (by omega : 1 ≤ d) hΩ_open hm
    (measurable_uncurry_polyharmonicKernel (d := d) hk)
    (fun ξ hξ hξΩ ↦ by
      have hind := isAEAnalyticIndependent_polyharmonic_of_two_le hd hΩ_open hΩ_conn hk hξ hξΩ
      have hsymm :
          (fun j x ↦ if hj : j < m then RadialBasis.polyharmonicKernel k (ξ ⟨j, hj⟩) x else 0) =
          (fun j x ↦ if hj : j < m then RadialBasis.polyharmonicKernel k x (ξ ⟨j, hj⟩) else 0) := by
        ext j x; split_ifs <;> simp [RadialBasis.polyharmonicKernel_symm]
      rwa [hsymm])
    hX_meas hΞ_meas hindep_X hindep_Ξ hindep_pair hlaw_X hlaw_Ξ
  filter_upwards [hmain] with ω ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  have hmat :
      vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          RadialBasis.polyharmonicKernel k x (Ξ j.1 ω))
        (fun i : Fin m ↦ X i.1 ω) =
      vandermondeLikeMatrix
        (fun j : Fin m ↦ RadialBasis.polyharmonicKernel k (Ξ j.1 ω))
        (fun i : Fin m ↦ X i.1 ω) := by
    ext i j; simp [vandermondeLikeMatrix_apply, RadialBasis.polyharmonicKernel_symm]
  rwa [hmat]

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

/-- **Intended-domain non-vacuity witness for RBF unisolvency**: on the open disk
$\Omega = B(0, 2) \subset \mathbb{R}^2$ with the $m = 3$ distinct centers
$\xi_0 = (0, 0)$, $\xi_1 = (1, 0)$, and $\xi_2 = (0, 1)$, all geometric, analyticity, and
componentwise linear-independence hypotheses of Theorem 0.1 and Corollary 0.1 hold jointly for
both quadratic thin-plate splines ($k = 2$) and linear radial powers ($k = 1$). -/
theorem rbf_unisolvency_nonvacuity_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let ξ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]
    IsOpen Ω ∧ IsConnected Ω ∧ Function.Injective ξ ∧ (∀ j : Fin 3, ξ j ∈ Ω) ∧
      IsAEAnalyticIndependent Ω
        (fun j x ↦ if hj : j < 3 then RadialBasis.polyharmonicKernel 2 x (ξ ⟨j, hj⟩) else 0) 3 ∧
      IsAEAnalyticIndependent Ω
        (fun j x ↦ if hj : j < 3 then RadialBasis.polyharmonicKernel 1 x (ξ ⟨j, hj⟩) else 0) 3 := by
  intro Ω ξ
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_conn : IsConnected Ω :=
    ⟨⟨0, Metric.mem_ball_self (by norm_num)⟩,
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 2).isPreconnected⟩
  have hξ_inj : Function.Injective ξ := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;>
      simp [ξ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
  have hξΩ : ∀ j : Fin 3, ξ j ∈ Ω := by
    intro j
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    fin_cases j <;>
      simp [ξ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨hΩ_open, hΩ_conn, hξ_inj, hξΩ,
    isAEAnalyticIndependent_thinPlateSpline (by norm_num) hΩ_open hΩ_conn even_two le_rfl
      hξ_inj hξΩ,
    isAEAnalyticIndependent_polyharmonic_of_two_le le_rfl hΩ_open hΩ_conn le_rfl hξ_inj hξΩ⟩

end Papers.arxiv_2303_14074
