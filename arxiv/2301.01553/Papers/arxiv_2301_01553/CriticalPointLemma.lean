module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Ichiki, "Non-density of C0-Stable
   Mappings on Non-compact Manifolds", arXiv:2301.01553, https://arxiv.org/abs/2301.01553, DOI:
   https://doi.org/10.1093/imrn/rnad288. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.WhitneyTopology.CriticalPoint
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Critical Point and Topologically Critical Point Lemma (Lemma 2.3)

This module formalizes Lemma 2.3 (`\label{thm:critical}`) of Shunsuke Ichiki,
*"Non-density of $C^0$-stable mappings on non-compact manifolds"* (`arXiv:2301.01553v1`),
together with Euclidean Hessian matrix and bilinear-form positivity helpers used in the
construction of the open neighborhood $\mathscr{U}$ in Section 3.

## Main declarations

- `Papers.«arxiv-2301.01553».hessianMatrix`, `Papers.«arxiv-2301.01553».hessianMatrix_def`,
  `Papers.«arxiv-2301.01553».hessianMatrix_apply`, `Papers.«arxiv-2301.01553».hessianMatrix_isSymm`,
  `Papers.«arxiv-2301.01553».hessianMatrix_posDef_iff`.
- `Papers.«arxiv-2301.01553».isOpen_setOf_bilinear_posDef`.
- `Papers.«arxiv-2301.01553».isLocalMin_of_fderiv_eq_zero_of_posDef`.
- `Papers.«arxiv-2301.01553».exists_critical_of_norm_grad_sub_lt`.
- Second-order topological criticality criterion:
`Papers.«arxiv-2301.01553».isTopologicallyCriticalPoint_of_fderiv_eq_zero_of_hessianMatrix_posDef`.
- `Papers.«arxiv-2301.01553».lemma_2_3`.

## Source correspondence

- `main.tex`:
  - `\label{thm:critical}` (Lemma 2.3): `Papers.«arxiv-2301.01553».lemma_2_3`.
-/

public section

open Filter Function Matrix Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2301_01553

/-! ### Hessian matrix and positive-definite bilinear forms -/

section Hessian

/-- The Euclidean Hessian matrix $\mathrm{Hess}(\varphi)_x$ of a real-valued function
$\varphi : \mathbb{R}^n \to \mathbb{R}$ at $x \in \mathbb{R}^n$, with $(i, j)$-entry
$D^2\varphi(x)(e_i, e_j)$. -/
@[expose]
noncomputable def hessianMatrix {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Defining formula for `hessianMatrix`. -/
theorem hessianMatrix_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix φ x =
      fun i j ↦ fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- Entry formula for `hessianMatrix`. -/
@[simp]
theorem hessianMatrix_apply {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix φ x i j =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

private theorem euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]

/-- For a $C^2$ function $\varphi : \mathbb{R}^n \to \mathbb{R}$ at $x$, the Hessian matrix
$\mathrm{Hess}(\varphi)_x$ is Hermitian (symmetric). -/
theorem hessianMatrix_isSymm {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) :
    (hessianMatrix φ x).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, hessianMatrix_apply]
  exact hφ.isSymmSndFDerivAt (by norm_num) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Quadratic form identity for the second derivative in terms of `hessianMatrix`. -/
theorem fderiv_fderiv_eq_dotProduct_mulVec {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ φ) x v v = dotProduct v.ofLp ((hessianMatrix φ x).mulVec v.ofLp) := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) :=
    euclideanSpace_eq_sum_single v
  have h1 : fderiv ℝ (fderiv ℝ φ) x v =
      ∑ i : Fin n, v i • fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i (1 : ℝ)) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  have h1v : (∑ i : Fin n, v i • fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i (1 : ℝ))) v =
      ∑ i : Fin n, v i * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i (1 : ℝ)) v := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
  rw [h1, h1v]
  simp only [dotProduct, mulVec, Finset.mul_sum, hessianMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i (1 : ℝ)) v =
      ∑ j : Fin n, v j *
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For a $C^2$ function $\varphi : \mathbb{R}^n \to \mathbb{R}$ at $x$, positive definiteness of
the Hessian matrix $\mathrm{Hess}(\varphi)_x$ is equivalent to strict positivity of the quadratic
form $v \mapsto D^2\varphi(x)(v, v)$ on nonzero vectors $v \in \mathbb{R}^n$. -/
theorem hessianMatrix_posDef_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) :
    (hessianMatrix φ x).PosDef ↔
      ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) x v v := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v hv ↦ ?_, fun hpos ↦ ⟨hessianMatrix_isSymm hφ, fun w hw ↦ ?_⟩⟩
  · rw [fderiv_fderiv_eq_dotProduct_mulVec]
    have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective (p := 2) h)
    simpa only [star_trivial] using hpos hv'
  · have hw' : WithLp.toLp 2 w ≠ 0 := fun h ↦ hw (congrArg WithLp.ofLp h)
    simpa only [star_trivial, fderiv_fderiv_eq_dotProduct_mulVec] using hpos (WithLp.toLp 2 w) hw'

private theorem bilinear_posDef_iff_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (∀ v : E, v ≠ 0 → 0 < B v v) ↔ ∀ v ∈ Metric.sphere (0 : E) 1, 0 < B v v := by
  constructor
  · intro h v hv
    apply h v
    rintro rfl
    simp at hv
  · intro h v hv
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := ‖v‖⁻¹ • v
    have hu : u ∈ Metric.sphere (0 : E) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne']
    have hBu : 0 < B u u := h u hu
    have hscale : B v v = ‖v‖ ^ 2 * B u u := by
      simp only [u, map_smul, smul_apply, smul_eq_mul]
      field_simp [hnorm.ne']
    rw [hscale]
    positivity

/-- In a finite-dimensional real normed space, the set of continuous bilinear forms $B$ whose
quadratic form $v \mapsto B(v, v)$ is strictly positive on nonzero vectors is open. -/
theorem isOpen_setOf_bilinear_posDef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    IsOpen { B : E →L[ℝ] E →L[ℝ] ℝ | ∀ v : E, v ≠ 0 → 0 < B v v } := by
  rw [Metric.isOpen_iff]
  intro B₀ hB₀
  rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, fun B _ v hv ↦ ?_⟩
    have hv' : ‖‖v‖⁻¹ • v‖ = 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by simpa using hv'
    rw [hemp] at hmem
    exact False.elim hmem
  · have hcont : ContinuousOn (fun v : E ↦ B₀ v v) (Metric.sphere 0 1) := by
      have hbil : Continuous (fun p : E × E ↦ B₀ p.1 p.2) :=
        B₀.isBoundedBilinearMap.continuous
      exact (hbil.comp (continuous_id.prodMk continuous_id)).continuousOn
    obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont
    have hm : 0 < B₀ v₀ v₀ := (bilinear_posDef_iff_sphere B₀).mp hB₀ v₀ hv₀
    refine ⟨B₀ v₀ v₀ / 2, half_pos hm, fun B hB ↦ ?_⟩
    change ∀ v : E, v ≠ 0 → 0 < B v v
    rw [bilinear_posDef_iff_sphere]
    intro v hv
    have hv_norm : ‖v‖ = 1 := by simpa using hv
    have hdiff : |(B - B₀) v v| ≤ ‖B - B₀‖ * ‖v‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm₂ (B - B₀) v v
    rw [hv_norm, mul_one, mul_one] at hdiff
    have hdist : ‖B - B₀‖ < B₀ v₀ v₀ / 2 := by simpa [dist_eq_norm] using hB
    have hsub : B v v - B₀ v v = (B - B₀) v v := rfl
    have habs : |B v v - B₀ v v| < B₀ v₀ v₀ / 2 := by
      rw [hsub]
      exact hdiff.trans_lt hdist
    have hle : B₀ v₀ v₀ ≤ B₀ v v := hmin hv
    linarith [(abs_lt.mp habs).1]

end Hessian

/-! ### Second-order local minimum criterion -/

section SecondOrderMin

/-- A $C^2$ real-valued function on a finite-dimensional real normed space whose differential
vanishes at $x_0$ and whose second derivative is strictly positive definite at $x_0$ attains a
local minimum at $x_0$. -/
theorem isLocalMin_of_fderiv_eq_zero_of_posDef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀)
    (hcrit : fderiv ℝ φ x₀ = 0) (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) x₀ v v) :
    ∀ᶠ x in 𝓝 x₀, φ x₀ ≤ φ x := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Subsingleton.elim x x₀]
  · have hne : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont_q : ContinuousOn (fun u : E ↦ fderiv ℝ (fderiv ℝ φ) x₀ u u) (Metric.sphere 0 1) := by
      have hbil : Continuous (fun p : E × E ↦ fderiv ℝ (fderiv ℝ φ) x₀ p.1 p.2) :=
        (fderiv ℝ (fderiv ℝ φ) x₀).isBoundedBilinearMap.continuous
      exact (hbil.comp (continuous_id.prodMk continuous_id)).continuousOn
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont_q
    set m : ℝ := fderiv ℝ (fderiv ℝ φ) x₀ u₀ u₀
    have hm : 0 < m := hpos u₀ (by rintro rfl; simp at hu₀)
    have hquad_lb : ∀ v : E, m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x₀ v v := by
      intro v
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : E := ‖v‖⁻¹ • v
        have hu : u ∈ Metric.sphere (0 : E) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne']
        have hmu : m ≤ fderiv ℝ (fderiv ℝ φ) x₀ u u := hmin hu
        have hscale : fderiv ℝ (fderiv ℝ φ) x₀ v v = ‖v‖ ^ 2 * fderiv ℝ (fderiv ℝ φ) x₀ u u := by
          simp only [u, map_smul, smul_apply, smul_eq_mul]
          field_simp [hnorm.ne']
        rw [hscale, mul_comm m (‖v‖ ^ 2)]
        exact mul_le_mul_of_nonneg_left hmu (sq_nonneg ‖v‖)
    have hev_c2 : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 φ y := hφ.eventually (by simp)
    have hcont_d2 : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) x₀ :=
      (hφ.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by norm_num)
    have hev_close : ∀ᶠ y in 𝓝 x₀,
        ‖fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) x₀‖ < m / 2 :=
      (Metric.tendsto_nhds.mp hcont_d2 (m / 2) (half_pos hm)).mono fun y hy ↦ by
        simpa [dist_eq_norm] using hy
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.eventually_nhds_iff_ball.mp (hev_c2.and hev_close)
    filter_upwards [Metric.ball_mem_nhds x₀ hδ_pos] with x hx
    let v : E := x - x₀
    have hv_norm : ‖v‖ < δ := by simpa [v, dist_eq_norm] using hx
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • v ∈ Metric.ball x₀ δ := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv_norm
    let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ φ (x₀ + t • v) v - t * fderiv ℝ (fderiv ℝ φ) x₀ v v
    let ψ' : ℝ → ℝ := fun t ↦ (fderiv ℝ (fderiv ℝ φ) (x₀ + t • v) - fderiv ℝ (fderiv ℝ φ) x₀) v v
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v |>.const_add x₀
      have hd1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (x₀ + s • v))
          (fderiv ℝ (fderiv ℝ φ) (x₀ + t • v) v) t :=
        ((hδ_ball _ (hseg t ht)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num) |>.hasFDerivAt.comp_hasDerivAt t hline
      have hd1_v : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (x₀ + s • v) v)
          (fderiv ℝ (fderiv ℝ φ) (x₀ + t • v) v v) t :=
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hd1
      have hd2_v : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ (fderiv ℝ φ) x₀ v v)
          (fderiv ℝ (fderiv ℝ φ) x₀ v v) t := by
        simpa using (hasDerivAt_id t).mul_const (fderiv ℝ (fderiv ℝ φ) x₀ v v)
      exact hd1_v.sub hd2_v
    have hψ'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ (m / 2) * ‖v‖ ^ 2 := by
      intro t ht
      have hnorm_d2 := (hδ_ball _ (hseg t ht)).2.le
      calc ‖ψ' t‖
          ≤ ‖fderiv ℝ (fderiv ℝ φ) (x₀ + t • v) - fderiv ℝ (fderiv ℝ φ) x₀‖ * ‖v‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm₂ _ v v
        _ ≤ (m / 2) * ‖v‖ * ‖v‖ := by gcongr
        _ = (m / 2) * ‖v‖ ^ 2 := by ring
    have hψ_est : ∀ t ∈ Icc (0 : ℝ) 1,
        |fderiv ℝ φ (x₀ + t • v) v - t * fderiv ℝ (fderiv ℝ φ) x₀ v v| ≤
          ((m / 2) * ‖v‖ ^ 2) * t := by
      intro t ht
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun s hs ↦ (hψ_deriv s hs).hasDerivWithinAt)
        (fun s hs ↦ hψ'_bound s (Ico_subset_Icc_self hs)) t ht
      have hψ0 : ψ 0 = 0 := by simp [ψ, hcrit]
      simpa only [ψ, hψ0, sub_zero, Real.norm_eq_abs] using hmv
    let γ : ℝ → ℝ := fun t ↦ φ (x₀ + t • v)
    have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (fderiv ℝ φ (x₀ + t • v) v) t := by
      intro t ht
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v |>.const_add x₀
      exact ((hδ_ball _ (hseg t ht)).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        t hline
    have hγ_mono : MonotoneOn γ (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hγ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hγ_deriv t ht').deriv]
      have hlo := (abs_le.mp (hψ_est t ht')).1
      have htq : t * (m * ‖v‖ ^ 2) ≤ t * fderiv ℝ (fderiv ℝ φ) x₀ v v :=
        mul_le_mul_of_nonneg_left (hquad_lb v) ht'.1
      have hhalf : 0 ≤ (m / 2) * ‖v‖ ^ 2 * t :=
        mul_nonneg (mul_nonneg (half_pos hm).le (sq_nonneg ‖v‖)) ht'.1
      have hid : t * (m * ‖v‖ ^ 2) - ((m / 2) * ‖v‖ ^ 2) * t = (m / 2) * ‖v‖ ^ 2 * t := by ring
      linarith
    have h01 := hγ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simpa [γ, v, add_sub_cancel] using h01

end SecondOrderMin

/-! ### Part 1 and Part 2 of Lemma 2.3 -/

section Lemma23

private theorem fderiv_quad_last_apply {n p : ℕ} (hp : 1 ≤ p) {r a : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hf : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      f x ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
        (1 / 2 : ℝ) * (∑ i : Fin n, (x i) ^ 2) + a)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r) (i : Fin n) :
    fderiv ℝ (fun y ↦ f y ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) x
      (EuclideanSpace.single i 1) = x i := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + a
  have hev : (fun y ↦ f y ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) =ᶠ[𝓝 x] q := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [hf y hy]
    simp [q, EuclideanSpace.real_norm_sq_eq]
  have hd : HasFDerivAt q (innerSL ℝ x) x := by
    have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).add_const a
    refine h1.congr_fderiv ?_
    ext v
    simp
  rw [hev.fderiv_eq, hd.fderiv, innerSL_apply_apply]
  simp [PiLp.inner_apply, EuclideanSpace.single]

/-- First part of Lemma 2.3: if $g : B^n(0, r) \to \mathbb{R}^p$ ($p \ge 1$, $r > 0$) is $C^1$ and
its $p$-th partial derivatives stay within Euclidean distance $< r / 2$ of $x_i$ on $B^n(0, r)$,
then $g$ has a critical point $x_0 \in B^n(0, r)$ where $D(g_p)(x_0) = 0$. -/
theorem exists_critical_of_norm_grad_sub_lt {n p : ℕ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) (a : ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hf : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      f x ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
        (1 / 2 : ℝ) * (∑ i : Fin n, (x i) ^ 2) + a)
    (hg : ContDiffOn ℝ 1 g (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hbound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      √(∑ i : Fin n,
        (fderiv ℝ (fun y ↦ f y ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) x
            (EuclideanSpace.single i 1) -
          fderiv ℝ (fun y ↦ g y ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) x
            (EuclideanSpace.single i 1)) ^ 2) < r / 2) :
    ∃ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ¬ TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin p)) g x₀ ∧
        fderiv ℝ (fun y ↦ g y ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) x₀ = 0 := by
  let idx : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  let gp : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g y idx
  have hgp_c1 : ContDiffOn ℝ 1 gp (Metric.ball 0 r) := by
    change ContDiffOn ℝ 1 ((EuclideanSpace.proj idx : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) ∘ g)
      (Metric.ball 0 r)
    exact (EuclideanSpace.proj idx).contDiff.comp_contDiffOn hg
  let grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ fderiv ℝ gp x (EuclideanSpace.single i 1))
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x - grad x
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (r / 2)
  have hC_sub : C ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 (r / 2)
  have hC_ne : C.Nonempty := Metric.nonempty_closedBall.mpr (by positivity)
  have hC_comp : IsCompact C := isCompact_closedBall 0 (r / 2)
  have hgrad_cont : ContinuousOn grad (Metric.ball 0 r) := by
    have hdf : ContinuousOn (fderiv ℝ gp) (Metric.ball 0 r) :=
      hgp_c1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have hpi : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin n ↦
          fderiv ℝ gp x (EuclideanSpace.single i 1))
        (Metric.ball 0 r) :=
      continuousOn_pi.mpr fun i ↦
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn hdf
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp_continuousOn hpi
  have hT_cont : ContinuousOn T C :=
    continuousOn_id.sub (hgrad_cont.mono hC_sub)
  have hT_maps : MapsTo T C C := by
    intro x hx
    have hx_ball : x ∈ Metric.ball 0 r := hC_sub hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖T x‖ =
        √(∑ i : Fin n,
          (fderiv ℝ (fun y ↦ f y idx) x (EuclideanSpace.single i 1) -
            fderiv ℝ gp x (EuclideanSpace.single i 1)) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hcoord : (T x) i = x i - fderiv ℝ gp x (EuclideanSpace.single i 1) := rfl
      rw [hcoord, fderiv_quad_last_apply hp hf hx_ball i, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact (hbound x hx_ball).le
  have hK : IsCompact (closure (T '' C)) := by
    have himg : IsCompact (T '' C) := hC_comp.image_of_continuousOn hT_cont
    rwa [himg.isClosed.closure_eq]
  obtain ⟨x₀, hx₀C, hfix⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn hC_closed hC_conv hC_ne hT_cont hT_maps hK
  have hgrad0 : grad x₀ = 0 := sub_eq_self.mp hfix
  have hdf0 : fderiv ℝ gp x₀ = 0 := by
    ext v
    rw [euclideanSpace_eq_sum_single v, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hi : fderiv ℝ gp x₀ (EuclideanSpace.single i 1) = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) hgrad0
    rw [hi, mul_zero]
  refine ⟨x₀, hC_sub hx₀C, fun hreg ↦ ?_, hdf0⟩
  have hg_diff : DifferentiableAt ℝ g x₀ :=
    (hg.differentiableOn one_ne_zero x₀ (hC_sub hx₀C)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hC_sub hx₀C))
  have hcomp_fderiv :
      fderiv ℝ gp x₀ = (EuclideanSpace.proj idx).comp (fderiv ℝ g x₀) := by
    change fderiv ℝ ((EuclideanSpace.proj idx : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) ∘ g) x₀ = _
    exact ((EuclideanSpace.proj idx).hasFDerivAt.comp x₀ hg_diff.hasFDerivAt).fderiv
  have hsurj_proj : Surjective (EuclideanSpace.proj idx : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) := by
    intro t
    refine ⟨t • EuclideanSpace.single idx 1, ?_⟩
    simp [EuclideanSpace.proj, EuclideanSpace.single]
  have hsurj_g : Surjective (fderiv ℝ g x₀) := by
    intro y
    obtain ⟨u, hu⟩ := (TauCeti.isRegularPoint_iff.mp hreg)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x₀)).symm y)
    rw [mfderiv_eq_fderiv] at hu
    exact ⟨NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀ u,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x₀)).symm.injective hu⟩
  have hsurj_gp : Surjective (fderiv ℝ gp x₀) := by
    rw [hcomp_fderiv]
    exact hsurj_proj.comp hsurj_g
  obtain ⟨v, hv⟩ := hsurj_gp 1
  rw [hdf0, zero_apply] at hv
  exact zero_ne_one hv

/-- Second part of Lemma 2.3: if $g : \mathbb{R}^n \to \mathbb{R}^p$ ($p \ge 1$) is $C^2$ at $x_0$,
$D(g_p)(x_0) = 0$, and $\mathrm{Hess}(g_p)_{x_0}$ is positive definite, then $x_0$ is a
topologically critical point of $g$. -/
theorem isTopologicallyCriticalPoint_of_fderiv_eq_zero_of_hessianMatrix_posDef {n p : ℕ}
    (hp : 1 ≤ p) {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g x₀)
    (hcrit : fderiv ℝ (fun y ↦ g y ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) x₀ = 0)
    (hpos : (hessianMatrix (fun y ↦ g y ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) x₀).PosDef) :
    Manifold.IsTopologicallyCriticalPoint g x₀ := by
  let idx : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  let gp : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g y idx
  have hgp_c2 : ContDiffAt ℝ 2 gp x₀ := by
    change ContDiffAt ℝ 2 ((EuclideanSpace.proj idx : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) ∘ g) x₀
    exact (EuclideanSpace.proj idx).contDiff.contDiffAt.comp x₀ hg
  have hmin : ∀ᶠ y in 𝓝 x₀, gp x₀ ≤ gp y :=
    isLocalMin_of_fderiv_eq_zero_of_posDef hgp_c2 hcrit
      ((hessianMatrix_posDef_iff hgp_c2).mp hpos)
  exact Manifold.isTopologicallyCriticalPoint_of_eventually_le_euclidean idx hmin

/-- **Lemma 2.3 (`\label{thm:critical}`).** Let $f = (f_1, \dots, f_p) : B^n(0, r) \to \mathbb{R}^p$
($p \ge 1$, $r > 0$) satisfy $f_p(x) = \frac{1}{2}\sum_{i=1}^n x_i^2 + a$ on $B^n(0, r)$. If
$g = (g_1, \dots, g_p) : B^n(0, r) \to \mathbb{R}^p$ is smooth and satisfies
$$\sqrt{\sum_{i=1}^n \left(\frac{\partial f_p}{\partial x_i}(x) -
  \frac{\partial g_p}{\partial x_i}(x)\right)^2} < \frac{r}{2}$$
for all $x \in B^n(0, r)$, then there exists a critical point $x_0 \in B^n(0, r)$ of $g$;
moreover, if $\mathrm{Hess}(g_p)_{x_0}$ is positive definite, then $x_0$ is a topologically critical
point of $g$. -/
theorem lemma_2_3 {n p : ℕ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) (a : ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hf : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      f x ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
        (1 / 2 : ℝ) * (∑ i : Fin n, (x i) ^ 2) + a)
    (hg : ContDiffOn ℝ ∞ g (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hbound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      √(∑ i : Fin n,
        (fderiv ℝ (fun y ↦ f y ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) x
            (EuclideanSpace.single i 1) -
          fderiv ℝ (fun y ↦ g y ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) x
            (EuclideanSpace.single i 1)) ^ 2) < r / 2) :
    ∃ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ¬ TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin p)) g x₀ ∧
        ((hessianMatrix (fun y ↦ g y ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) x₀).PosDef →
          Manifold.IsTopologicallyCriticalPoint g x₀) := by
  obtain ⟨x₀, hx₀, hcrit_g, hcrit_gp⟩ :=
    exists_critical_of_norm_grad_sub_lt hp hr a hf (hg.of_le (by simp)) hbound
  have hg_c2 : ContDiffAt ℝ 2 g x₀ :=
    (hg.of_le (by simp)).contDiffAt (Metric.isOpen_ball.mem_nhds hx₀)
  exact ⟨x₀, hx₀, hcrit_g, fun hpos ↦
    isTopologicallyCriticalPoint_of_fderiv_eq_zero_of_hessianMatrix_posDef hp hg_c2 hcrit_gp hpos⟩

end Lemma23

end Papers.arxiv_2301_01553
