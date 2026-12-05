module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Balacheff, Gil Solanes, Kroum
   Tzanev, "Projective transformations of convex bodies and volume product", arXiv:2303.17794,
   https://arxiv.org/abs/2303.17794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SantaloVariation
public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_17794.ProjectiveFactorization

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Variational Study of the Volume Product and Klartag's Covariance Inequality

This module formalizes Section 2 (`\label{sec:var}`) and Theorem `\label{th:main}` of
Balacheff–Solanes–Tzanev (`arXiv:2303.17794`):

1. **Shifted-polar functional $\mathcal{F}_K(x, \xi) = \mathrm{vp}((K^\circ + \xi)^\circ + x)$**:
   defined on the open neighborhood `shiftedPolarDomain K` of $(0, 0) \in E \times E$, linked to
   projective images via `ProjectiveFactorization`, factored as a product of two
   `Convex.parametricPolarFactor` integrals, and shown to be $C^\infty$ (`ContDiffOn ℝ ∞`).
2. **First variation (`\label{prop:jac}`)**: exact Fréchet derivative at $(0, 0)$, showing that
   $(0, 0)$ is a critical point of $\mathcal{F}_K$ if and only if $\mathbb{G}_K = 0$ and
   $\mathbb{G}_{K^\circ} = 0$.
3. **Second variation (`\label{prop:hess}`)**: exact coordinate-free second Fréchet derivative and
   $2n \times 2n$ block Hessian matrix $\mathrm{Hess}_{(0,0)} \mathcal{F}_K$ at a critical point.
4. **Schur complement & determinant (`\label{prop:equiv}`)**: equivalence between
   $\mathrm{Hess}_{(0,0)} \mathcal{F}_K \ge 0$ and
   $\mathrm{cov}(K^\circ) \ge \frac{1}{(n + 2)^2} \mathrm{cov}(K)^{-1}$, together with the
   repaired determinant identity
   $\det(\mathrm{Hess}_{(0,0)} \mathcal{F}_K) =
   (n + 1)^{2n} \mathrm{vp}(K)^{2n} \det[(n + 2)^2 \mathrm{cov}(K^\circ)\mathrm{cov}(K) - I_n]$.
5. **Klartag's theorem (`\label{th:main}`)**: Hausdorff-metric continuity of $(x, \xi) \mapsto
   (K^\circ + \xi)^\circ + x$ transfers any local minimum of $\mathrm{vp}$ to $(0, 0)$ for
   $\mathcal{F}_K$, yielding $\mathbb{G}_K = \mathbb{G}_{K^\circ} = 0$ and
   $\mathrm{cov}(K^\circ) \ge \frac{1}{(n + 2)^2} \mathrm{cov}(K)^{-1}$.

## Main declarations

- `Papers.«arxiv-2303.17794».shiftedPolarDomain`,
  `Papers.«arxiv-2303.17794».shiftedPolarFunctional`,
  `Papers.«arxiv-2303.17794».shiftedPolarFunctional_eq_mul_parametricPolarFactor`,
  `Papers.«arxiv-2303.17794».contDiffOn_shiftedPolarFunctional`.
- `Papers.«arxiv-2303.17794».hasFDerivAt_shiftedPolarFunctional_zero`,
  `Papers.«arxiv-2303.17794».fderiv_shiftedPolarFunctional_zero_apply`,
  `Papers.«arxiv-2303.17794».fderiv_shiftedPolarFunctional_zero_eq_zero_iff`.
- `Papers.«arxiv-2303.17794».hasFDerivAt_fderiv_shiftedPolarFunctional_zero`,
  `Papers.«arxiv-2303.17794».fderiv_fderiv_shiftedPolarFunctional_zero`,
  `Papers.«arxiv-2303.17794».covarianceMatrix`,
  `Papers.«arxiv-2303.17794».shiftedPolarHessianMatrix`,
  `Papers.«arxiv-2303.17794».shiftedPolarHessianMatrix_bilinear`.
- `Papers.«arxiv-2303.17794».shiftedPolarHessianMatrix_posSemidef_iff`,
  `Papers.«arxiv-2303.17794».det_shiftedPolarHessianMatrix`.
- `Papers.«arxiv-2303.17794».klartag_local_min_volumeProduct_covariance_ineq`.

## Source correspondence

Source paper: `arXiv:2303.17794`, Sections 1–2 (`\label{sec:var}`).

- Functional $\mathcal{F}_K$: `shiftedPolarDomain`, `shiftedPolarFunctional`,
  `contDiffOn_shiftedPolarFunctional`.
- `\label{prop:jac}`: `hasFDerivAt_shiftedPolarFunctional_zero`,
  `fderiv_shiftedPolarFunctional_zero_apply`, `fderiv_shiftedPolarFunctional_zero_eq_zero_iff`.
- `\label{prop:hess}`: `hasFDerivAt_fderiv_shiftedPolarFunctional_zero`,
  `fderiv_fderiv_shiftedPolarFunctional_zero`, `shiftedPolarHessianMatrix`,
  `shiftedPolarHessianMatrix_bilinear`.
- `\label{prop:equiv}`: `shiftedPolarHessianMatrix_posSemidef_iff`,
  `det_shiftedPolarHessianMatrix`.
- `\label{th:main}`: `klartag_local_min_volumeProduct_covariance_ineq`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Pointwise Topology RealInnerProductSpace ContDiff Matrix

namespace Papers.arxiv_2303_17794

open Convex

/-! ### 1. Private measure, Hausdorff-continuity, and calculus helpers -/

section PrivateHelpers

private lemma map_restrict_image_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) (K : Set α) :
    Measure.map e (μ.restrict K) = (Measure.map e μ).restrict (e '' K) := by
  ext s hs
  rw [e.map_apply, Measure.restrict_apply (e.measurable hs), Measure.restrict_apply hs,
    show e ⁻¹' s ∩ K = e ⁻¹' (s ∩ e '' K) by ext; simp, ← e.map_apply]

private lemma map_restrict_vadd_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : E) (K : Set E) :
    Measure.map (fun x : E ↦ a + x) (volume.restrict K) = volume.restrict (a +ᵥ K) := by
  have h1 : (fun x : E ↦ a + x) = (Homeomorph.addLeft a).toMeasurableEquiv := rfl
  rw [h1, map_restrict_image_aux]
  change (Measure.map (fun x : E ↦ a + x) volume).restrict (a +ᵥ K) = volume.restrict (a +ᵥ K)
  rw [(measurePreserving_add_left volume a).map_eq]

private lemma setIntegral_vadd_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : E) (K : Set E) (f : E → ℝ) :
    ∫ x in a +ᵥ K, f x = ∫ x in K, f (a + x) := by
  rw [← map_restrict_vadd_aux a K]
  exact (Homeomorph.addLeft a).toMeasurableEquiv.measurableEmbedding.integral_map f

private lemma volume_real_vadd_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : E) (K : Set E) :
    volume.real (a +ᵥ K) = volume.real K := by
  simp [Measure.real]

private lemma bipolar_coe_eq_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar (K : Set E)) =
      (K : Set E) := by
  simpa only [ConvexBody.coe_polarBody] using K.oneSidedPolar_polarBody hK

private lemma supportFun_vadd_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (K : ConvexBody E) (f : StrongDual ℝ E) :
    (v +ᵥ K).supportFun f = f v + K.supportFun f := by
  refine le_antisymm ((v +ᵥ K).supportFun_le_iff.mpr fun z hz ↦ ?_) ?_
  · rw [← SetLike.mem_coe, ConvexBody.coe_vadd, mem_vadd_set_iff_neg_vadd_mem] at hz
    rw [show z = v + (-v + z) by abel, map_add]
    exact add_le_add le_rfl (K.apply_le_supportFun f hz)
  · obtain ⟨z₀, hz₀⟩ := K.exists_mem_supportFace f
    rw [ConvexBody.mem_supportFace] at hz₀
    calc f v + K.supportFun f = f (v + z₀) := by rw [map_add, hz₀.2]
      _ ≤ (v +ᵥ K).supportFun f :=
        (v +ᵥ K).apply_le_supportFun f
          (by rw [← SetLike.mem_coe, ConvexBody.coe_vadd, mem_vadd_set_iff_neg_vadd_mem]
              simpa using hz₀.1)

private lemma abs_supportFun_sub_le_dist_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L K : ConvexBody E) {g : StrongDual ℝ E} (hg : ‖g‖ ≤ 1) :
    |L.supportFun g - K.supportFun g| ≤ dist L K := by
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine le_csSup ?_ ⟨g, mem_closedBall_zero_iff.mpr hg, rfl⟩
  refine ⟨sSup ((‖·‖) '' (L : Set E)) + sSup ((‖·‖) '' (K : Set E)), ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have hψ1 : ‖ψ‖ ≤ 1 := mem_closedBall_zero_iff.mp hψ
  have hLψ := L.abs_supportFun_sub_le ψ 0
  have hKψ := K.abs_supportFun_sub_le ψ 0
  simp only [ConvexBody.supportFun_zero_right, sub_zero] at hLψ hKψ
  exact (abs_sub _ _).trans (add_le_add
    (hLψ.trans (mul_le_of_le_one_right L.sSup_norm_image_nonneg hψ1))
    (hKψ.trans (mul_le_of_le_one_right K.sSup_norm_image_nonneg hψ1)))

private lemma dist_vadd_convexBody_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (L₁ L₂ : ConvexBody E) :
    dist (x +ᵥ L₁) (y +ᵥ L₂) ≤ dist x y + dist L₁ L₂ := by
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
  rw [supportFun_vadd_aux x L₁ f, supportFun_vadd_aux y L₂ f,
    show f x + L₁.supportFun f - (f y + L₂.supportFun f) =
      f (x - y) + (L₁.supportFun f - L₂.supportFun f) by rw [map_sub]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_supportFun_sub_le_dist_aux L₁ L₂ hf1))
  calc |f (x - y)| = ‖f (x - y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm (x - y)
    _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hf1 (norm_nonneg _)
    _ = dist x y := by rw [one_mul, dist_eq_norm]

private lemma continuous_vadd_convexBody {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (fun p : E × ConvexBody E ↦ p.1 +ᵥ p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨x, L⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨y, M⟩ hdist ↦ ?_⟩
  have h1 : dist y x < ε / 2 := (le_max_left _ _).trans_lt hdist
  have h2 : dist M L < ε / 2 := (le_max_right _ _).trans_lt hdist
  calc dist (y +ᵥ M) (x +ᵥ L) ≤ dist y x + dist M L := dist_vadd_convexBody_le y x M L
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma second_fderiv_nonneg_of_isLocalMin {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : V → ℝ} {H : V →L[ℝ] V →L[ℝ] ℝ} (hmin : IsLocalMin f 0)
    (hdiff : ∀ᶠ x in 𝓝 (0 : V), DifferentiableAt ℝ f x) (hf0 : fderiv ℝ f 0 = 0)
    (hH : HasFDerivAt (fderiv ℝ f) H 0) (u : V) :
    0 ≤ H u u := by
  by_contra hlt
  push Not at hlt
  let g : ℝ → ℝ := fun t ↦ f (t • u)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ f (t • u) u
  have hg0 : g' 0 = 0 := by simp [g', hf0]
  have hmin' : ∀ᶠ y in 𝓝 (0 : V), f 0 ≤ f y := hmin
  have hmin_g : ∀ᶠ t in 𝓝 (0 : ℝ), g 0 ≤ g t := by
    have hcont0 : ContinuousAt (fun t : ℝ ↦ t • u) 0 := by fun_prop
    have hmin0 : ∀ᶠ y in 𝓝 ((0 : ℝ) • u), f 0 ≤ f y := by simpa using hmin'
    simpa [g] using hcont0.tendsto.eventually hmin0
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hmin_g
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hdiff
  have hslope_tend : Filter.Tendsto (slope g' 0) (𝓝[≠] (0 : ℝ)) (𝓝 (H u u)) := by
    have hcomp : HasDerivAt g' (H u u) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
      have hH0 : HasFDerivAt (fderiv ℝ f) H ((0 : ℝ) • u) := by simpa using hH
      exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt 0
        (hH0.comp_hasDerivAt 0 hline)
    exact hasDerivAt_iff_tendsto_slope.mp hcomp
  obtain ⟨ε₃, hε₃, hball₃⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp (hslope_tend.eventually (Iio_mem_nhds hlt))
  set δ : ℝ := min (min (ε₁ / 2) (ε₂ / (‖u‖ + 1))) (ε₃ / 2)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hε₁) (by positivity)) (half_pos hε₃)
  have hδ_lt_ε₁ : δ < ε₁ := (min_le_left _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hε₁))
  have hδ_lt_ε₃ : δ < ε₃ := (min_le_right _ _).trans_lt (half_lt_self hε₃)
  have hδ_u_ε₂ : δ * ‖u‖ < ε₂ := by
    have hle : δ ≤ ε₂ / (‖u‖ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    calc δ * ‖u‖ ≤ (ε₂ / (‖u‖ + 1)) * ‖u‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg u)
      _ < (ε₂ / (‖u‖ + 1)) * (‖u‖ + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε₂ := div_mul_cancel₀ ε₂ (by positivity)
  have hdiff_Icc : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt g (g' t) t := by
    intro t ht
    have hnorm : dist (t • u) 0 < ε₂ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)).trans_lt hδ_u_ε₂
    have hline : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
      simpa using (hasDerivAt_id t).smul_const u
    exact (hball₂ hnorm).hasFDerivAt.comp_hasDerivAt t hline
  have hcont : ContinuousOn g (Icc (0 : ℝ) δ) :=
    fun t ht ↦ (hdiff_Icc t ht).continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ t ∈ Ioo (0 : ℝ) δ, HasDerivAt g (g' t) t :=
    fun t ht ↦ hdiff_Icc t (Ioo_subset_Icc_self ht)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hδ hcont
    (fun t ht ↦ (hderiv_Ioo t ht).differentiableAt.differentiableWithinAt)
  have hc_deriv : deriv g c = g' c := (hderiv_Ioo c hc_mem).deriv
  have hg_le : g 0 ≤ g δ := by
    refine hball₁ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hδ_lt_ε₁
  have hc_neg : g' c < 0 := by
    have hc_ball : c ∈ Metric.ball (0 : ℝ) ε₃ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
      exact hc_mem.2.trans hδ_lt_ε₃
    have hsl : slope g' 0 c < 0 := hball₃ ⟨hc_ball, hc_mem.1.ne'⟩
    rw [slope_def_field, hg0, sub_zero, sub_zero] at hsl
    exact (div_neg_iff.mp hsl).resolve_left (fun h ↦ by linarith [h.2, hc_mem.1]) |>.1
  have hsl_nn : 0 ≤ (g δ - g 0) / (δ - 0) :=
    div_nonneg (sub_nonneg.mpr hg_le) (sub_nonneg.mpr hδ.le)
  linarith

end PrivateHelpers

/-! ### 2. Shifted-polar functional $\mathcal{F}_K$, product factorization, and $C^\infty$ -/

section ShiftedPolarDomainBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open neighborhood $U_K \subseteq E \times E$ of $(0, 0)$ on which
$(K^\circ + \xi)^\circ + x$ is well-defined as an origin-interior convex body. -/
def shiftedPolarDomain (K : ConvexBody E) : Set (E × E) :=
  {p : E × E | (∀ y ∈ (K : Set E), 0 < 1 + ⟪p.2, y⟫) ∧
    (∀ z ∈ InnerProductSpace.oneSidedPolar (K : Set E), 0 < 1 + ⟪p.1, z + p.2⟫)}

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».shiftedPolarDomain`. -/
theorem shiftedPolarDomain_def (K : ConvexBody E) :
    shiftedPolarDomain K =
      {p : E × E | (∀ y ∈ (K : Set E), 0 < 1 + ⟪p.2, y⟫) ∧
        (∀ z ∈ InnerProductSpace.oneSidedPolar (K : Set E), 0 < 1 + ⟪p.1, z + p.2⟫)} := rfl

/-- The origin $(0, 0)$ lies in `shiftedPolarDomain K`. -/
theorem zero_mem_shiftedPolarDomain (K : ConvexBody E) :
    ((0 : E), (0 : E)) ∈ shiftedPolarDomain K :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma isOpen_forall_one_add_inner_pos {S : Set E} (hS : IsCompact S) :
    IsOpen {p : E × E | ∀ z ∈ S, 0 < 1 + ⟪p.1, z + p.2⟫} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hopen : IsOpen {q : (E × E) × E | 0 < 1 + ⟪q.1.1, q.2 + q.1.2⟫} :=
    isOpen_lt continuous_const (continuous_const.add
      ((continuous_fst.comp continuous_fst).inner
        (continuous_snd.add (continuous_snd.comp continuous_fst))))
  have htube : {p} ×ˢ S ⊆ {q : (E × E) × E | 0 < 1 + ⟪q.1.1, q.2 + q.1.2⟫} := by
    rintro ⟨q, z⟩ ⟨hq, hz⟩
    rw [mem_singleton_iff] at hq
    subst hq
    exact hp z hz
  obtain ⟨u, v, hu, -, hpu, hSv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hS hopen htube
  exact Filter.mem_of_superset (hu.mem_nhds (hpu rfl)) fun q hq z hz ↦
    huv (show (q, z) ∈ u ×ˢ v from ⟨hq, hSv hz⟩)

end ShiftedPolarDomainBasic

section ShiftedPolarDomainOpen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- For any convex body $K$, `shiftedPolarDomain K` is open in $E \times E$ when $K^\circ$ is
compact (in particular whenever $0 \in \mathrm{int}(K)$). -/
theorem isOpen_shiftedPolarDomain (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    IsOpen (shiftedPolarDomain K) := by
  have h1 : IsOpen {p : E × E | ∀ y ∈ (K : Set E), 0 < 1 + ⟪p.2, y⟫} := by
    have hswap : IsOpen {q : E × E | ∀ y ∈ (K : Set E), 0 < 1 + ⟪q.1, y + q.2⟫} :=
      isOpen_forall_one_add_inner_pos K.isCompact
    have hpre := hswap.preimage
      (continuous_snd.prodMk (continuous_const : Continuous fun _ : E × E ↦ (0 : E)))
    convert hpre using 1
    ext p
    simp
  exact h1.inter (isOpen_forall_one_add_inner_pos (K.isCompact_oneSidedPolar hK))

omit [FiniteDimensional ℝ E] in
private lemma neg_snd_mem_interior_polar (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : E × E} (hp : p ∈ shiftedPolarDomain K) :
    -p.2 ∈ interior (InnerProductSpace.oneSidedPolar (K : Set E)) := by
  rw [← ConvexBody.coe_polarBody K hK,
    neg_mem_interior_iff_forall_one_add_inner_pos (K.zero_mem_interior_polarBody hK) p.2]
  intro y hy
  rw [ConvexBody.coe_polarBody, bipolar_coe_eq_aux K hK] at hy
  exact hp.1 y hy

end ShiftedPolarDomainOpen

section ShiftedPolarFunctional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The shifted-polar convex body $(K^\circ + \xi)^\circ + x$ for $(x, \xi) \in U_K$. -/
noncomputable def shiftedPolarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : E × E} (hp : p ∈ shiftedPolarDomain K) : ConvexBody E :=
  have hξ_int : (0 : E) ∈ interior ((p.2 +ᵥ K.polarBody hK : ConvexBody E) : Set E) := by
    rw [ConvexBody.coe_vadd]
    exact (zero_mem_interior_vadd_iff _ p.2).mpr (by
      rw [ConvexBody.coe_polarBody]; exact neg_snd_mem_interior_polar K hK hp)
  p.1 +ᵥ (p.2 +ᵥ K.polarBody hK).polarBody hξ_int

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Underlying set of `shiftedPolarBody K hK hp`. -/
@[simp]
theorem coe_shiftedPolarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : E × E} (hp : p ∈ shiftedPolarDomain K) :
    (shiftedPolarBody K hK hp : Set E) =
      p.1 +ᵥ InnerProductSpace.oneSidedPolar
        (p.2 +ᵥ InnerProductSpace.oneSidedPolar (K : Set E)) := by
  simp [shiftedPolarBody, ConvexBody.coe_vadd, ConvexBody.coe_polarBody]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For $(x, \xi) \in U_K$, the shifted-polar body $(K^\circ + \xi)^\circ + x$ contains $0$ in its
interior. -/
theorem zero_mem_interior_shiftedPolarBody (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : E × E} (hp : p ∈ shiftedPolarDomain K) :
    (0 : E) ∈ interior (shiftedPolarBody K hK hp : Set E) := by
  have hξ_int : (0 : E) ∈ interior ((p.2 +ᵥ K.polarBody hK : ConvexBody E) : Set E) := by
    rw [ConvexBody.coe_vadd]
    exact (zero_mem_interior_vadd_iff _ p.2).mpr (by
      rw [ConvexBody.coe_polarBody]; exact neg_snd_mem_interior_polar K hK hp)
  set A : ConvexBody E := (p.2 +ᵥ K.polarBody hK).polarBody hξ_int
  have hA0 : (0 : E) ∈ interior (A : Set E) := (p.2 +ᵥ K.polarBody hK).zero_mem_interior_polarBody _
  have hx_int : -p.1 ∈ interior (A : Set E) := by
    rw [neg_mem_interior_iff_forall_one_add_inner_pos hA0 p.1]
    intro w hw
    have hb := bipolar_coe_eq_aux (p.2 +ᵥ K.polarBody hK) hξ_int
    have hw' : w ∈ ((p.2 +ᵥ K.polarBody hK : ConvexBody E) : Set E) := by
      have hwA : w ∈ InnerProductSpace.oneSidedPolar (A : Set E) := hw
      have hA_eq : (A : Set E) =
          InnerProductSpace.oneSidedPolar ((p.2 +ᵥ K.polarBody hK : ConvexBody E) : Set E) := by
        simp [A, ConvexBody.coe_polarBody]
      rw [hA_eq, hb] at hwA
      exact hwA
    rw [ConvexBody.coe_vadd, ConvexBody.coe_polarBody, mem_vadd_set_iff_neg_vadd_mem] at hw'
    have hweq : w = (-p.2 + w) + p.2 := by abel
    rw [hweq]
    exact hp.2 (-p.2 + w) hw'
  rw [coe_shiftedPolarBody]
  have hA_coe : (A : Set E) = InnerProductSpace.oneSidedPolar
      (p.2 +ᵥ InnerProductSpace.oneSidedPolar (K : Set E)) := by
    simp [A, ConvexBody.coe_vadd, ConvexBody.coe_polarBody]
  rw [← hA_coe]
  exact (zero_mem_interior_vadd_iff _ p.1).mpr hx_int

/-- The shifted-polar functional $\mathcal{F}_K(x, \xi) = \mathrm{vp}((K^\circ + \xi)^\circ + x)$
from Section 2 of Balacheff–Solanes–Tzanev (`arXiv:2303.17794`). -/
noncomputable def shiftedPolarFunctional (K : ConvexBody E) (p : E × E) : ℝ :=
  Convex.polarVolumeProduct
    (p.1 +ᵥ InnerProductSpace.oneSidedPolar
      (p.2 +ᵥ InnerProductSpace.oneSidedPolar (K : Set E)))

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».shiftedPolarFunctional`. -/
theorem shiftedPolarFunctional_def (K : ConvexBody E) (p : E × E) :
    shiftedPolarFunctional K p =
      Convex.polarVolumeProduct
        (p.1 +ᵥ InnerProductSpace.oneSidedPolar
          (p.2 +ᵥ InnerProductSpace.oneSidedPolar (K : Set E))) := rfl

/-- At $(0, 0)$, $\mathcal{F}_K(0, 0) = \mathrm{vp}(K)$. -/
theorem shiftedPolarFunctional_zero (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    shiftedPolarFunctional K (0, 0) = Convex.polarVolumeProduct (K : Set E) := by
  rw [shiftedPolarFunctional_def, zero_vadd, zero_vadd, bipolar_coe_eq_aux K hK]

/-- For every $(x, \xi) \in U_K$, $\mathcal{F}_K(x, \xi) > 0$. -/
theorem shiftedPolarFunctional_pos (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : E × E} (hp : p ∈ shiftedPolarDomain K) :
    0 < shiftedPolarFunctional K p := by
  rw [shiftedPolarFunctional_def, ← coe_shiftedPolarBody K hK hp]
  exact polarVolumeProduct_pos_of_zero_mem_interior _ (zero_mem_interior_shiftedPolarBody K hK hp)

/-- Product factorization of $\mathcal{F}_K$ on the open domain $U_K$:
$\mathcal{F}_K(x, \xi) = F_K(\xi, 0) \cdot F_{K^\circ}(x, \xi)$ in terms of
`Convex.parametricPolarFactor`. -/
theorem shiftedPolarFunctional_eq_mul_parametricPolarFactor (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : E × E} (hp : p ∈ shiftedPolarDomain K) :
    shiftedPolarFunctional K p =
      Convex.parametricPolarFactor (K : Set E) (p.2, 0) *
        Convex.parametricPolarFactor (InnerProductSpace.oneSidedPolar (K : Set E)) p := by
  have hξ_int : (0 : E) ∈ interior ((p.2 +ᵥ K.polarBody hK : ConvexBody E) : Set E) := by
    rw [ConvexBody.coe_vadd]
    exact (zero_mem_interior_vadd_iff _ p.2).mpr (by
      rw [ConvexBody.coe_polarBody]; exact neg_snd_mem_interior_polar K hK hp)
  set A : ConvexBody E := (p.2 +ᵥ K.polarBody hK).polarBody hξ_int
  have hA_coe : (A : Set E) = InnerProductSpace.oneSidedPolar
      (p.2 +ᵥ InnerProductSpace.oneSidedPolar (K : Set E)) := by
    simp [A, ConvexBody.coe_vadd, ConvexBody.coe_polarBody]
  have hA0 : (0 : E) ∈ interior (A : Set E) := (p.2 +ᵥ K.polarBody hK).zero_mem_interior_polarBody _
  have hx_int : -p.1 ∈ interior (A : Set E) := by
    have h0 := zero_mem_interior_shiftedPolarBody K hK hp
    rw [coe_shiftedPolarBody, ← hA_coe] at h0
    exact (zero_mem_interior_vadd_iff _ p.1).mp h0
  have hfactor1 : volume.real (p.1 +ᵥ (A : Set E)) =
      Convex.parametricPolarFactor (K : Set E) (p.2, 0) := by
    rw [volume_real_vadd_aux, hA_coe]
    have h1 := volumeReal_oneSidedPolar_vadd_eq_integral (K.polarBody hK)
      (K.zero_mem_interior_polarBody hK)
      (by rw [ConvexBody.coe_polarBody]; exact neg_snd_mem_interior_polar K hK hp)
    rw [ConvexBody.coe_polarBody, bipolar_coe_eq_aux K hK] at h1
    rw [h1, parametricPolarFactor_def]
    simp only [add_zero]
  have hfactor2 : volume.real (InnerProductSpace.oneSidedPolar (p.1 +ᵥ (A : Set E))) =
      Convex.parametricPolarFactor (InnerProductSpace.oneSidedPolar (K : Set E)) p := by
    rw [volumeReal_oneSidedPolar_vadd_eq_integral A hA0 hx_int]
    have hA_pol : InnerProductSpace.oneSidedPolar (A : Set E) =
        p.2 +ᵥ InnerProductSpace.oneSidedPolar (K : Set E) := by
      have hb := bipolar_coe_eq_aux (p.2 +ᵥ K.polarBody hK) hξ_int
      simpa [A, ConvexBody.coe_vadd, ConvexBody.coe_polarBody] using hb
    rw [hA_pol, setIntegral_vadd_aux, parametricPolarFactor_def]
    refine setIntegral_congr_fun (K.isCompact_oneSidedPolar hK).measurableSet fun z _ ↦ ?_
    rw [add_comm p.2 z]
  rw [shiftedPolarFunctional_def, polarVolumeProduct_def, ← hA_coe, hfactor1, hfactor2]

/-- Smoothness (`ContDiffOn ℝ ∞`) of $\mathcal{F}_K$ on the open domain `shiftedPolarDomain K`. -/
theorem contDiffOn_shiftedPolarFunctional (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    ContDiffOn ℝ ∞ (shiftedPolarFunctional K) (shiftedPolarDomain K) := by
  have hg1 : ContDiffOn ℝ ∞ (fun p : E × E ↦ Convex.parametricPolarFactor (K : Set E) (p.2, 0))
      (shiftedPolarDomain K) :=
    (contDiffOn_parametricPolarFactor K.isCompact).comp
      (contDiff_snd.prodMk contDiff_const).contDiffOn fun p hp ↦ by
        intro y hy; simpa using hp.1 y hy
  have hg2 : ContDiffOn ℝ ∞
      (Convex.parametricPolarFactor (InnerProductSpace.oneSidedPolar (K : Set E)))
      (shiftedPolarDomain K) :=
    (contDiffOn_parametricPolarFactor (K.isCompact_oneSidedPolar hK)).mono fun _ hp ↦ hp.2
  exact (hg1.mul hg2).congr fun _ hp ↦ shiftedPolarFunctional_eq_mul_parametricPolarFactor K hK hp

end ShiftedPolarFunctional

/-! ### 3. First and second variations (`prop:jac` and `prop:hess`) -/

section FirstAndSecondVariation

private noncomputable def swapToFstCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.snd ℝ E E).prod (0 : (E × E) →L[ℝ] E)

private lemma swapToFstCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E × E) : swapToFstCLM E p = (p.2, 0) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma parametricPolarFactor_zero_eq_volumeReal (S : Set E) :
    Convex.parametricPolarFactor S (0, 0) = volume.real S := by
  simp [parametricPolarFactor_def]

private lemma hasFDerivAt_parametricPolarFactor_snd_zero (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    HasFDerivAt (fun p : E × E ↦ Convex.parametricPolarFactor (K : Set E) (p.2, 0))
      (-((Module.finrank ℝ E + 1 : ℝ) * volume.real (K : Set E)) •
        ((InnerProductSpace.toDual ℝ E (Convex.barycenter (K : Set E))).comp
          (ContinuousLinearMap.snd ℝ E E))) (0, 0) := by
  have h0 := (hasFDerivAt_parametricPolarFactor_zero K.isCompact).comp (0, 0)
    (swapToFstCLM E).hasFDerivAt
  refine h0.congr_fderiv ?_
  have hvol_pos : 0 < volume.real (K : Set E) := volumeReal_pos_of_zero_mem_interior K hK
  refine ContinuousLinearMap.ext fun h ↦ ?_
  change -((Module.finrank ℝ E + 1 : ℝ)) * ⟪∫ y in (K : Set E), y, h.2⟫ =
    -((Module.finrank ℝ E + 1 : ℝ) * volume.real (K : Set E)) *
      ⟪Convex.barycenter (K : Set E), h.2⟫
  rw [Convex.barycenter_def, inner_smul_left, conj_trivial]
  field_simp [hvol_pos.ne']

private lemma hasFDerivAt_parametricPolarFactor_polar_zero (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    HasFDerivAt (Convex.parametricPolarFactor (InnerProductSpace.oneSidedPolar (K : Set E)))
      (-((Module.finrank ℝ E + 1 : ℝ) *
          volume.real (InnerProductSpace.oneSidedPolar (K : Set E))) •
        ((InnerProductSpace.toDual ℝ E
            (Convex.barycenter (InnerProductSpace.oneSidedPolar (K : Set E)))).comp
          (ContinuousLinearMap.fst ℝ E E))) (0, 0) := by
  have hS := K.isCompact_oneSidedPolar hK
  refine (hasFDerivAt_parametricPolarFactor_zero hS).congr_fderiv ?_
  have hvol_pos : 0 < volume.real (InnerProductSpace.oneSidedPolar (K : Set E)) := by
    rw [← ConvexBody.coe_polarBody K hK]
    exact volumeReal_pos_of_zero_mem_interior _ (K.zero_mem_interior_polarBody hK)
  refine ContinuousLinearMap.ext fun h ↦ ?_
  change -((Module.finrank ℝ E + 1 : ℝ)) *
      ⟪∫ z in InnerProductSpace.oneSidedPolar (K : Set E), z, h.1⟫ =
    -((Module.finrank ℝ E + 1 : ℝ) *
        volume.real (InnerProductSpace.oneSidedPolar (K : Set E))) *
      ⟪Convex.barycenter (InnerProductSpace.oneSidedPolar (K : Set E)), h.1⟫
  rw [Convex.barycenter_def, inner_smul_left, conj_trivial]
  field_simp [hvol_pos.ne']

/-- **Proposition `prop:jac` (First Fréchet Derivative of $\mathcal{F}_K$ at $(0, 0)$)**:
for a convex body $K$ with $0 \in \mathrm{int}(K)$,
$$D_{(0,0)} \mathcal{F}_K(v, \eta) = -(\dim E + 1)\,\mathrm{vp}(K)\,
\bigl(\langle \mathbb{G}_{K^\circ}, v\rangle + \langle \mathbb{G}_K, \eta\rangle\bigr).$$ -/
theorem hasFDerivAt_shiftedPolarFunctional_zero (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    HasFDerivAt (shiftedPolarFunctional K)
      (-((Module.finrank ℝ E + 1 : ℝ) * Convex.polarVolumeProduct (K : Set E)) •
        ((InnerProductSpace.toDual ℝ E
            (Convex.barycenter (InnerProductSpace.oneSidedPolar (K : Set E)))).comp
          (ContinuousLinearMap.fst ℝ E E) +
        (InnerProductSpace.toDual ℝ E (Convex.barycenter (K : Set E))).comp
          (ContinuousLinearMap.snd ℝ E E))) (0, 0) := by
  have hU := (isOpen_shiftedPolarDomain K hK).mem_nhds (zero_mem_shiftedPolarDomain K)
  have hev : shiftedPolarFunctional K =ᶠ[𝓝 (0, 0)]
      fun p : E × E ↦ Convex.parametricPolarFactor (K : Set E) (p.2, 0) *
        Convex.parametricPolarFactor (InnerProductSpace.oneSidedPolar (K : Set E)) p := by
    filter_upwards [hU] with p hp
    exact shiftedPolarFunctional_eq_mul_parametricPolarFactor K hK hp
  have h1 := hasFDerivAt_parametricPolarFactor_snd_zero K hK
  have h2 := hasFDerivAt_parametricPolarFactor_polar_zero K hK
  have hmul := h1.mul h2
  refine (hmul.congr_of_eventuallyEq hev).congr_fderiv ?_
  have hv1 : Convex.parametricPolarFactor (K : Set E) ((0 : E), (0 : E)) =
      volume.real (K : Set E) := parametricPolarFactor_zero_eq_volumeReal (K : Set E)
  have hv2 : Convex.parametricPolarFactor (InnerProductSpace.oneSidedPolar (K : Set E)) (0, 0) =
      volume.real (InnerProductSpace.oneSidedPolar (K : Set E)) :=
    parametricPolarFactor_zero_eq_volumeReal (InnerProductSpace.oneSidedPolar (K : Set E))
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.smul_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, hv1, hv2, polarVolumeProduct_def]
  ring

/-- Directional evaluation of $D_{(0,0)} \mathcal{F}_K(v, \eta)$. -/
theorem fderiv_shiftedPolarFunctional_zero_apply (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) (v η : E) :
    fderiv ℝ (shiftedPolarFunctional K) (0, 0) (v, η) =
      -((Module.finrank ℝ E + 1 : ℝ) * Convex.polarVolumeProduct (K : Set E)) *
        (⟪Convex.barycenter (InnerProductSpace.oneSidedPolar (K : Set E)), v⟫ +
          ⟪Convex.barycenter (K : Set E), η⟫) := by
  rw [(hasFDerivAt_shiftedPolarFunctional_zero K hK).fderiv]
  simp only [FunLike.coe_smul, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]

/-- Critical-point characterization for $\mathcal{F}_K$ at $(0, 0)$:
$D_{(0,0)} \mathcal{F}_K = 0 \iff \mathbb{G}_K = 0 \wedge \mathbb{G}_{K^\circ} = 0$. -/
theorem fderiv_shiftedPolarFunctional_zero_eq_zero_iff (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    fderiv ℝ (shiftedPolarFunctional K) (0, 0) = 0 ↔
      Convex.barycenter (K : Set E) = 0 ∧
        Convex.barycenter (InnerProductSpace.oneSidedPolar (K : Set E)) = 0 := by
  have hvp : 0 < Convex.polarVolumeProduct (K : Set E) :=
    polarVolumeProduct_pos_of_zero_mem_interior K hK
  have hcoeff : -((Module.finrank ℝ E + 1 : ℝ) * Convex.polarVolumeProduct (K : Set E)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by positivity) hvp.ne')
  refine ⟨fun h0 ↦ ?_, fun ⟨hb1, hb2⟩ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · apply ext_inner_right ℝ
      intro η
      have h := congrArg (fun φ : (E × E) →L[ℝ] ℝ ↦ φ (0, η)) h0
      rw [fderiv_shiftedPolarFunctional_zero_apply K hK 0 η] at h
      simp only [zero_apply, inner_zero_right, zero_add,
        mul_eq_zero, hcoeff, false_or] at h
      simpa using h
    · apply ext_inner_right ℝ
      intro v
      have h := congrArg (fun φ : (E × E) →L[ℝ] ℝ ↦ φ (v, 0)) h0
      rw [fderiv_shiftedPolarFunctional_zero_apply K hK v 0] at h
      simp only [zero_apply, inner_zero_right, add_zero,
        mul_eq_zero, hcoeff, false_or] at h
      simpa using h
  · refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨v, η⟩
    rw [fderiv_shiftedPolarFunctional_zero_apply K hK v η, hb1, hb2]
    simp

/-- Second Fréchet differentiability of $\mathcal{F}_K$ at a critical point $(0, 0)$. -/
theorem hasFDerivAt_fderiv_shiftedPolarFunctional_zero (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E))
    (hbK : Convex.barycenter (K : Set E) = 0)
    (hbK' : Convex.barycenter (InnerProductSpace.oneSidedPolar (K : Set E)) = 0) :
    ∃ H : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ,
      HasFDerivAt (fderiv ℝ (shiftedPolarFunctional K)) H (0, 0) ∧
      ∀ h k : E × E, H h k =
        (Module.finrank ℝ E + 1 : ℝ) * Convex.polarVolumeProduct (K : Set E) *
          ((Module.finrank ℝ E + 2 : ℝ) *
              ⟪Convex.covarianceOp (InnerProductSpace.oneSidedPolar (K : Set E)) h.1, k.1⟫ -
            ⟪h.2, k.1⟫ - ⟪h.1, k.2⟫ +
            (Module.finrank ℝ E + 2 : ℝ) * ⟪Convex.covarianceOp (K : Set E) h.2, k.2⟫) := by
  let g₁ : (E × E) → ℝ := fun p ↦ Convex.parametricPolarFactor (K : Set E) (p.2, 0)
  let g₂ : (E × E) → ℝ :=
    Convex.parametricPolarFactor (InnerProductSpace.oneSidedPolar (K : Set E))
  have hS := K.isCompact_oneSidedPolar hK
  have hU_open : IsOpen (shiftedPolarDomain K) := isOpen_shiftedPolarDomain K hK
  have h0U : ((0 : E), (0 : E)) ∈ shiftedPolarDomain K := zero_mem_shiftedPolarDomain K
  have hg₁_cd : ContDiffOn ℝ ∞ g₁ (shiftedPolarDomain K) :=
    (contDiffOn_parametricPolarFactor K.isCompact).comp
      (contDiff_snd.prodMk contDiff_const).contDiffOn fun p hp ↦ by
        intro y hy; simpa using hp.1 y hy
  have hg₂_cd : ContDiffOn ℝ ∞ g₂ (shiftedPolarDomain K) :=
    (contDiffOn_parametricPolarFactor hS).mono fun _ hp ↦ hp.2
  have hfderiv_ev : fderiv ℝ (shiftedPolarFunctional K) =ᶠ[𝓝 (0, 0)]
      fun p : E × E ↦ g₁ p • fderiv ℝ g₂ p + g₂ p • fderiv ℝ g₁ p := by
    filter_upwards [hU_open.mem_nhds h0U] with p hp
    have hev_p : shiftedPolarFunctional K =ᶠ[𝓝 p] fun q ↦ g₁ q * g₂ q := by
      filter_upwards [hU_open.mem_nhds hp] with q hq
      exact shiftedPolarFunctional_eq_mul_parametricPolarFactor K hK hq
    have hd1 : DifferentiableAt ℝ g₁ p :=
      (hg₁_cd.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hp)
    have hd2 : DifferentiableAt ℝ g₂ p :=
      (hg₂_cd.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hp)
    rw [hev_p.fderiv_eq]
    exact (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv
  have hg₁_fd0 : HasFDerivAt g₁ (0 : (E × E) →L[ℝ] ℝ) (0, 0) := by
    simpa [g₁, hbK] using hasFDerivAt_parametricPolarFactor_snd_zero K hK
  have hg₂_fd0 : HasFDerivAt g₂ (0 : (E × E) →L[ℝ] ℝ) (0, 0) := by
    simpa [g₂, hbK'] using hasFDerivAt_parametricPolarFactor_polar_zero K hK
  have hfg₁_0 : fderiv ℝ g₁ (0, 0) = 0 := hg₁_fd0.fderiv
  have hfg₂_0 : fderiv ℝ g₂ (0, 0) = 0 := hg₂_fd0.fderiv
  let postComp : ((E × E) →L[ℝ] ℝ) →L[ℝ] ((E × E) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (E × E) (E × E) ℝ).flip (swapToFstCLM E)
  have hfg₁_ev : fderiv ℝ g₁ =ᶠ[𝓝 (0, 0)] fun p : E × E ↦ postComp (fderiv ℝ
      (Convex.parametricPolarFactor (K : Set E)) (swapToFstCLM E p)) := by
    have hdom_K : IsOpen {q : E × E | ∀ y ∈ (K : Set E), 0 < 1 + ⟪q.1, y + q.2⟫} :=
      isOpen_forall_one_add_inner_pos K.isCompact
    filter_upwards [hU_open.mem_nhds h0U] with p hp
    have hLp : swapToFstCLM E p ∈ {q : E × E | ∀ y ∈ (K : Set E), 0 < 1 + ⟪q.1, y + q.2⟫} := by
      intro y hy; simpa [swapToFstCLM_apply] using hp.1 y hy
    have hdiff_F : DifferentiableAt ℝ (Convex.parametricPolarFactor (K : Set E))
        (swapToFstCLM E p) :=
      ((contDiffOn_parametricPolarFactor K.isCompact).differentiableOn
        (by simp)).differentiableAt (hdom_K.mem_nhds hLp)
    exact (hdiff_F.hasFDerivAt.comp p (swapToFstCLM E).hasFDerivAt).fderiv
  obtain ⟨H_K, hHK_fd⟩ : ∃ H_K, HasFDerivAt
      (fderiv ℝ (Convex.parametricPolarFactor (K : Set E))) H_K (0, 0) :=
    ⟨_, hasFDerivAt_fderiv_parametricPolarFactor_zero K.isCompact⟩
  obtain ⟨H_K', hHK'_fd⟩ : ∃ H_K', HasFDerivAt (fderiv ℝ g₂) H_K' (0, 0) :=
    ⟨_, hasFDerivAt_fderiv_parametricPolarFactor_zero hS⟩
  let H₁ : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ :=
    postComp.comp (H_K.comp (swapToFstCLM E))
  have hH₁_fd : HasFDerivAt (fderiv ℝ g₁) H₁ (0, 0) :=
    (postComp.hasFDerivAt.comp (swapToFstCLM E (0, 0))
      (hHK_fd.comp (0, 0) (swapToFstCLM E).hasFDerivAt)).congr_of_eventuallyEq hfg₁_ev
  have hterm1 : HasFDerivAt (fun p : E × E ↦ g₁ p • fderiv ℝ g₂ p) (g₁ (0, 0) • H_K') (0, 0) := by
    have h := hg₁_fd0.smul hHK'_fd
    have hEq : g₁ (0, 0) • H_K' +
        (0 : (E × E) →L[ℝ] ℝ).smulRight (fderiv ℝ g₂ (0, 0)) = g₁ (0, 0) • H_K' := by
      simp [hfg₂_0]
    rw [hEq] at h
    exact h
  have hterm2 : HasFDerivAt (fun p : E × E ↦ g₂ p • fderiv ℝ g₁ p) (g₂ (0, 0) • H₁) (0, 0) := by
    have h := hg₂_fd0.smul hH₁_fd
    have hEq : g₂ (0, 0) • H₁ +
        (0 : (E × E) →L[ℝ] ℝ).smulRight (fderiv ℝ g₁ (0, 0)) = g₂ (0, 0) • H₁ := by
      simp [hfg₁_0]
    rw [hEq] at h
    exact h
  refine ⟨g₁ (0, 0) • H_K' + g₂ (0, 0) • H₁,
    (hterm1.add hterm2).congr_of_eventuallyEq hfderiv_ev, fun h k ↦ ?_⟩
  have hHK_eq : H_K = fderiv ℝ (fderiv ℝ (Convex.parametricPolarFactor (K : Set E))) (0, 0) :=
    hHK_fd.fderiv.symm
  have hHK'_eq : H_K' = fderiv ℝ (fderiv ℝ g₂) (0, 0) := hHK'_fd.fderiv.symm
  have hv1 : g₁ (0, 0) = volume.real (K : Set E) :=
    parametricPolarFactor_zero_eq_volumeReal (K : Set E)
  have hv2 : g₂ (0, 0) = volume.real (InnerProductSpace.oneSidedPolar (K : Set E)) :=
    parametricPolarFactor_zero_eq_volumeReal (InnerProductSpace.oneSidedPolar (K : Set E))
  have heval1 : H_K' h k =
      (Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ) *
        (∫ z in InnerProductSpace.oneSidedPolar (K : Set E), ⟪z, h.1⟫ * ⟪z, k.1⟫) -
      (Module.finrank ℝ E + 1 : ℝ) *
        volume.real (InnerProductSpace.oneSidedPolar (K : Set E)) *
        (⟪h.2, k.1⟫ + ⟪h.1, k.2⟫) := by
    rw [hHK'_eq]
    exact fderiv_fderiv_parametricPolarFactor_zero hS h k
  have heval2 : H₁ h k =
      (Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ) *
        (∫ y in (K : Set E), ⟪y, h.2⟫ * ⟪y, k.2⟫) := by
    change H_K (h.2, 0) (k.2, 0) = _
    rw [hHK_eq, fderiv_fderiv_parametricPolarFactor_zero K.isCompact (h.2, 0) (k.2, 0)]
    simp
  have hcov_K : ∫ y in (K : Set E), ⟪y, h.2⟫ * ⟪y, k.2⟫ =
      volume.real (K : Set E) * ⟪Convex.covarianceOp (K : Set E) h.2, k.2⟫ := by
    have hvol_pos := volumeReal_pos_of_zero_mem_interior K hK
    have hfin : volume (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
    have hsq : IntegrableOn (fun y : E ↦ ‖y‖ ^ 2) (K : Set E) :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact K.isCompact
    rw [inner_covarianceOp_apply hfin hsq h.2 k.2, hbK]
    simp only [sub_zero, mul_inv_cancel_left₀ hvol_pos.ne']
  have hcov_K' : ∫ z in InnerProductSpace.oneSidedPolar (K : Set E), ⟪z, h.1⟫ * ⟪z, k.1⟫ =
      volume.real (InnerProductSpace.oneSidedPolar (K : Set E)) *
        ⟪Convex.covarianceOp (InnerProductSpace.oneSidedPolar (K : Set E)) h.1, k.1⟫ := by
    have hvol_pos : 0 < volume.real (InnerProductSpace.oneSidedPolar (K : Set E)) := by
      rw [← ConvexBody.coe_polarBody K hK]
      exact volumeReal_pos_of_zero_mem_interior _ (K.zero_mem_interior_polarBody hK)
    have hfin : volume (InnerProductSpace.oneSidedPolar (K : Set E)) ≠ ⊤ := hS.measure_lt_top.ne
    have hsq : IntegrableOn (fun z : E ↦ ‖z‖ ^ 2) (InnerProductSpace.oneSidedPolar (K : Set E)) :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact hS
    rw [inner_covarianceOp_apply hfin hsq h.1 k.1, hbK']
    simp only [sub_zero, mul_inv_cancel_left₀ hvol_pos.ne']
  change g₁ (0, 0) * H_K' h k + g₂ (0, 0) * H₁ h k = _
  rw [hv1, hv2, heval1, heval2, hcov_K, hcov_K', polarVolumeProduct_def]
  ring

/-- **Proposition `prop:hess` (Coordinate-Free Second Variation at a Critical Point)**:
when $\mathbb{G}_K = 0$ and $\mathbb{G}_{K^\circ} = 0$,
$$D^2_{(0,0)} \mathcal{F}_K((h_1, h_2), (k_1, k_2)) =
(\dim E + 1)\,\mathrm{vp}(K)\,\bigl((\dim E + 2)\langle \mathrm{cov}(K^\circ) h_1, k_1\rangle
- \langle h_2, k_1\rangle - \langle h_1, k_2\rangle
+ (\dim E + 2)\langle \mathrm{cov}(K) h_2, k_2\rangle\bigr).$$ -/
theorem fderiv_fderiv_shiftedPolarFunctional_zero (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E))
    (hbK : Convex.barycenter (K : Set E) = 0)
    (hbK' : Convex.barycenter (InnerProductSpace.oneSidedPolar (K : Set E)) = 0)
    (h k : E × E) :
    fderiv ℝ (fderiv ℝ (shiftedPolarFunctional K)) (0, 0) h k =
      (Module.finrank ℝ E + 1 : ℝ) * Convex.polarVolumeProduct (K : Set E) *
        ((Module.finrank ℝ E + 2 : ℝ) *
            ⟪Convex.covarianceOp (InnerProductSpace.oneSidedPolar (K : Set E)) h.1, k.1⟫ -
          ⟪h.2, k.1⟫ - ⟪h.1, k.2⟫ +
          (Module.finrank ℝ E + 2 : ℝ) * ⟪Convex.covarianceOp (K : Set E) h.2, k.2⟫) := by
  obtain ⟨H, hH, heval⟩ := hasFDerivAt_fderiv_shiftedPolarFunctional_zero K hK hbK hbK'
  rw [hH.fderiv]
  exact heval h k

end FirstAndSecondVariation

/-! ### 4. Covariance matrix, block Hessian, Schur complement, and Theorem `th:main` -/

section MatrixAndMainTheorem

/-- The $n \times n$ covariance matrix of a subset $S \subseteq \mathbb{R}^n$ in the standard
orthonormal basis. -/
noncomputable def covarianceMatrix {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Convex.covarianceOp S)

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».covarianceMatrix`. -/
theorem covarianceMatrix_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    covarianceMatrix S =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Convex.covarianceOp S) := rfl

/-- Entry formula `covarianceMatrix S i j = ⟪Convex.covarianceOp S (e_i), e_j⟫`. -/
theorem covarianceMatrix_apply {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    covarianceMatrix S i j =
      ⟪Convex.covarianceOp S (EuclideanSpace.basisFun (Fin n) ℝ i),
        EuclideanSpace.basisFun (Fin n) ℝ j⟫ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [covarianceMatrix_def, LinearMap.toMatrix_apply,
    b.coe_toBasis_repr_apply, b.coe_toBasis,
    EuclideanSpace.basisFun_repr, ← EuclideanSpace.inner_basisFun_real]
  rw [covarianceOp_isSymmetric S, real_inner_comm]

/-- Bilinear pairing identity for `covarianceMatrix`:
$u^T \mathrm{cov}(S) v = \langle \mathrm{cov}(S) u, v\rangle$. -/
theorem dotProduct_covarianceMatrix_mulVec {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ (covarianceMatrix S *ᵥ v.ofLp) = ⟪Convex.covarianceOp S u, v⟫ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hu : u = ∑ i : Fin n, u.ofLp i • b i := by
    simpa [b, EuclideanSpace.basisFun_repr] using (b.sum_repr u).symm
  have hv : v = ∑ j : Fin n, v.ofLp j • b j := by
    simpa [b, EuclideanSpace.basisFun_repr] using (b.sum_repr v).symm
  conv_rhs => rw [hu, hv]
  rw [map_sum (Convex.covarianceOp S), sum_inner]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, inner_smul_left, conj_trivial, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, ← covarianceMatrix_apply S i j]
  ring

/-- `covarianceMatrix S` is symmetric (`IsHermitian`). -/
theorem covarianceMatrix_isHermitian {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    (covarianceMatrix S).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, covarianceMatrix_apply, covarianceMatrix_apply,
    covarianceOp_isSymmetric S, real_inner_comm]

/-- `covarianceMatrix S` is unconditionally positive semidefinite. -/
theorem covarianceMatrix_posSemidef {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    (covarianceMatrix S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (covarianceMatrix_isHermitian S) fun x ↦ ?_
  have h := inner_covarianceOp_self_nonneg S (WithLp.toLp 2 x)
  rw [← dotProduct_covarianceMatrix_mulVec] at h
  simpa using h

/-- For any compact set $S \subseteq \mathbb{R}^n$ with nonempty interior, `covarianceMatrix S` is
strictly positive definite (`Matrix.PosDef`). -/
theorem covarianceMatrix_posDef {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hint : (interior S).Nonempty) :
    (covarianceMatrix S).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (covarianceMatrix_isHermitian S) fun x hx ↦ ?_
  have hfin : volume S ≠ ⊤ := hS.measure_lt_top.ne
  have hsq : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) S :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hS
  have hx' : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ hx (by
    ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h0)
  have h := inner_covarianceOp_self_pos hfin hsq hint hx'
  rw [← dotProduct_covarianceMatrix_mulVec] at h
  simpa using h

/-- The $2n \times 2n$ block Hessian matrix of $\mathcal{F}_K$ at $(0, 0)$:
$$\mathrm{Hess}_{(0,0)} \mathcal{F}_K = (n + 1)\,\mathrm{vp}(K)
\begin{pmatrix} (n + 2)\,\mathrm{cov}(K^\circ) & -I_n \\ -I_n & (n + 2)\,\mathrm{cov}(K)
\end{pmatrix}.$$ -/
noncomputable def shiftedPolarHessianMatrix {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  ((n + 1 : ℝ) * Convex.polarVolumeProduct (K : Set (EuclideanSpace ℝ (Fin n)))) •
    Matrix.fromBlocks
      ((n + 2 : ℝ) • covarianceMatrix
        (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))))
      (-1) (-1)
      ((n + 2 : ℝ) • covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n))))

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».shiftedPolarHessianMatrix`. -/
theorem shiftedPolarHessianMatrix_def {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    shiftedPolarHessianMatrix K =
      ((n + 1 : ℝ) * Convex.polarVolumeProduct (K : Set (EuclideanSpace ℝ (Fin n)))) •
        Matrix.fromBlocks
          ((n + 2 : ℝ) • covarianceMatrix
            (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))))
          (-1) (-1)
          ((n + 2 : ℝ) • covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n)))) := rfl

/-- `shiftedPolarHessianMatrix K` is symmetric (`IsHermitian`). -/
theorem shiftedPolarHessianMatrix_isHermitian {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (shiftedPolarHessianMatrix K).IsHermitian := by
  have h1 : ∀ i j, covarianceMatrix
      (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) j i =
      covarianceMatrix
      (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (covarianceMatrix_isHermitian
        (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n))))).eq i) j
  have h2 : ∀ i j, covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n))) j i =
      covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n))) i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (covarianceMatrix_isHermitian
        (K : Set (EuclideanSpace ℝ (Fin n)))).eq i) j
  ext (i | i) (j | j) <;>
    simp [shiftedPolarHessianMatrix_def, Matrix.conjTranspose_apply, Matrix.one_apply, h1, h2,
      eq_comm]

/-- Identification of the quadratic/bilinear form of `shiftedPolarHessianMatrix K` with
$D^2_{(0,0)} \mathcal{F}_K$ at any critical point. -/
theorem shiftedPolarHessianMatrix_bilinear {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (hbK : Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin n))) = 0)
    (hbK' : Convex.barycenter
      (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) = 0)
    (h k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Sum.elim h.1.ofLp h.2.ofLp ⬝ᵥ
        (shiftedPolarHessianMatrix K *ᵥ Sum.elim k.1.ofLp k.2.ofLp) =
      fderiv ℝ (fderiv ℝ (shiftedPolarFunctional K)) (0, 0) h k := by
  rw [fderiv_fderiv_shiftedPolarFunctional_zero K hK hbK hbK' h k,
    finrank_euclideanSpace_fin, shiftedPolarHessianMatrix_def, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have h11 : ∑ i : Fin n, h.1.ofLp i *
      (∑ j : Fin n, (n + 2 : ℝ) *
        covarianceMatrix
          (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) i j *
        k.1.ofLp j) =
      (n + 2 : ℝ) *
        ⟪Convex.covarianceOp
          (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) h.1, k.1⟫ := by
    rw [← dotProduct_covarianceMatrix_mulVec]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_comm]
  have h22 : ∑ i : Fin n, h.2.ofLp i *
      (∑ j : Fin n, (n + 2 : ℝ) *
        covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n))) i j * k.2.ofLp j) =
      (n + 2 : ℝ) * ⟪Convex.covarianceOp (K : Set (EuclideanSpace ℝ (Fin n))) h.2, k.2⟫ := by
    rw [← dotProduct_covarianceMatrix_mulVec]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_comm]
  have h12 : ∑ i : Fin n, h.1.ofLp i *
      (∑ j : Fin n, -(if i = j then (1 : ℝ) else 0) * k.2.ofLp j) = -⟪h.1, k.2⟫ := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have h21 : ∑ i : Fin n, h.2.ofLp i *
      (∑ j : Fin n, -(if i = j then (1 : ℝ) else 0) * k.1.ofLp j) = -⟪h.2, k.1⟫ := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [h11, h12, h21, h22]
  ring

/-- **Proposition `prop:equiv`, Part 1 (Schur Complement Equivalence)**:
for any origin-interior convex body $K \subset \mathbb{R}^n$, $\mathrm{Hess}_{(0,0)} \mathcal{F}_K$
is positive semidefinite if and only if
$\mathrm{cov}(K^\circ) - \frac{1}{(n + 2)^2} \mathrm{cov}(K)^{-1}$ is positive semidefinite. -/
theorem shiftedPolarHessianMatrix_posSemidef_iff {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (shiftedPolarHessianMatrix K).PosSemidef ↔
      (covarianceMatrix
          (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) -
        (((n + 2 : ℝ) ^ 2)⁻¹ •
          (covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n))))⁻¹)).PosSemidef := by
  have hvp_pos : 0 < (n + 1 : ℝ) * Convex.polarVolumeProduct (K : Set (EuclideanSpace ℝ (Fin n))) :=
    mul_pos (by positivity) (polarVolumeProduct_pos_of_zero_mem_interior K hK)
  have hn2_pos : (0 : ℝ) < n + 2 := by positivity
  set A := (n + 2 : ℝ) •
    covarianceMatrix (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n))))
  set B := (n + 2 : ℝ) • covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n)))
  have hcov_pos : (covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n)))).PosDef :=
    covarianceMatrix_posDef K.isCompact ⟨0, hK⟩
  have hB_pos : B.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (covarianceMatrix_isHermitian _).eq]) fun x hx ↦ ?_
    simpa [B, Matrix.smul_mulVec, dotProduct_smul] using
      mul_pos hn2_pos (hcov_pos.dotProduct_mulVec_pos hx)
  let _ : Invertible B := hB_pos.isUnit.invertible
  have hscale : (shiftedPolarHessianMatrix K).PosSemidef ↔
      (Matrix.fromBlocks A (-1) (-1) B).PosSemidef := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := h.smul (inv_nonneg.mpr hvp_pos.le)
      rwa [shiftedPolarHessianMatrix_def, smul_smul, inv_mul_cancel₀ hvp_pos.ne', one_smul] at h1
    · simpa [shiftedPolarHessianMatrix_def, A, B] using h.smul hvp_pos.le
  have hblocks : Matrix.fromBlocks A (-1) (-1) B = Matrix.fromBlocks A (-1) (-1)ᴴ B := by
    simp
  rw [hscale, hblocks, Matrix.PosDef.fromBlocks₂₂ A (-1) hB_pos]
  have hschur : A - (-1) * B⁻¹ * (-1)ᴴ =
      (n + 2 : ℝ) • (covarianceMatrix
          (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) -
        (((n + 2 : ℝ) ^ 2)⁻¹ •
          (covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n))))⁻¹)) := by
    have hB_inv : B⁻¹ = (n + 2 : ℝ)⁻¹ •
        (covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n))))⁻¹ := by
      have hdet : IsUnit (covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n)))).det :=
        IsUnit.mk0 _ hcov_pos.det_pos.ne'
      let u : ℝˣ := Units.mk0 (n + 2 : ℝ) hn2_pos.ne'
      have hu : ((u : ℝ) • covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n))))⁻¹ =
          u⁻¹ • (covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n))))⁻¹ :=
        Matrix.inv_smul' (covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n)))) u hdet
      simpa [B, u, Units.smul_def] using hu
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_one, neg_mul, mul_neg, neg_neg,
      Matrix.one_mul, Matrix.mul_one, hB_inv, A, smul_sub, smul_smul]
    congr 2
    field_simp [hn2_pos.ne']
  rw [hschur]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hn2_pos.le⟩
  have h1 := h.smul (inv_nonneg.mpr hn2_pos.le)
  rwa [smul_smul, inv_mul_cancel₀ hn2_pos.ne', one_smul] at h1

/-- **Proposition `prop:equiv`, Part 2 (Determinant of $\mathrm{Hess}_{(0,0)} \mathcal{F}_K$,
repaired exponent $2n$)**:
$$\det(\mathrm{Hess}_{(0,0)} \mathcal{F}_K) =
(n + 1)^{2n} \mathrm{vp}(K)^{2n} \det[(n + 2)^2 \mathrm{cov}(K^\circ)\mathrm{cov}(K) - I_n].$$ -/
theorem det_shiftedPolarHessianMatrix {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (shiftedPolarHessianMatrix K).det =
      ((n + 1 : ℝ) * Convex.polarVolumeProduct (K : Set (EuclideanSpace ℝ (Fin n)))) ^ (2 * n) *
        (((n + 2 : ℝ) ^ 2) •
          (covarianceMatrix
              (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) *
            covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n)))) - 1).det := by
  have hn2_pos : (0 : ℝ) < n + 2 := by positivity
  set C₁ := covarianceMatrix
    (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n))))
  set C₂ := covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n)))
  set A := (n + 2 : ℝ) • C₁
  set B := (n + 2 : ℝ) • C₂
  have hB_pos : B.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (covarianceMatrix_isHermitian _).eq]) fun x hx ↦ ?_
    simpa [B, Matrix.smul_mulVec, dotProduct_smul] using
      mul_pos hn2_pos ((covarianceMatrix_posDef K.isCompact ⟨0, hK⟩).dotProduct_mulVec_pos hx)
  let _ : Invertible B := hB_pos.isUnit.invertible
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
  rw [shiftedPolarHessianMatrix_def, Matrix.det_smul, hcard]
  congr 1
  change (Matrix.fromBlocks A (-1) (-1) B).det = _
  rw [Matrix.det_fromBlocks₂₂ A (-1) (-1) B, mul_comm B.det, ← Matrix.det_mul, sub_mul]
  have hinv_eq : (-1 : Matrix (Fin n) (Fin n) ℝ) * ⅟B * (-1) * B = 1 := by
    calc (-1 : Matrix (Fin n) (Fin n) ℝ) * ⅟B * (-1) * B
        = ⅟B * B := by simp
      _ = 1 := invOf_mul_self B
  rw [hinv_eq]
  have hAB : A * B = ((n + 2 : ℝ) ^ 2) • (C₁ * C₂) := by
    simp only [A, B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  rw [hAB]

/-- **Theorem `th:main` (Klartag's Covariance Inequality for Local Minimizers of Volume Product)**:
if $K \subset \mathbb{R}^n$ is an origin-interior convex body that is a local minimizer of the
volume product in the Hausdorff topology, then $\mathbb{G}_K = 0$, $\mathbb{G}_{K^\circ} = 0$, and
$$\mathrm{cov}(K^\circ) \ge \frac{1}{(n + 2)^2} \mathrm{cov}(K)^{-1}$$
in the sense of positive semidefinite symmetric matrices. -/
theorem klartag_local_min_volumeProduct_covariance_ineq {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (hmin : IsLocalMin (fun L : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
      Convex.polarVolumeProduct (L : Set (EuclideanSpace ℝ (Fin n)))) K) :
    Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin n))) = 0 ∧
      Convex.barycenter
        (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) = 0 ∧
      (covarianceMatrix
          (InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) -
        (((n + 2 : ℝ) ^ 2)⁻¹ •
          (covarianceMatrix (K : Set (EuclideanSpace ℝ (Fin n))))⁻¹)).PosSemidef := by
  classical
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    {ξ | (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior ((ξ +ᵥ K.polarBody hK : ConvexBody _) : Set _)}
  have hS₀_open : IsOpen S₀ :=
    ConvexBody.isOpen_zero_mem_interior.preimage (ConvexBody.continuous_vadd_left _)
  have h0_S₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ S₀ := by
    simpa [S₀] using K.zero_mem_interior_polarBody hK
  let polarShift : EuclideanSpace ℝ (Fin n) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun ξ ↦ if h : ξ ∈ S₀ then (ξ +ᵥ K.polarBody hK).polarBody h else K
  have hpolarShift_0 : polarShift 0 = K := by
    have hif : (if h : (0 : EuclideanSpace ℝ (Fin n)) ∈ S₀ then
        ((0 : EuclideanSpace ℝ (Fin n)) +ᵥ K.polarBody hK).polarBody h else K) =
        ((0 : EuclideanSpace ℝ (Fin n)) +ᵥ K.polarBody hK).polarBody h0_S₀ := by
      simp only [h0_S₀, ↓reduceDIte]
    change (if h : (0 : EuclideanSpace ℝ (Fin n)) ∈ S₀ then
        ((0 : EuclideanSpace ℝ (Fin n)) +ᵥ K.polarBody hK).polarBody h else K) = K
    rw [hif]
    apply ConvexBody.ext
    rw [ConvexBody.coe_polarBody, ConvexBody.coe_vadd, ConvexBody.coe_polarBody, zero_vadd,
      bipolar_coe_eq_aux K hK]
  have hpolarShift_cont : ContinuousAt polarShift 0 := by
    let U₁ := {L : ConvexBody (EuclideanSpace ℝ (Fin n)) |
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set _)}
    let lift : S₀ → U₁ := fun ξ ↦ ⟨ξ.1 +ᵥ K.polarBody hK, ξ.2⟩
    have hlift : Continuous lift :=
      ((ConvexBody.continuous_vadd_left _).comp continuous_subtype_val).subtype_mk _
    have hsub : Continuous (Subtype.val ∘
        (fun L : U₁ ↦ (⟨L.1.polarBody L.2, L.1.zero_mem_interior_polarBody L.2⟩ : U₁)) ∘ lift) :=
      continuous_subtype_val.comp (ConvexBody.continuous_polarBody_subtype.comp hlift)
    have hcontOn : ContinuousOn polarShift S₀ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hsub.congr fun ξ ↦ ?_
      change ((ξ.1 +ᵥ K.polarBody hK).polarBody ξ.2) =
        if h : ξ.1 ∈ S₀ then (ξ.1 +ᵥ K.polarBody hK).polarBody h else K
      simp only [ξ.2, ↓reduceDIte]
    exact (hcontOn.continuousWithinAt h0_S₀).continuousAt (hS₀_open.mem_nhds h0_S₀)
  let fullBody : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun p ↦ p.1 +ᵥ polarShift p.2
  have hfull_0 : fullBody (0, 0) = K := by
    simp [fullBody, hpolarShift_0]
  have hfull_cont : ContinuousAt fullBody (0, 0) := by
    let φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        ConvexBody (EuclideanSpace ℝ (Fin n)) := fun p ↦ polarShift p.2
    have h2 : ContinuousAt φ (0, 0) := by
      have hsnd : ContinuousAt (Prod.snd :
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (0, 0) := continuousAt_snd
      exact ContinuousAt.comp (g := polarShift) (f := Prod.snd) hpolarShift_cont hsnd
    let ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      fun p ↦ (p.1, polarShift p.2)
    have hpair : ContinuousAt ψ (0, 0) := by
      have hfst : ContinuousAt (Prod.fst :
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (0, 0) := continuousAt_fst
      exact hfst.prodMk h2
    have hvadd : ContinuousAt
        (fun q : EuclideanSpace ℝ (Fin n) × ConvexBody (EuclideanSpace ℝ (Fin n)) ↦ q.1 +ᵥ q.2)
        (ψ (0, 0)) :=
      continuous_vadd_convexBody.continuousAt
    exact hvadd.comp hpair
  have hU_open := isOpen_shiftedPolarDomain K hK
  have h0U := zero_mem_shiftedPolarDomain K
  have hev_eq : shiftedPolarFunctional K =ᶠ[𝓝 (0, 0)]
      fun p ↦ Convex.polarVolumeProduct (fullBody p : Set (EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [hU_open.mem_nhds h0U] with p hp
    have hp2_S₀ : p.2 ∈ S₀ := by
      change (0 : EuclideanSpace ℝ (Fin n)) ∈
        interior ((p.2 +ᵥ K.polarBody hK : ConvexBody _) : Set _)
      rw [ConvexBody.coe_vadd]
      exact (zero_mem_interior_vadd_iff _ p.2).mpr (by
        rw [ConvexBody.coe_polarBody]; exact neg_snd_mem_interior_polar K hK hp)
    have hps : polarShift p.2 = (p.2 +ᵥ K.polarBody hK).polarBody hp2_S₀ := by
      change (if h : p.2 ∈ S₀ then (p.2 +ᵥ K.polarBody hK).polarBody h else K) = _
      simp only [hp2_S₀, ↓reduceDIte]
    have hcoe : (fullBody p : Set (EuclideanSpace ℝ (Fin n))) =
        p.1 +ᵥ InnerProductSpace.oneSidedPolar
          (p.2 +ᵥ InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n)))) := by
      change ((p.1 +ᵥ polarShift p.2 : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) = _
      rw [hps, ConvexBody.coe_vadd, ConvexBody.coe_polarBody, ConvexBody.coe_vadd,
        ConvexBody.coe_polarBody]
    rw [shiftedPolarFunctional_def, hcoe]
  have hmin_F : IsLocalMin (shiftedPolarFunctional K) (0, 0) := by
    have hcomp : IsLocalMin
        (fun p ↦ Convex.polarVolumeProduct (fullBody p : Set (EuclideanSpace ℝ (Fin n)))) (0,
          0) := by
      have h1 : ∀ᶠ L : ConvexBody (EuclideanSpace ℝ (Fin n)) in 𝓝 K,
          Convex.polarVolumeProduct (K : Set (EuclideanSpace ℝ (Fin n))) ≤
            Convex.polarVolumeProduct (L : Set (EuclideanSpace ℝ (Fin n))) := hmin
      have htend : Filter.Tendsto fullBody (𝓝 (0, 0)) (𝓝 K) := by
        simpa [hfull_0] using hfull_cont.tendsto
      have h2 := htend.eventually h1
      have h0eq : Convex.polarVolumeProduct (fullBody (0, 0) : Set (EuclideanSpace ℝ (Fin n))) =
          Convex.polarVolumeProduct (K : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [hfull_0]
      change ∀ᶠ p in 𝓝 (0, 0),
        Convex.polarVolumeProduct (fullBody (0, 0) : Set (EuclideanSpace ℝ (Fin n))) ≤
          Convex.polarVolumeProduct (fullBody p : Set (EuclideanSpace ℝ (Fin n)))
      filter_upwards [h2] with p hp
      rwa [h0eq]
    refine Filter.Eventually.mp (hcomp.and hev_eq) (Filter.Eventually.of_forall fun p hp ↦ ?_)
    have h0' : shiftedPolarFunctional K (0, 0) =
        Convex.polarVolumeProduct (fullBody (0, 0) : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [shiftedPolarFunctional_zero K hK, hfull_0]
    rw [h0', hp.2]
    exact hp.1
  have hcrit : fderiv ℝ (shiftedPolarFunctional K) (0, 0) = 0 := hmin_F.fderiv_eq_zero
  obtain ⟨hbK, hbK'⟩ := (fderiv_shiftedPolarFunctional_zero_eq_zero_iff K hK).mp hcrit
  refine ⟨hbK, hbK', ?_⟩
  rw [← shiftedPolarHessianMatrix_posSemidef_iff K hK]
  have hdiff_nhds : ∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))),
      DifferentiableAt ℝ (shiftedPolarFunctional K) p := by
    filter_upwards [hU_open.mem_nhds h0U] with p hp
    exact ((contDiffOn_shiftedPolarFunctional K hK).differentiableOn
      (by simp)).differentiableAt (hU_open.mem_nhds hp)
  obtain ⟨H, hH_fd, _⟩ := hasFDerivAt_fderiv_shiftedPolarFunctional_zero K hK hbK hbK'
  have hhess_nn : ∀ u, 0 ≤ fderiv ℝ (fderiv ℝ (shiftedPolarFunctional K)) (0, 0) u u := by
    intro u
    rw [hH_fd.fderiv]
    exact second_fderiv_nonneg_of_isLocalMin hmin_F hdiff_nhds hcrit hH_fd u
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (shiftedPolarHessianMatrix_isHermitian K)
    fun x ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    (WithLp.toLp 2 (x ∘ Sum.inl), WithLp.toLp 2 (x ∘ Sum.inr))
  have hx_eq : Sum.elim u.1.ofLp u.2.ofLp = x := by
    ext i; rcases i with i | i <;> rfl
  have hnn : 0 ≤ Sum.elim u.1.ofLp u.2.ofLp ⬝ᵥ
      (shiftedPolarHessianMatrix K *ᵥ Sum.elim u.1.ofLp u.2.ofLp) := by
    rw [shiftedPolarHessianMatrix_bilinear K hK hbK hbK' u u]
    exact hhess_nn u
  simpa [hx_eq] using hnn

end MatrixAndMainTheorem

end Papers.arxiv_2303_17794
