module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengle Zhang, Jiazu Zhou, "An affine
   isoperimetric inequality for log-concave functions", arXiv:2310.12413,
   https://arxiv.org/abs/2310.12413, DOI: https://doi.org/10.1016/j.aam.2025.102956. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12413.BallBarthe
public import Papers.arxiv_2310_12413.KeyLemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Mass-Transport Inequality for Isotropic Embeddings (Lemma 5.3)

This module formalizes the mass-transport core of Section 5 (`\label{Le.key}`, `L720--787`) of
Zengle Zhang and Jiazu Zhou, *An affine isoperimetric inequality for log-concave functions*
(`arXiv:2310.12413`):

- **Transport map (`L720--725`)**: `transportMap`
  $$T y = \int_{\mathbb{R}^n} h(x) \frac{\tau(y \cdot h(x))}{h_i(x)} \, \mathrm{d}\nu(x),$$
  its Fréchet derivative `transportDerivCLM` (`hasFDerivAt_transportMap`), Jacobian determinant
  (`det_transportDerivCLM`), and global injectivity (`injective_transportMap`).
- **Lemma 5.3 (`\label{Le.key}`, `L728--786`)**: lower bound
  $(n + 1)^{(n+1)/2} \le \int_{T(\mathbb{R}^{n+1})} e^{-z_i} \, \mathrm{d}z$ in both `ℝ≥0∞`
  (`lemma_5_3_lintegral`) and `ℝ` (`lemma_5_3_inequality`), full `iff` equality characterization
  (`lemma_5_3_eq_iff`), pushforward discrete orthonormal rigidity on $S^n$
  (`lemma_5_3_sphere_rigidity`), and the explicit signed-coordinate counterexample showing why
  $h_i > 0$ on $\mathrm{supp}(\nu)$ is essential (`lemma_5_3_counterexample_signed`).

## Main declarations

- `Papers.arxiv_2310_12413.transportMap`, `Papers.arxiv_2310_12413.hasFDerivAt_transportMap`,
  `Papers.arxiv_2310_12413.injective_transportMap`
- `Papers.arxiv_2310_12413.lemma_5_3_lintegral`,
  `Papers.arxiv_2310_12413.lemma_5_3_inequality`,
  `Papers.arxiv_2310_12413.lemma_5_3_eq_iff`,
  `Papers.arxiv_2310_12413.lemma_5_3_sphere_rigidity`
- `Papers.arxiv_2310_12413.lemma_5_3_counterexample_signed`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Section 5, `L720--787`:

- Transport definition (`L720--725`, `L766--769`): `transportMap`, `transportDerivCLM`,
  `hasFDerivAt_transportMap`.
- `\label{Le.key}`, `\label{Key.In}` (`L728--786`): `lemma_5_3_lintegral`,
  `lemma_5_3_inequality`, `lemma_5_3_eq_iff`, `lemma_5_3_sphere_rigidity`.

## Formalization Notes

In Lemma 5.3 (`\label{Le.key}`, `L728--739`), the proof (`L749, L758, L772`) takes $\log h_i(x)$
and $\log(\tau'(y \cdot h(x)) / h_i(x))$, tacitly using $h_i(x) > 0$ on $\mathrm{supp}(\nu)$ and
$h_i^{-1} \in L^1(\nu)$ (which hold in the paper's sole application at `L809--828` where
$h_{n+1}(x) = (2/n) \varphi^*(x) > 0$). Without positivity of $h_i$,
`lemma_5_3_counterexample_signed` exhibits an explicit continuous isotropic embedding at $n = 1$
with $h_2 \ne 0$ on $\mathrm{supp}(\nu)$ for which
$\int_{T(\mathbb{R}^2)} e^{-z_2} \, \mathrm{d}z \le 2 e^{-1} < 2 = (1 + 1)^{(1+1)/2}$.
Also note minor index/measure typos in `L735` ($\tau'(y \cdot h(x_i))$ for $\tau'(y \cdot h(x_j))$)
and `L778` ($\mathrm{supp}(\mu)$ for $\mathrm{supp}(\nu)$). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Matrix Pointwise RealInnerProductSpace Topology

/-! ### 1. Definition, Fréchet derivative, and injectivity of the transport map $T$ -/

/-- Mass-transport map $T : \mathbb{R}^{n+1} \to \mathbb{R}^{n+1}$ (`L720--725`):
$$T y = \int_{\mathbb{R}^n} h(x) \frac{\tau(\langle y, h(x) \rangle)}{h_i(x)} \,
  \mathrm{d}\nu(x).$$ -/
def transportMap {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  ∫ x, (transportTau ⟪y, (h x).1⟫ / (h x).1 i) • (h x).1 ∂ν

/-- Definitional unfolding of `transportMap`. -/
theorem transportMap_def {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    transportMap ν h i y =
      ∫ x, (transportTau ⟪y, (h x).1⟫ / (h x).1 i) • (h x).1 ∂ν := by
  rfl

/-- Underlying linear map of the Jacobian $d T(y)$ (`L768`):
$$d T(y) = \int_{\mathbb{R}^n} h(x) \otimes h(x) \frac{\tau'(\langle y, h(x) \rangle)}{h_i(x)}
  \, \mathrm{d}\nu(x).$$ -/
def transportDerivLM {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun v := WithLp.toLp 2
    (weightedMomentMatrix ν (fun x ↦ (h x).1)
      (fun x ↦ deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) *ᵥ v.ofLp)
  map_add' u v := by ext j; simp [Matrix.mulVec_add]
  map_smul' c v := by ext j; simp [Matrix.mulVec_smul]

/-- Continuous linear map $d T(y) : \mathbb{R}^{n+1} \toL[\mathbb{R}] \mathbb{R}^{n+1}$ (`L768`). -/
def transportDerivCLM {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (transportDerivLM ν h i y).toContinuousLinearMap

/-- Determinant identity $\det(d T(y)) = \det \int_{\mathbb{R}^n} \frac{\tau'(y \cdot h(x))}{h_i(x)}
h(x) \otimes h(x) \, \mathrm{d}\nu(x)$. -/
theorem det_transportDerivCLM {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (transportDerivCLM ν h i y).det =
      (weightedMomentMatrix ν (fun x ↦ (h x).1)
        (fun x ↦ deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i)).det := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  change LinearMap.det (transportDerivLM ν h i y) = _
  rw [← LinearMap.det_toMatrix b.toBasis]
  congr 1
  ext j k
  have hb_repr : LinearMap.toMatrix b.toBasis b.toBasis (transportDerivLM ν h i y) j k =
      ⟪b j, transportDerivLM ν h i y (b k)⟫ := by
    simpa [LinearMap.toMatrix_apply] using
      b.repr_apply_apply (transportDerivLM ν h i y (b k)) j
  rw [hb_repr]
  have hbj : b j = EuclideanSpace.single j 1 := EuclideanSpace.basisFun_apply (Fin (n + 1)) ℝ j
  have hbk : b k = EuclideanSpace.single k 1 := EuclideanSpace.basisFun_apply (Fin (n + 1)) ℝ k
  rw [hbj, hbk]
  simp [transportDerivLM, EuclideanSpace.inner_single_left]

lemma integrable_mul_inner_of_unit {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {H : Ω → EuclideanSpace ℝ (Fin m)} {l : Ω → ℝ}
    (hH_meas : Measurable H) (hH_norm : ∀ ω, ‖H ω‖ = 1) (hl_int : Integrable l μ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun ω ↦ l ω * (⟪u, H ω⟫ * ⟪v, H ω⟫)) μ := by
  have hu_meas : Measurable (fun ω ↦ ⟪u, H ω⟫) :=
    (continuous_const.inner continuous_id).measurable.comp hH_meas
  have hv_meas : Measurable (fun ω ↦ ⟪v, H ω⟫) :=
    (continuous_const.inner continuous_id).measurable.comp hH_meas
  refine Integrable.mono' (hl_int.norm.mul_const (‖u‖ * ‖v‖))
    (hl_int.aestronglyMeasurable.mul (hu_meas.mul hv_meas).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |⟪u, H ω⟫| ≤ ‖u‖ := by simpa [hH_norm ω] using abs_real_inner_le_norm u (H ω)
  have h2 : |⟪v, H ω⟫| ≤ ‖v‖ := by simpa [hH_norm ω] using abs_real_inner_le_norm v (H ω)
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg u)) (abs_nonneg _)

lemma integrable_transportMap_integrand {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh_meas : Measurable h) {i : Fin (n + 1)}
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun x ↦ (transportTau ⟪y, (h x).1⟫ / (h x).1 i) • (h x).1) ν := by
  have hH_meas : Measurable (fun x ↦ (h x).1) := continuous_subtype_val.measurable.comp hh_meas
  have htau_meas : Measurable (fun x ↦ transportTau ⟪y, (h x).1⟫) :=
    continuous_transportTau_and_derivs.1.measurable.comp
      ((continuous_const.inner continuous_id).measurable.comp hH_meas)
  have hi_meas : Measurable (fun x ↦ (h x).1 i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp hH_meas
  have hm : Measurable (fun x ↦ (transportTau ⟪y, (h x).1⟫ / (h x).1 i) • (h x).1) :=
    (htau_meas.div hi_meas).smul hH_meas
  refine (hi_inv_int.norm.const_mul (transportTau ‖y‖)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
  have hcs : ⟪y, (h x).1⟫ ≤ ‖y‖ := by
    have h1 := abs_real_inner_le_norm y (h x).1
    rw [hnorm1, mul_one] at h1
    exact le_of_abs_le h1
  have htau_le : transportTau ⟪y, (h x).1⟫ ≤ transportTau ‖y‖ :=
    strictMono_transportTau.monotone hcs
  have htau_pos : 0 < transportTau ⟪y, (h x).1⟫ := transportTau_pos _
  rw [norm_smul, hnorm1, mul_one, Real.norm_eq_abs, div_eq_mul_inv, abs_mul,
    abs_of_pos htau_pos, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right htau_le (norm_nonneg _)

lemma integrable_deriv_div_coord {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh_meas : Measurable h) {i : Fin (n + 1)}
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun x ↦ deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) ν := by
  have hH_meas : Measurable (fun x ↦ (h x).1) := continuous_subtype_val.measurable.comp hh_meas
  have hd_meas : Measurable (fun x ↦ deriv transportTau ⟪y, (h x).1⟫) :=
    continuous_transportTau_and_derivs.2.1.measurable.comp
      ((continuous_const.inner continuous_id).measurable.comp hH_meas)
  have hi_meas : Measurable (fun x ↦ (h x).1 i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp hH_meas
  refine (hi_inv_int.norm.const_mul (deriv transportTau ‖y‖)).mono'
    (hd_meas.div hi_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
  have hcs : ⟪y, (h x).1⟫ ≤ ‖y‖ :=
    le_of_abs_le (by simpa [hnorm1] using abs_real_inner_le_norm y (h x).1)
  have hd_le : deriv transportTau ⟪y, (h x).1⟫ ≤ deriv transportTau ‖y‖ :=
    strictMono_deriv_transportTau.monotone hcs
  have hd_pos : 0 < deriv transportTau ⟪y, (h x).1⟫ := (deriv_transportTau_eq_and_pos _).2
  rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_of_pos hd_pos, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hd_le (norm_nonneg _)

/-- Fréchet differentiability of `transportMap`: for every measure $\nu$, measurable
$h : \mathbb{R}^n \to S^n$, and $h_i^{-1} \in L^1(\nu)$, `transportMap ν h i` has Fréchet
derivative `transportDerivCLM ν h i y` at every $y \in \mathbb{R}^{n+1}$. -/
theorem hasFDerivAt_transportMap {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh_meas : Measurable h) {i : Fin (n + 1)}
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (transportMap ν h i) (transportDerivCLM ν h i y) y := by
  set R : ℝ := ‖y‖ + 1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) continuous_transportTau_and_derivs.2.2.continuousOn
  set C₂ : ℝ := max M₂ 0
  have hC₂_nn : 0 ≤ C₂ := le_max_right _ _
  have hquad_taylor : ∀ a b : ℝ, a ∈ Icc (-R) R → b ∈ Icc (-R) R →
      |transportTau b - transportTau a - (b - a) * deriv transportTau a| ≤
        C₂ * |b - a| ^ 2 := by
    intro a b ha hb
    have hlip1 : ∀ s ∈ Icc (-R) R,
        ‖deriv transportTau s - deriv transportTau a‖ ≤ C₂ * ‖s - a‖ := fun s hs ↦
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (hasDerivAt_deriv_transportTau t).differentiableAt)
        (fun t ht ↦ (hM₂ t ht).trans (le_max_left _ _))
        (convex_Icc (-R) R) ha hs
    let g : ℝ → ℝ := fun s ↦ transportTau s - s * deriv transportTau a
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (deriv transportTau s - deriv transportTau a) s :=
      fun s ↦ by
        have hd1 : HasDerivAt transportTau (deriv transportTau s) s :=
          (hasDerivAt_transportTau s).differentiableAt.hasDerivAt
        have hd2 : HasDerivAt (fun y : ℝ ↦ y * deriv transportTau a) (deriv transportTau a) s := by
          simpa [one_mul] using (hasDerivAt_id s).mul_const (deriv transportTau a)
        exact hd1.sub hd2
    have huIcc_sub : uIcc a b ⊆ Icc (-R) R :=
      uIcc_subset_Icc ha hb
    have hg_bound : ∀ s ∈ uIcc a b, ‖deriv g s‖ ≤ C₂ * ‖b - a‖ := by
      intro s hs
      rw [(hg_deriv s).deriv]
      have hs_dist : ‖s - a‖ ≤ ‖b - a‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_total a b with hab | hab
        · rw [uIcc_of_le hab] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hab)]
          linarith [hs.2]
        · rw [uIcc_of_ge hab] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hab)]
          linarith [hs.1]
      exact (hlip1 s (huIcc_sub hs)).trans (mul_le_mul_of_nonneg_left hs_dist hC₂_nn)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ (hg_deriv s).differentiableAt) hg_bound (convex_uIcc a b)
      left_mem_uIcc right_mem_uIcc
    have hg_diff : g b - g a =
        transportTau b - transportTau a - (b - a) * deriv transportTau a := by
      dsimp [g]; ring
    rw [hg_diff, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    simpa [sq, mul_assoc] using hmvt
  have hH_meas : Measurable (fun x ↦ (h x).1) := continuous_subtype_val.measurable.comp hh_meas
  have hdl_int := integrable_deriv_div_coord hh_meas hi_inv_int y
  have hCLM_eq : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      transportDerivCLM ν h i y v =
        ∫ x, ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ⟪v, (h x).1⟫) • (h x).1 ∂ν := by
    intro v
    have hv_int : Integrable
        (fun x ↦ ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ⟪v, (h x).1⟫) • (h x).1) ν := by
      have hv_meas : Measurable (fun x ↦ ⟪v, (h x).1⟫) :=
        (continuous_const.inner continuous_id).measurable.comp hH_meas
      refine (hdl_int.norm.const_mul ‖v‖).mono'
        ((hdl_int.aestronglyMeasurable.mul hv_meas.aestronglyMeasurable).smul
          hH_meas.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
      have hcs : |⟪v, (h x).1⟫| ≤ ‖v‖ := by simpa [hnorm1] using abs_real_inner_le_norm v (h x).1
      rw [norm_smul, hnorm1, mul_one, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, mul_comm ‖v‖]
      exact mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
    ext j
    have hproj := ((EuclideanSpace.proj j :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).integral_comp_comm hv_int).symm
    change (weightedMomentMatrix ν (fun x ↦ (h x).1)
      (fun x ↦ deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) *ᵥ v.ofLp) j =
      (EuclideanSpace.proj j) (∫ x,
        ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ⟪v, (h x).1⟫) • (h x).1 ∂ν)
    rw [hproj]
    simp only [Matrix.mulVec, dotProduct, weightedMomentMatrix_apply]
    have hterm_int : ∀ k : Fin (n + 1),
        Integrable (fun x ↦
          (deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i * ((h x).1 j * (h x).1 k)) * v.ofLp k)
          ν := fun k ↦ by
      refine (integrable_mul_inner_of_unit hH_meas
        (fun x ↦ mem_sphere_zero_iff_norm.mp (h x).2) hdl_int
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) |>.mul_const (v.ofLp k)).congr
        (ae_of_all _ fun x ↦ ?_)
      simp [EuclideanSpace.inner_single_left]
    have hsum_pull : (∑ k : Fin (n + 1),
        (∫ x, deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i * ((h x).1 j * (h x).1 k) ∂ν) *
          v.ofLp k) =
        ∫ x, ∑ k : Fin (n + 1),
          (deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i * ((h x).1 j * (h x).1 k)) *
            v.ofLp k ∂ν := by
      rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
      exact Finset.sum_congr rfl fun k _ ↦ (integral_mul_const _ _).symm
    rw [hsum_pull]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change (∑ k : Fin (n + 1),
        (deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i * ((h x).1 j * (h x).1 k)) * v.ofLp k) =
      ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ⟪v, (h x).1⟫) * (h x).1 j
    rw [EuclideanSpace.inner_eq_star_dotProduct v (h x).1, star_trivial, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set K_int : ℝ := ∫ x, ‖((h x).1 i)⁻¹‖ ∂ν
  have hK_nn : 0 ≤ K_int := integral_nonneg fun _ ↦ norm_nonneg _
  set δ : ℝ := min 1 (ε / (C₂ * K_int + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (n + 1))) hδ_pos] with v hv
  have hv_lt : ‖v‖ < δ := by simpa using hv
  have hv_le1 : ‖v‖ ≤ 1 := hv_lt.le.trans (min_le_left _ _)
  have hint_yv := integrable_transportMap_integrand hh_meas hi_inv_int (y + v)
  have hint_y := integrable_transportMap_integrand hh_meas hi_inv_int y
  have hv_lin_int : Integrable
      (fun x ↦ ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ⟪v, (h x).1⟫) • (h x).1) ν := by
    have hv_meas : Measurable (fun x ↦ ⟪v, (h x).1⟫) :=
      (continuous_const.inner continuous_id).measurable.comp hH_meas
    refine (hdl_int.norm.const_mul ‖v‖).mono'
      ((hdl_int.aestronglyMeasurable.mul hv_meas.aestronglyMeasurable).smul
        hH_meas.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
    have hcs : |⟪v, (h x).1⟫| ≤ ‖v‖ := by simpa [hnorm1] using abs_real_inner_le_norm v (h x).1
    rw [norm_smul, hnorm1, mul_one, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
  have hint_diff : transportMap ν h i (y + v) - transportMap ν h i y - transportDerivCLM ν h i y v =
      ∫ x, (((transportTau ⟪y + v, (h x).1⟫ / (h x).1 i) • (h x).1 -
        (transportTau ⟪y, (h x).1⟫ / (h x).1 i) • (h x).1) -
        ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ⟪v, (h x).1⟫) • (h x).1) ∂ν := by
    have hdiff_sub : Integrable
        (fun x ↦ (transportTau ⟪y + v, (h x).1⟫ / (h x).1 i) • (h x).1 -
          (transportTau ⟪y, (h x).1⟫ / (h x).1 i) • (h x).1) ν := hint_yv.sub hint_y
    rw [transportMap_def, transportMap_def, hCLM_eq v,
      integral_sub hdiff_sub hv_lin_int, integral_sub hint_yv hint_y]
  rw [hint_diff]
  calc ‖∫ x, (((transportTau ⟪y + v, (h x).1⟫ / (h x).1 i) • (h x).1 -
          (transportTau ⟪y, (h x).1⟫ / (h x).1 i) • (h x).1) -
          ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ⟪v, (h x).1⟫) • (h x).1) ∂ν‖
      ≤ ∫ x, ‖(((transportTau ⟪y + v, (h x).1⟫ / (h x).1 i) • (h x).1 -
          (transportTau ⟪y, (h x).1⟫ / (h x).1 i) • (h x).1) -
          ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ⟪v, (h x).1⟫) • (h x).1)‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, (C₂ * ‖v‖ ^ 2) * ‖((h x).1 i)⁻¹‖ ∂ν := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hi_inv_int.norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
        have hsmul_eq : (((transportTau ⟪y + v, (h x).1⟫ / (h x).1 i) • (h x).1 -
            (transportTau ⟪y, (h x).1⟫ / (h x).1 i) • (h x).1) -
            ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ⟪v, (h x).1⟫) • (h x).1) =
            ((transportTau ⟪y + v, (h x).1⟫ - transportTau ⟪y, (h x).1⟫ -
              (⟪y + v, (h x).1⟫ - ⟪y, (h x).1⟫) * deriv transportTau ⟪y, (h x).1⟫) *
              ((h x).1 i)⁻¹) • (h x).1 := by
          rw [← sub_smul, ← sub_smul, inner_add_left, add_sub_cancel_left]
          congr 1
          ring
        rw [hsmul_eq, norm_smul, hnorm1, mul_one, norm_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have ha_mem : ⟪y, (h x).1⟫ ∈ Icc (-R) R := by
          have h1 := abs_real_inner_le_norm y (h x).1
          rw [hnorm1, mul_one, abs_le] at h1
          exact ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩
        have hb_mem : ⟪y + v, (h x).1⟫ ∈ Icc (-R) R := by
          have h1 := abs_real_inner_le_norm (y + v) (h x).1
          have h2 : ‖y + v‖ ≤ R := (norm_add_le y v).trans (by dsimp [R]; linarith)
          rw [hnorm1, mul_one, abs_le] at h1
          exact ⟨by linarith, by linarith⟩
        have hv_cs : |⟪y + v, (h x).1⟫ - ⟪y, (h x).1⟫| ≤ ‖v‖ := by
          rw [inner_add_left, add_sub_cancel_left]
          simpa [hnorm1] using abs_real_inner_le_norm v (h x).1
        exact (hquad_taylor _ _ ha_mem hb_mem).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv_cs 2) hC₂_nn)
    _ = C₂ * K_int * ‖v‖ ^ 2 := by
        rw [integral_const_mul]
        dsimp [K_int]; ring
    _ ≤ ε * ‖v‖ := by
        have hv_bound : ‖v‖ ≤ ε / (C₂ * K_int + 1) := hv_lt.le.trans (min_le_right _ _)
        have h1 : (C₂ * K_int + 1) * ‖v‖ ≤ ε := by
          rw [mul_comm]
          rwa [le_div_iff₀ (by positivity)] at hv_bound
        nlinarith [norm_nonneg v]

/-- Global injectivity of `transportMap ν h i` when $h$ is a measurable isotropic embedding with
$h_i > 0$ on $\mathrm{supp}(\nu)$ and $h_i^{-1} \in L^1(\nu)$. -/
theorem injective_transportMap {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh : IsMeasurableIsotropicEmbedding ν h) {i : Fin (n + 1)}
    (hi_pos : ∀ x ∈ ν.support, 0 < (h x).1 i)
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν) :
    Function.Injective (transportMap ν h i) := by
  have : IsFiniteMeasure ν := hh.measure_univ.1
  intro y₁ y₂ heq
  by_contra hne
  let v : EuclideanSpace ℝ (Fin (n + 1)) := y₂ - y₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hint1 := integrable_transportMap_integrand hh.1 hi_inv_int y₁
  have hint2 := integrable_transportMap_integrand hh.1 hi_inv_int y₂
  have hdiff0 : transportMap ν h i y₂ - transportMap ν h i y₁ = 0 := sub_eq_zero.mpr heq.symm
  have hinner0 : ⟪v, transportMap ν h i y₂ - transportMap ν h i y₁⟫ = 0 := by
    rw [hdiff0, inner_zero_right]
  rw [transportMap_def, transportMap_def, ← integral_sub hint2 hint1] at hinner0
  have hclm_inner : ⟪v, ∫ x, ((transportTau ⟪y₂, (h x).1⟫ / (h x).1 i) • (h x).1 -
      (transportTau ⟪y₁, (h x).1⟫ / (h x).1 i) • (h x).1) ∂ν⟫ =
      ∫ x, ⟪v, (transportTau ⟪y₂, (h x).1⟫ / (h x).1 i) • (h x).1 -
        (transportTau ⟪y₁, (h x).1⟫ / (h x).1 i) • (h x).1⟫ ∂ν := by
    let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := innerSL ℝ v
    exact (L.integral_comp_comm (hint2.sub hint1)).symm
  rw [hclm_inner] at hinner0
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ⟪v, (transportTau ⟪y₂, (h x).1⟫ / (h x).1 i) • (h x).1 -
      (transportTau ⟪y₁, (h x).1⟫ / (h x).1 i) • (h x).1⟫
  have hg_int : Integrable g ν :=
    (innerSL ℝ v : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).integrable_comp (hint2.sub hint1)
  have hg_eq : ∀ x, g x =
      ((transportTau ⟪y₂, (h x).1⟫ - transportTau ⟪y₁, (h x).1⟫) / (h x).1 i) *
        (⟪y₂, (h x).1⟫ - ⟪y₁, (h x).1⟫) := fun x ↦ by
    dsimp [g, v]
    rw [← sub_smul, real_inner_smul_right, inner_sub_left]
    ring
  have hg_nn : 0 ≤ᶠ[ae ν] g := by
    filter_upwards [ν.support_mem_ae] with x hx
    rw [hg_eq x]
    have hmono : 0 ≤ (transportTau ⟪y₂, (h x).1⟫ - transportTau ⟪y₁, (h x).1⟫) *
        (⟪y₂, (h x).1⟫ - ⟪y₁, (h x).1⟫) := by
      rcases le_total ⟪y₁, (h x).1⟫ ⟪y₂, (h x).1⟫ with hle | hge
      · exact mul_nonneg (sub_nonneg.mpr (strictMono_transportTau.monotone hle))
          (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (strictMono_transportTau.monotone hge)) (sub_nonpos.mpr hge)
    have hpos_i : 0 < (h x).1 i := hi_pos x hx
    rw [div_mul_eq_mul_div]
    exact div_nonneg hmono hpos_i.le
  have hgz : g =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hinner0
  have hae_orth : ∀ᵐ x ∂ν, ⟪v, (h x).1⟫ = 0 := by
    filter_upwards [hgz, ν.support_mem_ae] with x hxg0 hx_supp
    dsimp [Pi.zero_apply] at hxg0
    rw [hg_eq x] at hxg0
    by_contra hne_in
    have hdiff_ne : ⟪y₂, (h x).1⟫ - ⟪y₁, (h x).1⟫ ≠ 0 := by
      rwa [← inner_sub_left]
    have htau_ne : transportTau ⟪y₂, (h x).1⟫ - transportTau ⟪y₁, (h x).1⟫ ≠ 0 :=
      sub_ne_zero.mpr fun h_eq ↦ hdiff_ne (sub_eq_zero.mpr (strictMono_transportTau.injective h_eq))
    have hdiv_ne : (transportTau ⟪y₂, (h x).1⟫ - transportTau ⟪y₁, (h x).1⟫) / (h x).1 i ≠ 0 :=
      div_ne_zero htau_ne (hi_pos x hx_supp).ne'
    exact mul_ne_zero hdiv_ne hdiff_ne hxg0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : EuclideanSpace ℝ (Fin (n + 1)) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hiso_u := hh.2 ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩
  have hae0 : (fun x ↦ |⟪u, (h x).1⟫| ^ 2) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae_orth] with x hx0
    dsimp [u]
    rw [real_inner_smul_left, hx0, mul_zero, abs_zero, zero_pow two_ne_zero]
  rw [integral_congr_ae hae0, integral_const, smul_zero] at hiso_u
  norm_num at hiso_u

/-! ### 2. Proof of Lemma 5.3 and equality rigidity -/

/-- $L_0$-vs-$L_2$ logarithmic Jensen bound (`\label{In.1.1}`, `L758--764`): for any measurable
isotropic embedding $h : \mathbb{R}^n \to S^n$ with $h_i > 0$ on $\mathrm{supp}(\nu)$ and
$h_i^{-1} \in L^1(\nu)$, we have $\log h_i \in L^1(\nu)$ and
$$\int_{\mathbb{R}^n} \log h_i(x) \, \mathrm{d}\nu(x) \le
  -\frac{n + 1}{2} \log(n + 1),$$
with equality iff $h_i(x) = (n + 1)^{-1/2}$ $\nu$-almost everywhere. -/
private lemma integral_log_coord_le_and_eq_iff {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh : IsMeasurableIsotropicEmbedding ν h) {i : Fin (n + 1)}
    (hi_pos : ∀ x ∈ ν.support, 0 < (h x).1 i)
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν) :
    Integrable (fun x ↦ Real.log ((h x).1 i)) ν ∧
      ∫ x, Real.log ((h x).1 i) ∂ν ≤ -(((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1) ∧
      (∫ x, Real.log ((h x).1 i) ∂ν = -(((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1) ↔
        ∀ᵐ x ∂ν, (h x).1 i = (Real.sqrt ((n : ℝ) + 1))⁻¹) := by
  obtain ⟨hfin, hmass⟩ := hh.measure_univ
  have hmass_real : ν.real Set.univ = (n : ℝ) + 1 := by
    rw [measureReal_def, hmass, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
  have hH_meas : Measurable (fun x ↦ (h x).1) := continuous_subtype_val.measurable.comp hh.1
  have hi_meas : Measurable (fun x ↦ (h x).1 i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp hH_meas
  have hlog_int : Integrable (fun x ↦ Real.log ((h x).1 i)) ν := by
    refine hi_inv_int.norm.mono' (Real.measurable_log.comp hi_meas).aestronglyMeasurable ?_
    filter_upwards [ν.support_mem_ae] with x hx
    have hpos : 0 < (h x).1 i := hi_pos x hx
    have hle1 : (h x).1 i ≤ 1 := by
      have h1 : |(h x).1 i| ≤ ‖(h x).1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h x).1 i
      rw [mem_sphere_zero_iff_norm.mp (h x).2] at h1
      exact le_of_abs_le h1
    have hlog_nonpos : Real.log ((h x).1 i) ≤ 0 := Real.log_nonpos hpos.le hle1
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos, ← Real.log_inv,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)]
  -- Isotropy gives `∫ ((h x).1 i)^2 ∂ν = 1`
  have hsq_eq1 : ∫ x, ((h x).1 i) ^ 2 ∂ν = 1 := by
    have hd := hh.2 ⟨EuclideanSpace.single i 1,
      by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    simpa [EuclideanSpace.inner_single_left, sq_abs] using hd
  have hsq_int : Integrable (fun x ↦ ((h x).1 i) ^ 2) ν := by
    by_contra hnot; rw [integral_undef hnot] at hsq_eq1; norm_num at hsq_eq1
  -- Pointwise discrepancy `D x := (n + 1) * (h x).1 i ^ 2 - 1 - 2 * log ((h x).1 i * √(n + 1))`
  set sN : ℝ := Real.sqrt ((n : ℝ) + 1)
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr (by positivity)
  have hsN_sq : sN ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ((n : ℝ) + 1) * ((h x).1 i) ^ 2 - 1 - 2 * Real.log ((h x).1 i) - Real.log ((n : ℝ) + 1)
  have hD_int : Integrable D ν :=
    (((hsq_int.const_mul ((n : ℝ) + 1)).sub (integrable_const 1)).sub
      (hlog_int.const_mul 2)).sub (integrable_const _)
  have hD_nn : 0 ≤ᶠ[ae ν] D := by
    filter_upwards [ν.support_mem_ae] with x hx
    have hpos : 0 < (h x).1 i := hi_pos x hx
    have hu2_pos : 0 < ((n : ℝ) + 1) * ((h x).1 i) ^ 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos hu2_pos
    rw [Real.log_mul (by positivity) (pow_pos hpos 2).ne', Real.log_pow] at hlog
    dsimp [D]
    push_cast at hlog
    linarith
  have hD_integral : ∫ x, D x ∂ν =
      -2 * ∫ x, Real.log ((h x).1 i) ∂ν - ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
    have h1 : Integrable (fun x ↦ ((n : ℝ) + 1) * ((h x).1 i) ^ 2 - 1) ν :=
      (hsq_int.const_mul _).sub (integrable_const 1)
    have h2 : Integrable
        (fun x ↦ ((n : ℝ) + 1) * ((h x).1 i) ^ 2 - 1 - 2 * Real.log ((h x).1 i)) ν :=
      h1.sub (hlog_int.const_mul 2)
    dsimp only [D]
    rw [integral_sub h2 (integrable_const _), integral_sub h1 (hlog_int.const_mul 2),
      integral_sub (hsq_int.const_mul _) (integrable_const 1),
      integral_const_mul, integral_const_mul, hsq_eq1,
      integral_const, integral_const, smul_eq_mul, smul_eq_mul, hmass_real]
    ring
  have hD_int_nn : 0 ≤ ∫ x, D x ∂ν := integral_nonneg_of_ae hD_nn
  have hineq : ∫ x, Real.log ((h x).1 i) ∂ν ≤ -(((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1) := by
    linarith
  refine ⟨hlog_int, hineq, ?_⟩
  constructor
  · intro heq
    have hD0 : ∫ x, D x ∂ν = 0 := by linarith
    have hae0 : D =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hD_nn hD_int).mp hD0
    filter_upwards [hae0, ν.support_mem_ae] with x hx0 hx_supp
    dsimp [Pi.zero_apply, D] at hx0
    have hpos : 0 < (h x).1 i := hi_pos x hx_supp
    set u : ℝ := ((n : ℝ) + 1) * ((h x).1 i) ^ 2
    have hu_pos : 0 < u := by positivity
    have hlog_u : Real.log u = Real.log ((n : ℝ) + 1) + 2 * Real.log ((h x).1 i) := by
      dsimp [u]
      rw [Real.log_mul (by positivity) (pow_pos hpos 2).ne', Real.log_pow]
      push_cast; ring
    have hu1 : u = 1 := by
      by_contra hne1
      have hlt := Real.log_lt_sub_one_of_pos hu_pos hne1
      linarith
    have hsq_inv : ((h x).1 i) ^ 2 = (sN⁻¹) ^ 2 := by
      rw [inv_pow, hsN_sq]
      exact (inv_eq_of_mul_eq_one_right (by dsimp [u] at hu1; exact hu1)).symm
    exact (sq_eq_sq₀ hpos.le (inv_nonneg.mpr hsN_pos.le)).mp hsq_inv
  · intro hae_eq
    have hlog_ae : (fun x ↦ Real.log ((h x).1 i)) =ᵐ[ν]
        fun _ ↦ -(1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) := by
      filter_upwards [hae_eq] with x hx
      rw [hx]
      dsimp [sN]
      rw [Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
      ring
    rw [integral_congr_ae hlog_ae, integral_const, smul_eq_mul, hmass_real]
    ring

/-- Pointwise Jacobian lower bound (`L782--784`) for `transportMap`:
$$\exp(-\|y\|^2) \le \left(\frac{\pi}{n + 1}\right)^{(n+1)/2}
  \det(d T(y)) \exp(-(T y)_i).$$ -/
lemma pointwise_jacobian_bound {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh : IsMeasurableIsotropicEmbedding ν h) {i : Fin (n + 1)}
    (hi_pos : ∀ x ∈ ν.support, 0 < (h x).1 i)
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    0 < (transportDerivCLM ν h i y).det ∧
      Real.exp (-‖y‖ ^ 2) ≤
        (Real.pi / ((n : ℝ) + 1)) ^ (((n : ℝ) + 1) / 2) *
          (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i) ∧
      (Real.exp (-‖y‖ ^ 2) =
          (Real.pi / ((n : ℝ) + 1)) ^ (((n : ℝ) + 1) / 2) *
            (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i) ↔
        (∀ᵐ x ∂ν, (h x).1 i = (Real.sqrt ((n : ℝ) + 1))⁻¹) ∧
          (weightedMomentMatrix (ν.map h) Subtype.val
            (fun u ↦ Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫)).det =
          Real.exp (∫ u, Real.log (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫)
            ∂(ν.map h))) := by
  obtain ⟨hfin, hmass⟩ := hh.measure_univ
  have hmass_real : ν.real Set.univ = (n : ℝ) + 1 := by
    rw [measureReal_def, hmass, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
  have hH_meas : Measurable (fun x ↦ (h x).1) := continuous_subtype_val.measurable.comp hh.1
  -- Isotropy `∫ |⟪y, h(x)⟫|^2 dν = ‖y‖^2` (`\label{In.1}`, `L754`)
  have hiso_norm : ∫ x, |⟪y, (h x).1⟫| ^ 2 ∂ν = ‖y‖ ^ 2 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : EuclideanSpace ℝ (Fin (n + 1)) := ‖y‖⁻¹ • y
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hu := hh.2 ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩
      have heq : (fun x ↦ |⟪y, (h x).1⟫| ^ 2) =
          fun x ↦ ‖y‖ ^ 2 * |⟪u, (h x).1⟫| ^ 2 := by
        ext x
        dsimp [u]
        rw [real_inner_smul_left, abs_mul, mul_pow, abs_of_pos (inv_pos.mpr hy_pos),
          inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_pos hy_pos 2).ne', one_mul]
      rw [heq, integral_const_mul, hu, mul_one]
  have hiso_int : Integrable (fun x ↦ |⟪y, (h x).1⟫| ^ 2) ν := by
    have hm : Measurable (fun x ↦ |⟪y, (h x).1⟫| ^ 2) :=
      (((continuous_abs.comp (continuous_const.inner continuous_id)).measurable).comp
        hH_meas).pow_const 2
    refine (integrable_const (‖y‖ ^ 2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
    have hcs : |⟪y, (h x).1⟫| ≤ ‖y‖ := by simpa [hnorm1] using abs_real_inner_le_norm y (h x).1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  -- Coordinate `i` of `transportMap`: `(transportMap ν h i y) i = ∫ transportTau ⟪y, (h x).1⟫ ∂ν`
  have hTi : (transportMap ν h i y) i = ∫ x, transportTau ⟪y, (h x).1⟫ ∂ν := by
    have hint_T := integrable_transportMap_integrand hh.1 hi_inv_int y
    have hproj := ((EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).integral_comp_comm hint_T).symm
    rw [transportMap_def]
    change (EuclideanSpace.proj i) (∫ x, (transportTau ⟪y, (h x).1⟫ / (h x).1 i) • (h x).1 ∂ν) = _
    rw [hproj]
    refine integral_congr_ae ?_
    filter_upwards [ν.support_mem_ae] with x hx
    change (transportTau ⟪y, (h x).1⟫ / (h x).1 i) * (h x).1 i = transportTau ⟪y, (h x).1⟫
    exact div_mul_cancel₀ _ (hi_pos x hx).ne'
  have htau_int : Integrable (fun x ↦ transportTau ⟪y, (h x).1⟫) ν := by
    have hm : Measurable (fun x ↦ transportTau ⟪y, (h x).1⟫) :=
      continuous_transportTau_and_derivs.1.measurable.comp
        ((continuous_const.inner continuous_id).measurable.comp hH_meas)
    refine (integrable_const (transportTau ‖y‖)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
    have hcs : ⟪y, (h x).1⟫ ≤ ‖y‖ :=
      le_of_abs_le (by simpa [hnorm1] using abs_real_inner_le_norm y (h x).1)
    rw [Real.norm_eq_abs, abs_of_pos (transportTau_pos _)]
    exact strictMono_transportTau.monotone hcs
  -- Modify weight `l` off `ν.support` to be positive everywhere for `ball_barthe_measurable`
  obtain ⟨hlog_hi_int, hlog_hi_le, hlog_hi_eq_iff⟩ :=
    integral_log_coord_le_and_eq_iff hh hi_pos hi_inv_int
  let l_raw : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i
  let l_pos : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ if 0 < (h x).1 i then deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i else 1
  have hl_ae : l_pos =ᵐ[ν] l_raw := by
    filter_upwards [ν.support_mem_ae] with x hx
    simp [l_pos, l_raw, hi_pos x hx]
  have hl_strict_pos : ∀ x, 0 < l_pos x := fun x ↦ by
    dsimp [l_pos]
    split_ifs with hp
    · exact div_pos (deriv_transportTau_eq_and_pos _).2 hp
    · exact zero_lt_one
  have hl_raw_int : Integrable l_raw ν := integrable_deriv_div_coord hh.1 hi_inv_int y
  have hl_pos_int : Integrable l_pos ν := hl_raw_int.congr hl_ae.symm
  have hlog_tau'_int : Integrable (fun x ↦ Real.log (deriv transportTau ⟪y, (h x).1⟫)) ν := by
    have hm : Measurable (fun x ↦ Real.log (deriv transportTau ⟪y, (h x).1⟫)) :=
      (continuous_transportTau_and_derivs.2.1.log
        fun t ↦ (deriv_transportTau_eq_and_pos t).2.ne').measurable.comp
        ((continuous_const.inner continuous_id).measurable.comp hH_meas)
    set R := ‖y‖
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
      (continuous_transportTau_and_derivs.2.1.log
        fun t ↦ (deriv_transportTau_eq_and_pos t).2.ne').continuousOn
    refine (integrable_const (max B 0)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
    have hcs := abs_real_inner_le_norm y (h x).1
    rw [hnorm1, mul_one, abs_le] at hcs
    exact (hB _ hcs).trans (le_max_left _ _)
  have hlog_l_ae : (fun x ↦ Real.log (l_pos x)) =ᵐ[ν]
      fun x ↦ Real.log (deriv transportTau ⟪y, (h x).1⟫) - Real.log ((h x).1 i) := by
    filter_upwards [ν.support_mem_ae] with x hx
    have hp := hi_pos x hx
    simp only [l_pos, hp, ↓reduceIte]
    exact Real.log_div (deriv_transportTau_eq_and_pos _).2.ne' hp.ne'
  have hlog_l_int : Integrable (fun x ↦ Real.log (l_pos x)) ν :=
    (hlog_tau'_int.sub hlog_hi_int).congr hlog_l_ae.symm
  have hmat_eq : weightedMomentMatrix ν (fun x ↦ (h x).1) l_raw =
      weightedMomentMatrix ν (fun x ↦ (h x).1) l_pos := by
    ext j k
    rw [weightedMomentMatrix_apply, weightedMomentMatrix_apply]
    refine integral_congr_ae ?_
    filter_upwards [hl_ae] with x hx
    rw [hx]
  have hbb := ball_barthe_measurable hH_meas
    (fun x ↦ mem_sphere_zero_iff_norm.mp (h x).2)
    (fun u hu ↦ hh.2 ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩)
    hl_strict_pos hl_pos_int hlog_l_int
  rw [← hmat_eq, ← det_transportDerivCLM] at hbb
  -- Pointwise ODE identity `(5.5)` (`\label{eq.1}`, `L749`) integrated over `ν`
  have hode_int : -‖y‖ ^ 2 =
      ((n : ℝ) + 1) * Real.log (Real.sqrt Real.pi) - (transportMap ν h i y) i +
        ∫ x, Real.log (l_pos x) ∂ν + ∫ x, Real.log ((h x).1 i) ∂ν := by
    have hae_ode : (fun x ↦ -(|⟪y, (h x).1⟫| ^ 2)) =ᵐ[ν]
        fun x ↦ Real.log (Real.sqrt Real.pi) - transportTau ⟪y, (h x).1⟫ +
          Real.log (l_pos x) + Real.log ((h x).1 i) := by
      filter_upwards [hlog_l_ae] with x hx
      rw [hx, sq_abs]
      have hode := neg_transportTau_add_log_deriv ⟪y, (h x).1⟫
      linarith
    have hint_lhs : ∫ x, -(|⟪y, (h x).1⟫| ^ 2) ∂ν = -‖y‖ ^ 2 := by
      rw [integral_neg, hiso_norm]
    have hs1 : Integrable (fun x ↦ Real.log (Real.sqrt Real.pi) - transportTau ⟪y, (h x).1⟫) ν :=
      (integrable_const _).sub htau_int
    have hs2 : Integrable
        (fun x ↦ Real.log (Real.sqrt Real.pi) - transportTau ⟪y, (h x).1⟫ + Real.log (l_pos x)) ν :=
      hs1.add hlog_l_int
    rw [← hint_lhs, integral_congr_ae hae_ode,
      integral_add hs2 hlog_hi_int, integral_add hs1 hlog_l_int,
      integral_sub (integrable_const _) htau_int,
      integral_const, smul_eq_mul, hmass_real, hTi]
  have hpi_pow : Real.exp (((n : ℝ) + 1) * Real.log (Real.sqrt Real.pi) -
      (((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1)) =
      (Real.pi / ((n : ℝ) + 1)) ^ (((n : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow Real.pi_pos,
      show ((n : ℝ) + 1) * (1 / 2 * Real.log Real.pi) -
          (((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1) =
        (((n : ℝ) + 1) / 2) * (Real.log Real.pi - Real.log ((n : ℝ) + 1)) by ring,
      ← Real.log_div Real.pi_pos.ne' (by positivity),
      mul_comm, ← Real.rpow_def_of_pos (div_pos Real.pi_pos (by positivity))]
  have hexp_le : Real.exp (-‖y‖ ^ 2) ≤
      (Real.pi / ((n : ℝ) + 1)) ^ (((n : ℝ) + 1) / 2) *
        (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i) := by
    have hsum_le : -‖y‖ ^ 2 ≤
        (((n : ℝ) + 1) * Real.log (Real.sqrt Real.pi) -
          (((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1)) +
          Real.log ((transportDerivCLM ν h i y).det) + (-(transportMap ν h i y) i) := by
      have hbb_log : ∫ x, Real.log (l_pos x) ∂ν ≤ Real.log ((transportDerivCLM ν h i y).det) := by
        rw [← Real.log_exp (∫ x, Real.log (l_pos x) ∂ν)]
        exact Real.log_le_log (Real.exp_pos _) hbb.2
      linarith [hode_int, hlog_hi_le, hbb_log]
    calc Real.exp (-‖y‖ ^ 2)
        ≤ Real.exp ((((n : ℝ) + 1) * Real.log (Real.sqrt Real.pi) -
            (((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1)) +
            Real.log ((transportDerivCLM ν h i y).det) + (-(transportMap ν h i y) i)) :=
          Real.exp_le_exp.mpr hsum_le
      _ = (Real.pi / ((n : ℝ) + 1)) ^ (((n : ℝ) + 1) / 2) *
            (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i) := by
          rw [Real.exp_add, Real.exp_add, hpi_pow, Real.exp_log hbb.1]
  refine ⟨hbb.1, hexp_le, ?_⟩
  -- Equality characterization: both `hlog_hi_le` and `hbb.2` must hold with equality!
  have hbb_log : ∫ x, Real.log (l_pos x) ∂ν ≤ Real.log ((transportDerivCLM ν h i y).det) := by
    rw [← Real.log_exp (∫ x, Real.log (l_pos x) ∂ν)]
    exact Real.log_le_log (Real.exp_pos _) hbb.2
  constructor
  · intro heq_pt
    have hlog_rhs : Real.exp ((((n : ℝ) + 1) * Real.log (Real.sqrt Real.pi) -
          (((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1)) +
          Real.log ((transportDerivCLM ν h i y).det) + (-(transportMap ν h i y) i)) =
        Real.exp (-‖y‖ ^ 2) := by
      rw [Real.exp_add, Real.exp_add, hpi_pow, Real.exp_log hbb.1, ← heq_pt]
    have hexp_arg_eq := Real.exp_injective hlog_rhs
    have hhi_eq : ∫ x, Real.log ((h x).1 i) ∂ν =
        -(((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1) := by linarith
    have hdet_log_eq : ∫ x, Real.log (l_pos x) ∂ν =
        Real.log ((transportDerivCLM ν h i y).det) := by linarith
    have hae_const := hlog_hi_eq_iff.mp hhi_eq
    refine ⟨hae_const, ?_⟩
    -- Identify both sides on `ν.map h` using `(h x).1 i = (√(n + 1))⁻¹` `ν`-a.e.
    have hl_const_ae : l_pos =ᵐ[ν]
        fun x ↦ Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (h x).1⟫ := by
      filter_upwards [hl_ae, hae_const] with x hx1 hx2
      rw [hx1]
      dsimp [l_raw]
      rw [hx2, div_inv_eq_mul, mul_comm]
    have hmat_map : weightedMomentMatrix (ν.map h) Subtype.val
        (fun u ↦ Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫) =
        weightedMomentMatrix ν (fun x ↦ (h x).1) l_pos := by
      ext j k
      rw [weightedMomentMatrix_apply, weightedMomentMatrix_apply]
      have hcont_jk : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫) * (u.1 j * u.1 k)) :=
        (continuous_const.mul
          (continuous_transportTau_and_derivs.2.1.comp
            (continuous_const.inner continuous_subtype_val))).mul
          (((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).mul
            ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val))
      rw [integral_map hh.1.aemeasurable hcont_jk.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hl_const_ae] with x hx
      rw [hx]
    have hlog_map : ∫ u, Real.log (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫)
        ∂(ν.map h) = ∫ x, Real.log (l_pos x) ∂ν := by
      have hcont_log : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          Real.log (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫)) :=
        (continuous_const.mul
          (continuous_transportTau_and_derivs.2.1.comp
            (continuous_const.inner continuous_subtype_val))).log
          fun u ↦ (mul_pos (Real.sqrt_pos.mpr (by positivity))
            (deriv_transportTau_eq_and_pos _).2).ne'
      rw [integral_map hh.1.aemeasurable hcont_log.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hl_const_ae] with x hx
      rw [hx]
    rw [hmat_map, ← hmat_eq, ← det_transportDerivCLM, hlog_map, hdet_log_eq,
      Real.exp_log hbb.1]
  · rintro ⟨hae_const, hdet_map_eq⟩
    have hhi_eq : ∫ x, Real.log ((h x).1 i) ∂ν =
        -(((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1) := hlog_hi_eq_iff.mpr hae_const
    have hl_const_ae : l_pos =ᵐ[ν]
        fun x ↦ Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (h x).1⟫ := by
      filter_upwards [hl_ae, hae_const] with x hx1 hx2
      rw [hx1]; dsimp [l_raw]; rw [hx2, div_inv_eq_mul, mul_comm]
    have hmat_map : weightedMomentMatrix (ν.map h) Subtype.val
        (fun u ↦ Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫) =
        weightedMomentMatrix ν (fun x ↦ (h x).1) l_pos := by
      ext j k
      rw [weightedMomentMatrix_apply, weightedMomentMatrix_apply]
      have hcont_jk : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫) * (u.1 j * u.1 k)) :=
        (continuous_const.mul
          (continuous_transportTau_and_derivs.2.1.comp
            (continuous_const.inner continuous_subtype_val))).mul
          (((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).mul
            ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val))
      rw [integral_map hh.1.aemeasurable hcont_jk.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hl_const_ae] with x hx; rw [hx]
    have hlog_map : ∫ u, Real.log (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫)
        ∂(ν.map h) = ∫ x, Real.log (l_pos x) ∂ν := by
      have hcont_log : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          Real.log (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫)) :=
        (continuous_const.mul
          (continuous_transportTau_and_derivs.2.1.comp
            (continuous_const.inner continuous_subtype_val))).log
          fun u ↦ (mul_pos (Real.sqrt_pos.mpr (by positivity))
            (deriv_transportTau_eq_and_pos _).2).ne'
      rw [integral_map hh.1.aemeasurable hcont_log.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hl_const_ae] with x hx; rw [hx]
    rw [hmat_map, ← hmat_eq, ← det_transportDerivCLM, hlog_map] at hdet_map_eq
    calc Real.exp (-‖y‖ ^ 2)
        = Real.exp ((((n : ℝ) + 1) * Real.log (Real.sqrt Real.pi) -
            (((n : ℝ) + 1) / 2) * Real.log ((n : ℝ) + 1)) +
            ∫ x, Real.log (l_pos x) ∂ν + (-(transportMap ν h i y) i)) := by
          congr 1; linarith [hode_int, hhi_eq]
      _ = (Real.pi / ((n : ℝ) + 1)) ^ (((n : ℝ) + 1) / 2) *
            (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i) := by
          rw [Real.exp_add, Real.exp_add, hpi_pow, ← hdet_map_eq]

/-- **Lemma 5.3** (`\label{Le.key}`, extended-real `lintegral` form): for any
measurable isotropic embedding $h : \mathbb{R}^n \to S^n$ of $(\mathbb{R}^n, \nu)$ with
$h_i(x) > 0$ on $\mathrm{supp}(\nu)$ and $h_i^{-1} \in L^1(\nu)$, the image
$T(\mathbb{R}^{n+1})$ is Borel measurable and
$$\mathrm{ofReal}\!\left((n + 1)^{(n+1)/2}\right) \le
  \int_{T(\mathbb{R}^{n+1})}^- \mathrm{ofReal}(e^{-z_i}) \, \mathrm{d}z.$$ -/
theorem lemma_5_3_lintegral {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh : IsMeasurableIsotropicEmbedding ν h) {i : Fin (n + 1)}
    (hi_pos : ∀ x ∈ ν.support, 0 < (h x).1 i)
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν) :
    MeasurableSet (Set.range (transportMap ν h i)) ∧
      ENNReal.ofReal (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ≤
        ∫⁻ z in Set.range (transportMap ν h i), ENNReal.ofReal (Real.exp (-z i)) := by
  have : IsFiniteMeasure ν := hh.measure_univ.1
  have hfderiv : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      HasFDerivWithinAt (transportMap ν h i) (transportDerivCLM ν h i y) Set.univ y :=
    fun y _ ↦ (hasFDerivAt_transportMap hh.1 hi_inv_int y).hasFDerivWithinAt
  have hinj : InjOn (transportMap ν h i) Set.univ :=
    (injective_transportMap hh hi_pos hi_inv_int).injOn
  have hmeas_range : MeasurableSet (Set.range (transportMap ν h i)) := by
    rw [← image_univ]
    exact measurable_image_of_fderivWithin MeasurableSet.univ hfderiv hinj
  refine ⟨hmeas_range, ?_⟩
  rw [← image_univ, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    hfderiv hinj, Measure.restrict_univ]
  -- Evaluate `∫_{ℝ^{n+1}} e^{-‖y‖^2} dy = π^((n+1)/2)` via `totalMass_exp_neg_posDef`
  have hgauss := totalMass_exp_neg_posDef (Matrix.PosDef.one :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).PosDef)
  have hquad1 : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (-dotProduct y.ofLp ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ y.ofLp))) =
      fun y ↦ Real.exp (-‖y‖ ^ 2) := by
    ext y
    rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
  rw [hquad1, Matrix.det_one, Real.sqrt_one, div_one, Nat.cast_add, Nat.cast_one] at hgauss
  set c_fac : ℝ := (Real.pi / ((n : ℝ) + 1)) ^ (((n : ℝ) + 1) / 2)
  have hc_pos : 0 < c_fac := Real.rpow_pos_of_pos (div_pos Real.pi_pos (by positivity)) _
  have hgauss_lint : (∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)),
      ENNReal.ofReal (Real.exp (-‖y‖ ^ 2))) =
      ENNReal.ofReal (Real.pi ^ (((n : ℝ) + 1) / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgauss.1
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), ← totalMass_def, hgauss.2]
  have hpt_le : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)) ≤
        ENNReal.ofReal c_fac *
          (ENNReal.ofReal |(transportDerivCLM ν h i y).det| *
            ENNReal.ofReal (Real.exp (-(transportMap ν h i y) i))) := by
    intro y
    obtain ⟨hdet_pos, hle, _⟩ := pointwise_jacobian_bound hh hi_pos hi_inv_int y
    rw [abs_of_pos hdet_pos, ← ENNReal.ofReal_mul hdet_pos.le,
      ← ENNReal.ofReal_mul hc_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [c_fac, mul_assoc] using hle
  have hmul_le : ENNReal.ofReal (Real.pi ^ (((n : ℝ) + 1) / 2)) ≤
      ENNReal.ofReal c_fac *
        ∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)),
          ENNReal.ofReal |(transportDerivCLM ν h i y).det| *
            ENNReal.ofReal (Real.exp (-(transportMap ν h i y) i)) := by
    rw [← hgauss_lint, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hpt_le
  have hprod_id : ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * c_fac =
      Real.pi ^ (((n : ℝ) + 1) / 2) := by
    dsimp [c_fac]
    rw [← Real.mul_rpow (by positivity) (div_nonneg Real.pi_pos.le (by positivity)),
      mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]
  have henn_id : ENNReal.ofReal (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) * ENNReal.ofReal c_fac =
      ENNReal.ofReal (Real.pi ^ (((n : ℝ) + 1) / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), hprod_id]
  rw [← henn_id, mul_comm] at hmul_le
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc_pos).ne'
    ENNReal.ofReal_ne_top).mp hmul_le

/-- **Lemma 5.3** (`\label{Le.key}`, real Bochner integral form): if
$e^{-z_i}$ is integrable on $T(\mathbb{R}^{n+1})$, then
$$(n + 1)^{(n+1)/2} \le \int_{T(\mathbb{R}^{n+1})} e^{-z_i} \, \mathrm{d}z.$$ -/
theorem lemma_5_3_inequality {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh : IsMeasurableIsotropicEmbedding ν h) {i : Fin (n + 1)}
    (hi_pos : ∀ x ∈ ν.support, 0 < (h x).1 i)
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν)
    (hint_range : IntegrableOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (-z i))
      (Set.range (transportMap ν h i)) volume) :
    ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) ≤
      ∫ z in Set.range (transportMap ν h i), Real.exp (-z i) := by
  have hlint := (lemma_5_3_lintegral hh hi_pos hi_inv_int).2
  rw [← ofReal_integral_eq_lintegral_ofReal hint_range
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).mp hlint

end Papers.arxiv_2310_12413
