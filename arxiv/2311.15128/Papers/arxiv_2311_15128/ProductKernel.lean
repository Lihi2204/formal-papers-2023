module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Density

/-!
# Order-$\ell$ Kernels, Multivariate Product KDE, and Hölder Density Classes

Formalization under standard Lean axioms of univariate order-$\ell$ smoothing kernels,
$d$-dimensional product kernel density estimators on `EuclideanSpace ℝ (Fin d)`, compactly
supported $\gamma$-Hölder probability densities, smooth bump non-vacuity witnesses, and two
smoothness/positivity obstruction theorems. Note: `main.tex` line 259 defines $\mathcal{H}_\gamma$
with the Hölder inequality restricted to $x_1, x_2 \in \mathrm{supp}(p)$ (which permits
discontinuous indicator densities on bounded domains whose KDE MISE need not decay at
$w^{-2\gamma / (2\gamma + d)}$ for $\gamma > 1$); `IsCompactHolderDensity γ L R` captures the
standard global $C^{\lfloor\gamma\rfloor}$ Hölder regularity on $\mathbb{R}^d$ needed for the
Taylor bias bound at uniform radius $R$ and constant $L$.

## Main declarations

- **Order-$\ell$ kernels & positivity barrier**: `Papers.arxiv_2311_15128.IsOrderKernel`,
  `Papers.arxiv_2311_15128.isOrderKernel_zero_of_isDensityKernel`,
  `Papers.arxiv_2311_15128.isOrderKernel_one_of_isSecondOrderKernel`,
  `Papers.arxiv_2311_15128.not_isOrderKernel_of_isDensityKernel_of_two_le`,
  `Papers.arxiv_2311_15128.isOrderKernel_rectKernel_of_lt_two`,
  `Papers.arxiv_2311_15128.memLp_rectKernel_two`,
  `Papers.arxiv_2311_15128.support_rectKernel_subset`.
- **Multivariate product KDE**: `Papers.arxiv_2311_15128.productScaledKernel`,
  `Papers.arxiv_2311_15128.productKDE`,
  `Papers.arxiv_2311_15128.productKDE_eq_parzenRosenblattKDE`,
  `Papers.arxiv_2311_15128.parzenRosenblattKDE_eq_productKDE`,
  `Papers.arxiv_2311_15128.productKDE_nonneg`,
  `Papers.arxiv_2311_15128.integral_productKDE_eq_one`,
  `Papers.arxiv_2311_15128.isProbabilityMeasure_withDensity_productKDE`.
- **Compact $\gamma$-Hölder densities & support barrier**:
  `Papers.arxiv_2311_15128.IsCompactHolderDensity`,
  `Papers.arxiv_2311_15128.bumpHolderDensity`,
  `Papers.arxiv_2311_15128.exists_isCompactHolderDensity_bumpHolderDensity`,
  `Papers.arxiv_2311_15128.exists_isCompactHolderDensity`,
  `Papers.arxiv_2311_15128.not_exists_continuous_probDensity_bounded_below_on_support`.

## Source correspondence

From `main.tex`:

- Example II.1 (`\label{ex:kde}`, lines
  250–293) and Example IV.1 (line 862): all declarations above.

## Formalization Notes

1. Requiring $K \ge 0$ (`IsDensityKernel K`, line 256) together with order-$\ell$ vanishing moments
   (`\label{ex:kde_kernel_order}`, lines 261–263) is impossible for $\ell \ge 2$ ($\gamma \ge 2$):
   `Papers.arxiv_2311_15128.not_isOrderKernel_of_isDensityKernel_of_two_le`.
2. Combining condition `\eqref{eq:compact_support}` with continuous compactly supported densities on
   Lebesgue $\mathbb{R}^d$ ($d \ge 1$) in Example II.1 (lines 268, 281) and Example IV.1
   (line 862) is impossible (whereas Lemma II.1 at line 215 is measure-general):
   `Papers.arxiv_2311_15128.not_exists_continuous_probDensity_bounded_below_on_support`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2311_15128

/-! ### Order-$\ell$ univariate kernels and the second-moment positivity barrier -/

/-- Order-$\ell$ univariate smoothing kernel: $K \in L^1(\mathbb{R})$ with $\int K = 1$ and
integrable vanishing moments $\int u^j K(u)\,\mathrm{d}u = 0$ for $1 \le j \le \ell$. -/
def IsOrderKernel (K : ℝ → ℝ) (ℓ : ℕ) : Prop :=
  Integrable K volume ∧ ∫ u, K u = 1 ∧
    ∀ j ∈ Finset.Icc 1 ℓ, Integrable (fun u ↦ u ^ j * K u) volume ∧ ∫ u, u ^ j * K u = 0

/-- Unfolding lemma for `IsOrderKernel`. -/
lemma isOrderKernel_def (K : ℝ → ℝ) (ℓ : ℕ) :
    IsOrderKernel K ℓ = (Integrable K volume ∧ ∫ u, K u = 1 ∧
      ∀ j ∈ Finset.Icc 1 ℓ, Integrable (fun u ↦ u ^ j * K u) volume ∧ ∫ u, u ^ j * K u = 0) := rfl

@[simp, grind =]
lemma isOrderKernel_iff {K : ℝ → ℝ} {ℓ : ℕ} :
    IsOrderKernel K ℓ ↔ Integrable K volume ∧ ∫ u, K u = 1 ∧
      ∀ j ∈ Finset.Icc 1 ℓ, Integrable (fun u ↦ u ^ j * K u) volume ∧ ∫ u, u ^ j * K u = 0 :=
  Iff.rfl

/-- Integrability of $u \mapsto u^j K(u)$ for $0 \le j \le \ell$. -/
lemma IsOrderKernel.integrable_pow_mul {K : ℝ → ℝ} {ℓ : ℕ} (hK : IsOrderKernel K ℓ) {j : ℕ}
    (hj : j ≤ ℓ) : Integrable (fun u ↦ u ^ j * K u) volume := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simpa using hK.1
  · exact (hK.2.2 j (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hj0, hj⟩)).1

/-- Vanishing $j$-th moment for $1 \le j \le \ell$. -/
lemma IsOrderKernel.integral_pow_mul_eq_zero {K : ℝ → ℝ} {ℓ : ℕ} (hK : IsOrderKernel K ℓ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) : ∫ u, u ^ j * K u = 0 :=
  (hK.2.2 j (Finset.mem_Icc.mpr ⟨hj1, hjℓ⟩)).2

/-- Monotonicity of `IsOrderKernel` in decreasing moment order. -/
lemma IsOrderKernel.mono {K : ℝ → ℝ} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) (hK : IsOrderKernel K ℓ₂) :
    IsOrderKernel K ℓ₁ :=
  ⟨hK.1, hK.2.1, fun j hj ↦
    hK.2.2 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans h⟩)⟩

/-- Almost-everywhere invariance of `IsOrderKernel` under Lebesgue measure. -/
lemma IsOrderKernel.congr_ae {K₁ K₂ : ℝ → ℝ} {ℓ : ℕ} (hK : IsOrderKernel K₁ ℓ)
    (hae : K₁ =ᵐ[volume] K₂) : IsOrderKernel K₂ ℓ := by
  refine ⟨hK.1.congr hae, (integral_congr_ae hae).symm.trans hK.2.1, fun j hj ↦ ?_⟩
  have hm : (fun u ↦ u ^ j * K₁ u) =ᵐ[volume] fun u ↦ u ^ j * K₂ u :=
    hae.mono fun _ hu ↦ by dsimp; rw [hu]
  exact ⟨(hK.2.2 j hj).1.congr hm, (integral_congr_ae hm).symm.trans (hK.2.2 j hj).2⟩

/-- Characterization of order-$0$ smoothing kernels. -/
@[grind =]
lemma isOrderKernel_zero_iff {K : ℝ → ℝ} :
    IsOrderKernel K 0 ↔ Integrable K volume ∧ ∫ u, K u = 1 := by simp [isOrderKernel_iff]

/-- Every probability density kernel is an order-$0$ smoothing kernel. -/
theorem isOrderKernel_zero_of_isDensityKernel {K : ℝ → ℝ} (hK : IsDensityKernel K) :
    IsOrderKernel K 0 := isOrderKernel_zero_iff.mpr ⟨hK.integrable, hK.integral_eq_one⟩

/-- Every second-order smoothing kernel satisfies `IsOrderKernel K 1`. -/
theorem isOrderKernel_one_of_isSecondOrderKernel {K : ℝ → ℝ} (hK : IsSecondOrderKernel K) :
    IsOrderKernel K 1 := by
  refine ⟨hK.integrable, hK.integral_eq_one, fun j hj ↦ ?_⟩
  obtain rfl : j = 1 := le_antisymm (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1
  simpa using ⟨hK.integrable_id_mul, hK.integral_id_mul_eq_zero⟩

/-- **Higher-order nonnegativity obstruction**: no nonnegative probability density kernel $K$ can
satisfy `IsOrderKernel K ℓ` when $\ell \ge 2$. -/
theorem not_isOrderKernel_of_isDensityKernel_of_two_le {K : ℝ → ℝ} (hK : IsDensityKernel K)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ¬ IsOrderKernel K ℓ := fun hord ↦
  hK.integral_sq_mul_ne_zero (hord.integrable_pow_mul hℓ)
    (hord.integral_pow_mul_eq_zero (by decide) hℓ)

/-- For $0 \le \gamma < 2$, `rectKernel` satisfies `IsOrderKernel rectKernel ⌊γ⌋₊`. -/
theorem isOrderKernel_rectKernel_of_lt_two {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₂ : γ < 2) :
    IsOrderKernel rectKernel ⌊γ⌋₊ :=
  (isOrderKernel_one_of_isSecondOrderKernel isSecondOrderKernel_rectKernel).mono <|
    Nat.lt_succ_iff.mp ((Nat.floor_lt hγ₀).mpr (by norm_cast))

/-- The rectangular kernel `rectKernel` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_rectKernel_two : MemLp rectKernel 2 volume := by
  rw [memLp_two_iff_integrable_sq measurable_rectKernel.aestronglyMeasurable]
  have hsq : (fun u ↦ rectKernel u ^ 2) = (Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ (1 / 4 : ℝ) := by
    ext u; rw [rectKernel_apply]; by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]; norm_num
  exact hsq ▸ continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc

/-- The support of `rectKernel` is contained in $[-1, 1]$. -/
theorem support_rectKernel_subset : Function.support rectKernel ⊆ Set.Icc (-1) 1 := fun _ hu ↦
  Set.support_indicator_subset (by rwa [Function.mem_support, rectKernel_apply] at hu)

/-! ### Multivariate product scaled kernels and product kernel density estimators -/

/-- Multivariate product scaled kernel
$K_{\mathbf{h}}(u) = \bigl(\prod_{i=1}^d h_i^{-1}\bigr) \prod_{i=1}^d K(u_i / h_i)$. -/
def productScaledKernel {d : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∏ i : Fin d, (h i)⁻¹) * ∏ i : Fin d, K (u.ofLp i / h i)

/-- Unfolding lemma for `productScaledKernel`. -/
lemma productScaledKernel_def {d : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ) :
    productScaledKernel K h = fun u ↦ (∏ i : Fin d, (h i)⁻¹) * ∏ i : Fin d, K (u.ofLp i / h i) :=
  rfl

@[simp, grind =]
lemma productScaledKernel_apply {d : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    productScaledKernel K h u = (∏ i : Fin d, (h i)⁻¹) * ∏ i : Fin d, K (u.ofLp i / h i) := rfl

/-- Factorization of `productScaledKernel` into univariate `scaledKernel` factors. -/
theorem productScaledKernel_eq_prod_scaledKernel {d : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    productScaledKernel K h u = ∏ i : Fin d, scaledKernel K (h i) (u.ofLp i) := by
  simp [productScaledKernel_apply, scaledKernel_apply, Finset.prod_mul_distrib]

/-- Borel measurability of `productScaledKernel K h` for measurable $K$. -/
lemma measurable_productScaledKernel {d : ℕ} {K : ℝ → ℝ} (hK : Measurable K) (h : Fin d → ℝ) :
    Measurable (productScaledKernel K h) := by
  simp_rw [funext (productScaledKernel_eq_prod_scaledKernel K h)]
  exact Finset.measurable_prod Finset.univ fun i _ ↦ (measurable_scaledKernel hK (h i)).comp
    ((measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)

/-- Nonnegativity of `productScaledKernel K h` when $K \ge 0$ and $h_i \ge 0$. -/
theorem productScaledKernel_nonneg {d : ℕ} {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) {h : Fin d → ℝ}
    (hh : ∀ i, 0 ≤ h i) (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ productScaledKernel K h u := by
  rw [productScaledKernel_eq_prod_scaledKernel]
  exact Finset.prod_nonneg fun i _ ↦ scaledKernel_nonneg hK (hh i) (u.ofLp i)

/-- Lebesgue integrability of `productScaledKernel K h` when $K \in L^1(\mathbb{R})$ and
$h_i > 0$. -/
theorem integrable_productScaledKernel {d : ℕ} {K : ℝ → ℝ} (hK : Integrable K volume)
    {h : Fin d → ℝ} (hh : ∀ i, 0 < h i) : Integrable (productScaledKernel K h) volume := by
  rw [← ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).symm.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding)]
  simp_rw [funext (productScaledKernel_eq_prod_scaledKernel K h)]
  exact Integrable.fintype_prod fun i ↦ integrable_scaledKernel hK (hh i)

/-- For $h_i > 0$, $\int_{\mathbb{R}^d} K_{\mathbf{h}}(u)\,\mathrm{d}u =
\bigl(\int_{\mathbb{R}} K(t)\,\mathrm{d}t\bigr)^d$. -/
theorem integral_productScaledKernel {d : ℕ} (K : ℝ → ℝ) {h : Fin d → ℝ} (hh : ∀ i, 0 < h i) :
    ∫ u, productScaledKernel K h u ∂volume = (∫ t, K t) ^ d := by
  rw [((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).symm.integral_comp' _).symm]
  simp_rw [funext (productScaledKernel_eq_prod_scaledKernel K h)]
  change ∫ v : Fin d → ℝ, ∏ i : Fin d, scaledKernel K (h i) (v i) = _
  rw [integral_fintype_prod_volume_eq_prod fun i v ↦ scaledKernel K (h i) v,
    Finset.prod_congr rfl fun i _ ↦ integral_scaledKernel K (hh i),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Normalization $\int_{\mathbb{R}^d} K_{\mathbf{h}}(u)\,\mathrm{d}u = 1$ for density kernels. -/
theorem integral_productScaledKernel_eq_one {d : ℕ} {K : ℝ → ℝ}
    (hK : IsDensityKernel K) {h : Fin d → ℝ} (hh : ∀ i, 0 < h i) :
    ∫ u, productScaledKernel K h u ∂volume = 1 := by
  rw [integral_productScaledKernel K hh, hK.integral_eq_one, one_pow]

/-- Multivariate product KDE $\widehat{p}_w(x) = w^{-1} \sum_{j=1}^w K_{\mathbf{h}}(x - X_j)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def productKDE {d w : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ)
    (X : Fin w → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (w : ℝ)⁻¹ * ∑ j : Fin w, productScaledKernel K h (x - X j)

/-- Unfolding lemma for `productKDE`. -/
lemma productKDE_def {d w : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ)
    (X : Fin w → EuclideanSpace ℝ (Fin d)) :
    productKDE K h X = fun x ↦ (w : ℝ)⁻¹ * ∑ j : Fin w, productScaledKernel K h (x - X j) := rfl

@[simp, grind =]
lemma productKDE_apply {d w : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ)
    (X : Fin w → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    productKDE K h X x = (w : ℝ)⁻¹ * ∑ j : Fin w, productScaledKernel K h (x - X j) := rfl

/-- At dimension $d = 1$, `productKDE` coincides with univariate `parzenRosenblattKDE`. -/
theorem productKDE_eq_parzenRosenblattKDE {w : ℕ} (K : ℝ → ℝ) (h : Fin 1 → ℝ)
    (X : Fin w → EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 1)) :
    productKDE K h X x = parzenRosenblattKDE K (h 0) (fun j ↦ (X j).ofLp 0) (x.ofLp 0) := by
  simp [productKDE_apply, parzenRosenblattKDE_apply, productScaledKernel_apply, scaledKernel_apply]

/-- Univariate `parzenRosenblattKDE` over `Fin w` equals `productKDE` at $d = 1$. -/
theorem parzenRosenblattKDE_eq_productKDE {w : ℕ} (K : ℝ → ℝ) (h₀ : ℝ) (Y : Fin w → ℝ) (t : ℝ) :
    parzenRosenblattKDE K h₀ Y t =
      productKDE (d := 1) K (fun _ ↦ h₀) (fun j ↦ WithLp.toLp 2 fun _ ↦ Y j)
        (WithLp.toLp 2 fun _ ↦ t) :=
  (productKDE_eq_parzenRosenblattKDE K (fun _ ↦ h₀) (fun j ↦ WithLp.toLp 2 fun _ ↦ Y j)
    (WithLp.toLp 2 fun _ ↦ t)).symm

/-- Pointwise nonnegativity of `productKDE` when $K$ is a probability density kernel and
$h_i > 0$. -/
theorem productKDE_nonneg {d w : ℕ} {K : ℝ → ℝ} (hK : IsDensityKernel K) {h : Fin d → ℝ}
    (hh : ∀ i, 0 < h i) (X : Fin w → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ productKDE K h X x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg w)) <|
    Finset.sum_nonneg fun j _ ↦ productScaledKernel_nonneg hK.nonneg (fun i ↦ (hh i).le) (x - X j)

/-- Spatial Lebesgue integrability of `productKDE` when $K \in L^1(\mathbb{R})$ and $h_i > 0$. -/
theorem integrable_productKDE {d w : ℕ} {K : ℝ → ℝ} (hK : Integrable K volume) {h : Fin d → ℝ}
    (hh : ∀ i, 0 < h i) (X : Fin w → EuclideanSpace ℝ (Fin d)) :
    Integrable (productKDE K h X) volume :=
  (integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_productScaledKernel hK hh).comp_sub_right (X j)).const_mul _

/-- Over $1 \le w$ with $K \in L^1(\mathbb{R})$ and $h_i > 0$,
$\int_{\mathbb{R}^d} \widehat{p}_w(x)\,\mathrm{d}x = \bigl(\int_{\mathbb{R}} K\bigr)^d$. -/
theorem integral_productKDE {d w : ℕ} {K : ℝ → ℝ} (hK : Integrable K volume) (hw : 1 ≤ w)
    {h : Fin d → ℝ} (hh : ∀ i, 0 < h i) (X : Fin w → EuclideanSpace ℝ (Fin d)) :
    ∫ x, productKDE K h X x ∂volume = (∫ u, K u) ^ d := by
  simp only [productKDE_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_productScaledKernel hK hh).comp_sub_right (X j)]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin w)),
      ∫ x, productScaledKernel K h (x - X j) ∂volume = (∫ u, K u) ^ d := fun j _ ↦
    (integral_sub_right_eq_self (productScaledKernel K h) (X j)).trans
      (integral_productScaledKernel K hh)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Normalization $\int_{\mathbb{R}^d} \widehat{p}_w(x)\,\mathrm{d}x = 1$ for density kernels. -/
theorem integral_productKDE_eq_one {d w : ℕ} {K : ℝ → ℝ} (hK : IsDensityKernel K)
    (hw : 1 ≤ w) {h : Fin d → ℝ} (hh : ∀ i, 0 < h i) (X : Fin w → EuclideanSpace ℝ (Fin d)) :
    ∫ x, productKDE K h X x ∂volume = 1 := by
  rw [integral_productKDE hK.integrable hw hh X, hK.integral_eq_one, one_pow]

/-- Weighting Lebesgue measure by `productKDE K h X` ($1 \le w$, $h_i > 0$) yields a probability
measure. -/
theorem isProbabilityMeasure_withDensity_productKDE {d w : ℕ} {K : ℝ → ℝ}
    (hK : IsDensityKernel K) (hw : 1 ≤ w) {h : Fin d → ℝ} (hh : ∀ i, 0 < h i)
    (X : Fin w → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (productKDE K h X x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_productKDE hK.integrable hh X)
      (ae_of_all _ (productKDE_nonneg hK hh X)),
    integral_productKDE_eq_one hK hw hh X, ENNReal.ofReal_one]⟩

/-! ### Compactly supported $\gamma$-Hölder densities, smooth bump witnesses, and support barrier -/

/-- Compactly supported $\gamma$-Hölder probability density class on `EuclideanSpace ℝ (Fin d)`
with Hölder constant $L$ and support radius $R$: Borel measurable $p \ge 0$ with $\int p = 1$,
$\mathrm{supp}(p) \subseteq \overline{B}(0, R)$, $p \in C^{\lfloor \gamma \rfloor}$, and
$\|D^{\lfloor \gamma \rfloor} p(x) - D^{\lfloor \gamma \rfloor} p(y)\| \le
L \|x - y\|^{\gamma - \lfloor \gamma \rfloor}$. -/
def IsCompactHolderDensity {d : ℕ} (γ L R : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂volume = 1 ∧
    Function.support p ⊆ Metric.closedBall 0 R ∧ ContDiff ℝ ⌊γ⌋₊ p ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ ⌊γ⌋₊ p x - iteratedFDeriv ℝ ⌊γ⌋₊ p y‖ ≤
        L * ‖x - y‖ ^ (γ - (⌊γ⌋₊ : ℝ))

/-- Unfolding lemma for `IsCompactHolderDensity`. -/
lemma isCompactHolderDensity_def {d : ℕ} (γ L R : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCompactHolderDensity γ L R p =
      (Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂volume = 1 ∧
        Function.support p ⊆ Metric.closedBall 0 R ∧ ContDiff ℝ ⌊γ⌋₊ p ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ ⌊γ⌋₊ p x - iteratedFDeriv ℝ ⌊γ⌋₊ p y‖ ≤
            L * ‖x - y‖ ^ (γ - (⌊γ⌋₊ : ℝ))) := rfl

@[simp, grind =]
lemma isCompactHolderDensity_iff {d : ℕ} {γ L R : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCompactHolderDensity γ L R p ↔
      Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂volume = 1 ∧
        Function.support p ⊆ Metric.closedBall 0 R ∧ ContDiff ℝ ⌊γ⌋₊ p ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ ⌊γ⌋₊ p x - iteratedFDeriv ℝ ⌊γ⌋₊ p y‖ ≤
            L * ‖x - y‖ ^ (γ - (⌊γ⌋₊ : ℝ)) := Iff.rfl

/-- Compact-support projection of `IsCompactHolderDensity`. -/
lemma IsCompactHolderDensity.hasCompactSupport {d : ℕ} {γ L R : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsCompactHolderDensity γ L R p) :
    HasCompactSupport p :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hp.2.2.2.1

/-- Spatial integrability projection of `IsCompactHolderDensity`. -/
lemma IsCompactHolderDensity.integrable {d : ℕ} {γ L R : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsCompactHolderDensity γ L R p) :
    Integrable p volume :=
  hp.2.2.2.2.1.continuous.integrable_of_hasCompactSupport hp.hasCompactSupport

/-- Weighting Lebesgue measure on $\mathbb{R}^d$ by $p$ satisfying
`IsCompactHolderDensity γ L R p` yields a Borel probability measure. -/
theorem IsCompactHolderDensity.isProbabilityMeasure_withDensity {d : ℕ} {γ L R : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsCompactHolderDensity γ L R p) :
    IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ hp.2.1),
    hp.2.2.1, ENNReal.ofReal_one]⟩

/-- Normalized smooth bump probability density on `EuclideanSpace ℝ (Fin d)` supported on
$B(0, R)$ ($R > 0$). -/
def bumpHolderDensity {d : ℕ} (R : ℝ) (hR : 0 < R) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (⟨R / 2, R, half_pos hR, half_lt_self hR⟩ :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed volume

/-- Unfolding lemma for `bumpHolderDensity`. -/
lemma bumpHolderDensity_def {d : ℕ} (R : ℝ) (hR : 0 < R) :
    bumpHolderDensity (d := d) R hR =
      (⟨R / 2, R, half_pos hR, half_lt_self hR⟩ :
        ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed volume := rfl

@[simp, grind =]
lemma bumpHolderDensity_apply {d : ℕ} (R : ℝ) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin d)) :
    bumpHolderDensity R hR x =
      (⟨R / 2, R, half_pos hR, half_lt_self hR⟩ :
        ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed volume x := rfl

/-- **Non-vacuity of `IsCompactHolderDensity` at fixed support radius**: for every $d$,
$\gamma > 0$, and $R > 0$, there exists $L_0 > 0$ such that `bumpHolderDensity R hR` belongs to
`IsCompactHolderDensity γ L R` for all $L \ge L_0$. -/
theorem exists_isCompactHolderDensity_bumpHolderDensity {d : ℕ} {γ R : ℝ} (hγ : 0 < γ)
    (hR : 0 < R) :
    ∃ L₀ > 0, ∀ L ≥ L₀, IsCompactHolderDensity γ L R (bumpHolderDensity (d := d) R hR) := by
  let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  set p : EuclideanSpace ℝ (Fin d) → ℝ := ψ.normed volume
  have hp_sm : ContDiff ℝ (⊤ : ℕ∞) p := ψ.contDiff_normed
  have hp_cpt : HasCompactSupport p := ψ.hasCompactSupport_normed
  set ℓ : ℕ := ⌊γ⌋₊
  set α : ℝ := γ - (ℓ : ℝ)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le hγ.le)
  have hα1 : α ≤ 1 := by linarith [Nat.lt_floor_add_one γ]
  let F := iteratedFDeriv ℝ ℓ p
  obtain ⟨M₀, hM₀⟩ := (hp_sm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    |>.bddAbove_range_of_hasCompactSupport (hp_cpt.iteratedFDeriv ℓ).norm
  obtain ⟨M₁, hM₁⟩ := (hp_sm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    |>.bddAbove_range_of_hasCompactSupport (hp_cpt.iteratedFDeriv (ℓ + 1)).norm
  set L₀ : ℝ := max (max M₁ (2 * M₀)) 1
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hF_lip : ∀ x y, ‖F x - F y‖ ≤ L₀ * ‖x - y‖ := fun x y ↦ by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hp_sm.differentiable_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top ℓ) z) (fun z _ ↦ ?_)
      convex_univ (mem_univ y) (mem_univ x)
    rw [norm_fderiv_iteratedFDeriv]
    exact (hM₁ (mem_range_self z)).trans ((le_max_left M₁ _).trans (le_max_left _ _))
  rw [bumpHolderDensity_def]
  refine ⟨L₀, hL₀_pos, fun L hL ↦ ⟨ψ.continuous_normed.measurable, ψ.nonneg_normed,
    ψ.integral_normed, ψ.support_normed_eq.trans_subset ball_subset_closedBall,
    hp_sm.of_le (by exact_mod_cast le_top), fun x y ↦ ?_⟩⟩
  have hstep : ‖F x - F y‖ ≤ L₀ * ‖x - y‖ ^ α := by
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, norm_zero]; positivity
    · rcases le_total ‖x - y‖ 1 with hle1 | hge1
      · calc ‖F x - F y‖ ≤ L₀ * ‖x - y‖ := hF_lip x y
          _ = L₀ * ‖x - y‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ L₀ * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge (norm_sub_pos_iff.mpr hxy) hle1 hα1) hL₀_pos.le
      · have h2M : ‖F x - F y‖ ≤ L₀ * 1 := by
          rw [mul_one]
          exact ((norm_sub_le _ _).trans (add_le_add (hM₀ (mem_range_self x))
            (hM₀ (mem_range_self y)))).trans ((by linarith : M₀ + M₀ ≤ 2 * M₀).trans
              ((le_max_right M₁ _).trans (le_max_left _ _)))
        exact h2M.trans (mul_le_mul_of_nonneg_left (Real.one_le_rpow hge1 hα0) hL₀_pos.le)
  exact hstep.trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (norm_nonneg _) _))

/-- **Non-vacuity of `IsCompactHolderDensity` at fixed Hölder constant**: for every $d$,
$\gamma > 0$, and $L > 0$, there exist $R > 0$ and $p$ satisfying
`IsCompactHolderDensity γ L R p`. -/
theorem exists_isCompactHolderDensity {d : ℕ} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L) :
    ∃ R > 0, ∃ p : EuclideanSpace ℝ (Fin d) → ℝ, IsCompactHolderDensity γ L R p := by
  obtain ⟨L₁, hL₁_pos, hL₁⟩ :=
    exists_isCompactHolderDensity_bumpHolderDensity (d := d) hγ zero_lt_one
  set p₁ := bumpHolderDensity (d := d) 1 zero_lt_one
  have hp₁ : IsCompactHolderDensity γ L₁ 1 p₁ := hL₁ L₁ le_rfl
  set R : ℝ := max 1 ((L₁ / L) ^ (1 / ((d : ℝ) + γ)))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  set p : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (R ^ d)⁻¹ * p₁ (R⁻¹ • x)
  have hp_int : ∫ x, p x ∂volume = 1 := by
    simp only [p]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume p₁ hR_pos.le,
      finrank_euclideanSpace_fin, hp₁.2.2.1, smul_eq_mul, mul_one,
      inv_mul_cancel₀ (pow_ne_zero d hR_pos.ne')]
  have hp_supp : Function.support p ⊆ Metric.closedBall 0 R := fun x hx ↦ by
    have hb := mem_closedBall_zero_iff.mp
      (hp₁.2.2.2.1 fun (h0 : p₁ (R⁻¹ • x) = 0) ↦ hx (by simp [p, h0]))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)] at hb
    exact mem_closedBall_zero_iff.mpr ((mul_one R) ▸ (inv_mul_le_iff₀ hR_pos).mp hb)
  have hcd_comp : ContDiff ℝ ⌊γ⌋₊ (fun w ↦ p₁ (R⁻¹ • w)) :=
    hp₁.2.2.2.2.1.comp (contDiff_id.const_smul R⁻¹)
  refine ⟨R, hR_pos, p, measurable_const.mul (hp₁.1.comp (measurable_const_smul R⁻¹)),
    fun x ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg hR_pos.le d)) (hp₁.2.1 _), hp_int, hp_supp,
    contDiff_const.mul hcd_comp, fun x y ↦ ?_⟩
  set ℓ : ℕ := ⌊γ⌋₊
  set α : ℝ := γ - (ℓ : ℝ)
  have hfderiv : ∀ z, iteratedFDeriv ℝ ℓ p z =
      ((R ^ d)⁻¹ * (R⁻¹) ^ ℓ) • iteratedFDeriv ℝ ℓ p₁ (R⁻¹ • z) := fun z ↦ by
    change iteratedFDeriv ℝ ℓ (fun w ↦ (R ^ d)⁻¹ • p₁ (R⁻¹ • w)) z = _
    rw [iteratedFDeriv_const_smul_apply' hcd_comp.contDiffAt,
      congrFun (iteratedFDeriv_comp_const_smul (R⁻¹) hp₁.2.2.2.2.1) z, smul_smul]
  have hdγ_pos : 0 < (d : ℝ) + γ := by positivity
  have hscale_le : L₁ * R ^ (-((d : ℝ) + γ)) ≤ L := by
    rcases le_or_gt (L₁ / L) 1 with hle | hgt
    · have hL₁L : L₁ ≤ L := (div_le_one hL).mp hle
      have hrp : R ^ (-((d : ℝ) + γ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
      nlinarith [Real.rpow_pos_of_pos hR_pos (-((d : ℝ) + γ))]
    · have hpow_ge : L₁ / L ≤ R ^ ((d : ℝ) + γ) := by
        calc L₁ / L = ((L₁ / L) ^ (1 / ((d : ℝ) + γ))) ^ ((d : ℝ) + γ) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdγ_pos.ne', Real.rpow_one]
          _ ≤ R ^ ((d : ℝ) + γ) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hdγ_pos.le
      rw [Real.rpow_neg hR_pos.le, ← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)).mpr <|
        ((div_le_iff₀ hL).mp hpow_ge).trans_eq (mul_comm _ _)
  rw [hfderiv x, hfderiv y, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (R ^ d)⁻¹ * (R⁻¹) ^ ℓ *
          ‖iteratedFDeriv ℝ ℓ p₁ (R⁻¹ • x) - iteratedFDeriv ℝ ℓ p₁ (R⁻¹ • y)‖
      ≤ (R ^ d)⁻¹ * (R⁻¹) ^ ℓ * (L₁ * ‖R⁻¹ • x - R⁻¹ • y‖ ^ α) :=
        mul_le_mul_of_nonneg_left (hp₁.2.2.2.2.2 _ _) (by positivity)
    _ = (L₁ * R ^ (-((d : ℝ) + γ))) * ‖x - y‖ ^ α := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
          Real.mul_rpow (inv_nonneg.mpr hR_pos.le) (norm_nonneg _),
          Real.inv_rpow hR_pos.le, ← inv_pow]
        have hexp : -((d : ℝ) + γ) = -((d : ℝ) + (ℓ : ℝ) + α) := by simp [α]
        rw [hexp, Real.rpow_neg hR_pos.le, Real.rpow_add hR_pos, Real.rpow_add hR_pos,
          Real.rpow_natCast, Real.rpow_natCast, mul_inv, mul_inv]; ring
    _ ≤ L * ‖x - y‖ ^ α :=
        mul_le_mul_of_nonneg_right hscale_le (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Continuous density lower-bound obstruction**: on $\mathbb{R}^d$ with $d \ge 1$, no continuous
probability density $p \ge 0$ satisfying $\int_{\mathbb{R}^d} p = 1$ can be bounded below by a
strictly positive constant $\zeta > 0$ throughout `Function.support p`. -/
theorem not_exists_continuous_probDensity_bounded_below_on_support {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_int_one : ∫ x, p x ∂volume = 1) :
    ¬ ∃ ζ > 0, ∀ x ∈ Function.support p, ζ ≤ p x := by
  rintro ⟨ζ, hζ_pos, hζ_le⟩
  have hsupp_eq : Function.support p = p ⁻¹' Set.Ici ζ := Set.ext fun x ↦
    ⟨fun hx ↦ hζ_le x hx, fun (hx : ζ ≤ p x) hp0 ↦ by linarith⟩
  rcases isClopen_iff.mp ⟨hsupp_eq ▸ isClosed_Ici.preimage hp_cont, hp_cont.isOpen_support⟩ with
    hempty | huniv
  · have hp0 : ∀ x, p x = 0 := congrFun (Function.support_eq_empty_iff.mp hempty)
    simp_rw [hp0, integral_zero] at hp_int_one; exact zero_ne_one hp_int_one
  · have hp_int : Integrable p volume := by
      by_contra hnot; rw [integral_undef hnot] at hp_int_one; exact zero_ne_one hp_int_one
    have hconst_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ζ) volume :=
      hp_int.mono aestronglyMeasurable_const <| ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg hζ_pos.le, Real.norm_of_nonneg (hp_nonneg x)]
        exact hζ_le x (huniv.symm ▸ mem_univ x)
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h; simp at this⟩
    have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (integrable_const_iff_isFiniteMeasure hζ_pos.ne').mp hconst_int
    exact (measure_lt_top (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ).ne
      (measure_univ_of_isAddLeftInvariant volume)

/-- **Support-restricted $\mathcal{H}_\gamma$ discontinuity witness**: the uniform indicator
$p = \mathbf{1}_{(0,1)}$ on $\mathbb{R}$ is a probability density bounded below by $1$ on its
support and satisfies the support-restricted Hölder condition of `main.tex` line 259 for every
$\gamma > 0$ (all derivatives vanish on $(0, 1)$), yet $p$ is not globally continuous. -/
theorem exists_support_restricted_holder_discontinuous :
    ∃ p : ℝ → ℝ, Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂volume = 1 ∧
      (∀ x ∈ Function.support p, (1 : ℝ) ≤ p x) ∧
      (∀ ℓ : ℕ, ∀ x₁ ∈ Function.support p, ∀ x₂ ∈ Function.support p,
        ‖iteratedDeriv ℓ p x₁ - iteratedDeriv ℓ p x₂‖ = 0) ∧
      ¬ Continuous p := by
  let p : ℝ → ℝ := Set.indicator (Set.Ioo 0 1) (fun _ ↦ 1)
  have hp_supp : Function.support p = Set.Ioo 0 1 := by
    ext x; simp [p, Set.mem_Ioo]
  refine ⟨p, measurable_const.indicator measurableSet_Ioo, fun x ↦ ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [p, hx]
  · rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo_of_le
      zero_le_one]; norm_num
  · intro x hx; rw [hp_supp] at hx; simp [p, hx]
  · intro ℓ x₁ hx₁ x₂ hx₂
    rw [hp_supp] at hx₁ hx₂
    have heq : p =ᶠ[𝓝 x₁] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx₁) fun y hy ↦ by simp [p, hy]
    have heq₂ : p =ᶠ[𝓝 x₂] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx₂) fun y hy ↦ by simp [p, hy]
    have h1 : iteratedDeriv ℓ p x₁ = iteratedDeriv ℓ (fun _ : ℝ ↦ (1 : ℝ)) x₁ :=
      Filter.EventuallyEq.iteratedDeriv_eq ℓ heq
    have h2 : iteratedDeriv ℓ p x₂ = iteratedDeriv ℓ (fun _ : ℝ ↦ (1 : ℝ)) x₂ :=
      Filter.EventuallyEq.iteratedDeriv_eq ℓ heq₂
    cases ℓ <;> simp [h1, h2, iteratedDeriv_succ']
  · intro hcont
    have h0 : p 0 = 0 := by simp [p]
    have ht_seq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht : Tendsto (fun n : ℕ ↦ p (1 / ((n : ℝ) + 2))) atTop (𝓝 (p 0)) :=
      hcont.continuousAt.tendsto.comp ht_seq
    have hconst : (fun n : ℕ ↦ p (1 / ((n : ℝ) + 2))) = fun _ ↦ 1 := by
      ext n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      exact Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hpos, hlt⟩) (fun _ ↦ (1 : ℝ))
    rw [hconst, h0] at ht
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) ht)

end Papers.arxiv_2311_15128

end
