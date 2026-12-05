module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12997.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Fisher Information Scaling Limits, Categorical Equivalence, and Wasserstein Blow-Up

Formalizes the density-manifold tangent space identities, Theorem 1, discrete categorical Fisher
equivalence (L244–250), and
small-scale diagonal Wasserstein blow-up (L261) for `arXiv:2309.12997v1`
(`Scaling.tex`, L149–261).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_12997

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

/-! ### 1. Tangent-Space Zero Integral and 1D CDF Antiderivative -/

/-- Smoothness of the `θ_i`-tangent density perturbation `gmmThetaTangentPDF μ σ i`. -/
theorem contDiff_gmmThetaTangentPDF {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (gmmThetaTangentPDF μ σ i) := by
  rw [gmmThetaTangentPDF_def]
  simp_rw [gaussianCompPDF_def]
  exact (TauCeti.Probability.contDiff_gaussianPDFReal _ _).sub
    (TauCeti.Probability.contDiff_gaussianPDFReal _ _)

private lemma integrable_gaussianCompPDF (μ₀ σ₀ : ℝ) : Integrable (gaussianCompPDF μ₀ σ₀) := by
  rw [gaussianCompPDF_def]; exact integrable_gaussianPDFReal _ _

private lemma integral_gaussianCompPDF {μ₀ σ₀ : ℝ} (hσ : σ₀ ≠ 0) :
    ∫ x : ℝ, gaussianCompPDF μ₀ σ₀ x = 1 := by
  simp_rw [gaussianCompPDF_apply]
  exact integral_gaussianPDFReal_eq_one μ₀ (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ))

/-- Lebesgue integrability of the `θ_i`-tangent density perturbation
`gmmThetaTangentPDF μ σ i`. -/
theorem integrable_gmmThetaTangentPDF {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n) :
    Integrable (gmmThetaTangentPDF μ σ i) := by
  rw [gmmThetaTangentPDF_def]
  exact (integrable_gaussianCompPDF _ _).sub (integrable_gaussianCompPDF _ _)

/-- Zero total integral of `gmmThetaTangentPDF μ σ i`, matching the density-manifold tangent
space condition `∫ v = 0`. -/
theorem integral_gmmThetaTangentPDF_eq_zero {n : ℕ} (μ : Fin (n + 1) → ℝ) {σ : Fin (n + 1) → ℝ}
    (hσ : ∀ k, σ k ≠ 0) (i : Fin n) :
    ∫ x : ℝ, gmmThetaTangentPDF μ σ i x = 0 := by
  simp_rw [gmmThetaTangentPDF_apply]
  rw [integral_sub (integrable_gaussianCompPDF _ _) (integrable_gaussianCompPDF _ _),
    integral_gaussianCompPDF (hσ i.succ), integral_gaussianCompPDF (hσ i.castSucc), sub_self]

/-- Left-tail integral antiderivative `∫_{-∞}^x ∂_{θ_i} ρ_θ(s) ds = ∂_{θ_i} F_θ(x)`. -/
theorem integral_Iic_gmmThetaTangentPDF {n : ℕ} (μ : Fin (n + 1) → ℝ) {σ : Fin (n + 1) → ℝ}
    (hσ : ∀ k, σ k ≠ 0) (i : Fin n) (x : ℝ) :
    ∫ s in Set.Iic x, gmmThetaTangentPDF μ σ i s = gmmThetaTangentCDF μ σ i x := by
  simp_rw [gmmThetaTangentPDF_apply]
  rw [integral_sub (integrable_gaussianCompPDF _ _).integrableOn
      (integrable_gaussianCompPDF _ _).integrableOn,
    gmmThetaTangentCDF_apply]
  simp_rw [gaussianCompPDF_apply, gaussianCompCDF_apply]
  have hv1 : (⟨(σ i.succ) ^ 2, sq_nonneg (σ i.succ)⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (pow_ne_zero 2 (hσ i.succ))
  have hv0 : (⟨(σ i.castSucc) ^ 2, sq_nonneg (σ i.castSucc)⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (pow_ne_zero 2 (hσ i.castSucc))
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal (μ i.succ) hv1 x,
    TauCeti.Probability.integral_Iic_gaussianPDFReal (μ i.castSucc) hv0 x,
    TauCeti.Probability.cdf_gaussianReal_eq (μ i.succ) hv1 x,
    TauCeti.Probability.cdf_gaussianReal_eq (μ i.castSucc) hv0 x]

/-! ### 2. Scaling Limit of the Fisher-Rao Information Matrix -/

/-- Dominant-component small-variance limit of each pairwise Fisher integral
`∫ ρ_a ρ_b / ρ_θ dx → δ_{ab} / p_a` as `σ → 0⁺`. -/
theorem tendsto_integral_gaussianCompPDF_mul_div_gmmPDF {m : ℕ} {μ p s : Fin m → ℝ}
    (hμ : Function.Injective μ) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k) (a b : Fin m) :
    Tendsto
      (fun σ : ℝ ↦
        ∫ x : ℝ, gaussianCompPDF (μ a) (s a * σ) x * gaussianCompPDF (μ b) (s b * σ) x /
          gmmPDF p μ (fun k ↦ s k * σ) x)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (if a = b then (p a)⁻¹ else 0)) := by
  have hlim := tendsto_integral_gaussianPDFReal_mul_div_mixturePDF hμ hp hs a b
  refine hlim.congr fun σ ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [gaussianCompPDF_apply, gmmPDF_apply, mixturePDF_apply]

/-- Bilinear expansion of an entry of `gmmFisherMatrix p μ σ` into four pairwise component
Fisher integrals. -/
theorem gmmFisherMatrix_apply_eq_sum {n : ℕ} {p μ σ : Fin (n + 1) → ℝ} (hp : ∀ k, 0 < p k)
    (i j : Fin n) :
    gmmFisherMatrix p μ σ i j =
      (∫ x : ℝ, gaussianCompPDF (μ i.succ) (σ i.succ) x *
          gaussianCompPDF (μ j.succ) (σ j.succ) x / gmmPDF p μ σ x) -
        (∫ x : ℝ, gaussianCompPDF (μ i.succ) (σ i.succ) x *
          gaussianCompPDF (μ j.castSucc) (σ j.castSucc) x / gmmPDF p μ σ x) -
        (∫ x : ℝ, gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x *
          gaussianCompPDF (μ j.succ) (σ j.succ) x / gmmPDF p μ σ x) +
        (∫ x : ℝ, gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x *
          gaussianCompPDF (μ j.castSucc) (σ j.castSucc) x / gmmPDF p μ σ x) := by
  rw [gmmFisherMatrix_apply]
  let f1 : ℝ → ℝ := fun x ↦
    gaussianCompPDF (μ i.succ) (σ i.succ) x * gaussianCompPDF (μ j.succ) (σ j.succ) x /
      gmmPDF p μ σ x
  let f2 : ℝ → ℝ := fun x ↦
    gaussianCompPDF (μ i.succ) (σ i.succ) x *
      gaussianCompPDF (μ j.castSucc) (σ j.castSucc) x / gmmPDF p μ σ x
  let f3 : ℝ → ℝ := fun x ↦
    gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x *
      gaussianCompPDF (μ j.succ) (σ j.succ) x / gmmPDF p μ σ x
  let f4 : ℝ → ℝ := fun x ↦
    gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x *
      gaussianCompPDF (μ j.castSucc) (σ j.castSucc) x / gmmPDF p μ σ x
  have hpt :
      (fun x : ℝ ↦ gmmThetaTangentPDF μ σ i x * gmmThetaTangentPDF μ σ j x / gmmPDF p μ σ x) =
        fun x ↦ f1 x - f2 x - f3 x + f4 x := by
    ext x; simp only [f1, f2, f3, f4, gmmThetaTangentPDF_apply]; ring
  have h1 : Integrable f1 := integrable_gaussianCompPDF_mul_div_gmmPDF hp i.succ j.succ
  have h2 : Integrable f2 := integrable_gaussianCompPDF_mul_div_gmmPDF hp i.succ j.castSucc
  have h3 : Integrable f3 := integrable_gaussianCompPDF_mul_div_gmmPDF hp i.castSucc j.succ
  have h4 : Integrable f4 := integrable_gaussianCompPDF_mul_div_gmmPDF hp i.castSucc j.castSucc
  have h12 : Integrable (fun x ↦ f1 x - f2 x) := h1.sub h2
  have h123 : Integrable (fun x ↦ f1 x - f2 x - f3 x) := h12.sub h3
  rw [hpt, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2]

private lemma fisherLimitMatrix_entry_eq_sum {n : ℕ} (p : Fin (n + 1) → ℝ) (i j : Fin n) :
    (if i.succ = j.succ then (p i.succ)⁻¹ else 0) -
        (if i.succ = j.castSucc then (p i.succ)⁻¹ else 0) -
        (if i.castSucc = j.succ then (p i.castSucc)⁻¹ else 0) +
        (if i.castSucc = j.castSucc then (p i.castSucc)⁻¹ else 0) =
      fisherLimitMatrix p i j := by
  rw [fisherLimitMatrix_apply]
  have h1 : (i.succ = j.succ) ↔ i.val = j.val := by simp [Fin.ext_iff]
  have h2 : (i.succ = j.castSucc) ↔ j.val = i.val + 1 := by simp [Fin.ext_iff, eq_comm]
  have h3 : (i.castSucc = j.succ) ↔ i.val = j.val + 1 := by simp [Fin.ext_iff]
  have h4 : (i.castSucc = j.castSucc) ↔ i.val = j.val := by simp [Fin.ext_iff]
  have h5 : (i = j) ↔ i.val = j.val := Fin.ext_iff
  simp only [h1, h2, h3, h4, h5]
  split_ifs <;> first
    | omega
    | (have hpi : i.succ = j.castSucc := Fin.ext (by simp; omega); rw [hpi]; ring)
    | (have hpi : i.castSucc = j.succ := Fin.ext (by simp; omega); rw [hpi]; ring)
    | ring

/-- Entrywise `σ → 0⁺` convergence of `gmmFisherMatrix p μ (fun k ↦ s k * σ)` to the tridiagonal
`fisherLimitMatrix p` for injective means `μ`, positive weights `p`, and positive multipliers `s`.
-/
theorem tendsto_gmmFisherMatrix_apply {n : ℕ} {p μ s : Fin (n + 1) → ℝ}
    (hμ : Function.Injective μ) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k) (i j : Fin n) :
    Tendsto (fun σ : ℝ ↦ gmmFisherMatrix p μ (fun k ↦ s k * σ) i j)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (fisherLimitMatrix p i j)) := by
  have hcomb := (((tendsto_integral_gaussianCompPDF_mul_div_gmmPDF hμ hp hs i.succ j.succ).sub
    (tendsto_integral_gaussianCompPDF_mul_div_gmmPDF hμ hp hs i.succ j.castSucc)).sub
    (tendsto_integral_gaussianCompPDF_mul_div_gmmPDF hμ hp hs i.castSucc j.succ)).add
    (tendsto_integral_gaussianCompPDF_mul_div_gmmPDF hμ hp hs i.castSucc j.castSucc)
  rw [fisherLimitMatrix_entry_eq_sum] at hcomb
  exact hcomb.congr fun σ ↦ (gmmFisherMatrix_apply_eq_sum hp i j).symm

/-- Matrix-valued `σ → 0⁺` convergence of `gmmFisherMatrix p μ (fun k ↦ s k * σ)` to
`fisherLimitMatrix p`. -/
theorem tendsto_gmmFisherMatrix {n : ℕ} {p μ s : Fin (n + 1) → ℝ}
    (hμ : Function.Injective μ) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k) :
    Tendsto (fun σ : ℝ ↦ gmmFisherMatrix p μ (fun k ↦ s k * σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (fisherLimitMatrix p)) := by
  have hpi := tendsto_pi_nhds.mpr fun i : Fin n ↦
    tendsto_pi_nhds.mpr fun j : Fin n ↦ tendsto_gmmFisherMatrix_apply hμ hp hs i j
  exact (continuous_id.matrixOf.tendsto (fun i j : Fin n ↦ fisherLimitMatrix p i j)).comp hpi

/-- Scaling-limit formulation of the Fisher information limit with constant scale factor `K = 1`
for general injective means `μ`, positive weights `p`, and positive multipliers `s`. -/
theorem isScalingLimit_gmmFisherMatrix {n : ℕ} {p μ s : Fin (n + 1) → ℝ}
    (hμ : Function.Injective μ) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k) :
    IsScalingLimit (fun σ ↦ gmmFisherMatrix p μ (fun k ↦ s k * σ))
      (fun _ ↦ 1) (fisherLimitMatrix p) := by
  rw [isScalingLimit_iff]; intro i j
  simpa only [div_one] using tendsto_gmmFisherMatrix_apply hμ hp hs i j

/-- Scaling limit of `gmmFisherMatrix` on a homogeneous 1D GMM with positive component weights. -/
theorem isScalingLimit_gmmFisherMatrix_homog {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) :
    IsScalingLimit (fun σ ↦ gmmFisherMatrix p μ (fun _ ↦ σ))
      (fun _ ↦ 1) (fisherLimitMatrix p) := by
  simpa only [one_mul] using
    isScalingLimit_gmmFisherMatrix (s := fun _ ↦ 1) (hμ.strictMono hd).injective hp
      (fun _ ↦ zero_lt_one)

/-- Scaling limit of `gmmFisherMatrix` in `θ`-coordinates on a homogeneous 1D GMM with
admissible cumulative tail parameters `θ`. -/
theorem isScalingLimit_gmmFisherMatrix_homog_theta {n : ℕ} {θ : Fin n → ℝ}
    {μ : Fin (n + 1) → ℝ} {d : ℝ} (hθ : IsValidTheta θ) (hμ : IsHomogeneousMeans μ d)
    (hd : 0 < d) :
    IsScalingLimit (fun σ ↦ gmmFisherMatrix (weightsOfTheta θ) μ (fun _ ↦ σ))
      (fun _ ↦ 1) (fisherLimitMatrix (weightsOfTheta θ)) :=
  isScalingLimit_gmmFisherMatrix_homog hμ hd (forall_pos_weightsOfTheta_iff.mpr hθ)

/-! ### 3. Equivalence with the Discrete Categorical Fisher Information Matrix -/

/-- Coordinate partial derivative `∂_{θ_i} p_k(θ) = δ_{i+1, k} - δ_{i, k}` of the simplex
weights `weightsOfTheta θ`. -/
def categoricalWeightDeriv {n : ℕ} (i : Fin n) (k : Fin (n + 1)) : ℝ :=
  (if i.succ = k then 1 else 0) - (if i.castSucc = k then 1 else 0)

/-- Definitional unfolding of `categoricalWeightDeriv`. -/
lemma categoricalWeightDeriv_def {n : ℕ} (i : Fin n) :
    categoricalWeightDeriv i =
      fun k ↦ (if i.succ = k then 1 else 0) - (if i.castSucc = k then 1 else 0) := by rfl

/-- Pointwise evaluation of `categoricalWeightDeriv`. -/
@[simp, grind =]
theorem categoricalWeightDeriv_apply {n : ℕ} (i : Fin n) (k : Fin (n + 1)) :
    categoricalWeightDeriv i k =
      (if i.succ = k then 1 else 0) - (if i.castSucc = k then 1 else 0) := by rfl

/-- Exact coordinate derivative of `weightsOfTheta` with respect to `θ_i`. -/
theorem hasDerivAt_weightsOfTheta {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) (k : Fin (n + 1)) :
    HasDerivAt (fun t ↦ weightsOfTheta (Function.update θ i t) k)
      (categoricalWeightDeriv i k) (θ i) := by
  let f : Fin (n + 1) → ℝ := fun m ↦ if m = k then 1 else 0
  have hsum := hasDerivAt_sum_weightsOfTheta_mul θ f i
  have heq : (fun t ↦ ∑ m : Fin (n + 1), weightsOfTheta (Function.update θ i t) m * f m) =
      fun t ↦ weightsOfTheta (Function.update θ i t) k := by
    ext t
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [f, hmk]) (by simp)]
    simp [f]
  rw [heq] at hsum
  simpa only [f, categoricalWeightDeriv_apply] using hsum

/-- Conservation of total weight along each tangent vector: `∑_k ∂_{θ_i} p_k = 0`. -/
theorem sum_categoricalWeightDeriv_eq_zero {n : ℕ} (i : Fin n) :
    ∑ k : Fin (n + 1), categoricalWeightDeriv i k = 0 := by
  simp_rw [categoricalWeightDeriv_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq]; simp

/-- Discrete Fisher information matrix on the categorical probability simplex in `θ`-coordinates:
`G_{ij} = ∑_k (∂_{θ_i} p_k)(∂_{θ_j} p_k) / p_k`. -/
def categoricalFisherMatrix {n : ℕ} (p : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∑ k : Fin (n + 1), categoricalWeightDeriv i k * categoricalWeightDeriv j k / p k

/-- Definitional unfolding of `categoricalFisherMatrix`. -/
lemma categoricalFisherMatrix_def {n : ℕ} (p : Fin (n + 1) → ℝ) :
    categoricalFisherMatrix p = Matrix.of fun i j ↦
      ∑ k : Fin (n + 1), categoricalWeightDeriv i k * categoricalWeightDeriv j k / p k := by rfl

/-- Entrywise evaluation of `categoricalFisherMatrix`. -/
@[simp, grind =]
theorem categoricalFisherMatrix_apply {n : ℕ} (p : Fin (n + 1) → ℝ) (i j : Fin n) :
    categoricalFisherMatrix p i j =
      ∑ k : Fin (n + 1), categoricalWeightDeriv i k * categoricalWeightDeriv j k / p k := by rfl

/-- Symmetry of `categoricalFisherMatrix`. -/
theorem isSymm_categoricalFisherMatrix {n : ℕ} (p : Fin (n + 1) → ℝ) :
    (categoricalFisherMatrix p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, categoricalFisherMatrix_apply, mul_comm]

/-- Positive semidefiniteness of `categoricalFisherMatrix p` for positive simplex weights. -/
theorem posSemidef_categoricalFisherMatrix {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : ∀ k, 0 < p k) :
    (categoricalFisherMatrix p).PosSemidef := by
  refine ⟨by rw [Matrix.isHermitian_iff_isSymm]; exact isSymm_categoricalFisherMatrix p, ?_⟩
  intro c
  have hquad :
      (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * categoricalFisherMatrix p i j * cj) =
        ∑ k : Fin (n + 1), (∑ i ∈ c.support, c i * categoricalWeightDeriv i k) ^ 2 / p k := by
    simp_rw [Finsupp.sum, star_trivial, categoricalFisherMatrix_apply]
    have hpt : ∀ k : Fin (n + 1), (∑ i ∈ c.support, c i * categoricalWeightDeriv i k) ^ 2 / p k =
        ∑ i ∈ c.support, ∑ j ∈ c.support,
          c i * (categoricalWeightDeriv i k * categoricalWeightDeriv j k / p k) * c j := by
      intro k
      rw [sq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc (∑ i ∈ c.support, ∑ j ∈ c.support, c i *
            (∑ k : Fin (n + 1), categoricalWeightDeriv i k * categoricalWeightDeriv j k / p k) *
            c j)
        = ∑ i ∈ c.support, ∑ k : Fin (n + 1), ∑ j ∈ c.support,
            c i * (categoricalWeightDeriv i k * categoricalWeightDeriv j k / p k) * c j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : ∀ j : Fin n, c i *
              (∑ k : Fin (n + 1), categoricalWeightDeriv i k * categoricalWeightDeriv j k / p k) *
              c j = ∑ k : Fin (n + 1),
                c i * (categoricalWeightDeriv i k * categoricalWeightDeriv j k / p k) * c j := by
            intro j; rw [Finset.mul_sum, Finset.sum_mul]
          simp_rw [h1]
          exact Finset.sum_comm
      _ = ∑ k : Fin (n + 1), ∑ i ∈ c.support, ∑ j ∈ c.support,
            c i * (categoricalWeightDeriv i k * categoricalWeightDeriv j k / p k) * c j :=
          Finset.sum_comm
      _ = ∑ k : Fin (n + 1), (∑ i ∈ c.support, c i * categoricalWeightDeriv i k) ^ 2 / p k :=
          Finset.sum_congr rfl fun k _ ↦ (hpt k).symm
  rw [hquad]
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hp k).le

private lemma sum_ite_mul_ite_div {m : ℕ} (p : Fin m → ℝ) (a b : Fin m) :
    (∑ k : Fin m, (if a = k then (1 : ℝ) else 0) * (if b = k then 1 else 0) / p k) =
      if a = b then (p a)⁻¹ else 0 := by
  rw [Finset.sum_eq_single a (fun k _ hka ↦ by simp [Ne.symm hka]) (by simp)]
  by_cases hab : a = b
  · subst hab; simp [one_div]
  · simp [hab, Ne.symm hab]

/-- Exact equality between the discrete categorical Fisher information matrix on the simplex and
the GMM scaling limit matrix `fisherLimitMatrix p` for nonzero weights. -/
theorem categoricalFisherMatrix_eq_fisherLimitMatrix {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : ∀ k, p k ≠ 0) :
    categoricalFisherMatrix p = fisherLimitMatrix p := by
  ext i j
  rw [categoricalFisherMatrix_apply]
  have hpt : ∀ k : Fin (n + 1),
      categoricalWeightDeriv i k * categoricalWeightDeriv j k / p k =
        (if i.succ = k then (1 : ℝ) else 0) * (if j.succ = k then 1 else 0) / p k -
          (if i.succ = k then (1 : ℝ) else 0) * (if j.castSucc = k then 1 else 0) / p k -
          (if i.castSucc = k then (1 : ℝ) else 0) * (if j.succ = k then 1 else 0) / p k +
          (if i.castSucc = k then (1 : ℝ) else 0) * (if j.castSucc = k then 1 else 0) / p k := by
    intro k; have hpk : p k ≠ 0 := hp k; simp only [categoricalWeightDeriv_apply]; field_simp; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ite_mul_ite_div]
  exact fisherLimitMatrix_entry_eq_sum p i j

/-- The `σ → 0⁺` Fisher scaling limit on an admissible homogeneous 1D GMM coincides with the
discrete categorical Fisher matrix `categoricalFisherMatrix (weightsOfTheta θ)`. -/
theorem isScalingLimit_gmmFisherMatrix_categorical {n : ℕ} {θ : Fin n → ℝ}
    {μ : Fin (n + 1) → ℝ} {d : ℝ} (hθ : IsValidTheta θ) (hμ : IsHomogeneousMeans μ d)
    (hd : 0 < d) :
    IsScalingLimit (fun σ ↦ gmmFisherMatrix (weightsOfTheta θ) μ (fun _ ↦ σ))
      (fun _ ↦ 1) (categoricalFisherMatrix (weightsOfTheta θ)) := by
  have hp : ∀ k, weightsOfTheta θ k ≠ 0 :=
    fun k ↦ (forall_pos_weightsOfTheta_iff.mpr hθ k).ne'
  rw [categoricalFisherMatrix_eq_fisherLimitMatrix hp]
  exact isScalingLimit_gmmFisherMatrix_homog_theta hθ hμ hd

/-! ### 4. Small-Scale Diagonal Blow-Up of the Unscaled Wasserstein Matrix -/

private lemma tendsto_mul_exp_div_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ σ * Real.exp (c / σ ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hu : Tendsto (fun σ : ℝ ↦ c / σ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).const_mul_atTop hc |>.congr
      fun σ ↦ by dsimp only [Function.comp_def]; ring
  have hmul := ((tendsto_exp_div_rpow_atTop (1 / 2 : ℝ)).comp hu).const_mul_atTop
    (Real.sqrt_pos.mpr hc)
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  dsimp only [Function.comp_def]
  have hrpow : (c / σ ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt c / σ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hc.le, Real.sqrt_sq hσ.le]
  rw [hrpow]
  have hsqc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp

/-- Small-scale blow-up of diagonal entries of `gmmWassersteinMatrix`: for strictly ordered means,
positive weights, and positive scale multipliers, `(G_W)_{ii} → +∞` as `σ → 0⁺`. -/
theorem tendsto_gmmWassersteinMatrix_diag_atTop {n : ℕ} {p μ s : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k) (i : Fin n) :
    Tendsto (fun σ : ℝ ↦ gmmWassersteinMatrix p μ (fun k ↦ s k * σ) i i)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  let δ : ℝ := (μ i.succ - μ i.castSucc) / 4
  have hμ_gap : 0 < μ i.succ - μ i.castSucc := sub_pos.mpr (hμ i.castSucc_lt_succ)
  have hδ : 0 < δ := by positivity
  let a : ℝ := μ i.castSucc + δ
  let b : ℝ := μ i.succ - δ
  have hab : a ≤ b := by dsimp only [a, b, δ]; linarith
  have hba : 0 < b - a := by dsimp only [a, b, δ]; linarith
  let smax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
  let smin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
  let psum : ℝ := ∑ k : Fin (n + 1), p k
  have hsmax : 0 < smax := (hs 0).trans_le (Finset.le_sup' s (Finset.mem_univ 0))
  have hsmin : 0 < smin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hs k
  have hpsum : 0 < psum := Finset.sum_pos (fun k _ ↦ hp k) Finset.univ_nonempty
  let c : ℝ := δ ^ 2 / (2 * smax ^ 2)
  let Cden : ℝ := psum * (Real.sqrt (2 * Real.pi) * smin)⁻¹
  let c0 : ℝ := (b - a) * ((1 / 4 : ℝ) * Cden⁻¹)
  have hc : 0 < c := by positivity
  have hCden : 0 < Cden := by positivity
  have hc0 : 0 < c0 := by positivity
  have hsep : ∀ k : Fin (n + 1), ∀ x ∈ Set.Icc a b, δ ≤ |x - μ k| := fun k x hx ↦ by
    by_cases hk : k.val ≤ i.val
    · have hμk : μ k ≤ μ i.castSucc := hμ.monotone (Fin.le_def.mpr hk)
      exact (by dsimp only [a] at hx; linarith [hx.1] : δ ≤ x - μ k).trans (le_abs_self _)
    · have hμk : μ i.succ ≤ μ k := hμ.monotone (Fin.le_def.mpr (by rw [Fin.val_succ]; omega))
      exact (by dsimp only [b] at hx; linarith [hx.2] : δ ≤ μ k - x).trans
        (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  have hq_lim : Tendsto (fun σ : ℝ ↦ gaussianQ (δ / (smax * σ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_gaussianQ_atTop.comp ((tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hδ hsmax)).congr
      fun σ ↦ by ring)
  have hq_small : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), gaussianQ (δ / (smax * σ)) ≤ 1 / 4 :=
    hq_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hlower : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      c0 * (σ * Real.exp (c / σ ^ 2)) ≤ gmmWassersteinMatrix p μ (fun k ↦ s k * σ) i i := by
    filter_upwards [self_mem_nhdsWithin, hq_small] with σ (hσ : 0 < σ) hq
    have hσk : ∀ k : Fin (n + 1), 0 < s k * σ := fun k ↦ mul_pos (hs k) hσ
    have hden_bd : ∀ x ∈ Set.Icc a b,
        gmmPDF p μ (fun k ↦ s k * σ) x ≤ Cden * σ⁻¹ * Real.exp (-c / σ ^ 2) := fun x hx ↦ by
      rw [gmmPDF_apply]
      have hcomp_le : ∀ k : Fin (n + 1), gaussianCompPDF (μ k) (s k * σ) x ≤
          (Real.sqrt (2 * Real.pi) * smin)⁻¹ * σ⁻¹ * Real.exp (-c / σ ^ 2) := fun k ↦ by
        let vk : ℝ≥0 := ⟨(s k * σ) ^ 2, sq_nonneg (s k * σ)⟩
        rw [gaussianCompPDF_apply,
          show (⟨(s k * σ) ^ 2, sq_nonneg (s k * σ)⟩ : ℝ≥0) = vk from rfl,
          TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one (μ k) vk x,
          show √(vk : ℝ) = s k * σ from Real.sqrt_sq (hσk k).le,
          TauCeti.Probability.gaussianPDFReal_zero_one]
        have hpref : (Real.sqrt (2 * Real.pi))⁻¹ / (s k * σ) ≤
            (Real.sqrt (2 * Real.pi) * smin)⁻¹ * σ⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← mul_inv]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hσ.le)
          exact inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Finset.inf'_le s (Finset.mem_univ k)) (by positivity))
        have hexp_le : Real.exp (-(((x - μ k) / (s k * σ)) ^ 2 / 2)) ≤ Real.exp (-c / σ ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq_ge : δ ^ 2 ≤ (x - μ k) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ hδ.le (hsep k x hx) 2
          have h2sk : 0 < 2 * (s k * σ) ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos (hσk k))
          have hsk_le := mul_le_mul_of_nonneg_right (Finset.le_sup' s (Finset.mem_univ k)) hσ.le
          have hc_le : c / σ ^ 2 ≤ ((x - μ k) / (s k * σ)) ^ 2 / 2 := by
            rw [show c / σ ^ 2 = δ ^ 2 / (2 * (smax * σ) ^ 2) by dsimp only [c]; ring,
              show ((x - μ k) / (s k * σ)) ^ 2 / 2 = (x - μ k) ^ 2 / (2 * (s k * σ) ^ 2) by ring]
            exact div_le_div₀ (sq_nonneg _) hsq_ge h2sk
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hσk k).le hsk_le 2) zero_le_two)
          rw [neg_div]; exact neg_le_neg hc_le
        rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((x - μ k) / (s k * σ)) ^ 2 / 2)) /
            (s k * σ) = ((Real.sqrt (2 * Real.pi))⁻¹ / (s k * σ)) *
            Real.exp (-(((x - μ k) / (s k * σ)) ^ 2 / 2)) by ring]
        exact mul_le_mul hpref hexp_le (Real.exp_pos _).le (by positivity)
      calc (∑ k : Fin (n + 1), p k * gaussianCompPDF (μ k) (s k * σ) x)
          ≤ ∑ k : Fin (n + 1),
              p k * ((Real.sqrt (2 * Real.pi) * smin)⁻¹ * σ⁻¹ * Real.exp (-c / σ ^ 2)) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcomp_le k) (hp k).le
        _ = Cden * σ⁻¹ * Real.exp (-c / σ ^ 2) := by
            rw [← Finset.sum_mul]; dsimp only [Cden]; ring
    have hnum_bd : ∀ x ∈ Set.Icc a b,
        (1 / 4 : ℝ) ≤ (gmmThetaTangentCDF μ (fun k ↦ s k * σ) i x) ^ 2 := fun x hx ↦ by
      have hsucc_le : gaussianCompCDF (μ i.succ) (s i.succ * σ) x ≤ 1 / 4 := by
        let vs : ℝ≥0 := ⟨(s i.succ * σ) ^ 2, sq_nonneg (s i.succ * σ)⟩
        have hvs : vs ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 (hσk i.succ).ne')
        rw [gaussianCompCDF_apply, show (⟨(s i.succ * σ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = vs from rfl,
          TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (μ i.succ) hvs x,
          show √(vs : ℝ) = s i.succ * σ from Real.sqrt_sq (hσk i.succ).le,
          show (x - μ i.succ) / (s i.succ * σ) = -((μ i.succ - x) / (s i.succ * σ)) by ring,
          TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← gaussianQ_eq_one_sub_cdf]
        have hxb : δ ≤ μ i.succ - x := by dsimp only [b] at hx; linarith [hx.2]
        have hsk := mul_le_mul_of_nonneg_right (Finset.le_sup' s (Finset.mem_univ i.succ)) hσ.le
        exact (antitone_gaussianQ (div_le_div₀ (by linarith) hxb (hσk i.succ) hsk)).trans hq
      have hcast_ge : (3 / 4 : ℝ) ≤ gaussianCompCDF (μ i.castSucc) (s i.castSucc * σ) x := by
        let vc : ℝ≥0 := ⟨(s i.castSucc * σ) ^ 2, sq_nonneg (s i.castSucc * σ)⟩
        have hvc : vc ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 (hσk i.castSucc).ne')
        have hq_le : 1 - gaussianCompCDF (μ i.castSucc) (s i.castSucc * σ) x ≤ 1 / 4 := by
          rw [gaussianCompCDF_apply,
            show (⟨(s i.castSucc * σ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = vc from rfl,
            TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (μ i.castSucc) hvc x,
            show √(vc : ℝ) = s i.castSucc * σ from Real.sqrt_sq (hσk i.castSucc).le,
            ← gaussianQ_eq_one_sub_cdf]
          have hxa : δ ≤ x - μ i.castSucc := by dsimp only [a] at hx; linarith [hx.1]
          have hsk :=
            mul_le_mul_of_nonneg_right (Finset.le_sup' s (Finset.mem_univ i.castSucc)) hσ.le
          exact (antitone_gaussianQ (div_le_div₀ (by linarith) hxa (hσk i.castSucc) hsk)).trans hq
        linarith
      rw [gmmThetaTangentCDF_apply]; nlinarith
    have hint := integrable_gmmWassersteinMatrix_entry (μ := μ) (σ := fun k ↦ s k * σ) hp hσk i i
    have hpt_Ioc : ∀ x ∈ Set.Ioc a b, (1 / 4 : ℝ) * Cden⁻¹ * σ * Real.exp (c / σ ^ 2) ≤
        gmmThetaTangentCDF μ (fun k ↦ s k * σ) i x *
          gmmThetaTangentCDF μ (fun k ↦ s k * σ) i x / gmmPDF p μ (fun k ↦ s k * σ) x := by
      intro x hx
      have hx' : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
      have hden_pos : 0 < gmmPDF p μ (fun k ↦ s k * σ) x :=
        gmmPDF_pos hp (fun k ↦ (hσk k).ne') x
      have hinv : Cden⁻¹ * σ * Real.exp (c / σ ^ 2) ≤ (gmmPDF p μ (fun k ↦ s k * σ) x)⁻¹ :=
        (inv_anti₀ hden_pos (hden_bd x hx')).trans_eq'
          (by rw [mul_inv, mul_inv, inv_inv, ← Real.exp_neg, neg_div, neg_neg])
      have hnum : (1 / 4 : ℝ) ≤ gmmThetaTangentCDF μ (fun k ↦ s k * σ) i x *
          gmmThetaTangentCDF μ (fun k ↦ s k * σ) i x := by simpa only [sq] using hnum_bd x hx'
      calc (1 / 4 : ℝ) * Cden⁻¹ * σ * Real.exp (c / σ ^ 2)
          = (1 / 4 : ℝ) * (Cden⁻¹ * σ * Real.exp (c / σ ^ 2)) := by ring
        _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul hnum hinv (by positivity) (by positivity)
    have hIoc := setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Ioc hpt_Ioc
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab] at hIoc
    have hle_univ : (∫ x in Set.Ioc a b,
        gmmThetaTangentCDF μ (fun k ↦ s k * σ) i x *
          gmmThetaTangentCDF μ (fun k ↦ s k * σ) i x / gmmPDF p μ (fun k ↦ s k * σ) x) ≤
        gmmWassersteinMatrix p μ (fun k ↦ s k * σ) i i := by
      rw [gmmWassersteinMatrix_apply]
      exact setIntegral_le_integral hint (ae_of_all _ fun x ↦
        div_nonneg (mul_self_nonneg _) (gmmPDF_nonneg μ _ (fun k ↦ (hp k).le) x))
    calc c0 * (σ * Real.exp (c / σ ^ 2))
        = (b - a) * ((1 / 4 : ℝ) * Cden⁻¹ * σ * Real.exp (c / σ ^ 2)) := by
          dsimp only [c0]; ring
      _ ≤ _ := hIoc.trans hle_univ
  exact tendsto_atTop_mono' _ hlower ((tendsto_mul_exp_div_sq_atTop hc).const_mul_atTop hc0)

/-- Small-scale blow-up of diagonal entries of `gmmWassersteinMatrix` on a homogeneous 1D GMM
with positive component weights. -/
theorem tendsto_gmmWassersteinMatrix_homog_diag_atTop {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (i : Fin n) :
    Tendsto (fun σ : ℝ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ) i i)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  simpa only [one_mul] using
    tendsto_gmmWassersteinMatrix_diag_atTop (s := fun _ ↦ 1) (hμ.strictMono hd) hp
      (fun _ ↦ zero_lt_one) i

/-- Nonexistence of any finite `σ → 0⁺` limit for unnormalized diagonal entries of
`gmmWassersteinMatrix` on a homogeneous 1D GMM. -/
theorem not_tendsto_gmmWassersteinMatrix_homog_unscaled {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (i : Fin n) (L : ℝ) :
    ¬ Tendsto (fun σ : ℝ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ) i i)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
  intro hL
  have h1 := (tendsto_gmmWassersteinMatrix_homog_diag_atTop hμ hd hp i).eventually
    (eventually_ge_atTop (L + 1))
  have h2 := hL.eventually (Iio_mem_nhds (by linarith : L < L + 1))
  obtain ⟨σ, hσ1, hσ2⟩ := (h1.and h2).exists
  linarith

/-- For `n ≠ 0`, the unnormalized homogeneous GMM Wasserstein matrix `G_W(θ; σ)` admits no
scaling limit with factor `K = 1`. -/
theorem not_isScalingLimit_gmmWassersteinMatrix_one {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    {μ : Fin (n + 1) → ℝ} {d : ℝ} (hθ : IsValidTheta θ) (hμ : IsHomogeneousMeans μ d)
    (hd : 0 < d) (G : Matrix (Fin n) (Fin n) ℝ) :
    ¬ IsScalingLimit (fun σ ↦ gmmWassersteinMatrix (weightsOfTheta θ) μ (fun _ ↦ σ))
      (fun _ ↦ 1) G := by
  intro hG; rw [isScalingLimit_iff] at hG
  have hdiag := hG 0 0; simp only [div_one] at hdiag
  exact not_tendsto_gmmWassersteinMatrix_homog_unscaled hμ hd
    (forall_pos_weightsOfTheta_iff.mpr hθ) 0 (G 0 0) hdiag

end Papers.arxiv_2309_12997

end
