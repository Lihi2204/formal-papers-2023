module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Simon Buchholz, Bernhard
   Schölkopf, Krikamol Muandet, "A Measure-Theoretic Axiomatisation of Causality",
   arXiv:2305.17139 (v1), https://arxiv.org/abs/2305.17139. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17139.TwoCoordGaussian
public import Papers.arxiv_2305_17139.SCM

/-!
# Two-Coordinate Gaussian Causal Spaces: Confounders and Cycles

This module formalizes Sections 4.1–4.2 (`\label{SSconfounders}` Example 4.1 `\label{Eiceshark}`
and `\label{SScycles}` Example 4.2 `\label{Erice}`) and the Remark 3.2(iii) (`\label{Rscm}`, line
267) disproof of Galles–Pearl Reversibility on Example 4.2 of Park, Buchholz, Schölkopf, and
Muandet, *A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v1`), built on
`ProbabilityTheory.CausalSpace` (`PaperLib.Statistics.Causal.CausalSpace`),
`Papers.arxiv_2305_17139.TwoCoordGaussian`, and `Papers.arxiv_2305_17139.SCM`, under standard
Lean axioms:

1. **Ice cream sales and shark attacks (`iceCreamSharkCausalSpace`, Example 4.1)**: positively
   correlated bivariate Gaussian observational distribution (`cov = 1 > 0`) whose coordinates are
   statistically dependent (`¬ IndepFun`), paired with trivial causal kernels in both directions
   (correlation without causation on two observed variables alone).
2. **Rice supply and price (`riceMarketCausalSpace`, Example 4.2 & Remark 3.2(iii))**: negatively
   correlated Gaussian market distribution (`cov = -1 < 0`) with Gaussian supply-to-price and
   price-to-supply kernels matching the exact stabilized distributions `gaussianReal 4.5 0.25` at
   `r = 3` and `gaussianReal 4 0.25` at `p = 6`, exhibiting mutual active causal effects (cyclic
   causation) and violating Galles–Pearl Reversibility (`SatisfiesReversibility`) at
   $S = \emptyset$.

## Main declarations

- `Papers.arxiv_2305_17139.iceCreamSharkCovMatrix`
- `Papers.arxiv_2305_17139.posSemidef_iceCreamSharkCovMatrix`
- `Papers.arxiv_2305_17139.iceCreamSharkP`
- `Papers.arxiv_2305_17139.instIsProbabilityMeasureIceCreamSharkP`
- `Papers.arxiv_2305_17139.iceCreamSharkCausalSpace`
- `Papers.arxiv_2305_17139.iceCreamSharkCausalSpace_obs`
- `Papers.arxiv_2305_17139.iceCreamSharkCausalSpace_cov_pos`
- `Papers.arxiv_2305_17139.iceCreamSharkCausalSpace_not_indepFun`
- `Papers.arxiv_2305_17139.iceCreamSharkCausalSpace_isTrivialCausalKernel_zero`
- `Papers.arxiv_2305_17139.iceCreamSharkCausalSpace_isTrivialCausalKernel_one`
- `Papers.arxiv_2305_17139.riceMarketCovMatrix`
- `Papers.arxiv_2305_17139.posSemidef_riceMarketCovMatrix`
- `Papers.arxiv_2305_17139.riceMarketP`
- `Papers.arxiv_2305_17139.instIsProbabilityMeasureRiceMarketP`
- `Papers.arxiv_2305_17139.riceMarketCausalSpace`
- `Papers.arxiv_2305_17139.riceMarketCausalSpace_obs`
- `Papers.arxiv_2305_17139.riceMarketCausalSpace_cov_neg`
- `Papers.arxiv_2305_17139.riceMarketCausalSpace_kernel_zero_at_three`
- `Papers.arxiv_2305_17139.riceMarketCausalSpace_kernel_one_at_six`
- `Papers.arxiv_2305_17139.riceMarketCausalSpace_mutual_active`
- `Papers.arxiv_2305_17139.riceMarketCausalSpace_not_reversibility_at_empty`
- `Papers.arxiv_2305_17139.riceMarketCausalSpace_not_satisfiesReversibility`

## Source correspondence

- `neurips2023_final.tex`, Section 4.1 (`\label{SSconfounders}`, Example 4.1 `\label{Eiceshark}`,
  lines 321–335): `iceCreamSharkCovMatrix`, `iceCreamSharkP`, `iceCreamSharkCausalSpace`,
  `iceCreamSharkCausalSpace_cov_pos`, `iceCreamSharkCausalSpace_not_indepFun`,
  `iceCreamSharkCausalSpace_isTrivialCausalKernel_zero`,
  `iceCreamSharkCausalSpace_isTrivialCausalKernel_one`.
- `neurips2023_final.tex`, Section 4.2 (`\label{SScycles}`, Example 4.2 `\label{Erice}`,
  lines 337–355) & Remark 3.2(iii) (`\label{Rscm}`, line 267): `riceMarketCovMatrix`,
  `riceMarketP`, `riceMarketCausalSpace`, `riceMarketCausalSpace_cov_neg`,
  `riceMarketCausalSpace_kernel_zero_at_three`, `riceMarketCausalSpace_kernel_one_at_six`,
  `riceMarketCausalSpace_mutual_active`, `riceMarketCausalSpace_not_reversibility_at_empty`,
  `riceMarketCausalSpace_not_satisfiesReversibility`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Ice Cream Sales and Shark Attacks — Confounders without Causation (Example 4.1) -/

section IceCreamShark

/-- Positively correlated covariance matrix `[[2, 1], [1, 2]]` for ice cream sales and shark
attacks. -/
def iceCreamSharkCovMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 2]]

/-- Positive semidefiniteness of `iceCreamSharkCovMatrix` (`2 x₀² + 2 x₀ x₁ + 2 x₁² =
(x₀ + x₁)² + x₀² + x₁² ≥ 0`). -/
theorem posSemidef_iceCreamSharkCovMatrix : iceCreamSharkCovMatrix.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [iceCreamSharkCovMatrix]
  · simp [Fin.sum_univ_two, dotProduct, mulVec, iceCreamSharkCovMatrix]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Positively correlated bivariate Gaussian distribution for ice cream sales (`0`) and shark
attacks (`1`). -/
noncomputable def iceCreamSharkP : Measure (Fin 2 → ℝ) :=
  bivariateGaussianPi ![0, 0] iceCreamSharkCovMatrix

instance instIsProbabilityMeasureIceCreamSharkP : IsProbabilityMeasure iceCreamSharkP :=
  instIsProbabilityMeasureBivariateGaussianPi _ _

private instance instIsProbabilityMeasureIceCreamSharkMarginal (i : Fin 2) :
    IsProbabilityMeasure (iceCreamSharkP.map (fun ω ↦ ω i)) :=
  ⟨by rw [Measure.map_apply (measurable_pi_apply i) .univ, preimage_univ, measure_univ]⟩

/-- Two-variable causal space on `Fin 2 → ℝ` modeling observational dependence (`cov = 1 > 0`)
between ice cream sales and shark attacks with zero causal effect in either direction. -/
noncomputable def iceCreamSharkCausalSpace : CausalSpace (fun _ : Fin 2 ↦ ℝ) :=
  twoCoordCausalSpace iceCreamSharkP
    (Kernel.const ℝ (iceCreamSharkP.map (fun ω ↦ ω 1)))
    (Kernel.const ℝ (iceCreamSharkP.map (fun ω ↦ ω 0)))

@[simp]
theorem iceCreamSharkCausalSpace_obs : iceCreamSharkCausalSpace.obs = iceCreamSharkP :=
  twoCoordCausalSpace_obs _ _ _

/-- Ice cream sales and shark attacks have strictly positive observational covariance `1 > 0`. -/
theorem iceCreamSharkCausalSpace_cov_pos :
    0 < cov[fun ω ↦ ω 0, fun ω ↦ ω 1; iceCreamSharkCausalSpace.obs] := by
  have hcov : cov[fun ω ↦ ω 0, fun ω ↦ ω 1; iceCreamSharkCausalSpace.obs] = 1 := by
    simpa [iceCreamSharkP, iceCreamSharkCovMatrix] using
      covariance_eval_bivariateGaussianPi posSemidef_iceCreamSharkCovMatrix (μ := ![0, 0]) 0 1
  linarith

/-- Coordinates `0` and `1` are statistically dependent (`¬ IndepFun`) under
`iceCreamSharkCausalSpace.obs`. -/
theorem iceCreamSharkCausalSpace_not_indepFun :
    ¬ IndepFun (fun ω ↦ ω 0) (fun ω ↦ ω 1) iceCreamSharkCausalSpace.obs := by
  intro hind
  have hm0 : MemLp (fun ω : Fin 2 → ℝ ↦ ω 0) 2 iceCreamSharkCausalSpace.obs := by
    rw [iceCreamSharkCausalSpace_obs]
    exact memLp_two_eval_bivariateGaussianPi posSemidef_iceCreamSharkCovMatrix 0
  have hm1 : MemLp (fun ω : Fin 2 → ℝ ↦ ω 1) 2 iceCreamSharkCausalSpace.obs := by
    rw [iceCreamSharkCausalSpace_obs]
    exact memLp_two_eval_bivariateGaussianPi posSemidef_iceCreamSharkCovMatrix 1
  have hzero := hind.covariance_eq_zero hm0 hm1
  exact (ne_of_gt iceCreamSharkCausalSpace_cov_pos) hzero

/-- Ice cream sales `{0}` has a trivial causal kernel (no causal effect on shark attacks `{1}`). -/
theorem iceCreamSharkCausalSpace_isTrivialCausalKernel_zero :
    IsTrivialCausalKernel iceCreamSharkCausalSpace {0} := by
  unfold iceCreamSharkCausalSpace
  exact twoCoordCausalSpace_isTrivialCausalKernel_zero _ _ _ fun _ ↦ rfl

/-- Shark attacks `{1}` has a trivial causal kernel (no causal effect on ice cream sales `{0}`). -/
theorem iceCreamSharkCausalSpace_isTrivialCausalKernel_one :
    IsTrivialCausalKernel iceCreamSharkCausalSpace {1} := by
  unfold iceCreamSharkCausalSpace
  exact twoCoordCausalSpace_isTrivialCausalKernel_one _ _ _ fun _ ↦ rfl

end IceCreamShark

/-! ### 2. Rice Supply and Price — Cyclic Causality (Example 4.2) -/

section RiceMarket

/-- Negatively correlated covariance matrix `[[2, -1], [-1, 2]]` for rice supply and price. -/
def riceMarketCovMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, -1], ![-1, 2]]

/-- Positive semidefiniteness of `riceMarketCovMatrix` (`2 x₀² - 2 x₀ x₁ + 2 x₁² =
(x₀ - x₁)² + x₀² + x₁² ≥ 0`). -/
theorem posSemidef_riceMarketCovMatrix : riceMarketCovMatrix.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [riceMarketCovMatrix]
  · simp [Fin.sum_univ_two, dotProduct, mulVec, riceMarketCovMatrix]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Negatively correlated bivariate Gaussian observational distribution for rice supply (`0`, in
million tonnes) and price (`1`, in thousand KRW per kg). -/
noncomputable def riceMarketP : Measure (Fin 2 → ℝ) :=
  bivariateGaussianPi ![3, 6] riceMarketCovMatrix

instance instIsProbabilityMeasureRiceMarketP : IsProbabilityMeasure riceMarketP :=
  instIsProbabilityMeasureBivariateGaussianPi _ _

/-- Cyclic two-coordinate causal space for rice supply (`0`) and price (`1`), where stabilizing
supply at `r` induces price distribution `gaussianReal (6 - 0.5 * r) 0.25` and fixing price at `p`
induces supply distribution `gaussianReal (1 + 0.5 * p) 0.25`. -/
noncomputable def riceMarketCausalSpace : CausalSpace (fun _ : Fin 2 ↦ ℝ) :=
  twoCoordCausalSpace riceMarketP
    (gaussianKernel (fun r ↦ 6 - (1 / 2 : ℝ) * r) (by fun_prop) (1 / 4))
    (gaussianKernel (fun p ↦ 1 + (1 / 2 : ℝ) * p) (by fun_prop) (1 / 4))

@[simp]
theorem riceMarketCausalSpace_obs : riceMarketCausalSpace.obs = riceMarketP :=
  twoCoordCausalSpace_obs _ _ _

/-- Observational covariance between rice supply and price is strictly negative (`-1 < 0`). -/
theorem riceMarketCausalSpace_cov_neg :
    cov[fun ω ↦ ω 0, fun ω ↦ ω 1; riceMarketCausalSpace.obs] < 0 := by
  have hcov : cov[fun ω ↦ ω 0, fun ω ↦ ω 1; riceMarketCausalSpace.obs] = -1 := by
    simpa [riceMarketP, riceMarketCovMatrix] using
      covariance_eval_bivariateGaussianPi posSemidef_riceMarketCovMatrix (μ := ![3, 6]) 0 1
  linarith

/-- Stabilizing rice supply at `3` million tonnes yields a Gaussian price distribution with mean
`4.5` (`9 / 2`) and variance `0.25` (`1 / 4`, standard deviation `0.5`). -/
theorem riceMarketCausalSpace_kernel_zero_at_three (y : ℝ) :
    (riceMarketCausalSpace.kernel {0} ![3, y]).map (fun v ↦ v 1) =
      gaussianReal (9 / 2 : ℝ) (1 / 4 : ℝ≥0) := by
  unfold riceMarketCausalSpace
  rw [twoCoordCausalSpace_kernel_zero_map_snd, gaussianKernel_apply]
  norm_num

/-- Fixing rice price at `6` (thousand KRW per kg) yields a Gaussian supply distribution with mean
`4` and variance `0.25` (`1 / 4`, standard deviation `0.5`). -/
theorem riceMarketCausalSpace_kernel_one_at_six (x : ℝ) :
    (riceMarketCausalSpace.kernel {1} ![x, 6]).map (fun v ↦ v 0) =
      gaussianReal (4 : ℝ) (1 / 4 : ℝ≥0) := by
  unfold riceMarketCausalSpace
  rw [twoCoordCausalSpace_kernel_one_map_fst, gaussianKernel_apply]
  norm_num

/-- Mutual active causal effects (cyclic causation): rice supply `{0}` has an active causal effect
on price `{1}`, and price `{1}` simultaneously has an active causal effect on supply `{0}`. -/
theorem riceMarketCausalSpace_mutual_active :
    riceMarketCausalSpace.HasActiveCausalEffectSigma {0}
      (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {1}) ∧
    riceMarketCausalSpace.HasActiveCausalEffectSigma {1}
      (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0}) := by
  refine ⟨?_, ?_⟩
  · refine hasActiveCausalEffect_coord_of_map_ne riceMarketCausalSpace {0} 1
      (ω₁ := ![0, 0]) (ω₂ := ![2, 0]) ?_
    change ((riceMarketCausalSpace.kernel {0} ![0, 0]).map fun v ↦ v 1) ≠
      ((riceMarketCausalSpace.kernel {0} ![2, 0]).map fun v ↦ v 1)
    unfold riceMarketCausalSpace
    rw [twoCoordCausalSpace_kernel_zero_map_snd, twoCoordCausalSpace_kernel_zero_map_snd,
      gaussianKernel_apply, gaussianKernel_apply, ne_eq, gaussianReal_ext_iff]
    norm_num
  · refine hasActiveCausalEffect_coord_of_map_ne riceMarketCausalSpace {1} 0
      (ω₁ := ![0, 0]) (ω₂ := ![0, 2]) ?_
    change ((riceMarketCausalSpace.kernel {1} ![0, 0]).map fun v ↦ v 0) ≠
      ((riceMarketCausalSpace.kernel {1} ![0, 2]).map fun v ↦ v 0)
    unfold riceMarketCausalSpace
    rw [twoCoordCausalSpace_kernel_one_map_fst, twoCoordCausalSpace_kernel_one_map_fst,
      gaussianKernel_apply, gaussianKernel_apply, ne_eq, gaussianReal_ext_iff]
    norm_num

private lemma lintegral_gaussianReal_affine (μ b a : ℝ) (v w : ℝ≥0) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ x, gaussianReal (b + a * x) w B ∂gaussianReal μ v =
      gaussianReal (b + a * μ) ((a ^ 2).toNNReal * v + w) B := by
  let ν : Measure (ℝ × ℝ) := (gaussianReal μ v).prod (gaussianReal b w)
  let X : ℝ × ℝ → ℝ := Prod.snd
  let Y : ℝ × ℝ → ℝ := fun p ↦ a * p.1
  have hmeas_XY : Measurable (X + Y) := measurable_snd.add (measurable_fst.const_mul a)
  have hfst : HasLaw Prod.fst (gaussianReal μ v) ν := ⟨measurable_fst.aemeasurable, by simp [ν]⟩
  have hX : HasLaw X (gaussianReal b w) ν := ⟨measurable_snd.aemeasurable, by simp [X, ν]⟩
  have hsq : NNReal.mk (a ^ 2) (sq_nonneg a) = (a ^ 2).toNNReal := by
    rw [← NNReal.coe_inj, NNReal.coe_mk, Real.coe_toNNReal (a ^ 2) (sq_nonneg a)]
  have hY : HasLaw Y (gaussianReal (a * μ) ((a ^ 2).toNNReal * v)) ν := by
    rw [← hsq]
    exact gaussianReal_const_mul hfst a
  have hind₀ : IndepFun Prod.fst Prod.snd ν := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s₁ s₂ hs₁ hs₂
    have hrect : (Prod.fst ⁻¹' s₁) ∩ (Prod.snd ⁻¹' s₂) = s₁ ×ˢ s₂ := rfl
    rw [hrect, Measure.prod_prod, ← Measure.map_apply measurable_fst hs₁,
      ← Measure.map_apply measurable_snd hs₂, hfst.map_eq, hX.map_eq]
  have hind : IndepFun X Y ν := hind₀.symm.comp measurable_id (measurable_const_mul a)
  have hsum : ν.map (X + Y) = gaussianReal (b + a * μ) (w + (a ^ 2).toNNReal * v) :=
    gaussianReal_add_gaussianReal_of_indepFun hind hX hY
  have heval : (ν.map (X + Y)) B =
      ∫⁻ x, gaussianReal (b + a * x) w B ∂gaussianReal μ v := by
    rw [Measure.map_apply hmeas_XY hB, Measure.prod_apply (hmeas_XY hB)]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' ((X + Y) ⁻¹' B) = (fun y ↦ y + a * x) ⁻¹' B := rfl
    rw [hpre, ← Measure.map_apply (measurable_add_const (a * x)) hB,
      gaussianReal_map_add_const (a * x)]
  rw [← heval, hsum, add_comm w]

private lemma eq_eval_preimage_zero {D : Set (Fin 2 → ℝ)}
    (hD : MeasurableSet[cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0}] D) :
    ∃ S₀ : Set ℝ, MeasurableSet S₀ ∧ D = (fun v : Fin 2 → ℝ ↦ v 0) ⁻¹' S₀ := by
  rw [cylinderEvents_eq_comap_domRestrict] at hD
  rcases hD with ⟨B₀, hB₀, rfl⟩
  let e : ℝ → (∀ s : ({0} : Set (Fin 2)), ℝ) := fun x _ ↦ x
  have he : Measurable e := measurable_pi_iff.mpr fun _ ↦ measurable_id
  refine ⟨e ⁻¹' B₀, he hB₀, ?_⟩
  ext v
  have hdom : ({0} : Set (Fin 2)).domRestrict v = e (v 0) := by
    ext ⟨j, hj⟩; rcases mem_singleton_iff.mp hj with rfl; rfl
  simp [hdom]

private lemma eq_eval_preimage_one {B : Set (Fin 2 → ℝ)}
    (hB : MeasurableSet[cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {1}] B) :
    ∃ S₁ : Set ℝ, MeasurableSet S₁ ∧ B = (fun v : Fin 2 → ℝ ↦ v 1) ⁻¹' S₁ := by
  rw [cylinderEvents_eq_comap_domRestrict] at hB
  rcases hB with ⟨B₀, hB₀, rfl⟩
  let e : ℝ → (∀ s : ({1} : Set (Fin 2)), ℝ) := fun y _ ↦ y
  have he : Measurable e := measurable_pi_iff.mpr fun _ ↦ measurable_id
  refine ⟨e ⁻¹' B₀, he hB₀, ?_⟩
  ext v
  have hdom : ({1} : Set (Fin 2)).domRestrict v = e (v 1) := by
    ext ⟨j, hj⟩; rcases mem_singleton_iff.mp hj with rfl; rfl
  simp [hdom]

/-- In `riceMarketCausalSpace`, Reversibility fails already at $S = \emptyset$ (with $R = \{0\}$
and $U = \{1\}$): there exist probability measures $\mathbb{Q}$ on $\mathscr{H}_\emptyset$,
$\mathbb{Q}_1$ on $\mathscr{H}_{\emptyset \cup \{0\}}$, and $\mathbb{Q}_2$ on
$\mathscr{H}_{\emptyset \cup \{1\}}$ restricting to $\mathbb{Q}$ on $\mathscr{H}_\emptyset$ whose
mutual interventional distributions match $\mathbb{Q}_2$ on $\mathscr{H}_{\{1\}}$ and $\mathbb{Q}_1$
on $\mathscr{H}_{\{0\}}$, while $\mathbb{P}^{\mathrm{do}(\emptyset, \mathbb{Q})}$ disagrees with
$\mathbb{Q}_1$ on $\mathscr{H}_{\{0\}}$. -/
theorem riceMarketCausalSpace_not_reversibility_at_empty :
    ∃ (Q : @Measure (Fin 2 → ℝ) (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) ∅))
      (Q₁ : @Measure (Fin 2 → ℝ) (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) (∅ ∪ {0})))
      (Q₂ : @Measure (Fin 2 → ℝ) (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) (∅ ∪ {1}))),
      @IsProbabilityMeasure _ (cylinderEvents ∅) Q ∧
      @IsProbabilityMeasure _ (cylinderEvents (∅ ∪ {0})) Q₁ ∧
      @IsProbabilityMeasure _ (cylinderEvents (∅ ∪ {1})) Q₂ ∧
      Q₁.trim (cylinderEvents_mono subset_union_left) = Q ∧
      Q₂.trim (cylinderEvents_mono subset_union_left) = Q ∧
      (∀ B, MeasurableSet[cylinderEvents {1}] B →
        riceMarketCausalSpace.interveneObs (∅ ∪ {0}) Q₁ B = Q₂ B) ∧
      (∀ D, MeasurableSet[cylinderEvents {0}] D →
        riceMarketCausalSpace.interveneObs (∅ ∪ {1}) Q₂ D = Q₁ D) ∧
      ∃ A, MeasurableSet[cylinderEvents {0}] A ∧
        riceMarketCausalSpace.interveneObs ∅ Q A ≠ Q₁ A := by
  let E : Fin 2 → Type := fun _ ↦ ℝ
  let μ₀ : Measure ℝ := gaussianReal (16 / 5) (1 / 3)
  let μ₁ : Measure ℝ := gaussianReal (22 / 5) (1 / 3)
  let inj₀ : ℝ → Fin 2 → ℝ := fun x ↦ ![x, 0]
  let inj₁ : ℝ → Fin 2 → ℝ := fun y ↦ ![0, y]
  have hinj₀ : Measurable inj₀ := measurable_vecTwo.comp (measurable_id.prodMk measurable_const)
  have hinj₁ : Measurable inj₁ := measurable_vecTwo.comp (measurable_const.prodMk measurable_id)
  let P₁ : Measure (Fin 2 → ℝ) := μ₀.map inj₀
  let P₂ : Measure (Fin 2 → ℝ) := μ₁.map inj₁
  have hP₁ : IsProbabilityMeasure P₁ :=
    ⟨by rw [Measure.map_apply hinj₀ .univ, preimage_univ, measure_univ]⟩
  have hP₂ : IsProbabilityMeasure P₂ :=
    ⟨by rw [Measure.map_apply hinj₁ .univ, preimage_univ, measure_univ]⟩
  let Q : @Measure (Fin 2 → ℝ) (cylinderEvents (X := E) ∅) :=
    riceMarketP.trim cylinderEvents_le_pi
  let Q₁ : @Measure (Fin 2 → ℝ) (cylinderEvents (X := E) (∅ ∪ {0})) :=
    P₁.trim cylinderEvents_le_pi
  let Q₂ : @Measure (Fin 2 → ℝ) (cylinderEvents (X := E) (∅ ∪ {1})) :=
    P₂.trim cylinderEvents_le_pi
  have hQ : @IsProbabilityMeasure _ (cylinderEvents (X := E) ∅) Q :=
    ⟨by rw [trim_measurableSet_eq cylinderEvents_le_pi
          (@MeasurableSet.univ _ (cylinderEvents (X := E) ∅)), measure_univ]⟩
  have hQ₁ : @IsProbabilityMeasure _ (cylinderEvents (X := E) (∅ ∪ {0})) Q₁ :=
    ⟨by rw [trim_measurableSet_eq cylinderEvents_le_pi
          (@MeasurableSet.univ _ (cylinderEvents (X := E) (∅ ∪ {0}))), measure_univ]⟩
  have hQ₂ : @IsProbabilityMeasure _ (cylinderEvents (X := E) (∅ ∪ {1})) Q₂ :=
    ⟨by rw [trim_measurableSet_eq cylinderEvents_le_pi
          (@MeasurableSet.univ _ (cylinderEvents (X := E) (∅ ∪ {1}))), measure_univ]⟩
  have hbot_eq : ∀ (ν : @Measure (Fin 2 → ℝ) (cylinderEvents (X := E) ∅)),
      @IsProbabilityMeasure _ (cylinderEvents (X := E) ∅) ν → ν = Q := by
    intro ν hν
    refine @Measure.ext _ (cylinderEvents (X := E) ∅) ν Q fun A hA ↦ ?_
    rw [cylinderEvents_empty] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · rw [@measure_univ _ (cylinderEvents (X := E) ∅) ν hν,
        @measure_univ _ (cylinderEvents (X := E) ∅) Q hQ]
  have ht₁ : Q₁.trim (cylinderEvents_mono subset_union_left) = Q :=
    hbot_eq _ ⟨by
      rw [trim_measurableSet_eq (cylinderEvents_mono (X := E) (subset_union_left (t := {0})))
        (@MeasurableSet.univ _ (cylinderEvents (X := E) ∅)),
        @measure_univ _ (cylinderEvents (X := E) (∅ ∪ {0})) Q₁ hQ₁]⟩
  have ht₂ : Q₂.trim (cylinderEvents_mono subset_union_left) = Q :=
    hbot_eq _ ⟨by
      rw [trim_measurableSet_eq (cylinderEvents_mono (X := E) (subset_union_left (t := {1})))
        (@MeasurableSet.univ _ (cylinderEvents (X := E) ∅)),
        @measure_univ _ (cylinderEvents (X := E) (∅ ∪ {1})) Q₂ hQ₂]⟩
  refine ⟨Q, Q₁, Q₂, hQ, hQ₁, hQ₂, ht₁, ht₂, ?_, ?_, ?_⟩
  · intro B hB
    rcases eq_eval_preimage_one hB with ⟨S₁, hS₁, rfl⟩
    have hB_pi : MeasurableSet ((fun v : Fin 2 → ℝ ↦ v 1) ⁻¹' S₁) := measurable_pi_apply 1 hS₁
    have hB_u1 : MeasurableSet[cylinderEvents (X := E) (∅ ∪ {1})]
        ((fun v : Fin 2 → ℝ ↦ v 1) ⁻¹' S₁) :=
      cylinderEvents_mono subset_union_right _ hB
    have hRHS : Q₂ ((fun v : Fin 2 → ℝ ↦ v 1) ⁻¹' S₁) = μ₁ S₁ := by
      rw [trim_measurableSet_eq cylinderEvents_le_pi hB_u1, Measure.map_apply hinj₁ hB_pi]
      rfl
    rw [hRHS, riceMarketCausalSpace.interveneObs_apply (∅ ∪ {0}) Q₁ hB_pi]
    have hK0 : ∀ ω : Fin 2 → ℝ,
        riceMarketCausalSpace.kernel (∅ ∪ {0}) ω ((fun v : Fin 2 → ℝ ↦ v 1) ⁻¹' S₁) =
          gaussianReal (6 + (-1 / 2 : ℝ) * ω 0) (1 / 4) S₁ := by
      intro ω
      have hm_inj : Measurable (fun y : ℝ ↦ (![ω 0, y] : Fin 2 → ℝ)) :=
        measurable_vecTwo.comp (measurable_const.prodMk measurable_id)
      unfold riceMarketCausalSpace
      rw [twoCoordCausalSpace_kernel_of_mem_of_notMem _ _ _ (by simp) (by simp) ω,
        Measure.map_apply hm_inj hB_pi, gaussianKernel_apply]
      have hpre : (fun y : ℝ ↦ (![ω 0, y] : Fin 2 → ℝ)) ⁻¹'
          ((fun v : Fin 2 → ℝ ↦ v 1) ⁻¹' S₁) = S₁ := rfl
      have hlin : 6 - (1 / 2 : ℝ) * ω 0 = 6 + (-1 / 2 : ℝ) * ω 0 := by ring
      rw [hpre, hlin]
    have hLHS_congr :
        @lintegral _ (cylinderEvents (X := E) (∅ ∪ {0})) Q₁
          (fun ω ↦ riceMarketCausalSpace.kernel (∅ ∪ {0}) ω
            ((fun v : Fin 2 → ℝ ↦ v 1) ⁻¹' S₁)) =
        @lintegral _ (cylinderEvents (X := E) (∅ ∪ {0})) Q₁
          (fun ω ↦ gaussianReal (6 + (-1 / 2 : ℝ) * ω 0) (1 / 4) S₁) :=
      @lintegral_congr _ (cylinderEvents (X := E) (∅ ∪ {0})) _ _ _ hK0
    rw [hLHS_congr]
    have hg_meas : Measurable (fun x : ℝ ↦ gaussianReal (6 + (-1 / 2 : ℝ) * x) (1 / 4) S₁) := by
      have h := (gaussianKernel (fun x ↦ 6 +
        (-1 / 2 : ℝ) * x) (by fun_prop) (1 / 4)).measurable_coe hS₁
      simp only [gaussianKernel_apply] at h
      exact h
    have heval0 : Measurable[cylinderEvents (X := E) (∅ ∪ {0}), inferInstance]
        (fun ω : Fin 2 → ℝ ↦ ω 0) := measurable_cylinderEvent_apply (by simp)
    have hg_comp0 : Measurable[cylinderEvents (X := E) (∅ ∪ {0})]
        (fun ω : Fin 2 → ℝ ↦ gaussianReal (6 + (-1 / 2 : ℝ) * ω 0) (1 / 4) S₁) :=
      hg_meas.comp heval0
    have hg_pi0 : Measurable
        (fun ω : Fin 2 → ℝ ↦ gaussianReal (6 + (-1 / 2 : ℝ) * ω 0) (1 / 4) S₁) :=
      hg_meas.comp (measurable_pi_apply 0)
    dsimp only [Q₁, P₁]
    rw [lintegral_trim cylinderEvents_le_pi hg_comp0, lintegral_map hg_pi0 hinj₀]
    dsimp only [inj₀, Matrix.cons_val_zero, μ₀, μ₁]
    rw [lintegral_gaussianReal_affine (16 / 5) 6 (-1 / 2) (1 / 3) (1 / 4) hS₁]
    congr 2
    · norm_num
    · rw [← NNReal.coe_inj]; norm_num
  · intro D hD
    rcases eq_eval_preimage_zero hD with ⟨S₀, hS₀, rfl⟩
    have hD_pi : MeasurableSet ((fun v : Fin 2 → ℝ ↦ v 0) ⁻¹' S₀) := measurable_pi_apply 0 hS₀
    have hD_u0 : MeasurableSet[cylinderEvents (X := E) (∅ ∪ {0})]
        ((fun v : Fin 2 → ℝ ↦ v 0) ⁻¹' S₀) :=
      cylinderEvents_mono subset_union_right _ hD
    have hRHS : Q₁ ((fun v : Fin 2 → ℝ ↦ v 0) ⁻¹' S₀) = μ₀ S₀ := by
      rw [trim_measurableSet_eq cylinderEvents_le_pi hD_u0, Measure.map_apply hinj₀ hD_pi]
      rfl
    rw [hRHS, riceMarketCausalSpace.interveneObs_apply (∅ ∪ {1}) Q₂ hD_pi]
    have hK1 : ∀ ω : Fin 2 → ℝ,
        riceMarketCausalSpace.kernel (∅ ∪ {1}) ω ((fun v : Fin 2 → ℝ ↦ v 0) ⁻¹' S₀) =
          gaussianReal (1 + (1 / 2 : ℝ) * ω 1) (1 / 4) S₀ := by
      intro ω
      have hm_inj : Measurable (fun x : ℝ ↦ (![x, ω 1] : Fin 2 → ℝ)) :=
        measurable_vecTwo.comp (measurable_id.prodMk measurable_const)
      unfold riceMarketCausalSpace
      rw [twoCoordCausalSpace_kernel_of_notMem_of_mem _ _ _ (by simp) (by simp) ω,
        Measure.map_apply hm_inj hD_pi, gaussianKernel_apply]
      rfl
    have hLHS_congr :
        @lintegral _ (cylinderEvents (X := E) (∅ ∪ {1})) Q₂
          (fun ω ↦ riceMarketCausalSpace.kernel (∅ ∪ {1}) ω
            ((fun v : Fin 2 → ℝ ↦ v 0) ⁻¹' S₀)) =
        @lintegral _ (cylinderEvents (X := E) (∅ ∪ {1})) Q₂
          (fun ω ↦ gaussianReal (1 + (1 / 2 : ℝ) * ω 1) (1 / 4) S₀) :=
      @lintegral_congr _ (cylinderEvents (X := E) (∅ ∪ {1})) _ _ _ hK1
    rw [hLHS_congr]
    have hg_meas : Measurable (fun y : ℝ ↦ gaussianReal (1 + (1 / 2 : ℝ) * y) (1 / 4) S₀) := by
      have h := (gaussianKernel (fun y ↦ 1 +
        (1 / 2 : ℝ) * y) (by fun_prop) (1 / 4)).measurable_coe hS₀
      simp only [gaussianKernel_apply] at h
      exact h
    have heval1 : Measurable[cylinderEvents (X := E) (∅ ∪ {1}), inferInstance]
        (fun ω : Fin 2 → ℝ ↦ ω 1) := measurable_cylinderEvent_apply (by simp)
    have hg_comp1 : Measurable[cylinderEvents (X := E) (∅ ∪ {1})]
        (fun ω : Fin 2 → ℝ ↦ gaussianReal (1 + (1 / 2 : ℝ) * ω 1) (1 / 4) S₀) :=
      hg_meas.comp heval1
    have hg_pi1 : Measurable
        (fun ω : Fin 2 → ℝ ↦ gaussianReal (1 + (1 / 2 : ℝ) * ω 1) (1 / 4) S₀) :=
      hg_meas.comp (measurable_pi_apply 1)
    dsimp only [Q₂, P₂]
    rw [lintegral_trim cylinderEvents_le_pi hg_comp1, lintegral_map hg_pi1 hinj₁]
    dsimp only [inj₁, Matrix.cons_val_one, Matrix.cons_val_zero, μ₀, μ₁]
    rw [lintegral_gaussianReal_affine (22 / 5) 1 (1 / 2) (1 / 3) (1 / 4) hS₀]
    congr 2
    · norm_num
    · rw [← NNReal.coe_inj]; norm_num
  · have hP0 : riceMarketP.map (fun v : Fin 2 → ℝ ↦ v 0) = gaussianReal 3 2 := by
      rw [riceMarketP, bivariateGaussianPi_map_eval posSemidef_riceMarketCovMatrix 0]
      norm_num [riceMarketCovMatrix]
    have hne_gauss : gaussianReal 3 2 ≠ μ₀ := by
      dsimp only [μ₀]
      rw [ne_eq, gaussianReal_ext_iff]
      norm_num
    have hex : ∃ S₀ : Set ℝ, MeasurableSet S₀ ∧
        (riceMarketP.map (fun v : Fin 2 → ℝ ↦ v 0)) S₀ ≠ μ₀ S₀ := by
      by_contra! hall
      exact hne_gauss (hP0 ▸ Measure.ext hall)
    obtain ⟨S₀, hS₀, hS₀_ne⟩ := hex
    let A : Set (Fin 2 → ℝ) := (fun v : Fin 2 → ℝ ↦ v 0) ⁻¹' S₀
    have hA0 : MeasurableSet[cylinderEvents (X := E) {0}] A :=
      measurable_cylinderEvent_apply (mem_singleton 0) hS₀
    have hAu0 : MeasurableSet[cylinderEvents (X := E) (∅ ∪ {0})] A :=
      cylinderEvents_mono subset_union_right _ hA0
    have hApi : MeasurableSet A := measurable_pi_apply 0 hS₀
    refine ⟨A, hA0, ?_⟩
    have _ : @IsProbabilityMeasure _ (cylinderEvents (X := E) ∅) Q := hQ
    rw [interveneObs_empty riceMarketCausalSpace Q, riceMarketCausalSpace_obs,
      trim_measurableSet_eq cylinderEvents_le_pi hAu0]
    have hLHS : riceMarketP A = (riceMarketP.map (fun v : Fin 2 → ℝ ↦ v 0)) S₀ :=
      (Measure.map_apply (measurable_pi_apply 0) hS₀).symm
    have hRHS : P₁ A = μ₀ S₀ := by
      rw [Measure.map_apply hinj₀ hApi]
      rfl
    rw [hLHS, hRHS]
    exact hS₀_ne

/-- The cyclic rice-market causal space violates `SatisfiesReversibility`. -/
theorem riceMarketCausalSpace_not_satisfiesReversibility :
    ¬ SatisfiesReversibility riceMarketCausalSpace := by
  intro hrev
  obtain ⟨Q, Q₁, Q₂, hQ, hQ₁, hQ₂, ht₁, ht₂, hB, hD, A, hA, hne⟩ :=
    riceMarketCausalSpace_not_reversibility_at_empty
  exact hne ((satisfiesReversibility_iff riceMarketCausalSpace).mp hrev ∅ {0} {1} Q Q₁ Q₂
    hQ hQ₁ hQ₂ ht₁ ht₂ hB hD A hA)

end RiceMarket

end Papers.arxiv_2305_17139
