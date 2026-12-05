module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2304_02355/README.md.
-/

public import Papers.arxiv_2304_02355.GameSetup
public import Papers.arxiv_2304_02355.GaussianGrowth

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian Sampling Densities and Mixed-Strategy Pseudo-Gradient

Formalization of the Gaussian query densities, Lebesgue-to-Gaussian change-of-variables bridge,
mixed-strategy cost functions, mixed-strategy pseudo-gradient, and its integral representation,
continuity, and uniform boundedness from Section III and Section IV
of Tatarenko and Kamgarpour (`arXiv:2304.02355v2`).

## Main declarations

- `Papers.arxiv_2304_02355.playerGaussianPDF`, `Papers.arxiv_2304_02355.jointGaussianPDF`,
  `Papers.arxiv_2304_02355.playerGaussianPDF_eq_prod_gaussianPDFReal`,
  `Papers.arxiv_2304_02355.jointGaussianPDF_eq_prod_gaussianPDFReal`,
  `Papers.arxiv_2304_02355.jointGaussianPDF_add_smul`,
  `Papers.arxiv_2304_02355.finrank_jointAction`: isotropic player and joint Gaussian densities and
  factorizations.
- `Papers.arxiv_2304_02355.integrable_smul_jointGaussianPDF_iff`,
  `Papers.arxiv_2304_02355.integral_smul_jointGaussianPDF_eq_stdGaussian`,
  `Papers.arxiv_2304_02355.integral_mul_jointGaussianPDF_eq_stdGaussian`: Lebesgue density to
  standard Gaussian change-of-variables bridge on `JointAction N d`.
- `Papers.arxiv_2304_02355.mixedCost`,
  `Papers.arxiv_2304_02355.mixedCost_eq_integral_stdGaussian`,
  `Papers.arxiv_2304_02355.mixedPseudoGrad`,
  `Papers.arxiv_2304_02355.hasFDerivAt_mixedCost_update`,
  `Papers.arxiv_2304_02355.mixedPseudoGrad_eq_integral_stdGaussian`,
  `Papers.arxiv_2304_02355.mixedPseudoGrad_apply_eq_integral_stdGaussian`,
  `Papers.arxiv_2304_02355.mixedPseudoGrad_apply_eq_integral_jointGaussianPDF`: smoothed mixed
  costs and mixed-strategy pseudo-gradient representation via differentiation under the Gaussian
  integral.
- `Papers.arxiv_2304_02355.IsConvexGame.exists_norm_costPseudoGradient_le_const_mul_exp`,
  `Papers.arxiv_2304_02355.integrable_cost_add_smul_stdGaussian`,
  `Papers.arxiv_2304_02355.integrable_costPseudoGradient_add_smul_stdGaussian`,
  `Papers.arxiv_2304_02355.continuous_mixedPseudoGrad`,
  `Papers.arxiv_2304_02355.exists_bound_norm_mixedPseudoGrad`: sub-Gaussian integrability,
  continuity, and uniform boundedness on compact strategy sets.

## Source correspondence

Anchored to `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`),
Section III and Section IV:

- Eqs. (2) and (5) (`\label{eq:density}`, L361–363; `\label{eq:densityfull}`, L387–389):
  `playerGaussianPDF` and `jointGaussianPDF`.
- Eqs. (6)–(7) (`\label{eq:mixedJ}`, L392–394; `\label{eq:mapp2}`, L399–401): `mixedCost` and
  `mixedPseudoGrad`.
- Eq. (10) (`\label{eq:gradmix}`, L423–425): `mixedPseudoGrad_apply_eq_integral_jointGaussianPDF`.
- Section IV proof (L580, citing Tatarenko and Kamgarpour 2022, Proposition 2):
  `continuous_mixedPseudoGrad` and `exists_bound_norm_mixedPseudoGrad`.

## Formalization notes

None.
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set GameTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02355

/-! ### Gaussian Sampling Densities and Change of Variables -/

section GaussianDensityAndBridge

/-- Single-player isotropic Gaussian sampling density with mean `μ` and scale `σ` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def playerGaussianPDF (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Real.sqrt (2 * Real.pi) * σ) ^ d)⁻¹ *
    Real.exp (-∑ k : Fin d, (x k - μ k) ^ 2 / (2 * σ ^ 2))

/-- Definitional equality for `Papers.arxiv_2304_02355.playerGaussianPDF`. -/
theorem playerGaussianPDF_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    playerGaussianPDF d μ σ x =
      ((Real.sqrt (2 * Real.pi) * σ) ^ d)⁻¹ *
        Real.exp (-∑ k : Fin d, (x k - μ k) ^ 2 / (2 * σ ^ 2)) := rfl

@[simp, grind =]
theorem playerGaussianPDF_apply (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    playerGaussianPDF d μ σ x =
      ((Real.sqrt (2 * Real.pi) * σ) ^ d)⁻¹ *
        Real.exp (-∑ k : Fin d, (x k - μ k) ^ 2 / (2 * σ ^ 2)) := rfl

/-- `playerGaussianPDF` is nonnegative whenever `0 ≤ σ`. -/
theorem playerGaussianPDF_nonneg {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 ≤ σ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ playerGaussianPDF d μ σ x := by
  rw [playerGaussianPDF_apply]; positivity

/-- `playerGaussianPDF` is strictly positive whenever `0 < σ`. -/
theorem playerGaussianPDF_pos {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < playerGaussianPDF d μ σ x := by
  rw [playerGaussianPDF_apply]; positivity

/-- `playerGaussianPDF d μ σ` is measurable. -/
theorem measurable_playerGaussianPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measurable (playerGaussianPDF d μ σ) := by
  unfold playerGaussianPDF; fun_prop

/-- Joint product Gaussian sampling density on `JointAction N d`. -/
noncomputable def jointGaussianPDF (N d : ℕ) (μ : JointAction N d) (σ : ℝ)
    (x : JointAction N d) : ℝ :=
  ∏ i : Fin N, playerGaussianPDF d (μ i) σ (x i)

/-- Definitional equality for `Papers.arxiv_2304_02355.jointGaussianPDF`. -/
theorem jointGaussianPDF_def (N d : ℕ) (μ : JointAction N d) (σ : ℝ) (x : JointAction N d) :
    jointGaussianPDF N d μ σ x = ∏ i : Fin N, playerGaussianPDF d (μ i) σ (x i) := rfl

@[simp, grind =]
theorem jointGaussianPDF_apply (N d : ℕ) (μ : JointAction N d) (σ : ℝ) (x : JointAction N d) :
    jointGaussianPDF N d μ σ x = ∏ i : Fin N, playerGaussianPDF d (μ i) σ (x i) := rfl

/-- `jointGaussianPDF` is nonnegative whenever `0 ≤ σ`. -/
theorem jointGaussianPDF_nonneg {N d : ℕ} (μ : JointAction N d) {σ : ℝ} (hσ : 0 ≤ σ)
    (x : JointAction N d) : 0 ≤ jointGaussianPDF N d μ σ x :=
  Finset.prod_nonneg fun i _ ↦ playerGaussianPDF_nonneg (μ i) hσ (x i)

/-- `jointGaussianPDF` is strictly positive whenever `0 < σ`. -/
theorem jointGaussianPDF_pos {N d : ℕ} (μ : JointAction N d) {σ : ℝ} (hσ : 0 < σ)
    (x : JointAction N d) : 0 < jointGaussianPDF N d μ σ x :=
  Finset.prod_pos fun i _ ↦ playerGaussianPDF_pos (μ i) hσ (x i)

/-- `jointGaussianPDF N d μ σ` is measurable. -/
theorem measurable_jointGaussianPDF {N d : ℕ} (μ : JointAction N d) (σ : ℝ) :
    Measurable (jointGaussianPDF N d μ σ) := by
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact (measurable_playerGaussianPDF (μ i) σ).comp (PiLp.continuous_apply 2 _ i).measurable

/-- Product factorization of `playerGaussianPDF` into 1-dimensional Mathlib Gaussian PDFs. -/
theorem playerGaussianPDF_eq_prod_gaussianPDFReal {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    playerGaussianPDF d μ σ x =
      ∏ k : Fin d, gaussianPDFReal (μ k) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (x k) := by
  have hnorm : ((Real.sqrt (2 * Real.pi) * σ) ^ d)⁻¹ =
      ∏ _k : Fin d, (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by
    have hsq : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    rw [hsq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  have hexp : Real.exp (-∑ k : Fin d, (x k - μ k) ^ 2 / (2 * σ ^ 2)) =
      ∏ k : Fin d, Real.exp (-(x k - μ k) ^ 2 / (2 * σ ^ 2)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [neg_div]
  rw [playerGaussianPDF_apply, hnorm, hexp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_mk]

/-- Product factorization of `jointGaussianPDF` into coordinate 1-dimensional Gaussian PDFs. -/
theorem jointGaussianPDF_eq_prod_gaussianPDFReal {N d : ℕ} (μ : JointAction N d)
    {σ : ℝ} (hσ : 0 < σ) (x : JointAction N d) :
    jointGaussianPDF N d μ σ x =
      ∏ i : Fin N, ∏ k : Fin d,
        gaussianPDFReal (μ i k) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (x i k) := by
  rw [jointGaussianPDF_apply]
  exact Finset.prod_congr rfl fun i _ ↦ playerGaussianPDF_eq_prod_gaussianPDFReal (μ i) hσ (x i)

/-- Scaling identity for `jointGaussianPDF` evaluated at `μ + σ • z` when `0 < σ`. -/
theorem jointGaussianPDF_add_smul {N d : ℕ} (μ : JointAction N d) {σ : ℝ} (hσ : 0 < σ)
    (z : JointAction N d) :
    jointGaussianPDF N d μ σ (μ + σ • z) =
      (σ ^ (N * d))⁻¹ * ∏ i : Fin N, ∏ k : Fin d, gaussianPDFReal 0 1 (z i k) := by
  rw [jointGaussianPDF_eq_prod_gaussianPDFReal μ hσ]
  have hterm : ∀ (i : Fin N) (k : Fin d),
      gaussianPDFReal (μ i k) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ((μ + σ • z) i k) =
        σ⁻¹ * gaussianPDFReal 0 1 (z i k) := fun i k ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [NNReal.coe_mk, NNReal.coe_one, mul_one, sub_zero, add_sub_cancel_left]
    have hsq : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    have hexp : -(σ * z i k) ^ 2 / (2 * σ ^ 2) = -(z i k) ^ 2 / 2 := by
      field_simp [hσ.ne']
    rw [hsq, mul_inv_rev, hexp]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (σ⁻¹ ^ d) ^ N = (σ ^ (N * d))⁻¹ := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm d N]
  rw [hpow]

/-- Vector-space dimension of `JointAction N d` over `ℝ`. -/
theorem finrank_jointAction (N d : ℕ) : Module.finrank ℝ (JointAction N d) = N * d := by
  rw [(jointActionEquivEuclideanSpace N d).toLinearEquiv.finrank_eq, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma pi_gaussianReal_eq_withDensity_fin (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (y i))) := by
  induction n with
  | zero =>
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      subst hs
      simp [Measure.volume_pi_eq_dirac x]
  | succ m ih =>
    have he := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0).symm
    have hvol := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hprod_meas :
        (gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
          (volume.prod (volume : Measure (Fin m → ℝ))).withDensity
            (fun p : ℝ × (Fin m → ℝ) ↦
              ENNReal.ofReal (gaussianPDFReal 0 1 p.1) *
                ENNReal.ofReal (∏ j : Fin m, gaussianPDFReal 0 1 (p.2 j))) := by
      have h0 : gaussianReal 0 1 =
          (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
        gaussianReal_of_var_ne_zero 0 one_ne_zero
      calc (gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
          = ((volume : Measure ℝ).withDensity
              (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x))).prod
              ((volume : Measure (Fin m → ℝ)).withDensity
                (fun y ↦ ENNReal.ofReal (∏ j : Fin m, gaussianPDFReal 0 1 (y j)))) := by
            rw [ih, h0]
        _ = (volume.prod (volume : Measure (Fin m → ℝ))).withDensity
              (fun p : ℝ × (Fin m → ℝ) ↦
                ENNReal.ofReal (gaussianPDFReal 0 1 p.1) *
                  ENNReal.ofReal (∏ j : Fin m, gaussianPDFReal 0 1 (p.2 j))) :=
            prod_withDensity (Measurable.ennreal_ofReal (by fun_prop))
              (Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun _ _ ↦ by fun_prop))
    have he_map :
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)).map e =
          Measure.pi (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) := he.map_eq
    have hvol_map : (volume.prod (volume : Measure (Fin m → ℝ))).map e = volume := hvol.map_eq
    rw [← he_map, hprod_meas]
    ext s hs
    rw [Measure.map_apply e.measurable hs, withDensity_apply' _ s, withDensity_apply' _ (e ⁻¹' s)]
    have h_ind : (∫⁻ p : ℝ × (Fin m → ℝ) in e ⁻¹' s,
        ENNReal.ofReal (gaussianPDFReal 0 1 p.1) *
          ENNReal.ofReal (∏ j : Fin m, gaussianPDFReal 0 1 (p.2 j))
          ∂(volume.prod (volume : Measure (Fin m → ℝ)))) =
        ∫⁻ p : ℝ × (Fin m → ℝ), (s.indicator
          (fun y ↦ ENNReal.ofReal (∏ i : Fin (m + 1), gaussianPDFReal 0 1 (y i)))) (e p)
          ∂(volume.prod (volume : Measure (Fin m → ℝ))) := by
      rw [← lintegral_indicator (e.measurable hs)]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : e p ∈ s
      · simp only [Set.mem_preimage, hp, Set.indicator_of_mem]
        have hpdf0 : 0 ≤ gaussianPDFReal 0 1 p.1 := gaussianPDFReal_nonneg 0 1 p.1
        rw [← ENNReal.ofReal_mul hpdf0]
        congr 1
        rw [Fin.prod_univ_succ]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [Set.mem_preimage, hp]
    rw [h_ind, ← lintegral_map (Measurable.indicator (Measurable.ennreal_ofReal
        (Finset.measurable_prod Finset.univ fun _ _ ↦ by fun_prop)) hs) e.measurable,
      hvol_map, lintegral_indicator hs]

private lemma pi_gaussianReal_eq_withDensity {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (y i))) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h1 := Measure.pi_map_piCongrLeft e (fun _ : ι ↦ gaussianReal 0 1)
  have h2 := (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e).map_eq
  let φ := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  rw [← h1, pi_gaussianReal_eq_withDensity_fin]
  ext s hs
  rw [Measure.map_apply φ.measurable hs, withDensity_apply' _ s, withDensity_apply' _ (φ ⁻¹' s)]
  have h_ind : (∫⁻ y : Fin (Fintype.card ι) → ℝ in φ ⁻¹' s,
      ENNReal.ofReal (∏ j : Fin (Fintype.card ι), gaussianPDFReal 0 1 (y j)) ∂volume) =
      ∫⁻ y : Fin (Fintype.card ι) → ℝ, (s.indicator
        (fun z ↦ ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (z i)))) (φ y) ∂volume := by
    rw [← lintegral_indicator (φ.measurable hs)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : φ y ∈ s
    · simp only [Set.mem_preimage, hy, Set.indicator_of_mem]
      congr 1
      rw [← Equiv.prod_comp e (fun i ↦ gaussianPDFReal 0 1 (φ y i))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change gaussianPDFReal 0 1 (y j) =
        gaussianPDFReal 0 1 (Equiv.piCongrLeft (fun _ ↦ ℝ) e y (e j))
      rw [Equiv.piCongrLeft_apply_apply]
    · simp [Set.mem_preimage, hy]
  rw [h_ind, ← lintegral_map (Measurable.indicator (Measurable.ennreal_ofReal
      (Finset.measurable_prod Finset.univ fun _ _ ↦ by fun_prop)) hs) φ.measurable,
    h2, lintegral_indicator hs]

private lemma stdGaussian_jointAction_eq_withDensity (N d : ℕ) :
    stdGaussian (JointAction N d) =
      (volume : Measure (JointAction N d)).withDensity
        (fun z ↦ ENNReal.ofReal (∏ i : Fin N, ∏ k : Fin d, gaussianPDFReal 0 1 (z i k))) := by
  let Φ : EuclideanSpace ℝ (Fin N × Fin d) ≃ₗᵢ[ℝ] JointAction N d :=
    (jointActionEquivEuclideanSpace N d).symm
  have hstd : (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))).map Φ =
      stdGaussian (JointAction N d) := stdGaussian_map Φ
  have hvol_eucl : (volume : Measure ((Fin N × Fin d) → ℝ)).map (WithLp.toLp 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin N × Fin d))) :=
    (PiLp.volume_preserving_toLp (Fin N × Fin d)).map_eq
  have hvol_ja : (volume : Measure (EuclideanSpace ℝ (Fin N × Fin d))).map Φ =
      (volume : Measure (JointAction N d)) := Φ.measurePreserving.map_eq
  let e_toLp : ((Fin N × Fin d) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin N × Fin d) :=
    (MeasurableEquiv.toLp 2 ((Fin N × Fin d) → ℝ))
  let ψ : ((Fin N × Fin d) → ℝ) ≃ᵐ JointAction N d :=
    e_toLp.trans Φ.toHomeomorph.toMeasurableEquiv
  have hψ_coe : (ψ : ((Fin N × Fin d) → ℝ) → JointAction N d) =
      fun y ↦ Φ (WithLp.toLp 2 y) := by
    funext y; rfl
  have hψ_gauss : (Measure.pi (fun _ : Fin N × Fin d ↦ gaussianReal 0 1)).map ψ =
      stdGaussian (JointAction N d) := by
    have hcomp : (ψ : ((Fin N × Fin d) → ℝ) → JointAction N d) = Φ ∘ WithLp.toLp 2 := hψ_coe
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian, hstd]
  have hψ_vol : (volume : Measure ((Fin N × Fin d) → ℝ)).map ψ =
      (volume : Measure (JointAction N d)) := by
    have hcomp : (ψ : ((Fin N × Fin d) → ℝ) → JointAction N d) = Φ ∘ WithLp.toLp 2 := hψ_coe
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hvol_eucl, hvol_ja]
  rw [← hψ_gauss, pi_gaussianReal_eq_withDensity]
  ext s hs
  rw [Measure.map_apply ψ.measurable hs, withDensity_apply' _ s, withDensity_apply' _ (ψ ⁻¹' s)]
  have h_ind : (∫⁻ y : (Fin N × Fin d) → ℝ in ψ ⁻¹' s,
      ENNReal.ofReal (∏ p : Fin N × Fin d, gaussianPDFReal 0 1 (y p)) ∂volume) =
      ∫⁻ y : (Fin N × Fin d) → ℝ, (s.indicator
        (fun z ↦ ENNReal.ofReal
          (∏ i : Fin N, ∏ k : Fin d, gaussianPDFReal 0 1 (z i k)))) (ψ y) ∂volume := by
    rw [← lintegral_indicator (ψ.measurable hs)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : ψ y ∈ s
    · simp only [Set.mem_preimage, hy, Set.indicator_of_mem]
      congr 1
      rw [← Fintype.prod_prod_type']
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      change gaussianPDFReal 0 1 (y p) = gaussianPDFReal 0 1 ((Φ (WithLp.toLp 2 y)) p.1 p.2)
      simp [Φ]
    · simp [Set.mem_preimage, hy]
  rw [h_ind, ← lintegral_map (Measurable.indicator (Measurable.ennreal_ofReal
      (Finset.measurable_prod Finset.univ fun _ _ ↦
        Finset.measurable_prod Finset.univ fun _ _ ↦ by fun_prop)) hs) ψ.measurable,
    hψ_vol, lintegral_indicator hs]

/-- Integrability of `x ↦ jointGaussianPDF N d μ σ x • f x` against Lebesgue measure is equivalent
to integrability of `z ↦ f (μ + σ • z)` against `stdGaussian (JointAction N d)`. -/
theorem integrable_smul_jointGaussianPDF_iff {N d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : JointAction N d} {σ : ℝ} (hσ : 0 < σ)
    (f : JointAction N d → F) :
    Integrable (fun x : JointAction N d ↦ jointGaussianPDF N d μ σ x • f x) ↔
      Integrable (fun z : JointAction N d ↦ f (μ + σ • z)) (stdGaussian (JointAction N d)) := by
  have hstd : Integrable (fun z : JointAction N d ↦ f (μ + σ • z)) (stdGaussian (JointAction N d)) ↔
      Integrable (fun z : JointAction N d ↦
        (∏ i : Fin N, ∏ k : Fin d, gaussianPDFReal 0 1 (z i k)) • f (μ + σ • z)) := by
    rw [stdGaussian_jointAction_eq_withDensity,
      integrable_withDensity_iff_integrable_smul'
        (Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun _ _ ↦
          Finset.measurable_prod Finset.univ fun _ _ ↦ by fun_prop))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rw [hstd]
  let h_add_homeo : JointAction N d ≃ₜ JointAction N d :=
    { toFun := fun u ↦ μ + u
      invFun := fun y ↦ -μ + y
      left_inv := fun u ↦ by dsimp only; rw [← add_assoc, neg_add_cancel, zero_add]
      right_inv := fun y ↦ by dsimp only; rw [← add_assoc, add_neg_cancel, zero_add]
      continuous_toFun := continuous_const.add continuous_id
      continuous_invFun := continuous_const.add continuous_id }
  let h_smul_homeo : JointAction N d ≃ₜ JointAction N d :=
    { toFun := fun z ↦ σ • z
      invFun := fun u ↦ σ⁻¹ • u
      left_inv := fun z ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
      right_inv := fun u ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
      continuous_toFun := continuous_id.const_smul σ
      continuous_invFun := continuous_id.const_smul σ⁻¹ }
  have he_add : MeasurePreserving h_add_homeo volume volume := measurePreserving_add_left volume μ
  have he_smul_int :
      Integrable (fun u : JointAction N d ↦ jointGaussianPDF N d μ σ (μ + u) • f (μ + u)) ↔
        Integrable (fun z : JointAction N d ↦
          jointGaussianPDF N d μ σ (μ + σ • z) • f (μ + σ • z)) := by
    have hsm : (volume : Measure (JointAction N d)).map h_smul_homeo =
        ENNReal.ofReal |(σ ^ Module.finrank ℝ (JointAction N d))⁻¹| • volume :=
      Measure.map_addHaar_smul volume hσ.ne'
    have h_map : Integrable (fun u : JointAction N d ↦
          jointGaussianPDF N d μ σ (μ + u) • f (μ + u))
        ((volume : Measure (JointAction N d)).map h_smul_homeo) ↔
        Integrable (fun z : JointAction N d ↦
          jointGaussianPDF N d μ σ (μ + σ • z) • f (μ + σ • z)) := by
      let g : JointAction N d → F := fun u ↦ jointGaussianPDF N d μ σ (μ + u) • f (μ + u)
      change Integrable g ((volume : Measure (JointAction N d)).map h_smul_homeo) ↔
        Integrable (g ∘ h_smul_homeo) volume
      exact h_smul_homeo.measurableEmbedding.integrable_map_iff (g := g)
    have hc_ne : ENNReal.ofReal |(σ ^ Module.finrank ℝ (JointAction N d))⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos]
      positivity
    rw [← h_map, hsm, integrable_smul_measure hc_ne ENNReal.ofReal_ne_top]
  rw [← he_add.integrable_comp_emb h_add_homeo.measurableEmbedding]
  change Integrable (fun u : JointAction N d ↦
    jointGaussianPDF N d μ σ (μ + u) • f (μ + u)) volume ↔ _
  rw [he_smul_int]
  have heq : (fun z : JointAction N d ↦ jointGaussianPDF N d μ σ (μ + σ • z) • f (μ + σ • z)) =
      (σ ^ (N * d))⁻¹ • fun z : JointAction N d ↦
        (∏ i : Fin N, ∏ k : Fin d, gaussianPDFReal 0 1 (z i k)) • f (μ + σ • z) := by
    funext z
    simp only [Pi.smul_apply]
    rw [jointGaussianPDF_add_smul μ hσ z, smul_smul]
  rw [heq]
  exact integrable_smul_iff (inv_ne_zero (pow_ne_zero _ hσ.ne')) _

/-- Vector-valued change-of-variables identity between Lebesgue integration against
`jointGaussianPDF N d μ σ` and integration against `stdGaussian (JointAction N d)`. -/
theorem integral_smul_jointGaussianPDF_eq_stdGaussian {N d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : JointAction N d} {σ : ℝ} (hσ : 0 < σ)
    (f : JointAction N d → F) :
    ∫ x : JointAction N d, jointGaussianPDF N d μ σ x • f x =
      ∫ z : JointAction N d, f (μ + σ • z) ∂(stdGaussian (JointAction N d)) := by
  by_cases hF : CompleteSpace F; swap
  · simp [integral_of_not_completeSpace hF]
  calc
    ∫ x : JointAction N d, jointGaussianPDF N d μ σ x • f x
      = ∫ u : JointAction N d, jointGaussianPDF N d μ σ (μ + u) • f (μ + u) :=
        (integral_add_left_eq_self (fun x ↦ jointGaussianPDF N d μ σ x • f x) μ).symm
    _ = (σ ^ (N * d)) •
          ∫ z : JointAction N d, jointGaussianPDF N d μ σ (μ + σ • z) • f (μ + σ • z) := by
        have hcomp := Measure.integral_comp_smul (volume : Measure (JointAction N d))
          (fun u ↦ jointGaussianPDF N d μ σ (μ + u) • f (μ + u)) σ
        rw [abs_of_pos (inv_pos.mpr (pow_pos hσ _)), finrank_jointAction] at hcomp
        rw [hcomp, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hσ.ne'), one_smul]
    _ = ∫ z : JointAction N d,
          (∏ i : Fin N, ∏ k : Fin d, gaussianPDFReal 0 1 (z i k)) • f (μ + σ • z) := by
        have hpow : (fun z : JointAction N d ↦
              σ ^ (N * d) • (jointGaussianPDF N d μ σ (μ + σ • z) • f (μ + σ • z))) =
            fun z : JointAction N d ↦
              (∏ i : Fin N, ∏ k : Fin d, gaussianPDFReal 0 1 (z i k)) • f (μ + σ • z) := by
          funext z
          rw [jointGaussianPDF_add_smul μ hσ z, smul_smul, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ hσ.ne'), one_mul]
        rw [← integral_smul, hpow]
    _ = ∫ z : JointAction N d, f (μ + σ • z) ∂(stdGaussian (JointAction N d)) := by
        rw [stdGaussian_jointAction_eq_withDensity,
          integral_withDensity_eq_integral_toReal_smul
            (Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun _ _ ↦
              Finset.measurable_prod Finset.univ fun _ _ ↦ by fun_prop))
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        simp_rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]

/-- Scalar change-of-variables identity between Lebesgue integration against
`jointGaussianPDF N d μ σ` and integration against `stdGaussian (JointAction N d)`. -/
theorem integral_mul_jointGaussianPDF_eq_stdGaussian {N d : ℕ} {μ : JointAction N d}
    {σ : ℝ} (hσ : 0 < σ) (f : JointAction N d → ℝ) :
    ∫ x : JointAction N d, f x * jointGaussianPDF N d μ σ x =
      ∫ z : JointAction N d, f (μ + σ • z) ∂(stdGaussian (JointAction N d)) := by
  simpa only [smul_eq_mul, mul_comm] using integral_smul_jointGaussianPDF_eq_stdGaussian hσ f

end GaussianDensityAndBridge

/-! ### Mixed-Strategy Cost, Mixed Pseudo-Gradient, and Smoothness Properties -/

section MixedStrategies

variable {N d : ℕ} {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}

/-- Smoothed mixed-strategy cost function `J̃_i(μ, σ) = ∫ J_i(x) p(x; μ, σ) dx`. -/
noncomputable def mixedCost (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (σ : ℝ) (μ : JointAction N d) : ℝ :=
  ∫ x : JointAction N d, J i (WithLp.ofLp x) * jointGaussianPDF N d μ σ x

/-- Definitional equality for `Papers.arxiv_2304_02355.mixedCost`. -/
theorem mixedCost_def (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (σ : ℝ) (μ : JointAction N d) :
    mixedCost J i σ μ =
      ∫ x : JointAction N d, J i (WithLp.ofLp x) * jointGaussianPDF N d μ σ x := rfl

/-- Standard-Gaussian expectation representation of `mixedCost` for `0 < σ`. -/
theorem mixedCost_eq_integral_stdGaussian (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) {σ : ℝ} (hσ : 0 < σ) (μ : JointAction N d) :
    mixedCost J i σ μ =
      ∫ z : JointAction N d, J i (WithLp.ofLp (μ + σ • z)) ∂(stdGaussian (JointAction N d)) := by
  rw [mixedCost_def, integral_mul_jointGaussianPDF_eq_stdGaussian hσ]

/-- Mixed-strategy pseudo-gradient mapping `M̃^σ(μ)` whose `i`-th block is `∇_{μ_i} J̃_i(μ, σ)`. -/
noncomputable def mixedPseudoGrad (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (σ : ℝ) (μ : JointAction N d) : JointAction N d :=
  costPseudoGradient (fun i x ↦ mixedCost J i σ (WithLp.toLp 2 x)) μ

/-- Definitional equality for `Papers.arxiv_2304_02355.mixedPseudoGrad`. -/
theorem mixedPseudoGrad_def (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (σ : ℝ) (μ : JointAction N d) :
    mixedPseudoGrad J σ μ =
      costPseudoGradient (fun i x ↦ mixedCost J i σ (WithLp.toLp 2 x)) μ := rfl

@[simp, grind =]
theorem mixedPseudoGrad_apply (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (σ : ℝ) (μ : JointAction N d) (i : Fin N) :
    mixedPseudoGrad J σ μ i =
      gradient (fun y ↦ mixedCost J i σ (WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y)))
        (μ i) := rfl

/-- Subadditivity power bound `(a + b) ^ α ≤ 2 ^ α * (a ^ α + b ^ α)` for `a, b, α ≥ 0`. -/
theorem rpow_add_le_two_pow_mul {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) :
    (a + b) ^ α ≤ (2 : ℝ) ^ α * (a ^ α + b ^ α) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ α ≤ (2 * max a b) ^ α :=
    Real.rpow_le_rpow (add_nonneg ha hb) hmax hα
  rw [Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))] at h1
  have h2 : (max a b) ^ α ≤ a ^ α + b ^ α := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha α)
    · rw [max_eq_left hab]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb α)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two α))

/-- Integrability of shifted sub-Gaussian exponential envelopes `‖z‖^p * exp(C*(R + |σ|*‖z‖)^α)`
against `stdGaussian (JointAction N d)` for `0 ≤ α < 2`, `C ≥ 0`, `R ≥ 0`. -/
theorem integrable_norm_pow_mul_exp_shift_stdGaussian
    {C α R : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα2 : α < 2) (hR : 0 ≤ R) (σ : ℝ) (p : ℕ) :
    Integrable (fun z : JointAction N d ↦ ‖z‖ ^ p * Real.exp (C * (R + |σ| * ‖z‖) ^ α))
      (stdGaussian (JointAction N d)) := by
  let C' : ℝ := C * (2 : ℝ) ^ α * max |σ| 1 ^ α
  let K : ℝ := Real.exp (C * (2 : ℝ) ^ α * R ^ α)
  have hC' : 0 ≤ C' := by positivity
  have hint : Integrable (fun z : JointAction N d ↦ K * (‖z‖ ^ p * Real.exp (C' * ‖z‖ ^ α)))
      (stdGaussian (JointAction N d)) :=
    (integrable_norm_pow_mul_exp_subGaussian_stdGaussian hC' hα0 hα2 p).const_mul K
  refine hint.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := rpow_add_le_two_pow_mul hR (mul_nonneg (abs_nonneg σ) (norm_nonneg z)) hα0
  have h2 : (|σ| * ‖z‖) ^ α ≤ (max |σ| 1) ^ α * ‖z‖ ^ α := by
    rw [Real.mul_rpow (abs_nonneg σ) (norm_nonneg z)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg σ) (le_max_left _ _) hα0) (Real.rpow_nonneg (norm_nonneg z) α)
  have h3 : C * (R + |σ| * ‖z‖) ^ α ≤ C * (2 : ℝ) ^ α * R ^ α + C' * ‖z‖ ^ α := by
    calc C * (R + |σ| * ‖z‖) ^ α
        ≤ C * ((2 : ℝ) ^ α * (R ^ α + (|σ| * ‖z‖) ^ α)) := mul_le_mul_of_nonneg_left h1 hC
      _ ≤ C * ((2 : ℝ) ^ α * (R ^ α + (max |σ| 1) ^ α * ‖z‖ ^ α)) := by gcongr
      _ = C * (2 : ℝ) ^ α * R ^ α + C' * ‖z‖ ^ α := by dsimp [C']; ring
  calc ‖z‖ ^ p * Real.exp (C * (R + |σ| * ‖z‖) ^ α)
      ≤ ‖z‖ ^ p * Real.exp (C * (2 : ℝ) ^ α * R ^ α + C' * ‖z‖ ^ α) := by gcongr
    _ = K * (‖z‖ ^ p * Real.exp (C' * ‖z‖ ^ α)) := by
        rw [Real.exp_add]; dsimp [K]; ring

/-- Sub-Gaussian growth of `x ↦ J i (WithLp.ofLp x)` yields `|J i x| ≤ C * Real.exp (‖x‖ ^ α')`
with `0 ≤ α' < 2` and `0 < C` for any continuous cost function. -/
theorem HasSubGaussianExpGrowth.exists_cost_abs_le {i : Fin N}
    (hcont : Continuous (fun x : JointAction N d ↦ J i (WithLp.ofLp x)))
    (hgrowth : HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J i (WithLp.ofLp x))) :
    ∃ α' : ℝ, 0 ≤ α' ∧ α' < 2 ∧ ∃ C > 0, ∀ x : JointAction N d,
      |J i (WithLp.ofLp x)| ≤ C * Real.exp (‖x‖ ^ α') :=
  hgrowth.abs_le_const_mul_exp hcont

/-- Upper bound `‖y‖ ≤ ∑ i, ‖y i‖` on the $\ell^2$ joint action space `JointAction N d`. -/
theorem jointAction_norm_le_sum (y : JointAction N d) : ‖y‖ ≤ ∑ i : Fin N, ‖y i‖ := by
  have hsq : ‖y‖ ^ 2 ≤ (∑ i : Fin N, ‖y i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (y i)
  have hsum_nn : 0 ≤ ∑ i : Fin N, ‖y i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (y i)
  nlinarith [norm_nonneg y]

private lemma euclideanSpace_norm_le_sum (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ≤ ∑ k : Fin d, |y k| := by
  have hsq : ‖y‖ ^ 2 ≤ (∑ k : Fin d, |y k|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsq' : ∑ k : Fin d, y k ^ 2 = ∑ k : Fin d, |y k| ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ (sq_abs (y k)).symm
    rw [hsq']
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg (y k)
  have hsum_nn : 0 ≤ ∑ k : Fin d, |y k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg (y k)
  nlinarith [norm_nonneg y]

/-- Pointwise exponential growth bound for the pseudo-gradient of a convex game whose costs satisfy
sub-Gaussian exponential growth. -/
theorem IsConvexGame.exists_norm_costPseudoGradient_le_const_mul_exp
    (hgame : IsConvexGame A J)
    (hgrowth : ∀ i, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J i (WithLp.ofLp x))) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 2 ∧ ∃ C > 0, ∀ x : JointAction N d,
      ‖costPseudoGradient J x‖ ≤ C * Real.exp (‖x‖ ^ α) := by
  have hcoord : ∀ i : Fin N, ∃ αi : ℝ, 0 ≤ αi ∧ αi < 2 ∧ ∃ Ci > 0, ∀ x : JointAction N d,
      |J i (WithLp.ofLp x)| ≤ Ci * Real.exp (‖x‖ ^ αi) := fun i ↦
    (hgrowth i).abs_le_const_mul_exp (hgame.contDiff i).continuous
  choose αi hαi0 hαi2 hCi using hcoord
  choose Ci hCi_pos hCi_le using hCi
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, le_rfl, two_pos, 1, one_pos, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    have hpg0 : costPseudoGradient J (0 : JointAction 0 d) = 0 := Subsingleton.elim _ _
    rw [hpg0, norm_zero]
    positivity
  · let α0 : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ αi
    have hα0_ge : 0 ≤ α0 := le_trans (hαi0 ⟨0, hN⟩) (Finset.le_sup' αi (Finset.mem_univ _))
    have hα0_lt : α0 < 2 :=
      (Finset.sup'_lt_iff ⟨⟨0, hN⟩, Finset.mem_univ _⟩).mpr fun i _ ↦ hαi2 i
    let α' : ℝ := (α0 + 2) / 2
    have hα0_lt' : α0 < α' := by dsimp [α']; linarith
    have hα'_ge : 0 ≤ α' := le_trans hα0_ge hα0_lt'.le
    have hα'_lt : α' < 2 := by dsimp [α']; linarith
    let Cmax : ℝ := ∑ i : Fin N, Ci i
    have hCmax_pos : 0 < Cmax :=
      Finset.sum_pos (fun i _ ↦ hCi_pos i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let B : ℝ := (2 : ℝ) ^ α0
    have hB_pos : 0 < B := by positivity
    let R₀ : ℝ := max B 1 ^ (1 / (α' - α0))
    have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right B 1)) _
    have hB_rpow : ∀ r : ℝ, 0 ≤ r → B * r ^ α0 ≤ B * R₀ ^ α0 + r ^ α' := fun r hr ↦ by
      by_cases hle : r ≤ R₀
      · have h1 : r ^ α0 ≤ R₀ ^ α0 := Real.rpow_le_rpow hr hle hα0_ge
        linarith [mul_le_mul_of_nonneg_left h1 hB_pos.le, Real.rpow_nonneg hr α']
      · push Not at hle
        have hdiff : 0 < α' - α0 := sub_pos.mpr hα0_lt'
        have hr_ge : R₀ ^ (α' - α0) ≤ r ^ (α' - α0) :=
          Real.rpow_le_rpow hR₀_pos.le hle.le hdiff.le
        have hR₀_pow : R₀ ^ (α' - α0) = max B 1 := by
          dsimp [R₀]
          rw [← Real.rpow_mul (le_trans zero_le_one (le_max_right B 1)), one_div,
            inv_mul_cancel₀ hdiff.ne', Real.rpow_one]
        have hB_le : B ≤ r ^ (α' - α0) := (le_max_left B 1).trans (hR₀_pow ▸ hr_ge)
        have hmul := mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg hr α0)
        rw [← Real.rpow_add (hR₀_pos.trans hle), sub_add_cancel] at hmul
        linarith [mul_nonneg hB_pos.le (Real.rpow_nonneg hR₀_pos.le α0)]
    let K : ℝ := 1 + B + B * R₀ ^ α0
    let C_exp : ℝ := 4 * (N : ℝ) * (d : ℝ) * Cmax * Real.exp K + 1
    refine ⟨α', hα'_ge, hα'_lt, C_exp, by positivity, fun x ↦ ?_⟩
    have hJ_le (i : Fin N) (y : JointAction N d) :
        |J i (WithLp.ofLp y)| ≤ Cmax * Real.exp (1 + ‖y‖ ^ α0) := by
      have hαi_le : αi i ≤ α0 := Finset.le_sup' αi (Finset.mem_univ i)
      have hCi_le' : Ci i ≤ Cmax :=
        Finset.single_le_sum (fun j _ ↦ (hCi_pos j).le) (Finset.mem_univ i)
      have hrpow : ‖y‖ ^ αi i ≤ 1 + ‖y‖ ^ α0 := by
        by_cases hy : ‖y‖ ≤ 1
        · exact (Real.rpow_le_one (norm_nonneg y) hy (hαi0 i)).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) α0))
        · push Not at hy
          exact (Real.rpow_le_rpow_of_exponent_le hy.le hαi_le).trans
            (le_add_of_nonneg_left zero_le_one)
      calc |J i (WithLp.ofLp y)|
          ≤ Ci i * Real.exp (‖y‖ ^ αi i) := hCi_le i y
        _ ≤ Cmax * Real.exp (1 + ‖y‖ ^ α0) := by gcongr
    have hnorm_sum : ‖costPseudoGradient J x‖ ≤ ∑ i : Fin N, ∑ k : Fin d,
        |costPseudoGradient J x i k| := by
      calc ‖costPseudoGradient J x‖
          ≤ ∑ i : Fin N, ‖costPseudoGradient J x i‖ := jointAction_norm_le_sum _
        _ ≤ ∑ i : Fin N, ∑ k : Fin d, |costPseudoGradient J x i k| :=
            Finset.sum_le_sum fun i _ ↦ euclideanSpace_norm_le_sum (costPseudoGradient J x i)
    have hstep_sum :
        ∑ i : Fin N, ∑ k : Fin d, |costPseudoGradient J x i k| ≤
          ∑ _i : Fin N, ∑ _k : Fin d, (4 * Cmax * Real.exp (1 + B * (‖x‖ ^ α0 + 1))) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      let e : JointAction N d := WithLp.toLp 2
        (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (EuclideanSpace.single k 1))
      have he_norm : ‖e‖ = 1 := by
        have hsq : ‖e‖ ^ 2 = 1 := by
          rw [jointAction_norm_sq, Finset.sum_eq_single i
            (fun j _ hji ↦ by simp [e, hji]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
          simp [e]
        nlinarith [norm_nonneg e]
      have htri_add : ‖x + e‖ ^ α0 ≤ B * (‖x‖ ^ α0 + 1) := by
        have hle := rpow_add_le_two_pow_mul (norm_nonneg x) zero_le_one hα0_ge
        rw [Real.one_rpow] at hle
        exact (Real.rpow_le_rpow (norm_nonneg _)
          ((norm_add_le x e).trans (by rw [he_norm])) hα0_ge).trans hle
      have htri_sub : ‖x - e‖ ^ α0 ≤ B * (‖x‖ ^ α0 + 1) := by
        have hle := rpow_add_le_two_pow_mul (norm_nonneg x) zero_le_one hα0_ge
        rw [Real.one_rpow] at hle
        exact (Real.rpow_le_rpow (norm_nonneg _)
          ((norm_sub_le x e).trans (by rw [he_norm])) hα0_ge).trans hle
      have htri_self : ‖x‖ ^ α0 ≤ B * (‖x‖ ^ α0 + 1) := by
        have h1 : (1 : ℝ) ≤ B := Real.one_le_rpow one_le_two hα0_ge
        nlinarith [Real.rpow_nonneg (norm_nonneg x) α0]
      have hbound := hgame.abs_costPseudoGradient_le x i k
      have h1 : |J i (WithLp.ofLp (x + e))| ≤ Cmax * Real.exp (1 + B * (‖x‖ ^ α0 + 1)) :=
        (hJ_le i (x + e)).trans (by gcongr)
      have h2 : |J i (WithLp.ofLp (x - e))| ≤ Cmax * Real.exp (1 + B * (‖x‖ ^ α0 + 1)) :=
        (hJ_le i (x - e)).trans (by gcongr)
      have h3 : |J i (WithLp.ofLp x)| ≤ Cmax * Real.exp (1 + B * (‖x‖ ^ α0 + 1)) :=
        (hJ_le i x).trans (by gcongr)
      linarith
    have hexp_dom : Real.exp (1 + B * (‖x‖ ^ α0 + 1)) ≤ Real.exp K * Real.exp (‖x‖ ^ α') := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hb := hB_rpow ‖x‖ (norm_nonneg x)
      dsimp [K]
      linarith
    have hconst_sum :
        ∑ _i : Fin N, ∑ _k : Fin d, (4 * Cmax * Real.exp (1 + B * (‖x‖ ^ α0 + 1))) =
          4 * (N : ℝ) * (d : ℝ) * Cmax * Real.exp (1 + B * (‖x‖ ^ α0 + 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    refine hnorm_sum.trans (hstep_sum.trans ?_)
    rw [hconst_sum]
    calc 4 * (N : ℝ) * (d : ℝ) * Cmax * Real.exp (1 + B * (‖x‖ ^ α0 + 1))
        ≤ 4 * (N : ℝ) * (d : ℝ) * Cmax * (Real.exp K * Real.exp (‖x‖ ^ α')) := by gcongr
      _ = (4 * (N : ℝ) * (d : ℝ) * Cmax * Real.exp K) * Real.exp (‖x‖ ^ α') := by ring
      _ ≤ C_exp * Real.exp (‖x‖ ^ α') := by
          gcongr; dsimp [C_exp]; linarith

/-- Under `IsConvexGame` and sub-Gaussian exponential growth, `z ↦ J i (μ + σ • z)` is
`stdGaussian`-integrable for every `μ : JointAction N d` and `σ : ℝ`. -/
theorem integrable_cost_add_smul_stdGaussian (hgame : IsConvexGame A J)
    (hgrowth : ∀ i, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J i (WithLp.ofLp x)))
    (i : Fin N) (σ : ℝ) (μ : JointAction N d) :
    Integrable (fun z : JointAction N d ↦ J i (WithLp.ofLp (μ + σ • z)))
      (stdGaussian (JointAction N d)) := by
  obtain ⟨α, hα0, hα2, C, _, hC⟩ :=
    (hgrowth i).abs_le_const_mul_exp (hgame.contDiff i).continuous
  have hcont : Continuous (fun z : JointAction N d ↦ J i (WithLp.ofLp (μ + σ • z))) :=
    (hgame.contDiff i).continuous.comp
      ((continuous_const (y := μ)).add (continuous_id.const_smul σ))
  refine ((integrable_norm_pow_mul_exp_shift_stdGaussian
    zero_le_one hα0 hα2 (norm_nonneg μ) σ 0).const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [pow_zero, one_mul, one_mul, Real.norm_eq_abs]
  refine (hC (μ + σ • z)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact Real.rpow_le_rpow (norm_nonneg _)
    ((norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs])) hα0

/-- Under `IsConvexGame` and sub-Gaussian exponential growth, `z ↦ costPseudoGradient J (μ + σ • z)`
is `stdGaussian`-integrable for every `μ : JointAction N d` and `σ : ℝ`. -/
theorem integrable_costPseudoGradient_add_smul_stdGaussian (hgame : IsConvexGame A J)
    (hgrowth : ∀ i, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J i (WithLp.ofLp x)))
    (σ : ℝ) (μ : JointAction N d) :
    Integrable (fun z : JointAction N d ↦ costPseudoGradient J (μ + σ • z))
      (stdGaussian (JointAction N d)) := by
  obtain ⟨α, hα0, hα2, C, _, hC⟩ := hgame.exists_norm_costPseudoGradient_le_const_mul_exp hgrowth
  have hcont : Continuous (fun z : JointAction N d ↦ costPseudoGradient J (μ + σ • z)) :=
    (continuous_costPseudoGradient hgame).comp
      ((continuous_const (y := μ)).add (continuous_id.const_smul σ))
  refine ((integrable_norm_pow_mul_exp_shift_stdGaussian
    zero_le_one hα0 hα2 (norm_nonneg μ) σ 0).const_mul C).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [pow_zero, one_mul, one_mul]
  refine (hC (μ + σ • z)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact Real.rpow_le_rpow (norm_nonneg _)
    ((norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs])) hα0

/-- Fréchet differentiability of the unilateral mixed cost section
`y ↦ mixedCost J i σ (WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y))` at `μ i`, with
derivative given by differentiating under the Gaussian integral sign. -/
theorem hasFDerivAt_mixedCost_update (hgame : IsConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (i : Fin N) {σ : ℝ} (hσ : 0 < σ) (μ : JointAction N d) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        mixedCost J i σ (WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y)))
      (∫ z : JointAction N d,
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦
          J i (Function.update (WithLp.ofLp (μ + σ • z)) i w)) (μ i + σ • z i)
        ∂(stdGaussian (JointAction N d)))
      (μ i) := by
  let F : EuclideanSpace ℝ (Fin d) → JointAction N d → ℝ :=
    fun y z ↦ J i (Function.update (WithLp.ofLp (μ + σ • z)) i (y + σ • z i))
  let F' : EuclideanSpace ℝ (Fin d) → JointAction N d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun y z ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦
      J i (Function.update (WithLp.ofLp (μ + σ • z)) i w)) (y + σ • z i)
  have hpt : ∀ (y : EuclideanSpace ℝ (Fin d)) (z : JointAction N d),
      J i (WithLp.ofLp (WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y) + σ • z)) = F y z := by
    intro y z; dsimp [F]; congr 1; funext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  have hm_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦
      mixedCost J i σ (WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y))) =
      fun y ↦ ∫ z : JointAction N d, F y z ∂(stdGaussian (JointAction N d)) := by
    funext y
    rw [mixedCost_eq_integral_stdGaussian J i hσ]
    exact integral_congr_ae (ae_of_all _ fun z ↦ hpt y z)
  rw [hm_eq]
  obtain ⟨α, hα0, hα2, C_J, _, hJ_le⟩ :=
    (hgrowth i).abs_le_const_mul_exp (hgame.contDiff i).continuous
  let bound : JointAction N d → ℝ :=
    fun z ↦ (4 * (d : ℝ) * C_J + 1) * Real.exp ((‖μ‖ + 2 + |σ| * ‖z‖) ^ α)
  have hbound_int : Integrable bound (stdGaussian (JointAction N d)) := by
    simpa only [pow_zero, one_mul, one_mul] using
      (integrable_norm_pow_mul_exp_shift_stdGaussian
        zero_le_one hα0 hα2 (by positivity : 0 ≤ ‖μ‖ + 2) σ 0).const_mul
        (4 * (d : ℝ) * C_J + 1)
  have hF_meas : ∀ᶠ y in 𝓝 (μ i), AEStronglyMeasurable (F y) (stdGaussian (JointAction N d)) := by
    refine Eventually.of_forall fun y ↦ ?_
    have hcont : Continuous (F y) := by
      have hmap : F y = fun z : JointAction N d ↦
          J i (WithLp.ofLp (WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y) + σ • z)) :=
        funext fun z ↦ (hpt y z).symm
      rw [hmap]
      exact (hgame.contDiff i).continuous.comp
        ((continuous_const (y := WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y))).add
          (continuous_id.const_smul σ))
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F (μ i)) (stdGaussian (JointAction N d)) := by
    have heq : F (μ i) = fun z : JointAction N d ↦ J i (WithLp.ofLp (μ + σ • z)) := by
      funext z; dsimp [F]; congr 1; funext j
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [hji]
    rw [heq]
    exact integrable_cost_add_smul_stdGaussian hgame hgrowth i σ μ
  have hF'_meas : AEStronglyMeasurable (F' (μ i)) (stdGaussian (JointAction N d)) := by
    have heq : F' (μ i) = fun z : JointAction N d ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (costPseudoGradient J (μ + σ • z) i) := by
      funext z
      ext v
      rw [InnerProductSpace.toDual_apply_apply, costPseudoGradient_apply, inner_gradient_left]
      have hi : μ i + σ • z i = (μ + σ • z) i := by simp
      dsimp only [F']
      rw [hi]
    rw [heq]
    have hcont : Continuous (fun z : JointAction N d ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (costPseudoGradient J (μ + σ • z) i)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp
        ((PiLp.continuous_apply 2 _ i).comp
          ((continuous_costPseudoGradient hgame).comp
            ((continuous_const (y := μ)).add (continuous_id.const_smul σ))))
    exact hcont.aestronglyMeasurable
  have h_diff : ∀ᵐ z ∂(stdGaussian (JointAction N d)), ∀ y ∈ Metric.ball (μ i) 1,
      HasFDerivAt (fun w ↦ F w z) (F' y z) y := by
    refine ae_of_all _ fun z y _ ↦ ?_
    have hadd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w + σ • z i)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
      (hasFDerivAt_id y).add_const (σ • z i)
    have hg : DifferentiableAt ℝ
        (fun w : EuclideanSpace ℝ (Fin d) ↦
          J i (Function.update (WithLp.ofLp (μ + σ • z)) i w)) (y + σ • z i) :=
      hgame.differentiable_update (μ + σ • z) i (y + σ • z i)
    exact hg.hasFDerivAt.comp y hadd
  have h_bound : ∀ᵐ z ∂(stdGaussian (JointAction N d)),
      ∀ y ∈ Metric.ball (μ i) 1, ‖F' y z‖ ≤ bound z := by
    refine ae_of_all _ fun z y hy ↦ ?_
    let x : JointAction N d := WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y) + σ • z
    have hF'_eq : F' y z =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (costPseudoGradient J x i) := by
      ext v
      rw [InnerProductSpace.toDual_apply_apply, costPseudoGradient_apply, inner_gradient_left]
      have hslice : (fun w : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i w)) =
          fun w ↦ J i (Function.update (WithLp.ofLp (μ + σ • z)) i w) := by
        ext w; congr 1; funext j
        rcases eq_or_ne j i with rfl | hji
        · simp
        · simp [x, hji]
      have hxi : x i = y + σ • z i := by simp [x]
      dsimp [F']
      rw [hslice, hxi]
      rfl
    have hnorm_F' : ‖F' y z‖ = ‖costPseudoGradient J x i‖ := by
      rw [hF'_eq, LinearIsometryEquiv.norm_map]
    rw [hnorm_F']
    have hx_diff : WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y) - μ =
        WithLp.toLp 2 (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (y - μ i)) := by
      ext j k
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [hji]
    have hx_sub_norm : ‖WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y) - μ‖ < 1 := by
      rw [hx_diff]
      have hsq : ‖WithLp.toLp 2
          (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (y - μ i))‖ ^ 2 =
          ‖y - μ i‖ ^ 2 := by
        rw [jointAction_norm_sq, Finset.sum_eq_single i
          (fun j _ hji ↦ by simp [hji]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        simp
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hle : ‖WithLp.toLp 2
          (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (y - μ i))‖ = ‖y - μ i‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2
          (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (y - μ i))),
          norm_nonneg (y - μ i)]
      linarith
    have hx_norm : ‖x‖ ≤ ‖μ‖ + 1 + |σ| * ‖z‖ := by
      have hx_eq : x = (μ + (WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y) - μ)) + σ • z := by
        dsimp [x]; abel
      rw [hx_eq]
      have htri1 := norm_add_le (μ + (WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y) - μ))
        (σ • z)
      have htri2 := norm_add_le μ (WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y) - μ)
      have hsm : ‖σ • z‖ = |σ| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
      linarith
    have hsum_le : ‖costPseudoGradient J x i‖ ≤ ∑ k : Fin d, |costPseudoGradient J x i k| :=
      euclideanSpace_norm_le_sum (costPseudoGradient J x i)
    refine hsum_le.trans ?_
    calc ∑ k : Fin d, |costPseudoGradient J x i k|
        ≤ ∑ _k : Fin d, (4 * C_J * Real.exp ((‖μ‖ + 2 + |σ| * ‖z‖) ^ α)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let e : JointAction N d := WithLp.toLp 2
            (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (EuclideanSpace.single k 1))
          have he_norm : ‖e‖ = 1 := by
            have hsq : ‖e‖ ^ 2 = 1 := by
              rw [jointAction_norm_sq, Finset.sum_eq_single i
                (fun j _ hji ↦ by simp [e, hji]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
              simp [e]
            nlinarith [norm_nonneg e]
          have hxe_add : ‖x + e‖ ≤ ‖μ‖ + 2 + |σ| * ‖z‖ :=
            (norm_add_le x e).trans (by rw [he_norm]; linarith)
          have hxe_sub : ‖x - e‖ ≤ ‖μ‖ + 2 + |σ| * ‖z‖ :=
            (norm_sub_le x e).trans (by rw [he_norm]; linarith)
          have hx_self : ‖x‖ ≤ ‖μ‖ + 2 + |σ| * ‖z‖ := by linarith
          have h1 : |J i (WithLp.ofLp (x + e))| ≤ C_J * Real.exp ((‖μ‖ + 2 + |σ| * ‖z‖) ^ α) :=
            (hJ_le (x + e)).trans (by gcongr)
          have h2 : |J i (WithLp.ofLp (x - e))| ≤ C_J * Real.exp ((‖μ‖ + 2 + |σ| * ‖z‖) ^ α) :=
            (hJ_le (x - e)).trans (by gcongr)
          have h3 : |J i (WithLp.ofLp x)| ≤ C_J * Real.exp ((‖μ‖ + 2 + |σ| * ‖z‖) ^ α) :=
            (hJ_le x).trans (by gcongr)
          linarith [hgame.abs_costPseudoGradient_le x i k]
      _ = 4 * (d : ℝ) * C_J * Real.exp ((‖μ‖ + 2 + |σ| * ‖z‖) ^ α) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ bound z := by
          dsimp [bound]
          gcongr
          linarith [Real.exp_pos ((‖μ‖ + 2 + |σ| * ‖z‖) ^ α)]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds (μ i) one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff

/-- Vector representation of `mixedPseudoGrad`: for any convex game with sub-Gaussian exponential
cost growth and `0 < σ`,
`mixedPseudoGrad J σ μ = ∫ z, costPseudoGradient J (μ + σ • z) ∂stdGaussian`. -/
theorem mixedPseudoGrad_eq_integral_stdGaussian (hgame : IsConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    {σ : ℝ} (hσ : 0 < σ) (μ : JointAction N d) :
    mixedPseudoGrad J σ μ =
      ∫ z : JointAction N d, costPseudoGradient J (μ + σ • z) ∂(stdGaussian (JointAction N d)) := by
  have hint : Integrable (fun z : JointAction N d ↦ costPseudoGradient J (μ + σ • z))
      (stdGaussian (JointAction N d)) :=
    integrable_costPseudoGradient_add_smul_stdGaussian hgame hgrowth σ μ
  refine PiLp.ext fun i ↦ ?_
  let proj_i : JointAction N d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  have hi_comm :
      (∫ z : JointAction N d, costPseudoGradient J (μ + σ • z) ∂(stdGaussian (JointAction N d))) i =
        ∫ z : JointAction N d, costPseudoGradient J (μ + σ • z) i
          ∂(stdGaussian (JointAction N d)) :=
    (proj_i.integral_comp_comm hint).symm
  rw [hi_comm, mixedPseudoGrad_apply]
  have hfd := hasFDerivAt_mixedCost_update hgame hgrowth i hσ μ
  let L : JointAction N d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun z ↦
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦
      J i (Function.update (WithLp.ofLp (μ + σ • z)) i w)) (μ i + σ • z i)
  have hL_eq : L = fun z ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (costPseudoGradient J (μ + σ • z) i) := by
    funext z; ext v
    rw [InnerProductSpace.toDual_apply_apply, costPseudoGradient_apply, inner_gradient_left]
    have hi : μ i + σ • z i = (μ + σ • z) i := by simp
    dsimp only [L]
    rw [hi]
  have hdual_int :
      (∫ z : JointAction N d, L z ∂(stdGaussian (JointAction N d))) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (∫ z : JointAction N d, costPseudoGradient J (μ + σ • z) i
            ∂(stdGaussian (JointAction N d))) := by
    rw [hL_eq]
    let eDual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry
    exact eDual.integral_comp_comm (fun z ↦ costPseudoGradient J (μ + σ • z) i)
  have hgrad : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        mixedCost J i σ (WithLp.toLp 2 (Function.update (WithLp.ofLp μ) i y)))
      (∫ z : JointAction N d, costPseudoGradient J (μ + σ • z) i
        ∂(stdGaussian (JointAction N d)))
      (μ i) := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hdual_int]
    exact hfd
  exact hgrad.gradient

/-- Coordinatewise standard-Gaussian expectation formula for `mixedPseudoGrad`. -/
theorem mixedPseudoGrad_apply_eq_integral_stdGaussian (hgame : IsConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    {σ : ℝ} (hσ : 0 < σ) (μ : JointAction N d) (i : Fin N) (k : Fin d) :
    mixedPseudoGrad J σ μ i k =
      ∫ z : JointAction N d, costPseudoGradient J (μ + σ • z) i k
        ∂(stdGaussian (JointAction N d)) := by
  have hint := integrable_costPseudoGradient_add_smul_stdGaussian hgame hgrowth σ μ
  let eval_ik : JointAction N d →L[ℝ] ℝ :=
    (EuclideanSpace.proj k).comp (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)
  rw [mixedPseudoGrad_eq_integral_stdGaussian hgame hgrowth hσ μ]
  exact (eval_ik.integral_comp_comm hint).symm

/-- Lebesgue density representation of mixed pseudo-gradient coordinates. -/
theorem mixedPseudoGrad_apply_eq_integral_jointGaussianPDF (hgame : IsConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    {σ : ℝ} (hσ : 0 < σ) (μ : JointAction N d) (i : Fin N) (k : Fin d) :
    mixedPseudoGrad J σ μ i k =
      ∫ x : JointAction N d, costPseudoGradient J x i k * jointGaussianPDF N d μ σ x := by
  rw [mixedPseudoGrad_apply_eq_integral_stdGaussian hgame hgrowth hσ μ i k,
    integral_mul_jointGaussianPDF_eq_stdGaussian hσ]

/-- Continuity of `μ ↦ mixedPseudoGrad J σ μ` on `JointAction N d` for `0 < σ` (Tatarenko and
Kamgarpour 2022, Proposition 2). -/
theorem continuous_mixedPseudoGrad (hgame : IsConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    {σ : ℝ} (hσ : 0 < σ) : Continuous (mixedPseudoGrad J σ) := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  obtain ⟨α, hα0, hα2, C, _, hC⟩ := hgame.exists_norm_costPseudoGradient_le_const_mul_exp hgrowth
  have heq : mixedPseudoGrad J σ = fun μ ↦
      ∫ z : JointAction N d, costPseudoGradient J (μ + σ • z) ∂(stdGaussian (JointAction N d)) :=
    funext (mixedPseudoGrad_eq_integral_stdGaussian hgame hgrowth hσ)
  rw [heq]
  have hcont_z : ∀ μ : JointAction N d,
      Continuous (fun z : JointAction N d ↦ costPseudoGradient J (μ + σ • z)) := fun μ ↦
    (continuous_costPseudoGradient hgame).comp
      ((continuous_const (y := μ)).add (continuous_id.const_smul σ))
  have hcont_μ : ∀ z : JointAction N d,
      ContinuousAt (fun μ : JointAction N d ↦ costPseudoGradient J (μ + σ • z)) μ₀ := fun z ↦
    (continuous_costPseudoGradient hgame).continuousAt.comp
      (continuousAt_id.add continuousAt_const)
  refine continuousAt_of_dominated (μ := stdGaussian (JointAction N d))
    (F := fun μ z ↦ costPseudoGradient J (μ + σ • z))
    (bound := fun z ↦ C * Real.exp ((‖μ₀‖ + 1 + |σ| * ‖z‖) ^ α))
    (Eventually.of_forall fun μ ↦ (hcont_z μ).aestronglyMeasurable) ?_ ?_ (ae_of_all _ hcont_μ)
  · filter_upwards [ball_mem_nhds μ₀ one_pos] with μ hμ
    filter_upwards with z
    have hμ_le : ‖μ‖ ≤ ‖μ₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hμ
      calc ‖μ‖ = ‖μ₀ + (μ - μ₀)‖ := by congr 1; abel
        _ ≤ ‖μ₀‖ + ‖μ - μ₀‖ := norm_add_le _ _
        _ ≤ ‖μ₀‖ + 1 := by linarith
    refine (hC (μ + σ • z)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα0
    calc ‖μ + σ • z‖ ≤ ‖μ‖ + ‖σ • z‖ := norm_add_le _ _
      _ = ‖μ‖ + |σ| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖μ₀‖ + 1 + |σ| * ‖z‖ := by linarith
  · simpa only [pow_zero, one_mul, one_mul] using
      (integrable_norm_pow_mul_exp_shift_stdGaussian
        zero_le_one hα0 hα2 (by positivity : 0 ≤ ‖μ₀‖ + 1) σ 0).const_mul C

/-- Uniform boundedness of `‖mixedPseudoGrad J σ μ‖` over `μ ∈ piLpStrategySet A` and
`σ ∈ Set.Ioc 0 σ_max` in a compact convex game with sub-Gaussian exponential cost growth. -/
theorem exists_bound_norm_mixedPseudoGrad (hgame : IsCompactConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ M > 0, ∀ μ ∈ piLpStrategySet A, ∀ σ ∈ Set.Ioc 0 σ_max,
      ‖mixedPseudoGrad J σ μ‖ ≤ M := by
  obtain ⟨R_A, _, hR_A⟩ :=
    (isCompact_piLpStrategySet hgame.isCompact).isBounded.exists_pos_norm_le
  obtain ⟨α, hα0, hα2, C, hC_pos, hC⟩ :=
    hgame.isConvexGame.exists_norm_costPseudoGradient_le_const_mul_exp hgrowth
  obtain ⟨M₀, hM₀_pos, hM₀⟩ :=
    (exists_bound_integral_exp_tail_stdGaussian (E := JointAction N d)
      zero_le_one hα0 hα2 hσ_max 0).1
  refine ⟨C * M₀, mul_pos hC_pos hM₀_pos, fun μ hμ σ hσ ↦ ?_⟩
  rw [mixedPseudoGrad_eq_integral_stdGaussian hgame.isConvexGame hgrowth hσ.1 μ]
  calc ‖∫ z : JointAction N d, costPseudoGradient J (μ + σ • z) ∂(stdGaussian (JointAction N d))‖
      ≤ ∫ z : JointAction N d, ‖costPseudoGradient J (μ + σ • z)‖
          ∂(stdGaussian (JointAction N d)) := norm_integral_le_integral_norm _
    _ ≤ ∫ z : JointAction N d, C * (‖z‖ ^ 0 * Real.exp (1 * ‖μ + σ • z‖ ^ α))
          ∂(stdGaussian (JointAction N d)) := by
        refine integral_mono
          (integrable_costPseudoGradient_add_smul_stdGaussian hgame.isConvexGame hgrowth σ μ).norm
          ?_ (fun z ↦ by simpa only [pow_zero, one_mul] using hC (μ + σ • z))
        exact (integrable_norm_pow_mul_exp_shift_stdGaussian
          zero_le_one hα0 hα2 (norm_nonneg μ) σ 0).const_mul C |>.mono'
          (by fun_prop) (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_zero]
            simp only [one_mul]
            gcongr
            exact (norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs]))
    _ = C * ∫ z : JointAction N d, ‖z‖ ^ 0 * Real.exp (1 * ‖μ + σ • z‖ ^ α)
          ∂(stdGaussian (JointAction N d)) := integral_const_mul _ _
    _ ≤ C * M₀ := mul_le_mul_of_nonneg_left (hM₀ μ (hR_A μ hμ) σ hσ) hC_pos.le

end MixedStrategies

end Papers.arxiv_2304_02355
