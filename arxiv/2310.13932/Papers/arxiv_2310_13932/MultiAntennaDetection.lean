module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Jiacheng Jiang, Imran
   Shafique Ansari, Gaofeng Pan, Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial
   Multi-User Covert Communications", arXiv:2310.13932 (v1), https://arxiv.org/abs/2310.13932v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Multi-Antenna Warden Detection, Pinsker Lower Bound, and KL Divergence

This module formalizes the multi-antenna warden detection analysis, exact likelihood ratio test
(LRT) distribution, Pinsker lower bound, closed-form Kullback–Leibler (KL) divergence, and unique
bisection SINR threshold for `arXiv:2310.13932v1`.

## Main definitions

* `Papers.arxiv_2310_13932.spikedCovMatrix`, `Papers.arxiv_2310_13932.spikedCovComplex`:
  spiked rank-one covariance matrix $\sigma^2 \mathbf{I}_K + v \mathbf{1}_K \mathbf{1}_K^T$ and its
  complexification.
* `Papers.arxiv_2310_13932.multiAntennaSingleSlotMeasure`,
  `Papers.arxiv_2310_13932.multiAntennaObsMeasure`: single-slot proper complex Gaussian law
  $\mathcal{CN}(\mathbf{0}, \mathbf{K}_j)$ and $I$-slot i.i.d. product observation law.
* `Papers.arxiv_2310_13932.omegaStat`, `Papers.arxiv_2310_13932.multiAntennaThreshold`,
  `Papers.arxiv_2310_13932.trueKappa`, `Papers.arxiv_2310_13932.multiAntennaDep`: LRT
  statistic $\Omega_m(n)$, threshold $\lambda$, chi-squared scale factor, and detection error
  probability (DEP) $\xi_m(n)$.
* `Papers.arxiv_2310_13932.paperKappa`, `Papers.arxiv_2310_13932.paperMultiAntennaDep`,
  `Papers.arxiv_2310_13932.appendixADSum`: unadjusted expressions from the paper used to
  formalize two source discrepancies.
* `Papers.arxiv_2310_13932.klDivOfSinr`, `Papers.arxiv_2310_13932.gammaMax2`: closed-form
  KL divergence $I(\ln(1 + \gamma) - \gamma / (1 + \gamma))$ and unique positive SINR threshold
  $\gamma_{\max,2}$ solving $\mathbb{D}(P_0^I \| P_1^I) = 2\varepsilon^2$.

## Main results

* `Papers.arxiv_2310_13932.det_spikedCovMatrix`,
  `Papers.arxiv_2310_13932.inv_spikedCovMatrix`: exact determinant
  $(\sigma^2 + K v)\sigma^{2(K-1)}$ and Woodbury matrix inverse of the spiked covariance matrix.
* `Papers.arxiv_2310_13932.omegaStat_eq_paper_form`,
  `Papers.arxiv_2310_13932.map_omegaStat_multiAntennaObsMeasure`,
  `Papers.arxiv_2310_13932.multiAntennaDep_eq`: equivalence with the paper's inner-product
  test statistic, exact scaled $\chi^2_{2I}$ law of $\Omega_m(n)$, and closed-form DEP in terms
  of regularized lower incomplete gamma functions.
* `Papers.arxiv_2310_13932.erratum1_kappa_counterexample`,
  `Papers.arxiv_2310_13932.erratum1_multiAntennaDep_counterexample`: formal proof that the
  paper's $\kappa_j$ carries an extra $2\sigma^{2(K-1)}$ factor relative to the true scale and
  produces an erroneous DEP whenever $\sigma^2 \neq 1$ and $K > 1$.
* `Papers.arxiv_2310_13932.multiAntennaDep_ge_pinsker`,
  `Papers.arxiv_2310_13932.multiAntennaDep_ge_one_sub_eps_of_klDiv_le`: Pinsker lower bound on
  the multi-antenna DEP and sufficient KL covertness condition.
* `Papers.arxiv_2310_13932.toReal_klDiv_multiAntennaObsMeasure`,
  `Papers.arxiv_2310_13932.erratum3_appendixA_prefactor_counterexample`: exact closed-form KL
  divergence and counterexample to intermediate displays in Appendix A omitting the factor $I$.
* `Papers.arxiv_2310_13932.exists_unique_gammaMax2`,
  `Papers.arxiv_2310_13932.klDivOfSinr_le_iff_le_gammaMax2`,
  `Papers.arxiv_2310_13932.strictMonoOn_gammaMax2_eps`,
  `Papers.arxiv_2310_13932.strictAnti_gammaMax2_I`: existence, uniqueness, equivalence with the
  KL constraint, and strict monotonicity of $\gamma_{\max,2}$ in $\varepsilon$ and $I$.

## Source correspondence

* Section IV (, Eqs. (43)–(59) in
  `single0716.tex` of `arXiv:2310.13932v1`):
  * Eqs. (43)–(48): `spikedCovMatrix`, `spikedCovComplex`, `det_spikedCovMatrix`,
    `inv_spikedCovMatrix`, `multiAntennaSingleSlotMeasure`, `multiAntennaObsMeasure`.
  * Eqs. (49)–(51): `omegaStat`,
    `omegaStat_eq_paper_form`, `multiAntennaThreshold`, `multiAntennaThreshold_eq_log_det_div`,
    `trueKappa`, `map_omegaStat_multiAntennaObsMeasure`.
  * Eqs. (52)–(54): `multiAntennaDep`,
    `multiAntennaDep_eq`.
  * Eqs. (55)–(56): `multiAntennaDep_ge_pinsker`,
    `multiAntennaDep_ge_one_sub_eps_of_klDiv_le`.
  * Lemma 2, Eq. (57): `klDivOfSinr`, `klDiv_multiAntennaObsMeasure_ne_top`,
    `toReal_klDiv_multiAntennaObsMeasure`.
  * Eqs. (58)–(59): `exists_unique_gammaMax2`, `gammaMax2`,
    `klDivOfSinr_le_iff_le_gammaMax2`, `toReal_klDiv_multiAntennaObsMeasure_le_iff`,
    `strictMonoOn_gammaMax2_eps`, `strictAnti_gammaMax2_I`.
* Appendix A (, Proof of Lemma 2, Eqs. (61)–(73)):
  `klDiv_multiAntennaObsMeasure`, `toReal_klDiv_multiAntennaObsMeasure`, `appendixADSum`.

## Formalization Notes

1. **Erratum 1 (Section IV, Eqs. (51)–(54) / –)**: The paper defines
   $\kappa_j = \det(\mathbf{K}_j(n)) \cdot K(v_1 - v_0) / ((\sigma^2 + K v_1)(\sigma^2 + K v_0))$,
   which includes an extraneous $\det(\mathbf{K}_j(n)) = (\sigma^2 + K v_j)\sigma^{2(K-1)}$
   factor instead of $(\sigma^2 + K v_j)$ and omits the factor $1/2$ from the $\chi^2_{2I}$
   scaling (`paperKappa_eq_two_mul_pow_mul_trueKappa`). In Eqs. (52)–(54), the incomplete gamma
   argument is written $\lambda / \kappa_j$ rather than $\lambda / (2\kappa_j)$, so the missing
   $1/2$ cancels against the missing $2$ in the denominator only when $\sigma^{2(K-1)} = 1$; for
   any $\sigma^2 \neq 1$ and $K > 1$ (including the paper's physical noise power
   $\sigma^2 = -120\text{ dBm} = 10^{-15}\text{ W}$), `paperMultiAntennaDep` disagrees with the
   true DEP `multiAntennaDep` (`erratum1_multiAntennaDep_counterexample`).
2. **Erratum 3 (Appendix A, Eq. (62) /  and first equality of Eq. (73) /
   )**: Eq. (61) correctly writes
   $\mathbb{D}(P_0^I \| P_1^I) = 2I \int_{\mathbb{R}^K} f_0 \ln(f_0 / f_1)\,d\mathbf{x}$, where
   the log-ratio carries a factor $1/2$ that cancels the $2$ in $2I$ to leave $I(D_1 + D_2 + D_3)$.
   However, Eq. (62) writes $\mathbb{D}(P_0^I \| P_1^I) = D_1 + D_2 + D_3$ without the prefactor
   $I$, and the first line of Eq. (73) writes
   $\mathbb{D}(P_0^I \| P_1^I) = \ln(1 + \gamma_{m,2}(n)) -
   \gamma_{m,2}(n)/(1 + \gamma_{m,2}(n))$
   still omitting the factor $I$ before restoring $I$ in the next line
   (`erratum3_appendixA_prefactor_counterexample`).
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix ComplexOrder

namespace Papers.arxiv_2310_13932

/-! ### 1. Spiked Rank-1 Covariance Matrix and Woodbury Inverse -/

section SpikedCovariance

/-- Spiked rank-one real covariance matrix `sigmaSq • I + v • 1 1ᵀ` on `Fin K`. -/
noncomputable def spikedCovMatrix (K : ℕ) (sigmaSq v : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  sigmaSq • (1 : Matrix (Fin K) (Fin K) ℝ) + v • Matrix.of (fun _ _ ↦ 1)

/-- Definitional unfolding of `spikedCovMatrix`. -/
theorem spikedCovMatrix_def (K : ℕ) (sigmaSq v : ℝ) :
    spikedCovMatrix K sigmaSq v =
      sigmaSq • (1 : Matrix (Fin K) (Fin K) ℝ) + v • Matrix.of (fun _ _ ↦ 1) := (rfl)

/-- Entrywise evaluation of `spikedCovMatrix`. -/
@[simp, grind =]
theorem spikedCovMatrix_apply (K : ℕ) (sigmaSq v : ℝ) (i j : Fin K) :
    spikedCovMatrix K sigmaSq v i j = if i = j then sigmaSq + v else v := by
  by_cases hij : i = j <;> simp [spikedCovMatrix_def, hij]

/-- Complexification of `spikedCovMatrix` on `Fin K`. -/
noncomputable def spikedCovComplex (K : ℕ) (sigmaSq v : ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  (spikedCovMatrix K sigmaSq v).map Complex.ofReal

/-- Definitional unfolding of `spikedCovComplex`. -/
theorem spikedCovComplex_def (K : ℕ) (sigmaSq v : ℝ) :
    spikedCovComplex K sigmaSq v = (spikedCovMatrix K sigmaSq v).map Complex.ofReal := (rfl)

/-- Entrywise evaluation of `spikedCovComplex`. -/
@[simp, grind =]
theorem spikedCovComplex_apply (K : ℕ) (sigmaSq v : ℝ) (i j : Fin K) :
    spikedCovComplex K sigmaSq v i j = ((spikedCovMatrix K sigmaSq v i j : ℝ) : ℂ) := (rfl)

/-- When `0 < sigmaSq + v`, `spikedCovMatrix K sigmaSq v` is a positive scalar multiple of
`Matrix.equicorr (Fin K) (v / (sigmaSq + v))`. -/
theorem spikedCovMatrix_eq_smul_equicorr (K : ℕ) {sigmaSq v : ℝ} (h : 0 < sigmaSq + v) :
    spikedCovMatrix K sigmaSq v =
      (sigmaSq + v) • Matrix.equicorr (Fin K) (v / (sigmaSq + v)) := by
  ext i j
  by_cases hij : i = j <;>
    simp [spikedCovMatrix_apply, Matrix.equicorr_apply, hij, mul_div_cancel₀ _ h.ne']

/-- Every spiked rank-one real covariance matrix is symmetric. -/
theorem isSymm_spikedCovMatrix (K : ℕ) (sigmaSq v : ℝ) :
    (spikedCovMatrix K sigmaSq v).IsSymm := by
  ext i j
  by_cases hij : i = j <;> simp [spikedCovMatrix_apply, hij, eq_comm]

/-- Every spiked rank-one real covariance matrix is Hermitian. -/
theorem isHermitian_spikedCovMatrix (K : ℕ) (sigmaSq v : ℝ) :
    (spikedCovMatrix K sigmaSq v).IsHermitian :=
  isSymm_spikedCovMatrix K sigmaSq v

/-- Every spiked rank-one complex covariance matrix is Hermitian. -/
theorem isHermitian_spikedCovComplex (K : ℕ) (sigmaSq v : ℝ) :
    (spikedCovComplex K sigmaSq v).IsHermitian := by
  ext i j
  by_cases hij : i = j <;> simp [spikedCovComplex_apply, spikedCovMatrix_apply, hij, eq_comm]

/-- Positive definiteness of `spikedCovMatrix K sigmaSq v` for `1 ≤ K`, `0 < sigmaSq`, and
`0 ≤ v`. -/
theorem posDef_spikedCovMatrix {K : ℕ} (hK : 1 ≤ K) {sigmaSq v : ℝ}
    (hσ : 0 < sigmaSq) (hv : 0 ≤ v) :
    (spikedCovMatrix K sigmaSq v).PosDef := by
  have _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hsum : 0 < sigmaSq + v := by linarith
  rw [spikedCovMatrix_eq_smul_equicorr K hsum]
  refine ((Matrix.posDef_equicorr_iff (ι := Fin K) (v / (sigmaSq + v))).mpr ?_).smul hsum
  rcases Nat.eq_or_lt_of_le hK with rfl | hgt
  · exact Or.inl (Fintype.card_fin 1)
  · refine Or.inr ⟨(div_lt_one hsum).mpr (by linarith), ?_⟩
    have hcard : (1 : ℝ) < Fintype.card (Fin K) := by
      rw [Fintype.card_fin]
      exact_mod_cast hgt
    have hnonneg : 0 ≤ ((Fintype.card (Fin K) : ℝ) - 1) * (v / (sigmaSq + v)) :=
      mul_nonneg (by linarith) (div_nonneg hv hsum.le)
    linarith

/-- Positive definiteness of `spikedCovComplex K sigmaSq v` for `1 ≤ K`, `0 < sigmaSq`, and
`0 ≤ v`. -/
theorem posDef_spikedCovComplex {K : ℕ} (hK : 1 ≤ K) {sigmaSq v : ℝ}
    (hσ : 0 < sigmaSq) (hv : 0 ≤ v) :
    (spikedCovComplex K sigmaSq v).PosDef := by
  have hA : (spikedCovMatrix K sigmaSq v).PosDef := posDef_spikedCovMatrix hK hσ hv
  have hmap : spikedCovComplex K sigmaSq v =
      (spikedCovMatrix K sigmaSq v).map (algebraMap ℝ ℂ) := by
    ext i j
    simp [spikedCovComplex_apply]
  rw [hmap, ← Matrix.posDef_realify_iff,
    Matrix.realify_map_ofReal (spikedCovMatrix K sigmaSq v)]
  have hpsd : (Matrix.fromBlocks (spikedCovMatrix K sigmaSq v) 0 0
      (spikedCovMatrix K sigmaSq v)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext p q
      rcases p with i | i <;> rcases q with j | j <;> simp [eq_comm]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        mul_add, Finset.sum_add_distrib]
      exact add_nonneg
        (by simpa [dotProduct, Matrix.mulVec] using
          hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (Sum.inl i)))
        (by simpa [dotProduct, Matrix.mulVec] using
          hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (Sum.inr i)))
  refine hpsd.posDef_iff_det_ne_zero.mpr ?_
  rw [Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hA.det_pos.ne' hA.det_pos.ne'

/-- Closed-form determinant of `spikedCovMatrix K sigmaSq v` for `1 ≤ K`:
`det (sigmaSq • I + v • 1 1ᵀ) = (sigmaSq + K * v) * sigmaSq ^ (K - 1)`. -/
theorem det_spikedCovMatrix {K : ℕ} (hK : 1 ≤ K) (sigmaSq v : ℝ) :
    (spikedCovMatrix K sigmaSq v).det = (sigmaSq + (K : ℝ) * v) * sigmaSq ^ (K - 1) := by
  by_cases hσ : sigmaSq = 0
  · subst hσ
    have hmat : spikedCovMatrix K 0 v = v • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)) := by
      ext i j
      simp [spikedCovMatrix_apply]
    rw [hmat]
    rcases Nat.eq_or_lt_of_le hK with rfl | hgt
    · rw [Matrix.det_unique]
      simp
    · have h01 : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, hgt⟩ := by simp [Fin.ext_iff]
      have hdet0 : (v • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))).det = 0 :=
        Matrix.det_zero_of_row_eq h01 (by ext j; simp)
      rw [hdet0, zero_pow (Nat.sub_ne_zero_of_lt hgt), mul_zero]
  · set A : Matrix (Fin K) (Fin K) ℝ := sigmaSq • (1 : Matrix (Fin K) (Fin K) ℝ)
    have hAdet : A.det = sigmaSq ^ K := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; exact pow_ne_zero _ hσ)
    have hAinv : A⁻¹ = sigmaSq⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      dsimp only [A]
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ, one_mul, one_smul]
    have hrank1 : v • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)) =
        Matrix.replicateCol Unit (fun _ ↦ v) * Matrix.replicateRow Unit (fun _ ↦ (1 : ℝ)) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [spikedCovMatrix_def, hrank1,
      Matrix.det_add_replicateCol_mul_replicateRow hAunit (fun _ ↦ v) (fun _ ↦ (1 : ℝ)),
      hAdet, Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc,
      hAinv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply,
      Matrix.replicateRow_mul_replicateCol_apply]
    have hdot : (fun _ : Fin K ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin K ↦ v) = (K : ℝ) * v := by
      simp [dotProduct]
    have hpow : sigmaSq ^ K = sigmaSq ^ (K - 1) * sigmaSq := by
      nth_rw 1 [← Nat.sub_add_cancel hK, pow_succ]
    rw [hdot, smul_eq_mul, hpow]
    field_simp [hσ]

/-- Closed-form determinant of `spikedCovComplex K sigmaSq v` for `1 ≤ K`. -/
theorem det_spikedCovComplex {K : ℕ} (hK : 1 ≤ K) (sigmaSq v : ℝ) :
    (spikedCovComplex K sigmaSq v).det =
      (((sigmaSq + (K : ℝ) * v) * sigmaSq ^ (K - 1) : ℝ) : ℂ) := by
  have hmap : spikedCovComplex K sigmaSq v =
      (spikedCovMatrix K sigmaSq v).map (algebraMap ℝ ℂ) := by
    ext i j
    simp [spikedCovComplex_apply]
  rw [hmap, ← RingHom.mapMatrix_apply (algebraMap ℝ ℂ),
    ← RingHom.map_det (algebraMap ℝ ℂ), det_spikedCovMatrix hK]
  rfl

/-- Woodbury matrix inverse of `spikedCovMatrix K sigmaSq v` for `0 < sigmaSq` and `0 ≤ v`. -/
theorem inv_spikedCovMatrix (K : ℕ) {sigmaSq v : ℝ} (hσ : 0 < sigmaSq) (hv : 0 ≤ v) :
    (spikedCovMatrix K sigmaSq v)⁻¹ =
      sigmaSq⁻¹ • ((1 : Matrix (Fin K) (Fin K) ℝ) -
        (v / (sigmaSq + (K : ℝ) * v)) • Matrix.of (fun _ _ ↦ 1)) := by
  set J : Matrix (Fin K) (Fin K) ℝ := Matrix.of (fun _ _ ↦ 1)
  have hJJ : J * J = (K : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hden : sigmaSq + (K : ℝ) * v ≠ 0 := by positivity
  have hσ0 : sigmaSq ≠ 0 := hσ.ne'
  refine Matrix.inv_eq_right_inv ?_
  change (sigmaSq • 1 + v • J) * (sigmaSq⁻¹ • (1 - (v / (sigmaSq + (K : ℝ) * v)) • J)) = 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, hJJ, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J,
    Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte, mul_one, mul_zero] <;>
    field_simp [hσ0, hden] <;> ring

end SpikedCovariance

/-! ### 2. Multi-Antenna Observation Law, LRT Statistic, and Exact DEP -/

section MultiAntennaDetection

/-- Single-slot proper complex Gaussian observation law on `Fin K → ℂ` with mean `0` and
spiked rank-one covariance `spikedCovComplex K sigmaSq v`. -/
noncomputable def multiAntennaSingleSlotMeasure (K : ℕ) (sigmaSq v : ℝ) :
    Measure (Fin K → ℂ) :=
  properComplexGaussianMeasure 0 (spikedCovComplex K sigmaSq v)

/-- Definitional unfolding of `multiAntennaSingleSlotMeasure`. -/
theorem multiAntennaSingleSlotMeasure_def (K : ℕ) (sigmaSq v : ℝ) :
    multiAntennaSingleSlotMeasure K sigmaSq v =
      properComplexGaussianMeasure 0 (spikedCovComplex K sigmaSq v) := (rfl)

instance instIsProbabilityMeasureSingleSlot (K : ℕ) (sigmaSq v : ℝ) :
    IsProbabilityMeasure (multiAntennaSingleSlotMeasure K sigmaSq v) := by
  rw [multiAntennaSingleSlotMeasure_def]
  infer_instance

/-- Multi-slot i.i.d. proper complex Gaussian observation law across `I` observations and `K`
receive antennas. -/
noncomputable def multiAntennaObsMeasure (I K : ℕ) (sigmaSq v : ℝ) :
    Measure (Fin I → Fin K → ℂ) :=
  Measure.pi (fun _ : Fin I ↦ multiAntennaSingleSlotMeasure K sigmaSq v)

/-- Definitional unfolding of `multiAntennaObsMeasure`. -/
theorem multiAntennaObsMeasure_def (I K : ℕ) (sigmaSq v : ℝ) :
    multiAntennaObsMeasure I K sigmaSq v =
      Measure.pi (fun _ : Fin I ↦ multiAntennaSingleSlotMeasure K sigmaSq v) := (rfl)

instance instIsProbabilityMeasureObs (I K : ℕ) (sigmaSq v : ℝ) :
    IsProbabilityMeasure (multiAntennaObsMeasure I K sigmaSq v) := by
  rw [multiAntennaObsMeasure_def]
  infer_instance

/-- Multi-antenna likelihood ratio test statistic `Ω_m(n)` formed from the beamformed
observations across `I` sensing slots and `K` receive antennas. -/
noncomputable def omegaStat (I K : ℕ) (sigmaSq v0 v1 : ℝ) (Y : Fin I → Fin K → ℂ) : ℝ :=
  (v1 / (sigmaSq * (sigmaSq + (K : ℝ) * v1)) - v0 / (sigmaSq * (sigmaSq + (K : ℝ) * v0))) *
    ∑ i : Fin I, Complex.normSq (∑ k : Fin K, Y i k)

/-- Definitional unfolding of `omegaStat`. -/
theorem omegaStat_def (I K : ℕ) (sigmaSq v0 v1 : ℝ) (Y : Fin I → Fin K → ℂ) :
    omegaStat I K sigmaSq v0 v1 Y =
      (v1 / (sigmaSq * (sigmaSq + (K : ℝ) * v1)) -
        v0 / (sigmaSq * (sigmaSq + (K : ℝ) * v0))) *
        ∑ i : Fin I, Complex.normSq (∑ k : Fin K, Y i k) := (rfl)

/-- Measurability of the multi-antenna likelihood ratio test statistic `omegaStat`. -/
@[fun_prop]
theorem measurable_omegaStat (I K : ℕ) (sigmaSq v0 v1 : ℝ) :
    Measurable (omegaStat I K sigmaSq v0 v1) := by
  unfold omegaStat
  fun_prop

/-- Algebraic equivalence between `omegaStat` and the inner-product difference form with
composite channel vector `g = √v1 • 1` and jammer channel vector `hVec = hJW • 1`. -/
theorem omegaStat_eq_paper_form (I K : ℕ) {sigmaSq PJ PS hJW hSW : ℝ}
    (hPJ : 0 < PJ) (hPS : 0 ≤ PS) (Y : Fin I → Fin K → ℂ) :
    let v0 := PJ * hJW ^ 2
    let v1 := PJ * hJW ^ 2 + PS * hSW ^ 2
    let g : Fin K → ℝ := fun _ ↦ Real.sqrt v1
    let hVec : Fin K → ℝ := fun _ ↦ hJW
    omegaStat I K sigmaSq v0 v1 Y =
      (∑ i : Fin I, Complex.normSq (∑ k : Fin K, (g k : ℂ) * Y i k)) /
          (sigmaSq * (sigmaSq + ∑ k : Fin K, g k ^ 2)) -
        (∑ i : Fin I, Complex.normSq (∑ k : Fin K, (hVec k : ℂ) * Y i k)) /
          (sigmaSq * (sigmaSq / PJ + ∑ k : Fin K, hVec k ^ 2)) := by
  intro v0 v1 g hVec
  have hv1_nonneg : 0 ≤ v1 := by
    dsimp only [v1]
    positivity
  have hg_norm : ∑ k : Fin K, g k ^ 2 = (K : ℝ) * v1 := by
    simp [g, Real.sq_sqrt hv1_nonneg]
  have hh_norm : ∑ k : Fin K, hVec k ^ 2 = (K : ℝ) * hJW ^ 2 := by
    simp [hVec]
  have hg_proj : ∑ i : Fin I, Complex.normSq (∑ k : Fin K, (g k : ℂ) * Y i k) =
      v1 * ∑ i : Fin I, Complex.normSq (∑ k : Fin K, Y i k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    rw [← Finset.mul_sum, map_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hv1_nonneg]
  have hh_proj : ∑ i : Fin I, Complex.normSq (∑ k : Fin K, (hVec k : ℂ) * Y i k) =
      hJW ^ 2 * ∑ i : Fin I, Complex.normSq (∑ k : Fin K, Y i k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [hVec]
    rw [← Finset.mul_sum, map_mul, Complex.normSq_ofReal, sq]
  have hden0 : sigmaSq * (sigmaSq / PJ + (K : ℝ) * hJW ^ 2) =
      (sigmaSq * (sigmaSq + (K : ℝ) * v0)) / PJ := by
    dsimp only [v0]
    field_simp [hPJ.ne']
  rw [omegaStat_def, hg_norm, hh_norm, hg_proj, hh_proj, hden0, div_div_eq_mul_div]
  dsimp only [v0, v1]
  ring

/-- Likelihood ratio test decision threshold `λ` for `omegaStat`. -/
noncomputable def multiAntennaThreshold (I K : ℕ) (sigmaSq v0 v1 : ℝ) : ℝ :=
  (I : ℝ) * Real.log ((sigmaSq + (K : ℝ) * v1) / (sigmaSq + (K : ℝ) * v0))

/-- Definitional unfolding of `multiAntennaThreshold`. -/
theorem multiAntennaThreshold_def (I K : ℕ) (sigmaSq v0 v1 : ℝ) :
    multiAntennaThreshold I K sigmaSq v0 v1 =
      (I : ℝ) * Real.log ((sigmaSq + (K : ℝ) * v1) / (sigmaSq + (K : ℝ) * v0)) := (rfl)

/-- Expression of `multiAntennaThreshold` in terms of the covariance determinants
`det K_1 / det K_0`. -/
theorem multiAntennaThreshold_eq_log_det_div {K : ℕ} (hK : 1 ≤ K) {sigmaSq : ℝ}
    (hσ : 0 < sigmaSq) (I : ℕ) (v0 v1 : ℝ) :
    multiAntennaThreshold I K sigmaSq v0 v1 =
      (I : ℝ) * Real.log ((spikedCovMatrix K sigmaSq v1).det /
        (spikedCovMatrix K sigmaSq v0).det) := by
  rw [multiAntennaThreshold_def, det_spikedCovMatrix hK, det_spikedCovMatrix hK,
    mul_div_mul_right _ _ (pow_ne_zero _ hσ.ne')]

/-- Exact chi-squared scale factor `κ_j` for the LRT statistic `omegaStat` under hypothesis `j`. -/
noncomputable def trueKappa (K : ℕ) (sigmaSq v0 v1 vj : ℝ) : ℝ :=
  ((K : ℝ) * (v1 - v0) * (sigmaSq + (K : ℝ) * vj)) /
    (2 * (sigmaSq + (K : ℝ) * v1) * (sigmaSq + (K : ℝ) * v0))

/-- Definitional unfolding of `trueKappa`. -/
theorem trueKappa_def (K : ℕ) (sigmaSq v0 v1 vj : ℝ) :
    trueKappa K sigmaSq v0 v1 vj =
      ((K : ℝ) * (v1 - v0) * (sigmaSq + (K : ℝ) * vj)) /
        (2 * (sigmaSq + (K : ℝ) * v1) * (sigmaSq + (K : ℝ) * v0)) := (rfl)

/-- Positivity of `trueKappa` when `1 ≤ K`, `0 < sigmaSq`, `0 ≤ v0`, `v0 < v1`, and `0 ≤ vj`. -/
theorem trueKappa_pos {K : ℕ} (hK : 1 ≤ K) {sigmaSq v0 v1 vj : ℝ}
    (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv01 : v0 < v1) (hvj : 0 ≤ vj) :
    0 < trueKappa K sigmaSq v0 v1 vj := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hv1 : 0 < v1 := lt_of_le_of_lt hv0 hv01
  have hsub : 0 < v1 - v0 := sub_pos.mpr hv01
  rw [trueKappa_def]
  positivity

private lemma map_normSq_sum_singleSlot (K : ℕ) {sigmaSq vj : ℝ}
    (hK : 1 ≤ K) (hσ : 0 < sigmaSq) (hvj : 0 ≤ vj) :
    (multiAntennaSingleSlotMeasure K sigmaSq vj).map
        (fun z : Fin K → ℂ ↦ Complex.normSq (∑ k : Fin K, z k)) =
      (expMeasure 1).map (fun x : ℝ ↦ ((K : ℝ) * (sigmaSq + (K : ℝ) * vj)) * x) := by
  let C : Matrix (Fin K) (Fin K) ℂ := spikedCovComplex K sigmaSq vj
  have hC : C.PosSemidef := (posDef_spikedCovComplex hK hσ hvj).posSemidef
  let L : Matrix Unit (Fin K) ℂ := Matrix.of (fun _ _ ↦ 1)
  have hLC_val : (L * C * Lᴴ) () () = (((K : ℝ) * (sigmaSq + (K : ℝ) * vj) : ℝ) : ℂ) := by
    have hsum : ∑ a : Fin K, ∑ b : Fin K, spikedCovMatrix K sigmaSq vj a b =
        (K : ℝ) * (sigmaSq + (K : ℝ) * vj) := by
      have hrow : ∀ a : Fin K, ∑ b : Fin K, spikedCovMatrix K sigmaSq vj a b =
          sigmaSq + (K : ℝ) * vj := fun a ↦ by
        have hsplit : ∀ b : Fin K, spikedCovMatrix K sigmaSq vj a b =
            (if a = b then sigmaSq else 0) + vj := fun b ↦ by
          by_cases hab : a = b <;> simp [spikedCovMatrix_apply, hab]
        have hdiag : (∑ b : Fin K, if a = b then sigmaSq else 0) = sigmaSq := by
          simp
        simp_rw [hsplit, Finset.sum_add_distrib, hdiag]
        simp
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [L, C, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_one,
      one_mul, mul_one, spikedCovComplex_apply]
    rw [Finset.sum_comm]
    push_cast
    exact_mod_cast hsum
  have hLC_diag : L * C * Lᴴ =
      Matrix.diagonal (fun _ : Unit ↦ (((K : ℝ) * (sigmaSq + (K : ℝ) * vj) : ℝ) : ℂ)) := by
    ext i j
    rcases i with ⟨⟩
    rcases j with ⟨⟩
    simpa [Matrix.diagonal] using hLC_val
  have hLC_psd : (L * C * Lᴴ).PosSemidef := by
    rw [hLC_diag]
    have hnonneg : 0 ≤ (K : ℝ) * (sigmaSq + (K : ℝ) * vj) := by positivity
    refine Matrix.PosSemidef.diagonal fun _ ↦ RCLike.ofReal_nonneg.2 hnonneg
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin K → ℂ) hC L 0
  have hL0 : L *ᵥ (0 : Fin K → ℂ) + 0 = 0 := by simp
  have hLz : (fun z : Fin K → ℂ ↦ L *ᵥ z + 0) = fun z ↦ L *ᵥ z := by funext z; simp
  rw [hL0, hLz] at haff
  have hmod := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ) hLC_psd ()
  have hre : ((L * C * Lᴴ) () ()).re = (K : ℝ) * (sigmaSq + (K : ℝ) * vj) := by
    rw [hLC_val, Complex.ofReal_re]
  rw [hre] at hmod
  have hcomp : ((fun w : Unit → ℂ ↦ ‖w () - (0 : Unit → ℂ) ()‖ ^ 2) ∘ fun z : Fin K → ℂ ↦ L *ᵥ z) =
      fun z : Fin K → ℂ ↦ Complex.normSq (∑ k : Fin K, z k) := by
    funext z
    simp [L, Matrix.mulVec, dotProduct, Complex.sq_norm]
  rw [multiAntennaSingleSlotMeasure_def]
  change (properComplexGaussianMeasure 0 C).map _ = _
  rw [← hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), haff, hmod]

/-- Exact scaled chi-squared law of the multi-antenna LRT statistic `omegaStat` under
hypothesis `j`: `omegaStat` has the law of `trueKappa * χ` where `χ ~ χ²_{2I}`. -/
theorem map_omegaStat_multiAntennaObsMeasure (I K : ℕ) {sigmaSq v0 v1 vj : ℝ}
    (hK : 1 ≤ K) (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv01 : v0 < v1) (hvj : 0 ≤ vj) :
    (multiAntennaObsMeasure I K sigmaSq vj).map (omegaStat I K sigmaSq v0 v1) =
      (chiSquaredMeasure (2 * I)).map (trueKappa K sigmaSq v0 v1 vj * ·) := by
  have hv1 : 0 < v1 := lt_of_le_of_lt hv0 hv01
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (K : ℝ) * (sigmaSq + (K : ℝ) * vj)
  have hc : 0 < c := by positivity
  have hsingle := map_normSq_sum_singleSlot K hK hσ hvj
  have hexp_chi : (expMeasure 1).map (fun x : ℝ ↦ c * x) =
      (chiSquaredMeasure 2).map (fun x : ℝ ↦ (c / 2) * x) := by
    have h2 : (expMeasure 1).map (fun x : ℝ ↦ (2 : ℝ) * x) = chiSquaredMeasure 2 := by
      rw [chiSquaredMeasure_two]
      simp [expMeasure_map_const_mul (r := 1) (c := 2) two_pos]
    rw [← h2, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp only [Function.comp_apply]
    ring
  let Wsingle : (Fin K → ℂ) → ℝ := fun z ↦ (2 / c) * Complex.normSq (∑ k : Fin K, z k)
  have hWsingle_law : (multiAntennaSingleSlotMeasure K sigmaSq vj).map Wsingle =
      chiSquaredMeasure 2 := by
    have hcomp : Wsingle = (fun x : ℝ ↦ (2 / c) * x) ∘
        fun z : Fin K → ℂ ↦ Complex.normSq (∑ k : Fin K, z k) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hsingle, hexp_chi,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun x : ℝ ↦ (2 / c) * x) ∘ fun x : ℝ ↦ (c / 2) * x) = id := by
      funext x
      simp only [Function.comp_apply, id_eq]
      field_simp [hc.ne']
    rw [hid, Measure.map_id]
  let μobs := multiAntennaObsMeasure I K sigmaSq vj
  let W : Fin I → (Fin I → Fin K → ℂ) → ℝ := fun i Y ↦ Wsingle (Y i)
  have hW_meas : Measurable Wsingle := by fun_prop
  have hW_law : ∀ i : Fin I, HasLaw (W i) (chiSquaredMeasure 2) μobs := fun i ↦ by
    refine ⟨(hW_meas.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    have heval := (measurePreserving_eval
      (fun _ : Fin I ↦ multiAntennaSingleSlotMeasure K sigmaSq vj) i).map_eq
    have hcomp : W i = Wsingle ∘ fun Y : Fin I → Fin K → ℂ ↦ Y i := rfl
    rw [hcomp, ← Measure.map_map hW_meas (measurable_pi_apply i)]
    change ((multiAntennaObsMeasure I K sigmaSq vj).map (fun Y ↦ Y i)).map Wsingle = _
    rw [multiAntennaObsMeasure_def, heval, hWsingle_law]
  have hindep : iIndepFun W μobs := by
    have hpi : iIndepFun (fun (i : Fin I) (Y : Fin I → Fin K → ℂ) ↦ Y i) μobs :=
      iIndepFun_pi (μ := fun _ : Fin I ↦ multiAntennaSingleSlotMeasure K sigmaSq vj)
        (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    exact hpi.comp (fun _ ↦ Wsingle) (fun _ ↦ hW_meas)
  have hsum_law := iIndepFun.hasLaw_sum_chiSquared hindep hW_law
  have hcard : (∑ _ : Fin I, (2 : ℝ)) = 2 * (I : ℝ) := by
    simp [mul_comm]
  rw [hcard] at hsum_law
  let α : ℝ := v1 / (sigmaSq * (sigmaSq + (K : ℝ) * v1)) -
    v0 / (sigmaSq * (sigmaSq + (K : ℝ) * v0))
  have hscale : α * (c / 2) = trueKappa K sigmaSq v0 v1 vj := by
    have hden0 : sigmaSq + (K : ℝ) * v0 ≠ 0 := by positivity
    have hden1 : sigmaSq + (K : ℝ) * v1 ≠ 0 := by positivity
    dsimp only [α, c]
    rw [trueKappa_def]
    field_simp [hσ.ne', hden0, hden1]
    ring
  have homega_eq : omegaStat I K sigmaSq v0 v1 =
      (trueKappa K sigmaSq v0 v1 vj * ·) ∘ (fun Y ↦ ∑ i : Fin I, W i Y) := by
    funext Y
    simp only [Function.comp_apply, omegaStat_def, W, Wsingle, ← hscale, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hc.ne']
  rw [homega_eq, ← Measure.map_map (by fun_prop) (by fun_prop), hsum_law.map_eq]

/-- Multi-antenna warden detection error probability (DEP) `ξ_m(n) = P_{FA,m}(n) + P_{MD,m}(n)`
for the likelihood ratio test `omegaStat ≷ multiAntennaThreshold`. -/
noncomputable def multiAntennaDep (I K : ℕ) (sigmaSq v0 v1 : ℝ) : ℝ :=
  (multiAntennaObsMeasure I K sigmaSq v0).real
      {Y | multiAntennaThreshold I K sigmaSq v0 v1 ≤ omegaStat I K sigmaSq v0 v1 Y} +
    (multiAntennaObsMeasure I K sigmaSq v1).real
      {Y | omegaStat I K sigmaSq v0 v1 Y < multiAntennaThreshold I K sigmaSq v0 v1}

/-- Definitional unfolding of `multiAntennaDep`. -/
theorem multiAntennaDep_def (I K : ℕ) (sigmaSq v0 v1 : ℝ) :
    multiAntennaDep I K sigmaSq v0 v1 =
      (multiAntennaObsMeasure I K sigmaSq v0).real
          {Y | multiAntennaThreshold I K sigmaSq v0 v1 ≤ omegaStat I K sigmaSq v0 v1 Y} +
        (multiAntennaObsMeasure I K sigmaSq v1).real
          {Y | omegaStat I K sigmaSq v0 v1 Y < multiAntennaThreshold I K sigmaSq v0 v1} := (rfl)

private lemma measureReal_lt_omegaStat (I K : ℕ) {sigmaSq v0 v1 vj : ℝ}
    (hI : 1 ≤ I) (hK : 1 ≤ K) (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv01 : v0 < v1) (hvj : 0 ≤ vj) :
    (multiAntennaObsMeasure I K sigmaSq vj).real
        {Y | omegaStat I K sigmaSq v0 v1 Y < multiAntennaThreshold I K sigmaSq v0 v1} =
      regularizedGamma I
        (multiAntennaThreshold I K sigmaSq v0 v1 / (2 * trueKappa K sigmaSq v0 v1 vj)) := by
  let thresh := multiAntennaThreshold I K sigmaSq v0 v1
  let κ := trueKappa K sigmaSq v0 v1 vj
  have hκ : 0 < κ := trueKappa_pos hK hσ hv0 hv01 hvj
  have hmeas_omega : Measurable (omegaStat I K sigmaSq v0 v1) := by fun_prop
  have hpre : {Y | omegaStat I K sigmaSq v0 v1 Y < thresh} =
      (omegaStat I K sigmaSq v0 v1) ⁻¹' Iio thresh := rfl
  rw [hpre, ← map_measureReal_apply hmeas_omega measurableSet_Iio,
    map_omegaStat_multiAntennaObsMeasure I K hK hσ hv0 hv01 hvj,
    map_measureReal_apply (by fun_prop) measurableSet_Iio]
  have hpre_lin : (fun x : ℝ ↦ κ * x) ⁻¹' Iio thresh = Iio (thresh / κ) := by
    ext x
    simp only [mem_preimage, mem_Iio]
    exact ⟨fun hx ↦ (lt_div_iff₀' hκ).mpr hx, fun hx ↦ (lt_div_iff₀' hκ).mp hx⟩
  have h2I_pos : (0 : ℝ) < 2 * (I : ℝ) := by
    have : (0 : ℝ) < I := Nat.cast_pos.mpr (by omega)
    positivity
  have _ : NullSingletonClass (chiSquaredMeasure (2 * I)) :=
    nullSingletonClass_chiSquaredMeasure h2I_pos
  have _ : IsProbabilityMeasure (chiSquaredMeasure (2 * I)) :=
    isProbabilityMeasure_chiSquaredMeasure h2I_pos.le
  rw [hpre_lin, measureReal_congr (Iio_ae_eq_Iic), ← cdf_eq_real,
    cdf_chiSquaredMeasure_eq h2I_pos]
  congr 1 <;> ring

/-- Closed-form multi-antenna DEP in terms of regularized lower incomplete gamma functions. -/
theorem multiAntennaDep_eq {I K : ℕ} (hI : 1 ≤ I) (hK : 1 ≤ K) {sigmaSq v0 v1 : ℝ}
    (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv01 : v0 < v1) :
    multiAntennaDep I K sigmaSq v0 v1 =
      1 + regularizedGamma I
          (multiAntennaThreshold I K sigmaSq v0 v1 / (2 * trueKappa K sigmaSq v0 v1 v1)) -
        regularizedGamma I
          (multiAntennaThreshold I K sigmaSq v0 v1 / (2 * trueKappa K sigmaSq v0 v1 v0)) := by
  have hv1 : 0 < v1 := lt_of_le_of_lt hv0 hv01
  let thresh := multiAntennaThreshold I K sigmaSq v0 v1
  have hmeas_omega : Measurable (omegaStat I K sigmaSq v0 v1) := by fun_prop
  have hmeas_lt : MeasurableSet {Y | omegaStat I K sigmaSq v0 v1 Y < thresh} :=
    measurableSet_lt hmeas_omega measurable_const
  have hcompl : {Y | thresh ≤ omegaStat I K sigmaSq v0 v1 Y} =
      {Y | omegaStat I K sigmaSq v0 v1 Y < thresh}ᶜ := by
    ext Y
    simp
  rw [multiAntennaDep_def, hcompl, measureReal_compl hmeas_lt, probReal_univ,
    measureReal_lt_omegaStat I K hI hK hσ hv0 hv01 hv0,
    measureReal_lt_omegaStat I K hI hK hσ hv0 hv01 hv1.le]
  ring

end MultiAntennaDetection

/-! ### 3. Erratum 1: Variance Scaling Factor in the Multi-Antenna DEP -/

section Erratum1

/-- Unadjusted chi-squared scale factor `κ_j` appearing in the source paper, carrying an
extraneous `det K_j` factor and omitting the `1 / 2` factor. -/
noncomputable def paperKappa (K : ℕ) (sigmaSq v0 v1 vj : ℝ) : ℝ :=
  (spikedCovMatrix K sigmaSq vj).det *
    ((K : ℝ) * (v1 - v0) / ((sigmaSq + (K : ℝ) * v1) * (sigmaSq + (K : ℝ) * v0)))

/-- Definitional unfolding of `paperKappa`. -/
theorem paperKappa_def (K : ℕ) (sigmaSq v0 v1 vj : ℝ) :
    paperKappa K sigmaSq v0 v1 vj =
      (spikedCovMatrix K sigmaSq vj).det *
        ((K : ℝ) * (v1 - v0) / ((sigmaSq + (K : ℝ) * v1) * (sigmaSq + (K : ℝ) * v0))) := (rfl)

/-- Algebraic equivalence between `paperKappa` and the two-fraction display in the source
paper when `v0 = PJ * hJW ^ 2` and `v1 = PJ * hJW ^ 2 + PS * hSW ^ 2`. -/
theorem paperKappa_eq_paper_display (K : ℕ) {sigmaSq PJ PS hJW hSW vj : ℝ}
    (hσ : 0 < sigmaSq) (hPJ : 0 < PJ) (hPS : 0 ≤ PS) :
    let v0 := PJ * hJW ^ 2
    let v1 := PJ * hJW ^ 2 + PS * hSW ^ 2
    paperKappa K sigmaSq v0 v1 vj =
      ((spikedCovMatrix K sigmaSq vj).det * ((K : ℝ) * v1)) /
          (sigmaSq * (sigmaSq + (K : ℝ) * v1)) -
        ((spikedCovMatrix K sigmaSq vj).det * ((K : ℝ) * hJW ^ 2)) /
          (sigmaSq * (sigmaSq / PJ + (K : ℝ) * hJW ^ 2)) := by
  intro v0 v1
  have hv0 : 0 ≤ v0 := by dsimp only [v0]; positivity
  have hv1 : 0 ≤ v1 := by dsimp only [v1]; positivity
  have hden0 : sigmaSq + (K : ℝ) * v0 ≠ 0 := by positivity
  have hden1 : sigmaSq + (K : ℝ) * v1 ≠ 0 := by positivity
  have hdenPJ : sigmaSq * (sigmaSq / PJ + (K : ℝ) * hJW ^ 2) =
      (sigmaSq * (sigmaSq + (K : ℝ) * v0)) / PJ := by
    dsimp only [v0]
    field_simp [hPJ.ne']
  have hnumPJ : (spikedCovMatrix K sigmaSq vj).det * ((K : ℝ) * hJW ^ 2) =
      ((spikedCovMatrix K sigmaSq vj).det * ((K : ℝ) * v0)) / PJ := by
    dsimp only [v0]
    field_simp [hPJ.ne']
  rw [hdenPJ, hnumPJ, div_div_div_cancel_right₀ hPJ.ne', paperKappa_def]
  field_simp [hσ.ne', hden0, hden1]
  ring

/-- Exact ratio relating `paperKappa` to `trueKappa`: `paperKappa` equals
`2 * sigmaSq ^ (K - 1) * trueKappa`. -/
theorem paperKappa_eq_two_mul_pow_mul_trueKappa {K : ℕ} (hK : 1 ≤ K)
    (sigmaSq v0 v1 vj : ℝ) :
    paperKappa K sigmaSq v0 v1 vj =
      2 * sigmaSq ^ (K - 1) * trueKappa K sigmaSq v0 v1 vj := by
  rw [paperKappa_def, det_spikedCovMatrix hK, trueKappa_def]
  by_cases hD : (sigmaSq + (K : ℝ) * v1) * (sigmaSq + (K : ℝ) * v0) = 0
  · have hD2 : 2 * (sigmaSq + (K : ℝ) * v1) * (sigmaSq + (K : ℝ) * v0) = 0 := by
      calc 2 * (sigmaSq + (K : ℝ) * v1) * (sigmaSq + (K : ℝ) * v0)
          = 2 * ((sigmaSq + (K : ℝ) * v1) * (sigmaSq + (K : ℝ) * v0)) := by ring
        _ = 0 := by rw [hD, mul_zero]
    rw [hD, hD2, div_zero, div_zero, mul_zero, mul_zero]
  · have h1 : sigmaSq + (K : ℝ) * v1 ≠ 0 := left_ne_zero_of_mul hD
    have h0 : sigmaSq + (K : ℝ) * v0 ≠ 0 := right_ne_zero_of_mul hD
    field_simp [h1, h0]

/-- Unadjusted multi-antenna DEP expression using `paperKappa` in place of `2 * trueKappa`. -/
noncomputable def paperMultiAntennaDep (I K : ℕ) (sigmaSq v0 v1 : ℝ) : ℝ :=
  1 + regularizedGamma I
      (multiAntennaThreshold I K sigmaSq v0 v1 / paperKappa K sigmaSq v0 v1 v1) -
    regularizedGamma I
      (multiAntennaThreshold I K sigmaSq v0 v1 / paperKappa K sigmaSq v0 v1 v0)

/-- Definitional unfolding of `paperMultiAntennaDep`. -/
theorem paperMultiAntennaDep_def (I K : ℕ) (sigmaSq v0 v1 : ℝ) :
    paperMultiAntennaDep I K sigmaSq v0 v1 =
      1 + regularizedGamma I
          (multiAntennaThreshold I K sigmaSq v0 v1 / paperKappa K sigmaSq v0 v1 v1) -
        regularizedGamma I
          (multiAntennaThreshold I K sigmaSq v0 v1 / paperKappa K sigmaSq v0 v1 v0) := (rfl)

/-- Direct counterexample showing `paperKappa` disagrees with `trueKappa` even at unit noise
power `sigmaSq = 1`. -/
theorem erratum1_kappa_counterexample :
    paperKappa 2 1 1 2 1 ≠ trueKappa 2 1 1 2 1 := by
  rw [paperKappa_eq_two_mul_pow_mul_trueKappa (by omega : 1 ≤ 2), trueKappa_def]
  norm_num

/-- Counterexample showing that under all standing positivity assumptions (`1 ≤ I`, `1 < K`,
`0 < sigmaSq`, `0 < PJ`, `0 < PS`), `paperMultiAntennaDep` disagrees with the true multi-antenna
DEP `multiAntennaDep` whenever `sigmaSq ≠ 1` and `1 < K`. -/
theorem erratum1_multiAntennaDep_counterexample :
    let I : ℕ := 1
    let K : ℕ := 2
    let sigmaSq : ℝ := 1 / 2
    let PJ : ℝ := 1 / 4
    let PS : ℝ := 1 / 2
    let hJW : ℝ := 1
    let hSW : ℝ := 1
    let v0 : ℝ := PJ * hJW ^ 2
    let v1 : ℝ := PJ * hJW ^ 2 + PS * hSW ^ 2
    1 ≤ I ∧ 1 < K ∧ 0 < sigmaSq ∧ 0 < PJ ∧ 0 < PS ∧
      paperMultiAntennaDep I K sigmaSq v0 v1 ≠ multiAntennaDep I K sigmaSq v0 v1 := by
  dsimp only
  refine ⟨le_rfl, by omega, by norm_num, by norm_num, by norm_num, ?_⟩
  have hv0 : (1 / 4 : ℝ) * 1 ^ 2 = 1 / 4 := by norm_num
  have hv1 : (1 / 4 : ℝ) * 1 ^ 2 + (1 / 2 : ℝ) * 1 ^ 2 = 3 / 4 := by norm_num
  rw [hv1, hv0, multiAntennaDep_eq le_rfl (by omega) (by norm_num) (by norm_num) (by norm_num),
    paperMultiAntennaDep_def]
  have hthresh : multiAntennaThreshold 1 2 (1 / 2) (1 / 4) (3 / 4) = Real.log 2 := by
    rw [multiAntennaThreshold_def]
    norm_num
  have hκ0 : 2 * trueKappa 2 (1 / 2) (1 / 4) (3 / 4) (1 / 4) = 1 / 2 := by
    rw [trueKappa_def]
    norm_num
  have hκ1 : 2 * trueKappa 2 (1 / 2) (1 / 4) (3 / 4) (3 / 4) = 1 := by
    rw [trueKappa_def]
    norm_num
  have hp0 : paperKappa 2 (1 / 2) (1 / 4) (3 / 4) (1 / 4) = 1 / 4 := by
    rw [paperKappa_eq_two_mul_pow_mul_trueKappa (by omega : 1 ≤ 2), trueKappa_def]
    norm_num
  have hp1 : paperKappa 2 (1 / 2) (1 / 4) (3 / 4) (3 / 4) = 1 / 2 := by
    rw [paperKappa_eq_two_mul_pow_mul_trueKappa (by omega : 1 ≤ 2), trueKappa_def]
    norm_num
  rw [hthresh, hκ0, hκ1, hp0, hp1]
  have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : Real.log 2 / (1 / 2 : ℝ) = 2 * Real.log 2 := by ring
  have h2 : Real.log 2 / (1 : ℝ) = Real.log 2 := by ring
  have h3 : Real.log 2 / (1 / 4 : ℝ) = 4 * Real.log 2 := by ring
  rw [h1, h2, h3]
  have hcast : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  rw [hcast, regularizedGamma_one (by positivity), regularizedGamma_one hlog_nonneg,
    regularizedGamma_one (by positivity)]
  have hexp1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hexp2 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    have : -(2 * Real.log 2) = (-Real.log 2) + (-Real.log 2) := by ring
    rw [this, Real.exp_add, hexp1]
    norm_num
  have hexp4 : Real.exp (-(4 * Real.log 2)) = 1 / 16 := by
    have : -(4 * Real.log 2) = -(2 * Real.log 2) + -(2 * Real.log 2) := by ring
    rw [this, Real.exp_add, hexp2]
    norm_num
  rw [hexp1, hexp2, hexp4]
  norm_num

end Erratum1

/-! ### 4. Pinsker Lower Bound, Closed-Form KL Divergence, Erratum 3, and Bisection Threshold -/

section PinskerAndKLDivergence

/-- Closed-form multi-antenna KL divergence `I * (log (1 + γ) - γ / (1 + γ))` as a function of
the observation count `I` and effective warden SINR `γ`. -/
noncomputable def klDivOfSinr (I : ℕ) (γ : ℝ) : ℝ :=
  (I : ℝ) * (Real.log (1 + γ) - γ / (1 + γ))

/-- Definitional unfolding of `klDivOfSinr`. -/
theorem klDivOfSinr_def (I : ℕ) (γ : ℝ) :
    klDivOfSinr I γ = (I : ℝ) * (Real.log (1 + γ) - γ / (1 + γ)) := (rfl)

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h1 := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h1

/-- Tensorization of relative entropy across `I` independent observation slots. -/
theorem klDiv_multiAntennaObsMeasure (I K : ℕ) (sigmaSq v0 v1 : ℝ) :
    klDiv (multiAntennaObsMeasure I K sigmaSq v0) (multiAntennaObsMeasure I K sigmaSq v1) =
      (I : ℝ≥0∞) *
        klDiv (multiAntennaSingleSlotMeasure K sigmaSq v0)
          (multiAntennaSingleSlotMeasure K sigmaSq v1) := by
  induction I with
  | zero =>
    have heq : multiAntennaObsMeasure 0 K sigmaSq v0 = multiAntennaObsMeasure 0 K sigmaSq v1 := by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
        rw [huniv, measure_univ, measure_univ]
    simp [heq]
  | succ I ih =>
    let μ₀ := multiAntennaSingleSlotMeasure K sigmaSq v0
    let ν₀ := multiAntennaSingleSlotMeasure K sigmaSq v1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (I + 1) ↦ (Fin K → ℂ)) 0
    have hmap₀ : (multiAntennaObsMeasure (I + 1) K sigmaSq v0).map e =
        μ₀.prod (multiAntennaObsMeasure I K sigmaSq v0) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (I + 1) ↦ μ₀) 0).map_eq
    have hmap₁ : (multiAntennaObsMeasure (I + 1) K sigmaSq v1).map e =
        ν₀.prod (multiAntennaObsMeasure I K sigmaSq v1) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (I + 1) ↦ ν₀) 0).map_eq
    rw [← klDiv_map_measurableEquiv e, hmap₀, hmap₁, klDiv_prod_prod, ih]
    push_cast
    ring

private lemma klDiv_singleSlot_eq_multivariateGaussian (K : ℕ) (sigmaSq v0 v1 : ℝ) :
    klDiv (multiAntennaSingleSlotMeasure K sigmaSq v0)
        (multiAntennaSingleSlotMeasure K sigmaSq v1) =
      klDiv (multivariateGaussian 0 (complexGaussianRealCovariance (spikedCovComplex K sigmaSq v0)))
        (multivariateGaussian 0
          (complexGaussianRealCovariance (spikedCovComplex K sigmaSq v1))) := by
  let e : EuclideanSpace ℝ (Fin K ⊕ Fin K) ≃ᵐ (Fin K → ℂ) :=
    (complexToRealEuclidean (Fin K)).symm.toHomeomorph.toMeasurableEquiv
  have h0 : complexToRealEuclidean (Fin K) 0 = 0 := map_zero _
  rw [multiAntennaSingleSlotMeasure_def, multiAntennaSingleSlotMeasure_def,
    properComplexGaussianMeasure_def, properComplexGaussianMeasure_def, h0]
  exact klDiv_map_measurableEquiv e _ _

/-- Finiteness of the multi-antenna KL divergence when `1 ≤ K`, `0 < sigmaSq`, `0 ≤ v0`, and
`0 ≤ v1`. -/
theorem klDiv_multiAntennaObsMeasure_ne_top (I : ℕ) {K : ℕ} (hK : 1 ≤ K) {sigmaSq v0 v1 : ℝ}
    (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) :
    klDiv (multiAntennaObsMeasure I K sigmaSq v0)
      (multiAntennaObsMeasure I K sigmaSq v1) ≠ ⊤ := by
  have hR0 : (complexGaussianRealCovariance (spikedCovComplex K sigmaSq v0)).PosDef :=
    (posDef_complexGaussianRealCovariance_iff _).mpr (posDef_spikedCovComplex hK hσ hv0)
  have hR1 : (complexGaussianRealCovariance (spikedCovComplex K sigmaSq v1)).PosDef :=
    (posDef_complexGaussianRealCovariance_iff _).mpr (posDef_spikedCovComplex hK hσ hv1)
  rw [klDiv_multiAntennaObsMeasure, klDiv_singleSlot_eq_multivariateGaussian]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top I) (klDiv_multivariateGaussian_ne_top hR0 hR1)

/-- Closed-form multi-antenna KL divergence in terms of the effective warden SINR
`γ = K * (v1 - v0) / (sigmaSq + K * v0)`. -/
theorem toReal_klDiv_multiAntennaObsMeasure (I : ℕ) {K : ℕ} (hK : 1 ≤ K) {sigmaSq v0 v1 : ℝ}
    (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv01 : v0 ≤ v1) :
    (klDiv (multiAntennaObsMeasure I K sigmaSq v0)
        (multiAntennaObsMeasure I K sigmaSq v1)).toReal =
      klDivOfSinr I ((K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v0)) := by
  have hγ_nonneg : 0 ≤ (K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v0) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hv01)) (by positivity)
  have h1γ_pos : 0 < 1 + (K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v0) := by linarith
  have hS0 : (spikedCovMatrix K sigmaSq v0).PosDef := posDef_spikedCovMatrix hK hσ hv0
  have hS1 : (spikedCovMatrix K sigmaSq v1).PosDef := posDef_spikedCovMatrix hK hσ hv1
  have hR0 : (complexGaussianRealCovariance (spikedCovComplex K sigmaSq v0)).PosDef :=
    (posDef_complexGaussianRealCovariance_iff _).mpr (posDef_spikedCovComplex hK hσ hv0)
  have hR1 : (complexGaussianRealCovariance (spikedCovComplex K sigmaSq v1)).PosDef :=
    (posDef_complexGaussianRealCovariance_iff _).mpr (posDef_spikedCovComplex hK hσ hv1)
  let D0 : Matrix (Fin K) (Fin K) ℝ := (2⁻¹ : ℝ) • spikedCovMatrix K sigmaSq v0
  let D1 : Matrix (Fin K) (Fin K) ℝ := (2⁻¹ : ℝ) • spikedCovMatrix K sigmaSq v1
  have hR0_block : complexGaussianRealCovariance (spikedCovComplex K sigmaSq v0) =
      Matrix.fromBlocks D0 0 0 D0 := by
    have hmap : spikedCovComplex K sigmaSq v0 =
        (spikedCovMatrix K sigmaSq v0).map (algebraMap ℝ ℂ) := by
      ext i j
      simp [spikedCovComplex_apply]
    rw [complexGaussianRealCovariance_def, hmap,
      Matrix.realify_map_ofReal (spikedCovMatrix K sigmaSq v0)]
    ext p q
    rcases p with i | i <;> rcases q with j | j <;> simp [D0]
  have hR1_block : complexGaussianRealCovariance (spikedCovComplex K sigmaSq v1) =
      Matrix.fromBlocks D1 0 0 D1 := by
    have hmap : spikedCovComplex K sigmaSq v1 =
        (spikedCovMatrix K sigmaSq v1).map (algebraMap ℝ ℂ) := by
      ext i j
      simp [spikedCovComplex_apply]
    rw [complexGaussianRealCovariance_def, hmap,
      Matrix.realify_map_ofReal (spikedCovMatrix K sigmaSq v1)]
    ext p q
    rcases p with i | i <;> rcases q with j | j <;> simp [D1]
  have hD1_unit : IsUnit D1.det := by
    refine isUnit_iff_ne_zero.mpr ?_
    dsimp only [D1]
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hS1.det_pos.ne'
  have hR1_inv : (Matrix.fromBlocks D1 0 0 D1)⁻¹ = Matrix.fromBlocks D1⁻¹ 0 0 D1⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv D1 hD1_unit]
    simp [← Matrix.fromBlocks_one]
  have hD1_inv : D1⁻¹ = (2 : ℝ) • (spikedCovMatrix K sigmaSq v1)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [D1]
    rw [smul_mul_smul_comm, mul_comm (2⁻¹ : ℝ) 2, mul_inv_cancel₀ two_ne_zero, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS1.det_pos.ne')]
  have hdet_ratio :
      (complexGaussianRealCovariance (spikedCovComplex K sigmaSq v1)).det /
        (complexGaussianRealCovariance (spikedCovComplex K sigmaSq v0)).det =
        ((sigmaSq + (K : ℝ) * v1) / (sigmaSq + (K : ℝ) * v0)) ^ 2 := by
    rw [hR1_block, hR0_block, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
    dsimp only [D0, D1]
    rw [Matrix.det_smul, Matrix.det_smul, det_spikedCovMatrix hK, det_spikedCovMatrix hK]
    have hpow2 : (2⁻¹ : ℝ) ^ Fintype.card (Fin K) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpowσ : sigmaSq ^ (K - 1) ≠ 0 := pow_ne_zero _ hσ.ne'
    have hden0 : sigmaSq + (K : ℝ) * v0 ≠ 0 := by positivity
    field_simp [hpow2, hpowσ, hden0]
  have htrace_prod :
      ((complexGaussianRealCovariance (spikedCovComplex K sigmaSq v1))⁻¹ *
        complexGaussianRealCovariance (spikedCovComplex K sigmaSq v0)).trace =
        2 * ((spikedCovMatrix K sigmaSq v1)⁻¹ * spikedCovMatrix K sigmaSq v0).trace := by
    rw [hR1_block, hR0_block, hR1_inv, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hD_prod : D1⁻¹ * D0 = (spikedCovMatrix K sigmaSq v1)⁻¹ * spikedCovMatrix K sigmaSq v0 := by
      dsimp only [D0]
      rw [hD1_inv, smul_mul_smul_comm]
      norm_num
    rw [hD_prod]
    simp [Matrix.trace, Fintype.sum_sum_type, two_mul]
  have htrace_spiked :
      ((spikedCovMatrix K sigmaSq v1)⁻¹ * spikedCovMatrix K sigmaSq v0).trace =
        (K : ℝ) - (K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v1) := by
    rw [inv_spikedCovMatrix K hσ hv1, spikedCovMatrix_def]
    set J : Matrix (Fin K) (Fin K) ℝ := Matrix.of (fun _ _ ↦ 1)
    have hJJ : J * J = (K : ℝ) • J := by
      ext i j
      simp [J, Matrix.mul_apply]
    have hmul :
        (sigmaSq⁻¹ • ((1 : Matrix (Fin K) (Fin K) ℝ) -
            (v1 / (sigmaSq + (K : ℝ) * v1)) • J)) *
          (sigmaSq • (1 : Matrix (Fin K) (Fin K) ℝ) + v0 • J) =
          (1 : Matrix (Fin K) (Fin K) ℝ) + ((v0 - v1) / (sigmaSq + (K : ℝ) * v1)) • J := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hJJ, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, J,
        Matrix.of_apply, smul_eq_mul]
      have hden1 : sigmaSq + (K : ℝ) * v1 ≠ 0 := by positivity
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte, mul_one] <;>
        field_simp [hσ.ne', hden1] <;> ring
    rw [hmul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    have htrJ : J.trace = (K : ℝ) := by simp [Matrix.trace, J]
    rw [htrJ, smul_eq_mul]
    ring
  have h1γ_eq : 1 + (K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v0) =
      (sigmaSq + (K : ℝ) * v1) / (sigmaSq + (K : ℝ) * v0) := by
    have hden0 : sigmaSq + (K : ℝ) * v0 ≠ 0 := by positivity
    field_simp [hden0]
    ring
  have hγ_div :
      ((K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v0)) /
        (1 + (K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v0)) =
        (K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v1) := by
    have hden0 : sigmaSq + (K : ℝ) * v0 ≠ 0 := by positivity
    have hden1 : sigmaSq + (K : ℝ) * v1 ≠ 0 := by positivity
    rw [h1γ_eq]
    field_simp [hden0, hden1]
  rw [klDiv_multiAntennaObsMeasure, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    klDiv_singleSlot_eq_multivariateGaussian,
    toReal_klDiv_multivariateGaussian_same_mean 0 hR0 hR1, hdet_ratio, htrace_prod,
    htrace_spiked, Fintype.card_sum, Fintype.card_fin, Nat.cast_add,
    Real.log_pow, ← h1γ_eq, ← hγ_div, klDivOfSinr_def]
  ring

/-- **Pinsker's lower bound on the multi-antenna DEP**: for `1 ≤ K`, `0 < sigmaSq`, `0 ≤ v0`,
and `0 ≤ v1`, `1 - √((1/2) * klDiv.toReal) ≤ multiAntennaDep`. -/
theorem multiAntennaDep_ge_pinsker (I : ℕ) {K : ℕ} (hK : 1 ≤ K) {sigmaSq v0 v1 : ℝ}
    (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) :
    1 - Real.sqrt ((1 / 2 : ℝ) *
      (klDiv (multiAntennaObsMeasure I K sigmaSq v0)
        (multiAntennaObsMeasure I K sigmaSq v1)).toReal) ≤
      multiAntennaDep I K sigmaSq v0 v1 := by
  let μ := multiAntennaObsMeasure I K sigmaSq v0
  let ν := multiAntennaObsMeasure I K sigmaSq v1
  let thresh := multiAntennaThreshold I K sigmaSq v0 v1
  let s : Set (Fin I → Fin K → ℂ) := {Y | thresh ≤ omegaStat I K sigmaSq v0 v1 Y}
  have hmeas_omega : Measurable (omegaStat I K sigmaSq v0 v1) := by fun_prop
  have hs : MeasurableSet s := measurableSet_le measurable_const hmeas_omega
  have hs_compl : sᶜ = {Y | omegaStat I K sigmaSq v0 v1 Y < thresh} := by
    ext Y
    simp [s]
  have hdep : multiAntennaDep I K sigmaSq v0 v1 = 1 - (ν.real s - μ.real s) := by
    rw [multiAntennaDep_def]
    change μ.real s + ν.real {Y | omegaStat I K sigmaSq v0 v1 Y < thresh} = _
    rw [← hs_compl, measureReal_compl hs, probReal_univ]
    ring
  have hfin : klDiv μ ν ≠ ⊤ := klDiv_multiAntennaObsMeasure_ne_top I hK hσ hv0 hv1
  have hpinsker : 2 * (μ.real s - ν.real s) ^ 2 ≤ (klDiv μ ν).toReal := by
    have h := two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) hs
    have hnonneg : 0 ≤ 2 * (μ.real s - ν.real s) ^ 2 := by positivity
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h
  have hsq : (ν.real s - μ.real s) ^ 2 ≤ (1 / 2 : ℝ) * (klDiv μ ν).toReal := by
    have heq : (ν.real s - μ.real s) ^ 2 = (μ.real s - ν.real s) ^ 2 := by ring
    linarith
  have hsqrt : ν.real s - μ.real s ≤ Real.sqrt ((1 / 2 : ℝ) * (klDiv μ ν).toReal) := by
    calc ν.real s - μ.real s
        ≤ |ν.real s - μ.real s| := le_abs_self _
      _ = Real.sqrt ((ν.real s - μ.real s) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((1 / 2 : ℝ) * (klDiv μ ν).toReal) := Real.sqrt_le_sqrt hsq
  rw [hdep]
  linarith

/-- Sufficient KL divergence covertness condition: if `klDiv.toReal ≤ 2 * eps ^ 2` with
`0 ≤ eps`, then the multi-antenna DEP satisfies `1 - eps ≤ multiAntennaDep`. -/
theorem multiAntennaDep_ge_one_sub_eps_of_klDiv_le (I : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {sigmaSq v0 v1 eps : ℝ} (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1)
    (heps : 0 ≤ eps)
    (hkl : (klDiv (multiAntennaObsMeasure I K sigmaSq v0)
      (multiAntennaObsMeasure I K sigmaSq v1)).toReal ≤ 2 * eps ^ 2) :
    1 - eps ≤ multiAntennaDep I K sigmaSq v0 v1 := by
  have hpinsker := multiAntennaDep_ge_pinsker I hK hσ hv0 hv1
  have hle : (1 / 2 : ℝ) *
      (klDiv (multiAntennaObsMeasure I K sigmaSq v0)
        (multiAntennaObsMeasure I K sigmaSq v1)).toReal ≤ eps ^ 2 := by linarith
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) *
      (klDiv (multiAntennaObsMeasure I K sigmaSq v0)
        (multiAntennaObsMeasure I K sigmaSq v1)).toReal) ≤ eps := by
    calc Real.sqrt _ ≤ Real.sqrt (eps ^ 2) := Real.sqrt_le_sqrt hle
      _ = eps := Real.sqrt_sq heps
  linarith

/-! ### 5. Erratum 3: Missing Prefactor `I` in Intermediate Appendix A Displays -/

/-- Unscaled sum `D_1 + D_2 + D_3 = log (1 + γ) - γ / (1 + γ)` appearing in intermediate
displays of the source derivation of the multi-antenna KL divergence. -/
noncomputable def appendixADSum (γ : ℝ) : ℝ :=
  Real.log (1 + γ) - γ / (1 + γ)

/-- Definitional unfolding of `appendixADSum`. -/
theorem appendixADSum_def (γ : ℝ) :
    appendixADSum γ = Real.log (1 + γ) - γ / (1 + γ) := (rfl)

/-- The true multi-antenna KL divergence is `I` times `appendixADSum γ`. -/
theorem toReal_klDiv_multiAntennaObsMeasure_eq_mul_appendixADSum (I : ℕ) {K : ℕ}
    (hK : 1 ≤ K) {sigmaSq v0 v1 : ℝ} (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1)
    (hv01 : v0 ≤ v1) :
    (klDiv (multiAntennaObsMeasure I K sigmaSq v0)
        (multiAntennaObsMeasure I K sigmaSq v1)).toReal =
      (I : ℝ) * appendixADSum ((K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v0)) := by
  rw [toReal_klDiv_multiAntennaObsMeasure I hK hσ hv0 hv1 hv01, klDivOfSinr_def,
    appendixADSum_def]

/-! ### 6. Monotonicity of `klDivOfSinr` and Unique SINR Threshold `γ_{max,2}` -/

/-- Derivative of `klDivOfSinr I` on `(-1, ∞)`:
`(d/dγ) [I * (log (1 + γ) - γ / (1 + γ))] = I * (γ / (1 + γ) ^ 2)`. -/
theorem hasDerivAt_klDivOfSinr (I : ℕ) {γ : ℝ} (hγ : -1 < γ) :
    HasDerivAt (klDivOfSinr I) ((I : ℝ) * (γ / (1 + γ) ^ 2)) γ := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 γ := by
    simpa using (hasDerivAt_id γ).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + γ)) γ := by
    simpa [one_div] using hadd.log h1γ
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (1 + x))
      ((1 * (1 + γ) - γ * 1) / (1 + γ) ^ 2) γ :=
    (hasDerivAt_id γ).div hadd h1γ
  have hsub := (hlog.sub hdiv).const_mul (I : ℝ)
  refine hsub.congr_deriv ?_
  field_simp [h1γ]
  ring

private lemma continuousOn_klDivOfSinr (I : ℕ) :
    ContinuousOn (klDivOfSinr I) (Ici 0) := by
  have hfun : klDivOfSinr I = fun x : ℝ ↦ (I : ℝ) * (Real.log (1 + x) - x / (1 + x)) :=
    funext fun x ↦ klDivOfSinr_def I x
  rw [hfun]
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
  · refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun x hx ↦ ?_
    have : 0 ≤ x := hx
    linarith
  · refine continuousOn_id.div (continuous_const.add continuous_id).continuousOn fun x hx ↦ ?_
    have : 0 ≤ x := hx
    linarith

/-- For `1 ≤ I`, `klDivOfSinr I` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_klDivOfSinr {I : ℕ} (hI : 1 ≤ I) :
    StrictMonoOn (klDivOfSinr I) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_klDivOfSinr I) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hx
  rw [(hasDerivAt_klDivOfSinr I (by linarith)).deriv]
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr (by omega)
  have h1x : 0 < 1 + x := by linarith
  positivity

/-- Counterexample showing that for `I = 2, K = 2, sigmaSq = 1, v0 = 1, v1 = 2` (so `γ = 2 / 3`),
the unscaled expression `appendixADSum (2 / 3)` differs from the multi-antenna KL divergence. -/
theorem erratum3_appendixA_prefactor_counterexample :
    appendixADSum (2 / 3) ≠
      (klDiv (multiAntennaObsMeasure 2 2 1 1) (multiAntennaObsMeasure 2 2 1 2)).toReal := by
  rw [toReal_klDiv_multiAntennaObsMeasure_eq_mul_appendixADSum 2 (by omega : 1 ≤ 2)
    zero_lt_one zero_le_one (by norm_num) (by norm_num)]
  have hγ : ((2 : ℕ) : ℝ) * (2 - 1) / (1 + ((2 : ℕ) : ℝ) * 1) = 2 / 3 := by norm_num
  rw [hγ]
  have h0 : klDivOfSinr 1 0 = 0 := by simp [klDivOfSinr_def]
  have hpos : 0 < appendixADSum (2 / 3) := by
    have hlt := strictMonoOn_klDivOfSinr (le_rfl : 1 ≤ 1)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2 / 3)) (by norm_num)
    rw [h0, klDivOfSinr_def, Nat.cast_one, one_mul, ← appendixADSum_def] at hlt
    exact hlt
  push_cast
  linarith

/-- For `1 ≤ I`, `klDivOfSinr I γ → +∞` as `γ → +∞`. -/
theorem tendsto_klDivOfSinr_atTop {I : ℕ} (hI : 1 ≤ I) :
    Filter.Tendsto (klDivOfSinr I) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun γ : ℝ ↦ Real.log (1 + γ) - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1)
      (Real.tendsto_log_atTop.comp
        (Filter.tendsto_atTop_add_const_left Filter.atTop 1 Filter.tendsto_id))
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h1
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with γ hγ
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hγpos : 0 < γ := lt_of_lt_of_le (zero_lt_one.trans hexp1) hγ
  have h1γ : 0 < 1 + γ := by linarith
  have hlog : 1 ≤ Real.log (1 + γ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 + γ) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hfrac : γ / (1 + γ) ≤ 1 := (div_le_one h1γ).mpr (by linarith)
  have hIge : (1 : ℝ) ≤ I := Nat.one_le_cast.mpr hI
  rw [klDivOfSinr_def]
  calc Real.log (1 + γ) - 1
      ≤ Real.log (1 + γ) - γ / (1 + γ) := by linarith
    _ = 1 * (Real.log (1 + γ) - γ / (1 + γ)) := (one_mul _).symm
    _ ≤ (I : ℝ) * (Real.log (1 + γ) - γ / (1 + γ)) :=
        mul_le_mul_of_nonneg_right hIge (by linarith)

/-- Existence and uniqueness of the positive SINR threshold `γ > 0` solving
`klDivOfSinr I γ = 2 * eps ^ 2` for `1 ≤ I` and `0 < eps`. -/
theorem exists_unique_gammaMax2 {I : ℕ} (hI : 1 ≤ I) {eps : ℝ} (heps : 0 < eps) :
    ∃! γ : ℝ, 0 < γ ∧ klDivOfSinr I γ = 2 * eps ^ 2 := by
  have htarget : 0 < 2 * eps ^ 2 := by positivity
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp (tendsto_klDivOfSinr_atTop hI)) (2 * eps ^ 2))
  let b : ℝ := max B₀ 1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hfb : 2 * eps ^ 2 ≤ klDivOfSinr I b := hB₀ b (le_max_left B₀ 1)
  have hcont : ContinuousOn (klDivOfSinr I) (Icc 0 b) :=
    (continuousOn_klDivOfSinr I).mono Icc_subset_Ici_self
  have h0 : klDivOfSinr I 0 = 0 := by simp [klDivOfSinr_def]
  have hivt := intermediate_value_Icc hb_pos.le hcont
    ⟨by linarith [h0], hfb⟩
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := hivt
  have hγ_pos : 0 < γ := by
    rcases hγ_mem.1.eq_or_lt with rfl | hlt
    · rw [h0] at hγ_eq
      linarith
    · exact hlt
  refine ⟨γ, ⟨hγ_pos, hγ_eq⟩, fun γ' ⟨hγ'_pos, hγ'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_klDivOfSinr hI).injOn (mem_Ici.mpr hγ'_pos.le)
    (mem_Ici.mpr hγ_pos.le) (hγ'_eq.trans hγ_eq.symm)

/-- Unique positive SINR threshold `γ_{max,2}` solving `klDivOfSinr I γ = 2 * eps ^ 2` when
`1 ≤ I` and `0 < eps` (defaulting to `0` outside that domain). -/
noncomputable def gammaMax2 (I : ℕ) (eps : ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ I ∧ 0 < eps then (exists_unique_gammaMax2 h.1 h.2).choose else 0

/-- Positivity of `gammaMax2 I eps` for `1 ≤ I` and `0 < eps`. -/
theorem gammaMax2_pos {I : ℕ} (hI : 1 ≤ I) {eps : ℝ} (heps : 0 < eps) :
    0 < gammaMax2 I eps := by
  classical
  have h : 1 ≤ I ∧ 0 < eps := ⟨hI, heps⟩
  rw [gammaMax2, dite_eq_left h]
  exact (exists_unique_gammaMax2 h.1 h.2).choose_spec.1.1

/-- Characteristic equation `klDivOfSinr I (gammaMax2 I eps) = 2 * eps ^ 2`. -/
theorem klDivOfSinr_gammaMax2 {I : ℕ} (hI : 1 ≤ I) {eps : ℝ} (heps : 0 < eps) :
    klDivOfSinr I (gammaMax2 I eps) = 2 * eps ^ 2 := by
  classical
  have h : 1 ≤ I ∧ 0 < eps := ⟨hI, heps⟩
  rw [gammaMax2, dite_eq_left h]
  exact (exists_unique_gammaMax2 h.1 h.2).choose_spec.1.2

/-- Uniqueness characterization of `gammaMax2 I eps` among positive reals. -/
theorem gammaMax2_unique {I : ℕ} (hI : 1 ≤ I) {eps γ : ℝ} (heps : 0 < eps)
    (hγ : 0 < γ) (heq : klDivOfSinr I γ = 2 * eps ^ 2) :
    γ = gammaMax2 I eps := by
  classical
  have h : 1 ≤ I ∧ 0 < eps := ⟨hI, heps⟩
  rw [gammaMax2, dite_eq_left h]
  exact (exists_unique_gammaMax2 h.1 h.2).choose_spec.2 γ ⟨hγ, heq⟩

/-- Equivalence between the KL covertness bound `klDivOfSinr I γ ≤ 2 * eps ^ 2` and the
SINR upper bound `γ ≤ gammaMax2 I eps` for `γ ≥ 0`. -/
theorem klDivOfSinr_le_iff_le_gammaMax2 {I : ℕ} (hI : 1 ≤ I) {eps : ℝ} (heps : 0 < eps)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    klDivOfSinr I γ ≤ 2 * eps ^ 2 ↔ γ ≤ gammaMax2 I eps := by
  have hg_pos : 0 < gammaMax2 I eps := gammaMax2_pos hI heps
  have hg_eq : klDivOfSinr I (gammaMax2 I eps) = 2 * eps ^ 2 := klDivOfSinr_gammaMax2 hI heps
  have hmono := strictMonoOn_klDivOfSinr hI
  constructor
  · intro hle
    by_contra hnot
    have hgt : gammaMax2 I eps < γ := lt_of_not_ge hnot
    have hkl_gt := hmono (mem_Ici.mpr hg_pos.le) (mem_Ici.mpr hγ) hgt
    linarith
  · intro hle
    rw [← hg_eq]
    exact hmono.monotoneOn (mem_Ici.mpr hγ) (mem_Ici.mpr hg_pos.le) hle

/-- Equivalence between the multi-antenna KL covertness constraint `klDiv ≤ 2 * eps ^ 2` and
the effective SINR constraint `K * (v1 - v0) / (sigmaSq + K * v0) ≤ gammaMax2 I eps`. -/
theorem toReal_klDiv_multiAntennaObsMeasure_le_iff {I K : ℕ} (hI : 1 ≤ I) (hK : 1 ≤ K)
    {sigmaSq v0 v1 eps : ℝ} (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1)
    (hv01 : v0 ≤ v1) (heps : 0 < eps) :
    (klDiv (multiAntennaObsMeasure I K sigmaSq v0)
        (multiAntennaObsMeasure I K sigmaSq v1)).toReal ≤ 2 * eps ^ 2 ↔
      (K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v0) ≤ gammaMax2 I eps := by
  have hγ_nonneg : 0 ≤ (K : ℝ) * (v1 - v0) / (sigmaSq + (K : ℝ) * v0) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hv01)) (by positivity)
  rw [toReal_klDiv_multiAntennaObsMeasure I hK hσ hv0 hv1 hv01,
    klDivOfSinr_le_iff_le_gammaMax2 hI heps hγ_nonneg]

/-- For fixed `1 ≤ I`, `gammaMax2 I eps` is strictly increasing in `eps > 0`. -/
theorem strictMonoOn_gammaMax2_eps {I : ℕ} (hI : 1 ≤ I) :
    StrictMonoOn (gammaMax2 I) (Ioi 0) := by
  intro eps₁ h₁ eps₂ h₂ hlt
  have heps₁ : 0 < eps₁ := h₁
  have heps₂ : 0 < eps₂ := h₂
  have hg₁ : 0 < gammaMax2 I eps₁ := gammaMax2_pos hI heps₁
  have hg₂ : 0 < gammaMax2 I eps₂ := gammaMax2_pos hI heps₂
  have hkl₁ := klDivOfSinr_gammaMax2 hI heps₁
  have hkl₂ := klDivOfSinr_gammaMax2 hI heps₂
  have hsq : 2 * eps₁ ^ 2 < 2 * eps₂ ^ 2 := by nlinarith
  by_contra hnot
  have hle : gammaMax2 I eps₂ ≤ gammaMax2 I eps₁ :=
    (lt_or_eq_of_le (not_lt.mp hnot)).elim le_of_lt le_of_eq
  have hkl_le := (strictMonoOn_klDivOfSinr hI).monotoneOn
    (mem_Ici.mpr hg₂.le) (mem_Ici.mpr hg₁.le) hle
  linarith

/-- For fixed `0 < eps`, `gammaMax2 I eps` is strictly decreasing in `I ≥ 1`. -/
theorem strictAnti_gammaMax2_I {eps : ℝ} (heps : 0 < eps) {I₁ I₂ : ℕ}
    (hI₁ : 1 ≤ I₁) (hlt : I₁ < I₂) :
    gammaMax2 I₂ eps < gammaMax2 I₁ eps := by
  have hI₂ : 1 ≤ I₂ := by omega
  have hg₁ : 0 < gammaMax2 I₁ eps := gammaMax2_pos hI₁ heps
  have hg₂ : 0 < gammaMax2 I₂ eps := gammaMax2_pos hI₂ heps
  have h0 : klDivOfSinr 1 0 = 0 := by simp [klDivOfSinr_def]
  have happ : 0 < appendixADSum (gammaMax2 I₂ eps) := by
    have h := strictMonoOn_klDivOfSinr (le_rfl : 1 ≤ 1)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hg₂.le) hg₂
    rwa [h0, klDivOfSinr_def, Nat.cast_one, one_mul, ← appendixADSum_def] at h
  have hI_cast : (I₁ : ℝ) < (I₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hkl_lt : klDivOfSinr I₁ (gammaMax2 I₂ eps) < klDivOfSinr I₁ (gammaMax2 I₁ eps) := by
    rw [klDivOfSinr_gammaMax2 hI₁ heps, ← klDivOfSinr_gammaMax2 hI₂ heps,
      klDivOfSinr_def, klDivOfSinr_def, ← appendixADSum_def]
    exact mul_lt_mul_of_pos_right hI_cast happ
  by_contra hnot
  have hle : gammaMax2 I₁ eps ≤ gammaMax2 I₂ eps := not_lt.mp hnot
  have hkl_le := (strictMonoOn_klDivOfSinr hI₁).monotoneOn
    (mem_Ici.mpr hg₁.le) (mem_Ici.mpr hg₂.le) hle
  linarith

/-- Set-restricted form of `strictAnti_gammaMax2_I` on `Set.Ici 1`. -/
theorem strictAntiOn_gammaMax2_I {eps : ℝ} (heps : 0 < eps) :
    StrictAntiOn (fun I : ℕ ↦ gammaMax2 I eps) (Ici 1) :=
  fun _ h₁ _ _ hlt ↦ strictAnti_gammaMax2_I heps h₁ hlt

end PinskerAndKLDivergence

end Papers.arxiv_2310_13932
