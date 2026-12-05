module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "On plurisubharmonic Gaussian
   correlation of Barthe and Cordero-Erausquin", arXiv:2304.12970,
   https://arxiv.org/abs/2304.12970v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import PaperLib.Geometry.ComplexGeometricAnalysis.Pluripotential
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Sub-Gaussian Growth and Plurisubharmonic Controlled-Growth API

This module establishes the sub-Gaussian growth predicates, complex Gaussian `L²` integrability,
canonical `EReal` lower truncations (`pshCutoff`), and benchmark witnesses/sharpness counterexamples
for `Papers/arxiv_2304_12970/PshRegularization.lean`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_12970.HasSubgaussianBound`: sub-Gaussian upper norm bound
  `‖u z‖ ≤ C * Real.exp (c * ∑ j, ‖z j‖ ^ 2)` with `0 ≤ C` and `0 ≤ c < 1 / 2`.
* `Papers.arxiv_2304_12970.HasControlledGrowth`: controlled growth at infinity for extended-real
  potentials `u : (Fin n → ℂ) → EReal`, combining a sub-Gaussian upper bound (`0 ≤ c < 1 / 2`) with
  `L²` integrability `∫⁻ z, (u z).abs ^ 2 ∂γ < ⊤`.
* `Papers.arxiv_2304_12970.isPlurisubharmonicOn_and_hasControlledGrowth_log_norm_coord`:
  singular logarithmic coordinate potential `z ↦ log ‖z j‖` witness.
* `Papers.arxiv_2304_12970.not_hasControlledGrowth_exp_half_sum_norm_sq`:
  sharpness of `c < 1 / 2`.
* `Papers.arxiv_2304_12970.pshCutoff`: real-valued lower truncation
  `z ↦ (max (u z) (-M : EReal)).toReal`.

## Source correspondence

* `Hua-ComplexGaussCorr.ltx`:
  - `\label{thm:BCE}` (growth hypothesis and lower truncation):
    `HasSubgaussianBound`, `HasControlledGrowth`, `pshCutoff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology ComplexOrder Matrix

namespace Papers.arxiv_2304_12970

/-! ### Sub-Gaussian norm bounds and Gaussian `L²` integrability -/

/-- A vector-valued function `u : (Fin n → ℂ) → E` satisfies a **sub-Gaussian bound** if there
exist constants `0 ≤ C` and `0 ≤ c < 1 / 2` such that
`‖u z‖ ≤ C * Real.exp (c * ∑ j, ‖z j‖ ^ 2)` for every `z : Fin n → ℂ`. -/
def HasSubgaussianBound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (u : (Fin n → ℂ) → E) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ c < 1 / 2 ∧
    ∀ z : Fin n → ℂ, ‖u z‖ ≤ C * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2)

/-- Explicit unfolding of `HasSubgaussianBound`. -/
theorem hasSubgaussianBound_def {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (u : (Fin n → ℂ) → E) :
    HasSubgaussianBound u =
      (∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ c < 1 / 2 ∧
        ∀ z : Fin n → ℂ, ‖u z‖ ≤ C * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2)) :=
  rfl

/-- Equivalence characterization of `HasSubgaussianBound`. -/
@[simp, grind =]
theorem hasSubgaussianBound_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {u : (Fin n → ℂ) → E} :
    HasSubgaussianBound u ↔
      ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ c < 1 / 2 ∧
        ∀ z : Fin n → ℂ, ‖u z‖ ≤ C * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) :=
  Iff.rfl

/-- Every constant function satisfies `HasSubgaussianBound`. -/
theorem hasSubgaussianBound_const {n : ℕ} {E : Type*} [NormedAddCommGroup E] (v : E) :
    HasSubgaussianBound (fun _ : Fin n → ℂ ↦ v) :=
  ⟨‖v‖, 0, norm_nonneg v, le_rfl, by norm_num, fun _ ↦ by simp⟩

/-- Scalar multiplication preserves `HasSubgaussianBound`. -/
theorem HasSubgaussianBound.const_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : (Fin n → ℂ) → E} (hu : HasSubgaussianBound u) (a : ℝ) :
    HasSubgaussianBound (fun z ↦ a • u z) := by
  obtain ⟨C, c, hC, hc0, hc, hbound⟩ := hu
  refine ⟨|a| * C, c, mul_nonneg (abs_nonneg a) hC, hc0, hc, fun z ↦ ?_⟩
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound z) (abs_nonneg a)

/-- Addition preserves `HasSubgaussianBound`. -/
theorem HasSubgaussianBound.add {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {u v : (Fin n → ℂ) → E} (hu : HasSubgaussianBound u) (hv : HasSubgaussianBound v) :
    HasSubgaussianBound (fun z ↦ u z + v z) := by
  obtain ⟨Cu, cu, hCu, hcu0, hcu, hbu⟩ := hu
  obtain ⟨Cv, cv, hCv, hcv0, hcv, hbv⟩ := hv
  refine ⟨Cu + Cv, max cu cv, add_nonneg hCu hCv, le_max_of_le_left hcu0,
    max_lt hcu hcv, fun z ↦ ?_⟩
  have hsum : 0 ≤ ∑ j : Fin n, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have heu : Real.exp (cu * ∑ j : Fin n, ‖z j‖ ^ 2) ≤
      Real.exp (max cu cv * ∑ j : Fin n, ‖z j‖ ^ 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left cu cv) hsum)
  have hev : Real.exp (cv * ∑ j : Fin n, ‖z j‖ ^ 2) ≤
      Real.exp (max cu cv * ∑ j : Fin n, ‖z j‖ ^ 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right cu cv) hsum)
  calc
    ‖u z + v z‖ ≤ ‖u z‖ + ‖v z‖ := norm_add_le _ _
    _ ≤ Cu * Real.exp (cu * ∑ j, ‖z j‖ ^ 2) + Cv * Real.exp (cv * ∑ j, ‖z j‖ ^ 2) :=
      add_le_add (hbu z) (hbv z)
    _ ≤ Cu * Real.exp (max cu cv * ∑ j, ‖z j‖ ^ 2) +
          Cv * Real.exp (max cu cv * ∑ j, ‖z j‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left heu hCu) (mul_le_mul_of_nonneg_left hev hCv)
    _ = (Cu + Cv) * Real.exp (max cu cv * ∑ j, ‖z j‖ ^ 2) := (add_mul _ _ _).symm

private lemma pow_one_add_sum_norm_le_exp {n : ℕ} (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Fin n → ℂ,
      (1 + ∑ j : Fin n, ‖z j‖) ^ m ≤ K * Real.exp (η * ∑ j : Fin n, ‖z j‖ ^ 2) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨1, zero_le_one, fun z ↦ ?_⟩
    rw [pow_zero, one_mul]
    exact Real.one_le_exp (mul_nonneg hη.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
    let A : ℝ := (n + 1 : ℝ) * max 1 ((m : ℝ) / η)
    have hA_pos : 0 < A := by positivity
    refine ⟨A ^ m, pow_nonneg hA_pos.le m, fun z ↦ ?_⟩
    let T : ℝ := ∑ j : Fin n, ‖z j‖ ^ 2
    have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_le : 1 + ∑ j : Fin n, ‖z j‖ ≤ (n + 1 : ℝ) * (1 + T) := by
      have hcoord : ∑ j : Fin n, ‖z j‖ ≤ ∑ j : Fin n, (1 + ‖z j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (‖z j‖ - 1)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        at hcoord
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h1T : 1 + T ≤ max 1 ((m : ℝ) / η) * (1 + η * T / m) := by
      have h1 : (1 : ℝ) ≤ max 1 ((m : ℝ) / η) := le_max_left _ _
      have h2 : ((m : ℝ) / η) ≤ max 1 ((m : ℝ) / η) := le_max_right _ _
      have hmul : max 1 ((m : ℝ) / η) * (η * T / m) =
          (max 1 ((m : ℝ) / η) * (η / m)) * T := by ring
      have hge1 : 1 ≤ max 1 ((m : ℝ) / η) * (η / m) := by
        have : ((m : ℝ) / η) * (η / m) = 1 := by field_simp [hη.ne', hm_pos.ne']
        nlinarith [div_pos hη hm_pos]
      nlinarith
    have hbase : 1 + ∑ j : Fin n, ‖z j‖ ≤ A * Real.exp (η * T / m) := by
      calc
        1 + ∑ j : Fin n, ‖z j‖ ≤ (n + 1 : ℝ) * (1 + T) := hsum_le
        _ ≤ (n + 1 : ℝ) * (max 1 ((m : ℝ) / η) * (1 + η * T / m)) :=
          mul_le_mul_of_nonneg_left h1T (by positivity)
        _ = A * (1 + η * T / m) := by ring
        _ ≤ A * Real.exp (η * T / m) :=
          mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (η * T / m)]) hA_pos.le
    calc
      (1 + ∑ j : Fin n, ‖z j‖) ^ m ≤ (A * Real.exp (η * T / m)) ^ m :=
        pow_le_pow_left₀ (by positivity) hbase m
      _ = A ^ m * (Real.exp (η * T / m)) ^ m := mul_pow _ _ _
      _ = A ^ m * Real.exp ((m : ℝ) * (η * T / m)) := by rw [← Real.exp_nat_mul]
      _ = A ^ m * Real.exp (η * T) := by
        congr 2
        field_simp [hm_pos.ne']

/-- Every polynomial-growth function `‖u z‖ ≤ C * (1 + ∑ j, ‖z j‖) ^ m` (`0 ≤ C`) satisfies
`HasSubgaussianBound` (with rate `c = 1 / 4 < 1 / 2`). -/
theorem hasSubgaussianBound_of_polyGrowth {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {u : (Fin n → ℂ) → E}
    (hu : ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ z : Fin n → ℂ, ‖u z‖ ≤ C * (1 + ∑ j : Fin n, ‖z j‖) ^ m) :
    HasSubgaussianBound u := by
  obtain ⟨C, m, hC, hbound⟩ := hu
  obtain ⟨K, hK, hpow⟩ := pow_one_add_sum_norm_le_exp (n := n) m (η := 1 / 4) (by norm_num)
  refine ⟨C * K, 1 / 4, mul_nonneg hC hK, by norm_num, by norm_num, fun z ↦ ?_⟩
  calc
    ‖u z‖ ≤ C * (1 + ∑ j : Fin n, ‖z j‖) ^ m := hbound z
    _ ≤ C * (K * Real.exp ((1 / 4) * ∑ j : Fin n, ‖z j‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hpow z) hC
    _ = (C * K) * Real.exp ((1 / 4) * ∑ j : Fin n, ‖z j‖ ^ 2) := (mul_assoc _ _ _).symm

private lemma star_dotProduct_one_inv_mulVec_re {n : ℕ} (z : Fin n → ℂ) :
    (star (z - (0 : Fin n → ℂ)) ⬝ᵥ
      ((1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ (z - (0 : Fin n → ℂ)))).re =
      ∑ j : Fin n, ‖z j‖ ^ 2 := by
  have hinv : (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ = 1 := inv_one
  rw [sub_zero, hinv, Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]

private lemma integrable_exp_mul_sum_norm_sq {n : ℕ} {a : ℝ} (ha : a < 1) :
    Integrable (fun z : Fin n → ℂ ↦ Real.exp (a * ∑ j : Fin n, ‖z j‖ ^ 2))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rcases le_or_gt a 0 with ha0 | _
  · refine (integrable_const (1 : ℝ)).mono'
      (by fun_prop : Continuous fun z : Fin n → ℂ ↦
        Real.exp (a * ∑ j : Fin n, ‖z j‖ ^ 2)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg ha0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef := Matrix.PosDef.one
    have hb : 0 < 1 - a := sub_pos.2 ha
    let C' : Matrix (Fin n) (Fin n) ℂ := ((1 - a)⁻¹ : ℝ) • 1
    have hC' : C'.PosDef := Matrix.PosDef.one.smul (inv_pos.2 hb)
    rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 h1,
      integrable_withDensity_iff (TauCeti.Probability.measurable_properComplexGaussianPDF 0 1)
        (ae_of_all _ fun z ↦ (TauCeti.Probability.properComplexGaussianPDF_ne_top 0 1 z).lt_top)]
    have hpdf_int := (TauCeti.Probability.integrable_properComplexGaussianPDFReal
      (0 : Fin n → ℂ) C').const_mul (((1 - a)⁻¹) ^ n)
    refine hpdf_int.congr (ae_of_all _ fun z ↦ ?_)
    have hC'_inv : C'⁻¹ = ((1 - a : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      apply Matrix.inv_eq_left_inv
      change (((1 - a : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((((1 - a)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hb.ne', Complex.ofReal_one, one_smul]
    have hdot' : (star (z - (0 : Fin n → ℂ)) ⬝ᵥ (C'⁻¹ *ᵥ (z - (0 : Fin n → ℂ)))).re =
        (1 - a) * ∑ j : Fin n, ‖z j‖ ^ 2 := by
      rw [sub_zero, hC'_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul]
      simpa [sub_zero] using congrArg ((1 - a) * ·) (star_dotProduct_one_inv_mulVec_re z)
    have hdet' : C'.det.re = ((1 - a)⁻¹) ^ n := by
      change ((((1 - a)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det.re = _
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    change (((1 - a)⁻¹) ^ n * TauCeti.Probability.properComplexGaussianPDFReal 0 C' z) =
      Real.exp (a * ∑ j : Fin n, ‖z j‖ ^ 2) *
        (TauCeti.Probability.properComplexGaussianPDF 0 1 z).toReal
    rw [TauCeti.Probability.toReal_properComplexGaussianPDF,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z h1,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hC',
      star_dotProduct_one_inv_mulVec_re, hdot', hdet']
    simp only [Fintype.card_fin, Matrix.det_one, Complex.one_re, mul_one, div_eq_mul_inv]
    have hpow_ne : ((1 - a)⁻¹) ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hb.ne')
    have hpi_ne : Real.pi ^ n ≠ 0 := pow_ne_zero n Real.pi_pos.ne'
    have hexp : Real.exp (a * ∑ j : Fin n, ‖z j‖ ^ 2) * Real.exp (-∑ j : Fin n, ‖z j‖ ^ 2) =
        Real.exp (-((1 - a) * ∑ j : Fin n, ‖z j‖ ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      ((1 - a)⁻¹) ^ n * (Real.exp (-((1 - a) * ∑ j, ‖z j‖ ^ 2)) * (Real.pi ^ n * ((1 - a)⁻¹) ^ n)⁻¹)
        = Real.exp (-((1 - a) * ∑ j, ‖z j‖ ^ 2)) * (Real.pi ^ n)⁻¹ := by
          field_simp [hpow_ne, hpi_ne]
      _ = (Real.exp (a * ∑ j, ‖z j‖ ^ 2) * Real.exp (-∑ j, ‖z j‖ ^ 2)) * (Real.pi ^ n)⁻¹ := by
          rw [hexp]
      _ = Real.exp (a * ∑ j, ‖z j‖ ^ 2) * (Real.exp (-∑ j, ‖z j‖ ^ 2) * (Real.pi ^ n)⁻¹) :=
          mul_assoc _ _ _

/-- Any strongly measurable function satisfying `HasSubgaussianBound` belongs to `L²` of the
standard proper complex Gaussian measure on `Fin n → ℂ`. -/
theorem HasSubgaussianBound.memLp_two {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {u : (Fin n → ℂ) → E}
    (hm : AEStronglyMeasurable u
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)))
    (hu : HasSubgaussianBound u) :
    MemLp u 2
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  obtain ⟨C, c, hC, _, hc, hbound⟩ := hu
  let γ := TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)
  let M : (Fin n → ℂ) → ℝ := fun z ↦ C * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2)
  have hM_meas : AEStronglyMeasurable M γ := (by fun_prop : Continuous M).aestronglyMeasurable
  have hM_sq : Integrable (fun z ↦ ‖M z‖ ^ 2) γ := by
    have heq : (fun z ↦ ‖M z‖ ^ 2) =
        fun z ↦ C ^ 2 * Real.exp ((2 * c) * ∑ j : Fin n, ‖z j‖ ^ 2) := by
      funext z
      have hnn : 0 ≤ M z := mul_nonneg hC (Real.exp_nonneg _)
      rw [Real.norm_of_nonneg hnn, mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [heq]
    exact (integrable_exp_mul_sum_norm_sq (by linarith : 2 * c < 1)).const_mul (C ^ 2)
  have hM_lp : MemLp M 2 γ := (memLp_two_iff_integrable_sq_norm hM_meas).2 hM_sq
  exact hM_lp.mono' hm (ae_of_all _ hbound)

/-- Any strongly measurable function satisfying `HasSubgaussianBound` is integrable against the
standard proper complex Gaussian measure on `Fin n → ℂ`. -/
theorem HasSubgaussianBound.integrable {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {u : (Fin n → ℂ) → E}
    (hm : AEStronglyMeasurable u
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)))
    (hu : HasSubgaussianBound u) :
    Integrable u
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  (hu.memLp_two hm).integrable one_le_two

/-- Product integrability with polynomial weights for pairs of sub-Gaussian-bounded functions under
the standard proper complex Gaussian measure. -/
theorem HasSubgaussianBound.integrable_pow_mul_norm_mul {n : ℕ}
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {u : (Fin n → ℂ) → E₁} {v : (Fin n → ℂ) → E₂} (m : ℕ)
    (hmu : AEStronglyMeasurable u
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)))
    (hmv : AEStronglyMeasurable v
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)))
    (hu : HasSubgaussianBound u) (hv : HasSubgaussianBound v) :
    Integrable (fun z : Fin n → ℂ ↦ (1 + ∑ j : Fin n, ‖z j‖) ^ m * ‖u z‖ * ‖v z‖)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  obtain ⟨Cu, cu, hCu, _, hcu, hbu⟩ := hu
  obtain ⟨Cv, cv, hCv, _, hcv, hbv⟩ := hv
  let η : ℝ := (1 - (cu + cv)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨K, hK, hpow⟩ := pow_one_add_sum_norm_le_exp (n := n) m hη
  have hrate : η + cu + cv < 1 := by dsimp [η]; linarith
  have hdom : Integrable
      (fun z : Fin n → ℂ ↦
        (K * Cu * Cv) * Real.exp ((η + cu + cv) * ∑ j : Fin n, ‖z j‖ ^ 2))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    (integrable_exp_mul_sum_norm_sq hrate).const_mul _
  have hm_prod : AEStronglyMeasurable
      (fun z : Fin n → ℂ ↦ (1 + ∑ j : Fin n, ‖z j‖) ^ m * ‖u z‖ * ‖v z‖)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    have hcont : Continuous (fun z : Fin n → ℂ ↦ (1 + ∑ j : Fin n, ‖z j‖) ^ m) := by fun_prop
    exact (hcont.aestronglyMeasurable.mul hmu.norm).mul hmv.norm
  refine hdom.mono' hm_prod (ae_of_all _ fun z ↦ ?_)
  have hnn : 0 ≤ (1 + ∑ j : Fin n, ‖z j‖) ^ m * ‖u z‖ * ‖v z‖ := by positivity
  rw [Real.norm_of_nonneg hnn]
  calc
    (1 + ∑ j : Fin n, ‖z j‖) ^ m * ‖u z‖ * ‖v z‖
      ≤ (K * Real.exp (η * ∑ j, ‖z j‖ ^ 2)) *
          (Cu * Real.exp (cu * ∑ j, ‖z j‖ ^ 2)) *
          (Cv * Real.exp (cv * ∑ j, ‖z j‖ ^ 2)) := by
        refine mul_le_mul (mul_le_mul (hpow z) (hbu z) (norm_nonneg _)
          (mul_nonneg hK (Real.exp_nonneg _))) (hbv z) (norm_nonneg _) ?_
        positivity
    _ = (K * Cu * Cv) * Real.exp ((η + cu + cv) * ∑ j, ‖z j‖ ^ 2) := by
      have hexp : Real.exp (η * ∑ j, ‖z j‖ ^ 2) * Real.exp (cu * ∑ j, ‖z j‖ ^ 2) *
            Real.exp (cv * ∑ j, ‖z j‖ ^ 2) =
          Real.exp ((η + cu + cv) * ∑ j, ‖z j‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        (K * Real.exp (η * ∑ j, ‖z j‖ ^ 2)) * (Cu * Real.exp (cu * ∑ j, ‖z j‖ ^ 2)) *
            (Cv * Real.exp (cv * ∑ j, ‖z j‖ ^ 2))
          = (K * Cu * Cv) * (Real.exp (η * ∑ j, ‖z j‖ ^ 2) *
              Real.exp (cu * ∑ j, ‖z j‖ ^ 2) * Real.exp (cv * ∑ j, ‖z j‖ ^ 2)) := by ring
        _ = (K * Cu * Cv) * Real.exp ((η + cu + cv) * ∑ j, ‖z j‖ ^ 2) := by rw [hexp]

/-! ### Controlled growth for extended-real potentials and canonical witnesses -/

/-- An extended-real function `u : (Fin n → ℂ) → EReal` has **controlled growth at infinity** if
`u` satisfies a sub-Gaussian upper bound `u z ≤ C * Real.exp (c * ∑ j, ‖z j‖ ^ 2)` with `0 ≤ C`
and `0 ≤ c < 1 / 2`, and `u` is square-integrable with respect to the standard proper complex
Gaussian measure: `∫⁻ z, (u z).abs ^ 2 ∂γ < ⊤`. -/
def HasControlledGrowth {n : ℕ} (u : (Fin n → ℂ) → EReal) : Prop :=
  (∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ c < 1 / 2 ∧
    ∀ z : Fin n → ℂ, u z ≤ ((C * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) : ℝ) : EReal)) ∧
  ∫⁻ z, (u z).abs ^ 2
    ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ) < ⊤

/-- Explicit unfolding of `HasControlledGrowth`. -/
theorem hasControlledGrowth_def {n : ℕ} (u : (Fin n → ℂ) → EReal) :
    HasControlledGrowth u =
      ((∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ c < 1 / 2 ∧
        ∀ z : Fin n → ℂ, u z ≤ ((C * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) : ℝ) : EReal)) ∧
      ∫⁻ z, (u z).abs ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ) < ⊤) :=
  rfl

/-- Equivalence characterization of `HasControlledGrowth`. -/
@[simp, grind =]
theorem hasControlledGrowth_iff {n : ℕ} {u : (Fin n → ℂ) → EReal} :
    HasControlledGrowth u ↔
      (∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ c < 1 / 2 ∧
        ∀ z : Fin n → ℂ, u z ≤ ((C * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) : ℝ) : EReal)) ∧
      ∫⁻ z, (u z).abs ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ) < ⊤ :=
  Iff.rfl

private lemma ennreal_le_one_add_sq (x : ℝ≥0∞) : x ≤ 1 + x ^ 2 := by
  rcases le_total x 1 with hx | hx
  · exact hx.trans le_self_add
  · calc
      x = x * 1 := (mul_one x).symm
      _ ≤ x * x := mul_le_mul_of_nonneg_left hx zero_le
      _ = x ^ 2 := (sq x).symm
      _ ≤ 1 + x ^ 2 := le_add_self

/-- If `HasControlledGrowth u` holds, then `∫⁻ z, (u z).abs ∂γ < ⊤`. -/
theorem HasControlledGrowth.lintegral_abs_lt_top {n : ℕ} {u : (Fin n → ℂ) → EReal}
    (hu : HasControlledGrowth u) :
    ∫⁻ z, (u z).abs
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ) < ⊤ := by
  let γ := TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)
  calc
    (∫⁻ z, (u z).abs ∂γ) ≤ ∫⁻ z, (1 + (u z).abs ^ 2) ∂γ :=
      lintegral_mono fun z ↦ ennreal_le_one_add_sq (u z).abs
    _ = (∫⁻ _, (1 : ℝ≥0∞) ∂γ) + ∫⁻ z, (u z).abs ^ 2 ∂γ :=
      lintegral_add_left measurable_const _
    _ = 1 + ∫⁻ z, (u z).abs ^ 2 ∂γ := by simp [γ]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hu.2⟩

/-- Every global plurisubharmonic function `u : (Fin n → ℂ) → EReal` is Borel measurable. -/
theorem measurable_of_isPlurisubharmonicOn_univ {n : ℕ} {u : (Fin n → ℂ) → EReal}
    (hu : Complex.IsPlurisubharmonicOn u Set.univ) :
    Measurable u :=
  (upperSemicontinuousOn_univ_iff.1 hu.upperSemicontinuousOn).measurable

/-- If `u` is plurisubharmonic on `Set.univ` and satisfies `HasControlledGrowth`, then its polar
locus `{z | u z = ⊥}` has zero standard complex Gaussian measure. -/
theorem HasControlledGrowth.measure_polarLocus_eq_zero {n : ℕ} {u : (Fin n → ℂ) → EReal}
    (hu_psh : Complex.IsPlurisubharmonicOn u Set.univ) (hu : HasControlledGrowth u) :
    TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)
      (EReal.polarLocus u) = 0 :=
  MeasureTheory.measure_polarLocus_eq_zero_of_measurable
    (measurable_of_isPlurisubharmonicOn_univ hu_psh) hu.lintegral_abs_lt_top

/-- If `u` is plurisubharmonic on `Set.univ` and satisfies `HasControlledGrowth`, then `u z ≠ ⊥`
almost everywhere under the standard proper complex Gaussian measure. -/
theorem HasControlledGrowth.ae_ne_bot {n : ℕ} {u : (Fin n → ℂ) → EReal}
    (hu_psh : Complex.IsPlurisubharmonicOn u Set.univ) (hu : HasControlledGrowth u) :
    ∀ᵐ z ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ),
      u z ≠ ⊥ := by
  rw [ae_iff]
  simpa [EReal.polarLocus_def] using hu.measure_polarLocus_eq_zero hu_psh

private lemma enorm_toReal_le_abs (x : EReal) : ‖x.toReal‖ₑ ≤ x.abs := by
  induction x with
  | bot => simp
  | coe r => simp [Real.eNorm_eq_ofReal_abs, EReal.abs_def]
  | top => simp

/-- If `u` is plurisubharmonic on `Set.univ` and satisfies `HasControlledGrowth`, then
`z ↦ (u z).toReal` belongs to `L²` of the standard proper complex Gaussian measure. -/
theorem HasControlledGrowth.memLp_two_toReal {n : ℕ} {u : (Fin n → ℂ) → EReal}
    (hu_psh : Complex.IsPlurisubharmonicOn u Set.univ) (hu : HasControlledGrowth u) :
    MemLp (fun z ↦ (u z).toReal) 2
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  let γ := TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)
  have hm : AEStronglyMeasurable (fun z ↦ (u z).toReal) γ :=
    (measurable_of_isPlurisubharmonicOn_univ hu_psh).ereal_toReal.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine (lintegral_mono fun z ↦ ?_).trans_lt hu.2
  exact pow_le_pow_left₀ zero_le (enorm_toReal_le_abs (u z)) 2

/-- If `u` is plurisubharmonic on `Set.univ` and satisfies `HasControlledGrowth`, then
`z ↦ (u z).toReal` is integrable against the standard proper complex Gaussian measure. -/
theorem HasControlledGrowth.integrable_toReal {n : ℕ} {u : (Fin n → ℂ) → EReal}
    (hu_psh : Complex.IsPlurisubharmonicOn u Set.univ) (hu : HasControlledGrowth u) :
    Integrable (fun z ↦ (u z).toReal)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  (hu.memLp_two_toReal hu_psh).integrable one_le_two

/-- Every real-valued strongly measurable function satisfying `HasSubgaussianBound` satisfies
`HasControlledGrowth` when coerced to `EReal`. -/
theorem hasControlledGrowth_coe_of_hasSubgaussianBound {n : ℕ} {f : (Fin n → ℂ) → ℝ}
    (hm : AEStronglyMeasurable f
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)))
    (hf : HasSubgaussianBound f) :
    HasControlledGrowth (fun z ↦ (f z : EReal)) := by
  have hlp := hf.memLp_two hm
  obtain ⟨C, c, hC, hc0, hc, hbound⟩ := hf
  refine ⟨⟨C, c, hC, hc0, hc,
      fun z ↦ EReal.coe_le_coe_iff.2 ((le_abs_self (f z)).trans (hbound z))⟩, ?_⟩
  have hlt := hlp.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm] at hlt
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hlt
  refine (lintegral_congr fun z ↦ ?_).trans_lt hlt
  simp [Real.eNorm_eq_ofReal_abs, EReal.abs_def]

/-- Every real-valued strongly measurable function of polynomial growth satisfies
`HasControlledGrowth` when coerced to `EReal`. -/
theorem hasControlledGrowth_coe_of_polyGrowth {n : ℕ} {f : (Fin n → ℂ) → ℝ}
    (hm : AEStronglyMeasurable f
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)))
    (hf : ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ z : Fin n → ℂ, |f z| ≤ C * (1 + ∑ j : Fin n, ‖z j‖) ^ m) :
    HasControlledGrowth (fun z ↦ (f z : EReal)) :=
  hasControlledGrowth_coe_of_hasSubgaussianBound hm (hasSubgaussianBound_of_polyGrowth hf)

/-- Every finite real constant function `z ↦ (r : EReal)` satisfies `HasControlledGrowth`. -/
theorem hasControlledGrowth_coe_const {n : ℕ} (r : ℝ) :
    HasControlledGrowth (fun _ : Fin n → ℂ ↦ (r : EReal)) :=
  hasControlledGrowth_coe_of_hasSubgaussianBound aestronglyMeasurable_const
    (hasSubgaussianBound_const r)

/-- **Singular logarithmic coordinate potential `z ↦ log ‖z j‖`.** For every coordinate `j : Fin n`,
the extended-real function `z ↦ ENNReal.log (ENNReal.ofReal ‖z j‖)` (which takes the value `⊥` on
the complex hyperplane `{z | z j = 0}`) is globally plurisubharmonic, circular-symmetric, and
satisfies `HasControlledGrowth`. -/
theorem isPlurisubharmonicOn_and_hasControlledGrowth_log_norm_coord {n : ℕ} (j : Fin n) :
    Complex.IsPlurisubharmonicOn
        (fun z : Fin n → ℂ ↦ ENNReal.log (ENNReal.ofReal ‖z j‖)) Set.univ ∧
      (∀ θ : ℝ, ∀ z : Fin n → ℂ,
        ENNReal.log (ENNReal.ofReal ‖(Complex.exp (θ * Complex.I) • z) j‖) =
          ENNReal.log (ENNReal.ofReal ‖z j‖)) ∧
      ENNReal.log (ENNReal.ofReal ‖(0 : Fin n → ℂ) j‖) = ⊥ ∧
      HasControlledGrowth (fun z : Fin n → ℂ ↦ ENNReal.log (ENNReal.ofReal ‖z j‖)) := by
  have hproj : DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ z j) Set.univ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).differentiable.differentiableOn
  have hpsh : Complex.IsPlurisubharmonicOn
      (fun z : Fin n → ℂ ↦ ENNReal.log (ENNReal.ofReal ‖z j‖)) Set.univ :=
    Complex.isPlurisubharmonicOn_log_ofReal_norm isOpen_univ hproj
  have hcirc : ∀ θ : ℝ, ∀ z : Fin n → ℂ,
      ENNReal.log (ENNReal.ofReal ‖(Complex.exp (θ * Complex.I) • z) j‖) =
        ENNReal.log (ENNReal.ofReal ‖z j‖) := fun θ z ↦ by
    have hnorm : ‖Complex.exp (θ * Complex.I)‖ = 1 := by simp [mul_comm]
    simp [Pi.smul_apply, hnorm]
  refine ⟨hpsh, hcirc, by simp, ⟨⟨1, 1 / 4, zero_le_one, by norm_num, by norm_num, fun z ↦ ?_⟩, ?_⟩⟩
  · dsimp only
    rcases eq_or_ne (z j) 0 with hzj | hzj
    · simp [hzj]
    · have hpos : 0 < ‖z j‖ := norm_pos_iff.2 hzj
      rw [ENNReal.log_ofReal_of_pos hpos, one_mul, EReal.coe_le_coe_iff]
      have hlog : Real.log ‖z j‖ ≤ (1 / 4) * ‖z j‖ ^ 2 := by
        have h1 := Real.log_le_sub_one_of_pos hpos
        nlinarith [sq_nonneg (‖z j‖ / 2 - 1)]
      have hle_sum : ‖z j‖ ^ 2 ≤ ∑ k : Fin n, ‖z k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin n ↦ ‖z k‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hexp := Real.add_one_le_exp ((1 / 4) * ∑ k : Fin n, ‖z k‖ ^ 2)
      linarith
  · let γ := TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)
    have hmap : γ.map (fun z : Fin n → ℂ ↦ ‖z j‖ ^ 2) = expMeasure 1 := by
      have hm := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin n → ℂ) Matrix.PosSemidef.one j
      simpa [γ] using hm
    have hlog_lp : MemLp Real.log 2 (expMeasure 1) :=
      TauCeti.Probability.memLp_log_expMeasure one_pos 2
    have hmeas_sq : Measurable (fun z : Fin n → ℂ ↦ ‖z j‖ ^ 2) := by fun_prop
    have hae_pos : ∀ᵐ z ∂γ, 0 < ‖z j‖ ^ 2 := by
      have hae_exp : ∀ᵐ x ∂expMeasure 1, 0 < x := TauCeti.Probability.ae_pos_expMeasure 1
      rw [← hmap, ae_map_iff hmeas_sq.aemeasurable measurableSet_Ioi] at hae_exp
      exact hae_exp
    have hcomp_lp : MemLp (fun z : Fin n → ℂ ↦ (2⁻¹ : ℝ) * Real.log (‖z j‖ ^ 2)) 2 γ := by
      rw [← hmap] at hlog_lp
      exact ((memLp_map_measure_iff hlog_lp.aestronglyMeasurable
        hmeas_sq.aemeasurable).1 hlog_lp).const_mul (2⁻¹ : ℝ)
    have hlt := hcomp_lp.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hcomp_lp.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hlt
    have hae_eq : (fun z : Fin n → ℂ ↦ (ENNReal.log (ENNReal.ofReal ‖z j‖)).abs ^ 2) =ᵐ[γ]
        fun z : Fin n → ℂ ↦ ‖(2⁻¹ : ℝ) * Real.log (‖z j‖ ^ 2)‖ₑ ^ 2 := by
      filter_upwards [hae_pos] with z hz
      have hzj_pos : 0 < ‖z j‖ := by
        by_contra! hle
        have h0 : ‖z j‖ = 0 := le_antisymm hle (norm_nonneg _)
        simp [h0] at hz
      rw [ENNReal.log_ofReal_of_pos hzj_pos, Real.log_pow, Nat.cast_ofNat]
      have hhalf : (2⁻¹ : ℝ) * (2 * Real.log ‖z j‖) = Real.log ‖z j‖ := by ring
      rw [hhalf, Real.eNorm_eq_ofReal_abs, EReal.abs_def]
    exact (lintegral_congr_ae hae_eq).trans_lt hlt

/-- **Sharpness of the `c < 1 / 2` growth threshold.** In positive complex dimension `[NeZero n]`,
the smooth circular-symmetric plurisubharmonic function
`z ↦ (Real.exp ((1 / 2) * ∑ j, ‖z j‖ ^ 2) : EReal)` fails `HasControlledGrowth`. -/
theorem not_hasControlledGrowth_exp_half_sum_norm_sq {n : ℕ} [NeZero n] :
    ¬ HasControlledGrowth
      (fun z : Fin n → ℂ ↦ ((Real.exp ((1 / 2) * ∑ j : Fin n, ‖z j‖ ^ 2) : ℝ) : EReal)) := by
  intro h
  have hsq := h.2
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef := Matrix.PosDef.one
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 h1,
    lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_properComplexGaussianPDF 0 1)
      (by fun_prop)] at hsq
  have hcongr : ∀ z : Fin n → ℂ,
      (TauCeti.Probability.properComplexGaussianPDF 0 (1 : Matrix (Fin n) (Fin n) ℂ) *
        fun w : Fin n → ℂ ↦
          (((Real.exp ((1 / 2) * ∑ j : Fin n, ‖w j‖ ^ 2) : ℝ) : EReal).abs ^ 2)) z =
      ENNReal.ofReal ((Real.pi ^ n)⁻¹) := fun z ↦ by
    rw [Pi.mul_apply]
    have hpdf : TauCeti.Probability.properComplexGaussianPDF 0 (1 : Matrix (Fin n) (Fin n) ℂ) z =
        ENNReal.ofReal
          (TauCeti.Probability.properComplexGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℂ) z) :=
      congrFun (TauCeti.Probability.properComplexGaussianPDF_eq_ofReal 0 1) z
    rw [hpdf, TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z h1,
      star_dotProduct_one_inv_mulVec_re,
      EReal.abs_def, abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    simp only [Fintype.card_fin, Matrix.det_one, Complex.one_re, mul_one, div_eq_mul_inv,
      Nat.cast_ofNat]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_comm (Real.exp _) ((Real.pi ^ n)⁻¹), mul_assoc, ← Real.exp_add]
    have hzero : -(∑ j : Fin n, ‖z j‖ ^ 2) + 2 * (1 * 2⁻¹ * ∑ j : Fin n, ‖z j‖ ^ 2) = 0 := by
      ring
    rw [hzero, Real.exp_zero, mul_one]
  have hsq' : (∫⁻ _ : Fin n → ℂ, ENNReal.ofReal ((Real.pi ^ n)⁻¹)) < ⊤ :=
    (lintegral_congr hcongr).symm.trans_lt hsq
  rw [lintegral_const] at hsq'
  have hc_ne : ENNReal.ofReal ((Real.pi ^ n)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos Real.pi_pos n))).ne'
  have hvol_top : (volume : Measure (Fin n → ℂ)) Set.univ = ⊤ := by
    have : Nontrivial (Fin n → ℂ) := by
      have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
      infer_instance
    exact measure_univ_of_isAddLeftInvariant volume
  rw [hvol_top, ENNReal.mul_top hc_ne] at hsq'
  exact lt_irrefl ⊤ hsq'

/-! ### Lower truncation `pshCutoff` of extended-real plurisubharmonic functions -/

/-- Real-valued lower truncation `pshCutoff u M z = (max (u z) (-M : EReal)).toReal` of an
extended-real potential `u : (Fin n → ℂ) → EReal` at floor `-M`. -/
def pshCutoff {n : ℕ} (u : (Fin n → ℂ) → EReal) (M : ℝ) (z : Fin n → ℂ) : ℝ :=
  (max (u z) ((-M : ℝ) : EReal)).toReal

/-- Explicit unfolding of `pshCutoff`. -/
theorem pshCutoff_def {n : ℕ} (u : (Fin n → ℂ) → EReal) (M : ℝ) :
    pshCutoff u M = fun z ↦ (max (u z) ((-M : ℝ) : EReal)).toReal :=
  rfl

/-- Pointwise evaluation of `pshCutoff`. -/
@[simp, grind =]
theorem pshCutoff_apply {n : ℕ} (u : (Fin n → ℂ) → EReal) (M : ℝ) (z : Fin n → ℂ) :
    pshCutoff u M z = (max (u z) ((-M : ℝ) : EReal)).toReal :=
  rfl

/-- Coercing `pshCutoff u M z` back to `EReal` recovers `max (u z) (-M : EReal)` whenever
`u z < ⊤`. -/
theorem coe_pshCutoff {n : ℕ} {u : (Fin n → ℂ) → EReal} (M : ℝ) {z : Fin n → ℂ}
    (hz : u z < ⊤) :
    (pshCutoff u M z : EReal) = max (u z) ((-M : ℝ) : EReal) :=
  EReal.coe_toReal (max_lt hz (EReal.coe_lt_top (-M))).ne
    (EReal.potentialCutoff_ne_bot u M z)

/-- `pshCutoff u M` is bounded below by `-M` at every point `z` with `u z < ⊤`. -/
theorem neg_le_pshCutoff {n : ℕ} {u : (Fin n → ℂ) → EReal} (M : ℝ) {z : Fin n → ℂ}
    (hz : u z < ⊤) :
    -M ≤ pshCutoff u M z := by
  rw [← EReal.coe_le_coe_iff, coe_pshCutoff M hz]
  exact le_max_right _ _

/-- If `u z ≤ (B : EReal)` and `-M ≤ B`, then `pshCutoff u M z ≤ B`. -/
theorem pshCutoff_le_of_le {n : ℕ} {u : (Fin n → ℂ) → EReal} {M B : ℝ} {z : Fin n → ℂ}
    (huB : u z ≤ (B : EReal)) (hMB : -M ≤ B) :
    pshCutoff u M z ≤ B := by
  have hz : u z < ⊤ := huB.trans_lt (EReal.coe_lt_top B)
  rw [← EReal.coe_le_coe_iff, coe_pshCutoff M hz]
  exact max_le huB (EReal.coe_le_coe_iff.2 hMB)

/-- Lower truncation preserves global plurisubharmonicity on `Fin n → ℂ`. -/
theorem isPlurisubharmonicOn_pshCutoff {n : ℕ} {u : (Fin n → ℂ) → EReal}
    (hu : Complex.IsPlurisubharmonicOn u Set.univ) (M : ℝ) :
    Complex.IsPlurisubharmonicOn (fun z ↦ (pshCutoff u M z : EReal)) Set.univ := by
  refine (hu.max (Complex.isPlurisubharmonicOn_coe_const (-M) Set.univ)).congr fun z _ ↦ ?_
  exact (coe_pshCutoff M (hu.lt_top (mem_univ z))).symm

/-- Lower truncation preserves circular symmetry. -/
theorem pshCutoff_circular {n : ℕ} {u : (Fin n → ℂ) → EReal} (M : ℝ)
    (hcirc : ∀ θ ∈ Icc (-Real.pi) Real.pi, ∀ z : Fin n → ℂ,
      u (Complex.exp (θ * Complex.I) • z) = u z) :
    ∀ θ ∈ Icc (-Real.pi) Real.pi, ∀ z : Fin n → ℂ,
      pshCutoff u M (Complex.exp (θ * Complex.I) • z) = pshCutoff u M z :=
  fun θ hθ z ↦ by simp [pshCutoff, hcirc θ hθ z]

/-- Pointwise domination `|pshCutoff u M z| ≤ |(u z).toReal|` at every finite point (`u z ≠ ⊥`,
`u z < ⊤`) for `0 ≤ M`. -/
theorem abs_pshCutoff_le_abs_toReal {n : ℕ} {u : (Fin n → ℂ) → EReal} {M : ℝ} (hM : 0 ≤ M)
    {z : Fin n → ℂ} (hbot : u z ≠ ⊥) (htop : u z < ⊤) :
    |pshCutoff u M z| ≤ |(u z).toReal| := by
  lift u z to ℝ using ⟨htop.ne, hbot⟩ with r hr_eq
  have hmax : pshCutoff u M z = max r (-M) := by
    rw [pshCutoff_apply, ← hr_eq]
    rcases le_total ((-M : ℝ)) r with hr | hr
    · rw [max_eq_left (EReal.coe_le_coe_iff.2 hr), max_eq_left hr, EReal.toReal_coe]
    · rw [max_eq_right (EReal.coe_le_coe_iff.2 hr), max_eq_right hr, EReal.toReal_coe]
  rw [hmax, EReal.toReal_coe]
  rcases le_or_gt (-M) r with hr | hr
  · rw [max_eq_left hr]
  · rw [max_eq_right hr.le, abs_of_nonpos (by linarith), neg_neg,
      abs_of_neg (by linarith)]
    linarith

/-- Pointwise convergence `pshCutoff u k z → (u z).toReal` as `k → ∞` at every finite point
(`u z ≠ ⊥`, `u z < ⊤`). -/
theorem tendsto_pshCutoff_atTop {n : ℕ} {u : (Fin n → ℂ) → EReal} {z : Fin n → ℂ}
    (hbot : u z ≠ ⊥) (htop : u z < ⊤) :
    Tendsto (fun k : ℕ ↦ pshCutoff u (k : ℝ) z) atTop (𝓝 (u z).toReal) := by
  lift u z to ℝ using ⟨htop.ne, hbot⟩ with r hr_eq
  rw [EReal.toReal_coe]
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (-r)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hkr : -(k : ℝ) ≤ r := by
    have : (-r : ℝ) ≤ (k : ℝ) := hN.trans (Nat.cast_le.2 hk)
    linarith
  rw [pshCutoff_apply, ← hr_eq, max_eq_left (EReal.coe_le_coe_iff.2 hkr), EReal.toReal_coe]

/-- If `u` is globally plurisubharmonic and satisfies `HasControlledGrowth`, then for every
`0 ≤ M`, `pshCutoff u M` satisfies `HasSubgaussianBound`. -/
theorem hasSubgaussianBound_pshCutoff {n : ℕ} {u : (Fin n → ℂ) → EReal}
    (hu_psh : Complex.IsPlurisubharmonicOn u Set.univ) (hu : HasControlledGrowth u)
    {M : ℝ} (hM : 0 ≤ M) :
    HasSubgaussianBound (pshCutoff u M) := by
  obtain ⟨⟨C, c, hC, hc0, hc, hub⟩, _⟩ := hu
  refine ⟨max C M, c, le_trans hC (le_max_left _ _), hc0, hc, fun z ↦ ?_⟩
  have hexp1 : 1 ≤ Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) :=
    Real.one_le_exp (mul_nonneg hc0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hlow : -(max C M * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2)) ≤ pshCutoff u M z := by
    have hM_le : M ≤ max C M * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) :=
      (le_max_right C M).trans (le_mul_of_one_le_right (le_trans hM (le_max_right C M)) hexp1)
    linarith [neg_le_pshCutoff M (hu_psh.lt_top (mem_univ z))]
  have hhigh : pshCutoff u M z ≤ max C M * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) := by
    have hC_le : C * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) ≤
        max C M * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left C M) (Real.exp_nonneg _)
    have hMB : -M ≤ max C M * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) := by
      have : 0 ≤ max C M * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) :=
        mul_nonneg (le_trans hC (le_max_left C M)) (Real.exp_nonneg _)
      linarith
    exact pshCutoff_le_of_le ((hub z).trans (EReal.coe_le_coe_iff.2 hC_le)) hMB
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hlow, hhigh⟩

end Papers.arxiv_2304_12970

end
