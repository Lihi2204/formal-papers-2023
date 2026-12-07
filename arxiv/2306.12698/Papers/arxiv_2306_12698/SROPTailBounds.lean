module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Leblanc, Mathias Hofer, Siddharth
   Sivankutty, Hervé Rigneault, Laurent Jacques, "Interferometric lensless imaging: rank-one
   projections of image frequencies with speckle illuminations", arXiv:2306.12698 (v3),
   https://arxiv.org/abs/2306.12698v3, DOI: https://doi.org/10.1109/TCI.2024.3359178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12698.SROPConcentrationAndRIP
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# SROP $\ell_1$-Expectation Bounds, Tail Concentration, and SLM Sketching Witness

This module establishes the expected $\ell_1$-norm bounds and sub-exponential tail concentration
inequalities for raw and empirically centered symmetric rank-one projection (SROP) operators under
standard Lean axioms, together with the concrete 4-phase spatial light modulator (SLM) unit-modulus
sketching model:

1. **Sub-gamma to $\psi_1$, fourth-moment, and sub-exponential MGF bridges**:
   `psi1ENorm_le_of_hasTwoSidedSubGammaMGF` bounding the Orlicz $\psi_1$ quasi-norm of a two-sided
   sub-gamma variable with parameters $(S^2, S)$ by $8 S$, fourth-moment control, and bridges to
   `TauCeti.Probability.HasSubexponentialMGF` for both centered variables and centered absolute
   values $|Z| - \mathbb{E}|Z|$.
2. **Expected SROP $\ell_1$-norm control**:
   explicit lower-bound constant `cAlpha` and $\psi_1$ scale constant `psi1SropConst`, homogeneous
   $\psi_1$ bound `psi1ENorm_sropOp_le`, upper and lower absolute first-moment bounds
   `integral_abs_sropOp_le_frobNorm` and `cAlpha_mul_frobNorm_le_integral_abs_sropOp`, and
   expected $\ell_1$-norm bounds `sropOp_vecL1Norm_in_expectation` and
   `inv_mul_integral_vecL1Norm_sropOp_eq`.
3. **Concentration of SROP and centered SROP in the $\ell_1$-norm**:
   `sropConcConst` and `measureReal_sropOp_l1_notMem_lt` for hollow Hermitian matrices, the
   deterministic centering perturbation bound `abs_centeredSropOp_vecL1Norm_sub_le` (and
   `abs_centeredSropOp_vecL1Norm_sub_le_norm`), and `centeredSropConcConst`,
   `measureReal_centeredSropOp_l1_notMem_lt`, and `measureReal_centeredSropOp_l1_notMem_lt_one`
   for arbitrary Hermitian matrices under unit-modulus sketching.
4. **4-phase SLM sketching witness and homogeneous $\psi_1$ scaling check**:
   `slmSampleSpace`, `slmCoordMeasure`, `slmMeasure`, `slmPhaseVal`, `slmSketch`,
   `isUnitModulusSketchDist_slmSketch`, and `exists_psi1ENorm_sropOp_gt_kappa_sq`.

## Main declarations

- `Papers.arxiv_2306_12698.psi1ENorm_le_of_hasTwoSidedSubGammaMGF`.
- `Papers.arxiv_2306_12698.cAlpha`, `Papers.arxiv_2306_12698.cAlpha_pos`,
  `Papers.arxiv_2306_12698.cAlpha_lt_one`, `Papers.arxiv_2306_12698.psi1SropConst`,
  `Papers.arxiv_2306_12698.psi1ENorm_sropOp_le`,
  `Papers.arxiv_2306_12698.integral_abs_sropOp_le_frobNorm`,
  `Papers.arxiv_2306_12698.cAlpha_mul_frobNorm_le_integral_abs_sropOp`,
  `Papers.arxiv_2306_12698.sropOp_vecL1Norm_in_expectation`,
  `Papers.arxiv_2306_12698.inv_mul_integral_vecL1Norm_sropOp_eq`.
- `Papers.arxiv_2306_12698.sropConcConst`,
  `Papers.arxiv_2306_12698.measureReal_sropOp_l1_notMem_lt`,
  `Papers.arxiv_2306_12698.abs_centeredSropOp_vecL1Norm_sub_le`,
  `Papers.arxiv_2306_12698.abs_centeredSropOp_vecL1Norm_sub_le_norm`,
  `Papers.arxiv_2306_12698.centeredSropConcConst`,
  `Papers.arxiv_2306_12698.measureReal_centeredSropOp_l1_notMem_lt`,
  `Papers.arxiv_2306_12698.measureReal_centeredSropOp_l1_notMem_lt_one`.
- `Papers.arxiv_2306_12698.slmSampleSpace`, `Papers.arxiv_2306_12698.slmCoordMeasure`,
  `Papers.arxiv_2306_12698.slmMeasure`, `Papers.arxiv_2306_12698.slmPhaseVal`,
  `Papers.arxiv_2306_12698.slmSketch`,
  `Papers.arxiv_2306_12698.isUnitModulusSketchDist_slmSketch`,
  `Papers.arxiv_2306_12698.exists_psi1ENorm_sropOp_gt_kappa_sq`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2306.12698v3`):
- Section V-A (`paper.tex:815-825`): discrete-phase SLM sketching model.
- Appendix C:
  - Lemma 5 (`paper.tex:1049-1059`).
  - Lemma 6 (`paper.tex:1062-1077`).
  - Lemma 7 (`paper.tex:1082-1099`).

## Formalization Notes

- At `paper.tex:1051` (Lemma 5, `arXiv:2306.12698v3`), the prose statement
  writes $\|\xi\|_{\psi_1} \le \kappa^2$ for $\xi = \boldsymbol{\alpha}^* \boldsymbol{I}
  \boldsymbol{\alpha}$ without the homogeneous matrix factor $\|\boldsymbol{I}\|_F$ (which the
  subsequent proof of Lemma 6 at `paper.tex:1070` restores via
  normalization $\|\boldsymbol{I}\|_F = 1$). Without $\|\boldsymbol{I}\|_F$, scaling a nonzero
  hollow Hermitian matrix makes $\|\xi\|_{\psi_1}$ arbitrarily large while $\kappa = 1$ stays fixed
  (`exists_psi1ENorm_sropOp_gt_kappa_sq`); the homogeneous bound is proved in
  `psi1ENorm_sropOp_le`.
-/

public section

namespace Papers.arxiv_2306_12698

open PaperLib MeasureTheory ProbabilityTheory Complex Matrix Filter Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Sub-Gamma to $\psi_1$, Fourth-Moment, and Sub-Exponential MGF Bridges -/

section SubGammaBridges

private lemma exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have h := Real.exp_le_one_add_add_sq_div_of_le (x := 1 / 4) (c := 1 / 4)
    le_rfl (by norm_num) (by norm_num)
  linarith

private lemma exp_four_le_eighty_one : Real.exp 4 ≤ 81 := by
  have h1 : Real.exp 1 ≤ 3 := by
    have h := Real.exp_le_one_add_add_sq_div_of_le (x := 1) (c := 1)
      le_rfl zero_le_one (by norm_num)
    linarith
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  exact (pow_le_pow_left₀ (Real.exp_nonneg 1) h1 4).trans (by norm_num)

private lemma integral_exp_abs_div_two_mul_le_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {S : ℝ≥0}
    (hZ : HasTwoSidedSubGammaMGF Z (S ^ 2) S P) (hS : 0 < S) :
    Integrable (fun ω ↦ Real.exp (|Z ω| / (2 * (S : ℝ)))) P ∧
      ∫ ω, Real.exp (|Z ω| / (2 * (S : ℝ))) ∂P ≤ 4 := by
  have hS_pos : (0 : ℝ) < S := hS
  let θ : ℝ := (2 * (S : ℝ))⁻¹
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hSθ : (S : ℝ) * |θ| < 1 := by
    rw [abs_of_pos hθ_pos]; dsimp [θ]; field_simp; norm_num
  have hSθ_neg : (S : ℝ) * |-θ| < 1 := by rwa [abs_neg]
  have hint_pos : Integrable (fun ω ↦ Real.exp (θ * Z ω)) P := hZ.integrable_exp_mul hSθ
  have hint_neg : Integrable (fun ω ↦ Real.exp ((-θ) * Z ω)) P := hZ.integrable_exp_mul hSθ_neg
  have hexp_eq : ((S ^ 2 : ℝ≥0) : ℝ) * θ ^ 2 / (2 * (1 - (S : ℝ) * |θ|)) = 1 / 4 := by
    rw [abs_of_pos hθ_pos]; dsimp [θ]; field_simp; ring
  have hmgf_pos : mgf Z P θ ≤ 2 :=
    (hZ.mgf_le hSθ).trans ((le_of_eq (congrArg Real.exp hexp_eq)).trans exp_quarter_le_two)
  have hmgf_neg : mgf Z P (-θ) ≤ 2 := by
    refine (hZ.mgf_le hSθ_neg).trans ?_
    rw [neg_sq, abs_neg, hexp_eq]
    exact exp_quarter_le_two
  have hpt (ω : Ω) :
      Real.exp (|Z ω| / (2 * (S : ℝ))) ≤ Real.exp (θ * Z ω) + Real.exp ((-θ) * Z ω) := by
    have hdiv : |Z ω| / (2 * (S : ℝ)) = θ * |Z ω| := by dsimp [θ]; ring
    rw [hdiv]
    rcases le_total 0 (Z ω) with hZω | hZω
    · rw [abs_of_nonneg hZω]; linarith [Real.exp_pos ((-θ) * Z ω)]
    · rw [abs_of_nonpos hZω, show θ * -Z ω = (-θ) * Z ω by ring]
      linarith [Real.exp_pos (θ * Z ω)]
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (|Z ω| / (2 * (S : ℝ)))) P :=
    (((hZ.right.aemeasurable.norm).div_const (2 * (S : ℝ))).exp).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ Real.exp (|Z ω| / (2 * (S : ℝ)))) P :=
    (hint_pos.add hint_neg).mono' hmeas
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, Real.exp (|Z ω| / (2 * (S : ℝ))) ∂P
      ≤ ∫ ω, (Real.exp (θ * Z ω) + Real.exp ((-θ) * Z ω)) ∂P :=
        integral_mono hint (hint_pos.add hint_neg) hpt
    _ = mgf Z P θ + mgf Z P (-θ) := integral_add hint_pos hint_neg
    _ ≤ 4 := by linarith

private lemma ae_eq_zero_of_hasTwoSidedSubGammaMGF_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : HasTwoSidedSubGammaMGF Z 0 0 P) : Z =ᵐ[P] 0 := by
  have h1 : Integrable (fun ω ↦ Real.exp (1 * Z ω)) P := hZ.integrable_exp_mul (by simp)
  have h2 : Integrable (fun ω ↦ Real.exp ((-1) * Z ω)) P := hZ.integrable_exp_mul (by simp)
  have hm1 : mgf Z P 1 ≤ 1 := by simpa using hZ.mgf_le (t := 1) (by simp)
  have hm2 : mgf Z P (-1) ≤ 1 := by simpa using hZ.mgf_le (t := -1) (by simp)
  let g : Ω → ℝ := fun ω ↦ (Real.exp (Z ω / 2) - Real.exp (-(Z ω / 2))) ^ 2
  have hg_eq (ω : Ω) : g ω = Real.exp (1 * Z ω) + Real.exp ((-1) * Z ω) - 2 := by
    dsimp [g]
    have ha : Real.exp (Z ω / 2) ^ 2 = Real.exp (1 * Z ω) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hb : Real.exp (-(Z ω / 2)) ^ 2 = Real.exp ((-1) * Z ω) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hab : Real.exp (Z ω / 2) * Real.exp (-(Z ω / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hg_int : Integrable g P := by
    rw [funext hg_eq]; exact (h1.fun_add h2).sub (integrable_const 2)
  have hg_nonneg : 0 ≤ᵐ[P] g := Filter.Eventually.of_forall fun ω ↦ sq_nonneg _
  have hg_le_zero : ∫ ω, g ω ∂P ≤ 0 := by
    have hint_eq : ∫ ω, g ω ∂P = mgf Z P 1 + mgf Z P (-1) - 2 := by
      simp_rw [hg_eq]
      rw [integral_sub (h1.fun_add h2) (integrable_const 2), integral_add h1 h2, integral_const]
      simp [mgf]
    linarith
  have hg_zero : ∫ ω, g ω ∂P = 0 :=
    le_antisymm hg_le_zero (integral_nonneg_of_ae hg_nonneg)
  have h_ae := (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_zero
  refine h_ae.mono fun ω hω ↦ ?_
  simp only [Pi.zero_apply] at hω ⊢
  have hsub : Real.exp (Z ω / 2) - Real.exp (-(Z ω / 2)) = 0 := sq_eq_zero_iff.mp hω
  have hinj := Real.exp_injective (sub_eq_zero.mp hsub)
  linarith

/-- Any real random variable with a two-sided sub-gamma MGF of variance factor $S^2$ and scale $S$
on a probability space has $\psi_1$ quasi-norm at most $8 S$. -/
theorem psi1ENorm_le_of_hasTwoSidedSubGammaMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {S : ℝ≥0}
    (hZ : HasTwoSidedSubGammaMGF Z (S ^ 2) S P) :
    psi1ENorm Z P ≤ ENNReal.ofReal (8 * (S : ℝ)) := by
  rcases eq_or_ne S 0 with rfl | hS_ne
  · have h0 : Z =ᵐ[P] 0 := ae_eq_zero_of_hasTwoSidedSubGammaMGF_zero (by simpa using hZ)
    rw [psi1ENorm_def]
    refine iSup_le fun p ↦ ?_
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    simp
  · have hS : 0 < S := pos_iff_ne_zero.mpr hS_ne
    have hS_pos : (0 : ℝ) < S := hS
    obtain ⟨hint_exp, h_exp_le⟩ := integral_exp_abs_div_two_mul_le_four hZ hS
    rw [psi1ENorm_def]
    refine iSup_le fun p ↦ ?_
    have hp1 : 1 ≤ p.1 := p.2
    have hp0 : 0 < p.1 := zero_lt_one.trans_le hp1
    let q : ℝ≥0 := ⟨p.1, hp0.le⟩
    have hmem_nn : MemLp Z q P := HasTwoSidedSubGammaMGF.memLp hZ q
    have hmem : MemLp Z (ENNReal.ofReal p.1) P := by
      rwa [ENNReal.ofReal_eq_coe_nnreal hp0.le]
    have hpt (ω : Ω) :
        ‖Z ω‖ ^ p.1 ≤ (2 * (S : ℝ) * p.1) ^ p.1 * Real.exp (|Z ω| / (2 * (S : ℝ))) := by
      let y : ℝ := |Z ω| / (2 * (S : ℝ))
      have hy : 0 ≤ y := by dsimp [y]; positivity
      have hyp_le : y / p.1 ≤ Real.exp (y / p.1) :=
        (by linarith : y / p.1 ≤ y / p.1 + 1).trans (Real.add_one_le_exp (y / p.1))
      have hrpow : (y / p.1) ^ p.1 ≤ Real.exp y := by
        calc (y / p.1) ^ p.1
            ≤ (Real.exp (y / p.1)) ^ p.1 := Real.rpow_le_rpow (by positivity) hyp_le hp0.le
          _ = Real.exp y := by rw [← Real.exp_mul, div_mul_cancel₀ _ hp0.ne']
      have hdecomp : ‖Z ω‖ = (2 * (S : ℝ) * p.1) * (y / p.1) := by
        rw [Real.norm_eq_abs]; dsimp [y]; field_simp
      rw [hdecomp, Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left hrpow (by positivity)
    have hint_rpow : Integrable (fun ω ↦ ‖Z ω‖ ^ p.1) P := by
      have h := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp0.le] at h
    have h4_le : (4 : ℝ) ≤ (4 : ℝ) ^ p.1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hp1
    have hint_le : ∫ ω, ‖Z ω‖ ^ p.1 ∂P ≤ (8 * (S : ℝ) * p.1) ^ p.1 := by
      calc ∫ ω, ‖Z ω‖ ^ p.1 ∂P
          ≤ ∫ ω, (2 * (S : ℝ) * p.1) ^ p.1 * Real.exp (|Z ω| / (2 * (S : ℝ))) ∂P :=
            integral_mono hint_rpow (hint_exp.const_mul _) hpt
        _ = (2 * (S : ℝ) * p.1) ^ p.1 * ∫ ω, Real.exp (|Z ω| / (2 * (S : ℝ))) ∂P :=
            integral_const_mul _ _
        _ ≤ (2 * (S : ℝ) * p.1) ^ p.1 * 4 :=
            mul_le_mul_of_nonneg_left h_exp_le (by positivity)
        _ ≤ (2 * (S : ℝ) * p.1) ^ p.1 * (4 : ℝ) ^ p.1 :=
            mul_le_mul_of_nonneg_left h4_le (by positivity)
        _ = (8 * (S : ℝ) * p.1) ^ p.1 := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
    have hrpow_inv : (∫ ω, ‖Z ω‖ ^ p.1 ∂P) ^ p.1⁻¹ ≤ 8 * (S : ℝ) * p.1 := by
      calc (∫ ω, ‖Z ω‖ ^ p.1 ∂P) ^ p.1⁻¹
          ≤ ((8 * (S : ℝ) * p.1) ^ p.1) ^ p.1⁻¹ :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hint_le (by positivity)
        _ = 8 * (S : ℝ) * p.1 := by
            rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    have heq := hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at heq
    rw [heq]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hrpow_inv

private lemma integral_pow_four_le_of_hasTwoSidedSubGammaMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {S : ℝ≥0}
    (hZ : HasTwoSidedSubGammaMGF Z (S ^ 2) S P) (hS : 0 < S) :
    Integrable (fun ω ↦ Z ω ^ 4) P ∧ ∫ ω, Z ω ^ 4 ∂P ≤ (64 * (S : ℝ) ^ 2) ^ 2 := by
  have hS_pos : (0 : ℝ) < S := hS
  obtain ⟨hint_exp, h_exp_le⟩ := integral_exp_abs_div_two_mul_le_four hZ hS
  have hpt (ω : Ω) : Z ω ^ 4 ≤ 384 * (S : ℝ) ^ 4 * Real.exp (|Z ω| / (2 * (S : ℝ))) := by
    let y : ℝ := |Z ω| / (2 * (S : ℝ))
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hsum := Real.sum_le_exp_of_nonneg hy 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have hy4 : y ^ 4 / 24 ≤ Real.exp y := by
      have h0 : 0 ≤ y ^ 0 / (1 : ℕ) := by positivity
      have h1 : 0 ≤ y ^ 1 / (1 : ℕ) := by positivity
      have h2 : 0 ≤ y ^ 2 / (2 : ℕ) := by positivity
      have h3 : 0 ≤ y ^ 3 / (6 : ℕ) := by positivity
      push_cast at hsum h0 h1 h2 h3 ⊢
      linarith
    have hZy : Z ω ^ 4 = 16 * (S : ℝ) ^ 4 * y ^ 4 := by
      have habs4 : |Z ω| ^ 4 = Z ω ^ 4 := by
        calc |Z ω| ^ 4 = (|Z ω| ^ 2) ^ 2 := by ring
          _ = (Z ω ^ 2) ^ 2 := by rw [sq_abs]
          _ = Z ω ^ 4 := by ring
      dsimp [y]; rw [div_pow, habs4]; field_simp; ring
    rw [hZy]
    nlinarith [pow_pos hS_pos 4]
  have hint4 : Integrable (fun ω ↦ Z ω ^ 4) P :=
    (hint_exp.const_mul (384 * (S : ℝ) ^ 4)).mono'
      ((hZ.right.aestronglyMeasurable).pow 4)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
  refine ⟨hint4, ?_⟩
  calc ∫ ω, Z ω ^ 4 ∂P
      ≤ ∫ ω, 384 * (S : ℝ) ^ 4 * Real.exp (|Z ω| / (2 * (S : ℝ))) ∂P :=
        integral_mono hint4 (hint_exp.const_mul _) hpt
    _ = 384 * (S : ℝ) ^ 4 * ∫ ω, Real.exp (|Z ω| / (2 * (S : ℝ))) ∂P := integral_const_mul _ _
    _ ≤ 384 * (S : ℝ) ^ 4 * 4 := mul_le_mul_of_nonneg_left h_exp_le (by positivity)
    _ ≤ (64 * (S : ℝ) ^ 2) ^ 2 := by nlinarith [pow_nonneg hS_pos.le 4]

private lemma exp_le_one_add_add_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp |u| := by
  rcases le_or_gt u 0 with hu | hu
  · have h1 := Real.exp_le_one_add_add_sq_div_two_of_nonpos hu
    have h2 : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    nlinarith [sq_nonneg u]
  · rcases le_or_gt u 1 with hu1 | hu1
    · have h1 := Real.exp_le_one_add_add_sq_div_of_le (c := 1) hu1 zero_le_one (by norm_num)
      norm_num at h1
      have h2 : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
      nlinarith [sq_nonneg u]
    · rw [abs_of_pos hu]
      have hu2 : 1 ≤ u ^ 2 := by nlinarith
      nlinarith [Real.exp_pos u]

private lemma hasSubexponentialMGF_of_hasTwoSidedSubGammaMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {S : ℝ≥0}
    (hZ : HasTwoSidedSubGammaMGF Z (S ^ 2) S P) (hS : 0 < S) {a : ℝ} (ha : 2 ≤ a) :
    TauCeti.Probability.HasSubexponentialMGF Z (a * (S : ℝ)) P := by
  have hS_pos : (0 : ℝ) < S := hS
  have hmean : P[Z] = 0 := hZ.integral_eq_zero
  have haS_pos : 0 < a * (S : ℝ) := by positivity
  have hSt_half {t : ℝ} (ht : |t| ≤ (a * (S : ℝ))⁻¹) : (S : ℝ) * |t| ≤ 1 / 2 := by
    have hinv : (a * (S : ℝ))⁻¹ ≤ (2 * (S : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    calc (S : ℝ) * |t|
        ≤ (S : ℝ) * (2 * (S : ℝ))⁻¹ := mul_le_mul_of_nonneg_left (ht.trans hinv) hS_pos.le
      _ = 1 / 2 := by field_simp
  refine ⟨haS_pos, hZ.integrable, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [hmean, sub_zero] using
      hZ.integrable_exp_mul ((hSt_half ht).trans_lt (by norm_num))
  · simp only [hmean, sub_zero]
    have hhalf := hSt_half ht
    refine (hZ.mgf_le ((hhalf).trans_lt (by norm_num))).trans (Real.exp_le_exp.mpr ?_)
    have hden : 1 ≤ 2 * (1 - (S : ℝ) * |t|) := by linarith
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    calc ((S ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / (2 * (1 - (S : ℝ) * |t|))
        ≤ ((S ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ ≤ (a * (S : ℝ)) ^ 2 * t ^ 2 := by
          rw [div_one]; push_cast
          nlinarith [mul_le_mul_of_nonneg_right ha2 (sq_nonneg ((S : ℝ) * t))]

private lemma hasSubexponentialMGF_abs_sub_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {S : ℝ≥0}
    (hZ : HasTwoSidedSubGammaMGF Z (S ^ 2) S P) (hS : 0 < S) :
    TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ |Z ω| - ∫ ω', |Z ω'| ∂P)
      (512 * (S : ℝ)) P := by
  have hS_pos : (0 : ℝ) < S := hS
  obtain ⟨hint_exp, h_exp_le⟩ := integral_exp_abs_div_two_mul_le_four hZ hS
  let μ : ℝ := ∫ ω', |Z ω'| ∂P
  let Y : Ω → ℝ := fun ω ↦ |Z ω| - μ
  let K : ℝ := 512 * (S : ℝ)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hZ_abs_int : Integrable (fun ω ↦ |Z ω|) P := hZ.integrable.abs
  have hY_int : Integrable Y P := hZ_abs_int.sub (integrable_const μ)
  have hY_mean : P[Y] = 0 := by
    dsimp [Y, μ]; rw [integral_sub hZ_abs_int (integrable_const _), integral_const]; simp
  have hμ_nonneg : 0 ≤ μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hμ_div_le : μ / (2 * (S : ℝ)) ≤ 4 := by
    have hpt_lin (ω : Ω) : |Z ω| / (2 * (S : ℝ)) ≤ Real.exp (|Z ω| / (2 * (S : ℝ))) :=
      (by linarith : |Z ω| / (2 * (S : ℝ)) ≤ |Z ω| / (2 * (S : ℝ)) + 1).trans
        (Real.add_one_le_exp _)
    have hdiv_eq : μ / (2 * (S : ℝ)) = ∫ ω, |Z ω| / (2 * (S : ℝ)) ∂P := by
      dsimp [μ]; simp_rw [div_eq_mul_inv]; rw [integral_mul_const]
    rw [hdiv_eq]
    exact (integral_mono (hZ_abs_int.div_const _) hint_exp hpt_lin).trans h_exp_le
  have hexp_μ : Real.exp (μ / (2 * (S : ℝ))) ≤ 81 :=
    (Real.exp_le_exp.mpr hμ_div_le).trans exp_four_le_eighty_one
  have hexp_Y_dom (ω : Ω) :
      Real.exp (|Y ω| / (2 * (S : ℝ))) ≤ 81 * Real.exp (|Z ω| / (2 * (S : ℝ))) := by
    have habs_Y : |Y ω| ≤ |Z ω| + μ := by
      dsimp [Y]
      exact (abs_sub _ _).trans (by rw [abs_abs, abs_of_nonneg hμ_nonneg])
    have hdiv_Y : |Y ω| / (2 * (S : ℝ)) ≤ |Z ω| / (2 * (S : ℝ)) + μ / (2 * (S : ℝ)) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right habs_Y (by positivity)
    calc Real.exp (|Y ω| / (2 * (S : ℝ)))
        ≤ Real.exp (|Z ω| / (2 * (S : ℝ)) + μ / (2 * (S : ℝ))) := Real.exp_le_exp.mpr hdiv_Y
      _ = Real.exp (μ / (2 * (S : ℝ))) * Real.exp (|Z ω| / (2 * (S : ℝ))) := by
          rw [Real.exp_add, mul_comm]
      _ ≤ 81 * Real.exp (|Z ω| / (2 * (S : ℝ))) :=
          mul_le_mul_of_nonneg_right hexp_μ (Real.exp_nonneg _)
  have ht_le_quarter {t : ℝ} (ht : |t| ≤ K⁻¹) : |t| ≤ (4 * (S : ℝ))⁻¹ :=
    ht.trans (inv_anti₀ (by positivity) (by dsimp [K]; linarith))
  have hint_tY {t : ℝ} (ht : |t| ≤ K⁻¹) : Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
    have ht4 := ht_le_quarter ht
    refine (hint_exp.const_mul 81).mono'
      (((hY_int.aestronglyMeasurable.const_mul t).aemeasurable.exp).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h1 : t * Y ω ≤ |Y ω| / (2 * (S : ℝ)) := by
      calc t * Y ω ≤ |t * Y ω| := le_abs_self _
        _ = |t| * |Y ω| := abs_mul t (Y ω)
        _ ≤ (4 * (S : ℝ))⁻¹ * |Y ω| := mul_le_mul_of_nonneg_right ht4 (abs_nonneg _)
        _ ≤ |Y ω| / (2 * (S : ℝ)) := by
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_right
              (inv_anti₀ (by positivity) (by linarith)) (abs_nonneg _)
    exact (Real.exp_le_exp.mpr h1).trans (hexp_Y_dom ω)
  refine ⟨hK_pos, hY_int, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · change Integrable (fun ω ↦ Real.exp (t * (Y ω - P[Y]))) P
    simpa only [hY_mean, sub_zero] using hint_tY ht
  · change mgf (fun ω ↦ Y ω - P[Y]) P t ≤ _
    simp only [hY_mean, sub_zero]
    have ht4 := ht_le_quarter ht
    have hpt (ω : Ω) :
        Real.exp (t * Y ω) ≤
          1 + t * Y ω + (2592 * (S : ℝ) ^ 2 * t ^ 2) * Real.exp (|Z ω| / (2 * (S : ℝ))) := by
      have hbase := exp_le_one_add_add_sq_mul_exp_abs (t * Y ω)
      let w : ℝ := |Y ω| / (4 * (S : ℝ))
      have hw : 0 ≤ w := by dsimp [w]; positivity
      have hw2 : w ^ 2 / 2 ≤ Real.exp w := by
        linarith [Real.quadratic_le_exp_of_nonneg hw]
      have hY2 : Y ω ^ 2 ≤ 32 * (S : ℝ) ^ 2 * Real.exp w := by
        have hYw : Y ω ^ 2 = 16 * (S : ℝ) ^ 2 * w ^ 2 := by
          dsimp [w]; rw [div_pow, sq_abs]; field_simp; ring
        rw [hYw]; nlinarith [sq_nonneg (S : ℝ)]
      have hexp_tY : Real.exp |t * Y ω| ≤ Real.exp w := by
        rw [abs_mul]; refine Real.exp_le_exp.mpr ?_
        calc |t| * |Y ω|
            ≤ (4 * (S : ℝ))⁻¹ * |Y ω| := mul_le_mul_of_nonneg_right ht4 (abs_nonneg _)
          _ = w := by dsimp [w]; ring
      have hprod : (t * Y ω) ^ 2 * Real.exp |t * Y ω| ≤
          t ^ 2 * (32 * (S : ℝ) ^ 2 * Real.exp (|Y ω| / (2 * (S : ℝ)))) := by
        calc (t * Y ω) ^ 2 * Real.exp |t * Y ω|
            = t ^ 2 * (Y ω ^ 2 * Real.exp |t * Y ω|) := by ring
          _ ≤ t ^ 2 * ((32 * (S : ℝ) ^ 2 * Real.exp w) * Real.exp w) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hY2 hexp_tY (Real.exp_nonneg _) (by positivity)) (sq_nonneg t)
          _ = t ^ 2 * (32 * (S : ℝ) ^ 2 * Real.exp (|Y ω| / (2 * (S : ℝ)))) := by
              congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [w]; ring
      have hdom := mul_le_mul_of_nonneg_left (hexp_Y_dom ω)
        (by positivity : 0 ≤ t ^ 2 * (32 * (S : ℝ) ^ 2))
      nlinarith
    have hrhs_int : Integrable
        (fun ω ↦ 1 + t * Y ω +
          (2592 * (S : ℝ) ^ 2 * t ^ 2) * Real.exp (|Z ω| / (2 * (S : ℝ)))) P :=
      ((integrable_const 1).add (hY_int.const_mul t)).add (hint_exp.const_mul _)
    calc mgf Y P t
        ≤ ∫ ω, (1 + t * Y ω +
            (2592 * (S : ℝ) ^ 2 * t ^ 2) * Real.exp (|Z ω| / (2 * (S : ℝ)))) ∂P :=
          integral_mono (hint_tY ht) hrhs_int hpt
      _ = 1 + t * P[Y] +
            (2592 * (S : ℝ) ^ 2 * t ^ 2) * ∫ ω, Real.exp (|Z ω| / (2 * (S : ℝ))) ∂P := by
          have h12_int : Integrable (fun ω ↦ 1 + t * Y ω) P :=
            (integrable_const 1).fun_add (hY_int.const_mul t)
          rw [integral_add h12_int (hint_exp.const_mul _),
            integral_add (integrable_const 1) (hY_int.const_mul t), integral_const,
            integral_const_mul, integral_const_mul]
          simp
      _ ≤ 1 + (2592 * (S : ℝ) ^ 2 * t ^ 2) * 4 := by
          rw [hY_mean, mul_zero, add_zero]
          linarith [mul_le_mul_of_nonneg_left h_exp_le
            (by positivity : 0 ≤ 2592 * (S : ℝ) ^ 2 * t ^ 2)]
      _ ≤ 1 + K ^ 2 * t ^ 2 := by
          dsimp [K]; nlinarith [sq_nonneg ((S : ℝ) * t)]
      _ ≤ Real.exp (K ^ 2 * t ^ 2) := by
          linarith [Real.add_one_le_exp (K ^ 2 * t ^ 2)]

end SubGammaBridges

/-! ### 2. Controlling the Expected SROP $\ell_1$-Norm -/

section ExpectedSROPL1

/-- Explicit rational lower-bound factor $c_\alpha(\kappa) = (64 C_{\mathrm{HW}}^2 \kappa^4)^{-1}$
for the expected absolute value of a hollow Hermitian SROP measurement. -/
noncomputable def cAlpha (κ : ℝ) : ℝ :=
  (64 * (sropSubGammaScaleConst : ℝ) ^ 2 * κ ^ 4)⁻¹

lemma cAlpha_def (κ : ℝ) :
    cAlpha κ = (64 * (sropSubGammaScaleConst : ℝ) ^ 2 * κ ^ 4)⁻¹ := by rfl

/-- Positivity of `cAlpha κ` for $\kappa > 0$. -/
theorem cAlpha_pos {κ : ℝ} (hκ : 0 < κ) : 0 < cAlpha κ := by
  rw [cAlpha_def, sropSubGammaScaleConst_def]
  positivity

/-- For $\kappa \ge 1$, `cAlpha κ` is strictly less than $1$. -/
theorem cAlpha_lt_one {κ : ℝ} (hκ : 1 ≤ κ) : cAlpha κ < 1 := by
  rw [cAlpha_def, sropSubGammaScaleConst_def]
  have hκ4 : 1 ≤ κ ^ 4 := one_le_pow₀ hκ
  exact inv_lt_one_of_one_lt₀ (by push_cast; nlinarith)

/-- Universal $\psi_1$ scale constant $8 C_{\mathrm{HW}}$ for hollow Hermitian SROP quadratic
forms. -/
def psi1SropConst : ℝ := 8 * (sropSubGammaScaleConst : ℝ)

lemma psi1SropConst_def : psi1SropConst = 8 * (sropSubGammaScaleConst : ℝ) := by rfl

/-- Positivity of `psi1SropConst`. -/
theorem psi1SropConst_pos : 0 < psi1SropConst := by
  rw [psi1SropConst_def, sropSubGammaScaleConst_def]; norm_num

/-- Homogeneous $\psi_1$ quasi-norm bound for a single SROP measurement of a hollow Hermitian
matrix $I$: if each coordinate $\alpha_{mq}$ has $\psi_2$ norm at most $\kappa \ge 0$, then
$\|\mathcal{A}_m(I)\|_{\psi_1} \le C_{\psi_1} \kappa^2 \|I\|_F$. -/
theorem psi1ENorm_sropOp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ} {μ₄ κ : ℝ}
    (h : IsSROPSketchDist P α 1 μ₄) (hκ : 0 ≤ κ) (m : Fin M)
    (hpsi2 : ∀ q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hH : I.IsHermitian) (hHol : IsHollow I) :
    psi1ENorm (fun ω ↦ sropOp (fun m' q ↦ α m' q ω) I m) P ≤
      ENNReal.ofReal (psi1SropConst * κ ^ 2 * frobNorm I) := by
  have hsg := hasTwoSidedSubGammaMGF_sropOp_of_isHollow h hκ m hpsi2 hH hHol
  refine (psi1ENorm_le_of_hasTwoSidedSubGammaMGF hsg).trans_eq ?_
  congr 1
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg κ) (frobNorm_nonneg I)),
    psi1SropConst_def]
  ring

private lemma integrable_sropOp_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    (I : Matrix (Fin Q) (Fin Q) ℂ) (m : Fin M) :
    Integrable (fun ω ↦ sropOp (fun m' q ↦ α m' q ω) I m) P := by
  have hpair (j k : Fin Q) : Integrable (fun ω ↦ star (α m j ω) * α m k ω) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ star (α m j ω) * α m k ω) P :=
      (continuous_star.comp_aestronglyMeasurable (h.integrable m j).aestronglyMeasurable).mul
        (h.integrable m k).aestronglyMeasurable
    refine ((h.integrable_norm_sq m j).add (h.integrable_norm_sq m k)).mono' hmeas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [norm_mul, norm_star, Pi.add_apply]
    nlinarith [sq_nonneg (‖α m j ω‖ - ‖α m k ω‖), norm_nonneg (α m j ω), norm_nonneg (α m k ω)]
  have hpt (ω : Ω) : sropOp (fun m' q ↦ α m' q ω) I m =
      (∑ j : Fin Q, ∑ k : Fin Q, I j k * (star (α m j ω) * α m k ω)).re := by
    rw [sropOp_apply_eq_re_dotProduct]; congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpt]
  exact (integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    (hpair j k).const_mul (I j k)).re

/-- Upper bound $\mathbb{E}[|\mathcal{A}_m(I)|] \le \|I\|_F$ for any hollow Hermitian matrix $I$
under a unit-second-moment SROP sketching distribution. -/
theorem integral_abs_sropOp_le_frobNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ} {μ₄ : ℝ}
    (h : IsSROPSketchDist P α 1 μ₄) (m : Fin M)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hH : I.IsHermitian) (hHol : IsHollow I) :
    ∫ ω, |sropOp (fun m' q ↦ α m' q ω) I m| ∂P ≤ frobNorm I := by
  by_cases hf0 : frobNorm I = 0
  · have hI0 : I = 0 := frobNorm_eq_zero_iff.mp hf0
    subst hI0; simp
  · have hf_pos : 0 < frobNorm I := lt_of_le_of_ne (frobNorm_nonneg I) (Ne.symm hf0)
    let ξ : Ω → ℝ := fun ω ↦ sropOp (fun m' q ↦ α m' q ω) I m
    have hsq_val : ∫ ω, ξ ω ^ 2 ∂P = frobNorm I ^ 2 := by
      simpa [ξ] using integral_sq_sropOp_of_isHollow h hH hHol m
    have hsq_int : Integrable (fun ω ↦ ξ ω ^ 2) P := by
      have h1 : ∫ ω, (frobNorm I ^ 2)⁻¹ * ξ ω ^ 2 ∂P = 1 := by
        rw [integral_const_mul, hsq_val, inv_mul_cancel₀ (pow_ne_zero 2 hf_pos.ne')]
      have h2 := (integrable_of_integral_eq_one h1).const_mul (frobNorm I ^ 2)
      rwa [show (fun ω ↦ frobNorm I ^ 2 * ((frobNorm I ^ 2)⁻¹ * ξ ω ^ 2)) = fun ω ↦ ξ ω ^ 2 by
        funext ω; field_simp [hf_pos.ne']] at h2
    have habs_int : Integrable (fun ω ↦ |ξ ω|) P := (integrable_sropOp_coord h I m).abs
    have hpt (ω : Ω) : (|ξ ω| - frobNorm I) ^ 2 =
        ξ ω ^ 2 - 2 * frobNorm I * |ξ ω| + frobNorm I ^ 2 := by
      nlinarith [sq_abs (ξ ω)]
    have hnonneg : 0 ≤ ∫ ω, (|ξ ω| - frobNorm I) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simp_rw [hpt] at hnonneg
    have hsub_int : Integrable (fun ω ↦ ξ ω ^ 2 - 2 * frobNorm I * |ξ ω|) P :=
      hsq_int.sub (habs_int.const_mul _)
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hsq_int (habs_int.const_mul _), integral_const_mul, integral_const] at hnonneg
    simp only [probReal_univ, one_smul, hsq_val] at hnonneg
    nlinarith

/-- Lower bound $c_\alpha(\kappa) \|I\|_F \le \mathbb{E}[|\mathcal{A}_m(I)|]$ for any hollow
Hermitian matrix $I$ under a unit-second-moment SROP sketching distribution with coordinate
$\psi_2$ norms bounded by $\kappa \ge 1$. -/
theorem cAlpha_mul_frobNorm_le_integral_abs_sropOp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ}
    {μ₄ κ : ℝ} (h : IsSROPSketchDist P α 1 μ₄) (hκ : 1 ≤ κ) (m : Fin M)
    (hpsi2 : ∀ q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hH : I.IsHermitian) (hHol : IsHollow I) :
    cAlpha κ * frobNorm I ≤ ∫ ω, |sropOp (fun m' q ↦ α m' q ω) I m| ∂P := by
  by_cases hf0 : frobNorm I = 0
  · rw [hf0, mul_zero]; exact integral_nonneg fun _ ↦ abs_nonneg _
  · have hf_pos : 0 < frobNorm I := lt_of_le_of_ne (frobNorm_nonneg I) (Ne.symm hf0)
    have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
    let ξ : Ω → ℝ := fun ω ↦ sropOp (fun m' q ↦ α m' q ω) I m
    let S : ℝ≥0 := sropSubGammaScaleConst * Real.toNNReal (κ ^ 2 * frobNorm I)
    have hS_coe : (S : ℝ) = (sropSubGammaScaleConst : ℝ) * κ ^ 2 * frobNorm I := by
      change (sropSubGammaScaleConst : ℝ) * (Real.toNNReal (κ ^ 2 * frobNorm I) : ℝ) = _
      rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg κ) (frobNorm_nonneg I))]
      ring
    have hS_pos : 0 < S := by
      rw [← NNReal.coe_pos, hS_coe, sropSubGammaScaleConst_def]; positivity
    have hsg : HasTwoSidedSubGammaMGF ξ (S ^ 2) S P :=
      hasTwoSidedSubGammaMGF_sropOp_of_isHollow h hκ_pos.le m hpsi2 hH hHol
    obtain ⟨h4_int, h4_le⟩ := integral_pow_four_le_of_hasTwoSidedSubGammaMGF hsg hS_pos
    have h2_int : Integrable (fun ω ↦ ξ ω ^ 2) P := (hsg.memLp 2).integrable_sq
    have habs_int : Integrable (fun ω ↦ |ξ ω|) P := hsg.integrable.abs
    have h2_val : ∫ ω, ξ ω ^ 2 ∂P = frobNorm I ^ 2 := by
      simpa [ξ] using integral_sq_sropOp_of_isHollow h hH hHol m
    let r : ℝ := 64 * (sropSubGammaScaleConst : ℝ) ^ 2 * κ ^ 4 * frobNorm I
    have hr_pos : 0 < r := by dsimp [r]; rw [sropSubGammaScaleConst_def]; positivity
    have h4_le' : ∫ ω, ξ ω ^ 4 ∂P ≤ r ^ 2 * frobNorm I ^ 2 := by
      refine h4_le.trans_eq ?_
      rw [hS_coe]; dsimp [r]; ring
    have hpt (ω : Ω) : 3 * r ^ 2 * ξ ω ^ 2 - ξ ω ^ 4 ≤ 2 * r ^ 3 * |ξ ω| := by
      let u : ℝ := |ξ ω|
      have hu : 0 ≤ u := abs_nonneg _
      have hpoly : 0 ≤ (u - r) ^ 2 * (u ^ 2 + 2 * r * u) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      have hu2 : u ^ 2 = ξ ω ^ 2 := sq_abs (ξ ω)
      have hu4 : u ^ 4 = ξ ω ^ 4 := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ = (ξ ω ^ 2) ^ 2 := by rw [hu2]
          _ = ξ ω ^ 4 := by ring
      nlinarith
    have hsub_int : Integrable (fun ω ↦ 3 * r ^ 2 * ξ ω ^ 2 - ξ ω ^ 4) P :=
      (h2_int.const_mul (3 * r ^ 2)).sub h4_int
    have hint_ineq := integral_mono hsub_int (habs_int.const_mul (2 * r ^ 3)) hpt
    rw [integral_sub (h2_int.const_mul _) h4_int, integral_const_mul, integral_const_mul,
      h2_val] at hint_ineq
    have hlower : 2 * r ^ 2 * frobNorm I ^ 2 ≤ 2 * r ^ 3 * ∫ ω, |ξ ω| ∂P := by linarith
    have hc_eq : 2 * r ^ 3 * (cAlpha κ * frobNorm I) = 2 * r ^ 2 * frobNorm I ^ 2 := by
      have hne : 64 * (sropSubGammaScaleConst : ℝ) ^ 2 * κ ^ 4 ≠ 0 := by
        rw [sropSubGammaScaleConst_def]; positivity
      dsimp [r]; rw [cAlpha_def]; field_simp [hne]
    exact le_of_mul_le_mul_left (hc_eq.trans_le hlower) (by positivity)

/-- Two-sided expectation control
$c_\alpha(\kappa) \|I\|_F \le M^{-1} \mathbb{E}[\|\mathcal{A}(I)\|_1] \le \|I\|_F$ for the
normalized SROP $\ell_1$-norm of a hollow Hermitian matrix $I$. -/
theorem sropOp_vecL1Norm_in_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q M : ℕ} (hM : 0 < M) {α : Fin M → Fin Q → Ω → ℂ}
    {μ₄ κ : ℝ} (h : IsSROPSketchDist P α 1 μ₄) (hκ : 1 ≤ κ)
    (hpsi2 : ∀ m q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hH : I.IsHermitian) (hHol : IsHollow I) :
    cAlpha κ * frobNorm I ≤
        (M : ℝ)⁻¹ * ∫ ω, Matrix.vecL1Norm (sropOp (fun m' q ↦ α m' q ω) I) ∂P ∧
      (M : ℝ)⁻¹ * ∫ ω, Matrix.vecL1Norm (sropOp (fun m' q ↦ α m' q ω) I) ∂P ≤ frobNorm I := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hint_m (m : Fin M) : Integrable (fun ω ↦ |sropOp (fun m' q ↦ α m' q ω) I m|) P :=
    (integrable_sropOp_coord h I m).abs
  have hsum : ∫ ω, Matrix.vecL1Norm (sropOp (fun m' q ↦ α m' q ω) I) ∂P =
      ∑ m : Fin M, ∫ ω, |sropOp (fun m' q ↦ α m' q ω) I m| ∂P := by
    simp_rw [Matrix.vecL1Norm_def]
    exact integral_finsetSum Finset.univ fun m _ ↦ hint_m m
  rw [hsum]
  refine ⟨?_, ?_⟩
  · calc cAlpha κ * frobNorm I
        = (M : ℝ)⁻¹ * ∑ _m : Fin M, (cAlpha κ * frobNorm I) := by
            simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne']
      _ ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, |sropOp (fun m' q ↦ α m' q ω) I m| ∂P :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ ↦
              cAlpha_mul_frobNorm_le_integral_abs_sropOp h hκ m (hpsi2 m) hH hHol)
            (by positivity)
  · calc (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ ω, |sropOp (fun m' q ↦ α m' q ω) I m| ∂P
        ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, frobNorm I :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ ↦ integral_abs_sropOp_le_frobNorm h m hH hHol)
            (by positivity)
      _ = frobNorm I := by
          simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne']

/-- When all $M$ SROP coordinates have equal expected absolute value, the normalized expected
$\ell_1$-norm $M^{-1} \mathbb{E}[\|\mathcal{A}(I)\|_1]$ equals $\mathbb{E}[|\mathcal{A}_{m_0}(I)|]$.
-/
theorem inv_mul_integral_vecL1Norm_sropOp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    (I : Matrix (Fin Q) (Fin Q) ℂ) (m₀ : Fin M)
    (hident : ∀ m, ∫ ω, |sropOp (fun m' q ↦ α m' q ω) I m| ∂P =
      ∫ ω, |sropOp (fun m' q ↦ α m' q ω) I m₀| ∂P) :
    (M : ℝ)⁻¹ * ∫ ω, Matrix.vecL1Norm (sropOp (fun m' q ↦ α m' q ω) I) ∂P =
      ∫ ω, |sropOp (fun m' q ↦ α m' q ω) I m₀| ∂P := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos m₀).ne'
  simp_rw [Matrix.vecL1Norm_def]
  rw [integral_finsetSum Finset.univ fun m _ ↦ (integrable_sropOp_coord h I m).abs]
  simp_rw [hident]
  simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hM_ne]

end ExpectedSROPL1

/-! ### 3. Concentration of SROP in the $\ell_1$-Norm -/

section SROPConcentration

/-- Universal positive rate constant for $\ell_1$-concentration of hollow Hermitian SROP operators.
-/
noncomputable def sropConcConst : ℝ :=
  (4 * (512 * (sropSubGammaScaleConst : ℝ)) ^ 2)⁻¹

lemma sropConcConst_def :
    sropConcConst = (4 * (512 * (sropSubGammaScaleConst : ℝ)) ^ 2)⁻¹ := by rfl

/-- Positivity of `sropConcConst`. -/
theorem sropConcConst_pos : 0 < sropConcConst := by
  rw [sropConcConst_def, sropSubGammaScaleConst_def]; norm_num

private lemma iIndepFun_sketch_rows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ}
    (h : IsSROPSketchDist P α μ₂ μ₄) :
    iIndepFun (fun m : Fin M ↦ fun ω ↦ fun q : Fin Q ↦ α m q ω) P := by
  have hmeas (m : Fin M) (q : Fin Q) : AEMeasurable (α m q) P :=
    (h.integrable m q).aestronglyMeasurable.aemeasurable
  have hrow_meas (m : Fin M) : AEMeasurable (fun ω (q : Fin Q) ↦ α m q ω) P :=
    AEMeasurable.of_eval fun q ↦ hmeas m q
  rw [iIndepFun_iff_map_fun_eq_pi_map hrow_meas]
  have h_sig : iIndepFun (fun p : (_ : Fin M) × Fin Q ↦ α p.1 p.2) P :=
    h.indep.precomp (g := Equiv.sigmaEquivProd (Fin M) (Fin Q))
      (Equiv.sigmaEquivProd (Fin M) (Fin Q)).injective
  have hmap_sig : P.map (fun ω (p : (_ : Fin M) × Fin Q) ↦ α p.1 p.2 ω) =
      Measure.pi (fun p : (_ : Fin M) × Fin Q ↦ P.map (α p.1 p.2)) :=
    h_sig.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2
  have hcurry := (TauCeti.measurePreserving_piCurry
    (X := fun (_ : Fin M) (_ : Fin Q) ↦ ℂ) (fun m q ↦ P.map (α m q))).map_eq
  have hcomp : (P.map (fun ω (p : (_ : Fin M) × Fin Q) ↦ α p.1 p.2 ω)).map
        (MeasurableEquiv.piCurry fun (_ : Fin M) (_ : Fin Q) ↦ ℂ) =
      P.map (fun ω (m : Fin M) (q : Fin Q) ↦ α m q ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.piCurry _).measurable.aemeasurable
      (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]
    rfl
  rw [← hcomp, hmap_sig, hcurry]
  congr 1; funext m
  have hrow : iIndepFun (fun q : Fin Q ↦ α m q) P :=
    h.indep.precomp (g := fun q : Fin Q ↦ (m, q)) (fun _ _ hq ↦ congrArg Prod.snd hq)
  exact (hrow.map_fun_eq_pi_map (hmeas m)).symm

private lemma measurable_re_frobInner_rankOneSketch {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) :
    Measurable (fun v : Fin Q → ℂ ↦ (frobInner (rankOneSketch v) I).re) := by
  have hdot : (fun v : Fin Q → ℂ ↦ (frobInner (rankOneSketch v) I).re) =
      fun v ↦ ∑ j : Fin Q, ∑ k : Fin Q, (I j k * (star (v j) * v k)).re := by
    funext v; rw [frobInner_rankOneSketch]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  rw [hdot]; fun_prop

private lemma bernstein_exponent_lower {C t : ℝ} (hC : 2 ≤ C) (ht : 0 < t) :
    (2 * C ^ 2)⁻¹ * min (t ^ 2) t ≤ t ^ 2 / (C ^ 2 + 2 * C * t) := by
  have hC_pos : 0 < C := by linarith
  have h2C : 2 * C ≤ C ^ 2 := by nlinarith
  rcases le_or_gt t 1 with ht1 | ht1
  · have hmin : min (t ^ 2) t = t ^ 2 := min_eq_left (by nlinarith)
    rw [hmin, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)
  · have hmin : min (t ^ 2) t = t := min_eq_right (by nlinarith)
    rw [hmin]
    have hden : C ^ 2 + 2 * C * t ≤ 2 * C ^ 2 * t := by nlinarith
    calc (2 * C ^ 2)⁻¹ * t
        = t ^ 2 / (2 * C ^ 2 * t) := by field_simp
      _ ≤ t ^ 2 / (C ^ 2 + 2 * C * t) :=
          div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hden

private lemma measureReal_abs_sum_srop_bernstein_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω → ℝ} (hind : iIndepFun X P) {a u t : ℝ}
    (ha : 0 < a) (hu : 0 < u) (ht : 0 < t)
    (hX : ∀ m, TauCeti.Probability.HasSubexponentialMGF (X m)
      (a * (512 * (sropSubGammaScaleConst : ℝ)) * u) P)
    (hmean : ∀ m, P[X m] = 0) :
    P.real {ω | 2 * a * (M : ℝ) * t * u ≤ |∑ m ∈ Finset.univ, X m ω|} ≤
      2 * Real.exp (-(2 * sropConcConst * (M : ℝ) * min (t ^ 2) t)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let C_K : ℝ := 512 * (sropSubGammaScaleConst : ℝ)
  have hC_ge2 : 2 ≤ C_K := by dsimp [C_K]; rw [sropSubGammaScaleConst_def]; norm_num
  have hC_pos : 0 < C_K := by linarith
  let K : ℝ := a * C_K * u
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let δ : ℝ := 2 * a * (M : ℝ) * t * u
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hbern := hind.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF
    (s := Finset.univ) hK_pos (fun m _ ↦ hX m) (fun m _ ↦ hmean m) hδ_pos
  simp only [Finset.card_univ, Fintype.card_fin] at hbern
  refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  rw [neg_div]
  have hexp_eq : δ ^ 2 / (4 * ((M : ℝ) * K ^ 2 + K * δ)) =
      (M : ℝ) * (t ^ 2 / (C_K ^ 2 + 2 * C_K * t)) := by
    dsimp [δ, K]; field_simp; ring
  have hrate_le : 2 * sropConcConst * (M : ℝ) * min (t ^ 2) t ≤
      δ ^ 2 / (4 * ((M : ℝ) * K ^ 2 + K * δ)) := by
    rw [hexp_eq]
    have hb := mul_le_mul_of_nonneg_left (bernstein_exponent_lower hC_ge2 ht) hM_pos.le
    have hc_id : 2 * sropConcConst = (2 * C_K ^ 2)⁻¹ := by
      dsimp [C_K]; rw [sropConcConst_def]; ring
    calc 2 * sropConcConst * (M : ℝ) * min (t ^ 2) t
        = (M : ℝ) * ((2 * C_K ^ 2)⁻¹ * min (t ^ 2) t) := by rw [hc_id]; ring
      _ ≤ (M : ℝ) * (t ^ 2 / (C_K ^ 2 + 2 * C_K * t)) := hb
  linarith

/-- Sub-exponential $\ell_1$-concentration for the SROP operator on any hollow Hermitian matrix
$I$: for $M > 0$, $\kappa \ge 1$, and $t \ge 0$, the probability that
$M^{-1} \|\mathcal{A}(I)\|_1$ falls outside
$[(c_\alpha(\kappa) - 2 t \kappa^2) \|I\|_F,\, (1 + 2 t \kappa^2) \|I\|_F]$ is strictly less than
$2 \exp(-c M \min(t^2, t))$. -/
theorem measureReal_sropOp_l1_notMem_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q M : ℕ} (hM : 0 < M) {α : Fin M → Fin Q → Ω → ℂ}
    {μ₄ κ : ℝ} (h : IsSROPSketchDist P α 1 μ₄) (hκ : 1 ≤ κ)
    (hpsi2 : ∀ m q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hH : I.IsHermitian) (hHol : IsHollow I)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ¬ ((cAlpha κ - 2 * t * κ ^ 2) * frobNorm I ≤
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (sropOp (fun m q ↦ α m q ω) I) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm (sropOp (fun m q ↦ α m q ω) I) ≤
        (1 + 2 * t * κ ^ 2) * frobNorm I)} <
      2 * Real.exp (-sropConcConst * (M : ℝ) * min (t ^ 2) t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [sq, mul_zero, min_self, Real.exp_zero, mul_one]
    calc P.real _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ < 2 := by norm_num
  · by_cases hf0 : frobNorm I = 0
    · have hI0 : I = 0 := frobNorm_eq_zero_iff.mp hf0
      have hemp : {ω : Ω | ¬ ((cAlpha κ - 2 * t * κ ^ 2) * frobNorm I ≤
          (M : ℝ)⁻¹ * Matrix.vecL1Norm (sropOp (fun m q ↦ α m q ω) I) ∧
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (sropOp (fun m q ↦ α m q ω) I) ≤
          (1 + 2 * t * κ ^ 2) * frobNorm I)} = ∅ := by
        subst hI0; ext ω
        have hs0 : sropOp (fun m q ↦ α m q ω) 0 = 0 := by ext m; simp
        simp [hs0]
      rw [hemp, measureReal_empty]; positivity
    · have hf_pos : 0 < frobNorm I := lt_of_le_of_ne (frobNorm_nonneg I) (Ne.symm hf0)
      have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      let u : ℝ := κ ^ 2 * frobNorm I
      have hu_pos : 0 < u := by dsimp [u]; positivity
      let S : ℝ≥0 := sropSubGammaScaleConst * Real.toNNReal u
      have hS_coe : (S : ℝ) = (sropSubGammaScaleConst : ℝ) * u := by
        change (sropSubGammaScaleConst : ℝ) * (Real.toNNReal u : ℝ) = _
        rw [Real.coe_toNNReal _ hu_pos.le]
      have hS_pos : 0 < S := by
        rw [← NNReal.coe_pos, hS_coe, sropSubGammaScaleConst_def]; positivity
      let ξ (m : Fin M) (ω : Ω) : ℝ := sropOp (fun m' q ↦ α m' q ω) I m
      let μ_m (m : Fin M) : ℝ := ∫ ω', |ξ m ω'| ∂P
      let Y (m : Fin M) (ω : Ω) : ℝ := |ξ m ω| - μ_m m
      have hindY : iIndepFun Y P := by
        have hcomp := (iIndepFun_sketch_rows h).comp
          (fun m (v : Fin Q → ℂ) ↦ |(frobInner (rankOneSketch v) I).re| - μ_m m)
          fun m ↦ ((measurable_re_frobInner_rankOneSketch I).norm).sub measurable_const
        have hEq : (fun m ↦
            (fun (v : Fin Q → ℂ) ↦ |(frobInner (rankOneSketch v) I).re| - μ_m m) ∘
              (fun ω q ↦ α m q ω)) = Y := by
          ext m ω; simp [Y, ξ, sropOp_apply]
        exact hEq ▸ hcomp
      have hY_subexp (m : Fin M) : TauCeti.Probability.HasSubexponentialMGF (Y m)
          (1 * (512 * (sropSubGammaScaleConst : ℝ)) * u) P := by
        have hK : 1 * (512 * (sropSubGammaScaleConst : ℝ)) * u = 512 * (S : ℝ) := by
          rw [hS_coe]; ring
        rw [hK]
        exact hasSubexponentialMGF_abs_sub_integral
          (hasTwoSidedSubGammaMGF_sropOp_of_isHollow h hκ_pos.le m (hpsi2 m) hH hHol) hS_pos
      have hY_mean (m : Fin M) : P[Y m] = 0 := by
        have hint_abs : Integrable (fun ω ↦ |ξ m ω|) P :=
          (integrable_sropOp_coord h I m).norm
        dsimp only [Y, μ_m]
        rw [integral_sub hint_abs (integrable_const _), integral_const]; simp
      have hμ_low : (M : ℝ) * (cAlpha κ * frobNorm I) ≤ ∑ m : Fin M, μ_m m := by
        calc (M : ℝ) * (cAlpha κ * frobNorm I)
            = ∑ _m : Fin M, (cAlpha κ * frobNorm I) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ m : Fin M, μ_m m := Finset.sum_le_sum fun m _ ↦
              cAlpha_mul_frobNorm_le_integral_abs_sropOp h hκ m (hpsi2 m) hH hHol
      have hμ_high : ∑ m : Fin M, μ_m m ≤ (M : ℝ) * frobNorm I := by
        calc ∑ m : Fin M, μ_m m
            ≤ ∑ _m : Fin M, frobNorm I := Finset.sum_le_sum fun m _ ↦
              integral_abs_sropOp_le_frobNorm h m hH hHol
          _ = (M : ℝ) * frobNorm I := by simp [Finset.sum_const, nsmul_eq_mul]
      have hsub : {ω | ¬ ((cAlpha κ - 2 * t * κ ^ 2) * frobNorm I ≤
            (M : ℝ)⁻¹ * Matrix.vecL1Norm (sropOp (fun m q ↦ α m q ω) I) ∧
          (M : ℝ)⁻¹ * Matrix.vecL1Norm (sropOp (fun m q ↦ α m q ω) I) ≤
            (1 + 2 * t * κ ^ 2) * frobNorm I)} ⊆
          {ω | 2 * 1 * (M : ℝ) * t * u ≤ |∑ m ∈ Finset.univ, Y m ω|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hsumY : ∑ m ∈ Finset.univ, Y m ω =
            Matrix.vecL1Norm (sropOp (fun m q ↦ α m q ω) I) - ∑ m : Fin M, μ_m m := by
          simp [Y, ξ, Matrix.vecL1Norm_def, Finset.sum_sub_distrib]
        rw [hsumY]
        by_contra hlt
        have habs := abs_lt.mp (lt_of_not_ge hlt)
        apply hω
        refine ⟨?_, ?_⟩
        · rw [le_inv_mul_iff₀ hM_pos]; dsimp [u] at habs; nlinarith
        · rw [inv_mul_le_iff₀ hM_pos]; dsimp [u] at habs; nlinarith
      have hbern := measureReal_abs_sum_srop_bernstein_le hM hindY zero_lt_one hu_pos ht_pos
        hY_subexp hY_mean
      have hmin_pos : 0 < min (t ^ 2) t := lt_min (sq_pos_of_pos ht_pos) ht_pos
      have hstrict : -(2 * sropConcConst * (M : ℝ) * min (t ^ 2) t) <
          -sropConcConst * (M : ℝ) * min (t ^ 2) t := by
        have hpos_term : 0 < sropConcConst * (M : ℝ) * min (t ^ 2) t := by
          have := sropConcConst_pos; positivity
        linarith
      calc P.real _
          ≤ P.real {ω | 2 * 1 * (M : ℝ) * t * u ≤ |∑ m ∈ Finset.univ, Y m ω|} :=
            measureReal_mono hsub
        _ ≤ 2 * Real.exp (-(2 * sropConcConst * (M : ℝ) * min (t ^ 2) t)) := hbern
        _ < 2 * Real.exp (-sropConcConst * (M : ℝ) * min (t ^ 2) t) := by gcongr

end SROPConcentration

/-! ### 4. Perturbation Identity and $\ell_1$-Concentration for Centered SROP -/

section CenteredSROPConcentration

/-- Deterministic perturbation bound between the normalized $\ell_1$-norms of the empirically
centered SROP operator $\mathcal{A}^{\mathrm{c}}(J)$ and the uncentered SROP operator on the hollow
part $J_{\mathrm{h}}$ under unit-modulus sketching. -/
theorem abs_centeredSropOp_vecL1Norm_sub_le {Q M : ℕ} (hM : 0 < M)
    {α : Fin M → Fin Q → ℂ} (hUnit : ∀ m q, ‖α m q‖ = 1)
    (J : Matrix (Fin Q) (Fin Q) ℂ) :
    |(M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp α J) -
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (sropOp α (hollowPart J))| ≤
      |(frobInner (avgSketchMatrix α) (hollowPart J)).re| := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let c : ℝ := (frobInner (avgSketchMatrix α) (hollowPart J)).re
  have hcoord (m : Fin M) :
      |(|centeredSropOp α J m| - |sropOp α (hollowPart J) m|)| ≤ |c| := by
    rw [centeredSropOp_apply_eq_sropOp_sub hM hUnit J m]
    have h1 := abs_sub_abs_le_abs_sub (sropOp α (hollowPart J) m - c) (sropOp α (hollowPart J) m)
    have h2 := abs_sub_abs_le_abs_sub (sropOp α (hollowPart J) m) (sropOp α (hollowPart J) m - c)
    rw [sub_sub_cancel_left, abs_neg] at h1
    rw [sub_sub_cancel] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hsum_le : |Matrix.vecL1Norm (centeredSropOp α J) -
      Matrix.vecL1Norm (sropOp α (hollowPart J))| ≤ (M : ℝ) * |c| := by
    rw [Matrix.vecL1Norm_def, Matrix.vecL1Norm_def, ← Finset.sum_sub_distrib]
    calc |∑ m : Fin M, (|centeredSropOp α J m| - |sropOp α (hollowPart J) m|)|
        ≤ ∑ m : Fin M, |(|centeredSropOp α J m| - |sropOp α (hollowPart J) m|)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin M, |c| := Finset.sum_le_sum fun m _ ↦ hcoord m
      _ = (M : ℝ) * |c| := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
  calc (M : ℝ)⁻¹ * |Matrix.vecL1Norm (centeredSropOp α J) -
          Matrix.vecL1Norm (sropOp α (hollowPart J))|
      ≤ (M : ℝ)⁻¹ * ((M : ℝ) * |c|) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = |c| := inv_mul_cancel_left₀ hM_pos.ne' |c|

/-- Complex-modulus form of the deterministic centered SROP $\ell_1$-perturbation bound. -/
theorem abs_centeredSropOp_vecL1Norm_sub_le_norm {Q M : ℕ} (hM : 0 < M)
    {α : Fin M → Fin Q → ℂ} (hUnit : ∀ m q, ‖α m q‖ = 1)
    (J : Matrix (Fin Q) (Fin Q) ℂ) :
    |(M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp α J) -
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (sropOp α (hollowPart J))| ≤
      ‖frobInner (avgSketchMatrix α) (hollowPart J)‖ :=
  (abs_centeredSropOp_vecL1Norm_sub_le hM hUnit J).trans (Complex.abs_re_le_norm _)

private lemma re_frobInner_avgSketchMatrix_eq {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (H : Matrix (Fin Q) (Fin Q) ℂ) :
    (frobInner (avgSketchMatrix α) H).re = (M : ℝ)⁻¹ * ∑ m : Fin M, sropOp α H m := by
  have hsum : frobInner (∑ m : Fin M, rankOneSketch (α m)) H =
      ∑ m : Fin M, frobInner (rankOneSketch (α m)) H := by
    simp [frobInner_apply, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  have hM_star : star ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
    change (starRingEnd ℂ) ((M : ℂ)⁻¹) = _
    rw [map_inv₀, Complex.conj_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [avgSketchMatrix_def, frobInner_smul_left, hsum, hM_star, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  simp [sropOp_apply]

/-- Universal positive rate constant for $\ell_1$-concentration of empirically centered SROP
operators under unit-modulus sketching. -/
noncomputable def centeredSropConcConst : ℝ := sropConcConst / 2

lemma centeredSropConcConst_def : centeredSropConcConst = sropConcConst / 2 := by rfl

/-- Positivity of `centeredSropConcConst`. -/
theorem centeredSropConcConst_pos : 0 < centeredSropConcConst := by
  rw [centeredSropConcConst_def]; exact half_pos sropConcConst_pos

private lemma min_one_four_exp_lt_two_exp_quarter {x p : ℝ}
    (hp1 : p ≤ 1) (hp4 : p ≤ 4 * Real.exp (-x)) :
    p < 2 * Real.exp (-(x / 4)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_or_gt x (4 / 3 * Real.log 2) with hx_small | hx_large
  · have hlt : -Real.log 2 < -(x / 4) := by linarith
    have hexp : (2 : ℝ)⁻¹ < Real.exp (-(x / 4)) := by
      calc (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log zero_lt_two]
        _ < Real.exp (-(x / 4)) := Real.exp_lt_exp.mpr hlt
    linarith
  · have hlt : Real.log 2 < x - x / 4 := by linarith
    have hexp : 2 < Real.exp x * Real.exp (-(x / 4)) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
        _ < Real.exp (x - x / 4) := Real.exp_lt_exp.mpr hlt
        _ = Real.exp x * Real.exp (-(x / 4)) := by rw [sub_eq_add_neg, Real.exp_add]
    have hmul := mul_lt_mul_of_pos_left hexp (by positivity : 0 < 2 * Real.exp (-x))
    have hprod : 2 * Real.exp (-x) * (Real.exp x * Real.exp (-(x / 4))) =
        2 * Real.exp (-(x / 4)) := by
      calc 2 * Real.exp (-x) * (Real.exp x * Real.exp (-(x / 4)))
          = 2 * (Real.exp (-x) * Real.exp x) * Real.exp (-(x / 4)) := by ring
        _ = 2 * Real.exp (-(x / 4)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith

/-- Sub-exponential $\ell_1$-concentration for the empirically centered SROP operator
$\mathcal{A}^{\mathrm{c}}(J)$ on any Hermitian matrix $J$ under unit-modulus sketching: for $M > 0$,
$\kappa \ge 1$, and $t \ge 0$, the probability that $M^{-1} \|\mathcal{A}^{\mathrm{c}}(J)\|_1$
falls outside $[(c_\alpha(\kappa) - 3 t \kappa^2) \|J_{\mathrm{h}}\|_F,\,
(1 + 3 t \kappa^2) \|J_{\mathrm{h}}\|_F]$ is strictly less than $2 \exp(-c' M \min(t^2, t))$. -/
theorem measureReal_centeredSropOp_l1_notMem_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q M : ℕ} (hM : 0 < M) {α : Fin M → Fin Q → Ω → ℂ}
    (h : IsUnitModulusSketchDist P α) {κ : ℝ} (hκ : 1 ≤ κ)
    (hpsi2 : ∀ m q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    {J : Matrix (Fin Q) (Fin Q) ℂ} (hH : J.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ¬ ((cAlpha κ - 3 * t * κ ^ 2) * frobNorm (hollowPart J) ≤
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) ≤
        (1 + 3 * t * κ ^ 2) * frobNorm (hollowPart J))} <
      2 * Real.exp (-centeredSropConcConst * (M : ℝ) * min (t ^ 2) t) := by
  let E_unit : Set Ω := {ω | ∀ m q, ‖α m q ω‖ = 1}
  have hE_unit_null : P E_unitᶜ = 0 := by
    have hcomp : E_unitᶜ = ⋃ m : Fin M, ⋃ q : Fin Q, {ω | ‖α m q ω‖ ≠ 1} := by
      ext ω; simp [E_unit]
    rw [hcomp, measure_iUnion_null_iff]; intro m
    rw [measure_iUnion_null_iff]; intro q
    exact h.ae_norm_eq_one m q
  have hE_unit_real : P.real E_unitᶜ = 0 := by simp [Measure.real, hE_unit_null]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [sq, mul_zero, min_self, Real.exp_zero, mul_one]
    calc P.real _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ < 2 := by norm_num
  · have hHI : (hollowPart J).IsHermitian := isHermitian_hollowPart hH
    have hHolI : IsHollow (hollowPart J) := isHollow_hollowPart J
    by_cases hf0 : frobNorm (hollowPart J) = 0
    · have hI0 : hollowPart J = 0 := frobNorm_eq_zero_iff.mp hf0
      have hsub_null : {ω | ¬ ((cAlpha κ - 3 * t * κ ^ 2) * frobNorm (hollowPart J) ≤
            (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) ∧
          (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) ≤
            (1 + 3 * t * κ ^ 2) * frobNorm (hollowPart J))} ⊆ E_unitᶜ := by
        intro ω hω
        by_contra hω_unit
        have hunit : ∀ m q, ‖α m q ω‖ = 1 := Set.notMem_compl_iff.mp hω_unit
        have hcs_zero : centeredSropOp (fun m q ↦ α m q ω) J = 0 := by
          rw [centeredSropOp_eq_hollowPart hM hunit J, hI0]
          ext m; simp
        apply hω; simp [hf0, hcs_zero]
      calc P.real _ ≤ P.real E_unitᶜ := measureReal_mono hsub_null
        _ = 0 := hE_unit_real
        _ < 2 * Real.exp (-centeredSropConcConst * (M : ℝ) * min (t ^ 2) t) := by positivity
    · have hf_pos : 0 < frobNorm (hollowPart J) :=
        lt_of_le_of_ne (frobNorm_nonneg (hollowPart J)) (Ne.symm hf0)
      have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      let u : ℝ := κ ^ 2 * frobNorm (hollowPart J)
      have hu_pos : 0 < u := by dsimp [u]; positivity
      let S : ℝ≥0 := sropSubGammaScaleConst * Real.toNNReal u
      have hS_coe : (S : ℝ) = (sropSubGammaScaleConst : ℝ) * u := by
        change (sropSubGammaScaleConst : ℝ) * (Real.toNNReal u : ℝ) = _
        rw [Real.coe_toNNReal _ hu_pos.le]
      have hS_pos : 0 < S := by
        rw [← NNReal.coe_pos, hS_coe, sropSubGammaScaleConst_def]; positivity
      let x : ℝ := 2 * sropConcConst * (M : ℝ) * min (t ^ 2) t
      let ξ (m : Fin M) (ω : Ω) : ℝ := sropOp (fun m' q ↦ α m' q ω) (hollowPart J) m
      let μ_m (m : Fin M) : ℝ := ∫ ω', |ξ m ω'| ∂P
      let Y (m : Fin M) (ω : Ω) : ℝ := |ξ m ω| - μ_m m
      have hind_rows := iIndepFun_sketch_rows h.toIsSROPSketchDist
      have hindY : iIndepFun Y P := by
        have hcomp := hind_rows.comp
          (fun m (v : Fin Q → ℂ) ↦
            |(frobInner (rankOneSketch v) (hollowPart J)).re| - μ_m m)
          fun m ↦ ((measurable_re_frobInner_rankOneSketch (hollowPart J)).norm).sub measurable_const
        have hEq : (fun m ↦
            (fun (v : Fin Q → ℂ) ↦
              |(frobInner (rankOneSketch v) (hollowPart J)).re| - μ_m m) ∘
              (fun ω q ↦ α m q ω)) = Y := by
          ext m ω; simp [Y, ξ, sropOp_apply]
        exact hEq ▸ hcomp
      have hY_subexp (m : Fin M) : TauCeti.Probability.HasSubexponentialMGF (Y m)
          (1 * (512 * (sropSubGammaScaleConst : ℝ)) * u) P := by
        have hK : 1 * (512 * (sropSubGammaScaleConst : ℝ)) * u = 512 * (S : ℝ) := by
          rw [hS_coe]; ring
        rw [hK]
        exact hasSubexponentialMGF_abs_sub_integral
          (hasTwoSidedSubGammaMGF_sropOp_of_isHollow h.toIsSROPSketchDist hκ_pos.le m (hpsi2 m)
            hHI hHolI) hS_pos
      have hY_mean (m : Fin M) : P[Y m] = 0 := by
        have hint_abs : Integrable (fun ω ↦ |ξ m ω|) P :=
          (integrable_sropOp_coord h.toIsSROPSketchDist (hollowPart J) m).norm
        dsimp only [Y, μ_m]
        rw [integral_sub hint_abs (integrable_const _), integral_const]; simp
      let E₁ : Set Ω := {ω | 2 * 1 * (M : ℝ) * t * u ≤ |∑ m ∈ Finset.univ, Y m ω|}
      have hE₁_le : P.real E₁ ≤ 2 * Real.exp (-x) :=
        measureReal_abs_sum_srop_bernstein_le hM hindY zero_lt_one hu_pos ht_pos hY_subexp hY_mean
      have hindξ : iIndepFun ξ P := by
        have hcomp := hind_rows.comp
          (fun _ (v : Fin Q → ℂ) ↦ (frobInner (rankOneSketch v) (hollowPart J)).re)
          fun _ ↦ measurable_re_frobInner_rankOneSketch (hollowPart J)
        have hEq : (fun m ↦
            (fun (v : Fin Q → ℂ) ↦ (frobInner (rankOneSketch v) (hollowPart J)).re) ∘
              (fun ω q ↦ α m q ω)) = ξ := by
          ext m ω; simp [ξ, sropOp_apply]
        exact hEq ▸ hcomp
      have hξ_subexp (m : Fin M) : TauCeti.Probability.HasSubexponentialMGF (ξ m)
          ((1 / 2 : ℝ) * (512 * (sropSubGammaScaleConst : ℝ)) * u) P := by
        have hK : (1 / 2 : ℝ) * (512 * (sropSubGammaScaleConst : ℝ)) * u = 256 * (S : ℝ) := by
          rw [hS_coe]; ring
        rw [hK]
        exact hasSubexponentialMGF_of_hasTwoSidedSubGammaMGF
          (hasTwoSidedSubGammaMGF_sropOp_of_isHollow h.toIsSROPSketchDist hκ_pos.le m (hpsi2 m)
            hHI hHolI) hS_pos (by norm_num)
      have hξ_mean (m : Fin M) : P[ξ m] = 0 :=
        integral_sropOp_eq_zero_of_isHollow h.toIsSROPSketchDist hHolI m
      let E₂ : Set Ω := {ω | 2 * (1 / 2 : ℝ) * (M : ℝ) * t * u ≤ |∑ m ∈ Finset.univ, ξ m ω|}
      have hE₂_le : P.real E₂ ≤ 2 * Real.exp (-x) :=
        measureReal_abs_sum_srop_bernstein_le hM hindξ (by norm_num) hu_pos ht_pos
          hξ_subexp hξ_mean
      have hμ_low : (M : ℝ) * (cAlpha κ * frobNorm (hollowPart J)) ≤ ∑ m : Fin M, μ_m m := by
        calc (M : ℝ) * (cAlpha κ * frobNorm (hollowPart J))
            = ∑ _m : Fin M, (cAlpha κ * frobNorm (hollowPart J)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ m : Fin M, μ_m m := Finset.sum_le_sum fun m _ ↦
              cAlpha_mul_frobNorm_le_integral_abs_sropOp h.toIsSROPSketchDist hκ m (hpsi2 m)
                hHI hHolI
      have hμ_high : ∑ m : Fin M, μ_m m ≤ (M : ℝ) * frobNorm (hollowPart J) := by
        calc ∑ m : Fin M, μ_m m
            ≤ ∑ _m : Fin M, frobNorm (hollowPart J) := Finset.sum_le_sum fun m _ ↦
              integral_abs_sropOp_le_frobNorm h.toIsSROPSketchDist m hHI hHolI
          _ = (M : ℝ) * frobNorm (hollowPart J) := by simp [Finset.sum_const, nsmul_eq_mul]
      let E_bad : Set Ω := {ω | ¬ ((cAlpha κ - 3 * t * κ ^ 2) * frobNorm (hollowPart J) ≤
          (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) ∧
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) ≤
          (1 + 3 * t * κ ^ 2) * frobNorm (hollowPart J))}
      have hsub_bad : E_bad ⊆ (E₁ ∪ E₂) ∪ E_unitᶜ := by
        intro ω hω
        by_cases hω_unit : ω ∈ E_unitᶜ
        · exact Or.inr hω_unit
        · left
          have hunit : ∀ m q, ‖α m q ω‖ = 1 := Set.notMem_compl_iff.mp hω_unit
          by_contra hnot12
          rw [Set.mem_union, not_or] at hnot12
          obtain ⟨hn1, hn2⟩ := hnot12
          simp only [E₁, E₂, Set.mem_ofPred_eq] at hn1 hn2
          have h1 := abs_lt.mp (lt_of_not_ge hn1)
          have h2 := lt_of_not_ge hn2
          have hsumY : ∑ m ∈ Finset.univ, Y m ω =
              Matrix.vecL1Norm (sropOp (fun m q ↦ α m q ω) (hollowPart J)) -
                ∑ m : Fin M, μ_m m := by
            simp [Y, ξ, Matrix.vecL1Norm_def, Finset.sum_sub_distrib]
          rw [hsumY] at h1
          have hpert := abs_centeredSropOp_vecL1Norm_sub_le hM hunit J
          rw [re_frobInner_avgSketchMatrix_eq, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)] at hpert
          have havg_lt : (M : ℝ)⁻¹ *
              |∑ m : Fin M, sropOp (fun m q ↦ α m q ω) (hollowPart J) m| < t * u := by
            rw [inv_mul_lt_iff₀ hM_pos]
            dsimp only [ξ] at h2
            linarith
          have hdiff := abs_le.mp (hpert.trans havg_lt.le)
          have hraw_low : (cAlpha κ - 2 * t * κ ^ 2) * frobNorm (hollowPart J) ≤
              (M : ℝ)⁻¹ * Matrix.vecL1Norm (sropOp (fun m q ↦ α m q ω) (hollowPart J)) := by
            rw [le_inv_mul_iff₀ hM_pos]; dsimp [u] at h1; nlinarith
          have hraw_high :
              (M : ℝ)⁻¹ * Matrix.vecL1Norm (sropOp (fun m q ↦ α m q ω) (hollowPart J)) ≤
                (1 + 2 * t * κ ^ 2) * frobNorm (hollowPart J) := by
            rw [inv_mul_le_iff₀ hM_pos]; dsimp [u] at h1; nlinarith
          apply hω
          dsimp [u] at hdiff
          exact ⟨by nlinarith, by nlinarith⟩
      have hbad_le4 : P.real E_bad ≤ 4 * Real.exp (-x) := by
        calc P.real E_bad
            ≤ P.real ((E₁ ∪ E₂) ∪ E_unitᶜ) := measureReal_mono hsub_bad
          _ ≤ P.real (E₁ ∪ E₂) + P.real E_unitᶜ := measureReal_union_le _ _
          _ ≤ (P.real E₁ + P.real E₂) + 0 :=
              add_le_add (measureReal_union_le _ _) (le_of_eq hE_unit_real)
          _ ≤ 4 * Real.exp (-x) := by linarith
      have hbad_le1 : P.real E_bad ≤ 1 := by
        calc P.real E_bad ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := probReal_univ
      have hlt_q := min_one_four_exp_lt_two_exp_quarter hbad_le1 hbad_le4
      have hx4 : -(x / 4) = -centeredSropConcConst * (M : ℝ) * min (t ^ 2) t := by
        dsimp [x]; rw [centeredSropConcConst_def]; ring
      rwa [hx4] at hlt_q

/-- Specialization of centered SROP $\ell_1$-concentration at $\kappa = 1$, using the unit-modulus
identity $\|\alpha_{mq}\|_{\psi_2} = 1$ automatically without an external $\psi_2$ hypothesis. -/
theorem measureReal_centeredSropOp_l1_notMem_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q M : ℕ} (hM : 0 < M)
    {α : Fin M → Fin Q → Ω → ℂ} (h : IsUnitModulusSketchDist P α)
    {J : Matrix (Fin Q) (Fin Q) ℂ} (hH : J.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ¬ ((cAlpha 1 - 3 * t) * frobNorm (hollowPart J) ≤
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) ≤
        (1 + 3 * t) * frobNorm (hollowPart J))} <
      2 * Real.exp (-centeredSropConcConst * (M : ℝ) * min (t ^ 2) t) := by
  have hpsi2 (m : Fin M) (q : Fin Q) : psi2ENorm (α m q) P ≤ ENNReal.ofReal 1 := by
    rw [h.psi2ENorm_eq_one m q, ENNReal.ofReal_one]
  simpa using measureReal_centeredSropOp_l1_notMem_lt hM h le_rfl hpsi2 hH ht

end CenteredSROPConcentration

/-! ### 5. 4-Phase SLM Unit-Modulus Sketching Witness and Homogeneous $\psi_1$ Scaling Check -/

section SLMSketchWitness

/-- Finite sample space `(Fin M × Fin Q) → Fin 4` for independent 4-phase SLM configurations. -/
abbrev slmSampleSpace (Q M : ℕ) : Type := Fin M × Fin Q → Fin 4

/-- Uniform probability measure on the 4-phase alphabet `Fin 4`. -/
noncomputable def slmCoordMeasure : Measure (Fin 4) := (4 : ℝ≥0∞)⁻¹ • Measure.count

lemma slmCoordMeasure_def : slmCoordMeasure = (4 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- `slmCoordMeasure` is a probability measure on `Fin 4`. -/
instance instIsProbabilityMeasureSlmCoordMeasure : IsProbabilityMeasure slmCoordMeasure where
  measure_univ := by
    rw [slmCoordMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Product probability measure on `slmSampleSpace Q M` drawing all $(m, q)$ phases i.i.d.
uniformly from `Fin 4`. -/
noncomputable def slmMeasure (Q M : ℕ) : Measure (slmSampleSpace Q M) :=
  Measure.pi fun _ ↦ slmCoordMeasure

lemma slmMeasure_def (Q M : ℕ) :
    slmMeasure Q M = Measure.pi fun _ ↦ slmCoordMeasure := by rfl

/-- `slmMeasure Q M` is a probability measure for every $Q$ and $M$. -/
instance instIsProbabilityMeasureSlmMeasure (Q M : ℕ) :
    IsProbabilityMeasure (slmMeasure Q M) := by
  rw [slmMeasure_def]; infer_instance

/-- The four unit-modulus quadrature phases $(1, \mathrm{i}, -1, -\mathrm{i})$ on `Fin 4`. -/
noncomputable def slmPhaseVal : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

lemma slmPhaseVal_def : slmPhaseVal = ![1, Complex.I, -1, -Complex.I] := by rfl

@[simp] lemma norm_slmPhaseVal (k : Fin 4) : ‖slmPhaseVal k‖ = 1 := by
  fin_cases k <;> simp [slmPhaseVal]

/-- Coordinatewise 4-phase SLM sketching family $\alpha_{mq}(\omega) \in \{1, \mathrm{i}, -1,
-\mathrm{i}\}$. -/
noncomputable def slmSketch (Q M : ℕ) (m : Fin M) (q : Fin Q) (ω : slmSampleSpace Q M) : ℂ :=
  slmPhaseVal (ω (m, q))

lemma slmSketch_def (Q M : ℕ) (m : Fin M) (q : Fin Q) (ω : slmSampleSpace Q M) :
    slmSketch Q M m q ω = slmPhaseVal (ω (m, q)) := by rfl

@[simp] lemma norm_slmSketch (Q M : ℕ) (m : Fin M) (q : Fin Q) (ω : slmSampleSpace Q M) :
    ‖slmSketch Q M m q ω‖ = 1 := norm_slmPhaseVal (ω (m, q))

private lemma integral_slmCoordMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 4 → E) :
    ∫ k, f k ∂slmCoordMeasure = (4 : ℝ)⁻¹ • ∑ k : Fin 4, f k := by
  rw [slmCoordMeasure_def, integral_smul_measure, integral_fintype (.of_finite)]
  simp [Measure.real]

/-- The 4-phase SLM sketching family `slmSketch Q M` satisfies `IsUnitModulusSketchDist` under
`slmMeasure Q M` for all dimensions $Q, M \in \mathbb{N}$. -/
theorem isUnitModulusSketchDist_slmSketch (Q M : ℕ) :
    IsUnitModulusSketchDist (slmMeasure Q M) (slmSketch Q M) := by
  have hmeas (m : Fin M) (q : Fin Q) : Measurable (slmSketch Q M m q) :=
    (measurable_of_finite slmPhaseVal).comp (measurable_pi_apply (m, q))
  have hmp (m : Fin M) (q : Fin Q) :
      MeasurePreserving (fun ω : slmSampleSpace Q M ↦ ω (m, q)) (slmMeasure Q M)
        slmCoordMeasure := by
    rw [slmMeasure_def]
    exact measurePreserving_eval (fun _ : Fin M × Fin Q ↦ slmCoordMeasure) (m, q)
  refine
    { indep := by
        rw [slmMeasure_def]
        exact iIndepFun_pi (X := fun _ : Fin M × Fin Q ↦ slmPhaseVal)
          fun _ ↦ (measurable_of_finite slmPhaseVal).aemeasurable
      integrable := fun m q ↦ Integrable.of_bound (hmeas m q).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by simp)
      integrable_sq := fun m q ↦ Integrable.of_bound
        ((hmeas m q).pow_const 2).aestronglyMeasurable 1 (.of_forall fun ω ↦ by simp)
      integrable_norm_sq := fun m q ↦ by simp
      integrable_norm_four := fun m q ↦ by simp
      mean_zero := fun m q ↦ by
        have hmap := integral_map (measurable_pi_apply (m, q)).aemeasurable
          (measurable_of_finite slmPhaseVal).aestronglyMeasurable (μ := slmMeasure Q M)
        rw [(hmp m q).map_eq] at hmap
        simp_rw [slmSketch_def]
        rw [← hmap, integral_slmCoordMeasure, Fin.sum_univ_four]
        simp [slmPhaseVal]
      sq_mean_zero := fun m q ↦ by
        have hmap := integral_map (measurable_pi_apply (m, q)).aemeasurable
          (measurable_of_finite fun k ↦ slmPhaseVal k ^ 2).aestronglyMeasurable
          (μ := slmMeasure Q M)
        rw [(hmp m q).map_eq] at hmap
        change ∫ ω, (fun k ↦ slmPhaseVal k ^ 2) (ω (m, q)) ∂(slmMeasure Q M) = 0
        rw [← hmap, integral_slmCoordMeasure, Fin.sum_univ_four]
        simp [slmPhaseVal]
      second_moment := fun m q ↦ by simp
      fourth_moment := fun m q ↦ by simp
      ae_norm_eq_one := fun m q ↦ .of_forall fun ω ↦ norm_slmSketch Q M m q ω }

/-- Under the 4-phase unit-modulus SLM sketch on $Q = 2$ cores ($\kappa = 1$), there exists a
hollow Hermitian matrix $I$ whose SROP measurement violates the unscaled bound
$\|\mathcal{A}_0(I)\|_{\psi_1} \le \kappa^2$, demonstrating the necessity of the homogeneous
factor $\|I\|_F$ in `psi1ENorm_sropOp_le`. -/
theorem exists_psi1ENorm_sropOp_gt_kappa_sq :
    IsUnitModulusSketchDist (slmMeasure 2 1) (slmSketch 2 1) ∧
      (∀ m q, psi2ENorm (slmSketch 2 1 m q) (slmMeasure 2 1) ≤ ENNReal.ofReal 1) ∧
      ∃ I : Matrix (Fin 2) (Fin 2) ℂ,
        I.IsHermitian ∧ IsHollow I ∧
        ENNReal.ofReal ((1 : ℝ) ^ 2) <
          psi1ENorm (fun ω ↦ sropOp (fun m' q ↦ slmSketch 2 1 m' q ω) I 0) (slmMeasure 2 1) := by
  have hslm := isUnitModulusSketchDist_slmSketch 2 1
  have hpsi2 (m : Fin 1) (q : Fin 2) :
      psi2ENorm (slmSketch 2 1 m q) (slmMeasure 2 1) ≤ ENNReal.ofReal 1 := by
    rw [hslm.psi2ENorm_eq_one m q, ENNReal.ofReal_one]
  refine ⟨hslm, hpsi2, ?_⟩
  let I : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun j k ↦ if j = k then 0 else 2
  have hH : I.IsHermitian := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [I]
  have hHol : IsHollow I := isHollow_iff.mpr fun q ↦ by simp [I]
  refine ⟨I, hH, hHol, ?_⟩
  let g : Fin 4 × Fin 4 → ℝ := fun p ↦
    |4 * (star (slmPhaseVal p.1) * slmPhaseVal p.2).re|
  have hpt (ω : slmSampleSpace 2 1) :
      ‖sropOp (fun m' q ↦ slmSketch 2 1 m' q ω) I 0‖ = g (ω (0, 0), ω (0, 1)) := by
    rw [Real.norm_eq_abs, sropOp_apply_eq_re_dotProduct]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, slmSketch_def, I,
      Matrix.of_apply, ↓reduceIte, h01, h10, zero_mul, zero_add, add_zero, g]
    have hconj : (star (slmPhaseVal (ω (0, 1))) * (2 * slmPhaseVal (ω (0, 0)))).re =
        2 * (star (slmPhaseVal (ω (0, 0))) * slmPhaseVal (ω (0, 1))).re := by
      have hc : star (star (slmPhaseVal (ω (0, 0))) * slmPhaseVal (ω (0, 1))) =
          star (slmPhaseVal (ω (0, 1))) * slmPhaseVal (ω (0, 0)) := by simp [mul_comm]
      have hre : (star (slmPhaseVal (ω (0, 1))) * slmPhaseVal (ω (0, 0))).re =
          (star (slmPhaseVal (ω (0, 0))) * slmPhaseVal (ω (0, 1))).re := by
        rw [← hc, Complex.star_def, Complex.conj_re]
      calc (star (slmPhaseVal (ω (0, 1))) * (2 * slmPhaseVal (ω (0, 0)))).re
          = (2 * (star (slmPhaseVal (ω (0, 1))) * slmPhaseVal (ω (0, 0)))).re := by ring_nf
        _ = 2 * (star (slmPhaseVal (ω (0, 0))) * slmPhaseVal (ω (0, 1))).re := by
            rw [← hre]; simp [Complex.mul_re]
    have hfirst : (star (slmPhaseVal (ω (0, 0))) * (2 * slmPhaseVal (ω (0, 1)))).re =
        2 * (star (slmPhaseVal (ω (0, 0))) * slmPhaseVal (ω (0, 1))).re := by
      rw [show star (slmPhaseVal (ω (0, 0))) * (2 * slmPhaseVal (ω (0, 1))) =
        2 * (star (slmPhaseVal (ω (0, 0))) * slmPhaseVal (ω (0, 1))) by ring]
      simp [Complex.mul_re]
    rw [Complex.add_re, hfirst, hconj]; ring_nf
  have hmp_pair : MeasurePreserving (fun ω : slmSampleSpace 2 1 ↦ (ω (0, 0), ω (0, 1)))
      (slmMeasure 2 1) (slmCoordMeasure.prod slmCoordMeasure) := by
    rw [slmMeasure_def]
    exact TauCeti.measurePreserving_eval_pair
      (fun _ : Fin 1 × Fin 2 ↦ slmCoordMeasure) (by decide)
  have hint_val : ∫ ω, ‖sropOp (fun m' q ↦ slmSketch 2 1 m' q ω) I 0‖ ∂(slmMeasure 2 1) = 2 := by
    simp_rw [hpt]
    have hmap := integral_map
      ((measurable_pi_apply (0, 0)).prodMk (measurable_pi_apply (0, 1))).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable (μ := slmMeasure 2 1)
    rw [hmp_pair.map_eq] at hmap
    rw [← hmap, integral_prod _ (Integrable.of_bound (measurable_of_finite g).aestronglyMeasurable
      4 (.of_forall fun p ↦ by
        dsimp [g]
        rw [abs_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        exact mul_le_of_le_one_right (by norm_num)
          ((Complex.abs_re_le_norm _).trans_eq (by simp))))]
    simp_rw [integral_slmCoordMeasure, smul_eq_mul, Fin.sum_univ_four]
    simp [g, slmPhaseVal]
    norm_num
  calc ENNReal.ofReal ((1 : ℝ) ^ 2)
      < ENNReal.ofReal 2 := ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    _ = ENNReal.ofReal
          (∫ ω, ‖sropOp (fun m' q ↦ slmSketch 2 1 m' q ω) I 0‖ ∂(slmMeasure 2 1)) := by
        rw [hint_val]
    _ ≤ psi1ENorm (fun ω ↦ sropOp (fun m' q ↦ slmSketch 2 1 m' q ω) I 0) (slmMeasure 2 1) :=
        enorm_integral_norm_le_psi1ENorm _ _

end SLMSketchWitness

end Papers.arxiv_2306_12698
