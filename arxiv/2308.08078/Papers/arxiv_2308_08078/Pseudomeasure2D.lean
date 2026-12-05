module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Existence and analyticity of solutions of the
   Kuramoto-Sivashinsky equation with singular data", arXiv:2308.08078,
   https://arxiv.org/abs/2308.08078, DOI: https://doi.org/10.1017/prm.2024.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08078.PseudomeasureLinear

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# 2D Pseudomeasure Existence for Kuramoto-Sivashinsky

This module formalizes Section 4.3 and Theorem 7 of Ambrose--Lopes Filho--Nussenzveig Lopes
(`arXiv:2308.08078`), together with their exponentially weighted generalization for arbitrary
admissible weights `W : KSWeight L T` on `SpaceTimePMX 2 T (1 - p) (2 + p)` with `0 < p < 1/2`.

## Main declarations

* `ksWeightedBilinPMX_2D`: continuous bilinear weighted Duhamel operator `B_W` on
  `SpaceTimePMX 2 T (1 - p) (2 + p)` for `0 < p < 1 / 2`.
* `normPM_ksWeightedBilinPMX_2D_le`, `normX_ksWeightedBilinPMX_2D_le`,
  `norm_ksWeightedBilinPMX_2D_le`, `opNorm_ksWeightedBilinPMX_2D_le`: exact `\mathcal{PM}^{1-p}`
  and `\mathcal{X}^{2+p}` bilinear bounds \eqref{BFGPM1lessp} and \eqref{BFGX2andp2}.
* `ksWeightedSolPMX_2D_exists`, `ksWeightedSolPMX_2D_mild`: weighted small-data fixed-point
  existence and unweighting to a mild Kuramoto-Sivashinsky solution for arbitrary `W`.
* `n2_pseudomeasure_theorem`: **Theorem 7**.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2308_08078

open Fourier

/-! ### 1. `X^{m₂}` Space-Time Sum Helpers and 2D Pointwise Frequency-Ratio Bounds -/

private def pmxXTerm {n : ℕ} {T : ℝ≥0∞} {m₁ : ℝ} (m₂ : ℝ)
    (F : SpaceTimePMX n T m₁ m₂) (k : Fin n → ℤ) (s : ℝ) : ℝ :=
  freqWeight m₂ k * ‖fourierCoeffDist (F s.toNNReal) k‖

private def pmxXSum {n : ℕ} {T : ℝ≥0∞} {m₁ : ℝ} (m₂ : ℝ)
    (F : SpaceTimePMX n T m₁ m₂) (s : ℝ) : ℝ :=
  ∑' k : Fin n → ℤ, pmxXTerm m₂ F k s

private theorem pmxXTerm_nonneg {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) (k : Fin n → ℤ) (s : ℝ) : 0 ≤ pmxXTerm m₂ F k s :=
  mul_nonneg (freqWeight_nonneg m₂ k) (norm_nonneg _)

private theorem pmxXSum_nonneg {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) (s : ℝ) : 0 ≤ pmxXSum m₂ F s :=
  tsum_nonneg fun k ↦ pmxXTerm_nonneg F k s

private theorem pmxXTerm_ennreal_aemeas {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) (k : Fin n → ℤ) :
    AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (pmxXTerm m₂ F k s))
      (volume.restrict (timeIoo T)) := by
  have hmF : AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F s.toNNReal) k)
      (volume.restrict (timeIoo T)) := by
    simpa only [SpaceTimePMX.toFun_eq_coe] using F.meas k
  exact (hmF.norm.const_mul (freqWeight m₂ k)).aemeasurable.ennreal_ofReal

private theorem pmxXTerm_lintegral_eq {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) (k : Fin n → ℤ) :
    (∫⁻ s in timeIoo T, ENNReal.ofReal (pmxXTerm m₂ F k s)) =
      ENNReal.ofReal
        (freqWeight m₂ k * ∫ s in timeIoo T, ‖fourierCoeffDist (F s.toNNReal) k‖) := by
  have hm_int : IntegrableOn (fun s : ℝ ↦ ‖fourierCoeffDist (F s.toNNReal) k‖)
      (timeIoo T) volume := by
    simpa only [SpaceTimePMX.toFun_eq_coe] using ((memX_def T m₂ _).1 F.mem_X).1 k
  have h1 : (fun s : ℝ ↦ ENNReal.ofReal (pmxXTerm m₂ F k s)) = fun s : ℝ ↦
      ENNReal.ofReal (freqWeight m₂ k) * ‖fourierCoeffDist (F s.toNNReal) k‖ₑ := by
    ext s; dsimp only [pmxXTerm]
    rw [ENNReal.ofReal_mul (freqWeight_nonneg m₂ k), ofReal_norm]
  rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (freqWeight_nonneg m₂ k)]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hm_int (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  congr 1; ext s; rw [ofReal_norm]

private theorem pmxXTerm_tsum_lintegral_eq {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) :
    (∫⁻ s in timeIoo T, ∑' k : Fin n → ℤ, ENNReal.ofReal (pmxXTerm m₂ F k s)) =
      ENNReal.ofReal (normX T m₂ F.toFun) := by
  rw [lintegral_tsum (pmxXTerm_ennreal_aemeas F)]
  simp_rw [pmxXTerm_lintegral_eq]
  have hXsum : Summable fun k : Fin n → ℤ ↦
      freqWeight m₂ k * ∫ s in timeIoo T, ‖fourierCoeffDist (F s.toNNReal) k‖ := by
    simpa only [SpaceTimePMX.toFun_eq_coe] using ((memX_def T m₂ _).1 F.mem_X).2
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _)) hXsum,
    normX_def]
  simp [SpaceTimePMX.toFun_eq_coe]

private theorem summable_ofReal_of_tsum_ne_top' {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hne : (∑' i : ι, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f := by
  let g : ι → ℝ≥0 := fun i ↦ Real.toNNReal (f i)
  have hcoe : (∑' i : ι, (g i : ℝ≥0∞)) ≠ ⊤ := by simpa only [g, ENNReal.ofReal] using hne
  exact (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hcoe)).congr fun i ↦
    Real.coe_toNNReal (f i) (hf i)

private theorem pmxXSum_ae_summable {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) :
    ∀ᵐ s ∂volume.restrict (timeIoo T), Summable fun k : Fin n → ℤ ↦ pmxXTerm m₂ F k s := by
  have htsum_lt_top : ∀ᵐ s ∂volume.restrict (timeIoo T),
      (∑' k : Fin n → ℤ, ENNReal.ofReal (pmxXTerm m₂ F k s)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum (pmxXTerm_ennreal_aemeas F))
      ((pmxXTerm_tsum_lintegral_eq F) ▸ ENNReal.ofReal_lt_top.ne)
  filter_upwards [htsum_lt_top] with s hs
  exact summable_ofReal_of_tsum_ne_top' (fun k ↦ pmxXTerm_nonneg F k s) hs.ne

private theorem pmxXSum_aestronglyMeasurable {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) :
    AEStronglyMeasurable (pmxXSum m₂ F) (volume.restrict (timeIoo T)) := by
  have hterm : ∀ k : Fin n → ℤ, AEStronglyMeasurable (fun s : ℝ ↦ pmxXTerm m₂ F k s)
      (volume.restrict (timeIoo T)) := fun k ↦ by
    have hmF : AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F s.toNNReal) k)
        (volume.restrict (timeIoo T)) := by
      simpa only [SpaceTimePMX.toFun_eq_coe] using F.meas k
    exact hmF.norm.const_mul (freqWeight m₂ k)
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin n → ℤ)
  let sFin : ℕ → Finset (Fin n → ℤ) := fun N ↦ (Finset.range N).image e
  have hs_tendsto : Tendsto sFin atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro A
    choose idx hidx using fun k (_ : k ∈ A) ↦ he k
    refine ⟨(A.attach.sup fun x ↦ idx x.1 x.2) + 1, fun N hN k hk ↦ Finset.mem_image.2 ?_⟩
    have hle : idx k hk ≤ A.attach.sup fun x ↦ idx x.1 x.2 :=
      Finset.le_sup (f := fun x : {x // x ∈ A} ↦ idx x.1 x.2) (Finset.mem_attach A ⟨k, hk⟩)
    exact ⟨idx k hk, Finset.mem_range.2 (by omega), hidx k hk⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N s ↦ ∑ k ∈ sFin N, pmxXTerm m₂ F k s)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hterm k) ?_
  filter_upwards [pmxXSum_ae_summable F] with s hs
  exact hs.hasSum.comp hs_tendsto

private theorem pmxXSum_lintegral_eq {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) :
    (∫⁻ s in timeIoo T, ENNReal.ofReal (pmxXSum m₂ F s)) =
      ENNReal.ofReal (normX T m₂ F.toFun) := by
  rw [← pmxXTerm_tsum_lintegral_eq F]
  refine lintegral_congr_ae ?_
  filter_upwards [pmxXSum_ae_summable F] with s hs
  exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pmxXTerm_nonneg F k s) hs

private theorem pmxXSum_integrableOn {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) :
    IntegrableOn (pmxXSum m₂ F) (timeIoo T) volume := by
  refine ⟨pmxXSum_aestronglyMeasurable F, ?_⟩
  change (∫⁻ s in timeIoo T, ‖pmxXSum m₂ F s‖ₑ) < ⊤
  have heq : (∫⁻ s in timeIoo T, ‖pmxXSum m₂ F s‖ₑ) =
      ∫⁻ s in timeIoo T, ENNReal.ofReal (pmxXSum m₂ F s) :=
    lintegral_congr fun s ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (pmxXSum_nonneg F s)]
  rw [heq, pmxXSum_lintegral_eq F]
  exact ENNReal.ofReal_lt_top

private theorem pmxXSum_integral_eq {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) :
    (∫ s in timeIoo T, pmxXSum m₂ F s) = normX T m₂ F.toFun := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun s ↦ pmxXSum_nonneg F s)
      (normX_nonneg T m₂ F.toFun),
    ofReal_integral_eq_lintegral_ofReal (pmxXSum_integrableOn F)
      (Eventually.of_forall fun s ↦ pmxXSum_nonneg F s)]
  exact pmxXSum_lintegral_eq F

private theorem intVec_norm_triangle {n : ℕ} (k j : Fin n → ℤ) :
    ‖intVec k‖ ≤ ‖intVec (k - j)‖ + ‖intVec j‖ := by
  have hvec : intVec k = intVec (k - j) + intVec j := by rw [← intVec_add, sub_add_cancel]
  exact hvec ▸ norm_add_le (intVec (k - j)) (intVec j)

private theorem norm_ksWeightedNonlinTerm_PM_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p))
    (s : NNReal) {k : Fin 2 → ℤ} (hk : k ≠ 0) (j : Fin 2 → ℤ) :
    ‖intVec k‖ ^ (1 - p) * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖ ≤
      2 ^ p * ksScaleMax L *
        (normPM (1 - p) G.toFun * (freqWeight (2 + p) (k - j) *
            ‖fourierCoeffDist (F s) (k - j)‖) +
          normPM (1 - p) F.toFun * (freqWeight (2 + p) j * ‖fourierCoeffDist (G s) j‖)) := by
  have hsc : 0 ≤ ksScaleMax L := (ksScaleMax_pos hL).le
  have hC0 : 0 ≤ 2 ^ p * ksScaleMax L := by positivity
  by_cases hj : j = 0
  · subst hj; simp only [ksWeightedNonlinTerm_zero_right, norm_zero, mul_zero]
    exact mul_nonneg hC0 (add_nonneg
      (mul_nonneg (normPM_nonneg _ _) (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _)))
      (mul_nonneg (normPM_nonneg _ _) (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))))
  by_cases hkj : k = j
  · subst hkj; simp only [ksWeightedNonlinTerm_self, norm_zero, mul_zero]
    exact mul_nonneg hC0 (add_nonneg
      (mul_nonneg (normPM_nonneg _ _) (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _)))
      (mul_nonneg (normPM_nonneg _ _) (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))))
  have hkj_ne : k - j ≠ 0 := sub_ne_zero.2 hkj
  have hk_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  have hj_pos : 0 < ‖intVec j‖ := norm_intVec_pos_of_ne_zero hj
  have hkj_pos : 0 < ‖intVec (k - j)‖ := norm_intVec_pos_of_ne_zero hkj_ne
  have hk_split : ‖intVec k‖ ^ (1 - p) ≤
      ‖intVec k‖ ^ (-p) * (‖intVec (k - j)‖ + ‖intVec j‖) := by
    rw [sub_eq_neg_add, Real.rpow_add hk_pos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (intVec_norm_triangle k j) (Real.rpow_nonneg hk_pos.le _)
  have hsplit : ‖intVec k‖ ^ (1 - p) * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖ ≤
      ksScaleMax L * (‖intVec k‖ ^ (-p) * ‖intVec (k - j)‖) *
          (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) +
        ksScaleMax L * (‖intVec k‖ ^ (-p) * ‖intVec j‖) *
          (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) := by
    have hbase := mul_le_mul_of_nonneg_left (norm_ksWeightedNonlinTerm_le hL W s (F s) (G s) k j)
      (Real.rpow_nonneg hk_pos.le (1 - p))
    exact hbase.trans ((mul_le_mul_of_nonneg_right hk_split (by positivity)).trans_eq (by ring))
  have hkp_ne : ‖intVec k‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hk_pos p).ne'
  have hjp_ne : ‖intVec j‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hj_pos p).ne'
  have hkjp_ne : ‖intVec (k - j)‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hkj_pos p).ne'
  have hA :
      ksScaleMax L * (‖intVec k‖ ^ (-p) * ‖intVec (k - j)‖) *
          (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) ≤
        2 ^ p * ksScaleMax L * (normPM (1 - p) G.toFun *
          (freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F s) (k - j)‖)) := by
    have heq :
        ksScaleMax L * (‖intVec k‖ ^ (-p) * ‖intVec (k - j)‖) *
            (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
            (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) =
          ksScaleMax L * (‖intVec j‖ ^ p / (‖intVec k‖ ^ p * ‖intVec (k - j)‖ ^ p)) *
            (‖intVec j‖ ^ (1 - p) * ‖fourierCoeffDist (G s) j‖) *
            (freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F s) (k - j)‖) := by
      rw [freqWeight_of_ne_zero (2 + p) hkj_ne, Real.rpow_neg hk_pos.le p,
        Real.rpow_sub hj_pos, Real.rpow_one, Real.rpow_add hkj_pos, Real.rpow_two]; field_simp
    rw [heq]
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left
        (elementaryBoundsThreeFactors_right hp0 hk hj hkj) hsc)
      (SpaceTimePMX.rpow_mul_norm_le_normPM G s hj) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hm1
      (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))).trans_eq (by ring)
  have hB :
      ksScaleMax L * (‖intVec k‖ ^ (-p) * ‖intVec j‖) *
          (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) ≤
        2 ^ p * ksScaleMax L * (normPM (1 - p) F.toFun *
          (freqWeight (2 + p) j * ‖fourierCoeffDist (G s) j‖)) := by
    have heq :
        ksScaleMax L * (‖intVec k‖ ^ (-p) * ‖intVec j‖) *
            (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
            (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) =
          ksScaleMax L * (‖intVec (k - j)‖ ^ p / (‖intVec k‖ ^ p * ‖intVec j‖ ^ p)) *
            (‖intVec (k - j)‖ ^ (1 - p) * ‖fourierCoeffDist (F s) (k - j)‖) *
            (freqWeight (2 + p) j * ‖fourierCoeffDist (G s) j‖) := by
      rw [freqWeight_of_ne_zero (2 + p) hj, Real.rpow_neg hk_pos.le p,
        Real.rpow_sub hkj_pos, Real.rpow_one, Real.rpow_add hj_pos, Real.rpow_two]; field_simp
    rw [heq]
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left
        (elementaryBoundsThreeFactors_left hp0 hk hj hkj) hsc)
      (SpaceTimePMX.rpow_mul_norm_le_normPM F s hkj_ne) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hm1
      (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))).trans_eq (by ring)
  linarith

private theorem norm_ksWeightedNonlinTerm_X_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p))
    (s : NNReal) {k : Fin 2 → ℤ} (hk : k ≠ 0) (j : Fin 2 → ℤ) :
    ‖intVec k‖ ^ (2 + p) * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖ ≤
      2 ^ p * ksScaleMax L * ‖intVec k‖ ^ (1 + 2 * p) *
        (normPM (1 - p) G.toFun * (freqWeight (2 + p) (k - j) *
            ‖fourierCoeffDist (F s) (k - j)‖) +
          normPM (1 - p) F.toFun * (freqWeight (2 + p) j * ‖fourierCoeffDist (G s) j‖)) := by
  have hsc : 0 ≤ ksScaleMax L := (ksScaleMax_pos hL).le
  have hk_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  have hC0 : 0 ≤ 2 ^ p * ksScaleMax L * ‖intVec k‖ ^ (1 + 2 * p) := by positivity
  by_cases hj : j = 0
  · subst hj; simp only [ksWeightedNonlinTerm_zero_right, norm_zero, mul_zero]
    exact mul_nonneg hC0 (add_nonneg
      (mul_nonneg (normPM_nonneg _ _) (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _)))
      (mul_nonneg (normPM_nonneg _ _) (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))))
  by_cases hkj : k = j
  · subst hkj; simp only [ksWeightedNonlinTerm_self, norm_zero, mul_zero]
    exact mul_nonneg hC0 (add_nonneg
      (mul_nonneg (normPM_nonneg _ _) (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _)))
      (mul_nonneg (normPM_nonneg _ _) (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))))
  have hkj_ne : k - j ≠ 0 := sub_ne_zero.2 hkj
  have hj_pos : 0 < ‖intVec j‖ := norm_intVec_pos_of_ne_zero hj
  have hkj_pos : 0 < ‖intVec (k - j)‖ := norm_intVec_pos_of_ne_zero hkj_ne
  have hk_split : ‖intVec k‖ ^ (2 + p) ≤
      ‖intVec k‖ ^ (1 + p) * (‖intVec (k - j)‖ + ‖intVec j‖) := by
    rw [show (2 + p : ℝ) = (1 + p) + 1 by ring, Real.rpow_add hk_pos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (intVec_norm_triangle k j) (Real.rpow_nonneg hk_pos.le _)
  have hsplit : ‖intVec k‖ ^ (2 + p) * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖ ≤
      ksScaleMax L * (‖intVec k‖ ^ (1 + p) * ‖intVec (k - j)‖) *
          (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) +
        ksScaleMax L * (‖intVec k‖ ^ (1 + p) * ‖intVec j‖) *
          (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) := by
    have hbase := mul_le_mul_of_nonneg_left (norm_ksWeightedNonlinTerm_le hL W s (F s) (G s) k j)
      (Real.rpow_nonneg hk_pos.le (2 + p))
    exact hbase.trans ((mul_le_mul_of_nonneg_right hk_split (by positivity)).trans_eq (by ring))
  have hpow_k2p : ‖intVec k‖ ^ (1 + 2 * p) = ‖intVec k‖ ^ (1 + p) * ‖intVec k‖ ^ p := by
    rw [show (1 + 2 * p : ℝ) = (1 + p) + p by ring, Real.rpow_add hk_pos]
  have hjp_ne : ‖intVec j‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hj_pos p).ne'
  have hkjp_ne : ‖intVec (k - j)‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hkj_pos p).ne'
  let c : ℝ := ksScaleMax L * ‖intVec k‖ ^ (1 + p)
  have hc : 0 ≤ c := by positivity
  have hA :
      ksScaleMax L * (‖intVec k‖ ^ (1 + p) * ‖intVec (k - j)‖) *
          (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) ≤
        2 ^ p * ksScaleMax L * ‖intVec k‖ ^ (1 + 2 * p) * (normPM (1 - p) G.toFun *
          (freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F s) (k - j)‖)) := by
    have heq :
        ksScaleMax L * (‖intVec k‖ ^ (1 + p) * ‖intVec (k - j)‖) *
            (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
            (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) =
          c * (‖intVec j‖ ^ p / ‖intVec (k - j)‖ ^ p) *
            (‖intVec j‖ ^ (1 - p) * ‖fourierCoeffDist (G s) j‖) *
            (freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F s) (k - j)‖) := by
      dsimp only [c]
      rw [freqWeight_of_ne_zero (2 + p) hkj_ne, Real.rpow_sub hj_pos, Real.rpow_one,
        Real.rpow_add hkj_pos, Real.rpow_two]; field_simp
    rw [heq]
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left
        (elementaryEstimateTwoFactors_right hp0 hk hkj) hc)
      (SpaceTimePMX.rpow_mul_norm_le_normPM G s hj) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hm1
      (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))).trans_eq
      (by dsimp only [c]; rw [hpow_k2p]; ring)
  have hB :
      ksScaleMax L * (‖intVec k‖ ^ (1 + p) * ‖intVec j‖) *
          (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) ≤
        2 ^ p * ksScaleMax L * ‖intVec k‖ ^ (1 + 2 * p) * (normPM (1 - p) F.toFun *
          (freqWeight (2 + p) j * ‖fourierCoeffDist (G s) j‖)) := by
    have heq :
        ksScaleMax L * (‖intVec k‖ ^ (1 + p) * ‖intVec j‖) *
            (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
            (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖) =
          c * (‖intVec (k - j)‖ ^ p / ‖intVec j‖ ^ p) *
            (‖intVec (k - j)‖ ^ (1 - p) * ‖fourierCoeffDist (F s) (k - j)‖) *
            (freqWeight (2 + p) j * ‖fourierCoeffDist (G s) j‖) := by
      dsimp only [c]; rw [freqWeight_of_ne_zero (2 + p) hj, Real.rpow_sub hkj_pos, Real.rpow_one,
        Real.rpow_add hj_pos, Real.rpow_two]; field_simp
    rw [heq]
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left
        (elementaryEstimateTwoFactors_left hp0 hk hj) hc)
      (SpaceTimePMX.rpow_mul_norm_le_normPM F s hkj_ne) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hm1
      (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))).trans_eq
      (by dsimp only [c]; rw [hpow_k2p]; ring)
  linarith

/-! ### 2. A.e. Summability, Duhamel Integrability, and Bilinear Estimates -/

private theorem summable_ksWeightedNonlinTerm_2D_of {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) {s : ℝ}
    (hF : Summable fun j : Fin 2 → ℤ ↦ pmxXTerm (2 + p) F j s)
    (hG : Summable fun j : Fin 2 → ℤ ↦ pmxXTerm (2 + p) G j s)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    Summable fun j : Fin 2 → ℤ ↦
      ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j := by
  have hk_pow : 0 < ‖intVec k‖ ^ (1 - p) :=
    Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) _
  have hrhs_sum : Summable fun j : Fin 2 → ℤ ↦
      (‖intVec k‖ ^ (1 - p))⁻¹ * (2 ^ p * ksScaleMax L *
        (normPM (1 - p) G.toFun * pmxXTerm (2 + p) F (k - j) s +
          normPM (1 - p) F.toFun * pmxXTerm (2 + p) G j s)) :=
    ((((Equiv.subLeft k).summable_iff.2 hF).mul_left (normPM (1 - p) G.toFun)).add
      (hG.mul_left (normPM (1 - p) F.toFun))).mul_left (2 ^ p * ksScaleMax L) |>.mul_left _
  refine Summable.of_norm_bounded hrhs_sum fun j ↦ ?_
  rw [le_inv_mul_iff₀' hk_pow, mul_comm]
  simpa only [pmxXTerm] using norm_ksWeightedNonlinTerm_PM_2D_le hL W hp0 F G s.toNNReal hk j

private theorem ae_summable_ksWeightedNonlinTerm_2D {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) :
    ∀ᵐ s ∂volume.restrict (timeIoo T), ∀ k : Fin 2 → ℤ, k ≠ 0 →
      Summable fun j : Fin 2 → ℤ ↦
        ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j := by
  filter_upwards [pmxXSum_ae_summable F, pmxXSum_ae_summable G] with s hF hG k hk
  exact summable_ksWeightedNonlinTerm_2D_of hL W hp0 F G hF hG hk

private theorem norm_ksWeightedNonlinCoeff_split_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) {s : ℝ}
    (hF : Summable fun j : Fin 2 → ℤ ↦ pmxXTerm (2 + p) F j s)
    (hG : Summable fun j : Fin 2 → ℤ ↦ pmxXTerm (2 + p) G j s)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) (r Ck : ℝ) (hr : 0 ≤ ‖intVec k‖ ^ r)
    (hpt : ∀ j : Fin 2 → ℤ, ‖intVec k‖ ^ r *
      ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ ≤
        Ck * (normPM (1 - p) G.toFun * pmxXTerm (2 + p) F (k - j) s +
          normPM (1 - p) F.toFun * pmxXTerm (2 + p) G j s)) :
    ‖intVec k‖ ^ r *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ ≤
      Ck * (normPM (1 - p) G.toFun * pmxXSum (2 + p) F s +
        normPM (1 - p) F.toFun * pmxXSum (2 + p) G s) := by
  have hsum := summable_ksWeightedNonlinTerm_2D_of hL W hp0 F G hF hG hk
  have hF_shift : Summable fun j : Fin 2 → ℤ ↦ pmxXTerm (2 + p) F (k - j) s :=
    (Equiv.subLeft k).summable_iff.2 hF
  have hrhs_sum : Summable fun j : Fin 2 → ℤ ↦
      Ck * (normPM (1 - p) G.toFun * pmxXTerm (2 + p) F (k - j) s +
        normPM (1 - p) F.toFun * pmxXTerm (2 + p) G j s) :=
    ((hF_shift.mul_left _).add (hG.mul_left _)).mul_left _
  have hshift : (∑' j : Fin 2 → ℤ, pmxXTerm (2 + p) F (k - j) s) = pmxXSum (2 + p) F s := by
    rw [pmxXSum]
    simpa only [Equiv.subLeft_apply] using
      (Equiv.subLeft k).tsum_eq (fun j ↦ pmxXTerm (2 + p) F j s)
  rw [ksWeightedNonlinCoeff_def]
  calc
    ‖intVec k‖ ^ r *
        ‖∑' j : Fin 2 → ℤ, ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖
      ≤ ∑' j : Fin 2 → ℤ, ‖intVec k‖ ^ r *
          ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum.norm) hr
    _ ≤ ∑' j : Fin 2 → ℤ, Ck * (normPM (1 - p) G.toFun * pmxXTerm (2 + p) F (k - j) s +
          normPM (1 - p) F.toFun * pmxXTerm (2 + p) G j s) :=
        (hsum.norm.mul_left _).tsum_le_tsum hpt hrhs_sum
    _ = _ := by
        rw [tsum_mul_left, (hF_shift.mul_left _).tsum_add (hG.mul_left _), tsum_mul_left,
          tsum_mul_left, hshift]
        rfl

private theorem norm_ksWeightedNonlinCoeff_PM_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) {s : ℝ}
    (hF : Summable fun j : Fin 2 → ℤ ↦ pmxXTerm (2 + p) F j s)
    (hG : Summable fun j : Fin 2 → ℤ ↦ pmxXTerm (2 + p) G j s)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    ‖intVec k‖ ^ (1 - p) *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ ≤
      2 ^ p * ksScaleMax L *
        (normPM (1 - p) G.toFun * pmxXSum (2 + p) F s +
          normPM (1 - p) F.toFun * pmxXSum (2 + p) G s) :=
  norm_ksWeightedNonlinCoeff_split_le hL W hp0 F G hF hG hk (1 - p) (2 ^ p * ksScaleMax L)
    (Real.rpow_nonneg (norm_nonneg _) _) (fun j ↦ by
      simpa only [pmxXTerm] using norm_ksWeightedNonlinTerm_PM_2D_le hL W hp0 F G s.toNNReal hk j)

private theorem norm_ksWeightedNonlinCoeff_X_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) {s : ℝ}
    (hF : Summable fun j : Fin 2 → ℤ ↦ pmxXTerm (2 + p) F j s)
    (hG : Summable fun j : Fin 2 → ℤ ↦ pmxXTerm (2 + p) G j s)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    ‖intVec k‖ ^ (2 + p) *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ ≤
      2 ^ p * ksScaleMax L * ‖intVec k‖ ^ (1 + 2 * p) *
        (normPM (1 - p) G.toFun * pmxXSum (2 + p) F s +
          normPM (1 - p) F.toFun * pmxXSum (2 + p) G s) :=
  norm_ksWeightedNonlinCoeff_split_le hL W hp0 F G hF hG hk (2 + p)
    (2 ^ p * ksScaleMax L * ‖intVec k‖ ^ (1 + 2 * p)) (Real.rpow_nonneg (norm_nonneg _) _)
    (fun j ↦ by
      simpa only [pmxXTerm] using norm_ksWeightedNonlinTerm_X_2D_le hL W hp0 F G s.toNNReal hk j)

private theorem aestronglyMeasurable_ksWeightedNonlinCoeff_2D {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    AEStronglyMeasurable (fun s : ℝ ↦
        ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k)
      (volume.restrict (timeIoo T)) := by
  refine aestronglyMeasurable_ksWeightedNonlinCoeff W
    (fun m ↦ by simpa only [SpaceTimePMX.toFun_eq_coe] using F.meas m)
    (fun m ↦ by simpa only [SpaceTimePMX.toFun_eq_coe] using G.meas m) k ?_
  filter_upwards [ae_summable_ksWeightedNonlinTerm_2D hL W hp0 F G] with s hs
  exact hs k hk

private theorem integrableOn_ksWeightedNonlinCoeff_2D {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    IntegrableOn (fun s : ℝ ↦
        ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k)
      (timeIoo T) volume := by
  have hk_pow : 0 < ‖intVec k‖ ^ (1 - p) :=
    Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) _
  let φ : ℝ → ℝ := fun s ↦ (‖intVec k‖ ^ (1 - p))⁻¹ * (2 ^ p * ksScaleMax L *
    (normPM (1 - p) G.toFun * pmxXSum (2 + p) F s +
      normPM (1 - p) F.toFun * pmxXSum (2 + p) G s))
  have hφ_int : IntegrableOn φ (timeIoo T) volume :=
    (((pmxXSum_integrableOn F).const_mul (normPM (1 - p) G.toFun)).add
      ((pmxXSum_integrableOn G).const_mul (normPM (1 - p) F.toFun))).const_mul _ |>.const_mul _
  refine hφ_int.mono' (aestronglyMeasurable_ksWeightedNonlinCoeff_2D hL W hp0 F G hk) ?_
  filter_upwards [pmxXSum_ae_summable F, pmxXSum_ae_summable G] with s hF hG
  dsimp only [φ]
  rw [le_inv_mul_iff₀' hk_pow, mul_comm]
  exact norm_ksWeightedNonlinCoeff_PM_2D_le hL W hp0 F G hF hG hk

private theorem integrableOn_ksWeightedDuhamelIntegrand_2D {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    IntegrableOn (ksWeightedDuhamelIntegrand W F.toFun G.toFun t k)
      (Ioo (0 : ℝ) (t : ℝ)) volume := by
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ timeIoo T := Ioo_subset_timeIoo ht
  have hint_c : IntegrableOn (fun s : ℝ ↦
      ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k)
      (Ioo (0 : ℝ) (t : ℝ)) volume :=
    (integrableOn_ksWeightedNonlinCoeff_2D hL W hp0 F G hk).mono_set hsub
  have hw : AEStronglyMeasurable (fun s : ℝ ↦
      ((Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ))
      (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) :=
    ((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp
      (((measurable_const.sub (W.w_measurable k)).sub
        ((measurable_const.sub measurable_id).mul_const (ksSymbol L k))))).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (ksWeightedDuhamelIntegrand W F.toFun G.toFun t k)
      (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) :=
    (hw.mul hint_c.aestronglyMeasurable).congr (Eventually.of_forall fun _ ↦ by
      simp [ksWeightedDuhamelIntegrand_def, SpaceTimePMX.toFun_eq_coe])
  refine (hint_c.norm.const_mul W.C₁).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hst : s.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal hs.2.le
  have hts : ((t : ℝ) - (s.toNNReal : ℝ)) = (t : ℝ) - s := by rw [Real.coe_toNNReal s hs.1.le]
  have hb := W.exp_bound hst ht k hk
  rw [hts] at hb
  rw [ksWeightedDuhamelIntegrand_def, SpaceTimePMX.toFun_eq_coe, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

private theorem normPM_X_cross_le {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F G : SpaceTimePMX n T m₁ m₂) :
    normPM m₁ G.toFun * normX T m₂ F.toFun + normPM m₁ F.toFun * normX T m₂ G.toFun ≤
      ‖F‖ * ‖G‖ := by
  have h1 := normPM_nonneg m₁ F.toFun; have h2 := normPM_nonneg m₁ G.toFun
  have h3 := normX_nonneg T m₂ F.toFun; have h4 := normX_nonneg T m₂ G.toFun
  rw [SpaceTimePMX.norm_def, SpaceTimePMX.norm_def]; nlinarith

private theorem normPM_ksWeightedBilinCoeff_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) (t : NNReal) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    ‖intVec k‖ ^ (1 - p) * ‖ksWeightedBilinCoeff W F.toFun G.toFun t k‖ ≤
      2 ^ p * W.C₁ * ksScaleMax L * ‖F‖ * ‖G‖ := by
  have hC0 : 0 ≤ 2 ^ p * W.C₁ * ksScaleMax L := by
    have := W.C₁_pos; have := (ksScaleMax_pos hL).le; positivity
  by_cases ht : T < (t : ℝ≥0∞)
  · simp only [ksWeightedBilinCoeff_def, hk, ht, or_true, ↓reduceIte, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hC0 (norm_nonneg F)) (norm_nonneg G)
  have hle : (t : ℝ≥0∞) ≤ T := not_lt.1 ht
  rw [ksWeightedBilinCoeff_eq_of_le W F.toFun G.toFun hle hk]
  have hint := integrableOn_ksWeightedDuhamelIntegrand_2D hL W hp0 F G hle hk
  have hk_nn : 0 ≤ ‖intVec k‖ ^ (1 - p) := Real.rpow_nonneg (norm_nonneg _) _
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ timeIoo T := Ioo_subset_timeIoo hle
  let Φ : ℝ → ℝ := fun s ↦ W.C₁ * (2 ^ p * ksScaleMax L *
    (normPM (1 - p) G.toFun * pmxXSum (2 + p) F s +
      normPM (1 - p) F.toFun * pmxXSum (2 + p) G s))
  have hΦ_intT : IntegrableOn Φ (timeIoo T) volume :=
    (((pmxXSum_integrableOn F).const_mul (normPM (1 - p) G.toFun)).add
      ((pmxXSum_integrableOn G).const_mul (normPM (1 - p) F.toFun))).const_mul _ |>.const_mul _
  have h_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
      ‖intVec k‖ ^ (1 - p) * ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s‖ ≤ Φ s := by
    have hF_ae := ae_mono (Measure.restrict_mono hsub le_rfl) (pmxXSum_ae_summable F)
    have hG_ae := ae_mono (Measure.restrict_mono hsub le_rfl) (pmxXSum_ae_summable G)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hF_ae, hG_ae] with s hs hF hG
    have hst : s.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal hs.2.le
    have hts : ((t : ℝ) - (s.toNNReal : ℝ)) = (t : ℝ) - s := by rw [Real.coe_toNNReal s hs.1.le]
    have hb := W.exp_bound hst hle k hk
    rw [hts] at hb
    have hnorm : ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s‖ ≤
        W.C₁ * ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ := by
      rw [ksWeightedDuhamelIntegrand_def, SpaceTimePMX.toFun_eq_coe, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    calc
      ‖intVec k‖ ^ (1 - p) * ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s‖
        ≤ W.C₁ * (‖intVec k‖ ^ (1 - p) *
            ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) := by
          nlinarith [mul_le_mul_of_nonneg_left hnorm hk_nn]
      _ ≤ Φ s := mul_le_mul_of_nonneg_left
          (norm_ksWeightedNonlinCoeff_PM_2D_le hL W hp0 F G hF hG hk) W.C₁_pos.le
  have hΦ_eq : (∫ s in timeIoo T, Φ s) = W.C₁ * (2 ^ p * ksScaleMax L *
      (normPM (1 - p) G.toFun * normX T (2 + p) F.toFun +
        normPM (1 - p) F.toFun * normX T (2 + p) G.toFun)) := by
    dsimp only [Φ]
    rw [integral_const_mul, integral_const_mul,
      integral_add ((pmxXSum_integrableOn F).const_mul _)
        ((pmxXSum_integrableOn G).const_mul _),
      integral_const_mul, integral_const_mul, pmxXSum_integral_eq F, pmxXSum_integral_eq G]
  calc
    ‖intVec k‖ ^ (1 - p) *
        ‖∫ s in Ioo (0 : ℝ) (t : ℝ), ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s‖
      ≤ ∫ s in Ioo (0 : ℝ) (t : ℝ),
          ‖intVec k‖ ^ (1 - p) * ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s‖ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hk_nn
    _ ≤ ∫ s in Ioo (0 : ℝ) (t : ℝ), Φ s :=
        integral_mono_ae (hint.norm.const_mul _) (hΦ_intT.mono_set hsub) h_ae
    _ ≤ ∫ s in timeIoo T, Φ s := setIntegral_mono_set hΦ_intT (Eventually.of_forall fun s ↦ by
        have := W.C₁_pos; have := (ksScaleMax_pos hL).le; have := pmxXSum_nonneg F s
        have := pmxXSum_nonneg G s; have := normPM_nonneg (1 - p) F.toFun
        have := normPM_nonneg (1 - p) G.toFun; positivity) (Eventually.of_forall hsub)
    _ ≤ 2 ^ p * W.C₁ * ksScaleMax L * ‖F‖ * ‖G‖ := by
        rw [hΦ_eq]; have hcross := normPM_X_cross_le F G
        have hsc : 0 ≤ 2 ^ p * ksScaleMax L := by have := (ksScaleMax_pos hL).le; positivity
        nlinarith [W.C₁_pos]

private theorem normX_ksWeightedBilinCoeff_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) :
    (∀ k : Fin 2 → ℤ, IntegrableOn
        (fun t : ℝ ↦ ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)
        (timeIoo T) volume) ∧
      (Summable fun k : Fin 2 → ℤ ↦ freqWeight (2 + p) k *
        ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) ∧
      (∑' k : Fin 2 → ℤ, freqWeight (2 + p) k *
          ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) ≤
        2 ^ p * ksScaleMax L * ksKernelSumConst hL W (1 + 2 * p) * ‖F‖ * ‖G‖ := by
  have hα : (1 + 2 * p) - 4 < -((2 : ℕ) : ℝ) := by norm_num; linarith
  have hker_pos : 0 ≤ ksKernelSumConst hL W (1 + 2 * p) := (ksKernelSumConst_pos hL W hα).le
  have hsc_nn : 0 ≤ 2 ^ p * ksScaleMax L := by have := (ksScaleMax_pos hL).le; positivity
  let μ := volume.restrict (timeIoo T)
  let φReal : ℝ → ℝ := fun s ↦
    normPM (1 - p) G.toFun * pmxXSum (2 + p) F s +
      normPM (1 - p) F.toFun * pmxXSum (2 + p) G s
  have hφ_int : IntegrableOn φReal (timeIoo T) volume :=
    ((pmxXSum_integrableOn F).const_mul _).add ((pmxXSum_integrableOn G).const_mul _)
  have hφ_nn : ∀ s : ℝ, 0 ≤ φReal s := fun s ↦ add_nonneg
    (mul_nonneg (normPM_nonneg _ _) (pmxXSum_nonneg F s))
    (mul_nonneg (normPM_nonneg _ _) (pmxXSum_nonneg G s))
  let φAE : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (φReal s)
  have hφ_aem : AEMeasurable φAE μ := hφ_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let φMeas : ℝ → ℝ≥0∞ := hφ_aem.mk φAE
  have hφ_meas : Measurable φMeas := hφ_aem.measurable_mk
  have hφ_eq_ae : φAE =ᵐ[μ] φMeas := hφ_aem.ae_eq_mk
  let K : (Fin 2 → ℤ) → ℝ → ℝ → ℝ≥0∞ := fun k t s ↦
    ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k - (t - s) * ksSymbol L k))
  have hK_meas : ∀ k : Fin 2 → ℤ, Measurable (Function.uncurry (K k)) := fun k ↦
    (Real.continuous_exp.measurable.comp (((W.w_measurable k).comp measurable_fst).sub
      ((W.w_measurable k).comp measurable_snd) |>.sub
      ((measurable_fst.sub measurable_snd).mul_const (ksSymbol L k)))).ennreal_ofReal
  have hlint_mode : ∀ k : Fin 2 → ℤ,
      (∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight (2 + p) k *
          ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)) ≤
      ENNReal.ofReal (2 ^ p * ksScaleMax L) *
        (ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (1 + 2 * p)) *
          ∫⁻ s in timeIoo T, (∫⁻ t in timeIoo T ∩ Ioi s, K k t s) * φMeas s) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [ksWeightedBilinCoeff_zero_mode]
    simp only [hk, ↓reduceIte]
    have hKg_meas : Measurable (Function.uncurry fun t s ↦ K k t s * φMeas s) :=
      (hK_meas k).mul (hφ_meas.comp measurable_snd)
    have hswap := lintegral_triangle_swap T hKg_meas
    have hmul_const : ∀ s : ℝ, (∫⁻ t in timeIoo T ∩ Ioi s, K k t s * φMeas s) =
        (∫⁻ t in timeIoo T ∩ Ioi s, K k t s) * φMeas s := fun s ↦
      lintegral_mul_const (φMeas s) ((hK_meas k).comp (measurable_id.prodMk measurable_const))
    have h_ae_t : ∀ᵐ t ∂μ, ENNReal.ofReal (freqWeight (2 + p) k *
          ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) ≤
          ENNReal.ofReal (2 ^ p * ksScaleMax L) * (ENNReal.ofReal (‖intVec k‖ ^ (1 + 2 * p)) *
            ∫⁻ s in Ioo (0 : ℝ) t, K k t s * φMeas s) := by
      filter_upwards [ae_restrict_mem (measurableSet_timeIoo T)] with t ht
      have ht1 := mem_timeIoo.1 ht
      have htle : (t.toNNReal : ℝ≥0∞) ≤ T := ht1.2.le
      have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht1.1.le
      have hint := integrableOn_ksWeightedDuhamelIntegrand_2D hL W hp0 F G htle hk
      rw [ht_coe] at hint
      have hsub : Ioo (0 : ℝ) t ⊆ timeIoo T := by
        simpa [ht_coe] using Ioo_subset_timeIoo htle
      have h_norm_le :
          freqWeight (2 + p) k * ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ ≤
            ∫ s in Ioo (0 : ℝ) t, freqWeight (2 + p) k *
              ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t.toNNReal k s‖ := by
        rw [ksWeightedBilinCoeff_eq_of_le W F.toFun G.toFun htle hk, ht_coe, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
          (freqWeight_nonneg _ _)
      have h_ae_s : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t),
          ENNReal.ofReal (freqWeight (2 + p) k *
            ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t.toNNReal k s‖) ≤
            ENNReal.ofReal (2 ^ p * ksScaleMax L) *
              (ENNReal.ofReal (‖intVec k‖ ^ (1 + 2 * p)) * (K k t s * φMeas s)) := by
        have hF_ae := ae_mono (Measure.restrict_mono hsub le_rfl) (pmxXSum_ae_summable F)
        have hG_ae := ae_mono (Measure.restrict_mono hsub le_rfl) (pmxXSum_ae_summable G)
        have hφ_ae_sub := ae_mono (Measure.restrict_mono hsub le_rfl) hφ_eq_ae
        filter_upwards [hF_ae, hG_ae, hφ_ae_sub] with s hF hG hφs
        have hbound := norm_ksWeightedNonlinCoeff_X_2D_le hL W hp0 F G hF hG hk
        have hexp_nn : 0 ≤ Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
            (t - s) * ksSymbol L k) := (Real.exp_pos _).le
        have heq_s : freqWeight (2 + p) k *
              ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t.toNNReal k s‖ =
            Real.exp (W.w t.toNNReal k - W.w s.toNNReal k - (t - s) * ksSymbol L k) *
              (‖intVec k‖ ^ (2 + p) *
                ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) := by
          simp only [freqWeight_of_ne_zero (2 + p) hk, ksWeightedDuhamelIntegrand_def,
            SpaceTimePMX.toFun_eq_coe, ht_coe, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hexp_nn]; ring
        rw [heq_s, ENNReal.ofReal_mul hexp_nn]
        refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hbound) bot_le).trans_eq ?_
        rw [ENNReal.ofReal_mul (mul_nonneg hsc_nn (Real.rpow_nonneg (norm_nonneg _) _)),
          ENNReal.ofReal_mul hsc_nn, ← hφs]
        dsimp only [K, φAE]; ring
      calc
        ENNReal.ofReal (freqWeight (2 + p) k *
            ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)
          ≤ ENNReal.ofReal (∫ s in Ioo (0 : ℝ) t, freqWeight (2 + p) k *
              ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t.toNNReal k s‖) :=
            ENNReal.ofReal_le_ofReal h_norm_le
        _ = ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (freqWeight (2 + p) k *
              ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t.toNNReal k s‖) :=
            ofReal_integral_eq_lintegral_ofReal (hint.norm.const_mul _)
              (Eventually.of_forall fun _ ↦ mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (2 ^ p * ksScaleMax L) *
              (ENNReal.ofReal (‖intVec k‖ ^ (1 + 2 * p)) * (K k t s * φMeas s)) :=
            lintegral_mono_ae h_ae_s
        _ = ENNReal.ofReal (2 ^ p * ksScaleMax L) * (ENNReal.ofReal (‖intVec k‖ ^ (1 + 2 * p)) *
              ∫⁻ s in Ioo (0 : ℝ) t, K k t s * φMeas s) := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      (∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight (2 + p) k *
          ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖))
        ≤ ENNReal.ofReal (2 ^ p * ksScaleMax L) * (ENNReal.ofReal (‖intVec k‖ ^ (1 + 2 * p)) *
            ∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, K k t s * φMeas s) := by
          refine (lintegral_mono_ae h_ae_t).trans_eq ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = _ := by rw [hswap]; simp_rw [hmul_const]
  have hker_meas : ∀ k : Fin 2 → ℤ,
      Measurable fun s : ℝ ↦ ∫⁻ t in timeIoo T ∩ Ioi s, K k t s := fun k ↦ by
    let A : Set (ℝ × ℝ) := {q | q.2 < q.1}
    have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
    have heq : (fun s : ℝ ↦ ∫⁻ t in timeIoo T ∩ Ioi s, K k t s) =
        fun s : ℝ ↦ ∫⁻ t in timeIoo T, A.indicator (Function.uncurry (K k)) (t, s) := by
      ext s
      rw [← lintegral_indicator ((measurableSet_timeIoo T).inter measurableSet_Ioi),
        ← lintegral_indicator (measurableSet_timeIoo T)]
      refine lintegral_congr fun t ↦ ?_
      by_cases htT : t ∈ timeIoo T
      · by_cases hst : s < t <;> simp [htT, hst, A]
      · simp [htT]
    rw [heq]; exact ((hK_meas k).indicator hA).lintegral_prod_left'
  have htsum_enn :
      (∑' k : Fin 2 → ℤ, ∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight (2 + p) k *
          ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)) ≤
      ENNReal.ofReal (2 ^ p * ksScaleMax L * ksKernelSumConst hL W (1 + 2 * p) * ‖F‖ * ‖G‖) := by
    have hterm_meas : ∀ k : Fin 2 → ℤ, AEMeasurable (fun s : ℝ ↦
        ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (1 + 2 * p)) *
          ((∫⁻ t in timeIoo T ∩ Ioi s, K k t s) * φMeas s)) μ := fun k ↦
      (measurable_const.mul ((hker_meas k).mul hφ_meas)).aemeasurable
    have h_s_bound : ∀ s ∈ timeIoo T, (∑' k : Fin 2 → ℤ,
        ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (1 + 2 * p)) *
          ((∫⁻ t in timeIoo T ∩ Ioi s, K k t s) * φMeas s)) ≤
        ENNReal.ofReal (ksKernelSumConst hL W (1 + 2 * p)) * φMeas s := fun s hs ↦ by
      have hts := tsum_ksKernel_rpow_le hL hCase W (α := 1 + 2 * p) hα (mem_timeIoo.1 hs).1.le
      have hrew : (∑' k : Fin 2 → ℤ,
          ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (1 + 2 * p)) *
            ((∫⁻ t in timeIoo T ∩ Ioi s, K k t s) * φMeas s)) =
          (∑' k : Fin 2 → ℤ,
            ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (1 + 2 * p)) *
              ∫⁻ t in timeIoo T ∩ Ioi s, K k t s) * φMeas s := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun k ↦ (mul_assoc _ _ _).symm
      rw [hrew]; exact mul_le_mul_of_nonneg_right hts bot_le
    have hφ_int_eq : (∫⁻ s in timeIoo T, φMeas s) = ENNReal.ofReal
        (normPM (1 - p) G.toFun * normX T (2 + p) F.toFun +
          normPM (1 - p) F.toFun * normX T (2 + p) G.toFun) := by
      rw [← lintegral_congr_ae hφ_eq_ae]
      have heq_sum : (normPM (1 - p) G.toFun * normX T (2 + p) F.toFun +
          normPM (1 - p) F.toFun * normX T (2 + p) G.toFun) = ∫ s in timeIoo T, φReal s := by
        dsimp only [φReal]
        rw [integral_add ((pmxXSum_integrableOn F).const_mul _)
            ((pmxXSum_integrableOn G).const_mul _),
          integral_const_mul, integral_const_mul, pmxXSum_integral_eq F, pmxXSum_integral_eq G]
      rw [heq_sum, ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall hφ_nn)]
    calc
      (∑' k : Fin 2 → ℤ, ∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight (2 + p) k *
          ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖))
        ≤ ∑' k : Fin 2 → ℤ, ENNReal.ofReal (2 ^ p * ksScaleMax L) *
            (ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (1 + 2 * p)) *
              ∫⁻ s in timeIoo T, (∫⁻ t in timeIoo T ∩ Ioi s, K k t s) * φMeas s) :=
          tsum_le_tsum hlint_mode
      _ = ENNReal.ofReal (2 ^ p * ksScaleMax L) * ∫⁻ s in timeIoo T, ∑' k : Fin 2 → ℤ,
            ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (1 + 2 * p)) *
              ((∫⁻ t in timeIoo T ∩ Ioi s, K k t s) * φMeas s) := by
          rw [ENNReal.tsum_mul_left, lintegral_tsum hterm_meas]
          congr 1; refine tsum_congr fun k ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ p * ksScaleMax L) *
            (ENNReal.ofReal (ksKernelSumConst hL W (1 + 2 * p)) * ∫⁻ s in timeIoo T, φMeas s) :=
          mul_le_mul_of_nonneg_left ((setLIntegral_mono_ae' (measurableSet_timeIoo T)
            (Eventually.of_forall h_s_bound)).trans_eq
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)) bot_le
      _ = ENNReal.ofReal (2 ^ p * ksScaleMax L * ksKernelSumConst hL W (1 + 2 * p) *
            (normPM (1 - p) G.toFun * normX T (2 + p) F.toFun +
              normPM (1 - p) F.toFun * normX T (2 + p) G.toFun)) := by
          rw [hφ_int_eq, ← ENNReal.ofReal_mul hker_pos, ← ENNReal.ofReal_mul hsc_nn]
          congr 1; ring
      _ ≤ ENNReal.ofReal (2 ^ p * ksScaleMax L * ksKernelSumConst hL W (1 + 2 * p) *
            ‖F‖ * ‖G‖) := by
          apply ENNReal.ofReal_le_ofReal
          have hmul := mul_le_mul_of_nonneg_left (normPM_X_cross_le F G)
            (mul_nonneg hsc_nn hker_pos)
          linarith
  have hint : ∀ k : Fin 2 → ℤ, IntegrableOn
      (fun t : ℝ ↦ ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)
      (timeIoo T) volume := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [ksWeightedBilinCoeff_zero_mode]
    have hmeas_k : AEStronglyMeasurable
        (fun t : ℝ ↦ ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) μ := by
      refine (aestronglyMeasurable_ksWeightedBilinCoeff W k
        (aestronglyMeasurable_ksWeightedNonlinCoeff_2D hL W hp0 F G hk) fun t ht ↦ ?_).norm
      have ht1 := mem_timeIoo.1 ht
      have hsub : Ioo (0 : ℝ) t ⊆ timeIoo T := by
        simpa [Real.coe_toNNReal t ht1.1.le] using Ioo_subset_timeIoo (ht1.2.le : ↑t.toNNReal ≤ T)
      exact (integrableOn_ksWeightedNonlinCoeff_2D hL W hp0 F G hk).mono_set hsub
    have hterm_lt : (∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight (2 + p) k *
        ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)) < ⊤ :=
      (le_tsum _ k).trans_lt (htsum_enn.trans_lt ENNReal.ofReal_lt_top)
    have heq_w : (∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight (2 + p) k *
        ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)) =
        ENNReal.ofReal (freqWeight (2 + p) k) *
          ∫⁻ t in timeIoo T, ‖‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖‖ₑ := by
      have h1 : (fun t : ℝ ↦ ENNReal.ofReal (freqWeight (2 + p) k *
          ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)) = fun t : ℝ ↦
          ENNReal.ofReal (freqWeight (2 + p) k) *
            ‖‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖‖ₑ := by
        ext t; rw [ENNReal.ofReal_mul (freqWeight_nonneg _ _), ofReal_norm, eNorm_norm]
      rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [heq_w] at hterm_lt
    have hfin : (∫⁻ t in timeIoo T,
        ‖‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖‖ₑ) < ⊤ := by
      by_contra hnot
      rw [top_unique (not_lt.1 hnot),
        ENNReal.mul_top (ENNReal.ofReal_pos.2 (freqWeight_pos _ _)).ne'] at hterm_lt
      exact lt_irrefl ⊤ hterm_lt
    exact ⟨hmeas_k, hfin⟩
  have htsum_eq : ∀ k : Fin 2 → ℤ,
      ENNReal.ofReal (freqWeight (2 + p) k *
          ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) =
        ∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight (2 + p) k *
          ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) := fun k ↦ by
    rw [ENNReal.ofReal_mul (freqWeight_nonneg _ _),
      ofReal_integral_eq_lintegral_ofReal (hint k) (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; ext t; rw [ENNReal.ofReal_mul (freqWeight_nonneg _ _)]
  have hsum_X : Summable fun k : Fin 2 → ℤ ↦ freqWeight (2 + p) k *
      ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ := by
    refine summable_ofReal_of_tsum_ne_top'
      (fun k ↦ mul_nonneg (freqWeight_nonneg _ _) (integral_nonneg fun _ ↦ norm_nonneg _)) ?_
    simp_rw [htsum_eq]
    exact (htsum_enn.trans_lt ENNReal.ofReal_lt_top).ne
  have hX_le :
      (∑' k : Fin 2 → ℤ, freqWeight (2 + p) k *
          ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) ≤
        2 ^ p * ksScaleMax L * ksKernelSumConst hL W (1 + 2 * p) * ‖F‖ * ‖G‖ := by
    have hC0 : 0 ≤ 2 ^ p * ksScaleMax L * ksKernelSumConst hL W (1 + 2 * p) * ‖F‖ * ‖G‖ :=
      by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hC0, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (freqWeight_nonneg _ _) (integral_nonneg fun _ ↦ norm_nonneg _)) hsum_X]
    simpa only [htsum_eq] using htsum_enn
  exact ⟨hint, hsum_X, hX_le⟩

/-! ### 3. Continuous Weighted Bilinear Operator `ksWeightedBilinPMX_2D` -/

private def ksWeightedBilinFun_2D {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) : SpaceTimePMX 2 T (1 - p) (2 + p) :=
  SpaceTimePMX.ofModeTraj (fun t k ↦ ksWeightedBilinCoeff W F.toFun G.toFun t k)
    (fun t ↦ ksWeightedBilinCoeff_zero_mode W F.toFun G.toFun t)
    (fun t ht k ↦ by simp [ksWeightedBilinCoeff_def, ht])
    (fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simpa using (aestronglyMeasurable_const (b := (0 : ℂ)))
      · refine aestronglyMeasurable_ksWeightedBilinCoeff W k
          (aestronglyMeasurable_ksWeightedNonlinCoeff_2D hL W hp0 F G hk) fun t ht ↦ ?_
        have ht1 := mem_timeIoo.1 ht
        have hsub : Ioo (0 : ℝ) t ⊆ timeIoo T := by
          simpa [Real.coe_toNNReal t ht1.1.le] using
            Ioo_subset_timeIoo (ht1.2.le : ↑t.toNNReal ≤ T)
        exact (integrableOn_ksWeightedNonlinCoeff_2D hL W hp0 F G hk).mono_set hsub)
    (fun t k hk ↦ normPM_ksWeightedBilinCoeff_2D_le hL W hp0 F G t hk)
    (normX_ksWeightedBilinCoeff_2D_le hL hCase W hp0 hp1 F G).1
    (normX_ksWeightedBilinCoeff_2D_le hL hCase W hp0 hp1 F G).2.1

private theorem ksWeightedBilinFun_2D_add_left {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (F₁ F₂ G : SpaceTimePMX 2 T (1 - p) (2 + p)) :
    ksWeightedBilinFun_2D hL hCase W hp0 hp1 (F₁ + F₂) G =
      ksWeightedBilinFun_2D hL hCase W hp0 hp1 F₁ G +
        ksWeightedBilinFun_2D hL hCase W hp0 hp1 F₂ G := by
  ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
  simp only [ksWeightedBilinFun_2D, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.add_apply,
    fourierCoeffDist_add, SpaceTimePMX.fourierCoeffDist_ofModeTraj]
  by_cases hk : k = 0
  · subst hk; simp
  by_cases ht : T < (t : ℝ≥0∞)
  · simp [ksWeightedBilinCoeff_def, ht]
  have hle : (t : ℝ≥0∞) ≤ T := not_lt.1 ht
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ hle hk, ksWeightedBilinCoeff_eq_of_le W _ _ hle hk,
    ksWeightedBilinCoeff_eq_of_le W _ _ hle hk]
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ timeIoo T := Ioo_subset_timeIoo hle
  have hs₁ := ae_mono (Measure.restrict_mono hsub le_rfl)
    (ae_summable_ksWeightedNonlinTerm_2D hL W hp0 F₁ G)
  have hs₂ := ae_mono (Measure.restrict_mono hsub le_rfl)
    (ae_summable_ksWeightedNonlinTerm_2D hL W hp0 F₂ G)
  have h_ae :
      ksWeightedDuhamelIntegrand W (⇑(F₁ + F₂)) (⇑G) t k =ᵐ[volume.restrict (Ioo 0 (t : ℝ))]
        fun s ↦ ksWeightedDuhamelIntegrand W (⇑F₁) (⇑G) t k s +
          ksWeightedDuhamelIntegrand W (⇑F₂) (⇑G) t k s := by
    filter_upwards [hs₁, hs₂] with s h₁ h₂
    have hcoeff : ksWeightedNonlinCoeff W s.toNNReal ((F₁ + F₂) s.toNNReal) (G s.toNNReal) k =
        ksWeightedNonlinCoeff W s.toNNReal (F₁ s.toNNReal) (G s.toNNReal) k +
          ksWeightedNonlinCoeff W s.toNNReal (F₂ s.toNNReal) (G s.toNNReal) k := by
      rw [ksWeightedNonlinCoeff_def, ksWeightedNonlinCoeff_def, ksWeightedNonlinCoeff_def,
        ← (h₁ k hk).tsum_add (h₂ k hk)]
      refine tsum_congr fun j ↦ ?_
      simp only [SpaceTimePMX.add_apply]
      exact ksWeightedNonlinTerm_add_left W s.toNNReal _ _ _ k j
    rw [ksWeightedDuhamelIntegrand_def, hcoeff, ksWeightedDuhamelIntegrand_def,
      ksWeightedDuhamelIntegrand_def]; ring
  have hi₁ := integrableOn_ksWeightedDuhamelIntegrand_2D hL W hp0 F₁ G hle hk
  have hi₂ := integrableOn_ksWeightedDuhamelIntegrand_2D hL W hp0 F₂ G hle hk
  simp only [SpaceTimePMX.toFun_eq_coe] at hi₁ hi₂
  rw [integral_congr_ae h_ae, integral_add hi₁ hi₂]

private theorem ksWeightedBilinFun_2D_smul_left {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (c : ℂ) (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) :
    ksWeightedBilinFun_2D hL hCase W hp0 hp1 (c • F) G =
      c • ksWeightedBilinFun_2D hL hCase W hp0 hp1 F G := by
  ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
  simp only [ksWeightedBilinFun_2D, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.smul_apply,
    fourierCoeffDist_smul, smul_eq_mul, SpaceTimePMX.fourierCoeffDist_ofModeTraj]
  by_cases hk : k = 0
  · subst hk; simp
  by_cases ht : T < (t : ℝ≥0∞)
  · simp [ksWeightedBilinCoeff_def, ht]
  have hle : (t : ℝ≥0∞) ≤ T := not_lt.1 ht
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ hle hk, ksWeightedBilinCoeff_eq_of_le W _ _ hle hk]
  have heq : ∀ s : ℝ, ksWeightedDuhamelIntegrand W (⇑(c • F)) (⇑G) t k s =
      c * ksWeightedDuhamelIntegrand W (⇑F) (⇑G) t k s := fun s ↦ by
    have hcoeff : ksWeightedNonlinCoeff W s.toNNReal ((c • F) s.toNNReal) (G s.toNNReal) k =
        c * ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k := by
      rw [ksWeightedNonlinCoeff_def, ksWeightedNonlinCoeff_def, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      simp only [SpaceTimePMX.smul_apply]
      exact ksWeightedNonlinTerm_smul_left W s.toNNReal c _ _ k j
    rw [ksWeightedDuhamelIntegrand_def, hcoeff, ksWeightedDuhamelIntegrand_def]; ring
  simp_rw [heq]; rw [integral_const_mul]

private theorem ksWeightedBilinFun_2D_add_right {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (F G₁ G₂ : SpaceTimePMX 2 T (1 - p) (2 + p)) :
    ksWeightedBilinFun_2D hL hCase W hp0 hp1 F (G₁ + G₂) =
      ksWeightedBilinFun_2D hL hCase W hp0 hp1 F G₁ +
        ksWeightedBilinFun_2D hL hCase W hp0 hp1 F G₂ := by
  ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
  simp only [ksWeightedBilinFun_2D, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.add_apply,
    fourierCoeffDist_add, SpaceTimePMX.fourierCoeffDist_ofModeTraj]
  by_cases hk : k = 0
  · subst hk; simp
  by_cases ht : T < (t : ℝ≥0∞)
  · simp [ksWeightedBilinCoeff_def, ht]
  have hle : (t : ℝ≥0∞) ≤ T := not_lt.1 ht
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ hle hk, ksWeightedBilinCoeff_eq_of_le W _ _ hle hk,
    ksWeightedBilinCoeff_eq_of_le W _ _ hle hk]
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ timeIoo T := Ioo_subset_timeIoo hle
  have hs₁ := ae_mono (Measure.restrict_mono hsub le_rfl)
    (ae_summable_ksWeightedNonlinTerm_2D hL W hp0 F G₁)
  have hs₂ := ae_mono (Measure.restrict_mono hsub le_rfl)
    (ae_summable_ksWeightedNonlinTerm_2D hL W hp0 F G₂)
  have h_ae :
      ksWeightedDuhamelIntegrand W (⇑F) (⇑(G₁ + G₂)) t k =ᵐ[volume.restrict (Ioo 0 (t : ℝ))]
        fun s ↦ ksWeightedDuhamelIntegrand W (⇑F) (⇑G₁) t k s +
          ksWeightedDuhamelIntegrand W (⇑F) (⇑G₂) t k s := by
    filter_upwards [hs₁, hs₂] with s h₁ h₂
    have hcoeff : ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) ((G₁ + G₂) s.toNNReal) k =
        ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G₁ s.toNNReal) k +
          ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G₂ s.toNNReal) k := by
      rw [ksWeightedNonlinCoeff_def, ksWeightedNonlinCoeff_def, ksWeightedNonlinCoeff_def,
        ← (h₁ k hk).tsum_add (h₂ k hk)]
      refine tsum_congr fun j ↦ ?_
      simp only [SpaceTimePMX.add_apply]
      exact ksWeightedNonlinTerm_add_right W s.toNNReal _ _ _ k j
    rw [ksWeightedDuhamelIntegrand_def, hcoeff, ksWeightedDuhamelIntegrand_def,
      ksWeightedDuhamelIntegrand_def]; ring
  have hi₁ := integrableOn_ksWeightedDuhamelIntegrand_2D hL W hp0 F G₁ hle hk
  have hi₂ := integrableOn_ksWeightedDuhamelIntegrand_2D hL W hp0 F G₂ hle hk
  simp only [SpaceTimePMX.toFun_eq_coe] at hi₁ hi₂
  rw [integral_congr_ae h_ae, integral_add hi₁ hi₂]

private theorem ksWeightedBilinFun_2D_smul_right {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (c : ℂ) (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) :
    ksWeightedBilinFun_2D hL hCase W hp0 hp1 F (c • G) =
      c • ksWeightedBilinFun_2D hL hCase W hp0 hp1 F G := by
  ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
  simp only [ksWeightedBilinFun_2D, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.smul_apply,
    fourierCoeffDist_smul, smul_eq_mul, SpaceTimePMX.fourierCoeffDist_ofModeTraj]
  by_cases hk : k = 0
  · subst hk; simp
  by_cases ht : T < (t : ℝ≥0∞)
  · simp [ksWeightedBilinCoeff_def, ht]
  have hle : (t : ℝ≥0∞) ≤ T := not_lt.1 ht
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ hle hk, ksWeightedBilinCoeff_eq_of_le W _ _ hle hk]
  have heq : ∀ s : ℝ, ksWeightedDuhamelIntegrand W (⇑F) (⇑(c • G)) t k s =
      c * ksWeightedDuhamelIntegrand W (⇑F) (⇑G) t k s := fun s ↦ by
    have hcoeff : ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) ((c • G) s.toNNReal) k =
        c * ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k := by
      rw [ksWeightedNonlinCoeff_def, ksWeightedNonlinCoeff_def, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      simp only [SpaceTimePMX.smul_apply]
      exact ksWeightedNonlinTerm_smul_right W s.toNNReal c _ _ k j
    rw [ksWeightedDuhamelIntegrand_def, hcoeff, ksWeightedDuhamelIntegrand_def]; ring
  simp_rw [heq]; rw [integral_const_mul]

private theorem norm_ksWeightedBilinFun_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) :
    ‖ksWeightedBilinFun_2D hL hCase W hp0 hp1 F G‖ ≤
      2 ^ p * ksScaleMax L * (W.C₁ + ksKernelSumConst hL W (1 + 2 * p)) * ‖F‖ * ‖G‖ := by
  have hPM : normPM (1 - p) (ksWeightedBilinFun_2D hL hCase W hp0 hp1 F G).toFun ≤
      2 ^ p * W.C₁ * ksScaleMax L * ‖F‖ * ‖G‖ := by
    refine normPM_le (by have := W.C₁_pos; have := (ksScaleMax_pos hL).le; positivity)
      fun t k hk ↦ ?_
    simpa [ksWeightedBilinFun_2D, SpaceTimePMX.toFun_eq_coe] using
      normPM_ksWeightedBilinCoeff_2D_le hL W hp0 F G t hk
  have hX : normX T (2 + p) (ksWeightedBilinFun_2D hL hCase W hp0 hp1 F G).toFun ≤
      2 ^ p * ksScaleMax L * ksKernelSumConst hL W (1 + 2 * p) * ‖F‖ * ‖G‖ := by
    rw [normX_def]
    simpa [ksWeightedBilinFun_2D, SpaceTimePMX.toFun_eq_coe] using
      (normX_ksWeightedBilinCoeff_2D_le hL hCase W hp0 hp1 F G).2.2
  rw [SpaceTimePMX.norm_def]; linarith

/-- Continuous weighted bilinear Duhamel operator
`B_W : SpaceTimePMX 2 T (1 - p) (2 + p) →L[ℂ] SpaceTimePMX 2 T (1 - p) (2 + p) →L[ℂ]
SpaceTimePMX 2 T (1 - p) (2 + p)` for `0 < p < 1 / 2` and any admissible weight
`W : KSWeight L T`. -/
def ksWeightedBilinPMX_2D {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    SpaceTimePMX 2 T (1 - p) (2 + p) →L[ℂ]
      SpaceTimePMX 2 T (1 - p) (2 + p) →L[ℂ] SpaceTimePMX 2 T (1 - p) (2 + p) :=
  LinearMap.mkContinuous₂
    { toFun := fun F ↦
        { toFun := ksWeightedBilinFun_2D hL hCase W hp0 hp1 F
          map_add' := ksWeightedBilinFun_2D_add_right hL hCase W hp0 hp1 F
          map_smul' := fun c G ↦ ksWeightedBilinFun_2D_smul_right hL hCase W hp0 hp1 c F G }
      map_add' := fun F₁ F₂ ↦ LinearMap.ext fun G ↦
        ksWeightedBilinFun_2D_add_left hL hCase W hp0 hp1 F₁ F₂ G
      map_smul' := fun c F ↦ LinearMap.ext fun G ↦
        ksWeightedBilinFun_2D_smul_left hL hCase W hp0 hp1 c F G }
    (2 ^ p * ksScaleMax L * (W.C₁ + ksKernelSumConst hL W (1 + 2 * p)))
    (norm_ksWeightedBilinFun_2D_le hL hCase W hp0 hp1)

/-- Fourier coefficients of `ksWeightedBilinPMX_2D hL hCase W hp0 hp1 F G t` equal
`ksWeightedBilinCoeff W F.toFun G.toFun t`. -/
@[simp] theorem fourierCoeffDist_ksWeightedBilinPMX_2D {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) (t : NNReal) (k : Fin 2 → ℤ) :
    fourierCoeffDist (ksWeightedBilinPMX_2D hL hCase W hp0 hp1 F G t) k =
      ksWeightedBilinCoeff W F.toFun G.toFun t k := by
  change fourierCoeffDist (ksWeightedBilinFun_2D hL hCase W hp0 hp1 F G t) k = _
  simp [ksWeightedBilinFun_2D]

/-- The `\mathcal{PM}^{1-p}` norm bound \eqref{BFGPM1lessp} on `ksWeightedBilinPMX_2D`. -/
theorem normPM_ksWeightedBilinPMX_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) :
    normPM (1 - p) (ksWeightedBilinPMX_2D hL hCase W hp0 hp1 F G).toFun ≤
      2 ^ p * W.C₁ * ksScaleMax L * ‖F‖ * ‖G‖ := by
  refine normPM_le (by have := W.C₁_pos; have := (ksScaleMax_pos hL).le; positivity)
    fun t k hk ↦ ?_
  rw [SpaceTimePMX.toFun_eq_coe, fourierCoeffDist_ksWeightedBilinPMX_2D]
  exact normPM_ksWeightedBilinCoeff_2D_le hL W hp0 F G t hk

/-- The `\mathcal{X}^{2+p}` norm bound \eqref{BFGX2andp2} on `ksWeightedBilinPMX_2D`. -/
theorem normX_ksWeightedBilinPMX_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) :
    normX T (2 + p) (ksWeightedBilinPMX_2D hL hCase W hp0 hp1 F G).toFun ≤
      2 ^ p * ksScaleMax L * ksKernelSumConst hL W (1 + 2 * p) * ‖F‖ * ‖G‖ := by
  rw [normX_def]
  have h := (normX_ksWeightedBilinCoeff_2D_le hL hCase W hp0 hp1 F G).2.2
  simpa [SpaceTimePMX.toFun_eq_coe] using h

/-- Full `SpaceTimePMX` norm bound on `ksWeightedBilinPMX_2D`. -/
theorem norm_ksWeightedBilinPMX_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (F G : SpaceTimePMX 2 T (1 - p) (2 + p)) :
    ‖ksWeightedBilinPMX_2D hL hCase W hp0 hp1 F G‖ ≤
      2 ^ p * ksScaleMax L * (W.C₁ + ksKernelSumConst hL W (1 + 2 * p)) * ‖F‖ * ‖G‖ := by
  rw [SpaceTimePMX.norm_def]
  linarith [normPM_ksWeightedBilinPMX_2D_le hL hCase W hp0 hp1 F G,
    normX_ksWeightedBilinPMX_2D_le hL hCase W hp0 hp1 F G]

/-- Operator-norm bound on `ksWeightedBilinPMX_2D`. -/
theorem opNorm_ksWeightedBilinPMX_2D_le {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ‖ksWeightedBilinPMX_2D hL hCase W hp0 hp1‖ ≤
      2 ^ p * ksScaleMax L * (W.C₁ + ksKernelSumConst hL W (1 + 2 * p)) := by
  refine LinearMap.mkContinuous₂_norm_le _ ?_ (norm_ksWeightedBilinFun_2D_le hL hCase W hp0 hp1)
  have hpos := ksKernelSumConst_pos hL W
    (by norm_num; linarith : (1 + 2 * p) - 4 < -((2 : ℕ) : ℝ))
  have := W.C₁_pos; have := (ksScaleMax_pos hL).le; positivity

/-! ### 4. Weighted Fixed-Point Existence, Unweighting, and Theorem 7 -/

/-- Weighted small-data existence in `SpaceTimePMX 2 T (1 - p) (2 + p)` for any admissible
weight `W : KSWeight L T` (`0 < p < 1 / 2`). -/
theorem ksWeightedSolPMX_2D_exists {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ψ₀ : ZeroMeanPM 2 ℂ (1 - p))
    (hsmall :
      2 * 2 ^ p * ksScaleMax L * (W.C₁ + ksKernelSumConst hL W (1 + 2 * p)) ^ 2 * ‖ψ₀‖ < 1) :
    ∃ V : SpaceTimePMX 2 T (1 - p) (2 + p),
      V = ksWeightedSemigroupPMX hL hCase W
          (by norm_num; linarith : (2 + p) - (1 - p) - 4 < -((2 : ℕ) : ℝ)) ψ₀ -
        (2 : ℂ)⁻¹ • ksWeightedBilinPMX_2D hL hCase W hp0 hp1 V V ∧
      ‖V‖ ≤ 2 * (W.C₁ + ksKernelSumConst hL W (1 + 2 * p)) * ‖ψ₀‖ := by
  have hm : (2 + p) - (1 - p) - 4 < -((2 : ℕ) : ℝ) := by norm_num; linarith
  let C : ℝ := W.C₁ + ksKernelSumConst hL W (1 + 2 * p)
  have hC_pos : 0 < C := add_pos W.C₁_pos
    (ksKernelSumConst_pos hL W (by norm_num; linarith : (1 + 2 * p) - 4 < -((2 : ℕ) : ℝ)))
  let η : ℝ := (1 / 2 : ℝ) * (2 ^ p * ksScaleMax L * C)
  have hη_pos : 0 < η := by have := ksScaleMax_pos hL; positivity
  let B₀ := ksWeightedBilinPMX_2D hL hCase W hp0 hp1
  let B := (-(2 : ℂ)⁻¹) • B₀
  have hB : ‖B‖ ≤ η := by
    have hsmul : ‖B‖ = (1 / 2 : ℝ) * ‖B₀‖ := by
      rw [norm_smul, norm_neg, norm_inv, Complex.norm_ofNat, one_div]
    rw [hsmul]
    exact mul_le_mul_of_nonneg_left (opNorm_ksWeightedBilinPMX_2D_le hL hCase W hp0 hp1)
      (by norm_num)
  let x₀ := ksWeightedSemigroupPMX hL hCase W hm ψ₀
  have hx₀_le : ‖x₀‖ ≤ C * ‖ψ₀‖ := by
    have hlin := norm_ksWeightedSemigroupPMX_le hL hCase W hm ψ₀
    rwa [show (2 + p) - (1 - p) = 1 + 2 * p by ring] at hlin
  have hx₀ : 4 * η * ‖x₀‖ < 1 := by
    calc
      4 * η * ‖x₀‖ ≤ 4 * η * (C * ‖ψ₀‖) := mul_le_mul_of_nonneg_left hx₀_le (by positivity)
      _ = 2 * 2 ^ p * ksScaleMax L * C ^ 2 * ‖ψ₀‖ := by dsimp only [η]; ring
      _ < 1 := hsmall
  obtain ⟨_, V, hfix, _, hV_le⟩ := bilinear_fixed_point B hη_pos hB x₀ hx₀
  refine ⟨V, ?_,
    (hV_le.trans (mul_le_mul_of_nonneg_left hx₀_le (by norm_num))).trans_eq (by ring)⟩
  have hBV : B V V = -((2 : ℂ)⁻¹ • B₀ V V) := by
    change ((-(2 : ℂ)⁻¹ • B₀) V) V = _; simp [neg_smul]
  calc
    V = x₀ + B V V := hfix
    _ = x₀ + -((2 : ℂ)⁻¹ • B₀ V V) := by rw [hBV]
    _ = x₀ - (2 : ℂ)⁻¹ • B₀ V V := (sub_eq_add_neg x₀ _).symm

/-- Unweight a fixed point `V : SpaceTimePMX 2 T (1 - p) (2 + p)` of the weighted KS equation
to obtain a full mild Kuramoto-Sivashinsky solution
`liftZeroMeanTraj L T φ₀ (unweightPMX W V).toFun` whose mean-zero projection lies in
`\mathcal{PM}^{1-p} \cap \mathcal{X}^{2+p}`. -/
theorem ksWeightedSolPMX_2D_mild {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (φ₀ : PeriodicDist 2 ℂ) {ψ₀ : ZeroMeanPM 2 ℂ (1 - p)}
    (hψ₀ : ψ₀.toDist = meanZeroProj φ₀)
    {V : SpaceTimePMX 2 T (1 - p) (2 + p)}
    (hV : V = ksWeightedSemigroupPMX hL hCase W
        (by norm_num; linarith : (2 + p) - (1 - p) - 4 < -((2 : ℕ) : ℝ)) ψ₀ -
      (2 : ℂ)⁻¹ • ksWeightedBilinPMX_2D hL hCase W hp0 hp1 V V) :
    MemPM (1 - p)
        (fun t ↦ meanZeroProj (liftZeroMeanTraj L T φ₀ (unweightPMX W V).toFun t)) ∧
      MemX T (2 + p)
        (fun t ↦ meanZeroProj (liftZeroMeanTraj L T φ₀ (unweightPMX W V).toFun t)) ∧
      IsMildKSSolution L T φ₀ (liftZeroMeanTraj L T φ₀ (unweightPMX W V).toFun) := by
  let ψ : SpaceTimePMX 2 T (1 - p) (2 + p) := unweightPMX W V
  have hproj :
      (fun t ↦ meanZeroProj (liftZeroMeanTraj L T φ₀ ψ.toFun t)) = ψ.toFun := by
    funext t; exact meanZeroProj_liftZeroMeanTraj L T φ₀ ψ.mean_zero t
  refine ⟨?_, ?_, ?_⟩
  · rw [hproj]; exact ψ.mem_PM
  · rw [hproj]; exact ψ.mem_X
  · refine isMildKSSolution_liftZeroMeanTraj L T φ₀ ψ.mean_zero ?_ ?_
    · intro t ht k hk
      have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ timeIoo T := Ioo_subset_timeIoo ht
      have hsum : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
          Summable fun j : Fin 2 → ℤ ↦
            ksWeightedNonlinTerm W s.toNNReal (V.toFun s.toNNReal) (V.toFun s.toNNReal) k j := by
        have h_ae := ae_mono (Measure.restrict_mono hsub le_rfl)
          (ae_summable_ksWeightedNonlinTerm_2D hL W hp0 V V)
        filter_upwards [h_ae] with s hs
        simpa only [SpaceTimePMX.toFun_eq_coe] using hs k hk
      have hint := integrableOn_ksWeightedDuhamelIntegrand_2D hL W hp0 V V ht hk
      have hV_k : fourierCoeffDist (V.toFun t) k =
          ksWeightedLinCoeff W φ₀ t k -
            (2 : ℂ)⁻¹ * ksWeightedBilinCoeff W V.toFun V.toFun t k := by
        have hcoeff := congrArg (fun H ↦ fourierCoeffDist (H t) k) hV
        simp only [SpaceTimePMX.sub_apply, SpaceTimePMX.smul_apply, fourierCoeffDist_sub,
          fourierCoeffDist_smul, smul_eq_mul, fourierCoeffDist_ksWeightedSemigroupPMX,
          fourierCoeffDist_ksWeightedBilinPMX_2D] at hcoeff
        have hlin : ksWeightedLinCoeff W ψ₀.toDist t k = ksWeightedLinCoeff W φ₀ t k := by
          simp only [ksWeightedLinCoeff_def, hψ₀, fourierCoeffDist_meanZeroProj_of_ne φ₀ hk]
        simpa only [SpaceTimePMX.toFun_eq_coe, hlin] using hcoeff
      have hum := unweight_mild_eq W φ₀ V.toFun ht hk hsum hint hV_k
      have hterm_eq : ∀ (s : ℝ) (j : Fin 2 → ℤ),
          ksNonlinTerm L ((unweightPMX W V).toFun s.toNNReal)
            ((unweightPMX W V).toFun s.toNNReal) k j =
            ksNonlinTerm L (unweightDist W s.toNNReal (V.toFun s.toNNReal))
              (unweightDist W s.toNNReal (V.toFun s.toNNReal)) k j := fun s j ↦ by
        simp only [ksNonlinTerm_def, SpaceTimePMX.toFun_eq_coe, fourierCoeffDist_unweightPMX,
          fourierCoeffDist_unweightDist]
      have hcoeff_eq : ∀ s : ℝ,
          ksNonlinCoeff L ((unweightPMX W V).toFun s.toNNReal)
            ((unweightPMX W V).toFun s.toNNReal) k =
            ksNonlinCoeff L (unweightDist W s.toNNReal (V.toFun s.toNNReal))
              (unweightDist W s.toNNReal (V.toFun s.toNNReal)) k := fun s ↦ by
        simp only [ksNonlinCoeff_def, hterm_eq]
      refine ⟨hum.1.mono fun s hs ↦ ?_, ?_, ?_⟩
      · simpa only [← hterm_eq] using hs
      · simpa only [← hcoeff_eq] using hum.2.1
      · have hfc : fourierCoeffDist ((unweightPMX W V).toFun t) k =
            fourierCoeffDist (unweightDist W t (V.toFun t)) k := by
          simp only [SpaceTimePMX.toFun_eq_coe, fourierCoeffDist_unweightPMX,
            fourierCoeffDist_unweightDist]
        rw [hfc]; simp only [hcoeff_eq]; exact hum.2.2
    · intro t ht
      exact ksNonlin_zero_mode_PMX L (by linarith : 2 ≤ (1 - p) + (2 + p)) ψ ht

/-- **Theorem 7** (`\label{n=2PseudomeasureTheorem}` in `arXiv:2308.08078`):
For `0 < p < 1 / 2` and any horizon `T > 0` (with `T = ⊤` allowed under Case A), there exists
`ε > 0` such that whenever `‖ℙ φ₀‖_{PM^{1-p}} < ε`, the 2D Kuramoto-Sivashinsky initial value
problem \eqref{KSEquationOriginal}, \eqref{data} admits a mild solution `φ` with
`ℙ φ ∈ \mathcal{PM}^{1-p} \cap \mathcal{X}^{2+p}`. -/
theorem n2_pseudomeasure_theorem {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (φ₀ : PeriodicDist 2 ℂ) (hφ₀ : MemPseudomeasure (1 - p) (meanZeroProj φ₀)),
      ‖(⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hφ₀⟩ :
        ZeroMeanPM 2 ℂ (1 - p))‖ < ε →
      ∃ φ : NNReal → PeriodicDist 2 ℂ,
        MemPM (1 - p) (fun t ↦ meanZeroProj (φ t)) ∧
        MemX T (2 + p) (fun t ↦ meanZeroProj (φ t)) ∧
        IsMildKSSolution L T φ₀ φ := by
  obtain ⟨M₁, hM₁_ge, hM₁⟩ := exists_M1 hL hCase.symm
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_M2 hL
  let W : KSWeight L T := KSWeight.unweighted (zero_lt_one.trans_le hM₁_ge) hM₁ hM₂_pos hM₂
  let C : ℝ := W.C₁ + ksKernelSumConst hL W (1 + 2 * p)
  have hC_pos : 0 < C := add_pos W.C₁_pos
    (ksKernelSumConst_pos hL W (by norm_num; linarith : (1 + 2 * p) - 4 < -((2 : ℕ) : ℝ)))
  let A : ℝ := 2 * 2 ^ p * ksScaleMax L * C ^ 2
  have hA_pos : 0 < A := by have := ksScaleMax_pos hL; positivity
  refine ⟨A⁻¹, inv_pos.2 hA_pos, fun φ₀ hφ₀ hnorm ↦ ?_⟩
  let ψ₀ : ZeroMeanPM 2 ℂ (1 - p) :=
    ⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hφ₀⟩
  have hsmall : A * ‖ψ₀‖ < 1 := by
    calc
      A * ‖ψ₀‖ < A * A⁻¹ := mul_lt_mul_of_pos_left hnorm hA_pos
      _ = 1 := mul_inv_cancel₀ hA_pos.ne'
  obtain ⟨V, hV, _⟩ := ksWeightedSolPMX_2D_exists hL hCase W hp0 hp1 ψ₀ hsmall
  exact ⟨liftZeroMeanTraj L T φ₀ (unweightPMX W V).toFun,
    ksWeightedSolPMX_2D_mild hL hCase W hp0 hp1 φ₀ rfl hV⟩

end Papers.arxiv_2308_08078
