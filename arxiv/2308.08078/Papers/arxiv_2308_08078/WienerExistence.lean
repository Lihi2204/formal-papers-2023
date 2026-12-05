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

public import Papers.arxiv_2308_08078.WienerBilinear

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Existence of Kuramoto-Sivashinsky Solutions with Data in $Y^{-1}$

This module completes Section 3 (`\label{wienerDataBilinearSection}`, Theorem `\label{existY-1}`)
of Ambrose--Lopes Filho--Nussenzveig Lopes (`arXiv:2308.08078`): constructing the continuous
bilinear weighted Duhamel operator `ksWeightedBilinYX` on `SpaceTimeYX n T (-1) 3`, proving
`k = 0` mode integrability, proving weighted fixed-point existence and unweighting to mild
solutions, and establishing Theorem 2 (`existY_neg_one`).

## Main declarations

* `ksWeightedBilinYX`, `fourierCoeffDist_ksWeightedBilinYX`,
  `normY_ksWeightedBilinYX_le`, `normX_ksWeightedBilinYX_le`,
  `norm_ksWeightedBilinYX_le`, `opNorm_ksWeightedBilinYX_le`: continuous bilinear weighted
  Duhamel operator on `SpaceTimeYX n T (-1) 3` and its bounds \eqref{BFGY-1}, \eqref{BFGestY-1X3}.
* `ksNonlin_zero_mode_YX`: a.e. summability and integrability of the `k = 0` nonlinear mode.
* `ksWeightedSolYX_exists`, `ksWeightedSolYX_mild`: Banach fixed-point existence in
  `SpaceTimeYX n T (-1) 3` and unweighting/lifting to a mild solution `IsMildKSSolution`.
* `existY_neg_one`: Theorem 2.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2308_08078

open Fourier

/-! ### 1. Construction and Operator-Norm Bounds of `ksWeightedBilinYX` -/

private noncomputable def ksWeightedBilinYXFun {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) : SpaceTimeYX n T (-1) 3 :=
  let col : (Fin n → ℤ) → ℝ≥0∞ := fun k ↦
    ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j)
  let hcol_sum : (∑' k : Fin n → ℤ, col k) =
      ENNReal.ofReal (normX T 3 F.toFun * normY (-1) G.toFun +
        normY (-1) F.toFun * normX T 3 G.toFun) :=
    tsum_tsum_lintegral_wienerMajorant F G
  let hcol_lt : ∀ k : Fin n → ℤ, col k < ⊤ := fun k ↦
    (le_tsum _ k).trans_lt (hcol_sum ▸ ENNReal.ofReal_lt_top)
  let yMaj : (Fin n → ℤ) → ℝ := fun k ↦ (ENNReal.ofReal (wienerBilinYConst L W) * col k).toReal
  let xMaj : (Fin n → ℤ) → ℝ := fun k ↦ (ENNReal.ofReal (wienerBilinXConst hL W) * col k).toReal
  have hy_lt : ∀ k : Fin n → ℤ, ENNReal.ofReal (wienerBilinYConst L W) * col k < ⊤ := fun k ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hcol_lt k)
  have hx_lt : ∀ k : Fin n → ℤ, ENNReal.ofReal (wienerBilinXConst hL W) * col k < ⊤ := fun k ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hcol_lt k)
  have hy_pt : ∀ t : NNReal, ∀ k : Fin n → ℤ,
      freqWeight (-1) k * ‖ksWeightedBilinCoeff W F.toFun G.toFun t k‖ ≤ yMaj k := by
    intro t k
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hy_lt k).ne]
    exact normY_ksWeightedBilinCoeff_col_le hL W F G t k
  have hmeas_b : ∀ k : Fin n → ℤ, AEStronglyMeasurable
      (fun t : ℝ ↦ ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k)
      (volume.restrict (timeIoo T)) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simpa using (aestronglyMeasurable_const (b := (0 : ℂ)))
    obtain ⟨hmc, hic⟩ := integrableOn_ksWeightedNonlinCoeff_YX hL W F G hk
    exact aestronglyMeasurable_ksWeightedBilinCoeff W k hmc fun t ht ↦
      hic.mono_set (by
        have h1 := mem_timeIoo.1 ht
        simpa [Real.coe_toNNReal t h1.1.le] using Ioo_subset_timeIoo h1.2.le)
  have hint_b : ∀ k : Fin n → ℤ, IntegrableOn
      (fun t : ℝ ↦ ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) (timeIoo T) volume := by
    intro k
    have hlt : (∫⁻ t in timeIoo T,
        ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ₑ) < ⊤ := by
      have hcol_x := (lintegral_normX_ksWeightedBilinCoeff_col_le hL hCase W F G k).trans_lt
        (hx_lt k)
      have hfw_pos : 0 < freqWeight 3 k := freqWeight_pos 3 k
      have heq : (∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight 3 k *
            ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)) =
          ENNReal.ofReal (freqWeight 3 k) * ∫⁻ t in timeIoo T,
            ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ₑ := by
        have hfn : (fun t : ℝ ↦ ENNReal.ofReal (freqWeight 3 k *
              ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)) =
            fun t : ℝ ↦ ENNReal.ofReal (freqWeight 3 k) *
              ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ₑ := by
          ext t; rw [ENNReal.ofReal_mul hfw_pos.le, ofReal_norm]
        rw [hfn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [SpaceTimeYX.toFun_eq_coe] at heq
      rw [heq] at hcol_x
      rcases ENNReal.mul_lt_top_iff.1 hcol_x with ⟨_, hlt⟩ | h0 | h0
      · exact hlt
      · exact absurd h0 (ENNReal.ofReal_pos.2 hfw_pos).ne'
      · simp only [SpaceTimeYX.toFun_eq_coe]; rw [h0]; exact bot_lt_top
    exact ⟨(hmeas_b k).norm, hasFiniteIntegral_iff_eNorm.2 (by simpa using hlt)⟩
  have hsum_yMaj : Summable yMaj := by
    refine summable_ofReal_of_tsum_ne_top_yx (fun _ ↦ ENNReal.toReal_nonneg) ?_
    have h1 : (∑' k : Fin n → ℤ, ENNReal.ofReal (yMaj k)) =
        ENNReal.ofReal (wienerBilinYConst L W) * ∑' k : Fin n → ℤ, col k := by
      simp_rw [yMaj, ENNReal.ofReal_toReal (hy_lt _).ne]
      exact ENNReal.tsum_mul_left
    rw [h1, hcol_sum]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hx_pt : ∀ k : Fin n → ℤ,
      freqWeight 3 k * ∫ t in timeIoo T,
        ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ ≤ xMaj k := by
    intro k
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hx_lt k).ne,
      ENNReal.ofReal_mul (freqWeight_nonneg _ _),
      ofReal_integral_eq_lintegral_ofReal (hint_b k) (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have heq : (∫⁻ a in timeIoo T, ENNReal.ofReal (freqWeight 3 k) *
          ENNReal.ofReal ‖ksWeightedBilinCoeff W F.toFun G.toFun a.toNNReal k‖) =
        ∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight 3 k *
          ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) := by
      refine lintegral_congr fun t ↦ ?_
      rw [← ENNReal.ofReal_mul (freqWeight_nonneg _ _)]
    rw [heq]
    exact lintegral_normX_ksWeightedBilinCoeff_col_le hL hCase W F G k
  have hsum_xMaj : Summable xMaj := by
    refine summable_ofReal_of_tsum_ne_top_yx (fun _ ↦ ENNReal.toReal_nonneg) ?_
    have h1 : (∑' k : Fin n → ℤ, ENNReal.ofReal (xMaj k)) =
        ENNReal.ofReal (wienerBilinXConst hL W) * ∑' k : Fin n → ℤ, col k := by
      simp_rw [xMaj, ENNReal.ofReal_toReal (hx_lt _).ne]
      exact ENNReal.tsum_mul_left
    rw [h1, hcol_sum]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hbdd : ∀ k : Fin n → ℤ,
      BddAbove (range fun t : NNReal ↦ ‖ksWeightedBilinCoeff W F.toFun G.toFun t k‖) := fun k ↦
    ⟨yMaj k / freqWeight (-1) k, by
      rintro _ ⟨t, rfl⟩
      rw [le_div_iff₀ (freqWeight_pos (-1) k), mul_comm]
      exact hy_pt t k⟩
  SpaceTimeYX.ofModeTraj (fun t k ↦ ksWeightedBilinCoeff W F.toFun G.toFun t k)
    (fun t ↦ ksWeightedBilinCoeff_zero_mode W F.toFun G.toFun t)
    (fun t ht k ↦ by simp [ksWeightedBilinCoeff_def, ht])
    hmeas_b
    hbdd
    (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg _ _)
        (Real.sSup_nonneg fun _ ⟨_, ht⟩ ↦ ht ▸ norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (csSup_le (range_nonempty _) (by
        rintro _ ⟨t, rfl⟩
        rw [le_div_iff₀ (freqWeight_pos (-1) k), mul_comm]
        exact hy_pt t k)) (freqWeight_nonneg _ _))
      (hsum_yMaj.congr fun k ↦ (mul_div_cancel₀ _ (freqWeight_pos (-1) k).ne').symm))
    hint_b
    (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg _ _) (integral_nonneg fun _ ↦ norm_nonneg _))
      hx_pt hsum_xMaj)

private theorem fourierCoeffDist_ksWeightedBilinYXFun {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) (t : NNReal) (k : Fin n → ℤ) :
    fourierCoeffDist (ksWeightedBilinYXFun hL hCase W F G t) k =
      ksWeightedBilinCoeff W F.toFun G.toFun t k := by
  rw [ksWeightedBilinYXFun]
  exact SpaceTimeYX.fourierCoeffDist_ofModeTraj _ _ _ _ _ _ _ _ t k

private theorem ksWeightedBilinYXFun_normY_le {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) :
    normY (-1) (ksWeightedBilinYXFun hL hCase W F G).toFun ≤
      wienerBilinYConst L W * (normX T 3 F.toFun * normY (-1) G.toFun +
        normY (-1) F.toFun * normX T 3 G.toFun) := by
  let col : (Fin n → ℤ) → ℝ≥0∞ := fun k ↦
    ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j)
  have hcol_sum : (∑' k : Fin n → ℤ, col k) =
      ENNReal.ofReal (normX T 3 F.toFun * normY (-1) G.toFun +
        normY (-1) F.toFun * normX T 3 G.toFun) :=
    tsum_tsum_lintegral_wienerMajorant F G
  have htsum : (∑' k : Fin n → ℤ, ENNReal.ofReal (freqWeight (-1) k *
        modeSup (ksWeightedBilinYXFun hL hCase W F G).toFun k)) ≤
      ENNReal.ofReal (wienerBilinYConst L W * (normX T 3 F.toFun * normY (-1) G.toFun +
        normY (-1) F.toFun * normX T 3 G.toFun)) := by
    have hpt : ∀ k : Fin n → ℤ, ENNReal.ofReal (freqWeight (-1) k *
          modeSup (ksWeightedBilinYXFun hL hCase W F G).toFun k) ≤
        ENNReal.ofReal (wienerBilinYConst L W) * col k := by
      intro k
      have hcol_lt : col k < ⊤ := (le_tsum _ k).trans_lt (hcol_sum ▸ ENNReal.ofReal_lt_top)
      have hy_lt : ENNReal.ofReal (wienerBilinYConst L W) * col k < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcol_lt
      rw [← ENNReal.ofReal_toReal hy_lt.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsup : modeSup (ksWeightedBilinYXFun hL hCase W F G).toFun k ≤
          (ENNReal.ofReal (wienerBilinYConst L W) * col k).toReal / freqWeight (-1) k := by
        refine modeSup_le fun t ↦ ?_
        rw [SpaceTimeYX.toFun_eq_coe, fourierCoeffDist_ksWeightedBilinYXFun,
          le_div_iff₀ (freqWeight_pos (-1) k), mul_comm,
          ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hy_lt.ne]
        exact normY_ksWeightedBilinCoeff_col_le hL W F G t k
      have hmul := mul_le_mul_of_nonneg_left hsup (freqWeight_nonneg (-1) k)
      rwa [mul_div_cancel₀ _ (freqWeight_pos (-1) k).ne'] at hmul
    calc
      (∑' k : Fin n → ℤ, ENNReal.ofReal (freqWeight (-1) k *
            modeSup (ksWeightedBilinYXFun hL hCase W F G).toFun k))
        ≤ ∑' k : Fin n → ℤ, ENNReal.ofReal (wienerBilinYConst L W) * col k :=
          tsum_le_tsum hpt
      _ = ENNReal.ofReal (wienerBilinYConst L W) * ∑' k : Fin n → ℤ, col k :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (wienerBilinYConst L W * (normX T 3 F.toFun * normY (-1) G.toFun +
            normY (-1) F.toFun * normX T 3 G.toFun)) := by
          rw [hcol_sum, ← ENNReal.ofReal_mul (wienerBilinYConst_pos hL W).le]
  have hsumY := ((memY_def (-1) _).1 (ksWeightedBilinYXFun hL hCase W F G).mem_Y).2
  rw [← ENNReal.ofReal_le_ofReal_iff (by
    exact mul_nonneg (wienerBilinYConst_pos hL W).le (add_nonneg
      (mul_nonneg (normX_nonneg _ _ _) (normY_nonneg _ _))
      (mul_nonneg (normY_nonneg _ _) (normX_nonneg _ _ _)))),
    normY_def, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (freqWeight_nonneg _ _) (modeSup_nonneg _ _)) hsumY]
  exact htsum

private theorem ksWeightedBilinYXFun_normX_le {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) :
    normX T 3 (ksWeightedBilinYXFun hL hCase W F G).toFun ≤
      wienerBilinXConst hL W * (normX T 3 F.toFun * normY (-1) G.toFun +
        normY (-1) F.toFun * normX T 3 G.toFun) := by
  let col : (Fin n → ℤ) → ℝ≥0∞ := fun k ↦
    ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j)
  have hcol_sum : (∑' k : Fin n → ℤ, col k) =
      ENNReal.ofReal (normX T 3 F.toFun * normY (-1) G.toFun +
        normY (-1) F.toFun * normX T 3 G.toFun) :=
    tsum_tsum_lintegral_wienerMajorant F G
  have hX := (memX_def T 3 _).1 (ksWeightedBilinYXFun hL hCase W F G).mem_X
  have htsum : (∑' k : Fin n → ℤ, ENNReal.ofReal (freqWeight 3 k * ∫ t in timeIoo T,
        ‖fourierCoeffDist ((ksWeightedBilinYXFun hL hCase W F G).toFun t.toNNReal) k‖)) ≤
      ENNReal.ofReal (wienerBilinXConst hL W * (normX T 3 F.toFun * normY (-1) G.toFun +
        normY (-1) F.toFun * normX T 3 G.toFun)) := by
    have hpt : ∀ k : Fin n → ℤ, ENNReal.ofReal (freqWeight 3 k * ∫ t in timeIoo T,
          ‖fourierCoeffDist ((ksWeightedBilinYXFun hL hCase W F G).toFun t.toNNReal) k‖) ≤
        ENNReal.ofReal (wienerBilinXConst hL W) * col k := by
      intro k
      have heq_int : ∫ t in timeIoo T,
          ‖fourierCoeffDist ((ksWeightedBilinYXFun hL hCase W F G).toFun t.toNNReal) k‖ =
          ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ := by
        simp only [SpaceTimeYX.toFun_eq_coe, fourierCoeffDist_ksWeightedBilinYXFun]
      have hint_k : IntegrableOn (fun t : ℝ ↦
          ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) (timeIoo T) volume := by
        simpa only [SpaceTimeYX.toFun_eq_coe, fourierCoeffDist_ksWeightedBilinYXFun] using hX.1 k
      rw [heq_int, ENNReal.ofReal_mul (freqWeight_nonneg _ _),
        ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ ↦ norm_nonneg _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have heq_l : (∫⁻ a in timeIoo T, ENNReal.ofReal (freqWeight 3 k) *
            ENNReal.ofReal ‖ksWeightedBilinCoeff W F.toFun G.toFun a.toNNReal k‖) =
          ∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight 3 k *
            ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) :=
        lintegral_congr fun _ ↦ (ENNReal.ofReal_mul (freqWeight_nonneg _ _)).symm
      rw [heq_l]
      exact lintegral_normX_ksWeightedBilinCoeff_col_le hL hCase W F G k
    calc
      (∑' k : Fin n → ℤ, ENNReal.ofReal (freqWeight 3 k * ∫ t in timeIoo T,
            ‖fourierCoeffDist ((ksWeightedBilinYXFun hL hCase W F G).toFun t.toNNReal) k‖))
        ≤ ∑' k : Fin n → ℤ, ENNReal.ofReal (wienerBilinXConst hL W) * col k :=
          tsum_le_tsum hpt
      _ = ENNReal.ofReal (wienerBilinXConst hL W) * ∑' k : Fin n → ℤ, col k :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (wienerBilinXConst hL W * (normX T 3 F.toFun * normY (-1) G.toFun +
            normY (-1) F.toFun * normX T 3 G.toFun)) := by
          rw [hcol_sum, ← ENNReal.ofReal_mul (wienerBilinXConst_pos hL W).le]
  rw [← ENNReal.ofReal_le_ofReal_iff (by
    exact mul_nonneg (wienerBilinXConst_pos hL W).le (add_nonneg
      (mul_nonneg (normX_nonneg _ _ _) (normY_nonneg _ _))
      (mul_nonneg (normY_nonneg _ _) (normX_nonneg _ _ _)))),
    normX_def, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (freqWeight_nonneg _ _) (integral_nonneg fun _ ↦ norm_nonneg _)) hX.2]
  exact htsum

private theorem norm_ksWeightedBilinYXFun_le {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) :
    ‖ksWeightedBilinYXFun hL hCase W F G‖ ≤
      (wienerBilinYConst L W + wienerBilinXConst hL W) * ‖F‖ * ‖G‖ := by
  have hY := ksWeightedBilinYXFun_normY_le hL hCase W F G
  have hX := ksWeightedBilinYXFun_normX_le hL hCase W F G
  have hprod : normX T 3 F.toFun * normY (-1) G.toFun +
      normY (-1) F.toFun * normX T 3 G.toFun ≤ ‖F‖ * ‖G‖ := by
    rw [SpaceTimeYX.norm_def, SpaceTimeYX.norm_def]
    nlinarith [normY_nonneg (-1) F.toFun, normX_nonneg T 3 F.toFun,
      normY_nonneg (-1) G.toFun, normX_nonneg T 3 G.toFun]
  rw [SpaceTimeYX.norm_def]
  have h1 : normY (-1) (ksWeightedBilinYXFun hL hCase W F G).toFun +
      normX T 3 (ksWeightedBilinYXFun hL hCase W F G).toFun ≤
      (wienerBilinYConst L W + wienerBilinXConst hL W) *
        (normX T 3 F.toFun * normY (-1) G.toFun + normY (-1) F.toFun * normX T 3 G.toFun) := by
    linarith
  have hc : 0 ≤ wienerBilinYConst L W + wienerBilinXConst hL W :=
    add_nonneg (wienerBilinYConst_pos hL W).le (wienerBilinXConst_pos hL W).le
  exact (h1.trans (mul_le_mul_of_nonneg_left hprod hc)).trans_eq (mul_assoc _ _ _).symm

private theorem ksWeightedBilinCoeff_add_left_YX {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T)
    (F₁ F₂ G : SpaceTimeYX n T (-1) 3) (t : NNReal) (k : Fin n → ℤ) :
    ksWeightedBilinCoeff W (F₁ + F₂).toFun G.toFun t k =
      ksWeightedBilinCoeff W F₁.toFun G.toFun t k +
        ksWeightedBilinCoeff W F₂.toFun G.toFun t k := by
  by_cases h : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp only [ksWeightedBilinCoeff_def, h, ↓reduceIte, add_zero]
  push Not at h
  obtain ⟨hk, ht⟩ := h
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ ht hk, ksWeightedBilinCoeff_eq_of_le W _ _ ht hk,
    ksWeightedBilinCoeff_eq_of_le W _ _ ht hk]
  have hint1 := integrableOn_ksWeightedDuhamelIntegrand_YX hL W F₁ G ht hk
  have hint2 := integrableOn_ksWeightedDuhamelIntegrand_YX hL W F₂ G ht hk
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ timeIoo T := Ioo_subset_timeIoo ht
  have hs1 := ae_mono (Measure.restrict_mono hsub le_rfl)
    (ae_summable_ksWeightedNonlinTerm_YX hL W F₁ G)
  have hs2 := ae_mono (Measure.restrict_mono hsub le_rfl)
    (ae_summable_ksWeightedNonlinTerm_YX hL W F₂ G)
  have hae : (fun s : ℝ ↦ ksWeightedDuhamelIntegrand W (F₁ + F₂).toFun G.toFun t k s)
      =ᵐ[volume.restrict (Ioo 0 (t : ℝ))]
      fun s : ℝ ↦ ksWeightedDuhamelIntegrand W F₁.toFun G.toFun t k s +
        ksWeightedDuhamelIntegrand W F₂.toFun G.toFun t k s := by
    filter_upwards [hs1, hs2] with s h1 h2
    simp only [ksWeightedDuhamelIntegrand_def, ksWeightedNonlinCoeff_def,
      SpaceTimeYX.toFun_eq_coe, SpaceTimeYX.add_apply, ksWeightedNonlinTerm_add_left]
    rw [(h1 k hk).tsum_add (h2 k hk), mul_add]
  simp only [SpaceTimeYX.toFun_eq_coe] at hae ⊢
  rw [integral_congr_ae hae, integral_add hint1 hint2]

private theorem ksWeightedBilinCoeff_add_right_YX {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T)
    (F G₁ G₂ : SpaceTimeYX n T (-1) 3) (t : NNReal) (k : Fin n → ℤ) :
    ksWeightedBilinCoeff W F.toFun (G₁ + G₂).toFun t k =
      ksWeightedBilinCoeff W F.toFun G₁.toFun t k +
        ksWeightedBilinCoeff W F.toFun G₂.toFun t k := by
  by_cases h : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp only [ksWeightedBilinCoeff_def, h, ↓reduceIte, add_zero]
  push Not at h
  obtain ⟨hk, ht⟩ := h
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ ht hk, ksWeightedBilinCoeff_eq_of_le W _ _ ht hk,
    ksWeightedBilinCoeff_eq_of_le W _ _ ht hk]
  have hint1 := integrableOn_ksWeightedDuhamelIntegrand_YX hL W F G₁ ht hk
  have hint2 := integrableOn_ksWeightedDuhamelIntegrand_YX hL W F G₂ ht hk
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ timeIoo T := Ioo_subset_timeIoo ht
  have hs1 := ae_mono (Measure.restrict_mono hsub le_rfl)
    (ae_summable_ksWeightedNonlinTerm_YX hL W F G₁)
  have hs2 := ae_mono (Measure.restrict_mono hsub le_rfl)
    (ae_summable_ksWeightedNonlinTerm_YX hL W F G₂)
  have hae : (fun s : ℝ ↦ ksWeightedDuhamelIntegrand W F.toFun (G₁ + G₂).toFun t k s)
      =ᵐ[volume.restrict (Ioo 0 (t : ℝ))]
      fun s : ℝ ↦ ksWeightedDuhamelIntegrand W F.toFun G₁.toFun t k s +
        ksWeightedDuhamelIntegrand W F.toFun G₂.toFun t k s := by
    filter_upwards [hs1, hs2] with s h1 h2
    simp only [ksWeightedDuhamelIntegrand_def, ksWeightedNonlinCoeff_def,
      SpaceTimeYX.toFun_eq_coe, SpaceTimeYX.add_apply, ksWeightedNonlinTerm_add_right]
    rw [(h1 k hk).tsum_add (h2 k hk), mul_add]
  simp only [SpaceTimeYX.toFun_eq_coe] at hae ⊢
  rw [integral_congr_ae hae, integral_add hint1 hint2]

private theorem ksWeightedBilinCoeff_smul_left_YX {n : ℕ} {L : Fin n → ℝ}
    {T : ℝ≥0∞} (W : KSWeight L T) (c : ℂ) (F G : SpaceTimeYX n T (-1) 3)
    (t : NNReal) (k : Fin n → ℤ) :
    ksWeightedBilinCoeff W (c • F).toFun G.toFun t k =
      c * ksWeightedBilinCoeff W F.toFun G.toFun t k := by
  by_cases h : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp only [ksWeightedBilinCoeff_def, h, ↓reduceIte, mul_zero]
  push Not at h
  obtain ⟨hk, ht⟩ := h
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ ht hk, ksWeightedBilinCoeff_eq_of_le W _ _ ht hk,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [ksWeightedDuhamelIntegrand_def, ksWeightedNonlinCoeff_def,
    SpaceTimeYX.toFun_eq_coe, SpaceTimeYX.smul_apply, ksWeightedNonlinTerm_smul_left,
    tsum_mul_left]
  ring

private theorem ksWeightedBilinCoeff_smul_right_YX {n : ℕ} {L : Fin n → ℝ}
    {T : ℝ≥0∞} (W : KSWeight L T) (c : ℂ) (F G : SpaceTimeYX n T (-1) 3)
    (t : NNReal) (k : Fin n → ℤ) :
    ksWeightedBilinCoeff W F.toFun (c • G).toFun t k =
      c * ksWeightedBilinCoeff W F.toFun G.toFun t k := by
  by_cases h : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp only [ksWeightedBilinCoeff_def, h, ↓reduceIte, mul_zero]
  push Not at h
  obtain ⟨hk, ht⟩ := h
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ ht hk, ksWeightedBilinCoeff_eq_of_le W _ _ ht hk,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [ksWeightedDuhamelIntegrand_def, ksWeightedNonlinCoeff_def,
    SpaceTimeYX.toFun_eq_coe, SpaceTimeYX.smul_apply, ksWeightedNonlinTerm_smul_right,
    tsum_mul_left]
  ring

/-- Continuous bilinear weighted Duhamel operator on `SpaceTimeYX n T (-1) 3` for arbitrary
`W : KSWeight L T`. -/
def ksWeightedBilinYX {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) :
    SpaceTimeYX n T (-1) 3 →L[ℂ] SpaceTimeYX n T (-1) 3 →L[ℂ] SpaceTimeYX n T (-1) 3 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (ksWeightedBilinYXFun hL hCase W)
      (fun F₁ F₂ G ↦ by
        ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
        simp only [SpaceTimeYX.toFun_eq_coe, SpaceTimeYX.add_apply, fourierCoeffDist_add,
          fourierCoeffDist_ksWeightedBilinYXFun]
        exact ksWeightedBilinCoeff_add_left_YX hL W F₁ F₂ G t k)
      (fun c F G ↦ by
        ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
        simp only [SpaceTimeYX.toFun_eq_coe, SpaceTimeYX.smul_apply, fourierCoeffDist_smul,
          smul_eq_mul, fourierCoeffDist_ksWeightedBilinYXFun]
        exact ksWeightedBilinCoeff_smul_left_YX W c F G t k)
      (fun F G₁ G₂ ↦ by
        ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
        simp only [SpaceTimeYX.toFun_eq_coe, SpaceTimeYX.add_apply, fourierCoeffDist_add,
          fourierCoeffDist_ksWeightedBilinYXFun]
        exact ksWeightedBilinCoeff_add_right_YX hL W F G₁ G₂ t k)
      (fun c F G ↦ by
        ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
        simp only [SpaceTimeYX.toFun_eq_coe, SpaceTimeYX.smul_apply, fourierCoeffDist_smul,
          smul_eq_mul, fourierCoeffDist_ksWeightedBilinYXFun]
        exact ksWeightedBilinCoeff_smul_right_YX W c F G t k))
    (wienerBilinYConst L W + wienerBilinXConst hL W)
    (norm_ksWeightedBilinYXFun_le hL hCase W)

/-- Fourier coefficients of `ksWeightedBilinYX hL hCase W F G t` equal
`ksWeightedBilinCoeff W F.toFun G.toFun t`. -/
@[simp] theorem fourierCoeffDist_ksWeightedBilinYX {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) (t : NNReal) (k : Fin n → ℤ) :
    fourierCoeffDist (ksWeightedBilinYX hL hCase W F G t) k =
      ksWeightedBilinCoeff W F.toFun G.toFun t k :=
  fourierCoeffDist_ksWeightedBilinYXFun hL hCase W F G t k

/-- The `\mathcal{Y}^{-1}` norm bound on `ksWeightedBilinYX`. -/
theorem normY_ksWeightedBilinYX_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) :
    normY (-1) (ksWeightedBilinYX hL hCase W F G).toFun ≤
      wienerBilinYConst L W * (normX T 3 F.toFun * normY (-1) G.toFun +
        normY (-1) F.toFun * normX T 3 G.toFun) := by
  change normY (-1) (ksWeightedBilinYXFun hL hCase W F G).toFun ≤ _
  exact ksWeightedBilinYXFun_normY_le hL hCase W F G

/-- The `\mathcal{X}^3` norm bound on `ksWeightedBilinYX`. -/
theorem normX_ksWeightedBilinYX_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) :
    normX T 3 (ksWeightedBilinYX hL hCase W F G).toFun ≤
      wienerBilinXConst hL W * (normX T 3 F.toFun * normY (-1) G.toFun +
        normY (-1) F.toFun * normX T 3 G.toFun) := by
  change normX T 3 (ksWeightedBilinYXFun hL hCase W F G).toFun ≤ _
  exact ksWeightedBilinYXFun_normX_le hL hCase W F G

/-- Full `SpaceTimeYX` norm bound on `ksWeightedBilinYX`. -/
theorem norm_ksWeightedBilinYX_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) :
    ‖ksWeightedBilinYX hL hCase W F G‖ ≤
      (wienerBilinYConst L W + wienerBilinXConst hL W) * ‖F‖ * ‖G‖ := by
  change ‖ksWeightedBilinYXFun hL hCase W F G‖ ≤ _
  exact norm_ksWeightedBilinYXFun_le hL hCase W F G

/-- Operator-norm bound on `ksWeightedBilinYX`. -/
theorem opNorm_ksWeightedBilinYX_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) :
    ‖ksWeightedBilinYX hL hCase W‖ ≤ wienerBilinYConst L W + wienerBilinXConst hL W :=
  ContinuousLinearMap.opNorm_le_of_bilinear_bound _
    (add_nonneg (wienerBilinYConst_pos hL W).le (wienerBilinXConst_pos hL W).le)
    (norm_ksWeightedBilinYX_le hL hCase W)

/-! ### 2. Zero-Mode Integrability, Weighted Fixed Point, Mild Lift, and Theorem 2 -/

private theorem norm_ksNonlinTerm_zero_mode_YX_le {n : ℕ} [NeZero n] (L : Fin n → ℝ)
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (F : SpaceTimeYX n T (-1) 3) (s : ℝ) (j : Fin n → ℤ) :
    ‖ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j‖ ≤
      (ksScaleMax L * normY (-1) F.toFun) *
        (freqWeight 3 j * ‖fourierCoeffDist (F s.toNNReal) j‖) := by
  have hsc : 0 ≤ ksScaleMax L := (ksScaleMax_pos hL).le
  have hC0 : 0 ≤ ksScaleMax L * normY (-1) F.toFun :=
    mul_nonneg hsc (normY_nonneg (-1) F.toFun)
  by_cases hj : j = 0
  · subst hj
    simp only [ksNonlinTerm_zero_right, norm_zero]
    exact mul_nonneg hC0 (mul_nonneg (freqWeight_nonneg 3 0) (norm_nonneg _))
  have hnorm_pos := norm_intVec_pos_of_ne_zero hj
  have hterm_norm : ‖ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j‖ =
      ksFreqSq L j * ‖fourierCoeffDist (F s.toNNReal) (-j)‖ *
        ‖fourierCoeffDist (F s.toNNReal) j‖ := by
    rw [ksNonlinTerm_def, ksInner_zero_left, zero_sub]
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (ksFreqSq_nonneg L j)]
  have hYneg : ‖intVec j‖⁻¹ * ‖fourierCoeffDist (F s.toNNReal) (-j)‖ ≤ normY (-1) F.toFun := by
    have h1 := SpaceTimeYX.freqWeight_mul_norm_le_normY F s.toNNReal (-j)
    simpa [freqWeight_of_ne_zero (-1) (neg_ne_zero.2 hj), Real.rpow_neg_one, intVec_neg,
      norm_neg] using h1
  have hpow3 : freqWeight 3 j = ‖intVec j‖ ^ (3 : ℕ) := by
    rw [freqWeight_of_ne_zero 3 hj, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hterm_norm, hpow3]
  have h2 : ‖intVec j‖ ^ (2 : ℕ) = ‖intVec j‖⁻¹ * ‖intVec j‖ ^ (3 : ℕ) := by field_simp
  calc
    ksFreqSq L j * ‖fourierCoeffDist (F s.toNNReal) (-j)‖ * ‖fourierCoeffDist (F s.toNNReal) j‖
      ≤ (ksScaleMax L * ‖intVec j‖ ^ 2) * ‖fourierCoeffDist (F s.toNNReal) (-j)‖ *
          ‖fourierCoeffDist (F s.toNNReal) j‖ := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ksFreqSq_le_ksScaleMax_mul_norm_sq L j) (norm_nonneg _))
          (norm_nonneg _)
    _ = ksScaleMax L * (‖intVec j‖⁻¹ * ‖fourierCoeffDist (F s.toNNReal) (-j)‖) *
          (‖intVec j‖ ^ (3 : ℕ) * ‖fourierCoeffDist (F s.toNNReal) j‖) := by
        rw [h2]; ring
    _ ≤ (ksScaleMax L * normY (-1) F.toFun) *
          (‖intVec j‖ ^ (3 : ℕ) * ‖fourierCoeffDist (F s.toNNReal) j‖) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYneg hsc) (by positivity)

private theorem aestronglyMeasurable_ksNonlinCoeff_zero_YX {n : ℕ} (L : Fin n → ℝ) {T : ℝ≥0∞}
    (F : SpaceTimeYX n T (-1) 3)
    (hsum : ∀ᵐ s ∂volume.restrict (timeIoo T),
      Summable fun j : Fin n → ℤ ↦ ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j) :
    AEStronglyMeasurable (fun s : ℝ ↦ ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0)
      (volume.restrict (timeIoo T)) := by
  have hterm : ∀ j : Fin n → ℤ, AEStronglyMeasurable
      (fun s : ℝ ↦ ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j)
      (volume.restrict (timeIoo T)) := fun j ↦ by
    have hF : ∀ k, AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F s.toNNReal) k)
        (volume.restrict (timeIoo T)) := fun k ↦ by
      simpa only [SpaceTimeYX.toFun_eq_coe] using F.meas k
    exact ((aestronglyMeasurable_const.mul (hF (0 - j))).mul (hF j)).congr
      (Eventually.of_forall fun _ ↦ (ksNonlinTerm_def L _ _ 0 j).symm)
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin n → ℤ)
  let sFin : ℕ → Finset (Fin n → ℤ) := fun N ↦ (Finset.range N).image e
  have hs_tendsto : Tendsto sFin atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro A
    have hex : ∀ j ∈ A, ∃ m : ℕ, e m = j := fun j _ ↦ he j
    choose idx hidx using hex
    refine ⟨(A.attach.sup fun x ↦ idx x.1 x.2) + 1, fun N hN j hj ↦ ?_⟩
    rw [Finset.mem_image]
    refine ⟨idx j hj, Finset.mem_range.2 ?_, hidx j hj⟩
    have hle : idx j hj ≤ A.attach.sup fun x ↦ idx x.1 x.2 :=
      Finset.le_sup (f := fun x : {x // x ∈ A} ↦ idx x.1 x.2) (Finset.mem_attach A ⟨j, hj⟩)
    omega
  have hconv : AEStronglyMeasurable
      (fun s : ℝ ↦ ∑' j : Fin n → ℤ, ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j)
      (volume.restrict (timeIoo T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N s ↦ ∑ j ∈ sFin N, ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hterm j) ?_
    filter_upwards [hsum] with s hs
    exact hs.hasSum.comp hs_tendsto
  simpa only [ksNonlinCoeff_def] using hconv

/-- A.e. summability and integrability of the `k = 0` nonlinear mode for trajectories in
`SpaceTimeYX n T (-1) 3`. -/
theorem ksNonlin_zero_mode_YX {n : ℕ} (L : Fin n → ℝ) (hL : ∀ j, 0 < L j) {T : ℝ≥0∞}
    (F : SpaceTimeYX n T (-1) 3) {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T) :
    (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
      Summable fun j : Fin n → ℤ ↦ ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j) ∧
    IntegrableOn (fun s : ℝ ↦ ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0)
      (Ioo (0 : ℝ) (t : ℝ)) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hterm0 : ∀ s : ℝ, ∀ j : Fin 0 → ℤ,
        ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j = 0 := fun s j ↦ by
      rw [Subsingleton.elim j 0, ksNonlinTerm_zero_right]
    have hcoeff0 : (fun s : ℝ ↦ ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0) = fun _ ↦ 0 := by
      ext s; rw [ksNonlinCoeff_def]; simp_rw [hterm0 s]; exact tsum_zero
    refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
    · simp_rw [hterm0]; exact summable_zero
    · rw [hcoeff0]; exact integrableOn_zero
  have : NeZero n := ⟨hn.ne'⟩
  let μ := volume.restrict (timeIoo T)
  let u : (Fin n → ℤ) → ℝ → ℝ≥0∞ := fun j s ↦
    ENNReal.ofReal (freqWeight 3 j * ‖fourierCoeffDist (F s.toNNReal) j‖)
  have hC0 : 0 ≤ ksScaleMax L * normY (-1) F.toFun :=
    mul_nonneg (ksScaleMax_pos hL).le (normY_nonneg (-1) F.toFun)
  have hsum_w := ae_summable_freqWeight3 F
  have hsum_term : ∀ᵐ s ∂μ,
      Summable fun j : Fin n → ℤ ↦ ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j := by
    filter_upwards [hsum_w] with s hs
    refine Summable.of_norm_bounded (hs.mul_left (ksScaleMax L * normY (-1) F.toFun)) fun j ↦ ?_
    exact norm_ksNonlinTerm_zero_mode_YX_le L hL F s j
  have hmeas_coeff : AEStronglyMeasurable
      (fun s : ℝ ↦ ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0) μ :=
    aestronglyMeasurable_ksNonlinCoeff_zero_YX L F hsum_term
  have h_ae_enorm : ∀ᵐ s ∂μ,
      ‖ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0‖ₑ ≤
        ENNReal.ofReal (ksScaleMax L * normY (-1) F.toFun) * ∑' j : Fin n → ℤ, u j s := by
    filter_upwards [hsum_w, hsum_term] with s hsw hst
    have hnorm : ‖ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0‖ ≤
        (ksScaleMax L * normY (-1) F.toFun) *
          ∑' j : Fin n → ℤ, freqWeight 3 j * ‖fourierCoeffDist (F s.toNNReal) j‖ := by
      rw [ksNonlinCoeff_def]
      calc
        ‖∑' j : Fin n → ℤ, ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j‖
          ≤ ∑' j : Fin n → ℤ, ‖ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j‖ :=
            norm_tsum_le_tsum_norm hst.norm
        _ ≤ ∑' j : Fin n → ℤ, (ksScaleMax L * normY (-1) F.toFun) *
              (freqWeight 3 j * ‖fourierCoeffDist (F s.toNNReal) j‖) :=
            hst.norm.tsum_le_tsum (fun j ↦ norm_ksNonlinTerm_zero_mode_YX_le L hL F s j)
              (hsw.mul_left _)
        _ = _ := tsum_mul_left
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
    rw [ENNReal.ofReal_mul hC0,
      ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (freqWeight_nonneg 3 j) (norm_nonneg _))
        hsw]
  have hlint_coeff : (∫⁻ s, ‖ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0‖ₑ ∂μ) < ⊤ := by
    calc
      (∫⁻ s, ‖ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0‖ₑ ∂μ)
        ≤ ∫⁻ s, ENNReal.ofReal (ksScaleMax L * normY (-1) F.toFun) * ∑' j : Fin n → ℤ, u j s ∂μ :=
          lintegral_mono_ae h_ae_enorm
      _ = ENNReal.ofReal (ksScaleMax L * normY (-1) F.toFun) *
            ∫⁻ s, ∑' j : Fin n → ℤ, u j s ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (ksScaleMax L * normY (-1) F.toFun) *
            ENNReal.ofReal (normX T 3 F.toFun) := by rw [lintegral_tsum_freqWeight3_eq F]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint_timeIoo : IntegrableOn
      (fun s : ℝ ↦ ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0) (timeIoo T) volume :=
    ⟨hmeas_coeff, hlint_coeff⟩
  have hsub := Ioo_subset_timeIoo ht
  exact ⟨ae_mono (Measure.restrict_mono hsub le_rfl) hsum_term, hint_timeIoo.mono_set hsub⟩

/-- Existence and uniqueness of weighted fixed-point solutions in `SpaceTimeYX n T (-1) 3`
for arbitrary `W : KSWeight L T` under the small-datum threshold on `ksWeightedSemigroupYX`. -/
theorem ksWeightedSolYX_exists {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) (ψ₀ : ZeroMeanWiener n (-1))
    (hx₀ : 4 * ((2 : ℝ)⁻¹ * (wienerBilinYConst L W + wienerBilinXConst hL W)) *
      ‖ksWeightedSemigroupYX hL hCase W ψ₀‖ < 1) :
    ∃! V : SpaceTimeYX n T (-1) 3,
      V = ksWeightedSemigroupYX hL hCase W ψ₀ -
          (2 : ℂ)⁻¹ • ksWeightedBilinYX hL hCase W V V ∧
        ‖V‖ < 1 / (2 * ((2 : ℝ)⁻¹ * (wienerBilinYConst L W + wienerBilinXConst hL W))) := by
  let η : ℝ := (2 : ℝ)⁻¹ * (wienerBilinYConst L W + wienerBilinXConst hL W)
  have hη_pos : 0 < η := by
    have := wienerBilinYConst_pos hL W
    have := wienerBilinXConst_pos hL W
    positivity
  let B : SpaceTimeYX n T (-1) 3 →L[ℂ] SpaceTimeYX n T (-1) 3 →L[ℂ] SpaceTimeYX n T (-1) 3 :=
    (-(2 : ℂ)⁻¹) • ksWeightedBilinYX hL hCase W
  have hB : ‖B‖ ≤ η := by
    have hnorm_c : ‖(-(2 : ℂ)⁻¹)‖ = (2 : ℝ)⁻¹ := by simp
    calc
      ‖B‖ = ‖(-(2 : ℂ)⁻¹)‖ * ‖ksWeightedBilinYX hL hCase W‖ := norm_smul _ _
      _ = (2 : ℝ)⁻¹ * ‖ksWeightedBilinYX hL hCase W‖ := by rw [hnorm_c]
      _ ≤ η := mul_le_mul_of_nonneg_left (opNorm_ksWeightedBilinYX_le hL hCase W) (by norm_num)
  have hBV : ∀ U : SpaceTimeYX n T (-1) 3,
      ksWeightedSemigroupYX hL hCase W ψ₀ + B U U =
        ksWeightedSemigroupYX hL hCase W ψ₀ - (2 : ℂ)⁻¹ • ksWeightedBilinYX hL hCase W U U := by
    intro U
    change _ + ((-(2 : ℂ)⁻¹ • ksWeightedBilinYX hL hCase W) U) U = _
    simp [neg_smul, sub_eq_add_neg]
  rcases (bilinear_fixed_point B hη_pos hB (ksWeightedSemigroupYX hL hCase W ψ₀) hx₀).1 with
    ⟨V, ⟨hfix, hlt⟩, huniq⟩
  refine ⟨V, ⟨hfix.trans (hBV V), hlt⟩, fun U ⟨hU_eq, hU_lt⟩ ↦ ?_⟩
  exact huniq U ⟨hU_eq.trans (hBV U).symm, hU_lt⟩

/-- Lifting any weighted solution `V : SpaceTimeYX n T (-1) 3` to an unweighted mild solution
`φ := liftZeroMeanTraj L T φ₀ (unweightYX W V).toFun` of the Kuramoto-Sivashinsky equation,
with `meanZeroProj ∘ φ ∈ SpaceTimeYX n T (-1) 3`. -/
theorem ksWeightedSolYX_mild {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) (φ₀ : PeriodicDist n ℂ)
    {V : SpaceTimeYX n T (-1) 3}
    (hV : ∀ t : NNReal, (t : ℝ≥0∞) ≤ T → ∀ k : Fin n → ℤ, k ≠ 0 →
      fourierCoeffDist (V t) k =
        ksWeightedLinCoeff W (meanZeroProj φ₀) t k -
          (2 : ℂ)⁻¹ * ksWeightedBilinCoeff W V.toFun V.toFun t k) :
    let φ := liftZeroMeanTraj L T φ₀ (unweightYX W V).toFun
    MemY (-1) (fun t ↦ meanZeroProj (φ t)) ∧
      MemX T 3 (fun t ↦ meanZeroProj (φ t)) ∧
      IsMildKSSolution L T φ₀ φ := by
  let ψ := unweightYX W V
  let φ := liftZeroMeanTraj L T φ₀ ψ.toFun
  have hmean_eq : (fun t ↦ meanZeroProj (φ t)) = ψ.toFun := by
    ext1 t
    exact meanZeroProj_liftZeroMeanTraj L T φ₀ ψ.mean_zero t
  refine ⟨?_, ?_, ?_⟩
  · rw [hmean_eq]; exact ψ.mem_Y
  · rw [hmean_eq]; exact ψ.mem_X
  · refine isMildKSSolution_liftZeroMeanTraj L T φ₀ ψ.mean_zero ?_ ?_
    · intro t ht k hk
      have hsub := Ioo_subset_timeIoo ht
      have hsum : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
          Summable fun j : Fin n → ℤ ↦
            ksWeightedNonlinTerm W s.toNNReal (V.toFun s.toNNReal) (V.toFun s.toNNReal) k j := by
        refine ae_mono (Measure.restrict_mono hsub le_rfl) ?_
        filter_upwards [ae_summable_ksWeightedNonlinTerm_YX hL W V V] with s hs
        simpa only [SpaceTimeYX.toFun_eq_coe] using hs k hk
      have hint : IntegrableOn (ksWeightedDuhamelIntegrand W V.toFun V.toFun t k)
          (Ioo 0 (t : ℝ)) volume :=
        integrableOn_ksWeightedDuhamelIntegrand_YX hL W V V ht hk
      have heq : fourierCoeffDist (V.toFun t) k =
          ksWeightedLinCoeff W φ₀ t k -
            (2 : ℂ)⁻¹ * ksWeightedBilinCoeff W V.toFun V.toFun t k := by
        rw [SpaceTimeYX.toFun_eq_coe, hV t ht k hk]
        have hlin : ksWeightedLinCoeff W (meanZeroProj φ₀) t k = ksWeightedLinCoeff W φ₀ t k := by
          simp [ksWeightedLinCoeff_def, hk]
        rw [hlin]; simp only [SpaceTimeYX.toFun_eq_coe]
      have hum := unweight_mild_eq W φ₀ V.toFun ht hk hsum hint heq
      have hterm_eq : ∀ (s : ℝ) (j : Fin n → ℤ),
          ksNonlinTerm L (ψ.toFun s.toNNReal) (ψ.toFun s.toNNReal) k j =
            ksNonlinTerm L (unweightDist W s.toNNReal (V.toFun s.toNNReal))
              (unweightDist W s.toNNReal (V.toFun s.toNNReal)) k j := fun s j ↦ by
        simp only [ksNonlinTerm_def, ψ, SpaceTimeYX.toFun_eq_coe, fourierCoeffDist_unweightYX,
          fourierCoeffDist_unweightDist]
      have hcoeff_eq : ∀ s : ℝ,
          ksNonlinCoeff L (ψ.toFun s.toNNReal) (ψ.toFun s.toNNReal) k =
            ksNonlinCoeff L (unweightDist W s.toNNReal (V.toFun s.toNNReal))
              (unweightDist W s.toNNReal (V.toFun s.toNNReal)) k := fun s ↦ by
        simp only [ksNonlinCoeff_def, hterm_eq]
      refine ⟨hum.1.mono fun s hs ↦ ?_, ?_, ?_⟩
      · simpa only [← hterm_eq] using hs
      · simpa only [← hcoeff_eq] using hum.2.1
      · have hfc : fourierCoeffDist (ψ.toFun t) k =
            fourierCoeffDist (unweightDist W t (V.toFun t)) k := by
          simp only [ψ, SpaceTimeYX.toFun_eq_coe, fourierCoeffDist_unweightYX,
            fourierCoeffDist_unweightDist]
        dsimp only [ψ] at hcoeff_eq
        rw [hfc]; simp_rw [hcoeff_eq]; exact hum.2.2
    · intro t ht
      exact ksNonlin_zero_mode_YX L hL ψ ht

/-- **Theorem 2** (`\label{existY-1}` in `arXiv:2308.08078`):
Existence of mild solutions to the Kuramoto-Sivashinsky equation with small initial data
`φ₀` having `meanZeroProj φ₀ ∈ Y^{-1}`, globally in time (`T = ⊤`) when `L_j < 2π` for all `j`
(Case A) and on arbitrary finite time `[0, T]` (`T < ⊤`) in general (Case B). -/
theorem existY_neg_one {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    (T : ℝ≥0∞) (hCase : IsCaseA L ∨ T < ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ φ₀ : PeriodicDist n ℂ,
      MemWiener (-1) (meanZeroProj φ₀) →
      wienerNorm (-1) (meanZeroProj φ₀) < ε →
      ∃ φ : NNReal → PeriodicDist n ℂ,
        MemY (-1) (fun t ↦ meanZeroProj (φ t)) ∧
        MemX T 3 (fun t ↦ meanZeroProj (φ t)) ∧
        IsMildKSSolution L T φ₀ φ := by
  obtain ⟨M₁, hM₁_ge, hM₁⟩ := exists_M1 hL hCase.symm
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_M2 hL
  let W : KSWeight L T := KSWeight.unweighted (zero_lt_one.trans_le hM₁_ge) hM₁ hM₂_pos hM₂
  let η : ℝ := (2 : ℝ)⁻¹ * (wienerBilinYConst L W + wienerBilinXConst hL W)
  let C_lin : ℝ := W.C₁ + wienerLinXConst hL W
  have hη_pos : 0 < η := by
    have := wienerBilinYConst_pos hL W
    have := wienerBilinXConst_pos hL W
    positivity
  have hClin_pos : 0 < C_lin := add_pos W.C₁_pos (wienerLinXConst_pos hL W)
  refine ⟨1 / (4 * η * C_lin), by positivity, fun φ₀ hmem hnorm ↦ ?_⟩
  let ψ₀ : ZeroMeanWiener n (-1) := ⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hmem⟩
  have hψ₀_norm : ‖ψ₀‖ < 1 / (4 * η * C_lin) := by
    simpa [ψ₀, ZeroMeanWiener.norm_eq_wienerNorm] using hnorm
  have hx₀ : 4 * η * ‖ksWeightedSemigroupYX hL hCase W ψ₀‖ < 1 := by
    have h1 := norm_ksWeightedSemigroupYX_le hL hCase W ψ₀
    have h2 : 4 * η * ‖ksWeightedSemigroupYX hL hCase W ψ₀‖ ≤ (4 * η * C_lin) * ‖ψ₀‖ := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * η)
      linarith
    have h3 : (4 * η * C_lin) * ‖ψ₀‖ < 1 := (lt_div_iff₀' (by positivity)).1 hψ₀_norm
    exact h2.trans_lt h3
  obtain ⟨V, ⟨hV_eq, _⟩, _⟩ := ksWeightedSolYX_exists hL hCase W ψ₀ hx₀
  have hV_mode : ∀ t : NNReal, (t : ℝ≥0∞) ≤ T → ∀ k : Fin n → ℤ, k ≠ 0 →
      fourierCoeffDist (V t) k =
        ksWeightedLinCoeff W (meanZeroProj φ₀) t k -
          (2 : ℂ)⁻¹ * ksWeightedBilinCoeff W V.toFun V.toFun t k := by
    intro t _ k _
    have hcoeff := congrArg (fun u : SpaceTimeYX n T (-1) 3 ↦ fourierCoeffDist (u t) k) hV_eq
    simpa [ψ₀] using hcoeff
  obtain ⟨hY, hX, hmild⟩ := ksWeightedSolYX_mild hL W φ₀ hV_mode
  exact ⟨liftZeroMeanTraj L T φ₀ (unweightYX W V).toFun, hY, hX, hmild⟩

end Papers.arxiv_2308_08078
