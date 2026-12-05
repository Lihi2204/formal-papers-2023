module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Rotenberg, Wasim Huleihel, Ofer
   Shayevitz, "Planted Bipartite Graph Detection", arXiv:2302.03658,
   https://arxiv.org/abs/2302.03658, DOI: https://doi.org/10.1109/tit.2024.3382228. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03658.AlgorithmicUpperBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Algorithmic Regimes for Planted Bipartite Subgraph Detection

This module establishes the asymptotic `Ω(·)` risk wrappers and strong-detection achievability
corollaries in the sparse and dense regimes for the planted bipartite subgraph detection problem
$\mathsf{PDBS}(n, k_{\mathrm{R}}, k_{\mathrm{L}}, p, q)$ of `arXiv:2302.03658` (Rotenberg,
Huleihel, and Shayevitz; all declarations inside `namespace Papers.arxiv_2302_03658`) under
standard Lean axioms:

1. **Asymptotic bridge helpers**: `IsPolyLess.isLittleO` and the $\delta$-level criterion
   `achievesStrongDetectionDet_of_forall_Ioo` converting eventual risk bounds `≤ δ` for all
   `δ ∈ (0, 1)` into `AchievesStrongDetectionDet`.
2. **Eventual `Ω(·)` risk bounds**: `theorem_pdbs_scan`, `theorem_pdbs_count`, and
   `theorem_pdbs_maxDeg`, providing constants `C > 0` independent of `n` and `δ ∈ (0, 1)` under
   the standing sequence assumptions `1 ≤ kR n, kL n`, `kR n + kL n = o(n)`, `0 < q n ≤ p n`,
   `q n ≤ c < 1`, and `p n - q n = O(q n)`.
3. **Sparse-regime strong detection**: individual `=o` and `IsPolyLess` achievability theorems for
   `scanTest`, `countTest`, and `maxDegTest`, together with the combined three-branch selector
   `combinedPlantedTest` and strong-detection guarantees `sparse_strongDetection_of_bigOmega_min`,
   `sparse_strongDetection_of_min`, and `sparse_strongDetection_of_min_isPolyLess`.
4. **Dense-regime strong detection**: under `χ²(p_n ‖ q_n) ≥ χ₀ > 0`, strong-detection
   achievability for `scanTest` (`dense_scanTest_strongDetection`,
   `dense_scanTest_strongDetection_of_isLittleO`) and `maxDegTest`
   (`dense_maxDegTest_strongDetection`, `dense_maxDegTest_strongDetection_of_isPolyLess`).

## Main declarations

- `IsPolyLess.isLittleO`, `achievesStrongDetectionDet_of_forall_Ioo`.
- `theorem_pdbs_scan`, `theorem_pdbs_count`, `theorem_pdbs_maxDeg`.
- `sparse_scanTest_strongDetection`, `sparse_scanTest_strongDetection_of_isPolyLess`,
  `sparse_countTest_strongDetection`, `sparse_countTest_strongDetection_of_isPolyLess`,
  `sparse_maxDegTest_strongDetection`, `sparse_maxDegTest_strongDetection_of_isPolyLess`.
- `combinedPlantedTest`, `combinedPlantedTest_def`, `sparse_strongDetection_of_bigOmega_min`,
  `sparse_strongDetection_of_min`, `sparse_strongDetection_of_min_isPolyLess`.
- `dense_scanTest_strongDetection`, `dense_scanTest_strongDetection_of_isLittleO`,
  `dense_maxDegTest_strongDetection`, `dense_maxDegTest_strongDetection_of_isPolyLess`.

## Source correspondence

`main.tex`:
- Section 3, Theorem 2 (`\label{thm:pdbs}`, lines 437–453): `theorem_pdbs_scan`,
  `theorem_pdbs_count`, `theorem_pdbs_maxDeg`.
- Section 3, dense-regime upper bounds, eq. (8) (`\label{eqn:denseupper}`, lines 459–464):
  `dense_scanTest_strongDetection`, `dense_scanTest_strongDetection_of_isLittleO`,
  `dense_maxDegTest_strongDetection`, `dense_maxDegTest_strongDetection_of_isPolyLess`.
- Section 3, sparse-regime upper bounds, eq. (10) (`\label{eqn:sparseupper}`, lines 470–474):
  `sparse_scanTest_strongDetection`, `sparse_scanTest_strongDetection_of_isPolyLess`,
  `sparse_countTest_strongDetection`, `sparse_countTest_strongDetection_of_isPolyLess`,
  `sparse_maxDegTest_strongDetection`, `sparse_maxDegTest_strongDetection_of_isPolyLess`,
  `combinedPlantedTest`, `sparse_strongDetection_of_bigOmega_min`,
  `sparse_strongDetection_of_min`, `sparse_strongDetection_of_min_isPolyLess`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_03658

open SimpleGraph MeasureTheory

/-! ### 1. Asymptotic and Risk Bridge Helpers -/

section Helpers

/-- Polynomial dominance `IsPolyLess a b` implies `a =o[Filter.atTop] b`. -/
theorem IsPolyLess.isLittleO {a b : ℕ → ℝ} (h : IsPolyLess a b) :
    a =o[Filter.atTop] b := by
  rw [isPolyLess_iff] at h
  rcases h with ⟨ε, hε, hO⟩
  have hPow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-ε)) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ε)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)
    refine ht.congr fun n ↦ ?_
    exact (Real.rpow_neg (Nat.cast_nonneg n) ε).symm
  have hOne : (fun n : ℕ ↦ (n : ℝ) ^ (-ε)) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.tendsto_nhds.mp hPow c hc] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    simpa only [Real.norm_eq_abs, abs_one, mul_one] using hn.le
  have hMul : (fun n : ℕ ↦ (n : ℝ) ^ (-ε) * b n) =o[Filter.atTop] b := by
    simpa only [one_mul] using hOne.mul_isBigO (Asymptotics.isBigO_refl b Filter.atTop)
  exact hO.trans_isLittleO hMul

/-- If for every `δ ∈ (0, 1)` the deterministic test risk is eventually at most `δ`, then `φ`
achieves strong detection. -/
theorem achievesStrongDetectionDet_of_forall_Ioo {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ ν : ∀ n, Measure (Ω n)} {φ : ∀ n, Ω n → Bool}
    (h : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in Filter.atTop, testRisk (μ n) (ν n) (φ n) ≤ δ) :
    AchievesStrongDetectionDet μ ν φ := by
  rw [achievesStrongDetectionDet_iff, Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (half_pos hε) (by norm_num), ?_⟩
    exact (min_le_right _ _).trans_lt (by norm_num)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  rcases Filter.eventually_atTop.mp (h δ hδ) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ testRisk (μ n) (ν n) (φ n) := testRisk_nonneg (μ n) (ν n) (φ n)
  have hle : testRisk (μ n) (ν n) (φ n) ≤ δ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hle.trans_lt hδ_lt_ε

private lemma eventual_three_mul_max_le {kR kL : ℕ → ℕ}
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ))) :
    ∀ᶠ n in Filter.atTop, 3 * max (kR n) (kL n) ≤ n ∧ kR n + kL n ≤ n := by
  have hBound := (Asymptotics.isLittleO_iff.mp hSmall) (show (0 : ℝ) < 1 / 3 by norm_num)
  filter_upwards [hBound] with n hn
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (kR n + kL n : ℝ)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
  have h3R : ((3 * (kR n + kL n) : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    linarith
  have h3 : 3 * (kR n + kL n) ≤ n := by exact_mod_cast h3R
  exact ⟨by omega, by omega⟩

private lemma exists_diff_le_mul_of_isBigO {p q : ℕ → unitInterval}
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ))) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, (p n : ℝ) - (q n : ℝ) ≤ M * (q n : ℝ) := by
  rcases Asymptotics.isBigO_iff'.mp hpqO with ⟨M, hMpos, hBound⟩
  refine ⟨M, hMpos.le, ?_⟩
  filter_upwards [hqp, hBound] with n ⟨hq0, hqle⟩ hn
  have hsub_nn : 0 ≤ (p n : ℝ) - (q n : ℝ) := sub_nonneg.mpr hqle
  simpa only [Real.norm_eq_abs, abs_of_nonneg hsub_nn, abs_of_pos hq0] using hn

private lemma eventual_log_le_log_nat (B : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, B ≤ Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B

private lemma scan_rhs_le_two_mul_log_div_min {n kR kL : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hkR : 1 ≤ kR) (hkL : 1 ≤ kL) (hn3 : 3 ≤ n)
    (hlog2δ : Real.log (2 / δ) ≤ Real.log (n : ℝ)) :
    (Real.log ((n : ℝ) / (max kR kL : ℝ)) + Real.log (2 / δ) / (max kR kL : ℝ)) /
      (min kR kL : ℝ) ≤ 2 * (Real.log (n : ℝ) / (min kR kL : ℝ)) := by
  have hm1 : (1 : ℝ) ≤ (max kR kL : ℝ) := by exact_mod_cast (hkR.trans (le_max_left kR kL))
  have hm_pos : (0 : ℝ) < (max kR kL : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < (min kR kL : ℝ) := by exact_mod_cast (lt_min hkR hkL)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm_pos : 0 < (n : ℝ) / (max kR kL : ℝ) := div_pos hn_pos hm_pos
  have hnm_le : (n : ℝ) / (max kR kL : ℝ) ≤ (n : ℝ) := div_le_self hn_pos.le hm1
  have hlog1 : Real.log ((n : ℝ) / (max kR kL : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hnm_pos hnm_le
  have h2δ_gt1 : 1 < 2 / δ := (one_lt_div hδ.1).mpr (by linarith [hδ.2])
  have hlog2δ_nn : 0 ≤ Real.log (2 / δ) := (Real.log_pos h2δ_gt1).le
  have hlog2 : Real.log (2 / δ) / (max kR kL : ℝ) ≤ Real.log (n : ℝ) :=
    (div_le_self hlog2δ_nn hm1).trans hlog2δ
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hs_pos.le

end Helpers

/-! ### 2. Asymptotic `Ω(·)` Risk Wrappers -/

section AsymptoticRiskWrappers

/-- Asymptotic `δ`-level risk guarantee for `scanTest`: for every `0 ≤ M` and `c < 1`, there
exists `C > 0` depending only on `(M, c)` such that for any planted bipartite sequences satisfying
the `(M, c)` regime bounds and any `δ ∈ (0, 1)`, eventual
`bernoulliChiSq ≥ C * ((log(n / max) + log(2 / δ) / max) / min)` implies eventual `testRisk ≤ δ`. -/
theorem theorem_pdbs_scan {M c : ℝ} (hM : 0 ≤ M) (hc1 : c < 1) :
    ∃ C > (0 : ℝ), ∀ {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval},
      (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) →
      ((fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) →
      (∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ)) →
      (∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c) →
      (∀ᶠ n in Filter.atTop, (p n : ℝ) - (q n : ℝ) ≤ M * (q n : ℝ)) →
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        (∀ᶠ n : ℕ in Filter.atTop,
          C * ((Real.log ((n : ℝ) / (max (kR n) (kL n) : ℝ)) +
            Real.log (2 / δ) / (max (kR n) (kL n) : ℝ)) / (min (kR n) (kL n) : ℝ)) ≤
            bernoulliChiSq (p n : ℝ) (q n : ℝ)) →
        ∀ᶠ n in Filter.atTop,
          testRisk (binomialRandomMeasure (Fin n) (q n))
            (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
            (scanTest (Fin n) (kR n) (kL n) (scanThreshold (kR n) (kL n) (p n) (q n))) ≤ δ := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  refine ⟨(32 * (1 + M)) / (1 - c), by positivity,
    fun {kR kL p q} hkPos hSmall hqp hqc hpqM δ hδ hChi ↦ ?_⟩
  filter_upwards [hkPos, eventual_three_mul_max_le hSmall, hqp, hqc, hpqM, hChi] with n
    ⟨hkR, hkL⟩ ⟨h3max, _⟩ ⟨hq0, hqle⟩ hqcn hpqMn hChin
  exact scanTest_risk_le_of_chiSq hδ hkR hkL h3max hq0 hqle hc1 hqcn hM hpqMn hChin

/-- Asymptotic `δ`-level risk guarantee for `countTest`: for every `0 ≤ M` and `c < 1`, there
exists `C > 0` depending only on `(M, c)` such that for any planted bipartite sequences satisfying
the `(M, c)` regime bounds and any `δ ∈ (0, 1)`, eventual
`bernoulliChiSq ≥ C * ((n^2 / (kR^2 * kL^2)) * log(2 / δ))` implies eventual `testRisk ≤ δ`. -/
theorem theorem_pdbs_count {M c : ℝ} (hM : 0 ≤ M) (hc1 : c < 1) :
    ∃ C > (0 : ℝ), ∀ {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval},
      (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) →
      ((fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) →
      (∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ)) →
      (∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c) →
      (∀ᶠ n in Filter.atTop, (p n : ℝ) - (q n : ℝ) ≤ M * (q n : ℝ)) →
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        (∀ᶠ n : ℕ in Filter.atTop,
          C * (((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2)) * Real.log (2 / δ)) ≤
            bernoulliChiSq (p n : ℝ) (q n : ℝ)) →
        ∀ᶠ n in Filter.atTop,
          testRisk (binomialRandomMeasure (Fin n) (q n))
            (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
            (countTest (Fin n) (countThreshold n (kR n) (kL n) (p n) (q n))) ≤ δ := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  refine ⟨(8 * (1 + M)) / (1 - c), by positivity,
    fun {kR kL p q} hkPos hSmall hqp hqc hpqM δ hδ hChi ↦ ?_⟩
  filter_upwards [hkPos, eventual_three_mul_max_le hSmall, hqp, hqc, hpqM, hChi] with n
    ⟨hkR, hkL⟩ ⟨_, hsum⟩ ⟨hq0, hqle⟩ hqcn hpqMn hChin
  exact countTest_risk_le_of_chiSq hδ hkR hkL hsum hq0 hqle hc1 hqcn hM hpqMn hChin

/-- Asymptotic `δ`-level risk guarantee for `maxDegTest`: for every `0 ≤ M` and `c < 1`, there
exists `C > 0` depending only on `(M, c)` such that for any planted bipartite sequences satisfying
the `(M, c)` regime bounds and any `δ ∈ (0, 1)`, eventual
`bernoulliChiSq ≥ C * ((n / max^2) * (log n + log(2 / δ)))` implies eventual `testRisk ≤ δ`. -/
theorem theorem_pdbs_maxDeg {M c : ℝ} (hM : 0 ≤ M) (hc1 : c < 1) :
    ∃ C > (0 : ℝ), ∀ {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval},
      (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) →
      ((fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) →
      (∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ)) →
      (∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c) →
      (∀ᶠ n in Filter.atTop, (p n : ℝ) - (q n : ℝ) ≤ M * (q n : ℝ)) →
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        (∀ᶠ n : ℕ in Filter.atTop,
          C * (((n : ℝ) / (max (kR n) (kL n) : ℝ) ^ 2) * (Real.log (n : ℝ) + Real.log (2 / δ))) ≤
            bernoulliChiSq (p n : ℝ) (q n : ℝ)) →
        ∀ᶠ n in Filter.atTop,
          testRisk (binomialRandomMeasure (Fin n) (q n))
            (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
            (maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n))) ≤ δ := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  refine ⟨(8 * (1 + M)) / (1 - c), by positivity,
    fun {kR kL p q} hkPos hSmall hqp hqc hpqM δ hδ hChi ↦ ?_⟩
  filter_upwards [hkPos, eventual_three_mul_max_le hSmall, hqp, hqc, hpqM, hChi] with n
    ⟨hkR, hkL⟩ ⟨_, hsum⟩ ⟨hq0, hqle⟩ hqcn hpqMn hChin
  exact maxDegTest_risk_le_of_chiSq hδ hkR hkL hsum hq0 hqle hc1 hqcn hM hpqMn hChin

end AsymptoticRiskWrappers

/-! ### 3. Sparse-Regime Strong Detection Achievability -/

section SparseRegime

/-- Deterministic strong detection for `scanTest` when
`log n / min(kR n, kL n) = o(bernoulliChiSq (p n) (q n))`. -/
theorem sparse_scanTest_strongDetection {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hScan : (fun n : ℕ ↦ Real.log (n : ℝ) / (min (kR n) (kL n) : ℝ)) =o[Filter.atTop]
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ scanTest (Fin n) (kR n) (kL n) (scanThreshold (kR n) (kL n) (p n) (q n))) := by
  rcases hc with ⟨c, hc1, hqc⟩
  rcases exists_diff_le_mul_of_isBigO hqp hpqO with ⟨M, hM, hpqM⟩
  rcases theorem_pdbs_scan hM hc1 with ⟨C, hC, hThm⟩
  refine achievesStrongDetectionDet_of_forall_Ioo fun δ hδ ↦
    hThm hkPos hSmall hqp hqc hpqM δ hδ ?_
  have hLit := (Asymptotics.isLittleO_iff.mp hScan) (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [hkPos, Filter.eventually_ge_atTop 3,
    eventual_log_le_log_nat (Real.log (2 / δ)), hqp, hqc, hLit] with n
    ⟨hkR, hkL⟩ hn3 hlog2δ ⟨hq0, _⟩ hqcn hLitn
  have hChi_nn : 0 ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) :=
    bernoulliChiSq_nonneg _ ⟨hq0, hqcn.trans_lt hc1⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) / (min (kR n) (kL n) : ℝ) := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hChi_nn] at hLitn
  have hRhs := scan_rhs_le_two_mul_log_div_min hδ hkR hkL hn3 hlog2δ
  calc
    C * ((Real.log ((n : ℝ) / (max (kR n) (kL n) : ℝ)) +
        Real.log (2 / δ) / (max (kR n) (kL n) : ℝ)) / (min (kR n) (kL n) : ℝ))
      ≤ C * (2 * (Real.log (n : ℝ) / (min (kR n) (kL n) : ℝ))) :=
        mul_le_mul_of_nonneg_left hRhs hC.le
    _ ≤ C * (2 * ((1 / (2 * C)) * bernoulliChiSq (p n : ℝ) (q n : ℝ))) := by gcongr
    _ = bernoulliChiSq (p n : ℝ) (q n : ℝ) := by field_simp [hC.ne']

/-- Polynomial-scale strong detection for `scanTest` when
`IsPolyLess (1 / min(kR n, kL n)) (bernoulliChiSq (p n) (q n))`. -/
theorem sparse_scanTest_strongDetection_of_isPolyLess {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hPoly : IsPolyLess (fun n : ℕ ↦ 1 / (min (kR n) (kL n) : ℝ))
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ scanTest (Fin n) (kR n) (kL n) (scanThreshold (kR n) (kL n) (p n) (q n))) := by
  refine sparse_scanTest_strongDetection hkPos hSmall hqp hc hpqO ?_
  have hLit := (hPoly.mul_isSubpolySeq isSubpolySeq_log).isLittleO
  exact hLit.congr_left fun n ↦ mul_one_div _ _

/-- Deterministic strong detection for `countTest` when
`n^2 / (kR n ^ 2 * kL n ^ 2) = o(bernoulliChiSq (p n) (q n))`. -/
theorem sparse_countTest_strongDetection {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hCount : (fun n : ℕ ↦ (n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2)) =o[Filter.atTop]
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ countTest (Fin n) (countThreshold n (kR n) (kL n) (p n) (q n))) := by
  rcases hc with ⟨c, hc1, hqc⟩
  rcases exists_diff_le_mul_of_isBigO hqp hpqO with ⟨M, hM, hpqM⟩
  rcases theorem_pdbs_count hM hc1 with ⟨C, hC, hThm⟩
  refine achievesStrongDetectionDet_of_forall_Ioo fun δ hδ ↦
    hThm hkPos hSmall hqp hqc hpqM δ hδ ?_
  have h2δ_gt1 : 1 < 2 / δ := (one_lt_div hδ.1).mpr (by linarith [hδ.2])
  have hlog2δ_pos : 0 < Real.log (2 / δ) := Real.log_pos h2δ_gt1
  have hLit := (Asymptotics.isLittleO_iff.mp hCount)
    (show 0 < 1 / (C * Real.log (2 / δ)) by positivity)
  filter_upwards [hqp, hqc, hLit] with n ⟨hq0, _⟩ hqcn hLitn
  have hChi_nn : 0 ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) :=
    bernoulliChiSq_nonneg _ ⟨hq0, hqcn.trans_lt hc1⟩
  have hTerm_nn : 0 ≤ (n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hTerm_nn, abs_of_nonneg hChi_nn] at hLitn
  calc
    C * (((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2)) * Real.log (2 / δ))
      ≤ C * (((1 / (C * Real.log (2 / δ))) * bernoulliChiSq (p n : ℝ) (q n : ℝ)) *
          Real.log (2 / δ)) := by gcongr
    _ = bernoulliChiSq (p n : ℝ) (q n : ℝ) := by field_simp [hC.ne', hlog2δ_pos.ne']

/-- Polynomial-scale strong detection for `countTest` when
`IsPolyLess (n^2 / (kR n ^ 2 * kL n ^ 2)) (bernoulliChiSq (p n) (q n))`. -/
theorem sparse_countTest_strongDetection_of_isPolyLess {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hPoly : IsPolyLess (fun n : ℕ ↦ (n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ countTest (Fin n) (countThreshold n (kR n) (kL n) (p n) (q n))) :=
  sparse_countTest_strongDetection hkPos hSmall hqp hc hpqO hPoly.isLittleO

/-- Deterministic strong detection for `maxDegTest` when
`(n * log n) / max(kR n, kL n)^2 = o(bernoulliChiSq (p n) (q n))`. -/
theorem sparse_maxDegTest_strongDetection {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hDeg : (fun n : ℕ ↦ ((n : ℝ) * Real.log (n : ℝ)) /
        (max (kR n) (kL n) : ℝ) ^ 2) =o[Filter.atTop]
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n))) := by
  rcases hc with ⟨c, hc1, hqc⟩
  rcases exists_diff_le_mul_of_isBigO hqp hpqO with ⟨M, hM, hpqM⟩
  rcases theorem_pdbs_maxDeg hM hc1 with ⟨C, hC, hThm⟩
  refine achievesStrongDetectionDet_of_forall_Ioo fun δ hδ ↦
    hThm hkPos hSmall hqp hqc hpqM δ hδ ?_
  have hLit := (Asymptotics.isLittleO_iff.mp hDeg) (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [Filter.eventually_ge_atTop 2, eventual_log_le_log_nat (Real.log (2 / δ)),
    hqp, hqc, hLit] with n hn2 hlog2δ ⟨hq0, _⟩ hqcn hLitn
  have hChi_nn : 0 ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) :=
    bernoulliChiSq_nonneg _ ⟨hq0, hqcn.trans_lt hc1⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hTerm_nn : 0 ≤ ((n : ℝ) * Real.log (n : ℝ)) / (max (kR n) (kL n) : ℝ) ^ 2 := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hTerm_nn, abs_of_nonneg hChi_nn] at hLitn
  calc
    C * (((n : ℝ) / (max (kR n) (kL n) : ℝ) ^ 2) * (Real.log (n : ℝ) + Real.log (2 / δ)))
      ≤ C * (((n : ℝ) / (max (kR n) (kL n) : ℝ) ^ 2) * (2 * Real.log (n : ℝ))) := by
        gcongr; linarith
    _ = 2 * C * (((n : ℝ) * Real.log (n : ℝ)) / (max (kR n) (kL n) : ℝ) ^ 2) := by ring
    _ ≤ 2 * C * ((1 / (2 * C)) * bernoulliChiSq (p n : ℝ) (q n : ℝ)) := by gcongr
    _ = bernoulliChiSq (p n : ℝ) (q n : ℝ) := by field_simp [hC.ne']

/-- Polynomial-scale strong detection for `maxDegTest` when
`IsPolyLess (n / max(kR n, kL n)^2) (bernoulliChiSq (p n) (q n))`. -/
theorem sparse_maxDegTest_strongDetection_of_isPolyLess {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hPoly : IsPolyLess (fun n : ℕ ↦ (n : ℝ) / (max (kR n) (kL n) : ℝ) ^ 2)
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n))) := by
  refine sparse_maxDegTest_strongDetection hkPos hSmall hqp hc hpqO ?_
  have hLit := (hPoly.mul_isSubpolySeq isSubpolySeq_log).isLittleO
  refine hLit.congr_left fun n ↦ ?_
  ring

/-- Combined deterministic test selecting whichever of `scanTest`, `countTest`, or `maxDegTest`
achieves the smallest `χ²`-threshold rate at sample size `n`. -/
noncomputable def combinedPlantedTest (n kR kL : ℕ) (p q : unitInterval) :
    SimpleGraph (Fin n) → Bool :=
  let bScan := Real.log (n : ℝ) / (min kR kL : ℝ)
  let bCount := ((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((kR : ℝ) ^ 2 * (kL : ℝ) ^ 2)
  let bDeg := ((n : ℝ) * Real.log (n : ℝ)) / (max kR kL : ℝ) ^ 2
  if bScan ≤ min bCount bDeg then
    scanTest (Fin n) kR kL (scanThreshold kR kL p q)
  else if bCount ≤ bDeg then
    countTest (Fin n) (countThreshold n kR kL p q)
  else
    maxDegTest (Fin n) (maxDegThreshold n kR kL p q)

/-- Definitional expansion of `combinedPlantedTest`. -/
theorem combinedPlantedTest_def (n kR kL : ℕ) (p q : unitInterval) :
    combinedPlantedTest n kR kL p q =
      let bScan := Real.log (n : ℝ) / (min kR kL : ℝ)
      let bCount := ((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((kR : ℝ) ^ 2 * (kL : ℝ) ^ 2)
      let bDeg := ((n : ℝ) * Real.log (n : ℝ)) / (max kR kL : ℝ) ^ 2
      if bScan ≤ min bCount bDeg then
        scanTest (Fin n) kR kL (scanThreshold kR kL p q)
      else if bCount ≤ bDeg then
        countTest (Fin n) (countThreshold n kR kL p q)
      else
        maxDegTest (Fin n) (maxDegThreshold n kR kL p q) := by rfl

/-- Sparse-regime `Ω(·)` strong-detection achievability: for every `0 ≤ M` and `c < 1`, there
exists `C₀ > 0` depending only on `(M, c)` such that for any planted bipartite sequences satisfying
the `(M, c)` regime bounds and eventual
`bernoulliChiSq ≥ C₀ * min(log n / min, n^2 log n / (kR^2 kL^2), n log n / max^2)`,
`combinedPlantedTest` achieves deterministic strong detection. -/
theorem sparse_strongDetection_of_bigOmega_min {M c : ℝ} (hM : 0 ≤ M) (hc1 : c < 1) :
    ∃ C₀ > (0 : ℝ), ∀ {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval},
      (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) →
      ((fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) →
      (∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ)) →
      (∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c) →
      (∀ᶠ n in Filter.atTop, (p n : ℝ) - (q n : ℝ) ≤ M * (q n : ℝ)) →
      (∀ᶠ n : ℕ in Filter.atTop,
        C₀ * min (Real.log (n : ℝ) / (min (kR n) (kL n) : ℝ))
          (min (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
            (((n : ℝ) * Real.log (n : ℝ)) / (max (kR n) (kL n) : ℝ) ^ 2)) ≤
          bernoulliChiSq (p n : ℝ) (q n : ℝ)) →
      AchievesStrongDetectionDet
        (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ combinedPlantedTest n (kR n) (kL n) (p n) (q n)) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  let K : ℝ := (32 * (1 + M)) / (1 - c)
  have hK : 0 < K := by positivity
  refine ⟨2 * K, by positivity, fun {kR kL p q} hkPos hSmall hqp hqc hpqM hMin ↦ ?_⟩
  refine achievesStrongDetectionDet_of_forall_Ioo fun δ hδ ↦ ?_
  filter_upwards [hkPos, eventual_three_mul_max_le hSmall, Filter.eventually_ge_atTop 3,
    eventual_log_le_log_nat (Real.log (2 / δ)), hqp, hqc, hpqM, hMin] with n
    ⟨hkR, hkL⟩ ⟨h3max, hsum⟩ hn3 hlog2δ ⟨hq0, hqle⟩ hqcn hpqMn hMinn
  let bScan := Real.log (n : ℝ) / (min (kR n) (kL n) : ℝ)
  let bCount := ((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2)
  let bDeg := ((n : ℝ) * Real.log (n : ℝ)) / (max (kR n) (kL n) : ℝ) ^ 2
  rw [combinedPlantedTest_def]
  dsimp only
  split_ifs with h1 h2
  · have hMinEq : min bScan (min bCount bDeg) = bScan := min_eq_left h1
    rw [hMinEq] at hMinn
    have hRhs := scan_rhs_le_two_mul_log_div_min hδ hkR hkL hn3 hlog2δ
    refine scanTest_risk_le_of_chiSq hδ hkR hkL h3max hq0 hqle hc1 hqcn hM hpqMn ?_
    exact (mul_le_mul_of_nonneg_left hRhs hK.le).trans (by linarith)
  · have hMinEq : min bScan (min bCount bDeg) = bCount :=
      (min_eq_right (le_of_not_ge h1)).trans (min_eq_left h2)
    rw [hMinEq] at hMinn
    refine countTest_risk_le_of_chiSq hδ hkR hkL hsum hq0 hqle hc1 hqcn hM hpqMn ?_
    have hK8 : ((8 * (1 + M)) / (1 - c)) ≤ 2 * K := by
      have hleK : ((8 * (1 + M)) / (1 - c)) ≤ K :=
        div_le_div_of_nonneg_right (by linarith) h1c.le
      linarith
    have hTermLe : ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2)) * Real.log (2 / δ) ≤
        bCount := by
      dsimp only [bCount]
      rw [div_mul_eq_mul_div]
      gcongr
    have h2δ_gt1 : 1 < 2 / δ := (one_lt_div hδ.1).mpr (by linarith [hδ.2])
    have hTerm_nn : 0 ≤ ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2)) *
        Real.log (2 / δ) := mul_nonneg (by positivity) (Real.log_pos h2δ_gt1).le
    exact (mul_le_mul hK8 hTermLe hTerm_nn (by positivity)).trans hMinn
  · have hMinEq : min bScan (min bCount bDeg) = bDeg :=
      (min_eq_right (le_of_not_ge h1)).trans (min_eq_right (le_of_not_ge h2))
    rw [hMinEq] at hMinn
    refine maxDegTest_risk_le_of_chiSq hδ hkR hkL hsum hq0 hqle hc1 hqcn hM hpqMn ?_
    have hK8 : ((8 * (1 + M)) / (1 - c)) ≤ K := by
      dsimp only [K]
      exact div_le_div_of_nonneg_right (by linarith) h1c.le
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h2δ_gt1 : 1 < 2 / δ := (one_lt_div hδ.1).mpr (by linarith [hδ.2])
    have hTermLe : ((n : ℝ) / (max (kR n) (kL n) : ℝ) ^ 2) *
        (Real.log (n : ℝ) + Real.log (2 / δ)) ≤ 2 * bDeg := by
      calc
        ((n : ℝ) / (max (kR n) (kL n) : ℝ) ^ 2) * (Real.log (n : ℝ) + Real.log (2 / δ))
          ≤ ((n : ℝ) / (max (kR n) (kL n) : ℝ) ^ 2) * (2 * Real.log (n : ℝ)) := by
            gcongr; linarith
        _ = 2 * bDeg := by dsimp only [bDeg]; ring
    have hTerm_nn : 0 ≤ ((n : ℝ) / (max (kR n) (kL n) : ℝ) ^ 2) *
        (Real.log (n : ℝ) + Real.log (2 / δ)) :=
      mul_nonneg (by positivity) (add_nonneg hlog_nn (Real.log_pos h2δ_gt1).le)
    have hMul := mul_le_mul hK8 hTermLe hTerm_nn hK.le
    linarith

/-- Combined sparse-regime strong detection when the minimum of the scan, count, and maximum-degree
thresholds is `o(bernoulliChiSq (p n) (q n))`. -/
theorem sparse_strongDetection_of_min {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hMin : (fun n : ℕ ↦ min (Real.log (n : ℝ) / (min (kR n) (kL n) : ℝ))
      (min (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        (((n : ℝ) * Real.log (n : ℝ)) / (max (kR n) (kL n) : ℝ) ^ 2))) =o[Filter.atTop]
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ combinedPlantedTest n (kR n) (kL n) (p n) (q n)) := by
  rcases hc with ⟨c, hc1, hqc⟩
  rcases exists_diff_le_mul_of_isBigO hqp hpqO with ⟨M, hM, hpqM⟩
  rcases sparse_strongDetection_of_bigOmega_min hM hc1 with ⟨C₀, hC₀, hThm⟩
  refine hThm hkPos hSmall hqp hqc hpqM ?_
  have hLit := (Asymptotics.isLittleO_iff.mp hMin) (show 0 < 1 / C₀ by positivity)
  filter_upwards [Filter.eventually_ge_atTop 1, hqp, hqc, hLit] with n
    hn1 ⟨hq0, _⟩ hqcn hLitn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hMin_nn : 0 ≤ min (Real.log (n : ℝ) / (min (kR n) (kL n) : ℝ))
      (min (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        (((n : ℝ) * Real.log (n : ℝ)) / (max (kR n) (kL n) : ℝ) ^ 2)) :=
    le_min (by positivity) (le_min (by positivity) (by positivity))
  have hChi_nn : 0 ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) :=
    bernoulliChiSq_nonneg _ ⟨hq0, hqcn.trans_lt hc1⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg hMin_nn, abs_of_nonneg hChi_nn] at hLitn
  calc
    C₀ * min (Real.log (n : ℝ) / (min (kR n) (kL n) : ℝ))
        (min (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
          (((n : ℝ) * Real.log (n : ℝ)) / (max (kR n) (kL n) : ℝ) ^ 2))
      ≤ C₀ * ((1 / C₀) * bernoulliChiSq (p n : ℝ) (q n : ℝ)) :=
        mul_le_mul_of_nonneg_left hLitn hC₀.le
    _ = bernoulliChiSq (p n : ℝ) (q n : ℝ) := by field_simp [hC₀.ne']

/-- Polynomial-scale combined sparse-regime strong detection when the minimum of the polynomial
thresholds `1 / min(kR, kL)`, `n^2 / (kR^2 kL^2)`, and `n / max(kR, kL)^2` is `IsPolyLess` than
`bernoulliChiSq (p n) (q n)`. -/
theorem sparse_strongDetection_of_min_isPolyLess {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hPoly : IsPolyLess
      (fun n : ℕ ↦ min (1 / (min (kR n) (kL n) : ℝ))
        (min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
          ((n : ℝ) / (max (kR n) (kL n) : ℝ) ^ 2)))
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ combinedPlantedTest n (kR n) (kL n) (p n) (q n)) := by
  refine sparse_strongDetection_of_min hkPos hSmall hqp hc hpqO ?_
  have hLit := (hPoly.mul_isSubpolySeq isSubpolySeq_log).isLittleO
  refine hLit.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rw [mul_min_of_nonneg _ _ hlog_nn, mul_min_of_nonneg _ _ hlog_nn]
  congr 1
  · ring
  · congr 1 <;> ring

end SparseRegime

/-! ### 4. Dense-Regime Strong Detection Achievability -/

section DenseRegime

/-- Dense-regime `Ω(log n)` strong detection for `scanTest`: for every `0 ≤ M`, `c < 1`, and
`0 < χ₀`, there exists `C₀ > 0` depending only on `(M, c, χ₀)` such that for any planted bipartite
sequences satisfying the `(M, c, χ₀)` regime bounds and eventual `C₀ * log n ≤ min(kR n, kL n)`,
`scanTest` achieves deterministic strong detection. -/
theorem dense_scanTest_strongDetection {M c χ₀ : ℝ} (hM : 0 ≤ M) (hc1 : c < 1) (hχ₀ : 0 < χ₀) :
    ∃ C₀ > (0 : ℝ), ∀ {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval},
      (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) →
      ((fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) →
      (∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ)) →
      (∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c) →
      (∀ᶠ n in Filter.atTop, (p n : ℝ) - (q n : ℝ) ≤ M * (q n : ℝ)) →
      (∀ᶠ n in Filter.atTop, χ₀ ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ)) →
      (∀ᶠ n : ℕ in Filter.atTop, C₀ * Real.log (n : ℝ) ≤ (min (kR n) (kL n) : ℝ)) →
      AchievesStrongDetectionDet
        (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ scanTest (Fin n) (kR n) (kL n) (scanThreshold (kR n) (kL n) (p n) (q n))) := by
  rcases theorem_pdbs_scan hM hc1 with ⟨C, hC, hThm⟩
  let C₀ : ℝ := 2 * C / χ₀
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀, fun {kR kL p q} hkPos hSmall hqp hqc hpqM hEvChi hMinLog ↦
    achievesStrongDetectionDet_of_forall_Ioo fun δ hδ ↦
      hThm hkPos hSmall hqp hqc hpqM δ hδ ?_⟩
  filter_upwards [hkPos, Filter.eventually_ge_atTop 3,
    eventual_log_le_log_nat (Real.log (2 / δ)), hMinLog, hEvChi] with n
    ⟨hkR, hkL⟩ hn3 hlog2δ hMinLogn hChin
  have hs_pos : (0 : ℝ) < (min (kR n) (kL n) : ℝ) := by exact_mod_cast (lt_min hkR hkL)
  have hRhs := scan_rhs_le_two_mul_log_div_min hδ hkR hkL hn3 hlog2δ
  have hDivLe : Real.log (n : ℝ) / (min (kR n) (kL n) : ℝ) ≤ 1 / C₀ := by
    rw [div_le_div_iff₀ hs_pos hC₀, one_mul, mul_comm]
    exact hMinLogn
  calc
    C * ((Real.log ((n : ℝ) / (max (kR n) (kL n) : ℝ)) +
        Real.log (2 / δ) / (max (kR n) (kL n) : ℝ)) / (min (kR n) (kL n) : ℝ))
      ≤ C * (2 * (Real.log (n : ℝ) / (min (kR n) (kL n) : ℝ))) :=
        mul_le_mul_of_nonneg_left hRhs hC.le
    _ ≤ C * (2 * (1 / C₀)) := by gcongr
    _ = χ₀ := by dsimp only [C₀]; field_simp [hC.ne', hχ₀.ne']
    _ ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) := hChin

/-- Dense-regime strong detection for `scanTest` when `log n = o(min(kR n, kL n))`. -/
theorem dense_scanTest_strongDetection_of_isLittleO {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hChi₀ : ∃ χ₀ > (0 : ℝ), ∀ᶠ n in Filter.atTop, χ₀ ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ))
    (hLog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (min (kR n) (kL n) : ℝ))) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ scanTest (Fin n) (kR n) (kL n) (scanThreshold (kR n) (kL n) (p n) (q n))) := by
  rcases hc with ⟨c, hc1, hqc⟩
  rcases exists_diff_le_mul_of_isBigO hqp hpqO with ⟨M, hM, hpqM⟩
  rcases hChi₀ with ⟨χ₀, hχ₀, hEvChi⟩
  rcases dense_scanTest_strongDetection hM hc1 hχ₀ with ⟨C₀, hC₀, hThm⟩
  refine hThm hkPos hSmall hqp hqc hpqM hEvChi ?_
  have hLit := (Asymptotics.isLittleO_iff.mp hLog) (show 0 < 1 / C₀ by positivity)
  filter_upwards [Filter.eventually_ge_atTop 1, hLit] with n hn1 hLitn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hmin_nn : (0 : ℝ) ≤ (min (kR n) (kL n) : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hlog_nn, Real.norm_eq_abs, abs_of_nonneg hmin_nn] at hLitn
  have hmul := mul_le_mul_of_nonneg_left hLitn hC₀.le
  rwa [← mul_assoc, mul_one_div_cancel hC₀.ne', one_mul] at hmul

/-- Dense-regime strong detection for `maxDegTest` when `n * log n = o(max(kR n, kL n)^2)`. -/
theorem dense_maxDegTest_strongDetection {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hChi₀ : ∃ χ₀ > (0 : ℝ), ∀ᶠ n in Filter.atTop, χ₀ ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ))
    (hDeg : (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (max (kR n) (kL n) : ℝ) ^ 2)) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n))) := by
  rcases hChi₀ with ⟨χ₀, hχ₀, hEvChi⟩
  refine sparse_maxDegTest_strongDetection hkPos hSmall hqp hc hpqO ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hLit := (Asymptotics.isLittleO_iff.mp hDeg) (show 0 < ε * χ₀ by positivity)
  filter_upwards [hkPos, Filter.eventually_ge_atTop 1, hEvChi, hLit] with n
    ⟨hkR, _⟩ hn1 hChin hLitn
  have hm_pos : (0 : ℝ) < (max (kR n) (kL n) : ℝ) ^ 2 :=
    sq_pos_of_pos (by exact_mod_cast (hkR.trans (le_max_left (kR n) (kL n))))
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hNum_nn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
  have hChi_nn : 0 ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) := hχ₀.le.trans hChin
  simp only [Real.norm_eq_abs, abs_of_nonneg hNum_nn, abs_of_pos hm_pos] at hLitn
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hNum_nn hm_pos.le),
    Real.norm_eq_abs, abs_of_nonneg hChi_nn, div_le_iff₀ hm_pos]
  calc
    (n : ℝ) * Real.log (n : ℝ) ≤ ε * χ₀ * (max (kR n) (kL n) : ℝ) ^ 2 := hLitn
    _ ≤ ε * bernoulliChiSq (p n : ℝ) (q n : ℝ) * (max (kR n) (kL n) : ℝ) ^ 2 := by gcongr

/-- Polynomial-scale dense-regime strong detection for `maxDegTest` when
`IsPolyLess n (max(kR n, kL n)^2)`. -/
theorem dense_maxDegTest_strongDetection_of_isPolyLess {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ))
    (hc : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c)
    (hpqO : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (q n : ℝ)))
    (hChi₀ : ∃ χ₀ > (0 : ℝ), ∀ᶠ n in Filter.atTop, χ₀ ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ))
    (hPoly : IsPolyLess (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ (max (kR n) (kL n) : ℝ) ^ 2)) :
    AchievesStrongDetectionDet
      (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
      (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n))) := by
  refine dense_maxDegTest_strongDetection hkPos hSmall hqp hc hpqO hChi₀ ?_
  have hLit := (hPoly.mul_isSubpolySeq isSubpolySeq_log).isLittleO
  exact hLit.congr_left fun n ↦ mul_comm _ _

end DenseRegime

end Papers.arxiv_2302_03658
