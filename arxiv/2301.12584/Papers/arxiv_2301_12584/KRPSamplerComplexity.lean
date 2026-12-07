module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bharadwaj, Osman Asif Malik, Riley
   Murray, Laura Grigori, Aydin Buluc, James Demmel, "Fast Exact Leverage Score Sampling from
   Khatri-Rao Products with Applications to Tensor Decomposition", arXiv:2301.12584,
   https://arxiv.org/abs/2301.12584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12584.KRPSampler

import Mathlib.Tactic.FinCases

/-!
# Khatri-Rao Product Leverage-Score Sampler Complexity, Execution Cost, and Witnesses

This module establishes the non-asymptotic, asymptotic (`Asymptotics.IsBigO`), and
execution-instrumented (`*WithCost`) complexity bounds of Theorem 1.1
(`efficient_krp_leverage_sampling`) and concrete witnesses on top of `KRPSampler` (Bharadwaj,
Malik, Murray, Grigori, Buluc, and Demmel, `arXiv:2301.12584`) under standard Lean axioms:

1. **Analytical cost and persistent storage counters (`krpConstructOps`, `krpPersistentStorage`,
   `krpSingleEntryUpdateOps`, `krpMatrixUpdateOps`, `krpSampleBatchOps`, `krpScratchScalars`)**:
   explicit non-asymptotic and `Asymptotics.IsBigO` bounds matching `KRPSampler.storageScalars` in
   both the `R ≤ I_j` cached-Gram regime and the `I_j < R` `O(1)`-storage omitted-Gram regime,
   together with both guarded `Real.log` (`2 * R ≤ I_j`, `2 ≤ max (I_k) R`) and unguarded
   `1 + log` (`krpSingleEntryUpdateOps_isBigO_oneAdd`, `krpSampleBatchOps_isBigO_oneAdd`) forms.
2. **Instrumented execution cost wrappers (`constructKRPSamplerWithCost`,
   `KRPSampler.updateEntryWithCost`, `KRPSampler.updateMatrixWithCost`,
   `KRPSampler.krpStepUpdateWithCost`, `KRPSampler.sampleBatchLowMemWithCost`)**: pair each
   algorithmic operation with its exact executed scalar operation count while preserving output
   identity (`.1 = ...`) and proving the Theorem 1.1 bounds on the executed count under
   `ks.depthBound`.
3. **Master Theorem 1.1 and concrete witnesses (`efficient_krp_leverage_sampling`,
   `krpSampler_concrete_witness`, `krpSmallWitness_verification`)**: end-to-end exactness, storage,
   and instrumented execution bounds, plus concrete witnesses for both `R ≤ I_j` (`I = ![3, 2]`)
   and mixed `I_1 < R` (`I = ![3, 1], R = 2`) regimes.

## Main declarations

- `Papers.arxiv_2301_12584.krpConstructOps`, `krpPersistentStorage`,
  `constructKRPSampler_storageScalars`, `krpSingleEntryUpdateOps`, `krpMatrixUpdateOps`,
  `krpSampleBatchOps`, `krpScratchScalars`.
- `Papers.arxiv_2301_12584.constructKRPSamplerWithCost`, `KRPSampler.updateEntryWithCost`,
  `KRPSampler.updateMatrixWithCost`, `KRPSampler.sampleBatchLowMemWithCost`.
- `Papers.arxiv_2301_12584.efficient_krp_leverage_sampling`, `krpSampler_concrete_witness`,
  `krpSmallWitness_verification`.

## Source correspondence

- `neurips_2023.tex`, Section 1 (Theorem 1.1, lines 176–193), Section 3.2 (Algorithms 1 & 2,
  lines 591–747), Appendix A.6 (lines 1411–1520), and Appendix A.7 (Algorithm 5, lines 1521–1562).

## Formalization Notes

- The unshifted `Real.log` asymptotic statements (`krpSingleEntryUpdateOps_isBigO` on
  `2 * R ≤ I_j` and `krpSampleBatchOps_isBigO` on `2 ≤ max (I_k) R`) retain sharp positivity
  guards excluding `I_j = R` / `I_k = R = 1` where `Real.log` vanishes; the shifted
  `krpSingleEntryUpdateOps_isBigO_oneAdd` and `krpSampleBatchOps_isBigO_oneAdd` theorems cover all
  `0 < R` and `0 < I_k`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Filter Matrix

namespace Papers.arxiv_2301_12584

local instance instIsProbabilityMeasureKrpBatchComplexity (J N : ℕ) :
    IsProbabilityMeasure (krpBatchMeasure J N) :=
  isProbabilityMeasure_krpBatchMeasure J N

/-! ### 1. Analytical Complexity and Persistent Storage Bounds (Theorem 1.1) -/

/-- Exact scalar arithmetic operation count for Algorithm 1 (`ConstructKRPSampler`). -/
def krpConstructOps {N : ℕ} (I : Fin N → ℕ) (R : ℕ) : ℕ :=
  ∑ j : Fin N, (buildOps (I j) R R + 2 * I j * R ^ 2)

/-- Definitional expansion of `krpConstructOps`. -/
theorem krpConstructOps_def {N : ℕ} (I : Fin N → ℕ) (R : ℕ) :
    krpConstructOps I R = ∑ j : Fin N, (buildOps (I j) R R + 2 * I j * R ^ 2) := by rfl

/-- Non-asymptotic construction bound: `krpConstructOps I R ≤ 5 * ∑ j, I j * R ^ 2`. -/
theorem krpConstructOps_le {N : ℕ} (I : Fin N → ℕ) (R : ℕ) :
    krpConstructOps I R ≤ 5 * ∑ j : Fin N, I j * R ^ 2 := by
  rcases eq_or_ne R 0 with rfl | hR0
  · simp [krpConstructOps_def]
  · rw [krpConstructOps_def, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hb := buildOps_le (I := I j) (R := R) (Nat.pos_of_ne_zero hR0); nlinarith

/-- Asymptotic construction time bound `krpConstructOps I R = O(∑ j, I_j R^2)`. -/
theorem krpConstructOps_isBigO {N : ℕ} :
    (fun p : (Fin N → ℕ) × ℕ ↦ (krpConstructOps p.1 p.2 : ℝ)) =O[⊤]
    (fun p : (Fin N → ℕ) × ℕ ↦ ∑ j : Fin N, (p.1 j : ℝ) * (p.2 : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_top]; refine ⟨5, fun p ↦ ?_⟩
  have hle : (krpConstructOps p.1 p.2 : ℝ) ≤
      5 * ∑ j : Fin N, (p.1 j : ℝ) * (p.2 : ℝ) ^ 2 := by
    exact_mod_cast krpConstructOps_le p.1 p.2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]; exact hle

/-- Persistent scalar storage matching `(constructKRPSampler U hR hI).storageScalars`:
`1` scalar when `I j < R` (`Z j` and `G j` both omitted as `none`), and `2 * ⌈I j / R⌉ * R^2`
scalars when `R ≤ I j`. -/
def krpPersistentStorage {N : ℕ} (I : Fin N → ℕ) (R : ℕ) : ℕ :=
  ∑ j : Fin N, (storageScalars (I j) R R + if I j < R then 0 else R ^ 2)

/-- Definitional expansion of `krpPersistentStorage`. -/
theorem krpPersistentStorage_def {N : ℕ} (I : Fin N → ℕ) (R : ℕ) :
    krpPersistentStorage I R =
      ∑ j : Fin N, (storageScalars (I j) R R + if I j < R then 0 else R ^ 2) := by rfl

/-- Exact equality between `(constructKRPSampler U hR hI).storageScalars` and
`krpPersistentStorage I R`. -/
theorem constructKRPSampler_storageScalars {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j) :
    (constructKRPSampler U hR hI).storageScalars = krpPersistentStorage I R := by
  rw [KRPSampler.storageScalars_def, krpPersistentStorage_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [constructKRPSampler_Z, buildRowSampler_storageScalars, constructKRPSampler_G]
  by_cases hlt : I j < R <;> simp [hlt]

private lemma ceilDiv_le_div_succ_local {n R : ℕ} (hn : 0 < n) (hR : 0 < R) :
    (n + R - 1) / R ≤ n / R + 1 := by
  have heq : n + R - 1 = (n - 1) + 1 * R := by omega
  rw [heq, Nat.add_mul_div_right (n - 1) 1 hR]
  exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

private lemma single_mode_storage_le {I_j R : ℕ} (hI : 0 < I_j) (hR : 0 < R) :
    storageScalars I_j R R + (if I_j < R then 0 else R ^ 2) ≤ 4 * (I_j * R) := by
  by_cases hlt : I_j < R
  · rw [storageScalars_lt hlt, ite_eq_left hlt, add_zero]
    have := Nat.mul_pos hI hR; omega
  · have hdiv_pos : 1 ≤ I_j / R := Nat.div_pos (not_lt.mp hlt) hR
    have h1 := ceilDiv_le_div_succ_local hI hR
    have hceil : (I_j + R - 1) / R ≤ 2 * (I_j / R) := by omega
    have hceil1 : 1 ≤ (I_j + R - 1) / R := Nat.div_pos (by omega) hR
    have hss : storageScalars I_j R R + R ^ 2 = 2 * ((I_j + R - 1) / R) * R ^ 2 := by
      rw [storageScalars_def, ite_eq_right hlt]
      have hpos : 1 ≤ 2 * ((I_j + R - 1) / R) := by omega
      calc (2 * ((I_j + R - 1) / R) - 1) * R ^ 2 + R ^ 2
          = (2 * ((I_j + R - 1) / R) - 1 + 1) * R ^ 2 := by ring
        _ = 2 * ((I_j + R - 1) / R) * R ^ 2 := by rw [Nat.sub_add_cancel hpos]
    rw [ite_eq_right hlt, hss]
    calc 2 * ((I_j + R - 1) / R) * R ^ 2
        ≤ 2 * (2 * (I_j / R)) * R ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hceil)
      _ = 4 * ((I_j / R) * R) * R := by ring
      _ ≤ 4 * I_j * R :=
          Nat.mul_le_mul_right R (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self I_j R))
      _ = 4 * (I_j * R) := by ring

/-- Non-asymptotic persistent storage bound (handling both `I_j < R` and `R ≤ I_j` regimes):
`krpPersistentStorage I R ≤ 4 * ∑ j, I j * R` for `0 < R` and `0 < I j`. -/
theorem krpPersistentStorage_le {N : ℕ} {I : Fin N → ℕ} {R : ℕ}
    (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j) :
    krpPersistentStorage I R ≤ 4 * ∑ j : Fin N, I j * R := by
  rw [krpPersistentStorage_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ single_mode_storage_le (hI j) hR

/-- Asymptotic persistent storage bound `krpPersistentStorage I R = O(∑ j, I_j R)`. -/
theorem krpPersistentStorage_isBigO {N : ℕ} :
    (fun p : (Fin N → ℕ) × ℕ ↦ (krpPersistentStorage p.1 p.2 : ℝ))
      =O[𝓟 {p : (Fin N → ℕ) × ℕ | 0 < p.2 ∧ ∀ j : Fin N, 0 < p.1 j}]
    (fun p : (Fin N → ℕ) × ℕ ↦ ∑ j : Fin N, (p.1 j : ℝ) * (p.2 : ℝ)) := by
  rw [Asymptotics.isBigO_principal]; refine ⟨4, fun p ⟨hR, hI⟩ ↦ ?_⟩
  have hle : (krpPersistentStorage p.1 p.2 : ℝ) ≤
      4 * ∑ j : Fin N, (p.1 j : ℝ) * (p.2 : ℝ) := by
    exact_mod_cast krpPersistentStorage_le hR hI
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]; exact hle

/-- Worst-case scalar arithmetic operation count for Algorithm 5 (`UpdateSampler`) updating a
single entry of `U_j` (`5 * R` leaf/root rank-2 ops + `depth * (2 * R)` ancestor row/col sums). -/
def krpSingleEntryUpdateOps (I_j R : ℕ) : ℕ :=
  5 * R + Nat.clog 2 ((I_j + R - 1) / R) * (2 * R)

/-- Definitional expansion of `krpSingleEntryUpdateOps`. -/
theorem krpSingleEntryUpdateOps_def (I_j R : ℕ) :
    krpSingleEntryUpdateOps I_j R = 5 * R + Nat.clog 2 ((I_j + R - 1) / R) * (2 * R) := by rfl

/-- Non-asymptotic single-entry update bound:
`krpSingleEntryUpdateOps I_j R ≤ 5 * R * (Nat.clog 2 ((I_j + R - 1) / R) + 1)`. -/
theorem krpSingleEntryUpdateOps_le (I_j R : ℕ) :
    krpSingleEntryUpdateOps I_j R ≤ 5 * R * (Nat.clog 2 ((I_j + R - 1) / R) + 1) := by
  rw [krpSingleEntryUpdateOps_def]; nlinarith

private lemma nat_clog_two_le_log_local {K : ℕ} (hK : 1 ≤ K) :
    (Nat.clog 2 K : ℝ) ≤ (2 / Real.log 2) * Real.log (K : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hK1 : K = 1
  · subst hK1; simp
  · have hK2 : 2 ≤ K := by omega
    have hc_pos : 0 < Nat.clog 2 K := Nat.clog_pos one_lt_two hK2
    have hpow : (2 : ℝ) ^ (Nat.clog 2 K - 1) ≤ (K : ℝ) := by
      exact_mod_cast (Nat.pow_lt_of_lt_clog (Nat.sub_lt hc_pos Nat.one_pos)).le
    have hlog_pow : ((Nat.clog 2 K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (K : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2_le : Real.log 2 ≤ Real.log (K : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hK2)
    rw [Nat.cast_sub hc_pos, Nat.cast_one] at hlog_pow
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith

private lemma singleEntryUpdate_real_le {I_j R : ℕ} (hR : 0 < R) (h2R : 2 * R ≤ I_j) :
    (krpSingleEntryUpdateOps I_j R : ℝ) ≤
      (25 / Real.log 2) * ((R : ℝ) * Real.log ((I_j : ℝ) / (R : ℝ))) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set x : ℝ := (I_j : ℝ) / (R : ℝ)
  have hx2 : 2 ≤ x := (le_div_iff₀ hR_pos).mpr (by exact_mod_cast h2R)
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  set K := (I_j + R - 1) / R
  have hK1 : 1 ≤ K := Nat.div_pos (by omega) hR
  have hK_le : K ≤ I_j / R + 1 := ceilDiv_le_div_succ_local (by omega) hR
  have hdiv_le_x : ((I_j / R : ℕ) : ℝ) ≤ x := by
    rw [le_div_iff₀ hR_pos]; exact_mod_cast Nat.div_mul_le_self I_j R
  have hK_x2 : (K : ℝ) ≤ x ^ 2 := by
    have h1 : (K : ℝ) ≤ ((I_j / R : ℕ) : ℝ) + 1 := by exact_mod_cast hK_le
    nlinarith
  have hlogK : Real.log (K : ℝ) ≤ 2 * Real.log x := by
    calc Real.log (K : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hK_x2
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have hc_sum : (Nat.clog 2 K : ℝ) + 1 ≤ (5 / Real.log 2) * Real.log x := by
    have hc4 : (Nat.clog 2 K : ℝ) ≤ (4 / Real.log 2) * Real.log x := by
      calc (Nat.clog 2 K : ℝ)
          ≤ (2 / Real.log 2) * Real.log (K : ℝ) := nat_clog_two_le_log_local hK1
        _ ≤ (2 / Real.log 2) * (2 * Real.log x) := mul_le_mul_of_nonneg_left hlogK (by positivity)
        _ = (4 / Real.log 2) * Real.log x := by ring
    have hone : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
      rw [one_div_mul_eq_div, one_le_div hlog2_pos]; exact hlog2_le
    calc (Nat.clog 2 K : ℝ) + 1
        ≤ (4 / Real.log 2) * Real.log x + (1 / Real.log 2) * Real.log x := add_le_add hc4 hone
      _ = (5 / Real.log 2) * Real.log x := by ring
  calc (krpSingleEntryUpdateOps I_j R : ℝ)
      ≤ 5 * (R : ℝ) * ((Nat.clog 2 K : ℝ) + 1) := by
        exact_mod_cast krpSingleEntryUpdateOps_le I_j R
    _ ≤ 5 * (R : ℝ) * ((5 / Real.log 2) * Real.log x) :=
        mul_le_mul_of_nonneg_left hc_sum (by positivity)
    _ = (25 / Real.log 2) * ((R : ℝ) * Real.log x) := by ring

/-- Multivariate asymptotic single-entry update bound:
`krpSingleEntryUpdateOps I_j R = O(R * log(I_j / R))` on `{0 < R ∧ 2 * R ≤ I_j}`. -/
theorem krpSingleEntryUpdateOps_isBigO :
    (fun p : ℕ × ℕ ↦ (krpSingleEntryUpdateOps p.1 p.2 : ℝ))
      =O[𝓟 {p : ℕ × ℕ | 0 < p.2 ∧ 2 * p.2 ≤ p.1}]
    (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * Real.log ((p.1 : ℝ) / (p.2 : ℝ))) := by
  rw [Asymptotics.isBigO_principal]; refine ⟨25 / Real.log 2, fun p ⟨hR, h2R⟩ ↦ ?_⟩
  have hR_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hR
  have hx2 : 2 ≤ (p.1 : ℝ) / (p.2 : ℝ) := (le_div_iff₀ hR_pos).mpr (by exact_mod_cast h2R)
  have hlog_nn : 0 ≤ Real.log ((p.1 : ℝ) / (p.2 : ℝ)) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact singleEntryUpdate_real_le hR h2R

/-- Fixed-rank `atTop` asymptotic single-entry update bound: for any `0 < R`,
`krpSingleEntryUpdateOps I_j R =O[Filter.atTop] R * log(I_j / R)`. -/
theorem krpSingleEntryUpdateOps_isBigO_atTop {R : ℕ} (hR : 0 < R) :
    (fun I_j : ℕ ↦ (krpSingleEntryUpdateOps I_j R : ℝ)) =O[Filter.atTop]
    (fun I_j : ℕ ↦ (R : ℝ) * Real.log ((I_j : ℝ) / (R : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨25 / Real.log 2, Filter.eventually_atTop.mpr ⟨2 * R, fun I_j h2R ↦ ?_⟩⟩
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hx2 : 2 ≤ (I_j : ℝ) / (R : ℝ) := (le_div_iff₀ hR_pos).mpr (by exact_mod_cast h2R)
  have hlog_nn : 0 ≤ Real.log ((I_j : ℝ) / (R : ℝ)) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact singleEntryUpdate_real_le hR h2R

/-- Unguarded multivariate single-entry update bound over `{0 < R}` with
`1 + max 0 (log(I_j / R))`: removes the `2 * R ≤ I_j` restriction needed only for unshifted
`Real.log (I_j / R)`. -/
theorem krpSingleEntryUpdateOps_isBigO_oneAdd :
    (fun p : ℕ × ℕ ↦ (krpSingleEntryUpdateOps p.1 p.2 : ℝ))
      =O[𝓟 {p : ℕ × ℕ | 0 < p.2}]
    (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * (1 + max 0 (Real.log ((p.1 : ℝ) / (p.2 : ℝ))))) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨max 5 (25 / Real.log 2), fun p hR ↦ ?_⟩
  have hR_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hR
  have hlog_nn : 0 ≤ max 0 (Real.log ((p.1 : ℝ) / (p.2 : ℝ))) := le_max_left _ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  by_cases h2R : 2 * p.2 ≤ p.1
  · have h1 := singleEntryUpdate_real_le hR h2R
    have hle1 : Real.log ((p.1 : ℝ) / (p.2 : ℝ)) ≤
        1 + max 0 (Real.log ((p.1 : ℝ) / (p.2 : ℝ))) :=
      le_trans (le_max_right _ _) (by linarith)
    have hlog_nn2 : 0 ≤ Real.log ((p.1 : ℝ) / (p.2 : ℝ)) := by
      have h2R' : 2 * (p.2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h2R
      exact Real.log_nonneg ((le_div_iff₀ hR_pos).mpr (by linarith))
    have hmax_nn : 0 ≤ max (5 : ℝ) (25 / Real.log 2) := by positivity
    calc (krpSingleEntryUpdateOps p.1 p.2 : ℝ)
        ≤ (25 / Real.log 2) * ((p.2 : ℝ) * Real.log ((p.1 : ℝ) / (p.2 : ℝ))) := h1
      _ ≤ max 5 (25 / Real.log 2) *
          ((p.2 : ℝ) * (1 + max 0 (Real.log ((p.1 : ℝ) / (p.2 : ℝ))))) :=
        mul_le_mul (le_max_right _ _)
          (mul_le_mul_of_nonneg_left hle1 hR_pos.le) (mul_nonneg hR_pos.le hlog_nn2) hmax_nn
  · have hlt : p.1 < 2 * p.2 := not_le.mp h2R
    have hK_le : (p.1 + p.2 - 1) / p.2 ≤ 2 := by rw [Nat.div_le_iff_le_mul_add_pred hR]; omega
    have hclog0 : Nat.clog 2 ((p.1 + p.2 - 1) / p.2) ≤ 1 :=
      le_trans (Nat.clog_mono_right 2 hK_le) (by decide)
    have hnat : krpSingleEntryUpdateOps p.1 p.2 ≤ 10 * p.2 := by
      have := krpSingleEntryUpdateOps_le p.1 p.2; nlinarith
    have h5_25 : (10 : ℝ) ≤ 25 / Real.log 2 := by
      have hlog2_le : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]; nlinarith
    calc (krpSingleEntryUpdateOps p.1 p.2 : ℝ)
        ≤ 10 * (p.2 : ℝ) := by exact_mod_cast hnat
      _ ≤ (25 / Real.log 2) * (p.2 : ℝ) := mul_le_mul_of_nonneg_right h5_25 hR_pos.le
      _ ≤ max 5 (25 / Real.log 2) *
          ((p.2 : ℝ) * (1 + max 0 (Real.log ((p.1 : ℝ) / (p.2 : ℝ))))) := by
          have h1 : (1 : ℝ) ≤ 1 + max 0 (Real.log ((p.1 : ℝ) / (p.2 : ℝ))) := by linarith
          calc (25 / Real.log 2) * (p.2 : ℝ)
              ≤ max 5 (25 / Real.log 2) * ((p.2 : ℝ) * 1) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hR_pos.le
            _ ≤ max 5 (25 / Real.log 2) *
                ((p.2 : ℝ) * (1 + max 0 (Real.log ((p.1 : ℝ) / (p.2 : ℝ))))) := by gcongr

/-- Exact scalar arithmetic operation count for replacing a full factor matrix `U_j`. -/
def krpMatrixUpdateOps (I_j R : ℕ) : ℕ := buildOps I_j R R + 2 * I_j * R ^ 2

/-- Definitional expansion of `krpMatrixUpdateOps`. -/
theorem krpMatrixUpdateOps_def (I_j R : ℕ) :
    krpMatrixUpdateOps I_j R = buildOps I_j R R + 2 * I_j * R ^ 2 := by rfl

/-- Total construction operations equal the sum of `krpMatrixUpdateOps (I j) R` over all modes. -/
theorem krpConstructOps_eq_sum_matrixUpdateOps {N : ℕ} (I : Fin N → ℕ) (R : ℕ) :
    krpConstructOps I R = ∑ j : Fin N, krpMatrixUpdateOps (I j) R := by rfl

/-- Non-asymptotic full-matrix update bound: `krpMatrixUpdateOps I_j R ≤ 5 * I_j * R ^ 2`. -/
theorem krpMatrixUpdateOps_le (I_j R : ℕ) : krpMatrixUpdateOps I_j R ≤ 5 * I_j * R ^ 2 := by
  rcases eq_or_ne R 0 with rfl | hR0
  · simp [krpMatrixUpdateOps_def]
  · have hb := buildOps_le (I := I_j) (R := R) (Nat.pos_of_ne_zero hR0)
    rw [krpMatrixUpdateOps_def]; nlinarith

/-- Asymptotic full-matrix update bound `krpMatrixUpdateOps I_j R = O(I_j R^2)`. -/
theorem krpMatrixUpdateOps_isBigO :
    (fun p : ℕ × ℕ ↦ (krpMatrixUpdateOps p.1 p.2 : ℝ)) =O[⊤]
    (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_top]; refine ⟨5, fun p ↦ ?_⟩
  have hle : (krpMatrixUpdateOps p.1 p.2 : ℝ) ≤ 5 * ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := by
    rw [← mul_assoc]; exact_mod_cast krpMatrixUpdateOps_le p.1 p.2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]; exact hle

/-- Exact scalar arithmetic operation count for drawing a batch of `J` samples via Algorithm 2
(including up to `2 * R^3` per mode for on-the-fly `factorGram` computation when `I_k < R`). -/
def krpSampleBatchOps {N : ℕ} (I : Fin N → ℕ) (R J : ℕ) : ℕ :=
  N * (5 * R ^ 3 + buildOps R R 1) +
    J * ∑ k : Fin N, (queryOps R R 1 + rank1QueryOps (I k) R R + R)

/-- Definitional expansion of `krpSampleBatchOps`. -/
theorem krpSampleBatchOps_def {N : ℕ} (I : Fin N → ℕ) (R J : ℕ) :
    krpSampleBatchOps I R J =
      N * (5 * R ^ 3 + buildOps R R 1) +
        J * ∑ k : Fin N, (queryOps R R 1 + rank1QueryOps (I k) R R + R) := by rfl

/-- Sampling from any injected subfamily `e : Fin M ↪ Fin N` costs no more operations than
sampling from the full `N`-mode Khatri-Rao product. -/
theorem krpSampleBatchOps_subfamily_le {M N : ℕ} (I : Fin N → ℕ) (e : Fin M ↪ Fin N)
    (R J : ℕ) :
    krpSampleBatchOps (fun m ↦ I (e m)) R J ≤ krpSampleBatchOps I R J := by
  have hMN : M ≤ N := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  let f (k : Fin N) : ℕ := queryOps R R 1 + rank1QueryOps (I k) R R + R
  have hsum : (∑ m : Fin M, f (e m)) ≤ ∑ k : Fin N, f k := by
    rw [← Finset.sum_map Finset.univ e f]
    exact Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
  rw [krpSampleBatchOps_def, krpSampleBatchOps_def]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hMN) (Nat.mul_le_mul_left J hsum)

/-- Leave-one-out `(N - 1)`-mode batch sampling operation count is bounded by
`krpSampleBatchOps I R J`. -/
theorem krpSampleBatchOps_leaveOneOut_le {N : ℕ} (I : Fin N → ℕ) (j : Fin N) (R J : ℕ) :
    krpSampleBatchOps (fun m ↦ I (otherModesEmbedding j m)) R J ≤ krpSampleBatchOps I R J :=
  krpSampleBatchOps_subfamily_le I (otherModesEmbedding j) R J

private lemma ceilDiv_le_self_local {n R : ℕ} (hR : 0 < R) : (n + R - 1) / R ≤ n := by
  rw [Nat.div_le_iff_le_mul_add_pred hR]
  have h1 : n ≤ R * n := Nat.le_mul_of_pos_left n hR
  have h2 : n + (R - 1) ≤ R * n + (R - 1) := Nat.add_le_add_right h1 (R - 1)
  have h3 : n + R - 1 = n + (R - 1) := by omega
  exact h3 ▸ h2

/-- Non-asymptotic batch sampling operation bound:
`krpSampleBatchOps I R J ≤ 22 * (N * R^3 + J * ∑ k, R^2 * (Nat.clog 2 (max (I k) R) + 1))`. -/
theorem krpSampleBatchOps_le {N : ℕ} {I : Fin N → ℕ} {R : ℕ}
    (hR : 0 < R) (hI : ∀ k : Fin N, 0 < I k) (J : ℕ) :
    krpSampleBatchOps I R J ≤
      22 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
  have hb1 : buildOps R R 1 ≤ 3 * R ^ 3 := by
    calc buildOps R R 1 ≤ 3 * R * R ^ 2 := buildOps_le (I := R) (R := R) Nat.one_pos
      _ = 3 * R ^ 3 := by ring
  have hsetup : N * (5 * R ^ 3 + buildOps R R 1) ≤ 8 * (N * R ^ 3) := by nlinarith
  have hmode (k : Fin N) : queryOps R R 1 + rank1QueryOps (I k) R R + R ≤
      22 * (R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
    have hq1 := queryOps_le hR hR Nat.one_pos
    simp only [Nat.add_sub_cancel, Nat.div_one, one_mul] at hq1
    have hc1 : Nat.clog 2 R ≤ Nat.clog 2 (max (I k) R) :=
      Nat.clog_mono_right 2 (le_max_right (I k) R)
    have hq2 := rank1QueryOps_le (hI k) hR hR
    have hc2 : Nat.clog 2 ((I k + R - 1) / R) ≤ Nat.clog 2 (max (I k) R) :=
      Nat.clog_mono_right 2 (le_trans (ceilDiv_le_self_local hR) (le_max_left (I k) R))
    have hRR2 : R ≤ R ^ 2 := by nlinarith
    have hterm1 : queryOps R R 1 ≤ 11 * (R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
      have : R ^ 2 * Nat.clog 2 R + R ^ 2 ≤ R ^ 2 * (Nat.clog 2 (max (I k) R) + 1) := by nlinarith
      linarith
    have hterm2 : rank1QueryOps (I k) R R ≤ 10 * (R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
      have : R ^ 2 * Nat.clog 2 ((I k + R - 1) / R) + R * R ≤
          R ^ 2 * (Nat.clog 2 (max (I k) R) + 1) := by nlinarith
      linarith
    have hterm3 : R ≤ R ^ 2 * (Nat.clog 2 (max (I k) R) + 1) := by nlinarith
    linarith
  have hsum_le : J * (∑ k : Fin N, (queryOps R R 1 + rank1QueryOps (I k) R R + R)) ≤
      22 * (J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
    calc J * (∑ k : Fin N, (queryOps R R 1 + rank1QueryOps (I k) R R + R))
        ≤ J * ∑ k : Fin N, 22 * (R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) :=
          Nat.mul_le_mul_left J (Finset.sum_le_sum fun k _ ↦ hmode k)
      _ = 22 * (J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
          rw [← Finset.mul_sum]; ring
  rw [krpSampleBatchOps_def]; omega

/-- Asymptotic batch sampling time bound (Theorem 1.1 part 2):
`krpSampleBatchOps I R J = O(N R^3 + J * ∑ k, R^2 * log(max(I_k, R)))` on
`{0 < R ∧ ∀ k, 0 < I k ∧ 2 ≤ max (I k) R}`. -/
theorem krpSampleBatchOps_isBigO {N : ℕ} :
    (fun p : (Fin N → ℕ) × ℕ × ℕ ↦ (krpSampleBatchOps p.1 p.2.1 p.2.2 : ℝ))
      =O[𝓟 {p : (Fin N → ℕ) × ℕ × ℕ |
        0 < p.2.1 ∧ ∀ k : Fin N, 0 < p.1 k ∧ 2 ≤ max (p.1 k) p.2.1}]
    (fun p : (Fin N → ℕ) × ℕ × ℕ ↦
      (N : ℝ) * (p.2.1 : ℝ) ^ 3 +
        (p.2.2 : ℝ) * ∑ k : Fin N,
          (p.2.1 : ℝ) ^ 2 * Real.log (max (p.1 k : ℝ) (p.2.1 : ℝ))) := by
  rw [Asymptotics.isBigO_principal]; refine ⟨66 / Real.log 2, fun p ⟨hR, hI⟩ ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3div_ge_one : (1 : ℝ) ≤ 3 / Real.log 2 := by rw [one_le_div hlog2_pos]; linarith
  have hnat : (krpSampleBatchOps p.1 p.2.1 p.2.2 : ℝ) ≤
      22 * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 +
        (p.2.2 : ℝ) * ∑ k : Fin N,
          (p.2.1 : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) p.2.1) : ℝ) + 1)) := by
    exact_mod_cast krpSampleBatchOps_le hR (fun k ↦ (hI k).1) p.2.2
  have hmode (k : Fin N) :
      (p.2.1 : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) p.2.1) : ℝ) + 1) ≤
        (3 / Real.log 2) * ((p.2.1 : ℝ) ^ 2 * Real.log (max (p.1 k : ℝ) (p.2.1 : ℝ))) := by
    let M := max (p.1 k) p.2.1
    have hM2 : 2 ≤ M := (hI k).2
    have hcast_max : (M : ℝ) = max (p.1 k : ℝ) (p.2.1 : ℝ) := by dsimp [M]; push_cast; rfl
    rw [← hcast_max]
    have hclog := nat_clog_two_le_log_local (by omega : 1 ≤ M)
    have hlog2_le : Real.log 2 ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hM2)
    have hone : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (M : ℝ) := by
      rw [one_div_mul_eq_div, one_le_div hlog2_pos]; exact hlog2_le
    have hsum_c : (Nat.clog 2 M : ℝ) + 1 ≤ (3 / Real.log 2) * Real.log (M : ℝ) := by
      calc (Nat.clog 2 M : ℝ) + 1
          ≤ (2 / Real.log 2) * Real.log (M : ℝ) + (1 / Real.log 2) * Real.log (M : ℝ) :=
            add_le_add hclog hone
        _ = (3 / Real.log 2) * Real.log (M : ℝ) := by ring
    calc (p.2.1 : ℝ) ^ 2 * ((Nat.clog 2 M : ℝ) + 1)
        ≤ (p.2.1 : ℝ) ^ 2 * ((3 / Real.log 2) * Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_c (sq_nonneg _)
      _ = (3 / Real.log 2) * ((p.2.1 : ℝ) ^ 2 * Real.log (M : ℝ)) := by ring
  have hsum_real :
      (∑ k : Fin N, (p.2.1 : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) p.2.1) : ℝ) + 1)) ≤
      (3 / Real.log 2) *
        ∑ k : Fin N, (p.2.1 : ℝ) ^ 2 * Real.log (max (p.1 k : ℝ) (p.2.1 : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hmode k
  set S_log := ∑ k : Fin N, (p.2.1 : ℝ) ^ 2 * Real.log (max (p.1 k : ℝ) (p.2.1 : ℝ))
  have hS_nn : 0 ≤ S_log := Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) <| by
    have hmax : ((max (p.1 k) p.2.1 : ℕ) : ℝ) = max (p.1 k : ℝ) (p.2.1 : ℝ) := by
      push_cast; rfl
    rw [← hmax]; exact Real.log_nonneg (by exact_mod_cast le_trans Nat.one_lt_two.le (hI k).2)
  have hrhs_nn : 0 ≤ (N : ℝ) * (p.2.1 : ℝ) ^ 3 + (p.2.2 : ℝ) * S_log :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hS_nn)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  have h1 : (N : ℝ) * (p.2.1 : ℝ) ^ 3 ≤ (3 / Real.log 2) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3) :=
    le_mul_of_one_le_left (by positivity) h3div_ge_one
  have h2 : (p.2.2 : ℝ) *
      (∑ k : Fin N, (p.2.1 : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) p.2.1) : ℝ) + 1)) ≤
      (3 / Real.log 2) * ((p.2.2 : ℝ) * S_log) := by
    calc (p.2.2 : ℝ) * (∑ k : Fin N, (p.2.1 : ℝ) ^ 2 *
          ((Nat.clog 2 (max (p.1 k) p.2.1) : ℝ) + 1))
        ≤ (p.2.2 : ℝ) * ((3 / Real.log 2) * S_log) :=
          mul_le_mul_of_nonneg_left hsum_real (Nat.cast_nonneg _)
      _ = (3 / Real.log 2) * ((p.2.2 : ℝ) * S_log) := by ring
  calc (krpSampleBatchOps p.1 p.2.1 p.2.2 : ℝ)
      ≤ 22 * ((3 / Real.log 2) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3) +
          (3 / Real.log 2) * ((p.2.2 : ℝ) * S_log)) :=
        le_trans hnat (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num))
    _ = 66 / Real.log 2 * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 + (p.2.2 : ℝ) * S_log) := by ring

/-- Unguarded batch sampling asymptotic bound over `{0 < R ∧ ∀ k, 0 < I k}` using
`1 + Real.log (max (I_k, R))` (removing the `2 ≤ max (I_k, R)` guard needed only at `I_k = R = 1`
where `Real.log 1 = 0`). -/
theorem krpSampleBatchOps_isBigO_oneAdd {N : ℕ} :
    (fun p : (Fin N → ℕ) × ℕ × ℕ ↦ (krpSampleBatchOps p.1 p.2.1 p.2.2 : ℝ))
      =O[𝓟 {p : (Fin N → ℕ) × ℕ × ℕ |
        0 < p.2.1 ∧ ∀ k : Fin N, 0 < p.1 k}]
    (fun p : (Fin N → ℕ) × ℕ × ℕ ↦
      (N : ℝ) * (p.2.1 : ℝ) ^ 3 +
        (p.2.2 : ℝ) * ∑ k : Fin N,
          (p.2.1 : ℝ) ^ 2 * (1 + Real.log (max (p.1 k : ℝ) (p.2.1 : ℝ)))) := by
  rw [Asymptotics.isBigO_principal]; refine ⟨44 / Real.log 2, fun p ⟨hR, hI⟩ ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2div_ge_one : (1 : ℝ) ≤ 2 / Real.log 2 := by rw [one_le_div hlog2_pos]; linarith
  have hnat : (krpSampleBatchOps p.1 p.2.1 p.2.2 : ℝ) ≤
      22 * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 +
        (p.2.2 : ℝ) * ∑ k : Fin N,
          (p.2.1 : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) p.2.1) : ℝ) + 1)) := by
    exact_mod_cast krpSampleBatchOps_le hR hI p.2.2
  have hmode (k : Fin N) :
      (p.2.1 : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) p.2.1) : ℝ) + 1) ≤
        (2 / Real.log 2) *
          ((p.2.1 : ℝ) ^ 2 * (1 + Real.log (max (p.1 k : ℝ) (p.2.1 : ℝ)))) := by
    let M := max (p.1 k) p.2.1
    have hM1 : 1 ≤ M := le_trans hR (le_max_right _ _)
    have hcast_max : (M : ℝ) = max (p.1 k : ℝ) (p.2.1 : ℝ) := by dsimp [M]; push_cast; rfl
    rw [← hcast_max]
    have hclog := nat_clog_two_le_log_local hM1
    have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    have hsum_c : (Nat.clog 2 M : ℝ) + 1 ≤ (2 / Real.log 2) * (1 + Real.log (M : ℝ)) := by nlinarith
    calc (p.2.1 : ℝ) ^ 2 * ((Nat.clog 2 M : ℝ) + 1)
        ≤ (p.2.1 : ℝ) ^ 2 * ((2 / Real.log 2) * (1 + Real.log (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_c (sq_nonneg _)
      _ = (2 / Real.log 2) * ((p.2.1 : ℝ) ^ 2 * (1 + Real.log (M : ℝ))) := by ring
  have hsum_real :
      (∑ k : Fin N, (p.2.1 : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) p.2.1) : ℝ) + 1)) ≤
      (2 / Real.log 2) *
        ∑ k : Fin N, (p.2.1 : ℝ) ^ 2 * (1 + Real.log (max (p.1 k : ℝ) (p.2.1 : ℝ))) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hmode k
  set S_log := ∑ k : Fin N, (p.2.1 : ℝ) ^ 2 * (1 + Real.log (max (p.1 k : ℝ) (p.2.1 : ℝ)))
  have hS_nn : 0 ≤ S_log := Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) <| by
    have hmax : ((max (p.1 k) p.2.1 : ℕ) : ℝ) = max (p.1 k : ℝ) (p.2.1 : ℝ) := by
      push_cast; rfl
    rw [← hmax]
    linarith [Real.log_nonneg (by exact_mod_cast le_trans hR (le_max_right (p.1 k) p.2.1) :
      (1 : ℝ) ≤ max (p.1 k) p.2.1)]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hS_nn))]
  have h1 : (N : ℝ) * (p.2.1 : ℝ) ^ 3 ≤ (2 / Real.log 2) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3) :=
    le_mul_of_one_le_left (by positivity) h2div_ge_one
  have h2 : (p.2.2 : ℝ) *
      (∑ k : Fin N, (p.2.1 : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) p.2.1) : ℝ) + 1)) ≤
      (2 / Real.log 2) * ((p.2.2 : ℝ) * S_log) := by
    calc (p.2.2 : ℝ) * (∑ k : Fin N, (p.2.1 : ℝ) ^ 2 *
          ((Nat.clog 2 (max (p.1 k) p.2.1) : ℝ) + 1))
        ≤ (p.2.2 : ℝ) * ((2 / Real.log 2) * S_log) :=
          mul_le_mul_of_nonneg_left hsum_real (Nat.cast_nonneg _)
      _ = (2 / Real.log 2) * ((p.2.2 : ℝ) * S_log) := by ring
  calc (krpSampleBatchOps p.1 p.2.1 p.2.2 : ℝ)
      ≤ 22 * ((2 / Real.log 2) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3) +
          (2 / Real.log 2) * ((p.2.2 : ℝ) * S_log)) :=
        le_trans hnat (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num))
    _ = 44 / Real.log 2 * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 + (p.2.2 : ℝ) * S_log) := by ring

/-- Scratch scalar storage required by low-memory loop-interchanged sampling (`sampleBatchLowMem`):
one temporary stage-1 sampler `E_k` (`storageScalars R R 1`) plus `G_{>k}`, `V_k`, and optional
on-the-fly `G_k` (`3 * R^2`). -/
def krpScratchScalars (R : ℕ) : ℕ := storageScalars R R 1 + 3 * R ^ 2

/-- Definitional expansion of `krpScratchScalars`. -/
theorem krpScratchScalars_def (R : ℕ) :
    krpScratchScalars R = storageScalars R R 1 + 3 * R ^ 2 := by rfl

/-- Non-asymptotic scratch space bound: `krpScratchScalars R ≤ 4 * R ^ 3` for `0 < R`. -/
theorem krpScratchScalars_le {R : ℕ} (hR : 0 < R) : krpScratchScalars R ≤ 4 * R ^ 3 := by
  rw [krpScratchScalars_def, storageScalars_def]
  have hnot : ¬ (R < 1) := by omega
  rw [ite_eq_right hnot]
  simp only [Nat.add_sub_cancel, Nat.div_one]
  have h2R : 1 ≤ 2 * R := by omega
  have hpow : R ^ 2 ≤ R ^ 3 := Nat.pow_le_pow_right hR (by decide : 2 ≤ 3)
  have hmul : (2 * R - 1) * R ^ 2 + R ^ 2 = 2 * R * R ^ 2 := by
    calc (2 * R - 1) * R ^ 2 + R ^ 2
        = (2 * R - 1) * R ^ 2 + 1 * R ^ 2 := by ring
      _ = (2 * R - 1 + 1) * R ^ 2 := by rw [← Nat.add_mul]
      _ = 2 * R * R ^ 2 := by rw [Nat.sub_add_cancel h2R]
  have h2R3 : 2 * R * R ^ 2 = 2 * R ^ 3 := by ring
  nlinarith

/-- Asymptotic scratch space bound `krpScratchScalars R = O(R^3)` for `0 < R`. -/
theorem krpScratchScalars_isBigO :
    (fun R : ℕ ↦ (krpScratchScalars R : ℝ)) =O[𝓟 {R : ℕ | 0 < R}]
      (fun R : ℕ ↦ (R : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_principal]; refine ⟨4, fun R hR ↦ ?_⟩
  have hle : (krpScratchScalars R : ℝ) ≤ 4 * (R : ℝ) ^ 3 := by
    exact_mod_cast krpScratchScalars_le hR
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]; exact hle

/-! ### 2. Instrumented Execution Cost Wrappers for `KRPSampler` -/

/-- Instrumented `constructKRPSampler` pairing the constructed `KRPSampler` with its executed
construction operation count. -/
noncomputable def constructKRPSamplerWithCost {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j) :
    KRPSampler I R × ℕ :=
  let ops := ∑ j : Fin N,
    ((buildRowSamplerWithCost (U j) (Matrix.of 1) allOnes_posSemidef hR (hI j)).2 +
      if I j < R then 0 else 2 * I j * R ^ 2)
  (constructKRPSampler U hR hI, ops)

/-- First component of `constructKRPSamplerWithCost` equals `constructKRPSampler`. -/
@[simp]
theorem constructKRPSamplerWithCost_fst {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j) :
    (constructKRPSamplerWithCost U hR hI).1 = constructKRPSampler U hR hI := by rfl

/-- Instrumented construction cost of `constructKRPSamplerWithCost` is bounded by
`krpConstructOps I R ≤ 5 * ∑ j, I j * R^2`. -/
theorem constructKRPSamplerWithCost_snd_le {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j) :
    (constructKRPSamplerWithCost U hR hI).2 ≤ krpConstructOps I R ∧
      (constructKRPSamplerWithCost U hR hI).2 ≤ 5 * ∑ j : Fin N, I j * R ^ 2 := by
  have h1 : (constructKRPSamplerWithCost U hR hI).2 ≤ krpConstructOps I R := by
    dsimp only [constructKRPSamplerWithCost]
    rw [krpConstructOps_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hb := (buildRowSamplerWithCost_snd_le (U j) (Matrix.of 1) allOnes_posSemidef hR (hI j)).1
    have hg : (if I j < R then 0 else 2 * I j * R ^ 2) ≤ 2 * I j * R ^ 2 := by
      split_ifs <;> omega
    exact Nat.add_le_add hb hg
  exact ⟨h1, le_trans h1 (krpConstructOps_le I R)⟩

/-- Instrumented single-entry update pairing `ks.updateEntry j r c u_hat` with the executed path
and optional rank-2 Gram update cost (`0` when `ks.Z j` / `ks.G j` are omitted for `I j < R`). -/
def KRPSampler.updateEntryWithCost {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) : KRPSampler I R × ℕ :=
  let treeOps := match (ks.Z j).tree with
    | none => 0
    | some t => 3 * R + t.depth * (2 * R)
  let gramOps := if (ks.G j).isSome then 2 * R else 0
  (ks.updateEntry j r c u_hat, treeOps + gramOps)

/-- First component of `ks.updateEntryWithCost` equals `ks.updateEntry`. -/
@[simp]
theorem KRPSampler.updateEntryWithCost_fst {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) :
    (ks.updateEntryWithCost j r c u_hat).1 = ks.updateEntry j r c u_hat := by rfl

/-- Executed single-entry update cost is bounded by `krpSingleEntryUpdateOps (I j) R` whenever
`ks.depthBound` holds. -/
theorem KRPSampler.updateEntryWithCost_snd_le {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (hdb : ks.depthBound) (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) :
    (ks.updateEntryWithCost j r c u_hat).2 ≤ krpSingleEntryUpdateOps (I j) R ∧
      (ks.updateEntryWithCost j r c u_hat).2 ≤ 5 * R * (Nat.clog 2 ((I j + R - 1) / R) + 1) := by
  have h1 : (ks.updateEntryWithCost j r c u_hat).2 ≤ krpSingleEntryUpdateOps (I j) R := by
    dsimp only [KRPSampler.updateEntryWithCost]
    rw [krpSingleEntryUpdateOps_def]
    have hgram : (if (ks.G j).isSome then 2 * R else 0) ≤ 2 * R := by
      split_ifs <;> omega
    have htree : (match (ks.Z j).tree with
        | none => 0
        | some t => 3 * R + t.depth * (2 * R)) ≤
        3 * R + Nat.clog 2 ((I j + R - 1) / R) * (2 * R) := by
      rcases hzt : (ks.Z j).tree with _ | t
      · simp
      · have hd := KRPSampler.depthBound_apply hdb j hzt
        have hm := Nat.mul_le_mul_right (2 * R) hd
        simp only; omega
    omega
  exact ⟨h1, le_trans h1 (krpSingleEntryUpdateOps_le (I j) R)⟩

/-- Instrumented full-matrix update pairing `ks.updateMatrix j U_new` with its executed rebuild
operation count. -/
noncomputable def KRPSampler.updateMatrixWithCost {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (j : Fin N) (U_new : Matrix (Fin (I j)) (Fin R) ℝ) :
    KRPSampler I R × ℕ :=
  let zCost := (buildRowSamplerWithCost U_new (Matrix.of 1) allOnes_posSemidef
    ks.hR (ks.hI j)).2
  let gCost := if I j < R then 0 else 2 * I j * R ^ 2
  (ks.updateMatrix j U_new, zCost + gCost)

/-- First component of `ks.updateMatrixWithCost` equals `ks.updateMatrix`. -/
@[simp]
theorem KRPSampler.updateMatrixWithCost_fst {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (j : Fin N) (U_new : Matrix (Fin (I j)) (Fin R) ℝ) :
    (ks.updateMatrixWithCost j U_new).1 = ks.updateMatrix j U_new := by rfl

/-- Executed full-matrix update cost is bounded by `krpMatrixUpdateOps (I j) R ≤ 5 * I j * R^2`.
-/
theorem KRPSampler.updateMatrixWithCost_snd_le {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (j : Fin N) (U_new : Matrix (Fin (I j)) (Fin R) ℝ) :
    (ks.updateMatrixWithCost j U_new).2 ≤ krpMatrixUpdateOps (I j) R ∧
      (ks.updateMatrixWithCost j U_new).2 ≤ 5 * I j * R ^ 2 := by
  have h1 : (ks.updateMatrixWithCost j U_new).2 ≤ krpMatrixUpdateOps (I j) R := by
    dsimp only [KRPSampler.updateMatrixWithCost]
    rw [krpMatrixUpdateOps_def]
    have hz := (buildRowSamplerWithCost_snd_le U_new (Matrix.of 1) allOnes_posSemidef
      ks.hR (ks.hI j)).1
    have hg : (if I j < R then 0 else 2 * I j * R ^ 2) ≤ 2 * I j * R ^ 2 := by
      split_ifs <;> omega
    exact Nat.add_le_add hz hg
  exact ⟨h1, le_trans h1 (krpMatrixUpdateOps_le (I j) R)⟩

/-- Instrumented single-mode transition of Algorithm 2 using `E_k.querySampleWithCost` and
`(ks.Z k).rank1QuerySampleWithCost`. -/
noncomputable def KRPSampler.krpStepUpdateWithCost {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) {k : ℕ} (hk : k < N) (E_k : RowSampler R R 1)
    (st : KRPPrefix I k × (Fin R → ℝ)) (p : ℝ × ℝ) :
    (KRPPrefix I (k + 1) × (Fin R → ℝ)) × ℕ :=
  let uRes := E_k.querySampleWithCost st.2 p.1
  let h2 := fun r ↦
    psdEigenvectorMatrix (krpFutureGram_posSemidef ks.U ⟨k, hk⟩) r uRes.1 * st.2 r
  let tRes := (ks.Z ⟨k, hk⟩).rank1QuerySampleWithCost (fun _ ↦ (1 : ℝ)) h2
    (by rw [ks.hZ_Y]; ext i j; simp [Matrix.vecMulVec_apply]) p.2
  let st' := (prefixSnoc hk st.1 tRes.1, st.2 * ks.U ⟨k, hk⟩ tRes.1)
  (st', uRes.2 + tRes.2 + R)

private theorem KRPSampler.krpStepUpdateWithCost_fst {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) {k : ℕ} (hk : k < N) (E_k : RowSampler R R 1)
    (st : KRPPrefix I k × (Fin R → ℝ)) (p : ℝ × ℝ) :
    (ks.krpStepUpdateWithCost hk E_k st p).1 = ks.krpStepUpdate hk E_k st p := by
  simp only [KRPSampler.krpStepUpdateWithCost, KRPSampler.krpStepUpdate_def, twoStageQuery_def,
    RowSampler.querySampleWithCost_fst, RowSampler.rank1QuerySampleWithCost_fst]

/-- Instrumented outer-mode loop-interchanged recursion of `KRPSampler.sampleBatchLowMemAux`. -/
noncomputable def KRPSampler.sampleBatchLowMemAuxWithCost {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    ∀ (k : ℕ), k ≤ N → (Fin J → KRPPrefix I k × (Fin R → ℝ)) × ℕ
  | 0, _ => (fun _ ↦ (prefixZero, 1), 0)
  | k + 1, hk1 =>
    let prev := ks.sampleBatchLowMemAuxWithCost J ω k (Nat.le_of_succ_le hk1)
    let kFin : Fin N := ⟨k, hk1⟩
    let E_res := buildRowSamplerWithCost
      (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
      (ks.factorGram kFin) (ks.gram_posSemidef kFin) Nat.one_pos ks.hR
    let gramCost := if (ks.G kFin).isSome then 0 else 2 * I kFin * R ^ 2
    let setupCost := gramCost + 3 * R ^ 3 + E_res.2
    let steps := fun d ↦ ks.krpStepUpdateWithCost hk1 E_res.1 (prev.1 d) (ω d kFin)
    (fun d ↦ (steps d).1, prev.2 + setupCost + ∑ d : Fin J, (steps d).2)

private theorem KRPSampler.sampleBatchLowMemAuxWithCost_fst {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) (k : ℕ) (hk : k ≤ N) :
    (ks.sampleBatchLowMemAuxWithCost J ω k hk).1 = ks.sampleBatchLowMemAux J ω k hk := by
  induction k with
  | zero =>
    rw [KRPSampler.sampleBatchLowMemAux_zero]; rfl
  | succ k ih =>
    funext d
    simp only [KRPSampler.sampleBatchLowMemAuxWithCost, KRPSampler.sampleBatchLowMemAux_succ,
      buildRowSamplerWithCost_fst, ← KRPSampler.buildStage1Sampler_def,
      KRPSampler.krpStepUpdateWithCost_fst]
    rw [ih (Nat.le_of_succ_le hk)]

/-- Instrumented low-memory `J`-sample batch query pairing `ks.sampleBatchLowMem J ω` with
the exact executed scalar operation count across all `N` modes and `J` samples. -/
noncomputable def KRPSampler.sampleBatchLowMemWithCost {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    (Fin J → ∀ k : Fin N, Fin (I k)) × ℕ :=
  let res := ks.sampleBatchLowMemAuxWithCost J ω N le_rfl
  (fun d ↦ prefixFullEquiv (res.1 d).1, res.2)

/-- First component of `ks.sampleBatchLowMemWithCost J ω` equals `ks.sampleBatchLowMem J ω`. -/
@[simp]
theorem KRPSampler.sampleBatchLowMemWithCost_fst {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    (ks.sampleBatchLowMemWithCost J ω).1 = ks.sampleBatchLowMem J ω := by
  dsimp only [KRPSampler.sampleBatchLowMemWithCost]
  rw [ks.sampleBatchLowMem_def, ks.sampleBatchLowMemAuxWithCost_fst]

private theorem KRPSampler.sampleBatchLowMemAuxWithCost_snd_le {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hdb : ks.depthBound) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ)
    (k : ℕ) (hk : k ≤ N) :
    (ks.sampleBatchLowMemAuxWithCost J ω k hk).2 ≤
      k * (5 * R ^ 3 + buildOps R R 1) +
        J * ∑ a : Fin N, if a.1 < k then
          22 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0 := by
  induction k with
  | zero => simp [KRPSampler.sampleBatchLowMemAuxWithCost]
  | succ k ih =>
    have hk_le : k ≤ N := Nat.le_of_succ_le hk
    have ih' := ih hk_le
    let kFin : Fin N := ⟨k, hk⟩
    have hsetup : (if (ks.G kFin).isSome then 0 else 2 * I kFin * R ^ 2) + 3 * R ^ 3 +
        (buildRowSamplerWithCost
          (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
          (ks.factorGram kFin) (ks.gram_posSemidef kFin) Nat.one_pos ks.hR).2 ≤
        5 * R ^ 3 + buildOps R R 1 := by
      have hg : (if (ks.G kFin).isSome then 0 else 2 * I kFin * R ^ 2) ≤ 2 * R ^ 3 := by
        split_ifs with hsome
        · exact Nat.zero_le _
        · have hnone : ks.G kFin = none := Option.not_isSome_iff_eq_none.mp hsome
          have hlt : I kFin < R := (ks.hG_none_iff kFin).mp hnone
          nlinarith
      have hb := (buildRowSamplerWithCost_snd_le
        (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
        (ks.factorGram kFin) (ks.gram_posSemidef kFin) Nat.one_pos ks.hR).1
      omega
    have hstep (d : Fin J) :
        (ks.krpStepUpdateWithCost hk
          (buildRowSamplerWithCost
            (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
            (ks.factorGram kFin) (ks.gram_posSemidef kFin) Nat.one_pos ks.hR).1
          ((ks.sampleBatchLowMemAuxWithCost J ω k hk_le).1 d) (ω d kFin)).2 ≤
          22 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1)) := by
      dsimp only [KRPSampler.krpStepUpdateWithCost]
      set E_k := (buildRowSamplerWithCost
        (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
        (ks.factorGram kFin) (ks.gram_posSemidef kFin) Nat.one_pos ks.hR).1
      have hE_tree : ∀ t, E_k.tree = some t → t.depth ≤ Nat.clog 2 ((R + 1 - 1) / 1) := by
        dsimp only [E_k]; rw [buildRowSamplerWithCost_fst]
        exact fun t ht ↦ buildRowSampler_tree_depth_le _ _ _ Nat.one_pos ks.hR ht
      have hE := RowSampler.querySampleWithCost_snd_le E_k
        ((ks.sampleBatchLowMemAuxWithCost J ω k hk_le).1 d).2 (ω d kFin).1 ks.hR hE_tree
      simp only [Nat.add_sub_cancel, Nat.div_one, one_mul] at hE
      have hZ := RowSampler.rank1QuerySampleWithCost_snd_le (ks.Z kFin) (fun _ ↦ (1 : ℝ))
        (fun r ↦ psdEigenvectorMatrix (krpFutureGram_posSemidef ks.U kFin) r
          (E_k.querySampleWithCost ((ks.sampleBatchLowMemAuxWithCost J ω k hk_le).1 d).2
            (ω d kFin).1).1 *
          ((ks.sampleBatchLowMemAuxWithCost J ω k hk_le).1 d).2 r)
        (by rw [ks.hZ_Y]; ext i j; simp [Matrix.vecMulVec_apply])
        (ω d kFin).2 ks.hR (fun t ht ↦ KRPSampler.depthBound_apply hdb kFin ht)
      have hc1 : Nat.clog 2 R ≤ Nat.clog 2 (max (I kFin) R) :=
        Nat.clog_mono_right 2 (le_max_right (I kFin) R)
      have hc2 : Nat.clog 2 ((I kFin + R - 1) / R) ≤ Nat.clog 2 (max (I kFin) R) :=
        Nat.clog_mono_right 2 (le_trans (ceilDiv_le_self_local ks.hR) (le_max_left (I kFin) R))
      have hR2 : R ≤ R ^ 2 := by nlinarith [ks.hR]
      have hterm1 : 11 * (R ^ 2 * Nat.clog 2 R + R ^ 2) ≤
          11 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1)) := by
        have : R ^ 2 * Nat.clog 2 R ≤ R ^ 2 * Nat.clog 2 (max (I kFin) R) :=
          Nat.mul_le_mul_left _ hc1
        nlinarith
      have hterm2 : 10 * (R ^ 2 * Nat.clog 2 ((I kFin + R - 1) / R) + R * R) ≤
          10 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1)) := by
        have : R ^ 2 * Nat.clog 2 ((I kFin + R - 1) / R) ≤
            R ^ 2 * Nat.clog 2 (max (I kFin) R) :=
          Nat.mul_le_mul_left _ hc2
        have hsq : R * R = R ^ 2 := (sq R).symm
        nlinarith
      have hterm3 : R ≤ R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1) := by nlinarith
      linarith
    have hsum_d : (∑ d : Fin J,
        (ks.krpStepUpdateWithCost hk
          (buildRowSamplerWithCost
            (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
            (ks.factorGram kFin) (ks.gram_posSemidef kFin) Nat.one_pos ks.hR).1
          ((ks.sampleBatchLowMemAuxWithCost J ω k hk_le).1 d) (ω d kFin)).2) ≤
        J * (22 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1))) := by
      calc (∑ d : Fin J, _)
          ≤ ∑ _d : Fin J, 22 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1)) :=
            Finset.sum_le_sum fun d _ ↦ hstep d
        _ = J * (22 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1))) := by simp
    have hsum_split :
        (∑ a : Fin N, if a.1 < k + 1 then 22 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) =
        (∑ a : Fin N, if a.1 < k then 22 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) +
          22 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1)) := by
      have hk_eq : ∀ a : Fin N,
          (if a.1 < k + 1 then 22 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) =
          (if a.1 < k then 22 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) +
            (if a = kFin then 22 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) := by
        intro a
        by_cases h1 : a.1 < k
        · have hne : a ≠ kFin := fun h ↦ by subst h; simp [kFin] at h1
          have h2 : a.1 < k + 1 := Nat.lt_succ_of_lt h1
          simp [h1, h2, hne]
        · by_cases h2 : a = kFin
          · subst h2; simp [kFin]
          · have h3 : ¬ (a.1 < k + 1) := by
              intro hlt
              have : a.1 = k := by omega
              exact h2 (Fin.ext this)
            simp [h1, h2, h3]
      simp only [hk_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [KRPSampler.sampleBatchLowMemAuxWithCost]
    have htot := Nat.add_le_add (Nat.add_le_add ih' hsetup) hsum_d
    have heq : k * (5 * R ^ 3 + buildOps R R 1) +
        J * ∑ a : Fin N,
          (if a.1 < k then 22 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) +
        (5 * R ^ 3 + buildOps R R 1) + J * (22 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1))) =
        (k + 1) * (5 * R ^ 3 + buildOps R R 1) +
        J * ∑ a : Fin N,
          (if a.1 < k + 1 then 22 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) := by
      rw [hsum_split]; ring
    exact le_trans htot heq.le

/-- Executed batch operation count of `ks.sampleBatchLowMemWithCost J ω` satisfies the exact
Theorem 1.1 bound `22 * (N * R^3 + J * ∑ k, R^2 * (Nat.clog 2 (max (I k) R) + 1))` whenever
`ks.depthBound` holds. -/
theorem KRPSampler.sampleBatchLowMemWithCost_snd_le {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hdb : ks.depthBound) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    (ks.sampleBatchLowMemWithCost J ω).2 ≤
      22 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
  have haux := ks.sampleBatchLowMemAuxWithCost_snd_le hdb J ω N le_rfl
  have hb1 : buildOps R R 1 ≤ 3 * R ^ 3 := by
    calc buildOps R R 1 ≤ 3 * R * R ^ 2 := buildOps_le (I := R) (R := R) Nat.one_pos
      _ = 3 * R ^ 3 := by ring
  have hsetup : N * (5 * R ^ 3 + buildOps R R 1) ≤ 8 * (N * R ^ 3) := by
    have : 5 * R ^ 3 + buildOps R R 1 ≤ 8 * R ^ 3 := by omega
    calc N * (5 * R ^ 3 + buildOps R R 1) ≤ N * (8 * R ^ 3) := Nat.mul_le_mul_left N this
      _ = 8 * (N * R ^ 3) := by ring
  have hsum : (∑ a : Fin N, if a.1 < N then
      22 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) =
      22 * ∑ a : Fin N, R ^ 2 * (Nat.clog 2 (max (I a) R) + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [a.2]
  dsimp only [KRPSampler.sampleBatchLowMemWithCost]
  rw [hsum] at haux
  nlinarith

/-- **Theorem 1.1 (Efficient Khatri-Rao Product Leverage Sampling)**:
for any factor matrices `U_0, ..., U_{N-1}` with `U j ∈ ℝ^{I_j × R}`, `0 < R`, and `0 < I j`,
`ks := constructKRPSampler U hR hI` satisfies instrumented construction, persistent storage
(`O(1)` per mode when `I_j < R`), single-entry update, full-matrix update, low-memory `J`-sample
batch exactness + instrumented complexity, and arbitrary-subfamily exactness. -/
theorem efficient_krp_leverage_sampling {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j) :
    ∃ ks : KRPSampler I R,
      ks.U = U ∧
      ((constructKRPSamplerWithCost U hR hI).1 = ks ∧
        (constructKRPSamplerWithCost U hR hI).2 ≤ 5 * ∑ j : Fin N, I j * R ^ 2 ∧
        ks.storageScalars = krpPersistentStorage I R ∧
        ks.storageScalars ≤ 4 * ∑ j : Fin N, I j * R) ∧
      (∀ (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ),
        (ks.updateEntry j r c u_hat).U = Function.update U j (matrixUpdateEntry (U j) r c u_hat) ∧
        (ks.updateEntryWithCost j r c u_hat).1 = ks.updateEntry j r c u_hat ∧
        (ks.updateEntryWithCost j r c u_hat).2 ≤ 5 * R * (Nat.clog 2 ((I j + R - 1) / R) + 1)) ∧
      (∀ (j : Fin N) (U_new : Matrix (Fin (I j)) (Fin R) ℝ),
        (ks.updateMatrix j U_new).U = Function.update U j U_new ∧
        (ks.updateMatrixWithCost j U_new).1 = ks.updateMatrix j U_new ∧
        (ks.updateMatrixWithCost j U_new).2 ≤ 5 * I j * R ^ 2) ∧
      (∀ (hA : krpFin ks.U ≠ 0) (J : ℕ),
        ks.sampleBatchLowMem J = ks.sampleBatch J ∧
        (krpBatchMeasure J N).map (ks.sampleBatchLowMem J) =
          (Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure) ∧
        (∀ ω, (ks.sampleBatchLowMemWithCost J ω).1 = ks.sampleBatchLowMem J ω ∧
          (ks.sampleBatchLowMemWithCost J ω).2 ≤
            22 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1))) ∧
        krpScratchScalars R ≤ 4 * R ^ 3) ∧
      (∀ {M : ℕ} (e : Fin M ↪ Fin N)
          (hSub : krpFin (subfamilyFactors ks.U e) ≠ 0) (J : ℕ),
        (krpBatchMeasure J M).map (ks.sampleSubfamilyBatch e J) =
          Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hSub).toMeasure) := by
  let ks := constructKRPSampler U hR hI
  have hU : ks.U = U := constructKRPSampler_U U hR hI
  have hdb : ks.depthBound := constructKRPSampler_depthBound U hR hI
  have hstor : ks.storageScalars = krpPersistentStorage I R :=
    constructKRPSampler_storageScalars U hR hI
  refine ⟨ks, hU,
    ⟨rfl, (constructKRPSamplerWithCost_snd_le U hR hI).2, hstor,
      hstor ▸ krpPersistentStorage_le hR hI⟩,
    fun j r c u_hat ↦
      ⟨by rw [ks.updateEntry_U, hU], rfl, (ks.updateEntryWithCost_snd_le hdb j r c u_hat).2⟩,
    fun j U_new ↦
      ⟨by rw [ks.updateMatrix_U, hU], rfl, (ks.updateMatrixWithCost_snd_le j U_new).2⟩,
    fun hA J ↦ ⟨ks.sampleBatchLowMem_eq_sampleBatch J,
      ks.map_sampleBatchLowMem_eq_productMeasure hA J,
      fun ω ↦ ⟨ks.sampleBatchLowMemWithCost_fst J ω,
        ks.sampleBatchLowMemWithCost_snd_le hdb J ω⟩,
      krpScratchScalars_le hR⟩,
    fun e hSub J ↦ ks.map_sampleSubfamilyBatch_eq_productMeasure e hSub J⟩

/-! ### 3. Concrete Non-Degenerate Witnesses (`I = ![3, 2]` and Small-Row `I = ![3, 1]`) -/

/-- Mode dimensions `I = ![3, 2]` for the concrete `KRPSampler` witness. -/
abbrev krpWitnessDim : Fin 2 → ℕ := ![3, 2]

/-- Concrete factor matrices `U₀ ∈ ℝ^{3 × 2}` and `U₁ ∈ ℝ^{2 × 2}` for `krpWitnessSampler`.
-/
def krpWitnessFactors : ∀ j : Fin 2, Matrix (Fin (krpWitnessDim j)) (Fin 2) ℝ :=
  Fin.cons (Matrix.of ![![1, 2], ![2, -1], ![1, 1]])
    (Fin.cons (Matrix.of ![![1, 4], ![2, -2]]) fun i ↦ i.elim0)

/-- Concrete `KRPSampler ![3, 2] 2` instance constructed via `constructKRPSampler`. -/
def krpWitnessSampler : KRPSampler krpWitnessDim 2 :=
  constructKRPSampler krpWitnessFactors (by decide) (by intro j; fin_cases j <;> decide)

/-- Factor matrices stored in `krpWitnessSampler`. -/
@[simp]
theorem krpWitnessSampler_U : krpWitnessSampler.U = krpWitnessFactors := by
  simp [krpWitnessSampler]

private lemma krpWitness_krpFin_ne_zero : krpFin krpWitnessSampler.U ≠ 0 := fun h ↦ by
  let idx0 : ∀ k : Fin 2, Fin (krpWitnessDim k) :=
    Fin.cons (0 : Fin 3) (Fin.cons (0 : Fin 2) fun i ↦ i.elim0)
  have h0 : krpFin krpWitnessSampler.U idx0 0 = 0 := by rw [h]; rfl
  have hval : krpFin krpWitnessSampler.U idx0 0 = 1 := by
    rw [krpWitnessSampler_U]; simp only [krpFin_apply, Fin.prod_univ_two, krpWitnessFactors]
    change (Matrix.of ![![1, 2], ![2, -1], ![1, 1]] : Matrix (Fin 3) (Fin 2) ℝ) 0 0 *
      (Matrix.of ![![1, 4], ![2, -2]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1; norm_num
  linarith

private lemma krpWitness_leaveOneOut_ne_zero : krpLeaveOneOut krpWitnessSampler.U 0 ≠ 0 :=
  fun h ↦ by
    let rem0 : ∀ k : OtherModes 2 0, Fin (krpWitnessDim k.1) := fun k ↦ ⟨0, by
      have hk : k.1 = 1 := by fin_cases k; rfl
      rw [hk]; decide⟩
    have h0 : krpLeaveOneOut krpWitnessSampler.U 0
        (matricizeColEquiv krpWitnessDim 0 rem0) 0 = 0 := by rw [h]; rfl
    rw [krpLeaveOneOut_colEquiv, krpWitnessSampler_U] at h0
    have huniv : (Finset.univ : Finset (OtherModes 2 0)) = {⟨1, by decide⟩} := by decide
    rw [huniv, Finset.prod_singleton] at h0
    change (Matrix.of ![![1, 4], ![2, -2]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 at h0
    norm_num at h0

/-- Non-degenerate verification of `constructKRPSampler`, multi-leaf tree structure on mode `0`,
`updateEntry`, `updateMatrix`, `sampleBatchLowMem = sampleBatch`, full KRP pushforward
`map_sampleOne_eq_rowLeveragePMF`, and leave-one-out pushforward
`map_sampleLeaveOneOutBatch_eq_productMeasure`. -/
theorem krpSampler_concrete_witness :
    let U1_new : Matrix (Fin (krpWitnessDim 1)) (Fin 2) ℝ := Matrix.of ![![3, 1], ![-1, 2]]
    ∃ (hA : krpFin krpWitnessSampler.U ≠ 0) (hU0 : krpLeaveOneOut krpWitnessSampler.U 0 ≠ 0)
      (t0 : SegTree 2),
      (krpWitnessSampler.Z 0).tree = some t0 ∧
      t0.leafCount = 2 ∧
      t0.depth = 1 ∧
      (krpWitnessSampler.updateEntry 0 ⟨2, by decide⟩ 1 5).U 0 ⟨2, by decide⟩ 1 = 5 ∧
      (krpWitnessSampler.updateEntry 0 ⟨2, by decide⟩ 1 5).U 1 = krpWitnessFactors 1 ∧
      (krpWitnessSampler.updateMatrix 1 U1_new).U 1 = U1_new ∧
      (krpWitnessSampler.updateMatrix 1 U1_new).U 0 = krpWitnessFactors 0 ∧
      krpWitnessSampler.sampleBatchLowMem 3 = krpWitnessSampler.sampleBatch 3 ∧
      (krpSampleMeasure 2).map krpWitnessSampler.sampleOne = (rowLeveragePMF hA).toMeasure ∧
      (krpBatchMeasure 4 1).map (krpWitnessSampler.sampleLeaveOneOutBatch 0 4) =
        Measure.pi fun _ : Fin 4 ↦ (rowLeveragePMF hU0).toMeasure := by
  intro U1_new
  let t0 := buildSegTree (krpWitnessFactors 0) 2 (by decide) 0 3
  have htree0 : (krpWitnessSampler.Z 0).tree = some t0 := by
    rw [krpWitnessSampler, constructKRPSampler_Z]
    exact buildRowSampler_tree_of_le (krpWitnessFactors 0) (Matrix.of 1) allOnes_posSemidef
      (by decide) (by decide) (by decide)
  have hlc : t0.leafCount = 2 := by
    simpa [t0] using buildSegTree_leafCount (krpWitnessFactors 0) 2 (by decide) (by decide : 0 < 3)
  have hdepth : t0.depth = 1 := by
    have hle := buildSegTree_root_depth_le (I := 3) (krpWitnessFactors 0) 2 (by decide) (by decide)
    have hclog : Nat.clog 2 ((3 + 2 - 1) / 2) = 1 := by decide
    rw [hclog] at hle
    have hpos : 1 ≤ t0.depth := by
      by_contra h0
      have hd0 : t0.depth = 0 := by omega
      cases ht : t0 with
      | leaf =>
        have : t0.leafCount = 1 := by rw [ht, SegTree.leaf_leafCount]
        omega
      | node => rw [ht, SegTree.node_depth] at hd0; omega
    exact le_antisymm hle hpos
  refine ⟨krpWitness_krpFin_ne_zero, krpWitness_leaveOneOut_ne_zero, t0, htree0, hlc, hdepth,
    ?_, ?_, ?_, ?_, krpWitnessSampler.sampleBatchLowMem_eq_sampleBatch 3,
    krpWitnessSampler.map_sampleOne_eq_rowLeveragePMF krpWitness_krpFin_ne_zero,
    krpWitnessSampler.map_sampleLeaveOneOutBatch_eq_productMeasure 0
      krpWitness_leaveOneOut_ne_zero 4⟩
  · rw [krpWitnessSampler.updateEntry_U, Function.update_self, matrixUpdateEntry_self]
  · rw [krpWitnessSampler.updateEntry_U, Function.update_of_ne (by decide), krpWitnessSampler_U]
  · rw [krpWitnessSampler.updateMatrix_U, Function.update_self]
  · rw [krpWitnessSampler.updateMatrix_U, Function.update_of_ne (by decide), krpWitnessSampler_U]

/-- Mode dimensions `I = ![3, 1]` (`I 1 = 1 < 2 = R`) exercising the `I_j < R` `O(1)`-storage
omitted-Gram regime alongside `R ≤ I 0`. -/
abbrev krpSmallWitnessDim : Fin 2 → ℕ := ![3, 1]

/-- Concrete factor matrices `U₀ ∈ ℝ^{3 × 2}` and `U₁ ∈ ℝ^{1 × 2}` for `krpSmallWitnessSampler`. -/
def krpSmallWitnessFactors : ∀ j : Fin 2, Matrix (Fin (krpSmallWitnessDim j)) (Fin 2) ℝ :=
  Fin.cons (Matrix.of ![![1, 2], ![2, -1], ![1, 1]])
    (Fin.cons (Matrix.of ![![2, 3]]) fun i ↦ i.elim0)

/-- Concrete `KRPSampler ![3, 1] 2` instance constructed via `constructKRPSampler`. -/
def krpSmallWitnessSampler : KRPSampler krpSmallWitnessDim 2 :=
  constructKRPSampler krpSmallWitnessFactors (by decide) (by intro j; fin_cases j <;> decide)

/-- Factor matrices stored in `krpSmallWitnessSampler`. -/
@[simp]
theorem krpSmallWitnessSampler_U : krpSmallWitnessSampler.U = krpSmallWitnessFactors := by
  simp [krpSmallWitnessSampler]

private lemma krpSmallWitness_krpFin_ne_zero : krpFin krpSmallWitnessSampler.U ≠ 0 := fun h ↦ by
  let idx0 : ∀ k : Fin 2, Fin (krpSmallWitnessDim k) :=
    Fin.cons (0 : Fin 3) (Fin.cons (0 : Fin 1) fun i ↦ i.elim0)
  have h0 : krpFin krpSmallWitnessSampler.U idx0 0 = 0 := by rw [h]; rfl
  have hval : krpFin krpSmallWitnessSampler.U idx0 0 = 2 := by
    rw [krpSmallWitnessSampler_U]
    simp only [krpFin_apply, Fin.prod_univ_two, krpSmallWitnessFactors]
    change (Matrix.of ![![1, 2], ![2, -1], ![1, 1]] : Matrix (Fin 3) (Fin 2) ℝ) 0 0 *
      (Matrix.of ![![2, 3]] : Matrix (Fin 1) (Fin 2) ℝ) 0 0 = 2; norm_num
  linarith

/-- Non-degenerate verification of the `I_1 = 1 < R = 2` small-row regime:
mode 1 stores `0` trees and `0` Gram matrices (`G 1 = none`, `(Z 1).tree = none`, total
mode-1 storage `= 1`), recovers `factorGram 1 = (U 1)ᵀ * U 1`, satisfies
`storageScalars = krpPersistentStorage ![3, 1] 2 = 17 ≤ 32`, and runs
`sampleBatchLowMemWithCost` with exact output and Theorem 1.1 operation bound. -/
theorem krpSmallWitness_verification :
    ∃ hA : krpFin krpSmallWitnessSampler.U ≠ 0,
      krpSmallWitnessSampler.G 1 = none ∧
      (krpSmallWitnessSampler.Z 1).tree = none ∧
      (krpSmallWitnessSampler.Z 1).storageScalars +
        (if (krpSmallWitnessSampler.G 1).isSome then 2 ^ 2 else 0) = 1 ∧
      krpSmallWitnessSampler.factorGram 1 =
        (krpSmallWitnessFactors 1)ᵀ * krpSmallWitnessFactors 1 ∧
      krpSmallWitnessSampler.storageScalars = krpPersistentStorage krpSmallWitnessDim 2 ∧
      krpSmallWitnessSampler.storageScalars = 17 ∧
      krpSmallWitnessSampler.storageScalars ≤ 4 * ∑ j : Fin 2, krpSmallWitnessDim j * 2 ∧
      (krpBatchMeasure 2 2).map (krpSmallWitnessSampler.sampleBatchLowMem 2) =
        Measure.pi (fun _ : Fin 2 ↦ (rowLeveragePMF hA).toMeasure) ∧
      ∀ ω, (krpSmallWitnessSampler.sampleBatchLowMemWithCost 2 ω).1 =
          krpSmallWitnessSampler.sampleBatchLowMem 2 ω ∧
        (krpSmallWitnessSampler.sampleBatchLowMemWithCost 2 ω).2 ≤
          22 * (2 * 2 ^ 3 +
            2 * ∑ k : Fin 2, 2 ^ 2 * (Nat.clog 2 (max (krpSmallWitnessDim k) 2) + 1)) := by
  have hlt1 : krpSmallWitnessDim 1 < 2 := by decide
  have hG1 : krpSmallWitnessSampler.G 1 = none := (krpSmallWitnessSampler.hG_none_iff 1).mpr hlt1
  have hZ1 : (krpSmallWitnessSampler.Z 1).tree = none := by
    rw [krpSmallWitnessSampler, constructKRPSampler_Z]
    exact buildRowSampler_tree_of_lt _ _ _ (by decide) (by decide) hlt1
  have hm1 := krpSmallWitnessSampler.mode_storageScalars_of_lt hlt1
  have hfg1 : krpSmallWitnessSampler.factorGram 1 =
      (krpSmallWitnessFactors 1)ᵀ * krpSmallWitnessFactors 1 := by
    rw [krpSmallWitnessSampler.factorGram_eq 1, krpSmallWitnessSampler_U]
  have hstor_eq : krpSmallWitnessSampler.storageScalars =
      krpPersistentStorage krpSmallWitnessDim 2 :=
    constructKRPSampler_storageScalars krpSmallWitnessFactors (by decide)
      (fun j ↦ by fin_cases j <;> decide)
  have hstor_val : krpSmallWitnessSampler.storageScalars = 17 := by
    rw [hstor_eq, krpPersistentStorage_def, Fin.sum_univ_two]
    rw [show krpSmallWitnessDim 0 = 3 from rfl, show krpSmallWitnessDim 1 = 1 from rfl]
    rw [storageScalars_def, storageScalars_lt (by decide)]; decide
  have hdb : krpSmallWitnessSampler.depthBound :=
    constructKRPSampler_depthBound krpSmallWitnessFactors (by decide)
      (fun j ↦ by fin_cases j <;> decide)
  refine ⟨krpSmallWitness_krpFin_ne_zero, hG1, hZ1, hm1, hfg1, hstor_eq, hstor_val, ?_,
    krpSmallWitnessSampler.map_sampleBatchLowMem_eq_productMeasure
      krpSmallWitness_krpFin_ne_zero 2,
    fun ω ↦ ⟨krpSmallWitnessSampler.sampleBatchLowMemWithCost_fst 2 ω,
      krpSmallWitnessSampler.sampleBatchLowMemWithCost_snd_le hdb 2 ω⟩⟩
  rw [hstor_val, Fin.sum_univ_two]; decide

end Papers.arxiv_2301_12584
