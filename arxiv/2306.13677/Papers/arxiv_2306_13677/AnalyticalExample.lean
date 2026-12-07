module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, "Dynamic Net
   Metering for Energy Communities", arXiv:2306.13677 (v3), https://arxiv.org/abs/2306.13677v3,
   DOI: https://doi.org/10.1109/TEMPR.2024.3354162. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13677.Equilibrium
public import Papers.arxiv_2306_13677.CoalitionStability
public import Papers.arxiv_2306_13677.StorageOptimality

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Three-Prosumer Analytical Example and Joint Non-Vacuity Instantiations

This module formalizes Appendix A (`AppendixExample.tex` lines 1–24) and constructs explicit
joint non-vacuity instantiations of the deterministic, stochastic, and BESS theorems of Ahmed S.
Alahmed and Lang Tong, *Dynamic Net Metering for Energy Communities* (`arXiv:2306.13677v3`), under
standard Lean axioms:

1. **Appendix A Community Regularity (`AppendixExample.tex` lines 1–6)**: three-prosumer
   community (`Fin 3`) with single flexible device (`Fin 1`), logarithmic utilities
   `1.5 \ln d` for `i = 0, 1` and quadratic utility `2 d - \frac{1}{2} d^2` for `i = 2` on
   `[\pi^-, \pi^+] = [1/5, 1/2]`, verified via `appendixA_isConcaveCommunity` (including
   explicit boundary condition `U_i(0) = 0`).
2. **Exact Thresholds, Clearing Price, Optimal Demands, Net Consumptions, Payments, and Surpluses
   (`AppendixExample.tex` lines 6–23)**: `appendixA_coalitionThreshold_piPlus` (`7.5` kW),
   `appendixA_coalitionThreshold_piMinus` (`16.8` kW), `appendixA_dnemPrice_eq` (`\sqrt{19} - 4
   \approx \$0.36`/kWh), `appendixA_dnemOptimalDemand_eq` & `appendixA_dnemOptimalDemand_approx`,
   `appendixA_dnemOptimalNetConsumption_eq_and_approx`, net-zero balance
   `appendixA_coalitionNetConsumption_eq_zero`, `appendixA_dnemPayment_eq_and_approx`, strict
   payment comparisons (`appendixA_dnemPayment_lt_standalonePayment`),
   `appendixA_standaloneOptimalSurplus_eq` & `appendixA_standaloneOptimalSurplus_approx`,
   `appendixA_dnemMemberSurplus_eq_and_approx`, strict surplus gains (`2.41 < 2.44`,
   `1.125 < 1.34`), and verified Case-1 exact-vs-rounded errata
   (`appendixA_exact_vs_rounded_errata`).
3. **Joint Non-Vacuity Instantiations (Pointwise, Stochastic, and $T=2$ BESS Co-Optimization)**:
   - Deterministic Theorem 1 & Theorem 2 on Appendix A
     (`appendixA_equilibrium_and_group_rationality`);
   - Two-point Bernoulli/uniform probability space instantiation of stochastic Theorem 1
     (`appendixA_stochastic_equilibrium_witness`);
   - Concrete two-interval (`T = 2`) BESS Generalized D-NEM joint witness verifying all
     hypotheses of `isCostCausationConforming_genDnem`, `projectedMyopicSoC_mem_Icc`, and
     `expectedMultiIntervalWelfare_le_constrainedGenDnem_of_soc_mem_Icc` simultaneously
     (`bess_twoStage_joint_nonvacuity`).

## Main declarations

* `Papers.arxiv_2306_13677.appendixADMin`, `Papers.arxiv_2306_13677.appendixADMax`,
  `Papers.arxiv_2306_13677.appendixAU`, `Papers.arxiv_2306_13677.appendixAL`,
  `Papers.arxiv_2306_13677.appendixAF`, `Papers.arxiv_2306_13677.appendixAGen`
* `Papers.arxiv_2306_13677.appendixA_isConcaveCommunity`,
  `Papers.arxiv_2306_13677.appendixA_dnemPrice_eq`,
  `Papers.arxiv_2306_13677.appendixA_dnemOptimalDemand_eq`,
  `Papers.arxiv_2306_13677.appendixA_dnemOptimalDemand_approx`,
  `Papers.arxiv_2306_13677.appendixA_dnemOptimalNetConsumption_eq_and_approx`,
  `Papers.arxiv_2306_13677.appendixA_coalitionNetConsumption_eq_zero`,
  `Papers.arxiv_2306_13677.appendixA_dnemPayment_eq_and_approx`,
  `Papers.arxiv_2306_13677.appendixA_dnemPayment_lt_standalonePayment`,
  `Papers.arxiv_2306_13677.appendixA_standaloneOptimalSurplus_approx`,
  `Papers.arxiv_2306_13677.appendixA_dnemMemberSurplus_eq_and_approx`,
  `Papers.arxiv_2306_13677.appendixA_standaloneOptimalSurplus_lt_dnemMemberSurplus`,
  `Papers.arxiv_2306_13677.appendixA_exact_vs_rounded_errata`
* `Papers.arxiv_2306_13677.appendixA_equilibrium_and_group_rationality`,
  `Papers.arxiv_2306_13677.appendixA_stochastic_equilibrium_witness`,
  `Papers.arxiv_2306_13677.bess_twoStage_joint_nonvacuity`

## Source correspondence

* Appendix A (`AppendixExample.tex` lines 1–24): all Appendix A declarations and deterministic
  equilibrium/group-rationality witnesses.
* Section IV-C Stochastic Equilibrium & Section V-A–D BESS Co-Optimization:
  `appendixA_stochastic_equilibrium_witness`, `bess_twoStage_joint_nonvacuity`.

## Formalization Notes

* `AppendixExample.tex` lines 16–17 (`arXiv:2306.13677v3`): prints
  `P_1^{\chi^*} = P_2^{\chi^*} = -\$0.30` (exact `43/2 - 5\sqrt{19} \approx -0.2945`, rounding to
  `-\$0.29`) and `S_3^{\chi^*} = \$1.34` (exact `55/2 - 6\sqrt{19} \approx 1.3466`, rounding to
  `\$1.35`) from intermediate two-decimal rounding (`\$0.36`, `1.64`, `-0.82`); disproved against
  exact values in `appendixA_exact_vs_rounded_errata`.
-/

public section

namespace Papers.arxiv_2306_13677

open MeasureTheory

/-! ### Appendix A: Three-prosumer analytical community (`Fin 3`, single device `Fin 1`) -/

section AppendixACommunity

/-- Lower consumption bounds for the 3-prosumer community (`Fin 3`, single device `Fin 1`,
non-binding box `[1, 10]` for log prosumers `0, 1` and `[0, 2]` for quadratic prosumer `2`). -/
def appendixADMin : Fin 3 → Fin 1 → ℝ := fun i _ ↦ if i.val < 2 then 1 else 0

/-- Upper consumption bounds for the 3-prosumer community. -/
def appendixADMax : Fin 3 → Fin 1 → ℝ := fun i _ ↦ if i.val < 2 then 10 else 2

/-- Device utilities `U_i` (`1.5 \ln d` for `i = 0, 1` and `2 d - \frac{1}{2} d^2` for `i = 2`).
-/
noncomputable def appendixAU : Fin 3 → Fin 1 → ℝ → ℝ :=
  fun i _ d ↦ if i.val < 2 then (3 / 2) * Real.log d else 2 * d - 1 / 2 * d ^ 2

/-- At zero consumption, every Appendix A member utility vanishes (`U_i(0) = 0`). -/
theorem appendixAU_zero (i : Fin 3) (k : Fin 1) : appendixAU i k 0 = 0 := by
  unfold appendixAU
  split_ifs <;> simp

/-- Marginal utilities `L_i` (`1.5 / d` for `i = 0, 1` and `2 - d` for `i = 2`). -/
noncomputable def appendixAL : Fin 3 → Fin 1 → ℝ → ℝ :=
  fun i _ d ↦ if i.val < 2 then (3 / 2) / d else 2 - d

/-- Inverse marginal utilities `f_i` (`1.5 / y` for `i = 0, 1` and `2 - y` for `i = 2`). -/
noncomputable def appendixAF : Fin 3 → Fin 1 → ℝ → ℝ :=
  fun i _ y ↦ if i.val < 2 then (3 / 2) / y else 2 - y

/-- BTM renewable generation profile `g = (5, 5, 0)` kW. -/
def appendixAGen : Fin 3 → ℝ := ![5, 5, 0]

private lemma appendixA_lt_two {i : Fin 3} (hi : i.val < 2) :
    appendixADMin i 0 = 1 ∧ appendixADMax i 0 = 10 ∧
    appendixAU i 0 = (fun d ↦ (3 / 2) * Real.log d) ∧
    appendixAL i 0 = (fun d ↦ (3 / 2) / d) ∧
    appendixAF i 0 = (fun y ↦ (3 / 2) / y) := by
  refine ⟨?_, ?_, funext fun _ ↦ ?_, funext fun _ ↦ ?_, funext fun _ ↦ ?_⟩
  all_goals simp [appendixADMin, appendixADMax, appendixAU, appendixAL, appendixAF, hi]

private lemma appendixA_eq_two :
    appendixADMin 2 0 = 0 ∧ appendixADMax 2 0 = 2 ∧
    appendixAU 2 0 = (fun d ↦ 2 * d - 1 / 2 * d ^ 2) ∧
    appendixAL 2 0 = (fun d ↦ 2 - d) ∧
    appendixAF 2 0 = (fun y ↦ 2 - y) := by
  refine ⟨?_, ?_, funext fun _ ↦ ?_, funext fun _ ↦ ?_, funext fun _ ↦ ?_⟩
  all_goals simp [appendixADMin, appendixADMax, appendixAU, appendixAL, appendixAF]

/-- The 3-prosumer analytical community satisfies `IsConcaveCommunity` on `[\pi^-, \pi^+] =
[1/5, 1/2]`. -/
theorem appendixA_isConcaveCommunity :
    IsConcaveCommunity (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      (1 / 5) (1 / 2) appendixADMin appendixADMax appendixAU appendixAL appendixAF := by
  rw [isConcaveCommunity_iff]
  refine ⟨by norm_num, by norm_num, fun i _ k _ ↦ ?_⟩
  fin_cases k
  fin_cases i
  · obtain ⟨h1, h2, h3, h4, h5⟩ := appendixA_lt_two (i := 0) (by decide)
    change IsConcaveDeviceUtility (1 / 5) (1 / 2) (appendixADMin 0 0) (appendixADMax 0 0)
      (appendixAU 0 0) (appendixAL 0 0) (appendixAF 0 0)
    rw [h1, h2, h3, h4, h5]
    exact isConcaveDeviceUtility_log (1 / 5) (1 / 2) 1 10 (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := appendixA_lt_two (i := 1) (by decide)
    change IsConcaveDeviceUtility (1 / 5) (1 / 2) (appendixADMin 1 0) (appendixADMax 1 0)
      (appendixAU 1 0) (appendixAL 1 0) (appendixAF 1 0)
    rw [h1, h2, h3, h4, h5]
    exact isConcaveDeviceUtility_log (1 / 5) (1 / 2) 1 10 (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := appendixA_eq_two
    have hf : (fun y : ℝ ↦ (2 - y) / (1 : ℝ)) = fun y ↦ 2 - y := funext fun y ↦ div_one (2 - y)
    have hU : (fun d : ℝ ↦ 2 * d - 1 / 2 * 1 * d ^ 2) = fun d ↦ 2 * d - 1 / 2 * d ^ 2 := by
      funext d; ring
    have hL : (fun d : ℝ ↦ 2 - 1 * d) = fun d ↦ 2 - d := by funext d; ring
    have hq := isConcaveDeviceUtility_quadratic (1 / 5) (1 / 2) 0 2 2 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hf, hU, hL] at hq
    change IsConcaveDeviceUtility (1 / 5) (1 / 2) (appendixADMin 2 0) (appendixADMax 2 0)
      (appendixAU 2 0) (appendixAL 2 0) (appendixAF 2 0)
    rwa [h1, h2, h3, h4, h5]

private lemma appendixA_optimalDeviceDemand_of_mem_Icc {y : ℝ}
    (hy : y ∈ Set.Icc (1 / 5 : ℝ) (1 / 2)) (i : Fin 3) :
    optimalDeviceDemand (appendixADMin i 0) (appendixADMax i 0) (appendixAF i 0) y =
      appendixAF i 0 y := by
  have hy_pos : 0 < y := by linarith [hy.1]
  fin_cases i
  · obtain ⟨h1, h2, _, _, h5⟩ := appendixA_lt_two (i := 0) (by decide)
    change optimalDeviceDemand (appendixADMin 0 0) (appendixADMax 0 0) (appendixAF 0 0) y =
      appendixAF 0 0 y
    rw [h1, h2, h5]
    have hge : (1 : ℝ) ≤ (3 / 2) / y := (le_div_iff₀ hy_pos).mpr (by linarith [hy.2])
    have hle : (3 / 2) / y ≤ 10 := (div_le_iff₀ hy_pos).mpr (by linarith [hy.1])
    exact optimalDeviceDemand_of_mem_Icc ⟨hge, hle⟩
  · obtain ⟨h1, h2, _, _, h5⟩ := appendixA_lt_two (i := 1) (by decide)
    change optimalDeviceDemand (appendixADMin 1 0) (appendixADMax 1 0) (appendixAF 1 0) y =
      appendixAF 1 0 y
    rw [h1, h2, h5]
    have hge : (1 : ℝ) ≤ (3 / 2) / y := (le_div_iff₀ hy_pos).mpr (by linarith [hy.2])
    have hle : (3 / 2) / y ≤ 10 := (div_le_iff₀ hy_pos).mpr (by linarith [hy.1])
    exact optimalDeviceDemand_of_mem_Icc ⟨hge, hle⟩
  · obtain ⟨h1, h2, _, _, h5⟩ := appendixA_eq_two
    change optimalDeviceDemand (appendixADMin 2 0) (appendixADMax 2 0) (appendixAF 2 0) y =
      appendixAF 2 0 y
    rw [h1, h2, h5]
    exact optimalDeviceDemand_of_mem_Icc ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-- For any `y \in [1/5, 1/2]`, the grand-coalition threshold `f_{\mathcal{N}}(y)` equals
`3 / y + (2 - y)`. -/
theorem appendixA_coalitionThreshold_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc (1 / 5 : ℝ) (1 / 2)) :
    coalitionThreshold (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      appendixADMin appendixADMax appendixAF y = 3 / y + (2 - y) := by
  rw [coalitionThreshold_def, Fin.sum_univ_three]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    appendixA_optimalDeviceDemand_of_mem_Icc hy]
  simp only [appendixAF, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.ofNat_pos, Nat.one_lt_ofNat,
    Nat.lt_irrefl, ↓reduceIte]
  ring

/-- Upper price threshold `f_{\mathcal{N}}(\pi^+) = 7.5` kW. -/
theorem appendixA_coalitionThreshold_piPlus :
    coalitionThreshold (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      appendixADMin appendixADMax appendixAF (1 / 2) = 15 / 2 := by
  rw [appendixA_coalitionThreshold_of_mem_Icc ⟨by norm_num, by norm_num⟩]; norm_num

/-- Lower price threshold `f_{\mathcal{N}}(\pi^-) = 16.8` kW. -/
theorem appendixA_coalitionThreshold_piMinus :
    coalitionThreshold (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      appendixADMin appendixADMax appendixAF (1 / 5) = 84 / 5 := by
  rw [appendixA_coalitionThreshold_of_mem_Icc ⟨by norm_num, by norm_num⟩]; norm_num

/-- Aggregate community generation `g_{\mathcal{N}} = 10` kW. -/
theorem appendixA_coalitionGeneration :
    coalitionGeneration (Finset.univ : Finset (Fin 3)) appendixAGen = 10 := by
  rw [coalitionGeneration_def, Fin.sum_univ_three]
  norm_num [appendixAGen]

/-- `g_{\mathcal{N}} = 10` lies in `[f_{\mathcal{N}}(\pi^+), f_{\mathcal{N}}(\pi^-)] = [7.5, 16.8]`.
-/
theorem appendixA_mem_netZeroZone :
    coalitionGeneration (Finset.univ : Finset (Fin 3)) appendixAGen ∈
      Set.Icc
        (coalitionThreshold (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
          appendixADMin appendixADMax appendixAF (1 / 2))
        (coalitionThreshold (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
          appendixADMin appendixADMax appendixAF (1 / 5)) := by
  rw [appendixA_coalitionGeneration, appendixA_coalitionThreshold_piPlus,
    appendixA_coalitionThreshold_piMinus]
  exact ⟨by norm_num, by norm_num⟩

private lemma sqrt_19_bounds : 4.35889 < Real.sqrt 19 ∧ Real.sqrt 19 < 4.35890 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.35889)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.35890)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Exact evaluation of `dnemPrice`: `\pi^*(g_{\mathcal{N}}) = \pi^z(10) = \sqrt{19} - 4`. -/
theorem appendixA_dnemPrice_eq :
    dnemPrice (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
      (coalitionGeneration (Finset.univ : Finset (Fin 3)) appendixAGen) =
      Real.sqrt 19 - 4 := by
  set p := dnemPrice (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
    (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
    (coalitionGeneration (Finset.univ : Finset (Fin 3)) appendixAGen)
  have hp_mem : p ∈ Set.Icc (1 / 5 : ℝ) (1 / 2) :=
    dnemPrice_mem_Icc _ _ (by norm_num) _ _ _ _
  have hbal : coalitionThreshold (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      appendixADMin appendixADMax appendixAF p =
      coalitionGeneration (Finset.univ : Finset (Fin 3)) appendixAGen :=
    coalitionThreshold_dnemPrice_of_mem_Icc (by norm_num)
      (fun i hi k hk ↦ (appendixA_isConcaveCommunity.device hi hk).continuousOn_invMarginal)
      appendixA_mem_netZeroZone
  rw [appendixA_coalitionThreshold_of_mem_Icc hp_mem, appendixA_coalitionGeneration] at hbal
  have hp_pos : 0 < p := by linarith [hp_mem.1]
  have hquad : (p + 4) ^ 2 = 19 := by
    have hmul : 3 + (2 - p) * p = 10 * p := by
      have h1 : (3 / p + (2 - p)) * p = 10 * p := congrArg (· * p) hbal
      rwa [add_mul, div_mul_cancel₀ 3 hp_pos.ne'] at h1
    linarith
  have hp4 : p + 4 = Real.sqrt 19 := by
    rw [← hquad, Real.sqrt_sq (by linarith)]
  linarith

/-- `\pi^*(g_{\mathcal{N}})` rounds to `\$0.36`/kWh within `0.002`. -/
theorem appendixA_dnemPrice_approx :
    |dnemPrice (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
      (coalitionGeneration (Finset.univ : Finset (Fin 3)) appendixAGen) - 0.36| < 0.002 := by
  rw [appendixA_dnemPrice_eq, abs_lt]
  exact ⟨by linarith [sqrt_19_bounds.1], by linarith [sqrt_19_bounds.2]⟩

private lemma three_div_sqrt19_sub_four : 3 / (Real.sqrt 19 - 4) = Real.sqrt 19 + 4 := by
  have hpos : 0 < Real.sqrt 19 - 4 := by linarith [sqrt_19_bounds.1]
  rw [div_eq_iff hpos.ne']
  calc
    (3 : ℝ) = 19 - 4 ^ 2 := by norm_num
    _ = Real.sqrt 19 ^ 2 - 4 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    _ = (Real.sqrt 19 + 4) * (Real.sqrt 19 - 4) := by ring

/-- Exact optimal member consumptions `d_0^* = d_1^* = (\sqrt{19} + 4) / 2` kW and
`d_2^* = 6 - \sqrt{19}` kW, rounding to `4.18` kW and `1.64` kW respectively. -/
theorem appendixA_dnemOptimalDemand_eq :
    let dStar := dnemOptimalDemand (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
      (coalitionGeneration (Finset.univ : Finset (Fin 3)) appendixAGen)
    dStar 0 0 = (Real.sqrt 19 + 4) / 2 ∧
    dStar 1 0 = (Real.sqrt 19 + 4) / 2 ∧
    dStar 2 0 = 6 - Real.sqrt 19 := by
  have hp_mem : Real.sqrt 19 - 4 ∈ Set.Icc (1 / 5 : ℝ) (1 / 2) :=
    ⟨by linarith [sqrt_19_bounds.1], by linarith [sqrt_19_bounds.2]⟩
  have h1 : (3 / 2 : ℝ) / (Real.sqrt 19 - 4) = (Real.sqrt 19 + 4) / 2 := by
    calc
      (3 / 2 : ℝ) / (Real.sqrt 19 - 4) = (3 / (Real.sqrt 19 - 4)) / 2 := by ring
      _ = (Real.sqrt 19 + 4) / 2 := by rw [three_div_sqrt19_sub_four]
  refine ⟨?_, ?_, ?_⟩
  · rw [dnemOptimalDemand_def, appendixA_dnemPrice_eq,
      appendixA_optimalDeviceDemand_of_mem_Icc hp_mem 0]
    simpa [appendixAF] using h1
  · rw [dnemOptimalDemand_def, appendixA_dnemPrice_eq,
      appendixA_optimalDeviceDemand_of_mem_Icc hp_mem 1]
    simpa [appendixAF] using h1
  · rw [dnemOptimalDemand_def, appendixA_dnemPrice_eq,
      appendixA_optimalDeviceDemand_of_mem_Icc hp_mem 2]
    simp only [appendixAF, Fin.val_two, Nat.lt_irrefl, ↓reduceIte]
    ring

/-- D-NEM optimal demands round to `4.18` kW for `i = 0, 1` and `1.64` kW for `i = 2`
(`AppendixExample.tex` line 10). -/
theorem appendixA_dnemOptimalDemand_approx :
    let dStar := dnemOptimalDemand (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
      (coalitionGeneration (Finset.univ : Finset (Fin 3)) appendixAGen)
    |dStar 0 0 - 4.18| < 0.001 ∧
    |dStar 1 0 - 4.18| < 0.001 ∧
    |dStar 2 0 - 1.64| < 0.002 := by
  intro dStar
  obtain ⟨hd0, hd1, hd2⟩ := appendixA_dnemOptimalDemand_eq
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [dStar]; rw [hd0, abs_lt]
    exact ⟨by linarith [sqrt_19_bounds.1], by linarith [sqrt_19_bounds.2]⟩
  · dsimp only [dStar]; rw [hd1, abs_lt]
    exact ⟨by linarith [sqrt_19_bounds.1], by linarith [sqrt_19_bounds.2]⟩
  · dsimp only [dStar]; rw [hd2, abs_lt]
    exact ⟨by linarith [sqrt_19_bounds.2], by linarith [sqrt_19_bounds.1]⟩

/-- Exact D-NEM member net consumptions and two-decimal rounding bounds
(`AppendixExample.tex` line 11): `z_0^* = z_1^* = (\sqrt{19} - 6) / 2 \approx -0.82` kW and
`z_2^* = 6 - \sqrt{19} \approx 1.64` kW. -/
theorem appendixA_dnemOptimalNetConsumption_eq_and_approx :
    let zStar := dnemOptimalNetConsumption (Finset.univ : Finset (Fin 3))
      (Finset.univ : Finset (Fin 1)) (1 / 2) (1 / 5)
      appendixADMin appendixADMax appendixAF appendixAGen
    zStar 0 = (Real.sqrt 19 - 6) / 2 ∧ |zStar 0 - (-0.82)| < 0.001 ∧
    zStar 1 = (Real.sqrt 19 - 6) / 2 ∧ |zStar 1 - (-0.82)| < 0.001 ∧
    zStar 2 = 6 - Real.sqrt 19 ∧ |zStar 2 - 1.64| < 0.002 := by
  intro zStar
  obtain ⟨hd0, hd1, hd2⟩ := appendixA_dnemOptimalDemand_eq
  have hc_eq : ∀ v : Fin 1 → ℝ,
      memberConsumption (Finset.univ : Finset (Fin 1)) v = v 0 := fun v ↦ by
    rw [memberConsumption_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hz0 : zStar 0 = (Real.sqrt 19 - 6) / 2 := by
    dsimp only [zStar]
    rw [dnemOptimalNetConsumption_def, memberNetConsumption_def, hc_eq, hd0,
      show appendixAGen 0 = 5 by rfl]
    ring
  have hz1 : zStar 1 = (Real.sqrt 19 - 6) / 2 := by
    dsimp only [zStar]
    rw [dnemOptimalNetConsumption_def, memberNetConsumption_def, hc_eq, hd1,
      show appendixAGen 1 = 5 by rfl]
    ring
  have hz2 : zStar 2 = 6 - Real.sqrt 19 := by
    dsimp only [zStar]
    rw [dnemOptimalNetConsumption_def, memberNetConsumption_def, hc_eq, hd2,
      show appendixAGen 2 = 0 by rfl, sub_zero]
  refine ⟨hz0, ?_, hz1, ?_, hz2, ?_⟩
  · rw [hz0, abs_lt]; exact ⟨by linarith [sqrt_19_bounds.1], by linarith [sqrt_19_bounds.2]⟩
  · rw [hz1, abs_lt]; exact ⟨by linarith [sqrt_19_bounds.1], by linarith [sqrt_19_bounds.2]⟩
  · rw [hz2, abs_lt]; exact ⟨by linarith [sqrt_19_bounds.2], by linarith [sqrt_19_bounds.1]⟩

/-- Aggregate net consumption of the 3-prosumer community under D-NEM is zero. -/
theorem appendixA_coalitionNetConsumption_eq_zero :
    coalitionNetConsumption (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      (dnemOptimalDemand (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
        (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
        (coalitionGeneration (Finset.univ : Finset (Fin 3)) appendixAGen))
      appendixAGen = 0 :=
  coalitionNetConsumption_dnemOptimalDemand_of_mem_Icc (by norm_num)
    (fun i hi k hk ↦ (appendixA_isConcaveCommunity.device hi hk).continuousOn_invMarginal)
    appendixA_mem_netZeroZone

/-- Exact D-NEM member net consumptions and payments satisfy strict reduction relative to
standalone NEM X: `P_0^{\chi^*} = P_1^{\chi^*} < 0 = P_0^{\mathrm{NEM}^*} = P_1^{\mathrm{NEM}^*}`
and `P_2^{\chi^*} < 3/4 = P_2^{\mathrm{NEM}^*}`. -/
theorem appendixA_dnemPayment_lt_standalonePayment :
    let S : Finset (Fin 3) := Finset.univ
    let K : Finset (Fin 1) := Finset.univ
    let gS := coalitionGeneration S appendixAGen
    let pay : Fin 3 → ℝ := fun i ↦
      dnemPayment S K (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF gS
        (dnemOptimalNetConsumption S K (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
          appendixAGen i)
    let standPay : Fin 3 → ℝ := fun i ↦
      nemPayment (1 / 2) (1 / 5)
        (memberNetConsumption K
          (standaloneOptimalDemand K (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
            (appendixAGen i) i)
          (appendixAGen i))
    pay 0 < standPay 0 ∧ standPay 0 = 0 ∧
    pay 1 < standPay 1 ∧ standPay 1 = 0 ∧
    pay 2 < standPay 2 ∧ standPay 2 = 3 / 4 := by
  intro S K gS pay standPay
  obtain ⟨hd0, hd1, hd2⟩ := appendixA_dnemOptimalDemand_eq
  have hp_pos : 0 < Real.sqrt 19 - 4 := by linarith [sqrt_19_bounds.1]
  have hc_eq : ∀ v : Fin 1 → ℝ,
      memberConsumption (Finset.univ : Finset (Fin 1)) v = v 0 := fun v ↦ by
    rw [memberConsumption_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hlog_stand : ∀ i : Fin 3, i.val < 2 → appendixAGen i = 5 → standPay i = 0 := by
    intro i hi hgi
    have hcont : ∀ k ∈ K, ContinuousOn (appendixAF i k) (Set.Icc (1 / 5) (1 / 2)) :=
      fun k hk ↦
        (appendixA_isConcaveCommunity.device (Finset.mem_univ i) hk).continuousOn_invMarginal
    have hcons_plus : memberConsumption K
        (priceResponsiveDemand appendixADMin appendixADMax appendixAF (1 / 2) i) = 3 := by
      dsimp only [K]
      rw [hc_eq, priceResponsiveDemand_def,
        appendixA_optimalDeviceDemand_of_mem_Icc ⟨by norm_num, by norm_num⟩ i]
      simp [appendixAF, hi]
    have hcons_minus : memberConsumption K
        (priceResponsiveDemand appendixADMin appendixADMax appendixAF (1 / 5) i) = 15 / 2 := by
      dsimp only [K]
      rw [hc_eq, priceResponsiveDemand_def,
        appendixA_optimalDeviceDemand_of_mem_Icc ⟨by norm_num, by norm_num⟩ i]
      simp [appendixAF, hi]; norm_num
    have hmem5 : coalitionGeneration ({i} : Finset (Fin 3)) appendixAGen ∈
        Set.Icc (coalitionThreshold ({i} : Finset (Fin 3)) K appendixADMin appendixADMax
          appendixAF (1 / 2))
          (coalitionThreshold ({i} : Finset (Fin 3)) K appendixADMin appendixADMax
            appendixAF (1 / 5)) := by
      rw [coalitionGeneration_singleton, hgi, coalitionThreshold_singleton,
        coalitionThreshold_singleton, hcons_plus, hcons_minus]
      exact ⟨by norm_num, by norm_num⟩
    have hnet := coalitionNetConsumption_dnemOptimalDemand_of_mem_Icc (S := ({i} : Finset (Fin 3)))
      (K := K) (by norm_num)
      (fun j hj k hk ↦ by rw [Finset.mem_singleton.mp hj]; exact hcont k hk) hmem5
    rw [coalitionNetConsumption_def, Finset.sum_singleton, coalitionGeneration_singleton, hgi,
      ← standaloneOptimalDemand_def] at hnet
    dsimp only [standPay]
    rw [hgi, hnet, nemPayment_zero]
  have hs0 : standPay 0 = 0 := hlog_stand 0 (by decide) rfl
  have hs1 : standPay 1 = 0 := hlog_stand 1 (by decide) rfl
  have hs2 : standPay 2 = 3 / 4 := by
    have hcons_plus2 : memberConsumption K
        (priceResponsiveDemand appendixADMin appendixADMax appendixAF (1 / 2) 2) = 3 / 2 := by
      dsimp only [K]
      rw [hc_eq, priceResponsiveDemand_def,
        appendixA_optimalDeviceDemand_of_mem_Icc ⟨by norm_num, by norm_num⟩ 2]
      simp [appendixAF]; norm_num
    have hlt : (0 : ℝ) < coalitionThreshold ({2} : Finset (Fin 3)) K appendixADMin appendixADMax
        appendixAF (1 / 2) := by
      rw [coalitionThreshold_singleton, hcons_plus2]
      norm_num
    dsimp only [standPay]
    rw [memberNetConsumption_def, show appendixAGen 2 = 0 by rfl, standaloneOptimalDemand_def,
      dnemOptimalDemand_eq_priceResponsiveDemand, dnemPrice_of_lt hlt, hcons_plus2, sub_zero,
      nemPayment_of_nonneg _ _ (by norm_num)]
    norm_num
  have hp0 : pay 0 < 0 := by
    dsimp only [pay, S, K]
    rw [dnemPayment_def, appendixA_dnemPrice_eq, dnemOptimalNetConsumption_def,
      memberNetConsumption_def, hc_eq, hd0, show appendixAGen 0 = 5 by rfl]
    exact mul_neg_of_pos_of_neg hp_pos (by linarith [sqrt_19_bounds.2])
  have hp1 : pay 1 < 0 := by
    dsimp only [pay, S, K]
    rw [dnemPayment_def, appendixA_dnemPrice_eq, dnemOptimalNetConsumption_def,
      memberNetConsumption_def, hc_eq, hd1, show appendixAGen 1 = 5 by rfl]
    exact mul_neg_of_pos_of_neg hp_pos (by linarith [sqrt_19_bounds.2])
  have hp2 : pay 2 < 3 / 4 := by
    dsimp only [pay, S, K]
    rw [dnemPayment_def, appendixA_dnemPrice_eq, dnemOptimalNetConsumption_def,
      memberNetConsumption_def, hc_eq, hd2, show appendixAGen 2 = 0 by rfl, sub_zero]
    have hmul : (Real.sqrt 19 - 4) * (6 - Real.sqrt 19) = 10 * Real.sqrt 19 - 43 := by
      calc
        (Real.sqrt 19 - 4) * (6 - Real.sqrt 19) = 10 * Real.sqrt 19 - Real.sqrt 19 ^ 2 - 24 := by
          ring
        _ = 10 * Real.sqrt 19 - 43 := by rw [Real.sq_sqrt (by norm_num)]; ring
    rw [hmul]
    linarith [sqrt_19_bounds.2]
  exact ⟨by linarith, hs0, by linarith, hs1, by linarith, hs2⟩

/-- Exact D-NEM member payments (`AppendixExample.tex` line 16) and rounding bound for member 2:
`P_0^{\chi^*} = P_1^{\chi^*} = 43/2 - 5\sqrt{19}` (`\approx -\$0.2945`) and
`P_2^{\chi^*} = 10\sqrt{19} - 43 \approx \$0.59`. -/
theorem appendixA_dnemPayment_eq_and_approx :
    let S : Finset (Fin 3) := Finset.univ
    let K : Finset (Fin 1) := Finset.univ
    let gS := coalitionGeneration S appendixAGen
    let pay : Fin 3 → ℝ := fun i ↦
      dnemPayment S K (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF gS
        (dnemOptimalNetConsumption S K (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
          appendixAGen i)
    pay 0 = 43 / 2 - 5 * Real.sqrt 19 ∧
    pay 1 = 43 / 2 - 5 * Real.sqrt 19 ∧
    pay 2 = 10 * Real.sqrt 19 - 43 ∧
    |pay 2 - 0.59| < 0.002 := by
  intro S K gS pay
  obtain ⟨hz0, _, hz1, _, hz2, _⟩ := appendixA_dnemOptimalNetConsumption_eq_and_approx
  have hp0 : pay 0 = 43 / 2 - 5 * Real.sqrt 19 := by
    dsimp only [pay, S, K, gS]
    rw [dnemPayment_def, appendixA_dnemPrice_eq, hz0]
    calc
      (Real.sqrt 19 - 4) * ((Real.sqrt 19 - 6) / 2)
        = (Real.sqrt 19 ^ 2 - 10 * Real.sqrt 19 + 24) / 2 := by ring
      _ = 43 / 2 - 5 * Real.sqrt 19 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hp1 : pay 1 = 43 / 2 - 5 * Real.sqrt 19 := by
    dsimp only [pay, S, K, gS]
    rw [dnemPayment_def, appendixA_dnemPrice_eq, hz1]
    calc
      (Real.sqrt 19 - 4) * ((Real.sqrt 19 - 6) / 2)
        = (Real.sqrt 19 ^ 2 - 10 * Real.sqrt 19 + 24) / 2 := by ring
      _ = 43 / 2 - 5 * Real.sqrt 19 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hp2 : pay 2 = 10 * Real.sqrt 19 - 43 := by
    dsimp only [pay, S, K, gS]
    rw [dnemPayment_def, appendixA_dnemPrice_eq, hz2]
    calc
      (Real.sqrt 19 - 4) * (6 - Real.sqrt 19)
        = 10 * Real.sqrt 19 - Real.sqrt 19 ^ 2 - 24 := by ring
      _ = 10 * Real.sqrt 19 - 43 := by rw [Real.sq_sqrt (by norm_num)]; ring
  refine ⟨hp0, hp1, hp2, ?_⟩
  rw [hp2, abs_lt]
  exact ⟨by linarith [sqrt_19_bounds.1], by linarith [sqrt_19_bounds.2]⟩

/-- Exact evaluation of standalone optimal surpluses: `S_0^{\mathrm{NEM}^*}(5) =
S_1^{\mathrm{NEM}^*}(5) = \frac{3}{2} \ln 5` and `S_2^{\mathrm{NEM}^*}(0) = 9 / 8`. -/
theorem appendixA_standaloneOptimalSurplus_eq :
    standaloneOptimalSurplus (Finset.univ : Finset (Fin 1)) (1 / 2) (1 / 5)
      appendixADMin appendixADMax appendixAU appendixAF (appendixAGen 0) 0 =
      (3 / 2) * Real.log 5 ∧
    standaloneOptimalSurplus (Finset.univ : Finset (Fin 1)) (1 / 2) (1 / 5)
      appendixADMin appendixADMax appendixAU appendixAF (appendixAGen 1) 1 =
      (3 / 2) * Real.log 5 ∧
    standaloneOptimalSurplus (Finset.univ : Finset (Fin 1)) (1 / 2) (1 / 5)
      appendixADMin appendixADMax appendixAU appendixAF (appendixAGen 2) 2 =
      9 / 8 := by
  have h_log : ∀ i : Fin 3, i.val < 2 → appendixAGen i = 5 →
      standaloneOptimalSurplus (Finset.univ : Finset (Fin 1)) (1 / 2) (1 / 5)
        appendixADMin appendixADMax appendixAU appendixAF (appendixAGen i) i =
        (3 / 2) * Real.log 5 := by
    intro i hi hgi
    have hcont : ∀ k ∈ (Finset.univ : Finset (Fin 1)),
        ContinuousOn (appendixAF i k) (Set.Icc (1 / 5) (1 / 2)) :=
      fun k hk ↦
        (appendixA_isConcaveCommunity.device (Finset.mem_univ i) hk).continuousOn_invMarginal
    have hanti : ∀ k ∈ (Finset.univ : Finset (Fin 1)),
        AntitoneOn (appendixAF i k) (Set.Icc (1 / 5) (1 / 2)) :=
      fun k hk ↦
        (appendixA_isConcaveCommunity.device (Finset.mem_univ i) hk).antitoneOn_invMarginal
    rw [standaloneOptimalSurplus_eq (by norm_num) hcont hanti, hgi]
    have hcons_plus : memberConsumption (Finset.univ : Finset (Fin 1))
        (priceResponsiveDemand appendixADMin appendixADMax appendixAF (1 / 2) i) = 3 := by
      rw [memberConsumption_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        priceResponsiveDemand_def,
        appendixA_optimalDeviceDemand_of_mem_Icc ⟨by norm_num, by norm_num⟩ i]
      simp [appendixAF, hi]
    have hcons_minus : memberConsumption (Finset.univ : Finset (Fin 1))
        (priceResponsiveDemand appendixADMin appendixADMax appendixAF (1 / 5) i) = 15 / 2 := by
      rw [memberConsumption_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        priceResponsiveDemand_def,
        appendixA_optimalDeviceDemand_of_mem_Icc ⟨by norm_num, by norm_num⟩ i]
      simp [appendixAF, hi]; norm_num
    rw [hcons_plus, hcons_minus]
    simp only [show ¬ (5 : ℝ) < 3 by norm_num, show (5 : ℝ) ≤ 15 / 2 by norm_num, ↓reduceIte]
    have hmem5 : (5 : ℝ) ∈ Set.Icc
        (optimalDeviceDemand (appendixADMin i 0) (appendixADMax i 0) (appendixAF i 0) (1 / 2))
        (optimalDeviceDemand (appendixADMin i 0) (appendixADMax i 0) (appendixAF i 0) (1 / 5)) := by
      have h3 := hcons_plus
      have h15 := hcons_minus
      rw [memberConsumption_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        priceResponsiveDemand_def] at h3 h15
      rw [h3, h15]
      exact ⟨by norm_num, by norm_num⟩
    have hbal := (standaloneOptimalDemand_singleton_of_mem_Icc (πPlus := 1 / 2) (πMinus := 1 / 5)
      (U := appendixAU) (by norm_num) (hcont 0 (Finset.mem_univ 0)) hmem5).2
    rw [Finset.univ_unique, Fin.default_eq_zero]
    rw [hbal]
    simp [appendixAU, hi]
  refine ⟨h_log 0 (by decide) rfl, h_log 1 (by decide) rfl, ?_⟩
  have hcont2 : ∀ k ∈ (Finset.univ : Finset (Fin 1)),
      ContinuousOn (appendixAF 2 k) (Set.Icc (1 / 5) (1 / 2)) :=
    fun k hk ↦ (appendixA_isConcaveCommunity.device (Finset.mem_univ 2) hk).continuousOn_invMarginal
  have hanti2 : ∀ k ∈ (Finset.univ : Finset (Fin 1)),
      AntitoneOn (appendixAF 2 k) (Set.Icc (1 / 5) (1 / 2)) :=
    fun k hk ↦ (appendixA_isConcaveCommunity.device (Finset.mem_univ 2) hk).antitoneOn_invMarginal
  rw [standaloneOptimalSurplus_eq (by norm_num) hcont2 hanti2]
  have hcons_plus2 : memberConsumption (Finset.univ : Finset (Fin 1))
      (priceResponsiveDemand appendixADMin appendixADMax appendixAF (1 / 2) 2) = 3 / 2 := by
    rw [memberConsumption_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      priceResponsiveDemand_def,
      appendixA_optimalDeviceDemand_of_mem_Icc ⟨by norm_num, by norm_num⟩ 2]
    simp [appendixAF]; norm_num
  have hg2 : appendixAGen 2 = 0 := rfl
  rw [hg2, hcons_plus2]
  simp only [show (0 : ℝ) < 3 / 2 by norm_num, ↓reduceIte]
  rw [memberUtility_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    priceResponsiveDemand_def,
    appendixA_optimalDeviceDemand_of_mem_Icc ⟨by norm_num, by norm_num⟩ 2]
  simp [appendixAU, appendixAF]
  norm_num

/-- Standalone NEM X optimal surpluses round to `\$2.41` for `i = 0, 1` and `\$1.13` (midpoint
`9/8 = 1.125`) for `i = 2` (`AppendixExample.tex` line 22). -/
theorem appendixA_standaloneOptimalSurplus_approx :
    |standaloneOptimalSurplus (Finset.univ : Finset (Fin 1)) (1 / 2) (1 / 5)
      appendixADMin appendixADMax appendixAU appendixAF (appendixAGen 0) 0 - 2.41| < 0.005 ∧
    |standaloneOptimalSurplus (Finset.univ : Finset (Fin 1)) (1 / 2) (1 / 5)
      appendixADMin appendixADMax appendixAU appendixAF (appendixAGen 1) 1 - 2.41| < 0.005 ∧
    |standaloneOptimalSurplus (Finset.univ : Finset (Fin 1)) (1 / 2) (1 / 5)
      appendixADMin appendixADMax appendixAU appendixAF (appendixAGen 2) 2 - 1.13| ≤ 0.005 := by
  obtain ⟨hs0, hs1, hs2⟩ := appendixA_standaloneOptimalSurplus_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hs0, abs_lt]
    exact ⟨by linarith [Real.log_five_gt_d9], by linarith [Real.log_five_lt_d9]⟩
  · rw [hs1, abs_lt]
    exact ⟨by linarith [Real.log_five_gt_d9], by linarith [Real.log_five_lt_d9]⟩
  · rw [hs2, abs_le]
    constructor <;> norm_num

/-- Exact D-NEM member surpluses and two-decimal approximation for `i = 0, 1`:
`S_0^{\chi^*} = S_1^{\chi^*} = \frac{3}{2} \ln((\sqrt{19} + 4)/2) - (43/2 - 5\sqrt{19}) \approx
\$2.44` (`< 0.002` error) and `S_2^{\chi^*} = 55/2 - 6\sqrt{19}`. -/
theorem appendixA_dnemMemberSurplus_eq_and_approx :
    let s : Fin 3 → ℝ :=
      dnemMemberSurplus (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
        (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAU appendixAF appendixAGen
    s 0 = (3 / 2) * Real.log ((Real.sqrt 19 + 4) / 2) - (43 / 2 - 5 * Real.sqrt 19) ∧
    |s 0 - 2.44| < 0.002 ∧
    s 1 = (3 / 2) * Real.log ((Real.sqrt 19 + 4) / 2) - (43 / 2 - 5 * Real.sqrt 19) ∧
    |s 1 - 2.44| < 0.002 ∧
    s 2 = 55 / 2 - 6 * Real.sqrt 19 := by
  intro s
  obtain ⟨hd0, hd1, hd2⟩ := appendixA_dnemOptimalDemand_eq
  obtain ⟨hp0, hp1, hp2, _⟩ := appendixA_dnemPayment_eq_and_approx
  dsimp only at hp0 hp1 hp2
  have hu_eq : ∀ (u : Fin 1 → ℝ → ℝ) (v : Fin 1 → ℝ),
      memberUtility (Finset.univ : Finset (Fin 1)) u v = u 0 (v 0) := fun u v ↦ by
    rw [memberUtility_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hs0 : s 0 = (3 / 2) * Real.log ((Real.sqrt 19 + 4) / 2) - (43 / 2 - 5 * Real.sqrt 19) := by
    dsimp only [s]
    rw [dnemMemberSurplus_def, memberSurplus_def, ← dnemOptimalNetConsumption_def, hp0, hu_eq, hd0]
    simp only [appendixAU, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte]
  have hs1 : s 1 = (3 / 2) * Real.log ((Real.sqrt 19 + 4) / 2) - (43 / 2 - 5 * Real.sqrt 19) := by
    dsimp only [s]
    rw [dnemMemberSurplus_def, memberSurplus_def, ← dnemOptimalNetConsumption_def, hp1, hu_eq, hd1]
    simp only [appendixAU, Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte]
  have hs2 : s 2 = 55 / 2 - 6 * Real.sqrt 19 := by
    dsimp only [s]
    rw [dnemMemberSurplus_def, memberSurplus_def, ← dnemOptimalNetConsumption_def, hp2, hu_eq, hd2]
    simp only [appendixAU, Fin.val_two, Nat.lt_irrefl, ↓reduceIte]
    calc
      2 * (6 - Real.sqrt 19) - 1 / 2 * (6 - Real.sqrt 19) ^ 2 - (10 * Real.sqrt 19 - 43)
        = 37 - 6 * Real.sqrt 19 - 1 / 2 * Real.sqrt 19 ^ 2 := by ring
      _ = 55 / 2 - 6 * Real.sqrt 19 := by rw [Real.sq_sqrt (by norm_num)]; ring
  let r : ℝ := (Real.sqrt 19 + 4) / 8
  have hr_lo : 1.04486125 < r := by dsimp only [r]; linarith [sqrt_19_bounds.1]
  have hr_hi : r < 1.0448625 := by dsimp only [r]; linarith [sqrt_19_bounds.2]
  have hr_pos : 0 < r := by linarith
  have hsplit : Real.log ((Real.sqrt 19 + 4) / 2) = 2 * Real.log 2 + Real.log r := by
    rw [show (Real.sqrt 19 + 4) / 2 = 4 * r by dsimp only [r]; ring,
      Real.log_mul (by norm_num) hr_pos.ne', Real.log_four_eq]
  have hlog_lo : 0.04293 < Real.log r := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr_pos
    have hinv : r⁻¹ < (1.04486125 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hr_lo
    linarith
  have hlog_hi : Real.log r < 0.0448625 :=
    lt_of_le_of_lt (Real.log_le_sub_one_of_pos hr_pos) (by linarith)
  have hbound : |(3 / 2) * Real.log ((Real.sqrt 19 + 4) / 2) - (43 / 2 - 5 * Real.sqrt 19) -
      2.44| < 0.002 := by
    rw [hsplit, abs_lt]
    exact ⟨by linarith [Real.log_two_gt_d9, sqrt_19_bounds.1],
      by linarith [Real.log_two_lt_d9, sqrt_19_bounds.2]⟩
  refine ⟨hs0, ?_, hs1, ?_, hs2⟩
  · rwa [hs0]
  · rwa [hs1]

/-- Case-1 exact-vs-rounded errata (`AppendixExample.tex` lines 16–17):
the paper prints `P_0^{\chi^*} = P_1^{\chi^*} = -\$0.30` and `S_2^{\chi^*} = \$1.34` from
substituting intermediate two-decimal rounded iterates (`\$0.36`, `-0.82`, `1.64`), whereas the
exact values are `43/2 - 5\sqrt{19} \approx -0.2945` (closer to `-\$0.29` than `-\$0.30`) and
`55/2 - 6\sqrt{19} \approx 1.3466` (closer to `\$1.35` than `\$1.34`). -/
theorem appendixA_exact_vs_rounded_errata :
    let pay : Fin 3 → ℝ := fun i ↦
      dnemPayment (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1)) (1 / 2) (1 / 5)
        appendixADMin appendixADMax appendixAF
        (coalitionGeneration (Finset.univ : Finset (Fin 3)) appendixAGen)
        (dnemOptimalNetConsumption Finset.univ Finset.univ (1 / 2) (1 / 5)
          appendixADMin appendixADMax appendixAF appendixAGen i)
    let s2 : ℝ := dnemMemberSurplus (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
      (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAU appendixAF appendixAGen 2
    (-0.295) < pay 0 ∧ pay 0 < -0.294 ∧
    0.005 < |pay 0 - (-0.30)| ∧ |pay 0 - (-0.29)| < 0.005 ∧
    -0.295 < pay 1 ∧ pay 1 < -0.294 ∧
    1.346 < s2 ∧ s2 < 1.3472 ∧
    0.006 < |s2 - 1.34| ∧ |s2 - 1.35| < 0.004 := by
  intro pay s2
  obtain ⟨hp0, hp1, _, _⟩ := appendixA_dnemPayment_eq_and_approx
  dsimp only at hp0 hp1
  obtain ⟨_, _, _, _, hs2⟩ := appendixA_dnemMemberSurplus_eq_and_approx
  have hp0_lo : -0.295 < pay 0 := by
    dsimp only [pay]; rw [hp0]; linarith [sqrt_19_bounds.2]
  have hp0_hi : pay 0 < -0.294 := by
    dsimp only [pay]; rw [hp0]; linarith [sqrt_19_bounds.1]
  have hp1_lo : -0.295 < pay 1 := by
    dsimp only [pay]; rw [hp1]; linarith [sqrt_19_bounds.2]
  have hp1_hi : pay 1 < -0.294 := by
    dsimp only [pay]; rw [hp1]; linarith [sqrt_19_bounds.1]
  have hs2_lo : 1.346 < s2 := by dsimp only [s2]; rw [hs2]; linarith [sqrt_19_bounds.2]
  have hs2_hi : s2 < 1.3472 := by dsimp only [s2]; rw [hs2]; linarith [sqrt_19_bounds.1]
  refine ⟨hp0_lo, hp0_hi, lt_of_lt_of_le (by linarith) (le_abs_self _),
    abs_lt.mpr ⟨by linarith, by linarith⟩, hp1_lo, hp1_hi, hs2_lo, hs2_hi,
    lt_of_lt_of_le (by linarith) (le_abs_self _), abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Every member `i \in \{0, 1, 2\}` achieves **strictly** higher surplus inside the D-NEM
community than as an active standalone NEM X customer. -/
theorem appendixA_standaloneOptimalSurplus_lt_dnemMemberSurplus (i : Fin 3) :
    standaloneOptimalSurplus (Finset.univ : Finset (Fin 1)) (1 / 2) (1 / 5)
      appendixADMin appendixADMax appendixAU appendixAF (appendixAGen i) i <
      dnemMemberSurplus (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
        (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAU appendixAF appendixAGen i := by
  obtain ⟨hs0, hs1, hs2⟩ := appendixA_standaloneOptimalSurplus_eq
  obtain ⟨hd0, hd1, hd2⟩ := appendixA_dnemOptimalDemand_eq
  have hc_eq : ∀ v : Fin 1 → ℝ,
      memberConsumption (Finset.univ : Finset (Fin 1)) v = v 0 := fun v ↦ by
    rw [memberConsumption_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hu_eq : ∀ (u : Fin 1 → ℝ → ℝ) (v : Fin 1 → ℝ),
      memberUtility (Finset.univ : Finset (Fin 1)) u v = u 0 (v 0) := fun u v ↦ by
    rw [memberUtility_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have h_log_lt : (3 / 2 : ℝ) * Real.log 5 <
      (3 / 2) * Real.log ((Real.sqrt 19 + 4) / 2) -
        (Real.sqrt 19 - 4) * ((Real.sqrt 19 + 4) / 2 - 5) := by
    set d1 := (Real.sqrt 19 + 4) / 2
    have hd1_pos : 0 < d1 := by dsimp only [d1]; linarith [sqrt_19_bounds.1]
    have hd1_ne : 5 / d1 ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hd1_pos.ne']; dsimp only [d1]; linarith [sqrt_19_bounds.2]
    have hlog := Real.log_lt_sub_one_of_pos (div_pos (by norm_num) hd1_pos) hd1_ne
    rw [Real.log_div (by norm_num) hd1_pos.ne'] at hlog
    have hmul : (3 / 2 : ℝ) * (Real.log 5 - Real.log d1) < (3 / 2) * (5 / d1 - 1) :=
      mul_lt_mul_of_pos_left hlog (by norm_num)
    have hprod : (Real.sqrt 19 - 4) * d1 = 3 / 2 := by
      dsimp only [d1]
      calc
        (Real.sqrt 19 - 4) * ((Real.sqrt 19 + 4) / 2) = (Real.sqrt 19 ^ 2 - 4 ^ 2) / 2 := by ring
        _ = 3 / 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hrew : (3 / 2 : ℝ) * (5 / d1 - 1) = -((Real.sqrt 19 - 4) * (d1 - 5)) := by
      rw [← hprod]; field_simp [hd1_pos.ne']; ring
    linarith
  fin_cases i <;> dsimp only
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
    rw [hs0, dnemMemberSurplus_def, memberSurplus_def, dnemPayment_def, appendixA_dnemPrice_eq,
      memberNetConsumption_def, hu_eq, hc_eq, hd0]
    simpa [appendixAU, appendixAGen] using h_log_lt
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]
    rw [hs1, dnemMemberSurplus_def, memberSurplus_def, dnemPayment_def, appendixA_dnemPrice_eq,
      memberNetConsumption_def, hu_eq, hc_eq, hd1]
    simpa [appendixAU, appendixAGen] using h_log_lt
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
    rw [hs2, dnemMemberSurplus_def, memberSurplus_def, dnemPayment_def, appendixA_dnemPrice_eq,
      memberNetConsumption_def, hu_eq, hc_eq, hd2]
    rw [show appendixAGen 2 = 0 by rfl, sub_zero]
    simp only [appendixAU, Fin.val_two, Nat.lt_irrefl, ↓reduceIte]
    have hrew : 2 * (6 - Real.sqrt 19) - 1 / 2 * (6 - Real.sqrt 19) ^ 2 -
        (Real.sqrt 19 - 4) * (6 - Real.sqrt 19) = 1 / 2 * (6 - Real.sqrt 19) ^ 2 := by ring
    rw [hrew]
    have hlt : (3 / 2 : ℝ) < 6 - Real.sqrt 19 := by linarith [sqrt_19_bounds.2]
    have hsq : (3 / 2 : ℝ) ^ 2 < (6 - Real.sqrt 19) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]; exact hlt)
    linarith

/-- Direct instantiation of deterministic Stackelberg equilibrium, cost-causation conformity,
welfare optimality, and group rationality across every sub-community `H \subseteq \mathcal{N}`. -/
theorem appendixA_equilibrium_and_group_rationality :
    let S : Finset (Fin 3) := Finset.univ
    let K : Finset (Fin 1) := Finset.univ
    let PStar : Fin 3 → ℝ → ℝ := fun _ ↦
      dnemPayment S K (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
        (coalitionGeneration S appendixAGen)
    let dStar : Fin 3 → Fin 1 → ℝ :=
      dnemOptimalDemand S K (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
        (coalitionGeneration S appendixAGen)
    IsStackelbergEquilibrium S K appendixADMin appendixADMax appendixAU (1 / 2) (1 / 5)
      PStar dStar appendixAGen ∧
    PStar ∈ costCausationSet S K appendixADMin appendixADMax appendixAU (1 / 2) (1 / 5)
      dStar appendixAGen ∧
    (∀ H : Finset (Fin 3),
      ∑ i ∈ H, dnemMemberSurplus H K (1 / 2) (1 / 5)
        appendixADMin appendixADMax appendixAU appendixAF appendixAGen i ≤
      ∑ i ∈ H, dnemMemberSurplus S K (1 / 2) (1 / 5)
        appendixADMin appendixADMax appendixAU appendixAF appendixAGen i) := by
  have h1 := thm_stackelberg_equilibrium_and_welfare_optimality appendixA_isConcaveCommunity
    appendixAGen
  exact ⟨h1.1, h1.2.1, fun H ↦ thm_group_rationality_dnem appendixA_isConcaveCommunity
    (Finset.subset_univ H) appendixAGen⟩

/-- Joint non-vacuity instantiation of the stochastic expected Stackelberg equilibrium and welfare
optimality theorem over a genuine two-point discrete probability measure `(Measure.dirac true +
Measure.dirac false) / 2` with sunny (`appendixAGen`) and overcast (`![2, 2, 0]`) renewable
realizations. -/
theorem appendixA_stochastic_equilibrium_witness :
    let μ : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)
    let S : Finset (Fin 3) := Finset.univ
    let K : Finset (Fin 1) := Finset.univ
    let g : Bool → Fin 3 → ℝ := fun ω ↦ if ω then appendixAGen else ![2, 2, 0]
    let PStar : Bool → Fin 3 → ℝ → ℝ := fun ω _ ↦
      dnemPayment S K (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
        (coalitionGeneration S (g ω))
    let dStar : Bool → Fin 3 → Fin 1 → ℝ := fun ω ↦
      dnemOptimalDemand S K (1 / 2) (1 / 5) appendixADMin appendixADMax appendixAF
        (coalitionGeneration S (g ω))
    IsExpectedStackelbergEquilibrium μ S K appendixADMin appendixADMax appendixAU (1 / 2) (1 / 5)
      PStar dStar g ∧
    (∀ ω, PStar ω ∈ costCausationSet S K appendixADMin appendixADMax appendixAU (1 / 2) (1 / 5)
      (dStar ω) (g ω)) ∧
    Integrable (fun ω ↦ centralizedWelfareObjective S K appendixAU (1 / 2) (1 / 5)
      (dStar ω) (g ω)) μ := by
  intro μ S K g PStar dStar
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have h := thm_expected_stackelberg_equilibrium_and_welfare_optimality μ
    appendixA_isConcaveCommunity (g := g) (fun _ _ ↦ Integrable.of_finite)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end AppendixACommunity

/-! ### Joint non-vacuity witness for two-stage BESS Generalized D-NEM -/

section BESSJointNonVacuity

/-- Joint non-vacuity witness for the $T = 2$ BESS Generalized D-NEM system: exhibits a genuine
3-prosumer quadratic/logarithmic community with `x_0 = 0`, capacity `E = 4`, charging efficiency
`\tau = 4/5`, discharging efficiency `\rho = 9/10`, salvage rate `\gamma = 3/10 \in [1/4, 9/20]`,
uniform virtual storage shares `1/3`, and stage-dependent renewable realizations
(`g_0 = (10, 10, 0)` charging `+2` to `x_1 = 8/5`, then `g_1 = (2, 2, 0)` discharging `-1` to
`x_2 = 22/45`), verifying all hypotheses and conclusions of `IsStorageShareSimplex`, SoC bounds
`[0, E]`, stagewise `IsCostCausationConforming`, and `expectedMultiIntervalWelfare` optimality. -/
theorem bess_twoStage_joint_nonvacuity :
    let S : Finset (Fin 3) := Finset.univ
    let K : Finset (Fin 1) := Finset.univ
    let πPlus : ℕ → ℝ := fun _ ↦ 1 / 2
    let πMinus : ℕ → ℝ := fun _ ↦ 1 / 5
    let dMin : ℕ → Fin 3 → Fin 1 → ℝ := fun _ ↦ appendixADMin
    let dMax : ℕ → Fin 3 → Fin 1 → ℝ := fun _ ↦ appendixADMax
    let U : ℕ → Fin 3 → Fin 1 → ℝ → ℝ := fun _ ↦ appendixAU
    let f : ℕ → Fin 3 → Fin 1 → ℝ → ℝ := fun _ ↦ appendixAF
    let γ : ℝ := 3 / 10
    let τ : ℝ := 4 / 5
    let ρ : ℝ := 9 / 10
    let bMin : ℝ := 1
    let bMax : ℝ := 2
    let E : ℝ := 4
    let x0 : ℝ := 0
    let ξ : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let μ : Measure PUnit := Measure.dirac PUnit.unit
    let g : PUnit → ℕ → Fin 3 → ℝ := fun _ t ↦
      if t = 0 then ![10, 10, 0] else ![2, 2, 0]
    let bStar : PUnit → ℕ → ℝ := fun ω t ↦
      myopicBESSOutput (coalitionThreshold S K (dMin t) (dMax t) (f t)) γ τ ρ bMin bMax
        (coalitionGeneration S (g ω t))
    let PStar : PUnit → ℕ → Fin 3 → ℝ → ℝ := fun ω t _ ↦
      genDnemPayment S K (πPlus t) (πMinus t) γ τ ρ bMin bMax (dMin t) (dMax t) (f t)
        (coalitionGeneration S (g ω t))
    let dStar : PUnit → ℕ → Fin 3 → Fin 1 → ℝ := fun ω t ↦
      genDnemOptimalDemand S K (πPlus t) (πMinus t) γ τ ρ bMin bMax (dMin t) (dMax t) (f t)
        (coalitionGeneration S (g ω t))
    IsStorageShareSimplex S ξ ∧
    (∀ ω, ∀ t ≤ 2, bessSoCTrajectory τ ρ x0 (bStar ω) t ∈ Set.Icc 0 E) ∧
    (∀ ω, ∀ t < 2, bStar ω t ∈ Set.Icc (-bMin) bMax) ∧
    (∀ ω, ∀ t < 2, IsCostCausationConforming S K (dMin t) (dMax t) (U t) (πPlus t) (πMinus t)
      (PStar ω t) (dStar ω t)
      (fun i ↦ effectiveMemberGeneration (g ω t i) (ξ i) (bStar ω t))) ∧
    ∀ (P : PUnit → ℕ → Fin 3 → ℝ → ℝ) (d : PUnit → ℕ → Fin 3 → Fin 1 → ℝ)
      (bN : PUnit → ℕ → ℝ),
      (∀ ω, ∀ t ≤ 2, bessSoCTrajectory τ ρ x0 (bN ω) t ∈ Set.Icc 0 E) →
      (∀ ω, ∀ t < 2, IsFeasibleProfile S K (dMin t) (dMax t) (d ω t)) →
      (∀ ω, ∀ t < 2, bN ω t ∈ Set.Icc (-bMin) bMax) →
      (∀ ω, ∀ t < 2, IsProfitNeutral S (πPlus t) (πMinus t) (P ω t)
        (fun i ↦ memberNetConsumptionWithBESS K (d ω t i) (ξ i * bN ω t) (g ω t i))) →
      expectedMultiIntervalWelfare μ 2 S K U P γ τ ρ d (fun ω t i ↦ ξ i * bN ω t) g ≤
        expectedMultiIntervalWelfare μ 2 S K U PStar γ τ ρ dStar
          (fun ω t i ↦ ξ i * bStar ω t) g := by
  intro S K πPlus πMinus dMin dMax U f γ τ ρ bMin bMax E x0 ξ μ g bStar PStar dStar
  have hξ : IsStorageShareSimplex S ξ := by
    have h : IsStorageShareSimplex S (fun _ ↦ (1 : ℝ) / S.card) :=
      isStorageShareSimplex_uniform Finset.univ_nonempty
    have hcard : (fun _ : Fin 3 ↦ (1 : ℝ) / S.card) = ξ := by
      ext _
      simp only [S, ξ, Finset.card_univ, Fintype.card_fin]
      norm_num
    rwa [hcard] at h
  have hreg : ∀ t < 2, IsConcaveCommunity S K (πMinus t) (πPlus t) (dMin t) (dMax t)
      (U t) appendixAL (f t) := fun _ _ ↦ appendixA_isConcaveCommunity
  have hγ : ∀ t < 2, γ ∈ Set.Icc (πMinus t / τ) (ρ * πPlus t) :=
    fun _ _ ↦ ⟨by norm_num [γ, πMinus, τ], by norm_num [γ, ρ, πPlus]⟩
  have hgen0 : ∀ ω, coalitionGeneration S (g ω 0) = 20 := fun ω ↦ by
    rw [coalitionGeneration_def, Fin.sum_univ_three]
    norm_num [g]
  have hgen1 : ∀ ω, coalitionGeneration S (g ω 1) = 4 := fun ω ↦ by
    rw [coalitionGeneration_def, Fin.sum_univ_three]
    norm_num [g]
  have hσp : genThresholdSigmaPlus
      (coalitionThreshold S K appendixADMin appendixADMax appendixAF) γ ρ bMin = 29 / 3 := by
    rw [genThresholdSigmaPlus_def,
      appendixA_coalitionThreshold_of_mem_Icc ⟨by norm_num [γ, ρ], by norm_num [γ, ρ]⟩]
    norm_num [γ, ρ, bMin]
  have hσpz : genThresholdSigmaPlusZ
      (coalitionThreshold S K appendixADMin appendixADMax appendixAF) γ ρ = 32 / 3 := by
    rw [genThresholdSigmaPlusZ_def,
      appendixA_coalitionThreshold_of_mem_Icc ⟨by norm_num [γ, ρ], by norm_num [γ, ρ]⟩]
    norm_num [γ, ρ]
  have hσmz : genThresholdSigmaMinusZ
      (coalitionThreshold S K appendixADMin appendixADMax appendixAF) γ τ = 713 / 50 := by
    rw [genThresholdSigmaMinusZ_def,
      appendixA_coalitionThreshold_of_mem_Icc ⟨by norm_num [γ, τ], by norm_num [γ, τ]⟩]
    norm_num [γ, τ]
  have hσm : genThresholdSigmaMinus
      (coalitionThreshold S K appendixADMin appendixADMax appendixAF) γ τ bMax = 813 / 50 := by
    rw [genThresholdSigmaMinus_def,
      appendixA_coalitionThreshold_of_mem_Icc ⟨by norm_num [γ, τ], by norm_num [γ, τ]⟩]
    norm_num [γ, τ, bMax]
  have hbStar0 : ∀ ω, bStar ω 0 = 2 := fun ω ↦ by
    exact myopicBESSOutput_of_ge_sigmaMinus _ γ τ ρ bMin bMax (by norm_num) (by norm_num)
      (by rw [hσpz, hσmz]; norm_num)
      (by dsimp only [dMin, dMax, f]; rw [hgen0 ω, hσm]; norm_num)
  have hbStar1 : ∀ ω, bStar ω 1 = -1 := fun ω ↦ by
    exact myopicBESSOutput_of_le_sigmaPlus _ γ τ ρ bMin bMax
      (by dsimp only [dMin, dMax, f]; rw [hgen1 ω, hσp]; norm_num)
  have hsoc : ∀ ω, ∀ t ≤ 2, bessSoCTrajectory τ ρ x0 (bStar ω) t ∈ Set.Icc 0 E := by
    intro ω t ht
    interval_cases t
    · rw [bessSoCTrajectory_zero]
      exact ⟨le_rfl, by norm_num [x0, E]⟩
    · simp only [bessSoCTrajectory_succ, bessSoCTrajectory_zero, hbStar0 ω]
      rw [bessNextSoC_of_nonneg _ _ _ (by norm_num)]
      exact ⟨by norm_num [x0, τ], by norm_num [x0, τ, E]⟩
    · simp only [bessSoCTrajectory_succ, bessSoCTrajectory_zero, hbStar0 ω, hbStar1 ω]
      rw [bessNextSoC_of_nonpos _ _ _ (by norm_num), bessNextSoC_of_nonneg _ _ _ (by norm_num)]
      exact ⟨by norm_num [x0, τ, ρ], by norm_num [x0, τ, ρ, E]⟩
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hcons := expectedMultiIntervalWelfare_le_constrainedGenDnem_of_soc_mem_Icc μ 2 hreg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ
    (by norm_num) (by norm_num) hξ (fun _ _ _ _ ↦ Integrable.of_finite) hsoc
  refine ⟨hξ, hcons.1, hcons.2.1, hcons.2.2.1, fun P d bN hsP hd hbN hpn ↦ ?_⟩
  exact hcons.2.2.2.2 P d bN hsP hd hbN hpn (fun _ _ _ _ ↦ Integrable.of_finite)

end BESSJointNonVacuity

end Papers.arxiv_2306_13677

end
