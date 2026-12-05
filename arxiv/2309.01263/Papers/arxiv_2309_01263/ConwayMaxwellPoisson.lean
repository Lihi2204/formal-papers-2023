module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Polaczyk, "P-log-Sobolev
   inequalities on N", arXiv:2309.01263, https://arxiv.org/abs/2309.01263, DOI:
   https://doi.org/10.1214/25-ejp1307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01263.Sufficiency

import PaperLib.Probability.Concentration.DiscreteHardy.Miclo
import PaperLib.Probability.Concentration.DiscreteHardy.Tails
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conway–Maxwell–Poisson Counterexample and Negative Answer to Mossel–Oleszkiewicz–Sen

This module formalizes Section 5, Theorem 2.2 (`C:main`), and the negative resolution of
Problem 1.6 (`Pr:MOS`) of Polaczyk's paper on birth–death `p`-log-Sobolev inequalities on `ℕ`.
Using the Conway–Maxwell–Poisson distribution `\mu_\nu(\{k\}) = Z_\nu^{-1} (k!)^{-\nu}` with
parameter `\nu \in (0, 1)`, we prove:

1. **Normalization, full support, and Poincaré inequality**: for every `\nu > 0`, the series
   `Z_\nu = \sum_{k=0}^\infty (k!)^{-\nu}` converges with `Z_\nu \ge 2`, defining a fully
   supported probability measure `\mu_\nu` on `ℕ` with finite Muckenhoupt–Miclo constant
   `C_{\mu_\nu} \le Z_\nu^2` and birth–death Poincaré constant `8 Z_\nu^2`.
2. **Factorial and tail-ratio bounds**: `\mu_\nu(\{n\}) \le \mu_\nu[n, \infty) \le Z_\nu
   \mu_\nu(\{n\})`, `n^\nu / Z_\nu \le \mu_\nu[n - 1, \infty) / \mu_\nu[n, \infty) \le Z_\nu
   n^\nu`, and the Stirling asymptotic `\log(2 / \mu_\nu[n, \infty)) / (n \log n) \to \nu`.
3. **Subcritical `q`-log-Sobolev validity (`0 < q < \nu \le 1`)**: `[H_q(\mu_\nu[n - 1, \infty) /
   \mu_\nu[n, \infty))]^{-1} \le C' / n^{\nu / q}`, yielding `\hat{C}(\mu_\nu, q) < \infty` and
   hence `SatisfiesBirthDeathPLogSobolev \mu_\nu q C` for some `C > 0`.
4. **Critical `\nu`-log-Sobolev failure (`\nu \in (0, 1)`)**: `[H_\nu(\mu_\nu[n - 1, \infty) /
   \mu_\nu[n, \infty))]^{-1} \ge C'' / n`, causing `\beta_n \to \infty` along `\tau_n = n` and
   hence `\forall C, \neg SatisfiesBirthDeathPLogSobolev \mu_\nu \nu C`.
5. **Main separation theorem and negative answer to Mossel–Oleszkiewicz–Sen**: for every
   `p \in (0, 1)`, there exists a fully supported probability measure `\mu` on `ℕ` violating
   `p`-LS(`C`) for all `C` while satisfying `q`-LS for every `q \in (0, p)`; consequently, no
   subset `I \subseteq (0, 1]` with nonempty interior admits uniform equivalence of `p`-LS
   inequalities.

## Main declarations

* `Papers.arxiv_2309_01263.cmpWeight`, `Papers.arxiv_2309_01263.cmpNormConst`,
  `Papers.arxiv_2309_01263.conwayMaxwellPoissonMeasure`: unnormalized weights `(k!)^{-\nu}`,
  normalizing constant `Z_\nu`, and Conway–Maxwell–Poisson probability measure `\mu_\nu` on `ℕ`.
* `Papers.arxiv_2309_01263.isProbabilityMeasure_conwayMaxwellPoissonMeasure`,
  `Papers.arxiv_2309_01263.conwayMaxwellPoissonMeasure_singleton_ne_zero`,
  `Papers.arxiv_2309_01263.muckenhouptMicloConst_conwayMaxwellPoissonMeasure_le`,
  `Papers.arxiv_2309_01263.satisfiesBirthDeathPoincare_conwayMaxwellPoissonMeasure`: probability,
  full-support, Muckenhoupt–Miclo, and Poincaré bounds for `\mu_\nu`.
* `Papers.arxiv_2309_01263.cmp_tail_ratio_bounds`,
  `Papers.arxiv_2309_01263.tendsto_log_two_div_cmp_Ici_div_mul_log`: successive tail-ratio bounds
  and Stirling logarithmic tail asymptotic.
* `Papers.arxiv_2309_01263.exists_satisfiesBirthDeathPLogSobolev_conwayMaxwellPoissonMeasure`,
  `Papers.arxiv_2309_01263.not_satisfiesBirthDeathPLogSobolev_conwayMaxwellPoissonMeasure`:
  validity of `q`-LS for `0 < q < \nu \le 1` and failure of `\nu`-LS for `\nu \in (0, 1)`.
* `Papers.arxiv_2309_01263.exists_measure_not_satisfiesBirthDeathPLogSobolev_and_forall_lt`:
  main counterexample theorem.
* `Papers.arxiv_2309_01263.MosselOleszkiewiczSenProblem`,
  `Papers.arxiv_2309_01263.not_mosselOleszkiewiczSenProblem`: formalization and negative
  resolution of the Mossel–Oleszkiewicz–Sen interval problem.

## Source correspondence

- `p-logSobolev.tex`:
  `\label{Pr:MOS}` (lines 249–251), `\label{C:main}` (lines 320–323), `\label{eq:CMP_Hp2}`
  (Section 5,
  lines 1998–2166).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real Set Filter intervalIntegral
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_01263

/-! ### Conway–Maxwell–Poisson distribution and tail estimates -/

section ConwayMaxwellPoissonMeasure

/-- Unnormalized Conway–Maxwell–Poisson weight `(k!)^{-\nu}` at `k : ℕ` with parameter `\nu`. -/
def cmpWeight (ν : ℝ) (k : ℕ) : ℝ :=
  ((k.factorial : ℝ)) ^ (-ν)

/-- Explicit defining formula for `Papers.arxiv_2309_01263.cmpWeight`. -/
theorem cmpWeight_def (ν : ℝ) (k : ℕ) : cmpWeight ν k = ((k.factorial : ℝ)) ^ (-ν) := by rfl

/-- Normalizing constant `Z_\nu = \sum_{k=0}^\infty (k!)^{-\nu}` of the Conway–Maxwell–Poisson
distribution on `ℕ`. -/
def cmpNormConst (ν : ℝ) : ℝ :=
  ∑' k : ℕ, cmpWeight ν k

/-- Explicit defining formula for `Papers.arxiv_2309_01263.cmpNormConst`. -/
theorem cmpNormConst_def (ν : ℝ) : cmpNormConst ν = ∑' k : ℕ, cmpWeight ν k := by rfl

/-- Conway–Maxwell–Poisson probability measure `\mu_\nu(\{k\}) = Z_\nu^{-1} (k!)^{-\nu}` on
`ℕ`. -/
def conwayMaxwellPoissonMeasure (ν : ℝ) : Measure ℕ :=
  (ENNReal.ofReal (cmpNormConst ν))⁻¹ •
    Measure.count.withDensity (fun k ↦ ENNReal.ofReal (cmpWeight ν k))

/-- Explicit defining formula for `Papers.arxiv_2309_01263.conwayMaxwellPoissonMeasure`. -/
theorem conwayMaxwellPoissonMeasure_def (ν : ℝ) :
    conwayMaxwellPoissonMeasure ν =
      (ENNReal.ofReal (cmpNormConst ν))⁻¹ •
        Measure.count.withDensity (fun k ↦ ENNReal.ofReal (cmpWeight ν k)) := by rfl

private lemma cmpWeight_pos (ν : ℝ) (k : ℕ) : 0 < cmpWeight ν k :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (-ν)

private lemma cmpWeight_nonneg (ν : ℝ) (k : ℕ) : 0 ≤ cmpWeight ν k := (cmpWeight_pos ν k).le

private lemma cmpWeight_zero (ν : ℝ) : cmpWeight ν 0 = 1 := by simp [cmpWeight_def]

private lemma cmpWeight_one (ν : ℝ) : cmpWeight ν 1 = 1 := by simp [cmpWeight_def]

private lemma pow_le_factorial_add (M j : ℕ) : M ^ j ≤ (M + j).factorial := by
  induction j with
  | zero => exact Nat.factorial_pos M
  | succ j ih =>
    rw [pow_succ, Nat.add_succ, Nat.factorial_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) ih

/-- Summability of the Conway–Maxwell–Poisson weights `(k!)^{-\nu}` for every `\nu > 0`. -/
theorem summable_cmpWeight {ν : ℝ} (hν : 0 < ν) : Summable (cmpWeight ν) := by
  let M : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (1 / ν)))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h2_le : (2 : ℝ) ≤ (M : ℝ) ^ ν := by
    have hceil : (2 : ℝ) ^ (1 / ν) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ν)) ^ ν := by
          rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hν.ne', Real.rpow_one]
      _ ≤ (M : ℝ) ^ ν := Real.rpow_le_rpow (by positivity) hceil hν.le
  have hM_inv : ((M : ℝ) ^ (-ν)) ≤ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hM_pos.le, one_div]
    exact inv_anti₀ zero_lt_two h2_le
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun j ↦ cmpWeight_nonneg ν (j + M)) (fun j ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  have hfact : ((M ^ j : ℕ) : ℝ) ≤ (((j + M).factorial : ℕ) : ℝ) := by
    exact_mod_cast (by rw [add_comm]; exact pow_le_factorial_add M j)
  calc cmpWeight ν (j + M)
      = (((j + M).factorial : ℝ)) ^ (-ν) := rfl
    _ ≤ ((M ^ j : ℕ) : ℝ) ^ (-ν) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hfact (by linarith)
    _ = (((M : ℝ) ^ (-ν)) ^ j) := by
        push_cast
        rw [← Real.rpow_natCast (M : ℝ) j, ← Real.rpow_mul hM_pos.le,
          ← Real.rpow_natCast ((M : ℝ) ^ (-ν)) j, ← Real.rpow_mul hM_pos.le, mul_comm (j : ℝ)]
    _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (Real.rpow_nonneg hM_pos.le _) hM_inv j

/-- For `\nu > 0`, the normalizing constant satisfies `2 \le Z_\nu`. -/
theorem two_le_cmpNormConst {ν : ℝ} (hν : 0 < ν) : 2 ≤ cmpNormConst ν := by
  have hsum := (summable_cmpWeight hν).sum_le_tsum (Finset.range 2)
    (fun k _ ↦ cmpWeight_nonneg ν k)
  rw [Finset.sum_range_succ, Finset.sum_range_one, cmpWeight_zero, cmpWeight_one,
    ← cmpNormConst_def] at hsum
  linarith

/-- For `\nu > 0`, `1 < Z_\nu`. -/
theorem one_lt_cmpNormConst {ν : ℝ} (hν : 0 < ν) : 1 < cmpNormConst ν := by
  linarith [two_le_cmpNormConst hν]

/-- For `\nu > 0`, `0 < Z_\nu`. -/
theorem cmpNormConst_pos {ν : ℝ} (hν : 0 < ν) : 0 < cmpNormConst ν :=
  zero_lt_one.trans (one_lt_cmpNormConst hν)

/-- Real singleton mass `(conwayMaxwellPoissonMeasure ν).real {k} = cmpWeight ν k / Z_\nu`. -/
theorem conwayMaxwellPoissonMeasure_singleton_real {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (conwayMaxwellPoissonMeasure ν).real {k} = cmpWeight ν k / cmpNormConst ν := by
  rw [measureReal_def, conwayMaxwellPoissonMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ (MeasurableSet.singleton k),
    lintegral_singleton (fun a ↦ ENNReal.ofReal (cmpWeight ν a)) k,
    Measure.count_singleton', mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (cmpNormConst_pos hν).le,
    ENNReal.toReal_ofReal (cmpWeight_nonneg ν k), inv_mul_eq_div]
  exact MeasurableSet.singleton k

/-- Full support of `conwayMaxwellPoissonMeasure ν` for every `\nu > 0`. -/
theorem conwayMaxwellPoissonMeasure_singleton_ne_zero {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    conwayMaxwellPoissonMeasure ν {k} ≠ 0 := by
  have hpos : 0 < (conwayMaxwellPoissonMeasure ν).real {k} := by
    rw [conwayMaxwellPoissonMeasure_singleton_real hν k]
    exact div_pos (cmpWeight_pos ν k) (cmpNormConst_pos hν)
  rw [measureReal_def] at hpos
  exact (ENNReal.toReal_ne_zero.mp hpos.ne').1

/-- For every `\nu > 0`, `conwayMaxwellPoissonMeasure ν` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_conwayMaxwellPoissonMeasure {ν : ℝ} (hν : 0 < ν) :
    IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) := by
  refine ⟨?_⟩
  rw [conwayMaxwellPoissonMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg (cmpWeight_nonneg ν) (summable_cmpWeight hν)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (cmpNormConst_pos hν)).ne'
    ENNReal.ofReal_ne_top

/-- Factorial divisibility lower bound `a! (b - a)! \le b!` for `a \le b`. -/
theorem factorial_mul_factorial_le_factorial {a b : ℕ} (hab : a ≤ b) :
    (a.factorial : ℝ) * ((b - a).factorial : ℝ) ≤ (b.factorial : ℝ) := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos b)
    (Nat.factorial_mul_factorial_dvd_factorial hab)

private lemma cmpWeight_add_le {ν : ℝ} (hν : 0 < ν) (n j : ℕ) :
    cmpWeight ν (n + j) ≤ cmpWeight ν n * cmpWeight ν j := by
  have hfact : (n.factorial : ℝ) * (j.factorial : ℝ) ≤ ((n + j).factorial : ℝ) := by
    have h := factorial_mul_factorial_le_factorial (Nat.le_add_right n j)
    rwa [Nat.add_sub_cancel_left] at h
  dsimp only [cmpWeight]
  calc (((n + j).factorial : ℝ)) ^ (-ν)
      ≤ ((n.factorial : ℝ) * (j.factorial : ℝ)) ^ (-ν) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hfact (by linarith)
    _ = ((n.factorial : ℝ)) ^ (-ν) * ((j.factorial : ℝ)) ^ (-ν) :=
        Real.mul_rpow (by positivity) (by positivity)

/-- Lower tail bound `\mu_\nu(\{n\}) \le \mu_\nu[n, \infty)` for `\nu > 0`. -/
theorem cmp_singleton_le_Ici {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    (conwayMaxwellPoissonMeasure ν).real {n} ≤
      (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) := by
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν
  exact measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))

/-- Upper tail bound `\mu_\nu[n, \infty) \le Z_\nu \mu_\nu(\{n\})` for `\nu > 0`. -/
theorem cmp_Ici_le_normConst_mul_singleton {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) ≤
      cmpNormConst ν * (conwayMaxwellPoissonMeasure ν).real {n} := by
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν
  have hZ_pos : 0 < cmpNormConst ν := cmpNormConst_pos hν
  have hsumm_real : Summable (fun k : ℕ ↦ (conwayMaxwellPoissonMeasure ν).real {k}) :=
    ((summable_cmpWeight hν).div_const (cmpNormConst ν)).congr
      (fun k ↦ (conwayMaxwellPoissonMeasure_singleton_real hν k).symm)
  have hIci_eq : (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) =
      ∑' k : ℕ, (Set.Ici n).indicator
        (fun m ↦ (conwayMaxwellPoissonMeasure ν).real {m}) k := by
    rw [measureReal_def, conwayMaxwellPoissonMeasure_def, smul_apply, smul_eq_mul,
      withDensity_apply _ measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
      lintegral_count, ← ENNReal.tsum_mul_left]
    have hterm : ∀ k : ℕ,
        (ENNReal.ofReal (cmpNormConst ν))⁻¹ *
          (Set.Ici n).indicator (fun m ↦ ENNReal.ofReal (cmpWeight ν m)) k =
        ENNReal.ofReal ((Set.Ici n).indicator
          (fun m ↦ (conwayMaxwellPoissonMeasure ν).real {m}) k) := by
      intro k
      by_cases hk : k ∈ Set.Ici n
      · simp only [hk, Set.indicator_of_mem, conwayMaxwellPoissonMeasure_singleton_real hν k]
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
          ENNReal.ofReal_inv_of_pos hZ_pos]
      · simp [hk]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) k)
      (hsumm_real.indicator (Set.Ici n)),
      ENNReal.toReal_ofReal
        (tsum_nonneg fun k ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) k),
      ← conwayMaxwellPoissonMeasure_def]
  rw [hIci_eq]
  have hshift :
      (∑' k : ℕ, (Set.Ici n).indicator
        (fun m ↦ (conwayMaxwellPoissonMeasure ν).real {m}) k) =
      ∑' j : ℕ, (conwayMaxwellPoissonMeasure ν).real {n + j} := by
    have h1 :
        (∑' k : ℕ, (Set.Ici n).indicator
          (fun m ↦ (conwayMaxwellPoissonMeasure ν).real {m}) k) =
        ∑' j : ℕ, (Set.Ici n).indicator
          (fun m ↦ (conwayMaxwellPoissonMeasure ν).real {m}) (j + n) := by
      refine (tsum_eq_tsum_of_hasSum_iff_hasSum fun {x} ↦ ?_).symm
      rw [hasSum_nat_add_iff n]
      have hzero : ∀ i ∈ Finset.range n,
          (Set.Ici n).indicator (fun m ↦ (conwayMaxwellPoissonMeasure ν).real {m}) i = 0 := by
        intro i hi
        rw [Set.indicator_of_notMem (by simp; have := Finset.mem_range.mp hi; omega)]
      simp [Finset.sum_eq_zero hzero]
    rw [h1]
    refine tsum_congr fun j ↦ ?_
    rw [Set.indicator_of_mem (by simp), add_comm j n]
  rw [hshift]
  have hsum_cmp : Summable (fun j : ℕ ↦ (conwayMaxwellPoissonMeasure ν).real {n + j}) :=
    ((summable_nat_add_iff n).mpr hsumm_real).congr fun j ↦ by rw [add_comm]
  have hsum_dom : Summable (fun j : ℕ ↦ cmpWeight ν j *
      (conwayMaxwellPoissonMeasure ν).real {n}) :=
    (summable_cmpWeight hν).mul_right _
  calc ∑' j : ℕ, (conwayMaxwellPoissonMeasure ν).real {n + j}
      ≤ ∑' j : ℕ, cmpWeight ν j * (conwayMaxwellPoissonMeasure ν).real {n} := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_cmp hsum_dom
        rw [conwayMaxwellPoissonMeasure_singleton_real hν (n + j),
          conwayMaxwellPoissonMeasure_singleton_real hν n, mul_div_assoc',
          mul_comm (cmpWeight ν j)]
        exact div_le_div_of_nonneg_right (cmpWeight_add_le hν n j) hZ_pos.le
    _ = cmpNormConst ν * (conwayMaxwellPoissonMeasure ν).real {n} := by
        rw [tsum_mul_right, cmpNormConst_def]

/-- Muckenhoupt–Miclo constant bound `C_{\mu_\nu} \le Z_\nu^2 < \infty` for `\nu > 0`. -/
theorem muckenhouptMicloConst_conwayMaxwellPoissonMeasure_le {ν : ℝ} (hν : 0 < ν) :
    muckenhouptMicloConst (conwayMaxwellPoissonMeasure ν) ≤
      ENNReal.ofReal ((cmpNormConst ν) ^ 2) := by
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν
  rw [muckenhouptMicloConst_def, iSup_le_iff]
  rintro ⟨n, hn⟩
  have hZ_pos : 0 < cmpNormConst ν := cmpNormConst_pos hν
  have hμn_pos : 0 < (conwayMaxwellPoissonMeasure ν).real {n} :=
    measureReal_singleton_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν) n
  have hfin : (conwayMaxwellPoissonMeasure ν (Set.Ici n) *
      ∑ k ∈ Finset.range n, (conwayMaxwellPoissonMeasure ν {k})⁻¹).toReal ≤
      (cmpNormConst ν) ^ 2 := by
    rw [ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_sum
      (fun k _ ↦ ENNReal.inv_ne_top.mpr (conwayMaxwellPoissonMeasure_singleton_ne_zero hν k))]
    simp_rw [ENNReal.toReal_inv, ← measureReal_def]
    have hstep1 :
        (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) *
            ∑ k ∈ Finset.range n, ((conwayMaxwellPoissonMeasure ν).real {k})⁻¹ ≤
          (cmpNormConst ν * (conwayMaxwellPoissonMeasure ν).real {n}) *
            ∑ k ∈ Finset.range n, ((conwayMaxwellPoissonMeasure ν).real {k})⁻¹ :=
      mul_le_mul_of_nonneg_right (cmp_Ici_le_normConst_mul_singleton hν n)
        (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr measureReal_nonneg)
    have hstep2 :
        (conwayMaxwellPoissonMeasure ν).real {n} *
            ∑ k ∈ Finset.range n, ((conwayMaxwellPoissonMeasure ν).real {k})⁻¹ ≤
          cmpNormConst ν := by
      have hle :
          (conwayMaxwellPoissonMeasure ν).real {n} *
              ∑ k ∈ Finset.range n, ((conwayMaxwellPoissonMeasure ν).real {k})⁻¹ ≤
            ∑ k ∈ Finset.range n, cmpWeight ν (n - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k ≤ n := (Finset.mem_range.mp hk).le
        rw [conwayMaxwellPoissonMeasure_singleton_real hν n,
          conwayMaxwellPoissonMeasure_singleton_real hν k, inv_div,
          div_mul_div_cancel₀ hZ_pos.ne']
        have hfact_div : (k.factorial : ℝ) / (n.factorial : ℝ) ≤
            ((n - k).factorial : ℝ)⁻¹ := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)),
            inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (n - k)))]
          exact factorial_mul_factorial_le_factorial hkn
        dsimp only [cmpWeight]
        calc ((n.factorial : ℝ)) ^ (-ν) / ((k.factorial : ℝ)) ^ (-ν)
            ≤ (((n - k).factorial : ℝ)⁻¹) ^ ν := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
                inv_div_inv, ← Real.div_rpow (by positivity) (by positivity)]
              exact Real.rpow_le_rpow (by positivity) hfact_div hν.le
          _ = (((n - k).factorial : ℝ)) ^ (-ν) := by
              rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
      refine hle.trans ?_
      have hbij : ∑ k ∈ Finset.range n, cmpWeight ν (n - k) =
          ∑ j ∈ Finset.Ico 1 (n + 1), cmpWeight ν j := by
        refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
        · intro k hk
          have := Finset.mem_range.mp hk
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro k₁ hk₁ k₂ hk₂ h
          have := Finset.mem_range.mp hk₁
          have := Finset.mem_range.mp hk₂
          omega
        · intro j hj
          have := Finset.mem_Ico.mp hj
          exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hbij]
      exact (summable_cmpWeight hν).sum_le_tsum (Finset.Ico 1 (n + 1))
        (fun j _ ↦ cmpWeight_nonneg ν j)
    calc (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) *
            ∑ k ∈ Finset.range n, ((conwayMaxwellPoissonMeasure ν).real {k})⁻¹
        ≤ (cmpNormConst ν * (conwayMaxwellPoissonMeasure ν).real {n}) *
            ∑ k ∈ Finset.range n, ((conwayMaxwellPoissonMeasure ν).real {k})⁻¹ := hstep1
      _ = cmpNormConst ν * ((conwayMaxwellPoissonMeasure ν).real {n} *
            ∑ k ∈ Finset.range n, ((conwayMaxwellPoissonMeasure ν).real {k})⁻¹) := by ring
      _ ≤ cmpNormConst ν * cmpNormConst ν :=
          mul_le_mul_of_nonneg_left hstep2 hZ_pos.le
      _ = (cmpNormConst ν) ^ 2 := by ring
  have hne_top : conwayMaxwellPoissonMeasure ν (Set.Ici n) *
      ∑ k ∈ Finset.range n, (conwayMaxwellPoissonMeasure ν {k})⁻¹ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (measure_ne_top _ _) ?_
    exact ENNReal.sum_ne_top.mpr fun k _ ↦
      ENNReal.inv_ne_top.mpr (conwayMaxwellPoissonMeasure_singleton_ne_zero hν k)
  exact (ENNReal.ofReal_toReal hne_top).symm.trans_le (ENNReal.ofReal_le_ofReal hfin)

/-- Birth–death Poincaré inequality with constant `8 Z_\nu^2` for `\mu_\nu` (`\nu > 0`). -/
theorem satisfiesBirthDeathPoincare_conwayMaxwellPoissonMeasure {ν : ℝ} (hν : 0 < ν) :
    SatisfiesBirthDeathPoincare (conwayMaxwellPoissonMeasure ν) (8 * (cmpNormConst ν) ^ 2) := by
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν
  have hC_le := muckenhouptMicloConst_conwayMaxwellPoissonMeasure_le hν
  have hC_fin : muckenhouptMicloConst (conwayMaxwellPoissonMeasure ν) < ⊤ :=
    hC_le.trans_lt ENNReal.ofReal_lt_top
  have hP := satisfiesBirthDeathPoincare_eight_mul_toReal_muckenhouptMicloConst
    (conwayMaxwellPoissonMeasure_singleton_ne_zero hν) hC_fin
  have htoReal : (muckenhouptMicloConst (conwayMaxwellPoissonMeasure ν)).toReal ≤
      (cmpNormConst ν) ^ 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hC_le).trans_eq
      (ENNReal.toReal_ofReal (sq_nonneg _))
  exact hP.mono (by nlinarith)

/-- Two-sided successive tail ratio bounds
`n^\nu / Z_\nu \le \mu_\nu[n - 1, \infty) / \mu_\nu[n, \infty) \le Z_\nu n^\nu` for `n \ge 1`. -/
theorem cmp_tail_ratio_bounds {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ν / cmpNormConst ν ≤
      (conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) /
        (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) ∧
    (conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) /
        (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) ≤
      cmpNormConst ν * (n : ℝ) ^ ν := by
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν
  have hZ_pos : 0 < cmpNormConst ν := cmpNormConst_pos hν
  have hμn_pos : 0 < (conwayMaxwellPoissonMeasure ν).real {n} :=
    measureReal_singleton_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν) n
  have hIn_pos : 0 < (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) :=
    measureReal_Ici_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν) n
  have hsing_ratio :
      (conwayMaxwellPoissonMeasure ν).real {n - 1} /
        (conwayMaxwellPoissonMeasure ν).real {n} = (n : ℝ) ^ ν := by
    rw [conwayMaxwellPoissonMeasure_singleton_real hν (n - 1),
      conwayMaxwellPoissonMeasure_singleton_real hν n, div_div_div_cancel_right₀ hZ_pos.ne',
      cmpWeight_def, cmpWeight_def, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_div_inv, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    have hfact_eq : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ m => rw [Nat.factorial_succ, Nat.add_sub_cancel]
    rw [hfact_eq]
    push_cast
    field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)))]
  constructor
  · calc (n : ℝ) ^ ν / cmpNormConst ν
        = ((conwayMaxwellPoissonMeasure ν).real {n - 1} /
            (conwayMaxwellPoissonMeasure ν).real {n}) / cmpNormConst ν := by rw [hsing_ratio]
      _ = (conwayMaxwellPoissonMeasure ν).real {n - 1} /
            (cmpNormConst ν * (conwayMaxwellPoissonMeasure ν).real {n}) := by
          rw [div_div, mul_comm]
      _ ≤ (conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) /
            (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) :=
          div_le_div₀ measureReal_nonneg (cmp_singleton_le_Ici hν (n - 1))
            hIn_pos (cmp_Ici_le_normConst_mul_singleton hν n)
  · calc (conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) /
            (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)
        ≤ (cmpNormConst ν * (conwayMaxwellPoissonMeasure ν).real {n - 1}) /
            (conwayMaxwellPoissonMeasure ν).real {n} :=
          div_le_div₀ (by positivity) (cmp_Ici_le_normConst_mul_singleton hν (n - 1))
            hμn_pos (cmp_singleton_le_Ici hν n)
      _ = cmpNormConst ν * ((conwayMaxwellPoissonMeasure ν).real {n - 1} /
            (conwayMaxwellPoissonMeasure ν).real {n}) := by ring
      _ = cmpNormConst ν * (n : ℝ) ^ ν := by rw [hsing_ratio]

end ConwayMaxwellPoissonMeasure

/-! ### Stirling factorial asymptotic and tail logarithm limit -/

section StirlingAsymptotic

private lemma log_factorial_eq_sum_Ico (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ k ∈ Finset.Ico 1 (n + 1), Real.log (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ih, add_comm]

private lemma integral_log_Ioc (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, Real.log x = b * Real.log b - b - (a * Real.log a - a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ x * Real.log x - x) (fun x hx ↦ ?_) ?_
  · have hx_pos : 0 < x := by
      rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha.trans_le h1
      · exact hb.trans_le h1
    exact (((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx_pos.ne')).sub
      (hasDerivAt_id' x)).congr_deriv (by
        rw [one_mul, mul_inv_cancel₀ hx_pos.ne']; ring)
  · refine ContinuousOn.intervalIntegrable (Real.continuousOn_log.mono fun x hx ↦ ?_)
    rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (ha.trans_le h1).ne'
    · exact (hb.trans_le h1).ne'

private lemma log_factorial_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) := by
  rw [log_factorial_eq_sum_Ico]
  have hstep : ∀ k ∈ Finset.Ico 1 (n + 1),
      Real.log (k : ℝ) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log x := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hconst : Real.log (k : ℝ) = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log (k : ℝ) := by
      simp [intervalIntegral.integral_const]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by push_cast; linarith)
      intervalIntegrable_const (ContinuousOn.intervalIntegrable
        (Real.continuousOn_log.mono fun x hx ↦ ?_))
      fun x hx ↦ Real.log_le_log hk_pos hx.1
    rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (hk_pos.trans_le h1).ne'
    · exact ((by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)).trans_le h1).ne'
  have hsum : ∑ k ∈ Finset.Ico 1 (n + 1),
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log x =
      ∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), Real.log x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (f := Real.log) (n := n) (fun k _ ↦ by
        refine ContinuousOn.intervalIntegrable (Real.continuousOn_log.mono fun x hx ↦ ?_)
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hk_pos.trans_le h1).ne'
        · exact ((by positivity : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ)).trans_le h1).ne')
    have hbij : ∑ k ∈ Finset.Ico 1 (n + 1),
        ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log x =
        ∑ k ∈ Finset.range n,
          ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 1 + 1 : ℕ) : ℝ), Real.log x := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_Ico.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ h; have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega
      · intro j hj
        have := Finset.mem_range.mp hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have h1 : k = k - 1 + 1 := by omega
        rw [← h1]
    rw [hbij, h]
    simp
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [hsum, integral_log_Ioc 1 ((n + 1 : ℕ) : ℝ) zero_lt_one (by positivity)]
  push_cast
  simp only [one_mul, Real.log_one]
  linarith

private lemma log_factorial_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log (n.factorial : ℝ) := by
  rw [log_factorial_eq_sum_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1),
    Nat.cast_one, Real.log_one, zero_add]
  have hstep : ∀ k ∈ Finset.Ico 2 (n + 1),
      ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), Real.log x ≤ Real.log (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hconst : Real.log (k : ℝ) = ∫ _ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), Real.log (k : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this]
        push_cast; ring
      rw [this, one_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by
        have : (k - 1 : ℕ) ≤ k := by omega
        exact Nat.cast_le.mpr this)
      (ContinuousOn.intervalIntegrable
        (Real.continuousOn_log.mono fun x hx ↦ ?_))
      intervalIntegrable_const fun x hx ↦ Real.log_le_log (hkm_pos.trans_le hx.1) hx.2
    rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (hkm_pos.trans_le h1).ne'
    · exact ((by positivity : (0 : ℝ) < (k : ℝ)).trans_le h1).ne'
  have hsum : ∑ k ∈ Finset.Ico 2 (n + 1),
      ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), Real.log x =
      ∫ x in (1 : ℝ)..(n : ℝ), Real.log x := by
    have hbij : ∑ k ∈ Finset.Ico 2 (n + 1),
        ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), Real.log x =
        ∑ j ∈ Finset.range (n - 1),
          ∫ x in ((j + 1 : ℕ) : ℝ)..((j + 2 : ℕ) : ℝ), Real.log x := by
      refine Finset.sum_bij (fun k _ ↦ k - 2) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_Ico.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ h; have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega
      · intro j hj
        have := Finset.mem_range.mp hj
        exact ⟨j + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have h1 : k - 1 = k - 2 + 1 := by omega
        have h2 : k = k - 2 + 2 := by omega
        rw [← h1, ← h2]
    rw [hbij]
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)) (f := Real.log) (n := n - 1) (fun j _ ↦ by
        refine ContinuousOn.intervalIntegrable (Real.continuousOn_log.mono fun x hx ↦ ?_)
        have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hj_pos.trans_le h1).ne'
        · exact ((by positivity : (0 : ℝ) < ((j + 1 + 1 : ℕ) : ℝ)).trans_le h1).ne')
    have hn_eq : (n - 1) + 1 = n := by omega
    rw [hn_eq] at h
    simpa [Nat.add_assoc] using h
  refine le_trans ?_ (Finset.sum_le_sum hstep)
  rw [hsum, integral_log_Ioc 1 (n : ℝ) zero_lt_one (by positivity)]
  simp only [one_mul, Real.log_one]
  linarith

private lemma tendsto_inv_log_natCast :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_inv_mul_log_natCast :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log (n : ℝ))⁻¹) atTop (nhds 0) := by
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_inv_atTop_zero.comp hmul

/-- Elementary Stirling leading-order asymptotic `\log(n!) / (n \log n) \to 1`. -/
theorem tendsto_log_factorial_div_mul_log :
    Tendsto (fun n : ℕ ↦ Real.log (n.factorial : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (nhds 1) := by
  have hlow_lim : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1) / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (nhds 1) := by
    have hcongr : (fun n : ℕ ↦
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1) / ((n : ℝ) * Real.log (n : ℝ))) =ᶠ[atTop]
        fun n : ℕ ↦ 1 - (Real.log (n : ℝ))⁻¹ + ((n : ℝ) * Real.log (n : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hlog0 : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      field_simp [hn0, hlog0]
    rw [tendsto_congr' hcongr]
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (Real.log (n : ℝ))⁻¹ +
        ((n : ℝ) * Real.log (n : ℝ))⁻¹) atTop (nhds (1 - 0 + 0)) :=
      (tendsto_const_nhds.sub tendsto_inv_log_natCast).add tendsto_inv_mul_log_natCast
    simpa using h1
  have hup_lim : Tendsto (fun n : ℕ ↦
      (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ)) / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (nhds 1) := by
    have hcongr : (fun n : ℕ ↦
        (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ)) / ((n : ℝ) * Real.log (n : ℝ))) =ᶠ[atTop]
        fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) * (1 + Real.log (1 + (n : ℝ)⁻¹) / Real.log (n : ℝ)) -
          (Real.log (n : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hlog0 : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hnp1 : (n : ℝ) + 1 = (n : ℝ) * (1 + (n : ℝ)⁻¹) := by field_simp [hn0]
      have hlog_np1 : Real.log ((n : ℝ) + 1) = Real.log (n : ℝ) + Real.log (1 + (n : ℝ)⁻¹) := by
        rw [hnp1, Real.log_mul hn0 (by positivity)]
      rw [hlog_np1, hnp1]
      field_simp [hn0, hlog0]
    rw [tendsto_congr' hcongr]
    have hinv_n : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1_inv : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv_n
    have hlog_1_inv : Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ)⁻¹)) atTop (nhds (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using h1_inv)
    have hlog_1_inv' : Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using hlog_1_inv
    have hquot_log : Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ)⁻¹) / Real.log (n : ℝ))
        atTop (nhds (0 * 0)) := by
      simp_rw [div_eq_mul_inv]
      exact hlog_1_inv'.mul tendsto_inv_log_natCast
    have hprod : Tendsto (fun n : ℕ ↦
        (1 + (n : ℝ)⁻¹) * (1 + Real.log (1 + (n : ℝ)⁻¹) / Real.log (n : ℝ)) -
          (Real.log (n : ℝ))⁻¹) atTop (nhds ((1 + 0) * (1 + 0 * 0) - 0)) :=
      (h1_inv.mul (tendsto_const_nhds.add hquot_log)).sub tendsto_inv_log_natCast
    simpa using hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) :=
      mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    exact div_le_div_of_nonneg_right (log_factorial_lower_bound hn) hden_pos.le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) :=
      mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    exact div_le_div_of_nonneg_right (log_factorial_upper_bound (by omega)) hden_pos.le

/-- Stirling logarithmic tail asymptotic
`\lim_{n \to \infty} \log(2 / \mu_\nu[n, \infty)) / (n \log n) = \nu` for `\nu > 0`. -/
theorem tendsto_log_two_div_cmp_Ici_div_mul_log {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun n : ℕ ↦
      Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) /
        ((n : ℝ) * Real.log (n : ℝ))) atTop (nhds ν) := by
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν
  have hZ_pos : 0 < cmpNormConst ν := cmpNormConst_pos hν
  have hZ1_log : 0 ≤ Real.log (cmpNormConst ν) :=
    Real.log_nonneg (one_lt_cmpNormConst hν).le
  have hmain : Tendsto (fun n : ℕ ↦
      ν * (Real.log (n.factorial : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) atTop (nhds (ν * 1)) :=
    tendsto_log_factorial_div_mul_log.const_mul ν
  rw [mul_one] at hmain
  have hlow : Tendsto (fun n : ℕ ↦
      ν * (Real.log (n.factorial : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) +
        (Real.log 2 - Real.log (cmpNormConst ν)) * ((n : ℝ) * Real.log (n : ℝ))⁻¹)
      atTop (nhds (ν + (Real.log 2 - Real.log (cmpNormConst ν)) * 0)) :=
    hmain.add (tendsto_inv_mul_log_natCast.const_mul _)
  have hup : Tendsto (fun n : ℕ ↦
      ν * (Real.log (n.factorial : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) +
        Real.log (2 * cmpNormConst ν) * ((n : ℝ) * Real.log (n : ℝ))⁻¹)
      atTop (nhds (ν + Real.log (2 * cmpNormConst ν) * 0)) :=
    hmain.add (tendsto_inv_mul_log_natCast.const_mul _)
  simp only [mul_zero, add_zero] at hlow hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) :=
      mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    have hIci_pos : 0 < (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) :=
      measureReal_Ici_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν) n
    have hIci_le := cmp_Ici_le_normConst_mul_singleton hν n
    rw [conwayMaxwellPoissonMeasure_singleton_real hν n, cmpWeight_def] at hIci_le
    have hlog_ge : ν * Real.log (n.factorial : ℝ) + Real.log 2 - Real.log (cmpNormConst ν) ≤
        Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) := by
      have harg : 2 * ((n.factorial : ℝ)) ^ ν ≤
          2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) := by
        rw [le_div_iff₀ hIci_pos]
        calc 2 * ((n.factorial : ℝ)) ^ ν *
                (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)
            ≤ 2 * ((n.factorial : ℝ)) ^ ν *
                (cmpNormConst ν * (((n.factorial : ℝ)) ^ (-ν) / cmpNormConst ν)) :=
              mul_le_mul_of_nonneg_left hIci_le (by positivity)
          _ = 2 := by
              rw [Real.rpow_neg (by positivity)]
              field_simp [hZ_pos.ne', (Real.rpow_pos_of_pos (by positivity) ν).ne']
      have hlog1 := Real.log_le_log (by positivity) harg
      rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos (by positivity) ν).ne',
        Real.log_rpow (by positivity)] at hlog1
      linarith
    calc ν * (Real.log (n.factorial : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) +
            (Real.log 2 - Real.log (cmpNormConst ν)) * ((n : ℝ) * Real.log (n : ℝ))⁻¹
        = (ν * Real.log (n.factorial : ℝ) + Real.log 2 - Real.log (cmpNormConst ν)) /
            ((n : ℝ) * Real.log (n : ℝ)) := by
          field_simp [hden_pos.ne']; ring
      _ ≤ Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) /
            ((n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hlog_ge hden_pos.le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) :=
      mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    have hIci_pos : 0 < (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) :=
      measureReal_Ici_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν) n
    have hsing_le := cmp_singleton_le_Ici hν n
    rw [conwayMaxwellPoissonMeasure_singleton_real hν n, cmpWeight_def] at hsing_le
    have hlog_le : Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) ≤
        ν * Real.log (n.factorial : ℝ) + Real.log (2 * cmpNormConst ν) := by
      have harg : 2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) ≤
          2 * cmpNormConst ν * ((n.factorial : ℝ)) ^ ν := by
        rw [div_le_iff₀ hIci_pos]
        calc (2 : ℝ) = 2 * cmpNormConst ν * ((n.factorial : ℝ)) ^ ν *
                (((n.factorial : ℝ)) ^ (-ν) / cmpNormConst ν) := by
              rw [Real.rpow_neg (by positivity)]
              field_simp [hZ_pos.ne', (Real.rpow_pos_of_pos (by positivity) ν).ne']
          _ ≤ 2 * cmpNormConst ν * ((n.factorial : ℝ)) ^ ν *
                (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) :=
              mul_le_mul_of_nonneg_left hsing_le (by positivity)
      have hlog1 := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) ν).ne',
        Real.log_rpow (by positivity)] at hlog1
      linarith
    calc Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) /
            ((n : ℝ) * Real.log (n : ℝ))
        ≤ (ν * Real.log (n.factorial : ℝ) + Real.log (2 * cmpNormConst ν)) /
            ((n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hlog_le hden_pos.le
      _ = ν * (Real.log (n.factorial : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) +
            Real.log (2 * cmpNormConst ν) * ((n : ℝ) * Real.log (n : ℝ))⁻¹ := by
          field_simp [hden_pos.ne']

end StirlingAsymptotic

/-! ### Subcritical `q`-LS validity and critical `\nu`-LS failure for `\mu_\nu` -/

section SubcriticalAndCritical

private lemma pLogSobolevKernel_ge_half_mul_rpow_of_large {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∃ R : ℝ, 1 < R ∧ ∀ x : ℝ, R ≤ x →
      ((-p * holderConjReal p) / 2) * x ^ p⁻¹ ≤ pLogSobolevKernel p x := by
  have hp1 : p ≠ 1 := hp.2.ne
  have hp'_neg : holderConjReal p < 0 := holderConjReal_neg_of_mem_Ioo hp
  have hc_pos : 0 < -p * holderConjReal p := by nlinarith [hp.1]
  have hexp_gt : 1 < p⁻¹ := (one_lt_inv₀ hp.1).mpr hp.2
  have hexp_sub : 0 < p⁻¹ - 1 := sub_pos.mpr hexp_gt
  let R : ℝ := max 2 ((4 : ℝ) ^ ((p⁻¹ - 1)⁻¹))
  have hR1 : 1 < R := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  have hR0 : 0 < R := zero_lt_one.trans hR1
  refine ⟨R, hR1, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := hR1.trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have h4_le : (4 : ℝ) ≤ x ^ (p⁻¹ - 1) := by
    have hbase : (4 : ℝ) ^ ((p⁻¹ - 1)⁻¹) ≤ x :=
      (le_max_right 2 _).trans hx
    calc (4 : ℝ) = ((4 : ℝ) ^ ((p⁻¹ - 1)⁻¹)) ^ (p⁻¹ - 1) := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hexp_sub.ne', Real.rpow_one]
      _ ≤ x ^ (p⁻¹ - 1) := Real.rpow_le_rpow (by positivity) hbase hexp_sub.le
  have hx_le_quarter : x ≤ (1 / 4 : ℝ) * x ^ p⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left h4_le hx0.le
    have hrp : x * x ^ (p⁻¹ - 1) = x ^ p⁻¹ := by
      conv_rhs => rw [show p⁻¹ = 1 + (p⁻¹ - 1) by ring]
      rw [Real.rpow_add hx0 1 (p⁻¹ - 1), Real.rpow_one]
    linarith
  have h1_le_quarter : 1 ≤ (1 / 4 : ℝ) * x ^ p⁻¹ := hx1.le.trans hx_le_quarter
  have hker_eq : pLogSobolevKernel p x =
      (-p * holderConjReal p) * (x ^ p⁻¹ - x + x ^ (holderConjReal p)⁻¹ - 1) := by
    rw [pLogSobolevKernel_eq_expanded hp.1.ne' hp1 hx0]
    ring
  rw [hker_eq]
  have hxp'_nn : 0 ≤ x ^ (holderConjReal p)⁻¹ := Real.rpow_nonneg hx0.le _
  have hbracket : (1 / 2 : ℝ) * x ^ p⁻¹ ≤ x ^ p⁻¹ - x + x ^ (holderConjReal p)⁻¹ - 1 := by
    linarith
  calc ((-p * holderConjReal p) / 2) * x ^ p⁻¹
      = (-p * holderConjReal p) * ((1 / 2 : ℝ) * x ^ p⁻¹) := by ring
    _ ≤ (-p * holderConjReal p) * (x ^ p⁻¹ - x + x ^ (holderConjReal p)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hbracket hc_pos.le

/-- Subcritical kernel lower bound: for `0 < p < \nu \le 1`, there exists
`C' > 0` such that
`[H_p(\mu_\nu[n - 1, \infty) / \mu_\nu[n, \infty))]^{-1} \le C' / n^{\nu / p}` for all `n \ge 1`. -/
theorem cmp_inv_pLogSobolevKernel_le {p ν : ℝ} (hp0 : 0 < p) (hpν : p < ν) (hν1 : ν ≤ 1) :
    ∃ C' > 0, ∀ n : ℕ, 1 ≤ n →
      (pLogSobolevKernel p
        ((conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) /
          (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)))⁻¹ ≤
        C' / (n : ℝ) ^ (ν / p) := by
  have hp : p ∈ Set.Ioo 0 1 := ⟨hp0, hpν.trans_le hν1⟩
  have hp2 : p ∈ Set.Ioc 0 2 := ⟨hp0, hp.2.le.trans one_le_two⟩
  have hν : 0 < ν := hp0.trans hpν
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν
  have hZ_pos : 0 < cmpNormConst ν := cmpNormConst_pos hν
  have hZ1 : 1 < cmpNormConst ν := one_lt_cmpNormConst hν
  have hCμ_fin : muckenhouptMicloConst (conwayMaxwellPoissonMeasure ν) < ⊤ :=
    (muckenhouptMicloConst_conwayMaxwellPoissonMeasure_le hν).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨R, hR1, hR_bound⟩ := pLogSobolevKernel_ge_half_mul_rpow_of_large hp
  let N₀ : ℕ := max 1 (Nat.ceil ((R * cmpNormConst ν) ^ (1 / ν)))
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hR_le_N₀ : R ≤ (N₀ : ℝ) ^ ν / cmpNormConst ν := by
    rw [le_div_iff₀ hZ_pos]
    have hceil : (R * cmpNormConst ν) ^ (1 / ν) ≤ (N₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    calc R * cmpNormConst ν
        = ((R * cmpNormConst ν) ^ (1 / ν)) ^ ν := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν.ne', Real.rpow_one]
      _ ≤ (N₀ : ℝ) ^ ν := Real.rpow_le_rpow (by positivity) hceil hν.le
  let c₀ : ℝ := ((-p * holderConjReal p) / 2) * (cmpNormConst ν) ^ (-p⁻¹)
  have hc₀_pos : 0 < c₀ := by
    have hp'_neg : holderConjReal p < 0 := holderConjReal_neg_of_mem_Ioo hp
    have : 0 < -p * holderConjReal p := by nlinarith
    dsimp only [c₀]; positivity
  let lam_min : ℝ := 1 + (muckenhouptMicloConst (conwayMaxwellPoissonMeasure ν)).toReal⁻¹
  have hlam1 : 1 < lam_min := by
    have hC_pos : 0 < (muckenhouptMicloConst (conwayMaxwellPoissonMeasure ν)).toReal :=
      ENNReal.toReal_pos
        (muckenhouptMicloConst_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν)).ne'
        hCμ_fin.ne
    dsimp only [lam_min]; linarith [inv_pos.mpr hC_pos]
  have hHlam_pos : 0 < pLogSobolevKernel p lam_min :=
    pLogSobolevKernel_pos_of_ne_one hp2 (zero_lt_one.trans hlam1) hlam1.ne'
  let C' : ℝ := max c₀⁻¹ ((N₀ : ℝ) ^ (ν / p) / pLogSobolevKernel p lam_min)
  have hC'_pos : 0 < C' := (inv_pos.mpr hc₀_pos).trans_le (le_max_left _ _)
  refine ⟨C', hC'_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set ratio : ℝ := (conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) /
    (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)
  have hratio_lb1 : lam_min ≤ ratio :=
    one_add_inv_toReal_muckenhouptMicloConst_le_tail_ratio
      (conwayMaxwellPoissonMeasure_singleton_ne_zero hν) hCμ_fin hn
  have hratio_lb2 : (n : ℝ) ^ ν / cmpNormConst ν ≤ ratio :=
    (cmp_tail_ratio_bounds hν hn).1
  have hHratio_pos : 0 < pLogSobolevKernel p ratio :=
    pLogSobolevKernel_pos_of_ne_one hp2 (zero_lt_one.trans (hlam1.trans_le hratio_lb1))
      (hlam1.trans_le hratio_lb1).ne'
  rcases lt_or_ge n N₀ with hlt | hge
  · have hH_ge : pLogSobolevKernel p lam_min ≤ pLogSobolevKernel p ratio :=
      monotoneOn_pLogSobolevKernel_Ici hp2 hlam1.le (hlam1.le.trans hratio_lb1) hratio_lb1
    have hinv_le : (pLogSobolevKernel p ratio)⁻¹ ≤ (pLogSobolevKernel p lam_min)⁻¹ :=
      inv_anti₀ hHlam_pos hH_ge
    have hpow_le : (n : ℝ) ^ (ν / p) ≤ (N₀ : ℝ) ^ (ν / p) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hlt.le) (by positivity)
    calc (pLogSobolevKernel p ratio)⁻¹
        ≤ (pLogSobolevKernel p lam_min)⁻¹ := hinv_le
      _ = ((pLogSobolevKernel p lam_min)⁻¹ * (n : ℝ) ^ (ν / p)) / (n : ℝ) ^ (ν / p) := by
          field_simp [(Real.rpow_pos_of_pos hn_pos (ν / p)).ne']
      _ ≤ ((N₀ : ℝ) ^ (ν / p) / pLogSobolevKernel p lam_min) / (n : ℝ) ^ (ν / p) := by
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
          calc (pLogSobolevKernel p lam_min)⁻¹ * (n : ℝ) ^ (ν / p)
              ≤ (pLogSobolevKernel p lam_min)⁻¹ * (N₀ : ℝ) ^ (ν / p) :=
                mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hHlam_pos.le)
            _ = (N₀ : ℝ) ^ (ν / p) / pLogSobolevKernel p lam_min := by ring
      _ ≤ C' / (n : ℝ) ^ (ν / p) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)
  · have hx_ge_R : R ≤ (n : ℝ) ^ ν / cmpNormConst ν := by
      refine hR_le_N₀.trans (div_le_div_of_nonneg_right ?_ hZ_pos.le)
      exact Real.rpow_le_rpow hN₀_pos.le (by exact_mod_cast hge) hν.le
    have hH_ge1 : pLogSobolevKernel p ((n : ℝ) ^ ν / cmpNormConst ν) ≤ pLogSobolevKernel p ratio :=
      monotoneOn_pLogSobolevKernel_Ici hp2 (hR1.le.trans hx_ge_R)
        (hR1.le.trans (hx_ge_R.trans hratio_lb2)) hratio_lb2
    have hH_ge2 := hR_bound ((n : ℝ) ^ ν / cmpNormConst ν) hx_ge_R
    have hpow_simp : (((n : ℝ) ^ ν / cmpNormConst ν) ^ p⁻¹) =
        (cmpNormConst ν) ^ (-p⁻¹) * (n : ℝ) ^ (ν / p) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hZ_pos.le, ← Real.rpow_neg hZ_pos.le, ← Real.rpow_mul hn_pos.le,
        mul_comm, div_eq_mul_inv]
    rw [hpow_simp] at hH_ge2
    have hH_lb : c₀ * (n : ℝ) ^ (ν / p) ≤ pLogSobolevKernel p ratio := by
      dsimp only [c₀]; linarith
    have hinv_le : (pLogSobolevKernel p ratio)⁻¹ ≤ c₀⁻¹ / (n : ℝ) ^ (ν / p) := by
      rw [inv_le_comm₀ hHratio_pos (by positivity)]
      calc (c₀⁻¹ / (n : ℝ) ^ (ν / p))⁻¹
          = c₀ * (n : ℝ) ^ (ν / p) := by
            rw [inv_div, div_eq_mul_inv, inv_inv, mul_comm]
        _ ≤ pLogSobolevKernel p ratio := hH_lb
    exact hinv_le.trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hn_pos.le _))

/-- Finiteness of the diagnostic supremum `\hat{C}(\mu_\nu, p) < \infty` for `0 < p < \nu \le 1`. -/
theorem birthDeathPLogSobolevHatConst_conwayMaxwellPoissonMeasure_lt_top
    {p ν : ℝ} (hp0 : 0 < p) (hpν : p < ν) (hν1 : ν ≤ 1) :
    birthDeathPLogSobolevHatConst (conwayMaxwellPoissonMeasure ν) p < ⊤ := by
  have hν : 0 < ν := hp0.trans hpν
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν
  obtain ⟨C', hC'_pos, hinv_le⟩ := cmp_inv_pLogSobolevKernel_le hp0 hpν hν1
  have hlim_log := tendsto_log_two_div_cmp_Ici_div_mul_log hν
  have hexp_pos : 0 < ν / p - 1 := by
    rw [sub_pos, one_lt_div hp0]; exact hpν
  have hlog_div_rpow : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (ν / p - 1))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hexp_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have htend_zero :
      Tendsto (fun n : ℕ ↦ birthDeathPLogSobolevTerm (conwayMaxwellPoissonMeasure ν) p n)
        atTop (nhds 0) := by
    have hupper : Tendsto (fun n : ℕ ↦
        C' * (Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) /
          ((n : ℝ) * Real.log (n : ℝ))) *
          (Real.log (n : ℝ) / (n : ℝ) ^ (ν / p - 1))) atTop (nhds (C' * ν * 0)) :=
      ((hlim_log.const_mul C').mul hlog_div_rpow)
    rw [mul_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact birthDeathPLogSobolevTerm_nonneg
        (conwayMaxwellPoissonMeasure_singleton_ne_zero hν)
        ⟨hp0, (hpν.trans_le (hν1.trans one_le_two)).le⟩ n
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hIci_pos : 0 < (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) :=
        measureReal_Ici_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν) n
      have hIci_le1 : (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hlog2_nn : 0 ≤ Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) := by
        refine Real.log_nonneg ?_; rw [one_le_div hIci_pos]; linarith
      rw [birthDeathPLogSobolevTerm_def]
      calc (pLogSobolevKernel p
              ((conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) /
                (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)))⁻¹ *
            Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n))
          ≤ (C' / (n : ℝ) ^ (ν / p)) *
              Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) :=
            mul_le_mul_of_nonneg_right (hinv_le n (by omega)) hlog2_nn
        _ = C' * (Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) /
              ((n : ℝ) * Real.log (n : ℝ))) *
              (Real.log (n : ℝ) / (n : ℝ) ^ (ν / p - 1)) := by
            have hrpow_split : (n : ℝ) ^ (ν / p) = (n : ℝ) * (n : ℝ) ^ (ν / p - 1) := by
              conv_lhs => rw [show ν / p = 1 + (ν / p - 1) by ring]
              rw [Real.rpow_add hn_pos, Real.rpow_one]
            rw [hrpow_split]
            field_simp [hn_pos.ne', hlogn_pos.ne', (Real.rpow_pos_of_pos hn_pos (ν / p - 1)).ne']
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (htend_zero.eventually (eventually_lt_nhds zero_lt_one))
  rw [birthDeathPLogSobolevHatConst_lt_top_iff]
  let B : ℝ := max 1 (∑ k ∈ Finset.range (N + 1),
    |birthDeathPLogSobolevTerm (conwayMaxwellPoissonMeasure ν) p k|)
  refine ⟨B, fun n _ ↦ ?_⟩
  rcases lt_or_ge N n with hgt | hle
  · exact (hN n hgt.le).le.trans (le_max_left _ _)
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun k ↦
      |birthDeathPLogSobolevTerm (conwayMaxwellPoissonMeasure ν) p k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans (le_max_right _ _))

/-- Subcritical `p`-log-Sobolev inequality for `\mu_\nu`: for `0 < p < \nu \le 1`, there exists
`C > 0` such that `\mu_\nu` satisfies
`SatisfiesBirthDeathPLogSobolev (conwayMaxwellPoissonMeasure ν) p C`. -/
theorem exists_satisfiesBirthDeathPLogSobolev_conwayMaxwellPoissonMeasure
    {p ν : ℝ} (hp0 : 0 < p) (hpν : p < ν) (hν1 : ν ≤ 1) :
    ∃ C > 0, SatisfiesBirthDeathPLogSobolev (conwayMaxwellPoissonMeasure ν) p C := by
  have hν : 0 < ν := hp0.trans hpν
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν
  exact exists_satisfiesBirthDeathPLogSobolev_of_hatConst_lt_top
    (conwayMaxwellPoissonMeasure_singleton_ne_zero hν) ⟨hp0, (hpν.trans_le hν1).le⟩
    (satisfiesBirthDeathPoincare_conwayMaxwellPoissonMeasure hν)
    (birthDeathPLogSobolevHatConst_conwayMaxwellPoissonMeasure_lt_top hp0 hpν hν1)

/-- Critical kernel inverse lower bound: for `\nu \in (0, 1)`, there exists
`C'' > 0` such that
`C'' / n \le [H_\nu(\mu_\nu[n - 1, \infty) / \mu_\nu[n, \infty))]^{-1}` for all `n \ge 1`. -/
theorem cmp_inv_pLogSobolevKernel_ge {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∃ C'' > 0, ∀ n : ℕ, 1 ≤ n →
      C'' / (n : ℝ) ≤
        (pLogSobolevKernel ν
          ((conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) /
            (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)))⁻¹ := by
  have hν2 : ν ∈ Set.Ioc 0 2 := ⟨hν0, hν1.le.trans one_le_two⟩
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν0
  have hZ_pos : 0 < cmpNormConst ν := cmpNormConst_pos hν0
  have hZ1 : 1 < cmpNormConst ν := one_lt_cmpNormConst hν0
  have hν'_neg : holderConjReal ν < 0 := holderConjReal_neg_of_mem_Ioo ⟨hν0, hν1⟩
  have hc_pos : 0 < -ν * holderConjReal ν := by nlinarith
  let C'' : ℝ := ((-ν * holderConjReal ν) * (cmpNormConst ν) ^ ν⁻¹)⁻¹
  have hC''_pos : 0 < C'' := inv_pos.mpr (by positivity)
  refine ⟨C'', hC''_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set ratio : ℝ := (conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) /
    (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)
  have hratio_ge1 : 1 ≤ ratio := by
    rw [one_le_div (measureReal_Ici_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν0) n)]
    exact measureReal_mono (Set.Ici_subset_Ici.mpr (by omega))
  have hratio_ub : ratio ≤ cmpNormConst ν * (n : ℝ) ^ ν :=
    (cmp_tail_ratio_bounds hν0 hn).2
  set x_ub : ℝ := cmpNormConst ν * (n : ℝ) ^ ν
  have hx_ub_ge1 : 1 ≤ x_ub := hratio_ge1.trans hratio_ub
  have hx_ub_pos : 0 < x_ub := zero_lt_one.trans_le hx_ub_ge1
  have hH_le1 : pLogSobolevKernel ν ratio ≤ pLogSobolevKernel ν x_ub :=
    monotoneOn_pLogSobolevKernel_Ici hν2 hratio_ge1 hx_ub_ge1 hratio_ub
  have hH_ub_eq : pLogSobolevKernel ν x_ub =
      (-ν * holderConjReal ν) * (x_ub ^ ν⁻¹ - x_ub + x_ub ^ (holderConjReal ν)⁻¹ - 1) := by
    rw [pLogSobolevKernel_eq_expanded hν0.ne' hν1.ne hx_ub_pos]
    ring
  have hx_ub_rpow : x_ub ^ ν⁻¹ = (cmpNormConst ν) ^ ν⁻¹ * (n : ℝ) := by
    dsimp only [x_ub]
    rw [Real.mul_rpow hZ_pos.le (Real.rpow_nonneg hn_pos.le ν),
      ← Real.rpow_mul hn_pos.le, mul_inv_cancel₀ hν0.ne', Real.rpow_one]
  have hx_ub_neg_pow : x_ub ^ (holderConjReal ν)⁻¹ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx_ub_ge1 (inv_nonpos.mpr hν'_neg.le)
  have hH_ub : pLogSobolevKernel ν x_ub ≤
      ((-ν * holderConjReal ν) * (cmpNormConst ν) ^ ν⁻¹) * (n : ℝ) := by
    rw [hH_ub_eq, hx_ub_rpow]
    have hbr : (cmpNormConst ν) ^ ν⁻¹ * (n : ℝ) - x_ub + x_ub ^ (holderConjReal ν)⁻¹ - 1 ≤
        (cmpNormConst ν) ^ ν⁻¹ * (n : ℝ) := by linarith
    calc (-ν * holderConjReal ν) *
            ((cmpNormConst ν) ^ ν⁻¹ * (n : ℝ) - x_ub + x_ub ^ (holderConjReal ν)⁻¹ - 1)
        ≤ (-ν * holderConjReal ν) * ((cmpNormConst ν) ^ ν⁻¹ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hbr hc_pos.le
      _ = ((-ν * holderConjReal ν) * (cmpNormConst ν) ^ ν⁻¹) * (n : ℝ) := by ring
  have hH_le : pLogSobolevKernel ν ratio ≤ C''⁻¹ * (n : ℝ) := by
    dsimp only [C'']; rw [inv_inv]; exact hH_le1.trans hH_ub
  have hratio_gt1 : 1 < ratio := by
    have hneq : (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) <
        (conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) := by
      have hsp := measureReal_Ici_eq_add_singleton (conwayMaxwellPoissonMeasure ν) (n - 1)
      rw [Nat.sub_add_cancel hn] at hsp
      have hpos :=
        measureReal_singleton_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν0) (n - 1)
      linarith
    rwa [one_lt_div (measureReal_Ici_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν0) n)]
  have hHratio_pos : 0 < pLogSobolevKernel ν ratio :=
    pLogSobolevKernel_pos_of_ne_one hν2 (zero_lt_one.trans hratio_gt1) hratio_gt1.ne'
  rw [div_le_iff₀ hn_pos, inv_mul_eq_div, le_div_iff₀ hHratio_pos]
  have h1 : C'' * (pLogSobolevKernel ν ratio) ≤ C'' * (C''⁻¹ * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hH_le hC''_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hC''_pos.ne', one_mul] at h1

/-- Divergence of the block diagnostic sequence `\beta_n` along `\tau_n = n` for `\mu_\nu`
with `\nu \in (0, 1)`. -/
theorem tendsto_birthDeathPLogSobolevNecTerm_conwayMaxwellPoissonMeasure
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    Tendsto (birthDeathPLogSobolevNecTerm (conwayMaxwellPoissonMeasure ν) ν id) atTop atTop := by
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν0
  obtain ⟨C'', hC''_pos, hinv_ge⟩ := cmp_inv_pLogSobolevKernel_ge hν0 hν1
  have hlim_log := tendsto_log_two_div_cmp_Ici_div_mul_log hν0
  have htend_prod : Tendsto (fun n : ℕ ↦
      C'' * (Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) /
        ((n : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦
        C'' * (Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) /
          ((n : ℝ) * Real.log (n : ℝ)))) atTop (nhds (C'' * ν)) :=
      hlim_log.const_mul C''
    exact Filter.Tendsto.pos_mul_atTop (mul_pos hC''_pos hν0) h1
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ ?_) htend_prod
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hIci_pos : 0 < (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) :=
    measureReal_Ici_pos (conwayMaxwellPoissonMeasure_singleton_ne_zero hν0) n
  have hIci_le1 : (conwayMaxwellPoissonMeasure ν).real (Set.Ici n) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hlog2_nn : 0 ≤ Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) := by
    refine Real.log_nonneg ?_; rw [one_le_div hIci_pos]; linarith
  rw [birthDeathPLogSobolevNecTerm_id, birthDeathPLogSobolevTerm_def]
  calc C'' * (Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) /
          ((n : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ)
      = (C'' / (n : ℝ)) * Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) := by
          field_simp [hn_pos.ne', hlogn_pos.ne']
    _ ≤ (pLogSobolevKernel ν
            ((conwayMaxwellPoissonMeasure ν).real (Set.Ici (n - 1)) /
              (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)))⁻¹ *
          Real.log (2 / (conwayMaxwellPoissonMeasure ν).real (Set.Ici n)) :=
        mul_le_mul_of_nonneg_right (hinv_ge n (by omega)) hlog2_nn

/-- Failure of the critical `\nu`-log-Sobolev inequality for `\mu_\nu` (`\nu \in (0, 1)`). -/
theorem not_satisfiesBirthDeathPLogSobolev_conwayMaxwellPoissonMeasure
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (C : ℝ) :
    ¬ SatisfiesBirthDeathPLogSobolev (conwayMaxwellPoissonMeasure ν) ν C := by
  have : IsProbabilityMeasure (conwayMaxwellPoissonMeasure ν) :=
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hν0
  exact not_satisfiesBirthDeathPLogSobolev_of_tendsto_necTerm
    (conwayMaxwellPoissonMeasure_singleton_ne_zero hν0)
    ⟨hν0, hν1.le.trans one_le_two⟩ strictMono_id
    (tendsto_birthDeathPLogSobolevNecTerm_conwayMaxwellPoissonMeasure hν0 hν1) C

end SubcriticalAndCritical

/-! ### Main counterexample theorem (`C:main`) and negative resolution of Problem `Pr:MOS` -/

section MainCounterexample

/-- **Main counterexample theorem**: for every `p \in (0, 1)`, there exists a
fully supported probability measure `\mu` on `ℕ` that does not satisfy the birth–death
`p`-log-Sobolev inequality with any finite constant `C`, yet satisfies the birth–death
`q`-log-Sobolev inequality for every `q \in (0, p)`. -/
theorem exists_measure_not_satisfiesBirthDeathPLogSobolev_and_forall_lt
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ (∀ k : ℕ, μ {k} ≠ 0) ∧
      (∀ C : ℝ, ¬ SatisfiesBirthDeathPLogSobolev μ p C) ∧
      (∀ q : ℝ, q ∈ Set.Ioo 0 p → ∃ C > 0, SatisfiesBirthDeathPLogSobolev μ q C) := by
  refine ⟨conwayMaxwellPoissonMeasure p,
    isProbabilityMeasure_conwayMaxwellPoissonMeasure hp0,
    conwayMaxwellPoissonMeasure_singleton_ne_zero hp0,
    not_satisfiesBirthDeathPLogSobolev_conwayMaxwellPoissonMeasure hp0 hp1,
    fun q hq ↦ exists_satisfiesBirthDeathPLogSobolev_conwayMaxwellPoissonMeasure
      hq.1 hq.2 hp1.le⟩

/-- **Mossel–Oleszkiewicz–Sen interval problem**: asks whether there exists a
subset `I \subseteq (0, 1]` with nonempty interior and a constant `c > 0` depending only on `I`
such that `p`-LS(`C`) implies `q`-LS(`c C`) for all `p, q \in I`. -/
def MosselOleszkiewiczSenProblem : Prop :=
  ∃ S : Set ℝ, S ⊆ Set.Ioc 0 1 ∧ (interior S).Nonempty ∧
    ∃ c > 0, ∀ (μ : Measure ℕ) [IsProbabilityMeasure μ], (∀ k : ℕ, μ {k} ≠ 0) →
      ∀ p ∈ S, ∀ q ∈ S, ∀ C > 0,
        SatisfiesBirthDeathPLogSobolev μ p C →
          SatisfiesBirthDeathPLogSobolev μ q (c * C)

/-- **Negative answer to the Mossel–Oleszkiewicz–Sen interval problem**: no subset
`I \subseteq (0, 1]` with nonempty interior admits uniform equivalence between `p`-log-Sobolev
inequalities for `p, q \in I`. -/
theorem not_mosselOleszkiewiczSenProblem : ¬ MosselOleszkiewiczSenProblem := by
  rintro ⟨S, hS_sub, ⟨x, hx_int⟩, c, hc_pos, huniv⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
  obtain ⟨r, hr_pos, hball⟩ := hx_int
  have hx_mem : x ∈ Set.Ioc 0 1 := hS_sub (hball (Metric.mem_ball_self hr_pos))
  set δ : ℝ := min (x / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith [hx_mem.1]) (by linarith)
  have hδ_lt_r : δ < r := (min_le_right _ _).trans_lt (by linarith)
  set p : ℝ := x - δ / 2
  set q : ℝ := x - δ
  have hp_ball : p ∈ Metric.ball x r := by
    dsimp only [p]
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith), neg_sub]
    linarith
  have hq_ball : q ∈ Metric.ball x r := by
    dsimp only [q]
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith), neg_sub]
    linarith
  have hp0 : 0 < p := by
    have : δ ≤ x / 2 := min_le_left _ _
    dsimp only [p]; linarith
  have hp1 : p < 1 := by
    have : x ≤ 1 := hx_mem.2
    dsimp only [p]; linarith
  have hq0 : 0 < q := by
    have : δ ≤ x / 2 := min_le_left _ _
    dsimp only [q]; linarith
  have hqp : q < p := by dsimp only [q, p]; linarith
  obtain ⟨μ, hprob, hsupp, hnot_p, hall_q⟩ :=
    exists_measure_not_satisfiesBirthDeathPLogSobolev_and_forall_lt hp0 hp1
  obtain ⟨C, hC_pos, hLS_q⟩ := hall_q q ⟨hq0, hqp⟩
  have : IsProbabilityMeasure μ := hprob
  exact hnot_p (c * C) (huniv μ hsupp q (hball hq_ball) p (hball hp_ball) C hC_pos hLS_q)

end MainCounterexample

end Papers.arxiv_2309_01263

end

