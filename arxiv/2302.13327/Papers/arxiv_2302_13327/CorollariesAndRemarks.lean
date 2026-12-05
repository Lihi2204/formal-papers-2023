module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Log-Concavity of Infinite Product and Infinite Sum Generating Functions", arXiv:2302.13327
   (v1), https://arxiv.org/abs/2302.13327v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2302_13327.Defs
public import Papers.arxiv_2302_13327.GeneratingSeries
public import Papers.arxiv_2302_13327.Specializations
public import Papers.arxiv_2302_13327.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollaries, Remarks, and Open Challenges

This module derives Corollaries 1.2 and 1.3 of Heim and Neuhauser for the specializations
$\psi_d(n) = n^d$ and $\sigma_d(n) = \sum_{\ell \mid n} \ell^d$, verifies the convergence
radius bound $1 / 3 < (3 - \sqrt{5}) / 2$, root property $1 - r / (1 - r)^2 = 0$, and general
radius versions for $0 < r < (3 - \sqrt{5}) / 2$, witnesses the Abstract's $n \equiv 2 \pmod 3$
and $n \equiv 1 \pmod 3$ discrepancies for $q^{\psi_d}$ and $q^{\sigma_d}$, proves Section 3's
$n = 2$ identity, exact exception sets $E^{q^{\psi_0}} = E^{q^{\psi_1}} = \{1\}$, and concrete
exception $10 \in E^{q^{\sigma_5}}$, defines the open challenges from Section 3 (together with
`challenge1ExplicitSet_imp_finite`), and establishes joint non-vacuity of `hauptsatzneu` on both
`sigmaSeq` and `psiSeq` under standard Lean axioms.

## Main declarations

- Corollary 1.2 (`psiSeq`): `thresholdD_psiSeq_zero_eq_thresholdPsi`,
  `corollary_1_2_div_lt_one_iff`, `corollary_1_2_mem_exceptionSet_iff`,
  `corollary_1_2_isLogConcaveAt_iff`.
- Radius remark and Corollary 1.3 (`sigmaSeq`): `one_third_lt_three_sub_sqrt_five_div_two`,
  `three_sub_sqrt_five_div_two_root`, `thresholdD_sigmaSeq_zero_eq_thresholdSigma`,
  `corollary_1_3_div_lt_one_iff`, `corollary_1_3_mem_exceptionSet_iff`,
  `corollary_1_3_isLogConcaveAt_iff`, `corollary_1_3_of_lt_radius`,
  `corollary_1_3_isLogConcaveAt_of_lt_radius`.
- Abstract discrepancy witnesses: `erratum_abstract_mod_two_psi`,
  `erratum_abstract_mod_two_sigma`, `erratum_abstract_mod_one_psi`,
  `erratum_abstract_mod_one_sigma`.
- Section 3 remarks and computations: `geomCoeff_logConcaveDiscr_two`,
  `logConcaveDiscr_geomCoeff_two`, `isLogConcaveAt_geomCoeff_psiSeq_two`,
  `two_not_mem_exceptionSet_geomCoeff_psiSeq`, `isLogConcaveAt_geomCoeff_sigmaSeq_two`,
  `two_not_mem_exceptionSet_geomCoeff_sigmaSeq`, `exceptionSet_geomCoeff_psiSeq_zero`,
  `exceptionSet_geomCoeff_psiSeq_one`, `geomCoeff_sigmaSeq_five_discriminant_ten_lt_zero`,
  `ten_mem_exceptionSet_geomCoeff_sigmaSeq_five`.
- Open challenges and non-vacuity: `Challenge1FiniteExceptions`, `Challenge1ExplicitSet`,
  `challenge1ExplicitSet_imp_finite`, `Challenge2InfinitelyManyPsiTwo`,
  `Challenge3InfinitelyManySigma`, `hauptsatzneu_joint_nonvacuity`,
  `hauptsatzneu_psiSeq_joint_nonvacuity`.

## Source correspondence

- `main.tex`:
  - Abstract (`main.tex:163-165`) vs. Theorem 1.1 (`main.tex:567`): `erratum_abstract_mod_two_psi`,
    `erratum_abstract_mod_two_sigma`, `erratum_abstract_mod_one_psi`,
    `erratum_abstract_mod_one_sigma`.
  - Section 1.3, Corollary 1.2 (`main.tex:571-636`): `thresholdD_psiSeq_zero_eq_thresholdPsi`,
    `corollary_1_2_div_lt_one_iff`, `corollary_1_2_mem_exceptionSet_iff`,
    `corollary_1_2_isLogConcaveAt_iff`.
  - Section 1.3, Corollary 1.3 (`main.tex:639-736`): `one_third_lt_three_sub_sqrt_five_div_two`,
    `three_sub_sqrt_five_div_two_root`, `thresholdD_sigmaSeq_zero_eq_thresholdSigma`,
    `corollary_1_3_div_lt_one_iff`, `corollary_1_3_mem_exceptionSet_iff`,
    `corollary_1_3_isLogConcaveAt_iff`, `corollary_1_3_of_lt_radius`,
    `corollary_1_3_isLogConcaveAt_of_lt_radius`.
  - Section 3, Final Remarks and Challenges 1–3 (`main.tex:1126-1172`): `n = 2` identities,
    `exceptionSet_geomCoeff_psiSeq_zero`, `exceptionSet_geomCoeff_psiSeq_one`,
    `ten_mem_exceptionSet_geomCoeff_sigmaSeq_five`, `Challenge1FiniteExceptions`,
    `Challenge1ExplicitSet`, `challenge1ExplicitSet_imp_finite`, `Challenge2InfinitelyManyPsiTwo`,
    `Challenge3InfinitelyManySigma`.

## Formalization notes

In `main.tex:163-165` (`arXiv:2302.13327v1`), the Abstract
summarizes the $n \equiv 2 \pmod 3$ and $n \equiv 1 \pmod 3$ regimes by stating that when
$n \equiv 2 \pmod 3$, the coefficients are not log-concave for almost all $d$ in both the
exponential and geometric cases, and that when $n \equiv 1 \pmod 3$, the log-concavity property
flips for almost all $d$. In the body of the paper, Theorem 1.1 (`main.tex:567`) and
Corollaries 1.2–1.3 (`main.tex:624-635`, `main.tex:722-735`) establish that in the geometric case
$q^{\psi_d}$ and $q^{\sigma_d}$ are strictly log-concave at $n \equiv 2 \pmod 3$ for all
$d > D^\psi(n)$ and $d > D^\sigma(n)$ (`erratum_abstract_mod_two_psi`,
`erratum_abstract_mod_two_sigma`), whereas at $n \equiv 1 \pmod 3$ they fail to be log-concave for
all $d > D^\psi(n)$ and $d > D^\sigma(n)$ (`erratum_abstract_mod_one_psi`,
`erratum_abstract_mod_one_sigma`).
-/

public section

namespace Papers.arxiv_2302_13327

/-! ### 1. Corollary 1.2 (`psiSeq`) -/

/-- For $\psi_0(n) = 1$ and $r = 1 / 2$, `thresholdD (psiSeq 0) (1 / 2)` coincides with
`thresholdPsi`. -/
theorem thresholdD_psiSeq_zero_eq_thresholdPsi (n : ℕ) :
    thresholdD (psiSeq 0) (1 / 2) n = thresholdPsi n := by
  have hlog : Real.logb (9 / 8) (1 / 2 : ℝ) = -Real.logb (9 / 8) 2 := by
    rw [one_div, Real.logb_inv]
  by_cases h5 : n = 5
  · subst h5
    rw [thresholdD_five, thresholdPsi_five, geomCoeff_psiSeq_zero (by decide),
      geomCoeff_psiSeq_zero (by decide)]
    norm_num
  · have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [thresholdD_of_mod_zero _ _ h0, thresholdPsi_of_mod_zero h0, hlog]
      ring
    · rw [thresholdD_of_mod_one _ _ h1, thresholdPsi_of_mod_one h1, hlog]
      ring
    · rw [thresholdD_of_mod_two_ne_five _ _ h2 h5, thresholdPsi_of_mod_two_ne_five h2 h5, hlog]
      ring

/-- Corollary 1.2 (ratio form): for $n \ge 3$ and $d > D^\psi(n)$,
$(q^{\psi_d}(n))^2 / (q^{\psi_d}(n - 1) q^{\psi_d}(n + 1)) < 1 \iff n \equiv 1 \pmod 3$. -/
theorem corollary_1_2_div_lt_one_iff {n d : ℕ} (hn : 3 ≤ n) (hd : thresholdPsi n < (d : ℝ)) :
    geomCoeff (psiSeq d) n ^ 2 /
        (geomCoeff (psiSeq d) (n - 1) * geomCoeff (psiSeq d) (n + 1)) < 1 ↔
      n % 3 = 1 := by
  have hd' : thresholdD (psiSeq 0) (1 / 2) n < (d : ℝ) := by
    rwa [thresholdD_psiSeq_zero_eq_thresholdPsi]
  exact hauptsatzneu_div_lt_one_iff (fun d' n' hn' ↦ psiSeq_pos d' hn') psiSeq_one
    (fun d' n' _ ↦ psiSeq_satisfies_bedingung d' n') (by norm_num)
    (fun n' hn' ↦ geomCoeff_psiSeq_zero_le hn') hn hd'

/-- Corollary 1.2 (exception-set form): for $n \ge 3$ and $d > D^\psi(n)$,
$n \in E^{q^{\psi_d}} \iff n \equiv 1 \pmod 3$. -/
theorem corollary_1_2_mem_exceptionSet_iff {n d : ℕ} (hn : 3 ≤ n)
    (hd : thresholdPsi n < (d : ℝ)) :
    n ∈ exceptionSet (geomCoeff (psiSeq d)) ↔ n % 3 = 1 := by
  have hd' : thresholdD (psiSeq 0) (1 / 2) n < (d : ℝ) := by
    rwa [thresholdD_psiSeq_zero_eq_thresholdPsi]
  exact hauptsatzneu_mem_exceptionSet_iff (fun d' n' hn' ↦ psiSeq_pos d' hn') psiSeq_one
    (fun d' n' _ ↦ psiSeq_satisfies_bedingung d' n') (by norm_num)
    (fun n' hn' ↦ geomCoeff_psiSeq_zero_le hn') hn hd'

/-- Corollary 1.2 (log-concavity form): for $n \ge 3$ and $d > D^\psi(n)$, $q^{\psi_d}$ is
log-concave at $n$ if and only if $n \not\equiv 1 \pmod 3$. -/
theorem corollary_1_2_isLogConcaveAt_iff {n d : ℕ} (hn : 3 ≤ n) (hd : thresholdPsi n < (d : ℝ)) :
    IsLogConcaveAt (geomCoeff (psiSeq d)) n ↔ n % 3 ≠ 1 := by
  have hd' : thresholdD (psiSeq 0) (1 / 2) n < (d : ℝ) := by
    rwa [thresholdD_psiSeq_zero_eq_thresholdPsi]
  exact hauptsatzneu_isLogConcaveAt_iff (fun d' n' hn' ↦ psiSeq_pos d' hn') psiSeq_one
    (fun d' n' _ ↦ psiSeq_satisfies_bedingung d' n') (by norm_num)
    (fun n' hn' ↦ geomCoeff_psiSeq_zero_le hn') hn hd'

/-! ### 2. Radius Bound Remark and Corollary 1.3 (`sigmaSeq`) -/

/-- The radius of convergence $(3 - \sqrt{5}) / 2$ of $(1 - t / (1 - t)^2)^{-1}$ satisfies
$1 / 3 < (3 - \sqrt{5}) / 2$. -/
theorem one_third_lt_three_sub_sqrt_five_div_two : (1 / 3 : ℝ) < (3 - Real.sqrt 5) / 2 := by
  have hsqrt : Real.sqrt 5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- The radius $(3 - \sqrt{5}) / 2$ satisfies $(3 - \sqrt{5}) / 2 < 1$. -/
theorem three_sub_sqrt_five_div_two_lt_one : (3 - Real.sqrt 5) / 2 < 1 := by
  have hsqrt : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The radius $r = (3 - \sqrt{5}) / 2$ is a root of the denominator $1 - r / (1 - r)^2 = 0$
determining the pole of $(1 - t / (1 - t)^2)^{-1}$. -/
theorem three_sub_sqrt_five_div_two_root :
    1 - ((3 - Real.sqrt 5) / 2) / (1 - (3 - Real.sqrt 5) / 2) ^ 2 = 0 := by
  set r : ℝ := (3 - Real.sqrt 5) / 2
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr three_sub_sqrt_five_div_two_lt_one.ne'
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad : (1 - r) ^ 2 - r = 0 := by
    calc (1 - r) ^ 2 - r
        = (Real.sqrt 5 ^ 2 - 5) / 4 := by dsimp [r]; ring
      _ = 0 := by rw [hsq]; ring
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq (pow_ne_zero 2 hden)]
  linarith [hquad]

/-- For $\sigma_0(n) = d(n)$ and $r = 1 / 3$, `thresholdD (sigmaSeq 0) (1 / 3)` coincides with
`thresholdSigma`. -/
theorem thresholdD_sigmaSeq_zero_eq_thresholdSigma (n : ℕ) :
    thresholdD (sigmaSeq 0) (1 / 3) n = thresholdSigma n := by
  have hlog : Real.logb (9 / 8) (1 / 3 : ℝ) = -Real.logb (9 / 8) 3 := by
    rw [one_div, Real.logb_inv]
  by_cases h5 : n = 5
  · subst h5
    rcases geomCoeff_sigmaSeq_zero_small with ⟨_, _, _, _, hq4, _, hq6⟩
    rw [thresholdD_five, thresholdSigma_five, hq4, hq6]
    norm_num
  · have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [thresholdD_of_mod_zero _ _ h0, thresholdSigma_of_mod_zero h0, hlog]
      ring
    · rw [thresholdD_of_mod_one _ _ h1, thresholdSigma_of_mod_one h1, hlog]
      ring
    · rw [thresholdD_of_mod_two_ne_five _ _ h2 h5, thresholdSigma_of_mod_two_ne_five h2 h5, hlog]
      ring

/-- Corollary 1.3 (ratio form): for $n \ge 3$ and $d > D^\sigma(n)$,
$(q^{\sigma_d}(n))^2 / (q^{\sigma_d}(n - 1) q^{\sigma_d}(n + 1)) < 1 \iff n \equiv 1 \pmod 3$. -/
theorem corollary_1_3_div_lt_one_iff {n d : ℕ} (hn : 3 ≤ n) (hd : thresholdSigma n < (d : ℝ)) :
    geomCoeff (sigmaSeq d) n ^ 2 /
        (geomCoeff (sigmaSeq d) (n - 1) * geomCoeff (sigmaSeq d) (n + 1)) < 1 ↔
      n % 3 = 1 := by
  have hd' : thresholdD (sigmaSeq 0) (1 / 3) n < (d : ℝ) := by
    rwa [thresholdD_sigmaSeq_zero_eq_thresholdSigma]
  exact hauptsatzneu_div_lt_one_iff (fun d' n' hn' ↦ sigmaSeq_pos d' hn') sigmaSeq_one
    (fun d' n' hn' ↦ sigmaSeq_satisfies_bedingung d' hn') (by norm_num)
    (fun n' _ ↦ geomCoeff_sigmaSeq_zero_le n') hn hd'

/-- Corollary 1.3 (exception-set form): for $n \ge 3$ and $d > D^\sigma(n)$,
$n \in E^{q^{\sigma_d}} \iff n \equiv 1 \pmod 3$. -/
theorem corollary_1_3_mem_exceptionSet_iff {n d : ℕ} (hn : 3 ≤ n)
    (hd : thresholdSigma n < (d : ℝ)) :
    n ∈ exceptionSet (geomCoeff (sigmaSeq d)) ↔ n % 3 = 1 := by
  have hd' : thresholdD (sigmaSeq 0) (1 / 3) n < (d : ℝ) := by
    rwa [thresholdD_sigmaSeq_zero_eq_thresholdSigma]
  exact hauptsatzneu_mem_exceptionSet_iff (fun d' n' hn' ↦ sigmaSeq_pos d' hn') sigmaSeq_one
    (fun d' n' hn' ↦ sigmaSeq_satisfies_bedingung d' hn') (by norm_num)
    (fun n' _ ↦ geomCoeff_sigmaSeq_zero_le n') hn hd'

/-- Corollary 1.3 (log-concavity form): for $n \ge 3$ and $d > D^\sigma(n)$, $q^{\sigma_d}$ is
log-concave at $n$ if and only if $n \not\equiv 1 \pmod 3$. -/
theorem corollary_1_3_isLogConcaveAt_iff {n d : ℕ} (hn : 3 ≤ n)
    (hd : thresholdSigma n < (d : ℝ)) :
    IsLogConcaveAt (geomCoeff (sigmaSeq d)) n ↔ n % 3 ≠ 1 := by
  have hd' : thresholdD (sigmaSeq 0) (1 / 3) n < (d : ℝ) := by
    rwa [thresholdD_sigmaSeq_zero_eq_thresholdSigma]
  exact hauptsatzneu_isLogConcaveAt_iff (fun d' n' hn' ↦ sigmaSeq_pos d' hn') sigmaSeq_one
    (fun d' n' hn' ↦ sigmaSeq_satisfies_bedingung d' hn') (by norm_num)
    (fun n' _ ↦ geomCoeff_sigmaSeq_zero_le n') hn hd'

/-- General-radius form of Corollary 1.3 (ratio form): for any $0 < r < (3 - \sqrt{5}) / 2$,
$n \ge 3$, and $d > D^{\sigma_0}(r, n)$,
$(q^{\sigma_d}(n))^2 / (q^{\sigma_d}(n - 1) q^{\sigma_d}(n + 1)) < 1 \iff n \equiv 1 \pmod 3$. -/
theorem corollary_1_3_of_lt_radius {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : r < (3 - Real.sqrt 5) / 2) {n d : ℕ} (hn : 3 ≤ n)
    (hd : thresholdD (sigmaSeq 0) r n < (d : ℝ)) :
    geomCoeff (sigmaSeq d) n ^ 2 /
        (geomCoeff (sigmaSeq d) (n - 1) * geomCoeff (sigmaSeq d) (n + 1)) < 1 ↔
      n % 3 = 1 :=
  hauptsatzneu_div_lt_one_iff (fun d' _ hn' ↦ sigmaSeq_pos d' hn') sigmaSeq_one
    (fun d' _ hn' ↦ sigmaSeq_satisfies_bedingung d' hn') hr_pos
    (fun n' _ ↦ geomCoeff_sigmaSeq_zero_le_of_lt_radius hr_pos hr_lt n') hn hd

/-- General-radius form of Corollary 1.3 (log-concavity form): for any
$0 < r < (3 - \sqrt{5}) / 2$, $n \ge 3$, and $d > D^{\sigma_0}(r, n)$, $q^{\sigma_d}$ is
log-concave at $n$ if and only if $n \not\equiv 1 \pmod 3$. -/
theorem corollary_1_3_isLogConcaveAt_of_lt_radius {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : r < (3 - Real.sqrt 5) / 2) {n d : ℕ} (hn : 3 ≤ n)
    (hd : thresholdD (sigmaSeq 0) r n < (d : ℝ)) :
    IsLogConcaveAt (geomCoeff (sigmaSeq d)) n ↔ n % 3 ≠ 1 :=
  hauptsatzneu_isLogConcaveAt_iff (fun d' _ hn' ↦ sigmaSeq_pos d' hn') sigmaSeq_one
    (fun d' _ hn' ↦ sigmaSeq_satisfies_bedingung d' hn') hr_pos
    (fun n' _ ↦ geomCoeff_sigmaSeq_zero_le_of_lt_radius hr_pos hr_lt n') hn hd

/-! ### 3. Abstract Discrepancy Witnesses for $n \equiv 2 \pmod 3$ and $n \equiv 1 \pmod 3$ -/

/-- Witness refuting the Abstract's $n \equiv 2 \pmod 3$ non-log-concavity claim for
$q^{\psi_d}$: for every $n \ge 3$ with $n \equiv 2 \pmod 3$, $q^{\psi_d}$ is log-concave at $n$
for all $d > D^\psi(n)$. -/
theorem erratum_abstract_mod_two_psi {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2) :
    ∃ D : ℝ, ∀ d : ℕ, D < (d : ℝ) → IsLogConcaveAt (geomCoeff (psiSeq d)) n :=
  ⟨thresholdPsi n, fun _ hd ↦ (corollary_1_2_isLogConcaveAt_iff hn hd).mpr (by omega)⟩

/-- Witness refuting the Abstract's $n \equiv 2 \pmod 3$ non-log-concavity claim for
$q^{\sigma_d}$: for every $n \ge 3$ with $n \equiv 2 \pmod 3$, $q^{\sigma_d}$ is log-concave at
$n$ for all $d > D^\sigma(n)$. -/
theorem erratum_abstract_mod_two_sigma {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2) :
    ∃ D : ℝ, ∀ d : ℕ, D < (d : ℝ) → IsLogConcaveAt (geomCoeff (sigmaSeq d)) n :=
  ⟨thresholdSigma n, fun _ hd ↦ (corollary_1_3_isLogConcaveAt_iff hn hd).mpr (by omega)⟩

/-- Witness refuting the Abstract's $n \equiv 1 \pmod 3$ log-concavity-flip claim for
$q^{\psi_d}$: for every $n \ge 3$ with $n \equiv 1 \pmod 3$, $q^{\psi_d}$ fails to be log-concave
at $n$ for all $d > D^\psi(n)$. -/
theorem erratum_abstract_mod_one_psi {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 1) :
    ∃ D : ℝ, ∀ d : ℕ, D < (d : ℝ) → ¬ IsLogConcaveAt (geomCoeff (psiSeq d)) n :=
  ⟨thresholdPsi n, fun _ hd hlc ↦ (corollary_1_2_isLogConcaveAt_iff hn hd).mp hlc hmod⟩

/-- Witness refuting the Abstract's $n \equiv 1 \pmod 3$ log-concavity-flip claim for
$q^{\sigma_d}$: for every $n \ge 3$ with $n \equiv 1 \pmod 3$, $q^{\sigma_d}$ fails to be
log-concave at $n$ for all $d > D^\sigma(n)$. -/
theorem erratum_abstract_mod_one_sigma {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 1) :
    ∃ D : ℝ, ∀ d : ℕ, D < (d : ℝ) → ¬ IsLogConcaveAt (geomCoeff (sigmaSeq d)) n :=
  ⟨thresholdSigma n, fun _ hd hlc ↦ (corollary_1_3_isLogConcaveAt_iff hn hd).mp hlc hmod⟩

/-! ### 4. Section 3 `n = 2` Identity and Exception-Freeness -/

/-- For any sequence $g$ with $g(1) = 1$,
$(q^g(2))^2 - q^g(1) q^g(3) = (g(2))^2 - g(3)$. -/
theorem geomCoeff_logConcaveDiscr_two {g : ℕ → ℝ} (hg1 : g 1 = 1) :
    geomCoeff g 2 ^ 2 - geomCoeff g 1 * geomCoeff g 3 = g 2 ^ 2 - g 3 := by
  rw [geomCoeff_two, geomCoeff_one, geomCoeff_three, hg1]
  ring

/-- Discriminant form of the $n = 2$ identity when $g(1) = 1$:
`logConcaveDiscr (geomCoeff g) 2 = g 2 ^ 2 - g 3`. -/
theorem logConcaveDiscr_geomCoeff_two {g : ℕ → ℝ} (hg1 : g 1 = 1) :
    logConcaveDiscr (geomCoeff g) 2 = g 2 ^ 2 - g 3 := by
  rw [logConcaveDiscr_of_one_le _ (by decide : 1 ≤ 2),
    show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) + 1 = 3 by rfl]
  exact geomCoeff_logConcaveDiscr_two hg1

/-- For every $d \ge 0$, $q^{\psi_d}$ is log-concave at $n = 2$. -/
theorem isLogConcaveAt_geomCoeff_psiSeq_two (d : ℕ) :
    IsLogConcaveAt (geomCoeff (psiSeq d)) 2 := by
  rw [← logConcaveDiscr_nonneg_iff (by decide : 1 ≤ 2),
    logConcaveDiscr_geomCoeff_two (psiSeq_one d)]
  simp only [psiSeq_apply, Nat.cast_ofNat, sub_nonneg]
  rw [← pow_mul, mul_comm d 2, pow_mul]
  norm_num
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) d

/-- Index $n = 2$ is never an exception for $q^{\psi_d}$. -/
theorem two_not_mem_exceptionSet_geomCoeff_psiSeq (d : ℕ) :
    2 ∉ exceptionSet (geomCoeff (psiSeq d)) := by
  rw [mem_exceptionSet_iff]
  exact (isLogConcaveAt_geomCoeff_psiSeq_two d).not_isStrictLogConvexAt

/-- For every $d \ge 0$, $q^{\sigma_d}$ is log-concave at $n = 2$. -/
theorem isLogConcaveAt_geomCoeff_sigmaSeq_two (d : ℕ) :
    IsLogConcaveAt (geomCoeff (sigmaSeq d)) 2 := by
  have hs2 : sigmaSeq d 2 = 1 + (2 : ℝ) ^ d := by
    rw [sigmaSeq_apply, show (2 : ℕ).divisors = {1, 2} by decide]
    simp
  have hs3 : sigmaSeq d 3 = 1 + (3 : ℝ) ^ d := by
    rw [sigmaSeq_apply, show (3 : ℕ).divisors = {1, 3} by decide]
    simp
  rw [← logConcaveDiscr_nonneg_iff (by decide : 1 ≤ 2),
    logConcaveDiscr_geomCoeff_two (sigmaSeq_one d), hs2, hs3]
  have hpow : (3 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have hsq : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by
    rw [← pow_mul, mul_comm d 2, pow_mul]
    norm_num
  have h2_nonneg : 0 ≤ 2 * (2 : ℝ) ^ d := by positivity
  linarith [show (1 + (2 : ℝ) ^ d) ^ 2 - (1 + (3 : ℝ) ^ d) =
    2 * (2 : ℝ) ^ d + (((2 : ℝ) ^ d) ^ 2 - (3 : ℝ) ^ d) by ring]

/-- Index $n = 2$ is never an exception for $q^{\sigma_d}$. -/
theorem two_not_mem_exceptionSet_geomCoeff_sigmaSeq (d : ℕ) :
    2 ∉ exceptionSet (geomCoeff (sigmaSeq d)) := by
  rw [mem_exceptionSet_iff]
  exact (isLogConcaveAt_geomCoeff_sigmaSeq_two d).not_isStrictLogConvexAt

/-! ### 5. Section 3 Challenge 2 Exact Exception Sets -/

/-- Index $n = 1$ belongs to $E^{q^{\psi_0}}$. -/
theorem one_mem_exceptionSet_geomCoeff_psiSeq_zero :
    1 ∈ exceptionSet (geomCoeff (psiSeq 0)) := by
  rw [mem_exceptionSet_iff, isStrictLogConvexAt_iff]
  refine ⟨le_rfl, ?_⟩
  simp only [Nat.sub_self, geomCoeff_zero, Nat.reduceAdd, one_mul]
  rw [geomCoeff_psiSeq_zero (by decide), geomCoeff_psiSeq_zero (by decide)]
  norm_num

/-- For all $n \ge 2$, $q^{\psi_0}$ is log-concave at $n$ (with equality $q^{\psi_0}(n - 1)
q^{\psi_0}(n + 1) = (q^{\psi_0}(n))^2$). -/
theorem isLogConcaveAt_geomCoeff_psiSeq_zero {n : ℕ} (hn : 2 ≤ n) :
    IsLogConcaveAt (geomCoeff (psiSeq 0)) n := by
  rw [isLogConcaveAt_iff]
  refine ⟨by omega, ?_⟩
  rw [geomCoeff_psiSeq_zero (by omega), geomCoeff_psiSeq_zero (by omega),
    geomCoeff_psiSeq_zero (by omega), ← pow_add, ← pow_mul]
  have hexp : n - 1 - 1 + (n + 1 - 1) = (n - 1) * 2 := by omega
  rw [hexp]

/-- Challenge 2 proved identity: $E^{q^{\psi_0}} = \{1\}$. -/
theorem exceptionSet_geomCoeff_psiSeq_zero :
    exceptionSet (geomCoeff (psiSeq 0)) = {1} := by
  ext n
  rcases n with _ | _ | k
  · exact iff_of_false (zero_not_mem_exceptionSet _) (by decide)
  · exact iff_of_true one_mem_exceptionSet_geomCoeff_psiSeq_zero (by decide)
  · have hge2 : 2 ≤ k + 2 := by omega
    have hnot : k + 2 ∉ exceptionSet (geomCoeff (psiSeq 0)) := by
      rw [mem_exceptionSet_iff]
      exact (isLogConcaveAt_geomCoeff_psiSeq_zero hge2).not_isStrictLogConvexAt
    exact iff_of_false hnot (by simp)

/-- Index $n = 1$ belongs to $E^{q^{\psi_1}}$. -/
theorem one_mem_exceptionSet_geomCoeff_psiSeq_one :
    1 ∈ exceptionSet (geomCoeff (psiSeq 1)) := by
  rw [mem_exceptionSet_iff, isStrictLogConvexAt_iff]
  refine ⟨le_rfl, ?_⟩
  simp only [Nat.sub_self, geomCoeff_zero, geomCoeff_one, psiSeq_apply, Nat.cast_one, one_pow,
    Nat.reduceAdd, geomCoeff_two, Nat.cast_ofNat, pow_one]
  norm_num

/-- Challenge 2 proved identity: $E^{q^{\psi_1}} = \{1\}$. -/
theorem exceptionSet_geomCoeff_psiSeq_one :
    exceptionSet (geomCoeff (psiSeq 1)) = {1} := by
  ext n
  rcases n with _ | _ | k
  · exact iff_of_false (zero_not_mem_exceptionSet _) (by decide)
  · exact iff_of_true one_mem_exceptionSet_geomCoeff_psiSeq_one (by decide)
  · have hge2 : 2 ≤ k + 2 := by omega
    have hnot : k + 2 ∉ exceptionSet (geomCoeff (psiSeq 1)) := by
      rw [mem_exceptionSet_iff]
      exact (isStrictLogConcaveAt_geomCoeff_psiSeq_one hge2).isLogConcaveAt.not_isStrictLogConvexAt
    exact iff_of_false hnot (by simp)

/-! ### 6. Section 3 Challenge 3 Concrete Exception `10 ∈ E^{q^{\sigma_5}}` -/

private lemma sum_Icc_one_succ {f : ℕ → ℝ} {k : ℕ} :
    ∑ m ∈ Finset.Icc 1 (k + 1), f m = (∑ m ∈ Finset.Icc 1 k, f m) + f (k + 1) :=
  Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1) f

private lemma geomCoeff_sigmaSeq_five_small :
    geomCoeff (sigmaSeq 5) 0 = 1 ∧ geomCoeff (sigmaSeq 5) 1 = 1 ∧
      geomCoeff (sigmaSeq 5) 2 = 34 ∧ geomCoeff (sigmaSeq 5) 3 = 311 ∧
      geomCoeff (sigmaSeq 5) 4 = 2734 ∧ geomCoeff (sigmaSeq 5) 5 = 25476 ∧
      geomCoeff (sigmaSeq 5) 6 = 238698 ∧ geomCoeff (sigmaSeq 5) 7 = 2206373 ∧
      geomCoeff (sigmaSeq 5) 8 = 20485976 ∧ geomCoeff (sigmaSeq 5) 9 = 190181975 ∧
      geomCoeff (sigmaSeq 5) 10 = 1765069914 ∧ geomCoeff (sigmaSeq 5) 11 = 16381845013 := by
  have hs1 : sigmaSeq 5 1 = 1 := sigmaSeq_one 5
  have hs2 : sigmaSeq 5 2 = 33 := by
    rw [sigmaSeq_apply, show (2 : ℕ).divisors = {1, 2} by decide]; norm_num
  have hs3 : sigmaSeq 5 3 = 244 := by
    rw [sigmaSeq_apply, show (3 : ℕ).divisors = {1, 3} by decide]; norm_num
  have hs4 : sigmaSeq 5 4 = 1057 := by
    rw [sigmaSeq_apply, show (4 : ℕ).divisors = {1, 2, 4} by decide]; norm_num
  have hs5 : sigmaSeq 5 5 = 3126 := by
    rw [sigmaSeq_apply, show (5 : ℕ).divisors = {1, 5} by decide]; norm_num
  have hs6 : sigmaSeq 5 6 = 8052 := by
    rw [sigmaSeq_apply, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]; norm_num
  have hs7 : sigmaSeq 5 7 = 16808 := by
    rw [sigmaSeq_apply, show (7 : ℕ).divisors = {1, 7} by decide]; norm_num
  have hs8 : sigmaSeq 5 8 = 33825 := by
    rw [sigmaSeq_apply, show (8 : ℕ).divisors = {1, 2, 4, 8} by decide]; norm_num
  have hs9 : sigmaSeq 5 9 = 59293 := by
    rw [sigmaSeq_apply, show (9 : ℕ).divisors = {1, 3, 9} by decide]; norm_num
  have hs10 : sigmaSeq 5 10 = 103158 := by
    rw [sigmaSeq_apply, show (10 : ℕ).divisors = {1, 2, 5, 10} by decide]; norm_num
  have hs11 : sigmaSeq 5 11 = 161052 := by
    rw [sigmaSeq_apply, show (11 : ℕ).divisors = {1, 11} by decide]; norm_num
  have hq0 : geomCoeff (sigmaSeq 5) 0 = 1 := geomCoeff_zero _
  have hq1 : geomCoeff (sigmaSeq 5) 1 = 1 := by rw [geomCoeff_one, hs1]
  have hq2 : geomCoeff (sigmaSeq 5) 2 = 34 := by rw [geomCoeff_two, hs1, hs2]; norm_num
  have hq3 : geomCoeff (sigmaSeq 5) 3 = 311 := by
    rw [geomCoeff_three, hs1, hs2, hs3]; norm_num
  have hq4 : geomCoeff (sigmaSeq 5) 4 = 2734 := by
    rw [geomCoeff_succ]; simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hq3, hq2, hq1, hq0]; norm_num
  have hq5 : geomCoeff (sigmaSeq 5) 5 = 25476 := by
    rw [geomCoeff_succ]; simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hs5, hq4, hq3, hq2, hq1, hq0]; norm_num
  have hq6 : geomCoeff (sigmaSeq 5) 6 = 238698 := by
    rw [geomCoeff_succ]; simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hq5, hq4, hq3, hq2, hq1, hq0]; norm_num
  have hq7 : geomCoeff (sigmaSeq 5) 7 = 2206373 := by
    rw [geomCoeff_succ]; simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hq6, hq5, hq4, hq3, hq2, hq1, hq0]; norm_num
  have hq8 : geomCoeff (sigmaSeq 5) 8 = 20485976 := by
    rw [geomCoeff_succ]; simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hq7, hq6, hq5, hq4, hq3, hq2, hq1, hq0]; norm_num
  have hq9 : geomCoeff (sigmaSeq 5) 9 = 190181975 := by
    rw [geomCoeff_succ]; simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1, hq0]
    norm_num
  have hq10 : geomCoeff (sigmaSeq 5) 10 = 1765069914 := by
    rw [geomCoeff_succ]; simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hq9, hq8, hq7, hq6, hq5, hq4, hq3,
      hq2, hq1, hq0]
    norm_num
  have hq11 : geomCoeff (sigmaSeq 5) 11 = 16381845013 := by
    rw [geomCoeff_succ]; simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hq10, hq9, hq8, hq7, hq6, hq5,
      hq4, hq3, hq2, hq1, hq0]
    norm_num
  exact ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11⟩

/-- Challenge 3 concrete computation:
$(q^{\sigma_5}(10))^2 - q^{\sigma_5}(9) q^{\sigma_5}(11) < 0$. -/
theorem geomCoeff_sigmaSeq_five_discriminant_ten_lt_zero :
    geomCoeff (sigmaSeq 5) 10 ^ 2 -
      geomCoeff (sigmaSeq 5) 9 * geomCoeff (sigmaSeq 5) 11 < 0 := by
  rcases geomCoeff_sigmaSeq_five_small with
    ⟨_, _, _, _, _, _, _, _, _, hq9, hq10, hq11⟩
  rw [hq9, hq10, hq11]
  norm_num

/-- Challenge 3 concrete counterexample: $10 \in E^{q^{\sigma_5}}$. -/
theorem ten_mem_exceptionSet_geomCoeff_sigmaSeq_five :
    10 ∈ exceptionSet (geomCoeff (sigmaSeq 5)) := by
  rw [mem_exceptionSet_iff, isStrictLogConvexAt_iff]
  refine ⟨by decide, ?_⟩
  simpa [sub_neg] using geomCoeff_sigmaSeq_five_discriminant_ten_lt_zero

/-! ### 7. Section 3 Open Challenges and Joint Non-Vacuity -/

/-- Challenge 1 (finiteness part): the exception set $E^{p^{\sigma_0}}$ is finite. -/
def Challenge1FiniteExceptions : Prop :=
  (exceptionSet (expCoeff (sigmaSeq 0))).Finite

/-- Definitional equation for `Challenge1FiniteExceptions`. -/
lemma challenge1FiniteExceptions_def :
    Challenge1FiniteExceptions = (exceptionSet (expCoeff (sigmaSeq 0))).Finite := (rfl)

/-- Characterization of `Challenge1FiniteExceptions`. -/
@[simp]
lemma challenge1FiniteExceptions_iff :
    Challenge1FiniteExceptions ↔ (exceptionSet (expCoeff (sigmaSeq 0))).Finite := Iff.rfl

/-- Challenge 1 (explicit-set part):
$E^{p^{\sigma_0}} = \{2 k + 1 \mid 0 \le k \le 371\} \setminus \{717, 723, 729, 735, 741\}$. -/
def Challenge1ExplicitSet : Prop :=
  exceptionSet (expCoeff (sigmaSeq 0)) =
    {n | ∃ k ≤ 371, n = 2 * k + 1} \ {717, 723, 729, 735, 741}

/-- Definitional equation for `Challenge1ExplicitSet`. -/
lemma challenge1ExplicitSet_def :
    Challenge1ExplicitSet =
      (exceptionSet (expCoeff (sigmaSeq 0)) =
        {n | ∃ k ≤ 371, n = 2 * k + 1} \ {717, 723, 729, 735, 741}) := (rfl)

/-- Characterization of `Challenge1ExplicitSet`. -/
lemma challenge1ExplicitSet_iff :
    Challenge1ExplicitSet ↔
      exceptionSet (expCoeff (sigmaSeq 0)) =
        {n | ∃ k ≤ 371, n = 2 * k + 1} \ {717, 723, 729, 735, 741} := Iff.rfl

/-- The explicit-set formulation of Challenge 1 implies the finiteness formulation. -/
theorem challenge1ExplicitSet_imp_finite (h : Challenge1ExplicitSet) :
    Challenge1FiniteExceptions := by
  rw [challenge1FiniteExceptions_iff, challenge1ExplicitSet_iff.mp h]
  refine Set.Finite.sdiff ?_
  refine ((Set.finite_Iic 371).image (fun k ↦ 2 * k + 1)).subset ?_
  rintro n ⟨k, hk, rfl⟩
  exact ⟨k, hk, rfl⟩

/-- Challenge 2 (open part for $\psi_2$): both the exception set $E^{q^{\psi_2}}$ and the set
of positive non-exceptions are infinite. -/
def Challenge2InfinitelyManyPsiTwo : Prop :=
  (exceptionSet (geomCoeff (psiSeq 2))).Infinite ∧
    {n | 1 ≤ n ∧ n ∉ exceptionSet (geomCoeff (psiSeq 2))}.Infinite

/-- Definitional equation for `Challenge2InfinitelyManyPsiTwo`. -/
lemma challenge2InfinitelyManyPsiTwo_def :
    Challenge2InfinitelyManyPsiTwo =
      ((exceptionSet (geomCoeff (psiSeq 2))).Infinite ∧
        {n | 1 ≤ n ∧ n ∉ exceptionSet (geomCoeff (psiSeq 2))}.Infinite) := (rfl)

/-- Characterization of `Challenge2InfinitelyManyPsiTwo`. -/
@[simp]
lemma challenge2InfinitelyManyPsiTwo_iff :
    Challenge2InfinitelyManyPsiTwo ↔
      (exceptionSet (geomCoeff (psiSeq 2))).Infinite ∧
        {n | 1 ≤ n ∧ n ∉ exceptionSet (geomCoeff (psiSeq 2))}.Infinite := Iff.rfl

/-- Challenge 3 (general part): for every $d \ge 0$, the exception set $E^{q^{\sigma_d}}$ is
infinite. -/
def Challenge3InfinitelyManySigma : Prop :=
  ∀ d : ℕ, (exceptionSet (geomCoeff (sigmaSeq d))).Infinite

/-- Definitional equation for `Challenge3InfinitelyManySigma`. -/
lemma challenge3InfinitelyManySigma_def :
    Challenge3InfinitelyManySigma =
      (∀ d : ℕ, (exceptionSet (geomCoeff (sigmaSeq d))).Infinite) := (rfl)

/-- Characterization of `Challenge3InfinitelyManySigma`. -/
@[simp]
lemma challenge3InfinitelyManySigma_iff :
    Challenge3InfinitelyManySigma ↔
      ∀ d : ℕ, (exceptionSet (geomCoeff (sigmaSeq d))).Infinite := Iff.rfl

/-- Joint non-vacuity of Theorem 1.1 (`hauptsatzneu`) on the non-degenerate divisor-sum
weight family `sigmaSeq` and radius $r = 1 / 3$: every hypothesis of
`hauptsatzneu_div_lt_one_iff` is simultaneously satisfied, `sigmaSeq 2 2 ≠ (2 : ℝ) ^ 2`,
$(n, d) = (5, 71)$ witnesses the log-concave regime, and $(n, d) = (4, 70)$ witnesses the
strictly log-convex exception regime. -/
theorem hauptsatzneu_joint_nonvacuity :
    (∀ d n, 1 ≤ n → 0 < sigmaSeq d n) ∧
      (∀ d, sigmaSeq d 1 = 1) ∧
      (∀ d n, 1 ≤ n → 0 ≤ sigmaSeq d n - (n : ℝ) ^ d ∧
        sigmaSeq d n - (n : ℝ) ^ d ≤ (sigmaSeq 0 n - 1) * ((n : ℝ) - 1) ^ d) ∧
      (0 < (1 / 3 : ℝ) ∧
        ∀ n, 1 ≤ n → geomCoeff (sigmaSeq 0) n ≤ (1 / 3 : ℝ) ^ (-(n : ℤ))) ∧
      sigmaSeq 2 2 ≠ (2 : ℝ) ^ 2 ∧
      (thresholdD (sigmaSeq 0) (1 / 3) 5 < (71 : ℝ) ∧
        IsStrictLogConcaveAt (geomCoeff (sigmaSeq 71)) 5 ∧
        IsLogConcaveAt (geomCoeff (sigmaSeq 71)) 5) ∧
      (thresholdD (sigmaSeq 0) (1 / 3) 4 < (70 : ℝ) ∧
        4 ∈ exceptionSet (geomCoeff (sigmaSeq 70)) ∧
        geomCoeff (sigmaSeq 70) 4 ^ 2 /
          (geomCoeff (sigmaSeq 70) 3 * geomCoeff (sigmaSeq 70) 5) < 1) := by
  have hpos : ∀ d n, 1 ≤ n → 0 < sigmaSeq d n := fun d n hn ↦ sigmaSeq_pos d hn
  have hg1 : ∀ d, sigmaSeq d 1 = 1 := sigmaSeq_one
  have hcond : ∀ d n, 1 ≤ n → 0 ≤ sigmaSeq d n - (n : ℝ) ^ d ∧
      sigmaSeq d n - (n : ℝ) ^ d ≤ (sigmaSeq 0 n - 1) * ((n : ℝ) - 1) ^ d :=
    fun d n hn ↦ sigmaSeq_satisfies_bedingung d hn
  have hr_pos : (0 : ℝ) < 1 / 3 := by norm_num
  have hr_bound : ∀ n, 1 ≤ n → geomCoeff (sigmaSeq 0) n ≤ (1 / 3 : ℝ) ^ (-(n : ℤ)) :=
    fun n _ ↦ geomCoeff_sigmaSeq_zero_le n
  have hne : sigmaSeq 2 2 ≠ (2 : ℝ) ^ 2 := by
    rw [sigmaSeq_apply, show (2 : ℕ).divisors = {1, 2} by decide]
    norm_num
  have hd5 : thresholdD (sigmaSeq 0) (1 / 3) 5 < (71 : ℝ) := by
    rw [thresholdD_sigmaSeq_zero_eq_thresholdSigma, thresholdSigma_five,
      show (71 : ℝ) = ((71 : ℕ) : ℝ) by norm_num,
      Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num), Real.rpow_natCast]
    norm_num
  have hlc5 : IsStrictLogConcaveAt (geomCoeff (sigmaSeq 71)) 5 :=
    hauptsatzneu_isStrictLogConcaveAt_of_mod_ne_one hpos hg1 hcond hr_pos hr_bound
      (by decide) hd5 (by decide)
  have hd4 : thresholdD (sigmaSeq 0) (1 / 3) 4 < (70 : ℝ) := by
    rw [thresholdD_sigmaSeq_zero_eq_thresholdSigma,
      thresholdSigma_of_mod_one (by decide : 4 % 3 = 1)]
    norm_num
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, ← Real.logb_pow,
      ← Real.logb_div (by norm_num) (by norm_num),
      show (70 : ℝ) = ((70 : ℕ) : ℝ) by norm_num,
      Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num), Real.rpow_natCast]
    norm_num
  have hexc4 : 4 ∈ exceptionSet (geomCoeff (sigmaSeq 70)) :=
    (hauptsatzneu_mem_exceptionSet_iff hpos hg1 hcond hr_pos hr_bound (by decide) hd4).mpr
      (by decide)
  have hdiv4 : geomCoeff (sigmaSeq 70) 4 ^ 2 /
      (geomCoeff (sigmaSeq 70) 3 * geomCoeff (sigmaSeq 70) 5) < 1 :=
    (hauptsatzneu_div_lt_one_iff hpos hg1 hcond hr_pos hr_bound (by decide) hd4).mpr
      (by decide)
  exact ⟨hpos, hg1, hcond, ⟨hr_pos, hr_bound⟩, hne, ⟨hd5, hlc5, hlc5.isLogConcaveAt⟩,
    ⟨hd4, hexc4, hdiv4⟩⟩

/-- Joint non-vacuity of Theorem 1.1 (`hauptsatzneu`) on the power weight family `psiSeq` and
radius $r = 1 / 2$, exhibiting concrete witnesses $(n, d) = (5, 53)$ in the log-concave regime
and $(n, d) = (4, 42)$ in the strictly log-convex exception regime. -/
theorem hauptsatzneu_psiSeq_joint_nonvacuity :
    (∀ d n, 1 ≤ n → 0 < psiSeq d n) ∧
      (∀ d, psiSeq d 1 = 1) ∧
      (∀ d n, 1 ≤ n → 0 ≤ psiSeq d n - (n : ℝ) ^ d ∧
        psiSeq d n - (n : ℝ) ^ d ≤ (psiSeq 0 n - 1) * ((n : ℝ) - 1) ^ d) ∧
      (0 < (1 / 2 : ℝ) ∧
        ∀ n, 1 ≤ n → geomCoeff (psiSeq 0) n ≤ (1 / 2 : ℝ) ^ (-(n : ℤ))) ∧
      (thresholdD (psiSeq 0) (1 / 2) 5 < (53 : ℝ) ∧
        IsStrictLogConcaveAt (geomCoeff (psiSeq 53)) 5 ∧
        IsLogConcaveAt (geomCoeff (psiSeq 53)) 5) ∧
      (thresholdD (psiSeq 0) (1 / 2) 4 < (42 : ℝ) ∧
        4 ∈ exceptionSet (geomCoeff (psiSeq 42)) ∧
        geomCoeff (psiSeq 42) 4 ^ 2 /
          (geomCoeff (psiSeq 42) 3 * geomCoeff (psiSeq 42) 5) < 1) := by
  have hpos : ∀ d n, 1 ≤ n → 0 < psiSeq d n := fun d n hn ↦ psiSeq_pos d hn
  have hg1 : ∀ d, psiSeq d 1 = 1 := psiSeq_one
  have hcond : ∀ d n, 1 ≤ n → 0 ≤ psiSeq d n - (n : ℝ) ^ d ∧
      psiSeq d n - (n : ℝ) ^ d ≤ (psiSeq 0 n - 1) * ((n : ℝ) - 1) ^ d :=
    fun d n _ ↦ psiSeq_satisfies_bedingung d n
  have hr_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hr_bound : ∀ n, 1 ≤ n → geomCoeff (psiSeq 0) n ≤ (1 / 2 : ℝ) ^ (-(n : ℤ)) :=
    fun n hn ↦ geomCoeff_psiSeq_zero_le hn
  have hd5 : thresholdD (psiSeq 0) (1 / 2) 5 < (53 : ℝ) := by
    rw [thresholdD_psiSeq_zero_eq_thresholdPsi, thresholdPsi_five,
      show (53 : ℝ) = ((53 : ℕ) : ℝ) by norm_num,
      Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num), Real.rpow_natCast]
    norm_num
  have hlc5 : IsStrictLogConcaveAt (geomCoeff (psiSeq 53)) 5 :=
    hauptsatzneu_isStrictLogConcaveAt_of_mod_ne_one hpos hg1 hcond hr_pos hr_bound
      (by decide) hd5 (by decide)
  have hd4 : thresholdD (psiSeq 0) (1 / 2) 4 < (42 : ℝ) := by
    rw [thresholdD_psiSeq_zero_eq_thresholdPsi, thresholdPsi_of_mod_one (by decide : 4 % 3 = 1)]
    norm_num
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, ← Real.logb_pow,
      ← Real.logb_mul (by norm_num) (by norm_num),
      ← Real.logb_div (by norm_num) (by norm_num),
      show (42 : ℝ) = ((42 : ℕ) : ℝ) by norm_num,
      Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num), Real.rpow_natCast]
    norm_num
  have hexc4 : 4 ∈ exceptionSet (geomCoeff (psiSeq 42)) :=
    (hauptsatzneu_mem_exceptionSet_iff hpos hg1 hcond hr_pos hr_bound (by decide) hd4).mpr
      (by decide)
  have hdiv4 : geomCoeff (psiSeq 42) 4 ^ 2 /
      (geomCoeff (psiSeq 42) 3 * geomCoeff (psiSeq 42) 5) < 1 :=
    (hauptsatzneu_div_lt_one_iff hpos hg1 hcond hr_pos hr_bound (by decide) hd4).mpr
      (by decide)
  exact ⟨hpos, hg1, hcond, ⟨hr_pos, hr_bound⟩, ⟨hd5, hlc5, hlc5.isLogConcaveAt⟩,
    ⟨hd4, hexc4, hdiv4⟩⟩

end Papers.arxiv_2302_13327
