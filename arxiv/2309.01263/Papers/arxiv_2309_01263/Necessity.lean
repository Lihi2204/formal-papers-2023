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

public import PaperLib.Probability.Concentration.PLogSobolev.BirthDeath

import PaperLib.Probability.Concentration.DiscreteHardy.Miclo
import PaperLib.Probability.Concentration.DiscreteHardy.Tails
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Necessary Condition and Diagnostic Functional for Birth–Death `p`-Log-Sobolev Inequalities

This module formalizes the one-step diagnostic functional `\hat{C}`, the block necessary-condition
sequence `\beta_n`, the necessary condition for birth–death `p`-log-Sobolev inequalities on `ℕ`,
and the comparison remark showing that the necessary-condition divergence implies `\hat{C} = \infty`
whenever the birth–death Poincaré inequality holds.

## Main declarations

* `Papers.arxiv_2309_01263.birthDeathPLogSobolevTerm`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevTerm_def`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevTerm_zero`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevTerm_pos`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevTerm_nonneg`: one-step diagnostic quantity
  `[H_p(μ([n - 1, ∞)) / μ([n, ∞)))]⁻¹ log(2 / μ([n, ∞)))`.
* `Papers.arxiv_2309_01263.birthDeathPLogSobolevHatConst`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevHatConst_def`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevHatConst_le_iff`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevHatConst_le_ofReal_iff`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevHatConst_lt_top_iff`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevTerm_le_toReal_hatConst`: extended `[0, ∞]`-valued
  diagnostic supremum `\hat{C} = \sup_{n \ge 1} birthDeathPLogSobolevTerm μ p n`.
* `Papers.arxiv_2309_01263.birthDeathPLogSobolevNecTerm`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevNecTerm_def`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevNecTerm_zero`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevNecTerm_id`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevNecTerm_pos`: block diagnostic term `\beta_n`
  along a sequence `τ : ℕ → ℕ`.
* `Papers.arxiv_2309_01263.not_satisfiesBirthDeathPLogSobolev_of_tendsto_necTerm`: necessary
  condition for birth–death `p`-log-Sobolev inequalities (`p ∈ (0, 2]`): if `\beta_n → ∞` along some
  strictly increasing sequence `τ`, then `μ` violates birth–death `p`-LS(`C`) for every `C : ℝ`.
* `Papers.arxiv_2309_01263.birthDeathPLogSobolevHatConst_eq_top_iff_exists_strictMono_tendsto`,
  `Papers.arxiv_2309_01263.one_div_one_add_muckenhouptMicloConst_mul_le_inv_pLogSobolevKernel`,
  `Papers.arxiv_2309_01263.exists_pos_inv_pLogSobolevKernel_ge_of_satisfiesBirthDeathPoincare`,
  `Papers.arxiv_2309_01263.one_div_one_add_muckenhouptMicloConst_mul_necTerm_le_term`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevHatConst_eq_top_of_tendsto_necTerm`:
  characterization of `\hat{C} = ∞` via diverging subsequences, Poincaré kernel-comparison
  inequality, and the implication `\beta_n → ∞ ⇒ \hat{C} = ∞`.
* `Papers.arxiv_2309_01263.tendsto_birthDeathPLogSobolevNecTerm_geometricMeasure`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevHatConst_geometricMeasure`,
  `Papers.arxiv_2309_01263.birthDeathPLogSobolevHatConst_twoPointNatMeasure_lt_top`:
  `[Nontrivial]` active and separation witnesses on `ProbabilityTheory.geometricMeasure` and
  `ProbabilityTheory.twoPointNatMeasure`.

## Source correspondence

- `p-logSobolev.tex`:
  `\label{eq:main_condition}`, `\label{T:main}` (necessary condition;
  formalized at its natural generality `p ∈ (0, 2]` via Mossel–Oleszkiewicz–Sen monotonicity),
  and the remark following `\label{T:main}` (lines 372–409).

## Formalization Notes

None. (In the proof of the necessary condition, the source writes `0 = τ_0 < τ_1 < …` while the
statement allows any strictly increasing sequence `τ_0 < τ_1 < …`; replacing `τ 0` by `0` leaves
`\beta_n` unchanged for all `n ≥ 2` and is carried out explicitly in the proof.)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_01263

/-! ### Diagnostic functional `\hat{C}` and block sequence `\beta_n` -/

section DiagnosticFunctional

private lemma measureReal_Ici_lt_of_lt {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {a b : ℕ} (hab : a < b) :
    μ.real (Set.Ici b) < μ.real (Set.Ici a) := by
  have hsplit := measureReal_Ici_eq_add_singleton μ a
  have hmono : μ.real (Set.Ici b) ≤ μ.real (Set.Ici (a + 1)) :=
    measureReal_mono (Set.Ici_subset_Ici.mpr hab)
  linarith [measureReal_singleton_pos hsupp a]

private lemma measureReal_Ici_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    μ.real (Set.Ici n) ≤ 1 :=
  (measureReal_mono (Set.subset_univ (Set.Ici n))).trans_eq probReal_univ

private lemma log_two_div_measureReal_Ici_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (n : ℕ) :
    0 < Real.log (2 / μ.real (Set.Ici n)) := by
  have hpos : 0 < μ.real (Set.Ici n) := measureReal_Ici_pos hsupp n
  have hle1 : μ.real (Set.Ici n) ≤ 1 := measureReal_Ici_le_one μ n
  refine Real.log_pos ?_
  rw [one_lt_div hpos]
  linarith

/-- One-step diagnostic quantity
`[H_p(μ([n - 1, ∞)) / μ([n, ∞)))]⁻¹ * log(2 / μ([n, ∞)))` for a measure `μ` on `ℕ`, exponent `p`,
and index `n : ℕ`. -/
def birthDeathPLogSobolevTerm (μ : Measure ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (pLogSobolevKernel p (μ.real (Set.Ici (n - 1)) / μ.real (Set.Ici n)))⁻¹ *
    Real.log (2 / μ.real (Set.Ici n))

/-- Explicit defining formula for `ProbabilityTheory.birthDeathPLogSobolevTerm`. -/
theorem birthDeathPLogSobolevTerm_def (μ : Measure ℕ) (p : ℝ) (n : ℕ) :
    birthDeathPLogSobolevTerm μ p n =
      (pLogSobolevKernel p (μ.real (Set.Ici (n - 1)) / μ.real (Set.Ici n)))⁻¹ *
        Real.log (2 / μ.real (Set.Ici n)) := by rfl

@[simp, grind =]
theorem birthDeathPLogSobolevTerm_zero (μ : Measure ℕ) (p : ℝ) :
    birthDeathPLogSobolevTerm μ p 0 = 0 := by
  rw [birthDeathPLogSobolevTerm_def, Nat.zero_sub]
  by_cases h0 : μ.real (Set.Ici 0) = 0
  · rw [h0]; simp
  · rw [div_self h0]; simp

/-- For a fully supported probability measure `μ` on `ℕ`, `p ∈ (0, 2]`, and `n ≥ 1`, the one-step
diagnostic quantity `ProbabilityTheory.birthDeathPLogSobolevTerm` is strictly positive. -/
theorem birthDeathPLogSobolevTerm_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {p : ℝ} (hp : p ∈ Set.Ioc 0 2) {n : ℕ} (hn : 1 ≤ n) :
    0 < birthDeathPLogSobolevTerm μ p n := by
  rw [birthDeathPLogSobolevTerm_def]
  have hlt : μ.real (Set.Ici n) < μ.real (Set.Ici (n - 1)) :=
    measureReal_Ici_lt_of_lt hsupp (by omega)
  have hratio : 1 < μ.real (Set.Ici (n - 1)) / μ.real (Set.Ici n) :=
    (one_lt_div (measureReal_Ici_pos hsupp n)).mpr hlt
  have hker : 0 < pLogSobolevKernel p (μ.real (Set.Ici (n - 1)) / μ.real (Set.Ici n)) :=
    pLogSobolevKernel_pos_of_ne_one hp (zero_lt_one.trans hratio) hratio.ne'
  exact mul_pos (inv_pos.mpr hker) (log_two_div_measureReal_Ici_pos hsupp n)

/-- For a fully supported probability measure `μ` on `ℕ` and `p ∈ (0, 2]`,
`ProbabilityTheory.birthDeathPLogSobolevTerm` is nonnegative for every `n : ℕ`. -/
theorem birthDeathPLogSobolevTerm_nonneg {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {p : ℝ} (hp : p ∈ Set.Ioc 0 2) (n : ℕ) :
    0 ≤ birthDeathPLogSobolevTerm μ p n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (birthDeathPLogSobolevTerm_pos hsupp hp (Nat.pos_of_ne_zero hn)).le

/-- Extended `[0, ∞]`-valued diagnostic supremum
`\hat{C} = \sup_{n \ge 1} [H_p(μ([n - 1, ∞)) / μ([n, ∞)))]⁻¹ log(2 / μ([n, ∞)))`. -/
def birthDeathPLogSobolevHatConst (μ : Measure ℕ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (birthDeathPLogSobolevTerm μ p n.1)

/-- Explicit defining formula for `ProbabilityTheory.birthDeathPLogSobolevHatConst`. -/
theorem birthDeathPLogSobolevHatConst_def (μ : Measure ℕ) (p : ℝ) :
    birthDeathPLogSobolevHatConst μ p =
      ⨆ n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (birthDeathPLogSobolevTerm μ p n.1) := by rfl

/-- Upper-bound characterization of `ProbabilityTheory.birthDeathPLogSobolevHatConst`. -/
theorem birthDeathPLogSobolevHatConst_le_iff {μ : Measure ℕ} {p : ℝ} {c : ℝ≥0∞} :
    birthDeathPLogSobolevHatConst μ p ≤ c ↔
      ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (birthDeathPLogSobolevTerm μ p n) ≤ c := by
  rw [birthDeathPLogSobolevHatConst_def, iSup_le_iff, Subtype.forall]

/-- Real upper-bound characterization of `ProbabilityTheory.birthDeathPLogSobolevHatConst` for
nonnegative `B : ℝ`. -/
theorem birthDeathPLogSobolevHatConst_le_ofReal_iff {μ : Measure ℕ} {p B : ℝ} (hB : 0 ≤ B) :
    birthDeathPLogSobolevHatConst μ p ≤ ENNReal.ofReal B ↔
      ∀ n : ℕ, 1 ≤ n → birthDeathPLogSobolevTerm μ p n ≤ B := by
  rw [birthDeathPLogSobolevHatConst_le_iff]
  simp only [ENNReal.ofReal_le_ofReal_iff hB]

/-- Finiteness characterization of `ProbabilityTheory.birthDeathPLogSobolevHatConst`:
`\hat{C} < ∞` if and only if the one-step diagnostic terms are uniformly bounded above for
`n ≥ 1`. -/
theorem birthDeathPLogSobolevHatConst_lt_top_iff {μ : Measure ℕ} {p : ℝ} :
    birthDeathPLogSobolevHatConst μ p < ⊤ ↔
      ∃ B : ℝ, ∀ n ≥ 1, birthDeathPLogSobolevTerm μ p n ≤ B := by
  constructor
  · intro hfin
    refine ⟨(birthDeathPLogSobolevHatConst μ p).toReal, ?_⟩
    have hle : birthDeathPLogSobolevHatConst μ p ≤
        ENNReal.ofReal (birthDeathPLogSobolevHatConst μ p).toReal :=
      (ENNReal.ofReal_toReal hfin.ne).ge
    exact (birthDeathPLogSobolevHatConst_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  · rintro ⟨B, hB⟩
    have hle : birthDeathPLogSobolevHatConst μ p ≤ ENNReal.ofReal (max B 0) :=
      (birthDeathPLogSobolevHatConst_le_ofReal_iff (le_max_right B 0)).mpr
        fun n hn ↦ (hB n hn).trans (le_max_left B 0)
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- When `ProbabilityTheory.birthDeathPLogSobolevHatConst` is finite, its real value bounds every
one-step diagnostic term with `n ≥ 1`. -/
theorem birthDeathPLogSobolevTerm_le_toReal_hatConst {μ : Measure ℕ} {p : ℝ}
    (hfin : birthDeathPLogSobolevHatConst μ p < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    birthDeathPLogSobolevTerm μ p n ≤ (birthDeathPLogSobolevHatConst μ p).toReal :=
  ((birthDeathPLogSobolevHatConst_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (ENNReal.ofReal_toReal hfin.ne).ge) n hn

/-- Block diagnostic term
`[H_p(μ([τ(n - 1), ∞)) / μ([τ(n), ∞)))]⁻¹ * (μ([τ(n - 1), ∞)) / μ([τ(n) - 1, ∞))) *`
`log(2 / μ([τ(n), ∞)))` along a sequence `τ : ℕ → ℕ`. -/
def birthDeathPLogSobolevNecTerm (μ : Measure ℕ) (p : ℝ) (τ : ℕ → ℕ) (n : ℕ) : ℝ :=
  (pLogSobolevKernel p (μ.real (Set.Ici (τ (n - 1))) / μ.real (Set.Ici (τ n))))⁻¹ *
    (μ.real (Set.Ici (τ (n - 1))) / μ.real (Set.Ici (τ n - 1))) *
    Real.log (2 / μ.real (Set.Ici (τ n)))

/-- Explicit defining formula for `ProbabilityTheory.birthDeathPLogSobolevNecTerm`. -/
theorem birthDeathPLogSobolevNecTerm_def (μ : Measure ℕ) (p : ℝ) (τ : ℕ → ℕ) (n : ℕ) :
    birthDeathPLogSobolevNecTerm μ p τ n =
      (pLogSobolevKernel p (μ.real (Set.Ici (τ (n - 1))) / μ.real (Set.Ici (τ n))))⁻¹ *
        (μ.real (Set.Ici (τ (n - 1))) / μ.real (Set.Ici (τ n - 1))) *
        Real.log (2 / μ.real (Set.Ici (τ n))) := by rfl

@[simp, grind =]
theorem birthDeathPLogSobolevNecTerm_zero (μ : Measure ℕ) (p : ℝ) (τ : ℕ → ℕ) :
    birthDeathPLogSobolevNecTerm μ p τ 0 = 0 := by
  rw [birthDeathPLogSobolevNecTerm_def, Nat.zero_sub]
  by_cases h0 : μ.real (Set.Ici (τ 0)) = 0
  · simp [h0]
  · simp [div_self h0]

@[simp, grind =]
theorem birthDeathPLogSobolevNecTerm_id (μ : Measure ℕ) [IsFiniteMeasure μ] (p : ℝ) (n : ℕ) :
    birthDeathPLogSobolevNecTerm μ p id n = birthDeathPLogSobolevTerm μ p n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [birthDeathPLogSobolevNecTerm_def, birthDeathPLogSobolevTerm_def]
    simp only [id_eq]
    by_cases h0 : μ.real (Set.Ici (n - 1)) = 0
    · have hn0 : μ.real (Set.Ici n) = 0 :=
        le_antisymm ((measureReal_mono (Set.Ici_subset_Ici.mpr (Nat.sub_le n 1))).trans_eq h0)
          measureReal_nonneg
      simp [hn0]
    · rw [div_self h0, mul_one]

/-- For a fully supported probability measure `μ` on `ℕ`, `p ∈ (0, 2]`, a strictly increasing
sequence `τ : ℕ → ℕ`, and `n ≥ 1`, `ProbabilityTheory.birthDeathPLogSobolevNecTerm` is strictly
positive. -/
theorem birthDeathPLogSobolevNecTerm_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {p : ℝ} (hp : p ∈ Set.Ioc 0 2) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < birthDeathPLogSobolevNecTerm μ p τ n := by
  rw [birthDeathPLogSobolevNecTerm_def]
  have hτlt : τ (n - 1) < τ n := hτ (by omega)
  have hlt : μ.real (Set.Ici (τ n)) < μ.real (Set.Ici (τ (n - 1))) :=
    measureReal_Ici_lt_of_lt hsupp hτlt
  have hratio : 1 < μ.real (Set.Ici (τ (n - 1))) / μ.real (Set.Ici (τ n)) :=
    (one_lt_div (measureReal_Ici_pos hsupp (τ n))).mpr hlt
  have hker : 0 < pLogSobolevKernel p (μ.real (Set.Ici (τ (n - 1))) / μ.real (Set.Ici (τ n))) :=
    pLogSobolevKernel_pos_of_ne_one hp (zero_lt_one.trans hratio) hratio.ne'
  have hmid : 0 < μ.real (Set.Ici (τ (n - 1))) / μ.real (Set.Ici (τ n - 1)) :=
    div_pos (measureReal_Ici_pos hsupp _) (measureReal_Ici_pos hsupp _)
  exact mul_pos (mul_pos (inv_pos.mpr hker) hmid) (log_two_div_measureReal_Ici_pos hsupp (τ n))

end DiagnosticFunctional

/-! ### Necessary condition for birth–death `p`-log-Sobolev inequalities -/

section NecessaryCondition

private def blockStepFun (τ : ℕ → ℕ) (a : ℕ → ℝ) (M l : ℕ) : ℝ :=
  (∑ k ∈ Finset.range M, (Set.Ico (τ k) (τ (k + 1))).indicator (fun _ ↦ a k) l) +
    (Set.Ici (τ M)).indicator (fun _ ↦ a M) l

private lemma exists_mem_Ico_of_lt_strictMono {τ : ℕ → ℕ} (hτ : StrictMono τ) (hτ0 : τ 0 = 0) :
    ∀ {M l : ℕ}, l < τ M → ∃ k < M, l ∈ Set.Ico (τ k) (τ (k + 1))
  | 0, l, hl => by rw [hτ0] at hl; omega
  | M + 1, l, hl => by
    rcases lt_or_ge l (τ M) with hlt | hge
    · obtain ⟨k, hk, hmem⟩ := exists_mem_Ico_of_lt_strictMono hτ hτ0 hlt
      exact ⟨k, by omega, hmem⟩
    · exact ⟨M, Nat.lt_succ_self M, ⟨hge, hl⟩⟩

private lemma sum_range_strictMono {τ : ℕ → ℕ} (hτ : StrictMono τ) (hτ0 : τ 0 = 0)
    (g : ℕ → ℝ) :
    ∀ M : ℕ, ∑ l ∈ Finset.range (τ M), g l =
      ∑ k ∈ Finset.range M, ∑ l ∈ Finset.Ico (τ k) (τ (k + 1)), g l
  | 0 => by simp [hτ0]
  | M + 1 => by
    rw [Finset.sum_range_succ, ← sum_range_strictMono hτ hτ0 g M, Finset.range_eq_Ico,
      Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hτ (Nat.lt_succ_self M)).le]

private lemma blockStepFun_of_mem_Ico {τ : ℕ → ℕ} (hτ : StrictMono τ) (a : ℕ → ℝ) {M k l : ℕ}
    (hk : k < M) (hl : l ∈ Set.Ico (τ k) (τ (k + 1))) :
    blockStepFun τ a M l = a k := by
  have hnot_tail : l ∉ Set.Ici (τ M) := by
    simp only [Set.mem_Ici, not_le]
    exact lt_of_lt_of_le hl.2 (hτ.monotone (Nat.succ_le_of_lt hk))
  rw [blockStepFun, Set.indicator_of_notMem hnot_tail, add_zero]
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hl _
  · intro j _ hjk
    have hnot : l ∉ Set.Ico (τ j) (τ (j + 1)) := by
      rintro ⟨hj1, hj2⟩
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : τ (j + 1) ≤ τ k := hτ.monotone (Nat.succ_le_of_lt hlt)
        have hl1 : τ k ≤ l := hl.1
        omega
      · have hle : τ (k + 1) ≤ τ j := hτ.monotone (Nat.succ_le_of_lt hgt)
        have hl2 : l < τ (k + 1) := hl.2
        omega
    exact Set.indicator_of_notMem hnot _
  · intro hk_not
    exact absurd (Finset.mem_range.mpr hk) hk_not

private lemma blockStepFun_of_ge {τ : ℕ → ℕ} (hτ : StrictMono τ) (a : ℕ → ℝ) {M l : ℕ}
    (hl : τ M ≤ l) :
    blockStepFun τ a M l = a M := by
  rw [blockStepFun, Set.indicator_of_mem (Set.mem_Ici.mpr hl)]
  have hzero : ∑ k ∈ Finset.range M, (Set.Ico (τ k) (τ (k + 1))).indicator (fun _ ↦ a k) l = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot : l ∉ Set.Ico (τ k) (τ (k + 1)) := by
      rintro ⟨_, hk2⟩
      have hle : τ (k + 1) ≤ τ M := hτ.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      omega
    exact Set.indicator_of_notMem hnot _
  rw [hzero, zero_add]

private lemma blockStepFun_at_tau {τ : ℕ → ℕ} (hτ : StrictMono τ) (a : ℕ → ℝ) {M k : ℕ}
    (hk : k ≤ M) :
    blockStepFun τ a M (τ k) = a k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact blockStepFun_of_ge hτ a le_rfl
  · exact blockStepFun_of_mem_Ico hτ a hlt ⟨le_rfl, hτ (Nat.lt_succ_self k)⟩

private lemma comp_blockStepFun {τ : ℕ → ℕ} (hτ : StrictMono τ) (hτ0 : τ 0 = 0)
    (a : ℕ → ℝ) (φ : ℝ → ℝ) (M l : ℕ) :
    φ (blockStepFun τ a M l) = blockStepFun τ (φ ∘ a) M l := by
  rcases lt_or_ge l (τ M) with hlt | hge
  · obtain ⟨k, hk, hmem⟩ := exists_mem_Ico_of_lt_strictMono hτ hτ0 hlt
    rw [blockStepFun_of_mem_Ico hτ a hk hmem, blockStepFun_of_mem_Ico hτ (φ ∘ a) hk hmem,
      Function.comp_apply]
  · rw [blockStepFun_of_ge hτ a hge, blockStepFun_of_ge hτ (φ ∘ a) hge, Function.comp_apply]

private lemma integral_blockStepFun (μ : Measure ℕ) [IsFiniteMeasure μ] (τ : ℕ → ℕ)
    (a : ℕ → ℝ) (M : ℕ) :
    ∫ l, blockStepFun τ a M l ∂μ =
      (∑ k ∈ Finset.range M, μ.real (Set.Ico (τ k) (τ (k + 1))) * a k) +
        μ.real (Set.Ici (τ M)) * a M := by
  have hint_term (k : ℕ) :
      Integrable ((Set.Ico (τ k) (τ (k + 1))).indicator (fun _ ↦ a k)) μ :=
    (integrable_const (a k)).indicator MeasurableSet.of_discrete
  have hint_tail : Integrable ((Set.Ici (τ M)).indicator (fun _ ↦ a M)) μ :=
    (integrable_const (a M)).indicator MeasurableSet.of_discrete
  have hsum_all : ∀ N : ℕ,
      Integrable (fun l ↦ ∑ k ∈ Finset.range N,
        (Set.Ico (τ k) (τ (k + 1))).indicator (fun _ ↦ a k) l) μ ∧
      ∫ l, (∑ k ∈ Finset.range N,
        (Set.Ico (τ k) (τ (k + 1))).indicator (fun _ ↦ a k) l) ∂μ =
        ∑ k ∈ Finset.range N, μ.real (Set.Ico (τ k) (τ (k + 1))) * a k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      refine ⟨ih.1.add (hint_term N), ?_⟩
      rw [integral_add ih.1 (hint_term N), ih.2,
        integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul]
  dsimp only [blockStepFun]
  rw [integral_add (hsum_all M).1 hint_tail, (hsum_all M).2,
    integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul]

private lemma one_le_necTestFun {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {τ : ℕ → ℕ} (hτ : StrictMono τ) (hτ0 : τ 0 = 0) (M l : ℕ) :
    1 ≤ blockStepFun τ (fun k ↦ (μ.real (Set.Ici (τ k)))⁻¹) M l := by
  have hinv (k : ℕ) : 1 ≤ (μ.real (Set.Ici (τ k)))⁻¹ :=
    one_le_inv₀ (measureReal_Ici_pos hsupp (τ k)) |>.mpr (measureReal_Ici_le_one μ (τ k))
  rcases lt_or_ge l (τ M) with hlt | hge
  · obtain ⟨k, hk, hmem⟩ := exists_mem_Ico_of_lt_strictMono hτ hτ0 hlt
    rw [blockStepFun_of_mem_Ico hτ _ hk hmem]; exact hinv k
  · rw [blockStepFun_of_ge hτ _ hge]; exact hinv M

private lemma integral_necTestFun_bounds {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {τ : ℕ → ℕ} (hτ : StrictMono τ) (hτ0 : τ 0 = 0) (M : ℕ) :
    let f := blockStepFun τ (fun k ↦ (μ.real (Set.Ici (τ k)))⁻¹) M
    1 ≤ ∫ l, f l ∂μ ∧ ∫ l, f l ∂μ ≤ (M : ℝ) + 1 := by
  intro f
  have hfj : HasFiniteJumps f :=
    hasFiniteJumps_iff.mpr ⟨τ M, fun l hl ↦ by
      dsimp only [f]
      rw [blockStepFun_of_ge hτ _ hl, blockStepFun_of_ge hτ _ le_rfl]⟩
  constructor
  · exact (by simp : (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂μ).trans_le
      (integral_mono (integrable_const 1) hfj.integrable (one_le_necTestFun hsupp hτ hτ0 M))
  · rw [integral_blockStepFun]
    have htail : μ.real (Set.Ici (τ M)) * (μ.real (Set.Ici (τ M)))⁻¹ = 1 :=
      mul_inv_cancel₀ (measureReal_Ici_pos hsupp (τ M)).ne'
    have hsum : ∑ k ∈ Finset.range M,
        μ.real (Set.Ico (τ k) (τ (k + 1))) * (μ.real (Set.Ici (τ k)))⁻¹ ≤ (M : ℝ) := by
      calc ∑ k ∈ Finset.range M,
            μ.real (Set.Ico (τ k) (τ (k + 1))) * (μ.real (Set.Ici (τ k)))⁻¹
          ≤ ∑ _k ∈ Finset.range M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [← div_eq_mul_inv, div_le_one (measureReal_Ici_pos hsupp (τ k))]
            exact measureReal_mono Set.Ico_subset_Ici_self
        _ = (M : ℝ) := by simp
    linarith

private lemma entropy_necTestFun_ge {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤) {τ : ℕ → ℕ}
    (hτ : StrictMono τ) (hτ0 : τ 0 = 0) {M : ℕ} (hM : 1 ≤ M) :
    let f := blockStepFun τ (fun k ↦ (μ.real (Set.Ici (τ k)))⁻¹) M
    (1 + (muckenhouptMicloConst μ).toReal)⁻¹ *
        ∑ k ∈ Finset.Ico 1 (M + 1), Real.log (1 / μ.real (Set.Ici (τ k))) -
      ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) ≤ μ.entropy f := by
  intro f
  set Cμ : ℝ := (muckenhouptMicloConst μ).toReal
  have h1C_ge : 1 ≤ 1 + Cμ := by linarith [ENNReal.toReal_nonneg (a := muckenhouptMicloConst μ)]
  have h1C_inv_le : (1 + Cμ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1C_ge
  have hlog_nn (k : ℕ) : 0 ≤ Real.log (1 / μ.real (Set.Ici (τ k))) :=
    Real.log_nonneg ((one_le_div (measureReal_Ici_pos hsupp (τ k))).mpr
      (measureReal_Ici_le_one μ (τ k)))
  have hlog_int :
      (1 + Cμ)⁻¹ * ∑ k ∈ Finset.Ico 1 (M + 1), Real.log (1 / μ.real (Set.Ici (τ k))) ≤
        ∫ l, f l * Real.log (f l) ∂μ := by
    have hcomp : (fun l ↦ f l * Real.log (f l)) =
        blockStepFun τ (fun k ↦ (μ.real (Set.Ici (τ k)))⁻¹ *
          Real.log ((μ.real (Set.Ici (τ k)))⁻¹)) M :=
      funext fun l ↦ comp_blockStepFun hτ hτ0 _ (fun x ↦ x * Real.log x) M l
    rw [hcomp, integral_blockStepFun, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M)]
    have hterm0 : μ.real (Set.Ico (τ 0) (τ 1)) *
        ((μ.real (Set.Ici (τ 0)))⁻¹ * Real.log ((μ.real (Set.Ici (τ 0)))⁻¹)) = 0 := by
      have huniv : Set.Ici (τ 0) = Set.univ := by rw [hτ0]; ext l; simp
      rw [huniv, probReal_univ, inv_one, Real.log_one, mul_zero, mul_zero]
    have htail : μ.real (Set.Ici (τ M)) *
        ((μ.real (Set.Ici (τ M)))⁻¹ * Real.log ((μ.real (Set.Ici (τ M)))⁻¹)) =
        Real.log (1 / μ.real (Set.Ici (τ M))) := by
      rw [← mul_assoc, mul_inv_cancel₀ (measureReal_Ici_pos hsupp (τ M)).ne', one_mul, one_div]
    rw [hterm0, zero_add, htail, Finset.sum_Ico_succ_top hM, mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
    · have hrel := inv_one_add_toReal_muckenhouptMicloConst_le_measureReal_Ico_div_Ici
        hsupp hC (hτ (Nat.lt_succ_self k))
      have heq : μ.real (Set.Ico (τ k) (τ (k + 1))) *
          ((μ.real (Set.Ici (τ k)))⁻¹ * Real.log ((μ.real (Set.Ici (τ k)))⁻¹)) =
          (μ.real (Set.Ico (τ k) (τ (k + 1))) / μ.real (Set.Ici (τ k))) *
            Real.log (1 / μ.real (Set.Ici (τ k))) := by
        rw [div_eq_mul_inv, one_div, mul_assoc]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hrel (hlog_nn k)
    · exact (mul_le_mul_of_nonneg_right h1C_inv_le (hlog_nn M)).trans_eq (one_mul _)
  obtain ⟨hI_ge, hI_le⟩ := integral_necTestFun_bounds hsupp hτ hτ0 M
  have hI_pos : 0 < ∫ l, f l ∂μ := zero_lt_one.trans_le hI_ge
  have hIlog_le : (∫ l, f l ∂μ) * Real.log (∫ l, f l ∂μ) ≤
      ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) :=
    mul_le_mul hI_le (Real.log_le_log hI_pos hI_le) (Real.log_nonneg hI_ge) (by positivity)
  rw [Measure.entropy_def]
  linarith

private lemma birthDeathPEnergy_necTestFun_le {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {p : ℝ} (hp : p ∈ Set.Ioc 0 2) {τ : ℕ → ℕ}
    (hτ : StrictMono τ) (hτ0 : τ 0 = 0) (M : ℕ) :
    let f := blockStepFun τ (fun k ↦ (μ.real (Set.Ici (τ k)))⁻¹) M
    birthDeathPEnergy μ p f ≤
      ∑ j ∈ Finset.Ico 1 (M + 1),
        (birthDeathPLogSobolevNecTerm μ p τ j)⁻¹ * Real.log (2 / μ.real (Set.Ici (τ j))) := by
  intro f
  have hconst : ∀ l ≥ τ M, f l = f (τ M) := fun l hl ↦ by
    dsimp only [f]
    rw [blockStepFun_of_ge hτ _ hl, blockStepFun_of_ge hτ _ le_rfl]
  rw [birthDeathPEnergy_eq_sum_range_of_eq_on_Ici μ p hconst, sum_range_strictMono hτ hτ0 _ M]
  have hblock (k : ℕ) (hk : k ∈ Finset.range M) :
      ∑ l ∈ Finset.Ico (τ k) (τ (k + 1)), pLogSobolevBivar p (f l) (f (l + 1)) * μ.real {l} ≤
        (birthDeathPLogSobolevNecTerm μ p τ (k + 1))⁻¹ *
          Real.log (2 / μ.real (Set.Ici (τ (k + 1)))) := by
    have hkM : k < M := Finset.mem_range.mp hk
    have hτlt : τ k < τ (k + 1) := hτ (Nat.lt_succ_self k)
    have hsub1 : τ (k + 1) - 1 + 1 = τ (k + 1) := Nat.sub_add_cancel (by omega)
    have hmem_last : τ (k + 1) - 1 ∈ Finset.Ico (τ k) (τ (k + 1)) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (τ (k + 1) - 1)]
    · have hf1 : f (τ (k + 1) - 1) = (μ.real (Set.Ici (τ k)))⁻¹ :=
        blockStepFun_of_mem_Ico hτ _ hkM (Finset.mem_Ico.mp hmem_last)
      have hf2 : f (τ (k + 1) - 1 + 1) = (μ.real (Set.Ici (τ (k + 1))))⁻¹ := by
        rw [hsub1]; exact blockStepFun_at_tau hτ _ (Nat.succ_le_of_lt hkM)
      rw [hf1, hf2, pLogSobolevBivar_def]
      have hdiv : (μ.real (Set.Ici (τ (k + 1))))⁻¹ / (μ.real (Set.Ici (τ k)))⁻¹ =
          μ.real (Set.Ici (τ k)) / μ.real (Set.Ici (τ (k + 1))) := by
        rw [inv_div_inv]
      rw [hdiv]
      have htk_pos : 0 < μ.real (Set.Ici (τ k)) := measureReal_Ici_pos hsupp (τ k)
      have htk1_pos : 0 < μ.real (Set.Ici (τ (k + 1))) := measureReal_Ici_pos hsupp (τ (k + 1))
      have htm_pos : 0 < μ.real (Set.Ici (τ (k + 1) - 1)) := measureReal_Ici_pos hsupp _
      have hker_pos : 0 < pLogSobolevKernel p
          (μ.real (Set.Ici (τ k)) / μ.real (Set.Ici (τ (k + 1)))) := by
        have hrat : 1 < μ.real (Set.Ici (τ k)) / μ.real (Set.Ici (τ (k + 1))) :=
          (one_lt_div htk1_pos).mpr (measureReal_Ici_lt_of_lt hsupp hτlt)
        exact pLogSobolevKernel_pos_of_ne_one hp (zero_lt_one.trans hrat) hrat.ne'
      have hlog_pos : 0 < Real.log (2 / μ.real (Set.Ici (τ (k + 1)))) :=
        log_two_div_measureReal_Ici_pos hsupp (τ (k + 1))
      have hmono : μ.real {τ (k + 1) - 1} ≤ μ.real (Set.Ici (τ (k + 1) - 1)) :=
        measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))
      have hle := mul_le_mul_of_nonneg_left hmono (mul_nonneg (inv_nonneg.mpr htk_pos.le)
        hker_pos.le)
      refine hle.trans_eq ?_
      rw [birthDeathPLogSobolevNecTerm_def, Nat.add_sub_cancel]
      field_simp [htk_pos.ne', htm_pos.ne', hker_pos.ne', hlog_pos.ne']
    · intro l hl hne
      have hl_mem := Finset.mem_Ico.mp hl
      have hl1_mem : l + 1 ∈ Set.Ico (τ k) (τ (k + 1)) := ⟨by omega, by omega⟩
      dsimp only [f]
      rw [blockStepFun_of_mem_Ico hτ _ hkM hl_mem, blockStepFun_of_mem_Ico hτ _ hkM hl1_mem,
        pLogSobolevBivar_self, zero_mul]
    · intro hnot; exact absurd hmem_last hnot
  refine (Finset.sum_le_sum hblock).trans_eq ?_
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]

private lemma not_forall_sum_mul_log_le {α A₁ A₂ A₃ : ℝ} {k₁ : ℕ}
    (hα : 0 < α) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (hbound : ∀ M ≥ k₁,
      α * ∑ j ∈ Finset.Ico k₁ (M + 1), (j : ℝ) * Real.log (j : ℝ) ≤
        A₁ * ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) + A₂ * ((M : ℝ) + 1) + A₃) :
    False := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set D : ℝ := 6 * A₁ + (3 * A₂ + A₃) / Real.log 2
  set n : ℕ := max (max k₁ 3) (Nat.ceil (D / α) + 1)
  have hk₁n : k₁ ≤ n := (le_max_left k₁ 3).trans (le_max_left _ _)
  have hn3 : 3 ≤ n := (le_max_right k₁ 3).trans (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n))
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2.trans_le hlogn_ge
  have hnlogn_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlogn_pos
  have hsum_ge : (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
      ∑ j ∈ Finset.Ico k₁ (2 * n + 1), (j : ℝ) * Real.log (j : ℝ) := by
    have hsub : Finset.Ico n (2 * n + 1) ⊆ Finset.Ico k₁ (2 * n + 1) :=
      Finset.Ico_subset_Ico hk₁n le_rfl
    have hstep1 : ∑ j ∈ Finset.Ico n (2 * n + 1), (j : ℝ) * Real.log (j : ℝ) ≤
        ∑ j ∈ Finset.Ico k₁ (2 * n + 1), (j : ℝ) * Real.log (j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ by
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        · exact mul_nonneg (Nat.cast_nonneg j)
            (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hj0))
    have hstep2 : ((n : ℝ) + 1) * ((n : ℝ) * Real.log (n : ℝ)) ≤
        ∑ j ∈ Finset.Ico n (2 * n + 1), (j : ℝ) * Real.log (j : ℝ) := by
      have hconst : ((n : ℝ) + 1) * ((n : ℝ) * Real.log (n : ℝ)) =
          ∑ _j ∈ Finset.Ico n (2 * n + 1), (n : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show 2 * n + 1 - n = n + 1 by omega]; push_cast; rfl
      rw [hconst]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hnj : n ≤ j := (Finset.mem_Ico.mp hj).1
      exact mul_le_mul (Nat.cast_le.mpr hnj)
        (Real.log_le_log hn_pos (Nat.cast_le.mpr hnj)) hlogn_pos.le (Nat.cast_nonneg j)
    nlinarith [hnlogn_pos]
  have hM_bound := hbound (2 * n) (by omega)
  have h2n1_le_3n : ((2 * n : ℕ) : ℝ) + 1 ≤ 3 * (n : ℝ) := by
    push_cast; linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3]
  have h2n1_le_sq : ((2 * n : ℕ) : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
    push_cast; nlinarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3]
  have hlog_2n1 : Real.log (((2 * n : ℕ) : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) :=
    (Real.log_le_log (by positivity) h2n1_le_sq).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
  have hterm1 : A₁ * (((2 * n : ℕ) : ℝ) + 1) * Real.log (((2 * n : ℕ) : ℝ) + 1) ≤
      6 * A₁ * ((n : ℝ) * Real.log (n : ℝ)) := by
    have hmul : (((2 * n : ℕ) : ℝ) + 1) * Real.log (((2 * n : ℕ) : ℝ) + 1) ≤
        (3 * (n : ℝ)) * (2 * Real.log (n : ℝ)) :=
      mul_le_mul h2n1_le_3n hlog_2n1
        (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)])) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hmul hA₁]
  have hterm2 : A₂ * (((2 * n : ℕ) : ℝ) + 1) ≤
      (3 * A₂ / Real.log 2) * ((n : ℝ) * Real.log (n : ℝ)) := by
    have h1 : A₂ * (((2 * n : ℕ) : ℝ) + 1) ≤ (3 * A₂ / Real.log 2) * ((n : ℝ) * Real.log 2) := by
      have heq : (3 * A₂ / Real.log 2) * ((n : ℝ) * Real.log 2) = A₂ * (3 * (n : ℝ)) := by
        field_simp [hlog2.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_left h2n1_le_3n hA₂
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogn_ge hn_pos.le)
      (by positivity))
  have hterm3 : A₃ ≤ (A₃ / Real.log 2) * ((n : ℝ) * Real.log (n : ℝ)) := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc A₃ = (A₃ / Real.log 2) * (1 * Real.log 2) := by field_simp [hlog2.ne']
      _ ≤ (A₃ / Real.log 2) * ((n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1n hlogn_ge hlog2.le hn_pos.le)
            (div_nonneg hA₃ hlog2.le)
  have hcomb : α * (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) ≤ D * ((n : ℝ) * Real.log (n : ℝ)) := by
    have hD_eq : D = 6 * A₁ + 3 * A₂ / Real.log 2 + A₃ / Real.log 2 := by
      simp only [D]; ring
    rw [hD_eq]
    have hlow : α * (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) ≤
        α * ∑ j ∈ Finset.Ico k₁ (2 * n + 1), (j : ℝ) * Real.log (j : ℝ) := by
      rw [show α * (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) = α * ((n : ℝ) ^ 2 * Real.log (n : ℝ))
        by ring]
      exact mul_le_mul_of_nonneg_left hsum_ge hα.le
    linarith
  have hαn_le : α * (n : ℝ) ≤ D := le_of_mul_le_mul_right hcomb hnlogn_pos
  have hn_gt : D / α < (n : ℝ) := by
    have hceil : Nat.ceil (D / α) + 1 ≤ n := le_max_right _ _
    have h1 : D / α ≤ (Nat.ceil (D / α) : ℝ) := Nat.le_ceil (D / α)
    have h2 : (Nat.ceil (D / α) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
    linarith
  have hD_lt : D < α * (n : ℝ) := by
    rwa [div_lt_iff₀ hα, mul_comm] at hn_gt
  linarith

/-- **Necessary condition for birth–death `p`-log-Sobolev inequalities**: for a fully supported
probability measure `μ` on `ℕ` and `p ∈ (0, 2]`, if there exists a strictly increasing sequence
`τ : ℕ → ℕ` along which `ProbabilityTheory.birthDeathPLogSobolevNecTerm μ p τ` tends to `+∞`,
then `μ` does not satisfy `ProbabilityTheory.SatisfiesBirthDeathPLogSobolev μ p C` for any
`C : ℝ`. -/
theorem not_satisfiesBirthDeathPLogSobolev_of_tendsto_necTerm {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {p : ℝ} (hp : p ∈ Set.Ioc 0 2)
    {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (htend : Tendsto (birthDeathPLogSobolevNecTerm μ p τ) atTop atTop) (C : ℝ) :
    ¬ SatisfiesBirthDeathPLogSobolev μ p C := by
  intro hLS
  have hC_pos : 0 < C := hLS.pos
  have hCμ_fin : muckenhouptMicloConst μ < ⊤ :=
    (muckenhouptMicloConst_lt_top_iff_exists_satisfiesBirthDeathPoincare hsupp).mpr
      ⟨C, hLS.satisfiesBirthDeathPoincare hp⟩
  set Cμ : ℝ := (muckenhouptMicloConst μ).toReal
  have h1C_pos : 0 < 1 + Cμ := by linarith [ENNReal.toReal_nonneg (a := muckenhouptMicloConst μ)]
  let τ' : ℕ → ℕ := fun k ↦ if k = 0 then 0 else τ k
  have hτ'0 : τ' 0 = 0 := rfl
  have hτ' : StrictMono τ' := by
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha0
    · simp only [τ', ↓reduceIte, Nat.ne_of_gt hab]
      exact lt_of_le_of_lt (Nat.zero_le (τ 0)) (hτ hab)
    · simp only [τ', ha0, ↓reduceIte, show b ≠ 0 by omega]
      exact hτ hab
  have htend' : Tendsto (birthDeathPLogSobolevNecTerm μ p τ') atTop atTop :=
    htend.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ by
      rw [birthDeathPLogSobolevNecTerm_def, birthDeathPLogSobolevNecTerm_def]
      simp only [τ', show n - 1 ≠ 0 by omega, show n ≠ 0 by omega, ↓reduceIte])
  set q : ℝ := min p 1
  have hq : q ∈ Set.Ioc 0 1 := ⟨lt_min hp.1 zero_lt_one, min_le_right p 1⟩
  obtain ⟨c, hc_pos, htail⟩ := exists_pos_mul_log_le_log_one_div_measureReal_Ici hsupp hq
    (hLS.mono_exponent hq.1.le (min_le_left p 1) hp.2)
  have htail' : ∀ᶠ j : ℕ in atTop,
      c * q * (j : ℝ) * Real.log (j : ℝ) ≤ Real.log (1 / μ.real (Set.Ici (τ' j))) := by
    filter_upwards [(hτ'.tendsto_atTop).eventually htail, eventually_ge_atTop (1 : ℕ)] with j hj hj1
    have hj_le : j ≤ τ' j := hτ'.id_le j
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hlog_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast hj1)
    have hmul_le : (j : ℝ) * Real.log (j : ℝ) ≤ (τ' j : ℝ) * Real.log (τ' j : ℝ) :=
      mul_le_mul (Nat.cast_le.mpr hj_le) (Real.log_le_log hj_pos (Nat.cast_le.mpr hj_le))
        hlog_nn (Nat.cast_nonneg _)
    calc c * q * (j : ℝ) * Real.log (j : ℝ)
        = (c * q) * ((j : ℝ) * Real.log (j : ℝ)) := by ring
      _ ≤ (c * q) * ((τ' j : ℝ) * Real.log (τ' j : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_le (mul_pos hc_pos hq.1).le
      _ = c * q * (τ' j : ℝ) * Real.log (τ' j : ℝ) := by ring
      _ ≤ Real.log (1 / μ.real (Set.Ici (τ' j))) := hj
  have hβ_large : ∀ᶠ j : ℕ in atTop,
      max 1 ((1 + Cμ) * C / 2) ≤ birthDeathPLogSobolevNecTerm μ p τ' j :=
    htend'.eventually (eventually_ge_atTop _)
  obtain ⟨k₁, hk₁⟩ := (Filter.eventually_atTop.mp
    (htail'.and (hβ_large.and (eventually_ge_atTop (1 : ℕ)))))
  set β : ℕ → ℝ := birthDeathPLogSobolevNecTerm μ p τ'
  set L : ℕ → ℝ := fun j ↦ Real.log (1 / μ.real (Set.Ici (τ' j)))
  have hL_nn (j : ℕ) : 0 ≤ L j :=
    Real.log_nonneg ((one_le_div (measureReal_Ici_pos hsupp (τ' j))).mpr
      (measureReal_Ici_le_one μ (τ' j)))
  have hβ_pos (j : ℕ) (hj : 1 ≤ j) : 0 < β j :=
    birthDeathPLogSobolevNecTerm_pos hsupp hp hτ' hj
  have hlog_split (j : ℕ) : Real.log (2 / μ.real (Set.Ici (τ' j))) = Real.log 2 + L j := by
    have h1div_pos : 0 < 1 / μ.real (Set.Ici (τ' j)) :=
      div_pos zero_lt_one (measureReal_Ici_pos hsupp (τ' j))
    rw [show 2 / μ.real (Set.Ici (τ' j)) = 2 * (1 / μ.real (Set.Ici (τ' j))) by ring,
      Real.log_mul two_ne_zero h1div_pos.ne']
  set K₀ : ℝ := ((1 + Cμ) * C / 4) *
    ∑ j ∈ Finset.Ico 1 k₁, (β j)⁻¹ * Real.log (2 / μ.real (Set.Ici (τ' j)))
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j hj ↦ mul_nonneg (inv_nonneg.mpr (hβ_pos j (Finset.mem_Ico.mp hj).1).le)
      (log_two_div_measureReal_Ici_pos hsupp (τ' j)).le)
  have hk₁_ge1 : 1 ≤ k₁ := (hk₁ k₁ le_rfl).2.2
  refine not_forall_sum_mul_log_le (α := c * q)
    (A₁ := 2 * (1 + Cμ)) (A₂ := ((1 + Cμ) * C / 2) * Real.log 2) (A₃ := 2 * K₀)
    (k₁ := k₁) (mul_pos hc_pos hq.1) (by positivity) (by positivity) (by positivity) fun M hM ↦ ?_
  have hM1 : 1 ≤ M := hk₁_ge1.trans hM
  let fM := blockStepFun τ' (fun k ↦ (μ.real (Set.Ici (τ' k)))⁻¹) M
  have hfM_pos (l : ℕ) : 0 < fM l := zero_lt_one.trans_le (one_le_necTestFun hsupp hτ' hτ'0 M l)
  have hfM_fj : HasFiniteJumps fM :=
    hasFiniteJumps_iff.mpr ⟨τ' M, fun l hl ↦ by
      dsimp only [fM]
      rw [blockStepFun_of_ge hτ' _ hl, blockStepFun_of_ge hτ' _ le_rfl]⟩
  have hLS_fM := hLS.entropy_le hp.1.ne' hfM_pos hfM_fj.integrable
    (hfM_fj.birthDeathExtPEnergy_lt_top μ p)
  have hent_ge := entropy_necTestFun_ge hsupp hCμ_fin hτ' hτ'0 hM1
  have hene_le := birthDeathPEnergy_necTestFun_le hsupp hp hτ' hτ'0 M
  have hcomb1 : (1 + Cμ)⁻¹ * ∑ j ∈ Finset.Ico 1 (M + 1), L j -
      ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) ≤
      (C / 4) * ∑ j ∈ Finset.Ico 1 (M + 1), (β j)⁻¹ * Real.log (2 / μ.real (Set.Ici (τ' j))) :=
    hent_ge.trans (hLS_fM.trans (mul_le_mul_of_nonneg_left hene_le (by positivity)))
  have hcomb2 : ∑ j ∈ Finset.Ico 1 (M + 1), L j ≤
      (1 + Cμ) * ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) +
        ((1 + Cμ) * C / 4) *
          ∑ j ∈ Finset.Ico 1 (M + 1), (β j)⁻¹ * Real.log (2 / μ.real (Set.Ici (τ' j))) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb1 h1C_pos.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h1C_pos.ne', one_mul] at hmul
    linarith
  have hsplit_L : ∑ j ∈ Finset.Ico k₁ (M + 1), L j ≤ ∑ j ∈ Finset.Ico 1 (M + 1), L j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hk₁_ge1 le_rfl)
      fun j _ _ ↦ hL_nn j
  have hsplit_E :
      ((1 + Cμ) * C / 4) *
          ∑ j ∈ Finset.Ico 1 (M + 1), (β j)⁻¹ * Real.log (2 / μ.real (Set.Ici (τ' j))) =
        K₀ + ((1 + Cμ) * C / 4) *
          ∑ j ∈ Finset.Ico k₁ (M + 1), (β j)⁻¹ * Real.log (2 / μ.real (Set.Ici (τ' j))) := by
    rw [← Finset.sum_Ico_consecutive _ hk₁_ge1 (by omega : k₁ ≤ M + 1), mul_add]
  have htail_E :
      ((1 + Cμ) * C / 4) *
          ∑ j ∈ Finset.Ico k₁ (M + 1), (β j)⁻¹ * Real.log (2 / μ.real (Set.Ici (τ' j))) ≤
        ((1 + Cμ) * C / 4) * Real.log 2 * ((M : ℝ) + 1) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico k₁ (M + 1), L j := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hterm_le (j : ℕ) (hj : j ∈ Finset.Ico k₁ (M + 1)) :
        ((1 + Cμ) * C / 4) * ((β j)⁻¹ * Real.log (2 / μ.real (Set.Ici (τ' j)))) ≤
          ((1 + Cμ) * C / 4) * Real.log 2 + (1 / 2 : ℝ) * L j := by
      have hj_ge : k₁ ≤ j := (Finset.mem_Ico.mp hj).1
      have hβ_big := (hk₁ j hj_ge).2.1
      have hβ1 : 1 ≤ β j := (le_max_left _ _).trans hβ_big
      have hβ2 : (1 + Cμ) * C / 2 ≤ β j := (le_max_right _ _).trans hβ_big
      have hβj_pos : 0 < β j := zero_lt_one.trans_le hβ1
      have hinv1 : (β j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ1
      have hinv2 : ((1 + Cμ) * C / 4) * (β j)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hβj_pos]; linarith
      rw [hlog_split j, mul_add, mul_add]
      refine add_le_add ?_ ?_
      · rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv1 (by positivity))
          (Real.log_nonneg one_le_two)).trans_eq (by ring)
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hinv2 (hL_nn j)
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard_le : ((M + 1 - k₁ : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
      exact_mod_cast (by omega : M + 1 - k₁ ≤ M + 1)
    have hmul_card := mul_le_mul_of_nonneg_right hcard_le
      (mul_nonneg (by positivity : 0 ≤ (1 + Cμ) * C / 4) (Real.log_nonneg one_le_two))
    linarith
  have hsum_L_le : ∑ j ∈ Finset.Ico k₁ (M + 1), L j ≤
      2 * (1 + Cμ) * ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) +
        ((1 + Cμ) * C / 2) * Real.log 2 * ((M : ℝ) + 1) + 2 * K₀ := by
    linarith
  have htail_sum :
      c * q * ∑ j ∈ Finset.Ico k₁ (M + 1), (j : ℝ) * Real.log (j : ℝ) ≤
        ∑ j ∈ Finset.Ico k₁ (M + 1), L j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_ge : k₁ ≤ j := (Finset.mem_Ico.mp hj).1
    have hstep := (hk₁ j hj_ge).1
    linarith [show c * q * ((j : ℝ) * Real.log (j : ℝ)) =
      c * q * (j : ℝ) * Real.log (j : ℝ) by ring]
  exact htail_sum.trans hsum_L_le

end NecessaryCondition

/-! ### Comparison between the sufficient and necessary diagnostic conditions -/

section ComparisonRemark

/-- The diagnostic supremum `ProbabilityTheory.birthDeathPLogSobolevHatConst μ p` equals `⊤` if and
only if there exists a strictly increasing sequence `τ : ℕ → ℕ` along which
`ProbabilityTheory.birthDeathPLogSobolevTerm μ p (τ n) → +∞`. -/
theorem birthDeathPLogSobolevHatConst_eq_top_iff_exists_strictMono_tendsto
    (μ : Measure ℕ) (p : ℝ) :
    birthDeathPLogSobolevHatConst μ p = ⊤ ↔
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        Tendsto (fun n ↦ birthDeathPLogSobolevTerm μ p (τ n)) atTop atTop := by
  classical
  constructor
  · intro htop
    have hunbdd : ∀ N : ℕ, ∀ B : ℝ, ∃ m : ℕ, N < m ∧ B < birthDeathPLogSobolevTerm μ p m := by
      intro N B
      set S : ℝ := ∑ k ∈ Finset.range (N + 1), |birthDeathPLogSobolevTerm μ p k|
      by_contra hno
      push Not at hno
      have hfin : birthDeathPLogSobolevHatConst μ p < ⊤ := by
        rw [birthDeathPLogSobolevHatConst_lt_top_iff]
        refine ⟨max B S, fun m _ ↦ ?_⟩
        rcases lt_or_ge N m with hgt | hle
        · exact (hno m hgt).trans (le_max_left B S)
        · exact (le_abs_self (birthDeathPLogSobolevTerm μ p m)).trans
            ((Finset.single_le_sum (f := fun k ↦ |birthDeathPLogSobolevTerm μ p k|)
              (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans (le_max_right B S))
      exact hfin.ne htop
    let τ : ℕ → ℕ := Nat.rec
      (Classical.choose (hunbdd 0 0))
      (fun n prev ↦ Classical.choose (hunbdd prev ((n : ℝ) + 1)))
    have hτ_succ (n : ℕ) :
        τ n < τ (n + 1) ∧ ((n : ℝ) + 1) < birthDeathPLogSobolevTerm μ p (τ (n + 1)) :=
      Classical.choose_spec (hunbdd (τ n) ((n : ℝ) + 1))
    have hτ_strict : StrictMono τ := strictMono_nat_of_lt_succ fun n ↦ (hτ_succ n).1
    have hτ_ge (n : ℕ) : (n : ℝ) ≤ birthDeathPLogSobolevTerm μ p (τ n) := by
      cases n with
      | zero =>
          push_cast
          exact (Classical.choose_spec (hunbdd 0 0)).2.le
      | succ k => push_cast; exact (hτ_succ k).2.le
    exact ⟨τ, hτ_strict, tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop⟩
  · rintro ⟨τ, hτ, htend⟩
    by_contra hne
    obtain ⟨B, hB⟩ := birthDeathPLogSobolevHatConst_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne)
    obtain ⟨n, hn1, hnB⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (htend.eventually (eventually_gt_atTop B))).exists
    have hle : birthDeathPLogSobolevTerm μ p (τ n) ≤ B := hB (τ n) (hn1.trans (hτ.id_le n))
    linarith

/-- Explicit Muckenhoupt–Miclo kernel comparison: for a fully supported probability measure `μ` on
`ℕ` with `C_μ < ∞`, `p ∈ (0, 2]`, and `a < b`,
`(1 / (1 + C_μ)) * ([H_p(μ([a, ∞)) / μ([b, ∞)))]⁻¹ * (μ([a, ∞)) / μ([b - 1, ∞)))) ≤`
`[H_p(μ([b - 1, ∞)) / μ([b, ∞)))]⁻¹`. -/
theorem one_div_one_add_muckenhouptMicloConst_mul_le_inv_pLogSobolevKernel
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0)
    (hC : muckenhouptMicloConst μ < ⊤) {p : ℝ} (hp : p ∈ Set.Ioc 0 2)
    {a b : ℕ} (hab : a < b) :
    (1 / (1 + (muckenhouptMicloConst μ).toReal)) *
        ((pLogSobolevKernel p (μ.real (Set.Ici a) / μ.real (Set.Ici b)))⁻¹ *
          (μ.real (Set.Ici a) / μ.real (Set.Ici (b - 1)))) ≤
      (pLogSobolevKernel p (μ.real (Set.Ici (b - 1)) / μ.real (Set.Ici b)))⁻¹ := by
  set Cμ : ℝ := (muckenhouptMicloConst μ).toReal
  have hCμ_pos : 0 < Cμ := ENNReal.toReal_pos (muckenhouptMicloConst_pos hsupp).ne' hC.ne
  set lam : ℝ := 1 + Cμ⁻¹
  have hlam : 1 < lam := by simp only [lam]; linarith [inv_pos.mpr hCμ_pos]
  set Ta : ℝ := μ.real (Set.Ici a)
  set Tbm : ℝ := μ.real (Set.Ici (b - 1))
  set Tb : ℝ := μ.real (Set.Ici b)
  have hTa_pos : 0 < Ta := measureReal_Ici_pos hsupp a
  have hTbm_pos : 0 < Tbm := measureReal_Ici_pos hsupp (b - 1)
  have hTb_pos : 0 < Tb := measureReal_Ici_pos hsupp b
  have hy_ge : lam ≤ Tbm / Tb :=
    one_add_inv_toReal_muckenhouptMicloConst_le_tail_ratio hsupp hC (by omega)
  have hyx : Tbm / Tb ≤ Ta / Tb :=
    div_le_div_of_nonneg_right (measureReal_mono (Set.Ici_subset_Ici.mpr (by omega))) hTb_pos.le
  have hsec := pLogSobolevKernel_div_le_mul_div hp hlam hy_ge hyx
  have hlam_ratio : lam / (lam - 1) = 1 + Cμ := by
    simp only [lam, add_sub_cancel_left]
    field_simp [hCμ_pos.ne']
    ring
  rw [hlam_ratio] at hsec
  have hy1 : 1 < Tbm / Tb := hlam.trans_le hy_ge
  have hx1 : 1 < Ta / Tb := hy1.trans_le hyx
  have hHy_pos : 0 < pLogSobolevKernel p (Tbm / Tb) :=
    pLogSobolevKernel_pos_of_ne_one hp (zero_lt_one.trans hy1) hy1.ne'
  have hHx_pos : 0 < pLogSobolevKernel p (Ta / Tb) :=
    pLogSobolevKernel_pos_of_ne_one hp (zero_lt_one.trans hx1) hx1.ne'
  have h1C_pos : 0 < 1 + Cμ := by linarith
  have hscale : 0 < (Ta / Tb) / ((1 + Cμ) * pLogSobolevKernel p (Tbm / Tb) *
      pLogSobolevKernel p (Ta / Tb)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsec hscale.le
  have hlhs : (pLogSobolevKernel p (Tbm / Tb) / (Tbm / Tb)) *
      ((Ta / Tb) / ((1 + Cμ) * pLogSobolevKernel p (Tbm / Tb) * pLogSobolevKernel p (Ta / Tb))) =
      (1 / (1 + Cμ)) * ((pLogSobolevKernel p (Ta / Tb))⁻¹ * (Ta / Tbm)) := by
    field_simp [hTa_pos.ne', hTbm_pos.ne', hTb_pos.ne', hHy_pos.ne', hHx_pos.ne', h1C_pos.ne']
  have hrhs : ((1 + Cμ) * (pLogSobolevKernel p (Ta / Tb) / (Ta / Tb))) *
      ((Ta / Tb) / ((1 + Cμ) * pLogSobolevKernel p (Tbm / Tb) * pLogSobolevKernel p (Ta / Tb))) =
      (pLogSobolevKernel p (Tbm / Tb))⁻¹ := by
    field_simp [hTa_pos.ne', hTb_pos.ne', hHy_pos.ne', hHx_pos.ne', h1C_pos.ne']
  rwa [hlhs, hrhs] at hmul

/-- Poincaré-hypothesis kernel comparison: if a fully supported probability measure `μ` on `ℕ`
satisfies `ProbabilityTheory.SatisfiesBirthDeathPoincare μ C_P`, then for `p ∈ (0, 2]` there exists
`c > 0` such that for all `a < b`,
`(1 / (1 + c)) * ([H_p(μ([a, ∞)) / μ([b, ∞)))]⁻¹ * (μ([a, ∞)) / μ([b - 1, ∞)))) ≤`
`[H_p(μ([b - 1, ∞)) / μ([b, ∞)))]⁻¹`. -/
theorem exists_pos_inv_pLogSobolevKernel_ge_of_satisfiesBirthDeathPoincare
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0)
    {p C_P : ℝ} (hp : p ∈ Set.Ioc 0 2) (hP : SatisfiesBirthDeathPoincare μ C_P) :
    ∃ c > 0, ∀ a b : ℕ, a < b →
      (1 / (1 + c)) *
          ((pLogSobolevKernel p (μ.real (Set.Ici a) / μ.real (Set.Ici b)))⁻¹ *
            (μ.real (Set.Ici a) / μ.real (Set.Ici (b - 1)))) ≤
        (pLogSobolevKernel p (μ.real (Set.Ici (b - 1)) / μ.real (Set.Ici b)))⁻¹ := by
  have hC : muckenhouptMicloConst μ < ⊤ :=
    (muckenhouptMicloConst_lt_top_iff_exists_satisfiesBirthDeathPoincare hsupp).mpr ⟨C_P, hP⟩
  exact ⟨(muckenhouptMicloConst μ).toReal,
    ENNReal.toReal_pos (muckenhouptMicloConst_pos hsupp).ne' hC.ne,
    fun _ _ hab ↦ one_div_one_add_muckenhouptMicloConst_mul_le_inv_pLogSobolevKernel
      hsupp hC hp hab⟩

/-- Termwise comparison between `ProbabilityTheory.birthDeathPLogSobolevNecTerm` and
`ProbabilityTheory.birthDeathPLogSobolevTerm` under finite Muckenhoupt–Miclo constant `C_μ < ∞`. -/
theorem one_div_one_add_muckenhouptMicloConst_mul_necTerm_le_term
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0)
    (hC : muckenhouptMicloConst μ < ⊤) {p : ℝ} (hp : p ∈ Set.Ioc 0 2)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (1 + (muckenhouptMicloConst μ).toReal)) * birthDeathPLogSobolevNecTerm μ p τ n ≤
      birthDeathPLogSobolevTerm μ p (τ n) := by
  rw [birthDeathPLogSobolevNecTerm_def, birthDeathPLogSobolevTerm_def, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (one_div_one_add_muckenhouptMicloConst_mul_le_inv_pLogSobolevKernel hsupp hC hp
      (hτ (by omega : n - 1 < n)))
    (log_two_div_measureReal_Ici_pos hsupp (τ n)).le

/-- Under the birth–death Poincaré inequality, divergence of
`ProbabilityTheory.birthDeathPLogSobolevNecTerm μ p τ` along a strictly increasing sequence `τ`
implies `ProbabilityTheory.birthDeathPLogSobolevHatConst μ p = ⊤`. -/
theorem birthDeathPLogSobolevHatConst_eq_top_of_tendsto_necTerm
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0)
    {p C_P : ℝ} (hp : p ∈ Set.Ioc 0 2) (hP : SatisfiesBirthDeathPoincare μ C_P)
    {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (htend : Tendsto (birthDeathPLogSobolevNecTerm μ p τ) atTop atTop) :
    birthDeathPLogSobolevHatConst μ p = ⊤ := by
  have hC : muckenhouptMicloConst μ < ⊤ :=
    (muckenhouptMicloConst_lt_top_iff_exists_satisfiesBirthDeathPoincare hsupp).mpr ⟨C_P, hP⟩
  have hfac_pos : 0 < 1 / (1 + (muckenhouptMicloConst μ).toReal) :=
    div_pos zero_lt_one (by linarith [ENNReal.toReal_nonneg (a := muckenhouptMicloConst μ)])
  have htend_scaled :
      Tendsto (fun n ↦ (1 / (1 + (muckenhouptMicloConst μ).toReal)) *
        birthDeathPLogSobolevNecTerm μ p τ n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hfac_pos htend
  have htend_term : Tendsto (fun n ↦ birthDeathPLogSobolevTerm μ p (τ n)) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦
      one_div_one_add_muckenhouptMicloConst_mul_necTerm_le_term hsupp hC hp hτ hn) htend_scaled
  exact (birthDeathPLogSobolevHatConst_eq_top_iff_exists_strictMono_tendsto μ p).mpr
    ⟨τ, hτ, htend_term⟩

end ComparisonRemark

/-! ### `[Nontrivial]` active and separation witnesses -/

section Witnesses

/-- Active witness: for `ProbabilityTheory.geometricMeasure r` (`0 < r < 1`) and `p ∈ (0, 2]`,
the necessary-condition sequence `ProbabilityTheory.birthDeathPLogSobolevNecTerm` along `id`
diverges linearly to `+∞`. -/
theorem tendsto_birthDeathPLogSobolevNecTerm_geometricMeasure {r : unitInterval}
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    Tendsto (birthDeathPLogSobolevNecTerm (geometricMeasure r) p id) atTop atTop := by
  have hr_ne0 : r ≠ 0 := by intro h; simp [h] at hr0
  have h1r_pos : 0 < 1 - (r : ℝ) := sub_pos.mpr hr1
  have hinv_gt : 1 < (1 - (r : ℝ))⁻¹ := one_lt_inv₀ h1r_pos |>.mpr (by linarith)
  have hker_pos : 0 < pLogSobolevKernel p ((1 - (r : ℝ))⁻¹) :=
    pLogSobolevKernel_pos_of_ne_one hp (zero_lt_one.trans hinv_gt) hinv_gt.ne'
  have hL_pos : 0 < -Real.log (1 - (r : ℝ)) := neg_pos.mpr (Real.log_neg h1r_pos (by linarith))
  have hslope_pos : 0 < (pLogSobolevKernel p ((1 - (r : ℝ))⁻¹))⁻¹ * (-Real.log (1 - (r : ℝ))) :=
    mul_pos (inv_pos.mpr hker_pos) hL_pos
  have htend_lin : Tendsto (fun n : ℕ ↦
      (pLogSobolevKernel p ((1 - (r : ℝ))⁻¹))⁻¹ *
        (Real.log 2 + (n : ℝ) * (-Real.log (1 - (r : ℝ))))) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-Real.log (1 - (r : ℝ)))) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hL_pos tendsto_natCast_atTop_atTop
    exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr hker_pos)
      (tendsto_atTop_add_const_left atTop (Real.log 2) h1)
  refine htend_lin.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_)
  have hgeom : (geometricMeasure r).real (Set.Ici n) = (1 - (r : ℝ)) ^ n :=
    TauCeti.Probability.geometricMeasure_real_Ici hr_ne0 n
  rw [birthDeathPLogSobolevNecTerm_id, birthDeathPLogSobolevTerm_def,
    geometricMeasure_real_tail_ratio hr0 hr1 hn, hgeom,
    Real.log_div two_ne_zero (pow_pos h1r_pos n).ne', Real.log_pow]
  ring

/-- Divergence witness on `[Nontrivial]` `ℕ`: for `0 < r < 1` and `p ∈ (0, 2]`,
`ProbabilityTheory.birthDeathPLogSobolevHatConst (geometricMeasure r) p = ⊤`. -/
theorem birthDeathPLogSobolevHatConst_geometricMeasure {r : unitInterval}
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    birthDeathPLogSobolevHatConst (geometricMeasure r) p = ⊤ :=
  birthDeathPLogSobolevHatConst_eq_top_of_tendsto_necTerm
    (geometricMeasure_singleton_ne_zero hr0 hr1) hp
    (satisfiesBirthDeathPoincare_geometricMeasure hr0 hr1) strictMono_id
    (tendsto_birthDeathPLogSobolevNecTerm_geometricMeasure hr0 hr1 hp)

/-- Separation witness on `[Nontrivial]` `ℕ`: `ProbabilityTheory.twoPointNatMeasure` has finite
diagnostic supremum `ProbabilityTheory.birthDeathPLogSobolevHatConst twoPointNatMeasure p < ⊤`
for every `p : ℝ`. -/
theorem birthDeathPLogSobolevHatConst_twoPointNatMeasure_lt_top (p : ℝ) :
    birthDeathPLogSobolevHatConst twoPointNatMeasure p < ⊤ := by
  rw [birthDeathPLogSobolevHatConst_lt_top_iff]
  refine ⟨max (birthDeathPLogSobolevTerm twoPointNatMeasure p 1) 0, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact le_max_left _ _
  · have hzero : twoPointNatMeasure.real (Set.Ici n) = 0 := by
      rw [measureReal_def, twoPointNatMeasure_def]
      have h0 : (0 : ℕ) ∉ Set.Ici n := by simp; omega
      have h1 : (1 : ℕ) ∉ Set.Ici n := by simp; omega
      simp [h0, h1]
    rw [birthDeathPLogSobolevTerm_def, hzero, div_zero, div_zero, Real.log_zero, mul_zero]
    exact le_max_right _ _

end Witnesses

end Papers.arxiv_2309_01263

end
