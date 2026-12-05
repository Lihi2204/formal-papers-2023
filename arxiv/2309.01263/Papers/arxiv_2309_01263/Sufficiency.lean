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

public import Papers.arxiv_2309_01263.Necessity

import PaperLib.Probability.Concentration.DiscreteHardy.Miclo
import PaperLib.Probability.Concentration.DiscreteHardy.Tails
import PaperLib.Probability.Concentration.PLogSobolev.BartheRoberto

/-!
# Sufficient Condition for Birth–Death `p`-Log-Sobolev Inequalities on `ℕ`

This module formalizes Section 4.1 and the sufficient half (as well as the combined statement) of
the main birth–death characterization theorem for `p ∈ (0, 1]` on `ℕ`: if a fully supported
probability measure `μ` on `ℕ` satisfies the birth–death Poincaré inequality and has finite
diagnostic supremum `\hat{C} < ∞`, then `μ` satisfies the birth–death `p`-log-Sobolev inequality
with an explicit positive constant depending only on `p`, `C_μ`, and `\hat{C}`.

## Main declarations

* `Papers.arxiv_2309_01263.suffRho`, `Papers.arxiv_2309_01263.suffRho_def`,
  `Papers.arxiv_2309_01263.one_lt_suffRho`, `Papers.arxiv_2309_01263.suffRho_le_two`,
  `Papers.arxiv_2309_01263.suffRho_sq_le_inv_mul_tail_ratio`: threshold parameter
  `\rho = \min(((1 + C_\mu) / C_\mu)^{1/3}, 2)` and the tail-ratio separation
  `\rho^2 \le \rho^{-1} \mu[l - 1, \infty) / \mu[l, \infty)`.
* `Papers.arxiv_2309_01263.suffConstThree`, `Papers.arxiv_2309_01263.suffConstTwo`,
  `Papers.arxiv_2309_01263.suffConstOne`, `Papers.arxiv_2309_01263.suffBartheRobertoConst`:
  explicit positive upper bounds `B_3`, `B_2`, `B_1 = B_2 + 2 B_3`, and
  `C_\rho = (2 B_2 + 3 B_3) / (1 - \rho^{-1})` governing the level-set decomposition on monotone
  positive finite-jump test functions.
* `Papers.arxiv_2309_01263.satisfiesBirthDeathPLogSobolev_explicit_of_hatConst_lt_top`:
  explicit-constant sufficient condition for `SatisfiesBirthDeathPLogSobolev μ p`.
* `Papers.arxiv_2309_01263.exists_satisfiesBirthDeathPLogSobolev_of_hatConst_lt_top`:
  sufficient condition of the main theorem (`p ∈ (0, 1]`, Poincaré + `\hat{C} < ∞` implies
  `p`-LS(`C`) for some `C > 0`).
* `Papers.arxiv_2309_01263.birthDeathPLogSobolev_sufficiency_and_necessity`: combined sufficient
  and necessary conditions for birth–death `p`-log-Sobolev inequalities on `ℕ`.
* `Papers.arxiv_2309_01263.satisfiesBirthDeathPoincare_of_satisfiesBirthDeathPLogSobolev`:
  Poincaré necessity remark (`p`-LS(`C`) implies birth–death Poincaré(`C`) for `p ∈ (0, 2]`).

## Source correspondence

- `p-logSobolev.tex`:
  `\label{T:main}` (sufficient condition and combined statement, lines 325–368), Remark
  (lines 369–371), `\label{eq:C1-C2-C3-estimate}`
  (Section 4.1, lines 1224–1885).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_01263

/-! ### Threshold parameter `\rho` and explicit level-set constants -/

section Parameters

/-- Threshold ratio `\rho = \min(((1 + C_\mu) / C_\mu)^{1/3}, 2)` used in the level-set
decomposition for the sufficient condition. -/
def suffRho (μ : Measure ℕ) : ℝ :=
  min (((1 + (muckenhouptMicloConst μ).toReal) /
    (muckenhouptMicloConst μ).toReal) ^ ((1 : ℝ) / 3)) 2

/-- Explicit defining formula for `Papers.arxiv_2309_01263.suffRho`. -/
theorem suffRho_def (μ : Measure ℕ) :
    suffRho μ =
      min (((1 + (muckenhouptMicloConst μ).toReal) /
        (muckenhouptMicloConst μ).toReal) ^ ((1 : ℝ) / 3)) 2 := by rfl

/-- For a fully supported probability measure `μ` on `ℕ` with `C_μ < ∞`, `1 < suffRho μ`. -/
theorem one_lt_suffRho {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤) :
    1 < suffRho μ := by
  have hC_pos : 0 < (muckenhouptMicloConst μ).toReal :=
    ENNReal.toReal_pos (muckenhouptMicloConst_pos hsupp).ne' hC.ne
  have hgt : 1 < (1 + (muckenhouptMicloConst μ).toReal) / (muckenhouptMicloConst μ).toReal := by
    rw [one_lt_div hC_pos]; linarith
  rw [suffRho_def]
  exact lt_min (Real.one_lt_rpow hgt (by norm_num)) one_lt_two

/-- `suffRho μ ≤ 2` unconditionally. -/
theorem suffRho_le_two (μ : Measure ℕ) : suffRho μ ≤ 2 := min_le_right _ _

/-- Key ratio inequality `\rho^2 \le \rho^{-1} \mu[l - 1, \infty) / \mu[l, \infty)` for `l ≥ 1`. -/
theorem suffRho_sq_le_inv_mul_tail_ratio {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤) {l : ℕ} (hl : 1 ≤ l) :
    (suffRho μ) ^ 2 ≤
      (suffRho μ)⁻¹ * (μ.real (Set.Ici (l - 1)) / μ.real (Set.Ici l)) := by
  set Cμ : ℝ := (muckenhouptMicloConst μ).toReal
  have hC_pos : 0 < Cμ := ENNReal.toReal_pos (muckenhouptMicloConst_pos hsupp).ne' hC.ne
  have hρ_pos : 0 < suffRho μ := zero_lt_one.trans (one_lt_suffRho hsupp hC)
  have hratio_nn : 0 ≤ (1 + Cμ) / Cμ := by positivity
  have hρ_le_rpow : suffRho μ ≤ ((1 + Cμ) / Cμ) ^ ((1 : ℝ) / 3) := min_le_left _ _
  have hρ_cube : (suffRho μ) ^ 3 ≤ 1 + Cμ⁻¹ := by
    calc (suffRho μ) ^ 3
        ≤ (((1 + Cμ) / Cμ) ^ ((1 : ℝ) / 3)) ^ 3 :=
          pow_le_pow_left₀ hρ_pos.le hρ_le_rpow 3
      _ = (((1 + Cμ) / Cμ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ)) := by norm_cast
      _ = ((1 + Cμ) / Cμ) ^ (((1 : ℝ) / 3) * 3) :=
          (Real.rpow_mul hratio_nn ((1 : ℝ) / 3) 3).symm
      _ = (1 + Cμ) / Cμ := by norm_num
      _ = 1 + Cμ⁻¹ := by field_simp [hC_pos.ne']; ring
  have htail := one_add_inv_toReal_muckenhouptMicloConst_le_tail_ratio hsupp hC hl
  have hmul := mul_le_mul_of_nonneg_left (hρ_cube.trans htail) (inv_nonneg.mpr hρ_pos.le)
  have hlhs : (suffRho μ)⁻¹ * (suffRho μ) ^ 3 = (suffRho μ) ^ 2 := by
    field_simp [hρ_pos.ne']
  rwa [hlhs] at hmul

/-- Explicit upper bound `B_3` for the moderate-jump regime
`\rho \le x \le \rho^{-1} T_{l-1}/T_l`. -/
def suffConstThree (μ : Measure ℕ) (p : ℝ) : ℝ :=
  let ρ := suffRho μ
  (muckenhouptMicloConst μ).toReal *
    (ρ ^ 3 / Real.log ρ +
      2 * ρ ^ 2 * max 1 (max (ρ * Real.log ρ / pLogSobolevKernel p ρ)
        ((1 + Real.log ρ) / deriv (pLogSobolevKernel p) ρ)))

/-- Explicit upper bound `B_2` for the large-jump regime `x > \rho^{-1} T_{l-1}/T_l`. -/
def suffConstTwo (μ : Measure ℕ) (p : ℝ) : ℝ :=
  let ρ := suffRho μ
  (1 + (muckenhouptMicloConst μ).toReal) * (ρ / (ρ - 1)) *
    max (pLogSobolevKernel p (ρ ^ 3) / pLogSobolevKernel p ρ)
      (max (ρ ^ 2 * deriv (pLogSobolevKernel p) (ρ ^ 3) / deriv (pLogSobolevKernel p) ρ)
        (ρ ^ ((2 : ℝ) / p))) *
    (birthDeathPLogSobolevHatConst μ p).toReal

/-- Explicit upper bound `B_1 = B_2 + 2 B_3` for the first jump `k = 1`. -/
def suffConstOne (μ : Measure ℕ) (p : ℝ) : ℝ :=
  suffConstTwo μ p + 2 * suffConstThree μ p

/-- Explicit Barthe–Roberto tail constant `C_\rho = (2 B_2 + 3 B_3) / (1 - \rho^{-1})`. -/
def suffBartheRobertoConst (μ : Measure ℕ) (p : ℝ) : ℝ :=
  (2 * suffConstTwo μ p + 3 * suffConstThree μ p) / (1 - (suffRho μ)⁻¹)

private lemma suffConstThree_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    0 < suffConstThree μ p := by
  have hp2 : p ∈ Set.Ioc 0 2 := ⟨hp.1, hp.2.trans one_le_two⟩
  have hC_pos : 0 < (muckenhouptMicloConst μ).toReal :=
    ENNReal.toReal_pos (muckenhouptMicloConst_pos hsupp).ne' hC.ne
  have hρ1 : 1 < suffRho μ := one_lt_suffRho hsupp hC
  have hρ0 : 0 < suffRho μ := zero_lt_one.trans hρ1
  have hlog : 0 < Real.log (suffRho μ) := Real.log_pos hρ1
  have hker : 0 < pLogSobolevKernel p (suffRho μ) :=
    pLogSobolevKernel_pos_of_ne_one hp2 hρ0 hρ1.ne'
  have hder : 0 < deriv (pLogSobolevKernel p) (suffRho μ) :=
    deriv_pLogSobolevKernel_pos hp2 hρ1
  dsimp only [suffConstThree]
  have hmax_nn : 0 ≤ max 1 (max (suffRho μ * Real.log (suffRho μ) /
      pLogSobolevKernel p (suffRho μ))
      ((1 + Real.log (suffRho μ)) / deriv (pLogSobolevKernel p) (suffRho μ))) :=
    zero_le_one.trans (le_max_left _ _)
  have hinner : 0 < (suffRho μ) ^ 3 / Real.log (suffRho μ) +
      2 * (suffRho μ) ^ 2 * max 1 (max (suffRho μ * Real.log (suffRho μ) /
        pLogSobolevKernel p (suffRho μ))
        ((1 + Real.log (suffRho μ)) / deriv (pLogSobolevKernel p) (suffRho μ))) := by
    have h1 : 0 < (suffRho μ) ^ 3 / Real.log (suffRho μ) := by positivity
    have h2 : 0 ≤ 2 * (suffRho μ) ^ 2 * max 1 (max (suffRho μ * Real.log (suffRho μ) /
        pLogSobolevKernel p (suffRho μ))
        ((1 + Real.log (suffRho μ)) / deriv (pLogSobolevKernel p) (suffRho μ))) := by positivity
    linarith
  exact mul_pos hC_pos hinner

private lemma suffConstTwo_nonneg {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    0 ≤ suffConstTwo μ p := by
  have hp2 : p ∈ Set.Ioc 0 2 := ⟨hp.1, hp.2.trans one_le_two⟩
  have hρ1 : 1 < suffRho μ := one_lt_suffRho hsupp hC
  have hρ0 : 0 < suffRho μ := zero_lt_one.trans hρ1
  have hρ3_1 : 1 < (suffRho μ) ^ 3 := one_lt_pow₀ hρ1 (by decide)
  have hρ3_0 : 0 < (suffRho μ) ^ 3 := zero_lt_one.trans hρ3_1
  have hC_nn : 0 ≤ (muckenhouptMicloConst μ).toReal := ENNReal.toReal_nonneg
  have hhat_nn : 0 ≤ (birthDeathPLogSobolevHatConst μ p).toReal := ENNReal.toReal_nonneg
  have hker1 : 0 < pLogSobolevKernel p (suffRho μ) :=
    pLogSobolevKernel_pos_of_ne_one hp2 hρ0 hρ1.ne'
  have hker3 : 0 < pLogSobolevKernel p ((suffRho μ) ^ 3) :=
    pLogSobolevKernel_pos_of_ne_one hp2 hρ3_0 hρ3_1.ne'
  have hmax_nn : 0 ≤ max (pLogSobolevKernel p ((suffRho μ) ^ 3) / pLogSobolevKernel p (suffRho μ))
      (max ((suffRho μ) ^ 2 * deriv (pLogSobolevKernel p) ((suffRho μ) ^ 3) /
        deriv (pLogSobolevKernel p) (suffRho μ))
        ((suffRho μ) ^ ((2 : ℝ) / p))) :=
    (div_nonneg hker3.le hker1.le).trans (le_max_left _ _)
  dsimp only [suffConstTwo]
  have hsub : 0 < suffRho μ - 1 := sub_pos.mpr hρ1
  positivity

private lemma suffBartheRobertoConst_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    0 < suffBartheRobertoConst μ p := by
  have hρ1 : 1 < suffRho μ := one_lt_suffRho hsupp hC
  have hinv_lt : (suffRho μ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have h2 := suffConstTwo_nonneg hsupp hC hp
  have h3 := suffConstThree_pos hsupp hC hp
  dsimp only [suffBartheRobertoConst]
  exact div_pos (by linarith) (sub_pos.mpr hinv_lt)

end Parameters

/-! ### Stopping-time level decomposition for monotone finite-jump functions -/

section LevelSetDecomposition

private noncomputable def nextJump (f : ℕ → ℝ) (ρ : ℝ) (t : ℕ) : ℕ := by
  classical
  exact if h : ∃ l, t < l ∧ ρ * f t ≤ f l then Nat.find h else t

private noncomputable def jumpTime (f : ℕ → ℝ) (ρ : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => nextJump f ρ (jumpTime f ρ k)

private lemma jumpTime_zero (f : ℕ → ℝ) (ρ : ℝ) : jumpTime f ρ 0 = 0 := rfl

private lemma jumpTime_succ_spec {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k) (hf_mono : Monotone f)
    {ρ : ℝ} (hρ : 1 < ρ) (t : ℕ) :
    (nextJump f ρ t = t ∧ ∀ l ≥ t, f t ≤ f l ∧ f l < ρ * f t) ∨
      (t < nextJump f ρ t ∧ ρ * f t ≤ f (nextJump f ρ t) ∧
        ∀ l ∈ Set.Ico t (nextJump f ρ t), f t ≤ f l ∧ f l < ρ * f t) := by
  classical
  dsimp only [nextJump]
  split_ifs with h
  · right
    refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun l hl ↦ ?_⟩
    refine ⟨hf_mono hl.1, ?_⟩
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hl.1 with h_eq | hlt
    · rw [← h_eq] at hge
      have : f t < ρ * f t := lt_mul_of_one_lt_left (hf_pos t) hρ
      linarith
    · have hmin := Nat.find_min' h ⟨hlt, hge⟩
      exact absurd hl.2 (not_lt.mpr hmin)
  · left
    push Not at h
    refine ⟨rfl, fun l hl ↦ ⟨hf_mono hl, ?_⟩⟩
    rcases eq_or_lt_of_le hl with rfl | hlt
    · exact lt_mul_of_one_lt_left (hf_pos t) hρ
    · exact h l hlt

private lemma exists_jumpCount {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k) (hf_mono : Monotone f)
    (hf_jumps : HasFiniteJumps f) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ K : ℕ,
      (∀ k < K, jumpTime f ρ k < jumpTime f ρ (k + 1) ∧
        ρ * f (jumpTime f ρ k) ≤ f (jumpTime f ρ (k + 1)) ∧
        ∀ l ∈ Set.Ico (jumpTime f ρ k) (jumpTime f ρ (k + 1)),
          f (jumpTime f ρ k) ≤ f l ∧ f l < ρ * f (jumpTime f ρ k)) ∧
      (∀ l ≥ jumpTime f ρ K, f (jumpTime f ρ K) ≤ f l ∧ f l < ρ * f (jumpTime f ρ K)) := by
  obtain ⟨N, hN⟩ := hasFiniteJumps_iff.mp hf_jumps
  have hstep_ge : ∀ m : ℕ, m ≤ N + 1 →
      (∃ k < m, jumpTime f ρ (k + 1) = jumpTime f ρ k) ∨ m ≤ jumpTime f ρ m := by
    intro m
    induction m with
    | zero => intro _; right; exact le_rfl
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨k, hk, heq⟩ | hge
      · exact Or.inl ⟨k, by omega, heq⟩
      · rcases jumpTime_succ_spec hf_pos hf_mono hρ (jumpTime f ρ m) with
          ⟨heq, _⟩ | ⟨hlt, _, _⟩
        · exact Or.inl ⟨m, Nat.lt_succ_self m, heq⟩
        · right
          change jumpTime f ρ m < jumpTime f ρ (m + 1) at hlt
          omega
  have hex_stop : ∃ m ≤ N + 1, jumpTime f ρ (m + 1) = jumpTime f ρ m := by
    rcases hstep_ge (N + 1) le_rfl with ⟨k, hk, heq⟩ | hge
    · exact ⟨k, by omega, heq⟩
    · refine ⟨N + 1, le_rfl, ?_⟩
      rcases jumpTime_succ_spec hf_pos hf_mono hρ (jumpTime f ρ (N + 1)) with
        ⟨heq, _⟩ | ⟨hlt, hmul, _⟩
      · exact heq
      · exfalso
        change jumpTime f ρ (N + 1) < jumpTime f ρ (N + 2) at hlt
        change ρ * f (jumpTime f ρ (N + 1)) ≤ f (jumpTime f ρ (N + 2)) at hmul
        have h1 : N ≤ jumpTime f ρ (N + 1) := by omega
        have h2 : N ≤ jumpTime f ρ (N + 2) := by omega
        rw [hN _ h1, hN _ h2] at hmul
        linarith [lt_mul_of_one_lt_left (hf_pos N) hρ]
  classical
  let K : ℕ := Nat.find hex_stop
  have hK_spec := Nat.find_spec hex_stop
  refine ⟨K, fun k hk ↦ ?_, ?_⟩
  · rcases jumpTime_succ_spec hf_pos hf_mono hρ (jumpTime f ρ k) with ⟨heq, _⟩ | hgood
    · exact absurd (Nat.find_min' hex_stop ⟨(by omega : k ≤ N + 1), heq⟩) (not_le.mpr hk)
    · exact hgood
  · rcases jumpTime_succ_spec hf_pos hf_mono hρ (jumpTime f ρ K) with ⟨_, htail⟩ | ⟨hlt, _, _⟩
    · exact htail
    · change jumpTime f ρ K < jumpTime f ρ (K + 1) at hlt
      have : jumpTime f ρ (K + 1) = jumpTime f ρ K := hK_spec.2
      omega

private def gammaTerm (μ : Measure ℕ) (f : ℕ → ℝ) (ρ : ℝ) (τ : ℕ → ℕ) (k : ℕ) : ℝ :=
  ρ * f (τ k) * max (Real.log (ρ * f (τ k) / ∫ n, f n ∂μ)) 0 * μ.real (Set.Ici (τ k))

private def deltaTerm (μ : Measure ℕ) (p : ℝ) (f : ℕ → ℝ) (τ : ℕ → ℕ) (k : ℕ) : ℝ :=
  f (τ (k - 1)) *
    ∑ l ∈ Finset.Ico (τ (k - 1)) (τ k), pLogSobolevKernel p (f (l + 1) / f l) * μ.real {l}

private lemma gammaTerm_nonneg (μ : Measure ℕ) {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k)
    {ρ : ℝ} (hρ : 0 < ρ) (τ : ℕ → ℕ) (k : ℕ) :
    0 ≤ gammaTerm μ f ρ τ k := by
  dsimp only [gammaTerm]
  have h1 : 0 ≤ ρ * f (τ k) := mul_nonneg hρ.le (hf_pos (τ k)).le
  have h2 : 0 ≤ max (Real.log (ρ * f (τ k) / ∫ n, f n ∂μ)) 0 := le_max_right _ _
  exact mul_nonneg (mul_nonneg h1 h2) measureReal_nonneg

private lemma one_le_integral_of_one_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {f : ℕ → ℝ} (hf_int : Integrable f μ) (hf1 : ∀ n, 1 ≤ f n) :
    1 ≤ ∫ n, f n ∂μ :=
  (by simp : (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂μ).trans_le
    (integral_mono (integrable_const 1) hf_int hf1)

private lemma mul_measureReal_Ici_le_integral (μ : Measure ℕ) [IsFiniteMeasure μ]
    {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k) (hf_mono : Monotone f) (hf_int : Integrable f μ)
    (m : ℕ) :
    f m * μ.real (Set.Ici m) ≤ ∫ n, f n ∂μ := by
  have hind : Integrable ((Set.Ici m).indicator (fun _ ↦ f m)) μ :=
    (integrable_const (f m)).indicator MeasurableSet.of_discrete
  have hle : (Set.Ici m).indicator (fun _ ↦ f m) ≤ f := by
    intro n
    by_cases hn : n ∈ Set.Ici m
    · rw [Set.indicator_of_mem hn]; exact hf_mono hn
    · rw [Set.indicator_of_notMem hn]; exact (hf_pos n).le
  have hint := integral_mono hind hf_int hle
  rwa [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm] at hint

private lemma sum_Ici_split_of_strictMono {τ : ℕ → ℕ} {K : ℕ} (hK : 1 ≤ K)
    (hτ : ∀ k < K, τ k < τ (k + 1)) (g : ℕ → ℝ) (hg_sum : Summable g) :
    ∑' n : ℕ, (Set.Ici (τ 1)).indicator g n =
      (∑ k ∈ Finset.Ico 1 K, ∑ l ∈ Finset.Ico (τ k) (τ (k + 1)), g l) +
        ∑' l : ℕ, (Set.Ici (τ K)).indicator g l := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ K hK ih =>
    have hτK : τ K < τ (K + 1) := hτ K (Nat.lt_succ_self K)
    have hsplit : (Set.Ici (τ K)).indicator g =
        (Set.Ico (τ K) (τ (K + 1))).indicator g + (Set.Ici (τ (K + 1))).indicator g := by
      ext n
      simp only [Pi.add_apply, Set.indicator_apply, Set.mem_Ici, Set.mem_Ico]
      by_cases hn1 : τ K ≤ n
      · by_cases hn2 : n < τ (K + 1)
        · simp [hn1, hn2, show ¬ τ (K + 1) ≤ n by omega]
        · simp [hn1, hn2, show τ (K + 1) ≤ n by omega]
      · simp [hn1, show ¬ τ (K + 1) ≤ n by omega]
    have htsum_split : ∑' l : ℕ, (Set.Ici (τ K)).indicator g l =
        (∑ l ∈ Finset.Ico (τ K) (τ (K + 1)), g l) +
          ∑' l : ℕ, (Set.Ici (τ (K + 1))).indicator g l := by
      simp only [hsplit, Pi.add_apply]
      rw [Summable.tsum_add (hg_sum.indicator _) (hg_sum.indicator _),
        ← Finset.coe_Ico, ← tsum_subtype]
      simp [Finset.sum_attach]
    rw [ih (fun k hk ↦ hτ k (by omega)), htsum_split, Finset.sum_Ico_succ_top hK]
    ring

private lemma summable_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Summable (fun k : ℕ ↦ μ.real {k}) := by
  refine summable_of_sum_range_le (c := μ.real Set.univ)
    (fun _ ↦ measureReal_nonneg) fun N ↦ ?_
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint (fun k : ℕ ↦ ({k} : Set ℕ)) :=
    fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
  rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.singleton _)]
  exact measureReal_mono (Set.subset_univ _)

private lemma summable_mul_measureReal_of_hasFiniteJumps (μ : Measure ℕ) [IsFiniteMeasure μ]
    {g : ℕ → ℝ} (hg : HasFiniteJumps g) :
    Summable (fun k : ℕ ↦ g k * μ.real {k}) := by
  obtain ⟨N, hN⟩ := hasFiniteJumps_iff.mp hg
  rw [← summable_nat_add_iff N]
  exact ((summable_nat_add_iff N).mpr (summable_measureReal_singleton μ)).mul_left (g N) |>.congr
    fun j ↦ by rw [hN (j + N) (by omega), mul_comm]

private lemma tsum_indicator_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ]
    (S : Set ℕ) :
    (∑' k : ℕ, S.indicator (fun m ↦ μ.real {m}) k) = μ.real S := by
  have h1 : ∀ k : ℕ, S.indicator (fun m ↦ μ.real {m}) k =
      (S.indicator (fun m ↦ μ {m}) k).toReal := fun k ↦ by
    by_cases hk : k ∈ S <;> simp [hk, measureReal_def]
  simp_rw [h1]
  rw [← ENNReal.tsum_toReal_eq (fun k ↦ by
    by_cases hk : k ∈ S <;> simp [hk, measure_ne_top])]
  congr 1
  have hsub : (∑' k : ℕ, S.indicator (fun m ↦ μ {m}) k) = ∑' x : S, μ {(x : ℕ)} :=
    (tsum_subtype S (fun m ↦ μ {m})).symm
  rw [hsub]
  have hunion : (⋃ x : S, ({(x : ℕ)} : Set ℕ)) = S := by
    ext n; simp
  have hdisj : Pairwise (Function.onFun Disjoint (fun x : S ↦ ({(x : ℕ)} : Set ℕ))) :=
    fun a b hab ↦ Set.disjoint_singleton.mpr (Subtype.val_injective.ne hab)
  conv_rhs => rw [← hunion]
  exact (measure_iUnion hdisj (fun _ ↦ MeasurableSet.singleton _)).symm

private lemma sum_Ico_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] (a b : ℕ) :
    (∑ l ∈ Finset.Ico a b, μ.real {l}) = μ.real (Set.Ico a b) := by
  have hdisj : (Finset.Ico a b : Set ℕ).PairwiseDisjoint (fun l : ℕ ↦ ({l} : Set ℕ)) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.singleton _)]
  congr 1; ext n; simp

private lemma tailEntropy_le_sum_gammaTerm (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k) (hf_mono : Monotone f) (hf_jumps : HasFiniteJumps f)
    (hf0 : f 0 = 1) {ρ : ℝ} (hρ : 1 < ρ) {K : ℕ}
    (hsteps : ∀ k < K, jumpTime f ρ k < jumpTime f ρ (k + 1) ∧
      ρ * f (jumpTime f ρ k) ≤ f (jumpTime f ρ (k + 1)) ∧
      ∀ l ∈ Set.Ico (jumpTime f ρ k) (jumpTime f ρ (k + 1)),
        f (jumpTime f ρ k) ≤ f l ∧ f l < ρ * f (jumpTime f ρ k))
    (htail : ∀ l ≥ jumpTime f ρ K,
      f (jumpTime f ρ K) ≤ f l ∧ f l < ρ * f (jumpTime f ρ K)) :
    (∑' n : ℕ, if ρ * (∫ m, f m ∂μ) ≤ f n
      then f n * Real.log (f n / ∫ m, f m ∂μ) * μ.real {n} else 0) ≤
      ∑ k ∈ Finset.Ico 1 (K + 1), gammaTerm μ f ρ (jumpTime f ρ) k := by
  let τ := jumpTime f ρ
  have hf1 : ∀ n, 1 ≤ f n := fun n ↦ hf0 ▸ hf_mono (Nat.zero_le n)
  have hEf_ge1 : 1 ≤ ∫ m, f m ∂μ := one_le_integral_of_one_le μ hf_jumps.integrable hf1
  have hEf_pos : 0 < ∫ m, f m ∂μ := zero_lt_one.trans_le hEf_ge1
  let term : ℕ → ℝ := fun n ↦
    if ρ * (∫ m, f m ∂μ) ≤ f n then f n * Real.log (f n / ∫ m, f m ∂μ) * μ.real {n} else 0
  rcases eq_or_ne K 0 with rfl | hK0
  · have hzero : ∀ n : ℕ, term n = 0 := by
      intro n
      have hlt : f n < ρ * ∫ m, f m ∂μ := by
        have h1 : f n < ρ * f 0 := (htail n (Nat.zero_le n)).2
        rw [hf0, mul_one] at h1
        exact h1.trans_le (le_mul_of_one_le_right (zero_le_one.trans hρ.le) hEf_ge1)
      simp [term, not_le.mpr hlt]
    rw [tsum_congr hzero, tsum_zero]; simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
    have hsupp_Ici : ∀ n : ℕ, term n = (Set.Ici (τ 1)).indicator term n := by
      intro n
      by_cases hn : τ 1 ≤ n
      · rw [Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hn]
        have hn' : ¬ jumpTime f ρ (0 + 1) ≤ n := hn
        have hlt1 : f n < ρ * f (jumpTime f ρ 0) :=
          ((hsteps 0 hK1).2.2 n ⟨Nat.zero_le n, by omega⟩).2
        rw [jumpTime_zero, hf0, mul_one] at hlt1
        have hlt2 : f n < ρ * ∫ m, f m ∂μ :=
          hlt1.trans_le (le_mul_of_one_le_right (zero_le_one.trans hρ.le) hEf_ge1)
        simp [term, not_le.mpr hlt2]
    have hterm_sum : Summable term := by
      have hdom := summable_mul_measureReal_of_hasFiniteJumps μ
        ((hf_jumps.comp (fun x ↦ x * Real.log (x / ∫ m, f m ∂μ))).comp norm)
      refine Summable.of_norm_bounded hdom fun n ↦ ?_
      dsimp only [term]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]; rfl
      · simp only [norm_zero, Function.comp_apply, Real.norm_eq_abs]
        exact mul_nonneg (abs_nonneg _) measureReal_nonneg
    have hterm_le_pos (n : ℕ) :
        term n ≤ f n * max (Real.log (f n / ∫ m, f m ∂μ)) 0 * μ.real {n} := by
      dsimp only [term]
      split_ifs with hcond
      · have hge1 : 1 ≤ f n / ∫ m, f m ∂μ := by
          rw [one_le_div hEf_pos]
          exact (le_mul_of_one_le_left hEf_pos.le hρ.le).trans hcond
        rw [max_eq_left (Real.log_nonneg hge1)]
      · exact mul_nonneg (mul_nonneg (hf_pos n).le (le_max_right _ _)) measureReal_nonneg
    have hblock_le (k : ℕ) (hk : k ∈ Finset.Ico 1 K) :
        (∑ l ∈ Finset.Ico (τ k) (τ (k + 1)), term l) ≤ gammaTerm μ f ρ τ k := by
      have hk_lt : k < K := (Finset.mem_Ico.mp hk).2
      have hsub : (∑ l ∈ Finset.Ico (τ k) (τ (k + 1)), term l) ≤
          ∑ l ∈ Finset.Ico (τ k) (τ (k + 1)),
            ρ * f (τ k) * max (Real.log (ρ * f (τ k) / ∫ m, f m ∂μ)) 0 * μ.real {l} := by
        refine Finset.sum_le_sum fun l hl ↦ (hterm_le_pos l).trans ?_
        have hfl_lt : f l < ρ * f (τ k) := ((hsteps k hk_lt).2.2 l (Finset.mem_Ico.mp hl)).2
        have hlog_le : max (Real.log (f l / ∫ m, f m ∂μ)) 0 ≤
            max (Real.log (ρ * f (τ k) / ∫ m, f m ∂μ)) 0 :=
          max_le_max_right 0 (Real.log_le_log (div_pos (hf_pos l) hEf_pos)
            (div_le_div_of_nonneg_right hfl_lt.le hEf_pos.le))
        have hmul1 : f l * max (Real.log (f l / ∫ m, f m ∂μ)) 0 ≤
            (ρ * f (τ k)) * max (Real.log (ρ * f (τ k) / ∫ m, f m ∂μ)) 0 :=
          mul_le_mul hfl_lt.le hlog_le (le_max_right _ _)
            (mul_nonneg (zero_le_one.trans hρ.le) (hf_pos _).le)
        exact mul_le_mul_of_nonneg_right hmul1 measureReal_nonneg
      rw [← Finset.mul_sum, sum_Ico_measureReal_singleton] at hsub
      have hIco_le : μ.real (Set.Ico (τ k) (τ (k + 1))) ≤ μ.real (Set.Ici (τ k)) :=
        measureReal_mono Set.Ico_subset_Ici_self
      exact hsub.trans (mul_le_mul_of_nonneg_left hIco_le
        (mul_nonneg (mul_nonneg (zero_le_one.trans hρ.le) (hf_pos _).le) (le_max_right _ _)))
    have hlast_le :
        (∑' l : ℕ, (Set.Ici (τ K)).indicator term l) ≤ gammaTerm μ f ρ τ K := by
      let c : ℝ := ρ * f (τ K) * max (Real.log (ρ * f (τ K) / ∫ m, f m ∂μ)) 0
      have hc_nn : 0 ≤ c :=
        mul_nonneg (mul_nonneg (zero_le_one.trans hρ.le) (hf_pos _).le) (le_max_right _ _)
      have hsum_ind :
          Summable (fun l : ℕ ↦ (Set.Ici (τ K)).indicator (fun m ↦ c * μ.real {m}) l) :=
        ((summable_measureReal_singleton μ).mul_left c).indicator _
      have hpt : ∀ l : ℕ, (Set.Ici (τ K)).indicator term l ≤
          (Set.Ici (τ K)).indicator (fun m ↦ c * μ.real {m}) l := by
        intro l
        by_cases hl : l ∈ Set.Ici (τ K)
        · rw [Set.indicator_of_mem hl, Set.indicator_of_mem hl]
          refine (hterm_le_pos l).trans ?_
          have hfl_lt : f l < ρ * f (τ K) := (htail l hl).2
          have hlog_le : max (Real.log (f l / ∫ m, f m ∂μ)) 0 ≤
              max (Real.log (ρ * f (τ K) / ∫ m, f m ∂μ)) 0 :=
            max_le_max_right 0 (Real.log_le_log (div_pos (hf_pos l) hEf_pos)
              (div_le_div_of_nonneg_right hfl_lt.le hEf_pos.le))
          have hmul1 : f l * max (Real.log (f l / ∫ m, f m ∂μ)) 0 ≤ c :=
            mul_le_mul hfl_lt.le hlog_le (le_max_right _ _)
              (mul_nonneg (zero_le_one.trans hρ.le) (hf_pos _).le)
          exact mul_le_mul_of_nonneg_right hmul1 measureReal_nonneg
        · rw [Set.indicator_of_notMem hl, Set.indicator_of_notMem hl]
      calc ∑' l : ℕ, (Set.Ici (τ K)).indicator term l
          ≤ ∑' l : ℕ, (Set.Ici (τ K)).indicator (fun m ↦ c * μ.real {m}) l :=
            Summable.tsum_le_tsum hpt (hterm_sum.indicator _) hsum_ind
        _ = c * ∑' l : ℕ, (Set.Ici (τ K)).indicator (fun m ↦ μ.real {m}) l := by
            have hrew : (fun l : ℕ ↦ (Set.Ici (τ K)).indicator (fun m ↦ c * μ.real {m}) l) =
                fun l ↦ c * (Set.Ici (τ K)).indicator (fun m ↦ μ.real {m}) l := by
              ext l; simp [Set.indicator_apply]
            rw [hrew, tsum_mul_left]
        _ = gammaTerm μ f ρ τ K := by
            rw [tsum_indicator_measureReal_singleton]
            rfl
    have hfull : ∑' n : ℕ, term n = ∑' n : ℕ, (Set.Ici (τ 1)).indicator term n :=
      tsum_congr hsupp_Ici
    rw [hfull, sum_Ici_split_of_strictMono hK1 (fun k hk ↦ (hsteps k hk).1) term hterm_sum,
      Finset.sum_Ico_succ_top hK1]
    exact add_le_add (Finset.sum_le_sum hblock_le) hlast_le

private lemma sum_deltaTerm_le_birthDeathPEnergy (μ : Measure ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 2) {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k) (hf_mono : Monotone f)
    (hf_jumps : HasFiniteJumps f) {ρ : ℝ} {K : ℕ}
    (hsteps : ∀ k < K, jumpTime f ρ k < jumpTime f ρ (k + 1) ∧
      ρ * f (jumpTime f ρ k) ≤ f (jumpTime f ρ (k + 1)) ∧
      ∀ l ∈ Set.Ico (jumpTime f ρ k) (jumpTime f ρ (k + 1)),
        f (jumpTime f ρ k) ≤ f l ∧ f l < ρ * f (jumpTime f ρ k)) :
    ∑ k ∈ Finset.Ico 1 (K + 1), deltaTerm μ p f (jumpTime f ρ) k ≤
      birthDeathPEnergy μ p f := by
  let τ := jumpTime f ρ
  have hmono_τ : Monotone τ := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      rcases lt_or_ge b K with hlt | hge
      · exact ih.trans (hsteps b hlt).1.le
      · dsimp only [τ, jumpTime, nextJump]
        split_ifs with h
        · exact ih.trans (Nat.find_spec h).1.le
        · exact ih
  have hblock (k : ℕ) (hk : k ∈ Finset.Ico 1 (K + 1)) :
      deltaTerm μ p f τ k ≤
        ∑ l ∈ Finset.Ico (τ (k - 1)) (τ k),
          pLogSobolevBivar p (f l) (f (l + 1)) * μ.real {l} := by
    dsimp only [deltaTerm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hfl_ge : f (τ (k - 1)) ≤ f l := hf_mono (Finset.mem_Ico.mp hl).1
    have hker_nn : 0 ≤ pLogSobolevKernel p (f (l + 1) / f l) :=
      pLogSobolevKernel_nonneg hp (div_pos (hf_pos (l + 1)) (hf_pos l))
    rw [pLogSobolevBivar_def, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfl_ge hker_nn) measureReal_nonneg
  have hsum_Ico : ∀ M : ℕ,
      ∑ k ∈ Finset.Ico 1 (M + 1),
        ∑ l ∈ Finset.Ico (τ (k - 1)) (τ k),
          pLogSobolevBivar p (f l) (f (l + 1)) * μ.real {l} =
      ∑ l ∈ Finset.range (τ M), pLogSobolevBivar p (f l) (f (l + 1)) * μ.real {l} := by
    intro M
    induction M with
    | zero => simp [τ, jumpTime_zero]
    | succ M ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1), ih, Nat.add_sub_cancel,
        Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hmono_τ (Nat.lt_succ_self M).le)]
  obtain ⟨N, hN⟩ := hasFiniteJumps_iff.mp hf_jumps
  let M_end : ℕ := max (τ K) N
  have hconst_end : ∀ l ≥ M_end, f l = f M_end := fun l hl ↦ by
    rw [hN l ((le_max_right _ _).trans hl), hN M_end (le_max_right _ _)]
  calc ∑ k ∈ Finset.Ico 1 (K + 1), deltaTerm μ p f τ k
      ≤ ∑ k ∈ Finset.Ico 1 (K + 1),
          ∑ l ∈ Finset.Ico (τ (k - 1)) (τ k),
            pLogSobolevBivar p (f l) (f (l + 1)) * μ.real {l} :=
        Finset.sum_le_sum hblock
    _ = ∑ l ∈ Finset.range (τ K), pLogSobolevBivar p (f l) (f (l + 1)) * μ.real {l} :=
        hsum_Ico K
    _ ≤ ∑ l ∈ Finset.range M_end, pLogSobolevBivar p (f l) (f (l + 1)) * μ.real {l} :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (le_max_left _ _)) fun l _ _ ↦
            mul_nonneg (pLogSobolevBivar_nonneg hp (hf_pos l) (hf_pos (l + 1))) measureReal_nonneg
    _ = birthDeathPEnergy μ p f :=
        (birthDeathPEnergy_eq_sum_range_of_eq_on_Ici μ p hconst_end).symm

private lemma mul_bartheRobertoAlpha_le_deltaTerm (μ : Measure ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 2) {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k) (hf_mono : Monotone f)
    {ρ : ℝ} (hρ : 1 < ρ) {K : ℕ}
    (hsteps : ∀ k < K, jumpTime f ρ k < jumpTime f ρ (k + 1) ∧
      ρ * f (jumpTime f ρ k) ≤ f (jumpTime f ρ (k + 1)) ∧
      ∀ l ∈ Set.Ico (jumpTime f ρ k) (jumpTime f ρ (k + 1)),
        f (jumpTime f ρ k) ≤ f l ∧ f l < ρ * f (jumpTime f ρ k))
    {k : ℕ} (hk : k ∈ Finset.Ico 1 (K + 1)) :
    f (jumpTime f ρ (k - 1)) *
        bartheRobertoAlpha μ p
          (f (jumpTime f ρ k) / f (jumpTime f ρ (k - 1))) ρ (jumpTime f ρ k) ≤
      deltaTerm μ p f (jumpTime f ρ) k := by
  let τ := jumpTime f ρ
  have hk_mem := Finset.mem_Ico.mp hk
  have hk_lt : k - 1 < K := by omega
  have hstep := hsteps (k - 1) hk_lt
  have hsub1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_mem.1
  rw [hsub1] at hstep
  let t0 : ℕ := τ (k - 1)
  let t1 : ℕ := τ k
  have ht0_lt_t1 : t0 < t1 := hstep.1
  let g : ℕ → ℝ := fun s ↦ if s ≤ t0 then 1 else f s / f t0
  have hg_mem : g ∈ BartheRobertoSeq (f t1 / f t0) ρ t1 := by
    rw [mem_bartheRobertoSeq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [g]
    · intro s _
      dsimp only [g]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (one_le_div (hf_pos t0)).mpr (hf_mono (by omega))
      · omega
      · exact div_le_div_of_nonneg_right (hf_mono (Nat.le_succ s)) (hf_pos t0).le
    · dsimp only [g]
      split_ifs with h1
      · exact hρ
      · rw [div_lt_iff₀ (hf_pos t0)]
        exact (hstep.2.2 (t1 - 1)
          ⟨Nat.le_sub_one_of_lt ht0_lt_t1, Nat.sub_one_lt_of_lt ht0_lt_t1⟩).2
    · dsimp only [g]
      split_ifs with h1
      · exfalso; omega
      · exact le_rfl
  have halpha := bartheRobertoAlpha_le_of_mem (μ := μ) hp hg_mem
  have hsum_eq :
      (∑ s ∈ Finset.range t1, pLogSobolevKernel p (g (s + 1) / g s) * μ.real {s}) =
        ∑ l ∈ Finset.Ico t0 t1, pLogSobolevKernel p (f (l + 1) / f l) * μ.real {l} := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le t0) hstep.1.le]
    have hhead : ∑ s ∈ Finset.Ico 0 t0, pLogSobolevKernel p (g (s + 1) / g s) * μ.real {s} = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_lt : s < t0 := (Finset.mem_Ico.mp hs).2
      have hgs : g s = 1 := by simp [g, hs_lt.le]
      have hgs1 : g (s + 1) = 1 := by simp [g, Nat.succ_le_of_lt hs_lt]
      rw [hgs, hgs1, div_one, pLogSobolevKernel_apply_one, zero_mul]
    have htail_sum :
        ∑ s ∈ Finset.Ico t0 t1, pLogSobolevKernel p (g (s + 1) / g s) * μ.real {s} =
          ∑ l ∈ Finset.Ico t0 t1, pLogSobolevKernel p (f (l + 1) / f l) * μ.real {l} := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_ge : t0 ≤ s := (Finset.mem_Ico.mp hs).1
      have hgs : g s = f s / f t0 := by
        dsimp only [g]
        split_ifs with hle
        · have hst0 : s = t0 := le_antisymm hle hs_ge
          rw [hst0, div_self (hf_pos t0).ne']
        · rfl
      have hgs1 : g (s + 1) = f (s + 1) / f t0 := by simp [g, show ¬ (s + 1 ≤ t0) by omega]
      rw [hgs, hgs1, div_div_div_cancel_right₀ (hf_pos t0).ne']
    rw [hhead, zero_add, htail_sum]
  rw [hsum_eq] at halpha
  dsimp only [deltaTerm]
  exact mul_le_mul_of_nonneg_left halpha (hf_pos t0).le

end LevelSetDecomposition

/-! ### Moderate-jump (`B_3`) and large-jump (`B_2`) kernel-variational bounds -/

section BlockEstimates

private lemma moderate_jump_bound {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) {l : ℕ} (hl : 1 ≤ l) {x : ℝ}
    (hx_ge : suffRho μ ≤ x) :
    suffRho μ * x * Real.log x * μ.real (Set.Ici l) *
        (bartheRobertoAlpha μ p x (suffRho μ) l)⁻¹ ≤
      suffConstThree μ p := by
  have hp2 : p ∈ Set.Ioc 0 2 := ⟨hp.1, hp.2.trans one_le_two⟩
  set ρ : ℝ := suffRho μ
  set Cμ : ℝ := (muckenhouptMicloConst μ).toReal
  have hC_pos : 0 < Cμ := ENNReal.toReal_pos (muckenhouptMicloConst_pos hsupp).ne' hC.ne
  have hρ1 : 1 < ρ := one_lt_suffRho hsupp hC
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hx1 : 1 < x := hρ1.trans_le hx_ge
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ1
  have hα_pos : 0 < bartheRobertoAlpha μ p x ρ l :=
    bartheRobertoAlpha_pos hsupp hp2 hρ1 hx_ge hl
  have hTl_nn : 0 ≤ μ.real (Set.Ici l) := measureReal_nonneg
  have hprod_le_Cμ :
      μ.real (Set.Ici l) * ∑ s ∈ Finset.range l, (μ.real {s})⁻¹ ≤ Cμ := by
    have hfin : μ.real (Set.Ici l) * ∑ s ∈ Finset.range l, (μ.real {s})⁻¹ =
        (μ (Set.Ici l) * ∑ s ∈ Finset.range l, (μ {s})⁻¹).toReal := by
      rw [ENNReal.toReal_mul, measureReal_def, ENNReal.toReal_sum]
      · congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [ENNReal.toReal_inv, measureReal_def]
      · intro s _
        exact ENNReal.inv_ne_top.mpr (hsupp s)
    rw [hfin]
    have hle_enn : μ (Set.Ici l) * ∑ s ∈ Finset.range l, (μ {s})⁻¹ ≤
        muckenhouptMicloConst μ := by
      rw [muckenhouptMicloConst_def]
      exact le_iSup (fun n : {n : ℕ // 1 ≤ n} ↦
        μ (Set.Ici n.1) * ∑ s ∈ Finset.range n.1, (μ {s})⁻¹) ⟨l, hl⟩
    exact ENNReal.toReal_mono hC.ne hle_enn
  set M3 : ℝ := max 1 (max (ρ * Real.log ρ / pLogSobolevKernel p ρ)
    ((1 + Real.log ρ) / deriv (pLogSobolevKernel p) ρ))
  have hM3_nn : 0 ≤ M3 := zero_le_one.trans (le_max_left _ _)
  rcases le_or_gt x (ρ ^ 2) with hx_sq | hx_gt_sq
  · have hα_lb := inv_sum_inv_mul_sq_log_le_bartheRobertoAlpha (μ := μ) hsupp hp2 hρ1 hx_ge hl
    have hsum_pos : 0 < ∑ s ∈ Finset.range l, (μ.real {s})⁻¹ :=
      Finset.sum_pos (fun s _ ↦ inv_pos.mpr (measureReal_singleton_pos hsupp s))
        ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hinv_le : (bartheRobertoAlpha μ p x ρ l)⁻¹ ≤
        (∑ s ∈ Finset.range l, (μ.real {s})⁻¹) / Real.log x ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos), inv_mul_le_iff₀ hα_pos,
        ← div_le_iff₀ hsum_pos, div_eq_inv_mul]
      exact hα_lb
    have h1 : ρ * x * Real.log x * μ.real (Set.Ici l) *
        (bartheRobertoAlpha μ p x ρ l)⁻¹ ≤
        (ρ * x / Real.log x) * (μ.real (Set.Ici l) * ∑ s ∈ Finset.range l, (μ.real {s})⁻¹) := by
      calc ρ * x * Real.log x * μ.real (Set.Ici l) * (bartheRobertoAlpha μ p x ρ l)⁻¹
          ≤ ρ * x * Real.log x * μ.real (Set.Ici l) *
              ((∑ s ∈ Finset.range l, (μ.real {s})⁻¹) / Real.log x ^ 2) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (ρ * x / Real.log x) * (μ.real (Set.Ici l) * ∑ s ∈ Finset.range l, (μ.real {s})⁻¹) := by
            field_simp [hlogx_pos.ne']
    have h2 : ρ * x / Real.log x ≤ ρ ^ 3 / Real.log ρ := by
      have hnum : ρ * x ≤ ρ ^ 3 := by
        calc ρ * x ≤ ρ * ρ ^ 2 := mul_le_mul_of_nonneg_left hx_sq hρ0.le
          _ = ρ ^ 3 := by ring
      exact div_le_div₀ (by positivity) hnum hlogρ_pos (Real.log_le_log hρ0 hx_ge)
    have h3 : (ρ * x / Real.log x) *
        (μ.real (Set.Ici l) * ∑ s ∈ Finset.range l, (μ.real {s})⁻¹) ≤
        Cμ * (ρ ^ 3 / Real.log ρ) := by
      calc (ρ * x / Real.log x) *
              (μ.real (Set.Ici l) * ∑ s ∈ Finset.range l, (μ.real {s})⁻¹)
          ≤ (ρ ^ 3 / Real.log ρ) * Cμ :=
            mul_le_mul h2 hprod_le_Cμ (by positivity) (by positivity)
        _ = Cμ * (ρ ^ 3 / Real.log ρ) := mul_comm _ _
    dsimp only [suffConstThree]
    have hpos2 : 0 ≤ Cμ * (2 * ρ ^ 2 * M3) := by positivity
    linarith [show Cμ * (ρ ^ 3 / Real.log ρ + 2 * ρ ^ 2 * M3) =
      Cμ * (ρ ^ 3 / Real.log ρ) + Cμ * (2 * ρ ^ 2 * M3) by ring]
  · have hy_ge : ρ ≤ x * ρ⁻¹ := by
      rw [le_mul_inv_iff₀ hρ0]
      calc ρ * ρ = ρ ^ 2 := by ring
        _ ≤ x := hx_gt_sq.le
    have hy1 : 1 < x * ρ⁻¹ := hρ1.trans_le hy_ge
    have hy0 : 0 < x * ρ⁻¹ := zero_lt_one.trans hy1
    have hα_lb := pLogSobolevKernel_mul_le_bartheRobertoAlpha (μ := μ) hp2 hρ1 hx_ge hl
    have hker_pos : 0 < pLogSobolevKernel p (x * ρ⁻¹) :=
      pLogSobolevKernel_pos_of_ne_one hp2 hy0 hy1.ne'
    have hμlm_pos : 0 < μ.real {l - 1} := measureReal_singleton_pos hsupp (l - 1)
    have hinv_le : (bartheRobertoAlpha μ p x ρ l)⁻¹ ≤
        (pLogSobolevKernel p (x * ρ⁻¹) * μ.real {l - 1})⁻¹ :=
      inv_anti₀ (mul_pos hker_pos hμlm_pos) hα_lb
    have hmem_range : l - 1 ∈ Finset.range l := Finset.mem_range.mpr (by omega)
    have hratio_Cμ : μ.real (Set.Ici l) / μ.real {l - 1} ≤ Cμ := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun s ↦ (μ.real {s})⁻¹)
          (fun _ _ ↦ inv_nonneg.mpr measureReal_nonneg) hmem_range) hTl_nn).trans hprod_le_Cμ
    have hm_pos := mul_log_min_factor_pos hp2 hρ1
    set m : ℝ := min (pLogSobolevKernel p ρ / (ρ * Real.log ρ))
      (min (deriv (pLogSobolevKernel p) ρ / (1 + Real.log ρ)) 1)
    have hker_lb := mul_log_min_le_pLogSobolevKernel hp hρ1 hy_ge
    have hlogx_le : Real.log x ≤ 2 * Real.log (x * ρ⁻¹) := by
      have hx_le_sq : x ≤ (x * ρ⁻¹) ^ 2 := by
        have hstep : x * ρ ^ 2 ≤ x ^ 2 :=
          (mul_le_mul_of_nonneg_left hx_gt_sq.le hx0.le).trans_eq (sq x).symm
        calc x = (x * ρ ^ 2) * (ρ⁻¹) ^ 2 := by field_simp [hρ0.ne']
          _ ≤ x ^ 2 * (ρ⁻¹) ^ 2 := mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
          _ = (x * ρ⁻¹) ^ 2 := by ring
      exact (Real.log_le_log hx0 hx_le_sq).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
    have hm_inv_le : m⁻¹ ≤ M3 := by
      have hkerρ : 0 < pLogSobolevKernel p ρ := pLogSobolevKernel_pos_of_ne_one hp2 hρ0 hρ1.ne'
      have hderρ : 0 < deriv (pLogSobolevKernel p) ρ := deriv_pLogSobolevKernel_pos hp2 hρ1
      rw [inv_le_comm₀ hm_pos (zero_lt_one.trans_le (le_max_left _ _))]
      refine le_min ?_ (le_min ?_ ?_)
      · exact (inv_anti₀ (div_pos (mul_pos hρ0 hlogρ_pos) hkerρ)
          ((le_max_left _ _).trans (le_max_right _ _))).trans_eq (inv_div _ _)
      · exact (inv_anti₀ (div_pos (by linarith) hderρ)
          ((le_max_right _ _).trans (le_max_right _ _))).trans_eq (inv_div _ _)
      · exact inv_le_one_of_one_le₀ (le_max_left _ _)
    have hquot_le : ρ * x * Real.log x / pLogSobolevKernel p (x * ρ⁻¹) ≤ 2 * ρ ^ 2 * M3 := by
      have hlog_y_pos : 0 < Real.log (x * ρ⁻¹) := Real.log_pos hy1
      calc ρ * x * Real.log x / pLogSobolevKernel p (x * ρ⁻¹)
          ≤ ρ * x * Real.log x / ((x * ρ⁻¹) * Real.log (x * ρ⁻¹) * m) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hker_lb
        _ = m⁻¹ * (ρ ^ 2 * (Real.log x / Real.log (x * ρ⁻¹))) := by
            field_simp [hx0.ne', hρ0.ne', hlog_y_pos.ne', hm_pos.ne']
        _ ≤ M3 * (ρ ^ 2 * 2) := by
            refine mul_le_mul hm_inv_le (mul_le_mul_of_nonneg_left ?_ (sq_nonneg ρ))
              (by positivity) hM3_nn
            rw [div_le_iff₀ hlog_y_pos]; exact hlogx_le
        _ = 2 * ρ ^ 2 * M3 := by ring
    have hmain : ρ * x * Real.log x * μ.real (Set.Ici l) *
        (bartheRobertoAlpha μ p x ρ l)⁻¹ ≤ Cμ * (2 * ρ ^ 2 * M3) := by
      calc ρ * x * Real.log x * μ.real (Set.Ici l) * (bartheRobertoAlpha μ p x ρ l)⁻¹
          ≤ ρ * x * Real.log x * μ.real (Set.Ici l) *
              (pLogSobolevKernel p (x * ρ⁻¹) * μ.real {l - 1})⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (ρ * x * Real.log x / pLogSobolevKernel p (x * ρ⁻¹)) *
              (μ.real (Set.Ici l) / μ.real {l - 1}) := by
            rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
        _ ≤ (2 * ρ ^ 2 * M3) * Cμ :=
            mul_le_mul hquot_le hratio_Cμ (div_nonneg hTl_nn hμlm_pos.le) (by positivity)
        _ = Cμ * (2 * ρ ^ 2 * M3) := mul_comm _ _
    dsimp only [suffConstThree]
    have hpos1 : 0 ≤ Cμ * (ρ ^ 3 / Real.log ρ) := by positivity
    linarith [show Cμ * (ρ ^ 3 / Real.log ρ + 2 * ρ ^ 2 * M3) =
      Cμ * (ρ ^ 3 / Real.log ρ) + Cμ * (2 * ρ ^ 2 * M3) by ring]

private lemma large_jump_bound {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) (hhat : birthDeathPLogSobolevHatConst μ p < ⊤)
    {l : ℕ} (hl : 1 ≤ l) {x : ℝ}
    (hx_gt : (suffRho μ)⁻¹ * (μ.real (Set.Ici (l - 1)) / μ.real (Set.Ici l)) < x) :
    suffRho μ * x * Real.log (2 / μ.real (Set.Ici l)) * μ.real (Set.Ici l) *
        (bartheRobertoAlpha μ p x (suffRho μ) l)⁻¹ ≤
      suffConstTwo μ p := by
  have hp2 : p ∈ Set.Ioc 0 2 := ⟨hp.1, hp.2.trans one_le_two⟩
  set ρ : ℝ := suffRho μ
  set Cμ : ℝ := (muckenhouptMicloConst μ).toReal
  set Tlm : ℝ := μ.real (Set.Ici (l - 1))
  set Tl : ℝ := μ.real (Set.Ici l)
  have hC_pos : 0 < Cμ := ENNReal.toReal_pos (muckenhouptMicloConst_pos hsupp).ne' hC.ne
  have hρ1 : 1 < ρ := one_lt_suffRho hsupp hC
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hTl_pos : 0 < Tl := measureReal_Ici_pos hsupp l
  have hTlm_pos : 0 < Tlm := measureReal_Ici_pos hsupp (l - 1)
  have hμlm_pos : 0 < μ.real {l - 1} := measureReal_singleton_pos hsupp (l - 1)
  have hTl_le1 : Tl ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hlog2_pos : 0 < Real.log (2 / Tl) := by
    refine Real.log_pos ?_; rw [one_lt_div hTl_pos]; linarith
  have hsq_le := suffRho_sq_le_inv_mul_tail_ratio hsupp hC hl
  have hx_gt_sq : ρ ^ 2 < x := hsq_le.trans_lt hx_gt
  have hx0 : 0 < x := (sq_pos_of_pos hρ0).trans hx_gt_sq
  have hx_ge_ρ : ρ ≤ x := by
    have : ρ ≤ ρ ^ 2 := by nlinarith
    exact this.trans hx_gt_sq.le
  have hy_ge_ρ : ρ ≤ ρ⁻¹ ^ 2 * (Tlm / Tl) := by
    have h1 := mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hρ0.le)
    have hlhs : ρ⁻¹ * ρ ^ 2 = ρ := by field_simp [hρ0.ne']
    have hrhs : ρ⁻¹ * (ρ⁻¹ * (Tlm / Tl)) = ρ⁻¹ ^ 2 * (Tlm / Tl) := by ring
    rwa [hlhs, hrhs] at h1
  have hy_le_xρ : ρ⁻¹ ^ 2 * (Tlm / Tl) ≤ x * ρ⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hx_gt.le (inv_nonneg.mpr hρ0.le)
    have hlhs : ρ⁻¹ * (ρ⁻¹ * (Tlm / Tl)) = ρ⁻¹ ^ 2 * (Tlm / Tl) := by ring
    have hrhs : ρ⁻¹ * x = x * ρ⁻¹ := mul_comm _ _
    rwa [hlhs, hrhs] at h1
  set y : ℝ := ρ⁻¹ ^ 2 * (Tlm / Tl)
  have hy1 : 1 < y := hρ1.trans_le hy_ge_ρ
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hxρ1 : 1 < x * ρ⁻¹ := hy1.trans_le hy_le_xρ
  have hxρ0 : 0 < x * ρ⁻¹ := zero_lt_one.trans hxρ1
  have hsec := pLogSobolevKernel_div_le_mul_div hp2 hρ1 hy_ge_ρ hy_le_xρ
  have hHy_pos : 0 < pLogSobolevKernel p y := pLogSobolevKernel_pos_of_ne_one hp2 hy0 hy1.ne'
  have hHxρ_pos : 0 < pLogSobolevKernel p (x * ρ⁻¹) :=
    pLogSobolevKernel_pos_of_ne_one hp2 hxρ0 hxρ1.ne'
  have hρsub : 0 < ρ - 1 := sub_pos.mpr hρ1
  have hstep_sec :
      (ρ * x / pLogSobolevKernel p (x * ρ⁻¹)) * Tl ≤
        (ρ / (ρ - 1)) * (pLogSobolevKernel p y)⁻¹ * Tlm := by
    have hscale : 0 < (x * ρ⁻¹) * y * ρ ^ 2 * Tl /
        (pLogSobolevKernel p (x * ρ⁻¹) * pLogSobolevKernel p y) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsec hscale.le
    have hlhs : (pLogSobolevKernel p y / y) *
        ((x * ρ⁻¹) * y * ρ ^ 2 * Tl /
          (pLogSobolevKernel p (x * ρ⁻¹) * pLogSobolevKernel p y)) =
        (ρ * x / pLogSobolevKernel p (x * ρ⁻¹)) * Tl := by
      field_simp [hρ0.ne', hy0.ne', hHxρ_pos.ne', hHy_pos.ne']
    have hrhs : ((ρ / (ρ - 1)) * (pLogSobolevKernel p (x * ρ⁻¹) / (x * ρ⁻¹))) *
        ((x * ρ⁻¹) * y * ρ ^ 2 * Tl /
          (pLogSobolevKernel p (x * ρ⁻¹) * pLogSobolevKernel p y)) =
        (ρ / (ρ - 1)) * (pLogSobolevKernel p y)⁻¹ * Tlm := by
      have hcancel : (pLogSobolevKernel p (x * ρ⁻¹) / (x * ρ⁻¹)) *
          ((x * ρ⁻¹) * y * ρ ^ 2 * Tl /
            (pLogSobolevKernel p (x * ρ⁻¹) * pLogSobolevKernel p y)) =
          (pLogSobolevKernel p y)⁻¹ * (y * ρ ^ 2 * Tl) := by
        field_simp [hxρ0.ne', hHxρ_pos.ne', hHy_pos.ne']
        exact div_self hHxρ_pos.ne'
      have hy_prod : y * ρ ^ 2 * Tl = Tlm := by
        dsimp only [y]; field_simp [hρ0.ne', hTl_pos.ne']
      rw [mul_assoc, hcancel, hy_prod, ← mul_assoc]
    rwa [hlhs, hrhs] at hmul
  have hc_gt1 : 1 < ρ ^ 2 := one_lt_pow₀ hρ1 (by decide)
  have hscale_ker := pLogSobolevKernel_mul_min_le hp2 hρ1 hy_ge_ρ hc_gt1
  have hm'_pos := pLogSobolevKernel_mul_min_factor_pos hp2 hρ1 hc_gt1
  set m' : ℝ := min (pLogSobolevKernel p ρ / pLogSobolevKernel p (ρ * ρ ^ 2))
    (min (deriv (pLogSobolevKernel p) ρ / (ρ ^ 2 * deriv (pLogSobolevKernel p) (ρ * ρ ^ 2)))
      ((ρ ^ 2) ^ (-p⁻¹)))
  have hyc_eq : y * ρ ^ 2 = Tlm / Tl := by
    dsimp only [y]; field_simp [hρ0.ne']
  rw [hyc_eq] at hscale_ker
  have hHratio_pos : 0 < pLogSobolevKernel p (Tlm / Tl) := by
    have hr1 : 1 < Tlm / Tl := by
      rw [← hyc_eq]; nlinarith
    exact pLogSobolevKernel_pos_of_ne_one hp2 (zero_lt_one.trans hr1) hr1.ne'
  have hHy_inv : (pLogSobolevKernel p y)⁻¹ ≤ m'⁻¹ * (pLogSobolevKernel p (Tlm / Tl))⁻¹ := by
    rw [inv_le_comm₀ hHy_pos (mul_pos (inv_pos.mpr hm'_pos) (inv_pos.mpr hHratio_pos)),
      mul_inv, inv_inv, inv_inv, mul_comm]
    exact hscale_ker
  set M2 : ℝ := max (pLogSobolevKernel p (ρ ^ 3) / pLogSobolevKernel p ρ)
    (max (ρ ^ 2 * deriv (pLogSobolevKernel p) (ρ ^ 3) / deriv (pLogSobolevKernel p) ρ)
      (ρ ^ ((2 : ℝ) / p)))
  have hM2_nn : 0 ≤ M2 :=
    (div_nonneg (pLogSobolevKernel_nonneg hp2 (pow_pos hρ0 3))
      (pLogSobolevKernel_nonneg hp2 hρ0)).trans (le_max_left _ _)
  have hm'_inv_le : m'⁻¹ ≤ M2 := by
    have hρ3_eq : ρ * ρ ^ 2 = ρ ^ 3 := by ring
    have hkerρ : 0 < pLogSobolevKernel p ρ := pLogSobolevKernel_pos_of_ne_one hp2 hρ0 hρ1.ne'
    have hkerρ3 : 0 < pLogSobolevKernel p (ρ ^ 3) :=
      pLogSobolevKernel_pos_of_ne_one hp2 (pow_pos hρ0 3) (one_lt_pow₀ hρ1 (by decide)).ne'
    have hderρ : 0 < deriv (pLogSobolevKernel p) ρ := deriv_pLogSobolevKernel_pos hp2 hρ1
    have hderρ3 : 0 < deriv (pLogSobolevKernel p) (ρ ^ 3) :=
      deriv_pLogSobolevKernel_pos hp2 (one_lt_pow₀ hρ1 (by decide))
    have hM2_pos : 0 < M2 :=
      (div_pos hkerρ3 hkerρ).trans_le (le_max_left _ _)
    rw [inv_le_comm₀ hm'_pos hM2_pos]
    dsimp only [m']
    rw [hρ3_eq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [← inv_div]
      exact inv_anti₀ (div_pos hkerρ3 hkerρ) (le_max_left _ _)
    · rw [← inv_div]
      exact inv_anti₀ (div_pos (mul_pos (sq_pos_of_pos hρ0) hderρ3) hderρ)
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hrpow_eq : (ρ ^ ((2 : ℝ) / p))⁻¹ = (ρ ^ 2) ^ (-p⁻¹) := by
        rw [← Real.rpow_neg hρ0.le,
          show (ρ ^ 2 : ℝ) = ρ ^ ((2 : ℝ)) by norm_cast,
          ← Real.rpow_mul hρ0.le, div_eq_mul_inv, mul_neg]
      rw [← hrpow_eq]
      exact inv_anti₀ (Real.rpow_pos_of_pos hρ0 _)
        ((le_max_right _ _).trans (le_max_right _ _))
  have hα_pos : 0 < bartheRobertoAlpha μ p x ρ l :=
    bartheRobertoAlpha_pos hsupp hp2 hρ1 hx_ge_ρ hl
  have hα_lb := pLogSobolevKernel_mul_le_bartheRobertoAlpha (μ := μ) hp2 hρ1 hx_ge_ρ hl
  have hinv_α : (bartheRobertoAlpha μ p x ρ l)⁻¹ ≤
      (pLogSobolevKernel p (x * ρ⁻¹) * μ.real {l - 1})⁻¹ :=
    inv_anti₀ (mul_pos hHxρ_pos hμlm_pos) hα_lb
  have h_inv_nn : 0 ≤ (pLogSobolevKernel p (x * ρ⁻¹) * μ.real {l - 1})⁻¹ :=
    inv_nonneg.mpr (mul_pos hHxρ_pos hμlm_pos).le
  have hTlm_div : Tlm / μ.real {l - 1} ≤ 1 + Cμ :=
    measureReal_Ici_div_singleton_le hsupp hC (l - 1)
  have hterm_hat : (pLogSobolevKernel p (Tlm / Tl))⁻¹ * Real.log (2 / Tl) ≤
      (birthDeathPLogSobolevHatConst μ p).toReal := by
    have ht := birthDeathPLogSobolevTerm_le_toReal_hatConst hhat hl
    rwa [birthDeathPLogSobolevTerm_def] at ht
  calc ρ * x * Real.log (2 / Tl) * Tl * (bartheRobertoAlpha μ p x ρ l)⁻¹
      ≤ ρ * x * Real.log (2 / Tl) * Tl *
          (pLogSobolevKernel p (x * ρ⁻¹) * μ.real {l - 1})⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_α (by positivity)
    _ = ((ρ * x / pLogSobolevKernel p (x * ρ⁻¹)) * Tl) *
          (Real.log (2 / Tl) * (μ.real {l - 1})⁻¹) := by
        rw [mul_inv, div_eq_mul_inv]; ring
    _ ≤ ((ρ / (ρ - 1)) * (pLogSobolevKernel p y)⁻¹ * Tlm) *
          (Real.log (2 / Tl) * (μ.real {l - 1})⁻¹) :=
        mul_le_mul_of_nonneg_right hstep_sec (by positivity)
    _ = (ρ / (ρ - 1)) * (Tlm / μ.real {l - 1}) *
          ((pLogSobolevKernel p y)⁻¹ * Real.log (2 / Tl)) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ (ρ / (ρ - 1)) * (1 + Cμ) *
          ((M2 * (pLogSobolevKernel p (Tlm / Tl))⁻¹) * Real.log (2 / Tl)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hTlm_div (by positivity))
          (mul_le_mul_of_nonneg_right (hHy_inv.trans
            (mul_le_mul_of_nonneg_right hm'_inv_le (inv_nonneg.mpr hHratio_pos.le)))
            hlog2_pos.le)
          (by positivity) (by positivity)
    _ = (1 + Cμ) * (ρ / (ρ - 1)) * M2 *
          ((pLogSobolevKernel p (Tlm / Tl))⁻¹ * Real.log (2 / Tl)) := by ring
    _ ≤ (1 + Cμ) * (ρ / (ρ - 1)) * M2 * (birthDeathPLogSobolevHatConst μ p).toReal :=
        mul_le_mul_of_nonneg_left hterm_hat (by positivity)

private lemma gammaTerm_one_le {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) (hhat : birthDeathPLogSobolevHatConst μ p < ⊤)
    {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k)
    (hf_mono : Monotone f) (hf_jumps : HasFiniteJumps f) (hf0 : f 0 = 1) {K : ℕ} (hK : 1 ≤ K)
    (hsteps : ∀ k < K, jumpTime f (suffRho μ) k < jumpTime f (suffRho μ) (k + 1) ∧
      suffRho μ * f (jumpTime f (suffRho μ) k) ≤ f (jumpTime f (suffRho μ) (k + 1)) ∧
      ∀ l ∈ Set.Ico (jumpTime f (suffRho μ) k) (jumpTime f (suffRho μ) (k + 1)),
        f (jumpTime f (suffRho μ) k) ≤ f l ∧ f l < suffRho μ * f (jumpTime f (suffRho μ) k)) :
    gammaTerm μ f (suffRho μ) (jumpTime f (suffRho μ)) 1 ≤
      suffConstOne μ p * deltaTerm μ p f (jumpTime f (suffRho μ)) 1 := by
  have hp2 : p ∈ Set.Ioc 0 2 := ⟨hp.1, hp.2.trans one_le_two⟩
  set ρ : ℝ := suffRho μ
  let τ := jumpTime f ρ
  have hρ1 : 1 < ρ := one_lt_suffRho hsupp hC
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hρ2 : ρ ≤ 2 := suffRho_le_two μ
  have hstep1 := hsteps 0 hK
  rw [jumpTime_zero, hf0, mul_one] at hstep1
  set l : ℕ := τ 1
  set x : ℝ := f l
  have hl1 : 1 ≤ l := by
    dsimp only [l, τ]
    exact hstep1.1
  have hx_ge_ρ : ρ ≤ x := hstep1.2.1
  have hx1 : 1 < x := hρ1.trans_le hx_ge_ρ
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hTl_pos : 0 < μ.real (Set.Ici l) := measureReal_Ici_pos hsupp l
  have hf1 : ∀ n, 1 ≤ f n := fun n ↦ hf0 ▸ hf_mono (Nat.zero_le n)
  have hEf_ge1 : 1 ≤ ∫ n, f n ∂μ := one_le_integral_of_one_le μ hf_jumps.integrable hf1
  have hEf_pos : 0 < ∫ n, f n ∂μ := zero_lt_one.trans_le hEf_ge1
  have hα_pos : 0 < bartheRobertoAlpha μ p x ρ l := bartheRobertoAlpha_pos hsupp hp2 hρ1 hx_ge_ρ hl1
  have hα_delta := mul_bartheRobertoAlpha_le_deltaTerm μ hp2 hf_pos hf_mono hρ1 hsteps
    (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  rw [Nat.sub_self, jumpTime_zero, hf0, one_mul, div_one] at hα_delta
  have hδ_pos : 0 < deltaTerm μ p f τ 1 := hα_pos.trans_le hα_delta
  have hinv_α : (deltaTerm μ p f τ 1)⁻¹ ≤ (bartheRobertoAlpha μ p x ρ l)⁻¹ :=
    inv_anti₀ hα_pos hα_delta
  have h_inv_nn : 0 ≤ (bartheRobertoAlpha μ p x ρ l)⁻¹ := inv_nonneg.mpr hα_pos.le
  have hB2_nn := suffConstTwo_nonneg hsupp hC hp
  have hB3_pos := suffConstThree_pos hsupp hC hp
  rcases le_or_gt x (ρ⁻¹ * (μ.real (Set.Ici (l - 1)) / μ.real (Set.Ici l))) with _hx_le | hx_gt
  · have hlog_le : max (Real.log (ρ * x / ∫ n, f n ∂μ)) 0 ≤ 2 * Real.log x := by
      have harg_le : ρ * x / ∫ n, f n ∂μ ≤ x ^ 2 := by
        have h1 : ρ * x / ∫ n, f n ∂μ ≤ ρ * x := div_le_self (by positivity) hEf_ge1
        exact h1.trans (by nlinarith)
      have h2log : 0 ≤ 2 * Real.log x := mul_nonneg zero_le_two (Real.log_nonneg hx1.le)
      exact max_le ((Real.log_le_log (by positivity) harg_le).trans_eq
        (by rw [Real.log_pow]; push_cast; rfl)) h2log
    have hmod := moderate_jump_bound hsupp hC hp hl1 hx_ge_ρ
    have hgam_le : gammaTerm μ f ρ τ 1 ≤ suffConstOne μ p * deltaTerm μ p f τ 1 := by
      rw [← div_le_iff₀ hδ_pos, div_eq_mul_inv]
      dsimp only [gammaTerm, suffConstOne]
      calc ρ * x * max (Real.log (ρ * x / ∫ n, f n ∂μ)) 0 * μ.real (Set.Ici l) *
              (deltaTerm μ p f τ 1)⁻¹
          ≤ ρ * x * (2 * Real.log x) * μ.real (Set.Ici l) *
              (bartheRobertoAlpha μ p x ρ l)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_le (by positivity)) measureReal_nonneg)
              hinv_α (inv_nonneg.mpr hδ_pos.le) (by positivity)
        _ = 2 * (ρ * x * Real.log x * μ.real (Set.Ici l) *
              (bartheRobertoAlpha μ p x ρ l)⁻¹) := by ring
        _ ≤ 2 * suffConstThree μ p := mul_le_mul_of_nonneg_left hmod zero_le_two
        _ ≤ suffConstTwo μ p + 2 * suffConstThree μ p := by linarith
    exact hgam_le
  · have hmarkov := mul_measureReal_Ici_le_integral μ hf_pos hf_mono hf_jumps.integrable l
    have hlog2_nn : 0 ≤ Real.log (2 / μ.real (Set.Ici l)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hTl_pos]
      have : μ.real (Set.Ici l) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith
    have hlog_le : max (Real.log (ρ * x / ∫ n, f n ∂μ)) 0 ≤
        Real.log (2 / μ.real (Set.Ici l)) := by
      have harg_le : ρ * x / ∫ n, f n ∂μ ≤ 2 / μ.real (Set.Ici l) := by
        rw [div_le_div_iff₀ hEf_pos hTl_pos]
        calc ρ * x * μ.real (Set.Ici l)
            = ρ * (x * μ.real (Set.Ici l)) := by ring
          _ ≤ 2 * ∫ n, f n ∂μ := mul_le_mul hρ2 hmarkov (by positivity) zero_le_two
      exact max_le (Real.log_le_log (by positivity) harg_le) hlog2_nn
    have hlrg := large_jump_bound hsupp hC hp hhat hl1 hx_gt
    rw [← div_le_iff₀ hδ_pos, div_eq_mul_inv]
    dsimp only [gammaTerm, suffConstOne]
    calc ρ * x * max (Real.log (ρ * x / ∫ n, f n ∂μ)) 0 * μ.real (Set.Ici l) *
            (deltaTerm μ p f τ 1)⁻¹
        ≤ ρ * x * Real.log (2 / μ.real (Set.Ici l)) * μ.real (Set.Ici l) *
            (bartheRobertoAlpha μ p x ρ l)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_le (by positivity)) measureReal_nonneg)
            hinv_α (inv_nonneg.mpr hδ_pos.le) (by positivity)
      _ ≤ suffConstTwo μ p := hlrg
      _ ≤ suffConstTwo μ p + 2 * suffConstThree μ p := by linarith

private lemma gammaTerm_succ_le {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) (hhat : birthDeathPLogSobolevHatConst μ p < ⊤)
    {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k)
    (hf_mono : Monotone f) (hf_jumps : HasFiniteJumps f) (hf0 : f 0 = 1) {K : ℕ}
    (hsteps : ∀ k < K, jumpTime f (suffRho μ) k < jumpTime f (suffRho μ) (k + 1) ∧
      suffRho μ * f (jumpTime f (suffRho μ) k) ≤ f (jumpTime f (suffRho μ) (k + 1)) ∧
      ∀ l ∈ Set.Ico (jumpTime f (suffRho μ) k) (jumpTime f (suffRho μ) (k + 1)),
        f (jumpTime f (suffRho μ) k) ≤ f l ∧ f l < suffRho μ * f (jumpTime f (suffRho μ) k))
    {k : ℕ} (hk : k ∈ Finset.Ico 2 (K + 1)) :
    gammaTerm μ f (suffRho μ) (jumpTime f (suffRho μ)) k ≤
      (suffRho μ)⁻¹ * gammaTerm μ f (suffRho μ) (jumpTime f (suffRho μ)) (k - 1) +
        (suffConstTwo μ p + suffConstThree μ p) *
          deltaTerm μ p f (jumpTime f (suffRho μ)) k := by
  have hp2 : p ∈ Set.Ioc 0 2 := ⟨hp.1, hp.2.trans one_le_two⟩
  set ρ : ℝ := suffRho μ
  let τ := jumpTime f ρ
  have hρ1 : 1 < ρ := one_lt_suffRho hsupp hC
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hρ2 : ρ ≤ 2 := suffRho_le_two μ
  have hk_mem := Finset.mem_Ico.mp hk
  have hk_lt : k - 1 < K := by omega
  have hstep := hsteps (k - 1) hk_lt
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hstep
  set l : ℕ := τ k
  set f0 : ℝ := f (τ (k - 1))
  set f1 : ℝ := f l
  set x : ℝ := f1 / f0
  have hl1 : 1 ≤ l := by
    dsimp only [l, τ]
    have hlt_k : jumpTime f ρ (k - 1) < jumpTime f ρ k := hstep.1
    omega
  have hf0_pos : 0 < f0 := hf_pos _
  have hf1_pos : 0 < f1 := hf_pos _
  have hx_ge_ρ : ρ ≤ x := (le_div_iff₀ hf0_pos).mpr hstep.2.1
  have hx1 : 1 < x := hρ1.trans_le hx_ge_ρ
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hTl_pos : 0 < μ.real (Set.Ici l) := measureReal_Ici_pos hsupp l
  have hf1_ge1 : ∀ n, 1 ≤ f n := fun n ↦ hf0 ▸ hf_mono (Nat.zero_le n)
  have hEf_ge1 : 1 ≤ ∫ n, f n ∂μ := one_le_integral_of_one_le μ hf_jumps.integrable hf1_ge1
  have hEf_pos : 0 < ∫ n, f n ∂μ := zero_lt_one.trans_le hEf_ge1
  have hα_pos : 0 < bartheRobertoAlpha μ p x ρ l := bartheRobertoAlpha_pos hsupp hp2 hρ1 hx_ge_ρ hl1
  have hα_delta := mul_bartheRobertoAlpha_le_deltaTerm μ hp2 hf_pos hf_mono hρ1 hsteps
    (Finset.mem_Ico.mpr ⟨by omega, hk_mem.2⟩)
  have hδ_pos : 0 < deltaTerm μ p f τ k := (mul_pos hf0_pos hα_pos).trans_le hα_delta
  have hinv_δ : (deltaTerm μ p f τ k)⁻¹ ≤ (f0 * bartheRobertoAlpha μ p x ρ l)⁻¹ :=
    inv_anti₀ (mul_pos hf0_pos hα_pos) hα_delta
  have h_inv_nn : 0 ≤ (f0 * bartheRobertoAlpha μ p x ρ l)⁻¹ :=
    inv_nonneg.mpr (mul_pos hf0_pos hα_pos).le
  have hB2_nn := suffConstTwo_nonneg hsupp hC hp
  have hB3_pos := suffConstThree_pos hsupp hC hp
  rcases le_or_gt x (ρ⁻¹ * (μ.real (Set.Ici (l - 1)) / μ.real (Set.Ici l))) with hx_le | hx_gt
  · have hlog_split : max (Real.log (ρ * f1 / ∫ n, f n ∂μ)) 0 ≤
        max (Real.log (ρ * f0 / ∫ n, f n ∂μ)) 0 + Real.log x := by
      have hprod : ρ * f1 / ∫ n, f n ∂μ = (ρ * f0 / ∫ n, f n ∂μ) * x := by
        dsimp only [x]; field_simp [hf0_pos.ne', hEf_pos.ne']
      rw [hprod, Real.log_mul (by positivity) hx0.ne']
      exact max_le (add_le_add_left (le_max_left _ _) _)
        (add_nonneg (le_max_right _ _) (Real.log_nonneg hx1.le))
    have hf1_le : f1 ≤ ρ⁻¹ * (μ.real (Set.Ici (l - 1)) / μ.real (Set.Ici l)) * f0 := by
      have h1 := (div_le_iff₀ hf0_pos).mp hx_le
      simpa [f1, f0, x] using h1
    have hA : ρ * f1 * max (Real.log (ρ * f0 / ∫ n, f n ∂μ)) 0 * μ.real (Set.Ici l) ≤
        ρ⁻¹ * gammaTerm μ f ρ τ (k - 1) := by
      have hTlm_le : μ.real (Set.Ici (l - 1)) ≤ μ.real (Set.Ici (τ (k - 1))) := by
        refine measureReal_mono (Set.Ici_subset_Ici.mpr ?_)
        have hlt_k : jumpTime f ρ (k - 1) < jumpTime f ρ k := hstep.1
        change jumpTime f ρ (k - 1) ≤ jumpTime f ρ k - 1
        omega
      have hmul1 : f1 * μ.real (Set.Ici l) ≤ ρ⁻¹ * f0 * μ.real (Set.Ici (l - 1)) := by
        calc f1 * μ.real (Set.Ici l)
            ≤ (ρ⁻¹ * (μ.real (Set.Ici (l - 1)) / μ.real (Set.Ici l)) * f0) *
                μ.real (Set.Ici l) :=
              mul_le_mul_of_nonneg_right hf1_le hTl_pos.le
          _ = ρ⁻¹ * f0 * μ.real (Set.Ici (l - 1)) := by field_simp [hTl_pos.ne']
      dsimp only [gammaTerm]
      calc ρ * f1 * max (Real.log (ρ * f0 / ∫ n, f n ∂μ)) 0 * μ.real (Set.Ici l)
          = ρ * max (Real.log (ρ * f0 / ∫ n, f n ∂μ)) 0 * (f1 * μ.real (Set.Ici l)) := by ring
        _ ≤ ρ * max (Real.log (ρ * f0 / ∫ n, f n ∂μ)) 0 *
              (ρ⁻¹ * f0 * μ.real (Set.Ici (τ (k - 1)))) :=
            mul_le_mul_of_nonneg_left
              (hmul1.trans (mul_le_mul_of_nonneg_left hTlm_le (by positivity))) (by positivity)
        _ = ρ⁻¹ * (ρ * f0 * max (Real.log (ρ * f0 / ∫ n, f n ∂μ)) 0 *
              μ.real (Set.Ici (τ (k - 1)))) := by ring
    have hmod := moderate_jump_bound hsupp hC hp hl1 hx_ge_ρ
    have hB : ρ * f1 * Real.log x * μ.real (Set.Ici l) ≤
        suffConstThree μ p * deltaTerm μ p f τ k := by
      rw [← div_le_iff₀ hδ_pos, div_eq_mul_inv]
      calc ρ * f1 * Real.log x * μ.real (Set.Ici l) * (deltaTerm μ p f τ k)⁻¹
          ≤ ρ * f1 * Real.log x * μ.real (Set.Ici l) *
              (f0 * bartheRobertoAlpha μ p x ρ l)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_δ (by positivity)
        _ = ρ * x * Real.log x * μ.real (Set.Ici l) *
              (bartheRobertoAlpha μ p x ρ l)⁻¹ := by
            dsimp only [x]; rw [mul_inv]; field_simp [hf0_pos.ne']
        _ ≤ suffConstThree μ p := hmod
    have hgam_split : gammaTerm μ f ρ τ k ≤
        ρ * f1 * max (Real.log (ρ * f0 / ∫ n, f n ∂μ)) 0 * μ.real (Set.Ici l) +
          ρ * f1 * Real.log x * μ.real (Set.Ici l) := by
      dsimp only [gammaTerm]
      calc ρ * f1 * max (Real.log (ρ * f1 / ∫ n, f n ∂μ)) 0 * μ.real (Set.Ici l)
          ≤ ρ * f1 * (max (Real.log (ρ * f0 / ∫ n, f n ∂μ)) 0 + Real.log x) *
              μ.real (Set.Ici l) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_split (by positivity)) hTl_pos.le
        _ = ρ * f1 * max (Real.log (ρ * f0 / ∫ n, f n ∂μ)) 0 * μ.real (Set.Ici l) +
              ρ * f1 * Real.log x * μ.real (Set.Ici l) := by ring
    have hB3_le : suffConstThree μ p * deltaTerm μ p f τ k ≤
        (suffConstTwo μ p + suffConstThree μ p) * deltaTerm μ p f τ k :=
      mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
    linarith
  · have hmarkov := mul_measureReal_Ici_le_integral μ hf_pos hf_mono hf_jumps.integrable l
    have hlog2_nn : 0 ≤ Real.log (2 / μ.real (Set.Ici l)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hTl_pos]
      have : μ.real (Set.Ici l) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith
    have hlog_le : max (Real.log (ρ * f1 / ∫ n, f n ∂μ)) 0 ≤
        Real.log (2 / μ.real (Set.Ici l)) := by
      have harg_le : ρ * f1 / ∫ n, f n ∂μ ≤ 2 / μ.real (Set.Ici l) := by
        rw [div_le_div_iff₀ hEf_pos hTl_pos]
        calc ρ * f1 * μ.real (Set.Ici l)
            = ρ * (f1 * μ.real (Set.Ici l)) := by ring
          _ ≤ 2 * ∫ n, f n ∂μ := mul_le_mul hρ2 hmarkov (by positivity) zero_le_two
      exact max_le (Real.log_le_log (by positivity) harg_le) hlog2_nn
    have hlrg := large_jump_bound hsupp hC hp hhat hl1 hx_gt
    have hgam_le : gammaTerm μ f ρ τ k ≤ suffConstTwo μ p * deltaTerm μ p f τ k := by
      rw [← div_le_iff₀ hδ_pos, div_eq_mul_inv]
      dsimp only [gammaTerm]
      calc ρ * f1 * max (Real.log (ρ * f1 / ∫ n, f n ∂μ)) 0 * μ.real (Set.Ici l) *
              (deltaTerm μ p f τ k)⁻¹
          ≤ ρ * f1 * Real.log (2 / μ.real (Set.Ici l)) * μ.real (Set.Ici l) *
              (f0 * bartheRobertoAlpha μ p x ρ l)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hTl_pos.le)
              hinv_δ (inv_nonneg.mpr hδ_pos.le) (by positivity)
        _ = ρ * x * Real.log (2 / μ.real (Set.Ici l)) * μ.real (Set.Ici l) *
              (bartheRobertoAlpha μ p x ρ l)⁻¹ := by
            dsimp only [x]; rw [mul_inv]; field_simp [hf0_pos.ne']
        _ ≤ suffConstTwo μ p := hlrg
    have hgam_prev_nn : 0 ≤ ρ⁻¹ * gammaTerm μ f ρ τ (k - 1) :=
      mul_nonneg (inv_nonneg.mpr hρ0.le) (gammaTerm_nonneg μ hf_pos hρ0 τ (k - 1))
    have hB2_le : suffConstTwo μ p * deltaTerm μ p f τ k ≤
        (suffConstTwo μ p + suffConstThree μ p) * deltaTerm μ p f τ k :=
      mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
    linarith

private lemma sum_gammaTerm_le_suffBartheRobertoConst_mul_sum_deltaTerm
    {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) (hhat : birthDeathPLogSobolevHatConst μ p < ⊤)
    {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k)
    (hf_mono : Monotone f) (hf_jumps : HasFiniteJumps f) (hf0 : f 0 = 1) {K : ℕ}
    (hsteps : ∀ k < K, jumpTime f (suffRho μ) k < jumpTime f (suffRho μ) (k + 1) ∧
      suffRho μ * f (jumpTime f (suffRho μ) k) ≤ f (jumpTime f (suffRho μ) (k + 1)) ∧
      ∀ l ∈ Set.Ico (jumpTime f (suffRho μ) k) (jumpTime f (suffRho μ) (k + 1)),
        f (jumpTime f (suffRho μ) k) ≤ f l ∧ f l < suffRho μ * f (jumpTime f (suffRho μ) k)) :
    ∑ k ∈ Finset.Ico 1 (K + 1), gammaTerm μ f (suffRho μ) (jumpTime f (suffRho μ)) k ≤
      suffBartheRobertoConst μ p *
        ∑ k ∈ Finset.Ico 1 (K + 1), deltaTerm μ p f (jumpTime f (suffRho μ)) k := by
  set ρ : ℝ := suffRho μ
  let τ := jumpTime f ρ
  have hρ1 : 1 < ρ := one_lt_suffRho hsupp hC
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have h1ε_pos : 0 < 1 - ρ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hρ1)
  rcases eq_or_ne K 0 with rfl | hK0
  · simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
    set Sγ : ℝ := ∑ k ∈ Finset.Ico 1 (K + 1), gammaTerm μ f ρ τ k
    set Sδ : ℝ := ∑ k ∈ Finset.Ico 1 (K + 1), deltaTerm μ p f τ k
    have hδ_nonneg : ∀ k ∈ Finset.Ico 1 (K + 1), 0 ≤ deltaTerm μ p f τ k := by
      intro k hk
      have hk_mem := Finset.mem_Ico.mp hk
      have hα := mul_bartheRobertoAlpha_le_deltaTerm μ
        ⟨hp.1, hp.2.trans one_le_two⟩ hf_pos hf_mono hρ1 hsteps hk
      have hstep := hsteps (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk_mem.1] at hstep
      have hx_ge : ρ ≤ f (τ k) / f (τ (k - 1)) :=
        (le_div_iff₀ (hf_pos _)).mpr hstep.2.1
      have hl1 : 1 ≤ τ k := by
        have : 0 ≤ τ (k - 1) := Nat.zero_le _; have : τ (k - 1) < τ k := hstep.1; omega
      exact (mul_pos (hf_pos _) (bartheRobertoAlpha_pos hsupp
        ⟨hp.1, hp.2.trans one_le_two⟩ hρ1 hx_ge hl1)).le.trans hα
    have hrec_sum :
        ∑ k ∈ Finset.Ico 2 (K + 1), gammaTerm μ f ρ τ k ≤
          ρ⁻¹ * ∑ k ∈ Finset.Ico 2 (K + 1), gammaTerm μ f ρ τ (k - 1) +
            (suffConstTwo μ p + suffConstThree μ p) *
              ∑ k ∈ Finset.Ico 2 (K + 1), deltaTerm μ p f τ k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k hk ↦
        gammaTerm_succ_le hsupp hC hp hhat hf_pos hf_mono hf_jumps hf0 hsteps hk
    have hshift :
        ∑ k ∈ Finset.Ico 2 (K + 1), gammaTerm μ f ρ τ (k - 1) ≤ Sγ := by
      have heq : ∑ k ∈ Finset.Ico 2 (K + 1), gammaTerm μ f ρ τ (k - 1) =
          ∑ j ∈ Finset.Ico 1 K, gammaTerm μ f ρ τ j := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro k₁ hk₁ k₂ hk₂ h; have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega
        · intro j hj; have := Finset.mem_Ico.mp hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (Nat.le_succ K))
        fun j _ _ ↦ gammaTerm_nonneg μ hf_pos hρ0 τ j
    have hSγ_split : Sγ = gammaTerm μ f ρ τ 1 + ∑ k ∈ Finset.Ico 2 (K + 1), gammaTerm μ f ρ τ k :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < K + 1) _
    have hSδ_split : Sδ = deltaTerm μ p f τ 1 +
        ∑ k ∈ Finset.Ico 2 (K + 1), deltaTerm μ p f τ k :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < K + 1) _
    have hδ_tail_nn : 0 ≤ ∑ k ∈ Finset.Ico 2 (K + 1), deltaTerm μ p f τ k :=
      Finset.sum_nonneg fun k hk ↦ hδ_nonneg k (Finset.Ico_subset_Ico (by omega) le_rfl hk)
    have hδ_tail_le : ∑ k ∈ Finset.Ico 2 (K + 1), deltaTerm μ p f τ k ≤ Sδ := by
      linarith [hδ_nonneg 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
    have hδ1_le : deltaTerm μ p f τ 1 ≤ Sδ := by linarith
    have hγ1_le : gammaTerm μ f ρ τ 1 ≤ suffConstOne μ p * deltaTerm μ p f τ 1 :=
      gammaTerm_one_le hsupp hC hp hhat hf_pos hf_mono hf_jumps hf0 hK1 hsteps
    have hB2_nn := suffConstTwo_nonneg hsupp hC hp
    have hB3_pos := suffConstThree_pos hsupp hC hp
    have htel : (1 - ρ⁻¹) * Sγ ≤ (2 * suffConstTwo μ p + 3 * suffConstThree μ p) * Sδ := by
      have hstep1 : Sγ ≤ suffConstOne μ p * deltaTerm μ p f τ 1 +
          ρ⁻¹ * Sγ + (suffConstTwo μ p + suffConstThree μ p) * Sδ := by
        have hm1 : ρ⁻¹ * ∑ k ∈ Finset.Ico 2 (K + 1), gammaTerm μ f ρ τ (k - 1) ≤ ρ⁻¹ * Sγ :=
          mul_le_mul_of_nonneg_left hshift (inv_nonneg.mpr hρ0.le)
        have hm2 : (suffConstTwo μ p + suffConstThree μ p) *
            ∑ k ∈ Finset.Ico 2 (K + 1), deltaTerm μ p f τ k ≤
            (suffConstTwo μ p + suffConstThree μ p) * Sδ :=
          mul_le_mul_of_nonneg_left hδ_tail_le (by linarith)
        linarith
      have hstep2 : suffConstOne μ p * deltaTerm μ p f τ 1 ≤ suffConstOne μ p * Sδ :=
        mul_le_mul_of_nonneg_left hδ1_le (by dsimp only [suffConstOne]; linarith)
      dsimp only [suffConstOne] at hstep1 hstep2
      linarith [show (1 - ρ⁻¹) * Sγ = Sγ - ρ⁻¹ * Sγ by ring,
        show (2 * suffConstTwo μ p + 3 * suffConstThree μ p) * Sδ =
          (suffConstTwo μ p + 2 * suffConstThree μ p) * Sδ +
            (suffConstTwo μ p + suffConstThree μ p) * Sδ by ring]
    dsimp only [suffBartheRobertoConst]
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ε_pos, mul_comm Sγ]
    exact htel

end BlockEstimates

/-! ### Main sufficient condition and combined characterization -/

section MainSufficiency

/-- **Explicit-constant sufficient condition for birth–death `p`-log-Sobolev inequalities**:
for `p ∈ (0, 1]` and a fully supported probability measure `μ` on `ℕ` satisfying the birth–death
Poincaré inequality with `\hat{C} < ∞`, `μ` satisfies `SatisfiesBirthDeathPLogSobolev μ p C` with
explicit positive constant `C = 64 C_\mu (1 + \sqrt{\rho})^2 + 4 C_\rho`. -/
theorem satisfiesBirthDeathPLogSobolev_explicit_of_hatConst_lt_top
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0)
    {p C_P : ℝ} (hp : p ∈ Set.Ioc 0 1) (hP : SatisfiesBirthDeathPoincare μ C_P)
    (hhat : birthDeathPLogSobolevHatConst μ p < ⊤) :
    SatisfiesBirthDeathPLogSobolev μ p
      (64 * (muckenhouptMicloConst μ).toReal * (1 + Real.sqrt (suffRho μ)) ^ 2 +
        4 * suffBartheRobertoConst μ p) := by
  have hp2 : p ∈ Set.Ioc 0 2 := ⟨hp.1, hp.2.trans one_le_two⟩
  have hC : muckenhouptMicloConst μ < ⊤ :=
    (muckenhouptMicloConst_lt_top_iff_exists_satisfiesBirthDeathPoincare hsupp).mpr ⟨C_P, hP⟩
  have hρ1 : 1 < suffRho μ := one_lt_suffRho hsupp hC
  have hCρ_pos : 0 < suffBartheRobertoConst μ p := suffBartheRobertoConst_pos hsupp hC hp
  refine satisfiesBirthDeathPLogSobolev_of_bartheRoberto hsupp hC hρ1 hp2 hCρ_pos
    fun g hg_pos hg_mono hg_jumps ↦ ?_
  let f : ℕ → ℝ := fun n ↦ (g 0)⁻¹ * g n
  have hg0_pos : 0 < g 0 := hg_pos 0
  have hf_pos : ∀ k, 0 < f k := fun k ↦ mul_pos (inv_pos.mpr hg0_pos) (hg_pos k)
  have hf_mono : Monotone f := fun a b hab ↦
    mul_le_mul_of_nonneg_left (hg_mono hab) (inv_nonneg.mpr hg0_pos.le)
  have hf_jumps : HasFiniteJumps f := by
    obtain ⟨N, hN⟩ := hasFiniteJumps_iff.mp hg_jumps
    exact hasFiniteJumps_iff.mpr ⟨N, fun k hk ↦ by dsimp only [f]; rw [hN k hk]⟩
  have hf0 : f 0 = 1 := inv_mul_cancel₀ hg0_pos.ne'
  obtain ⟨K, hsteps, htail⟩ := exists_jumpCount hf_pos hf_mono hf_jumps hρ1
  have h1 := tailEntropy_le_sum_gammaTerm μ hf_pos hf_mono hf_jumps hf0 hρ1 hsteps htail
  have h2 := sum_gammaTerm_le_suffBartheRobertoConst_mul_sum_deltaTerm
    hsupp hC hp hhat hf_pos hf_mono hf_jumps hf0 hsteps
  have h3 := sum_deltaTerm_le_birthDeathPEnergy μ hp2 hf_pos hf_mono hf_jumps hsteps
  have h_norm :
      (∑' k : ℕ, if suffRho μ * (∫ n, f n ∂μ) ≤ f k
        then f k * Real.log (f k / ∫ n, f n ∂μ) * μ.real {k} else 0) ≤
        suffBartheRobertoConst μ p * birthDeathPEnergy μ p f :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hCρ_pos.le))
  have hEf_eq : ∫ n, f n ∂μ = (g 0)⁻¹ * ∫ n, g n ∂μ := integral_const_mul (g 0)⁻¹ g
  have hlhs_scale :
      (∑' k : ℕ, if suffRho μ * (∫ n, g n ∂μ) ≤ g k
        then g k * Real.log (g k / ∫ n, g n ∂μ) * μ.real {k} else 0) =
        g 0 * ∑' k : ℕ, if suffRho μ * (∫ n, f n ∂μ) ≤ f k
          then f k * Real.log (f k / ∫ n, f n ∂μ) * μ.real {k} else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hcond : (suffRho μ * (∫ n, g n ∂μ) ≤ g k) ↔ (suffRho μ * (∫ n, f n ∂μ) ≤ f k) := by
      rw [hEf_eq]
      dsimp only [f]
      rw [show suffRho μ * ((g 0)⁻¹ * ∫ n, g n ∂μ) = (g 0)⁻¹ * (suffRho μ * ∫ n, g n ∂μ) by ring,
        mul_le_mul_iff_right₀ (inv_pos.mpr hg0_pos)]
    by_cases hk : suffRho μ * (∫ n, g n ∂μ) ≤ g k
    · have hk' : suffRho μ * (∫ n, f n ∂μ) ≤ f k := hcond.mp hk
      simp only [hk, hk', ↓reduceIte]
      rw [hEf_eq]
      dsimp only [f]
      rw [div_mul_eq_div_div, mul_div_cancel_left₀ _ (inv_ne_zero hg0_pos.ne')]
      field_simp [hg0_pos.ne']
    · have hk' : ¬ suffRho μ * (∫ n, f n ∂μ) ≤ f k := mt hcond.mpr hk
      simp only [hk, ↓reduceIte]
      simp only [hk', ↓reduceIte, mul_zero]
  have hrhs_scale : birthDeathPEnergy μ p g = g 0 * birthDeathPEnergy μ p f := by
    have hgf : g = fun n ↦ g 0 * f n := funext fun n ↦ by
      dsimp only [f]; rw [mul_inv_cancel_left₀ hg0_pos.ne']
    rw [hgf, birthDeathPEnergy_const_mul μ p hg0_pos f]
    simp [hf0]
  rw [hlhs_scale, hrhs_scale]
  calc g 0 * (∑' k : ℕ, if suffRho μ * (∫ n, f n ∂μ) ≤ f k
          then f k * Real.log (f k / ∫ n, f n ∂μ) * μ.real {k} else 0)
      ≤ g 0 * (suffBartheRobertoConst μ p * birthDeathPEnergy μ p f) :=
        mul_le_mul_of_nonneg_left h_norm hg0_pos.le
    _ = suffBartheRobertoConst μ p * (g 0 * birthDeathPEnergy μ p f) := by ring

/-- **Sufficient condition for birth–death `p`-log-Sobolev inequalities**:
for `p ∈ (0, 1]` and a fully supported probability measure `μ` on `ℕ`, if `μ` satisfies the
birth–death Poincaré inequality with some constant `C_P > 0` and has finite diagnostic supremum
`\hat{C} < ∞`, then `μ` satisfies `SatisfiesBirthDeathPLogSobolev μ p C` for some `C > 0`. -/
theorem exists_satisfiesBirthDeathPLogSobolev_of_hatConst_lt_top
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0)
    {p C_P : ℝ} (hp : p ∈ Set.Ioc 0 1) (hP : SatisfiesBirthDeathPoincare μ C_P)
    (hhat : birthDeathPLogSobolevHatConst μ p < ⊤) :
    ∃ C > 0, SatisfiesBirthDeathPLogSobolev μ p C := by
  have hLS := satisfiesBirthDeathPLogSobolev_explicit_of_hatConst_lt_top hsupp hp hP hhat
  exact ⟨_, hLS.pos, hLS⟩

/-- **Combined sufficient and necessary conditions for birth–death `p`-log-Sobolev inequalities
on `ℕ`**:
1. If `μ` satisfies the birth–death Poincaré inequality and `\hat{C} < ∞`, then `μ` satisfies
   birth–death `p`-LS(`C`) for some `C > 0`.
2. If there exists a strictly increasing sequence `τ_0 < τ_1 < \dots` along which the block
   diagnostic sequence `\beta_n` diverges to `+∞`, then `μ` does not satisfy birth–death
   `p`-LS(`C`) for any `C : ℝ`. -/
theorem birthDeathPLogSobolev_sufficiency_and_necessity
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    ((∃ C_P > 0, SatisfiesBirthDeathPoincare μ C_P) →
      birthDeathPLogSobolevHatConst μ p < ⊤ →
      ∃ C > 0, SatisfiesBirthDeathPLogSobolev μ p C) ∧
    ((∃ τ : ℕ → ℕ, StrictMono τ ∧
        Tendsto (birthDeathPLogSobolevNecTerm μ p τ) atTop atTop) →
      ∀ C : ℝ, ¬ SatisfiesBirthDeathPLogSobolev μ p C) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C_P, _, hP⟩ hhat
    exact exists_satisfiesBirthDeathPLogSobolev_of_hatConst_lt_top hsupp hp hP hhat
  · rintro ⟨τ, hτ, htend⟩ C
    exact not_satisfiesBirthDeathPLogSobolev_of_tendsto_necTerm hsupp
      ⟨hp.1, hp.2.trans one_le_two⟩ hτ htend C

/-- **Poincaré necessity remark**: for any `p ∈ (0, 2]`, if a probability measure `μ` on `ℕ`
satisfies `SatisfiesBirthDeathPLogSobolev μ p C`, then `μ` satisfies
`SatisfiesBirthDeathPoincare μ C` with the same constant `C`. -/
theorem satisfiesBirthDeathPoincare_of_satisfiesBirthDeathPLogSobolev
    {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {p C : ℝ} (hp : p ∈ Set.Ioc 0 2) (hLS : SatisfiesBirthDeathPLogSobolev μ p C) :
    SatisfiesBirthDeathPoincare μ C :=
  hLS.satisfiesBirthDeathPoincare hp

end MainSufficiency

end Papers.arxiv_2309_01263

end
