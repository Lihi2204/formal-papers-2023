module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v2), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_04399.WeakGap

/-!
# Section 4.1 Preliminaries (Part 1): Parameters, Weights, and Two-Potential Interplay

This module formalizes the first half of Section 4.1 ("Preliminaries", `main.tex` lines 626–770) of
Dimitrios Los and Thomas Sauerwald, *Balanced Allocations in Batches: The Tower of Two Choices*
(`arXiv:2302.04399v2`), under standard Lean axioms.

## Main declarations

* Parameters & weight events (`gamma1Param`, `gamma2Param`, `weightCapS`, `strongGapDriftConst`,
  `weightGoodEvent`, `weightGoodEventS`) and Lemma 4.4 (`lem_many_h_i`, `many_h_i_S`,
  `batchMeasure_real_exists_weight_bad_le`).
* Lemma 4.5 (`lem_batched_gamma_1_poly_implies`) and `S`-based deterministic interplay bounds
  (`gammaPotential_gamma2_le_of_gamma1_le`, `abs_gammaPotential_gamma2_sub_le_S`,
  `gammaPotential_gamma1_le_two_mul_of_abs_sub_le_weightCapS`,
  `gammaPotential_gamma1_le_four_mul_of_abs_sub_le_two_weightCapS`,
  `abs_batchRawUpdate_sub_single_update_le`).

## Source correspondence

* `main.tex`, Section 4.1 (`lem:many_h_i`,
  `lem:batched_gamma_1_poly_implies`, lines 626–770): `lem_many_h_i`,
  `lem_batched_gamma_1_poly_implies`.
-/

public noncomputable section

namespace Papers.arxiv_2302_04399

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

/-! ### 1. Smoothing Parameters, Weight Events, and `lem_many_h_i` / `many_h_i_S` -/

/-- Smoothing parameter `γ₁ = (δ / (40 * S)) * √(n / (b * log n))` for `Γ₁` (line 626). -/
@[expose] def gamma1Param (δ S : ℝ) (n b : ℕ) : ℝ :=
  (δ / (40 * S)) * Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ)))
theorem gamma1Param_def (δ S : ℝ) (n b : ℕ) : gamma1Param δ S n b =
    (δ / (40 * S)) * Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) := rfl
@[simp, grind =] theorem gamma1Param_apply (δ S : ℝ) (n b : ℕ) : gamma1Param δ S n b =
    (δ / (40 * S)) * Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) := rfl

/-- Smoothing parameter `γ₂ = γ₁ / (8 * 30)` for `Γ₂` (line 626). -/
@[expose] def gamma2Param (δ S : ℝ) (n b : ℕ) : ℝ := gamma1Param δ S n b / (8 * 30)
theorem gamma2Param_def (δ S : ℝ) (n b : ℕ) :
    gamma2Param δ S n b = gamma1Param δ S n b / (8 * 30) := rfl
@[simp, grind =] theorem gamma2Param_apply (δ S : ℝ) (n b : ℕ) :
    gamma2Param δ S n b = gamma1Param δ S n b / (8 * 30) := rfl

/-- `S`-based per-ball weight threshold `35 * S * log n`, independent of `ζ`. -/
@[expose] def weightCapS (S : ℝ) (n : ℕ) : ℝ := 35 * S * Real.log (n : ℝ)
theorem weightCapS_def (S : ℝ) (n : ℕ) : weightCapS S n = 35 * S * Real.log (n : ℝ) := rfl
@[simp, grind =]
theorem weightCapS_apply (S : ℝ) (n : ℕ) : weightCapS S n = 35 * S * Real.log (n : ℝ) := rfl

/-- The linear threshold constant `c̃ = 2 * (8 * c(δ) / δ) = 16 * c(δ) / δ` (line 631). -/
@[expose] def strongGapDriftConst (δ : ℝ) : ℝ := 16 * hyperbolic_cosine_drift_const δ / δ
theorem strongGapDriftConst_def (δ : ℝ) :
    strongGapDriftConst δ = 16 * hyperbolic_cosine_drift_const δ / δ := rfl
@[simp, grind =] theorem strongGapDriftConst_apply (δ : ℝ) :
    strongGapDriftConst δ = 16 * hyperbolic_cosine_drift_const δ / δ := rfl

/-- Good weight event `ℋ^t = {w^t ≤ (15 / ζ) * log n}` at step `t` (line 676). -/
@[expose] def weightGoodEvent (ζ : ℝ) (n t : ℕ) : Set AllocTraj :=
  {ω | stepWeight t ω ≤ (15 / ζ) * Real.log (n : ℝ)}
theorem weightGoodEvent_def (ζ : ℝ) (n t : ℕ) :
    weightGoodEvent ζ n t = {ω | stepWeight t ω ≤ (15 / ζ) * Real.log (n : ℝ)} := rfl
@[simp, grind =] theorem mem_weightGoodEvent_iff (ζ : ℝ) (n t : ℕ) (ω : AllocTraj) :
    ω ∈ weightGoodEvent ζ n t ↔ stepWeight t ω ≤ (15 / ζ) * Real.log (n : ℝ) := Iff.rfl

/-- `S`-based good weight event `{0 ≤ w^t ∧ w^t ≤ 35 * S * log n}` at step `t`. -/
@[expose] def weightGoodEventS (S : ℝ) (n t : ℕ) : Set AllocTraj :=
  {ω | 0 ≤ stepWeight t ω ∧ stepWeight t ω ≤ weightCapS S n}
theorem weightGoodEventS_def (S : ℝ) (n t : ℕ) :
    weightGoodEventS S n t = {ω | 0 ≤ stepWeight t ω ∧ stepWeight t ω ≤ weightCapS S n} := rfl
@[simp, grind =] theorem mem_weightGoodEventS_iff (S : ℝ) (n t : ℕ) (ω : AllocTraj) :
    ω ∈ weightGoodEventS S n t ↔ 0 ≤ stepWeight t ω ∧ stepWeight t ω ≤ weightCapS S n := Iff.rfl

private lemma exp_le_inv_one_sub {t : ℝ} (ht : t < 1) : Real.exp t ≤ (1 - t)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr ht)]
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr <|
    (by rw [← Real.exp_nat_mul]; ring_nf : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 2) ▸
      (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_inv_one_sub (by norm_num)) 2).trans_lt
        (by norm_num)

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr <|
    (by rw [← Real.exp_nat_mul]; ring_nf : Real.exp (1 : ℝ) = Real.exp (1 / 6 : ℝ) ^ 6) ▸
      (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_inv_one_sub (by norm_num)) 6).trans_lt
        (by norm_num)

private lemma log_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast hn)

private lemma half_lt_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
  half_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma rpow_neg_eq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (k : ℕ)
    (hy : y = (k : ℝ) := by norm_num) : x ^ (-y) = (x ^ k)⁻¹ := by
  rw [hy, Real.rpow_neg hx, Real.rpow_natCast]

theorem exists_nat_const_mul_log_cube_add_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ + 1 ≤ n → A * (Real.log (n : ℝ)) ^ 3 + B ≤ (n : ℝ) := by
  refine ⟨max 2 ⌈(2 * A) ^ 4 * (256 : ℝ) ^ 3 + 2 * B⌉₊, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_c : (2 * A) ^ 4 * (256 : ℝ) ^ 3 + 2 * B ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (le_max_right 2 _) (le_trans (Nat.le_succ _) hn))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog4 : (Real.log (n : ℝ)) ^ 4 ≤ 256 * (n : ℝ) := by
    have h1 : (Real.log (n : ℝ) / 4) ^ 4 ≤ (Real.exp (Real.log (n : ℝ) / 4)) ^ 4 :=
      pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (Real.log (n : ℝ) / 4)]) 4
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (Real.log (n : ℝ) / 4) = Real.log (n : ℝ) by
      push_cast; ring, Real.exp_log (by linarith), div_pow] at h1
    linarith
  have h4 : (2 * A * (Real.log (n : ℝ)) ^ 3) ^ 4 ≤ (n : ℝ) ^ 4 := calc
    _ = (2 * A) ^ 4 * ((Real.log (n : ℝ)) ^ 4) ^ 3 := by ring
    _ ≤ (2 * A) ^ 4 * (256 * (n : ℝ)) ^ 3 := by gcongr
    _ = ((2 * A) ^ 4 * (256 : ℝ) ^ 3) * (n : ℝ) ^ 3 := by ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (n : ℝ) ^ 4 := by ring
  linarith [(pow_le_pow_iff_left₀ (by positivity) (by linarith) (by norm_num : 4 ≠ 0)).mp h4,
    show 0 ≤ (2 * A) ^ 4 * (256 : ℝ) ^ 3 by positivity]

theorem gamma1_mul_log_eq {δ S : ℝ} (hS0 : 0 < S) {n b : ℕ} (hn : 2 ≤ n)
    (hb : 0 < (b : ℝ)) : let ε := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
    Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ) = ε ∧
    ε * Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) = (n : ℝ) / (b : ℝ) ∧
    ε * gamma1Param δ S n b * ((b : ℝ) / (n : ℝ)) = δ / (40 * S) ∧
    gamma1Param δ S n b / ε = δ / (40 * S * Real.log (n : ℝ)) := by
  intro ε; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos := log_pos_of_two_le hn; have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ) = ε :=
    (pow_left_inj₀ (by positivity) hε_pos.le (by norm_num : 2 ≠ 0)).mp <| by
      dsimp only [ε]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hb.ne', hlog_pos.ne']
  have h2 : ε * Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) = (n : ℝ) / (b : ℝ) := by
    dsimp only [ε]; rw [← Real.sqrt_mul (by positivity), show (((n : ℝ) / (b : ℝ)) *
      Real.log (n : ℝ)) * ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) = ((n : ℝ) / (b : ℝ)) ^ 2 by
        field_simp [hb.ne', hlog_pos.ne'], Real.sqrt_sq (by positivity)]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [gamma1Param_apply, show ε * ((δ / (40 * S)) * _) * ((b : ℝ) / (n : ℝ)) = (δ / (40 * S)) *
      (ε * Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ)))) * ((b : ℝ) / (n : ℝ)) by ring, h2]
    field_simp [hb.ne', hn_pos.ne']
  · rw [gamma1Param_apply, show (δ / (40 * S)) * _ / ε = (δ / (40 * S * Real.log (n : ℝ))) *
      (Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ)) / ε by
        field_simp [hS0.ne', hlog_pos.ne'], h1]; field_simp [hε_pos.ne']

theorem strongGapDriftConst_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < strongGapDriftConst δ :=
  div_pos (mul_pos (by norm_num) (hyperbolic_cosine_drift_const_pos hδ1)) hδ0

theorem strongGapDriftConst_ge_256 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    256 ≤ strongGapDriftConst δ := by
  rw [strongGapDriftConst_apply, hyperbolic_cosine_drift_const_apply]
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [show 16 * (16 / (1 - δ)) / δ = 256 / (δ * (1 - δ)) by field_simp; norm_num,
    le_div_iff₀ (mul_pos hδ0 h1δ)]; nlinarith

theorem weightCapS_nonneg {S : ℝ} (hS : 0 ≤ S) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ weightCapS S n :=
  mul_nonneg (mul_nonneg (by norm_num) hS) (Real.log_nonneg (by exact_mod_cast hn))

theorem gamma1Param_pos {δ S : ℝ} (hδ0 : 0 < δ) (hS0 : 0 < S) {n b : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) : 0 < gamma1Param δ S n b := by
  rw [gamma1Param_apply]; have := log_pos_of_two_le hn; positivity

theorem gamma2Param_pos {δ S : ℝ} (hδ0 : 0 < δ) (hS0 : 0 < S) {n b : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) : 0 < gamma2Param δ S n b :=
  div_pos (gamma1Param_pos hδ0 hS0 hn hb) (by norm_num)

theorem gamma2Param_le_gamma1Param {δ S : ℝ} (hδ0 : 0 ≤ δ) (hS0 : 0 < S) (n b : ℕ) :
    gamma2Param δ S n b ≤ gamma1Param δ S n b := by
  rw [gamma2Param_apply, gamma1Param_apply]; linarith [show 0 ≤ (δ / (40 * S)) *
    Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) by positivity]

private lemma gamma1Param_mul_log_le {δ S : ℝ} (hδ0 : 0 < δ) (hS0 : 0 < S) {n b : ℕ}
    (hn : 2 ≤ n) (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) :
    gamma1Param δ S n b * (S * Real.log (n : ℝ)) ≤ δ / (40 * Real.sqrt 2) := by
  have hlog_pos := log_pos_of_two_le hn
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb
  have hdiv : (n : ℝ) / ((b : ℝ) * Real.log (n : ℝ)) ≤ 1 / (2 * (Real.log (n : ℝ)) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hsqrt : Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) ≤
      1 / (Real.sqrt 2 * Real.log (n : ℝ)) := (Real.sqrt_le_sqrt hdiv).trans_eq <| by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hlog_pos.le]
  rw [gamma1Param_apply]
  calc (δ / (40 * S)) * Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) * (S * Real.log (n : ℝ))
      ≤ (δ / (40 * S)) * (1 / (Real.sqrt 2 * Real.log (n : ℝ))) * (S * Real.log (n : ℝ)) := by
        gcongr
    _ = δ / (40 * Real.sqrt 2) := by field_simp [hS0.ne', hlog_pos.ne']

theorem gamma1Param_le_inv_four_S {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 1 ≤ S)
    {n b : ℕ} (hn : 2 ≤ n) (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) :
    gamma1Param δ S n b ≤ 1 / (4 * S) := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS; have hlog_pos := log_pos_of_two_le hn
  have hlog_half := half_lt_log_of_two_le hn; have h1 := gamma1Param_mul_log_le hδ0 hS0 hn hb
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
  have h2 : δ / (40 * Real.sqrt 2) ≤ 1 / 40 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
  rw [le_div_iff₀ (by positivity)]; exact le_of_mul_le_mul_right (by linarith) hlog_pos

private lemma gamma_lt_min_half_zeta_one_of_le_inv_four_S {μ : Measure ℝ} {ζ S γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hγ : γ ≤ 1 / (4 * S)) : γ < min (ζ / 2) 1 := by
  have hζ0 : 0 < ζ := hμ.1.2.1; have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS_inv : 1 / ζ ≤ S := (le_max_right 1 (1 / ζ)).trans hμ.2.1
  have hS0 : 0 < S := by linarith
  have h1S : 1 / S ≤ ζ := (div_le_iff₀ hS0).mpr (by rwa [div_le_iff₀ hζ0, mul_comm] at hS_inv)
  have h1 : 1 / (4 * S) ≤ ζ / 4 := by
    rw [show 1 / (4 * S) = (1 / S) / 4 by ring]
    exact div_le_div_of_nonneg_right h1S (by norm_num)
  have h2 : 1 / (4 * S) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  exact lt_min (by linarith) (by linarith)

theorem gamma1Param_lt_min_half_zeta_one {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1) {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) : gamma1Param δ S n b < min (ζ / 2) 1 :=
  gamma_lt_min_half_zeta_one_of_le_inv_four_S hμ
    (gamma1Param_le_inv_four_S hδ0 hδ1 ((le_max_left 1 (1 / ζ)).trans hμ.2.1) hn hb)

theorem gamma2Param_lt_min_half_zeta_one {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1) {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) : gamma2Param δ S n b < min (ζ / 2) 1 :=
  lt_of_le_of_lt (gamma2Param_le_gamma1Param hδ0.le
    (zero_lt_one.trans_le ((le_max_left 1 (1 / ζ)).trans hμ.2.1)) n b)
    (gamma1Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn hb)

theorem measurableSet_weightGoodEvent (ζ : ℝ) (n t : ℕ) : MeasurableSet (weightGoodEvent ζ n t) :=
  ((measurable_stepWeight_filtration (Nat.lt_succ_self t)).mono (allocFiltration.le _) le_rfl)
    measurableSet_Iic

theorem measurableSet_weightGoodEventS (S : ℝ) (n t : ℕ) : MeasurableSet (weightGoodEventS S n t) :=
  ((measurable_stepWeight_filtration (Nat.lt_succ_self t)).mono (allocFiltration.le _) le_rfl)
    measurableSet_Icc

theorem weightGoodEvent_subset_weightGoodEventS_of_nonneg {ζ S : ℝ} (hζ : 0 < ζ)
    (hS : 1 / ζ ≤ S) {n t : ℕ} (hn : 1 ≤ n) {ω : AllocTraj} (hw0 : 0 ≤ stepWeight t ω)
    (hω : ω ∈ weightGoodEvent ζ n t) : ω ∈ weightGoodEventS S n t := by
  rw [mem_weightGoodEventS_iff]; rw [mem_weightGoodEvent_iff] at hω
  have h15 : 15 / ζ ≤ 35 * S := by
    rw [show 15 / ζ = 15 * (1 / ζ) by ring]; linarith [show 0 ≤ S by linarith [div_pos one_pos hζ]]
  exact ⟨hw0, hω.trans ((mul_le_mul_of_nonneg_right h15
    (Real.log_nonneg (by exact_mod_cast hn))).trans_eq (weightCapS_apply _ _).symm)⟩

private lemma measureReal_preimage_eq_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {μ : Measure α} {f : Ω → α}
    (hf : HasLaw f μ P) (hf_meas : Measurable f) {A : Set α} (hA : MeasurableSet A) :
    P.real (f ⁻¹' A) = μ.real A := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hf_meas hA, hf.map_eq]

theorem measureReal_biUnion_finset_le_sum {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (S : Finset α) (E : α → Set Ω) :
    P.real (⋃ s ∈ S, E s) ≤ ∑ s ∈ S, P.real (E s) := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
    (measure_biUnion_finset_le S E)).trans_eq
    (by rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]; rfl)

private lemma nat_pow_le_exp_of_mul_log_lt {n k : ℕ} (hn_pos : (0 : ℝ) < n) {θ w : ℝ}
    (hlt : (k : ℝ) * Real.log (n : ℝ) < θ * w) : (n : ℝ) ^ k ≤ Real.exp (θ * w) := by
  rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hlt.le

private lemma measureReal_exp_ge_pow_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {θ C : ℝ} {n : ℕ} (hn : 0 < n) (hint : Integrable (fun w : ℝ ↦ Real.exp (θ * w)) μ)
    (hM : (∫ w : ℝ, Real.exp (θ * w) ∂μ) ≤ C) (y : ℝ) (k : ℕ)
    (hy : y = (k : ℝ) := by norm_num) {A : Set ℝ}
    (hA : A ⊆ {w : ℝ | (n : ℝ) ^ k ≤ Real.exp (θ * w)}) : μ.real A ≤ C * (n : ℝ) ^ (-y) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (measureReal_mono hA (measure_ne_top μ _)).trans ?_
  rw [rpow_neg_eq hn_pos.le y k hy, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hn_pos k), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦
    (Real.exp_pos _).le) hint ((n : ℝ) ^ k)).trans hM

theorem biInter_Icc_ge_one_sub_rpow_neg_ten {P : Measure AllocTraj}
    [IsProbabilityMeasure P] {n t₀ t₁ : ℕ} {ev : ℕ → Set AllocTraj} (hn : 2 ≤ n)
    (k : ℕ) (hk : 14 ≤ k) (A B C : ℝ) (hm : ∀ s ∈ Finset.Icc t₀ t₁, MeasurableSet (ev s))
    (hstep : ∀ s ∈ Finset.Icc t₀ t₁, P.real (ev s)ᶜ ≤ C * (n : ℝ) ^ (-(k : ℝ)))
    (hcard : ((t₁ + 1 - t₀ : ℕ) : ℝ) * C ≤ (A * (Real.log (n : ℝ)) ^ 3 + B) * (n : ℝ) ^ 3)
    (hbound : A * (Real.log (n : ℝ)) ^ 3 + B ≤ (n : ℝ)) :
    1 - (n : ℝ) ^ (-10 : ℝ) ≤ P.real (⋂ s ∈ Finset.Icc t₀ t₁, ev s) := by
  have hcompl := probReal_compl_eq_one_sub (μ := P) (Finset.measurableSet_biInter _ hm)
  rw [show (⋂ s ∈ Finset.Icc t₀ t₁, ev s)ᶜ = ⋃ s ∈ Finset.Icc t₀ t₁, (ev s)ᶜ by ext ω; simp]
    at hcompl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hX : ((t₁ + 1 - t₀ : ℕ) : ℝ) * C ≤ (n : ℝ) ^ 4 :=
    hcard.trans ((mul_le_mul_of_nonneg_right hbound (pow_nonneg hn_pos.le 3)).trans_eq (by ring))
  have hsum : ∑ s ∈ Finset.Icc t₀ t₁, P.real (ev s)ᶜ ≤ (n : ℝ) ^ (-10 : ℝ) := calc
    _ ≤ ((t₁ + 1 - t₀ : ℕ) : ℝ) * C * (n : ℝ) ^ (-(k : ℝ)) := (Finset.sum_le_sum hstep).trans_eq
        (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_assoc])
    _ ≤ (n : ℝ) ^ (4 : ℕ) * ((n : ℝ) ^ k)⁻¹ := by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right hX (by positivity)
    _ ≤ (n : ℝ) ^ (4 : ℕ) * ((n : ℝ) ^ 14)⁻¹ := by gcongr; exact_mod_cast (by omega : 1 ≤ n)
    _ = (n : ℝ) ^ (-10 : ℝ) := by
        rw [rpow_neg_eq hn_pos.le 10 10]; field_simp [hn_pos.ne']
  linarith [measureReal_biUnion_finset_le_sum P (Finset.Icc t₀ t₁) (fun s ↦ (ev s)ᶜ)]

/-- **Lemma 4.4 (`\label{lem:many_h_i}`, lines 680–685)**: for any `IsWeightDist μ ζ`, for large
`n` and any `[t₀, t₁]` with `t₁ ≤ t₀ + ⌊n^3 * log^3 n⌋₊`,
`P[⋂_{s ∈ [t₀, t₁]} ℋ^s] ≥ 1 - n^{-10}`. -/
theorem lem_many_h_i {μ : Measure ℝ} {ζ : ℝ} (hμ : IsWeightDist μ ζ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ + 1 ≤ n → ∀ t₀ t₁ : ℕ,
      t₁ ≤ t₀ + ⌊(n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 3⌋₊ →
      1 - (n : ℝ) ^ (-10 : ℝ) ≤
        (allocMeasure μ).real (⋂ s ∈ Finset.Icc t₀ t₁, weightGoodEvent ζ n s) := by
  have : IsProbabilityMeasure μ := hμ.1; have hζ0 : 0 < ζ := hμ.2.1
  set M : ℝ := ∫ w : ℝ, Real.exp (ζ * w) ∂μ
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  rcases exists_nat_const_mul_log_cube_add_le hM_nn hM_nn with ⟨N₀, _, hN₀_bound⟩
  refine ⟨N₀, fun n hn t₀ t₁ ht₁ ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_nn := (log_pos_of_two_le hn2).le
  refine biInter_Icc_ge_one_sub_rpow_neg_ten hn2 15 (by norm_num) M M M
    (fun s _ ↦ measurableSet_weightGoodEvent ζ n s) (fun s _ ↦ ?_) ?_ (hN₀_bound n hn)
  · rw [show (weightGoodEvent ζ n s)ᶜ = (stepWeight s) ⁻¹' Set.Ioi ((15 / ζ) * Real.log (n : ℝ))
        by ext ω; simp [mem_weightGoodEvent_iff],
      measureReal_preimage_eq_of_hasLaw (hasLaw_stepWeight μ s)
        ((measurable_stepWeight_filtration (Nat.lt_succ_self s)).mono (allocFiltration.le _) le_rfl)
        measurableSet_Ioi]
    refine measureReal_exp_ge_pow_le (by omega) hμ.2.2.2.2.2 le_rfl 15 15 (by norm_num)
      fun w hw ↦ nat_pow_le_exp_of_mul_log_lt hn_pos ?_
    simpa only [show ζ * ((15 / ζ) * Real.log (n : ℝ)) = ((15 : ℕ) : ℝ) * Real.log (n : ℝ) by
      push_cast; field_simp [hζ0.ne']] using mul_lt_mul_of_pos_left (show _ < w from hw) hζ0
  · have h1 : ((t₁ + 1 - t₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 3 + 1 :=
      (Nat.cast_le.mpr (by omega :
        t₁ + 1 - t₀ ≤ ⌊(n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 3⌋₊ + 1)).trans
        (by push_cast; linarith [Nat.floor_le (by positivity :
          0 ≤ (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 3)])
    nlinarith [mul_le_mul_of_nonneg_right h1 hM_nn,
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n) (n := 3)]

private lemma mu_weight_bad_le {μ : Measure ℝ} {ζ S : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    {n : ℕ} (hn : 2 ≤ n) :
    μ.real (Set.Icc (0 : ℝ) (weightCapS S n))ᶜ ≤ 2 * (n : ℝ) ^ (-14 : ℝ) := by
  have : IsProbabilityMeasure μ := hμ.1.1; have hζ0 : 0 < ζ := hμ.1.2.1
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS_inv : 1 / ζ ≤ S := (le_max_right 1 (1 / ζ)).trans hμ.2.1
  have hS0 : 0 < S := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); let θ : ℝ := 2 / (5 * S)
  have h1S : 1 / S ≤ ζ := (div_le_iff₀ hS0).mpr (by rwa [div_le_iff₀ hζ0, mul_comm] at hS_inv)
  have hθ_mem : θ ∈ Set.Ioo 0 (min (ζ / 2) 1) := by
    refine ⟨by positivity, lt_min ?_ (by rw [div_lt_one (by positivity)]; linarith)⟩
    have : 2 / (5 * S) < 1 / (2 * S) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    linarith [show (1 / (2 * S) : ℝ) ≤ ζ / 2 by
      rw [show 1 / (2 * S) = (1 / S) / 2 by ring]; linarith]
  rcases hμ.2.2 θ hθ_mem 1 ⟨by norm_num, le_rfl⟩ with ⟨hint_θ, hmgf_θ⟩
  have hmgf_lt : (∫ w : ℝ, Real.exp (θ * w) ∂μ) ≤ 2 := by
    have h1 : (∫ w : ℝ, Real.exp (θ * w) ∂μ) ≤ 1 + θ + S * θ ^ 2 := by
      simpa only [mul_one, one_pow] using hmgf_θ
    have hθ_le : θ ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hSθ2 : S * θ ^ 2 ≤ 4 / 25 := by
      rw [show S * θ ^ 2 = 4 / (25 * S) by dsimp only [θ]; field_simp [hS0.ne']; ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hneg0 : μ.real {w : ℝ | ¬ (0 ≤ w)} = 0 := by
    rw [measureReal_def, ae_iff.mp hμ.1.2.2.1, ENNReal.toReal_zero]
  have hprob_le := measureReal_exp_ge_pow_le (by omega : 0 < n)
    (by simpa only [mul_one] using hint_θ) hmgf_lt 14 14 (by norm_num)
    (A := {w : ℝ | weightCapS S n < w}) fun w hw ↦ nat_pow_le_exp_of_mul_log_lt hn_pos <| by
      have hid : θ * weightCapS S n = ((14 : ℕ) : ℝ) * Real.log (n : ℝ) := by
        push_cast; dsimp only [θ]; rw [weightCapS_apply]; field_simp [hS0.ne']; ring
      linarith [mul_lt_mul_of_pos_left (show weightCapS S n < w from hw) (by positivity : 0 < θ)]
  have hsub : (Set.Icc (0 : ℝ) (weightCapS S n))ᶜ ⊆
      {w : ℝ | ¬ (0 ≤ w)} ∪ {w : ℝ | weightCapS S n < w} := fun w hw ↦
    if h0 : 0 ≤ w then Or.inr (lt_of_not_ge fun h1 ↦ hw ⟨h0, h1⟩) else Or.inl h0
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (by linarith))

/-- **Universal-threshold `S`-based weight bound (`many_h_i_S`)**: there exists a purely numeric
threshold `N₀ : ℕ` (independent of `μ, ζ, S, δ`) such that for every `IsFiniteMgfDist μ ζ S`,
`n ≥ N₀ + 1`, and `t₁ ≤ t₀ + 2 * n^3 * (⌊log^3 n⌋₊ + 2)`,
`P[⋂_{s ∈ [t₀, t₁]} weightGoodEventS S n s] ≥ 1 - n^{-10}`. -/
theorem many_h_i_S :
    ∃ N₀ : ℕ, ∀ {μ : Measure ℝ} {ζ S : ℝ}, IsFiniteMgfDist μ ζ S →
      ∀ n : ℕ, N₀ + 1 ≤ n → ∀ t₀ t₁ : ℕ,
        t₁ ≤ t₀ + 2 * n ^ 3 * (⌊(Real.log (n : ℝ)) ^ 3⌋₊ + 2) →
        1 - (n : ℝ) ^ (-10 : ℝ) ≤
          (allocMeasure μ).real (⋂ s ∈ Finset.Icc t₀ t₁, weightGoodEventS S n s) := by
  rcases exists_nat_const_mul_log_cube_add_le (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) ≤ 10) with ⟨N₀, _, hN₀_bound⟩
  refine ⟨N₀, fun {μ ζ S} hμ n hn t₀ t₁ ht₁ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.1.1; have hn2 : 2 ≤ n := by omega
  have hlog_nn := (log_pos_of_two_le hn2).le
  refine biInter_Icc_ge_one_sub_rpow_neg_ten hn2 14 (by norm_num) 4 10 2
    (fun s _ ↦ measurableSet_weightGoodEventS S n s) (fun s _ ↦ ?_) ?_ (hN₀_bound n hn)
  · rw [show (weightGoodEventS S n s)ᶜ = (stepWeight s) ⁻¹' (Set.Icc (0 : ℝ) (weightCapS S n))ᶜ
        by ext ω; simp [mem_weightGoodEventS_iff],
      measureReal_preimage_eq_of_hasLaw (hasLaw_stepWeight μ s)
        ((measurable_stepWeight_filtration (Nat.lt_succ_self s)).mono (allocFiltration.le _) le_rfl)
        measurableSet_Icc.compl]
    exact mu_weight_bad_le hμ hn2
  · have h1 : ((t₁ + 1 - t₀ : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 3 * ((Real.log (n : ℝ)) ^ 3 + 2) + 1 :=
      (Nat.cast_le.mpr (by omega :
        t₁ + 1 - t₀ ≤ 2 * n ^ 3 * (⌊(Real.log (n : ℝ)) ^ 3⌋₊ + 2) + 1)).trans
        (by push_cast; gcongr; exact Nat.floor_le (by positivity))
    linarith [one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n) (n := 3)]

/-- Single-batch `batchMeasure` bound on bad weights exceeding `weightCapS S n` or negative. -/
theorem batchMeasure_real_exists_weight_bad_le {n b : ℕ} (hn : 2 ≤ n) (hb : b ≤ n ^ 3)
    {μ : Measure ℝ} {ζ S : ℝ} (hμ : IsFiniteMgfDist μ ζ S) :
    (batchMeasure b μ).real {z : Fin b → BatchStepSpace |
        ∃ l : Fin b, (z l).2 < 0 ∨ weightCapS S n < (z l).2} ≤ 2 * (n : ℝ) ^ (-11 : ℝ) := by
  have : IsProbabilityMeasure μ := hμ.1.1; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin b)), (batchMeasure b μ).real
      ((fun z : Fin b → BatchStepSpace ↦ (z l).2) ⁻¹' (Set.Icc (0 : ℝ) (weightCapS S n))ᶜ) ≤
      2 * (n : ℝ) ^ (-14 : ℝ) := fun l _ ↦ by
    have hmp : MeasurePreserving (fun z : Fin b → BatchStepSpace ↦ (z l).2) (batchMeasure b μ) μ :=
      (by rw [allocStepMeasure_def]; exact measurePreserving_snd :
        MeasurePreserving (Prod.snd : BatchStepSpace → ℝ) (allocStepMeasure μ) μ).comp
        (by rw [batchMeasure_def]; exact measurePreserving_eval _ l)
    rw [measureReal_preimage_eq_of_hasLaw hmp.hasLaw
      (measurable_snd.comp (measurable_pi_apply l)) measurableSet_Icc.compl]
    exact mu_weight_bad_le hμ hn
  calc _ ≤ (batchMeasure b μ).real (⋃ l ∈ (Finset.univ : Finset (Fin b)),
        (fun z : Fin b → BatchStepSpace ↦ (z l).2) ⁻¹' (Set.Icc (0 : ℝ) (weightCapS S n))ᶜ) :=
      measureReal_mono (by
        rintro z ⟨l, hl⟩
        exact Set.mem_biUnion (Finset.mem_univ l) fun h ↦
          hl.elim (fun h0 ↦ h0.not_ge h.1) (fun h1 ↦ h1.not_ge h.2)) (measure_ne_top _ _)
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin b)), _ := measureReal_biUnion_finset_le_sum _ _ _
    _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin b)), 2 * (n : ℝ) ^ (-14 : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (n : ℝ) ^ (3 : ℕ) * (2 * (n : ℝ) ^ (-14 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr
        exact_mod_cast hb
    _ = 2 * (n : ℝ) ^ (-11 : ℝ) := by
        rw [rpow_neg_eq hn_pos.le 14 14, rpow_neg_eq hn_pos.le 11 11]; field_simp [hn_pos.ne']

/-! ### 2. Deterministic Two-Potential Interplay (`lem_batched_gamma_1_poly_implies`) -/

private lemma exp_le_two_of_le_seven_div_eight_sqrt2 {x : ℝ}
    (hx : x ≤ 7 / (8 * Real.sqrt 2)) : Real.exp x ≤ 2 := by
  have hsqrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  calc Real.exp x ≤ Real.exp (5 / 8 : ℝ) := Real.exp_le_exp.mpr
        (hx.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)))
    _ = Real.exp (1 / 8 : ℝ) ^ 5 := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ ((1 - (1 / 8 : ℝ))⁻¹) ^ 5 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_inv_one_sub (by norm_num)) 5
    _ ≤ 2 := by norm_num

private lemma gammaBin_gamma2_le_of_gamma1_le {n b : ℕ} {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS0 : 0 < S) (hn : 2 ≤ n) (hb : 0 < b) (hn_c : 4 * strongGapDriftConst δ ≤ (n : ℝ))
    {y : Fin n → ℝ}
    (hy : gammaPotential (gamma1Param δ S n b) y ≤ 4 * strongGapDriftConst δ * (n : ℝ) ^ 26)
    (i : Fin n) : gammaBin (gamma2Param δ S n b) y i ≤ 2 * (n : ℝ) ^ (9 / 80 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ1_pos := gamma1Param_pos hδ0 hS0 hn hb; have hγ2_pos := gamma2Param_pos hδ0 hS0 hn hb
  have hc_pos : 0 < 4 * strongGapDriftConst δ :=
    mul_pos (by norm_num) (strongGapDriftConst_pos hδ0 hδ1)
  have hlog : Real.log (4 * strongGapDriftConst δ * (n : ℝ) ^ 26) ≤ 27 * Real.log (n : ℝ) := by
    rw [Real.log_mul hc_pos.ne' (pow_pos hn_pos 26).ne', Real.log_pow]
    push_cast; linarith [Real.log_le_log hc_pos hn_c]
  have habs := (abs_le_log_div_of_gammaPotential_le hγ1_pos hy i).trans
    (div_le_div_of_nonneg_right hlog hγ1_pos.le)
  have hmul : gamma2Param δ S n b * |y i| ≤ (9 / 80 : ℝ) * Real.log (n : ℝ) := calc
    _ ≤ (gamma1Param δ S n b / (8 * 30)) * (27 * Real.log (n : ℝ) / gamma1Param δ S n b) := by
        rw [gamma2Param_apply]; gcongr
    _ = (9 / 80 : ℝ) * Real.log (n : ℝ) := by field_simp [hγ1_pos.ne']; ring
  have hexp_abs : Real.exp (gamma2Param δ S n b * |y i|) ≤ (n : ℝ) ^ (9 / 80 : ℝ) :=
    (Real.exp_le_exp.mpr hmul).trans_eq (by rw [mul_comm, Real.rpow_def_of_pos hn_pos])
  have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self (y i)) hγ2_pos.le)
  have h2 : Real.exp (-gamma2Param δ S n b * y i) ≤ Real.exp (gamma2Param δ S n b * |y i|) :=
    Real.exp_le_exp.mpr <| by
      rw [neg_mul, ← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hγ2_pos.le
  rw [gammaBin_apply]; linarith

/-- **Lemma 4.5(i) (`S`-based `4 * c̃ * n^{26}` form)**: if `4 * c̃ ≤ n`, `2 * n * log n ≤ b`, and
`Γ₁(y) ≤ 4 * c̃ * n^{26}`, then `Γ₂(y) ≤ n^{5/4}`. -/
theorem gammaPotential_gamma2_le_of_gamma1_le {n b : ℕ} {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : 1 ≤ S) (hn_c : 4 * strongGapDriftConst δ ≤ (n : ℝ))
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {y : Fin n → ℝ}
    (hy : gammaPotential (gamma1Param δ S n b) y ≤ 4 * strongGapDriftConst δ * (n : ℝ) ^ 26) :
    gammaPotential (gamma2Param δ S n b) y ≤ (n : ℝ) ^ (5 / 4 : ℝ) := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hn256 : (256 : ℝ) ≤ n := by linarith [strongGapDriftConst_ge_256 hδ0 hδ1]
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hlog_pos := log_pos_of_two_le hn2
  have hb_pos : 0 < b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb)
  have hsum : gammaPotential (gamma2Param δ S n b) y ≤ 2 * (n : ℝ) * (n : ℝ) ^ (9 / 80 : ℝ) := by
    rw [gammaPotential_eq_sum_gammaBin]
    exact (Finset.sum_le_sum fun i _ ↦ gammaBin_gamma2_le_of_gamma1_le hδ0 hδ1 hS0 hn2 hb_pos
      hn_c hy i).trans_eq (by simp [mul_assoc, mul_left_comm])
  have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ (11 / 80 : ℝ) := by
    have hpow : ((2 : ℝ) ^ (80 : ℕ)) ^ (1 / 80 : ℝ) ≤ ((n : ℝ) ^ (11 : ℕ)) ^ (1 / 80 : ℝ) :=
      Real.rpow_le_rpow (by positivity)
        (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn256 11)) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul hn_pos.le] at hpow
    norm_num at hpow; exact hpow
  calc gammaPotential (gamma2Param δ S n b) y ≤ 2 * ((n : ℝ) * (n : ℝ) ^ (9 / 80 : ℝ)) := by
        linarith
    _ ≤ (n : ℝ) ^ (11 / 80 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (9 / 80 : ℝ)) := by
        rw [Real.rpow_one]; gcongr
    _ = (n : ℝ) ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num

private lemma abs_gammaBin_sub_le_of_abs_sub_le {γ : ℝ} (hγ : 0 ≤ γ) {a a' Δ : ℝ}
    (hΔ : |a' - a| ≤ Δ) (hγΔ : γ * Δ ≤ 1) :
    |(Real.exp (γ * a') + Real.exp (-(γ * a'))) - (Real.exp (γ * a) + Real.exp (-(γ * a)))| ≤
      (Real.exp (γ * a) + Real.exp (-(γ * a))) * (2 * (γ * Δ)) := by
  have hsign : ∀ s : ℝ, s = 1 ∨ s = -1 →
      |Real.exp (s * γ * a') - Real.exp (s * γ * a)| ≤ Real.exp (s * γ * a) * (2 * (γ * Δ)) :=
    fun s hs ↦ by
      have habs : |s * γ * (a' - a)| ≤ γ * Δ := by
        rw [abs_mul, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul,
          abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left hΔ hγ
      have hexp : |Real.exp (s * γ * (a' - a)) - 1| ≤ 2 * (γ * Δ) := by
        have h := Real.abs_exp_sub_one_sub_id_le (habs.trans hγΔ); rw [← sq_abs] at h
        have htri := abs_add_le (Real.exp (s * γ * (a' - a)) - 1 - s * γ * (a' - a))
          (s * γ * (a' - a))
        rw [sub_add_cancel] at htri; nlinarith [abs_nonneg (s * γ * (a' - a)), habs.trans hγΔ]
      rw [show Real.exp (s * γ * a') - Real.exp (s * γ * a) = Real.exp (s * γ * a) *
        (Real.exp (s * γ * (a' - a)) - 1) by rw [mul_sub, ← Real.exp_add]; ring_nf,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
  have h1 := hsign 1 (Or.inl rfl); have h2 := hsign (-1) (Or.inr rfl)
  simp only [one_mul, neg_mul] at h1 h2
  rw [show (Real.exp (γ * a') + Real.exp (-(γ * a'))) - (Real.exp (γ * a) + Real.exp (-(γ * a))) =
    (Real.exp (γ * a') - Real.exp (γ * a)) + (Real.exp (-(γ * a')) - Real.exp (-(γ * a))) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Lemma 4.5(ii) (`S`-based deterministic form)**: if `n ≥ 2`, `4 * c̃ ≤ n`, `2 * n * log n ≤ b`,
`Γ₁(y) ≤ 4 * c̃ * n^{26}`, and `y'` differs from `y` by at most `2 * weightCapS S n` at two bins
`{j₁, j₂}` and at most `weightCapS S n / n` elsewhere, then
`|Γ₂(y') - Γ₂(y)| ≤ n^{1/4} * √((n / b) * log n)`. -/
theorem abs_gammaPotential_gamma2_sub_le_S {n b : ℕ} {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : 1 ≤ S) (hn : 2 ≤ n) (hn_c : 4 * strongGapDriftConst δ ≤ (n : ℝ))
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {y y' : Fin n → ℝ} (j₁ j₂ : Fin n)
    (hy : gammaPotential (gamma1Param δ S n b) y ≤ 4 * strongGapDriftConst δ * (n : ℝ) ^ 26)
    (hdiff : ∀ i : Fin n,
      |y' i - y i| ≤ if i = j₁ ∨ i = j₂ then 2 * weightCapS S n else weightCapS S n / (n : ℝ)) :
    |gammaPotential (gamma2Param δ S n b) y' - gammaPotential (gamma2Param δ S n b) y| ≤
      (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS; have hlog_pos := log_pos_of_two_le hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb_real_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb
  have hb_pos : 0 < b := Nat.cast_pos.mp hb_real_pos
  have hW_nn : 0 ≤ weightCapS S n := weightCapS_nonneg hS0.le (by omega)
  set γ₂ : ℝ := gamma2Param δ S n b; set ε : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
  have hγ2_pos := gamma2Param_pos hδ0 hS0 hn hb_pos; have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
  have hε_le1 : ε ≤ 1 := Real.sqrt_le_one.mpr
    (by rw [div_mul_eq_mul_div, div_le_one hb_real_pos]; linarith)
  have hγ2_W : γ₂ * (2 * weightCapS S n) = (7 * δ / 960) * ε := by
    dsimp only [γ₂]; rw [gamma2Param_apply, gamma1Param_apply, weightCapS_apply]
    rw [show ((δ / (40 * S)) * _ / (8 * 30)) * (2 * (35 * S * Real.log (n : ℝ))) =
      (7 * δ / 960) * (Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ)) by
      field_simp [hS0.ne']; ring, (gamma1_mul_log_eq (δ := δ) hS0 hn hb_real_pos).1]
  have hγ2_W_div : γ₂ * (weightCapS S n / (n : ℝ)) = (7 * δ / 1920) * ε / (n : ℝ) := by
    rw [show γ₂ * (weightCapS S n / (n : ℝ)) = (γ₂ * (2 * weightCapS S n)) / (2 * (n : ℝ)) by
      field_simp [hn_pos.ne'], hγ2_W]; ring
  have hγ2_W_le1 : γ₂ * (2 * weightCapS S n) ≤ 1 := by rw [hγ2_W]; nlinarith
  have hγ2_W_div_le1 : γ₂ * (weightCapS S n / (n : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left hW_nn zero_lt_one
      (by exact_mod_cast (by omega : 1 ≤ n))).trans (by linarith)) hγ2_pos.le).trans hγ2_W_le1
  let Δ : Fin n → ℝ := fun i ↦
    if i = j₁ ∨ i = j₂ then 2 * weightCapS S n else weightCapS S n / (n : ℝ)
  let c : ℝ := (14 / 960 : ℝ) * (n : ℝ) ^ (9 / 80 : ℝ) * ε
  have hbin_err : ∀ i : Fin n, |gammaBin γ₂ y' i - gammaBin γ₂ y i| ≤
      (if i = j₁ then 2 * c else 0) + (if i = j₂ then 2 * c else 0) + c / (n : ℝ) := fun i ↦ by
    have hbin_le : Real.exp (γ₂ * y i) + Real.exp (-(γ₂ * y i)) ≤ 2 * (n : ℝ) ^ (9 / 80 : ℝ) := by
      simpa only [gammaBin_apply, neg_mul] using
        gammaBin_gamma2_le_of_gamma1_le hδ0 hδ1 hS0 hn hb_pos hn_c hy i
    have hγ2Δ : γ₂ * Δ i ≤ 1 := by dsimp only [Δ]; split_ifs <;> assumption
    have h2Δ : 2 * (γ₂ * Δ i) ≤ (if i = j₁ then (14 / 960 : ℝ) * ε else 0) +
        (if i = j₂ then (14 / 960 : ℝ) * ε else 0) + (7 / 960 : ℝ) * ε / (n : ℝ) := by
      dsimp only [Δ]
      have hterm0 : 0 ≤ (7 / 960 : ℝ) * ε / (n : ℝ) := by positivity
      have h1_nn : 0 ≤ (if i = j₁ then (14 / 960 : ℝ) * ε else 0) := by split_ifs <;> positivity
      have h2_nn : 0 ≤ (if i = j₂ then (14 / 960 : ℝ) * ε else 0) := by split_ifs <;> positivity
      by_cases h1 : i = j₁
      · have h12 : i = j₁ ∨ i = j₂ := Or.inl h1
        have heq1 : (if i = j₁ then (14 / 960 : ℝ) * ε else 0) = (14 / 960 : ℝ) * ε := by
          split_ifs; rfl
        simp only [h12, ↓reduceIte, hγ2_W]
        linarith [h1_nn, h2_nn, hterm0, heq1,
          show 2 * (7 * δ / 960 * ε) ≤ (14 / 960 : ℝ) * ε by nlinarith]
      · by_cases h2 : i = j₂
        · have h12 : i = j₁ ∨ i = j₂ := Or.inr h2
          have heq2 : (if i = j₂ then (14 / 960 : ℝ) * ε else 0) = (14 / 960 : ℝ) * ε := by
            split_ifs; rfl
          simp only [h12, ↓reduceIte, hγ2_W]
          linarith [h1_nn, h2_nn, hterm0, heq2,
            show 2 * (7 * δ / 960 * ε) ≤ (14 / 960 : ℝ) * ε by nlinarith]
        · have h12 : ¬(i = j₁ ∨ i = j₂) := not_or.mpr ⟨h1, h2⟩
          simp only [h12, ↓reduceIte, hγ2_W_div]
          have hεn : 0 ≤ ε / (n : ℝ) := by positivity
          nlinarith [show (7 * δ / 1920 : ℝ) * ε / (n : ℝ) =
            (7 * δ / 1920) * (ε / (n : ℝ)) by ring,
            show (7 / 960 : ℝ) * ε / (n : ℝ) = (7 / 960) * (ε / (n : ℝ)) by ring]
    have herr := (abs_gammaBin_sub_le_of_abs_sub_le hγ2_pos.le (hdiff i) hγ2Δ).trans
      (mul_le_mul hbin_le h2Δ (by positivity) (by positivity))
    rw [gammaBin_apply, gammaBin_apply]; simp only [neg_mul]
    refine herr.trans_eq ?_; dsimp only [c]; split_ifs <;> ring
  have hsum_err : |gammaPotential γ₂ y' - gammaPotential γ₂ y| ≤
      ∑ i : Fin n, |gammaBin γ₂ y' i - gammaBin γ₂ y i| := by
    rw [gammaPotential_eq_sum_gammaBin, gammaPotential_eq_sum_gammaBin, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : (∑ i : Fin n, |gammaBin γ₂ y' i - gammaBin γ₂ y i|) ≤
      (70 / 960 : ℝ) * (n : ℝ) ^ (9 / 80 : ℝ) * ε := by
    refine (Finset.sum_le_sum fun i _ ↦ hbin_err i).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
    field_simp [hn_pos.ne']; ring
  have hrpow : (n : ℝ) ^ (9 / 80 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  calc |gammaPotential γ₂ y' - gammaPotential γ₂ y|
      ≤ (70 / 960 : ℝ) * (n : ℝ) ^ (9 / 80 : ℝ) * ε := hsum_err.trans htot
    _ ≤ 1 * (n : ℝ) ^ (1 / 4 : ℝ) * ε := by gcongr; norm_num
    _ = (n : ℝ) ^ (1 / 4 : ℝ) * ε := by ring

/-- **Lemma 4.5(iii) (weight-cap `S` form, factor `2`)**: if `n ≥ 2`, `2 * n * log n ≤ b`, and
`∀ i, |y' i - y i| ≤ weightCapS S n`, then `Γ₁(y') ≤ 2 * Γ₁(y)`. -/
theorem gammaPotential_gamma1_le_two_mul_of_abs_sub_le_weightCapS {n b : ℕ} {δ S : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 1 ≤ S) (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {y y' : Fin n → ℝ}
    (hdiff : ∀ i : Fin n, |y' i - y i| ≤ weightCapS S n) :
    gammaPotential (gamma1Param δ S n b) y' ≤ 2 * gammaPotential (gamma1Param δ S n b) y := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS; have hlog_pos := log_pos_of_two_le hn
  have hb_pos : 0 < b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb)
  set γ₁ : ℝ := gamma1Param δ S n b; have hγ₁_pos := gamma1Param_pos hδ0 hS0 hn hb_pos
  have hexp_le : Real.exp (γ₁ * weightCapS S n) ≤ 2 := exp_le_two_of_le_seven_div_eight_sqrt2 <| by
    calc γ₁ * weightCapS S n = 35 * (γ₁ * (S * Real.log (n : ℝ))) := by rw [weightCapS_apply]; ring
      _ ≤ 35 * (δ / (40 * Real.sqrt 2)) := by gcongr; exact gamma1Param_mul_log_le hδ0 hS0 hn hb
      _ ≤ 7 / (8 * Real.sqrt 2) := by
          rw [show 35 * (δ / (40 * Real.sqrt 2)) = 7 * δ / (8 * Real.sqrt 2) by ring]; gcongr
          linarith
  have hstep : ∀ u v : ℝ, u - v ≤ weightCapS S n →
      Real.exp (γ₁ * u) ≤ 2 * Real.exp (γ₁ * v) := fun u v huv ↦ calc
    Real.exp (γ₁ * u) ≤ Real.exp (γ₁ * v + γ₁ * weightCapS S n) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left huv hγ₁_pos.le])
    _ = Real.exp (γ₁ * weightCapS S n) * Real.exp (γ₁ * v) := by rw [Real.exp_add, mul_comm]
    _ ≤ 2 * Real.exp (γ₁ * v) := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
  rw [gammaPotential_eq_sum_gammaBin, gammaPotential_eq_sum_gammaBin, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hbi := abs_le.mp (hdiff i)
  have h2 : Real.exp (-(γ₁ * y' i)) ≤ 2 * Real.exp (-(γ₁ * y i)) := by
    simpa only [mul_neg] using hstep (-y' i) (-y i) (by linarith [hbi.1])
  simp only [gammaBin_apply, neg_mul]; linarith [hstep (y' i) (y i) hbi.2]

/-- **Lemma 4.5(iii) (clamped-weight `2 * weightCapS` form, factor `4`)**: if `n ≥ 2`,
`2 * n * log n ≤ b`, and `∀ i, |y' i - y i| ≤ 2 * weightCapS S n`, then `Γ₁(y') ≤ 4 * Γ₁(y)`. -/
theorem gammaPotential_gamma1_le_four_mul_of_abs_sub_le_two_weightCapS {n b : ℕ} {δ S : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 1 ≤ S) (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {y y' : Fin n → ℝ}
    (hdiff : ∀ i : Fin n, |y' i - y i| ≤ 2 * weightCapS S n) :
    gammaPotential (gamma1Param δ S n b) y' ≤ 4 * gammaPotential (gamma1Param δ S n b) y := by
  let y_mid : Fin n → ℝ := fun i ↦ (y i + y' i) / 2
  have hmid : ∀ i : Fin n,
      |y_mid i - y i| ≤ weightCapS S n ∧ |y' i - y_mid i| ≤ weightCapS S n := fun i ↦ by
    have h := hdiff i
    rw [show y_mid i - y i = (y' i - y i) / 2 by dsimp only [y_mid]; ring,
      show y' i - y_mid i = (y' i - y i) / 2 by dsimp only [y_mid]; ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> linarith
  linarith [gammaPotential_gamma1_le_two_mul_of_abs_sub_le_weightCapS hδ0 hδ1 hS hn hb
      (fun i ↦ (hmid i).1),
    gammaPotential_gamma1_le_two_mul_of_abs_sub_le_weightCapS hδ0 hδ1 hS hn hb
      (fun i ↦ (hmid i).2)]

/-- Single-ball perturbation bound on `batchRawUpdate`: replacing ball `l₀` from `(j₁, w₁)` to
`(j₂, w₂)` with `0 ≤ w₁, w₂ ≤ W` changes every coordinate by at most `W` on `{j₁, j₂}` and at most
`W / n` elsewhere. -/
theorem abs_batchRawUpdate_sub_single_update_le {n b : ℕ} (hn : 0 < n) (y₀ : Fin n → ℝ)
    (bins bins' : Fin b → Fin n) (weights weights' : Fin b → ℝ) (l₀ : Fin b) {W : ℝ}
    (hbins : ∀ l : Fin b, l ≠ l₀ → bins' l = bins l)
    (hweights : ∀ l : Fin b, l ≠ l₀ → weights' l = weights l)
    (hw1 : 0 ≤ weights l₀ ∧ weights l₀ ≤ W) (hw2 : 0 ≤ weights' l₀ ∧ weights' l₀ ≤ W)
    (r : ℕ) (i : Fin n) :
    |batchRawUpdate y₀ bins' weights' r i - batchRawUpdate y₀ bins weights r i| ≤
      if i = bins l₀ ∨ i = bins' l₀ then W else W / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n_nn : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn1 hn_pos.le)
  have hw1_nn : 0 ≤ weights l₀ := hw1.1; have hw2_nn : 0 ≤ weights' l₀ := hw2.1
  have hW_nn : 0 ≤ W := le_trans hw1.1 hw1.2
  have hW_id : W * (1 - 1 / (n : ℝ)) + W / (n : ℝ) = W := by ring
  rw [batchRawUpdate_apply, batchRawUpdate_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hother : ∀ j : Fin b, j ≠ l₀ →
      (((if bins' j = i then weights' j else 0) - weights' j / (n : ℝ)) -
       ((if bins j = i then weights j else 0) - weights j / (n : ℝ))) = 0 := fun j hj ↦ by
    rw [hbins j hj, hweights j hj, sub_self]
  by_cases hl₀ : (l₀ : ℕ) < r
  · rw [Finset.sum_eq_single l₀ (fun j _ hj ↦ hother j hj)
      (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩)))]
    by_cases hi1 : bins l₀ = i <;> by_cases hi2 : bins' l₀ = i
    · simp only [hi1, hi2, true_or, ↓reduceIte]
      rw [show (weights' l₀ - weights' l₀ / (n : ℝ)) - (weights l₀ - weights l₀ / (n : ℝ)) =
        (weights' l₀ - weights l₀) * (1 - 1 / (n : ℝ)) by ring, abs_mul, abs_of_nonneg h1n_nn]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (by linarith [show 0 ≤ 1 / (n : ℝ) by positivity])).trans
        (abs_le.mpr ⟨by linarith, by linarith⟩)
    · simp only [hi1, hi2, true_or, ↓reduceIte]
      rw [show (0 - weights' l₀ / (n : ℝ)) - (weights l₀ - weights l₀ / (n : ℝ)) =
        -(weights l₀ * (1 - 1 / (n : ℝ)) + weights' l₀ / (n : ℝ)) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      linarith [hW_id, mul_le_mul_of_nonneg_right hw1.2 h1n_nn,
        div_le_div_of_nonneg_right hw2.2 hn_pos.le]
    · simp only [hi1, hi2, or_true, ↓reduceIte]
      rw [show (weights' l₀ - weights' l₀ / (n : ℝ)) - (0 - weights l₀ / (n : ℝ)) =
        weights' l₀ * (1 - 1 / (n : ℝ)) + weights l₀ / (n : ℝ) by ring,
        abs_of_nonneg (by positivity)]
      linarith [hW_id, mul_le_mul_of_nonneg_right hw2.2 h1n_nn,
        div_le_div_of_nonneg_right hw1.2 hn_pos.le]
    · have hcond : ¬ (i = bins l₀ ∨ i = bins' l₀) :=
        fun h ↦ h.elim (fun h1 ↦ hi1 h1.symm) (fun h2 ↦ hi2 h2.symm)
      simp only [hcond, hi1, hi2, ↓reduceIte]
      rw [show (0 - weights' l₀ / (n : ℝ)) - (0 - weights l₀ / (n : ℝ)) =
        (weights l₀ - weights' l₀) / (n : ℝ) by ring, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hn_pos.le
  · rw [Finset.sum_eq_zero (fun j hj ↦ hother j (by
      rintro rfl; exact hl₀ (Finset.mem_filter.mp hj).2)), abs_zero]; split_ifs <;> positivity

/-- **Lemma 4.5 (`\label{lem:batched_gamma_1_poly_implies}`, lines 689–697)**: bundled paper
statement for `weightGoodEvent ζ` (`w ≤ (15 / ζ) * log n` with `1 / ζ ≤ S` and `1 ≤ S`),
establishing parts (i), (ii), and (iii) for all sufficiently large `n ≥ N₀(δ) + 1`. -/
theorem lem_batched_gamma_1_poly_implies {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {ζ S : ℝ},
      N₀ + 1 ≤ n → 1 ≤ S → 1 / ζ ≤ S → 0 < ζ →
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) →
      (∀ {y : Fin n → ℝ},
        gammaPotential (gamma1Param δ S n b) y ≤ 2 * strongGapDriftConst δ * (n : ℝ) ^ 26 →
        gammaPotential (gamma2Param δ S n b) y ≤ (n : ℝ) ^ (5 / 4 : ℝ)) ∧
      (∀ {y y' : Fin n → ℝ} (j₁ j₂ : Fin n) {w : ℝ},
        0 ≤ w → w ≤ (15 / ζ) * Real.log (n : ℝ) →
        gammaPotential (gamma1Param δ S n b) y ≤ 2 * strongGapDriftConst δ * (n : ℝ) ^ 26 →
        (∀ i : Fin n, |y' i - y i| ≤ if i = j₁ ∨ i = j₂ then w else w / (n : ℝ)) →
        |gammaPotential (gamma2Param δ S n b) y' - gammaPotential (gamma2Param δ S n b) y| ≤
          (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) ∧
      (∀ {y y' : Fin n → ℝ} {w : ℝ},
        0 ≤ w → w ≤ (15 / ζ) * Real.log (n : ℝ) →
        (∀ i : Fin n, |y' i - y i| ≤ w) →
        gammaPotential (gamma1Param δ S n b) y' ≤ 2 * gammaPotential (gamma1Param δ S n b) y) := by
  refine ⟨⌈4 * strongGapDriftConst δ⌉₊, fun {n b ζ S} hn hS hS_inv hζ0 hb ↦ ?_⟩
  have hn_c : 4 * strongGapDriftConst δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn)
  have hn2 : 2 ≤ n := by
    exact_mod_cast (by linarith [strongGapDriftConst_ge_256 hδ0 hδ1] : (2 : ℝ) ≤ n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_nn := (log_pos_of_two_le hn2).le
  have hc_pow : 0 ≤ strongGapDriftConst δ * (n : ℝ) ^ 26 :=
    mul_nonneg (strongGapDriftConst_pos hδ0 hδ1).le (pow_nonneg hn_pos.le 26)
  have h15 : 15 / ζ ≤ 35 * S := by rw [show 15 / ζ = 15 * (1 / ζ) by ring]; linarith
  have hw_cap : ∀ {w : ℝ}, w ≤ (15 / ζ) * Real.log (n : ℝ) → w ≤ weightCapS S n := fun hw ↦
    hw.trans ((mul_le_mul_of_nonneg_right h15 hlog_nn).trans_eq (weightCapS_apply _ _).symm)
  refine ⟨fun {y} hy ↦ gammaPotential_gamma2_le_of_gamma1_le hδ0 hδ1 hS hn_c hb
      (hy.trans (by linarith)),
    fun {y y'} j₁ j₂ {w} _ hw_le hy hdiff ↦ ?_, fun {y y' w} _ hw_le hdiff ↦
      gammaPotential_gamma1_le_two_mul_of_abs_sub_le_weightCapS hδ0 hδ1 hS hn2 hb
        fun i ↦ (hdiff i).trans (hw_cap hw_le)⟩
  refine abs_gammaPotential_gamma2_sub_le_S hδ0 hδ1 hS hn2 hn_c hb j₁ j₂ (hy.trans (by linarith))
    fun i ↦ (hdiff i).trans ?_
  have hW_nn : 0 ≤ weightCapS S n := weightCapS_nonneg (by linarith) (by omega)
  split_ifs <;> [linarith [hw_cap hw_le]; exact div_le_div_of_nonneg_right (hw_cap hw_le) hn_pos.le]

end Papers.arxiv_2302_04399
