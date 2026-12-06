module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v1), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_04399.StrongGapStep1A

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Section 4.1 Preliminaries (Part 2): Expectation Drop and Partial-Batch Boundedness

This module formalizes the second half of Section 4.1 ("Preliminaries", `main.tex` lines 772–889)
of Dimitrios Los and Thomas Sauerwald, *Balanced Allocations in Batches: The Tower of Two Choices*
(`arXiv:2302.04399v1`), under standard Lean axioms.

## Main declarations

* Lemma 4.6 (`lem_large_gamma_exponential_drop`), expectation bounds (`gamma1_expectation_le`,
  `gamma2_expectation_le`), explicit conditional-drop inequalities (`condExp_gamma2_le_*`,
  `condExp_indicator_gamma2_le_*`, `integral_batchMeasure_gamma2_*`), and their scaled +
  tie-breaking generalizations (`*_scaled`).
* Lemma 4.7 (`lem_gamma_continuous`), partial-batch Markov bounds
  (`batchMeasure_exp_gamma1_partial_le`, `batchMeasure_real_exists_gamma1_gt_le`,
  `stepSortedLoad_gamma1_gt_le`), and their scaled + tie-breaking generalizations (`*_scaled`).

## Source correspondence

* `main.tex`, Section 4.1 (`lem:large_gamma_exponential_drop`,
  `lem:gamma_continuous`, lines 772–889): `lem_large_gamma_exponential_drop`,
  `lem_gamma_continuous`.
-/

public noncomputable section

namespace Papers.arxiv_2302_04399

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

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

/-! ### 3. Expectation and Conditional Drop (`lem_large_gamma_exponential_drop`) -/

private def dropA (n b : ℕ) : ℝ :=
  if n = 2 then (1 / 2 : ℝ) else 2 * (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))

private def dropK (n b : ℕ) (S : ℝ) : ℝ := dropA n b * S + (6 / 5 : ℝ) * Real.log (n : ℝ)

private lemma dropK_bounds {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {δ S γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : 1 ≤ S) (hγ0 : 0 < γ) (hγ_le : γ ≤ gamma1Param δ S n b) :
    let ε : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
    0 < dropK n b S ∧ γ ≤ ε * δ / (8 * dropK n b S) ∧ (∀ s : ℝ, |s| ≤ ε / (n : ℝ) →
      |s * γ + (dropA n b / (n : ℝ)) * S * γ ^ 2| * (b : ℝ) ≤ 1 ∧
      (dropA n b / (n : ℝ)) * S * γ ^ 2 * (b : ℝ) +
        ((s * γ + (dropA n b / (n : ℝ)) * S * γ ^ 2) * (b : ℝ)) ^ 2 ≤
        dropK n b S * (b : ℝ) * (γ ^ 2 / (n : ℝ))) := by
  intro ε; have hS0 : 0 < S := zero_lt_one.trans_le hS; have hlog_pos := log_pos_of_two_le hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε_sq : ε ^ 2 = ((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
  have hε_lt : ε < 3 / 4 := by
    have : ε ^ 2 ≤ 1 / 2 := by
      rw [hε_sq, div_mul_eq_mul_div, div_le_div_iff₀ hb_pos (by norm_num)]; linarith
    nlinarith [show (0 : ℝ) < ε + 3 / 4 by linarith]
  have hK_pos : 0 < dropK n b S := by dsimp only [dropK, dropA]; split_ifs <;> positivity
  rcases gamma1_mul_log_eq (δ := δ) hS0 hn hb_pos with ⟨_, _, hεγbn1, hγ_div_ε1⟩
  have hεγbn : ε * γ * ((b : ℝ) / (n : ℝ)) ≤ δ / (40 * S) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_le hε_pos.le)
      (by positivity)).trans_eq hεγbn1
  have hγ_div_ε : γ / ε ≤ δ / (40 * S * Real.log (n : ℝ)) :=
    (div_le_div_of_nonneg_right hγ_le hε_pos.le).trans_eq hγ_div_ε1
  have h1log : 2 < n → (1 : ℝ) ≤ Real.log (n : ℝ) := fun hn3 ↦
    one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
  have h8K : 8 * dropK n b S ≤ 40 * S * Real.log (n : ℝ) := by
    dsimp only [dropK, dropA]; rcases eq_or_lt_of_le hn with rfl | hn3
    · simp only [↓reduceIte]; nlinarith [half_lt_log_two, hlog_pos.le]
    · simp only [show n ≠ 2 by omega, ↓reduceIte]; have := h1log hn3; nlinarith
  have hγ_K : γ ≤ ε * δ / (8 * dropK n b S) := ((div_le_iff₀ hε_pos).mp hγ_div_ε).trans <| by
    rw [mul_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h8K
  have hratio : dropA n b * S * γ ≤ (7 / 80 : ℝ) * ε := by
    rw [← div_le_iff₀ hε_pos, mul_div_assoc]; rcases eq_or_lt_of_le hn with rfl | hn3
    · push_cast at hγ_div_ε; rw [show dropA 2 b = 1 / 2 by simp [dropA]]
      refine (mul_le_mul_of_nonneg_left hγ_div_ε (by positivity)).trans ?_
      rw [show (1 / 2 : ℝ) * S * (δ / (40 * S * Real.log 2)) = δ / (80 * Real.log 2) by
        field_simp [hS0.ne']; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [half_lt_log_two]
    · have h3 := h1log hn3
      have hA : dropA n b ≤ 7 / 2 := by dsimp only [dropA]; split_ifs <;> linarith
      calc dropA n b * S * (γ / ε) ≤
            (7 / 2 : ℝ) * S * (δ / (40 * S * Real.log (n : ℝ))) := by gcongr
        _ = (7 / 80 : ℝ) * (δ / Real.log (n : ℝ)) := by field_simp [hS0.ne']; ring
        _ ≤ 7 / 80 := (mul_le_mul_of_nonneg_left ((div_le_one hlog_pos).mpr (by linarith))
            (by norm_num)).trans_eq (by ring)
  refine ⟨hK_pos, hγ_K, fun s hs ↦ ?_⟩
  have ha : |s * γ| ≤ ε / (n : ℝ) * γ := by
    rw [abs_mul, abs_of_pos hγ0]; exact mul_le_mul_of_nonneg_right hs hγ0.le
  have hbt : |(dropA n b / (n : ℝ)) * S * γ ^ 2| ≤ (7 / 80 : ℝ) * ε * (γ / (n : ℝ)) := by
    rw [abs_of_nonneg (by dsimp only [dropA]; split_ifs <;> positivity),
      show (dropA n b / (n : ℝ)) * S * γ ^ 2 = (dropA n b * S * γ) * (γ / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)
  have h_in : |s * γ + (dropA n b / (n : ℝ)) * S * γ ^ 2| * (b : ℝ) ≤
      (87 / 80 : ℝ) * (ε * γ * ((b : ℝ) / (n : ℝ))) :=
    (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ha hbt)) hb_pos.le).trans_eq
      (by ring)
  have hδS : δ / (40 * S) ≤ 1 / 40 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
  refine ⟨by nlinarith, ?_⟩
  have hsq : ((s * γ + (dropA n b / (n : ℝ)) * S * γ ^ 2) * (b : ℝ)) ^ 2 ≤
      (6 / 5 : ℝ) * Real.log (n : ℝ) * (b : ℝ) * (γ ^ 2 / (n : ℝ)) := by
    rw [← sq_abs, abs_mul, abs_of_pos hb_pos]
    have h2 : (|s * γ + (dropA n b / (n : ℝ)) * S * γ ^ 2| * (b : ℝ)) ^ 2 ≤
        (7569 / 6400 : ℝ) * Real.log (n : ℝ) * (b : ℝ) * (γ ^ 2 / (n : ℝ)) := by
      refine (pow_le_pow_left₀ (by positivity) h_in 2).trans_eq ?_
      rw [show ((87 / 80 : ℝ) * (ε * γ * ((b : ℝ) / (n : ℝ)))) ^ 2 = (7569 / 6400 : ℝ) *
        (ε ^ 2 * ((b : ℝ) / (n : ℝ))) * ((b : ℝ) * (γ ^ 2 / (n : ℝ))) by ring, hε_sq]
      field_simp [hb_pos.ne', hn_pos.ne']
    linarith [show (0 : ℝ) ≤ (6 / 5 - 7569 / 6400) *
      (Real.log (n : ℝ) * (b : ℝ) * (γ ^ 2 / (n : ℝ))) by positivity]
  rw [show dropK n b S * (b : ℝ) * (γ ^ 2 / (n : ℝ)) = dropA n b * S * (b : ℝ) * (γ ^ 2 / (n : ℝ)) +
    (6 / 5 : ℝ) * Real.log (n : ℝ) * (b : ℝ) * (γ ^ 2 / (n : ℝ)) by dsimp only [dropK]; ring]
  linarith [show (dropA n b / (n : ℝ)) * S * γ ^ 2 * (b : ℝ) =
    dropA n b * S * (b : ℝ) * (γ ^ 2 / (n : ℝ)) by ring]

private lemma isFiniteMgfDist_signed_mgf {n : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    {ζ S γ s : ℝ} (hμ : IsFiniteMgfDist μ ζ S) (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1)
    (hs : s = 1 ∨ s = -1) :
    (Integrable (fun w : ℝ ↦ Real.exp (s * γ * (1 - 1 / (n : ℝ)) * w)) μ ∧
      (∫ w : ℝ, Real.exp (s * γ * (1 - 1 / (n : ℝ)) * w) ∂μ) ≤
        1 + γ * (s * (1 - 1 / (n : ℝ))) + S * γ ^ 2 * (1 - 1 / (n : ℝ)) ^ 2) ∧
    (Integrable (fun w : ℝ ↦ Real.exp (-(s * γ) / (n : ℝ) * w)) μ ∧
      (∫ w : ℝ, Real.exp (-(s * γ) / (n : ℝ) * w) ∂μ) ≤
        1 + γ * -(s / (n : ℝ)) + S * γ ^ 2 / (n : ℝ) ^ 2) := by
  have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
  have hκ1 : s * (1 - 1 / (n : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hs with rfl | rfl <;> constructor <;> linarith [show 0 ≤ 1 / (n : ℝ) by positivity]
  have hκ2 : -(s / (n : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hs with rfl | rfl <;> [constructor; (rw [neg_div, neg_neg]; constructor)] <;>
      linarith [show 0 ≤ 1 / (n : ℝ) by positivity]
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpos := hμ.2.2 γ ⟨hγ0, hγ_lt⟩ _ hκ1; have hneg := hμ.2.2 γ ⟨hγ0, hγ_lt⟩ _ hκ2
  rw [show (fun w : ℝ ↦ Real.exp (γ * (s * (1 - 1 / (n : ℝ))) * w)) =
    fun w ↦ Real.exp (s * γ * (1 - 1 / (n : ℝ)) * w) from
      funext fun _ ↦ congrArg Real.exp (by ring)] at hpos
  rw [show (fun w : ℝ ↦ Real.exp (γ * -(s / (n : ℝ)) * w)) =
    fun w ↦ Real.exp (-(s * γ) / (n : ℝ) * w) from
      funext fun _ ↦ congrArg Real.exp (by ring)] at hneg
  exact ⟨⟨hpos.1, hpos.2.trans_eq (by rw [mul_pow, hs_sq, one_mul])⟩,
    ⟨hneg.1, hneg.2.trans_eq (by rw [neg_sq, div_pow, hs_sq]; ring)⟩⟩

private lemma one_add_pow_quad_exp {b : ℕ} (hb : 1 ≤ b) {a d K_term : ℝ}
    (h_abs : |a + d| * (b : ℝ) ≤ 1) (h_quad : d * (b : ℝ) + ((a + d) * (b : ℝ)) ^ 2 ≤ K_term) :
    (1 + (a + d)) ^ b ≤ 1 + a * (b : ℝ) + K_term := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hub1 : |(a + d) * (b : ℝ)| ≤ 1 := by rwa [abs_mul, abs_of_pos (by positivity : 0 < (b : ℝ))]
  have hu1 : |a + d| ≤ 1 := by nlinarith [abs_nonneg (a + d)]
  have h1 : (1 + (a + d)) ^ b ≤ (Real.exp (a + d)) ^ b := pow_le_pow_left₀
    (by linarith [(abs_le.mp hu1).1]) (by linarith [Real.add_one_le_exp (a + d)]) b
  rw [← Real.exp_nat_mul, show (b : ℝ) * (a + d) = (a + d) * (b : ℝ) by ring] at h1
  linarith [exp_le_one_add_add_sq_of_le_one (abs_le.mp hub1).2]

private lemma batchMeasure_exp_signed_bin_quad_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ γ s : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1) {p : Fin n → ℝ} (hp : IsProbVec p)
    (hC3 : SatisfiesC3 p (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hγ0 : 0 < γ) (hγ_le : γ ≤ gamma1Param δ S n b) (hs : s = 1 ∨ s = -1)
    (y : Fin n → ℝ) (i : Fin n) :
    Integrable (fun z : Fin b → BatchStepSpace ↦ Real.exp (s * γ * batchRawUpdate y
      (fun l : Fin b ↦ sampleBin (by omega) p (z l).1) (fun l : Fin b ↦ (z l).2) b i))
      (batchMeasure b μ) ∧
    (∫ z : Fin b → BatchStepSpace, Real.exp (s * γ * batchRawUpdate y
        (fun l : Fin b ↦ sampleBin (by omega) p (z l).1) (fun l : Fin b ↦ (z l).2) b i)
      ∂batchMeasure b μ) ≤ Real.exp (s * γ * y i) * (1 + s * (p i - 1 / (n : ℝ)) * (b : ℝ) * γ +
        dropK n b S * (b : ℝ) * (γ ^ 2 / (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hμ.1.1; have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hlog_pos := log_pos_of_two_le hn
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb
  have hb1 : 1 ≤ b := Nat.cast_pos.mp hb_pos
  have hγ_lt : γ < min (ζ / 2) 1 :=
    hγ_le.trans_lt (gamma1Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn hb)
  rcases isFiniteMgfDist_signed_mgf (n := n) (by omega) hμ hγ0 hγ_lt hs with
    ⟨⟨hint_p, hMp_le⟩, ⟨hint_n, hMn_le⟩⟩
  have hint_eq := integral_batch_exp_bin_update (b := b) (by omega) y hp le_rfl (s * γ) i
    hint_p hint_n
  refine ⟨hint_eq.1, ?_⟩; rw [hint_eq.2]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  set M_pos := ∫ w : ℝ, Real.exp (s * γ * (1 - 1 / (n : ℝ)) * w) ∂μ
  set M_neg := ∫ w : ℝ, Real.exp (-(s * γ) / (n : ℝ) * w) ∂μ
  have hbase_nn : 0 ≤ p i * M_pos + (1 - p i) * M_neg := add_nonneg
    (mul_nonneg (hp.nonneg i) (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
    (mul_nonneg (sub_nonneg.mpr (hp.le_one i)) (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
  have hquad_c : p i * (1 - 1 / (n : ℝ)) ^ 2 + (1 - p i) / (n : ℝ) ^ 2 ≤ dropA n b / (n : ℝ) := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · rw [show dropA 2 b = 1 / 2 by simp [dropA]]; norm_num; linarith
    · have hC := hC3.satisfiesC2
      have h1n2 : (1 - p i) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [hp.nonneg i]) (sq_nonneg _)
      have h1n : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [one_div, one_div, inv_le_inv₀ (sq_pos_of_pos hn_pos) hn_pos]
        nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
      have hCn : 1 / (n : ℝ) ≤ (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) / (n : ℝ) :=
        div_le_div_of_nonneg_right hC.1.le hn_pos.le
      have hp1 : p i * (1 - 1 / (n : ℝ)) ^ 2 ≤ p i := mul_le_of_le_one_right (hp.nonneg i)
        (pow_le_one₀ (sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
          hn_pos.le)) (by linarith [show 0 ≤ 1 / (n : ℝ) by positivity]))
      simp only [dropA, show n ≠ 2 by omega, ↓reduceIte, mul_div_assoc]; linarith [hC.2 i]
  have hbase_le : p i * M_pos + (1 - p i) * M_neg ≤
      1 + s * (p i - 1 / (n : ℝ)) * γ + (dropA n b / (n : ℝ)) * S * γ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hMp_le (hp.nonneg i)
    have h2 := mul_le_mul_of_nonneg_left hMn_le (sub_nonneg.mpr (hp.le_one i))
    have hid1 : p i * (1 + γ * (s * (1 - 1 / (n : ℝ))) + S * γ ^ 2 * (1 - 1 / (n : ℝ)) ^ 2) +
        (1 - p i) * (1 + γ * -(s / (n : ℝ)) + S * γ ^ 2 / (n : ℝ) ^ 2) =
        1 + s * (p i - 1 / (n : ℝ)) * γ +
          (p i * (1 - 1 / (n : ℝ)) ^ 2 + (1 - p i) / (n : ℝ) ^ 2) * S * γ ^ 2 := by
      field_simp [hn_pos.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_right hquad_c (by positivity : 0 ≤ S * γ ^ 2)]
  have hs_abs : |s * (p i - 1 / (n : ℝ))| ≤
      Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) / (n : ℝ) := by
    rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
    simpa only [add_sub_cancel_left] using hC3.2 i
  rcases (dropK_bounds hn hb hδ0 hδ1 hS1 hγ0 hγ_le).2.2 _ hs_abs with ⟨habs_q, hq_le⟩
  calc (p i * M_pos + (1 - p i) * M_neg) ^ b
      ≤ (1 + (s * (p i - 1 / (n : ℝ)) * γ + (dropA n b / (n : ℝ)) * S * γ ^ 2)) ^ b :=
        pow_le_pow_left₀ hbase_nn (hbase_le.trans_eq (by ring)) b
    _ ≤ 1 + s * (p i - 1 / (n : ℝ)) * γ * (b : ℝ) +
          dropK n b S * (b : ℝ) * (γ ^ 2 / (n : ℝ)) := one_add_pow_quad_exp hb1 habs_q hq_le
    _ = _ := by ring

private lemma batchMeasure_exp_phi_psi_quad {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1) {p : Fin n → ℝ} (hp : IsProbVec p)
    (hC3 : SatisfiesC3 p (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hγ0 : 0 < γ) (hγ_le : γ ≤ gamma1Param δ S n b) (y : Fin n → ℝ) :
    let Y' : (Fin b → BatchStepSpace) → Fin n → ℝ := fun z ↦
      batchSortedUpdate y (fun l ↦ sampleBin (by omega) p (z l).1) (fun l ↦ (z l).2) b
    Integrable (fun z ↦ phiPotential γ (Y' z)) (batchMeasure b μ) ∧
    Integrable (fun z ↦ psiPotential γ (Y' z)) (batchMeasure b μ) ∧
    (∫ z, phiPotential γ (Y' z) ∂batchMeasure b μ) ≤ ∑ i : Fin n, phiBin γ y i *
      (1 + (p i - 1 / (n : ℝ)) * (b : ℝ) * γ + dropK n b S * (b : ℝ) * (γ ^ 2 / (n : ℝ))) ∧
    (∫ z, psiPotential γ (Y' z) ∂batchMeasure b μ) ≤ ∑ i : Fin n, psiBin γ y i *
      (1 + (1 / (n : ℝ) - p i) * (b : ℝ) * γ + dropK n b S * (b : ℝ) * (γ ^ 2 / (n : ℝ))) := by
  intro Y'
  have hp_i := fun i ↦ batchMeasure_exp_signed_bin_quad_le hn hb hμ hδ0 hδ1 hp hC3 hγ0 hγ_le
    (Or.inl rfl) y i
  have hm_i := fun i ↦ batchMeasure_exp_signed_bin_quad_le hn hb hμ hδ0 hδ1 hp hC3 hγ0 hγ_le
    (Or.inr rfl) y i
  have hphi_eq : (fun z ↦ phiPotential γ (Y' z)) = fun z ↦ ∑ i : Fin n, Real.exp (1 * γ *
      batchRawUpdate y (fun l ↦ sampleBin (by omega) p (z l).1) (fun l ↦ (z l).2) b i) :=
    funext fun _ ↦ by
      rw [phiPotential_batchSortedUpdate, phiPotential_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ congrArg Real.exp (by ring)
  have hpsi_eq : (fun z ↦ psiPotential γ (Y' z)) = fun z ↦ ∑ i : Fin n, Real.exp (-1 * γ *
      batchRawUpdate y (fun l ↦ sampleBin (by omega) p (z l).1) (fun l ↦ (z l).2) b i) :=
    funext fun _ ↦ by
      rw [psiPotential_batchSortedUpdate, psiPotential_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ congrArg Real.exp (by ring)
  refine ⟨by rw [hphi_eq]; exact integrable_finsetSum _ fun i _ ↦ (hp_i i).1,
    by rw [hpsi_eq]; exact integrable_finsetSum _ fun i _ ↦ (hm_i i).1, ?_, ?_⟩
  · rw [hphi_eq, integral_finsetSum _ fun i _ ↦ (hp_i i).1]
    exact Finset.sum_le_sum fun i _ ↦ (hp_i i).2.trans_eq
      (by rw [phiBin_apply]; congr 1 <;> [exact congrArg Real.exp (by ring); ring])
  · rw [hpsi_eq, integral_finsetSum _ fun i _ ↦ (hm_i i).1]
    exact Finset.sum_le_sum fun i _ ↦ (hm_i i).2.trans_eq
      (by rw [psiBin_apply]; congr 1 <;> [exact congrArg Real.exp (by ring); ring])

private lemma measurable_batchSortedUpdate_fun {n b : ℕ} (hn : 0 < n)
    {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol_meas : ∀ j : ℕ, Measurable[allocFiltration (j * b)] (policy j)) (k r : ℕ)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
    Measurable[(allocFiltration (k * b)).prod inferInstance]
      (Function.uncurry fun ω (z : Fin b → BatchStepSpace) ↦
        f (batchSortedUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (z l).1) (fun l : Fin b ↦ (z l).2) r)) := by
  let mF :=
    (allocFiltration (k * b)).prod (inferInstance : MeasurableSpace (Fin b → BatchStepSpace))
  have hfst : Measurable[mF, allocFiltration (k * b)] Prod.fst :=
    @measurable_fst _ _ (allocFiltration (k * b)) _
  have hsnd : Measurable[mF, inferInstance]
      (Prod.snd : AllocTraj × (Fin b → BatchStepSpace) → Fin b → BatchStepSpace) :=
    @measurable_snd _ _ (allocFiltration (k * b)) _
  refine (hf.comp (measurable_sortDesc n)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  rw [show (fun q : AllocTraj × (Fin b → BatchStepSpace) ↦ batchRawUpdate
      (batchSortedLoad hn b policy k q.1)
      (fun l : Fin b ↦ sampleBin hn (policy k q.1) (q.2 l).1) (fun l : Fin b ↦ (q.2 l).2) r i) =
      fun q ↦ batchSortedLoad hn b policy k q.1 i + ∑ l ∈ Finset.univ.filter
        (fun l : Fin b ↦ (l : ℕ) < r), ((if sampleBin hn (policy k q.1) (q.2 l).1 = i
          then (q.2 l).2 else 0) - (q.2 l).2 / (n : ℝ)) from
        funext fun q ↦ batchRawUpdate_apply _ _ _ _ _]
  refine ((measurable_pi_apply i).comp ((measurable_batchSortedLoad hn b hpol_meas k).comp
    hfst)).add (Finset.measurable_sum _ fun l _ ↦ ?_)
  have hpl : Measurable[mF] (fun q ↦ q.2 l) := (measurable_pi_apply l).comp hsnd
  have hbin : Measurable[mF] (fun q ↦ sampleBin hn (policy k q.1) (q.2 l).1) :=
    (measurable_uncurry_sampleBin hn).comp
      (((hpol_meas k).comp hfst).prodMk (measurable_fst.comp hpl))
  have hw : Measurable[mF] (fun q ↦ (q.2 l).2) := measurable_snd.comp hpl
  exact (Measurable.ite (hbin (measurableSet_singleton i)) hw measurable_const).sub (hw.div_const _)

private lemma satisfiesC3_mono_scaled {n : ℕ} {p : Fin n → ℝ} {rC ε : ℝ}
    (hrC0 : 0 < rC) (hrC1 : rC ≤ 1) (hC3 : SatisfiesC3 p (1 + rC * ε)) :
    SatisfiesC3 p (1 + ε) := by
  have hε0 : 0 < ε := by nlinarith [hC3.1]
  refine ⟨by linarith, fun i ↦ (hC3.2 i).trans ?_⟩
  simp only [add_sub_cancel_left]
  exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n)

private lemma sum_phiBin_quad_eq_of_hlin {n : ℕ} {γ R K : ℝ} {y p_act p_base : Fin n → ℝ}
    (hlin : ∀ f : Fin n → ℝ, (∀ i j : Fin n, y i = y j → f i = f j) →
      (∑ i : Fin n, f i * p_act i) = ∑ i : Fin n, f i * p_base i) :
    (∑ i : Fin n, phiBin γ y i *
        (1 + (p_act i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
      ∑ i : Fin n, phiBin γ y i *
        (1 + (p_base i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))) := by
  have hphi := hlin (phiBin γ y) fun i j hij ↦ by simp only [phiBin_apply, hij]
  have hsplit : ∀ p : Fin n → ℝ, (∑ i : Fin n, phiBin γ y i *
      (1 + (p i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
      R * γ * (∑ i : Fin n, phiBin γ y i * p i) +
        ∑ i : Fin n, phiBin γ y i * (1 - (1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))) := by
    intro p; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit p_act, hsplit p_base, hphi]

private lemma sum_psiBin_quad_eq_of_hlin {n : ℕ} {γ R K : ℝ} {y p_act p_base : Fin n → ℝ}
    (hlin : ∀ f : Fin n → ℝ, (∀ i j : Fin n, y i = y j → f i = f j) →
      (∑ i : Fin n, f i * p_act i) = ∑ i : Fin n, f i * p_base i) :
    (∑ i : Fin n, psiBin γ y i *
        (1 + (1 / (n : ℝ) - p_act i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
      ∑ i : Fin n, psiBin γ y i *
        (1 + (1 / (n : ℝ) - p_base i) * R * γ + K * R * (γ ^ 2 / (n : ℝ))) := by
  have hpsi := hlin (psiBin γ y) fun i j hij ↦ by simp only [psiBin_apply, hij]
  have hsplit : ∀ p : Fin n → ℝ, (∑ i : Fin n, psiBin γ y i *
      (1 + (1 / (n : ℝ) - p i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
      -(R * γ) * (∑ i : Fin n, psiBin γ y i * p i) +
        ∑ i : Fin n, psiBin γ y i * (1 + (1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))) := by
    intro p; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit p_act, hsplit p_base, hpsi]

private lemma dropK_bounds_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {δ S rε γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : 1 ≤ S) (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hγ0 : 0 < γ)
    (hγ_le : γ ≤ rε * gamma1Param δ S n b) :
    0 < dropK n b S ∧ γ ≤ gamma1Param δ S n b ∧
      γ ≤ (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) * δ / (8 * dropK n b S) := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS; have hlog_pos := log_pos_of_two_le hn
  have hb0 : 0 < b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb)
  have hγ1_pos := gamma1Param_pos hδ0 hS0 hn hb0
  have hdiv_le : γ / rε ≤ gamma1Param δ S n b :=
    (div_le_iff₀ hrε0).mpr (hγ_le.trans_eq (mul_comm _ _))
  rcases dropK_bounds hn hb hδ0 hδ1 hS (div_pos hγ0 hrε0) hdiv_le with ⟨hK_pos, hdiv_K, _⟩
  exact ⟨hK_pos, hγ_le.trans (mul_le_of_le_one_left hγ1_pos.le hrε1),
    ((div_le_iff₀ hrε0).mp hdiv_K).trans_eq (by ring)⟩

/-- Deterministic single-batch drift inequality for `gammaPotential γ` over `batchMeasure b μ`
with scaled bias `rε`, regularity `rC`, and tie-breaking base vector `p_base`. -/
theorem integral_batchMeasure_gamma2_drift_le_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    {y p_act p_base : Fin n → ℝ} (hy : IsSortedNormalized y)
    (hp_act : IsProbVec p_act) (hp_base : IsProbVec p_base)
    (hC1 : SatisfiesC1 p_base δ (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : SatisfiesC3 p_act (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ f : Fin n → ℝ, (∀ i j : Fin n, y i = y j → f i = f j) →
      (∑ i : Fin n, f i * p_act i) = ∑ i : Fin n, f i * p_base i)
    (hγ0 : 0 < γ) (hγ_le : γ ≤ rε * gamma1Param δ S n b) :
    Integrable (fun z : Fin b → BatchStepSpace ↦ gammaPotential γ (batchSortedUpdate y
      (fun l : Fin b ↦ sampleBin (by omega) p_act (z l).1) (fun l : Fin b ↦ (z l).2) b))
      (batchMeasure b μ) ∧
    (∫ z : Fin b → BatchStepSpace, gammaPotential γ (batchSortedUpdate y
        (fun l : Fin b ↦ sampleBin (by omega) p_act (z l).1) (fun l : Fin b ↦ (z l).2) b)
      ∂batchMeasure b μ) ≤ gammaPotential γ y * (1 - (b : ℝ) *
        (γ * (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) * δ / (8 * (n : ℝ)))) +
      (b : ℝ) * hyperbolic_cosine_drift_const δ * γ *
        (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) := by
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1; have hlog_pos := log_pos_of_two_le hn
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb
  rcases dropK_bounds_scaled hn hb hδ0 hδ1 hS1 hrε0 hrε1 hγ0 hγ_le with ⟨hK_pos, hγ_le1, hγ_K⟩
  rcases batchMeasure_exp_phi_psi_quad hn hb hμ hδ0 hδ1 hp_act
    (satisfiesC3_mono_scaled hrC0 hrC1 hC3) hγ0 hγ_le1 y with ⟨hInt_phi, hInt_psi, hPhi, hPsi⟩
  refine ⟨by simp only [gammaPotential_eq_add]; exact hInt_phi.add hInt_psi, ?_⟩
  rw [sum_phiBin_quad_eq_of_hlin hlin] at hPhi; rw [sum_psiBin_quad_eq_of_hlin hlin] at hPsi
  have hadd : (∫ z, gammaPotential γ (batchSortedUpdate y
        (fun l ↦ sampleBin (by omega) p_act (z l).1) (fun l ↦ (z l).2) b) ∂batchMeasure b μ) =
      (∫ z, phiPotential γ (batchSortedUpdate y (fun l ↦ sampleBin (by omega) p_act (z l).1)
        (fun l ↦ (z l).2) b) ∂batchMeasure b μ) +
      (∫ z, psiPotential γ (batchSortedUpdate y (fun l ↦ sampleBin (by omega) p_act (z l).1)
        (fun l ↦ (z l).2) b) ∂batchMeasure b μ) := by
    simp only [gammaPotential_eq_add]; exact integral_add hInt_phi hInt_psi
  have hdrift := hyperbolic_cosine_deterministic_drift (by omega : 1 ≤ n)
    hy hp_base hC1 hγ0 hK_pos hγ_K hb_pos
  have hrew_phi : (∑ i : Fin n, phiBin γ y i * (1 + (p_base i - 1 / (n : ℝ)) * (b : ℝ) * γ +
      dropK n b S * (b : ℝ) * (γ ^ 2 / (n : ℝ)))) = phiPotential γ y + ∑ i : Fin n, phiBin γ y i *
      ((p_base i - 1 / (n : ℝ)) * (b : ℝ) * γ + dropK n b S * (b : ℝ) * (γ ^ 2 / (n : ℝ))) := by
    rw [phiPotential_eq_sum_phiBin, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrew_psi : (∑ i : Fin n, psiBin γ y i * (1 + (1 / (n : ℝ) - p_base i) * (b : ℝ) * γ +
      dropK n b S * (b : ℝ) * (γ ^ 2 / (n : ℝ)))) = psiPotential γ y + ∑ i : Fin n, psiBin γ y i *
      ((1 / (n : ℝ) - p_base i) * (b : ℝ) * γ + dropK n b S * (b : ℝ) * (γ ^ 2 / (n : ℝ))) := by
    rw [psiPotential_eq_sum_psiBin, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [(gammaPotential_eq_add γ y).symm]

/-- Deterministic single-batch drift inequality for `gammaPotential γ` over `batchMeasure b μ`
for all `n ≥ 2`, `2 * n * log n ≤ b`, and `0 < γ ≤ gamma1Param δ S n b`. -/
theorem integral_batchMeasure_gamma2_drift_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1) {y p : Fin n → ℝ}
    (hy : IsSortedNormalized y) (hp : IsProbVec p)
    (hC1 : SatisfiesC1 p δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : SatisfiesC3 p (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hγ0 : 0 < γ) (hγ_le : γ ≤ gamma1Param δ S n b) :
    Integrable (fun z : Fin b → BatchStepSpace ↦ gammaPotential γ (batchSortedUpdate y
      (fun l : Fin b ↦ sampleBin (by omega) p (z l).1) (fun l : Fin b ↦ (z l).2) b))
      (batchMeasure b μ) ∧
    (∫ z : Fin b → BatchStepSpace, gammaPotential γ (batchSortedUpdate y
        (fun l : Fin b ↦ sampleBin (by omega) p (z l).1) (fun l : Fin b ↦ (z l).2) b)
      ∂batchMeasure b μ) ≤ gammaPotential γ y * (1 - (b : ℝ) *
        (γ * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) * δ / (8 * (n : ℝ)))) +
      (b : ℝ) * hyperbolic_cosine_drift_const δ * γ *
        Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) := by
  simpa only [one_mul] using integral_batchMeasure_gamma2_drift_le_scaled hn hb hμ hδ0 hδ1
    zero_lt_one le_rfl zero_lt_one le_rfl hy hp hp (by simpa only [one_mul] using hC1)
    (by simpa only [one_mul] using hC3) (fun _ _ ↦ rfl) hγ0 (by simpa only [one_mul] using hγ_le)

private lemma gamma2_drift_algebra_scaled {δ S rε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 1 ≤ S)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) :
    let ε₀ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
    let γ₂ := rε * gamma2Param δ S n b
    let c1 := rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S))
    0 < c1 ∧ c1 < 1 / 2 ∧ (b : ℝ) * (γ₂ * (rε * ε₀) * δ / (8 * (n : ℝ))) = 2 * c1 ∧
      (b : ℝ) * hyperbolic_cosine_drift_const δ * γ₂ * (rε * ε₀) =
        c1 * (strongGapDriftConst δ * (n : ℝ)) := by
  intro ε₀ γ₂ c1; have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hlog_pos := log_pos_of_two_le hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb
  have hc1_half : c1 < 1 / 2 := by
    have h1 : δ ^ 2 < 1 := by nlinarith
    have h2 : rε ^ 2 ≤ 1 := by nlinarith
    have h3 : δ ^ 2 / (16 * 8 * 30 * 40 * S) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    dsimp only [c1]; nlinarith [show 0 < δ ^ 2 / (16 * 8 * 30 * 40 * S) by positivity]
  have hγ2ε : gamma2Param δ S n b * ε₀ = (δ / (8 * 30 * 40 * S)) * ((n : ℝ) / (b : ℝ)) := by
    rw [gamma2Param_apply, gamma1Param_apply, show ((δ / (40 * S)) * _ / (8 * 30)) * ε₀ =
      (δ / (8 * 30 * 40 * S)) * (ε₀ * Real.sqrt ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ)))) by ring,
      (gamma1_mul_log_eq (δ := δ) hS0 hn hb_pos).2.1]
  refine ⟨by dsimp only [c1]; positivity, hc1_half, ?_, ?_⟩
  · have hrew : (b : ℝ) * (γ₂ * (rε * ε₀) * δ / (8 * (n : ℝ))) =
        rε ^ 2 * ((b : ℝ) * ((gamma2Param δ S n b * ε₀) * δ / (8 * (n : ℝ)))) := by
      dsimp only [γ₂]; ring
    rw [hrew, hγ2ε]; dsimp only [c1]; field_simp [hb_pos.ne', hn_pos.ne', hS0.ne']; ring
  · have hrew : (b : ℝ) * hyperbolic_cosine_drift_const δ * γ₂ * (rε * ε₀) =
        rε ^ 2 * ((b : ℝ) * hyperbolic_cosine_drift_const δ * (gamma2Param δ S n b * ε₀)) := by
      dsimp only [γ₂]; ring
    rw [hrew, hγ2ε, strongGapDriftConst_apply]
    dsimp only [c1]; field_simp [hb_pos.ne', hS0.ne', hδ0.ne']

private lemma drop_sub_n_div_log_sq_scaled {δ S rε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 1 ≤ S)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    (hlog : 1 / Real.log (n : ℝ) ≤ rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S)))
    {g : ℝ} (hg : g ≤ strongGapDriftConst δ * (n : ℝ)) :
    g * (1 - 2 * (rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S)))) +
      (rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S))) * (strongGapDriftConst δ * (n : ℝ)) ≤
      strongGapDriftConst δ * (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  set c1 := rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S))
  have hc1_half : c1 < 1 / 2 := by
    have h1 : δ ^ 2 < 1 := by nlinarith
    have h2 : rε ^ 2 ≤ 1 := by nlinarith
    have h3 : δ ^ 2 / (16 * 8 * 30 * 40 * S) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    dsimp only [c1]; nlinarith [show 0 < δ ^ 2 / (16 * 8 * 30 * 40 * S) by positivity]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hlog_pos := log_pos_of_two_le hn
  have hinv_le : 1 / Real.log (n : ℝ) ≤ strongGapDriftConst δ := by
    have : 1 / Real.log (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hlog_pos]; linarith [half_lt_log_of_two_le hn]
    linarith [strongGapDriftConst_ge_256 hδ0 hδ1]
  have h1 : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ c1 * (strongGapDriftConst δ * (n : ℝ)) := by
    rw [show (n : ℝ) / (Real.log (n : ℝ)) ^ 2 = (1 / Real.log (n : ℝ)) *
      ((1 / Real.log (n : ℝ)) * (n : ℝ)) by ring]
    exact mul_le_mul hlog (mul_le_mul_of_nonneg_right hinv_le hn_pos.le)
      (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ 1 - 2 * c1)]

/-- Scaled deterministic single-batch drop for `gammaPotential (rε * gamma2Param δ S n b)` when
`Γ₂(y) ≤ c̃ * n`, `1 / log n ≤ rε^2 * (δ^2 / (16 * 8 * 30 * 40 * S))`, and `p_act` agrees with
`p_base` on equal-load bins. -/
theorem integral_batchMeasure_gamma2_le_of_le_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S)))
    {y p_act p_base : Fin n → ℝ} (hy : IsSortedNormalized y)
    (hp_act : IsProbVec p_act) (hp_base : IsProbVec p_base)
    (hC1 : SatisfiesC1 p_base δ (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : SatisfiesC3 p_act (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ f : Fin n → ℝ, (∀ i j : Fin n, y i = y j → f i = f j) →
      (∑ i : Fin n, f i * p_act i) = ∑ i : Fin n, f i * p_base i)
    (hy_le : gammaPotential (rε * gamma2Param δ S n b) y ≤ strongGapDriftConst δ * (n : ℝ)) :
    (∫ z : Fin b → BatchStepSpace, gammaPotential (rε * gamma2Param δ S n b) (batchSortedUpdate y
        (fun l : Fin b ↦ sampleBin (by omega) p_act (z l).1) (fun l : Fin b ↦ (z l).2) b)
      ∂batchMeasure b μ) ≤ strongGapDriftConst δ * (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1; have hlog_pos := log_pos_of_two_le hn
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  have hb_pos : 0 < b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb)
  have hdrift := (integral_batchMeasure_gamma2_drift_le_scaled hn hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1
    hy hp_act hp_base hC1 hC3 hlin (mul_pos hrε0 (gamma2Param_pos hδ0 hS0 hn hb_pos))
    (mul_le_mul_of_nonneg_left (gamma2Param_le_gamma1Param hδ0.le hS0 n b) hrε0.le)).2
  rcases gamma2_drift_algebra_scaled hδ0 hδ1 hS1 hrε0 hrε1 hn hb with ⟨_, _, hid1, hid2⟩
  rw [hid1, hid2] at hdrift
  exact hdrift.trans (drop_sub_n_div_log_sq_scaled hδ0 hδ1 hS1 hrε0 hrε1 hn hlog hy_le)

/-- Deterministic single-batch drop for `gammaPotential (gamma2Param δ S n b)` when
`Γ₂(y) ≤ c̃ * n` and `1 / log n ≤ δ^2 / (16 * 8 * 30 * 40 * S)` (used in `StrongGapStep1B`). -/
theorem integral_batchMeasure_gamma2_le_of_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ δ ^ 2 / (16 * 8 * 30 * 40 * S)) {y p : Fin n → ℝ}
    (hy : IsSortedNormalized y) (hp : IsProbVec p)
    (hC1 : SatisfiesC1 p δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : SatisfiesC3 p (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hy_le : gammaPotential (gamma2Param δ S n b) y ≤ strongGapDriftConst δ * (n : ℝ)) :
    (∫ z : Fin b → BatchStepSpace, gammaPotential (gamma2Param δ S n b) (batchSortedUpdate y
        (fun l : Fin b ↦ sampleBin (by omega) p (z l).1) (fun l : Fin b ↦ (z l).2) b)
      ∂batchMeasure b μ) ≤ strongGapDriftConst δ * (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  simpa only [one_mul] using integral_batchMeasure_gamma2_le_of_le_scaled hn hb hμ hδ0 hδ1
    zero_lt_one le_rfl zero_lt_one le_rfl (by simpa only [one_pow, one_mul] using hlog) hy hp hp
    (by simpa only [one_mul] using hC1) (by simpa only [one_mul] using hC3) (fun _ _ ↦ rfl)
    (by simpa only [one_mul] using hy_le)

private lemma condExp_batch_pot_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol_meas : ∀ j : ℕ, Measurable[allocFiltration (j * b)] (policy j)) (k : ℕ)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (batchSortedLoad hn b policy (k + 1) ω)) (allocMeasure μ))
    {rhs : AllocTraj → ℝ} (hbound : ∀ ω, (∫ z : Fin b → BatchStepSpace,
      f (batchSortedUpdate (batchSortedLoad hn b policy k ω)
        (fun l : Fin b ↦ sampleBin hn (policy k ω) (z l).1) (fun l : Fin b ↦ (z l).2) b)
      ∂batchMeasure b μ) ≤ rhs ω) :
    (allocMeasure μ)[fun ω ↦ f (batchSortedLoad hn b policy (k + 1) ω) |
      allocFiltration (k * b)] ≤ᵐ[allocMeasure μ] rhs := by
  let F : AllocTraj → (Fin b → BatchStepSpace) → ℝ := fun ω z ↦ f (batchSortedUpdate
    (batchSortedLoad hn b policy k ω) (fun l ↦ sampleBin hn (policy k ω) (z l).1)
    (fun l ↦ (z l).2) b)
  have heq : (fun ω ↦ F ω (batchDraw b k ω)) = fun ω ↦ f (batchSortedLoad hn b policy (k + 1) ω) :=
    funext fun ω ↦ by simp only [F, batchSortedLoad_succ]
  exact ((heq ▸ condExp_batch_eq_integral (measurable_batchSortedUpdate_fun hn hpol_meas k b hf)
    (by rwa [heq])).mono fun ω hω ↦ hω.trans_le (hbound ω))

private lemma gamma_batchSortedLoad_drift_and_exp_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    {policy p_base : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hp_base : ∀ k ω, IsProbVec (p_base k ω))
    (hC1 : ∀ k ω, SatisfiesC1 (p_base k ω) δ
      (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
      (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
        batchSortedLoad (by omega) b policy k ω j → f i = f j) →
      (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i)
    (hγ0 : 0 < γ) (hγ_le : γ ≤ rε * gamma1Param δ S n b) :
    (∀ k : ℕ, (allocMeasure μ)[fun ω ↦
        gammaPotential γ (batchSortedLoad (by omega) b policy (k + 1) ω) |
      allocFiltration (k * b)] ≤ᵐ[allocMeasure μ] fun ω ↦
        gammaPotential γ (batchSortedLoad (by omega) b policy k ω) * (1 - (b : ℝ) *
          (γ * (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) * δ / (8 * (n : ℝ)))) +
        (b : ℝ) * hyperbolic_cosine_drift_const δ * γ *
          (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) ∧
    (∀ k : ℕ, (∫ ω, gammaPotential γ (batchSortedLoad (by omega) b policy k ω) ∂allocMeasure μ) ≤
      (strongGapDriftConst δ / 2) * (n : ℝ)) := by
  have : IsProbabilityMeasure μ := hμ.1.1; have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hlog_pos := log_pos_of_two_le hn
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb
  rcases dropK_bounds_scaled hn hb hδ0 hδ1 hS1 hrε0 hrε1 hγ0 hγ_le with ⟨hK_pos, hγ_le1, hγ_K⟩
  have hγ_lt : γ < min (ζ / 2) 1 :=
    hγ_le1.trans_lt (gamma1Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn hb)
  have hInt := integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist
    (by omega) hμ hpol hγ0 hγ_lt
  have hres := hyperbolic_cosine_expectation_of_condExp_potential (allocMeasure μ)
    (fun t ↦ allocFiltration (t * b)) (fun t ↦ allocFiltration.le (t * b)) (by omega : 1 ≤ n)
    hK_pos hγ0 (le_min (hγ_lt.le.trans (min_le_right _ _)) hγ_K) hb_pos
    (measurable_batchSortedLoad (by omega) b hpol.1)
    (fun k ω ↦ isSortedNormalized_batchSortedLoad (by omega) b policy k ω)
    (batchSortedLoad_zero (by omega) b policy) hp_base hC1 hInt
    (fun k ↦ condExp_batch_pot_le (by omega) hpol.1 k (measurable_phiPotential γ)
      (integrable_phiPotential_of_integrable_gammaPotential ((measurable_batchSortedLoad
        (by omega) b hpol.1 (k + 1)).mono (allocFiltration.le _) le_rfl) (hInt (k + 1)))
      fun ω ↦ (batchMeasure_exp_phi_psi_quad hn hb hμ hδ0 hδ1 (hpol.2 k ω)
        (satisfiesC3_mono_scaled hrC0 hrC1 (hC3 k ω)) hγ0 hγ_le1 _).2.2.1.trans_eq
        (sum_phiBin_quad_eq_of_hlin (hlin k ω)))
    (fun k ↦ condExp_batch_pot_le (by omega) hpol.1 k (measurable_psiPotential γ)
      (integrable_psiPotential_of_integrable_gammaPotential ((measurable_batchSortedLoad
        (by omega) b hpol.1 (k + 1)).mono (allocFiltration.le _) le_rfl) (hInt (k + 1)))
      fun ω ↦ (batchMeasure_exp_phi_psi_quad hn hb hμ hδ0 hδ1 (hpol.2 k ω)
        (satisfiesC3_mono_scaled hrC0 hrC1 (hC3 k ω)) hγ0 hγ_le1 _).2.2.2.trans_eq
        (sum_psiBin_quad_eq_of_hlin (hlin k ω)))
  exact ⟨hres.1, fun k ↦ (hres.2 k).trans_eq (by rw [strongGapDriftConst_apply]; ring_nf)⟩

/-- Scaled uniform expectation bound `E[Γ₁^k] ≤ (c̃ / 2) * n` with tie-breaking base policy
`p_base` and parameter `rε * gamma1Param δ S n b`. -/
theorem gamma1_expectation_le_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    {policy p_base : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hp_base : ∀ k ω, IsProbVec (p_base k ω))
    (hC1 : ∀ k ω, SatisfiesC1 (p_base k ω) δ
      (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
      (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
        batchSortedLoad (by omega) b policy k ω j → f i = f j) →
      (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) (k : ℕ) :
    (∫ ω, gammaPotential (rε * gamma1Param δ S n b)
      (batchSortedLoad (by omega) b policy k ω) ∂allocMeasure μ) ≤
      (strongGapDriftConst δ / 2) * (n : ℝ) :=
  (gamma_batchSortedLoad_drift_and_exp_scaled hn hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 hpol hp_base
    hC1 hC3 hlin (mul_pos hrε0 (gamma1Param_pos hδ0
      (lt_of_lt_of_le zero_lt_one ((le_max_left 1 (1 / ζ)).trans hμ.2.1)) hn
      (Nat.cast_pos.mp (lt_of_lt_of_le (by have := log_pos_of_two_le hn; positivity) hb))))
    le_rfl).2 k

/-- Uniform expectation bound `E[Γ₁^k] ≤ (c̃ / 2) * n` for all `n ≥ 2` and `2 * n * log n ≤ b`. -/
theorem gamma1_expectation_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC1 : ∀ k ω, SatisfiesC1 (policy k ω) δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω,
      SatisfiesC3 (policy k ω) (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) (k : ℕ) :
    (∫ ω, gammaPotential (gamma1Param δ S n b)
      (batchSortedLoad (by omega) b policy k ω) ∂allocMeasure μ) ≤
      (strongGapDriftConst δ / 2) * (n : ℝ) := by
  simpa only [one_mul] using gamma1_expectation_le_scaled hn hb hμ hδ0 hδ1 zero_lt_one le_rfl
    zero_lt_one le_rfl hpol hpol.2 (fun k ω ↦ by simpa only [one_mul] using hC1 k ω)
    (fun k ω ↦ by simpa only [one_mul] using hC3 k ω) (fun _ _ _ _ ↦ rfl) k

/-- Scaled uniform expectation bound `E[Γ₂^k] ≤ (c̃ / 2) * n` with tie-breaking base policy
`p_base` and parameter `rε * gamma2Param δ S n b`. -/
theorem gamma2_expectation_le_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    {policy p_base : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hp_base : ∀ k ω, IsProbVec (p_base k ω))
    (hC1 : ∀ k ω, SatisfiesC1 (p_base k ω) δ
      (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
      (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
        batchSortedLoad (by omega) b policy k ω j → f i = f j) →
      (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) (k : ℕ) :
    (∫ ω, gammaPotential (rε * gamma2Param δ S n b)
      (batchSortedLoad (by omega) b policy k ω) ∂allocMeasure μ) ≤
      (strongGapDriftConst δ / 2) * (n : ℝ) :=
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (1 / ζ)).trans hμ.2.1)
  (gamma_batchSortedLoad_drift_and_exp_scaled hn hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 hpol hp_base
    hC1 hC3 hlin (mul_pos hrε0 (gamma2Param_pos hδ0 hS0 hn
      (Nat.cast_pos.mp (lt_of_lt_of_le (by have := log_pos_of_two_le hn; positivity) hb))))
    (mul_le_mul_of_nonneg_left (gamma2Param_le_gamma1Param hδ0.le hS0 n b) hrε0.le)).2 k

/-- Uniform expectation bound `E[Γ₂^k] ≤ (c̃ / 2) * n` for all `n ≥ 2` and `2 * n * log n ≤ b`. -/
theorem gamma2_expectation_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC1 : ∀ k ω, SatisfiesC1 (policy k ω) δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω,
      SatisfiesC3 (policy k ω) (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) (k : ℕ) :
    (∫ ω, gammaPotential (gamma2Param δ S n b)
      (batchSortedLoad (by omega) b policy k ω) ∂allocMeasure μ) ≤
      (strongGapDriftConst δ / 2) * (n : ℝ) := by
  simpa only [one_mul] using gamma2_expectation_le_scaled hn hb hμ hδ0 hδ1 zero_lt_one le_rfl
    zero_lt_one le_rfl hpol hpol.2 (fun k ω ↦ by simpa only [one_mul] using hC1 k ω)
    (fun k ω ↦ by simpa only [one_mul] using hC3 k ω) (fun _ _ _ _ ↦ rfl) k

private lemma condExp_gamma2_drift_step_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    {policy p_base : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hp_base : ∀ k ω, IsProbVec (p_base k ω))
    (hC1 : ∀ k ω, SatisfiesC1 (p_base k ω) δ
      (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
      (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
        batchSortedLoad (by omega) b policy k ω j → f i = f j) →
      (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) (k : ℕ) :
    ∀ᵐ ω ∂allocMeasure μ, (allocMeasure μ)[fun ω' ↦ gammaPotential (rε * gamma2Param δ S n b)
        (batchSortedLoad (by omega) b policy (k + 1) ω') | allocFiltration (k * b)] ω ≤
      gammaPotential (rε * gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) *
        (1 - 2 * (rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S)))) +
      (rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S))) * (strongGapDriftConst δ * (n : ℝ)) := by
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1; have hlog_pos := log_pos_of_two_le hn
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  have hb_pos : 0 < b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb)
  have hdrift := (gamma_batchSortedLoad_drift_and_exp_scaled hn hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1
    hpol hp_base hC1 hC3 hlin (mul_pos hrε0 (gamma2Param_pos hδ0 hS0 hn hb_pos))
    (mul_le_mul_of_nonneg_left (gamma2Param_le_gamma1Param hδ0.le hS0 n b) hrε0.le)).1 k
  rcases gamma2_drift_algebra_scaled hδ0 hδ1 hS1 hrε0 hrε1 hn hb with ⟨_, _, hid1, hid2⟩
  exact hdrift.mono fun ω hω ↦ by dsimp only at hω; rwa [hid1, hid2] at hω

/-- Scaled conditional exponential drop for `Γ₂^{k+1}` given `ℱ^{k*b}` on `{c̃ * n ≤ Γ₂^k}` with
tie-breaking base policy `p_base`. -/
theorem condExp_gamma2_le_of_ge_explicit_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S)))
    {policy p_base : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hp_base : ∀ k ω, IsProbVec (p_base k ω))
    (hC1 : ∀ k ω, SatisfiesC1 (p_base k ω) δ
      (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
      (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
        batchSortedLoad (by omega) b policy k ω j → f i = f j) →
      (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) (k : ℕ) :
    ∀ᵐ ω ∂allocMeasure μ,
      strongGapDriftConst δ * (n : ℝ) ≤
        gammaPotential (rε * gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) →
      (allocMeasure μ)[fun ω' ↦
          gammaPotential (rε * gamma2Param δ S n b)
            (batchSortedLoad (by omega) b policy (k + 1) ω') |
        allocFiltration (k * b)] ω ≤
        gammaPotential (rε * gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) *
          (1 - 1 / Real.log (n : ℝ)) := by
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (1 / ζ)).trans hμ.2.1)
  refine (condExp_gamma2_drift_step_scaled hn hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1
    hpol hp_base hC1 hC3 hlin k).mono fun ω hω hge ↦ ?_
  have hg := gammaPotential_nonneg (rε * gamma2Param δ S n b)
    (batchSortedLoad (by omega) b policy k ω)
  set c1 := rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S))
  nlinarith [mul_le_mul_of_nonneg_left hge (by dsimp only [c1]; positivity : 0 ≤ c1),
    mul_le_mul_of_nonneg_left (by linarith : 1 - c1 ≤ 1 - 1 / Real.log (n : ℝ)) hg]

/-- Conditional exponential drop for `Γ₂^{k+1}` given `ℱ^{k*b}` on `{c̃ * n ≤ Γ₂^k}` under the
explicit condition `1 / log n ≤ δ^2 / (16 * 8 * 30 * 40 * S)`. -/
theorem condExp_gamma2_le_of_ge_explicit {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ δ ^ 2 / (16 * 8 * 30 * 40 * S))
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC1 : ∀ k ω, SatisfiesC1 (policy k ω) δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω,
      SatisfiesC3 (policy k ω) (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) (k : ℕ) :
    ∀ᵐ ω ∂allocMeasure μ,
      strongGapDriftConst δ * (n : ℝ) ≤
        gammaPotential (gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) →
      (allocMeasure μ)[fun ω' ↦
          gammaPotential (gamma2Param δ S n b) (batchSortedLoad (by omega) b policy (k + 1) ω') |
        allocFiltration (k * b)] ω ≤
        gammaPotential (gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) *
          (1 - 1 / Real.log (n : ℝ)) := by
  simpa only [one_mul] using condExp_gamma2_le_of_ge_explicit_scaled hn hb hμ hδ0 hδ1 zero_lt_one
    le_rfl zero_lt_one le_rfl (by simpa only [one_pow, one_mul] using hlog) hpol hpol.2
    (fun k ω ↦ by simpa only [one_mul] using hC1 k ω)
    (fun k ω ↦ by simpa only [one_mul] using hC3 k ω) (fun _ _ _ _ ↦ rfl) k

/-- Scaled conditional drift bound for `Γ₂^{k+1}` given `ℱ^{k*b}` on `{Γ₂^k ≤ c̃ * n}` with
tie-breaking base policy `p_base`. -/
theorem condExp_gamma2_le_of_le_explicit_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S)))
    {policy p_base : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hp_base : ∀ k ω, IsProbVec (p_base k ω))
    (hC1 : ∀ k ω, SatisfiesC1 (p_base k ω) δ
      (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
      (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
        batchSortedLoad (by omega) b policy k ω j → f i = f j) →
      (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) (k : ℕ) :
    ∀ᵐ ω ∂allocMeasure μ,
      gammaPotential (rε * gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) ≤
        strongGapDriftConst δ * (n : ℝ) →
      (allocMeasure μ)[fun ω' ↦
          gammaPotential (rε * gamma2Param δ S n b)
            (batchSortedLoad (by omega) b policy (k + 1) ω') |
        allocFiltration (k * b)] ω ≤
        strongGapDriftConst δ * (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
  (condExp_gamma2_drift_step_scaled hn hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 hpol hp_base hC1 hC3
    hlin k).mono fun _ hω hle ↦
      hω.trans (drop_sub_n_div_log_sq_scaled hδ0 hδ1 ((le_max_left 1 (1 / ζ)).trans hμ.2.1)
        hrε0 hrε1 hn hlog hle)

/-- Conditional drift bound for `Γ₂^{k+1}` given `ℱ^{k*b}` on `{Γ₂^k ≤ c̃ * n}` under the
explicit condition `1 / log n ≤ δ^2 / (16 * 8 * 30 * 40 * S)`. -/
theorem condExp_gamma2_le_of_le_explicit {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ δ ^ 2 / (16 * 8 * 30 * 40 * S))
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC1 : ∀ k ω, SatisfiesC1 (policy k ω) δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω,
      SatisfiesC3 (policy k ω) (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) (k : ℕ) :
    ∀ᵐ ω ∂allocMeasure μ,
      gammaPotential (gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) ≤
        strongGapDriftConst δ * (n : ℝ) →
      (allocMeasure μ)[fun ω' ↦
          gammaPotential (gamma2Param δ S n b) (batchSortedLoad (by omega) b policy (k + 1) ω') |
        allocFiltration (k * b)] ω ≤
        strongGapDriftConst δ * (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  simpa only [one_mul] using condExp_gamma2_le_of_le_explicit_scaled hn hb hμ hδ0 hδ1 zero_lt_one
    le_rfl zero_lt_one le_rfl (by simpa only [one_pow, one_mul] using hlog) hpol hpol.2
    (fun k ω ↦ by simpa only [one_mul] using hC1 k ω)
    (fun k ω ↦ by simpa only [one_mul] using hC3 k ω) (fun _ _ _ _ ↦ rfl) k

private lemma condExp_indicator_le_of_ae_imp {n b : ℕ} (hn : 2 ≤ n)
    {μ : Measure ℝ} {ζ S γ : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ)
    {A : Set AllocTraj} (hA : MeasurableSet[allocFiltration (k * b)] A) {rhs : AllocTraj → ℝ}
    (himp : ∀ᵐ ω ∂allocMeasure μ, ω ∈ A → (allocMeasure μ)[fun ω' ↦
      gammaPotential γ (batchSortedLoad (by omega) b policy (k + 1) ω') |
      allocFiltration (k * b)] ω ≤ rhs ω) :
    (allocMeasure μ)[A.indicator (fun ω ↦ gammaPotential γ
        (batchSortedLoad (by omega) b policy (k + 1) ω)) | allocFiltration (k * b)]
      ≤ᵐ[allocMeasure μ] A.indicator rhs := by
  have : IsProbabilityMeasure μ := hμ.1.1
  have hInt := integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist (by omega) hμ hpol
    hγ0 hγ_lt (k + 1)
  filter_upwards [condExp_indicator hInt hA, himp] with ω hce hω
  rw [hce]; by_cases hmem : ω ∈ A
  · simp only [Set.indicator_of_mem hmem]; exact hω hmem
  · simp only [Set.indicator_of_notMem hmem, le_rfl]

/-- Scaled indicator form of `condExp_gamma2_le_of_ge_explicit_scaled` using
`MeasureTheory.condExp_indicator`. -/
theorem condExp_indicator_gamma2_le_of_ge_explicit_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S)))
    {policy p_base : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hp_base : ∀ k ω, IsProbVec (p_base k ω))
    (hC1 : ∀ k ω, SatisfiesC1 (p_base k ω) δ
      (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
      (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
        batchSortedLoad (by omega) b policy k ω j → f i = f j) →
      (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) (k : ℕ) :
    let A : Set AllocTraj := {ω | strongGapDriftConst δ * (n : ℝ) ≤
      gammaPotential (rε * gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω)}
    (allocMeasure μ)[A.indicator (fun ω ↦ gammaPotential (rε * gamma2Param δ S n b)
        (batchSortedLoad (by omega) b policy (k + 1) ω)) | allocFiltration (k * b)]
      ≤ᵐ[allocMeasure μ] A.indicator (fun ω ↦ gammaPotential (rε * gamma2Param δ S n b)
        (batchSortedLoad (by omega) b policy k ω) * (1 - 1 / Real.log (n : ℝ))) := by
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (1 / ζ)).trans hμ.2.1)
  have hlog_pos := log_pos_of_two_le hn
  have hγ2_pos := gamma2Param_pos hδ0 hS0 hn (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb))
  exact condExp_indicator_le_of_ae_imp hn hμ (mul_pos hrε0 hγ2_pos)
    ((mul_le_of_le_one_left hγ2_pos.le hrε1).trans_lt
      (gamma2Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn hb)) hpol k
    (((measurable_gammaPotential _).comp (measurable_batchSortedLoad (by omega) b hpol.1 k))
      measurableSet_Ici)
    (condExp_gamma2_le_of_ge_explicit_scaled hn hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 hlog
      hpol hp_base hC1 hC3 hlin k)

/-- Indicator form of `condExp_gamma2_le_of_ge_explicit` using `MeasureTheory.condExp_indicator`. -/
theorem condExp_indicator_gamma2_le_of_ge_explicit {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ δ ^ 2 / (16 * 8 * 30 * 40 * S))
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC1 : ∀ k ω, SatisfiesC1 (policy k ω) δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω,
      SatisfiesC3 (policy k ω) (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) (k : ℕ) :
    let A : Set AllocTraj := {ω | strongGapDriftConst δ * (n : ℝ) ≤
      gammaPotential (gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω)}
    (allocMeasure μ)[A.indicator (fun ω ↦ gammaPotential (gamma2Param δ S n b)
        (batchSortedLoad (by omega) b policy (k + 1) ω)) | allocFiltration (k * b)]
      ≤ᵐ[allocMeasure μ] A.indicator (fun ω ↦ gammaPotential (gamma2Param δ S n b)
        (batchSortedLoad (by omega) b policy k ω) * (1 - 1 / Real.log (n : ℝ))) := by
  simpa only [one_mul] using condExp_indicator_gamma2_le_of_ge_explicit_scaled hn hb hμ hδ0 hδ1
    zero_lt_one le_rfl zero_lt_one le_rfl (by simpa only [one_pow, one_mul] using hlog) hpol hpol.2
    (fun k ω ↦ by simpa only [one_mul] using hC1 k ω)
    (fun k ω ↦ by simpa only [one_mul] using hC3 k ω) (fun _ _ _ _ ↦ rfl) k

/-- Scaled indicator form of `condExp_gamma2_le_of_le_explicit_scaled` using
`MeasureTheory.condExp_indicator`. -/
theorem condExp_indicator_gamma2_le_of_le_explicit_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S)))
    {policy p_base : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hp_base : ∀ k ω, IsProbVec (p_base k ω))
    (hC1 : ∀ k ω, SatisfiesC1 (p_base k ω) δ
      (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
      (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
        batchSortedLoad (by omega) b policy k ω j → f i = f j) →
      (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) (k : ℕ) :
    let B : Set AllocTraj := {ω | gammaPotential (rε * gamma2Param δ S n b)
      (batchSortedLoad (by omega) b policy k ω) ≤ strongGapDriftConst δ * (n : ℝ)}
    (allocMeasure μ)[B.indicator (fun ω ↦ gammaPotential (rε * gamma2Param δ S n b)
        (batchSortedLoad (by omega) b policy (k + 1) ω)) | allocFiltration (k * b)]
      ≤ᵐ[allocMeasure μ]
      B.indicator (fun _ ↦ strongGapDriftConst δ * (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (1 / ζ)).trans hμ.2.1)
  have hlog_pos := log_pos_of_two_le hn
  have hγ2_pos := gamma2Param_pos hδ0 hS0 hn (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb))
  exact condExp_indicator_le_of_ae_imp hn hμ (mul_pos hrε0 hγ2_pos)
    ((mul_le_of_le_one_left hγ2_pos.le hrε1).trans_lt
      (gamma2Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn hb)) hpol k
    (((measurable_gammaPotential _).comp (measurable_batchSortedLoad (by omega) b hpol.1 k))
      measurableSet_Iic)
    (condExp_gamma2_le_of_le_explicit_scaled hn hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 hlog
      hpol hp_base hC1 hC3 hlin k)

/-- Indicator form of `condExp_gamma2_le_of_le_explicit` using `MeasureTheory.condExp_indicator`. -/
theorem condExp_indicator_gamma2_le_of_le_explicit {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ δ ^ 2 / (16 * 8 * 30 * 40 * S))
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC1 : ∀ k ω, SatisfiesC1 (policy k ω) δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω,
      SatisfiesC3 (policy k ω) (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) (k : ℕ) :
    let B : Set AllocTraj := {ω | gammaPotential (gamma2Param δ S n b)
      (batchSortedLoad (by omega) b policy k ω) ≤ strongGapDriftConst δ * (n : ℝ)}
    (allocMeasure μ)[B.indicator (fun ω ↦ gammaPotential (gamma2Param δ S n b)
        (batchSortedLoad (by omega) b policy (k + 1) ω)) | allocFiltration (k * b)]
      ≤ᵐ[allocMeasure μ]
      B.indicator (fun _ ↦ strongGapDriftConst δ * (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  simpa only [one_mul] using condExp_indicator_gamma2_le_of_le_explicit_scaled hn hb hμ hδ0 hδ1
    zero_lt_one le_rfl zero_lt_one le_rfl (by simpa only [one_pow, one_mul] using hlog) hpol hpol.2
    (fun k ω ↦ by simpa only [one_mul] using hC1 k ω)
    (fun k ω ↦ by simpa only [one_mul] using hC3 k ω) (fun _ _ _ _ ↦ rfl) k

/-- **Lemma 4.6 (`\label{lem:large_gamma_exponential_drop}`, lines 774–833)**: for sufficiently
large `n ≥ N₀(δ, S) + 1`, parts (i)–(iv) hold for every `IsFiniteMgfDist μ ζ S` weight distribution
and every adaptive batch policy satisfying Conditions `C₁(δ, ε)` and `C₃(1 + ε)`. -/
theorem lem_large_gamma_exponential_drop {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {μ : Measure ℝ} {ζ : ℝ} (hn : N₀ + 1 ≤ n),
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → IsFiniteMgfDist μ ζ S →
      ∀ {policy : ℕ → AllocTraj → Fin n → ℝ}, IsAdaptiveBatchPolicy b policy →
      (∀ k ω, SatisfiesC1 (policy k ω) δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
      (∀ k ω,
        SatisfiesC3 (policy k ω) (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
      ∀ k : ℕ,
      ((∫ ω, gammaPotential (gamma1Param δ S n b) (batchSortedLoad (by omega) b policy k ω)
          ∂allocMeasure μ) ≤ (strongGapDriftConst δ / 2) * (n : ℝ)) ∧
      ((∫ ω, gammaPotential (gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω)
          ∂allocMeasure μ) ≤ (strongGapDriftConst δ / 2) * (n : ℝ)) ∧
      ((allocMeasure μ)[{ω | strongGapDriftConst δ * (n : ℝ) ≤ gammaPotential
            (gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω)}.indicator
          (fun ω ↦ gammaPotential (gamma2Param δ S n b)
            (batchSortedLoad (by omega) b policy (k + 1) ω)) | allocFiltration (k * b)]
        ≤ᵐ[allocMeasure μ]
        {ω | strongGapDriftConst δ * (n : ℝ) ≤ gammaPotential (gamma2Param δ S n b)
            (batchSortedLoad (by omega) b policy k ω)}.indicator
          (fun ω ↦ gammaPotential (gamma2Param δ S n b)
            (batchSortedLoad (by omega) b policy k ω) * (1 - 1 / Real.log (n : ℝ)))) ∧
      ((allocMeasure μ)[{ω | gammaPotential (gamma2Param δ S n b)
            (batchSortedLoad (by omega) b policy k ω) ≤ strongGapDriftConst δ * (n : ℝ)}.indicator
          (fun ω ↦ gammaPotential (gamma2Param δ S n b)
            (batchSortedLoad (by omega) b policy (k + 1) ω)) | allocFiltration (k * b)]
        ≤ᵐ[allocMeasure μ]
        {ω | gammaPotential (gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) ≤
            strongGapDriftConst δ * (n : ℝ)}.indicator
          (fun _ ↦ strongGapDriftConst δ * (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2)) := by
  refine ⟨max 2 ⌈Real.exp ((16 * 8 * 30 * 40 * max 1 S) / δ ^ 2)⌉₊,
    fun {n b μ ζ} hn hb hμ policy hpol hC1 hC3 k ↦ ?_⟩
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 _) (le_trans (Nat.le_succ _) hn)
  have hn' : max 2 ⌈Real.exp ((16 * 8 * 30 * 40 * S) / δ ^ 2)⌉₊ + 1 ≤ n := by
    rwa [max_eq_right hS1] at hn
  have hlog_ge : (16 * 8 * 30 * 40 * S) / δ ^ 2 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (le_max_right 2 _) (le_trans (Nat.le_succ _) hn')))
  have hlog : 1 / Real.log (n : ℝ) ≤ δ ^ 2 / (16 * 8 * 30 * 40 * S) := by
    rw [one_div, ← inv_inv (δ ^ 2 / (16 * 8 * 30 * 40 * S)), inv_div]
    exact inv_anti₀ (by positivity) hlog_ge
  exact ⟨gamma1_expectation_le hn2 hb hμ hδ0 hδ1 hpol hC1 hC3 k,
    gamma2_expectation_le hn2 hb hμ hδ0 hδ1 hpol hC1 hC3 k,
    condExp_indicator_gamma2_le_of_ge_explicit hn2 hb hμ hδ0 hδ1 hlog hpol hC1 hC3 k,
    condExp_indicator_gamma2_le_of_le_explicit hn2 hb hμ hδ0 hδ1 hlog hpol hC1 hC3 k⟩

/-! ### 4. Partial-Batch Growth and Boundedness Whp (`lem_gamma_continuous`) -/

private lemma batch_partial_exp_factor_le_two {n b r : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) (hr : r ≤ b) {δ S s : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 1 ≤ S)
    (hs : |s| ≤ Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) / (n : ℝ)) :
    (1 + s * gamma1Param δ S n b + (2 * (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) /
      (n : ℝ)) * S * gamma1Param δ S n b ^ 2) ^ r ≤ 2 := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS; have hlog_pos := log_pos_of_two_le hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb
  have hb0 : 0 < b := Nat.cast_pos.mp hb_pos
  set ε : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
  set γ₁ : ℝ := gamma1Param δ S n b
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hγ1_pos := gamma1Param_pos hδ0 hS0 hn hb0
  have hε_lt : ε < 3 / 4 := by
    have : ε ^ 2 ≤ 1 / 2 := by
      rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_div_iff₀ hb_pos (by norm_num)]
      linarith
    nlinarith [show (0 : ℝ) < ε + 3 / 4 by linarith]
  rcases gamma1_mul_log_eq (δ := δ) hS0 hn hb_pos with ⟨_, _, hεγbn, hγ_div_ε⟩
  have h2CSγ : 2 * (1 + ε) * S * γ₁ ≤ ε := (div_le_one hε_pos).mp <| by
    have := half_lt_log_of_two_le hn
    calc 2 * (1 + ε) * S * γ₁ / ε = (1 + ε) * δ / (20 * Real.log (n : ℝ)) := by
          rw [show 2 * (1 + ε) * S * γ₁ / ε = 2 * (1 + ε) * S * (γ₁ / ε) by ring, hγ_div_ε]
          field_simp [hS0.ne']; ring
      _ ≤ (7 / 4 : ℝ) * 1 / (20 * (1 / 2 : ℝ)) := by gcongr; linarith
      _ ≤ 1 := by norm_num
  have hquad_le : (2 * (1 + ε) / (n : ℝ)) * S * γ₁ ^ 2 ≤ ε * γ₁ / (n : ℝ) := by
    rw [show (2 * (1 + ε) / (n : ℝ)) * S * γ₁ ^ 2 = (2 * (1 + ε) * S * γ₁) * (γ₁ / (n : ℝ)) by
      ring]
    exact (mul_le_mul_of_nonneg_right h2CSγ (by positivity)).trans_eq (by ring)
  have hsγ_le : |s * γ₁| ≤ ε * γ₁ / (n : ℝ) := by
    rw [abs_mul, abs_of_pos hγ1_pos]; exact (mul_le_mul_of_nonneg_right hs hγ1_pos.le).trans_eq
      (by ring)
  have hδS : δ / (40 * S) ≤ 1 / 40 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
  have hbase_nn : 0 ≤ 1 + s * γ₁ + (2 * (1 + ε) / (n : ℝ)) * S * γ₁ ^ 2 := by
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
    have : ε * γ₁ * (1 / (n : ℝ)) ≤ ε * γ₁ * ((b : ℝ) / (n : ℝ)) := by gcongr
    linarith [(abs_le.mp hsγ_le).1, show 0 ≤ (2 * (1 + ε) / (n : ℝ)) * S * γ₁ ^ 2 by positivity,
      show ε * γ₁ / (n : ℝ) = ε * γ₁ * (1 / (n : ℝ)) by ring]
  have hexp_b : (r : ℝ) * (2 * (ε * γ₁ / (n : ℝ))) ≤ Real.log 2 := by
    have : (r : ℝ) * (2 * (ε * γ₁ / (n : ℝ))) ≤ (b : ℝ) * (2 * (ε * γ₁ / (n : ℝ))) := by gcongr
    linarith [half_lt_log_two, hεγbn, hδS,
      show (b : ℝ) * (2 * (ε * γ₁ / (n : ℝ))) = 2 * (ε * γ₁ * ((b : ℝ) / (n : ℝ))) by ring]
  calc _ ≤ (Real.exp (2 * (ε * γ₁ / (n : ℝ)))) ^ r := pow_le_pow_left₀ hbase_nn
        ((by linarith [(abs_le.mp hsγ_le).2, hquad_le] : _ ≤ 1 + 2 * (ε * γ₁ / (n : ℝ))).trans
          (by linarith [Real.add_one_le_exp (2 * (ε * γ₁ / (n : ℝ)))])) r
    _ ≤ 2 := by
        rw [← Real.exp_nat_mul]
        exact (Real.exp_le_exp.mpr hexp_b).trans_eq (Real.exp_log (by norm_num))

/-- Single-batch partial-step exponential moment bound for `Γ₁`: for all `n ≥ 2`,
`2 * n * log n ≤ b`, and `r ≤ b`, `E[Γ₁(batchRawUpdate y₀ ... r)] ≤ 2 * Γ₁(y₀)`. -/
theorem batchMeasure_exp_gamma1_partial_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1) (y₀ : Fin n → ℝ)
    {p₀ : Fin n → ℝ} (hp₀ : IsProbVec p₀)
    (hC3 : SatisfiesC3 p₀ (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    {r : ℕ} (hr : r ≤ b) :
    Integrable (fun z : Fin b → BatchStepSpace ↦
      gammaPotential (gamma1Param δ S n b) (batchRawUpdate y₀
        (fun l : Fin b ↦ sampleBin (by omega) p₀ (z l).1) (fun l : Fin b ↦ (z l).2) r))
      (batchMeasure b μ) ∧
    (∫ z : Fin b → BatchStepSpace, gammaPotential (gamma1Param δ S n b) (batchRawUpdate y₀
        (fun l : Fin b ↦ sampleBin (by omega) p₀ (z l).1) (fun l : Fin b ↦ (z l).2) r)
      ∂batchMeasure b μ) ≤ 2 * gammaPotential (gamma1Param δ S n b) y₀ := by
  have : IsProbabilityMeasure μ := hμ.1.1; have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS0 : 0 < S := zero_lt_one.trans_le hS1; have hlog_pos := log_pos_of_two_le hn
  have hb0 : 0 < b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb)
  set γ₁ : ℝ := gamma1Param δ S n b; have hγ₁_pos := gamma1Param_pos hδ0 hS0 hn hb0
  have hγ₁_lt := gamma1Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn hb
  let U : (Fin b → BatchStepSpace) → Fin n → ℝ := fun z ↦
    batchRawUpdate y₀ (fun l ↦ sampleBin (by omega) p₀ (z l).1) (fun l ↦ (z l).2) r
  have hint_s : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ i : Fin n,
      Integrable (fun z ↦ Real.exp (s * γ₁ * U z i)) (batchMeasure b μ) := fun s hs i ↦
    let ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := isFiniteMgfDist_signed_mgf (n := n) (by omega) hμ hγ₁_pos hγ₁_lt hs
    (integral_batch_exp_bin_update (by omega) y₀ hp₀ hr (s * γ₁) i h1 h2).1
  have hint_phi : ∀ i, Integrable (fun z ↦ Real.exp (γ₁ * U z i)) (batchMeasure b μ) :=
    fun i ↦ by simpa only [one_mul] using hint_s 1 (Or.inl rfl) i
  have hint_psi : ∀ i, Integrable (fun z ↦ Real.exp (-γ₁ * U z i)) (batchMeasure b μ) :=
    fun i ↦ by simpa only [neg_mul, one_mul] using hint_s (-1) (Or.inr rfl) i
  have hPhi_int : Integrable (fun z ↦ phiPotential γ₁ (U z)) (batchMeasure b μ) := by
    simp only [phiPotential_apply]; exact integrable_finsetSum _ fun i _ ↦ hint_phi i
  have hPsi_int : Integrable (fun z ↦ psiPotential γ₁ (U z)) (batchMeasure b μ) := by
    simp only [psiPotential_apply]; exact integrable_finsetSum _ fun i _ ↦ hint_psi i
  refine ⟨by simp only [gammaPotential_eq_add]; exact hPhi_int.add hPsi_int, ?_⟩
  have hc3 : ∀ i, |p₀ i - 1 / (n : ℝ)| ≤
      Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) / (n : ℝ) := fun i ↦ by
    simpa only [add_sub_cancel_left] using hC3.2 i
  have hphi_le : (∫ z, phiPotential γ₁ (U z) ∂batchMeasure b μ) ≤ 2 * phiPotential γ₁ y₀ := by
    simp only [phiPotential_apply]; rw [integral_finsetSum _ fun i _ ↦ hint_phi i, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (batchMeasure_exp_phiBin_le (by omega) hμ hp₀ hC3.satisfiesC2 hr hγ₁_pos hγ₁_lt y₀ i).trans
        ((mul_le_mul_of_nonneg_left (batch_partial_exp_factor_le_two hn hb hr hδ0 hδ1 hS1 (hc3 i))
          (Real.exp_pos _).le).trans_eq (by ring))
  have hpsi_le : (∫ z, psiPotential γ₁ (U z) ∂batchMeasure b μ) ≤ 2 * psiPotential γ₁ y₀ := by
    simp only [psiPotential_apply]; rw [integral_finsetSum _ fun i _ ↦ hint_psi i, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (batchMeasure_exp_psiBin_le (by omega) hμ hp₀ hC3.satisfiesC2 hr hγ₁_pos hγ₁_lt y₀ i).trans
        ((mul_le_mul_of_nonneg_left (batch_partial_exp_factor_le_two hn hb hr hδ0 hδ1 hS1
          (by rw [abs_sub_comm]; exact hc3 i)) (Real.exp_pos _).le).trans_eq (by ring))
  simp only [gammaPotential_eq_add]; rw [integral_add hPhi_int hPsi_int]; linarith

/-- Single-batch conditional Markov bound on `Γ₁`: if `Γ₁(y₀) ≤ c̃ * n^{12}`, `n ≥ 2`,
`2 * n * log n ≤ b ≤ n^3`, then
`(batchMeasure b μ).real {z | ∃ r ≤ b, c̃ * n^{26} < Γ₁(...)} ≤ 2 * n^{-11}`. -/
theorem batchMeasure_real_exists_gamma1_gt_le {n b : ℕ} (hn : 2 ≤ n) (hb_hi : b ≤ n ^ 3)
    (hb_lo : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1) {y₀ : Fin n → ℝ}
    (hy₀ : gammaPotential (gamma1Param δ S n b) y₀ ≤ strongGapDriftConst δ * (n : ℝ) ^ 12)
    {p₀ : Fin n → ℝ} (hp₀ : IsProbVec p₀)
    (hC3 : SatisfiesC3 p₀ (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) :
    (batchMeasure b μ).real {z : Fin b → BatchStepSpace |
        ∃ r ≤ b, strongGapDriftConst δ * (n : ℝ) ^ 26 < gammaPotential (gamma1Param δ S n b)
          (batchRawUpdate y₀ (fun l : Fin b ↦ sampleBin (by omega) p₀ (z l).1)
            (fun l : Fin b ↦ (z l).2) r)} ≤ 2 * (n : ℝ) ^ (-11 : ℝ) := by
  have : IsProbabilityMeasure μ := hμ.1.1; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_pos := strongGapDriftConst_pos hδ0 hδ1
  set T : ℝ := strongGapDriftConst δ * (n : ℝ) ^ 26; have hT_pos : 0 < T := by positivity
  let ev : ℕ → Set (Fin b → BatchStepSpace) := fun r ↦ {z | T ≤ gammaPotential
    (gamma1Param δ S n b) (batchRawUpdate y₀ (fun l ↦ sampleBin (by omega) p₀ (z l).1)
      (fun l ↦ (z l).2) r)}
  have hcov : {z : Fin b → BatchStepSpace | ∃ r ≤ b, T < gammaPotential (gamma1Param δ S n b)
        (batchRawUpdate y₀ (fun l : Fin b ↦ sampleBin (by omega) p₀ (z l).1)
          (fun l ↦ (z l).2) r)} ⊆ ⋃ r ∈ Finset.Icc 1 b, ev r := by
    rintro z ⟨r, hr, hgt⟩; rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rw [batchRawUpdate_zero] at hgt
      have h12 : (n : ℝ) ^ (12 : ℕ) ≤ (n : ℝ) ^ (26 : ℕ) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      exact absurd hgt (hy₀.trans (mul_le_mul_of_nonneg_left h12 hc_pos.le)).not_gt
    · exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hr_pos, hr⟩) hgt.le
  have hterm : ∀ r ∈ Finset.Icc 1 b, (batchMeasure b μ).real (ev r) ≤ 2 * (n : ℝ) ^ (-14 : ℝ) :=
    fun r hr ↦ by
      rcases batchMeasure_exp_gamma1_partial_le hn hb_lo hμ hδ0 hδ1 y₀ hp₀ hC3
        (Finset.mem_Icc.mp hr).2 with ⟨hInt, hExp⟩
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ gammaPotential_nonneg _ _) hInt T
      have hid : T * (2 * (n : ℝ) ^ (-14 : ℝ)) = 2 * (strongGapDriftConst δ * (n : ℝ) ^ 12) := by
        rw [rpow_neg_eq hn_pos.le 14 14]; dsimp only [T]; field_simp [hn_pos.ne']
      exact le_of_mul_le_mul_left (by linarith) hT_pos
  calc _ ≤ (batchMeasure b μ).real (⋃ r ∈ Finset.Icc 1 b, ev r) :=
        measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ r ∈ Finset.Icc 1 b, (batchMeasure b μ).real (ev r) :=
        measureReal_biUnion_finset_le_sum (batchMeasure b μ) (Finset.Icc 1 b) ev
    _ ≤ ∑ _r ∈ Finset.Icc 1 b, 2 * (n : ℝ) ^ (-14 : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (n : ℝ) ^ (3 : ℕ) * (2 * (n : ℝ) ^ (-14 : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_one_sub_one]; gcongr
        exact_mod_cast hb_hi
    _ = 2 * (n : ℝ) ^ (-11 : ℝ) := by
        rw [rpow_neg_eq hn_pos.le 14 14, rpow_neg_eq hn_pos.le 11 11]; field_simp [hn_pos.ne']

/-- Single-step Markov bound on `Γ₁` at any step `s : ℕ` for all `n ≥ 2` and `2 * n * log n ≤ b`. -/
theorem stepSortedLoad_gamma1_gt_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC1 : ∀ k ω, SatisfiesC1 (policy k ω) δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω,
      SatisfiesC3 (policy k ω) (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) (s : ℕ) :
    (allocMeasure μ).real {ω : AllocTraj | strongGapDriftConst δ * (n : ℝ) ^ 26 <
        gammaPotential (gamma1Param δ S n b) (stepSortedLoad (by omega) b policy s ω)} ≤
      (n : ℝ) ^ (-25 : ℝ) := by
  have : IsProbabilityMeasure μ := hμ.1.1; have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS0 : 0 < S := zero_lt_one.trans_le hS1; have hlog_pos := log_pos_of_two_le hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb)
  set γ₁ : ℝ := gamma1Param δ S n b; have hγ₁_pos := gamma1Param_pos hδ0 hS0 hn hb_pos
  have hγ₁_lt := gamma1Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn hb
  let k := s / b; let r := s % b
  have hr : r ≤ b := (Nat.mod_lt s hb_pos).le; have hs_eq : k * b + r = s := Nat.div_add_mod' s b
  let Ls := stepSortedLoad (by omega) b policy s; let Bk := batchSortedLoad (by omega) b policy k
  have hInt_s := integrable_gammaPotential_stepSortedLoad_of_isFiniteMgfDist
    (by omega) hμ hpol hγ₁_pos hγ₁_lt s
  have hInt_k := integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist
    (by omega) hμ hpol hγ₁_pos hγ₁_lt k
  have hm_s := (measurable_stepSortedLoad (by omega : 0 < n) b hpol.1 s).mono
    (allocFiltration.le s) le_rfl
  have hm_k := (measurable_batchSortedLoad (by omega : 0 < n) b hpol.1 k).mono
    (allocFiltration.le _) le_rfl
  have hInt_phi_s := integrable_phiPotential_of_integrable_gammaPotential hm_s hInt_s
  have hInt_psi_s := integrable_psiPotential_of_integrable_gammaPotential hm_s hInt_s
  have hInt_phi_k := integrable_phiPotential_of_integrable_gammaPotential hm_k hInt_k
  have hInt_psi_k := integrable_psiPotential_of_integrable_gammaPotential hm_k hInt_k
  have hc3 : ∀ ω i, |policy k ω i - 1 / (n : ℝ)| ≤
      Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) / (n : ℝ) := fun ω i ↦ by
    simpa only [add_sub_cancel_left] using (hC3 k ω).2 i
  have hphi_exp : (∫ ω, phiPotential γ₁ (Ls ω) ∂allocMeasure μ) ≤
      2 * ∫ ω, phiPotential γ₁ (Bk ω) ∂allocMeasure μ := by
    have hint : (∫ ω, (allocMeasure μ)[fun ω' ↦ phiPotential γ₁ (Ls ω') |
        allocFiltration (k * b)] ω ∂allocMeasure μ) ≤
        ∫ ω, 2 * phiPotential γ₁ (Bk ω) ∂allocMeasure μ := by
      refine integral_mono_ae integrable_condExp (hInt_phi_k.const_mul 2) ?_
      dsimp only [Ls]; rw [← hs_eq]
      refine (condExp_partialBatch_phiPotential_le (by omega) hμ hpol k
        (fun ω ↦ (hC3 k ω).satisfiesC2) hr hγ₁_pos hγ₁_lt).mono fun ω hω ↦ hω.trans ?_
      dsimp only [Bk]; rw [phiPotential_eq_sum_phiBin, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left
        (batch_partial_exp_factor_le_two hn hb hr hδ0 hδ1 hS1 (hc3 ω i))
        (phiBin_nonneg _ _ _)).trans_eq (mul_comm _ 2)
    rwa [integral_condExp (allocFiltration.le (k * b)), integral_const_mul] at hint
  have hpsi_exp : (∫ ω, psiPotential γ₁ (Ls ω) ∂allocMeasure μ) ≤
      2 * ∫ ω, psiPotential γ₁ (Bk ω) ∂allocMeasure μ := by
    have hint : (∫ ω, (allocMeasure μ)[fun ω' ↦ psiPotential γ₁ (Ls ω') |
        allocFiltration (k * b)] ω ∂allocMeasure μ) ≤
        ∫ ω, 2 * psiPotential γ₁ (Bk ω) ∂allocMeasure μ := by
      refine integral_mono_ae integrable_condExp (hInt_psi_k.const_mul 2) ?_
      dsimp only [Ls]; rw [← hs_eq]
      refine (condExp_partialBatch_psiPotential_le (by omega) hμ hpol k
        (fun ω ↦ (hC3 k ω).satisfiesC2) hr hγ₁_pos hγ₁_lt).mono fun ω hω ↦ hω.trans ?_
      dsimp only [Bk]; rw [psiPotential_eq_sum_psiBin, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left
        (batch_partial_exp_factor_le_two hn hb hr hδ0 hδ1 hS1
          (by rw [abs_sub_comm]; exact hc3 ω i)) (psiBin_nonneg _ _ _)).trans_eq (mul_comm _ 2)
    rwa [integral_condExp (allocFiltration.le (k * b)), integral_const_mul] at hint
  have hgam_exp : (∫ ω, gammaPotential γ₁ (Ls ω) ∂allocMeasure μ) ≤
      strongGapDriftConst δ * (n : ℝ) := by
    have hexp_k := gamma1_expectation_le hn hb hμ hδ0 hδ1 hpol hC1 hC3 k
    simp only [gammaPotential_eq_add] at hexp_k ⊢
    rw [integral_add hInt_phi_s hInt_psi_s]; rw [integral_add hInt_phi_k hInt_psi_k] at hexp_k
    linarith
  set T : ℝ := strongGapDriftConst δ * (n : ℝ) ^ 26
  have hT_pos : 0 < T := mul_pos (strongGapDriftConst_pos hδ0 hδ1) (pow_pos hn_pos 26)
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ gammaPotential_nonneg _ _) hInt_s T
  have hT_eq : T * (n : ℝ) ^ (-25 : ℝ) = strongGapDriftConst δ * (n : ℝ) := by
    rw [rpow_neg_eq hn_pos.le 25 25]; dsimp only [T]; field_simp [hn_pos.ne']
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le) (measure_ne_top _ _)).trans
    (le_of_mul_le_mul_left (hmk.trans (hgam_exp.trans_eq hT_eq.symm)) hT_pos)

/-- **Lemma 4.5 (`\label{lem:gamma_continuous}`, lines 840–889)**: there is a purely numeric
threshold `N₀ : ℕ` such that for `n ≥ N₀ + 1`, `2 * n * log n ≤ b ≤ n^3`, any
`Finite-MGF(ζ, S)` weight distribution, and any adaptive policy satisfying `C₁(δ, ε)` and
`C₃(1 + ε)`, `P[⋂_{s ∈ [k₀ * b, t₁]} {Γ₁^s ≤ c̃ * n^{26}}] ≥ 1 - n^{-10}` whenever
`t₁ ≤ k₀ * b + 2 * b * (⌊log^3 n⌋₊ + 1)`. -/
theorem lem_gamma_continuous :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {μ : Measure ℝ} {ζ S δ : ℝ} (hn : N₀ + 1 ≤ n),
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
      IsFiniteMgfDist μ ζ S → 0 < δ → δ < 1 →
      ∀ {policy : ℕ → AllocTraj → Fin n → ℝ}, IsAdaptiveBatchPolicy b policy →
      (∀ k ω, SatisfiesC1 (policy k ω) δ (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
      (∀ k ω,
        SatisfiesC3 (policy k ω) (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
      ∀ k₀ t₁ : ℕ, t₁ ≤ k₀ * b + 2 * b * (⌊(Real.log (n : ℝ)) ^ 3⌋₊ + 1) →
      1 - (n : ℝ) ^ (-10 : ℝ) ≤
        (allocMeasure μ).real (⋂ s ∈ Finset.Icc (k₀ * b) t₁,
          {ω : AllocTraj | gammaPotential (gamma1Param δ S n b)
            (stepSortedLoad (by omega) b policy s ω) ≤ strongGapDriftConst δ * (n : ℝ) ^ 26}) := by
  rcases exists_nat_const_mul_log_cube_add_le (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 3) with ⟨N₀, _, hN₀_bound⟩
  refine ⟨N₀, fun {n b μ ζ S δ} hn hb_lo hb_hi hμ hδ0 hδ1 policy hpol hC1 hC3 k₀ t₁ ht₁ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.1.1; have hn2 : 2 ≤ n := by omega
  have hlog_nn := (log_pos_of_two_le hn2).le
  refine biInter_Icc_ge_one_sub_rpow_neg_ten hn2 25 (by norm_num) 2 3 1
    (fun s _ ↦ ((measurable_gammaPotential _).comp ((measurable_stepSortedLoad (by omega) b hpol.1
      s).mono (allocFiltration.le s) le_rfl)) measurableSet_Iic)
    (fun s _ ↦ by
      rw [one_mul, show {ω : AllocTraj | gammaPotential (gamma1Param δ S n b)
            (stepSortedLoad (by omega) b policy s ω) ≤ strongGapDriftConst δ * (n : ℝ) ^ 26}ᶜ =
          {ω | strongGapDriftConst δ * (n : ℝ) ^ 26 < gammaPotential (gamma1Param δ S n b)
            (stepSortedLoad (by omega) b policy s ω)} by ext ω; simp]
      exact stepSortedLoad_gamma1_gt_le hn2 hb_lo hμ hδ0 hδ1 hpol hC1 hC3 s) ?_ (hN₀_bound n hn)
  have hb_mul : 2 * b * (⌊(Real.log (n : ℝ)) ^ 3⌋₊ + 1) ≤
      2 * n ^ 3 * (⌊(Real.log (n : ℝ)) ^ 3⌋₊ + 1) := by gcongr
  have h1 : ((t₁ + 1 - k₀ * b : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 3 * ((Real.log (n : ℝ)) ^ 3 + 1) + 1 :=
    (Nat.cast_le.mpr (by omega :
      t₁ + 1 - k₀ * b ≤ 2 * n ^ 3 * (⌊(Real.log (n : ℝ)) ^ 3⌋₊ + 1) + 1)).trans
      (by push_cast; gcongr; exact Nat.floor_le (by positivity))
  linarith [one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n) (n := 3)]

end Papers.arxiv_2302_04399
