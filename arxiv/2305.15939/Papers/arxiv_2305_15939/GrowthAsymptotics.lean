module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ambre Chabert, "Weakly turbulent solution
   to Schr\"odinger equation on the two-dimensional torus with real potential decaying at
   infinity", arXiv:2305.15939 (v2), https://arxiv.org/abs/2305.15939 (DOI:
   https://doi.org/10.2140/apde.2025.18.2061). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15939.PotentialSobolev

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Quantitative Frequency Growth Asymptotics and Subpolynomial Potential Decay

This module formalizes the polynomial step bounds on the resonant frequency pair `(resM, resL)`,
exponentially weighted polynomial-power tail sums for `betaSeq`, quantitative factorial and
iterated-logarithm stage-index growth bounds, and the subpolynomial Sobolev decay rate of the
time-dependent potential `potentialSobolev` from Sections 5.3 and 5.4 of
`main.tex`.

## Main declarations

* Step bounds & weighted tail sums: `Papers.arxiv_2305_15939.normZ_resM_le_normZ_resL`,
  `Papers.arxiv_2305_15939.normZ_resM_succ_le_two_mul_normZ_resL`,
  `Papers.arxiv_2305_15939.normZ_resL_succ_le_sq`,
  `Papers.arxiv_2305_15939.exists_tsum_rpow_mul_betaSeq_mul_exp_le`.
* Quantitative stage-time & frequency growth bounds:
  `Papers.arxiv_2305_15939.exists_stageTime_le_exp_factorial`,
  `Papers.arxiv_2305_15939.eventually_factorial_log_le_rpow`,
  `Papers.arxiv_2305_15939.eventually_rpow_le_pred_factorial`,
  `Papers.arxiv_2305_15939.eventually_log_rpow_le_pred_factorial_stageIdx`,
  `Papers.arxiv_2305_15939.eventually_log_rpow_le_normZ_resM_stageIdx`,
  `Papers.arxiv_2305_15939.exists_normZ_resM_stageIdx_ge_log_rpow_atTop`,
  `Papers.arxiv_2305_15939.exists_normZ_resM_stageIdx_ge_log_rpow`,
  `Papers.arxiv_2305_15939.exists_normZ_resL_activePotIdx_ge_log_rpow_atTop`,
  `Papers.arxiv_2305_15939.exists_normZ_resL_activePotIdx_ge_log_rpow`.
* Quantitative subpolynomial potential decay & optimality:
  `Papers.arxiv_2305_15939.exists_norm_iteratedDeriv_potentialSobolev_le_subpoly`,
  `Papers.arxiv_2305_15939.tendsto_exp_subpoly_zero`,
  `Papers.arxiv_2305_15939.tendsto_rpow_mul_exp_subpoly_atTop`,
  `Papers.arxiv_2305_15939.tendsto_betaSeq_succ_rpow_div_betaSeq_zero`.

## Source correspondence

* `main.tex`:
  * Sec. 5.3 quantitative growth-rate asymptotics (ll. 986–1046).
  * Sec. 5.4 quantitative potential decay rate (`\label{decayV}`, ll. 1048–1075).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_15939

open Filter Set Topology
open scoped Nat

/-! ### 1. Polynomial Step Bounds on `(resM, resL)` and Weighted Exponential Tail Sum -/

private lemma normZ_resM_ge_ten (k : ℕ) : 10 ≤ normZ (resM k) := by
  rw [← normZ_resM_zero]; exact normZ_resM_strictMono.monotone (Nat.zero_le k)

private lemma normZ_resL_step_bounds (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * normZ (resM k) ≤ normZ (resL k) ∧
      normZ (resL k) ≤ ((15 * k + 2 : ℕ) : ℝ) * normZ (resM k) := by
  rw [resM_def, resL_def]
  rcases seqLOf_coeff_mem baseMode baseMode_ne_zero k with ⟨a, ha, hlk⟩
  rw [Finset.mem_Icc] at ha; rw [hlk, normZ_smul_nat, normZ_rot90]
  exact ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha.1) (normZ_nonneg _),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha.2) (normZ_nonneg _)⟩

private lemma normZ_resM_succ_sq (k : ℕ) :
    normZ (resM (k + 1)) ^ 2 = normZ (resM k) ^ 2 + normZ (resL k) ^ 2 := by
  rw [normZ_sq, normZ_sq, normZ_sq, resM_succ,
    normSqZ_add_of_dotZ_zero ((dotZ_resM_resL_eq_zero_iff k k).mpr rfl), Int.cast_add]

private lemma normZ_resL_le_normZ_resM_succ (k : ℕ) :
    normZ (resL k) ≤ normZ (resM (k + 1)) := by
  rw [← sq_le_sq₀ (normZ_nonneg _) (normZ_nonneg _), normZ_resM_succ_sq]
  linarith [sq_nonneg (normZ (resM k))]

private lemma mul_normZ_resL_le_succ (k : ℕ) :
    ((k + 3 : ℕ) : ℝ) * normZ (resL k) ≤ normZ (resL (k + 1)) :=
  (mul_le_mul_of_nonneg_left (normZ_resL_le_normZ_resM_succ k) (Nat.cast_nonneg _)).trans
    (normZ_resL_step_bounds (k + 1)).1

/-- At every step `k`, the mode norm `normZ (resM k)` is bounded above by the step-difference
norm `normZ (resL k)`. -/
theorem normZ_resM_le_normZ_resL (k : ℕ) : normZ (resM k) ≤ normZ (resL k) := by
  have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := mod_cast (by omega : 1 ≤ k + 2)
  linarith [(normZ_resL_step_bounds k).1, mul_le_mul_of_nonneg_right h1 (normZ_nonneg (resM k))]

/-- One-step upper bound `normZ (resM (k + 1)) ≤ 2 * normZ (resL k)` for every `k : ℕ`. -/
theorem normZ_resM_succ_le_two_mul_normZ_resL (k : ℕ) :
    normZ (resM (k + 1)) ≤ 2 * normZ (resL k) := by
  rw [← sq_le_sq₀ (normZ_nonneg _) (mul_nonneg zero_le_two (normZ_nonneg _)), normZ_resM_succ_sq]
  nlinarith [normZ_resM_le_normZ_resL k, normZ_nonneg (resM k), normZ_nonneg (resL k)]

/-- Quadratic step bound `normZ (resL (k + 1)) ≤ 30 * normZ (resL k) ^ 2` for every `k : ℕ`. -/
theorem normZ_resL_succ_le_sq (k : ℕ) :
    normZ (resL (k + 1)) ≤ 30 * normZ (resL k) ^ 2 := by
  have hk2_le : ((k + 2 : ℕ) : ℝ) ≤ normZ (resL k) := by
    nlinarith [normZ_resM_ge_ten k, (normZ_resL_step_bounds k).1,
      (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))]
  have hcoeff : ((15 * (k + 1) + 2 : ℕ) : ℝ) ≤ 15 * normZ (resL k) := by
    have hnat : ((15 * (k + 1) + 2 : ℕ) : ℝ) ≤ 15 * ((k + 2 : ℕ) : ℝ) :=
      mod_cast (by omega : 15 * (k + 1) + 2 ≤ 15 * (k + 2))
    linarith
  calc normZ (resL (k + 1))
      ≤ ((15 * (k + 1) + 2 : ℕ) : ℝ) * normZ (resM (k + 1)) :=
        (normZ_resL_step_bounds (k + 1)).2
    _ ≤ (15 * normZ (resL k)) * (2 * normZ (resL k)) :=
        mul_le_mul hcoeff (normZ_resM_succ_le_two_mul_normZ_resL k)
          (normZ_nonneg _) (mul_nonneg (by norm_num) (normZ_nonneg _))
    _ = 30 * normZ (resL k) ^ 2 := by ring

/-- For all `M, C : ℝ`, the polynomially and exponentially weighted sequence
`k ↦ (normZ (resL k)) ^ M * betaSeq k * Real.exp (C * k)` is summable, and its tail from `n` is
bounded by `K * (normZ (resL n)) ^ (max M 0) * betaSeq n * Real.exp (C * n)`. -/
theorem exists_tsum_rpow_mul_betaSeq_mul_exp_le (M C : ℝ) :
    Summable (fun k : ℕ ↦ (normZ (resL k)) ^ M * betaSeq k * Real.exp (C * k)) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
        (∑' m : ℕ, (normZ (resL (n + m))) ^ M * betaSeq (n + m) *
          Real.exp (C * ((n + m : ℕ) : ℝ))) ≤
          K * (normZ (resL n)) ^ (max M 0) * betaSeq n * Real.exp (C * n) := by
  let f : ℕ → ℝ := fun k ↦ (normZ (resL k)) ^ M * betaSeq k * Real.exp (C * k)
  have hL_ge20 : ∀ k, (20 : ℝ) ≤ normZ (resL k) := normZ_resL_ge_twenty
  have hL_pos : ∀ k, 0 < normZ (resL k) := fun k ↦ lt_of_lt_of_le (by norm_num) (hL_ge20 k)
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (hL_pos k) M) (betaSeq_pos k)) (Real.exp_pos _)).le
  rcases le_or_gt M 0 with hM | hM
  · obtain ⟨hsum0, K, hK_pos, hK⟩ := exists_tsum_betaSeq_mul_exp_le C
    have hf_le : ∀ k, f k ≤ betaSeq k * Real.exp (C * k) := fun k ↦ by
      have hrpow_le : (normZ (resL k)) ^ M ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [hL_ge20 k]) hM
      calc f k = (normZ (resL k)) ^ M * (betaSeq k * Real.exp (C * k)) := by simp only [f]; ring
        _ ≤ 1 * (betaSeq k * Real.exp (C * k)) :=
          mul_le_mul_of_nonneg_right hrpow_le (mul_nonneg (betaSeq_nonneg k) (Real.exp_pos _).le)
        _ = betaSeq k * Real.exp (C * k) := one_mul _
    have hsum : Summable f := Summable.of_nonneg_of_le hf_nn hf_le hsum0
    refine ⟨hsum, K, hK_pos, fun n ↦ ?_⟩
    rw [max_eq_right hM, Real.rpow_zero, mul_one]
    exact (Summable.tsum_le_tsum (fun m ↦ hf_le (n + m))
      (hsum.comp_injective (add_right_injective n))
      (hsum0.comp_injective (add_right_injective n))).trans (hK n)
  · rw [max_eq_left hM.le]
    let R : ℝ := max M (2 * (30 : ℝ) ^ M * Real.exp |C|)
    let N₀ : ℕ := Nat.ceil R
    have hstep_tail : ∀ k ≥ N₀, f (k + 1) ≤ (1 / 2 : ℝ) * f k := by
      intro k hk
      set L₀ := normZ (resL k)
      set L₁ := normZ (resL (k + 1))
      have hL₀_20 : (20 : ℝ) ≤ L₀ := hL_ge20 k
      have hL₀_pos : 0 < L₀ := hL_pos k
      have hR_le : R ≤ L₀ := by
        have h3 : (k : ℝ) ≤ L₀ :=
          le_trans (mod_cast Nat.self_le_factorial k) (normZ_resL_ge_factorial k)
        linarith [Nat.le_ceil R, show (N₀ : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]
      have hM_le : M ≤ L₀ := le_trans (le_max_left _ _) hR_le
      have hC_le : 2 * (30 : ℝ) ^ M * Real.exp |C| ≤ L₀ := le_trans (le_max_right _ _) hR_le
      have h3L : 3 * L₀ ≤ L₁ := by
        have h3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := mod_cast (by omega : 3 ≤ k + 3)
        linarith [mul_normZ_resL_le_succ k, mul_le_mul_of_nonneg_right h3 hL₀_pos.le]
      have hrpow_M : L₁ ^ M ≤ (30 : ℝ) ^ M * L₀ ^ (2 * M) := by
        calc L₁ ^ M ≤ (30 * L₀ ^ 2) ^ M :=
              Real.rpow_le_rpow (hL_pos (k + 1)).le (normZ_resL_succ_le_sq k) hM.le
          _ = (30 : ℝ) ^ M * (L₀ ^ 2) ^ M := Real.mul_rpow (by norm_num) (sq_nonneg L₀)
          _ = (30 : ℝ) ^ M * L₀ ^ (2 * M) := by
              rw [← Real.rpow_natCast L₀ 2, ← Real.rpow_mul hL₀_pos.le]; push_cast; rfl
      have hbeta_succ : betaSeq (k + 1) ≤ L₀ ^ (-3 * L₀) := by
        rw [betaSeq_def]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
          (Real.rpow_le_rpow_of_nonpos hL₀_pos (by linarith) (by linarith))
      have prod_le : L₁ ^ M * betaSeq (k + 1) ≤ (30 : ℝ) ^ M * L₀⁻¹ * (L₀ ^ M * betaSeq k) := by
        calc L₁ ^ M * betaSeq (k + 1)
            ≤ ((30 : ℝ) ^ M * L₀ ^ (2 * M)) * L₀ ^ (-3 * L₀) :=
              mul_le_mul hrpow_M hbeta_succ (betaSeq_nonneg _)
                (mul_nonneg (Real.rpow_nonneg (by norm_num) M) (Real.rpow_nonneg hL₀_pos.le _))
          _ = (30 : ℝ) ^ M * L₀ ^ (2 * M + -3 * L₀) := by rw [mul_assoc, ← Real.rpow_add hL₀_pos]
          _ ≤ (30 : ℝ) ^ M * L₀ ^ ((-1 : ℝ) + (M + -L₀)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
                (Real.rpow_nonneg (by norm_num) M)
          _ = (30 : ℝ) ^ M * L₀⁻¹ * (L₀ ^ M * betaSeq k) := by
              rw [Real.rpow_add hL₀_pos, Real.rpow_add hL₀_pos, Real.rpow_neg_one, ← betaSeq_def]
              ring
      have hratio : (30 : ℝ) ^ M * L₀⁻¹ * Real.exp C ≤ 1 / 2 := by
        have h1 : (30 : ℝ) ^ M * Real.exp C ≤ (30 : ℝ) ^ M * Real.exp |C| :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self C))
            (Real.rpow_nonneg (by norm_num) M)
        rw [show (30 : ℝ) ^ M * L₀⁻¹ * Real.exp C =
          ((30 : ℝ) ^ M * Real.exp C) / L₀ by ring, div_le_iff₀ hL₀_pos]
        linarith
      calc f (k + 1)
          = (L₁ ^ M * betaSeq (k + 1)) * (Real.exp C * Real.exp (C * k)) := by
              simp only [f, L₁]; push_cast; rw [mul_add, mul_one, Real.exp_add]; ring
        _ ≤ ((30 : ℝ) ^ M * L₀⁻¹ * (L₀ ^ M * betaSeq k)) * (Real.exp C * Real.exp (C * k)) :=
              mul_le_mul_of_nonneg_right prod_le (by positivity)
        _ = ((30 : ℝ) ^ M * L₀⁻¹ * Real.exp C) * f k := by simp only [f, L₀]; ring
        _ ≤ (1 / 2 : ℝ) * f k := mul_le_mul_of_nonneg_right hratio (hf_nn k)
    have hpow_tail : ∀ k ≥ N₀, ∀ m : ℕ, f (k + m) ≤ (1 / 2 : ℝ) ^ m * f k := by
      intro k hk m
      induction m with
      | zero => simp
      | succ m ih =>
          calc f (k + (m + 1)) = f ((k + m) + 1) := by rw [Nat.add_assoc]
            _ ≤ (1 / 2 : ℝ) * f (k + m) := hstep_tail (k + m) (Nat.le_add_right_of_le hk)
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * f k) := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = (1 / 2 : ℝ) ^ (m + 1) * f k := by rw [pow_succ']; ring
    have hsum_N₀ : Summable (fun m : ℕ ↦ f (N₀ + m)) :=
      Summable.of_nonneg_of_le (fun m ↦ hf_nn (N₀ + m)) (hpow_tail N₀ le_rfl)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
    have hsum : Summable f := (summable_nat_add_iff N₀).mp (by simpa [Nat.add_comm] using hsum_N₀)
    let S : ℝ := ∑' k : ℕ, f k
    let Bmin : ℝ := betaSeq N₀ * Real.exp (-|C| * N₀)
    have hBmin_pos : 0 < Bmin := mul_pos (betaSeq_pos N₀) (Real.exp_pos _)
    refine ⟨hsum, max 2 (S / Bmin), lt_max_of_lt_left zero_lt_two, fun n ↦ ?_⟩
    by_cases hn : N₀ ≤ n
    · have htsum_le : (∑' m : ℕ, f (n + m)) ≤ 2 * f n := by
        calc (∑' m : ℕ, f (n + m))
            ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m * f n :=
              Summable.tsum_le_tsum (hpow_tail n hn)
                (hsum.comp_injective (add_right_injective n))
                ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
          _ = 2 * f n := by
              rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      calc (∑' m : ℕ, f (n + m)) ≤ 2 * f n := htsum_le
        _ ≤ max 2 (S / Bmin) * f n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hf_nn n)
        _ = max 2 (S / Bmin) * (normZ (resL n)) ^ M * betaSeq n * Real.exp (C * n) := by
            simp only [f]; ring
    · have hn_le : n ≤ N₀ := le_of_not_ge hn
      have htail_le_S : (∑' m : ℕ, f (n + m)) ≤ S := by
        have hdecomp := hsum.sum_add_tsum_nat_add n
        have hfin_nn : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg fun i _ ↦ hf_nn i
        have hcomm : (∑' m : ℕ, f (n + m)) = ∑' m : ℕ, f (m + n) :=
          tsum_congr fun m ↦ congrArg f (Nat.add_comm n m)
        change (∑' m : ℕ, f (n + m)) ≤ ∑' k : ℕ, f k
        linarith
      have hBn : Bmin ≤ f n := by
        have he : Real.exp (-|C| * N₀) ≤ Real.exp (C * n) := by
          apply Real.exp_le_exp.mpr
          linarith [mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hn_le)
              (neg_nonpos.mpr (abs_nonneg C)),
            mul_le_mul_of_nonneg_right (neg_abs_le C) (Nat.cast_nonneg n)]
        have hr1 : (1 : ℝ) ≤ (normZ (resL n)) ^ M := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [hL_ge20 n]) hM.le
        calc Bmin ≤ betaSeq n * Real.exp (C * n) :=
              mul_le_mul (betaSeq_strictAnti.antitone hn_le) he
                (Real.exp_pos _).le (betaSeq_nonneg n)
          _ = 1 * (betaSeq n * Real.exp (C * n)) := (one_mul _).symm
          _ ≤ (normZ (resL n)) ^ M * (betaSeq n * Real.exp (C * n)) :=
              mul_le_mul_of_nonneg_right hr1 (mul_nonneg (betaSeq_nonneg n) (Real.exp_pos _).le)
          _ = f n := by simp only [f]; ring
      calc (∑' m : ℕ, f (n + m)) ≤ S := htail_le_S
        _ = (S / Bmin) * Bmin := by rw [div_mul_cancel₀ _ hBmin_pos.ne']
        _ ≤ max 2 (S / Bmin) * f n :=
            mul_le_mul (le_max_right _ _) hBn hBmin_pos.le (le_trans zero_le_two (le_max_left _ _))
        _ = max 2 (S / Bmin) * (normZ (resL n)) ^ M * betaSeq n * Real.exp (C * n) := by
            simp only [f]; ring

/-! ### 2. Quantitative Stage-Time and Frequency Growth Asymptotics -/

private lemma nat_factorial_le_pow : ∀ n : ℕ, n ! ≤ n ^ n
  | 0 => by simp
  | k + 1 => by
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (k + 1)
        ((nat_factorial_le_pow k).trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

private lemma rpow_self_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : a ^ a ≤ b ^ b := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos hb0, Real.exp_le_exp]
  exact mul_le_mul (Real.log_le_log ha0 hab) hab ha0.le (Real.log_nonneg (ha.trans hab))

private lemma one_le_log_of_exp_one_le {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ Real.log x := by
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx

private lemma log_rpow_one_sub_le {t T : ℝ} (δ : ℝ) (ht : Real.exp 1 ≤ t) (htT : t ≤ T) :
    (Real.log t) ^ (1 - δ) ≤ (Real.log T) ^ (max (1 - δ) 0) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hlogt_ge1 : 1 ≤ Real.log t := one_le_log_of_exp_one_le ht
  exact (Real.rpow_le_rpow_of_exponent_le hlogt_ge1 (le_max_left _ _)).trans
    (Real.rpow_le_rpow (by linarith) (Real.log_le_log ht_pos htT) (le_max_right _ _))

/-- Quantitative factorial upper bound on the stage start time `stageTime n` (`n ≥ 1`). -/
theorem exists_stageTime_le_exp_factorial :
    ∃ C : ℝ, 1 < C ∧ ∀ n ≥ 1,
      stageTime n ≤ Real.exp (C ^ n * (n ! : ℝ) * Real.log (C ^ n * (n ! : ℝ))) := by
  refine ⟨6480, by norm_num, fun n hn ↦ ?_⟩
  set L := normZ (resL n)
  set X : ℝ := (6480 : ℝ) ^ n * (n ! : ℝ)
  have hL20 : (20 : ℝ) ≤ L := normZ_resL_ge_twenty n
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL20
  have h2_pow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have h2L_le_X : 2 * L ≤ X := by
    calc 2 * L ≤ (2 : ℝ) ^ n * ((3240 : ℝ) ^ n * (n ! : ℝ)) :=
          mul_le_mul h2_pow (normZ_resL_le_factorial n hn) hL_pos.le (by positivity)
      _ = X := by simp only [X, ← mul_assoc, ← mul_pow]; norm_num
  have hlog2_le : Real.log 2 ≤ Real.log L := Real.log_le_log zero_lt_two (by linarith)
  have hinv_beta : (betaSeq n)⁻¹ = Real.exp (L * Real.log L) := by
    rw [betaSeq_def, Real.rpow_neg hL_pos.le, inv_inv, Real.rpow_def_of_pos hL_pos, mul_comm]
  calc stageTime n
      ≤ 2 * (betaSeq n)⁻¹ := stageTime_le_two_mul_inv_betaSeq n
    _ = Real.exp (Real.log 2 + L * Real.log L) := by
        rw [hinv_beta, Real.exp_add, Real.exp_log zero_lt_two]
    _ ≤ Real.exp (X * Real.log X) := by
        rw [Real.exp_le_exp]
        calc Real.log 2 + L * Real.log L ≤ (L + 1) * Real.log L := by linarith
          _ ≤ X * Real.log X := mul_le_mul (by linarith)
              (Real.log_le_log hL_pos (by linarith)) (Real.log_nonneg (by linarith)) (by linarith)

/-- For every `C > 1` and `η > 0`, `C ^ n * n! * log (C ^ n * n!) ≤ ((1 + η) * n) ^ ((1 + η) * n)`
holds eventually as `n → ∞`. -/
theorem eventually_factorial_log_le_rpow {C η : ℝ} (hC : 1 < C) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      C ^ n * (n ! : ℝ) * Real.log (C ^ n * (n ! : ℝ)) ≤
        ((1 + η) * (n : ℝ)) ^ ((1 + η) * (n : ℝ)) := by
  have hC0 : 0 < C := lt_trans zero_lt_one hC
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / η),
    hlog_top.eventually_ge_atTop (max 1 (4 * Real.log C / η))] with n hn1 hnη hlogn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_C : 4 * Real.log C / η ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  set X : ℝ := C ^ n * (n ! : ℝ)
  have hX_ge1 : 1 ≤ X :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC.le) (mod_cast Nat.factorial_pos n)
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge1
  have hX_le : X ≤ (C * (n : ℝ)) ^ n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (mod_cast nat_factorial_le_pow n) (pow_nonneg hC0.le n)
  have hCn_pos : 0 < C * (n : ℝ) := mul_pos hC0 hn_pos
  have hlogX_le : Real.log X ≤ C * (n : ℝ) ^ 2 := by
    calc Real.log X ≤ Real.log ((C * (n : ℝ)) ^ n) := Real.log_le_log hX_pos hX_le
      _ = (n : ℝ) * Real.log (C * (n : ℝ)) := Real.log_pow _ n
      _ ≤ (n : ℝ) * (C * (n : ℝ)) := mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos hCn_pos).trans (by linarith)) hn_pos.le
      _ = C * (n : ℝ) ^ 2 := by ring
  have h2_le : 2 ≤ (η / 2) * (n : ℝ) := by linarith [(div_le_iff₀ hη).mp hnη]
  have hC_term : 2 * Real.log C ≤ (η / 2) * Real.log (n : ℝ) := by
    linarith [(div_le_iff₀ hη).mp hlogn_C]
  have hlog_ineq : Real.log ((C * (n : ℝ)) ^ n * (C * (n : ℝ) ^ 2)) ≤
      (1 + η) * (n : ℝ) * Real.log ((1 + η) * (n : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hC0.ne' hn_pos.ne', Real.log_mul hC0.ne' (pow_ne_zero 2 hn_pos.ne'),
      Real.log_pow, Real.log_mul (by positivity) hn_pos.ne']
    push_cast
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      linarith [show (1 : ℝ) ≤ (n : ℝ) from mod_cast hn1]
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + η), Real.log_nonneg hC.le]
  calc X * Real.log X
      ≤ (C * (n : ℝ)) ^ n * (C * (n : ℝ) ^ 2) :=
        mul_le_mul hX_le hlogX_le (Real.log_nonneg hX_ge1) (pow_nonneg hCn_pos.le n)
    _ = Real.exp (Real.log ((C * (n : ℝ)) ^ n * (C * (n : ℝ) ^ 2))) :=
        (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp ((1 + η) * (n : ℝ) * Real.log ((1 + η) * (n : ℝ))) :=
        Real.exp_le_exp.mpr hlog_ineq
    _ = ((1 + η) * (n : ℝ)) ^ ((1 + η) * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by positivity), mul_comm]

/-- For every `0 < η < 1`, `((1 - η) * n) ^ ((1 - η) * n) ≤ (n - 1)!` holds eventually as
`n → ∞`. -/
theorem eventually_rpow_le_pred_factorial {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ n : ℕ in atTop,
      ((1 - η) * (n : ℝ)) ^ ((1 - η) * (n : ℝ)) ≤ ((n - 1)! : ℝ) := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hpred_top : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
  filter_upwards [eventually_ge_atTop 2, hpred_top.eventually_ge_atTop (2 / η),
    (Real.tendsto_log_atTop.comp hpred_top).eventually_ge_atTop (2 / η)] with n hn2 hm_ge hlogm
  set m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_eq : (n : ℝ) = (m : ℝ) + 1 := by
    rw [show n = m + 1 by omega]; push_cast; rfl
  have hmη : 2 ≤ (m : ℝ) * η := (div_le_iff₀ hη0).mp hm_ge
  have hlogmη : 2 ≤ Real.log (m : ℝ) * η := (div_le_iff₀ hη0).mp hlogm
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
    ((mul_pos_iff_of_pos_right hη0).mp (by linarith : 0 < Real.log (m : ℝ) * η)).le
  have hlhs_pos : 0 < (1 - η) * (n : ℝ) := by rw [hn_eq]; positivity
  have hlhs_le_m : (1 - η) * (n : ℝ) ≤ (1 - η / 2) * (m : ℝ) := by rw [hn_eq]; nlinarith
  have hlog_le : Real.log ((1 - η) * (n : ℝ)) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hlhs_pos (hlhs_le_m.trans (by nlinarith))
  have hexp_ineq :
      (1 - η) * (n : ℝ) * Real.log ((1 - η) * (n : ℝ)) ≤ (m : ℝ) * (Real.log (m : ℝ) - 1) :=
    (mul_le_mul_of_nonneg_left hlog_le hlhs_pos.le).trans
      ((mul_le_mul_of_nonneg_right hlhs_le_m hlogm_nn).trans (by nlinarith))
  have hsqrt_ge1 : 1 ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) := by
    rw [Real.one_le_sqrt]
    nlinarith [Real.two_le_pi, show (1 : ℝ) ≤ (m : ℝ) from mod_cast hm1]
  have hm_exp_pos : 0 < (m : ℝ) / Real.exp 1 := div_pos hm_pos (Real.exp_pos 1)
  calc ((1 - η) * (n : ℝ)) ^ ((1 - η) * (n : ℝ))
      = Real.exp ((1 - η) * (n : ℝ) * Real.log ((1 - η) * (n : ℝ))) := by
        rw [Real.rpow_def_of_pos hlhs_pos, mul_comm]
    _ ≤ Real.exp ((m : ℝ) * (Real.log (m : ℝ) - 1)) := Real.exp_le_exp.mpr hexp_ineq
    _ = ((m : ℝ) / Real.exp 1) ^ m := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_exp_pos,
          Real.log_div hm_pos.ne' (Real.exp_ne_zero 1), Real.log_exp, mul_comm]
    _ ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m :=
        le_mul_of_one_le_left (pow_nonneg hm_exp_pos.le m) hsqrt_ge1
    _ ≤ (m ! : ℝ) := Stirling.le_factorial_stirling m

/-- For every `δ > 0`, `(Real.log t) ^ (1 - δ) ≤ (stageIdx t - 1)!` holds eventually as
`t → +∞`. -/
theorem eventually_log_rpow_le_pred_factorial_stageIdx {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, (Real.log t) ^ (1 - δ) ≤ ((stageIdx t - 1)! : ℝ) := by
  set δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  set η : ℝ := δ' / 4
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by simp only [η]; linarith
  obtain ⟨C, hC, hstage⟩ := exists_stageTime_le_exp_factorial
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_factorial_log_le_rpow hC hη0)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_rpow_le_pred_factorial hη0 hη1)
  set α : ℝ := (1 - η) ^ 2 / (1 + η)
  have hα_pos : 0 < α := div_pos (pow_pos (sub_pos.mpr hη1) 2) (by linarith)
  let N₀ : ℕ := max 1 (max N₁ N₂)
  let X₀ : ℝ := max ((1 + η) * ((N₀ : ℝ) + 1))
    (max ((1 + η) / η) (max (1 / α) (Real.exp ((-Real.log α) / η))))
  have hloglog : Tendsto (fun t : ℝ ↦ Real.log (Real.log t)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hloglog.eventually_ge_atTop (max 1 (X₀ ^ 2))] with t ht1 hy_ge
  have ht_pos : 0 < t := lt_trans zero_lt_one ht1
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
  set y : ℝ := Real.log (Real.log t)
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy_ge
  have hy_X₀ : X₀ ^ 2 ≤ y := le_trans (le_max_right _ _) hy_ge
  have hlogt_ge1 : 1 ≤ Real.log t := (Real.log_nonneg_iff hlogt_pos).mp (by linarith)
  let g : ℝ → ℝ := fun u ↦ u * Real.log u
  have hb_ge1 : 1 ≤ Real.exp 1 * y :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hy1
  have hg_cont : ContinuousOn g (Icc 1 (Real.exp 1 * y)) :=
    continuousOn_id.mul
      (Real.continuousOn_log.mono fun u hu ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1))
  have hg_mem : y ∈ Icc (g 1) (g (Real.exp 1 * y)) := by
    refine ⟨by simp only [g, Real.log_one, mul_zero]; linarith, ?_⟩
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    simp only [g, Real.log_mul (Real.exp_ne_zero 1) hy_pos.ne', Real.log_exp]
    nlinarith [Real.log_nonneg hy1, Real.one_le_exp (zero_le_one' ℝ)]
  obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc hb_ge1 hg_cont hg_mem
  change x * Real.log x = y at hgx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hxIcc.1
  have hx_sq : y ≤ x ^ 2 := by
    have hlogx_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
    calc y = x * Real.log x := hgx.symm
      _ ≤ x * x := mul_le_mul_of_nonneg_left hlogx_le hx_pos.le
      _ = x ^ 2 := (sq x).symm
  have hX₀_le_x : X₀ ≤ x :=
    (sq_le_sq₀ (le_trans (by positivity) (le_max_left _ _)) hx_pos.le).mp (hy_X₀.trans hx_sq)
  have hx_N₀ : (1 + η) * ((N₀ : ℝ) + 1) ≤ x := le_trans (le_max_left _ _) hX₀_le_x
  have hx_η : (1 + η) / η ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX₀_le_x
  have hx_α1 : 1 / α ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX₀_le_x
  have hx_αlog : Real.exp ((-Real.log α) / η) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX₀_le_x
  set n : ℕ := ⌊x / (1 + η)⌋₊
  have hn_le : (1 + η) * (n : ℝ) ≤ x := by
    have hfl : (n : ℝ) ≤ x / (1 + η) := Nat.floor_le (div_nonneg hx_pos.le (by positivity))
    linarith [(le_div_iff₀ (by positivity : 0 < 1 + η)).mp hfl]
  have hn_gt : x / (1 + η) - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (x / (1 + η))]
  have hN₀_le_n : N₀ ≤ n := by
    have h1 : (N₀ : ℝ) + 1 ≤ x / (1 + η) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact Nat.le_of_lt (Nat.cast_lt.mp (by linarith : (N₀ : ℝ) < (n : ℝ)))
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hN₀_le_n
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN₀_le_n
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN₀_le_n
  have h1η_n_ge1 : 1 ≤ (1 + η) * (n : ℝ) := by
    nlinarith [show (1 : ℝ) ≤ (n : ℝ) from mod_cast hn1]
  have hxx_eq : x ^ x = Real.log t := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm, hgx]; exact Real.exp_log hlogt_pos
  have hstage_le_t : stageTime n ≤ t := by
    calc stageTime n
        ≤ Real.exp (C ^ n * (n ! : ℝ) * Real.log (C ^ n * (n ! : ℝ))) := hstage n hn1
      _ ≤ Real.exp (((1 + η) * (n : ℝ)) ^ ((1 + η) * (n : ℝ))) := Real.exp_le_exp.mpr (hN₁ n hnN₁)
      _ ≤ Real.exp (x ^ x) := Real.exp_le_exp.mpr (rpow_self_mono h1η_n_ge1 hn_le)
      _ = t := by rw [hxx_eq, Real.exp_log ht_pos]
  have hn_le_idx : n ≤ stageIdx t := by
    have : n < stageIdx t + 1 := stageTime_strictMono.lt_iff_lt.mp
      (hstage_le_t.trans_lt (stageTime_stageIdx_mem ht_pos.le).2)
    omega
  have hαx_ge1 : 1 ≤ α * x := by linarith [(div_le_iff₀ hα_pos).mp hx_α1]
  have hαx_le : α * x ≤ (1 - η) * (n : ℝ) := by
    have hstep1 : (1 - η) * x / (1 + η) ≤ x / (1 + η) - 1 := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_sub_div_same,
        le_div_iff₀ (by positivity : 0 < 1 + η)]
      linarith [(div_le_iff₀ hη0).mp hx_η]
    calc α * x = (1 - η) * ((1 - η) * x / (1 + η)) := by simp only [α]; ring
      _ ≤ (1 - η) * (n : ℝ) := mul_le_mul_of_nonneg_left (hstep1.trans hn_gt.le) (by linarith)
  have hlog_αx : (1 - η) * Real.log x ≤ Real.log (α * x) := by
    rw [Real.log_mul hα_pos.ne' hx_pos.ne']
    linarith [(div_le_iff₀ hη0).mp ((Real.le_log_iff_exp_le hx_pos).mpr hx_αlog)]
  have hexp_ge : 1 - δ ≤ (1 - η) ^ 3 / (1 + η) := by
    refine (by linarith [min_le_left δ (1 / 2)] : 1 - δ ≤ 1 - δ').trans ?_
    rw [le_div_iff₀ (by positivity : 0 < 1 + η)]; simp only [η]
    have hid : (1 - δ' / 4) ^ 3 - (1 - δ') * (1 + δ' / 4) = δ' ^ 2 * (28 - δ') / 64 := by ring
    linarith [div_nonneg (mul_nonneg (sq_nonneg δ') (by linarith : 0 ≤ 28 - δ'))
      (by norm_num : (0 : ℝ) ≤ 64)]
  calc (Real.log t) ^ (1 - δ)
      ≤ (Real.log t) ^ ((1 - η) ^ 3 / (1 + η)) :=
        Real.rpow_le_rpow_of_exponent_le hlogt_ge1 hexp_ge
    _ = Real.exp (((1 - η) ^ 3 / (1 + η)) * y) := by
        rw [Real.rpow_def_of_pos hlogt_pos, mul_comm]
    _ = Real.exp ((α * x) * ((1 - η) * Real.log x)) := by
        congr 1; simp only [α]; rw [← hgx]; ring
    _ ≤ Real.exp ((α * x) * Real.log (α * x)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_αx (by linarith))
    _ = (α * x) ^ (α * x) := by
        rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hαx_ge1), mul_comm]
    _ ≤ ((1 - η) * (n : ℝ)) ^ ((1 - η) * (n : ℝ)) := rpow_self_mono hαx_ge1 hαx_le
    _ ≤ ((n - 1)! : ℝ) := hN₂ n hnN₂
    _ ≤ ((stageIdx t - 1)! : ℝ) := mod_cast Nat.factorial_le (by omega)

/-- For every `δ > 0`, `(Real.log t) ^ (1 - δ) ≤ normZ (resM (stageIdx t))` holds eventually as
`t → +∞`. -/
theorem eventually_log_rpow_le_normZ_resM_stageIdx {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, (Real.log t) ^ (1 - δ) ≤ normZ (resM (stageIdx t)) := by
  filter_upwards [eventually_log_rpow_le_pred_factorial_stageIdx hδ] with t ht
  exact ht.trans (normZ_resM_ge_factorial (stageIdx t))

/-- For every `δ > 0`, there exists `c > 0` such that
`c * (Real.log t) ^ (1 - δ) ≤ normZ (resM (stageIdx t))` for all `t ≥ Real.exp 1`. -/
theorem exists_normZ_resM_stageIdx_ge_log_rpow_atTop {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ≥ Real.exp 1, c * (Real.log t) ^ (1 - δ) ≤ normZ (resM (stageIdx t)) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_log_rpow_le_normZ_resM_stageIdx hδ)
  let T : ℝ := max (Real.exp 1) T₀
  have hlogT_ge1 : 1 ≤ Real.log T := one_le_log_of_exp_one_le (le_max_left _ _)
  let B : ℝ := (Real.log T) ^ (max (1 - δ) 0)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hlogT_ge1) _
  refine ⟨min 1 (10 / B), lt_min zero_lt_one (div_pos (by norm_num) hB_pos), fun t ht ↦ ?_⟩
  have hlogt_ge1 : 1 ≤ Real.log t := one_le_log_of_exp_one_le ht
  by_cases htT : T ≤ t
  · calc min 1 (10 / B) * (Real.log t) ^ (1 - δ)
        ≤ 1 * (Real.log t) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ normZ (resM (stageIdx t)) := by
          simpa only [one_mul] using hT₀ t (le_trans (le_max_right _ _) htT)
  · calc min 1 (10 / B) * (Real.log t) ^ (1 - δ)
        ≤ (10 / B) * B := mul_le_mul (min_le_right _ _)
            (log_rpow_one_sub_le δ ht (le_of_not_ge htT))
            (Real.rpow_nonneg (by linarith) _) (div_pos (by norm_num) hB_pos).le
      _ = 10 := div_mul_cancel₀ 10 hB_pos.ne'
      _ ≤ normZ (resM (stageIdx t)) := normZ_resM_ge_ten (stageIdx t)

/-- For every `0 < δ ≤ 1`, there exists `c > 0` such that
`c * (Real.log t) ^ (1 - δ) ≤ normZ (resM (stageIdx t))` for all `t > 1`. -/
theorem exists_normZ_resM_stageIdx_ge_log_rpow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t > 1, c * (Real.log t) ^ (1 - δ) ≤ normZ (resM (stageIdx t)) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_normZ_resM_stageIdx_ge_log_rpow_atTop hδ0
  refine ⟨min c₁ 10, lt_min hc₁_pos (by norm_num), fun t ht ↦ ?_⟩
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  by_cases hte : Real.exp 1 ≤ t
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg hlog_pos.le _)).trans (hc₁ t hte)
  · have hlog_le1 : Real.log t ≤ 1 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (lt_trans zero_lt_one ht) (le_of_not_ge hte)
    have hrpow_le1 : (Real.log t) ^ (1 - δ) ≤ 1 := by
      simpa using Real.rpow_le_rpow hlog_pos.le hlog_le1 (sub_nonneg.mpr hδ1)
    calc min c₁ 10 * (Real.log t) ^ (1 - δ)
        ≤ 10 * 1 := mul_le_mul (min_le_right _ _) hrpow_le1
          (Real.rpow_nonneg hlog_pos.le _) (by norm_num)
      _ = 10 := mul_one 10
      _ ≤ normZ (resM (stageIdx t)) := normZ_resM_ge_ten (stageIdx t)

private lemma normZ_resM_stageIdx_le_resL_activePotIdx (t : ℝ) :
    normZ (resM (stageIdx t)) ≤ normZ (resL (activePotIdx t)) :=
  (normZ_resM_le_normZ_resL (stageIdx t)).trans
    (normZ_resL_strictMono.monotone (stageIdx_le_activePotIdx t).1)

/-- For every `δ > 0`, there exists `c > 0` such that
`c * (Real.log t) ^ (1 - δ) ≤ normZ (resL (activePotIdx t))` for all `t ≥ Real.exp 1`. -/
theorem exists_normZ_resL_activePotIdx_ge_log_rpow_atTop {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ≥ Real.exp 1,
      c * (Real.log t) ^ (1 - δ) ≤ normZ (resL (activePotIdx t)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_normZ_resM_stageIdx_ge_log_rpow_atTop hδ
  exact ⟨c, hc_pos, fun t ht ↦ (hc t ht).trans (normZ_resM_stageIdx_le_resL_activePotIdx t)⟩

/-- For every `0 < δ ≤ 1`, there exists `c > 0` such that
`c * (Real.log t) ^ (1 - δ) ≤ normZ (resL (activePotIdx t))` for all `t > 1`. -/
theorem exists_normZ_resL_activePotIdx_ge_log_rpow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t > 1,
      c * (Real.log t) ^ (1 - δ) ≤ normZ (resL (activePotIdx t)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_normZ_resM_stageIdx_ge_log_rpow hδ0 hδ1
  exact ⟨c, hc_pos, fun t ht ↦ (hc t ht).trans (normZ_resM_stageIdx_le_resL_activePotIdx t)⟩

/-! ### 3. Subpolynomial Decay Rate of the Potential and Optimality -/

/-- Quantitative subpolynomial Sobolev decay bound on every time derivative of `potentialSobolev s`
for all `t > 1` and `δ > 0`. -/
theorem exists_norm_iteratedDeriv_potentialSobolev_le_subpoly
    (m : ℕ) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 1,
      ‖iteratedDeriv m (potentialSobolev s) t‖ ≤
        C * Real.exp (-(Real.log t) ^ (1 - δ) * Real.log (Real.log t)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_iteratedDeriv_potentialSobolev_le m s
  let M : ℝ := max s 0 + 2 * (m : ℝ)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_betaSeq_mul_rpow_zero M).eventually (gt_mem_nhds zero_lt_one))
  let B₀ : ℝ := 1 + ∑ i ∈ Finset.range K₀, betaSeq i * (normZ (resL i)) ^ M
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range K₀, betaSeq i * (normZ (resL i)) ^ M :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (betaSeq_nonneg i) (Real.rpow_nonneg (normZ_nonneg (resL i)) M)
  have hB₀_ge : ∀ k : ℕ, betaSeq k * (normZ (resL k)) ^ M ≤ B₀ := fun k ↦ by
    by_cases hk : K₀ ≤ k
    · linarith [(hK₀ k hk).le]
    · have hle : betaSeq k * (normZ (resL k)) ^ M ≤
          ∑ i ∈ Finset.range K₀, betaSeq i * (normZ (resL i)) ^ M :=
        Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (betaSeq_nonneg i) (Real.rpow_nonneg (normZ_nonneg (resL i)) M))
          (Finset.mem_range.mpr (lt_of_not_ge hk))
      linarith
  let B : ℝ := C₀ * B₀
  have hB_pos : 0 < B := mul_pos hC₀_pos (by linarith)
  have hnorm_le_B : ∀ t : ℝ, ‖iteratedDeriv m (potentialSobolev s) t‖ ≤ B := fun t ↦ by
    rw [show B = C₀ * B₀ from rfl]
    exact (hC₀ t).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hB₀_ge _) hC₀_pos.le)
  set δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have h1δ' : 1 / 2 ≤ 1 - δ' := by linarith [min_le_right (δ / 2) (1 / 2)]
  have hδ_diff : 0 < δ - δ' := by linarith [min_le_left (δ / 2) (1 / 2)]
  have hev1 := eventually_log_rpow_le_normZ_resM_stageIdx hδ'_pos
  have hev2 := ((tendsto_rpow_atTop (by linarith : 0 < 1 - δ')).comp
    Real.tendsto_log_atTop).eventually_ge_atTop (2 * M + 2)
  have hev3 := ((tendsto_rpow_atTop hδ_diff).comp
    Real.tendsto_log_atTop).eventually_ge_atTop 4
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (Real.exp (Real.exp 1))).and (hev1.and (hev2.and hev3)))
  let T₀ : ℝ := max (Real.exp (Real.exp 1)) T₁
  have hT₀_ee : Real.exp (Real.exp 1) ≤ T₀ := le_max_left _ _
  have he_lt_ee : Real.exp 1 < Real.exp (Real.exp 1) :=
    Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlogT₀_ge1 : 1 ≤ Real.log T₀ := one_le_log_of_exp_one_le (he_lt_ee.le.trans hT₀_ee)
  have hloglogT₀_ge1 : 1 ≤ Real.log (Real.log T₀) := one_le_log_of_exp_one_le <| by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hT₀_ee
  let A : ℝ := (Real.log T₀) ^ (max (1 - δ) 0) * Real.log (Real.log T₀)
  have hA_nn : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  let C : ℝ := max C₀ (B * Real.exp A)
  have hC_pos : 0 < C := lt_max_of_lt_left hC₀_pos
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  by_cases hte : t < Real.exp 1
  · have hlog_pos : 0 < Real.log t := Real.log_pos ht
    have hlog_lt1 : Real.log t < 1 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (lt_trans zero_lt_one ht) hte
    have hloglog_neg : Real.log (Real.log t) < 0 := Real.log_neg hlog_pos hlog_lt1
    have hrpow_pos : 0 < (Real.log t) ^ (1 - δ) := Real.rpow_pos_of_pos hlog_pos _
    have hexp_gt1 : 1 ≤ Real.exp (-(Real.log t) ^ (1 - δ) * Real.log (Real.log t)) :=
      Real.one_le_exp (by nlinarith)
    calc ‖iteratedDeriv m (potentialSobolev s) t‖ ≤ B := hnorm_le_B t
      _ ≤ C := (le_mul_of_one_le_right hB_pos.le (Real.one_le_exp hA_nn)).trans (le_max_right _ _)
      _ ≤ C * Real.exp (-(Real.log t) ^ (1 - δ) * Real.log (Real.log t)) :=
          le_mul_of_one_le_right hC_pos.le hexp_gt1
  · by_cases htT₀ : t ≤ T₀
    · have he_le_t : Real.exp 1 ≤ t := le_of_not_gt hte
      have hlogt_ge1 : 1 ≤ Real.log t := one_le_log_of_exp_one_le he_le_t
      have hlogt_le : Real.log t ≤ Real.log T₀ :=
        Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) he_le_t) htT₀
      have hprod_le_A : (Real.log t) ^ (1 - δ) * Real.log (Real.log t) ≤ A :=
        mul_le_mul (log_rpow_one_sub_le δ he_le_t htT₀)
          (Real.log_le_log (lt_of_lt_of_le zero_lt_one hlogt_ge1) hlogt_le)
          (Real.log_nonneg hlogt_ge1) (Real.rpow_nonneg (by linarith) _)
      calc ‖iteratedDeriv m (potentialSobolev s) t‖ ≤ B := hnorm_le_B t
        _ = (B * Real.exp A) * Real.exp (-A) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ C * Real.exp (-(Real.log t) ^ (1 - δ) * Real.log (Real.log t)) :=
            mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_pos _).le hC_pos.le
    · obtain ⟨ht_ee, hL_ge, h2M_le, h4_le⟩ :=
        hT₁ t (le_trans (le_max_right _ _) (le_of_not_ge htT₀))
      set L := normZ (resL (activePotIdx t))
      have hL_rpow : (Real.log t) ^ (1 - δ') ≤ L :=
        hL_ge.trans (normZ_resM_stageIdx_le_resL_activePotIdx t)
      have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (normZ_resL_ge_twenty (activePotIdx t))
      have hlogt_ee : Real.exp 1 ≤ Real.log t := by
        rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) ht_ee
      have hlogt_ge1 : 1 ≤ Real.log t := le_trans (Real.one_le_exp zero_le_one) hlogt_ee
      have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hlogt_ge1
      have hloglog_ge1 : 1 ≤ Real.log (Real.log t) := one_le_log_of_exp_one_le hlogt_ee
      have hL_ge_half : (Real.log t) ^ (1 / 2 : ℝ) ≤ L :=
        (Real.rpow_le_rpow_of_exponent_le hlogt_ge1 h1δ').trans hL_rpow
      have hlogL_ge : (1 / 2 : ℝ) * Real.log (Real.log t) ≤ Real.log L := by
        rw [← Real.log_rpow hlogt_pos]
        exact Real.log_le_log (Real.rpow_pos_of_pos hlogt_pos _) hL_ge_half
      have hML_le : M - L ≤ -(1 / 2 : ℝ) * (Real.log t) ^ (1 - δ') := by
        change 2 * M + 2 ≤ (Real.log t) ^ (1 - δ') at h2M_le; linarith
      have h4_rpow : 4 * (Real.log t) ^ (1 - δ) ≤ (Real.log t) ^ (1 - δ') := by
        rw [show (Real.log t) ^ (1 - δ') =
          (Real.log t) ^ (δ - δ') * (Real.log t) ^ (1 - δ) by
          rw [← Real.rpow_add hlogt_pos]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hlogt_pos.le _)
      have hexp_bound : (M - L) * Real.log L ≤ -(Real.log t) ^ (1 - δ) * Real.log (Real.log t) := by
        have hstep1 : (M - L) * Real.log L ≤
            (-(1 / 2 : ℝ) * (Real.log t) ^ (1 - δ')) * ((1 / 2 : ℝ) * Real.log (Real.log t)) := by
          nlinarith [Real.rpow_nonneg hlogt_pos.le (1 - δ')]
        nlinarith
      have hbeta_rpow : betaSeq (activePotIdx t) * L ^ M = Real.exp ((M - L) * Real.log L) := by
        rw [betaSeq_def, ← Real.rpow_add hL_pos, Real.rpow_def_of_pos hL_pos]; congr 1; ring
      calc ‖iteratedDeriv m (potentialSobolev s) t‖
          ≤ C₀ * (betaSeq (activePotIdx t) * L ^ M) := by simpa only [M, L, mul_assoc] using hC₀ t
        _ = C₀ * Real.exp ((M - L) * Real.log L) := by rw [hbeta_rpow]
        _ ≤ C * Real.exp (-(Real.log t) ^ (1 - δ) * Real.log (Real.log t)) :=
            mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hexp_bound)
              (Real.exp_pos _).le hC_pos.le

/-- When `δ ≤ 1`, the upper-bound profile
`Real.exp (-(Real.log t) ^ (1 - δ) * Real.log (Real.log t))` decays to `0` as `t → +∞`. -/
theorem tendsto_exp_subpoly_zero {δ : ℝ} (hδ : δ ≤ 1) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(Real.log t) ^ (1 - δ) * Real.log (Real.log t)))
      atTop (𝓝 0) := by
  have hloglog : Tendsto (fun t : ℝ ↦ Real.log (Real.log t)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hprod : Tendsto (fun t : ℝ ↦ (Real.log t) ^ (1 - δ) * Real.log (Real.log t))
      atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hloglog
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hloglog.eventually_ge_atTop 0] with t hlogt hll
    have h1 : 1 ≤ (Real.log t) ^ (1 - δ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hlogt (sub_nonneg.mpr hδ)
    exact le_mul_of_one_le_left hll h1
  refine Real.tendsto_exp_atBot.comp ?_
  simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hprod

/-- Subpolynomiality of the potential decay bound: for every `ε > 0` and `δ > 0`,
`t ^ ε * Real.exp (-(Real.log t) ^ (1 - δ) * Real.log (Real.log t)) → +∞` as `t → +∞`, so the
upper bound decays strictly slower than `t ^ (-ε)`. -/
theorem tendsto_rpow_mul_exp_subpoly_atTop {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ t ^ ε * Real.exp (-(Real.log t) ^ (1 - δ) * Real.log (Real.log t)))
      atTop atTop := by
  have hinner : Tendsto (fun u : ℝ ↦ ε * u - u ^ (1 - δ) * Real.log u) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop (half_pos hε))
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop (4 / (δ * ε))] with u hu1 hur
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hlog_le : Real.log u ≤ (2 / δ) * u ^ (δ / 2) := by
      have hr_pos : 0 < u ^ (δ / 2) := Real.rpow_pos_of_pos hu_pos _
      have h1 : (δ / 2) * Real.log u ≤ u ^ (δ / 2) := by
        rw [← Real.log_rpow hu_pos]
        exact (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / δ)
      rwa [show (2 / δ) * ((δ / 2) * Real.log u) = Real.log u by field_simp [hδ.ne']] at h2
    have hmul_le : u ^ (1 - δ) * Real.log u ≤ (ε / 2) * u := by
      calc u ^ (1 - δ) * Real.log u
          ≤ u ^ (1 - δ) * ((2 / δ) * u ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hu_pos.le _)
        _ = (2 / δ) * u ^ (1 - δ / 2) := by
            rw [show u ^ (1 - δ) * ((2 / δ) * u ^ (δ / 2)) =
              (2 / δ) * (u ^ (1 - δ) * u ^ (δ / 2)) by ring, ← Real.rpow_add hu_pos]
            congr 2; ring
        _ ≤ ((ε / 2) * u ^ (δ / 2)) * u ^ (1 - δ / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu_pos.le _)
            rw [div_le_iff₀ hδ]; linarith [(div_le_iff₀ (mul_pos hδ hε)).mp hur]
        _ = (ε / 2) * u := by
            rw [mul_assoc, ← Real.rpow_add hu_pos,
              show δ / 2 + (1 - δ / 2) = 1 by ring, Real.rpow_one]
    change ε / 2 * u ≤ ε * u - u ^ (1 - δ) * Real.log u
    linarith
  refine (Real.tendsto_exp_atTop.comp (hinner.comp Real.tendsto_log_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, Real.rpow_def_of_pos ht, ← Real.exp_add]
  congr 1; ring

/-- Super-exponential weight separation (`β_{n+1}^ε ≪ β_n`): for every `ε > 0`,
`(betaSeq (n + 1)) ^ ε / betaSeq n → 0` as `n → ∞`. -/
theorem tendsto_betaSeq_succ_rpow_div_betaSeq_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (betaSeq (n + 1)) ^ ε / betaSeq n) atTop (𝓝 0) := by
  have hb0 : Tendsto betaSeq atTop (𝓝 0) := by simpa using tendsto_betaSeq_mul_rpow_zero 0
  refine squeeze_zero' (Eventually.of_forall fun n ↦
      div_nonneg (Real.rpow_nonneg (betaSeq_nonneg _) _) (betaSeq_nonneg _)) ?_ hb0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / ε)] with n hn
  set L₀ := normZ (resL n)
  set L₁ := normZ (resL (n + 1))
  have hL₀_20 : (20 : ℝ) ≤ L₀ := normZ_resL_ge_twenty n
  have hL₁_20 : (20 : ℝ) ≤ L₁ := normZ_resL_ge_twenty (n + 1)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by norm_num) hL₀_20
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le (by norm_num) hL₁_20
  have hstep : ((n + 3 : ℕ) : ℝ) * L₀ ≤ L₁ := mul_normZ_resL_le_succ n
  have h2_le : 2 ≤ ε * ((n + 3 : ℕ) : ℝ) := by
    have : 2 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn
    push_cast; linarith
  have h2L₀_le : 2 * L₀ ≤ ε * L₁ := by
    calc 2 * L₀ ≤ (ε * ((n + 3 : ℕ) : ℝ)) * L₀ := mul_le_mul_of_nonneg_right h2_le hL₀_pos.le
      _ = ε * (((n + 3 : ℕ) : ℝ) * L₀) := by ring
      _ ≤ ε * L₁ := mul_le_mul_of_nonneg_left hstep hε.le
  have hrpow_le : (betaSeq (n + 1)) ^ ε ≤ L₀ ^ (-2 * L₀) := by
    rw [betaSeq_def, ← Real.rpow_mul hL₁_pos.le]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos hL₀_pos
        (by nlinarith [show (1 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) from mod_cast (by omega : 1 ≤ n + 3)])
        (by linarith))
  rw [div_le_iff₀ (betaSeq_pos n)]
  calc (betaSeq (n + 1)) ^ ε ≤ L₀ ^ (-2 * L₀) := hrpow_le
    _ = L₀ ^ (-L₀ + -L₀) := by congr 1; ring
    _ = betaSeq n * betaSeq n := by rw [Real.rpow_add hL₀_pos, ← betaSeq_def]

end Papers.arxiv_2305_15939
