module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05565.Defs
public import Papers.arxiv_2305_05565.GreedyDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2305_05565.BlockGreedyCore
import Papers.arxiv_2305_05565.BlockGreedyDenseSchedules
import Papers.arxiv_2305_05565.BlockGreedySchedules
import Papers.arxiv_2305_05565.DegreeRemarks
import Papers.arxiv_2305_05565.FirstMoment
import Papers.arxiv_2305_05565.MaxDegree
import Papers.arxiv_2305_05565.ProgramBounds

/-!
# `BlockGreedy` Asymptotic Guarantees and Regime Integrality Gaps

Main high-probability guarantees for the `BlockGreedy` hitting-set heuristic and resulting
sparse, threshold, and dense integrality-gap characterizations (`arXiv:2305.05565v1`, Section 1,
Figure 1, Section 5 `\label{thm:alg_solution_ub}`, and Appendix C), proved under standard Lean
axioms:

- **Pointwise dense `valIP` lower bound**:
  `eventually_measureReal_valIP_ge_quarter_div_p_mul_log_cond` establishes
  `(1 / (4 * p)) * log (m * p / log n) ≤ valIP A` with probability `≥ 1 - n^{-2}` whenever
  `exp 16 ≤ m * p / log n`, without assuming `m * p / log n → ∞`.
- **`BlockGreedy` upper bounds**:
  - `exists_pos_measureReal_valBGr_le_div_expectedDMax`: sparse/threshold bound
    `valBGr ≲ m / 𝔼[d_max]` with probability `≥ 1 - exp (-n^{1 - δ - ε})`.
  - `exists_pos_measureReal_valBGr_le_div_p_mul_log`: dense bound `valBGr ≲ (1/p) log (m p / log n)`
    with probability `≥ 1 - exp (-n^{1 - δ - ε})`.
  - `exists_pos_measureReal_valBGr_le_log_div_p_of_rpow`: polynomial-degree simplification
    `valBGr ≲ (log n) / p` when `c * n^γ ≤ m * p` (`main.tex:677`).
  - `exists_pos_measureReal_valBGr_unified`: unconditional stretched-exponential schedule and
    polynomial `HoldsWHP` equivalence `valIP ≤ valBGr ≤ C * valIP` across every
    `IsBernoulliHSRegime m p δ`.
- **Section 1 & Figure 1 scaling corollaries + non-vacuity**:
  `holdsWHP_valBGr_valIP_valLP_theta_div_dMax_sparse`,
  `holdsWHP_valBGr_valIP_valLP_theta_div_p_threshold`,
  `holdsWHP_valBGr_valIP_theta_div_p_mul_log_dense`, and witness regime checks.

## Main declarations

- `Papers.arxiv_2305_05565.eventually_measureReal_valIP_ge_quarter_div_p_mul_log_cond`
- `Papers.arxiv_2305_05565.exists_pos_measureReal_valBGr_le_div_expectedDMax`
- `Papers.arxiv_2305_05565.exists_pos_measureReal_valBGr_le_div_p_mul_log`
- `Papers.arxiv_2305_05565.exists_pos_measureReal_valBGr_le_log_div_p_of_rpow`
- `Papers.arxiv_2305_05565.exists_pos_measureReal_valBGr_unified`
- `Papers.arxiv_2305_05565.holdsWHP_valBGr_valIP_valLP_theta_div_dMax_sparse`
- `Papers.arxiv_2305_05565.holdsWHP_valBGr_valIP_valLP_theta_div_p_threshold`
- `Papers.arxiv_2305_05565.holdsWHP_valBGr_valIP_theta_div_p_mul_log_dense`
- `Papers.arxiv_2305_05565.blockGreedy_witness_sparse`,
  `Papers.arxiv_2305_05565.blockGreedy_witness_threshold`,
  `Papers.arxiv_2305_05565.blockGreedy_witness_dense`

## Source correspondence

- `arXiv:2305.05565v1`, Section 1 (`main.tex:125-226`), Section 5
  (`\label{thm:alg_solution_ub}`, `main.tex:664-710`), and Appendix C (`appendix.tex:443-604`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Analytic Helpers and Pointwise Dense `valIP` Lower Bound -/

section PointwiseDenseFirstMoment

private lemma one_le_log_of_ge_sixteen_a {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma log_pos_of_ge_sixteen_a {n : ℕ} (hn : 16 ≤ n) : 0 < Real.log (n : ℝ) :=
  lt_of_lt_of_le one_pos (one_le_log_of_ge_sixteen_a hn)

private lemma log_le_rpow_div_a {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hη, mul_comm]
  linarith

private lemma eventually_log_mul_rpow_le_rpow_a {A C η : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.log (A * (n : ℝ) ^ C) ≤ (n : ℝ) ^ η := by
  let θ : ℝ := η / 2
  have hθ : 0 < θ := half_pos hη
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hrpow_top.eventually_ge_atTop (max 1 (|Real.log A| + C / θ))] with n hn1 hu
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hu1 : 1 ≤ (n : ℝ) ^ θ := (le_max_left _ _).trans hu
  have huA : |Real.log A| + C / θ ≤ (n : ℝ) ^ θ := (le_max_right _ _).trans hu
  have hsq : (n : ℝ) ^ θ * (n : ℝ) ^ θ = (n : ℝ) ^ η := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp [θ]; ring
  rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hn_pos C).ne', Real.log_rpow hn_pos]
  have hlogn : C * Real.log (n : ℝ) ≤ (C / θ) * (n : ℝ) ^ θ := by
    linarith [mul_le_mul_of_nonneg_left (log_le_rpow_div_a hn_pos hθ) hC.le,
      show C * ((n : ℝ) ^ θ / θ) = (C / θ) * (n : ℝ) ^ θ by ring]
  have habs : Real.log A ≤ |Real.log A| := le_abs_self (Real.log A)
  nlinarith [abs_nonneg (Real.log A), div_pos hC hθ]

private lemma eventually_const_mul_log_le_rpow_a {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, A * Real.log (n : ℝ) ≤ (n : ℝ) ^ η := by
  let θ : ℝ := η / 2
  have hθ : 0 < θ := half_pos hη
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hrpow_top.eventually_ge_atTop (A / θ)] with n hn1 hu
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ θ / θ := log_le_rpow_div_a hn_pos hθ
  have hsq : (n : ℝ) ^ θ * (n : ℝ) ^ θ = (n : ℝ) ^ η := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp [θ]; ring
  calc A * Real.log (n : ℝ) ≤ A * ((n : ℝ) ^ θ / θ) := mul_le_mul_of_nonneg_left hlog hA.le
    _ = (A / θ) * (n : ℝ) ^ θ := by ring
    _ ≤ (n : ℝ) ^ θ * (n : ℝ) ^ θ := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (n : ℝ) ^ η := hsq

private lemma eventually_exp_neg_mul_rpow_le_rpow_neg_a {c η r : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-c * (n : ℝ) ^ η) ≤ (n : ℝ) ^ (-r) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_log_mul_rpow_le_rpow_a one_pos (div_pos hr hc) hη] with n hn1 hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [one_mul, Real.log_rpow hn_pos, div_mul_eq_mul_div, div_le_iff₀ hc] at hlog
  rw [Real.rpow_def_of_pos hn_pos (-r)]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma eventually_two_inv_le_rpow_neg_half_a :
    ∀ᶠ n : ℕ in atTop, 2 * (1 / (n : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 16] with n hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h16_4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h4 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h4.le.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn16) (by norm_num))
  have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, add_halves, Real.rpow_one]
  have hr_pos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have h2_le : 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
  have hdiv : 2 * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right h2_le (by positivity)).trans_eq (mul_inv_cancel₀ hr_pos.ne')
  rw [Real.rpow_neg hn_pos.le, one_div (n : ℝ)]
  calc 2 * (n : ℝ)⁻¹
      = 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hmul]
    _ = (2 * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹) * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [mul_inv]; ring
    _ ≤ 1 * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := one_mul _

private lemma measureReal_ge_one_sub_rpow_half_of_inter
    {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E₁ E₂ G : Set Ω} {n : ℕ}
    (hsub : E₁ ∩ E₂ ⊆ G) {q₁ q₂ : ℝ} (hE₁ : P.real E₁ᶜ ≤ q₁) (hE₂ : P.real E₂ᶜ ≤ q₂)
    (hq : q₁ + q₂ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.real G := by
  have hGc : P.real Gᶜ ≤ q₁ + q₂ := by
    calc P.real Gᶜ ≤ P.real (E₁ᶜ ∪ E₂ᶜ) :=
          measureReal_mono (Set.compl_inter E₁ E₂ ▸ Set.compl_subset_compl.mpr hsub)
            (measure_ne_top _ _)
      _ ≤ P.real E₁ᶜ + P.real E₂ᶜ := measureReal_union_le _ _
      _ ≤ q₁ + q₂ := add_le_add hE₁ hE₂
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hGc
  linarith

private lemma compl_dMax_le_measureReal {m n : ℕ} {p : unitInterval} {C_d : ℝ}
    (hd_n : (bernoulliMatrixMeasure m n p).real
      {A | C_d * expectedDMax m n p < (dMax A : ℝ)} ≤ 1 / (n : ℝ)) :
    (bernoulliMatrixMeasure m n p).real
      ({A : Matrix (Fin m) (Fin n) (Fin 2) | (dMax A : ℝ) ≤ C_d * expectedDMax m n p})ᶜ ≤
      1 / (n : ℝ) := by
  have hceq :
      ({A : Matrix (Fin m) (Fin n) (Fin 2) | (dMax A : ℝ) ≤ C_d * expectedDMax m n p})ᶜ =
      {A | C_d * expectedDMax m n p < (dMax A : ℝ)} := by
    ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rwa [hceq]

private lemma compl_measureReal_le_inv_of_stretched {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω}
    {n : ℕ} {δ : ℝ}
    (hS : 1 - Real.exp (-((n : ℝ) ^ (1 - δ - (1 - δ) / 2))) ≤ P.real S)
    (hexp : Real.exp (-((n : ℝ) ^ ((1 - δ) / 2))) ≤ 1 / (n : ℝ)) :
    P.real Sᶜ ≤ 1 / (n : ℝ) := by
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hpow : (n : ℝ) ^ (1 - δ - (1 - δ) / 2) = (n : ℝ) ^ ((1 - δ) / 2) := by ring_nf
  rw [hpow] at hS
  linarith

private lemma isIPFeasible_of_valBGr_le_ofReal {m n K : ℕ} {π : Equiv.Perm (Fin n)}
    {A : Matrix (Fin m) (Fin n) (Fin 2)} {b : ℝ}
    (h : valBGr A K π ≤ ENNReal.ofReal b) : IsIPFeasible A := by
  by_contra hnot
  have htop : valBGr A K π = ⊤ := by simp [valBGr_def, hnot]
  exact (h.trans_lt ENNReal.ofReal_lt_top).ne htop

/-- Pointwise dense-regime first-moment lower bound on `valIP`: under `IsBernoulliHSRegime m p δ`,
eventually for every `n` with `Real.exp 16 ≤ m n * p n / Real.log n`,
`1 - n ^ (-2) ≤ ℙ((1 / (4 * p n)) * log (m n * p n / log n) ≤ valIP A)`. -/
theorem eventually_measureReal_valIP_ge_quarter_div_p_mul_log_cond
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ} (h : IsBernoulliHSRegime m p δ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp 16 ≤ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) →
        1 - (n : ℝ) ^ (-2 : ℝ) ≤
          (bernoulliMatrixMeasure (m n) n (p n)).real
            {A | ENNReal.ofReal ((1 / (4 * (p n : ℝ))) *
                Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤ valIP A} := by
  obtain ⟨_, _, C, hC, hm⟩ := (isBernoulliHSRegime_def m p δ ▸ h).1
  have hp_ev := (isBernoulliHSRegime_def m p δ ▸ h).2.2
  have hlog2_lt_one : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (Real.log_le_log two_pos h2).trans_eq (Real.log_exp 1)
  have hlog4_le_two : Real.log 4 ≤ 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    exact (Real.log_le_log (by norm_num) h4).trans_eq (Real.log_exp 2)
  have h2_le_exp4 : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  filter_upwards [eventually_ge_atTop 16, hm, hp_ev,
    eventually_log_mul_rpow_le_rpow_a hC hC (sub_pos.mpr h.δ_lt_one)] with
    n hn16 hmn hpn hlogCnC
  intro hR_ge
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlogn_ge_one : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen_a hn16
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le one_pos hlogn_ge_one
  have hp_pos : 0 < (p n : ℝ) :=
    (div_pos one_pos (Real.rpow_pos_of_pos hn_pos δ)).trans_le hpn.1
  set R : ℝ := (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)
  set x : ℝ := R / 2
  have hx_ge_e12 : Real.exp 12 ≤ x := by
    have h16 : (2 : ℝ) * Real.exp 12 ≤ Real.exp 16 := by
      rw [show (16 : ℝ) = 4 + 12 by norm_num, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h2_le_exp4 (Real.exp_pos 12).le
    have hdiv := h16.trans hR_ge
    dsimp [x]; linarith
  have hx_ge_e : Real.exp 1 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 12)).trans hx_ge_e12
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx_ge_e
  have hx_ge_neg : -Real.exp (-1) ≤ x :=
    (neg_nonpos.mpr (Real.exp_nonneg (-1))).trans hx_pos.le
  set w : ℝ := Real.lambertW x
  have hw_ge_one : 1 ≤ w := by
    rw [← Real.lambertW_exp_one]
    exact Real.lambertW_monoOn
      ((neg_nonpos.mpr (Real.exp_nonneg (-1))).trans (Real.exp_pos 1).le) hx_ge_neg hx_ge_e
  have hy_ge12 : 12 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 12) hx_ge_e12
  have hlogy_le : Real.log (Real.log x) ≤ Real.log x / 3 := by
    have hy_pos : 0 < Real.log x := by linarith
    have h1 : Real.log (Real.log x) = Real.log 4 + Real.log (Real.log x / 4) := by
      rw [← Real.log_mul (by norm_num) (div_pos hy_pos (by norm_num)).ne']; congr 1; ring
    have h2 : Real.log (Real.log x / 4) ≤ Real.log x / 4 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hw_ge_23 : (2 / 3 : ℝ) * Real.log x ≤ w := by
    have hhh := lambertW_ge_log_sub_log_log_add_div_two hx_ge_e
    have hlog_nn : 0 ≤ Real.log (Real.log x) / (2 * Real.log x) :=
      div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    linarith
  have hlogR_ge16 : 16 ≤ Real.log R := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) hR_ge
  have hlogx_ge : Real.log R - 1 ≤ Real.log x := by
    have hR_pos : 0 < R := (Real.exp_pos 16).trans_le hR_ge
    dsimp [x]
    rw [Real.log_div hR_pos.ne' two_ne_zero]
    linarith
  have hw_sub : (1 / 2 : ℝ) * Real.log R < w - 1 := by linarith
  set kReal : ℝ := (1 / (2 * (p n : ℝ))) * w
  set kInt : ℕ := ⌊kReal⌋₊
  have hkReal_nn : 0 ≤ kReal := by positivity
  have hk_le : (kInt : ℝ) ≤ kReal := Nat.floor_le hkReal_nn
  have htarget_le_kInt : (1 / (4 * (p n : ℝ))) * Real.log R ≤ (kInt : ℝ) := by
    have hk_sub : kReal - 1 < (kInt : ℝ) := by dsimp [kInt]; linarith [Nat.lt_floor_add_one kReal]
    have hinv_ge : 1 ≤ 1 / (2 * (p n : ℝ)) :=
      (one_le_div (by positivity)).mpr (by linarith [hpn.2])
    have h1 : (1 / (2 * (p n : ℝ))) * (w - 1) ≤ kReal - 1 := by dsimp [kReal]; nlinarith
    have h2 : (1 / (4 * (p n : ℝ))) * Real.log R < (1 / (2 * (p n : ℝ))) * (w - 1) := by
      have hmul := mul_lt_mul_of_pos_left hw_sub
        (div_pos one_pos (by positivity : 0 < 2 * (p n : ℝ)))
      calc (1 / (4 * (p n : ℝ))) * Real.log R
          = (1 / (2 * (p n : ℝ))) * ((1 / 2 : ℝ) * Real.log R) := by ring
        _ < (1 / (2 * (p n : ℝ))) * (w - 1) := hmul
    linarith
  have hkInt_le_n : kInt ≤ n := by
    have hx_le_CnC : x ≤ C * (n : ℝ) ^ C := by
      have hx_le_m : x ≤ (m n : ℝ) := by
        dsimp [x, R]; rw [div_div]
        have hden_ge : 1 ≤ Real.log (n : ℝ) * 2 := by linarith
        exact (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp_pos.le)
          one_pos hden_ge).trans (by rw [div_one]; exact (mul_le_mul_of_nonneg_left
            (hpn.2.trans (by norm_num)) (Nat.cast_nonneg _)).trans_eq (mul_one _))
      exact hx_le_m.trans hmn.2
    have hw_le : w ≤ (n : ℝ) ^ (1 - δ) :=
      ((Real.lambertW_le_log hx_ge_e).trans (Real.log_le_log hx_pos hx_le_CnC)).trans hlogCnC
    have h1_div_p : 1 / (p n : ℝ) ≤ (n : ℝ) ^ δ := by
      simpa using one_div_le_one_div_of_le (div_pos one_pos (Real.rpow_pos_of_pos hn_pos δ)) hpn.1
    have hinv_p : 1 / (2 * (p n : ℝ)) ≤ (n : ℝ) ^ δ :=
      (one_div_le_one_div_of_le hp_pos (by linarith)).trans h1_div_p
    have hkReal_le : kReal ≤ (n : ℝ) := by
      calc kReal ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (1 - δ) :=
            mul_le_mul hinv_p hw_le (zero_le_one.trans hw_ge_one)
              (Real.rpow_nonneg hn_pos.le δ)
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    exact Nat.floor_le_of_le hkReal_le
  have hexp_le : (kInt : ℝ) * Real.log (n : ℝ) -
      (m n : ℝ) * Real.exp (-2 * (p n : ℝ) * (kInt : ℝ)) ≤ -2 * Real.log (n : ℝ) := by
    have hw_exp : w * Real.exp w = x := Real.lambertW_mul_exp hx_ge_neg
    have h2pk_eq : 2 * (p n : ℝ) * kReal = w := by dsimp [kReal]; field_simp [hp_pos.ne']
    have hm_exp_eq : (m n : ℝ) * Real.exp (-2 * (p n : ℝ) * kReal) =
        2 * w * Real.log (n : ℝ) / (p n : ℝ) := by
      rw [show -2 * (p n : ℝ) * kReal = -w by linarith [h2pk_eq], Real.exp_neg]
      have hm_eq : (m n : ℝ) = 2 * Real.log (n : ℝ) * x / (p n : ℝ) := by
        dsimp [x, R]; field_simp [hp_pos.ne', hlogn_pos.ne']
      rw [hm_eq, ← hw_exp]
      field_simp [hp_pos.ne', (Real.exp_pos w).ne']
    have hexp_mono : Real.exp (-2 * (p n : ℝ) * kReal) ≤
        Real.exp (-2 * (p n : ℝ) * (kInt : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    have hstep1 : (kInt : ℝ) * Real.log (n : ℝ) -
        (m n : ℝ) * Real.exp (-2 * (p n : ℝ) * (kInt : ℝ)) ≤
        kReal * Real.log (n : ℝ) - (m n : ℝ) * Real.exp (-2 * (p n : ℝ) * kReal) := by
      linarith [mul_le_mul_of_nonneg_right hk_le hlogn_pos.le,
        mul_le_mul_of_nonneg_left hexp_mono (Nat.cast_nonneg (m n))]
    have hkReal_log : kReal * Real.log (n : ℝ) = w * Real.log (n : ℝ) / (2 * (p n : ℝ)) := by
      dsimp [kReal]; ring
    rw [hkReal_log, hm_exp_eq] at hstep1
    have hdiff : w * Real.log (n : ℝ) / (2 * (p n : ℝ)) -
        2 * w * Real.log (n : ℝ) / (p n : ℝ) =
        -(3 * (w / (2 * (p n : ℝ))) * Real.log (n : ℝ)) := by
      field_simp [hp_pos.ne']; ring
    rw [hdiff] at hstep1
    have hw_div_ge_one : 1 ≤ w / (2 * (p n : ℝ)) :=
      (one_le_div (by positivity)).mpr ((by linarith [hpn.2] : 2 * (p n : ℝ) ≤ 1).trans hw_ge_one)
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 3 * (w / (2 * (p n : ℝ)))) hlogn_pos.le]
  have hexp_bound :
      (∫ A, (hittingCount A kInt : ℝ) ∂bernoulliMatrixMeasure (m n) n (p n)) ≤
        (n : ℝ) ^ (-2 : ℝ) := by
    calc (∫ A, (hittingCount A kInt : ℝ) ∂bernoulliMatrixMeasure (m n) n (p n))
        ≤ Real.exp ((kInt : ℝ) * Real.log (n : ℝ) -
            (m n : ℝ) * Real.exp (-2 * (p n : ℝ) * (kInt : ℝ))) :=
          integral_hittingCount_le_exp hn1 hpn.2
      _ ≤ Real.exp (-2 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (n : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  set t : ℝ := (1 / (4 * (p n : ℝ))) * Real.log R
  let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) := {A | ENNReal.ofReal t ≤ valIP A}
  have hcompl_sub : Gᶜ ⊆ {A | (1 : ℝ) ≤ (hittingCount A kInt : ℝ)} := fun A hA ↦ by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hA
    have hof : ENNReal.ofReal t ≤ (kInt : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal htarget_le_kInt
    exact Set.mem_ofPred_eq.mpr
      (Nat.one_le_cast.mpr (hittingCount_pos_of_valIP_le hkInt_le_n (hA.le.trans hof)))
  have hmarkov : (bernoulliMatrixMeasure (m n) n (p n)).real
      {A | (1 : ℝ) ≤ (hittingCount A kInt : ℝ)} ≤
      ∫ A, (hittingCount A kInt : ℝ) ∂bernoulliMatrixMeasure (m n) n (p n) := by
    rw [← integral_indicator_one MeasurableSet.of_discrete]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun A ↦ ?_
    by_cases hA : A ∈ {B : Matrix (Fin (m n)) (Fin n) (Fin 2) |
        (1 : ℝ) ≤ (hittingCount B kInt : ℝ)}
    · rw [Set.indicator_of_mem hA, Pi.one_apply]; exact hA
    · rw [Set.indicator_of_notMem hA]; exact Nat.cast_nonneg _
  have hG_eq : (bernoulliMatrixMeasure (m n) n (p n)).real Gᶜ =
      1 - (bernoulliMatrixMeasure (m n) n (p n)).real G :=
    probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hcompl_le : (bernoulliMatrixMeasure (m n) n (p n)).real Gᶜ ≤ (n : ℝ) ^ (-2 : ℝ) :=
    (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans (hmarkov.trans hexp_bound)
  change 1 - (n : ℝ) ^ (-2 : ℝ) ≤ (bernoulliMatrixMeasure (m n) n (p n)).real G
  linarith

end PointwiseDenseFirstMoment

/-! ### Section 2: `BlockGreedy` Asymptotic Upper Bounds -/

section BlockGreedyTheorems

/-- `BlockGreedy` upper bound in the sparse and threshold regimes (`\label{thm:alg_solution_ub}`,
Case `(i)`): under `IsBernoulliHSRegime m p δ` and `m n * p n ≤ D * log n` (`D > 0`), for any
`ε > 0` there exist a block count schedule `K` and constants `C_lo, C_mid, C_hi > 0` such that
eventually `C_lo * (m / 𝔼[d_max]) ≤ K ≤ C_mid * (m / 𝔼[d_max])` and, for every permutation `π`,
`1 - exp (-n^{1 - δ - ε}) ≤ ℙ(IsIPFeasible A ∧ valBGr A (K n) π ≤ C_hi * (m / 𝔼[d_max]))`. -/
theorem exists_pos_measureReal_valBGr_le_div_expectedDMax
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ D ε : ℝ}
    (h : IsBernoulliHSRegime m p δ) (hD_pos : 0 < D)
    (hD : ∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ D * Real.log (n : ℝ)) (hε : 0 < ε) :
    ∃ (K : ℕ → ℕ) (C_lo C_mid C_hi : ℝ),
      0 < C_lo ∧ 0 < C_mid ∧ 0 < C_hi ∧
      (∀ᶠ n : ℕ in atTop,
        C_lo * ((m n : ℝ) / expectedDMax (m n) n (p n)) ≤ (K n : ℝ) ∧
        (K n : ℝ) ≤ C_mid * ((m n : ℝ) / expectedDMax (m n) n (p n))) ∧
      ∀ᶠ n : ℕ in atTop, ∀ π : Equiv.Perm (Fin n),
        1 - Real.exp (-((n : ℝ) ^ (1 - δ - ε))) ≤
          (bernoulliMatrixMeasure (m n) n (p n)).real
            {A | IsIPFeasible A ∧
              valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
              valBGr A (K n) π ≤
                ENNReal.ofReal (C_hi * ((m n : ℝ) / expectedDMax (m n) n (p n)))} := by
  let ε' : ℝ := min (ε / 4) ((1 - δ) / 4)
  have hδ1 : 0 < 1 - δ := sub_pos.mpr h.δ_lt_one
  have hε'0 : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε'1 : ε' < (1 - δ) / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hε_cmp : 1 - δ - ε ≤ 1 - δ - 3 * ε' := by linarith [min_le_left (ε / 4) ((1 - δ) / 4)]
  obtain ⟨K, f, C₁, C₂, C_ub, hC₁, hC₂, _, hsched⟩ :=
    exists_blockGreedy_schedule_le_log h hD_pos hD hε'0
  have htail := measureReal_valBGr_gt_two_mul_le_exp_of_targets (C := C_ub) h hε'0 hε'1
    (hsched.mono fun _ hn ↦ hn.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.2.2)
  refine ⟨K, C₁, C₂, 2 * C₂, hC₁, hC₂, by positivity,
    hsched.mono fun _ hn ↦ ⟨hn.2.1, hn.2.2.1⟩, ?_⟩
  filter_upwards [eventually_ge_atTop 1, htail, hsched] with n hn1 htail_n hsch_n π
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hexp_le : Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) ≤
      Real.exp (-((n : ℝ) ^ (1 - δ - ε))) :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le h1n hε_cmp))
  have hsub_meas :
      {A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
        valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))} ⊆
      {A | IsIPFeasible A ∧
        valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
        valBGr A (K n) π ≤
          ENNReal.ofReal (2 * C₂ * ((m n : ℝ) / expectedDMax (m n) n (p n)))} := fun A hA ↦ by
    refine ⟨isIPFeasible_of_valBGr_le_ofReal hA, hA, hA.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    calc 2 * (K n : ℝ) ≤ 2 * (C₂ * ((m n : ℝ) / expectedDMax (m n) n (p n))) := by
          linarith [hsch_n.2.2.1]
      _ = 2 * C₂ * ((m n : ℝ) / expectedDMax (m n) n (p n)) := by ring
  linarith [(htail_n π).trans (measureReal_mono hsub_meas (measure_ne_top _ _))]

/-- `BlockGreedy` upper bound in the dense regime (`\label{thm:alg_solution_ub}`, Case `(ii)`):
under `IsBernoulliHSRegime m p δ` and `m n * p n / log n → ∞`, for any `ε > 0` there exist
`K` and `C_lo, C_mid, C_hi > 0` such that eventually
`C_lo * (1/p) log(mp/log n) ≤ K ≤ C_mid * (1/p) log(mp/log n)` and, for every permutation `π`,
`1 - exp (-n^{1 - δ - ε}) ≤ ℙ(IsIPFeasible A ∧ valBGr A (K n) π ≤ C_hi * (1/p) log(mp/log n))`.
-/
theorem exists_pos_measureReal_valBGr_le_div_p_mul_log
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ ε : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hdense : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop)
    (hε : 0 < ε) :
    ∃ (K : ℕ → ℕ) (C_lo C_mid C_hi : ℝ),
      0 < C_lo ∧ 0 < C_mid ∧ 0 < C_hi ∧
      (∀ᶠ n : ℕ in atTop,
        C_lo * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤
          (K n : ℝ) ∧
        (K n : ℝ) ≤
          C_mid * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) ∧
      ∀ᶠ n : ℕ in atTop, ∀ π : Equiv.Perm (Fin n),
        1 - Real.exp (-((n : ℝ) ^ (1 - δ - ε))) ≤
          (bernoulliMatrixMeasure (m n) n (p n)).real
            {A | IsIPFeasible A ∧
              valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
              valBGr A (K n) π ≤ ENNReal.ofReal (C_hi * ((1 / (p n : ℝ)) *
                Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))))} := by
  let ε' : ℝ := min (ε / 4) ((1 - δ) / 4)
  have hδ1 : 0 < 1 - δ := sub_pos.mpr h.δ_lt_one
  have hε'0 : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε'1 : ε' < (1 - δ) / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hε_cmp : 1 - δ - ε ≤ 1 - δ - 3 * ε' := by linarith [min_le_left (ε / 4) ((1 - δ) / 4)]
  obtain ⟨K, f, C₁, C₂, C_ub, hC₁, hC₂, _, hsched⟩ :=
    exists_blockGreedy_schedule_gt_two_log h hdense hε'0
  have htail := measureReal_valBGr_gt_two_mul_le_exp_of_targets (C := C_ub) h hε'0 hε'1
    (hsched.mono fun _ hn ↦ hn.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.2.2)
  refine ⟨K, C₁, C₂, 2 * C₂, hC₁, hC₂, by positivity,
    hsched.mono fun _ hn ↦ ⟨hn.2.1, hn.2.2.1⟩, ?_⟩
  filter_upwards [eventually_ge_atTop 1, htail, hsched] with n hn1 htail_n hsch_n π
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hexp_le : Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) ≤
      Real.exp (-((n : ℝ) ^ (1 - δ - ε))) :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le h1n hε_cmp))
  have hsub_meas :
      {A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
        valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))} ⊆
      {A | IsIPFeasible A ∧
        valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
        valBGr A (K n) π ≤ ENNReal.ofReal (2 * C₂ * ((1 / (p n : ℝ)) *
          Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))))} := fun A hA ↦ by
    refine ⟨isIPFeasible_of_valBGr_le_ofReal hA, hA, hA.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    calc 2 * (K n : ℝ)
        ≤ 2 * (C₂ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) := by
          linarith [hsch_n.2.2.1]
      _ = 2 * C₂ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) := by
          ring
  linarith [(htail_n π).trans (measureReal_mono hsub_meas (measure_ne_top _ _))]

/-- Polynomial-degree dense simplification (`main.tex:677`): if `IsBernoulliHSRegime m p δ` and
`c_γ * n^γ ≤ m n * p n` (`c_γ > 0`, `γ > 0`), then `log (m n * p n / log n) ~ log n` and
`valBGr A (K n) π ≤ C * (log n / p n)` with probability `≥ 1 - exp (-n^{1 - δ - ε})`. -/
theorem exists_pos_measureReal_valBGr_le_log_div_p_of_rpow
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ c_γ γ ε : ℝ}
    (h : IsBernoulliHSRegime m p δ) (hc_γ : 0 < c_γ) (hγ : 0 < γ)
    (hpoly : ∀ᶠ n : ℕ in atTop, c_γ * (n : ℝ) ^ γ ≤ (m n : ℝ) * (p n : ℝ)) (hε : 0 < ε) :
    ∃ (K : ℕ → ℕ) (c₁ c₂ C_hi : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < C_hi ∧
      (∀ᶠ n : ℕ in atTop,
        c₁ * Real.log (n : ℝ) ≤ Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) ∧
        Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) ≤ c₂ * Real.log (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ π : Equiv.Perm (Fin n),
        1 - Real.exp (-((n : ℝ) ^ (1 - δ - ε))) ≤
          (bernoulliMatrixMeasure (m n) n (p n)).real
            {A | IsIPFeasible A ∧
              valBGr A (K n) π ≤ ENNReal.ofReal (C_hi * (Real.log (n : ℝ) / (p n : ℝ)))} := by
  obtain ⟨_, _, C, hC, hm⟩ := (isBernoulliHSRegime_def m p δ ▸ h).1
  have hlog_cγ : ∀ᶠ n : ℕ in atTop, (1 / c_γ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (γ / 2) :=
    eventually_const_mul_log_le_rpow_a (one_div_pos.mpr hc_γ) (half_pos hγ)
  have hdense : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    have hlow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (γ / 2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos hγ)).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [eventually_ge_atTop 2, hpoly, hlog_cγ] with n hn2 hpn hlog_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hlog_le' : Real.log (n : ℝ) ≤ c_γ * (n : ℝ) ^ (γ / 2) := by
      have := mul_le_mul_of_nonneg_left hlog_le hc_γ.le
      rwa [← mul_assoc, mul_one_div_cancel hc_γ.ne', one_mul] at this
    have hsq : (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (γ / 2) = (n : ℝ) ^ γ := by
      rw [← Real.rpow_add hn_pos, add_halves]
    have hmul : (n : ℝ) ^ (γ / 2) * Real.log (n : ℝ) ≤ c_γ * (n : ℝ) ^ γ := by
      calc (n : ℝ) ^ (γ / 2) * Real.log (n : ℝ)
          ≤ (n : ℝ) ^ (γ / 2) * (c_γ * (n : ℝ) ^ (γ / 2)) :=
            mul_le_mul_of_nonneg_left hlog_le' (by positivity)
        _ = c_γ * ((n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (γ / 2)) := by ring
        _ = c_γ * (n : ℝ) ^ γ := by rw [hsq]
    exact (le_div_iff₀ hlog_pos).mpr (hmul.trans hpn)
  obtain ⟨K, _, _, C_hi, _, _, hChi, _, hBGr⟩ :=
    exists_pos_measureReal_valBGr_le_div_p_mul_log h hdense hε
  let c₁ : ℝ := γ / 2
  let c₂ : ℝ := |Real.log C| + C
  have hc₂_pos : 0 < c₂ := add_pos_of_nonneg_of_pos (abs_nonneg _) hC
  have hev_log : ∀ᶠ n : ℕ in atTop,
      c₁ * Real.log (n : ℝ) ≤ Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) ∧
      Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) ≤ c₂ * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 16, hm, (isBernoulliHSRegime_def m p δ ▸ h).2.2,
      h.eventually_p_pos, hpoly, hlog_cγ] with n hn hmn hpn hp_pos hmp_poly hlog_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen_a hn
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le one_pos hlog1
    have hlog_le' : Real.log (n : ℝ) ≤ c_γ * (n : ℝ) ^ (γ / 2) := by
      have := mul_le_mul_of_nonneg_left hlog_le hc_γ.le
      rwa [← mul_assoc, mul_one_div_cancel hc_γ.ne', one_mul] at this
    have hsq : (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (γ / 2) = (n : ℝ) ^ γ := by
      rw [← Real.rpow_add hn_pos, add_halves]
    have hlb : (n : ℝ) ^ (γ / 2) ≤ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      calc (n : ℝ) ^ (γ / 2) * Real.log (n : ℝ)
          ≤ (n : ℝ) ^ (γ / 2) * (c_γ * (n : ℝ) ^ (γ / 2)) :=
            mul_le_mul_of_nonneg_left hlog_le' (by positivity)
        _ = c_γ * ((n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (γ / 2)) := by ring
        _ = c_γ * (n : ℝ) ^ γ := by rw [hsq]
        _ ≤ (m n : ℝ) * (p n : ℝ) := hmp_poly
    have hub : (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ≤ C * (n : ℝ) ^ C := by
      have hmp : (m n : ℝ) * (p n : ℝ) ≤ C * (n : ℝ) ^ C :=
        ((mul_le_of_le_one_right (Nat.cast_nonneg _) (hpn.2.trans (by norm_num))).trans hmn.2)
      exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) hp_pos.le) hlog1).trans hmp
    have hlog_lb := Real.log_le_log (Real.rpow_pos_of_pos hn_pos (γ / 2)) hlb
    rw [Real.log_rpow hn_pos] at hlog_lb
    have hlog_ub :=
      Real.log_le_log ((Real.rpow_pos_of_pos hn_pos (γ / 2)).trans_le hlb) hub
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn_pos C).ne', Real.log_rpow hn_pos] at hlog_ub
    have habs : Real.log C ≤ |Real.log C| * Real.log (n : ℝ) :=
      (le_abs_self (Real.log C)).trans (le_mul_of_one_le_right (abs_nonneg _) hlog1)
    exact ⟨hlog_lb, by dsimp [c₂]; linarith⟩
  refine ⟨K, c₁, c₂, C_hi * c₂, half_pos hγ, hc₂_pos, mul_pos hChi hc₂_pos, hev_log, ?_⟩
  filter_upwards [h.eventually_p_pos, hev_log, hBGr] with n hp_pos ⟨_, hlog_ub⟩ hBGr_n π
  refine (hBGr_n π).trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro A ⟨hfeas, _, hval⟩
  refine ⟨hfeas, hval.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  calc C_hi * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))
      ≤ C_hi * ((1 / (p n : ℝ)) * (c₂ * Real.log (n : ℝ))) := by gcongr
    _ = C_hi * c₂ * (Real.log (n : ℝ) / (p n : ℝ)) := by ring

/-- Unconditional `BlockGreedy` guarantee across every `IsBernoulliHSRegime m p δ` (with no
convergence assumption on `m p / log n`): gives `K` with stretched-exponential tail
`1 - exp (-n^{1-δ-ε})`, piecewise optimal schedule `K`, and polynomial `HoldsWHP` equivalence
`valIP ≤ valBGr ≤ C * valIP`. -/
theorem exists_pos_measureReal_valBGr_unified
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ ε : ℝ} (h : IsBernoulliHSRegime m p δ) (hε : 0 < ε) :
    ∃ (K : ℕ → ℕ) (C_lo C_mid C_hi : ℝ),
      0 < C_lo ∧ 0 < C_mid ∧ 0 < C_hi ∧
      (∀ᶠ n : ℕ in atTop,
        ((m n : ℝ) * (p n : ℝ) ≤ 2 * Real.log (n : ℝ) →
          C_lo * ((m n : ℝ) / expectedDMax (m n) n (p n)) ≤ (K n : ℝ) ∧
          (K n : ℝ) ≤ C_mid * ((m n : ℝ) / expectedDMax (m n) n (p n))) ∧
        (2 * Real.log (n : ℝ) < (m n : ℝ) * (p n : ℝ) →
          C_lo * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤
            (K n : ℝ) ∧
          (K n : ℝ) ≤ C_mid *
            ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))))) ∧
      (∀ᶠ n : ℕ in atTop, ∀ π : Equiv.Perm (Fin n),
        1 - Real.exp (-((n : ℝ) ^ (1 - δ - ε))) ≤
          (bernoulliMatrixMeasure (m n) n (p n)).real
            {A | IsIPFeasible A ∧ valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))}) ∧
      ∀ (π : ∀ n : ℕ, Equiv.Perm (Fin n)),
        HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
          (fun n ↦ {A | IsIPFeasible A ∧ valIP A ≤ valBGr A (K n) (π n) ∧
            valBGr A (K n) (π n) ≤ ENNReal.ofReal C_hi * valIP A}) := by
  let ε' : ℝ := min (ε / 4) ((1 - δ) / 8)
  have hδ1 : 0 < 1 - δ := sub_pos.mpr h.δ_lt_one
  have hε'0 : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε'1 : ε' < (1 - δ) / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hε_cmp : 1 - δ - ε ≤ 1 - δ - 3 * ε' := by linarith [min_le_left (ε / 4) ((1 - δ) / 8)]
  have hhalf_cmp : (1 - δ) / 2 ≤ 1 - δ - 3 * ε' := by
    linarith [min_le_right (ε / 4) ((1 - δ) / 8)]
  obtain ⟨K, f, C₁, C₂, C_ub, hC₁, hC₂, _, hsched⟩ :=
    exists_blockGreedy_schedule_unified h hε'0
  have htail := measureReal_valBGr_gt_two_mul_le_exp_of_targets (C := C_ub) h hε'0 hε'1
    (hsched.mono fun _ hn ↦ hn.1)
    (hsched.mono fun _ hn ↦ hn.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.1)
  obtain ⟨C_d, hCd_pos, hd_ev⟩ := exists_pos_eventually_measureReal_mul_expectedDMax_lt_le_inv h
  have hd_val := eventually_measureReal_valIP_ge_quarter_div_p_mul_log_cond h
  let C_E2 : ℝ := 1 / 2 + (Real.exp 1 - 1)
  have hCE2_pos : 0 < C_E2 := by dsimp only [C_E2]; linarith [Real.add_one_le_exp (1 : ℝ)]
  let C_st : ℝ := max 1 (16 * C_E2) * C₂
  let C_hi : ℝ := max (2 * C_st * C_d) (8 * C₂)
  have hCst_pos : 0 < C_st := mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) hC₂
  have hChi_pos : 0 < C_hi := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K, C₁, C₂, C_hi, hC₁, hC₂, hChi_pos,
    hsched.mono fun _ hn ↦ ⟨hn.2.2.2.2.1, hn.2.2.2.2.2⟩, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, htail] with n hn1 htail_n π
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hexp_le : Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) ≤
        Real.exp (-((n : ℝ) ^ (1 - δ - ε))) :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le h1n hε_cmp))
    have hsub : {A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
          valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))} ⊆
        {A | IsIPFeasible A ∧ valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))} :=
      fun A hA ↦ ⟨isIPFeasible_of_valBGr_le_ofReal hA, hA⟩
    linarith [(htail_n π).trans (measureReal_mono hsub (measure_ne_top _ _))]
  · intro π
    rw [holdsWHP_def]
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, h.eventually_p_pos,
      one_half_le_expectedDMax h, hsched, htail, hd_ev, hd_val,
      eventually_exp_neg_mul_rpow_le_rpow_neg_a one_pos (half_pos hδ1) two_pos,
      eventually_two_inv_le_rpow_neg_half_a] with
      n hn16 hm_pos hp_pos hE_half hsch_n htail_n hd_n hval_n hexp_n h2n_le_sqrt
    let P := bernoulliMatrixMeasure (m n) n (p n)
    have hn1 : 1 ≤ n := by omega
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_sixteen_a hn16
    have hexp_tail : Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) ≤ (n : ℝ) ^ (-2 : ℝ) := by
      have hexp_le : Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) ≤
          Real.exp (-(1 : ℝ) * (n : ℝ) ^ ((1 - δ) / 2)) := by
        rw [neg_one_mul]
        exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le h1n hhalf_cmp))
      exact hexp_le.trans hexp_n
    have htail_compl : P.real
        ({A | IsIPFeasible A ∧ valBGr A (K n) (π n) ≤ ENNReal.ofReal (2 * (K n : ℝ))})ᶜ ≤
        (n : ℝ) ^ (-2 : ℝ) := by
      rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      have hsub : {A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
            valBGr A (K n) (π n) ≤ ENNReal.ofReal (2 * (K n : ℝ))} ⊆
          {A | IsIPFeasible A ∧
            valBGr A (K n) (π n) ≤ ENNReal.ofReal (2 * (K n : ℝ))} :=
        fun A hA ↦ ⟨isIPFeasible_of_valBGr_le_ofReal hA, hA⟩
      have hprob := (htail_n (π n)).trans (measureReal_mono hsub (measure_ne_top _ _))
      linarith
    have hinv2_le_inv1 : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, ← one_div, Real.rpow_two]
      exact one_div_le_one_div_of_le hn_pos (by nlinarith [h1n])
    by_cases hR : Real.exp 16 ≤ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)
    · have h2log : 2 * Real.log (n : ℝ) < (m n : ℝ) * (p n : ℝ) := by
        have h2_lt : (2 : ℝ) < Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
        exact (lt_div_iff₀ hlog_pos).mp (h2_lt.trans_le hR)
      have hK_ub : (K n : ℝ) ≤
          C₂ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) :=
        (hsch_n.2.2.2.2.2 h2log).2
      let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
        {A | IsIPFeasible A ∧ valBGr A (K n) (π n) ≤ ENNReal.ofReal (2 * (K n : ℝ))}
      let E₂ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
        {A | ENNReal.ofReal ((1 / (4 * (p n : ℝ))) *
          Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤ valIP A}
      let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
        {A | IsIPFeasible A ∧ valIP A ≤ valBGr A (K n) (π n) ∧
          valBGr A (K n) (π n) ≤ ENNReal.ofReal C_hi * valIP A}
      have hsub : E₁ ∩ E₂ ⊆ G := fun A ⟨⟨hfeas, hB⟩, hI⟩ ↦ by
        refine ⟨hfeas, valIP_le_valBGr A (K n) (π n), ?_⟩
        have hlogR_nn : 0 ≤ Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) :=
          Real.log_nonneg ((by linarith [Real.add_one_le_exp (16 : ℝ)] :
            (1 : ℝ) ≤ Real.exp 16).trans hR)
        have h1 : 2 * (K n : ℝ) ≤ C_hi * ((1 / (4 * (p n : ℝ))) *
            Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) := by
          have h8 : 8 * C₂ ≤ C_hi := le_max_right _ _
          calc 2 * (K n : ℝ)
              ≤ (8 * C₂) * ((1 / (4 * (p n : ℝ))) *
                  Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) := by
                linarith [hK_ub, show (8 * C₂) * ((1 / (4 * (p n : ℝ))) *
                  Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) =
                  2 * (C₂ * ((1 / (p n : ℝ)) *
                    Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) by ring]
            _ ≤ C_hi * ((1 / (4 * (p n : ℝ))) *
                  Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_right h8 (by positivity)
        calc valBGr A (K n) (π n) ≤ ENNReal.ofReal (2 * (K n : ℝ)) := hB
          _ ≤ ENNReal.ofReal (C_hi * ((1 / (4 * (p n : ℝ))) *
                Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) :=
              ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal C_hi * ENNReal.ofReal ((1 / (4 * (p n : ℝ))) *
                Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) :=
              ENNReal.ofReal_mul hChi_pos.le
          _ ≤ ENNReal.ofReal C_hi * valIP A := mul_le_mul_right hI _
      have hE₂c : P.real E₂ᶜ ≤ (n : ℝ) ^ (-2 : ℝ) := by
        rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith [hval_n hR]
      change 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.real G
      exact measureReal_ge_one_sub_rpow_half_of_inter hsub htail_compl hE₂c
        (by linarith [hinv2_le_inv1, h2n_le_sqrt])
    · push Not at hR
      have hmp_le_e16 : (m n : ℝ) * (p n : ℝ) ≤ Real.exp 16 * Real.log (n : ℝ) :=
        (div_lt_iff₀ hlog_pos).mp hR |>.le
      have hK_ub : (K n : ℝ) ≤ C_st * ((m n : ℝ) / expectedDMax (m n) n (p n)) := by
        by_cases h2log : (m n : ℝ) * (p n : ℝ) ≤ 2 * Real.log (n : ℝ)
        · exact (hsch_n.2.2.2.2.1 h2log).2.trans (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left hC₂.le (le_max_left _ _))
            (div_nonneg (Nat.cast_nonneg _) (expectedDMax_nonneg _ _ _)))
        · have hgt : 2 * Real.log (n : ℝ) < (m n : ℝ) * (p n : ℝ) := not_le.mp h2log
          have hlog_le16 : Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) ≤ 16 := by
            have h1 := Real.log_le_log (div_pos (by positivity) hlog_pos)
              ((div_le_iff₀ hlog_pos).mpr hmp_le_e16)
            rwa [Real.log_exp] at h1
          have hE_le : expectedDMax (m n) n (p n) ≤ C_E2 * ((m n : ℝ) * (p n : ℝ)) := by
            simpa [C_E2] using expectedDMax_le_mul_of_log_le hn1 (p n) two_pos hgt.le
          have hE_pos : 0 < expectedDMax (m n) n (p n) := by linarith [hE_half]
          have hinv_p_le : 1 / (p n : ℝ) ≤ C_E2 * ((m n : ℝ) / expectedDMax (m n) n (p n)) := by
            have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := by positivity
            calc 1 / (p n : ℝ) = (m n : ℝ) / ((m n : ℝ) * (p n : ℝ)) := by
                  field_simp [(Nat.cast_pos.mpr hm_pos).ne', hp_pos.ne']
              _ ≤ (m n : ℝ) / (expectedDMax (m n) n (p n) / C_E2) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (div_pos hE_pos hCE2_pos)
                    ((div_le_iff₀' hCE2_pos).mpr hE_le)
              _ = C_E2 * ((m n : ℝ) / expectedDMax (m n) n (p n)) := by
                  field_simp [hCE2_pos.ne', hE_pos.ne']
          calc (K n : ℝ)
              ≤ C₂ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) :=
                (hsch_n.2.2.2.2.2 hgt).2
            _ ≤ C₂ * ((1 / (p n : ℝ)) * 16) := by gcongr
            _ ≤ C₂ * (C_E2 * ((m n : ℝ) / expectedDMax (m n) n (p n)) * 16) := by gcongr
            _ = (16 * C_E2 * C₂) * ((m n : ℝ) / expectedDMax (m n) n (p n)) := by ring
            _ ≤ C_st * ((m n : ℝ) / expectedDMax (m n) n (p n)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) hC₂.le)
                  (div_nonneg (Nat.cast_nonneg _) (expectedDMax_nonneg _ _ _))
      let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
        {A | IsIPFeasible A ∧ valBGr A (K n) (π n) ≤ ENNReal.ofReal (2 * (K n : ℝ))}
      let E₂ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
        {A | (dMax A : ℝ) ≤ C_d * expectedDMax (m n) n (p n)}
      let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
        {A | IsIPFeasible A ∧ valIP A ≤ valBGr A (K n) (π n) ∧
          valBGr A (K n) (π n) ≤ ENNReal.ofReal C_hi * valIP A}
      have hsub : E₁ ∩ E₂ ⊆ G := fun A ⟨⟨hfeas, hB⟩, hdA⟩ ↦ by
        refine ⟨hfeas, valIP_le_valBGr A (K n) (π n), ?_⟩
        have hd_pos : 0 < dMax A := dMax_pos_of_isLPFeasible hm_pos
          (isIPFeasible_iff_isLPFeasible.mp hfeas)
        have hd_pos_r : (0 : ℝ) < (dMax A : ℝ) := Nat.cast_pos.mpr hd_pos
        have hE_pos : 0 < expectedDMax (m n) n (p n) := by linarith [hE_half]
        have hmE_le : (m n : ℝ) / expectedDMax (m n) n (p n) ≤
            C_d * ((m n : ℝ) / (dMax A : ℝ)) := by
          calc (m n : ℝ) / expectedDMax (m n) n (p n)
              ≤ (m n : ℝ) / ((dMax A : ℝ) / C_d) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (div_pos hd_pos_r hCd_pos)
                  ((div_le_iff₀' hCd_pos).mpr hdA)
            _ = C_d * ((m n : ℝ) / (dMax A : ℝ)) := by field_simp [hCd_pos.ne', hd_pos_r.ne']
        have h1 : 2 * (K n : ℝ) ≤ C_hi * ((m n : ℝ) / (dMax A : ℝ)) := by
          have h2Cd : 2 * C_st * C_d ≤ C_hi := le_max_left _ _
          calc 2 * (K n : ℝ) ≤ 2 * (C_st * ((m n : ℝ) / expectedDMax (m n) n (p n))) := by
                linarith
            _ ≤ 2 * (C_st * (C_d * ((m n : ℝ) / (dMax A : ℝ)))) := by gcongr
            _ = (2 * C_st * C_d) * ((m n : ℝ) / (dMax A : ℝ)) := by ring
            _ ≤ C_hi * ((m n : ℝ) / (dMax A : ℝ)) := mul_le_mul_of_nonneg_right h2Cd (by positivity)
        have hofDiv : ENNReal.ofReal ((m n : ℝ) / (dMax A : ℝ)) =
            (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) := by
          rw [ENNReal.ofReal_div_of_pos hd_pos_r, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        calc valBGr A (K n) (π n) ≤ ENNReal.ofReal (2 * (K n : ℝ)) := hB
          _ ≤ ENNReal.ofReal (C_hi * ((m n : ℝ) / (dMax A : ℝ))) := ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal C_hi * ENNReal.ofReal ((m n : ℝ) / (dMax A : ℝ)) :=
              ENNReal.ofReal_mul hChi_pos.le
          _ = ENNReal.ofReal C_hi * ((m n : ℝ≥0∞) / (dMax A : ℝ≥0∞)) := by rw [hofDiv]
          _ ≤ ENNReal.ofReal C_hi * valIP A := mul_le_mul_right (div_dMax_le_valIP A) _
      have hE₂c : P.real E₂ᶜ ≤ 1 / (n : ℝ) := compl_dMax_le_measureReal hd_n
      change 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.real G
      exact measureReal_ge_one_sub_rpow_half_of_inter hsub htail_compl hE₂c
        (by linarith [hinv2_le_inv1, h2n_le_sqrt])

end BlockGreedyTheorems

/-! ### Section 3: Section 1 / Figure 1 Regime Equivalences & Witness Non-Vacuity -/

section RegimeGapCorollaries

private lemma eventually_exp_neg_rpow_le_inv_a {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-((n : ℝ) ^ η)) ≤ 1 / (n : ℝ) :=
  (eventually_exp_neg_mul_rpow_le_rpow_neg_a one_pos hη one_pos).mono fun n hn ↦ by
    by_cases hn0 : (n : ℝ) = 0
    · simp only [neg_one_mul] at hn; simpa [hn0] using hn
    · have h1 : (n : ℝ) ^ (-1 : ℝ) = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
      simpa [neg_one_mul, h1] using hn

/-- Sparse regime characterization (Section 1 & Figure 1, `m p ≪ log n`):
with high probability `valBGr ~ valIP ~ valLP ~ m / dMax ~ m / 𝔼[d_max]` (no integrality gap). -/
theorem holdsWHP_valBGr_valIP_valLP_theta_div_dMax_sparse
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hsparse : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)) :
    ∃ (K : ℕ → ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ (π : ∀ n : ℕ, Equiv.Perm (Fin n)),
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ * ((m n : ℝ) / expectedDMax (m n) n (p n))) ≤
            (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
          (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A ∧ valLP A ≤ valIP A ∧
          valIP A ≤ valBGr A (K n) (π n) ∧
          valBGr A (K n) (π n) ≤
            ENNReal.ofReal (c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n))) ∧
          valIP A ≤ ENNReal.ofReal (c₂ / c₁) * valLP A}) := by
  have hmp_le : ∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ 1 * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 16, hsparse.eventually_le_const one_pos] with n hn hle
    simpa using (div_le_iff₀ (log_pos_of_ge_sixteen_a hn)).mp hle
  let ε : ℝ := (1 - δ) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr h.δ_lt_one)
  obtain ⟨K, _, _, c₂, _, _, hc₂, _, hBGr⟩ :=
    exists_pos_measureReal_valBGr_le_div_expectedDMax h one_pos hmp_le hε
  obtain ⟨C_d, hCd, hd_ev⟩ := exists_pos_eventually_measureReal_mul_expectedDMax_lt_le_inv h
  refine ⟨K, 1 / C_d, c₂, one_div_pos.mpr hCd, hc₂, fun π ↦ ?_⟩
  rw [holdsWHP_def]
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, one_half_le_expectedDMax h,
    hBGr, hd_ev, eventually_exp_neg_rpow_le_inv_a hε, eventually_two_inv_le_rpow_neg_half_a] with
    n hn16 hm_pos hE_half hBGr_n hd_n hexp_inv h2n
  let P := bernoulliMatrixMeasure (m n) n (p n)
  let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧ valBGr A (K n) (π n) ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
      valBGr A (K n) (π n) ≤ ENNReal.ofReal (c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n)))}
  let E₂ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | (dMax A : ℝ) ≤ C_d * expectedDMax (m n) n (p n)}
  let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧
      ENNReal.ofReal ((1 / C_d) * ((m n : ℝ) / expectedDMax (m n) n (p n))) ≤
        (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
      (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A ∧ valLP A ≤ valIP A ∧
      valIP A ≤ valBGr A (K n) (π n) ∧
      valBGr A (K n) (π n) ≤
        ENNReal.ofReal (c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n))) ∧
      valIP A ≤ ENNReal.ofReal (c₂ / (1 / C_d)) * valLP A}
  have hsub : E₁ ∩ E₂ ⊆ G := fun A ⟨⟨hfeas, _, hBu⟩, hdA⟩ ↦ by
    have hd_pos : 0 < dMax A :=
      dMax_pos_of_isLPFeasible hm_pos (isIPFeasible_iff_isLPFeasible.mp hfeas)
    have hd_pos_r : (0 : ℝ) < (dMax A : ℝ) := Nat.cast_pos.mpr hd_pos
    have hE_pos : 0 < expectedDMax (m n) n (p n) := by linarith [hE_half]
    have h1 : (1 / C_d) * ((m n : ℝ) / expectedDMax (m n) n (p n)) ≤ (m n : ℝ) / (dMax A : ℝ) := by
      have h' : (m n : ℝ) / (C_d * expectedDMax (m n) n (p n)) ≤ (m n : ℝ) / (dMax A : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd_pos_r hdA
      exact h'.trans_eq' (by ring)
    have hof1 : ENNReal.ofReal ((1 / C_d) * ((m n : ℝ) / expectedDMax (m n) n (p n))) ≤
        (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) := by
      have hofDiv : ENNReal.ofReal ((m n : ℝ) / (dMax A : ℝ)) =
          (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos hd_pos_r, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_le_ofReal h1).trans_eq hofDiv
    have hgap : valIP A ≤ ENNReal.ofReal (c₂ / (1 / C_d)) * valLP A := by
      have hE_nn : 0 ≤ (m n : ℝ) / expectedDMax (m n) n (p n) := by positivity
      have heq : c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n)) =
          (c₂ / (1 / C_d)) * ((1 / C_d) * ((m n : ℝ) / expectedDMax (m n) n (p n))) := by
        field_simp [hCd.ne']
      have hval_le : valIP A ≤ ENNReal.ofReal (c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n))) :=
        (valIP_le_valBGr A (K n) (π n)).trans hBu
      calc valIP A ≤ ENNReal.ofReal (c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n))) := hval_le
        _ = ENNReal.ofReal (c₂ / (1 / C_d)) *
              ENNReal.ofReal ((1 / C_d) * ((m n : ℝ) / expectedDMax (m n) n (p n))) := by
            rw [heq, ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (c₂ / (1 / C_d)) * ((m n : ℝ≥0∞) / (dMax A : ℝ≥0∞)) :=
            mul_le_mul_right hof1 _
        _ ≤ ENNReal.ofReal (c₂ / (1 / C_d)) * valLP A :=
            mul_le_mul_right (div_dMax_le_valLP A) _
    exact ⟨hfeas, hof1, div_dMax_le_valLP A, valLP_le_valIP A, valIP_le_valBGr A (K n) (π n),
      hBu, hgap⟩
  have hE₁c : P.real E₁ᶜ ≤ 1 / (n : ℝ) :=
    compl_measureReal_le_inv_of_stretched (hBGr_n (π n)) hexp_inv
  have hE₂c : P.real E₂ᶜ ≤ 1 / (n : ℝ) := compl_dMax_le_measureReal hd_n
  change 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.real G
  exact measureReal_ge_one_sub_rpow_half_of_inter hsub hE₁c hE₂c (by linarith [h2n])

/-- Threshold regime characterization (Section 1 & Figure 1, `c₀ log n ≤ m p ≤ D log n`):
with high probability `valBGr ~ valIP ~ valLP ~ m / dMax ~ 1 / p`. -/
theorem holdsWHP_valBGr_valIP_valLP_theta_div_p_threshold
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ c₀ D : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hc₀ : 0 < c₀) (hD_pos : 0 < D)
    (hmp : ∀ᶠ n : ℕ in atTop,
      c₀ * Real.log (n : ℝ) ≤ (m n : ℝ) * (p n : ℝ) ∧
        (m n : ℝ) * (p n : ℝ) ≤ D * Real.log (n : ℝ)) :
    ∃ (K : ℕ → ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ (π : ∀ n : ℕ, Equiv.Perm (Fin n)),
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ / (p n : ℝ)) ≤ (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
          (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A ∧ valLP A ≤ valIP A ∧
          valIP A ≤ valBGr A (K n) (π n) ∧
          valBGr A (K n) (π n) ≤ ENNReal.ofReal (c₂ / (p n : ℝ))}) := by
  let ε : ℝ := (1 - δ) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr h.δ_lt_one)
  obtain ⟨K, _, _, c_hi, _, _, hc_hi, _, hBGr⟩ :=
    exists_pos_measureReal_valBGr_le_div_expectedDMax h hD_pos (hmp.mono fun _ hn ↦ hn.2) hε
  obtain ⟨C_d, hCd, hd_ev⟩ := exists_pos_eventually_measureReal_mul_expectedDMax_lt_le_inv h
  obtain ⟨C_E, hCE, hE_ev⟩ :=
    exists_pos_eventually_expectedDMax_le_mul_of_log_le hc₀ (hmp.mono fun _ hn ↦ hn.1)
  refine ⟨K, 1 / (C_d * C_E), c_hi, by positivity, hc_hi, fun π ↦ ?_⟩
  rw [holdsWHP_def]
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, h.eventually_p_pos, hE_ev, hBGr,
    hd_ev, eventually_exp_neg_rpow_le_inv_a hε, eventually_two_inv_le_rpow_neg_half_a] with
    n hn16 hm_pos hp_pos hE_ub hBGr_n hd_n hexp_inv h2n
  let P := bernoulliMatrixMeasure (m n) n (p n)
  let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧ valBGr A (K n) (π n) ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
      valBGr A (K n) (π n) ≤ ENNReal.ofReal (c_hi * ((m n : ℝ) / expectedDMax (m n) n (p n)))}
  let E₂ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | (dMax A : ℝ) ≤ C_d * expectedDMax (m n) n (p n)}
  let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧
      ENNReal.ofReal ((1 / (C_d * C_E)) / (p n : ℝ)) ≤ (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
      (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A ∧ valLP A ≤ valIP A ∧
      valIP A ≤ valBGr A (K n) (π n) ∧
      valBGr A (K n) (π n) ≤ ENNReal.ofReal (c_hi / (p n : ℝ))}
  have hn1 : 1 ≤ n := by omega
  have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos (Nat.cast_pos.mpr hm_pos) hp_pos
  have hE_ge_mp : (m n : ℝ) * (p n : ℝ) ≤ expectedDMax (m n) n (p n) :=
    mul_le_expectedDMax (m n) hn1 (p n)
  have hE_pos : 0 < expectedDMax (m n) n (p n) := hmp_pos.trans_le hE_ge_mp
  have hsub : E₁ ∩ E₂ ⊆ G := fun A ⟨⟨hfeas, _, hBu⟩, hdA⟩ ↦ by
    have hd_pos : 0 < dMax A :=
      dMax_pos_of_isLPFeasible hm_pos (isIPFeasible_iff_isLPFeasible.mp hfeas)
    have hd_pos_r : (0 : ℝ) < (dMax A : ℝ) := Nat.cast_pos.mpr hd_pos
    have hlb : (1 / (C_d * C_E)) / (p n : ℝ) ≤ (m n : ℝ) / (dMax A : ℝ) := by
      calc (1 / (C_d * C_E)) / (p n : ℝ)
          = (m n : ℝ) / (C_d * (C_E * ((m n : ℝ) * (p n : ℝ)))) := by
            field_simp [(Nat.cast_pos.mpr hm_pos).ne', hp_pos.ne', hCd.ne', hCE.ne']
        _ ≤ (m n : ℝ) / (C_d * expectedDMax (m n) n (p n)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hCd hE_pos)
              (mul_le_mul_of_nonneg_left hE_ub hCd.le)
        _ ≤ (m n : ℝ) / (dMax A : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd_pos_r hdA
    have hub : c_hi * ((m n : ℝ) / expectedDMax (m n) n (p n)) ≤ c_hi / (p n : ℝ) := by
      have hm_eq : (m n : ℝ) / ((m n : ℝ) * (p n : ℝ)) = 1 / (p n : ℝ) := by
        field_simp [(Nat.cast_pos.mpr hm_pos).ne', hp_pos.ne']
      calc c_hi * ((m n : ℝ) / expectedDMax (m n) n (p n))
          ≤ c_hi * ((m n : ℝ) / ((m n : ℝ) * (p n : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmp_pos hE_ge_mp) hc_hi.le
        _ = c_hi / (p n : ℝ) := by rw [hm_eq]; ring
    have hofDiv : ENNReal.ofReal ((m n : ℝ) / (dMax A : ℝ)) =
        (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos hd_pos_r, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    exact ⟨hfeas, (ENNReal.ofReal_le_ofReal hlb).trans_eq hofDiv, div_dMax_le_valLP A,
      valLP_le_valIP A, valIP_le_valBGr A (K n) (π n), hBu.trans (ENNReal.ofReal_le_ofReal hub)⟩
  have hE₁c : P.real E₁ᶜ ≤ 1 / (n : ℝ) :=
    compl_measureReal_le_inv_of_stretched (hBGr_n (π n)) hexp_inv
  have hE₂c : P.real E₂ᶜ ≤ 1 / (n : ℝ) := compl_dMax_le_measureReal hd_n
  change 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.real G
  exact measureReal_ge_one_sub_rpow_half_of_inter hsub hE₁c hE₂c (by linarith [h2n])

/-- Dense regime characterization (Section 1 & Figure 1, `m p / log n → ∞`):
with high probability `valBGr ~ valIP ~ (1 / p) log (m p / log n)` while `valLP ≤ 2 / p`. -/
theorem holdsWHP_valBGr_valIP_theta_div_p_mul_log_dense
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hdense : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    ∃ (K : ℕ → ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ (π : ∀ n : ℕ, Equiv.Perm (Fin n)),
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ * ((1 / (p n : ℝ)) *
            Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) ≤ valIP A ∧
          valIP A ≤ valBGr A (K n) (π n) ∧
          valBGr A (K n) (π n) ≤ ENNReal.ofReal (c₂ * ((1 / (p n : ℝ)) *
            Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) ∧
          valLP A ≤ ENNReal.ofReal (2 / (p n : ℝ))}) := by
  let ε : ℝ := (1 - δ) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr h.δ_lt_one)
  obtain ⟨K, _, _, c₂, _, _, hc₂, _, hBGr⟩ :=
    exists_pos_measureReal_valBGr_le_div_p_mul_log h hdense hε
  obtain ⟨c_lp, hclp, hLP⟩ := exists_pos_measureReal_valLP_le_two_div_p h
  have hIP := measureReal_valIP_ge_quarter_div_p_mul_log h hdense (D := 2) (by norm_num)
  refine ⟨K, 1 / 4, c₂, by norm_num, hc₂, fun π ↦ ?_⟩
  rw [holdsWHP_def]
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16, h.eventually_p_pos, hBGr, hLP, hIP,
    eventually_exp_neg_rpow_le_inv_a hε,
    eventually_exp_neg_mul_rpow_le_rpow_neg_a hclp (sub_pos.mpr h.δ_lt_one) two_pos,
    eventually_two_inv_le_rpow_neg_half_a] with
    n hn16 hp_pos hBGr_n hLP_n hIP_n hexp_inv hexp_lp h2n
  let P := bernoulliMatrixMeasure (m n) n (p n)
  let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧ valBGr A (K n) (π n) ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
      valBGr A (K n) (π n) ≤ ENNReal.ofReal (c₂ * ((1 / (p n : ℝ)) *
        Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))))}
  let E₂ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | valLP A ≤ ENNReal.ofReal (2 / (p n : ℝ))}
  let E₃ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | ENNReal.ofReal ((1 / (4 * (p n : ℝ))) *
      Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤ valIP A}
  let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧
      ENNReal.ofReal ((1 / 4 : ℝ) * ((1 / (p n : ℝ)) *
        Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) ≤ valIP A ∧
      valIP A ≤ valBGr A (K n) (π n) ∧
      valBGr A (K n) (π n) ≤ ENNReal.ofReal (c₂ * ((1 / (p n : ℝ)) *
        Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) ∧
      valLP A ≤ ENNReal.ofReal (2 / (p n : ℝ))}
  have hsub : E₁ ∩ (E₂ ∩ E₃) ⊆ G := fun A ⟨⟨hfeas, _, hBu⟩, hlp, hip⟩ ↦ by
    have heq : ((1 / 4 : ℝ) * ((1 / (p n : ℝ)) *
        Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) =
        (1 / (4 * (p n : ℝ))) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) := by ring
    exact ⟨hfeas, heq ▸ hip, valIP_le_valBGr A (K n) (π n), hBu, hlp⟩
  have hE₁c : P.real E₁ᶜ ≤ 1 / (n : ℝ) :=
    compl_measureReal_le_inv_of_stretched (hBGr_n (π n)) hexp_inv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hinv2_le : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    rw [Real.rpow_neg hn_pos.le, ← one_div, Real.rpow_two]
    exact one_div_le_one_div_of_le (by positivity) (by rw [sq]; nlinarith)
  have hE₂c : P.real E₂ᶜ ≤ 1 / (2 * (n : ℝ)) := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    linarith [hexp_lp]
  have hE₃c : P.real E₃ᶜ ≤ 1 / (2 * (n : ℝ)) := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    linarith [hIP_n]
  have hE₂₃c : P.real (E₂ ∩ E₃)ᶜ ≤ 1 / (n : ℝ) := by
    calc P.real (E₂ ∩ E₃)ᶜ = P.real (E₂ᶜ ∪ E₃ᶜ) := by rw [Set.compl_inter]
      _ ≤ P.real E₂ᶜ + P.real E₃ᶜ := measureReal_union_le _ _
      _ ≤ 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) := add_le_add hE₂c hE₃c
      _ = 1 / (n : ℝ) := by ring
  change 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.real G
  exact measureReal_ge_one_sub_rpow_half_of_inter hsub hE₁c hE₂₃c (by linarith [h2n])

/-- Non-vacuity instantiation on the sparse witness `(mSparseWitness, pQuarterWitness, 1 / 4)`. -/
theorem blockGreedy_witness_sparse :
    ∃ (K : ℕ → ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (mSparseWitness n) n (pQuarterWitness n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ * ((mSparseWitness n : ℝ) /
            expectedDMax (mSparseWitness n) n (pQuarterWitness n))) ≤
            (mSparseWitness n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
          valLP A ≤ valIP A ∧ valIP A ≤ valBGr A (K n) 1 ∧
          valBGr A (K n) 1 ≤ ENNReal.ofReal (c₂ * ((mSparseWitness n : ℝ) /
            expectedDMax (mSparseWitness n) n (pQuarterWitness n)))}) := by
  have hw := isBernoulliHSRegime_sparse_witness
  obtain ⟨K, c₁, c₂, hc₁, hc₂, hwhp⟩ :=
    holdsWHP_valBGr_valIP_valLP_theta_div_dMax_sparse hw.1 hw.2.2
  have hwhp1 := hwhp (fun _ ↦ 1)
  rw [holdsWHP_def] at hwhp1
  obtain ⟨c, hc, hev⟩ := hwhp1
  refine ⟨K, c₁, c₂, hc₁, hc₂, ?_⟩
  rw [holdsWHP_def]
  refine ⟨c, hc, hev.mono fun n hn ↦ hn.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  rintro A ⟨hfeas, h1, _, h3, h4, h5, _⟩
  exact ⟨hfeas, h1, h3, h4, h5⟩

/-- Non-vacuity instantiation on the threshold witness
`(mThresholdWitness, pQuarterWitness, 1 / 4)`. -/
theorem blockGreedy_witness_threshold :
    ∃ (K : ℕ → ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (mThresholdWitness n) n (pQuarterWitness n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ / (pQuarterWitness n : ℝ)) ≤
            (mThresholdWitness n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
          valLP A ≤ valIP A ∧ valIP A ≤ valBGr A (K n) 1 ∧
          valBGr A (K n) 1 ≤ ENNReal.ofReal (c₂ / (pQuarterWitness n : ℝ))}) := by
  have hw := isBernoulliHSRegime_threshold_witness
  obtain ⟨K, c₁, c₂, hc₁, hc₂, hwhp⟩ :=
    holdsWHP_valBGr_valIP_valLP_theta_div_p_threshold hw.1 one_pos two_pos
      (hw.2.2.mono fun _ hn ↦ ⟨by linarith [hn.1], hn.2⟩)
  have hwhp1 := hwhp (fun _ ↦ 1)
  rw [holdsWHP_def] at hwhp1
  obtain ⟨c, hc, hev⟩ := hwhp1
  refine ⟨K, c₁, c₂, hc₁, hc₂, ?_⟩
  rw [holdsWHP_def]
  refine ⟨c, hc, hev.mono fun n hn ↦ hn.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  rintro A ⟨hfeas, h1, _, h3, h4, h5⟩
  exact ⟨hfeas, h1, h3, h4, h5⟩

/-- Non-vacuity instantiation on the dense witness `(mDenseWitness, pQuarterWitness, 1 / 4)`. -/
theorem blockGreedy_witness_dense :
    ∃ (K : ℕ → ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (mDenseWitness n) n (pQuarterWitness n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ * ((1 / (pQuarterWitness n : ℝ)) *
            Real.log ((mDenseWitness n : ℝ) * (pQuarterWitness n : ℝ) / Real.log (n : ℝ)))) ≤
            valIP A ∧
          valIP A ≤ valBGr A (K n) 1 ∧
          valBGr A (K n) 1 ≤ ENNReal.ofReal (c₂ * ((1 / (pQuarterWitness n : ℝ)) *
            Real.log ((mDenseWitness n : ℝ) * (pQuarterWitness n : ℝ) / Real.log (n : ℝ)))) ∧
          valLP A ≤ ENNReal.ofReal (2 / (pQuarterWitness n : ℝ))}) := by
  have hw := isBernoulliHSRegime_dense_witness
  obtain ⟨K, c₁, c₂, hc₁, hc₂, hwhp⟩ := holdsWHP_valBGr_valIP_theta_div_p_mul_log_dense hw.1 hw.2.2
  exact ⟨K, c₁, c₂, hc₁, hc₂, hwhp (fun _ ↦ 1)⟩

end RegimeGapCorollaries

end Papers.arxiv_2305_05565
