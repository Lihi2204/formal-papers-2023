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
import Papers.arxiv_2305_05565.BlockGreedyAnalysis
import Papers.arxiv_2305_05565.BlockGreedyCore
import Papers.arxiv_2305_05565.BlockGreedyDenseSchedules
import Papers.arxiv_2305_05565.BlockGreedySchedules
import Papers.arxiv_2305_05565.DegreeRemarks
import Papers.arxiv_2305_05565.FirstMoment
import Papers.arxiv_2305_05565.MaxDegree
import Papers.arxiv_2305_05565.PermutationCoupling
import Papers.arxiv_2305_05565.ProgramBounds

/-!
# Lovász's `Greedy` Algorithm: `J`-Copy Reduction, Asymptotic Guarantees, and Conjectures

Formalization of Section 5 (`\label{thm:greedy}` and its `δ < 1/2` reduction from `BlockGreedy`),
Section 1 regime equivalences for `valGr`, non-vacuity witness instantiations, and the three
Section 6 open conjectures (`VerySparseConjecture`, `SparseConjecture`, `DenseConjecture`) in
`arXiv:2305.05565v1`, proved under standard Lean axioms:

- **Core `J`-copy de-randomization (`measureReal_valGr_le_two_mul_of_schedule`)**: whenever
  `IsBernoulliHSRegime m p δ` with `δ < 1 / 2`, instantiating `measureReal_valGr_gt_le_of_valBGr`
  with `J = ⌈exp (√n)⌉₊` independent permutations and `ε' = (1 / 2 - δ) / 6` upgrades any
  `BlockGreedy` schedule `(K, f)` to `1 - exp (-√n) ≤ ℙ(IsIPFeasible A ∧ valGr A ≤ 2 K)`.
- **Repaired `\label{thm:greedy}` (`exists_pos_measureReal_valGr_unified`)**: separates the
  stretched-exponential `1 - exp (-√n)` upper tail for `valGr ≤ 2 K` (which holds across all
  regimes with `δ < 1 / 2`, paired with `exists_pos_measureReal_valGr_le_div_expectedDMax` and
  `exists_pos_measureReal_valGr_le_div_p_mul_log`) from the polynomial `HoldsWHP` equivalence
  `valIP ≤ valGr ≤ C_hi * valIP` (since `GreedyCounterexample.lean` shows `1 - exp (-√n)` fails
  for `valGr ≤ C * valIP` in dense regimes).
- **Regime scaling corollaries & non-vacuity**: `holdsWHP_valGr_valIP_valLP_theta_div_dMax_sparse`,
  `holdsWHP_valGr_valIP_valLP_theta_div_p_threshold`,
  `holdsWHP_valGr_valIP_theta_div_p_mul_log_dense`, and witness checks on `mSparseWitness`,
  `mThresholdWitness`, and `mDenseWitness` with `pQuarterWitness`.
- **Section 6 open conjectures**: `VerySparseConjecture`, `SparseConjecture`, and
  `DenseConjecture` (`main.tex:850-869`).

## Main declarations

- `Papers.arxiv_2305_05565.exists_pos_measureReal_valGr_unified`
- `Papers.arxiv_2305_05565.exists_pos_measureReal_valGr_le_div_expectedDMax`
- `Papers.arxiv_2305_05565.exists_pos_measureReal_valGr_le_div_p_mul_log`
- `Papers.arxiv_2305_05565.holdsWHP_valGr_valIP_valLP_theta_div_dMax_sparse`
- `Papers.arxiv_2305_05565.holdsWHP_valGr_valIP_valLP_theta_div_p_threshold`
- `Papers.arxiv_2305_05565.holdsWHP_valGr_valIP_theta_div_p_mul_log_dense`
- `Papers.arxiv_2305_05565.greedy_witness_sparse`,
  `Papers.arxiv_2305_05565.greedy_witness_threshold`,
  `Papers.arxiv_2305_05565.greedy_witness_dense`
- `Papers.arxiv_2305_05565.VerySparseConjecture`,
  `Papers.arxiv_2305_05565.SparseConjecture`,
  `Papers.arxiv_2305_05565.DenseConjecture`

## Source correspondence & errata

- `arXiv:2305.05565v1`, Section 1 (`main.tex:141`), Section 5 (`\label{thm:greedy}`,
  `main.tex:713-788`, Remark `main.tex:790-792`), and Section 6 (`main.tex:850-869`).
- Erratum in `\label{thm:greedy}` (`main.tex:713-718`): `1 - exp (-√n)` holds for `valGr ≤ 2 K`
  (and hence `valGr ≲ (1 / p) log (m p / log n)` in dense regimes or `valGr ≲ m / 𝔼[d_max]` in
  sparse/threshold regimes), whereas `valGr ≤ C * valIP` fails at rate `1 - exp (-√n)` in dense
  regimes (see `GreedyCounterexample.lean`) and instead holds at polynomial `HoldsWHP` rate.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Analytic Helpers and Core `J`-Copy `Greedy` Reduction -/

section CoreGreedyReduction

private lemma one_le_log_of_ge_sixteen_g {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma log_pos_of_ge_sixteen_g {n : ℕ} (hn : 16 ≤ n) : 0 < Real.log (n : ℝ) :=
  lt_of_lt_of_le one_pos (one_le_log_of_ge_sixteen_g hn)

private lemma log_le_rpow_div_g {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hη, mul_comm]
  linarith

private lemma eventually_log_mul_rpow_le_rpow_g {A C η : ℝ} (hA : 0 < A) (hC : 0 < C)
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
    linarith [mul_le_mul_of_nonneg_left (log_le_rpow_div_g hn_pos hθ) hC.le,
      show C * ((n : ℝ) ^ θ / θ) = (C / θ) * (n : ℝ) ^ θ by ring]
  have habs : Real.log A ≤ |Real.log A| := le_abs_self (Real.log A)
  nlinarith [abs_nonneg (Real.log A), div_pos hC hθ]

private lemma eventually_const_mul_log_le_rpow_g {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, A * Real.log (n : ℝ) ≤ (n : ℝ) ^ η := by
  let θ : ℝ := η / 2
  have hθ : 0 < θ := half_pos hη
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hrpow_top.eventually_ge_atTop (A / θ)] with n hn1 hu
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ θ / θ := log_le_rpow_div_g hn_pos hθ
  have hsq : (n : ℝ) ^ θ * (n : ℝ) ^ θ = (n : ℝ) ^ η := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp [θ]; ring
  calc A * Real.log (n : ℝ) ≤ A * ((n : ℝ) ^ θ / θ) := mul_le_mul_of_nonneg_left hlog hA.le
    _ = (A / θ) * (n : ℝ) ^ θ := by ring
    _ ≤ (n : ℝ) ^ θ * (n : ℝ) ^ θ := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (n : ℝ) ^ η := hsq

private lemma eventually_exp_neg_mul_rpow_le_rpow_neg_g {c η r : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-c * (n : ℝ) ^ η) ≤ (n : ℝ) ^ (-r) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_log_mul_rpow_le_rpow_g one_pos (div_pos hr hc) hη] with n hn1 hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [one_mul, Real.log_rpow hn_pos, div_mul_eq_mul_div, div_le_iff₀ hc] at hlog
  rw [Real.rpow_def_of_pos hn_pos (-r)]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma eventually_exp_neg_sqrt_le_rpow_neg_g {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-Real.sqrt (n : ℝ)) ≤ (n : ℝ) ^ (-r) :=
  (eventually_exp_neg_mul_rpow_le_rpow_neg_g one_pos (by norm_num : (0 : ℝ) < 1 / 2) hr).mono
    fun n hn ↦ by simpa [Real.sqrt_eq_rpow] using hn

private lemma eventually_two_inv_le_rpow_neg_half_g :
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

private lemma measureReal_ge_one_sub_rpow_half_of_inter_g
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

private lemma compl_dMax_le_measureReal_g {m n : ℕ} {p : unitInterval} {C_d : ℝ}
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

private lemma compl_measureReal_le_inv_of_sqrt {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω}
    {n : ℕ} (hS : 1 - Real.exp (-Real.sqrt (n : ℝ)) ≤ P.real S)
    (hexp : Real.exp (-Real.sqrt (n : ℝ)) ≤ 1 / (n : ℝ)) :
    P.real Sᶜ ≤ 1 / (n : ℝ) := by
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith

private lemma isIPFeasible_of_valGr_le_ofReal {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (Fin 2)} {b : ℝ}
    (h : valGr A ≤ ENNReal.ofReal b) : IsIPFeasible A := by
  by_contra hnot
  have htop : valGr A = ⊤ := by simp [valGr_def, hnot]
  exact (h.trans_lt ENNReal.ofReal_lt_top).ne htop

private theorem measureReal_valGr_le_two_mul_of_schedule
    {m K : ℕ → ℕ} {p : ℕ → unitInterval} {f : ℕ → ℕ → ℕ} {δ C_ub : ℝ}
    (h : IsBernoulliHSRegime m p δ) (hδ_half : δ < 1 / 2)
    (hK_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ K n)
    (hK_ub : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ))
    (hrem : ∀ᶠ n : ℕ in atTop, m n - ∑ t ∈ Finset.range (K n), f n t ≤ K n)
    (hprob : ∀ᶠ n : ℕ in atTop, ∀ t < K n,
      (n : ℝ) ^ (-((1 / 2 - δ) / 6)) ≤
        Bin(m n - ∑ s ∈ Finset.range t, f n s, p n).real (Set.Ici (f n t))) :
    ∀ᶠ n : ℕ in atTop,
      1 - Real.exp (-Real.sqrt (n : ℝ)) ≤
        (bernoulliMatrixMeasure (m n) n (p n)).real
          {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ))} := by
  let ε' : ℝ := (1 / 2 - δ) / 6
  have hδ1 : 0 < 1 - δ := sub_pos.mpr h.δ_lt_one
  have hδ_half_pos : 0 < 1 / 2 - δ := sub_pos.mpr hδ_half
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith
  have hε'1 : ε' < (1 - δ) / 2 := by dsimp [ε']; linarith
  have htail := measureReal_valBGr_gt_two_mul_le_exp_of_targets h hε'0 hε'1
    hK_ge hK_ub hrem hprob
  let θ : ℝ := (1 / 2 - δ) / 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hΔ_eq : 1 - δ - 3 * ε' = 1 / 2 + θ := by dsimp [ε', θ]; ring
  have hCub_pos : 0 < max C_ub 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlog_bd :=
    eventually_const_mul_log_le_rpow_g (by positivity : 0 < 8 * max C_ub 1) hδ_half_pos
  have hrpow_θ : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 256, hK_ge, hK_ub, htail, hlog_bd,
    hrpow_θ.eventually_ge_atTop 3] with n hn256 hKn_ge hKn_ub htail_n hlog_n hθ_n
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hsqrt_ge16 : (16 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h16 : (16 : ℝ) = Real.sqrt ((256 : ℕ) : ℝ) := by
      rw [show ((256 : ℕ) : ℝ) = (16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h16.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast hn256))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    nlinarith
  have h8K_le_sqrt : 8 * (K n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : 8 * (C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ)) ≤
        (8 * max C_ub 1 * Real.log (n : ℝ)) * (n : ℝ) ^ δ := by
      have hle : C_ub ≤ max C_ub 1 := le_max_left _ _
      calc 8 * (C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ))
          ≤ 8 * (max C_ub 1 * (n : ℝ) ^ δ * Real.log (n : ℝ)) := by gcongr
        _ = (8 * max C_ub 1 * Real.log (n : ℝ)) * (n : ℝ) ^ δ := by ring
    have h2 : (8 * max C_ub 1 * Real.log (n : ℝ)) * (n : ℝ) ^ δ ≤
        (n : ℝ) ^ (1 / 2 - δ) * (n : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_right hlog_n (by positivity)
    have h3 : (n : ℝ) ^ (1 / 2 - δ) * (n : ℝ) ^ δ = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, ← hsqrt_eq]
    linarith
  have h2K_le_half : 2 * (K n : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by linarith
  have h4Kn : 4 * K n ≤ n := by
    have h4r : 4 * (K n : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h4r
  let J : ℕ := ⌈Real.exp (Real.sqrt (n : ℝ))⌉₊
  have hJ_ge1 : 1 ≤ J := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hJ_ge_exp : Real.exp (Real.sqrt (n : ℝ)) ≤ (J : ℝ) := Nat.le_ceil _
  have hJ_le_two_exp : (J : ℝ) ≤ 2 * Real.exp (Real.sqrt (n : ℝ)) := by
    have h1 := (Nat.ceil_lt_add_one (Real.exp_pos (Real.sqrt (n : ℝ))).le).le
    have h2 : (1 : ℝ) ≤ Real.exp (Real.sqrt (n : ℝ)) := Real.one_le_exp (Real.sqrt_nonneg _)
    change (J : ℝ) ≤ Real.exp (Real.sqrt (n : ℝ)) + 1 at h1
    linarith
  let P := bernoulliMatrixMeasure (m n) n (p n)
  have hBGr_tail : ∀ π : Equiv.Perm (Fin n),
      P.real {A | ENNReal.ofReal (2 * (K n : ℝ)) < valBGr A (K n) π} ≤
        Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) := fun π ↦ by
    have hceq : {A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
          ENNReal.ofReal (2 * (K n : ℝ)) < valBGr A (K n) π} =
        {A | valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))}ᶜ := by
      ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hceq, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    linarith [htail_n π]
  have hGr_bound := measureReal_valGr_gt_le_of_valBGr hKn_ge h4Kn hJ_ge1
    (ENNReal.ofReal_lt_top (r := 2 * (K n : ℝ))) hBGr_tail
  have hterm1 : (J : ℝ) * Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) ≤
      (1 / 2 : ℝ) * Real.exp (-Real.sqrt (n : ℝ)) := by
    have hlog4_le : Real.log 4 ≤ Real.sqrt (n : ℝ) := by
      have h4_le_e4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      have hlog4 : Real.log 4 ≤ 4 :=
        (Real.log_le_log (by norm_num) h4_le_e4).trans_eq (Real.log_exp 4)
      linarith
    have hΔ_lb : 2 * Real.sqrt (n : ℝ) + Real.log 4 ≤ (n : ℝ) ^ (1 - δ - 3 * ε') := by
      have hmul_eq : (n : ℝ) ^ (1 - δ - 3 * ε') = Real.sqrt (n : ℝ) * (n : ℝ) ^ θ := by
        rw [hΔ_eq, Real.rpow_add hn_pos, hsqrt_eq]
      rw [hmul_eq]; nlinarith
    have hexp_neg4 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    calc (J : ℝ) * Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε')))
        ≤ (2 * Real.exp (Real.sqrt (n : ℝ))) *
            Real.exp (-(2 * Real.sqrt (n : ℝ) + Real.log 4)) :=
          mul_le_mul hJ_le_two_exp (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_nonneg _) (by positivity)
      _ = (2 * Real.exp (-Real.log 4)) * Real.exp (-Real.sqrt (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, show Real.sqrt (n : ℝ) + -(2 * Real.sqrt (n : ℝ) +
            Real.log 4) = -Real.log 4 + (-Real.sqrt (n : ℝ)) by ring, Real.exp_add]; ring
      _ = (1 / 2 : ℝ) * Real.exp (-Real.sqrt (n : ℝ)) := by rw [hexp_neg4]; norm_num
  have hterm2 : Real.exp (-((J : ℝ) * Real.exp (-2 * (K n : ℝ)))) ≤
      (1 / 2 : ℝ) * Real.exp (-Real.sqrt (n : ℝ)) := by
    have hJ_prod : Real.exp ((1 / 2 : ℝ) * Real.sqrt (n : ℝ)) ≤
        (J : ℝ) * Real.exp (-2 * (K n : ℝ)) := by
      have hexp_eq : Real.exp ((1 / 2 : ℝ) * Real.sqrt (n : ℝ)) =
          Real.exp (Real.sqrt (n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq]
      exact mul_le_mul hJ_ge_exp (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_nonneg _) (Nat.cast_nonneg J)
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h2_le_e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact (Real.log_le_log two_pos h2_le_e1).trans_eq (Real.log_exp 1)
    have hexp_half_lb : Real.sqrt (n : ℝ) + Real.log 2 ≤
        Real.exp ((1 / 2 : ℝ) * Real.sqrt (n : ℝ)) := by
      have h1 : 1 + Real.sqrt (n : ℝ) / 4 ≤ Real.exp (Real.sqrt (n : ℝ) / 4) :=
        by linarith [Real.add_one_le_exp (Real.sqrt (n : ℝ) / 4)]
      have hsq : (1 + Real.sqrt (n : ℝ) / 4) * (1 + Real.sqrt (n : ℝ) / 4) ≤
          Real.exp ((1 / 2 : ℝ) * Real.sqrt (n : ℝ)) := by
        have hmul := mul_le_mul h1 h1 (by positivity) (Real.exp_nonneg _)
        rw [← Real.exp_add, show Real.sqrt (n : ℝ) / 4 + Real.sqrt (n : ℝ) / 4 =
          (1 / 2 : ℝ) * Real.sqrt (n : ℝ) by ring] at hmul
        exact hmul
      nlinarith
    have hexp_neg2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    calc Real.exp (-((J : ℝ) * Real.exp (-2 * (K n : ℝ))))
        ≤ Real.exp (-(Real.sqrt (n : ℝ) + Real.log 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-Real.log 2) * Real.exp (-Real.sqrt (n : ℝ)) := by
          rw [neg_add, Real.exp_add, mul_comm]
      _ = (1 / 2 : ℝ) * Real.exp (-Real.sqrt (n : ℝ)) := by rw [hexp_neg2]
  have hG_compl : ({A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
        IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ))})ᶜ =
      {A | ENNReal.ofReal (2 * (K n : ℝ)) < valGr A} := by
    ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine ⟨fun hnot ↦ not_le.mp fun hle ↦ hnot ⟨isIPFeasible_of_valGr_le_ofReal hle, hle⟩,
      fun hlt hmem ↦ hlt.not_ge hmem.2⟩
  have hcompl_le : P.real ({A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
        IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ))})ᶜ ≤
      Real.exp (-Real.sqrt (n : ℝ)) := by
    have hterm2' : Real.exp (-(J : ℝ) * Real.exp (-2 * (K n : ℝ))) ≤
        (1 / 2 : ℝ) * Real.exp (-Real.sqrt (n : ℝ)) := by
      rw [neg_mul]; exact hterm2
    rw [hG_compl]; exact hGr_bound.trans (by linarith)
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hcompl_le
  linarith

private theorem holdsWHP_valGr_ratio_of_schedule
    {m K : ℕ → ℕ} {p : ℕ → unitInterval} {δ C₂ : ℝ}
    (h : IsBernoulliHSRegime m p δ) (hC₂ : 0 < C₂)
    (hK_sp : ∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ 2 * Real.log (n : ℝ) →
      (K n : ℝ) ≤ C₂ * ((m n : ℝ) / expectedDMax (m n) n (p n)))
    (hK_dn : ∀ᶠ n : ℕ in atTop, 2 * Real.log (n : ℝ) < (m n : ℝ) * (p n : ℝ) →
      (K n : ℝ) ≤ C₂ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))))
    (htail : ∀ᶠ n : ℕ in atTop, 1 - Real.exp (-Real.sqrt (n : ℝ)) ≤
      (bernoulliMatrixMeasure (m n) n (p n)).real
        {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ))}) :
    ∃ C_hi > (0 : ℝ),
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
        (fun _ ↦ {A | IsIPFeasible A ∧ valIP A ≤ valGr A ∧
          valGr A ≤ ENNReal.ofReal C_hi * valIP A}) := by
  obtain ⟨C_d, hCd_pos, hd_ev⟩ := exists_pos_eventually_measureReal_mul_expectedDMax_lt_le_inv h
  have hd_val := eventually_measureReal_valIP_ge_quarter_div_p_mul_log_cond h
  let C_E2 : ℝ := 1 / 2 + (Real.exp 1 - 1)
  have hCE2_pos : 0 < C_E2 := by dsimp only [C_E2]; linarith [Real.add_one_le_exp (1 : ℝ)]
  let C_st : ℝ := max 1 (16 * C_E2) * C₂
  let C_hi : ℝ := max (2 * C_st * C_d) (8 * C₂)
  have hCst_pos : 0 < C_st := mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) hC₂
  have hChi_pos : 0 < C_hi := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_hi, hChi_pos, ?_⟩
  rw [holdsWHP_def]
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, h.eventually_p_pos,
    one_half_le_expectedDMax h, hK_sp, hK_dn, htail, hd_ev, hd_val,
    eventually_exp_neg_sqrt_le_rpow_neg_g two_pos, eventually_two_inv_le_rpow_neg_half_g] with
    n hn16 hm_pos hp_pos hE_half hKsp_n hKdn_n htail_n hd_n hval_n hexp_n h2n_le_sqrt
  let P := bernoulliMatrixMeasure (m n) n (p n)
  have hn1 : 1 ≤ n := by omega
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_sixteen_g hn16
  have htail_compl : P.real
      ({A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ))})ᶜ ≤
      (n : ℝ) ^ (-2 : ℝ) := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith
  have hinv2_le_inv1 : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / (n : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, ← one_div, Real.rpow_two]
    exact one_div_le_one_div_of_le hn_pos (by nlinarith [h1n])
  by_cases hR : Real.exp 16 ≤ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)
  · have h2log : 2 * Real.log (n : ℝ) < (m n : ℝ) * (p n : ℝ) := by
      have h2_lt : (2 : ℝ) < Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
      exact (lt_div_iff₀ hlog_pos).mp (h2_lt.trans_le hR)
    have hK_ub := hKdn_n h2log
    let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
      {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ))}
    let E₂ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
      {A | ENNReal.ofReal ((1 / (4 * (p n : ℝ))) *
        Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤ valIP A}
    let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
      {A | IsIPFeasible A ∧ valIP A ≤ valGr A ∧ valGr A ≤ ENNReal.ofReal C_hi * valIP A}
    have hsub : E₁ ∩ E₂ ⊆ G := fun A ⟨⟨hfeas, hB⟩, hI⟩ ↦ by
      refine ⟨hfeas, valIP_le_valGr A, ?_⟩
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
      calc valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ)) := hB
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
    exact measureReal_ge_one_sub_rpow_half_of_inter_g hsub htail_compl hE₂c
      (by linarith [hinv2_le_inv1, h2n_le_sqrt])
  · push Not at hR
    have hmp_le_e16 : (m n : ℝ) * (p n : ℝ) ≤ Real.exp 16 * Real.log (n : ℝ) :=
      (div_lt_iff₀ hlog_pos).mp hR |>.le
    have hK_ub : (K n : ℝ) ≤ C_st * ((m n : ℝ) / expectedDMax (m n) n (p n)) := by
      by_cases h2log : (m n : ℝ) * (p n : ℝ) ≤ 2 * Real.log (n : ℝ)
      · exact (hKsp_n h2log).trans (mul_le_mul_of_nonneg_right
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
              hKdn_n hgt
          _ ≤ C₂ * ((1 / (p n : ℝ)) * 16) := by gcongr
          _ ≤ C₂ * (C_E2 * ((m n : ℝ) / expectedDMax (m n) n (p n)) * 16) := by gcongr
          _ = (16 * C_E2 * C₂) * ((m n : ℝ) / expectedDMax (m n) n (p n)) := by ring
          _ ≤ C_st * ((m n : ℝ) / expectedDMax (m n) n (p n)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hC₂.le)
                (div_nonneg (Nat.cast_nonneg _) (expectedDMax_nonneg _ _ _))
    let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
      {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ))}
    let E₂ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
      {A | (dMax A : ℝ) ≤ C_d * expectedDMax (m n) n (p n)}
    let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
      {A | IsIPFeasible A ∧ valIP A ≤ valGr A ∧ valGr A ≤ ENNReal.ofReal C_hi * valIP A}
    have hsub : E₁ ∩ E₂ ⊆ G := fun A ⟨⟨hfeas, hB⟩, hdA⟩ ↦ by
      refine ⟨hfeas, valIP_le_valGr A, ?_⟩
      have hd_pos : 0 < dMax A :=
        dMax_pos_of_isLPFeasible hm_pos (isIPFeasible_iff_isLPFeasible.mp hfeas)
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
      calc valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ)) := hB
        _ ≤ ENNReal.ofReal (C_hi * ((m n : ℝ) / (dMax A : ℝ))) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal C_hi * ENNReal.ofReal ((m n : ℝ) / (dMax A : ℝ)) :=
            ENNReal.ofReal_mul hChi_pos.le
        _ = ENNReal.ofReal C_hi * ((m n : ℝ≥0∞) / (dMax A : ℝ≥0∞)) := by rw [hofDiv]
        _ ≤ ENNReal.ofReal C_hi * valIP A := mul_le_mul_right (div_dMax_le_valIP A) _
    have hE₂c : P.real E₂ᶜ ≤ 1 / (n : ℝ) := compl_dMax_le_measureReal_g hd_n
    change 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.real G
    exact measureReal_ge_one_sub_rpow_half_of_inter_g hsub htail_compl hE₂c
      (by linarith [hinv2_le_inv1, h2n_le_sqrt])

end CoreGreedyReduction

/-! ### Section 2: Repaired `\label{thm:greedy}` and Section 1 Regime Corollaries -/

section GreedyTheorems

/-- Repaired `\label{thm:greedy}` (`arXiv:2305.05565v1`, Section 5) under
`IsBernoulliHSRegime m p δ` with `δ < 1 / 2`: there exist an optimal schedule `K` and constants
`C_lo, C_mid, C_hi > 0` such that (1) `K` matches `m / 𝔼[d_max]` when `m p ≤ 2 log n` and
`(1 / p) log (m p / log n)` when `2 log n < m p`, (2) `ℙ(IsIPFeasible A ∧ valGr A ≤ 2 K n) ≥
1 - exp (-√n)` eventually, and (3) `valIP A ≤ valGr A ≤ C_hi * valIP A` holds at polynomial
`HoldsWHP` rate (the fastest valid rate across dense regimes, where `GreedyCounterexample.lean`
refutes `1 - exp (-√n)`). -/
theorem exists_pos_measureReal_valGr_unified
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hδ_half : δ < 1 / 2) :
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
      (∀ᶠ n : ℕ in atTop,
        1 - Real.exp (-Real.sqrt (n : ℝ)) ≤
          (bernoulliMatrixMeasure (m n) n (p n)).real
            {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ))}) ∧
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
        (fun _ ↦ {A | IsIPFeasible A ∧ valIP A ≤ valGr A ∧
          valGr A ≤ ENNReal.ofReal C_hi * valIP A}) := by
  let ε' : ℝ := (1 / 2 - δ) / 6
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith [sub_pos.mpr hδ_half]
  obtain ⟨K, f, C₁, C₂, C_ub, hC₁, hC₂, _, hsched⟩ := exists_blockGreedy_schedule_unified h hε'0
  have htail := measureReal_valGr_le_two_mul_of_schedule (C_ub := C_ub) h hδ_half
    (hsched.mono fun _ hn ↦ hn.1)
    (hsched.mono fun _ hn ↦ hn.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.1)
  obtain ⟨C_hi, hChi, hwhp⟩ := holdsWHP_valGr_ratio_of_schedule h hC₂
    (hsched.mono fun _ hn hle ↦ (hn.2.2.2.2.1 hle).2)
    (hsched.mono fun _ hn hgt ↦ (hn.2.2.2.2.2 hgt).2)
    htail
  exact ⟨K, C₁, C₂, C_hi, hC₁, hC₂, hChi,
    hsched.mono fun _ hn ↦ ⟨hn.2.2.2.2.1, hn.2.2.2.2.2⟩, htail, hwhp⟩

/-- Stretched-exponential `Greedy` upper bound in the sparse and threshold regimes (`δ < 1 / 2`,
`m p ≤ D * log n`): `1 - exp (-√n) ≤ ℙ(IsIPFeasible A ∧ valGr A ≤ C_hi * (m / 𝔼[d_max]))`. -/
theorem exists_pos_measureReal_valGr_le_div_expectedDMax
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ D : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hδ_half : δ < 1 / 2) (hD_pos : 0 < D)
    (hD : ∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ D * Real.log (n : ℝ)) :
    ∃ (K : ℕ → ℕ) (C_lo C_mid C_hi : ℝ),
      0 < C_lo ∧ 0 < C_mid ∧ 0 < C_hi ∧
      (∀ᶠ n : ℕ in atTop,
        C_lo * ((m n : ℝ) / expectedDMax (m n) n (p n)) ≤ (K n : ℝ) ∧
        (K n : ℝ) ≤ C_mid * ((m n : ℝ) / expectedDMax (m n) n (p n))) ∧
      ∀ᶠ n : ℕ in atTop,
        1 - Real.exp (-Real.sqrt (n : ℝ)) ≤
          (bernoulliMatrixMeasure (m n) n (p n)).real
            {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
              valGr A ≤ ENNReal.ofReal (C_hi * ((m n : ℝ) / expectedDMax (m n) n (p n)))} := by
  let ε' : ℝ := (1 / 2 - δ) / 6
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith [sub_pos.mpr hδ_half]
  obtain ⟨K, f, C₁, C₂, C_ub, hC₁, hC₂, _, hsched⟩ :=
    exists_blockGreedy_schedule_le_log h hD_pos hD hε'0
  have htail := measureReal_valGr_le_two_mul_of_schedule (C_ub := C_ub) h hδ_half
    (hsched.mono fun _ hn ↦ hn.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.2.2)
  refine ⟨K, C₁, C₂, 2 * C₂, hC₁, hC₂, by positivity,
    hsched.mono fun _ hn ↦ ⟨hn.2.1, hn.2.2.1⟩, ?_⟩
  filter_upwards [htail, hsched] with n htail_n hsch_n
  refine htail_n.trans (measureReal_mono (fun A ⟨hfeas, hval⟩ ↦ ?_) (measure_ne_top _ _))
  refine ⟨hfeas, hval, hval.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  calc 2 * (K n : ℝ) ≤ 2 * (C₂ * ((m n : ℝ) / expectedDMax (m n) n (p n))) := by
        linarith [hsch_n.2.2.1]
    _ = 2 * C₂ * ((m n : ℝ) / expectedDMax (m n) n (p n)) := by ring

/-- Stretched-exponential `Greedy` upper bound in the dense regime (`δ < 1 / 2`,
`m p / log n → ∞`): `1 - exp (-√n) ≤ ℙ(IsIPFeasible A ∧ valGr A ≤ C_hi * (1/p) log(mp/log n))`. -/
theorem exists_pos_measureReal_valGr_le_div_p_mul_log
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hδ_half : δ < 1 / 2)
    (hdense : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    ∃ (K : ℕ → ℕ) (C_lo C_mid C_hi : ℝ),
      0 < C_lo ∧ 0 < C_mid ∧ 0 < C_hi ∧
      (∀ᶠ n : ℕ in atTop,
        C_lo * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤
          (K n : ℝ) ∧
        (K n : ℝ) ≤
          C_mid * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) ∧
      ∀ᶠ n : ℕ in atTop,
        1 - Real.exp (-Real.sqrt (n : ℝ)) ≤
          (bernoulliMatrixMeasure (m n) n (p n)).real
            {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
              valGr A ≤ ENNReal.ofReal (C_hi * ((1 / (p n : ℝ)) *
                Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))))} := by
  let ε' : ℝ := (1 / 2 - δ) / 6
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith [sub_pos.mpr hδ_half]
  obtain ⟨K, f, C₁, C₂, C_ub, hC₁, hC₂, _, hsched⟩ :=
    exists_blockGreedy_schedule_gt_two_log h hdense hε'0
  have htail := measureReal_valGr_le_two_mul_of_schedule (C_ub := C_ub) h hδ_half
    (hsched.mono fun _ hn ↦ hn.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.2.1)
    (hsched.mono fun _ hn ↦ hn.2.2.2.2.2)
  refine ⟨K, C₁, C₂, 2 * C₂, hC₁, hC₂, by positivity,
    hsched.mono fun _ hn ↦ ⟨hn.2.1, hn.2.2.1⟩, ?_⟩
  filter_upwards [htail, hsched] with n htail_n hsch_n
  refine htail_n.trans (measureReal_mono (fun A ⟨hfeas, hval⟩ ↦ ?_) (measure_ne_top _ _))
  refine ⟨hfeas, hval, hval.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  calc 2 * (K n : ℝ)
      ≤ 2 * (C₂ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) := by
        linarith [hsch_n.2.2.1]
    _ = 2 * C₂ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) := by
        ring

/-- Sparse regime equivalence for `Greedy` (`δ < 1 / 2`, `m p / log n → 0`):
with high probability `valGr ~ valIP ~ valLP ~ m / dMax ~ m / 𝔼[d_max]`. -/
theorem holdsWHP_valGr_valIP_valLP_theta_div_dMax_sparse
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hδ_half : δ < 1 / 2)
    (hsparse : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ * ((m n : ℝ) / expectedDMax (m n) n (p n))) ≤
            (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
          (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A ∧ valLP A ≤ valIP A ∧
          valIP A ≤ valGr A ∧
          valGr A ≤ ENNReal.ofReal (c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n))) ∧
          valGr A ≤ ENNReal.ofReal (c₂ / c₁) * valLP A}) := by
  have hmp_le : ∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ 1 * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 16, hsparse.eventually_le_const one_pos] with n hn hle
    simpa using (div_le_iff₀ (log_pos_of_ge_sixteen_g hn)).mp hle
  obtain ⟨K, _, _, c₂, _, _, hc₂, _, hGr⟩ :=
    exists_pos_measureReal_valGr_le_div_expectedDMax h hδ_half one_pos hmp_le
  obtain ⟨C_d, hCd, hd_ev⟩ := exists_pos_eventually_measureReal_mul_expectedDMax_lt_le_inv h
  refine ⟨1 / C_d, c₂, one_div_pos.mpr hCd, hc₂, ?_⟩
  rw [holdsWHP_def]
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, one_half_le_expectedDMax h,
    hGr, hd_ev, eventually_exp_neg_sqrt_le_rpow_neg_g one_pos,
    eventually_two_inv_le_rpow_neg_half_g] with
    n hn16 hm_pos hE_half hGr_n hd_n hexp_inv h2n
  let P := bernoulliMatrixMeasure (m n) n (p n)
  let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
      valGr A ≤ ENNReal.ofReal (c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n)))}
  let E₂ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | (dMax A : ℝ) ≤ C_d * expectedDMax (m n) n (p n)}
  let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧
      ENNReal.ofReal ((1 / C_d) * ((m n : ℝ) / expectedDMax (m n) n (p n))) ≤
        (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
      (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A ∧ valLP A ≤ valIP A ∧
      valIP A ≤ valGr A ∧
      valGr A ≤ ENNReal.ofReal (c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n))) ∧
      valGr A ≤ ENNReal.ofReal (c₂ / (1 / C_d)) * valLP A}
  have hsub : E₁ ∩ E₂ ⊆ G := fun A ⟨⟨hfeas, _, hGu⟩, hdA⟩ ↦ by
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
    have hgap : valGr A ≤ ENNReal.ofReal (c₂ / (1 / C_d)) * valLP A := by
      have hE_nn : 0 ≤ (m n : ℝ) / expectedDMax (m n) n (p n) := by positivity
      have heq : c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n)) =
          (c₂ / (1 / C_d)) * ((1 / C_d) * ((m n : ℝ) / expectedDMax (m n) n (p n))) := by
        field_simp [hCd.ne']
      calc valGr A ≤ ENNReal.ofReal (c₂ * ((m n : ℝ) / expectedDMax (m n) n (p n))) := hGu
        _ = ENNReal.ofReal (c₂ / (1 / C_d)) *
              ENNReal.ofReal ((1 / C_d) * ((m n : ℝ) / expectedDMax (m n) n (p n))) := by
            rw [heq, ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (c₂ / (1 / C_d)) * ((m n : ℝ≥0∞) / (dMax A : ℝ≥0∞)) :=
            mul_le_mul_right hof1 _
        _ ≤ ENNReal.ofReal (c₂ / (1 / C_d)) * valLP A :=
            mul_le_mul_right (div_dMax_le_valLP A) _
    exact ⟨hfeas, hof1, div_dMax_le_valLP A, valLP_le_valIP A, valIP_le_valGr A, hGu, hgap⟩
  have hE₁c : P.real E₁ᶜ ≤ 1 / (n : ℝ) :=
    compl_measureReal_le_inv_of_sqrt hGr_n (by simpa [Real.rpow_neg_one, one_div] using hexp_inv)
  have hE₂c : P.real E₂ᶜ ≤ 1 / (n : ℝ) := compl_dMax_le_measureReal_g hd_n
  change 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.real G
  exact measureReal_ge_one_sub_rpow_half_of_inter_g hsub hE₁c hE₂c (by linarith [h2n])

/-- Threshold regime equivalence for `Greedy` (`δ < 1 / 2`, `c₀ log n ≤ m p ≤ D log n`):
with high probability `valGr ~ valIP ~ valLP ~ m / dMax ~ 1 / p`. -/
theorem holdsWHP_valGr_valIP_valLP_theta_div_p_threshold
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ c₀ D : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hδ_half : δ < 1 / 2) (hc₀ : 0 < c₀) (hD_pos : 0 < D)
    (hmp : ∀ᶠ n : ℕ in atTop,
      c₀ * Real.log (n : ℝ) ≤ (m n : ℝ) * (p n : ℝ) ∧
        (m n : ℝ) * (p n : ℝ) ≤ D * Real.log (n : ℝ)) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ / (p n : ℝ)) ≤ (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
          (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A ∧ valLP A ≤ valIP A ∧
          valIP A ≤ valGr A ∧ valGr A ≤ ENNReal.ofReal (c₂ / (p n : ℝ))}) := by
  obtain ⟨K, _, _, c_hi, _, _, hc_hi, _, hGr⟩ :=
    exists_pos_measureReal_valGr_le_div_expectedDMax h hδ_half hD_pos (hmp.mono fun _ hn ↦ hn.2)
  obtain ⟨C_d, hCd, hd_ev⟩ := exists_pos_eventually_measureReal_mul_expectedDMax_lt_le_inv h
  obtain ⟨C_E, hCE, hE_ev⟩ :=
    exists_pos_eventually_expectedDMax_le_mul_of_log_le hc₀ (hmp.mono fun _ hn ↦ hn.1)
  refine ⟨1 / (C_d * C_E), c_hi, by positivity, hc_hi, ?_⟩
  rw [holdsWHP_def]
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, h.eventually_p_pos, hE_ev, hGr,
    hd_ev, eventually_exp_neg_sqrt_le_rpow_neg_g one_pos,
    eventually_two_inv_le_rpow_neg_half_g] with
    n hn16 hm_pos hp_pos hE_ub hGr_n hd_n hexp_inv h2n
  let P := bernoulliMatrixMeasure (m n) n (p n)
  let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
      valGr A ≤ ENNReal.ofReal (c_hi * ((m n : ℝ) / expectedDMax (m n) n (p n)))}
  let E₂ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | (dMax A : ℝ) ≤ C_d * expectedDMax (m n) n (p n)}
  let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧
      ENNReal.ofReal ((1 / (C_d * C_E)) / (p n : ℝ)) ≤ (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
      (m n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A ∧ valLP A ≤ valIP A ∧
      valIP A ≤ valGr A ∧ valGr A ≤ ENNReal.ofReal (c_hi / (p n : ℝ))}
  have hn1 : 1 ≤ n := by omega
  have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos (Nat.cast_pos.mpr hm_pos) hp_pos
  have hE_ge_mp : (m n : ℝ) * (p n : ℝ) ≤ expectedDMax (m n) n (p n) :=
    mul_le_expectedDMax (m n) hn1 (p n)
  have hE_pos : 0 < expectedDMax (m n) n (p n) := hmp_pos.trans_le hE_ge_mp
  have hsub : E₁ ∩ E₂ ⊆ G := fun A ⟨⟨hfeas, _, hGu⟩, hdA⟩ ↦ by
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
      valLP_le_valIP A, valIP_le_valGr A, hGu.trans (ENNReal.ofReal_le_ofReal hub)⟩
  have hE₁c : P.real E₁ᶜ ≤ 1 / (n : ℝ) :=
    compl_measureReal_le_inv_of_sqrt hGr_n (by simpa [Real.rpow_neg_one, one_div] using hexp_inv)
  have hE₂c : P.real E₂ᶜ ≤ 1 / (n : ℝ) := compl_dMax_le_measureReal_g hd_n
  change 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.real G
  exact measureReal_ge_one_sub_rpow_half_of_inter_g hsub hE₁c hE₂c (by linarith [h2n])

/-- Dense regime equivalence for `Greedy` (`δ < 1 / 2`, `m p / log n → ∞`):
with high probability `valGr ~ valIP ~ (1 / p) log (m p / log n)` while `valLP ≤ 2 / p`. -/
theorem holdsWHP_valGr_valIP_theta_div_p_mul_log_dense
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hδ_half : δ < 1 / 2)
    (hdense : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ * ((1 / (p n : ℝ)) *
            Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) ≤ valIP A ∧
          valIP A ≤ valGr A ∧
          valGr A ≤ ENNReal.ofReal (c₂ * ((1 / (p n : ℝ)) *
            Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) ∧
          valLP A ≤ ENNReal.ofReal (2 / (p n : ℝ))}) := by
  obtain ⟨K, _, _, c₂, _, _, hc₂, _, hGr⟩ :=
    exists_pos_measureReal_valGr_le_div_p_mul_log h hδ_half hdense
  obtain ⟨c_lp, hclp, hLP⟩ := exists_pos_measureReal_valLP_le_two_div_p h
  have hIP := measureReal_valIP_ge_quarter_div_p_mul_log h hdense (D := 2) (by norm_num)
  refine ⟨1 / 4, c₂, by norm_num, hc₂, ?_⟩
  rw [holdsWHP_def]
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16, h.eventually_p_pos, hGr, hLP, hIP,
    eventually_exp_neg_sqrt_le_rpow_neg_g one_pos,
    eventually_exp_neg_mul_rpow_le_rpow_neg_g hclp (sub_pos.mpr h.δ_lt_one) two_pos,
    eventually_two_inv_le_rpow_neg_half_g] with
    n hn16 hp_pos hGr_n hLP_n hIP_n hexp_inv hexp_lp h2n
  let P := bernoulliMatrixMeasure (m n) n (p n)
  let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal (2 * (K n : ℝ)) ∧
      valGr A ≤ ENNReal.ofReal (c₂ * ((1 / (p n : ℝ)) *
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
      valIP A ≤ valGr A ∧
      valGr A ≤ ENNReal.ofReal (c₂ * ((1 / (p n : ℝ)) *
        Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) ∧
      valLP A ≤ ENNReal.ofReal (2 / (p n : ℝ))}
  have hsub : E₁ ∩ (E₂ ∩ E₃) ⊆ G := fun A ⟨⟨hfeas, _, hGu⟩, hlp, hip⟩ ↦ by
    have heq : ((1 / 4 : ℝ) * ((1 / (p n : ℝ)) *
        Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) =
        (1 / (4 * (p n : ℝ))) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) := by ring
    exact ⟨hfeas, heq ▸ hip, valIP_le_valGr A, hGu, hlp⟩
  have hE₁c : P.real E₁ᶜ ≤ 1 / (n : ℝ) :=
    compl_measureReal_le_inv_of_sqrt hGr_n (by simpa [Real.rpow_neg_one, one_div] using hexp_inv)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hinv2_le : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    rw [Real.rpow_neg hn_pos.le, ← one_div, Real.rpow_two]
    exact one_div_le_one_div_of_le (by positivity) (by rw [sq]; nlinarith)
  have hE₂c : P.real E₂ᶜ ≤ 1 / (2 * (n : ℝ)) := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith [hexp_lp]
  have hE₃c : P.real E₃ᶜ ≤ 1 / (2 * (n : ℝ)) := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith [hIP_n]
  have hE₂₃c : P.real (E₂ ∩ E₃)ᶜ ≤ 1 / (n : ℝ) := by
    calc P.real (E₂ ∩ E₃)ᶜ = P.real (E₂ᶜ ∪ E₃ᶜ) := by rw [Set.compl_inter]
      _ ≤ P.real E₂ᶜ + P.real E₃ᶜ := measureReal_union_le _ _
      _ ≤ 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) := add_le_add hE₂c hE₃c
      _ = 1 / (n : ℝ) := by ring
  change 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.real G
  exact measureReal_ge_one_sub_rpow_half_of_inter_g hsub hE₁c hE₂₃c (by linarith [h2n])

end GreedyTheorems

/-! ### Section 3: Non-Vacuity Witnesses and Section 6 Open Conjectures -/

section WitnessesAndConjectures

/-- Non-vacuity instantiation of `Greedy` on the sparse witness
`(mSparseWitness, pQuarterWitness, 1 / 4)`. -/
theorem greedy_witness_sparse :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (mSparseWitness n) n (pQuarterWitness n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ * ((mSparseWitness n : ℝ) /
            expectedDMax (mSparseWitness n) n (pQuarterWitness n))) ≤
            (mSparseWitness n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
          valLP A ≤ valIP A ∧ valIP A ≤ valGr A ∧
          valGr A ≤ ENNReal.ofReal (c₂ * ((mSparseWitness n : ℝ) /
            expectedDMax (mSparseWitness n) n (pQuarterWitness n)))}) := by
  have hw := isBernoulliHSRegime_sparse_witness
  obtain ⟨c₁, c₂, hc₁, hc₂, hwhp⟩ :=
    holdsWHP_valGr_valIP_valLP_theta_div_dMax_sparse hw.1 hw.2.1 hw.2.2
  rw [holdsWHP_def] at hwhp
  obtain ⟨c, hc, hev⟩ := hwhp
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  rw [holdsWHP_def]
  refine ⟨c, hc, hev.mono fun n hn ↦ hn.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  rintro A ⟨hfeas, h1, _, h3, h4, h5, _⟩
  exact ⟨hfeas, h1, h3, h4, h5⟩

/-- Non-vacuity instantiation of `Greedy` on the threshold witness
`(mThresholdWitness, pQuarterWitness, 1 / 4)`. -/
theorem greedy_witness_threshold :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (mThresholdWitness n) n (pQuarterWitness n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ / (pQuarterWitness n : ℝ)) ≤
            (mThresholdWitness n : ℝ≥0∞) / (dMax A : ℝ≥0∞) ∧
          valLP A ≤ valIP A ∧ valIP A ≤ valGr A ∧
          valGr A ≤ ENNReal.ofReal (c₂ / (pQuarterWitness n : ℝ))}) := by
  have hw := isBernoulliHSRegime_threshold_witness
  obtain ⟨c₁, c₂, hc₁, hc₂, hwhp⟩ :=
    holdsWHP_valGr_valIP_valLP_theta_div_p_threshold hw.1 hw.2.1 one_pos two_pos
      (hw.2.2.mono fun _ hn ↦ ⟨by linarith [hn.1], hn.2⟩)
  rw [holdsWHP_def] at hwhp
  obtain ⟨c, hc, hev⟩ := hwhp
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  rw [holdsWHP_def]
  refine ⟨c, hc, hev.mono fun n hn ↦ hn.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  rintro A ⟨hfeas, h1, _, h3, h4, h5⟩
  exact ⟨hfeas, h1, h3, h4, h5⟩

/-- Non-vacuity instantiation of `Greedy` on the dense witness
`(mDenseWitness, pQuarterWitness, 1 / 4)`. -/
theorem greedy_witness_dense :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (mDenseWitness n) n (pQuarterWitness n))
        (fun n ↦ {A | IsIPFeasible A ∧
          ENNReal.ofReal (c₁ * ((1 / (pQuarterWitness n : ℝ)) *
            Real.log ((mDenseWitness n : ℝ) * (pQuarterWitness n : ℝ) / Real.log (n : ℝ)))) ≤
            valIP A ∧
          valIP A ≤ valGr A ∧
          valGr A ≤ ENNReal.ofReal (c₂ * ((1 / (pQuarterWitness n : ℝ)) *
            Real.log ((mDenseWitness n : ℝ) * (pQuarterWitness n : ℝ) / Real.log (n : ℝ)))) ∧
          valLP A ≤ ENNReal.ofReal (2 / (pQuarterWitness n : ℝ))}) := by
  have hw := isBernoulliHSRegime_dense_witness
  exact holdsWHP_valGr_valIP_theta_div_p_mul_log_dense hw.1 hw.2.1 hw.2.2

/-- Conjecture 1 (Very sparse, `arXiv:2305.05565v1`, Section 6, `main.tex:850-855`):
for every `IsBernoulliHSRegime m p δ` with `m p ≪ 1`, `valGr / valLP → 1` with high probability.
-/
def VerySparseConjecture : Prop :=
  ∀ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ),
    IsBernoulliHSRegime m p δ →
    Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ)) atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε →
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
        (fun _ ↦ {A | IsIPFeasible A ∧ valLP A ≤ valGr A ∧
          valGr A ≤ ENNReal.ofReal (1 + ε) * valLP A})

theorem verySparseConjecture_def :
    VerySparseConjecture =
      (∀ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ),
        IsBernoulliHSRegime m p δ →
        Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ)) atTop (nhds 0) →
        ∀ ε : ℝ, 0 < ε →
          HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
            (fun _ ↦ {A | IsIPFeasible A ∧ valLP A ≤ valGr A ∧
              valGr A ≤ ENNReal.ofReal (1 + ε) * valLP A})) := by rfl

/-- Conjecture 2 (Sparse, `arXiv:2305.05565v1`, Section 6, `main.tex:856-862`):
for every `IsBernoulliHSRegime m p δ` with `1 ≲ m p ≪ log n`, `valGr / valIP → 1` and
`valIP / valLP → C₁` for some `1 < C₁ < 3 / 2` with high probability. -/
def SparseConjecture : Prop :=
  ∀ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ),
    IsBernoulliHSRegime m p δ →
    (∃ c₀ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c₀ ≤ (m n : ℝ) * (p n : ℝ)) →
    Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) →
    (∀ ε : ℝ, 0 < ε →
      HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
        (fun _ ↦ {A | IsIPFeasible A ∧ valIP A ≤ valGr A ∧
          valGr A ≤ ENNReal.ofReal (1 + ε) * valIP A})) ∧
    (∃ C₁ : ℝ, 1 < C₁ ∧ C₁ < 3 / 2 ∧
      ∀ ε : ℝ, 0 < ε →
        HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
          (fun _ ↦ {A | IsIPFeasible A ∧ ENNReal.ofReal (C₁ - ε) * valLP A ≤ valIP A ∧
            valIP A ≤ ENNReal.ofReal (C₁ + ε) * valLP A}))

theorem sparseConjecture_def :
    SparseConjecture =
      (∀ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ),
        IsBernoulliHSRegime m p δ →
        (∃ c₀ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c₀ ≤ (m n : ℝ) * (p n : ℝ)) →
        Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) →
        (∀ ε : ℝ, 0 < ε →
          HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
            (fun _ ↦ {A | IsIPFeasible A ∧ valIP A ≤ valGr A ∧
              valGr A ≤ ENNReal.ofReal (1 + ε) * valIP A})) ∧
        (∃ C₁ : ℝ, 1 < C₁ ∧ C₁ < 3 / 2 ∧
          ∀ ε : ℝ, 0 < ε →
            HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
              (fun _ ↦ {A | IsIPFeasible A ∧ ENNReal.ofReal (C₁ - ε) * valLP A ≤ valIP A ∧
                valIP A ≤ ENNReal.ofReal (C₁ + ε) * valLP A}))) := by rfl

/-- Conjecture 3 (Dense, `arXiv:2305.05565v1`, Section 6, `main.tex:863-869`):
for every `IsBernoulliHSRegime m p δ` with `m p / log n → ∞`, `valGr / valIP → C₂` for some
`1 ≤ C₂ < 3 / 2` with high probability. -/
def DenseConjecture : Prop :=
  ∀ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ),
    IsBernoulliHSRegime m p δ →
    Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop →
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧ C₂ < 3 / 2 ∧
      ∀ ε : ℝ, 0 < ε →
        HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
          (fun _ ↦ {A | IsIPFeasible A ∧ ENNReal.ofReal (C₂ - ε) * valIP A ≤ valGr A ∧
            valGr A ≤ ENNReal.ofReal (C₂ + ε) * valIP A})

theorem denseConjecture_def :
    DenseConjecture =
      (∀ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ),
        IsBernoulliHSRegime m p δ →
        Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop →
        ∃ C₂ : ℝ, 1 ≤ C₂ ∧ C₂ < 3 / 2 ∧
          ∀ ε : ℝ, 0 < ε →
            HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
              (fun _ ↦ {A | IsIPFeasible A ∧ ENNReal.ofReal (C₂ - ε) * valIP A ≤ valGr A ∧
                valGr A ≤ ENNReal.ofReal (C₂ + ε) * valIP A})) := by rfl

end WitnessesAndConjectures

end Papers.arxiv_2305_05565
