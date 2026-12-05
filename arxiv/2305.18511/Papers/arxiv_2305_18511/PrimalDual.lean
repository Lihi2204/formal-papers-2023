module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_18511.ProblemSetup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Contextual Bandits with Budgeted Information Reveal: Online Primal-Dual Algorithms

This module formalizes the two online primal-dual algorithms for budgeted context reveal—without
and with the per-step learning constraint—together with primal feasibility, dual feasibility,
and global competitive ratio bounds against the offline Clairvoyant and Modified Clairvoyant
benchmarks.

## Main declarations
- `PrimalDualState`, `PrimalDualSolution`, `PrimalDualLearnSolution`: running state and
  finite-horizon primal-dual output structures.
- `primalDualVanilla`: online primal-dual algorithm without learning constraints.
- `primalDualVanilla_primal_feasible`, `primalDualVanilla_dual_feasible`: feasibility of the
  online schedule and dual multipliers for the Clairvoyant LP.
- `primalDualVanilla_competitive_gap`, `primalDualVanilla_competitive_gap_mul`,
  `primalDualVanilla_competitive_reward`, `primalDualVanilla_competitive_reward_of_unit_rewards`:
  `η_{min}^+ (1 - 1 / (1 + 1/B)^B)` competitive ratio guarantees for the online primal-dual
  algorithm without learning constraints.
- `primalDualWithLearn`: online primal-dual algorithm with adaptive per-step learning
  constraints and auto-adjusted thresholds `betaFinal`.
- `primalDualWithLearn_primal_feasible`, `primalDualWithLearn_dual_feasible`: feasibility of
  the online schedule, auto-adjusted thresholds, and dual multipliers for the Modified
  Clairvoyant LP.
- `primalDualWithLearn_competitive_gap`, `primalDualWithLearn_competitive_gap_of_eq`,
  `primalDualWithLearn_competitive_reward`,
  `primalDualWithLearn_competitive_reward_of_unit_rewards`: `η_{min}^+ (1 - 1 / (1 + 1/B)^B)`
  competitive ratio guarantees against the Modified Clairvoyant benchmark.
- `primalDualWithLearn_competitive_clairvoyant_gap`,
  `primalDualWithLearn_competitive_clairvoyant_reward`,
  `primalDualWithLearn_info_reveal_loss_le`: competitive ratio against the unrestricted
  Clairvoyant benchmark and exact information reveal loss upper bound.
- `tendsto_one_sub_inv_one_add_inv_rpow`, `tendsto_competitiveRatio_atTop`: asymptotic
  `1 - 1 / e` convergence as `B → ∞`.

## Source correspondence
- Compiled source `arXiv:2305.18511v1`:
- Appendix B (`append:subsec_without_learning`), Algorithm B.1 (`alg:primal-dual`):
  `primalDualVanillaStep`, `primalDualVanillaTrace`, `primalDualVanilla`.
- Appendix B (`append:subsec_without_learning`), Proposition B.1 (`prop:primal-dual`):
  `primalDualVanilla_primal_feasible`, `primalDualVanilla_dual_feasible`,
  `primalDualVanilla_competitive_gap`, `primalDualVanilla_competitive_reward`.
- Section 3 (`sec:auxiliary`), Algorithm 1 (`alg:primal-dual-step-constraint`):
  `primalDualLearnCandidate`, `primalDualLearnStep`, `primalDualLearnTrace`,
  `primalDualWithLearn`.
- Section 3 (`sec:auxiliary`) & Appendix C.2 (`proof:prop-primal-dual-learning`),
  Proposition 1 (`prop:primal-dual-learning-constraint`):
  `primalDualWithLearn_primal_feasible`, `primalDualWithLearn_dual_feasible`,
  `primalDualWithLearn_competitive_gap`, `primalDualWithLearn_competitive_reward`.
- Section 3 (`sec:auxiliary`) & Appendix C.3 (`proof:cor`),
  Corollary 1 (`cor:competitive_with_learning`):
  `primalDualWithLearn_competitive_clairvoyant_gap`,
  `primalDualWithLearn_competitive_clairvoyant_reward`,
  `primalDualWithLearn_info_reveal_loss_le`.
- Section 3 (`sec:auxiliary`) & Appendix B (`vanilla_primal_dual.tex`):
  `tendsto_one_sub_inv_one_add_inv_rpow`, `tendsto_competitiveRatio_atTop`.

## Formalization Notes
- Erratum 1 (`auxiliary.tex:351`, `vanilla_primal_dual.tex:62`, `arXiv:2305.18511v1`; see
  `README.md#formalization-notes` §1): all competitive-ratio and information-reveal-loss
  bounds (`Proposition B.1`, `Proposition 1`, `Corollary 1`) use the smallest positive gap
  `etaMinPos` rather than the literal displayed formula `etaMin = min_s max(u^*_s - v^*, 0)`.
-/

@[expose] public section

namespace Papers.arxiv_2305_18511

open scoped BigOperators

section Helpers

private theorem one_lt_one_add_inv_rpow {B : ℝ} (hB : 0 < B) : 1 < (1 + 1 / B) ^ B :=
  Real.one_lt_rpow (lt_add_of_pos_right 1 (one_div_pos.mpr hB)) hB

private theorem sum_range_dual_telescope (B : ℝ) (y z : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, (B * (y (t + 1) - y t) + z t) =
      B * (y n - y 0) + ∑ t ∈ Finset.range n, z t := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private theorem nat_seq_mono_of_step (f : ℕ → ℝ) (hstep : ∀ t, f t ≤ f (t + 1)) :
    ∀ {a b : ℕ}, a ≤ b → f a ≤ f b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

private theorem step_dual_mul_le_primal {c y o delta eta : ℝ}
    (hc : 1 < c) (hy : 0 ≤ y) (ho0 : 0 ≤ o) (ho1 : o ≤ 1)
    (heta0 : 0 ≤ eta) (heta_le : eta ≤ delta) :
    eta * (c - 1) * (o / (c - 1) + o + (o - 1) * y) ≤ c * (o * delta) := by
  have hc1_pos : 0 < c - 1 := sub_pos.mpr hc
  have h1 : (c - 1) * (o / (c - 1) + o + (o - 1) * y) =
      c * o + (c - 1) * (o - 1) * y := by
    field_simp
    ring
  have h2 : (c - 1) * (o - 1) * y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc1_pos.le (sub_nonpos.mpr ho1)) hy
  have h3 : (c - 1) * (o / (c - 1) + o + (o - 1) * y) ≤ c * o := by linarith
  calc
    eta * (c - 1) * (o / (c - 1) + o + (o - 1) * y)
      = eta * ((c - 1) * (o / (c - 1) + o + (o - 1) * y)) := by ring
    _ ≤ eta * (c * o) := mul_le_mul_of_nonneg_left h3 heta0
    _ = c * (o * eta) := by ring
    _ ≤ c * (o * delta) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heta_le ho0) (zero_le_one.trans hc.le)

private theorem full_budget_competitive_mul {B c eta opt alg : ℝ}
    (hc : 1 < c) (heta0 : 0 ≤ eta) (hopt0 : 0 ≤ opt)
    (hopt_le : opt ≤ B) (halg_ge : B * eta ≤ alg) :
    eta * (c - 1) * opt ≤ c * alg := by
  have hc1_le : c - 1 ≤ c := by linarith
  calc
    eta * (c - 1) * opt
      ≤ eta * c * opt :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_le heta0) hopt0
    _ = c * (opt * eta) := by ring
    _ ≤ c * (B * eta) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hopt_le heta0)
          (zero_le_one.trans hc.le)
    _ ≤ c * alg := mul_le_mul_of_nonneg_left halg_ge (zero_le_one.trans hc.le)

private theorem competitive_of_mul_le {alpha c opt alg : ℝ} (hc : 0 < c)
    (h : alpha * (c - 1) * opt ≤ c * alg) : alpha * (1 - 1 / c) * opt ≤ alg := by
  have hdiv : alpha * (c - 1) * opt / c ≤ c * alg / c := div_le_div_of_nonneg_right h hc.le
  rw [mul_div_cancel_left₀ alg hc.ne'] at hdiv
  have hEq : alpha * (1 - 1 / c) * opt = alpha * (c - 1) * opt / c := by field_simp
  rwa [hEq]

private theorem competitive_reward_of_gap {alpha vStar optGap algGap : ℝ} (T : ℕ)
    (hgap : alpha * optGap ≤ algGap) (halpha : alpha ≤ 1) (hv : 0 ≤ vStar) :
    alpha * ((T : ℝ) * vStar + optGap) ≤ (T : ℝ) * vStar + algGap := by
  have hTv : 0 ≤ (T : ℝ) * vStar := mul_nonneg (Nat.cast_nonneg T) hv
  calc
    alpha * ((T : ℝ) * vStar + optGap) = alpha * ((T : ℝ) * vStar) + alpha * optGap := by ring
    _ ≤ 1 * ((T : ℝ) * vStar) + algGap :=
        add_le_add (mul_le_mul_of_nonneg_right halpha hTv) hgap
    _ = (T : ℝ) * vStar + algGap := by ring

private theorem etaMinPos_mul_one_sub_inv_rpow_le_one {K A d : ℕ}
    (M : LinearContextualBandit K A d) {B : ℝ} (hB : 0 < B) (heta : M.etaMinPos ≤ 1) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) ≤ 1 := by
  have hc : 1 < (1 + 1 / B) ^ B := one_lt_one_add_inv_rpow hB
  have hpos : 0 < 1 / (1 + 1 / B) ^ B := one_div_pos.mpr (zero_lt_one.trans hc)
  have hsub : 1 - 1 / (1 + 1 / B) ^ B ≤ 1 := by linarith
  calc
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) ≤ 1 * 1 :=
      mul_le_mul heta hsub (sub_nonneg.mpr (div_le_one_of_le₀ hc.le (zero_le_one.trans hc.le)))
        zero_le_one
    _ = 1 := one_mul 1

private theorem clairvoyant_weak_duality {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) {B : ℝ} (hB : 0 ≤ B) (s : Fin T → Fin K) {yFinal : ℝ} {z : Fin T → ℝ}
    (hy : 0 ≤ yFinal) (hz : ∀ t, 0 ≤ z t)
    (hdual : ∀ t, M.uStar (s t) - M.vStar ≤ yFinal + z t) :
    clairvoyantOptVal M T B s ≤ B * yFinal + ∑ t : Fin T, z t := by
  refine clairvoyantOptVal_le M hB fun o ⟨hoIcc, hoSum⟩ ↦ ?_
  calc
    clairvoyantGapObj M T s o = ∑ t : Fin T, o t * (M.uStar (s t) - M.vStar) := rfl
    _ ≤ ∑ t : Fin T, o t * (yFinal + z t) :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hdual t) (hoIcc t).1
    _ = (∑ t : Fin T, o t) * yFinal + ∑ t : Fin T, o t * z t := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ B * yFinal + ∑ t : Fin T, 1 * z t :=
        add_le_add (mul_le_mul_of_nonneg_right hoSum hy)
          (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hoIcc t).2 (hz t))
    _ = B * yFinal + ∑ t : Fin T, z t := by simp

private theorem sum_fin_eq_sum_range_ite {T : ℕ} (f : Fin T → ℝ) :
    ∑ t : Fin T, f t = ∑ t ∈ Finset.range T, (if h : t < T then f ⟨t, h⟩ else 0) := by
  have h1 : (∑ t : Fin T, f t) = ∑ t : Fin T, (if h : (t : ℕ) < T then f ⟨t, h⟩ else 0) :=
    Finset.sum_congr rfl fun t _ ↦ by
      split_ifs with h
      · rfl
      · exact absurd t.isLt h
  rw [h1, Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ if h : t < T then f ⟨t, h⟩ else 0)]

/-- Zero-padded reward gap sequence on `ℕ` extending `t ↦ M.uStar (s t) - M.vStar`. -/
noncomputable def padGap {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (s : Fin T → Fin K) (t : ℕ) : ℝ :=
  if h : t < T then M.uStar (s ⟨t, h⟩) - M.vStar else 0

private theorem padGap_apply {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (s : Fin T → Fin K) (t : Fin T) :
    padGap M T s t = M.uStar (s t) - M.vStar := by
  rw [padGap]
  split_ifs with h
  · rfl
  · exact absurd t.isLt h

private theorem padGap_nat {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (s : Fin T → Fin K) {t : ℕ} (ht : t < T) :
    padGap M T s t = M.uStar (s ⟨t, ht⟩) - M.vStar := by
  rw [padGap]
  split_ifs
  rfl

private theorem padGap_le_one {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (s : Fin T → Fin K) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) (t : ℕ) :
    padGap M T s t ≤ 1 := by
  rw [padGap]
  split_ifs with ht
  · exact hDelta (s ⟨t, ht⟩)
  · exact zero_le_one

private theorem clairvoyantGapObj_eq_sum_range_pad {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) (s : Fin T → Fin K)
    (algO : Fin T → ℝ) (oTrace : ℕ → ℝ) (hO : ∀ t : Fin T, algO t = oTrace t) :
    clairvoyantGapObj M T s algO = ∑ t ∈ Finset.range T, oTrace t * padGap M T s t := by
  rw [clairvoyantGapObj_def, sum_fin_eq_sum_range_ite]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt : t < T := Finset.mem_range.mp ht
  split_ifs
  rw [hO ⟨t, hlt⟩, ← padGap_nat M T s hlt]

private theorem etaMinPos_le_padGap_of_pos {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (s : Fin T → Fin K) {t : ℕ} (ht : t < T) (hd_pos : 0 < padGap M T s t) :
    M.etaMinPos ≤ padGap M T s t := by
  rw [padGap_nat M T s ht] at hd_pos ⊢
  exact M.etaMinPos_le (s ⟨t, ht⟩) hd_pos

/-- Zero-padded feature discrepancy sequence on `ℕ` extending `learnDiff`. -/
noncomputable def padLearnDiff {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (tildeA hatA : Fin T → Fin A) (t : ℕ) : ℝ :=
  if h : t < T then M.learnDiff (tildeA ⟨t, h⟩) (hatA ⟨t, h⟩) else 0

private theorem padLearnDiff_nonneg {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (tildeA hatA : Fin T → Fin A) (t : ℕ) :
    0 ≤ padLearnDiff M T tildeA hatA t := by
  rw [padLearnDiff]
  split_ifs
  · exact M.learnDiff_nonneg _ _
  · exact le_rfl

private theorem padLearnDiff_apply {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (tildeA hatA : Fin T → Fin A) (t : Fin T) :
    padLearnDiff M T tildeA hatA t = M.learnDiff (tildeA t) (hatA t) := by
  rw [padLearnDiff]
  split_ifs with h
  · rfl
  · exact absurd t.isLt h

/-- Zero-padded threshold sequence on `ℕ` extending `beta0 : Fin T → ℝ`. -/
def padBeta {T : ℕ} (beta0 : Fin T → ℝ) (t : ℕ) : ℝ :=
  if h : t < T then beta0 ⟨t, h⟩ else 0

private theorem padBeta_nonneg {T : ℕ} (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t) (t : ℕ) :
    0 ≤ padBeta beta0 t := by
  rw [padBeta]
  split_ifs
  · exact hBeta _
  · exact le_rfl

/-- Padded action-equality predicate on `ℕ` extending `t ↦ tildeA t = hatA t`. -/
def padSameAct {A : ℕ} (T : ℕ) (tildeA hatA : Fin T → Fin A) (t : ℕ) : Prop :=
  if h : t < T then tildeA ⟨t, h⟩ = hatA ⟨t, h⟩ else True

private theorem primalDual_competitive_of_trace_bounds {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (s : Fin T → Fin K) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1)
    (algO : Fin T → ℝ) (yTrace zTrace oTrace : ℕ → ℝ) (sumO : ℝ)
    (hy0 : yTrace 0 = 0) (hsum_le : sumO ≤ B)
    (hsum_eq : ∑ t ∈ Finset.range T, oTrace t = sumO) (ho_nonneg : ∀ t, 0 ≤ oTrace t)
    (ho_pos_eta : ∀ t < T, 0 < oTrace t → M.etaMinPos ≤ padGap M T s t)
    (hprimal_sum : clairvoyantGapObj M T s algO =
      ∑ t ∈ Finset.range T, oTrace t * padGap M T s t)
    (hweak : sumO < B → clairvoyantOptVal M T B s ≤
      B * yTrace T + ∑ t ∈ Finset.range T, zTrace t)
    (hstep : sumO < B → ∀ t < T,
      let c := (1 + 1 / B) ^ B
      M.etaMinPos * (c - 1) * (B * (yTrace (t + 1) - yTrace t) + zTrace t) ≤
        c * (oTrace t * padGap M T s t)) :
    M.etaMinPos * ((1 + 1 / B) ^ B - 1) * clairvoyantOptVal M T B s ≤
      (1 + 1 / B) ^ B * clairvoyantGapObj M T s algO := by
  set c : ℝ := (1 + 1 / B) ^ B
  have hc : 1 < c := one_lt_one_add_inv_rpow hB
  rw [hprimal_sum]
  rcases eq_or_lt_of_le hsum_le with hfull | hstrict
  · refine full_budget_competitive_mul hc M.etaMinPos_nonneg
      (clairvoyantOptVal_nonneg M hB.le s) (clairvoyantOptVal_le_budget M hB.le s hDelta) ?_
    have ho_sum : ∑ t ∈ Finset.range T, oTrace t = B := hsum_eq.trans hfull
    calc
      B * M.etaMinPos
        = (∑ t ∈ Finset.range T, oTrace t) * M.etaMinPos := by rw [ho_sum]
      _ = ∑ t ∈ Finset.range T, oTrace t * M.etaMinPos := Finset.sum_mul ..
      _ ≤ ∑ t ∈ Finset.range T, oTrace t * padGap M T s t := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rcases eq_or_lt_of_le (ho_nonneg t) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (ho_pos_eta t (Finset.mem_range.mp ht) hpos) hpos.le
  · have htele : B * yTrace T + ∑ t ∈ Finset.range T, zTrace t =
        ∑ t ∈ Finset.range T, (B * (yTrace (t + 1) - yTrace t) + zTrace t) := by
      rw [← sub_zero (yTrace T), ← hy0]
      exact (sum_range_dual_telescope B yTrace zTrace T).symm
    have hmul_nonneg : 0 ≤ M.etaMinPos * (c - 1) :=
      mul_nonneg M.etaMinPos_nonneg (sub_pos.mpr hc).le
    calc
      M.etaMinPos * (c - 1) * clairvoyantOptVal M T B s
        ≤ M.etaMinPos * (c - 1) * (B * yTrace T + ∑ t ∈ Finset.range T, zTrace t) :=
          mul_le_mul_of_nonneg_left (hweak hstrict) hmul_nonneg
      _ = ∑ t ∈ Finset.range T,
            M.etaMinPos * (c - 1) * (B * (yTrace (t + 1) - yTrace t) + zTrace t) := by
          rw [htele, Finset.mul_sum]
      _ ≤ ∑ t ∈ Finset.range T, c * (oTrace t * padGap M T s t) :=
          Finset.sum_le_sum fun t ht ↦ hstep hstrict t (Finset.mem_range.mp ht)
      _ = c * ∑ t ∈ Finset.range T, oTrace t * padGap M T s t := (Finset.mul_sum ..).symm

end Helpers

section Structures

/-- Running state `(y, sumO)` of the online primal-dual algorithms. -/
@[ext]
structure PrimalDualState where
  /-- Current dual budget multiplier `y`. -/
  y : ℝ
  /-- Cumulative reveal budget spent prior to the current round. -/
  sumO : ℝ

/-- Output trajectory of the online primal-dual algorithm without learning constraints. -/
@[ext]
structure PrimalDualSolution (T : ℕ) where
  /-- Reveal probabilities `o_t` for `t < T`. -/
  o : Fin T → ℝ
  /-- Dual step variables `z_t` for `t < T`. -/
  z : Fin T → ℝ
  /-- Final dual budget multiplier `y_T`. -/
  yFinal : ℝ

/-- Output trajectory of the online primal-dual algorithm with per-step learning constraints. -/
@[ext]
structure PrimalDualLearnSolution (T : ℕ) where
  /-- Reveal probabilities `o_t` for `t < T`. -/
  o : Fin T → ℝ
  /-- Dual step variables `z_t` for `t < T`. -/
  z : Fin T → ℝ
  /-- Dual learning-constraint multipliers `e_t` for `t < T`. -/
  e : Fin T → ℝ
  /-- Auto-adjusted learning constraint thresholds `β_t` for `t < T`. -/
  betaFinal : Fin T → ℝ
  /-- Final dual budget multiplier `y_T`. -/
  yFinal : ℝ

end Structures

section VanillaPrimalDual

/-- Single-step transition `(nextState, o_t, z_t)` of the online primal-dual algorithm without
learning constraints at time `t : ℕ`. -/
noncomputable def primalDualVanillaStep (B : ℝ) (delta : ℕ → ℝ) (t : ℕ)
    (st : PrimalDualState) : PrimalDualState × ℝ × ℝ :=
  let := Classical.propDecidable
  if st.y < 1 ∧ 0 < delta t - st.y then
    (⟨st.y * (1 + min (delta t) (B - st.sumO) / B) +
        min (delta t) (B - st.sumO) / (((1 + 1 / B) ^ B - 1) * B),
      st.sumO + min (delta t) (B - st.sumO)⟩,
     min (delta t) (B - st.sumO),
     delta t - st.y)
  else
    (st, 0, 0)

theorem primalDualVanillaStep_def (B : ℝ) (delta : ℕ → ℝ) (t : ℕ) (st : PrimalDualState) :
    primalDualVanillaStep B delta t st =
      let := Classical.propDecidable
      if st.y < 1 ∧ 0 < delta t - st.y then
        (⟨st.y * (1 + min (delta t) (B - st.sumO) / B) +
            min (delta t) (B - st.sumO) / (((1 + 1 / B) ^ B - 1) * B),
          st.sumO + min (delta t) (B - st.sumO)⟩,
         min (delta t) (B - st.sumO), delta t - st.y)
      else (st, 0, 0) := rfl

/-- State trajectory of the online primal-dual algorithm without learning constraints over `ℕ`. -/
noncomputable def primalDualVanillaTrace (B : ℝ) (delta : ℕ → ℝ) : ℕ → PrimalDualState
  | 0 => ⟨0, 0⟩
  | t + 1 => (primalDualVanillaStep B delta t (primalDualVanillaTrace B delta t)).1

@[simp] theorem primalDualVanillaTrace_zero (B : ℝ) (delta : ℕ → ℝ) :
    primalDualVanillaTrace B delta 0 = ⟨0, 0⟩ := rfl

theorem primalDualVanillaTrace_succ (B : ℝ) (delta : ℕ → ℝ) (t : ℕ) :
    primalDualVanillaTrace B delta (t + 1) =
      (primalDualVanillaStep B delta t (primalDualVanillaTrace B delta t)).1 := rfl

/-- Reveal decision `o_t` at step `t : ℕ` for the vanilla online primal-dual algorithm. -/
noncomputable def primalDualVanillaO (B : ℝ) (delta : ℕ → ℝ) (t : ℕ) : ℝ :=
  (primalDualVanillaStep B delta t (primalDualVanillaTrace B delta t)).2.1

theorem primalDualVanillaO_def (B : ℝ) (delta : ℕ → ℝ) (t : ℕ) :
    primalDualVanillaO B delta t =
      (primalDualVanillaStep B delta t (primalDualVanillaTrace B delta t)).2.1 := rfl

/-- Dual step variable `z_t` at step `t : ℕ` for the vanilla online primal-dual algorithm. -/
noncomputable def primalDualVanillaZ (B : ℝ) (delta : ℕ → ℝ) (t : ℕ) : ℝ :=
  (primalDualVanillaStep B delta t (primalDualVanillaTrace B delta t)).2.2

theorem primalDualVanillaZ_def (B : ℝ) (delta : ℕ → ℝ) (t : ℕ) :
    primalDualVanillaZ B delta t =
      (primalDualVanillaStep B delta t (primalDualVanillaTrace B delta t)).2.2 := rfl

private theorem vanilla_trace_sumO_succ (B : ℝ) (delta : ℕ → ℝ) (t : ℕ) :
    (primalDualVanillaTrace B delta (t + 1)).sumO =
      (primalDualVanillaTrace B delta t).sumO + primalDualVanillaO B delta t := by
  classical
  rw [primalDualVanillaTrace_succ, primalDualVanillaO, primalDualVanillaStep]
  split_ifs <;> simp

private theorem vanilla_sum_range_o (B : ℝ) (delta : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ Finset.range t, primalDualVanillaO B delta i =
      (primalDualVanillaTrace B delta t).sumO := by
  induction t with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, vanilla_trace_sumO_succ]

private theorem vanilla_trace_invariants {B : ℝ} (hB : 0 < B) (delta : ℕ → ℝ) :
    ∀ t, 0 ≤ (primalDualVanillaTrace B delta t).y ∧
      (primalDualVanillaTrace B delta t).sumO ≤ B := by
  intro t
  induction t with
  | zero => simp [hB.le]
  | succ k ih =>
    obtain ⟨hy, hsum⟩ := ih
    classical
    rw [primalDualVanillaTrace_succ, primalDualVanillaStep]
    split_ifs with hcond
    · have ho_nonneg : 0 ≤ min (delta k) (B - (primalDualVanillaTrace B delta k).sumO) :=
        le_min (by linarith) (sub_nonneg.mpr hsum)
      have hc1 : 0 < (1 + 1 / B) ^ B - 1 := sub_pos.mpr (one_lt_one_add_inv_rpow hB)
      refine ⟨by positivity, ?_⟩
      linarith [min_le_right (delta k) (B - (primalDualVanillaTrace B delta k).sumO)]
    · exact ⟨hy, hsum⟩

private theorem vanilla_step_props {B : ℝ} (hB : 0 < B) (delta : ℕ → ℝ) (t : ℕ) :
    0 ≤ primalDualVanillaO B delta t ∧
      0 ≤ primalDualVanillaZ B delta t ∧
      (primalDualVanillaTrace B delta t).y ≤ (primalDualVanillaTrace B delta (t + 1)).y ∧
      (delta t ≤ 1 → primalDualVanillaO B delta t ≤ 1) ∧
      (0 < primalDualVanillaO B delta t → 0 < delta t) := by
  classical
  obtain ⟨hy, hsum⟩ := vanilla_trace_invariants hB delta t
  have hc1 : 0 < (1 + 1 / B) ^ B - 1 := sub_pos.mpr (one_lt_one_add_inv_rpow hB)
  rw [primalDualVanillaO, primalDualVanillaZ, primalDualVanillaTrace_succ, primalDualVanillaStep]
  split_ifs with hcond
  · set ot := min (delta t) (B - (primalDualVanillaTrace B delta t).sumO)
    have ho_nonneg : 0 ≤ ot := le_min (by linarith) (sub_nonneg.mpr hsum)
    have hy_step : (primalDualVanillaTrace B delta t).y ≤
        (primalDualVanillaTrace B delta t).y * (1 + ot / B) +
          ot / (((1 + 1 / B) ^ B - 1) * B) := by
      have h1 : 0 ≤ (primalDualVanillaTrace B delta t).y * (ot / B) := by positivity
      have h2 : 0 ≤ ot / (((1 + 1 / B) ^ B - 1) * B) := by positivity
      linarith
    exact ⟨ho_nonneg, hcond.2.le, hy_step, fun hd1 ↦ (min_le_left _ _).trans hd1,
      fun _ ↦ by linarith⟩
  · exact ⟨le_rfl, le_rfl, le_rfl, fun _ ↦ zero_le_one, fun hpos ↦ (lt_irrefl 0 hpos).elim⟩

private theorem vanilla_dual_ineq {B : ℝ} (hB : 0 < B) (delta : ℕ → ℝ)
    {t T : ℕ} (ht : t < T) (hd1 : delta t ≤ 1) :
    delta t ≤ (primalDualVanillaTrace B delta T).y + primalDualVanillaZ B delta t := by
  classical
  have hy_mono : (primalDualVanillaTrace B delta t).y ≤ (primalDualVanillaTrace B delta T).y :=
    nat_seq_mono_of_step (fun k ↦ (primalDualVanillaTrace B delta k).y)
      (fun k ↦ (vanilla_step_props hB delta k).2.2.1) ht.le
  rw [primalDualVanillaZ, primalDualVanillaStep]
  split_ifs with hcond
  · linarith
  · rw [add_zero]
    rw [not_and_or, not_lt, not_lt] at hcond
    rcases hcond with hy1 | hdy
    · exact hd1.trans (hy1.trans hy_mono)
    · exact (sub_nonpos.mp hdy).trans hy_mono

private theorem vanilla_step_ratio_of_lt_budget {B : ℝ} (hB : 0 < B) (delta : ℕ → ℝ)
    {t T : ℕ} (ht : t < T) (hstrict : (primalDualVanillaTrace B delta T).sumO < B)
    (hd1 : delta t ≤ 1) (eta : ℝ) (heta0 : 0 ≤ eta)
    (heta_le : 0 < primalDualVanillaO B delta t → eta ≤ delta t) :
    let c := (1 + 1 / B) ^ B
    eta * (c - 1) * (B * ((primalDualVanillaTrace B delta (t + 1)).y -
        (primalDualVanillaTrace B delta t).y) + primalDualVanillaZ B delta t) ≤
      c * (primalDualVanillaO B delta t * delta t) := by
  intro c
  classical
  have hc : 1 < c := one_lt_one_add_inv_rpow hB
  obtain ⟨hy, _⟩ := vanilla_trace_invariants hB delta t
  have hsum_mono : (primalDualVanillaTrace B delta (t + 1)).sumO ≤
      (primalDualVanillaTrace B delta T).sumO :=
    nat_seq_mono_of_step (fun k ↦ (primalDualVanillaTrace B delta k).sumO)
      (fun k ↦ by
        rw [vanilla_trace_sumO_succ]
        linarith [(vanilla_step_props hB delta k).1]) (Nat.succ_le_of_lt ht)
  rw [primalDualVanillaO, primalDualVanillaZ, primalDualVanillaTrace_succ, primalDualVanillaStep]
  split_ifs with hcond
  · have hlt_rem : delta t < B - (primalDualVanillaTrace B delta t).sumO := by
      by_contra! hrem
      have hsum_eq : (primalDualVanillaTrace B delta (t + 1)).sumO = B := by
        rw [primalDualVanillaTrace_succ, primalDualVanillaStep]
        split_ifs
        simp only [min_eq_right hrem]
        ring
      linarith
    have hot_eq : min (delta t) (B - (primalDualVanillaTrace B delta t).sumO) = delta t :=
      min_eq_left hlt_rem.le
    have hd_pos : 0 < delta t := by linarith
    have ho_pos : 0 < primalDualVanillaO B delta t := by
      rw [primalDualVanillaO, primalDualVanillaStep]
      split_ifs
      simpa [hot_eq] using hd_pos
    have hc1_ne : c - 1 ≠ 0 := (sub_pos.mpr hc).ne'
    have hB_ne : B ≠ 0 := hB.ne'
    have hstep_eq : B * ((primalDualVanillaTrace B delta t).y * (1 + delta t / B) +
          delta t / ((c - 1) * B) - (primalDualVanillaTrace B delta t).y) +
          (delta t - (primalDualVanillaTrace B delta t).y) =
        delta t / (c - 1) + delta t + (delta t - 1) * (primalDualVanillaTrace B delta t).y := by
      field_simp
      ring
    rw [hot_eq, hstep_eq]
    exact step_dual_mul_le_primal hc hy hd_pos.le hd1 heta0 (heta_le ho_pos)
  · simp

/-- Online primal-dual algorithm without learning constraints, restricted to horizon `Fin T`. -/
noncomputable def primalDualVanilla {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (B : ℝ) (s : Fin T → Fin K) : PrimalDualSolution T :=
  { o := fun t ↦ primalDualVanillaO B (padGap M T s) t
    z := fun t ↦ primalDualVanillaZ B (padGap M T s) t
    yFinal := (primalDualVanillaTrace B (padGap M T s) T).y }

theorem primalDualVanilla_def {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (B : ℝ) (s : Fin T → Fin K) :
    primalDualVanilla M T B s =
      { o := fun t ↦ primalDualVanillaO B (padGap M T s) t
        z := fun t ↦ primalDualVanillaZ B (padGap M T s) t
        yFinal := (primalDualVanillaTrace B (padGap M T s) T).y } := rfl

theorem primalDualVanilla_o_apply {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (B : ℝ) (s : Fin T → Fin K) (t : Fin T) :
    (primalDualVanilla M T B s).o t = primalDualVanillaO B (padGap M T s) t := rfl

theorem primalDualVanilla_z_apply {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (B : ℝ) (s : Fin T → Fin K) (t : Fin T) :
    (primalDualVanilla M T B s).z t = primalDualVanillaZ B (padGap M T s) t := rfl

theorem primalDualVanilla_yFinal_apply {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (B : ℝ) (s : Fin T → Fin K) :
    (primalDualVanilla M T B s).yFinal = (primalDualVanillaTrace B (padGap M T s) T).y := rfl

/-- Primal feasibility of the vanilla online primal-dual algorithm for `0 < B` when
`u^*_k - v^* ≤ 1` for all `k`. -/
theorem primalDualVanilla_primal_feasible {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) {B : ℝ} (hB : 0 < B) (s : Fin T → Fin K)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    IsClairvoyantFeasible T B (primalDualVanilla M T B s).o := by
  rw [primalDualVanilla]
  refine ⟨fun t ↦ ⟨(vanilla_step_props hB (padGap M T s) t).1,
    (vanilla_step_props hB (padGap M T s) t).2.2.2.1 (padGap_le_one M T s hDelta t)⟩, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (primalDualVanillaO B (padGap M T s)), vanilla_sum_range_o]
  exact (vanilla_trace_invariants hB (padGap M T s) T).2

/-- Dual feasibility of `(yFinal, z)` produced by the vanilla online primal-dual algorithm. -/
theorem primalDualVanilla_dual_feasible {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) {B : ℝ} (hB : 0 < B) (s : Fin T → Fin K)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    0 ≤ (primalDualVanilla M T B s).yFinal ∧
      (∀ t, 0 ≤ (primalDualVanilla M T B s).z t) ∧
      ∀ t, M.uStar (s t) - M.vStar ≤
        (primalDualVanilla M T B s).yFinal + (primalDualVanilla M T B s).z t := by
  rw [primalDualVanilla]
  refine ⟨(vanilla_trace_invariants hB (padGap M T s) T).1,
    fun t ↦ (vanilla_step_props hB (padGap M T s) t).2.1, fun t ↦ ?_⟩
  rw [← padGap_apply M T s t]
  exact vanilla_dual_ineq hB (padGap M T s) t.isLt (padGap_le_one M T s hDelta t)

/-- Division-free competitive ratio bound on the net reward gap for the vanilla online
primal-dual algorithm. -/
theorem primalDualVanilla_competitive_gap_mul {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) {B : ℝ} (hB : 0 < B) (s : Fin T → Fin K)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    M.etaMinPos * ((1 + 1 / B) ^ B - 1) * clairvoyantOptVal M T B s ≤
      (1 + 1 / B) ^ B * clairvoyantGapObj M T s (primalDualVanilla M T B s).o := by
  set delta := padGap M T s
  refine primalDual_competitive_of_trace_bounds M T hB s hDelta
    (primalDualVanilla M T B s).o (fun k ↦ (primalDualVanillaTrace B delta k).y)
    (primalDualVanillaZ B delta) (primalDualVanillaO B delta)
    (primalDualVanillaTrace B delta T).sumO rfl
    (vanilla_trace_invariants hB delta T).2 (vanilla_sum_range_o B delta T)
    (fun t ↦ (vanilla_step_props hB delta t).1)
    (fun t ht hpos ↦ etaMinPos_le_padGap_of_pos M T s ht
      ((vanilla_step_props hB delta t).2.2.2.2 hpos))
    (clairvoyantGapObj_eq_sum_range_pad M T s _ _ fun _ ↦ rfl)
    (fun _ ↦ by
      obtain ⟨hyF, hzF, hdualF⟩ := primalDualVanilla_dual_feasible M T hB s hDelta
      have h1 := clairvoyant_weak_duality M T hB.le s hyF hzF hdualF
      have hz_range : ∑ t : Fin T, (primalDualVanilla M T B s).z t =
          ∑ t ∈ Finset.range T, primalDualVanillaZ B delta t :=
        Fin.sum_univ_eq_sum_range (primalDualVanillaZ B delta) T
      rwa [← hz_range])
    (fun hstrict t ht ↦ vanilla_step_ratio_of_lt_budget hB delta ht hstrict
      (padGap_le_one M T s hDelta t) M.etaMinPos M.etaMinPos_nonneg
      (fun hpos ↦ etaMinPos_le_padGap_of_pos M T s ht
        ((vanilla_step_props hB delta t).2.2.2.2 hpos)))

/-- Global competitive ratio bound on the net reward gap for the vanilla online primal-dual
algorithm. -/
theorem primalDualVanilla_competitive_gap {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) {B : ℝ} (hB : 0 < B) (s : Fin T → Fin K)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) * clairvoyantOptVal M T B s ≤
      clairvoyantGapObj M T s (primalDualVanilla M T B s).o :=
  competitive_of_mul_le (zero_lt_one.trans (one_lt_one_add_inv_rpow hB))
    (primalDualVanilla_competitive_gap_mul M T hB s hDelta)

/-- Global competitive ratio bound on the total expected reward objective for the vanilla online
primal-dual algorithm. -/
theorem primalDualVanilla_competitive_reward {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) {B : ℝ} (hB : 0 < B) (s : Fin T → Fin K) (hv : 0 ≤ M.vStar)
    (heta : M.etaMinPos ≤ 1) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) * clairvoyantRewardOptVal M T B s ≤
      clairvoyantRewardObj M T s (primalDualVanilla M T B s).o :=
  competitive_reward_of_gap T (primalDualVanilla_competitive_gap M T hB s hDelta)
    (etaMinPos_mul_one_sub_inv_rpow_le_one M hB heta) hv

/-- Global competitive ratio bound on the total expected reward objective for the vanilla online
primal-dual algorithm under unit-interval rewards `⟨θ_*, φ(s, a)⟩ ∈ [0, 1]`. -/
theorem primalDualVanilla_competitive_reward_of_unit_rewards {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B) (s : Fin T → Fin K)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) * clairvoyantRewardOptVal M T B s ≤
      clairvoyantRewardObj M T s (primalDualVanilla M T B s).o :=
  primalDualVanilla_competitive_reward M T hB s (M.vStar_mem_Icc_of_unit_rewards hReward).1
    (M.etaMinPos_le_one_of_unit_rewards hReward) (M.gap_le_one_of_unit_rewards hReward)

/-- Pointwise comparison form of the total expected reward competitive ratio for the vanilla
online primal-dual algorithm against any Clairvoyant-feasible policy. -/
theorem primalDualVanilla_competitive_reward_of_feasible {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B) (s : Fin T → Fin K)
    (hv : 0 ≤ M.vStar) (heta : M.etaMinPos ≤ 1) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1)
    {o : Fin T → ℝ} (ho : IsClairvoyantFeasible T B o) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) * clairvoyantRewardObj M T s o ≤
      clairvoyantRewardObj M T s (primalDualVanilla M T B s).o := by
  have hc := one_lt_one_add_inv_rpow hB
  have ha : 0 ≤ M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) :=
    mul_nonneg M.etaMinPos_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hc.le (by positivity)))
  exact (mul_le_mul_of_nonneg_left (clairvoyantRewardObj_le_clairvoyantRewardOptVal M ho) ha).trans
    (primalDualVanilla_competitive_reward M T hB s hv heta hDelta)

end VanillaPrimalDual

section LearnPrimalDual

/-- Step 1 candidate selection `(beta'_t, e_t)` in the learning-constrained online primal-dual
algorithm. -/
noncomputable def primalDualLearnCandidate
    (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) (y : ℝ) : ℝ × ℝ :=
  let := Classical.propDecidable
  if ¬ sameAct t ∧ beta0 t < d t ∧ 0 < delta t then
    if delta t - y ≤ 0 then (d t, 0)
    else (beta0 t, 1 / d t - beta0 t / d t ^ 2)
  else
    (d t, 0)

theorem primalDualLearnCandidate_def
    (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) (y : ℝ) :
    primalDualLearnCandidate sameAct delta d beta0 t y =
      let := Classical.propDecidable
      if ¬ sameAct t ∧ beta0 t < d t ∧ 0 < delta t then
        if delta t - y ≤ 0 then (d t, 0) else (beta0 t, 1 / d t - beta0 t / d t ^ 2)
      else (d t, 0) := rfl

/-- Single-step transition `(nextState, o_t, z_t, e_t, betaFinal_t)` of the online primal-dual
algorithm with per-step learning constraints at time `t : ℕ`. -/
noncomputable def primalDualLearnStep
    (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ)
    (st : PrimalDualState) : PrimalDualState × ℝ × ℝ × ℝ × ℝ :=
  let := Classical.propDecidable
  let cand := primalDualLearnCandidate sameAct delta d beta0 t st.y
  if st.y < 1 ∧ 0 < delta t - st.y + d t * cand.2 then
    (⟨st.y * (1 + min (delta t + d t * cand.2) (min (B - st.sumO) 1) / B) +
        min (delta t + d t * cand.2) (min (B - st.sumO) 1) / (((1 + 1 / B) ^ B - 1) * B),
      st.sumO + min (delta t + d t * cand.2) (min (B - st.sumO) 1)⟩,
     min (delta t + d t * cand.2) (min (B - st.sumO) 1),
     delta t - st.y + d t * cand.2,
     cand.2,
     max cand.1 (d t * (1 - B + st.sumO)))
  else
    (st, 0, 0, cand.2, d t)

theorem primalDualLearnStep_def (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ)
    (st : PrimalDualState) :
    primalDualLearnStep B sameAct delta d beta0 t st =
      let := Classical.propDecidable
      let cand := primalDualLearnCandidate sameAct delta d beta0 t st.y
      if st.y < 1 ∧ 0 < delta t - st.y + d t * cand.2 then
        (⟨st.y * (1 + min (delta t + d t * cand.2) (min (B - st.sumO) 1) / B) +
            min (delta t + d t * cand.2) (min (B - st.sumO) 1) /
              (((1 + 1 / B) ^ B - 1) * B),
          st.sumO + min (delta t + d t * cand.2) (min (B - st.sumO) 1)⟩,
         min (delta t + d t * cand.2) (min (B - st.sumO) 1),
         delta t - st.y + d t * cand.2, cand.2, max cand.1 (d t * (1 - B + st.sumO)))
      else (st, 0, 0, cand.2, d t) := rfl

/-- State trajectory of the learning-constrained online primal-dual algorithm over `ℕ`. -/
noncomputable def primalDualLearnTrace
    (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) : ℕ → PrimalDualState
  | 0 => ⟨0, 0⟩
  | t + 1 => (primalDualLearnStep B sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t)).1

@[simp] theorem primalDualLearnTrace_zero (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) :
    primalDualLearnTrace B sameAct delta d beta0 0 = ⟨0, 0⟩ := rfl

theorem primalDualLearnTrace_succ (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) :
    primalDualLearnTrace B sameAct delta d beta0 (t + 1) =
      (primalDualLearnStep B sameAct delta d beta0 t
        (primalDualLearnTrace B sameAct delta d beta0 t)).1 := rfl

/-- Reveal probability `o_t` at step `t : ℕ` for the learning-constrained algorithm. -/
noncomputable def primalDualLearnO
    (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) : ℝ :=
  (primalDualLearnStep B sameAct delta d beta0 t
    (primalDualLearnTrace B sameAct delta d beta0 t)).2.1

theorem primalDualLearnO_def (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) :
    primalDualLearnO B sameAct delta d beta0 t = (primalDualLearnStep B sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t)).2.1 := rfl

/-- Dual step variable `z_t` at step `t : ℕ` for the learning-constrained algorithm. -/
noncomputable def primalDualLearnZ
    (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) : ℝ :=
  (primalDualLearnStep B sameAct delta d beta0 t
    (primalDualLearnTrace B sameAct delta d beta0 t)).2.2.1

theorem primalDualLearnZ_def (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) :
    primalDualLearnZ B sameAct delta d beta0 t = (primalDualLearnStep B sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t)).2.2.1 := rfl

/-- Dual learning-constraint multiplier `e_t` at step `t : ℕ`. -/
noncomputable def primalDualLearnE
    (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) : ℝ :=
  (primalDualLearnStep B sameAct delta d beta0 t
    (primalDualLearnTrace B sameAct delta d beta0 t)).2.2.2.1

theorem primalDualLearnE_def (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) :
    primalDualLearnE B sameAct delta d beta0 t = (primalDualLearnStep B sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t)).2.2.2.1 := rfl

/-- Auto-adjusted learning threshold `β_t` at step `t : ℕ`. -/
noncomputable def primalDualLearnBeta
    (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) : ℝ :=
  (primalDualLearnStep B sameAct delta d beta0 t
    (primalDualLearnTrace B sameAct delta d beta0 t)).2.2.2.2

theorem primalDualLearnBeta_def (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) :
    primalDualLearnBeta B sameAct delta d beta0 t = (primalDualLearnStep B sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t)).2.2.2.2 := rfl

private theorem learn_candidate_props
    (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) (y : ℝ)
    (hd0 : 0 ≤ d t) (hb0 : 0 ≤ beta0 t) :
    let cand := primalDualLearnCandidate sameAct delta d beta0 t y
    0 ≤ cand.1 ∧ 0 ≤ cand.2 ∧ cand.1 ≤ d t ∧ (cand.2 = 0 → cand.1 = d t) ∧
      (cand.2 = 0 ∨ (¬ sameAct t ∧ beta0 t < d t ∧ 0 < delta t ∧ y < delta t ∧
        cand.1 = beta0 t ∧ cand.2 = 1 / d t - beta0 t / d t ^ 2 ∧
        d t * cand.2 = 1 - beta0 t / d t)) := by
  classical
  rw [primalDualLearnCandidate]
  split_ifs with h1 h2
  · exact ⟨hd0, le_rfl, le_rfl, fun _ ↦ rfl, Or.inl rfl⟩
  · obtain ⟨hact, hbd, hd_pos⟩ := h1
    have hd_pos' : 0 < d t := lt_of_le_of_lt hb0 hbd
    have he_pos : 0 < 1 / d t - beta0 t / d t ^ 2 := by
      rw [sub_pos]
      have hdiv : beta0 t / d t ^ 2 < d t / d t ^ 2 :=
        div_lt_div_of_pos_right hbd (sq_pos_of_pos hd_pos')
      have hsq : d t / d t ^ 2 = 1 / d t := by field_simp
      rwa [hsq] at hdiv
    have hde : d t * (1 / d t - beta0 t / d t ^ 2) = 1 - beta0 t / d t := by field_simp
    refine ⟨hb0, he_pos.le, hbd.le, fun he0 ↦ absurd he0 he_pos.ne',
      Or.inr ⟨hact, hbd, hd_pos, by linarith, rfl, rfl, hde⟩⟩
  · exact ⟨hd0, le_rfl, le_rfl, fun _ ↦ rfl, Or.inl rfl⟩

private theorem learn_trace_sumO_succ
    (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) :
    (primalDualLearnTrace B sameAct delta d beta0 (t + 1)).sumO =
      (primalDualLearnTrace B sameAct delta d beta0 t).sumO +
        primalDualLearnO B sameAct delta d beta0 t := by
  classical
  rw [primalDualLearnTrace_succ, primalDualLearnO, primalDualLearnStep]
  split_ifs <;> simp

private theorem learn_sum_range_o
    (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ Finset.range t, primalDualLearnO B sameAct delta d beta0 i =
      (primalDualLearnTrace B sameAct delta d beta0 t).sumO := by
  induction t with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, learn_trace_sumO_succ]

private theorem learn_trace_invariants {B : ℝ} (hB : 0 < B)
    (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ)
    (hd0 : ∀ t, 0 ≤ d t) (hb0 : ∀ t, 0 ≤ beta0 t) :
    ∀ t, 0 ≤ (primalDualLearnTrace B sameAct delta d beta0 t).y ∧
      (primalDualLearnTrace B sameAct delta d beta0 t).sumO ≤ B := by
  intro t
  induction t with
  | zero => simp [hB.le]
  | succ k ih =>
    obtain ⟨hy, hsum⟩ := ih
    classical
    obtain ⟨_, he_nonneg, _⟩ :=
      learn_candidate_props sameAct delta d beta0 k
        (primalDualLearnTrace B sameAct delta d beta0 k).y (hd0 k) (hb0 k)
    rw [primalDualLearnTrace_succ, primalDualLearnStep]
    split_ifs with hcond
    · set ot := min (delta k + d k *
          (primalDualLearnCandidate sameAct delta d beta0 k
            (primalDualLearnTrace B sameAct delta d beta0 k).y).2)
        (min (B - (primalDualLearnTrace B sameAct delta d beta0 k).sumO) 1)
      have ho_nonneg : 0 ≤ ot :=
        le_min (by linarith) (le_min (sub_nonneg.mpr hsum) zero_le_one)
      have hc1 : 0 < (1 + 1 / B) ^ B - 1 := sub_pos.mpr (one_lt_one_add_inv_rpow hB)
      refine ⟨by positivity, ?_⟩
      linarith [(min_le_right (delta k + d k * (primalDualLearnCandidate sameAct delta d beta0 k
        (primalDualLearnTrace B sameAct delta d beta0 k).y).2)
        (min (B - (primalDualLearnTrace B sameAct delta d beta0 k).sumO) 1)).trans
        (min_le_left _ _)]
    · exact ⟨hy, hsum⟩

private theorem learn_step_props {B : ℝ} (hB : 0 < B)
    (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ)
    (hd0 : ∀ t, 0 ≤ d t) (hb0 : ∀ t, 0 ≤ beta0 t) (t : ℕ) :
    0 ≤ primalDualLearnO B sameAct delta d beta0 t ∧
      primalDualLearnO B sameAct delta d beta0 t ≤ 1 ∧
      0 ≤ primalDualLearnZ B sameAct delta d beta0 t ∧
      0 ≤ primalDualLearnE B sameAct delta d beta0 t ∧
      (primalDualLearnTrace B sameAct delta d beta0 t).y ≤
        (primalDualLearnTrace B sameAct delta d beta0 (t + 1)).y ∧
      d t * (1 - primalDualLearnO B sameAct delta d beta0 t) ≤
        primalDualLearnBeta B sameAct delta d beta0 t ∧
      (0 < primalDualLearnO B sameAct delta d beta0 t → 0 < delta t) := by
  classical
  obtain ⟨hy, hsum⟩ := learn_trace_invariants hB sameAct delta d beta0 hd0 hb0 t
  have hc1 : 0 < (1 + 1 / B) ^ B - 1 := sub_pos.mpr (one_lt_one_add_inv_rpow hB)
  obtain ⟨hcand1_nonneg, hcand2_nonneg, _, hcand_of_zero, hcand_cases⟩ :=
    learn_candidate_props sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t).y (hd0 t) (hb0 t)
  rw [primalDualLearnO, primalDualLearnZ, primalDualLearnE, primalDualLearnBeta,
    primalDualLearnTrace_succ, primalDualLearnStep]
  split_ifs with hcond
  · set cand := primalDualLearnCandidate sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t).y
    set ot := min (delta t + d t * cand.2)
      (min (B - (primalDualLearnTrace B sameAct delta d beta0 t).sumO) 1)
    have ho_nonneg : 0 ≤ ot :=
      le_min (by linarith) (le_min (sub_nonneg.mpr hsum) zero_le_one)
    have ho_le_one : ot ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hy_step : (primalDualLearnTrace B sameAct delta d beta0 t).y ≤
        (primalDualLearnTrace B sameAct delta d beta0 t).y * (1 + ot / B) +
          ot / (((1 + 1 / B) ^ B - 1) * B) := by
      have h1 : 0 ≤ (primalDualLearnTrace B sameAct delta d beta0 t).y * (ot / B) := by positivity
      have h2 : 0 ≤ ot / (((1 + 1 / B) ^ B - 1) * B) := by positivity
      linarith
    have hd_pos : 0 < delta t := by
      rcases hcand_cases with he0 | ⟨_, _, hd_pos, _⟩
      · rw [he0, mul_zero, add_zero] at hcond
        linarith
      · exact hd_pos
    have hlearn_ineq : d t * (1 - ot) ≤
        max cand.1 (d t * (1 - B + (primalDualLearnTrace B sameAct delta d beta0 t).sumO)) := by
      rcases le_total (delta t + d t * cand.2)
          (min (B - (primalDualLearnTrace B sameAct delta d beta0 t).sumO) 1) with hcase | hcase
      · rw [show ot = delta t + d t * cand.2 from min_eq_left hcase]
        refine le_trans ?_ (le_max_left _ _)
        rcases hcand_cases with he0 | ⟨_, hbd, _, _, hcand1_eq, _, hde⟩
        · rw [he0, mul_zero, add_zero, hcand_of_zero he0]
          exact mul_le_of_le_one_right (hd0 t) (sub_le_self 1 hd_pos.le)
        · rw [hcand1_eq, hde]
          have hd_pos' : 0 < d t := lt_of_le_of_lt (hb0 t) hbd
          have hcalc : d t * (1 - (delta t + (1 - beta0 t / d t))) =
              beta0 t - d t * delta t := by
            field_simp
            ring
          rw [hcalc]
          linarith [mul_nonneg hd_pos'.le hd_pos.le]
      · rw [show ot = min (B - (primalDualLearnTrace B sameAct delta d beta0 t).sumO) 1 from
          min_eq_right hcase]
        rcases le_total (B - (primalDualLearnTrace B sameAct delta d beta0 t).sumO) 1 with
          hrem | hrem
        · rw [min_eq_left hrem,
            show 1 - (B - (primalDualLearnTrace B sameAct delta d beta0 t).sumO) =
              1 - B + (primalDualLearnTrace B sameAct delta d beta0 t).sumO by ring]
          exact le_max_right _ _
        · rw [min_eq_right hrem, sub_self, mul_zero]
          exact le_trans hcand1_nonneg (le_max_left _ _)
    exact ⟨ho_nonneg, ho_le_one, hcond.2.le, hcand2_nonneg, hy_step, hlearn_ineq, fun _ ↦ hd_pos⟩
  · refine ⟨le_rfl, zero_le_one, le_rfl, hcand2_nonneg, le_rfl, ?_,
      fun hpos ↦ (lt_irrefl 0 hpos).elim⟩
    rw [sub_zero, mul_one]

private theorem learn_dual_ineq {B : ℝ} (hB : 0 < B)
    (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ)
    (hd0 : ∀ t, 0 ≤ d t) (hb0 : ∀ t, 0 ≤ beta0 t)
    {t T : ℕ} (ht : t < T) (hd1 : delta t ≤ 1) :
    delta t ≤ (primalDualLearnTrace B sameAct delta d beta0 T).y +
      primalDualLearnZ B sameAct delta d beta0 t -
      d t * primalDualLearnE B sameAct delta d beta0 t := by
  classical
  have hy_mono : (primalDualLearnTrace B sameAct delta d beta0 t).y ≤
      (primalDualLearnTrace B sameAct delta d beta0 T).y :=
    nat_seq_mono_of_step (fun k ↦ (primalDualLearnTrace B sameAct delta d beta0 k).y)
      (fun k ↦ (learn_step_props hB sameAct delta d beta0 hd0 hb0 k).2.2.2.2.1) ht.le
  obtain ⟨_, _, _, _, hcand_cases⟩ :=
    learn_candidate_props sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t).y (hd0 t) (hb0 t)
  rw [primalDualLearnZ, primalDualLearnE, primalDualLearnStep]
  split_ifs with hcond
  · linarith
  · have he0 : (primalDualLearnCandidate sameAct delta d beta0 t
        (primalDualLearnTrace B sameAct delta d beta0 t).y).2 = 0 := by
      rcases hcand_cases with hzero | ⟨_, hbd, _, hy_lt, _, _, hde⟩
      · exact hzero
      · exfalso
        rw [not_and_or, not_lt, not_lt] at hcond
        rcases hcond with hy1 | hle
        · linarith
        · have hde_nonneg : 0 ≤ d t * (primalDualLearnCandidate sameAct delta d beta0 t
              (primalDualLearnTrace B sameAct delta d beta0 t).y).2 := by
            rw [hde]
            exact sub_nonneg.mpr (div_le_one_of_le₀ hbd.le (hd0 t))
          linarith
    rw [he0, mul_zero, add_zero, sub_zero]
    rw [not_and_or, not_lt, not_lt] at hcond
    rcases hcond with hy1 | hle
    · exact hd1.trans (hy1.trans hy_mono)
    · rw [he0, mul_zero, add_zero, sub_nonpos] at hle
      exact hle.trans hy_mono

private noncomputable def learnAdjustedZ
    (B : ℝ) (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ) (t : ℕ) : ℝ :=
  let := Classical.propDecidable
  let st := primalDualLearnTrace B sameAct delta d beta0 t
  let et := (primalDualLearnCandidate sameAct delta d beta0 t st.y).2
  if st.y < 1 ∧ 0 < delta t - st.y + d t * et then
    if delta t + d t * et ≤ 1 then delta t - st.y + d t * et else 1 - st.y
  else
    0

private theorem learn_adjusted_dual_feasible {B : ℝ} (hB : 0 < B)
    (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ)
    (hd0 : ∀ t, 0 ≤ d t) (hb0 : ∀ t, 0 ≤ beta0 t)
    {t T : ℕ} (ht : t < T) (hd1 : delta t ≤ 1) :
    0 ≤ learnAdjustedZ B sameAct delta d beta0 t ∧
      delta t ≤ (primalDualLearnTrace B sameAct delta d beta0 T).y +
        learnAdjustedZ B sameAct delta d beta0 t := by
  classical
  have hy_mono : (primalDualLearnTrace B sameAct delta d beta0 t).y ≤
      (primalDualLearnTrace B sameAct delta d beta0 T).y :=
    nat_seq_mono_of_step (fun k ↦ (primalDualLearnTrace B sameAct delta d beta0 k).y)
      (fun k ↦ (learn_step_props hB sameAct delta d beta0 hd0 hb0 k).2.2.2.2.1) ht.le
  obtain ⟨_, he_nonneg, _⟩ :=
    learn_candidate_props sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t).y (hd0 t) (hb0 t)
  rw [learnAdjustedZ]
  split_ifs with hcond h1
  · refine ⟨hcond.2.le, ?_⟩
    have hde : 0 ≤ d t * (primalDualLearnCandidate sameAct delta d beta0 t
        (primalDualLearnTrace B sameAct delta d beta0 t).y).2 :=
      mul_nonneg (hd0 t) he_nonneg
    linarith
  · exact ⟨by linarith, by linarith⟩
  · refine ⟨le_rfl, ?_⟩
    rw [add_zero]
    rw [not_and_or, not_lt, not_lt] at hcond
    rcases hcond with hy1 | hle
    · exact hd1.trans (hy1.trans hy_mono)
    · have hde : 0 ≤ d t * (primalDualLearnCandidate sameAct delta d beta0 t
          (primalDualLearnTrace B sameAct delta d beta0 t).y).2 :=
        mul_nonneg (hd0 t) he_nonneg
      linarith

private theorem learn_lt_rem_of_lt_budget {B : ℝ} (hB : 0 < B)
    (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ)
    (hd0 : ∀ t, 0 ≤ d t) (hb0 : ∀ t, 0 ≤ beta0 t)
    {t T : ℕ} (ht : t < T)
    (hstrict : (primalDualLearnTrace B sameAct delta d beta0 T).sumO < B)
    (hcond : (primalDualLearnTrace B sameAct delta d beta0 t).y < 1 ∧
      0 < delta t - (primalDualLearnTrace B sameAct delta d beta0 t).y +
        d t * (primalDualLearnCandidate sameAct delta d beta0 t
          (primalDualLearnTrace B sameAct delta d beta0 t).y).2) :
    min (delta t + d t * (primalDualLearnCandidate sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t).y).2) 1 <
      B - (primalDualLearnTrace B sameAct delta d beta0 t).sumO := by
  classical
  by_contra! hrem
  have hot_eq : min (delta t + d t * (primalDualLearnCandidate sameAct delta d beta0 t
      (primalDualLearnTrace B sameAct delta d beta0 t).y).2)
      (min (B - (primalDualLearnTrace B sameAct delta d beta0 t).sumO) 1) =
      B - (primalDualLearnTrace B sameAct delta d beta0 t).sumO := by
    rw [min_comm (B - (primalDualLearnTrace B sameAct delta d beta0 t).sumO) 1,
      ← min_assoc, min_eq_right hrem]
  have hsum_eq : (primalDualLearnTrace B sameAct delta d beta0 (t + 1)).sumO = B := by
    rw [primalDualLearnTrace_succ, primalDualLearnStep]
    split_ifs
    rw [hot_eq]
    ring
  have hsum_mono : (primalDualLearnTrace B sameAct delta d beta0 (t + 1)).sumO ≤
      (primalDualLearnTrace B sameAct delta d beta0 T).sumO :=
    nat_seq_mono_of_step (fun k ↦ (primalDualLearnTrace B sameAct delta d beta0 k).sumO)
      (fun k ↦ by
        rw [learn_trace_sumO_succ]
        linarith [(learn_step_props hB sameAct delta d beta0 hd0 hb0 k).1])
      (Nat.succ_le_of_lt ht)
  linarith

private theorem learn_step_ratio_core {B c y sumO delta et eta zVal : ℝ}
    (hB : 0 < B) (hc : 1 < c) (hy : 0 ≤ y) (heta0 : 0 ≤ eta)
    (hcond : y < 1 ∧ 0 < delta - y + et)
    (hlt_rem : min (delta + et) 1 < B - sumO)
    (hz : zVal = min (delta + et) 1 - y) (heta_le : eta ≤ delta) :
    let ot := min (delta + et) (min (B - sumO) 1)
    let y' := y * (1 + ot / B) + ot / ((c - 1) * B)
    eta * (c - 1) * (B * (y' - y) + zVal) ≤ c * (ot * delta) := by
  intro ot y'
  have hot_eq : ot = min (delta + et) 1 := by
    dsimp only [ot]
    rw [min_comm (B - sumO) 1, ← min_assoc, min_eq_left hlt_rem.le]
  set m := min (delta + et) 1
  have hm_pos : 0 < m := lt_min (by linarith) zero_lt_one
  have hm_le : m ≤ 1 := min_le_right _ _
  have hc1_ne : c - 1 ≠ 0 := (sub_pos.mpr hc).ne'
  have hB_ne : B ≠ 0 := hB.ne'
  dsimp only [y']
  rw [hot_eq, hz]
  have hstep_eq : B * (y * (1 + m / B) + m / ((c - 1) * B) - y) + (m - y) =
      m / (c - 1) + m + (m - 1) * y := by
    field_simp
    ring
  rw [hstep_eq]
  exact step_dual_mul_le_primal hc hy hm_pos.le hm_le heta0 heta_le

private theorem learn_step_ratio_of_lt_budget {B : ℝ} (hB : 0 < B)
    (sameAct : ℕ → Prop) (delta d beta0 : ℕ → ℝ)
    (hd0 : ∀ t, 0 ≤ d t) (hb0 : ∀ t, 0 ≤ beta0 t)
    {t T : ℕ} (ht : t < T)
    (hstrict : (primalDualLearnTrace B sameAct delta d beta0 T).sumO < B)
    (eta : ℝ) (heta0 : 0 ≤ eta)
    (heta_le : 0 < primalDualLearnO B sameAct delta d beta0 t → eta ≤ delta t) :
    let c := (1 + 1 / B) ^ B
    eta * (c - 1) * (B * ((primalDualLearnTrace B sameAct delta d beta0 (t + 1)).y -
        (primalDualLearnTrace B sameAct delta d beta0 t).y) +
        learnAdjustedZ B sameAct delta d beta0 t) ≤
      c * (primalDualLearnO B sameAct delta d beta0 t * delta t) := by
  intro c
  classical
  have hc : 1 < c := one_lt_one_add_inv_rpow hB
  obtain ⟨hy, _⟩ := learn_trace_invariants hB sameAct delta d beta0 hd0 hb0 t
  rw [primalDualLearnO, primalDualLearnTrace_succ, primalDualLearnStep, learnAdjustedZ]
  split_ifs with hcond h1
  · have hlt_rem := learn_lt_rem_of_lt_budget hB sameAct delta d beta0 hd0 hb0 ht hstrict hcond
    refine learn_step_ratio_core hB hc hy heta0 hcond hlt_rem ?_ (heta_le ?_)
    · rw [min_eq_left h1]
      ring
    · rw [primalDualLearnO, primalDualLearnStep]
      split_ifs
      rw [min_comm (B - _) 1, ← min_assoc, min_eq_left hlt_rem.le]
      exact lt_min (by linarith) zero_lt_one
  · have hlt_rem := learn_lt_rem_of_lt_budget hB sameAct delta d beta0 hd0 hb0 ht hstrict hcond
    refine learn_step_ratio_core hB hc hy heta0 hcond hlt_rem ?_ (heta_le ?_)
    · rw [min_eq_right (not_le.mp h1).le]
    · rw [primalDualLearnO, primalDualLearnStep]
      split_ifs
      rw [min_comm (B - _) 1, ← min_assoc, min_eq_left hlt_rem.le]
      exact lt_min (by linarith) zero_lt_one
  · simp

/-- Online primal-dual algorithm with adaptive per-step learning constraints, restricted to
horizon `Fin T`. -/
noncomputable def primalDualWithLearn {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ)
    (s : Fin T → Fin K) : PrimalDualLearnSolution T :=
  { o := fun t ↦ primalDualLearnO B (padSameAct T tildeA hatA)
      (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) t
    z := fun t ↦ primalDualLearnZ B (padSameAct T tildeA hatA)
      (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) t
    e := fun t ↦ primalDualLearnE B (padSameAct T tildeA hatA)
      (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) t
    betaFinal := fun t ↦ primalDualLearnBeta B (padSameAct T tildeA hatA)
      (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) t
    yFinal := (primalDualLearnTrace B (padSameAct T tildeA hatA)
      (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) T).y }

theorem primalDualWithLearn_def {K A d : ℕ} (M : LinearContextualBandit K A d) (T : ℕ) (B : ℝ)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (s : Fin T → Fin K) :
    primalDualWithLearn M T B tildeA hatA beta0 s =
      { o := fun t ↦ primalDualLearnO B (padSameAct T tildeA hatA)
          (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) t
        z := fun t ↦ primalDualLearnZ B (padSameAct T tildeA hatA)
          (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) t
        e := fun t ↦ primalDualLearnE B (padSameAct T tildeA hatA)
          (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) t
        betaFinal := fun t ↦ primalDualLearnBeta B (padSameAct T tildeA hatA)
          (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) t
        yFinal := (primalDualLearnTrace B (padSameAct T tildeA hatA)
          (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) T).y } := rfl

theorem primalDualWithLearn_o_apply {K A d : ℕ} (M : LinearContextualBandit K A d) (T : ℕ) (B : ℝ)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (s : Fin T → Fin K) (t : Fin T) :
    (primalDualWithLearn M T B tildeA hatA beta0 s).o t =
      primalDualLearnO B (padSameAct T tildeA hatA) (padGap M T s)
        (padLearnDiff M T tildeA hatA) (padBeta beta0) t := rfl

theorem primalDualWithLearn_z_apply {K A d : ℕ} (M : LinearContextualBandit K A d) (T : ℕ) (B : ℝ)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (s : Fin T → Fin K) (t : Fin T) :
    (primalDualWithLearn M T B tildeA hatA beta0 s).z t =
      primalDualLearnZ B (padSameAct T tildeA hatA) (padGap M T s)
        (padLearnDiff M T tildeA hatA) (padBeta beta0) t := rfl

theorem primalDualWithLearn_e_apply {K A d : ℕ} (M : LinearContextualBandit K A d) (T : ℕ) (B : ℝ)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (s : Fin T → Fin K) (t : Fin T) :
    (primalDualWithLearn M T B tildeA hatA beta0 s).e t =
      primalDualLearnE B (padSameAct T tildeA hatA) (padGap M T s)
        (padLearnDiff M T tildeA hatA) (padBeta beta0) t := rfl

theorem primalDualWithLearn_betaFinal_apply {K A d : ℕ} (M : LinearContextualBandit K A d) (T : ℕ)
    (B : ℝ) (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (s : Fin T → Fin K) (t : Fin T) :
    (primalDualWithLearn M T B tildeA hatA beta0 s).betaFinal t =
      primalDualLearnBeta B (padSameAct T tildeA hatA) (padGap M T s)
        (padLearnDiff M T tildeA hatA) (padBeta beta0) t := rfl

theorem primalDualWithLearn_yFinal_apply {K A d : ℕ} (M : LinearContextualBandit K A d) (T : ℕ)
    (B : ℝ) (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (s : Fin T → Fin K) :
    (primalDualWithLearn M T B tildeA hatA beta0 s).yFinal =
      (primalDualLearnTrace B (padSameAct T tildeA hatA) (padGap M T s)
        (padLearnDiff M T tildeA hatA) (padBeta beta0) T).y := rfl

/-- Primal feasibility of the learning-constrained online primal-dual algorithm: for `0 < B` and
`0 ≤ beta0 t`, the output `(res.betaFinal, res.o)` satisfies `IsModifiedClairvoyantFeasible`. -/
theorem primalDualWithLearn_primal_feasible {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) {B : ℝ} (hB : 0 < B) (tildeA hatA : Fin T → Fin A)
    (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t) (s : Fin T → Fin K) :
    let res := primalDualWithLearn M T B tildeA hatA beta0 s
    IsModifiedClairvoyantFeasible M T B tildeA hatA res.betaFinal res.o := by
  dsimp only
  rw [primalDualWithLearn]
  have hd0 := padLearnDiff_nonneg M T tildeA hatA
  have hb0 := padBeta_nonneg beta0 hBeta
  refine ⟨⟨fun t ↦ ⟨(learn_step_props hB _ _ _ _ hd0 hb0 t).1,
      (learn_step_props hB _ _ _ _ hd0 hb0 t).2.1⟩, ?_⟩, fun t ↦ ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (primalDualLearnO B _ _ _ _), learn_sum_range_o]
    exact (learn_trace_invariants hB _ _ _ _ hd0 hb0 T).2
  · have hstep := (learn_step_props hB (padSameAct T tildeA hatA)
      (padGap M T s) (padLearnDiff M T tildeA hatA) (padBeta beta0) hd0 hb0 t).2.2.2.2.2.1
    rwa [← padLearnDiff_apply M T tildeA hatA t]

/-- Dual feasibility of `(res.yFinal, res.z, res.e)` produced by the learning-constrained
online primal-dual algorithm. -/
theorem primalDualWithLearn_dual_feasible {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) {B : ℝ} (hB : 0 < B) (tildeA hatA : Fin T → Fin A)
    (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    let res := primalDualWithLearn M T B tildeA hatA beta0 s
    0 ≤ res.yFinal ∧ (∀ t, 0 ≤ res.z t) ∧ (∀ t, 0 ≤ res.e t) ∧
      ∀ t, M.uStar (s t) - M.vStar ≤
        res.yFinal + res.z t - M.learnDiff (tildeA t) (hatA t) * res.e t := by
  dsimp only
  rw [primalDualWithLearn]
  have hd0 := padLearnDiff_nonneg M T tildeA hatA
  have hb0 := padBeta_nonneg beta0 hBeta
  refine ⟨(learn_trace_invariants hB _ _ _ _ hd0 hb0 T).1,
    fun t ↦ (learn_step_props hB _ _ _ _ hd0 hb0 t).2.2.1,
    fun t ↦ (learn_step_props hB _ _ _ _ hd0 hb0 t).2.2.2.1, fun t ↦ ?_⟩
  rw [← padGap_apply M T s t, ← padLearnDiff_apply M T tildeA hatA t]
  exact learn_dual_ineq hB (padSameAct T tildeA hatA) (padGap M T s)
    (padLearnDiff M T tildeA hatA) (padBeta beta0) hd0 hb0 t.isLt (padGap_le_one M T s hDelta t)

/-- Division-free global competitive ratio bound against the unrestricted Clairvoyant net
reward-gap benchmark for the learning-constrained online primal-dual algorithm. -/
theorem primalDualWithLearn_competitive_clairvoyant_gap_mul {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    M.etaMinPos * ((1 + 1 / B) ^ B - 1) * clairvoyantOptVal M T B s ≤
      (1 + 1 / B) ^ B *
        clairvoyantGapObj M T s (primalDualWithLearn M T B tildeA hatA beta0 s).o := by
  set sameAct := padSameAct T tildeA hatA
  set delta := padGap M T s
  set dVec := padLearnDiff M T tildeA hatA
  set b0 := padBeta beta0
  have hd0 := padLearnDiff_nonneg M T tildeA hatA
  have hb0 := padBeta_nonneg beta0 hBeta
  refine primalDual_competitive_of_trace_bounds M T hB s hDelta
    (primalDualWithLearn M T B tildeA hatA beta0 s).o
    (fun k ↦ (primalDualLearnTrace B sameAct delta dVec b0 k).y)
    (learnAdjustedZ B sameAct delta dVec b0) (primalDualLearnO B sameAct delta dVec b0)
    (primalDualLearnTrace B sameAct delta dVec b0 T).sumO rfl
    (learn_trace_invariants hB sameAct delta dVec b0 hd0 hb0 T).2
    (learn_sum_range_o B sameAct delta dVec b0 T)
    (fun t ↦ (learn_step_props hB sameAct delta dVec b0 hd0 hb0 t).1)
    (fun t ht hpos ↦ etaMinPos_le_padGap_of_pos M T s ht
      ((learn_step_props hB sameAct delta dVec b0 hd0 hb0 t).2.2.2.2.2.2 hpos))
    (clairvoyantGapObj_eq_sum_range_pad M T s _ _ fun _ ↦ rfl)
    (fun _ ↦ by
      have hyF : 0 ≤ (primalDualLearnTrace B sameAct delta dVec b0 T).y :=
        (learn_trace_invariants hB sameAct delta dVec b0 hd0 hb0 T).1
      have hzF : ∀ t : Fin T, 0 ≤ learnAdjustedZ B sameAct delta dVec b0 t :=
        fun t ↦ (learn_adjusted_dual_feasible hB sameAct delta dVec b0 hd0 hb0 t.isLt
          (padGap_le_one M T s hDelta t)).1
      have hdualF : ∀ t : Fin T, M.uStar (s t) - M.vStar ≤
          (primalDualLearnTrace B sameAct delta dVec b0 T).y +
            learnAdjustedZ B sameAct delta dVec b0 t := by
        intro t
        rw [← padGap_apply M T s t]
        exact (learn_adjusted_dual_feasible hB sameAct delta dVec b0 hd0 hb0 t.isLt
          (padGap_le_one M T s hDelta t)).2
      have h1 := clairvoyant_weak_duality M T hB.le s hyF hzF hdualF
      have hz_range : ∑ t : Fin T, learnAdjustedZ B sameAct delta dVec b0 t =
          ∑ t ∈ Finset.range T, learnAdjustedZ B sameAct delta dVec b0 t :=
        Fin.sum_univ_eq_sum_range (learnAdjustedZ B sameAct delta dVec b0) T
      rwa [hz_range] at h1)
    (fun hstrict t ht ↦ learn_step_ratio_of_lt_budget hB sameAct delta dVec b0 hd0 hb0 ht
      hstrict M.etaMinPos M.etaMinPos_nonneg
      (fun hpos ↦ etaMinPos_le_padGap_of_pos M T s ht
        ((learn_step_props hB sameAct delta dVec b0 hd0 hb0 t).2.2.2.2.2.2 hpos)))

/-- Global competitive ratio bound against the unrestricted Clairvoyant net reward-gap
benchmark for the learning-constrained online primal-dual algorithm. -/
theorem primalDualWithLearn_competitive_clairvoyant_gap {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) * clairvoyantOptVal M T B s ≤
      clairvoyantGapObj M T s (primalDualWithLearn M T B tildeA hatA beta0 s).o :=
  competitive_of_mul_le (zero_lt_one.trans (one_lt_one_add_inv_rpow hB))
    (primalDualWithLearn_competitive_clairvoyant_gap_mul M T hB tildeA hatA beta0 hBeta s hDelta)

/-- Division-free global competitive ratio bound against the Modified Clairvoyant net reward-gap
benchmark for the learning-constrained online primal-dual algorithm. -/
theorem primalDualWithLearn_competitive_gap_mul {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    let res := primalDualWithLearn M T B tildeA hatA beta0 s
    M.etaMinPos * ((1 + 1 / B) ^ B - 1) *
        modifiedClairvoyantOptVal M T B tildeA hatA res.betaFinal s ≤
      (1 + 1 / B) ^ B * clairvoyantGapObj M T s res.o := by
  dsimp only
  set res := primalDualWithLearn M T B tildeA hatA beta0 s
  have hc : 1 < (1 + 1 / B) ^ B := one_lt_one_add_inv_rpow hB
  have hmul_nonneg : 0 ≤ M.etaMinPos * ((1 + 1 / B) ^ B - 1) :=
    mul_nonneg M.etaMinPos_nonneg (sub_pos.mpr hc).le
  calc
    M.etaMinPos * ((1 + 1 / B) ^ B - 1) *
        modifiedClairvoyantOptVal M T B tildeA hatA res.betaFinal s
      ≤ M.etaMinPos * ((1 + 1 / B) ^ B - 1) * clairvoyantOptVal M T B s :=
        mul_le_mul_of_nonneg_left
          (modifiedClairvoyantOptVal_le_clairvoyantOptVal M hB.le tildeA hatA res.betaFinal s)
          hmul_nonneg
    _ ≤ (1 + 1 / B) ^ B * clairvoyantGapObj M T s res.o :=
        primalDualWithLearn_competitive_clairvoyant_gap_mul M T hB tildeA hatA beta0 hBeta s hDelta

/-- Global competitive ratio bound against the Modified Clairvoyant net reward-gap benchmark
for the learning-constrained online primal-dual algorithm. -/
theorem primalDualWithLearn_competitive_gap {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    let res := primalDualWithLearn M T B tildeA hatA beta0 s
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) *
        modifiedClairvoyantOptVal M T B tildeA hatA res.betaFinal s ≤
      clairvoyantGapObj M T s res.o :=
  competitive_of_mul_le (zero_lt_one.trans (one_lt_one_add_inv_rpow hB))
    (primalDualWithLearn_competitive_gap_mul M T hB tildeA hatA beta0 hBeta s hDelta)

/-- Global competitive ratio bound against the Modified Clairvoyant net reward-gap benchmark
when the initial thresholds `beta0` require no auto-adjustment (`res.betaFinal = beta0`). -/
theorem primalDualWithLearn_competitive_gap_of_eq {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1)
    (hEq : (primalDualWithLearn M T B tildeA hatA beta0 s).betaFinal = beta0) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) *
        modifiedClairvoyantOptVal M T B tildeA hatA beta0 s ≤
      clairvoyantGapObj M T s (primalDualWithLearn M T B tildeA hatA beta0 s).o := by
  have h := primalDualWithLearn_competitive_gap M T hB tildeA hatA beta0 hBeta s hDelta
  dsimp only at h; rwa [hEq] at h

/-- Global competitive ratio bound against the Modified Clairvoyant total expected reward
benchmark for the learning-constrained online primal-dual algorithm. -/
theorem primalDualWithLearn_competitive_reward {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hv : 0 ≤ M.vStar) (heta : M.etaMinPos ≤ 1)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    let res := primalDualWithLearn M T B tildeA hatA beta0 s
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) *
        modifiedClairvoyantRewardOptVal M T B tildeA hatA res.betaFinal s ≤
      clairvoyantRewardObj M T s res.o :=
  competitive_reward_of_gap T
    (primalDualWithLearn_competitive_gap M T hB tildeA hatA beta0 hBeta s hDelta)
    (etaMinPos_mul_one_sub_inv_rpow_le_one M hB heta) hv

/-- Global competitive ratio bound against the Modified Clairvoyant total expected reward
benchmark under unit-interval rewards `⟨θ_*, φ(s, a)⟩ ∈ [0, 1]`. -/
theorem primalDualWithLearn_competitive_reward_of_unit_rewards {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1) :
    let res := primalDualWithLearn M T B tildeA hatA beta0 s
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) *
        modifiedClairvoyantRewardOptVal M T B tildeA hatA res.betaFinal s ≤
      clairvoyantRewardObj M T s res.o :=
  primalDualWithLearn_competitive_reward M T hB tildeA hatA beta0 hBeta s
    (M.vStar_mem_Icc_of_unit_rewards hReward).1 (M.etaMinPos_le_one_of_unit_rewards hReward)
    (M.gap_le_one_of_unit_rewards hReward)

/-- Global competitive ratio bound against the Modified Clairvoyant total expected reward
benchmark when `res.betaFinal = beta0`. -/
theorem primalDualWithLearn_competitive_reward_of_eq {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hv : 0 ≤ M.vStar) (heta : M.etaMinPos ≤ 1)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1)
    (hEq : (primalDualWithLearn M T B tildeA hatA beta0 s).betaFinal = beta0) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) *
        modifiedClairvoyantRewardOptVal M T B tildeA hatA beta0 s ≤
      clairvoyantRewardObj M T s (primalDualWithLearn M T B tildeA hatA beta0 s).o := by
  have h := primalDualWithLearn_competitive_reward M T hB tildeA hatA beta0 hBeta s hv heta hDelta
  dsimp only at h; rwa [hEq] at h

/-- Global competitive ratio bound against the unrestricted Clairvoyant total expected reward
benchmark for the learning-constrained online primal-dual algorithm. -/
theorem primalDualWithLearn_competitive_clairvoyant_reward {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hv : 0 ≤ M.vStar) (heta : M.etaMinPos ≤ 1)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) * clairvoyantRewardOptVal M T B s ≤
      clairvoyantRewardObj M T s (primalDualWithLearn M T B tildeA hatA beta0 s).o :=
  competitive_reward_of_gap T
    (primalDualWithLearn_competitive_clairvoyant_gap M T hB tildeA hatA beta0 hBeta s hDelta)
    (etaMinPos_mul_one_sub_inv_rpow_le_one M hB heta) hv

/-- Global competitive ratio bound against the unrestricted Clairvoyant total expected reward
benchmark under unit-interval rewards `⟨θ_*, φ(s, a)⟩ ∈ [0, 1]`. -/
theorem primalDualWithLearn_competitive_clairvoyant_reward_of_unit_rewards {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) * clairvoyantRewardOptVal M T B s ≤
      clairvoyantRewardObj M T s (primalDualWithLearn M T B tildeA hatA beta0 s).o :=
  primalDualWithLearn_competitive_clairvoyant_reward M T hB tildeA hatA beta0 hBeta s
    (M.vStar_mem_Icc_of_unit_rewards hReward).1 (M.etaMinPos_le_one_of_unit_rewards hReward)
    (M.gap_le_one_of_unit_rewards hReward)

/-- Pointwise comparison form of the unrestricted Clairvoyant total expected reward competitive
ratio for the learning-constrained online primal-dual algorithm. -/
theorem primalDualWithLearn_competitive_clairvoyant_reward_of_feasible {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hv : 0 ≤ M.vStar) (heta : M.etaMinPos ≤ 1)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) {o : Fin T → ℝ} (ho : IsClairvoyantFeasible T B o) :
    M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) * clairvoyantRewardObj M T s o ≤
      clairvoyantRewardObj M T s (primalDualWithLearn M T B tildeA hatA beta0 s).o := by
  have hc := one_lt_one_add_inv_rpow hB
  have ha : 0 ≤ M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) :=
    mul_nonneg M.etaMinPos_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hc.le (by positivity)))
  exact (mul_le_mul_of_nonneg_left (clairvoyantRewardObj_le_clairvoyantRewardOptVal M ho) ha).trans
    (primalDualWithLearn_competitive_clairvoyant_reward M T hB tildeA hatA beta0 hBeta s hv heta
      hDelta)

/-- Exact information reveal loss bound on the net reward gap:
`clairvoyantOptVal - clairvoyantGapObj ≤ (1 - α) * clairvoyantOptVal` where
`α = η_{min}^+ (1 - 1 / (1 + 1/B)^B)`. -/
theorem primalDualWithLearn_info_reveal_loss_le {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    let res := primalDualWithLearn M T B tildeA hatA beta0 s
    clairvoyantOptVal M T B s - clairvoyantGapObj M T s res.o ≤
      (1 - M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B)) * clairvoyantOptVal M T B s := by
  dsimp only
  linarith [primalDualWithLearn_competitive_clairvoyant_gap M T hB tildeA hatA beta0 hBeta s hDelta]

/-- Exact information reveal loss bound on the total expected reward objective:
`clairvoyantRewardOptVal - clairvoyantRewardObj ≤ (1 - α) * clairvoyantRewardOptVal`. -/
theorem primalDualWithLearn_reward_info_reveal_loss_le {K A d : ℕ}
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K) (hv : 0 ≤ M.vStar) (heta : M.etaMinPos ≤ 1)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    let res := primalDualWithLearn M T B tildeA hatA beta0 s
    clairvoyantRewardOptVal M T B s - clairvoyantRewardObj M T s res.o ≤
      (1 - M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B)) * clairvoyantRewardOptVal M T B s := by
  dsimp only
  linarith [primalDualWithLearn_competitive_clairvoyant_reward M T hB tildeA hatA beta0 hBeta s
    hv heta hDelta]

/-- Exact information reveal loss bound on the total expected reward objective under
unit-interval rewards `⟨θ_*, φ(s, a)⟩ ∈ [0, 1]`. -/
theorem primalDualWithLearn_reward_info_reveal_loss_le_of_unit_rewards {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin K)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1) :
    let res := primalDualWithLearn M T B tildeA hatA beta0 s
    clairvoyantRewardOptVal M T B s - clairvoyantRewardObj M T s res.o ≤
      (1 - M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B)) * clairvoyantRewardOptVal M T B s :=
  primalDualWithLearn_reward_info_reveal_loss_le M T hB tildeA hatA beta0 hBeta s
    (M.vStar_mem_Icc_of_unit_rewards hReward).1 (M.etaMinPos_le_one_of_unit_rewards hReward)
    (M.gap_le_one_of_unit_rewards hReward)

end LearnPrimalDual

section Asymptotics

/-- As the reveal budget `B → ∞` (so `1 / B → 0`), the budget factor `1 - 1 / (1 + 1 / B) ^ B`
approaches `1 - 1 / exp 1`. -/
theorem tendsto_one_sub_inv_one_add_inv_rpow :
    Filter.Tendsto (fun B : ℝ ↦ 1 - 1 / (1 + 1 / B) ^ B) Filter.atTop
      (nhds (1 - 1 / Real.exp 1)) :=
  tendsto_const_nhds.sub (tendsto_const_nhds.div (Real.tendsto_one_add_div_rpow_exp 1)
    (Real.exp_pos 1).ne')

/-- As the reveal budget `B → ∞`, the competitive ratio `η_{min}^+ * (1 - 1 / (1 + 1 / B) ^ B)`
converges to `η_{min}^+ * (1 - 1 / exp 1)`. -/
theorem tendsto_competitiveRatio_atTop {K A d : ℕ} (M : LinearContextualBandit K A d) :
    Filter.Tendsto (fun B : ℝ ↦ M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B)) Filter.atTop
      (nhds (M.etaMinPos * (1 - 1 / Real.exp 1))) :=
  tendsto_const_nhds.mul tendsto_one_sub_inv_one_add_inv_rpow

end Asymptotics

section WitnessInstantiation

/-- End-to-end non-vacuity check instantiating both online primal-dual algorithms on the
non-degenerate `3`-context, `3`-action, `2`-dimensional bandit `nondegenerateBandit`. -/
theorem nondegenerateBandit_primalDual_witness (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin 3) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin 3) :
    let resV := primalDualVanilla nondegenerateBandit T B s
    let resL := primalDualWithLearn nondegenerateBandit T B tildeA hatA beta0 s
    IsClairvoyantFeasible T B resV.o ∧
      IsModifiedClairvoyantFeasible nondegenerateBandit T B tildeA hatA resL.betaFinal resL.o ∧
      nondegenerateBandit.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) *
          clairvoyantRewardOptVal nondegenerateBandit T B s ≤
        clairvoyantRewardObj nondegenerateBandit T s resV.o ∧
      nondegenerateBandit.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) *
          modifiedClairvoyantRewardOptVal nondegenerateBandit T B tildeA hatA resL.betaFinal s ≤
        clairvoyantRewardObj nondegenerateBandit T s resL.o ∧
      clairvoyantOptVal nondegenerateBandit T B s -
          clairvoyantGapObj nondegenerateBandit T s resL.o ≤
        (1 - nondegenerateBandit.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B)) *
          clairvoyantOptVal nondegenerateBandit T B s := by
  obtain ⟨_, heta, hv, hDelta, _, _⟩ := nondegenerateBandit_spec
  refine ⟨primalDualVanilla_primal_feasible nondegenerateBandit T hB s fun k ↦ (hDelta k).2,
    primalDualWithLearn_primal_feasible nondegenerateBandit T hB tildeA hatA beta0 hBeta s,
    primalDualVanilla_competitive_reward nondegenerateBandit T hB s hv heta fun k ↦ (hDelta k).2,
    primalDualWithLearn_competitive_reward nondegenerateBandit T hB tildeA hatA beta0 hBeta s
      hv heta fun k ↦ (hDelta k).2,
    primalDualWithLearn_info_reveal_loss_le nondegenerateBandit T hB tildeA hatA beta0 hBeta s
      fun k ↦ (hDelta k).2⟩

end WitnessInstantiation

end Papers.arxiv_2305_18511

end
