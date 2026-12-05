module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Foghem, "Banach-Saks Theorem for $L^1$
   revisited", arXiv:2311.07319, https://arxiv.org/abs/2311.07319. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07319.Definitions

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Appendix: Kakutani, Okada, and Lp Banach--Saks Theorems

This module formalizes the appendix of Guy Foghem's *Banach-Saks Theorem for $L^1$ revisited*
(`arXiv:2311.07319`, Section `\label{sec:Appendix}`, lines 436–606):

1. **Kakutani's theorem** (`kakutani_banach_saks`, `\label{thm:banach-saks-kakut}`): every
   uniformly convex real Banach space satisfies the Banach--Saks property.
2. **Okada's theorem and duality mapping** (`dualityMap_uniform_continuous_on_closedBall`,
   `dualityMap_sub_apply_sub`, `dualityMap_sub_apply_sub_nonneg`, `okada_banach_saks`,
   `\label{thm:banach-saks-Okada}`): when `StrongDual ℝ E` is uniformly convex, the normalized
   duality map `NormedSpace.dualityMap ℝ` is monotone and uniformly continuous on bounded sets,
   and `E` satisfies the Banach--Saks property.
3. **Scalar power inequality, remainder estimate, and the Banach--Saks theorem for `Lp`**
   (`realChoose`, `banach_saks_scalar_rpow_ineq`, `banach_saks_cesaro_norm_pow_le`,
   `banach_saks_remainder_bound`, `banach_saks_lp`, `\label{thm:banach-saks-lp}`): for `1 < p < ∞`,
   `Lp ℝ p μ` satisfies the Banach--Saks property, together with the elementary binomial Taylor
   power inequality and partial-sum remainder bound from the classical Banach--Saks proof.

## Main declarations

* `Papers.arxiv_2311_07319.kakutani_banach_saks`: Kakutani's Banach--Saks theorem for uniformly
  convex Banach spaces.
* `Papers.arxiv_2311_07319.dualityMap_uniform_continuous_on_closedBall`,
  `Papers.arxiv_2311_07319.dualityMap_sub_apply_sub`,
  `Papers.arxiv_2311_07319.dualityMap_sub_apply_sub_nonneg`,
  `Papers.arxiv_2311_07319.okada_banach_saks`: uniform continuity and monotonicity of the
  duality map and Okada's Banach--Saks theorem for Banach spaces with uniformly convex dual.
* `Papers.arxiv_2311_07319.realChoose`,
  `Papers.arxiv_2311_07319.banach_saks_scalar_rpow_ineq`,
  `Papers.arxiv_2311_07319.banach_saks_cesaro_norm_pow_le`,
  `Papers.arxiv_2311_07319.banach_saks_remainder_bound`,
  `Papers.arxiv_2311_07319.banach_saks_lp`: the scalar `p`-th power Taylor bound, remainder sum
  scaling estimate, and the Banach--Saks property of `Lp ℝ p μ` for `1 < p < ∞`.

## Source correspondence

* Appendix, Theorem (`\label{thm:banach-saks-kakut}`, lines 438–440): `kakutani_banach_saks`.
* Appendix, Theorem (`\label{thm:banach-saks-Okada}`, lines 444–513):
  `dualityMap_uniform_continuous_on_closedBall`, `dualityMap_sub_apply_sub`,
  `dualityMap_sub_apply_sub_nonneg`, `okada_banach_saks`.
* Appendix, Theorem (`\label{thm:banach-saks-lp}`, lines 525–606): `realChoose`,
  `banach_saks_scalar_rpow_ineq`, `banach_saks_cesaro_norm_pow_le`,
  `banach_saks_remainder_bound`, `banach_saks_lp`.
-/

public section

universe u

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ContDiff Nat

namespace Papers.arxiv_2311_07319

/-! ### Theorem A.1: Kakutani's Theorem -/

/-- **Kakutani's theorem**: every uniformly convex real Banach space satisfies the Banach--Saks
property. -/
theorem kakutani_banach_saks
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [UniformConvexSpace E] :
    HasBanachSaks E :=
  (hasBanachSaks_iff E).mpr NormedSpace.hasBanachSaksProperty_of_uniformConvexSpace

/-! ### Theorem A.2: Okada's Theorem and Properties of the Duality Map -/

attribute [local instance] NormedSpace.isSmoothNorm_of_strictConvexSpace_strongDual in
/-- When the continuous dual `StrongDual ℝ E` is uniformly convex, the normalized duality map
`NormedSpace.dualityMap ℝ : E → StrongDual ℝ E` is uniformly continuous on every closed ball
`Metric.closedBall 0 r` (`r ≥ 0`). -/
theorem dualityMap_uniform_continuous_on_closedBall
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace (StrongDual ℝ E)] {r : ℝ} (hr : 0 ≤ r) :
    UniformContinuousOn (NormedSpace.dualityMap ℝ : E → StrongDual ℝ E) (Metric.closedBall 0 r) :=
  NormedSpace.dualityMap_uniformContinuousOn_closedBall E hr

/-- Algebraic decomposition of the duality-map pairing `(φ(x) - φ(y), x - y)` in a smooth real
seminormed space. -/
theorem dualityMap_sub_apply_sub
    {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]
    (x y : E) :
    (NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y) (x - y) =
      (‖x‖ - ‖y‖) ^ 2 +
        (‖x‖ * ‖y‖ - NormedSpace.dualityMap ℝ x y) +
        (‖x‖ * ‖y‖ - NormedSpace.dualityMap ℝ y x) := by
  have hxx : NormedSpace.dualityMap ℝ x x = ‖x‖ ^ 2 := by
    simp
  have hyy : NormedSpace.dualityMap ℝ y y = ‖y‖ ^ 2 := by
    simp
  simp only [sub_apply, map_sub, hxx, hyy]
  ring

/-- Monotonicity of the normalized duality map in a smooth real seminormed space:
`0 ≤ (φ(x) - φ(y), x - y)`. -/
theorem dualityMap_sub_apply_sub_nonneg
    {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]
    (x y : E) :
    0 ≤ (NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y) (x - y) := by
  rw [dualityMap_sub_apply_sub]
  have hxy : NormedSpace.dualityMap ℝ x y ≤ ‖x‖ * ‖y‖ :=
    le_trans (Real.le_norm_self _)
      (by simpa [NormedSpace.norm_dualityMap] using
        ContinuousLinearMap.le_opNorm (NormedSpace.dualityMap ℝ x) y)
  have hyx : NormedSpace.dualityMap ℝ y x ≤ ‖x‖ * ‖y‖ := by
    rw [mul_comm]
    exact le_trans (Real.le_norm_self _)
      (by simpa [NormedSpace.norm_dualityMap] using
        ContinuousLinearMap.le_opNorm (NormedSpace.dualityMap ℝ y) x)
  have hsq : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
  linarith

/-- **Okada's theorem**: every real Banach space whose continuous dual `StrongDual ℝ E` is
uniformly convex satisfies the Banach--Saks property. -/
theorem okada_banach_saks
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [UniformConvexSpace (StrongDual ℝ E)] :
    HasBanachSaks E :=
  (hasBanachSaks_iff E).mpr (NormedSpace.hasBanachSaksProperty_of_uniformConvexSpace_strongDual E)

/-! ### Theorem A.3: Scalar Power Inequality, Remainder Bound, and `Lp` Banach--Saks Theorem -/

/-- Generalized real binomial coefficient `∏_{i < k} (p - i) / (i + 1)`, coinciding with
`Γ(p + 1) / (k! Γ(p - k + 1))` for `0 ≤ k ≤ ⌊p⌋₊`. -/
@[expose] noncomputable def realChoose (p : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, ((p - (i : ℝ)) / ((i : ℝ) + 1))

/-- Defining formula for `realChoose`. -/
theorem realChoose_def (p : ℝ) (k : ℕ) :
    realChoose p k = ∏ i ∈ Finset.range k, ((p - (i : ℝ)) / ((i : ℝ) + 1)) :=
  rfl

@[simp] theorem realChoose_zero (p : ℝ) : realChoose p 0 = 1 := by
  simp [realChoose]

theorem realChoose_one (p : ℝ) : realChoose p 1 = p := by
  simp [realChoose]

@[simp] theorem realChoose_succ (p : ℝ) (k : ℕ) :
    realChoose p (k + 1) = realChoose p k * ((p - (k : ℝ)) / ((k : ℝ) + 1)) := by
  simp only [realChoose, Finset.prod_range_succ, Finset.prod_div_distrib, mul_div_mul_comm]

theorem realChoose_eq_prod_div_factorial (p : ℝ) (k : ℕ) :
    realChoose p k = (∏ i ∈ Finset.range k, (p - (i : ℝ))) / (k ! : ℝ) := by
  rw [realChoose, Finset.prod_div_distrib, Nat.factorial_eq_prod_range_add_one]
  push_cast
  rfl

theorem realChoose_nonneg {p : ℝ} {k : ℕ} (hk : k ≤ ⌊p⌋₊) : 0 ≤ realChoose p k := by
  rw [realChoose]
  refine Finset.prod_nonneg fun i hi ↦ ?_
  have hi_lt : i < ⌊p⌋₊ := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
  have hi_le : (i : ℝ) ≤ p := le_trans (by exact_mod_cast hi_lt.le) (Nat.floor_le (by
    by_contra hp
    push Not at hp
    rw [Nat.floor_of_nonpos hp.le] at hi_lt
    omega))
  exact div_nonneg (sub_nonneg.mpr hi_le) (by positivity)

private lemma rpow_le_rpow_of_nonpos {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [← inv_inv (y ^ z), ← inv_inv (x ^ z), ← Real.rpow_neg hy.le, ← Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxy (neg_nonneg.mpr hz))

private lemma iteratedDeriv_one_add_rpow :
    ∀ (k : ℕ) (p t : ℝ), 0 < 1 + t →
      iteratedDeriv k (fun s : ℝ ↦ (1 + s) ^ p) t =
        (∏ i ∈ Finset.range k, (p - (i : ℝ))) * (1 + t) ^ (p - (k : ℝ))
  | 0, p, t, _ => by simp
  | k + 1, p, t, ht => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun u : ℝ ↦ (1 + u) ^ p) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (∏ i ∈ Finset.range k, (p - (i : ℝ))) * (1 + s) ^ (p - (k : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds ht]
        with s hs
      exact iteratedDeriv_one_add_rpow k p s hs
    rw [Filter.EventuallyEq.deriv_eq heq]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (p - (k : ℝ)))
        (1 * (p - (k : ℝ)) * (1 + t) ^ ((p - (k : ℝ)) - 1)) t :=
      h1.rpow_const (Or.inl ht.ne')
    have h3 : HasDerivAt
        (fun s : ℝ ↦ (∏ i ∈ Finset.range k, (p - (i : ℝ))) * (1 + s) ^ (p - (k : ℝ)))
        ((∏ i ∈ Finset.range k, (p - (i : ℝ))) *
          (1 * (p - (k : ℝ)) * (1 + t) ^ ((p - (k : ℝ)) - 1))) t :=
      h2.const_mul _
    rw [h3.deriv, Finset.prod_range_succ]
    push_cast
    have hexp : (p - (k : ℝ)) - 1 = p - ((k : ℝ) + 1) := by ring
    rw [hexp]
    ring

private lemma taylorWithinEval_one_add_rpow_zero (n : ℕ) (p t : ℝ) :
    taylorWithinEval (fun s : ℝ ↦ (1 + s) ^ p) n univ 0 t =
      ∑ k ∈ Finset.range (n + 1), realChoose p k * t ^ k := by
  simp only [taylor_within_apply, iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_one_add_rpow k p 0 (by norm_num), add_zero, Real.one_rpow, mul_one,
    realChoose_eq_prod_div_factorial]
  ring

private lemma one_add_rpow_taylor_bound {p : ℝ} (hp : 1 < p) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t : ℝ, |t| ≤ 1 / 2 →
      |1 + t| ^ p ≤ ∑ k ∈ Finset.range (⌊p⌋₊ + 1), realChoose p k * t ^ k + M₀ * |t| ^ p := by
  set n : ℕ := ⌊p⌋₊
  have hn_gt : p < (n : ℝ) + 1 := Nat.lt_floor_add_one p
  set C_deriv : ℝ :=
    |∏ i ∈ Finset.range (n + 1), (p - (i : ℝ))| * ((1 / 2 : ℝ) ^ (p - ((n + 1 : ℕ) : ℝ)))
  set M₀ : ℝ := C_deriv / ((n + 1)! : ℝ)
  have hC_nonneg : 0 ≤ C_deriv := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  have hM₀_nonneg : 0 ≤ M₀ := div_nonneg hC_nonneg (Nat.cast_nonneg _)
  refine ⟨M₀, hM₀_nonneg, fun t ht ↦ ?_⟩
  have ht_bounds : -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 := abs_le.mp ht
  have h1t_pos : 0 < 1 + t := by linarith
  have habs_of_uIcc : ∀ y ∈ uIcc (0 : ℝ) t, |y| ≤ 1 / 2 := by
    intro y hy
    rcases le_total 0 t with ht0 | ht0
    · rw [Set.uIcc_of_le ht0] at hy
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    · rw [Set.uIcc_of_ge ht0] at hy
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hcont : ∀ y ∈ uIcc (0 : ℝ) t, ContDiffAt ℝ (n + 1) (fun s : ℝ ↦ (1 + s) ^ p) y := by
    intro y hy
    have hy_pos : 0 < 1 + y := by linarith [(abs_le.mp (habs_of_uIcc y hy)).1]
    exact (contDiffAt_const.add contDiffAt_id).rpow_const_of_ne hy_pos.ne'
  have hderiv_bound : ∀ y ∈ uIoo (0 : ℝ) t,
      |iteratedDeriv (n + 1) (fun s : ℝ ↦ (1 + s) ^ p) y| ≤ C_deriv := by
    intro y hy
    have hy_icc : y ∈ uIcc (0 : ℝ) t := Set.Ioo_subset_Icc_self hy
    have hy_lo : (1 / 2 : ℝ) ≤ 1 + y := by linarith [(abs_le.mp (habs_of_uIcc y hy_icc)).1]
    have hy_pos : 0 < 1 + y := by linarith
    rw [iteratedDeriv_one_add_rpow (n + 1) p y hy_pos, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
    have hexp_nonpos : p - ((n + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
    have hrpow_le : (1 + y) ^ (p - ((n + 1 : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) ^ (p - ((n + 1 : ℕ) : ℝ)) :=
      rpow_le_rpow_of_nonpos (by norm_num) hy_lo hexp_nonpos
    exact mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg _)
  have htaylor := TauCeti.abs_sub_taylorWithinEval_le hcont hderiv_bound
  rw [sub_zero, taylorWithinEval_one_add_rpow_zero] at htaylor
  have habs_1t : |1 + t| ^ p = (1 + t) ^ p := by rw [abs_of_pos h1t_pos]
  have hsub_le : (1 + t) ^ p - ∑ k ∈ Finset.range (n + 1), realChoose p k * t ^ k ≤
      M₀ * |t| ^ (n + 1) := by
    have h1 := (abs_le.mp htaylor).2
    have h2 : C_deriv * |t| ^ (n + 1) / ((n + 1)! : ℝ) = M₀ * |t| ^ (n + 1) := by
      simp only [M₀]; ring
    linarith
  have hpow_le : |t| ^ (n + 1) ≤ |t| ^ p := by
    by_cases ht0 : t = 0
    · subst ht0
      simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have habs_le_one : |t| ≤ 1 := by linarith
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge habs_pos habs_le_one (by push_cast; linarith)
  have hM_pow : M₀ * |t| ^ (n + 1) ≤ M₀ * |t| ^ p :=
    mul_le_mul_of_nonneg_left hpow_le hM₀_nonneg
  rw [habs_1t]
  linarith

private lemma one_add_rpow_global_bound {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 1 < C ∧ ∀ t : ℝ,
      |1 + t| ^ p ≤ 1 + p * t + C * |t| ^ p +
        ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * |t| ^ k := by
  obtain ⟨M₀, hM₀_nonneg, hsmall⟩ := one_add_rpow_taylor_bound hp
  have hp_pos : 0 < p := by linarith
  have hn_ge_one : 1 ≤ ⌊p⌋₊ := (Nat.le_floor_iff hp_pos.le).mpr (by exact_mod_cast hp.le)
  set C : ℝ := max 2 (max (M₀ + 1) ((3 : ℝ) ^ p + p * (2 : ℝ) ^ (p - 1) + 1))
  have hC_gt_one : 1 < C := by
    have : (2 : ℝ) ≤ C := le_max_left _ _
    linarith
  have hC_ge_M₀ : M₀ ≤ C := by
    have : M₀ + 1 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hC_ge_large : (3 : ℝ) ^ p + p * (2 : ℝ) ^ (p - 1) ≤ C := by
    have : (3 : ℝ) ^ p + p * (2 : ℝ) ^ (p - 1) + 1 ≤ C :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  refine ⟨C, hC_gt_one, fun t ↦ ?_⟩
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * |t| ^ k := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    exact mul_nonneg (realChoose_nonneg (Finset.mem_Icc.mp hk).2) (pow_nonneg (abs_nonneg t) k)
  by_cases ht : |t| ≤ 1 / 2
  · have h1 := hsmall t ht
    have hsplit : ∑ k ∈ Finset.range (⌊p⌋₊ + 1), realChoose p k * t ^ k =
        1 + p * t + ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * t ^ k := by
      have h2 : 2 ≤ ⌊p⌋₊ + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ h2]
      have hr2 : ∑ k ∈ Finset.range 2, realChoose p k * t ^ k = 1 + p * t := by
        simp [Finset.sum_range_succ]
      have hico : Finset.Ico 2 (⌊p⌋₊ + 1) = Finset.Icc 2 ⌊p⌋₊ := rfl
      rw [hr2, hico]
    have hdom : ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * t ^ k ≤
        ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * |t| ^ k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hc : 0 ≤ realChoose p k := realChoose_nonneg (Finset.mem_Icc.mp hk).2
      have hpow : t ^ k ≤ |t| ^ k := by
        rw [← abs_pow]
        exact le_abs_self _
      exact mul_le_mul_of_nonneg_left hpow hc
    have hM_le : M₀ * |t| ^ p ≤ C * |t| ^ p :=
      mul_le_mul_of_nonneg_right hC_ge_M₀ (Real.rpow_nonneg (abs_nonneg t) p)
    linarith
  · push Not at ht
    have ht_pos : 0 < |t| := by linarith
    have h1t_le : |1 + t| ≤ 3 * |t| := by
      calc |1 + t| ≤ |1| + |t| := abs_add_le 1 t
        _ = 1 + |t| := by simp
        _ ≤ 2 * |t| + |t| := by linarith
        _ = 3 * |t| := by ring
    have h1t_rpow : |1 + t| ^ p ≤ (3 : ℝ) ^ p * |t| ^ p := by
      calc |1 + t| ^ p ≤ (3 * |t|) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1t_le hp_pos.le
        _ = (3 : ℝ) ^ p * |t| ^ p := Real.mul_rpow (by norm_num) (abs_nonneg t)
    have ht_lin : p * |t| ≤ p * (2 : ℝ) ^ (p - 1) * |t| ^ p := by
      have hexp : (1 / 2 : ℝ) ^ (1 - p) = (2 : ℝ) ^ (p - 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        ring_nf
      have hrpow_le : |t| ^ (1 - p) ≤ (2 : ℝ) ^ (p - 1) := by
        rw [← hexp]
        exact rpow_le_rpow_of_nonpos (by norm_num) ht.le (by linarith)
      have hmul : |t| = |t| ^ (1 - p) * |t| ^ p := by
        rw [← Real.rpow_add ht_pos]
        ring_nf
        simp
      calc p * |t| = p * (|t| ^ (1 - p) * |t| ^ p) := by conv_lhs => rw [hmul]
        _ ≤ p * ((2 : ℝ) ^ (p - 1) * |t| ^ p) := by gcongr
        _ = p * (2 : ℝ) ^ (p - 1) * |t| ^ p := by ring
    have hpt_lower : -(p * (2 : ℝ) ^ (p - 1) * |t| ^ p) ≤ p * t := by
      have h1 : -|t| ≤ t := neg_abs_le t
      have h2 : -(p * |t|) ≤ p * t := by nlinarith
      linarith
    have hC_rpow : ((3 : ℝ) ^ p + p * (2 : ℝ) ^ (p - 1)) * |t| ^ p ≤ C * |t| ^ p :=
      mul_le_mul_of_nonneg_right hC_ge_large (Real.rpow_nonneg (abs_nonneg t) p)
    linarith

/-- **Elementary scalar `p`-th power Taylor inequality** (Appendix, proof of Theorem
`\label{thm:banach-saks-lp}`, lines 538–559): for every `p > 1`, there exists a constant `C > 1`
such that for all `a, b ∈ ℝ`,
* if `p ≥ 2`,
  `|a + b|^p ≤ |a|^p + p b |a|^{p-2} a + C |b|^p + ∑_{k=2}^{⌊p⌋} binom(p,k) |a|^{p-k} |b|^k`;
* if `1 < p < 2`, `|a + b|^p ≤ |a|^p + p b |a|^{p-2} a + C |b|^p`. -/
theorem banach_saks_scalar_rpow_ineq {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 1 < C ∧ ∀ a b : ℝ,
      (2 ≤ p →
        |a + b| ^ p ≤ |a| ^ p + p * b * |a| ^ (p - 2) * a + C * |b| ^ p +
          ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * |a| ^ (p - (k : ℝ)) * |b| ^ k) ∧
      (p < 2 →
        |a + b| ^ p ≤ |a| ^ p + p * b * |a| ^ (p - 2) * a + C * |b| ^ p) := by
  obtain ⟨C, hC_gt_one, hglobal⟩ := one_add_rpow_global_bound hp
  have hp_pos : 0 < p := by linarith
  have hp_ne_zero : p ≠ 0 := hp_pos.ne'
  refine ⟨C, hC_gt_one, fun a b ↦ ?_⟩
  have hmain : |a + b| ^ p ≤ |a| ^ p + p * b * |a| ^ (p - 2) * a + C * |b| ^ p +
      ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * |a| ^ (p - (k : ℝ)) * |b| ^ k := by
    by_cases ha : a = 0
    · subst ha
      simp only [zero_add, abs_zero, Real.zero_rpow hp_ne_zero, mul_zero]
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 2 ⌊p⌋₊,
          realChoose p k * (0 : ℝ) ^ (p - (k : ℝ)) * |b| ^ k := by
        refine Finset.sum_nonneg fun k hk ↦ ?_
        exact mul_nonneg
          (mul_nonneg (realChoose_nonneg (Finset.mem_Icc.mp hk).2) (Real.rpow_nonneg le_rfl _))
          (pow_nonneg (abs_nonneg b) k)
      have hb_le : |b| ^ p ≤ C * |b| ^ p :=
        le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg b) p) hC_gt_one.le
      linarith
    · have ha_pos : 0 < |a| := abs_pos.mpr ha
      have hap_pos : 0 < |a| ^ p := Real.rpow_pos_of_pos ha_pos p
      set t : ℝ := b / a
      have hab : a + b = a * (1 + t) := by
        simp only [t]
        field_simp [ha]
      have hlin : |a| ^ p * (p * t) = p * b * |a| ^ (p - 2) * a := by
        have hsq : |a| ^ (2 : ℝ) = a * a := by
          rw [Real.rpow_two, sq_abs, sq]
        have hpow : |a| ^ (2 : ℝ) * |a| ^ (p - 2) = |a| ^ p := by
          rw [← Real.rpow_add ha_pos]
          ring_nf
        calc |a| ^ p * (p * t) = (|a| ^ (2 : ℝ) * |a| ^ (p - 2)) * (p * (b / a)) := by rw [hpow]
          _ = ((a * a) * |a| ^ (p - 2)) * (p * (b / a)) := by rw [hsq]
          _ = p * b * |a| ^ (p - 2) * a := by field_simp [ha]
      have hb_rpow : |a| ^ p * |t| ^ p = |b| ^ p := by
        rw [← Real.mul_rpow ha_pos.le (abs_nonneg t), ← abs_mul]
        have hat : a * t = b := by simp only [t]; field_simp [ha]
        rw [hat]
      have hsum_scale : |a| ^ p * ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * |t| ^ k =
          ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * |a| ^ (p - (k : ℝ)) * |b| ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow_a : |a| ^ p = |a| ^ (p - (k : ℝ)) * |a| ^ (k : ℝ) := by
          rw [← Real.rpow_add ha_pos]
          ring_nf
        have hat : |a| * |t| = |b| := by
          rw [← abs_mul]
          have : a * t = b := by simp only [t]; field_simp [ha]
          rw [this]
        calc |a| ^ p * (realChoose p k * |t| ^ k)
            = realChoose p k * (|a| ^ (p - (k : ℝ)) * |a| ^ (k : ℝ)) * |t| ^ k := by
                rw [hpow_a]; ring
          _ = realChoose p k * |a| ^ (p - (k : ℝ)) * (|a| * |t|) ^ k := by
                rw [Real.rpow_natCast, mul_pow]; ring
          _ = realChoose p k * |a| ^ (p - (k : ℝ)) * |b| ^ k := by rw [hat]
      calc |a + b| ^ p = |a * (1 + t)| ^ p := by rw [hab]
        _ = |a| ^ p * |1 + t| ^ p := by rw [abs_mul, Real.mul_rpow ha_pos.le (abs_nonneg _)]
        _ ≤ |a| ^ p * (1 + p * t + C * |t| ^ p +
              ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * |t| ^ k) :=
            mul_le_mul_of_nonneg_left (hglobal t) hap_pos.le
        _ = |a| ^ p + |a| ^ p * (p * t) + C * (|a| ^ p * |t| ^ p) +
              |a| ^ p * ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * |t| ^ k := by ring
        _ = |a| ^ p + p * b * |a| ^ (p - 2) * a + C * |b| ^ p +
              ∑ k ∈ Finset.Icc 2 ⌊p⌋₊, realChoose p k * |a| ^ (p - (k : ℝ)) * |b| ^ k := by
            rw [hlin, hb_rpow, hsum_scale]
  refine ⟨fun _ ↦ hmain, fun hp2 ↦ ?_⟩
  have hfloor : ⌊p⌋₊ = 1 :=
    (Nat.floor_eq_iff hp_pos.le).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hempty : Finset.Icc 2 ⌊p⌋₊ = ∅ := by
    rw [hfloor]
    exact Finset.Icc_eq_empty (by omega)
  simpa [hempty] using hmain

/-- Norm-power estimate for partial sums along a sequence bounded in norm by `r`
(Appendix, lines 585–589): for `1 ≤ j` and `2 ≤ k ≤ p`,
`‖u (σ j)‖^k * ‖∑ i ∈ Finset.Icc 1 (j - 1), u (σ i)‖^{p - k} ≤ j^{p - 2} r^p`. -/
theorem banach_saks_cesaro_norm_pow_le
    {E : Type u} [SeminormedAddCommGroup E] {u : ℕ → E} {r p : ℝ} {k j : ℕ}
    (hr : 0 ≤ r) (hu : ∀ n, ‖u n‖ ≤ r) (hk2 : 2 ≤ k) (hkp : (k : ℝ) ≤ p) (hj : 1 ≤ j)
    (σ : ℕ → ℕ) :
    ‖u (σ j)‖ ^ k * ‖∑ i ∈ Finset.Icc 1 (j - 1), u (σ i)‖ ^ (p - (k : ℝ)) ≤
      (j : ℝ) ^ (p - 2) * r ^ p := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hk_ge_two : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hpk_nonneg : 0 ≤ p - (k : ℝ) := sub_nonneg.mpr hkp
  have hsum_norm : ‖∑ i ∈ Finset.Icc 1 (j - 1), u (σ i)‖ ≤ (j : ℝ) * r := by
    calc ‖∑ i ∈ Finset.Icc 1 (j - 1), u (σ i)‖
        ≤ ∑ i ∈ Finset.Icc 1 (j - 1), ‖u (σ i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.Icc 1 (j - 1), r := Finset.sum_le_sum fun i _ ↦ hu (σ i)
      _ = (((j - 1 : ℕ) : ℝ)) * r := by simp [Nat.card_Icc]
      _ ≤ (j : ℝ) * r := by
          gcongr
          exact_mod_cast Nat.sub_le j 1
  have h1 : ‖u (σ j)‖ ^ k ≤ r ^ (k : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow (norm_nonneg _) (hu (σ j)) (Nat.cast_nonneg k)
  have h2 : ‖∑ i ∈ Finset.Icc 1 (j - 1), u (σ i)‖ ^ (p - (k : ℝ)) ≤
      (j : ℝ) ^ (p - (k : ℝ)) * r ^ (p - (k : ℝ)) := by
    calc ‖∑ i ∈ Finset.Icc 1 (j - 1), u (σ i)‖ ^ (p - (k : ℝ))
        ≤ ((j : ℝ) * r) ^ (p - (k : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) hsum_norm hpk_nonneg
      _ = (j : ℝ) ^ (p - (k : ℝ)) * r ^ (p - (k : ℝ)) :=
          Real.mul_rpow hj_pos.le hr
  have hjk_le : (j : ℝ) ^ (p - (k : ℝ)) ≤ (j : ℝ) ^ (p - 2) := by
    have hj_ge_one : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact Real.rpow_le_rpow_of_exponent_le hj_ge_one (by linarith)
  calc ‖u (σ j)‖ ^ k * ‖∑ i ∈ Finset.Icc 1 (j - 1), u (σ i)‖ ^ (p - (k : ℝ))
      ≤ r ^ (k : ℝ) * ((j : ℝ) ^ (p - (k : ℝ)) * r ^ (p - (k : ℝ))) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hr _)
    _ = (j : ℝ) ^ (p - (k : ℝ)) * (r ^ (k : ℝ) * r ^ (p - (k : ℝ))) := by ring
    _ = (j : ℝ) ^ (p - (k : ℝ)) * r ^ p := by
        rw [← Real.rpow_add' hr (by linarith : (k : ℝ) + (p - (k : ℝ)) ≠ 0)]
        ring_nf
    _ ≤ (j : ℝ) ^ (p - 2) * r ^ p :=
        mul_le_mul_of_nonneg_right hjk_le (Real.rpow_nonneg hr p)

/-- Remainder-sum scaling bound (Appendix, lines 580–605): if `R : ℕ → ℝ` satisfies
`R k ≤ B * k^(p - 2) * r^p` for `2 ≤ k ≤ j` with `p ≥ 2`, `B ≥ 0`, and `r ≥ 0`, then
`j^(-p) * ∑_{k=2}^j R k ≤ j^(-1) * B * r^p`. -/
theorem banach_saks_remainder_bound
    {R : ℕ → ℝ} {B r p : ℝ} {j : ℕ}
    (hp : 2 ≤ p) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hR : ∀ k, 2 ≤ k → k ≤ j → R k ≤ B * (k : ℝ) ^ (p - 2) * r ^ p) :
    ((j : ℝ) ^ p)⁻¹ * ∑ k ∈ Finset.Icc 2 j, R k ≤ (j : ℝ)⁻¹ * B * r ^ p := by
  by_cases hj2 : j < 2
  · have hempty : Finset.Icc 2 j = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hempty, Finset.sum_empty, mul_zero]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg j)) hB)
      (Real.rpow_nonneg hr p)
  · push Not at hj2
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hsum : ∑ k ∈ Finset.Icc 2 j, R k ≤ B * (j : ℝ) ^ (p - 1) * r ^ p := by
      calc ∑ k ∈ Finset.Icc 2 j, R k
          ≤ ∑ _k ∈ Finset.Icc 2 j, (B * (j : ℝ) ^ (p - 2) * r ^ p) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            obtain ⟨hk2, hkj⟩ := Finset.mem_Icc.mp hk
            calc R k ≤ B * (k : ℝ) ^ (p - 2) * r ^ p := hR k hk2 hkj
              _ ≤ B * (j : ℝ) ^ (p - 2) * r ^ p := by
                  gcongr
        _ = ((j - 1 : ℕ) : ℝ) * (B * (j : ℝ) ^ (p - 2) * r ^ p) := by
            simp [Nat.card_Icc]
        _ ≤ (j : ℝ) * (B * (j : ℝ) ^ (p - 2) * r ^ p) := by
            have hsub : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
            exact mul_le_mul_of_nonneg_right hsub
              (mul_nonneg (mul_nonneg hB (Real.rpow_nonneg hj_pos.le _)) (Real.rpow_nonneg hr p))
        _ = B * ((j : ℝ) ^ (1 : ℝ) * (j : ℝ) ^ (p - 2)) * r ^ p := by
            rw [Real.rpow_one]; ring
        _ = B * (j : ℝ) ^ (p - 1) * r ^ p := by
            rw [← Real.rpow_add hj_pos]
            ring_nf
    calc ((j : ℝ) ^ p)⁻¹ * ∑ k ∈ Finset.Icc 2 j, R k
        ≤ ((j : ℝ) ^ p)⁻¹ * (B * (j : ℝ) ^ (p - 1) * r ^ p) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Real.rpow_nonneg hj_pos.le p))
      _ = ((j : ℝ) ^ (-p) * (j : ℝ) ^ (p - 1)) * B * r ^ p := by
          rw [Real.rpow_neg hj_pos.le]; ring
      _ = (j : ℝ) ^ (-1 : ℝ) * B * r ^ p := by
          rw [← Real.rpow_add hj_pos]
          ring_nf
      _ = (j : ℝ)⁻¹ * B * r ^ p := by
          rw [Real.rpow_neg_one]

/-- **Banach--Saks theorem for `Lp`** (`\label{thm:banach-saks-lp}`): for `1 < p < ∞`, the real
Lebesgue space `Lp ℝ p μ` satisfies the Banach--Saks property. -/
theorem banach_saks_lp
    {α : Type u} [MeasurableSpace α] (μ : Measure α) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    HasBanachSaks (Lp ℝ p μ) :=
  (hasBanachSaks_iff (Lp ℝ p μ)).mpr (MeasureTheory.Lp.hasBanachSaksProperty μ hp hp_top)

end Papers.arxiv_2311_07319
