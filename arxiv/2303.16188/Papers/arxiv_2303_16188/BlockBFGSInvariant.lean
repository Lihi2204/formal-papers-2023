module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188, https://arxiv.org/abs/2303.16188v7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.SRkLinear

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scalar, Pathwise Two-Step, and Four-Variable Invariants for Randomized Block BFGS/DFP

This module establishes the deterministic scalar and coupled-sequence invariants needed for the
local superlinear convergence analysis of randomized block BFGS and randomized block DFP
(Algorithm 2, Theorem 5.5) of Chengchang Liu, Cheng Chen, and Luo Luo,
*Symmetric Rank-$k$ Methods*, `arXiv:2303.16188`, under standard Lean axioms:

- **Scalar $d = 1, k = 0$ rescaled invariant**: monotone decrease of the Newton decrement and
  uniform $2\eta_0$ condition-number bound under step rescaling $\tilde{G}_t = (1 + M r_t) G_t$.
- **Pathwise two-step $S_R$, $W_{\mathrm{inv}}$, and $\rho$ bounds ($d \ge 2$)**: quadratic
  telescoping step bound `bfgsTeleQuad`, two-step contraction factor `bfgsRho`, exponential
  drift factor `bfgsWInv`, dimension antitonicity, and explicit $d = 2$ numerical baselines
  $W_{\mathrm{inv}}(2, \eta_0) \le 1.30$ and $1 - \rho(2, \eta_0) \ge 0.725 / \eta_0$.
- **Abstract four-variable invariance**: three complementary closed-form sufficient conditions
  (`bfgsBound0`, `bfgsBound1`, `bfgsBound2`) guaranteeing the uniform ratio invariant
  $(1 + \rho L_0 / 2) W_{\mathrm{inv}} (\gamma \psi_n + \phi_n / 2) \le 2 d \eta_0$ across all
  iterations $n \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2303_16188.d1_k0_rescaled_invariant`.
- `Papers.arxiv_2303_16188.log_two_lt_upper`,
  `Papers.arxiv_2303_16188.neg_log_ge_one_sub`,
  `Papers.arxiv_2303_16188.neg_log_le_div_sqrt`,
  `Papers.arxiv_2303_16188.log_le_four_fourth_root_sub_one`.
- `Papers.arxiv_2303_16188.bfgsL0`, `Papers.arxiv_2303_16188.bfgsTeleQuad`,
  `Papers.arxiv_2303_16188.bfgsRhoStep`, `Papers.arxiv_2303_16188.bfgsSR2Step`,
  `Papers.arxiv_2303_16188.bfgsWInv`, `Papers.arxiv_2303_16188.bfgsRho`,
  their `_def` unfolding lemmas, positivity/order/antitonicity lemmas, $d = 2$ baseline bounds
  (`bfgsWInv_two_le`, `one_sub_bfgsRho_two_ge`), and
  `Papers.arxiv_2303_16188.bfgs_pathwise_W_rho_bound`.
- `Papers.arxiv_2303_16188.bfgsBound0`, `Papers.arxiv_2303_16188.bfgsBound1`,
  `Papers.arxiv_2303_16188.bfgsBound2`, their `_def` lemmas,
  `Papers.arxiv_2303_16188.bfgsBound0_invariant`,
  `Papers.arxiv_2303_16188.bfgsBound1_invariant`,
  `Papers.arxiv_2303_16188.bfgsBound2_invariant`, and
  `Papers.arxiv_2303_16188.bfgs_fourVar_ratio_le`.

## Source correspondence

- Section 5 (`main.tex`, Theorem 5.5) and Appendix E (`main.tex`): deterministic scalar,
  pathwise two-step, and coupled-expectation
  invariants underlying the superlinear convergence bound for randomized block BFGS and DFP.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2303_16188

/-! ### Private Algebraic and Series Helpers -/

private lemma sum_range_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 hr1

private lemma sum_range_mul_pow_succ_le {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, c * r ^ (j + 1) ≤ c * r / (1 - r) := by
  have heq : ∑ j ∈ Finset.range n, c * r ^ (j + 1) = (c * r) * ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (sum_range_pow_le hr0 hr1 n) (mul_nonneg hc hr0)

private lemma sq_one_add_le_exp_two {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 2 ≤ Real.exp (2 * x) := by
  calc
    (1 + x) ^ 2 ≤ (Real.exp x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) 2
    _ = Real.exp (2 * x) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma sum_sqrt_mul_le_sqrt_sum {T : ℕ} {L b : ℕ → ℝ} {S_L B : ℝ}
    (hL_nn : ∀ j, 0 ≤ L j) (hb_nn : ∀ j, 0 ≤ b j)
    (hSL_nn : 0 ≤ S_L) (hB_nn : 0 ≤ B)
    (hsumL : ∑ j ∈ Finset.range T, L j ≤ S_L)
    (hsumB : ∑ j ∈ Finset.range T, b j ≤ B) :
    ∑ j ∈ Finset.range T, √(L j * b j) ≤ √(S_L * B) := by
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · have hb0 : ∀ j ∈ Finset.range T, b j = 0 := fun j hj ↦
      le_antisymm (by linarith [Finset.single_le_sum (fun i _ ↦ hb_nn i) hj]) (hb_nn j)
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [hb0 j hj], ← hB0]; simp
  rcases hSL_nn.eq_or_lt with hSL0 | hSL_pos
  · have hL0 : ∀ j ∈ Finset.range T, L j = 0 := fun j hj ↦
      le_antisymm (by linarith [Finset.single_le_sum (fun i _ ↦ hL_nn i) hj]) (hL_nn j)
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [hL0 j hj], ← hSL0]; simp
  set t := √(B / S_L)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hB_pos hSL_pos)
  have ht_sq : t ^ 2 = B / S_L := Real.sq_sqrt (div_nonneg hB_pos.le hSL_pos.le)
  have hterm : ∀ j, √(L j * b j) ≤ (t * L j + b j / t) / 2 := fun j ↦ by
    have hsq : 0 ≤ (√(t * L j) - √(b j / t)) ^ 2 := sq_nonneg _
    have hs1 := Real.sq_sqrt (mul_nonneg ht_pos.le (hL_nn j))
    have hs2 := Real.sq_sqrt (div_nonneg (hb_nn j) ht_pos.le)
    have hprod : √(t * L j) * √(b j / t) = √(L j * b j) := by
      rw [← Real.sqrt_mul (mul_nonneg ht_pos.le (hL_nn j))]; congr 1; field_simp [ht_pos.ne']
    nlinarith
  have hS_eq : t * S_L = √(S_L * B) := by
    rw [← Real.sqrt_sq (mul_nonneg ht_pos.le hSL_pos.le)]; congr 1
    rw [mul_pow, ht_sq]; field_simp [hSL_pos.ne']
  have hB_eq : B / t = √(S_L * B) := by
    rw [← Real.sqrt_sq (div_nonneg hB_pos.le ht_pos.le)]; congr 1
    rw [div_pow, ht_sq]; field_simp [hB_pos.ne', hSL_pos.ne']
  calc
    ∑ j ∈ Finset.range T, √(L j * b j)
        ≤ ∑ j ∈ Finset.range T, (t * L j + b j / t) / 2 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (t * (∑ j ∈ Finset.range T, L j) + (∑ j ∈ Finset.range T, b j) / t) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    _ ≤ (t * S_L + B / t) / 2 := by linarith [mul_le_mul_of_nonneg_left hsumL ht_pos.le,
          div_le_div_of_nonneg_right hsumB ht_pos.le]
    _ = √(S_L * B) := by linarith

private lemma quad_root_eq_zero {α b L0 : ℝ} (hα : α < 1) (hL0 : 0 ≤ L0) :
    let x := (b + √(b ^ 2 + 4 * (1 - α) * L0)) / (2 * (1 - α))
    (1 - α) * x ^ 2 - b * x - L0 = 0 := by
  intro x; have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hsqrt_sq : √(b ^ 2 + 4 * (1 - α) * L0) ^ 2 = b ^ 2 + 4 * (1 - α) * L0 :=
    Real.sq_sqrt (by positivity)
  have hx_mul : 2 * (1 - α) * x = b + √(b ^ 2 + 4 * (1 - α) * L0) := by
    dsimp [x]; field_simp [h1α.ne']
  have h4 : 4 * (1 - α) * ((1 - α) * x ^ 2 - b * x - L0) =
      (2 * (1 - α) * x) ^ 2 - 2 * b * (2 * (1 - α) * x) - 4 * (1 - α) * L0 := by ring
  rw [hx_mul] at h4
  exact (mul_eq_zero.mp (by linarith : 4 * (1 - α) * _ = 0)).resolve_left (by linarith)

private lemma quad_root_nonneg {α b L0 : ℝ} (hα : α < 1) (hL0 : 0 ≤ L0) :
    0 ≤ (b + √(b ^ 2 + 4 * (1 - α) * L0)) / (2 * (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have habs : |b| ≤ √(b ^ 2 + 4 * (1 - α) * L0) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  exact div_nonneg (by linarith [neg_abs_le b]) (by linarith)

private lemma quad_root_le_of_nonpos {α b L0 u : ℝ} (hα : α < 1) (hL0 : 0 ≤ L0)
    (hle : (1 - α) * u ^ 2 - b * u - L0 ≤ 0) :
    u ≤ (b + √(b ^ 2 + 4 * (1 - α) * L0)) / (2 * (1 - α)) := by
  set x := (b + √(b ^ 2 + 4 * (1 - α) * L0)) / (2 * (1 - α)); by_contra! hux
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hx_mul : 2 * (1 - α) * x = b + √(b ^ 2 + 4 * (1 - α) * L0) := by
    dsimp [x]; field_simp [h1α.ne']
  have hlin : 0 < (1 - α) * (u + x) - b := by
    have : 2 * (1 - α) * x < (1 - α) * (u + x) := by nlinarith
    linarith [Real.sqrt_nonneg (b ^ 2 + 4 * (1 - α) * L0)]
  have hdiff : ((1 - α) * u ^ 2 - b * u - L0) - ((1 - α) * x ^ 2 - b * x - L0) =
      (u - x) * ((1 - α) * (u + x) - b) := by ring
  have hroot := quad_root_eq_zero (b := b) hα hL0
  have hpos : 0 < (u - x) * ((1 - α) * (u + x) - b) := mul_pos (sub_pos.mpr hux) hlin
  linarith

/-! ### 1. Scalar `d = 1, k = 0` Rescaled Invariant -/

/-- For the scalar `d = 1, k = 0` self-concordant rescaled Newton method (`G_t` unchanged up to
rescaling `G_{t+1} = (1 + M r_t) G_t`), if `L_0 ≤ ln 2 / (4 η_0)` and `a_0 ≤ η_0` with
`a_t ≥ 1`, then `L_t` is monotonically nonincreasing and `a_t ≤ 2 η_0` for all `t`. -/
theorem d1_k0_rescaled_invariant {η₀ : ℝ} (hη₀ : 1 ≤ η₀) {Lseq Rseq aseq : ℕ → ℝ}
    (hL_nn : ∀ t, 0 ≤ Lseq t) (hR_eq : ∀ t, Rseq t = Lseq t / aseq t)
    (ha_ge : ∀ t, 1 ≤ aseq t) (ha_zero : aseq 0 ≤ η₀)
    (ha_succ : ∀ t, aseq (t + 1) ≤ (1 + Rseq t) ^ 2 * aseq t)
    (hL_succ : ∀ t, Lseq (t + 1) ≤
      (1 + Rseq t / 2) * ((1 - 1 / aseq t) * Lseq t + Rseq t ^ 2 / 2))
    (hinit : Lseq 0 ≤ Real.log 2 / (4 * η₀)) :
    ∀ t : ℕ, Lseq (t + 1) ≤ Lseq t ∧ aseq t ≤ 2 * η₀ ∧ Lseq t ≤ Lseq 0 := by
  have hη₀_pos : 0 < η₀ := by linarith
  have hL0_le : Lseq 0 ≤ 1 / 5 := by
    have hdiv : Real.log 2 / (4 * η₀) ≤ (4 / 5) / (4 * 1) :=
      div_le_div₀ (by positivity) (lt_trans Real.log_two_lt_d9 (by norm_num)).le
        (by norm_num) (by linarith)
    linarith
  have hR_nn : ∀ t, 0 ≤ Rseq t := fun t ↦ by
    rw [hR_eq t]; exact div_nonneg (hL_nn t) (by linarith [ha_ge t])
  have hstep : ∀ t, Lseq t ≤ 1 / 5 → Lseq (t + 1) ≤ Lseq t - (4 / 5) * Rseq t := fun t hLt ↦ by
    have hat_pos : 0 < aseq t := by linarith [ha_ge t]
    have hRt_le : Rseq t ≤ Lseq t := by rw [hR_eq t]; exact div_le_self (hL_nn t) (ha_ge t)
    have h1_sub : (1 - 1 / aseq t) * Lseq t = Lseq t - Rseq t := by
      rw [hR_eq t]; field_simp [hat_pos.ne']
    have hquad : Rseq t ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ (hR_nn t) (hRt_le.trans hLt) 2
    have hmul : (4 / 5) * Rseq t ≤ Rseq t * (1 - Lseq t / 2 - Rseq t ^ 2 / 4) := by
      have : 4 / 5 ≤ 1 - Lseq t / 2 - Rseq t ^ 2 / 4 := by linarith
      nlinarith [hR_nn t]
    have halg : (1 + Rseq t / 2) * (Lseq t - Rseq t + Rseq t ^ 2 / 2) =
        Lseq t - Rseq t * (1 - Lseq t / 2 - Rseq t ^ 2 / 4) := by ring
    have h1 := hL_succ t; rw [h1_sub, halg] at h1; linarith
  have hL_mono : ∀ t, Lseq t ≤ Lseq 0 ∧ Lseq (t + 1) ≤ Lseq t := fun t ↦ by
    induction t with
    | zero => exact ⟨le_rfl, by linarith [hstep 0 hL0_le, hR_nn 0]⟩
    | succ t ih => exact ⟨ih.2.trans ih.1,
        by linarith [hstep (t + 1) ((ih.2.trans ih.1).trans hL0_le), hR_nn (t + 1)]⟩
  have hsum_R : ∀ t, ∑ j ∈ Finset.range t, Rseq j ≤ 1 / 4 := fun t ↦ by
    have htele : ∑ j ∈ Finset.range t, (4 / 5) * Rseq j ≤ Lseq 0 - Lseq t := by
      rw [← Finset.sum_range_sub' Lseq t]
      exact Finset.sum_le_sum fun j _ ↦ by linarith [hstep j ((hL_mono j).1.trans hL0_le)]
    rw [← Finset.mul_sum] at htele; linarith [hL_nn t]
  have ha_exp : ∀ t, aseq t ≤ η₀ * Real.exp (2 * ∑ j ∈ Finset.range t, Rseq j) := fun t ↦ by
    induction t with
    | zero => simp [ha_zero]
    | succ t ih => exact (ha_succ t).trans ((mul_le_mul (sq_one_add_le_exp_two (hR_nn t)) ih
        (by linarith [ha_ge t]) (Real.exp_pos _).le).trans_eq
        (by rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring))
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg,
      le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1; linarith
  intro t
  have hexp_t : Real.exp (2 * ∑ j ∈ Finset.range t, Rseq j) ≤ Real.exp (1 / 2) :=
    Real.exp_le_exp.mpr (by linarith [hsum_R t])
  exact ⟨(hL_mono t).2, (ha_exp t).trans ((mul_le_mul_of_nonneg_left (hexp_t.trans hexp_half)
    hη₀_pos.le).trans_eq (mul_comm _ _)), (hL_mono t).1⟩

/-! ### 2. Exponential/Logarithmic Bounds and Two-Step Pathwise `S_R`, `W_inv`, `ρ` Bounds -/

/-- Upper bound `Real.log 2 < 0.6931471808`. -/
theorem log_two_lt_upper : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9

/-- Lower bound `1 - q ≤ -Real.log q` for `0 < q`. -/
theorem neg_log_ge_one_sub {q : ℝ} (hq : 0 < q) : 1 - q ≤ -Real.log q := by
  linarith [Real.log_le_sub_one_of_pos hq]

/-- Upper bound `-Real.log q ≤ (1 - q) / √q` for `0 < q ≤ 1`. -/
theorem neg_log_le_div_sqrt {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    -Real.log q ≤ (1 - q) / √q := by
  set u := √q; have hu_pos : 0 < u := Real.sqrt_pos.mpr hq0
  have hu_le : u ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq1
  let f : ℝ → ℝ := fun x ↦ x⁻¹ - x + 2 * Real.log x
  let f' : ℝ → ℝ := fun x ↦ -(x ^ 2)⁻¹ - 1 + 2 * x⁻¹
  have hne : ∀ x ∈ Set.Icc u 1, x ≠ 0 := fun x hx ↦ ne_of_gt (hu_pos.trans_le hx.1)
  have hcont : ContinuousOn f (Set.Icc u 1) := ((continuousOn_inv₀.mono hne).sub
    continuousOn_id).add (continuousOn_const.mul (Real.continuousOn_log.mono hne))
  have hderiv : ∀ x ∈ interior (Set.Icc u 1),
      HasDerivWithinAt f (f' x) (interior (Set.Icc u 1)) x := fun x hx ↦ by
    rw [interior_Icc] at hx; have hx_pos : 0 < x := hu_pos.trans hx.1
    exact (((hasDerivAt_inv hx_pos.ne').sub (hasDerivAt_id x)).add
      (by simpa using (Real.hasDerivAt_log hx_pos.ne').const_mul 2)).hasDerivWithinAt
  have hnonpos : ∀ x ∈ interior (Set.Icc u 1), f' x ≤ 0 := fun x hx ↦ by
    rw [interior_Icc] at hx; have hx_pos : 0 < x := hu_pos.trans hx.1
    rw [show f' x = -(x⁻¹ - 1) ^ 2 by dsimp [f']; field_simp [hx_pos.ne']; ring]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hf_le : f 1 ≤ f u := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u 1) hcont
    hderiv hnonpos ⟨le_rfl, hu_le⟩ ⟨hu_le, le_rfl⟩ hu_le
  have hf1 : f 1 = 0 := by simp [f]
  have hu_sq : u ^ (2 : ℕ) = q := Real.sq_sqrt hq0.le
  have hlog_u : 2 * Real.log u = Real.log q := by rw [← hu_sq, Real.log_pow]; push_cast; ring
  have hinv_u : u⁻¹ - u = (1 - q) / √q := by
    dsimp [u] at hu_sq ⊢; field_simp [hu_pos.ne']; linarith
  have hfu : f u = (1 - q) / √q + Real.log q := by dsimp [f]; linarith
  linarith

/-- Fourth-root upper bound `Real.log t ≤ 4 * (√(√t) - 1)` for `1 ≤ t`. -/
theorem log_le_four_fourth_root_sub_one {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 4 * (√(√t) - 1) := by
  set u := √(√t)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le ht))
  have hu4 : u ^ 4 = t := by
    calc
      u ^ 4 = (√(√t) ^ 2) ^ 2 := by ring
      _ = (√t) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg t)]
      _ = t := Real.sq_sqrt (zero_le_one.trans ht)
  rw [show Real.log t = 4 * Real.log u by rw [← hu4, Real.log_pow]; ring]
  linarith [Real.log_le_sub_one_of_pos hu_pos]

/-- Initial scaled Newton decrement threshold `L_0(d, η_0) = ln 2 / (4 d η_0)` for block BFGS. -/
def bfgsL0 (d : ℕ) (η₀ : ℝ) : ℝ :=
  Real.log 2 / (4 * (d : ℝ) * η₀)

/-- Definitional unfolding of `bfgsL0`. -/
theorem bfgsL0_def (d : ℕ) (η₀ : ℝ) :
    bfgsL0 d η₀ = Real.log 2 / (4 * (d : ℝ) * η₀) := by rw [bfgsL0]

/-- Quadratic telescoping step-sum bound `bfgsTeleQuad L0 S_L c_eta`. -/
def bfgsTeleQuad (L0 S_L c_eta : ℝ) : ℝ :=
  let alpha := (1 + L0 / 4) * L0
  let b := alpha * √(S_L / c_eta)
  let x := (b + √(b ^ 2 + 4 * (1 - alpha) * L0)) / (2 * (1 - alpha))
  min S_L (x ^ 2 + √(S_L / c_eta) * x)

/-- Definitional unfolding of `bfgsTeleQuad`. -/
theorem bfgsTeleQuad_def (L0 S_L c_eta : ℝ) :
    bfgsTeleQuad L0 S_L c_eta =
      let alpha := (1 + L0 / 4) * L0
      let b := alpha * √(S_L / c_eta)
      let x := (b + √(b ^ 2 + 4 * (1 - alpha) * L0)) / (2 * (1 - alpha))
      min S_L (x ^ 2 + √(S_L / c_eta) * x) := by rw [bfgsTeleQuad]

/-- One-step contraction update `bfgsRhoStep L0 W_inv η₀` from exponential drift `W_inv`. -/
def bfgsRhoStep (L0 W_inv η₀ : ℝ) : ℝ :=
  min (1 - 1 / (2 * η₀)) (1 - (1 - L0 ^ 2 / 4) / (W_inv * η₀) + L0 / 2)

/-- Definitional unfolding of `bfgsRhoStep`. -/
theorem bfgsRhoStep_def (L0 W_inv η₀ : ℝ) :
    bfgsRhoStep L0 W_inv η₀ =
      min (1 - 1 / (2 * η₀)) (1 - (1 - L0 ^ 2 / 4) / (W_inv * η₀) + L0 / 2) := by
  rw [bfgsRhoStep]

/-- Two-step pathwise step-sum bound `S_{R,1}(d, η_0)` for `d ≥ 2`. -/
def bfgsSR2Step (d : ℕ) (η₀ : ℝ) : ℝ :=
  let L0 := bfgsL0 d η₀
  let rho0 := 1 - 1 / (2 * η₀)
  let c_eta := η₀ / (2 * (η₀ + 1))
  let S_R0 := bfgsTeleQuad L0 (L0 / (1 - rho0)) c_eta
  let rho1 := bfgsRhoStep L0 (Real.exp (2 * S_R0)) η₀
  bfgsTeleQuad L0 (L0 / (1 - rho1)) c_eta

/-- Definitional unfolding of `bfgsSR2Step`. -/
theorem bfgsSR2Step_def (d : ℕ) (η₀ : ℝ) :
    bfgsSR2Step d η₀ =
      let L0 := bfgsL0 d η₀
      let rho0 := 1 - 1 / (2 * η₀)
      let c_eta := η₀ / (2 * (η₀ + 1))
      let S_R0 := bfgsTeleQuad L0 (L0 / (1 - rho0)) c_eta
      let rho1 := bfgsRhoStep L0 (Real.exp (2 * S_R0)) η₀
      bfgsTeleQuad L0 (L0 / (1 - rho1)) c_eta := by rw [bfgsSR2Step]

/-- Two-step exponential drift factor `W_inv(d, η_0) = exp(2 * bfgsSR2Step d η_0)`. -/
def bfgsWInv (d : ℕ) (η₀ : ℝ) : ℝ :=
  Real.exp (2 * bfgsSR2Step d η₀)

/-- Definitional unfolding of `bfgsWInv`. -/
theorem bfgsWInv_def (d : ℕ) (η₀ : ℝ) :
    bfgsWInv d η₀ = Real.exp (2 * bfgsSR2Step d η₀) := by rw [bfgsWInv]

/-- Two-step geometric contraction factor `ρ(d, η_0)` for `d ≥ 2`. -/
def bfgsRho (d : ℕ) (η₀ : ℝ) : ℝ :=
  bfgsRhoStep (bfgsL0 d η₀) (bfgsWInv d η₀) η₀

/-- Definitional unfolding of `bfgsRho`. -/
theorem bfgsRho_def (d : ℕ) (η₀ : ℝ) :
    bfgsRho d η₀ = bfgsRhoStep (bfgsL0 d η₀) (bfgsWInv d η₀) η₀ := by rw [bfgsRho]

/-- Positivity of `bfgsL0 d η₀` for `2 ≤ d` and `1 ≤ η₀`. -/
theorem bfgsL0_pos {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀) :
    0 < bfgsL0 d η₀ := by
  rw [bfgsL0_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity

/-- Uniform dimension bound `bfgsL0 d η₀ ≤ Real.log 2 / (8 * η₀)` for `2 ≤ d` and `1 ≤ η₀`. -/
theorem bfgsL0_le {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀) :
    bfgsL0 d η₀ ≤ Real.log 2 / (8 * η₀) := by
  rw [bfgsL0_def]; have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact div_le_div_of_nonneg_left (Real.log_nonneg one_le_two) (by linarith) (by nlinarith)

/-- Antitonicity of `bfgsL0 d η₀` in the dimension `d` for `2 ≤ d₂ ≤ d₁` and `1 ≤ η₀`. -/
theorem bfgsL0_antitone_dim {d₁ d₂ : ℕ} {η₀ : ℝ} (hd₂ : 2 ≤ d₂) (hd : d₂ ≤ d₁)
    (hη₀ : 1 ≤ η₀) :
    bfgsL0 d₁ η₀ ≤ bfgsL0 d₂ η₀ := by
  rw [bfgsL0_def, bfgsL0_def]
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  have hd_le : (d₂ : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd
  exact div_le_div_of_nonneg_left (Real.log_nonneg one_le_two) (by positivity) (by nlinarith)

private lemma bfgsTeleQuad_nonneg {L0 S_L c_eta : ℝ} (hL0 : 0 ≤ L0)
    (hα : (1 + L0 / 4) * L0 < 1) (hSL : 0 ≤ S_L) :
    0 ≤ bfgsTeleQuad L0 S_L c_eta := by
  rw [bfgsTeleQuad_def]; dsimp only
  have hx := quad_root_nonneg (b := (1 + L0 / 4) * L0 * √(S_L / c_eta)) hα hL0
  have hsqrt : 0 ≤ √(S_L / c_eta) := Real.sqrt_nonneg _; exact le_min hSL (by positivity)

private lemma bfgsTeleQuad_pos {L0 S_L c_eta : ℝ} (hL0 : 0 < L0)
    (hα : (1 + L0 / 4) * L0 < 1) (hSL : 0 < S_L) :
    0 < bfgsTeleQuad L0 S_L c_eta := by
  rw [bfgsTeleQuad_def]; dsimp only
  set alpha := (1 + L0 / 4) * L0; set b := alpha * √(S_L / c_eta)
  have h1α : 0 < 1 - alpha := sub_pos.mpr hα
  have hx_pos : 0 < (b + √(b ^ 2 + 4 * (1 - alpha) * L0)) / (2 * (1 - alpha)) := by
    refine div_pos ?_ (by linarith)
    have habs : |b| < √(b ^ 2 + 4 * (1 - alpha) * L0) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
    linarith [neg_abs_le b]
  have hsqrt : 0 ≤ √(S_L / c_eta) := Real.sqrt_nonneg _; exact lt_min hSL (by positivity)

private lemma bfgsTeleQuad_mono {L0₁ L0₂ S_L₁ S_L₂ c_eta : ℝ}
    (hL0₁ : 0 ≤ L0₁) (hL0_le : L0₁ ≤ L0₂) (hα₂ : (1 + L0₂ / 4) * L0₂ < 1)
    (hSL_le : S_L₁ ≤ S_L₂) (hc : 0 < c_eta) :
    bfgsTeleQuad L0₁ S_L₁ c_eta ≤ bfgsTeleQuad L0₂ S_L₂ c_eta := by
  rw [bfgsTeleQuad_def, bfgsTeleQuad_def]; dsimp only
  set α₁ := (1 + L0₁ / 4) * L0₁; set α₂ := (1 + L0₂ / 4) * L0₂
  have hL0₂ : 0 ≤ L0₂ := hL0₁.trans hL0_le
  have hα_le : α₁ ≤ α₂ := by dsimp [α₁, α₂]; nlinarith
  have hα₁ : α₁ < 1 := hα_le.trans_lt hα₂
  set k₁ := √(S_L₁ / c_eta); set k₂ := √(S_L₂ / c_eta); have hk₁ : 0 ≤ k₁ := Real.sqrt_nonneg _
  have hk_le : k₁ ≤ k₂ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hSL_le hc.le)
  set b₁ := α₁ * k₁; set b₂ := α₂ * k₂
  have hb_le : b₁ ≤ b₂ := mul_le_mul hα_le hk_le hk₁ (mul_nonneg (by linarith) hL0₂)
  set x₁ := (b₁ + √(b₁ ^ 2 + 4 * (1 - α₁) * L0₁)) / (2 * (1 - α₁))
  set x₂ := (b₂ + √(b₂ ^ 2 + 4 * (1 - α₂) * L0₂)) / (2 * (1 - α₂))
  have hx₁_nn : 0 ≤ x₁ := quad_root_nonneg hα₁ hL0₁
  have hx₁_root : (1 - α₁) * x₁ ^ 2 - b₁ * x₁ - L0₁ = 0 := quad_root_eq_zero hα₁ hL0₁
  have hx₁_le : x₁ ≤ x₂ := by
    refine quad_root_le_of_nonpos hα₂ hL0₂ ?_
    have h1 : (1 - α₂) * x₁ ^ 2 ≤ (1 - α₁) * x₁ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x₁)
    have h2 : b₁ * x₁ ≤ b₂ * x₁ := mul_le_mul_of_nonneg_right hb_le hx₁_nn
    linarith
  exact min_le_min hSL_le (add_le_add (pow_le_pow_left₀ hx₁_nn hx₁_le 2)
    (mul_le_mul hk_le hx₁_le hx₁_nn (hk₁.trans hk_le)))

private lemma bfgsRhoStep_mono {L0₁ L0₂ W₁ W₂ η₀ : ℝ}
    (hL0₁ : 0 ≤ L0₁) (hL0_le : L0₁ ≤ L0₂) (hL0₂ : L0₂ ≤ 1)
    (hW₁ : 1 ≤ W₁) (hW_le : W₁ ≤ W₂) (hη₀ : 1 ≤ η₀) :
    bfgsRhoStep L0₁ W₁ η₀ ≤ bfgsRhoStep L0₂ W₂ η₀ := by
  rw [bfgsRhoStep_def, bfgsRhoStep_def]; have hη₀_pos : 0 < η₀ := by linarith
  have hnum_nn : 0 ≤ 1 - L0₂ ^ 2 / 4 := by nlinarith
  have hnum_le : 1 - L0₂ ^ 2 / 4 ≤ 1 - L0₁ ^ 2 / 4 := by nlinarith
  have hdiv1 : (1 - L0₂ ^ 2 / 4) / (W₂ * η₀) ≤ (1 - L0₂ ^ 2 / 4) / (W₁ * η₀) :=
    div_le_div_of_nonneg_left hnum_nn (by positivity) (mul_le_mul_of_nonneg_right hW_le hη₀_pos.le)
  have hdiv2 : (1 - L0₂ ^ 2 / 4) / (W₁ * η₀) ≤ (1 - L0₁ ^ 2 / 4) / (W₁ * η₀) :=
    div_le_div_of_nonneg_right hnum_le (by positivity)
  exact min_le_min_left _ (by linarith)

private lemma bfgsRhoStep_pos {L0 W_inv η₀ : ℝ} (hL0 : 0 < L0) (hW : 1 ≤ W_inv)
    (hη₀ : 1 ≤ η₀) :
    0 < bfgsRhoStep L0 W_inv η₀ := by
  rw [bfgsRhoStep_def]
  have h1 : 1 / (2 * η₀) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have h2 : (1 - L0 ^ 2 / 4) / (W_inv * η₀) < 1 :=
    (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hL0])
  exact lt_min (by linarith) (by linarith)

private lemma bfgsRhoStep_lt_one {L0 W_inv η₀ : ℝ} (hη₀ : 1 ≤ η₀) :
    bfgsRhoStep L0 W_inv η₀ < 1 := by
  rw [bfgsRhoStep_def]; have hpos : 0 < 1 / (2 * η₀) := by positivity
  exact (min_le_left _ _).trans_lt (by linarith)

private lemma bfgsL0_le_eighth {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀) :
    bfgsL0 d η₀ ≤ 1 / 8 := by
  have h2 : Real.log 2 / (8 * η₀) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [Real.log_two_lt_d9]
  exact (bfgsL0_le hd hη₀).trans h2

private lemma bfgsL0_alpha_lt_one {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀) :
    (1 + bfgsL0 d η₀ / 4) * bfgsL0 d η₀ < 1 := by
  have hpos := bfgsL0_pos hd hη₀; have hle := bfgsL0_le_eighth hd hη₀; nlinarith

/-- Positivity of `bfgsSR2Step d η₀` for `2 ≤ d` and `1 ≤ η₀`. -/
theorem bfgsSR2Step_pos {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀) :
    0 < bfgsSR2Step d η₀ := by
  rw [bfgsSR2Step_def]; dsimp only; have hL0 := bfgsL0_pos hd hη₀
  exact bfgsTeleQuad_pos hL0 (bfgsL0_alpha_lt_one hd hη₀)
    (div_pos hL0 (sub_pos.mpr (bfgsRhoStep_lt_one hη₀)))

/-- Lower bound `1 ≤ bfgsWInv d η₀` for `2 ≤ d` and `1 ≤ η₀`. -/
theorem bfgsWInv_ge_one {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀) :
    1 ≤ bfgsWInv d η₀ := by
  rw [bfgsWInv_def]
  exact Real.one_le_exp (mul_nonneg zero_le_two (bfgsSR2Step_pos hd hη₀).le)

/-- Positivity of `bfgsRho d η₀` for `2 ≤ d` and `1 ≤ η₀`. -/
theorem bfgsRho_pos {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀) :
    0 < bfgsRho d η₀ := by
  rw [bfgsRho_def]
  exact bfgsRhoStep_pos (bfgsL0_pos hd hη₀) (bfgsWInv_ge_one hd hη₀) hη₀

/-- Strict upper bound `bfgsRho d η₀ < 1` for `1 ≤ η₀`. -/
theorem bfgsRho_lt_one {d : ℕ} {η₀ : ℝ} (hη₀ : 1 ≤ η₀) :
    bfgsRho d η₀ < 1 := by
  rw [bfgsRho_def]; exact bfgsRhoStep_lt_one hη₀

/-- Baseline comparison `bfgsRho d η₀ ≤ 1 - 1 / (2 * η₀)`. -/
theorem bfgsRho_le_rho0 (d : ℕ) (η₀ : ℝ) :
    bfgsRho d η₀ ≤ 1 - 1 / (2 * η₀) := by
  rw [bfgsRho_def, bfgsRhoStep_def]; exact min_le_left _ _

/-- Antitonicity of `bfgsSR2Step d η₀` in `d` for `2 ≤ d₂ ≤ d₁` and `1 ≤ η₀`. -/
theorem bfgsSR2Step_antitone_dim {d₁ d₂ : ℕ} {η₀ : ℝ} (hd₂ : 2 ≤ d₂) (hd : d₂ ≤ d₁)
    (hη₀ : 1 ≤ η₀) :
    bfgsSR2Step d₁ η₀ ≤ bfgsSR2Step d₂ η₀ := by
  have hd₁ : 2 ≤ d₁ := hd₂.trans hd; rw [bfgsSR2Step_def, bfgsSR2Step_def]; dsimp only
  have hL0₁ := bfgsL0_pos hd₁ hη₀; have hL0₂ := bfgsL0_pos hd₂ hη₀
  have hL0_le := bfgsL0_antitone_dim hd₂ hd hη₀; have hα₂ := bfgsL0_alpha_lt_one hd₂ hη₀
  have hη₀_pos : 0 < η₀ := by linarith
  have hc : 0 < η₀ / (2 * (η₀ + 1)) := by positivity
  set rho0 := 1 - 1 / (2 * η₀)
  have h1rho0 : 0 < 1 - rho0 := by
    rw [show 1 - rho0 = 1 / (2 * η₀) by dsimp [rho0]; ring]; positivity
  have hSR0_le := bfgsTeleQuad_mono hL0₁.le hL0_le hα₂
    (div_le_div_of_nonneg_right hL0_le h1rho0.le) hc
  have hSR0₁_nn := bfgsTeleQuad_nonneg (c_eta := η₀ / (2 * (η₀ + 1))) hL0₁.le
    (bfgsL0_alpha_lt_one hd₁ hη₀) (div_nonneg hL0₁.le h1rho0.le)
  have hrho1_le := bfgsRhoStep_mono hL0₁.le hL0_le
    ((bfgsL0_le_eighth hd₂ hη₀).trans (by norm_num))
    (Real.one_le_exp (mul_nonneg zero_le_two hSR0₁_nn))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSR0_le zero_le_two)) hη₀
  exact bfgsTeleQuad_mono hL0₁.le hL0_le hα₂
    (div_le_div₀ hL0₂.le hL0_le (sub_pos.mpr (bfgsRhoStep_lt_one hη₀))
      (sub_le_sub_left hrho1_le 1)) hc

/-- Antitonicity of `bfgsWInv d η₀` in `d` for `2 ≤ d₂ ≤ d₁` and `1 ≤ η₀`. -/
theorem bfgsWInv_antitone_dim {d₁ d₂ : ℕ} {η₀ : ℝ} (hd₂ : 2 ≤ d₂) (hd : d₂ ≤ d₁)
    (hη₀ : 1 ≤ η₀) :
    bfgsWInv d₁ η₀ ≤ bfgsWInv d₂ η₀ := by
  rw [bfgsWInv_def, bfgsWInv_def]
  exact Real.exp_le_exp.mpr (by linarith [bfgsSR2Step_antitone_dim hd₂ hd hη₀])

/-- Antitonicity of `bfgsRho d η₀` in `d` for `2 ≤ d₂ ≤ d₁` and `1 ≤ η₀`. -/
theorem bfgsRho_antitone_dim {d₁ d₂ : ℕ} {η₀ : ℝ} (hd₂ : 2 ≤ d₂) (hd : d₂ ≤ d₁)
    (hη₀ : 1 ≤ η₀) :
    bfgsRho d₁ η₀ ≤ bfgsRho d₂ η₀ := by
  have hd₁ : 2 ≤ d₁ := hd₂.trans hd; rw [bfgsRho_def, bfgsRho_def]
  exact bfgsRhoStep_mono (bfgsL0_pos hd₁ hη₀).le (bfgsL0_antitone_dim hd₂ hd hη₀)
    ((bfgsL0_le_eighth hd₂ hη₀).trans (by norm_num)) (bfgsWInv_ge_one hd₁ hη₀)
    (bfgsWInv_antitone_dim hd₂ hd hη₀) hη₀

private lemma exp_le_taylor_five {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have h := Real.exp_bound' hx0 hx1 (n := 5) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h; linarith

private lemma bfgsL0_two_eta_le {η₀ : ℝ} (hη₀ : 1 ≤ η₀) :
    bfgsL0 2 η₀ = Real.log 2 / (8 * η₀) ∧ bfgsL0 2 η₀ * η₀ ≤ 6931471808 / 80000000000 := by
  have hη₀_pos : 0 < η₀ := by linarith
  have hL0_eq : bfgsL0 2 η₀ = Real.log 2 / (8 * η₀) := by rw [bfgsL0_def]; norm_num
  refine ⟨hL0_eq, ?_⟩
  rw [hL0_eq, show Real.log 2 / (8 * η₀) * η₀ = Real.log 2 / 8 by field_simp [hη₀_pos.ne']]
  linarith [Real.log_two_lt_d9]

private lemma exp_two_bfgsTeleQuad_rho0_le {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀) :
    Real.exp (2 * bfgsTeleQuad (bfgsL0 d η₀) (bfgsL0 d η₀ / (1 - (1 - 1 / (2 * η₀))))
      (η₀ / (2 * (η₀ + 1)))) ≤ 577 / 408 := by
  have hη₀_pos : 0 < η₀ := by linarith
  have h1 : bfgsTeleQuad (bfgsL0 d η₀) (bfgsL0 d η₀ / (1 - (1 - 1 / (2 * η₀))))
      (η₀ / (2 * (η₀ + 1))) ≤ bfgsL0 d η₀ / (1 - (1 - 1 / (2 * η₀))) := by
    rw [bfgsTeleQuad_def]; exact min_le_left _ _
  have h2 : bfgsL0 d η₀ / (1 - (1 - 1 / (2 * η₀))) ≤ Real.log 2 / 4 := by
    rw [show 1 - (1 - 1 / (2 * η₀)) = 1 / (2 * η₀) by ring]
    exact (div_le_div_of_nonneg_right (bfgsL0_le hd hη₀) (by positivity)).trans_eq
      (by field_simp [hη₀_pos.ne']; ring)
  have hsqrt2 : Real.exp (Real.log 2 / 2) = √2 := by
    rw [← Real.sqrt_sq (Real.exp_pos (Real.log 2 / 2)).le, ← Real.exp_nat_mul,
      show (2 : ℕ) * (Real.log 2 / 2) = Real.log 2 by push_cast; ring, Real.exp_log zero_lt_two]
  have h577 : √2 ≤ 577 / 408 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hexp : Real.exp (2 * bfgsTeleQuad (bfgsL0 d η₀)
      (bfgsL0 d η₀ / (1 - (1 - 1 / (2 * η₀)))) (η₀ / (2 * (η₀ + 1)))) ≤
      Real.exp (Real.log 2 / 2) := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma one_sub_bfgsRhoStep_ge_of_le {L0 W_inv η₀ : ℝ}
    (hL0_nn : 0 ≤ L0) (hL0_eta : L0 * η₀ ≤ 6931471808 / 80000000000)
    (hW_pos : 0 < W_inv) (hW_hi : W_inv ≤ 577 / 408) (hη₀ : 1 ≤ η₀) :
    ((1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4) / W_inv -
        (6931471808 / 80000000000) / 2) / η₀ ≤ 1 - bfgsRhoStep L0 W_inv η₀ ∧
      bfgsRhoStep L0 W_inv η₀ = 1 - (1 - L0 ^ 2 / 4) / (W_inv * η₀) + L0 / 2 := by
  have hη₀_pos : 0 < η₀ := by linarith
  have hL0_le : L0 ≤ 6931471808 / 80000000000 := by linarith [mul_le_mul_of_nonneg_left hη₀ hL0_nn]
  have hnum_lo : 1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4 ≤ 1 - L0 ^ 2 / 4 := by
    linarith [pow_le_pow_left₀ hL0_nn hL0_le 2]
  have hnum_pos : 0 < 1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4 := by norm_num
  have hdiv1 := div_le_div_of_nonneg_right hnum_lo (by positivity : 0 < W_inv * η₀).le
  have hdiv_eq : (1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4) / (W_inv * η₀) =
      ((1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4) / W_inv) / η₀ := by
    field_simp [hW_pos.ne', hη₀_pos.ne']
  have hL0_div : L0 / 2 ≤ ((6931471808 / 80000000000 : ℝ) / 2) / η₀ := by
    rw [le_div_iff₀ hη₀_pos]; linarith
  have hsub_ge : ((1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4) / W_inv -
      (6931471808 / 80000000000) / 2) / η₀ ≤
      (1 - L0 ^ 2 / 4) / (W_inv * η₀) - L0 / 2 := by rw [sub_div, ← hdiv_eq]; linarith
  have h_half_le : 1 / (2 * η₀) ≤ ((1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4) / W_inv -
      (6931471808 / 80000000000) / 2) / η₀ := by
    rw [show 1 / (2 * η₀) = (1 / 2 : ℝ) / η₀ by ring]
    refine div_le_div_of_nonneg_right ?_ hη₀_pos.le
    have hW_div := div_le_div_of_nonneg_left hnum_pos.le hW_pos hW_hi
    norm_num at hW_div ⊢; linarith
  have hmin_eq : bfgsRhoStep L0 W_inv η₀ = 1 - (1 - L0 ^ 2 / 4) / (W_inv * η₀) + L0 / 2 := by
    rw [bfgsRhoStep_def]; exact min_eq_right (by linarith)
  exact ⟨by rw [hmin_eq]; linarith, hmin_eq⟩

private lemma bfgsWInv_two_le_tight {η₀ : ℝ} (hη₀ : 1 ≤ η₀) :
    bfgsWInv 2 η₀ ≤ 1299 / 1000 := by
  have hη₀_pos : 0 < η₀ := by linarith
  have hL0_eta := (bfgsL0_two_eta_le hη₀).2
  have hW0_le := exp_two_bfgsTeleQuad_rho0_le le_rfl hη₀
  rw [bfgsWInv_def, bfgsSR2Step_def]; dsimp only; set L0 := bfgsL0 2 η₀
  set W0 := Real.exp (2 * bfgsTeleQuad L0 (L0 / (1 - (1 - 1 / (2 * η₀)))) (η₀ / (2 * (η₀ + 1))))
  set rho1 := bfgsRhoStep L0 W0 η₀
  have hrho1 := one_sub_bfgsRhoStep_ge_of_le (bfgsL0_pos le_rfl hη₀).le hL0_eta
    (Real.exp_pos _) hW0_le hη₀
  have hr1_eta : (662456 / 1000000 : ℝ) / η₀ ≤ 1 - rho1 := by
    have hdiv := div_le_div_of_nonneg_left
      (by norm_num : (0 : ℝ) ≤ 1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4)
      (Real.exp_pos _) hW0_le
    have hc : (662456 / 1000000 : ℝ) ≤ (1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4) /
        (577 / 408) - (6931471808 / 80000000000) / 2 := by norm_num
    change (1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4) / (577 / 408) ≤
      (1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4) / W0 at hdiv
    exact (div_le_div_of_nonneg_right (by linarith) hη₀_pos.le).trans hrho1.1
  have hr1_pos : 0 < 1 - rho1 := lt_of_lt_of_le (by positivity) hr1_eta
  have hSR1_le : bfgsTeleQuad L0 (L0 / (1 - rho1)) (η₀ / (2 * (η₀ + 1))) ≤ 130792 / 1000000 := by
    have h1 : bfgsTeleQuad L0 (L0 / (1 - rho1)) (η₀ / (2 * (η₀ + 1))) ≤ L0 / (1 - rho1) := by
      rw [bfgsTeleQuad_def]; exact min_le_left _ _
    have h2 : L0 / (1 - rho1) ≤ (6931471808 / 80000000000 : ℝ) / (662456 / 1000000) := by
      rw [show L0 / (1 - rho1) = (L0 * η₀) / ((1 - rho1) * η₀) by
        field_simp [hr1_pos.ne', hη₀_pos.ne']]
      exact div_le_div₀ (by positivity) hL0_eta (by norm_num) ((div_le_iff₀ hη₀_pos).mp hr1_eta)
    norm_num at h2; linarith
  have hexp_le := Real.exp_le_exp.mpr (by linarith :
    2 * bfgsTeleQuad L0 (L0 / (1 - rho1)) (η₀ / (2 * (η₀ + 1))) ≤ 261584 / 1000000)
  have htay := exp_le_taylor_five (x := 261584 / 1000000) (by norm_num) (by norm_num)
  norm_num at htay; linarith

/-- Baseline `d = 2` exponential drift bound `bfgsWInv 2 η₀ ≤ 1.30` for `1 ≤ η₀`. -/
theorem bfgsWInv_two_le {η₀ : ℝ} (hη₀ : 1 ≤ η₀) :
    bfgsWInv 2 η₀ ≤ 1.30 :=
  (bfgsWInv_two_le_tight hη₀).trans (by norm_num)

/-- Baseline `d = 2` contraction gap bound `0.725 / η₀ ≤ 1 - bfgsRho 2 η₀` for `1 ≤ η₀`. -/
theorem one_sub_bfgsRho_two_ge {η₀ : ℝ} (hη₀ : 1 ≤ η₀) :
    0.725 / η₀ ≤ 1 - bfgsRho 2 η₀ := by
  have hη₀_pos : 0 < η₀ := by linarith
  have hW_pos : 0 < bfgsWInv 2 η₀ := zero_lt_one.trans_le (bfgsWInv_ge_one le_rfl hη₀)
  have hW_le := bfgsWInv_two_le_tight hη₀; rw [bfgsRho_def]
  have hr2 := one_sub_bfgsRhoStep_ge_of_le (bfgsL0_pos le_rfl hη₀).le
    (bfgsL0_two_eta_le hη₀).2 hW_pos (hW_le.trans (by norm_num)) hη₀
  have hdiv := div_le_div_of_nonneg_left
    (by norm_num : (0 : ℝ) ≤ 1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4) hW_pos hW_le
  have hnum : (0.725 : ℝ) ≤ (1 - (6931471808 / 80000000000 : ℝ) ^ 2 / 4) / bfgsWInv 2 η₀ -
      (6931471808 / 80000000000) / 2 := by norm_num at hdiv ⊢; linarith
  exact (div_le_div_of_nonneg_right hnum hη₀_pos.le).trans hr2.1

private lemma teleQuad_step_of_rho {d : ℕ} {η₀ ρ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {Lseq Rseq bseq aseq : ℕ → ℝ}
    (hL_nn : ∀ t, 0 ≤ Lseq t) (hR_nn : ∀ t, 0 ≤ Rseq t) (hb_nn : ∀ t, 0 ≤ bseq t)
    (hRL : ∀ t, Rseq t ≤ Lseq t) (hL0 : Lseq 0 ≤ bfgsL0 d η₀) (ha_lo : ∀ t, η₀ ≤ aseq t)
    (ha_hi : ∀ t, aseq t ≤ η₀ * Real.exp (2 * ∑ j ∈ Finset.range t, Rseq j))
    (hL_geo : ∀ t, Lseq t ≤ Lseq 0 * ρ ^ t)
    (hR_ub : ∀ t, Rseq t ≤ Lseq t / aseq t + √(Lseq t * bseq t))
    (hL_step1 : ∀ t, Lseq (t + 1) ≤ (1 + Rseq t / 2) *
      ((1 - 1 / aseq t) * Lseq t - (aseq t / (2 * (aseq t + 1))) * bseq t + Rseq t ^ 2 / 2))
    (hL_step2 : ∀ t, Lseq (t + 1) ≤ (1 + Lseq t / 2) * (1 - (1 - Lseq t / 2) / aseq t) * Lseq t)
    (hW_le : Real.exp (2 * bfgsTeleQuad (bfgsL0 d η₀) (bfgsL0 d η₀ / (1 - ρ))
      (η₀ / (2 * (η₀ + 1)))) ≤ 577 / 408) :
    let L0 := bfgsL0 d η₀; let c_eta := η₀ / (2 * (η₀ + 1))
    let S_R := bfgsTeleQuad L0 (L0 / (1 - ρ)) c_eta
    let rho_next := bfgsRhoStep L0 (Real.exp (2 * S_R)) η₀
    (∀ T : ℕ, ∑ j ∈ Finset.range T, Rseq j ≤ S_R) ∧
      (∀ t : ℕ, Lseq t ≤ Lseq 0 * rho_next ^ t) := by
  intro L0 c_eta S_R rho_next; have hη₀_pos : 0 < η₀ := by linarith
  have hL0_pos : 0 < L0 := bfgsL0_pos hd hη₀; have hα := bfgsL0_alpha_lt_one hd hη₀
  have hc_pos : 0 < c_eta := by dsimp [c_eta]; positivity
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; set S_L := L0 / (1 - ρ)
  have hSL_nn : 0 ≤ S_L := div_nonneg hL0_pos.le h1ρ.le
  have hLt_le : ∀ t, Lseq t ≤ L0 := fun t ↦ (hL_geo t).trans
    ((mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1.le) (hL_nn 0)).trans (by linarith))
  have hsumL_le : ∀ T : ℕ, ∑ j ∈ Finset.range T, Lseq j ≤ S_L := fun T ↦
    ((Finset.sum_le_sum fun j _ ↦ hL_geo j).trans_eq (by rw [← Finset.mul_sum])).trans
      ((mul_le_mul hL0 (sum_range_pow_le hρ0 hρ1 T) (Finset.sum_nonneg fun j _ ↦
        pow_nonneg hρ0 j) hL0_pos.le).trans_eq (by dsimp [S_L]; ring))
  have hsumR_le : ∀ T : ℕ, ∑ j ∈ Finset.range T, Rseq j ≤ S_R := fun T ↦ by
    set A := ∑ j ∈ Finset.range T, Lseq j / aseq j
    set B := ∑ j ∈ Finset.range T, bseq j; set SR_T := ∑ j ∈ Finset.range T, Rseq j
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j _ ↦
      div_nonneg (hL_nn j) (hη₀_pos.trans_le (ha_lo j)).le
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hb_nn j
    have hSR_SL : SR_T ≤ S_L := (Finset.sum_le_sum fun j _ ↦ hRL j).trans (hsumL_le T)
    have htele : Lseq T + A + c_eta * B ≤ Lseq 0 + (1 + L0 / 4) * L0 * SR_T := by
      have h1 := Finset.sum_le_sum (s := Finset.range T) fun j _ ↦
        telescoping_step_scalar (hL_nn j) (hR_nn j) (hRL j) (hLt_le j) (hb_nn j)
          hη₀ (ha_lo j) (hL_step1 j)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have hdiff : ∑ j ∈ Finset.range T, Lseq (j + 1) - ∑ j ∈ Finset.range T, Lseq j =
          Lseq T - Lseq 0 := by rw [← Finset.sum_sub_distrib, Finset.sum_range_sub]
      change (∑ j ∈ Finset.range T, Lseq (j + 1)) + A + c_eta * B ≤
        (∑ j ∈ Finset.range T, Lseq j) + (1 + L0 / 4) * L0 * SR_T at h1
      linarith
    have hAB : A + c_eta * B ≤ L0 + (1 + L0 / 4) * L0 * SR_T := by linarith [hL_nn T]
    have hSR_quad_ineq : SR_T ≤ A + √(S_L * B) := by
      refine (Finset.sum_le_sum fun j _ ↦ hR_ub j).trans ?_; rw [Finset.sum_add_distrib]
      exact add_le_add_right
        (sum_sqrt_mul_le_sqrt_sum hL_nn hb_nn hSL_nn hB_nn (hsumL_le T) le_rfl) A
    set alpha := (1 + L0 / 4) * L0; set k := √(S_L / c_eta); set b := alpha * k
    set u := √(L0 + alpha * SR_T); have hα_nn : 0 ≤ alpha := by dsimp [alpha]; positivity
    have hSR_nn : 0 ≤ SR_T := Finset.sum_nonneg fun j _ ↦ hR_nn j
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu_sq : u ^ 2 = L0 + alpha * SR_T := Real.sq_sqrt (by positivity)
    have hcB_nn : 0 ≤ c_eta * B := mul_nonneg hc_pos.le hB_nn
    have hA_le : A ≤ u ^ 2 := by linarith
    have hB_le : √(c_eta * B) ≤ u := by
      rw [← Real.sqrt_sq hu_nn]; exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_prod : √(S_L * B) = k * √(c_eta * B) := by
      dsimp [k]; rw [← Real.sqrt_mul (div_nonneg hSL_nn hc_pos.le)]
      congr 1; field_simp [hc_pos.ne']
    have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
    have hSR_u : SR_T ≤ u ^ 2 + k * u := by linarith [mul_le_mul_of_nonneg_left hB_le hk_nn]
    have hu_quad : (1 - alpha) * u ^ 2 - b * u - L0 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hSR_u hα_nn; dsimp [b]; linarith
    have hu_le_x := quad_root_le_of_nonpos hα hL0_pos.le hu_quad
    dsimp [S_R]; rw [bfgsTeleQuad_def]
    exact le_min hSR_SL (by linarith [pow_le_pow_left₀ hu_nn hu_le_x 2,
      mul_le_mul_of_nonneg_left hu_le_x hk_nn])
  set W_inv := Real.exp (2 * S_R)
  have hSR_nn : 0 ≤ S_R := bfgsTeleQuad_nonneg (c_eta := c_eta) hL0_pos.le hα hSL_nn
  have hW_ge1 : 1 ≤ W_inv := Real.one_le_exp (by positivity)
  have hL0_eta : L0 * η₀ ≤ 6931471808 / 80000000000 := by
    have hmul := mul_le_mul_of_nonneg_right (bfgsL0_le hd hη₀) hη₀_pos.le
    rw [show (Real.log 2 / (8 * η₀)) * η₀ = Real.log 2 / 8 by field_simp [hη₀_pos.ne']] at hmul
    linarith [Real.log_two_lt_d9]
  have hrho_eq := (one_sub_bfgsRhoStep_ge_of_le hL0_pos.le hL0_eta (zero_lt_one.trans_le hW_ge1)
    hW_le hη₀).2
  have hrho_pos : 0 < rho_next := bfgsRhoStep_pos hL0_pos hW_ge1 hη₀
  have hL_step_rho : ∀ t, Lseq (t + 1) ≤ rho_next * Lseq t := fun t ↦ by
    have hat_pos : 0 < aseq t := hη₀_pos.trans_le (ha_lo t)
    have hat_ub : aseq t ≤ W_inv * η₀ := (ha_hi t).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsumR_le t) zero_le_two))
      hη₀_pos.le).trans_eq (mul_comm _ _))
    have hnum_nn : 0 ≤ 1 - Lseq t ^ 2 / 4 := by
      have : Lseq t ≤ 1 := (hLt_le t).trans ((bfgsL0_le_eighth hd hη₀).trans (by norm_num))
      nlinarith [hL_nn t]
    have hnum_le : 1 - L0 ^ 2 / 4 ≤ 1 - Lseq t ^ 2 / 4 := by
      linarith [pow_le_pow_left₀ (hL_nn t) (hLt_le t) 2]
    have hdiv := div_le_div₀ hnum_nn hnum_le hat_pos hat_ub
    have halg : (1 + Lseq t / 2) * (1 - (1 - Lseq t / 2) / aseq t) =
        1 - (1 - Lseq t ^ 2 / 4) / aseq t + Lseq t / 2 := by field_simp [hat_pos.ne']; ring
    have hfac : (1 + Lseq t / 2) * (1 - (1 - Lseq t / 2) / aseq t) ≤ rho_next := by
      rw [halg]; dsimp [rho_next]; rw [hrho_eq]; linarith [hLt_le t]
    exact (hL_step2 t).trans (mul_le_mul_of_nonneg_right hfac (hL_nn t))
  refine ⟨hsumR_le, fun t ↦ ?_⟩
  induction t with
  | zero => simp
  | succ t ih => exact (hL_step_rho t).trans ((mul_le_mul_of_nonneg_left ih hrho_pos.le).trans_eq
      (by rw [pow_succ]; ring))

/-- Pathwise two-step step-sum, exponential drift, and geometric Newton decrement contraction
bounds for randomized block BFGS/DFP in dimension `d ≥ 2`. -/
theorem bfgs_pathwise_W_rho_bound {d : ℕ} {η₀ : ℝ} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀)
    {Lseq Rseq bseq aseq : ℕ → ℝ}
    (hL_nn : ∀ t, 0 ≤ Lseq t) (hR_nn : ∀ t, 0 ≤ Rseq t) (hb_nn : ∀ t, 0 ≤ bseq t)
    (hRL : ∀ t, Rseq t ≤ Lseq t) (hL0 : Lseq 0 ≤ bfgsL0 d η₀)
    (ha_lo : ∀ t, η₀ ≤ aseq t)
    (ha_hi : ∀ t, aseq t ≤ η₀ * Real.exp (2 * ∑ j ∈ Finset.range t, Rseq j))
    (hL_geo : ∀ t, Lseq t ≤ Lseq 0 * (1 - 1 / (2 * η₀)) ^ t)
    (hR_ub : ∀ t, Rseq t ≤ Lseq t / aseq t + √(Lseq t * bseq t))
    (hL_step1 : ∀ t, Lseq (t + 1) ≤ (1 + Rseq t / 2) *
      ((1 - 1 / aseq t) * Lseq t - (aseq t / (2 * (aseq t + 1))) * bseq t + Rseq t ^ 2 / 2))
    (hL_step2 : ∀ t, Lseq (t + 1) ≤ (1 + Lseq t / 2) * (1 - (1 - Lseq t / 2) / aseq t) * Lseq t) :
    ∀ T t : ℕ, ∑ j ∈ Finset.range T, Rseq j ≤ bfgsSR2Step d η₀ ∧
      Real.exp (2 * ∑ j ∈ Finset.range T, Rseq j) ≤ bfgsWInv d η₀ ∧
      Lseq t ≤ Lseq 0 * bfgsRho d η₀ ^ t := by
  have hη₀_pos : 0 < η₀ := by linarith
  have hL0_pos := bfgsL0_pos hd hη₀; have hα := bfgsL0_alpha_lt_one hd hη₀
  set rho0 := 1 - 1 / (2 * η₀)
  have hrho0_nn : 0 ≤ rho0 := by
    have : 1 / (2 * η₀) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    dsimp [rho0]; linarith
  have hrho0_lt : rho0 < 1 := by
    have : 0 < 1 / (2 * η₀) := by positivity
    dsimp [rho0]; linarith
  have hW0_le := exp_two_bfgsTeleQuad_rho0_le hd hη₀
  have hstep1 := teleQuad_step_of_rho hd hη₀ hrho0_nn hrho0_lt hL_nn hR_nn hb_nn hRL hL0
    ha_lo ha_hi hL_geo hR_ub hL_step1 hL_step2 hW0_le
  set S_R0 := bfgsTeleQuad (bfgsL0 d η₀) (bfgsL0 d η₀ / (1 - rho0)) (η₀ / (2 * (η₀ + 1)))
  set rho1 := bfgsRhoStep (bfgsL0 d η₀) (Real.exp (2 * S_R0)) η₀
  have hSR0_nn := bfgsTeleQuad_nonneg (c_eta := η₀ / (2 * (η₀ + 1))) hL0_pos.le hα
    (div_nonneg hL0_pos.le (sub_pos.mpr hrho0_lt).le)
  have hrho1_pos := bfgsRhoStep_pos hL0_pos (Real.one_le_exp (mul_nonneg zero_le_two hSR0_nn)) hη₀
  have hrho1_le : rho1 ≤ rho0 := by dsimp [rho1, rho0]; rw [bfgsRhoStep_def]; exact min_le_left _ _
  have hW1_le : Real.exp (2 * bfgsTeleQuad (bfgsL0 d η₀) (bfgsL0 d η₀ / (1 - rho1))
      (η₀ / (2 * (η₀ + 1)))) ≤ 577 / 408 := by
    have hSL_le := div_le_div_of_nonneg_left hL0_pos.le (sub_pos.mpr hrho0_lt)
      (sub_le_sub_left hrho1_le 1)
    have hSR_le := bfgsTeleQuad_mono (c_eta := η₀ / (2 * (η₀ + 1))) hL0_pos.le le_rfl hα hSL_le
      (by positivity)
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSR_le zero_le_two)).trans hW0_le
  have hstep2 := teleQuad_step_of_rho hd hη₀ hrho1_pos.le (bfgsRhoStep_lt_one hη₀) hL_nn hR_nn
    hb_nn hRL hL0 ha_lo ha_hi hstep1.2 hR_ub hL_step1 hL_step2 hW1_le
  intro T t
  have hSR2 : ∑ j ∈ Finset.range T, Rseq j ≤ bfgsSR2Step d η₀ := by
    rw [bfgsSR2Step_def]; exact hstep2.1 T
  refine ⟨hSR2, ?_, ?_⟩
  · rw [bfgsWInv_def]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSR2 zero_le_two)
  · rw [bfgsRho_def, bfgsWInv_def, bfgsSR2Step_def]; exact hstep2.2 t

/-! ### 3. Abstract Four-Variable Invariance -/

/-- Regime 0 closed-form bound: direct geometric domination when `ρ < q`. -/
def bfgsBound0 (d : ℕ) (q γ W_inv ρ L0 η₀ : ℝ) : Prop :=
  ρ < q ∧
    let psi0 := (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * (L0 * ρ / (q - ρ))
    (1 + ρ * L0 / 2) * W_inv * (γ * psi0 + (ρ * L0 / q) / 2) ≤ 2 * (d : ℝ) * η₀

/-- Definitional unfolding of `bfgsBound0`. -/
theorem bfgsBound0_def (d : ℕ) (q γ W_inv ρ L0 η₀ : ℝ) :
    bfgsBound0 d q γ W_inv ρ L0 η₀ ↔
      ρ < q ∧
        let psi0 := (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * (L0 * ρ / (q - ρ))
        (1 + ρ * L0 / 2) * W_inv * (γ * psi0 + (ρ * L0 / q) / 2) ≤ 2 * (d : ℝ) * η₀ := by
  rw [bfgsBound0]

/-- Regime 1 closed-form bound: bootstrap invariant via two-stage split at index `T - 1`. -/
def bfgsBound1 (d : ℕ) (q γ W_inv ρ L0 η₀ : ℝ) : Prop :=
  ∃ (Psi_t : ℝ) (T : ℕ), 0 < Psi_t ∧ 1 ≤ T ∧ (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 ≤ Psi_t ∧
    let beta_C := (1 + L0 / 2) * L0 / (2 * q)
    beta_C < 1 ∧
      let alpha_C := (1 + L0 / 2) * W_inv * γ * Psi_t / q
      let K_C := max (L0 / q) (alpha_C * L0 / (ρ * (1 - beta_C)))
      let pre := ∑ j ∈ Finset.range (T - 1), L0 * (ρ / q) ^ (j + 1)
      let tail := K_C * ρ ^ T / (1 - ρ)
      let psi_e := (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * (pre + tail)
      psi_e ≤ Psi_t ∧ (1 + ρ * L0 / 2) * W_inv * (γ * psi_e + K_C * ρ / 2) ≤ 2 * (d : ℝ) * η₀

/-- Definitional unfolding of `bfgsBound1`. -/
theorem bfgsBound1_def (d : ℕ) (q γ W_inv ρ L0 η₀ : ℝ) :
    bfgsBound1 d q γ W_inv ρ L0 η₀ ↔
      ∃ (Psi_t : ℝ) (T : ℕ), 0 < Psi_t ∧ 1 ≤ T ∧ (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 ≤ Psi_t ∧
        let beta_C := (1 + L0 / 2) * L0 / (2 * q)
        beta_C < 1 ∧
          let alpha_C := (1 + L0 / 2) * W_inv * γ * Psi_t / q
          let K_C := max (L0 / q) (alpha_C * L0 / (ρ * (1 - beta_C)))
          let pre := ∑ j ∈ Finset.range (T - 1), L0 * (ρ / q) ^ (j + 1)
          let tail := K_C * ρ ^ T / (1 - ρ)
          let psi_e := (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * (pre + tail)
          psi_e ≤ Psi_t ∧
            (1 + ρ * L0 / 2) * W_inv * (γ * psi_e + K_C * ρ / 2) ≤ 2 * (d : ℝ) * η₀ := by
  rw [bfgsBound1]

/-- Regime 2 closed-form bound: `L^2` Cauchy-Schwarz envelope via `(V_n, U_n)` when `γ < 1`. -/
def bfgsBound2 (d : ℕ) (q γ W_inv ρ L0 U_bar η₀ : ℝ) : Prop :=
  γ < 1 ∧
    let beta_C := (1 + L0 / 2) * L0 / (2 * q)
    beta_C < 1 ∧
      let beta_U := (1 + L0 / 2) * L0 / (2 * √q)
      beta_U < 1 ∧
        let V_1 := γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0)
        let V_ss := 2 * (d : ℝ) * γ * U_bar / (1 - γ)
        let V_cap := V_1 + V_ss
        let K_U := max (L0 / √q) ((1 + L0 / 2) * W_inv * V_cap * L0 / (ρ * √q * (1 - beta_U)))
        let Y := if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)
        let sV1 := if ρ < √q then
            min (V_1 * (U_bar / (1 - γ))) (V_1 * (L0 * (ρ / √q) / (1 - γ * (ρ / √q))))
          else V_1 * (U_bar / (1 - γ))
        let sVs := if ρ < √q then
            min (V_ss * (U_bar * Y + U_bar / (1 - ρ))) (V_ss * (L0 * (ρ / √q) / (1 - ρ / √q)))
          else V_ss * (U_bar * Y + U_bar / (1 - ρ))
        let pref := (1 + L0 / 2) * W_inv / √q
        let sum_phi := (ρ * L0 / q + pref * (sV1 + sVs)) / (1 - beta_C)
        let psi2 := (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * sum_phi
        let phi_max := max (ρ * L0 / q) (pref * V_cap * U_bar / (1 - beta_C))
        (1 + ρ * L0 / 2) * W_inv * (γ * psi2 + phi_max / 2) ≤ 2 * (d : ℝ) * η₀

/-- Definitional unfolding of `bfgsBound2`. -/
theorem bfgsBound2_def (d : ℕ) (q γ W_inv ρ L0 U_bar η₀ : ℝ) :
    bfgsBound2 d q γ W_inv ρ L0 U_bar η₀ ↔
      γ < 1 ∧
        let beta_C := (1 + L0 / 2) * L0 / (2 * q)
        beta_C < 1 ∧
          let beta_U := (1 + L0 / 2) * L0 / (2 * √q)
          beta_U < 1 ∧
            let V_1 := γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0)
            let V_ss := 2 * (d : ℝ) * γ * U_bar / (1 - γ)
            let V_cap := V_1 + V_ss
            let K_U := max (L0 / √q)
              ((1 + L0 / 2) * W_inv * V_cap * L0 / (ρ * √q * (1 - beta_U)))
            let Y := if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)
            let sV1 := if ρ < √q then
                min (V_1 * (U_bar / (1 - γ))) (V_1 * (L0 * (ρ / √q) / (1 - γ * (ρ / √q))))
              else V_1 * (U_bar / (1 - γ))
            let sVs := if ρ < √q then
                min (V_ss * (U_bar * Y + U_bar / (1 - ρ)))
                  (V_ss * (L0 * (ρ / √q) / (1 - ρ / √q)))
              else V_ss * (U_bar * Y + U_bar / (1 - ρ))
            let pref := (1 + L0 / 2) * W_inv / √q
            let sum_phi := (ρ * L0 / q + pref * (sV1 + sVs)) / (1 - beta_C)
            let psi2 := (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * sum_phi
            let phi_max := max (ρ * L0 / q) (pref * V_cap * U_bar / (1 - beta_C))
            (1 + ρ * L0 / 2) * W_inv * (γ * psi2 + phi_max / 2) ≤ 2 * (d : ℝ) * η₀ := by
  rw [bfgsBound2]

private lemma psi_le_of_step {d : ℕ} {psi phi : ℕ → ℝ}
    (hpsi_succ : ∀ n, psi (n + 1) ≤ psi n + 2 * (d : ℝ) * phi n) (n : ℕ) :
    psi n ≤ psi 0 + 2 * (d : ℝ) * ∑ j ∈ Finset.range n, phi j := by
  induction n with
  | zero => simp
  | succ n ih => have hs := hpsi_succ n; rw [Finset.sum_range_succ, mul_add]; linarith

private lemma pow_succ_le_self {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) :
    ρ ^ (k + 1) ≤ ρ := by
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1) hρ0).trans_eq (mul_one ρ)

private lemma rho_pow_quad_step {ρ L0 D A K x y : ℝ} {n : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hL0 : 0 ≤ L0) (hD : 0 < D) (hA : 0 ≤ A)
    (hx0 : 0 ≤ x) (hx_le : x ≤ K * ρ ^ (n + 1))
    (hbeta_lt : (1 + L0 / 2) * L0 / (2 * D) < 1)
    (hK : (1 + L0 / 2) * A / (D * ρ * (1 - (1 + L0 / 2) * L0 / (2 * D))) ≤ K)
    (hstep : y ≤ (1 + L0 * ρ ^ (n + 1) / 2) *
      (A * ρ ^ (n + 1) + (L0 * ρ ^ (n + 1) / 2) * x) / D) :
    y ≤ K * ρ ^ (n + 2) := by
  set beta := (1 + L0 / 2) * L0 / (2 * D); have h1beta : 0 < 1 - beta := sub_pos.mpr hbeta_lt
  have hbeta_nn : 0 ≤ beta := by dsimp [beta]; positivity
  have hK_nn : 0 ≤ K := (div_nonneg (by positivity) (by positivity)).trans hK
  have hr_nn : 0 ≤ ρ ^ (n + 1) := pow_nonneg hρ0.le _
  have hr_le1 : ρ ^ (n + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have h1_le : 1 + L0 * ρ ^ (n + 1) / 2 ≤ 1 + L0 / 2 := by nlinarith
  have hinner_le : A * ρ ^ (n + 1) + (L0 * ρ ^ (n + 1) / 2) * x ≤
      A * ρ ^ (n + 1) + (L0 * ρ ^ (n + 1) / 2) * (K * ρ ^ (n + 1)) :=
    add_le_add_right (mul_le_mul_of_nonneg_left hx_le (by positivity)) _
  have h1 : y ≤ (1 + L0 / 2) * (A * ρ ^ (n + 1) +
      (L0 * ρ ^ (n + 1) / 2) * (K * ρ ^ (n + 1))) / D :=
    hstep.trans (div_le_div_of_nonneg_right
      (mul_le_mul h1_le hinner_le (by positivity) (by positivity)) hD.le)
  have hexp : (1 + L0 / 2) * (A * ρ ^ (n + 1) +
      (L0 * ρ ^ (n + 1) / 2) * (K * ρ ^ (n + 1))) / D =
      ((1 + L0 / 2) * A / D) * ρ ^ (n + 1) + beta * K * ρ ^ (n + 1) * ρ ^ (n + 1) := by
    dsimp [beta]; field_simp [hD.ne']
  have hal_le : (1 + L0 / 2) * A / D ≤ K * ρ * (1 - beta) := by
    have hdiv := div_le_div_of_nonneg_right
      ((div_le_iff₀ (mul_pos (mul_pos hD hρ0) h1beta)).mp hK) hD.le
    rw [show K * (D * ρ * (1 - beta)) / D = K * ρ * (1 - beta) by field_simp [hD.ne']] at hdiv
    linarith
  have hr2 : ρ ^ (n + 2) = ρ ^ (n + 1) * ρ := by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
  have ht1 : ((1 + L0 / 2) * A / D) * ρ ^ (n + 1) ≤ K * (1 - beta) * ρ ^ (n + 2) :=
    (mul_le_mul_of_nonneg_right hal_le hr_nn).trans_eq (by rw [hr2]; ring)
  have ht2 : beta * K * ρ ^ (n + 1) * ρ ^ (n + 1) ≤ beta * K * ρ ^ (n + 2) :=
    (mul_le_mul_of_nonneg_left (pow_succ_le_self hρ0.le hρ1.le n) (by positivity)).trans_eq
      (by rw [hr2]; ring)
  rw [hexp] at h1; linarith

/-- Invariance of the four-variable ratio bound under `bfgsBound0`. -/
theorem bfgsBound0_invariant {d : ℕ} {q γ W_inv ρ L0 η₀ : ℝ}
    (hq0 : 0 < q) (hγ0 : 0 ≤ γ) (hW : 1 ≤ W_inv) (hρ0 : 0 < ρ) (hL0 : 0 ≤ L0)
    {psi phi : ℕ → ℝ}
    (hpsi0 : psi 0 ≤ (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0)
    (hpsi_succ : ∀ n, psi (n + 1) ≤ psi n + 2 * (d : ℝ) * phi n)
    (hphi_geo : ∀ n, phi n ≤ L0 * (ρ / q) ^ (n + 1))
    (hb0 : bfgsBound0 d q γ W_inv ρ L0 η₀) :
    ∀ n : ℕ, (1 + ρ * L0 / 2) * W_inv * (γ * psi n + phi n / 2) ≤ 2 * (d : ℝ) * η₀ := by
  rw [bfgsBound0_def] at hb0; rcases hb0 with ⟨hρq, hmain⟩
  have hr_nn : 0 ≤ ρ / q := div_nonneg hρ0.le hq0.le
  have hr_lt : ρ / q < 1 := (div_lt_one hq0).mpr hρq
  have hphi_le : ∀ n, phi n ≤ ρ * L0 / q := fun n ↦ (hphi_geo n).trans
    ((mul_le_mul_of_nonneg_left (pow_succ_le_self hr_nn hr_lt.le n) hL0).trans_eq (by ring))
  have hpsi_le : ∀ n, psi n ≤
      (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * (L0 * ρ / (q - ρ)) := fun n ↦ by
    have hsum : ∑ j ∈ Finset.range n, phi j ≤ L0 * ρ / (q - ρ) :=
      ((Finset.sum_le_sum fun j _ ↦ hphi_geo j).trans
        (sum_range_mul_pow_succ_le hL0 hr_nn hr_lt n)).trans_eq
        (by field_simp [hq0.ne', (sub_ne_zero.mpr hρq.ne')])
    linarith [psi_le_of_step hpsi_succ n,
      mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))]
  intro n
  have hinner : γ * psi n + phi n / 2 ≤
      γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * (L0 * ρ / (q - ρ))) +
        (ρ * L0 / q) / 2 := by
    linarith [mul_le_mul_of_nonneg_left (hpsi_le n) hγ0, hphi_le n]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans hmain

private lemma bound1_sum_split {q ρ L0 K_C : ℝ} {T : ℕ} {phi : ℕ → ℝ}
    (hq0 : 0 < q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hL0 : 0 ≤ L0) (hKC_nn : 0 ≤ K_C) (hT1 : 1 ≤ T)
    (hphi_geo : ∀ n, phi n ≤ L0 * (ρ / q) ^ (n + 1)) (M : ℕ)
    (hM : ∀ j < M, phi j ≤ K_C * ρ ^ (j + 1)) :
    ∑ j ∈ Finset.range M, phi j ≤
      (∑ j ∈ Finset.range (T - 1), L0 * (ρ / q) ^ (j + 1)) + K_C * ρ ^ T / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rcases le_or_gt M (T - 1) with hle | hgt
  · exact ((Finset.sum_le_sum fun j _ ↦ hphi_geo j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun j _ _ ↦
        mul_nonneg hL0 (pow_nonneg (div_nonneg hρ0.le hq0.le) _))).trans
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hKC_nn (pow_nonneg hρ0.le T)) h1ρ.le))
  · rw [show M = (T - 1) + (M - (T - 1)) by omega, Finset.sum_range_add]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ hphi_geo j) ?_
    have hsum : ∑ i ∈ Finset.range (M - (T - 1)), phi ((T - 1) + i) ≤
        (K_C * ρ ^ T) * ∑ i ∈ Finset.range (M - (T - 1)), ρ ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ (hM _ (by rw [Finset.mem_range] at hi; omega)).trans_eq
        (by rw [show (T - 1) + i + 1 = T + i by omega, pow_add]; ring)
    exact hsum.trans ((mul_le_mul_of_nonneg_left (sum_range_pow_le hρ0.le hρ1 _)
      (mul_nonneg hKC_nn (pow_nonneg hρ0.le T))).trans_eq (by ring))

/-- Invariance of the four-variable ratio bound under `bfgsBound1`. -/
theorem bfgsBound1_invariant {d : ℕ} {q γ W_inv ρ L0 η₀ : ℝ}
    (hq0 : 0 < q) (hγ0 : 0 ≤ γ) (hW : 1 ≤ W_inv) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hL0 : 0 ≤ L0)
    {psi phi : ℕ → ℝ} (hphi_nn : ∀ n, 0 ≤ phi n)
    (hpsi0 : psi 0 ≤ (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) (hphi0 : phi 0 ≤ ρ * L0 / q)
    (hpsi_succ : ∀ n, psi (n + 1) ≤ psi n + 2 * (d : ℝ) * phi n)
    (hphi_succ1 : ∀ n, phi (n + 1) ≤ (1 + L0 * ρ ^ (n + 1) / 2) *
      (W_inv * γ * L0 * ρ ^ (n + 1) * psi n + (L0 * ρ ^ (n + 1) / 2) * phi n) / q)
    (hphi_geo : ∀ n, phi n ≤ L0 * (ρ / q) ^ (n + 1))
    (hb1 : bfgsBound1 d q γ W_inv ρ L0 η₀) :
    ∀ n : ℕ, (1 + ρ * L0 / 2) * W_inv * (γ * psi n + phi n / 2) ≤ 2 * (d : ℝ) * η₀ := by
  rw [bfgsBound1_def] at hb1; dsimp only at hb1
  rcases hb1 with ⟨Psi_t, T, hPsi_pos, hT1, hinit_Psi, hbeta, hpsi_e_le, hmain⟩
  generalize hKC_def : max (L0 / q) (((1 + L0 / 2) * W_inv * γ * Psi_t / q) * L0 /
    (ρ * (1 - (1 + L0 / 2) * L0 / (2 * q)))) = K_C at hpsi_e_le hmain
  generalize hpre_def : ∑ j ∈ Finset.range (T - 1), L0 * (ρ / q) ^ (j + 1) = pre at hpsi_e_le hmain
  generalize htail_def : K_C * ρ ^ T / (1 - ρ) = tail at hpsi_e_le hmain
  generalize hpsie_def :
    (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * (pre + tail) = psi_e at hpsi_e_le hmain
  have hW_nn : 0 ≤ W_inv := zero_le_one.trans hW
  have hKC_ge_L0q : L0 / q ≤ K_C := by rw [← hKC_def]; exact le_max_left _ _
  have hKC_ge_al : (1 + L0 / 2) * (W_inv * γ * L0 * Psi_t) /
      (q * ρ * (1 - (1 + L0 / 2) * L0 / (2 * q))) ≤ K_C := by
    rw [show (1 + L0 / 2) * (W_inv * γ * L0 * Psi_t) /
        (q * ρ * (1 - (1 + L0 / 2) * L0 / (2 * q))) =
        ((1 + L0 / 2) * W_inv * γ * Psi_t / q) * L0 /
        (ρ * (1 - (1 + L0 / 2) * L0 / (2 * q))) by
      field_simp [hq0.ne', hρ0.ne', (sub_ne_zero.mpr hbeta.ne')], ← hKC_def]
    exact le_max_right _ _
  have hKC_nn : 0 ≤ K_C := (div_nonneg hL0 hq0.le).trans hKC_ge_L0q
  have hind : ∀ n : ℕ, (∀ m ≤ n, phi m ≤ K_C * ρ ^ (m + 1)) ∧ psi n ≤ Psi_t := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨fun m hm ↦ ?_, hpsi0.trans hinit_Psi⟩
      have hm0 : m = 0 := Nat.le_zero.mp hm; subst hm0
      exact (hphi0.trans_eq (show ρ * L0 / q = (L0 / q) * ρ by ring)).trans
        (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hKC_ge_L0q hρ0.le)
    | succ n ih =>
      rcases ih with ⟨hphi_ih, hpsi_ih⟩
      have hstep : phi (n + 1) ≤ (1 + L0 * ρ ^ (n + 1) / 2) *
          ((W_inv * γ * L0 * Psi_t) * ρ ^ (n + 1) + (L0 * ρ ^ (n + 1) / 2) * phi n) / q := by
        refine (hphi_succ1 n).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq0.le)
        have ht1 := mul_le_mul_of_nonneg_left hpsi_ih
          (by positivity : 0 ≤ W_inv * γ * L0 * ρ ^ (n + 1))
        linarith [show W_inv * γ * L0 * ρ ^ (n + 1) * Psi_t =
          (W_inv * γ * L0 * Psi_t) * ρ ^ (n + 1) by ring]
      have hphi_succ_le := rho_pow_quad_step hρ0 hρ1 hL0 hq0 (by positivity) (hphi_nn n)
        (hphi_ih n le_rfl) hbeta hKC_ge_al hstep
      have hsum_le : ∑ j ∈ Finset.range (n + 1), phi j ≤ pre + tail := by
        rw [← hpre_def, ← htail_def]
        exact bound1_sum_split hq0 hρ0 hρ1 hL0 hKC_nn hT1 hphi_geo (n + 1)
          fun j hj ↦ hphi_ih j (Nat.lt_succ_iff.mp hj)
      refine ⟨fun m hm ↦ (Nat.le_succ_iff.mp hm).elim (hphi_ih m) (fun h ↦ h ▸ hphi_succ_le), ?_⟩
      refine le_trans ?_ hpsi_e_le; rw [← hpsie_def]
      linarith [psi_le_of_step hpsi_succ (n + 1),
        mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))]
  intro n
  have hsum_le : ∑ j ∈ Finset.range n, phi j ≤ pre + tail := by
    rw [← hpre_def, ← htail_def]
    exact bound1_sum_split hq0 hρ0 hρ1 hL0 hKC_nn hT1 hphi_geo n fun j hj ↦ (hind n).1 j hj.le
  have hpsi_n_le : psi n ≤ psi_e := by
    rw [← hpsie_def]; linarith [psi_le_of_step hpsi_succ n,
      mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))]
  have hphi_n_le : phi n ≤ K_C * ρ := ((hind n).1 n le_rfl).trans
    (mul_le_mul_of_nonneg_left (pow_succ_le_self hρ0.le hρ1.le n) hKC_nn)
  have hinner : γ * psi n + phi n / 2 ≤ γ * psi_e + K_C * ρ / 2 := by
    linarith [mul_le_mul_of_nonneg_left hpsi_n_le hγ0]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans hmain

private lemma bound2_VU_ind {d : ℕ} {q γ W_inv ρ L0 U_bar V_1 V_ss V_cap K_U : ℝ}
    {V U : ℕ → ℝ} (hq0 : 0 < q) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hW : 1 ≤ W_inv)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hL0 : 0 ≤ L0)
    (hV_nn : ∀ n, 0 ≤ V n) (hU_nn : ∀ n, 0 ≤ U n)
    (hV0 : V 0 ≤ V_1) (hU0 : U 0 ≤ ρ * L0 / √q)
    (hV_succ : ∀ n, V (n + 1) ≤ γ * (V n + 2 * (d : ℝ) * U n))
    (hU_succ : ∀ n, U (n + 1) ≤ (1 + L0 * ρ ^ (n + 1) / 2) *
      (W_inv * L0 * ρ ^ (n + 1) * V n + (L0 * ρ ^ (n + 1) / 2) * U n) / √q)
    (hU_bar_le : ∀ n, U n ≤ U_bar) (hbetaU_lt : (1 + L0 / 2) * L0 / (2 * √q) < 1)
    (hVss_def : V_ss = 2 * (d : ℝ) * γ * U_bar / (1 - γ)) (hVss_nn : 0 ≤ V_ss)
    (hVcap_def : V_cap = V_1 + V_ss) (hKU_ge_L0 : L0 / √q ≤ K_U)
    (hKU_ge_al : (1 + L0 / 2) * W_inv * V_cap * L0 /
      (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q))) ≤ K_U) :
    ∀ n : ℕ, V n ≤ V_1 * γ ^ n + V_ss ∧ V n ≤ V_cap ∧ U n ≤ K_U * ρ ^ (n + 1) := by
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq0; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hV1_nn : 0 ≤ V_1 := (hV_nn 0).trans hV0
  have hVcap_nn : 0 ≤ V_cap := by rw [hVcap_def]; exact add_nonneg hV1_nn hVss_nn
  have hKU_ge_al' : (1 + L0 / 2) * (W_inv * L0 * V_cap) /
      (√q * ρ * (1 - (1 + L0 / 2) * L0 / (2 * √q))) ≤ K_U := by
    rwa [show (1 + L0 / 2) * (W_inv * L0 * V_cap) /
      (√q * ρ * (1 - (1 + L0 / 2) * L0 / (2 * √q))) =
      (1 + L0 / 2) * W_inv * V_cap * L0 / (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q))) by ring]
  intro n; induction n with
  | zero =>
    refine ⟨by rw [pow_zero, mul_one]; linarith, by rw [hVcap_def]; linarith, ?_⟩
    exact (hU0.trans_eq (show ρ * L0 / √q = (L0 / √q) * ρ by ring)).trans
      (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hKU_ge_L0 hρ0.le)
  | succ n ih =>
    rcases ih with ⟨hV_geo, hV_cap, hU_n⟩
    have hV_next_geo : V (n + 1) ≤ V_1 * γ ^ (n + 1) + V_ss := by
      have hvss : γ * V_ss + 2 * (d : ℝ) * γ * U_bar = V_ss := by
        rw [hVss_def]; field_simp [h1γ.ne']; ring
      have hsum_v : γ * (V_1 * γ ^ n + V_ss + 2 * (d : ℝ) * U_bar) = V_1 * γ ^ (n + 1) + V_ss := by
        rw [show γ * (V_1 * γ ^ n + V_ss + 2 * (d : ℝ) * U_bar) =
          V_1 * (γ ^ n * γ) + (γ * V_ss + 2 * (d : ℝ) * γ * U_bar) by ring, ← pow_succ, hvss]
      have hU_mul := mul_le_mul_of_nonneg_left (hU_bar_le n) (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
      exact (hV_succ n).trans ((mul_le_mul_of_nonneg_left (by linarith) hγ0).trans_eq hsum_v)
    have hV_next_cap : V (n + 1) ≤ V_cap := by
      rw [hVcap_def]
      exact hV_next_geo.trans (by
        simpa [add_comm] using add_le_add_left
          (mul_le_of_le_one_right hV1_nn (pow_le_one₀ hγ0 hγ1.le)) V_ss)
    have hstep : U (n + 1) ≤ (1 + L0 * ρ ^ (n + 1) / 2) *
        ((W_inv * L0 * V_cap) * ρ ^ (n + 1) + (L0 * ρ ^ (n + 1) / 2) * U n) / √q := by
      refine (hU_succ n).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsq_pos.le)
      have ht1 := mul_le_mul_of_nonneg_left hV_cap (by positivity : 0 ≤ W_inv * L0 * ρ ^ (n + 1))
      linarith [show W_inv * L0 * ρ ^ (n + 1) * V_cap = (W_inv * L0 * V_cap) * ρ ^ (n + 1) by ring]
    exact ⟨hV_next_geo, hV_next_cap, rho_pow_quad_step hρ0 hρ1 hL0 hsq_pos (by positivity)
      (hU_nn n) hU_n hbetaU_lt hKU_ge_al' hstep⟩

private lemma bound2_sum_U_le {ρ U_bar K_U : ℝ} {U : ℕ → ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hU_bar : 0 ≤ U_bar) (hU_nn : ∀ n, 0 ≤ U n)
    (hU_bar_le : ∀ n, U n ≤ U_bar) (hU_K : ∀ n, U n ≤ K_U * ρ ^ (n + 1)) (n : ℕ) :
    ∑ j ∈ Finset.range n, U j ≤
      U_bar * (if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)) +
        U_bar / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  by_cases hKU : K_U ≤ U_bar
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hKU h, mul_zero, zero_add]
    have hsum : ∑ j ∈ Finset.range n, U j ≤ U_bar * ∑ j ∈ Finset.range n, ρ ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ (hU_K j).trans ((mul_le_mul_of_nonneg_right hKU
        (pow_nonneg hρ0.le _)).trans (mul_le_mul_of_nonneg_left
          (by rw [pow_succ']; simpa using mul_le_mul_of_nonneg_right hρ1.le (pow_nonneg hρ0.le j))
          hU_bar))
    exact hsum.trans ((mul_le_mul_of_nonneg_left (sum_range_pow_le hρ0.le hρ1 n) hU_bar).trans_eq
      (by ring))
  · have hKU_gt : U_bar < K_U := lt_of_not_ge hKU
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hKU]
    rcases hU_bar.eq_or_lt with hU0_eq | hU_pos
    · have hU_zero : ∀ j, U j = 0 := fun j ↦
        le_antisymm ((hU_bar_le j).trans_eq hU0_eq.symm) (hU_nn j)
      simp [hU_zero, ← hU0_eq]
    · have hlog_pos : 0 < Real.log (K_U / U_bar) := Real.log_pos ((one_lt_div hU_pos).mpr hKU_gt)
      have hneg_log_ρ : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
      set x := Real.log (K_U / U_bar) / (-Real.log ρ)
      have hx_pos : 0 < x := div_pos hlog_pos hneg_log_ρ
      have hx_le_Y : x ≤ Real.log (K_U / U_bar) / (1 - ρ) :=
        div_le_div_of_nonneg_left hlog_pos.le h1ρ (neg_log_ge_one_sub hρ0)
      set m := ⌈x⌉₊; set k := m - 1
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
      have hk_le_x : (k : ℝ) ≤ x := by
        have hceil_lt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
        have hcast : (k : ℝ) = (m : ℝ) - 1 := by dsimp [k]; rw [Nat.cast_sub hm1]; norm_num
        linarith
      have hk_mul_le : (k : ℝ) * U_bar ≤ U_bar * (Real.log (K_U / U_bar) / (1 - ρ)) :=
        ((mul_le_mul_of_nonneg_right hk_le_x hU_bar).trans
          (mul_le_mul_of_nonneg_right hx_le_Y hU_bar)).trans_eq (mul_comm _ _)
      have hKU_ρm : K_U * ρ ^ m ≤ U_bar := by
        have hlog_le : Real.log (K_U / U_bar) ≤ Real.log ((ρ ^ m)⁻¹) := by
          rw [Real.log_inv, Real.log_pow]
          have := (div_le_iff₀ hneg_log_ρ).mp (Nat.le_ceil x); linarith
        have hdiv_le : K_U / U_bar ≤ (ρ ^ m)⁻¹ := (Real.log_le_log_iff
          (div_pos (hU_pos.trans hKU_gt) hU_pos) (inv_pos.mpr (pow_pos hρ0 m))).mp hlog_le
        exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hU_pos).mp hdiv_le)
          (pow_nonneg hρ0.le m)).trans_eq (by field_simp [(pow_pos hρ0 m).ne'])
      have hpre_fn : ∀ r ≤ k, ∑ j ∈ Finset.range r, U j ≤
          U_bar * (Real.log (K_U / U_bar) / (1 - ρ)) := fun r hrk ↦ by
        have hsum_r : ∑ _j ∈ Finset.range r, U_bar = (r : ℝ) * U_bar := by simp
        exact ((Finset.sum_le_sum fun j _ ↦ hU_bar_le j).trans_eq hsum_r).trans
          ((mul_le_mul_of_nonneg_right (by exact_mod_cast hrk) hU_bar).trans hk_mul_le)
      rcases le_or_gt n k with hnk | hnk
      · exact (hpre_fn n hnk).trans (le_add_of_nonneg_right (div_nonneg hU_bar h1ρ.le))
      · rw [show n = k + (n - k) by omega, Finset.sum_range_add]
        refine add_le_add (hpre_fn k le_rfl) ?_
        have hsum : ∑ i ∈ Finset.range (n - k), U (k + i) ≤
            U_bar * ∑ i ∈ Finset.range (n - k), ρ ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ ((hU_K (k + i)).trans_eq
            (by rw [show k + i + 1 = m + i by omega, pow_add]; ring)).trans
            (mul_le_mul_of_nonneg_right hKU_ρm (pow_nonneg hρ0.le i))
        exact hsum.trans ((mul_le_mul_of_nonneg_left (sum_range_pow_le hρ0.le hρ1 _)
          hU_bar).trans_eq (by ring))

private lemma bound2_sum_V1U_le {q γ ρ L0 U_bar V_1 : ℝ} {U : ℕ → ℝ}
    (hq0 : 0 < q) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ)
    (hL0 : 0 ≤ L0) (hU_bar : 0 ≤ U_bar) (hV1_nn : 0 ≤ V_1)
    (hU_bar_le : ∀ n, U n ≤ U_bar) (hU_geo : ∀ n, U n ≤ L0 * (ρ / √q) ^ (n + 1)) (n : ℕ) :
    ∑ j ∈ Finset.range n, V_1 * γ ^ j * U j ≤
      if ρ < √q then
        min (V_1 * (U_bar / (1 - γ))) (V_1 * (L0 * (ρ / √q) / (1 - γ * (ρ / √q))))
      else V_1 * (U_bar / (1 - γ)) := by
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq0
  have h1_base : ∑ j ∈ Finset.range n, V_1 * γ ^ j * U j ≤ V_1 * (U_bar / (1 - γ)) := by
    have hsum : ∑ j ∈ Finset.range n, V_1 * γ ^ j * U j ≤
        (V_1 * U_bar) * ∑ j ∈ Finset.range n, γ ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        (mul_le_mul_of_nonneg_left (hU_bar_le j) (by positivity)).trans_eq (by ring)
    exact hsum.trans ((mul_le_mul_of_nonneg_left (sum_range_pow_le hγ0 hγ1 n)
      (mul_nonneg hV1_nn hU_bar)).trans_eq (by ring))
  by_cases hρ_sq : ρ < √q
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hρ_sq h]; refine le_min h1_base ?_
    have hr_nn : 0 ≤ ρ / √q := div_nonneg hρ0.le hsq_pos.le
    have hγr_lt : γ * (ρ / √q) < 1 := (mul_le_mul_of_nonneg_right hγ1.le hr_nn).trans_lt
      (by linarith [(div_lt_one hsq_pos).mpr hρ_sq])
    have hsum : ∑ j ∈ Finset.range n, V_1 * γ ^ j * U j ≤
        (V_1 * L0 * (ρ / √q)) * ∑ j ∈ Finset.range n, (γ * (ρ / √q)) ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_left (hU_geo j)
        (by positivity)).trans_eq (by rw [pow_succ', mul_pow]; ring)
    exact hsum.trans ((mul_le_mul_of_nonneg_left (sum_range_pow_le (mul_nonneg hγ0 hr_nn) hγr_lt n)
      (by positivity)).trans_eq (by ring))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ_sq]; exact h1_base

private lemma bound2_sum_VssU_le {q ρ L0 U_bar V_ss K_U : ℝ} {U : ℕ → ℝ}
    (hq0 : 0 < q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hL0 : 0 ≤ L0) (hU_bar : 0 ≤ U_bar) (hVss_nn : 0 ≤ V_ss)
    (hU_nn : ∀ n, 0 ≤ U n) (hU_bar_le : ∀ n, U n ≤ U_bar)
    (hU_geo : ∀ n, U n ≤ L0 * (ρ / √q) ^ (n + 1)) (hU_K : ∀ n, U n ≤ K_U * ρ ^ (n + 1))
    (n : ℕ) :
    ∑ j ∈ Finset.range n, V_ss * U j ≤
      if ρ < √q then
        min (V_ss * (U_bar * (if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)) +
          U_bar / (1 - ρ))) (V_ss * (L0 * (ρ / √q) / (1 - ρ / √q)))
      else V_ss * (U_bar * (if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)) +
        U_bar / (1 - ρ)) := by
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq0
  have h2_base : ∑ j ∈ Finset.range n, V_ss * U j ≤
      V_ss * (U_bar * (if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)) +
        U_bar / (1 - ρ)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (bound2_sum_U_le hρ0 hρ1 hU_bar hU_nn hU_bar_le hU_K n) hVss_nn
  by_cases hρ_sq : ρ < √q
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hρ_sq h]; refine le_min h2_base ?_; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ hU_geo j).trans
      (sum_range_mul_pow_succ_le hL0 (div_nonneg hρ0.le hsq_pos.le)
        ((div_lt_one hsq_pos).mpr hρ_sq) n)) hVss_nn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ_sq]; exact h2_base

/-- Invariance of the four-variable ratio bound under `bfgsBound2`. -/
theorem bfgsBound2_invariant {d : ℕ} {q γ W_inv ρ L0 U_bar η₀ : ℝ}
    (hd : 0 < d) (hq0 : 0 < q) (hγ0 : 0 ≤ γ)
    (hW : 1 ≤ W_inv) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hL0 : 0 ≤ L0)
    (hU_bar : 0 ≤ U_bar) (hη₀ : 1 ≤ η₀)
    {psi phi V U : ℕ → ℝ}
    (hphi_nn : ∀ n, 0 ≤ phi n) (hV_nn : ∀ n, 0 ≤ V n) (hU_nn : ∀ n, 0 ≤ U n)
    (hpsi0 : psi 0 ≤ (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) (hphi0 : phi 0 ≤ ρ * L0 / q)
    (hV0 : V 0 ≤ γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0)) (hU0 : U 0 ≤ ρ * L0 / √q)
    (hpsi_succ : ∀ n, psi (n + 1) ≤ psi n + 2 * (d : ℝ) * phi n)
    (hV_succ : ∀ n, V (n + 1) ≤ γ * (V n + 2 * (d : ℝ) * U n))
    (hphi_succ2 : ∀ n, phi (n + 1) ≤ (1 + L0 * ρ ^ (n + 1) / 2) *
      (W_inv * V n * U n / √q + (L0 * ρ ^ (n + 1) / 2) * phi n / q))
    (hU_succ : ∀ n, U (n + 1) ≤ (1 + L0 * ρ ^ (n + 1) / 2) *
      (W_inv * L0 * ρ ^ (n + 1) * V n + (L0 * ρ ^ (n + 1) / 2) * U n) / √q)
    (hU_bar_le : ∀ n, U n ≤ U_bar) (hU_geo : ∀ n, U n ≤ L0 * (ρ / √q) ^ (n + 1))
    (hb2 : bfgsBound2 d q γ W_inv ρ L0 U_bar η₀) :
    ∀ n : ℕ, (1 + ρ * L0 / 2) * W_inv * (γ * psi n + phi n / 2) ≤ 2 * (d : ℝ) * η₀ := by
  rw [bfgsBound2_def] at hb2; dsimp only at hb2
  rcases hb2 with ⟨hγ1, hbetaC, hbetaU, hmain⟩
  generalize hbetaC_def : (1 + L0 / 2) * L0 / (2 * q) = beta_C at hbetaC hmain
  generalize hV1_def : γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) = V_1 at hmain
  generalize hVss_def : 2 * (d : ℝ) * γ * U_bar / (1 - γ) = V_ss at hmain
  generalize hVcap_def : V_1 + V_ss = V_cap at hmain
  generalize hKU_def : max (L0 / √q) ((1 + L0 / 2) * W_inv * V_cap * L0 /
    (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q)))) = K_U at hmain
  generalize hY_def : (if K_U ≤ U_bar then 0 else Real.log (K_U / U_bar) / (1 - ρ)) = Y at hmain
  generalize hsV1_def : (if ρ < √q then
    min (V_1 * (U_bar / (1 - γ))) (V_1 * (L0 * (ρ / √q) / (1 - γ * (ρ / √q))))
    else V_1 * (U_bar / (1 - γ))) = sV1 at hmain
  generalize hsVs_def : (if ρ < √q then
    min (V_ss * (U_bar * Y + U_bar / (1 - ρ))) (V_ss * (L0 * (ρ / √q) / (1 - ρ / √q)))
    else V_ss * (U_bar * Y + U_bar / (1 - ρ))) = sVs at hmain
  generalize hpref_def : (1 + L0 / 2) * W_inv / √q = pref at hmain
  generalize hsumphi_def : (ρ * L0 / q + pref * (sV1 + sVs)) / (1 - beta_C) = sum_phi at hmain
  generalize hpsi2_def :
    (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 + 2 * (d : ℝ) * sum_phi = psi2 at hmain
  generalize hphimax_def : max (ρ * L0 / q) (pref * V_cap * U_bar / (1 - beta_C)) = phi_max at hmain
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1; have h1betaC : 0 < 1 - beta_C := sub_pos.mpr hbetaC
  have hV_ss_nn : 0 ≤ V_ss := by rw [← hVss_def]; positivity
  have hV1_nn : 0 ≤ V_1 := by
    rw [← hV1_def]
    exact mul_nonneg hγ0 (add_nonneg (mul_nonneg hd_pos.le (sub_nonneg.mpr hη₀)) (by positivity))
  have hVcap_nn : 0 ≤ V_cap := by rw [← hVcap_def]; exact add_nonneg hV1_nn hV_ss_nn
  have hKU_ge_L0 : L0 / √q ≤ K_U := by rw [← hKU_def]; exact le_max_left _ _
  have hKU_ge_al : (1 + L0 / 2) * W_inv * V_cap * L0 /
      (ρ * √q * (1 - (1 + L0 / 2) * L0 / (2 * √q))) ≤ K_U := by
    rw [← hKU_def]; exact le_max_right _ _
  have hVU_ind := bound2_VU_ind hq0 hγ0 hγ1 hW hρ0 hρ1 hL0 hV_nn hU_nn
    (hV1_def ▸ hV0) hU0 hV_succ hU_succ hU_bar_le hbetaU hVss_def.symm
    hV_ss_nn hVcap_def.symm hKU_ge_L0 hKU_ge_al
  have hsum_V1U : ∀ n : ℕ, ∑ j ∈ Finset.range n, V_1 * γ ^ j * U j ≤ sV1 := fun n ↦ by
    have h := bound2_sum_V1U_le hq0 hγ0 hγ1 hρ0 hL0 hU_bar hV1_nn hU_bar_le hU_geo n
    rwa [hsV1_def] at h
  have hsum_VssU : ∀ n : ℕ, ∑ j ∈ Finset.range n, V_ss * U j ≤ sVs := fun n ↦ by
    have h := bound2_sum_VssU_le hq0 hρ0 hρ1 hL0 hU_bar hV_ss_nn hU_nn hU_bar_le hU_geo
      (fun k ↦ (hVU_ind k).2.2) n
    rwa [hY_def, hsVs_def] at h
  have hsum_VU : ∀ n : ℕ, ∑ j ∈ Finset.range n, V j * U j ≤ sV1 + sVs := fun n ↦ by
    refine le_trans ?_ (add_le_add (hsum_V1U n) (hsum_VssU n)); rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦
      (mul_le_mul_of_nonneg_right (hVU_ind j).1 (hU_nn j)).trans_eq (by ring)
  have hsV1_nn : 0 ≤ sV1 := by simpa using hsum_V1U 0
  have hsVs_nn : 0 ≤ sVs := by simpa using hsum_VssU 0
  have hbetaC_nn : 0 ≤ beta_C := by rw [← hbetaC_def]; positivity
  have hpref_nn : 0 ≤ pref := by rw [← hpref_def]; positivity
  have hphi_step_le : ∀ n, phi (n + 1) ≤ pref * (V n * U n) + beta_C * phi n := fun n ↦ by
    have hρ_pow_nn : 0 ≤ ρ ^ (n + 1) := pow_nonneg hρ0.le _
    have hρ_pow_le1 : ρ ^ (n + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have h1_le : 1 + L0 * ρ ^ (n + 1) / 2 ≤ 1 + L0 / 2 := by nlinarith
    have hW_nn : 0 ≤ W_inv := zero_le_one.trans hW
    have hVn := hV_nn n; have hUn := hU_nn n; have hpn := hphi_nn n
    have hinner_le : W_inv * V n * U n / √q + (L0 * ρ ^ (n + 1) / 2) * phi n / q ≤
        W_inv * V n * U n / √q + (L0 / 2) * phi n / q :=
      add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hL0 hρ_pow_le1) zero_le_two) hpn) hq0.le) _
    have hinner_nn : 0 ≤ W_inv * V n * U n / √q + (L0 * ρ ^ (n + 1) / 2) * phi n / q := by
      positivity
    exact ((hphi_succ2 n).trans (mul_le_mul h1_le hinner_le hinner_nn (by positivity))).trans_eq
      (by rw [← hpref_def, ← hbetaC_def]; field_simp [hq0.ne', hsq_pos.ne'])
  have hphi_max_le : ∀ n : ℕ, phi n ≤ phi_max := fun n ↦ by
    induction n with
    | zero => rw [← hphimax_def]; exact hphi0.trans (le_max_left _ _)
    | succ n ih =>
      have hVU_le := mul_le_mul (hVU_ind n).2.1 (hU_bar_le n) (hU_nn n) hVcap_nn
      have h1 : pref * V_cap * U_bar / (1 - beta_C) ≤ phi_max := by
        rw [← hphimax_def]; exact le_max_right _ _
      have hterm1 : pref * (V n * U n) ≤ (1 - beta_C) * phi_max :=
        ((mul_le_mul_of_nonneg_left hVU_le hpref_nn).trans_eq (by ring)).trans
          (((div_le_iff₀ h1betaC).mp h1).trans_eq (mul_comm _ _))
      linarith [hphi_step_le n, mul_le_mul_of_nonneg_left ih hbetaC_nn]
  have hsum_phi_nn : 0 ≤ sum_phi := by
    rw [← hsumphi_def]
    exact div_nonneg (add_nonneg (by positivity) (mul_nonneg hpref_nn (add_nonneg hsV1_nn hsVs_nn)))
      h1betaC.le
  have hsum_phi_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, phi j ≤ sum_phi := fun n ↦ by
    cases n with
    | zero => simpa using hsum_phi_nn
    | succ n =>
      have hsplit : ∑ j ∈ Finset.range (n + 1), phi j =
          phi 0 + ∑ j ∈ Finset.range n, phi (j + 1) := by rw [Finset.sum_range_succ']; ring
      have hstep_sum : ∑ j ∈ Finset.range n, phi (j + 1) ≤ pref * (∑ j ∈ Finset.range n, V j * U j)
          + beta_C * (∑ j ∈ Finset.range n, phi j) :=
        (Finset.sum_le_sum fun j _ ↦ hphi_step_le j).trans_eq (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
      have hsum_mono : ∑ j ∈ Finset.range n, phi j ≤ ∑ j ∈ Finset.range (n + 1), phi j := by
        rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (hphi_nn n)
      have hvu := mul_le_mul_of_nonneg_left (hsum_VU n) hpref_nn
      have hbc := mul_le_mul_of_nonneg_left hsum_mono hbetaC_nn
      have h1 : (1 - beta_C) * ∑ j ∈ Finset.range (n + 1), phi j ≤
          ρ * L0 / q + pref * (sV1 + sVs) := by linarith only [hsplit, hstep_sum, hphi0, hvu, hbc]
      rw [← hsumphi_def]; exact (le_div_iff₀ h1betaC).mpr ((mul_comm _ _).trans_le h1)
  intro n
  have hpsi_n_le : psi n ≤ psi2 := by
    rw [← hpsi2_def]; linarith [psi_le_of_step hpsi_succ n,
      mul_le_mul_of_nonneg_left (hsum_phi_le n) (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))]
  have hinner : γ * psi n + phi n / 2 ≤ γ * psi2 + phi_max / 2 := by
    linarith [mul_le_mul_of_nonneg_left hpsi_n_le hγ0, hphi_max_le n]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans hmain

/-- Combined abstract four-variable ratio invariant: if `(psi, phi, V, U)` satisfy the coupled
recurrences and any of `bfgsBound0`, `bfgsBound1`, or `bfgsBound2` holds, then
`(1 + ρ * L0 / 2) * W_inv * (γ * psi n + phi n / 2) ≤ 2 * d * η₀` for all `n : ℕ`. -/
theorem bfgs_fourVar_ratio_le {d : ℕ} {q γ W_inv ρ L0 U_bar η₀ : ℝ}
    (hd : 0 < d) (hq0 : 0 < q) (hγ0 : 0 ≤ γ)
    (hW : 1 ≤ W_inv) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hL0 : 0 ≤ L0)
    (hU_bar : 0 ≤ U_bar) (hη₀ : 1 ≤ η₀)
    {psi phi V U : ℕ → ℝ} (hphi_nn : ∀ n, 0 ≤ phi n)
    (hV_nn : ∀ n, 0 ≤ V n) (hU_nn : ∀ n, 0 ≤ U n)
    (hpsi0 : psi 0 ≤ (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0)
    (hphi0 : phi 0 ≤ ρ * L0 / q)
    (hV0 : V 0 ≤ γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0))
    (hU0 : U 0 ≤ ρ * L0 / √q)
    (hpsi_succ : ∀ n, psi (n + 1) ≤ psi n + 2 * (d : ℝ) * phi n)
    (hV_succ : ∀ n, V (n + 1) ≤ γ * (V n + 2 * (d : ℝ) * U n))
    (hphi_succ1 : ∀ n, phi (n + 1) ≤ (1 + L0 * ρ ^ (n + 1) / 2) *
      (W_inv * γ * L0 * ρ ^ (n + 1) * psi n + (L0 * ρ ^ (n + 1) / 2) * phi n) / q)
    (hphi_succ2 : ∀ n, phi (n + 1) ≤ (1 + L0 * ρ ^ (n + 1) / 2) *
      (W_inv * V n * U n / √q + (L0 * ρ ^ (n + 1) / 2) * phi n / q))
    (hphi_geo : ∀ n, phi n ≤ L0 * (ρ / q) ^ (n + 1))
    (hU_succ : ∀ n, U (n + 1) ≤
      (1 + L0 * ρ ^ (n + 1) / 2) * (W_inv * L0 * ρ ^ (n + 1) * V n +
        (L0 * ρ ^ (n + 1) / 2) * U n) / √q)
    (hU_bar_le : ∀ n, U n ≤ U_bar)
    (hU_geo : ∀ n, U n ≤ L0 * (ρ / √q) ^ (n + 1))
    (hbound : bfgsBound0 d q γ W_inv ρ L0 η₀ ∨
      bfgsBound1 d q γ W_inv ρ L0 η₀ ∨
      bfgsBound2 d q γ W_inv ρ L0 U_bar η₀) :
    ∀ n : ℕ, (1 + ρ * L0 / 2) * W_inv * (γ * psi n + phi n / 2) ≤ 2 * (d : ℝ) * η₀ := by
  rcases hbound with h0 | h1 | h2
  · exact bfgsBound0_invariant hq0 hγ0 hW hρ0 hL0 hpsi0 hpsi_succ hphi_geo h0
  · exact bfgsBound1_invariant hq0 hγ0 hW hρ0 hρ1 hL0 hphi_nn hpsi0 hphi0 hpsi_succ
      hphi_succ1 hphi_geo h1
  · exact bfgsBound2_invariant hd hq0 hγ0 hW hρ0 hρ1 hL0 hU_bar hη₀ hphi_nn hV_nn hU_nn
      hpsi0 hphi0 hV0 hU0 hpsi_succ hV_succ hphi_succ2 hU_succ hU_bar_le hU_geo h2

end Papers.arxiv_2303_16188
