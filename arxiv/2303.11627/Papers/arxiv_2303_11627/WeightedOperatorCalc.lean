module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11627.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Example 1 and Weighted Hilbert Space Operators (Section 3.2 and 3.3)

Formalization of Example 1 and the weighted Hilbert space $\mathfrak{H}_+
\subset\subset \mathfrak{N}$, diagonal operator $\varphi(W)$, `(H1)`/`(H2)` verification, and
real-part eigenvalue formula of Section 3.3 from M. V. Kukushkin,
*Schatten-von Neumann classes with more subtle asymptotics than one of the power type*
(`arXiv:2303.11627v1`).

## Main declarations

- Example 1: `example1Seq`, `one_lt_example1Seq`, `example1Seq_pos`,
  `not_summable_example1Seq_rpow_neg`, `summable_example1Seq_rpow_neg_add`,
  `logPowDeriv_isLittleO_of_asymp`, `example1Seq_logPowDeriv_isLittleO`,
  `example1Seq_memSchattenStar_diag`.
- Section 3.3: `diagWeightSeq`, `diagWeightOp`, `isCompactOperator_diagWeightOp`,
  `isCompactEmbedding_diagWeightOp`, `finSuppSubmodule`, `dense_finSuppSubmodule`,
  `diagWeightedOp`, `satisfiesH2_diagWeightedOp`, `diagRealPartOp`, `diagRealPartOp_eigenvalue_iff`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1–1487):
- Section 3.2, Example 1 (`\label{E1}`, lines 466–476): `example1Seq` and its properties.
- Section 3.3 (lines 543–575): weighted Hilbert space, `(H1)`/`(H2)`,
  real-part eigenvalues.

## Formalization Notes

- Section 3.3 (line 565): coercivity constant is printed as $\sec\psi$; the valid constant is
  $\cos\psi$ (`satisfiesH2_diagWeightedOp`).
-/

open scoped InnerProductSpace NNReal ENNReal
open Filter Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Example 1: sequence with subtle asymptotics outside $\ell^{1/\kappa}$ -/

/-- The sequence $\lambda_n = ((n + 1)\ln(n + 1 + q)\ln\ln(n + 1 + q))^\kappa$ (zero-indexed)
from Example 1. -/
noncomputable def example1Seq (κ q : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) * Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ

/-- Unfolding lemma for `example1Seq`. -/
theorem example1Seq_def (κ q : ℝ) (n : ℕ) :
    example1Seq κ q n =
      ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) * Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ := by
  rfl

private theorem q_pos_of_exp_exp_sub_one_lt {q : ℝ} (hq : Real.exp (Real.exp 1) - 1 < q) :
    0 < q := by
  have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith [Real.one_lt_exp_iff.mpr (zero_lt_one.trans h1)]

private theorem one_lt_log_log_shift {q : ℝ} (hq : Real.exp (Real.exp 1) - 1 < q) {x : ℝ}
    (hx : 1 ≤ x) : Real.exp 1 < Real.log (x + q) ∧ 1 < Real.log (Real.log (x + q)) := by
  have hlog1 : Real.exp 1 < Real.log (x + q) := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  exact ⟨hlog1, by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hlog1⟩

/-- Every term of `example1Seq κ q` strictly exceeds `1` for $\kappa > 0$, $q > e^e - 1$. -/
theorem one_lt_example1Seq {κ q : ℝ} (hκ : 0 < κ) (hq : Real.exp (Real.exp 1) - 1 < q) (n : ℕ) :
    1 < example1Seq κ q n := by
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  obtain ⟨hlog1, hlog2⟩ := one_lt_log_log_shift hq hn1
  have h12 : 1 < (n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) :=
    one_lt_mul_of_le_of_lt hn1 ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hlog1)
  exact Real.one_lt_rpow (one_lt_mul_of_le_of_lt h12.le hlog2) hκ

/-- Every term of `example1Seq κ q` is strictly positive for $\kappa > 0$, $q > e^e - 1$. -/
theorem example1Seq_pos {κ q : ℝ} (hκ : 0 < κ) (hq : Real.exp (Real.exp 1) - 1 < q) (n : ℕ) :
    0 < example1Seq κ q n := zero_lt_one.trans (one_lt_example1Seq hκ hq n)

private theorem example1Seq_mono {κ q : ℝ} (hκ : 0 < κ) (hq : Real.exp (Real.exp 1) - 1 < q) :
    Monotone (example1Seq κ q) := by
  intro m n hmn
  have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hle : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
  obtain ⟨hm1', hm2'⟩ := one_lt_log_log_shift hq hm1
  have hq0 := q_pos_of_exp_exp_sub_one_lt hq
  have hl1 : 0 < Real.log ((m + 1 : ℝ) + q) := (Real.exp_pos 1).trans hm1'
  have hl2 : 0 < Real.log (Real.log ((m + 1 : ℝ) + q)) := zero_lt_one.trans hm2'
  have hlog1 : Real.log ((m + 1 : ℝ) + q) ≤ Real.log ((n + 1 : ℝ) + q) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log (Real.log ((m + 1 : ℝ) + q)) ≤ Real.log (Real.log ((n + 1 : ℝ) + q)) :=
    Real.log_le_log hl1 hlog1
  refine Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by linarith) hl1.le) hl2.le) ?_ hκ.le
  exact mul_le_mul (mul_le_mul hle hlog1 hl1.le (by linarith)) hlog2 hl2.le
    (mul_nonneg (by linarith) (hl1.le.trans hlog1))

/-- Divergence of $\sum_{n=0}^\infty \lambda_n^{-1/\kappa}$ for Example 1 via the antiderivative
$\ln\ln\ln(x + q)$. -/
theorem not_summable_example1Seq_rpow_neg {κ q : ℝ} (hκ : 0 < κ)
    (hq : Real.exp (Real.exp 1) - 1 < q) :
    ¬ Summable (fun n : ℕ ↦ (example1Seq κ q n) ^ (-(1 / κ))) := by
  intro hsum
  let g : ℝ → ℝ := fun x ↦ Real.log (Real.log (Real.log (x + q)))
  have hq0 := q_pos_of_exp_exp_sub_one_lt hq
  have hderiv : ∀ x : ℝ, 1 ≤ x →
      HasDerivAt g (((x + q) * Real.log (x + q) * Real.log (Real.log (x + q)))⁻¹) x := by
    intro x hx
    obtain ⟨hl1, hl2⟩ := one_lt_log_log_shift hq hx
    have hxq : 0 < x + q := by linarith
    have hl1_pos : 0 < Real.log (x + q) := (Real.exp_pos 1).trans hl1
    have hl2_pos : 0 < Real.log (Real.log (x + q)) := zero_lt_one.trans hl2
    have h1 := ((hasDerivAt_id x).add_const q).log hxq.ne'
    have h3 := (h1.log hl1_pos.ne').log hl2_pos.ne'
    refine h3.congr_deriv ?_
    simp only [id_eq, div_eq_mul_inv, mul_inv]
    ring
  have hstep : ∀ n : ℕ, g ((n : ℝ) + 2) - g ((n : ℝ) + 1) ≤
      (example1Seq κ q n) ^ (-(1 / κ)) := by
    intro n
    have ha : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g _ (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)
      (fun x hx ↦ (hderiv x (ha.trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (ha.trans hx.1.le))
    have hden : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
    rw [hden, div_one] at hmv; rw [← hmv]
    obtain ⟨hl1, hl2⟩ := one_lt_log_log_shift hq ha
    have hl1_pos : 0 < Real.log ((n + 1 : ℝ) + q) := (Real.exp_pos 1).trans hl1
    have hl2_pos : 0 < Real.log (Real.log ((n + 1 : ℝ) + q)) := zero_lt_one.trans hl2
    have hbase : 0 < (n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) *
        Real.log (Real.log ((n + 1 : ℝ) + q)) := by positivity
    rw [example1Seq, ← Real.rpow_mul hbase.le, mul_neg, mul_one_div_cancel hκ.ne',
      Real.rpow_neg_one]
    refine inv_anti₀ hbase ?_
    have hlog1 : Real.log ((n + 1 : ℝ) + q) ≤ Real.log (c + q) :=
      Real.log_le_log (by linarith) (by linarith [hc.1])
    have hlog2 : Real.log (Real.log ((n + 1 : ℝ) + q)) ≤ Real.log (Real.log (c + q)) :=
      Real.log_le_log hl1_pos hlog1
    exact mul_le_mul (mul_le_mul (by linarith [hc.1]) hlog1 hl1_pos.le (by linarith [hc.1]))
      hlog2 hl2_pos.le (mul_nonneg (by linarith [hc.1]) (hl1_pos.le.trans hlog1))
  have htele : ∀ N : ℕ, g ((N : ℝ) + 1) - g 1 ≤
      ∑ n ∈ Finset.range N, (example1Seq κ q n) ^ (-(1 / κ)) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, show (((N + 1 : ℕ) : ℝ) + 1) = (N : ℝ) + 2 by push_cast; ring]
      linarith [hstep N]
  have htend : Tendsto (fun N : ℕ ↦ g ((N : ℝ) + 1) - g 1) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
        tendsto_const_nhds)))).atTop_add tendsto_const_nhds
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend
    ((∑' n : ℕ, (example1Seq κ q n) ^ (-(1 / κ))) + 1)).exists
  have hle := (htele N).trans (hsum.sum_le_tsum (Finset.range N) fun n _ ↦
    Real.rpow_nonneg (example1Seq_pos hκ hq n).le _)
  linarith

/-- For every $\varepsilon > 0$, $\sum_{n=0}^\infty \lambda_n^{-(1/\kappa + \varepsilon)} < \infty$
for Example 1. -/
theorem summable_example1Seq_rpow_neg_add {κ q ε : ℝ} (hκ : 0 < κ)
    (hq : Real.exp (Real.exp 1) - 1 < q) (hε : 0 < ε) :
    Summable (fun n : ℕ ↦ (example1Seq κ q n) ^ (-(1 / κ + ε))) := by
  have hps : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 + κ * ε))⁻¹) := by
    rw [summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (1 + κ * ε))⁻¹) 1,
      Real.summable_nat_rpow_inv]; nlinarith
  refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (example1Seq_pos hκ hq n).le _)
    (fun n ↦ ?_) hps
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  obtain ⟨hl1, hl2⟩ := one_lt_log_log_shift hq hn1
  have hl1_gt : 1 < Real.log ((n + 1 : ℝ) + q) :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans hl1
  have hbase_ge : (n + 1 : ℝ) ≤ (n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) *
      Real.log (Real.log ((n + 1 : ℝ) + q)) :=
    (le_mul_of_one_le_right (by linarith) hl1_gt.le).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) (zero_lt_one.trans hl1_gt).le) hl2.le)
  have hrpow_le : (n + 1 : ℝ) ^ κ ≤ ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) *
      Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ :=
    Real.rpow_le_rpow (by positivity) hbase_ge hκ.le
  calc (example1Seq κ q n) ^ (-(1 / κ + ε))
      ≤ ((n + 1 : ℝ) ^ κ) ^ (-(1 / κ + ε)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hrpow_le (neg_nonpos.mpr (by positivity))
    _ = (((n + 1 : ℕ) : ℝ) ^ (1 + κ * ε))⁻¹ := by
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
        push_cast; congr 1; field_simp

/-- Any sequence satisfying two-sided asymptotic bounds of the form
`((n + 1) ln(n + 1 + q) ln ln(n + 1 + q))^κ` obeys `logPowDeriv κ (a n) = o((n + 1)^{-κ})`. -/
theorem logPowDeriv_isLittleO_of_asymp {κ q C₁ C₂ : ℝ} (hκ : 0 < κ) (hq : 0 ≤ q)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) {a : ℕ → ℝ}
    (hbd : ∀ᶠ n : ℕ in atTop,
      C₁ * ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) *
        Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ ≤ a n ∧
      a n ≤ C₂ * ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) *
        Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ) :
    (fun n : ℕ ↦ logPowDeriv κ (a n)) =o[atTop] (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-κ)) := by
  have hl1_t : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℝ) + q)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have hl2_t : Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n + 1 : ℝ) + q))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl1_t
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hrat : Tendsto (fun n : ℕ ↦ (1 + κ) * (4 * κ) ^ κ /
      (C₁ * (Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_rpow_atTop hκ).comp hl2_t).const_mul_atTop hC₁)
  filter_upwards [hbd, hl1_t.eventually_gt_atTop (Real.exp 1),
    hl1_t.eventually_ge_atTop (|Real.log C₂| / κ),
    hl2_t.eventually_gt_atTop (max 1 (C₁⁻¹ ^ (1 / κ))),
    hrat.eventually (gt_mem_nhds hε)] with n ⟨hlo, hhi⟩ hl1_e hl1_C2 hl2_gt hratio
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hl1_pos : 0 < Real.log ((n + 1 : ℝ) + q) := (Real.exp_pos 1).trans hl1_e
  have hl2_pos : 0 < Real.log (Real.log ((n + 1 : ℝ) + q)) :=
    zero_lt_one.trans ((le_max_left _ _).trans_lt hl2_gt)
  have hM_gt : C₁⁻¹ < ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) *
      Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ := by
    have h1 : C₁⁻¹ ^ (1 / κ) < Real.log (Real.log ((n + 1 : ℝ) + q)) :=
      (le_max_right _ _).trans_lt hl2_gt
    have h12 : 1 ≤ (n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos n)
        ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hl1_e).le
    calc C₁⁻¹ = (C₁⁻¹ ^ (1 / κ)) ^ κ := by
          rw [← Real.rpow_mul (inv_nonneg.mpr hC₁.le), one_div_mul_cancel hκ.ne', Real.rpow_one]
      _ < ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) *
            Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ :=
          Real.rpow_lt_rpow (by positivity) (h1.trans_le (le_mul_of_one_le_left hl2_pos.le h12)) hκ
  have ha_gt1 : 1 < a n := by
    have hmul := mul_lt_mul_of_pos_left hM_gt hC₁
    rw [mul_inv_cancel₀ hC₁.ne'] at hmul
    exact hmul.trans_le hlo
  have hlog_pos : 0 < Real.log (a n) := Real.log_pos ha_gt1
  rw [Real.norm_of_nonneg (by rw [logPowDeriv_def]; positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), logPowDeriv_def]
  have hlog_le : Real.log (a n) ≤ 4 * κ * Real.log ((n + 1 : ℝ) + q) := by
    calc Real.log (a n)
        ≤ Real.log (C₂ * ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) *
            Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ) :=
          Real.log_le_log (zero_lt_one.trans ha_gt1) hhi
      _ = Real.log C₂ + κ * (Real.log (n + 1 : ℝ) + Real.log (Real.log ((n + 1 : ℝ) + q)) +
            Real.log (Real.log (Real.log ((n + 1 : ℝ) + q)))) := by
          rw [Real.log_mul hC₂.ne' (by positivity), Real.log_rpow (by positivity),
            Real.log_mul (by positivity) hl2_pos.ne', Real.log_mul hn_pos.ne' hl1_pos.ne']
      _ ≤ 4 * κ * Real.log ((n + 1 : ℝ) + q) := by
          have h0 : Real.log (n + 1 : ℝ) ≤ Real.log ((n + 1 : ℝ) + q) :=
            Real.log_le_log hn_pos (by linarith)
          have h1 : Real.log C₂ ≤ κ * Real.log ((n + 1 : ℝ) + q) :=
            (le_abs_self _).trans ((div_le_iff₀ hκ).mp hl1_C2 |>.trans_eq (mul_comm _ _))
          have h2 : Real.log (Real.log ((n + 1 : ℝ) + q)) ≤ Real.log ((n + 1 : ℝ) + q) :=
            (Real.log_le_sub_one_of_pos hl1_pos).trans (by linarith)
          have h3 : Real.log (Real.log (Real.log ((n + 1 : ℝ) + q))) ≤
              Real.log ((n + 1 : ℝ) + q) :=
            ((Real.log_le_sub_one_of_pos hl2_pos).trans (by linarith)).trans h2
          nlinarith
  have hnum : (Real.log (a n)) ^ κ ≤ (4 * κ) ^ κ * (Real.log ((n + 1 : ℝ) + q)) ^ κ :=
    (Real.rpow_le_rpow hlog_pos.le hlog_le hκ.le).trans_eq
      (Real.mul_rpow (by positivity) hl1_pos.le)
  have hM_eq : ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) *
      Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ =
      (n + 1 : ℝ) ^ κ * (Real.log ((n + 1 : ℝ) + q)) ^ κ *
        (Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ := by
    rw [Real.mul_rpow (by positivity) hl2_pos.le, Real.mul_rpow hn_pos.le hl1_pos.le]
  calc (1 + κ) * (Real.log (a n)) ^ κ / a n
      ≤ (1 + κ) * ((4 * κ) ^ κ * (Real.log ((n + 1 : ℝ) + q)) ^ κ) /
          (C₁ * ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) *
            Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
          (by positivity) hlo
    _ = ((1 + κ) * (4 * κ) ^ κ / (C₁ * (Real.log (Real.log ((n + 1 : ℝ) + q))) ^ κ)) *
          (n + 1 : ℝ) ^ (-κ) := by
        rw [hM_eq, Real.rpow_neg hn_pos.le]
        have hne : (Real.log ((n + 1 : ℝ) + q)) ^ κ ≠ 0 := (Real.rpow_pos_of_pos hl1_pos κ).ne'
        field_simp [hne]
    _ ≤ ε * (n + 1 : ℝ) ^ (-κ) := mul_le_mul_of_nonneg_right hratio.le (by positivity)

/-- Example 1 satisfies the logarithmic-power derivative condition
$(\ln^{1+\kappa} x)'_{\lambda_n} = o((n + 1)^{-\kappa})$. -/
theorem example1Seq_logPowDeriv_isLittleO {κ q : ℝ} (hκ : 0 < κ)
    (hq : Real.exp (Real.exp 1) - 1 < q) :
    (fun n : ℕ ↦ logPowDeriv κ (example1Seq κ q n)) =o[atTop] (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-κ)) :=
  logPowDeriv_isLittleO_of_asymp hκ (q_pos_of_exp_exp_sub_one_lt hq).le zero_lt_one zero_lt_one <|
    Eventually.of_forall fun n ↦ by rw [one_mul, example1Seq_def]; exact ⟨le_rfl, le_rfl⟩

/-- Diagonal operator on $\ell^2(\mathbb{N}, \mathbb{C})$ with singular values
$\lambda_n^{-1}$ from Example 1 belongs to $\mathfrak{S}^\star_{1/\kappa}$. -/
theorem example1Seq_memSchattenStar_diag {κ q : ℝ} (hκ : 0 < κ)
    (hq : Real.exp (Real.exp 1) - 1 < q) :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      MemSchattenStar (1 / κ) T ∧
      (∀ n : ℕ, (T.singularValue n : ℝ) = (example1Seq κ q n)⁻¹) := by
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(example1Seq κ q n)⁻¹, inv_nonneg.mpr (example1Seq_pos hκ hq n).le⟩
  have hc : Antitone c := fun m n hmn ↦
    inv_anti₀ (example1Seq_pos hκ hq m) (example1Seq_mono hκ hq hmn)
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc)
  have hpow (p : ℝ) : (fun n : ℕ ↦ (c n : ℝ) ^ p) = fun n : ℕ ↦ (example1Seq κ q n) ^ (-p) :=
    funext fun n ↦ by
      change ((example1Seq κ q n)⁻¹) ^ p = _
      rw [Real.inv_rpow (example1Seq_pos hκ hq n).le, Real.rpow_neg (example1Seq_pos hκ hq n).le]
  refine ⟨T, memSchattenStar_iff.mpr ⟨by positivity, fun ε hε ↦ ?_, ?_⟩, fun n ↦ ?_⟩
  · rw [lp.memSchatten_diagonalCLM_ofAntitone_iff hc, hpow]
    exact ⟨by positivity, summable_example1Seq_rpow_neg_add hκ hq hε⟩
  · rw [lp.memSchatten_diagonalCLM_ofAntitone_iff hc, hpow]
    exact fun ⟨_, h⟩ ↦ not_summable_example1Seq_rpow_neg hκ hq h
  · change ((lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc)).singularValue n : ℝ) = _
    rw [lp.singularValue_diagonalCLM_ofAntitone hc n]; rfl

/-! ### 2. Weighted Hilbert space $\mathfrak{H}_+ \subset\subset \mathfrak{N}$ and Section 3.3 -/

private theorem tendsto_inv_sqrt_norm_zero {φv : ℕ → ℂ}
    (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop) :
    Tendsto (fun n ↦ ‖φv n‖ ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hφ_tend

/-- Bounded $\ell^\infty$ weight sequence $n \mapsto |\varphi(\lambda_n)|^{-1/2}$. -/
noncomputable def diagWeightSeq (φv : ℕ → ℂ)
    (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop) : lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun n ↦ ((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ),
    memℓp_infty (by
      obtain ⟨C, hC⟩ := (tendsto_inv_sqrt_norm_zero hφ_tend).bddAbove_range
      refine ⟨C, ?_⟩; rintro _ ⟨n, rfl⟩
      dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hC ⟨n, rfl⟩)⟩

/-- Pointwise evaluation of `diagWeightSeq`. -/
@[simp]
theorem diagWeightSeq_apply (φv : ℕ → ℂ) (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop) (n : ℕ) :
    diagWeightSeq φv hφ_tend n = ((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by rfl

/-- Compact diagonal embedding $B : \ell^2(\mathbb{N}, \mathbb{C}) \to \ell^2(\mathbb{N},
\mathbb{C})$ given by $(B f)_n = |\varphi(\lambda_n)|^{-1/2} f_n$, realizing
$\mathfrak{H}_+ \subset\subset \mathfrak{N}$. -/
noncomputable def diagWeightOp (φv : ℕ → ℂ)
    (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) (diagWeightSeq φv hφ_tend)

/-- Pointwise evaluation of `diagWeightOp`. -/
@[simp]
theorem diagWeightOp_apply (φv : ℕ → ℂ) (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop)
    (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    diagWeightOp φv hφ_tend f n = ((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f n := by
  simp [diagWeightOp]

/-- The diagonal weighting operator `diagWeightOp` is compact when $|\varphi(\lambda_n)| \to
\infty$. -/
theorem isCompactOperator_diagWeightOp (φv : ℕ → ℂ)
    (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop) :
    IsCompactOperator (diagWeightOp φv hφ_tend) := by
  refine lp.isCompactOperator_diagonalCLM (p := 2) (diagWeightSeq φv hφ_tend) ?_
  rw [Nat.cofinite_eq_atTop]
  have heq : (fun i : ℕ ↦ ‖diagWeightSeq φv hφ_tend i‖) = fun i ↦ ‖φv i‖ ^ (-(1 / 2 : ℝ)) :=
    funext fun i ↦ by
      rw [diagWeightSeq_apply, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [heq]; exact tendsto_inv_sqrt_norm_zero hφ_tend

/-- Hypothesis `(H1)`: `diagWeightOp` is an injective, dense-range, compact embedding. -/
theorem isCompactEmbedding_diagWeightOp {φv : ℕ → ℂ} (hφ_pos : ∀ n, 0 < ‖φv n‖)
    (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop) :
    IsCompactEmbedding (diagWeightOp φv hφ_tend) := by
  refine isCompactEmbedding_iff.mpr ⟨?_, ?_, isCompactOperator_diagWeightOp φv hφ_tend⟩
  · intro f g hfg; ext n
    have hn := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x n) hfg
    simp only [diagWeightOp_apply] at hn
    exact mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hφ_pos n) _).ne') hn
  · intro y; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp
      (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y) ε hε
    refine ⟨∑ n ∈ s, lp.single (2 : ℝ≥0∞) n (y n), ⟨∑ n ∈ s, lp.single (2 : ℝ≥0∞) n
      (((‖φv n‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * y n), ?_⟩, by rw [dist_comm]; exact hs s le_rfl⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; ext k
    simp only [diagWeightOp_apply, lp.single_apply]
    by_cases hk : k = n
    · subst hk
      simp only [Pi.single_eq_same, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (hφ_pos k)]
      norm_num
    · simp [Pi.single_eq_of_ne hk]

/-- Dense linear manifold $\mathfrak{M} \subset \ell^2(\mathbb{N}, \mathbb{C})$ of finitely
supported sequences. -/
def finSuppSubmodule : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {f | (Function.support (f : ℕ → ℂ)).Finite}
  zero_mem' := by change (Function.support (fun _ : ℕ ↦ (0 : ℂ))).Finite; simp
  add_mem' {f g} hf hg := (hf.union hg).subset fun n hn ↦ by
    simp only [Function.mem_support, lp.coeFn_add, Pi.add_apply] at hn
    by_contra h; simp only [mem_union, Function.mem_support, not_or, not_not] at h
    exact hn (by simp [h.1, h.2])
  smul_mem' c {f} hf := hf.subset fun n hn ↦ by
    simp only [Function.mem_support, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn ⊢
    exact right_ne_zero_of_mul hn

/-- Membership criterion for `finSuppSubmodule`. -/
@[simp]
theorem mem_finSuppSubmodule_iff {f : lp (fun _ : ℕ ↦ ℂ) 2} :
    f ∈ finSuppSubmodule ↔ (Function.support (f : ℕ → ℂ)).Finite := by rfl

/-- The subspace `finSuppSubmodule` is dense in $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem dense_finSuppSubmodule : Dense (finSuppSubmodule : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro y; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y) ε hε
  refine ⟨∑ n ∈ s, lp.single (2 : ℝ≥0∞) n (y n), ?_, by rw [dist_comm]; exact hs s le_rfl⟩
  rw [SetLike.mem_coe, mem_finSuppSubmodule_iff]
  refine s.finite_toSet.subset fun n hn ↦ ?_
  simp only [Function.mem_support, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single] at hn
  by_contra hns
  exact hn (Finset.sum_eq_zero fun k hk ↦ Pi.single_eq_of_ne (fun h : n = k ↦ hns (h ▸ hk)) _)

private noncomputable def finSuppDiagMap (w : ℕ → ℂ) :
    finSuppSubmodule →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨fun n ↦ w n * f.1 n, memℓp_gen (by
    exact summable_of_ne_finset_zero (s := f.2.toFinset) fun n hn ↦ by
      have h0 : f.1 n = 0 := by by_contra h; exact hn (f.2.mem_toFinset.mpr h)
      simp [h0])⟩
  map_add' f g := by ext n; change w n * (f.1 n + g.1 n) = w n * f.1 n + w n * g.1 n; ring
  map_smul' c f := by ext n; change w n * (c * f.1 n) = c * (w n * f.1 n); ring

/-- The diagonal operator $L = \varphi(W)$ on `finSuppSubmodule` $\subseteq \mathfrak{H}_+$
defined by $(L f)_n = \varphi(\lambda_n) |\varphi(\lambda_n)|^{-1/2} f_n$. -/
noncomputable def diagWeightedOp (φv : ℕ → ℂ) :
    finSuppSubmodule →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  finSuppDiagMap (fun n ↦ φv n * ((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))

/-- Pointwise evaluation of `diagWeightedOp`. -/
@[simp]
theorem diagWeightedOp_apply (φv : ℕ → ℂ) (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop)
    (f : finSuppSubmodule) (n : ℕ) :
    diagWeightedOp φv f n = φv n * diagWeightOp φv hφ_tend f.1 n := by
  change φv n * ((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f.1 n = _
  rw [diagWeightOp_apply, mul_assoc]

private theorem lp2_norm_sq_eq_sum_finSupp (f : finSuppSubmodule) (s : Finset ℕ)
    (hs : Function.support (f.1 : ℕ → ℂ) ⊆ (s : Set ℕ)) :
    ‖f.1‖ ^ 2 = ∑ n ∈ s, ‖f.1 n‖ ^ 2 := by
  have hre (x : lp (fun _ : ℕ ↦ ℂ) 2) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [← hre f.1, lp.inner_eq_tsum, tsum_eq_sum (s := s) fun n hn ↦ by
    have h0 : f.1 n = 0 := by by_contra h; exact hn (hs h)
    simp [h0], Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simpa only [RCLike.re_to_complex] using
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f.1 n)).symm

/-- Hypothesis `(H2)` for `diagWeightedOp`: for $\varphi(\lambda_n) \in \mathfrak{L}_0(\psi)$
($0 \le \psi < \pi/2$), boundedness holds with $C_1 = 1$ and coercivity with $C_2 = \cos\psi$
(repairing the $\sec\psi$ typo on line 565). -/
theorem satisfiesH2_diagWeightedOp {φv : ℕ → ℂ} {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ : ψ < Real.pi / 2)
    (hsec : ∀ n, φv n ∈ Complex.closedSector ψ) (hφ_pos : ∀ n, 0 < ‖φv n‖)
    (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop) :
    SatisfiesH2 (diagWeightOp φv hφ_tend) (diagWeightedOp φv) 1 (Real.cos ψ) := by
  have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hψ0], hψ⟩
  have hinner : ∀ (f g : finSuppSubmodule) (s : Finset ℕ),
      Function.support (f.1 : ℕ → ℂ) ⊆ (s : Set ℕ) →
      ⟪diagWeightOp φv hφ_tend g.1, diagWeightedOp φv f⟫_ℂ =
        ∑ n ∈ s, (((‖φv n‖⁻¹ : ℝ) : ℂ) * φv n) * (starRingEnd ℂ (g.1 n) * f.1 n) := by
    intro f g s hs
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := s)]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [diagWeightOp_apply, diagWeightedOp_apply φv hφ_tend, diagWeightOp_apply,
        RCLike.inner_apply', map_mul, Complex.conj_ofReal]
      have hsq : (((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
          ((‖φv n‖⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (hφ_pos n)]
        have : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by norm_num
        rw [this, Real.rpow_neg_one]
      calc (((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * starRingEnd ℂ (g.1 n)) *
            (φv n * (((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f.1 n))
          = ((((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
              φv n) * (starRingEnd ℂ (g.1 n) * f.1 n) := by ring
        _ = (((‖φv n‖⁻¹ : ℝ) : ℂ) * φv n) * (starRingEnd ℂ (g.1 n) * f.1 n) := by rw [hsq]
    · intro n hn
      have h0 : f.1 n = 0 := by by_contra h; exact hn (hs h)
      simp [diagWeightedOp_apply φv hφ_tend, diagWeightOp_apply, h0]
  refine satisfiesH2_iff.mpr ⟨zero_lt_one, hcos_pos, ?_, ?_⟩
  · intro f g
    let s := f.2.toFinset ∪ g.2.toFinset
    have hsf : Function.support (f.1 : ℕ → ℂ) ⊆ (s : Set ℕ) := fun n hn ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (f.2.mem_toFinset.mpr hn))
    have hsg : Function.support (g.1 : ℕ → ℂ) ⊆ (s : Set ℕ) := fun n hn ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ (g.2.mem_toFinset.mpr hn))
    rw [hinner f g s hsf, one_mul]
    calc ‖∑ n ∈ s, (((‖φv n‖⁻¹ : ℝ) : ℂ) * φv n) * (starRingEnd ℂ (g.1 n) * f.1 n)‖
        ≤ ∑ n ∈ s, ‖(((‖φv n‖⁻¹ : ℝ) : ℂ) * φv n) * (starRingEnd ℂ (g.1 n) * f.1 n)‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ s, ‖f.1 n‖ * ‖g.1 n‖ := Finset.sum_congr rfl fun n _ ↦ by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (hφ_pos n).ne', one_mul, RCLike.norm_conj, mul_comm]
      _ ≤ Real.sqrt (∑ n ∈ s, ‖f.1 n‖ ^ 2) * Real.sqrt (∑ n ∈ s, ‖g.1 n‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s (fun n ↦ ‖f.1 n‖) (fun n ↦ ‖g.1 n‖)
      _ = ‖f.1‖ * ‖g.1‖ := by
          rw [← lp2_norm_sq_eq_sum_finSupp f s hsf, ← lp2_norm_sq_eq_sum_finSupp g s hsg,
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · intro f
    let s := f.2.toFinset
    have hsf : Function.support (f.1 : ℕ → ℂ) ⊆ (s : Set ℕ) := fun n hn ↦
      Finset.mem_coe.mpr (f.2.mem_toFinset.mpr hn)
    rw [hinner f f s hsf, Complex.re_sum, lp2_norm_sq_eq_sum_finSupp f s hsf, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hprod : starRingEnd ℂ (f.1 n) * f.1 n = ((‖f.1 n‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.re_ofReal_mul]
    have hne : φv n ≠ 0 := norm_pos_iff.mp (hφ_pos n)
    have harg : |(φv n).arg| ≤ ψ := (Complex.mem_closedSector_iff.mp (hsec n)).resolve_left hne
    have hcos_le : Real.cos ψ ≤ ‖φv n‖⁻¹ * (φv n).re := by
      rw [← div_eq_inv_mul, ← Complex.cos_arg hne, ← Real.cos_abs (φv n).arg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (φv n).arg)
        (by linarith [hψ, Real.pi_pos]) harg
    exact mul_le_mul_of_nonneg_right hcos_le (sq_nonneg _)

/-- Hermitian real component $\mathfrak{Re}\,\varphi(W)$ acting diagonally on `finSuppSubmodule`. -/
noncomputable def diagRealPartOp (φv : ℕ → ℂ) :
    finSuppSubmodule →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  finSuppDiagMap (fun n ↦ ((φv n).re : ℂ))

/-- Pointwise evaluation of `diagRealPartOp`. -/
@[simp]
theorem diagRealPartOp_apply (φv : ℕ → ℂ) (f : finSuppSubmodule) (n : ℕ) :
    diagRealPartOp φv f n = ((φv n).re : ℂ) * f.1 n := by rfl

/-- Eigenvalue formula: the eigenvalues of the diagonal real-part operator on
$\ell^2(\mathbb{N}, \mathbb{C})$ are precisely $\{\mathrm{Re}\,\varphi(\lambda_n)\}$. -/
theorem diagRealPartOp_eigenvalue_iff (φv : ℕ → ℂ) (μ : ℂ) :
    (∃ f : lp (fun _ : ℕ ↦ ℂ) 2, f ≠ 0 ∧ ∀ n : ℕ, ((φv n).re : ℂ) * f n = μ * f n) ↔
      ∃ n : ℕ, μ = ((φv n).re : ℂ) := by
  constructor
  · rintro ⟨f, hf, heig⟩
    have ⟨n, hn⟩ : ∃ n : ℕ, f n ≠ 0 := by
      by_contra h; push Not at h; exact hf (by ext n; exact h n)
    exact ⟨n, (mul_right_cancel₀ hn (heig n)).symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨lp.single (2 : ℝ≥0∞) n (1 : ℂ), fun h0 ↦ ?_, fun k ↦ ?_⟩
    · have := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x n) h0; simp at this
    · by_cases hk : k = n
      · subst hk; simp
      · simp [lp.single_apply, Pi.single_eq_of_ne hk]

end

end Papers.arxiv_2303_11627
