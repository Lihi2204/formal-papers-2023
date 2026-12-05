module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Xu, Guangyan Zhou, "SAT Requires
   Exhaustive Search", arXiv:2302.09512 (v9), https://arxiv.org/abs/2302.09512, DOI:
   https://doi.org/10.1007/s11704-025-50231-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09512.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Papers.arxiv_2302_09512.Moments
import Papers.arxiv_2302_09512.SecondMoment
import Papers.arxiv_2302_09512.SelfUnsatBounds
import Papers.arxiv_2302_09512.SelfUnsatChain
import Papers.arxiv_2302_09512.SelfUnsatCollA
import Papers.arxiv_2302_09512.SelfUnsatCond
import Papers.arxiv_2302_09512.SelfUnsatHelpers
import Papers.arxiv_2302_09512.SelfUnsatRangeA

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 2.4 (Self-Unsatisfiability of Critical Model RB Formulas, `arXiv:2302.09512v9`)

This module combines the finite-$n$ conditional bound `prob_not_selfUnsatVar_given_J_le`
(`SelfUnsatCond`), the Chernoff degree concentration bound `prob_varDegree_bad_le`
(`SelfUnsatHelpers`), and the Range-A/B/C asymptotic estimates (`SelfUnsatBounds`,
`SelfUnsatRangeA`, `SelfUnsatCollA`, `SelfUnsatChain`) to prove **Lemma 2.4** (`lemma_selfunsat`,
`Hard-examples-exist.tex:182-219`) without the flawed independence assumption at
`Hard-examples-exist.tex:212`.

## Main results

* `lemma_selfunsat`: $\mathbf{Pr}(\exists x, \neg I_n.\text{IsSelfUnsatVar } x) \to 0$ and
  $\mathbf{Pr}(I_n.\text{IsSelfUnsatFormula} \mid \neg I_n.\text{IsSatisfiable}) \to 1$.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators Topology
open Filter

/-- Pointwise Range-B bound on `condTEq`, `condTNe`, and `4 * q * E₀ * condTEq`. -/
private theorem selfUnsat_RB_terms (P : ModelRBParams)
    {n d m q h0 h1' : ℕ} {pn c₀ ε₁ ε₂ : ℝ}
    (hn4 : 4 ≤ n) (hd_ge : (n : ℝ) ^ P.α ≤ (d : ℝ))
    (hd_ge1 : 1 ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ))
    (hp0 : 0 < pn) (hp1 : pn < 1)
    (hq1 : 1 ≤ q) (hqm : q ≤ m) (hh0_le : h0 ≤ m)
    (hqu : (q : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)))
    (hh1_le : (h1' : ℝ) ≤ (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)))
    (hlu : -Real.log (1 - pn) ≤ (17 / 16 : ℝ) * (-Real.log (1 - P.p)))
    (hEl : (d : ℝ) ^ n * (1 - pn) ^ m ≤ 1 / 2)
    (hE₀_lb : (d : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) / 4 ≤ (d : ℝ) ^ n * (1 - pn) ^ (m - q))
    (hs_4q : (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) ≤ (d : ℝ))
    (hs_2d : 2 * (d : ℝ) ^ (-c₀ / 4) ≤ 1 / 2)
    (hs_2k : (2 * (P.k : ℝ) + 1 : ℝ) ≤ (c₀ / 4) * ((n - 1 : ℕ) : ℝ))
    (hRB : ∀ S' ≤ n - 1, ε₁ * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ) →
      (S' : ℝ) ≤ (1 - ε₂) * ((n - 1 : ℕ) : ℝ) →
      modelRBG (n - 1) d P.k m pn S' ≤ (2 * (d : ℝ) ^ (-c₀ / 2)) ^ (n - 1)) :
    let E₀ := (d : ℝ) ^ n * (1 - pn) ^ (m - q)
    ∀ S' ∈ (Finset.Icc (P.k - 1) (n - 1)).filter
      (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
        (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
      condTEq n d P.k h0 h1' pn S' ≤ (1 / 2 : ℝ) ^ (n - 1) ∧
      condTNe n d P.k h0 pn S' ≤ (1 / 2 : ℝ) ^ (n - 1) ∧
      4 * (q : ℝ) * E₀ * condTEq n d P.k h0 h1' pn S' ≤ (1 / 2 : ℝ) ^ (n - 1) := by
  intro E₀ S' hS'
  rw [Finset.mem_filter, Finset.mem_Icc] at hS'
  have hu_pos : 0 < 1 - pn := by linarith
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hld_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd_ge1)
  have h1md_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1
  have hG_le := hRB S' hS'.1.2 hS'.2.1.le hS'.2.2.le
  have hqh1_d : (1 - pn)⁻¹ ^ (q + h1') ≤ (d : ℝ) ^ (2 * (P.k : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast (1 - pn) (q + h1'), ← Real.rpow_neg hu_pos.le,
      Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hd_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [show Real.log (1 - pn) * -((q + h1' : ℕ) : ℝ) =
      ((q + h1' : ℕ) : ℝ) * (-Real.log (1 - pn)) by ring]
    have hsum_le : ((q + h1' : ℕ) : ℝ) ≤
        (17 / 10 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) := by
      push_cast; linarith
    have hneg_log_nn : 0 ≤ -Real.log (1 - pn) := by
      have := Real.log_neg hu_pos (by linarith); linarith
    have hmul := mul_le_mul hsum_le hlu hneg_log_nn (by positivity)
    have hcancel : rCr P.p * (-Real.log (1 - P.p)) = 1 := by
      rw [rCr_eq, one_div_mul_cancel P.neg_log_one_sub_p_pos.ne']
    have hrew : (17 / 10 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) *
        ((17 / 16 : ℝ) * (-Real.log (1 - P.p))) =
        (289 / 160 : ℝ) * (rCr P.p * (-Real.log (1 - P.p))) *
          ((P.k : ℝ) * Real.log (d : ℝ)) := by ring
    rw [hrew, hcancel, mul_one] at hmul
    have : 0 ≤ (P.k : ℝ) * Real.log (d : ℝ) := by positivity
    linarith
  have hTNe_le : condTNe n d P.k h0 pn S' ≤ modelRBG (n - 1) d P.k m pn S' := by
    simp only [condTNe_eq, modelRBG_eq]
    have h1 : 1 - 1 / (d : ℝ) ≤ 1 := by linarith [div_pos zero_lt_one hd_pos]
    have h2 : (1 + pn / (1 - pn) *
        ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
        (1 + pn / (1 - pn) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ m :=
      pow_le_pow_right₀ (by linarith [show 0 ≤ pn / (1 - pn) *
        ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ)) by positivity]) hh0_le
    have hBnn : 0 ≤ (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
        (1 / (d : ℝ)) ^ S' := by positivity
    have hHnn : 0 ≤ (1 + pn / (1 - pn) *
        ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 := by positivity
    calc _ = (1 - 1 / (d : ℝ)) * ((Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
            (1 / (d : ℝ)) ^ S' * (1 + pn / (1 - pn) *
              ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0) := by ring
      _ ≤ 1 * ((Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
            (1 / (d : ℝ)) ^ S' * (1 + pn / (1 - pn) *
              ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ m) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hBnn) (by positivity) (by norm_num)
      _ = _ := by ring
  have hTEq_le : condTEq n d P.k h0 h1' pn S' ≤
      modelRBG (n - 1) d P.k m pn S' * (1 - pn)⁻¹ ^ h1' := by
    simp only [condTEq_eq, modelRBG_eq]
    have h1 : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd_ge1)
    have h2 : (1 + pn / (1 - pn) *
        ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
        (1 + pn / (1 - pn) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ m :=
      pow_le_pow_right₀ (by linarith [show 0 ≤ pn / (1 - pn) *
        ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ)) by positivity]) hh0_le
    have h3 : (1 + pn / (1 - pn) * ((Nat.choose S' (P.k - 1) : ℝ) /
        (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1' ≤ (1 - pn)⁻¹ ^ h1' := by
      have hq1_le1 : (Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast Nat.choose_pos (by omega : P.k - 1 ≤ n - 1))]
        exact_mod_cast Nat.choose_le_choose (P.k - 1) hS'.1.2
      refine pow_le_pow_left₀ (by positivity) ?_ h1'
      have hmul := mul_le_mul_of_nonneg_left hq1_le1 (div_nonneg hp0.le hu_pos.le)
      have hEq : 1 + pn / (1 - pn) * 1 = (1 - pn)⁻¹ := by
        rw [mul_one, show 1 + pn / (1 - pn) = (1 - pn + pn) / (1 - pn) by
          rw [add_div, div_self hu_pos.ne'], show 1 - pn + pn = 1 by ring, one_div]
      linarith
    have hBnn : 0 ≤ (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
        (1 / (d : ℝ)) ^ S' := by positivity
    have hbase : (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) *
        (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S' *
        (1 + pn / (1 - pn) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
        (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
        (1 / (d : ℝ)) ^ S' *
        (1 + pn / (1 - pn) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ m := by
      have hnn : 0 ≤ (1 + pn / (1 - pn) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 := by positivity
      calc _ = (1 / (d : ℝ)) * ((Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
              (1 / (d : ℝ)) ^ S' * (1 + pn / (1 - pn) *
                ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0) := by ring
        _ ≤ 1 * ((Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
              (1 / (d : ℝ)) ^ S' * (1 + pn / (1 - pn) *
                ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ m) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hBnn) (by positivity) (by norm_num)
        _ = _ := by ring
    exact mul_le_mul hbase h3 (by positivity) (by positivity)
  have hbig : (2 * (d : ℝ) ^ (-c₀ / 2)) ^ (n - 1) * (d : ℝ) ^ (2 * (P.k : ℝ) + 1) ≤
      (1 / 2 : ℝ) ^ (n - 1) := by
    have hsplit : (2 * (d : ℝ) ^ (-c₀ / 2)) ^ (n - 1) =
        (2 * (d : ℝ) ^ (-c₀ / 4)) ^ (n - 1) * ((d : ℝ) ^ (-c₀ / 4)) ^ (n - 1) := by
      rw [← mul_pow]; congr 1
      rw [mul_assoc, ← Real.rpow_add hd_pos]; congr 1; congr 1; ring
    have hkill : ((d : ℝ) ^ (-c₀ / 4)) ^ (n - 1) * (d : ℝ) ^ (2 * (P.k : ℝ) + 1) ≤ 1 := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ (-c₀ / 4)) (n - 1), ← Real.rpow_mul hd_pos.le,
        ← Real.rpow_add hd_pos]
      conv_rhs => rw [← Real.rpow_zero (d : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_ge1) ?_
      linarith
    have h1 := pow_le_pow_left₀ (by positivity) hs_2d (n - 1)
    have h2 := mul_le_mul_of_nonneg_left hkill
      (by positivity : 0 ≤ (2 * (d : ℝ) ^ (-c₀ / 4)) ^ (n - 1))
    rw [hsplit, mul_assoc]; linarith
  have h4q_le_d : 4 * (q : ℝ) ≤ (d : ℝ) := by linarith
  have hE₀_u : E₀ ≤ (1 - pn)⁻¹ ^ q := by
    have hEq : E₀ = ((d : ℝ) ^ n * (1 - pn) ^ m) * (1 - pn)⁻¹ ^ q := by
      simp only [E₀]
      have hpow : (1 - pn) ^ m * (1 - pn)⁻¹ ^ q = (1 - pn) ^ (m - q) := by
        rw [inv_pow, ← div_eq_mul_inv]
        conv_lhs => rw [show m = (m - q) + q by omega]
        rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero q hu_pos.ne')]
      rw [mul_assoc, hpow]
    rw [hEq]
    calc ((d : ℝ) ^ n * (1 - pn) ^ m) * (1 - pn)⁻¹ ^ q
        ≤ (1 / 2 : ℝ) * (1 - pn)⁻¹ ^ q :=
          mul_le_mul_of_nonneg_right hEl (pow_nonneg (inv_nonneg.mpr hu_pos.le) q)
      _ ≤ (1 - pn)⁻¹ ^ q := by linarith [pow_nonneg (inv_nonneg.mpr hu_pos.le) q]
  have hprod_le : 4 * (q : ℝ) * E₀ * (1 - pn)⁻¹ ^ h1' ≤ (d : ℝ) ^ (2 * (P.k : ℝ) + 1) := by
    have h1 : E₀ * (1 - pn)⁻¹ ^ h1' ≤ (1 - pn)⁻¹ ^ (q + h1') := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_right hE₀_u (by positivity)
    have h2 : 4 * (q : ℝ) * (E₀ * (1 - pn)⁻¹ ^ h1') ≤ (d : ℝ) * (d : ℝ) ^ (2 * (P.k : ℝ)) :=
      mul_le_mul h4q_le_d (h1.trans hqh1_d) (by positivity) hd_pos.le
    calc 4 * (q : ℝ) * E₀ * (1 - pn)⁻¹ ^ h1'
        = 4 * (q : ℝ) * (E₀ * (1 - pn)⁻¹ ^ h1') := by ring
      _ ≤ (d : ℝ) * (d : ℝ) ^ (2 * (P.k : ℝ)) := h2
      _ = (d : ℝ) ^ (2 * (P.k : ℝ) + 1) := by
          rw [show (d : ℝ) * (d : ℝ) ^ (2 * (P.k : ℝ)) =
            (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (2 * (P.k : ℝ)) by rw [Real.rpow_one],
            ← Real.rpow_add hd_pos]; congr 1; ring
  have h1_le_d : (1 : ℝ) ≤ (d : ℝ) ^ (2 * (P.k : ℝ) + 1) :=
    Real.one_le_rpow (by exact_mod_cast hd_ge1) (by positivity)
  have h4q_ge1 : (1 : ℝ) ≤ 4 * (q : ℝ) * E₀ := by
    have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hE1 : (1 : ℝ) ≤ E₀ := by
      have hd4 : (4 : ℝ) ≤ (d : ℝ) :=
        calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn4) (by norm_num)
          _ ≤ (n : ℝ) ^ P.α :=
              Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast (show 1 ≤ n by omega)) P.hα1.le
          _ ≤ (d : ℝ) := hd_ge
      have hk2 : (2 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
      have hd60 : (4 : ℝ) ≤ (d : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) :=
        calc (4 : ℝ) ≤ (d : ℝ) := hd4
          _ = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (d : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_ge1) (by linarith)
      linarith
    nlinarith
  have hTEq_4q : 4 * (q : ℝ) * E₀ * condTEq n d P.k h0 h1' pn S' ≤ (1 / 2 : ℝ) ^ (n - 1) := by
    have h1 : 4 * (q : ℝ) * E₀ * condTEq n d P.k h0 h1' pn S' ≤
        modelRBG (n - 1) d P.k m pn S' * (4 * (q : ℝ) * E₀ * (1 - pn)⁻¹ ^ h1') :=
      (mul_le_mul_of_nonneg_left hTEq_le (by positivity)).trans_eq (by ring)
    have h2 : modelRBG (n - 1) d P.k m pn S' * (4 * (q : ℝ) * E₀ * (1 - pn)⁻¹ ^ h1') ≤
        (2 * (d : ℝ) ^ (-c₀ / 2)) ^ (n - 1) * (d : ℝ) ^ (2 * (P.k : ℝ) + 1) :=
      mul_le_mul hG_le hprod_le (by positivity) (by positivity)
    exact (h1.trans h2).trans hbig
  refine ⟨?_, ?_, hTEq_4q⟩
  · have hnn : 0 ≤ condTEq n d P.k h0 h1' pn S' := by simp only [condTEq_eq]; positivity
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left h1_le_d
      (modelRBG_nonneg (n := n - 1) (k := P.k) (m := m) hd_ge1 hp0.le hp1 S')
    have h2 := mul_le_mul_of_nonneg_right hG_le
      (show 0 ≤ (d : ℝ) ^ (2 * (P.k : ℝ) + 1) by positivity)
    linarith [hTNe_le, hbig]

/-- Boundary variance piece `S' = k - 1` bounded by `1 / (64 n^2)`. -/
private theorem selfUnsat_var_km1 (P : ModelRBParams)
    {n d h0 h1' : ℕ} {pn : ℝ}
    (hkn : P.k ≤ n - 1) (hd_ge1 : 1 ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ))
    (hp0 : 0 < pn) (hp1 : pn < 1)
    (hh1_le : (h1' : ℝ) ≤ (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)))
    (hlu : -Real.log (1 - pn) ≤ (17 / 16 : ℝ) * (-Real.log (1 - P.p)))
    (hpn_u : pn / (1 - pn) < P.p / (1 - P.p) + 1)
    (hs_km1 : 2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
      Real.log (d : ℝ) * (d : ℝ) ^ (-(13 / 100 : ℝ) * (P.k : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2)) :
    condTEq n d P.k h0 h1' pn (P.k - 1) + condTNe n d P.k h0 pn (P.k - 1) -
      (Nat.choose (n - 1) (P.k - 1) : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) *
        (1 / (d : ℝ)) ^ (P.k - 1) ≤ 1 / (64 * (n : ℝ) ^ 2) := by
  have hu_pos : 0 < 1 - pn := by linarith
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hp_pos : 0 < P.p := P.hp0
  have hld_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd_ge1)
  have h1md_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by have := P.hk; omega)
  set C := (Nat.choose (n - 1) (P.k - 1) : ℝ)
  have hC_ge : ((n - 1 : ℕ) : ℝ) ≤ C :=
    Nat.cast_le.mpr (choose_ge_self_of_pos_lt (m := n - 1) (r := P.k - 1)
      (by have := P.hk; omega) (by have := P.hk; omega))
  have hC_pos : 0 < C := lt_of_lt_of_le hn1_pos hC_ge
  have hEq_km1 :
      condTEq n d P.k h0 h1' pn (P.k - 1) + condTNe n d P.k h0 pn (P.k - 1) -
        C * (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) * (1 / (d : ℝ)) ^ (P.k - 1) =
      (1 / (d : ℝ)) * (C * (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) *
        (1 / (d : ℝ)) ^ (P.k - 1)) * ((1 + pn / (1 - pn) * (1 / C)) ^ h1' - 1) := by
    simp only [condTEq_eq, condTNe_eq]
    rw [Nat.choose_eq_zero_of_lt (by have := P.hk; omega : P.k - 1 < P.k),
      Nat.choose_self (P.k - 1)]
    simp only [Nat.cast_zero, zero_div, mul_zero, add_zero, one_pow, mul_one, Nat.cast_one, C]
    ring
  rw [hEq_km1]
  have hB_le : (1 / (d : ℝ)) * (C * (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) *
      (1 / (d : ℝ)) ^ (P.k - 1)) ≤ C / (d : ℝ) ^ P.k := by
    have h1 : (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) ≤ 1 :=
      pow_le_one₀ h1md_nn (by linarith [div_pos zero_lt_one hd_pos])
    have h2 : (1 / (d : ℝ)) * ((1 / (d : ℝ)) ^ (P.k - 1)) = 1 / (d : ℝ) ^ P.k := by
      conv_lhs => arg 1; rw [← pow_one (1 / (d : ℝ))]
      rw [← pow_add, show 1 + (P.k - 1) = P.k by have := P.hk; omega, one_div_pow]
    have h3 : (1 / (d : ℝ)) * (C * (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) *
        (1 / (d : ℝ)) ^ (P.k - 1)) ≤
        (1 / (d : ℝ)) * (C * 1 * (1 / (d : ℝ)) ^ (P.k - 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC_pos.le) (by positivity))
        (by positivity)
    refine h3.trans_eq ?_
    rw [mul_one, show (1 / (d : ℝ)) * (C * (1 / (d : ℝ)) ^ (P.k - 1)) =
      C * ((1 / (d : ℝ)) * (1 / (d : ℝ)) ^ (P.k - 1)) by ring, h2]; ring
  set X := pn / (1 - pn) * (1 / C)
  have hX_nn : 0 ≤ X := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ (1 + X) ^ h1' := one_le_pow₀ (by linarith)
  refine (mul_le_mul_of_nonneg_right hB_le (by linarith)).trans ?_
  by_cases hbr : (h1' : ℝ) * X ≤ 1
  · have he : (1 + X) ^ h1' - 1 ≤ 2 * ((h1' : ℝ) * X) := by
      have h1 : (1 + X) ^ h1' ≤ Real.exp ((h1' : ℝ) * X) := by
        calc _ ≤ (Real.exp X) ^ h1' :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp X]) h1'
          _ = Real.exp ((h1' : ℝ) * X) := by rw [← Real.exp_nat_mul]
      linarith [exp_sub_one_le_two_mul (mul_nonneg (Nat.cast_nonneg _) hX_nn) hbr]
    have hcancel : (C / (d : ℝ) ^ P.k) * (2 * ((h1' : ℝ) * X)) =
        2 * (h1' : ℝ) * (pn / (1 - pn)) / (d : ℝ) ^ P.k := by
      simp only [X]
      rw [show (C / (d : ℝ) ^ P.k) * (2 * ((h1' : ℝ) * (pn / (1 - pn) * (1 / C)))) =
          (C / C) * (2 * (h1' : ℝ) * (pn / (1 - pn)) / (d : ℝ) ^ P.k) by ring,
        div_self hC_pos.ne', one_mul]
    have hstep : (C / (d : ℝ) ^ P.k) * ((1 + X) ^ h1' - 1) ≤
        2 * (h1' : ℝ) * (pn / (1 - pn)) / (d : ℝ) ^ P.k := by
      rw [← hcancel]; exact mul_le_mul_of_nonneg_left he (by positivity)
    have hrew_km1 : 2 * (h1' : ℝ) * (pn / (1 - pn)) / (d : ℝ) ^ P.k ≤
        2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
          Real.log (d : ℝ) * (d : ℝ) ^ (-(13 / 100 : ℝ) * (P.k : ℝ)) := by
      have h1 := mul_le_mul hh1_le hpn_u.le (div_nonneg hp0.le hu_pos.le) (by positivity)
      have hdk_le : (1 : ℝ) / (d : ℝ) ^ P.k ≤ (d : ℝ) ^ (-(13 / 100 : ℝ) * (P.k : ℝ)) := by
        rw [one_div, ← Real.rpow_natCast (d : ℝ) P.k, ← Real.rpow_neg hd_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_ge1) ?_
        have := P.k_pos; linarith
      calc 2 * (h1' : ℝ) * (pn / (1 - pn)) / (d : ℝ) ^ P.k
          = 2 * ((h1' : ℝ) * (pn / (1 - pn))) * (1 / (d : ℝ) ^ P.k) := by ring
        _ ≤ 2 * ((81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) *
            (P.p / (1 - P.p) + 1)) * (d : ℝ) ^ (-(13 / 100 : ℝ) * (P.k : ℝ)) :=
            mul_le_mul (by linarith) hdk_le (by positivity) (by positivity)
        _ = _ := by ring
    exact (hstep.trans hrew_km1).trans hs_km1
  · push Not at hbr
    have hC_lt : C ≤ (h1' : ℝ) * (pn / (1 - pn)) := by
      have h1 := mul_le_mul_of_nonneg_right hbr.le hC_pos.le
      have hrew_C : (h1' : ℝ) * X * C = (h1' : ℝ) * (pn / (1 - pn)) := by
        simp only [X]
        rw [show (h1' : ℝ) * (pn / (1 - pn) * (1 / C)) * C =
            (C / C) * ((h1' : ℝ) * (pn / (1 - pn))) by ring, div_self hC_pos.ne', one_mul]
      linarith
    have h1X_le : (1 + X) ^ h1' ≤ (d : ℝ) ^ ((87 / 100 : ℝ) * (P.k : ℝ)) := by
      have h1 : (1 + X) ^ h1' ≤ (1 - pn)⁻¹ ^ h1' := by
        refine pow_le_pow_left₀ (by linarith) ?_ h1'
        have h1C : 1 / C ≤ 1 := (div_le_one hC_pos).mpr (by
          have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ n - 1 by have := P.hk; omega)
          linarith)
        have hmul := mul_le_mul_of_nonneg_left h1C (div_nonneg hp0.le hu_pos.le)
        have hEq : 1 + pn / (1 - pn) * 1 = (1 - pn)⁻¹ := by
          rw [mul_one, show 1 + pn / (1 - pn) = (1 - pn + pn) / (1 - pn) by
            rw [add_div, div_self hu_pos.ne'], show 1 - pn + pn = 1 by ring, one_div]
        linarith
      refine h1.trans ?_
      rw [inv_pow, ← Real.rpow_natCast (1 - pn) h1', ← Real.rpow_neg hu_pos.le,
        Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hd_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [show Real.log (1 - pn) * -(h1' : ℝ) = (h1' : ℝ) * (-Real.log (1 - pn)) by ring]
      have hneg_log_nn : 0 ≤ -Real.log (1 - pn) := by
        have := Real.log_neg hu_pos (by linarith); linarith
      have hmul := mul_le_mul hh1_le hlu hneg_log_nn (by positivity)
      have hcancel : rCr P.p * (-Real.log (1 - P.p)) = 1 := by
        rw [rCr_eq, one_div_mul_cancel P.neg_log_one_sub_p_pos.ne']
      have hrew_l : (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) *
          ((17 / 16 : ℝ) * (-Real.log (1 - P.p))) =
          (1377 / 1600 : ℝ) * (rCr P.p * (-Real.log (1 - P.p))) *
            ((P.k : ℝ) * Real.log (d : ℝ)) := by ring
      rw [hrew_l, hcancel, mul_one] at hmul
      have : 0 ≤ (P.k : ℝ) * Real.log (d : ℝ) := by positivity
      linarith
    have hstep : (C / (d : ℝ) ^ P.k) * ((1 + X) ^ h1' - 1) ≤
        C * (d : ℝ) ^ (-(13 / 100 : ℝ) * (P.k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left
        (by linarith : (1 + X) ^ h1' - 1 ≤ (d : ℝ) ^ ((87 / 100 : ℝ) * (P.k : ℝ)))
        (by positivity : 0 ≤ C / (d : ℝ) ^ P.k)
      refine h1.trans_eq ?_
      rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Real.rpow_natCast (d : ℝ) P.k,
        ← Real.rpow_neg hd_pos.le, mul_assoc, ← Real.rpow_add hd_pos]; congr 1; congr 1; ring
    have hC_bound : C ≤ 2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
        Real.log (d : ℝ) := by
      have h1 := mul_le_mul hh1_le hpn_u.le (div_nonneg hp0.le hu_pos.le) (by positivity)
      have hnn : 0 ≤ (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) *
          (P.p / (1 - P.p) + 1) := by positivity
      have hrew_b : 2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
          Real.log (d : ℝ) =
          2 * ((81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) *
            (P.p / (1 - P.p) + 1)) := by ring
      linarith
    exact (hstep.trans (mul_le_mul_of_nonneg_right hC_bound
      (Real.rpow_nonneg hd_pos.le _))).trans hs_km1

/-- Conditional variance bound `4 * (∑(condTEq + condTNe) - 1) ≤ 1 / (4 n^2)` for good `J`. -/
private theorem selfUnsat_var_J (P : ModelRBParams)
    {n d m q h0 h1' : ℕ} {pn ε₁ ε₂ : ℝ}
    (hkn : P.k ≤ n - 1) (hd_ge1 : 1 ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ))
    (hp0 : 0 < pn) (hp1 : pn < 1)
    (hh01 : h0 + h1' = m - q)
    (hh1_le : (h1' : ℝ) ≤ (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)))
    (hlu : -Real.log (1 - pn) ≤ (17 / 16 : ℝ) * (-Real.log (1 - P.p)))
    (hpn_u : pn / (1 - pn) < P.p / (1 - P.p) + 1)
    (hd_div_E₀ : (d : ℝ) / ((d : ℝ) ^ n * (1 - pn) ^ (m - q)) ≤
      4 * (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)))
    (hs_half : 2 * ((n : ℝ) * ((1 / 2 : ℝ) ^ (n - 1))) ≤ 1 / (64 * (n : ℝ) ^ 2))
    (hs_rC : (d : ℝ) ^ (omega P.α P.p P.k / (4 * P.α)) ≤ 1 / 2)
    (hs_rC_var : (16 : ℝ) * (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2))
    (hs_km1 : 2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
      Real.log (d : ℝ) * (d : ℝ) ^ (-(13 / 100 : ℝ) * (P.k : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2))
    (hRA_vJ : ∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
        (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' -
          (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
            (1 / (d : ℝ)) ^ S') ≤ 1 / (64 * (n : ℝ) ^ 2))
    (hRB_terms : ∀ S' ∈ (Finset.Icc (P.k - 1) (n - 1)).filter
        (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
          (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
        condTEq n d P.k h0 h1' pn S' ≤ (1 / 2 : ℝ) ^ (n - 1) ∧
        condTNe n d P.k h0 pn S' ≤ (1 / 2 : ℝ) ^ (n - 1))
    (hRC : ∀ j ≤ n - 1, (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ ((n - 1 - j : ℕ) : ℝ) →
        (Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
          (1 - pn * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
          ((d : ℝ) ^ (omega P.α P.p P.k / (4 * P.α))) ^ j) :
    4 * ((∑ S' ∈ Finset.range n,
      (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S')) - 1) ≤
      1 / (4 * (n : ℝ) ^ 2) := by
  have hu_pos : 0 < 1 - pn := by linarith
  have h1md_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1
  set E₀ := (d : ℝ) ^ n * (1 - pn) ^ (m - q)
  set rC := (d : ℝ) ^ (omega P.α P.p P.k / (4 * P.α))
  have hE₀_pos : 0 < E₀ := by positivity
  have hrew : (∑ S' ∈ Finset.range n,
      (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S')) - 1 =
      (condTEq n d P.k h0 h1' pn (P.k - 1) + condTNe n d P.k h0 pn (P.k - 1) -
        (Nat.choose (n - 1) (P.k - 1) : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) *
          (1 / (d : ℝ)) ^ (P.k - 1)) +
      ∑ S' ∈ Finset.Icc P.k (n - 1),
        (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' -
          (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
            (1 / (d : ℝ)) ^ S') := by
    conv_lhs => rw [← sum_binom_prob_eq_one (n - 1) d,
      show n - 1 + 1 = n by have := P.hk; omega, ← Finset.sum_sub_distrib]
    have hsub : (∑ S' ∈ Finset.range n,
        (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' -
          (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
            (1 / (d : ℝ)) ^ S')) =
        ∑ S' ∈ Finset.Icc (P.k - 1) (n - 1),
          (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' -
            (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
              (1 / (d : ℝ)) ^ S') := by
      refine (Finset.sum_subset (fun S' hS' => Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hS').2; have := P.hk; omega)) fun S' hSr hSnot => ?_).symm
      have hSlt : S' < P.k - 1 := by
        have := Finset.mem_range.mp hSr; rw [Finset.mem_Icc] at hSnot; omega
      simp only [condTEq_eq, condTNe_eq]
      rw [Nat.choose_eq_zero_of_lt (by omega : S' < P.k), Nat.choose_eq_zero_of_lt hSlt]
      simp; ring
    rw [hsub]
    have hEq : Finset.Icc (P.k - 1) (n - 1) = insert (P.k - 1) (Finset.Icc P.k (n - 1)) := by
      ext S'; simp only [Finset.mem_Icc, Finset.mem_insert]; have := P.hk; omega
    rw [hEq, Finset.sum_insert (by simp only [Finset.mem_Icc]; have := P.hk; omega)]
  rw [hrew]
  have hPiece_km1 :=
    selfUnsat_var_km1 P (h0 := h0) hkn hd_ge1 hd_pos hp0 hp1 hh1_le hlu hpn_u hs_km1
  have hRangeB_var :
      ∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
          (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
        (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S') ≤
        1 / (64 * (n : ℝ) ^ 2) := by
    have hterm : ∀ S' ∈ (Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
          (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
        condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' ≤
          2 * ((1 / 2 : ℝ) ^ (n - 1)) := by
      intro S' hS'
      have hm : S' ∈ (Finset.Icc (P.k - 1) (n - 1)).filter
          (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
            (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)) := by
        rw [Finset.mem_filter, Finset.mem_Icc] at hS' ⊢
        exact ⟨⟨by omega, hS'.1.2⟩, hS'.2⟩
      have := hRB_terms S' hm; linarith
    calc _ ≤ ∑ _S' ∈ (Finset.Icc P.k (n - 1)).filter
          (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
            (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
          2 * ((1 / 2 : ℝ) ^ (n - 1)) := Finset.sum_le_sum hterm
      _ ≤ ∑ _S' ∈ Finset.range n, 2 * ((1 / 2 : ℝ) ^ (n - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun S' hS' => Finset.mem_range.mpr (by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hS').1).2; have := P.hk; omega))
            (fun _ _ _ => by positivity)
      _ = 2 * ((n : ℝ) * ((1 / 2 : ℝ) ^ (n - 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 1 / (64 * (n : ℝ) ^ 2) := hs_half
  have hRangeC_var :
      ∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)),
        (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S') ≤
        1 / (64 * (n : ℝ) ^ 2) := by
    have hsum_le :
        ∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
          (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)),
          (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S') ≤
        ((1 / E₀) + ((d : ℝ) / E₀)) * (∑ j ∈ Finset.range n, rC ^ j) := by
      have hterm : ∀ S' ∈ (Finset.Icc P.k (n - 1)).filter
          (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)),
          condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' ≤
            ((1 / E₀) + ((d : ℝ) / E₀)) * rC ^ (n - 1 - S') := by
        intro S' hS'
        rw [Finset.mem_filter, Finset.mem_Icc] at hS'
        set j := n - 1 - S'
        have hjn : j ≤ n - 1 := by omega
        have hSeq : S' = n - 1 - j := by omega
        have h1 := condTEq_rangeC_le (k := P.k) (h0 := h0) (h1 := h1') hd_ge1 hjn hp0.le hp1
        have h2 := condTNe_rangeC_le (k := P.k) (h0 := h0) (h1 := h1') hd_ge1 hjn hp0.le hp1
        rw [hh01] at h1 h2
        conv_lhs at h1 => rw [← hSeq]
        conv_lhs at h2 => rw [← hSeq]
        have hF := hRC j hjn (by rw [← hSeq]; exact hS'.2)
        have hE₀_inv : ((d : ℝ) ^ n * (1 - pn) ^ (m - q))⁻¹ = 1 / E₀ := (one_div _).symm
        rw [hE₀_inv] at h1
        have hcomb : condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' ≤
            ((1 / E₀) + ((d : ℝ) / E₀)) *
              ((Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
                (1 - pn * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) /
                  (Nat.choose (n - 1) P.k : ℝ))) ^ h0) := by linarith
        exact hcomb.trans (mul_le_mul_of_nonneg_left hF (by positivity))
      calc _ ≤ ∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
            (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)),
            ((1 / E₀) + ((d : ℝ) / E₀)) * rC ^ (n - 1 - S') := Finset.sum_le_sum hterm
        _ = ((1 / E₀) + ((d : ℝ) / E₀)) *
            ∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
              (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)), rC ^ (n - 1 - S') := by
            rw [Finset.mul_sum]
        _ ≤ ((1 / E₀) + ((d : ℝ) / E₀)) * ∑ S' ∈ Finset.range n, rC ^ (n - 1 - S') :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun S' hS' => Finset.mem_range.mpr (by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hS').1).2; have := P.hk; omega))
              (fun _ _ _ => by positivity)) (by positivity)
        _ = ((1 / E₀) + ((d : ℝ) / E₀)) * ∑ j ∈ Finset.range n, rC ^ j := by
            congr 1
            refine Finset.sum_bij (fun S' _ => n - 1 - S')
              (fun S' hS' => Finset.mem_range.mpr (by
                have := Finset.mem_range.mp hS'; have := P.hk; omega))
              (fun S₁ hS₁ S₂ hS₂ h => by
                have := Finset.mem_range.mp hS₁; have := Finset.mem_range.mp hS₂; omega)
              (fun j hj => ⟨n - 1 - j, Finset.mem_range.mpr (by
                have := Finset.mem_range.mp hj; have := P.hk; omega),
                by have := Finset.mem_range.mp hj; omega⟩)
              (fun _ _ => rfl)
    have hgeom : ∑ j ∈ Finset.range n, rC ^ j ≤ 2 := by
      have hrC_nn : 0 ≤ rC := Real.rpow_nonneg hd_pos.le _
      have hrC_lt1 : rC < 1 := by linarith
      rw [geom_sum_eq (ne_of_lt hrC_lt1)]
      have h1 : (rC ^ n - 1) / (rC - 1) = (1 - rC ^ n) / (1 - rC) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [h1, div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hrC_nn n]
    have h1E : 1 / E₀ ≤ (d : ℝ) / E₀ :=
      div_le_div_of_nonneg_right (by exact_mod_cast hd_ge1) hE₀_pos.le
    have htot : ((1 / E₀) + ((d : ℝ) / E₀)) * (∑ j ∈ Finset.range n, rC ^ j) ≤
        16 * (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) := by
      have h2 : (1 / E₀) + ((d : ℝ) / E₀) ≤ 8 * (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) := by
        linarith [hd_div_E₀]
      nlinarith [hgeom, show 0 ≤ (1 / E₀) + ((d : ℝ) / E₀) by positivity]
    exact (hsum_le.trans htot).trans hs_rC_var
  have hsplit_var :
      (∑ S' ∈ Finset.Icc P.k (n - 1),
        (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' -
          (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
            (1 / (d : ℝ)) ^ S')) ≤
      (∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
        (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' -
          (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
            (1 / (d : ℝ)) ^ S')) +
      (∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
          (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
        (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S')) +
      (∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)),
        (condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S')) := by
    have hpt : ∀ S' ∈ Finset.Icc P.k (n - 1),
        condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' -
          (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
            (1 / (d : ℝ)) ^ S' ≤
        (if (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ) then
          condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' -
            (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
              (1 / (d : ℝ)) ^ S' else 0) +
        (if ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧ (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ) then
          condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' else 0) +
        (if (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ) then
          condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' else 0) := by
      intro S' _
      have hBnn : 0 ≤ (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
          (1 / (d : ℝ)) ^ S' := by positivity
      have hCnn : 0 ≤ condTEq n d P.k h0 h1' pn S' + condTNe n d P.k h0 pn S' := by
        simp only [condTEq_eq, condTNe_eq]; positivity
      by_cases h1 : (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)
      · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
      · by_cases h3 : (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)
        · simp only [h1, h3, ↓reduceIte]; split_ifs <;> linarith
        · have h2 : ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
              (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ) := ⟨by linarith, by linarith⟩
          simp only [h1, h2, h3, and_self, ↓reduceIte]; linarith
    calc _ ≤ ∑ S' ∈ Finset.Icc P.k (n - 1), _ := Finset.sum_le_sum hpt
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  have h64 : (1 : ℝ) / (64 * (n : ℝ) ^ 2) = (1 / 64 : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
    rw [one_div, mul_inv]; ring
  have h4 : (1 : ℝ) / (4 * (n : ℝ) ^ 2) = (1 / 4 : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
    rw [one_div, mul_inv]; ring
  linarith [hPiece_km1, hRA_vJ, hRangeB_var, hRangeC_var, hsplit_var]

/-- Conditional collision bound `4 * q * E₀ * ∑ condTEq * q₁ ≤ 1 / (4 n^2)` for good `J`. -/
private theorem selfUnsat_coll_J (P : ModelRBParams)
    {n d m q h0 h1' : ℕ} {pn ε₁ ε₂ : ℝ}
    (hkn : P.k ≤ n - 1) (hd_ge : (n : ℝ) ^ P.α ≤ (d : ℝ))
    (hd_ge1 : 1 ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ)) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hp0 : 0 < pn) (hp1 : pn < 1)
    (hh01 : h0 + h1' = m - q)
    (hqu : (q : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)))
    (hs_half : 2 * ((n : ℝ) * ((1 / 2 : ℝ) ^ (n - 1))) ≤ 1 / (64 * (n : ℝ) ^ 2))
    (hs_rC : (d : ℝ) ^ (omega P.α P.p P.k / (4 * P.α)) ≤ 1 / 2)
    (hs_rCq : (d : ℝ) ^ (omega P.α P.p P.k / (8 * P.α)) *
      ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) ≤ 1)
    (hs_n92 : (8 : ℝ) * (n : ℝ) ^ (-(9 / 2 : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 2))
    (hRA_cJ : 4 * (q : ℝ) * ((d : ℝ) ^ n * (1 - pn) ^ (m - q)) *
        ∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
          condTEq n d P.k h0 h1' pn S' *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
        1 / (16 * (n : ℝ) ^ 2))
    (hRB_terms : ∀ S' ∈ (Finset.Icc (P.k - 1) (n - 1)).filter
        (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
          (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
        4 * (q : ℝ) * ((d : ℝ) ^ n * (1 - pn) ^ (m - q)) * condTEq n d P.k h0 h1' pn S' ≤
          (1 / 2 : ℝ) ^ (n - 1))
    (hRC : ∀ j ≤ n - 1, (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ ((n - 1 - j : ℕ) : ℝ) →
        (Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
          (1 - pn * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
          ((d : ℝ) ^ (omega P.α P.p P.k / (4 * P.α))) ^ j) :
    4 * (q : ℝ) * ((d : ℝ) ^ n * (1 - pn) ^ (m - q)) *
      (∑ S' ∈ Finset.Icc (P.k - 1) (n - 2),
        condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      1 / (4 * (n : ℝ) ^ 2) := by
  have hu_pos : 0 < 1 - pn := by linarith
  have h1md_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1
  have hα_pos : 0 < P.α := P.alpha_pos
  have hω_neg36 : omega P.α P.p P.k < -36 := P.omega_lt_neg_36
  set E₀ := (d : ℝ) ^ n * (1 - pn) ^ (m - q)
  set rC := (d : ℝ) ^ (omega P.α P.p P.k / (4 * P.α))
  have hE₀_pos : 0 < E₀ := by positivity
  have hRangeB_coll : 4 * (q : ℝ) * E₀ *
      ∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
        (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
          (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
        condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
      1 / (16 * (n : ℝ) ^ 2) := by
    have hterm : ∀ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
        (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
          (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
        4 * (q : ℝ) * E₀ * (condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
          (1 / 2 : ℝ) ^ (n - 1) := by
      intro S' hS'
      have hm : S' ∈ (Finset.Icc (P.k - 1) (n - 1)).filter
          (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
            (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)) := by
        rw [Finset.mem_filter, Finset.mem_Icc] at hS' ⊢
        exact ⟨⟨hS'.1.1, by omega⟩, hS'.2⟩
      have hq1_le1 : (Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast Nat.choose_pos (by omega : P.k - 1 ≤ n - 1))]
        exact_mod_cast Nat.choose_le_choose (P.k - 1)
          (by rw [Finset.mem_filter, Finset.mem_Icc] at hS'; omega)
      have h1 := hRB_terms S' hm
      have hnn : 0 ≤ 4 * (q : ℝ) * E₀ * condTEq n d P.k h0 h1' pn S' := by
        simp only [condTEq_eq]; positivity
      nlinarith [mul_le_mul_of_nonneg_left hq1_le1 hnn]
    have h64 : (1 : ℝ) / (64 * (n : ℝ) ^ 2) = (1 / 64 : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
      rw [one_div, mul_inv]; ring
    have h16 : (1 : ℝ) / (16 * (n : ℝ) ^ 2) = (1 / 16 : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
      rw [one_div, mul_inv]; ring
    have hnn_n : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by positivity
    calc _ = ∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
          (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
            (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
          4 * (q : ℝ) * E₀ * (condTEq n d P.k h0 h1' pn S' *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
          (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
            (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
          (1 / 2 : ℝ) ^ (n - 1) := Finset.sum_le_sum hterm
      _ ≤ ∑ _S' ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun S' hS' => Finset.mem_range.mpr (by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hS').1).2; have := P.hk; omega))
            (fun _ _ _ => by positivity)
      _ = (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 1 / (16 * (n : ℝ) ^ 2) := by linarith
  have hRangeC_coll : 4 * (q : ℝ) * E₀ *
      ∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
        (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)),
        condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
      1 / (16 * (n : ℝ) ^ 2) := by
    have hterm : ∀ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
        (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)),
        E₀ * (condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
          rC ^ (n - 1 - S') := by
      intro S' hS'
      rw [Finset.mem_filter, Finset.mem_Icc] at hS'
      set j := n - 1 - S'
      have hjn : j ≤ n - 1 := by omega
      have hSeq : S' = n - 1 - j := by omega
      have h1 := condTEq_rangeC_le (k := P.k) (h0 := h0) (h1 := h1') hd_ge1 hjn hp0.le hp1
      rw [hh01] at h1
      conv_lhs at h1 => rw [← hSeq]
      have hF := hRC j hjn (by rw [← hSeq]; exact hS'.2)
      have hE₀_cancel : E₀ * ((d : ℝ) ^ n * (1 - pn) ^ (m - q))⁻¹ = 1 :=
        mul_inv_cancel₀ hE₀_pos.ne'
      have hE₀_TEq : E₀ * condTEq n d P.k h0 h1' pn S' ≤ rC ^ j := by
        calc _ ≤ E₀ * (((d : ℝ) ^ n * (1 - pn) ^ (m - q))⁻¹ *
                ((Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
                  (1 - pn * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) /
                    (Nat.choose (n - 1) P.k : ℝ))) ^ h0)) :=
              mul_le_mul_of_nonneg_left h1 hE₀_pos.le
          _ = (E₀ * ((d : ℝ) ^ n * (1 - pn) ^ (m - q))⁻¹) *
                ((Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
                  (1 - pn * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) /
                    (Nat.choose (n - 1) P.k : ℝ))) ^ h0) := by ring
          _ = _ := by rw [hE₀_cancel, one_mul]
          _ ≤ rC ^ j := hF
      have hq1_le1 : (Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast Nat.choose_pos (by omega : P.k - 1 ≤ n - 1))]
        exact_mod_cast Nat.choose_le_choose (P.k - 1) (by omega)
      have hnn : 0 ≤ E₀ * condTEq n d P.k h0 h1' pn S' := by simp only [condTEq_eq]; positivity
      calc E₀ * (condTEq n d P.k h0 h1' pn S' *
              ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)))
          = (E₀ * condTEq n d P.k h0 h1' pn S') *
              ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) := by ring
        _ ≤ (E₀ * condTEq n d P.k h0 h1' pn S') * 1 := mul_le_mul_of_nonneg_left hq1_le1 hnn
        _ = E₀ * condTEq n d P.k h0 h1' pn S' := mul_one _
        _ ≤ rC ^ j := hE₀_TEq
    have hrC_nn : 0 ≤ rC := Real.rpow_nonneg hd_pos.le _
    have hrC_lt1 : rC < 1 := by linarith
    have hsum_rC : ∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
        (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)),
        rC ^ (n - 1 - S') ≤ 2 * rC := by
      let Sset := (Finset.Icc (P.k - 1) (n - 2)).filter
        (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ))
      have hinj : Set.InjOn (fun S' : ℕ => n - 1 - S') (Sset : Set ℕ) := by
        intro S₁ hS₁ S₂ hS₂ h
        dsimp only at h
        simp only [Sset, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hS₁ hS₂
        omega
      calc ∑ S' ∈ Sset, rC ^ (n - 1 - S')
          = ∑ j ∈ Sset.image (fun S' : ℕ => n - 1 - S'), rC ^ j := (Finset.sum_image hinj).symm
        _ ≤ ∑ j ∈ Finset.Icc 1 (n - 1), rC ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj => by
                rcases Finset.mem_image.mp hj with ⟨S', hS', rfl⟩
                simp only [Sset, Finset.mem_filter, Finset.mem_Icc] at hS'
                have := P.hk
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun _ _ _ => pow_nonneg hrC_nn _)
        _ ≤ rC / (1 - rC) := sum_geom_one_to_le hrC_nn hrC_lt1 (n - 1)
        _ ≤ 2 * rC := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hqrC : 8 * (q : ℝ) * rC ≤ 8 * (n : ℝ) ^ (-(9 / 2 : ℝ)) := by
      have hsplit : rC = (d : ℝ) ^ (omega P.α P.p P.k / (8 * P.α)) *
          (d : ℝ) ^ (omega P.α P.p P.k / (8 * P.α)) := by
        simp only [rC]; rw [← Real.rpow_add hd_pos]; congr 1; ring
      have h1 : (q : ℝ) * (d : ℝ) ^ (omega P.α P.p P.k / (8 * P.α)) ≤ 1 := by
        have ha := mul_le_mul_of_nonneg_right hqu
          (Real.rpow_nonneg hd_pos.le (omega P.α P.p P.k / (8 * P.α)))
        linarith [hs_rCq]
      have h2 : (d : ℝ) ^ (omega P.α P.p P.k / (8 * P.α)) ≤ (n : ℝ) ^ (-(9 / 2 : ℝ)) := by
        calc _ ≤ ((n : ℝ) ^ P.α) ^ (omega P.α P.p P.k / (8 * P.α)) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos P.α) hd_ge
                (div_nonpos_of_nonpos_of_nonneg (by linarith [P.hω]) (by positivity))
          _ = (n : ℝ) ^ (omega P.α P.p P.k / 8) := by
              rw [← Real.rpow_mul hn_pos.le]; congr 1
              rw [show P.α * (omega P.α P.p P.k / (8 * P.α)) =
                  (P.α / P.α) * (omega P.α P.p P.k / 8) by ring, div_self hα_pos.ne', one_mul]
          _ ≤ (n : ℝ) ^ (-(9 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast (show 1 ≤ n by have := P.hk; omega)) (by linarith)
      rw [hsplit]
      have hnn := Real.rpow_nonneg hd_pos.le (omega P.α P.p P.k / (8 * P.α))
      have hstep : (q : ℝ) * ((d : ℝ) ^ (omega P.α P.p P.k / (8 * P.α)) *
          (d : ℝ) ^ (omega P.α P.p P.k / (8 * P.α))) ≤ (n : ℝ) ^ (-(9 / 2 : ℝ)) := by
        calc _ = ((q : ℝ) * (d : ℝ) ^ (omega P.α P.p P.k / (8 * P.α))) *
              (d : ℝ) ^ (omega P.α P.p P.k / (8 * P.α)) := by ring
          _ ≤ 1 * (n : ℝ) ^ (-(9 / 2 : ℝ)) := mul_le_mul h1 h2 hnn (by norm_num)
          _ = _ := one_mul _
      linarith
    calc _ = 4 * (q : ℝ) * ∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
            (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)),
            E₀ * (condTEq n d P.k h0 h1' pn S' *
              ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * (q : ℝ) * (2 * rC) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans hsum_rC) (by positivity)
      _ = 8 * (q : ℝ) * rC := by ring
      _ ≤ 1 / (16 * (n : ℝ) ^ 2) := hqrC.trans hs_n92
  have hsplit_coll :
      (∑ S' ∈ Finset.Icc (P.k - 1) (n - 2),
        condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      (∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
        condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) +
      (∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
        (fun S' : ℕ => ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
          (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ)),
        condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) +
      (∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
        (fun S' : ℕ => (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)),
        condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) := by
    have hpt : ∀ S' ∈ Finset.Icc (P.k - 1) (n - 2),
        condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
        (if (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ) then
          condTEq n d P.k h0 h1' pn S' *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) else 0) +
        (if ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧ (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ) then
          condTEq n d P.k h0 h1' pn S' *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) else 0) +
        (if (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ) then
          condTEq n d P.k h0 h1' pn S' *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) else 0) := by
      intro S' _
      have hCnn : 0 ≤ condTEq n d P.k h0 h1' pn S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) := by
        simp only [condTEq_eq]; positivity
      by_cases h1 : (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)
      · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
      · by_cases h3 : (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ)
        · simp only [h1, h3, ↓reduceIte]; split_ifs <;> linarith
        · have h2 : ε₁ * ((n - 1 : ℕ) : ℝ) < (S' : ℝ) ∧
              (S' : ℝ) < (1 - ε₂) * ((n - 1 : ℕ) : ℝ) := ⟨by linarith, by linarith⟩
          simp only [h1, h2, h3, and_self, ↓reduceIte]; linarith
    calc _ ≤ ∑ S' ∈ Finset.Icc (P.k - 1) (n - 2), _ := Finset.sum_le_sum hpt
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_filter]
  have hm_split := mul_le_mul_of_nonneg_left hsplit_coll (show 0 ≤ 4 * (q : ℝ) * E₀ by positivity)
  have h16 : (1 : ℝ) / (16 * (n : ℝ) ^ 2) = (1 / 16 : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
    rw [one_div, mul_inv]; ring
  have h4 : (1 : ℝ) / (4 * (n : ℝ) ^ 2) = (1 / 4 : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
    rw [one_div, mul_inv]; ring
  have hinv_nn : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
  linarith [hRA_cJ, hRangeB_coll, hRangeC_coll, hm_split]

/-- Single-variable eventual bound `Pr[¬I.IsSelfUnsatVar x] ≤ 1 / n^2` for Lemma 2.4. -/
private theorem selfUnsat_single_var (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_le : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n) ≤ 1 / 2)
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (h1 : P.k ≤ n) (h2 : t n ≤ (d n) ^ P.k),
        ∀ x : Fin n,
          ((modelRBPMF n (d n) P.k (m n) (t n) h1 h2).toOuterMeasure
            {I | ¬I.IsSelfUnsatVar x}).toReal ≤ (1 : ℝ) / ((n : ℝ) ^ 2) := by
  let pn : ℕ → ℝ := fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)
  let un : ℕ → ℝ := fun n => (t n : ℝ) / ((d n : ℝ) ^ P.k)
  let qn : ℕ → ℕ := fun n => ⌊(3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ))⌋₊
  rcases selfUnsat_asymptotics P hd_ge ht_pos ht_lt hp_lim hE_lim with
    ⟨hlogd_ge, hlogd_atTop, hd_atTop, hmn_div_lim, hlog_un_ub, hpn_ub, hChernoff, h34mu_le,
      hq_bounds⟩
  have hChain_ev :=
    selfUnsat_chain_ev P hd_ge ht_pos ht_lt hp_lim hE_le hE_lim hmn_div_lim hq_bounds
  rcases selfUnsat_choose_params P with
    ⟨ε₁, ε₂, c₀, hε₁_pos, _, hε₁_small, hε₂_pos, hε₂_half, hε₂_small, hc₀_pos, hc₀_le⟩
  have hRB_pt := rangeB_pointwise_rpow P.hk P.hp0 P.hp1 P.hkp hε₁_pos (by linarith) hc₀_pos
    hc₀_le hd_atTop hp_lim hmn_div_lim
  have hRC_pt := rangeC_factor_rpow P hε₂_pos hε₂_half hε₂_small hd_ge hp_lim hmn_div_lim
  have hRA_var_pt := cond_rangeA_var_le P hε₁_pos hε₁_small hd_ge hp_lim hmn_div_lim
    (hq_bounds.mono fun _ h => h.2.1)
  have hRA_coll_pt := cond_rangeA_coll_le P hε₁_pos hε₁_small hd_ge hp_lim hmn_div_lim
    (hq_bounds.mono fun _ h => h.2.1)
  have hsmall := selfUnsat_small_ev P hc₀_pos hd_ge hlogd_atTop hd_atTop
  filter_upwards [hChernoff, hChain_ev, h34mu_le, hq_bounds, hlog_un_ub, hRB_pt, hRC_pt,
    hRA_var_pt, hRA_coll_pt, hpn_ub, hsmall, hd_ge, hlogd_ge, ht_pos, ht_lt, hE_le,
    hp_lim.eventually (lt_mem_nhds P.hp0), hp_lim.eventually (gt_mem_nhds P.hp1),
    eventually_ge_atTop (2 * P.k), eventually_ge_atTop 4] with
      n hCh hChRule h34u ⟨hql, hqu, _, hq_ge_r, _⟩ hlu hRB hRC hRA_v hRA_c hpn_u hS
      hd_g hld ht0 htl hEl hp0' hp1' h2kn hn4
  rcases hChRule with ⟨hq1, hqm_nat, hK_dk, hK_t, hK_dt, hE₀_div, hE₀_lb, hExp_le⟩
  rcases hS with ⟨hs_half, hs_4q, hs_2d, hs_2k, hs_rC, hs_rCq, hs_n92, hs_rC_var, hs_km1⟩
  have hkn : P.k ≤ n - 1 := by have := P.hk; omega
  have h1 : P.k ≤ n := by omega
  have h2 : t n ≤ (d n) ^ P.k := htl.le
  refine ⟨h1, h2, fun x => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hd_g
  have hd_ge1 : 1 ≤ d n := by
    exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n))
      P.alpha_pos.le).trans hd_g)
  have h1mpn : 1 - pn n = un n := by simp only [pn, un]; ring
  set μ := (m n : ℝ) * (P.k : ℝ) / (n : ℝ)
  set q := qn n
  set E₀ := (d n : ℝ) ^ n * (un n) ^ (m n - q)
  have hql' : (140 / P.p) * Real.log (n : ℝ) ≤ (q : ℝ) := hql
  have hqu' : (q : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) := hqu
  have hq_ge_r' : (3 / 4 : ℝ) * μ - 1 ≤ (q : ℝ) := hq_ge_r
  have hE₀_pos : 0 < E₀ := by
    have hu_pos : 0 < un n := div_pos (by exact_mod_cast ht0) (pow_pos hd_pos P.k)
    positivity
  have hd_div_E₀ : (d n : ℝ) / E₀ ≤ 4 * (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) := by
    rw [div_le_iff₀ hE₀_pos]
    have hmul := mul_le_mul_of_nonneg_left hE₀_lb
      (show 0 ≤ 4 * (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) by positivity)
    have hcancel : 4 * (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) *
        ((d n : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) / 4) =
        (d n : ℝ) ^ ((50 / 100 : ℝ) * (P.k : ℝ)) := by
      rw [show 4 * (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) *
          ((d n : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) / 4) =
          (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) *
            (d n : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) by ring,
        ← Real.rpow_add hd_pos]; congr 1; ring
    have h50 : (d n : ℝ) ≤ (d n : ℝ) ^ ((50 / 100 : ℝ) * (P.k : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one (d n : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_ge1) ?_
      have : (2 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
      linarith
    linarith
  have hgoodJ_bound : ∀ J : Finset (Fin (m n)),
      (3 / 4 : ℝ) * μ ≤ (J.card : ℝ) → (J.card : ℝ) ≤ (3 / 2 : ℝ) * μ →
      let h0 := m n - J.card
      let h1' := J.card - q
      4 * ((∑ S' ∈ Finset.range n,
        (condTEq n (d n) P.k h0 h1' (pn n) S' + condTNe n (d n) P.k h0 (pn n) S')) - 1) +
      4 * (q : ℝ) * E₀ * (∑ S' ∈ Finset.Icc (P.k - 1) (n - 2),
        condTEq n (d n) P.k h0 h1' (pn n) S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) +
      Real.exp (-(⌊E₀ / 4⌋₊ : ℝ) * ((q : ℝ) * (pn n - (⌊E₀ / 4⌋₊ : ℝ) / ((d n ^ P.k : ℕ) : ℝ)) *
        (un n - (⌊E₀ / 4⌋₊ : ℝ) / ((d n ^ P.k : ℕ) : ℝ)) ^ (q - 1))) ≤
      3 / (4 * (n : ℝ) ^ 2) := by
    intro J hJlo hJhi h0 h1'
    have hJq : q ≤ J.card := Nat.floor_le_of_le hJlo
    have hJle_m : J.card ≤ m n := by
      have := Finset.card_le_univ J; rwa [Fintype.card_fin] at this
    have hh0_ge : (m n : ℝ) - (3 / 2 : ℝ) * μ ≤ (h0 : ℝ) := by
      simp only [h0]; rw [Nat.cast_sub hJle_m]; linarith
    have hh0_le : h0 ≤ m n := Nat.sub_le _ _
    have hh01 : h0 + h1' = m n - q := by simp only [h0, h1']; omega
    have hh1_le : (h1' : ℝ) ≤ (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) := by
      have hraw : (h1' : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) + 1 := by
        simp only [h1']; rw [Nat.cast_sub hJq]; linarith [hJhi, hq_ge_r', h34u]
      have h100 : (100 : ℝ) ≤ rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ) := by
        have hln1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
          have h4 : Real.exp 1 ≤ (n : ℝ) := by
            have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
            linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
        have h140p : (140 : ℝ) ≤ 140 / P.p := by
          rw [le_div_iff₀ P.hp0]
          have := mul_le_mul_of_nonneg_left P.hp1.le (by norm_num : (0 : ℝ) ≤ 140)
          linarith
        have h140 : (140 : ℝ) ≤ (q : ℝ) := by
          have hmul := mul_le_mul h140p hln1 (by norm_num) (by linarith)
          linarith [hql']
        linarith [hqu']
      linarith
    have hRB_t := selfUnsat_RB_terms P hn4 hd_g hd_ge1 hd_pos hp0' hp1' hq1 hqm_nat
      hh0_le hqu' hh1_le (by rw [h1mpn]; exact hlu) (by rw [h1mpn]; exact hEl)
      (by rw [h1mpn]; exact hE₀_lb) hs_4q hs_2d hs_2k hRB
    have hVar_J := selfUnsat_var_J P hkn hd_ge1 hd_pos hp0' hp1' hh01 hh1_le
      (by rw [h1mpn]; exact hlu) (by rw [h1mpn]; exact hpn_u) (by rw [h1mpn]; exact hd_div_E₀)
      hs_half hs_rC hs_rC_var hs_km1 (hRA_v h0 h1' hh0_le hh1_le)
      (fun S' hS' => ⟨(hRB_t S' hS').1, (hRB_t S' hS').2.1⟩) (fun j => hRC h0 j hh0_ge)
    have hColl_J := selfUnsat_coll_J P hkn hd_g hd_ge1 hd_pos hn_pos hp0' hp1' hh01 hqu'
      hs_half hs_rC hs_rCq hs_n92
      (by rw [h1mpn]; exact hRA_c h0 h1' E₀ hh0_le hh1_le hE₀_pos.le hE₀_div)
      (fun S' hS' => (hRB_t S' hS').2.2) (fun j => hRC h0 j hh0_ge)
    rw [h1mpn] at hColl_J
    have h4 : (1 : ℝ) / (4 * (n : ℝ) ^ 2) = (1 / 4 : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
      rw [one_div, mul_inv]; ring
    have h34 : (3 : ℝ) / (4 * (n : ℝ) ^ 2) = (3 / 4 : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv]; ring
    linarith [hVar_J, hColl_J, hExp_le]
  let ScopeSet (I : RBInstance n (d n) P.k (m n)) : Finset (Fin (m n)) :=
    Finset.univ.filter fun i => x ∈ Set.range (I.constraints i).scope
  let μ_pmf := modelRBPMF n (d n) P.k (m n) (t n) h1 h2
  let GoodJ : Finset (Finset (Fin (m n))) :=
    Finset.univ.filter fun J => (3 / 4 : ℝ) * μ ≤ (J.card : ℝ) ∧ (J.card : ℝ) ≤ (3 / 2 : ℝ) * μ
  have hpart : {I : RBInstance n (d n) P.k (m n) | ¬I.IsSelfUnsatVar x} ⊆
      (⋃ J ∈ GoodJ, {I | ScopeSet I = J ∧ ¬I.IsSelfUnsatVar x}) ∪
      {I | ((I.varDegree x : ℕ) : ℝ) < (3 / 4 : ℝ) * μ ∨
        (3 / 2 : ℝ) * μ < ((I.varDegree x : ℕ) : ℝ)} := by
    intro I hI
    by_cases hG : ScopeSet I ∈ GoodJ
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨ScopeSet I, hG, rfl, hI⟩)
    · refine Or.inr ?_
      simp only [GoodJ, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hG
      simpa [RBInstance.varDegree_eq_card, ScopeSet] using hG
  have hprob_sub :
      (μ_pmf.toOuterMeasure {I | ¬I.IsSelfUnsatVar x}).toReal ≤
        (∑ J ∈ GoodJ, (μ_pmf.toOuterMeasure {I | ScopeSet I = J ∧ ¬I.IsSelfUnsatVar x}).toReal) +
        (μ_pmf.toOuterMeasure {I | ((I.varDegree x : ℕ) : ℝ) < (3 / 4 : ℝ) * μ ∨
          (3 / 2 : ℝ) * μ < ((I.varDegree x : ℕ) : ℝ)}).toReal := by
    have h1 := (MeasureTheory.measure_mono (μ := μ_pmf.toOuterMeasure) hpart).trans
      (MeasureTheory.measure_union_le _ _)
    have htop (S : Set (RBInstance n (d n) P.k (m n))) : μ_pmf.toOuterMeasure S ≠ ⊤ :=
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have h2 := (ENNReal.toReal_le_toReal (htop _)
      (ENNReal.add_ne_top.mpr ⟨htop _, htop _⟩)).mpr h1
    rw [ENNReal.toReal_add (htop _) (htop _)] at h2
    have hbi : (μ_pmf.toOuterMeasure (⋃ J ∈ GoodJ, {I | ScopeSet I = J ∧
        ¬I.IsSelfUnsatVar x})).toReal ≤
        ∑ J ∈ GoodJ, (μ_pmf.toOuterMeasure {I | ScopeSet I = J ∧ ¬I.IsSelfUnsatVar x}).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ_pmf GoodJ
        (fun J => {I | ScopeSet I = J ∧ ¬I.IsSelfUnsatVar x})
    linarith
  have hGood_sum :
      (∑ J ∈ GoodJ, (μ_pmf.toOuterMeasure {I | ScopeSet I = J ∧ ¬I.IsSelfUnsatVar x}).toReal) ≤
        3 / (4 * (n : ℝ) ^ 2) := by
    have hterm : ∀ J ∈ GoodJ,
        (μ_pmf.toOuterMeasure {I | ScopeSet I = J ∧ ¬I.IsSelfUnsatVar x}).toReal ≤
          (μ_pmf.toOuterMeasure {I | ScopeSet I = J}).toReal * (3 / (4 * (n : ℝ) ^ 2)) := by
      intro J hJ
      rcases (Finset.mem_filter.mp hJ).2 with ⟨hJlo, hJhi⟩
      have hJq : q ≤ J.card := Nat.floor_le_of_le hJlo
      have hcast_dk : ((d n ^ P.k : ℕ) : ℝ) = (d n : ℝ) ^ P.k := Nat.cast_pow (d n) P.k
      have hK_dk' : ⌊(d n : ℝ) ^ n * ((t n : ℝ) / ((d n ^ P.k : ℕ) : ℝ)) ^ (m n - q) / 4⌋₊ ≤
          d n ^ P.k := by rw [hcast_dk]; exact hK_dk
      have hK_t' : (⌊(d n : ℝ) ^ n * ((t n : ℝ) / ((d n ^ P.k : ℕ) : ℝ)) ^ (m n - q) / 4⌋₊ : ℝ) ≤
          (t n : ℝ) := by rw [hcast_dk]; exact hK_t
      have hK_dt' : (⌊(d n : ℝ) ^ n * ((t n : ℝ) / ((d n ^ P.k : ℕ) : ℝ)) ^ (m n - q) / 4⌋₊ : ℝ) ≤
          ((d n ^ P.k : ℕ) : ℝ) - (t n : ℝ) := by
        conv_lhs => rw [hcast_dk]
        exact hK_dt
      have hcond := prob_not_selfUnsatVar_given_J_le P.hk hkn ht0 htl hd_ge1 hq1 x J hJq
        hK_dk' hK_t' hK_dt'
      have hbd := hgoodJ_bound J hJlo hJhi
      rw [hcast_dk] at hcond hbd
      exact hcond.trans (mul_le_mul_of_nonneg_left hbd ENNReal.toReal_nonneg)
    have hsum_le : (∑ J ∈ GoodJ, (μ_pmf.toOuterMeasure {I | ScopeSet I = J}).toReal) ≤ 1 := by
      have htop (S : Set (RBInstance n (d n) P.k (m n))) : μ_pmf.toOuterMeasure S ≠ ⊤ :=
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      have hdisj : (GoodJ : Set (Finset (Fin (m n)))).PairwiseDisjoint
          (fun J => {I : RBInstance n (d n) P.k (m n) | ScopeSet I = J}) := by
        intro J₁ _ J₂ _ hne; rw [Function.onFun, Set.disjoint_left]
        intro I h1 h2; exact hne (h1.symm.trans h2)
      have heq := Cslib.Probability.PMF.toOuterMeasure_biUnion_finset μ_pmf GoodJ hdisj
      rw [← ENNReal.toReal_sum (fun _ _ => htop _), ← heq]
      have hle1 := Cslib.Probability.PMF.toOuterMeasure_le_one μ_pmf
        (⋃ J ∈ GoodJ, {I | ScopeSet I = J})
      simpa using (ENNReal.toReal_le_toReal (htop _) ENNReal.one_ne_top).mpr hle1
    calc _ ≤ ∑ J ∈ GoodJ, (μ_pmf.toOuterMeasure {I | ScopeSet I = J}).toReal *
            (3 / (4 * (n : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = (∑ J ∈ GoodJ, (μ_pmf.toOuterMeasure {I | ScopeSet I = J}).toReal) *
            (3 / (4 * (n : ℝ) ^ 2)) := by rw [← Finset.sum_mul]
      _ ≤ 1 * (3 / (4 * (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = 3 / (4 * (n : ℝ) ^ 2) := one_mul _
  have hBad_le :
      (μ_pmf.toOuterMeasure {I | ((I.varDegree x : ℕ) : ℝ) < (3 / 4 : ℝ) * μ ∨
        (3 / 2 : ℝ) * μ < ((I.varDegree x : ℕ) : ℝ)}).toReal ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have hdeg := prob_varDegree_bad_le (m := m n) h1 (by omega : 0 < n) h2 x
    have hsub_bad : {I : RBInstance n (d n) P.k (m n) |
        ((I.varDegree x : ℕ) : ℝ) < (3 / 4 : ℝ) * μ ∨
        (3 / 2 : ℝ) * μ < ((I.varDegree x : ℕ) : ℝ)} ⊆
        {I | (I.varDegree x : ℝ) ≤ (3 / 4 : ℝ) * μ} ∪
        {I | (3 / 2 : ℝ) * μ ≤ (I.varDegree x : ℝ)} := by
      intro I hI; rcases hI with hI | hI
      · exact Or.inl hI.le
      · exact Or.inr hI.le
    have htop (S : Set (RBInstance n (d n) P.k (m n))) : μ_pmf.toOuterMeasure S ≠ ⊤ :=
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have hle1 := (MeasureTheory.measure_mono (μ := μ_pmf.toOuterMeasure) hsub_bad).trans
      (MeasureTheory.measure_union_le _ _)
    have hle2 := (ENNReal.toReal_le_toReal (htop _)
      (ENNReal.add_ne_top.mpr ⟨htop _, htop _⟩)).mpr hle1
    rw [ENNReal.toReal_add (htop _) (htop _)] at hle2
    linarith [hdeg.1, hdeg.2, hCh]
  have htot_eq : 3 / (4 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) = 1 / ((n : ℝ) ^ 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_div, mul_inv]; ring
  linarith

/-- **Lemma 2.4** (`lem:selfunsat`, `Hard-examples-exist.tex:182-219`):
For every `P : ModelRBParams` and critical-density sequence `(d_n, m_n, t_n)` with
$d_n \ge n^\alpha$, $p_n = 1 - t_n / d_n^k \to p$, $\mathbf{E}[X_n] \le 1/2$, and
$\mathbf{E}[X_n] \to 1/2$:
1. $\mathbf{Pr}(\exists x, \neg I_n.\text{IsSelfUnsatVar } x) \to 0$;
2. $\mathbf{Pr}(I_n.\text{IsSelfUnsatFormula} \mid \neg I_n.\text{IsSatisfiable}) \to 1$. -/
theorem lemma_selfunsat (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_le : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n) ≤ 1 / 2)
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    ∀ (prob_not_all : ℕ → ℝ) (prob_cond : ℕ → ℝ),
      (∀ᶠ n : ℕ in atTop, ∃ (h1 : P.k ≤ n) (h2 : t n ≤ (d n) ^ P.k),
        prob_not_all n = ((modelRBPMF n (d n) P.k (m n) (t n) h1 h2).toOuterMeasure
          {I | ∃ x : Fin n, ¬I.IsSelfUnsatVar x}).toReal ∧
        prob_cond n = ((modelRBPMF n (d n) P.k (m n) (t n) h1 h2).toOuterMeasure
          {I | I.IsSelfUnsatFormula}).toReal /
          ((modelRBPMF n (d n) P.k (m n) (t n) h1 h2).toOuterMeasure
            {I | ¬I.IsSatisfiable}).toReal) →
      Tendsto prob_not_all atTop (𝓝 0) ∧ Tendsto prob_cond atTop (𝓝 1) := by
  intro prob_not_all prob_cond hprobs
  have hsingle_var := selfUnsat_single_var P hd_ge ht_pos ht_lt hp_lim hE_le hE_lim
  have hnot_all_lim : Tendsto prob_not_all atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) from
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr
        (fun n => by simp [one_div]))
    · filter_upwards [hprobs] with n ⟨h1, h2, hpna, _⟩; rw [hpna]; exact ENNReal.toReal_nonneg
    · filter_upwards [hprobs, hsingle_var, eventually_ge_atTop 1] with
        n ⟨h1, h2, hpna, _⟩ ⟨_, _, hvar⟩ hn1
      rw [hpna]
      have hsub : {I : RBInstance n (d n) P.k (m n) | ∃ x : Fin n, ¬I.IsSelfUnsatVar x} =
          ⋃ x ∈ (Finset.univ : Finset (Fin n)), {I | ¬I.IsSelfUnsatVar x} := by ext I; simp
      rw [hsub]
      let μ := modelRBPMF n (d n) P.k (m n) (t n) h1 h2
      have hle_r : (μ.toOuterMeasure
          (⋃ x ∈ (Finset.univ : Finset (Fin n)), {I | ¬I.IsSelfUnsatVar x})).toReal ≤
          ∑ x : Fin n, (μ.toOuterMeasure {I | ¬I.IsSelfUnsatVar x}).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ
          (fun x : Fin n => {I | ¬I.IsSelfUnsatVar x})
      refine hle_r.trans ?_
      have hsum_le : ∑ x : Fin n, (μ.toOuterMeasure {I | ¬I.IsSelfUnsatVar x}).toReal ≤
          ∑ _x : Fin n, (1 : ℝ) / ((n : ℝ) ^ 2) :=
        Finset.sum_le_sum fun x _ => by simpa [μ] using hvar x
      refine hsum_le.trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [one_div, one_div, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  refine ⟨hnot_all_lim, ?_⟩
  have hcond_bounds : ∀ᶠ n : ℕ in atTop,
      1 - 2 * prob_not_all n ≤ prob_cond n ∧ prob_cond n ≤ 1 := by
    filter_upwards [hprobs, hE_le, hd_ge, eventually_ge_atTop 2] with
      n ⟨h1, h2, hpna, hpc⟩ hEl hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_pos : 0 < d n := by
      have : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
      exact_mod_cast this
    let μ := modelRBPMF n (d n) P.k (m n) (t n) h1 h2
    have hsat_le : (μ.toOuterMeasure {I | I.IsSatisfiable}).toReal ≤ 1 / 2 :=
      (prob_isSatisfiable_le_expected h1 h2 hd_pos).trans hEl
    have hdisj_sat : Disjoint {I : RBInstance n (d n) P.k (m n) | ¬I.IsSatisfiable}
        {I | I.IsSatisfiable} := Set.disjoint_left.mpr fun _ h1 h2 => h1 h2
    have hunion_sat : {I : RBInstance n (d n) P.k (m n) | ¬I.IsSatisfiable} ∪
        {I | I.IsSatisfiable} = Set.univ := by
      ext I; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (Classical.em _).symm
    have htot := Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint μ hdisj_sat
    rw [hunion_sat] at htot
    have hne_top : ∀ s, μ.toOuterMeasure s ≠ ⊤ := fun _ =>
      ne_of_lt (lt_of_le_of_lt (Cslib.Probability.PMF.toOuterMeasure_le_one _ _) ENNReal.one_lt_top)
    have hunsat_ge : (1 / 2 : ℝ) ≤ (μ.toOuterMeasure {I | ¬I.IsSatisfiable}).toReal := by
      have hsum1 : (μ.toOuterMeasure {I | ¬I.IsSatisfiable}).toReal +
          (μ.toOuterMeasure {I | I.IsSatisfiable}).toReal = 1 := by
        rw [← ENNReal.toReal_add (hne_top _) (hne_top _), ← htot, PMF.toOuterMeasure_apply,
          Set.indicator_univ, μ.tsum_coe, ENNReal.toReal_one]
      linarith
    have hunsat_pos : 0 < (μ.toOuterMeasure {I | ¬I.IsSatisfiable}).toReal := by linarith
    have hsub_form : {I : RBInstance n (d n) P.k (m n) | I.IsSelfUnsatFormula} ⊆
        {I | ¬I.IsSatisfiable} := fun _ h => h.1
    have hform_le : (μ.toOuterMeasure {I | I.IsSelfUnsatFormula}).toReal ≤
        (μ.toOuterMeasure {I | ¬I.IsSatisfiable}).toReal :=
      (ENNReal.toReal_le_toReal (hne_top _) (hne_top _)).mpr (μ.toOuterMeasure.mono hsub_form)
    have hdiff_sub : {I : RBInstance n (d n) P.k (m n) | ¬I.IsSatisfiable} ⊆
        {I | I.IsSelfUnsatFormula} ∪ {I | ∃ x : Fin n, ¬I.IsSelfUnsatVar x} := by
      intro I hI; by_cases hall : ∀ x : Fin n, I.IsSelfUnsatVar x
      · exact Or.inl ⟨hI, hall⟩
      · push Not at hall; exact Or.inr hall
    have hdiff_le : (μ.toOuterMeasure {I | ¬I.IsSatisfiable}).toReal ≤
        (μ.toOuterMeasure {I | I.IsSelfUnsatFormula}).toReal + prob_not_all n := by
      rw [hpna]
      have h1 := (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hdiff_sub).trans
        (MeasureTheory.measure_union_le _ _)
      have h2 := (ENNReal.toReal_le_toReal (hne_top _)
        (ENNReal.add_ne_top.mpr ⟨hne_top _, hne_top _⟩)).mpr h1
      rwa [ENNReal.toReal_add (hne_top _) (hne_top _)] at h2
    rw [hpc]
    refine ⟨?_, (div_le_one hunsat_pos).mpr hform_le⟩
    rw [le_div_iff₀ hunsat_pos]
    have hna_nn : 0 ≤ prob_not_all n := by rw [hpna]; exact ENNReal.toReal_nonneg
    nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (hnot_all_lim.const_mul 2))
    tendsto_const_nhds (hcond_bounds.mono fun _ h => h.1) (hcond_bounds.mono fun _ h => h.2)

end Papers.arxiv_2302_09512
