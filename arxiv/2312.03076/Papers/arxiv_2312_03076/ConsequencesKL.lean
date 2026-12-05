module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KL-Divergence and Pinsker Consequences of Small Marginal Information

Formalizes the remaining Section 6 results (`consequences.tex`) of Iyer and Rao (arXiv:2312.03076):

* `claim_R_dense_in_S` (`claim:R-dense-in-S`, `consequences.tex:153-235`): bounded-round
  per-message density ratio bound on `setTRounds`.
* `lemma_pinsker_expect_adv` (`eqn:pinskerbound-1`, `eqn:expectadbound`,
  `consequences.tex:279-319`): Pinsker $\ell_1$ bound on message distributions and expected
  advantage lower bound.
* `lemma_mext_log_ratio_adv` (`eq:mext-log-ratio-bound`, `eq:mext-adbound`,
  `consequences.tex:322-344`): external marginal information KL and expected advantage bounds.
* `claim_E_abs_log_mext`: upper bound on $\mathbb{E}_q[\max(0, \log_2(p(m \mid xy) / p(m)))]$
  used in the external-information Markov tail bound (`external-info.tex`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section ConsequencesKL

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### Expected advantage lower bound from marginal and external marginal information -/

/-- Jensen inequality for `Real.logb 2` over a finite PMF:
`∑ a, (μ a).toReal * Real.logb 2 (g a) ≤ Real.logb 2 (∑ a, (μ a).toReal * g a)` whenever
`g a > 0` on `μ.support`. -/
theorem sum_mul_logb_le_logb_sum {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ)
    (hg : ∀ a ∈ μ.support, 0 < g a) :
    ∑ a : α, (μ a).toReal * Real.logb 2 (g a) ≤ Real.logb 2 (∑ a : α, (μ a).toReal * g a) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_pos : 0 < ∑ a : α, (μ a).toReal * g a := by
    obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
    have hpos : 0 < (μ a₀).toReal * g a₀ :=
      mul_pos ((pmf_toReal_pos_iff μ a₀).mpr ha₀) (hg a₀ ha₀)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun a => (μ a).toReal * g a)
      (fun a _ => by
        by_cases ha : a ∈ μ.support
        · exact (mul_pos ((pmf_toReal_pos_iff μ a).mpr ha) (hg a ha)).le
        · rw [(μ.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul])
      (Finset.mem_univ a₀))
  have hconc : ∑ a : α, (μ a).toReal * Real.log (g a) ≤
      Real.log (∑ a : α, (μ a).toReal * g a) := by
    -- By `Real.log_le_sub_one_of_pos`, `log(g a / S) ≤ g a / S - 1`.
    set S := ∑ a : α, (μ a).toReal * g a
    have hstep : ∑ a : α, (μ a).toReal * Real.log (g a / S) ≤ 0 := by
      calc
        (∑ a : α, (μ a).toReal * Real.log (g a / S)) ≤
            ∑ a : α, (μ a).toReal * (g a / S - 1) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : a ∈ μ.support
          · exact mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (hg a ha) hsum_pos)) ENNReal.toReal_nonneg
          · rw [(μ.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]
        _ = (∑ a : α, (μ a).toReal * g a) / S - ∑ a : α, (μ a).toReal := by
          simp_rw [mul_sub, mul_one, ← mul_div_assoc]
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = 0 := by rw [div_self hsum_pos.ne', PMF.sum_toReal, sub_self]
    have hsplit : ∑ a : α, (μ a).toReal * Real.log (g a / S) =
        (∑ a : α, (μ a).toReal * Real.log (g a)) - Real.log S := by
      calc
        (∑ a : α, (μ a).toReal * Real.log (g a / S)) =
            ∑ a : α, ((μ a).toReal * Real.log (g a) - (μ a).toReal * Real.log S) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∈ μ.support
          · rw [Real.log_div (hg a ha).ne' hsum_pos.ne', mul_sub]
          · rw [(μ.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul,
              sub_zero]
        _ = (∑ a : α, (μ a).toReal * Real.log (g a)) -
            (∑ a : α, (μ a).toReal) * Real.log S := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = (∑ a : α, (μ a).toReal * Real.log (g a)) - Real.log S := by
          rw [PMF.sum_toReal, one_mul]
    linarith
  have h1 : (∑ a : α, (μ a).toReal * Real.logb 2 (g a)) =
      (∑ a : α, (μ a).toReal * Real.log (g a)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by rw [Real.logb, mul_div_assoc]
  rw [h1, Real.logb]
  exact div_le_div_of_nonneg_right hconc hlog2.le

private lemma sum_q_I_kl_nonneg {M : Type*} [Fintype M] {I : ℝ} (hI : 0 ≤ I)
    {q p : PMF (X × Y × M)} (hsupp : q.support ⊆ p.support) :
    0 ≤ ∑ t : X × Y × M, (q t).toReal * (I * Real.logb 2 ((q t).toReal / (p t).toReal)) := by
  have hrew : (∑ t : X × Y × M, (q t).toReal * (I * Real.logb 2 ((q t).toReal / (p t).toReal))) =
      I * ∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  rw [hrew]; exact mul_nonneg hI (klDivBits_nonneg hsupp)

private lemma sum_q_neg_adv_nonneg {M : Type*} [Fintype M] {I : ℝ} (hI : 0 ≤ I)
    (q : PMF (X × Y × M)) (f : X → Y → Bool) :
    0 ≤ ∑ t : X × Y × M, (q t).toReal *
      ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) := by
  refine Finset.sum_nonneg fun ⟨x, y, m⟩ _ => ?_
  by_cases hmem : (x, y, m) ∈ q.support
  · exact mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg_of_nonpos_of_nonpos (by simp_rw [deltaConst_eq_val]; linarith)
        (Real.logb_nonpos (by norm_num) (abs_nonneg _) (abs_condAdv_le_one q f m)))
  · rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero, zero_mul]

private lemma extMarginalInfoDist_expect_le {M : Type*} [Fintype M] {I Mval : ℝ}
    {q p : PMF (X × Y × M)} {f : X → Y → Bool}
    (hM : extMarginalInfoDist I q p f ≤ (Mval : EReal)) :
    (∑ t : X × Y × M, (q t).toReal *
      Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / (margXY p (t.1, t.2.1)).toReal)) +
    (∑ t : X × Y × M, (q t).toReal * (I * Real.logb 2 ((q t).toReal / (p t).toReal))) +
    (∑ t : X × Y × M, (q t).toReal *
      ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|)) ≤ Mval := by
  have hpt := extMarginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  have hall : ∑ t : X × Y × M, (q t).toReal *
      (Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / (margXY p (t.1, t.2.1)).toReal) +
       I * Real.logb 2 ((q t).toReal / (p t).toReal) +
       (-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) ≤ Mval := by
    calc
      _ ≤ ∑ t : X × Y × M, (q t).toReal * Mval := by
        refine Finset.sum_le_sum fun ⟨x, y, m⟩ _ => ?_
        by_cases hmem : (x, y, m) ∈ q.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          obtain ⟨_, ha0, hlog⟩ := hpt x y m hmem
          have hpos := marg_pos_of_mem_support hmem
          have hpm := marg_pos_of_mem_support (hsupp hmem)
          have hc1 : 0 < condXYGivenM q x y m / (margXY p (x, y)).toReal :=
            div_pos (div_pos hpos.1 hpos.2.2.2.2.1) hpm.2.1
          have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
          have hc4 : 0 < |condAdv q f m| := abs_pos.mpr ha0
          rw [← Real.logb_rpow_eq_mul_logb_of_pos hc3, ← Real.logb_rpow_eq_mul_logb_of_pos hc4,
            ← Real.logb_mul (by positivity) (by positivity),
            ← Real.logb_mul (by positivity) (by positivity)]
          exact hlog
        · rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero, zero_mul, zero_mul]
      _ = Mval := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  simpa only [mul_add, Finset.sum_add_distrib] using hall

/-- **Equation (`eqn:expectadbound`, `consequences.tex:282`)**:
If `marginalInfoDist I q p f ≤ Mval` with `I > 0`, then
`2 ^ (-deltaConst * Mval / (12 * I)) ≤ ∑ t, (q t).toReal * |condAdv q f t.2.2|`. -/
theorem expect_adv_ge_of_marginalInfoDist {M : Type*} [Fintype M] {I Mval : ℝ} (hI : 0 < I)
    {q p : PMF (X × Y × M)} {f : X → Y → Bool}
    (hM : marginalInfoDist I q p f ≤ (Mval : EReal)) :
    (2 : ℝ) ^ (-deltaConst * Mval / (12 * I)) ≤
      ∑ t : X × Y × M, (q t).toReal * |condAdv q f t.2.2| := by
  have hpt := marginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  have h1 := sum_q_logb_condXGivenYM_nonneg hsupp
  have h2 := sum_q_logb_condYGivenXM_nonneg hsupp
  have hI3 := sum_q_I_kl_nonneg hI.le hsupp
  have hsum_le : ∑ t : X × Y × M, (q t).toReal *
      ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) ≤ Mval := by
    have hall : ∑ t : X × Y × M, (q t).toReal *
        (Real.logb 2 (condXGivenYM q t.1 t.2.1 t.2.2 / condXGivenY (margXY p) t.1 t.2.1) +
         Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / condYGivenX (margXY p) t.1 t.2.1) +
         I * Real.logb 2 ((q t).toReal / (p t).toReal) +
         (-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) ≤ Mval := by
      calc
        _ ≤ ∑ t : X × Y × M, (q t).toReal * Mval := by
          refine Finset.sum_le_sum fun ⟨x, y, m⟩ _ => ?_
          by_cases hmem : (x, y, m) ∈ q.support
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            obtain ⟨_, ha0, hlog⟩ := hpt x y m hmem
            have hpos := marg_pos_of_mem_support hmem
            have hpm := marg_pos_of_mem_support (hsupp hmem)
            have hmy : ((margXY p).map Prod.snd y).toReal = (margY p y).toReal := by
              simp [margXY_eq_map, margY_eq_map, PMF.map_comp, Function.comp_def]
            have hmx : ((margXY p).map Prod.fst x).toReal = (margX p x).toReal := by
              simp [margXY_eq_map, margX_eq_map, PMF.map_comp, Function.comp_def]
            have hc1 : 0 < condXGivenYM q x y m / condXGivenY (margXY p) x y :=
              div_pos (div_pos hpos.1 hpos.2.2.2.2.2.2) (div_pos hpm.2.1 (hmy ▸ hpm.2.2.2.1))
            have hc2 : 0 < condYGivenXM q x y m / condYGivenX (margXY p) x y :=
              div_pos (div_pos hpos.1 hpos.2.2.2.2.2.1) (div_pos hpm.2.1 (hmx ▸ hpm.2.2.1))
            have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
            have hc4 : 0 < |condAdv q f m| := abs_pos.mpr ha0
            rw [← Real.logb_rpow_eq_mul_logb_of_pos hc3, ← Real.logb_rpow_eq_mul_logb_of_pos hc4,
              ← Real.logb_mul (by positivity) (by positivity),
              ← Real.logb_mul (by positivity) (by positivity),
              ← Real.logb_mul (by positivity) (by positivity)]
            exact hlog
          · rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero, zero_mul, zero_mul]
        _ = Mval := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    simp_rw [mul_add, Finset.sum_add_distrib] at hall
    linarith
  have hlog_ge : -deltaConst * Mval / (12 * I) ≤
      ∑ t : X × Y × M, (q t).toReal * Real.logb 2 |condAdv q f t.2.2| := by
    have hfact : (∑ t : X × Y × M, (q t).toReal *
        ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|)) =
        (-12 * I / deltaConst) *
          ∑ t : X × Y × M, (q t).toReal * Real.logb 2 |condAdv q f t.2.2| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hfact] at hsum_le
    have hneg_pos : 0 < 12 * I / deltaConst := by simp_rw [deltaConst_eq_val]; positivity
    have h1' : -(12 * I / deltaConst) *
        (∑ t : X × Y × M, (q t).toReal * Real.logb 2 |condAdv q f t.2.2|) ≤ Mval := by
      have : (-12 * I / deltaConst) = -(12 * I / deltaConst) := by ring
      rw [this] at hsum_le
      exact hsum_le
    have h2' : -Mval ≤ (12 * I / deltaConst) *
        (∑ t : X × Y × M, (q t).toReal * Real.logb 2 |condAdv q f t.2.2|) := by linarith
    have h3' := (div_le_iff₀ hneg_pos).mpr (by linarith :
      (-Mval) ≤ (∑ t : X × Y × M, (q t).toReal * Real.logb 2 |condAdv q f t.2.2|) *
        (12 * I / deltaConst))
    have hsimp : -Mval / (12 * I / deltaConst) = -deltaConst * Mval / (12 * I) := by
      simp_rw [deltaConst_eq_val]; field_simp
    linarith
  have hjensen := sum_mul_logb_le_logb_sum q (fun t => |condAdv q f t.2.2|)
    (fun ⟨x, y, m⟩ h => abs_pos.mpr (hpt x y m h).2.1)
  have hsum_pos : 0 < ∑ t : X × Y × M, (q t).toReal * |condAdv q f t.2.2| := by
    obtain ⟨⟨x₀, y₀, m₀⟩, h₀⟩ := q.support_nonempty
    exact lt_of_lt_of_le (mul_pos ((pmf_toReal_pos_iff q _).mpr h₀)
      (abs_pos.mpr (hpt x₀ y₀ m₀ h₀).2.1))
      (Finset.single_le_sum (f := fun t : X × Y × M => (q t).toReal * |condAdv q f t.2.2|)
        (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (Finset.mem_univ _))
  exact (Real.le_logb_iff_rpow_le (by norm_num) hsum_pos).mp (hlog_ge.trans hjensen)

/-- **Equations (`eq:mext-log-ratio-bound`, `eq:mext-adbound`, `consequences.tex:322-344`)**:
If `extMarginalInfoDist I q p f ≤ Mval` with `I > 0`, then:
1. `∑ t, (q t).toReal * Real.logb 2 (p(m|xy) / p(m)) ≤ Mval`,
2. `2 ^ (-deltaConst * Mval / (12 * I)) ≤ ∑ t, (q t).toReal * |condAdv q f t.2.2|`. -/
theorem lemma_mext_log_ratio_adv {M : Type*} [Fintype M] {I Mval : ℝ} (hI : 0 < I)
    {q p : PMF (X × Y × M)} {f : X → Y → Bool}
    (hM : extMarginalInfoDist I q p f ≤ (Mval : EReal)) :
    (∑ t : X × Y × M, (q t).toReal *
      Real.logb 2 (((p t).toReal / (margXY p (t.1, t.2.1)).toReal) / (margM p t.2.2).toReal)) ≤
        Mval ∧
    (2 : ℝ) ^ (-deltaConst * Mval / (12 * I)) ≤
      ∑ t : X × Y × M, (q t).toReal * |condAdv q f t.2.2| := by
  have hpt := extMarginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  have h1 := sum_q_logb_condXYGivenM_nonneg hsupp
  have hall := extMarginalInfoDist_expect_le hM
  have hI3 := sum_q_I_kl_nonneg hI.le hsupp
  have h4 := sum_q_neg_adv_nonneg hI.le q f
  have hcond_le : ∑ t : X × Y × M, (q t).toReal *
      Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / (margXY p (t.1, t.2.1)).toReal) ≤ Mval := by
    linarith
  -- (1) Split `q(xy|m)/p(xy) = (q(xy|m)/p(xy|m)) * (p(m|xy)/p(m))` and drop the KL term ≥ 0!
  have hpart1 : (∑ t : X × Y × M, (q t).toReal *
      Real.logb 2 (((p t).toReal / (margXY p (t.1, t.2.1)).toReal) / (margM p t.2.2).toReal)) ≤
        Mval := by
    have hkl_cond : 0 ≤ ∑ t : X × Y × M, (q t).toReal *
        Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / condXYGivenM p t.1 t.2.1 t.2.2) := by
      -- Group by `m` and apply `klDivBits_nonneg` to `q(·|m)` and `p(·|m)`.
      classical
      have hrew : (∑ t : X × Y × M, (q t).toReal *
          Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / condXYGivenM p t.1 t.2.1 t.2.2)) =
          ∑ m : M, (margM q m).toReal * ∑ xy : X × Y, condXYGivenM q xy.1 xy.2 m *
            Real.logb 2 (condXYGivenM q xy.1 xy.2 m / condXYGivenM p xy.1 xy.2 m) := by
        rw [Fintype.sum_prod_type]
        conv_lhs => arg 2; ext x; rw [Fintype.sum_prod_type]
        calc
          _ = ∑ x : X, ∑ m : M, ∑ y : Y, (q (x, y, m)).toReal *
              Real.logb 2 (condXYGivenM q x y m / condXYGivenM p x y m) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ m : M, ∑ x : X, ∑ y : Y, (q (x, y, m)).toReal *
              Real.logb 2 (condXYGivenM q x y m / condXYGivenM p x y m) := Finset.sum_comm
          _ = ∑ m : M, (margM q m).toReal * ∑ xy : X × Y, condXYGivenM q xy.1 xy.2 m *
              Real.logb 2 (condXYGivenM q xy.1 xy.2 m / condXYGivenM p xy.1 xy.2 m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hm : (margM q m).toReal = 0
            · have hq0 : (q (x, y, m)).toReal = 0 := by
                by_contra hne
                have hmem : (x, y, m) ∈ q.support :=
                  (pmf_toReal_pos_iff q _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))
                linarith [(marg_pos_of_mem_support hmem).2.2.2.2.1]
              simp [hm, hq0]
            · simp_rw [condXYGivenM_eq_div]; rw [← mul_assoc, mul_div_cancel₀ _ hm]
      rw [hrew]
      refine Finset.sum_nonneg fun m _ => ?_
      by_cases hm : (margM q m).toReal = 0
      · simp [hm]
      · refine mul_nonneg ENNReal.toReal_nonneg ?_
        have hex : ∃ xy : X × Y, (xy.1, xy.2, m) ∈ q.support := by
          by_contra hall; push Not at hall
          have : (margM q m).toReal = 0 := by
            rw [margM_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
            refine Finset.sum_eq_zero fun t _ => ?_
            split_ifs with ht
            · have h0 : q t = 0 := (q.apply_eq_zero_iff t).mpr (by
                rcases t with ⟨x', y', m'⟩; dsimp only at ht; subst ht; exact hall (x', y'))
              simp [h0]
            · simp
          exact hm this
        obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hex
        have hpm_pos : 0 < (margM p m).toReal := (marg_pos_of_mem_support (hsupp hxy₀)).2.2.2.2.1
        have ha_sum : ∑ xy : X × Y, ENNReal.ofReal (condXYGivenM q xy.1 xy.2 m) = 1 := by
          have hreal : ∑ xy : X × Y, condXYGivenM q xy.1 xy.2 m = 1 := by
            simp_rw [condXYGivenM_eq_div]; rw [← Finset.sum_div, div_eq_one_iff_eq hm]
            rw [margM_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single m]
            · simp
            · intro m' _ hm'; simp [hm'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          calc
            ∑ xy : X × Y, ENNReal.ofReal (condXYGivenM q xy.1 xy.2 m)
              = ENNReal.ofReal (∑ xy : X × Y, condXYGivenM q xy.1 xy.2 m) :=
                (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
                  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
            _ = 1 := by rw [hreal, ENNReal.ofReal_one]
        have hb_sum : ∑ xy : X × Y, ENNReal.ofReal (condXYGivenM p xy.1 xy.2 m) = 1 := by
          have hreal : ∑ xy : X × Y, condXYGivenM p xy.1 xy.2 m = 1 := by
            simp_rw [condXYGivenM_eq_div]; rw [← Finset.sum_div, div_eq_one_iff_eq hpm_pos.ne']
            rw [margM_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single m]
            · simp
            · intro m' _ hm'; simp [hm'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          calc
            ∑ xy : X × Y, ENNReal.ofReal (condXYGivenM p xy.1 xy.2 m)
              = ENNReal.ofReal (∑ xy : X × Y, condXYGivenM p xy.1 xy.2 m) :=
                (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
                  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
            _ = 1 := by rw [hreal, ENNReal.ofReal_one]
        let a : PMF (X × Y) :=
          PMF.ofFintype (fun xy => ENNReal.ofReal (condXYGivenM q xy.1 xy.2 m)) ha_sum
        let b : PMF (X × Y) :=
          PMF.ofFintype (fun xy => ENNReal.ofReal (condXYGivenM p xy.1 xy.2 m)) hb_sum
        have ha_tr : ∀ xy, (a xy).toReal = condXYGivenM q xy.1 xy.2 m := fun xy =>
          ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have hb_tr : ∀ xy, (b xy).toReal = condXYGivenM p xy.1 xy.2 m := fun xy =>
          ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have hkl : 0 ≤ klDivBits a b := by
          refine klDivBits_nonneg fun xy hxy => ?_
          have hax : 0 < (a xy).toReal := (pmf_toReal_pos_iff a xy).mpr hxy
          rw [ha_tr] at hax
          have hqx : 0 < (q (xy.1, xy.2, m)).toReal := by
            simp_rw [condXYGivenM_eq_div] at hax
            exact ((div_pos_iff.mp hax).resolve_right fun ⟨_, hneg⟩ =>
              not_lt_of_ge ENNReal.toReal_nonneg hneg).1
          have hpx := hsupp ((pmf_toReal_pos_iff q _).mp hqx)
          rw [← pmf_toReal_pos_iff, hb_tr]
          exact div_pos (marg_pos_of_mem_support hpx).1 hpm_pos
        simpa [klDivBits_eq_sum, ha_tr, hb_tr] using hkl
    have hsplit_eq :
        (∑ t : X × Y × M, (q t).toReal *
          Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / (margXY p (t.1, t.2.1)).toReal)) =
        (∑ t : X × Y × M, (q t).toReal *
          Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / condXYGivenM p t.1 t.2.1 t.2.2)) +
        (∑ t : X × Y × M, (q t).toReal *
          Real.logb 2 (((p t).toReal / (margXY p (t.1,
            t.2.1)).toReal) / (margM p t.2.2).toReal)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨x, y, m⟩ _ => ?_
      by_cases hmem : (x, y, m) ∈ q.support
      · rw [← mul_add]
        congr 1
        have hpos := marg_pos_of_mem_support hmem
        have hpm := marg_pos_of_mem_support (hsupp hmem)
        have ha : 0 < condXYGivenM q x y m / condXYGivenM p x y m :=
          div_pos (div_pos hpos.1 hpos.2.2.2.2.1) (div_pos hpm.1 hpm.2.2.2.2.1)
        have hb : 0 < ((p (x, y, m)).toReal / (margXY p (x, y)).toReal) / (margM p m).toReal :=
          div_pos (div_pos hpm.1 hpm.2.1) hpm.2.2.2.2.1
        rw [← Real.logb_mul ha.ne' hb.ne']
        congr 1
        simp_rw [condXYGivenM_eq_div]
        have h1' : (p (x, y, m)).toReal ≠ 0 := hpm.1.ne'
        have h2' : (margM p m).toReal ≠ 0 := hpm.2.2.2.2.1.ne'
        have h3' : (margXY p (x, y)).toReal ≠ 0 := hpm.2.1.ne'
        have h4' : (margM q m).toReal ≠ 0 := hpos.2.2.2.2.1.ne'
        field_simp
      · rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul,
          add_zero]
    linarith
  -- (2) Expected advantage bound.
  have hpart2 : (2 : ℝ) ^ (-deltaConst * Mval / (12 * I)) ≤
      ∑ t : X × Y × M, (q t).toReal * |condAdv q f t.2.2| := by
    have hlog_ge : -deltaConst * Mval / (12 * I) ≤
        ∑ t : X × Y × M, (q t).toReal * Real.logb 2 |condAdv q f t.2.2| := by
      have hfact : (∑ t : X × Y × M, (q t).toReal *
          ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|)) =
          (-12 * I / deltaConst) *
            ∑ t : X × Y × M, (q t).toReal * Real.logb 2 |condAdv q f t.2.2| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      have hsum_le : -(12 * I / deltaConst) *
          (∑ t : X × Y × M, (q t).toReal * Real.logb 2 |condAdv q f t.2.2|) ≤ Mval := by
        have hle : ∑ t : X × Y × M, (q t).toReal *
            ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) ≤ Mval := by linarith
        rw [hfact] at hle
        have hneg : (-12 * I / deltaConst) = -(12 * I / deltaConst) := by ring
        rw [hneg] at hle
        exact hle
      have hneg_pos : 0 < 12 * I / deltaConst := by simp_rw [deltaConst_eq_val]; positivity
      have h3' := (div_le_iff₀ hneg_pos).mpr (by linarith :
        (-Mval) ≤ (∑ t : X × Y × M, (q t).toReal * Real.logb 2 |condAdv q f t.2.2|) *
          (12 * I / deltaConst))
      have hsimp : -Mval / (12 * I / deltaConst) = -deltaConst * Mval / (12 * I) := by
        simp_rw [deltaConst_eq_val]; field_simp
      linarith
    have hjensen := sum_mul_logb_le_logb_sum q (fun t => |condAdv q f t.2.2|)
      (fun ⟨x, y, m⟩ h => abs_pos.mpr (hpt x y m h).2.1)
    have hsum_pos : 0 < ∑ t : X × Y × M, (q t).toReal * |condAdv q f t.2.2| := by
      obtain ⟨⟨x₀, y₀, m₀⟩, h₀⟩ := q.support_nonempty
      exact lt_of_lt_of_le (mul_pos ((pmf_toReal_pos_iff q _).mpr h₀)
        (abs_pos.mpr (hpt x₀ y₀ m₀ h₀).2.1))
        (Finset.single_le_sum (f := fun t : X × Y × M => (q t).toReal * |condAdv q f t.2.2|)
          (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (Finset.mem_univ _))
    exact (Real.le_logb_iff_rpow_le (by norm_num) hsum_pos).mp (hlog_ge.trans hjensen)
  exact ⟨hpart1, hpart2⟩

/-- Upper bound on `E_q[max 0 (log₂(p(m|xy) / p(m)))]` used for the Markov tail bound on
`log₂(p(m|xy) / p(m))` in `SimExternal.lean` (`external-info.tex:217-222`).
Uses `E_q[max 0 (-log₂(p(m|xy)/p(m)))] ≤ E_q[max 0 (log₂(q(xym)/(p(xy)*p(m))))]` and
`x * max 0 (log₂(b / a)) ≤ ...` (wait: `∑ q log₂(q/p̃) ≥ 0` and for `u ≥ 0`, `max 0 (-log₂ u) ≤
(2 / (e * ln 2))`... actually even simpler: `max 0 (log₂(1/u)) * q = q * log₂(1/u)` on `{u < 1}`,
and `∑_{t : a(t) < b(t)} a(t) * log₂(b(t)/a(t)) ≤ 1 / (Real.log 2 * Real.exp 1) ≤ 1`!). -/
theorem claim_E_abs_log_mext {M : Type*} [Fintype M] {I Mval : ℝ} (hI : 1 ≤ I)
    {q p : PMF (X × Y × M)} {f : X → Y → Bool}
    (hM : extMarginalInfoDist I q p f ≤ (Mval : EReal)) :
    (∑ t : X × Y × M, (q t).toReal *
      max 0 (Real.logb 2 (((p t).toReal / (margXY p (t.1, t.2.1)).toReal) /
        (margM p t.2.2).toReal))) ≤ Mval + Mval / I + 2 := by
  classical
  have hI_pos : 0 < I := by linarith
  have hpt := extMarginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  -- Construct `p̃(x, y, m) = margXY p (x, y) * margM p m`.
  let ptilde : PMF (X × Y × M) :=
    ((margXY p).bind fun xy => (margM p).map (xy, ·)).map fun u => (u.1.1, u.1.2, u.2)
  have hptilde_apply : ∀ x y m, (ptilde (x, y, m)).toReal =
      (margXY p (x, y)).toReal * (margM p m).toReal := by
    intro x y m
    dsimp only [ptilde]
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ((x, y), m)]
    · simp only [↓reduceIte, Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
    · intro u _ hu
      have hne : (x, y, m) ≠ (u.1.1, u.1.2, u.2) := by
        intro h; apply hu; rcases u with ⟨⟨x', y'⟩, m'⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hneg_kl_le1 : ∀ (a b : PMF (X × Y × M)),
      ∑ x : X × Y × M, (a x).toReal * max 0 (Real.logb 2 ((b x).toReal / (a x).toReal)) ≤ 1 := by
    intro a b
    have he_log2 : 1 ≤ Real.exp 1 * Real.log 2 := by
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have h1 : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        have h2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have h3 := Real.log_lt_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at h3
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    calc
      (∑ x : X × Y × M, (a x).toReal * max 0 (Real.logb 2 ((b x).toReal / (a x).toReal))) ≤
          ∑ x : X × Y × M, (b x).toReal / (Real.exp 1 * Real.log 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases ha : (a x).toReal = 0
        · simp only [ha, zero_mul]; positivity
        · have hapos : 0 < (a x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha)
          by_cases hba : (b x).toReal ≤ (a x).toReal
          · have hlog_le : Real.logb 2 ((b x).toReal / (a x).toReal) ≤ 0 :=
              Real.logb_nonpos (by norm_num) (div_nonneg ENNReal.toReal_nonneg hapos.le)
                ((div_le_one hapos).mpr hba)
            rw [max_eq_left hlog_le, mul_zero]; positivity
          · push Not at hba
            have hbpos : 0 < (b x).toReal := lt_trans hapos hba
            have hlog_pos : 0 ≤ Real.logb 2 ((b x).toReal / (a x).toReal) :=
              Real.logb_nonneg (by norm_num) ((one_le_div hapos).mpr hba.le)
            rw [max_eq_right hlog_pos, Real.logb]
            have hlog_u : Real.log ((b x).toReal / (a x).toReal) ≤
                ((b x).toReal / (a x).toReal) / Real.exp 1 := by
              have h1 := Real.log_le_sub_one_of_pos
                (div_pos (div_pos hbpos hapos) (Real.exp_pos 1))
              rw [Real.log_div (div_pos hbpos hapos).ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
              linarith
            have hmul := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hlog_u (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
              hapos.le
            have heq : (a x).toReal * (((b x).toReal / (a x).toReal) / Real.exp 1 / Real.log 2) =
                (b x).toReal / (Real.exp 1 * Real.log 2) := by field_simp
            linarith
      _ = (∑ x : X × Y × M, (b x).toReal) / (Real.exp 1 * Real.log 2) := by rw [← Finset.sum_div]
      _ = 1 / (Real.exp 1 * Real.log 2) := by rw [PMF.sum_toReal]
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact he_log2
  -- Now bound `E_q[max 0 (log₂(p/p̃))] ≤ E_q[max 0 (log₂(q/p̃))] + E_q[max 0 (log₂(p/q))]`.
  have hsplit_max : ∀ t : X × Y × M, t ∈ q.support →
      max 0 (Real.logb 2 (((p t).toReal / (margXY p (t.1,
        t.2.1)).toReal) / (margM p t.2.2).toReal)) ≤
      Real.logb 2 ((q t).toReal / (ptilde t).toReal) +
      max 0 (Real.logb 2 ((ptilde t).toReal / (q t).toReal)) +
      max 0 (Real.logb 2 ((p t).toReal / (q t).toReal)) := by
    intro ⟨x, y, m⟩ hmem
    have hpos := marg_pos_of_mem_support hmem
    have hpm := marg_pos_of_mem_support (hsupp hmem)
    have hpt_pos : 0 < (ptilde (x, y, m)).toReal := by
      rw [hptilde_apply]; exact mul_pos hpm.2.1 hpm.2.2.2.2.1
    have heq_ratio : ((p (x, y, m)).toReal / (margXY p (x, y)).toReal) / (margM p m).toReal =
        ((q (x, y, m)).toReal / (ptilde (x, y, m)).toReal) * ((p (x, y, m)).toReal / (q (x, y,
          m)).toReal) := by
      rw [hptilde_apply]
      have h1 : (q (x, y, m)).toReal ≠ 0 := hpos.1.ne'
      have h2 : (margXY p (x, y)).toReal ≠ 0 := hpm.2.1.ne'
      have h3 : (margM p m).toReal ≠ 0 := hpm.2.2.2.2.1.ne'
      field_simp
    rw [heq_ratio, Real.logb_mul (div_pos hpos.1 hpt_pos).ne' (div_pos hpm.1 hpos.1).ne']
    have hneg_eq : Real.logb 2 ((ptilde (x, y, m)).toReal / (q (x, y, m)).toReal) =
        -Real.logb 2 ((q (x, y, m)).toReal / (ptilde (x, y, m)).toReal) := by
      rw [Real.logb_div hpt_pos.ne' hpos.1.ne', Real.logb_div hpos.1.ne' hpt_pos.ne']; ring
    rw [hneg_eq]
    have h1 := le_max_right 0 (Real.logb 2 ((q (x, y, m)).toReal / (ptilde (x, y, m)).toReal))
    have h2 := le_max_left 0 (-Real.logb 2 ((q (x, y, m)).toReal / (ptilde (x, y, m)).toReal))
    have h3 := le_max_right 0 (Real.logb 2 ((p (x, y, m)).toReal / (q (x, y, m)).toReal))
    have h4 := le_max_left 0 (Real.logb 2 ((p (x, y, m)).toReal / (q (x, y, m)).toReal))
    have h5 : Real.logb 2 ((q (x, y, m)).toReal / (ptilde (x, y, m)).toReal) +
        max 0 (-Real.logb 2 ((q (x, y, m)).toReal / (ptilde (x, y, m)).toReal)) =
        max 0 (Real.logb 2 ((q (x, y, m)).toReal / (ptilde (x, y, m)).toReal)) := by
      rcases le_or_gt 0 (Real.logb 2 ((q (x, y, m)).toReal / (ptilde (x, y, m)).toReal)) with h | h
      · rw [max_eq_left (by linarith), max_eq_right h, add_zero]
      · rw [max_eq_right (by linarith), max_eq_left h.le]; ring
    rw [h5]
    exact max_le (add_nonneg (le_max_left _ _) h4) (by linarith)
  have hE_q_ptilde : ∑ t : X × Y × M,
    (q t).toReal * Real.logb 2 ((q t).toReal / (ptilde t).toReal) ≤
      Mval + Mval / I := by
    have hkl_qp : ∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal) ≤
        Mval / I := by
      -- From `lemma_mext_log_ratio_adv` proof: `I * D(q||p) ≤ Mval`.
      have h1 := sum_q_logb_condXYGivenM_nonneg hsupp
      have h4 := sum_q_neg_adv_nonneg hI_pos.le q f
      have hall := extMarginalInfoDist_expect_le hM
      have hI_le : I * ∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal) ≤
        Mval := by
        have hrew : (∑ t : X × Y × M,
          (q t).toReal * (I * Real.logb 2 ((q t).toReal / (p t).toReal))) =
            I * ∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        linarith
      exact (le_div_iff₀ hI_pos).mpr (by linarith)
    have hlog_mext := (lemma_mext_log_ratio_adv hI_pos hM).1
    have hsum_eq : (∑ t : X × Y × M,
      (q t).toReal * Real.logb 2 ((q t).toReal / (ptilde t).toReal)) =
        (∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal)) +
        (∑ t : X × Y × M, (q t).toReal *
          Real.logb 2 (((p t).toReal / (margXY p (t.1,
            t.2.1)).toReal) / (margM p t.2.2).toReal)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨x, y, m⟩ _ => ?_
      by_cases hmem : (x, y, m) ∈ q.support
      · rw [← mul_add]; congr 1
        have hpos := marg_pos_of_mem_support hmem
        have hpm := marg_pos_of_mem_support (hsupp hmem)
        have hpt_pos : 0 < (ptilde (x, y, m)).toReal := by
          rw [hptilde_apply]; exact mul_pos hpm.2.1 hpm.2.2.2.2.1
        rw [← Real.logb_mul (div_pos hpos.1 hpm.1).ne'
          (div_pos (div_pos hpm.1 hpm.2.1) hpm.2.2.2.2.1).ne']
        congr 1; rw [hptilde_apply]
        have h1 : (p (x, y, m)).toReal ≠ 0 := hpm.1.ne'
        have h2 : (margXY p (x, y)).toReal ≠ 0 := hpm.2.1.ne'
        have h3 : (margM p m).toReal ≠ 0 := hpm.2.2.2.2.1.ne'
        field_simp
      · rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul,
          add_zero]
    linarith
  calc
    (∑ t : X × Y × M, (q t).toReal *
        max 0 (Real.logb 2 (((p t).toReal / (margXY p (t.1,
          t.2.1)).toReal) / (margM p t.2.2).toReal))) ≤
        ∑ t : X × Y × M, (q t).toReal *
          (Real.logb 2 ((q t).toReal / (ptilde t).toReal) +
           max 0 (Real.logb 2 ((ptilde t).toReal / (q t).toReal)) +
           max 0 (Real.logb 2 ((p t).toReal / (q t).toReal))) := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases hmem : t ∈ q.support
      · exact mul_le_mul_of_nonneg_left (hsplit_max t hmem) ENNReal.toReal_nonneg
      · rw [(q.apply_eq_zero_iff t).mpr hmem, ENNReal.toReal_zero, zero_mul, zero_mul]
    _ = (∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (ptilde t).toReal)) +
        (∑ t : X × Y × M, (q t).toReal * max 0 (Real.logb 2 ((ptilde t).toReal / (q t).toReal))) +
        (∑ t : X × Y × M, (q t).toReal * max 0 (Real.logb 2 ((p t).toReal / (q t).toReal))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ (Mval + Mval / I) + 1 + 1 := by
      linarith [hneg_kl_le1 q ptilde, hneg_kl_le1 q p]
    _ = Mval + Mval / I + 2 := by ring

end ConsequencesKL

end Papers.arxiv_2312_03076
