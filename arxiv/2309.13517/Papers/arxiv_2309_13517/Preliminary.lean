module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Lifting
   Theorems Meet Information Complexity: Known and New Lower Bounds of Set-disjointness",
   arXiv:2309.13517, https://arxiv.org/abs/2309.13517. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Data.Finset.Basic
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: entropy facts, convexity inequality, and Jensen–Shannon vs. Hellinger

This module formalizes Section 2 (`preliminary.tex`) and Appendix A Lemma `convexityinequality`
(`appendix.tex`) of `arXiv:2309.13517`, reusing `Cslib.Probability.PMF` for finite Shannon
entropy, conditional entropy, mutual information, conditional mutual information, and Hellinger
distance:

- Fact `fact: entropy` (`preliminary.tex:34-42`): conditional entropy inequality, chain rule
  (together with a counterexample `chain_rule_printed_counterexample` to the typographical variable
  swap `H(A, B) = H(B) + H(B | A)` printed at `preliminary.tex:38`), nonnegativity of mutual
  information, and `I(A : B) ≤ max (H(A)) (H(B))`.
- Lemma `convexityinequality` (`appendix.tex:13-18`): weighted ratio concavity inequality
  `(∑ y_j)⁻¹ * ∑ (y_j * x_j / (x_j + y_j)) ≤ (∑ x_j) / ∑ (x_j + y_j)`.
- Jensen–Shannon divergence lower bound by half the squared Hellinger distance
  (`jensenShannon_ge_half_hellingerSq`), used in the unconditional proof of Lemma `and_ic`.
-/

public section

namespace Papers.arxiv_2309_13517

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal

/-! ## Section 2: Entropy and mutual information (`preliminary.tex`) -/

section EntropyFacts

variable {α β Ω : Type*} [Finite α] [Finite β]

/-- Fact 2.3(1) (`preliminary.tex:37`): conditional entropy inequality `H(B | A) ≤ H(B)`. -/
theorem condEntropy_le_entropy (joint : PMF (α × β)) :
    conditionalEntropy joint ≤ entropy (joint.map Prod.snd) :=
  conditionalEntropy_le_entropy_map_snd joint

/-- Fact 2.3(2) (`preliminary.tex:38`, repaired variable order): chain rule for finite Shannon
entropy, `H(A, B) = H(A) + H(B | A) = H(B) + H(A | B)`. -/
theorem entropy_chain_rule (joint : PMF (α × β)) :
    entropy joint = entropy (joint.map Prod.fst) + conditionalEntropy joint ∧
      entropy joint = entropy (joint.map Prod.snd) + conditionalEntropy (joint.map Prod.swap) := by
  constructor
  · rw [conditionalEntropy]; ring
  · rw [conditionalEntropy, entropy_map_of_injective joint Prod.swap_injective, PMF.map_comp]
    have hfst : Prod.fst ∘ Prod.swap = (Prod.snd : α × β → β) := rfl
    rw [hfst]
    ring

/-- Witness showing that the swapped chain-rule formula `H(A, B) = H(B) + H(B | A)` printed in
`preliminary.tex:38` fails for a deterministic `A` and uniform binary `B` (`H(A, B) = 1`,
`H(B) + H(B | A) = 2`, `H(A) + H(A | B) = 0`). -/
theorem chain_rule_printed_counterexample :
    ∃ joint : PMF (Unit × Bool),
      entropy joint ≠ entropy (joint.map Prod.snd) + conditionalEntropy joint ∧
      entropy joint ≠ entropy (joint.map Prod.fst) + conditionalEntropy (joint.map Prod.swap) := by
  let joint : PMF (Unit × Bool) := (PMF.uniformOfFintype Bool).map ((), ·)
  have h1 : entropy joint = 1 := by
    rw [entropy_map_of_injective _ (Prod.mk_right_injective ()), entropy_uniform]
    norm_num
  have hfst : entropy (joint.map Prod.fst) = 0 := by
    have : joint.map Prod.fst = PMF.pure () := by
      simp only [joint, PMF.map_comp]
      exact PMF.map_const (PMF.uniformOfFintype Bool) ()
    rw [this, entropy_pure]
  have hsnd : entropy (joint.map Prod.snd) = 1 := by
    have : joint.map Prod.snd = PMF.uniformOfFintype Bool := by
      simp only [joint, PMF.map_comp]
      exact PMF.map_id (PMF.uniformOfFintype Bool)
    rw [this, entropy_uniform]
    norm_num
  have hcond1 : conditionalEntropy joint = 1 := by
    rw [conditionalEntropy, h1, hfst, sub_zero]
  have hcond2 : conditionalEntropy (joint.map Prod.swap) = 0 := by
    rw [conditionalEntropy, entropy_map_of_injective joint Prod.swap_injective, h1, PMF.map_comp]
    have : Prod.fst ∘ Prod.swap = (Prod.snd : Unit × Bool → Bool) := rfl
    rw [this, hsnd, sub_self]
  refine ⟨joint, ?_, ?_⟩ <;> linarith

/-- Fact 2.3(3) (`preliminary.tex:39`): mutual information is nonnegative. -/
theorem mutualInfo_ge_zero (joint : PMF (α × β)) : 0 ≤ mutualInfo joint :=
  mutualInfo_nonneg joint

/-- Fact 2.3(4) (`preliminary.tex:40`): `I(A : B) ≤ max (H(A)) (H(B))`. -/
theorem mutualInfo_le_max_entropy (joint : PMF (α × β)) :
    mutualInfo joint ≤ max (entropy (joint.map Prod.fst)) (entropy (joint.map Prod.snd)) :=
  (mutualInfo_le_entropy_map_fst joint).trans (le_max_left _ _)

end EntropyFacts

/-! ## Appendix A: Convexity inequality (`appendix.tex:13-18`) -/

/-- Lemma `convexityinequality` (`appendix.tex:13-18`, cited from Yang–Zhang 2022): for
nonnegative `x_j, y_j` with `∑ y_j > 0`,
`(∑ y_j)⁻¹ * ∑ (y_j * x_j / (x_j + y_j)) ≤ (∑ x_j) / ∑ (x_j + y_j)`. -/
theorem weighted_ratio_le_sum_ratio {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ j ∈ s, 0 ≤ x j) (hy : ∀ j ∈ s, 0 ≤ y j) (hypos : 0 < ∑ j ∈ s, y j) :
    (∑ j ∈ s, y j)⁻¹ * (∑ j ∈ s, (y j * x j) / (x j + y j)) ≤
      (∑ j ∈ s, x j) / (∑ j ∈ s, (x j + y j)) := by
  classical
  set Y := ∑ j ∈ s, y j
  set X := ∑ j ∈ s, x j
  have hX : 0 ≤ X := Finset.sum_nonneg hx
  have hXY : 0 < X + Y := by linarith
  have hsum_xy : ∑ j ∈ s, (x j + y j) = X + Y := Finset.sum_add_distrib
  rw [hsum_xy]
  -- By Cauchy–Schwarz (Titu's lemma), `(∑ y_j)^2 ≤ (∑ y_j^2 / (x_j + y_j)) * ∑ (x_j + y_j)`.
  let u : ι → ℝ := fun j ↦ if x j + y j = 0 then 0 else y j / Real.sqrt (x j + y j)
  let v : ι → ℝ := fun j ↦ Real.sqrt (x j + y j)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s u v
  have huv : ∑ j ∈ s, u j * v j = Y := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [u, v]
    by_cases h0 : x j + y j = 0
    · have hy0 : y j = 0 := by linarith [hx j hj, hy j hj]
      simp [hy0]
    · have hpos : 0 < x j + y j := lt_of_le_of_ne (by linarith [hx j hj, hy j hj]) (Ne.symm h0)
      rw [ite_eq_right h0, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hpos)]
  have hu2 : ∑ j ∈ s, u j ^ 2 = ∑ j ∈ s, (y j - (y j * x j) / (x j + y j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [u]
    by_cases h0 : x j + y j = 0
    · have hy0 : y j = 0 := by linarith [hx j hj, hy j hj]
      simp [hy0]
    · have hpos : 0 ≤ x j + y j := by linarith [hx j hj, hy j hj]
      rw [ite_eq_right h0, div_pow, Real.sq_sqrt hpos]
      field_simp [h0]
      ring
  have hv2 : ∑ j ∈ s, v j ^ 2 = X + Y := by
    rw [← hsum_xy]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact Real.sq_sqrt (by linarith [hx j hj, hy j hj])
  rw [huv, hu2, hv2, Finset.sum_sub_distrib] at hcs
  set S := ∑ j ∈ s, (y j * x j) / (x j + y j)
  -- `Y^2 ≤ (Y - S) * (X + Y)` rearranges to `S * (X + Y) ≤ X * Y`.
  have hS : S * (X + Y) ≤ X * Y := by nlinarith
  rw [inv_mul_eq_div, div_le_div_iff₀ hypos hXY]
  linarith

/-! ## Jensen–Shannon divergence and squared Hellinger distance -/

/-- The Jensen–Shannon divergence (in bits) between two finite distributions `p` and `q`,
defined as the mutual information `I(B : Z)` when `B ~ Unif(Bool)` selects `p` (`false`) or
`q` (`true`). -/
noncomputable def jensenShannon {α : Type*} [Finite α] (p q : PMF α) : ℝ :=
  mutualInfo ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·))

/-- Pointwise algebraic lower bound: for `p, q ≥ 0`,
`1/2 * (p * log₂ (2p/(p+q)) + q * log₂ (2q/(p+q))) ≥ 1/4 * (√p - √q)^2`
(using `Real.one_sub_inv_le_log_of_pos` and `log 2 ≤ 1`). -/
private theorem js_pointwise_ge_hellinger {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 / 4 ≤
      Real.negMulLog ((p + q) / 2) / Real.log 2 -
        (Real.negMulLog p + Real.negMulLog q) / (2 * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  rcases eq_or_lt_of_le hp with rfl | hp'
  · rcases eq_or_lt_of_le hq with rfl | hq'
    · simp
    · simp only [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hq, zero_add, Real.negMulLog_zero]
      have h1 : Real.negMulLog (q / 2) - Real.negMulLog q / 2 = q * Real.log 2 / 2 := by
        simp only [Real.negMulLog, Real.log_div hq'.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      have h2 : Real.negMulLog (q / 2) / Real.log 2 - Real.negMulLog q / (2 * Real.log 2) =
          q / 2 := by
        rw [show Real.negMulLog (q / 2) / Real.log 2 - Real.negMulLog q / (2 * Real.log 2) =
          (Real.negMulLog (q / 2) - Real.negMulLog q / 2) / Real.log 2 by ring, h1]
        field_simp [hlog2_pos.ne']
      linarith
  · rcases eq_or_lt_of_le hq with rfl | hq'
    · simp only [Real.sqrt_zero, sub_zero, Real.sq_sqrt hp, add_zero, Real.negMulLog_zero]
      have h1 : Real.negMulLog (p / 2) - Real.negMulLog p / 2 = p * Real.log 2 / 2 := by
        simp only [Real.negMulLog, Real.log_div hp'.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      have h2 : Real.negMulLog (p / 2) / Real.log 2 - Real.negMulLog p / (2 * Real.log 2) =
          p / 2 := by
        rw [show Real.negMulLog (p / 2) / Real.log 2 - Real.negMulLog p / (2 * Real.log 2) =
          (Real.negMulLog (p / 2) - Real.negMulLog p / 2) / Real.log 2 by ring, h1]
        field_simp [hlog2_pos.ne']
      linarith
    · -- Both `p > 0` and `q > 0`: normalize to `u = p / (p + q)`, `a = √u`, `b = √(1 - u)`.
      set m := (p + q) / 2
      have hm : 0 < m := by positivity
      have hpm : 0 < p / m := div_pos hp' hm
      have hqm : 0 < q / m := div_pos hq' hm
      have hrhs : Real.negMulLog m / Real.log 2 -
          (Real.negMulLog p + Real.negMulLog q) / (2 * Real.log 2) =
          (p * Real.log (p / m) + q * Real.log (q / m)) / (2 * Real.log 2) := by
        simp only [Real.negMulLog, Real.log_div hp'.ne' hm.ne', Real.log_div hq'.ne' hm.ne']
        have : m = (p + q) / 2 := rfl
        rw [this]
        ring
      rw [hrhs]
      -- Use `log (p / m) = 2 * log (√(p / m)) ≥ 2 * (1 - √(m / p))`
      -- via `Real.one_sub_inv_le_log_of_pos`.
      have hsp : 0 < Real.sqrt (p / m) := Real.sqrt_pos.mpr hpm
      have hsq : 0 < Real.sqrt (q / m) := Real.sqrt_pos.mpr hqm
      have hlp : 2 * (1 - (Real.sqrt (p / m))⁻¹) ≤ Real.log (p / m) := by
        have h1 := Real.one_sub_inv_le_log_of_pos hsp
        have h2 : Real.log (p / m) = 2 * Real.log (Real.sqrt (p / m)) := by
          conv_lhs => rw [← Real.sq_sqrt hpm.le]
          rw [Real.log_pow]; norm_num
        linarith
      have hlq : 2 * (1 - (Real.sqrt (q / m))⁻¹) ≤ Real.log (q / m) := by
        have h1 := Real.one_sub_inv_le_log_of_pos hsq
        have h2 : Real.log (q / m) = 2 * Real.log (Real.sqrt (q / m)) := by
          conv_lhs => rw [← Real.sq_sqrt hqm.le]
          rw [Real.log_pow]; norm_num
        linarith
      have hsp_eq : p * (Real.sqrt (p / m))⁻¹ = Real.sqrt m * Real.sqrt p := by
        rw [Real.sqrt_div hp, inv_div, ← mul_div_assoc, mul_comm p, mul_div_assoc,
          Real.div_sqrt]
      have hsq_eq : q * (Real.sqrt (q / m))⁻¹ = Real.sqrt m * Real.sqrt q := by
        rw [Real.sqrt_div hq, inv_div, ← mul_div_assoc, mul_comm q, mul_div_assoc,
          Real.div_sqrt]
      have hstep1 : 4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) ≤
          p * Real.log (p / m) + q * Real.log (q / m) := by
        have hp1 : p * (2 * (1 - (Real.sqrt (p / m))⁻¹)) ≤ p * Real.log (p / m) :=
          mul_le_mul_of_nonneg_left hlp hp
        have hq1 : q * (2 * (1 - (Real.sqrt (q / m))⁻¹)) ≤ q * Real.log (q / m) :=
          mul_le_mul_of_nonneg_left hlq hq
        have hsum_eq : p * (2 * (1 - (Real.sqrt (p / m))⁻¹)) +
            q * (2 * (1 - (Real.sqrt (q / m))⁻¹)) =
            4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) := by
          have : 4 * m = 2 * p + 2 * q := by simp only [m]; ring
          linarith [hsp_eq, hsq_eq]
        linarith
      have hsq_le : Real.sqrt p + Real.sqrt q ≤ 2 * Real.sqrt m := by
        have h1 : (Real.sqrt p + Real.sqrt q) ^ 2 ≤ (2 * Real.sqrt m) ^ 2 := by
          have h2 : (Real.sqrt p + Real.sqrt q) ^ 2 = p + q + 2 * (Real.sqrt p * Real.sqrt q) := by
            nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
          have h3 : (2 * Real.sqrt m) ^ 2 = 2 * (p + q) := by
            rw [mul_pow, Real.sq_sqrt hm.le]; simp only [m]; ring
          have h4 : 2 * (Real.sqrt p * Real.sqrt q) ≤ p + q := by
            nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q), Real.sq_sqrt hp, Real.sq_sqrt hq]
          linarith
        nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q, Real.sqrt_nonneg m]
      have hstep2 : (Real.sqrt p - Real.sqrt q) ^ 2 / 2 ≤
          4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) := by
        have hdiff_mul : (4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q)) *
            (4 * m + 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q)) =
            4 * m * (Real.sqrt p - Real.sqrt q) ^ 2 := by
          have h4m : 4 * m = 2 * (p + q) := by simp only [m]; ring
          have hsm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
          have hsp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
          have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
          calc (4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q)) *
                (4 * m + 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q))
              = 16 * m ^ 2 - 4 * Real.sqrt m ^ 2 * (Real.sqrt p + Real.sqrt q) ^ 2 := by ring
            _ = 4 * m * (4 * m - (Real.sqrt p + Real.sqrt q) ^ 2) := by rw [hsm]; ring
            _ = 4 * m * (2 * (Real.sqrt p ^ 2 + Real.sqrt q ^ 2) -
                (Real.sqrt p + Real.sqrt q) ^ 2) := by rw [h4m, hsp2, hsq2]
            _ = 4 * m * (Real.sqrt p - Real.sqrt q) ^ 2 := by ring
        have hpos_sum : 0 < 4 * m + 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) := by positivity
        have hle_8m : 4 * m + 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) ≤ 8 * m := by
          have := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ 2 * Real.sqrt m by positivity)
          nlinarith [Real.sq_sqrt hm.le]
        have hnonneg : 0 ≤ 4 * m - 2 * Real.sqrt m * (Real.sqrt p + Real.sqrt q) := by
          have := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ 2 * Real.sqrt m by positivity)
          nlinarith [Real.sq_sqrt hm.le]
        nlinarith [mul_le_mul_of_nonneg_left hle_8m hnonneg]
      have hnum : (Real.sqrt p - Real.sqrt q) ^ 2 / 2 ≤
          p * Real.log (p / m) + q * Real.log (q / m) := hstep2.trans hstep1
      have hdiv : ((Real.sqrt p - Real.sqrt q) ^ 2 / 2) / (2 * Real.log 2) ≤
          (p * Real.log (p / m) + q * Real.log (q / m)) / (2 * Real.log 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have hcmp : (Real.sqrt p - Real.sqrt q) ^ 2 / 4 ≤
          ((Real.sqrt p - Real.sqrt q) ^ 2 / 2) / (2 * Real.log 2) := by
        rw [div_div, show 2 * (2 * Real.log 2) = 4 * Real.log 2 by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      exact hcmp.trans hdiv

/-- Explicit entropy formula for Jensen–Shannon divergence:
`JS(p, q) = H((p + q) / 2) - (H(p) + H(q)) / 2`. -/
theorem jensenShannon_eq_entropy_sub {α : Type*} [Finite α] (p q : PMF α) :
    jensenShannon p q =
      entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) -
        (entropy p + entropy q) / 2 := by
  have hmix : ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·)).map Prod.snd =
      (PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p := by
    rw [PMF.map_bind]
    refine congrArg _ (funext fun b ↦ ?_)
    rw [PMF.map_comp]
    exact PMF.map_id (cond b q p)
  rw [jensenShannon, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hmix,
    conditionalEntropy_bind_pair]
  simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Bool.cond_true, Bool.cond_false]
  ring

/-- Jensen–Shannon divergence (in bits) is at least half the squared Hellinger distance:
`hellingerSq p q / 2 ≤ jensenShannon p q`. -/
theorem half_hellingerSq_le_jensenShannon {α : Type*} [Finite α] (p q : PMF α) :
    hellingerSq p q / 2 ≤ jensenShannon p q := by
  let _ := Fintype.ofFinite α
  have hjs := jensenShannon_eq_entropy_sub p q
  rw [hjs, hellingerSq_eq_sum, entropy_eq_sum, entropy_eq_sum, entropy_eq_sum]
  have hsum_eq :
      (∑ a : α, Real.negMulLog
          (((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) a).toReal) / Real.log 2 -
        ((∑ a : α, Real.negMulLog (p a).toReal) / Real.log 2 +
          (∑ a : α, Real.negMulLog (q a).toReal) / Real.log 2) / 2 =
        ∑ a : α, (Real.negMulLog (((p a).toReal + (q a).toReal) / 2) / Real.log 2 -
          (Real.negMulLog (p a).toReal + Real.negMulLog (q a).toReal) / (2 * Real.log 2)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib]
    have hpt (a : α) :
        (((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) a).toReal =
          ((p a).toReal + (q a).toReal) / 2 := by
      rw [bind_apply_toReal, Fintype.sum_bool]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, Bool.cond_true, Bool.cond_false]
      ring
    simp_rw [hpt]
    ring
  rw [hsum_eq, show (∑ a : α, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2) / 2 / 2 =
      ∑ a : α, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 / 4 by
    rw [← Finset.sum_div]; ring]
  exact Finset.sum_le_sum fun a _ ↦
    js_pointwise_ge_hellinger ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end Papers.arxiv_2309_13517
