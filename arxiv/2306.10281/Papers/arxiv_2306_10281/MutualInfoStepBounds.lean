module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10281.LevelTraceSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stepwise Conditional Mutual Information Bounds (Lemma 3.6, Parts 1--2)

This module formalizes under standard Lean axioms the analytic inequalities, trace-prefix
peeling and Markov conditioning factorization, and Parts 1 and 2 of Lemma 3.6 from Section 3.3
of *Approximate Model Counting: Is SAT Oracle
More Powerful than NP Oracle?* (`arXiv:2306.10281v1`).

## Main declarations

- `Papers.arxiv_2306_10281.stepConfigDist`, `Papers.arxiv_2306_10281.prefixMatchesFiber`,
  `Papers.arxiv_2306_10281.stepFiberJoint`,
  `Papers.arxiv_2306_10281.condFiberPMF_toMeasure_eq_sum_stepConfigDist`: single-step
  configuration transition distribution, fiber-compatibility predicate, and exact Markov
  conditioning decomposition of the conditional step-`i` fiber measure.
- `Papers.arxiv_2306_10281.fiber_mutualInfo_le_of_exists_regimeInd_true`: Lemma 3.6, Part 1,
  bounding $I(X; Z_i \mid W = w) \le 6 \log\log n + 6$ when some indicator $y_j = \mathrm{true}$.
- `Papers.arxiv_2306_10281.condMutualInfo_regimeInd_le`: Lemma 3.6, Part 2, bounding
  $I(X; Y_i \mid (Y_0, Z_0), \dots, (Y_{i-1}, Z_{i-1})) \le \log 2$.

## Source correspondence

Formalizes Section 3.3 (`mainfile.tex`, lines 664--702 and 773--835) of Diptarka Chakraborty,
Sourav Chakraborty, Gunjan Kumar, and Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle
More Powerful than NP Oracle?* (`arXiv:2306.10281v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2306_10281

private lemma measurableSingletonClass_option_boolFun (n : ℕ) :
    MeasurableSingletonClass (Option (Fin n → Bool)) := ⟨fun o ↦ by
  cases o with
  | none => exact Option.measurableSet_none
  | some x =>
    simpa only [Set.image_singleton] using
      Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)⟩

private lemma measurableSet_singleton_levelTrace {n q : ℕ} {L : Finset ℕ}
    (ω : ↥L × StepTrace n q) : MeasurableSet ({ω} : Set (↥L × StepTrace n q)) := by
  let _ := measurableSingletonClass_option_boolFun n; exact measurableSet_singleton ω

/-! ### 1. Analytic Inequalities for `n ≥ 16` -/

section AnalyticHelpers

private lemma two_lt_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) : (2 : ℝ) < Real.log (n : ℝ) := by
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
  linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) (by exact_mod_cast hn : (16 : ℝ) ≤ n)]

/-- For `16 ≤ n`, `1 < Real.log n`. -/
lemma one_lt_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) : (1 : ℝ) < Real.log (n : ℝ) :=
  lt_trans (by norm_num) (two_lt_log_of_sixteen_le hn)

/-- For `16 ≤ n`, `5 * Real.log (Real.log n) < (Real.log n) ^ 5`. -/
lemma five_mul_log_log_lt_log_pow_five {n : ℕ} (hn : 16 ≤ n) :
    5 * Real.log (Real.log (n : ℝ)) < (Real.log (n : ℝ)) ^ (5 : ℕ) := by
  set L : ℝ := Real.log (n : ℝ)
  have hL2 := two_lt_log_of_sixteen_le hn
  have hlog_step := Real.log_lt_sub_one_of_pos (by positivity : 0 < L) (by linarith)
  have hL4 : (16 : ℝ) < L ^ (4 : ℕ) := by nlinarith [show (4 : ℝ) < L ^ (2 : ℕ) by nlinarith]
  nlinarith

private lemma log_four_ceil_log_pow_five_add_two_le {n : ℕ} (hn : 16 ≤ n) :
    Real.log ((4 * Nat.ceil ((Real.log (n : ℝ)) ^ (5 : ℕ)) + 2 : ℕ) : ℝ) ≤
      6 * Real.log (Real.log (n : ℝ)) + 6 := by
  set L : ℝ := Real.log (n : ℝ)
  have hL1 := one_lt_log_of_sixteen_le hn
  have hL5_1 : (1 : ℝ) ≤ L ^ (5 : ℕ) := one_le_pow₀ hL1.le
  have hceil : (Nat.ceil (L ^ (5 : ℕ)) : ℝ) < L ^ (5 : ℕ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlog_le := Real.log_le_log (by positivity)
    (show ((4 * Nat.ceil (L ^ (5 : ℕ)) + 2 : ℕ) : ℝ) ≤ 10 * L ^ (5 : ℕ) by push_cast; linarith)
  rw [Real.log_mul (by norm_num) (pow_ne_zero 5 (by linarith)), Real.log_pow] at hlog_le
  have hpow : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
  have hlog10 : Real.log 10 ≤ 6 := by
    linarith [Real.log_le_log (by norm_num) (by norm_num : (10 : ℝ) ≤ 16), Real.log_two_lt_d9]
  have hL_nn : 0 ≤ Real.log L := (Real.log_pos hL1).le
  push_cast at hlog_le ⊢; linarith

/-- For `16 ≤ n`, `(Real.log n) ^ 5 < (n : ℝ) ^ ((Real.log n) ^ 4)`. -/
lemma log_pow_five_lt_rpow_log_pow_four {n : ℕ} (hn : 16 ≤ n) :
    (Real.log (n : ℝ)) ^ (5 : ℕ) < (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) := by
  have hL2 := two_lt_log_of_sixteen_le hn
  rw [← Real.exp_log (pow_pos (by positivity) 5), Real.rpow_def_of_pos (by positivity)]
  refine Real.exp_lt_exp.mpr ?_; rw [Real.log_pow]; push_cast
  exact (five_mul_log_log_lt_log_pow_five hn).trans_eq (by ring)

end AnalyticHelpers

/-! ### 2. Trace Prefix Peeling and Markov Conditioning Factorization -/

section TraceFactorization

private lemma sum_stepTrace_succ {n m : ℕ} (f : StepTrace n (m + 1) → ℝ≥0∞) :
    ∑ tr : StepTrace n (m + 1), f tr =
      ∑ tr₀ : StepTrace n m, ∑ A : Finset (Fin n → Bool), ∑ a : Option (Fin n → Bool),
        f (Fin.snoc tr₀.1 A, Fin.snoc tr₀.2 a) := by
  let e : StepTrace n m × Finset (Fin n → Bool) × Option (Fin n → Bool) ≃ StepTrace n (m + 1) :=
    { toFun := fun p ↦ (Fin.snoc p.1.1 p.2.1, Fin.snoc p.1.2 p.2.2)
      invFun := fun tr ↦ ((Fin.init tr.1, Fin.init tr.2), tr.1 (Fin.last m), tr.2 (Fin.last m))
      left_inv := fun ⟨_, _, _⟩ ↦ by ext j <;> simp [Fin.init_snoc]
      right_inv := fun tr ↦ Prod.ext (Fin.snoc_init_self tr.1) (Fin.snoc_init_self tr.2) }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma runTracePrefix_succ_apply {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (m : ℕ) (hm : m + 1 ≤ q)
    (tr₀ : StepTrace n m) (A : Finset (Fin n → Bool)) (a : Option (Fin n → Bool)) :
    D.runTracePrefix φ (m + 1) hm (Fin.snoc tr₀.1 A, Fin.snoc tr₀.2 a) =
      if A = D.stepQuerySet ⟨m, hm⟩ tr₀ then
        D.runTracePrefix φ m (Nat.le_of_succ_le hm) tr₀ * satSampleOracle φ (formulaOfSet A) a
      else 0 := by
  rw [DetSemiObliviousCounter.runTracePrefix_succ, PMF.bind_apply]
  let tgt : StepTrace n (m + 1) := (Fin.snoc tr₀.1 A, Fin.snoc tr₀.2 a)
  rw [tsum_eq_single tr₀ fun tr' hne ↦ by
    have h0 : ((satSampleOracle φ (formulaOfSet (D.stepQuerySet ⟨m, hm⟩ tr'))).map fun ai ↦
        (Fin.snoc tr'.1 (D.stepQuerySet ⟨m, hm⟩ tr'), Fin.snoc tr'.2 ai)) tgt = 0 := by
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ ↦ ite_eq_right fun heq ↦ hne (Prod.ext
        (funext fun j ↦ by simpa [tgt] using (congr_fun (Prod.ext_iff.mp heq).1 j.castSucc).symm)
        (funext fun j ↦ by simpa [tgt] using (congr_fun (Prod.ext_iff.mp heq).2 j.castSucc).symm))
    rw [h0, mul_zero]]
  by_cases hA : A = D.stepQuerySet ⟨m, hm⟩ tr₀
  · rw [ite_eq_left hA]; subst hA; congr 1
    rw [PMF.map_apply, tsum_eq_single a]
    · exact ite_eq_left rfl
    · exact fun _ hai ↦ ite_eq_right fun heq ↦ hai (by
        simpa [tgt] using (congr_fun (Prod.ext_iff.mp heq).2 (Fin.last m)).symm)
  · rw [ite_eq_right hA]
    have h0 : ((satSampleOracle φ (formulaOfSet (D.stepQuerySet ⟨m, hm⟩ tr₀))).map fun ai ↦
        (Fin.snoc tr₀.1 (D.stepQuerySet ⟨m, hm⟩ tr₀), Fin.snoc tr₀.2 ai)) tgt = 0 := by
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ ↦ ite_eq_right fun heq ↦ hA (by
        simpa [tgt] using congr_fun (Prod.ext_iff.mp heq).1 (Fin.last m))
    rw [h0, mul_zero]

private lemma runTracePrefix_marginal_takePrefix {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i ≤ q) :
    ∀ (m : ℕ) (hm : m ≤ q) (him : i ≤ m) (tr₀ : StepTrace n i),
      (∑ tr : StepTrace n m with (takePrefix tr.1 i him, takePrefix tr.2 i him) = tr₀,
        D.runTracePrefix φ m hm tr) = D.runTracePrefix φ i hi tr₀ := by
  intro m hm him; induction m with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero him; subst hi0; intro tr₀
    let _ : Subsingleton (StepTrace n 0) :=
      ⟨fun _ _ ↦ Prod.ext (funext fun x ↦ Fin.elim0 x) (funext fun x ↦ Fin.elim0 x)⟩
    have heq : ∀ tr : StepTrace n 0, (takePrefix tr.1 0 le_rfl, takePrefix tr.2 0 le_rfl) = tr₀ :=
      fun _ ↦ Subsingleton.elim _ tr₀
    simp_rw [heq, Finset.filter_true, Fintype.sum_subsingleton _ tr₀]
  | succ m ih =>
    intro tr₀; by_cases him_eq : i = m + 1
    · subst him_eq; simp [Finset.sum_filter]
    · have him' : i ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne him him_eq)
      rw [Finset.sum_filter, sum_stepTrace_succ]
      have hinner : ∀ tr' : StepTrace n m,
          (∑ A : Finset (Fin n → Bool), ∑ a : Option (Fin n → Bool),
            if (takePrefix (Fin.snoc tr'.1 A) i him,
                takePrefix (Fin.snoc tr'.2 a) i him) = tr₀
            then D.runTracePrefix φ (m + 1) hm (Fin.snoc tr'.1 A, Fin.snoc tr'.2 a) else 0) =
          if (takePrefix tr'.1 i him', takePrefix tr'.2 i him') = tr₀
          then D.runTracePrefix φ m (Nat.le_of_succ_le hm) tr' else 0 := fun tr' ↦ by
        simp_rw [takePrefix_snoc tr'.1 _ i him', takePrefix_snoc tr'.2 _ i him']
        split_ifs with hmatch
        · simp_rw [runTracePrefix_succ_apply]; rw [Finset.sum_comm]
          have hcol : ∀ a : Option (Fin n → Bool),
              (∑ A : Finset (Fin n → Bool), if A = D.stepQuerySet ⟨m, hm⟩ tr' then
                D.runTracePrefix φ m (Nat.le_of_succ_le hm) tr' *
                  satSampleOracle φ (formulaOfSet A) a else 0) =
              D.runTracePrefix φ m (Nat.le_of_succ_le hm) tr' *
                satSampleOracle φ (formulaOfSet (D.stepQuerySet ⟨m, hm⟩ tr')) a :=
            fun a ↦ by simp
          simp_rw [hcol, ← Finset.mul_sum,
            (tsum_fintype _).symm.trans (satSampleOracle _ _).tsum_coe, mul_one]
        · simp
      simp_rw [hinner, ← Finset.sum_filter]; exact ih (Nat.le_of_succ_le hm) him' tr₀

private lemma stepQuerySet_takePrefix_succ {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (tr₀ : StepTrace n i.val)
    (A : Finset (Fin n → Bool)) (a : Option (Fin n → Bool)) :
    (∑ tr : StepTrace n q with takePrefix tr.1 (i.val + 1) i.isLt = Fin.snoc tr₀.1 A ∧
        takePrefix tr.2 (i.val + 1) i.isLt = Fin.snoc tr₀.2 a, D.runTrace φ tr) =
    if A = D.stepQuerySet i tr₀ then
      D.runTracePrefix φ i.val (Nat.le_of_lt i.isLt) tr₀ * satSampleOracle φ (formulaOfSet A) a
    else 0 := by
  have hfilter : (Finset.univ.filter fun tr : StepTrace n q ↦
        takePrefix tr.1 (i.val + 1) i.isLt = Fin.snoc tr₀.1 A ∧
          takePrefix tr.2 (i.val + 1) i.isLt = Fin.snoc tr₀.2 a) =
      (Finset.univ.filter fun tr : StepTrace n q ↦
        (takePrefix tr.1 (i.val + 1) i.isLt, takePrefix tr.2 (i.val + 1) i.isLt) =
          (Fin.snoc tr₀.1 A, Fin.snoc tr₀.2 a)) := by
    ext tr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  rw [hfilter, DetSemiObliviousCounter.runTrace_def,
    runTracePrefix_marginal_takePrefix D φ (i.val + 1) i.isLt q le_rfl i.isLt
      (Fin.snoc tr₀.1 A, Fin.snoc tr₀.2 a), runTracePrefix_succ_apply]

/-- Single-step conditional `PMF` over `StepConfig i.val` produced at step `i` given prefix
trace `tr₀`. -/
def stepConfigDist {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (tr₀ : StepTrace n i.val) :
    PMF (StepConfig i.val) :=
  (satSampleOracle φ (formulaOfSet (D.stepQuerySet i tr₀))).map (stepConfigOfSample tr₀.1 tr₀.2)

/-- Definitional unfolding of `stepConfigDist`. -/
lemma stepConfigDist_def {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (tr₀ : StepTrace n i.val) :
    stepConfigDist D φ i tr₀ =
      (satSampleOracle φ (formulaOfSet (D.stepQuerySet i tr₀))).map
        (stepConfigOfSample tr₀.1 tr₀.2) := by rfl

/-- Pointwise mass evaluation of `stepConfigDist D φ i tr₀`. -/
lemma stepConfigDist_apply {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (tr₀ : StepTrace n i.val)
    (z : StepConfig i.val) :
    stepConfigDist D φ i tr₀ z =
      ∑ a : Option (Fin n → Bool) with stepConfigOfSample tr₀.1 tr₀.2 a = z,
        satSampleOracle φ (formulaOfSet (D.stepQuerySet i tr₀)) a := by
  rw [stepConfigDist_def, PMF.map_apply, tsum_fintype, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by
    by_cases h : stepConfigOfSample tr₀.1 tr₀.2 a = z
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

private lemma configPrefix_takePrefix_succ {n q : ℕ} (tr : StepTrace n q) (i : Fin q) :
    (fun t : Fin i.val ↦ configPrefix tr ⟨t.val, lt_trans t.isLt i.isLt⟩) =
      configPrefix (takePrefix tr.1 i.val (Nat.le_of_lt i.isLt),
        takePrefix tr.2 i.val (Nat.le_of_lt i.isLt)) := by
  funext t; simp only [configPrefix_def, takePrefix_apply]
  congr 1 <;> funext r <;> simp only [takePrefix_apply]

private lemma stepConfig_takePrefix_succ {n q : ℕ} (tr : StepTrace n q) (i : Fin q)
    (tr₀ : StepTrace n i.val) (A : Finset (Fin n → Bool)) (a : Option (Fin n → Bool))
    (h1 : takePrefix tr.1 (i.val + 1) i.isLt = Fin.snoc tr₀.1 A)
    (h2 : takePrefix tr.2 (i.val + 1) i.isLt = Fin.snoc tr₀.2 a) :
    configPrefix tr i = stepConfigOfSample tr₀.1 tr₀.2 a := by
  have hA : takePrefix tr.1 i.val (Nat.le_of_lt i.isLt) = tr₀.1 := funext fun r ↦ by
    simpa [takePrefix_apply, Fin.snoc_castSucc] using congr_fun h1 r.castSucc
  have hs : takePrefix tr.2 i.val (Nat.le_of_lt i.isLt) = tr₀.2 := funext fun r ↦ by
    simpa [takePrefix_apply, Fin.snoc_castSucc] using congr_fun h2 r.castSucc
  have ha : tr.2 i = a := by simpa [takePrefix_apply] using congr_fun h2 (Fin.last i.val)
  rw [configPrefix_def]; dsimp only; rw [hA, hs, ha]

/-- Compatibility predicate asserting that an `i`-step trace prefix `tr₀` agrees with level `ℓ`
and conditioning fiber `w = (y_i, ((y_0, z_0), ..., (y_{i-1}, z_{i-1})))`. -/
def prefixMatchesFiber {n q : ℕ} (L : Finset ℕ) (D : DetSemiObliviousCounter n q)
    (i : Fin q) (ℓ : ↥L) (w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val))
    (tr₀ : StepTrace n i.val) : Prop :=
  let c_prev : (t : Fin i.val) → StepConfig t.val := fun t ↦ (w.2 t).2
  configPrefix tr₀ = c_prev ∧
    concRegimeIndicator n ℓ.val (D.policy.unseenTotalCard i c_prev) = w.1 ∧
    ∀ t : Fin i.val, concRegimeIndicator n ℓ.val (D.policy.unseenTotalCard
      ⟨t.val, lt_trans t.isLt i.isLt⟩ (fun r ↦ c_prev ⟨r.val, lt_trans r.isLt t.isLt⟩)) =
        (w.2 t).1

/-- Any `i`-step trace prefix matching fiber `w` induces configuration prefix `(w.2 ·).2`. -/
lemma prefixMatchesFiber_configPrefix_eq {n q : ℕ} {L : Finset ℕ}
    {D : DetSemiObliviousCounter n q} {i : Fin q} {ℓ : ↥L}
    {w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val)} {tr₀ : StepTrace n i.val}
    (h : prefixMatchesFiber L D i ℓ w tr₀) :
    configPrefix tr₀ = fun t ↦ (w.2 t).2 :=
  h.1

/-- Any `i`-step trace prefix matching fiber `w` evaluates the step-`i` regime indicator at
`ℓ` to `w.1`. -/
lemma prefixMatchesFiber_regimeInd_eq {n q : ℕ} {L : Finset ℕ}
    {D : DetSemiObliviousCounter n q} {i : Fin q} {ℓ : ↥L}
    {w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val)} {tr₀ : StepTrace n i.val}
    (h : prefixMatchesFiber L D i ℓ w tr₀) :
    concRegimeIndicator n ℓ.val (D.policy.unseenTotalCard i (fun t ↦ (w.2 t).2)) = w.1 :=
  h.2.1

private lemma prefixMatchesFiber_iff {n q : ℕ} (L : Finset ℕ) (D : DetSemiObliviousCounter n q)
    (i : Fin q) (ℓ : ↥L) (w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val))
    (tr : StepTrace n q) :
    (regimeIndRV (L := L) n D i (ℓ, tr) = w.1 ∧ augPrefixRV (L := L) n D i (ℓ, tr) = w.2) ↔
    prefixMatchesFiber L D i ℓ w (takePrefix tr.1 i.val (Nat.le_of_lt i.isLt),
      takePrefix tr.2 i.val (Nat.le_of_lt i.isLt)) := by
  let c_prev : (t : Fin i.val) → StepConfig t.val := fun t ↦ (w.2 t).2
  have hcfg := configPrefix_takePrefix_succ tr i
  constructor
  · rintro ⟨hyi, hpref⟩
    have hc : configPrefix (takePrefix tr.1 i.val (Nat.le_of_lt i.isLt),
        takePrefix tr.2 i.val (Nat.le_of_lt i.isLt)) = c_prev := funext fun t ↦ by
      simpa [← hcfg] using congrArg Prod.snd (congr_fun hpref t)
    refine ⟨hc, by simpa [hcfg, hc] using hyi, fun t ↦ ?_⟩
    have ht := congrArg Prod.fst (congr_fun hpref t)
    simp only [augPrefixRV_apply, augTraceRV_apply, regimeIndRV_apply] at ht
    have hsub : (fun r : Fin t.val ↦ configPrefix tr
          ⟨r.val, lt_trans r.isLt (lt_trans t.isLt i.isLt)⟩) =
        fun r : Fin t.val ↦ c_prev ⟨r.val, lt_trans r.isLt t.isLt⟩ := funext fun r ↦ by
      have hr := congr_fun hc ⟨r.val, lt_trans r.isLt t.isLt⟩; rwa [← hcfg] at hr
    rwa [hsub] at ht
  · rintro ⟨hc, hyi, hprev⟩
    refine ⟨by simpa [hcfg, hc] using hyi, funext fun t ↦ Prod.ext ?_ ?_⟩
    · have hsub : (fun r : Fin t.val ↦ configPrefix tr
            ⟨r.val, lt_trans r.isLt (lt_trans t.isLt i.isLt)⟩) =
          fun r : Fin t.val ↦ c_prev ⟨r.val, lt_trans r.isLt t.isLt⟩ := funext fun r ↦ by
        have hr := congr_fun hc ⟨r.val, lt_trans r.isLt t.isLt⟩; rwa [← hcfg] at hr
      simpa [hsub] using hprev t
    · simpa [← hcfg] using congr_fun hc t

private lemma proj_eq_snoc_iff {n q : ℕ} (i : Fin q) (tr : StepTrace n q)
    (tr₀ : StepTrace n i.val) (A : Finset (Fin n → Bool)) (a : Option (Fin n → Bool)) :
    ((takePrefix tr.1 i.val (Nat.le_of_lt i.isLt),
      takePrefix tr.2 i.val (Nat.le_of_lt i.isLt)), tr.1 i, tr.2 i) = (tr₀, A, a) ↔
    takePrefix tr.1 (i.val + 1) i.isLt = Fin.snoc tr₀.1 A ∧
      takePrefix tr.2 (i.val + 1) i.isLt = Fin.snoc tr₀.2 a := by
  simp only [Prod.ext_iff]; constructor
  · rintro ⟨⟨h1, h2⟩, hA, ha⟩
    refine ⟨funext (Fin.lastCases (by simpa [Fin.snoc_last] using hA) fun r ↦ by
        simpa [Fin.snoc_castSucc] using congr_fun h1 r),
      funext (Fin.lastCases (by simpa [Fin.snoc_last] using ha) fun r ↦ by
        simpa [Fin.snoc_castSucc] using congr_fun h2 r)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨funext fun r ↦ by simpa [Fin.snoc_castSucc] using congr_fun h1 r.castSucc,
        funext fun r ↦ by simpa [Fin.snoc_castSucc] using congr_fun h2 r.castSucc⟩,
      by simpa [Fin.snoc_last] using congr_fun h1 (Fin.last i.val),
      by simpa [Fin.snoc_last] using congr_fun h2 (Fin.last i.val)⟩

private noncomputable def augFiberMap {n q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) : ↥L × StepTrace n q → Bool × ((t : Fin i.val) → Bool × StepConfig t.val) :=
  fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)

private lemma measurable_augFiberMap {n q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) : Measurable (augFiberMap (L := L) D i) :=
  (measurable_regimeIndRV n D i).prodMk (measurable_augPrefixRV n D i)

/-- Conditional joint distribution of `(levelRV, stepConfigRV i)` on the non-null fiber
`w = (y_i, ((y_0, z_0), ..., (y_{i-1}, z_{i-1})))`. -/
noncomputable def stepFiberJoint {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) (i : Fin q)
    (w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val))
    (hw : ((levelTracePMF L hL D φ).toMeasure.map
        fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)) {w} ≠ 0) :
    Measure (↥L × StepConfig i.val) :=
  fiberJointMeasure levelRV (stepConfigRV i)
    (fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω))
    (levelTracePMF L hL D φ).toMeasure measurable_levelRV.aemeasurable
    (measurable_stepConfigRV i).aemeasurable
    ((measurable_regimeIndRV n D i).prodMk (measurable_augPrefixRV n D i)).aemeasurable w hw

/-- Definitional unfolding of `stepFiberJoint`. -/
lemma stepFiberJoint_def {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) (i : Fin q)
    (w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val))
    (hw : ((levelTracePMF L hL D φ).toMeasure.map
        fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)) {w} ≠ 0) :
    stepFiberJoint hL D φ i w hw =
      fiberJointMeasure levelRV (stepConfigRV i)
        (fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω))
        (levelTracePMF L hL D φ).toMeasure measurable_levelRV.aemeasurable
        (measurable_stepConfigRV i).aemeasurable
        ((measurable_regimeIndRV n D i).prodMk (measurable_augPrefixRV n D i)).aemeasurable
        w hw := by
  rfl

/-- `stepFiberJoint` is a probability measure on `↥L × StepConfig i.val`. -/
instance instIsProbStepFiberJoint {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) (i : Fin q)
    (w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val))
    (hw : ((levelTracePMF L hL D φ).toMeasure.map
        fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)) {w} ≠ 0) :
    IsProbabilityMeasure (stepFiberJoint hL D φ i w hw) := by
  rw [stepFiberJoint_def]; infer_instance

private lemma joint_fiber_stepConfig_mass {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n))
    (i : Fin q) (ℓ : ↥L) (z : StepConfig i.val)
    (w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val)) :
    ((levelTracePMF L hL D φ).toMeasure.map
        fun ω ↦ ((levelRV ω, stepConfigRV i ω), augFiberMap D i ω)) {((ℓ, z), w)} =
      (Fintype.card ↥L : ℝ≥0∞)⁻¹ *
        ∑ tr₀ : StepTrace n i.val,
          @ite ℝ≥0∞ (prefixMatchesFiber L D i ℓ w tr₀) (Classical.propDecidable _)
            (D.runTracePrefix (φ ℓ.val) i.val (Nat.le_of_lt i.isLt) tr₀ *
              stepConfigDist D (φ ℓ.val) i tr₀ z) 0 := by
  classical
  let _ := measurableSingletonClass_option_boolFun n
  have hmeas_map : Measurable fun ω : ↥L × StepTrace n q ↦
      ((levelRV ω, stepConfigRV i ω), augFiberMap D i ω) :=
    (measurable_levelRV.prodMk (measurable_stepConfigRV i)).prodMk (measurable_augFiberMap D i)
  let pref : StepTrace n q → StepTrace n i.val := fun tr ↦
    (takePrefix tr.1 i.val (Nat.le_of_lt i.isLt), takePrefix tr.2 i.val (Nat.le_of_lt i.isLt))
  rw [Measure.map_apply hmeas_map (measurableSet_singleton _),
    PMF.toMeasure_apply _ (hmeas_map (measurableSet_singleton _)),
    tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single ℓ]
  · simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff,
      levelRV_apply, stepConfigRV_apply, augFiberMap, true_and,
      and_comm (a := configPrefix _ i = z), prefixMatchesFiber_iff, levelTracePMF_apply]
    have hsplit : ∀ tr : StepTrace n q, (if prefixMatchesFiber L D i ℓ w (pref tr) ∧
        configPrefix tr i = z then (Fintype.card ↥L : ℝ≥0∞)⁻¹ * D.runTrace (φ ℓ.val) tr else 0) =
        (Fintype.card ↥L : ℝ≥0∞)⁻¹ * (if prefixMatchesFiber L D i ℓ w (pref tr) ∧
          configPrefix tr i = z then D.runTrace (φ ℓ.val) tr else 0) :=
      fun tr ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun tr _ ↦ hsplit tr, ← Finset.mul_sum]; congr 1
    let proj : StepTrace n q → StepTrace n i.val × Finset (Fin n → Bool) × Option (Fin n → Bool) :=
      fun tr ↦ (pref tr, tr.1 i, tr.2 i)
    rw [← Finset.sum_fiberwise Finset.univ proj, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun tr₀ _ ↦ ?_; rw [Fintype.sum_prod_type]
    have hterm : ∀ A a, (∑ tr ∈ Finset.univ.filter (fun tr : StepTrace n q ↦ proj tr = (tr₀, A, a)),
          if prefixMatchesFiber L D i ℓ w (pref tr) ∧ configPrefix tr i = z then
            D.runTrace (φ ℓ.val) tr else 0) =
        if prefixMatchesFiber L D i ℓ w tr₀ ∧ stepConfigOfSample tr₀.1 tr₀.2 a = z ∧
            A = D.stepQuerySet i tr₀ then
          D.runTracePrefix (φ ℓ.val) i.val (Nat.le_of_lt i.isLt) tr₀ *
            satSampleOracle (φ ℓ.val) (formulaOfSet (D.stepQuerySet i tr₀)) a else 0 := fun A a ↦ by
      rw [← Finset.sum_filter, Finset.filter_filter]
      by_cases hp : prefixMatchesFiber L D i ℓ w tr₀
      · by_cases hz : stepConfigOfSample tr₀.1 tr₀.2 a = z
        · have hfilt : (Finset.univ.filter fun tr : StepTrace n q ↦ proj tr = (tr₀, A, a) ∧
                prefixMatchesFiber L D i ℓ w (pref tr) ∧ configPrefix tr i = z) =
              Finset.univ.filter fun tr : StepTrace n q ↦
                takePrefix tr.1 (i.val + 1) i.isLt = Fin.snoc tr₀.1 A ∧
                  takePrefix tr.2 (i.val + 1) i.isLt = Fin.snoc tr₀.2 a := by
            ext tr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, pref,
              proj_eq_snoc_iff]
            refine ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ?_, ?_⟩⟩
            · have hpr : pref tr = tr₀ :=
                (Prod.ext_iff.mp ((proj_eq_snoc_iff i tr tr₀ A a).mpr ⟨h1, h2⟩)).1
              dsimp only [pref] at hpr; exact hpr.symm ▸ hp
            · exact (stepConfig_takePrefix_succ tr i tr₀ A a h1 h2).trans hz
          rw [hfilt, stepQuerySet_takePrefix_succ]
          by_cases hA : A = D.stepQuerySet i tr₀ <;> simp [hp, hz, hA]
        · rw [ite_eq_right (fun h ↦ hz h.2.1)]
          exact Finset.sum_eq_zero fun tr htr ↦ by
            have hm := (Finset.mem_filter.mp htr).2
            obtain ⟨h1, h2⟩ := (proj_eq_snoc_iff i tr tr₀ A a).mp hm.1
            exact absurd ((stepConfig_takePrefix_succ tr i tr₀ A a h1 h2).symm.trans hm.2.2) hz
      · rw [ite_eq_right (fun h ↦ hp h.1)]
        exact Finset.sum_eq_zero fun tr htr ↦ by
          have hm := (Finset.mem_filter.mp htr).2
          have hpr : pref tr = tr₀ := (Prod.ext_iff.mp hm.1).1
          dsimp only [pref] at hpr; exact absurd (hpr ▸ hm.2.1) hp
    simp_rw [hterm]; split_ifs with hp
    · rw [Finset.sum_comm]
      have hsum_a : ∀ a, (∑ A : Finset (Fin n → Bool),
            if prefixMatchesFiber L D i ℓ w tr₀ ∧
                stepConfigOfSample tr₀.1 tr₀.2 a = z ∧ A = D.stepQuerySet i tr₀ then
              D.runTracePrefix (φ ℓ.val) i.val (Nat.le_of_lt i.isLt) tr₀ *
                satSampleOracle (φ ℓ.val) (formulaOfSet (D.stepQuerySet i tr₀)) a else 0) =
          if stepConfigOfSample tr₀.1 tr₀.2 a = z then
            D.runTracePrefix (φ ℓ.val) i.val (Nat.le_of_lt i.isLt) tr₀ *
              satSampleOracle (φ ℓ.val) (formulaOfSet (D.stepQuerySet i tr₀)) a else 0 :=
        fun a ↦ by by_cases hz : stepConfigOfSample tr₀.1 tr₀.2 a = z <;> simp [hp, hz]
      rw [Finset.sum_congr rfl fun a _ ↦ hsum_a a, ← Finset.sum_filter, ← Finset.mul_sum,
        ← stepConfigDist_apply]
    · simp [hp]
  · exact fun ℓ' _ hℓ' ↦ Finset.sum_eq_zero fun tr _ ↦ Set.indicator_of_notMem
      (fun hm : ((levelRV (n := n) (q := q) (L := L) (ℓ', tr), stepConfigRV i (ℓ', tr)),
          augFiberMap D i (ℓ', tr)) = ((ℓ, z), w) ↦
        hℓ' (by simpa [levelRV_apply] using (Prod.ext_iff.mp (Prod.ext_iff.mp hm).1).1)) _
  · exact fun h ↦ absurd (Finset.mem_univ ℓ) h

private lemma fiberJointMeasure_fst_apply_pos {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n))
    (i : Fin q) (w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val))
    (hw : ((levelTracePMF L hL D φ).toMeasure.map
        fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)) {w} ≠ 0)
    (ℓ : ↥L) (hfst : (stepFiberJoint hL D φ i w hw).fst {ℓ} ≠ 0) :
    ∃ tr : StepTrace n q, D.runTrace (φ ℓ.val) tr ≠ 0 ∧
      prefixMatchesFiber L D i ℓ w
        (takePrefix tr.1 i.val (Nat.le_of_lt i.isLt),
         takePrefix tr.2 i.val (Nat.le_of_lt i.isLt)) := by
  classical
  let P := (levelTracePMF L hL D φ).toMeasure
  let ρ_w := stepFiberJoint hL D φ i w hw
  have hex : ∃ z : StepConfig i.val, ρ_w {(ℓ, z)} ≠ 0 := by
    by_contra hall; push Not at hall; apply hfst
    rw [Measure.fst_apply (measurableSet_singleton ℓ),
      show (Prod.fst ⁻¹' ({ℓ} : Set ↥L) : Set (↥L × StepConfig i.val)) =
          ((Finset.univ.image fun z : StepConfig i.val ↦ (ℓ, z) : Finset _) : Set _) by
        ext ⟨ℓ', z'⟩; simp [eq_comm], ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun p hp ↦ by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp; exact hall z
  obtain ⟨z, hz⟩ := hex
  rw [show ρ_w {(ℓ, z)} = stepFiberJoint hL D φ i w hw {(ℓ, z)} from rfl,
    stepFiberJoint_def, fiberJointMeasure_apply_singleton] at hz
  have hρ_ne := left_ne_zero_of_mul hz
  rw [Measure.map_apply ((measurable_levelRV.prodMk (measurable_stepConfigRV i)).prodMk
      ((measurable_regimeIndRV n D i).prodMk (measurable_augPrefixRV n D i)))
      (measurableSet_singleton _)] at hρ_ne
  let _ := measurableSingletonClass_option_boolFun n
  let E : Set (↥L × StepTrace n q) :=
    (fun ω ↦ ((levelRV ω, stepConfigRV i ω),
      (regimeIndRV n D i ω, augPrefixRV n D i ω))) ⁻¹' {((ℓ, z), w)}
  have hne_pre : ∃ ω : ↥L × StepTrace n q, P {ω} ≠ 0 ∧
      ((levelRV ω, stepConfigRV i ω), (regimeIndRV n D i ω, augPrefixRV n D i ω)) =
        ((ℓ, z), w) := by
    by_contra hall; push Not at hall; apply hρ_ne; change P E = 0
    rw [← (Set.toFinite E).coe_toFinset, ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun ω hω ↦ by
      by_contra h0
      exact hall ω h0 (by simpa [E] using (Set.Finite.mem_toFinset (Set.toFinite E)).mp hω)
  obtain ⟨⟨ℓ', tr⟩, hPω, hωeq⟩ := hne_pre
  have hℓ_eq : ℓ' = ℓ := by
    simpa [levelRV_apply] using (Prod.ext_iff.mp (Prod.ext_iff.mp hωeq).1).1
  subst hℓ_eq
  refine ⟨tr, ?_, (prefixMatchesFiber_iff L D i ℓ' w tr).mp
    (Prod.ext_iff.mp (Prod.ext_iff.mp hωeq).2)⟩
  have hPω' : (levelTracePMF L hL D φ).toMeasure {(ℓ', tr)} ≠ 0 := hPω
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton_levelTrace _),
    levelTracePMF_apply] at hPω'
  exact right_ne_zero_of_mul hPω'

/-- Conditional distribution of `stepConfigRV i` on fiber `w` given `levelRV = ℓ` expressed as a
normalized convex mixture of `stepConfigDist D (φ ℓ.val) i tr₀` over trace prefixes matching
`(ℓ, w)`. -/
lemma condFiberPMF_toMeasure_eq_sum_stepConfigDist {n q : ℕ} {L : Finset ℕ}
    (hL : L.Nonempty) (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n))
    (i : Fin q) (w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val))
    (hw : ((levelTracePMF L hL D φ).toMeasure.map
        fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)) {w} ≠ 0)
    (ℓ : ↥L) (hℓ : (stepFiberJoint hL D φ i w hw).fst {ℓ} ≠ 0) :
    let S := @Finset.filter (StepTrace n i.val)
      (fun tr₀ ↦ prefixMatchesFiber L D i ℓ w tr₀ ∧
        D.runTracePrefix (φ ℓ.val) i.val (Nat.le_of_lt i.isLt) tr₀ ≠ 0)
      (Classical.decPred _) Finset.univ
    let M : ℝ≥0∞ := ∑ tr₀ ∈ S, D.runTracePrefix (φ ℓ.val) i.val (Nat.le_of_lt i.isLt) tr₀
    M ≠ 0 ∧ M ≠ ∞ ∧
      (condFiberPMF (stepFiberJoint hL D φ i w hw) ℓ hℓ).toMeasure =
        ∑ tr₀ ∈ S,
          (D.runTracePrefix (φ ℓ.val) i.val (Nat.le_of_lt i.isLt) tr₀ * M⁻¹) •
            (stepConfigDist D (φ ℓ.val) i tr₀).toMeasure := by
  classical
  intro S M
  let P := (levelTracePMF L hL D φ).toMeasure
  let ρ_w := stepFiberJoint hL D φ i w hw
  let W := fun ω : ↥L × StepTrace n q ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)
  let α := fun tr₀ : StepTrace n i.val ↦ D.runTracePrefix (φ ℓ.val) i.val (Nat.le_of_lt i.isLt) tr₀
  have hsum_z : ∀ z : StepConfig i.val, ρ_w {(ℓ, z)} =
      (Fintype.card ↥L : ℝ≥0∞)⁻¹ * ((P.map W) {w})⁻¹ *
        ∑ tr₀ ∈ S, α tr₀ * stepConfigDist D (φ ℓ.val) i tr₀ z := fun z ↦ by
    rw [show ρ_w {(ℓ, z)} = stepFiberJoint hL D φ i w hw {(ℓ, z)} from rfl,
      stepFiberJoint_def, fiberJointMeasure_apply_singleton,
      show (fun ω ↦ ((levelRV ω, stepConfigRV i ω), W ω)) =
        fun ω ↦ ((levelRV ω, stepConfigRV i ω), augFiberMap D i ω) from rfl,
      joint_fiber_stepConfig_mass hL D φ i ℓ z w, mul_assoc,
      mul_comm (∑ tr₀ : StepTrace n i.val, _) ((P.map W) {w})⁻¹, ← mul_assoc]
    congr 1; dsimp only [S]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun tr₀ _ ↦ ?_
    by_cases hp : prefixMatchesFiber L D i ℓ w tr₀ <;> by_cases hpos : α tr₀ ≠ 0
    · simp [hp, hpos, α]
    · simp [hp, α, not_ne_iff.mp hpos]
    · simp [hp, hpos, α]
    · simp [hp, hpos, α]
  have hfst_eq : ρ_w.fst {ℓ} = (Fintype.card ↥L : ℝ≥0∞)⁻¹ * ((P.map W) {w})⁻¹ * M := by
    rw [Measure.fst_apply (measurableSet_singleton ℓ),
      show (Prod.fst ⁻¹' ({ℓ} : Set ↥L) : Set (↥L × StepConfig i.val)) =
          ((Finset.univ.image fun z : StepConfig i.val ↦ (ℓ, z) : Finset _) : Set _) by
        ext ⟨ℓ', z'⟩; simp [eq_comm],
      ← sum_measure_singleton, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2)]
    simp_rw [hsum_z, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun tr₀ _ ↦ by
      rw [← Finset.mul_sum, (tsum_fintype _).symm.trans (stepConfigDist D (φ ℓ.val) i tr₀).tsum_coe,
        mul_one]
  have hM0 : M ≠ 0 := fun h0 ↦ hℓ (by rw [show ρ_w.fst {ℓ} = _ from rfl, hfst_eq, h0, mul_zero])
  have hMtop : M ≠ ∞ := ENNReal.sum_ne_top.mpr fun tr₀ _ ↦ PMF.apply_ne_top _ tr₀
  refine ⟨hM0, hMtop, ?_⟩
  rw [Measure.ext_iff_singleton]; intro z
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), condFiberPMF_apply,
    hsum_z z, hfst_eq]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]
  have hcard0 : (Fintype.card ↥L : ℝ≥0∞) ≠ 0 :=
    have : Nonempty ↥L := ⟨ℓ⟩; Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_ne : (Fintype.card ↥L : ℝ≥0∞)⁻¹ * ((P.map W) {w})⁻¹ ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have hc_top : (Fintype.card ↥L : ℝ≥0∞)⁻¹ * ((P.map W) {w})⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hcard0) (ENNReal.inv_ne_top.mpr hw)
  rw [ENNReal.mul_inv (Or.inl hc_ne) (Or.inl hc_top), mul_assoc,
    mul_left_comm (∑ tr₀ ∈ S, α tr₀ * stepConfigDist D (φ ℓ.val) i tr₀ z),
    ← mul_assoc ((Fintype.card ↥L : ℝ≥0∞)⁻¹ * ((P.map W) {w})⁻¹),
    ENNReal.mul_inv_cancel hc_ne hc_top, one_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun tr₀ _ ↦ by ring

end TraceFactorization

/-! ### 3. Stepwise Conditional Mutual Information Bounds (Lemma 3.6, Parts 1--2) -/

section Lemma36StepBounds

/-- Decomposition of a sum over `StepConfig i` into `.bot`, `.seen j`, and `.unseenAtom b`. -/
lemma sum_stepConfig {i : ℕ} {M : Type*} [AddCommMonoid M] (f : StepConfig i → M) :
    (∑ z : StepConfig i, f z) =
      f .bot + (∑ j : Fin i, f (.seen j)) + ∑ b : Fin i → Bool, f (.unseenAtom b) := by
  classical
  have huniv : (Finset.univ : Finset (StepConfig i)) =
      insert .bot ((Finset.univ.image StepConfig.seen) ∪
        (Finset.univ.image StepConfig.unseenAtom)) := by
    ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      true_and, true_iff]
    cases z with
    | bot => exact Or.inl rfl
    | seen j => exact Or.inr (Or.inl ⟨j, rfl⟩)
    | unseenAtom b => exact Or.inr (Or.inr ⟨b, rfl⟩)
  have hnot : (StepConfig.bot : StepConfig i) ∉ (Finset.univ.image StepConfig.seen) ∪
      (Finset.univ.image StepConfig.unseenAtom) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    constructor <;> rintro ⟨_, h⟩ <;> cases h
  have hdisj : Disjoint (Finset.univ.image (StepConfig.seen : Fin i → StepConfig i))
      (Finset.univ.image StepConfig.unseenAtom) := by
    rw [Finset.disjoint_left]; rintro z h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
  rw [huniv, Finset.sum_insert hnot, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl),
    Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl), add_assoc]

private lemma rpow_sub_le_of_concRegime_true {n ℓ₁ ℓ₂ uCard : ℕ} (hn : 16 ≤ n) (hle : ℓ₁ ≤ ℓ₂)
    (h1 : concRegimeIndicator n ℓ₁ uCard = true)
    (h2 : concRegimeIndicator n ℓ₂ uCard = true) :
    ℓ₂ - ℓ₁ ≤ 4 * Nat.ceil ((Real.log (n : ℝ)) ^ (5 : ℕ)) := by
  have h1' := concRegimeIndicator_eq_true_iff.mp h1
  have h2' := concRegimeIndicator_eq_true_iff.mp h2
  set M : ℝ := (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ))
  have hn0 : (0 : ℝ) < n := by positivity
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hn0 _
  have hu_pos : (0 : ℝ) < uCard :=
    (div_pos_iff_of_pos_right (by positivity)).mp (lt_of_lt_of_le (inv_pos.mpr hM_pos) h1'.1)
  have h2l1_u : (uCard : ℝ) ≤ M * (2 : ℝ) ^ ℓ₁ := (div_le_iff₀ (by positivity)).mp h1'.2
  have h2l2_u : (2 : ℝ) ^ ℓ₂ ≤ (uCard : ℝ) * M := by
    have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ₂)).mp h2'.1
    calc (2 : ℝ) ^ ℓ₂ = M * (M⁻¹ * (2 : ℝ) ^ ℓ₂) := by field_simp
      _ ≤ M * (uCard : ℝ) := mul_le_mul_of_nonneg_left hdiv hM_pos.le
      _ = (uCard : ℝ) * M := by ring
  have hpow_le : (2 : ℝ) ^ (ℓ₂ - ℓ₁) ≤ M ^ (2 : ℕ) := by
    refine le_of_mul_le_mul_left ?_ hu_pos
    calc (uCard : ℝ) * (2 : ℝ) ^ (ℓ₂ - ℓ₁) ≤ (M * (2 : ℝ) ^ ℓ₁) * (2 : ℝ) ^ (ℓ₂ - ℓ₁) :=
          mul_le_mul_of_nonneg_right h2l1_u (by positivity)
      _ = M * ((2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ (ℓ₂ - ℓ₁)) := by ring
      _ = M * (2 : ℝ) ^ ℓ₂ := by rw [← pow_add, Nat.add_sub_cancel' hle]
      _ ≤ M * ((uCard : ℝ) * M) := mul_le_mul_of_nonneg_left h2l2_u hM_pos.le
      _ = (uCard : ℝ) * M ^ (2 : ℕ) := by ring
  have hle_log := Real.log_le_log (by positivity) hpow_le
  rw [Real.log_pow, Real.log_pow, Real.log_rpow hn0] at hle_log; push_cast at hle_log
  have hrhs : (2 : ℝ) * ((Real.log (n : ℝ)) ^ (4 : ℕ) * Real.log (n : ℝ)) =
      2 * (Real.log (n : ℝ)) ^ (5 : ℕ) := by ring
  have hdiv : ((ℓ₂ - ℓ₁ : ℕ) : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ (5 : ℕ) := by
    have := Real.log_two_gt_d9; nlinarith
  have hceil := Nat.le_ceil ((Real.log (n : ℝ)) ^ (5 : ℕ))
  exact_mod_cast (by push_cast; linarith :
    ((ℓ₂ - ℓ₁ : ℕ) : ℝ) ≤ ((4 * Nat.ceil ((Real.log (n : ℝ)) ^ (5 : ℕ)) : ℕ) : ℝ))

/-- **Lemma 3.6, Part 1**: conditioned on a non-null fiber
$w = (y_i, (y_0, z_0), \dots, (y_{i-1}, z_{i-1}))$ where $y_j = \mathrm{true}$ for some $j \le i$,
the support of $\ell$ has cardinality at most $4 \lceil (\log n)^5 \rceil + 2$, so
$I(X; Z_i \mid W = w) \le 6 \log \log n + 6$. -/
theorem fiber_mutualInfo_le_of_exists_regimeInd_true {n q : ℕ} (hn : 16 ≤ n)
    {L : Finset ℕ} (hL : L.Nonempty) (D : DetSemiObliviousCounter n q)
    {φ : ℕ → BooleanCircuit.Formula (Fin n)} (i : Fin q)
    (w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val))
    (hw : ((levelTracePMF L hL D φ).toMeasure.map
        fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)) {w} ≠ 0)
    (htrue : w.1 = true ∨ ∃ t : Fin i.val, (w.2 t).1 = true) :
    let P := (levelTracePMF L hL D φ).toMeasure
    let W := fun ω : ↥L × StepTrace n q ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)
    let ρ_w := fiberJointMeasure levelRV (stepConfigRV i) W P
      measurable_levelRV.aemeasurable (measurable_stepConfigRV i).aemeasurable
      ((measurable_regimeIndRV n D i).prodMk (measurable_augPrefixRV n D i)).aemeasurable w hw
    (mutualInfo ρ_w).toReal ≤ 6 * Real.log (Real.log (n : ℝ)) + 6 := by
  classical
  let ρ_w := stepFiberJoint hL D φ i w hw
  have : IsProbabilityMeasure ρ_w := instIsProbStepFiberJoint hL D φ i w hw
  dsimp only; rw [← stepFiberJoint_def hL D φ i w hw]
  let c_prev : (t : Fin i.val) → StepConfig t.val := fun t ↦ (w.2 t).2
  have hex_u : ∃ uCard : ℕ, ∀ ℓ : ↥L, ρ_w.fst {ℓ} ≠ 0 →
      concRegimeIndicator n ℓ.val uCard = true := by
    rcases htrue with hyi | ⟨t, hyt⟩
    · refine ⟨D.policy.unseenTotalCard i c_prev, fun ℓ hℓ ↦ ?_⟩
      obtain ⟨_, _, hm⟩ := fiberJointMeasure_fst_apply_pos hL D φ i w hw ℓ hℓ
      exact hm.2.1.trans hyi
    · refine ⟨D.policy.unseenTotalCard ⟨t.val, lt_trans t.isLt i.isLt⟩
          (fun r ↦ c_prev ⟨r.val, lt_trans r.isLt t.isLt⟩), fun ℓ hℓ ↦ ?_⟩
      obtain ⟨_, _, hm⟩ := fiberJointMeasure_fst_apply_pos hL D φ i w hw ℓ hℓ
      exact (hm.2.2 t).trans hyt
  obtain ⟨uCard, huCard⟩ := hex_u
  let S : Finset ↥L := Finset.univ.filter fun ℓ ↦ ρ_w.fst {ℓ} ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum0 : ∑ ℓ : ↥L, ρ_w.fst {ℓ} = 0 := Finset.sum_eq_zero fun ℓ _ ↦ by
      by_contra hne; have hm : ℓ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hne⟩
      rw [hemp] at hm; exact Finset.notMem_empty ℓ hm
    exact zero_ne_one
      (hsum0.symm.trans (by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]))
  let N : ℕ := 4 * Nat.ceil ((Real.log (n : ℝ)) ^ (5 : ℕ))
  let ℓmin : ↥L := S.min' hS_ne
  have hℓmin_fst : ρ_w.fst {ℓmin} ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hS_sub : S.image Subtype.val ⊆ Finset.Icc ℓmin.val (ℓmin.val + N) := fun v hv ↦ by
    obtain ⟨ℓ, hℓS, rfl⟩ := Finset.mem_image.mp hv
    have hmin_le : ℓmin.val ≤ ℓ.val := Finset.min'_le S ℓ hℓS
    have hdiff := rpow_sub_le_of_concRegime_true hn hmin_le (huCard ℓmin hℓmin_fst)
      (huCard ℓ (Finset.mem_filter.mp hℓS).2)
    exact Finset.mem_Icc.mpr ⟨hmin_le, by omega⟩
  have hS_card : S.card ≤ N + 1 :=
    (Finset.card_image_of_injective S Subtype.val_injective).symm.le.trans
      ((Finset.card_le_card hS_sub).trans_eq (by rw [Nat.card_Icc]; omega))
  have hmi_le := mutualInfo_toReal_le_log_support_card ρ_w S hS_ne fun ℓ hℓ ↦ by
    by_contra hne; exact hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hne⟩)
  exact hmi_le.trans ((Real.log_le_log (Nat.cast_pos.mpr hS_ne.card_pos)
    (by exact_mod_cast hS_card.trans (Nat.le_succ _))).trans
    (log_four_ceil_log_pow_five_add_two_le hn))

/-- **Lemma 3.6, Part 2**:
$I(X; Y_i \mid (Y_0, Z_0), \dots, (Y_{i-1}, Z_{i-1})) \le \log 2 \le 1$. -/
theorem condMutualInfo_regimeInd_le {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) (i : Fin q) :
    let P := (levelTracePMF L hL D φ).toMeasure
    condMutualInfoRVReal levelRV (regimeIndRV n D i) (augPrefixRV n D i) P ≤ Real.log 2 :=
  condMutualInfoRVReal_bool_le_log_two measurable_levelRV.aemeasurable
    (measurable_regimeIndRV n D i).aemeasurable (measurable_augPrefixRV n D i).aemeasurable

end Lemma36StepBounds

end Papers.arxiv_2306_10281

end
