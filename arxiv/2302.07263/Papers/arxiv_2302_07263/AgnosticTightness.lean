module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naren Sarayu Manoj, Nathan Srebro,
   "Interpolation Learning With Minimum Description Length", arXiv:2302.07263 (v1),
   https://arxiv.org/abs/2302.07263v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07263.GeneralizationBounds
public import Papers.arxiv_2302_07263.InfoTheoryBounds
public import Papers.arxiv_2302_07263.LearningSetup
public import Papers.arxiv_2302_07263.MainResults
public import Papers.arxiv_2302_07263.OracleLanguage

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Size
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Tightness of the Agnostic Generalization Guarantee

Formalizes the tightness construction showing that the agnostic mutual-information and
description-length generalization bound (`agnostic_gen_mi`, Lemma `\ref{lemma:agnostic_gen_mi}`)
cannot be improved solely in terms of expected description length: on `zeroUniformSource`
(`X ~ uniformBitSeqMeasure`, `Y = false`), for every `α ∈ (0, 1 / 2]` there is a family of
measurable interpolating learning rules `biasedHashRule α m` whose expected description length per
sample and mutual information per sample both converge to `-Real.logb 2 (1 - α)` while their
population error converges to `α = 1 - 2 ^ (-(-log₂(1 - α)))`.

## Main declarations

- `zeroUniformSource`, `nonAtomicMarginal_zeroUniformSource`, `labelConsistent_zeroUniformSource`:
  uniform bit-sequence distribution with deterministic `false` label.
- `biasTableB`, `biasTableP`, `biasTableQ`, `biasSeedLen`, `exists_biased_hash_table`:
  probabilistic-method construction of biased hash tables with per-row empirical `true`-density
  within `1 / m` of `p / q` and universal all-`false` `m`-subset interpolation.
- `evalBiasTable`, `firstBiasTable`, `biasHashEval`, `primrec_biasHashEval`,
  `computable_biasHashEval`, `biasHashCode`, `biasedHashProg`, `biasedHashSeed`, `biasedHashRule`:
  computable prefix evaluator and measurable interpolating learning rule.
- `C_bias`, `isInterpolatingRule_biasedHashRule`, `integrable_length_biasedHashRule`,
  `biasedHashRule_length_le_approx`, `biasedHashRule_length_le`,
  `tendsto_ruleError_biasedHashRule`: interpolation, integrability, length bounds, and error limit.
- `agnostic_gen_mi_tight`: tightness of `agnostic_gen_mi`.

## Source correspondence

`paper_generalization.tex` (line 86, "Tightness of Agnostic
Generalization Guarantee", `arXiv:2302.07263v1`).

## Formalization Notes

* `paper_generalization.tex` (line 86 of `arXiv:2302.07263v1`): the source writes `\log(1-\alpha)`
  (which is negative for `0 < \alpha \le 1/2`) in `O(m \log(1-\alpha) + \log m)` and in the
  right-hand side of Lemma `\ref{lemma:agnostic_gen_mi}`, omitting the minus sign in
  `-\log(1-\alpha)` for positive description length and in `1 - 2^{-(-\log(1-\alpha))} = \alpha`.
-/

public section

namespace Papers.arxiv_2302_07263

open Computability InformationTheory MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal

/-! ### 1. Zero-label uniform bit-sequence distribution (`zeroUniformSource`) -/

section ZeroUniformSource

/-- Uniform bit-sequence distribution on `ℕ → Bool` paired with deterministic label `false`. -/
noncomputable def zeroUniformSource : Measure ((ℕ → Bool) × Bool) :=
  uniformBitSeqMeasure.map fun x ↦ (x, false)

lemma zeroUniformSource_def :
    zeroUniformSource = uniformBitSeqMeasure.map fun x ↦ (x, false) := by rfl

private lemma measurable_pair_false : Measurable fun x : ℕ → Bool ↦ (x, false) :=
  measurable_id.prodMk measurable_const

/-- `zeroUniformSource` is a probability measure on `(ℕ → Bool) × Bool`. -/
instance instIsProbabilityMeasureZeroUniformSource : IsProbabilityMeasure zeroUniformSource :=
  ⟨by rw [zeroUniformSource_def, Measure.map_apply measurable_pair_false MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The input marginal of `zeroUniformSource` is `uniformBitSeqMeasure`. -/
@[simp] theorem fst_zeroUniformSource : zeroUniformSource.fst = uniformBitSeqMeasure := by
  rw [Measure.fst, zeroUniformSource_def, Measure.map_map measurable_fst measurable_pair_false]
  exact Measure.map_id

/-- `zeroUniformSource` has a non-atomic input marginal. -/
theorem nonAtomicMarginal_zeroUniformSource : NonAtomicMarginal zeroUniformSource := by
  rw [nonAtomicMarginal_def, fst_zeroUniformSource]; exact prod_uniformBitSeqMeasure_diag

/-- `zeroUniformSource` is label-consistent. -/
theorem labelConsistent_zeroUniformSource : LabelConsistent zeroUniformSource :=
  nonAtomicMarginal_zeroUniformSource.labelConsistent

/-- Under `zeroUniformSource`, the label is almost surely `false`. -/
theorem ae_snd_zeroUniformSource : ∀ᵐ xy ∂zeroUniformSource, xy.2 = false := by
  refine ae_iff.mpr ?_
  have hm : MeasurableSet {xy : (ℕ → Bool) × Bool | ¬xy.2 = false} :=
    (measurable_snd (measurableSet_singleton false)).compl
  rw [zeroUniformSource_def, Measure.map_apply measurable_pair_false hm,
    show (fun x : ℕ → Bool ↦ (x, false)) ⁻¹' {xy : (ℕ → Bool) × Bool | ¬xy.2 = false} = ∅ by
      ext x; simp, measure_empty]

/-- Under an `m`-fold i.i.d. sample from `zeroUniformSource`, all labels are a.s. `false`. -/
theorem ae_sample_snd_zeroUniformSource (m : ℕ) :
    ∀ᵐ S ∂(iidSampleMeasure zeroUniformSource m), ∀ i : Fin m, (S i).2 = false := by
  rw [ae_all_iff]; intro i; refine ae_iff.mpr ?_
  have hm : MeasurableSet {xy : (ℕ → Bool) × Bool | ¬xy.2 = false} :=
    (measurable_snd (measurableSet_singleton false)).compl
  rw [show {S : Fin m → (ℕ → Bool) × Bool | ¬(S i).2 = false} =
        (Function.eval i) ⁻¹' {xy : (ℕ → Bool) × Bool | ¬xy.2 = false} from rfl,
    ← Measure.map_apply (measurable_pi_apply i) hm, map_eval_iidSampleMeasure i]
  exact ae_iff.mp ae_snd_zeroUniformSource

/-- Under `zeroUniformSource`, `popError` equals `uniformBitSeqMeasure.real {x | eval = true}`. -/
theorem popError_zeroUniformSource (p : List Bool) :
    popError zeroUniformSource p = uniformBitSeqMeasure.real {x | evalProgBool p x = true} := by
  have hm : MeasurableSet {xy : (ℕ → Bool) × Bool | evalProgBool p xy.1 ≠ xy.2} :=
    ((measurable_evalProgBool p).comp measurable_fst).prodMk measurable_snd
      (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 ≠ q.2})
  rw [popError_eq_measureReal, Measure.real, zeroUniformSource_def,
    Measure.map_apply measurable_pair_false hm,
    show (fun x : ℕ → Bool ↦ (x, false)) ⁻¹'
        {xy : (ℕ → Bool) × Bool | evalProgBool p xy.1 ≠ xy.2} =
        {x | evalProgBool p x = true} by ext x; simp]; rfl

/-- If `evalProgBool p` depends only on the first `b` bits via `H`, `popError` equals the
empirical `true`-density of `H`. -/
theorem popError_eq_card_div_pow_of_dependsOn_prefix {p : List Bool} {b : ℕ}
    {H : (Fin b → Bool) → Bool}
    (hp : ∀ x : ℕ → Bool, evalProgBool p x = H (fun j : Fin b ↦ x j.1)) :
    popError zeroUniformSource p =
      ((Finset.univ.filter (fun w : Fin b → Bool ↦ H w = true)).card : ℝ) / (2 : ℝ) ^ b := by
  classical
  rw [popError_zeroUniformSource]
  let F : Finset (Fin b → Bool) := Finset.univ.filter fun w : Fin b → Bool ↦ H w = true
  let cyl (w : Fin b → Bool) : Set (ℕ → Bool) := {x | ∀ j : Fin b, x j.1 = w j}
  have heq : {x : ℕ → Bool | evalProgBool p x = true} = ⋃ w ∈ F, cyl w := by
    ext x; simp only [Set.mem_ofPred_eq, hp x, Set.mem_iUnion, F, Finset.mem_filter,
      Finset.mem_univ, true_and, cyl, exists_prop]
    exact ⟨fun hx ↦ ⟨fun j ↦ x j.1, hx, fun _ ↦ rfl⟩,
      fun ⟨w, hw, hxw⟩ ↦ by rwa [show (fun j : Fin b ↦ x j.1) = w from funext hxw]⟩
  have hmeas : ∀ w ∈ F, MeasurableSet (cyl w) := fun w _ ↦ by
    rw [show cyl w = ⋂ j : Fin b, (fun x : ℕ → Bool ↦ x j.1) ⁻¹' {w j} from by ext x; simp [cyl]]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply (j : ℕ)) (measurableSet_singleton _)
  have hdisj : Set.PairwiseDisjoint (↑F : Set (Fin b → Bool)) cyl := fun w₁ _ w₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    exact hne (funext fun j ↦ (hx₁ j).symm.trans (hx₂ j))
  rw [Measure.real, heq, measure_biUnion_finset hdisj hmeas,
    Finset.sum_congr rfl fun w _ ↦ uniformBitSeqMeasure_cylinder w, Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, inv_pow, div_eq_mul_inv]

end ZeroUniformSource

/-! ### 2. Probabilistic-method existence of balanced interpolating biased hash tables -/

section BiasedHashTableExists

/-- Prefix length `b = 2 * m + 20` used in the biased hash-table construction. -/
def biasTableB (m : ℕ) : ℕ := 2 * m + 20
lemma biasTableB_def (m : ℕ) : biasTableB m = 2 * m + 20 := by rfl

/-- Rational probability denominator `q = 2 * m` for `α_m = p_m / q_m`. -/
def biasTableQ (m : ℕ) : ℕ := 2 * m
lemma biasTableQ_def (m : ℕ) : biasTableQ m = 2 * m := by rfl

/-- Rational probability numerator `p = max 1 ⌊α * (2 * m)⌋₊` for `α_m = p_m / q_m`. -/
noncomputable def biasTableP (α : ℝ) (m : ℕ) : ℕ := max 1 ⌊α * (2 * m)⌋₊
lemma biasTableP_def (α : ℝ) (m : ℕ) : biasTableP α m = max 1 ⌊α * (2 * m)⌋₊ := by rfl

/-- Prescribed seed length `⌈m * (-log₂(1 - p / q)) + log₂(m * b + 3) + 2⌉₊`. -/
noncomputable def biasSeedLen (m b p q : ℕ) : ℕ :=
  ⌈(m : ℝ) * (-Real.logb 2 (1 - (p : ℝ) / q)) + Real.logb 2 ((m : ℝ) * b + 3) + 2⌉₊
lemma biasSeedLen_def (m b p q : ℕ) : biasSeedLen m b p q =
    ⌈(m : ℝ) * (-Real.logb 2 (1 - (p : ℝ) / q)) + Real.logb 2 ((m : ℝ) * b + 3) + 2⌉₊ := by rfl

lemma one_le_biasTableP (α : ℝ) (m : ℕ) : 1 ≤ biasTableP α m := by
  rw [biasTableP_def]; exact le_max_left 1 _

lemma biasTableP_le_self {α : ℝ} (hα1 : α ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    biasTableP α m ≤ m := by
  rw [biasTableP_def]
  exact max_le hm (Nat.floor_le_of_le (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith))

lemma two_mul_biasTableP_le_biasTableQ {α : ℝ} (hα1 : α ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    2 * biasTableP α m ≤ biasTableQ m := by
  rw [biasTableQ_def]; exact Nat.mul_le_mul_left 2 (biasTableP_le_self hα1 hm)

lemma abs_biasTableP_div_biasTableQ_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) {m : ℕ}
    (hm : 1 ≤ m) : |(biasTableP α m : ℝ) / biasTableQ m - α| ≤ 1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hden : (0 : ℝ) < 2 * m := by positivity
  rw [biasTableP_def, biasTableQ_def]
  by_cases hfl : 1 ≤ ⌊α * (2 * (m : ℝ))⌋₊
  · rw [max_eq_right hfl, abs_le]; push_cast
    have hlo := sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (α * (2 * (m : ℝ))))
    have hhi := Nat.floor_le (by positivity : 0 ≤ α * (2 * (m : ℝ)))
    have hdiv : ((⌊α * (2 * (m : ℝ))⌋₊ : ℝ) / (2 * (m : ℝ)) - α) * (2 * (m : ℝ)) =
        (⌊α * (2 * (m : ℝ))⌋₊ : ℝ) - α * (2 * (m : ℝ)) := by field_simp [hm_pos.ne']
    have h1 : (1 / (2 * (m : ℝ))) * (2 * (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
    exact ⟨le_of_mul_le_mul_right (by linarith) hden, le_of_mul_le_mul_right (by linarith) hden⟩
  · rw [show ⌊α * (2 * (m : ℝ))⌋₊ = 0 by omega, max_eq_left (Nat.zero_le 1)]
    have hlt1 : α * (2 * (m : ℝ)) < 1 := by
      by_contra hge; rw [not_lt] at hge
      have : 1 ≤ ⌊α * (2 * (m : ℝ))⌋₊ := Nat.le_floor (by simpa using hge); omega
    have hα_lt : α < 1 / (2 * (m : ℝ)) := (lt_div_iff₀ hden).mpr hlt1
    push_cast; rw [abs_le]; constructor <;> linarith

lemma biasTableP_div_biasTableQ_le {α : ℝ} (hα0 : 0 < α) {m : ℕ} (hm : ⌈1 / (2 * α)⌉₊ ≤ m) :
    (biasTableP α m : ℝ) / biasTableQ m ≤ α := by
  have hm_ge : 1 / (2 * α) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have h1_le : (1 : ℝ) ≤ α * (2 * (m : ℝ)) := by linarith [(div_le_iff₀ (by positivity)).mp hm_ge]
  have hm1 : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; simp only [Nat.cast_zero, mul_zero] at h1_le; linarith
  have hfl : 1 ≤ ⌊α * (2 * (m : ℝ))⌋₊ := Nat.le_floor (by simpa using h1_le)
  rw [biasTableP_def, biasTableQ_def, max_eq_right hfl, div_le_iff₀ (by positivity)]
  push_cast; exact (Nat.floor_le (by positivity)).trans_eq (by ring)

private lemma biasSeedLen_lt_add_three {m b p q : ℕ} (h1θ_pos : 0 < 1 - (p : ℝ) / q)
    (h1θ_lt1 : 1 - (p : ℝ) / q < 1) : (biasSeedLen m b p q : ℝ) <
      (m : ℝ) * (-Real.logb 2 (1 - (p : ℝ) / q)) + Real.logb 2 ((m : ℝ) * b + 3) + 3 := by
  have hlog_nn : 0 ≤ -Real.logb 2 (1 - (p : ℝ) / q) :=
    (neg_pos.mpr (Real.logb_neg (by norm_num) h1θ_pos h1θ_lt1)).le
  have hmb_nn : (0 : ℝ) ≤ (m : ℝ) * b := by positivity
  have hnn : 0 ≤ (m : ℝ) * (-Real.logb 2 (1 - (p : ℝ) / q)) +
      Real.logb 2 ((m : ℝ) * b + 3) + 2 := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) ≤ (m : ℝ) * b + 3)
    nlinarith
  rw [biasSeedLen_def]; linarith [Nat.ceil_lt_add_one hnn]

private lemma balanced_iff_nat {c m p q powB : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (hpow : 1 ≤ powB) :
    |(c : ℝ) / powB - (p : ℝ) / q| ≤ 1 / (m : ℝ) ↔
      c * m * q ≤ p * m * powB + q * powB ∧ p * m * powB ≤ c * m * q + q * powB := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpow_pos : (0 : ℝ) < powB := Nat.cast_pos.mpr hpow
  have hden : (0 : ℝ) < (m : ℝ) * q * powB := by positivity
  have hprod : ((c : ℝ) / powB - (p : ℝ) / q) * ((m : ℝ) * q * powB) =
      (c : ℝ) * m * q - (p : ℝ) * m * powB := by field_simp [hq_pos.ne', hpow_pos.ne']
  have h1 : (1 / (m : ℝ)) * ((m : ℝ) * q * powB) = (q : ℝ) * powB := by field_simp [hm_pos.ne']
  rw [abs_le]; refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨hhiN, hloN⟩ ↦ ?_⟩
  · have hlo' := (mul_le_mul_of_nonneg_right hlo hden.le).trans_eq (by rw [hprod])
    have hhi' := (mul_le_mul_of_nonneg_right hhi hden.le).trans_eq' (by rw [hprod])
    rw [neg_mul, h1] at hlo'; rw [h1] at hhi'
    exact ⟨by exact_mod_cast (by linarith : (c : ℝ) * m * q ≤ p * m * powB + q * powB),
      by exact_mod_cast (by linarith : (p : ℝ) * m * powB ≤ c * m * q + q * powB)⟩
  · have hhiR : (c : ℝ) * m * q ≤ (p : ℝ) * m * powB + q * powB := by exact_mod_cast hhiN
    have hloR : (p : ℝ) * m * powB ≤ (c : ℝ) * m * q + q * powB := by exact_mod_cast hloN
    exact ⟨le_of_mul_le_mul_right (by rw [hprod, neg_mul, h1]; linarith) hden,
      le_of_mul_le_mul_right (by rw [hprod, h1]; linarith) hden⟩

private lemma choose_le_pow_self : ∀ n m : ℕ, n.choose m ≤ n ^ m
  | 0, 0 | 0, _ + 1 | _ + 1, 0 => by simp
  | n + 1, m + 1 => calc
    (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) := Nat.choose_succ_succ n m
    _ ≤ n ^ m + n ^ (m + 1) := Nat.add_le_add (choose_le_pow_self n m)
        (choose_le_pow_self n (m + 1))
    _ = n ^ m * (n + 1) := by rw [Nat.pow_succ]; ring
    _ ≤ (n + 1) ^ m * (n + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) m)
    _ = (n + 1) ^ (m + 1) := (Nat.pow_succ (n + 1) m).symm

private lemma pow_four_le_24_mul_two_pow : ∀ m : ℕ, m ^ 4 ≤ 24 * 2 ^ m
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | m + 8 => by
    have ih := pow_four_le_24_mul_two_pow (m + 7); have hm7 : 7 ≤ m + 7 := by omega
    have h2 : 7 * (m + 7) ≤ (m + 7) ^ 2 := by nlinarith
    have h3 : 7 * (m + 7) ^ 2 ≤ (m + 7) ^ 3 := by nlinarith
    have h4 : 7 * (m + 7) ^ 3 ≤ (m + 7) ^ 4 := by nlinarith
    have hstep : (m + 8) ^ 4 ≤ 2 * (m + 7) ^ 4 := by
      have : (m + 8) ^ 4 = (m + 7 + 1) ^ 4 := rfl; nlinarith
    have h2pow : 2 ^ (m + 8) = 2 * 2 ^ (m + 7) := by
      rw [show m + 8 = (m + 7) + 1 by omega, Nat.pow_succ]; ring
    linarith

private lemma sum_ite_forall_prod_bias {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (P : α → β → Prop) [DecidableRel P] [DecidablePred fun g : α → β ↦ ∀ a, P a (g a)]
    (f : α → β → ℝ) :
    (∑ g : α → β, if ∀ a, P a (g a) then ∏ a, f a (g a) else 0) =
      ∏ a : α, ∑ b : β, if P a b then f a b else 0 := by
  rw [Fintype.prod_sum (fun a b ↦ if P a b then f a b else 0)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : ∀ a, P a (g a)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h]
    exact Finset.prod_congr rfl fun a _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hg a) h).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg]; push Not at hg; rcases hg with ⟨a₀, ha₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ a₀)
      (ite_eq_right_iff.mpr fun h ↦ absurd h ha₀)).symm

private lemma ite_exists_le_sum {α β : Type*} {s : Finset β}
    (P : α → β → Prop) [DecidablePred fun g ↦ ∃ x ∈ s, P g x]
    [∀ g x, Decidable (P g x)] {W : α → ℝ} (hW : ∀ g, 0 ≤ W g) (g : α) :
    (if ∃ x ∈ s, P g x then W g else 0) ≤ ∑ x ∈ s, if P g x then W g else 0 := by
  have hnn : ∀ x, 0 ≤ if P g x then W g else 0 := fun x ↦ by
    split_ifs <;> [exact hW g; exact le_rfl]
  by_cases h : ∃ x ∈ s, P g x
  · rcases h with ⟨x₀, hx₀, hp⟩
    exact (ite_eq_left_iff.mpr fun hc ↦ absurd ⟨x₀, hx₀, hp⟩ hc).trans_le
      ((ite_eq_left_iff.mpr fun hc ↦ absurd hp hc).symm.trans_le
        (Finset.single_le_sum (fun x _ ↦ hnn x) hx₀))
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]; exact Finset.sum_nonneg fun x _ ↦ hnn x

private noncomputable def rowWBias (b : ℕ) (θ : ℝ) (H : (Fin b → Bool) → Bool) : ℝ :=
  ∏ x : Fin b → Bool, cond (H x) θ (1 - θ)

private noncomputable def tableWBias (b r : ℕ) (θ : ℝ)
    (G : (Fin r → Bool) → (Fin b → Bool) → Bool) : ℝ := ∏ s : Fin r → Bool, rowWBias b θ (G s)

private lemma rowWBias_nonneg {b : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (H : (Fin b → Bool) → Bool) : 0 ≤ rowWBias b θ H :=
  Finset.prod_nonneg fun x _ ↦ by cases H x <;> [exact sub_nonneg.mpr hθ1; exact hθ0]

private lemma tableWBias_nonneg {b r : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (G : (Fin r → Bool) → (Fin b → Bool) → Bool) : 0 ≤ tableWBias b r θ G :=
  Finset.prod_nonneg fun s _ ↦ rowWBias_nonneg hθ0 hθ1 (G s)

private lemma rowWBias_sum_one (b : ℕ) (θ : ℝ) :
    ∑ H : (Fin b → Bool) → Bool, rowWBias b θ H = 1 := by
  dsimp [rowWBias]; rw [← Fintype.prod_sum (fun (_ : Fin b → Bool) (β : Bool) ↦ cond β θ (1 - θ))]
  convert Finset.prod_const_one with x; rw [Fintype.sum_bool]; simp

private lemma tableWBias_sum_one (b r : ℕ) (θ : ℝ) :
    ∑ G : (Fin r → Bool) → (Fin b → Bool) → Bool, tableWBias b r θ G = 1 := by
  dsimp [tableWBias]; rw [← Fintype.prod_sum (fun (_ : Fin r → Bool) H ↦ rowWBias b θ H)]
  exact Finset.prod_eq_one fun _ _ ↦ rowWBias_sum_one b θ

private lemma rowWBias_sum_all_false {b : ℕ} (θ : ℝ) (A : Finset (Fin b → Bool)) :
    (∑ H : (Fin b → Bool) → Bool,
      if ∀ x ∈ A, H x = false then rowWBias b θ H else 0) = (1 - θ) ^ A.card := by
  classical
  dsimp [rowWBias]
  rw [sum_ite_forall_prod_bias (fun x β ↦ x ∈ A → β = false) (fun _ β ↦ cond β θ (1 - θ))]
  have hterm : ∀ x : Fin b → Bool,
      (∑ β : Bool, if x ∈ A → β = false then cond β θ (1 - θ) else 0) =
        if x ∈ A then 1 - θ else 1 := fun x ↦ by
    rw [Fintype.sum_bool]; by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma rowWBias_variance_identity (b : ℕ) (θ : ℝ) :
    ∑ H : (Fin b → Bool) → Bool, rowWBias b θ H *
      (((Finset.univ.filter (fun x : Fin b → Bool ↦ H x = true)).card : ℝ) /
        (2 : ℝ) ^ b - θ) ^ 2 = θ * (1 - θ) / (2 : ℝ) ^ b := by
  classical
  let Z (x : Fin b → Bool) (H : (Fin b → Bool) → Bool) : ℝ := (if H x then (1 : ℝ) else 0) - θ
  have hN : (Fintype.card (Fin b → Bool) : ℝ) = (2 : ℝ) ^ b := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; push_cast; rfl
  have hN_ne : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero b two_ne_zero
  have hdiff : ∀ H, ((Finset.univ.filter (fun x : Fin b → Bool ↦ H x = true)).card : ℝ) /
      (2 : ℝ) ^ b - θ = (∑ x : Fin b → Bool, Z x H) / (2 : ℝ) ^ b := fun H ↦ by
    have hsumZ : ∑ x : Fin b → Bool, Z x H = ((Finset.univ.filter
        (fun x : Fin b → Bool ↦ H x = true)).card : ℝ) - (2 : ℝ) ^ b * θ := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
      congr 1; rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun x _ ↦ by cases H x <;> simp
    rw [hsumZ, sub_div, mul_div_cancel_left₀ _ hN_ne]
  have hcross : ∀ x y : Fin b → Bool, x ≠ y →
      ∑ H : (Fin b → Bool) → Bool, rowWBias b θ H * (Z x H * Z y H) = 0 := fun x y hxy ↦ by
    have hprod : ∀ H, rowWBias b θ H * (Z x H * Z y H) = ∏ z : Fin b → Bool,
        cond (H z) θ (1 - θ) * (if z = x then (if H z then (1 : ℝ) else 0) - θ else 1) *
          (if z = y then (if H z then (1 : ℝ) else 0) - θ else 1) := fun H ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ x (fun z ↦ (if H z then (1 : ℝ) else 0) - θ),
        Finset.prod_ite_eq' Finset.univ y (fun z ↦ (if H z then (1 : ℝ) else 0) - θ)]
      simp [rowWBias, Z, mul_assoc]
    simp_rw [hprod]; rw [← Fintype.prod_sum (fun z β ↦ cond β θ (1 - θ) *
      (if z = x then (if β then (1 : ℝ) else 0) - θ else 1) *
      (if z = y then (if β then (1 : ℝ) else 0) - θ else 1))]
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_; rw [Fintype.sum_bool]; simp [hxy]; ring
  have hdiag : ∀ x : Fin b → Bool,
      ∑ H : (Fin b → Bool) → Bool, rowWBias b θ H * (Z x H * Z x H) = θ * (1 - θ) := fun x ↦ by
    have hprod : ∀ H, rowWBias b θ H * (Z x H * Z x H) = ∏ z : Fin b → Bool, cond (H z) θ (1 - θ) *
        (if z = x then ((if H z then (1 : ℝ) else 0) - θ) ^ 2 else 1) := fun H ↦ by
      rw [Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ x (fun z ↦ ((if H z then (1 : ℝ) else 0) - θ) ^ 2)]
      simp [rowWBias, Z, sq]
    simp_rw [hprod]; rw [← Fintype.prod_sum (fun z β ↦ cond β θ (1 - θ) *
      (if z = x then ((if β then (1 : ℝ) else 0) - θ) ^ 2 else 1))]
    refine (Finset.prod_eq_single x (fun z _ hzx ↦ by rw [Fintype.sum_bool]; simp [hzx])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)).trans ?_; rw [Fintype.sum_bool]; simp; ring
  have hsq : ∑ H : (Fin b → Bool) → Bool, rowWBias b θ H * (∑ x : Fin b → Bool, Z x H) ^ 2 =
      (2 : ℝ) ^ b * (θ * (1 - θ)) := calc
    _ = ∑ H, rowWBias b θ H * ∑ x, ∑ y, Z x H * Z y H :=
        Finset.sum_congr rfl fun H _ ↦ by rw [sq, Finset.sum_mul_sum]
    _ = ∑ x, ∑ y, ∑ H, rowWBias b θ H * (Z x H * Z y H) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ _x : Fin b → Bool, θ * (1 - θ) := Finset.sum_congr rfl fun x _ ↦
        (Finset.sum_eq_single x (fun y _ hyx ↦ hcross x y hyx.symm)
          (fun hx ↦ absurd (Finset.mem_univ x) hx)).trans (hdiag x)
    _ = (2 : ℝ) ^ b * (θ * (1 - θ)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  calc ∑ H, rowWBias b θ H * (((Finset.univ.filter
        (fun x : Fin b → Bool ↦ H x = true)).card : ℝ) / (2 : ℝ) ^ b - θ) ^ 2
      = (∑ H, rowWBias b θ H * (∑ x, Z x H) ^ 2) / ((2 : ℝ) ^ b) ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun H _ ↦ by rw [hdiff H, div_pow, mul_div_assoc']
    _ = ((2 : ℝ) ^ b * (θ * (1 - θ))) / ((2 : ℝ) ^ b) ^ 2 := by rw [hsq]
    _ = θ * (1 - θ) / (2 : ℝ) ^ b := by field_simp [hN_ne]

private lemma bad_density_sum_lt_half {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hpq : 2 * p ≤ q) :
    let b := biasTableB m; let r := biasSeedLen m b p q; let θ : ℝ := (p : ℝ) / q
    let badRow (H : (Fin b → Bool) → Bool) : Prop := 1 / (m : ℝ) <
      |((Finset.univ.filter (fun x : Fin b → Bool ↦ H x = true)).card : ℝ) / (2 : ℝ) ^ b - θ|
    (∑ G : (Fin r → Bool) → (Fin b → Bool) → Bool,
      if ∃ s : Fin r → Bool, badRow (G s) then tableWBias b r θ G else 0) < 1 / 2 := by
  classical
  intro b r θ badRow
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega); have hθ0 : 0 < θ := by positivity
  have h2p_q : (2 : ℝ) * p ≤ q := by exact_mod_cast hpq
  have hθ_half : θ ≤ 1 / 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
  have hrowW_nn : ∀ H, 0 ≤ rowWBias b θ H := rowWBias_nonneg hθ0.le (by linarith)
  have hW_nn : ∀ G, 0 ≤ tableWBias b r θ G := tableWBias_nonneg hθ0.le (by linarith)
  have hlog_le1 : -Real.logb 2 (1 - θ) ≤ 1 := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ 1 - θ)
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)] at hle; linarith
  have hr_lt : (r : ℝ) < (m : ℝ) + Real.logb 2 ((m : ℝ) * b + 3) + 3 := by
    have := biasSeedLen_lt_add_three (m := m) (b := b) (by linarith : 0 < 1 - θ) (by linarith)
    nlinarith
  have hsingle_row : ∑ H : (Fin b → Bool) → Bool, (if badRow H then rowWBias b θ H else 0) ≤
      (m : ℝ) ^ 2 * (θ * (1 - θ)) / (2 : ℝ) ^ b := by
    have hpt : ∀ H, (if badRow H then rowWBias b θ H else 0) ≤ (m : ℝ) ^ 2 * (rowWBias b θ H *
        (((Finset.univ.filter (fun x : Fin b → Bool ↦ H x = true)).card : ℝ) /
          (2 : ℝ) ^ b - θ) ^ 2) := fun H ↦ by
      by_cases hH : badRow H
      · simp only [hH, ↓reduceIte]
        have h1 : (1 / (m : ℝ)) ^ 2 ≤ (((Finset.univ.filter
            (fun x : Fin b → Bool ↦ H x = true)).card : ℝ) / (2 : ℝ) ^ b - θ) ^ 2 := by
          rw [← sq_abs (_ - θ)]; exact pow_le_pow_left₀ (by positivity) hH.le 2
        rw [div_pow, one_pow, div_le_iff₀ (by positivity)] at h1; nlinarith [hrowW_nn H]
      · simp only [hH, ↓reduceIte]; positivity [hrowW_nn H]
    refine (Finset.sum_le_sum fun H _ ↦ hpt H).trans_eq ?_
    rw [← Finset.mul_sum, rowWBias_variance_identity b θ]; ring
  have hmarg : ∀ s₀ : Fin r → Bool, (∑ G : (Fin r → Bool) → (Fin b → Bool) → Bool,
      if badRow (G s₀) then tableWBias b r θ G else 0) =
      ∑ H, if badRow H then rowWBias b θ H else 0 := fun s₀ ↦ by
    trans ∑ G : (Fin r → Bool) → (Fin b → Bool) → Bool,
        if ∀ s, s = s₀ → badRow (G s) then ∏ s, rowWBias b θ (G s) else 0
    · exact Finset.sum_congr rfl fun G _ ↦ if_congr ⟨fun h _ e ↦ e ▸ h, fun h ↦ h s₀ rfl⟩ rfl rfl
    · rw [sum_ite_forall_prod_bias (fun s H ↦ s = s₀ → badRow H) (fun _ H ↦ rowWBias b θ H)]
      refine (Finset.prod_eq_single s₀ (fun s _ hs ↦ (Finset.sum_congr rfl fun H _ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (fun e ↦ absurd e hs) h).trans (rowWBias_sum_one b θ))
        (fun h ↦ absurd (Finset.mem_univ s₀) h)).trans (by simp)
  have hpt : ∀ G, (if ∃ s : Fin r → Bool, badRow (G s) then tableWBias b r θ G else 0) ≤
      ∑ s : Fin r → Bool, if badRow (G s) then tableWBias b r θ G else 0 := fun G ↦ by
    have hnn : ∀ s, 0 ≤ if badRow (G s) then tableWBias b r θ G else 0 := fun s ↦ by
      split_ifs <;> [exact hW_nn G; exact le_rfl]
    by_cases hG : ∃ s : Fin r → Bool, badRow (G s)
    · rcases hG with ⟨s₀, hs₀⟩
      exact (ite_eq_left_iff.mpr fun hc ↦ absurd ⟨s₀, hs₀⟩ hc).trans_le
        ((ite_eq_left_iff.mpr fun hc ↦ absurd hs₀ hc).symm.trans_le
          (Finset.single_le_sum (fun s _ ↦ hnn s) (Finset.mem_univ s₀)))
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hG]; exact Finset.sum_nonneg fun s _ ↦ hnn s
  have hsum_le : (∑ G, if ∃ s : Fin r → Bool, badRow (G s) then tableWBias b r θ G else 0) ≤
      (2 : ℝ) ^ r * ((m : ℝ) ^ 2 * (θ * (1 - θ)) / (2 : ℝ) ^ b) := calc
    _ ≤ ∑ G, ∑ s : Fin r → Bool, if badRow (G s) then tableWBias b r θ G else 0 :=
        Finset.sum_le_sum fun G _ ↦ hpt G
    _ = ∑ s : Fin r → Bool, ∑ G, if badRow (G s) then tableWBias b r θ G else 0 := Finset.sum_comm
    _ = ∑ _s : Fin r → Bool, ∑ H, if badRow H then rowWBias b θ H else 0 :=
        Finset.sum_congr rfl fun s _ ↦ hmarg s
    _ ≤ ∑ _s : Fin r → Bool, ((m : ℝ) ^ 2 * (θ * (1 - θ)) / (2 : ℝ) ^ b) :=
        Finset.sum_le_sum fun _ _ ↦ hsingle_row
    _ = (2 : ℝ) ^ r * ((m : ℝ) ^ 2 * (θ * (1 - θ)) / (2 : ℝ) ^ b) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]; push_cast; rfl
  have h2r_lt : (2 : ℝ) ^ r < 8 * ((m : ℝ) * b + 3) * (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast (2 : ℝ) r]
    calc (2 : ℝ) ^ (r : ℝ) < (2 : ℝ) ^ ((m : ℝ) + Real.logb 2 ((m : ℝ) * b + 3) + 3) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hr_lt
      _ = 8 * ((m : ℝ) * b + 3) * (2 : ℝ) ^ m := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
            show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, Real.rpow_natCast]; ring
  have hmb_le : (m : ℝ) * b + 3 ≤ 25 * (m : ℝ) ^ 2 := by
    have hb_eq : (b : ℝ) = 2 * (m : ℝ) + 20 := by dsimp [b]; rw [biasTableB_def]; push_cast; ring
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hb_eq]; nlinarith
  have hm4_le : (m : ℝ) ^ 4 ≤ 24 * (2 : ℝ) ^ m := by exact_mod_cast pow_four_le_24_mul_two_pow m
  have hnum_lt : (2 : ℝ) ^ r * (m : ℝ) ^ 2 < 2 * (2 : ℝ) ^ b := by
    have hb_eq : (2 : ℝ) ^ b = 2 ^ 20 * (2 : ℝ) ^ (2 * m) := by
      dsimp [b]; rw [biasTableB_def, pow_add, mul_comm (2 ^ 20)]
    have h2m_sq : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [← pow_add, two_mul]
    calc (2 : ℝ) ^ r * (m : ℝ) ^ 2 < (8 * ((m : ℝ) * b + 3) * (2 : ℝ) ^ m) * (m : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right h2r_lt (by positivity)
      _ ≤ 8 * (25 * (m : ℝ) ^ 2) * (2 : ℝ) ^ m * (m : ℝ) ^ 2 := by gcongr
      _ = 200 * (m : ℝ) ^ 4 * (2 : ℝ) ^ m := by ring
      _ ≤ 200 * (24 * (2 : ℝ) ^ m) * (2 : ℝ) ^ m := by gcongr
      _ = 4800 * (2 : ℝ) ^ (2 * m) := by rw [mul_assoc, mul_assoc, h2m_sq]; ring
      _ < 2 * (2 : ℝ) ^ b := by
          rw [hb_eq]; norm_num; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * m) by positivity]
  have hθ_prod : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  calc (∑ G, if ∃ s : Fin r → Bool, badRow (G s) then tableWBias b r θ G else 0)
      ≤ (2 : ℝ) ^ r * ((m : ℝ) ^ 2 * (θ * (1 - θ)) / (2 : ℝ) ^ b) := hsum_le
    _ ≤ (2 : ℝ) ^ r * ((m : ℝ) ^ 2 * (1 / 4) / (2 : ℝ) ^ b) := by gcongr
    _ = ((2 : ℝ) ^ r * (m : ℝ) ^ 2) / (4 * (2 : ℝ) ^ b) := by ring
    _ < (2 * (2 : ℝ) ^ b) / (4 * (2 : ℝ) ^ b) := div_lt_div_of_pos_right hnum_lt (by positivity)
    _ = 1 / 2 := by field_simp [pow_ne_zero b (by norm_num : (2 : ℝ) ≠ 0)]; ring

private lemma bad_interp_sum_lt_half {m p q : ℕ} (hp : 1 ≤ p) (hpq : 2 * p ≤ q) :
    let b := biasTableB m; let r := biasSeedLen m b p q; let θ : ℝ := (p : ℝ) / q
    let subsets : Finset (Finset (Fin b → Bool)) := Finset.powersetCard m Finset.univ
    (∑ G : (Fin r → Bool) → (Fin b → Bool) → Bool,
      if ∃ A ∈ subsets, ∀ s : Fin r → Bool, ¬∀ x ∈ A, G s x = false
      then tableWBias b r θ G else 0) < 1 / 2 := by
  classical
  intro b r θ subsets
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega); have hθ0 : 0 < θ := by positivity
  have h2p_q : (2 : ℝ) * p ≤ q := by exact_mod_cast hpq
  have hθ_half : θ ≤ 1 / 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ := by linarith
  have h1θ_lt1 : 1 - θ < 1 := by linarith
  have hW_nn : ∀ G, 0 ≤ tableWBias b r θ G := tableWBias_nonneg hθ0.le (by linarith)
  have hr_ge : (m : ℝ) * (-Real.logb 2 (1 - θ)) + Real.logb 2 ((m : ℝ) * b + 3) + 2 ≤ r := by
    rw [show r = biasSeedLen m b p q from rfl, biasSeedLen_def]; exact Nat.le_ceil _
  let badSubset (A : Finset (Fin b → Bool)) (G : (Fin r → Bool) → (Fin b → Bool) → Bool) : Prop :=
    ∀ s : Fin r → Bool, ¬∀ x ∈ A, G s x = false
  have hsub_sum : ∀ A ∈ subsets, (∑ G : (Fin r → Bool) → (Fin b → Bool) → Bool,
      if badSubset A G then tableWBias b r θ G else 0) = (1 - (1 - θ) ^ m) ^ (2 ^ r) :=
    fun A hA ↦ by
      have hAc : A.card = m := (Finset.mem_powersetCard.mp hA).2; dsimp [badSubset, tableWBias]
      rw [sum_ite_forall_prod_bias (α := Fin r → Bool)
        (fun _ H ↦ ¬∀ x ∈ A, H x = false) (fun _ H ↦ rowWBias b θ H)]
      have hrow_compl : (∑ H : (Fin b → Bool) → Bool,
          if ¬∀ x ∈ A, H x = false then rowWBias b θ H else 0) = 1 - (1 - θ) ^ m := by
        have htot := rowWBias_sum_one b θ; have hgood := rowWBias_sum_all_false θ A
        have hadd : (∑ H, if ∀ x ∈ A, H x = false then rowWBias b θ H else 0) +
            (∑ H, if ¬∀ x ∈ A, H x = false then rowWBias b θ H else 0) =
              ∑ H, rowWBias b θ H := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun H _ ↦ by split_ifs <;> simp_all
        rw [hAc] at hgood; linarith
      rw [Finset.prod_const, hrow_compl, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
  have hsubsets_card : subsets.card = (2 ^ b).choose m := by
    dsimp [subsets]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hchoose_le : ((2 ^ b).choose m : ℝ) ≤ Real.exp ((m : ℝ) * b) := by
    have hc : (2 ^ b).choose m ≤ 2 ^ (m * b) :=
      (choose_le_pow_self (2 ^ b) m).trans_eq (by rw [← Nat.pow_mul, mul_comm])
    calc ((2 ^ b).choose m : ℝ) ≤ (2 : ℝ) ^ (m * b) := by exact_mod_cast hc
      _ = Real.exp (((m : ℝ) * b) * Real.log 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) (m * b), Real.rpow_def_of_pos (by norm_num),
            mul_comm (Real.log 2)]; push_cast; rfl
      _ ≤ Real.exp ((m : ℝ) * b) := Real.exp_le_exp.mpr (by
          nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
            show (0 : ℝ) ≤ m * b by positivity])
  have hpm_2r : (m : ℝ) * b + 2 < (1 - θ) ^ m * (2 : ℝ) ^ r := by
    have hp_eq : (1 - θ) ^ m = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (1 - θ)) := by
      rw [← Real.rpow_natCast (1 - θ) m, Real.rpow_def_of_pos h1θ_pos,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.logb]
      congr 1; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    have h4mb : 4 * ((m : ℝ) * b + 3) ≤ (1 - θ) ^ m * (2 : ℝ) ^ r := by
      rw [hp_eq, ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add (by norm_num)]
      calc 4 * ((m : ℝ) * b + 3) = (2 : ℝ) ^ (Real.logb 2 ((m : ℝ) * b + 3) + 2) := by
            rw [Real.rpow_add (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
              show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
        _ ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (1 - θ) + (r : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith [show (0 : ℝ) ≤ m * b by positivity]
  have hexp_lt : (1 - (1 - θ) ^ m) ^ (2 ^ r) < Real.exp (-((m : ℝ) * b + 2)) := calc
    (1 - (1 - θ) ^ m) ^ (2 ^ r) ≤ (Real.exp (-((1 - θ) ^ m))) ^ (2 ^ r) :=
      pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ h1θ_pos.le h1θ_lt1.le))
        (by linarith [Real.add_one_le_exp (-((1 - θ) ^ m))]) (2 ^ r)
    _ = Real.exp (-((1 - θ) ^ m * (2 : ℝ) ^ r)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ < Real.exp (-((m : ℝ) * b + 2)) := Real.exp_lt_exp.mpr (by linarith)
  have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 2 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_neg]; linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 3) h3]
  calc (∑ G, if ∃ A ∈ subsets, badSubset A G then tableWBias b r θ G else 0)
      ≤ ∑ G, ∑ A ∈ subsets, if badSubset A G then tableWBias b r θ G else 0 :=
        Finset.sum_le_sum fun G _ ↦ ite_exists_le_sum (fun G A ↦ badSubset A G) hW_nn G
    _ = ∑ A ∈ subsets, ∑ G, if badSubset A G then tableWBias b r θ G else 0 := Finset.sum_comm
    _ = ((2 ^ b).choose m : ℝ) * (1 - (1 - θ) ^ m) ^ (2 ^ r) := by
        rw [Finset.sum_congr rfl hsub_sum, Finset.sum_const, nsmul_eq_mul, hsubsets_card]
    _ ≤ Real.exp ((m : ℝ) * b) * (1 - (1 - θ) ^ m) ^ (2 ^ r) :=
        mul_le_mul_of_nonneg_right hchoose_le
          (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ h1θ_pos.le h1θ_lt1.le)) _)
    _ < Real.exp ((m : ℝ) * b) * Real.exp (-((m : ℝ) * b + 2)) :=
        mul_lt_mul_of_pos_left hexp_lt (Real.exp_pos _)
    _ = Real.exp (-2 : ℝ) := by rw [← Real.exp_add]; ring_nf
    _ < 1 / 2 := hexp_neg2

/-- **Existence of a balanced interpolating biased hash table**: for `m ≥ 1`, `1 ≤ p`, `2 * p ≤ q`,
`b = biasTableB m`, and `r = biasSeedLen m b p q`, there exists a table `G : (Fin r → Bool) →
(Fin b → Bool) → Bool` whose every row has empirical `true`-density within `1 / m` of `p / q` and
which interpolates `false` on every `m`-element subset of `Fin b → Bool`. -/
theorem exists_biased_hash_table {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hpq : 2 * p ≤ q) :
    let b := biasTableB m; let r := biasSeedLen m b p q
    ∃ G : (Fin r → Bool) → (Fin b → Bool) → Bool,
      (∀ s : Fin r → Bool,
        |((Finset.univ.filter (fun x : Fin b → Bool ↦ G s x = true)).card : ℝ) / (2 : ℝ) ^ b -
          (p : ℝ) / q| ≤ 1 / (m : ℝ)) ∧
      (∀ A : Finset (Fin b → Bool), A.card = m →
        ∃ s : Fin r → Bool, ∀ x ∈ A, G s x = false) := by
  classical
  intro b r; set θ : ℝ := (p : ℝ) / q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h2p_q : (2 : ℝ) * p ≤ q := by exact_mod_cast hpq
  have hθ_half : θ ≤ 1 / 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
  have hW_nn : ∀ G, 0 ≤ tableWBias b r θ G := tableWBias_nonneg (by positivity) (by linarith)
  let badRow (H : (Fin b → Bool) → Bool) : Prop := 1 / (m : ℝ) <
    |((Finset.univ.filter (fun x : Fin b → Bool ↦ H x = true)).card : ℝ) / (2 : ℝ) ^ b - θ|
  let badDensity (G : (Fin r → Bool) → (Fin b → Bool) → Bool) : Prop := ∃ s, badRow (G s)
  let subsets : Finset (Finset (Fin b → Bool)) := Finset.powersetCard m Finset.univ
  let badInterp (G : (Fin r → Bool) → (Fin b → Bool) → Bool) : Prop :=
    ∃ A ∈ subsets, ∀ s : Fin r → Bool, ¬∀ x ∈ A, G s x = false
  have hdensity := bad_density_sum_lt_half hm hp hpq
  have hinterp := bad_interp_sum_lt_half (m := m) hp hpq
  have hex : ∃ G : (Fin r → Bool) → (Fin b → Bool) → Bool, ¬badDensity G ∧ ¬badInterp G := by
    by_contra hno; push Not at hno
    have hle : ∀ G, tableWBias b r θ G ≤
        (if badDensity G then tableWBias b r θ G else 0) +
          (if badInterp G then tableWBias b r θ G else 0) := fun G ↦ by
      by_cases h1 : badDensity G
      · split_ifs <;> linarith [hW_nn G]
      · have h2 := hno G h1; split_ifs; linarith [hW_nn G]
    have hsum : (1 : ℝ) ≤ (∑ G, if badDensity G then tableWBias b r θ G else 0) +
        (∑ G, if badInterp G then tableWBias b r θ G else 0) :=
      (tableWBias_sum_one b r θ).symm.trans_le
        ((Finset.sum_le_sum fun G _ ↦ hle G).trans_eq Finset.sum_add_distrib)
    linarith
  rcases hex with ⟨G, hG1, hG2⟩; refine ⟨G, fun s ↦ ?_, fun A hA ↦ ?_⟩
  · by_contra hgt; rw [not_le] at hgt; exact hG1 ⟨s, hgt⟩
  · by_contra hno; exact hG2 ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩,
      fun s hs ↦ hno ⟨s, hs⟩⟩

end BiasedHashTableExists

/-! ### 3. Computable prefix evaluator and lexicographic biased hash-table selector -/

section ComputableBiasedHashEval

private lemma length_wordsOfLength (b : ℕ) : (wordsOfLength b).length = 2 ^ b := by
  rw [← List.toFinset_card_of_nodup (nodup_wordsOfLength b), toFinset_wordsOfLength,
    card_stringsOfLength]

private lemma ofFn_getElem_eq {b : ℕ} {u : List Bool} (hu : u.length = b) :
    List.ofFn (fun j : Fin b ↦ u[j.1]'(by omega)) = u :=
  List.ext_getElem (by simp [hu]) fun j _ _ ↦ by simp

/-- Evaluates row `s` of flat bit-table `T` on `b`-bit word `x` using `wordsOfLength (r + b)`. -/
def evalBiasTable (r b : ℕ) (T s x : List Bool) : Bool :=
  T.getD ((wordsOfLength (r + b)).findIdx (fun w ↦ decide (w = s ++ x))) false

lemma evalBiasTable_def (r b : ℕ) (T s x : List Bool) : evalBiasTable r b T s x =
    T.getD ((wordsOfLength (r + b)).findIdx (fun w ↦ decide (w = s ++ x))) false := by rfl

private lemma primrec_evalBiasTable :
    Primrec fun q : (ℕ × ℕ) × (List Bool × List Bool × List Bool) ↦
      evalBiasTable q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 := by
  have hdom := primrec_wordsOfLength.comp (Primrec.nat_add.comp
    (Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := List Bool × List Bool × List Bool)))
    (Primrec.snd.comp Primrec.fst))
  have hcat := Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.snd (α := ℕ × ℕ) (β := List Bool × List Bool × List Bool))))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_getD false).comp (Primrec.fst.comp Primrec.snd)
    (Primrec.list_findIdx hdom (Primrec.eq.decide.comp Primrec.snd (hcat.comp Primrec.fst)).to₂)

private def sublistsListBias {α : Type*} (L : List α) : List (List α) :=
  L.foldr (fun a acc ↦ acc ++ acc.map (a :: ·)) [[]]

private lemma sublistsListBias_eq_sublists' {α : Type*} (L : List α) :
    sublistsListBias L = L.sublists' := by
  induction L with | nil => rfl | cons a l ih => simp [sublistsListBias, List.sublists'_cons, ← ih]

private lemma primrec_sublistsListBias {α : Type*} [Primcodable α] :
    Primrec (sublistsListBias (α := α)) :=
  Primrec.list_foldr Primrec.id (Primrec.const [[]]) (Primrec.list_append.comp
    (Primrec.snd.comp Primrec.snd) (Primrec.list_map (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd).to₂)).to₂

private lemma primrec_listAllBias {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).all (p a) :=
  (Primrec.list_foldr hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
    dsimp only; induction f a <;> simp_all [List.all_cons]

private lemma primrec_listAnyBias {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).any (p a) :=
  (Primrec.list_foldr hf (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
    dsimp only; induction f a <;> simp_all [List.any_cons]

private def rowCountList (r b : ℕ) (T s : List Bool) : ℕ :=
  (wordsOfLength b).foldr (fun x acc ↦ if evalBiasTable r b T s x then acc + 1 else acc) 0

private lemma primrec_rowCountList :
    Primrec fun q : (ℕ × ℕ) × (List Bool × List Bool) ↦ rowCountList q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hev : Primrec fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × (List Bool × ℕ) ↦
      evalBiasTable p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 :=
    primrec_evalBiasTable.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd))))
  exact (Primrec.list_foldr (primrec_wordsOfLength.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.const 0) (Primrec.ite (Primrec.eq.comp hev (Primrec.const true))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ ↦ rfl

private lemma rowCountList_eq_card (r b : ℕ) (T s : List Bool) : rowCountList r b T s =
    (Finset.univ.filter
      (fun w : Fin b → Bool ↦ evalBiasTable r b T s (List.ofFn w) = true)).card := by
  have hfold : ∀ L : List (List Bool),
      L.foldr (fun x acc ↦ if evalBiasTable r b T s x then acc + 1 else acc) 0 =
        (L.filter (fun x ↦ evalBiasTable r b T s x)).length := fun L ↦ by
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, List.filter_cons]; cases evalBiasTable r b T s x <;> simp [ih]
  rw [rowCountList, hfold, ← List.toFinset_card_of_nodup
    (List.filter_sublist.nodup (nodup_wordsOfLength b))]
  have himg : (Finset.univ.filter (fun w : Fin b → Bool ↦
      evalBiasTable r b T s (List.ofFn w) = true)).image List.ofFn =
      ((wordsOfLength b).filter (fun x ↦ evalBiasTable r b T s x)).toFinset := by
    ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, mem_wordsOfLength]
    exact ⟨fun ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ ⟨List.length_ofFn, hw⟩, fun ⟨hu_len, hu_ev⟩ ↦
      ⟨fun j ↦ u[j.1]'(by omega), (ofFn_getElem_eq hu_len).symm ▸ hu_ev, ofFn_getElem_eq hu_len⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (fun _ _ h ↦ List.ofFn_inj.mp h)]

private def isBalCounts (c m p q powB : ℕ) : Bool :=
  decide (c * m * q ≤ p * m * powB + q * powB) && decide (p * m * powB ≤ c * m * q + q * powB)

private lemma primrec_isBalCounts :
    Primrec fun v : (ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦ isBalCounts v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2 := by
  let V := (ℕ × ℕ) × (ℕ × ℕ × ℕ)
  have hc : Primrec fun v : V ↦ v.1.1 := Primrec.fst.comp Primrec.fst
  have hm : Primrec fun v : V ↦ v.1.2 := Primrec.snd.comp Primrec.fst
  have hs : Primrec fun v : V ↦ v.2 := Primrec.snd
  have hp := Primrec.fst.comp hs; have hq := Primrec.fst.comp (Primrec.snd.comp hs)
  have hpow := Primrec.snd.comp (Primrec.snd.comp hs)
  have hl := Primrec.nat_mul.comp (Primrec.nat_mul.comp hc hm) hq
  have hr := Primrec.nat_mul.comp (Primrec.nat_mul.comp hp hm) hpow
  have hqp := Primrec.nat_mul.comp hq hpow
  exact Primrec.and.comp (Primrec.nat_le.decide.comp hl (Primrec.nat_add.comp hr hqp))
    (Primrec.nat_le.decide.comp hr (Primrec.nat_add.comp hl hqp))

private def isBalancedRow (mpq : ℕ × ℕ × ℕ) (rb : ℕ × ℕ) (T s : List Bool) : Bool :=
  isBalCounts (rowCountList rb.1 rb.2 T s) mpq.1 mpq.2.1 mpq.2.2 (wordsOfLength rb.2).length

private lemma primrec_isBalancedRow :
    Primrec₂ fun (arg : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × List Bool) (s : List Bool) ↦
      isBalancedRow arg.1.1 arg.1.2 arg.2 s := by
  let P := (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × List Bool
  have hf : Primrec fun x : P ↦ x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hm := Primrec.fst.comp hf; have hp := Primrec.fst.comp (Primrec.snd.comp hf)
  have hq := Primrec.snd.comp (Primrec.snd.comp hf)
  have hrb : Primrec fun x : P ↦ x.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hc := primrec_rowCountList.comp (hrb.pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hpow := Primrec.list_length.comp (primrec_wordsOfLength.comp (Primrec.snd.comp hrb))
  exact (primrec_isBalCounts.comp ((hc.pair hm).pair (hp.pair (hq.pair hpow)))).to₂

private def rowAllFalse (rb : ℕ × ℕ) (T : List Bool) (A : List (List Bool)) (s : List Bool) :
    Bool := A.all fun x ↦ !evalBiasTable rb.1 rb.2 T s x

private lemma primrec_rowAllFalse :
    Primrec fun q : ((ℕ × ℕ) × List Bool) × (List (List Bool) × List Bool) ↦
      rowAllFalse q.1.1 q.1.2 q.2.1 q.2.2 := by
  let P := (((ℕ × ℕ) × List Bool) × (List (List Bool) × List Bool)) × List Bool
  have hf : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  exact primrec_listAllBias (Primrec.fst.comp (Primrec.snd (α := (ℕ × ℕ) × List Bool)))
    (Primrec.not.comp (primrec_evalBiasTable.comp ((Primrec.fst.comp hf).pair
      ((Primrec.snd.comp hf).pair ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
        Primrec.snd))))).to₂

private def someSeedAllFalse (rb : ℕ × ℕ) (T : List Bool) (A : List (List Bool)) : Bool :=
  (wordsOfLength rb.1).any (rowAllFalse rb T A)

private lemma primrec_someSeedAllFalse :
    Primrec fun q : ((ℕ × ℕ) × List Bool) × List (List Bool) ↦ someSeedAllFalse q.1.1 q.1.2 q.2 :=
  primrec_listAnyBias
    (primrec_wordsOfLength.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    (primrec_rowAllFalse.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂

private def allSubZero (m : ℕ) (rb : ℕ × ℕ) (T : List Bool) : Bool :=
  (sublistsListBias (wordsOfLength rb.2)).all fun A ↦
    !decide (A.length = m) || someSeedAllFalse rb T A

private lemma primrec_allSubZero :
    Primrec fun q : (ℕ × (ℕ × ℕ)) × List Bool ↦ allSubZero q.1.1 q.1.2 q.2 := by
  let P := ((ℕ × (ℕ × ℕ)) × List Bool) × List (List Bool)
  have hf : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hm_chk := Primrec.not.comp (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.snd)
    (Primrec.fst.comp hf))
  have hfit := primrec_someSeedAllFalse.comp (((Primrec.snd.comp hf).pair
    (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
  exact primrec_listAllBias (primrec_sublistsListBias.comp (primrec_wordsOfLength.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) (Primrec.or.comp hm_chk hfit).to₂

private def isValidBiasTable (m b p q r : ℕ) (T : List Bool) : Bool :=
  (wordsOfLength r).all (isBalancedRow (m, p, q) (r, b) T) && allSubZero m (r, b) T

private lemma primrec_isValidBiasTable :
    Primrec fun arg : (ℕ × ℕ × ℕ × ℕ × ℕ) × List Bool ↦
      isValidBiasTable arg.1.1 arg.1.2.1 arg.1.2.2.1 arg.1.2.2.2.1 arg.1.2.2.2.2 arg.2 := by
  let Q := (ℕ × ℕ × ℕ × ℕ × ℕ) × List Bool
  have ha : Primrec fun x : Q ↦ x.1 := Primrec.fst
  have hm := Primrec.fst.comp ha; have hb := Primrec.fst.comp (Primrec.snd.comp ha)
  have hs2 := Primrec.snd.comp (Primrec.snd.comp ha); have hp := Primrec.fst.comp hs2
  have hq := Primrec.fst.comp (Primrec.snd.comp hs2)
  have hr := Primrec.snd.comp (Primrec.snd.comp hs2); have hrb := hr.pair hb
  have hallBal := primrec_listAllBias (primrec_wordsOfLength.comp hr)
    (primrec_isBalancedRow.comp ((((hm.pair (hp.pair hq)).pair hrb).pair
      Primrec.snd).comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.and.comp hallBal (primrec_allSubZero.comp ((hm.pair hrb).pair Primrec.snd))

/-- Lexicographically first valid biased hash table for parameters `(m, b, p, q, r)`. -/
def firstBiasTable (m b p q r : ℕ) : List Bool :=
  let tables := wordsOfLength (wordsOfLength (r + b)).length
  tables.getD (tables.findIdx (isValidBiasTable m b p q r)) []

private lemma primrec_firstBiasTable :
    Primrec fun u : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      firstBiasTable u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 := by
  have htables : Primrec fun u : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      wordsOfLength (wordsOfLength (u.2.2.2.2 + u.2.1)).length :=
    primrec_wordsOfLength.comp (Primrec.list_length.comp (primrec_wordsOfLength.comp
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp Primrec.snd))))
  exact (Primrec.list_getD []).comp htables (Primrec.list_findIdx htables
    (primrec_isValidBiasTable.comp (Primrec.fst.pair Primrec.snd)).to₂)

/-- Explicit computable prefix evaluator for the biased hash-table construction: decodes
`data = prefixBinNat m ++ prefixBinNat b ++ prefixBinNat p ++ prefixBinNat q ++ seed`, waits for
`b` oracle input bits, and evaluates `firstBiasTable m b p q seed.length` on `(seed, w.take b)`. -/
def biasHashEval (dw : List Bool × List Bool) : Option Bool :=
  match decodePrefixBinNat dw.1 with
  | none => some false
  | some (m, r1) => match decodePrefixBinNat r1 with
    | none => some false
    | some (b, r2) => match decodePrefixBinNat r2 with
      | none => some false
      | some (p, r3) => match decodePrefixBinNat r3 with
        | none => some false
        | some (q, seed) => if b ≤ dw.2.length then
            some (evalBiasTable seed.length b
              (firstBiasTable m b p q seed.length) seed (dw.2.take b))
          else none

lemma biasHashEval_def (dw : List Bool × List Bool) :
    biasHashEval dw =
      match decodePrefixBinNat dw.1 with
      | none => some false
      | some (m, r1) => match decodePrefixBinNat r1 with
        | none => some false
        | some (b, r2) => match decodePrefixBinNat r2 with
          | none => some false
          | some (p, r3) => match decodePrefixBinNat r3 with
            | none => some false
            | some (q, seed) => if b ≤ dw.2.length then
                some (evalBiasTable seed.length b
                  (firstBiasTable m b p q seed.length) seed (dw.2.take b))
              else none := by rfl

/-- The prefix evaluator `biasHashEval` is primitive recursive. -/
theorem primrec_biasHashEval : Primrec biasHashEval := by
  let S4 := ((((List Bool × List Bool) × (ℕ × List Bool)) × (ℕ × List Bool)) × (ℕ × List Bool)) ×
    (ℕ × List Bool)
  have hs2 : Primrec fun s : S4 ↦ s.1 := Primrec.fst
  have hs1 := Primrec.fst.comp (Primrec.fst.comp hs2)
  have hm := Primrec.fst.comp (Primrec.snd.comp hs1)
  have hb := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hs2))
  have hp := Primrec.fst.comp (Primrec.snd.comp hs2)
  have hs3 : Primrec fun s : S4 ↦ s.2 := Primrec.snd
  have hq := Primrec.fst.comp hs3; have hseed := Primrec.snd.comp hs3
  have hr := Primrec.list_length.comp hseed; have hw := Primrec.snd.comp (Primrec.fst.comp hs1)
  have hleaf := Primrec.ite (Primrec.nat_le.comp hb (Primrec.list_length.comp hw))
    (Primrec.option_some.comp (primrec_evalBiasTable.comp ((hr.pair hb).pair
      ((primrec_firstBiasTable.comp (hm.pair (hb.pair (hp.pair (hq.pair hr))))).pair
        (hseed.pair (Primrec.list_take.comp hb hw)))))) (Primrec.const none)
  refine (Primrec.option_casesOn (primrec_decodePrefixBinNat.comp Primrec.fst)
    (Primrec.const (some false))
    (Primrec.option_casesOn (primrec_decodePrefixBinNat.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const (some false))
      (Primrec.option_casesOn (primrec_decodePrefixBinNat.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const (some false))
        (Primrec.option_casesOn (primrec_decodePrefixBinNat.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const (some false)) hleaf.to₂).to₂).to₂).to₂).of_eq fun dw ↦ ?_
  dsimp only [biasHashEval]
  rcases decodePrefixBinNat dw.1 with _ | ⟨m, r1⟩; · rfl
  rcases h2 : decodePrefixBinNat r1 with _ | ⟨b, r2⟩; · simp [h2]
  rcases h3 : decodePrefixBinNat r2 with _ | ⟨p, r3⟩; · simp [h2, h3]
  rcases h4 : decodePrefixBinNat r3 with _ | ⟨q, seed⟩ <;> simp [h2, h3, h4]

/-- The prefix evaluator `biasHashEval` is computable. -/
theorem computable_biasHashEval : Computable biasHashEval := primrec_biasHashEval.to_comp

/-- Fixed `Nat.Partrec.Code` implementing `biasHashEval` via `ofComputablePrefixFn`. -/
noncomputable def biasHashCode : Nat.Partrec.Code := ofComputablePrefixFn computable_biasHashEval

lemma biasHashCode_def : biasHashCode = ofComputablePrefixFn computable_biasHashEval := by rfl

private lemma isValidBiasTable_iff {m b p q r : ℕ} {T : List Bool} :
    isValidBiasTable m b p q r T = true ↔
      (∀ s ∈ wordsOfLength r,
        rowCountList r b T s * m * q ≤
          p * m * (wordsOfLength b).length + q * (wordsOfLength b).length ∧
        p * m * (wordsOfLength b).length ≤
          rowCountList r b T s * m * q + q * (wordsOfLength b).length) ∧
      (∀ A, List.Sublist A (wordsOfLength b) → A.length = m →
        ∃ s ∈ wordsOfLength r, ∀ x ∈ A, evalBiasTable r b T s x = false) := by
  simp only [isValidBiasTable, allSubZero, someSeedAllFalse, rowAllFalse, isBalancedRow,
    isBalCounts, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, sublistsListBias_eq_sublists',
    List.mem_sublists']
  refine ⟨fun ⟨hbal, hsub⟩ ↦ ⟨hbal, fun A hA hAm ↦ ?_⟩, fun ⟨hbal, hsub⟩ ↦ ⟨hbal, fun A hA ↦ ?_⟩⟩
  · rcases (hsub A hA).resolve_left (not_not.mpr hAm) with ⟨s, hs, hall⟩
    exact ⟨s, hs, fun x hx ↦ hall x hx⟩
  · by_cases hAm : A.length = m
    · right; rcases hsub A hA hAm with ⟨s, hs, hall⟩; exact ⟨s, hs, fun x hx ↦ hall x hx⟩
    · left; exact hAm

private lemma firstBiasTable_isValid {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hpq : 2 * p ≤ q) :
    let b := biasTableB m; let r := biasSeedLen m b p q
    isValidBiasTable m b p q r (firstBiasTable m b p q r) = true := by
  classical
  intro b r
  rcases exists_biased_hash_table hm hp hpq with ⟨G, hG_bal, hG_int⟩
  let T₀ : List Bool := (wordsOfLength (r + b)).map fun u ↦
    G (fun i ↦ u.getD i.1 false) (fun j ↦ u.getD (r + j.1) false)
  have hT₀_eval : ∀ (seed : Fin r → Bool) (xi : Fin b → Bool),
      evalBiasTable r b T₀ (List.ofFn seed) (List.ofFn xi) = G seed xi := fun s xi ↦ by
    let u := List.ofFn s ++ List.ofFn xi; let dom := wordsOfLength (r + b)
    have hlt : dom.findIdx (fun w ↦ decide (w = u)) < dom.length :=
      List.findIdx_lt_length_of_exists ⟨u, by simp [u, dom], decide_eq_true rfl⟩
    rw [evalBiasTable_def, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
      of_decide_eq_true (List.findIdx_getElem (w := hlt))]
    have hs_eq : (fun i : Fin r ↦ u.getD i.1 false) = s := funext fun i ↦ by
      have hi : i.1 < (List.ofFn s).length := by simp [i.2]
      dsimp only [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
    have hxi_eq : (fun j : Fin b ↦ u.getD (r + j.1) false) = xi := funext fun j ↦ by
      have hge : (List.ofFn s).length ≤ r + j.1 := by simp
      have hj : r + j.1 - (List.ofFn s).length < (List.ofFn xi).length := by simp [j.2]
      dsimp only [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
        List.getElem?_eq_getElem hj, Option.getD_some, List.getElem_ofFn]; congr 1; ext; simp
    rw [hs_eq, hxi_eq]
  have hT₀_val : isValidBiasTable m b p q r T₀ = true := by
    refine isValidBiasTable_iff.mpr ⟨fun s hs ↦ ?_, fun A hA hAm ↦ ?_⟩
    · have hslen : s.length = r := mem_wordsOfLength.mp hs
      let seed : Fin r → Bool := fun i ↦ s.getD i.1 false
      have hs_eq : List.ofFn seed = s := List.ext_getElem (by simp [hslen]) fun i hi _ ↦ by
        rw [List.getElem_ofFn]; dsimp [seed]; rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa [hslen] using hi), Option.getD_some]
      have hc_eq : rowCountList r b T₀ s =
          (Finset.univ.filter (fun w : Fin b → Bool ↦ G seed w = true)).card := by
        rw [rowCountList_eq_card]; exact congrArg Finset.card
          (Finset.filter_congr fun w _ ↦ by rw [← hs_eq, hT₀_eval seed w])
      have hbal := hG_bal seed
      rw [show (2 : ℝ) ^ biasTableB m = ((2 ^ b : ℕ) : ℝ) by dsimp [b]; push_cast; rfl] at hbal
      rw [length_wordsOfLength b, hc_eq]
      exact (balanced_iff_nat hm (by omega : 1 ≤ q) Nat.one_le_two_pow).mp hbal
    · have hAn : A.Nodup := hA.nodup (nodup_wordsOfLength b)
      let Afin : Finset (Fin b → Bool) := Finset.univ.filter fun w : Fin b → Bool ↦ List.ofFn w ∈ A
      have himg : Afin.image List.ofFn = A.toFinset := by
        ext u; simp only [Afin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset]
        exact ⟨fun ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ hw, fun hu ↦
          let hu_len := mem_wordsOfLength.mp (hA.subset hu)
          ⟨fun j ↦ u[j.1]'(by omega), (ofFn_getElem_eq hu_len).symm ▸ hu, ofFn_getElem_eq hu_len⟩⟩
      have hAfin_card : Afin.card = m := by
        rw [← Finset.card_image_of_injective _ (fun _ _ h ↦ List.ofFn_inj.mp h), himg,
          List.toFinset_card_of_nodup hAn, hAm]
      rcases hG_int Afin hAfin_card with ⟨seed, hseed⟩
      refine ⟨List.ofFn seed, mem_wordsOfLength.mpr List.length_ofFn, fun u huA ↦ ?_⟩
      have hu_len : u.length = b := mem_wordsOfLength.mp (hA.subset huA)
      let w : Fin b → Bool := fun j ↦ u[j.1]'(by omega)
      rw [← ofFn_getElem_eq hu_len, hT₀_eval seed w,
        hseed w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, (ofFn_getElem_eq hu_len) ▸ huA⟩)]
  let tables := wordsOfLength (wordsOfLength (r + b)).length
  have hlt : tables.findIdx (isValidBiasTable m b p q r) < tables.length :=
    List.findIdx_lt_length_of_exists ⟨T₀, mem_wordsOfLength.mpr (List.length_map _), hT₀_val⟩
  rw [firstBiasTable, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.findIdx_getElem (w := hlt)

end ComputableBiasedHashEval

/-! ### 4. The biased hash-table learning rule and its tightness properties -/

section BiasedHashRule

/-- Encoded compact program for `(m, b, p, q, seed)` running `biasHashCode`. -/
noncomputable def biasedHashProg (m b p q : ℕ) (seed : List Bool) : List Bool :=
  encodeCompactProg biasHashCode
    (prefixBinNat m ++ prefixBinNat b ++ prefixBinNat p ++ prefixBinNat q ++ seed)

lemma biasedHashProg_def (m b p q : ℕ) (seed : List Bool) :
    biasedHashProg m b p q seed = encodeCompactProg biasHashCode
      (prefixBinNat m ++ prefixBinNat b ++ prefixBinNat p ++ prefixBinNat q ++ seed) := by rfl

@[simp] lemma biasedHashProg_mem_validOracleProg (m b p q : ℕ) (seed : List Bool) :
    biasedHashProg m b p q seed ∈ ValidOracleProg := by
  rw [biasedHashProg_def]; exact encodeCompactProg_mem_validOracleProg _ _

/-- Exact evaluation of `biasedHashProg m b p q seed` on any infinite oracle `x : ℕ → Bool`. -/
@[simp] theorem evalOracleProg_biasedHashProg (m b p q : ℕ) (seed : List Bool) (x : ℕ → Bool) :
    evalOracleProg (biasedHashProg m b p q seed) x =
      Part.some (evalBiasTable seed.length b
        (firstBiasTable m b p q seed.length) seed (prefixBits b x)) := by
  rw [biasedHashProg_def, biasHashCode_def, evalOracleProg_encodeCompactProg_ofComputablePrefixFn]
  let data := prefixBinNat m ++ prefixBinNat b ++ prefixBinNat p ++ prefixBinNat q ++ seed
  let f (s : ℕ) := biasHashEval (data, prefixBits s x)
  have hlt : ∀ s < b, f s = none := fun s hs ↦ by
    simp [f, biasHashEval_def, data, List.append_assoc, hs.not_ge]
  have hge : ∀ s ≥ b, f s = some (evalBiasTable seed.length b
      (firstBiasTable m b p q seed.length) seed (prefixBits b x)) := fun s hs ↦ by
    have htk : (prefixBits s x).take b = prefixBits b x :=
      List.ext_getElem (by simp [hs]) fun i _ _ ↦ by simp [prefixBits_def]
    simp [f, biasHashEval_def, data, List.append_assoc, hs, htk]
  have hdom : (Nat.rfindOpt f).Dom := Nat.rfindOpt_dom.mpr ⟨b, _, hge b le_rfl⟩
  refine Part.eq_some_iff.mpr ⟨hdom, ?_⟩
  rcases Nat.rfindOpt_spec (Part.get_mem hdom) with ⟨s, hs⟩; rw [Option.mem_def] at hs
  by_cases hsb : s < b
  · rw [hlt s hsb] at hs; cases hs
  · rw [hge s (not_lt.mp hsb)] at hs; exact (Option.some.inj hs).symm

@[simp] theorem evalProgBool_biasedHashProg (m b p q : ℕ) (seed : List Bool) (x : ℕ → Bool) :
    evalProgBool (biasedHashProg m b p q seed) x =
      evalBiasTable seed.length b (firstBiasTable m b p q seed.length) seed (prefixBits b x) :=
  evalProgBool_eq_some (evalOracleProg_biasedHashProg m b p q seed x)

/-- Lexicographically first seed `seed ∈ wordsOfLength r` in `firstBiasTable m b p q r` that
interpolates the sample `S`. -/
noncomputable def biasedHashSeed (m b p q r : ℕ) (S : Fin m → (ℕ → Bool) × Bool) :
    Option (List Bool) :=
  let T := firstBiasTable m b p q r
  (wordsOfLength r).find? fun seed ↦ (List.finRange m).all fun i ↦
    decide (evalBiasTable r b T seed (prefixBits b (S i).1) = (S i).2)

lemma biasedHashSeed_def (m b p q r : ℕ) (S : Fin m → (ℕ → Bool) × Bool) :
    biasedHashSeed m b p q r S =
      let T := firstBiasTable m b p q r
      (wordsOfLength r).find? fun seed ↦ (List.finRange m).all fun i ↦
        decide (evalBiasTable r b T seed (prefixBits b (S i).1) = (S i).2) := by rfl

/-- Biased hash-table interpolating learning rule `A_m` for target error `α` and sample `m`. -/
noncomputable def biasedHashRule (α : ℝ) (m : ℕ) (S : Fin m → (ℕ → Bool) × Bool) : List Bool :=
  if m = 0 then defaultProg
  else
    let b := biasTableB m; let p := biasTableP α m; let q := biasTableQ m
    let r := biasSeedLen m b p q
    match biasedHashSeed m b p q r S with
    | some seed => biasedHashProg m b p q seed
    | none => defaultProg

lemma biasedHashRule_def (α : ℝ) (m : ℕ) (S : Fin m → (ℕ → Bool) × Bool) :
    biasedHashRule α m S =
      if m = 0 then defaultProg
      else
        let b := biasTableB m; let p := biasTableP α m; let q := biasTableQ m
        let r := biasSeedLen m b p q
        match biasedHashSeed m b p q r S with
        | some seed => biasedHashProg m b p q seed
        | none => defaultProg := by rfl

/-- The learning rule `biasedHashRule α m` is measurable for every `α : ℝ` and `m : ℕ`. -/
theorem measurable_biasedHashRule (α : ℝ) (m : ℕ) : Measurable (biasedHashRule α m) := by
  classical
  by_cases hm : m = 0
  · subst hm; rw [show biasedHashRule α 0 = fun _ ↦ defaultProg from
      funext fun S ↦ by simp [biasedHashRule_def]]; exact measurable_const
  · let b := biasTableB m; let p := biasTableP α m; let q := biasTableQ m
    let r := biasSeedLen m b p q; let T := firstBiasTable m b p q r
    let φ : (Fin m → (ℕ → Bool) × Bool) → (Fin m → (Fin b → Bool) × Bool) :=
      fun S i ↦ (fun j : Fin b ↦ (S i).1 j.1, (S i).2)
    let g : (Fin m → (Fin b → Bool) × Bool) → List Bool := fun v ↦
      match (wordsOfLength r).find? fun seed ↦ (List.finRange m).all fun i ↦
          decide (evalBiasTable r b T seed (List.ofFn (v i).1) = (v i).2) with
      | some seed => biasedHashProg m b p q seed | none => defaultProg
    have hcomp : biasedHashRule α m = g ∘ φ := funext fun S ↦ by
      rw [biasedHashRule_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      dsimp only [g, φ, T, r, q, p, b]; rw [biasedHashSeed_def]; simp only [prefixBits_def]; rfl
    rw [hcomp]; intro s _
    have hpre : (g ∘ φ) ⁻¹' s =
        ⋃ v ∈ (Finset.univ : Finset (Fin m → (Fin b → Bool) × Bool)).filter (fun v ↦ g v ∈ s),
          φ ⁻¹' {v} := by
      ext S; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_singleton_iff, exists_prop]
      exact ⟨fun hS ↦ ⟨φ S, hS, rfl⟩, fun ⟨v, hv, hφ⟩ ↦ hφ ▸ hv⟩
    rw [hpre]; refine MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦ ?_
    have hφ_eq : φ ⁻¹' {v} = ⋂ i : Fin m,
        (⋂ j : Fin b, (fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i).1 j.1) ⁻¹' {(v i).1 j}) ∩
          ((fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i).2) ⁻¹' {(v i).2}) := by
      ext S; simp [funext_iff, Prod.ext_iff, φ]
    rw [hφ_eq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.inter
      (MeasurableSet.iInter fun j ↦ ((measurable_pi_apply (j : ℕ)).comp
        (measurable_fst.comp (measurable_pi_apply i))) (measurableSet_singleton _))
      ((measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton _))

private lemma biasedHashSeed_eq_some_of_all_false {α : ℝ} (hα1 : α ≤ 1 / 2) {m : ℕ}
    (hm : 1 ≤ m) {S : Fin m → (ℕ → Bool) × Bool} (hS : ∀ i : Fin m, (S i).2 = false) :
    let b := biasTableB m; let p := biasTableP α m; let q := biasTableQ m
    let r := biasSeedLen m b p q
    ∃ seed ∈ wordsOfLength r, biasedHashSeed m b p q r S = some seed ∧
      ∀ i : Fin m,
        evalBiasTable r b (firstBiasTable m b p q r) seed (prefixBits b (S i).1) = false := by
  classical
  intro b p q r
  rcases isValidBiasTable_iff.mp (firstBiasTable_isValid hm (one_le_biasTableP α m)
    (two_mul_biasTableP_le_biasTableQ hα1 hm)) with ⟨_, hsub⟩
  let U : Finset (Fin b → Bool) := Finset.univ.image fun i : Fin m ↦ fun j : Fin b ↦ (S i).1 j.1
  have hU_card : U.card ≤ m := Finset.card_image_le.trans_eq (Finset.card_fin m)
  have hm_le_2b : m ≤ 2 ^ b := (Nat.lt_two_pow_self (n := m)).le.trans
    (Nat.pow_le_pow_right (by omega) (by dsimp [b]; rw [biasTableB_def]; omega))
  have hdiff_le : m - U.card ≤ (Finset.univ \ U).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]; omega
  rcases Finset.exists_subset_card_eq hdiff_le with ⟨B, hB_sub, hB_card⟩
  let Afin : Finset (Fin b → Bool) := U ∪ B
  have hdisj : Disjoint U B :=
    Finset.disjoint_left.mpr fun x hxU hxB ↦ (Finset.mem_sdiff.mp (hB_sub hxB)).2 hxU
  have hAfin_card : Afin.card = m := by rw [Finset.card_union_of_disjoint hdisj, hB_card]; omega
  let A : List (List Bool) := (wordsOfLength b).filter fun u ↦ u ∈ Afin.image List.ofFn
  have hA_sub : List.Sublist A (wordsOfLength b) := List.filter_sublist
  have hA_fin : A.toFinset = Afin.image List.ofFn := by
    ext u; simp only [A, List.mem_toFinset, List.mem_filter, mem_wordsOfLength, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hu ↦ ⟨by rcases Finset.mem_image.mp hu with ⟨w, _, rfl⟩; simp, hu⟩⟩
  have hA_len : A.length = m := by
    rw [← List.toFinset_card_of_nodup (hA_sub.nodup (nodup_wordsOfLength b)), hA_fin,
      Finset.card_image_of_injective _ (fun _ _ h ↦ List.ofFn_inj.mp h), hAfin_card]
  rcases hsub A hA_sub hA_len with ⟨s₀, hs₀_mem, hs₀_int⟩
  have hpred0 : ((List.finRange m).all fun i ↦ decide
      (evalBiasTable r b (firstBiasTable m b p q r) s₀ (prefixBits b (S i).1) = (S i).2)) =
      true := by
    simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_true_left]; intro i
    have hxi_A : prefixBits b (S i).1 ∈ A := by
      rw [← List.mem_toFinset, hA_fin, prefixBits_def]
      exact Finset.mem_image_of_mem _
        (Finset.mem_union_left B (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [hs₀_int _ hxi_A, hS i]
  have hne_none : biasedHashSeed m b p q r S ≠ none := fun hnone ↦ by
    rw [biasedHashSeed_def, List.find?_eq_none] at hnone
    have hf := hnone s₀ hs₀_mem; simp [hpred0] at hf
  rcases Option.ne_none_iff_exists'.mp hne_none with ⟨seed, hseed_eq⟩
  have hseed_mem : seed ∈ wordsOfLength r :=
    List.mem_of_find?_eq_some (by simpa [biasedHashSeed_def] using hseed_eq)
  have hseed_pred := List.find?_some (by simpa [biasedHashSeed_def] using hseed_eq)
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_true_left] at hseed_pred
  exact ⟨seed, hseed_mem, hseed_eq, fun i ↦ (hseed_pred i).trans (hS i)⟩

/-- For every `α ∈ (0, 1 / 2]` and `m : ℕ`, `biasedHashRule α m` is an interpolating learning
rule for `zeroUniformSource`. -/
theorem isInterpolatingRule_biasedHashRule {α : ℝ} (hα1 : α ≤ 1 / 2) (m : ℕ) :
    IsInterpolatingRule zeroUniformSource (biasedHashRule α m) := by
  refine isInterpolatingRule_iff.mpr ⟨measurable_biasedHashRule α m, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ae_of_all _ fun S ↦
      interpolates_iff.mpr ⟨by simp [biasedHashRule_def], fun i ↦ Fin.elim0 i⟩
  · filter_upwards [ae_sample_snd_zeroUniformSource m] with S hS
    rcases biasedHashSeed_eq_some_of_all_false hα1 hm hS with ⟨seed, hseed_mem, hseed_eq, hseed_ev⟩
    have hr : seed.length = biasSeedLen m (biasTableB m) (biasTableP α m) (biasTableQ m) :=
      mem_wordsOfLength.mp hseed_mem
    have hrule : biasedHashRule α m S =
        biasedHashProg m (biasTableB m) (biasTableP α m) (biasTableQ m) seed := by
      rw [biasedHashRule_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      dsimp only; rw [hseed_eq]
    rw [hrule]; refine interpolates_iff.mpr ⟨biasedHashProg_mem_validOracleProg _ _ _ _ seed, ?_⟩
    intro i; rw [evalOracleProg_biasedHashProg, hr, hseed_ev i, hS i]

/-- Universal additive-overhead constant `C_bias` for `biasedHashRule` length bounds. -/
noncomputable def C_bias : ℝ :=
  ((1 + (prefixBinNat (Encodable.encode biasHashCode).bits.length).length +
    (Encodable.encode biasHashCode).bits.length + defaultProg.length + 93 : ℕ) : ℝ)

lemma C_bias_def :
    C_bias = ((1 + (prefixBinNat (Encodable.encode biasHashCode).bits.length).length +
      (Encodable.encode biasHashCode).bits.length + defaultProg.length + 93 : ℕ) : ℝ) := by rfl

lemma C_bias_nonneg : 0 ≤ C_bias := Nat.cast_nonneg _

private lemma logb_two_natCast_nonneg_bias (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)

private lemma logb_add_one_le_two_mul_bias {u : ℝ} (hu : 0 ≤ u) : Real.logb 2 (u + 1) ≤ 2 * u := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.log_le_sub_one_of_pos (by linarith : 0 < u + 1), Real.log_nonneg (by linarith : 1 ≤ u + 1)]

private lemma logb_two_pow_mul_bias {k : ℕ} {x : ℝ} (hx : 0 < x) :
    Real.logb 2 ((2 : ℝ) ^ k * x) = Real.logb 2 x + k := by
  rw [Real.logb_mul (by positivity) hx.ne', ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)]; ring

private lemma length_prefixBinNat_le_five_logb (n : ℕ) :
    ((prefixBinNat n).length : ℝ) ≤ 5 * Real.logb 2 (n : ℝ) + 4 := by
  have hlog2 : ∀ k : ℕ, (Nat.log2 k : ℝ) ≤ Real.logb 2 (k : ℝ) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk; · simp
    calc (Nat.log2 k : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log2 k) := by
          rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (k : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by exact_mod_cast Nat.log2_self_le hk)
  have h1 : ((prefixBinNat n).length : ℝ) ≤
      (Nat.log2 n : ℝ) + 2 * (Nat.log2 (Nat.log2 n + 1) : ℝ) + 4 := by
    exact_mod_cast length_prefixBinNat_le n
  have h3 : (Nat.log2 (Nat.log2 n + 1) : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ) + 1) := by
    refine (hlog2 (Nat.log2 n + 1)).trans ?_; push_cast
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith [hlog2 n])
  linarith [hlog2 n, logb_add_one_le_two_mul_bias (logb_two_natCast_nonneg_bias n)]

/-- Deterministic description-length upper bound for `biasedHashRule α m S` in terms of
`biasTableP α m / biasTableQ m`, valid for all `m ≥ 1` and all `S`. -/
theorem biasedHashRule_length_le_approx {α : ℝ} (hα1 : α ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m)
    (S : Fin m → (ℕ → Bool) × Bool) : ((biasedHashRule α m S).length : ℝ) ≤
      (m : ℝ) * (-Real.logb 2 (1 - (biasTableP α m : ℝ) / biasTableQ m)) +
        C_bias * (Real.logb 2 (m : ℝ) + 1) := by
  let b := biasTableB m; let p := biasTableP α m; let q := biasTableQ m
  let r := biasSeedLen m b p q
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp1 : 1 ≤ p := one_le_biasTableP α m
  have hpq : 2 * p ≤ q := two_mul_biasTableP_le_biasTableQ hα1 hm
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h2p_q : (2 : ℝ) * p ≤ q := by exact_mod_cast hpq
  have hθ_half : (p : ℝ) / q ≤ 1 / 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
  have hpq_pos : 0 < (p : ℝ) / q := by positivity
  have h1θ_pos : 0 < 1 - (p : ℝ) / q := by linarith
  have h1θ_lt1 : 1 - (p : ℝ) / q < 1 := by linarith
  have hneg_log_nn : 0 ≤ -Real.logb 2 (1 - (p : ℝ) / q) :=
    (neg_pos.mpr (Real.logb_neg (by norm_num) h1θ_pos h1θ_lt1)).le
  have hneg_log_le1 : -Real.logb 2 (1 - (p : ℝ) / q) ≤ 1 := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) / q)
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)] at hle; linarith
  have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) := logb_two_natCast_nonneg_bias m
  have hC_ge_def : (defaultProg.length : ℝ) ≤ C_bias := by rw [C_bias_def]; push_cast; linarith
  have hC_ge_27 : (27 : ℝ) ≤ C_bias := by rw [C_bias_def]; push_cast; linarith
  rw [biasedHashRule_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; dsimp only
  rcases hseed : biasedHashSeed m b p q r S with _ | seed
  · dsimp only
    have h1 : (defaultProg.length : ℝ) ≤ C_bias * (Real.logb 2 (m : ℝ) + 1) :=
      hC_ge_def.trans (le_mul_of_one_le_right C_bias_nonneg (by linarith))
    nlinarith
  · dsimp only
    have hseed_len : seed.length = r := mem_wordsOfLength.mp
      (List.mem_of_find?_eq_some (by simpa [biasedHashSeed_def] using hseed))
    let cOver := 1 + (prefixBinNat (Encodable.encode biasHashCode).bits.length).length +
      (Encodable.encode biasHashCode).bits.length
    let data := prefixBinNat m ++ prefixBinNat b ++ prefixBinNat p ++ prefixBinNat q ++ seed
    have hlen_nat : (biasedHashProg m b p q seed).length = cOver +
        (prefixBinNat data.length).length + (prefixBinNat m).length +
        (prefixBinNat b).length + (prefixBinNat p).length + (prefixBinNat q).length + r := by
      rw [biasedHashProg_def, length_encodeCompactProg]
      simp only [List.length_append, hseed_len, data, cOver]; omega
    have hdata_len_nat : data.length = (prefixBinNat m).length + (prefixBinNat b).length +
        (prefixBinNat p).length + (prefixBinNat q).length + r := by
      simp [data, hseed_len, List.length_append]; ring
    have hpm := length_prefixBinNat_le_five_logb m
    have hpp : ((prefixBinNat p).length : ℝ) ≤ 5 * Real.logb 2 (m : ℝ) + 4 := by
      have hp_le_m : p ≤ m := biasTableP_le_self hα1 hm
      have hsz : (prefixBinNat p).length ≤ (prefixBinNat m).length := by
        simp only [prefixBinNat_def, List.length_append, length_selfDelim, Nat.size_eq_bits_len]
        have h1 := Nat.size_le_size hp_le_m; have h2 := Nat.size_le_size h1; omega
      exact (Nat.cast_le.mpr hsz).trans hpm
    have hpb : ((prefixBinNat b).length : ℝ) ≤ 5 * Real.logb 2 (m : ℝ) + 29 := by
      have hb_pos : (0 : ℝ) < b := by dsimp [b]; rw [biasTableB_def]; positivity
      have hb_le : (b : ℝ) ≤ (2 : ℝ) ^ 5 * m := by
        dsimp [b]; rw [biasTableB_def]; push_cast; linarith
      have hlogb : Real.logb 2 (b : ℝ) ≤ Real.logb 2 (m : ℝ) + 5 :=
        (Real.logb_le_logb_of_le (by norm_num) hb_pos hb_le).trans_eq
          (by rw [logb_two_pow_mul_bias hm_pos]; push_cast; ring)
      linarith [length_prefixBinNat_le_five_logb b]
    have hpq_len : ((prefixBinNat q).length : ℝ) ≤ 5 * Real.logb 2 (m : ℝ) + 9 := by
      have hlogq : Real.logb 2 (q : ℝ) = Real.logb 2 (m : ℝ) + 1 := by
        dsimp [q]; rw [biasTableQ_def]; push_cast
        rw [show (2 : ℝ) * m = (2 : ℝ) ^ 1 * m by norm_num, logb_two_pow_mul_bias hm_pos]; norm_num
      linarith [length_prefixBinNat_le_five_logb q]
    have hr_lt : (r : ℝ) ≤
        (m : ℝ) * (-Real.logb 2 (1 - (p : ℝ) / q)) + 2 * Real.logb 2 (m : ℝ) + 8 := by
      have hceil := (biasSeedLen_lt_add_three (m := m) (b := b) h1θ_pos h1θ_lt1).le
      have hb_eq : (b : ℝ) = 2 * (m : ℝ) + 20 := by dsimp [b]; rw [biasTableB_def]; push_cast; ring
      have hlog_mb3 : Real.logb 2 ((m : ℝ) * b + 3) ≤ 2 * Real.logb 2 (m : ℝ) + 5 := by
        refine (Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by rw [hb_eq]; nlinarith : (m : ℝ) * b + 3 ≤ (2 : ℝ) ^ 5 * (m : ℝ) ^ 2)).trans_eq ?_
        rw [logb_two_pow_mul_bias (by positivity), ← Real.rpow_natCast (m : ℝ) 2,
          Real.logb_rpow_eq_mul_logb_of_pos hm_pos]; push_cast; ring
      linarith
    have hlogm_le_m : Real.logb 2 (m : ℝ) ≤ m := by
      have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm_pos
        (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le : (m : ℝ) ≤ (2 : ℝ) ^ m)
      rwa [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at hle
    have hdata_le : (data.length : ℝ) ≤ (2 : ℝ) ^ 7 * (m : ℝ) := by
      have hd_cast : (data.length : ℝ) = ((prefixBinNat m).length : ℝ) +
          ((prefixBinNat b).length : ℝ) + ((prefixBinNat p).length : ℝ) +
          ((prefixBinNat q).length : ℝ) + (r : ℝ) := by rw [hdata_len_nat]; push_cast; ring
      nlinarith
    have hd_pos : 0 < data.length := by
      rw [hdata_len_nat]
      have : 0 < (prefixBinNat m).length := by simp [prefixBinNat_def, length_selfDelim]
      omega
    have hpdata : ((prefixBinNat data.length).length : ℝ) ≤ 5 * Real.logb 2 (m : ℝ) + 39 := by
      have hlogd : Real.logb 2 (data.length : ℝ) ≤ Real.logb 2 (m : ℝ) + 7 :=
        (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hd_pos) hdata_le).trans_eq
          (by rw [logb_two_pow_mul_bias hm_pos]; push_cast; ring)
      linarith [length_prefixBinNat_le_five_logb data.length]
    have hlen_cast : ((biasedHashProg m b p q seed).length : ℝ) = (cOver : ℝ) +
        ((prefixBinNat data.length).length : ℝ) + ((prefixBinNat m).length : ℝ) +
        ((prefixBinNat b).length : ℝ) + ((prefixBinNat p).length : ℝ) +
        ((prefixBinNat q).length : ℝ) + (r : ℝ) := by rw [hlen_nat]; push_cast; ring
    have hcOver_le : (cOver : ℝ) + 93 ≤ C_bias := by
      rw [C_bias_def]; dsimp [cOver]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) defaultProg.length]
    nlinarith [hC_ge_27]

/-- Deterministic description-length upper bound for `biasedHashRule α m S` for all sufficiently
large `m` (`⌈1 / (2 * α)⌉₊ ≤ m`). -/
theorem biasedHashRule_length_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) {m : ℕ}
    (hm : ⌈1 / (2 * α)⌉₊ ≤ m) (S : Fin m → (ℕ → Bool) × Bool) :
    ((biasedHashRule α m S).length : ℝ) ≤
      (m : ℝ) * (-Real.logb 2 (1 - α)) + C_bias * (Real.logb 2 (m : ℝ) + 1) := by
  have hm1 : 1 ≤ m := by
    have h2α : (1 : ℝ) ≤ 1 / (2 * α) := (one_le_div (by positivity)).mpr (by linarith)
    have : 1 ≤ ⌈1 / (2 * α)⌉₊ := by exact_mod_cast h2α.trans (Nat.le_ceil _)
    omega
  have hle_approx := biasedHashRule_length_le_approx hα1 hm1 S
  have hpq_le : (biasTableP α m : ℝ) / biasTableQ m ≤ α := biasTableP_div_biasTableQ_le hα0 hm
  have hlog_le : -Real.logb 2 (1 - (biasTableP α m : ℝ) / biasTableQ m) ≤ -Real.logb 2 (1 - α) :=
    neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (by linarith : 0 < 1 - α) (by linarith))
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Integrability of `(biasedHashRule α m S).length` under
`iidSampleMeasure zeroUniformSource m`. -/
theorem integrable_length_biasedHashRule {α : ℝ} (hα1 : α ≤ 1 / 2) (m : ℕ) :
    Integrable (fun S ↦ ((biasedHashRule α m S).length : ℝ))
      (iidSampleMeasure zeroUniformSource m) := by
  have hmeas : Measurable (fun S : Fin m → (ℕ → Bool) × Bool ↦
      ((biasedHashRule α m S).length : ℝ)) :=
    (Measurable.of_discrete : Measurable fun p : List Bool ↦ (p.length : ℝ)).comp
      (measurable_biasedHashRule α m)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Integrable.of_bound hmeas.aestronglyMeasurable (defaultProg.length : ℝ)
      (ae_of_all _ fun S ↦ by simp [biasedHashRule_def])
  · let B : ℝ := (m : ℝ) * (-Real.logb 2 (1 - (biasTableP α m : ℝ) / biasTableQ m)) +
      C_bias * (Real.logb 2 (m : ℝ) + 1)
    refine Integrable.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ fun S ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact biasedHashRule_length_le_approx hα1 hm S

/-- Expected population error of `biasedHashRule α m` under `zeroUniformSource` converges to `α`. -/
theorem tendsto_ruleError_biasedHashRule {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    Filter.Tendsto (fun m : ℕ ↦ ruleError zeroUniformSource (biasedHashRule α m))
      Filter.atTop (nhds α) := by
  have hbound : ∀ m : ℕ, 1 ≤ m →
      |ruleError zeroUniformSource (biasedHashRule α m) - α| ≤ 3 / (2 * (m : ℝ)) := fun m hm ↦ by
    let b := biasTableB m; let p := biasTableP α m; let q := biasTableQ m
    let r := biasSeedLen m b p q; let P := iidSampleMeasure zeroUniformSource m
    have hint_pop : Integrable (fun S ↦ popError zeroUniformSource (biasedHashRule α m S)) P :=
      integrable_popError_comp (measurable_biasedHashRule α m)
    have hconst_int : Integrable (fun _ : Fin m → (ℕ → Bool) × Bool ↦ (p : ℝ) / q) P :=
      integrable_const _
    have hae : ∀ᵐ S ∂P,
        |popError zeroUniformSource (biasedHashRule α m S) - (p : ℝ) / q| ≤ 1 / (m : ℝ) := by
      rcases isValidBiasTable_iff.mp (firstBiasTable_isValid hm (one_le_biasTableP α m)
        (two_mul_biasTableP_le_biasTableQ hα1 hm)) with ⟨hbal, _⟩
      filter_upwards [ae_sample_snd_zeroUniformSource m] with S hS
      rcases biasedHashSeed_eq_some_of_all_false hα1 hm hS with ⟨seed, hseed_mem, hseed_eq, _⟩
      have hrule : biasedHashRule α m S = biasedHashProg m b p q seed := by
        dsimp only [b, p, q, r] at hseed_eq ⊢
        rw [biasedHashRule_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        dsimp only; rw [hseed_eq]
      have hpop : popError zeroUniformSource (biasedHashRule α m S) =
          ((Finset.univ.filter (fun w : Fin b → Bool ↦
            evalBiasTable r b (firstBiasTable m b p q r) seed (List.ofFn w) = true)).card : ℝ) /
            (2 : ℝ) ^ b := by
        rw [hrule]; refine popError_eq_card_div_pow_of_dependsOn_prefix fun x ↦ ?_
        rw [evalProgBool_biasedHashProg, mem_wordsOfLength.mp hseed_mem, prefixBits_def]
      rw [hpop]; have hrow := hbal seed hseed_mem
      rw [rowCountList_eq_card, length_wordsOfLength b] at hrow
      exact_mod_cast (balanced_iff_nat hm (by rw [biasTableQ_def]; omega)
        Nat.one_le_two_pow).mpr hrow
    have hrule_pq :
        |ruleError zeroUniformSource (biasedHashRule α m) - (p : ℝ) / q| ≤ 1 / (m : ℝ) := by
      have heq : ruleError zeroUniformSource (biasedHashRule α m) - (p : ℝ) / q =
          ∫ S, (popError zeroUniformSource (biasedHashRule α m S) - (p : ℝ) / q) ∂P := by
        rw [ruleError_def, integral_sub hint_pop hconst_int, integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      rw [heq]; refine abs_integral_le_integral_abs.trans ?_
      simpa [probReal_univ] using integral_mono_ae (hint_pop.sub hconst_int).abs
        (integrable_const (1 / (m : ℝ))) hae
    calc |ruleError zeroUniformSource (biasedHashRule α m) - α|
        ≤ |ruleError zeroUniformSource (biasedHashRule α m) - (p : ℝ) / q| +
            |(p : ℝ) / q - α| := abs_sub_le _ _ _
      _ ≤ 1 / (m : ℝ) + 1 / (2 * (m : ℝ)) :=
          add_le_add hrule_pq (abs_biasTableP_div_biasTableQ_sub_le hα0 hα1 hm)
      _ = 3 / (2 * (m : ℝ)) := by ring
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnorm : Filter.Tendsto (fun m : ℕ ↦ ‖ruleError zeroUniformSource (biasedHashRule α m) - α‖)
      Filter.atTop (nhds 0) := squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ by
      rw [Real.norm_eq_abs]; exact (hbound m hm).trans_eq (by ring)) hlim
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).add_const α

/-- **Tightness of the agnostic generalization guarantee** (`paper_generalization.tex:86`):
on `zeroUniformSource` (`X ~ uniformBitSeqMeasure`, `Y = false`), for any `α ∈ (0, 1 / 2]` the
interpolating rule family `biasedHashRule α m` satisfies:
- `-log₂(1 - L_D(A_m)) → -log₂(1 - α)`,
- `I(S; A_m(S)) / (m ln 2) → -log₂(1 - α)`,
- `E[|A_m(S)|] / m → -log₂(1 - α)`, and
- `1 - 2 ^ (-(-log₂(1 - α))) = α`. -/
theorem agnostic_gen_mi_tight {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    Filter.Tendsto (fun m : ℕ ↦
        -Real.logb 2 (1 - ruleError zeroUniformSource (biasedHashRule α m)))
      Filter.atTop (nhds (-Real.logb 2 (1 - α))) ∧
    Filter.Tendsto (fun m : ℕ ↦ (InformationTheory.mutualInfoRV id (biasedHashRule α m)
        (iidSampleMeasure zeroUniformSource m)).toReal / Real.log 2 / m)
      Filter.atTop (nhds (-Real.logb 2 (1 - α))) ∧
    Filter.Tendsto (fun m : ℕ ↦ (∫ S, ((biasedHashRule α m S).length : ℝ)
        ∂(iidSampleMeasure zeroUniformSource m)) / m)
      Filter.atTop (nhds (-Real.logb 2 (1 - α))) ∧
    1 - (2 : ℝ) ^ (-(-Real.logb 2 (1 - α))) = α := by
  have hrule := tendsto_ruleError_biasedHashRule hα0 hα1; have h1α_pos : 0 < 1 - α := by linarith
  have hlow : Filter.Tendsto (fun m : ℕ ↦
      -Real.logb 2 (1 - ruleError zeroUniformSource (biasedHashRule α m)))
      Filter.atTop (nhds (-Real.logb 2 (1 - α))) :=
    (((Real.continuousAt_log h1α_pos.ne').div_const (Real.log 2)).tendsto.comp
      (tendsto_const_nhds (x := (1 : ℝ)).sub hrule)).neg
  have hlogm_div : Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 (m : ℝ) / m) Filter.atTop (nhds 0) := by
    have hdiv := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).div_const (Real.log 2)
    rw [zero_div] at hdiv
    exact hdiv.congr fun m ↦ by simp only [Function.comp_apply, id_eq, Real.logb, div_right_comm]
  have hup_lim : Filter.Tendsto
      (fun m : ℕ ↦ -Real.logb 2 (1 - α) + C_bias * (Real.logb 2 (m : ℝ) + 1) / m)
      Filter.atTop (nhds (-Real.logb 2 (1 - α))) := by
    have h1m : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / m) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h0 : Filter.Tendsto (fun m : ℕ ↦ C_bias * (Real.logb 2 (m : ℝ) / m + 1 / m))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero, add_zero] using (hlogm_div.add h1m).const_mul C_bias
    have h1 := (tendsto_const_nhds (x := -Real.logb 2 (1 - α))).add h0
    rw [add_zero] at h1; exact h1.congr fun m ↦ by ring
  let M₀ : ℕ := max 1 ⌈1 / (2 * α)⌉₊
  have hev_ag : ∀ᶠ m : ℕ in Filter.atTop,
      -Real.logb 2 (1 - ruleError zeroUniformSource (biasedHashRule α m)) ≤
        (InformationTheory.mutualInfoRV id (biasedHashRule α m)
          (iidSampleMeasure zeroUniformSource m)).toReal / Real.log 2 / m ∧
      (InformationTheory.mutualInfoRV id (biasedHashRule α m)
          (iidSampleMeasure zeroUniformSource m)).toReal / Real.log 2 / m ≤
        (∫ S, ((biasedHashRule α m S).length : ℝ) ∂(iidSampleMeasure zeroUniformSource m)) / m ∧
      (∫ S, ((biasedHashRule α m S).length : ℝ) ∂(iidSampleMeasure zeroUniformSource m)) / m ≤
        -Real.logb 2 (1 - α) + C_bias * (Real.logb 2 (m : ℝ) + 1) / m := by
    refine (Filter.eventually_ge_atTop M₀).mono fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (le_max_left 1 _).trans hm
    have hm_ceil : ⌈1 / (2 * α)⌉₊ ≤ m := (le_max_right 1 _).trans hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    obtain ⟨_, h1, h2⟩ := agnostic_gen_mi hm1 (isInterpolatingRule_biasedHashRule hα1 m)
      (integrable_length_biasedHashRule hα1 m)
    refine ⟨h1, h2, ?_⟩
    have hlen_int : ∫ S, ((biasedHashRule α m S).length : ℝ)
        ∂(iidSampleMeasure zeroUniformSource m) ≤
        (m : ℝ) * (-Real.logb 2 (1 - α)) + C_bias * (Real.logb 2 (m : ℝ) + 1) := by
      simpa [probReal_univ] using integral_mono (integrable_length_biasedHashRule hα1 m)
        (integrable_const _) (fun S ↦ biasedHashRule_length_le hα0 hα1 hm_ceil S)
    rw [div_le_iff₀ hm_pos]
    have heq : (-Real.logb 2 (1 - α) + C_bias * (Real.logb 2 (m : ℝ) + 1) / m) * m =
        (m : ℝ) * (-Real.logb 2 (1 - α)) + C_bias * (Real.logb 2 (m : ℝ) + 1) := by
      field_simp [hm_pos.ne']
    linarith
  refine ⟨hlow, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup_lim
    (hev_ag.mono fun _ h ↦ h.1) (hev_ag.mono fun _ h ↦ h.2.1.trans h.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup_lim
      (hev_ag.mono fun _ h ↦ h.1.trans h.2.1) (hev_ag.mono fun _ h ↦ h.2.2), ?_⟩
  rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) h1α_pos]; ring

end BiasedHashRule

end Papers.arxiv_2302_07263

end
