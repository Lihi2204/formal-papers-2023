module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Chernoff
public import Papers.arxiv_2311_10924.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chernoff Bounds, Negative Correlation, and Threshold Tails

Formalizes the concentration inequalities of `arXiv:2311.10924`:
* Theorem 2.1 (`lemma:chernoff`, `main.tex:256-264`): multiplicative Chernoff bounds for
  independent `[0, 1]`-valued random variables, recalling `CslibFrontier.Probability.Chernoff`.
* Lemma 4.4 (`chernoff`, `main.tex:528-533`): one-sided (`NegativelyCorrelatedUpper`) and
  two-sided (`NegativelyCorrelated`) negative correlation for Boolean random variables, together
  with the Panconesi–Srinivasan MGF expansion and sharp two-sided Chernoff repair
  (`chernoff_negatively_correlated`). (A concrete counterexample refuting the literal one-sided
  statement of `main.tex:528-533` is proved in `Sampling.lean`.)
* Reusable threshold tail bounds (`negCorr_threshold_lower`, `negCorr_threshold_upper_small`,
  `negCorr_threshold_upper_large`) specialized to `ξ = 60 log n / ε²`.

## Main definitions

* `Papers.arxiv_2311_10924.boolSum`, `boolMean`: sum and mean of Boolean random variables.
* `Papers.arxiv_2311_10924.NegativelyCorrelatedUpper`, `NegativelyCorrelatedLower`,
  `NegativelyCorrelated`: one-sided and two-sided negative correlation predicates.

## Main results

* `Papers.arxiv_2311_10924.chernoff_indep_two_sided`, `chernoff_indep_upper`:
  Theorem 2.1 (`lemma:chernoff`, `main.tex:256-264`).
* `Papers.arxiv_2311_10924.negCorr_upper_tail`, `negCorr_lower_tail`,
  `chernoff_negatively_correlated`: sharp Case-1 repair of Lemma 4.4 (`main.tex:529-533`).
* `Papers.arxiv_2311_10924.negCorr_threshold_lower`, `negCorr_threshold_upper_small`,
  `negCorr_threshold_upper_large`: polynomial `1 / n^7` and `1 / n^20` threshold tail bounds.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal

section StandardChernoff

/-- **Theorem 2.1(A) (`lemma:chernoff`, `main.tex:259`)**: two-sided multiplicative Chernoff bound
for independent `[0, 1]`-valued random variables. Directly recalls
`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`. -/
theorem chernoff_indep_two_sided {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((pi p).toOuterMeasure {outcome | δ * ∑ i, ∑ a, (p i a).toReal * score i a ≤
      |∑ i, score i (outcome i) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal ≤
        2 * Real.exp (-(δ ^ 2 * (∑ i, ∑ a, (p i a).toReal * score i a) / 3)) :=
  pi_sum_abs_sub_mean_ge_mul p score hscore hδ0 hδ1

/-- **Theorem 2.1(B) (`lemma:chernoff`, `main.tex:261`)**: upper-tail multiplicative Chernoff bound
for independent `[0, 1]`-valued random variables. Directly recalls
`Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`. -/
theorem chernoff_indep_upper {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μ δ : ℝ} (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((pi p).toOuterMeasure {outcome | (1 + δ) * μ ≤ ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 3)) :=
  pi_sum_ge_one_add_mul_of_le_one p score hscore hμ hδ0 hδ1

/-- Lower-tail multiplicative Chernoff bound for independent `[0, 1]`-valued random variables. -/
theorem chernoff_indep_lower {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μ δ : ℝ} (hμ : μ ≤ ∑ i, ∑ a, (p i a).toReal * score i a) (hδ0 : 0 ≤ δ) :
    ((pi p).toOuterMeasure {outcome | ∑ i, score i (outcome i) ≤ (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 2)) :=
  pi_sum_le_one_sub_mul p score hscore hμ hδ0

end StandardChernoff

section NegativeCorrelation

variable {Ω ι : Type*}

/-- Real-valued sum `∑ i, X_i(ω)` of a finite family of Boolean random variables. -/
@[expose] def boolSum [Fintype ι] (X : ι → Ω → Bool) (ω : Ω) : ℝ :=
  ∑ i : ι, if X i ω then (1 : ℝ) else 0

/-- Expected value `E[∑ i, X_i] = ∑ i, Pr[X_i = 1]` of a finite family of Boolean random
variables under a discrete distribution `μ`. -/
@[expose] noncomputable def boolMean [Fintype ι] (μ : PMF Ω) (X : ι → Ω → Bool) : ℝ :=
  ∑ i : ι, (μ.toOuterMeasure {ω | X i ω = true}).toReal

/-- Sum expansion of `boolSum X ω`. -/
theorem boolSum_eq_sum [Fintype ι] (X : ι → Ω → Bool) (ω : Ω) :
    boolSum X ω = ∑ i : ι, if X i ω then (1 : ℝ) else 0 := rfl

/-- Marginal sum expansion of `boolMean μ X`. -/
theorem boolMean_eq_sum_prob [Fintype ι] (μ : PMF Ω) (X : ι → Ω → Bool) :
    boolMean μ X = ∑ i : ι, (μ.toOuterMeasure {ω | X i ω = true}).toReal := rfl

/-- `boolSum` is always nonnegative. -/
theorem boolSum_nonneg [Fintype ι] (X : ι → Ω → Bool) (ω : Ω) : 0 ≤ boolSum X ω := by
  unfold boolSum
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- `boolMean` is always nonnegative. -/
theorem boolMean_nonneg [Fintype ι] (μ : PMF Ω) (X : ι → Ω → Bool) : 0 ≤ boolMean μ X := by
  unfold boolMean
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `boolMean μ X` equals the expectation `∑ ω, μ(ω) · boolSum X ω` on a finite space. -/
theorem boolMean_eq_sum [Fintype Ω] [Fintype ι] (μ : PMF Ω) (X : ι → Ω → Bool) :
    boolMean μ X = ∑ ω : Ω, (μ ω).toReal * boolSum X ω := by
  unfold boolMean boolSum
  simp_rw [toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : X i ω = true <;> simp [h]

/-- Upper (1-sided) negative correlation, matching `main.tex:528` in cleared-denominator form:
for every finite subset `S` and `a ∈ S`,
`Pr[∀ i ∈ S, X_i = 1] ≤ Pr[X_a = 1] · Pr[∀ b ∈ S \ {a}, X_b = 1]`. -/
@[expose] def NegativelyCorrelatedUpper (μ : PMF Ω) (X : ι → Ω → Bool) : Prop :=
  ∀ (S : Finset ι) (a : ι), a ∈ S →
    (μ.toOuterMeasure {ω | ∀ i ∈ S, X i ω = true}).toReal ≤
      (μ.toOuterMeasure {ω | X a ω = true}).toReal *
        (μ.toOuterMeasure {ω | ∀ b ∈ S, b ≠ a → X b ω = true}).toReal

/-- Equivalence between `NegativelyCorrelatedUpper` and the literal conditional probability
inequality `Pr[X_a = 1 | ∀ b ∈ S \ {a}, X_b = 1] ≤ Pr[X_a = 1]` whenever the conditioning event
has positive probability (`main.tex:528`). -/
theorem negativelyCorrelatedUpper_iff_cond (μ : PMF Ω) (X : ι → Ω → Bool) :
    NegativelyCorrelatedUpper μ X ↔
      ∀ (S : Finset ι) (a : ι), a ∈ S →
        0 < (μ.toOuterMeasure {ω | ∀ b ∈ S, b ≠ a → X b ω = true}).toReal →
        (μ.toOuterMeasure {ω | ∀ i ∈ S, X i ω = true}).toReal /
          (μ.toOuterMeasure {ω | ∀ b ∈ S, b ≠ a → X b ω = true}).toReal ≤
          (μ.toOuterMeasure {ω | X a ω = true}).toReal := by
  constructor
  · intro h S a ha hpos
    rw [div_le_iff₀ hpos]
    exact h S a ha
  · intro h S a ha
    have hsub : {ω | ∀ i ∈ S, X i ω = true} ⊆ {ω | ∀ b ∈ S, b ≠ a → X b ω = true} :=
      fun ω hω b hb _ ↦ hω b hb
    have hmono : (μ.toOuterMeasure {ω | ∀ i ∈ S, X i ω = true}).toReal ≤
        (μ.toOuterMeasure {ω | ∀ b ∈ S, b ≠ a → X b ω = true}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono hsub)
    by_cases hpos : 0 < (μ.toOuterMeasure {ω | ∀ b ∈ S, b ≠ a → X b ω = true}).toReal
    · exact (div_le_iff₀ hpos).1 (h S a ha hpos)
    · have h0 : (μ.toOuterMeasure {ω | ∀ b ∈ S, b ≠ a → X b ω = true}).toReal = 0 :=
        le_antisymm (le_of_not_gt hpos) ENNReal.toReal_nonneg
      have hL0 : (μ.toOuterMeasure {ω | ∀ i ∈ S, X i ω = true}).toReal = 0 :=
        le_antisymm (hmono.trans_eq h0) ENNReal.toReal_nonneg
      rw [hL0, h0, mul_zero]

/-- Lower (0-sided) negative correlation: `¬X_i` is upper negatively correlated. -/
@[expose] def NegativelyCorrelatedLower (μ : PMF Ω) (X : ι → Ω → Bool) : Prop :=
  NegativelyCorrelatedUpper μ fun i ω ↦ !(X i ω)

/-- Two-sided negative correlation (Panconesi–Srinivasan): both `X_i` and `¬X_i` satisfy the
negative correlation condition. -/
@[expose] def NegativelyCorrelated (μ : PMF Ω) (X : ι → Ω → Bool) : Prop :=
  NegativelyCorrelatedUpper μ X ∧ NegativelyCorrelatedLower μ X

/-- Upper negative correlation implies the Panconesi–Srinivasan product bound
`Pr[∀ i ∈ S, X_i = 1] ≤ ∏ i ∈ S, Pr[X_i = 1]` for every finite set `S`. -/
theorem NegativelyCorrelatedUpper.prod_le {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelatedUpper μ X) (S : Finset ι) :
    (μ.toOuterMeasure {ω | ∀ i ∈ S, X i ω = true}).toReal ≤
      ∏ i ∈ S, (μ.toOuterMeasure {ω | X i ω = true}).toReal := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, Set.ofPred_true,
      Finset.prod_empty]
    have h1 : μ.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]
      simpa only [Set.indicator_univ] using μ.tsum_coe
    rw [h1, ENNReal.toReal_one]
  | insert a s ha ih =>
    have hstep := h (insert a s) a (Finset.mem_insert_self a s)
    have hrest : {ω | ∀ b ∈ insert a s, b ≠ a → X b ω = true} =
        {ω | ∀ b ∈ s, X b ω = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_insert]
      constructor
      · intro hω b hb
        exact hω b (Or.inr hb) (fun hba ↦ ha (hba ▸ hb))
      · rintro hω b (rfl | hb) hne
        · exact absurd rfl hne
        · exact hω b hb
    rw [hrest] at hstep
    rw [Finset.prod_insert ha]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih ENNReal.toReal_nonneg)

/-- Lower negative correlation implies `Pr[∀ i ∈ S, X_i = false] ≤ ∏ i ∈ S, Pr[X_i = false]`. -/
theorem NegativelyCorrelatedLower.prod_le {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelatedLower μ X) (S : Finset ι) :
    (μ.toOuterMeasure {ω | ∀ i ∈ S, X i ω = false}).toReal ≤
      ∏ i ∈ S, (μ.toOuterMeasure {ω | X i ω = false}).toReal := by
  have h1 := NegativelyCorrelatedUpper.prod_le h S
  simpa only [Bool.not_eq_true'] using h1

/-- Restricting an upper negatively correlated family via an injection preserves upper negative
correlation. -/
theorem NegativelyCorrelatedUpper.comp {κ : Type*} {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelatedUpper μ X) {f : κ → ι} (hf : Function.Injective f) :
    NegativelyCorrelatedUpper μ (fun k ω ↦ X (f k) ω) := by
  classical
  intro S a ha
  have hstep := h (S.image f) (f a) (Finset.mem_image_of_mem f ha)
  have h1 : {ω | ∀ k ∈ S, X (f k) ω = true} = {ω | ∀ i ∈ S.image f, X i ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  have h2 : {ω | ∀ b ∈ S, b ≠ a → X (f b) ω = true} =
      {ω | ∀ j ∈ S.image f, j ≠ f a → X j ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_image]
    constructor
    · rintro hω j ⟨b, hbS, rfl⟩ hne
      exact hω b hbS fun hba ↦ hne (congrArg f hba)
    · rintro hω b hbS hba
      exact hω (f b) ⟨b, hbS, rfl⟩ fun hfeq ↦ hba (hf hfeq)
  rw [h1, h2]
  exact hstep

/-- Restricting a two-sided negatively correlated family via an injection preserves two-sided
negative correlation. -/
theorem NegativelyCorrelated.comp {κ : Type*} {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelated μ X) {f : κ → ι} (hf : Function.Injective f) :
    NegativelyCorrelated μ (fun k ω ↦ X (f k) ω) :=
  ⟨h.1.comp hf, h.2.comp hf⟩

/-- Elementary expansion `∏ i ∈ S, (1 + c · 1_{f i}) = ∑ A ⊆ S, c^|A| · 1_{∀ i ∈ A, f i}`. -/
private theorem prod_one_add_mul_bool (S : Finset ι) (c : ℝ) (f : ι → Bool) :
    ∏ i ∈ S, (1 + c * if f i = true then (1 : ℝ) else 0) =
      ∑ A ∈ S.powerset, c ^ A.card * if ∀ i ∈ A, f i = true then (1 : ℝ) else 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      pow_zero, Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, mul_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ A ∈ s.powerset.image (insert a),
          c ^ A.card * (if ∀ i ∈ A, f i = true then (1 : ℝ) else 0) =
          (c * if f a = true then (1 : ℝ) else 0) *
            ∑ A ∈ s.powerset,
              c ^ A.card * (if ∀ i ∈ A, f i = true then (1 : ℝ) else 0) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun A hA ↦ ?_
          have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.1 hA h)
          rw [Finset.card_insert_of_notMem haA, pow_succ]
          by_cases hfa : f a = true
          · by_cases hAll : ∀ i ∈ A, f i = true
            · have hAll' : ∀ i ∈ insert a A, f i = true := by
                intro i hi
                rcases Finset.mem_insert.1 hi with rfl | hiA
                · exact hfa
                · exact hAll i hiA
              rw [ite_eq_left hfa, ite_eq_left hAll, ite_eq_left hAll']
              ring
            · have hAll' : ¬ ∀ i ∈ insert a A, f i = true :=
                fun h ↦ hAll fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
              rw [ite_eq_right hAll, ite_eq_right hAll']
              ring
          · have hAll' : ¬ ∀ i ∈ insert a A, f i = true :=
              fun h ↦ hfa (h a (Finset.mem_insert_self a A))
            rw [ite_eq_right hfa, ite_eq_right hAll', mul_zero, mul_zero, zero_mul]
        · intro A₁ hA₁ A₂ hA₂ heq
          have ha₁ : a ∉ A₁ := fun h ↦ ha (Finset.mem_powerset.1 hA₁ h)
          have ha₂ : a ∉ A₂ := fun h ↦ ha (Finset.mem_powerset.1 hA₂ h)
          have := congrArg (fun t ↦ t.erase a) heq
          simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [himg]
      ring
    · rw [Finset.disjoint_left]
      intro A hAs hAimg
      rcases Finset.mem_image.1 hAimg with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hAs (Finset.mem_insert_self a B))

/-- Elementary expansion `∏ i ∈ S, (1 + c · a_i) = ∑ A ⊆ S, c^|A| · ∏ i ∈ A, a_i`. -/
private theorem prod_one_add_mul_real (S : Finset ι) (c : ℝ) (a : ι → ℝ) :
    ∏ i ∈ S, (1 + c * a i) = ∑ A ∈ S.powerset, c ^ A.card * ∏ i ∈ A, a i := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      pow_zero, mul_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ A ∈ s.powerset.image (insert x), c ^ A.card * ∏ i ∈ A, a i =
          (c * a x) * ∑ A ∈ s.powerset, c ^ A.card * ∏ i ∈ A, a i := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.1 hA h)
          rw [Finset.card_insert_of_notMem hxA, Finset.prod_insert hxA, pow_succ]
          ring
        · intro A₁ hA₁ A₂ hA₂ heq
          have hx₁ : x ∉ A₁ := fun h ↦ hx (Finset.mem_powerset.1 hA₁ h)
          have hx₂ : x ∉ A₂ := fun h ↦ hx (Finset.mem_powerset.1 hA₂ h)
          have := congrArg (fun t ↦ t.erase x) heq
          simpa only [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
      rw [himg]
      ring
    · rw [Finset.disjoint_left]
      intro A hAs hAimg
      rcases Finset.mem_image.1 hAimg with ⟨B, _, rfl⟩
      exact hx (Finset.mem_powerset.1 hAs (Finset.mem_insert_self x B))

/-- Upper MGF bound for upper negatively correlated Boolean variables:
for `t ≥ 0`, `E[exp(t ∑ X_i)] ≤ exp(μ (e^t - 1))`. -/
theorem mgf_boolSum_le_of_upper [Fintype Ω] [Fintype ι] {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelatedUpper μ X) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ω : Ω, (μ ω).toReal * Real.exp (t * boolSum X ω) ≤
      Real.exp (boolMean μ X * (Real.exp t - 1)) := by
  set lam : ℝ := Real.exp t - 1
  have hlam : 0 ≤ lam := sub_nonneg.2 (Real.one_le_exp ht)
  have hexp_eq : ∀ ω : Ω, Real.exp (t * boolSum X ω) =
      ∑ A ∈ (Finset.univ : Finset ι).powerset,
        lam ^ A.card * if ∀ i ∈ A, X i ω = true then (1 : ℝ) else 0 := by
    intro ω
    rw [← prod_one_add_mul_bool Finset.univ lam (fun i ↦ X i ω)]
    unfold boolSum
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases X i ω <;> simp [lam]
  simp_rw [hexp_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ A ∈ (Finset.univ : Finset ι).powerset,
      ∑ ω : Ω, (μ ω).toReal *
        (lam ^ A.card * if ∀ i ∈ A, X i ω = true then (1 : ℝ) else 0) ≤
        lam ^ A.card * ∏ i ∈ A, (μ.toOuterMeasure {ω | X i ω = true}).toReal := by
    intro A _
    have hfactor : ∑ ω : Ω, (μ ω).toReal *
        (lam ^ A.card * if ∀ i ∈ A, X i ω = true then (1 : ℝ) else 0) =
        lam ^ A.card * (μ.toOuterMeasure {ω | ∀ i ∈ A, X i ω = true}).toReal := by
      classical
      rw [toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hA : ∀ i ∈ A, X i ω = true
      · rw [ite_eq_left hA, ite_eq_left (show ω ∈ {ω | ∀ i ∈ A, X i ω = true} from hA)]
        ring
      · rw [ite_eq_right hA, ite_eq_right (show ω ∉ {ω | ∀ i ∈ A, X i ω = true} from hA)]
        ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left (h.prod_le A) (pow_nonneg hlam _)
  calc ∑ A ∈ (Finset.univ : Finset ι).powerset,
        ∑ ω : Ω, (μ ω).toReal *
          (lam ^ A.card * if ∀ i ∈ A, X i ω = true then (1 : ℝ) else 0)
      ≤ ∑ A ∈ (Finset.univ : Finset ι).powerset,
          lam ^ A.card * ∏ i ∈ A, (μ.toOuterMeasure {ω | X i ω = true}).toReal :=
        Finset.sum_le_sum hterm
    _ = ∏ i : ι, (1 + lam * (μ.toOuterMeasure {ω | X i ω = true}).toReal) :=
        (prod_one_add_mul_real Finset.univ lam _).symm
    _ ≤ ∏ i : ι, Real.exp (lam * (μ.toOuterMeasure {ω | X i ω = true}).toReal) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
        linarith [Real.add_one_le_exp (lam * (μ.toOuterMeasure {ω | X i ω = true}).toReal)]
    _ = Real.exp (boolMean μ X * lam) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, mul_comm]
        rfl

/-- Lower MGF bound for lower negatively correlated Boolean variables:
for `t ≤ 0`, `E[exp(t ∑ X_i)] ≤ exp(μ (e^t - 1))`. -/
theorem mgf_boolSum_le_of_lower [Fintype Ω] [Fintype ι] {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelatedLower μ X) {t : ℝ} (ht : t ≤ 0) :
    ∑ ω : Ω, (μ ω).toReal * Real.exp (t * boolSum X ω) ≤
      Real.exp (boolMean μ X * (Real.exp t - 1)) := by
  set lam : ℝ := Real.exp (-t) - 1
  have hlam : 0 ≤ lam := sub_nonneg.2 (Real.one_le_exp (neg_nonneg.2 ht))
  have hexp_eq : ∀ ω : Ω, Real.exp (t * boolSum X ω) =
      Real.exp ((Fintype.card ι : ℝ) * t) *
        ∑ A ∈ (Finset.univ : Finset ι).powerset,
          lam ^ A.card * if ∀ i ∈ A, (!X i ω) = true then (1 : ℝ) else 0 := by
    intro ω
    rw [← prod_one_add_mul_bool Finset.univ lam (fun i ↦ !X i ω)]
    have hcard : Real.exp ((Fintype.card ι : ℝ) * t) = ∏ _i : ι, Real.exp t := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    rw [hcard, ← Finset.prod_mul_distrib]
    unfold boolSum
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases X i ω
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Real.exp_zero, Bool.not_false, mul_one,
        lam]
      have : Real.exp t * (1 + (Real.exp (-t) - 1)) = Real.exp (t + -t) := by
        rw [Real.exp_add]; ring
      rw [this, add_neg_cancel, Real.exp_zero]
    · simp only [↓reduceIte, mul_one, Bool.not_true, Bool.false_eq_true, mul_zero, add_zero]
  simp_rw [hexp_eq, ← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpos_pref : 0 ≤ Real.exp ((Fintype.card ι : ℝ) * t) := (Real.exp_pos _).le
  have hterm : ∀ A ∈ (Finset.univ : Finset ι).powerset,
      ∑ ω : Ω, (μ ω).toReal * Real.exp ((Fintype.card ι : ℝ) * t) *
        (lam ^ A.card * if ∀ i ∈ A, (!X i ω) = true then (1 : ℝ) else 0) ≤
        Real.exp ((Fintype.card ι : ℝ) * t) *
          (lam ^ A.card * ∏ i ∈ A, (μ.toOuterMeasure {ω | (!X i ω) = true}).toReal) := by
    intro A _
    have hfactor : ∑ ω : Ω, (μ ω).toReal * Real.exp ((Fintype.card ι : ℝ) * t) *
        (lam ^ A.card * if ∀ i ∈ A, (!X i ω) = true then (1 : ℝ) else 0) =
        Real.exp ((Fintype.card ι : ℝ) * t) *
          (lam ^ A.card * (μ.toOuterMeasure {ω | ∀ i ∈ A, (!X i ω) = true}).toReal) := by
      classical
      rw [toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hA : ∀ i ∈ A, (!X i ω) = true
      · rw [ite_eq_left hA, ite_eq_left (show ω ∈ {ω | ∀ i ∈ A, (!X i ω) = true} from hA)]
        ring
      · rw [ite_eq_right hA, ite_eq_right (show ω ∉ {ω | ∀ i ∈ A, (!X i ω) = true} from hA)]
        ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (NegativelyCorrelatedUpper.prod_le h A) (pow_nonneg hlam _))
      hpos_pref
  have hcompl : ∀ i : ι, (μ.toOuterMeasure {ω | (!X i ω) = true}).toReal =
      1 - (μ.toOuterMeasure {ω | X i ω = true}).toReal := by
    intro i
    have hset : {ω | (!X i ω) = true} = {ω | X i ω = true}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Bool.not_eq_true']
      cases X i ω <;> simp
    rw [hset]
    linarith [toOuterMeasure_toReal_add_compl μ {ω | X i ω = true}]
  have hcard : Real.exp ((Fintype.card ι : ℝ) * t) = ∏ _i : ι, Real.exp t := by
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  calc ∑ A ∈ (Finset.univ : Finset ι).powerset,
        ∑ ω : Ω, (μ ω).toReal * Real.exp ((Fintype.card ι : ℝ) * t) *
          (lam ^ A.card * if ∀ i ∈ A, (!X i ω) = true then (1 : ℝ) else 0)
      ≤ ∑ A ∈ (Finset.univ : Finset ι).powerset,
          Real.exp ((Fintype.card ι : ℝ) * t) *
            (lam ^ A.card * ∏ i ∈ A, (μ.toOuterMeasure {ω | (!X i ω) = true}).toReal) :=
        Finset.sum_le_sum hterm
    _ = Real.exp ((Fintype.card ι : ℝ) * t) *
          ∏ i : ι, (1 + lam * (μ.toOuterMeasure {ω | (!X i ω) = true}).toReal) := by
        rw [← Finset.mul_sum, ← prod_one_add_mul_real Finset.univ lam]
    _ = ∏ i : ι, (Real.exp t * (1 + lam * (1 - (μ.toOuterMeasure {ω | X i ω = true}).toReal))) := by
        rw [hcard, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hcompl i]
    _ = ∏ i : ι, (1 + (Real.exp t - 1) * (μ.toOuterMeasure {ω | X i ω = true}).toReal) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hmul : Real.exp t * Real.exp (-t) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        simp only [lam]
        linear_combination (1 - (μ.toOuterMeasure {ω | X i ω = true}).toReal) * hmul
    _ ≤ ∏ i : ι, Real.exp ((Real.exp t - 1) * (μ.toOuterMeasure {ω | X i ω = true}).toReal) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
        · have hle1 : (μ.toOuterMeasure {ω | X i ω = true}).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one μ _)
          have hsub : Real.exp t - 1 ≤ 0 := sub_nonpos.2 (Real.exp_le_one_iff.2 ht)
          have hmul := mul_le_mul_of_nonpos_left hle1 hsub
          linarith [Real.exp_pos t]
        · linarith [Real.add_one_le_exp
            ((Real.exp t - 1) * (μ.toOuterMeasure {ω | X i ω = true}).toReal)]
    _ = Real.exp (boolMean μ X * (Real.exp t - 1)) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, mul_comm]
        rfl

/-- Exponential Markov inequality for upper tails on a finite probability space. -/
private theorem markov_exp_ge [Fintype Ω] (μ : PMF Ω) (f : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    (μ.toOuterMeasure {ω | c ≤ f ω}).toReal ≤
      Real.exp (-t * c) * ∑ ω : Ω, (μ ω).toReal * Real.exp (t * f ω) := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hω : c ≤ f ω
  · simp only [Set.mem_ofPred_eq, hω, ite_true, mul_one]
    have h1 : 1 ≤ Real.exp (-t * c) * Real.exp (t * f ω) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc (μ ω).toReal = (μ ω).toReal * 1 := (mul_one _).symm
      _ ≤ (μ ω).toReal * (Real.exp (-t * c) * Real.exp (t * f ω)) :=
          mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
      _ = Real.exp (-t * c) * ((μ ω).toReal * Real.exp (t * f ω)) := by ring
  · simp only [Set.mem_ofPred_eq, hω, ite_false, mul_zero]
    positivity

/-- Exponential Markov inequality for lower tails on a finite probability space. -/
private theorem markov_exp_le [Fintype Ω] (μ : PMF Ω) (f : Ω → ℝ) {t : ℝ} (ht : t ≤ 0) (c : ℝ) :
    (μ.toOuterMeasure {ω | f ω ≤ c}).toReal ≤
      Real.exp (-t * c) * ∑ ω : Ω, (μ ω).toReal * Real.exp (t * f ω) := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hω : f ω ≤ c
  · simp only [Set.mem_ofPred_eq, hω, ite_true, mul_one]
    have h1 : 1 ≤ Real.exp (-t * c) * Real.exp (t * f ω) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc (μ ω).toReal = (μ ω).toReal * 1 := (mul_one _).symm
      _ ≤ (μ ω).toReal * (Real.exp (-t * c) * Real.exp (t * f ω)) :=
          mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
      _ = Real.exp (-t * c) * ((μ ω).toReal * Real.exp (t * f ω)) := by ring
  · simp only [Set.mem_ofPred_eq, hω, ite_false, mul_zero]
    positivity

/-- Upper multiplicative Chernoff tail for upper negatively correlated Boolean variables
(`δ ∈ [0, 1]`, upper bound `m` on the mean). -/
theorem negCorr_upper_tail [Finite Ω] [Fintype ι] {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelatedUpper μ X) {m δ : ℝ} (hm : boolMean μ X ≤ m)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (μ.toOuterMeasure {ω | (1 + δ) * m ≤ boolSum X ω}).toReal ≤
      Real.exp (-(δ ^ 2 * m / 3)) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hm0 : 0 ≤ m := (boolMean_nonneg μ X).trans hm
  have h1δ : 0 < 1 + δ := by linarith
  have hlog : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hmarkov := markov_exp_ge μ (boolSum X) hlog ((1 + δ) * m)
  have hmgf := mgf_boolSum_le_of_upper h hlog
  have hcomb : (μ.toOuterMeasure {ω | (1 + δ) * m ≤ boolSum X ω}).toReal ≤
      Real.exp (m * (δ - (1 + δ) * Real.log (1 + δ))) := by
    refine hmarkov.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, Real.exp_log h1δ, add_sub_cancel_left]
    refine Real.exp_le_exp.2 ?_
    have hmul : boolMean μ X * δ ≤ m * δ := mul_le_mul_of_nonneg_right hm hδ0
    linarith
  refine hcomb.trans (Real.exp_le_exp.2 ?_)
  have hlog_ge : 2 * δ / (δ + 2) ≤ Real.log (1 + δ) := Real.le_log_one_add_of_nonneg hδ0
  have hstep1 : m * (δ - (1 + δ) * Real.log (1 + δ)) ≤ -(δ ^ 2 * m / (2 + δ)) := by
    calc m * (δ - (1 + δ) * Real.log (1 + δ))
        ≤ m * (δ - (1 + δ) * (2 * δ / (δ + 2))) :=
          mul_le_mul_of_nonneg_left
            (sub_le_sub_left (mul_le_mul_of_nonneg_left hlog_ge (by linarith)) δ) hm0
      _ = -(δ ^ 2 * m / (2 + δ)) := by
          have h2δ : (0 : ℝ) < 2 + δ := by linarith
          field_simp [h2δ.ne']
          ring
  refine hstep1.trans ?_
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- Lower multiplicative Chernoff tail for lower negatively correlated Boolean variables
(`δ ≥ 0`, lower bound `m` on the mean). -/
theorem negCorr_lower_tail [Finite Ω] [Fintype ι] {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelatedLower μ X) {m δ : ℝ} (hm : m ≤ boolMean μ X) (hδ0 : 0 ≤ δ) :
    (μ.toOuterMeasure {ω | boolSum X ω ≤ (1 - δ) * m}).toReal ≤
      Real.exp (-(δ ^ 2 * m / 2)) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rcases lt_or_ge m 0 with hm0 | hm0
  · have hle1 : (μ.toOuterMeasure {ω | boolSum X ω ≤ (1 - δ) * m}).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one μ _)
    exact hle1.trans (Real.one_le_exp (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hm0.le) zero_le_two)))
  have hneg : -δ ≤ 0 := neg_nonpos.2 hδ0
  have hmarkov := markov_exp_le μ (boolSum X) hneg ((1 - δ) * m)
  have hmgf := mgf_boolSum_le_of_lower h hneg
  refine hmarkov.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hexp0 : Real.exp (-δ) - 1 ≤ 0 := sub_nonpos.2 (Real.exp_le_one_iff.2 hneg)
  calc -(-δ) * ((1 - δ) * m) + boolMean μ X * (Real.exp (-δ) - 1)
      ≤ -(-δ) * ((1 - δ) * m) + m * (Real.exp (-δ) - 1) :=
        add_le_add_right (mul_le_mul_of_nonpos_right hm hexp0) _
    _ ≤ -(-δ) * ((1 - δ) * m) + m * (1 - δ + δ ^ 2 / 2 - 1) := by
        gcongr
        exact Real.exp_neg_le_one_sub_add_sq_div_two hδ0
    _ = -(δ ^ 2 * m / 2) := by ring

/-- **Repaired Lemma 4.4 (`chernoff`, `main.tex:529-533`)**: under two-sided negative correlation
(`NegativelyCorrelated`, i.e. both 1-sided and 0-sided Panconesi–Srinivasan conditions), for
`ε ∈ (0, 1)`, `Pr[|X - E[X]| > ε E[X]] ≤ 2 exp(-ε² E[X] / 3) ≤ 3 exp(-ε² E[X] / 3)`. -/
theorem chernoff_negatively_correlated [Finite Ω] [Fintype ι] {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelated μ X) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (μ.toOuterMeasure {ω | ε * boolMean μ X < |boolSum X ω - boolMean μ X|}).toReal ≤
      3 * Real.exp (-(ε ^ 2 * boolMean μ X / 3)) := by
  set m := boolMean μ X
  have hm0 : 0 ≤ m := boolMean_nonneg μ X
  have hsub : {ω | ε * m < |boolSum X ω - m|} ⊆ {ω | ε * m ≤ |boolSum X ω - m|} := by
    intro ω hω
    exact le_of_lt (show ε * m < |boolSum X ω - m| from hω)
  have hmono : (μ.toOuterMeasure {ω | ε * m < |boolSum X ω - m|}).toReal ≤
      (μ.toOuterMeasure {ω | ε * m ≤ |boolSum X ω - m|}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono hsub)
  have hunion := toOuterMeasure_abs_sub_ge_toReal_le μ (boolSum X) m (ε * m)
  simp only [show m + ε * m = (1 + ε) * m by ring, show m - ε * m = (1 - ε) * m by ring] at hunion
  have hup := negCorr_upper_tail h.1 le_rfl hε0.le hε1.le
  have hlo := negCorr_lower_tail h.2 le_rfl hε0.le
  have hcmp : Real.exp (-(ε ^ 2 * m / 2)) ≤ Real.exp (-(ε ^ 2 * m / 3)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  have hexp_pos : 0 ≤ Real.exp (-(ε ^ 2 * m / 3)) := (Real.exp_pos _).le
  linarith

end NegativeCorrelation

section ThresholdTails

variable {Ω ι : Type*}

/-- Exponential-to-polynomial tail helper: for `n ≥ 2`, `ε > 0`, and `μ ≥ ξ = 60 log n / ε²`,
`exp (-(ε² μ / 8)) ≤ 1 / n ^ 7`. -/
theorem exp_neg_sq_mul_threshold_div_eight_le {n : ℕ} {ε μ : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε)
    (hμ : threshold n ε ≤ μ) : Real.exp (-(ε ^ 2 * μ / 8)) ≤ 1 / (n : ℝ) ^ 7 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε0
  have hge : 7 * Real.log (n : ℝ) ≤ ε ^ 2 * μ / 8 := by
    have h1 : ε ^ 2 * threshold n ε = 60 * Real.log (n : ℝ) := sq_mul_threshold hε0.ne'
    have h2 : ε ^ 2 * threshold n ε ≤ ε ^ 2 * μ := mul_le_mul_of_nonneg_left hμ hε2.le
    linarith
  calc Real.exp (-(ε ^ 2 * μ / 8))
      ≤ Real.exp (-(7 * Real.log (n : ℝ))) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp (7 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
    _ = ((Real.exp (Real.log (n : ℝ))) ^ 7)⁻¹ := by
        rw [show (7 : ℝ) * Real.log (n : ℝ) = ((7 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul]
    _ = 1 / (n : ℝ) ^ 7 := by rw [Real.exp_log hn_pos, one_div]

/-- Exponential-to-polynomial upper-tail helper: for `n ≥ 2`, `ε > 0`, and
`μ ≥ ξ = 60 log n / ε²`, `exp (-(ε² μ / 3)) ≤ 1 / n ^ 20`. -/
theorem exp_neg_sq_mul_threshold_div_three_le {n : ℕ} {ε μ : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε)
    (hμ : threshold n ε ≤ μ) : Real.exp (-(ε ^ 2 * μ / 3)) ≤ 1 / (n : ℝ) ^ 20 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε0
  have hge : 20 * Real.log (n : ℝ) ≤ ε ^ 2 * μ / 3 := by
    have h1 : ε ^ 2 * threshold n ε = 60 * Real.log (n : ℝ) := sq_mul_threshold hε0.ne'
    have h2 : ε ^ 2 * threshold n ε ≤ ε ^ 2 * μ := mul_le_mul_of_nonneg_left hμ hε2.le
    linarith
  calc Real.exp (-(ε ^ 2 * μ / 3))
      ≤ Real.exp (-(20 * Real.log (n : ℝ))) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp (20 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
    _ = ((Real.exp (Real.log (n : ℝ))) ^ 20)⁻¹ := by
        rw [show (20 : ℝ) * Real.log (n : ℝ) = ((20 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul]
    _ = 1 / (n : ℝ) ^ 20 := by rw [Real.exp_log hn_pos, one_div]

/-- Lower-tail bound for high-mean negatively correlated sums (`mean ≥ ξ`):
`Pr[(1 + ε) · X < m] ≤ 1 / n^7` whenever `ξ ≤ m ≤ mean`. -/
theorem negCorr_threshold_lower [Finite Ω] [Fintype ι] {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelatedLower μ X) {n : ℕ} {ε m : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm_xi : threshold n ε ≤ m) (hm_le : m ≤ boolMean μ X) :
    (μ.toOuterMeasure {ω | (1 + ε) * boolSum X ω < m}).toReal ≤ 1 / (n : ℝ) ^ 7 := by
  have hsub : {ω | (1 + ε) * boolSum X ω < m} ⊆ {ω | boolSum X ω ≤ (1 - ε / 2) * m} := by
    intro ω hω
    have hω' : (1 + ε) * boolSum X ω < m := hω
    change boolSum X ω ≤ (1 - ε / 2) * m
    have hm_nn : 0 ≤ m := (threshold_nonneg (by omega : 1 ≤ n)).trans hm_xi
    have hprod : 1 ≤ (1 + ε) * (1 - ε / 2) := by nlinarith
    have hmul : m ≤ (1 + ε) * ((1 - ε / 2) * m) := by nlinarith
    have h1ε : 0 < 1 + ε := by linarith
    exact le_of_lt ((mul_lt_mul_iff_right₀ h1ε).1 (hω'.trans_le hmul))
  have hmono : (μ.toOuterMeasure {ω | (1 + ε) * boolSum X ω < m}).toReal ≤
      (μ.toOuterMeasure {ω | boolSum X ω ≤ (1 - ε / 2) * m}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono hsub)
  have hlo := negCorr_lower_tail h hm_le (by linarith : 0 ≤ ε / 2)
  have hexp : -((ε / 2) ^ 2 * m / 2) = -(ε ^ 2 * m / 8) := by ring
  rw [hexp] at hlo
  exact hmono.trans (hlo.trans (exp_neg_sq_mul_threshold_div_eight_le hn hε0 hm_xi))

/-- Upper-tail bound for low-mean negatively correlated sums (`mean ≤ ξ`):
`Pr[2 ξ ≤ X] ≤ 1 / n^20`. -/
theorem negCorr_threshold_upper_small [Finite Ω] [Fintype ι] {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelatedUpper μ X) {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmean : boolMean μ X ≤ threshold n ε) :
    (μ.toOuterMeasure {ω | 2 * threshold n ε ≤ boolSum X ω}).toReal ≤ 1 / (n : ℝ) ^ 20 := by
  have hup := negCorr_upper_tail h hmean zero_le_one le_rfl
  rw [show (1 + 1 : ℝ) * threshold n ε = 2 * threshold n ε by ring] at hup
  refine hup.trans ?_
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hxi_nn : 0 ≤ threshold n ε := threshold_nonneg (by omega : 1 ≤ n)
  have hle : -(1 ^ 2 * threshold n ε / 3) ≤ -(ε ^ 2 * threshold n ε / 3) := by nlinarith
  exact (Real.exp_le_exp.2 hle).trans (exp_neg_sq_mul_threshold_div_three_le hn hε0 le_rfl)

/-- Upper-tail bound for high-mean negatively correlated sums (`ξ ≤ m`, `mean ≤ m`):
`Pr[(1 + ε) · m ≤ X] ≤ 1 / n^20`. -/
theorem negCorr_threshold_upper_large [Finite Ω] [Fintype ι] {μ : PMF Ω} {X : ι → Ω → Bool}
    (h : NegativelyCorrelatedUpper μ X) {n : ℕ} {ε m : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm_xi : threshold n ε ≤ m) (hmean : boolMean μ X ≤ m) :
    (μ.toOuterMeasure {ω | (1 + ε) * m ≤ boolSum X ω}).toReal ≤ 1 / (n : ℝ) ^ 20 :=
  (negCorr_upper_tail h hmean hε0.le hε1.le).trans
    (exp_neg_sq_mul_threshold_div_three_le hn hε0 hm_xi)

end ThresholdTails

end Papers.arxiv_2311_10924

end
