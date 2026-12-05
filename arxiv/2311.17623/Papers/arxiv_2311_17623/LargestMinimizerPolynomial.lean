module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Supremal inequalities for
   convex M-estimators with applications to complete and quick convergence", arXiv:2311.17623
   (v1), https://arxiv.org/abs/2311.17623. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ConvergenceRates
public import Papers.arxiv_2311_17623.ExponentialBounds
public import Papers.arxiv_2311_17623.LargestMinimizerDuality
public import Papers.arxiv_2311_17623.PetrovBound
public import Papers.arxiv_2311_17623.PolynomialBounds

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Largest-Minimizer Duality for Polynomial Bounds and Petrov Tail Rates

This module formalizes the largest-minimizer (`m̌_n = largestConvexMEstimator h t₀ X n`) duals
of Section 6 stated in the closing remark of Dietmar Ferger, "Supremal inequalities for convex
M-estimators with applications to complete and quick convergence" (`arXiv:2311.17623v1`, lines
928–929) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Left-derivative moment conditions (`(57)`, `(64)`)**: `leftDerivMoment`,
   `HasLocalLeftDerivMoment`, `supLeftDerivMoment`, and `HasUniformLeftDerivMoment`.
2. **Theorem 2 duals (`(58)`–`(60)`)**: `sup_largestConvexMEstimator_sub_poly_bound`,
   `inf_largestConvexMEstimator_sub_poly_bound`, and
   `sup_abs_largestConvexMEstimator_sub_poly_bound`.
3. **Corollaries 5–7 and Proposition 1 duals (`(65)`–`(68)`)**:
   `convergesRCompletely_largestConvexMEstimator_of_uniformLeftMoment`,
   `convergesRQuickly_largestConvexMEstimator_of_localLeftMoment`,
   `limsup_poly_tail_bounds_of_scaled_leftDeriv` (with `δ : ℝ → EReal`, `0 < K_s`, and
   repaired `-s` exponent in `(68)`), `tight_poly_sup_abs_largest_of_tendsto_atTop`,
   `tight_poly_sup_and_inf_largest_of_tendsto_atTop` (analogue of Remark `\label{conj}`), and
   `tendsto_rpow_mul_sup_abs_largestConvexMEstimator_sub_zero`.

## Main declarations

* `Papers.arxiv_2311_17623.leftDerivMoment`,
  `Papers.arxiv_2311_17623.HasLocalLeftDerivMoment`,
  `Papers.arxiv_2311_17623.supLeftDerivMoment`,
  `Papers.arxiv_2311_17623.HasUniformLeftDerivMoment`: local and uniform `s`-th left-derivative
  moments.
* `Papers.arxiv_2311_17623.sup_largestConvexMEstimator_sub_poly_bound`,
  `Papers.arxiv_2311_17623.inf_largestConvexMEstimator_sub_poly_bound`,
  `Papers.arxiv_2311_17623.sup_abs_largestConvexMEstimator_sub_poly_bound`: largest-minimizer
  Theorem 2 duals.
* `Papers.arxiv_2311_17623.convergesRCompletely_largestConvexMEstimator_of_uniformLeftMoment`,
  `Papers.arxiv_2311_17623.convergesRQuickly_largestConvexMEstimator_of_localLeftMoment`,
  `Papers.arxiv_2311_17623.limsup_poly_tail_bounds_of_scaled_leftDeriv`,
  `Papers.arxiv_2311_17623.tight_poly_sup_abs_largest_of_tendsto_atTop`,
  `Papers.arxiv_2311_17623.tight_poly_sup_and_inf_largest_of_tendsto_atTop`: largest-minimizer
  Corollaries 5–7 and Remark `\label{conj}` tightness analogue.
* `Papers.arxiv_2311_17623.tendsto_rpow_mul_sup_abs_largestConvexMEstimator_sub_zero`:
  largest-minimizer Proposition 1.

## Source correspondence

* `supremal.tex`, Section 6 (lines 814–929).

## Formalization notes

* Retains the repairs of `(59)` (`R_s(-x)`), Corollary 5 (`(65)`, `r < (1 / 2 - max γ 0) * s`),
  and `(68)` (exponent `-s`) from `PolynomialBounds.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Local and uniform `s`-th left-derivative moments (`Section 6`, `(57)`, `(64)`) -/

section LeftDerivMoments

/-- The `s`-th absolute left-derivative moment `R_s^-(x) = ∫ |D^- h(y, m + x)|^s dQ(y)`
(`Section 6`, `(57)`, lines 928–929). -/
@[expose] def leftDerivMoment {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x : ℝ) : ℝ :=
  ∫ y, |leftDeriv (h y) (m + x)| ^ s ∂Q

/-- Unfolding lemma for `leftDerivMoment`. -/
theorem leftDerivMoment_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x : ℝ) :
    leftDerivMoment Q h m s x = ∫ y, |leftDeriv (h y) (m + x)| ^ s ∂Q := rfl

/-- Local `s`-th absolute left-derivative moment condition `(57)` (`Section 6`, lines 928–929):
there exists `x₀ > 0` such that `|D^- h(y, m + x)|^s` is `Q`-integrable for all `x ∈ [-x₀, x₀]`. -/
def HasLocalLeftDerivMoment {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) : Prop :=
  0 < x₀ ∧ ∀ x ∈ Set.Icc (-x₀) x₀, Integrable (fun y ↦ |leftDeriv (h y) (m + x)| ^ s) Q

/-- Unfolding lemma for `HasLocalLeftDerivMoment`. -/
theorem hasLocalLeftDerivMoment_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) :
    HasLocalLeftDerivMoment Q h m s x₀ ↔
      0 < x₀ ∧ ∀ x ∈ Set.Icc (-x₀) x₀, Integrable (fun y ↦ |leftDeriv (h y) (m + x)| ^ s) Q :=
  Iff.rfl

/-- Uniform supremum `L_s^- = sup_{|x| ≤ x₀} R_s^-(x)` (`Section 6`, `(64)`, lines 928–929). -/
@[expose] def supLeftDerivMoment {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) : ℝ :=
  sSup ((fun x ↦ leftDerivMoment Q h m s x) '' Set.Icc (-x₀) x₀)

/-- Unfolding lemma for `supLeftDerivMoment`. -/
theorem supLeftDerivMoment_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) :
    supLeftDerivMoment Q h m s x₀ =
      sSup ((fun x ↦ leftDerivMoment Q h m s x) '' Set.Icc (-x₀) x₀) := rfl

/-- Uniform `s`-th absolute left-derivative moment condition `(64)` (`Section 6`, lines 928–929). -/
def HasUniformLeftDerivMoment {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) : Prop :=
  HasLocalLeftDerivMoment Q h m s x₀ ∧
    BddAbove ((fun x ↦ leftDerivMoment Q h m s x) '' Set.Icc (-x₀) x₀)

/-- Unfolding lemma for `HasUniformLeftDerivMoment`. -/
theorem hasUniformLeftDerivMoment_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) :
    HasUniformLeftDerivMoment Q h m s x₀ ↔
      HasLocalLeftDerivMoment Q h m s x₀ ∧
        BddAbove ((fun x ↦ leftDerivMoment Q h m s x) '' Set.Icc (-x₀) x₀) :=
  Iff.rfl

/-- `leftDerivMoment Q h m s x` is always nonnegative. -/
theorem leftDerivMoment_nonneg {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x : ℝ) :
    0 ≤ leftDerivMoment Q h m s x :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) s

/-- Under `HasUniformLeftDerivMoment`,
`leftDerivMoment Q h m s x ≤ supLeftDerivMoment Q h m s x₀` for every `x ∈ [-x₀, x₀]`. -/
theorem leftDerivMoment_le_supLeftDerivMoment {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} {m s x₀ : ℝ}
    (hunif : HasUniformLeftDerivMoment Q h m s x₀) {x : ℝ} (hx : x ∈ Set.Icc (-x₀) x₀) :
    leftDerivMoment Q h m s x ≤ supLeftDerivMoment Q h m s x₀ :=
  le_csSup hunif.2 (mem_image_of_mem _ hx)

/-- Under `HasUniformLeftDerivMoment`, `0 ≤ supLeftDerivMoment Q h m s x₀`. -/
theorem supLeftDerivMoment_nonneg {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} {m s x₀ : ℝ}
    (hunif : HasUniformLeftDerivMoment Q h m s x₀) :
    0 ≤ supLeftDerivMoment Q h m s x₀ :=
  (leftDerivMoment_nonneg Q h m s 0).trans
    (leftDerivMoment_le_supLeftDerivMoment hunif ⟨by linarith [hunif.1.1], hunif.1.1.le⟩)

end LeftDerivMoments

/-! ### 2. Reflection helpers -/

section ReflectionHelpers

private lemma convexOn_neg_arg_poly {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (fun t ↦ f (-t)) :=
  hf.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)

private lemma hasIntegrableOneSidedDerivs_neg_arg_poly {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} (hcvx : ∀ y, ConvexOn ℝ univ (h y))
    (hint : HasIntegrableOneSidedDerivs Q h) :
    HasIntegrableOneSidedDerivs Q (fun y t ↦ h y (-t)) := by
  intro t
  refine ⟨?_, ?_⟩
  · have hpt : (fun y ↦ rightDeriv (fun u ↦ h y (-u)) t) = fun y ↦ -leftDeriv (h y) (-t) :=
      funext fun y ↦ rightDeriv_neg_fun (hcvx y) t
    rw [hpt]; exact (hint (-t)).2.neg
  · have hpt : (fun y ↦ leftDeriv (fun u ↦ h y (-u)) t) = fun y ↦ -rightDeriv (h y) (-t) :=
      funext fun y ↦ leftDeriv_neg_fun (hcvx y) t
    rw [hpt]; exact (hint (-t)).1.neg

private lemma argminSet_criterionFun_neg_arg_poly {S : Type*} [MeasurableSpace S]
    (Q : Measure S) (h : S → ℝ → ℝ) (t₀ : ℝ) :
    argminSet (criterionFun Q (fun y t ↦ h y (-t)) (-t₀)) = -argminSet (criterionFun Q h t₀) := by
  ext x
  simp only [mem_argminSet_iff, Set.mem_neg, criterionFun_def, neg_neg]
  exact ⟨fun hx t ↦ by simpa using hx (-t), fun hx t ↦ by simpa using hx (-t)⟩

private lemma bddBelow_argminSet_neg_iff_poly {f : ℝ → ℝ} :
    BddBelow (argminSet (fun t ↦ f (-t))) ↔ BddAbove (argminSet f) := by
  have hset : argminSet (fun t ↦ f (-t)) = -argminSet f := by
    ext x
    simp only [mem_argminSet_iff, Set.mem_neg]
    exact ⟨fun hx t ↦ by simpa using hx (-t), fun hx t ↦ by simpa using hx (-t)⟩
  rw [hset]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨-b, fun x hx ↦ ?_⟩
    have h1 := hb (Set.neg_mem_neg.mpr hx)
    linarith
  · rintro ⟨b, hb⟩
    refine ⟨-b, fun x hx ↦ ?_⟩
    rw [Set.mem_neg] at hx
    have h1 := hb hx
    linarith

private lemma hemp_neg_arg_poly {S Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : S → ℝ → ℝ} {t₀ : ℝ} {X : ℕ → Ω → S}
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω))) :
    ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion (fun y t ↦ h y (-t)) (-t₀) X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion (fun y t ↦ h y (-t)) (-t₀) X k ω)) := by
  intro k hk
  filter_upwards [hemp k hk] with ω ⟨hne, htop⟩
  have hemp_fn : empiricalCriterion (fun y t ↦ h y (-t)) (-t₀) X k ω =
      fun t ↦ empiricalCriterion h t₀ X k ω (-t) := by
    ext t; simp [empiricalCriterion_def]
  rw [hemp_fn]
  refine ⟨?_, bddBelow_argminSet_neg_iff_poly.mpr htop⟩
  have hset : argminSet (fun t ↦ empiricalCriterion h t₀ X k ω (-t)) =
      -argminSet (empiricalCriterion h t₀ X k ω) := by
    ext t; simp only [mem_argminSet_iff, Set.mem_neg]
    exact ⟨fun hx s ↦ by simpa using hx (-s), fun hx s ↦ by simpa using hx (-s)⟩
  rw [hset]; exact hne.neg

private lemma largest_sub_eq_neg_smallest_neg_poly {S Ω : Type*}
    (h : S → ℝ → ℝ) (t₀ m : ℝ) (X : ℕ → Ω → S) (k : ℕ) (ω : Ω) :
    largestConvexMEstimator h t₀ X k ω - m =
      -(smallestConvexMEstimator (fun y t ↦ h y (-t)) (-t₀) X k ω - (-m)) := by
  have hemp_fn : empiricalCriterion (fun y t ↦ h y (-t)) (-t₀) X k ω =
      fun t ↦ empiricalCriterion h t₀ X k ω (-t) := by
    ext t; simp [empiricalCriterion_def]
  rw [largestConvexMEstimator_def, smallestConvexMEstimator_def, hemp_fn,
    largestArgmin_eq_neg_smallestArgmin]
  ring

private lemma rightDerivMoment_neg_arg {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} (hcvx : ∀ y, ConvexOn ℝ univ (h y))
    (m s x : ℝ) :
    rightDerivMoment Q (fun y t ↦ h y (-t)) (-m) s x = leftDerivMoment Q h m s (-x) := by
  have hpt : (fun y ↦ |rightDeriv (fun t ↦ h y (-t)) (-m + x)| ^ s) =
      fun y ↦ |leftDeriv (h y) (m + (-x))| ^ s := funext fun y ↦ by
    rw [rightDeriv_neg_fun (hcvx y), abs_neg]; ring_nf
  simp only [rightDerivMoment_def, leftDerivMoment_def, hpt]

private lemma hasLocalRightDerivMoment_neg_arg {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} (hcvx : ∀ y, ConvexOn ℝ univ (h y))
    {m s x₀ : ℝ} (hmom : HasLocalLeftDerivMoment Q h m s x₀) :
    HasLocalRightDerivMoment Q (fun y t ↦ h y (-t)) (-m) s x₀ := by
  refine (hasLocalRightDerivMoment_def _ _ _ _ _).mpr ⟨hmom.1, fun x hx ↦ ?_⟩
  have hpt : (fun y ↦ |rightDeriv (fun t ↦ h y (-t)) (-m + x)| ^ s) =
      fun y ↦ |leftDeriv (h y) (m + (-x))| ^ s := funext fun y ↦ by
    rw [rightDeriv_neg_fun (hcvx y), abs_neg]; ring_nf
  rw [hpt]
  exact hmom.2 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma supRightDerivMoment_image_neg_arg {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} (hcvx : ∀ y, ConvexOn ℝ univ (h y)) (m s x₀ : ℝ) :
    ((fun x ↦ rightDerivMoment Q (fun y t ↦ h y (-t)) (-m) s x) '' Set.Icc (-x₀) x₀) =
      ((fun x ↦ leftDerivMoment Q h m s x) '' Set.Icc (-x₀) x₀) := by
  ext r
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      (rightDerivMoment_neg_arg hcvx m s x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    rw [rightDerivMoment_neg_arg hcvx m s (-x), neg_neg]

private lemma hasUniformRightDerivMoment_neg_arg {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} (hcvx : ∀ y, ConvexOn ℝ univ (h y))
    {m s x₀ : ℝ} (hunif : HasUniformLeftDerivMoment Q h m s x₀) :
    HasUniformRightDerivMoment Q (fun y t ↦ h y (-t)) (-m) s x₀ := by
  refine (hasUniformRightDerivMoment_def _ _ _ _ _).mpr
    ⟨hasLocalRightDerivMoment_neg_arg hcvx hunif.1, ?_⟩
  rw [supRightDerivMoment_image_neg_arg hcvx]
  exact hunif.2

private lemma lastExitTime_congr_abs_sub_poly {Ω : Type*} {Z₁ Z₂ : ℕ → Ω → ℝ} {m₁ m₂ ε : ℝ}
    (habs : ∀ k ω, |Z₁ k ω - m₁| = |Z₂ k ω - m₂|) (ω : Ω) :
    lastExitTime Z₁ m₁ ε ω = lastExitTime Z₂ m₂ ε ω := by
  have hiff : ∀ N : ℕ, 1 ≤ N →
      ((N : ℕ∞) ≤ lastExitTime Z₁ m₁ ε ω ↔ (N : ℕ∞) ≤ lastExitTime Z₂ m₂ ε ω) := by
    intro N hN
    rw [coe_le_lastExitTime_iff _ _ _ _ hN, coe_le_lastExitTime_iff _ _ _ _ hN]
    simp_rw [habs]
  cases hx : lastExitTime Z₁ m₁ ε ω <;> cases hy : lastExitTime Z₂ m₂ ε ω
  · rfl
  · rename_i b
    have hbad : ((b + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z₂ m₂ ε ω :=
      (hiff (b + 1) (by omega)).mp (by simp [hx])
    rw [hy, Nat.cast_le] at hbad; omega
  · rename_i a
    have hbad : ((a + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z₁ m₁ ε ω :=
      (hiff (a + 1) (by omega)).mpr (by simp [hy])
    rw [hx, Nat.cast_le] at hbad; omega
  · rename_i a b
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hbad : (b : ℕ∞) ≤ lastExitTime Z₁ m₁ ε ω :=
        (hiff b (by omega)).mpr (by simp [hy])
      rw [hx, Nat.cast_le] at hbad; omega
    · rfl
    · have hbad : (a : ℕ∞) ≤ lastExitTime Z₂ m₂ ε ω :=
        (hiff a (by omega)).mp (by simp [hx])
      rw [hy, Nat.cast_le] at hbad; omega

private lemma scaled_rightDeriv_neg_tendsto_poly {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ y, ConvexOn ℝ univ (h y)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} {a_seq : ℕ → ℝ} {δ : ℝ → EReal}
    (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x))) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
      rightDeriv (criterionFun Q (fun y t ↦ h y (-t)) (-t₀)) (-m + y / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (-δ (-y))) := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have hcrit_eq : criterionFun Q (fun y t ↦ h y (-t)) (-t₀) =
      fun t ↦ criterionFun Q h t₀ (-t) := by
    ext t; simp [criterionFun_def]
  have heq : (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
      rightDeriv (criterionFun Q (fun y t ↦ h y (-t)) (-t₀)) (-m + y / a_seq n) : ℝ) : EReal)) =
      fun n : ℕ ↦ -((Real.sqrt (n : ℝ) *
        leftDeriv (criterionFun Q h t₀) (m + (-y) / a_seq n) : ℝ) : EReal) := by
    ext n
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx,
      show -(-m + y / a_seq n) = m + (-y) / a_seq n by ring, mul_neg, EReal.coe_neg]
  rw [heq]; exact (hδ (-y)).neg

private lemma tendsto_neg_neg_top_bot_poly {δ : ℝ → EReal}
    (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    Tendsto (fun y : ℝ ↦ -δ (-y)) atTop (𝓝 ⊤) ∧
      Tendsto (fun y : ℝ ↦ -δ (-y)) atBot (𝓝 ⊥) := by
  refine ⟨?_, ?_⟩
  · have heq : (𝓝 (⊤ : EReal)) = 𝓝 (-⊥) := by simp
    rw [heq]; exact (hδ_bot.comp tendsto_neg_atTop_atBot).neg
  · have heq : (𝓝 (⊥ : EReal)) = 𝓝 (-⊤) := by simp
    rw [heq]; exact (hδ_top.comp tendsto_neg_atBot_atTop).neg

end ReflectionHelpers

/-! ### 3. Section 6 duals: Theorem 2, Corollaries 5–7, and Proposition 1 -/

section PolynomialDuals

/-- **Largest-minimizer Theorem 2 `(58)`** (`Section 6`, lines 928–929): upper-tail polynomial
supremal bound for `sup_{k ≥ n} (m̌_k - m)`. -/
theorem sup_largestConvexMEstimator_sub_poly_bound
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 ≤ s) (hmom : HasLocalLeftDerivMoment Q h m s x₀)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioc 0 x₀) :
    P.real {ω | ∃ k ≥ n, x < largestConvexMEstimator h t₀ X k ω - m} ≤
      (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * leftDerivMoment Q h m s x *
        ((leftDeriv (criterionFun Q h t₀) (m + x)) ^ (-s)) * ((n : ℝ) ^ (-s / 2)) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg_poly, huniq, Set.neg_singleton]
  have hmain := inf_smallestConvexMEstimator_sub_poly_bound
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg_poly (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg_poly hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg_poly hemp) hs (hasLocalRightDerivMoment_neg_arg hcvx hmom) hn hx
  have hev : {ω | ∃ k ≥ n, x < largestConvexMEstimator h t₀ X k ω - m} =
      {ω | ∃ k ≥ n, smallestConvexMEstimator h_neg (-t₀) X k ω - (-m) < -x} := by
    ext ω; simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [largest_sub_eq_neg_smallest_neg_poly]; constructor <;> intro h <;> linarith
  have hcrit_eq : criterionFun Q h_neg (-t₀) = fun t ↦ criterionFun Q h t₀ (-t) := by
    ext t; simp [criterionFun_def, h_neg]
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have hrd : rightDeriv (criterionFun Q h_neg (-t₀)) (-m - x) =
      -leftDeriv (criterionFun Q h t₀) (m + x) := by
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx]; ring_nf
  have hmom_eq : rightDerivMoment Q h_neg (-m) s (-x) = leftDerivMoment Q h m s x := by
    rw [rightDerivMoment_neg_arg hcvx, neg_neg]
  rw [hev]
  refine hmain.trans_eq ?_
  rw [hrd, neg_neg, hmom_eq]

/-- **Largest-minimizer Theorem 2 `(59)`** (`Section 6`, lines 928–929): lower-tail polynomial
supremal bound for `inf_{k ≥ n} (m̌_k - m)`, with `R_s^-(-x)`. -/
theorem inf_largestConvexMEstimator_sub_poly_bound
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 ≤ s) (hmom : HasLocalLeftDerivMoment Q h m s x₀)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioc 0 x₀) :
    P.real {ω | ∃ k ≥ n, largestConvexMEstimator h t₀ X k ω - m < -x} ≤
      (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * leftDerivMoment Q h m s (-x) *
        ((-leftDeriv (criterionFun Q h t₀) (m - x)) ^ (-s)) * ((n : ℝ) ^ (-s / 2)) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg_poly, huniq, Set.neg_singleton]
  have hmain := sup_smallestConvexMEstimator_sub_poly_bound
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg_poly (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg_poly hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg_poly hemp) hs (hasLocalRightDerivMoment_neg_arg hcvx hmom) hn hx
  have hev : {ω | ∃ k ≥ n, largestConvexMEstimator h t₀ X k ω - m < -x} =
      {ω | ∃ k ≥ n, x < smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)} := by
    ext ω; simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [largest_sub_eq_neg_smallest_neg_poly]; constructor <;> intro h <;> linarith
  have hcrit_eq : criterionFun Q h_neg (-t₀) = fun t ↦ criterionFun Q h t₀ (-t) := by
    ext t; simp [criterionFun_def, h_neg]
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have hrd : rightDeriv (criterionFun Q h_neg (-t₀)) (-m + x) =
      -leftDeriv (criterionFun Q h t₀) (m - x) := by
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx]; ring_nf
  have hmom_eq : rightDerivMoment Q h_neg (-m) s x = leftDerivMoment Q h m s (-x) :=
    rightDerivMoment_neg_arg hcvx m s x
  rw [hev]
  refine hmain.trans_eq ?_
  rw [hrd, hmom_eq]

/-- **Largest-minimizer Theorem 2 `(60)`** (`Section 6`, lines 928–929): two-sided polynomial
supremal tail bound for `sup_{k ≥ n} |m̌_k - m|`. -/
theorem sup_abs_largestConvexMEstimator_sub_poly_bound
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 ≤ s) (hmom : HasLocalLeftDerivMoment Q h m s x₀)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioc 0 x₀) :
    P.real {ω | ∃ k ≥ n, x < |largestConvexMEstimator h t₀ X k ω - m|} ≤
      (2 : ℝ) ^ (s + 1) * marcinkiewiczZygmundConst s *
        max (leftDerivMoment Q h m s x) (leftDerivMoment Q h m s (-x)) *
        ((min (leftDeriv (criterionFun Q h t₀) (m + x))
          (-leftDeriv (criterionFun Q h t₀) (m - x))) ^ (-s)) *
        ((n : ℝ) ^ (-s / 2)) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg_poly, huniq, Set.neg_singleton]
  have hmain := sup_abs_smallestConvexMEstimator_sub_poly_bound
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg_poly (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg_poly hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg_poly hemp) hs (hasLocalRightDerivMoment_neg_arg hcvx hmom) hn hx
  have hev : {ω | ∃ k ≥ n, x < |largestConvexMEstimator h t₀ X k ω - m|} =
      {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)|} := by
    ext ω; simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [largest_sub_eq_neg_smallest_neg_poly, abs_neg]
  have hcrit_eq : criterionFun Q h_neg (-t₀) = fun t ↦ criterionFun Q h t₀ (-t) := by
    ext t; simp [criterionFun_def, h_neg]
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have hrd1 : rightDeriv (criterionFun Q h_neg (-t₀)) (-m + x) =
      -leftDeriv (criterionFun Q h t₀) (m - x) := by
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx]; ring_nf
  have hrd2 : -rightDeriv (criterionFun Q h_neg (-t₀)) (-m - x) =
      leftDeriv (criterionFun Q h t₀) (m + x) := by
    rw [hcrit_eq, rightDeriv_neg_fun hM_cvx]; ring_nf
  have hmom1 : rightDerivMoment Q h_neg (-m) s x = leftDerivMoment Q h m s (-x) :=
    rightDerivMoment_neg_arg hcvx m s x
  have hmom2 : rightDerivMoment Q h_neg (-m) s (-x) = leftDerivMoment Q h m s x := by
    rw [rightDerivMoment_neg_arg hcvx, neg_neg]
  rw [hev]
  refine hmain.trans_eq ?_
  rw [hrd1, hrd2, hmom1, hmom2, max_comm, min_comm]

/-- **Largest-minimizer Corollary 5 (`\label{gamma}` dual)** (`Section 6`, lines 928–929):
polynomial `r`-complete convergence rate `o(n^{-γ})` under uniform `s`-th left-derivative
moments (`s > 2`, `γ < 1 / 2`, `0 < r < (1 / 2 - max γ 0) * s`). -/
theorem convergesRCompletely_largestConvexMEstimator_of_uniformLeftMoment
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {c δ : ℝ} (hlb : HasLinearLeftDerivLowerBound (criterionFun Q h t₀) m c δ)
    {s x₀ : ℝ} (hs : 2 < s) (hunif : HasUniformLeftDerivMoment Q h m s x₀)
    {γ r : ℝ} (hγ : γ < 1 / 2) (hr₀ : 0 < r) (hr : r < (1 / 2 - max γ 0) * s)
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) *
      P.real {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) * |largestConvexMEstimator h t₀ X k ω - m|} := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have hm_neg : -m ∈ argminSet (criterionFun Q h_neg (-t₀)) := by
    rw [argminSet_criterionFun_neg_arg_poly]; exact Set.neg_mem_neg.mpr hm
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  obtain ⟨hc_pos, hδ_pos, hlb_bound⟩ := (hasLinearLeftDerivLowerBound_def _ _ _ _).mp hlb
  have hlb_neg : HasLinearRightDerivLowerBound (criterionFun Q h_neg (-t₀)) (-m) c δ := by
    refine (hasLinearRightDerivLowerBound_def _ _ _ _).mpr ⟨hc_pos, hδ_pos, fun x hx ↦ ?_⟩
    have hcrit_eq : criterionFun Q h_neg (-t₀) = fun t ↦ criterionFun Q h t₀ (-t) := by
      ext t; simp [criterionFun_def, h_neg]
    have hrd : rightDeriv (criterionFun Q h_neg (-t₀)) (-m + x) =
        -leftDeriv (criterionFun Q h t₀) (m + (-x)) := by
      rw [hcrit_eq, rightDeriv_neg_fun hM_cvx]; ring_nf
    rw [hrd, abs_neg, show |x| = |-x| from (abs_neg x).symm]
    exact hlb_bound (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hmain := convergesRCompletely_of_uniformMoment
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg_poly (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg_poly hcvx hint) hm_neg hX hindep hlaw
    (hemp_neg_arg_poly hemp) hlb_neg hs (hasUniformRightDerivMoment_neg_arg hcvx hunif)
    hγ hr₀ hr hε
  refine hmain.congr fun n ↦ ?_
  have hev : {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) *
      |smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)|} =
      {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) * |largestConvexMEstimator h t₀ X k ω - m|} := by
    ext ω; simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [largest_sub_eq_neg_smallest_neg_poly, abs_neg]
  rw [hev]

/-- **Largest-minimizer Corollary 6** (`Section 6`, lines 883 & 928–929): if `m` is the unique
minimizer of `M` and `HasLocalLeftDerivMoment Q h m s x₀` holds with `s > 2`, then
`largestConvexMEstimator` converges `P`-`r`-quickly to `m` for every `r ∈ (0, s / 2)`. -/
theorem convergesRQuickly_largestConvexMEstimator_of_localLeftMoment
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 < s) (hmom : HasLocalLeftDerivMoment Q h m s x₀)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 (s / 2)) :
    ConvergesRQuickly P r (largestConvexMEstimator h t₀ X) m := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg_poly, huniq, Set.neg_singleton]
  have hmain := convergesRQuickly_of_localMoment
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg_poly (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg_poly hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg_poly hemp) hs (hasLocalRightDerivMoment_neg_arg hcvx hmom) hr
  rw [convergesRQuickly_def]
  intro ε hε
  have hL : ∀ ω, lastExitTime (largestConvexMEstimator h t₀ X) m ε ω =
      lastExitTime (smallestConvexMEstimator h_neg (-t₀) X) (-m) ε ω := fun ω ↦
    lastExitTime_congr_abs_sub_poly (fun k ω ↦ by
      rw [largest_sub_eq_neg_smallest_neg_poly, abs_neg]) ω
  simp_rw [hL]
  exact (convergesRQuickly_def _ _ _ _).mp hmain ε hε

/-- **Largest-minimizer Corollary 7 (`(66)`–`(68)` dual)** (`Section 6`, lines 897–904 & 928–929):
asymptotic polynomial supremal tail bounds under `√n D^- M(m + x / a_n) → δ(x)` in `[-∞, ∞]`
(`EReal`), with the repaired exponent `-s`. -/
theorem limsup_poly_tail_bounds_of_scaled_leftDeriv
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 ≤ s) (hunif : HasUniformLeftDerivMoment Q h m s x₀)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x))) :
    ∃ K_s : ℝ, 0 < K_s ∧
      (∀ x > 0, (0 : EReal) < δ x →
        limsup (fun n : ℕ ↦
          P.real {ω | ∃ k ≥ n, x < a_seq n * (largestConvexMEstimator h t₀ X k ω - m)}) atTop ≤
          if δ x = ⊤ then 0 else K_s * (δ x).toReal ^ (-s)) ∧
      (∀ x < 0, (0 : EReal) < -δ x →
        limsup (fun n : ℕ ↦
          P.real {ω | ∃ k ≥ n, a_seq n * (largestConvexMEstimator h t₀ X k ω - m) < x}) atTop ≤
          if δ x = ⊥ then 0 else K_s * (-δ x).toReal ^ (-s)) ∧
      (∀ x > 0, (0 : EReal) < δ x → (0 : EReal) < -δ (-x) →
        limsup (fun n : ℕ ↦
          P.real {ω | ∃ k ≥ n, x < a_seq n * |largestConvexMEstimator h t₀ X k ω - m|}) atTop ≤
          if min (δ x) (-δ (-x)) = ⊤ then 0
          else 2 * K_s * (min (δ x) (-δ (-x))).toReal ^ (-s)) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg_poly, huniq, Set.neg_singleton]
  obtain ⟨K_s, hK_pos, h1, h2, h3⟩ := limsup_poly_tail_bounds_of_scaled_rightDeriv
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg_poly (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg_poly hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg_poly hemp) hs (hasUniformRightDerivMoment_neg_arg hcvx hunif)
    ha_pos ha_top (scaled_rightDeriv_neg_tendsto_poly hmeas hcvx hint hδ)
  refine ⟨K_s, hK_pos, fun x hx hxδ ↦ ?_, fun x hx hxδ ↦ ?_, fun x hx hxδ₁ hxδ₂ ↦ ?_⟩
  · have hpos : (0 : EReal) < - -δ (-(-x)) := by simpa using hxδ
    have hlow := h2 (-x) (neg_lt_zero.mpr hx) hpos
    have hev : (fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, x < a_seq n * (largestConvexMEstimator h t₀ X k ω - m)}) =
        fun n : ℕ ↦ P.real {ω | ∃ k ≥ n,
          a_seq n * (smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)) < -x} :=
      funext fun n ↦ congrArg P.real (by
        ext ω; simp only [mem_ofPred_eq]
        refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
        rw [largest_sub_eq_neg_smallest_neg_poly, mul_neg]; constructor <;> intro h <;> linarith)
    rw [hev]
    refine hlow.trans_eq ?_
    simp only [neg_neg]
    by_cases htop : δ x = ⊤
    · simp [htop]
    · have hne : -δ x ≠ ⊥ := fun h ↦ htop (by simpa using h)
      simp [htop, hne]
  · have hpos : (0 : EReal) < -δ (-(-x)) := by simpa using hxδ
    have hup := h1 (-x) (neg_pos.mpr hx) hpos
    have hev : (fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, a_seq n * (largestConvexMEstimator h t₀ X k ω - m) < x}) =
        fun n : ℕ ↦ P.real {ω | ∃ k ≥ n,
          -x < a_seq n * (smallestConvexMEstimator h_neg (-t₀) X k ω - (-m))} :=
      funext fun n ↦ congrArg P.real (by
        ext ω; simp only [mem_ofPred_eq]
        refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
        rw [largest_sub_eq_neg_smallest_neg_poly, mul_neg]; constructor <;> intro h <;> linarith)
    rw [hev]
    refine hup.trans_eq ?_
    simp only [neg_neg]
    by_cases hbot : δ x = ⊥
    · simp [hbot]
    · have hne : -δ x ≠ ⊤ := fun h ↦ hbot (by simpa using h)
      simp [hbot, hne]
  · have hpos2 : (0 : EReal) < - -δ (-(-x)) := by simpa using hxδ₁
    have htwo := h3 x hx hxδ₂ hpos2
    have hev : (fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, x < a_seq n * |largestConvexMEstimator h t₀ X k ω - m|}) =
        fun n : ℕ ↦ P.real {ω | ∃ k ≥ n,
          x < a_seq n * |smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)|} :=
      funext fun n ↦ congrArg P.real (by
        ext ω; simp only [mem_ofPred_eq]
        refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
        rw [largest_sub_eq_neg_smallest_neg_poly, abs_neg])
    have hmin_eq : min (-δ (-x)) (- -δ (-(-x))) = min (δ x) (-δ (-x)) := by
      simp only [neg_neg, min_comm]
    rw [hev]
    refine htwo.trans_eq ?_
    rw [hmin_eq]

/-- **Largest-minimizer polynomial Remark `\label{conj}`** (`Section 6`, lines 909 & 928–929):
under the hypotheses of `limsup_poly_tail_bounds_of_scaled_leftDeriv`, if `δ(x) → +∞` as
`x → +∞` and `δ(x) → -∞` as `x → -∞` in `EReal`, then
`lim_{x → ∞} limsup_{n → ∞} P(a_n sup_{k ≥ n} |m̌_k - m| > x) = 0`. -/
theorem tight_poly_sup_abs_largest_of_tendsto_atTop
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 ≤ s) (hunif : HasUniformLeftDerivMoment Q h m s x₀)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |largestConvexMEstimator h t₀ X k ω - m|}) atTop)
      atTop (𝓝 0) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg_poly, huniq, Set.neg_singleton]
  obtain ⟨hδ_neg_top, hδ_neg_bot⟩ := tendsto_neg_neg_top_bot_poly hδ_top hδ_bot
  have hmain := tight_poly_sup_abs_of_tendsto_atTop
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg_poly (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg_poly hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg_poly hemp) hs (hasUniformRightDerivMoment_neg_arg hcvx hunif)
    ha_pos ha_top (scaled_rightDeriv_neg_tendsto_poly hmeas hcvx hint hδ) hδ_neg_top hδ_neg_bot
  refine hmain.congr fun x ↦ ?_
  congr 1; ext n; congr 1; ext ω; simp only [mem_ofPred_eq]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [largest_sub_eq_neg_smallest_neg_poly, abs_neg]

/-- **Largest-minimizer polynomial Remark `\label{conj}` (two-sided tightness)** (`Section 6`,
lines 909 & 928–929): under the same assumptions as `tight_poly_sup_abs_largest_of_tendsto_atTop`,
both `a_n sup_{k ≥ n} (m̌_k - m)` and `a_n inf_{k ≥ n} (m̌_k - m)` are two-sided tight (vanishing
upper and lower tail `limsup`s as `x → ∞`). -/
theorem tight_poly_sup_and_inf_largest_of_tendsto_atTop
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 ≤ s) (hunif : HasUniformLeftDerivMoment Q h m s x₀)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * leftDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | (∃ k ≥ n, x < a_seq n * (largestConvexMEstimator h t₀ X k ω - m)) ∨
        (∀ k ≥ n, a_seq n * (largestConvexMEstimator h t₀ X k ω - m) < -x)}) atTop)
      atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | (∃ k ≥ n, a_seq n * (largestConvexMEstimator h t₀ X k ω - m) < -x) ∨
        (∀ k ≥ n, x < a_seq n * (largestConvexMEstimator h t₀ X k ω - m))}) atTop)
      atTop (𝓝 0) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg_poly, huniq, Set.neg_singleton]
  obtain ⟨hδ_neg_top, hδ_neg_bot⟩ := tendsto_neg_neg_top_bot_poly hδ_top hδ_bot
  obtain ⟨hup, hlow⟩ := tight_poly_sup_and_inf_of_tendsto_atTop
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg_poly (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg_poly hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg_poly hemp) hs (hasUniformRightDerivMoment_neg_arg hcvx hunif)
    ha_pos ha_top (scaled_rightDeriv_neg_tendsto_poly hmeas hcvx hint hδ) hδ_neg_top hδ_neg_bot
  refine ⟨hlow.congr fun x ↦ ?_, hup.congr fun x ↦ ?_⟩ <;>
    · congr 1; ext n; congr 1; ext ω; simp only [mem_ofPred_eq]
      refine or_congr (exists_congr fun k ↦ and_congr_right fun _ ↦ ?_)
        (forall₂_congr fun k _ ↦ ?_) <;>
        · rw [largest_sub_eq_neg_smallest_neg_poly, mul_neg]; constructor <;> intro h <;> linarith

/-- **Largest-minimizer Proposition 1 (`\label{Thm2}` dual)** (`Section 6`, lines 914–929): if `m`
is the unique minimizer of `M` and `HasLocalLeftDerivMoment Q h m s x₀` holds for some `s > 1`,
then `n^{s - 1} P(sup_{k ≥ n} |m̌_k - m| > x) → 0` as `n → ∞` for every `x > 0`. -/
theorem tendsto_rpow_mul_sup_abs_largestConvexMEstimator_sub_zero
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddAbove (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 1 < s) (hmom : HasLocalLeftDerivMoment Q h m s x₀)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) *
      P.real {ω | ∃ k ≥ n, x < |largestConvexMEstimator h t₀ X k ω - m|}) atTop (𝓝 0) := by
  let h_neg : S → ℝ → ℝ := fun y t ↦ h y (-t)
  have huniq_neg : argminSet (criterionFun Q h_neg (-t₀)) = {-m} := by
    rw [argminSet_criterionFun_neg_arg_poly, huniq, Set.neg_singleton]
  have hmain := tendsto_rpow_mul_sup_abs_smallestConvexMEstimator_sub_zero
    (fun t ↦ hmeas (-t)) (fun y ↦ convexOn_neg_arg_poly (hcvx y))
    (hasIntegrableOneSidedDerivs_neg_arg_poly hcvx hint) huniq_neg hX hindep hlaw
    (hemp_neg_arg_poly hemp) hs (hasLocalRightDerivMoment_neg_arg hcvx hmom) hx
  refine hmain.congr fun n ↦ ?_
  have hev : {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h_neg (-t₀) X k ω - (-m)|} =
      {ω | ∃ k ≥ n, x < |largestConvexMEstimator h t₀ X k ω - m|} := by
    ext ω; simp only [mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [largest_sub_eq_neg_smallest_neg_poly, abs_neg]
  rw [hev]

end PolynomialDuals

end Papers.arxiv_2311_17623
