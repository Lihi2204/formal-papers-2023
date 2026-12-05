module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules
public import Papers.arxiv_2312_16143.Discretization
public import Papers.arxiv_2312_16143.WithoutReplacement

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# With-Replacement SGD Expectation and GD Equivalence

This module formalizes the comparison between independent mini-batch SGD with replacement and
full-batch gradient descent from Pierfrancesco Beneventano, *"On the Trajectories of SGD Without
Replacement"* (`arXiv:2312.16143v1`, Sections `section:dependency` and `section:with_repl`):

- linearity and `snoc`-factorization of `withRepExpectation`,
- `withRepExpectation_empAvg_batch`: single mini-batch unbiasedness,
- `withRepExpectation_sgdLinApprox_eq` and `withRepExpectation_sgdSubGdLinApprox_eq_zero`:
  exact vanishing of expected first-order linearized trajectory deviations,
- `withRepExpectation_sgdEpoch_eq_gdEpoch_of_quadratic`: exact trajectory expectation equality
  with full-batch GD for quadratic losses for all step counts `k` and batch sizes `b ≥ 1`,
- `withRepExpectation_sgdEpoch_sub_gdEpoch_approx`: general `C^3` `O(|η|³ k³ M₃ G²)` bound.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator)

/-! ### With-replacement SGD expectation and GD equivalence -/

section WithReplacement

variable {Z : Type*}

/-- With-replacement expectation of a constant equals that constant when `b ≤ D.card`. -/
theorem withRepExpectation_const {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : Finset Z} {k b : ℕ} (hb : b ≤ D.card) (c : V) :
    withRepExpectation D k b (fun _ => c) = c :=
  empAvg_const _ (withReplacementSchedules_nonempty hb) c

/-- Additivity of with-replacement expectation. -/
theorem withRepExpectation_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (F G : (Fin k → Finset Z) → V) :
    withRepExpectation D k b (fun B => F B + G B) =
      withRepExpectation D k b F + withRepExpectation D k b G :=
  empAvg_add _ F G

/-- With-replacement expectation distributes over subtraction. -/
theorem withRepExpectation_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (F G : (Fin k → Finset Z) → V) :
    withRepExpectation D k b (fun B => F B - G B) =
      withRepExpectation D k b F - withRepExpectation D k b G :=
  empAvg_sub _ F G

/-- Scalar homogeneity of with-replacement expectation. -/
theorem withRepExpectation_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (a : ℝ) (F : (Fin k → Finset Z) → V) :
    withRepExpectation D k b (fun B => a • F B) = a • withRepExpectation D k b F :=
  empAvg_smul _ a F

/-- Linear maps commute with with-replacement expectation. -/
theorem withRepExpectation_linear_apply {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] W) (D : Finset Z) (k b : ℕ) (F : (Fin k → Finset Z) → V) :
    T (withRepExpectation D k b F) = withRepExpectation D k b (fun B => T (F B)) :=
  empAvg_linear_apply T _ F

/-- Permuting batch indices leaves the with-replacement expectation invariant. -/
theorem withRepExpectation_perm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (π : Equiv.Perm (Fin k)) (F : (Fin k → Finset Z) → V) :
    withRepExpectation D k b (fun B => F (B ∘ π)) = withRepExpectation D k b F := by
  classical
  simp only [withRepExpectation_def, empAvg_def]
  congr 1
  refine Finset.sum_bij (fun B _ => B ∘ π) ?_ ?_ ?_ fun _ _ => rfl
  · intro B hB
    rw [mem_withReplacementSchedules] at hB ⊢
    exact fun i => hB (π i)
  · intro B₁ _ B₂ _ h
    ext i z
    have h' := congr_fun h (π.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h'
    rw [h']
  · intro B hB
    refine ⟨B ∘ π.symm, ?_, ?_⟩
    · rw [mem_withReplacementSchedules] at hB ⊢
      exact fun i => hB (π.symm i)
    · ext i z
      simp

/-- Snoc-factorization of with-replacement expectation over independent prefix batches
`B : Fin k → Finset Z` and final batch `Bn ∈ D.powersetCard b`. -/
theorem withRepExpectation_snoc {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (F : (Fin k → Finset Z) → Finset Z → V) :
    withRepExpectation D (k + 1) b (fun B => F (Fin.init B) (B (Fin.last k))) =
      withRepExpectation D k b (fun B => empAvg (D.powersetCard b) (fun Bn => F B Bn)) := by
  classical
  let S := withReplacementSchedules D k b
  let T := D.powersetCard b
  have hbij : ∑ B' ∈ withReplacementSchedules D (k + 1) b, F (Fin.init B') (B' (Fin.last k)) =
      ∑ B ∈ S, ∑ Bn ∈ T, F B Bn := by
    rw [← Finset.sum_product S T (fun p => F p.1 p.2)]
    refine Finset.sum_bij (fun B' _ => (Fin.init B', B' (Fin.last k)))
      (fun B' hB' => by
        rw [mem_withReplacementSchedules] at hB'
        exact Finset.mem_product.mpr ⟨mem_withReplacementSchedules.mpr fun i => hB' i.castSucc,
          Finset.mem_powersetCard.mpr (hB' (Fin.last k))⟩)
      (fun B₁ _ B₂ _ h => funext fun i => by
        cases i using Fin.lastCases with
        | last => exact congrArg Prod.snd h
        | cast j => exact congrFun (congrArg Prod.fst h) j)
      (fun ⟨B, Bn⟩ hp => by
        rw [Finset.mem_product, mem_withReplacementSchedules, Finset.mem_powersetCard] at hp
        refine ⟨Fin.snoc B Bn, mem_withReplacementSchedules.mpr fun i => ?_, ?_⟩
        · cases i using Fin.lastCases with
          | last => simpa using hp.2
          | cast j => simpa using hp.1 j
        · exact Prod.ext (by simp) (by simp))
      (fun _ _ => rfl)
  have hcard : (withReplacementSchedules D (k + 1) b).card = S.card * T.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun B' _ => (Fin.init B', B' (Fin.last k)))
      (fun B' hB' => by
        rw [mem_withReplacementSchedules] at hB'
        exact Finset.mem_product.mpr ⟨mem_withReplacementSchedules.mpr fun i => hB' i.castSucc,
          Finset.mem_powersetCard.mpr (hB' (Fin.last k))⟩)
      (fun B₁ _ B₂ _ h => funext fun i => by
        cases i using Fin.lastCases with
        | last => exact congrArg Prod.snd h
        | cast j => exact congrFun (congrArg Prod.fst h) j)
      (fun ⟨B, Bn⟩ hp => by
        rw [Finset.mem_product, mem_withReplacementSchedules, Finset.mem_powersetCard] at hp
        refine ⟨Fin.snoc B Bn, mem_withReplacementSchedules.mpr fun i => ?_, ?_⟩
        · cases i using Fin.lastCases with
          | last => simpa using hp.2
          | cast j => simpa using hp.1 j
        · exact Prod.ext (by simp) (by simp))
  rw [withRepExpectation_def, empAvg_def, hbij, hcard, Nat.cast_mul, mul_inv,
    withRepExpectation_def, empAvg_def, Finset.smul_sum]
  dsimp only [S, T]
  simp only [empAvg_def, smul_smul, ← Finset.smul_sum]

private theorem empAvg_powersetCard_empAvg {V : Type*}
    [AddCommGroup V] [Module ℝ V] {D : Finset Z} {b : ℕ}
    (hb : 1 ≤ b) (hbD : b ≤ D.card) (f : Z → V) :
    empAvg (D.powersetCard b) (fun B => empAvg B f) = empAvg D f := by
  classical
  have h := wrExpectation_empAvg_batch (D := D) (k := 1) (b := b) hb (by simpa using hbD) 0 f
  have hbij : ∑ B ∈ withoutReplacementSchedules D 1 b, empAvg (B 0) f =
      ∑ B ∈ D.powersetCard b, empAvg B f :=
    Finset.sum_bij (fun B _ => B 0)
      (fun B hB => Finset.mem_powersetCard.mpr ((mem_withoutReplacementSchedules.mp hB).1 0))
      (fun B₁ _ B₂ _ h => funext fun i => (Fin.eq_zero i).symm ▸ h)
      (fun B hB => by
        rw [Finset.mem_powersetCard] at hB
        exact ⟨fun _ => B, mem_withoutReplacementSchedules.mpr
          ⟨fun _ => hB, fun i j hij => absurd (Subsingleton.elim i j) hij⟩, rfl⟩)
      (fun _ _ => rfl)
  have hcard : (withoutReplacementSchedules D 1 b).card = (D.powersetCard b).card :=
    Finset.card_bij (fun B _ => B 0)
      (fun B hB => Finset.mem_powersetCard.mpr ((mem_withoutReplacementSchedules.mp hB).1 0))
      (fun B₁ _ B₂ _ h => funext fun i => (Fin.eq_zero i).symm ▸ h)
      (fun B hB => by
        rw [Finset.mem_powersetCard] at hB
        exact ⟨fun _ => B, mem_withoutReplacementSchedules.mpr
          ⟨fun _ => hB, fun i j hij => absurd (Subsingleton.elim i j) hij⟩, rfl⟩)
  rwa [wrExpectation_def, empAvg_def, hbij, hcard, ← empAvg_def] at h

/-- Expectation of a single mini-batch empirical average under with-replacement sampling equals the
full-dataset empirical average. -/
theorem withRepExpectation_empAvg_batch {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : Finset Z} {k b : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D.card) (i : Fin k) (f : Z → V) :
    withRepExpectation D k b (fun B => empAvg (B i) f) = empAvg D f := by
  have hk0 : 0 < k := Fin.pos i
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  let π := Equiv.swap i (Fin.last k')
  rw [← withRepExpectation_perm D (k' + 1) b π]
  have heq : (fun B : Fin (k' + 1) → Finset Z => empAvg ((B ∘ π) i) f) =
      fun B => empAvg (B (Fin.last k')) f := funext fun B => by simp [π]
  rw [heq, withRepExpectation_snoc D k' b (fun _ Bn => empAvg Bn f),
    empAvg_powersetCard_empAvg hb hbD f, withRepExpectation_const hbD]

private theorem withRepExpectation_sgdLinApprox_snoc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : Z → E → ℝ) (η : ℝ) {D : Finset Z} {k b : ℕ}
    (hb : 1 ≤ b) (hbD : b ≤ D.card) (θ : E)
    (hD : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ) :
    withRepExpectation D (k + 1) b (fun B => sgdLinApprox L η B θ) =
      (1 - η • hessianOperator (batchLoss L D) θ)
          (withRepExpectation D k b (fun B => sgdLinApprox L η B θ)) -
        η • gradient (batchLoss L D) θ := by
  have hrew : (fun B : Fin (k + 1) → Finset Z => sgdLinApprox L η B θ) =
      fun B => sgdLinApprox L η (Fin.snoc (Fin.init B) (B (Fin.last k))) θ :=
    funext fun B => by rw [Fin.snoc_init_self]
  rw [hrew]
  simp_rw [sgdLinApprox_snoc]
  rw [withRepExpectation_snoc D k b (fun B Bn =>
    (1 - η • hessianOperator (batchLoss L Bn) θ) (sgdLinApprox L η B θ) -
      η • gradient (batchLoss L Bn) θ)]
  have hinner : ∀ B ∈ withReplacementSchedules D k b,
      empAvg (D.powersetCard b) (fun Bn =>
        (1 - η • hessianOperator (batchLoss L Bn) θ) (sgdLinApprox L η B θ) -
          η • gradient (batchLoss L Bn) θ) =
      (1 - η • hessianOperator (batchLoss L D) θ) (sgdLinApprox L η B θ) -
        η • gradient (batchLoss L D) θ := fun B _ => by
    let T_eval : (E →L[ℝ] E) →ₗ[ℝ] E :=
      { toFun := fun A => A (sgdLinApprox L η B θ)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hgrad_avg : empAvg (D.powersetCard b) (fun Bn => gradient (batchLoss L Bn) θ) =
        gradient (batchLoss L D) θ := by
      have hcongr : empAvg (D.powersetCard b) (fun Bn => gradient (batchLoss L Bn) θ) =
          empAvg (D.powersetCard b) (fun Bn => empAvg Bn (fun z => gradient (L z) θ)) := by
        rw [empAvg_def, empAvg_def]
        refine congrArg (_ • ·) (Finset.sum_congr rfl fun Bn hBn => ?_)
        exact gradient_batchLoss L Bn θ fun z hz =>
          (hD z ((Finset.mem_powersetCard.mp hBn).1 hz)).differentiableAt (by norm_num)
      rw [hcongr, empAvg_powersetCard_empAvg hb hbD,
        gradient_batchLoss L D θ fun z hz => (hD z hz).differentiableAt (by norm_num)]
    have hhess_avg : empAvg (D.powersetCard b) (fun Bn => hessianOperator (batchLoss L Bn) θ) =
        hessianOperator (batchLoss L D) θ := by
      have hcongr : empAvg (D.powersetCard b) (fun Bn => hessianOperator (batchLoss L Bn) θ) =
          empAvg (D.powersetCard b) (fun Bn => empAvg Bn (fun z => hessianOperator (L z) θ)) := by
        rw [empAvg_def, empAvg_def]
        refine congrArg (_ • ·) (Finset.sum_congr rfl fun Bn hBn => ?_)
        exact hessian_batchLoss L Bn θ fun z hz => hD z ((Finset.mem_powersetCard.mp hBn).1 hz)
      rw [hcongr, empAvg_powersetCard_empAvg hb hbD, hessian_batchLoss L D θ hD]
    have hpow_ne : (D.powersetCard b).Nonempty := by
      obtain ⟨Bn, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hbD
      exact ⟨Bn, Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩⟩
    have hTev : (empAvg (D.powersetCard b) fun Bn =>
          (hessianOperator (batchLoss L Bn) θ) (sgdLinApprox L η B θ)) =
        T_eval (empAvg (D.powersetCard b) fun Bn => hessianOperator (batchLoss L Bn) θ) :=
      (empAvg_linear_apply T_eval (D.powersetCard b)
        (fun Bn => hessianOperator (batchLoss L Bn) θ)).symm
    simp only [sub_apply, one_apply_eq_self, smul_apply]
    rw [empAvg_sub, empAvg_sub, empAvg_const _ hpow_ne, empAvg_smul, empAvg_smul,
      hTev, hhess_avg, hgrad_avg]
    rfl
  have hlin : (withRepExpectation D k b fun x =>
        (1 - η • hessianOperator (batchLoss L D) θ) (sgdLinApprox L η x θ)) =
      (1 - η • hessianOperator (batchLoss L D) θ)
        (withRepExpectation D k b fun B => sgdLinApprox L η B θ) :=
    (withRepExpectation_linear_apply (1 - η • hessianOperator (batchLoss L D) θ).toLinearMap
      D k b (fun B => sgdLinApprox L η B θ)).symm
  rw [withRepExpectation_def, empAvg_def, Finset.sum_congr rfl hinner, ← empAvg_def,
    ← withRepExpectation_def, withRepExpectation_sub, withRepExpectation_const hbD, hlin]

/-- Under independent with-replacement sampling, the expected linearized deviation equals the
full-batch GD linearized trajectory:
`withRepExpectation D k b (fun B => sgdLinApprox L η B θ) = sgdLinApprox L η (fun _ => D) θ`. -/
theorem withRepExpectation_sgdLinApprox_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : Z → E → ℝ) (η : ℝ) {D : Finset Z} (k : ℕ) {b : ℕ}
    (hb : 1 ≤ b) (hbD : b ≤ D.card) (θ : E)
    (hD : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ) :
    withRepExpectation D k b (fun B => sgdLinApprox L η B θ) =
      sgdLinApprox L η (fun _ : Fin k => D) θ := by
  induction k with
  | zero =>
    simpa [sgdLinApprox_def] using withRepExpectation_const (k := 0) hbD (0 : E)
  | succ k ih =>
    rw [withRepExpectation_sgdLinApprox_snoc L η hb hbD θ hD, ih,
      show (fun _ : Fin (k + 1) => D) = Fin.snoc (fun _ : Fin k => D) D from by
        ext i; cases i using Fin.lastCases <;> simp,
      sgdLinApprox_snoc]

/-- The expected linearized deviation `sgdSubGdLinApprox` vanishes identically under
with-replacement sampling. -/
theorem withRepExpectation_sgdSubGdLinApprox_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : Z → E → ℝ) (η : ℝ) {D : Finset Z} (k : ℕ) {b : ℕ}
    (hb : 1 ≤ b) (hbD : b ≤ D.card) (θ : E)
    (hD : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ) :
    withRepExpectation D k b (fun B => sgdSubGdLinApprox L η D B θ) = 0 := by
  simp only [sgdSubGdLinApprox_def, withRepExpectation_sub,
    withRepExpectation_sgdLinApprox_eq L η k hb hbD θ hD, withRepExpectation_const hbD, sub_self]

/-- Exact GD-equivalence for quadratic losses: for every step count `k` and batch size `b ≥ 1`,
the with-replacement SGD expectation equals the `k`-step full-batch GD trajectory. -/
theorem withRepExpectation_sgdEpoch_eq_gdEpoch_of_quadratic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : Z → E → ℝ) (η : ℝ) {D : Finset Z} (k : ℕ) {b : ℕ}
    (hb : 1 ≤ b) (hbD : b ≤ D.card) (θ : E)
    (hD : ∀ z ∈ D, ContDiff ℝ 2 (L z) ∧ ∀ x, hessianOperator (L z) x = hessianOperator (L z) θ) :
    withRepExpectation D k b (fun B => sgdEpoch L η B θ) = gdEpoch L η D k θ := by
  have hlin : withRepExpectation D k b (fun B => sgdEpoch L η B θ - θ) =
      gdEpoch L η D k θ - θ := by
    have hcongr_B : ∀ B ∈ withReplacementSchedules D k b,
        sgdEpoch L η B θ - θ = sgdLinApprox L η B θ := fun B hB =>
      sgdEpoch_sub_theta_eq_of_quadratic L η B θ fun i z hz =>
        hD z ((mem_withReplacementSchedules.mp hB i).1 hz)
    rw [withRepExpectation_def, empAvg_def, Finset.sum_congr rfl hcongr_B, ← empAvg_def,
      ← withRepExpectation_def,
      withRepExpectation_sgdLinApprox_eq L η k hb hbD θ (fun z hz => (hD z hz).1.contDiffAt),
      gdEpoch_eq_sgdEpoch_const,
      sgdEpoch_sub_theta_eq_of_quadratic L η (fun _ : Fin k => D) θ fun _ z hz => hD z hz]
  rw [withRepExpectation_sub, withRepExpectation_const hbD] at hlin
  exact sub_left_inj.mp hlin

/-- General `C^3` bound between expected with-replacement SGD and full-batch GD trajectories:
`‖withRepExpectation D k b (sgdEpoch - gdEpoch)‖ ≤ 4 |η|³ k³ M₃ G² (max ρ 1)^(3k)`. -/
theorem withRepExpectation_sgdEpoch_sub_gdEpoch_approx {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) {b : ℕ}
    (hb : 1 ≤ b) (hbD : b ≤ D.card) (θ : E) {ρ M₃ G : ℝ}
    (hρ : 0 ≤ ρ) (hM₃ : 0 ≤ M₃) (hG : 0 ≤ G)
    (hL : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ContDiffAt ℝ 3 (L z) x)
    (hgrad : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ G)
    (hHessB : ∀ B ∈ D.powersetCard b, ‖1 - η • hessianOperator (batchLoss L B) θ‖ ≤ ρ)
    (hHessD : ‖1 - η • hessianOperator (batchLoss L D) θ‖ ≤ ρ)
    (hThird : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃)
    (hsmall : M₃ * (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) ^ 2 ≤ 2 * G) :
    ‖withRepExpectation D k b (fun B => sgdEpoch L η B θ - gdEpoch L η D k θ)‖ ≤
      4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) := by
  have hθ_mem : θ ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, ρ ^ j :=
      Finset.sum_nonneg fun _ _ => pow_nonneg hρ _
    exact Metric.mem_closedBall_self (by positivity)
  have hlin0 := withRepExpectation_sgdSubGdLinApprox_eq_zero L η k hb hbD θ
    fun z hz => (hL z hz θ hθ_mem).of_le (by norm_num)
  rw [← sub_zero (withRepExpectation D k b (fun B => sgdEpoch L η B θ - gdEpoch L η D k θ)),
    ← hlin0, ← withRepExpectation_sub]
  have hS := withReplacementSchedules_nonempty (k := k) hbD
  have hS_pos : (0 : ℝ) < (withReplacementSchedules D k b).card := Nat.cast_pos.mpr hS.card_pos
  have hbound : ∀ B ∈ withReplacementSchedules D k b,
      ‖(sgdEpoch L η B θ - gdEpoch L η D k θ) - sgdSubGdLinApprox L η D B θ‖ ≤
        4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) := fun B hB =>
    sgdEpoch_sub_gdEpoch_approx L η D B θ
      (fun i => (mem_withReplacementSchedules.mp hB i).1) hρ hM₃ hG hL hgrad
      (fun i => hHessB (B i) (Finset.mem_powersetCard.mpr (mem_withReplacementSchedules.mp hB i)))
      hHessD hThird hsmall
  rw [withRepExpectation_def, empAvg_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hS_pos.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hbound))
    (inv_nonneg.mpr hS_pos.le)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]

end WithReplacement

end Papers.arxiv_2312_16143
