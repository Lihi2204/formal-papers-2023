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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fixed-Batch Discretization Expansion

This module formalizes the deterministic fixed-batch discretization expansion from Pierfrancesco
Beneventano, *"On the Trajectories of SGD Without Replacement"* (`arXiv:2312.16143v1`,
Proposition `theo:SGD_effect_fixed_batches`):

- `hessProd`: ordered product of Hessian propagation operators
  `∏_{h=a}^{b-1} (1 - η • ∇²L(B h))`, with adjoint symmetry under batch-order reversal
  (`hessProd_inner_rev`), the telescope identity (`hessProd_sub_one_eq`), norm bounds
  (`hessProd_norm_le`), and Fréchet derivative bounds
  (`differentiableAt_and_norm_fderiv_hessProd_le`).
- `hessNegProd`: pure negative-Hessian ordered product `∏_{h=a}^{b-1} (-η • ∇²L(B h))`.
- `sgdQuadPart`, `sgdLinApprox`, `sgdSubGdLinApprox`: exact algebraic trajectory identity on
  quadratic losses (`sgdEpoch_sub_theta_eq_of_quadratic`, `sgdEpoch_sub_gdEpoch_eq_of_quadratic`)
  and quantitative `C^3` Taylor remainder theorems (`sgdEpoch_sub_theta_approx`,
  `sgdEpoch_sub_gdEpoch_approx`).

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator fderiv_gradient)

/-! ### Ordered Hessian propagation operators -/

section HessianProducts

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem clm_one_comp (T : E →L[ℝ] E) : (1 : E →L[ℝ] E).comp T = T := by ext; simp
omit [CompleteSpace E] in
private theorem clm_comp_one (T : E →L[ℝ] E) : T.comp (1 : E →L[ℝ] E) = T := by ext; simp

/-- Ordered composition `∏_{h = b - 1}^{a} (1 - η • ∇² L(B h, θ))` for `h ∈ [a, b)`.
Evaluates to `1` when `b ≤ a`. -/
def hessProd (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) (a : ℕ) :
    ℕ → (E →L[ℝ] E)
  | 0 => 1
  | b + 1 =>
    if a ≤ b then
      (if hb : b < k then 1 - η • hessianOperator (batchLoss L (B ⟨b, hb⟩)) θ else 1).comp
        (hessProd L η B θ a b)
    else 1

/-- Defining recurrence for `hessProd`. -/
theorem hessProd_def (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) (a b : ℕ) :
    hessProd L η B θ a b =
      if b = 0 then 1
      else if a ≤ b - 1 then
        (if hb : b - 1 < k then
            1 - η • hessianOperator (batchLoss L (B ⟨b - 1, hb⟩)) θ
          else 1).comp (hessProd L η B θ a (b - 1))
      else 1 := by cases b <;> rfl

/-- `hessProd` collapses to the identity operator whenever `b ≤ a`. -/
theorem hessProd_of_le (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    {a b : ℕ} (hab : b ≤ a) : hessProd L η B θ a b = 1 := by
  cases b with | zero => rfl | succ b => simp [hessProd, show ¬a ≤ b by omega]

/-- Empty Hessian product `hessProd L η B θ a a = 1`. -/
@[simp]
theorem hessProd_self (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) (a : ℕ) :
    hessProd L η B θ a a = 1 := hessProd_of_le L η B θ le_rfl

/-- Right-extension step of `hessProd` for `a ≤ b < k`. -/
theorem hessProd_succ (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    {a b : ℕ} (hab : a ≤ b) (hb : b < k) :
    hessProd L η B θ a (b + 1) =
      (1 - η • hessianOperator (batchLoss L (B ⟨b, hb⟩)) θ).comp (hessProd L η B θ a b) := by
  simp [hessProd, hab, hb]

/-- Splitting an ordered Hessian product at an intermediate index `a ≤ b ≤ c`. -/
theorem hessProd_comp (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (hessProd L η B θ b c).comp (hessProd L η B θ a b) = hessProd L η B θ a c := by
  induction c with
  | zero =>
    obtain rfl : b = 0 := by omega
    obtain rfl : a = 0 := by omega
    exact clm_one_comp 1
  | succ c ih =>
    by_cases hbc' : b ≤ c
    · simp only [hessProd, hbc', ↓reduceIte, hab.trans hbc']
      rw [ContinuousLinearMap.comp_assoc, ih hbc']
    · rw [← show c + 1 = b by omega, hessProd_self, clm_one_comp]

/-- Left-peeling step of `hessProd` for `a < b ≤ k`. -/
theorem hessProd_succ_left (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    {a b : ℕ} (hab : a < b) (hb : b ≤ k) :
    hessProd L η B θ a b =
      (hessProd L η B θ (a + 1) b).comp
        (1 - η • hessianOperator (batchLoss L (B ⟨a, lt_of_lt_of_le hab hb⟩)) θ) := by
  have h1 : hessProd L η B θ a (a + 1) =
      1 - η • hessianOperator (batchLoss L (B ⟨a, lt_of_lt_of_le hab hb⟩)) θ := by
    rw [hessProd_succ L η B θ le_rfl (lt_of_lt_of_le hab hb), hessProd_self, clm_comp_one]
  rw [← h1, hessProd_comp L η B θ (Nat.le_succ a) hab]

private theorem inner_one_sub_smul_hessian (L : Z → E → ℝ) (η : ℝ) (s : Finset Z) (θ : E)
    (hL : ∀ z ∈ s, ContDiffAt ℝ 2 (L z) θ) (w v : E) :
    ⟪w, (1 - η • hessianOperator (batchLoss L s) θ) v⟫ =
      ⟪(1 - η • hessianOperator (batchLoss L s) θ) w, v⟫ := by
  have hsym := hessian_isSymmetric (contDiffAt_batchLoss L s θ hL)
  simp only [sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left]
  rw [show ⟪w, hessianOperator (batchLoss L s) θ v⟫ =
      ⟪hessianOperator (batchLoss L s) θ w, v⟫ by
    simpa [ContinuousLinearMap.coe_coe] using (hsym w v).symm]

/-- Adjoint symmetry of `hessProd` under batch-order reversal `B ∘ Fin.rev` for `a ≤ b ≤ k`. -/
theorem hessProd_inner_rev (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    (hL : ∀ i : Fin k, ∀ z ∈ B i, ContDiffAt ℝ 2 (L z) θ)
    {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) (w v : E) :
    ⟪w, hessProd L η B θ a b v⟫ =
      ⟪hessProd L η (B ∘ Fin.rev) θ (k - b) (k - a) w, v⟫ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing a w v with
  | zero => simp [hessProd_self]
  | succ d ih =>
    have hadk : a + d < k := by omega
    have hrev : Fin.rev ⟨k - 1 - (a + d), by omega⟩ = ⟨a + d, hadk⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    have hleft := hessProd_succ_left L η (B ∘ Fin.rev) θ
      (a := k - (a + d + 1)) (b := k - a) (by omega) (by omega)
    rw [show k - (a + d + 1) + 1 = k - (a + d) by omega,
      show (⟨k - (a + d + 1), by omega⟩ : Fin k) = ⟨k - 1 - (a + d), by omega⟩ from
        Fin.ext (by dsimp; omega)] at hleft
    rw [← add_assoc, hessProd_succ L η B θ (a := a) (b := a + d) (by omega) hadk,
      ContinuousLinearMap.comp_apply,
      inner_one_sub_smul_hessian L η (B ⟨a + d, hadk⟩) θ (hL ⟨a + d, hadk⟩),
      ih (a := a) _ v (by omega) (by omega), hleft, ContinuousLinearMap.comp_apply]
    simp only [Function.comp_apply, hrev]

/-- Adjoint symmetry specialization for strict index pairs `i < j < k`. -/
theorem hessProd_inner_rev_of_lt (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    (hL : ∀ i : Fin k, ∀ z ∈ B i, ContDiffAt ℝ 2 (L z) θ)
    {i j : ℕ} (hij : i < j) (hjk : j < k) (w v : E) :
    ⟪w, hessProd L η B θ (i + 1) j v⟫ =
      ⟪hessProd L η (B ∘ Fin.rev) θ ((k - 1 - j) + 1) (k - 1 - i) w, v⟫ := by
  have h := hessProd_inner_rev L η B θ hL (a := i + 1) (b := j) (by omega) (by omega) w v
  rwa [show k - j = k - 1 - j + 1 by omega, show k - (i + 1) = k - 1 - i by omega] at h

/-- Telescope identity for `hessProd L η B θ a m - 1` on `a ≤ m ≤ k`. -/
theorem hessProd_sub_one_eq (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    {a m : ℕ} (ham : a ≤ m) (hmk : m ≤ k) :
    hessProd L η B θ a m - 1 =
      -η • ∑ j ∈ Finset.univ.filter (fun j : Fin k => a ≤ j.1 ∧ j.1 < m),
        (hessianOperator (batchLoss L (B j)) θ).comp (hessProd L η B θ a j.1) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ham
  induction d with
  | zero =>
    rw [add_zero, hessProd_self, sub_self, show Finset.univ.filter (fun j : Fin k =>
      a ≤ j.1 ∧ j.1 < a) = ∅ by ext j; simp, Finset.sum_empty, smul_zero]
  | succ d ih =>
    have hmad : a + d < k := by omega
    let j₀ : Fin k := ⟨a + d, hmad⟩
    have hfilt : Finset.univ.filter (fun j : Fin k => a ≤ j.1 ∧ j.1 < a + d + 1) =
        insert j₀ (Finset.univ.filter (fun j : Fin k => a ≤ j.1 ∧ j.1 < a + d)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j₀]; omega
    rw [← add_assoc, hessProd_succ L η B θ (by omega) hmad, ContinuousLinearMap.sub_comp,
      clm_one_comp, ContinuousLinearMap.smul_comp, hfilt, Finset.sum_insert (by simp [j₀] :
        j₀ ∉ Finset.univ.filter (fun j : Fin k => a ≤ j.1 ∧ j.1 < a + d)), smul_add,
      show hessProd L η B θ a (a + d) -
          η • (hessianOperator (batchLoss L (B j₀)) θ).comp (hessProd L η B θ a (a + d)) - 1 =
        (hessProd L η B θ a (a + d) - 1) +
          -η • (hessianOperator (batchLoss L (B j₀)) θ).comp (hessProd L η B θ a j₀.1) by
            rw [neg_smul]; abel, ih (by omega) (by omega)]
    abel

/-- Full-range telescope identity `hessProd L η B θ a k - 1` for `a ≤ k`. -/
theorem hessProd_sub_one_eq_top (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    {a : ℕ} (hak : a ≤ k) :
    hessProd L η B θ a k - 1 =
      -η • ∑ j ∈ Finset.univ.filter (fun j : Fin k => a ≤ j.1),
        (hessianOperator (batchLoss L (B j)) θ).comp (hessProd L η B θ a j.1) := by
  convert hessProd_sub_one_eq L η B θ hak le_rfl using 3; ext j; simp

/-- Operator-norm bound `‖hessProd L η B θ a b‖ ≤ ρ ^ (b - a)` for `a ≤ b ≤ k`. -/
theorem hessProd_norm_le (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hH : ∀ i : Fin k, ‖1 - η • hessianOperator (batchLoss L (B i)) θ‖ ≤ ρ)
    {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    ‖hessProd L η B θ a b‖ ≤ ρ ^ (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    rw [add_zero, hessProd_self, Nat.sub_self, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ d ih =>
    have had : a + d < k := by omega
    rw [← add_assoc, hessProd_succ L η B θ (by omega) had,
      show a + d + 1 - a = (a + d - a) + 1 by omega, pow_succ']
    exact ((1 - η • hessianOperator (batchLoss L (B ⟨a + d, had⟩)) θ).opNorm_comp_le _).trans
      (mul_le_mul (hH ⟨a + d, had⟩) (ih (by omega) (by omega)) (norm_nonneg _) hρ)

/-- The gradient of a `C^3` scalar function is `C^2` at `x`. -/
theorem contDiffAt_gradient_of_contDiffAt {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    ContDiffAt ℝ 2 (gradient f) x :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.contDiff.contDiffAt).comp x (hf.fderiv_right (m := 2) (by norm_num))

/-- The Hessian of a `C^3` scalar function is Fréchet differentiable at `x`. -/
theorem differentiableAt_hessian_of_contDiffAt {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) : DifferentiableAt ℝ (hessianOperator f) x := by
  rw [show hessianOperator f = fderiv ℝ (gradient f) from
    funext fun y => (fderiv_gradient f y).symm]
  exact ((contDiffAt_gradient_of_contDiffAt hf).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)

private theorem norm_fderiv_hessian_eq {f : E → ℝ} {x : E} :
    ‖fderiv ℝ (hessianOperator f) x‖ = ‖iteratedFDeriv ℝ 2 (gradient f) x‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (E := E) (hessianOperator f),
    show hessianOperator f = fderiv ℝ (gradient f) from
      funext fun y => (fderiv_gradient f y).symm,
    norm_iteratedFDeriv_fderiv]

private theorem contDiffAt_sum_gradient (L : Z → E → ℝ) (B : Finset Z) (x : E)
    (hL : ∀ z ∈ B, ContDiffAt ℝ 3 (L z) x) :
    ContDiffAt ℝ 2 (fun y => ∑ z ∈ B, gradient (L z) y) x := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (contDiffAt_gradient_of_contDiffAt (hL a (Finset.mem_insert_self a s))).add
        (ih fun z hz => hL z (Finset.mem_insert_of_mem hz))

/-- Uniform norm bound for empirical averages over finite sets. -/
theorem norm_empAvg_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Finset Z) (f : Z → F) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z ∈ B, ‖f z‖ ≤ M) :
    ‖empAvg B f‖ ≤ M := by
  rw [empAvg_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  by_cases hBe : B = ∅
  · subst hBe; simp [hM]
  · have hpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBe).card_pos
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hf))
      (inv_nonneg.mpr hpos.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Uniform gradient norm bound for mini-batch empirical losses. -/
theorem norm_gradient_batchLoss_le (L : Z → E → ℝ) (B : Finset Z) (θ : E) {G : ℝ}
    (hG : 0 ≤ G) (hB : ∀ z ∈ B, ‖gradient (L z) θ‖ ≤ G)
    (hL : ∀ z ∈ B, DifferentiableAt ℝ (L z) θ) : ‖gradient (batchLoss L B) θ‖ ≤ G := by
  rw [gradient_batchLoss L B θ hL]; exact norm_empAvg_le B _ hG hB

/-- Uniform third-derivative bound for mini-batch empirical losses. -/
theorem norm_iteratedFDeriv_two_gradient_batchLoss (L : Z → E → ℝ) (B : Finset Z) (x : E)
    (hL : ∀ z ∈ B, ContDiffAt ℝ 3 (L z) x) {M₃ : ℝ} (hM₃ : 0 ≤ M₃)
    (hB : ∀ z ∈ B, ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃) :
    ‖iteratedFDeriv ℝ 2 (gradient (batchLoss L B)) x‖ ≤ M₃ := by
  classical
  have hnhds : ∀ᶠ y in 𝓝 x, ∀ z ∈ B, DifferentiableAt ℝ (L z) y := by
    rw [Filter.eventually_all_finset]; exact fun z hz =>
      ((hL z hz).eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have heq : gradient (batchLoss L B) =ᶠ[𝓝 x]
      (B.card : ℝ)⁻¹ • fun y => ∑ z ∈ B, gradient (L z) y :=
    hnhds.mono fun y hy => by rw [gradient_batchLoss L B y hy, empAvg_def]; rfl
  rw [(heq.iteratedFDeriv ℝ 2).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (contDiffAt_sum_gradient L B x hL),
    iteratedFDeriv_fun_sum_apply fun z hz => contDiffAt_gradient_of_contDiffAt (hL z hz),
    ← empAvg_def (f := fun z => iteratedFDeriv ℝ 2 (gradient (L z)) x)]
  exact norm_empAvg_le B _ hM₃ hB

/-- Parameter differentiability of the ordered Hessian product `hessProd`. -/
theorem differentiableAt_hessProd (L : Z → E → ℝ) (η : ℝ) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) (hL : ∀ i : Fin k, ∀ z ∈ B i, ContDiffAt ℝ 3 (L z) θ)
    (a b : ℕ) : DifferentiableAt ℝ (fun x => hessProd L η B x a b) θ := by
  induction b with
  | zero => exact differentiableAt_const _
  | succ b ih =>
    by_cases hab : a ≤ b
    · by_cases hb : b < k
      · have hd : DifferentiableAt ℝ
            (fun x => 1 - η • hessianOperator (batchLoss L (B ⟨b, hb⟩)) x) θ :=
          (differentiableAt_const _).fun_sub ((differentiableAt_hessian_of_contDiffAt
            (contDiffAt_batchLoss L (B ⟨b, hb⟩) θ (hL ⟨b, hb⟩))).fun_const_smul η)
        rw [show (fun x => hessProd L η B x a (b + 1)) = fun x =>
          (1 - η • hessianOperator (batchLoss L (B ⟨b, hb⟩)) x).comp
            (hessProd L η B x a b) from by
            ext x v; rw [hessProd_succ L η B x hab hb]]
        exact hd.clm_comp ih
      · rwa [show (fun x => hessProd L η B x a (b + 1)) = fun x => hessProd L η B x a b from by
          ext x v; simp [hessProd, hab, hb]]
    · rw [show (fun x => hessProd L η B x a (b + 1)) = fun _ => (1 : E →L[ℝ] E) from by
        ext x v; rw [hessProd_of_le L η B x (by omega)]]
      exact differentiableAt_const _

/-- Differentiability and derivative norm bound for `x ↦ hessProd L η B x a b` at `θ`. -/
theorem differentiableAt_and_norm_fderiv_hessProd_le (L : Z → E → ℝ) (η : ℝ) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E)
    (hL : ∀ i : Fin k, ∀ z ∈ B i, ContDiffAt ℝ 3 (L z) θ)
    {ρ M₃ : ℝ} (hρ : 0 ≤ ρ) (hM₃ : 0 ≤ M₃)
    (hH : ∀ i : Fin k, ‖1 - η • hessianOperator (batchLoss L (B i)) θ‖ ≤ ρ)
    (h3 : ∀ i : Fin k, ‖iteratedFDeriv ℝ 2 (gradient (batchLoss L (B i))) θ‖ ≤ M₃)
    {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    DifferentiableAt ℝ (fun x => hessProd L η B x a b) θ ∧
      ‖fderiv ℝ (fun x => hessProd L η B x a b) θ‖ ≤
        ((b - a : ℕ) : ℝ) * |η| * M₃ * ρ ^ (b - a - 1) := by
  refine ⟨differentiableAt_hessProd L η B θ hL a b, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => rw [show (fun x => hessProd L η B x a (a + 0)) = fun _ => (1 : E →L[ℝ] E) from by
      ext x v; simp [hessProd_self]]; simp
  | succ d ih =>
    have had : a + d < k := by omega
    have ih_norm := ih (by omega) (by omega); rw [Nat.add_sub_cancel_left] at ih_norm
    let j₀ : Fin k := ⟨a + d, had⟩
    have hhess_diff : DifferentiableAt ℝ (hessianOperator (batchLoss L (B j₀))) θ :=
      differentiableAt_hessian_of_contDiffAt (contDiffAt_batchLoss L (B j₀) θ (hL j₀))
    have hfac_fd : fderiv ℝ (fun x => 1 - η • hessianOperator (batchLoss L (B j₀)) x) θ =
        -η • fderiv ℝ (hessianOperator (batchLoss L (B j₀))) θ := by
      rw [((hasFDerivAt_const (1 : E →L[ℝ] E) θ).fun_sub
        (hhess_diff.hasFDerivAt.fun_const_smul η)).fderiv, zero_sub, neg_smul]
    rw [show (fun x => hessProd L η B x a (a + (d + 1))) = fun x =>
        (1 - η • hessianOperator (batchLoss L (B j₀)) x).comp
          (hessProd L η B x a (a + d)) from by
          ext x v; rw [← add_assoc, hessProd_succ L η B x (by omega) had],
      fderiv_clm_comp ((differentiableAt_const _).fun_sub (hhess_diff.fun_const_smul η))
        (differentiableAt_hessProd L η B θ hL a (a + d)), hfac_fd]
    let cL := ContinuousLinearMap.compL ℝ E E E
    have hcL : ‖cL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B => by
        simpa [cL] using A.opNorm_comp_le B
    have hcLf : ‖cL.flip‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => by
        simpa [cL, mul_comm] using A.opNorm_comp_le B
    have hn1 : ‖(cL (1 - η • hessianOperator (batchLoss L (B j₀)) θ)).comp
        (fderiv ℝ (fun x => hessProd L η B x a (a + d)) θ)‖ ≤
        ρ * ((d : ℝ) * |η| * M₃ * ρ ^ (d - 1)) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (ContinuousLinearMap.le_opNorm _ _) ih_norm (norm_nonneg _)
          (by positivity)).trans <| (mul_le_mul (mul_le_mul hcL (hH j₀) (norm_nonneg _)
            zero_le_one) le_rfl (by positivity) (by positivity)).trans_eq (by ring)
    have hPnorm : ‖hessProd L η B θ a (a + d)‖ ≤ ρ ^ d := by
      simpa [Nat.add_sub_cancel_left] using
        hessProd_norm_le L η B θ hρ hH (a := a) (b := a + d) (by omega) (by omega)
    have hn2 : ‖(cL.flip (hessProd L η B θ a (a + d))).comp
        (-η • fderiv ℝ (hessianOperator (batchLoss L (B j₀))) θ)‖ ≤ |η| * M₃ * ρ ^ d :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, norm_fderiv_hessian_eq]
        exact (mul_le_mul (ContinuousLinearMap.le_opNorm _ _) le_rfl (by positivity)
          (by positivity)).trans <| (mul_le_mul (mul_le_mul hcLf hPnorm (norm_nonneg _)
            zero_le_one) (mul_le_mul_of_nonneg_left (h3 j₀) (abs_nonneg η))
            (by positivity) (by positivity)).trans_eq (by ring)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    refine ((norm_add_le _ _).trans (add_le_add hn1 hn2)).trans_eq ?_
    cases d with
    | zero => simp
    | succ d' =>
      rw [Nat.add_sub_cancel]
      have hpow : ρ * ρ ^ d' = ρ ^ (d' + 1) := (pow_succ' ρ d').symm
      rw [show ρ * (((d' + 1 : ℕ) : ℝ) * |η| * M₃ * ρ ^ d') + |η| * M₃ * ρ ^ (d' + 1) =
        ((d' + 1 + 1 : ℕ) : ℝ) * |η| * M₃ * ρ ^ (d' + 1) by
        calc ρ * (((d' + 1 : ℕ) : ℝ) * |η| * M₃ * ρ ^ d') + |η| * M₃ * ρ ^ (d' + 1)
            = ((d' + 1 : ℕ) : ℝ) * |η| * M₃ * (ρ * ρ ^ d') + |η| * M₃ * ρ ^ (d' + 1) := by ring
          _ = ((d' + 1 + 1 : ℕ) : ℝ) * |η| * M₃ * ρ ^ (d' + 1) := by
              rw [hpow]; push_cast; ring]

/-- Pure negative-Hessian ordered product `∏_{h = b - 1}^{a} (-η • ∇² L(B h, θ))`
for `h ∈ [a, b)`. Evaluates to `1` when `b ≤ a`. -/
def hessNegProd (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) (a : ℕ) :
    ℕ → (E →L[ℝ] E)
  | 0 => 1
  | b + 1 =>
    if a ≤ b then
      (if hb : b < k then -η • hessianOperator (batchLoss L (B ⟨b, hb⟩)) θ else 1).comp
        (hessNegProd L η B θ a b)
    else 1

/-- Defining recurrence for `hessNegProd`. -/
theorem hessNegProd_def (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    (a b : ℕ) :
    hessNegProd L η B θ a b =
      if b = 0 then 1
      else if a ≤ b - 1 then
        (if hb : b - 1 < k then
            -η • hessianOperator (batchLoss L (B ⟨b - 1, hb⟩)) θ
          else 1).comp (hessNegProd L η B θ a (b - 1))
      else 1 := by cases b <;> rfl

/-- `hessNegProd` equals `1` whenever `b ≤ a`. -/
theorem hessNegProd_of_le (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    {a b : ℕ} (hab : b ≤ a) : hessNegProd L η B θ a b = 1 := by
  cases b with | zero => rfl | succ b => simp [hessNegProd, show ¬a ≤ b by omega]

/-- Empty negative-Hessian product `hessNegProd L η B θ a a = 1`. -/
@[simp]
theorem hessNegProd_self (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) (a : ℕ) :
    hessNegProd L η B θ a a = 1 := hessNegProd_of_le L η B θ le_rfl

/-- Right-extension step of `hessNegProd` for `a ≤ b < k`. -/
theorem hessNegProd_succ (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    {a b : ℕ} (hab : a ≤ b) (hb : b < k) :
    hessNegProd L η B θ a (b + 1) =
      (-η • hessianOperator (batchLoss L (B ⟨b, hb⟩)) θ).comp (hessNegProd L η B θ a b) := by
  simp [hessNegProd, hab, hb]

end HessianProducts

/-! ### Fixed-batch discretization theorem (`theo:SGD_effect_fixed_batches`) -/

section FixedBatches

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Second-order and higher bilinear-chain part of `sgdLinApprox`:
`η² ∑_{i < j} ∇² L(B j, θ) (hessProd (i + 1) j (∇ L(B i, θ)))`. -/
def sgdQuadPart (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) : E :=
  η ^ 2 • ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
    hessianOperator (batchLoss L (B j)) θ
      (hessProd L η B θ (i.1 + 1) j.1 (gradient (batchLoss L (B i)) θ))

/-- Defining formula for `sgdQuadPart`. -/
theorem sgdQuadPart_def (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) :
    sgdQuadPart L η B θ =
      η ^ 2 • ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
        hessianOperator (batchLoss L (B j)) θ
          (hessProd L η B θ (i.1 + 1) j.1 (gradient (batchLoss L (B i)) θ)) := rfl

/-- First-order-in-gradient linearization of `k`-step mini-batch SGD relative to initialization `θ`
from `theo:SGD_effect_fixed_batches`. -/
def sgdLinApprox (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) : E :=
  -η • ∑ i : Fin k, gradient (batchLoss L (B i)) θ + sgdQuadPart L η B θ

/-- Defining formula for `sgdLinApprox`. -/
theorem sgdLinApprox_def (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) :
    sgdLinApprox L η B θ =
      -η • ∑ i : Fin k, gradient (batchLoss L (B i)) θ +
        η ^ 2 • ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
          hessianOperator (batchLoss L (B j)) θ
            (hessProd L η B θ (i.1 + 1) j.1 (gradient (batchLoss L (B i)) θ)) := rfl

/-- Split of `sgdLinApprox` into first-order gradient sum and `sgdQuadPart`. -/
theorem sgdLinApprox_eq_add_quadPart (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z)
    (θ : E) :
    sgdLinApprox L η B θ =
      -η • ∑ i : Fin k, gradient (batchLoss L (B i)) θ + sgdQuadPart L η B θ := rfl

/-- Linearized deviation between `k`-step mini-batch SGD (`B`) and `k`-step full-batch GD (`D`). -/
def sgdSubGdLinApprox (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) : E :=
  sgdLinApprox L η B θ - sgdLinApprox L η (fun _ : Fin k => D) θ

/-- Defining formula for `sgdSubGdLinApprox`. -/
theorem sgdSubGdLinApprox_def (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) :
    sgdSubGdLinApprox L η D B θ =
      sgdLinApprox L η B θ - sgdLinApprox L η (fun _ : Fin k => D) θ := rfl

private theorem hessProd_snoc (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z)
    (Bn : Finset Z) (θ : E) {a b : ℕ} (hb : b ≤ k) :
    hessProd L η (Fin.snoc B Bn) θ a b = hessProd L η B θ a b := by
  induction b with
  | zero => simp [hessProd]
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [hessProd_succ L η (Fin.snoc B Bn) θ hab (by omega),
        hessProd_succ L η B θ hab (by omega), ih (by omega)]
      have hidx : (⟨b, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨b, by omega⟩ := rfl
      rw [hidx, Fin.snoc_castSucc]
    · rw [hessProd_of_le L η (Fin.snoc B Bn) θ (by omega),
        hessProd_of_le L η B θ (by omega)]

/-- Equivalence between `sgdLinApprox` and forward-propagated per-step gradient updates. -/
theorem sgdLinApprox_eq_neg_sum_hessProd (L : Z → E → ℝ) (η : ℝ) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) :
    sgdLinApprox L η B θ =
      -∑ i : Fin k, hessProd L η B θ (i.1 + 1) k (η • gradient (batchLoss L (B i)) θ) := by
  classical
  let g : Fin k → E := fun i => gradient (batchLoss L (B i)) θ
  let H : Fin k → (E →L[ℝ] E) := fun j => hessianOperator (batchLoss L (B j)) θ
  have hswap : ∑ j : Fin k, ∑ i ∈ Finset.Iio j, H j (hessProd L η B θ (i.1 + 1) j.1 (g i)) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i.1 + 1 ≤ j.1),
        H j (hessProd L η B θ (i.1 + 1) j.1 (g i)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
      (fun ⟨j, i⟩ hp => by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_filter,
          true_and] at hp ⊢
        exact Fin.lt_def.mp hp)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl)
      (fun ⟨i, j⟩ hp => by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        exact ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr hp⟩, rfl⟩)
      (fun _ _ => rfl)
  have htele : ∀ i : Fin k,
      hessProd L η B θ (i.1 + 1) k (η • g i) =
        η • g i - η ^ 2 • ∑ j ∈ Finset.univ.filter (fun j : Fin k => i.1 + 1 ≤ j.1),
          H j (hessProd L η B θ (i.1 + 1) j.1 (g i)) := fun i => by
    have happ := DFunLike.congr_fun
      (hessProd_sub_one_eq_top L η B θ (a := i.1 + 1) i.isLt) (g i)
    simp only [sub_apply, one_apply_eq_self, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply] at happ
    have h1 := congrArg (η • ·) happ
    rw [smul_sub, ← map_smul, smul_smul, mul_neg, ← pow_two, neg_smul] at h1
    exact (eq_add_of_sub_eq' h1).trans (sub_eq_add_neg _ _).symm
  rw [sgdLinApprox_eq_add_quadPart, sgdQuadPart_def, hswap,
    Finset.sum_congr rfl fun i _ => htele i, Finset.sum_sub_distrib, neg_sub]
  dsimp only [g, H]
  rw [← Finset.smul_sum, ← Finset.smul_sum, neg_smul]; abel

/-- One-step snoc recurrence for `sgdLinApprox`. -/
theorem sgdLinApprox_snoc (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z)
    (Bn : Finset Z) (θ : E) :
    sgdLinApprox L η (Fin.snoc B Bn) θ =
      (1 - η • hessianOperator (batchLoss L Bn) θ) (sgdLinApprox L η B θ) -
        η • gradient (batchLoss L Bn) θ := by
  let B' : Fin (k + 1) → Finset Z := Fin.snoc B Bn
  change sgdLinApprox L η B' θ = _
  rw [sgdLinApprox_eq_neg_sum_hessProd, Fin.sum_univ_castSucc, Fin.val_last, hessProd_self,
    one_apply_eq_self, sgdLinApprox_eq_neg_sum_hessProd]
  have hlast : B' (Fin.last k) = Bn := by dsimp only [B']; simp
  have hterm : ∀ i : Fin k,
      hessProd L η B' θ (i.castSucc.1 + 1) (k + 1)
          (η • gradient (batchLoss L (B' i.castSucc)) θ) =
        (1 - η • hessianOperator (batchLoss L Bn) θ)
          (hessProd L η B θ (i.1 + 1) k (η • gradient (batchLoss L (B i)) θ)) := fun i => by
    rw [Fin.val_castSucc, show B' i.castSucc = B i by dsimp only [B']; simp,
      hessProd_succ L η B' θ (by omega) (Nat.lt_succ_self k),
      show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl, hlast,
      hessProd_snoc L η B Bn θ le_rfl, ContinuousLinearMap.comp_apply]
  rw [hlast, Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, neg_add, map_neg]; abel

/-- Exact affine gradient expansion for a `C^2` function with constant Hessian. -/
theorem gradient_eq_add_hessian_of_const {f : E → ℝ} {θ : E} (hf : ContDiff ℝ 2 f)
    (hconst : ∀ x, hessianOperator f x = hessianOperator f θ) (x : E) :
    gradient f x = gradient f θ + hessianOperator f θ (x - θ) := by
  let g : E → E := fun y => gradient f y - hessianOperator f θ (y - θ)
  have hdiff_grad : Differentiable ℝ (gradient f) := fun y =>
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.differentiableAt.comp y
      (((hf.contDiffAt (x := y)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num))
  have hg_diff : Differentiable ℝ g := hdiff_grad.sub fun y =>
    (hessianOperator f θ).differentiableAt.comp y
      (differentiableAt_id.sub (differentiableAt_const θ))
  have hg_fderiv : ∀ y, fderiv ℝ g y = 0 := fun y => by
    have h1 : HasFDerivAt (gradient f) (hessianOperator f y) y := by
      rw [← fderiv_gradient]; exact (hdiff_grad y).hasFDerivAt
    have h2 : HasFDerivAt (fun w => hessianOperator f θ (w - θ)) (hessianOperator f θ) y := by
      convert (hessianOperator f θ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const θ) using 1
      · ext w; simp
      · simp
    rw [(h1.fun_sub h2).fderiv, hconst y, sub_self]
  exact eq_add_of_sub_eq <| by simpa [g] using is_const_of_fderiv_eq_zero hg_diff hg_fderiv x θ

/-- Constancy of `hessianOperator (batchLoss L s)` when each sample Hessian is constant. -/
theorem hessian_batchLoss_const_of {L : Z → E → ℝ} {s : Finset Z} {θ : E}
    (hs : ∀ z ∈ s, ContDiff ℝ 2 (L z) ∧ ∀ x, hessianOperator (L z) x = hessianOperator (L z) θ)
    (x : E) :
    hessianOperator (batchLoss L s) x = hessianOperator (batchLoss L s) θ := by
  rw [hessian_batchLoss L s x (fun z hz => (hs z hz).1.contDiffAt),
    hessian_batchLoss L s θ (fun z hz => (hs z hz).1.contDiffAt)]
  simp only [empAvg_def]; congr 1
  exact Finset.sum_congr rfl fun z hz => (hs z hz).2 x

/-- Exact trajectory expansion for a single mini-batch SGD epoch on quadratic losses:
`sgdEpoch L η B θ - θ = sgdLinApprox L η B θ`. -/
theorem sgdEpoch_sub_theta_eq_of_quadratic (L : Z → E → ℝ) (η : ℝ) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E)
    (hB : ∀ i : Fin k, ∀ z ∈ B i,
      ContDiff ℝ 2 (L z) ∧ ∀ x, hessianOperator (L z) x = hessianOperator (L z) θ) :
    sgdEpoch L η B θ - θ = sgdLinApprox L η B θ := by
  induction k with
  | zero => simp [sgdEpoch_zero, sgdLinApprox_def]
  | succ k ih =>
    rw [← Fin.snoc_init_self B, sgdEpoch_snoc, sgdStep_def, sgdLinApprox_snoc]
    have hxₖ : sgdEpoch L η (Fin.init B) θ - θ = sgdLinApprox L η (Fin.init B) θ :=
      ih (Fin.init B) fun i => hB i.castSucc
    have hgrad := gradient_eq_add_hessian_of_const
      (contDiff_batchLoss L (B (Fin.last k)) fun z hz => (hB _ z hz).1)
      (hessian_batchLoss_const_of (hB (Fin.last k))) (sgdEpoch L η (Fin.init B) θ)
    rw [← hxₖ, hgrad, sub_apply, one_apply_eq_self, smul_apply, smul_add]; abel

/-- Exact algebraic identity for `theo:SGD_effect_fixed_batches` on quadratic losses:
`sgdEpoch L η B θ - gdEpoch L η D k θ = sgdSubGdLinApprox L η D B θ`. -/
theorem sgdEpoch_sub_gdEpoch_eq_of_quadratic (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E)
    (hB : ∀ i : Fin k, ∀ z ∈ B i,
      ContDiff ℝ 2 (L z) ∧ ∀ x, hessianOperator (L z) x = hessianOperator (L z) θ)
    (hD : ∀ z ∈ D,
      ContDiff ℝ 2 (L z) ∧ ∀ x, hessianOperator (L z) x = hessianOperator (L z) θ) :
    sgdEpoch L η B θ - gdEpoch L η D k θ = sgdSubGdLinApprox L η D B θ := by
  rw [gdEpoch_eq_sgdEpoch_const, sgdSubGdLinApprox_def,
    ← sgdEpoch_sub_theta_eq_of_quadratic L η B θ hB,
    ← sgdEpoch_sub_theta_eq_of_quadratic L η (fun _ : Fin k => D) θ fun _ z hz => hD z hz]
  abel

private theorem gradient_taylor_order_one {f : E → ℝ} {θ x : E} {R M₃ : ℝ}
    (hf : ∀ y ∈ Metric.closedBall θ R, ContDiffAt ℝ 3 f y) (hx : x ∈ Metric.closedBall θ R)
    (hbound : ∀ y ∈ Metric.closedBall θ R, ‖iteratedFDeriv ℝ 2 (gradient f) y‖ ≤ M₃) :
    ‖gradient f x - (gradient f θ + hessianOperator f θ (x - θ))‖ ≤
      (1 / 2 : ℝ) * M₃ * ‖x - θ‖ ^ 2 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ + t • (x - θ) ∈ Metric.closedBall θ R := fun t ht => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv
    (fun t ht => contDiffAt_gradient_of_contDiffAt (hf _ (hseg t ht)))
  rw [add_sub_cancel] at htay
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply, one_smul,
    Nat.factorial_one, iteratedFDeriv_one_apply, Nat.reduceAdd, pow_one] at htay
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) • iteratedFDeriv ℝ 2 (gradient f) (θ + t • (x - θ)) (fun _ => x - θ)‖ ≤
        (1 - t) * (M₃ * ‖x - θ‖ ^ 2) := fun t ht => by
    have hop := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 (gradient f) (θ + t • (x - θ))) (fun _ : Fin 2 => x - θ)
    simp only [Fin.prod_univ_two] at hop
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul_of_nonneg_left (hop.trans ((mul_le_mul_of_nonneg_right
      (hbound _ (hseg t ⟨ht.1.le, ht.2⟩)) (by positivity)).trans_eq (by ring)))
      (sub_nonneg.mpr ht.2)
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t) * (M₃ * ‖x - θ‖ ^ 2))
      MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have heval : ∫ t in (0 : ℝ)..1, (1 - t) * (M₃ * ‖x - θ‖ ^ 2) =
      (1 / 2 : ℝ) * M₃ * ‖x - θ‖ ^ 2 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun s => -((1 - s) ^ 2 / 2) * (M₃ * ‖x - θ‖ ^ 2)) ((1 - t) * (M₃ * ‖x - θ‖ ^ 2)) t :=
      fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        convert ((h1.mul h1).div_const (-2)).mul_const (M₃ * ‖x - θ‖ ^ 2) using 1 <;>
          first | (ext s; simp; ring) | ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]; ring
  rw [show gradient f x - (gradient f θ + hessianOperator f θ (x - θ)) =
    ∫ t in (0 : ℝ)..1, (1 - t) • iteratedFDeriv ℝ 2 (gradient f) (θ + t • (x - θ))
      (fun _ => x - θ) by rw [← fderiv_gradient]; exact sub_eq_of_eq_add' htay]
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (MeasureTheory.ae_of_all _ hle) hint).trans_eq heval

private theorem sgdEpoch_sub_theta_approx_aux (L : Z → E → ℝ) (η : ℝ) (θ : E) {ρ M₃ G R : ℝ}
    (hρ : 0 ≤ ρ) (hM₃ : 0 ≤ M₃) (hG : 0 ≤ G) (hR0 : 0 ≤ R) (hsmall : M₃ * R ^ 2 ≤ 2 * G)
    (k : ℕ) (B : Fin k → Finset Z)
    (hR : 2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G ≤ R)
    (hL : ∀ i : Fin k, ∀ z ∈ B i, ∀ x ∈ Metric.closedBall θ R, ContDiffAt ℝ 3 (L z) x)
    (hgrad : ∀ i : Fin k, ∀ z ∈ B i, ‖gradient (L z) θ‖ ≤ G)
    (hHess : ∀ i : Fin k, ‖1 - η • hessianOperator (batchLoss L (B i)) θ‖ ≤ ρ)
    (hThird : ∀ i : Fin k, ∀ z ∈ B i, ∀ x ∈ Metric.closedBall θ R,
      ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃) :
    ‖sgdEpoch L η B θ - θ‖ ≤ 2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G ∧
      ‖(sgdEpoch L η B θ - θ) - sgdLinApprox L η B θ‖ ≤
        2 * |η| ^ 3 * M₃ * G ^ 2 *
          ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * (∑ l ∈ Finset.range j, ρ ^ l) ^ 2 := by
  let S : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, ρ ^ j
  have hS_succ : ∀ m, S (m + 1) = ρ * S m + 1 := fun m => by
    simp only [S, Finset.sum_range_succ', pow_zero, Finset.mul_sum, ← pow_succ']
  induction k with
  | zero => simp [sgdEpoch_zero, sgdLinApprox_def]
  | succ k ih =>
    have hRk : 2 * |η| * S k * G ≤ R := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ k))
        fun _ _ _ => pow_nonneg hρ _) (by positivity)) hG).trans hR
    obtain ⟨ih_x, ih_e⟩ := ih (Fin.init B) hRk (fun i => hL i.castSucc)
      (fun i => hgrad i.castSucc) (fun i => hHess i.castSucc) (fun i => hThird i.castSucc)
    let xₖ := sgdEpoch L η (Fin.init B) θ
    let Bn := B (Fin.last k); let g := gradient (batchLoss L Bn)
    let T := 1 - η • hessianOperator (batchLoss L Bn) θ
    have hxₖ_R : ‖xₖ - θ‖ ≤ R := ih_x.trans hRk
    have htay := gradient_taylor_order_one
      (fun y hy => contDiffAt_batchLoss L Bn y fun z hz => hL (Fin.last k) z hz y hy)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hxₖ_R)
      (fun y hy => norm_iteratedFDeriv_two_gradient_batchLoss L Bn y
        (fun z hz => hL (Fin.last k) z hz y hy) hM₃ fun z hz => hThird (Fin.last k) z hz y hy)
    let rem := g xₖ - (g θ + hessianOperator (batchLoss L Bn) θ (xₖ - θ))
    have hrem_G : ‖rem‖ ≤ G := by
      have := htay.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxₖ_R 2)
        (by positivity)); linarith
    have hg_norm : ‖g θ‖ ≤ G := norm_gradient_batchLoss_le L Bn θ hG (hgrad (Fin.last k))
      fun z hz => (hL (Fin.last k) z hz θ (by simp [hR0])).differentiableAt (by norm_num)
    rw [← Fin.snoc_init_self B, sgdEpoch_snoc, sgdStep_def, sgdLinApprox_snoc]
    have hx_step : xₖ - η • g xₖ - θ = T (xₖ - θ) - η • (g θ + rem) := by
      rw [show g xₖ = g θ + hessianOperator (batchLoss L Bn) θ (xₖ - θ) + rem by
        dsimp only [rem]; abel]
      simp only [T, sub_apply, one_apply_eq_self, smul_apply, smul_add]; abel
    have h1 : ‖T (xₖ - θ)‖ ≤ ρ * (2 * |η| * S k * G) :=
      (T.le_opNorm _).trans (mul_le_mul (hHess (Fin.last k)) ih_x (norm_nonneg _) hρ)
    have h2 : ‖η • (g θ + rem)‖ ≤ 2 * |η| * G := by
      rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hg_norm hrem_G)) (abs_nonneg _)).trans_eq (by ring)
    refine ⟨?_, ?_⟩
    · change ‖xₖ - η • g xₖ - θ‖ ≤ 2 * |η| * S (k + 1) * G; rw [hx_step]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by rw [hS_succ]; ring))
    · change ‖(xₖ - η • g xₖ - θ) - (T (sgdLinApprox L η (Fin.init B) θ) - η • g θ)‖ ≤ _
      rw [show (xₖ - η • g xₖ - θ) - (T (sgdLinApprox L η (Fin.init B) θ) - η • g θ) =
          T ((xₖ - θ) - sgdLinApprox L η (Fin.init B) θ) - η • rem by
        rw [hx_step, smul_add, map_sub T (xₖ - θ)]; abel]
      have hE1 : ‖T ((xₖ - θ) - sgdLinApprox L η (Fin.init B) θ)‖ ≤
          ρ * (2 * |η| ^ 3 * M₃ * G ^ 2 * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * S j ^ 2) :=
        (T.le_opNorm _).trans (mul_le_mul (hHess (Fin.last k)) ih_e (norm_nonneg _) hρ)
      have hE2 : ‖η • rem‖ ≤ 2 * |η| ^ 3 * M₃ * G ^ 2 * S k ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left (htay.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ih_x 2) (by positivity)))
          (abs_nonneg _)).trans_eq (by ring)
      have hsum_step : ρ * (∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * S j ^ 2) + S k ^ 2 =
          ∑ j ∈ Finset.range (k + 1), ρ ^ (k + 1 - 1 - j) * S j ^ 2 := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
          Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ']; ring
      exact (norm_sub_le _ _).trans ((add_le_add hE1 hE2).trans_eq (by rw [← hsum_step]; ring))

/-- General `C^3` Taylor remainder theorem for a single mini-batch SGD epoch. -/
theorem sgdEpoch_sub_theta_approx (L : Z → E → ℝ) (η : ℝ) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) {ρ M₃ G : ℝ}
    (hρ : 0 ≤ ρ) (hM₃ : 0 ≤ M₃) (hG : 0 ≤ G)
    (hL : ∀ i : Fin k, ∀ z ∈ B i,
      ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
        ContDiffAt ℝ 3 (L z) x)
    (hgrad : ∀ i : Fin k, ∀ z ∈ B i, ‖gradient (L z) θ‖ ≤ G)
    (hHess : ∀ i : Fin k, ‖1 - η • hessianOperator (batchLoss L (B i)) θ‖ ≤ ρ)
    (hThird : ∀ i : Fin k, ∀ z ∈ B i,
      ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
        ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃)
    (hsmall : M₃ * (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) ^ 2 ≤ 2 * G) :
    ‖(sgdEpoch L η B θ - θ) - sgdLinApprox L η B θ‖ ≤
      2 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) := by
  let S : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, ρ ^ j
  have hS_nonneg : ∀ m, 0 ≤ S m := fun m => Finset.sum_nonneg fun j _ => pow_nonneg hρ j
  refine (sgdEpoch_sub_theta_approx_aux L η θ hρ hM₃ hG
    (mul_nonneg (mul_nonneg (by positivity) (hS_nonneg k)) hG) hsmall k B le_rfl
    hL hgrad hHess hThird).2.trans ?_
  have hM : (1 : ℝ) ≤ max ρ 1 := le_max_right ρ 1
  have hSk : S k ≤ (k : ℝ) * (max ρ 1) ^ k :=
    (Finset.sum_le_sum fun j hj => (pow_le_pow_left₀ hρ (le_max_left ρ 1) j).trans
      (pow_le_pow_right₀ hM (Finset.mem_range.mp hj).le)).trans_eq (by simp)
  have hsum_le : ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * S j ^ 2 ≤
      (k : ℝ) ^ 3 * (max ρ 1) ^ (3 * k) := by
    refine (Finset.sum_le_sum (g := fun _ => (k : ℝ) ^ 2 * (max ρ 1) ^ (3 * k))
      fun j hj => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
    have hSj : S j ≤ S k := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Finset.mem_range.mp hj).le) fun _ _ _ => pow_nonneg hρ _
    have h1 : ρ ^ (k - 1 - j) ≤ (max ρ 1) ^ k :=
      (pow_le_pow_left₀ hρ (le_max_left ρ 1) _).trans (pow_le_pow_right₀ hM (by omega))
    have h2 : S j ^ 2 ≤ (k : ℝ) ^ 2 * (max ρ 1) ^ (2 * k) :=
      (pow_le_pow_left₀ (hS_nonneg j) (hSj.trans hSk) 2).trans_eq (by ring)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
      (by rw [mul_left_comm, ← pow_add]; ring)
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

/-- General `C^3` Taylor remainder theorem for `theo:SGD_effect_fixed_batches`:
`‖(sgdEpoch L η B θ - gdEpoch L η D k θ) - sgdSubGdLinApprox L η D B θ‖` is `O(|η|³ k³ M₃ G²)`. -/
theorem sgdEpoch_sub_gdEpoch_approx (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) {ρ M₃ G : ℝ}
    (hBsub : ∀ i : Fin k, B i ⊆ D)
    (hρ : 0 ≤ ρ) (hM₃ : 0 ≤ M₃) (hG : 0 ≤ G)
    (hL : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ContDiffAt ℝ 3 (L z) x)
    (hgrad : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ G)
    (hHessB : ∀ i : Fin k, ‖1 - η • hessianOperator (batchLoss L (B i)) θ‖ ≤ ρ)
    (hHessD : ‖1 - η • hessianOperator (batchLoss L D) θ‖ ≤ ρ)
    (hThird : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃)
    (hsmall : M₃ * (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) ^ 2 ≤ 2 * G) :
    ‖(sgdEpoch L η B θ - gdEpoch L η D k θ) - sgdSubGdLinApprox L η D B θ‖ ≤
      4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) := by
  have h1 := sgdEpoch_sub_theta_approx L η B θ hρ hM₃ hG
    (fun i z hz => hL z (hBsub i hz)) (fun i z hz => hgrad z (hBsub i hz)) hHessB
    (fun i z hz => hThird z (hBsub i hz)) hsmall
  have h2 := sgdEpoch_sub_theta_approx L η (fun _ : Fin k => D) θ hρ hM₃ hG
    (fun _ z hz => hL z hz) (fun _ z hz => hgrad z hz) (fun _ => hHessD)
    (fun _ z hz => hThird z hz) hsmall
  rw [gdEpoch_eq_sgdEpoch_const, sgdSubGdLinApprox_def,
    show (sgdEpoch L η B θ - sgdEpoch L η (fun _ : Fin k => D) θ) -
      (sgdLinApprox L η B θ - sgdLinApprox L η (fun _ : Fin k => D) θ) =
      ((sgdEpoch L η B θ - θ) - sgdLinApprox L η B θ) -
        ((sgdEpoch L η (fun _ : Fin k => D) θ - θ) -
          sgdLinApprox L η (fun _ : Fin k => D) θ) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))


end FixedBatches

end Papers.arxiv_2312_16143
