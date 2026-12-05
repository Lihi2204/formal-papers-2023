module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, "On commutators of
   idempotents", arXiv:2311.16724v1, https://arxiv.org/abs/2311.16724v1, DOI:
   https://doi.org/10.1080/03081087.2024.2368734. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16724.ShiftOperators
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Diagonal

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Diagonal unimodular scaling and kernel dimensions for unilateral shifts

This module establishes the unimodular diagonal conjugation symmetries and shifted-adjoint kernel
dimensions needed for the classification of scalar multiples of unilateral shifts as commutators
of idempotents in Section 3 of Roman Drnovšek, *On commutators of idempotents* (`arXiv:2311.16724`):

## Main declarations

* `Papers.arxiv_2311_16724.lpDiagMul` and `Papers.arxiv_2311_16724.c0DiagMul`: invertible
  diagonal scaling operators on `ℓ^p(ℕ, ℂ)` (`1 ≤ p ≤ ∞`) and `C₀(ℕ, ℂ)` witnessing that
  `α • S₀` and `α • B₀` are conjugate to `S₀` and `B₀` via operators commuting with
  `blockIdempotent` whenever `‖α‖ = 1`.
* `Papers.arxiv_2311_16724.finrank_ker_lpBackwardShift_sub_smul`,
  `Papers.arxiv_2311_16724.finrank_ker_lpBackwardShift_sub_smul_sq`,
  `Papers.arxiv_2311_16724.finrank_ker_c0BackwardShift_sub_smul`, and
  `Papers.arxiv_2311_16724.finrank_ker_c0BackwardShift_sub_smul_sq`: exact kernel dimensions `1`
  and `2` for `B - μ • 1` and `(B - μ • 1)²` when `‖μ‖ < 1`.
* `Papers.arxiv_2311_16724.not_exists_sq_eq_lpForwardShift_sub_smul` and
  `Papers.arxiv_2311_16724.not_exists_sq_eq_c0ForwardShift_sub_smul`: non-existence of bounded
  square roots of `S - μ • 1` on `ℓ^p(ℕ, ℂ)` (`1 ≤ p < ∞`) and `C₀(ℕ, ℂ)` when `‖μ‖ < 1`.

## Source correspondence

* `main.tex`, Section 3, lines 245–275 (Cases 1–3 of
  Theorem 3.2).
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2311_16724

section DiagonalConjugation

open scoped BoundedContinuousFunction

private noncomputable def unitPowBounded (α : ℂ) (hα : ‖α‖ = 1) (k m : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun n ↦ α ^ (k * n + m), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    simp [norm_pow, hα]⟩⟩

private noncomputable def unitPowBCF (α : ℂ) (hα : ‖α‖ = 1) (k m : ℕ) : ℕ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n ↦ α ^ (k * n + m)) 1
    fun n ↦ by simp [norm_pow, hα]

private lemma unit_ne_zero {α : ℂ} (hα : ‖α‖ = 1) : α ≠ 0 := by
  intro h; simp [h] at hα

private lemma norm_inv_eq_one {α : ℂ} (hα : ‖α‖ = 1) : ‖α⁻¹‖ = 1 := by
  rw [norm_inv, hα, inv_one]

/-- Invertible diagonal operator `x ↦ (α ^ (k * n + m) * x n)` on `ℓ^p(ℕ, ℂ)` when `‖α‖ = 1`. -/
noncomputable def lpDiagMul (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℂ) (hα : ‖α‖ = 1) (k m : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) p ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  let fwd : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
    lp.diagonalCLM (p := p) (unitPowBounded α hα k m)
  let bwd : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
    lp.diagonalCLM (p := p) (unitPowBounded α⁻¹ (norm_inv_eq_one hα) k m)
  { toLinearEquiv :=
      { toFun := fwd
        invFun := bwd
        left_inv x := by
          ext n
          have h1 : bwd (fwd x) n =
              (unitPowBounded α⁻¹ (norm_inv_eq_one hα) k m) n *
                ((unitPowBounded α hα k m) n * x n) := by simp [fwd, bwd]
          rw [h1]
          change α⁻¹ ^ (k * n + m) * (α ^ (k * n + m) * x n) = x n
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (unit_ne_zero hα), one_pow, one_mul]
        right_inv x := by
          ext n
          have h1 : fwd (bwd x) n =
              (unitPowBounded α hα k m) n *
                ((unitPowBounded α⁻¹ (norm_inv_eq_one hα) k m) n * x n) := by simp [fwd, bwd]
          rw [h1]
          change α ^ (k * n + m) * (α⁻¹ ^ (k * n + m) * x n) = x n
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (unit_ne_zero hα), one_pow, one_mul]
        map_add' := fwd.map_add
        map_smul' := fwd.map_smul }
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[simp]
theorem lpDiagMul_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℂ) (hα : ‖α‖ = 1) (k m n : ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) :
    lpDiagMul p α hα k m x n = α ^ (k * n + m) * x n := by
  change (lp.diagonalCLM (p := p) (unitPowBounded α hα k m) x) n = _
  simp [unitPowBounded]

@[simp]
theorem lpDiagMul_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℂ) (hα : ‖α‖ = 1) (k m n : ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) :
    (lpDiagMul p α hα k m).symm x n = α⁻¹ ^ (k * n + m) * x n := by
  change (lp.diagonalCLM (p := p) (unitPowBounded α⁻¹ (norm_inv_eq_one hα) k m) x) n = _
  simp [unitPowBounded]

/-- Invertible diagonal operator `f ↦ (f n * α ^ (k * n + m))` on `C₀(ℕ, ℂ)` when `‖α‖ = 1`. -/
noncomputable def c0DiagMul (α : ℂ) (hα : ‖α‖ = 1) (k m : ℕ) :
    C₀(ℕ, ℂ) ≃L[ℂ] C₀(ℕ, ℂ) :=
  let fwd : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
    ZeroAtInftyContinuousMap.diagonalCLM (unitPowBCF α hα k m)
  let bwd : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
    ZeroAtInftyContinuousMap.diagonalCLM (unitPowBCF α⁻¹ (norm_inv_eq_one hα) k m)
  { toLinearEquiv :=
      { toFun := fwd
        invFun := bwd
        left_inv f := by
          ext n
          have h1 : bwd (fwd f) n =
              (f n * (unitPowBCF α hα k m) n) *
                (unitPowBCF α⁻¹ (norm_inv_eq_one hα) k m) n := by simp [fwd, bwd]
          rw [h1]
          simp only [unitPowBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (unit_ne_zero hα), one_pow, mul_one]
        right_inv f := by
          ext n
          have h1 : fwd (bwd f) n =
              (f n * (unitPowBCF α⁻¹ (norm_inv_eq_one hα) k m) n) *
                (unitPowBCF α hα k m) n := by simp [fwd, bwd]
          rw [h1]
          simp only [unitPowBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (unit_ne_zero hα), one_pow, mul_one]
        map_add' := fwd.map_add
        map_smul' := fwd.map_smul }
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[simp]
theorem c0DiagMul_apply (α : ℂ) (hα : ‖α‖ = 1) (k m n : ℕ) (f : C₀(ℕ, ℂ)) :
    c0DiagMul α hα k m f n = f n * α ^ (k * n + m) := by
  change (ZeroAtInftyContinuousMap.diagonalCLM (unitPowBCF α hα k m) f) n = _
  simp [unitPowBCF]

@[simp]
theorem c0DiagMul_symm_apply (α : ℂ) (hα : ‖α‖ = 1) (k m n : ℕ) (f : C₀(ℕ, ℂ)) :
    (c0DiagMul α hα k m).symm f n = f n * α⁻¹ ^ (k * n + m) := by
  change (ZeroAtInftyContinuousMap.diagonalCLM
    (unitPowBCF α⁻¹ (norm_inv_eq_one hα) k m) f) n = _
  simp [unitPowBCF]

private lemma pow_succ_inv_pow_eq {α : ℂ} (hα : α ≠ 0) (k : ℕ) :
    α ^ (k + 1) * α⁻¹ ^ k = α := by
  rw [pow_succ, mul_comm _ α, mul_assoc, ← mul_pow, mul_inv_cancel₀ hα, one_pow, mul_one]

private lemma inv_pow_mul_pow_succ_eq {α : ℂ} (hα : α ≠ 0) (k : ℕ) :
    α⁻¹ ^ k * α ^ (k + 1) = α := by
  rw [mul_comm, pow_succ_inv_pow_eq hα k]

/-- Diagonal similarity `W S₀ W⁻¹ = α • S₀` on `ℓ^p × ℓ^p` with `W` commuting with
`blockIdempotent` for `‖α‖ = 1`. -/
theorem lp_block_forwardShift_diag_conj (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℂ} (hα : ‖α‖ = 1) :
    let U₁ := lpDiagMul p α hα 2 1
    let U₂ := lpDiagMul p α hα 2 0
    (diagOperator (U₁ : _ →L[ℂ] _) (U₂ : _ →L[ℂ] _)).comp
      ((offDiagOperator (ContinuousLinearMap.id ℂ _) (lpForwardShift p)).comp
        (diagOperator (U₁.symm : _ →L[ℂ] _) (U₂.symm : _ →L[ℂ] _))) =
      α • offDiagOperator (ContinuousLinearMap.id ℂ _) (lpForwardShift p) := by
  have hα0 : α ≠ 0 := unit_ne_zero hα
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext ?_ ?_
  · ext n
    simp only [ContinuousLinearMap.comp_apply, diagOperator_apply,
      ContinuousLinearEquiv.coe_coe, offDiagOperator_apply, ContinuousLinearMap.id_apply,
      lpDiagMul_apply, lpDiagMul_symm_apply, smul_offDiagOperator, smul_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, add_zero]
    rw [← mul_assoc, pow_succ_inv_pow_eq hα0 (2 * n)]
  · ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [ContinuousLinearMap.comp_apply, diagOperator_apply,
        ContinuousLinearEquiv.coe_coe, offDiagOperator_apply, lpForwardShift_apply_succ,
        lpDiagMul_apply, lpDiagMul_symm_apply, smul_offDiagOperator, smul_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, add_zero]
      rw [← mul_assoc, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        pow_succ_inv_pow_eq hα0 (2 * n + 1)]

/-- Diagonal similarity `W B₀ W⁻¹ = α • B₀` on `ℓ^p × ℓ^p` with `W` commuting with
`blockIdempotent` for `‖α‖ = 1`. -/
theorem lp_block_backwardShift_diag_conj (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℂ} (hα : ‖α‖ = 1) :
    let U₁ := lpDiagMul p α⁻¹ (by rw [norm_inv, hα, inv_one]) 2 1
    let U₂ := lpDiagMul p α⁻¹ (by rw [norm_inv, hα, inv_one]) 2 0
    (diagOperator (U₁ : _ →L[ℂ] _) (U₂ : _ →L[ℂ] _)).comp
      ((offDiagOperator (lpBackwardShift p) (ContinuousLinearMap.id ℂ _)).comp
        (diagOperator (U₁.symm : _ →L[ℂ] _) (U₂.symm : _ →L[ℂ] _))) =
      α • offDiagOperator (lpBackwardShift p) (ContinuousLinearMap.id ℂ _) := by
  have hα0 : α ≠ 0 := unit_ne_zero hα
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext ?_ ?_
  · ext n
    simp only [ContinuousLinearMap.comp_apply, diagOperator_apply,
      ContinuousLinearEquiv.coe_coe, offDiagOperator_apply, lpBackwardShift_apply,
      lpDiagMul_apply, lpDiagMul_symm_apply, inv_inv, add_zero, smul_offDiagOperator,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      inv_pow_mul_pow_succ_eq hα0 (2 * n + 1)]
  · ext n
    simp only [ContinuousLinearMap.comp_apply, diagOperator_apply,
      ContinuousLinearEquiv.coe_coe, offDiagOperator_apply, ContinuousLinearMap.id_apply,
      lpDiagMul_apply, lpDiagMul_symm_apply, inv_inv, add_zero, smul_offDiagOperator,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_pow_mul_pow_succ_eq hα0 (2 * n)]

/-- Diagonal similarity `W S₀ W⁻¹ = α • S₀` on `C₀ × C₀` with `W` commuting with
`blockIdempotent` for `‖α‖ = 1`. -/
theorem c0_block_forwardShift_diag_conj {α : ℂ} (hα : ‖α‖ = 1) :
    let U₁ := c0DiagMul α hα 2 1
    let U₂ := c0DiagMul α hα 2 0
    (diagOperator (U₁ : _ →L[ℂ] _) (U₂ : _ →L[ℂ] _)).comp
      ((offDiagOperator (ContinuousLinearMap.id ℂ _) c0ForwardShift).comp
        (diagOperator (U₁.symm : _ →L[ℂ] _) (U₂.symm : _ →L[ℂ] _))) =
      α • offDiagOperator (ContinuousLinearMap.id ℂ _) c0ForwardShift := by
  have hα0 : α ≠ 0 := unit_ne_zero hα
  refine ContinuousLinearMap.ext fun ⟨f₁, f₂⟩ ↦ Prod.ext ?_ ?_
  · ext n
    simp only [ContinuousLinearMap.comp_apply, diagOperator_apply,
      ContinuousLinearEquiv.coe_coe, offDiagOperator_apply, ContinuousLinearMap.id_apply,
      c0DiagMul_apply, c0DiagMul_symm_apply, add_zero, smul_offDiagOperator, smul_apply,
      smul_eq_mul]
    rw [mul_assoc, inv_pow_mul_pow_succ_eq hα0 (2 * n), mul_comm]
  · ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [ContinuousLinearMap.comp_apply, diagOperator_apply,
        ContinuousLinearEquiv.coe_coe, offDiagOperator_apply, c0ForwardShift_apply_succ,
        c0DiagMul_apply, c0DiagMul_symm_apply, add_zero, smul_offDiagOperator, smul_apply,
        smul_eq_mul]
      rw [mul_assoc, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        inv_pow_mul_pow_succ_eq hα0 (2 * n + 1), mul_comm]

/-- Diagonal similarity `W B₀ W⁻¹ = α • B₀` on `C₀ × C₀` with `W` commuting with
`blockIdempotent` for `‖α‖ = 1`. -/
theorem c0_block_backwardShift_diag_conj {α : ℂ} (hα : ‖α‖ = 1) :
    let U₁ := c0DiagMul α⁻¹ (by rw [norm_inv, hα, inv_one]) 2 1
    let U₂ := c0DiagMul α⁻¹ (by rw [norm_inv, hα, inv_one]) 2 0
    (diagOperator (U₁ : _ →L[ℂ] _) (U₂ : _ →L[ℂ] _)).comp
      ((offDiagOperator c0BackwardShift (ContinuousLinearMap.id ℂ _)).comp
        (diagOperator (U₁.symm : _ →L[ℂ] _) (U₂.symm : _ →L[ℂ] _))) =
      α • offDiagOperator c0BackwardShift (ContinuousLinearMap.id ℂ _) := by
  have hα0 : α ≠ 0 := unit_ne_zero hα
  refine ContinuousLinearMap.ext fun ⟨f₁, f₂⟩ ↦ Prod.ext ?_ ?_
  · ext n
    simp only [ContinuousLinearMap.comp_apply, diagOperator_apply,
      ContinuousLinearEquiv.coe_coe, offDiagOperator_apply, c0BackwardShift_apply,
      c0DiagMul_apply, c0DiagMul_symm_apply, inv_inv, add_zero, smul_offDiagOperator, smul_apply,
      smul_eq_mul]
    rw [mul_assoc, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      pow_succ_inv_pow_eq hα0 (2 * n + 1), mul_comm]
  · ext n
    simp only [ContinuousLinearMap.comp_apply, diagOperator_apply,
      ContinuousLinearEquiv.coe_coe, offDiagOperator_apply, ContinuousLinearMap.id_apply,
      c0DiagMul_apply, c0DiagMul_symm_apply, inv_inv, add_zero, smul_offDiagOperator, smul_apply,
      smul_eq_mul]
    rw [mul_assoc, pow_succ_inv_pow_eq hα0 (2 * n), mul_comm]

end DiagonalConjugation

section KernelDimension

private def eigSeq (μ : ℂ) (n : ℕ) : ℂ := μ ^ n

private def genEigSeq (μ : ℂ) (n : ℕ) : ℂ :=
  match n with
  | 0 => 0
  | k + 1 => ((k + 1 : ℕ) : ℂ) * μ ^ k

private lemma eigSeq_zero (μ : ℂ) : eigSeq μ 0 = 1 := rfl

private lemma eigSeq_succ (μ : ℂ) (n : ℕ) : eigSeq μ (n + 1) = μ * eigSeq μ n := by
  simp [eigSeq, pow_succ']

private lemma genEigSeq_zero (μ : ℂ) : genEigSeq μ 0 = 0 := rfl

private lemma genEigSeq_one (μ : ℂ) : genEigSeq μ 1 = 1 := by simp [genEigSeq]

private lemma genEigSeq_succ (μ : ℂ) (n : ℕ) :
    genEigSeq μ (n + 1) - μ * genEigSeq μ n = eigSeq μ n := by
  cases n with
  | zero => simp [genEigSeq, eigSeq]
  | succ k => simp only [genEigSeq, eigSeq, Nat.cast_add, Nat.cast_one, pow_succ']; ring

private lemma linear_rec_one {x : ℕ → ℂ} {μ : ℂ} (hx : ∀ n, x (n + 1) = μ * x n) (n : ℕ) :
    x n = x 0 * eigSeq μ n := by
  induction n with
  | zero => simp [eigSeq]
  | succ n ih => rw [hx n, ih, eigSeq_succ]; ring

private lemma linear_rec_two {x : ℕ → ℂ} {μ c : ℂ}
    (hx : ∀ n, x (n + 1) - μ * x n = c * eigSeq μ n) (n : ℕ) :
    x n = x 0 * eigSeq μ n + c * genEigSeq μ n := by
  induction n with
  | zero => simp [eigSeq, genEigSeq]
  | succ n ih =>
    have hxn := hx n
    have hstep := genEigSeq_succ μ n
    have heig := eigSeq_succ μ n
    calc
      x (n + 1) = μ * x n + c * eigSeq μ n := eq_add_of_sub_eq' hxn
      _ = μ * (x 0 * eigSeq μ n + c * genEigSeq μ n) + c * eigSeq μ n := by rw [ih]
      _ = x 0 * (μ * eigSeq μ n) + c * (μ * genEigSeq μ n + eigSeq μ n) := by ring
      _ = x 0 * eigSeq μ (n + 1) + c * genEigSeq μ (n + 1) := by
          rw [heig, eq_add_of_sub_eq' hstep]

private lemma norm_genEigSeq_le_geom {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ∃ (r C : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ, ‖genEigSeq μ n‖ ≤ C * r ^ n := by
  let r : ℝ := (‖μ‖ + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hμr : ‖μ‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := (norm_nonneg μ).trans_lt hμr
  have hlo : (fun n : ℕ ↦ ‖(n : ℝ) * μ ^ n‖) =o[atTop] fun n ↦ ‖r ^ n‖ := by
    simpa using (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt 1 hμr).norm_norm
  have htend : Tendsto (fun n : ℕ ↦ ‖genEigSeq μ n‖ / r ^ n) atTop (𝓝 0) := by
    have hrat : Tendsto (fun n : ℕ ↦ ‖(n : ℂ) * μ ^ n‖ / r ^ n) atTop (𝓝 0) := by
      refine hlo.tendsto_div_nhds_zero.congr fun n ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_natCast, norm_mul, Complex.norm_natCast,
        Real.norm_of_nonneg (pow_nonneg hr0 n)]
    by_cases hμ0 : μ = 0
    · refine tendsto_const_nhds.congr' (mem_atTop_sets.2 ⟨2, fun n hn ↦ ?_⟩)
      cases n with
      | zero => omega
      | succ k => simp [genEigSeq, hμ0, show k ≠ 0 by omega]
    · have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
      have hscale : Tendsto (fun n : ℕ ↦
          (1 / ‖μ‖) * (‖(n : ℂ) * μ ^ n‖ / r ^ n)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hrat
      refine hscale.congr' (mem_atTop_sets.2 ⟨1, fun n hn ↦ ?_⟩)
      cases n with
      | zero => omega
      | succ k =>
        have hgn : genEigSeq μ (k + 1) = ((k + 1 : ℕ) : ℂ) * μ ^ k := rfl
        dsimp only [Set.mem_ofPred_eq]
        rw [hgn, norm_mul, Complex.norm_natCast, norm_pow, norm_mul,
          Complex.norm_natCast, norm_pow, pow_succ]
        field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend 1 zero_lt_one
  rcases eq_or_ne N 0 with rfl | hN0
  · refine ⟨r, 1, hr0, hr1, fun n ↦ ?_⟩
    have hn := hN n (Nat.zero_le n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _)
      (pow_nonneg hr0 _))] at hn
    exact (div_le_iff₀ (pow_pos hr_pos n)).1 hn.le
  · refine ⟨r, max 1 ((Finset.range N).sup' (Finset.nonempty_range_iff.2 hN0)
      fun n ↦ ‖genEigSeq μ n‖ / r ^ n), hr0, hr1, fun n ↦ ?_⟩
    rw [← div_le_iff₀ (pow_pos hr_pos n)]
    by_cases hn : n < N
    · exact le_max_of_le_right (Finset.le_sup' (fun k ↦ ‖genEigSeq μ k‖ / r ^ k)
        (Finset.mem_range.2 hn))
    · have hlt := hN n (not_lt.1 hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _)
        (pow_nonneg hr_pos.le _))] at hlt
      exact le_max_of_le_left hlt.le

private lemma memℓp_of_norm_le_geom {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℕ → ℂ} {r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hf : ∀ n, ‖f n‖ ≤ C * r ^ n) : Memℓp f p := by
  rcases p.trichotomy with rfl | rfl | hp'
  · exact absurd rfl hp
  · refine memℓp_infty ⟨max C 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hf n).trans <| (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (pow_nonneg hr0 n)).trans (mul_le_of_le_one_right (le_max_right C 0)
      (pow_le_one₀ hr0 hr1.le))
  · have hrp : r ^ p.toReal < 1 := Real.rpow_lt_one hr0 hr1 hp'
    have hs : Summable fun n : ℕ ↦ (max C 0) ^ p.toReal * (r ^ p.toReal) ^ n :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg hr0 _) hrp).mul_left _
    refine memℓp_gen (hs.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_)
    have hle : ‖f n‖ ≤ max C 0 * r ^ n :=
      (hf n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr0 n))
    calc ‖f n‖ ^ p.toReal ≤ (max C 0 * r ^ n) ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hle hp'.le
      _ = (max C 0) ^ p.toReal * (r ^ n) ^ p.toReal :=
          Real.mul_rpow (le_max_right _ _) (pow_nonneg hr0 n)
      _ = (max C 0) ^ p.toReal * (r ^ p.toReal) ^ n := by
          congr 1
          rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr0, mul_comm, Real.rpow_mul hr0,
            Real.rpow_natCast]

private lemma memℓp_eigSeq {p : ℝ≥0∞} (hp : p ≠ 0) {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Memℓp (eigSeq μ) p :=
  memℓp_of_norm_le_geom hp (norm_nonneg μ) hμ fun n ↦ by rw [eigSeq, norm_pow, one_mul]

private lemma memℓp_genEigSeq {p : ℝ≥0∞} (hp : p ≠ 0) {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Memℓp (genEigSeq μ) p := by
  obtain ⟨r, C, hr0, hr1, hle⟩ := norm_genEigSeq_le_geom hμ
  exact memℓp_of_norm_le_geom hp hr0 hr1 hle

private lemma tendsto_eigSeq_cofinite {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Tendsto (eigSeq μ) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ

private lemma tendsto_genEigSeq_cofinite {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Tendsto (genEigSeq μ) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨r, C, hr0, hr1, hle⟩ := norm_genEigSeq_le_geom hμ
  refine squeeze_zero_norm (fun n ↦ hle n) ?_
  simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)

/-- Kernel of `lpBackwardShift p - μ • 1` has complex dimension `1` whenever `‖μ‖ < 1`. -/
theorem finrank_ker_lpBackwardShift_sub_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℂ}
    (hμ : ‖μ‖ < 1) :
    Module.finrank ℂ
      (LinearMap.ker (lpBackwardShift p - μ • ContinuousLinearMap.id ℂ _).toLinearMap) = 1 := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let v₁ : lp (fun _ : ℕ ↦ ℂ) p := ⟨eigSeq μ, memℓp_eigSeq hp hμ⟩
  have hv₁0 : v₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ x 0) h
    simp [v₁, eigSeq_zero] at h0
  have hker : LinearMap.ker (lpBackwardShift p - μ • ContinuousLinearMap.id ℂ _).toLinearMap =
      Submodule.span ℂ {v₁} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
        smul_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hx
      have hrec : ∀ n, x (n + 1) = μ * x n := fun n ↦ by
        simpa using congrArg (fun y : lp (fun _ : ℕ ↦ ℂ) p ↦ y n) hx
      have hxeq : x = x 0 • v₁ := by ext n; simpa [v₁] using linear_rec_one hrec n
      rw [hxeq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₁))
    · rintro _ rfl
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      ext n
      change (lpBackwardShift p v₁) n - μ * v₁ n = 0
      simp [v₁, eigSeq_succ]
  rw [hker, finrank_span_singleton hv₁0]

/-- Kernel of `(lpBackwardShift p - μ • 1) ^ 2` has complex dimension `2` whenever `‖μ‖ < 1`. -/
theorem finrank_ker_lpBackwardShift_sub_smul_sq (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℂ}
    (hμ : ‖μ‖ < 1) :
    Module.finrank ℂ
      (LinearMap.ker ((lpBackwardShift p - μ • ContinuousLinearMap.id ℂ _) ^ 2).toLinearMap) =
      2 := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let Bμ : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
    lpBackwardShift p - μ • ContinuousLinearMap.id ℂ _
  let v₁ : lp (fun _ : ℕ ↦ ℂ) p := ⟨eigSeq μ, memℓp_eigSeq hp hμ⟩
  let v₂ : lp (fun _ : ℕ ↦ ℂ) p := ⟨genEigSeq μ, memℓp_genEigSeq hp hμ⟩
  have hBv₁ : Bμ v₁ = 0 := by
    ext n; change (lpBackwardShift p v₁) n - μ * v₁ n = 0; simp [v₁, eigSeq_succ]
  have hBv₂ : Bμ v₂ = v₁ := by
    ext n; change (lpBackwardShift p v₂) n - μ * v₂ n = v₁ n; simp [v₁, v₂, genEigSeq_succ]
  have hker : LinearMap.ker (Bμ ^ 2).toLinearMap =
      Submodule.span ℂ (Set.range ![v₁, v₂]) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sq,
        ContinuousLinearMap.mul_def] at hx
      have hBx : Bμ (Bμ x) = 0 := hx
      have hrec1 : ∀ n, (Bμ x) (n + 1) = μ * (Bμ x) n := fun n ↦ by
        have h := congrArg (fun y : lp (fun _ : ℕ ↦ ℂ) p ↦ y n) hBx
        change (lpBackwardShift p (Bμ x)) n - μ * (Bμ x) n = 0 at h
        simpa [sub_eq_zero] using h
      have hrec2 : ∀ n, x (n + 1) - μ * x n = (Bμ x 0) * eigSeq μ n := fun n ↦ by
        have h1 : Bμ x n = Bμ x 0 * eigSeq μ n := linear_rec_one hrec1 n
        have h2 : Bμ x n = x (n + 1) - μ * x n := by
          change (lpBackwardShift p x) n - μ * x n = x (n + 1) - μ * x n
          rw [lpBackwardShift_apply]
        exact h2.symm.trans h1
      have hxeq : x = x 0 • v₁ + (Bμ x 0) • v₂ := by
        ext n
        rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        exact linear_rec_two hrec2 n
      rw [hxeq]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sq,
        ContinuousLinearMap.mul_def]
      fin_cases i
      · simp [hBv₁]
      · simp [hBv₂, hBv₁]
  have hli : LinearIndependent ℂ ![v₁, v₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg (fun y : lp (fun _ : ℕ ↦ ℂ) p ↦ y 0) hst
    have h1 := congrArg (fun y : lp (fun _ : ℕ ↦ ℂ) p ↦ y 1) hst
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply, v₁, v₂, eigSeq_zero, genEigSeq_zero, genEigSeq_one] at h0 h1
    have hs : s = 0 := by simpa using h0
    subst hs
    exact ⟨rfl, by simpa using h1⟩
  rw [hker]
  simpa using finrank_span_eq_card hli

/-- Kernel of `c0BackwardShift - μ • 1` has complex dimension `1` whenever `‖μ‖ < 1`. -/
theorem finrank_ker_c0BackwardShift_sub_smul {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Module.finrank ℂ
      (LinearMap.ker (c0BackwardShift - μ • ContinuousLinearMap.id ℂ _).toLinearMap) = 1 := by
  let v₁ : C₀(ℕ, ℂ) :=
    ZeroAtInftyContinuousMap.mkOfDiscrete (eigSeq μ) (tendsto_eigSeq_cofinite hμ)
  have hv₁0 : v₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : C₀(ℕ, ℂ) ↦ f 0) h
    simp [v₁, eigSeq_zero] at h0
  have hker : LinearMap.ker (c0BackwardShift - μ • ContinuousLinearMap.id ℂ _).toLinearMap =
      Submodule.span ℂ {v₁} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro f hf
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
        smul_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hf
      have hrec : ∀ n, f (n + 1) = μ * f n := fun n ↦ by
        simpa using congrArg (fun g : C₀(ℕ, ℂ) ↦ g n) hf
      have hfeq : f = f 0 • v₁ := by ext n; simpa [v₁] using linear_rec_one hrec n
      rw [hfeq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₁))
    · rintro _ rfl
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      ext n; change (c0BackwardShift v₁) n - μ * v₁ n = 0; simp [v₁, eigSeq_succ]
  rw [hker, finrank_span_singleton hv₁0]

/-- Kernel of `(c0BackwardShift - μ • 1) ^ 2` has complex dimension `2` whenever `‖μ‖ < 1`. -/
theorem finrank_ker_c0BackwardShift_sub_smul_sq {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Module.finrank ℂ
      (LinearMap.ker ((c0BackwardShift - μ • ContinuousLinearMap.id ℂ _) ^ 2).toLinearMap) =
      2 := by
  let Bμ : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) := c0BackwardShift - μ • ContinuousLinearMap.id ℂ _
  let v₁ : C₀(ℕ, ℂ) :=
    ZeroAtInftyContinuousMap.mkOfDiscrete (eigSeq μ) (tendsto_eigSeq_cofinite hμ)
  let v₂ : C₀(ℕ, ℂ) :=
    ZeroAtInftyContinuousMap.mkOfDiscrete (genEigSeq μ) (tendsto_genEigSeq_cofinite hμ)
  have hBv₁ : Bμ v₁ = 0 := by
    ext n; change (c0BackwardShift v₁) n - μ * v₁ n = 0; simp [v₁, eigSeq_succ]
  have hBv₂ : Bμ v₂ = v₁ := by
    ext n; change (c0BackwardShift v₂) n - μ * v₂ n = v₁ n; simp [v₁, v₂, genEigSeq_succ]
  have hker : LinearMap.ker (Bμ ^ 2).toLinearMap =
      Submodule.span ℂ (Set.range ![v₁, v₂]) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro f hf
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sq,
        ContinuousLinearMap.mul_def] at hf
      have hBf : Bμ (Bμ f) = 0 := hf
      have hrec1 : ∀ n, (Bμ f) (n + 1) = μ * (Bμ f) n := fun n ↦ by
        have h := congrArg (fun g : C₀(ℕ, ℂ) ↦ g n) hBf
        change (c0BackwardShift (Bμ f)) n - μ * (Bμ f) n = 0 at h
        simpa [sub_eq_zero] using h
      have hrec2 : ∀ n, f (n + 1) - μ * f n = (Bμ f 0) * eigSeq μ n := fun n ↦ by
        have h1 := linear_rec_one hrec1 n
        change (Bμ f) n = (Bμ f 0) * eigSeq μ n at h1
        simpa [Bμ] using h1
      have hfeq : f = f 0 • v₁ + (Bμ f 0) • v₂ := by
        ext n
        have h2 := linear_rec_two hrec2 n
        simpa [v₁, v₂, FunLike.coe_add, FunLike.coe_smul] using h2
      rw [hfeq]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sq,
        ContinuousLinearMap.mul_def]
      fin_cases i
      · simp [hBv₁]
      · simp [hBv₂, hBv₁]
  have hli : LinearIndependent ℂ ![v₁, v₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg (fun f : C₀(ℕ, ℂ) ↦ f 0) hst
    have h1 := congrArg (fun f : C₀(ℕ, ℂ) ↦ f 1) hst
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, v₁, v₂,
      ZeroAtInftyContinuousMap.coe_mkOfDiscrete, eigSeq_zero, genEigSeq_zero,
      genEigSeq_one] at h0 h1
    have hs : s = 0 := by simpa using h0
    subst hs
    exact ⟨rfl, by simpa using h1⟩
  rw [hker]
  simpa using finrank_span_eq_card hli

private lemma conjugate_ker_finrank_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : F ≃L[ℂ] E)
    {T : E →L[ℂ] E} {U : F →L[ℂ] F}
    (hconj : (e.symm : E →L[ℂ] F).comp (T.comp (e : F →L[ℂ] E)) = U) :
    Module.finrank ℂ (LinearMap.ker T.toLinearMap) =
      Module.finrank ℂ (LinearMap.ker U.toLinearMap) := by
  have hequiv : LinearMap.ker U.toLinearMap ≃ₗ[ℂ] LinearMap.ker T.toLinearMap :=
    { toFun x := ⟨e x.1, by
        have hx := x.2
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
        have hUx : U x.1 = 0 := hx
        have h' : ((e.symm : E →L[ℂ] F).comp (T.comp (e : F →L[ℂ] E))) x.1 = 0 :=
          (congrArg (fun A : F →L[ℂ] F ↦ A x.1) hconj).trans hUx
        have hx' := congrArg (fun y : F ↦ e y) h'
        simpa using hx'⟩
      invFun y := ⟨e.symm y.1, by
        have hy := y.2
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
        have hTy : T y.1 = 0 := hy
        have hUy : ((e.symm : E →L[ℂ] F).comp (T.comp (e : F →L[ℂ] E))) (e.symm y.1) = 0 := by
          simp [hTy]
        rwa [hconj] at hUy⟩
      left_inv x := by ext; simp
      right_inv y := by ext; simp
      map_add' x y := by ext; simp
      map_smul' c x := by ext; simp }
  exact hequiv.finrank_eq.symm

private lemma precomp_sub_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    (ContinuousLinearMap.precomp ℂ (T - μ • ContinuousLinearMap.id ℂ E) :
        StrongDual ℂ E →L[ℂ] StrongDual ℂ E) =
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ E →L[ℂ] StrongDual ℂ E) -
        μ • ContinuousLinearMap.id ℂ _ := by
  ext φ x
  simp [ContinuousLinearMap.precomp_apply]

private lemma conjugate_sub_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : F ≃L[ℂ] E)
    {T : E →L[ℂ] E} {U : F →L[ℂ] F}
    (hconj : (e.symm : E →L[ℂ] F).comp (T.comp (e : F →L[ℂ] E)) = U) (μ : ℂ) :
    (e.symm : E →L[ℂ] F).comp
        ((T - μ • ContinuousLinearMap.id ℂ E).comp (e : F →L[ℂ] E)) =
      U - μ • ContinuousLinearMap.id ℂ F := by
  ext x
  have hx := congrArg (fun A : F →L[ℂ] F ↦ A x) hconj
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
    ContinuousLinearEquiv.symm_apply_apply] at hx ⊢
  rw [hx]

private lemma conjugate_sq_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : F ≃L[ℂ] E)
    {T : E →L[ℂ] E} {U : F →L[ℂ] F}
    (hconj : (e.symm : E →L[ℂ] F).comp (T.comp (e : F →L[ℂ] E)) = U) :
    (e.symm : E →L[ℂ] F).comp ((T ^ 2).comp (e : F →L[ℂ] E)) = U ^ 2 := by
  rw [← hconj]
  ext x
  simp [sq, ContinuousLinearMap.mul_def]

/-- Conjugation of `(lpForwardShift p)*` with `lp.dualEquiv` yields `lpBackwardShift q` on `ℓ^q`
(`q = p.conjExponent`, `p ≠ ∞`). -/
theorem lp_dualEquiv_conj_precomp_forwardShift (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    let q := p.conjExponent
    let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    let D := (lp.dualEquiv ℂ ℕ q p hp).toContinuousLinearEquiv
    ((D.symm : _ →L[ℂ] _).comp
        ((ContinuousLinearMap.precomp ℂ (lpForwardShift p) :
            StrongDual ℂ _ →L[ℂ] StrongDual ℂ _).comp (D : _ →L[ℂ] _))) =
      lpBackwardShift q := by
  let q := p.conjExponent
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let D := (lp.dualEquiv ℂ ℕ q p hp).toContinuousLinearEquiv
  ext a n
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    lpBackwardShift_apply]
  have h1 : (D.symm ((ContinuousLinearMap.precomp ℂ (lpForwardShift p)) (D a))) n =
      (lp.dualEquiv ℂ ℕ q p hp).symm
        ((lp.dualEquiv ℂ ℕ q p hp a).comp (lpForwardShift p)) n := rfl
  rw [h1, lp.dualEquiv_symm_apply, ContinuousLinearMap.comp_apply, lpForwardShift_single,
    lp.dualEquiv_apply_single, mul_one]

/-- Conjugation of `c0ForwardShift*` with `ZeroAtInftyContinuousMap.dualEquiv` yields
`lpBackwardShift 1` on `ℓ¹`. -/
theorem c0_dualEquiv_conj_precomp_forwardShift :
    let D := (ZeroAtInftyContinuousMap.dualEquiv ℂ ℕ).toContinuousLinearEquiv
    ((D.symm : _ →L[ℂ] _).comp
        ((ContinuousLinearMap.precomp ℂ c0ForwardShift :
            StrongDual ℂ _ →L[ℂ] StrongDual ℂ _).comp (D : _ →L[ℂ] _))) =
      lpBackwardShift 1 := by
  let D := (ZeroAtInftyContinuousMap.dualEquiv ℂ ℕ).toContinuousLinearEquiv
  ext a n
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    lpBackwardShift_apply]
  have h1 : (D.symm ((ContinuousLinearMap.precomp ℂ c0ForwardShift) (D a))) n =
      (ZeroAtInftyContinuousMap.dualEquiv ℂ ℕ).symm
        ((ZeroAtInftyContinuousMap.dualEquiv ℂ ℕ a).comp c0ForwardShift) n := rfl
  rw [h1, ZeroAtInftyContinuousMap.dualEquiv_symm_apply, ContinuousLinearMap.comp_apply,
    c0ForwardShift_single, ZeroAtInftyContinuousMap.dualEquiv_apply_single, mul_one]

/-- Kernel of `((lpForwardShift p)* - μ • 1)` has dimension `1` when `1 ≤ p < ∞` and `‖μ‖ < 1`. -/
theorem finrank_ker_precomp_lpForwardShift_sub_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Module.finrank ℂ
      (LinearMap.ker ((ContinuousLinearMap.precomp ℂ (lpForwardShift p) :
          StrongDual ℂ _ →L[ℂ] StrongDual ℂ _) - μ • ContinuousLinearMap.id ℂ _).toLinearMap) =
      1 := by
  let q := p.conjExponent
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let D := (lp.dualEquiv ℂ ℕ q p hp).toContinuousLinearEquiv
  have hconj := conjugate_sub_smul D (lp_dualEquiv_conj_precomp_forwardShift p hp) μ
  rw [conjugate_ker_finrank_eq D hconj]
  exact finrank_ker_lpBackwardShift_sub_smul q hμ

/-- Kernel of `((lpForwardShift p)* - μ • 1) ^ 2` has dimension `2` when `1 ≤ p < ∞` and
`‖μ‖ < 1`. -/
theorem finrank_ker_precomp_lpForwardShift_sub_smul_sq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Module.finrank ℂ
      (LinearMap.ker (((ContinuousLinearMap.precomp ℂ (lpForwardShift p) :
          StrongDual ℂ _ →L[ℂ] StrongDual ℂ _) - μ • ContinuousLinearMap.id ℂ _) ^ 2).toLinearMap) =
      2 := by
  let q := p.conjExponent
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let D := (lp.dualEquiv ℂ ℕ q p hp).toContinuousLinearEquiv
  have hconj1 := conjugate_sub_smul D (lp_dualEquiv_conj_precomp_forwardShift p hp) μ
  have hconj2 := conjugate_sq_eq D hconj1
  rw [conjugate_ker_finrank_eq D hconj2]
  exact finrank_ker_lpBackwardShift_sub_smul_sq q hμ

/-- Kernel of `(c0ForwardShift* - μ • 1)` has dimension `1` when `‖μ‖ < 1`. -/
theorem finrank_ker_precomp_c0ForwardShift_sub_smul {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Module.finrank ℂ
      (LinearMap.ker ((ContinuousLinearMap.precomp ℂ c0ForwardShift :
          StrongDual ℂ _ →L[ℂ] StrongDual ℂ _) - μ • ContinuousLinearMap.id ℂ _).toLinearMap) =
      1 := by
  let D := (ZeroAtInftyContinuousMap.dualEquiv ℂ ℕ).toContinuousLinearEquiv
  have hconj := conjugate_sub_smul D c0_dualEquiv_conj_precomp_forwardShift μ
  rw [conjugate_ker_finrank_eq D hconj]
  exact finrank_ker_lpBackwardShift_sub_smul 1 hμ

/-- Kernel of `(c0ForwardShift* - μ • 1) ^ 2` has dimension `2` when `‖μ‖ < 1`. -/
theorem finrank_ker_precomp_c0ForwardShift_sub_smul_sq {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Module.finrank ℂ
      (LinearMap.ker (((ContinuousLinearMap.precomp ℂ c0ForwardShift :
          StrongDual ℂ _ →L[ℂ] StrongDual ℂ _) - μ • ContinuousLinearMap.id ℂ _) ^ 2).toLinearMap) =
      2 := by
  let D := (ZeroAtInftyContinuousMap.dualEquiv ℂ ℕ).toContinuousLinearEquiv
  have hconj1 := conjugate_sub_smul D c0_dualEquiv_conj_precomp_forwardShift μ
  have hconj2 := conjugate_sq_eq D hconj1
  rw [conjugate_ker_finrank_eq D hconj2]
  exact finrank_ker_lpBackwardShift_sub_smul_sq 1 hμ

/-- `lpForwardShift p - μ • 1` has no bounded square root when `1 ≤ p < ∞` and `‖μ‖ < 1`. -/
theorem not_exists_sq_eq_lpForwardShift_sub_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ¬ ∃ R : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p,
      R ^ 2 = lpForwardShift p - μ • ContinuousLinearMap.id ℂ _ := by
  refine not_exists_sq_eq_of_dual (not_exists_sq_eq_of_finrank_ker ?_ ?_)
  · rw [precomp_sub_smul_id]; exact finrank_ker_precomp_lpForwardShift_sub_smul p hp hμ
  · rw [precomp_sub_smul_id]; exact finrank_ker_precomp_lpForwardShift_sub_smul_sq p hp hμ

/-- `c0ForwardShift - μ • 1` has no bounded square root when `‖μ‖ < 1`. -/
theorem not_exists_sq_eq_c0ForwardShift_sub_smul {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ¬ ∃ R : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ),
      R ^ 2 = c0ForwardShift - μ • ContinuousLinearMap.id ℂ _ := by
  refine not_exists_sq_eq_of_dual (not_exists_sq_eq_of_finrank_ker ?_ ?_)
  · rw [precomp_sub_smul_id]; exact finrank_ker_precomp_c0ForwardShift_sub_smul hμ
  · rw [precomp_sub_smul_id]; exact finrank_ker_precomp_c0ForwardShift_sub_smul_sq hμ

end KernelDimension

end Papers.arxiv_2311_16724
