module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Behmandpoor, Mark Eisen, Panagiotis
   Patrinos, Marc Moonen, "A Deep Learning Based Resource Allocator for Communication Networks
   with Dynamic User Utility Demands", arXiv:2311.04600 (v3), https://arxiv.org/abs/2311.04600,
   DOI: https://doi.org/10.1109/TWC.2025.3592774. Original paper copyright (c) 2025 IEEE / the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04600.Convergence
public import Papers.arxiv_2311_04600.RateSums
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Convergence Rate Analysis for ALCOR (arXiv:2311.04600)

This module formalizes the asymptotic convergence rate analysis of Remark `rem:rate`
(`appendix/conv.tex:198-212`) and the informal convergence rate theorem (`convergence.tex:3-5`),
including end-to-end instantiations of `alcor_subsequential_convergence`:

* **Scenario 1 (fixed stepsize `α_k = α`, fixed batch size `B_k ≥ √(K + 1)` or `√K`)**: proves the
  explicit `O(1 / √(K + 1))` upper bound `alcorConvRHS_fixed_stepsize_bound`, the asymptotic
  `O(1 / √K)` rate for both `⌈√(K + 1)⌉` and literal `√K`, and the end-to-end theorem
  `alcor_fixed_stepsize_convergence_isBigO` applied directly to `alcor_subsequential_convergence`.
* **Scenario 2 (diminishing stepsize `α_k = α₀ / √(1 + α̃ k)`, increasing batch size
  `B_k = 1 + √k`)**: proves the sharp `O(log(K + 2) / √(K + 1))` bound
  `alcorConvRHS_diminishing_log_sqrt_isBigO` (and its end-to-end instantiation
  `alcor_diminishing_sqrtBatch_convergence_log_sqrt_isBigO`), the exact `O(1 / √(K + 1))` rate
  when `L_F = 0 ∨ σ = 0`, the lower-bound counterexample
  `alcorConvRHS_diminishing_not_isBigO_inv_sqrt` when `L_F > 0 ∧ σ > 0`, and the repaired
  `O(1 / √K)` rate for batch sizes `B_k ≥ (1 + k)^((1 + δ) / 2)` (`δ > 0`), including
  `alcor_diminishing_powerBatch_convergence_isBigO`.
-/

open MeasureTheory
open scoped BigOperators MeasureTheory

namespace Papers.arxiv_2311_04600

public section

/-! ### Scenario 1: Fixed Stepsize and Fixed Batch Size (`rem:rate`, Informal Theorem) -/

/-- Scenario 1 of Remark `rem:rate`: with fixed stepsize `α_k = α > 0` and batch size
`B_k = B_K ≥ √(K + 1)`, the bound `alcorConvRHS` is bounded above by `C / √(K + 1)`. -/
theorem alcorConvRHS_fixed_stepsize_bound {C0 γ μBar αBar L_F A Q σ α : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hα : 0 < α)
    (K : ℕ) {B_K : ℝ} (hB : Real.sqrt (K + 1 : ℝ) ≤ B_K) :
    alcorConvRHS C0 γ μBar αBar L_F A Q σ (fun _ => α) (fun _ => B_K) K ≤
      ((C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) /
        Real.sqrt (K + 1 : ℝ) := by
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hsqrtPos : 0 < Real.sqrt (K + 1 : ℝ) := Real.sqrt_pos.mpr hK1
  have hBPos : 0 < B_K := lt_of_lt_of_le hsqrtPos hB
  have hsqrtLeK1 : Real.sqrt (K + 1 : ℝ) ≤ (K + 1 : ℝ) := by
    have hsq : ((K : ℝ) + 1) ≤ ((K : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
      nlinarith
    calc Real.sqrt (K + 1 : ℝ) ≤ Real.sqrt (((K + 1 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (K + 1 : ℝ) := Real.sqrt_sq hK1.le
  rw [alcorConvRHS_def]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hγne : γ ≠ 0 := hγ.ne'
  have hμne : μBar ≠ 0 := hμ.ne'
  have hαne : α ≠ 0 := hα.ne'
  have hKne : (K : ℝ) + 1 ≠ 0 := hK1.ne'
  have hBne : B_K ≠ 0 := hBPos.ne'
  have hsplit :
      (C0 + ((K : ℝ) + 1) *
        (α ^ 2 * Q * (σ ^ 2 / B_K) + 2 * αBar * α * γ ^ 4 * L_F ^ 2 * A * (σ ^ 2 / B_K))) /
        (γ ^ 2 * μBar * (((K : ℝ) + 1) * α)) =
      (C0 / α / (γ ^ 2 * μBar)) / ((K : ℝ) + 1) +
        ((α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) / B_K := by
    field_simp
  have hterm1 : (C0 / α / (γ ^ 2 * μBar)) / ((K : ℝ) + 1) ≤
      (C0 / α / (γ ^ 2 * μBar)) / Real.sqrt (K + 1 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hsqrtPos hsqrtLeK1
  have hterm2 :
      ((α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) / B_K ≤
        ((α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) /
          Real.sqrt (K + 1 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hsqrtPos hB
  rw [hsplit]
  calc
    (C0 / α / (γ ^ 2 * μBar)) / ((K : ℝ) + 1) +
        ((α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) / B_K
      ≤ (C0 / α / (γ ^ 2 * μBar)) / Real.sqrt (K + 1 : ℝ) +
          ((α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) /
            Real.sqrt (K + 1 : ℝ) := add_le_add hterm1 hterm2
    _ = ((C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) /
          Real.sqrt (K + 1 : ℝ) := by ring

/-- Scenario 1 asymptotic convergence rate for any fixed batch size schedule `B K ≥ √(K + 1)`:
`alcorConvRHS ... =O[Filter.atTop] (fun K => 1 / √(K + 1))`. -/
theorem alcorConvRHS_fixed_stepsize_isBigO_of_le {C0 γ μBar αBar L_F A Q σ α : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hα : 0 < α)
    {B : ℕ → ℝ} (hB : ∀ K : ℕ, Real.sqrt (K + 1 : ℝ) ≤ B K) :
    (fun K : ℕ => alcorConvRHS C0 γ μBar αBar L_F A Q σ (fun _ => α) (fun _ => B K) K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by
  let C : ℝ :=
    (C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun K => ?_⟩
  have hBpos : ∀ _ : ℕ, 0 ≤ B K := fun _ => le_trans (Real.sqrt_nonneg _) (hB K)
  have hnonneg := alcorConvRHS_nonneg (L_F := L_F) (σ := σ)
    hC0 hγ hμ hαBar hA hQ (fun _ => hα.le) hBpos K
  have hle := alcorConvRHS_fixed_stepsize_bound (L_F := L_F) (σ := σ)
    hC0 hγ hμ hαBar hA hQ hα K (hB K)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  calc alcorConvRHS C0 γ μBar αBar L_F A Q σ (fun _ => α) (fun _ => B K) K
      ≤ C / Real.sqrt (K + 1 : ℝ) := hle
    _ = C * ((1 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by ring

/-- Scenario 1 of Remark `rem:rate` with integer batch size `B_k = ⌈√(K + 1)⌉`:
`alcorConvRHS` is `O(1 / √(K + 1))`. -/
theorem alcorConvRHS_fixed_stepsize_isBigO {C0 γ μBar αBar L_F A Q σ α : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hα : 0 < α) :
    (fun K : ℕ =>
      alcorConvRHS C0 γ μBar αBar L_F A Q σ (fun _ => α)
        (fun _ => (Nat.ceil (Real.sqrt (K + 1 : ℝ)) : ℝ)) K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ)) :=
  alcorConvRHS_fixed_stepsize_isBigO_of_le hC0 hγ hμ hαBar hA hQ hα
    (fun K => Nat.le_ceil (Real.sqrt (K + 1 : ℝ)))

/-- Literal Scenario 1 (`rem:rate:205`) with `B_k = √K`: `alcorConvRHS` is `O(1 / √K)`. -/
theorem alcorConvRHS_fixed_stepsize_sqrt_K_isBigO {C0 γ μBar αBar L_F A Q σ α : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hα : 0 < α) :
    (fun K : ℕ => alcorConvRHS C0 γ μBar αBar L_F A Q σ (fun _ => α) (fun _ => Real.sqrt K) K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K : ℝ)) := by
  let C : ℝ :=
    (Real.sqrt 2 * (C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2)) /
      (γ ^ 2 * μBar)
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨1, fun K hK => ?_⟩⟩
  have hKpos : (0 : ℝ) < K := by positivity
  have hnonneg := alcorConvRHS_nonneg (L_F := L_F) (σ := σ) (B := fun _ => Real.sqrt K)
    hC0 hγ hμ hαBar hA hQ (fun _ => hα.le) (fun _ => Real.sqrt_nonneg (K : ℝ)) K
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hmul_eq :
      alcorConvRHS C0 γ μBar αBar L_F A Q σ (fun _ => α) (fun _ => Real.sqrt K) K ≤
        ((C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) /
          Real.sqrt (K : ℝ) := by
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hsqrtLeK1 : Real.sqrt (K : ℝ) ≤ (K + 1 : ℝ) := by
      have hsq : (K : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith
        nlinarith
      calc Real.sqrt (K : ℝ) ≤ Real.sqrt (((K + 1 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (K + 1 : ℝ) := Real.sqrt_sq hK1.le
    rw [alcorConvRHS_def]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hγne := hγ.ne'; have hμne := hμ.ne'; have hαne := hα.ne'
    have hKne := hK1.ne'; have hsqne := hsqrtK_pos.ne'
    have hsplit :
        (C0 + ((K : ℝ) + 1) *
          (α ^ 2 * Q * (σ ^ 2 / Real.sqrt K) +
            2 * αBar * α * γ ^ 4 * L_F ^ 2 * A * (σ ^ 2 / Real.sqrt K))) /
          (γ ^ 2 * μBar * (((K : ℝ) + 1) * α)) =
        (C0 / α / (γ ^ 2 * μBar)) / ((K : ℝ) + 1) +
          ((α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) /
            Real.sqrt K := by
      field_simp
    have hterm1 : (C0 / α / (γ ^ 2 * μBar)) / ((K : ℝ) + 1) ≤
        (C0 / α / (γ ^ 2 * μBar)) / Real.sqrt (K : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsqrtK_pos hsqrtLeK1
    rw [hsplit]
    linarith [show ((C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) /
        (γ ^ 2 * μBar)) / Real.sqrt (K : ℝ) =
      (C0 / α / (γ ^ 2 * μBar)) / Real.sqrt (K : ℝ) +
        ((α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) /
          Real.sqrt (K : ℝ) by ring]
  have hC1 :
      (C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar) ≤ C := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    have hnum_nn :
        0 ≤ (C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) /
          (γ ^ 2 * μBar) := by positivity
    dsimp [C]
    calc (C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)
        = 1 * ((C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) /
            (γ ^ 2 * μBar)) := (one_mul _).symm
      _ ≤ Real.sqrt 2 * ((C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) /
            (γ ^ 2 * μBar)) := mul_le_mul_of_nonneg_right h1 hnum_nn
      _ = (Real.sqrt 2 * (C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2)) /
            (γ ^ 2 * μBar) := by ring
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  calc alcorConvRHS C0 γ μBar αBar L_F A Q σ (fun _ => α) (fun _ => Real.sqrt K) K
      ≤ ((C0 / α + α * Q * σ ^ 2 + 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) / (γ ^ 2 * μBar)) /
          Real.sqrt (K : ℝ) := hmul_eq
    _ ≤ C / Real.sqrt (K : ℝ) := div_le_div_of_nonneg_right hC1 hsqrtK_pos.le
    _ = C * ((1 : ℝ) / Real.sqrt (K : ℝ)) := by ring

/-- Informal convergence theorem (`convergence.tex:3-5`): any nonnegative sequence
`f K` (such as `min_{k ≤ K} E[dist(0, T(λ^k))^2]`) bounded above by `alcorConvRHS` with fixed
stepsize `α` and batch size `B_K ≥ √(K + 1)` is `O(1 / √(K + 1))`. -/
theorem isBigO_inv_sqrt_of_le_alcorConvRHS {C0 γ μBar αBar L_F A Q σ α : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hα : 0 < α)
    {B : ℕ → ℝ} (hB : ∀ K : ℕ, Real.sqrt (K + 1 : ℝ) ≤ B K)
    {f : ℕ → ℝ} (hf0 : ∀ K, 0 ≤ f K)
    (hf : ∀ K, f K ≤ alcorConvRHS C0 γ μBar αBar L_F A Q σ (fun _ => α) (fun _ => B K) K) :
    f =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by
  refine Asymptotics.IsBigO.trans ?_
    (alcorConvRHS_fixed_stepsize_isBigO_of_le (L_F := L_F) (σ := σ)
      hC0 hγ hμ hαBar hA hQ hα hB)
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun K => ?_⟩
  have hBpos : ∀ _ : ℕ, 0 ≤ B K := fun _ => le_trans (Real.sqrt_nonneg _) (hB K)
  have hnonneg := alcorConvRHS_nonneg (L_F := L_F) (σ := σ)
    hC0 hγ hμ hαBar hA hQ (fun _ => hα.le) hBpos K
  rw [one_mul, Real.norm_of_nonneg (hf0 K), Real.norm_of_nonneg hnonneg]
  exact hf K

/-- Equivalence between `O(1 / √(K + 1))` and `O(1 / √K)` as `K → ∞`. -/
theorem isBigO_inv_sqrt_of_isBigO_inv_sqrt_succ {f : ℕ → ℝ}
    (hf : f =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ))) :
    f =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K : ℝ)) := by
  refine hf.trans (Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_atTop.mpr ⟨1, fun K hK => ?_⟩⟩)
  have hKpos : (0 : ℝ) < K := by positivity
  have hinv : (1 : ℝ) / Real.sqrt (K + 1 : ℝ) ≤ (1 : ℝ) / Real.sqrt (K : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hKpos)
      (Real.sqrt_le_sqrt (by linarith))
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hinv

/-- Scenario 1 convergence rate instantiated with `alcorConvBound`. -/
theorem alcorConvBound_fixed_stepsize_isBigO {C0 ρ γ L_F σ α : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hαPos : 0 < α) (hαLe : α ≤ 1)
    (hμ : 0 < alcorMuBar ρ γ α 1 L_F)
    {B : ℕ → ℝ} (hB : ∀ K : ℕ, Real.sqrt (K + 1 : ℝ) ≤ B K) :
    (fun K : ℕ => alcorConvBound C0 ρ γ α 1 L_F σ (fun _ => α) (fun _ => B K) K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by
  simp only [alcorConvBound_def]
  exact alcorConvRHS_fixed_stepsize_isBigO_of_le (L_F := L_F) (σ := σ)
    hC0 hγ hμ zero_le_one (alcorA_nonneg hαPos hαLe) (alcorQ_nonneg hαPos hαLe) hαPos hB

/-- End-to-end Scenario 1 (`rem:rate`, `convergence.tex:3-5`) convergence rate wired directly to
`alcor_subsequential_convergence`: for fixed stepsize `α ∈ (0, 1)` and batch sizes
`B K k ≥ √(K + 1)` (e.g. `⌈√(K + 1)⌉`), `min_{k ≤ K} E[dist(0, T(λ^k))²] = O(1 / √K)`. -/
theorem alcor_fixed_stepsize_convergence_isBigO {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (ℱ : MeasureTheory.Filtration ℕ m)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Sstar : Set (EuclideanSpace ℝ (Fin N))} {lamStar : EuclideanSpace ℝ (Fin N)}
    {B : ℕ → ℕ → ℕ} {α γ L_F ρ σ : ℝ}
    {barG G : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin N)}
    {barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)}
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    (hWMVI : SatisfiesWMVI (inclusionOp F) Sstar ρ) (hStar : lamStar ∈ Sstar)
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hMuBar : 0 < alcorMuBar ρ γ α 1 L_F)
    (hB_le : ∀ K : ℕ, ∀ k ≤ K, Real.sqrt (K + 1 : ℝ) ≤ (B K k : ℝ))
    (hBarLamInit_m : StronglyMeasurable[ℱ 0] barLamInit)
    (hBarLamInit : MeasureTheory.MemLp barLamInit 2 P)
    (hHInit_m : StronglyMeasurable[ℱ 0] hInit) (hHInit : MeasureTheory.MemLp hInit 2 P)
    (hbarG_m : ∀ K k, StronglyMeasurable[ℱ (2 * k + 1)] (barG K k))
    (hbarG : ∀ K k, MeasureTheory.MemLp (barG K k) 2 P)
    (hG_m : ∀ K k, StronglyMeasurable[ℱ (2 * k + 2)] (G K k))
    (hG : ∀ K k, MeasureTheory.MemLp (G K k) 2 P)
    (hCondBarG : ∀ K : ℕ, ∀ k ∈ Finset.range (K + 1),
      MeasureTheory.condExp (ℱ (2 * k)) P (barG K k) =ᵐ[P]
        fun ω => F (alcorBarLam (fun _ => α) γ (barG K) (G K) barLamInit hInit k ω))
    (hVarBarG : ∀ K : ℕ, ∀ k ∈ Finset.range (K + 1),
      ∫ ω, ‖barG K k ω -
          F (alcorBarLam (fun _ => α) γ (barG K) (G K) barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B K k : ℝ))
    (hCondG : ∀ K : ℕ, ∀ k ∈ Finset.range (K + 1),
      MeasureTheory.condExp (ℱ (2 * k + 1)) P (G K k) =ᵐ[P]
        fun ω => F (alcorLam (fun _ => α) γ (barG K) (G K) barLamInit hInit k ω))
    (hVarG : ∀ K : ℕ, ∀ k ∈ Finset.range (K + 1),
      ∫ ω, ‖G K k ω -
          F (alcorLam (fun _ => α) γ (barG K) (G K) barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B K k : ℝ)) :
    (fun K : ℕ =>
      Finset.inf' (Finset.range (K + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
        (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
          (inclusionOp F (alcorLam (fun _ => α) γ (barG K) (G K) barLamInit hInit k ω)) ^ 2 ∂P))
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K : ℝ)) := by
  let C0 : ℝ := ∫ ω, ‖barLamInit ω - lamStar‖ ^ 2 ∂P +
    alcorA α γ L_F * ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P
  have hA_nn : 0 ≤ alcorA α γ L_F := alcorA_nonneg hα_pos hα_lt.le
  have hQ_nn : 0 ≤ alcorQ α γ L_F := alcorQ_nonneg hα_pos hα_lt.le
  have hC0 : 0 ≤ C0 := add_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg hA_nn (MeasureTheory.integral_nonneg fun _ => sq_nonneg _))
  refine isBigO_inv_sqrt_of_isBigO_inv_sqrt_succ ?_
  refine isBigO_inv_sqrt_of_le_alcorConvRHS (L_F := L_F) (σ := σ)
    (B := fun K => Real.sqrt (K + 1 : ℝ))
    hC0 hγ hMuBar zero_le_one hA_nn hQ_nn hα_pos
    (fun K => le_rfl) (fun K => Finset.le_inf' _ _ fun _ _ =>
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (fun K => ?_)
  have hB_pos : ∀ k ∈ Finset.range (K + 1), 0 < B K k := fun k hk => by
    have hle := hB_le K k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hpos : (0 : ℝ) < (B K k : ℝ) := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hle
    exact Nat.cast_pos.mp hpos
  have hsub := alcor_subsequential_convergence ℱ hLF hγ hγLF hLip hWMVI hStar
    (fun _ _ => hα_pos) (fun _ _ => hα_lt) (fun _ _ => le_rfl) hα_lt
    zero_le_one (fun k _ => by rw [div_self hα_pos.ne']) hMuBar hB_pos
    hBarLamInit_m hBarLamInit hHInit_m hHInit (hbarG_m K) (hbarG K) (hG_m K) (hG K)
    (hCondBarG K) (hVarBarG K) (hCondG K) (hVarG K)
  have hmono := alcorConvRHS_le_of_le_B (C0 := C0) (γ := γ) (μBar := alcorMuBar ρ γ α 1 L_F)
    (αBar := 1) (L_F := L_F) (A := alcorA α γ L_F) (Q := alcorQ α γ L_F) (σ := σ)
    (α := fun _ => α) (B₁ := fun _ => Real.sqrt (K + 1 : ℝ)) (B₂ := fun k => (B K k : ℝ))
    (K := K) hγ hMuBar zero_le_one hA_nn hQ_nn (fun _ _ => hα_pos.le)
    (fun _ _ => Real.sqrt_pos.mpr (by positivity))
    (fun k hk => hB_le K k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  exact hsub.trans (by simpa [C0, alcorConvRHS_def] using hmono)

/-! ### Scenario 2: Diminishing Stepsize and Increasing Batch Size (`rem:rate`) -/

/-- Sharp upper bound for Scenario 2 of Remark `rem:rate`:
`alcorConvRHS ... =O[Filter.atTop] (fun K => Real.log (K + 2 : ℝ) / Real.sqrt (K + 1 : ℝ))`. -/
theorem alcorConvRHS_diminishing_log_sqrt_isBigO {C0 γ μBar αBar L_F A Q σ α₀ αTilde : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hα₀ : 0 < α₀) (hαTilde : 0 < αTilde) :
    (fun K : ℕ =>
      alcorConvRHS C0 γ μBar αBar L_F A Q σ (diminishingStepsize α₀ αTilde) sqrtBatch K)
      =O[Filter.atTop] (fun K : ℕ => Real.log (K + 2 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by
  let c₀ : ℝ := α₀ / Real.sqrt (1 + αTilde)
  let c₁ : ℝ := α₀ / Real.sqrt (min 1 αTilde)
  let C₂ : ℝ := 3 * α₀ ^ 2 / min 1 αTilde
  let C₀' : ℝ := C0 + Q * σ ^ 2 * C₂
  let C₁' : ℝ := 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2 * c₁
  let hlog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := (C₀' / Real.log 2 + C₁' * (1 / Real.log 2 + 1)) / (γ ^ 2 * μBar * c₀)
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun K => ?_⟩
  have hnonneg := alcorConvRHS_nonneg (L_F := L_F) (σ := σ) hC0 hγ hμ hαBar hA hQ
    (fun k => diminishingStepsize_nonneg αTilde hα₀.le k) (fun k => (sqrtBatch_pos k).le) K
  have hlogGe : Real.log 2 ≤ Real.log (K + 2 : ℝ) :=
    Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have hlogMono : Real.log (K + 1 : ℝ) ≤ Real.log (K + 2 : ℝ) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogNonneg : 0 ≤ Real.log (K + 2 : ℝ) := le_trans hlog2Pos.le hlogGe
  have hcMin : 0 < min 1 αTilde := lt_min zero_lt_one hαTilde
  have hC₀'Nonneg : 0 ≤ C₀' := by dsimp [C₀', C₂]; positivity
  have hC₁'Nonneg : 0 ≤ C₁' := by dsimp [C₁', c₁]; positivity
  have hS₁ : (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) *
      ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / sqrtBatch k ≤
        C₁' * (1 + Real.log (K + 1 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left
      (sum_diminishingStepsize_div_sqrtBatch_le hα₀.le hαTilde K)
      (by positivity : 0 ≤ 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2)
    linarith [show C₁' * (1 + Real.log (K + 1 : ℝ)) =
      (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) * (c₁ * (1 + Real.log (K + 1 : ℝ))) by
      dsimp [C₁']; ring]
  have hU₁ : 0 ≤ C₁' * (1 + Real.log (K + 1 : ℝ)) :=
    mul_nonneg hC₁'Nonneg (add_nonneg zero_le_one (Real.log_nonneg (by linarith)))
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hbd := alcorConvRHS_diminishing_bound hC0 hγ hμ hQ hα₀ hαTilde.le hU₁ hC₂_nn
    (sum_diminishingStepsize_sq_div_sqrtBatch_le α₀ hαTilde K) hS₁
  have h1 : 1 ≤ Real.log (K + 2 : ℝ) / Real.log 2 := by
    rw [← div_self hlog2Pos.ne']; exact div_le_div_of_nonneg_right hlogGe hlog2Pos.le
  have hC₀'bound : C₀' ≤ (C₀' / Real.log 2) * Real.log (K + 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hC₀'Nonneg
    linarith [show (C₀' / Real.log 2) * Real.log (K + 2 : ℝ) =
      C₀' * (Real.log (K + 2 : ℝ) / Real.log 2) by ring]
  have h1log : 1 + Real.log (K + 1 : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log (K + 2 : ℝ) := by
    have := h1
    linarith [show (1 / Real.log 2) * Real.log (K + 2 : ℝ) =
      Real.log (K + 2 : ℝ) / Real.log 2 by ring]
  have hC₁'bound := mul_le_mul_of_nonneg_left h1log hC₁'Nonneg
  have hc₀Pos : 0 < c₀ := div_pos hα₀ (Real.sqrt_pos.mpr (by linarith))
  have hnumLe : C0 + Q * σ ^ 2 * C₂ + C₁' * (1 + Real.log (K + 1 : ℝ)) ≤
      (C₀' / Real.log 2 + C₁' * (1 / Real.log 2 + 1)) * Real.log (K + 2 : ℝ) := by
    change C₀' + C₁' * (1 + Real.log (K + 1 : ℝ)) ≤ _; linarith
  have hRHSle :
      ((C0 + Q * σ ^ 2 * C₂ + C₁' * (1 + Real.log (K + 1 : ℝ))) / (γ ^ 2 * μBar * c₀)) /
          Real.sqrt (K + 1 : ℝ) ≤ C * (Real.log (K + 2 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by
    calc ((C0 + Q * σ ^ 2 * C₂ + C₁' * (1 + Real.log (K + 1 : ℝ))) / (γ ^ 2 * μBar * c₀)) /
            Real.sqrt (K + 1 : ℝ)
        = (C0 + Q * σ ^ 2 * C₂ + C₁' * (1 + Real.log (K + 1 : ℝ))) /
            (γ ^ 2 * μBar * c₀ * Real.sqrt (K + 1 : ℝ)) := by ring
      _ ≤ ((C₀' / Real.log 2 + C₁' * (1 / Real.log 2 + 1)) * Real.log (K + 2 : ℝ)) /
            (γ ^ 2 * μBar * c₀ * Real.sqrt (K + 1 : ℝ)) :=
          div_le_div_of_nonneg_right hnumLe (by positivity)
      _ = C * (Real.log (K + 2 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by dsimp [C]; ring
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  exact le_trans hbd hRHSle

/-- When `L_F = 0 ∨ σ = 0`, the linear noise term vanishes and Scenario 2 achieves the exact
`O(1 / √(K + 1))` convergence rate. -/
theorem alcorConvRHS_diminishing_sqrt_of_zero_lip_or_noise
    {C0 γ μBar αBar L_F A Q σ α₀ αTilde : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hQ : 0 ≤ Q)
    (hα₀ : 0 < α₀) (hαTilde : 0 < αTilde) (hzero : L_F = 0 ∨ σ = 0) :
    (fun K : ℕ =>
      alcorConvRHS C0 γ μBar αBar L_F A Q σ (diminishingStepsize α₀ αTilde) sqrtBatch K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by
  let c₀ : ℝ := α₀ / Real.sqrt (1 + αTilde)
  let C₂ : ℝ := 3 * α₀ ^ 2 / min 1 αTilde
  let C : ℝ := (C0 + Q * σ ^ 2 * C₂) / (γ ^ 2 * μBar * c₀)
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun K => ?_⟩
  have hzeroProd : 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2 = 0 := by
    rcases hzero with rfl | rfl <;> simp
  have hcMin : 0 < min 1 αTilde := lt_min zero_lt_one hαTilde
  have hS₁ : (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) *
      ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / sqrtBatch k ≤ 0 := by
    rw [hzeroProd, zero_mul]
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hbd := alcorConvRHS_diminishing_bound hC0 hγ hμ hQ hα₀ hαTilde.le le_rfl hC₂_nn
    (sum_diminishingStepsize_sq_div_sqrtBatch_le α₀ hαTilde K) hS₁
  have hdenPos :
      0 < γ ^ 2 * μBar * ∑ l ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde l := by
    have hge := sum_diminishingStepsize_ge hα₀.le hαTilde.le K
    have hpos : 0 < (α₀ / Real.sqrt (1 + αTilde)) * Real.sqrt (K + 1 : ℝ) :=
      mul_pos (div_pos hα₀ (Real.sqrt_pos.mpr (by linarith))) (Real.sqrt_pos.mpr (by positivity))
    exact mul_pos (by positivity) (lt_of_lt_of_le hpos hge)
  have hnonneg : 0 ≤ alcorConvRHS C0 γ μBar αBar L_F A Q σ
      (diminishingStepsize α₀ αTilde) sqrtBatch K := by
    rw [alcorConvRHS_def, alcorConvRHS_num_split, hzeroProd, zero_mul, add_zero]
    exact div_nonneg (add_nonneg hC0 (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (sqrtBatch_pos k).le))) hdenPos.le
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  calc alcorConvRHS C0 γ μBar αBar L_F A Q σ (diminishingStepsize α₀ αTilde) sqrtBatch K
      ≤ ((C0 + Q * σ ^ 2 * C₂ + 0) / (γ ^ 2 * μBar * c₀)) / Real.sqrt (K + 1 : ℝ) := hbd
    _ = C * ((1 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by dsimp [C]; ring

/-- Lower-bound counterexample for Scenario 2 of Remark `rem:rate`: whenever `L_F > 0` and `σ > 0`
(with `ᾱ, A, γ, μ̄, α₀, α̃ > 0` and `0 ≤ C0, Q`), `alcorConvRHS` grows at least as
`c · log(K + 2) / √(K + 1)` and therefore is NOT `O(1 / √(K + 1))`. -/
theorem alcorConvRHS_diminishing_not_isBigO_inv_sqrt
    {C0 γ μBar αBar L_F A Q σ α₀ αTilde : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 < αBar)
    (hL : 0 < L_F) (hA : 0 < A) (hQ : 0 ≤ Q) (hσ : 0 < σ)
    (hα₀ : 0 < α₀) (hαTilde : 0 < αTilde) :
    ¬ ((fun K : ℕ =>
      alcorConvRHS C0 γ μBar αBar L_F A Q σ (diminishingStepsize α₀ αTilde) sqrtBatch K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ))) := by
  intro hBigO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hBigO
  let c₁ : ℝ := α₀ / (2 * Real.sqrt (1 + αTilde))
  let C_up : ℝ := 2 * α₀ / Real.sqrt (min 1 αTilde)
  let c_low : ℝ := (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2 * c₁) / (γ ^ 2 * μBar * C_up)
  have hc₁Pos : 0 < c₁ := div_pos hα₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith)))
  have hCupPos : 0 < C_up :=
    div_pos (mul_pos zero_lt_two hα₀) (Real.sqrt_pos.mpr (lt_min zero_lt_one hαTilde))
  have hcLowPos : 0 < c_low := by dsimp [c_low]; positivity
  have hlow : ∀ K : ℕ, c_low * (Real.log (K + 2 : ℝ) / Real.sqrt (K + 1 : ℝ)) ≤
      alcorConvRHS C0 γ μBar αBar L_F A Q σ (diminishingStepsize α₀ αTilde) sqrtBatch K := by
    intro K
    have hdenPos :
        0 < γ ^ 2 * μBar * ∑ l ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde l := by
      have := sum_diminishingStepsize_ge hα₀.le hαTilde.le K
      have hc₀ : 0 < (α₀ / Real.sqrt (1 + αTilde)) * Real.sqrt (K + 1 : ℝ) :=
        mul_pos (div_pos hα₀ (Real.sqrt_pos.mpr (by linarith))) (Real.sqrt_pos.mpr (by positivity))
      exact mul_pos (by positivity) (lt_of_lt_of_le hc₀ this)
    have hdenLe : γ ^ 2 * μBar * ∑ l ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde l ≤
        γ ^ 2 * μBar * (C_up * Real.sqrt (K + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_diminishingStepsize_le hα₀.le hαTilde K) (by positivity)
    have hterm0 : 0 ≤ C0 + (Q * σ ^ 2) * ∑ k ∈ Finset.range (K + 1),
        (diminishingStepsize α₀ αTilde k) ^ 2 / sqrtBatch k :=
      add_nonneg hC0 (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (sqrtBatch_pos k).le))
    have hm := mul_le_mul_of_nonneg_left
      (sum_diminishingStepsize_div_sqrtBatch_ge hα₀.le hαTilde.le K)
      (by positivity : 0 ≤ 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2)
    have hnumGe : (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2 * c₁) * Real.log (K + 2 : ℝ) ≤
        C0 + (Q * σ ^ 2) * ∑ k ∈ Finset.range (K + 1),
            (diminishingStepsize α₀ αTilde k) ^ 2 / sqrtBatch k +
          (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) *
            ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / sqrtBatch k := by
      linarith
    have hnumNonneg : 0 ≤ C0 + (Q * σ ^ 2) * ∑ k ∈ Finset.range (K + 1),
          (diminishingStepsize α₀ αTilde k) ^ 2 / sqrtBatch k +
        (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) *
          ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / sqrtBatch k :=
      add_nonneg hterm0 (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
        div_nonneg (diminishingStepsize_nonneg αTilde hα₀.le k) (sqrtBatch_pos k).le))
    rw [alcorConvRHS_def, alcorConvRHS_num_split]
    calc c_low * (Real.log (K + 2 : ℝ) / Real.sqrt (K + 1 : ℝ))
        = ((2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2 * c₁) * Real.log (K + 2 : ℝ)) /
            (γ ^ 2 * μBar * (C_up * Real.sqrt (K + 1 : ℝ))) := by dsimp [c_low]; ring
      _ ≤ (C0 + (Q * σ ^ 2) * ∑ k ∈ Finset.range (K + 1),
                (diminishingStepsize α₀ αTilde k) ^ 2 / sqrtBatch k +
              (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) *
                ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / sqrtBatch k) /
            (γ ^ 2 * μBar * ∑ l ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde l) :=
          div_le_div₀ hnumNonneg hnumGe hdenPos hdenLe
  have hevLog : ∀ᶠ K : ℕ in Filter.atTop, Real.log (K + 2 : ℝ) ≤ C / c_low := by
    refine hC.mono fun K hK => ?_
    have hnonneg := alcorConvRHS_nonneg (L_F := L_F) (σ := σ) hC0 hγ hμ hαBar.le hA.le hQ
      (fun k => diminishingStepsize_nonneg αTilde hα₀.le k) (fun k => (sqrtBatch_pos k).le) K
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)] at hK
    have hsqrtPos : 0 < Real.sqrt (K + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hm := mul_le_mul_of_nonneg_right (le_trans (hlow K) hK) hsqrtPos.le
    have hne := hsqrtPos.ne'
    have hmul : c_low * Real.log (K + 2 : ℝ) ≤ C := by
      calc c_low * Real.log (K + 2 : ℝ)
          = (c_low * (Real.log (K + 2 : ℝ) / Real.sqrt (K + 1 : ℝ))) * Real.sqrt (K + 1 : ℝ) := by
              field_simp
        _ ≤ (C * ((1 : ℝ) / Real.sqrt (K + 1 : ℝ))) * Real.sqrt (K + 1 : ℝ) := hm
        _ = C := by field_simp
    exact (le_div_iff₀' hcLowPos).mpr hmul
  have htend : Filter.Tendsto (fun K : ℕ => Real.log (K + 2 : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨K, hleK, hgtK⟩ := (hevLog.and (htend (Filter.Ioi_mem_atTop (C / c_low)))).exists
  exact absurd (Set.mem_Ioi.mp hgtK) (not_lt_of_ge hleK)

/-- Repaired Scenario 2 convergence rate: for any batch size schedule `B k ≥ (1 + k)^((1 + δ) / 2)`
with `δ > 0` (such as `⌈(1 + k)^((1 + δ) / 2)⌉`), `alcorConvRHS` achieves exact
`O(1 / √(K + 1))` convergence even when `L_F > 0` and `σ > 0`. -/
theorem alcorConvRHS_diminishing_faster_batch_isBigO_of_le
    {C0 γ μBar αBar L_F A Q σ α₀ αTilde δ : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hα₀ : 0 < α₀) (hαTilde : 0 < αTilde) (hδ : 0 < δ)
    {B : ℕ → ℝ} (hB : ∀ k, powerBatch δ k ≤ B k) :
    (fun K : ℕ =>
      alcorConvRHS C0 γ μBar αBar L_F A Q σ (diminishingStepsize α₀ αTilde) B K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by
  let c₀ : ℝ := α₀ / Real.sqrt (1 + αTilde)
  let c₁ : ℝ := α₀ / Real.sqrt (min 1 αTilde)
  let M₁ : ℝ := c₁ * (1 + 2 / δ)
  let M₂ : ℝ := α₀ * M₁
  let U₁ : ℝ := 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2 * M₁
  let C : ℝ := (C0 + Q * σ ^ 2 * M₂ + U₁) / (γ ^ 2 * μBar * c₀)
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun K => ?_⟩
  have hBpos : ∀ k, 0 ≤ B k := fun k => le_trans (powerBatch_pos δ k).le (hB k)
  have hnonneg := alcorConvRHS_nonneg (L_F := L_F) (σ := σ) hC0 hγ hμ hαBar hA hQ
    (fun k => diminishingStepsize_nonneg αTilde hα₀.le k) hBpos K
  have hsum1 := sum_diminishingStepsize_div_powerBatch_le hα₀.le hαTilde hδ hB K
  have hsum2 :
      ∑ k ∈ Finset.range (K + 1), (diminishingStepsize α₀ αTilde k) ^ 2 / B k ≤ M₂ := by
    calc ∑ k ∈ Finset.range (K + 1), (diminishingStepsize α₀ αTilde k) ^ 2 / B k
        ≤ ∑ k ∈ Finset.range (K + 1), α₀ * (diminishingStepsize α₀ αTilde k / B k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hle := diminishingStepsize_le_init hα₀.le hαTilde.le k
            have hdiv : 0 ≤ diminishingStepsize α₀ αTilde k / B k :=
              div_nonneg (diminishingStepsize_nonneg αTilde hα₀.le k) (hBpos k)
            calc (diminishingStepsize α₀ αTilde k) ^ 2 / B k
                = diminishingStepsize α₀ αTilde k * (diminishingStepsize α₀ αTilde k / B k) := by
                    ring
              _ ≤ α₀ * (diminishingStepsize α₀ αTilde k / B k) :=
                    mul_le_mul_of_nonneg_right hle hdiv
      _ = α₀ * ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / B k := by
            rw [Finset.mul_sum]
      _ ≤ M₂ := mul_le_mul_of_nonneg_left hsum1 hα₀.le
  have hcMin : 0 < min 1 αTilde := lt_min zero_lt_one hαTilde
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁, c₁]; positivity
  have hS₁ : (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) *
      ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / B k ≤ U₁ := by
    have hm := mul_le_mul_of_nonneg_left hsum1
      (by positivity : 0 ≤ 2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2)
    linarith [show U₁ = (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) * M₁ by rfl]
  have hbd := alcorConvRHS_diminishing_bound hC0 hγ hμ hQ hα₀ hαTilde.le
    (by dsimp [U₁]; positivity) (mul_nonneg hα₀.le hM₁) hsum2 hS₁
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  calc alcorConvRHS C0 γ μBar αBar L_F A Q σ (diminishingStepsize α₀ αTilde) B K
      ≤ ((C0 + Q * σ ^ 2 * M₂ + U₁) / (γ ^ 2 * μBar * c₀)) / Real.sqrt (K + 1 : ℝ) := hbd
    _ = C * ((1 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by dsimp [C]; ring

/-- Repaired Scenario 2 convergence rate with `B_k = (1 + k)^((1 + δ) / 2)` (`δ > 0`):
achieves exact `O(1 / √(K + 1))` convergence. -/
theorem alcorConvRHS_diminishing_faster_batch_isBigO
    {C0 γ μBar αBar L_F A Q σ α₀ αTilde δ : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hα₀ : 0 < α₀) (hαTilde : 0 < αTilde) (hδ : 0 < δ) :
    (fun K : ℕ =>
      alcorConvRHS C0 γ μBar αBar L_F A Q σ (diminishingStepsize α₀ αTilde) (powerBatch δ) K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ)) :=
  alcorConvRHS_diminishing_faster_batch_isBigO_of_le
    hC0 hγ hμ hαBar hA hQ hα₀ hαTilde hδ (fun _ => le_rfl)

/-- Repaired Scenario 2 convergence rate with linear integer batch size `B_k = 1 + k` (`δ = 1`):
achieves exact `O(1 / √(K + 1))` convergence. -/
theorem alcorConvRHS_diminishing_linear_batch_isBigO
    {C0 γ μBar αBar L_F A Q σ α₀ αTilde : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hα₀ : 0 < α₀) (hαTilde : 0 < αTilde) :
    (fun K : ℕ =>
      alcorConvRHS C0 γ μBar αBar L_F A Q σ (diminishingStepsize α₀ αTilde)
        (fun k : ℕ => (1 + k : ℝ)) K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ)) :=
  alcorConvRHS_diminishing_faster_batch_isBigO_of_le
    hC0 hγ hμ hαBar hA hQ hα₀ hαTilde zero_lt_one (fun k => by
      rw [powerBatch_def]; norm_num)

/-- Scenario 2 sharp `O(log(K + 2) / √(K + 1))` upper bound instantiated on `alcorConvBound`. -/
theorem alcorConvBound_diminishing_log_sqrt_isBigO
    {C0 ρ γ L_F σ α₀ αTilde : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hα₀ : 0 < α₀) (hαLe : α₀ ≤ 1)
    (hαTilde : 0 < αTilde)
    (hμ : 0 < alcorMuBar ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F) :
    (fun K : ℕ =>
      alcorConvBound C0 ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F σ
        (diminishingStepsize α₀ αTilde) sqrtBatch K)
      =O[Filter.atTop] (fun K : ℕ => Real.log (K + 2 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by
  simp only [alcorConvBound_def]
  exact alcorConvRHS_diminishing_log_sqrt_isBigO (σ := σ) hC0 hγ hμ (Real.sqrt_nonneg _)
    (alcorA_nonneg hα₀ hαLe) (alcorQ_nonneg hα₀ hαLe) hα₀ hαTilde

/-- Counterexample instantiated on `alcorConvBound`: Scenario 2 fails to be `O(1 / √(K + 1))`
when `L_F > 0` and `σ > 0`. -/
theorem alcorConvBound_diminishing_not_isBigO_inv_sqrt
    {C0 ρ γ L_F σ α₀ αTilde : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hα₀ : 0 < α₀) (hαLe : α₀ ≤ 1)
    (hαTilde : 0 < αTilde) (hL : 0 < L_F) (hγL : γ * L_F ≠ 1) (hσ : 0 < σ)
    (hμ : 0 < alcorMuBar ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F) :
    ¬ ((fun K : ℕ =>
      alcorConvBound C0 ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F σ
        (diminishingStepsize α₀ αTilde) sqrtBatch K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ))) := by
  simp only [alcorConvBound_def]
  exact alcorConvRHS_diminishing_not_isBigO_inv_sqrt hC0 hγ hμ
    (Real.sqrt_pos.mpr (by linarith)) hL (alcorA_pos hα₀ hαLe hγL)
    (alcorQ_nonneg hα₀ hαLe) hσ hα₀ hαTilde

/-- Repaired Scenario 2 `O(1 / √(K + 1))` convergence rate instantiated on `alcorConvBound` with
`B_k = (1 + k)^((1 + δ) / 2)`. -/
theorem alcorConvBound_diminishing_faster_batch_isBigO
    {C0 ρ γ L_F σ α₀ αTilde δ : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hα₀ : 0 < α₀) (hαLe : α₀ ≤ 1)
    (hαTilde : 0 < αTilde) (hδ : 0 < δ)
    (hμ : 0 < alcorMuBar ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F) :
    (fun K : ℕ =>
      alcorConvBound C0 ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F σ
        (diminishingStepsize α₀ αTilde) (powerBatch δ) K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by
  simp only [alcorConvBound_def]
  exact alcorConvRHS_diminishing_faster_batch_isBigO (σ := σ) hC0 hγ hμ (Real.sqrt_nonneg _)
    (alcorA_nonneg hα₀ hαLe) (alcorQ_nonneg hα₀ hαLe) hα₀ hαTilde hδ

/-- End-to-end Scenario 2 (`rem:rate`) upper bound wired directly to
`alcor_subsequential_convergence`: for `α_k = α₀ / √(1 + α̃ k)` (`0 < α₀ < 1`, `α̃ > 0`) and
batch sizes `B k ≥ 1 + √k` (e.g. `Nat.ceil (sqrtBatch k)`),
`min_{k ≤ K} E[dist(0, T(λ^k))²] = O(log(K + 2) / √(K + 1))`. -/
theorem alcor_diminishing_sqrtBatch_convergence_log_sqrt_isBigO
    {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (ℱ : MeasureTheory.Filtration ℕ m)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Sstar : Set (EuclideanSpace ℝ (Fin N))} {lamStar : EuclideanSpace ℝ (Fin N)}
    {B : ℕ → ℕ} {α₀ αTilde γ L_F ρ σ : ℝ}
    {barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N)}
    {barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)}
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    (hWMVI : SatisfiesWMVI (inclusionOp F) Sstar ρ) (hStar : lamStar ∈ Sstar)
    (hα₀ : 0 < α₀) (hα₀_lt : α₀ < 1) (hαTilde : 0 < αTilde)
    (hMuBar : 0 < alcorMuBar ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F)
    (hB_le : ∀ k : ℕ, sqrtBatch k ≤ (B k : ℝ))
    (hBarLamInit_m : StronglyMeasurable[ℱ 0] barLamInit)
    (hBarLamInit : MeasureTheory.MemLp barLamInit 2 P)
    (hHInit_m : StronglyMeasurable[ℱ 0] hInit) (hHInit : MeasureTheory.MemLp hInit 2 P)
    (hbarG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 1)] (barG k))
    (hbarG : ∀ k, MeasureTheory.MemLp (barG k) 2 P)
    (hG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 2)] (G k))
    (hG : ∀ k, MeasureTheory.MemLp (G k) 2 P)
    (hCondBarG : ∀ k : ℕ,
      MeasureTheory.condExp (ℱ (2 * k)) P (barG k) =ᵐ[P]
        fun ω => F (alcorBarLam (diminishingStepsize α₀ αTilde) γ barG G barLamInit hInit k ω))
    (hVarBarG : ∀ k : ℕ,
      ∫ ω, ‖barG k ω -
          F (alcorBarLam (diminishingStepsize α₀ αTilde) γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B k : ℝ))
    (hCondG : ∀ k : ℕ,
      MeasureTheory.condExp (ℱ (2 * k + 1)) P (G k) =ᵐ[P]
        fun ω => F (alcorLam (diminishingStepsize α₀ αTilde) γ barG G barLamInit hInit k ω))
    (hVarG : ∀ k : ℕ,
      ∫ ω, ‖G k ω -
          F (alcorLam (diminishingStepsize α₀ αTilde) γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B k : ℝ)) :
    (fun K : ℕ =>
      Finset.inf' (Finset.range (K + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
        (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
          (inclusionOp F
            (alcorLam (diminishingStepsize α₀ αTilde) γ barG G barLamInit hInit k ω)) ^ 2 ∂P))
      =O[Filter.atTop] (fun K : ℕ => Real.log (K + 2 : ℝ) / Real.sqrt (K + 1 : ℝ)) := by
  let α : ℕ → ℝ := diminishingStepsize α₀ αTilde
  let αBar : ℝ := Real.sqrt (1 + αTilde)
  let C0 : ℝ := ∫ ω, ‖barLamInit ω - lamStar‖ ^ 2 ∂P +
    alcorA α₀ γ L_F * ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P
  have hA_nn : 0 ≤ alcorA α₀ γ L_F := alcorA_nonneg hα₀ hα₀_lt.le
  have hQ_nn : 0 ≤ alcorQ α₀ γ L_F := alcorQ_nonneg hα₀ hα₀_lt.le
  have hC0 : 0 ≤ C0 := add_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg hA_nn (MeasureTheory.integral_nonneg fun _ => sq_nonneg _))
  refine Asymptotics.IsBigO.trans ?_
    (alcorConvBound_diminishing_log_sqrt_isBigO (σ := σ) hC0 hγ hα₀ hα₀_lt.le hαTilde hMuBar)
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun K => ?_⟩
  have hB_pos : ∀ k ∈ Finset.range (K + 1), 0 < B k := fun k _ =>
    Nat.cast_pos.mp (lt_of_lt_of_le (sqrtBatch_pos k) (hB_le k))
  have hsub := alcor_subsequential_convergence ℱ hLF hγ hγLF hLip hWMVI hStar
    (fun k _ => diminishingStepsize_pos hα₀ hαTilde.le k)
    (fun k _ => lt_of_le_of_lt (diminishingStepsize_le_init hα₀.le hαTilde.le k) hα₀_lt)
    (fun k _ => diminishingStepsize_le_init hα₀.le hαTilde.le k) hα₀_lt
    (Real.sqrt_nonneg _) (fun k _ => diminishingStepsize_ratio_le hα₀ hαTilde.le k)
    hMuBar hB_pos hBarLamInit_m hBarLamInit hHInit_m hHInit hbarG_m hbarG hG_m hG
    (fun k _ => hCondBarG k) (fun k _ => hVarBarG k) (fun k _ => hCondG k) (fun k _ => hVarG k)
  have hmono := alcorConvRHS_le_of_le_B (C0 := C0) (γ := γ) (μBar := alcorMuBar ρ γ α₀ αBar L_F)
    (αBar := αBar) (L_F := L_F) (A := alcorA α₀ γ L_F) (Q := alcorQ α₀ γ L_F) (σ := σ)
    (α := α) (B₁ := sqrtBatch) (B₂ := fun k => (B k : ℝ)) (K := K) hγ hMuBar
    (Real.sqrt_nonneg _) hA_nn hQ_nn (fun k _ => diminishingStepsize_nonneg αTilde hα₀.le k)
    (fun k _ => sqrtBatch_pos k) (fun k _ => hB_le k)
  have hnonneg : 0 ≤ Finset.inf' (Finset.range (K + 1))
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
      (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
        (inclusionOp F (alcorLam α γ barG G barLamInit hInit k ω)) ^ 2 ∂P) :=
    Finset.le_inf' _ _ fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hrhs_nn : 0 ≤ alcorConvBound C0 ρ γ α₀ αBar L_F σ α sqrtBatch K := by
    rw [alcorConvBound_def]
    exact alcorConvRHS_nonneg hC0 hγ hMuBar (Real.sqrt_nonneg _) hA_nn hQ_nn
      (fun k => diminishingStepsize_nonneg αTilde hα₀.le k) (fun k => (sqrtBatch_pos k).le) K
  rw [one_mul, Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs_nn]
  exact hsub.trans (by simpa [C0, α, αBar, alcorConvBound_def, alcorConvRHS_def] using hmono)

/-- End-to-end repaired Scenario 2 (`rem:rate`) convergence rate wired directly to
`alcor_subsequential_convergence`: for `α_k = α₀ / √(1 + α̃ k)` (`0 < α₀ < 1`, `α̃ > 0`) and
batch sizes `B k ≥ (1 + k)^((1 + δ) / 2)` (`δ > 0`),
`min_{k ≤ K} E[dist(0, T(λ^k))²] = O(1 / √K)`. -/
theorem alcor_diminishing_powerBatch_convergence_isBigO
    {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (ℱ : MeasureTheory.Filtration ℕ m)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Sstar : Set (EuclideanSpace ℝ (Fin N))} {lamStar : EuclideanSpace ℝ (Fin N)}
    {B : ℕ → ℕ} {α₀ αTilde δ γ L_F ρ σ : ℝ}
    {barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N)}
    {barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)}
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    (hWMVI : SatisfiesWMVI (inclusionOp F) Sstar ρ) (hStar : lamStar ∈ Sstar)
    (hα₀ : 0 < α₀) (hα₀_lt : α₀ < 1) (hαTilde : 0 < αTilde) (hδ : 0 < δ)
    (hMuBar : 0 < alcorMuBar ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F)
    (hB_le : ∀ k : ℕ, powerBatch δ k ≤ (B k : ℝ))
    (hBarLamInit_m : StronglyMeasurable[ℱ 0] barLamInit)
    (hBarLamInit : MeasureTheory.MemLp barLamInit 2 P)
    (hHInit_m : StronglyMeasurable[ℱ 0] hInit) (hHInit : MeasureTheory.MemLp hInit 2 P)
    (hbarG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 1)] (barG k))
    (hbarG : ∀ k, MeasureTheory.MemLp (barG k) 2 P)
    (hG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 2)] (G k))
    (hG : ∀ k, MeasureTheory.MemLp (G k) 2 P)
    (hCondBarG : ∀ k : ℕ,
      MeasureTheory.condExp (ℱ (2 * k)) P (barG k) =ᵐ[P]
        fun ω => F (alcorBarLam (diminishingStepsize α₀ αTilde) γ barG G barLamInit hInit k ω))
    (hVarBarG : ∀ k : ℕ,
      ∫ ω, ‖barG k ω -
          F (alcorBarLam (diminishingStepsize α₀ αTilde) γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B k : ℝ))
    (hCondG : ∀ k : ℕ,
      MeasureTheory.condExp (ℱ (2 * k + 1)) P (G k) =ᵐ[P]
        fun ω => F (alcorLam (diminishingStepsize α₀ αTilde) γ barG G barLamInit hInit k ω))
    (hVarG : ∀ k : ℕ,
      ∫ ω, ‖G k ω -
          F (alcorLam (diminishingStepsize α₀ αTilde) γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B k : ℝ)) :
    (fun K : ℕ =>
      Finset.inf' (Finset.range (K + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
        (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
          (inclusionOp F
            (alcorLam (diminishingStepsize α₀ αTilde) γ barG G barLamInit hInit k ω)) ^ 2 ∂P))
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K : ℝ)) := by
  let α : ℕ → ℝ := diminishingStepsize α₀ αTilde
  let αBar : ℝ := Real.sqrt (1 + αTilde)
  let C0 : ℝ := ∫ ω, ‖barLamInit ω - lamStar‖ ^ 2 ∂P +
    alcorA α₀ γ L_F * ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P
  have hA_nn : 0 ≤ alcorA α₀ γ L_F := alcorA_nonneg hα₀ hα₀_lt.le
  have hQ_nn : 0 ≤ alcorQ α₀ γ L_F := alcorQ_nonneg hα₀ hα₀_lt.le
  have hC0 : 0 ≤ C0 := add_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg hA_nn (MeasureTheory.integral_nonneg fun _ => sq_nonneg _))
  refine isBigO_inv_sqrt_of_isBigO_inv_sqrt_succ ?_
  refine Asymptotics.IsBigO.trans ?_
    (alcorConvBound_diminishing_faster_batch_isBigO (σ := σ) hC0 hγ hα₀ hα₀_lt.le hαTilde hδ
      hMuBar)
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun K => ?_⟩
  have hB_pos : ∀ k ∈ Finset.range (K + 1), 0 < B k := fun k _ =>
    Nat.cast_pos.mp (lt_of_lt_of_le (powerBatch_pos δ k) (hB_le k))
  have hsub := alcor_subsequential_convergence ℱ hLF hγ hγLF hLip hWMVI hStar
    (fun k _ => diminishingStepsize_pos hα₀ hαTilde.le k)
    (fun k _ => lt_of_le_of_lt (diminishingStepsize_le_init hα₀.le hαTilde.le k) hα₀_lt)
    (fun k _ => diminishingStepsize_le_init hα₀.le hαTilde.le k) hα₀_lt
    (Real.sqrt_nonneg _) (fun k _ => diminishingStepsize_ratio_le hα₀ hαTilde.le k)
    hMuBar hB_pos hBarLamInit_m hBarLamInit hHInit_m hHInit hbarG_m hbarG hG_m hG
    (fun k _ => hCondBarG k) (fun k _ => hVarBarG k) (fun k _ => hCondG k) (fun k _ => hVarG k)
  have hmono := alcorConvRHS_le_of_le_B (C0 := C0) (γ := γ) (μBar := alcorMuBar ρ γ α₀ αBar L_F)
    (αBar := αBar) (L_F := L_F) (A := alcorA α₀ γ L_F) (Q := alcorQ α₀ γ L_F) (σ := σ)
    (α := α) (B₁ := powerBatch δ) (B₂ := fun k => (B k : ℝ)) (K := K) hγ hMuBar
    (Real.sqrt_nonneg _) hA_nn hQ_nn (fun k _ => diminishingStepsize_nonneg αTilde hα₀.le k)
    (fun k _ => powerBatch_pos δ k) (fun k _ => hB_le k)
  have hnonneg : 0 ≤ Finset.inf' (Finset.range (K + 1))
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
      (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
        (inclusionOp F (alcorLam α γ barG G barLamInit hInit k ω)) ^ 2 ∂P) :=
    Finset.le_inf' _ _ fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hrhs_nn : 0 ≤ alcorConvBound C0 ρ γ α₀ αBar L_F σ α (powerBatch δ) K := by
    rw [alcorConvBound_def]
    exact alcorConvRHS_nonneg hC0 hγ hMuBar (Real.sqrt_nonneg _) hA_nn hQ_nn
      (fun k => diminishingStepsize_nonneg αTilde hα₀.le k) (fun k => (powerBatch_pos δ k).le) K
  rw [one_mul, Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs_nn]
  exact hsub.trans (by simpa [C0, α, αBar, alcorConvBound_def, alcorConvRHS_def] using hmono)

end

end Papers.arxiv_2311_04600
