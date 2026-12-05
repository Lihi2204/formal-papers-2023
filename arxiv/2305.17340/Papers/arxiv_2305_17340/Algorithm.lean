module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Convex-Concave Saddle-Point Problems", arXiv:2305.17340,
   https://arxiv.org/abs/2305.17340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2305_17340.Defs

import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

/-!
# Alternating Proximity Mapping Method and General Inequalities (`arXiv:2305.17340`, Section 3)

This module formalizes Section 3 of Hui Ouyang's *Alternating Proximity Mapping Method for
Convex-Concave Saddle-Point Problems* (`arXiv:2305.17340`): extrapolated iterates `apmmYBar` and
`apmmXBar`, ergodic averages `apmmAvg`, the alternating proximity mapping method `IsApmmSeq`,
existence, membership preservation, extremal and variational characterizations, single-step
bounds, averaged inequalities, and the six-term bilinear telescoping identity.

## Main declarations

* `apmmYBar`, `apmmXBar`, `apmmXBar_eq_add_shiftPrev`, `apmmAvg`, `apmmAvg_mem_convex`.
* `IsApmmSeq`, `exists_isApmmSeq`, `IsApmmSeq.mem_left`, `IsApmmSeq.mem_right`,
  `isApmmSeq_iff_isMaxOn_isMinOn`, `isApmmSeq_iff_variational`.
* `IsApmmSeq.variational_y`, `IsApmmSeq.variational_x`, `IsApmmSeq.norm_sq_le_y`,
  `IsApmmSeq.norm_sq_le_x`.
* `apmmAvg_sub_sum_le_y_of_norm_le`, `apmmAvg_neg_add_sum_le_x_of_norm_le`,
  `apmmAvg_sub_le_of_norm_le`, `IsApmmSeq.apmmAvg_sub_sum_le_y`,
  `IsApmmSeq.apmmAvg_neg_add_sum_le_x`, `IsApmmSeq.apmmAvg_sub_le`.
* `IsApmmSeq.apmmAvg_self_sum_le_y`, `IsApmmSeq.apmmAvg_self_sum_le_x`,
  `IsApmmSeq.isSaddlePoint_sub_sum_le_y`, `IsApmmSeq.isSaddlePoint_neg_add_sum_le_x`,
  `sum_isSaddlePoint_le_of_norm_le`, `IsApmmSeq.sum_isSaddlePoint_le`.
* `apmmAvg_sub_isSaddlePoint_le_of_norm_le`, `IsApmmSeq.apmmAvg_sub_isSaddlePoint_le`,
  `isSaddlePoint_sub_apmmAvg_le_of_norm_le`, `IsApmmSeq.isSaddlePoint_sub_apmmAvg_le`.
* `fBilinear_six_term_eq`, `bilinear_six_term_eq`.

## Source correspondence

* `ccspp_proximity.tex`: `\label{eq:PPalgorithm:1}`, `\label{lemma:fKuv}`.

## Formalization Notes

* `\label{fact:proxsubdiff}` (`ccspp_proximity.tex:793-803`) is repaired in `Defs.lean`;
  correspondingly, `isApmmSeq_iff_isMaxOn_isMinOn` and `isApmmSeq_iff_variational` retain
  `ySeq (k + 1) ∈ Y` and `xSeq (k + 1) ∈ X`.
-/

public section

open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17340

open Finset

/-! ### Extrapolated sequences and Cesàro averages -/

section ExtrapolationAndAverages

/-- Dual extrapolated sequence `\bar{y}^k`:
`\bar{y}^0 = y^0` and `\bar{y}^{k+1} = y^{k+1} + \beta_k (y^{k+1} - y^k)`. -/
def apmmYBar {H₂ : Type*} [AddCommGroup H₂] [Module ℝ H₂]
    (ySeq : ℕ → H₂) (β : ℕ → ℝ) (k : ℕ) : H₂ :=
  Nat.casesOn k (ySeq 0) (fun i ↦ ySeq (i + 1) + β i • (ySeq (i + 1) - ySeq i))

/-- Definitional unfolding of `apmmYBar`. -/
theorem apmmYBar_def {H₂ : Type*} [AddCommGroup H₂] [Module ℝ H₂] (ySeq : ℕ → H₂) (β : ℕ → ℝ) :
    apmmYBar ySeq β = fun k ↦
      Nat.casesOn k (ySeq 0) (fun i ↦ ySeq (i + 1) + β i • (ySeq (i + 1) - ySeq i)) := (rfl)

/-- Base case `apmmYBar ySeq β 0 = ySeq 0`. -/
@[simp, grind =]
theorem apmmYBar_zero {H₂ : Type*} [AddCommGroup H₂] [Module ℝ H₂] (ySeq : ℕ → H₂) (β : ℕ → ℝ) :
    apmmYBar ySeq β 0 = ySeq 0 := (rfl)

/-- Recursive step `apmmYBar ySeq β (k + 1) = ySeq (k + 1) + β k • (ySeq (k + 1) - ySeq k)`. -/
@[simp, grind =]
theorem apmmYBar_succ {H₂ : Type*} [AddCommGroup H₂] [Module ℝ H₂]
    (ySeq : ℕ → H₂) (β : ℕ → ℝ) (k : ℕ) :
    apmmYBar ySeq β (k + 1) = ySeq (k + 1) + β k • (ySeq (k + 1) - ySeq k) := (rfl)

/-- Primal extrapolated sequence `\bar{x}^k`:
`\bar{x}^0 = x^0` and `\bar{x}^{k+1} = x^{k+1} + \alpha_k (x^{k+1} - x^k)`. -/
def apmmXBar {H₁ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    (xSeq : ℕ → H₁) (α : ℤ → ℝ) (k : ℕ) : H₁ :=
  Nat.casesOn k (xSeq 0) (fun i ↦ xSeq (i + 1) + α (i : ℤ) • (xSeq (i + 1) - xSeq i))

/-- Definitional unfolding of `apmmXBar`. -/
theorem apmmXBar_def {H₁ : Type*} [AddCommGroup H₁] [Module ℝ H₁] (xSeq : ℕ → H₁) (α : ℤ → ℝ) :
    apmmXBar xSeq α = fun k ↦
      Nat.casesOn k (xSeq 0) (fun i ↦ xSeq (i + 1) + α (i : ℤ) • (xSeq (i + 1) - xSeq i)) := (rfl)

/-- Base case `apmmXBar xSeq α 0 = xSeq 0`. -/
@[simp, grind =]
theorem apmmXBar_zero {H₁ : Type*} [AddCommGroup H₁] [Module ℝ H₁] (xSeq : ℕ → H₁) (α : ℤ → ℝ) :
    apmmXBar xSeq α 0 = xSeq 0 := (rfl)

/-- Recursive step `apmmXBar xSeq α (k + 1) = xSeq (k + 1) + α k • (xSeq (k + 1) - xSeq k)`. -/
@[simp, grind =]
theorem apmmXBar_succ {H₁ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    (xSeq : ℕ → H₁) (α : ℤ → ℝ) (k : ℕ) :
    apmmXBar xSeq α (k + 1) = xSeq (k + 1) + α (k : ℤ) • (xSeq (k + 1) - xSeq k) := (rfl)

/-- Unified `shiftPrev` identity `\bar{x}^i = x^i + \alpha_{i-1} (x^i - x^{i-1})` for all
`i : ℕ`, using `x^{-1} = x^0` (`shiftPrev xSeq 0 = xSeq 0`). -/
theorem apmmXBar_eq_add_shiftPrev {H₁ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    (xSeq : ℕ → H₁) (α : ℤ → ℝ) (i : ℕ) :
    apmmXBar xSeq α i = xSeq i + α ((i : ℤ) - 1) • (xSeq i - shiftPrev xSeq i) := by
  cases i with
  | zero => simp [shiftPrev_zero]
  | succ k => simp [shiftPrev_succ, Nat.cast_add]

/-- Cesàro average `\frac{1}{k + 1} \sum_{i = 0}^{k} s(i + 1)`. -/
noncomputable def apmmAvg {H : Type*} [AddCommMonoid H] [Module ℝ H] (s : ℕ → H) (k : ℕ) : H :=
  ((k : ℝ) + 1)⁻¹ • ∑ i ∈ range (k + 1), s (i + 1)

/-- Definitional unfolding of `apmmAvg`. -/
theorem apmmAvg_def {H : Type*} [AddCommMonoid H] [Module ℝ H] (s : ℕ → H) :
    apmmAvg s = fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • ∑ i ∈ range (k + 1), s (i + 1) := (rfl)

/-- Pointwise evaluation formula for `apmmAvg`. -/
@[simp, grind =]
theorem apmmAvg_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] (s : ℕ → H) (k : ℕ) :
    apmmAvg s k = ((k : ℝ) + 1)⁻¹ • ∑ i ∈ range (k + 1), s (i + 1) := (rfl)

/-- Indexed `1 .. k + 1` sum representation of `apmmAvg`. -/
theorem apmmAvg_eq_sum_Icc {H : Type*} [AddCommMonoid H] [Module ℝ H] (s : ℕ → H) (k : ℕ) :
    apmmAvg s k = ((k : ℝ) + 1)⁻¹ • ∑ i ∈ Icc 1 (k + 1), s i := by
  have hIcc : Icc 1 (k + 1) = Ico 1 (k + 2) := by ext i; simp [Nat.lt_succ_iff]
  rw [apmmAvg_apply, hIcc, sum_Ico_eq_sum_range]
  simp [add_comm]

private lemma apmm_inv_sum_one (k : ℕ) : ∑ _i ∈ range (k + 1), ((k : ℝ) + 1)⁻¹ = 1 := by
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

/-- Convexity preservation for `apmmAvg`: if `∀ i, s i ∈ C` and `C` is convex, then
`apmmAvg s k ∈ C`. -/
theorem apmmAvg_mem_convex {H : Type*} [AddCommGroup H] [Module ℝ H]
    {s : ℕ → H} {C : Set H} (hs : ∀ i, s i ∈ C) (hC : Convex ℝ C) (k : ℕ) :
    apmmAvg s k ∈ C := by
  rw [apmmAvg_apply, smul_sum]
  exact hC.sum_mem (fun _ _ ↦ by positivity) (apmm_inv_sum_one k) (fun i _ ↦ hs (i + 1))

end ExtrapolationAndAverages

/-! ### APMM sequence predicate, existence, membership, and characterizations -/

section ApmmScheme

/-- Alternating proximity mapping method (APMM) iterate sequence predicate: starting from
`(x^0, y^0) ∈ X × Y`, `y^{k+1}` is the proximal step on `-f(\bar{x}^k, \cdot) + \iota_Y` at
`y^k` with step `\sigma_k`, and `x^{k+1}` is the proximal step on `f(\cdot, \bar{y}^{k+1}) +
\iota_X` at `x^k` with step `\tau_k`. -/
def IsApmmSeq {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [Module ℝ H₁]
    [NormedAddCommGroup H₂] [Module ℝ H₂] (f : H₁ → H₂ → ℝ) (X : Set H₁) (Y : Set H₂)
    (τ σ : ℕ → ℝ≥0) (α : ℤ → ℝ) (β : ℕ → ℝ) (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) : Prop :=
  xSeq 0 ∈ X ∧ ySeq 0 ∈ Y ∧ ∀ k : ℕ,
    ySeq (k + 1) = VariationalAnalysis.proximalOp
      (constrainedReal Y (fun y ↦ -f (apmmXBar xSeq α k) y)) (σ k) (ySeq k) ∧
    xSeq (k + 1) = VariationalAnalysis.proximalOp
      (constrainedReal X (fun x ↦ f x (apmmYBar ySeq β (k + 1)))) (τ k) (xSeq k)

/-- Definitional characterization of `IsApmmSeq`. -/
theorem isApmmSeq_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [Module ℝ H₁]
    [NormedAddCommGroup H₂] [Module ℝ H₂] (f : H₁ → H₂ → ℝ) (X : Set H₁) (Y : Set H₂)
    (τ σ : ℕ → ℝ≥0) (α : ℤ → ℝ) (β : ℕ → ℝ) (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) :
    IsApmmSeq f X Y τ σ α β xSeq ySeq ↔ xSeq 0 ∈ X ∧ ySeq 0 ∈ Y ∧ ∀ k : ℕ,
      ySeq (k + 1) = VariationalAnalysis.proximalOp
        (constrainedReal Y (fun y ↦ -f (apmmXBar xSeq α k) y)) (σ k) (ySeq k) ∧
      xSeq (k + 1) = VariationalAnalysis.proximalOp
        (constrainedReal X (fun x ↦ f x (apmmYBar ySeq β (k + 1)))) (τ k) (xSeq k) := Iff.rfl

/-- Logical equivalence unfolding `IsApmmSeq`. -/
@[simp, grind =]
theorem isApmmSeq_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [Module ℝ H₁]
    [NormedAddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
    {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ} {xSeq : ℕ → H₁} {ySeq : ℕ → H₂} :
    IsApmmSeq f X Y τ σ α β xSeq ySeq ↔ xSeq 0 ∈ X ∧ ySeq 0 ∈ Y ∧ ∀ k : ℕ,
      ySeq (k + 1) = VariationalAnalysis.proximalOp
        (constrainedReal Y (fun y ↦ -f (apmmXBar xSeq α k) y)) (σ k) (ySeq k) ∧
      xSeq (k + 1) = VariationalAnalysis.proximalOp
        (constrainedReal X (fun x ↦ f x (apmmYBar ySeq β (k + 1)))) (τ k) (xSeq k) := Iff.rfl

/-- Existence of an APMM sequence `(xSeq, ySeq)` starting at any `(x₀, y₀) ∈ X × Y`. -/
theorem exists_isApmmSeq {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [Module ℝ H₁]
    [NormedAddCommGroup H₂] [Module ℝ H₂] (f : H₁ → H₂ → ℝ) (X : Set H₁) (Y : Set H₂)
    (τ σ : ℕ → ℝ≥0) (α : ℤ → ℝ) (β : ℕ → ℝ)
    {x₀ : H₁} {y₀ : H₂} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) :
    ∃ xSeq ySeq, xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ IsApmmSeq f X Y τ σ α β xSeq ySeq := by
  let step : ℕ → (H₁ × H₁) × (H₂ × H₂) → (H₁ × H₁) × (H₂ × H₂) := fun k st ↦
    let yNext := VariationalAnalysis.proximalOp
      (constrainedReal Y (fun v ↦ -f st.1.2 v)) (σ k) st.2.1
    let yBarNext := yNext + β k • (yNext - st.2.1)
    let xNext := VariationalAnalysis.proximalOp
      (constrainedReal X (fun u ↦ f u yBarNext)) (τ k) st.1.1
    ((xNext, xNext + α (k : ℤ) • (xNext - st.1.1)), (yNext, yBarNext))
  let z : ℕ → (H₁ × H₁) × (H₂ × H₂) := Nat.rec ((x₀, x₀), (y₀, y₀)) step
  let xSeq : ℕ → H₁ := fun k ↦ (z k).1.1
  let ySeq : ℕ → H₂ := fun k ↦ (z k).2.1
  have hbar : ∀ k, (z k).1.2 = apmmXBar xSeq α k ∧ (z k).2.2 = apmmYBar ySeq β k := fun k ↦ by
    cases k with
    | zero => exact ⟨(apmmXBar_zero xSeq α).symm, (apmmYBar_zero ySeq β).symm⟩
    | succ m => exact ⟨(apmmXBar_succ xSeq α m).symm, (apmmYBar_succ ySeq β m).symm⟩
  refine ⟨xSeq, ySeq, rfl, rfl, isApmmSeq_iff.mpr ⟨hx₀, hy₀, fun k ↦ ⟨?_, ?_⟩⟩⟩
  · have hxbar := (hbar k).1
    change (step k (z k)).2.1 = _; dsimp only [step]; rw [hxbar]
  · have hybar := (hbar (k + 1)).2
    have hybar' : (z (k + 1)).2.2 =
        VariationalAnalysis.proximalOp (constrainedReal Y (fun v ↦ -f (z k).1.2 v)) (σ k)
          (z k).2.1 + β k • (VariationalAnalysis.proximalOp
            (constrainedReal Y (fun v ↦ -f (z k).1.2 v)) (σ k) (z k).2.1 - (z k).2.1) := rfl
    change (step k (z k)).1.1 = _; dsimp only [step]; rw [← hybar', hybar]

private lemma proximalOp_constrainedReal_mem_of_mem {H : Type*} [NormedAddCommGroup H]
    {X : Set H} {u : H → ℝ} {τ : ℝ≥0} {x : H} (hx : x ∈ X) :
    VariationalAnalysis.proximalOp (constrainedReal X u) τ x ∈ X := by
  by_cases hne : (TauCeti.moreauYosidaResolvent (constrainedReal X u) τ x).Nonempty
  · have hle := TauCeti.apply_le_of_mem_moreauYosidaResolvent
      (VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent_of_nonempty hne)
    by_contra hnot
    rw [constrainedReal_of_notMem u hnot, constrainedReal_of_mem u hx, top_le_iff] at hle
    exact EReal.coe_ne_top (u x) hle
  · rw [VariationalAnalysis.proximalOp_def]; classical simpa only [hne, ↓reduceDIte] using hx

/-- Every primal iterate `xSeq k` of an APMM sequence remains in `X`. -/
theorem IsApmmSeq.mem_left {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [Module ℝ H₁]
    [NormedAddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
    {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ} {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hseq : IsApmmSeq f X Y τ σ α β xSeq ySeq) (k : ℕ) : xSeq k ∈ X := by
  induction k with
  | zero => exact hseq.1
  | succ m ih => rw [(hseq.2.2 m).2]; exact proximalOp_constrainedReal_mem_of_mem ih

/-- Every dual iterate `ySeq k` of an APMM sequence remains in `Y`. -/
theorem IsApmmSeq.mem_right {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [Module ℝ H₁]
    [NormedAddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
    {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ} {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hseq : IsApmmSeq f X Y τ σ α β xSeq ySeq) (k : ℕ) : ySeq k ∈ Y := by
  induction k with
  | zero => exact hseq.2.1
  | succ m ih => rw [(hseq.2.2 m).1]; exact proximalOp_constrainedReal_mem_of_mem ih

section HilbertCharacterization

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {f : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
  {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ} {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}

/-- Equivalence between `IsApmmSeq` and constrained quadratic
argmax/argmin optimality (`IsMaxOn` on `Y` and `IsMinOn` on `X`). -/
theorem isApmmSeq_iff_isMaxOn_isMinOn
    (hX_closed : IsClosed X) (hY_closed : IsClosed Y)
    (hf_x : ∀ y : H₂, ConvexOn ℝ X (fun x ↦ f x y) ∧ LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hf_y : ∀ x : H₁, ConcaveOn ℝ Y (fun y ↦ f x y) ∧ LowerSemicontinuousOn (fun y ↦ -f x y) Y)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k) :
    IsApmmSeq f X Y τ σ α β xSeq ySeq ↔ xSeq 0 ∈ X ∧ ySeq 0 ∈ Y ∧ ∀ k : ℕ,
      ySeq (k + 1) ∈ Y ∧ IsMaxOn
        (fun y ↦ f (apmmXBar xSeq α k) y - ‖y - ySeq k‖ ^ 2 / (2 * (σ k : ℝ))) Y (ySeq (k + 1)) ∧
      xSeq (k + 1) ∈ X ∧ IsMinOn
        (fun x ↦ f x (apmmYBar ySeq β (k + 1)) + ‖x - xSeq k‖ ^ 2 / (2 * (τ k : ℝ)))
        X (xSeq (k + 1)) := by
  rw [isApmmSeq_iff]
  refine ⟨fun ⟨hx0, hy0, hstep⟩ ↦ ⟨hx0, hy0, fun k ↦ ?_⟩,
    fun ⟨hx0, hy0, hstep⟩ ↦ ⟨hx0, hy0, fun k ↦ ?_⟩⟩
  · have hymin := (eq_proximalOp_constrainedReal_iff_isMinOn ⟨ySeq 0, hy0⟩ hY_closed
      (hf_y (apmmXBar xSeq α k)).1.neg (hf_y (apmmXBar xSeq α k)).2 (hσ k)
      (ySeq k) (ySeq (k + 1))).mp (hstep k).1
    have hxmin := (eq_proximalOp_constrainedReal_iff_isMinOn ⟨xSeq 0, hx0⟩ hX_closed
      (hf_x (apmmYBar ySeq β (k + 1))).1 (hf_x (apmmYBar ySeq β (k + 1))).2 (hτ k)
      (xSeq k) (xSeq (k + 1))).mp (hstep k).2
    refine ⟨hymin.1, isMaxOn_iff.mpr fun y hy ↦ ?_, hxmin⟩
    have hle := isMinOn_iff.mp hymin.2 y hy; simp only [Pi.neg_apply] at hle; linarith
  · obtain ⟨hy_mem, hymax, hx_mem, hxmin⟩ := hstep k
    refine ⟨(eq_proximalOp_constrainedReal_iff_isMinOn ⟨ySeq 0, hy0⟩ hY_closed
        (hf_y (apmmXBar xSeq α k)).1.neg (hf_y (apmmXBar xSeq α k)).2 (hσ k)
        (ySeq k) (ySeq (k + 1))).mpr ⟨hy_mem, isMinOn_iff.mpr fun y hy ↦ ?_⟩,
      (eq_proximalOp_constrainedReal_iff_isMinOn ⟨xSeq 0, hx0⟩ hX_closed
        (hf_x (apmmYBar ySeq β (k + 1))).1 (hf_x (apmmYBar ySeq β (k + 1))).2 (hτ k)
        (xSeq k) (xSeq (k + 1))).mpr ⟨hx_mem, hxmin⟩⟩
    have hle := isMaxOn_iff.mp hymax y hy; simp only [Pi.neg_apply]; linarith

/-- Variational subdifferential characterization of `IsApmmSeq`,
combining `\label{eq:PPalgorithm:2:x}`, and iterate membership. -/
theorem isApmmSeq_iff_variational
    (hX_closed : IsClosed X) (hY_closed : IsClosed Y)
    (hf_x : ∀ y : H₂, ConvexOn ℝ X (fun x ↦ f x y) ∧ LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hf_y : ∀ x : H₁, ConcaveOn ℝ Y (fun y ↦ f x y) ∧ LowerSemicontinuousOn (fun y ↦ -f x y) Y)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k) :
    IsApmmSeq f X Y τ σ α β xSeq ySeq ↔ xSeq 0 ∈ X ∧ ySeq 0 ∈ Y ∧ ∀ k : ℕ,
      ySeq (k + 1) ∈ Y ∧ (∀ y ∈ Y,
        ⟪(σ k : ℝ)⁻¹ • (ySeq k - ySeq (k + 1)), y - ySeq (k + 1)⟫_ℝ -
          f (apmmXBar xSeq α k) (ySeq (k + 1)) ≤ -f (apmmXBar xSeq α k) y) ∧
      xSeq (k + 1) ∈ X ∧ (∀ x ∈ X,
        ⟪(τ k : ℝ)⁻¹ • (xSeq k - xSeq (k + 1)), x - xSeq (k + 1)⟫_ℝ +
          f (xSeq (k + 1)) (apmmYBar ySeq β (k + 1)) ≤ f x (apmmYBar ySeq β (k + 1))) := by
  rw [isApmmSeq_iff]
  refine ⟨fun ⟨hx0, hy0, hstep⟩ ↦ ⟨hx0, hy0, fun k ↦ ?_⟩,
    fun ⟨hx0, hy0, hstep⟩ ↦ ⟨hx0, hy0, fun k ↦ ?_⟩⟩
  · have hyvar := (eq_proximalOp_constrainedReal_iff ⟨ySeq 0, hy0⟩ hY_closed
      (hf_y (apmmXBar xSeq α k)).1.neg (hf_y (apmmXBar xSeq α k)).2 (hσ k)
      (ySeq k) (ySeq (k + 1))).mp (hstep k).1
    have hxvar := (eq_proximalOp_constrainedReal_iff ⟨xSeq 0, hx0⟩ hX_closed
      (hf_x (apmmYBar ySeq β (k + 1))).1 (hf_x (apmmYBar ySeq β (k + 1))).2 (hτ k)
      (xSeq k) (xSeq (k + 1))).mp (hstep k).2
    refine ⟨hyvar.1, fun y hy ↦ ?_, hxvar⟩
    have hle := hyvar.2 y hy; simp only [Pi.neg_apply] at hle; linarith
  · obtain ⟨hy_mem, hyvar, hx_mem, hxvar⟩ := hstep k
    refine ⟨(eq_proximalOp_constrainedReal_iff ⟨ySeq 0, hy0⟩ hY_closed
        (hf_y (apmmXBar xSeq α k)).1.neg (hf_y (apmmXBar xSeq α k)).2 (hσ k)
        (ySeq k) (ySeq (k + 1))).mpr ⟨hy_mem, fun y hy ↦ ?_⟩,
      (eq_proximalOp_constrainedReal_iff ⟨xSeq 0, hx0⟩ hX_closed
        (hf_x (apmmYBar ySeq β (k + 1))).1 (hf_x (apmmYBar ySeq β (k + 1))).2 (hτ k)
        (xSeq k) (xSeq (k + 1))).mpr ⟨hx_mem, hxvar⟩⟩
    have hle := hyvar y hy; simp only [Pi.neg_apply]; linarith

end HilbertCharacterization

end ApmmScheme

/-! ### Single-step iterate inequalities -/

section IterateInequalities

section DualIterate

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [Module ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {f : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
  {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ} {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}

/-- **Dual variational inequality**. -/
theorem IsApmmSeq.variational_y (hY_closed : IsClosed Y)
    (hf_y : ∀ x : H₁, ConcaveOn ℝ Y (fun y ↦ f x y) ∧ LowerSemicontinuousOn (fun y ↦ -f x y) Y)
    (hσ : ∀ k, 0 < σ k) (hseq : IsApmmSeq f X Y τ σ α β xSeq ySeq) (k : ℕ) :
    ∀ y ∈ Y, ⟪(σ k : ℝ)⁻¹ • (ySeq k - ySeq (k + 1)), y - ySeq (k + 1)⟫_ℝ -
        f (apmmXBar xSeq α k) (ySeq (k + 1)) ≤ -f (apmmXBar xSeq α k) y := by
  have hyvar := (eq_proximalOp_constrainedReal_iff ⟨ySeq 0, hseq.2.1⟩ hY_closed
    (hf_y (apmmXBar xSeq α k)).1.neg (hf_y (apmmXBar xSeq α k)).2 (hσ k)
    (ySeq k) (ySeq (k + 1))).mp (hseq.2.2 k).1
  intro y hy; have hle := hyvar.2 y hy; simp only [Pi.neg_apply] at hle; linarith

/-- **Dual three-point norm inequality**. -/
theorem IsApmmSeq.norm_sq_le_y (hY_closed : IsClosed Y)
    (hf_y : ∀ x : H₁, ConcaveOn ℝ Y (fun y ↦ f x y) ∧ LowerSemicontinuousOn (fun y ↦ -f x y) Y)
    (hσ : ∀ k, 0 < σ k) (hseq : IsApmmSeq f X Y τ σ α β xSeq ySeq) (k : ℕ) :
    ∀ y ∈ Y, (1 / (2 * (σ k : ℝ))) *
          (‖ySeq k - ySeq (k + 1)‖ ^ 2 + ‖y - ySeq (k + 1)‖ ^ 2 - ‖y - ySeq k‖ ^ 2) +
        f (apmmXBar xSeq α k) y - f (apmmXBar xSeq α k) (ySeq (k + 1)) ≤ 0 := by
  intro y hy
  have hvar := hseq.variational_y hY_closed hf_y hσ k y hy
  rw [real_inner_smul_left, inner_sub_eq_half_norm_sq,
    show ∀ a b : ℝ, a⁻¹ * (b / 2) = 1 / (2 * a) * b from fun a b ↦ by ring] at hvar
  linarith

end DualIterate

section PrimalIterate

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [Module ℝ H₂]
  {f : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
  {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ} {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}

/-- **Primal variational inequality**. -/
theorem IsApmmSeq.variational_x (hX_closed : IsClosed X)
    (hf_x : ∀ y : H₂, ConvexOn ℝ X (fun x ↦ f x y) ∧ LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hτ : ∀ k, 0 < τ k) (hseq : IsApmmSeq f X Y τ σ α β xSeq ySeq) (k : ℕ) :
    ∀ x ∈ X, ⟪(τ k : ℝ)⁻¹ • (xSeq k - xSeq (k + 1)), x - xSeq (k + 1)⟫_ℝ +
        f (xSeq (k + 1)) (apmmYBar ySeq β (k + 1)) ≤ f x (apmmYBar ySeq β (k + 1)) :=
  ((eq_proximalOp_constrainedReal_iff ⟨xSeq 0, hseq.1⟩ hX_closed
    (hf_x (apmmYBar ySeq β (k + 1))).1 (hf_x (apmmYBar ySeq β (k + 1))).2 (hτ k)
    (xSeq k) (xSeq (k + 1))).mp (hseq.2.2 k).2).2

/-- **Primal three-point norm inequality**. -/
theorem IsApmmSeq.norm_sq_le_x (hX_closed : IsClosed X)
    (hf_x : ∀ y : H₂, ConvexOn ℝ X (fun x ↦ f x y) ∧ LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hτ : ∀ k, 0 < τ k) (hseq : IsApmmSeq f X Y τ σ α β xSeq ySeq) (k : ℕ) :
    ∀ x ∈ X, (1 / (2 * (τ k : ℝ))) *
          (‖xSeq k - xSeq (k + 1)‖ ^ 2 + ‖x - xSeq (k + 1)‖ ^ 2 - ‖x - xSeq k‖ ^ 2) +
        f (xSeq (k + 1)) (apmmYBar ySeq β (k + 1)) - f x (apmmYBar ySeq β (k + 1)) ≤ 0 := by
  intro x hx
  have hvar := hseq.variational_x hX_closed hf_x hτ k x hx
  rw [real_inner_smul_left, inner_sub_eq_half_norm_sq,
    show ∀ a b : ℝ, a⁻¹ * (b / 2) = 1 / (2 * a) * b from fun a b ↦ by ring] at hvar
  linarith

end PrimalIterate

end IterateInequalities

/-! ### Averaged inequalities -/

section AveragedInequalities

private lemma jensen_apmmAvg_x {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    {f : H₁ → H₂ → ℝ} {X : Set H₁} {xSeq : ℕ → H₁}
    (hx_mem : ∀ i, xSeq i ∈ X) {y : H₂} (hf_x : ConvexOn ℝ X (fun x ↦ f x y)) (k : ℕ) :
    f (apmmAvg xSeq k) y ≤ ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), f (xSeq (i + 1)) y := by
  have hjen := hf_x.map_sum_le (t := range (k + 1)) (w := fun _ ↦ ((k : ℝ) + 1)⁻¹)
    (p := fun i ↦ xSeq (i + 1)) (fun _ _ ↦ by positivity) (apmm_inv_sum_one k)
    (fun i _ ↦ hx_mem (i + 1))
  simp_rw [← smul_sum] at hjen
  simpa only [apmmAvg_apply, smul_eq_mul] using hjen

private lemma jensen_apmmAvg_y {H₁ H₂ : Type*} [AddCommGroup H₂] [Module ℝ H₂]
    {f : H₁ → H₂ → ℝ} {Y : Set H₂} {ySeq : ℕ → H₂}
    (hy_mem : ∀ i, ySeq i ∈ Y) {x : H₁} (hf_y : ConcaveOn ℝ Y (fun y ↦ f x y)) (k : ℕ) :
    ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), f x (ySeq (i + 1)) ≤ f x (apmmAvg ySeq k) := by
  have hjen := hf_y.le_map_sum (t := range (k + 1)) (w := fun _ ↦ ((k : ℝ) + 1)⁻¹)
    (p := fun i ↦ ySeq (i + 1)) (fun _ _ ↦ by positivity) (apmm_inv_sum_one k)
    (fun i _ ↦ hy_mem (i + 1))
  simp_rw [← smul_sum] at hjen
  simpa only [apmmAvg_apply, smul_eq_mul] using hjen

private lemma apmm_mul_sum_sub_eq (c : ℝ) (n : ℕ) (a b d e g h : ℕ → ℝ) :
    c * ∑ i ∈ range n, (a i - b i + d i) - c * ∑ i ∈ range n, (e i + g i - h i) =
      c * ∑ i ∈ range n, (a i - b i + d i - e i - g i + h i) := by
  rw [← mul_sub, ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun i _ ↦ by ring

section GenericNormEngines

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [Module ℝ H₁]
  [NormedAddCommGroup H₂] [Module ℝ H₂]
  {f : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
  {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ} {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
  (hx_mem : ∀ i, xSeq i ∈ X) (hy_mem : ∀ i, ySeq i ∈ Y)
  (hf_x : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hf_y : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
  (hnorm_y : ∀ i, ∀ y ∈ Y, (1 / (2 * (σ i : ℝ))) *
      (‖ySeq i - ySeq (i + 1)‖ ^ 2 + ‖y - ySeq (i + 1)‖ ^ 2 - ‖y - ySeq i‖ ^ 2) +
    f (apmmXBar xSeq α i) y - f (apmmXBar xSeq α i) (ySeq (i + 1)) ≤ 0)
  (hnorm_x : ∀ i, ∀ x ∈ X, (1 / (2 * (τ i : ℝ))) *
      (‖xSeq i - xSeq (i + 1)‖ ^ 2 + ‖x - xSeq (i + 1)‖ ^ 2 - ‖x - xSeq i‖ ^ 2) +
    f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) - f x (apmmYBar ySeq β (i + 1)) ≤ 0)

include hx_mem hf_x hnorm_y in
omit [Module ℝ H₂] in
/-- Averaged dual sum inequality from single-step norm bounds. -/
theorem apmmAvg_sub_sum_le_y_of_norm_le (k : ℕ) {y : H₂} (hy : y ∈ Y) :
    f (apmmAvg xSeq k) y - ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f (xSeq (i + 1)) y - f (apmmXBar xSeq α i) y + f (apmmXBar xSeq α i) (ySeq (i + 1))) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) := by
  have hstep : ∑ i ∈ range (k + 1),
      (f (apmmXBar xSeq α i) y - f (apmmXBar xSeq α i) (ySeq (i + 1))) ≤
      ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) :=
    sum_le_sum fun i _ ↦ by linarith [hnorm_y i y hy]
  have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ by positivity)
  have hjen := jensen_apmmAvg_x hx_mem (hf_x y hy) k
  have hid : ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), f (xSeq (i + 1)) y -
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f (xSeq (i + 1)) y - f (apmmXBar xSeq α i) y + f (apmmXBar xSeq α i) (ySeq (i + 1))) =
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f (apmmXBar xSeq α i) y - f (apmmXBar xSeq α i) (ySeq (i + 1))) := by
    rw [← mul_sub, ← sum_sub_distrib]; exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)
  linarith

include hy_mem hf_y hnorm_x in
omit [Module ℝ H₁] in
/-- Averaged primal sum inequality from single-step norm
bounds. -/
theorem apmmAvg_neg_add_sum_le_x_of_norm_le (k : ℕ) {x : H₁} (hx : x ∈ X) :
    -f x (apmmAvg ySeq k) + ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f x (ySeq (i + 1)) + f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) -
          f x (apmmYBar ySeq β (i + 1))) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) := by
  have hstep : ∑ i ∈ range (k + 1),
      (f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) - f x (apmmYBar ySeq β (i + 1))) ≤
      ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) :=
    sum_le_sum fun i _ ↦ by linarith [hnorm_x i x hx]
  have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ by positivity)
  have hjen := jensen_apmmAvg_y hy_mem (hf_y x hx) k
  have hid : -(((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), f x (ySeq (i + 1))) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f x (ySeq (i + 1)) + f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) -
          f x (apmmYBar ySeq β (i + 1))) =
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) - f x (apmmYBar ySeq β (i + 1))) := by
    rw [neg_add_eq_sub, ← mul_sub, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)
  linarith

include hx_mem hy_mem hf_x hf_y hnorm_y hnorm_x

/-- Combined averaged gap inequality from single-step norm
bounds. -/
theorem apmmAvg_sub_le_of_norm_le (k : ℕ) {x : H₁} {y : H₂} (hx : x ∈ X) (hy : y ∈ Y) :
    f (apmmAvg xSeq k) y - f x (apmmAvg ySeq k) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (f (xSeq (i + 1)) y - f (apmmXBar xSeq α i) y +
        f (apmmXBar xSeq α i) (ySeq (i + 1)) - f x (ySeq (i + 1)) -
        f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) + f x (apmmYBar ySeq β (i + 1))) := by
  have hy_ineq := apmmAvg_sub_sum_le_y_of_norm_le hx_mem hf_x hnorm_y k hy
  have hx_ineq := apmmAvg_neg_add_sum_le_x_of_norm_le hy_mem hf_y hnorm_x k hx
  have hsum := apmm_mul_sum_sub_eq ((k : ℝ) + 1)⁻¹ (k + 1)
    (fun i ↦ f (xSeq (i + 1)) y) (fun i ↦ f (apmmXBar xSeq α i) y)
    (fun i ↦ f (apmmXBar xSeq α i) (ySeq (i + 1))) (fun i ↦ f x (ySeq (i + 1)))
    (fun i ↦ f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1))) (fun i ↦ f x (apmmYBar ySeq β (i + 1)))
  linarith

/-- Nonnegative combined sum inequality at a saddle point from single-step norm bounds. -/
theorem sum_isSaddlePoint_le_of_norm_le {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePoint f X Y xStar yStar) (k : ℕ) :
    ∑ i ∈ range (k + 1), (f xStar (ySeq (i + 1)) + f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) -
        f xStar (apmmYBar ySeq β (i + 1)) - f (xSeq (i + 1)) yStar +
        f (apmmXBar xSeq α i) yStar - f (apmmXBar xSeq α i) (ySeq (i + 1))) ≤
      ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖yStar - ySeq i‖ ^ 2 - ‖yStar - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖xStar - xSeq i‖ ^ 2 - ‖xStar - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) := by
  rw [isSaddlePoint_iff] at hsad
  have hgap := apmmAvg_sub_le_of_norm_le hx_mem hy_mem hf_x hf_y hnorm_y hnorm_x k hsad.1 hsad.2.1
  have hsp := hsad.2.2 (apmmAvg xSeq k)
    (apmmAvg_mem_convex hx_mem (hf_x (ySeq 0) (hy_mem 0)).1 k)
    (apmmAvg ySeq k) (apmmAvg_mem_convex hy_mem (hf_y (xSeq 0) (hx_mem 0)).1 k)
  have hneg : ∑ i ∈ range (k + 1), (f xStar (ySeq (i + 1)) +
        f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) - f xStar (apmmYBar ySeq β (i + 1)) -
        f (xSeq (i + 1)) yStar + f (apmmXBar xSeq α i) yStar -
        f (apmmXBar xSeq α i) (ySeq (i + 1))) =
      -∑ i ∈ range (k + 1), (f (xSeq (i + 1)) yStar - f (apmmXBar xSeq α i) yStar +
        f (apmmXBar xSeq α i) (ySeq (i + 1)) - f xStar (ySeq (i + 1)) -
        f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) + f xStar (apmmYBar ySeq β (i + 1))) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  have hcomb : ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (f xStar (ySeq (i + 1)) +
        f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) - f xStar (apmmYBar ySeq β (i + 1)) -
        f (xSeq (i + 1)) yStar + f (apmmXBar xSeq α i) yStar -
        f (apmmXBar xSeq α i) (ySeq (i + 1))) ≤
      ((k : ℝ) + 1)⁻¹ * (∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖yStar - ySeq i‖ ^ 2 - ‖yStar - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖xStar - xSeq i‖ ^ 2 - ‖xStar - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2)) := by
    rw [hneg, mul_neg, mul_add]; linarith [hsp.1, hsp.2]
  exact le_of_mul_le_mul_left hcomb (by positivity)

/-- Upper bound on `f(x̂_k, ŷ_k) - f(x*, y*)` from
single-step norm bounds. -/
theorem apmmAvg_sub_isSaddlePoint_le_of_norm_le {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePoint f X Y xStar yStar) (k : ℕ) :
    f (apmmAvg xSeq k) (apmmAvg ySeq k) - f xStar yStar ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖xStar - xSeq i‖ ^ 2 - ‖xStar - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖apmmAvg ySeq k - ySeq i‖ ^ 2 - ‖apmmAvg ySeq k - ySeq (i + 1)‖ ^ 2 -
          ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (f (xSeq (i + 1)) (apmmAvg ySeq k) -
        f (apmmXBar xSeq α i) (apmmAvg ySeq k) + f (apmmXBar xSeq α i) (ySeq (i + 1)) -
        f xStar (ySeq (i + 1)) - f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) +
        f xStar (apmmYBar ySeq β (i + 1))) := by
  rw [isSaddlePoint_iff] at hsad
  have hy_avg : apmmAvg ySeq k ∈ Y := apmmAvg_mem_convex hy_mem (hf_y (xSeq 0) (hx_mem 0)).1 k
  have hgap := apmmAvg_sub_le_of_norm_le hx_mem hy_mem hf_x hf_y hnorm_y hnorm_x k hsad.1 hy_avg
  have hsp := (hsad.2.2 xStar hsad.1 (apmmAvg ySeq k) hy_avg).1
  linarith

/-- Upper bound on `f(x*, y*) - f(x̂_k, ŷ_k)` from
single-step norm bounds. -/
theorem isSaddlePoint_sub_apmmAvg_le_of_norm_le {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePoint f X Y xStar yStar) (k : ℕ) :
    f xStar yStar - f (apmmAvg xSeq k) (apmmAvg ySeq k) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖apmmAvg xSeq k - xSeq i‖ ^ 2 - ‖apmmAvg xSeq k - xSeq (i + 1)‖ ^ 2 -
          ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖yStar - ySeq i‖ ^ 2 - ‖yStar - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (f (xSeq (i + 1)) yStar -
        f (apmmXBar xSeq α i) yStar + f (apmmXBar xSeq α i) (ySeq (i + 1)) -
        f (apmmAvg xSeq k) (ySeq (i + 1)) - f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) +
        f (apmmAvg xSeq k) (apmmYBar ySeq β (i + 1))) := by
  rw [isSaddlePoint_iff] at hsad
  have hx_avg : apmmAvg xSeq k ∈ X := apmmAvg_mem_convex hx_mem (hf_x (ySeq 0) (hy_mem 0)).1 k
  have hgap := apmmAvg_sub_le_of_norm_le hx_mem hy_mem hf_x hf_y hnorm_y hnorm_x k hx_avg hsad.2.1
  have hsp := (hsad.2.2 (apmmAvg xSeq k) hx_avg yStar hsad.2.1).2
  linarith

end GenericNormEngines

section ApmmAveragedInequalities

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  {f : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
  {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ} {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
  (hX_closed : IsClosed X) (hY_closed : IsClosed Y)
  (hf_x : ∀ y : H₂, ConvexOn ℝ X (fun x ↦ f x y) ∧ LowerSemicontinuousOn (fun x ↦ f x y) X)
  (hf_y : ∀ x : H₁, ConcaveOn ℝ Y (fun y ↦ f x y) ∧ LowerSemicontinuousOn (fun y ↦ -f x y) Y)
  (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k) (hseq : IsApmmSeq f X Y τ σ α β xSeq ySeq)

include hY_closed hf_x hf_y hσ hseq in
/-- Averaged dual sum bound for an APMM sequence. -/
theorem IsApmmSeq.apmmAvg_sub_sum_le_y [CompleteSpace H₂] (k : ℕ) {y : H₂} (hy : y ∈ Y) :
    f (apmmAvg xSeq k) y - ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f (xSeq (i + 1)) y - f (apmmXBar xSeq α i) y + f (apmmXBar xSeq α i) (ySeq (i + 1))) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) :=
  apmmAvg_sub_sum_le_y_of_norm_le hseq.mem_left (fun y' _ ↦ (hf_x y').1)
    (fun i ↦ hseq.norm_sq_le_y hY_closed hf_y hσ i) k hy

include hX_closed hf_x hf_y hτ hseq in
/-- Averaged primal sum bound for an APMM sequence. -/
theorem IsApmmSeq.apmmAvg_neg_add_sum_le_x [CompleteSpace H₁] (k : ℕ) {x : H₁} (hx : x ∈ X) :
    -f x (apmmAvg ySeq k) + ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f x (ySeq (i + 1)) + f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) -
          f x (apmmYBar ySeq β (i + 1))) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) :=
  apmmAvg_neg_add_sum_le_x_of_norm_le hseq.mem_right (fun x' _ ↦ (hf_y x').1)
    (fun i ↦ hseq.norm_sq_le_x hX_closed hf_x hτ i) k hx

include hY_closed hf_x hf_y hσ hseq in
/-- Averaged dual bound at `y = apmmAvg ySeq k`. -/
theorem IsApmmSeq.apmmAvg_self_sum_le_y [CompleteSpace H₂] (k : ℕ) :
    f (apmmAvg xSeq k) (apmmAvg ySeq k) - ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f (xSeq (i + 1)) (apmmAvg ySeq k) - f (apmmXBar xSeq α i) (apmmAvg ySeq k) +
          f (apmmXBar xSeq α i) (ySeq (i + 1))) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖apmmAvg ySeq k - ySeq i‖ ^ 2 - ‖apmmAvg ySeq k - ySeq (i + 1)‖ ^ 2 -
          ‖ySeq i - ySeq (i + 1)‖ ^ 2) :=
  hseq.apmmAvg_sub_sum_le_y hY_closed hf_x hf_y hσ k
    (apmmAvg_mem_convex hseq.mem_right (hf_y (xSeq 0)).1.1 k)

include hX_closed hf_x hf_y hτ hseq in
/-- Averaged primal bound at `x = apmmAvg xSeq k`. -/
theorem IsApmmSeq.apmmAvg_self_sum_le_x [CompleteSpace H₁] (k : ℕ) :
    -f (apmmAvg xSeq k) (apmmAvg ySeq k) + ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f (apmmAvg xSeq k) (ySeq (i + 1)) + f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) -
          f (apmmAvg xSeq k) (apmmYBar ySeq β (i + 1))) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖apmmAvg xSeq k - xSeq i‖ ^ 2 - ‖apmmAvg xSeq k - xSeq (i + 1)‖ ^ 2 -
          ‖xSeq i - xSeq (i + 1)‖ ^ 2) :=
  hseq.apmmAvg_neg_add_sum_le_x hX_closed hf_x hf_y hτ k
    (apmmAvg_mem_convex hseq.mem_left (hf_x (ySeq 0)).1.1 k)

include hY_closed hf_x hf_y hσ hseq in
/-- Averaged dual bound at a saddle point `(xStar, yStar)`. -/
theorem IsApmmSeq.isSaddlePoint_sub_sum_le_y [CompleteSpace H₂]
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePoint f X Y xStar yStar) (k : ℕ) :
    f xStar yStar - ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f (xSeq (i + 1)) yStar - f (apmmXBar xSeq α i) yStar +
          f (apmmXBar xSeq α i) (ySeq (i + 1))) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖yStar - ySeq i‖ ^ 2 - ‖yStar - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) := by
  rw [isSaddlePoint_iff] at hsad
  have hy_ineq := hseq.apmmAvg_sub_sum_le_y hY_closed hf_x hf_y hσ k hsad.2.1
  have hsp := (hsad.2.2 (apmmAvg xSeq k)
    (apmmAvg_mem_convex hseq.mem_left (hf_x (ySeq 0)).1.1 k) yStar hsad.2.1).2
  linarith

include hX_closed hf_x hf_y hτ hseq in
/-- Averaged primal bound at a saddle point `(xStar, yStar)`. -/
theorem IsApmmSeq.isSaddlePoint_neg_add_sum_le_x [CompleteSpace H₁]
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePoint f X Y xStar yStar) (k : ℕ) :
    -f xStar yStar + ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (f xStar (ySeq (i + 1)) + f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) -
          f xStar (apmmYBar ySeq β (i + 1))) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖xStar - xSeq i‖ ^ 2 - ‖xStar - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) := by
  rw [isSaddlePoint_iff] at hsad
  have hx_ineq := hseq.apmmAvg_neg_add_sum_le_x hX_closed hf_x hf_y hτ k hsad.1
  have hsp := (hsad.2.2 xStar hsad.1
    (apmmAvg ySeq k) (apmmAvg_mem_convex hseq.mem_right (hf_y (xSeq 0)).1.1 k)).1
  linarith

include hX_closed hY_closed hf_x hf_y hτ hσ hseq

/-- Combined averaged gap bound for an APMM sequence. -/
theorem IsApmmSeq.apmmAvg_sub_le [CompleteSpace H₁] [CompleteSpace H₂]
    (k : ℕ) {x : H₁} {y : H₂} (hx : x ∈ X) (hy : y ∈ Y) :
    f (apmmAvg xSeq k) y - f x (apmmAvg ySeq k) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (f (xSeq (i + 1)) y - f (apmmXBar xSeq α i) y +
        f (apmmXBar xSeq α i) (ySeq (i + 1)) - f x (ySeq (i + 1)) -
        f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) + f x (apmmYBar ySeq β (i + 1))) :=
  apmmAvg_sub_le_of_norm_le hseq.mem_left hseq.mem_right (fun y' _ ↦ (hf_x y').1)
    (fun x' _ ↦ (hf_y x').1) (fun i ↦ hseq.norm_sq_le_y hY_closed hf_y hσ i)
    (fun i ↦ hseq.norm_sq_le_x hX_closed hf_x hτ i) k hx hy

/-- Unnormalized six-term sum bound at a saddle point `(xStar, yStar)`. -/
theorem IsApmmSeq.sum_isSaddlePoint_le [CompleteSpace H₁] [CompleteSpace H₂]
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePoint f X Y xStar yStar) (k : ℕ) :
    ∑ i ∈ range (k + 1), (f xStar (ySeq (i + 1)) + f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) -
        f xStar (apmmYBar ySeq β (i + 1)) - f (xSeq (i + 1)) yStar +
        f (apmmXBar xSeq α i) yStar - f (apmmXBar xSeq α i) (ySeq (i + 1))) ≤
      ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖yStar - ySeq i‖ ^ 2 - ‖yStar - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖xStar - xSeq i‖ ^ 2 - ‖xStar - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) :=
  sum_isSaddlePoint_le_of_norm_le hseq.mem_left hseq.mem_right (fun y' _ ↦ (hf_x y').1)
    (fun x' _ ↦ (hf_y x').1) (fun i ↦ hseq.norm_sq_le_y hY_closed hf_y hσ i)
    (fun i ↦ hseq.norm_sq_le_x hX_closed hf_x hτ i) hsad k

/-- Upper bound on `f(x̂_k, ŷ_k) - f(x*, y*)`. -/
theorem IsApmmSeq.apmmAvg_sub_isSaddlePoint_le [CompleteSpace H₁] [CompleteSpace H₂]
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePoint f X Y xStar yStar) (k : ℕ) :
    f (apmmAvg xSeq k) (apmmAvg ySeq k) - f xStar yStar ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖xStar - xSeq i‖ ^ 2 - ‖xStar - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖apmmAvg ySeq k - ySeq i‖ ^ 2 - ‖apmmAvg ySeq k - ySeq (i + 1)‖ ^ 2 -
          ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (f (xSeq (i + 1)) (apmmAvg ySeq k) -
        f (apmmXBar xSeq α i) (apmmAvg ySeq k) + f (apmmXBar xSeq α i) (ySeq (i + 1)) -
        f xStar (ySeq (i + 1)) - f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) +
        f xStar (apmmYBar ySeq β (i + 1))) :=
  apmmAvg_sub_isSaddlePoint_le_of_norm_le hseq.mem_left hseq.mem_right (fun y' _ ↦ (hf_x y').1)
    (fun x' _ ↦ (hf_y x').1) (fun i ↦ hseq.norm_sq_le_y hY_closed hf_y hσ i)
    (fun i ↦ hseq.norm_sq_le_x hX_closed hf_x hτ i) hsad k

/-- Upper bound on `f(x*, y*) - f(x̂_k, ŷ_k)`. -/
theorem IsApmmSeq.isSaddlePoint_sub_apmmAvg_le [CompleteSpace H₁] [CompleteSpace H₂]
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePoint f X Y xStar yStar) (k : ℕ) :
    f xStar yStar - f (apmmAvg xSeq k) (apmmAvg ySeq k) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖apmmAvg xSeq k - xSeq i‖ ^ 2 - ‖apmmAvg xSeq k - xSeq (i + 1)‖ ^ 2 -
          ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖yStar - ySeq i‖ ^ 2 - ‖yStar - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (f (xSeq (i + 1)) yStar -
        f (apmmXBar xSeq α i) yStar + f (apmmXBar xSeq α i) (ySeq (i + 1)) -
        f (apmmAvg xSeq k) (ySeq (i + 1)) - f (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) +
        f (apmmAvg xSeq k) (apmmYBar ySeq β (i + 1))) :=
  isSaddlePoint_sub_apmmAvg_le_of_norm_le hseq.mem_left hseq.mem_right (fun y' _ ↦ (hf_x y').1)
    (fun x' _ ↦ (hf_y x').1) (fun i ↦ hseq.norm_sq_le_y hY_closed hf_y hσ i)
    (fun i ↦ hseq.norm_sq_le_x hX_closed hf_x hτ i) hsad k

end ApmmAveragedInequalities

end AveragedInequalities

/-! ### Bilinear six-term telescoping identity -/

section BilinearSixTerm

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (K : H₁ →L[ℝ] H₂)

/-- **Six-term bilinear telescoping identity** for `fBilinear K g h`,
holding unconditionally for all `g : H₁ → EReal` and `h : H₂ → EReal`. -/
theorem fBilinear_six_term_eq (g : H₁ → EReal) (h : H₂ → EReal)
    (u₁ u₂ u₃ : H₁) (v₁ v₂ v₃ : H₂) :
    fBilinear K g h u₁ v₁ - fBilinear K g h u₁ v₂ +
        fBilinear K g h u₂ v₂ - fBilinear K g h u₂ v₃ +
        fBilinear K g h u₃ v₃ - fBilinear K g h u₃ v₁ =
      ⟪K (u₁ - u₂), v₃ - v₂⟫_ℝ - ⟪K (u₁ - u₃), v₃ - v₁⟫_ℝ := by
  simp only [fBilinear_apply, map_sub, inner_sub_left, inner_sub_right]; ring

/-- **Six-term bilinear telescoping identity** for a real-valued
separably coupled objective `F(u, v) = ⟪K u, v⟫ + g u - h v`. -/
theorem bilinear_six_term_eq (g : H₁ → ℝ) (h : H₂ → ℝ) (u₁ u₂ u₃ : H₁) (v₁ v₂ v₃ : H₂) :
    let F : H₁ → H₂ → ℝ := fun u v ↦ ⟪K u, v⟫_ℝ + g u - h v
    F u₁ v₁ - F u₁ v₂ + F u₂ v₂ - F u₂ v₃ + F u₃ v₃ - F u₃ v₁ =
      ⟪K (u₁ - u₂), v₃ - v₂⟫_ℝ - ⟪K (u₁ - u₃), v₃ - v₁⟫_ℝ := by
  intro F; dsimp only [F]; simp only [map_sub, inner_sub_left, inner_sub_right]; ring

end BilinearSixTerm

end Papers.arxiv_2305_17340
