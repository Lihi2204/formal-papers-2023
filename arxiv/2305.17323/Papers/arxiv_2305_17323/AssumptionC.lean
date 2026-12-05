/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Danlin Li, "Some
   primal-dual theory for subgradient methods for strongly convex optimization",
   arXiv:2305.17323, https://arxiv.org/abs/2305.17323, DOI:
   https://doi.org/10.1007/s10107-025-02201-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17323.Algorithms
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Problem Assumptions, Subgradient Existence, and Verification of Assumption C

Formalizes Assumptions A–C and Appendix A (`arXiv:2305.17323`):
1. **Assumptions A & B**: `IsUniformlyStronglyConvex`, `IsSlaterPoint`, `slaterMargin`,
   `IsOptSubgradient`.
2. **Existence & uniqueness**: `isConstrainedOpt_subsingleton`, `existsUnique_isConstrainedOpt`,
   `exists_isOptSubgradient`.
3. **Assumption C & blowup (`(eq:NonLipschitz-condition)`, `(eq:T0)`, `(eq:C0)`)**:
   `HasSubgradQuadGrowthAt`, `HasSubgradQuadGrowth`, `divergenceCutoff`, `blowupTerm`,
   `blowupConst`.
4. **Verification (`lem:AssumptionC-verification`)**: `integral_norm_add_sq_eq`,
   `norm_sub_grad_le_of_lipschitzWith`, `norm_grad_sq_le_two_mul_sub_sInf`, `smoothSplitMinorant`,
   and all four regimes (`assumptionC_of_*`).
5. **Appendix A minorant note & `[Nontrivial H]` witnesses**:
   `nonconvex_f1_appendix_ineq_counterexample` and four `[Nontrivial H]` witnesses.

## Source correspondence
* `super-intro.tex` / `super-results.tex`: Assumptions A–B (`IsUniformlyStronglyConvex`,
  `IsSlaterPoint`, `slaterMargin`, `IsOptSubgradient`), existence/uniqueness
  (`isConstrainedOpt_subsingleton`, `existsUnique_isConstrainedOpt`, `exists_isOptSubgradient`,
  `existsUnique_isConstrainedOpt_and_isOptSubgradient`), Assumption C (`HasSubgradQuadGrowthAt`,
  `HasSubgradQuadGrowth`, `divergenceCutoff`, `blowupTerm`, `blowupConst`).
* `appendix.tex` (`lem:AssumptionC-verification`): `smoothSplitMinorant`, `assumptionC_of_*`.

## Formalization notes
* **Appendix A minorant note (`super-results.tex:181–183`, `appendix.tex:4, 18–22`)**: omitting
  convexity of `f_s^{(1)}` affects the subdifferential sum rule (`g_y - ∇f₂(y) ∈ ∂f₁(y)`) and
  `f ≥ \hat f` (`\hat h_y ≤ h_y`), illustrated by `nonconvex_f1_appendix_ineq_counterexample`
  (`f₁ x = cos x`, `f₂ x = 2 x^2`). Both `assumptionC_of_lipschitz_add_hasLipschitzGrad_convex`
  (convex `f₁`) and `assumptionC_of_lipschitz_add_hasLipschitzGrad` (general nonconvex `f₁`,
  `L₁ = 6 * L`) establish the lemma cleanly.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17323

open Optimization

/-! ### 1. Assumptions A & B and Slater margin -/
section SlaterMargin

variable {m : ℕ} {H : Type*}

/-- Strict feasibility margin `τ_SL` at `xSL`: `-(max_j f_{j+1}(xSL))` for `0 < m`, `1` for
`m = 0`. -/
def slaterMargin (f : Fin (m + 1) → H → ℝ) (xSL : H) : ℝ :=
  if hm : 0 < m then -(Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm))
    fun j : Fin m ↦ f j.succ xSL) else 1

/-- Definitional unfolding of `slaterMargin`. -/
theorem slaterMargin_def (f : Fin (m + 1) → H → ℝ) (xSL : H) :
    slaterMargin f xSL = if hm : 0 < m then -(Finset.univ.sup'
      (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)) fun j : Fin m ↦ f j.succ xSL)
    else 1 := rfl

/-- In the unconstrained case (`m = 0`), `slaterMargin` equals `1`. -/
@[simp, grind =] theorem slaterMargin_zero (f : Fin 1 → H → ℝ) (xSL : H) :
    slaterMargin f xSL = 1 := by simp [slaterMargin_def]

/-- When `0 < m`, `slaterMargin f xSL` equals `-(Finset.univ.sup' ... (fun j ↦ f j.succ xSL))`. -/
theorem slaterMargin_of_pos (hm : 0 < m) (f : Fin (m + 1) → H → ℝ) (xSL : H) :
    slaterMargin f xSL = -(Finset.univ.sup' (Finset.univ_nonempty_iff.2
      (Fin.pos_iff_nonempty.1 hm)) fun j : Fin m ↦ f j.succ xSL) := by simp [slaterMargin_def, hm]

/-- Every constraint `f j.succ xSL` is bounded above by `-slaterMargin f xSL`. -/
theorem apply_succ_le_neg_slaterMargin (f : Fin (m + 1) → H → ℝ) (xSL : H) (j : Fin m) :
    f j.succ xSL ≤ -slaterMargin f xSL := by
  rw [slaterMargin_of_pos (Fin.pos j), neg_neg]
  exact Finset.le_sup' (fun i : Fin m ↦ f i.succ xSL) (Finset.mem_univ j)

end SlaterMargin

section InnerProductAssumptions

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Assumption A (Uniform strong convexity)**: every `f i` is `μ`-strongly convex on `univ`. -/
def IsUniformlyStronglyConvex (f : Fin (m + 1) → H → ℝ) (μ : ℝ) : Prop :=
  ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i)
/-- Definitional unfolding of `IsUniformlyStronglyConvex`. -/
theorem isUniformlyStronglyConvex_def (f : Fin (m + 1) → H → ℝ) (μ : ℝ) :
    IsUniformlyStronglyConvex f μ = ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i) := rfl
/-- Logical characterization of `IsUniformlyStronglyConvex`. -/
@[simp, grind =] theorem isUniformlyStronglyConvex_iff {f : Fin (m + 1) → H → ℝ} {μ : ℝ} :
    IsUniformlyStronglyConvex f μ ↔ ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i) := Iff.rfl
/-- Componentwise strong convexity from `IsUniformlyStronglyConvex`. -/
theorem IsUniformlyStronglyConvex.apply {f : Fin (m + 1) → H → ℝ} {μ : ℝ}
    (hf : IsUniformlyStronglyConvex f μ) (i : Fin (m + 1)) :
    StrongConvexOn Set.univ μ (f i) := hf i

/-- **Assumption B (Slater condition)**: `∂r(xSL)` is nonempty and `f j.succ xSL < 0` for all
`j`. -/
def IsSlaterPoint (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (xSL : H) : Prop :=
  (TauCeti.subdifferential (innerₗ H) r xSL).Nonempty ∧ ∀ j : Fin m, f j.succ xSL < 0
/-- Definitional unfolding of `IsSlaterPoint`. -/
theorem isSlaterPoint_def (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (xSL : H) :
    IsSlaterPoint f r xSL = ((TauCeti.subdifferential (innerₗ H) r xSL).Nonempty ∧
      ∀ j : Fin m, f j.succ xSL < 0) := rfl
/-- Logical characterization of `IsSlaterPoint`. -/
@[simp, grind =] theorem isSlaterPoint_iff {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {xSL : H} :
    IsSlaterPoint f r xSL ↔
      (TauCeti.subdifferential (innerₗ H) r xSL).Nonempty ∧ ∀ j : Fin m, f j.succ xSL < 0 := Iff.rfl
/-- Any Slater point is constraint-feasible. -/
theorem IsSlaterPoint.feasible {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {xSL : H}
    (h : IsSlaterPoint f r xSL) : IsConstraintsFeasible f xSL := fun j ↦ (h.2 j).le
/-- Strict constraint satisfaction at a Slater point. -/
theorem IsSlaterPoint.apply_lt {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {xSL : H}
    (h : IsSlaterPoint f r xSL) (j : Fin m) : f j.succ xSL < 0 := h.2 j
/-- Existence of a regularizer subgradient at a Slater point. -/
theorem IsSlaterPoint.exists_subgradient {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {xSL : H}
    (h : IsSlaterPoint f r xSL) : ∃ nSL : H, nSL ∈ TauCeti.subdifferential (innerₗ H) r xSL := h.1

/-- In the unconstrained case (`m = 0`), `IsSlaterPoint` reduces to `(∂r(xSL)).Nonempty`. -/
theorem isSlaterPoint_zero_constraints (f : Fin 1 → H → ℝ) (r : H → EReal) (xSL : H) :
    IsSlaterPoint f r xSL ↔ (TauCeti.subdifferential (innerₗ H) r xSL).Nonempty := by
  simp [isSlaterPoint_iff]

/-- Positivity of `slaterMargin f xSL` at any Slater point `xSL`. -/
theorem slaterMargin_pos_of_isSlaterPoint {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {xSL : H}
    (h : IsSlaterPoint f r xSL) : 0 < slaterMargin f xSL := by
  by_cases hm : 0 < m
  · rw [slaterMargin_of_pos hm, neg_pos, Finset.sup'_lt_iff]; exact fun j _ ↦ h.apply_lt j
  · obtain rfl := Nat.eq_zero_of_not_pos hm; rw [slaterMargin_zero]; exact zero_lt_one

/-- First-order optimal regularizer subgradient `nOpt ∈ ∂r(xOpt)` minimizing `relaxedObj (f 0) r
xOpt nOpt` over all constraint-feasible points. -/
def IsOptSubgradient (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (xOpt nOpt : H) : Prop :=
  nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt ∧
    ∀ x : H, IsConstraintsFeasible f x →
      relaxedObj (f 0) r xOpt nOpt xOpt ≤ relaxedObj (f 0) r xOpt nOpt x
/-- Definitional unfolding of `IsOptSubgradient`. -/
theorem isOptSubgradient_def (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (xOpt nOpt : H) :
    IsOptSubgradient f r xOpt nOpt = (nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt ∧
      ∀ x : H, IsConstraintsFeasible f x →
        relaxedObj (f 0) r xOpt nOpt xOpt ≤ relaxedObj (f 0) r xOpt nOpt x) := rfl
/-- Logical characterization of `IsOptSubgradient`. -/
@[simp, grind =] theorem isOptSubgradient_iff {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {xOpt nOpt : H} :
    IsOptSubgradient f r xOpt nOpt ↔
      nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt ∧
        ∀ x : H, IsConstraintsFeasible f x →
          relaxedObj (f 0) r xOpt nOpt xOpt ≤ relaxedObj (f 0) r xOpt nOpt x := Iff.rfl
/-- Membership of `nOpt` in `∂r(xOpt)` from `IsOptSubgradient`. -/
theorem IsOptSubgradient.mem_subdifferential {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {xOpt nOpt : H} (h : IsOptSubgradient f r xOpt nOpt) :
    nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt := h.1
/-- Relaxed-objective optimality inequality from `IsOptSubgradient`. -/
theorem IsOptSubgradient.apply_le {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {xOpt nOpt : H}
    (h : IsOptSubgradient f r xOpt nOpt) {x : H} (hx : IsConstraintsFeasible f x) :
    relaxedObj (f 0) r xOpt nOpt xOpt ≤ relaxedObj (f 0) r xOpt nOpt x := h.2 x hx

/-- Nonnegativity of `switchGap` at an optimal pair `(xOpt, nOpt)` satisfying
`IsConstrainedOpt` and `IsOptSubgradient`. -/
theorem switchGap_nonneg_of_isOptSubgradient {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {xOpt nOpt x : H} {idx : Fin (m + 1)} (hopt : IsConstrainedOpt f r xOpt)
    (hn : IsOptSubgradient f r xOpt nOpt) (hfeas : idx = 0 → IsConstraintsFeasible f x)
    (hviol : idx ≠ 0 → 0 < f idx x) : 0 ≤ switchGap f r xOpt nOpt idx x :=
  switchGap_nonneg_of_opt hopt hn.2 hfeas hviol

end InnerProductAssumptions

/-! ### 2. Existence, uniqueness, and Hahn–Banach subgradient existence -/
section ExistenceUniqueness

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Uniqueness of the constrained optimum** on any real inner product space (without
finite-dimensionality) under uniform `μ`-strong convexity (`0 < μ`) and convex `r`. -/
theorem isConstrainedOpt_subsingleton {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {μ : ℝ}
    (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) :
    {xOpt : H | IsConstrainedOpt f r xOpt}.Subsingleton := by
  intro x₁ hx₁ x₂ hx₂; by_contra hne; let z : H := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hz_feas : IsConstraintsFeasible f z := fun j ↦ by
    have hcj := ((hf j.succ).convexOn (fun _ ↦ by positivity)).2 (mem_univ x₁) (mem_univ x₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcj
    have hf₁ := (isConstraintsFeasible_iff.1 hx₁.feasible) j.succ j.succ_ne_zero
    have hf₂ := (isConstraintsFeasible_iff.1 hx₂.feasible) j.succ j.succ_ne_zero
    exact hcj.trans (by nlinarith)
  have hf0_lt : f 0 z < (1 / 2 : ℝ) * f 0 x₁ + (1 / 2 : ℝ) * f 0 x₂ := by
    simpa only [smul_eq_mul] using ((hf 0).strictConvexOn hμ).2 (mem_univ x₁) (mem_univ x₂) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hrz : r z ≤ (((1 / 2 : ℝ) * (r x₁).toReal + (1 / 2 : ℝ) * (r x₂).toReal : ℝ) : EReal) :=
    TauCeti.le_coe_of_convex_epigraph hconv hx₁.apply_ne_top hx₂.apply_ne_top (by norm_num)
      (by norm_num) (by norm_num)
  have heq : f 0 x₁ + (r x₁).toReal = f 0 x₂ + (r x₂).toReal := by
    have h12 := hx₁.apply_le hx₂.feasible; have h21 := hx₂.apply_le hx₁.feasible
    rw [← EReal.coe_toReal hx₁.apply_ne_top hx₁.apply_ne_bot,
      ← EReal.coe_toReal hx₂.apply_ne_top hx₂.apply_ne_bot,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h12 h21; linarith
  have hlt_z : ((f 0 z : ℝ) : EReal) + r z < ((f 0 x₁ : ℝ) : EReal) + r x₁ := by
    refine lt_of_le_of_lt (add_le_add le_rfl hrz) ?_
    conv_rhs => rw [← EReal.coe_toReal hx₁.apply_ne_top hx₁.apply_ne_bot]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
  exact hlt_z.not_ge (hx₁.apply_le hz_feas)

private lemma continuous_of_strongConvexOn' [FiniteDimensional ℝ H] {φ : H → ℝ} {μ : ℝ}
    (hφ : StrongConvexOn Set.univ μ φ) : Continuous φ := by
  have hc := (strongConvexOn_iff_convex.1 hφ).continuousOn isOpen_univ
  rw [show φ = fun x ↦ (φ x - μ / 2 * ‖x‖ ^ 2) + μ / 2 * ‖x‖ ^ 2 from funext fun x ↦ by ring]
  exact (continuousOn_univ.1 hc).add (continuous_const.mul (continuous_norm.pow 2))

private lemma strongConvexOn_add_continuousLinear_add_const {φ : H → ℝ} {μ : ℝ}
    (hφ : StrongConvexOn Set.univ μ φ) (ℓ : H →L[ℝ] ℝ) (c : ℝ) :
    StrongConvexOn Set.univ μ (fun x ↦ φ x + ℓ x + c) := by
  rw [strongConvexOn_iff_convex] at hφ ⊢
  convert hφ.add ((ℓ.toLinearMap.convexOn convex_univ).add (convexOn_const c convex_univ)) using 1
  ext x; simp; ring

private lemma decomp_prod_dual (φ : StrongDual ℝ (H × ℝ)) (x : H) (t : ℝ) :
    φ (x, t) = φ.comp (ContinuousLinearMap.inl ℝ H ℝ) x + t * φ (0, 1) := by
  rw [show (x, t) = (x, (0 : ℝ)) + t • ((0 : H), (1 : ℝ)) by simp, map_add, map_smul,
    smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

/-- **Existence and uniqueness of the constrained optimum** on finite-dimensional real inner
product spaces under `0 < μ`, uniform `μ`-strong convexity, proper convex lower-semicontinuous `r`,
and a Slater point `xSL`. -/
theorem existsUnique_isConstrainedOpt [FiniteDimensional ℝ H] {f : Fin (m + 1) → H → ℝ}
    {r : H → EReal} {μ : ℝ} {xSL : H} (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hxSL : IsSlaterPoint f r xSL) :
    ∃! xOpt : H, IsConstrainedOpt f r xOpt := by
  obtain ⟨nSL, hnSL⟩ := hxSL.exists_subgradient
  have hrSL_bot : r xSL ≠ ⊥ := hr.ne_bot xSL
  have hrSL_top : r xSL ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hnSL
  have ht : (((r xSL).toReal - 1 : ℝ) : EReal) < r xSL := by
    conv_rhs => rw [← EReal.coe_toReal hrSL_top hrSL_bot]
    rw [EReal.coe_lt_coe_iff]; linarith
  obtain ⟨ℓ, c, haff_le, -⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc hr.ne_bot ht
  let φ : H → ℝ := fun x ↦ f 0 x + ℓ x + c; let c₀ : ℝ := f 0 xSL + (r xSL).toReal
  let K : Set H := {x : H | φ x ≤ c₀} ∩ {x : H | IsConstraintsFeasible f x}
  have hK_closed_feas : IsClosed {x : H | IsConstraintsFeasible f x} := by
    rw [show {x : H | IsConstraintsFeasible f x} = ⋂ j : Fin m, {x : H | f j.succ x ≤ 0} from by
      ext x; simp only [mem_ofPred_eq, isConstraintsFeasible_iff, mem_iInter]
      exact ⟨fun h j ↦ h j.succ j.succ_ne_zero, fun h i hi ↦
        let ⟨j, hj⟩ := Fin.exists_succ_eq.2 hi; hj ▸ h j⟩]
    exact isClosed_iInter fun j ↦ isClosed_le (continuous_of_strongConvexOn' (hf j.succ))
      continuous_const
  have hK_compact : IsCompact K :=
    (PaperLib.Optimization.FirstOrder.isCompact_sublevel_of_strongConvexOn hμ
      (strongConvexOn_add_continuousLinear_add_const (hf 0) ℓ c) c₀).inter_right hK_closed_feas
  have hxSL_mem : xSL ∈ K := ⟨by
    have hle := haff_le xSL; rw [← EReal.coe_toReal hrSL_top hrSL_bot, EReal.coe_le_coe_iff] at hle
    change f 0 xSL + ℓ xSL + c ≤ f 0 xSL + (r xSL).toReal; linarith, hxSL.feasible⟩
  let Φ : H → EReal := fun x ↦ (f 0 x : EReal) + r x
  have hΦ_lsc : LowerSemicontinuous Φ := (continuous_coe_real_ereal.comp
    (continuous_of_strongConvexOn' (hf 0))).lowerSemicontinuous.add' hlsc fun x ↦
      EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  obtain ⟨xOpt, hxOpt_K, hxOpt_min⟩ :=
    (hΦ_lsc.lowerSemicontinuousOn K).exists_isMinOn ⟨xSL, hxSL_mem⟩ hK_compact
  have hΦ_SL : Φ xSL = (c₀ : EReal) := by
    simp only [Φ, c₀, EReal.coe_add, EReal.coe_toReal hrSL_top hrSL_bot]
  have hxOpt_top : r xOpt ≠ ⊤ := fun htop ↦ by
    have hle := (hxOpt_min hxSL_mem).trans_eq hΦ_SL
    simp only [Φ, htop, EReal.coe_add_top, top_le_iff] at hle; exact EReal.coe_ne_top _ hle
  have hxOpt_prop : IsConstrainedOpt f r xOpt := by
    refine ⟨hxOpt_K.2, hr.ne_bot xOpt, hxOpt_top, fun x hx ↦ ?_⟩
    by_cases hxK : x ∈ K
    · exact hxOpt_min hxK
    · have hgt : c₀ < φ x := by by_contra hle; exact hxK ⟨not_lt.1 hle, hx⟩
      have hle_φ : ((φ x : ℝ) : EReal) ≤ Φ x := (show ((φ x : ℝ) : EReal) = (f 0 x : EReal) +
        ((ℓ x + c : ℝ) : EReal) by simp only [φ, EReal.coe_add, add_assoc]) ▸
        add_le_add le_rfl (haff_le x)
      exact (hxOpt_min hxSL_mem).trans (hΦ_SL ▸ (EReal.coe_lt_coe_iff.2 hgt).le.trans hle_φ)
  exact ⟨xOpt, hxOpt_prop, fun y hy ↦ isConstrainedOpt_subsingleton hμ hf hconv hy hxOpt_prop⟩

/-- **Hahn–Banach existence of an optimal regularizer subgradient `nOpt ∈ ∂r(xOpt)`** on
finite-dimensional real inner product spaces under uniform `μ`-strong convexity (`0 < μ`),
proper convex `r`, and a Slater point `xSL` (valid uniformly for `m = 0` and `m > 0`). -/
theorem exists_isOptSubgradient [FiniteDimensional ℝ H] {f : Fin (m + 1) → H → ℝ}
    {r : H → EReal} {μ : ℝ} {xSL xOpt : H} (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hxSL : IsSlaterPoint f r xSL) (hxOpt : IsConstrainedOpt f r xOpt) :
    ∃ nOpt : H, IsOptSubgradient f r xOpt nOpt := by
  have hf_cont : ∀ i, Continuous (f i) := fun i ↦ continuous_of_strongConvexOn' (hf i)
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ (hf i).convexOn (fun _ ↦ by positivity)
  let E : Set (H × ℝ) := {p : H × ℝ | r p.1 ≤ (((r xOpt).toReal + p.2 : ℝ) : EReal)}
  let U : Set (H × ℝ) := {p : H × ℝ | (∀ j : Fin m, f j.succ p.1 < 0) ∧ f 0 p.1 - f 0 xOpt < -p.2}
  have hE_conv : Convex ℝ E := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    have hcomb := hconv (x := (p₁.1, (r xOpt).toReal + p₁.2))
      (y := (p₂.1, (r xOpt).toReal + p₂.2)) hp₁ hp₂ ha hb hab
    simp only [E, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hcomb ⊢
    exact hcomb.trans_eq (congrArg (Coe.coe : ℝ →
      EReal) (by linear_combination (r xOpt).toReal * hab))
  have hU_conv : Convex ℝ U := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : b = 1 := (by linarith); simpa using hp₂
    · refine ⟨fun j ↦ ?_, ?_⟩
      · have hcj := (hf_conv j.succ).2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
        simp only [smul_eq_mul] at hcj
        have ha1 : a * f j.succ p₁.1 < 0 := mul_neg_of_pos_of_neg ha_pos (hp₁.1 j)
        have hb1 : b * f j.succ p₂.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hp₂.1 j).le
        exact hcj.trans_lt (by linarith)
      · have hc0 := (hf_conv 0).2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hc0 ⊢
        have h1 : a * (f 0 p₁.1 - f 0 xOpt) < a * (-p₁.2) := mul_lt_mul_of_pos_left hp₁.2 ha_pos
        have h2 : b * (f 0 p₂.1 - f 0 xOpt) ≤ b * (-p₂.2) := mul_le_mul_of_nonneg_left hp₂.2.le hb
        have hmul : a * f 0 xOpt + b * f 0 xOpt = f 0 xOpt := by rw [← add_mul, hab, one_mul]
        linarith
  have hU_open : IsOpen U := by
    rw [show U = (⋂ j : Fin m, {p : H × ℝ | f j.succ p.1 < 0}) ∩
        {p : H × ℝ | f 0 p.1 - f 0 xOpt < -p.2} from by ext p; simp [U]]
    exact (isOpen_iInter_of_finite fun j : Fin m ↦ isOpen_lt ((hf_cont j.succ).comp
      continuous_fst) continuous_const).inter (isOpen_lt (((hf_cont 0).comp continuous_fst).sub
        continuous_const) continuous_snd.neg)
  have hdisj : Disjoint U E := by
    rw [Set.disjoint_left]; rintro ⟨x, t⟩ ⟨hxU_f, hxU_0⟩ hxE
    have hle : ((f 0 xOpt : ℝ) : EReal) + ((r xOpt).toReal : EReal) ≤
        ((f 0 x : ℝ) : EReal) + (((r xOpt).toReal + t : ℝ) : EReal) := by
      rw [EReal.coe_toReal hxOpt.apply_ne_top hxOpt.apply_ne_bot]
      exact (hxOpt.apply_le (fun j ↦ (hxU_f j).le)).trans (add_le_add le_rfl hxE)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle; linarith
  obtain ⟨φ, u, hφU, hφE⟩ := geometric_hahn_banach_open hU_conv hU_open hE_conv hdisj
  let ℓ : H →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ H ℝ); let α : ℝ := φ (0, 1)
  have hφ_eq : ∀ x t, φ (x, t) = ℓ x + t * α := fun x t ↦ decomp_prod_dual φ x t
  have hu_le : u ≤ ℓ xOpt := by
    simpa [hφ_eq, E, EReal.coe_toReal hxOpt.apply_ne_top hxOpt.apply_ne_bot] using hφE (xOpt, 0)
  have hα_nonneg : 0 ≤ α := by
    by_contra! hα_neg; let t : ℝ := (|u - ℓ xOpt| + 1) / (-α)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.2 hα_neg)
    have hle := hφE (xOpt, t) (by
      simp only [E, mem_ofPred_eq]
      conv_lhs => rw [← EReal.coe_toReal hxOpt.apply_ne_top hxOpt.apply_ne_bot]
      rw [EReal.coe_le_coe_iff]; linarith)
    rw [hφ_eq, show t * α = -(|u - ℓ xOpt| + 1) from by dsimp [t]; field_simp [hα_neg.ne]] at hle
    linarith [neg_le_abs (u - ℓ xOpt)]
  have hα_pos : 0 < α := by
    refine hα_nonneg.lt_of_ne' fun hα0 ↦ ?_
    obtain ⟨nSL, hnSL⟩ := hxSL.exists_subgradient
    have hrSL_top : r xSL ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hnSL
    have h1 := hφE (xSL, (r xSL).toReal - (r xOpt).toReal) (by
      simp only [E, mem_ofPred_eq, add_sub_cancel, EReal.coe_toReal hrSL_top (hr.ne_bot xSL),
        le_refl])
    have h2 := hφU (xSL, f 0 xOpt - f 0 xSL - 1) ⟨hxSL.apply_lt, by linarith⟩
    rw [hφ_eq, hα0, mul_zero, add_zero] at h1 h2; linarith
  have hlim : ∀ x : H, IsConstraintsFeasible f x → ℓ x + (f 0 xOpt - f 0 x) * α ≤ u := by
    intro x hx; let θ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let xn : ℕ → H := fun n ↦ (1 - θ n) • x + θ n • xSL
    have hseq : ∀ n : ℕ, ℓ (xn n) + (f 0 xOpt - f 0 (xn n) - θ n) * α < u := fun n ↦ by
      have hθ_pos : 0 < θ n := by positivity
      have hθ_le : θ n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmem : (xn n, f 0 xOpt - f 0 (xn n) - θ n) ∈ U := by
        refine ⟨fun j ↦ ?_, by linarith⟩
        have hcj := (hf_conv j.succ).2 (mem_univ x) (mem_univ xSL) (sub_nonneg.2 hθ_le) hθ_pos.le
          (sub_add_cancel 1 (θ n))
        simp only [smul_eq_mul] at hcj
        have hfx := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hθ_le)
          ((isConstraintsFeasible_iff.1 hx) j.succ j.succ_ne_zero)
        have hfSL := mul_neg_of_pos_of_neg hθ_pos (hxSL.apply_lt j)
        exact hcj.trans_lt (by linarith)
      simpa only [hφ_eq] using hφU _ hmem
    have hθ_lim : Tendsto θ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hx_lim : Tendsto xn atTop (𝓝 x) := by
      simpa [xn] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim).smul_const x).add
        (hθ_lim.smul_const xSL)
    have hL_lim : Tendsto (fun n ↦ ℓ (xn n) + (f 0 xOpt - f 0 (xn n) - θ n) * α) atTop
        (𝓝 (ℓ x + (f 0 xOpt - f 0 x) * α)) := by simpa using
      (ℓ.continuous.continuousAt.tendsto.comp hx_lim).add (((tendsto_const_nhds.sub
        ((hf_cont 0).continuousAt.tendsto.comp hx_lim)).sub hθ_lim).mul_const α)
    exact le_of_tendsto hL_lim (Eventually.of_forall fun n ↦ (hseq n).le)
  have hℓ_xOpt_le : ℓ xOpt ≤ u := by simpa using hlim xOpt hxOpt.feasible
  let nOpt : H := (-α⁻¹) • ((InnerProductSpace.toDual ℝ H).symm ℓ)
  have hnOpt_eq : ∀ z : H, ⟪nOpt, z - xOpt⟫_ℝ = (-α⁻¹) * (ℓ z - ℓ xOpt) := fun z ↦ by
    simp only [nOpt, real_inner_smul_left, inner_sub_right,
      InnerProductSpace.toDual_symm_apply]; ring
  refine ⟨nOpt, (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hr.ne_bot
      hxOpt.apply_ne_top).2 fun x hx_top ↦ ?_, fun x hx ↦ ?_⟩
  · have hE_le := hφE (x, (r x).toReal - (r xOpt).toReal) (by
      simp only [E, mem_ofPred_eq, add_sub_cancel, EReal.coe_toReal hx_top (hr.ne_bot x), le_refl])
    rw [hφ_eq] at hE_le
    have hmul := mul_le_mul_of_nonneg_left (by linarith : ℓ xOpt - ℓ x ≤
      ((r x).toReal - (r xOpt).toReal) * α) (inv_nonneg.2 hα_pos.le)
    rw [innerₗ_apply_apply, real_inner_comm, hnOpt_eq]
    linarith [show α⁻¹ * (((r x).toReal - (r xOpt).toReal) * α) =
      (r x).toReal - (r xOpt).toReal from by field_simp [hα_pos.ne']]
  · have hfeas_le := hlim x hx
    have hmul := mul_le_mul_of_nonneg_left (by linarith : (f 0 xOpt - f 0 x) * α ≤
      ℓ xOpt - ℓ x) (inv_nonneg.2 hα_pos.le)
    rw [relaxedObj_self, relaxedObj_def, hnOpt_eq]
    linarith [show α⁻¹ * ((f 0 xOpt - f 0 x) * α) = f 0 xOpt - f 0 x from by
      field_simp [hα_pos.ne']]

/-- Combined existence/uniqueness of `xOpt` and existence of `nOpt` (`super-results.tex:140`). -/
theorem existsUnique_isConstrainedOpt_and_isOptSubgradient [FiniteDimensional ℝ H]
    {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {μ : ℝ} {xSL : H} (hμ : 0 < μ)
    (hf : IsUniformlyStronglyConvex f μ) (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    (hxSL : IsSlaterPoint f r xSL) :
    ∃! xOpt : H, IsConstrainedOpt f r xOpt ∧ ∃ nOpt : H, IsOptSubgradient f r xOpt nOpt := by
  obtain ⟨xOpt, hxOpt, huniq⟩ := existsUnique_isConstrainedOpt hμ hf hr hconv hlsc hxSL
  obtain ⟨nOpt, hnOpt⟩ := exists_isOptSubgradient hμ hf hr hconv hxSL hxOpt
  exact ⟨xOpt, ⟨hxOpt, nOpt, hnOpt⟩, fun y hy ↦ huniq y hy.1⟩

end ExistenceUniqueness

/-! ### 3. Assumption C and cutoff / blowup constants -/
section AssumptionCDefs

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω]

/-- **Assumption C (`(eq:NonLipschitz-condition)`) at a single point `x`**: under `μ₀`, the
stochastic subgradient second moment at `x` is bounded affinely in `switchGap f r y n_y (s x) x`
with constants `L₀ ^ 2` and `0 ≤ L₁`. -/
def HasSubgradQuadGrowthAt (μ₀ : Measure Ω) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (y n_y : H)
    (L₀ L₁ : ℝ) (x : H) : Prop :=
  0 ≤ L₁ ∧
    (s x = 0 → Integrable (fun ξ ↦ ‖g 0 x ξ + n_y‖ ^ 2) μ₀ ∧
      ∫ ξ, ‖g 0 x ξ + n_y‖ ^ 2 ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y 0 x) ∧
    (s x ≠ 0 → Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀ ∧
      ∫ ξ, ‖g (s x) x ξ‖ ^ 2 ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x)
/-- Definitional unfolding of `HasSubgradQuadGrowthAt`. -/
theorem hasSubgradQuadGrowthAt_def (μ₀ : Measure Ω) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (y n_y : H)
    (L₀ L₁ : ℝ) (x : H) :
    HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x = (0 ≤ L₁ ∧
      (s x = 0 → Integrable (fun ξ ↦ ‖g 0 x ξ + n_y‖ ^ 2) μ₀ ∧
        ∫ ξ, ‖g 0 x ξ + n_y‖ ^ 2 ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y 0 x) ∧
      (s x ≠ 0 → Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀ ∧
        ∫ ξ, ‖g (s x) x ξ‖ ^ 2 ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x)) := rfl
/-- Logical characterization of `HasSubgradQuadGrowthAt`. -/
@[simp, grind =] theorem hasSubgradQuadGrowthAt_iff {μ₀ : Measure Ω} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₁ : ℝ} {x : H} :
    HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x ↔ 0 ≤ L₁ ∧
      (s x = 0 → Integrable (fun ξ ↦ ‖g 0 x ξ + n_y‖ ^ 2) μ₀ ∧
        ∫ ξ, ‖g 0 x ξ + n_y‖ ^ 2 ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y 0 x) ∧
      (s x ≠ 0 → Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀ ∧
        ∫ ξ, ‖g (s x) x ξ‖ ^ 2 ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x) := Iff.rfl
/-- Nonnegativity `0 ≤ L₁` from `HasSubgradQuadGrowthAt`. -/
theorem HasSubgradQuadGrowthAt.nonneg {μ₀ : Measure Ω} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₁ : ℝ} {x : H} (h : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x) : 0 ≤ L₁ := h.1
/-- Second-moment integrability at an objective step `s x = 0`. -/
theorem HasSubgradQuadGrowthAt.integrable_of_eq_zero {μ₀ : Measure Ω} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₁ : ℝ} {x : H} (h : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x)
    (hs : s x = 0) : Integrable (fun ξ ↦ ‖g 0 x ξ + n_y‖ ^ 2) μ₀ := (h.2.1 hs).1
/-- Second-moment integrability at a constraint step `s x ≠ 0`. -/
theorem HasSubgradQuadGrowthAt.integrable_of_ne_zero {μ₀ : Measure Ω} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₁ : ℝ} {x : H} (h : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x)
    (hs : s x ≠ 0) : Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀ := (h.2.2 hs).1
/-- Second-moment quadratic growth bound at an objective step `s x = 0`. -/
theorem HasSubgradQuadGrowthAt.le_of_eq_zero {μ₀ : Measure Ω} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₁ : ℝ} {x : H} (h : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x) (hs : s x = 0) :
    ∫ ξ, ‖g 0 x ξ + n_y‖ ^ 2 ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y 0 x := (h.2.1 hs).2
/-- Second-moment quadratic growth bound at a constraint step `s x ≠ 0`. -/
theorem HasSubgradQuadGrowthAt.le_of_ne_zero {μ₀ : Measure Ω} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₁ : ℝ} {x : H} (h : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x) (hs : s x ≠ 0) :
    ∫ ξ, ‖g (s x) x ξ‖ ^ 2 ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x := (h.2.2 hs).2
/-- Monotonicity of `HasSubgradQuadGrowthAt` in `L₀ ^ 2` (holding `L₁` fixed). -/
theorem HasSubgradQuadGrowthAt.mono {μ₀ : Measure Ω} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₀' L₁ : ℝ} {x : H} (h : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x)
    (hL₀ : L₀ ^ 2 ≤ L₀' ^ 2) : HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀' L₁ x :=
  ⟨h.1, fun hs ↦ ⟨h.integrable_of_eq_zero hs, (h.le_of_eq_zero hs).trans (by linarith)⟩,
    fun hs ↦ ⟨h.integrable_of_ne_zero hs, (h.le_of_ne_zero hs).trans (by linarith)⟩⟩

/-- **Assumption C (`(eq:NonLipschitz-condition)`) along all primal iterates**. -/
def HasSubgradQuadGrowth (μ₀ : Measure Ω) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (y n_y : H)
    (L₀ L₁ : ℝ) (α : ℕ → ℝ) (x₀ : H) : Prop :=
  ∀ (k : ℕ) (ξ : ℕ → Ω), HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ (primalIter r g s α x₀ ξ k)
/-- Definitional unfolding of `HasSubgradQuadGrowth`. -/
theorem hasSubgradQuadGrowth_def (μ₀ : Measure Ω) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (y n_y : H)
    (L₀ L₁ : ℝ) (α : ℕ → ℝ) (x₀ : H) :
    HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀ = (∀ (k : ℕ) (ξ : ℕ → Ω),
      HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ (primalIter r g s α x₀ ξ k)) := rfl
/-- Logical characterization of `HasSubgradQuadGrowth`. -/
@[simp, grind =] theorem hasSubgradQuadGrowth_iff {μ₀ : Measure Ω} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₁ : ℝ} {α : ℕ → ℝ} {x₀ : H} :
    HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀ ↔ ∀ (k : ℕ) (ξ : ℕ → Ω),
      HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ (primalIter r g s α x₀ ξ k) := Iff.rfl
/-- Specialization of `HasSubgradQuadGrowth` to iterate `k` and trajectory `ξ`. -/
theorem HasSubgradQuadGrowth.at_iter {μ₀ : Measure Ω} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₁ : ℝ} {α : ℕ → ℝ} {x₀ : H} (h : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀)
    (k : ℕ) (ξ : ℕ → Ω) :
    HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ (primalIter r g s α x₀ ξ k) := h k ξ

/-- **Divergence cutoff index `T₀` from `(eq:T0)`**: largest `k` with `1 < L₁ * α k`, or `0`. -/
def divergenceCutoff (L₁ : ℝ) (α : ℕ → ℝ) : ℕ :=
  @ite ℕ (BddAbove {k : ℕ | 1 < L₁ * α k}) (Classical.propDecidable _)
    (sSup {k : ℕ | 1 < L₁ * α k}) 0
/-- Definitional unfolding of `divergenceCutoff`. -/
theorem divergenceCutoff_def (L₁ : ℝ) (α : ℕ → ℝ) : divergenceCutoff L₁ α =
    @ite ℕ (BddAbove {k : ℕ | 1 < L₁ * α k}) (Classical.propDecidable _)
      (sSup {k : ℕ | 1 < L₁ * α k}) 0 := rfl

/-- When `L₁ * α k ≤ 1` for every `k`, `divergenceCutoff L₁ α = 0`. -/
theorem divergenceCutoff_eq_zero_of_le {L₁ : ℝ} {α : ℕ → ℝ} (h : ∀ k : ℕ, L₁ * α k ≤ 1) :
    divergenceCutoff L₁ α = 0 := by
  classical
  have he : {k : ℕ | 1 < L₁ * α k} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k (hk : 1 < L₁ * α k) ↦ (h k).not_gt hk
  rw [divergenceCutoff_def, he]
  split_ifs <;> simp

/-- Past `divergenceCutoff L₁ α` (guarded by `BddAbove`), `L₁ * α k ≤ 1`. -/
theorem mul_le_one_of_divergenceCutoff_lt {L₁ : ℝ} {α : ℕ → ℝ}
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) {k : ℕ} (hk : divergenceCutoff L₁ α < k) :
    L₁ * α k ≤ 1 := by
  classical
  rw [divergenceCutoff_def, ite_eq_left_iff.2 (fun h ↦ absurd hbdd h)] at hk
  by_contra! hgt; exact hk.not_ge (le_csSup hbdd hgt)

/-- Per-step blowup term at index `k` inside `(eq:C0)`. -/
def blowupTerm (P : Measure (ℕ → Ω)) (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H)
    (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ) (x₀ yOpt nOpt ySL nSL : H)
    (L₁ : ℝ) (k : ℕ) : ℝ :=
  lam k * max (L₁ * α k - 1) 0 *
    max (∫ ξ, switchGap f r yOpt nOpt (s (primalIter r g s α x₀ ξ k))
        (primalIter r g s α x₀ ξ k) ∂P)
      (∫ ξ, switchGap f r ySL nSL (s (primalIter r g s α x₀ ξ k))
        (primalIter r g s α x₀ ξ k) ∂P)
/-- Definitional unfolding of `blowupTerm`. -/
theorem blowupTerm_def (P : Measure (ℕ → Ω)) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ)
    (x₀ yOpt nOpt ySL nSL : H) (L₁ : ℝ) (k : ℕ) :
    blowupTerm P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ k = lam k * max (L₁ * α k - 1) 0 *
      max (∫ ξ, switchGap f r yOpt nOpt (s (primalIter r g s α x₀ ξ k))
          (primalIter r g s α x₀ ξ k) ∂P)
        (∫ ξ, switchGap f r ySL nSL (s (primalIter r g s α x₀ ξ k))
          (primalIter r g s α x₀ ξ k) ∂P) := rfl
/-- Nonnegativity of `blowupTerm` when `(yOpt, nOpt)` is optimal, `s` is a switching map, and
`0 ≤ lam k`. -/
theorem blowupTerm_nonneg {P : Measure (ℕ → Ω)} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {x₀ yOpt nOpt ySL nSL : H} {L₁ : ℝ} {k : ℕ} (hopt : IsConstrainedOpt f r yOpt)
    (hnOpt : IsOptSubgradient f r yOpt nOpt) (hs : IsSwitchingMap f s) (hlam : 0 ≤ lam k) :
    0 ≤ blowupTerm P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ k := by
  have hint : 0 ≤ ∫ ξ, switchGap f r yOpt nOpt (s (primalIter r g s α x₀ ξ k))
      (primalIter r g s α x₀ ξ k) ∂P := integral_nonneg fun ξ ↦ switchGap_nonneg_of_isOptSubgradient
    hopt hnOpt (fun h0 ↦ (hs.eq_zero_iff _).1 h0) (fun hne ↦ hs.apply_pos_of_ne_zero hne)
  rw [blowupTerm_def]
  exact mul_nonneg (mul_nonneg hlam (le_max_right _ _)) (hint.trans (le_max_left _ _))
/-- Vanishing of `blowupTerm` whenever `L₁ * α k ≤ 1`. -/
theorem blowupTerm_eq_zero_of_mul_le_one (P : Measure (ℕ → Ω)) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ)
    (x₀ yOpt nOpt ySL nSL : H) {L₁ : ℝ} {k : ℕ} (hk : L₁ * α k ≤ 1) :
    blowupTerm P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ k = 0 := by
  rw [blowupTerm_def, max_eq_right (sub_nonpos.2 hk), mul_zero, zero_mul]

/-- **Blowup constant `C₀` from `(eq:C0)`**: `∑' k, blowupTerm ... k`. -/
def blowupConst (P : Measure (ℕ → Ω)) (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H)
    (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ) (x₀ yOpt nOpt ySL nSL : H)
    (L₁ : ℝ) : ℝ :=
  ∑' k : ℕ, blowupTerm P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ k
/-- Definitional unfolding of `blowupConst`. -/
theorem blowupConst_def (P : Measure (ℕ → Ω)) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ)
    (x₀ yOpt nOpt ySL nSL : H) (L₁ : ℝ) :
    blowupConst P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ =
      ∑' k : ℕ, blowupTerm P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ k := rfl
/-- Nonnegativity of `blowupConst`. -/
theorem blowupConst_nonneg {P : Measure (ℕ → Ω)} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {x₀ yOpt nOpt ySL nSL : H} {L₁ : ℝ} (hopt : IsConstrainedOpt f r yOpt)
    (hnOpt : IsOptSubgradient f r yOpt nOpt) (hs : IsSwitchingMap f s)
    (hlam : ∀ k : ℕ, 0 ≤ lam k) : 0 ≤ blowupConst P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ :=
  tsum_nonneg fun k ↦ blowupTerm_nonneg hopt hnOpt hs (hlam k)
/-- When `L₁ * α k ≤ 1` for every `k`, `blowupConst` vanishes. -/
theorem blowupConst_eq_zero_of_le (P : Measure (ℕ → Ω)) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ)
    (x₀ yOpt nOpt ySL nSL : H) {L₁ : ℝ} (h : ∀ k : ℕ, L₁ * α k ≤ 1) :
    blowupConst P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ = 0 := by
  simp [blowupConst_def, blowupTerm_eq_zero_of_mul_le_one P f g r s α lam x₀ yOpt nOpt ySL nSL
    (h _)]

/-- Summability of `blowupTerm` when `{k : ℕ | 1 < L₁ * α k}` is bounded above. -/
theorem summable_blowupTerm_of_bddAbove (P : Measure (ℕ → Ω)) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ)
    (x₀ yOpt nOpt ySL nSL : H) {L₁ : ℝ} (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) :
    Summable (blowupTerm P f g r s α lam x₀ yOpt nOpt ySL nSL L₁) :=
  summable_of_ne_finset_zero (s := Finset.range (divergenceCutoff L₁ α + 1)) fun _ hk ↦
    blowupTerm_eq_zero_of_mul_le_one P f g r s α lam x₀ yOpt nOpt ySL nSL
      (mul_le_one_of_divergenceCutoff_lt hbdd (Nat.succ_le_iff.1 (not_lt.1 (Finset.mem_range.not.1
        hk))))

/-- Reduction of `blowupConst` to a finite sum up to `divergenceCutoff L₁ α` (`(eq:C0)`). -/
theorem blowupConst_eq_sum_range_of_bddAbove (P : Measure (ℕ → Ω)) (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ)
    (x₀ yOpt nOpt ySL nSL : H) {L₁ : ℝ} (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) :
    blowupConst P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ = ∑ k ∈ Finset.range
      (divergenceCutoff L₁ α + 1), blowupTerm P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ k := by
  rw [blowupConst_def]
  refine tsum_eq_sum fun _ hk ↦ blowupTerm_eq_zero_of_mul_le_one P f g r s α lam x₀ yOpt nOpt ySL
    nSL (mul_le_one_of_divergenceCutoff_lt hbdd (Nat.succ_le_iff.1 (not_lt.1
      (Finset.mem_range.not.1 hk))))

/-- Every partial sum of `blowupTerm` is bounded above by `blowupConst`. -/
theorem sum_range_blowupTerm_le_blowupConst {P : Measure (ℕ → Ω)} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {x₀ yOpt nOpt ySL nSL : H} {L₁ : ℝ} (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k})
    (hopt : IsConstrainedOpt f r yOpt) (hnOpt : IsOptSubgradient f r yOpt nOpt)
    (hs : IsSwitchingMap f s) (hlam : ∀ k : ℕ, 0 ≤ lam k) (T : ℕ) :
    (∑ k ∈ Finset.range T, blowupTerm P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ k) ≤
      blowupConst P f g r s α lam x₀ yOpt nOpt ySL nSL L₁ :=
  (summable_blowupTerm_of_bddAbove P f g r s α lam x₀ yOpt nOpt ySL nSL hbdd).sum_le_tsum
    (Finset.range T) fun k _ ↦ blowupTerm_nonneg hopt hnOpt hs (hlam k)

end AssumptionCDefs

/-! ### 4. Verification of Assumption C (`lem:AssumptionC-verification`) -/
section Verification

private lemma integrable_norm_add_sq_of {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {g : Ω → H} (hg1 : Integrable g μ₀) (hg2 : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) μ₀) (w : H) :
    Integrable (fun ξ ↦ ‖g ξ + w‖ ^ 2) μ₀ := by
  rw [show (fun ξ ↦ ‖g ξ + w‖ ^ 2) = fun ξ ↦ (‖g ξ‖ ^ 2 + ‖w‖ ^ 2) +
    ((2 : ℝ) • innerSL ℝ w) (g ξ) from funext fun ξ ↦ by
    simp [norm_add_sq_real, innerSL_apply_apply, real_inner_comm]; ring]
  exact (hg2.add (integrable_const _)).add (((2 : ℝ) • innerSL ℝ w).integrable_comp hg1)

private lemma integral_norm_add_sq_raw {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsProbabilityMeasure μ₀] {g : Ω → H} (hg1 : Integrable g μ₀)
    (hg2 : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) μ₀) (w : H) :
    ∫ ξ, ‖g ξ + w‖ ^ 2 ∂μ₀ =
      (∫ ξ, ‖g ξ‖ ^ 2 ∂μ₀) + ‖w‖ ^ 2 + 2 * ⟪w, ∫ ξ, g ξ ∂μ₀⟫_ℝ := by
  have heq : (fun ξ ↦ ‖g ξ + w‖ ^ 2) = fun ξ ↦ (‖g ξ‖ ^ 2 + ‖w‖ ^ 2) +
    ((2 : ℝ) • innerSL ℝ w) (g ξ) := funext fun ξ ↦ by
    simp [norm_add_sq_real, innerSL_apply_apply, real_inner_comm]; ring
  have hadd1 : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2 + ‖w‖ ^ 2) μ₀ := hg2.add (integrable_const _)
  have hint_w : ∫ ξ, ((2 : ℝ) • innerSL ℝ w) (g ξ) ∂μ₀ = 2 * ⟪w, ∫ ξ, g ξ ∂μ₀⟫_ℝ := by
    rw [((2 : ℝ) • innerSL ℝ w).integral_comp_comm hg1]; simp [smul_apply, innerSL_apply_apply]
  rw [heq, integral_add hadd1 (((2 : ℝ) • innerSL ℝ w).integrable_comp hg1),
    integral_add hg2 (integrable_const _), integral_const, hint_w]
  simp [Measure.real, measure_univ]

/-- **Bochner variance decomposition** on a Hilbert space `H` over a probability measure `μ₀`
(without `SecondCountableTopology`, using `ContinuousLinearMap.integral_comp_comm`). -/
theorem integral_norm_add_sq_eq {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {g : Ω → H}
    (hg1 : Integrable g μ₀) (hg2 : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) μ₀) (w : H) :
    Integrable (fun ξ ↦ ‖g ξ + w‖ ^ 2) μ₀ ∧ ∫ ξ, ‖g ξ + w‖ ^ 2 ∂μ₀ =
      ‖(∫ ξ, g ξ ∂μ₀) + w‖ ^ 2 + ∫ ξ, ‖g ξ - ∫ ξ', g ξ' ∂μ₀‖ ^ 2 ∂μ₀ := by
  refine ⟨integrable_norm_add_sq_of hg1 hg2 w, ?_⟩; set μg : H := ∫ ξ, g ξ ∂μ₀
  have h1 := integral_norm_add_sq_raw hg1 hg2 w
  have h2 := integral_norm_add_sq_raw hg1 hg2 (-μg)
  rw [show (∫ ξ, g ξ ∂μ₀) = μg from rfl, inner_neg_left, norm_neg,
    real_inner_self_eq_norm_sq] at h2
  simp only [← sub_eq_add_neg] at h2; rw [h1, h2, norm_add_sq_real, real_inner_comm μg w]; ring

private lemma tendsto_slope_comp_add_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {g x d : H} (hf : HasFDerivAt f (innerSL ℝ g) x) :
    Tendsto (slope (fun t : ℝ ↦ f (x + t • d)) 0) (𝓝[>] 0) (𝓝 ⟪g, d⟫_ℝ) := by
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hφ : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪g, d⟫_ℝ 0 := by
    simpa [Function.comp_def, innerSL_apply_apply] using
      (by simpa using hf : HasFDerivAt f (innerSL ℝ g) (x + (0 : ℝ) • d)).comp_hasDerivAt 0 hpath
  exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ.hasDerivWithinAt

/-- **Nonconvex subdifferential perturbation bound**: if `f₁` is `M`-Lipschitz (not necessarily
convex), `f₂` has Fréchet gradient `grad₂ x` at `x`, and `v ∈ ∂(f₁ + f₂)(x)`, then
`‖v - grad₂ x‖ ≤ (M : ℝ)`. -/
theorem norm_sub_grad_le_of_lipschitzWith {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f₁ f₂ : H → ℝ} {M : ℝ≥0} {grad₂ : H → H} {x v : H}
    (hf₁ : LipschitzWith M f₁) (hf₂ : HasFDerivAt f₂ (innerSL ℝ (grad₂ x)) x)
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) x) :
    ‖v - grad₂ x‖ ≤ (M : ℝ) := by
  let d : H := v - grad₂ x
  rcases eq_or_ne d 0 with hd0 | hd_ne
  · change ‖d‖ ≤ (M : ℝ); rw [hd0, norm_zero]; exact M.coe_nonneg
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd_ne
    have hbound : ∀ t ∈ Ioi (0 : ℝ), ⟪v, d⟫_ℝ ≤ (M : ℝ) * ‖d‖ +
        slope (fun s : ℝ ↦ f₂ (x + s • d)) 0 t := fun t ht ↦ by
      have ht_pos : 0 < t := ht
      have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun z ↦ f₁ z + f₂ z)).1 hv
        (x + t • d)
      rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left, real_inner_comm] at hsub
      have hlip : f₁ (x + t • d) - f₁ x ≤ (M : ℝ) * (t * ‖d‖) := by
        refine (Real.dist_eq _ _ ▸ le_abs_self _).trans ?_
        simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg ht_pos.le] using
          hf₁.dist_le_mul (x + t • d) x
      rw [show slope (fun s : ℝ ↦ f₂ (x + s • d)) 0 t = (f₂ (x + t • d) - f₂ x) / t from by
        simp [slope_def_field], ← sub_le_iff_le_add', le_div_iff₀' ht_pos]; nlinarith
    have hle : ⟪v, d⟫_ℝ ≤ (M : ℝ) * ‖d‖ + ⟪grad₂ x, d⟫_ℝ := ge_of_tendsto
      ((tendsto_const_nhds (x := (M : ℝ) * ‖d‖)).add (tendsto_slope_comp_add_smul (d := d) hf₂))
      (eventually_nhdsWithin_of_forall hbound)
    have hsq : ‖d‖ ^ 2 ≤ (M : ℝ) * ‖d‖ := by
      rw [show ‖d‖ ^ 2 = ⟪v - grad₂ x, d⟫_ℝ from (real_inner_self_eq_norm_sq d).symm,
        inner_sub_left]; linarith
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hd_pos

/-- **General `HasLipschitzGrad` self-bounding inequality without minimizer existence**: if
`TauCeti.HasLipschitzGrad L φ grad` and `BddBelow (Set.range φ)`, then
`‖grad x‖ ^ 2 ≤ 2 * L * (φ x - sInf (Set.range φ))` for every `x : H`. -/
theorem norm_grad_sq_le_two_mul_sub_sInf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {φ : H → ℝ} {grad : H → H}
    (hφ : TauCeti.HasLipschitzGrad L φ grad) (hbdd : BddBelow (Set.range φ)) (x : H) :
    ‖grad x‖ ^ 2 ≤ 2 * L * (φ x - sInf (Set.range φ)) := by
  rcases hφ.nonneg.eq_or_lt with hL0 | hL_pos
  · have hgrad0 : grad x = 0 := by
      by_contra hne; have hgn : 0 < ‖grad x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
      have hinf_le : sInf (Set.range φ) ≤ φ x := csInf_le hbdd ⟨x, rfl⟩
      let t : ℝ := (φ x - sInf (Set.range φ) + 1) / ‖grad x‖ ^ 2
      have hy_inf : sInf (Set.range φ) ≤ φ (x - t • grad x) := csInf_le hbdd ⟨_, rfl⟩
      have hy_upp := hφ.apply_le_add_inner_add_div_norm_sq x (x - t • grad x)
      rw [← hL0, zero_div, zero_mul, add_zero, sub_sub_cancel_left, inner_neg_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hgn.ne'] at hy_upp
      linarith
    simp [hgrad0, ← hL0]
  · have hy_inf : sInf (Set.range φ) ≤ φ (x - L⁻¹ • grad x) := csInf_le hbdd ⟨_, rfl⟩
    have hy_upp := hφ.apply_le_add_inner_add_div_norm_sq x (x - L⁻¹ • grad x)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le), mul_pow] at hy_upp
    have hmul := mul_le_mul_of_nonneg_left (hy_inf.trans hy_upp) (mul_pos two_pos hL_pos).le
    have hrhs : 2 * L * (φ x + -(L⁻¹ * ‖grad x‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖grad x‖ ^ 2)) =
        2 * L * φ x - ‖grad x‖ ^ 2 := by field_simp [hL_pos.ne']; ring
    linarith

/-- Sum rule for convex `f₁` plus differentiable `f₂`: `v ∈ ∂(f₁ + f₂)(y)` implies
`v - grad₂ y ∈ ∂f₁(y)`. -/
theorem sub_grad_mem_subdifferential_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f₁ f₂ : H → ℝ} {grad₂ : H → H} {y v : H}
    (hf₁ : ConvexOn ℝ Set.univ f₁) (hf₂ : HasFDerivAt f₂ (innerSL ℝ (grad₂ y)) y)
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) y) :
    v - grad₂ y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f₁ z : EReal)) y := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro z
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ⟪v, z - y⟫_ℝ ≤ (f₁ z - f₁ y) +
      slope (fun s : ℝ ↦ f₂ (y + s • (z - y))) 0 t := fun t ht ↦ by
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun w ↦ f₁ w + f₂ w)).1 hv
      (y + t • (z - y))
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left, real_inner_comm] at hsub
    have hc := hf₁.2 (mem_univ y) (mem_univ z) (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • y + t • z = y + t • (z - y) by module, smul_eq_mul, smul_eq_mul] at hc
    rw [show slope (fun s : ℝ ↦ f₂ (y + s • (z - y))) 0 t = (f₂ (y + t • (z - y)) - f₂ y) / t
      from by simp [slope_def_field], ← sub_le_iff_le_add', le_div_iff₀' ht.1]; nlinarith
  have hle : ⟪v, z - y⟫_ℝ ≤ (f₁ z - f₁ y) + ⟪grad₂ y, z - y⟫_ℝ := ge_of_tendsto
    ((tendsto_const_nhds (x := f₁ z - f₁ y)).add (tendsto_slope_comp_add_smul (d := z - y) hf₂))
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)
  rw [innerₗ_apply_apply, real_inner_comm, inner_sub_left]; linarith

/-- Every globally continuous convex real function on a Hilbert space has a nonempty
subdifferential at every point (without finite-dimensionality). -/
theorem exists_subdifferential_of_continuous_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (hcont : Continuous φ) (y : H) :
    (TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) y).Nonempty := by
  let A : Set (H × ℝ) := {p : H × ℝ | φ p.1 < p.2}
  have hA_conv : Convex ℝ A := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    rcases eq_or_lt_of_le ha with rfl | _
    · obtain rfl : b = 1 := (by linarith); simpa using hp₂
    · have hc := hconv.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
      simp only [A, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hp₁ hp₂ hc ⊢; nlinarith
  obtain ⟨ψ, hψ⟩ := geometric_hahn_banach_open_point hA_conv
    (isOpen_lt (hcont.comp continuous_fst) continuous_snd) (by simp [A] : (y, φ y) ∉ A)
  let ℓ : H →L[ℝ] ℝ := ψ.comp (ContinuousLinearMap.inl ℝ H ℝ); let α : ℝ := ψ (0, 1)
  have hψ_eq : ∀ x t, ψ (x, t) = ℓ x + t * α := fun x t ↦ decomp_prod_dual ψ x t
  have hα_pos : 0 < -α := neg_pos.2 (by
    have hlt := hψ (y, φ y + 1) (by simp [A]); rw [hψ_eq, hψ_eq] at hlt; linarith)
  let v : H := (-α)⁻¹ • ((InnerProductSpace.toDual ℝ H).symm ℓ)
  refine ⟨v, (TauCeti.mem_subdifferential_coe_iff (innerₗ H) φ).2 fun x ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ ℓ x + (φ x + ((n : ℝ) + 1)⁻¹) * α) atTop
      (𝓝 (ℓ x + φ x * α)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const α)
  have hbound : ∀ n : ℕ, ℓ x + (φ x + ((n : ℝ) + 1)⁻¹) * α < ℓ y + φ y * α := fun n ↦ by
    simpa only [hψ_eq] using hψ (x, φ x + ((n : ℝ) + 1)⁻¹) (by
      simpa only [A, mem_ofPred_eq, lt_add_iff_pos_right] using
        inv_pos.2 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  have hle := le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hbound n).le)
  have hdiv := mul_le_mul_of_nonneg_left (by linarith : (φ y - φ x) * (-α) ≤ ℓ y - ℓ x)
    (inv_nonneg.2 hα_pos.le)
  rw [← mul_assoc, mul_comm (-α)⁻¹, mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one] at hdiv
  have hv_eq : ∀ z : H, ⟪v, z⟫_ℝ = (-α)⁻¹ * ℓ z := fun z ↦ by
    simp [v, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right, hv_eq, hv_eq]; linarith

section SmoothSplitMinorant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth split minorant `\hat h_y` / `\hat f_s` from `appendix.tex`:
`f₂ x + f₁ y + ⟪g_y - grad₂ y, x - y⟫_ℝ + c_shift`. -/
def smoothSplitMinorant (f₁ f₂ : H → ℝ) (grad₂ : H → H) (y g_y : H) (c_shift : ℝ) (x : H) : ℝ :=
  f₂ x + f₁ y + ⟪g_y - grad₂ y, x - y⟫_ℝ + c_shift

/-- Definitional unfolding of `smoothSplitMinorant`. -/
theorem smoothSplitMinorant_def (f₁ f₂ : H → ℝ) (grad₂ : H → H) (y g_y : H) (c_shift : ℝ)
    (x : H) :
    smoothSplitMinorant f₁ f₂ grad₂ y g_y c_shift x =
      f₂ x + f₁ y + ⟪g_y - grad₂ y, x - y⟫_ℝ + c_shift := rfl

/-- Evaluating `smoothSplitMinorant` at `y` recovers `f₂ y + f₁ y + c_shift`. -/
@[simp, grind =] theorem smoothSplitMinorant_self (f₁ f₂ : H → ℝ) (grad₂ : H → H) (y g_y : H)
    (c_shift : ℝ) : smoothSplitMinorant f₁ f₂ grad₂ y g_y c_shift y = f₂ y + f₁ y + c_shift := by
  simp [smoothSplitMinorant_def]

/-- `smoothSplitMinorant` inherits `L`-smoothness from `f₂` with shifted gradient
`fun x ↦ grad₂ x + (g_y - grad₂ y)`. -/
theorem hasLipschitzGrad_smoothSplitMinorant (f₁ : H → ℝ) {f₂ : H → ℝ} {grad₂ : H → H} {L : ℝ}
    (hf₂ : TauCeti.HasLipschitzGrad L f₂ grad₂) (y g_y : H) (c_shift : ℝ) :
    TauCeti.HasLipschitzGrad L (smoothSplitMinorant f₁ f₂ grad₂ y g_y c_shift)
      (fun x ↦ grad₂ x + (g_y - grad₂ y)) := by
  refine ⟨hf₂.nonneg, fun x ↦ ?_, fun x z ↦
    (by simpa [add_sub_add_right_eq_sub] using hf₂.lipschitz x z)⟩
  have hlin : HasFDerivAt (fun w : H ↦ ⟪g_y - grad₂ y, w - y⟫_ℝ) (innerSL ℝ (g_y - grad₂ y)) x :=
    ((innerSL ℝ (g_y - grad₂ y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  exact ((((hf₂.hasFDerivAt x).add_const (f₁ y)).add hlin).add_const c_shift).congr_fderiv
    (by ext w; simp [innerSL_apply_apply])

/-- Under convexity of `f₁` (Appendix A minorant note), `smoothSplitMinorant` minorizes the
(linearly tilted) composite objective `f₁ x + f₂ x + c_shift + ⟪n_y, x - y⟫_ℝ`. -/
theorem smoothSplitMinorant_le_of_convexOn {f₁ f₂ : H → ℝ} {grad₂ : H → H} {y g_y n_y : H}
    (c_shift : ℝ) (hf₁ : ConvexOn ℝ Set.univ f₁) (hf₂ : HasFDerivAt f₂ (innerSL ℝ (grad₂ y)) y)
    (hg : g_y - n_y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) y)
    (x : H) : smoothSplitMinorant f₁ f₂ grad₂ y g_y c_shift x ≤
      f₁ x + f₂ x + c_shift + ⟪n_y, x - y⟫_ℝ := by
  have htan := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f₁).1
    (sub_grad_mem_subdifferential_of_convexOn hf₁ hf₂ hg) x
  rw [innerₗ_apply_apply, real_inner_comm] at htan; rw [smoothSplitMinorant_def]
  have hin : ⟪g_y - grad₂ y, x - y⟫_ℝ = ⟪(g_y - n_y) - grad₂ y, x - y⟫_ℝ + ⟪n_y, x - y⟫_ℝ := by
    rw [show g_y - grad₂ y = ((g_y - n_y) - grad₂ y) + n_y by abel, inner_add_left]
  linarith

private lemma strongConvex_lipschitz_minorant_lower_bound {f₁ f₂ : H → ℝ} {M : ℝ≥0} {μ : ℝ}
    (hμ : 0 < μ) (hf₁ : LipschitzWith M f₁)
    (hf_sc : StrongConvexOn Set.univ μ (fun z ↦ f₁ z + f₂ z)) {y v w : H}
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) y)
    {A : ℝ} (hA : ‖v + w‖ + (M : ℝ) ≤ A) (z : H) :
    -(A ^ 2 / (2 * μ)) ≤ f₂ z - f₂ y + ⟪w, z - y⟫_ℝ := by
  have hsc := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential hf_sc hv z
  have hlip : f₁ z - f₁ y ≤ (M : ℝ) * ‖z - y‖ :=
    ((Real.dist_eq _ _ ▸ le_abs_self _).trans (by simpa [dist_eq_norm] using hf₁.dist_le_mul z y))
  have hcs : -⟪v + w, z - y⟫_ℝ ≤ ‖v + w‖ * ‖z - y‖ := by
    rw [← inner_neg_left, ← norm_neg (v + w)]; exact real_inner_le_norm _ _
  have hbound : (‖v + w‖ + (M : ℝ)) * ‖z - y‖ ≤ A * ‖z - y‖ :=
    mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have hsq : 0 ≤ μ / 2 * (‖z - y‖ - A / μ) ^ 2 := by positivity
  have hexp : μ / 2 * (‖z - y‖ - A / μ) ^ 2 =
      μ / 2 * ‖z - y‖ ^ 2 - A * ‖z - y‖ + A ^ 2 / (2 * μ) := by field_simp [hμ.ne']; ring
  have hin : ⟪v, z - y⟫_ℝ + ⟪w, z - y⟫_ℝ = ⟪v + w, z - y⟫_ℝ := (inner_add_left _ _ _).symm
  nlinarith

/-- Under `μ`-strong convexity (`0 < μ`) of `f₁ + f₂` with `M`-Lipschitz `f₁` and `L`-smooth `f₂`,
`smoothSplitMinorant` is automatically bounded below on `H` (without finite-dimensionality). -/
theorem bddBelow_smoothSplitMinorant_of_strongConvexOn [CompleteSpace H] {f₁ f₂ : H → ℝ}
    {grad₂ : H → H} {M : ℝ≥0} {L μ : ℝ} (hμ : 0 < μ) (hf₁ : LipschitzWith M f₁)
    (hf₂ : TauCeti.HasLipschitzGrad L f₂ grad₂)
    (hf_sc : StrongConvexOn Set.univ μ (fun z ↦ f₁ z + f₂ z)) (y g_y : H) (c_shift : ℝ) :
    BddBelow (Set.range (smoothSplitMinorant f₁ f₂ grad₂ y g_y c_shift)) := by
  obtain ⟨v, hv⟩ := exists_subdifferential_of_continuous_convex
    (hf_sc.convexOn (fun _ ↦ by positivity)) (hf₁.continuous.add hf₂.continuous) y
  let A : ℝ := ‖v + (g_y - grad₂ y)‖ + (M : ℝ)
  refine ⟨f₂ y + f₁ y + c_shift - A ^ 2 / (2 * μ), by rintro _ ⟨x, rfl⟩; exact (by
    have hlow := strongConvex_lipschitz_minorant_lower_bound hμ hf₁ hf_sc hv (le_refl A) x
    rw [smoothSplitMinorant_def]; linarith)⟩

end SmoothSplitMinorant

section AssumptionCVerification

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma norm_add_sub_sq_le_three (a b c : H) :
    ‖a + b - c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have hsq : ‖a + b - c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ c).trans (add_le_add (norm_add_le a b) le_rfl)) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma hasSubgradQuadGrowthAt_of_mean_sq_bound [CompleteSpace H] [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {m : ℕ} {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {L₀ L₁ σ : ℝ} (hL₁ : 0 ≤ L₁) {x : H} (hg_int₁ : Integrable (g (s x) x) μ₀)
    (hg_int₂ : Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀)
    (hg_var : ∫ ξ, ‖g (s x) x ξ - ∫ ξ', g (s x) x ξ' ∂μ₀‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (h0 : s x = 0 →
      ‖(∫ ξ, g 0 x ξ ∂μ₀) + n_y‖ ^ 2 + σ ^ 2 ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y 0 x)
    (h1 : s x ≠ 0 →
      ‖∫ ξ, g (s x) x ξ ∂μ₀‖ ^ 2 + σ ^ 2 ≤ L₀ ^ 2 + L₁ * switchGap f r y n_y (s x) x) :
    HasSubgradQuadGrowthAt μ₀ f g r s y n_y L₀ L₁ x := by
  refine ⟨hL₁, fun hs0 ↦ ?_, fun hs_ne ↦ ?_⟩
  · obtain ⟨hint, hvar⟩ := integral_norm_add_sq_eq (hs0 ▸ hg_int₁) (hs0 ▸ hg_int₂) n_y
    have hvar' : ∫ ξ, ‖g 0 x ξ - ∫ ξ', g 0 x ξ' ∂μ₀‖ ^ 2 ∂μ₀ ≤ σ ^ 2 := by simpa [hs0] using hg_var
    exact ⟨hint, by linarith [h0 hs0]⟩
  · obtain ⟨hint, hvar⟩ := integral_norm_add_sq_eq hg_int₁ hg_int₂ 0
    simp only [add_zero] at hint hvar; exact ⟨hint, by linarith [h1 hs_ne]⟩

private lemma norm_add_sq_le_convex_split {f f₁ f₂ : H → ℝ} {grad₂ : H → H} {M : ℝ≥0}
    {L M_gap c_shift : ℝ} (hf₁_lip : LipschitzWith M f₁) (hf₁_conv : ConvexOn ℝ Set.univ f₁)
    (hf₂ : TauCeti.HasLipschitzGrad L f₂ grad₂) (hf_eq : ∀ z, f z = f₁ z + f₂ z) {x y v g_y n : H}
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hgy : g_y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y)
    (hBdd : BddBelow (Set.range (smoothSplitMinorant f₁ f₂ grad₂ y (g_y + n) c_shift)))
    (hGap : f y + c_shift -
      sInf (Set.range (smoothSplitMinorant f₁ f₂ grad₂ y (g_y + n) c_shift)) ≤ M_gap) :
    ‖v + n‖ ^ 2 ≤ 6 * (M : ℝ) ^ 2 + 6 * L * M_gap + 6 * L * (f x - f y + ⟪n, x - y⟫_ℝ) := by
  have hL0 : 0 ≤ L := hf₂.nonneg
  have hv_norm : ‖v - grad₂ x‖ ≤ (M : ℝ) :=
    norm_sub_grad_le_of_lipschitzWith hf₁_lip (hf₂.hasFDerivAt x) (by simpa only [hf_eq] using hv)
  have hgy_sub : g_y ∈ TauCeti.subdifferential (innerₗ H)
      (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) y := by simpa only [hf_eq] using hgy
  have hgy_norm : ‖g_y - grad₂ y‖ ≤ (M : ℝ) :=
    norm_sub_grad_le_of_lipschitzWith hf₁_lip (hf₂.hasFDerivAt y) hgy_sub
  let hHat := smoothSplitMinorant f₁ f₂ grad₂ y (g_y + n) c_shift
  have hgrad_sq : ‖grad₂ x + (g_y + n - grad₂ y)‖ ^ 2 ≤ 2 * L * (hHat x - sInf (Set.range hHat)) :=
    norm_grad_sq_le_two_mul_sub_sInf (hasLipschitzGrad_smoothSplitMinorant f₁ hf₂ y (g_y +
      n) c_shift)
      hBdd x
  have hhHat_le : hHat x ≤ f x + c_shift + ⟪n, x - y⟫_ℝ := by
    simpa only [hHat, hf_eq x] using smoothSplitMinorant_le_of_convexOn (g_y := g_y + n)
      (n_y := n) c_shift hf₁_conv (hf₂.hasFDerivAt y)
      (by simpa only [add_sub_cancel_right] using hgy_sub) x
  have hv_sq : ‖v + n‖ ^ 2 ≤ 3 * ‖grad₂ x + (g_y + n - grad₂ y)‖ ^ 2 +
      3 * ‖v - grad₂ x‖ ^ 2 + 3 * ‖g_y - grad₂ y‖ ^ 2 :=
    (show v + n = (grad₂ x + (g_y + n - grad₂ y)) + (v - grad₂ x) - (g_y - grad₂ y) by abel) ▸
      norm_add_sub_sq_le_three _ _ _
  have hnorm1 : ‖v - grad₂ x‖ ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
  have hnorm2 : ‖g_y - grad₂ y‖ ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgy_norm 2
  have hmulL : 3 * (2 * L * (hHat x - sInf (Set.range hHat))) ≤
      6 * L * ((f x - f y + ⟪n, x - y⟫_ℝ) + M_gap) := by nlinarith
  linarith

/-- **Verification of Assumption C (`lem:AssumptionC-verification`), Regime 1 (convex `f₁`,
exact `appendix.tex` constants)**: when `f i = f₁ i + f₂ i` with `f₁ i` `M`-Lipschitz and
convex, `f₂ i` `L`-smooth, and `M_gap` bounds `h_y(y) - inf \hat h_y` and `f i y - inf \hat f_i`,
`HasSubgradQuadGrowthAt` holds with `L₀ = √(6 * M^2 + σ^2 + 6 * L * M_gap)` and `L₁ = 6 * L`. -/
theorem assumptionC_of_lipschitz_add_hasLipschitzGrad_convex [CompleteSpace H] [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {m : ℕ} {f f₁ f₂ : Fin (m + 1) → H → ℝ}
    {grad₂ : Fin (m + 1) → H → H} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {y n_y : H} {L σ M_gap : ℝ} {M : ℝ≥0} {g_y : Fin (m + 1) → H}
    (hf₁_lip : ∀ i, LipschitzWith M (f₁ i)) (hf₁_conv : ∀ i, ConvexOn ℝ Set.univ (f₁ i))
    (hf₂ : ∀ i, TauCeti.HasLipschitzGrad L (f₂ i) (grad₂ i))
    (hf_eq : ∀ i z, f i z = f₁ i z + f₂ i z)
    (hg_y : ∀ i, g_y i ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) y)
    (hBdd0 : BddBelow (Set.range (smoothSplitMinorant (f₁ 0) (f₂ 0) (grad₂ 0) y (g_y 0 + n_y)
      (r y).toReal)))
    (hGap0 : relaxedObj (f 0) r y n_y y -
      sInf (Set.range (smoothSplitMinorant (f₁ 0) (f₂ 0) (grad₂ 0) y (g_y 0 + n_y) (r y).toReal)) ≤
        M_gap)
    (hBddSucc : ∀ j : Fin m, BddBelow (Set.range (smoothSplitMinorant (f₁ j.succ) (f₂ j.succ)
      (grad₂ j.succ) y (g_y j.succ) 0)))
    (hGapSucc : ∀ j : Fin m, f j.succ y -
      sInf (Set.range (smoothSplitMinorant (f₁ j.succ) (f₂ j.succ) (grad₂ j.succ) y (g_y j.succ)
        0)) ≤ M_gap)
    {x : H} (hg_int₁ : Integrable (g (s x) x) μ₀)
    (hg_int₂ : Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀)
    (hg_sub : (∫ ξ, g (s x) x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x)
    (hg_var : ∫ ξ, ‖g (s x) x ξ - ∫ ξ', g (s x) x ξ' ∂μ₀‖ ^ 2 ∂μ₀ ≤ σ ^ 2) :
    HasSubgradQuadGrowthAt μ₀ f g r s y n_y
      (Real.sqrt (6 * (M : ℝ) ^ 2 + σ ^ 2 + 6 * L * M_gap)) (6 * L) x := by
  have hL0 : 0 ≤ L := (hf₂ 0).nonneg
  have hM_gap_nonneg : 0 ≤ M_gap := by
    have hinf := csInf_le hBdd0 ⟨y, rfl⟩
    simp only [smoothSplitMinorant_self] at hinf; rw [relaxedObj_self, hf_eq 0 y] at hGap0; linarith
  have hsq : Real.sqrt (6 * (M : ℝ) ^ 2 + σ ^ 2 + 6 * L * M_gap) ^ 2 =
      6 * (M : ℝ) ^ 2 + σ ^ 2 + 6 * L * M_gap := Real.sq_sqrt (by positivity)
  refine hasSubgradQuadGrowthAt_of_mean_sq_bound (by positivity) hg_int₁ hg_int₂ hg_var
    (fun hs0 ↦ ?_) (fun hs_ne ↦ ?_)
  · have hbound := norm_add_sq_le_convex_split (n := n_y) (hf₁_lip 0) (hf₁_conv 0) (hf₂ 0)
      (hf_eq 0) (hs0 ▸ hg_sub) (hg_y 0) hBdd0 (by simpa only [relaxedObj_self] using hGap0)
    rw [hsq, switchGap_zero, relaxedObj_self, relaxedObj_def]; linarith
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hs_ne
    have hbound := norm_add_sq_le_convex_split (n := 0) (hf₁_lip j.succ) (hf₁_conv j.succ)
      (hf₂ j.succ) (hf_eq j.succ) (hj ▸ hg_sub) (hg_y j.succ)
      (by simpa only [add_zero] using hBddSucc j) (by simpa only [add_zero] using hGapSucc j)
    simp only [add_zero, inner_zero_left] at hbound
    rw [hsq, switchGap_of_ne_zero f r y n_y hs_ne x, ← hj]; linarith

/-- Strong-convexity corollary of `assumptionC_of_lipschitz_add_hasLipschitzGrad_convex`:
when `0 < μ` and `IsUniformlyStronglyConvex f μ`, existence of `g_y`, `BddBelow`, and finite
`M_gap` are discharged automatically without finite-dimensionality. -/
theorem exists_assumptionC_of_lipschitz_add_hasLipschitzGrad_convex [CompleteSpace H]
    [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {m : ℕ}
    {f f₁ f₂ : Fin (m + 1) → H → ℝ} {grad₂ : Fin (m + 1) → H → H}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H}
    {μ L σ : ℝ} {M : ℝ≥0} (hμ : 0 < μ) (hf_sc : IsUniformlyStronglyConvex f μ)
    (hf₁_lip : ∀ i, LipschitzWith M (f₁ i)) (hf₁_conv : ∀ i, ConvexOn ℝ Set.univ (f₁ i))
    (hf₂ : ∀ i, TauCeti.HasLipschitzGrad L (f₂ i) (grad₂ i))
    (hf_eq : ∀ i z, f i z = f₁ i z + f₂ i z)
    (hg_oracle : ∀ x : H, Integrable (g (s x) x) μ₀ ∧
      Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀ ∧
      (∫ ξ, g (s x) x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x ∧
      ∫ ξ, ‖g (s x) x ξ - ∫ ξ', g (s x) x ξ' ∂μ₀‖ ^ 2 ∂μ₀ ≤ σ ^ 2) :
    ∃ M_gap : ℝ, 0 ≤ M_gap ∧ ∀ x : H, HasSubgradQuadGrowthAt μ₀ f g r s y n_y
      (Real.sqrt (6 * (M : ℝ) ^ 2 + σ ^ 2 + 6 * L * M_gap)) (6 * L) x := by
  have hf_cont : ∀ i : Fin (m + 1), Continuous (f i) := fun i ↦ (show f i = fun z ↦
    f₁ i z + f₂ i z from funext (hf_eq i)) ▸ (hf₁_lip i).continuous.add (hf₂ i).continuous
  choose g_y hg_y using fun i : Fin (m + 1) ↦ exists_subdifferential_of_continuous_convex
    ((hf_sc i).convexOn (fun _ ↦ by positivity)) (hf_cont i) y
  have hBdd0 := bddBelow_smoothSplitMinorant_of_strongConvexOn hμ (hf₁_lip 0) (hf₂ 0)
    (by simpa only [funext (hf_eq 0)] using hf_sc 0) y (g_y 0 + n_y) (r y).toReal
  have hBddSucc : ∀ j : Fin m, BddBelow (Set.range (smoothSplitMinorant (f₁ j.succ) (f₂ j.succ)
      (grad₂ j.succ) y (g_y j.succ) 0)) := fun j ↦ bddBelow_smoothSplitMinorant_of_strongConvexOn
    hμ (hf₁_lip j.succ) (hf₂ j.succ) (by simpa only [funext (hf_eq j.succ)] using hf_sc j.succ) y
    (g_y j.succ) 0
  let gaps : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then relaxedObj (f 0) r y n_y y -
      sInf (Set.range (smoothSplitMinorant (f₁ 0) (f₂ 0) (grad₂ 0) y (g_y 0 + n_y) (r y).toReal))
    else f i y - sInf (Set.range (smoothSplitMinorant (f₁ i) (f₂ i) (grad₂ i) y (g_y i) 0))
  let M_gap : ℝ := Finset.univ.sup' Finset.univ_nonempty gaps
  have h0_mem : 0 ≤ gaps 0 := by
    simp only [gaps, ↓reduceIte, relaxedObj_self]; have hinf := csInf_le hBdd0 ⟨y, rfl⟩
    simp only [smoothSplitMinorant_self] at hinf; rw [hf_eq 0 y]; linarith
  refine ⟨M_gap, h0_mem.trans (Finset.le_sup' gaps (Finset.mem_univ 0)), fun x ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hg_oracle x
  exact assumptionC_of_lipschitz_add_hasLipschitzGrad_convex hf₁_lip hf₁_conv hf₂ hf_eq hg_y hBdd0
    (by simpa only [gaps, ↓reduceIte] using Finset.le_sup' gaps (Finset.mem_univ 0)) hBddSucc
    (fun j ↦ by
      simpa only [gaps, ite_eq_right_iff.2 (fun h ↦ absurd h j.succ_ne_zero)] using
        Finset.le_sup' gaps (Finset.mem_univ j.succ)) h1 h2 h3 h4

private lemma norm_add_sq_le_nonconvex_split [CompleteSpace H] {f f₁ f₂ : H → ℝ} {grad₂ : H → H}
    {M : ℝ≥0} {L μ D_y : ℝ} (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ f)
    (hf₁ : LipschitzWith M f₁) (hf₂ : TauCeti.HasLipschitzGrad L f₂ grad₂)
    (hf_eq : ∀ z, f z = f₁ z + f₂ z) {x y v n : H}
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hDn : ‖grad₂ y + n‖ ≤ D_y) :
    ‖v + n‖ ^ 2 ≤ 2 * (M : ℝ) ^ 2 +
      2 * L * (((M : ℝ) + D_y) ^ 2 + 4 * (M : ℝ) ^ 2 + (2 * (M : ℝ) + D_y) ^ 2) / μ +
      6 * L * (f x - f y + ⟪n, x - y⟫_ℝ) := by
  have hL0 : 0 ≤ L := hf₂.nonneg; have hD0 : 0 ≤ D_y := (norm_nonneg _).trans hDn
  have hv_norm : ‖v - grad₂ x‖ ≤ (M : ℝ) :=
    norm_sub_grad_le_of_lipschitzWith hf₁ (hf₂.hasFDerivAt x) (by simpa only [hf_eq] using hv)
  have hv_sq : ‖v + n‖ ^ 2 ≤ 2 * (M : ℝ) ^ 2 + 2 * ‖grad₂ x + n‖ ^ 2 := by
    have h2 := (show v + n = (v - grad₂ x) + (grad₂ x + n) by abel) ▸
      norm_add_sq_le_two (v - grad₂ x) (grad₂ x + n)
    linarith [pow_le_pow_left₀ (norm_nonneg _) hv_norm 2]
  obtain ⟨g_y, hgy⟩ := exists_subdifferential_of_continuous_convex
    (hf_sc.convexOn (fun _ ↦ by positivity))
    ((show f = fun z ↦ f₁ z + f₂ z from funext hf_eq) ▸ hf₁.continuous.add hf₂.continuous) y
  have hgy_norm : ‖g_y - grad₂ y‖ ≤ (M : ℝ) :=
    norm_sub_grad_le_of_lipschitzWith hf₁ (hf₂.hasFDerivAt y) (by simpa only [hf_eq] using hgy)
  have hgn_norm : ‖g_y + n‖ ≤ (M : ℝ) + D_y := (show g_y + n = (g_y - grad₂ y) + (grad₂ y + n)
    by abel) ▸ (norm_add_le _ _).trans (add_le_add hgy_norm hDn)
  let ψ : H → ℝ := fun z ↦ f₂ z - f₂ y + ⟪n, z - y⟫_ℝ
  have hψ_sm : TauCeti.HasLipschitzGrad L ψ (fun z ↦ grad₂ z + n) :=
    ⟨hL0, fun z ↦ (((hf₂.hasFDerivAt z).sub_const (f₂ y)).add (((innerSL ℝ n).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const y)).congr_fderiv (ContinuousLinearMap.comp_id _))).congr_fderiv
      (by ext w; simp), fun z w ↦ by simpa [add_sub_add_right_eq_sub] using hf₂.lipschitz z w⟩
  have hψ_low : ∀ z : H, -((2 * (M : ℝ) + D_y) ^ 2 / (2 * μ)) ≤ ψ z := fun z ↦
    strongConvex_lipschitz_minorant_lower_bound hμ hf₁ (by simpa only [funext hf_eq] using hf_sc)
      (by simpa only [hf_eq] using hgy) (by linarith) z
  have hinf_ge : -((2 * (M : ℝ) + D_y) ^ 2 / (2 * μ)) ≤ sInf (Set.range ψ) :=
    le_csInf (Set.range_nonempty ψ) (by rintro _ ⟨z, rfl⟩; exact hψ_low z)
  have hgrad_sq : ‖grad₂ x + n‖ ^ 2 ≤ 2 * L * (ψ x + (2 * (M : ℝ) + D_y) ^ 2 / (2 * μ)) :=
    (norm_grad_sq_le_two_mul_sub_sInf hψ_sm ⟨_, by rintro _ ⟨z, rfl⟩; exact hψ_low z⟩ x).trans
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg zero_le_two hL0))
  have hf₁_yx : f₁ y - f₁ x ≤ (M : ℝ) * ‖x - y‖ := (Real.dist_eq _ _ ▸ le_abs_self _).trans
    (by simpa [dist_eq_norm, norm_sub_rev] using hf₁.dist_le_mul y x)
  have hψ_gap : ψ x ≤ (f x - f y + ⟪n, x - y⟫_ℝ) + (M : ℝ) * ‖x - y‖ := by
    have hfx := hf_eq x; have hfy := hf_eq y; dsimp [ψ]; linarith
  have hsc_x : μ / 2 * ‖x - y‖ ^ 2 ≤ (f x - f y + ⟪n, x - y⟫_ℝ) + ((M : ℝ) + D_y) * ‖x - y‖ := by
    have hsc := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential hf_sc hgy x
    have hcs : -⟪g_y + n, x - y⟫_ℝ ≤ ((M : ℝ) + D_y) * ‖x - y‖ :=
      (show -⟪g_y + n, x - y⟫_ℝ ≤ ‖g_y + n‖ * ‖x - y‖ by
        rw [← inner_neg_left, ← norm_neg]; exact real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hgn_norm (norm_nonneg _))
    have hin : ⟪g_y, x - y⟫_ℝ + ⟪n, x - y⟫_ℝ = ⟪g_y + n, x - y⟫_ℝ := (inner_add_left _ _ _).symm
    linarith
  have hexp1 : 0 ≤ μ / 4 * ‖x - y‖ ^ 2 - ((M : ℝ) + D_y) * ‖x - y‖ + ((M : ℝ) + D_y) ^ 2 / μ := by
    rw [show μ / 4 * ‖x - y‖ ^ 2 - ((M : ℝ) + D_y) * ‖x - y‖ + ((M : ℝ) + D_y) ^ 2 / μ =
      μ / 4 * (‖x - y‖ - 2 * ((M : ℝ) + D_y) / μ) ^ 2 from by field_simp [hμ.ne']; ring]
    positivity
  have hexp2 : 0 ≤ L * μ / 2 * ‖x - y‖ ^ 2 - 4 * L * (M : ℝ) * ‖x - y‖ +
      8 * L * (M : ℝ) ^ 2 / μ := by
    rw [show L * μ / 2 * ‖x - y‖ ^ 2 - 4 * L * (M : ℝ) * ‖x - y‖ + 8 * L * (M : ℝ) ^ 2 / μ =
      L * μ / 2 * (‖x - y‖ - 4 * (M : ℝ) / μ) ^ 2 from by field_simp [hμ.ne']; ring]
    positivity
  have hL_quad : L * μ / 2 * ‖x - y‖ ^ 2 ≤
      2 * L * (f x - f y + ⟪n, x - y⟫_ℝ) + 2 * L * ((M : ℝ) + D_y) ^ 2 / μ := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith : μ / 4 * ‖x - y‖ ^ 2 ≤
      (f x - f y + ⟪n, x - y⟫_ℝ) + ((M : ℝ) + D_y) ^ 2 / μ) (mul_nonneg zero_le_two hL0)
    have h1 : 2 * L * (μ / 4 * ‖x - y‖ ^ 2) = L * μ / 2 * ‖x - y‖ ^ 2 := by ring
    have h2 : 2 * L * ((f x - f y + ⟪n, x - y⟫_ℝ) + ((M : ℝ) + D_y) ^ 2 / μ) =
        2 * L * (f x - f y + ⟪n, x - y⟫_ℝ) + 2 * L * ((M : ℝ) + D_y) ^ 2 / μ := by ring
    linarith
  have h2grad : 2 * ‖grad₂ x + n‖ ^ 2 ≤ 4 * L * (f x - f y + ⟪n, x - y⟫_ℝ) +
      4 * L * (M : ℝ) * ‖x - y‖ + 2 * L * (2 * (M : ℝ) + D_y) ^ 2 / μ := by
    have h4 := mul_le_mul_of_nonneg_left hψ_gap (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL0)
    have h1 : 2 * (2 * L * (ψ x + (2 * (M : ℝ) + D_y) ^ 2 / (2 * μ))) =
        4 * L * ψ x + 2 * L * (2 * (M : ℝ) + D_y) ^ 2 / μ := by ring
    have h2 : 4 * L * (f x - f y + ⟪n, x - y⟫_ℝ + (M : ℝ) * ‖x - y‖) =
        4 * L * (f x - f y + ⟪n, x - y⟫_ℝ) + 4 * L * (M : ℝ) * ‖x - y‖ := by ring
    linarith
  linarith [show 2 * L * (((M : ℝ) + D_y) ^ 2 + 4 * (M : ℝ) ^ 2 + (2 * (M : ℝ) + D_y) ^ 2) / μ =
    2 * L * ((M : ℝ) + D_y) ^ 2 / μ + 8 * L * (M : ℝ) ^ 2 / μ +
      2 * L * (2 * (M : ℝ) + D_y) ^ 2 / μ from by ring]

/-- **Verification of Assumption C (`lem:AssumptionC-verification`), Regime 2 (Appendix A minorant
note, without convexity of `f₁`)**: under `0 < μ`, `IsUniformlyStronglyConvex f μ`, `M`-Lipschitz
`f₁`, and `L`-smooth `f₂`, `HasSubgradQuadGrowthAt` holds with `L₁ = 6 * L` and explicit
`L₀ ^ 2`. -/
theorem assumptionC_of_lipschitz_add_hasLipschitzGrad [CompleteSpace H] [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {m : ℕ} {f f₁ f₂ : Fin (m + 1) → H → ℝ}
    {grad₂ : Fin (m + 1) → H → H} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {y n_y : H} {μ L σ : ℝ} {M : ℝ≥0} (hμ : 0 < μ)
    (hf_sc : IsUniformlyStronglyConvex f μ) (hf₁ : ∀ i, LipschitzWith M (f₁ i))
    (hf₂ : ∀ i, TauCeti.HasLipschitzGrad L (f₂ i) (grad₂ i))
    (hf_eq : ∀ i z, f i z = f₁ i z + f₂ i z)
    {x : H} (hg_int₁ : Integrable (g (s x) x) μ₀)
    (hg_int₂ : Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀)
    (hg_sub : (∫ ξ, g (s x) x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x)
    (hg_var : ∫ ξ, ‖g (s x) x ξ - ∫ ξ', g (s x) x ξ' ∂μ₀‖ ^ 2 ∂μ₀ ≤ σ ^ 2) :
    let D_y : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦
      if i = 0 then ‖grad₂ 0 y + n_y‖ else ‖grad₂ i y‖
    HasSubgradQuadGrowthAt μ₀ f g r s y n_y (Real.sqrt (2 * (M : ℝ) ^ 2 + σ ^ 2 +
      2 * L * (((M : ℝ) + D_y) ^ 2 + 4 * (M : ℝ) ^ 2 + (2 * (M : ℝ) + D_y) ^ 2) / μ))
      (6 * L) x := by
  intro D_y; have hL0 : 0 ≤ L := (hf₂ 0).nonneg
  have hsq : Real.sqrt (2 * (M : ℝ) ^ 2 + σ ^ 2 + 2 * L * (((M : ℝ) + D_y) ^ 2 +
      4 * (M : ℝ) ^ 2 + (2 * (M : ℝ) + D_y) ^ 2) / μ) ^ 2 = 2 * (M : ℝ) ^ 2 + σ ^ 2 + 2 * L *
      (((M : ℝ) + D_y) ^ 2 + 4 * (M : ℝ) ^ 2 + (2 * (M : ℝ) + D_y) ^ 2) / μ :=
    Real.sq_sqrt (by positivity)
  refine hasSubgradQuadGrowthAt_of_mean_sq_bound (by positivity) hg_int₁ hg_int₂ hg_var
    (fun hs0 ↦ ?_) (fun hs_ne ↦ ?_)
  · have hDn : ‖grad₂ 0 y + n_y‖ ≤ D_y := by
      simpa only [D_y, ↓reduceIte] using Finset.le_sup' (fun i : Fin (m + 1) ↦
        if i = 0 then ‖grad₂ 0 y + n_y‖ else ‖grad₂ i y‖) (Finset.mem_univ 0)
    have hbound := norm_add_sq_le_nonconvex_split hμ (hf_sc 0) (hf₁ 0) (hf₂ 0) (hf_eq 0)
      (hs0 ▸ hg_sub) hDn
    rw [hsq, switchGap_zero, relaxedObj_def, relaxedObj_self]; linarith
  · have hDn : ‖grad₂ (s x) y + 0‖ ≤ D_y := by
      simpa only [D_y, add_zero, ite_eq_right_iff.2 (fun h ↦ absurd h hs_ne)] using Finset.le_sup'
        (fun i : Fin (m + 1) ↦ if i = 0 then ‖grad₂ 0 y + n_y‖ else ‖grad₂ i y‖)
        (Finset.mem_univ (s x))
    have hbound := norm_add_sq_le_nonconvex_split hμ (hf_sc (s x)) (hf₁ (s x)) (hf₂ (s x))
      (hf_eq (s x)) hg_sub hDn
    simp only [add_zero, inner_zero_left] at hbound
    rw [hsq, switchGap_of_ne_zero f r y n_y hs_ne x]; linarith

/-- Joint two-point `lem:AssumptionC-verification` (`super-results.tex:181–183`) for convex `f₁`:
establishes `HasSubgradQuadGrowth` for both `(yOpt, nOpt)` and `(ySL, nSL)` with shared
`(L₀, 6 * L)`. -/
theorem exists_assumptionC_of_lipschitz_add_hasLipschitzGrad_convex_pair [CompleteSpace H]
    [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {m : ℕ}
    {f f₁ f₂ : Fin (m + 1) → H → ℝ} {grad₂ : Fin (m + 1) → H → H}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)}
    (yOpt nOpt ySL nSL : H) {μ L σ : ℝ} {M : ℝ≥0} (hμ : 0 < μ)
    (hf_sc : IsUniformlyStronglyConvex f μ) (hf₁_lip : ∀ i, LipschitzWith M (f₁ i))
    (hf₁_conv : ∀ i, ConvexOn ℝ Set.univ (f₁ i))
    (hf₂ : ∀ i, TauCeti.HasLipschitzGrad L (f₂ i) (grad₂ i))
    (hf_eq : ∀ i z, f i z = f₁ i z + f₂ i z)
    (hg_oracle : ∀ x : H, Integrable (g (s x) x) μ₀ ∧
      Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀ ∧
      (∫ ξ, g (s x) x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x ∧
      ∫ ξ, ‖g (s x) x ξ - ∫ ξ', g (s x) x ξ' ∂μ₀‖ ^ 2 ∂μ₀ ≤ σ ^ 2) :
    ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ (α : ℕ → ℝ) (x₀ : H),
      HasSubgradQuadGrowth μ₀ f g r s yOpt nOpt L₀ (6 * L) α x₀ ∧
        HasSubgradQuadGrowth μ₀ f g r s ySL nSL L₀ (6 * L) α x₀ := by
  obtain ⟨M₁, hM₁, h1⟩ := exists_assumptionC_of_lipschitz_add_hasLipschitzGrad_convex hμ hf_sc
    hf₁_lip hf₁_conv hf₂ hf_eq hg_oracle (y := yOpt) (n_y := nOpt)
  obtain ⟨M₂, hM₂, h2⟩ := exists_assumptionC_of_lipschitz_add_hasLipschitzGrad_convex hμ hf_sc
    hf₁_lip hf₁_conv hf₂ hf_eq hg_oracle (y := ySL) (n_y := nSL)
  have hL0 : 0 ≤ L := (hf₂ 0).nonneg
  let L₀ : ℝ := Real.sqrt (6 * (M : ℝ) ^ 2 + σ ^ 2 + 6 * L * max M₁ M₂)
  have hL₀_sq : L₀ ^ 2 = 6 * (M : ℝ) ^ 2 + σ ^ 2 + 6 * L * max M₁ M₂ := Real.sq_sqrt (by positivity)
  refine ⟨L₀, Real.sqrt_nonneg _, fun α x₀ ↦ ⟨fun k ξ ↦ (h1 _).mono ?_, fun k ξ ↦ (h2 _).mono ?_⟩⟩
  · rw [Real.sq_sqrt (by positivity), hL₀_sq]; gcongr; exact le_max_left _ _
  · rw [Real.sq_sqrt (by positivity), hL₀_sq]; gcongr; exact le_max_right _ _

/-- Joint two-point `lem:AssumptionC-verification` (`super-results.tex:181–183`) without convexity
of `f₁`: establishes `HasSubgradQuadGrowth` for both `(yOpt, nOpt)` and `(ySL, nSL)` with shared
`(L₀, 6 * L)`. -/
theorem exists_assumptionC_of_lipschitz_add_hasLipschitzGrad_pair [CompleteSpace H]
    [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {m : ℕ}
    {f f₁ f₂ : Fin (m + 1) → H → ℝ} {grad₂ : Fin (m + 1) → H → H}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)}
    (yOpt nOpt ySL nSL : H) {μ L σ : ℝ} {M : ℝ≥0} (hμ : 0 < μ)
    (hf_sc : IsUniformlyStronglyConvex f μ) (hf₁ : ∀ i, LipschitzWith M (f₁ i))
    (hf₂ : ∀ i, TauCeti.HasLipschitzGrad L (f₂ i) (grad₂ i))
    (hf_eq : ∀ i z, f i z = f₁ i z + f₂ i z)
    (hg_oracle : ∀ x : H, Integrable (g (s x) x) μ₀ ∧
      Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀ ∧
      (∫ ξ, g (s x) x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x ∧
      ∫ ξ, ‖g (s x) x ξ - ∫ ξ', g (s x) x ξ' ∂μ₀‖ ^ 2 ∂μ₀ ≤ σ ^ 2) :
    ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ (α : ℕ → ℝ) (x₀ : H),
      HasSubgradQuadGrowth μ₀ f g r s yOpt nOpt L₀ (6 * L) α x₀ ∧
        HasSubgradQuadGrowth μ₀ f g r s ySL nSL L₀ (6 * L) α x₀ := by
  let D_Opt : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦
    if i = 0 then ‖grad₂ 0 yOpt + nOpt‖ else ‖grad₂ i yOpt‖
  let D_SL : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦
    if i = 0 then ‖grad₂ 0 ySL + nSL‖ else ‖grad₂ i ySL‖
  let D : ℝ := max D_Opt D_SL
  have hD_Opt_nonneg : 0 ≤ D_Opt := (norm_nonneg (grad₂ 0 yOpt + nOpt)).trans (le_trans (by simp)
    (Finset.le_sup' (fun i : Fin (m + 1) ↦ if i = 0 then ‖grad₂ 0 yOpt + nOpt‖ else ‖grad₂ i yOpt‖)
      (Finset.mem_univ 0)))
  have hD_SL_nonneg : 0 ≤ D_SL := (norm_nonneg (grad₂ 0 ySL + nSL)).trans (le_trans (by simp)
    (Finset.le_sup' (fun i : Fin (m + 1) ↦ if i = 0 then ‖grad₂ 0 ySL + nSL‖ else ‖grad₂ i ySL‖)
      (Finset.mem_univ 0)))
  have hL0 : 0 ≤ L := (hf₂ 0).nonneg
  let L₀ : ℝ := Real.sqrt (2 * (M : ℝ) ^ 2 + σ ^ 2 +
    2 * L * (((M : ℝ) + D) ^ 2 + 4 * (M : ℝ) ^ 2 + (2 * (M : ℝ) + D) ^ 2) / μ)
  have hL₀_sq : L₀ ^ 2 = 2 * (M : ℝ) ^ 2 + σ ^ 2 +
      2 * L * (((M : ℝ) + D) ^ 2 + 4 * (M : ℝ) ^ 2 + (2 * (M : ℝ) + D) ^ 2) / μ :=
    Real.sq_sqrt (by positivity)
  refine ⟨L₀, Real.sqrt_nonneg _, fun α x₀ ↦ ⟨fun k ξ ↦ ?_, fun k ξ ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hg_oracle (primalIter r g s α x₀ ξ k)
    exact (assumptionC_of_lipschitz_add_hasLipschitzGrad hμ hf_sc hf₁ hf₂ hf_eq h1 h2 h3 h4).mono
      (by rw [Real.sq_sqrt (by positivity), hL₀_sq]; dsimp only [D]
          gcongr <;> exact le_max_left D_Opt D_SL)
  · obtain ⟨h1, h2, h3, h4⟩ := hg_oracle (primalIter r g s α x₀ ξ k)
    exact (assumptionC_of_lipschitz_add_hasLipschitzGrad hμ hf_sc hf₁ hf₂ hf_eq h1 h2 h3 h4).mono
      (by rw [Real.sq_sqrt (by positivity), hL₀_sq]; dsimp only [D]
          gcongr <;> exact le_max_right D_Opt D_SL)

/-- **Verification of Assumption C (`lem:AssumptionC-verification`), Regime 3
(Lipschitz functions)**: if `f i` is `M`-Lipschitz, `HasSubgradQuadGrowthAt` holds with
`L₁ = 0` and `L₀ = √(2 * M^2 + 2 * ‖n_y‖^2 + σ^2)` (without finite-dimensionality). -/
theorem assumptionC_of_lipschitz [CompleteSpace H] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsProbabilityMeasure μ₀] {m : ℕ} {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {r : H → EReal} {s : H → Fin (m + 1)} (y n_y : H) {σ : ℝ} {M : ℝ≥0}
    (hf : ∀ i, LipschitzWith M (f i)) {x : H} (hg_int₁ : Integrable (g (s x) x) μ₀)
    (hg_int₂ : Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀)
    (hg_sub : (∫ ξ, g (s x) x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x)
    (hg_var : ∫ ξ, ‖g (s x) x ξ - ∫ ξ', g (s x) x ξ' ∂μ₀‖ ^ 2 ∂μ₀ ≤ σ ^ 2) :
    HasSubgradQuadGrowthAt μ₀ f g r s y n_y
      (Real.sqrt (2 * (M : ℝ) ^ 2 + 2 * ‖n_y‖ ^ 2 + σ ^ 2)) 0 x := by
  have hsq : Real.sqrt (2 * (M : ℝ) ^ 2 + 2 * ‖n_y‖ ^ 2 + σ ^ 2) ^ 2 =
      2 * (M : ℝ) ^ 2 + 2 * ‖n_y‖ ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hzero_fd : HasFDerivAt (fun _ : H ↦ (0 : ℝ)) (innerSL ℝ ((fun _ : H ↦ (0 : H)) x)) x :=
    by simpa using hasFDerivAt_const (0 : ℝ) x
  have hnorm_le : ∀ idx : Fin (m + 1),
      (∫ ξ, g idx x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f idx z : EReal)) x →
      ‖∫ ξ, g idx x ξ ∂μ₀‖ ^ 2 ≤ (M : ℝ) ^ 2 := fun idx hsub ↦ by
    have hn : ‖∫ ξ, g idx x ξ ∂μ₀‖ ≤ (M : ℝ) := by
      simpa only [sub_zero] using norm_sub_grad_le_of_lipschitzWith (grad₂ := fun _ ↦ (0 : H))
        (hf idx) hzero_fd (by simpa only [add_zero] using hsub)
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  refine hasSubgradQuadGrowthAt_of_mean_sq_bound le_rfl hg_int₁ hg_int₂ hg_var
    (fun hs0 ↦ ?_) (fun _ ↦ ?_)
  · have h2 := norm_add_sq_le_two (∫ ξ, g 0 x ξ ∂μ₀) n_y
    have hv2 := hnorm_le 0 (hs0 ▸ hg_sub); rw [hsq, zero_mul, add_zero]; linarith
  · have hv2 := hnorm_le (s x) hg_sub
    rw [hsq, zero_mul, add_zero]; nlinarith [sq_nonneg (M : ℝ), sq_nonneg ‖n_y‖]

/-- Joint two-point specialization of `assumptionC_of_lipschitz` for both `(yOpt, nOpt)` and
`(ySL, nSL)` with unified constant `L₀ = √(2 * M^2 + 2 * max ‖nOpt‖^2 ‖nSL‖^2 + σ^2)`. -/
theorem assumptionC_of_lipschitz_pair [CompleteSpace H] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsProbabilityMeasure μ₀] {m : ℕ} {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {r : H → EReal} {s : H → Fin (m + 1)} (yOpt nOpt ySL nSL : H) {σ : ℝ} {M : ℝ≥0}
    (hf : ∀ i, LipschitzWith M (f i)) {x : H} (hg_int₁ : Integrable (g (s x) x) μ₀)
    (hg_int₂ : Integrable (fun ξ ↦ ‖g (s x) x ξ‖ ^ 2) μ₀)
    (hg_sub : (∫ ξ, g (s x) x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f (s x) z : EReal)) x)
    (hg_var : ∫ ξ, ‖g (s x) x ξ - ∫ ξ', g (s x) x ξ' ∂μ₀‖ ^ 2 ∂μ₀ ≤ σ ^ 2) :
    let L₀ := Real.sqrt (2 * (M : ℝ) ^ 2 + 2 * max (‖nOpt‖ ^ 2) (‖nSL‖ ^ 2) + σ ^ 2)
    HasSubgradQuadGrowthAt μ₀ f g r s yOpt nOpt L₀ 0 x ∧
      HasSubgradQuadGrowthAt μ₀ f g r s ySL nSL L₀ 0 x := by
  intro L₀; have hL₀_sq : L₀ ^ 2 = 2 * (M : ℝ) ^ 2 + 2 * max (‖nOpt‖ ^ 2) (‖nSL‖ ^ 2) + σ ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨(assumptionC_of_lipschitz yOpt nOpt hf hg_int₁ hg_int₂ hg_sub hg_var).mono ?_,
    (assumptionC_of_lipschitz ySL nSL hf hg_int₁ hg_int₂ hg_sub hg_var).mono ?_⟩
  · rw [Real.sq_sqrt (by positivity), hL₀_sq]; gcongr; exact le_max_left _ _
  · rw [Real.sq_sqrt (by positivity), hL₀_sq]; gcongr; exact le_max_right _ _

/-- **Verification of Assumption C (`lem:AssumptionC-verification`), Regime 4 (unconstrained
`L`-smooth optimization with zero variance)**: for `m = 0`, `r = 0`, `n_y = 0`,
`HasLipschitzGrad L (f 0) grad`, and minimizer `y`, holds with `L₀ = 0`, `L₁ = 2 * L`. -/
theorem assumptionC_of_hasLipschitzGrad_unconstrained [CompleteSpace H] [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {f : Fin 1 → H → ℝ} {grad : H → H}
    {g : Fin 1 → H → Ω → H} {s : H → Fin 1} {y : H} {L : ℝ}
    (hf0 : TauCeti.HasLipschitzGrad L (f 0) grad) (hy : IsMinOn (f 0) Set.univ y) {x : H}
    (hg_int₁ : Integrable (g 0 x) μ₀) (hg_int₂ : Integrable (fun ξ ↦ ‖g 0 x ξ‖ ^ 2) μ₀)
    (hg_mean : ∫ ξ, g 0 x ξ ∂μ₀ = grad x)
    (hg_var : ∫ ξ, ‖g 0 x ξ - ∫ ξ', g 0 x ξ' ∂μ₀‖ ^ 2 ∂μ₀ ≤ 0) :
    HasSubgradQuadGrowthAt μ₀ f g (0 : H → EReal) s y 0 0 (2 * L) x := by
  have hL0 : 0 ≤ L := hf0.nonneg
  refine hasSubgradQuadGrowthAt_of_mean_sq_bound (σ := 0) (by positivity)
    (by simpa only [Subsingleton.elim (s x) 0] using hg_int₁)
    (by simpa only [Subsingleton.elim (s x) 0] using hg_int₂)
    (by simpa only [Subsingleton.elim (s x) 0, zero_pow two_ne_zero] using hg_var)
    (fun _ ↦ ?_) (fun hs_ne ↦ absurd (Subsingleton.elim (s x) 0) hs_ne)
  have hsb := hf0.norm_grad_sq_le_two_mul_sub_of_isMin hy x
  rw [hg_mean, zero_pow two_ne_zero, add_zero, zero_add, switchGap_zero, relaxedObj_def,
    relaxedObj_self]
  simp only [Pi.zero_apply, EReal.toReal_zero, inner_zero_left, add_zero]; linarith

/-- Deterministic exact-oracle specialization of `assumptionC_of_hasLipschitzGrad_unconstrained`. -/
theorem assumptionC_of_hasLipschitzGrad_unconstrained_det [CompleteSpace H] [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {f : Fin 1 → H → ℝ} {grad : H → H}
    {g : Fin 1 → H → Ω → H} {s : H → Fin 1} {y : H} {L : ℝ}
    (hf0 : TauCeti.HasLipschitzGrad L (f 0) grad) (hy : IsMinOn (f 0) Set.univ y) {x : H}
    (hg_det : ∀ ξ : Ω, g 0 x ξ = grad x) :
    HasSubgradQuadGrowthAt μ₀ f g (0 : H → EReal) s y 0 0 (2 * L) x := by
  have hg_mean : ∫ ξ, g 0 x ξ ∂μ₀ = grad x := by simp [funext hg_det]
  exact assumptionC_of_hasLipschitzGrad_unconstrained hf0 hy ((funext hg_det) ▸ integrable_const _)
    (by rw [show (fun ξ ↦ ‖g 0 x ξ‖ ^ 2) = fun _ ↦ ‖grad x‖ ^ 2 from funext fun ξ ↦ by
      rw [hg_det ξ]]; exact integrable_const _) hg_mean (by rw [show (fun ξ ↦
      ‖g 0 x ξ - ∫ ξ', g 0 x ξ' ∂μ₀‖ ^ 2) = fun _ ↦ (0 : ℝ) from funext fun ξ ↦ by
      simp [hg_det ξ, hg_mean], integral_zero])

end AssumptionCVerification
end Verification

/-! ### 5. Appendix A minorant note counterexample and `[Nontrivial H]` witnesses -/
section Witnesses

/-- **Appendix A minorant note (`super-results.tex:181–183`, `appendix.tex:4, 18–22`)**: with
`f₁ x = Real.cos x` (`1`-Lipschitz, nonconvex) and `f₂ x = 2 * x ^ 2` (`4`-smooth), `f₁ + f₂` is
`3`-strongly convex and `0 ∈ ∂(f₁ + f₂)(0)`, yet `0 - grad₂ 0 ∉ ∂f₁(0)` and at `x = Real.pi`
the smooth split minorant strictly exceeds `f₁ x + f₂ x`, showing both the sum-rule inclusion
and `h_y ≥ \hat h_y` (`f_s ≥ \hat f_s`) require convexity of `f₁`. -/
theorem nonconvex_f1_appendix_ineq_counterexample :
    let f₁ : ℝ → ℝ := Real.cos
    let f₂ : ℝ → ℝ := fun x ↦ 2 * x ^ 2
    let grad₂ : ℝ → ℝ := fun x ↦ 4 * x
    StrongConvexOn Set.univ 3 (f₁ + f₂) ∧ LipschitzWith 1 f₁ ∧ TauCeti.HasLipschitzGrad 4 f₂ grad₂ ∧
      (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun x ↦ ((f₁ x + f₂ x : ℝ) : EReal)) 0 ∧
      (0 : ℝ) - grad₂ 0 ∉ TauCeti.subdifferential (innerₗ ℝ) (fun x ↦ (f₁ x : EReal)) 0 ∧
      f₁ Real.pi + f₂ Real.pi < smoothSplitMinorant f₁ f₂ grad₂ 0 0 0 Real.pi := by
  intro f₁ f₂ grad₂
  have hd2 : ∀ x : ℝ, HasDerivAt f₂ (grad₂ x) x := fun x ↦ by
    convert ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)) using 1; ring
  have hd1 : ∀ x : ℝ, HasDerivAt (f₁ + f₂) (-Real.sin x + 4 * x) x := fun x ↦
    (Real.hasDerivAt_cos x).add (hd2 x)
  have hsc : StrongConvexOn Set.univ 3 (f₁ + f₂) :=
    PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge convex_univ
      (fun x _ ↦ hd1 x) (fun x _ ↦ (Real.hasDerivAt_sin x).neg.add (by
        simpa using (hasDerivAt_id x).const_mul (4 : ℝ)))
      fun x _ ↦ by linarith [Real.cos_le_one x]
  have hf₂_sm : TauCeti.HasLipschitzGrad 4 f₂ grad₂ := ⟨by norm_num, fun x ↦
    (hd2 x).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
      simp [grad₂, innerSL_apply_apply, mul_comm]), fun x y ↦ by
    simp only [grad₂, ← mul_sub, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      le_refl]⟩
  have h0_sub : (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun x ↦ ((f₁ x + f₂ x : ℝ) : EReal)) 0 := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    have hfd0 : HasFDerivAt (f₁ + f₂) (innerSL ℝ (0 : ℝ)) 0 := (by
      have h0 := (hd1 0).hasFDerivAt; simp only [Real.sin_zero, neg_zero, mul_zero, add_zero] at h0
      exact h0.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp))
    have hsc0 := hsc.add_inner_add_half_le_of_hasFDerivAt (g := fun _ ↦ (0 : ℝ)) hfd0 z
    simp only [Pi.add_apply, inner_zero_left, innerₗ_apply_apply, inner_zero_right] at hsc0 ⊢
    nlinarith [sq_nonneg ‖z - 0‖]
  have hnot_sub : (0 : ℝ) - grad₂ 0 ∉
      TauCeti.subdifferential (innerₗ ℝ) (fun x ↦ (f₁ x : EReal)) 0 := fun hmem ↦ by
    have hpi := (TauCeti.mem_subdifferential_coe_iff (innerₗ ℝ) f₁).1 hmem Real.pi
    simp only [f₁, grad₂, mul_zero, sub_zero, innerₗ_apply_apply, inner_zero_right, Real.cos_zero,
      Real.cos_pi, add_zero] at hpi; linarith
  have hlt : f₁ Real.pi + f₂ Real.pi < smoothSplitMinorant f₁ f₂ grad₂ 0 0 0 Real.pi := by
    simp only [f₁, f₂, grad₂, smoothSplitMinorant_def, Real.cos_pi, Real.cos_zero, mul_zero,
      sub_zero, inner_zero_left, add_zero]; linarith
  exact ⟨hsc, Real.lipschitzWith_cos, hf₂_sm, h0_sub, hnot_sub, hlt⟩

section NontrivialWitnesses
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]

/-- `[Nontrivial H]` positive and negative witness for `IsUniformlyStronglyConvex`. -/
theorem exists_isUniformlyStronglyConvex_and_not :
    ∃ (f : Fin 2 → H → ℝ) (μ : ℝ), 0 < μ ∧ IsUniformlyStronglyConvex f μ ∧
      ∃ f' : Fin 2 → H → ℝ, ¬ IsUniformlyStronglyConvex f' μ := by
  refine ⟨fun _ x ↦ quadAnchor 0 1 0 x, 1, zero_lt_one, fun i ↦ strongConvexOn_quadAnchor 0 1 0,
    fun _ _ ↦ 0, fun hbad ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h2 := (hbad 0).2 (mem_univ (0 : H)) (mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [zero_sub, norm_neg, smul_zero] at h2; nlinarith [sq_pos_of_pos (norm_pos_iff.2 hv)]

/-- `[Nontrivial H]` positive and negative witness for `IsSlaterPoint`. -/
theorem exists_isSlaterPoint_and_not :
    ∃ (f : Fin 2 → H → ℝ) (r : H → EReal), (∃ xSL : H, IsSlaterPoint f r xSL) ∧
      (∃ xBad : H, IsConstraintsFeasible f xBad ∧ ¬ IsSlaterPoint f r xBad) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : Fin 2 → H → ℝ := fun i x ↦ if i = 0 then ‖x‖ ^ 2 / 2 else ‖x‖ ^ 2 - ‖v‖ ^ 2
  refine ⟨f, 0, ⟨0, ⟨⟨0, (TauCeti.mem_subdifferential_iff (innerₗ H)).2
    ⟨by simp, by simp, fun z ↦ by simp [innerₗ_apply_apply]⟩⟩,
    fun j ↦ by simp [Fin.eq_zero j, f, norm_pos_iff.2 hv]⟩⟩, ⟨v, fun j ↦ by simp [Fin.eq_zero j, f],
    fun hbad ↦ by have hlt := hbad.apply_lt 0; simp [f] at hlt⟩⟩

/-- `[Nontrivial H]` positive and negative witness for `IsOptSubgradient`. -/
theorem exists_isOptSubgradient_and_not :
    ∃ (f : Fin 2 → H → ℝ) (r : H → EReal) (xOpt nOpt nBad : H),
      IsConstrainedOpt f r xOpt ∧ IsOptSubgradient f r xOpt nOpt ∧
        ¬ IsOptSubgradient f r xOpt nBad := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : Fin 2 → H → ℝ := fun i x ↦ if i = 0 then ‖x‖ ^ 2 / 2 + ⟪v, x⟫_ℝ else ‖x‖ ^ 2 - ‖v‖ ^ 2
  let r : H → EReal := fun x ↦ if x = 0 then (0 : EReal) else ⊤
  refine ⟨f, r, 0, -v, 0, ⟨fun j ↦ by simp [Fin.eq_zero j, f], by simp [r], by simp [r], fun x _ ↦
    by by_cases hx : x = 0 <;> simp [r, hx]⟩, ⟨(TauCeti.mem_subdifferential_iff (innerₗ H)).2
    ⟨by simp [r], by simp [r], fun z ↦ by by_cases hz : z = 0 <;> simp [r, hz]⟩, fun x _ ↦ ?_⟩,
    fun hbad ↦ ?_⟩
  · rw [relaxedObj_self, relaxedObj_def]
    simp only [f, ↓reduceIte, r, EReal.toReal_zero, sub_zero, inner_neg_left, add_zero, norm_zero,
      zero_pow two_ne_zero, zero_div, inner_zero_right]; linarith [sq_nonneg ‖x‖]
  · let xHalf : H := -((1 / 2 : ℝ) • v)
    have hle := hbad.apply_le (x := xHalf) fun j ↦ by
      simp only [Fin.eq_zero j, Fin.succ_zero_eq_one, f, one_ne_zero, ↓reduceIte, xHalf, norm_neg,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, sub_nonpos]
      nlinarith [sq_nonneg ‖v‖]
    rw [relaxedObj_self, relaxedObj_def] at hle
    simp only [f, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_div, inner_zero_right, add_zero,
      r, EReal.toReal_zero, inner_zero_left, xHalf, norm_neg, norm_smul, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hle
    nlinarith [sq_pos_of_pos (norm_pos_iff.2 hv)]

/-- `[Nontrivial H]` positive and negative witness for `HasSubgradQuadGrowthAt`. -/
theorem exists_hasSubgradQuadGrowthAt_and_not :
    ∃ (μ₀ : Measure Bool) (f : Fin 1 → H → ℝ) (g : Fin 1 → H → Bool → H) (s : H → Fin 1),
      IsProbabilityMeasure μ₀ ∧ (∀ x : H, HasSubgradQuadGrowthAt μ₀ f g 0 s 0 0 0 2 x) ∧
      ∃ x : H, ¬ HasSubgradQuadGrowthAt μ₀ f g 0 s 0 0 0 1 x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let μ₀ : Measure Bool := Measure.dirac true; let f : Fin 1 → H → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
  let g : Fin 1 → H → Bool → H := fun _ x _ ↦ x; let s : H → Fin 1 := fun _ ↦ 0
  refine ⟨μ₀, f, g, s, inferInstance, fun x ↦ ⟨by norm_num, fun _ ↦
    ⟨integrable_dirac eNorm_lt_top, by simp [μ₀, g, f]; linarith⟩,
    fun hs_ne ↦ absurd (Fin.eq_zero (s x)) hs_ne⟩, v, fun hbad ↦ ?_⟩
  have hle := hbad.le_of_eq_zero rfl
  simp only [μ₀, g, add_zero, integral_dirac, zero_pow two_ne_zero, zero_add, switchGap_zero,
    relaxedObj_def, f, Pi.zero_apply, EReal.toReal_zero, inner_zero_left, norm_zero, zero_div,
    sub_zero, one_mul] at hle
  linarith [sq_pos_of_pos (norm_pos_iff.2 hv)]

end NontrivialWitnesses
end Witnesses
end Papers.arxiv_2305_17323
end
end
