module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, Giovanni Bruccola, Gabriele
   Scrivanti, The Hung Tran, "Forward-Backward algorithms for weakly convex problems",
   arXiv:2303.14021 (v1), https://arxiv.org/abs/2303.14021. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalEpsSubdiff

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Problem Formulation, Preliminaries, and Proximal Subdifferential Properties

Formalizes Sections 1 and 2 of Bednarczuk, Bruccola, Scrivanti, and Tran, *Forward-Backward
algorithms for weakly convex problems* (`arXiv:2303.14021v1`,
`13_arxiv.tex`), strictly inside
`namespace Papers.arxiv_2303_14021` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `compositeObjective`, `shiftedNonsmooth`, `shiftedSmooth`, `shiftedSmoothGrad`,
  `compositeObjective_shifted_eq`, `isWeaklyConvexEReal_shiftedNonsmooth`,
  `isGammaRho_shiftedNonsmooth`, `convexOn_shiftedSmooth`, `hasLipschitzGrad_shiftedSmooth`:
  composite problem `\eqref{eq: ourproblem}` and quadratic-shift reformulation
  `\eqref{eq: ourproblem0}`.
* `setNeighborhood`, `mem_setNeighborhood_iff_infDist_lt`, `effectiveDom`, `multivaluedDom`,
  `absQuadPenalty`, `absQuadPenalty_add_sq_eq_max`, `isGammaRho_absQuadPenalty`,
  `not_isWeaklyConvexEReal_absQuadPenalty_of_lt`: neighborhood and domain notation, and Example 1.
* `prop_subdiff_a`, `prop_subdiff_a_global`, `not_prop_subdiff_a_unrestricted`, `prop_subdiff_b_i`,
  `prop_subdiff_b_ii`, `prop_subdiff_c`: Proposition 1 together with a
  counterexample on `U = (-1, 1) ⊂ ℝ` to unrestricted `y ∈ X` quantification in `(a.ii)`.
* `multivaluedDom_proxEpsSubdiff_zero_subset`, `multivaluedDom_proxEpsSubdiff_eq_effectiveDom`:
  Definition 2 and effective-domain equality (`13_arxiv.tex:533`).

## Source correspondence

Anchored to `13_arxiv.tex` (`arXiv:2303.14021v1`):

* `\label{eq: ourproblem}` (`13_arxiv.tex:215`), `\label{eq: ourproblem0}` (`13_arxiv.tex:226`):
  `compositeObjective`, `shiftedNonsmooth`, `shiftedSmooth`, `shiftedSmoothGrad`,
  `compositeObjective_shifted_eq`, `isWeaklyConvexEReal_shiftedNonsmooth`,
  `isGammaRho_shiftedNonsmooth`, `convexOn_shiftedSmooth`, `hasLipschitzGrad_shiftedSmooth`.
* `\label{def:paraconvexity}` (`13_arxiv.tex:332`), `\label{ex: weak convexity}`
  (`13_arxiv.tex:346`): `VariationalAnalysis.IsWeaklyConvexEReal`, `absQuadPenalty`,
  `absQuadPenalty_add_sq_eq_max`, `isGammaRho_absQuadPenalty`,
  `not_isWeaklyConvexEReal_absQuadPenalty_of_lt`.
* `\label{prop:subdiff}` (`13_arxiv.tex:441`): `prop_subdiff_a`, `prop_subdiff_a_global`,
  `not_prop_subdiff_a_unrestricted`, `prop_subdiff_b_i`, `prop_subdiff_b_ii`, `prop_subdiff_c`.
* `\label{def:eps:prox_subdiff}` (`13_arxiv.tex:494`) and `13_arxiv.tex:533`:
  `VariationalAnalysis.proxEpsSubdiff`, `multivaluedDom_proxEpsSubdiff_zero_subset`,
  `multivaluedDom_proxEpsSubdiff_eq_effectiveDom`.

## Formalization notes

* Proposition 1(a) (`\label{prop:subdiff}`, `13_arxiv.tex:446–453`): `(a.i)` restricts `ρ`-weak
  convexity to `U`, whereas `(a.ii)` quantifies over all `y ∈ X`. Disproved on `U = (-1, 1) ⊂ ℝ`
  by `not_prop_subdiff_a_unrestricted`; repaired on `U` in `prop_subdiff_a` and globally in
  `prop_subdiff_a_global`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_14021

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Composite problem and quadratic-shift reformulation -/

section ProblemReformulation

/-- Extended-real composite objective `(f + g)(x) = f(x) + g(x)` for `f : X → EReal` and
`g : X → ℝ`. -/
def compositeObjective {X : Type*} (f : X → EReal) (g : X → ℝ) (x : X) : EReal :=
  f x + (g x : EReal)

/-- Definitional unfolding of `compositeObjective`. -/
theorem compositeObjective_def {X : Type*} (f : X → EReal) (g : X → ℝ) :
    compositeObjective f g = fun x ↦ f x + (g x : EReal) := rfl

@[simp, grind =]
theorem compositeObjective_apply {X : Type*} (f : X → EReal) (g : X → ℝ) (x : X) :
    compositeObjective f g x = f x + (g x : EReal) := rfl

/-- Quadratically shifted nonsmooth component `f(x) := F(x) - (L_G / 2) ‖x‖ ^ 2`. -/
def shiftedNonsmooth {X : Type*} [SeminormedAddCommGroup X] (LG : ℝ) (F : X → EReal) (x : X) :
    EReal :=
  F x + ((-(LG / 2 * ‖x‖ ^ 2) : ℝ) : EReal)

/-- Definitional unfolding of `shiftedNonsmooth`. -/
theorem shiftedNonsmooth_def {X : Type*} [SeminormedAddCommGroup X] (LG : ℝ) (F : X → EReal) :
    shiftedNonsmooth LG F = fun x ↦ F x + ((-(LG / 2 * ‖x‖ ^ 2) : ℝ) : EReal) := rfl

@[simp, grind =]
theorem shiftedNonsmooth_apply {X : Type*} [SeminormedAddCommGroup X] (LG : ℝ) (F : X → EReal)
    (x : X) :
    shiftedNonsmooth LG F x = F x + ((-(LG / 2 * ‖x‖ ^ 2) : ℝ) : EReal) := rfl

/-- Quadratically shifted smooth component `g(x) := (L_G / 2) ‖x‖ ^ 2 + G(x)`. -/
def shiftedSmooth {X : Type*} [SeminormedAddCommGroup X] (LG : ℝ) (G : X → ℝ) (x : X) : ℝ :=
  LG / 2 * ‖x‖ ^ 2 + G x

/-- Definitional unfolding of `shiftedSmooth`. -/
theorem shiftedSmooth_def {X : Type*} [SeminormedAddCommGroup X] (LG : ℝ) (G : X → ℝ) :
    shiftedSmooth LG G = fun x ↦ LG / 2 * ‖x‖ ^ 2 + G x := rfl

@[simp, grind =]
theorem shiftedSmooth_apply {X : Type*} [SeminormedAddCommGroup X] (LG : ℝ) (G : X → ℝ) (x : X) :
    shiftedSmooth LG G x = LG / 2 * ‖x‖ ^ 2 + G x := rfl

/-- Gradient field `∇g(x) := L_G x + ∇G(x)` of `shiftedSmooth LG G`. -/
def shiftedSmoothGrad {X : Type*} [AddCommGroup X] [Module ℝ X] (LG : ℝ) (gradG : X → X)
    (x : X) : X :=
  LG • x + gradG x

/-- Definitional unfolding of `shiftedSmoothGrad`. -/
theorem shiftedSmoothGrad_def {X : Type*} [AddCommGroup X] [Module ℝ X] (LG : ℝ) (gradG : X → X) :
    shiftedSmoothGrad LG gradG = fun x ↦ LG • x + gradG x := rfl

@[simp, grind =]
theorem shiftedSmoothGrad_apply {X : Type*} [AddCommGroup X] [Module ℝ X] (LG : ℝ)
    (gradG : X → X) (x : X) :
    shiftedSmoothGrad LG gradG x = LG • x + gradG x := rfl

/-- When `F(z) ≠ ⊥` for all `z`, adding and subtracting `(L_G / 2) ‖x‖ ^ 2` preserves the
composite objective `F(x) + G(x) = shiftedNonsmooth L_G F x + shiftedSmooth L_G G x`. -/
theorem compositeObjective_shifted_eq {X : Type*} [SeminormedAddCommGroup X] (LG : ℝ)
    {F : X → EReal} (hbot : ∀ z, F z ≠ ⊥) (G : X → ℝ) (x : X) :
    compositeObjective (shiftedNonsmooth LG F) (shiftedSmooth LG G) x =
      compositeObjective F G x := by
  rw [compositeObjective_apply, compositeObjective_apply, shiftedNonsmooth_apply,
    shiftedSmooth_apply]
  rcases eq_or_ne (F x) ⊤ with htop | htop
  · rw [htop, EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
  · rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring

section InnerReformulation

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma hasFDerivAt_half_norm_sq (LG : ℝ) (x : X) :
    HasFDerivAt (fun z : X ↦ LG / 2 * ‖z‖ ^ 2) (innerSL ℝ (LG • x)) x := by
  have hnorm : HasFDerivAt (fun z : X ↦ ‖z‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  have hmul := hnorm.const_mul (LG / 2)
  refine hmul.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_smul_left]
  ring

/-- Subtracting `(L_G / 2) ‖x‖ ^ 2` (`L_G ≥ 0`) from a `ρ_F`-weakly convex functional `F > -∞`
yields a `(ρ_F + L_G)`-weakly convex functional. -/
theorem isWeaklyConvexEReal_shiftedNonsmooth {ρF LG : ℝ} {F : X → EReal}
    (hF : IsWeaklyConvexEReal ρF F) (hbot : ∀ z, F z ≠ ⊥) (hLG : 0 ≤ LG) :
    IsWeaklyConvexEReal (ρF + LG) (shiftedNonsmooth LG F) := by
  have hneg : IsWeaklyConvexEReal LG (fun x : X ↦ ((-(LG / 2 * ‖x‖ ^ 2) : ℝ) : EReal)) := by
    have h1 := isWeaklyConvexEReal_of_isWeaklyConvexOn
      (PaperLib.Optimization.isWeaklyConvexOn_neg_half_norm_sq (E := X))
    have hscaled := h1.smul hLG
    refine (IsWeaklyConvexEReal.mono hscaled (by linarith : LG * 1 ≤ LG)) |> fun h2 ↦ ?_
    convert h2 using 1
    ext x
    rw [← EReal.coe_mul]
    congr 1
    ring
  exact hF.add hneg hbot (fun _ ↦ EReal.coe_ne_bot _)

/-- If `F ∈ Γ_{ρ_F}(X)` and `L_G ≥ 0`, then `shiftedNonsmooth L_G F ∈ Γ_{ρ_F + L_G}(X)`. -/
theorem isGammaRho_shiftedNonsmooth {ρF LG : ℝ} {F : X → EReal}
    (hF : IsGammaRho ρF F) (hLG : 0 ≤ LG) :
    IsGammaRho (ρF + LG) (shiftedNonsmooth LG F) := by
  have hwc :
      PaperLib.Optimization.IsWeaklyConvexOn LG (fun x : X ↦ -(LG / 2 * ‖x‖ ^ 2)) univ := by
    rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
    refine ⟨hLG, ?_⟩
    convert convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := X)) using 1
    ext x
    ring
  have hlsc : LowerSemicontinuous (fun x : X ↦ -(LG / 2 * ‖x‖ ^ 2)) :=
    (((continuous_norm.pow 2).const_mul (LG / 2)).neg).lowerSemicontinuous
  exact hF.add_coe_of_isWeaklyConvex hwc hlsc

/-- If `G` has `L_G`-Lipschitz gradient on `X`, then `shiftedSmooth L_G G` is convex on `X`. -/
theorem convexOn_shiftedSmooth {LG : ℝ} {G : X → ℝ} {gradG : X → X}
    (hG : TauCeti.HasLipschitzGrad LG G gradG) :
    ConvexOn ℝ univ (shiftedSmooth LG G) := by
  have hwc : PaperLib.Optimization.IsWeaklyConvexOn LG G univ :=
    (PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hG).isWeaklyConvexOn
      convex_univ
  refine hwc.convexOn.congr fun x _ ↦ ?_
  simp only [shiftedSmooth_apply]
  ring

/-- If `G` has `L_G`-Lipschitz gradient `gradG`, then `shiftedSmooth L_G G` is Fréchet
differentiable with `(2 * L_G)`-Lipschitz gradient `shiftedSmoothGrad L_G gradG`. -/
theorem hasLipschitzGrad_shiftedSmooth {LG : ℝ} {G : X → ℝ} {gradG : X → X}
    (hG : TauCeti.HasLipschitzGrad LG G gradG) :
    TauCeti.HasLipschitzGrad (2 * LG) (shiftedSmooth LG G) (shiftedSmoothGrad LG gradG) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by linarith [hG.nonneg], fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (hasFDerivAt_half_norm_sq LG x).add (hG.hasFDerivAt x)
    refine hd.congr_fderiv ?_
    ext v
    simp only [add_apply, innerSL_apply_apply, shiftedSmoothGrad_apply, inner_add_left]
  · calc ‖shiftedSmoothGrad LG gradG x - shiftedSmoothGrad LG gradG y‖
        = ‖LG • (x - y) + (gradG x - gradG y)‖ := by
          congr 1; simp only [shiftedSmoothGrad_apply]; module
      _ ≤ ‖LG • (x - y)‖ + ‖gradG x - gradG y‖ := norm_add_le _ _
      _ ≤ LG * ‖x - y‖ + LG * ‖x - y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hG.nonneg]
          linarith [hG.lipschitz x y]
      _ = 2 * LG * ‖x - y‖ := by ring

end InnerReformulation

end ProblemReformulation

/-! ### Section 2: Preliminaries, Example 1, Proposition 1, and proximal `ε`-subdifferentials -/

section Preliminaries

/-- Open `δ`-neighborhood `B(C, δ) = ⋃ x ∈ C, B(x, δ)` of a subset `C ⊆ X`. -/
def setNeighborhood {X : Type*} [PseudoMetricSpace X] (C : Set X) (δ : ℝ) : Set X :=
  ⋃ x ∈ C, Metric.ball x δ

/-- Definitional unfolding of `setNeighborhood`. -/
theorem setNeighborhood_def {X : Type*} [PseudoMetricSpace X] (C : Set X) (δ : ℝ) :
    setNeighborhood C δ = ⋃ x ∈ C, Metric.ball x δ := rfl

@[simp, grind =]
theorem mem_setNeighborhood_iff {X : Type*} [PseudoMetricSpace X] {C : Set X} {δ : ℝ} {y : X} :
    y ∈ setNeighborhood C δ ↔ ∃ x ∈ C, dist y x < δ := by
  simp [setNeighborhood_def, Metric.mem_ball]

/-- For a nonempty set `C` and any `δ : ℝ`, `y ∈ B(C, δ)` iff `Metric.infDist y C < δ`. -/
theorem mem_setNeighborhood_iff_infDist_lt {X : Type*} [PseudoMetricSpace X] {C : Set X}
    (hC : C.Nonempty) {δ : ℝ} {y : X} :
    y ∈ setNeighborhood C δ ↔ Metric.infDist y C < δ := by
  rw [mem_setNeighborhood_iff, Metric.infDist_lt_iff hC]

/-- Effective domain `dom h := {x ∈ X | h(x) < +∞}` of an extended-real functional. -/
def effectiveDom {X : Type*} (h : X → EReal) : Set X := {x : X | h x < ⊤}

/-- Definitional unfolding of `effectiveDom`. -/
theorem effectiveDom_def {X : Type*} (h : X → EReal) : effectiveDom h = {x : X | h x < ⊤} := rfl

@[simp, grind =]
theorem mem_effectiveDom_iff {X : Type*} {h : X → EReal} {x : X} :
    x ∈ effectiveDom h ↔ h x ≠ ⊤ := by
  simp [effectiveDom_def, lt_top_iff_ne_top]

/-- Effective domain `dom M := {x ∈ X | M(x) ≠ ∅}` of a set-valued operator `M`. -/
def multivaluedDom {X Y : Type*} (M : X → Set Y) : Set X := {x : X | (M x).Nonempty}

/-- Definitional unfolding of `multivaluedDom`. -/
theorem multivaluedDom_def {X Y : Type*} (M : X → Set Y) :
    multivaluedDom M = {x : X | (M x).Nonempty} := rfl

@[simp, grind =]
theorem mem_multivaluedDom_iff {X Y : Type*} {M : X → Set Y} {x : X} :
    x ∈ multivaluedDom M ↔ (M x).Nonempty := Iff.rfl

/-- Nonsmooth weakly convex scalar penalty `f(x) := |(x - a)(x - b)|`. -/
def absQuadPenalty (a b x : ℝ) : ℝ := |(x - a) * (x - b)|

/-- Definitional unfolding of `absQuadPenalty`. -/
theorem absQuadPenalty_def (a b : ℝ) : absQuadPenalty a b = fun x ↦ |(x - a) * (x - b)| := rfl

@[simp, grind =]
theorem absQuadPenalty_apply (a b x : ℝ) : absQuadPenalty a b x = |(x - a) * (x - b)| := rfl

/-- Adding `x ^ 2` to `|(x - a)(x - b)|` expresses the quadratically shifted penalty as the
pointwise maximum `max(2x^2 - (a + b)x + ab, (a + b)x - ab)` of two convex functions. -/
theorem absQuadPenalty_add_sq_eq_max (a b x : ℝ) :
    absQuadPenalty a b x + x ^ 2 =
      max (2 * x ^ 2 - (a + b) * x + a * b) ((a + b) * x - a * b) := by
  rw [absQuadPenalty_apply]
  rcases le_total 0 ((x - a) * (x - b)) with hnn | hnp
  · rw [abs_of_nonneg hnn,
      max_eq_left (by nlinarith : (a + b) * x - a * b ≤ 2 * x ^ 2 - (a + b) * x + a * b)]
    ring
  · rw [abs_of_nonpos hnp,
      max_eq_right (by nlinarith : 2 * x ^ 2 - (a + b) * x + a * b ≤ (a + b) * x - a * b)]
    ring

/-- For every `a, b : ℝ`, `x ↦ |(x - a)(x - b)|` belongs to `Γ_2(ℝ)`. -/
theorem isGammaRho_absQuadPenalty (a b : ℝ) :
    IsGammaRho 2 (fun x : ℝ ↦ (absQuadPenalty a b x : EReal)) :=
  VariationalAnalysis.isGammaRho_abs_mul_sub a b

/-- For `a < b`, the weak-convexity modulus `ρ = 2` of `absQuadPenalty a b` is sharp: it is not
`ρ`-weakly convex for any `ρ < 2`. -/
theorem not_isWeaklyConvexEReal_absQuadPenalty_of_lt {a b ρ : ℝ} (hab : a < b) (hρ : ρ < 2) :
    ¬ IsWeaklyConvexEReal ρ (fun x : ℝ ↦ (absQuadPenalty a b x : EReal)) :=
  VariationalAnalysis.not_isWeaklyConvexEReal_abs_mul_sub_of_lt hab hρ

section PropSubdiff

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- First-order gradient characterization of `ρ`-weak convexity on an open convex set `U ⊆ X`:
when `h : X → ℝ` has Fréchet gradient field `gradH` on `U`, `h` is `ρ`-weakly convex on `U` if and
only if `0 ≤ ρ` and `h y ≥ h x + ⟪gradH x, y - x⟫ - (ρ / 2) ‖x - y‖ ^ 2` for all `x, y ∈ U`. -/
theorem prop_subdiff_a {ρ : ℝ} {h : X → ℝ} {gradH : X → X} {U : Set X}
    (hU : IsOpen U) (hU_conv : Convex ℝ U)
    (hd : ∀ x ∈ U, HasFDerivWithinAt h (innerSL ℝ (gradH x)) U x) :
    PaperLib.Optimization.IsWeaklyConvexOn ρ h U ↔
      0 ≤ ρ ∧ ∀ x ∈ U, ∀ y ∈ U, h x + ⟪gradH x, y - x⟫ - ρ / 2 * ‖x - y‖ ^ 2 ≤ h y := by
  rw [VariationalAnalysis.isWeaklyConvexOn_iff_forall_mem_add_inner_sub_le hU hU_conv hd]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [norm_sub_rev x y]

/-- Global proximal subgradient inequality for a globally `ρ`-weakly convex functional `h > -∞`
that is finite on an open neighborhood `U` of `x` and Fréchet differentiable at `x` with gradient
`gradH x`. -/
theorem prop_subdiff_a_global {ρ : ℝ} {h : X → EReal} {gradH : X → X} {U : Set X} {x : X}
    (hwc : IsWeaklyConvexEReal ρ h) (hbot : ∀ z, h z ≠ ⊥)
    (hU : IsOpen U) (hx : x ∈ U) (hU_top : ∀ z ∈ U, h z ≠ ⊤)
    (hd : HasFDerivAt (fun z ↦ (h z).toReal) (innerSL ℝ (gradH x)) x) (y : X) :
    h x + ((⟪gradH x, y - x⟫ - ρ / 2 * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤ h y := by
  have hmem := VariationalAnalysis.mem_proxEpsSubdiff_zero_of_isOpen hwc hbot hU hx hU_top hd
  have hle := hmem.2.2 y
  rwa [sub_zero, norm_sub_rev y x] at hle

/-- On `ℝ` with the nonempty open convex set `U = (-1, 1)`, the bounded-below lower-semicontinuous
function equal to `0` on `(-1, 1)` and `-4` outside `(-1, 1)` is Fréchet differentiable and
`0`-weakly convex on `U`, yet the quadratic minorant inequality fails at `x = 0 ∈ U, y = 2 ∉ U`. -/
theorem not_prop_subdiff_a_unrestricted :
    ∃ (U : Set ℝ) (h : ℝ → ℝ) (gradH : ℝ → ℝ),
      IsOpen U ∧ Convex ℝ U ∧ U.Nonempty ∧ LowerSemicontinuous h ∧ BddBelow (range h) ∧
        (∀ x ∈ U, HasFDerivAt h (innerSL ℝ (gradH x)) x) ∧
        PaperLib.Optimization.IsWeaklyConvexOn 0 h U ∧
        ∃ x ∈ U, ∃ y : ℝ, ¬ (h x + ⟪gradH x, y - x⟫ - (0 : ℝ) / 2 * ‖x - y‖ ^ 2 ≤ h y) := by
  classical
  let U : Set ℝ := Ioo (-1 : ℝ) 1
  let h : ℝ → ℝ := fun z ↦ if z ∈ U then 0 else -4
  refine ⟨U, h, fun _ ↦ 0, isOpen_Ioo, convex_Ioo (-1) 1, ⟨0, by norm_num [U]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    by_cases hr4 : r < -4
    · have heq : h ⁻¹' Ioi r = univ := by
        ext z; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, h]
        split_ifs <;> linarith
      exact heq ▸ isOpen_univ
    · by_cases hr0 : r < 0
      · have heq : h ⁻¹' Ioi r = U := by
          ext z; simp only [mem_preimage, mem_Ioi, h]
          split_ifs with hz
          · simp [hz, hr0]
          · simp [hz]; linarith
        exact heq ▸ isOpen_Ioo
      · have heq : h ⁻¹' Ioi r = ∅ := by
          ext z; simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt, h]
          split_ifs <;> linarith
        exact heq ▸ isOpen_empty
  · refine ⟨-4, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [h]
    split_ifs <;> norm_num
  · intro x hx
    have hev : h =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact ite_eq_left hz
    simpa using (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  · rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
    refine ⟨le_rfl, convex_Ioo (-1) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : a • x + b • y ∈ U := (convex_Ioo (-1) 1) hx hy ha hb hab
    change (if a • x + b • y ∈ U then (0 : ℝ) else -4) + 0 / 2 * ‖a • x + b • y‖ ^ 2 ≤
      a • ((if x ∈ U then 0 else -4) + 0 / 2 * ‖x‖ ^ 2) +
        b • ((if y ∈ U then 0 else -4) + 0 / 2 * ‖y‖ ^ 2)
    rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy]
    norm_num
  · refine ⟨0, by norm_num [U], 2, ?_⟩
    have h0 : (0 : ℝ) ∈ U := by norm_num [U]
    have h2 : (2 : ℝ) ∉ U := by simp [U]
    simp [h, h0, h2]

/-- Two-sided quadratic Descent Lemma on a convex set `U ⊆ X` for a function with `L_h`-Lipschitz
gradient field `gradH`. -/
theorem prop_subdiff_b_i {Lh : ℝ} {h : X → ℝ} {gradH : X → X} {U : Set X}
    (hU_conv : Convex ℝ U) (hL : PaperLib.Optimization.IsLipschitzGradOn Lh h gradH U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    |h x - h y - ⟪x - y, gradH y⟫| ≤ Lh / 2 * ‖x - y‖ ^ 2 := by
  rw [real_inner_comm]
  exact hL.abs_sub_sub_inner_le hU_conv hy hx

/-- Inner-product Lipschitz bound `|⟪x - y, gradH x - gradH y⟫| ≤ L_h ‖x - y‖ ^ 2` on `U ⊆ X`. -/
theorem prop_subdiff_b_ii {Lh : ℝ} {h : X → ℝ} {gradH : X → X} {U : Set X}
    (hL : PaperLib.Optimization.IsLipschitzGradOn Lh h gradH U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    |⟪x - y, gradH x - gradH y⟫| ≤ Lh * ‖x - y‖ ^ 2 := by
  calc |⟪x - y, gradH x - gradH y⟫|
      ≤ ‖x - y‖ * ‖gradH x - gradH y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x - y‖ * (Lh * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hL.lipschitz hx hy) (norm_nonneg _)
    _ = Lh * ‖x - y‖ ^ 2 := by ring

/-- Every function `h : X → ℝ` with an `L_h`-Lipschitz gradient on `X` lifts to an `L_h`-weakly
convex extended-real functional on `X`. -/
theorem prop_subdiff_c {Lh : ℝ} {h : X → ℝ} {gradH : X → X}
    (hL : TauCeti.HasLipschitzGrad Lh h gradH) :
    IsWeaklyConvexEReal Lh (fun x ↦ (h x : EReal)) :=
  VariationalAnalysis.isWeaklyConvexEReal_of_hasLipschitzGrad hL

/-- Effective-domain inclusion `dom ∂_{ρ/2} h ⊆ dom h` at `ε = 0`. -/
theorem multivaluedDom_proxEpsSubdiff_zero_subset {ρ : ℝ} (h : X → EReal) :
    multivaluedDom (proxEpsSubdiff (ρ / 2) 0 h) ⊆ effectiveDom h := by
  intro x ⟨v, hv⟩
  rw [mem_effectiveDom_iff]
  exact ne_top_of_mem_proxEpsSubdiff hv

/-- Effective-domain identity `dom ∂^ε_{ρ/2} h = dom h` on a Hilbert space for `h ∈ Γ_ρ(X)` and
`ε > 0`. -/
theorem multivaluedDom_proxEpsSubdiff_eq_effectiveDom [CompleteSpace X] {ρ ε : ℝ} {h : X → EReal}
    (hh : IsGammaRho ρ h) (hε : 0 < ε) :
    multivaluedDom (proxEpsSubdiff (ρ / 2) ε h) = effectiveDom h := by
  ext x
  simp [VariationalAnalysis.proxEpsSubdiff_nonempty_iff_ne_top hh hε]

end PropSubdiff

end Preliminaries

end Papers.arxiv_2303_14021

end
