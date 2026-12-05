module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On growth error bound
   conditions with an application to heavy ball method", arXiv:2310.03947,
   https://arxiv.org/abs/2310.03947. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Papers.arxiv_2310_03947.DesingularizingKL

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
import PaperLib.Optimization.VariationalAnalysis.NormalCone

/-!
# Nonconvex Kurdyka–Łojasiewicz Conditions, Proximal Descent, and Growth Error Bounds

This module formalizes Section 2b (lines 403–601) and the limiting-to-Fréchet `KL` bridge in
Section 3 (lines 605–633) of Qinian Jin, *On growth error bound conditions with an application to
heavy ball method* (`arXiv:2310.03947v2`), under standard Lean axioms:

1. Exact smooth perturbation formula for the primal Hilbert Fréchet
   subdifferential `VariationalAnalysis.innerFrechetSubdiff`:
   $\hat\partial (f + g)(x) = \nabla f(x) + \hat\partial g(x)$.
2. Hilbert-space Fréchet and limiting `KL` predicates (`SatisfiesFrechetKLAt` `\label{KL}` and
   `SatisfiesLimitingKLAt` `\label{OM:KL0}`), together with the immediate bridge
   `SatisfiesLimitingKLAt.satisfiesFrechetKLAt` from $\hat\partial f(x) \subseteq \partial f(x)$.
3. Well-posedness of the nonconvex proximal subproblem on an arbitrary Hilbert
   space via Tonelli's direct method (`TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn`),
   the proximal quadratic decrease, and the Fréchet subgradient optimality bound.
4. **Theorem 2.4**: if `f : X → EReal` is proper and sequentially weakly lower
   semicontinuous on a Hilbert space `X` and satisfies `SatisfiesFrechetKLAt f xBar r η φ` at
   `xBar ∈ dom(f)`, then there exist `0 < rTil ≤ r` and `0 < ηTil` with `ENNReal.ofReal ηTil ≤ η`
   such that `Metric.infDist x {z : X | f z ≤ f xBar} ≤ 2 * φ ((f x).toReal - (f xBar).toReal)` for
   all `x ∈ Metric.ball xBar rTil` with `f xBar ≤ f x < f xBar + (ηTil : EReal)`, together with
   its limiting-`KL` corollary.
5. Application to the Levenberg–Marquardt nonlinear least-squares objective
   $\psi(x) = \frac{1}{2}\|h(x)\|^2$: the Łojasiewicz gradient inequality with
   exponent $\theta \in (0, 1)$ implies the local Hölder error bound with exponent
   $\delta = 2(1 - \theta)$.
6. A non-degenerate nonconvex double-well witness `f(x) = (x^2 - 1)^2` on `ℝ`.

## Main declarations

* `Papers.arxiv_2310_03947.innerFrechetSubdiff_coe_add_of_hasGradientAt`,
  `Papers.arxiv_2310_03947.innerFrechetSubdiff_coe_add`: smooth sum rule.
* `Papers.arxiv_2310_03947.sublevelSetLe`,
  `Papers.arxiv_2310_03947.SatisfiesFrechetKLAt`,
  `Papers.arxiv_2310_03947.SatisfiesLimitingKLAt`: sublevel set and nonconvex `KL` predicates.
* `Papers.arxiv_2310_03947.exists_isMinOn_add_sq_norm_div`,
  `Papers.arxiv_2310_03947.toReal_add_norm_sub_sq_div_le_of_isMinOn`,
  `Papers.arxiv_2310_03947.smul_sub_mem_innerFrechetSubdiff_of_isMinOn`: nonconvex proximal
  existence, descent, and subgradient inclusion.
* `Papers.arxiv_2310_03947.SatisfiesFrechetKLAt.exists_pos_le_growthErrorBound`,
  `SatisfiesLimitingKLAt.exists_pos_le_growthErrorBound`: Theorem 2.4 and its limiting-`KL`
  corollary.
* `Papers.arxiv_2310_03947.exists_holder_error_bound_of_lojasiewicz_gradient_ineq`:
  Levenberg–Marquardt implication `(\ref{LGI}) → (\ref{LEB})` with $\delta = 2(1 - \theta)$.
* `Papers.arxiv_2310_03947.exists_doubleWell_frechet_kl_and_growthErrorBound_witness`:
  non-degenerate nonconvex double-well witness.

## Source correspondence

Read against `main2024.tex`:

* Lines 404–417: `innerFrechetSubdiff_coe_add_of_hasGradientAt`,
  `innerFrechetSubdiff_coe_add`.
* Lines 423–565 (Theorem 2.4):
  `sublevelSetLe`, `SatisfiesFrechetKLAt`, `exists_isMinOn_add_sq_norm_div`,
  `toReal_add_norm_sub_sq_div_le_of_isMinOn`, `smul_sub_mem_innerFrechetSubdiff_of_isMinOn`,
  `SatisfiesFrechetKLAt.exists_pos_le_growthErrorBound`.
* Lines 567–601:
  `exists_holder_error_bound_of_lojasiewicz_gradient_ineq`.
* Lines 605–633:
  `SatisfiesLimitingKLAt`, `SatisfiesLimitingKLAt.satisfiesFrechetKLAt`,
  `SatisfiesLimitingKLAt.exists_pos_le_growthErrorBound`.

## Formalization Notes

* In the proof of Theorem 2.4 (`main2024.tex:456`), the paper displays
  $z \in \mathbb{R}^n$ as a typographical slip for $z \in X$; Theorem 2.4 (`main2024.tex:424`) is
  stated and proved on an arbitrary real Hilbert space $X$ via Tonelli's direct method.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Real
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2310_03947

/-! ### Smooth perturbation rule and nonconvex KL predicates -/

/-- Smooth sum rule at a point `x` where `f : X → ℝ` has gradient `∇ f x`:
`innerFrechetSubdiff (fun y ↦ (f y : EReal) + g y) x` equals
`{gradient f x + w | w ∈ innerFrechetSubdiff g x}`. -/
theorem innerFrechetSubdiff_coe_add_of_hasGradientAt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {g : X → EReal} {x : X}
    (hf : HasGradientAt f (gradient f x) x) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal) + g y) x =
      {gradient f x + w | w ∈ VariationalAnalysis.innerFrechetSubdiff g x} := by
  have hfderiv : HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hf
  ext v
  simp only [VariationalAnalysis.mem_innerFrechetSubdiff_iff, mem_ofPred_eq]
  have hcomm : (fun y ↦ (f y : EReal) + g y) = (fun y ↦ g y + (f y : EReal)) := by
    ext y; exact add_comm _ _
  rw [hcomm, VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hfderiv,
    ← map_sub (innerSL ℝ)]
  refine ⟨fun hv ↦ ⟨v - gradient f x, hv, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  simpa only [add_sub_cancel_left] using hw

/-- Smooth sum rule: if `f : X → ℝ` is `C¹` (`ContDiff ℝ 1 f`)
and `g : X → EReal`, then
`innerFrechetSubdiff (fun y ↦ (f y : EReal) + g y) x` equals
`{gradient f x + w | w ∈ innerFrechetSubdiff g x}`. -/
theorem innerFrechetSubdiff_coe_add {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {f : X → ℝ} {g : X → EReal} {x : X} (hf : ContDiff ℝ 1 f) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal) + g y) x =
      {gradient f x + w | w ∈ VariationalAnalysis.innerFrechetSubdiff g x} :=
  innerFrechetSubdiff_coe_add_of_hasGradientAt (hf.differentiable one_ne_zero x).hasGradientAt

/-- The sublevel set `S := {x ∈ X | f x ≤ c}` (`\label{thm2}`, `main2024.tex:436`). -/
def sublevelSetLe {X : Type*} (f : X → EReal) (c : EReal) : Set X :=
  {x : X | f x ≤ c}

/-- Definitional unfolding of `sublevelSetLe`. -/
theorem sublevelSetLe_def {X : Type*} (f : X → EReal) (c : EReal) :
    sublevelSetLe f c = {x : X | f x ≤ c} := rfl

/-- Membership characterization for `sublevelSetLe`. -/
@[simp, grind =]
theorem mem_sublevelSetLe_iff {X : Type*} {f : X → EReal} {c : EReal} {x : X} :
    x ∈ sublevelSetLe f c ↔ f x ≤ c := Iff.rfl

/-- Hilbert-space Fréchet Kurdyka–Łojasiewicz (`KL`) condition at `xBar`: there exist
`r > 0`, `η ∈ (0, ∞]`, and `φ ∈ K(0, η)` such that
`1 ≤ ENNReal.ofReal (deriv φ ((f x).toReal - (f xBar).toReal)) *`
`Metric.infEDist 0 (innerFrechetSubdiff f x)`
for all `x ∈ Metric.ball xBar r` with `f xBar < f x < f xBar + (η : EReal)`. -/
def SatisfiesFrechetKLAt {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → EReal) (xBar : X) (r : ℝ) (η : ℝ≥0∞) (φ : ℝ → ℝ) : Prop :=
  f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < r ∧ IsDesingularizingFun η φ ∧
    ∀ x ∈ Metric.ball xBar r, f xBar < f x → f x < f xBar + (η : EReal) →
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ ((f x).toReal - (f xBar).toReal)) *
        Metric.infEDist (0 : X) (VariationalAnalysis.innerFrechetSubdiff f x)

/-- Hilbert-space limiting Kurdyka–Łojasiewicz (`KL`) condition at `xBar`: the
analogue of `SatisfiesFrechetKLAt` using the Mordukhovich limiting subdifferential
`VariationalAnalysis.innerLimitingSubdiff`. -/
def SatisfiesLimitingKLAt {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → EReal) (xBar : X) (r : ℝ) (η : ℝ≥0∞) (φ : ℝ → ℝ) : Prop :=
  f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < r ∧ IsDesingularizingFun η φ ∧
    ∀ x ∈ Metric.ball xBar r, f xBar < f x → f x < f xBar + (η : EReal) →
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ ((f x).toReal - (f xBar).toReal)) *
        Metric.infEDist (0 : X) (VariationalAnalysis.innerLimitingSubdiff f x)

/-- Because `innerFrechetSubdiff f x ⊆ innerLimitingSubdiff f x` (`main2024.tex:621`), every
limiting `KL` condition implies the corresponding Fréchet `KL` condition (`main2024.tex:624`). -/
theorem SatisfiesLimitingKLAt.satisfiesFrechetKLAt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {f : X → EReal} {xBar : X} {r : ℝ} {η : ℝ≥0∞} {φ : ℝ → ℝ}
    (hkl : SatisfiesLimitingKLAt f xBar r η φ) :
    SatisfiesFrechetKLAt f xBar r η φ := by
  rcases hkl with ⟨htop, hbot, hr, hφ, hbound⟩
  refine ⟨htop, hbot, hr, hφ, fun x hx hgt hlt ↦ (hbound x hx hgt hlt).trans ?_⟩
  exact mul_le_mul_right
    (Metric.infEDist_anti (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f x))
    _

/-! ### Nonconvex proximal steps -/

private lemma convexOn_sq_norm_sub {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (y : X) : ConvexOn ℝ univ (fun z : X ↦ ‖z - y‖ ^ 2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : (a • z₁ + b • z₂) - y = a • (z₁ - y) + b • (z₂ - y) := by
    calc (a • z₁ + b • z₂) - y = a • z₁ + b • z₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • (z₁ - y) + b • (z₂ - y) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  have hnorm : ‖(a • z₁ + b • z₂) - y‖ ≤ a * ‖z₁ - y‖ + b * ‖z₂ - y‖ := by
    rw [hlin]
    calc ‖a • (z₁ - y) + b • (z₂ - y)‖ ≤ ‖a • (z₁ - y)‖ + ‖b • (z₂ - y)‖ := norm_add_le _ _
      _ = a * ‖z₁ - y‖ + b * ‖z₂ - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖(a • z₁ + b • z₂) - y‖ ^ 2 ≤ (a * ‖z₁ - y‖ + b * ‖z₂ - y‖) ^ 2 :=
    sq_le_sq.2 (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
      exact hnorm)
  have hsq2 : (a * ‖z₁ - y‖ + b * ‖z₂ - y‖) ^ 2 ≤ a * ‖z₁ - y‖ ^ 2 + b * ‖z₂ - y‖ ^ 2 := by
    have hpow := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 2)).2
      (mem_Ici.2 (norm_nonneg (z₁ - y))) (mem_Ici.2 (norm_nonneg (z₂ - y))) ha hb hab
    simpa only [smul_eq_mul, Real.rpow_two] using hpow
  exact hsq1.trans hsq2

/-- Existence of a proximal minimizer (`\label{PPA-NC}`, `main2024.tex:456`): on a Hilbert space
`X`, if `f : X → EReal` is sequentially weakly lower semicontinuous and bounded below by a real
constant `m`, then for every `τ > 0` and `y : X`, the proximal subproblem
`z ↦ f z + (((1 / (2 * τ)) * ‖z - y‖ ^ 2 : ℝ) : EReal)` attains its global minimum on `X`. -/
theorem exists_isMinOn_add_sq_norm_div {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal}
    (hf_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous f)
    {m : ℝ} (hm : ∀ z : X, (m : EReal) ≤ f z) {τ : ℝ} (hτ : 0 < τ) (y : X) :
    ∃ w : X, IsMinOn
      (fun z : X ↦ f z + (((1 / (2 * τ)) * ‖z - y‖ ^ 2 : ℝ) : EReal)) univ w := by
  let q : X → ℝ := fun z ↦ (1 / (2 * τ)) * ‖z - y‖ ^ 2
  have hq_conv : ConvexOn ℝ univ q :=
    (convexOn_sq_norm_sub y).smul (by positivity : 0 ≤ 1 / (2 * τ))
  have hq_cont : Continuous q := by
    dsimp only [q]
    fun_prop
  have hq_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun z : X ↦ (q z : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp
      (hq_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        (hq_cont.lowerSemicontinuous.lowerSemicontinuousOn univ))
  have hobj_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun z : X ↦ f z + (q z : EReal)) :=
    hf_wlsc.add hq_wlsc
  have hcoerc : TauCeti.IsNormCoerciveOn (fun z : X ↦ f z + (q z : EReal)) univ := by
    rw [TauCeti.isNormCoerciveOn_iff]
    intro R
    let B : ℝ := ‖y‖ + Real.sqrt (max 0 (2 * τ * (R + 1 - m))) + 1
    refine Metric.isBounded_ball (x := (0 : X)) (r := B) |>.subset fun z ⟨_, hz_le⟩ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! hge
    have hzy : Real.sqrt (max 0 (2 * τ * (R + 1 - m))) + 1 ≤ ‖z - y‖ := by
      have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
        simpa using norm_add_le (z - y) y
      linarith
    have hsq_ge : 2 * τ * (R + 1 - m) ≤ ‖z - y‖ ^ 2 := by
      have hs_nn : 0 ≤ Real.sqrt (max 0 (2 * τ * (R + 1 - m))) := Real.sqrt_nonneg _
      have h1 : (Real.sqrt (max 0 (2 * τ * (R + 1 - m)))) ^ 2 ≤ ‖z - y‖ ^ 2 := by
        nlinarith
      rw [Real.sq_sqrt (le_max_left _ _)] at h1
      exact (le_max_right 0 _).trans h1
    have hlt_real : R < m + q z := by
      dsimp only [q]
      have hdiv : R + 1 - m ≤ (1 / (2 * τ)) * ‖z - y‖ ^ 2 := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * τ)]
        linarith
      linarith
    have hlt : (R : EReal) < f z + (q z : EReal) := by
      have hm_add : ((m + q z : ℝ) : EReal) ≤ f z + (q z : EReal) := by
        rw [EReal.coe_add]
        exact add_le_add_left (hm z) (q z : EReal)
      exact (EReal.coe_lt_coe_iff.mpr hlt_real).trans_le hm_add
    exact not_lt_of_ge hz_le hlt
  obtain ⟨w, _, hw_min, _⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    univ_nonempty TauCeti.isWeakSeqClosed_univ
    (TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mpr hobj_wlsc) (Or.inr hcoerc)
  exact ⟨w, hw_min⟩

/-- Proximal quadratic decrease (`\label{H1}`, `main2024.tex:469`): at a proximal minimizer `w` of
`z ↦ f z + (((1 / (2 * τ)) * ‖z - y‖ ^ 2 : ℝ) : EReal)` with `f y ≠ ⊤` and `∀ z, f z ≠ ⊥`,
we have `f w ≠ ⊤` and `(f w).toReal + ‖w - y‖ ^ 2 / (2 * τ) ≤ (f y).toReal`. -/
theorem toReal_add_norm_sub_sq_div_le_of_isMinOn {X : Type*} [NormedAddCommGroup X]
    {f : X → EReal} (hf_bot : ∀ z : X, f z ≠ ⊥)
    {τ : ℝ} {y w : X} (hy_top : f y ≠ ⊤)
    (hw : IsMinOn (fun z : X ↦ f z + (((1 / (2 * τ)) * ‖z - y‖ ^ 2 : ℝ) : EReal)) univ w) :
    f w ≠ ⊤ ∧ (f w).toReal + ‖w - y‖ ^ 2 / (2 * τ) ≤ (f y).toReal := by
  have hle := isMinOn_univ_iff.1 hw y
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, EReal.coe_zero, add_zero] at hle
  have hw_top : f w ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe] at hle
    exact hy_top (top_le_iff.1 hle)
  refine ⟨hw_top, ?_⟩
  have hcoe : ((f w).toReal + ‖w - y‖ ^ 2 / (2 * τ) : ℝ) ≤ (f y).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hw_top (hf_bot w),
      EReal.coe_toReal hy_top (hf_bot y)]
    simpa only [one_div_mul_eq_div] using hle
  exact hcoe

/-- Fréchet subgradient optimality of a proximal minimizer (`\label{H2}`, `main2024.tex:478-482`):
if `w` minimizes `z ↦ f z + (((1 / (2 * τ)) * ‖z - y‖ ^ 2 : ℝ) : EReal)` on `univ` with `f w ≠ ⊥`
and `f w ≠ ⊤`, then `(1 / τ) • (y - w) ∈ VariationalAnalysis.innerFrechetSubdiff f w`. -/
theorem smul_sub_mem_innerFrechetSubdiff_of_isMinOn {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal} {τ : ℝ} (hτ : 0 < τ)
    {y w : X} (hw_bot : f w ≠ ⊥) (hw_top : f w ≠ ⊤)
    (hw : IsMinOn (fun z : X ↦ f z + (((1 / (2 * τ)) * ‖z - y‖ ^ 2 : ℝ) : EReal)) univ w) :
    (1 / τ) • (y - w) ∈ VariationalAnalysis.innerFrechetSubdiff f w := by
  let q : X → ℝ := fun z ↦ (1 / (2 * τ)) * ‖z - y‖ ^ 2
  have h0_mem : (0 : X) ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun z : X ↦ (q z : EReal) + f z) w := by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_zero]
    have hsum_bot : (q w : EReal) + f w ≠ ⊥ := by simp [hw_bot]
    have hsum_top : (q w : EReal) + f w ≠ ⊤ := by
      rw [← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    refine VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (f := fun z : X ↦ (q z : EReal) + f z) (x := w) hsum_bot hsum_top ?_
    filter_upwards with z
    simpa only [q, add_comm] using isMinOn_univ_iff.1 hw z
  have hd_q : HasFDerivAt q (innerSL ℝ ((1 / τ) • (w - y))) w := by
    have hsub : HasFDerivAt (fun z : X ↦ z - y) (ContinuousLinearMap.id ℝ X) w :=
      (hasFDerivAt_id w).sub_const y
    have hinner := hsub.inner (𝕜 := ℝ) hsub
    have hsq : HasFDerivAt (fun z : X ↦ ‖z - y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (w - y)) w := by
      have heq_fn : (fun z : X ↦ ⟪z - y, z - y⟫_ℝ) = (fun z : X ↦ ‖z - y‖ ^ 2) := by
        ext z; exact real_inner_self_eq_norm_sq (z - y)
      have heq_df :
          (fderivInnerCLM ℝ (w - y, w - y)).comp
            ((ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X)) =
          (2 : ℝ) • innerSL ℝ (w - y) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul]
        rw [real_inner_comm]
        ring
      rwa [heq_fn, heq_df] at hinner
    have hmul := hsq.const_mul (1 / (2 * τ))
    have hcoeff : (1 / (2 * τ)) * (2 : ℝ) = 1 / τ := by field_simp [hτ.ne']
    rw [smul_smul, hcoeff, ← map_smul] at hmul
    exact hmul
  have hgrad_q : HasGradientAt q (gradient q w) w := by
    have hg : HasGradientAt q ((1 / τ) • (w - y)) w :=
      hasGradientAt_iff_hasFDerivAt.2 hd_q
    rwa [hg.gradient]
  rw [innerFrechetSubdiff_coe_add_of_hasGradientAt hgrad_q, mem_ofPred_eq] at h0_mem
  obtain ⟨v, hv, hsum⟩ := h0_mem
  have hv_eq : v = (1 / τ) • (y - w) := by
    have h1 : v = -gradient q w := eq_neg_of_add_eq_zero_right hsum
    rw [h1, (hasGradientAt_iff_hasFDerivAt.2 hd_q).gradient, ← smul_neg, neg_sub]
  rwa [hv_eq] at hv

/-- Norm bound (`\label{H2}`, `main2024.tex:482`) on `Metric.infEDist 0 (innerFrechetSubdiff f w)`
at a proximal minimizer `w`. -/
theorem infEDist_zero_innerFrechetSubdiff_le_of_isMinOn {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal} {τ : ℝ} (hτ : 0 < τ)
    {y w : X} (hw_bot : f w ≠ ⊥) (hw_top : f w ≠ ⊤)
    (hw : IsMinOn (fun z : X ↦ f z + (((1 / (2 * τ)) * ‖z - y‖ ^ 2 : ℝ) : EReal)) univ w) :
    Metric.infEDist (0 : X) (VariationalAnalysis.innerFrechetSubdiff f w) ≤
      ENNReal.ofReal ((1 / τ) * ‖w - y‖) := by
  have hmem := smul_sub_mem_innerFrechetSubdiff_of_isMinOn hτ hw_bot hw_top hw
  refine (Metric.infEDist_le_edist_of_mem hmem).trans (le_of_eq ?_)
  rw [edist_dist, dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]

/-! ### Theorem 2.4: Nonconvex KL condition implies growth error bound -/

private lemma innerFrechetSubdiff_max_sub_eq_of_gt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) (c : ℝ) {x : X} (hgt : (c : EReal) < f x) :
    VariationalAnalysis.innerFrechetSubdiff
        (fun z : X ↦ max (f z - (c : EReal)) 0) x =
      VariationalAnalysis.innerFrechetSubdiff f x := by
  let g : X → EReal := fun z ↦ max (f z - (c : EReal)) 0
  let h : X → EReal := fun z ↦ ((-c : ℝ) : EReal) + f z
  have hev : g =ᶠ[𝓝 x] h := by
    filter_upwards [hf_lsc x (c : EReal) hgt] with z hz
    dsimp only [g, h]
    have hnonneg : (0 : EReal) ≤ f z - (c : EReal) := by
      generalize f z = v at hz ⊢
      induction v with
      | bot => exact False.elim (not_lt_of_ge bot_le hz)
      | top => simp
      | coe s =>
        rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        have hs : c < s := EReal.coe_lt_coe_iff.mp hz
        linarith
    rw [max_eq_left hnonneg, sub_eq_add_neg, add_comm, EReal.coe_neg]
  have heq_gh : VariationalAnalysis.innerFrechetSubdiff g x =
      VariationalAnalysis.innerFrechetSubdiff h x := by
    ext v
    simp only [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
      VariationalAnalysis.mem_frechetSubdiff_iff]
    have hgx : g x = h x := hev.eq_of_nhds
    rw [hgx]
    refine and_congr_right' (and_congr_right' (forall₂_congr fun ε _ ↦ ?_))
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · filter_upwards [h1, hev] with y hy heq
      rwa [← heq]
    · filter_upwards [h1, hev] with y hy heq
      rwa [heq]
  rw [heq_gh]
  have hconst : HasGradientAt (fun _ : X ↦ -c) (gradient (fun _ : X ↦ -c) x) x := by
    have hg : HasGradientAt (fun _ : X ↦ -c) (0 : X) x :=
      hasGradientAt_iff_hasFDerivAt.2 (by simpa only [map_zero] using hasFDerivAt_const (-c) x)
    rwa [hg.gradient]
  rw [innerFrechetSubdiff_coe_add_of_hasGradientAt hconst]
  ext v
  simp

/-- **Theorem 2.4 (`\label{thm2}`, `main2024.tex:423-565`).** Let `f : X → EReal` be a proper,
sequentially weakly lower semicontinuous functional on a Hilbert space `X` and `xBar ∈ dom(f)`.
If `f` satisfies `SatisfiesFrechetKLAt f xBar r η φ`, then there exist `0 < rTil ≤ r` and
`0 < ηTil` with `ENNReal.ofReal ηTil ≤ η` such that
`Metric.infDist x (sublevelSetLe f (f xBar)) ≤ 2 * φ ((f x).toReal - (f xBar).toReal)`
for all `x ∈ Metric.ball xBar rTil` with `f xBar ≤ f x` and `f x < f xBar + (ηTil : EReal)`. -/
theorem SatisfiesFrechetKLAt.exists_pos_le_growthErrorBound {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous f)
    {xBar : X} {r : ℝ} {η : ℝ≥0∞} {φ : ℝ → ℝ}
    (hkl : SatisfiesFrechetKLAt f xBar r η φ) :
    ∃ rTil ηTil : ℝ, 0 < rTil ∧ rTil ≤ r ∧ 0 < ηTil ∧ ENNReal.ofReal ηTil ≤ η ∧
      ∀ x ∈ Metric.ball xBar rTil, f xBar ≤ f x → f x < f xBar + (ηTil : EReal) →
        Metric.infDist x (sublevelSetLe f (f xBar)) ≤ 2 * φ ((f x).toReal - (f xBar).toReal) := by
  rcases hkl with ⟨hxBar_top, hxBar_bot, hr, hφ, hkl_ineq⟩
  set cBar : ℝ := (f xBar).toReal
  have hcBar_eq : (cBar : EReal) = f xBar := EReal.coe_toReal hxBar_top hxBar_bot
  let fTil : X → EReal := fun z ↦ max (f z - (cBar : EReal)) 0
  have hfTil_nn : ∀ z : X, (0 : EReal) ≤ fTil z := fun z ↦ le_max_right _ _
  have hfTil_bot : ∀ z : X, fTil z ≠ ⊥ := fun z hbot ↦ by
    have h0 := hfTil_nn z
    rw [hbot] at h0
    exact EReal.coe_ne_bot 0 (le_bot_iff.1 h0)
  have hfTil_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous fTil := by
    have hshift : TauCeti.IsWeakSeqLowerSemicontinuous (fun z : X ↦ f z + ((-cBar : ℝ) : EReal)) :=
      hf_wlsc.add (TauCeti.isWeakSeqLowerSemicontinuous_const _)
    have heq : fTil = fun z : X ↦ (f z + ((-cBar : ℝ) : EReal)) ⊔ 0 := by
      ext z; simp [fTil, sub_eq_add_neg, EReal.coe_neg]
    rw [heq]
    exact hshift.sup (TauCeti.isWeakSeqLowerSemicontinuous_const 0)
  have hS_eq : sublevelSetLe f (f xBar) = {z : X | fTil z = 0} := by
    ext z
    simp only [mem_sublevelSetLe_iff, mem_ofPred_eq, fTil]
    refine ⟨fun hle ↦ le_antisymm (max_le ?_ le_rfl) (le_max_right _ _), fun heq ↦ ?_⟩
    · generalize f z = v at hle ⊢
      induction v with
      | bot => simp
      | top =>
        rw [← hcBar_eq] at hle
        exact False.elim (EReal.coe_ne_top cBar (top_le_iff.1 hle))
      | coe s =>
        rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        rw [← hcBar_eq, EReal.coe_le_coe_iff] at hle
        linarith
    · have hsub_le : f z - (cBar : EReal) ≤ 0 := le_trans (le_max_left _ _) (le_of_eq heq)
      generalize f z = v at hsub_le ⊢
      induction v with
      | bot => exact bot_le
      | top => simp at hsub_le
      | coe s =>
        rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub_le
        rw [← hcBar_eq, EReal.coe_le_coe_iff]
        linarith
  -- Step 2: choose `rTil ∈ (0, r)` and `ηTil > 0` with `ENNReal.ofReal ηTil ≤ η` and
  -- `rTil + 2 * φ ηTil < r`.
  let rTil : ℝ := r / 2
  have hrTil_pos : 0 < rTil := half_pos hr
  have hrTil_lt : rTil < r := half_lt_self hr
  obtain ⟨δ, hδ_pos, hδ_lt, hφδ⟩ := hφ.exists_pos_lt (div_pos hr (by norm_num : (0 : ℝ) < 8))
  let ηTil : ℝ := δ
  have hηTil_pos : 0 < ηTil := hδ_pos
  have hηTil_le : ENNReal.ofReal ηTil ≤ η := hδ_lt.le
  have hch9 : rTil + 2 * φ ηTil < r := by
    dsimp only [rTil, ηTil]
    linarith
  refine ⟨rTil, ηTil, hrTil_pos, hrTil_lt.le, hηTil_pos, hηTil_le, fun x hx_ball hx_ge hx_lt ↦ ?_⟩
  rcases eq_or_lt_of_le hx_ge with hx_eq | hx_gt
  · have hx_mem : x ∈ sublevelSetLe f (f xBar) := by
      rw [mem_sublevelSetLe_iff, hx_eq]
    rw [Metric.infDist_zero_of_mem hx_mem]
    have hsub0 : (f x).toReal - (f xBar).toReal = 0 := by rw [hx_eq, sub_self]
    rw [hsub0, hφ.map_zero, mul_zero]
  · have hx_top : f x ≠ ⊤ := by
      intro htop
      rw [htop, ← hcBar_eq, ← EReal.coe_add] at hx_lt
      exact not_lt_of_ge le_top hx_lt
    have hx_bot : f x ≠ ⊥ := hf_prop.ne_bot x
    have hfTil_x_eq : (fTil x).toReal = (f x).toReal - (f xBar).toReal := by
      have hnonneg : 0 ≤ (f x).toReal - cBar := by
        have h1 : cBar ≤ (f x).toReal := EReal.coe_le_coe_iff.1
          (by rwa [hcBar_eq, EReal.coe_toReal hx_top hx_bot])
        linarith
      have hmax : fTil x = (((f x).toReal - cBar : ℝ) : EReal) := by
        dsimp only [fTil]
        conv_lhs => rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub]
        exact max_eq_left (EReal.coe_le_coe_iff.2 hnonneg)
      rw [hmax, EReal.toReal_coe]
    have hfTil_x_pos : 0 < (fTil x).toReal := by
      rw [hfTil_x_eq]
      have h1 : (f xBar).toReal < (f x).toReal := EReal.coe_lt_coe_iff.1
        (by rwa [EReal.coe_toReal hxBar_top hxBar_bot, EReal.coe_toReal hx_top hx_bot])
      linarith
    have hfTil_x_lt : (fTil x).toReal < ηTil := by
      rw [hfTil_x_eq]
      have h1 : (f x).toReal < cBar + ηTil := EReal.coe_lt_coe_iff.1
        (by rwa [EReal.coe_toReal hx_top hx_bot, EReal.coe_add, hcBar_eq])
      linarith
    -- Step 3: for every `τ ∈ (0, τMax)`, build proximal sequence `u` and show `‖xStar - x‖ ≤ ...`
    let τMax : ℝ := (r - rTil - 2 * φ ηTil) ^ 2 / (16 * ηTil)
    have hτMax_pos : 0 < τMax := by
      dsimp only [τMax]
      have hnum : 0 < r - rTil - 2 * φ ηTil := by linarith
      positivity
    have htau_bound : ∀ τ : ℝ, 0 < τ → τ < τMax →
        Metric.infDist x (sublevelSetLe f (f xBar)) ≤
          2 * Real.sqrt (2 * τ * ((f x).toReal - (f xBar).toReal)) +
            2 * φ ((f x).toReal - (f xBar).toReal) := by
      intro τ hτ hτ_lt
      have hex_step : ∀ y : X, ∃ w : X, IsMinOn
          (fun z : X ↦ fTil z + (((1 / (2 * τ)) * ‖z - y‖ ^ 2 : ℝ) : EReal)) univ w :=
        fun y ↦ exists_isMinOn_add_sq_norm_div hfTil_wlsc (m := 0) hfTil_nn hτ y
      let step : X → X := fun y ↦ Classical.choose (hex_step y)
      have hstep_min : ∀ y : X, IsMinOn
          (fun z : X ↦ fTil z + (((1 / (2 * τ)) * ‖z - y‖ ^ 2 : ℝ) : EReal)) univ (step y) :=
        fun y ↦ Classical.choose_spec (hex_step y)
      let u : ℕ → X := Nat.rec x (fun _ prev ↦ step prev)
      have hu0 : u 0 = x := rfl
      have husucc : ∀ k : ℕ, u (k + 1) = step (u k) := fun _ ↦ rfl
      have hfTil_u0_top : fTil (u 0) ≠ ⊤ := by
        rw [hu0]
        intro htop
        rw [htop] at hfTil_x_pos
        simp at hfTil_x_pos
      -- Energy sequence `e k = (fTil (u k)).toReal`
      have hstep_props : ∀ k : ℕ, fTil (u k) ≠ ⊤ ∧
          (fTil (u (k + 1))).toReal + ‖u (k + 1) - u k‖ ^ 2 / (2 * τ) ≤
            (fTil (u k)).toReal := by
        intro k
        induction k with
        | zero =>
          refine ⟨hfTil_u0_top, ?_⟩
          exact (toReal_add_norm_sub_sq_div_le_of_isMinOn hfTil_bot hfTil_u0_top
            (hstep_min (u 0))).2
        | succ m ih =>
          have hm1_top : fTil (u (m + 1)) ≠ ⊤ :=
            (toReal_add_norm_sub_sq_div_le_of_isMinOn hfTil_bot ih.1 (hstep_min (u m))).1
          refine ⟨hm1_top, ?_⟩
          exact (toReal_add_norm_sub_sq_div_le_of_isMinOn hfTil_bot hm1_top
            (hstep_min (u (m + 1)))).2
      let e : ℕ → ℝ := fun k ↦ (fTil (u k)).toReal
      have he_nn : ∀ k : ℕ, 0 ≤ e k := fun k ↦
        EReal.toReal_nonneg (hfTil_nn (u k))
      have he_dec : ∀ k : ℕ, e (k + 1) + ‖u (k + 1) - u k‖ ^ 2 / (2 * τ) ≤ e k :=
        fun k ↦ (hstep_props k).2
      have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
        have hsq : 0 ≤ ‖u (k + 1) - u k‖ ^ 2 / (2 * τ) := by positivity
        linarith [he_dec k]
      have he_lt_ηTil : ∀ k : ℕ, e k < ηTil := fun k ↦
        (he_anti (Nat.zero_le k)).trans_lt (by simpa [e, hu0] using hfTil_x_lt)
      have he_mem_ico : ∀ k : ℕ, e k ∈ desingIco η := fun k ↦
        ⟨he_nn k, (ENNReal.ofReal_lt_ofReal_iff hηTil_pos).2 (he_lt_ηTil k) |>.trans_le hηTil_le⟩
      -- Subgradient KL step bound whenever `u (k + 1) ∈ Metric.ball xBar r` and `0 < e (k + 1)`
      have hkl_step : ∀ k : ℕ, u (k + 1) ∈ Metric.ball xBar r → 0 < e (k + 1) →
          τ ≤ deriv φ (e (k + 1)) * ‖u (k + 1) - u k‖ := by
        intro k huk1_ball hek1_pos
        have huk1_top : fTil (u (k + 1)) ≠ ⊤ := (hstep_props (k + 1)).1
        have huk1_bot : fTil (u (k + 1)) ≠ ⊥ := hfTil_bot (u (k + 1))
        have hfk1_gt : f xBar < f (u (k + 1)) := by
          have hfTil_gt0 : (0 : EReal) < fTil (u (k + 1)) := by
            rw [← EReal.coe_toReal huk1_top huk1_bot]
            exact EReal.coe_lt_coe_iff.2 hek1_pos
          have hsub_gt : (0 : EReal) < f (u (k + 1)) - (cBar : EReal) := by
            by_contra! hle
            have hmax0 : fTil (u (k + 1)) = 0 := max_eq_right hle
            rw [hmax0] at hfTil_gt0
            exact lt_irrefl _ hfTil_gt0
          generalize f (u (k + 1)) = v at hsub_gt ⊢
          induction v with
          | bot => simp at hsub_gt
          | top => rw [← hcBar_eq]; exact EReal.coe_lt_top _
          | coe s =>
            rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hsub_gt
            rw [← hcBar_eq, EReal.coe_lt_coe_iff]
            linarith
        have hfk1_top : f (u (k + 1)) ≠ ⊤ := by
          intro htop
          have hfTil_top : fTil (u (k + 1)) = ⊤ := by simp [fTil, htop]
          exact huk1_top hfTil_top
        have hfk1_bot : f (u (k + 1)) ≠ ⊥ := hf_prop.ne_bot (u (k + 1))
        have hek1_eq : e (k + 1) = (f (u (k + 1))).toReal - (f xBar).toReal := by
          have hnonneg : 0 ≤ (f (u (k + 1))).toReal - cBar := by
            have h1 : cBar ≤ (f (u (k + 1))).toReal := EReal.coe_le_coe_iff.1
              (by
                rw [hcBar_eq, EReal.coe_toReal hfk1_top hfk1_bot]
                exact hfk1_gt.le)
            linarith
          have hmax : fTil (u (k + 1)) = (((f (u (k + 1))).toReal - cBar : ℝ) : EReal) := by
            dsimp only [fTil]
            conv_lhs => rw [← EReal.coe_toReal hfk1_top hfk1_bot, ← EReal.coe_sub]
            exact max_eq_left (EReal.coe_le_coe_iff.2 hnonneg)
          dsimp only [e]
          rw [hmax, EReal.toReal_coe]
        have hfk1_lt : f (u (k + 1)) < f xBar + (η : EReal) := by
          have hlt_ηTil : e (k + 1) < ηTil := he_lt_ηTil (k + 1)
          rw [hek1_eq] at hlt_ηTil
          have h1 : f (u (k + 1)) < f xBar + (ηTil : EReal) := by
            rw [← EReal.coe_toReal hfk1_top hfk1_bot, ← hcBar_eq, ← EReal.coe_add,
              EReal.coe_lt_coe_iff]
            linarith
          have henn_le : ((ηTil : EReal)) ≤ (η : EReal) := by
            have hcoe_enn : ((ηTil : ℝ) : EReal) = ((ENNReal.ofReal ηTil : ℝ≥0∞) : EReal) := by
              rw [EReal.coe_ennreal_ofReal, max_eq_left hηTil_pos.le]
            rw [hcoe_enn]
            exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hηTil_le
          exact h1.trans_le (add_le_add_right henn_le (f xBar))
        have hkl_at := hkl_ineq (u (k + 1)) huk1_ball hfk1_gt hfk1_lt
        have hcBar_gt : (cBar : EReal) < f (u (k + 1)) := by rwa [hcBar_eq]
        rw [← hek1_eq, ← innerFrechetSubdiff_max_sub_eq_of_gt hf_wlsc.lowerSemicontinuous cBar
          hcBar_gt] at hkl_at
        have hed := infEDist_zero_innerFrechetSubdiff_le_of_isMinOn hτ
          huk1_bot huk1_top (hstep_min (u k))
        have hprod := hkl_at.trans
          (mul_le_mul_right hed (ENNReal.ofReal (deriv φ (e (k + 1)))))
        have hnonneg_prod :
            0 ≤ deriv φ (e (k + 1)) * (1 / τ * ‖u (k + 1) - u k‖) :=
          mul_nonneg (hφ.deriv_pos ⟨hek1_pos, (he_mem_ico (k + 1)).2⟩).le
            (mul_nonneg (one_div_nonneg.2 hτ.le) (norm_nonneg _))
        rw [← ENNReal.ofReal_one,
          ← ENNReal.ofReal_mul (hφ.deriv_pos ⟨hek1_pos, (he_mem_ico (k + 1)).2⟩).le,
          ENNReal.ofReal_le_ofReal_iff hnonneg_prod] at hprod
        have hmul := mul_le_mul_of_nonneg_left hprod hτ.le
        have hrhs : τ * (deriv φ (e (k + 1)) * ((1 / τ) * ‖u (k + 1) - u k‖)) =
            deriv φ (e (k + 1)) * ‖u (k + 1) - u k‖ := by
          field_simp [hτ.ne']
        linarith
      -- Induction showing `u k ∈ Metric.ball xBar r` for all `k` (`main2024.tex:484-529`)
      have hu1_sq : ‖u 1 - u 0‖ ^ 2 ≤ 2 * τ * e 0 := by
        have hdiv : ‖u 1 - u 0‖ ^ 2 / (2 * τ) ≤ e 0 := by linarith [he_dec 0, he_nn 1]
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * τ)
        have hlhs : (2 * τ) * (‖u 1 - u 0‖ ^ 2 / (2 * τ)) = ‖u 1 - u 0‖ ^ 2 := by
          field_simp [hτ.ne']
        linarith
      have hu1_norm : ‖u 1 - u 0‖ ≤ Real.sqrt (2 * τ * e 0) := by
        rw [← Real.sqrt_sq (norm_nonneg (u 1 - u 0))]
        exact Real.sqrt_le_sqrt hu1_sq
      have hsqrt_lt : Real.sqrt (8 * τ * e 0) < r - rTil - 2 * φ ηTil := by
        have hnum_pos : 0 < r - rTil - 2 * φ ηTil := by linarith
        rw [← Real.sqrt_sq hnum_pos.le]
        apply Real.sqrt_lt_sqrt (by positivity)
        have hτ_bound1 : τ < (r - rTil - 2 * φ ηTil) ^ 2 / (16 * ηTil) := hτ_lt
        have he0_lt : e 0 < ηTil := he_lt_ηTil 0
        have hmul8 : 8 * τ * ηTil < (r - rTil - 2 * φ ηTil) ^ 2 / 2 := by
          have h1 : 8 * τ * ηTil < 8 * ((r - rTil - 2 * φ ηTil) ^ 2 / (16 * ηTil)) * ηTil := by
            nlinarith
          have h2 : 8 * ((r - rTil - 2 * φ ηTil) ^ 2 / (16 * ηTil)) * ηTil =
              (r - rTil - 2 * φ ηTil) ^ 2 / 2 := by
            field_simp [hηTil_pos.ne']
            ring
          linarith
        calc 8 * τ * e 0 ≤ 8 * τ * ηTil :=
              mul_le_mul_of_nonneg_left he0_lt.le (by positivity)
          _ < (r - rTil - 2 * φ ηTil) ^ 2 / 2 := hmul8
          _ < (r - rTil - 2 * φ ηTil) ^ 2 := half_lt_self (sq_pos_of_pos hnum_pos)
      have hx_dist_lt : ‖x - xBar‖ < rTil := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
      have hηTil_ico : ηTil ∈ desingIco η := ⟨hηTil_pos.le, hδ_lt⟩
      have huball_and_len : ∀ k : ℕ, u k ∈ Metric.ball xBar r ∧
          (∀ j : ℕ, j < k →
            (∑ i ∈ Finset.Icc 1 j, ‖u (i + 1) - u i‖) + ‖u (j + 1) - u j‖ ≤
              ‖u 1 - u 0‖ + 2 * φ (e 0)) := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          rcases k with _ | k
          · refine ⟨?_, fun j hj ↦ False.elim (Nat.not_lt_zero j hj)⟩
            rw [hu0, Metric.mem_ball, dist_eq_norm]
            exact hx_dist_lt.trans hrTil_lt
          · rcases k with _ | m
            · refine ⟨?_, fun j hj ↦ ?_⟩
              · rw [Metric.mem_ball, dist_eq_norm]
                change ‖u 1 - xBar‖ < r
                have htri : ‖u 1 - xBar‖ ≤ ‖u 1 - u 0‖ + ‖u 0 - xBar‖ := by
                  simpa using norm_add_le (u 1 - u 0) (u 0 - xBar)
                have hsq2 : Real.sqrt (2 * τ * e 0) ≤ Real.sqrt (8 * τ * e 0) :=
                  Real.sqrt_le_sqrt (by nlinarith [he_nn 0])
                have hφ_nn : 0 ≤ φ ηTil := hφ.nonneg hηTil_ico
                have hu0x : ‖u 1 - u 0‖ = ‖u 1 - x‖ := by rw [hu0]
                have hu0bar : ‖u 0 - xBar‖ = ‖x - xBar‖ := by rw [hu0]
                linarith
              · have hj0 : j = 0 := Nat.lt_one_iff.1 hj
                subst hj0
                simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, zero_add]
                linarith [hφ.nonneg (he_mem_ico 0)]
            · have hsum_bound : ∀ j : ℕ, j ≤ m + 1 →
                  ((∑ i ∈ Finset.Icc 1 j, ‖u (i + 1) - u i‖) + ‖u (j + 1) - u j‖ ≤
                    ‖u 1 - u 0‖ + 2 * φ (e 0)) ∧
                  ‖u (j + 1) - u 0‖ ≤ 2 * ‖u 1 - u 0‖ + 2 * φ (e 0) := by
                intro j hjm
                refine hφ.sum_Icc_norm_sub_le_of_proximal_steps (he_mem_ico 0) (he_mem_ico 1)
                  (he_mem_ico (j + 1)) (he_anti (Nat.zero_le 1)) (fun i hi1 hij ↦ ?_)
                rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨r, rfl⟩
                have hr1_lt : r + 1 < m + 2 := by omega
                have hball_r1 := (ih (r + 1) hr1_lt).1
                have he_r1 : e (r + 1) ∈ desingIco η := he_mem_ico (r + 1)
                exact hφ.two_mul_norm_sub_le_of_proximal_step hτ he_r1 (he_nn (r + 2))
                  (he_dec (r + 1)) (hkl_step r hball_r1)
              have hm1_norm := (hsum_bound (m + 1) le_rfl).2
              have h2sqrt : 2 * Real.sqrt (2 * τ * e 0) = Real.sqrt (8 * τ * e 0) := by
                have h4 : (2 : ℝ) = Real.sqrt 4 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                calc 2 * Real.sqrt (2 * τ * e 0)
                    = Real.sqrt 4 * Real.sqrt (2 * τ * e 0) := by rw [← h4]
                  _ = Real.sqrt (4 * (2 * τ * e 0)) :=
                      (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) _).symm
                  _ = Real.sqrt (8 * τ * e 0) := by ring_nf
              have hφ_e0_le : φ (e 0) ≤ φ ηTil :=
                hφ.monotoneOn (he_mem_ico 0) hηTil_ico (he_lt_ηTil 0).le
              refine ⟨?_, fun j hj ↦ (hsum_bound j (by omega)).1⟩
              rw [Metric.mem_ball, dist_eq_norm]
              change ‖u (m + 2) - xBar‖ < r
              have htop_tri : ‖u (m + 2) - xBar‖ ≤ ‖u (m + 2) - u 0‖ + ‖u 0 - xBar‖ := by
                simpa using norm_add_le (u (m + 2) - u 0) (u 0 - xBar)
              have hu0x : ‖u 1 - u 0‖ = ‖u 1 - x‖ := by rw [hu0]
              have hu0bar : ‖u 0 - xBar‖ = ‖x - xBar‖ := by rw [hu0]
              linarith
      -- Step 4: finite length -> Cauchy sequence -> convergence to `xStar` (`main2024.tex:531-563`)
      have hlen_bound : ∀ j : ℕ,
          (∑ i ∈ Finset.Icc 1 j, ‖u (i + 1) - u i‖) + ‖u (j + 1) - u j‖ ≤
            ‖u 1 - u 0‖ + 2 * φ (e 0) :=
        fun j ↦ (huball_and_len (j + 1)).2 j (Nat.lt_succ_self j)
      have hsum_all : ∀ n : ℕ,
          ∑ k ∈ Finset.range n, ‖u (k + 1) - u k‖ ≤ 2 * ‖u 1 - u 0‖ + 2 * φ (e 0) := by
        intro n
        rcases n with _ | m
        · simp only [Finset.range_zero, Finset.sum_empty]
          linarith [norm_nonneg (u 1 - u 0), hφ.nonneg (he_mem_ico 0)]
        · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m)]
          have hIco_eq : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
            ext k; simp
          rw [hIco_eq]
          simp only [zero_add]
          linarith [hlen_bound m, norm_nonneg (u (m + 1) - u m)]
      have hsummable : Summable (fun k : ℕ ↦ ‖u (k + 1) - u k‖) :=
        summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum_all
      have hcauchy : CauchySeq u := cauchySeq_of_summable_dist (by
        simpa only [dist_eq_norm, norm_sub_rev] using hsummable)
      obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
      -- Step 5: `e k → 0` and `fTil xStar = 0` (`main2024.tex:539-557`)
      have he_lim := tendsto_atTop_ciInf he_anti ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ he_nn k⟩
      set eBar : ℝ := ⨅ k : ℕ, e k
      have heBar_nn : 0 ≤ eBar := le_ciInf he_nn
      have heBar_eq0 : eBar = 0 := by
        by_contra! heBar_ne0
        have heBar_pos : 0 < eBar := lt_of_le_of_ne heBar_nn (Ne.symm heBar_ne0)
        have heBar_lt : eBar < ηTil := (ciInf_le ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ he_nn k⟩ 0).trans_lt
          (he_lt_ηTil 0)
        have heBar_oo : eBar ∈ desingIoo η :=
          ⟨heBar_pos, (ENNReal.ofReal_lt_ofReal_iff hηTil_pos).2 heBar_lt |>.trans_le hηTil_le⟩
        have hstep_diff0 : Tendsto (fun k : ℕ ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) := by
          simpa using hsummable.tendsto_atTop_zero
        have hderiv_lim : Tendsto (fun k : ℕ ↦ deriv φ (e (k + 1))) atTop (𝓝 (deriv φ eBar)) := by
          have hcont : ContinuousWithinAt (deriv φ) (desingIoo η) eBar :=
            hφ.continuousOn_deriv eBar heBar_oo
          refine hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (he_lim.comp (tendsto_add_atTop_nat 1)) (Eventually.of_forall fun k ↦ ?_))
          have hk_ge : eBar ≤ e (k + 1) := ciInf_le ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ he_nn i⟩ (k + 1)
          exact ⟨heBar_pos.trans_le hk_ge, (he_mem_ico (k + 1)).2⟩
        have hprod_lim : Tendsto (fun k : ℕ ↦ deriv φ (e (k + 1)) * ‖u (k + 1) - u k‖)
            atTop (𝓝 (deriv φ eBar * 0)) := hderiv_lim.mul hstep_diff0
        rw [mul_zero] at hprod_lim
        have hge_τ : ∀ k : ℕ, τ ≤ deriv φ (e (k + 1)) * ‖u (k + 1) - u k‖ := fun k ↦
          hkl_step k (huball_and_len (k + 1)).1 (heBar_pos.trans_le
            (ciInf_le ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ he_nn i⟩ (k + 1)))
        have hτ_le0 : τ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hprod_lim
          (Eventually.of_forall hge_τ)
        linarith
      have hfTil_xStar0 : fTil xStar = 0 := by
        have hliminf : fTil xStar ≤ liminf (fun k : ℕ ↦ fTil (u k)) atTop :=
          (hfTil_wlsc.lowerSemicontinuous.le_liminf xStar).trans
            (liminf_le_liminf_of_le hxStar_lim)
        have hlim_ereal : Tendsto (fun k : ℕ ↦ fTil (u k)) atTop (𝓝 (0 : EReal)) := by
          have heq_seq : (fun k : ℕ ↦ fTil (u k)) = fun k : ℕ ↦ (e k : EReal) := by
            ext k; exact (EReal.coe_toReal (hstep_props k).1 (hfTil_bot (u k))).symm
          have h0_coe : ((0 : ℝ) : EReal) = 0 := EReal.coe_zero
          rw [heq_seq, ← h0_coe, ← heBar_eq0]
          exact (continuous_coe_real_ereal.tendsto eBar).comp he_lim
        rw [hlim_ereal.liminf_eq] at hliminf
        exact le_antisymm hliminf (hfTil_nn xStar)
      have hxStar_mem : xStar ∈ sublevelSetLe f (f xBar) := by
        rw [hS_eq]; exact hfTil_xStar0
      -- Step 6: bound `Metric.infDist x S ≤ ‖xStar - x‖ ≤ 2 * ‖u 1 - u 0‖ + 2 * φ (e 0)`
      have hdist_xStar : Metric.infDist x (sublevelSetLe f (f xBar)) ≤ ‖xStar - x‖ := by
        have hd := Metric.infDist_le_dist_of_mem (x := x) hxStar_mem
        rwa [dist_eq_norm, norm_sub_rev] at hd
      have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖u k - x‖) atTop (𝓝 ‖xStar - x‖) :=
        ((hxStar_lim.sub tendsto_const_nhds).norm)
      have hnorm_bound : ∀ k : ℕ, ‖u k - x‖ ≤ 2 * ‖u 1 - u 0‖ + 2 * φ (e 0) := by
        intro k
        rcases k with _ | m
        · rw [hu0, sub_self, norm_zero]
          have h1 : 0 ≤ ‖u 1 - x‖ := norm_nonneg _
          have h2 : 0 ≤ φ (e 0) := hφ.nonneg (he_mem_ico 0)
          linarith
        · have hdiff : ‖u (m + 1) - u 0‖ ≤
              (∑ i ∈ Finset.Icc 1 m, ‖u (i + 1) - u i‖) + ‖u 1 - u 0‖ := by
            induction m with
            | zero => simp
            | succ r ihr =>
              rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le r))]
              have h1 : ‖u (r + 2) - u 0‖ ≤ ‖u (r + 2) - u (r + 1)‖ + ‖u (r + 1) - u 0‖ := by
                simpa using norm_add_le (u (r + 2) - u (r + 1)) (u (r + 1) - u 0)
              linarith
          have hm_len := hlen_bound m
          have hm1_nn : 0 ≤ ‖u (m + 1) - u m‖ := norm_nonneg _
          have hu0x : ‖u 1 - u 0‖ = ‖u 1 - x‖ := by rw [hu0]
          rw [hu0] at hdiff
          linarith
      have hxStar_bound : ‖xStar - x‖ ≤ 2 * ‖u 1 - u 0‖ + 2 * φ (e 0) :=
        le_of_tendsto_of_tendsto hnorm_lim tendsto_const_nhds (Eventually.of_forall hnorm_bound)
      have he0_eq : e 0 = (f x).toReal - (f xBar).toReal := by
        dsimp only [e]; rw [hu0, hfTil_x_eq]
      have hsqrt_u1 : 2 * ‖u 1 - u 0‖ ≤
          2 * Real.sqrt (2 * τ * ((f x).toReal - (f xBar).toReal)) := by
        rw [← he0_eq]
        linarith
      rw [he0_eq] at hxStar_bound
      linarith
    -- Pass `τ → 0⁺` (`main2024.tex:564`)
    have hlim_rhs : Tendsto (fun τ : ℝ ↦
        2 * Real.sqrt (2 * τ * ((f x).toReal - (f xBar).toReal)) +
          2 * φ ((f x).toReal - (f xBar).toReal))
        (𝓝[>] 0) (𝓝 (2 * φ ((f x).toReal - (f xBar).toReal))) := by
      have hcont : Continuous (fun τ : ℝ ↦
          2 * Real.sqrt (2 * τ * ((f x).toReal - (f xBar).toReal)) +
            2 * φ ((f x).toReal - (f xBar).toReal)) := by fun_prop
      have hval : 2 * Real.sqrt (2 * 0 * ((f x).toReal - (f xBar).toReal)) +
          2 * φ ((f x).toReal - (f xBar).toReal) = 2 * φ ((f x).toReal - (f xBar).toReal) := by
        simp
      exact (hcont.tendsto' 0 _ hval).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hτMax_pos] with τ (hτ : 0 < τ) hτ_ioo
    exact htau_bound τ hτ hτ_ioo.2

/-- Corollary of Theorem 2.4 (`\label{OM:KL0}` → `\label{OM:GEB}`, `main2024.tex:611-632`): any
proper, sequentially weakly lower semicontinuous functional `f` satisfying the limiting `KL`
condition at `xBar` satisfies the local growth error bound with factor `2`. -/
theorem SatisfiesLimitingKLAt.exists_pos_le_growthErrorBound {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous f)
    {xBar : X} {r : ℝ} {η : ℝ≥0∞} {φ : ℝ → ℝ}
    (hkl : SatisfiesLimitingKLAt f xBar r η φ) :
    ∃ rTil ηTil : ℝ, 0 < rTil ∧ rTil ≤ r ∧ 0 < ηTil ∧ ENNReal.ofReal ηTil ≤ η ∧
      ∀ x ∈ Metric.ball xBar rTil, f xBar ≤ f x → f x < f xBar + (ηTil : EReal) →
        Metric.infDist x (sublevelSetLe f (f xBar)) ≤ 2 * φ ((f x).toReal - (f xBar).toReal) :=
  hkl.satisfiesFrechetKLAt.exists_pos_le_growthErrorBound hf_prop hf_wlsc

/-! ### Levenberg–Marquardt (`\label{LGI}` → `\label{LEB}`, `main2024.tex:567-601`) -/

private lemma innerSL_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : H} : innerSL ℝ u = innerSL ℝ v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0 : ⟪u - v, u - v⟫_ℝ = 0 := by
    have hev : innerSL ℝ u (u - v) = innerSL ℝ v (u - v) := congrArg (· (u - v)) h
    simp only [innerSL_apply_apply] at hev
    rw [inner_sub_left]
    linarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

private lemma isWeakSeqLowerSemicontinuous_coe_of_continuous_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} (hg : Continuous g) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun z : E ↦ (g z : EReal)) := by
  rw [← TauCeti.isWeakSeqLowerSemicontinuousOn_univ, TauCeti.isWeakSeqLowerSemicontinuousOn_iff]
  intro x _ u _ hlim
  let b := Module.finBasis ℝ E
  have hcoord : ∀ i, Tendsto (fun n ↦ b.coord i (u n)) atTop (𝓝 (b.coord i x)) := fun i ↦ by
    let φ : StrongDual ℝ E := ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
    exact (WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ).continuousAt.tendsto.comp hlim
  have hnorm_lim : Tendsto u atTop (𝓝 x) := by
    have hfun : Tendsto (fun n ↦ b.equivFun (u n)) atTop (𝓝 (b.equivFun x)) :=
      tendsto_pi_nhds.mpr hcoord
    have hcomp := (b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.tendsto
      (b.equivFun x)).comp hfun
    simpa only [Function.comp_def, LinearEquiv.coe_coe, b.equivFun.symm_apply_apply] using hcomp
  have hlsc : LowerSemicontinuous (fun z : E ↦ (g z : EReal)) :=
    (continuous_coe_real_ereal.comp hg).lowerSemicontinuous
  exact (hlsc.le_liminf x).trans (liminf_le_liminf_of_le hnorm_lim)

/-- **Levenberg–Marquardt local error bound (`main2024.tex:570-600`, `(\ref{LGI}) → (\ref{LEB})`).**
Let `h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` be `C¹`, `S := {x | h x = 0}`,
`xStar ∈ S`, and `ψ x := (1 / 2) * ‖h x‖ ^ 2`. If `ψ` satisfies the Łojasiewicz gradient
inequality `ψ x ^ θ ≤ κ * ‖gradient ψ x‖` on `Metric.ball xStar ε` with `κ > 0`,
`ε > 0`, and `θ ∈ Set.Ioo (0 : ℝ) 1`, then there exist `β > 0` and `r > 0` such that
`β * Metric.infDist x S ≤ ‖h x‖ ^ (2 * (1 - θ))` for all `x ∈ Metric.ball xStar r`
(`\label{LEB}`, with exponent `δ = 2 * (1 - θ)`). -/
theorem exists_holder_error_bound_of_lojasiewicz_gradient_ineq {m n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 1 h)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : h xStar = 0)
    {κ ε θ : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlgi : ∀ x ∈ Metric.ball xStar ε,
      ((1 / 2) * ‖h x‖ ^ 2) ^ θ ≤ κ * ‖gradient (fun z ↦ (1 / 2) * ‖h z‖ ^ 2) x‖) :
    ∃ β r : ℝ, 0 < β ∧ 0 < r ∧
      ∀ x ∈ Metric.ball xStar r,
        β * Metric.infDist x {z : EuclideanSpace ℝ (Fin m) | h z = 0} ≤
          ‖h x‖ ^ (2 * (1 - θ)) := by
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (1 / 2) * ‖h z‖ ^ 2
  have hψ_nn : ∀ z, 0 ≤ ψ z := fun z ↦ by dsimp only [ψ]; positivity
  have hψ_xStar : ψ xStar = 0 := by simp [ψ, hxStar]
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_const.mul (hh.norm_sq ℝ)
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable one_ne_zero
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  let f : EuclideanSpace ℝ (Fin m) → EReal := fun z ↦ (ψ z : EReal)
  have hf_prop : TauCeti.IsProper f := by
    rw [TauCeti.isProper_def]
    exact ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨xStar, EReal.coe_ne_top _⟩⟩
  have hf_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous f :=
    isWeakSeqLowerSemicontinuous_coe_of_continuous_finiteDimensional hψ_cont
  have h1mθ : 0 < 1 - θ := sub_pos.2 hθ1
  let cφ : ℝ := κ / (1 - θ)
  have hcφ_pos : 0 < cφ := div_pos hκ h1mθ
  let φ : ℝ → ℝ := powerDesingFun cφ (1 - θ)
  have hφ : IsDesingularizingFun ⊤ φ :=
    isDesingularizingFun_top_powerDesingFun hcφ_pos ⟨h1mθ, sub_le_self 1 hθ0.le⟩
  have hkl : SatisfiesFrechetKLAt f xStar ε ⊤ φ := by
    refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, hε, hφ, fun x hx hgt _ ↦ ?_⟩
    have hψ_pos : 0 < ψ x := by
      rw [← hψ_xStar]
      exact EReal.coe_lt_coe_iff.1 hgt
    have hsubdiff_eq : VariationalAnalysis.innerFrechetSubdiff f x = {gradient ψ x} := by
      have hg_fderiv : HasFDerivAt ψ (innerSL ℝ (gradient ψ x)) x :=
        hasGradientAt_iff_hasFDerivAt.1 (hψ_diff x).hasGradientAt
      have hfderiv_eq : fderiv ℝ ψ x = innerSL ℝ (gradient ψ x) := hg_fderiv.fderiv
      ext v
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
        (hψ_diff x).hasFDerivAt.frechetSubdiff_coe_eq_singleton,
        mem_singleton_iff, hfderiv_eq, innerSL_eq_iff, mem_singleton_iff]
    rw [hsubdiff_eq, Metric.infEDist_singleton, edist_dist, dist_zero_left]
    have hsub0 : (f x).toReal - (f xStar).toReal = ψ x := by
      simp [f, hψ_xStar]
    rw [hsub0]
    have hderiv_φ : deriv φ (ψ x) = κ * ψ x ^ (-θ) := by
      have hd := deriv_powerDesingFun (c := cφ) (α := 1 - θ) hψ_pos
      have hexp : (1 - θ) - 1 = -θ := by ring
      have hcoeff : cφ * (1 - θ) = κ := by
        dsimp only [cφ]; field_simp [h1mθ.ne']
      rw [hd, hexp, hcoeff]
    rw [hderiv_φ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
    have hlgi_x : ψ x ^ θ ≤ κ * ‖gradient ψ x‖ := hlgi x hx
    have hpow_pos : 0 < ψ x ^ θ := Real.rpow_pos_of_pos hψ_pos θ
    have hmul := mul_le_mul_of_nonneg_left hlgi_x (Real.rpow_nonneg hψ_pos.le (-θ))
    have hcancel : ψ x ^ (-θ) * ψ x ^ θ = 1 := by
      rw [← Real.rpow_add hψ_pos, neg_add_cancel, Real.rpow_zero]
    linarith [show ψ x ^ (-θ) * (κ * ‖gradient ψ x‖) = κ * ψ x ^ (-θ) * ‖gradient ψ x‖ by ring]
  obtain ⟨rTil, ηTil, hrTil_pos, _, hηTil_pos, _, hgeb⟩ :=
    hkl.exists_pos_le_growthErrorBound hf_prop hf_wlsc
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.1 hψ_cont.continuousAt ηTil hηTil_pos
  let r : ℝ := min rTil δ₀
  have hr_pos : 0 < r := lt_min hrTil_pos hδ₀_pos
  have hS_eq : sublevelSetLe f (f xStar) = {z : EuclideanSpace ℝ (Fin m) | h z = 0} := by
    ext z
    simp only [mem_sublevelSetLe_iff, f, hψ_xStar, EReal.coe_zero, mem_ofPred_eq, ψ]
    refine ⟨fun hle ↦ ?_, fun hz ↦ by simp [hz]⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    have hsq_le : ‖h z‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖h z‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (h z)]) (norm_nonneg _)
    exact norm_eq_zero.1 hnorm0
  let C : ℝ := 2 * cφ * (1 / 2 : ℝ) ^ (1 - θ)
  have hC_pos : 0 < C := by
    dsimp only [C]; positivity
  refine ⟨C⁻¹, r, inv_pos.2 hC_pos, hr_pos, fun x hx ↦ ?_⟩
  have hx_rTil : x ∈ Metric.ball xStar rTil :=
    Metric.ball_subset_ball (min_le_left _ _) hx
  have hx_δ₀ : x ∈ Metric.ball xStar δ₀ :=
    Metric.ball_subset_ball (min_le_right _ _) hx
  have hψ_lt : ψ x < ηTil := by
    have hd := hδ₀_ball hx_δ₀
    rw [hψ_xStar, dist_zero_right, Real.norm_of_nonneg (hψ_nn x)] at hd
    exact hd
  have hgeb_x := hgeb x hx_rTil
    (EReal.coe_le_coe_iff.2 (by rw [hψ_xStar]; exact hψ_nn x))
    (by
      have hf_xStar : f xStar = ((0 : ℝ) : EReal) := by simp [f, hψ_xStar]
      have hf_x : f x = (ψ x : EReal) := rfl
      rw [hf_x, hf_xStar, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith)
  rw [hS_eq] at hgeb_x
  have hsub0 : (f x).toReal - (f xStar).toReal = ψ x := by
    simp [f, hψ_xStar]
  rw [hsub0] at hgeb_x
  by_cases hhx : h x = 0
  · have hx_mem : x ∈ {z : EuclideanSpace ℝ (Fin m) | h z = 0} := hhx
    rw [Metric.infDist_zero_of_mem hx_mem, mul_zero]
    exact Real.rpow_nonneg (norm_nonneg _) _
  · have hψ_pos : 0 < ψ x := by
      dsimp only [ψ]
      have hn : 0 < ‖h x‖ := norm_pos_iff.2 hhx
      positivity
    have hφ_eq : 2 * φ (ψ x) = C * ‖h x‖ ^ (2 * (1 - θ)) := by
      dsimp only [φ]
      rw [powerDesingFun_of_pos hψ_pos]
      dsimp only [ψ, C]
      rw [Real.mul_rpow (by positivity) (sq_nonneg _),
        ← Real.rpow_natCast ‖h x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
      ring
    rw [hφ_eq] at hgeb_x
    have hmul := mul_le_mul_of_nonneg_left hgeb_x (inv_nonneg.2 hC_pos.le)
    have hcancel : C⁻¹ * (C * ‖h x‖ ^ (2 * (1 - θ))) = ‖h x‖ ^ (2 * (1 - θ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
    rwa [hcancel] at hmul

/-! ### Non-degenerate nonconvex double-well witness (`f(x) = (x^2 - 1)^2` on `ℝ`) -/

/-- Non-degenerate nonconvex witness for Theorem 2.4: `f(x) = ((x^2 - 1)^2 : EReal)` on `ℝ` is
nonconvex (strictly higher at `0` than the midpoint of its two global minimizers `-1` and `1`),
proper, sequentially weakly lower semicontinuous, satisfies `SatisfiesFrechetKLAt` at `1` with
exponent `1 / 2`, and therefore satisfies the local growth error bound around `1`. -/
theorem exists_doubleWell_frechet_kl_and_growthErrorBound_witness :
    let f : ℝ → EReal := fun x ↦ (((x ^ 2 - 1) ^ 2 : ℝ) : EReal)
    ¬ Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} ∧
      TauCeti.IsProper f ∧
      TauCeti.IsWeakSeqLowerSemicontinuous f ∧
      SatisfiesFrechetKLAt f 1 (1 / 2) ⊤ (powerDesingFun (5 / 3) (1 / 2)) ∧
      ∃ rTil ηTil : ℝ, 0 < rTil ∧ rTil ≤ 1 / 2 ∧ 0 < ηTil ∧
        ∀ x ∈ Metric.ball (1 : ℝ) rTil, f 1 ≤ f x → f x < f 1 + (ηTil : EReal) →
          Metric.infDist x (sublevelSetLe f (f 1)) ≤
            2 * powerDesingFun (5 / 3) (1 / 2) ((f x).toReal - (f 1).toReal) := by
  dsimp only
  let g : ℝ → ℝ := fun x ↦ (x ^ 2 - 1) ^ 2
  let f : ℝ → EReal := fun x ↦ (g x : EReal)
  have hnot_conv : ¬ Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} := by
    intro hconv
    have h1 : ((-1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | f p.1 ≤ p.2} := by
      change f (-1) ≤ (0 : ℝ)
      dsimp only [f, g]
      norm_num
    have h2 : ((1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | f p.1 ≤ p.2} := by
      change f 1 ≤ (0 : ℝ)
      dsimp only [f, g]
      norm_num
    have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    change f ((1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * 1) ≤
      (((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 : ℝ) : EReal) at hmid
    dsimp only [f, g] at hmid
    rw [EReal.coe_le_coe_iff] at hmid
    norm_num at hmid
  have hf_prop : TauCeti.IsProper f := by
    rw [TauCeti.isProper_def]
    exact ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨1, EReal.coe_ne_top _⟩⟩
  have hg_cd : ContDiff ℝ 1 g := by dsimp only [g]; fun_prop
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable one_ne_zero
  have hf_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous f :=
    isWeakSeqLowerSemicontinuous_coe_of_continuous_finiteDimensional hg_cd.continuous
  have hφ : IsDesingularizingFun ⊤ (powerDesingFun (5 / 3) (1 / 2)) :=
    isDesingularizingFun_top_powerDesingFun (by norm_num) ⟨by norm_num, by norm_num⟩
  have hkl : SatisfiesFrechetKLAt f 1 (1 / 2) ⊤ (powerDesingFun (5 / 3) (1 / 2)) := by
    refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, by norm_num, hφ, fun x hx hgt _ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hx_gt_half : 1 / 2 < x := by linarith
    have hx_lt_three_half : x < 3 / 2 := by linarith
    have hf1 : f 1 = ((0 : ℝ) : EReal) := by
      dsimp only [f, g]; norm_num
    have hg_pos : 0 < g x := by
      have hgt' : ((0 : ℝ) : EReal) < (g x : EReal) := hf1 ▸ hgt
      exact EReal.coe_lt_coe_iff.1 hgt'
    have hx_ne1 : x ≠ 1 := by
      intro h1; subst h1; simp [g] at hg_pos
    have hsubdiff_eq : VariationalAnalysis.innerFrechetSubdiff f x = {gradient g x} := by
      have hg_fderiv : HasFDerivAt g (innerSL ℝ (gradient g x)) x :=
        hasGradientAt_iff_hasFDerivAt.1 (hg_diff x).hasGradientAt
      have hfderiv_eq : fderiv ℝ g x = innerSL ℝ (gradient g x) := hg_fderiv.fderiv
      ext v
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
        (hg_diff x).hasFDerivAt.frechetSubdiff_coe_eq_singleton,
        mem_singleton_iff, hfderiv_eq, innerSL_eq_iff, mem_singleton_iff]
    rw [hsubdiff_eq, Metric.infEDist_singleton, edist_dist, dist_zero_left]
    have hsub_eq : (f x).toReal - (f 1).toReal = g x := by
      have h1 : (f 1).toReal = 0 := by rw [hf1, EReal.toReal_coe]
      dsimp only [f]
      rw [EReal.toReal_coe, h1, sub_zero]
    rw [hsub_eq]
    have hgrad_g : gradient g x = 4 * x * (x ^ 2 - 1) := by
      have hd : HasDerivAt g (4 * x * (x ^ 2 - 1)) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
          simpa using ((hasDerivAt_id x).pow 2).sub_const 1
        have h2 := h1.pow 2
        convert h2 using 1
        ring
      exact hd.hasGradientAt.gradient
    have hderiv_φ : deriv (powerDesingFun (5 / 3) (1 / 2)) (g x) =
        (5 / 6 : ℝ) * g x ^ (-(1 / 2 : ℝ)) := by
      rw [deriv_powerDesingFun hg_pos]
      norm_num
    rw [hderiv_φ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
    have hsqrt_gx : Real.sqrt (g x) = (x + 1) * |x - 1| := by
      have hfac : g x = ((x + 1) * |x - 1|) ^ 2 := by
        dsimp only [g]
        have habs : |x - 1| ^ 2 = (x - 1) ^ 2 := sq_abs (x - 1)
        calc (x ^ 2 - 1) ^ 2 = (x + 1) ^ 2 * (x - 1) ^ 2 := by ring
          _ = (x + 1) ^ 2 * |x - 1| ^ 2 := by rw [habs]
          _ = ((x + 1) * |x - 1|) ^ 2 := by ring
      rw [hfac, Real.sqrt_sq (by positivity)]
    have hrpow_gx : g x ^ (-(1 / 2 : ℝ)) = (Real.sqrt (g x))⁻¹ := by
      rw [Real.rpow_neg hg_pos.le, Real.sqrt_eq_rpow]
    have hnorm_grad : ‖gradient g x‖ = 4 * x * (x + 1) * |x - 1| := by
      rw [hgrad_g, Real.norm_eq_abs,
        show 4 * x * (x ^ 2 - 1) = (4 * x * (x + 1)) * (x - 1) by ring,
        abs_mul, abs_of_pos (by positivity)]
    rw [hrpow_gx, hsqrt_gx, hnorm_grad]
    have hxp1_ne : x + 1 ≠ 0 := by linarith
    have habs_ne : |x - 1| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hx_ne1)
    have hsimp : (5 / 6 : ℝ) * ((x + 1) * |x - 1|)⁻¹ * (4 * x * (x + 1) * |x - 1|) =
        (10 / 3 : ℝ) * x := by
      field_simp [hxp1_ne, habs_ne]
      ring
    rw [hsimp]
    linarith
  obtain ⟨rTil, ηTil, hrTil_pos, hrTil_le, hηTil_pos, _, hgeb⟩ :=
    hkl.exists_pos_le_growthErrorBound hf_prop hf_wlsc
  exact ⟨hnot_conv, hf_prop, hf_wlsc, hkl, rTil, ηTil, hrTil_pos, hrTil_le, hηTil_pos, hgeb⟩

end Papers.arxiv_2310_03947
