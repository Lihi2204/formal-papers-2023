module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.TestProblemsBox
public import Papers.arxiv_2303_15459.TestProblemsPoly
public import Papers.arxiv_2303_15459.TestProblemsGradDep

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Analytical Test-Problem Discrepancies in `arXiv:2303.15459`

Formal counterexamples and disproof theorems for the three analytical test-problem discrepancies
identified in `main.tex`:

1. `erratum_initial_guess_isotropic_potential`: isotropic centered potential claim
   `u = (1 / 2)(x₁² - x₂²) f` for the bilinear bounding-box initial guess (`main.tex:659`).
2. `erratum_inward_fold_smoothness_and_f_zero`: false non-differentiability claim for `m` at
   `(1, 1 / 2)` (`main.tex:855`), non-immersed cusp (`γ' = 0`) contradicting boundary smoothness
   at `(√3 / 2, 1 / 2)` (`main.tex:861`), and vanishing right-hand side `f² = 0` on `∂X`.
3. `erratum_grad_dependent_gamma3_literal`: omitted factor `sin 1` in the linear term of `Γ₃^Y`
   for the gradient-dependent test problem (`main.tex:985`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open Set
open scoped Gradient

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private def coordProj (i : Fin 2) : E2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma coordProj_apply (i : Fin 2) (v : E2) : coordProj i v = v i :=
  rfl

private lemma e2_ext {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> [exact h0; exact h1]

private lemma hasGradientAt_iff_coord {f : E2 → ℝ} {x : E2} {a b : ℝ} :
    HasGradientAt f (e2 a b) x ↔ HasFDerivAt f (a • coordProj 0 + b • coordProj 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hL : (InnerProductSpace.toDual ℝ E2) (e2 a b) = a • coordProj 0 + b • coordProj 1 := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, add_apply,
      smul_apply, smul_eq_mul, coordProj_apply, e2_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [star_trivial]
    ring
  rw [hL]

/-! ### 1. Isotropic Centered Potential Claim for Bilinear Initial Guess (`main.tex:659`) -/

/-- Counterexample for the claim `m⁰ = ∇((1 / 2)(x₁² - x₂²) f)` with `f² = area(Ỹ) / area(X)` at
`main.tex:659`: for `X = [0, 1] × [0, 1]` and `Ỹ = [0, 4] × [0, 1]` (`area(Ỹ) / area(X) = 2²`, so
`f = 2`), `initialGuess 0 1 0 1 0 4 0 1` differs from `∇((1 / 2)(x₁² - x₂²) * 2)` at
`(1, 0) ∈ X`. -/
theorem erratum_initial_guess_isotropic_potential :
    let uIso : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 - x 1 ^ 2) * 2
    ((4 - 0 : ℝ) * (1 - 0)) / ((1 - 0) * (1 - 0)) = (2 : ℝ) ^ 2 ∧
      e2 1 0 ∈ boxRect 0 1 0 1 ∧
      initialGuess 0 1 0 1 0 4 0 1 (e2 1 0) = e2 4 1 ∧
      gradient uIso (e2 1 0) = e2 2 0 ∧
      initialGuess 0 1 0 1 0 4 0 1 (e2 1 0) ≠ gradient uIso (e2 1 0) := by
  intro uIso
  have harea : ((4 - 0 : ℝ) * (1 - 0)) / ((1 - 0) * (1 - 0)) = (2 : ℝ) ^ 2 := by norm_num
  have hmem : e2 1 0 ∈ boxRect 0 1 0 1 := by
    rw [mem_boxRect_iff]
    simp [e2_apply]
  have hm0 : initialGuess 0 1 0 1 0 4 0 1 (e2 1 0) = e2 4 1 := by
    rw [initialGuess_apply, e2_apply, e2_apply]
    refine e2_ext ?_ ?_ <;> dsimp <;> norm_num
  have hgrad : gradient uIso (e2 1 0) = e2 2 0 := by
    refine (hasGradientAt_iff_coord.mpr ?_).gradient
    have hfun : uIso = fun x : E2 ↦ x 0 ^ 2 - x 1 ^ 2 := by
      ext x; dsimp [uIso]; ring
    rw [hfun]
    have hfd := ((coordProj 0).hasFDerivAt (x := e2 1 0)).pow 2 |>.sub
      (((coordProj 1).hasFDerivAt (x := e2 1 0)).pow 2)
    refine hfd.congr_fderiv ?_
    ext v
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, coordProj_apply, e2_apply]
    norm_num
  refine ⟨harea, hmem, hm0, hgrad, ?_⟩
  rw [hm0, hgrad]
  intro heq
  have h0 := congrArg (fun v : E2 ↦ v 0) heq
  simp [e2_apply] at h0

/-! ### 2. Inward Fold: Smoothness of `m` and Cusp / Vanishing `f²` (`main.tex:855, 861`) -/

/-- Refutation of the non-differentiability claim for `m` at `(1, 1 / 2)` (`main.tex:855`) and
the boundary smoothness / positivity claims at `(√3 / 2, 1 / 2)` (`main.tex:861, 94`) in the
inward-fold example: `inwardFoldM` is `C^ω` on all of `ℝ²` (in particular differentiable at
`(1, 1 / 2)`), while at `(√3 / 2, 1 / 2) ∈ frontier ([0, 1] × [-1 / 2, 1 / 2])` the velocity
`deriv (inwardFoldGammaY 1) (√3 / 2)` vanishes and `inwardFoldFSq (e2 (√3 / 2) (1 / 2)) = 0`
(so `det D²u = 0` at that boundary point). -/
theorem erratum_inward_fold_smoothness_and_f_zero :
    ContDiff ℝ ⊤ inwardFoldM ∧
      DifferentiableAt ℝ inwardFoldM (e2 1 (1 / 2)) ∧
      e2 (Real.sqrt 3 / 2) (1 / 2) ∈ frontier (boxRect 0 1 (-1 / 2) (1 / 2)) ∧
      deriv (inwardFoldGammaY 1) (Real.sqrt 3 / 2) = 0 ∧
      inwardFoldFSq (e2 (Real.sqrt 3 / 2) (1 / 2)) = 0 ∧
      PaperLib.PDE.mongeAmpereDet inwardFoldU (e2 (Real.sqrt 3 / 2) (1 / 2)) = 0 := by
  have hm_cd : ContDiff ℝ ⊤ inwardFoldM := by
    have hgrad : gradient inwardFoldU = inwardFoldM := funext gradient_inwardFoldU
    rw [← hgrad]
    exact contDiff_inwardFoldU.gradient_right (m := ⊤) le_top
  have hm_diff : DifferentiableAt ℝ inwardFoldM (e2 1 (1 / 2)) :=
    hm_cd.differentiable (by simp) (e2 1 (1 / 2))
  have hs_mem : Real.sqrt 3 / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have h2 : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact ⟨by linarith, by linarith⟩
  have hx_mem : e2 (Real.sqrt 3 / 2) (1 / 2) ∈ frontier (boxRect 0 1 (-1 / 2) (1 / 2)) := by
    have hseg : boxBoundarySeg 0 1 (-1 / 2) (1 / 2) 1 (Real.sqrt 3 / 2) =
        e2 (Real.sqrt 3 / 2) (1 / 2) := by
      rw [boxBoundarySeg_one, e2_apply]
      refine e2_ext ?_ rfl
      dsimp
      ring
    rw [← hseg]
    exact boxBoundarySeg_mem_frontier_boxRect (by norm_num) (by norm_num) 1 hs_mem
  have hdet0 : PaperLib.PDE.mongeAmpereDet inwardFoldU (e2 (Real.sqrt 3 / 2) (1 / 2)) = 0 := by
    have hpde := mongeAmpereDet_inwardFoldU (e2 (Real.sqrt 3 / 2) (1 / 2))
    rw [inwardFoldFSq_cusp] at hpde
    linarith
  exact ⟨hm_cd, hm_diff, hx_mem, deriv_inwardFoldGammaY_one_cusp, inwardFoldFSq_cusp, hdet0⟩

/-! ### 3. Gradient-Dependent Example: Omitted `sin 1` in `Γ₃^Y` (`main.tex:985`) -/

/-- Counterexample for omitting `sin 1` from the linear term `(3 / 2) * s` of `Γ₃^Y` at
`main.tex:985` in the gradient-dependent test problem: evaluating the literal expression at
`s = 1` gives first coordinate `3 / 2 - (5 / 2) * sin 1 > -sin 1`, so it lies outside
`gradient gradDepU '' (boxBoundarySeg (-1) 1 1 (3 / 2) 2 '' Icc 0 1)` and disagrees with the
adjacent segment endpoint `gradDepGammaY 3 0`. -/
theorem erratum_grad_dependent_gamma3_literal :
    let gamma3Literal : ℝ → E2 := fun s ↦
      e2 (-(Real.sin 1 / 4) * s ^ 2 + (3 / 2 : ℝ) * s - 9 * Real.sin 1 / 4)
        (-(Real.cos 1) * s + 3 * Real.cos 1)
    gamma3Literal 1 0 = 3 / 2 - (5 / 2 : ℝ) * Real.sin 1 ∧
      -Real.sin 1 < gamma3Literal 1 0 ∧
      gamma3Literal 1 ∉
        gradient gradDepU '' (boxBoundarySeg (-1) 1 1 (3 / 2) 2 '' Set.Icc 0 1) ∧
      gamma3Literal 1 ≠ gradDepGammaY 3 0 := by
  intro gamma3Literal
  have hval : gamma3Literal 1 0 = 3 / 2 - (5 / 2 : ℝ) * Real.sin 1 := by
    simp only [gamma3Literal, e2_apply]
    dsimp
    ring
  have hsin_lt_one : Real.sin 1 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (1 : ℝ), Real.cos_one_pos]
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hgt : -Real.sin 1 < gamma3Literal 1 0 := by
    rw [hval]
    linarith
  have hnotMem : gamma3Literal 1 ∉
      gradient gradDepU '' (boxBoundarySeg (-1) 1 1 (3 / 2) 2 '' Set.Icc 0 1) := by
    rintro ⟨_, ⟨s, hs, rfl⟩, heq⟩
    rw [gradient_gradDepU_boxBoundarySeg] at heq
    have h0 := congrArg (fun v : E2 ↦ v 0) heq
    rw [gradDepGammaY_two] at h0
    dsimp at h0
    have hfac : -(Real.sin 1 / 4) * s ^ 2 + (3 * Real.sin 1 / 2) * s - 9 * Real.sin 1 / 4 =
        -(Real.sin 1) * (3 / 2 - s / 2) ^ 2 := by ring
    have hsq_ge : 1 ≤ (3 / 2 - s / 2) ^ 2 := by
      have hge1 : 1 ≤ 3 / 2 - s / 2 := by linarith [hs.2]
      nlinarith
    have hle : gradDepGammaY 2 s 0 ≤ -Real.sin 1 := by
      rw [gradDepGammaY_two]
      dsimp
      rw [hfac]
      nlinarith
    have h0' : -(Real.sin 1 / 4) * s ^ 2 + (3 * Real.sin 1 / 2) * s - 9 * Real.sin 1 / 4 =
        gamma3Literal 1 0 := h0
    have hle' : -(Real.sin 1 / 4) * s ^ 2 + (3 * Real.sin 1 / 2) * s - 9 * Real.sin 1 / 4 ≤
        -Real.sin 1 := by
      rw [hfac]
      nlinarith
    linarith
  have hne : gamma3Literal 1 ≠ gradDepGammaY 3 0 := by
    intro heq
    have h0 := congrArg (fun v : E2 ↦ v 0) heq
    rw [gradDepGammaY_three, hval] at h0
    dsimp at h0
    rw [show (2 : ℝ) * 0 - 1 = -1 by ring, Real.sin_neg] at h0
    linarith
  exact ⟨hval, hgt, hnotMem, hne⟩

end Papers.arxiv_2303_15459

end
