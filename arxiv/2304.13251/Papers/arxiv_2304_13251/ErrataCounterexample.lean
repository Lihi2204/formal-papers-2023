module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankalp Tiwari, Anindya Chatterjee,
   "Solution of planar elastic stress problems using stress basis functions", arXiv:2304.13251,
   https://arxiv.org/abs/2304.13251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SmoothBoundary.Basic
public import Papers.arxiv_2304_13251.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Counterexamples and Witnesses for Source Discrepancies in `arXiv:2304.13251v1`

Formal counterexamples and numerical/symbolic witnesses on canonical `Mathlib`/`TauCeti`/
`PaperLib` carriers for every discrepancy identified in `ManuscriptArXiv.tex`:

1. **Main discrepancy (`ManuscriptArXiv.tex:1355`)**: Multiply-connected body-force claim for
   the modified planar trace functional `\mathcal{T}_b` (`bodyForceTraceEnergy`). On the
   annulus `Ω = closedBall 0 2 \ ball 0 1` with `Y = 1, ν = 0`, `V(x) = x₁`, `b = -∇V = (0, -1)`,
   we construct an explicit `C^∞` compatible equilibrium stress `ceStressStar` whose net
   traction force on the inner hole `sphere 0 1` is **exactly zero**, together with a smooth
   residual stress `ceEta` (`IsResidualStress`) such that a nonzero scalar multiple
   `ceStressStar + c • ceEta` strictly decreases `bodyForceTraceEnergy` below that of the true
   stress `ceStressStar`.
2. **`ManuscriptArXiv.tex:370`**: Sign error in `F₂` (`+((1+ν)/Y) ∮ τ_{r1} ds`, not `-`).
3. **`ManuscriptArXiv.tex:699`**: Example 2 smooth pressure `\hat{p}` has total force
   `4/15 ≠ 1/2`.
4. **`ManuscriptArXiv.tex:765`**: Example 3 printed `σ_{rrp}, σ_{θθp}` violates radial ODE
   `\ref{spIH}`.
5. **`ManuscriptArXiv.tex:980`**: Example 5 `sigmapap` violates Cesàro integral condition
   `\ref{ceap}` at `Y = 1, ν = 33/100`.
6. **`ManuscriptArXiv.tex:1029` vs `1031` & `1145`**: Example 6 `f(x)` sign flip and Example 8
   orthotropic tensor `anisoC` lacking major symmetry (`HasMajorSymm`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13251

open Elasticity Matrix MeasureTheory Metric Real Set TauCeti.PDE
open scoped ContDiff InnerProductSpace Interval Topology

/-! ### 0. Private Planar Derivative Helpers -/

section Helpers

private abbrev ceP0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
private abbrev ceP1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1

private def ceRSq (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 + x 1 ^ 2

private lemma ceRSq_eq_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ceRSq x = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [ceRSq]

private lemma ceRSq_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : 0 < ceRSq x := by
  rw [ceRSq_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)

private lemma ceHasFDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      ((1 : ℝ) • ceP0 + (0 : ℝ) • ceP1) x := by
  simpa using ceP0.hasFDerivAt (x := x)

private lemma ceHasFDerivAt_coord1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      ((0 : ℝ) • ceP0 + (1 : ℝ) • ceP1) x := by
  simpa using ceP1.hasFDerivAt (x := x)

private lemma ceHasFDerivAt_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c)
      ((0 : ℝ) • ceP0 + (0 : ℝ) • ceP1) x := by
  simpa using hasFDerivAt_const c x

private lemma ceHasFDerivAt_add {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ}
    (hf : HasFDerivAt f (a₁ • ceP0 + b₁ • ceP1) x)
    (hg : HasFDerivAt g (a₂ • ceP0 + b₂ • ceP1) x) :
    HasFDerivAt (fun y ↦ f y + g y) ((a₁ + a₂) • ceP0 + (b₁ + b₂) • ceP1) x := by
  convert hf.add hg using 1; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma ceHasFDerivAt_sub {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ}
    (hf : HasFDerivAt f (a₁ • ceP0 + b₁ • ceP1) x)
    (hg : HasFDerivAt g (a₂ • ceP0 + b₂ • ceP1) x) :
    HasFDerivAt (fun y ↦ f y - g y) ((a₁ - a₂) • ceP0 + (b₁ - b₂) • ceP1) x := by
  convert hf.sub hg using 1
  ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

private lemma ceHasFDerivAt_neg {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : HasFDerivAt f (a • ceP0 + b • ceP1) x) :
    HasFDerivAt (fun y ↦ -f y) ((-a) • ceP0 + (-b) • ceP1) x := by
  convert hf.neg using 1
  ext v; simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]; ring

private lemma ceHasFDerivAt_const_mul (c : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : HasFDerivAt f (a • ceP0 + b • ceP1) x) :
    HasFDerivAt (fun y ↦ c * f y) ((c * a) • ceP0 + (c * b) • ceP1) x := by
  convert hf.const_mul c using 1
  ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma ceHasFDerivAt_mul {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ}
    (hf : HasFDerivAt f (a₁ • ceP0 + b₁ • ceP1) x)
    (hg : HasFDerivAt g (a₂ • ceP0 + b₂ • ceP1) x) :
    HasFDerivAt (fun y ↦ f y * g y)
      ((a₁ * g x + f x * a₂) • ceP0 + (b₁ * g x + f x * b₂) • ceP1) x := by
  convert hf.mul hg using 1; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma ceHasFDerivAt_comp {h : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {h' a b : ℝ}
    (hh : HasDerivAt h h' (f x)) (hf : HasFDerivAt f (a • ceP0 + b • ceP1) x) :
    HasFDerivAt (fun y ↦ h (f y)) ((h' * a) • ceP0 + (h' * b) • ceP1) x :=
  (hh.hasFDerivAt.comp x hf).congr_fderiv (by
    ext v; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring)

private lemma ceHasFDerivAt_rSq (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ceRSq ((2 * x 0) • ceP0 + (2 * x 1) • ceP1) x := by
  have h0 := ceHasFDerivAt_mul (ceHasFDerivAt_coord0 x) (ceHasFDerivAt_coord0 x)
  have h1 := ceHasFDerivAt_mul (ceHasFDerivAt_coord1 x) (ceHasFDerivAt_coord1 x)
  convert ceHasFDerivAt_add h0 h1 using 1
  · ext y; simp [ceRSq, sq]
  · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma ceHasFDerivAt_div_lin {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ} (hgx : g x ≠ 0)
    (hf : HasFDerivAt f (a₁ • ceP0 + b₁ • ceP1) x)
    (hg : HasFDerivAt g (a₂ • ceP0 + b₂ • ceP1) x) :
    HasFDerivAt (fun y ↦ f y / g y)
      (((a₁ * g x - f x * a₂) / g x ^ 2) • ceP0 +
        ((b₁ * g x - f x * b₂) / g x ^ 2) • ceP1) x := by
  have hinv := ceHasFDerivAt_comp (hasDerivAt_inv hgx) hg
  convert ceHasFDerivAt_mul hf hinv using 1
  · ext y; ring
  · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [hgx]; ring

private lemma ceFderiv_e0 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hf : HasFDerivAt f (a • ceP0 + b • ceP1) x) :
    fderiv ℝ f x (EuclideanSpace.single 0 (1 : ℝ)) = a := by
  rw [hf.fderiv]; simp

private lemma ceFderiv_e1 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hf : HasFDerivAt f (a • ceP0 + b • ceP1) x) :
    fderiv ℝ f x (EuclideanSpace.single 1 (1 : ℝ)) = b := by
  rw [hf.fderiv]; simp

private lemma ceDivVec_hasFDerivAt {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {a₀ b₀ a₁ b₁ : ℝ}
    (h0 : HasFDerivAt (fun y ↦ v y 0) (a₀ • ceP0 + b₀ • ceP1) x)
    (h1 : HasFDerivAt (fun y ↦ v y 1) (a₁ • ceP0 + b₁ • ceP1) x) :
    divVec v x = a₀ + b₁ := by
  have hdiff : DifferentiableAt ℝ v x := by
    change DifferentiableAt ℝ (fun y ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ v y i) x
    refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp
      x (differentiableAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact h0.differentiableAt
    · exact h1.differentiableAt
  rw [divVec_eq_sum_single hdiff, Fin.sum_univ_two, ceFderiv_e0 h0, ceFderiv_e1 h1]

private lemma ceContDiffOn_rSq : ContDiffOn ℝ ⊤ ceRSq ({0}ᶜ) :=
  ((ceP0.contDiff.pow 2).add (ceP1.contDiff.pow 2)).contDiffOn

end Helpers

/-! ### 1. Main Discrepancy (`ManuscriptArXiv.tex:1355`): Multiply-Connected Body-Force Claim -/

section BodyForceCounterexample

/-- Annular multiply-connected domain `Ω = closedBall 0 2 \ ball 0 1`. -/
def ceAnnulus : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2 \ ball 0 1

private lemma ceAnnulus_subset_compl_zero :
    ceAnnulus ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := fun _ hx h0 ↦ by
  change _ ∈ closedBall 0 2 \ ball 0 1 at hx
  exact hx.2 (mem_ball.mpr (by simp [mem_singleton_iff.mp h0]))

/-- Body-force potential `V(x) = x₁` (`b = -∇V = (0, -1)`). -/
def ceV (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1

/-- Uniform downward gravitational body force `b = (0, -1) = -∇V`. -/
def ceB (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]

/-- Compatible displacement field `u_*` on `{0}ᶜ` with Kelvin singularity cancelling the inner
hole force of `y e_y ⊗ e_y` (`Y = 1, ν = 0`). -/
def ceDispStar (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let R := ceRSq x
  !₂[x 0 * x 1 / (4 * R), x 1 ^ 2 / 2 - (3 / 8) * Real.log R - x 0 ^ 2 / (4 * R)]

/-- Exact symmetric stress tensor `σ_*` (`Y = 1, ν = 0`) corresponding to `ceDispStar`. -/
def ceStressStar (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let R := ceRSq x
  !![(x 1 ^ 3 - x 0 ^ 2 * x 1) / (4 * R ^ 2), (-x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) / (4 * R ^ 2);
     (-x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) / (4 * R ^ 2),
       x 1 + (-3 * x 1 ^ 3 - x 0 ^ 2 * x 1) / (4 * R ^ 2)]

lemma ceStressStar_isSymm (x : EuclideanSpace ℝ (Fin 2)) : (ceStressStar x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ceStressStar]

theorem ceStressStar_isRegularStressOn : IsRegularStressOn ceStressStar ({0}ᶜ) := by
  refine isRegularStressOn_iff.mpr ⟨fun x _ ↦ ceStressStar_isSymm x, fun i j ↦ ?_⟩
  have hden : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ 4 * ceRSq y ^ 2) ({0}ᶜ) :=
    ((contDiffOn_const (c := (4 : ℝ))).mul (ceContDiffOn_rSq.pow 2)).of_le (by simp)
  have hne : ∀ y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))), 4 * ceRSq y ^ 2 ≠ 0 := fun y hy ↦
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (ceRSq_pos hy).ne')
  have h0 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ({0}ᶜ) :=
    ceP0.contDiff.contDiffOn
  have h1 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ({0}ᶜ) :=
    ceP1.contDiff.contDiffOn
  fin_cases i <;> fin_cases j
  · exact ((h1.pow 3).sub ((h0.pow 2).mul h1)).div hden hne
  · exact ((((h0.pow 3).neg).sub (((contDiffOn_const (c := (3 : ℝ))).mul h0).mul
      (h1.pow 2)))).div hden hne
  · exact ((((h0.pow 3).neg).sub (((contDiffOn_const (c := (3 : ℝ))).mul h0).mul
      (h1.pow 2)))).div hden hne
  · exact h1.add
      ((((contDiffOn_const (c := (-3 : ℝ))).mul (h1.pow 3)).sub
        ((h0.pow 2).mul h1)).div hden hne)

theorem ceStressStar_tensorDiv {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    tensorDiv ceStressStar x = !₂[0, 1] := by
  have hR : ceRSq x ≠ 0 := (ceRSq_pos hx).ne'
  have hd_den := ceHasFDerivAt_const_mul 4 (ceHasFDerivAt_mul (ceHasFDerivAt_rSq x)
    (ceHasFDerivAt_rSq x))
  have hd_den' : HasFDerivAt (fun y ↦ 4 * ceRSq y ^ 2)
      ((16 * x 0 * ceRSq x) • ceP0 + (16 * x 1 * ceRSq x) • ceP1) x := by
    convert hd_den using 1
    · ext y; ring
    · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have h0 := ceHasFDerivAt_coord0 x
  have h1 := ceHasFDerivAt_coord1 x
  have hn00 := ceHasFDerivAt_sub (ceHasFDerivAt_mul (ceHasFDerivAt_mul h1 h1) h1)
    (ceHasFDerivAt_mul (ceHasFDerivAt_mul h0 h0) h1)
  have hn01 := ceHasFDerivAt_sub (ceHasFDerivAt_neg (ceHasFDerivAt_mul (ceHasFDerivAt_mul h0 h0)
    h0)) (ceHasFDerivAt_const_mul 3 (ceHasFDerivAt_mul h0 (ceHasFDerivAt_mul h1 h1)))
  have hn11 := ceHasFDerivAt_sub
    (ceHasFDerivAt_const_mul (-3) (ceHasFDerivAt_mul (ceHasFDerivAt_mul h1 h1) h1))
    (ceHasFDerivAt_mul (ceHasFDerivAt_mul h0 h0) h1)
  have h00 := ceHasFDerivAt_div_lin (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR)) hn00 hd_den'
  have h01 := ceHasFDerivAt_div_lin (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR)) hn01 hd_den'
  have h11 := ceHasFDerivAt_add h1
    (ceHasFDerivAt_div_lin (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR)) hn11 hd_den')
  have heq00 : (fun y ↦ ceStressStar y 0 0) =
      fun y ↦ (y 1 * y 1 * y 1 - y 0 * y 0 * y 1) / (4 * ceRSq y ^ 2) := by
    ext y; simp [ceStressStar]; ring
  have heq01 : (fun y ↦ ceStressStar y 0 1) =
      fun y ↦ (-(y 0 * y 0 * y 0) - 3 * (y 0 * (y 1 * y 1))) / (4 * ceRSq y ^ 2) := by
    ext y; simp [ceStressStar]; ring
  have heq10 : (fun y ↦ ceStressStar y 1 0) = fun y ↦ ceStressStar y 0 1 := by
    ext y; simp [ceStressStar]
  have heq11 : (fun y ↦ ceStressStar y 1 1) =
      fun y ↦ y 1 + (-3 * (y 1 * y 1 * y 1) - y 0 * y 0 * y 1) / (4 * ceRSq y ^ 2) := by
    ext y; simp [ceStressStar]; ring
  rw [← heq00] at h00; rw [← heq01] at h01; rw [← heq11] at h11
  have h10 : HasFDerivAt (fun y ↦ ceStressStar y 1 0) _ x := heq10 ▸ h01
  have hRdef : x 0 ^ 2 + x 1 ^ 2 = ceRSq x := rfl
  ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [tensorDiv_apply, Fin.sum_univ_two, Matrix.cons_val_zero]
    rw [ceFderiv_e0 h00, ceFderiv_e1 h01]
    field_simp [hR]; rw [← hRdef]; ring
  · simp only [tensorDiv_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ceFderiv_e0 h10, ceFderiv_e1 h11]
    field_simp [hR]; rw [← hRdef]; ring

theorem ceStressStar_isBodyForceStress :
    IsBodyForceStress ceStressStar ceAnnulus ({0}ᶜ) ceB (stressTraction ceStressStar ceAnnulus) :=
  isBodyForceStress_iff.mpr ⟨isTractionAdmissible_iff.mpr
    ⟨ceStressStar_isRegularStressOn, fun _ _ ↦ rfl⟩, fun x hx ↦ by
      rw [ceStressStar_tensorDiv (ceAnnulus_subset_compl_zero hx)]
      ext i; fin_cases i <;> simp [ceB]⟩

theorem ceStressStar_isCompatibleStrain :
    IsCompatibleStrain (fun x ↦ applyMatrix (planeStrainCompliance 1 0) (ceStressStar x))
      ({0}ᶜ) := by
  refine isCompatibleStrain_iff.mpr ⟨ceDispStar, ?_, fun x hx ↦ ?_⟩
  · have hlog : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (ceRSq y)) ({0}ᶜ) :=
      (Real.contDiffOn_log (n := 1)).comp (ceContDiffOn_rSq.of_le (by simp))
        fun y hy ↦ (ceRSq_pos hy).ne'
    have h4R : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ 4 * ceRSq y) ({0}ᶜ) :=
      (contDiffOn_const (c := (4 : ℝ))).mul (ceContDiffOn_rSq.of_le (by simp))
    have h4R_ne : ∀ y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))), 4 * ceRSq y ≠ 0 := fun y hy ↦
      mul_ne_zero (by norm_num) (ceRSq_pos hy).ne'
    have h0 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ({0}ᶜ) :=
      ceP0.contDiff.contDiffOn
    have h1 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ({0}ᶜ) :=
      ceP1.contDiff.contDiffOn
    have hpi : ContDiffOn ℝ 1 (fun y (i : Fin 2) ↦ ceDispStar y i) ({0}ᶜ) := by
      refine contDiffOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact ((h0.mul h1).div h4R h4R_ne).congr fun y _ ↦ rfl
      · exact ((((h1.pow 2).div_const 2).sub
          ((contDiffOn_const (c := (3 / 8 : ℝ))).mul hlog)).sub
          ((h0.pow 2).div h4R h4R_ne)).congr fun y _ ↦ rfl
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn hpi
  · have hx0 : x ≠ 0 := hx
    have hR : ceRSq x ≠ 0 := (ceRSq_pos hx0).ne'
    have h4R : 4 * ceRSq x ≠ 0 := mul_ne_zero (by norm_num) hR
    have h0 := ceHasFDerivAt_coord0 x
    have h1 := ceHasFDerivAt_coord1 x
    have hd4R := ceHasFDerivAt_const_mul 4 (ceHasFDerivAt_rSq x)
    have hdu0 := ceHasFDerivAt_div_lin h4R (ceHasFDerivAt_mul h0 h1) hd4R
    have heq_u0 : (fun y ↦ ceDispStar y 0) = fun y ↦ y 0 * y 1 / (4 * ceRSq y) := by
      ext y; simp [ceDispStar]
    rw [← heq_u0] at hdu0
    have hlog := ceHasFDerivAt_comp (Real.hasDerivAt_log hR) (ceHasFDerivAt_rSq x)
    have hsq1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2 / 2)
        ((0 : ℝ) • ceP0 + (x 1) • ceP1) x := by
      convert ceHasFDerivAt_const_mul (1 / 2) (ceHasFDerivAt_mul h1 h1) using 1
      · ext y; ring
      · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hsq0 := ceHasFDerivAt_div_lin h4R (ceHasFDerivAt_mul h0 h0) hd4R
    have hdu1 := ceHasFDerivAt_sub (ceHasFDerivAt_sub hsq1 (ceHasFDerivAt_const_mul (3 / 8) hlog))
      hsq0
    have heq_u1 : (fun y ↦ ceDispStar y 1) =
        fun y ↦ y 1 ^ 2 / 2 - (3 / 8) * Real.log (ceRSq y) - y 0 * y 0 / (4 * ceRSq y) := by
      ext y; simp [ceDispStar, sq]
    rw [← heq_u1] at hdu1
    have hdef : ∀ i j : Fin 2,
        Matrix.deformationMatrix ceDispStar x i j =
          fderiv ℝ (fun y ↦ ceDispStar y i) x (EuclideanSpace.single j (1 : ℝ)) := fun i j ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
        (Matrix.deformationMatrix_mulVec ceDispStar x (EuclideanSpace.single j (1 : ℝ)))
      have hdiff : DifferentiableAt ℝ ceDispStar x := by
        change DifferentiableAt ℝ (fun y ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          fun k ↦ ceDispStar y k) x
        refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
          |>.differentiableAt.comp x (differentiableAt_pi.mpr fun k ↦ ?_)
        fin_cases k
        · exact hdu0.differentiableAt
        · exact hdu1.differentiableAt
      have h2 : fderiv ℝ (fun y ↦ ceDispStar y i) x =
          (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ ceDispStar x) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      have h3 : ((Matrix.deformationMatrix ceDispStar x).toEuclideanLin
          (EuclideanSpace.single j (1 : ℝ))) i = Matrix.deformationMatrix ceDispStar x i j := by
        change ((Matrix.deformationMatrix ceDispStar x).mulVec
          (EuclideanSpace.single j (1 : ℝ))) i = _
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
        · simp [EuclideanSpace.single]
        · intro k _ hkj; simp [EuclideanSpace.single, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [← h3, h1, h2]; rfl
    rcases applyMatrix_planeStrainCompliance_apply 1 0 (ceStressStar_isSymm x) with
      ⟨c00, c11, c01⟩
    have hsymm : (applyMatrix (planeStrainCompliance 1 0) (ceStressStar x)).IsSymm :=
      applyMatrix_isSymm (isHookeTensor_iff.mp (isHookeTensor_planeStrainCompliance 1 0)).1 _
    have hRdef : x 0 ^ 2 + x 1 ^ 2 = ceRSq x := rfl
    ext i j; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [c00, Matrix.infinitesimalStrain_apply, hdef 0 0, ceFderiv_e0 hdu0]
      simp only [ceStressStar, Matrix.of_apply, Matrix.cons_val_zero]
      field_simp [hR]; rw [← hRdef]; ring
    · rw [c01, Matrix.infinitesimalStrain_apply, hdef 0 1, hdef 1 0, ceFderiv_e1 hdu0,
        ceFderiv_e0 hdu1]
      simp only [ceStressStar, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hR]; rw [← hRdef]; ring
    · rw [hsymm.apply 0 1, c01, Matrix.infinitesimalStrain_apply, hdef 1 0, hdef 0 1,
        ceFderiv_e0 hdu1, ceFderiv_e1 hdu0]
      simp only [ceStressStar, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hR]; rw [← hRdef]; ring
    · rw [c11, Matrix.infinitesimalStrain_apply, hdef 1 1, ceFderiv_e1 hdu1]
      simp only [ceStressStar, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hR]; rw [← hRdef]; ring

theorem ceStressStar_inner_net_force_zero :
    ∫ x in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        stressTraction ceStressStar ceAnnulus x ∂surfaceMeasure ceAnnulus = 0 := by
  have hΩ_def : ceAnnulus = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ ball 0 1 := rfl
  have hΩ : IsCompactSmoothDomain ceAnnulus :=
    isCompactSmoothDomain_annulus 0 (by norm_num) (by norm_num)
  have hB1c : IsCompactSmoothDomain (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompactSmoothDomain_closedBall 0 (by norm_num)
  have hB1 : IsSmoothBoundedDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [← interior_closedBall_eq_ball (by norm_num) 0 (by norm_num : (0 : ℝ) < 1)]
    exact hB1c.isSmoothBoundedDomain_interior
  have hB2 : IsSmoothBoundedDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
    rw [← interior_closedBall_eq_ball (by norm_num) 0 (by norm_num : (0 : ℝ) < 2)]
    exact (isCompactSmoothDomain_closedBall 0 (by norm_num)).isSmoothBoundedDomain_interior
  let _ : IsFiniteMeasure (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    ⟨surfaceMeasure_lt_top (by norm_num) hB1⟩
  let _ : IsFiniteMeasure (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) :=
    ⟨surfaceMeasure_lt_top (by norm_num) hB2⟩
  have hsm1 : surfaceMeasure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [← hB1c.surfaceMeasure_interior, interior_closedBall_eq_ball (by norm_num) 0 (by norm_num)]
  have hdisj : Disjoint (sphere (0 : EuclideanSpace ℝ (Fin 2)) 2) (sphere 0 1) :=
    Set.disjoint_left.mpr fun x h2 h1 ↦ by
      have d2 : dist x 0 = 2 := mem_sphere.mp h2
      have d1 : dist x 0 = 1 := mem_sphere.mp h1
      linarith
  have hrest : (surfaceMeasure ceAnnulus).restrict (sphere 0 1) =
      surfaceMeasure (closedBall 0 1) := by
    rw [← hΩ.surfaceMeasure_interior, hΩ_def,
      surfaceMeasure_annulus 0 (by norm_num) (by norm_num)]
    rw [Measure.restrict_add]
    have hm2 : (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)).restrict
        (sphere 0 1) = 0 := by
      refine Measure.restrict_eq_zero.mpr (measure_mono_null (fun x hx ↦ ?_)
        (ae_surfaceMeasure_frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)))
      rw [frontier_ball 0 (by norm_num)]
      exact hdisj.notMem_of_mem_right hx
    have hm1 : (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).restrict
        (sphere 0 1) = surfaceMeasure (closedBall 0 1) := by
      rw [hsm1]
      refine Measure.restrict_eq_self_of_ae_mem ?_
      filter_upwards [ae_surfaceMeasure_frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
        with x hx
      rwa [frontier_ball 0 (by norm_num)] at hx
    rw [hm2, hm1, zero_add]
  change ∫ x, stressTraction ceStressStar ceAnnulus x
      ∂(surfaceMeasure ceAnnulus).restrict (sphere 0 1) = 0
  rw [hrest]
  have hG0_cd : ContDiffOn ℝ 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 1 / 4, x 0 / 4]) univ := by
    refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact ceP1.contDiff.contDiffOn.div_const 4
    · exact ceP0.contDiff.contDiffOn.div_const 4
  have hG1_cd : ContDiffOn ℝ 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0 / 4, -x 1 / 4]) univ := by
    refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact ceP0.contDiff.contDiffOn.div_const 4
    · exact (ceP1.contDiff.contDiffOn.neg).div_const 4
  have hgg0 := gaussGreen_outward (by norm_num : 2 ≤ 2) hB1c isOpen_univ (subset_univ _) hG0_cd
  have hgg1 := gaussGreen_outward (by norm_num : 2 ≤ 2) hB1c isOpen_univ (subset_univ _) hG1_cd
  have hdiv0 : ∀ x : EuclideanSpace ℝ (Fin 2), divVec (fun y ↦ !₂[y 1 / 4, y 0 / 4]) x = 0 :=
    fun x ↦ by
      have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / 4)
          ((0 : ℝ) • ceP0 + (1 / 4 : ℝ) • ceP1) x := by
        convert ceHasFDerivAt_const_mul (1 / 4) (ceHasFDerivAt_coord1 x) using 1
        · ext y; ring
        · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / 4)
          ((1 / 4 : ℝ) • ceP0 + (0 : ℝ) • ceP1) x := by
        convert ceHasFDerivAt_const_mul (1 / 4) (ceHasFDerivAt_coord0 x) using 1
        · ext y; ring
        · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      rw [ceDivVec_hasFDerivAt ha hb]; norm_num
  have hdiv1 : ∀ x : EuclideanSpace ℝ (Fin 2), divVec (fun y ↦ !₂[y 0 / 4, -y 1 / 4]) x = 0 :=
    fun x ↦ by
      have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / 4)
          ((1 / 4 : ℝ) • ceP0 + (0 : ℝ) • ceP1) x := by
        convert ceHasFDerivAt_const_mul (1 / 4) (ceHasFDerivAt_coord0 x) using 1
        · ext y; ring
        · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1 / 4)
          ((0 : ℝ) • ceP0 + (-1 / 4 : ℝ) • ceP1) x := by
        convert ceHasFDerivAt_const_mul (-1 / 4) (ceHasFDerivAt_coord1 x) using 1
        · ext y; ring
        · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      rw [ceDivVec_hasFDerivAt ha hb]; norm_num
  have hint_tr : Integrable (stressTraction ceStressStar ceAnnulus)
      (surfaceMeasure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    have hcont : ContinuousOn (stressTraction ceStressStar ceAnnulus) (sphere 0 1) := by
      have hreg : ContinuousOn ceStressStar (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        ceStressStar_isRegularStressOn.continuousOn.mono fun x hx h0 ↦ by
          have hx' := mem_sphere.mp hx
          simp [mem_singleton_iff.mp h0] at hx'
      have hcn : ContinuousOn (boundaryOutwardUnitNormal ceAnnulus) (sphere 0 1) :=
        (hΩ.continuousOn_boundaryOutwardUnitNormal (by norm_num)).mono
          (by
            rw [hΩ_def, frontier_annulus 0 (by norm_num) (by norm_num)]
            exact subset_union_right)
      have hpi : ContinuousOn (fun x (i : Fin 2) ↦
          ∑ j : Fin 2, ceStressStar x i j * boundaryOutwardUnitNormal ceAnnulus x j)
          (sphere 0 1) := by
        refine continuousOn_pi.mpr fun i ↦ ?_
        have hcomp : ∀ j : Fin 2, ContinuousOn
            (fun x ↦ ceStressStar x i j * boundaryOutwardUnitNormal ceAnnulus x j)
            (sphere 0 1) := fun j ↦ by
          have hij : ContinuousOn (fun x ↦ ceStressStar x i j) (sphere 0 1) :=
            continuousOn_iff_continuous_domRestrict.mpr ((continuous_apply j).comp
              ((continuous_apply i).comp (continuousOn_iff_continuous_domRestrict.mp hreg)))
          have hnj : ContinuousOn (fun x ↦ boundaryOutwardUnitNormal ceAnnulus x j)
              (sphere 0 1) :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hcn
          exact hij.mul hnj
        have hsum : ContinuousOn (fun y ↦
            ceStressStar y i 0 * boundaryOutwardUnitNormal ceAnnulus y 0 +
              ceStressStar y i 1 * boundaryOutwardUnitNormal ceAnnulus y 1)
            (sphere 0 1) := (hcomp 0).add (hcomp 1)
        simpa only [Fin.sum_univ_two] using hsum
      have hvec := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
        |>.continuous.comp_continuousOn hpi
      refine hvec.congr fun x _ ↦ ?_
      rw [stressTraction_def]
      ext i; rfl
    rw [hsm1]
    have hi : IntegrableOn (stressTraction ceStressStar ceAnnulus)
        (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
      rw [frontier_ball 0 (by norm_num)]
      exact hcont.integrableOn_compact
        (isCompact_sphere (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1))
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
      (ae_surfaceMeasure_frontier _)] at hi
  have hτ_eq : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      stressTraction ceStressStar ceAnnulus x 0 =
          ⟪(!₂[x 1 / 4, x 0 / 4] : EuclideanSpace ℝ (Fin 2)),
            boundaryOutwardUnitNormal (closedBall 0 1) x⟫_ℝ ∧
        stressTraction ceStressStar ceAnnulus x 1 =
          ⟪(!₂[x 0 / 4, -x 1 / 4] : EuclideanSpace ℝ (Fin 2)),
            boundaryOutwardUnitNormal (closedBall 0 1) x⟫_ℝ := fun x hx ↦ by
    have hnx : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hx
    have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by rw [← ceRSq, ceRSq_eq_norm_sq, hnx, one_pow]
    have hR : ceRSq x = 1 := hsq
    have hno : boundaryOutwardUnitNormal ceAnnulus x = -x := by
      simpa [ceAnnulus] using boundaryOutwardUnitNormal_annulus_inner (by norm_num : 2 ≤ 2)
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hx
    have hnb : boundaryOutwardUnitNormal (closedBall 0 1) x = x := by
      simpa using boundaryOutwardUnitNormal_closedBall (by norm_num : 2 ≤ 2)
        (by norm_num : (0 : ℝ) < 1) hx
    rw [stressTraction_def, hno, hnb]
    constructor
    · change ((ceStressStar x).mulVec (-x)) 0 =
        ∑ i : Fin 2, x i * (!₂[x 1 / 4, x 0 / 4] : EuclideanSpace ℝ (Fin 2)) i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ceStressStar, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, hR]
      linear_combination (x 0 * x 1 / 2) * hsq
    · change ((ceStressStar x).mulVec (-x)) 1 =
        ∑ i : Fin 2, x i * (!₂[x 0 / 4, -x 1 / 4] : EuclideanSpace ℝ (Fin 2)) i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ceStressStar, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, hR]
      linear_combination ((x 0 ^ 2 + 3 * x 1 ^ 2) / 4) * hsq
  ext i; rw [PiLp.zero_apply]
  have hproj : (∫ x, stressTraction ceStressStar ceAnnulus x
      ∂surfaceMeasure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) i =
      ∫ x, stressTraction ceStressStar ceAnnulus x i
        ∂surfaceMeasure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_tr |>.symm
  rw [hproj]
  have hae : ∀ᵐ x ∂surfaceMeasure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [hsm1]
    have h := ae_surfaceMeasure_frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    rwa [frontier_ball 0 (by norm_num)] at h
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [integral_congr_ae (hae.mono fun x hx ↦ (hτ_eq x hx).1), ← hgg0]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ hdiv0 x
  · rw [integral_congr_ae (hae.mono fun x hx ↦ (hτ_eq x hx).2), ← hgg1]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ hdiv1 x

/-- Polynomial radial helper `g(s) = (4 - s)² (2s + 1) / 27` (`g(1) = 1`, `g'(1) = 0`,
`g(4) = g'(4) = 0`) for constructing the residual stress `ceEta`. -/
def ceG (s : ℝ) : ℝ := (4 - s) ^ 2 * (2 * s + 1) / 27

/-- First derivative `g'(s) = 2 (s - 1) (s - 4) / 9` of `ceG`. -/
def ceG' (s : ℝ) : ℝ := 2 * (s - 1) * (s - 4) / 9

/-- Second derivative `g''(s) = (4 s - 10) / 9` of `ceG`. -/
def ceG'' (s : ℝ) : ℝ := (4 * s - 10) / 9

/-- Airy stress function `ψ(x) = x₁ g(‖x‖²)` generating `ceEta`. -/
def cePsi (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1 * ceG (ceRSq x)

/-- Exact gradient `∇ψ` of `cePsi`. -/
def ceGradPsi (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let R := ceRSq x
  !₂[2 * x 0 * x 1 * ceG' R, ceG R + 2 * x 1 ^ 2 * ceG' R]

/-- Residual stress tensor `η = airyStress cePsi` (`η₀₀ = ψ₁₁`, `η₀₁ = -ψ₀₁`, `η₁₁ = ψ₀₀`). -/
def ceEta (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let R := ceRSq x
  let p00 := 2 * x 1 * ceG' R + 4 * x 0 ^ 2 * x 1 * ceG'' R
  let p01 := 2 * x 0 * ceG' R + 4 * x 0 * x 1 ^ 2 * ceG'' R
  let p11 := 6 * x 1 * ceG' R + 4 * x 1 ^ 3 * ceG'' R
  !![p11, -p01; -p01, p00]

lemma ceEta_isSymm (x : EuclideanSpace ℝ (Fin 2)) : (ceEta x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ceEta]

theorem ceEta_isResidualStress : IsResidualStress ceEta ceAnnulus ({0}ᶜ) := by
  refine isResidualStress_iff.mpr ⟨isRegularStressOn_iff.mpr
    ⟨fun x _ ↦ ceEta_isSymm x, fun i j ↦ ?_⟩, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · have hR : ContDiffOn ℝ 1 ceRSq ({0}ᶜ) := ceContDiffOn_rSq.of_le (by simp)
    have h0 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ({0}ᶜ) :=
      ceP0.contDiff.contDiffOn
    have h1 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ({0}ᶜ) :=
      ceP1.contDiff.contDiffOn
    have hg1 : ContDiffOn ℝ 1 (fun y ↦ ceG' (ceRSq y)) ({0}ᶜ) :=
      (((contDiffOn_const (c := (2 : ℝ))).mul
        ((hR.sub (contDiffOn_const (c := (1 : ℝ)))).mul
          (hR.sub (contDiffOn_const (c := (4 : ℝ)))))).div_const 9).congr
        fun y _ ↦ by simp only [ceG']; ring
    have hg2 : ContDiffOn ℝ 1 (fun y ↦ ceG'' (ceRSq y)) ({0}ᶜ) :=
      (((contDiffOn_const (c := (4 : ℝ))).mul hR).sub
        (contDiffOn_const (c := (10 : ℝ)))).div_const 9 |>.congr
        fun y _ ↦ by simp only [ceG'']
    fin_cases i <;> fin_cases j
    · exact (((contDiffOn_const (c := (6 : ℝ))).mul h1).mul hg1).add
        (((contDiffOn_const (c := (4 : ℝ))).mul (h1.pow 3)).mul hg2)
    · exact ((((contDiffOn_const (c := (2 : ℝ))).mul h0).mul hg1).add
        ((((contDiffOn_const (c := (4 : ℝ))).mul h0).mul (h1.pow 2)).mul hg2)).neg
    · exact ((((contDiffOn_const (c := (2 : ℝ))).mul h0).mul hg1).add
        ((((contDiffOn_const (c := (4 : ℝ))).mul h0).mul (h1.pow 2)).mul hg2)).neg
    · exact (((contDiffOn_const (c := (2 : ℝ))).mul h1).mul hg1).add
        ((((contDiffOn_const (c := (4 : ℝ))).mul (h0.pow 2)).mul h1).mul hg2)
  · have hfr := frontier_annulus (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)
    change x ∈ frontier (closedBall 0 2 \ ball 0 1) at hx
    rw [hfr] at hx
    have hkill : ∀ r : ℝ, ceG' (r ^ 2) = 0 → ‖x‖ = r → (ceEta x).toEuclideanLin x = 0 :=
      fun r hg0 hnx ↦ by
        have hR : ceRSq x = r ^ 2 := by rw [ceRSq_eq_norm_sq, hnx]
        ext i; change ((ceEta x).mulVec x) i = 0
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ceEta, hR, hg0,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
    rcases hx with hx2 | hx1
    · have hnx : ‖x‖ = 2 := by simpa [mem_sphere, dist_zero_right] using hx2
      have hg0 : ceG' (2 ^ 2) = 0 := by norm_num [ceG']
      have hbd : boundaryOutwardUnitNormal ceAnnulus x = (2 : ℝ)⁻¹ • x := by
        simpa [ceAnnulus] using boundaryOutwardUnitNormal_annulus_outer (by norm_num : 2 ≤ 2)
          (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hx2
      rw [stressTraction_def, hbd, map_smul, hkill 2 hg0 hnx, smul_zero]
    · have hnx : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hx1
      have hg0 : ceG' (1 ^ 2) = 0 := by norm_num [ceG']
      have hbd : boundaryOutwardUnitNormal ceAnnulus x = -x := by
        simpa [ceAnnulus] using boundaryOutwardUnitNormal_annulus_inner (by norm_num : 2 ≤ 2)
          (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hx1
      rw [stressTraction_def, hbd, map_neg, hkill 1 hg0 hnx, neg_zero]
  · have h0 := ceHasFDerivAt_coord0 x
    have h1 := ceHasFDerivAt_coord1 x
    have hr := ceHasFDerivAt_rSq x
    have hg1 : HasFDerivAt (fun y ↦ ceG' (ceRSq y))
        ((2 * x 0 * ceG'' (ceRSq x)) • ceP0 + (2 * x 1 * ceG'' (ceRSq x)) • ceP1) x := by
      have hd : HasDerivAt ceG' (ceG'' (ceRSq x)) (ceRSq x) := by
        have h := (((hasDerivAt_id (ceRSq x)).sub_const 1).mul_const 2).mul
          ((hasDerivAt_id (ceRSq x)).sub_const 4) |>.div_const 9
        convert h using 1
        · ext s; simp only [ceG', id_eq, Pi.mul_apply]; ring
        · simp [ceG'']; ring
      convert ceHasFDerivAt_comp hd hr using 1
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hg2 : HasFDerivAt (fun y ↦ ceG'' (ceRSq y))
        ((8 / 9 * x 0) • ceP0 + (8 / 9 * x 1) • ceP1) x := by
      have hd : HasDerivAt ceG'' (4 / 9) (ceRSq x) := by
        have h := (((hasDerivAt_id (ceRSq x)).const_mul 4).sub_const 10).div_const 9
        convert h using 1
        · ext s; simp [ceG'']
        · norm_num
      convert ceHasFDerivAt_comp hd hr using 1
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hp00 := ceHasFDerivAt_add
      (ceHasFDerivAt_mul (ceHasFDerivAt_const_mul 6 h1) hg1)
      (ceHasFDerivAt_mul (ceHasFDerivAt_const_mul 4
        (ceHasFDerivAt_mul h1 (ceHasFDerivAt_mul h1 h1))) hg2)
    have hp01 := ceHasFDerivAt_neg (ceHasFDerivAt_add
      (ceHasFDerivAt_mul (ceHasFDerivAt_const_mul 2 h0) hg1)
      (ceHasFDerivAt_mul (ceHasFDerivAt_const_mul 4
        (ceHasFDerivAt_mul h0 (ceHasFDerivAt_mul h1 h1))) hg2))
    have hp11 := ceHasFDerivAt_add
      (ceHasFDerivAt_mul (ceHasFDerivAt_const_mul 2 h1) hg1)
      (ceHasFDerivAt_mul (ceHasFDerivAt_const_mul 4
        (ceHasFDerivAt_mul (ceHasFDerivAt_mul h0 h0) h1)) hg2)
    have heq00 : (fun y ↦ ceEta y 0 0) =
        fun y ↦ 6 * y 1 * ceG' (ceRSq y) + 4 * (y 1 * (y 1 * y 1)) * ceG'' (ceRSq y) := by
      ext y; simp only [ceEta, Matrix.of_apply, Matrix.cons_val_zero]; ring
    have heq01 : (fun y ↦ ceEta y 0 1) =
        fun y ↦ -(2 * y 0 * ceG' (ceRSq y) + 4 * (y 0 * (y 1 * y 1)) * ceG'' (ceRSq y)) := by
      ext y; simp only [ceEta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have heq10 : (fun y ↦ ceEta y 1 0) = fun y ↦ ceEta y 0 1 := by
      ext y; simp only [ceEta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have heq11 : (fun y ↦ ceEta y 1 1) =
        fun y ↦ 2 * y 1 * ceG' (ceRSq y) + 4 * (y 0 * y 0 * y 1) * ceG'' (ceRSq y) := by
      ext y; simp only [ceEta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [← heq00] at hp00; rw [← heq01] at hp01; rw [← heq11] at hp11
    have hp10 : HasFDerivAt (fun y ↦ ceEta y 1 0) _ x := heq10 ▸ hp01
    ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [tensorDiv_apply, Fin.sum_univ_two, PiLp.zero_apply]
      rw [ceFderiv_e0 hp00, ceFderiv_e1 hp01]; ring
    · simp only [tensorDiv_apply, Fin.sum_univ_two, PiLp.zero_apply]
      rw [ceFderiv_e0 hp10, ceFderiv_e1 hp11]; ring

theorem ceEta_cross_integral_pos :
    ∫ x in ceAnnulus, (planarTrace (ceStressStar x) - ceV x / (1 - 0)) *
        planarTrace (ceEta x) =
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    0 < ∫ x in ceAnnulus, (planarTrace (ceStressStar x) - ceV x / (1 - 0)) *
        planarTrace (ceEta x) := by
  have hΩ_def : ceAnnulus = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ ball 0 1 := rfl
  have hΩ : IsCompactSmoothDomain ceAnnulus :=
    isCompactSmoothDomain_annulus 0 (by norm_num) (by norm_num)
  have hB1c : IsCompactSmoothDomain (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompactSmoothDomain_closedBall 0 (by norm_num)
  let hfun : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 1 / (2 * ceRSq x)
  let gradH : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ !₂[x 0 * x 1 / ceRSq x ^ 2, (x 1 ^ 2 - x 0 ^ 2) / (2 * ceRSq x ^ 2)]
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ hfun x • ceGradPsi x - cePsi x • gradH x
  have htr_diff : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      planarTrace (ceStressStar x) - ceV x / (1 - 0) = hfun x := fun x hx ↦ by
    have hR : ceRSq x ≠ 0 := (ceRSq_pos hx).ne'
    have hRdef : x 0 ^ 2 + x 1 ^ 2 = ceRSq x := rfl
    rw [planarTrace_apply]
    simp only [ceStressStar, ceV, hfun, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, div_one]
    field_simp [hR]; rw [← hRdef]; ring
  have hF_cd : ContDiffOn ℝ 1 F ({0}ᶜ) := by
    have hR : ContDiffOn ℝ 1 ceRSq ({0}ᶜ) := ceContDiffOn_rSq.of_le (by simp)
    have hR_ne : ∀ y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))), ceRSq y ≠ 0 := fun y hy ↦
      (ceRSq_pos hy).ne'
    have h0 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ({0}ᶜ) :=
      ceP0.contDiff.contDiffOn
    have h1 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ({0}ᶜ) :=
      ceP1.contDiff.contDiffOn
    have hh_cd : ContDiffOn ℝ 1 hfun ({0}ᶜ) :=
      (h1.neg).div ((contDiffOn_const (c := (2 : ℝ))).mul hR)
        fun y hy ↦ mul_ne_zero (by norm_num) (hR_ne y hy)
    have hg_cd : ContDiffOn ℝ 1 (fun y ↦ ceG (ceRSq y)) ({0}ᶜ) :=
      ((((contDiffOn_const (c := (4 : ℝ))).sub hR).pow 2).mul
        (((contDiffOn_const (c := (2 : ℝ))).mul hR).add
          (contDiffOn_const (c := (1 : ℝ))))).div_const 27 |>.congr
        fun y _ ↦ by simp only [ceG]
    have hg'_cd : ContDiffOn ℝ 1 (fun y ↦ ceG' (ceRSq y)) ({0}ᶜ) :=
      (((contDiffOn_const (c := (2 : ℝ))).mul
        ((hR.sub (contDiffOn_const (c := (1 : ℝ)))).mul
          (hR.sub (contDiffOn_const (c := (4 : ℝ)))))).div_const 9).congr
        fun y _ ↦ by simp only [ceG']; ring
    have hpsi_cd : ContDiffOn ℝ 1 cePsi ({0}ᶜ) := h1.mul hg_cd
    have hgp_cd : ContDiffOn ℝ 1 ceGradPsi ({0}ᶜ) := by
      refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff
        |>.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact (((contDiffOn_const (c := (2 : ℝ))).mul h0).mul h1).mul hg'_cd
      · exact hg_cd.add (((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 2)).mul hg'_cd)
    have hgh_cd : ContDiffOn ℝ 1 gradH ({0}ᶜ) := by
      refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff
        |>.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact (h0.mul h1).div (hR.pow 2) fun y hy ↦ pow_ne_zero 2 (hR_ne y hy)
      · exact ((h1.pow 2).sub (h0.pow 2)).div
          ((contDiffOn_const (c := (2 : ℝ))).mul (hR.pow 2))
          fun y hy ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hR_ne y hy))
    exact (hh_cd.smul hgp_cd).sub (hpsi_cd.smul hgh_cd)
  have hdiv_F : ∀ x ∈ ceAnnulus,
      divVec F x = (planarTrace (ceStressStar x) - ceV x / (1 - 0)) * planarTrace (ceEta x) := by
    intro x hx
    have hx0 : x ≠ 0 := ceAnnulus_subset_compl_zero hx
    have hR : ceRSq x ≠ 0 := (ceRSq_pos hx0).ne'
    have hRdef : x 0 ^ 2 + x 1 ^ 2 = ceRSq x := rfl
    have h0 := ceHasFDerivAt_coord0 x
    have h1 := ceHasFDerivAt_coord1 x
    have hr := ceHasFDerivAt_rSq x
    have hh : HasFDerivAt hfun
        ((x 0 * x 1 / ceRSq x ^ 2) • ceP0 +
          ((x 1 ^ 2 - x 0 ^ 2) / (2 * ceRSq x ^ 2)) • ceP1) x := by
      have hd := ceHasFDerivAt_div_lin (mul_ne_zero (by norm_num) hR)
        (ceHasFDerivAt_neg h1) (ceHasFDerivAt_const_mul 2 hr)
      convert hd using 1
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]
      have hp1 : ceP1 v = v 1 := rfl
      rw [hp1]; field_simp [hR]; rw [← hRdef]; ring
    have hg0 : HasFDerivAt (fun y ↦ ceG (ceRSq y))
        ((2 * x 0 * ceG' (ceRSq x)) • ceP0 + (2 * x 1 * ceG' (ceRSq x)) • ceP1) x := by
      have hd : HasDerivAt ceG (ceG' (ceRSq x)) (ceRSq x) := by
        have ha := ((hasDerivAt_const (ceRSq x) 4).sub (hasDerivAt_id (ceRSq x))).pow 2
        have hb := ((hasDerivAt_id (ceRSq x)).const_mul 2).add_const 1
        convert (ha.mul hb).div_const 27 using 1
        · ext s; simp [ceG]
        · simp [ceG']; ring
      convert ceHasFDerivAt_comp hd hr using 1
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hg1 : HasFDerivAt (fun y ↦ ceG' (ceRSq y))
        ((2 * x 0 * ceG'' (ceRSq x)) • ceP0 + (2 * x 1 * ceG'' (ceRSq x)) • ceP1) x := by
      have hd : HasDerivAt ceG' (ceG'' (ceRSq x)) (ceRSq x) := by
        have h := (((hasDerivAt_id (ceRSq x)).sub_const 1).mul_const 2).mul
          ((hasDerivAt_id (ceRSq x)).sub_const 4) |>.div_const 9
        convert h using 1
        · ext s; simp only [ceG', id_eq, Pi.mul_apply]; ring
        · simp [ceG'']; ring
      convert ceHasFDerivAt_comp hd hr using 1
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hpsi : HasFDerivAt cePsi ((ceGradPsi x 0) • ceP0 + (ceGradPsi x 1) • ceP1) x := by
      convert ceHasFDerivAt_mul h1 hg0 using 1
      · ext y; rfl
      · ext v; simp only [ceGradPsi, add_apply, smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
    have hgp0 : HasFDerivAt (fun y ↦ ceGradPsi y 0)
        ((2 * x 1 * ceG' (ceRSq x) + 4 * x 0 ^ 2 * x 1 * ceG'' (ceRSq x)) • ceP0 +
          (2 * x 0 * ceG' (ceRSq x) + 4 * x 0 * x 1 ^ 2 * ceG'' (ceRSq x)) • ceP1) x := by
      convert ceHasFDerivAt_mul (ceHasFDerivAt_const_mul 2 (ceHasFDerivAt_mul h0 h1)) hg1 using 1
      · ext y; simp only [ceGradPsi, Matrix.cons_val_zero]; ring
      · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hgp1 : HasFDerivAt (fun y ↦ ceGradPsi y 1)
        ((2 * x 0 * ceG' (ceRSq x) + 4 * x 0 * x 1 ^ 2 * ceG'' (ceRSq x)) • ceP0 +
          (6 * x 1 * ceG' (ceRSq x) + 4 * x 1 ^ 3 * ceG'' (ceRSq x)) • ceP1) x := by
      convert ceHasFDerivAt_add hg0 (ceHasFDerivAt_mul
        (ceHasFDerivAt_const_mul 2 (ceHasFDerivAt_mul h1 h1)) hg1) using 1
      · ext y; simp only [ceGradPsi, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hd_R2 := ceHasFDerivAt_mul hr hr
    have hgh0 : HasFDerivAt (fun y ↦ gradH y 0)
        ((((x 1 * ceRSq x ^ 2 - x 0 * x 1 * (4 * x 0 * ceRSq x)) / ceRSq x ^ 4)) • ceP0 +
          (((x 0 * ceRSq x ^ 2 - x 0 * x 1 * (4 * x 1 * ceRSq x)) / ceRSq x ^ 4)) • ceP1) x := by
      convert ceHasFDerivAt_div_lin (mul_ne_zero hR hR) (ceHasFDerivAt_mul h0 h1) hd_R2 using 1
      · ext y; simp only [gradH, Matrix.cons_val_zero]; ring
      · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [hR]; ring
    have hgh1 : HasFDerivAt (fun y ↦ gradH y 1)
        (((((-2 * x 0) * (2 * ceRSq x ^ 2) - (x 1 ^ 2 - x 0 ^ 2) * (8 * x 0 * ceRSq x)) /
            (2 * ceRSq x ^ 2) ^ 2)) • ceP0 +
          ((((2 * x 1) * (2 * ceRSq x ^ 2) - (x 1 ^ 2 - x 0 ^ 2) * (8 * x 1 * ceRSq x)) /
            (2 * ceRSq x ^ 2) ^ 2)) • ceP1) x := by
      have hd2R2 : HasFDerivAt (fun y ↦ 2 * ceRSq y ^ 2)
          ((8 * x 0 * ceRSq x) • ceP0 + (8 * x 1 * ceRSq x) • ceP1) x := by
        convert ceHasFDerivAt_const_mul 2 hd_R2 using 1
        · ext y; ring
        · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      convert ceHasFDerivAt_div_lin (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR))
        (ceHasFDerivAt_sub (ceHasFDerivAt_mul h1 h1) (ceHasFDerivAt_mul h0 h0)) hd2R2 using 1
      · ext y; simp only [gradH, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [hR]; ring
    have hF0 := ceHasFDerivAt_sub (ceHasFDerivAt_mul hh hgp0) (ceHasFDerivAt_mul hpsi hgh0)
    have hF1 := ceHasFDerivAt_sub (ceHasFDerivAt_mul hh hgp1) (ceHasFDerivAt_mul hpsi hgh1)
    have heqF0 : (fun y ↦ F y 0) = fun y ↦ hfun y * ceGradPsi y 0 - cePsi y * gradH y 0 := rfl
    have heqF1 : (fun y ↦ F y 1) = fun y ↦ hfun y * ceGradPsi y 1 - cePsi y * gradH y 1 := rfl
    rw [← heqF0] at hF0; rw [← heqF1] at hF1
    rw [ceDivVec_hasFDerivAt hF0 hF1, htr_diff x hx0, planarTrace_apply]
    simp only [ceEta, ceGradPsi, gradH, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hR]; rw [← hRdef]; ring
  have hgg := gaussGreen_outward (by norm_num : 2 ≤ 2) hΩ isOpen_compl_singleton
    ceAnnulus_subset_compl_zero hF_cd
  rw [setIntegral_congr_fun hΩ.isClosed.measurableSet hdiv_F] at hgg
  have hgg_bdry : ∫ x, ⟪F x, boundaryOutwardUnitNormal ceAnnulus x⟫_ℝ ∂surfaceMeasure ceAnnulus =
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have hB1 : IsSmoothBoundedDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [← interior_closedBall_eq_ball (by norm_num) 0 (by norm_num : (0 : ℝ) < 1)]
      exact hB1c.isSmoothBoundedDomain_interior
    have hB2 : IsSmoothBoundedDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
      rw [← interior_closedBall_eq_ball (by norm_num) 0 (by norm_num : (0 : ℝ) < 2)]
      exact (isCompactSmoothDomain_closedBall 0 (by norm_num)).isSmoothBoundedDomain_interior
    let _ : IsFiniteMeasure (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      ⟨surfaceMeasure_lt_top (by norm_num) hB1⟩
    let _ : IsFiniteMeasure (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) :=
      ⟨surfaceMeasure_lt_top (by norm_num) hB2⟩
    have hF_cont : ContinuousOn F (sphere 0 2 ∪ sphere 0 1) :=
      hF_cd.continuousOn.mono fun x hx h0 ↦ by
        rcases hx with h2 | h1
        · have := mem_sphere.mp h2; simp [mem_singleton_iff.mp h0] at this
        · have := mem_sphere.mp h1; simp [mem_singleton_iff.mp h0] at this
    have hΩ_cont : ContinuousOn (fun x ↦ ⟪F x, boundaryOutwardUnitNormal ceAnnulus x⟫_ℝ)
        (sphere 0 2 ∪ sphere 0 1) := by
      refine hF_cont.inner ((hΩ.continuousOn_boundaryOutwardUnitNormal (by norm_num)).mono ?_)
      rw [hΩ_def, frontier_annulus 0 (by norm_num) (by norm_num)]
    have hadd : ∫ x, ⟪F x, boundaryOutwardUnitNormal ceAnnulus x⟫_ℝ ∂surfaceMeasure ceAnnulus =
        ∫ x, ⟪F x, boundaryOutwardUnitNormal ceAnnulus x⟫_ℝ
            ∂surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) +
          ∫ x, ⟪F x, boundaryOutwardUnitNormal ceAnnulus x⟫_ℝ
            ∂surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      have hi1 : IntegrableOn (fun x ↦ ⟪F x, boundaryOutwardUnitNormal ceAnnulus x⟫_ℝ)
          (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
          (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
        rw [frontier_ball 0 (by norm_num)]
        exact (hΩ_cont.mono subset_union_right).integrableOn_compact
          (isCompact_sphere (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1))
      have hi2 : IntegrableOn (fun x ↦ ⟪F x, boundaryOutwardUnitNormal ceAnnulus x⟫_ℝ)
          (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 2))
          (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
        rw [frontier_ball 0 (by norm_num)]
        exact (hΩ_cont.mono subset_union_left).integrableOn_compact
          (isCompact_sphere (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2))
      rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_surfaceMeasure_frontier _)]
        at hi1 hi2
      rw [← hΩ.surfaceMeasure_interior, hΩ_def,
        surfaceMeasure_annulus 0 (by norm_num) (by norm_num)]
      exact integral_add_measure hi2 hi1
    have hzero2 : ∫ x, ⟪F x, boundaryOutwardUnitNormal ceAnnulus x⟫_ℝ
        ∂surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_surfaceMeasure_frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)]
        with x hx
      rw [frontier_ball 0 (by norm_num)] at hx
      have hnx : ‖x‖ = 2 := by simpa [mem_sphere, dist_zero_right] using hx
      have hR : ceRSq x = 4 := by rw [ceRSq_eq_norm_sq, hnx]; norm_num
      have hp0 : cePsi x = 0 := by simp [cePsi, ceG, hR]
      have hgp0 : ceGradPsi x = 0 := by
        ext i; fin_cases i <;> simp [ceGradPsi, ceG, ceG', hR]
      simp [F, hp0, hgp0]
    have hG_cd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[0, x 1]) univ := by
      refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff
        |>.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact contDiffOn_const
      · exact ceP1.contDiff.contDiffOn
    have hgg1 := gaussGreen_outward (by norm_num : 2 ≤ 2) hB1c isOpen_univ (subset_univ _) hG_cd
    have hdivG : ∀ x : EuclideanSpace ℝ (Fin 2), divVec (fun y ↦ !₂[0, y 1]) x = 1 := fun x ↦ by
      have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (!₂[0, y 1] : EuclideanSpace ℝ (Fin 2)) 0) ((0 : ℝ) • ceP0 + (0 : ℝ) • ceP1) x := by
        simpa using ceHasFDerivAt_const 0 x
      have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (!₂[0, y 1] : EuclideanSpace ℝ (Fin 2)) 1) ((0 : ℝ) • ceP0 + (1 : ℝ) • ceP1) x := by
        simpa using ceHasFDerivAt_coord1 x
      rw [ceDivVec_hasFDerivAt ha hb]; ring
    have hae1 : ∀ᵐ x ∂surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      have h := ae_surfaceMeasure_frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      rwa [frontier_ball 0 (by norm_num)] at h
    have heq1 : ∫ x, ⟪F x, boundaryOutwardUnitNormal ceAnnulus x⟫_ℝ
          ∂surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        ∫ x, ⟪(!₂[0, x 1] : EuclideanSpace ℝ (Fin 2)),
            boundaryOutwardUnitNormal (closedBall 0 1) x⟫_ℝ
          ∂surfaceMeasure (closedBall 0 1) := by
      rw [← hB1c.surfaceMeasure_interior,
        interior_closedBall_eq_ball (by norm_num) 0 (by norm_num)]
      refine integral_congr_ae (hae1.mono fun x hx ↦ ?_)
      have hnx : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hx
      have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by rw [← ceRSq, ceRSq_eq_norm_sq, hnx, one_pow]
      have hR : ceRSq x = 1 := hsq
      have hno : boundaryOutwardUnitNormal ceAnnulus x = -x := by
        simpa [ceAnnulus] using boundaryOutwardUnitNormal_annulus_inner (by norm_num : 2 ≤ 2)
          (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hx
      have hnb : boundaryOutwardUnitNormal (closedBall 0 1) x = x := by
        simpa using boundaryOutwardUnitNormal_closedBall (by norm_num : 2 ≤ 2)
          (by norm_num : (0 : ℝ) < 1) hx
      dsimp only; rw [hno, hnb]
      simp only [F, hfun, cePsi, ceGradPsi, gradH, ceG, ceG', hR]
      simp only [PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination (x 1 ^ 2 / 2) * hsq
    rw [hadd, hzero2, zero_add, heq1, ← hgg1,
      setIntegral_congr_fun hB1c.isClosed.measurableSet fun x _ ↦ hdivG x, setIntegral_const,
      smul_eq_mul, mul_one]
  refine ⟨hgg.trans hgg_bdry, ?_⟩
  rw [hgg, hgg_bdry, measureReal_def]
  refine ENNReal.toReal_pos ?_ (isBounded_closedBall.measure_lt_top.ne)
  exact ne_of_gt ((MeasureTheory.Measure.measure_pos_of_nonempty_interior volume
    (by rw [isOpen_ball.interior_eq]; exact ⟨0, mem_ball_self (by norm_num)⟩)).trans_le
    (measure_mono ball_subset_closedBall))

theorem ceEta_traceEnergy_pos : 0 < traceEnergy ceAnnulus ceEta := by
  have hΩ : IsCompactSmoothDomain ceAnnulus :=
    isCompactSmoothDomain_annulus 0 (by norm_num) (by norm_num)
  have hcont_eta : ContinuousOn (fun x ↦ planarTrace (ceEta x) ^ 2) ceAnnulus := by
    have hr := (isResidualStress_iff.mp ceEta_isResidualStress).1.continuousOn.mono
      ceAnnulus_subset_compl_zero
    have h00 : ContinuousOn (fun x ↦ ceEta x 0 0) ceAnnulus :=
      continuousOn_iff_continuous_domRestrict.mpr ((continuous_apply 0).comp
        ((continuous_apply 0).comp (continuousOn_iff_continuous_domRestrict.mp hr)))
    have h11 : ContinuousOn (fun x ↦ ceEta x 1 1) ceAnnulus :=
      continuousOn_iff_continuous_domRestrict.mpr ((continuous_apply 1).comp
        ((continuous_apply 1).comp (continuousOn_iff_continuous_domRestrict.mp hr)))
    exact ((h00.add h11).pow 2).congr fun x _ ↦ by dsimp; rw [planarTrace_apply]
  have hint : IntegrableOn (fun x ↦ planarTrace (ceEta x) ^ 2) ceAnnulus :=
    hcont_eta.integrableOn_compact hΩ.isCompact
  have hnn : 0 ≤ traceEnergy ceAnnulus ceEta := by
    rw [traceEnergy_def]
    exact setIntegral_nonneg hΩ.isClosed.measurableSet fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn fun heq ↦ ?_
  symm at heq
  rw [traceEnergy_def, integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x ↦ sq_nonneg (planarTrace (ceEta x))) hint] at heq
  have hae0 : (fun x ↦ (planarTrace (ceStressStar x) - ceV x / (1 - 0)) *
      planarTrace (ceEta x)) =ᵐ[volume.restrict ceAnnulus] 0 := by
    filter_upwards [heq] with x hx
    have hη0 : planarTrace (ceEta x) = 0 := sq_eq_zero_iff.mp hx
    simp [hη0]
  have hI := ceEta_cross_integral_pos.2
  rw [integral_eq_zero_of_ae hae0] at hI
  exact lt_irrefl 0 hI

/-- **Refutation of `ManuscriptArXiv.tex:1355`**: on the annulus `ceAnnulus` (`Y = 1, ν = 0`,
`b = -∇V = (0, -1)`), `ceStressStar` is compatible equilibrium stress with zero net force on the
inner hole `sphere 0 1`, yet a residual perturbation `ceStressStar + c • ceEta ∈ \mathcal{Q}_b`
strictly lowers `bodyForceTraceEnergy`. -/
theorem ceBodyForce_multiplyConnected_counterexample :
    ∃ c : ℝ,
      IsBodyForceStress (fun x ↦ ceStressStar x + c • ceEta x) ceAnnulus ({0}ᶜ) ceB
        (stressTraction ceStressStar ceAnnulus) ∧
      bodyForceTraceEnergy 0 ceV ceAnnulus (fun x ↦ ceStressStar x + c • ceEta x) <
        bodyForceTraceEnergy 0 ceV ceAnnulus ceStressStar := by
  have hΩ : IsCompactSmoothDomain ceAnnulus :=
    isCompactSmoothDomain_annulus 0 (by norm_num) (by norm_num)
  let I := ∫ x in ceAnnulus, (planarTrace (ceStressStar x) - ceV x / (1 - 0)) *
    planarTrace (ceEta x)
  let Tη := traceEnergy ceAnnulus ceEta
  have hI : 0 < I := ceEta_cross_integral_pos.2
  have hTη : 0 < Tη := ceEta_traceEnergy_pos
  let c := -I / Tη
  refine ⟨c, isBodyForceStress_add_smul isOpen_compl_singleton ceAnnulus_subset_compl_zero c
    ceStressStar_isBodyForceStress ceEta_isResidualStress, ?_⟩
  have hf_cont : ContinuousOn (fun x ↦ planarTrace (ceStressStar x) - ceV x / (1 - 0))
      ceAnnulus := by
    have hr := ceStressStar_isRegularStressOn.continuousOn.mono ceAnnulus_subset_compl_zero
    have h00 : ContinuousOn (fun x ↦ ceStressStar x 0 0) ceAnnulus :=
      continuousOn_iff_continuous_domRestrict.mpr ((continuous_apply 0).comp
        ((continuous_apply 0).comp (continuousOn_iff_continuous_domRestrict.mp hr)))
    have h11 : ContinuousOn (fun x ↦ ceStressStar x 1 1) ceAnnulus :=
      continuousOn_iff_continuous_domRestrict.mpr ((continuous_apply 1).comp
        ((continuous_apply 1).comp (continuousOn_iff_continuous_domRestrict.mp hr)))
    have hV : ContinuousOn (fun x ↦ ceV x / (1 - 0)) ceAnnulus :=
      (ceP1.continuous.div_const (1 - 0)).continuousOn
    exact ((h00.add h11).sub hV).congr fun x _ ↦ by dsimp; rw [planarTrace_apply]
  have hg_cont : ContinuousOn (fun x ↦ planarTrace (ceEta x)) ceAnnulus := by
    have hr := (isResidualStress_iff.mp ceEta_isResidualStress).1.continuousOn.mono
      ceAnnulus_subset_compl_zero
    have h00 : ContinuousOn (fun x ↦ ceEta x 0 0) ceAnnulus :=
      continuousOn_iff_continuous_domRestrict.mpr ((continuous_apply 0).comp
        ((continuous_apply 0).comp (continuousOn_iff_continuous_domRestrict.mp hr)))
    have h11 : ContinuousOn (fun x ↦ ceEta x 1 1) ceAnnulus :=
      continuousOn_iff_continuous_domRestrict.mpr ((continuous_apply 1).comp
        ((continuous_apply 1).comp (continuousOn_iff_continuous_domRestrict.mp hr)))
    exact (h00.add h11).congr fun x _ ↦ by dsimp; rw [planarTrace_apply]
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (planarTrace (ceStressStar x) - ceV x / (1 - 0)) ^ 2
  let f2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ 2 * c * ((planarTrace (ceStressStar x) - ceV x / (1 - 0)) * planarTrace (ceEta x))
  let f3 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ c ^ 2 * planarTrace (ceEta x) ^ 2
  have h1 : IntegrableOn f1 ceAnnulus := (hf_cont.pow 2).integrableOn_compact hΩ.isCompact
  have h2 : IntegrableOn f2 ceAnnulus :=
    (continuousOn_const.mul (hf_cont.mul hg_cont)).integrableOn_compact hΩ.isCompact
  have h3 : IntegrableOn f3 ceAnnulus :=
    (continuousOn_const.mul (hg_cont.pow 2)).integrableOn_compact hΩ.isCompact
  have h12 : IntegrableOn (fun x ↦ f1 x + f2 x) ceAnnulus := h1.add h2
  have hexp : bodyForceTraceEnergy 0 ceV ceAnnulus (fun x ↦ ceStressStar x + c • ceEta x) =
      bodyForceTraceEnergy 0 ceV ceAnnulus ceStressStar + 2 * c * I + c ^ 2 * Tη := by
    rw [bodyForceTraceEnergy_def, bodyForceTraceEnergy_def]
    have hcongr : ∫ x in ceAnnulus,
          (planarTrace (ceStressStar x + c • ceEta x) - ceV x / (1 - 0)) ^ 2 =
        ∫ x in ceAnnulus, (f1 x + f2 x) + f3 x := by
      refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ ?_
      dsimp only [f1, f2, f3]
      rw [planarTrace_add, planarTrace_smul]; ring
    rw [hcongr, integral_add h12 h3, integral_add h1 h2]
    dsimp only [f1, f2, f3]
    rw [integral_const_mul, integral_const_mul, ← traceEnergy_def]
  rw [hexp, add_assoc]
  have hid : 2 * c * I + c ^ 2 * Tη = -(I ^ 2 / Tη) := by
    dsimp only [c]; field_simp [hTη.ne']; ring
  rw [hid]
  have hneg : 0 < I ^ 2 / Tη := div_pos (sq_pos_of_pos hI) hTη
  linarith

end BodyForceCounterexample

/-! ### 2. Sign Error in `F₂` (`ManuscriptArXiv.tex:370`) -/

section F2SignErratum

/-- Exact algebraic identity for the `F₂a` integrand under `n₁ = -t₂`, `n₂ = t₁` (`L312-314`):
`-σ₁₁ t₂ + σ₁₂ t₁ = τ_{r1}` gives **plus** `τ_{r1}`, opposite to the minus sign in `L370`. -/
theorem ceF2a_integrand_identity (ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    ((1 - ν) * σ 1 1 - ν * σ 0 0) * t 1 + σ 0 1 * t 0 =
      (1 - ν) * planarTrace σ * t 1 + (-σ 0 0 * t 1 + σ 0 1 * t 0) := by
  rw [planarTrace_apply]; ring

theorem ceF2_sign_counterexample :
    let Y : ℝ := 1
    let ν : ℝ := 33 / 100
    let ra : ℝ := 1 / 10
    let intTauR1 := ∫ θ in (0 : ℝ)..(2 * Real.pi), ra * (-(Real.cos θ ^ 2))
    intTauR1 = -Real.pi / 10 ∧
      ((1 + ν) / Y) * intTauR1 ≠ -(((1 + ν) / Y) * intTauR1) := by
  intro Y ν ra intTauR1
  have hint : intTauR1 = -Real.pi / 10 := by
    have h : intTauR1 = -ra * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 := by
      dsimp only [intTauR1]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [h, integral_cos_sq]
    simp [ra, Real.sin_two_pi]; ring
  refine ⟨hint, ?_⟩
  rw [hint]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  intro heq
  linarith

end F2SignErratum

/-! ### 3. Example 2 Smooth Loading Net Force (`ManuscriptArXiv.tex:699`) -/

section Ex2NetForceErratum

/-- Smooth polynomial pressure profile on `[1/4, 3/4]` from Example 2. -/
def ceEx2SmoothP (x : ℝ) : ℝ := 256 * (x - 1 / 4) ^ 2 * (x - 3 / 4) ^ 2

theorem ceEx2SmoothP_integral_ne_half :
    ∫ x in (1 / 4 : ℝ)..(3 / 4 : ℝ), ceEx2SmoothP x = 4 / 15 ∧ (4 / 15 : ℝ) ≠ 1 / 2 := by
  let F : ℝ → ℝ := fun x ↦
    256 * ((x - 1 / 4) ^ 5 / 5 - (x - 1 / 4) ^ 4 / 4 + (x - 1 / 4) ^ 3 / 12)
  have hF : ∀ x ∈ uIcc (1 / 4 : ℝ) (3 / 4), HasDerivAt F (ceEx2SmoothP x) x := fun x _ ↦ by
    have h1 := (((hasDerivAt_id x).sub_const (1 / 4 : ℝ)).pow 5).div_const 5
    have h2 := (((hasDerivAt_id x).sub_const (1 / 4 : ℝ)).pow 4).div_const 4
    have h3 := (((hasDerivAt_id x).sub_const (1 / 4 : ℝ)).pow 3).div_const 12
    convert ((h1.sub h2).add h3).const_mul 256 using 1
    · ext t; dsimp [F]
    · simp [ceEx2SmoothP]; ring
  refine ⟨?_, by norm_num⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by change Continuous fun x : ℝ ↦ 256 * (x - 1 / 4) ^ 2 * (x - 3 / 4) ^ 2; fun_prop :
      Continuous ceEx2SmoothP).intervalIntegrable _ _)]
  norm_num [F]

end Ex2NetForceErratum

/-! ### 4. Example 3 Printed Formula Violates `\ref{spIH}` (`ManuscriptArXiv.tex:765`) -/

section Ex3PrintedErratum

/-- Printed radial stress formula `-(r_b - r)² / (r_b - r_a)²` from Example 3. -/
def ceEx3PrintedSrr (ra rb r : ℝ) : ℝ := -(rb - r) ^ 2 / (rb - ra) ^ 2

/-- Printed hoop stress formula `2 (r_b - r) / (r_b - r_a)²` from Example 3. -/
def ceEx3PrintedStt (ra rb r : ℝ) : ℝ := 2 * (rb - r) / (rb - ra) ^ 2

theorem ceEx3Printed_violates_spIH :
    (∀ ra rb r : ℝ, ra ≠ rb → r ≠ 0 →
      HasDerivAt (ceEx3PrintedSrr ra rb) (2 * (rb - r) / (rb - ra) ^ 2) r ∧
      (2 * (rb - r) / (rb - ra) ^ 2) + (ceEx3PrintedSrr ra rb r - ceEx3PrintedStt ra rb r) / r =
        (rb - r) * (3 * r - rb - 2) / (r * (rb - ra) ^ 2)) ∧
    (2 * ((3 / 10 : ℝ) - 1 / 5) / ((3 / 10 : ℝ) - 1 / 10) ^ 2) +
      (ceEx3PrintedSrr (1 / 10) (3 / 10) (1 / 5) -
        ceEx3PrintedStt (1 / 10) (3 / 10) (1 / 5)) / (1 / 5 : ℝ) = -85 / 4 ∧
    (2 * ((3 / 10 : ℝ) - 1 / 5) / ((3 / 10 : ℝ) - 1 / 10) ^ 2) +
      (ceEx3PrintedSrr (1 / 10) (3 / 10) (1 / 5) -
        ceEx3PrintedStt (1 / 10) (3 / 10) (1 / 5)) / (1 / 5 : ℝ) ≠ 0 := by
  refine ⟨fun ra rb r hne hr ↦ ?_, by norm_num [ceEx3PrintedSrr, ceEx3PrintedStt],
    by norm_num [ceEx3PrintedSrr, ceEx3PrintedStt]⟩
  have hd : HasDerivAt (ceEx3PrintedSrr ra rb) (2 * (rb - r) / (rb - ra) ^ 2) r := by
    have h := ((((hasDerivAt_const r rb).sub (hasDerivAt_id r)).pow 2).neg).div_const
      ((rb - ra) ^ 2)
    convert h using 1
    · ext s; simp [ceEx3PrintedSrr]
    · simp
  have hba : rb - ra ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  exact ⟨hd, by simp only [ceEx3PrintedSrr, ceEx3PrintedStt]; field_simp [hba, hr]; ring⟩

end Ex3PrintedErratum

/-! ### 5. Example 5 `sigmapap` Violates `\ref{ceap}` (`ManuscriptArXiv.tex:980`) -/

section Ex5CesaroErratum

/-- Radial stress component `σ_{rrp}` for Example 5. -/
def ceEx5Srr (r : ℝ) : ℝ := r / 3 - 13 / 120 + (3 / 4000) / r ^ 2 + (1 / 10) / r

/-- Hoop stress component `σ_{θθp}` for Example 5. -/
def ceEx5Stt (r : ℝ) : ℝ := -(13 / 60) + r

/-- Shear stress component `σ_{rθp}` for Example 5. -/
def ceEx5Srt (r : ℝ) : ℝ := r / 3 - 13 / 120 + (3 / 4000) / r ^ 2

/-- Left-hand side of Eq. (`\ref{ceap}`) at `r_a = 1 / 10` for `ceEx5Srr, ceEx5Stt, ceEx5Srt`. -/
def ceEx5CesaroLHS (Y ν ra : ℝ) : ℝ :=
  let srr' := 1 / 3 - (3 / 2000) / ra ^ 3 - (1 / 10) / ra ^ 2
  let stt' := (1 : ℝ)
  let err := ((1 + ν) / Y) * ((1 - ν) * ceEx5Srr ra - ν * ceEx5Stt ra)
  let ert := ((1 + ν) / Y) * ceEx5Srt ra
  let ett' := ((1 + ν) / Y) * ((1 - ν) * stt' - ν * srr')
  2 * ert + err - ra * ett'

theorem ceEx5_violates_ceap :
    (∀ ν : ℝ, ceEx5CesaroLHS 1 ν (1 / 10) = (1 + ν) * (9 / 10 - 19 / 10 * ν)) ∧
    ceEx5CesaroLHS 1 (33 / 100) (1 / 10) = 36309 / 100000 ∧
    ceEx5CesaroLHS 1 (33 / 100) (1 / 10) ≠ 0 := by
  refine ⟨fun ν ↦ ?_, by norm_num [ceEx5CesaroLHS, ceEx5Srr, ceEx5Stt, ceEx5Srt],
    by norm_num [ceEx5CesaroLHS, ceEx5Srr, ceEx5Stt, ceEx5Srt]⟩
  simp only [ceEx5CesaroLHS, ceEx5Srr, ceEx5Stt, ceEx5Srt]
  ring

end Ex5CesaroErratum

/-! ### 6. Example 6 Sign Flip (`L1029` vs `L1031`) and Example 8 Major Asymmetry (`L1145`) -/

section Ex6AndEx8Errata

/-- Parabolic traction `f(x) = x (1/2 - x)` as stated first in Example 6. -/
def ceEx6F1029 (x : ℝ) : ℝ := x * (1 / 2 - x)

/-- Negated parabolic traction `x (x - 1/2)` as restated in Example 6. -/
def ceEx6F1031 (x : ℝ) : ℝ := x * (x - 1 / 2)

theorem ceEx6_sign_mismatch :
    (∀ x, ceEx6F1031 x = -ceEx6F1029 x) ∧
    ceEx6F1029 (1 / 4) = 1 / 16 ∧ ceEx6F1031 (1 / 4) = -1 / 16 ∧
    ceEx6F1029 (1 / 4) ≠ ceEx6F1031 (1 / 4) :=
  ⟨fun x ↦ by simp [ceEx6F1029, ceEx6F1031]; ring,
   by norm_num [ceEx6F1029], by norm_num [ceEx6F1031],
   by norm_num [ceEx6F1029, ceEx6F1031]⟩

/-- Orthotropic plane-strain compliance tensor with asymmetric Poisson ratio denominators. -/
def ceAnisoCompliance (Yx Yy νxy Gxy : ℝ) : FourthOrderTensor (Fin 2) :=
  fun i j k l ↦
    match i, j, k, l with
    | 0, 0, 0, 0 => (1 - νxy ^ 2) / Yx
    | 0, 0, 1, 1 => -νxy * (1 + νxy) / Yy
    | 1, 1, 0, 0 => -νxy * (1 + νxy) / Yx
    | 1, 1, 1, 1 => (1 - νxy ^ 2) / Yy
    | 0, 1, 0, 1 => 1 / (4 * Gxy)
    | 0, 1, 1, 0 => 1 / (4 * Gxy)
    | 1, 0, 0, 1 => 1 / (4 * Gxy)
    | 1, 0, 1, 0 => 1 / (4 * Gxy)
    | _, _, _, _ => 0

theorem ceAnisoCompliance_not_hasMajorSymm :
    ¬ HasMajorSymm (ceAnisoCompliance 1 2 (33 / 100) 1) := by
  rw [Elasticity.hasMajorSymm_iff]
  intro h
  have h0 := h 0 0 1 1
  simp only [ceAnisoCompliance] at h0
  norm_num at h0

end Ex6AndEx8Errata

end Papers.arxiv_2304_13251

end
