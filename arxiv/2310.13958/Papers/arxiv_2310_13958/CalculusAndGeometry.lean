module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Leo Kass, "Joseph Carter Corbin:
   Arkansas's "Profound Mathematician''", arXiv:2310.13958 (v1),
   https://arxiv.org/abs/2310.13958v1, DOI: https://doi.org/10.1090/noti2612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Joseph Carter Corbin's Differential Equation and Triangle-Parallelogram Identity

Formalization of the calculus and Euclidean plane geometry problems from Jesse Leo Kass's
biographical and mathematical survey of Joseph Carter Corbin:

1. **1898 Third-Order Linear Differential Equation**:
   The characteristic polynomial $X^3 - 7X + 6 = (X - 2)(X + 3)(X - 1)$ has distinct real roots
   $2, -3, 1$, so the $C^3$ real solutions of $y^{(3)} - 7y' + 6y = 0$ on $\mathbb{R}$ are
   precisely the complete primitive $y(x) = c_1 e^{2x} + c_2 e^{-3x} + c_3 e^x$ with uniquely
   determined constants $c_1, c_2, c_3 \in \mathbb{R}$.

2. **1907 Triangle Medians and Midpoint-Triangle Parallelograms**:
   In any Euclidean affine space, joining the median feet $F, E, D$ of $\triangle ABC$ forms three
   parallelograms $AEFD$, $BFED$, and $CEDF$. Applying the Euclidean parallelogram law to each
   yields
   $$a^2 + b^2 + c^2 + d^2 + e^2 + f^2 = 4(d^2 + e^2 + f^2)$$
   and hence
   $$a^2 + b^2 + c^2 = 3(d^2 + e^2 + f^2) = \frac{3}{4}(AB^2 + BC^2 + CA^2),$$
   verified on an explicit planar triangle in $\mathbb{R}^2$.

## Main declarations

* `corbinOdePoly_eq_prod`, `realPolyDiffOp_corbinOdePoly`, `corbinOde_primitive_solves`,
  `corbinOde_complete_primitive_iff`, `corbinOde_primitive_unique`.
* `parallelogram_AEFD_vsub`, `parallelogram_BFED_vsub`, `parallelogram_CEDF_vsub`.
* `parallelogram_law_affine`, `parallelogram_law_affine_two`.
* `corbin_parallelogram_AEFD`, `corbin_parallelogram_BFED`, `corbin_parallelogram_CEDF`.
* `corbin_triangle_parallelogram_diagonals_sum_sq`,
  `corbin_triangle_medians_eq_three_midpoint_sides`,
  `corbin_triangle_medians_eq_three_fourths_sides`,
  `corbin_triangle_planar_witness`.

## Source correspondence

`CorbinToArxiv.tex` (`arXiv:2310.13958v1`), section
"Corbin's mathematical work":
* Lines 112–118 (`corbin98a`, `corbin98b`, `corbin98c`): 1898 *Monthly* differential equation
  problem and complete primitive.
* Lines 121–125 (`corbin07`): 1907 *Monthly* triangle median and midpoint-triangle parallelogram
  identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13958

open scoped RealInnerProductSpace
open Polynomial

/-! ### 1. 1898 Third-Order Linear Differential Equation -/

/-- Action of a real constant-coefficient polynomial differential operator $P(\mathrm{D})$ on a
function $y : \mathbb{R} \to \mathbb{R}$ at $x \in \mathbb{R}$, defined as
$\sum_k a_k y^{(k)}(x)$. -/
noncomputable def ODE.realPolyDiffOp (P : ℝ[X]) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  P.sum fun k a ↦ a * iteratedDeriv k y x

private lemma realPolyDiffOp_eq_sum_range (P : ℝ[X]) (y : ℝ → ℝ) (x : ℝ) :
    ODE.realPolyDiffOp P y x =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * iteratedDeriv k y x := by
  rw [ODE.realPolyDiffOp, Polynomial.sum_def]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))) fun k _ hk ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hk, zero_mul]

private lemma realPolyDiffOp_X_sub_C (r : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    ODE.realPolyDiffOp (Polynomial.X - Polynomial.C r) y x = deriv y x - r * y x := by
  rw [realPolyDiffOp_eq_sum_range, Polynomial.natDegree_X_sub_C]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, iteratedDeriv_zero,
    iteratedDeriv_one]
  norm_num
  ring

private lemma realPolyDiffOp_mul_X_sub_C (P : ℝ[X]) (r : ℝ) {y : ℝ → ℝ}
    (hy : ContDiff ℝ (P.natDegree + 1 : ℕ) y) (x : ℝ) :
    ODE.realPolyDiffOp (P * (Polynomial.X - Polynomial.C r)) y x =
      ODE.realPolyDiffOp P (fun t ↦ deriv y t - r * y t) x := by
  by_cases hP : P = 0
  · subst hP
    simp [ODE.realPolyDiffOp]
  have hdeg : (P * (Polynomial.X - Polynomial.C r)).natDegree = P.natDegree + 1 := by
    rw [Polynomial.natDegree_mul hP (Polynomial.monic_X_sub_C r).ne_zero,
      Polynomial.natDegree_X_sub_C]
  rw [realPolyDiffOp_eq_sum_range, hdeg, realPolyDiffOp_eq_sum_range]
  have hdy : ContDiff ℝ (P.natDegree : ℕ) (deriv y) := (contDiff_succ_iff_deriv.mp hy).2.2
  have hiter : ∀ k ∈ Finset.range (P.natDegree + 1),
      iteratedDeriv k (fun t ↦ deriv y t - r * y t) x =
        iteratedDeriv (k + 1) y x - r * iteratedDeriv k y x := by
    intro k hk
    have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hy_k : ContDiff ℝ (k : ℕ) y :=
      hy.of_le (by exact_mod_cast Nat.le_succ_of_le hk_le)
    have hdy_k : ContDiff ℝ (k : ℕ) (deriv y) := hdy.of_le (by exact_mod_cast hk_le)
    have hsub : (fun t ↦ deriv y t - r * y t) = deriv y - fun t ↦ r * y t := rfl
    rw [hsub, iteratedDeriv_sub hdy_k.contDiffAt (contDiff_const.mul hy_k).contDiffAt,
      ← iteratedDeriv_succ', iteratedDeriv_const_mul_field]
  have hrhs :
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * iteratedDeriv k (fun t ↦ deriv y t - r * y t) x =
      (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * iteratedDeriv (k + 1) y x) -
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * r * iteratedDeriv k y x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hiter k hk]
    ring
  rw [hrhs, Finset.sum_range_succ']
  have h0 : (P * (Polynomial.X - Polynomial.C r)).coeff 0 = -(P.coeff 0 * r) := by
    simp [mul_sub]
  have hsucc : ∀ k : ℕ,
      (P * (Polynomial.X - Polynomial.C r)).coeff (k + 1) =
        P.coeff k - P.coeff (k + 1) * r := fun k ↦ by
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
  simp_rw [hsucc, sub_mul]
  rw [Finset.sum_sub_distrib, h0]
  have htail :
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff (k + 1) * r * iteratedDeriv (k + 1) y x +
        P.coeff 0 * r * iteratedDeriv 0 y x =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * r * iteratedDeriv k y x := by
    have hzero : P.coeff (P.natDegree + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
    have hshift := Finset.sum_range_succ'
      (fun k ↦ P.coeff k * r * iteratedDeriv k y x) (P.natDegree + 1)
    rw [Finset.sum_range_succ, hzero, zero_mul, zero_mul, add_zero] at hshift
    exact hshift.symm
  linarith

private lemma contDiff_const_mul_rexp (c r : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ c * Real.exp (r * x)) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_const_mul_rexp (c r x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * Real.exp (r * t)) (c * r * Real.exp (r * x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (r * t)) (r * Real.exp (r * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul r).exp
  simpa [mul_assoc] using hexp.const_mul c

private lemma iteratedDeriv_const_mul_rexp (n : ℕ) (c r x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ c * Real.exp (r * t)) x = c * r ^ n * Real.exp (r * x) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have hderiv : deriv (fun t : ℝ ↦ c * Real.exp (r * t)) =
        fun t ↦ (c * r) * Real.exp (r * t) :=
      funext fun t ↦ (hasDerivAt_const_mul_rexp c r t).deriv
    rw [iteratedDeriv_succ', hderiv, ih (c * r)]
    ring

private lemma eq_const_mul_exp_of_deriv_eq_mul {f : ℝ → ℝ} {r : ℝ}
    (hf : Differentiable ℝ f) (h : ∀ x : ℝ, deriv f x = r * f x) :
    ∃ C : ℝ, ∀ x : ℝ, f x = C * Real.exp (r * x) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-r * x) * f x
  have hg : ∀ x : ℝ, HasDerivAt g 0 x := fun x ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-r * t)) (-r * Real.exp (-r * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-r)).exp
    have hmul := hexp.mul (hf x).hasDerivAt
    rw [h x] at hmul
    convert hmul using 1
    ring
  have hconst : ∀ x : ℝ, g x = g 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) x 0
  refine ⟨f 0, fun x ↦ ?_⟩
  have hx := hconst x
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hx
  have hpos : Real.exp (-r * x) * Real.exp (r * x) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    f x = 1 * f x := (one_mul _).symm
    _ = (Real.exp (r * x) * Real.exp (-r * x)) * f x := by rw [mul_comm (Real.exp (r * x)), hpos]
    _ = Real.exp (r * x) * (Real.exp (-r * x) * f x) := mul_assoc _ _ _
    _ = Real.exp (r * x) * f 0 := by rw [hx]
    _ = f 0 * Real.exp (r * x) := mul_comm _ _

/-- Factorization of Corbin's 1898 characteristic polynomial over $\mathbb{R}$:
$X^3 - 7X + 6 = (X - 2)(X + 3)(X - 1)$. -/
theorem corbinOdePoly_eq_prod :
    (Polynomial.X ^ 3 - 7 * Polynomial.X + 6 : ℝ[X]) =
      (Polynomial.X - 2) * (Polynomial.X + 3) * (Polynomial.X - 1) := by
  ring

/-- Action of the polynomial differential operator $(X^3 - 7X + 6)(\mathrm{D})$ on any $C^3$
function $y : \mathbb{R} \to \mathbb{R}$, returning $y^{(3)}(x) - 7 y'(x) + 6 y(x)$. -/
theorem realPolyDiffOp_corbinOdePoly {y : ℝ → ℝ} (hy : ContDiff ℝ 3 y) (x : ℝ) :
    ODE.realPolyDiffOp (Polynomial.X ^ 3 - 7 * Polynomial.X + 6) y x =
      iteratedDeriv 3 y x - 7 * deriv y x + 6 * y x := by
  have hC2 : (Polynomial.C 2 : ℝ[X]) = 2 := rfl
  have hC1 : (Polynomial.C 1 : ℝ[X]) = 1 := rfl
  have hCm3 : (Polynomial.C (-3) : ℝ[X]) = -3 := by rw [map_neg]; rfl
  let Q₁ : ℝ[X] := (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-3))
  have hfac : (Polynomial.X ^ 3 - 7 * Polynomial.X + 6 : ℝ[X]) =
      Q₁ * (Polynomial.X - Polynomial.C 1) := by
    simp only [Q₁, hC2, hCm3, hC1]
    ring
  have hQ₁_deg : Q₁.natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C 2).ne_zero
      (Polynomial.monic_X_sub_C (-3)).ne_zero, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C]
  have hy₁ : ContDiff ℝ (Q₁.natDegree + 1 : ℕ) y := by
    simpa [hQ₁_deg] using hy
  let z₁ : ℝ → ℝ := fun t ↦ deriv y t - 1 * y t
  have hy2 : ContDiff ℝ 2 y := hy.of_le (by norm_num)
  have hdy2 : ContDiff ℝ 2 (deriv y) := (contDiff_succ_iff_deriv.mp hy).2.2
  have hz₁ : ContDiff ℝ 2 z₁ := hdy2.sub (contDiff_const.mul hy2)
  have hz₁' : ContDiff ℝ ((Polynomial.X - Polynomial.C (2 : ℝ)).natDegree + 1 : ℕ) z₁ := by
    simpa using hz₁
  let z₂ : ℝ → ℝ := fun t ↦ deriv z₁ t - (-3) * z₁ t
  have hy_diff : Differentiable ℝ y := hy.differentiable (by norm_num)
  have hdy_diff : Differentiable ℝ (deriv y) := hdy2.differentiable (by norm_num)
  have hddy_cd : ContDiff ℝ 1 (deriv (deriv y)) := (contDiff_succ_iff_deriv.mp hdy2).2.2
  have hddy_diff : Differentiable ℝ (deriv (deriv y)) := hddy_cd.differentiable one_ne_zero
  have hz₁_deriv : deriv z₁ = fun t ↦ deriv (deriv y) t - deriv y t := by
    ext t
    have h := (hdy_diff t).hasDerivAt.sub ((hy_diff t).hasDerivAt.const_mul 1)
    change deriv (deriv y - fun s ↦ 1 * y s) t = deriv (deriv y) t - deriv y t
    rw [h.deriv, one_mul]
  have hz₂_eq : z₂ = fun t ↦ deriv (deriv y) t + 2 * deriv y t - 3 * y t := by
    ext t
    simp only [z₂, hz₁_deriv, z₁]
    ring
  have hz₂_deriv : deriv z₂ x =
      deriv (deriv (deriv y)) x + 2 * deriv (deriv y) x - 3 * deriv y x := by
    rw [hz₂_eq]
    have h := ((hddy_diff x).hasDerivAt.add ((hdy_diff x).hasDerivAt.const_mul 2)).sub
      ((hy_diff x).hasDerivAt.const_mul 3)
    exact h.deriv
  rw [hfac, realPolyDiffOp_mul_X_sub_C Q₁ 1 hy₁ x,
    realPolyDiffOp_mul_X_sub_C (Polynomial.X - Polynomial.C 2) (-3) hz₁' x,
    realPolyDiffOp_X_sub_C 2 z₂ x, hz₂_deriv, hz₂_eq]
  simp only [iteratedDeriv_succ', iteratedDeriv_zero]
  ring

/-- Every function $y(x) = c_1 e^{2x} + c_2 e^{-3x} + c_3 e^x$ ($c_1, c_2, c_3 \in \mathbb{R}$) is
analytic ($C^\omega$) and solves $y^{(3)}(x) - 7 y'(x) + 6 y(x) = 0$ everywhere on $\mathbb{R}$. -/
theorem corbinOde_primitive_solves (c₁ c₂ c₃ : ℝ) :
    let y : ℝ → ℝ := fun x ↦ c₁ * Real.exp (2 * x) + c₂ * Real.exp (-3 * x) + c₃ * Real.exp x
    ContDiff ℝ ⊤ y ∧ ∀ x : ℝ, iteratedDeriv 3 y x - 7 * deriv y x + 6 * y x = 0 := by
  dsimp only
  let y₁ : ℝ → ℝ := fun x ↦ c₁ * Real.exp (2 * x)
  let y₂ : ℝ → ℝ := fun x ↦ c₂ * Real.exp (-3 * x)
  let y₃ : ℝ → ℝ := fun x ↦ c₃ * Real.exp (1 * x)
  have hy₁_cd : ContDiff ℝ ⊤ y₁ := contDiff_const_mul_rexp c₁ 2
  have hy₂_cd : ContDiff ℝ ⊤ y₂ := contDiff_const_mul_rexp c₂ (-3)
  have hy₃_cd : ContDiff ℝ ⊤ y₃ := contDiff_const_mul_rexp c₃ 1
  have hy_eq : (fun x : ℝ ↦ c₁ * Real.exp (2 * x) + c₂ * Real.exp (-3 * x) + c₃ * Real.exp x) =
      fun x ↦ (y₁ x + y₂ x) + y₃ x := by
    ext x
    simp [y₁, y₂, y₃]
  have hy_cd : ContDiff ℝ ⊤
      (fun x : ℝ ↦ c₁ * Real.exp (2 * x) + c₂ * Real.exp (-3 * x) + c₃ * Real.exp x) := by
    rw [hy_eq]
    exact (hy₁_cd.add hy₂_cd).add hy₃_cd
  refine ⟨hy_cd, fun x ↦ ?_⟩
  have hiter3 : iteratedDeriv 3 (fun t ↦ (y₁ t + y₂ t) + y₃ t) x =
      iteratedDeriv 3 y₁ x + iteratedDeriv 3 y₂ x + iteratedDeriv 3 y₃ x := by
    rw [iteratedDeriv_fun_add (((hy₁_cd.add hy₂_cd).of_le le_top).contDiffAt)
      ((hy₃_cd.of_le le_top).contDiffAt),
      iteratedDeriv_fun_add ((hy₁_cd.of_le le_top).contDiffAt) ((hy₂_cd.of_le le_top).contDiffAt)]
  have hderiv1 : deriv (fun t ↦ (y₁ t + y₂ t) + y₃ t) x =
      deriv y₁ x + deriv y₂ x + deriv y₃ x := by
    have h1 : HasDerivAt (fun t ↦ (y₁ t + y₂ t) + y₃ t)
        (c₁ * 2 * Real.exp (2 * x) + c₂ * (-3) * Real.exp (-3 * x) +
          c₃ * 1 * Real.exp (1 * x)) x :=
      ((hasDerivAt_const_mul_rexp c₁ 2 x).add (hasDerivAt_const_mul_rexp c₂ (-3) x)).add
        (hasDerivAt_const_mul_rexp c₃ 1 x)
    rw [h1.deriv, (hasDerivAt_const_mul_rexp c₁ 2 x).deriv,
      (hasDerivAt_const_mul_rexp c₂ (-3) x).deriv, (hasDerivAt_const_mul_rexp c₃ 1 x).deriv]
  rw [hy_eq, hiter3, hderiv1]
  simp only [y₁, y₂, y₃, iteratedDeriv_const_mul_rexp, (hasDerivAt_const_mul_rexp _ _ x).deriv]
  simp only [one_mul]
  ring

/-- Complete primitive classification for Corbin's 1898 differential equation: a function
$y : \mathbb{R} \to \mathbb{R}$ is $C^3$ and satisfies $y^{(3)}(x) - 7 y'(x) + 6 y(x) = 0$ on
$\mathbb{R}$ if and only if $y(x) = c_1 e^{2x} + c_2 e^{-3x} + c_3 e^x$ for some
$c_1, c_2, c_3 \in \mathbb{R}$. -/
theorem corbinOde_complete_primitive_iff (y : ℝ → ℝ) :
    (ContDiff ℝ 3 y ∧ ∀ x : ℝ, iteratedDeriv 3 y x - 7 * deriv y x + 6 * y x = 0) ↔
      ∃ c₁ c₂ c₃ : ℝ, ∀ x : ℝ,
        y x = c₁ * Real.exp (2 * x) + c₂ * Real.exp (-3 * x) + c₃ * Real.exp x := by
  constructor
  · rintro ⟨hy, hode⟩
    have hy2 : ContDiff ℝ 2 y := hy.of_le (by norm_num)
    have hdy2 : ContDiff ℝ 2 (deriv y) := (contDiff_succ_iff_deriv.mp hy).2.2
    have hddy_cd : ContDiff ℝ 1 (deriv (deriv y)) := (contDiff_succ_iff_deriv.mp hdy2).2.2
    have hy_diff : Differentiable ℝ y := hy.differentiable (by norm_num)
    have hdy_diff : Differentiable ℝ (deriv y) := hdy2.differentiable (by norm_num)
    have hddy_diff : Differentiable ℝ (deriv (deriv y)) := hddy_cd.differentiable one_ne_zero
    let z₁ : ℝ → ℝ := fun t ↦ deriv y t - y t
    have hz₁_has : ∀ t : ℝ, HasDerivAt z₁ (deriv (deriv y) t - deriv y t) t := fun t ↦
      (hdy_diff t).hasDerivAt.sub (hy_diff t).hasDerivAt
    have hz₁_diff : Differentiable ℝ z₁ := fun t ↦ (hz₁_has t).differentiableAt
    let z₂ : ℝ → ℝ := fun t ↦ deriv (deriv y) t + 2 * deriv y t - 3 * y t
    have hz₂_eq : ∀ t : ℝ, z₂ t = deriv z₁ t + 3 * z₁ t := fun t ↦ by
      simp only [z₂, z₁, (hz₁_has t).deriv]
      ring
    have hz₂_has : ∀ t : ℝ,
        HasDerivAt z₂ (deriv (deriv (deriv y)) t + 2 * deriv (deriv y) t - 3 * deriv y t) t :=
      fun t ↦ ((hddy_diff t).hasDerivAt.add ((hdy_diff t).hasDerivAt.const_mul 2)).sub
        ((hy_diff t).hasDerivAt.const_mul 3)
    have hz₂_ode : ∀ t : ℝ, deriv z₂ t = 2 * z₂ t := fun t ↦ by
      have h3 := hode t
      simp only [iteratedDeriv_succ', iteratedDeriv_zero] at h3
      rw [(hz₂_has t).deriv]
      dsimp only [z₂]
      linarith
    obtain ⟨A, hA⟩ := eq_const_mul_exp_of_deriv_eq_mul
      (fun t ↦ (hz₂_has t).differentiableAt) hz₂_ode
    let w₁ : ℝ → ℝ := fun t ↦ z₁ t - (A / 5) * Real.exp (2 * t)
    have hw₁_has : ∀ t : ℝ,
        HasDerivAt w₁ (deriv z₁ t - (A / 5) * 2 * Real.exp (2 * t)) t := fun t ↦
      (hz₁_diff t).hasDerivAt.sub (hasDerivAt_const_mul_rexp (A / 5) 2 t)
    have hw₁_ode : ∀ t : ℝ, deriv w₁ t = -3 * w₁ t := fun t ↦ by
      rw [(hw₁_has t).deriv]
      have h1 := hz₂_eq t
      have h2 := hA t
      dsimp only [w₁]
      linarith
    obtain ⟨B, hB⟩ := eq_const_mul_exp_of_deriv_eq_mul
      (fun t ↦ (hw₁_has t).differentiableAt) hw₁_ode
    let w₂ : ℝ → ℝ :=
      fun t ↦ y t - (A / 5) * Real.exp (2 * t) + (B / 4) * Real.exp (-3 * t)
    have hw₂_has : ∀ t : ℝ,
        HasDerivAt w₂
          (deriv y t - (A / 5) * 2 * Real.exp (2 * t) + (B / 4) * (-3) * Real.exp (-3 * t)) t :=
      fun t ↦ ((hy_diff t).hasDerivAt.sub (hasDerivAt_const_mul_rexp (A / 5) 2 t)).add
        (hasDerivAt_const_mul_rexp (B / 4) (-3) t)
    have hw₂_ode : ∀ t : ℝ, deriv w₂ t = 1 * w₂ t := fun t ↦ by
      rw [(hw₂_has t).deriv]
      have h1 : z₁ t - (A / 5) * Real.exp (2 * t) = B * Real.exp (-3 * t) := hB t
      dsimp only [w₂, z₁] at h1 ⊢
      linarith
    obtain ⟨C, hC⟩ := eq_const_mul_exp_of_deriv_eq_mul
      (fun t ↦ (hw₂_has t).differentiableAt) hw₂_ode
    refine ⟨A / 5, -(B / 4), C, fun x ↦ ?_⟩
    have hx := hC x
    simp only [w₂, one_mul] at hx
    linarith
  · rintro ⟨c₁, c₂, c₃, hc⟩
    obtain ⟨hy_top, hode⟩ := corbinOde_primitive_solves c₁ c₂ c₃
    have hy_eq : y = fun x : ℝ ↦
        c₁ * Real.exp (2 * x) + c₂ * Real.exp (-3 * x) + c₃ * Real.exp x := funext hc
    rw [hy_eq]
    exact ⟨hy_top.of_le le_top, hode⟩

/-- Uniqueness of the constants $(c_1, c_2, c_3) \in \mathbb{R}^3$ in Corbin's complete primitive
$c_1 e^{2x} + c_2 e^{-3x} + c_3 e^x$ on $\mathbb{R}$. -/
theorem corbinOde_primitive_unique {c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
    (h : ∀ x : ℝ,
      c₁ * Real.exp (2 * x) + c₂ * Real.exp (-3 * x) + c₃ * Real.exp x =
        d₁ * Real.exp (2 * x) + d₂ * Real.exp (-3 * x) + d₃ * Real.exp x) :
    c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ := by
  let f : ℝ → ℝ := fun x ↦
    ((c₁ - d₁) * Real.exp (2 * x) + (c₂ - d₂) * Real.exp (-3 * x)) + (c₃ - d₃) * Real.exp (1 * x)
  have hf0 : f = fun _ ↦ 0 := funext fun x ↦ by
    have hx := h x
    simp only [f, one_mul]
    linarith
  have h0 : f 0 = 0 := congr_fun hf0 0
  have h1 : deriv f 0 = 0 := by rw [hf0, deriv_const]
  have h2 : iteratedDeriv 2 f 0 = 0 := by rw [hf0, iteratedDeriv_const]; simp
  have hcd₁ : ContDiff ℝ 2 (fun x : ℝ ↦ (c₁ - d₁) * Real.exp (2 * x)) :=
    (contDiff_const_mul_rexp (c₁ - d₁) 2).of_le le_top
  have hcd₂ : ContDiff ℝ 2 (fun x : ℝ ↦ (c₂ - d₂) * Real.exp (-3 * x)) :=
    (contDiff_const_mul_rexp (c₂ - d₂) (-3)).of_le le_top
  have hcd₃ : ContDiff ℝ 2 (fun x : ℝ ↦ (c₃ - d₃) * Real.exp (1 * x)) :=
    (contDiff_const_mul_rexp (c₃ - d₃) 1).of_le le_top
  have hderiv_f : deriv f 0 = (c₁ - d₁) * 2 + (c₂ - d₂) * (-3) + (c₃ - d₃) * 1 := by
    have hd : HasDerivAt f
        ((c₁ - d₁) * 2 * Real.exp (2 * 0) + (c₂ - d₂) * (-3) * Real.exp (-3 * 0) +
          (c₃ - d₃) * 1 * Real.exp (1 * 0)) 0 :=
      ((hasDerivAt_const_mul_rexp (c₁ - d₁) 2 0).add
        (hasDerivAt_const_mul_rexp (c₂ - d₂) (-3) 0)).add
        (hasDerivAt_const_mul_rexp (c₃ - d₃) 1 0)
    simpa only [mul_zero, Real.exp_zero, mul_one] using hd.deriv
  have hiter2_f : iteratedDeriv 2 f 0 =
      (c₁ - d₁) * 2 ^ 2 + (c₂ - d₂) * (-3) ^ 2 + (c₃ - d₃) * 1 ^ 2 := by
    rw [show f = fun x ↦
          ((c₁ - d₁) * Real.exp (2 * x) + (c₂ - d₂) * Real.exp (-3 * x)) +
            (c₃ - d₃) * Real.exp (1 * x) from rfl,
      iteratedDeriv_fun_add (hcd₁.add hcd₂).contDiffAt hcd₃.contDiffAt,
      iteratedDeriv_fun_add hcd₁.contDiffAt hcd₂.contDiffAt]
    simp only [iteratedDeriv_const_mul_rexp, mul_zero, Real.exp_zero, mul_one]
  simp only [f, mul_zero, Real.exp_zero, mul_one] at h0
  rw [hderiv_f] at h1
  rw [hiter2_f] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 2. 1907 Triangle Medians and Midpoint-Triangle Parallelograms -/

section Geometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma dist_midpoint_midpoint_sq (X Y Z : P) :
    dist (midpoint ℝ X Y) (midpoint ℝ X Z) ^ 2 = (1 / 4 : ℝ) * dist Y Z ^ 2 := by
  rw [dist_eq_norm_vsub V, midpoint_vsub_midpoint_same_left, norm_smul,
    ← dist_eq_norm_vsub V Y Z]
  have hnorm : ‖(⅟2 : ℝ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hnorm]
  ring

/-- Parallelogram vector equality for $AEFD$, where $F, E, D$ are the midpoints of $BC, CA, AB$:
$\overrightarrow{AE} = \overrightarrow{DF}$. -/
theorem parallelogram_AEFD_vsub (A B C : P) :
    midpoint ℝ C A -ᵥ A = midpoint ℝ B C -ᵥ midpoint ℝ A B := by
  rw [midpoint_vsub_right, midpoint_comm A B, midpoint_vsub_midpoint_same_left]

/-- Parallelogram vector equality for $BFED$, where $F, E, D$ are the midpoints of $BC, CA, AB$:
$\overrightarrow{BF} = \overrightarrow{DE}$. -/
theorem parallelogram_BFED_vsub (A B C : P) :
    midpoint ℝ B C -ᵥ B = midpoint ℝ C A -ᵥ midpoint ℝ A B := by
  rw [midpoint_vsub_left, midpoint_comm A B, midpoint_vsub_midpoint_same_right]

/-- Parallelogram vector equality for $CEDF$, where $F, E, D$ are the midpoints of $BC, CA, AB$:
$\overrightarrow{CE} = \overrightarrow{FD}$. -/
theorem parallelogram_CEDF_vsub (A B C : P) :
    midpoint ℝ C A -ᵥ C = midpoint ℝ A B -ᵥ midpoint ℝ B C := by
  rw [midpoint_vsub_left, midpoint_comm B C, midpoint_vsub_midpoint_same_right]

/-- Euclidean affine parallelogram law (two-side form): if
$\overrightarrow{XY} = \overrightarrow{WZ}$, then the sum of the squares of the diagonals equals
twice the sum of the squares of two adjacent sides, $XZ^2 + YW^2 = 2(XY^2 + WX^2)$. -/
theorem parallelogram_law_affine_two {X Y Z W : P} (h : Y -ᵥ X = Z -ᵥ W) :
    dist X Z ^ 2 + dist Y W ^ 2 = 2 * (dist X Y ^ 2 + dist W X ^ 2) := by
  let u : V := Y -ᵥ X
  let v : V := W -ᵥ X
  have hZX : Z -ᵥ X = u + v := by
    calc
      Z -ᵥ X = (Z -ᵥ W) + (W -ᵥ X) := (vsub_add_vsub_cancel Z W X).symm
      _ = u + v := by rw [← h]
  have hYW : Y -ᵥ W = u - v := by
    calc
      Y -ᵥ W = (Y -ᵥ X) - (W -ᵥ X) := (vsub_sub_vsub_cancel_right Y W X).symm
      _ = u - v := rfl
  have hXZ_norm : dist X Z = ‖u + v‖ := by
    rw [dist_comm, dist_eq_norm_vsub V Z X, hZX]
  have hYW_norm : dist Y W = ‖u - v‖ := by
    rw [dist_eq_norm_vsub V Y W, hYW]
  have hXY_norm : dist X Y = ‖u‖ := by
    rw [dist_comm, dist_eq_norm_vsub V Y X]
  have hWX_norm : dist W X = ‖v‖ := by
    rw [dist_eq_norm_vsub V W X]
  rw [hXZ_norm, hYW_norm, hXY_norm, hWX_norm]
  simpa only [sq] using parallelogram_law_with_norm ℝ u v

/-- Euclidean affine parallelogram law (four-side form): if
$\overrightarrow{XY} = \overrightarrow{WZ}$, then the sum of the squares of the diagonals equals
the sum of the squares of all four sides, $XZ^2 + YW^2 = XY^2 + YZ^2 + ZW^2 + WX^2$. -/
theorem parallelogram_law_affine {X Y Z W : P} (h : Y -ᵥ X = Z -ᵥ W) :
    dist X Z ^ 2 + dist Y W ^ 2 =
      dist X Y ^ 2 + dist Y Z ^ 2 + dist Z W ^ 2 + dist W X ^ 2 := by
  have htwo := parallelogram_law_affine_two h
  have hZW : dist Z W = dist X Y := by
    rw [dist_eq_norm_vsub V Z W, ← h, ← dist_eq_norm_vsub V Y X, dist_comm]
  have hZY : Z -ᵥ Y = W -ᵥ X := by
    calc
      Z -ᵥ Y = (Z -ᵥ W) + (W -ᵥ Y) := (vsub_add_vsub_cancel Z W Y).symm
      _ = (W -ᵥ Y) + (Y -ᵥ X) := by rw [← h, add_comm]
      _ = W -ᵥ X := vsub_add_vsub_cancel W Y X
  have hYZ : dist Y Z = dist W X := by
    rw [dist_comm, dist_eq_norm_vsub V Z Y, hZY, ← dist_eq_norm_vsub V W X]
  rw [htwo, hZW, hYZ]
  ring

/-- Parallelogram diagonal-side identity for $AEFD$:
$AF^2 + ED^2 = 2(FD^2 + EF^2)$. -/
theorem corbin_parallelogram_AEFD (A B C : P) :
    let F := midpoint ℝ B C
    let E := midpoint ℝ C A
    let D := midpoint ℝ A B
    dist A F ^ 2 + dist E D ^ 2 = 2 * (dist F D ^ 2 + dist E F ^ 2) := by
  dsimp only
  have hv : midpoint ℝ A B -ᵥ midpoint ℝ B C = A -ᵥ midpoint ℝ C A := by
    rw [← neg_vsub_eq_vsub_rev (midpoint ℝ B C) (midpoint ℝ A B),
      ← neg_vsub_eq_vsub_rev (midpoint ℝ C A) A, parallelogram_AEFD_vsub A B C]
  have h := parallelogram_law_affine_two hv
  rwa [dist_comm (midpoint ℝ B C) A, dist_comm (midpoint ℝ A B) (midpoint ℝ C A)] at h

/-- Parallelogram diagonal-side identity for $BFED$:
$BE^2 + FD^2 = 2(ED^2 + EF^2)$. -/
theorem corbin_parallelogram_BFED (A B C : P) :
    let F := midpoint ℝ B C
    let E := midpoint ℝ C A
    let D := midpoint ℝ A B
    dist B E ^ 2 + dist F D ^ 2 = 2 * (dist E D ^ 2 + dist E F ^ 2) := by
  dsimp only
  have hv : midpoint ℝ A B -ᵥ midpoint ℝ C A = B -ᵥ midpoint ℝ B C := by
    rw [← neg_vsub_eq_vsub_rev (midpoint ℝ C A) (midpoint ℝ A B),
      ← neg_vsub_eq_vsub_rev (midpoint ℝ B C) B, parallelogram_BFED_vsub A B C]
  have h := parallelogram_law_affine_two hv
  rwa [dist_comm (midpoint ℝ C A) B, dist_comm (midpoint ℝ A B) (midpoint ℝ B C),
    dist_comm (midpoint ℝ B C) (midpoint ℝ C A)] at h

/-- Parallelogram diagonal-side identity for $CEDF$:
$CD^2 + EF^2 = 2(ED^2 + FD^2)$. -/
theorem corbin_parallelogram_CEDF (A B C : P) :
    let F := midpoint ℝ B C
    let E := midpoint ℝ C A
    let D := midpoint ℝ A B
    dist C D ^ 2 + dist E F ^ 2 = 2 * (dist E D ^ 2 + dist F D ^ 2) := by
  dsimp only
  have hv : midpoint ℝ C A -ᵥ midpoint ℝ A B = C -ᵥ midpoint ℝ B C := by
    rw [midpoint_comm C A, midpoint_vsub_midpoint_same_left,
      midpoint_comm B C, left_vsub_midpoint]
  have h := parallelogram_law_affine_two hv
  rwa [dist_comm (midpoint ℝ A B) C, dist_comm (midpoint ℝ A B) (midpoint ℝ C A)] at h

/-- Corbin's 1907 six-diagonal parallelogram identity: for medians $a, b, c$ of $\triangle ABC$
and sides $d, e, f$ of the midpoint triangle $\triangle DEF$,
$a^2 + b^2 + c^2 + d^2 + e^2 + f^2 = 4(d^2 + e^2 + f^2)$. -/
theorem corbin_triangle_parallelogram_diagonals_sum_sq (A B C : P) :
    let F := midpoint ℝ B C
    let E := midpoint ℝ C A
    let D := midpoint ℝ A B
    let a := dist A F
    let b := dist B E
    let c := dist C D
    let d := dist E D
    let e := dist F D
    let f := dist E F
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 = 4 * (d ^ 2 + e ^ 2 + f ^ 2) := by
  have h1 := corbin_parallelogram_AEFD A B C
  have h2 := corbin_parallelogram_BFED A B C
  have h3 := corbin_parallelogram_CEDF A B C
  dsimp only at h1 h2 h3 ⊢
  linarith

/-- Corbin's 1907 median-to-midpoint-triangle identity:
$a^2 + b^2 + c^2 = 3(d^2 + e^2 + f^2)$. -/
theorem corbin_triangle_medians_eq_three_midpoint_sides (A B C : P) :
    let F := midpoint ℝ B C
    let E := midpoint ℝ C A
    let D := midpoint ℝ A B
    let a := dist A F
    let b := dist B E
    let c := dist C D
    let d := dist E D
    let e := dist F D
    let f := dist E F
    a ^ 2 + b ^ 2 + c ^ 2 = 3 * (d ^ 2 + e ^ 2 + f ^ 2) := by
  have h := corbin_triangle_parallelogram_diagonals_sum_sq A B C
  dsimp only at h ⊢
  linarith

/-- Corbin's 1907 median-to-side identity: the sum of the squares of the three medians equals
$\frac{3}{4}$ of the sum of the squares of the three sides,
$AF^2 + BE^2 + CD^2 = \frac{3}{4}(AB^2 + BC^2 + CA^2)$. -/
theorem corbin_triangle_medians_eq_three_fourths_sides (A B C : P) :
    let F := midpoint ℝ B C
    let E := midpoint ℝ C A
    let D := midpoint ℝ A B
    dist A F ^ 2 + dist B E ^ 2 + dist C D ^ 2 =
      (3 / 4) * (dist A B ^ 2 + dist B C ^ 2 + dist C A ^ 2) := by
  dsimp only
  have hmed := corbin_triangle_medians_eq_three_midpoint_sides A B C
  dsimp only at hmed
  have hd : dist (midpoint ℝ C A) (midpoint ℝ A B) ^ 2 = (1 / 4 : ℝ) * dist B C ^ 2 := by
    rw [midpoint_comm C A, dist_midpoint_midpoint_sq A C B, dist_comm C B]
  have he : dist (midpoint ℝ B C) (midpoint ℝ A B) ^ 2 = (1 / 4 : ℝ) * dist C A ^ 2 := by
    rw [midpoint_comm A B, dist_midpoint_midpoint_sq B C A]
  have hf : dist (midpoint ℝ C A) (midpoint ℝ B C) ^ 2 = (1 / 4 : ℝ) * dist A B ^ 2 := by
    rw [midpoint_comm B C, dist_midpoint_midpoint_sq C A B]
  rw [hmed, hd, he, hf]
  ring

end Geometry

private lemma euclidean2_dist_sq (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Concrete planar triangle benchmark in $\mathbb{R}^2$ with vertices $A = (0, 0)$, $B = (4, 0)$,
and $C = (0, 2)$, verifying $AF^2 + BE^2 + CD^2 = 30$, $ED^2 + FD^2 + EF^2 = 10$, and
$AB^2 + BC^2 + CA^2 = 40$. -/
theorem corbin_triangle_planar_witness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let F := midpoint ℝ B C
    let E := midpoint ℝ C A
    let D := midpoint ℝ A B
    dist A F ^ 2 + dist B E ^ 2 + dist C D ^ 2 = 30 ∧
      dist E D ^ 2 + dist F D ^ 2 + dist E F ^ 2 = 10 ∧
      dist A B ^ 2 + dist B C ^ 2 + dist C A ^ 2 = 40 := by
  intro A B C F E D
  have hF0 : F 0 = 2 := by simp [F, B, C, midpoint_eq_smul_add]; norm_num
  have hF1 : F 1 = 1 := by simp [F, B, C, midpoint_eq_smul_add]
  have hE0 : E 0 = 0 := by simp [E, C, A, midpoint_eq_smul_add]
  have hE1 : E 1 = 1 := by simp [E, C, A, midpoint_eq_smul_add]
  have hD0 : D 0 = 2 := by simp [D, A, B, midpoint_eq_smul_add]; norm_num
  have hD1 : D 1 = 0 := by simp [D, A, B, midpoint_eq_smul_add]
  rw [euclidean2_dist_sq A F, euclidean2_dist_sq B E, euclidean2_dist_sq C D,
    euclidean2_dist_sq E D, euclidean2_dist_sq F D, euclidean2_dist_sq E F,
    euclidean2_dist_sq A B, euclidean2_dist_sq B C, euclidean2_dist_sq C A]
  simp only [hF0, hF1, hE0, hE1, hD0, hD1, A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

end Papers.arxiv_2310_13958

end
