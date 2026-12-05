module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2308_04601.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2308_04601.EtaAndJensen

/-!
# Ronkin Function and Convexity

This module defines the Ronkin function
$N_P(u) = \mathrm{m}_{(e^{u_1}, \dots, e^{u_n})}(P)$ of a Laurent polynomial
$P \in \mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ and proves its convexity on
$\mathbb{R}^n$ via smooth $\varepsilon$-regularization and dominated convergence.

All proofs use standard Lean axioms only.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - §3 (L409–431) & §7 (L961–970): `ronkinFunction`, `convexOn_ronkinFunction`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open MeasureTheory AddCircle Real UnitAddTorus Complex
open scoped ComplexConjugate

private lemma fourier_zpow_eq (k : ℤ) (x : UnitAddCircle) :
    (fourier k x : ℂ) = (fourier 1 x : ℂ) ^ k := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring

private lemma fourier_one_add (x y : UnitAddCircle) :
    (fourier 1 (x + y) : ℂ) = (fourier 1 x : ℂ) * (fourier 1 y : ℂ) := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    induction y using QuotientAddGroup.induction_on with
    | H s =>
      change (fourier 1 ((t + s : ℝ) : UnitAddCircle) : ℂ) =
        (fourier 1 (t : UnitAddCircle) : ℂ) * (fourier 1 (s : UnitAddCircle) : ℂ)
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring

/-! ### Ronkin Function and Convexity -/

/-- The Ronkin function $N_P(u) = \mathrm{m}_{(e^{u_1}, \dots, e^{u_n})}(P)$ of a Laurent
polynomial $P \in \mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$. -/
def ronkinFunction {n : ℕ} (P : LaurentPoly n) (u : Fin n → ℝ) : ℝ :=
  generalizedMahlerMeasure (fun i ↦ Real.exp (u i)) P

theorem ronkinFunction_def {n : ℕ} (P : LaurentPoly n) (u : Fin n → ℝ) :
    ronkinFunction P u = generalizedMahlerMeasure (fun i ↦ Real.exp (u i)) P := by rfl

/-- Complexified exponential evaluation along a line $u + z (v - u)$ in log-radius space. -/
private def ronkinLineEval {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ)
    (θ : UnitAddTorus (Fin n)) (z : ℂ) : ℂ :=
  evalLaurent P
    (fun i ↦ Complex.exp ((u i : ℂ) + z * ((v i - u i : ℝ) : ℂ)) * fourier 1 (θ i))

private lemma ronkinLineEval_eq_sum {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ)
    (θ : UnitAddTorus (Fin n)) (z : ℂ) :
    ronkinLineEval P u v θ z =
      ∑ α ∈ P.coeff.support,
        (P.coeff α * (∏ i : Fin n, (fourier 1 (θ i) : ℂ) ^ (α i)) *
          Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ))) *
        Complex.exp ((∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) * z) := by
  classical
  rw [ronkinLineEval, evalLaurent_def, Finsupp.sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : ∏ i : Fin n,
      (Complex.exp ((u i : ℂ) + z * ((v i - u i : ℝ) : ℂ)) * fourier 1 (θ i)) ^ (α i) =
      (∏ i : Fin n, (fourier 1 (θ i) : ℂ) ^ (α i)) *
        Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ)) *
        Complex.exp ((∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) * z) := by
    have h1 : ∀ i : Fin n,
        (Complex.exp ((u i : ℂ) + z * ((v i - u i : ℝ) : ℂ)) * fourier 1 (θ i)) ^ (α i) =
          (fourier 1 (θ i) : ℂ) ^ (α i) *
            Complex.exp ((α i : ℂ) * ((u i : ℂ) + z * ((v i - u i : ℝ) : ℂ))) := by
      intro i
      rw [mul_zpow, ← Complex.exp_int_mul, mul_comm]
    simp_rw [h1, Finset.prod_mul_distrib, ← Complex.exp_sum, mul_assoc, ← Complex.exp_add]
    congr 2
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hprod]
  ring

private lemma ronkinLineEval_ofReal {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ)
    (θ : UnitAddTorus (Fin n)) (t : ℝ) :
    ronkinLineEval P u v θ (t : ℂ) =
      evalLaurent P (torusParam (fun i ↦ Real.exp (((1 - t) • u + t • v) i)) θ) := by
  rw [ronkinLineEval]
  congr 1; ext i
  rw [torusParam_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Complex.ofReal_exp]
  congr 2
  push_cast
  ring

private lemma ronkinLineEval_add_mul_I {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ)
    (θ : UnitAddTorus (Fin n)) (t s : ℝ) :
    ronkinLineEval P u v θ ((t : ℂ) + (s : ℂ) * Complex.I) =
      ronkinLineEval P u v
        (θ + fun i ↦ ((s * (v i - u i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) (t : ℂ) := by
  rw [ronkinLineEval, ronkinLineEval]
  congr 1; ext i
  simp only [Pi.add_apply]
  rw [fourier_one_add, fourier_coe_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(s * (v i - u i) / (2 * Real.pi)) =
      (s : ℂ) * Complex.I * ((v i - u i : ℝ) : ℂ) := by
    push_cast
    field_simp [hpi]
  rw [hexp]
  have hadd : (u i : ℂ) + ((t : ℂ) + (s : ℂ) * Complex.I) * ((v i - u i : ℝ) : ℂ) =
      ((u i : ℂ) + (t : ℂ) * ((v i - u i : ℝ) : ℂ)) +
        (s : ℂ) * Complex.I * ((v i - u i : ℝ) : ℂ) := by ring
  rw [hadd, Complex.exp_add]
  simp only [Complex.ofReal_one]
  ring

private def ronkinLineDeriv {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ)
    (θ : UnitAddTorus (Fin n)) (z : ℂ) : ℂ :=
  ∑ α ∈ P.coeff.support,
    (P.coeff α * (∏ i : Fin n, (fourier 1 (θ i) : ℂ) ^ (α i)) *
      Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ))) *
    (∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) *
    Complex.exp ((∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) * z)

private def ronkinLineDeriv2 {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ)
    (θ : UnitAddTorus (Fin n)) (z : ℂ) : ℂ :=
  ∑ α ∈ P.coeff.support,
    (P.coeff α * (∏ i : Fin n, (fourier 1 (θ i) : ℂ) ^ (α i)) *
      Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ))) *
    (∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) ^ 2 *
    Complex.exp ((∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) * z)

private lemma hasDerivAt_ronkinLineEval {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ)
    (θ : UnitAddTorus (Fin n)) (z : ℂ) :
    HasDerivAt (ronkinLineEval P u v θ) (ronkinLineDeriv P u v θ z) z := by
  have hfun : ronkinLineEval P u v θ = fun w ↦
      ∑ α ∈ P.coeff.support,
        (P.coeff α * (∏ i : Fin n, (fourier 1 (θ i) : ℂ) ^ (α i)) *
          Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ))) *
        Complex.exp ((∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) * w) := by
    ext w; exact ronkinLineEval_eq_sum P u v θ w
  rw [hfun, ronkinLineDeriv]
  refine HasDerivAt.fun_sum fun α _ ↦ ?_
  set C := P.coeff α * (∏ i : Fin n, (fourier 1 (θ i) : ℂ) ^ (α i)) *
    Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ))
  set d := ∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (d * w)) (Complex.exp (d * z) * (d * 1)) z :=
    ((hasDerivAt_id z).const_mul d).cexp
  refine (hd.const_mul C).congr_deriv ?_
  ring

private lemma hasDerivAt_ronkinLineDeriv {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ)
    (θ : UnitAddTorus (Fin n)) (z : ℂ) :
    HasDerivAt (ronkinLineDeriv P u v θ) (ronkinLineDeriv2 P u v θ z) z := by
  have hfun : ronkinLineDeriv P u v θ = fun w ↦
      ∑ α ∈ P.coeff.support,
        (P.coeff α * (∏ i : Fin n, (fourier 1 (θ i) : ℂ) ^ (α i)) *
          Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ))) *
        (∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) *
        Complex.exp ((∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) * w) := rfl
  rw [hfun, ronkinLineDeriv2]
  refine HasDerivAt.fun_sum fun α _ ↦ ?_
  set C := P.coeff α * (∏ i : Fin n, (fourier 1 (θ i) : ℂ) ^ (α i)) *
    Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ))
  set d := ∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (d * w)) (Complex.exp (d * z) * (d * 1)) z :=
    ((hasDerivAt_id z).const_mul d).cexp
  refine (hd.const_mul (C * d)).congr_deriv ?_
  ring

private lemma continuous_ronkinLineEval {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ) :
    Continuous (fun p : UnitAddTorus (Fin n) × ℂ ↦ ronkinLineEval P u v p.1 p.2) := by
  have heq : (fun p : UnitAddTorus (Fin n) × ℂ ↦ ronkinLineEval P u v p.1 p.2) =
      fun p ↦ ∑ α ∈ P.coeff.support,
        (P.coeff α * (∏ i : Fin n, (fourier (α i) (p.1 i) : ℂ)) *
          Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ))) *
        Complex.exp ((∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) * p.2) := by
    ext ⟨θ, z⟩
    rw [ronkinLineEval_eq_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 3
    refine Finset.prod_congr rfl fun i _ ↦ (fourier_zpow_eq (α i) (θ i)).symm
  rw [heq]
  refine continuous_finsetSum _ fun α _ ↦ ?_
  refine ((continuous_const.mul (continuous_finsetProd _ fun i _ ↦
      (fourier (α i)).continuous.comp ((continuous_apply i).comp continuous_fst))).mul
    continuous_const).mul ?_
  exact Complex.continuous_exp.comp (continuous_const.mul continuous_snd)

private lemma continuous_ronkinLineDeriv {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ) :
    Continuous (fun p : UnitAddTorus (Fin n) × ℂ ↦ ronkinLineDeriv P u v p.1 p.2) := by
  have heq : (fun p : UnitAddTorus (Fin n) × ℂ ↦ ronkinLineDeriv P u v p.1 p.2) =
      fun p ↦ ∑ α ∈ P.coeff.support,
        (P.coeff α * (∏ i : Fin n, (fourier (α i) (p.1 i) : ℂ)) *
          Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ))) *
        (∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) *
        Complex.exp ((∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) * p.2) := by
    ext ⟨θ, z⟩
    rw [ronkinLineDeriv]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 4
    refine Finset.prod_congr rfl fun i _ ↦ (fourier_zpow_eq (α i) (θ i)).symm
  rw [heq]
  refine continuous_finsetSum _ fun α _ ↦ ?_
  refine (((continuous_const.mul (continuous_finsetProd _ fun i _ ↦
      (fourier (α i)).continuous.comp ((continuous_apply i).comp continuous_fst))).mul
    continuous_const).mul continuous_const).mul ?_
  exact Complex.continuous_exp.comp (continuous_const.mul continuous_snd)

private lemma continuous_ronkinLineDeriv2 {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ) :
    Continuous (fun p : UnitAddTorus (Fin n) × ℂ ↦ ronkinLineDeriv2 P u v p.1 p.2) := by
  have heq : (fun p : UnitAddTorus (Fin n) × ℂ ↦ ronkinLineDeriv2 P u v p.1 p.2) =
      fun p ↦ ∑ α ∈ P.coeff.support,
        (P.coeff α * (∏ i : Fin n, (fourier (α i) (p.1 i) : ℂ)) *
          Complex.exp (∑ i : Fin n, (α i : ℂ) * (u i : ℂ))) *
        (∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) ^ 2 *
        Complex.exp ((∑ i : Fin n, (α i : ℂ) * ((v i - u i : ℝ) : ℂ)) * p.2) := by
    ext ⟨θ, z⟩
    rw [ronkinLineDeriv2]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 4
    refine Finset.prod_congr rfl fun i _ ↦ (fourier_zpow_eq (α i) (θ i)).symm
  rw [heq]
  refine continuous_finsetSum _ fun α _ ↦ ?_
  refine (((continuous_const.mul (continuous_finsetProd _ fun i _ ↦
      (fourier (α i)).continuous.comp ((continuous_apply i).comp continuous_fst))).mul
    continuous_const).mul continuous_const).mul ?_
  exact Complex.continuous_exp.comp (continuous_const.mul continuous_snd)

/-- Pointwise first directional derivative of
$x \mapsto \frac{1}{2}\log(|f(z_0 + x \cdot d)|^2 + \varepsilon^2)$ for any complex-differentiable
$f$ with derivative $f'$. -/
private lemma hasDerivAt_regLog_line {f f' : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε) (z₀ d : ℂ)
    (hf : ∀ z, HasDerivAt f (f' z) z) (x : ℝ) :
    let w := f (z₀ + (x : ℂ) * d)
    let w' := f' (z₀ + (x : ℂ) * d)
    HasDerivAt
      (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (f (z₀ + (y : ℂ) * d)) + ε ^ 2))
      ((conj w * (d * w')).re / (Complex.normSq w + ε ^ 2)) x := by
  intro w w'
  have hz : HasDerivAt (fun y : ℝ ↦ z₀ + (y : ℂ) * d) d x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [one_mul] using (h1.mul_const d).const_add z₀
  have hfz := ((hf (z₀ + (x : ℂ) * d)).scomp x hz).congr_deriv (smul_eq_mul d w')
  have hre : HasDerivAt (fun y : ℝ ↦ (f (z₀ + (y : ℂ) * d)).re) (d * w').re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hfz
  have him : HasDerivAt (fun y : ℝ ↦ (f (z₀ + (y : ℂ) * d)).im) (d * w').im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hfz
  have hns : HasDerivAt (fun y : ℝ ↦ Complex.normSq (f (z₀ + (y : ℂ) * d)) + ε ^ 2)
      (2 * (conj w * (d * w')).re) x := by
    have hsq : HasDerivAt
        (fun y : ℝ ↦ (f (z₀ + (y : ℂ) * d)).re ^ 2 + (f (z₀ + (y : ℂ) * d)).im ^ 2 + ε ^ 2)
        ((2 * w.re ^ 1 * (d * w').re + 2 * w.im ^ 1 * (d * w').im) + 0) x :=
      (((hre.pow 2).add (him.pow 2)).add (hasDerivAt_const x (ε ^ 2)))
    have hfun : (fun y : ℝ ↦ (f (z₀ + (y : ℂ) * d)).re ^ 2 + (f (z₀ + (y : ℂ) * d)).im ^ 2 + ε ^ 2)
        = fun y : ℝ ↦ Complex.normSq (f (z₀ + (y : ℂ) * d)) + ε ^ 2 := by
      ext y; simp [Complex.normSq_apply, sq]
    rw [hfun] at hsq
    refine hsq.congr_deriv ?_
    simp [Complex.mul_re]
    ring
  have hD_pos : 0 < Complex.normSq w + ε ^ 2 := by
    have := Complex.normSq_nonneg w
    positivity
  have hlog := (Real.hasDerivAt_log hD_pos.ne').comp x hns
  refine (hlog.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  field_simp [hD_pos.ne']

private lemma hasDerivAt_regLog_line_deriv {f f' f'' : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε) (z₀ d : ℂ)
    (hf : ∀ z, HasDerivAt f (f' z) z) (hf' : ∀ z, HasDerivAt f' (f'' z) z) (x : ℝ) :
    let w := f (z₀ + (x : ℂ) * d)
    let w' := f' (z₀ + (x : ℂ) * d)
    let w'' := f'' (z₀ + (x : ℂ) * d)
    let D := Complex.normSq w + ε ^ 2
    HasDerivAt
      (fun y : ℝ ↦
        (conj (f (z₀ + (y : ℂ) * d)) * (d * f' (z₀ + (y : ℂ) * d))).re /
          (Complex.normSq (f (z₀ + (y : ℂ) * d)) + ε ^ 2))
      (((Complex.normSq (d * w') + (conj w * (d * (d * w''))).re) * D -
          2 * ((conj w * (d * w')).re) ^ 2) / D ^ 2) x := by
  intro w w' w'' D
  have hz : HasDerivAt (fun y : ℝ ↦ z₀ + (y : ℂ) * d) d x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [one_mul] using (h1.mul_const d).const_add z₀
  have hfz := ((hf (z₀ + (x : ℂ) * d)).scomp x hz).congr_deriv (smul_eq_mul d w')
  have hf'z := ((hf' (z₀ + (x : ℂ) * d)).scomp x hz).congr_deriv (smul_eq_mul d w'')
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hfz
  have hnum : HasDerivAt
      (fun y : ℝ ↦ (conj (f (z₀ + (y : ℂ) * d)) * (d * f' (z₀ + (y : ℂ) * d))).re)
      (Complex.normSq (d * w') + (conj w * (d * (d * w''))).re) x := by
    have hmul := hconj.mul (hf'z.const_mul d)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hmul
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.add_re]
    congr 1
    change (conj (d * w') * (d * w')).re = Complex.normSq (d * w')
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hden : HasDerivAt (fun y : ℝ ↦ Complex.normSq (f (z₀ + (y : ℂ) * d)) + ε ^ 2)
      (2 * (conj w * (d * w')).re) x := by
    have hre : HasDerivAt (fun y : ℝ ↦ (f (z₀ + (y : ℂ) * d)).re) (d * w').re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hfz
    have him : HasDerivAt (fun y : ℝ ↦ (f (z₀ + (y : ℂ) * d)).im) (d * w').im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hfz
    have hsq : HasDerivAt
        (fun y : ℝ ↦ (f (z₀ + (y : ℂ) * d)).re ^ 2 + (f (z₀ + (y : ℂ) * d)).im ^ 2 + ε ^ 2)
        ((2 * w.re ^ 1 * (d * w').re + 2 * w.im ^ 1 * (d * w').im) + 0) x :=
      (((hre.pow 2).add (him.pow 2)).add (hasDerivAt_const x (ε ^ 2)))
    have hfun : (fun y : ℝ ↦ (f (z₀ + (y : ℂ) * d)).re ^ 2 + (f (z₀ + (y : ℂ) * d)).im ^ 2 + ε ^ 2)
        = fun y : ℝ ↦ Complex.normSq (f (z₀ + (y : ℂ) * d)) + ε ^ 2 := by
      ext y; simp [Complex.normSq_apply, sq]
    rw [hfun] at hsq
    refine hsq.congr_deriv ?_
    simp [Complex.mul_re]
    ring
  have hD_pos : 0 < D := by
    have := Complex.normSq_nonneg w
    dsimp only [D]
    positivity
  refine (hnum.div hden hD_pos.ne').congr_deriv ?_
  ring

private lemma measurePreserving_add_right_torus {n : ℕ} (c : UnitAddTorus (Fin n)) :
    MeasurePreserving (fun θ : UnitAddTorus (Fin n) ↦ θ + c) volume volume := by
  have hvol : (volume : Measure (UnitAddTorus (Fin n))) =
      Measure.pi fun _ : Fin n ↦ (volume : Measure UnitAddCircle) := rfl
  rw [hvol]
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin n ↦ (volume : Measure UnitAddCircle))
    (fun _ : Fin n ↦ (volume : Measure UnitAddCircle))
    fun i ↦ MeasureTheory.measurePreserving_add_right (volume : Measure UnitAddCircle) (c i)

private def regLogΦ₁ {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ) (ε : ℝ) (d : ℂ)
    (θ : UnitAddTorus (Fin n)) (z : ℂ) : ℝ :=
  (conj (ronkinLineEval P u v θ z) * (d * ronkinLineDeriv P u v θ z)).re /
    (Complex.normSq (ronkinLineEval P u v θ z) + ε ^ 2)

private def regLogΦ₂ {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ) (ε : ℝ) (d : ℂ)
    (θ : UnitAddTorus (Fin n)) (z : ℂ) : ℝ :=
  ((Complex.normSq (d * ronkinLineDeriv P u v θ z) +
      (conj (ronkinLineEval P u v θ z) * (d * (d * ronkinLineDeriv2 P u v θ z))).re) *
    (Complex.normSq (ronkinLineEval P u v θ z) + ε ^ 2) -
    2 * ((conj (ronkinLineEval P u v θ z) * (d * ronkinLineDeriv P u v θ z)).re) ^ 2) /
    (Complex.normSq (ronkinLineEval P u v θ z) + ε ^ 2) ^ 2

private lemma convexOn_regRonkinLine {n : ℕ} (P : LaurentPoly n) (u v : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦
      ∫ θ : UnitAddTorus (Fin n),
        (1 / 2 : ℝ) * Real.log (Complex.normSq (ronkinLineEval P u v θ (t : ℂ)) + ε ^ 2)) := by
  let g : ℝ → ℝ := fun t ↦
    ∫ θ : UnitAddTorus (Fin n),
      (1 / 2 : ℝ) * Real.log (Complex.normSq (ronkinLineEval P u v θ (t : ℂ)) + ε ^ 2)
  let G : ℝ → ℝ → ℝ := fun t s ↦
    ∫ θ : UnitAddTorus (Fin n),
      (1 / 2 : ℝ) * Real.log
        (Complex.normSq (ronkinLineEval P u v θ ((t : ℂ) + (s : ℂ) * Complex.I)) + ε ^ 2)
  have hD_pos : ∀ θ z, 0 < Complex.normSq (ronkinLineEval P u v θ z) + ε ^ 2 := fun θ z ↦ by
    have := Complex.normSq_nonneg (ronkinLineEval P u v θ z); positivity
  have hΦ₁_cont : ∀ d : ℂ,
      Continuous (fun p : UnitAddTorus (Fin n) × ℂ ↦ regLogΦ₁ P u v ε d p.1 p.2) := by
    intro d
    refine Continuous.div ?_ ?_ (fun p ↦ (hD_pos p.1 p.2).ne')
    · exact Complex.continuous_re.comp
        ((Complex.continuous_conj.comp (continuous_ronkinLineEval P u v)).mul
          (continuous_const.mul (continuous_ronkinLineDeriv P u v)))
    · exact (Complex.continuous_normSq.comp
        (continuous_ronkinLineEval P u v)).add continuous_const
  have hΦ₂_cont : ∀ d : ℂ,
      Continuous (fun p : UnitAddTorus (Fin n) × ℂ ↦ regLogΦ₂ P u v ε d p.1 p.2) := by
    intro d
    have hE := continuous_ronkinLineEval P u v
    have hD1 := continuous_ronkinLineDeriv P u v
    have hD2 := continuous_ronkinLineDeriv2 P u v
    have hDen : Continuous (fun p : UnitAddTorus (Fin n) × ℂ ↦
        Complex.normSq (ronkinLineEval P u v p.1 p.2) + ε ^ 2) :=
      (Complex.continuous_normSq.comp hE).add continuous_const
    refine Continuous.div ?_ (hDen.pow 2) (fun p ↦ pow_ne_zero 2 (hD_pos p.1 p.2).ne')
    have h1 : Continuous (fun p : UnitAddTorus (Fin n) × ℂ ↦
        Complex.normSq (d * ronkinLineDeriv P u v p.1 p.2) +
          (conj (ronkinLineEval P u v p.1 p.2) *
            (d * (d * ronkinLineDeriv2 P u v p.1 p.2))).re) :=
      (Complex.continuous_normSq.comp (continuous_const.mul hD1)).add
        (Complex.continuous_re.comp
          ((Complex.continuous_conj.comp hE).mul
            (continuous_const.mul (continuous_const.mul hD2))))
    have h2 : Continuous (fun p : UnitAddTorus (Fin n) × ℂ ↦
        2 * ((conj (ronkinLineEval P u v p.1 p.2) *
          (d * ronkinLineDeriv P u v p.1 p.2)).re) ^ 2) :=
      continuous_const.mul
        ((Complex.continuous_re.comp
          ((Complex.continuous_conj.comp hE).mul (continuous_const.mul hD1))).pow 2)
    exact (h1.mul hDen).sub h2
  have hdiff_line : ∀ (z₀ d : ℂ) (x₀ : ℝ),
      HasDerivAt
        (fun x : ℝ ↦ ∫ θ : UnitAddTorus (Fin n),
          (1 / 2 : ℝ) * Real.log
            (Complex.normSq (ronkinLineEval P u v θ (z₀ + (x : ℂ) * d)) + ε ^ 2))
        (∫ θ : UnitAddTorus (Fin n), regLogΦ₁ P u v ε d θ (z₀ + (x₀ : ℂ) * d)) x₀ ∧
      HasDerivAt
        (fun x : ℝ ↦ ∫ θ : UnitAddTorus (Fin n), regLogΦ₁ P u v ε d θ (z₀ + (x : ℂ) * d))
        (∫ θ : UnitAddTorus (Fin n), regLogΦ₂ P u v ε d θ (z₀ + (x₀ : ℂ) * d)) x₀ := by
    intro z₀ d x₀
    let K : Set (UnitAddTorus (Fin n) × ℝ) := Set.univ ×ˢ Set.Icc (x₀ - 1) (x₀ + 1)
    have hK_comp : IsCompact K := isCompact_univ.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(0, x₀), trivial, by linarith, by linarith⟩
    have hmap_cont : Continuous
        (fun p : UnitAddTorus (Fin n) × ℝ ↦ (p.1, z₀ + (p.2 : ℂ) * d)) :=
      continuous_fst.prodMk
        (continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    obtain ⟨p₁, _, hp₁⟩ := hK_comp.exists_isMaxOn hK_ne
      ((continuous_norm.comp ((hΦ₁_cont d).comp hmap_cont)).continuousOn)
    obtain ⟨p₂, _, hp₂⟩ := hK_comp.exists_isMaxOn hK_ne
      ((continuous_norm.comp ((hΦ₂_cont d).comp hmap_cont)).continuousOn)
    have hp₁_le : ∀ θ x, x ∈ Set.Icc (x₀ - 1) (x₀ + 1) →
        ‖regLogΦ₁ P u v ε d θ (z₀ + (x : ℂ) * d)‖ ≤
          ‖regLogΦ₁ P u v ε d p₁.1 (z₀ + (p₁.2 : ℂ) * d)‖ :=
      fun θ x hx ↦ @hp₁ (θ, x) ⟨trivial, hx⟩
    have hp₂_le : ∀ θ x, x ∈ Set.Icc (x₀ - 1) (x₀ + 1) →
        ‖regLogΦ₂ P u v ε d θ (z₀ + (x : ℂ) * d)‖ ≤
          ‖regLogΦ₂ P u v ε d p₂.1 (z₀ + (p₂.2 : ℂ) * d)‖ :=
      fun θ x hx ↦ @hp₂ (θ, x) ⟨trivial, hx⟩
    have hball_sub : ∀ x ∈ Metric.ball x₀ 1, x ∈ Set.Icc (x₀ - 1) (x₀ + 1) := by
      intro x hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact ⟨by linarith, by linarith⟩
    constructor
    · refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun (x : ℝ) θ ↦ (1 / 2 : ℝ) * Real.log
          (Complex.normSq (ronkinLineEval P u v θ (z₀ + (x : ℂ) * d)) + ε ^ 2))
        (F' := fun (x : ℝ) θ ↦ regLogΦ₁ P u v ε d θ (z₀ + (x : ℂ) * d))
        (s := Metric.ball x₀ 1)
        (bound := fun _ ↦ ‖regLogΦ₁ P u v ε d p₁.1 (z₀ + (p₁.2 : ℂ) * d)‖)
        (Metric.ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        have hc : Continuous (fun θ : UnitAddTorus (Fin n) ↦
            (1 / 2 : ℝ) * Real.log
              (Complex.normSq (ronkinLineEval P u v θ (z₀ + (x : ℂ) * d)) + ε ^ 2)) :=
          continuous_const.mul (Continuous.log
            ((Complex.continuous_normSq.comp
              ((continuous_ronkinLineEval P u v).comp (continuous_id.prodMk continuous_const))).add
              continuous_const)
            (fun θ ↦ (hD_pos θ _).ne'))
        exact hc.aestronglyMeasurable
      · have hc : Continuous (fun θ : UnitAddTorus (Fin n) ↦
            (1 / 2 : ℝ) * Real.log
              (Complex.normSq (ronkinLineEval P u v θ (z₀ + (x₀ : ℂ) * d)) + ε ^ 2)) :=
          continuous_const.mul (Continuous.log
            ((Complex.continuous_normSq.comp
              ((continuous_ronkinLineEval P u v).comp (continuous_id.prodMk continuous_const))).add
              continuous_const)
            (fun θ ↦ (hD_pos θ _).ne'))
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact ((hΦ₁_cont d).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun θ x hx ↦ hp₁_le θ x (hball_sub x hx)
      · refine Filter.Eventually.of_forall fun θ x _ ↦
          hasDerivAt_regLog_line hε z₀ d (hasDerivAt_ronkinLineEval P u v θ) x
    · refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun (x : ℝ) θ ↦ regLogΦ₁ P u v ε d θ (z₀ + (x : ℂ) * d))
        (F' := fun (x : ℝ) θ ↦ regLogΦ₂ P u v ε d θ (z₀ + (x : ℂ) * d))
        (s := Metric.ball x₀ 1)
        (bound := fun _ ↦ ‖regLogΦ₂ P u v ε d p₂.1 (z₀ + (p₂.2 : ℂ) * d)‖)
        (Metric.ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        exact ((hΦ₁_cont d).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      · exact ((hΦ₁_cont d).comp
          (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact ((hΦ₂_cont d).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun θ x hx ↦ hp₂_le θ x (hball_sub x hx)
      · refine Filter.Eventually.of_forall fun θ x _ ↦
          hasDerivAt_regLog_line_deriv hε z₀ d (hasDerivAt_ronkinLineEval P u v θ)
            (hasDerivAt_ronkinLineDeriv P u v θ) x
  have hG_const : ∀ t s : ℝ, G t s = g t := by
    intro t s
    dsimp only [G, g]
    let c : UnitAddTorus (Fin n) :=
      fun i ↦ ((s * (v i - u i) / (2 * Real.pi) : ℝ) : UnitAddCircle)
    have hmp : MeasurePreserving (⇑(MeasurableEquiv.addRight c)) volume volume :=
      measurePreserving_add_right_torus c
    rw [← hmp.integral_comp' (g := fun θ ↦
      (1 / 2 : ℝ) * Real.log (Complex.normSq (ronkinLineEval P u v θ (t : ℂ)) + ε ^ 2))]
    congr 1; ext θ
    rw [MeasurableEquiv.coe_addRight, ronkinLineEval_add_mul_I]
  have hg_d1 : ∀ t : ℝ,
      HasDerivAt g (∫ θ : UnitAddTorus (Fin n), regLogΦ₁ P u v ε 1 θ (t : ℂ)) t := by
    intro t
    have h := (hdiff_line 0 1 t).1
    simpa [g] using h
  have hg_d2 : ∀ t : ℝ,
      HasDerivAt (deriv g) (∫ θ : UnitAddTorus (Fin n), regLogΦ₂ P u v ε 1 θ (t : ℂ)) t := by
    intro t
    have hder : deriv g =
        fun x : ℝ ↦ ∫ θ : UnitAddTorus (Fin n), regLogΦ₁ P u v ε 1 θ (x : ℂ) := by
      ext x; exact (hg_d1 x).deriv
    rw [hder]
    have h := (hdiff_line 0 1 t).2
    simpa using h
  have hGs_d2 : ∀ t : ℝ,
      (∫ θ : UnitAddTorus (Fin n), regLogΦ₂ P u v ε Complex.I θ (t : ℂ)) = 0 := by
    intro t
    have h1 : ∀ s : ℝ,
        HasDerivAt (fun s' : ℝ ↦ G t s')
          (∫ θ : UnitAddTorus (Fin n),
            regLogΦ₁ P u v ε Complex.I θ ((t : ℂ) + (s : ℂ) * Complex.I)) s :=
      fun s ↦ (hdiff_line (t : ℂ) Complex.I s).1
    have hconst_fun : (fun s : ℝ ↦ G t s) = fun _ ↦ g t := funext (hG_const t)
    have hzero1 : ∀ s : ℝ,
        (∫ θ : UnitAddTorus (Fin n),
          regLogΦ₁ P u v ε Complex.I θ ((t : ℂ) + (s : ℂ) * Complex.I)) = 0 := by
      intro s
      have ha := h1 s
      rw [hconst_fun] at ha
      exact ha.unique (hasDerivAt_const s (g t))
    have h2 := (hdiff_line (t : ℂ) Complex.I 0).2
    have hzero_fun : (fun s : ℝ ↦
        ∫ θ : UnitAddTorus (Fin n),
          regLogΦ₁ P u v ε Complex.I θ ((t : ℂ) + (s : ℂ) * Complex.I)) = fun _ ↦ 0 :=
      funext hzero1
    rw [hzero_fun] at h2
    have hu := h2.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa using hu
  refine convexOn_of_deriv2_nonneg' convex_univ
    (fun t _ ↦ (hg_d1 t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ (hg_d2 t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
  change 0 ≤ deriv (deriv g) t
  rw [(hg_d2 t).deriv]
  have hadd : (∫ θ : UnitAddTorus (Fin n), regLogΦ₂ P u v ε 1 θ (t : ℂ)) =
      (∫ θ : UnitAddTorus (Fin n), regLogΦ₂ P u v ε 1 θ (t : ℂ)) +
        (∫ θ : UnitAddTorus (Fin n), regLogΦ₂ P u v ε Complex.I θ (t : ℂ)) := by
    rw [hGs_d2 t, add_zero]
  have hint1 : Integrable (fun θ : UnitAddTorus (Fin n) ↦ regLogΦ₂ P u v ε 1 θ (t : ℂ)) volume :=
    ((hΦ₂_cont 1).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintI :
      Integrable (fun θ : UnitAddTorus (Fin n) ↦ regLogΦ₂ P u v ε Complex.I θ (t : ℂ)) volume :=
    ((hΦ₂_cont Complex.I).comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hadd, ← MeasureTheory.integral_add hint1 hintI]
  refine integral_nonneg fun θ ↦ ?_
  dsimp only [regLogΦ₂]
  set w := ronkinLineEval P u v θ (t : ℂ)
  set w' := ronkinLineDeriv P u v θ (t : ℂ)
  set w'' := ronkinLineDeriv2 P u v θ (t : ℂ)
  set D := Complex.normSq w + ε ^ 2
  have hsum_eq :
      ((Complex.normSq (1 * w') + (conj w * (1 * (1 * w''))).re) * D -
          2 * ((conj w * (1 * w')).re) ^ 2) / D ^ 2 +
      ((Complex.normSq (Complex.I * w') +
          (conj w * (Complex.I * (Complex.I * w''))).re) * D -
          2 * ((conj w * (Complex.I * w')).re) ^ 2) / D ^ 2 =
      2 * ε ^ 2 * Complex.normSq w' / D ^ 2 := by
    have hI1 : Complex.normSq (Complex.I * w') = Complex.normSq w' := by
      rw [map_mul, Complex.normSq_I, one_mul]
    have hI2 : (conj w * (Complex.I * (Complex.I * w''))).re = -(conj w * w'').re := by
      have : conj w * (Complex.I * (Complex.I * w'')) = -(conj w * w'') := by
        rw [← mul_assoc, ← mul_assoc]; ring_nf; simp [Complex.I_sq]
      rw [this, Complex.neg_re]
    have hI3 : (conj w * (Complex.I * w')).re = -(conj w * w').im := by
      have : conj w * (Complex.I * w') = (conj w * w') * Complex.I := by ring
      rw [this, Complex.mul_I_re]
    have hns_prod : ((conj w * w').re) ^ 2 + ((conj w * w').im) ^ 2 =
        Complex.normSq w * Complex.normSq w' := by
      have h1 : ((conj w * w').re) ^ 2 + ((conj w * w').im) ^ 2 =
          Complex.normSq (conj w * w') := by
        rw [Complex.normSq_apply, sq, sq]
      rw [h1, map_mul, Complex.normSq_conj]
    simp only [one_mul, hI1, hI2, hI3]
    rw [← add_div]
    congr 1
    dsimp only [D]
    linear_combination -2 * hns_prod
  rw [hsum_eq]
  have h1 := Complex.normSq_nonneg w'
  positivity

/-- **Convexity of the Ronkin function**: for any nonzero Laurent polynomial $P$, the Ronkin
function $u \mapsto \mathrm{m}_{(e^{u_1}, \dots, e^{u_n})}(P)$ is convex on $\mathbb{R}^n$. -/
theorem convexOn_ronkinFunction {n : ℕ} {P : LaurentPoly n} (hP : P ≠ 0) :
    ConvexOn ℝ Set.univ (ronkinFunction P) := by
  refine ⟨convex_univ, fun u _ v _ c d hc hd hcd ↦ ?_⟩
  have hlim : ∀ t : ℝ, Filter.Tendsto
      (fun k : ℕ ↦ ∫ θ : UnitAddTorus (Fin n),
        (1 / 2 : ℝ) * Real.log
          (Complex.normSq (ronkinLineEval P u v θ (t : ℂ)) + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2))
      Filter.atTop (nhds (ronkinFunction P ((1 - t) • u + t • v))) := by
    intro t
    let at_ : Fin n → ℝ := fun i ↦ Real.exp (((1 - t) • u + t • v) i)
    have hat : ∀ i, 0 < at_ i := fun i ↦ Real.exp_pos _
    rw [ronkinFunction_def, generalizedMahlerMeasure_def]
    let M : ℝ := torusRadius at_ P
    let C : ℝ := |(1 / 2 : ℝ) * Real.log (M ^ 2 + 1)|
    let bound : UnitAddTorus (Fin n) → ℝ := fun θ ↦
      ‖Real.log ‖evalLaurent P (torusParam at_ θ)‖‖ + C
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · intro k
      have hk_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hc' : Continuous (fun θ : UnitAddTorus (Fin n) ↦
          (1 / 2 : ℝ) * Real.log
            (Complex.normSq (ronkinLineEval P u v θ (t : ℂ)) + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2)) :=
        continuous_const.mul (Continuous.log
          ((Complex.continuous_normSq.comp
            ((continuous_ronkinLineEval P u v).comp (continuous_id.prodMk continuous_const))).add
            continuous_const)
          (fun θ ↦ by
            have := Complex.normSq_nonneg (ronkinLineEval P u v θ (t : ℂ)); positivity))
      exact hc'.aestronglyMeasurable
    · exact (integrable_log_norm_evalLaurent hat hP).norm.add (integrable_const C)
    · intro k
      filter_upwards [compl_mem_ae_iff.mpr (volume_evalLaurent_eq_zero hat hP)] with θ hθ
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hθ
      rw [ronkinLineEval_ofReal, Complex.normSq_eq_norm_sq]
      set r := ‖evalLaurent P (torusParam at_ θ)‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hθ
      have hr_le : r ≤ M := norm_le_torusRadius hat P ((mem_torusImage_iff at_ P _).mpr ⟨θ, rfl⟩)
      have hε_pos : (0 : ℝ) < (1 / (k + 1 : ℝ)) ^ 2 := by positivity
      have hε_le : ((1 : ℝ) / (k + 1 : ℝ)) ^ 2 ≤ 1 := by
        have h1 : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity)
        have h0 : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
        nlinarith
      have hlo : Real.log r ≤ (1 / 2 : ℝ) * Real.log (r ^ 2 + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2) := by
        have hle : r ^ 2 ≤ r ^ 2 + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2 := by linarith
        have h1 := Real.log_le_log (sq_pos_of_pos hr_pos) hle
        rw [Real.log_pow] at h1
        push_cast at h1
        linarith
      have hhi : (1 / 2 : ℝ) * Real.log (r ^ 2 + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2) ≤
          (1 / 2 : ℝ) * Real.log (M ^ 2 + 1) := by
        have hle : r ^ 2 + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2 ≤ M ^ 2 + 1 := by nlinarith
        have h1 := Real.log_le_log (by positivity) hle
        linarith
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [bound, C]
      rw [Real.norm_eq_abs]
      constructor
      · have : -|Real.log r| ≤ Real.log r := neg_abs_le _
        have : 0 ≤ |(1 / 2 : ℝ) * Real.log (M ^ 2 + 1)| := abs_nonneg _
        linarith
      · have : (1 / 2 : ℝ) * Real.log (M ^ 2 + 1) ≤ |(1 / 2 : ℝ) * Real.log (M ^ 2 + 1)| :=
          le_abs_self _
        have : 0 ≤ |Real.log r| := abs_nonneg _
        linarith
    · filter_upwards [compl_mem_ae_iff.mpr (volume_evalLaurent_eq_zero hat hP)] with θ hθ
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hθ
      simp_rw [ronkinLineEval_ofReal, Complex.normSq_eq_norm_sq]
      set r := ‖evalLaurent P (torusParam at_ θ)‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hθ
      have hsq : Filter.Tendsto (fun k : ℕ ↦ r ^ 2 + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2)
          Filter.atTop (nhds (r ^ 2)) := by
        have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add (hinv.pow 2)
      have hlog := ((Real.continuousAt_log (sq_pos_of_pos hr_pos).ne').tendsto.comp hsq).const_mul
        (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * Real.log (r ^ 2) = Real.log r := by
        rw [Real.log_pow]; push_cast; ring
      rwa [hval] at hlog
  have hconv : ∀ k : ℕ,
      (∫ θ : UnitAddTorus (Fin n),
        (1 / 2 : ℝ) * Real.log
          (Complex.normSq (ronkinLineEval P u v θ (d : ℂ)) + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2)) ≤
      c * (∫ θ : UnitAddTorus (Fin n),
        (1 / 2 : ℝ) * Real.log
          (Complex.normSq (ronkinLineEval P u v θ (0 : ℂ)) + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2)) +
      d * (∫ θ : UnitAddTorus (Fin n),
        (1 / 2 : ℝ) * Real.log
          (Complex.normSq (ronkinLineEval P u v θ (1 : ℂ)) + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2)) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have h := (convexOn_regRonkinLine P u v hk_pos).2 (Set.mem_univ 0) (Set.mem_univ 1) hc hd hcd
    simpa [smul_eq_mul] using h
  have h0 : (1 - (0 : ℝ)) • u + (0 : ℝ) • v = u := by simp
  have h1 : (1 - (1 : ℝ)) • u + (1 : ℝ) • v = v := by simp
  have hd_eq : (1 - d) • u + d • v = c • u + d • v := by
    have : 1 - d = c := by linarith
    rw [this]
  have hlim_d := hlim d
  rw [hd_eq] at hlim_d
  have hlim_rhs : Filter.Tendsto
      (fun k : ℕ ↦
        c * (∫ θ : UnitAddTorus (Fin n),
          (1 / 2 : ℝ) * Real.log
            (Complex.normSq (ronkinLineEval P u v θ (0 : ℂ)) + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2)) +
        d * (∫ θ : UnitAddTorus (Fin n),
          (1 / 2 : ℝ) * Real.log
            (Complex.normSq (ronkinLineEval P u v θ (1 : ℂ)) + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2)))
      Filter.atTop (nhds (c * ronkinFunction P u + d * ronkinFunction P v)) := by
    have h0' := hlim 0; rw [h0] at h0'
    have h1' := hlim 1; rw [h1] at h1'
    exact (h0'.const_mul c).add (h1'.const_mul d)
  exact le_of_tendsto_of_tendsto hlim_d hlim_rhs (Filter.Eventually.of_forall hconv)

end Papers.arxiv_2308_04601
