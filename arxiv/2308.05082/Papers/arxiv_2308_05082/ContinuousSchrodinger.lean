module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.ContinuousAction
public import Papers.arxiv_2308_05082.ContinuousSymmetricCriticality

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Continuous Nonlinear Schrödinger Variational Principle

This module formalizes Example `ex:SE` (`VariationalPrinciples.tex` lines 84–121,
`eq:SELagrangian`, `eq:SE`, `eq:SERealL`, `eq:SEReal`): the real two-component variational
formulation `schrodingerBoxLagrangian`, equivalence with `schrodingerContLagrangian` and the
complex nonlinear Schrödinger PDE, full equivalence with `IsBoxActionStationary`, and the
erratum witness `schrodingerPrintedLagrangian_not_real` for the missing imaginary unit `i` in the
printed complex Lagrangian density.

## Main declarations

* `Papers.arxiv_2308_05082.schrodingerBoxLagrangian`: real two-component Schrödinger Lagrangian.
* `Papers.arxiv_2308_05082.schrodingerBoxLagrangian_eq_schrodingerContLagrangian`,
  `Papers.arxiv_2308_05082.schrodingerRealPDE_iff_complexSE`: identification with the complex
  Schrödinger Lagrangian and PDE under `Ψ = φ + i p`.
* `Papers.arxiv_2308_05082.isBoxActionStationary_schrodingerReal_iff`: continuous Hamilton's
  principle equivalence on `Fin 2 → ℝ`.
* `Papers.arxiv_2308_05082.schrodingerPrintedLagrangian_not_real`: counterexample showing the
  printed formula in `eq:SELagrangian` is non-real (`-i`).

## Source correspondence

* `VariationalPrinciples.tex`: `ex:SE` (`eq:SELagrangian`, `eq:SE`, `eq:SERealL`, `eq:SEReal`,
  lines 84–121).

## Formalization Notes

* `VariationalPrinciples.tex` `eq:SELagrangian` omits the factor `i` in
  `- (ħ / 2) (\bar{Ψ} Ψ_t - Ψ \bar{Ψ}_t)` (`schrodingerPrintedLagrangian_not_real`).
-/

@[expose] public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology Interval ContDiff InnerProductSpace

namespace Papers.arxiv_2308_05082

/-! ### Schrödinger Equation (`ex:SE`, `eq:SELagrangian`, `eq:SE`, `eq:SERealL`, `eq:SEReal`) -/

section SchrodingerExample

/-- Real-valued Schrödinger Lagrangian density on `u = (φ, p) ∈ ℝ × ℝ`:
`L(u, u_t, u_x) = ħ (p φ_t - φ p_t) - (φ_x^2 + p_x^2) - V(φ^2 + p^2)`. -/
noncomputable def schrodingerBoxLagrangian (hbar : ℝ) (V : ℝ → ℝ) :
    (Fin 2 → ℝ) → (ℝ × ℝ) → (Fin 2 → ℝ × ℝ) → ℝ :=
  fun _ u g ↦ hbar * (u.2 * (g 0).1 - u.1 * (g 0).2) - ((g 1).1 ^ 2 + (g 1).2 ^ 2) -
    V (u.1 ^ 2 + u.2 ^ 2)

theorem schrodingerBoxLagrangian_def (hbar : ℝ) (V : ℝ → ℝ) (x : Fin 2 → ℝ) (u : ℝ × ℝ)
    (g : Fin 2 → ℝ × ℝ) :
    schrodingerBoxLagrangian hbar V x u g =
      hbar * (u.2 * (g 0).1 - u.1 * (g 0).2) - ((g 1).1 ^ 2 + (g 1).2 ^ 2) -
        V (u.1 ^ 2 + u.2 ^ 2) := rfl

/-- Under `Ψ = φ + i p`, the real Schrödinger Lagrangian `schrodingerBoxLagrangian` equals the
real-valued complex Schrödinger Lagrangian `schrodingerContLagrangian` identically. -/
theorem schrodingerBoxLagrangian_eq_schrodingerContLagrangian (hbar : ℝ) (V : ℝ → ℝ)
    (x : Fin 2 → ℝ) (Ψ Ψt Ψx : ℂ) :
    schrodingerBoxLagrangian hbar V x (Ψ.re, Ψ.im)
        (Fin.cases (Ψt.re, Ψt.im) fun _ ↦ (Ψx.re, Ψx.im)) =
      schrodingerContLagrangian hbar V Ψ Ψt Ψx := by
  rw [schrodingerBoxLagrangian_def, schrodingerContLagrangian_def]
  have h1 : ((Complex.I * (hbar : ℂ) / 2) *
      (starRingEnd ℂ Ψ * Ψt - Ψ * starRingEnd ℂ Ψt)).re =
      hbar * (Ψ.im * Ψt.re - Ψ.re * Ψt.im) := by
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : ‖Ψx‖ ^ 2 = Ψx.re ^ 2 + Ψx.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h3 : ‖Ψ‖ ^ 2 = Ψ.re ^ 2 + Ψ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, h2, h3]
  rfl

/-- Algebraic equivalence between the real two-component Schrödinger system
`ħ (-p_t, φ_t) = (-φ_{xx} + V'(φ^2 + p^2) φ, -p_{xx} + V'(φ^2 + p^2) p)`
and the complex nonlinear Schrödinger equation
`i ħ Ψ_t = (-Ψ_{xx} + V'(|Ψ|^2)) Ψ` under `Ψ = φ + i p`. -/
theorem schrodingerRealPDE_iff_complexSE (hbar : ℝ) (V' : ℝ → ℝ) (Ψ Ψt Ψxx : ℂ) :
    (-hbar * Ψt.im = -Ψxx.re + V' (‖Ψ‖ ^ 2) * Ψ.re ∧
      hbar * Ψt.re = -Ψxx.im + V' (‖Ψ‖ ^ 2) * Ψ.im) ↔
      Complex.I * (hbar : ℂ) * Ψt = -Ψxx + (V' (‖Ψ‖ ^ 2) : ℂ) * Ψ := by
  rw [Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · rintro ⟨hre, him⟩
    constructor <;> linarith
  · rintro ⟨hre, him⟩
    constructor <;> linarith

/-- Evaluating the complex expression `-(ħ / 2)(conj(Ψ) Ψ_t - Ψ conj(Ψ_t))` (without an imaginary
unit prefactor) at `ħ = 1`, `Ψ = 1`, `Ψ_t = i` yields `-i`, which has nonzero imaginary part
`-1`. -/
theorem schrodingerPrintedLagrangian_not_real :
    let hbar : ℝ := 1
    let Ψ : ℂ := 1
    let Ψt : ℂ := Complex.I
    let printedTerm : ℂ := -((hbar : ℂ) / 2) * (starRingEnd ℂ Ψ * Ψt - Ψ * starRingEnd ℂ Ψt)
    printedTerm = -Complex.I ∧ printedTerm.im ≠ 0 := by
  intro hbar Ψ Ψt printedTerm
  have hp : printedTerm = -Complex.I := by
    simp only [printedTerm, hbar, Ψ, Ψt, map_one, Complex.conj_I, Complex.ofReal_one, one_mul]
    ring
  refine ⟨hp, ?_⟩
  rw [hp]
  simp

private lemma fderiv_schrodingerBoxLagrangian_snd (hbar : ℝ) (V : ℝ → ℝ)
    (x : Fin 2 → ℝ) (u : ℝ × ℝ) (g : Fin 2 → ℝ × ℝ) :
    fderiv ℝ (fun w : Fin 2 → ℝ × ℝ ↦ schrodingerBoxLagrangian hbar V x u w) g =
      (hbar * u.2) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj 0)) -
        (hbar * u.1) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj 0)) -
        ((2 * (g 1).1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj 1)) +
          (2 * (g 1).2) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj 1))) := by
  have h0 : HasFDerivAt (fun w : Fin 2 → ℝ × ℝ ↦ w 0) (ContinuousLinearMap.proj 0) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ × ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun w : Fin 2 → ℝ × ℝ ↦ w 1) (ContinuousLinearMap.proj 1) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ × ℝ) 1).hasFDerivAt
  have hd0 : HasFDerivAt (fun w : Fin 2 → ℝ × ℝ ↦ hbar * (u.2 * (w 0).1 - u.1 * (w 0).2))
      ((hbar * u.2) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj 0)) -
        (hbar * u.1) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj 0))) g := by
    have ha := (hasFDerivAt_fst.comp g h0).const_mul u.2
    have hb := (hasFDerivAt_snd.comp g h0).const_mul u.1
    refine ((ha.sub hb).const_mul hbar).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w; simp; ring
  have hd1 : HasFDerivAt (fun w : Fin 2 → ℝ × ℝ ↦ (w 1).1 ^ 2 + (w 1).2 ^ 2)
      ((2 * (g 1).1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj 1)) +
        (2 * (g 1).2) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj 1))) g := by
    have ha := (hasDerivAt_pow 2 (g 1).1).comp_hasFDerivAt g (hasFDerivAt_fst.comp g h1)
    have hb := (hasDerivAt_pow 2 (g 1).2).comp_hasFDerivAt g (hasFDerivAt_snd.comp g h1)
    refine (ha.fun_add hb).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w; simp
  have hfn : (fun w : Fin 2 → ℝ × ℝ ↦ schrodingerBoxLagrangian hbar V x u w) =
      fun w ↦ hbar * (u.2 * (w 0).1 - u.1 * (w 0).2) -
        ((w 1).1 ^ 2 + (w 1).2 ^ 2) - V (u.1 ^ 2 + u.2 ^ 2) := by
    ext w; rw [schrodingerBoxLagrangian_def]
  rw [hfn]
  exact (((hd0.sub hd1).sub (hasFDerivAt_const (V (u.1 ^ 2 + u.2 ^ 2)) g)).congr_fderiv
    (sub_zero _)).fderiv

/-- **Real variational principle for the nonlinear Schrödinger equation:**
A `C^2` field `u = (φ, p) : (Fin 2 → ℝ) → ℝ × ℝ` is a stationary point of `boxAction
(schrodingerBoxLagrangian hbar V) · a b` if and only if it solves the real Schrödinger PDE
`ħ J u_t = (-Δ + V'(‖u‖^2)) u` at every interior point `x ∈ openBox a b`. -/
theorem isBoxActionStationary_schrodingerReal_iff (hbar : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 2 V)
    {u : (Fin 2 → ℝ) → ℝ × ℝ} {a b : Fin 2 → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x) :
    IsBoxActionStationary (schrodingerBoxLagrangian hbar V) u a b ↔
      ∀ x ∈ openBox a b,
        (-hbar * (partialDerivCoord u 0 x).2 =
          -(fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1)).1 +
            deriv V ((u x).1 ^ 2 + (u x).2 ^ 2) * (u x).1) ∧
        (hbar * (partialDerivCoord u 0 x).1 =
          -(fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1)).2 +
            deriv V ((u x).1 ^ 2 + (u x).2 ^ 2) * (u x).2) := by
  have hL : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × (ℝ × ℝ) × (Fin 2 → ℝ × ℝ) ↦
      schrodingerBoxLagrangian hbar V z.1 z.2.1 z.2.2) := by
    have hu1 : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × (ℝ × ℝ) × (Fin 2 → ℝ × ℝ) ↦ z.2.1.1) :=
      contDiff_fst.comp contDiff_snd.fst
    have hu2 : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × (ℝ × ℝ) × (Fin 2 → ℝ × ℝ) ↦ z.2.1.2) :=
      contDiff_snd.comp contDiff_snd.fst
    have hg0 : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × (ℝ × ℝ) × (Fin 2 → ℝ × ℝ) ↦ z.2.2 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ × ℝ) 0).contDiff.comp
        contDiff_snd.snd
    have hg1 : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × (ℝ × ℝ) × (Fin 2 → ℝ × ℝ) ↦ z.2.2 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ × ℝ) 1).contDiff.comp
        contDiff_snd.snd
    exact ((contDiff_const.mul ((hu2.mul (contDiff_fst.comp hg0)).sub
        (hu1.mul (contDiff_snd.comp hg0)))).sub
      (((contDiff_fst.comp hg1).pow 2).add ((contDiff_snd.comp hg1).pow 2))).sub
      (hV.comp ((hu1.pow 2).add (hu2.pow 2)))
  rw [isBoxActionStationary_iff_boxEulerLagrange hL hu]
  refine forall₂_congr fun x hx ↦ ?_
  have hux : ContDiffAt ℝ 2 u x := hu x (openBox_subset_Icc a b hx)
  let g := gradCoord u x
  have hforce : ∀ v : ℝ × ℝ, boxForce (schrodingerBoxLagrangian hbar V) u x v =
      (hbar * (g 0).1 - 2 * deriv V ((u x).1 ^ 2 + (u x).2 ^ 2) * (u x).2) * v.2 +
        (-hbar * (g 0).2 - 2 * deriv V ((u x).1 ^ 2 + (u x).2 ^ 2) * (u x).1) * v.1 := by
    intro v
    have hV_d : HasDerivAt V (deriv V ((u x).1 ^ 2 + (u x).2 ^ 2)) ((u x).1 ^ 2 + (u x).2 ^ 2) :=
      ((hV.differentiable two_ne_zero) _).hasDerivAt
    have hsq : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2)
        ((2 * (u x).1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * (u x).2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u x) := by
      have d1 := (hasDerivAt_pow 2 (u x).1).comp_hasFDerivAt (u x)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u x))
      have d2 := (hasDerivAt_pow 2 (u x).2).comp_hasFDerivAt (u x)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u x))
      refine (d1.fun_add d2).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro w; simp
    have hVy : HasFDerivAt (fun y : ℝ × ℝ ↦ V (y.1 ^ 2 + y.2 ^ 2))
        (deriv V ((u x).1 ^ 2 + (u x).2 ^ 2) •
          ((2 * (u x).1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * (u x).2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (u x) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := V) (u x) hV_d hsq
    have hlin : HasFDerivAt
        (fun y : ℝ × ℝ ↦ hbar * (y.2 * (g 0).1 - y.1 * (g 0).2) - ((g 1).1 ^ 2 + (g 1).2 ^ 2))
        ((hbar * (g 0).1) • ContinuousLinearMap.snd ℝ ℝ ℝ -
          (hbar * (g 0).2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u x) := by
      have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u x)).mul_const (g 0).1
      have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u x)).mul_const (g 0).2
      refine (((h1.sub h2).const_mul hbar).sub (hasFDerivAt_const _ (u x))).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro w; simp; ring
    have hd := hlin.fun_sub hVy
    rw [boxForce_def]
    have heq : (fun y : ℝ × ℝ ↦ schrodingerBoxLagrangian hbar V x y (gradCoord u x)) =
        fun y ↦ hbar * (y.2 * (g 0).1 - y.1 * (g 0).2) - ((g 1).1 ^ 2 + (g 1).2 ^ 2) -
          V (y.1 ^ 2 + y.2 ^ 2) := rfl
    rw [heq, hd.fderiv]
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hm0 : ∀ y v, boxMomentum (schrodingerBoxLagrangian hbar V) u 0 y v =
      hbar * ((u y).2 * v.1 - (u y).1 * v.2) := by
    intro y v
    rw [boxMomentum_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      fderiv_schrodingerBoxLagrangian_snd]
    simp; ring
  have hm1 : ∀ y v, boxMomentum (schrodingerBoxLagrangian hbar V) u 1 y v =
      -(2 * ((gradCoord u y 1).1 * v.1 + (gradCoord u y 1).2 * v.2)) := by
    intro y v
    rw [boxMomentum_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      fderiv_schrodingerBoxLagrangian_snd]
    simp; ring
  let D0 : StrongDual ℝ (ℝ × ℝ) :=
    (hbar * (partialDerivCoord u 0 x).2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (hbar * (partialDerivCoord u 0 x).1) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let D1 : StrongDual ℝ (ℝ × ℝ) :=
    (-2 * (fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1)).1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (2 * (fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1)).2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hdf0 : fderiv ℝ (boxMomentum (schrodingerBoxLagrangian hbar V) u 0) x (Pi.single 0 1) =
      D0 := by
    let Φ₀ : (ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ ℝ).flip (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
          ((innerSL ℝ).comp (hbar • ContinuousLinearMap.snd ℝ ℝ ℝ)) -
        ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ ℝ).flip (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
          ((innerSL ℝ).comp (hbar • ContinuousLinearMap.fst ℝ ℝ ℝ))
    have hm0_comp : boxMomentum (schrodingerBoxLagrangian hbar V) u 0 = Φ₀ ∘ u := by
      funext y; apply ContinuousLinearMap.ext; intro v
      rw [hm0]; simp [Φ₀]; ring
    have hcomp := Φ₀.hasFDerivAt.comp x (hux.differentiableAt two_ne_zero).hasFDerivAt
    rw [hm0_comp, hcomp.fderiv]
    apply ContinuousLinearMap.ext; intro v
    change Φ₀ (fderiv ℝ u x (Pi.single 0 1)) v = D0 v
    simp [Φ₀, D0, partialDerivCoord_def, smul_eq_mul]; ring
  have hdf1 : fderiv ℝ (boxMomentum (schrodingerBoxLagrangian hbar V) u 1) x (Pi.single 1 1) =
      D1 := by
    let Φ₁ : (ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ ℝ).flip (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
          ((innerSL ℝ).comp ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) -
        ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ ℝ).flip (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
          ((innerSL ℝ).comp ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hm1_comp : boxMomentum (schrodingerBoxLagrangian hbar V) u 1 =
        Φ₁ ∘ partialDerivCoord u 1 := by
      funext y; apply ContinuousLinearMap.ext; intro v
      rw [hm1]; simp [Φ₁, gradCoord_def]; ring
    have hpd1 : DifferentiableAt ℝ (partialDerivCoord u 1) x :=
      ((hux.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hcomp := Φ₁.hasFDerivAt.comp x hpd1.hasFDerivAt
    rw [hm1_comp, hcomp.fderiv]
    apply ContinuousLinearMap.ext; intro v
    change Φ₁ (fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1)) v = D1 v
    simp [Φ₁, D1, smul_eq_mul]; ring
  have hEL_eval : ∀ v : ℝ × ℝ, boxEulerLagrange (schrodingerBoxLagrangian hbar V) u x v =
      2 * (-hbar * (partialDerivCoord u 0 x).2 +
          (fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1)).1 -
          deriv V ((u x).1 ^ 2 + (u x).2 ^ 2) * (u x).1) * v.1 +
        2 * (hbar * (partialDerivCoord u 0 x).1 +
          (fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1)).2 -
          deriv V ((u x).1 ^ 2 + (u x).2 ^ 2) * (u x).2) * v.2 := by
    intro v
    rw [boxEulerLagrange_def, sub_apply, sum_apply, Fin.sum_univ_two, hdf0, hdf1, hforce v]
    simp only [D0, D1, g, gradCoord_def, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  constructor
  · intro h0
    have h1 := congrArg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L (1, 0)) h0
    have h2 := congrArg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L (0, 1)) h0
    rw [hEL_eval, zero_apply] at h1 h2
    simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
    constructor <;> linarith
  · rintro ⟨hre, him⟩
    apply ContinuousLinearMap.ext; intro v
    rw [hEL_eval v, zero_apply]
    have ha : -hbar * (partialDerivCoord u 0 x).2 +
        (fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1)).1 -
        deriv V ((u x).1 ^ 2 + (u x).2 ^ 2) * (u x).1 = 0 := by linarith
    have hb : hbar * (partialDerivCoord u 0 x).1 +
        (fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1)).2 -
        deriv V ((u x).1 ^ 2 + (u x).2 ^ 2) * (u x).2 = 0 := by linarith
    rw [ha, hb]
    ring

end SchrodingerExample

end Papers.arxiv_2308_05082
