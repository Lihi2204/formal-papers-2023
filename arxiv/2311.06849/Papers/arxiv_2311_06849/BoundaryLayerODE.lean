module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.BoundaryLayerGreen

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Boundary-Layer ODE Uniqueness and Analytic Regularity

This module formalizes the homogeneous $j = 1$ boundary-layer ODE solution, uniqueness of decaying
solutions on $(0, \infty)$, and Proposition 3 (`\label{prop:lem_aux2}`) of Constantinou and
Xenophontos using the Appendix Green's function representation from
`Papers.«arxiv-2311.06849».BoundaryLayerGreen`.

## Main declarations

- `boundaryLayerHomSol`: explicit homogeneous boundary-layer solution
  $-(g_1 / \kappa) e^{-\kappa z}$ for $j = 1$.
- `boundaryLayerODE_unique_on_Ioi`: uniqueness on $[0, \infty)$ of $C^4(0, \infty)$ solutions to
  $v^{(4)} - \kappa^2 v^{(2)} = 0$ with $v'(0) = 0$ and $\lim_{x \to \infty} v(x) = 0$.
- `prop_lem_aux2`: Proposition 3 (`\label{prop:lem_aux2}`), extending any decaying solution on
  $(0, \infty)$ to an entire function satisfying the weighted bound.

## Source correspondence

- `boundaryLayerHomSol` and its properties: Section 3.2 (explicit formulas for $\tilde{U}_1,
  \hat{U}_1$ in the proof of Theorem `\label{thm:main0}`).
- `boundaryLayerODE_unique_on_Ioi` and `prop_lem_aux2`: Section 3.1 (Proposition
  `\label{prop:lem_aux2}`).
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators
open Filter MeasureTheory Set Topology

public section

/-! ### Homogeneous $j = 1$ Boundary-Layer Solution -/

/-- Explicit homogeneous boundary-layer solution $w_0(z) = -(g_1 / \kappa) e^{-\kappa z}$
solving $w_0^{(4)} - \kappa^2 w_0^{(2)} = 0$, $w_0'(0) = g_1$, $\lim_{x \to \infty} w_0(x) = 0$. -/
noncomputable def boundaryLayerHomSol (κ g₁ z : ℂ) : ℂ :=
  -(g₁ / κ) * Complex.exp (-κ * z)

/-- Definition lemma for `boundaryLayerHomSol`. -/
theorem boundaryLayerHomSol_def (κ g₁ z : ℂ) :
    boundaryLayerHomSol κ g₁ z = -(g₁ / κ) * Complex.exp (-κ * z) := by
  unfold boundaryLayerHomSol; rfl

/-- Pointwise evaluation lemma for `boundaryLayerHomSol`. -/
@[simp]
theorem boundaryLayerHomSol_apply (κ g₁ z : ℂ) :
    boundaryLayerHomSol κ g₁ z = -(g₁ / κ) * Complex.exp (-κ * z) := by
  unfold boundaryLayerHomSol; rfl

private theorem differentiable_deriv_complex {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (deriv F) :=
  (hF.contDiff.of_le le_top).differentiable_deriv_two

private theorem differentiable_iteratedDeriv_complex {F : ℂ → ℂ} (hF : Differentiable ℂ F) (n : ℕ) :
    Differentiable ℂ (iteratedDeriv n F) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    rw [show iteratedDeriv (n + 1) F = deriv (iteratedDeriv n F) from iteratedDeriv_succ]
    exact differentiable_deriv_complex ih

private theorem hasDerivAt_exp_neg_mul (κ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (-κ * w)) (-κ * Complex.exp (-κ * z)) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ -κ * w) (-κ) z := by
    simpa using (hasDerivAt_id z).const_mul (-κ)
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (-κ * z)).comp z hd

private theorem hasDerivAt_exp_mul (κ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (κ * w)) (κ * Complex.exp (κ * z)) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ κ * w) κ z := by
    simpa using (hasDerivAt_id z).const_mul κ
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (κ * z)).comp z hd

private theorem iteratedDeriv_exp_neg_mul (n : ℕ) (κ z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-κ * w)) z = (-κ) ^ n * Complex.exp (-κ * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-κ * w)) =
      fun w : ℂ ↦ (-κ) ^ n * Complex.exp (-κ * w) from funext (ih ·),
      ((hasDerivAt_exp_neg_mul κ z).const_mul ((-κ) ^ n)).deriv]
    ring

private theorem norm_exp_neg_mul_real (κ : ℂ) (x : ℝ) :
    ‖Complex.exp (-κ * (x : ℂ))‖ = Real.exp (-κ.re * x) := by
  rw [Complex.norm_exp]; simp [neg_mul]

private theorem tendsto_const_mul_exp_neg_mul_atTop {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c * Real.exp (-r * x)) atTop (nhds 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id)).const_mul c

/-- The homogeneous solution `boundaryLayerHomSol κ g₁` is entire on $\mathbb{C}$. -/
theorem boundaryLayerHomSol_differentiable {κ : ℂ} (_hκ : 0 < κ.re) (g₁ : ℂ) :
    Differentiable ℂ (boundaryLayerHomSol κ g₁) := fun z ↦ by
  rw [show boundaryLayerHomSol κ g₁ = fun w : ℂ ↦ -(g₁ / κ) * Complex.exp (-κ * w) from
    funext (boundaryLayerHomSol_apply κ g₁ ·)]
  exact ((hasDerivAt_exp_neg_mul κ z).const_mul (-(g₁ / κ))).differentiableAt

/-- The homogeneous solution solves $w^{(4)}(z) - \kappa^2 w^{(2)}(z) = 0$ on $\mathbb{C}$. -/
theorem boundaryLayerHomSol_ode {κ : ℂ} (_hκ : 0 < κ.re) (g₁ z : ℂ) :
    iteratedDeriv 4 (boundaryLayerHomSol κ g₁) z -
      κ ^ 2 * iteratedDeriv 2 (boundaryLayerHomSol κ g₁) z = 0 := by
  rw [show boundaryLayerHomSol κ g₁ = fun w : ℂ ↦ -(g₁ / κ) * Complex.exp (-κ * w) from
      funext (boundaryLayerHomSol_apply κ g₁ ·),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_exp_neg_mul, iteratedDeriv_exp_neg_mul]
  ring

/-- The homogeneous solution satisfies $w'(0) = g_1$ when $\mathrm{Re}(\kappa) > 0$. -/
theorem boundaryLayerHomSol_deriv_zero {κ : ℂ} (hκ : 0 < κ.re) (g₁ : ℂ) :
    deriv (boundaryLayerHomSol κ g₁) 0 = g₁ := by
  have hκ_ne : κ ≠ 0 := fun h0 ↦ by simp [h0] at hκ
  have hd : HasDerivAt (boundaryLayerHomSol κ g₁) (-(g₁ / κ) * (-κ * Complex.exp (-κ * 0))) 0 := by
    rw [show boundaryLayerHomSol κ g₁ = fun w : ℂ ↦ -(g₁ / κ) * Complex.exp (-κ * w) from
      funext (boundaryLayerHomSol_apply κ g₁ ·)]
    exact (hasDerivAt_exp_neg_mul κ 0).const_mul (-(g₁ / κ))
  rw [hd.deriv]; simp only [mul_zero, Complex.exp_zero, mul_one]; field_simp [hκ_ne]

/-- Pointwise norm identity $\|w_0(z)\| = (\|g_1\| / \|\kappa\|) e^{-\mathrm{Re}(\kappa z)}$. -/
theorem boundaryLayerHomSol_norm {κ : ℂ} (_hκ : 0 < κ.re) (g₁ z : ℂ) :
    ‖boundaryLayerHomSol κ g₁ z‖ = (‖g₁‖ / ‖κ‖) * Real.exp (-(κ * z).re) := by
  rw [boundaryLayerHomSol_apply, norm_mul, norm_neg, norm_div, Complex.norm_exp]; simp

/-- Decay $\lim_{x \to \infty} w_0(x) = 0$ along the positive real axis. -/
theorem boundaryLayerHomSol_tendsto {κ : ℂ} (hκ : 0 < κ.re) (g₁ : ℂ) :
    Tendsto (fun x : ℝ ↦ boundaryLayerHomSol κ g₁ x) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero,
    show (fun x : ℝ ↦ ‖boundaryLayerHomSol κ g₁ x‖) =
      fun x : ℝ ↦ (‖g₁‖ / ‖κ‖) * Real.exp (-κ.re * x) from
        funext fun x ↦ by rw [boundaryLayerHomSol_norm hκ]; simp [neg_mul]]
  exact tendsto_const_mul_exp_neg_mul_atTop hκ (‖g₁‖ / ‖κ‖)

/-! ### Uniqueness of Decaying Solutions on $(0, \infty)$ -/

private theorem hasDerivAt_exp_ofReal_neg_mul (κ : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-κ * (t : ℂ)))
      (-κ * Complex.exp (-κ * (x : ℂ))) x := by
  simpa [Function.comp_def] using
    (hasDerivAt_exp_neg_mul κ (x : ℂ)).comp x Complex.ofRealCLM.hasDerivAt

private theorem hasDerivAt_exp_ofReal_mul (κ : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (κ * (t : ℂ)))
      (κ * Complex.exp (κ * (x : ℂ))) x := by
  simpa [Function.comp_def] using
    (hasDerivAt_exp_mul κ (x : ℂ)).comp x Complex.ofRealCLM.hasDerivAt

private theorem const_on_Ioi_of_hasDerivAt_zero {f : ℝ → ℂ}
    (hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f 0 x) :
    ∃ c : ℂ, ∀ x ∈ Ioi (0 : ℝ), f x = c :=
  ⟨f 1, fun _ hx ↦ (convex_Ioi 0).is_const_of_fderivWithin_eq_zero
    (fun y hy ↦ (hf y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by
      rw [fderivWithin_of_isOpen isOpen_Ioi hy, (hf y hy).hasFDerivAt.fderiv]
      simp)
    hx (mem_Ioi.mpr zero_lt_one)⟩

/-- Uniqueness on $[0, \infty)$: any $C^4(0, \infty)$ solution to $v^{(4)} - \kappa^2 v^{(2)} = 0$
continuous on $[0, \infty)$ with $v'(0) = 0$ and $\lim_{x \to \infty} v(x) = 0$ vanishes identically
on $[0, \infty)$. -/
theorem boundaryLayerODE_unique_on_Ioi {κ : ℂ} (hκ : 0 < κ.re) {v : ℝ → ℂ}
    (hv_smooth : ContDiffOn ℝ 4 v (Ioi 0))
    (hv_cont0 : ContinuousWithinAt v (Ici 0) 0)
    (hv_deriv0 : HasDerivWithinAt v 0 (Ici 0) 0)
    (hv_ode : ∀ x ∈ Ioi (0 : ℝ), iteratedDeriv 4 v x - κ ^ 2 * iteratedDeriv 2 v x = 0)
    (hv_tendsto : Tendsto v atTop (nhds 0)) :
    ∀ x ∈ Ici (0 : ℝ), v x = 0 := by
  have hκ_ne : κ ≠ 0 := fun h0 ↦ by simp [h0] at hκ
  have hstep : ∀ k < 4, ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv k v) (iteratedDeriv (k + 1) v x) x := fun k hk x hx ↦ by
    have h1 : DifferentiableWithinAt ℝ (iteratedDerivWithin k v (Ioi 0)) (Ioi 0) x :=
      ((hv_smooth x hx).differentiableWithinAt_iteratedDerivWithin (m := k)
        (Nat.cast_lt.mpr hk) (by rw [insert_eq_of_mem hx]; exact isOpen_Ioi.uniqueDiffOn))
    have h2 : DifferentiableAt ℝ (iteratedDerivWithin k v (Ioi 0)) x :=
      h1.differentiableAt (isOpen_Ioi.mem_nhds hx)
    have h3 : DifferentiableAt ℝ (iteratedDeriv k v) x :=
      h2.congr_of_eventuallyEq ((iteratedDerivWithin_of_isOpen isOpen_Ioi).symm.eventuallyEq_of_mem
        (isOpen_Ioi.mem_nhds hx))
    rw [iteratedDeriv_succ]; exact h3.hasDerivAt
  obtain ⟨c₁, hc₁⟩ := const_on_Ioi_of_hasDerivAt_zero
    (f := fun x : ℝ ↦ Complex.exp (-κ * x) * (iteratedDeriv 3 v x + κ * iteratedDeriv 2 v x))
    fun x hx ↦ by
      have hval : (-κ * Complex.exp (-κ * x)) * (iteratedDeriv 3 v x + κ * iteratedDeriv 2 v x) +
          Complex.exp (-κ * x) * (iteratedDeriv 4 v x + κ * iteratedDeriv 3 v x) = 0 := by
        calc _ = Complex.exp (-κ * x) * (iteratedDeriv 4 v x - κ ^ 2 * iteratedDeriv 2 v x) := by
              ring
          _ = 0 := by rw [hv_ode x hx, mul_zero]
      have hd : HasDerivAt
          (fun x : ℝ ↦ Complex.exp (-κ * x) * (iteratedDeriv 3 v x + κ * iteratedDeriv 2 v x))
          ((-κ * Complex.exp (-κ * x)) * (iteratedDeriv 3 v x + κ * iteratedDeriv 2 v x) +
            Complex.exp (-κ * x) * (iteratedDeriv 4 v x + κ * iteratedDeriv 3 v x)) x :=
        (hasDerivAt_exp_ofReal_neg_mul κ x).fun_mul
          ((hstep 3 (by omega) x hx).fun_add ((hstep 2 (by omega) x hx).const_mul κ))
      rwa [hval] at hd
  obtain ⟨c₂, hc₂⟩ := const_on_Ioi_of_hasDerivAt_zero
    (f := fun x : ℝ ↦ Complex.exp (κ * x) * (iteratedDeriv 3 v x - κ * iteratedDeriv 2 v x))
    fun x hx ↦ by
      have hval : (κ * Complex.exp (κ * x)) * (iteratedDeriv 3 v x - κ * iteratedDeriv 2 v x) +
          Complex.exp (κ * x) * (iteratedDeriv 4 v x - κ * iteratedDeriv 3 v x) = 0 := by
        calc _ = Complex.exp (κ * x) * (iteratedDeriv 4 v x - κ ^ 2 * iteratedDeriv 2 v x) := by
              ring
          _ = 0 := by rw [hv_ode x hx, mul_zero]
      have hd : HasDerivAt
          (fun x : ℝ ↦ Complex.exp (κ * x) * (iteratedDeriv 3 v x - κ * iteratedDeriv 2 v x))
          ((κ * Complex.exp (κ * x)) * (iteratedDeriv 3 v x - κ * iteratedDeriv 2 v x) +
            Complex.exp (κ * x) * (iteratedDeriv 4 v x - κ * iteratedDeriv 3 v x)) x :=
        (hasDerivAt_exp_ofReal_mul κ x).fun_mul
          ((hstep 3 (by omega) x hx).fun_sub ((hstep 2 (by omega) x hx).const_mul κ))
      rwa [hval] at hd
  set A : ℂ := c₁ / (2 * κ); set B : ℂ := -c₂ / (2 * κ)
  have hu2 : ∀ x ∈ Ioi (0 : ℝ),
      iteratedDeriv 2 v x = A * Complex.exp (κ * x) + B * Complex.exp (-κ * x) := fun x hx ↦ by
    have hp2 : iteratedDeriv 3 v x + κ * iteratedDeriv 2 v x = c₁ * Complex.exp (κ * x) := by
      calc _ = (Complex.exp (-κ * x) * (iteratedDeriv 3 v x + κ * iteratedDeriv 2 v x)) *
              Complex.exp (κ * x) := by
            rw [mul_comm (Complex.exp (-κ * x)), mul_assoc, ← Complex.exp_add]; simp
        _ = c₁ * Complex.exp (κ * x) := by rw [hc₁ x hx]
    have hq2 : iteratedDeriv 3 v x - κ * iteratedDeriv 2 v x = c₂ * Complex.exp (-κ * x) := by
      calc _ = (Complex.exp (κ * x) * (iteratedDeriv 3 v x - κ * iteratedDeriv 2 v x)) *
              Complex.exp (-κ * x) := by
            rw [mul_comm (Complex.exp (κ * x)), mul_assoc, ← Complex.exp_add]; simp
        _ = c₂ * Complex.exp (-κ * x) := by rw [hc₂ x hx]
    have hsub : 2 * κ * iteratedDeriv 2 v x =
        c₁ * Complex.exp (κ * x) - c₂ * Complex.exp (-κ * x) := by linear_combination hp2 - hq2
    calc iteratedDeriv 2 v x
        = (2 * κ * iteratedDeriv 2 v x) / (2 * κ) := by field_simp [hκ_ne]
      _ = (c₁ * Complex.exp (κ * x) - c₂ * Complex.exp (-κ * x)) / (2 * κ) := by rw [hsub]
      _ = A * Complex.exp (κ * x) + B * Complex.exp (-κ * x) := by dsimp [A, B]; ring
  obtain ⟨C₁, hC₁⟩ := const_on_Ioi_of_hasDerivAt_zero
    (f := fun x ↦ iteratedDeriv 1 v x - (A / κ) * Complex.exp (κ * x) +
      (B / κ) * Complex.exp (-κ * x))
    fun x hx ↦ by
      have hval : iteratedDeriv 2 v x - (A / κ) * (κ * Complex.exp (κ * x)) +
          (B / κ) * (-κ * Complex.exp (-κ * x)) = 0 := by
        rw [hu2 x hx]; field_simp [hκ_ne]; ring
      have hd : HasDerivAt
          (fun x ↦ iteratedDeriv 1 v x - (A / κ) * Complex.exp (κ * x) +
            (B / κ) * Complex.exp (-κ * x))
          (iteratedDeriv 2 v x - (A / κ) * (κ * Complex.exp (κ * x)) +
            (B / κ) * (-κ * Complex.exp (-κ * x))) x :=
        ((hstep 1 (by omega) x hx).fun_sub
          ((hasDerivAt_exp_ofReal_mul κ x).const_mul (A / κ))).fun_add
          ((hasDerivAt_exp_ofReal_neg_mul κ x).const_mul (B / κ))
      rwa [hval] at hd
  obtain ⟨C₀, hC₀⟩ := const_on_Ioi_of_hasDerivAt_zero
    (f := fun x ↦ v x - C₁ * x - (A / κ ^ 2) * Complex.exp (κ * x) -
      (B / κ ^ 2) * Complex.exp (-κ * x))
    fun x hx ↦ by
      have hr1 : iteratedDeriv 1 v x =
          C₁ + (A / κ) * Complex.exp (κ * x) - (B / κ) * Complex.exp (-κ * x) := by
        linear_combination hC₁ x hx
      have hval : iteratedDeriv 1 v x - C₁ - (A / κ ^ 2) * (κ * Complex.exp (κ * x)) -
          (B / κ ^ 2) * (-κ * Complex.exp (-κ * x)) = 0 := by
        rw [hr1]; field_simp [hκ_ne]; ring
      have hx1 : HasDerivAt (fun t : ℝ ↦ C₁ * (t : ℂ)) C₁ x := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul C₁
      have hd : HasDerivAt
          (fun x ↦ v x - C₁ * x - (A / κ ^ 2) * Complex.exp (κ * x) -
            (B / κ ^ 2) * Complex.exp (-κ * x))
          (iteratedDeriv 1 v x - C₁ - (A / κ ^ 2) * (κ * Complex.exp (κ * x)) -
            (B / κ ^ 2) * (-κ * Complex.exp (-κ * x))) x :=
        (((hstep 0 (by omega) x hx).fun_sub hx1).fun_sub
          ((hasDerivAt_exp_ofReal_mul κ x).const_mul (A / κ ^ 2))).fun_sub
          ((hasDerivAt_exp_ofReal_neg_mul κ x).const_mul (B / κ ^ 2))
      rwa [hval] at hd
  have hv_form : ∀ x ∈ Ioi (0 : ℝ),
      v x = C₀ + C₁ * x + (A / κ ^ 2) * Complex.exp (κ * x) +
        (B / κ ^ 2) * Complex.exp (-κ * x) := fun x hx ↦ by linear_combination hC₀ x hx
  have hB_lim : Tendsto (fun x : ℝ ↦ (B / κ ^ 2) * Complex.exp (-κ * x)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero,
      show (fun x : ℝ ↦ ‖(B / κ ^ 2) * Complex.exp (-κ * x)‖) =
        fun x : ℝ ↦ (‖B‖ / ‖κ‖ ^ 2) * Real.exp (-κ.re * x) from
          funext fun x ↦ by rw [norm_mul, norm_div, norm_pow, norm_exp_neg_mul_real]]
    exact tendsto_const_mul_exp_neg_mul_atTop hκ (‖B‖ / ‖κ‖ ^ 2)
  have hA : A = 0 := by
    by_contra hA_ne
    have hpoly : Tendsto (fun x : ℝ ↦ (‖C₀‖ + ‖C₁‖ * x + ‖B‖ / ‖κ‖ ^ 2) * Real.exp (-κ.re * x))
        atTop (nhds 0) := by
      have h2 := Tendsto.const_mul (‖C₁‖ / κ.re)
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (Tendsto.const_mul_atTop hκ tendsto_id))
      rw [show (fun x : ℝ ↦ (‖C₀‖ + ‖C₁‖ * x + ‖B‖ / ‖κ‖ ^ 2) * Real.exp (-κ.re * x)) =
          fun x : ℝ ↦ (‖C₀‖ + ‖B‖ / ‖κ‖ ^ 2) * Real.exp (-κ.re * x) +
            (‖C₁‖ / κ.re) * ((κ.re * x) * Real.exp (-(κ.re * x))) from
          funext fun x ↦ by have := hκ.ne'; field_simp [this]; ring]
      simpa using (tendsto_const_mul_exp_neg_mul_atTop hκ (‖C₀‖ + ‖B‖ / ‖κ‖ ^ 2)).add h2
    have hprod_top := (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop hκ tendsto_id)).atTop_mul_pos
      (by positivity : 0 < ‖A‖ / ‖κ‖ ^ 2) (by simpa using tendsto_const_nhds.sub hpoly)
    have hnorm_top : Tendsto (fun x : ℝ ↦ ‖v x‖) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hprod_top
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
      rw [hv_form x hx]
      have htermA : ‖(A / κ ^ 2) * Complex.exp (κ * x)‖ =
          (‖A‖ / ‖κ‖ ^ 2) * Real.exp (κ.re * x) := by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_exp]; simp
      have hBx : ‖(B / κ ^ 2) * Complex.exp (-κ * x)‖ ≤ ‖B‖ / ‖κ‖ ^ 2 := by
        rw [norm_mul, norm_div, norm_pow, norm_exp_neg_mul_real]
        have : Real.exp (-κ.re * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.out])
        calc (‖B‖ / ‖κ‖ ^ 2) * Real.exp (-κ.re * x) ≤ (‖B‖ / ‖κ‖ ^ 2) * 1 := by gcongr
          _ = ‖B‖ / ‖κ‖ ^ 2 := mul_one _
      have htermRest : ‖C₀ + C₁ * x + (B / κ ^ 2) * Complex.exp (-κ * x)‖ ≤
          ‖C₀‖ + ‖C₁‖ * x + ‖B‖ / ‖κ‖ ^ 2 := by
        calc _ ≤ ‖C₀ + C₁ * x‖ + ‖(B / κ ^ 2) * Complex.exp (-κ * x)‖ := norm_add_le _ _
          _ ≤ ‖C₀‖ + ‖C₁ * x‖ + ‖B‖ / ‖κ‖ ^ 2 := by linarith [norm_add_le C₀ (C₁ * (x : ℂ))]
          _ = ‖C₀‖ + ‖C₁‖ * x + ‖B‖ / ‖κ‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.out.le]
      have hrev := norm_sub_norm_le ((A / κ ^ 2) * Complex.exp (κ * x))
        (-(C₀ + C₁ * x + (B / κ ^ 2) * Complex.exp (-κ * x)))
      rw [norm_neg, sub_neg_eq_add] at hrev
      calc Real.exp (κ.re * x) *
              (‖A‖ / ‖κ‖ ^ 2 - (‖C₀‖ + ‖C₁‖ * x + ‖B‖ / ‖κ‖ ^ 2) * Real.exp (-(κ.re * x)))
          = (‖A‖ / ‖κ‖ ^ 2) * Real.exp (κ.re * x) -
              (‖C₀‖ + ‖C₁‖ * x + ‖B‖ / ‖κ‖ ^ 2) *
                (Real.exp (κ.re * x) * Real.exp (-(κ.re * x))) := by ring
        _ = (‖A‖ / ‖κ‖ ^ 2) * Real.exp (κ.re * x) - (‖C₀‖ + ‖C₁‖ * x + ‖B‖ / ‖κ‖ ^ 2) := by
            rw [← Real.exp_add]; simp
        _ ≤ ‖(A / κ ^ 2) * Complex.exp (κ * x)‖ -
              ‖C₀ + C₁ * x + (B / κ ^ 2) * Complex.exp (-κ * x)‖ := by linarith
        _ ≤ ‖(A / κ ^ 2) * Complex.exp (κ * x) +
              (C₀ + C₁ * x + (B / κ ^ 2) * Complex.exp (-κ * x))‖ := hrev
        _ = ‖C₀ + C₁ * x + (A / κ ^ 2) * Complex.exp (κ * x) +
              (B / κ ^ 2) * Complex.exp (-κ * x)‖ := by ring_nf
    exact not_tendsto_atTop_of_tendsto_nhds hv_tendsto.norm hnorm_top
  have hlin_lim : Tendsto (fun x : ℝ ↦ C₀ + C₁ * x) atTop (nhds 0) := by
    have hev : (fun x : ℝ ↦ v x - (B / κ ^ 2) * Complex.exp (-κ * x)) =ᶠ[atTop]
        fun x : ℝ ↦ C₀ + C₁ * x := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx; rw [hv_form x hx, hA]; ring
    simpa using (hv_tendsto.sub hB_lim).congr' hev
  have hC₁_zero : C₁ = 0 := by
    by_contra hC₁_ne
    have hnorm_top : Tendsto (fun x : ℝ ↦ ‖C₀ + C₁ * x‖) atTop atTop := by
      have hlin_top : Tendsto (fun x : ℝ ↦ ‖C₁‖ * x + (-‖C₀‖)) atTop atTop :=
        (Tendsto.const_mul_atTop (norm_pos_iff.mpr hC₁_ne) tendsto_id).atTop_add
          (tendsto_const_nhds (x := -‖C₀‖))
      refine tendsto_atTop_mono' atTop ?_ hlin_top
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
      calc ‖C₁‖ * x + (-‖C₀‖)
          = ‖C₁ * x‖ - ‖-C₀‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.out.le, norm_neg]; ring
        _ ≤ ‖C₁ * x - (-C₀)‖ := norm_sub_norm_le _ _
        _ = ‖C₀ + C₁ * x‖ := by rw [sub_neg_eq_add, add_comm]
    exact not_tendsto_atTop_of_tendsto_nhds hlin_lim.norm hnorm_top
  have hC₀_zero : C₀ = 0 := by
    simp only [hC₁_zero, zero_mul, add_zero] at hlin_lim; exact tendsto_const_nhds_iff.mp hlin_lim
  have hv_exp : ∀ x ∈ Ioi (0 : ℝ), v x = (B / κ ^ 2) * Complex.exp (-κ * x) := fun x hx ↦ by
    rw [hv_form x hx, hA, hC₁_zero, hC₀_zero]; ring
  have hv_zero_val : v 0 = B / κ ^ 2 := by
    have hcw : ContinuousWithinAt (fun x : ℝ ↦ (B / κ ^ 2) * Complex.exp (-κ * x)) (Ioi 0) 0 :=
      (by fun_prop : Continuous
        (fun x : ℝ ↦ (B / κ ^ 2) * Complex.exp (-κ * x))).continuousAt.continuousWithinAt
    have hcw' : Tendsto (fun x : ℝ ↦ (B / κ ^ 2) * Complex.exp (-κ * x))
        (𝓝[Ioi 0] 0) (𝓝 (B / κ ^ 2)) := by
      simpa using hcw.tendsto
    exact tendsto_nhds_unique_of_eventuallyEq
      (hv_cont0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)) hcw'
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact hv_exp x hx)
  have hv_Ici : ∀ x ∈ Ici (0 : ℝ), v x = (B / κ ^ 2) * Complex.exp (-κ * x) := fun x hx ↦ by
    rcases hx.out.eq_or_lt with rfl | hx
    · simp [hv_zero_val]
    · exact hv_exp x hx
  have hd_B : HasDerivWithinAt v ((B / κ ^ 2) * (-κ)) (Ici 0) 0 := by
    have hd0 : HasDerivAt (fun x : ℝ ↦ (B / κ ^ 2) * Complex.exp (-κ * x))
        ((B / κ ^ 2) * (-κ)) 0 := by
      simpa using (hasDerivAt_exp_ofReal_neg_mul κ 0).const_mul (B / κ ^ 2)
    exact hd0.hasDerivWithinAt.congr (fun x hx ↦ hv_Ici x hx) (by simp [hv_zero_val])
  have hB_eq : (0 : ℂ) = (B / κ ^ 2) * (-κ) := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1)
      ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq hv_deriv0 hd_B)
  have hB_zero : B = 0 := by
    rcases mul_eq_zero.mp hB_eq.symm with hdiv | hnegκ
    · exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero 2 hκ_ne)
    · exfalso; exact hκ_ne (neg_eq_zero.mp hnegκ)
  intro x hx; rw [hv_Ici x hx, hB_zero]; simp

/-! ### Proposition 3 (`\label{prop:lem_aux2}`) -/

private theorem iteratedDeriv_comp_ofReal (n : ℕ) {W : ℂ → ℂ} (hW : Differentiable ℂ W) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ W t) x = iteratedDeriv n W x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv n (fun t : ℝ ↦ W t) = fun t : ℝ ↦ iteratedDeriv n W t from funext (ih ·)]
    have hn_diff := differentiable_iteratedDeriv_complex hW n
    simpa [Function.comp_def] using
      ((hn_diff x).hasDerivAt.comp x Complex.ofRealCLM.hasDerivAt).deriv

private theorem iteratedDeriv_sub_real_fun {f g : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ 4 f x)
    (hg : ContDiffAt ℝ 4 g x) {n : ℕ} (hn : n ≤ 4) :
    iteratedDeriv n (fun t ↦ f t - g t) x = iteratedDeriv n f x - iteratedDeriv n g x :=
  iteratedDeriv_sub (hf.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hn)))
    (hg.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hn)))

/-- **Proposition 3 (`\label{prop:lem_aux2}`)**: Any $C^4(0, \infty)$ solution $w : \mathbb{R} \to
\mathbb{C}$ of $w^{(4)} - \kappa^2 w^{(2)} = F$ on $(0, \infty)$ with $w'(0) = g_1$ and
$\lim_{x \to \infty} w(x) = 0$ extends to an entire function $W : \mathbb{C} \to \mathbb{C}$
satisfying $W^{(4)} - \kappa^2 W^{(2)} = F$, $W'(0) = g_1$, $\lim_{x \to \infty} W(x) = 0$, and
the exponential-polynomial bound with constant $C > 0$ depending only on $\kappa$. -/
theorem prop_lem_aux2 {j : ℕ} (hj : 1 ≤ j) {κ : ℂ} (hκ : 0 < κ.re)
    {C_F q : ℝ} (hCF : 0 < C_F) (hq : 4 * (j : ℝ) / ‖κ‖ < q)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (g₁ : ℂ) {w : ℝ → ℂ}
    (hw_smooth : ContDiffOn ℝ 4 w (Ioi 0))
    (hw_cont0 : ContinuousWithinAt w (Ici 0) 0)
    (hw_deriv0 : HasDerivWithinAt w g₁ (Ici 0) 0)
    (hw_ode : ∀ x ∈ Ioi (0 : ℝ), iteratedDeriv 4 w x - κ ^ 2 * iteratedDeriv 2 w x = F x)
    (hw_tendsto : Tendsto w atTop (nhds 0)) :
    ∃ W : ℂ → ℂ,
      Differentiable ℂ W ∧
      (∀ x ∈ Ici (0 : ℝ), W x = w x) ∧
      (∀ z : ℂ, iteratedDeriv 4 W z - κ ^ 2 * iteratedDeriv 2 W z = F z) ∧
      deriv W 0 = g₁ ∧
      Tendsto (fun x : ℝ ↦ W x) atTop (nhds 0) ∧
      ∃ C > 0, ∀ z : ℂ,
        ‖W z‖ ≤ C * (C_F / (2 * (j : ℝ)) * (q + ‖z‖) ^ (2 * j) + ‖g₁‖ / ‖κ‖) *
          Real.exp (-(κ * z).re) := by
  let W : ℂ → ℂ := boundaryLayerGreenSol κ F g₁
  have hW_diff := boundaryLayerGreenSol_differentiable hj hκ hCF hq hF_diff hF_bound g₁
  have hW_ode := boundaryLayerGreenSol_ode hj hκ hCF hq hF_diff hF_bound g₁
  have hW_deriv0 := boundaryLayerGreenSol_deriv_zero hj hκ hCF hq hF_diff hF_bound g₁
  have hW_tendsto := boundaryLayerGreenSol_tendsto hj hκ hCF hq hF_bound g₁
  have hW_real_smooth : ContDiff ℝ (4 : ℕ∞) (fun x : ℝ ↦ W x) :=
    ((hW_diff.contDiff.restrict_scalars ℝ).of_le le_top).comp Complex.ofRealCLM.contDiff
  let v : ℝ → ℂ := fun x ↦ W x - w x
  have hv_deriv0 : HasDerivWithinAt v 0 (Ici 0) 0 := by
    have hd0 : HasDerivAt W g₁ (Complex.ofRealCLM 0) := by
      simpa [hW_deriv0] using (hW_diff 0).hasDerivAt
    have hdW : HasDerivAt (fun x : ℝ ↦ W x) g₁ 0 := by
      simpa [Function.comp_def] using hd0.comp (0 : ℝ) Complex.ofRealCLM.hasDerivAt
    convert hdW.hasDerivWithinAt.sub hw_deriv0 using 1
    exact (sub_self g₁).symm
  have hv_ode : ∀ x ∈ Ioi (0 : ℝ), iteratedDeriv 4 v x - κ ^ 2 * iteratedDeriv 2 v x = 0 := by
    intro x hx
    have hca : ContDiffAt ℝ 4 (fun t : ℝ ↦ W t) x := hW_real_smooth.contDiffAt
    have hcb : ContDiffAt ℝ 4 w x := hw_smooth.contDiffAt (isOpen_Ioi.mem_nhds hx)
    dsimp [v]
    rw [iteratedDeriv_sub_real_fun hca hcb (by omega),
      iteratedDeriv_sub_real_fun hca hcb (by omega),
      iteratedDeriv_comp_ofReal 4 hW_diff x, iteratedDeriv_comp_ofReal 2 hW_diff x]
    have h1 := hW_ode (x : ℂ); have h2 := hw_ode x hx
    linear_combination h1 - h2
  have hv_zero := boundaryLayerODE_unique_on_Ioi hκ
    (hW_real_smooth.contDiffOn.sub hw_smooth)
    (hW_real_smooth.continuous.continuousWithinAt.sub hw_cont0)
    hv_deriv0 hv_ode (by simpa [v] using hW_tendsto.sub hw_tendsto)
  exact ⟨W, hW_diff, fun x hx ↦ sub_eq_zero.mp (hv_zero x hx), hW_ode, hW_deriv0, hW_tendsto,
    boundaryLayerGreenSol_bound hj hκ hCF hq hF_bound g₁⟩

/-- Uniqueness on $\mathbb{C}$ of entire solutions to $w^{(4)} - \kappa^2 w^{(2)} = F$,
$w'(0) = g_1$, $\lim_{x \to \infty} w(x) = 0$ when $\mathrm{Re}(\kappa) > 0$. -/
theorem boundaryLayerODE_entire_unique {κ : ℂ} (hκ : 0 < κ.re) {F : ℂ → ℂ} {g₁ : ℂ}
    {W₁ W₂ : ℂ → ℂ} (hW₁ : Differentiable ℂ W₁) (hW₂ : Differentiable ℂ W₂)
    (hode₁ : ∀ z : ℂ, iteratedDeriv 4 W₁ z - κ ^ 2 * iteratedDeriv 2 W₁ z = F z)
    (hode₂ : ∀ z : ℂ, iteratedDeriv 4 W₂ z - κ ^ 2 * iteratedDeriv 2 W₂ z = F z)
    (hd₁ : deriv W₁ 0 = g₁) (hd₂ : deriv W₂ 0 = g₁)
    (ht₁ : Tendsto (fun x : ℝ ↦ W₁ x) atTop (nhds 0))
    (ht₂ : Tendsto (fun x : ℝ ↦ W₂ x) atTop (nhds 0)) :
    ∀ z : ℂ, W₁ z = W₂ z := by
  let V : ℂ → ℂ := fun z ↦ W₁ z - W₂ z
  have hV_diff : Differentiable ℂ V := hW₁.sub hW₂
  have hV_real_smooth : ContDiff ℝ (4 : ℕ∞) (fun x : ℝ ↦ V x) :=
    ((hV_diff.contDiff.restrict_scalars ℝ).of_le le_top).comp Complex.ofRealCLM.contDiff
  have hV_deriv0 : HasDerivWithinAt (fun x : ℝ ↦ V x) 0 (Ici 0) 0 := by
    have hda : HasDerivAt V 0 (Complex.ofRealCLM 0) := by
      have h1 : HasDerivAt W₁ g₁ 0 := hd₁ ▸ (hW₁ 0).hasDerivAt
      have h2 : HasDerivAt W₂ g₁ 0 := hd₂ ▸ (hW₂ 0).hasDerivAt
      simpa [V, sub_self] using h1.fun_sub h2
    simpa [Function.comp_def] using (hda.comp (0 : ℝ) Complex.ofRealCLM.hasDerivAt).hasDerivWithinAt
  have hV_ode : ∀ x ∈ Ioi (0 : ℝ),
      iteratedDeriv 4 (fun t : ℝ ↦ V t) x - κ ^ 2 * iteratedDeriv 2 (fun t : ℝ ↦ V t) x = 0 := by
    intro x _
    rw [iteratedDeriv_comp_ofReal 4 hV_diff x, iteratedDeriv_comp_ofReal 2 hV_diff x]
    have h4 : iteratedDeriv 4 V (x : ℂ) = iteratedDeriv 4 W₁ x - iteratedDeriv 4 W₂ x :=
      iteratedDeriv_sub hW₁.contDiff.contDiffAt hW₂.contDiff.contDiffAt
    have h2 : iteratedDeriv 2 V (x : ℂ) = iteratedDeriv 2 W₁ x - iteratedDeriv 2 W₂ x :=
      iteratedDeriv_sub hW₁.contDiff.contDiffAt hW₂.contDiff.contDiffAt
    rw [h4, h2]
    linear_combination hode₁ (x : ℂ) - hode₂ (x : ℂ)
  have hV_zero_Ici := boundaryLayerODE_unique_on_Ioi hκ hV_real_smooth.contDiffOn
    hV_real_smooth.continuous.continuousWithinAt hV_deriv0 hV_ode
    (by simpa [V] using ht₁.sub ht₂)
  have hV_an : AnalyticOnNhd ℂ V univ := fun z _ ↦ hV_diff.analyticAt z
  have hV_eq_zero : EqOn V 0 univ := by
    refine hV_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ (1 : ℂ)) ?_
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let r : ℝ := 1 + min (ε / 2) 1
    have hr_pos : 0 < min (ε / 2) 1 := lt_min (by positivity) zero_lt_one
    have hr1_sub : r - 1 = min (ε / 2) 1 := by dsimp [r]; ring
    have hr_mem : (r : ℂ) ∈ U := hball ⟨by
      rw [Metric.mem_ball, Complex.dist_eq,
        show (r : ℂ) - 1 = ((min (ε / 2) 1 : ℝ) : ℂ) by rw [← hr1_sub]; push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      linarith [min_le_left (ε / 2) 1], by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.one_re, r] at hre
      linarith⟩
    exact ⟨(r : ℂ), hr_mem, hV_zero_Ici r (Set.mem_Ici.mpr (by dsimp [r]; linarith))⟩
  intro z
  exact sub_eq_zero.mp (hV_eq_zero (mem_univ z))

private theorem hasDerivAt_conj_comp_conj {H : ℂ → ℂ} {z : ℂ} (hH : DifferentiableAt ℂ H (star z)) :
    HasDerivAt (fun w : ℂ ↦ star (H (star w))) (star (deriv H (star z))) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (slope H (star z)) (𝓝[≠] (star z)) (𝓝 (deriv H (star z))) :=
    hH.hasDerivAt.tendsto_slope
  have hcont : Tendsto (fun w : ℂ ↦ star w) (𝓝[≠] z) (𝓝[≠] (star z)) := by
    refine (Complex.conjCLE.continuous.continuousWithinAt).tendsto_nhdsWithin ?_
    intro w hw
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
    exact fun h ↦ hw (star_injective h)
  have hcomp : Tendsto (fun w : ℂ ↦ star (slope H (star z) (star w))) (𝓝[≠] z)
      (𝓝 (star (deriv H (star z)))) :=
    (Complex.conjCLE.continuous.tendsto _).comp (h1.comp hcont)
  refine hcomp.congr fun w ↦ ?_
  simp only [slope_def_field, RCLike.star_def, map_div₀, map_sub, Complex.conj_conj]

private theorem differentiable_conj_comp_conj {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    Differentiable ℂ (fun w : ℂ ↦ star (H (star w))) :=
  fun z ↦ (hasDerivAt_conj_comp_conj (hH (star z))).differentiableAt

private theorem iteratedDeriv_conj_comp_conj {H : ℂ → ℂ} (hH : Differentiable ℂ H) (n : ℕ)
    (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ star (H (star w))) z = star (iteratedDeriv n H (star z)) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv n (fun w : ℂ ↦ star (H (star w))) =
        fun w : ℂ ↦ star (iteratedDeriv n H (star w)) from funext (ih ·)]
    exact (hasDerivAt_conj_comp_conj (differentiable_iteratedDeriv_complex hH n (star z))).deriv

/-- If $\kappa > 0$, $g_1 \in \mathbb{R}$, and $F(\mathbb{R}) \subseteq \mathbb{R}$, then
`boundaryLayerGreenSol κ F g₁` is real-valued along $\mathbb{R}$ (and in fact satisfies
Schwarz reflection $\overline{W(\bar{z})} = W(z)$ on $\mathbb{C}$). -/
theorem boundaryLayerGreenSol_im_ofReal_eq_zero {j : ℕ} (hj : 1 ≤ j) {κ : ℝ} (hκ : 0 < κ)
    {C_F q : ℝ} (hCF : 0 < C_F) (hq : 4 * (j : ℝ) / κ < q)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤
      C_F * Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (hF_real : ∀ r : ℝ, (F (r : ℂ)).im = 0) (g₁ : ℝ) (x : ℝ) :
    (boundaryLayerGreenSol (κ : ℂ) F (g₁ : ℂ) (x : ℂ)).im = 0 := by
  have hκc : 0 < (κ : ℂ).re := by simpa using hκ
  have hκ_norm : ‖(κ : ℂ)‖ = κ := by rw [Complex.norm_real, Real.norm_of_nonneg hκ.le]
  have hq' : 4 * (j : ℝ) / ‖(κ : ℂ)‖ < q := by rw [hκ_norm]; exact hq
  let W : ℂ → ℂ := boundaryLayerGreenSol (κ : ℂ) F (g₁ : ℂ)
  have hW_diff := boundaryLayerGreenSol_differentiable hj hκc hCF hq' hF_diff hF_bound (g₁ : ℂ)
  have hW_ode := boundaryLayerGreenSol_ode hj hκc hCF hq' hF_diff hF_bound (g₁ : ℂ)
  have hW_deriv0 := boundaryLayerGreenSol_deriv_zero hj hκc hCF hq' hF_diff hF_bound (g₁ : ℂ)
  have hW_tendsto := boundaryLayerGreenSol_tendsto hj hκc hCF hq' hF_bound (g₁ : ℂ)
  let Fc : ℂ → ℂ := fun z ↦ star (F (star z))
  have hFc_diff : Differentiable ℂ Fc := differentiable_conj_comp_conj hF_diff
  have hFc_eq : ∀ z : ℂ, Fc z = F z := by
    have hdiff_an : AnalyticOnNhd ℂ (fun z ↦ Fc z - F z) univ := fun z _ ↦
      (hFc_diff.sub hF_diff).analyticAt z
    have hzero : EqOn (fun z ↦ Fc z - F z) 0 univ := by
      refine hdiff_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (mem_univ (0 : ℂ)) ?_
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
      let r : ℝ := min (ε / 2) 1
      have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
      refine ⟨(r : ℂ), hball ⟨by
        rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
        dsimp [r]; linarith [min_le_left (ε / 2) 1], by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re, Complex.zero_re] at hre
        linarith⟩, ?_⟩
      simp only [Fc, Complex.conj_ofReal, RCLike.star_def, sub_eq_zero]
      exact Complex.ext rfl (by simp [hF_real r])
    intro z
    exact sub_eq_zero.mp (hzero (mem_univ z))
  let Wc : ℂ → ℂ := fun z ↦ star (W (star z))
  have hWc_diff : Differentiable ℂ Wc := differentiable_conj_comp_conj hW_diff
  have hWc_ode : ∀ z : ℂ, iteratedDeriv 4 Wc z - (κ : ℂ) ^ 2 * iteratedDeriv 2 Wc z = F z := by
    intro z
    rw [iteratedDeriv_conj_comp_conj hW_diff 4 z, iteratedDeriv_conj_comp_conj hW_diff 2 z,
      ← hFc_eq z]
    have hst : star (iteratedDeriv 4 W (star z)) - (κ : ℂ) ^ 2 * star (iteratedDeriv 2 W (star z)) =
        star (iteratedDeriv 4 W (star z) - (κ : ℂ) ^ 2 * iteratedDeriv 2 W (star z)) := by
      simp [RCLike.star_def, Complex.conj_ofReal]
    rw [hst, hW_ode (star z)]
  have hWc_deriv0 : deriv Wc 0 = (g₁ : ℂ) := by
    have hd := (hasDerivAt_conj_comp_conj (hW_diff (star 0))).deriv
    simpa [Wc, hW_deriv0, RCLike.star_def, Complex.conj_ofReal] using hd
  have hWc_tendsto : Tendsto (fun t : ℝ ↦ Wc t) atTop (nhds 0) := by
    have hconj : Tendsto (fun t : ℝ ↦ star (W (t : ℂ))) atTop (nhds (star (0 : ℂ))) :=
      continuous_star.continuousAt.tendsto.comp hW_tendsto
    simpa [Wc, Complex.conj_ofReal] using hconj
  have hW_eq := boundaryLayerODE_entire_unique hκc hWc_diff hW_diff hWc_ode hW_ode
    hWc_deriv0 hW_deriv0 hWc_tendsto hW_tendsto (x : ℂ)
  have hstar : star (W (x : ℂ)) = W (x : ℂ) := by
    simpa [Wc, RCLike.star_def, Complex.conj_ofReal] using hW_eq
  have him : (star (W (x : ℂ))).im = (W (x : ℂ)).im := congrArg Complex.im hstar
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- Explicit-constant Proposition 3 (`\label{prop:lem_aux2}`) returning the explicit constant
`max (9 / (2 * ‖κ‖ ^ 3)) 1` depending only on $\kappa$, plus real-valuedness along
$\mathbb{R}$ when $\kappa \in \mathbb{R}_{>0}$, $g_1 \in \mathbb{R}$, and
$F(\mathbb{R}) \subseteq \mathbb{R}$. -/
theorem prop_lem_aux2_explicit {j : ℕ} (hj : 1 ≤ j) {κ : ℂ} (hκ : 0 < κ.re)
    {C_F q : ℝ} (hCF : 0 < C_F) (hq : 4 * (j : ℝ) / ‖κ‖ < q)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (g₁ : ℂ) :
    let W := boundaryLayerGreenSol κ F g₁
    Differentiable ℂ W ∧
    (∀ z : ℂ, iteratedDeriv 4 W z - κ ^ 2 * iteratedDeriv 2 W z = F z) ∧
    deriv W 0 = g₁ ∧
    Tendsto (fun x : ℝ ↦ W x) atTop (nhds 0) ∧
    ∀ z : ℂ,
      ‖W z‖ ≤ max (9 / (2 * ‖κ‖ ^ 3)) 1 *
        (C_F / (2 * (j : ℝ)) * (q + ‖z‖) ^ (2 * j) + ‖g₁‖ / ‖κ‖) *
        Real.exp (-(κ * z).re) :=
  ⟨boundaryLayerGreenSol_differentiable hj hκ hCF hq hF_diff hF_bound g₁,
   boundaryLayerGreenSol_ode hj hκ hCF hq hF_diff hF_bound g₁,
   boundaryLayerGreenSol_deriv_zero hj hκ hCF hq hF_diff hF_bound g₁,
   boundaryLayerGreenSol_tendsto hj hκ hCF hq hF_bound g₁,
   boundaryLayerGreenSol_norm_le hj hκ hCF hq hF_bound g₁⟩

end

end Papers.arxiv_2311_06849
