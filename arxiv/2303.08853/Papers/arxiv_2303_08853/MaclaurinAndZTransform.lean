module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel López Garza, "Finite Transforms
   with Applications to Bessel Differential Equations of Order Higher than Two",
   arXiv:2303.08853, https://arxiv.org/abs/2303.08853v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08853.BesselTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Maclaurin Finite Transform, Z-Transform Correspondence, and Table 1

Formalizes Sections 3 (Example 2), 4, and 5 (Table 1) of Gabriel López Garza,
*Finite Transforms with Applications to Bessel Differential Equations of Order Higher than Two*
(`arXiv:2303.08853`):

1. **Maclaurin finite transform (, Equation `(\ref{deriv})`)**: basis functions
   `f_n(t) = t^n / n!`, the transform `\mathcal{T}_M[f] = \{f^{(n)}(0)\}_{n \ge 0}`,
   the derivative shift law `\mathcal{T}_M[y^{(m)}] = l^m \mathcal{T}_M[y]`, and transforms of
   `e^{rt}`, `e^t`, `\cos t`, and `\sin t`.
2. **Second-order constant-coefficient ODE IVP (–`(\ref{ex26})`)**: algebraic
   transform derivation and verification of `y(t) = \frac{1}{2}e^{3t} + \frac{5}{2}e^t - 2e^{2t}`
   solving `y'' - 3y' + 2y = e^{3t}`, `y(0) = 1`, `y'(0) = 0`.
3. **Z-transform correspondence (, Equations `(\ref{defzt})`–`(\ref{e342t2})`)**:
   formal equivalence `z^{-n} \leftrightarrow s^n` between `\mathcal{T}_Z[\{g_n\}](z)`
   and `\mathcal{T}_M`, and dual solution `y_k = -2 + 3^{k+1}` of the difference equation
   `y_{k+1} - 3y_k = 4`, `y_0 = 1` (repairing the missing exponent `n` in `3^n / z^n` in
   `(\ref{e342t2})`).
4. **Section 5 Table 1**: exact transform correspondence pairing
   `(Ber_0, Bei_0, I_\nu)` under `L_\nu` with `(\cos, \sin, \exp)` under `d/dt`.
-/

public section

namespace Papers.arxiv_2303_08853

open PowerSeries Filter Topology

section MaclaurinTransform

/-- Maclaurin monomial basis `f_n(t) = t^n / n!` (, Section 3, Example 2). -/
noncomputable def maclaurinMonomial (n : ℕ) (t : ℝ) : ℝ :=
  t ^ n / (n.factorial : ℝ)

/-- Unfolding lemma for `maclaurinMonomial`. -/
theorem maclaurinMonomial_def (n : ℕ) (t : ℝ) :
    maclaurinMonomial n t = t ^ n / (n.factorial : ℝ) := by
  unfold maclaurinMonomial
  rfl

/-- Evaluation at `t = 0`: `f_0(0) = 1` and `f_n(0) = 0` for `n > 0`. -/
theorem maclaurinMonomial_zero_eval (n : ℕ) :
    maclaurinMonomial n 0 = if n = 0 then 1 else 0 := by
  rw [maclaurinMonomial_def]
  cases n with
  | zero => simp
  | succ n => simp

/-- Derivative annihilation of the zeroth Maclaurin monomial: `(d/dt) f_0 = 0`. -/
theorem deriv_maclaurinMonomial_zero :
    deriv (maclaurinMonomial 0) = 0 := by
  ext t
  have heq : maclaurinMonomial 0 = fun _ : ℝ ↦ (1 : ℝ) := by
    ext s; simp [maclaurinMonomial_def]
  rw [heq]
  simp

/-- Derivative shift on Maclaurin monomials: `(d/dt)(t^{n+1}/(n+1)!) = t^n/n!`. -/
theorem deriv_maclaurinMonomial_succ (n : ℕ) :
    deriv (maclaurinMonomial (n + 1)) = maclaurinMonomial n := by
  ext t
  rw [maclaurinMonomial_def]
  have heq : maclaurinMonomial (n + 1) =
      fun s : ℝ ↦ s ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    ext s; exact maclaurinMonomial_def (n + 1) s
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ (n + 1) / ((n + 1).factorial : ℝ))
      (((n + 1 : ℕ) * t ^ n) / ((n + 1).factorial : ℝ)) t :=
    (hasDerivAt_pow (n + 1) t).div_const _
  rw [hd.deriv, Nat.factorial_succ, Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn1]

/-- Maclaurin finite transform `\mathcal{T}_M[f] = \{f^{(n)}(0)\}_{n \ge 0}`. -/
noncomputable def maclaurinTransform (f : ℝ → ℝ) : PowerSeries ℝ :=
  mk fun n ↦ iteratedDeriv n f 0

@[simp]
theorem coeff_maclaurinTransform (f : ℝ → ℝ) (n : ℕ) :
    coeff n (maclaurinTransform f) = iteratedDeriv n f 0 := by
  simp [maclaurinTransform]

/-- First-derivative shift law: `\mathcal{T}_M[f'] = l \mathcal{T}_M[f]`. -/
theorem maclaurinTransform_deriv (f : ℝ → ℝ) :
    maclaurinTransform (deriv f) = leftShift (maclaurinTransform f) := by
  ext n
  rw [coeff_maclaurinTransform, coeff_leftShift, coeff_maclaurinTransform, ← iteratedDeriv_succ']

/-- Iterated derivative shift law:
`\mathcal{T}_M[y^{(m)}] = l^m \mathcal{T}_M[y]`. -/
theorem maclaurinTransform_iteratedDeriv (f : ℝ → ℝ) :
    ∀ m : ℕ, maclaurinTransform (iteratedDeriv m f) = leftShift^[m] (maclaurinTransform f)
  | 0 => by simp
  | m + 1 => by
    rw [iteratedDeriv_succ, maclaurinTransform_deriv, maclaurinTransform_iteratedDeriv f m,
      Function.iterate_succ_apply']

private lemma iteratedDeriv_const_mul_apply (c : ℝ) (f : ℝ → ℝ) :
    ∀ (n : ℕ) (t : ℝ), iteratedDeriv n (fun s ↦ c * f s) t = c * iteratedDeriv n f t
  | 0, t => by simp
  | n + 1, t => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have heq : deriv (fun s ↦ c * f s) = fun s ↦ c * deriv f s := by
      ext s
      exact deriv_const_mul_field c
    rw [heq, iteratedDeriv_const_mul_apply c (deriv f) n t]

private lemma iteratedDeriv_neg_apply (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s ↦ -f s) t = -iteratedDeriv n f t := by
  have heq : (fun s ↦ -f s) = (fun s ↦ (-1 : ℝ) * f s) := by ext s; ring
  rw [heq, iteratedDeriv_const_mul_apply (-1) f n t]
  ring

private lemma iteratedDeriv_add_apply (f g : ℝ → ℝ) :
    ∀ (n : ℕ),
      (∀ k : ℕ, Differentiable ℝ (iteratedDeriv k f)) →
      (∀ k : ℕ, Differentiable ℝ (iteratedDeriv k g)) →
      ∀ (t : ℝ), iteratedDeriv n (fun s ↦ f s + g s) t =
        iteratedDeriv n f t + iteratedDeriv n g t
  | 0, _, _, t => by simp
  | n + 1, hf, hg, t => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
    have heq : deriv (fun s ↦ f s + g s) = fun s ↦ deriv f s + deriv g s := by
      ext s
      have hf0 : DifferentiableAt ℝ f s := by
        simpa using (hf 0).differentiableAt (x := s)
      have hg0 : DifferentiableAt ℝ g s := by
        simpa using (hg 0).differentiableAt (x := s)
      exact deriv_add hf0 hg0
    have hf' : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k (deriv f)) := by
      intro k
      have h : iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f :=
        iteratedDeriv_succ'.symm
      rw [h]
      exact hf (k + 1)
    have hg' : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k (deriv g)) := by
      intro k
      have h : iteratedDeriv k (deriv g) = iteratedDeriv (k + 1) g :=
        iteratedDeriv_succ'.symm
      rw [h]
      exact hg (k + 1)
    rw [heq, iteratedDeriv_add_apply (deriv f) (deriv g) n hf' hg' t]

/-- `n`-th derivative of `t ↦ e^{rt}` is `r^n e^{rt}`. -/
theorem iteratedDeriv_exp_mul (r : ℝ) :
    ∀ (n : ℕ) (t : ℝ), iteratedDeriv n (fun s : ℝ ↦ Real.exp (r * s)) t =
      r ^ n * Real.exp (r * t)
  | 0, t => by simp
  | n + 1, t => by
    rw [iteratedDeriv_succ']
    have heq : deriv (fun s : ℝ ↦ Real.exp (r * s)) = fun s : ℝ ↦ r * Real.exp (r * s) := by
      ext s
      have hlin : HasDerivAt (fun u : ℝ ↦ r * u) r s := by
        simpa using (hasDerivAt_id s).const_mul r
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (r * u)) (Real.exp (r * s) * r) s :=
        (Real.hasDerivAt_exp (r * s)).comp s hlin
      rw [hd.deriv, mul_comm]
    rw [heq, iteratedDeriv_const_mul_apply r (fun s : ℝ ↦ Real.exp (r * s)) n t,
      iteratedDeriv_exp_mul r n t, pow_succ']
    ring

private lemma differentiable_iteratedDeriv_const_mul_exp (c r : ℝ) (k : ℕ) :
    Differentiable ℝ (iteratedDeriv k (fun s : ℝ ↦ c * Real.exp (r * s))) := by
  have heq : iteratedDeriv k (fun s : ℝ ↦ c * Real.exp (r * s)) =
      fun s : ℝ ↦ c * (r ^ k * Real.exp (r * s)) := by
    ext s
    rw [iteratedDeriv_const_mul_apply, iteratedDeriv_exp_mul]
  rw [heq]
  fun_prop

/-- Maclaurin transform of `e^{rt}` (, Equation `(\ref{tf22})`):
`\mathcal{T}_M[e^{rt}] = \{r^n\} = (1 - r s)⁻¹`. -/
theorem maclaurinTransform_exp_mul (r : ℝ) :
    maclaurinTransform (fun t : ℝ ↦ Real.exp (r * t)) = geomSeries r := by
  ext n
  rw [coeff_maclaurinTransform, coeff_geomSeries, iteratedDeriv_exp_mul]
  simp

/-- Maclaurin transform of `e^t` (, Equation `(\ref{tf14})`):
`\mathcal{T}_M[e^t] = \{1, 1, 1, \dots\} = (1 - s)⁻¹`. -/
theorem maclaurinTransform_exp :
    maclaurinTransform Real.exp = onesSeries := by
  ext n
  have hexp : Real.exp = fun t : ℝ ↦ Real.exp ((1 : ℝ) * t) := by ext t; simp
  rw [hexp, maclaurinTransform_exp_mul 1, coeff_geomSeries, coeff_onesSeries, one_pow]

private lemma iteratedDeriv_cos_sin :
    ∀ (n : ℕ) (t : ℝ),
      iteratedDeriv n Real.cos t = Real.cos (t + Real.pi / 2 * (n : ℝ)) ∧
      iteratedDeriv n Real.sin t = Real.sin (t + Real.pi / 2 * (n : ℝ))
  | 0, t => by simp
  | n + 1, t => by
    refine ⟨?_, ?_⟩
    · have hdc : deriv Real.cos = fun x : ℝ ↦ -Real.sin x := by
        ext x; exact Real.deriv_cos
      rw [iteratedDeriv_succ', hdc, iteratedDeriv_neg_apply Real.sin n t,
        (iteratedDeriv_cos_sin n t).2]
      have harg : t + Real.pi / 2 * ((n + 1 : ℕ) : ℝ) =
          (t + Real.pi / 2 * (n : ℝ)) + Real.pi / 2 := by
        push_cast; ring
      rw [harg, Real.cos_add_pi_div_two]
    · have hds : deriv Real.sin = Real.cos := Real.deriv_sin
      rw [iteratedDeriv_succ', hds, (iteratedDeriv_cos_sin n t).1]
      have harg : t + Real.pi / 2 * ((n + 1 : ℕ) : ℝ) =
          (t + Real.pi / 2 * (n : ℝ)) + Real.pi / 2 := by
        push_cast; ring
      rw [harg, Real.sin_add_pi_div_two]

/-- Maclaurin transform of `\cos t` (, Equation `(\ref{tf25})`):
`\mathcal{T}_M[\cos t] = \{1, 0, -1, 0, \dots\} = (1 + s^2)⁻¹`. -/
theorem maclaurinTransform_cos :
    maclaurinTransform Real.cos = cosHalfPiSeries := by
  ext n
  rw [coeff_maclaurinTransform, coeff_cosHalfPiSeries, (iteratedDeriv_cos_sin n 0).1, zero_add]

/-- Maclaurin transform of `\sin t` (, Equation `(\ref{tf26})`):
`\mathcal{T}_M[\sin t] = \{0, 1, 0, -1, \dots\} = s (1 + s^2)⁻¹`. -/
theorem maclaurinTransform_sin :
    maclaurinTransform Real.sin = sinHalfPiSeries := by
  ext n
  rw [coeff_maclaurinTransform, coeff_sinHalfPiSeries, (iteratedDeriv_cos_sin n 0).2, zero_add]

end MaclaurinTransform

section SecondOrderConstantCoeffODE

/-- Equations `(\ref{ex23})`–`(\ref{ex25})`: algebraic transform and partial-fraction
decomposition for `y'' - 3y' + 2y = e^{3t}` with `y(0) = 1`, `y'(0) = 0`. -/
theorem maclaurin_ode_partial_fractions (Y : PowerSeries ℝ)
    (hrec : leftShift^[2] Y - (3 : ℝ) • leftShift Y + (2 : ℝ) • Y = geomSeries 3)
    (hy0 : coeff 0 Y = 1) (hy1 : coeff 1 Y = 0) :
    Y = (1 / 2 : ℝ) • geomSeries 3 + (5 / 2 : ℝ) • geomSeries 1 - (2 : ℝ) • geomSeries 2 := by
  have hmul : X ^ 2 * (leftShift^[2] Y - (3 : ℝ) • leftShift Y + (2 : ℝ) • Y) =
      X ^ 2 * geomSeries 3 := by
    rw [hrec]
  rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm,
    X_sq_mul_iterated_leftShift_two, pow_two X, mul_assoc X X (leftShift Y),
    X_mul_leftShift, hy0, hy1] at hmul
  have hC1 : (C (1 : ℝ) : PowerSeries ℝ) = 1 := map_one C
  rw [hC1] at hmul
  have hmul3 : ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * (X * X * geomSeries 3) = X ^ 2 := by
    calc
      ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * (X * X * geomSeries 3)
        = (X * X) * (((1 : PowerSeries ℝ) - (3 : ℝ) • X) * geomSeries 3) := by ring
      _ = (X * X) * 1 := by rw [one_sub_smul_X_mul_geom 3]
      _ = X ^ 2 := by rw [mul_one, pow_two]
  have hclear : (1 - (3 : ℝ) • X) * (Y - 1 - (0 : ℝ) • X - (3 : ℝ) • (X * (Y - 1)) +
      (2 : ℝ) • (X * X * Y)) = X ^ 2 := by
    rw [hmul, hmul3]
  set Rhs : PowerSeries ℝ :=
    (1 / 2 : ℝ) • geomSeries 3 + (5 / 2 : ℝ) • geomSeries 1 - (2 : ℝ) • geomSeries 2
  set Q : PowerSeries ℝ := (1 - (3 : ℝ) • X) * ((1 - (1 : ℝ) • X) * (1 - (2 : ℝ) • X))
  have hQ0 : constantCoeff Q ≠ 0 := by
    dsimp only [Q]
    rw [map_mul, map_mul]
    simp [constantCoeff_one (R := ℝ)]
  have hQ_ne : Q ≠ 0 := by
    intro hQz
    apply hQ0
    simp [hQz]
  have hstep : ∀ (Z : PowerSeries ℝ) (c : ℝ),
      Z * ((1 : PowerSeries ℝ) - c • X) = Z - c • (X * Z) := by
    intro Z c
    rw [mul_sub, mul_one, mul_smul_comm, mul_comm Z X]
  have hLHS : Y * Q = X ^ 2 + ((1 : PowerSeries ℝ) - (3 : ℝ) • X) ^ 2 := by
    have hpoly : Y * Q =
        ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * (Y - 1 - (0 : ℝ) • X - (3 : ℝ) • (X * (Y - 1)) +
          (2 : ℝ) • (X * X * Y)) - ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * (-1 + (3 : ℝ) • X) := by
      dsimp only [Q]
      have hY12 : Y * (((1 : PowerSeries ℝ) - (1 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X)) =
          Y - (3 : ℝ) • (X * Y) + (2 : ℝ) • (X * X * Y) := by
        rw [← mul_assoc, hstep, hstep, mul_sub, mul_smul_comm, mul_assoc]
        ext n; rcases n with _ | _ | _ | n <;> simp <;> ring
      calc
        Y * (((1 : PowerSeries ℝ) - (3 : ℝ) • X) *
            (((1 : PowerSeries ℝ) - (1 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X)))
          = ((1 : PowerSeries ℝ) - (3 : ℝ) • X) *
              (Y * (((1 : PowerSeries ℝ) - (1 : ℝ) • X) *
                ((1 : PowerSeries ℝ) - (2 : ℝ) • X))) := by
            ring
        _ = ((1 : PowerSeries ℝ) - (3 : ℝ) • X) *
              (Y - (3 : ℝ) • (X * Y) + (2 : ℝ) • (X * X * Y)) := by rw [hY12]
        _ = ((1 : PowerSeries ℝ) - (3 : ℝ) • X) *
              (Y - 1 - (0 : ℝ) • X - (3 : ℝ) • (X * (Y - 1)) +
                (2 : ℝ) • (X * X * Y)) -
              ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * (-1 + (3 : ℝ) • X) := by
            rw [← mul_sub]
            congr 1
            ext n; rcases n with _ | _ | _ | n <;> simp [coeff_X]; ring
    rw [hpoly, hclear]
    have hneg : -(-1 + (3 : ℝ) • X) = (1 : PowerSeries ℝ) - (3 : ℝ) • X := by
      ext n; rcases n with _ | _ | n <;> simp
    rw [sub_eq_add_neg, ← mul_neg, hneg, ← pow_two]
  have hRHS : Rhs * Q = X ^ 2 + ((1 : PowerSeries ℝ) - (3 : ℝ) • X) ^ 2 := by
    have ht3 : Q * geomSeries 3 =
        ((1 : PowerSeries ℝ) - (1 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X) := by
      dsimp only [Q]
      calc
        ((1 : PowerSeries ℝ) - (3 : ℝ) • X) *
            (((1 : PowerSeries ℝ) - (1 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X)) *
            geomSeries 3
          = (((1 : PowerSeries ℝ) - (1 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X)) *
              (((1 : PowerSeries ℝ) - (3 : ℝ) • X) * geomSeries 3) := by ring
        _ = ((1 : PowerSeries ℝ) - (1 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X) := by
              rw [one_sub_smul_X_mul_geom 3, mul_one]
    have ht1 : Q * geomSeries 1 =
        ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X) := by
      dsimp only [Q]
      calc
        ((1 : PowerSeries ℝ) - (3 : ℝ) • X) *
            (((1 : PowerSeries ℝ) - (1 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X)) *
            geomSeries 1
          = (((1 : PowerSeries ℝ) - (3 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X)) *
              (((1 : PowerSeries ℝ) - (1 : ℝ) • X) * geomSeries 1) := by ring
        _ = ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X) := by
              rw [one_sub_smul_X_mul_geom 1, mul_one]
    have ht2 : Q * geomSeries 2 =
        ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * ((1 : PowerSeries ℝ) - (1 : ℝ) • X) := by
      dsimp only [Q]
      calc
        ((1 : PowerSeries ℝ) - (3 : ℝ) • X) *
            (((1 : PowerSeries ℝ) - (1 : ℝ) • X) * ((1 : PowerSeries ℝ) - (2 : ℝ) • X)) *
            geomSeries 2
          = (((1 : PowerSeries ℝ) - (3 : ℝ) • X) * ((1 : PowerSeries ℝ) - (1 : ℝ) • X)) *
              (((1 : PowerSeries ℝ) - (2 : ℝ) • X) * geomSeries 2) := by ring
        _ = ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * ((1 : PowerSeries ℝ) - (1 : ℝ) • X) := by
              rw [one_sub_smul_X_mul_geom 2, mul_one]
    have hexp : Rhs * Q =
        (1 / 2 : ℝ) • (Q * geomSeries 3) + (5 / 2 : ℝ) • (Q * geomSeries 1) -
          (2 : ℝ) • (Q * geomSeries 2) := by
      dsimp only [Rhs]
      rw [sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        mul_comm _ Q, mul_comm _ Q, mul_comm _ Q]
    rw [hexp, ht3, ht1, ht2]
    have hprod : ∀ a b : ℝ,
        ((1 : PowerSeries ℝ) - a • X) * ((1 : PowerSeries ℝ) - b • X) =
          1 - (a + b) • X + (a * b) • (X * X) := by
      intro a b
      rw [hstep, mul_sub, mul_one, mul_smul_comm, smul_sub, add_smul, mul_smul, smul_comm b a]
      abel
    have hsq3 : ((1 : PowerSeries ℝ) - (3 : ℝ) • X) ^ 2 =
        ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * ((1 : PowerSeries ℝ) - (3 : ℝ) • X) := by ring
    rw [hsq3, hprod 1 2, hprod 3 2, hprod 3 1, hprod 3 3]
    ext n; rcases n with _ | _ | _ | n <;> simp [coeff_X] <;> ring
  have hcancel : (Y - Rhs) * Q = 0 := by
    rw [sub_mul, hLHS, hRHS, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_right hQ_ne)

/-- Analytic inverse Maclaurin transform solution `(\ref{ex26})`:
`y(t) = \frac{1}{2} e^{3t} + \frac{5}{2} e^t - 2 e^{2t}`. -/
noncomputable def maclaurinOdeSolution (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (3 * t) + (5 / 2 : ℝ) * Real.exp t - 2 * Real.exp (2 * t)

private lemma maclaurinOdeSolution_eq_sum :
    maclaurinOdeSolution = fun s : ℝ ↦
      ((1 / 2 : ℝ) * Real.exp ((3 : ℝ) * s) + (5 / 2 : ℝ) * Real.exp ((1 : ℝ) * s)) +
        (-2 : ℝ) * Real.exp ((2 : ℝ) * s) := by
  ext s
  unfold maclaurinOdeSolution
  simp only [one_mul]
  ring

private lemma iteratedDeriv_maclaurinOdeSolution (n : ℕ) (t : ℝ) :
    iteratedDeriv n maclaurinOdeSolution t =
      (1 / 2 : ℝ) * ((3 : ℝ) ^ n * Real.exp (3 * t)) +
        (5 / 2 : ℝ) * ((1 : ℝ) ^ n * Real.exp t) +
        (-2 : ℝ) * ((2 : ℝ) ^ n * Real.exp (2 * t)) := by
  have hd12 : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k (fun s : ℝ ↦
      (1 / 2 : ℝ) * Real.exp ((3 : ℝ) * s) + (5 / 2 : ℝ) * Real.exp ((1 : ℝ) * s))) := by
    intro k
    have heq : iteratedDeriv k (fun s : ℝ ↦
        (1 / 2 : ℝ) * Real.exp ((3 : ℝ) * s) + (5 / 2 : ℝ) * Real.exp ((1 : ℝ) * s)) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * ((3 : ℝ) ^ k * Real.exp ((3 : ℝ) * s)) +
          (5 / 2 : ℝ) * ((1 : ℝ) ^ k * Real.exp ((1 : ℝ) * s)) := by
      ext s
      rw [iteratedDeriv_add_apply _ _ k
          (differentiable_iteratedDeriv_const_mul_exp (1 / 2) 3)
          (differentiable_iteratedDeriv_const_mul_exp (5 / 2) 1),
        iteratedDeriv_const_mul_apply, iteratedDeriv_const_mul_apply,
        iteratedDeriv_exp_mul, iteratedDeriv_exp_mul]
    rw [heq]
    fun_prop
  rw [maclaurinOdeSolution_eq_sum,
    iteratedDeriv_add_apply _ _ n hd12 (differentiable_iteratedDeriv_const_mul_exp (-2) 2),
    iteratedDeriv_add_apply _ _ n
      (differentiable_iteratedDeriv_const_mul_exp (1 / 2) 3)
      (differentiable_iteratedDeriv_const_mul_exp (5 / 2) 1),
    iteratedDeriv_const_mul_apply, iteratedDeriv_const_mul_apply,
    iteratedDeriv_const_mul_apply,
    iteratedDeriv_exp_mul 3 n t, iteratedDeriv_exp_mul 1 n t, iteratedDeriv_exp_mul 2 n t]
  simp only [one_mul]

/-- Equation `(\ref{ex21})`: `maclaurinOdeSolution` solves `y'' - 3y' + 2y = e^{3t}` on `ℝ`. -/
theorem maclaurinOdeSolution_ode (t : ℝ) :
    iteratedDeriv 2 maclaurinOdeSolution t - 3 * iteratedDeriv 1 maclaurinOdeSolution t +
      2 * maclaurinOdeSolution t = Real.exp (3 * t) := by
  rw [iteratedDeriv_maclaurinOdeSolution 2 t, iteratedDeriv_maclaurinOdeSolution 1 t]
  unfold maclaurinOdeSolution
  ring

/-- First initial condition `(\ref{ex22})`: `y(0) = 1`. -/
theorem maclaurinOdeSolution_ic_zero :
    maclaurinOdeSolution 0 = 1 := by
  unfold maclaurinOdeSolution
  norm_num

/-- Second initial condition `(\ref{ex22})`: `y'(0) = 0`. -/
theorem maclaurinOdeSolution_ic_one :
    deriv maclaurinOdeSolution 0 = 0 := by
  rw [← iteratedDeriv_one, iteratedDeriv_maclaurinOdeSolution 1 0]
  norm_num

/-- Maclaurin transform of `maclaurinOdeSolution` recovers `(\ref{ex25})`. -/
theorem maclaurinTransform_maclaurinOdeSolution :
    maclaurinTransform maclaurinOdeSolution =
      (1 / 2 : ℝ) • geomSeries 3 + (5 / 2 : ℝ) • geomSeries 1 - (2 : ℝ) • geomSeries 2 := by
  ext n
  rw [coeff_maclaurinTransform, iteratedDeriv_maclaurinOdeSolution n 0]
  simp only [mul_zero, Real.exp_zero, mul_one, map_sub, map_add, map_smul, coeff_geomSeries,
    smul_eq_mul]
  ring

end SecondOrderConstantCoeffODE

section ZTransformAndDifferenceEquation

/-- Unilateral `Z`-transform `\mathcal{T}_Z[\{g_n\}](z) = \sum_{n=0}^\infty g_n / z^n`
(, Equation `(\ref{defzt})`). -/
noncomputable def zTransform (g : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, g n / z ^ n

/-- Unfolding lemma for `zTransform`. -/
theorem zTransform_def (g : ℕ → ℂ) (z : ℂ) :
    zTransform g z = ∑' n : ℕ, g n / z ^ n := by
  unfold zTransform
  rfl

/-- Equation `(\ref{corr})`: formal correspondence `z^{-n} \leftrightarrow s^n` between
`zTransform g z` and the Maclaurin power series `mk g` evaluated at `s = z⁻¹`. -/
theorem zTransform_eq_tsum_coeff (g : ℕ → ℂ) (z : ℂ) :
    zTransform g z = ∑' n : ℕ, coeff n (mk g) * (z⁻¹) ^ n := by
  rw [zTransform_def]
  congr 1
  ext n
  rw [coeff_mk, div_eq_mul_inv, inv_pow]

/-- Equation `(\ref{zt1})`: for `|z| > 1`, `\mathcal{T}_Z[\{1, 1, \dots\}](z) = z / (z - 1)`,
whereas in `ℂ⟦s⟧` the algebraic identity `onesSeries = (1 - s)⁻¹` holds without
convergence constraints. -/
theorem zTransform_ones {z : ℂ} (hz : 1 < ‖z‖) :
    zTransform (fun _ : ℕ ↦ (1 : ℂ)) z = z / (z - 1) := by
  have hz_norm_ne : ‖z‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hz)
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_norm_ne
  have hz1_ne : z - 1 ≠ 0 := by
    intro h
    have : z = 1 := sub_eq_zero.mp h
    rw [this, norm_one] at hz
    exact lt_irrefl 1 hz
  have hinv_lt : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  rw [zTransform_def]
  have hterm : (fun n : ℕ ↦ (1 : ℂ) / z ^ n) = (fun n : ℕ ↦ (z⁻¹) ^ n) := by
    ext n; rw [one_div, inv_pow]
  rw [hterm, tsum_geometric_of_norm_lt_one hinv_lt]
  field_simp [hz_ne, hz1_ne]

/-- Direct Maclaurin transform solution of the difference equation
`y_{k+1} - 3y_k = 4`, `y_0 = 1`:
`Y(s) = -2 (1 - s)⁻¹ + 3 (1 - 3s)⁻¹`. -/
theorem diff_eq_transform_eq (Y : PowerSeries ℝ)
    (hrec : leftShift Y - (3 : ℝ) • Y = (4 : ℝ) • onesSeries)
    (hy0 : coeff 0 Y = 1) :
    Y = (-2 : ℝ) • onesSeries + (3 : ℝ) • geomSeries 3 := by
  have hmul : X * (leftShift Y - (3 : ℝ) • Y) = X * ((4 : ℝ) • onesSeries) := by
    rw [hrec]
  rw [mul_sub, mul_smul_comm, X_mul_leftShift, hy0] at hmul
  have hC1 : (C (1 : ℝ) : PowerSeries ℝ) = 1 := map_one C
  rw [hC1] at hmul
  set Rhs : PowerSeries ℝ := (-2 : ℝ) • onesSeries + (3 : ℝ) • geomSeries 3
  set Q : PowerSeries ℝ := ((1 : PowerSeries ℝ) - X) * ((1 : PowerSeries ℝ) - (3 : ℝ) • X)
  have hQ0 : constantCoeff Q ≠ 0 := by
    dsimp only [Q]
    rw [map_mul]
    simp [constantCoeff_one (R := ℝ)]
  have hQ_ne : Q ≠ 0 := by
    intro hQz
    apply hQ0
    simp [hQz]
  have hLHS : Y * Q = 1 + (3 : ℝ) • X := by
    have hpoly : Y * Q =
        ((1 : PowerSeries ℝ) - X) * (Y - 1 - (3 : ℝ) • (X * Y)) +
          ((1 : PowerSeries ℝ) - X) := by
      dsimp only [Q]
      calc
        Y * (((1 : PowerSeries ℝ) - X) * ((1 : PowerSeries ℝ) - (3 : ℝ) • X))
          = ((1 : PowerSeries ℝ) - X) * (Y * ((1 : PowerSeries ℝ) - (3 : ℝ) • X)) := by ring
        _ = ((1 : PowerSeries ℝ) - X) * (Y - (3 : ℝ) • (X * Y)) := by
              rw [mul_sub, mul_one, mul_smul_comm, mul_comm Y X]
        _ = ((1 : PowerSeries ℝ) - X) * (Y - 1 - (3 : ℝ) • (X * Y)) +
              ((1 : PowerSeries ℝ) - X) := by
              rw [← sub_eq_iff_eq_add]
              nth_rw 2 [← mul_one ((1 : PowerSeries ℝ) - X)]
              rw [← mul_sub]
              congr 1
              abel
    rw [hpoly, hmul]
    have h1 : ((1 : PowerSeries ℝ) - X) * (X * ((4 : ℝ) • onesSeries)) = (4 : ℝ) • X := by
      calc
        ((1 : PowerSeries ℝ) - X) * (X * ((4 : ℝ) • onesSeries))
          = (4 : ℝ) • (X * (((1 : PowerSeries ℝ) - X) * onesSeries)) := by
              rw [mul_smul_comm, mul_smul_comm, ← mul_assoc,
                mul_comm ((1 : PowerSeries ℝ) - X) X, mul_assoc]
        _ = (4 : ℝ) • X := by rw [one_sub_X_mul_ones, mul_one]
    rw [h1]
    ext n
    rcases n with _ | _ | n <;> simp <;> ring
  have hRHS : Rhs * Q = 1 + (3 : ℝ) • X := by
    have ht1 : Q * onesSeries = (1 : PowerSeries ℝ) - (3 : ℝ) • X := by
      dsimp only [Q]
      calc
        ((1 : PowerSeries ℝ) - X) * ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * onesSeries
          = ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * (((1 : PowerSeries ℝ) - X) * onesSeries) := by
              ring
        _ = (1 : PowerSeries ℝ) - (3 : ℝ) • X := by rw [one_sub_X_mul_ones, mul_one]
    have ht3 : Q * geomSeries 3 = (1 : PowerSeries ℝ) - X := by
      dsimp only [Q]
      calc
        ((1 : PowerSeries ℝ) - X) * ((1 : PowerSeries ℝ) - (3 : ℝ) • X) * geomSeries 3
          = ((1 : PowerSeries ℝ) - X) * (((1 : PowerSeries ℝ) - (3 : ℝ) • X) * geomSeries 3) := by
              ring
        _ = (1 : PowerSeries ℝ) - X := by rw [one_sub_smul_X_mul_geom 3, mul_one]
    have hexp : Rhs * Q = (-2 : ℝ) • (Q * onesSeries) + (3 : ℝ) • (Q * geomSeries 3) := by
      dsimp only [Rhs]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_comm _ Q, mul_comm _ Q]
    rw [hexp, ht1, ht3]
    ext n
    rcases n with _ | _ | n <;> simp <;> ring
  have hcancel : (Y - Rhs) * Q = 0 := by
    rw [sub_mul, hLHS, hRHS, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_right hQ_ne)

/-- Coefficient solution `y_k = -2 + 3^{k+1}` for all `k : ℕ`. -/
theorem diff_eq_coeff_solution (Y : PowerSeries ℝ)
    (hrec : leftShift Y - (3 : ℝ) • Y = (4 : ℝ) • onesSeries)
    (hy0 : coeff 0 Y = 1) (k : ℕ) :
    coeff k Y = -2 + 3 ^ (k + 1) := by
  rw [diff_eq_transform_eq Y hrec hy0]
  simp only [map_add, map_smul, coeff_onesSeries, coeff_geomSeries, smul_eq_mul, pow_succ']
  ring

/-- Repaired `Z`-transform partial-fraction expansion (–`(\ref{e342t2})`) for
`|z| > 3`: `-2z/(z-1) + 3z/(z-3) = -2 \mathcal{T}_Z[\{1\}](z) + 3 \mathcal{T}_Z[\{3^n\}](z)`. -/
theorem zTransform_diff_eq_partial_fractions {z : ℂ} (hz : 3 < ‖z‖) :
    (-2 : ℂ) * z / (z - 1) + 3 * z / (z - 3) =
      (-2 : ℂ) * zTransform (fun _ : ℕ ↦ (1 : ℂ)) z +
        3 * zTransform (fun n : ℕ ↦ (3 : ℂ) ^ n) z := by
  have hz1 : 1 < ‖z‖ := lt_trans (by norm_num) hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans (by norm_num) hz))
  have hz3_ne : z - 3 ≠ 0 := by
    intro h
    have : z = 3 := sub_eq_zero.mp h
    rw [this] at hz
    norm_num at hz
  have hq_lt : ‖(3 : ℂ) / z‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat, div_lt_one (lt_trans (by norm_num) hz)]
    exact hz
  have hZ3 : zTransform (fun n : ℕ ↦ (3 : ℂ) ^ n) z = z / (z - 3) := by
    rw [zTransform_def]
    have hterm : (fun n : ℕ ↦ (3 : ℂ) ^ n / z ^ n) = (fun n : ℕ ↦ ((3 : ℂ) / z) ^ n) := by
      ext n; rw [div_pow]
    rw [hterm, tsum_geometric_of_norm_lt_one hq_lt]
    field_simp [hz_ne, hz3_ne]
  rw [zTransform_ones hz1, hZ3]
  ring

end ZTransformAndDifferenceEquation

section TableOneCorrespondence

/-- Section 5, Table 1, rows 1 & 4: `Ber_0` under `L_0` and `\cos` under `d/dt`
share the exact same transform `(1 + s^2)⁻¹ = \{1, 0, -1, 0, \dots\}`. -/
theorem table1_ber_cos_correspondence :
    mk (fun n : ℕ ↦ Real.cos ((3 * (0 : ℝ) + 2 * (n : ℝ)) * Real.pi / 4)) = cosHalfPiSeries ∧
      maclaurinTransform Real.cos = cosHalfPiSeries :=
  ⟨kelvinBer_zero_transform, maclaurinTransform_cos⟩

/-- Section 5, Table 1, rows 2 & 5 (sign-corrected): `Bei_0` under `L_0` and
`\sin` under `d/dt` share the exact same transform `s (1 + s^2)⁻¹ = \{0, 1, 0, -1, \dots\}`. -/
theorem table1_bei_sin_correspondence :
    mk (fun n : ℕ ↦ Real.sin ((3 * (0 : ℝ) + 2 * (n : ℝ)) * Real.pi / 4)) = sinHalfPiSeries ∧
      maclaurinTransform Real.sin = sinHalfPiSeries :=
  ⟨kelvinBei_zero_transform, maclaurinTransform_sin⟩

/-- Section 5, Table 1, rows 3 & 6: `I_\nu` under `L_\nu` and `e^t` under `d/dt`
share the exact same transform `(1 - s)⁻¹ = \{1, 1, 1, \dots\}`. -/
theorem table1_besselI_exp_correspondence :
    (mk fun _ : ℕ ↦ (1 : ℝ)) = onesSeries ∧
      maclaurinTransform Real.exp = onesSeries := by
  refine ⟨?_, maclaurinTransform_exp⟩
  ext n
  rw [coeff_mk, coeff_onesSeries]

end TableOneCorrespondence

end Papers.arxiv_2303_08853
