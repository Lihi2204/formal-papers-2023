/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.LaxSpectrum

/-!
# Explicit Lax Eigenfunctions, Two-Mode Solution, and Boundedness Branch Selection

This module formalizes the two-mode general solution of the traveling-wave Benjamin–Ono Lax ODE
system, the boundedness-selected branches $(m^+, m^-)$, property (P3) for every $\lambda \in
\mathbb{R}$, and the sign/index discrepancy counterexample from Jinbing Chen and
Dmitry E. Pelinovsky, *Bright and dark breathers of the Benjamin–Ono equation on the traveling
periodic background* (`arXiv:2312.10268v1`), proved under standard Lean axioms. The band-edge
reductions, zero-mean characterizations (P1)–(P2) at $\lambda_0$ and $\mu_0$, and complete periodic
Hardy eigenfunction sequence `{ψ_n}_{n=0}^∞` live in
`Papers.arxiv_2312_10268.LaxPeriodicSequence`.

## Mathematical notes on two-mode branch selection

1. **Two-mode coefficient sign (`BObreathersRev.tex`, line 403)**: At $\theta = |\lambda + c_0/2|$
   ($\Omega = 0$), the paper writes "(after taking $A_{1,2} = -1$)". In fact, setting $\theta =
   |\lambda + c_0/2|$ with $(A_1, A_2) = (B_1, B_2) = (0, 1)$ (when $\lambda + c_0/2 \ge 0$) or
   $(-1, 0)$ (when $\lambda + c_0/2 \le 0$) in the unnumbered two-mode displays (lines 387–399)
   following Eq. (19) yields Eqs. (20)–(21) cleanly. Setting $(A_1, A_2) = (-1, -1)$ or $(0, -1)$
   introduces spurious $e^{2i(\lambda + c_0/2)\xi}$ or negated terms
   (`laxTwoModePlus_neg_one_neg_one_ne_laxBranchPlus`).
2. **Mode degeneracy at $2\theta = k$**: In the unnumbered two-mode displays (lines 387–399)
   following Eq. (19), when $2\theta = k$, the two modes satisfy $P_2(\xi) = e^{-\phi} P_1(\xi)$
   and $M_2(\xi) = e^{\phi} M_1(\xi)$, so choosing $(A_1, A_2) = (e^{-\phi}, -1)$ and
   $(B_1, B_2) = (e^{\phi}, -1)$ yields $m^+ \equiv 0$, $m^- \equiv 0$, which satisfies
   Eq. (19a) for all $\lambda$ even when the individual mode relations
   $2\lambda B_1 = -(2\theta + c_0) A_1$ and $2\lambda B_2 = (2\theta - c_0) A_2$ fail.
   The equivalence in `laxTwoMode_ode_iff` therefore requires both $0 < \theta$ and
   $2\theta \ne k$.

## Main declarations

- `Papers.arxiv_2312_10268.laxTwoModePlusC`, `Papers.arxiv_2312_10268.laxTwoModeMinusC`,
  `Papers.arxiv_2312_10268.laxTwoModePlus`, `Papers.arxiv_2312_10268.laxTwoModeMinus`:
  two-mode superposition solutions of the traveling-wave Lax ODE.
- `Papers.arxiv_2312_10268.laxTwoMode_ode_iff`: satisfaction of the second-order Lax ODEs for
  all `A₁, A₂, B₁, B₂` and equivalence with the first-order coupling for `0 < θ` and `2 * θ ≠ k`.
- `Papers.arxiv_2312_10268.laxBranchPlusC`, `Papers.arxiv_2312_10268.laxBranchMinusC`,
  `Papers.arxiv_2312_10268.laxBranchPlus`, `Papers.arxiv_2312_10268.laxBranchMinus`,
  `Papers.arxiv_2312_10268.laxTwoMode_eq_laxBranch_at_theta`: boundedness-selected branches
  (Eqs. (20)–(21)) and two-mode branch reduction.
- `Papers.arxiv_2312_10268.laxBranch_isLaxTravelingODE`,
  `Papers.arxiv_2312_10268.laxBranch_property_P3`: traveling-wave Lax ODE, full spacetime Lax
  pair solution, $(2\pi/k)$-periodicity, analyticity, and uniform $\mathbb{C}^{\pm}$-boundedness
  for all $\lambda \in \mathbb{R}$.
- `Papers.arxiv_2312_10268.laxTwoModePlus_neg_one_neg_one_ne_laxBranchPlus`: genuine-carrier
  counterexample for the $A_{1,2} = -1$ sign/index typo.

## Source correspondence

- `BObreathersRev.tex`, lines 372–414 (Section 3, Eqs. (19)–(21),
  and property (P3)).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology MeasureTheory Complex Real

/-! ### Two-Mode Traveling-Wave Superposition and ODE System -/

/-- Complexified `m⁺` two-mode superposition solution of the traveling-wave Lax ODE
with background speed `c₀ = c0 k φ`. -/
@[expose] noncomputable def laxTwoModePlusC (k φ lam θ : ℝ) (A₁ A₂ : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (I * ((θ + lam + c0 k φ / 2 : ℝ) : ℂ) * z) *
      (((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wPlusC k φ z) /
      (1 + wPlusC k φ z) * A₁ +
    Complex.exp (I * ((-θ + lam + c0 k φ / 2 : ℝ) : ℂ) * z) *
      (((2 * θ - k : ℝ) : ℂ) + ((2 * θ + k : ℝ) : ℂ) * wPlusC k φ z) /
      (1 + wPlusC k φ z) * A₂

theorem laxTwoModePlusC_def (k φ lam θ : ℝ) (A₁ A₂ : ℂ) (z : ℂ) :
    laxTwoModePlusC k φ lam θ A₁ A₂ z =
      Complex.exp (I * ((θ + lam + c0 k φ / 2 : ℝ) : ℂ) * z) *
          (((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wPlusC k φ z) /
          (1 + wPlusC k φ z) * A₁ +
        Complex.exp (I * ((-θ + lam + c0 k φ / 2 : ℝ) : ℂ) * z) *
          (((2 * θ - k : ℝ) : ℂ) + ((2 * θ + k : ℝ) : ℂ) * wPlusC k φ z) /
          (1 + wPlusC k φ z) * A₂ := rfl

/-- Complexified `m⁻` two-mode superposition solution of the traveling-wave Lax ODE
with background speed `c₀ = c0 k φ`. -/
@[expose] noncomputable def laxTwoModeMinusC (k φ lam θ : ℝ) (B₁ B₂ : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (I * ((θ + lam + c0 k φ / 2 : ℝ) : ℂ) * z) *
      (((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ z) /
      (1 + wMinusC k φ z) * B₁ +
    Complex.exp (I * ((-θ + lam + c0 k φ / 2 : ℝ) : ℂ) * z) *
      (((2 * θ - k : ℝ) : ℂ) + ((2 * θ + k : ℝ) : ℂ) * wMinusC k φ z) /
      (1 + wMinusC k φ z) * B₂

theorem laxTwoModeMinusC_def (k φ lam θ : ℝ) (B₁ B₂ : ℂ) (z : ℂ) :
    laxTwoModeMinusC k φ lam θ B₁ B₂ z =
      Complex.exp (I * ((θ + lam + c0 k φ / 2 : ℝ) : ℂ) * z) *
          (((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ z) /
          (1 + wMinusC k φ z) * B₁ +
        Complex.exp (I * ((-θ + lam + c0 k φ / 2 : ℝ) : ℂ) * z) *
          (((2 * θ - k : ℝ) : ℂ) + ((2 * θ + k : ℝ) : ℂ) * wMinusC k φ z) /
          (1 + wMinusC k φ z) * B₂ := rfl

/-- Real-line `m⁺` two-mode superposition solution of the traveling-wave Lax ODE. -/
@[expose] noncomputable def laxTwoModePlus (k φ lam θ : ℝ) (A₁ A₂ : ℂ) (ξ : ℝ) : ℂ :=
  laxTwoModePlusC k φ lam θ A₁ A₂ (ξ : ℂ)

theorem laxTwoModePlus_def (k φ lam θ : ℝ) (A₁ A₂ : ℂ) (ξ : ℝ) :
    laxTwoModePlus k φ lam θ A₁ A₂ ξ = laxTwoModePlusC k φ lam θ A₁ A₂ (ξ : ℂ) := rfl

/-- Real-line `m⁻` two-mode superposition solution of the traveling-wave Lax ODE. -/
@[expose] noncomputable def laxTwoModeMinus (k φ lam θ : ℝ) (B₁ B₂ : ℂ) (ξ : ℝ) : ℂ :=
  laxTwoModeMinusC k φ lam θ B₁ B₂ (ξ : ℂ)

theorem laxTwoModeMinus_def (k φ lam θ : ℝ) (B₁ B₂ : ℂ) (ξ : ℝ) :
    laxTwoModeMinus k φ lam θ B₁ B₂ ξ = laxTwoModeMinusC k φ lam θ B₁ B₂ (ξ : ℂ) := rfl

private theorem mobius_mode_second_order {w : ℂ → ℂ} {k c₀ lam s θ Omega : ℝ}
    (hw : ∀ z : ℂ, HasDerivAt w (I * (k : ℂ) * w z) z)
    (hw_ne : ∀ ξ : ℝ, 1 + w (ξ : ℂ) ≠ 0)
    (hθ : θ ^ 2 = Omega + (lam + c₀ / 2) ^ 2)
    (hs : s = 1 ∨ s = -1) :
    let ν : ℂ := ((s * θ + lam + c₀ / 2 : ℝ) : ℂ)
    let a : ℂ := ((2 * (s * θ) + k : ℝ) : ℂ)
    let b : ℂ := ((2 * (s * θ) - k : ℝ) : ℂ)
    let f : ℝ → ℂ := fun ξ ↦ Complex.exp (I * ν * (ξ : ℂ)) * (a + b * w (ξ : ℂ)) / (1 + w (ξ : ℂ))
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
    ∀ ξ : ℝ, -deriv (deriv f) ξ + I * ((c₀ + 2 * lam : ℝ) : ℂ) * deriv f ξ +
        (2 * (k : ℂ) ^ 2 * w (ξ : ℂ) / (1 + w (ξ : ℂ)) ^ 2) * f ξ =
      (Omega : ℂ) * f ξ := by
  intro ν a b f
  let rC : ℂ → ℂ := fun z ↦ a + (b - a) * w z / (1 + w z)
  let r1C : ℂ → ℂ := fun z ↦ I * (k : ℂ) * (b - a) * w z / (1 + w z) ^ 2
  let r2C : ℂ → ℂ := fun z ↦
    -((k : ℂ) ^ 2) * (b - a) * w z * (1 - w z) / (1 + w z) ^ 3
  let E : ℂ → ℂ := fun z ↦ Complex.exp (I * ν * z)
  have hr_eq : ∀ ξ : ℝ, f ξ = E ξ * rC ξ := fun ξ ↦ by
    dsimp only [f, E, rC]; field_simp [hw_ne ξ]; ring
  have hE_d : ∀ z : ℂ, HasDerivAt E (I * ν * E z) z := fun z ↦ by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ I * ν * ζ) (I * ν) z := by
      simpa using (hasDerivAt_id z).const_mul (I * ν)
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hr_d : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ ↦ rC y) (r1C ξ) ξ := fun ξ ↦
    (hasDerivAt_mobius_exp1 (hw ξ) (hw_ne ξ)).comp_ofReal
  have hr1_d : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ ↦ r1C y) (r2C ξ) ξ := fun ξ ↦
    (hasDerivAt_mobius_exp2 (hw ξ) (hw_ne ξ)).comp_ofReal
  have hf_d1 : ∀ ξ : ℝ, HasDerivAt f (E ξ * (I * ν * rC ξ + r1C ξ)) ξ := fun ξ ↦ by
    rw [funext hr_eq]; convert ((hE_d ξ).comp_ofReal).mul (hr_d ξ) using 1; ring
  have hf_d2 : ∀ ξ : ℝ,
      HasDerivAt (deriv f) (E ξ * (-(ν ^ 2) * rC ξ + 2 * I * ν * r1C ξ + r2C ξ)) ξ :=
    fun ξ ↦ by
      rw [funext fun y ↦ (hf_d1 y).deriv]
      have h_in := ((hr_d ξ).const_mul (I * ν)).add (hr1_d ξ)
      convert ((hE_d ξ).comp_ofReal).mul h_in using 1
      dsimp only [Pi.add_apply]; ring_nf; rw [I_sq]; ring
  refine ⟨fun ξ ↦ (hf_d1 ξ).differentiableAt, fun ξ ↦ (hf_d2 ξ).differentiableAt, fun ξ ↦ ?_⟩
  rw [(hf_d2 ξ).deriv, (hf_d1 ξ).deriv, hr_eq ξ]
  have hne := hw_ne ξ
  have h_om : (Omega : ℂ) = ν ^ 2 - ((c₀ + 2 * lam : ℝ) : ℂ) * ν := by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hR : Omega = (s * θ + lam + c₀ / 2) ^ 2 - (c₀ + 2 * lam) * (s * θ + lam + c₀ / 2) := by
      calc Omega = θ ^ 2 - (lam + c₀ / 2) ^ 2 := by linarith
        _ = (s * θ) ^ 2 - (lam + c₀ / 2) ^ 2 := by rw [mul_pow, hs2, one_mul]
        _ = (s * θ + lam + c₀ / 2) ^ 2 - (c₀ + 2 * lam) * (s * θ + lam + c₀ / 2) := by ring
    dsimp only [ν]; exact_mod_cast hR
  have h_ba : b - a = -2 * (k : ℂ) := by dsimp only [a, b]; push_cast; ring
  have h_a_id : (2 : ℂ) * ν - ((c₀ + 2 * lam : ℝ) : ℂ) = a - (k : ℂ) := by
    dsimp only [a, ν]; push_cast; ring
  dsimp only [rC, r1C, r2C]; rw [h_om, h_ba]
  field_simp [hne]; push_cast at h_a_id ⊢; ring_nf; rw [I_sq]
  linear_combination -2 * E (ξ : ℂ) * w (ξ : ℂ) * (1 + w (ξ : ℂ)) * (k : ℂ) ^ 2 * h_a_id

private theorem mode_coupling_coeff {k φ lam s θ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (A B : ℂ) (ξ : ℝ) :
    let ν : ℂ := ((s * θ + lam + c0 k φ / 2 : ℝ) : ℂ)
    let a : ℂ := ((2 * (s * θ) + k : ℝ) : ℂ)
    let b : ℂ := ((2 * (s * θ) - k : ℝ) : ℂ)
    let fP : ℝ → ℂ := fun y ↦ Complex.exp (I * ν * (y : ℂ)) * (a + b * wPlusC k φ y) /
      (1 + wPlusC k φ y)
    let fM : ℝ → ℂ := fun y ↦ Complex.exp (I * ν * (y : ℂ)) * (a + b * wMinusC k φ y) /
      (1 + wMinusC k φ y)
    I * deriv (fun y ↦ fP y * A) ξ + (lam : ℂ) * (fP ξ * A - fM ξ * B) +
        (periodicWave k φ 0 ξ 0 : ℂ) * (fP ξ * A) =
      -(((2 * (s * θ) + c0 k φ : ℝ) : ℂ) * A + 2 * (lam : ℂ) * B) *
        (Complex.exp (I * ν * (ξ : ℂ)) * (a + b * wMinusC k φ ξ) / (2 * (1 + wMinusC k φ ξ))) := by
  intro ν a b fP fM
  let rC : ℂ → ℂ := fun z ↦ a + (b - a) * wPlusC k φ z / (1 + wPlusC k φ z)
  let r1C : ℂ → ℂ := fun z ↦ I * (k : ℂ) * (b - a) * wPlusC k φ z / (1 + wPlusC k φ z) ^ 2
  let E : ℂ → ℂ := fun z ↦ Complex.exp (I * ν * z)
  have hneP : 1 + wPlusC k φ (ξ : ℂ) ≠ 0 := one_add_wPlusC_ne_zero hk hφ (z := (ξ : ℂ)) (by simp)
  have hneM : 1 + wMinusC k φ (ξ : ℂ) ≠ 0 := one_add_wMinusC_ne_zero hk hφ (z := (ξ : ℂ)) (by simp)
  have hr_eq : ∀ y : ℝ, fP y = E y * rC y := fun y ↦ by
    dsimp only [fP, E, rC]
    field_simp [one_add_wPlusC_ne_zero hk hφ (z := (y : ℂ)) (by simp)]; ring
  have hE_d : ∀ z : ℂ, HasDerivAt E (I * ν * E z) z := fun z ↦ by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ I * ν * ζ) (I * ν) z := by
      simpa using (hasDerivAt_id z).const_mul (I * ν)
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hr_d : HasDerivAt (fun y : ℝ ↦ rC y) (r1C ξ) ξ :=
    (hasDerivAt_mobius_exp1 (hasDerivAt_wPlusC_z k φ ξ) hneP).comp_ofReal
  have hfP_d : HasDerivAt fP (E ξ * (I * ν * rC ξ + r1C ξ)) ξ := by
    rw [funext hr_eq]; convert ((hE_d ξ).comp_ofReal).mul hr_d using 1; ring
  have hderiv : deriv (fun y ↦ fP y * A) ξ = E ξ * (I * ν * rC ξ + r1C ξ) * A :=
    (hfP_d.mul_const A).deriv
  rw [hderiv, hr_eq ξ, periodicProfile_complex_eq hk hφ ξ]
  dsimp only [fM, rC, r1C, E]; rw [wMinusC_eq_exp_mul]
  obtain ⟨_, hc0_plus⟩ := c0_exp_two_phi_identities (k := k) hφ
  set E0 : ℂ := Complex.exp (I * ν * (ξ : ℂ))
  set γ : ℂ := Complex.exp (2 * (φ : ℂ))
  set w0 : ℂ := wPlusC k φ (ξ : ℂ)
  have hc0_id : (c0 k φ : ℂ) * (γ - 1) = (k : ℂ) * (γ + 1) := by
    push_cast at hc0_plus; linear_combination hc0_plus
  have hne1 : 1 + w0 ≠ 0 := hneP
  have hne2 : 1 + γ * w0 ≠ 0 := by rwa [← wMinusC_eq_exp_mul]
  have hD : 2 * (1 + w0) ^ 2 * (1 + γ * w0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne1)) hne2
  have hA1 : (a + (b - a) * w0 / (1 + w0)) * (1 + w0) = a + b * w0 := by
    rw [add_mul, div_mul_cancel₀ _ hne1]; ring
  have h_num1 : E0 * (I * ν * (a + (b - a) * w0 / (1 + w0)) +
        I * (k : ℂ) * (b - a) * w0 / (1 + w0) ^ 2) * (1 + w0) ^ 2 =
      E0 * (I * ν * (a + b * w0) * (1 + w0) + I * (k : ℂ) * (b - a) * w0) := by
    calc _ = E0 * (I * ν * ((a + (b - a) * w0 / (1 + w0)) * (1 + w0)) * (1 + w0) +
          I * (k : ℂ) * (b - a) * w0 / (1 + w0) ^ 2 * (1 + w0) ^ 2) := by ring
      _ = _ := by rw [hA1, div_mul_cancel₀ _ (pow_ne_zero 2 hne1)]
  have h_num2 : (E0 * (a + (b - a) * w0 / (1 + w0))) * (1 + w0) = E0 * (a + b * w0) := by
    rw [mul_assoc, hA1]
  have h_num3 : (γ * w0 / (1 + γ * w0) - w0 / (1 + w0)) *
        (E0 * (a + (b - a) * w0 / (1 + w0))) * ((1 + w0) ^ 2 * (1 + γ * w0)) =
      (γ * w0 * (1 + w0) - w0 * (1 + γ * w0)) * (E0 * (a + b * w0)) := by
    calc _ = ((γ * w0 / (1 + γ * w0) * (1 + γ * w0)) * (1 + w0) -
          (w0 / (1 + w0) * (1 + w0)) * (1 + γ * w0)) *
          ((E0 * (a + (b - a) * w0 / (1 + w0))) * (1 + w0)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hne2, div_mul_cancel₀ _ hne1, h_num2]
  have h_num4 : (E0 * (a + b * (γ * w0)) / (1 + γ * w0)) * (1 + γ * w0) =
      E0 * (a + b * (γ * w0)) := div_mul_cancel₀ _ hne2
  have h_num5 : (E0 * (a + b * (γ * w0)) / (2 * (1 + γ * w0))) * (2 * (1 + γ * w0)) =
      E0 * (a + b * (γ * w0)) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hne2)
  change I * (E0 * (I * ν * (a + (b - a) * w0 / (1 + w0)) +
      I * (k : ℂ) * (b - a) * w0 / (1 + w0) ^ 2) * A) +
    (lam : ℂ) * (E0 * (a + (b - a) * w0 / (1 + w0)) * A -
      E0 * (a + b * (γ * w0)) / (1 + γ * w0) * B) +
    (k : ℂ) * (γ * w0 / (1 + γ * w0) - w0 / (1 + w0)) *
      (E0 * (a + (b - a) * w0 / (1 + w0)) * A) =
    -(((2 * (s * θ) + c0 k φ : ℝ) : ℂ) * A + 2 * (lam : ℂ) * B) *
      (E0 * (a + b * (γ * w0)) / (2 * (1 + γ * w0)))
  apply mul_right_cancel₀ hD
  calc _ = 2 * I * A * (1 + γ * w0) *
            (E0 * (I * ν * (a + (b - a) * w0 / (1 + w0)) +
              I * (k : ℂ) * (b - a) * w0 / (1 + w0) ^ 2) * (1 + w0) ^ 2) +
          2 * (lam : ℂ) * A * (1 + w0) * (1 + γ * w0) *
            ((E0 * (a + (b - a) * w0 / (1 + w0))) * (1 + w0)) -
          2 * (lam : ℂ) * B * (1 + w0) ^ 2 *
            (E0 * (a + b * (γ * w0)) / (1 + γ * w0) * (1 + γ * w0)) +
          2 * (k : ℂ) * A *
            ((γ * w0 / (1 + γ * w0) - w0 / (1 + w0)) *
              (E0 * (a + (b - a) * w0 / (1 + w0))) * ((1 + w0) ^ 2 * (1 + γ * w0))) := by ring
    _ = 2 * I * A * (1 + γ * w0) *
            (E0 * (I * ν * (a + b * w0) * (1 + w0) + I * (k : ℂ) * (b - a) * w0)) +
          2 * (lam : ℂ) * A * (1 + w0) * (1 + γ * w0) * (E0 * (a + b * w0)) -
          2 * (lam : ℂ) * B * (1 + w0) ^ 2 * (E0 * (a + b * (γ * w0))) +
          2 * (k : ℂ) * A *
            ((γ * w0 * (1 + w0) - w0 * (1 + γ * w0)) * (E0 * (a + b * w0))) := by
        rw [h_num1, h_num2, h_num3, h_num4]
    _ = -(((2 * (s * θ) + c0 k φ : ℝ) : ℂ) * A + 2 * (lam : ℂ) * B) *
          (1 + w0) ^ 2 * (E0 * (a + b * (γ * w0))) := by
        dsimp only [ν, a, b]; push_cast at hc0_id ⊢; ring_nf; rw [I_sq]
        linear_combination -2 * (k : ℂ) * E0 * w0 * (1 + w0) * A * hc0_id
    _ = -(((2 * (s * θ) + c0 k φ : ℝ) : ℂ) * A + 2 * (lam : ℂ) * B) *
          (1 + w0) ^ 2 * ((E0 * (a + b * (γ * w0)) / (2 * (1 + γ * w0))) *
            (2 * (1 + γ * w0))) := by rw [h_num5]
    _ = _ := by ring

/-- **Two-Mode Traveling-Wave ODE Theorem**:
For all `k, φ > 0`, `lam, θ, Omega : ℝ` with `θ ^ 2 = Omega + (lam + c0 k φ / 2) ^ 2`:
1. Both second-order ODEs of `IsLaxTravelingODE` (at `U(ξ) = periodicWave k φ 0 ξ 0`,
   `c₀ = c0 k φ`) hold unconditionally for arbitrary constants `A₁, A₂, B₁, B₂ : ℂ`.
2. When `0 < θ` and `2 * θ ≠ k`, `(laxTwoModePlus k φ lam θ A₁ A₂, laxTwoModeMinus k φ lam θ B₁ B₂)`
   satisfies the first-order coupling equation (hence `IsLaxTravelingODE`) if and only if
   `2 * lam * B₁ = -(2 * θ + c₀) * A₁` and `2 * lam * B₂ = (2 * θ - c₀) * A₂`. -/
theorem laxTwoMode_ode_iff {k φ lam θ Omega : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (hθ : θ ^ 2 = Omega + (lam + c0 k φ / 2) ^ 2) (A₁ A₂ B₁ B₂ : ℂ) :
    (Differentiable ℝ (laxTwoModePlus k φ lam θ A₁ A₂) ∧
      Differentiable ℝ (laxTwoModeMinus k φ lam θ B₁ B₂) ∧
      Differentiable ℝ (deriv (laxTwoModePlus k φ lam θ A₁ A₂)) ∧
      Differentiable ℝ (deriv (laxTwoModeMinus k φ lam θ B₁ B₂)) ∧
      (∀ ξ : ℝ,
        -deriv (deriv (laxTwoModePlus k φ lam θ A₁ A₂)) ξ +
          I * ((c0 k φ + 2 * lam : ℝ) : ℂ) * deriv (laxTwoModePlus k φ lam θ A₁ A₂) ξ +
          (I * Complex.ofReal (deriv (fun y ↦ periodicWave k φ 0 y 0) ξ) +
            (periodicProfileHu' k φ ξ : ℂ)) * laxTwoModePlus k φ lam θ A₁ A₂ ξ =
          (Omega : ℂ) * laxTwoModePlus k φ lam θ A₁ A₂ ξ) ∧
      (∀ ξ : ℝ,
        -deriv (deriv (laxTwoModeMinus k φ lam θ B₁ B₂)) ξ +
          I * ((c0 k φ + 2 * lam : ℝ) : ℂ) * deriv (laxTwoModeMinus k φ lam θ B₁ B₂) ξ +
          (-I * Complex.ofReal (deriv (fun y ↦ periodicWave k φ 0 y 0) ξ) +
            (periodicProfileHu' k φ ξ : ℂ)) * laxTwoModeMinus k φ lam θ B₁ B₂ ξ =
          (Omega : ℂ) * laxTwoModeMinus k φ lam θ B₁ B₂ ξ)) ∧
    (((2 * (lam : ℂ) * B₁ = -((2 * θ + c0 k φ : ℝ) : ℂ) * A₁ ∧
        2 * (lam : ℂ) * B₂ = ((2 * θ - c0 k φ : ℝ) : ℂ) * A₂) →
      IsLaxTravelingODE (fun ξ ↦ periodicWave k φ 0 ξ 0) (c0 k φ) lam Omega
        (laxTwoModePlus k φ lam θ A₁ A₂) (laxTwoModeMinus k φ lam θ B₁ B₂)) ∧
     (0 < θ → 2 * θ ≠ k →
      (IsLaxTravelingODE (fun ξ ↦ periodicWave k φ 0 ξ 0) (c0 k φ) lam Omega
        (laxTwoModePlus k φ lam θ A₁ A₂) (laxTwoModeMinus k φ lam θ B₁ B₂) ↔
        2 * (lam : ℂ) * B₁ = -((2 * θ + c0 k φ : ℝ) : ℂ) * A₁ ∧
        2 * (lam : ℂ) * B₂ = ((2 * θ - c0 k φ : ℝ) : ℂ) * A₂))) := by
  obtain ⟨hU_diff, hU_PV, hU_plus, hU_minus⟩ := periodicProfile_deriv_and_hilbert hk hφ
  let P₁ : ℝ → ℂ := fun ξ ↦
    Complex.exp (I * ((1 * θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ)) *
      (((2 * (1 * θ) + k : ℝ) : ℂ) + ((2 * (1 * θ) - k : ℝ) : ℂ) * wPlusC k φ ξ) /
      (1 + wPlusC k φ ξ)
  let P₂ : ℝ → ℂ := fun ξ ↦
    Complex.exp (I * ((-1 * θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ)) *
      (((2 * (-1 * θ) + k : ℝ) : ℂ) + ((2 * (-1 * θ) - k : ℝ) : ℂ) * wPlusC k φ ξ) /
      (1 + wPlusC k φ ξ)
  let M₁ : ℝ → ℂ := fun ξ ↦
    Complex.exp (I * ((1 * θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ)) *
      (((2 * (1 * θ) + k : ℝ) : ℂ) + ((2 * (1 * θ) - k : ℝ) : ℂ) * wMinusC k φ ξ) /
      (1 + wMinusC k φ ξ)
  let M₂ : ℝ → ℂ := fun ξ ↦
    Complex.exp (I * ((-1 * θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ)) *
      (((2 * (-1 * θ) + k : ℝ) : ℂ) + ((2 * (-1 * θ) - k : ℝ) : ℂ) * wMinusC k φ ξ) /
      (1 + wMinusC k φ ξ)
  have hP_eq : laxTwoModePlus k φ lam θ A₁ A₂ = fun ξ ↦ P₁ ξ * A₁ + P₂ ξ * (-A₂) := by
    ext ξ; simp only [laxTwoModePlus_def, laxTwoModePlusC_def, P₁, P₂, one_mul, neg_mul]
    simp_rw [show ((2 * (-θ) + k : ℝ) : ℂ) = -((2 * θ - k : ℝ) : ℂ) by push_cast; ring,
      show ((2 * (-θ) - k : ℝ) : ℂ) = -((2 * θ + k : ℝ) : ℂ) by push_cast; ring]
    ring
  have hM_eq : laxTwoModeMinus k φ lam θ B₁ B₂ = fun ξ ↦ M₁ ξ * B₁ + M₂ ξ * (-B₂) := by
    ext ξ; simp only [laxTwoModeMinus_def, laxTwoModeMinusC_def, M₁, M₂, one_mul, neg_mul]
    simp_rw [show ((2 * (-θ) + k : ℝ) : ℂ) = -((2 * θ - k : ℝ) : ℂ) by push_cast; ring,
      show ((2 * (-θ) - k : ℝ) : ℂ) = -((2 * θ + k : ℝ) : ℂ) by push_cast; ring]
    ring
  obtain ⟨hP1_d, hP1_d2, hP1_eq⟩ := mobius_mode_second_order (hasDerivAt_wPlusC_z k φ)
    (fun ξ ↦ one_add_wPlusC_ne_zero hk hφ (z := (ξ : ℂ)) (by simp)) hθ (Or.inl rfl)
  obtain ⟨hP2_d, hP2_d2, hP2_eq⟩ := mobius_mode_second_order (hasDerivAt_wPlusC_z k φ)
    (fun ξ ↦ one_add_wPlusC_ne_zero hk hφ (z := (ξ : ℂ)) (by simp)) hθ (Or.inr rfl)
  obtain ⟨hM1_d, hM1_d2, hM1_eq⟩ := mobius_mode_second_order (hasDerivAt_wMinusC_z k φ)
    (fun ξ ↦ one_add_wMinusC_ne_zero hk hφ (z := (ξ : ℂ)) (by simp)) hθ (Or.inl rfl)
  obtain ⟨hM2_d, hM2_d2, hM2_eq⟩ := mobius_mode_second_order (hasDerivAt_wMinusC_z k φ)
    (fun ξ ↦ one_add_wMinusC_ne_zero hk hφ (z := (ξ : ℂ)) (by simp)) hθ (Or.inr rfl)
  have hP_d : Differentiable ℝ (laxTwoModePlus k φ lam θ A₁ A₂) := by
    rw [hP_eq]; exact (hP1_d.mul_const A₁).add (hP2_d.mul_const (-A₂))
  have hM_d : Differentiable ℝ (laxTwoModeMinus k φ lam θ B₁ B₂) := by
    rw [hM_eq]; exact (hM1_d.mul_const B₁).add (hM2_d.mul_const (-B₂))
  have hP_deriv : ∀ ξ : ℝ,
      deriv (laxTwoModePlus k φ lam θ A₁ A₂) ξ = deriv P₁ ξ * A₁ + deriv P₂ ξ * (-A₂) :=
    fun ξ ↦ by
      rw [hP_eq]; exact (((hP1_d ξ).hasDerivAt.mul_const A₁).add
        ((hP2_d ξ).hasDerivAt.mul_const (-A₂))).deriv
  have hM_deriv : ∀ ξ : ℝ,
      deriv (laxTwoModeMinus k φ lam θ B₁ B₂) ξ = deriv M₁ ξ * B₁ + deriv M₂ ξ * (-B₂) :=
    fun ξ ↦ by
      rw [hM_eq]; exact (((hM1_d ξ).hasDerivAt.mul_const B₁).add
        ((hM2_d ξ).hasDerivAt.mul_const (-B₂))).deriv
  have hP_d2 : Differentiable ℝ (deriv (laxTwoModePlus k φ lam θ A₁ A₂)) := by
    rw [funext hP_deriv]; exact (hP1_d2.mul_const A₁).add (hP2_d2.mul_const (-A₂))
  have hM_d2 : Differentiable ℝ (deriv (laxTwoModeMinus k φ lam θ B₁ B₂)) := by
    rw [funext hM_deriv]; exact (hM1_d2.mul_const B₁).add (hM2_d2.mul_const (-B₂))
  have hP_d2_val : ∀ ξ : ℝ,
      deriv (deriv (laxTwoModePlus k φ lam θ A₁ A₂)) ξ =
        deriv (deriv P₁) ξ * A₁ + deriv (deriv P₂) ξ * (-A₂) := fun ξ ↦ by
    rw [funext hP_deriv]; exact (((hP1_d2 ξ).hasDerivAt.mul_const A₁).add
      ((hP2_d2 ξ).hasDerivAt.mul_const (-A₂))).deriv
  have hM_d2_val : ∀ ξ : ℝ,
      deriv (deriv (laxTwoModeMinus k φ lam θ B₁ B₂)) ξ =
        deriv (deriv M₁) ξ * B₁ + deriv (deriv M₂) ξ * (-B₂) := fun ξ ↦ by
    rw [funext hM_deriv]; exact (((hM1_d2 ξ).hasDerivAt.mul_const B₁).add
      ((hM2_d2 ξ).hasDerivAt.mul_const (-B₂))).deriv
  have hP_ode : ∀ ξ : ℝ,
      -deriv (deriv (laxTwoModePlus k φ lam θ A₁ A₂)) ξ +
        I * ((c0 k φ + 2 * lam : ℝ) : ℂ) * deriv (laxTwoModePlus k φ lam θ A₁ A₂) ξ +
        (I * Complex.ofReal (deriv (fun y ↦ periodicWave k φ 0 y 0) ξ) +
          (periodicProfileHu' k φ ξ : ℂ)) * laxTwoModePlus k φ lam θ A₁ A₂ ξ =
        (Omega : ℂ) * laxTwoModePlus k φ lam θ A₁ A₂ ξ := fun ξ ↦ by
    rw [hP_d2_val ξ, hP_deriv ξ, hU_plus ξ, hP_eq]
    have h1 := congrArg (· * A₁) (hP1_eq ξ); have h2 := congrArg (· * (-A₂)) (hP2_eq ξ)
    linear_combination h1 + h2
  have hM_ode : ∀ ξ : ℝ,
      -deriv (deriv (laxTwoModeMinus k φ lam θ B₁ B₂)) ξ +
        I * ((c0 k φ + 2 * lam : ℝ) : ℂ) * deriv (laxTwoModeMinus k φ lam θ B₁ B₂) ξ +
        (-I * Complex.ofReal (deriv (fun y ↦ periodicWave k φ 0 y 0) ξ) +
          (periodicProfileHu' k φ ξ : ℂ)) * laxTwoModeMinus k φ lam θ B₁ B₂ ξ =
        (Omega : ℂ) * laxTwoModeMinus k φ lam θ B₁ B₂ ξ := fun ξ ↦ by
    rw [hM_d2_val ξ, hM_deriv ξ, hU_minus ξ, hM_eq]
    have h1 := congrArg (· * B₁) (hM1_eq ξ); have h2 := congrArg (· * (-B₂)) (hM2_eq ξ)
    linear_combination h1 + h2
  have hcoup_eq : ∀ ξ : ℝ,
      I * deriv (laxTwoModePlus k φ lam θ A₁ A₂) ξ +
        (lam : ℂ) * (laxTwoModePlus k φ lam θ A₁ A₂ ξ - laxTwoModeMinus k φ lam θ B₁ B₂ ξ) +
        (periodicWave k φ 0 ξ 0 : ℂ) * laxTwoModePlus k φ lam θ A₁ A₂ ξ =
      -(((2 * θ + c0 k φ : ℝ) : ℂ) * A₁ + 2 * (lam : ℂ) * B₁) *
          (Complex.exp (I * ((θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ)) *
            (((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ ξ) /
            (2 * (1 + wMinusC k φ ξ))) +
        (((2 * θ - c0 k φ : ℝ) : ℂ) * A₂ - 2 * (lam : ℂ) * B₂) *
          (Complex.exp (I * ((-θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ)) *
            (((2 * θ - k : ℝ) : ℂ) + ((2 * θ + k : ℝ) : ℂ) * wMinusC k φ ξ) /
            (2 * (1 + wMinusC k φ ξ))) := fun ξ ↦ by
    rw [hP_deriv ξ, hP_eq, hM_eq]
    have hc1 := mode_coupling_coeff (lam := lam) (s := 1) (θ := θ) hk hφ A₁ B₁ ξ
    have hc2 := mode_coupling_coeff (lam := lam) (s := -1) (θ := θ) hk hφ (-A₂) (-B₂) ξ
    simp only [one_mul, neg_mul] at hc1 hc2
    have hsplit : I * (deriv P₁ ξ * A₁ + deriv P₂ ξ * (-A₂)) +
          (lam : ℂ) * (P₁ ξ * A₁ + P₂ ξ * (-A₂) - (M₁ ξ * B₁ + M₂ ξ * (-B₂))) +
          (periodicWave k φ 0 ξ 0 : ℂ) * (P₁ ξ * A₁ + P₂ ξ * (-A₂)) =
        (I * deriv (fun y ↦ P₁ y * A₁) ξ + (lam : ℂ) * (P₁ ξ * A₁ - M₁ ξ * B₁) +
          (periodicWave k φ 0 ξ 0 : ℂ) * (P₁ ξ * A₁)) +
        (I * deriv (fun y ↦ P₂ y * (-A₂)) ξ + (lam : ℂ) * (P₂ ξ * (-A₂) - M₂ ξ * (-B₂)) +
          (periodicWave k φ 0 ξ 0 : ℂ) * (P₂ ξ * (-A₂))) := by
      rw [((hP1_d ξ).hasDerivAt.mul_const A₁).deriv,
        ((hP2_d ξ).hasDerivAt.mul_const (-A₂)).deriv]; ring
    rw [hsplit]; dsimp only [P₁, P₂, M₁, M₂]; simp only [one_mul, neg_mul]
    rw [hc1, hc2]
    have h_a : ((2 * (-θ) + c0 k φ : ℝ) : ℂ) = -((2 * θ - c0 k φ : ℝ) : ℂ) := by
      push_cast; ring
    have h_b : ((2 * (-θ) + k : ℝ) : ℂ) = -((2 * θ - k : ℝ) : ℂ) := by push_cast; ring
    have h_c : ((2 * (-θ) - k : ℝ) : ℂ) = -((2 * θ + k : ℝ) : ℂ) := by push_cast; ring
    rw [h_a, h_b, h_c]; ring
  have h_imp : (2 * (lam : ℂ) * B₁ = -((2 * θ + c0 k φ : ℝ) : ℂ) * A₁ ∧
        2 * (lam : ℂ) * B₂ = ((2 * θ - c0 k φ : ℝ) : ℂ) * A₂) →
      IsLaxTravelingODE (fun ξ ↦ periodicWave k φ 0 ξ 0) (c0 k φ) lam Omega
        (laxTwoModePlus k φ lam θ A₁ A₂) (laxTwoModeMinus k φ lam θ B₁ B₂) := by
    rintro ⟨h1, h2⟩
    rw [isLaxTravelingODE_def]
    refine ⟨hU_diff, hP_d, hM_d, hP_d2, hM_d2, periodicProfileHu' k φ, hU_PV,
      fun ξ ↦ ?_, hP_ode, hM_ode⟩
    rw [hcoup_eq ξ, show ((2 * θ + c0 k φ : ℝ) : ℂ) * A₁ + 2 * (lam : ℂ) * B₁ = 0 by
      linear_combination h1, show ((2 * θ - c0 k φ : ℝ) : ℂ) * A₂ - 2 * (lam : ℂ) * B₂ = 0 by
      linear_combination -h2]
    ring
  refine ⟨⟨hP_d, hM_d, hP_d2, hM_d2, hP_ode, hM_ode⟩, h_imp,
    fun hθ_pos h2θ_ne ↦ ⟨fun hODE ↦ ?_, h_imp⟩⟩
  rw [isLaxTravelingODE_def] at hODE
  rcases hODE with ⟨_, _, _, _, _, Hu', hPV, hEq1, _, _⟩
  let K₁ : ℂ := -(((2 * θ + c0 k φ : ℝ) : ℂ) * A₁ + 2 * (lam : ℂ) * B₁)
  let K₂ : ℂ := ((2 * θ - c0 k φ : ℝ) : ℂ) * A₂ - 2 * (lam : ℂ) * B₂
  have hvan : ∀ ξ : ℝ,
      K₁ * (((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ ξ) *
          Complex.exp (2 * I * (θ : ℂ) * (ξ : ℂ)) +
        K₂ * (((2 * θ - k : ℝ) : ℂ) + ((2 * θ + k : ℝ) : ℂ) * wMinusC k φ ξ) = 0 := fun ξ ↦ by
    have h0 := hEq1 ξ; rw [hcoup_eq ξ] at h0
    have hneM := one_add_wMinusC_ne_zero hk hφ (z := (ξ : ℂ)) (by simp)
    have hden : 2 * (1 + wMinusC k φ ξ) ≠ 0 := mul_ne_zero two_ne_zero hneM
    have hE2 := Complex.exp_ne_zero (I * ((-θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ))
    have hsplit : Complex.exp (I * ((θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ)) =
        Complex.exp (2 * I * (θ : ℂ) * (ξ : ℂ)) *
          Complex.exp (I * ((-θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h1 := congrArg (· * (2 * (1 + wMinusC k φ ξ))) h0; simp only [zero_mul] at h1
    have hmul_div : ∀ x y : ℂ, x * (y / (2 * (1 + wMinusC k φ ξ))) * (2 * (1 + wMinusC k φ ξ)) =
        x * y := fun x y ↦ by rw [mul_assoc, div_mul_cancel₀ _ hden]
    rw [add_mul, hmul_div, hmul_div, hsplit] at h1
    apply mul_right_cancel₀ hE2; rw [zero_mul]
    dsimp only [K₁, K₂]; linear_combination h1
  have hw_flip : wMinusC k φ ((Real.pi / k : ℝ) : ℂ) = -wMinusC k φ 0 := by
    rw [wMinusC_def, wMinusC_def,
      show I * (k : ℂ) * ((Real.pi / k : ℝ) : ℂ) + (φ : ℂ) = (φ : ℂ) + (Real.pi : ℂ) * I by
        push_cast; field_simp [ofReal_ne_zero.mpr hk.ne']; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_zero, zero_add]
    ring
  have hK_poly : K₁ = 0 ∧ K₂ = 0 := by
    have h_diff : ∀ ξ : ℝ,
        Complex.exp (I * (k : ℂ) * (ξ : ℂ)) * wMinusC k φ 0 = wMinusC k φ ξ := fun ξ ↦ by
      rw [wMinusC_def, wMinusC_def, ← Complex.exp_add]; congr 1; simp
    have h_w_shift : ∀ ξ : ℝ,
        wMinusC k φ ((ξ : ℂ) + ((2 * Real.pi / k : ℝ) : ℂ)) = wMinusC k φ ξ := fun ξ ↦ by
      rw [wMinusC_def, wMinusC_def,
        show I * (k : ℂ) * ((ξ : ℂ) + ((2 * Real.pi / k : ℝ) : ℂ)) + (φ : ℂ) =
          (I * (k : ℂ) * (ξ : ℂ) + (φ : ℂ)) +
            I * (1 : ℤ) * (k : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, exp_I_mul_period_eq_one hk 1, mul_one]
    have h_diff_per : ∀ ξ : ℝ,
        K₁ * (((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ ξ) *
          Complex.exp (2 * I * (θ : ℂ) * (ξ : ℂ)) *
          (Complex.exp (2 * I * (θ : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) - 1) = 0 := fun ξ ↦ by
      have h0 := hvan ξ; have h1 := hvan (ξ + 2 * Real.pi / k)
      have hws : wMinusC k φ ((ξ + 2 * Real.pi / k : ℝ) : ℂ) = wMinusC k φ (ξ : ℂ) := by
        simpa [Complex.ofReal_add] using h_w_shift ξ
      have hsp : Complex.exp (2 * I * (θ : ℂ) * ((ξ + 2 * Real.pi / k : ℝ) : ℂ)) =
          Complex.exp (2 * I * (θ : ℂ) * (ξ : ℂ)) *
            Complex.exp (2 * I * (θ : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hws, hsp] at h1; linear_combination h1 - h0
    have hK₁_zero : K₁ = 0 := by
      by_cases h_exp : Complex.exp (2 * I * (θ : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) - 1 = 0
      · have h_e1 : Complex.exp (2 * I * (θ : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) = 1 :=
          sub_eq_zero.mp h_exp
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h_e1
        have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
        have hm_pos : 1 ≤ m := by
          have hmR : (m : ℝ) = 2 * θ / k := by
            have hmC : (m : ℂ) = ((2 * θ / k : ℝ) : ℂ) := mul_right_cancel₀ h2piI <| by
              calc (m : ℂ) * (2 * (Real.pi : ℂ) * I)
                  = 2 * I * (θ : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ) := hm.symm
                _ = ((2 * θ / k : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
                    push_cast; field_simp [ofReal_ne_zero.mpr hk.ne']
            exact_mod_cast hmC
          have hm_gt : (0 : ℝ) < (m : ℝ) := by rw [hmR]; positivity
          exact_mod_cast Int.cast_pos.mp hm_gt
        have h_nlin : 2 * θ = (m : ℝ) * k := by
          have hC : ((2 * θ : ℝ) : ℂ) = (((m : ℝ) * k : ℝ) : ℂ) := mul_right_cancel₀ h2piI <| by
            have := congrArg (· * (k : ℂ)) hm
            calc ((2 * θ : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * I)
                = (2 * I * (θ : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) * (k : ℂ) := by
                    push_cast; field_simp [ofReal_ne_zero.mpr hk.ne']
              _ = (((m : ℝ) * k : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
                    rw [this]; push_cast; ring
          exact_mod_cast hC
        have hm_ne1 : m ≠ 1 := by
          rintro rfl; exact h2θ_ne (by simpa using h_nlin)
        have h_int : ∫ ξ in (0 : ℝ)..(2 * Real.pi / k),
            (K₁ * (((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ ξ) *
                Complex.exp (2 * I * (θ : ℂ) * (ξ : ℂ)) +
              K₂ * (((2 * θ - k : ℝ) : ℂ) + ((2 * θ + k : ℝ) : ℂ) * wMinusC k φ ξ)) *
              Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ)) = 0 := by
          simp_rw [hvan, zero_mul, intervalIntegral.integral_zero]
        have hexp_mk : ∀ n : ℤ, n ≠ 0 →
            ∫ ξ in (0 : ℝ)..(2 * Real.pi / k),
              Complex.exp (I * (n : ℂ) * (k : ℂ) * (ξ : ℂ)) = 0 := fun n hn ↦ by
          let ω : ℂ := I * (n : ℂ) * (k : ℂ)
          have hω : ω ≠ 0 :=
            mul_ne_zero (mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hn))
              (ofReal_ne_zero.mpr hk.ne')
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun ξ : ℝ ↦ Complex.exp (ω * (ξ : ℂ)) / ω)
            (fun ξ _ ↦ by
              have h1 : HasDerivAt (fun y : ℝ ↦ ω * (y : ℂ)) ω ξ := by
                simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ
                  (hasDerivAt_id ξ)).const_mul ω
              convert h1.cexp.div_const ω using 1; field_simp [hω]; dsimp only [ω]; ring_nf)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
            show Complex.exp (ω * ((2 * Real.pi / k : ℝ) : ℂ)) = Complex.exp (ω * ((0 : ℝ) : ℂ))
              by dsimp only [ω]; rw [exp_I_mul_period_eq_one hk n, ofReal_zero, mul_zero,
                Complex.exp_zero], sub_self]
        have h_int_w : ∫ ξ in (0 : ℝ)..(2 * Real.pi / k), wMinusC k φ ξ = 0 := by
          rw [show (fun ξ : ℝ ↦ wMinusC k φ ξ) =
              fun ξ : ℝ ↦ Complex.exp (φ : ℂ) * Complex.exp (I * (1 : ℤ) * (k : ℂ) * (ξ : ℂ)) by
            ext ξ; rw [wMinusC_def, ← Complex.exp_add]; congr 1; push_cast; ring,
            intervalIntegral.integral_const_mul, hexp_mk 1 (by omega), mul_zero]
        have h_int_m : ∫ ξ in (0 : ℝ)..(2 * Real.pi / k),
            Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ)) = 0 := by
          rw [show (fun ξ : ℝ ↦ Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ))) =
              fun ξ : ℝ ↦ Complex.exp (I * ((-m : ℤ) : ℂ) * (k : ℂ) * (ξ : ℂ)) by
            ext ξ; congr 1
            have hC : 2 * (θ : ℂ) = (m : ℂ) * (k : ℂ) := by exact_mod_cast h_nlin
            push_cast; linear_combination -I * (ξ : ℂ) * hC,
            hexp_mk (-m) (by omega)]
        have h_int_wm : ∫ ξ in (0 : ℝ)..(2 * Real.pi / k),
            wMinusC k φ ξ * Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ)) = 0 := by
          rw [show (fun ξ : ℝ ↦ wMinusC k φ ξ * Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ))) =
              fun ξ : ℝ ↦ Complex.exp (φ : ℂ) *
                Complex.exp (I * ((1 - m : ℤ) : ℂ) * (k : ℂ) * (ξ : ℂ)) by
            ext ξ; rw [wMinusC_def, ← Complex.exp_add, ← Complex.exp_add]; congr 1
            have hC : 2 * (θ : ℂ) = (m : ℂ) * (k : ℂ) := by exact_mod_cast h_nlin
            push_cast; linear_combination -I * (ξ : ℂ) * hC,
            intervalIntegral.integral_const_mul, hexp_mk (1 - m) (by omega), mul_zero]
        have h_rew : (fun ξ : ℝ ↦
            (K₁ * (((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ ξ) *
                Complex.exp (2 * I * (θ : ℂ) * (ξ : ℂ)) +
              K₂ * (((2 * θ - k : ℝ) : ℂ) + ((2 * θ + k : ℝ) : ℂ) * wMinusC k φ ξ)) *
              Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ))) =
            fun ξ : ℝ ↦ (K₁ * ((2 * θ + k : ℝ) : ℂ) +
              (K₁ * ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ ξ)) +
              (K₂ * ((2 * θ - k : ℝ) : ℂ) * Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ)) +
                K₂ * ((2 * θ + k : ℝ) : ℂ) *
                  (wMinusC k φ ξ * Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ)))) := by
          ext ξ
          have he : Complex.exp (2 * I * (θ : ℂ) * (ξ : ℂ)) *
              Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ)) = 1 := by
            rw [← Complex.exp_add, show 2 * I * (θ : ℂ) * (ξ : ℂ) + -2 * I * (θ : ℂ) * (ξ : ℂ) = 0
              by ring, Complex.exp_zero]
          calc _ = K₁ * (((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ ξ) *
                (Complex.exp (2 * I * (θ : ℂ) * (ξ : ℂ)) *
                  Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ))) +
                (K₂ * ((2 * θ - k : ℝ) : ℂ) * Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ)) +
                  K₂ * ((2 * θ + k : ℝ) : ℂ) *
                    (wMinusC k φ ξ * Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ)))) := by ring
            _ = _ := by rw [he, mul_one]; ring
        have hw_cont : Continuous (fun ξ : ℝ ↦ wMinusC k φ ξ) := by
          simp_rw [wMinusC_def]; fun_prop
        have hc1 : IntervalIntegrable (fun ξ : ℝ ↦ K₁ * ((2 * θ + k : ℝ) : ℂ)) volume 0
            (2 * Real.pi / k) := intervalIntegrable_const
        have hc2 : IntervalIntegrable (fun ξ : ℝ ↦ K₁ * ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ ξ)
            volume 0 (2 * Real.pi / k) :=
          (continuous_const.mul hw_cont).intervalIntegrable 0 (2 * Real.pi / k)
        have hc3 : IntervalIntegrable
            (fun ξ : ℝ ↦ K₂ * ((2 * θ - k : ℝ) : ℂ) * Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ)))
            volume 0 (2 * Real.pi / k) := Continuous.intervalIntegrable (by fun_prop) _ _
        have hc4 : IntervalIntegrable (fun ξ : ℝ ↦ K₂ * ((2 * θ + k : ℝ) : ℂ) *
              (wMinusC k φ ξ * Complex.exp (-2 * I * (θ : ℂ) * (ξ : ℂ))))
            volume 0 (2 * Real.pi / k) :=
          (continuous_const.mul (hw_cont.mul (by fun_prop))).intervalIntegrable 0 (2 * Real.pi / k)
        rw [h_rew, intervalIntegral.integral_add (hc1.add hc2) (hc3.add hc4),
          intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_add hc3 hc4,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          h_int_w, h_int_m, h_int_wm, Complex.real_smul, sub_zero] at h_int
        simp only [mul_zero, add_zero] at h_int
        have hL0 : ((2 * Real.pi / k : ℝ) : ℂ) ≠ 0 :=
          ofReal_ne_zero.mpr (div_pos (by positivity) hk).ne'
        have h2θ : ((2 * θ + k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
        rcases mul_eq_zero.mp h_int with hL_zero | hprod
        · exact absurd hL_zero hL0
        · rcases mul_eq_zero.mp hprod with hK1 | h2θ0
          · exact hK1
          · exact absurd h2θ0 h2θ
      · obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ,
            ((2 * θ + k : ℝ) : ℂ) + ((2 * θ - k : ℝ) : ℂ) * wMinusC k φ ξ ≠ 0 := by
          by_contra hnone; push Not at hnone
          have h0 := hnone 0; have hpi := hnone (Real.pi / k); rw [hw_flip] at hpi
          have hsum : 2 * ((2 * θ + k : ℝ) : ℂ) = 0 := by linear_combination h0 + hpi
          have hne : 2 * ((2 * θ + k : ℝ) : ℂ) ≠ 0 :=
            mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (by linarith))
          exact hne hsum
        have h0 := h_diff_per ξ
        rcases mul_eq_zero.mp h0 with h0 | h0
        · rcases mul_eq_zero.mp h0 with h0 | h0
          · rcases mul_eq_zero.mp h0 with hK1 | hξ0
            · exact hK1
            · exact absurd hξ0 hξ
          · exact absurd h0 (Complex.exp_ne_zero _)
        · exact absurd h0 h_exp
    have hK₂_zero : K₂ = 0 := by
      have h0 := hvan 0
      have h1 := hvan (Real.pi / k)
      rw [hK₁_zero] at h0 h1
      simp only [zero_mul, zero_add] at h0 h1
      rw [hw_flip] at h1
      have hdiff_2 : K₂ * (2 * ((2 * θ + k : ℝ) : ℂ) * wMinusC k φ 0) = 0 := by
        linear_combination h0 - h1
      have hne_pos : ((2 * θ + k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
      have hw0_ne : wMinusC k φ 0 ≠ 0 := by rw [wMinusC_def]; exact Complex.exp_ne_zero _
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hne_pos) hw0_ne)
        (hdiff_2.trans (zero_mul _).symm)
    exact ⟨hK₁_zero, hK₂_zero⟩
  exact ⟨by linear_combination -hK_poly.1, by linear_combination -hK_poly.2⟩

/-! ### Boundedness-Selected Branches and Property (P3) -/

/-- Boundedness-selected `ℂ⁺`-analytic Lax eigenfunction branch `m⁺(z)` with background wave
speed `c₀ = c0 k φ`. -/
@[expose] noncomputable def laxBranchPlusC (k φ lam : ℝ) (z : ℂ) : ℂ :=
  (((2 * lam + c0 k φ - k : ℝ) : ℂ) +
    ((2 * lam + c0 k φ + k : ℝ) : ℂ) * wPlusC k φ z) /
    (1 + wPlusC k φ z)

theorem laxBranchPlusC_def (k φ lam : ℝ) (z : ℂ) :
    laxBranchPlusC k φ lam z =
      (((2 * lam + c0 k φ - k : ℝ) : ℂ) +
        ((2 * lam + c0 k φ + k : ℝ) : ℂ) * wPlusC k φ z) /
        (1 + wPlusC k φ z) := rfl

/-- Boundedness-selected `ℂ⁻`-analytic Lax eigenfunction branch `m⁻(z)` with background wave
speed `c₀ = c0 k φ`. -/
@[expose] noncomputable def laxBranchMinusC (k φ lam : ℝ) (z : ℂ) : ℂ :=
  (((2 * lam + c0 k φ - k : ℝ) : ℂ) +
    ((2 * lam + c0 k φ + k : ℝ) : ℂ) * wMinusC k φ z) /
    (1 + wMinusC k φ z)

theorem laxBranchMinusC_def (k φ lam : ℝ) (z : ℂ) :
    laxBranchMinusC k φ lam z =
      (((2 * lam + c0 k φ - k : ℝ) : ℂ) +
        ((2 * lam + c0 k φ + k : ℝ) : ℂ) * wMinusC k φ z) /
        (1 + wMinusC k φ z) := rfl

/-- Real-line boundedness-selected Lax eigenfunction branch `m⁺(ξ)`. -/
@[expose] noncomputable def laxBranchPlus (k φ lam ξ : ℝ) : ℂ :=
  laxBranchPlusC k φ lam (ξ : ℂ)

theorem laxBranchPlus_def (k φ lam ξ : ℝ) :
    laxBranchPlus k φ lam ξ = laxBranchPlusC k φ lam (ξ : ℂ) := rfl

@[simp] theorem laxBranchPlusC_ofReal (k φ lam ξ : ℝ) :
    laxBranchPlusC k φ lam (ξ : ℂ) = laxBranchPlus k φ lam ξ := rfl

/-- Real-line boundedness-selected Lax eigenfunction branch `m⁻(ξ)`. -/
@[expose] noncomputable def laxBranchMinus (k φ lam ξ : ℝ) : ℂ :=
  laxBranchMinusC k φ lam (ξ : ℂ)

theorem laxBranchMinus_def (k φ lam ξ : ℝ) :
    laxBranchMinus k φ lam ξ = laxBranchMinusC k φ lam (ξ : ℂ) := rfl

@[simp] theorem laxBranchMinusC_ofReal (k φ lam ξ : ℝ) :
    laxBranchMinusC k φ lam (ξ : ℂ) = laxBranchMinus k φ lam ξ := rfl

/-- Setting `θ = |λ + c₀/2|` in the two-mode superposition with `(A₁, A₂) = (B₁, B₂) = (0, 1)`
when `λ + c₀/2 ≥ 0` and `(A₁, A₂) = (B₁, B₂) = (-1, 0)` when `λ + c₀/2 ≤ 0` reduces
`(laxTwoModePlus, laxTwoModeMinus)` to `(laxBranchPlus, laxBranchMinus)` while satisfying the
first-order mode-coupling relations unconditionally. -/
theorem laxTwoMode_eq_laxBranch_at_theta (k φ lam : ℝ) :
    let θ : ℝ := |lam + c0 k φ / 2|
    (0 ≤ lam + c0 k φ / 2 →
      laxTwoModePlus k φ lam θ 0 1 = laxBranchPlus k φ lam ∧
      laxTwoModeMinus k φ lam θ 0 1 = laxBranchMinus k φ lam ∧
      2 * (lam : ℂ) * 0 = -((2 * θ + c0 k φ : ℝ) : ℂ) * 0 ∧
      2 * (lam : ℂ) * 1 = ((2 * θ - c0 k φ : ℝ) : ℂ) * 1) ∧
    (lam + c0 k φ / 2 ≤ 0 →
      laxTwoModePlus k φ lam θ (-1) 0 = laxBranchPlus k φ lam ∧
      laxTwoModeMinus k φ lam θ (-1) 0 = laxBranchMinus k φ lam ∧
      2 * (lam : ℂ) * (-1) = -((2 * θ + c0 k φ : ℝ) : ℂ) * (-1) ∧
      2 * (lam : ℂ) * 0 = ((2 * θ - c0 k φ : ℝ) : ℂ) * 0) := by
  intro θ
  constructor
  · intro hpos
    have hθ : θ = lam + c0 k φ / 2 := abs_of_nonneg hpos
    have hexp : ∀ ξ : ℝ,
        Complex.exp (I * ((-θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ)) = 1 := fun ξ ↦ by
      rw [hθ]; simp
    refine ⟨?_, ?_, by ring, ?_⟩
    · ext ξ
      rw [laxTwoModePlus_def, laxTwoModePlusC_def, laxBranchPlus_def, laxBranchPlusC_def,
        hexp ξ, hθ]
      push_cast; ring
    · ext ξ
      rw [laxTwoModeMinus_def, laxTwoModeMinusC_def, laxBranchMinus_def, laxBranchMinusC_def,
        hexp ξ, hθ]
      push_cast; ring
    · rw [hθ]; push_cast; ring
  · intro hneg
    have hθ : θ = -(lam + c0 k φ / 2) := abs_of_nonpos hneg
    have hexp : ∀ ξ : ℝ,
        Complex.exp (I * ((θ + lam + c0 k φ / 2 : ℝ) : ℂ) * (ξ : ℂ)) = 1 := fun ξ ↦ by
      rw [hθ]; simp
    refine ⟨?_, ?_, ?_, by ring⟩
    · ext ξ
      rw [laxTwoModePlus_def, laxTwoModePlusC_def, laxBranchPlus_def, laxBranchPlusC_def,
        hexp ξ, hθ]
      push_cast; ring
    · ext ξ
      rw [laxTwoModeMinus_def, laxTwoModeMinusC_def, laxBranchMinus_def, laxBranchMinusC_def,
        hexp ξ, hθ]
      push_cast; ring
    · rw [hθ]; push_cast; ring

/-- Genuine-carrier counterexample showing that taking `(A₁, A₂) = (-1, -1)` or `(0, -1)` at
`θ = |λ + c₀/2|` (`k = 1`, `φ = 1`, `λ = 0`, `ξ = 0`) does not reproduce `laxBranchPlus`. -/
theorem laxTwoModePlus_neg_one_neg_one_ne_laxBranchPlus :
    let θ : ℝ := |0 + c0 1 1 / 2|
    laxTwoModePlus 1 1 0 θ (-1) (-1) 0 ≠ laxBranchPlus 1 1 0 0 ∧
    laxTwoModePlus 1 1 0 θ 0 (-1) 0 ≠ laxBranchPlus 1 1 0 0 := by
  intro θ
  have hc0 : 1 < c0 1 1 := c0_gt zero_lt_one zero_lt_one
  have hθ : θ = c0 1 1 / 2 := by dsimp only [θ]; rw [zero_add, abs_of_nonneg (by linarith)]
  have hw : wPlusC 1 1 (0 : ℂ) = ((Real.exp (-1) : ℝ) : ℂ) := by
    rw [wPlusC_def, mul_zero, zero_sub, ← Complex.ofReal_neg, Complex.ofReal_exp]
  have hwp : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hne : 1 + wPlusC 1 1 (0 : ℂ) ≠ 0 :=
    one_add_wPlusC_ne_zero zero_lt_one zero_lt_one (by simp)
  have hbr : laxBranchPlus 1 1 0 0 =
      (((c0 1 1 - 1 + (c0 1 1 + 1) * Real.exp (-1)) / (1 + Real.exp (-1)) : ℝ) : ℂ) := by
    rw [laxBranchPlus_def, laxBranchPlusC_def, ofReal_zero, hw]
    push_cast; ring
  have hbr_pos : 0 < (laxBranchPlus 1 1 0 0).re := by
    rw [hbr, ofReal_re]
    exact div_pos (by nlinarith) (by positivity)
  constructor
  · intro hEq
    have htm : laxTwoModePlus 1 1 0 θ (-1) (-1) 0 = ((-2 * c0 1 1 : ℝ) : ℂ) := by
      rw [laxTwoModePlus_def, laxTwoModePlusC_def, hθ]
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      push_cast; field_simp [hne]; ring
    have hre := congrArg Complex.re hEq
    rw [htm, ofReal_re] at hre
    linarith
  · intro hEq
    have htm : laxTwoModePlus 1 1 0 θ 0 (-1) 0 = -laxBranchPlus 1 1 0 0 := by
      rw [laxTwoModePlus_def, laxTwoModePlusC_def, laxBranchPlus_def, laxBranchPlusC_def, hθ]
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_add, add_zero]
      push_cast; ring
    have hre := congrArg Complex.re hEq
    rw [htm, Complex.neg_re] at hre
    linarith

/-- For every `k, φ > 0` and `lam : ℝ`, `(laxBranchPlus k φ lam, laxBranchMinus k φ lam)` solves
`IsLaxTravelingODE` at `Ω = 0` on `U(ξ) = periodicWave k φ 0 ξ 0` with speed `c₀ = c0 k φ`. -/
theorem laxBranch_isLaxTravelingODE {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (lam : ℝ) :
    IsLaxTravelingODE (fun ξ ↦ periodicWave k φ 0 ξ 0) (c0 k φ) lam 0
      (laxBranchPlus k φ lam) (laxBranchMinus k φ lam) := by
  let θ : ℝ := |lam + c0 k φ / 2|
  have hθ : θ ^ 2 = 0 + (lam + c0 k φ / 2) ^ 2 := by rw [zero_add, sq_abs]
  rcases le_total 0 (lam + c0 k φ / 2) with hpos | hneg
  · obtain ⟨hP, hM, hc1, hc2⟩ := (laxTwoMode_eq_laxBranch_at_theta k φ lam).1 hpos
    rw [← hP, ← hM]
    exact (laxTwoMode_ode_iff hk hφ hθ 0 1 0 1).2.1 ⟨hc1, hc2⟩
  · obtain ⟨hP, hM, hc1, hc2⟩ := (laxTwoMode_eq_laxBranch_at_theta k φ lam).2 hneg
    rw [← hP, ← hM]
    exact (laxTwoMode_ode_iff hk hφ hθ (-1) 0 (-1) 0).2.1 ⟨hc1, hc2⟩

/-- Spatial `(2 π / k)`-periodicity of `laxBranchPlus`. -/
theorem laxBranchPlus_periodic {k : ℝ} (hk : 0 < k) (φ lam ξ : ℝ) :
    laxBranchPlus k φ lam (ξ + 2 * Real.pi / k) = laxBranchPlus k φ lam ξ := by
  have hw : wPlusC k φ ((ξ + 2 * Real.pi / k : ℝ) : ℂ) = wPlusC k φ (ξ : ℂ) := by
    rw [wPlusC_def, wPlusC_def,
      show I * (k : ℂ) * ((ξ + 2 * Real.pi / k : ℝ) : ℂ) - (φ : ℂ) =
        (I * (k : ℂ) * (ξ : ℂ) - (φ : ℂ)) +
          I * (1 : ℤ) * (k : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, exp_I_mul_period_eq_one hk 1, mul_one]
  rw [laxBranchPlus_def, laxBranchPlusC_def, laxBranchPlus_def, laxBranchPlusC_def, hw]

/-- Spatial `(2 π / k)`-periodicity of `laxBranchMinus`. -/
theorem laxBranchMinus_periodic {k : ℝ} (hk : 0 < k) (φ lam ξ : ℝ) :
    laxBranchMinus k φ lam (ξ + 2 * Real.pi / k) = laxBranchMinus k φ lam ξ := by
  have hw : wMinusC k φ ((ξ + 2 * Real.pi / k : ℝ) : ℂ) = wMinusC k φ (ξ : ℂ) := by
    rw [wMinusC_def, wMinusC_def,
      show I * (k : ℂ) * ((ξ + 2 * Real.pi / k : ℝ) : ℂ) + (φ : ℂ) =
        (I * (k : ℂ) * (ξ : ℂ) + (φ : ℂ)) +
          I * (1 : ℤ) * (k : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, exp_I_mul_period_eq_one hk 1, mul_one]
  rw [laxBranchMinus_def, laxBranchMinusC_def, laxBranchMinus_def, laxBranchMinusC_def, hw]

/-- Complex differentiability of `laxBranchPlusC k φ lam` on `{z ∈ ℂ | 0 ≤ z.im}`. -/
theorem differentiableAt_laxBranchPlusC {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (lam : ℝ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    DifferentiableAt ℂ (laxBranchPlusC k φ lam) z := by
  rw [funext (laxBranchPlusC_def k φ lam)]
  have hw := (hasDerivAt_wPlusC_z k φ z).differentiableAt
  exact (differentiableAt_const _ |>.add (differentiableAt_const _ |>.mul hw)).div
    (differentiableAt_const _ |>.add hw) (one_add_wPlusC_ne_zero hk hφ hz)

/-- Complex differentiability of `laxBranchMinusC k φ lam` on `{z ∈ ℂ | z.im ≤ 0}`. -/
theorem differentiableAt_laxBranchMinusC {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (lam : ℝ)
    {z : ℂ} (hz : z.im ≤ 0) :
    DifferentiableAt ℂ (laxBranchMinusC k φ lam) z := by
  rw [funext (laxBranchMinusC_def k φ lam)]
  have hw := (hasDerivAt_wMinusC_z k φ z).differentiableAt
  exact (differentiableAt_const _ |>.add (differentiableAt_const _ |>.mul hw)).div
    (differentiableAt_const _ |>.add hw) (one_add_wMinusC_ne_zero hk hφ hz)

/-- Uniform upper-half-plane boundedness of `laxBranchPlusC k φ lam` on `{z ∈ ℂ | 0 ≤ z.im}`. -/
theorem laxBranchPlusC_bounded {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (lam : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖laxBranchPlusC k φ lam z‖ ≤ M := by
  let a : ℂ := ((2 * lam + c0 k φ - k : ℝ) : ℂ)
  let b : ℂ := ((2 * lam + c0 k φ + k : ℝ) : ℂ)
  have h1sub : 0 < 1 - Real.exp (-φ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  refine ⟨(‖a‖ + ‖b‖ * Real.exp (-φ)) / (1 - Real.exp (-φ)), fun z hz ↦ ?_⟩
  rw [laxBranchPlusC_def, norm_div]
  have hw_le : ‖wPlusC k φ z‖ ≤ Real.exp (-φ) := by
    rw [norm_wPlusC, Real.exp_le_exp]; nlinarith
  have hnum : ‖a + b * wPlusC k φ z‖ ≤ ‖a‖ + ‖b‖ * Real.exp (-φ) :=
    (norm_add_le _ _).trans (add_le_add le_rfl ((norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))))
  exact div_le_div₀ (by positivity) hnum h1sub (one_sub_exp_neg_le_norm_one_add_wPlusC hk φ hz)

/-- Uniform lower-half-plane boundedness of `laxBranchMinusC k φ lam` on `{z ∈ ℂ | z.im ≤ 0}`. -/
theorem laxBranchMinusC_bounded {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (lam : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, z.im ≤ 0 → ‖laxBranchMinusC k φ lam z‖ ≤ M := by
  let a : ℂ := ((2 * lam + c0 k φ - k : ℝ) : ℂ)
  let b : ℂ := ((2 * lam + c0 k φ + k : ℝ) : ℂ)
  have h1sub : 0 < 1 - Real.exp (-φ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  refine ⟨(‖a‖ * Real.exp (-φ) + ‖b‖) / (1 - Real.exp (-φ)), fun z hz ↦ ?_⟩
  have hw_ne : wMinusC k φ z ≠ 0 := by rw [wMinusC_def]; exact Complex.exp_ne_zero _
  have hrew : laxBranchMinusC k φ lam z =
      (a * (wMinusC k φ z)⁻¹ + b) / ((wMinusC k φ z)⁻¹ + 1) := by
    rw [laxBranchMinusC_def]
    field_simp [hw_ne, one_add_wMinusC_ne_zero hk hφ hz]; ring
  have hinv_le : ‖(wMinusC k φ z)⁻¹‖ ≤ Real.exp (-φ) := by
    rw [norm_inv, norm_wMinusC, ← Real.exp_neg, Real.exp_le_exp]
    nlinarith
  have hden : 1 - Real.exp (-φ) ≤ ‖(wMinusC k φ z)⁻¹ + 1‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-(wMinusC k φ z)⁻¹)
    rw [norm_one, norm_neg, show (1 : ℂ) - -(wMinusC k φ z)⁻¹ = (wMinusC k φ z)⁻¹ + 1 by ring]
      at htri
    linarith
  have hnum : ‖a * (wMinusC k φ z)⁻¹ + b‖ ≤ ‖a‖ * Real.exp (-φ) + ‖b‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _))) le_rfl)
  rw [hrew, norm_div]
  exact div_le_div₀ (by positivity) hnum h1sub hden

/-- **Property (P3)**: for every `k, φ > 0`, `ξ₀ : ℝ`, and `lam : ℝ`, the traveling branches
`m^±(x - c₀ t - ξ₀)` solve the full spacetime Benjamin–Ono Lax pair on `periodicWave k φ ξ₀`, are
`(2 π / k)`-periodic in `x`, extend complex-analytically to `ℂ⁺` (resp. `ℂ⁻`), and are uniformly
bounded on `ℂ⁺` (resp. `ℂ⁻`). -/
theorem laxBranch_property_P3 {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (ξ₀ lam : ℝ) :
    IsLaxPairSolution (periodicWave k φ ξ₀) lam
      (fun x t ↦ laxBranchPlus k φ lam (twCoord (c0 k φ) ξ₀ x t))
      (fun x t ↦ laxBranchMinus k φ lam (twCoord (c0 k φ) ξ₀ x t)) ∧
    (∀ x t : ℝ,
      laxBranchPlus k φ lam (twCoord (c0 k φ) ξ₀ (x + 2 * Real.pi / k) t) =
        laxBranchPlus k φ lam (twCoord (c0 k φ) ξ₀ x t)) ∧
    (∀ x t : ℝ,
      laxBranchMinus k φ lam (twCoord (c0 k φ) ξ₀ (x + 2 * Real.pi / k) t) =
        laxBranchMinus k φ lam (twCoord (c0 k φ) ξ₀ x t)) ∧
    (∀ (t : ℝ) {z : ℂ}, 0 ≤ z.im →
      DifferentiableAt ℂ (fun w ↦ laxBranchPlusC k φ lam (twCoordC (c0 k φ) ξ₀ w t)) z) ∧
    (∀ (t : ℝ) {z : ℂ}, z.im ≤ 0 →
      DifferentiableAt ℂ (fun w ↦ laxBranchMinusC k φ lam (twCoordC (c0 k φ) ξ₀ w t)) z) ∧
    (∃ M : ℝ, ∀ (t : ℝ) (z : ℂ), 0 ≤ z.im →
      ‖laxBranchPlusC k φ lam (twCoordC (c0 k φ) ξ₀ z t)‖ ≤ M) ∧
    (∃ M : ℝ, ∀ (t : ℝ) (z : ℂ), z.im ≤ 0 →
      ‖laxBranchMinusC k φ lam (twCoordC (c0 k φ) ξ₀ z t)‖ ≤ M) := by
  have hu_eq : ∀ x t : ℝ, periodicWave k φ ξ₀ x t =
      periodicWave k φ 0 (twCoord (c0 k φ) ξ₀ x t) 0 := fun x t ↦ by
    rw [periodicWave_def, periodicWave_def, twCoord_def (c0 k φ) 0 _ 0]; simp
  have hSol : IsLaxPairSolution (periodicWave k φ ξ₀) lam
      (fun x t ↦ laxBranchPlus k φ lam (twCoord (c0 k φ) ξ₀ x t))
      (fun x t ↦ laxBranchMinus k φ lam (twCoord (c0 k φ) ξ₀ x t)) := by
    convert isLaxPairSolution_of_travelingODE hu_eq (laxBranch_isLaxTravelingODE hk hφ lam)
      using 1 <;> (ext x t; simp)
  have hPerP : ∀ x t : ℝ,
      laxBranchPlus k φ lam (twCoord (c0 k φ) ξ₀ (x + 2 * Real.pi / k) t) =
        laxBranchPlus k φ lam (twCoord (c0 k φ) ξ₀ x t) := fun x t ↦ by
    rw [show twCoord (c0 k φ) ξ₀ (x + 2 * Real.pi / k) t =
      twCoord (c0 k φ) ξ₀ x t + 2 * Real.pi / k by rw [twCoord_def, twCoord_def]; ring]
    exact laxBranchPlus_periodic hk φ lam _
  have hPerM : ∀ x t : ℝ,
      laxBranchMinus k φ lam (twCoord (c0 k φ) ξ₀ (x + 2 * Real.pi / k) t) =
        laxBranchMinus k φ lam (twCoord (c0 k φ) ξ₀ x t) := fun x t ↦ by
    rw [show twCoord (c0 k φ) ξ₀ (x + 2 * Real.pi / k) t =
      twCoord (c0 k φ) ξ₀ x t + 2 * Real.pi / k by rw [twCoord_def, twCoord_def]; ring]
    exact laxBranchMinus_periodic hk φ lam _
  obtain ⟨MP, hMP⟩ := laxBranchPlusC_bounded hk hφ lam
  obtain ⟨MM, hMM⟩ := laxBranchMinusC_bounded hk hφ lam
  refine ⟨hSol, hPerP, hPerM, fun t z hz ↦ ?_, fun t z hz ↦ ?_,
    ⟨MP, fun t z hz ↦ hMP _ (by simp [hz])⟩, ⟨MM, fun t z hz ↦ hMM _ (by simp [hz])⟩⟩
  · exact (differentiableAt_laxBranchPlusC hk hφ lam (by simp [hz])).comp z
      (hasDerivAt_twCoordC_z (c0 k φ) ξ₀ z t).differentiableAt
  · exact (differentiableAt_laxBranchMinusC hk hφ lam (by simp [hz])).comp z
      (hasDerivAt_twCoordC_z (c0 k φ) ξ₀ z t).differentiableAt

end Papers.arxiv_2312_10268

end
