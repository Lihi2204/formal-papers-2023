module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05833.Stratified1D

/-!
# Stratified 1D Characteristic Moment Equations

Formalization of Section 5.2 of Pironneau and Tournier (`arXiv:2306.05833`) under standard Lean
axioms:

1. **Stratified 1D characteristic solution with ground albedo**: `charIntensity1D`, reduction to
   the reflection-free integral form at $r = 0$, exact satisfaction of the specular boundary
   conditions `StratifiedBoundaryCond`, and differentiation along optical depth verifying the
   1D transport equation $\mu \partial_\tau I + \kappa I = \kappa S$.
2. **Exact angular-moment equations in terms of exponential integrals**: boundary source terms
   `stratifiedBoundaryTerm` ($S_i$), Green's function kernels `stratifiedGreenKernel` ($F_i$),
   and exact moment identities `meanIntensity1D_charIntensity1D_eq` ($J$),
   `flux1D_charIntensity1D_eq` ($K$), and `secondMoment1D_charIntensity1D_eq` ($L$) for
   quadratic-in-$\mu$ source terms $S(t, \mu) = R(t) + P(t) \mu^2$, together with the
   $(\mathcal{R}, \mathcal{P})$ scaling corollaries.

## Source correspondence

- `scatteringPHT.tex`, Section 5.2 (compiled lines 511–629):
  equations `\eqref{source}`, `\eqref{algo:two}`, and `\eqref{IntForm}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open MeasureTheory Filter Set
open scoped Interval Topology

/-! ### 1. Stratified 1D characteristic solution with ground reflection (`\eqref{IntForm}`) -/

/-- Method-of-characteristics radiance $I(\tau, \mu)$ on $[0, Z] \times [-1, 1]$ solving
$(\mu \partial_\tau + \kappa) I = \kappa S(\tau, \mu)$ with ground albedo $r$ and boundary fluxes
$Q^+, Q^-$ (`\eqref{RTSlab2}`, `\eqref{IntForm}`). -/
def charIntensity1D (κ Z r Q_plus Q_minus : ℝ) (S : ℝ → ℝ → ℝ) (τ μ : ℝ) : ℝ :=
  if 0 < μ then
    (μ * Q_plus + r * μ * Q_minus * Real.exp (-κ * Z / μ)) * Real.exp (-κ * τ / μ) +
      r * Real.exp (-κ * τ / μ) *
        (∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * (κ / μ) * S t (-μ)) +
      ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * (κ / μ) * S t μ
  else if μ < 0 then
    (-μ) * Q_minus * Real.exp (-κ * (Z - τ) / (-μ)) +
      ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / (-μ)) * (κ / (-μ)) * S t μ
  else 0

/-- Function-level unfolding lemma for `charIntensity1D`. -/
theorem charIntensity1D_def :
    charIntensity1D = fun (κ Z r Q_plus Q_minus : ℝ) (S : ℝ → ℝ → ℝ) (τ μ : ℝ) ↦
      if 0 < μ then
        (μ * Q_plus + r * μ * Q_minus * Real.exp (-κ * Z / μ)) * Real.exp (-κ * τ / μ) +
          r * Real.exp (-κ * τ / μ) *
            (∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * (κ / μ) * S t (-μ)) +
          ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * (κ / μ) * S t μ
      else if μ < 0 then
        (-μ) * Q_minus * Real.exp (-κ * (Z - τ) / (-μ)) +
          ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / (-μ)) * (κ / (-μ)) * S t μ
      else 0 := by
  funext κ Z r Q_plus Q_minus S τ μ; rw [charIntensity1D]

/-- Pointwise evaluation of `charIntensity1D` for upward directions $\mu > 0$. -/
theorem charIntensity1D_pos (κ Z r Q_plus Q_minus : ℝ) (S : ℝ → ℝ → ℝ) (τ : ℝ) {μ : ℝ}
    (hμ : 0 < μ) :
    charIntensity1D κ Z r Q_plus Q_minus S τ μ =
      (μ * Q_plus + r * μ * Q_minus * Real.exp (-κ * Z / μ)) * Real.exp (-κ * τ / μ) +
        r * Real.exp (-κ * τ / μ) *
          (∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * (κ / μ) * S t (-μ)) +
        ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * (κ / μ) * S t μ := by
  rw [charIntensity1D]; split_ifs; rfl

/-- Pointwise evaluation of `charIntensity1D` for downward directions $\mu < 0$. -/
theorem charIntensity1D_neg (κ Z r Q_plus Q_minus : ℝ) (S : ℝ → ℝ → ℝ) (τ : ℝ) {μ : ℝ}
    (hμ : μ < 0) :
    charIntensity1D κ Z r Q_plus Q_minus S τ μ =
      (-μ) * Q_minus * Real.exp (-κ * (Z - τ) / (-μ)) +
        ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / (-μ)) * (κ / (-μ)) * S t μ := by
  rw [charIntensity1D]; split_ifs with h1
  · exact absurd (h1.trans hμ) (lt_irrefl 0)
  · rfl

/-- Pointwise evaluation of `charIntensity1D` at $\mu = 0$. -/
@[simp] theorem charIntensity1D_zero (κ Z r Q_plus Q_minus : ℝ) (S : ℝ → ℝ → ℝ) (τ : ℝ) :
    charIntensity1D κ Z r Q_plus Q_minus S τ 0 = 0 := by
  simp [charIntensity1D]

/-- At zero ground albedo $r = 0$, `charIntensity1D` reduces to the reflection-free characteristic
integral formula (`\eqref{IntForm}`). -/
theorem charIntensity1D_zero_refl (κ Z Q_plus Q_minus : ℝ) (S : ℝ → ℝ → ℝ) (τ μ : ℝ) :
    charIntensity1D κ Z 0 Q_plus Q_minus S τ μ =
      if 0 < μ then
        μ * Q_plus * Real.exp (-κ * τ / μ) +
          ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * (κ / μ) * S t μ
      else if μ < 0 then
        (-μ) * Q_minus * Real.exp (-κ * (Z - τ) / (-μ)) +
          ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / (-μ)) * (κ / (-μ)) * S t μ
      else 0 := by
  rw [charIntensity1D]; split_ifs <;> ring

/-- `charIntensity1D` satisfies the specular ground and top boundary conditions
`StratifiedBoundaryCond Z r Q_plus Q_minus` for all $0 < \mu < 1$. -/
theorem charIntensity1D_satisfies_boundaryCond (κ Z r Q_plus Q_minus : ℝ) (S : ℝ → ℝ → ℝ) :
    StratifiedBoundaryCond Z r Q_plus Q_minus (charIntensity1D κ Z r Q_plus Q_minus S) := by
  rw [stratifiedBoundaryCond_iff]
  intro μ hμ
  refine ⟨?_, ?_⟩
  · rw [charIntensity1D_pos κ Z r Q_plus Q_minus S 0 hμ.1,
      charIntensity1D_neg κ Z r Q_plus Q_minus S 0 (neg_lt_zero.mpr hμ.1)]
    simp only [mul_zero, zero_div, Real.exp_zero, mul_one, Ioo_self,
      Measure.restrict_empty, integral_zero_measure, add_zero, neg_neg, sub_zero]
    ring
  · rw [charIntensity1D_neg κ Z r Q_plus Q_minus S Z (neg_lt_zero.mpr hμ.1)]
    simp only [neg_neg, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one, Ioo_self,
      Measure.restrict_empty, integral_zero_measure, add_zero]

/-- For every $\mu \ne 0$, $\tau \in (0, Z)$, and source $t \mapsto S(t, \mu)$ continuous on
$[0, Z]$, `charIntensity1D` is differentiable in $\tau$ and satisfies the 1D transport ODE
$\mu \partial_\tau I + \kappa I = \kappa S(\tau, \mu)$. -/
theorem hasDerivAt_charIntensity1D {κ Z r Q_plus Q_minus τ μ : ℝ} {S : ℝ → ℝ → ℝ}
    (hτ₀ : 0 < τ) (hτZ : τ < Z) (hμ : μ ≠ 0)
    (hS : ContinuousOn (fun t ↦ S t μ) (Icc 0 Z)) :
    ∃ dI : ℝ, HasDerivAt (fun x ↦ charIntensity1D κ Z r Q_plus Q_minus S x μ) dI τ ∧
      μ * dI + κ * charIntensity1D κ Z r Q_plus Q_minus S τ μ = κ * S τ μ := by
  have hτ_mem : τ ∈ Ioo 0 Z := ⟨hτ₀, hτZ⟩
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · set ν : ℝ := -μ
    have hν : 0 < ν := neg_pos.mpr hμ_neg
    set g : ℝ → ℝ := fun t ↦ Real.exp (-κ * t / ν) * (κ / ν) * S t μ
    have hg_cont : ContinuousOn g (Icc 0 Z) := by
      have he : ContinuousOn (fun t : ℝ ↦ Real.exp (-κ * t / ν) * (κ / ν)) (Icc 0 Z) := by
        fun_prop
      exact he.mul hS
    set F : ℝ → ℝ := fun x ↦ ∫ t in x..Z, g t
    have hg_int : IntervalIntegrable g volume τ Z := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτZ.le]
      exact hg_cont.mono (Icc_subset_Icc hτ₀.le le_rfl)
    have hF_deriv : HasDerivAt F (-g τ) τ :=
      intervalIntegral.integral_hasDerivAt_left hg_int
        ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ_mem)
        ((hg_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hτ_mem))
    set C : ℝ := ν * Q_minus * Real.exp (-κ * Z / ν)
    have hE_deriv : HasDerivAt (fun x ↦ Real.exp (κ * x / ν))
        (Real.exp (κ * τ / ν) * (κ / ν)) τ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ κ * x / ν) (κ / ν) τ := by
        simpa using (((hasDerivAt_id τ).const_mul κ).div_const ν)
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (κ * τ / ν)).comp τ h1
    have hev : (fun x ↦ charIntensity1D κ Z r Q_plus Q_minus S x μ) =ᶠ[𝓝 τ]
        fun x ↦ Real.exp (κ * x / ν) * (C + F x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ_mem] with x (hx : x ∈ Ioo 0 Z)
      dsimp only [F]
      rw [charIntensity1D_neg κ Z r Q_plus Q_minus S x hμ_neg]
      have hF_eq : (∫ t in x..Z, g t) = ∫ t in Ioo x Z, g t := by
        rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
      have hmul_int : Real.exp (κ * x / ν) * (∫ t in x..Z, g t) =
          ∫ t in Ioo x Z, Real.exp (-κ * (t - x) / ν) * (κ / ν) * S t μ := by
        rw [hF_eq, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only [g]; rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
        exact congrArg (fun u ↦ Real.exp u * (κ / ν) * S t μ) (by ring)
      dsimp only [C, ν]; rw [mul_add, hmul_int]; congr 1
      calc -μ * Q_minus * Real.exp (-κ * (Z - x) / -μ)
        _ = Real.exp (κ * x / -μ) * (-μ * Q_minus * Real.exp (-κ * Z / -μ)) := by
            rw [mul_left_comm, ← Real.exp_add]
            exact congrArg (fun u ↦ -μ * Q_minus * Real.exp u) (by ring)
    have hprod := (hE_deriv.mul (hF_deriv.const_add C)).congr_of_eventuallyEq hev
    refine ⟨_, hprod, ?_⟩
    have hval : charIntensity1D κ Z r Q_plus Q_minus S τ μ =
        Real.exp (κ * τ / ν) * (C + F τ) := hev.self_of_nhds
    rw [hval]
    have hexp_cancel : Real.exp (κ * τ / ν) * Real.exp (-κ * τ / ν) = 1 := by
      rw [← Real.exp_add, show κ * τ / ν + -κ * τ / ν = 0 by ring, Real.exp_zero]
    dsimp only [g, ν]
    calc μ * (Real.exp (κ * τ / (-μ)) * (κ / (-μ)) * (C + F τ) +
            Real.exp (κ * τ / (-μ)) * -(Real.exp (-κ * τ / (-μ)) * (κ / (-μ)) * S τ μ)) +
          κ * (Real.exp (κ * τ / (-μ)) * (C + F τ))
      _ = (μ * (κ / (-μ)) + κ) * (Real.exp (κ * τ / (-μ)) * (C + F τ)) -
            (μ * (κ / (-μ))) * (Real.exp (κ * τ / (-μ)) * Real.exp (-κ * τ / (-μ))) * S τ μ := by
          ring
      _ = κ * S τ μ := by
          have h1 : μ * (κ / (-μ)) + κ = 0 := by field_simp; ring
          have h2 : μ * (κ / (-μ)) = -κ := by field_simp
          rw [h1, h2, hexp_cancel]; ring
  · exact absurd rfl hμ
  · set g : ℝ → ℝ := fun t ↦ Real.exp (κ * t / μ) * (κ / μ) * S t μ
    have hg_cont : ContinuousOn g (Icc 0 Z) := by
      have he : ContinuousOn (fun t : ℝ ↦ Real.exp (κ * t / μ) * (κ / μ)) (Icc 0 Z) := by
        fun_prop
      exact he.mul hS
    set F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
    have hg_int : IntervalIntegrable g volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ₀.le]
      exact hg_cont.mono (Icc_subset_Icc le_rfl hτZ.le)
    have hF_deriv : HasDerivAt F (g τ) τ :=
      intervalIntegral.integral_hasDerivAt_right hg_int
        ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ_mem)
        ((hg_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hτ_mem))
    set C : ℝ := (μ * Q_plus + r * μ * Q_minus * Real.exp (-κ * Z / μ)) +
      r * ∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * (κ / μ) * S t (-μ)
    have hE_deriv : HasDerivAt (fun x ↦ Real.exp (-κ * x / μ))
        (Real.exp (-κ * τ / μ) * (-κ / μ)) τ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -κ * x / μ) (-κ / μ) τ := by
        simpa using (((hasDerivAt_id τ).const_mul (-κ)).div_const μ)
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-κ * τ / μ)).comp τ h1
    have hev : (fun x ↦ charIntensity1D κ Z r Q_plus Q_minus S x μ) =ᶠ[𝓝 τ]
        fun x ↦ Real.exp (-κ * x / μ) * (C + F x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ_mem] with x (hx : x ∈ Ioo 0 Z)
      dsimp only [F]
      rw [charIntensity1D_pos κ Z r Q_plus Q_minus S x hμ_pos]
      have hF_eq : (∫ t in (0 : ℝ)..x, g t) = ∫ t in Ioo 0 x, g t := by
        rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
      have hmul_int : Real.exp (-κ * x / μ) * (∫ t in (0 : ℝ)..x, g t) =
          ∫ t in Ioo 0 x, Real.exp (-κ * (x - t) / μ) * (κ / μ) * S t μ := by
        rw [hF_eq, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only [g]; rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
        exact congrArg (fun u ↦ Real.exp u * (κ / μ) * S t μ) (by ring)
      dsimp only [C]; rw [mul_add, hmul_int]; ring
    have hprod := (hE_deriv.mul (hF_deriv.const_add C)).congr_of_eventuallyEq hev
    refine ⟨_, hprod, ?_⟩
    have hval : charIntensity1D κ Z r Q_plus Q_minus S τ μ =
        Real.exp (-κ * τ / μ) * (C + F τ) := hev.self_of_nhds
    rw [hval]
    have hexp_cancel : Real.exp (-κ * τ / μ) * Real.exp (κ * τ / μ) = 1 := by
      rw [← Real.exp_add, show -κ * τ / μ + κ * τ / μ = 0 by ring, Real.exp_zero]
    dsimp only [g]
    calc μ * (Real.exp (-κ * τ / μ) * (-κ / μ) * (C + F τ) +
            Real.exp (-κ * τ / μ) * (Real.exp (κ * τ / μ) * (κ / μ) * S τ μ)) +
          κ * (Real.exp (-κ * τ / μ) * (C + F τ))
      _ = (μ * (-κ / μ) + κ) * (Real.exp (-κ * τ / μ) * (C + F τ)) +
            (μ * (κ / μ)) * (Real.exp (-κ * τ / μ) * Real.exp (κ * τ / μ)) * S τ μ := by ring
      _ = κ * S τ μ := by
          have h1 : μ * (-κ / μ) + κ = 0 := by field_simp; ring
          have h2 : μ * (κ / μ) = κ := by field_simp
          rw [h1, h2, hexp_cancel]; ring

/-! ### 2. Exact angular-moment representation (`\label{algo:two}`, `\eqref{source}`) -/

/-- Boundary source contribution $S_i(\tau)$ in the moment-reduced 1D RTE (`\eqref{source}`):
$S_i(\tau) = \frac{1}{2} E_i(\kappa \tau) Q^+ + \frac{(-1)^{i - 1}}{2}
(E_i(\kappa (Z - \tau)) + r E_i(\kappa (Z + \tau))) Q^-$. -/
def stratifiedBoundaryTerm (i : ℕ) (κ Z r Q_plus Q_minus τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * expIntegral i (κ * τ) * Q_plus +
    (((-1 : ℝ) ^ (i - 1)) / 2) *
      (expIntegral i (κ * (Z - τ)) + r * expIntegral i (κ * (Z + τ))) * Q_minus

/-- Function-level unfolding lemma for `stratifiedBoundaryTerm`. -/
theorem stratifiedBoundaryTerm_def :
    stratifiedBoundaryTerm = fun (i : ℕ) (κ Z r Q_plus Q_minus τ : ℝ) ↦
      (1 / 2 : ℝ) * expIntegral i (κ * τ) * Q_plus +
        (((-1 : ℝ) ^ (i - 1)) / 2) *
          (expIntegral i (κ * (Z - τ)) + r * expIntegral i (κ * (Z + τ))) * Q_minus := by
  funext i κ Z r Q_plus Q_minus τ; rw [stratifiedBoundaryTerm]

/-- Pointwise evaluation lemma for `stratifiedBoundaryTerm`. -/
theorem stratifiedBoundaryTerm_apply (i : ℕ) (κ Z r Q_plus Q_minus τ : ℝ) :
    stratifiedBoundaryTerm i κ Z r Q_plus Q_minus τ =
      (1 / 2 : ℝ) * expIntegral i (κ * τ) * Q_plus +
        (((-1 : ℝ) ^ (i - 1)) / 2) *
          (expIntegral i (κ * (Z - τ)) + r * expIntegral i (κ * (Z + τ))) * Q_minus := by
  rw [stratifiedBoundaryTerm]

/-- Green's function kernel $F_i(\tau, t) = \frac{1}{2} E_i(\kappa |\tau - t|) +
\frac{r}{2} E_i(\kappa |\tau + t|)$ (`\eqref{source}`, with index-consistent $E_i$). -/
def stratifiedGreenKernel (i : ℕ) (κ r τ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * expIntegral i (κ * |τ - t|) + (r / 2) * expIntegral i (κ * |τ + t|)

/-- Function-level unfolding lemma for `stratifiedGreenKernel`. -/
theorem stratifiedGreenKernel_def :
    stratifiedGreenKernel = fun (i : ℕ) (κ r τ t : ℝ) ↦
      (1 / 2 : ℝ) * expIntegral i (κ * |τ - t|) + (r / 2) * expIntegral i (κ * |τ + t|) := by
  funext i κ r τ t; rw [stratifiedGreenKernel]

/-- Pointwise evaluation lemma for `stratifiedGreenKernel`. -/
theorem stratifiedGreenKernel_apply (i : ℕ) (κ r τ t : ℝ) :
    stratifiedGreenKernel i κ r τ t =
      (1 / 2 : ℝ) * expIntegral i (κ * |τ - t|) + (r / 2) * expIntegral i (κ * |τ + t|) := by
  rw [stratifiedGreenKernel]

/-- At zero ground albedo $r = 0$, `stratifiedGreenKernel` reduces to
$\frac{1}{2} E_i(\kappa |\tau - t|)$. -/
@[simp] theorem stratifiedGreenKernel_zero_refl (i : ℕ) (κ τ t : ℝ) :
    stratifiedGreenKernel i κ 0 τ t = (1 / 2 : ℝ) * expIntegral i (κ * |τ - t|) := by
  simp [stratifiedGreenKernel]

private lemma intervalIntegrable_neg_one_one_of_Ioo {f : ℝ → ℝ}
    (hpos : IntegrableOn f (Ioo (0 : ℝ) 1))
    (hneg : IntegrableOn (fun μ ↦ f (-μ)) (Ioo (0 : ℝ) 1)) :
    IntervalIntegrable f volume (-1) 1 := by
  have h_pos_Ioc : IntegrableOn f (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hpos
  have h_neg_Ioc : IntegrableOn f (Ioc (-1) 0) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding (s := Ioo (-1) 0) (f := f)
    have hpre : Neg.neg ⁻¹' Ioo (-1 : ℝ) 0 = Ioo 0 1 := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    rw [hpre] at hcomp
    exact hcomp.mp hneg
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mpr h_neg_Ioc
    |>.trans ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h_pos_Ioc)

private lemma integral_Icc_neg_one_one_eq_Ioo {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    ∫ μ in (-1 : ℝ)..1, f μ =
      (∫ μ in Ioo (0 : ℝ) 1, f μ) + (∫ μ in Ioo (0 : ℝ) 1, f (-μ)) := by
  have h1 : IntervalIntegrable f volume (-1) 0 := hf.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_right (by norm_num))
  have h2 : IntervalIntegrable f volume 0 1 := hf.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ μ in (-1 : ℝ)..0, f μ = ∫ μ in (0 : ℝ)..1, f (-μ) := by
    simp [intervalIntegral.integral_comp_neg]
  rw [hneg, add_comm, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

private lemma ae_eq_Ioo_union {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (Ioo a b ∪ Ioo b c : Set ℝ) =ᵐ[volume] Ioo a c := by
  rw [ae_eq_set]
  have h1 : (Ioo a b ∪ Ioo b c) \ Ioo a c = ∅ := by
    ext t
    simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) h3
    · exact h3 h1 (h2.trans hbc)
    · exact h3 (hab.trans h1) h2
  have h2 : Ioo a c \ (Ioo a b ∪ Ioo b c) = {b} := by
    ext t
    simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_singleton_iff, not_or, not_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, hl, hr⟩
      have hb1 : b ≤ t := not_lt.mp (hl h1)
      have hb2 : t ≤ b := not_lt.mp fun hgt ↦ hr hgt h2
      linarith
    · rintro rfl
      exact ⟨⟨hab, hbc⟩, fun _ ↦ lt_irrefl t, fun h ↦ absurd h (lt_irrefl t)⟩
  simp [h1, h2]

private lemma setIntegral_Ioo_split {g : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hg : IntegrableOn g (Ioo a c)) :
    ∫ t in Ioo a c, g t = (∫ t in Ioo a b, g t) + (∫ t in Ioo b c, g t) := by
  have hdisj : Disjoint (Ioo a b) (Ioo b c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
  rw [← setIntegral_congr_set (ae_eq_Ioo_union hab hbc),
    setIntegral_union hdisj measurableSet_Ioo
      (hg.mono_set (Ioo_subset_Ioo_right hbc.le)) (hg.mono_set (Ioo_subset_Ioo_left hab.le))]

private lemma integrableOn_exp_mul {κ μ : ℝ} {d f : ℝ → ℝ} {s : Set ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hs : MeasurableSet s) (hd_cont : Continuous d)
    (hd_nn : ∀ t ∈ s, 0 ≤ d t) (hf : IntegrableOn f s) :
    IntegrableOn (fun t ↦ Real.exp (-κ * d t / μ) * f t) s := by
  refine (hf.norm.const_mul 1).mono'
    ((Real.measurable_exp.comp
      ((measurable_const.mul hd_cont.measurable).div measurable_const)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) ?_
  refine (ae_restrict_mem hs).mono fun t ht ↦ ?_
  have hexp_le : Real.exp (-κ * d t / μ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hd_nn t ht]) hμ.le)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hexp_le

private lemma integrableProd_of_dist_pos (p : ℕ) {κ a b δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (d : ℝ → ℝ) {f : ℝ → ℝ} (hd_cont : Continuous d) (hd_ge : ∀ t ∈ Ioo a b, δ ≤ d t)
    (hf : IntegrableOn f (Ioo a b)) :
    Integrable (fun q : ℝ × ℝ ↦ Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))) := by
  have hdom : Integrable (fun q : ℝ × ℝ ↦
      (Real.exp (-(κ * δ) / q.1) * q.1 ^ ((p : ℝ) - 2)) * ‖f q.2‖)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))) :=
    (integrableOn_expIntegral_integrand p (mul_pos hκ hδ)).mul_prod hf.norm
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))) := by
    have hm1 : Measurable (fun q : ℝ × ℝ ↦
        Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((p : ℝ) - 2)) :=
      ((Real.measurable_exp.comp
        ((measurable_const.mul (hd_cont.measurable.comp measurable_snd)).div
          measurable_fst)).mul (measurable_fst.pow_const _))
    exact hm1.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  refine hdom.mono' hmeas ?_
  have hae1 : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))),
      q.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hae2 : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))),
      q.2 ∈ Ioo a b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  refine (hae1.and hae2).mono fun q ⟨hμ, ht⟩ ↦ ?_
  have hrpow_nn : 0 ≤ q.1 ^ ((p : ℝ) - 2) := Real.rpow_nonneg hμ.1.le _
  have hexp_le : Real.exp (-κ * d q.2 / q.1) ≤ Real.exp (-(κ * δ) / q.1) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hμ.1.le)
    nlinarith [hd_ge q.2 ht]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg hrpow_nn]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le hrpow_nn) (norm_nonneg _)

private lemma integrableProd_of_two_le (p : ℕ) (hp : 2 ≤ p) {κ a b : ℝ} (hκ : 0 < κ)
    (d : ℝ → ℝ) {f : ℝ → ℝ} (hd_cont : Continuous d) (hd_nn : ∀ t ∈ Ioo a b, 0 ≤ d t)
    (hf : IntegrableOn f (Ioo a b)) :
    Integrable (fun q : ℝ × ℝ ↦ Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))) := by
  have hdom : Integrable (fun q : ℝ × ℝ ↦ (1 : ℝ) * ‖f q.2‖)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))) :=
    (integrableOn_const (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)).mul_prod hf.norm
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))) := by
    have hm1 : Measurable (fun q : ℝ × ℝ ↦
        Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((p : ℝ) - 2)) :=
      ((Real.measurable_exp.comp
        ((measurable_const.mul (hd_cont.measurable.comp measurable_snd)).div
          measurable_fst)).mul (measurable_fst.pow_const _))
    exact hm1.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  refine hdom.mono' hmeas ?_
  have hae1 : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))),
      q.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hae2 : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))),
      q.2 ∈ Ioo a b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  refine (hae1.and hae2).mono fun q ⟨hμ, ht⟩ ↦ ?_
  have hexp_le : Real.exp (-κ * d q.2 / q.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hd_nn q.2 ht]) hμ.1.le)
  have hrpow_nn : 0 ≤ q.1 ^ ((p : ℝ) - 2) := Real.rpow_nonneg hμ.1.le _
  have hrpow_le : q.1 ^ ((p : ℝ) - 2) ≤ 1 := by
    have hsub : (0 : ℝ) ≤ (p : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    exact Real.rpow_le_one hμ.1.le hμ.2.le hsub
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg hrpow_nn]
  have h1 : Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((p : ℝ) - 2) ≤ 1 :=
    (mul_le_mul hexp_le hrpow_le hrpow_nn zero_le_one).trans_eq (mul_one 1)
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

private lemma integral_Ioo_exp_sub_right {κ a b μ : ℝ} (hκ : 0 < κ) (hab : a ≤ b) (hμ : 0 < μ) :
    ∫ t in Ioo a b, Real.exp (-κ * (b - t) / μ) * μ ^ ((1 : ℝ) - 2) =
      κ⁻¹ * (1 - Real.exp (-κ * (b - a) / μ)) := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ κ⁻¹ * Real.exp (-κ * (b - s) / μ))
        (Real.exp (-κ * (b - t) / μ) * μ ^ ((1 : ℝ) - 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ -κ * (b - s) / μ) (κ / μ) t := by
      simpa [sub_eq_add_neg] using (((hasDerivAt_id t).const_sub b).const_mul (-κ)).div_const μ
    have h2 := ((Real.hasDerivAt_exp (-κ * (b - t) / μ)).comp t h1).const_mul κ⁻¹
    refine h2.congr_deriv ?_
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; field_simp
  have hint : IntervalIntegrable
      (fun t ↦ Real.exp (-κ * (b - t) / μ) * μ ^ ((1 : ℝ) - 2)) volume a b := by
    have hcont : Continuous (fun t ↦ Real.exp (-κ * (b - t) / μ) * μ ^ ((1 : ℝ) - 2)) := by
      fun_prop
    exact hcont.intervalIntegrable a b
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, mul_zero, zero_div, Real.exp_zero]; ring

private lemma integral_Ioo_exp_sub_left {κ a b μ : ℝ} (hκ : 0 < κ) (hab : a ≤ b) (hμ : 0 < μ) :
    ∫ t in Ioo a b, Real.exp (-κ * (t - a) / μ) * μ ^ ((1 : ℝ) - 2) =
      κ⁻¹ * (1 - Real.exp (-κ * (b - a) / μ)) := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ -κ⁻¹ * Real.exp (-κ * (s - a) / μ))
        (Real.exp (-κ * (t - a) / μ) * μ ^ ((1 : ℝ) - 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ -κ * (s - a) / μ) (-κ / μ) t := by
      simpa using (((hasDerivAt_id t).sub_const a).const_mul (-κ)).div_const μ
    have h2 := ((Real.hasDerivAt_exp (-κ * (t - a) / μ)).comp t h1).const_mul (-κ⁻¹)
    refine h2.congr_deriv ?_
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; field_simp
  have hint : IntervalIntegrable
      (fun t ↦ Real.exp (-κ * (t - a) / μ) * μ ^ ((1 : ℝ) - 2)) volume a b := by
    have hcont : Continuous (fun t ↦ Real.exp (-κ * (t - a) / μ) * μ ^ ((1 : ℝ) - 2)) := by
      fun_prop
    exact hcont.intervalIntegrable a b
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, mul_zero, zero_div, Real.exp_zero]; ring

private lemma integrableProd_order_one_bdd {κ a b M : ℝ} (hκ : 0 < κ) (hab : a ≤ b) (hM : 0 ≤ M)
    (d : ℝ → ℝ) {f : ℝ → ℝ} (hd_cont : Continuous d)
    (hd_eq : (∀ t, d t = b - t) ∨ (∀ t, d t = t - a))
    (hf : IntegrableOn f (Ioo a b)) (hf_bdd : ∀ t ∈ Ioo a b, ‖f t‖ ≤ M) :
    Integrable (fun q : ℝ × ℝ ↦ Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((1 : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))) := by
  set g : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((1 : ℝ) - 2) * f q.2
  have hmeas : AEStronglyMeasurable g
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))) := by
    have hm1 : Measurable (fun q : ℝ × ℝ ↦
        Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((1 : ℝ) - 2)) :=
      ((Real.measurable_exp.comp
        ((measurable_const.mul (hd_cont.measurable.comp measurable_snd)).div
          measurable_fst)).mul (measurable_fst.pow_const _))
    exact hm1.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  have hd_nn : ∀ t ∈ Ioo a b, 0 ≤ d t := fun t ht ↦ by
    rcases hd_eq with h1 | h2
    · rw [h1]; linarith [ht.2]
    · rw [h2]; linarith [ht.1]
  have h_inner_int : ∀ μ ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun t ↦ g (μ, t)) (Ioo a b) := by
    intro μ hμ
    have hrpow_nn : 0 ≤ μ ^ ((1 : ℝ) - 2) := Real.rpow_nonneg hμ.1.le _
    have hm1 : Measurable (fun t ↦ Real.exp (-κ * d t / μ) * μ ^ ((1 : ℝ) - 2)) :=
      (Real.measurable_exp.comp
        ((measurable_const.mul hd_cont.measurable).div measurable_const)).mul measurable_const
    have hm : AEStronglyMeasurable (fun t ↦ g (μ, t)) (volume.restrict (Ioo a b)) :=
      hm1.aestronglyMeasurable.mul hf.aestronglyMeasurable
    refine (hf.norm.const_mul (μ ^ ((1 : ℝ) - 2))).mono' hm ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have hexp_le : Real.exp (-κ * d t / μ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hd_nn t ht]) hμ.1.le)
    dsimp only [g]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg hrpow_nn]
    have h1 : Real.exp (-κ * d t / μ) * μ ^ ((1 : ℝ) - 2) ≤ μ ^ ((1 : ℝ) - 2) :=
      mul_le_of_le_one_left hrpow_nn hexp_le
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h_ae_int : ∀ᵐ μ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Integrable (fun t ↦ g (μ, t)) (volume.restrict (Ioo a b)) :=
    (ae_restrict_mem measurableSet_Ioo).mono h_inner_int
  have h_outer : Integrable
      (fun μ ↦ ∫ t in Ioo a b, ‖g (μ, t)‖) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (integrableOn_const (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)
      (C := M * κ⁻¹)).mono' hmeas.norm.integral_prod_right' ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun μ (hμ : μ ∈ Ioo 0 1) ↦ ?_
    have hrpow_nn : 0 ≤ μ ^ ((1 : ℝ) - 2) := Real.rpow_nonneg hμ.1.le _
    have h_int_bound : ∫ t in Ioo a b, ‖g (μ, t)‖ ≤
        ∫ t in Ioo a b, M * (Real.exp (-κ * d t / μ) * μ ^ ((1 : ℝ) - 2)) := by
      have hint_rhs : IntegrableOn
          (fun t ↦ M * (Real.exp (-κ * d t / μ) * μ ^ ((1 : ℝ) - 2))) (Ioo a b) := by
        have hcont : Continuous
            (fun t ↦ M * (Real.exp (-κ * d t / μ) * μ ^ ((1 : ℝ) - 2))) := by fun_prop
        exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      refine setIntegral_mono_on (h_inner_int μ hμ).norm hint_rhs measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [g]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.norm_of_nonneg hrpow_nn, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hf_bdd t ht) (mul_nonneg (Real.exp_nonneg _) hrpow_nn)
    have h_eval : ∫ t in Ioo a b, M * (Real.exp (-κ * d t / μ) * μ ^ ((1 : ℝ) - 2)) ≤
        M * κ⁻¹ := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hM
      have hexp_le_one : 1 - Real.exp (-κ * (b - a) / μ) ≤ 1 := by
        linarith [Real.exp_nonneg (-κ * (b - a) / μ)]
      rcases hd_eq with h1 | h2
      · simp_rw [h1, integral_Ioo_exp_sub_right hκ hab hμ.1]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hκ.le) hexp_le_one
      · simp_rw [h2, integral_Ioo_exp_sub_left hκ hab hμ.1]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hκ.le) hexp_le_one
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact h_int_bound.trans h_eval
  exact (integrable_prod_iff hmeas).mpr ⟨h_ae_int, h_outer⟩

private lemma integral_Ioo_mul_exp_integral_swap (p : ℕ) {κ a b : ℝ} {d f : ℝ → ℝ}
    (hprod : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b)))) :
    (∫ μ in Ioo (0 : ℝ) 1, μ ^ ((p : ℝ) - 2) * ∫ t in Ioo a b, Real.exp (-κ * d t / μ) * f t) =
      ∫ t in Ioo a b, expIntegral p (κ * d t) * f t := by
  have hlhs : (∫ μ in Ioo (0 : ℝ) 1,
      ∫ t in Ioo a b, Real.exp (-κ * d t / μ) * μ ^ ((p : ℝ) - 2) * f t) =
      ∫ μ in Ioo (0 : ℝ) 1, μ ^ ((p : ℝ) - 2) * ∫ t in Ioo a b, Real.exp (-κ * d t / μ) * f t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun μ _ ↦ ?_
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
  have hrhs : (∫ t in Ioo a b,
      ∫ μ in Ioo (0 : ℝ) 1, Real.exp (-κ * d t / μ) * μ ^ ((p : ℝ) - 2) * f t) =
      ∫ t in Ioo a b, expIntegral p (κ * d t) * f t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [integral_mul_const, expIntegral_apply]
    exact congrArg (· * f t) (setIntegral_congr_fun measurableSet_Ioo fun μ _ ↦ by congr 2; ring)
  rw [← hlhs, MeasureTheory.integral_integral_swap hprod, hrhs]

private lemma integrableOn_Ioo_mul_exp_integral (p : ℕ) {κ a b : ℝ} {d f : ℝ → ℝ}
    (hprod : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b)))) :
    IntegrableOn
      (fun μ ↦ μ ^ ((p : ℝ) - 2) * ∫ t in Ioo a b, Real.exp (-κ * d t / μ) * f t)
      (Ioo (0 : ℝ) 1) := by
  refine IntegrableOn.congr_fun hprod.integral_prod_left (fun μ _ ↦ ?_) measurableSet_Ioo
  rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring

private lemma integrableOn_stratifiedGreenKernel_mul (p : ℕ) {κ Z r τ : ℝ} {f : ℝ → ℝ}
    (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z) (hf : IntegrableOn f (Ioo 0 Z))
    (hprod_l : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (τ - q.2) / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 τ))))
    (hprod_r : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (q.2 - τ) / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo τ Z)))) :
    IntegrableOn (fun t ↦ stratifiedGreenKernel p κ r τ t * f t) (Ioo 0 Z) := by
  have hprod_Z : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (τ + q.2) / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 Z))) :=
    integrableProd_of_dist_pos p hκ hτ₀ (fun t ↦ τ + t) (by fun_prop)
      (fun t ht ↦ by linarith [ht.1]) hf
  have hZ_part : IntegrableOn (fun t ↦ (r / 2) * (expIntegral p (κ * |τ + t|) * f t)) (Ioo 0 Z) :=
    IntegrableOn.congr_fun (hprod_Z.integral_prod_right.const_mul (r / 2)) (fun t ht ↦ by
      dsimp only
      rw [integral_mul_const, expIntegral_apply, abs_of_pos (add_pos hτ₀ ht.1)]
      have hsub : (∫ μ in Ioo (0 : ℝ) 1, Real.exp (-κ * (τ + t) / μ) * μ ^ ((p : ℝ) - 2)) =
          ∫ μ in Ioo (0 : ℝ) 1, Real.exp (-(κ * (τ + t)) / μ) * μ ^ ((p : ℝ) - 2) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by congr 2; ring
      rw [hsub]) measurableSet_Ioo
  have hl_part :
      IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (expIntegral p (κ * |τ - t|) * f t)) (Ioo 0 τ) :=
    IntegrableOn.congr_fun (hprod_l.integral_prod_right.const_mul (1 / 2 : ℝ)) (fun t ht ↦ by
      dsimp only
      rw [integral_mul_const, expIntegral_apply, abs_of_pos (sub_pos.mpr ht.2)]
      have hsub : (∫ μ in Ioo (0 : ℝ) 1, Real.exp (-κ * (τ - t) / μ) * μ ^ ((p : ℝ) - 2)) =
          ∫ μ in Ioo (0 : ℝ) 1, Real.exp (-(κ * (τ - t)) / μ) * μ ^ ((p : ℝ) - 2) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by congr 2; ring
      rw [hsub]) measurableSet_Ioo
  have hr_part :
      IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (expIntegral p (κ * |τ - t|) * f t)) (Ioo τ Z) :=
    IntegrableOn.congr_fun (hprod_r.integral_prod_right.const_mul (1 / 2 : ℝ)) (fun t ht ↦ by
      dsimp only
      rw [integral_mul_const, expIntegral_apply, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1)]
      have hsub : (∫ μ in Ioo (0 : ℝ) 1, Real.exp (-κ * (t - τ) / μ) * μ ^ ((p : ℝ) - 2)) =
          ∫ μ in Ioo (0 : ℝ) 1, Real.exp (-(κ * (t - τ)) / μ) * μ ^ ((p : ℝ) - 2) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by congr 2; ring
      rw [hsub]) measurableSet_Ioo
  have h1 : IntegrableOn (fun t ↦ stratifiedGreenKernel p κ r τ t * f t) (Ioo 0 τ) :=
    IntegrableOn.congr_fun (hl_part.add (hZ_part.mono_set (Ioo_subset_Ioo_right hτZ.le)))
      (fun t _ ↦ by dsimp only [Pi.add_apply]; simp only [stratifiedGreenKernel_apply]; ring)
      measurableSet_Ioo
  have h2 : IntegrableOn (fun t ↦ stratifiedGreenKernel p κ r τ t * f t) (Ioo τ Z) :=
    IntegrableOn.congr_fun (hr_part.add (hZ_part.mono_set (Ioo_subset_Ioo_left hτ₀.le)))
      (fun t _ ↦ by dsimp only [Pi.add_apply]; simp only [stratifiedGreenKernel_apply]; ring)
      measurableSet_Ioo
  have hdisj : Disjoint (Ioo 0 τ) (Ioo τ Z) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
  rw [← integrableOn_congr_set_ae (ae_eq_Ioo_union hτ₀ hτZ)]
  exact h1.union h2

private lemma moment1D_pos_side_eqOn (k : ℕ) {κ Z r Q_plus Q_minus τ : ℝ}
    {R P : ℝ → ℝ} (hκ : 0 < κ) (hτZ : τ < Z)
    (hR_int : IntegrableOn R (Ioo 0 Z)) (hP_int : IntegrableOn P (Ioo 0 Z)) :
    EqOn
      (fun μ : ℝ ↦
        μ ^ k * charIntensity1D κ Z r Q_plus Q_minus (fun t μ' ↦ R t + P t * μ' ^ 2) τ μ)
      (fun μ : ℝ ↦
        (Q_plus * (Real.exp (-(κ * τ) / μ) * μ ^ (((k + 3 : ℕ) : ℝ) - 2)) +
          (r * Q_minus) * (Real.exp (-(κ * (Z + τ)) / μ) * μ ^ (((k + 3 : ℕ) : ℝ) - 2))) +
        ((r * κ) * (μ ^ (((k + 1 : ℕ) : ℝ) - 2) *
            ∫ t in Ioo 0 Z, Real.exp (-κ * (τ + t) / μ) * R t) +
          (r * κ) * (μ ^ (((k + 3 : ℕ) : ℝ) - 2) *
            ∫ t in Ioo 0 Z, Real.exp (-κ * (τ + t) / μ) * P t)) +
        (κ * (μ ^ (((k + 1 : ℕ) : ℝ) - 2) *
            ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * R t) +
          κ * (μ ^ (((k + 3 : ℕ) : ℝ) - 2) *
            ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * P t)))
      (Ioo (0 : ℝ) 1) := by
  have hR_sub1 : IntegrableOn R (Ioo 0 τ) := hR_int.mono_set (Ioo_subset_Ioo_right hτZ.le)
  have hP_sub1 : IntegrableOn P (Ioo 0 τ) := hP_int.mono_set (Ioo_subset_Ioo_right hτZ.le)
  set S : ℝ → ℝ → ℝ := fun t μ' ↦ R t + P t * μ' ^ 2
  intro μ hμ; dsimp only
  have hpow3 : μ ^ (((k + 3 : ℕ) : ℝ) - 2) = μ ^ k * μ := by
    have hsub : ((k + 3 : ℕ) : ℝ) - 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub, Real.rpow_natCast, pow_succ]
  have hpow1 : μ ^ (((k + 1 : ℕ) : ℝ) - 2) = μ ^ k * μ⁻¹ := by
    have hsub : ((k + 1 : ℕ) : ℝ) - 2 = ((k : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [hsub, Real.rpow_sub hμ.1, Real.rpow_natCast, Real.rpow_one, div_eq_mul_inv]
  have hIntZ : (∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * (κ / μ) * S t (-μ)) =
      (κ / μ) * ((∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * R t) +
        μ ^ 2 * (∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * P t)) := by
    have hpt : (fun t ↦ Real.exp (-κ * t / μ) * (κ / μ) * S t (-μ)) =
        fun t ↦ (κ / μ) * ((Real.exp (-κ * t / μ) * R t) +
          μ ^ 2 * (Real.exp (-κ * t / μ) * P t)) := by ext t; dsimp only [S]; ring
    have hadd : (∫ t in Ioo 0 Z, (Real.exp (-κ * t / μ) * R t) +
          μ ^ 2 * (Real.exp (-κ * t / μ) * P t)) =
        (∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * R t) +
          ∫ t in Ioo 0 Z, μ ^ 2 * (Real.exp (-κ * t / μ) * P t) :=
      integral_add
        (integrableOn_exp_mul hκ hμ.1 measurableSet_Ioo continuous_id
          (fun _ (ht : _ ∈ Ioo 0 Z) ↦ ht.1.le) hR_int)
        ((integrableOn_exp_mul hκ hμ.1 measurableSet_Ioo continuous_id
          (fun _ (ht : _ ∈ Ioo 0 Z) ↦ ht.1.le) hP_int).const_mul _)
    rw [hpt, integral_const_mul, hadd, integral_const_mul]
  have hIntτ : (∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * (κ / μ) * S t μ) =
      (κ / μ) * ((∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * R t) +
        μ ^ 2 * (∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * P t)) := by
    have hpt : (fun t ↦ Real.exp (-κ * (τ - t) / μ) * (κ / μ) * S t μ) =
        fun t ↦ (κ / μ) * ((Real.exp (-κ * (τ - t) / μ) * R t) +
          μ ^ 2 * (Real.exp (-κ * (τ - t) / μ) * P t)) := by ext t; dsimp only [S]; ring
    have hadd : (∫ t in Ioo 0 τ, (Real.exp (-κ * (τ - t) / μ) * R t) +
          μ ^ 2 * (Real.exp (-κ * (τ - t) / μ) * P t)) =
        (∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * R t) +
          ∫ t in Ioo 0 τ, μ ^ 2 * (Real.exp (-κ * (τ - t) / μ) * P t) :=
      integral_add
        (integrableOn_exp_mul hκ hμ.1 measurableSet_Ioo (by fun_prop)
          (fun _ (ht : _ ∈ Ioo 0 τ) ↦ by linarith [ht.2]) hR_sub1)
        ((integrableOn_exp_mul hκ hμ.1 measurableSet_Ioo (by fun_prop)
          (fun _ (ht : _ ∈ Ioo 0 τ) ↦ by linarith [ht.2]) hP_sub1).const_mul _)
    rw [hpt, integral_const_mul, hadd, integral_const_mul]
  have hexpZ : Real.exp (-κ * τ / μ) * ∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * R t =
      ∫ t in Ioo 0 Z, Real.exp (-κ * (τ + t) / μ) * R t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexpZP : Real.exp (-κ * τ / μ) * ∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * P t =
      ∫ t in Ioo 0 Z, Real.exp (-κ * (τ + t) / μ) * P t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexpB : Real.exp (-κ * Z / μ) * Real.exp (-κ * τ / μ) =
      Real.exp (-(κ * (Z + τ)) / μ) := by
    rw [← Real.exp_add]; congr 2; ring
  have hexpA : Real.exp (-κ * τ / μ) = Real.exp (-(κ * τ) / μ) := by congr 2; ring
  have hμinv : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ.1.ne'
  rw [charIntensity1D_pos κ Z r Q_plus Q_minus S τ hμ.1, hIntZ, hIntτ, hpow3, hpow1,
    div_eq_mul_inv κ μ]
  calc μ ^ k * ((μ * Q_plus + r * μ * Q_minus * Real.exp (-κ * Z / μ)) * Real.exp (-κ * τ / μ) +
          r * Real.exp (-κ * τ / μ) * ((κ * μ⁻¹) *
            ((∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * R t) +
              μ ^ 2 * (∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * P t))) +
          (κ * μ⁻¹) * ((∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * R t) +
            μ ^ 2 * (∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * P t)))
    _ = Q_plus * (Real.exp (-κ * τ / μ) * (μ ^ k * μ)) +
          (r * Q_minus) * (Real.exp (-κ * Z / μ) * Real.exp (-κ * τ / μ) * (μ ^ k * μ)) +
        ((r * κ) * (μ ^ k * μ⁻¹ *
            (Real.exp (-κ * τ / μ) * ∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * R t)) +
          (r * κ) * (μ ^ k * (μ * μ⁻¹) * μ *
            (Real.exp (-κ * τ / μ) * ∫ t in Ioo 0 Z, Real.exp (-κ * t / μ) * P t))) +
        (κ * (μ ^ k * μ⁻¹ * ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * R t) +
          κ * (μ ^ k * (μ * μ⁻¹) * μ *
            ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * P t)) := by ring
    _ = (Q_plus * (Real.exp (-(κ * τ) / μ) * (μ ^ k * μ)) +
          (r * Q_minus) * (Real.exp (-(κ * (Z + τ)) / μ) * (μ ^ k * μ))) +
        ((r * κ) * (μ ^ k * μ⁻¹ * ∫ t in Ioo 0 Z, Real.exp (-κ * (τ + t) / μ) * R t) +
          (r * κ) * (μ ^ k * μ * ∫ t in Ioo 0 Z, Real.exp (-κ * (τ + t) / μ) * P t)) +
        (κ * (μ ^ k * μ⁻¹ * ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * R t) +
          κ * (μ ^ k * μ * ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * P t)) := by
        rw [hμinv, hexpZ, hexpZP, hexpB, hexpA]; ring

private lemma moment1D_charIntensity1D_pos_side (k : ℕ) {κ Z r Q_plus Q_minus τ : ℝ}
    {R P : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z)
    (hR_int : IntegrableOn R (Ioo 0 Z)) (hP_int : IntegrableOn P (Ioo 0 Z))
    (hR_prod_left : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (τ - q.2) / q.1) * q.1 ^ (((k + 1 : ℕ) : ℝ) - 2) * R q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 τ)))) :
    IntegrableOn
      (fun μ : ℝ ↦ μ ^ k * charIntensity1D κ Z r Q_plus Q_minus (fun t μ' ↦ R t + P t * μ' ^ 2) τ μ)
      (Ioo 0 1) ∧
    (∫ μ in Ioo (0 : ℝ) 1,
        μ ^ k * charIntensity1D κ Z r Q_plus Q_minus (fun t μ' ↦ R t + P t * μ' ^ 2) τ μ) =
      Q_plus * expIntegral (k + 3) (κ * τ) +
        r * Q_minus * expIntegral (k + 3) (κ * (Z + τ)) +
        r * κ * (∫ t in Ioo 0 Z, expIntegral (k + 1) (κ * (τ + t)) * R t) +
        r * κ * (∫ t in Ioo 0 Z, expIntegral (k + 3) (κ * (τ + t)) * P t) +
        κ * (∫ t in Ioo 0 τ, expIntegral (k + 1) (κ * |τ - t|) * R t) +
        κ * ∫ t in Ioo 0 τ, expIntegral (k + 3) (κ * |τ - t|) * P t := by
  have hZ₀ : 0 < Z := hτ₀.trans hτZ
  have hP_sub1 : IntegrableOn P (Ioo 0 τ) := hP_int.mono_set (Ioo_subset_Ioo_right hτZ.le)
  have hP_prod_Z := integrableProd_of_dist_pos (k + 3) hκ hτ₀ (fun t ↦ τ + t) (by fun_prop)
    (fun t ht ↦ by linarith [ht.1]) hP_int
  have hR_prod_Z := integrableProd_of_dist_pos (k + 1) hκ hτ₀ (fun t ↦ τ + t) (by fun_prop)
    (fun t ht ↦ by linarith [ht.1]) hR_int
  have hP_prod_left := integrableProd_of_two_le (k + 3) (by omega) hκ (fun t ↦ τ - t)
    (by fun_prop) (fun t ht ↦ by linarith [ht.2]) hP_sub1
  have hpos_decomp :=
    @moment1D_pos_side_eqOn k κ Z r Q_plus Q_minus τ R P hκ hτZ hR_int hP_int
  have hi_b1 :=
    (integrableOn_expIntegral_integrand (k + 3) (mul_pos hκ hτ₀)).const_mul Q_plus
  have hi_b2 :=
    (integrableOn_expIntegral_integrand (k + 3) (mul_pos hκ (add_pos hZ₀ hτ₀))).const_mul
      (r * Q_minus)
  have hi_v1 := (integrableOn_Ioo_mul_exp_integral (k + 1) hR_prod_Z).const_mul (r * κ)
  have hi_v2 := (integrableOn_Ioo_mul_exp_integral (k + 3) hP_prod_Z).const_mul (r * κ)
  have hi_v3 := (integrableOn_Ioo_mul_exp_integral (k + 1) hR_prod_left).const_mul κ
  have hi_v4 := (integrableOn_Ioo_mul_exp_integral (k + 3) hP_prod_left).const_mul κ
  have hsum_pos := ((hi_b1.add hi_b2).add (hi_v1.add hi_v2)).add (hi_v3.add hi_v4)
  have hint_pos : IntegrableOn
      (fun μ : ℝ ↦ μ ^ k * charIntensity1D κ Z r Q_plus Q_minus
        (fun t μ' ↦ R t + P t * μ' ^ 2) τ μ) (Ioo 0 1) :=
    IntegrableOn.congr_fun hsum_pos hpos_decomp.symm measurableSet_Ioo
  refine ⟨hint_pos, ?_⟩
  have hint_sum : (∫ μ in Ioo (0 : ℝ) 1,
      (((fun x ↦ Q_plus * (Real.exp (-(κ * τ) / x) * x ^ (((k + 3 : ℕ) : ℝ) - 2))) +
          (fun x ↦ (r * Q_minus) * (Real.exp (-(κ * (Z + τ)) / x) * x ^ (((k + 3 : ℕ) : ℝ) - 2)))) +
        ((fun x ↦ (r * κ) * (x ^ (((k + 1 : ℕ) : ℝ) - 2) *
            ∫ t in Ioo 0 Z, Real.exp (-κ * (τ + t) / x) * R t)) +
          (fun x ↦ (r * κ) * (x ^ (((k + 3 : ℕ) : ℝ) - 2) *
            ∫ t in Ioo 0 Z, Real.exp (-κ * (τ + t) / x) * P t))) +
        ((fun x ↦ κ * (x ^ (((k + 1 : ℕ) : ℝ) - 2) *
            ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / x) * R t)) +
          (fun x ↦ κ * (x ^ (((k + 3 : ℕ) : ℝ) - 2) *
            ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / x) * P t)))) μ) =
      (∫ μ in Ioo (0 : ℝ) 1, Q_plus * (Real.exp (-(κ * τ) / μ) * μ ^ (((k + 3 : ℕ) : ℝ) - 2))) +
        (∫ μ in Ioo (0 : ℝ) 1,
          (r * Q_minus) * (Real.exp (-(κ * (Z + τ)) / μ) * μ ^ (((k + 3 : ℕ) : ℝ) - 2))) +
        ((∫ μ in Ioo (0 : ℝ) 1,
            (r * κ) * (μ ^ (((k + 1 : ℕ) : ℝ) - 2) *
              ∫ t in Ioo 0 Z, Real.exp (-κ * (τ + t) / μ) * R t)) +
          (∫ μ in Ioo (0 : ℝ) 1,
            (r * κ) * (μ ^ (((k + 3 : ℕ) : ℝ) - 2) *
              ∫ t in Ioo 0 Z, Real.exp (-κ * (τ + t) / μ) * P t))) +
        ((∫ μ in Ioo (0 : ℝ) 1,
            κ * (μ ^ (((k + 1 : ℕ) : ℝ) - 2) *
              ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * R t)) +
          (∫ μ in Ioo (0 : ℝ) 1,
            κ * (μ ^ (((k + 3 : ℕ) : ℝ) - 2) *
              ∫ t in Ioo 0 τ, Real.exp (-κ * (τ - t) / μ) * P t))) := by
    refine (integral_add ((hi_b1.add hi_b2).add (hi_v1.add hi_v2)) (hi_v3.add hi_v4)).trans ?_
    dsimp only [Pi.add_apply]
    refine (congrArg₂ (· + ·)
      (integral_add (hi_b1.add hi_b2) (hi_v1.add hi_v2))
      (integral_add hi_v3 hi_v4)).trans ?_
    dsimp only [Pi.add_apply]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (integral_add hi_b1 hi_b2) (integral_add hi_v1 hi_v2)) rfl
  dsimp only [Pi.add_apply] at hint_sum
  rw [setIntegral_congr_fun measurableSet_Ioo hpos_decomp, hint_sum,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← expIntegral_apply (k + 3) (κ * τ),
    ← expIntegral_apply (k + 3) (κ * (Z + τ)),
    integral_Ioo_mul_exp_integral_swap (k + 1) hR_prod_Z,
    integral_Ioo_mul_exp_integral_swap (k + 3) hP_prod_Z,
    integral_Ioo_mul_exp_integral_swap (k + 1) hR_prod_left,
    integral_Ioo_mul_exp_integral_swap (k + 3) hP_prod_left]
  have h_abs_l : ∀ {p : ℕ} {f : ℝ → ℝ}, (∫ t in Ioo 0 τ, expIntegral p (κ * (τ - t)) * f t) =
      ∫ t in Ioo 0 τ, expIntegral p (κ * |τ - t|) * f t := fun {_ _} ↦
    setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ by rw [abs_of_pos (sub_pos.mpr ht.2)]
  rw [h_abs_l, h_abs_l]
  generalize (∫ t in Ioo 0 Z, expIntegral (k + 1) (κ * (τ + t)) * R t) = I1
  generalize (∫ t in Ioo 0 Z, expIntegral (k + 3) (κ * (τ + t)) * P t) = I2
  generalize (∫ t in Ioo 0 τ, expIntegral (k + 1) (κ * |τ - t|) * R t) = I3
  generalize (∫ t in Ioo 0 τ, expIntegral (k + 3) (κ * |τ - t|) * P t) = I4
  ring

private def negSideRHS (k : ℕ) (κ Z Q_minus τ : ℝ) (R P : ℝ → ℝ) (μ : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k * Q_minus) * (Real.exp (-(κ * (Z - τ)) / μ) * μ ^ (((k + 3 : ℕ) : ℝ) - 2)) +
  (((-1 : ℝ) ^ k * κ) * (μ ^ (((k + 1 : ℕ) : ℝ) - 2) *
      ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * R t) +
    ((-1 : ℝ) ^ k * κ) * (μ ^ (((k + 3 : ℕ) : ℝ) - 2) *
      ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * P t))

private lemma moment1D_neg_side_eqOn (k : ℕ) {κ Z r Q_plus Q_minus τ : ℝ}
    {R P : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ)
    (hR_int : IntegrableOn R (Ioo 0 Z)) (hP_int : IntegrableOn P (Ioo 0 Z)) :
    EqOn
      (fun μ : ℝ ↦
        (-μ) ^ k * charIntensity1D κ Z r Q_plus Q_minus (fun t μ' ↦ R t + P t * μ' ^ 2) τ (-μ))
      (negSideRHS k κ Z Q_minus τ R P)
      (Ioo (0 : ℝ) 1) := by
  have hR_sub2 : IntegrableOn R (Ioo τ Z) := hR_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  have hP_sub2 : IntegrableOn P (Ioo τ Z) := hP_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  set S : ℝ → ℝ → ℝ := fun t μ' ↦ R t + P t * μ' ^ 2
  intro μ hμ; dsimp only [negSideRHS]
  have hpow3 : μ ^ (((k + 3 : ℕ) : ℝ) - 2) = μ ^ k * μ := by
    have hsub : ((k + 3 : ℕ) : ℝ) - 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub, Real.rpow_natCast, pow_succ]
  have hpow1 : μ ^ (((k + 1 : ℕ) : ℝ) - 2) = μ ^ k * μ⁻¹ := by
    have hsub : ((k + 1 : ℕ) : ℝ) - 2 = ((k : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [hsub, Real.rpow_sub hμ.1, Real.rpow_natCast, Real.rpow_one, div_eq_mul_inv]
  have hIntτZ : (∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * (κ / μ) * S t (-μ)) =
      (κ / μ) * ((∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * R t) +
        μ ^ 2 * (∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * P t)) := by
    have hpt : (fun t ↦ Real.exp (-κ * (t - τ) / μ) * (κ / μ) * S t (-μ)) =
        fun t ↦ (κ / μ) * ((Real.exp (-κ * (t - τ) / μ) * R t) +
          μ ^ 2 * (Real.exp (-κ * (t - τ) / μ) * P t)) := by ext t; dsimp only [S]; ring
    have hadd : (∫ t in Ioo τ Z, (Real.exp (-κ * (t - τ) / μ) * R t) +
          μ ^ 2 * (Real.exp (-κ * (t - τ) / μ) * P t)) =
        (∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * R t) +
          ∫ t in Ioo τ Z, μ ^ 2 * (Real.exp (-κ * (t - τ) / μ) * P t) :=
      integral_add
        (integrableOn_exp_mul hκ hμ.1 measurableSet_Ioo (by fun_prop)
          (fun _ (ht : _ ∈ Ioo τ Z) ↦ by linarith [ht.1]) hR_sub2)
        ((integrableOn_exp_mul hκ hμ.1 measurableSet_Ioo (by fun_prop)
          (fun _ (ht : _ ∈ Ioo τ Z) ↦ by linarith [ht.1]) hP_sub2).const_mul _)
    rw [hpt, integral_const_mul, hadd, integral_const_mul]
  have hexpC : Real.exp (-κ * (Z - τ) / μ) = Real.exp (-(κ * (Z - τ)) / μ) := by congr 2; ring
  have hμinv : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ.1.ne'
  rw [charIntensity1D_neg κ Z r Q_plus Q_minus S τ (neg_lt_zero.mpr hμ.1),
    neg_neg, neg_pow, hexpC, hIntτZ, hpow3, hpow1, div_eq_mul_inv κ μ]
  calc (-1 : ℝ) ^ k * μ ^ k *
        (μ * Q_minus * Real.exp (-(κ * (Z - τ)) / μ) +
          (κ * μ⁻¹) * ((∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * R t) +
            μ ^ 2 * (∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * P t)))
    _ = ((-1 : ℝ) ^ k * Q_minus) * (Real.exp (-(κ * (Z - τ)) / μ) * (μ ^ k * μ)) +
        (((-1 : ℝ) ^ k * κ) * (μ ^ k * μ⁻¹ * ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * R t) +
          ((-1 : ℝ) ^ k * κ) * (μ ^ k * (μ * μ⁻¹) * μ *
            ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * P t)) := by ring
    _ = ((-1 : ℝ) ^ k * Q_minus) * (Real.exp (-(κ * (Z - τ)) / μ) * (μ ^ k * μ)) +
        (((-1 : ℝ) ^ k * κ) * (μ ^ k * μ⁻¹ * ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * R t) +
          ((-1 : ℝ) ^ k * κ) * (μ ^ k * μ *
            ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * P t)) := by rw [hμinv]; ring

private lemma integrableOn_three_const_mul {a b c : ℝ} {f g h : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) (hh : IntegrableOn h s) :
    IntegrableOn (fun x ↦ a * f x + (b * g x + c * h x)) s :=
  Integrable.congr ((hf.const_mul a).add ((hg.const_mul b).add (hh.const_mul c)))
    (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.add_apply])

private lemma integral_three_const_mul {a b c : ℝ} {f g h : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) (hh : IntegrableOn h s) :
    (∫ x in s, a * f x + (b * g x + c * h x)) =
      a * (∫ x in s, f x) + (b * (∫ x in s, g x) + c * (∫ x in s, h x)) := by
  have h1 : (∫ x in s, ((a • f) + ((b • g) + (c • h))) x) =
      (∫ x in s, (a • f) x) + ((∫ x in s, (b • g) x) + (∫ x in s, (c • h) x)) :=
    (integral_add (hf.const_mul a) ((hg.const_mul b).add (hh.const_mul c))).trans
      (congrArg₂ (· + ·) rfl (integral_add (hg.const_mul b) (hh.const_mul c)))
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul] using h1

private lemma integrableOn_negSideRHS (k : ℕ) {κ Z Q_minus τ : ℝ}
    {R P : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z)
    (hP_int : IntegrableOn P (Ioo 0 Z))
    (hR_prod_right : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (q.2 - τ) / q.1) * q.1 ^ (((k + 1 : ℕ) : ℝ) - 2) * R q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo τ Z)))) :
    IntegrableOn (negSideRHS k κ Z Q_minus τ R P) (Ioo 0 1) := by
  have hP_sub2 : IntegrableOn P (Ioo τ Z) := hP_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  have hP_prod_right : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (q.2 - τ) / q.1) * q.1 ^ (((k + 3 : ℕ) : ℝ) - 2) * P q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo τ Z))) :=
    integrableProd_of_two_le (k + 3) (by omega) hκ (fun t ↦ t - τ)
      (continuous_id.sub continuous_const) (fun t ht ↦ by linarith [ht.1]) hP_sub2
  exact integrableOn_three_const_mul
    (integrableOn_expIntegral_integrand (k + 3) (mul_pos hκ (sub_pos.mpr hτZ)))
    (integrableOn_Ioo_mul_exp_integral (k + 1) hR_prod_right)
    (integrableOn_Ioo_mul_exp_integral (k + 3) hP_prod_right)

private lemma moment1D_charIntensity1D_neg_side (k : ℕ) {κ Z r Q_plus Q_minus τ : ℝ}
    {R P : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z)
    (hR_int : IntegrableOn R (Ioo 0 Z)) (hP_int : IntegrableOn P (Ioo 0 Z))
    (hR_prod_right : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (q.2 - τ) / q.1) * q.1 ^ (((k + 1 : ℕ) : ℝ) - 2) * R q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo τ Z)))) :
    IntegrableOn
      (fun μ : ℝ ↦
        (-μ) ^ k * charIntensity1D κ Z r Q_plus Q_minus (fun t μ' ↦ R t + P t * μ' ^ 2) τ (-μ))
      (Ioo 0 1) ∧
    (∫ μ in Ioo (0 : ℝ) 1,
        (-μ) ^ k * charIntensity1D κ Z r Q_plus Q_minus (fun t μ' ↦ R t + P t * μ' ^ 2) τ (-μ)) =
      (-1 : ℝ) ^ k * Q_minus * expIntegral (k + 3) (κ * (Z - τ)) +
        (-1 : ℝ) ^ k * κ * (∫ t in Ioo τ Z, expIntegral (k + 1) (κ * |τ - t|) * R t) +
        (-1 : ℝ) ^ k * κ * ∫ t in Ioo τ Z, expIntegral (k + 3) (κ * |τ - t|) * P t := by
  have hneg_decomp :=
    @moment1D_neg_side_eqOn k κ Z r Q_plus Q_minus τ R P hκ hτ₀ hR_int hP_int
  have hrhs_int :=
    @integrableOn_negSideRHS k κ Z Q_minus τ R P hκ hτ₀ hτZ hP_int hR_prod_right
  refine ⟨IntegrableOn.congr_fun hrhs_int hneg_decomp.symm measurableSet_Ioo, ?_⟩
  have hP_sub2 : IntegrableOn P (Ioo τ Z) := hP_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  have hP_prod_right : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (q.2 - τ) / q.1) * q.1 ^ (((k + 3 : ℕ) : ℝ) - 2) * P q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo τ Z))) :=
    integrableProd_of_two_le (k + 3) (by omega) hκ (fun t ↦ t - τ)
      (continuous_id.sub continuous_const) (fun t ht ↦ by linarith [ht.1]) hP_sub2
  have h_abs_r : ∀ {p : ℕ} {f : ℝ → ℝ}, (∫ t in Ioo τ Z, expIntegral p (κ * (t - τ)) * f t) =
      ∫ t in Ioo τ Z, expIntegral p (κ * |τ - t|) * f t := fun {_ _} ↦
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      congrArg (fun u ↦ expIntegral _ (κ * u) * _)
        ((abs_of_pos (sub_pos.mpr ht.1)).symm.trans (abs_sub_comm t τ))
  have hb3_eq : (∫ μ in Ioo (0 : ℝ) 1,
      Real.exp (-(κ * (Z - τ)) / μ) * μ ^ (((k + 3 : ℕ) : ℝ) - 2)) =
      expIntegral (k + 3) (κ * (Z - τ)) :=
    (expIntegral_apply (k + 3) (κ * (Z - τ))).symm
  have hv5_eq : (∫ μ in Ioo (0 : ℝ) 1,
      μ ^ (((k + 1 : ℕ) : ℝ) - 2) * ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * R t) =
      ∫ t in Ioo τ Z, expIntegral (k + 1) (κ * |τ - t|) * R t :=
    (@integral_Ioo_mul_exp_integral_swap (k + 1) κ τ Z (fun t ↦ t - τ) R hR_prod_right).trans
      h_abs_r
  have hv6_eq : (∫ μ in Ioo (0 : ℝ) 1,
      μ ^ (((k + 3 : ℕ) : ℝ) - 2) * ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * P t) =
      ∫ t in Ioo τ Z, expIntegral (k + 3) (κ * |τ - t|) * P t :=
    (@integral_Ioo_mul_exp_integral_swap (k + 3) κ τ Z (fun t ↦ t - τ) P hP_prod_right).trans
      h_abs_r
  calc (∫ μ in Ioo (0 : ℝ) 1,
        (-μ) ^ k * charIntensity1D κ Z r Q_plus Q_minus
          (fun t μ' ↦ R t + P t * μ' ^ 2) τ (-μ))
    _ = ∫ μ in Ioo (0 : ℝ) 1, negSideRHS k κ Z Q_minus τ R P μ :=
        setIntegral_congr_fun measurableSet_Ioo hneg_decomp
    _ = ((-1 : ℝ) ^ k * Q_minus) *
          (∫ μ in Ioo (0 : ℝ) 1,
            Real.exp (-(κ * (Z - τ)) / μ) * μ ^ (((k + 3 : ℕ) : ℝ) - 2)) +
        (((-1 : ℝ) ^ k * κ) *
          (∫ μ in Ioo (0 : ℝ) 1,
            μ ^ (((k + 1 : ℕ) : ℝ) - 2) * ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * R t) +
          ((-1 : ℝ) ^ k * κ) *
          (∫ μ in Ioo (0 : ℝ) 1,
            μ ^ (((k + 3 : ℕ) : ℝ) - 2) * ∫ t in Ioo τ Z, Real.exp (-κ * (t - τ) / μ) * P t)) :=
        integral_three_const_mul
          (integrableOn_expIntegral_integrand (k + 3) (mul_pos hκ (sub_pos.mpr hτZ)))
          (integrableOn_Ioo_mul_exp_integral (k + 1) hR_prod_right)
          (integrableOn_Ioo_mul_exp_integral (k + 3) hP_prod_right)
    _ = ((-1 : ℝ) ^ k * Q_minus) * expIntegral (k + 3) (κ * (Z - τ)) +
        (((-1 : ℝ) ^ k * κ) * (∫ t in Ioo τ Z, expIntegral (k + 1) (κ * |τ - t|) * R t) +
          ((-1 : ℝ) ^ k * κ) * ∫ t in Ioo τ Z, expIntegral (k + 3) (κ * |τ - t|) * P t) :=
        congrArg₂ (· + ·) (congrArg _ hb3_eq)
          (congrArg₂ (· + ·) (congrArg _ hv5_eq) (congrArg _ hv6_eq))
    _ = (-1 : ℝ) ^ k * Q_minus * expIntegral (k + 3) (κ * (Z - τ)) +
        (-1 : ℝ) ^ k * κ * (∫ t in Ioo τ Z, expIntegral (k + 1) (κ * |τ - t|) * R t) +
        (-1 : ℝ) ^ k * κ * ∫ t in Ioo τ Z, expIntegral (k + 3) (κ * |τ - t|) * P t := by
        generalize (∫ t in Ioo τ Z, expIntegral (k + 1) (κ * |τ - t|) * R t) = I1
        generalize (∫ t in Ioo τ Z, expIntegral (k + 3) (κ * |τ - t|) * P t) = I2
        ring

private lemma integrableOn_expIntegral_mul_of_prod (p : ℕ) {κ a b : ℝ} (d f : ℝ → ℝ)
    (hpr : Integrable (fun q : ℝ × ℝ ↦ Real.exp (-κ * d q.2 / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b)))) :
    IntegrableOn (fun t ↦ expIntegral p (κ * d t) * f t) (Ioo a b) :=
  IntegrableOn.congr_fun hpr.integral_prod_right (fun t _ ↦ by
    dsimp only
    rw [integral_mul_const, expIntegral_apply]
    have hsub : (∫ μ in Ioo (0 : ℝ) 1, Real.exp (-κ * d t / μ) * μ ^ ((p : ℝ) - 2)) =
        ∫ μ in Ioo (0 : ℝ) 1, Real.exp (-(κ * d t) / μ) * μ ^ ((p : ℝ) - 2) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by congr 2; ring
    rw [hsub]) measurableSet_Ioo

private lemma lincomb_expIntegral_kernel_pair (p : ℕ) {κ r τ a b c : ℝ} {f : ℝ → ℝ}
    (hpr_diff : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * |τ - q.2| / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))))
    (hpr_sum : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * |τ + q.2| / q.1) * q.1 ^ ((p : ℝ) - 2) * f q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b)))) :
    c * (∫ t in Ioo a b, expIntegral p (κ * |τ - t|) * f t) +
      (r / 2) * (∫ t in Ioo a b, expIntegral p (κ * |τ + t|) * f t) =
    ∫ t in Ioo a b,
      (c * expIntegral p (κ * |τ - t|) + (r / 2) * expIntegral p (κ * |τ + t|)) * f t := by
  have hi1 := integrableOn_expIntegral_mul_of_prod p (fun t ↦ |τ - t|) f hpr_diff
  have hi2 := integrableOn_expIntegral_mul_of_prod p (fun t ↦ |τ + t|) f hpr_sum
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

private lemma moment1D_charIntensity1D_general (k : ℕ) {κ Z r Q_plus Q_minus τ : ℝ}
    {R P : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z)
    (hR_int : IntegrableOn R (Ioo 0 Z)) (hP_int : IntegrableOn P (Ioo 0 Z))
    (hR_prod_left : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (τ - q.2) / q.1) * q.1 ^ (((k + 1 : ℕ) : ℝ) - 2) * R q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 τ))))
    (hR_prod_right : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (q.2 - τ) / q.1) * q.1 ^ (((k + 1 : ℕ) : ℝ) - 2) * R q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo τ Z)))) :
    (1 / 2 : ℝ) *
        ∫ μ in (-1 : ℝ)..1,
          μ ^ k * charIntensity1D κ Z r Q_plus Q_minus (fun t μ' ↦ R t + P t * μ' ^ 2) τ μ =
      stratifiedBoundaryTerm (k + 3) κ Z r Q_plus Q_minus τ +
        (if Odd k then r * expIntegral (k + 3) (κ * (Z + τ)) * Q_minus else 0) +
        κ * (∫ t in Ioo 0 τ,
          ((1 / 2 : ℝ) * expIntegral (k + 1) (κ * |τ - t|) +
            (r / 2) * expIntegral (k + 1) (κ * |τ + t|)) * R t) +
        κ * (∫ t in Ioo 0 τ,
          ((1 / 2 : ℝ) * expIntegral (k + 3) (κ * |τ - t|) +
            (r / 2) * expIntegral (k + 3) (κ * |τ + t|)) * P t) +
        κ * (∫ t in Ioo τ Z,
          (((-1 : ℝ) ^ k / 2) * expIntegral (k + 1) (κ * |τ - t|) +
            (r / 2) * expIntegral (k + 1) (κ * |τ + t|)) * R t) +
        κ * ∫ t in Ioo τ Z,
          (((-1 : ℝ) ^ k / 2) * expIntegral (k + 3) (κ * |τ - t|) +
            (r / 2) * expIntegral (k + 3) (κ * |τ + t|)) * P t := by
  obtain ⟨hint_pos, hval_pos⟩ :=
    moment1D_charIntensity1D_pos_side k hκ hτ₀ hτZ hR_int hP_int hR_prod_left
  obtain ⟨hint_neg, hval_neg⟩ :=
    moment1D_charIntensity1D_neg_side k hκ hτ₀ hτZ hR_int hP_int hR_prod_right
  have hint_full : IntervalIntegrable
      (fun μ : ℝ ↦ μ ^ k * charIntensity1D κ Z r Q_plus Q_minus (fun t μ' ↦ R t + P t * μ' ^ 2) τ μ)
      volume (-1) 1 :=
    intervalIntegrable_neg_one_one_of_Ioo hint_pos
      (IntegrableOn.congr_fun hint_neg (fun _ _ ↦ rfl) measurableSet_Ioo)
  have hR_sub1 := hR_int.mono_set (Ioo_subset_Ioo_right hτZ.le)
  have hR_sub2 := hR_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  have hP_sub1 := hP_int.mono_set (Ioo_subset_Ioo_right hτZ.le)
  have hP_sub2 := hP_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  have hae_l : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 τ))),
      q.2 ∈ Ioo 0 τ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have hae_r : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo τ Z))),
      q.2 ∈ Ioo τ Z :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have hR_abs_l : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * |τ - q.2| / q.1) * q.1 ^ (((k + 1 : ℕ) : ℝ) - 2) * R q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 τ))) :=
    hR_prod_left.congr (hae_l.mono fun _ hq ↦ by dsimp only; rw [abs_of_pos (sub_pos.mpr hq.2)])
  have hR_abs_r : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * |τ - q.2| / q.1) * q.1 ^ (((k + 1 : ℕ) : ℝ) - 2) * R q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo τ Z))) :=
    hR_prod_right.congr
      (hae_r.mono fun _ hq ↦ by dsimp only; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hq.1)])
  have h_abs_s1 : ∀ {p : ℕ} {f : ℝ → ℝ}, (∫ t in Ioo 0 τ, expIntegral p (κ * (τ + t)) * f t) =
      ∫ t in Ioo 0 τ, expIntegral p (κ * |τ + t|) * f t := fun {_ _} ↦
    setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ by rw [abs_of_pos (add_pos hτ₀ ht.1)]
  have h_abs_s2 : ∀ {p : ℕ} {f : ℝ → ℝ}, (∫ t in Ioo τ Z, expIntegral p (κ * (τ + t)) * f t) =
      ∫ t in Ioo τ Z, expIntegral p (κ * |τ + t|) * f t := fun {_ _} ↦
    setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ by
      rw [abs_of_pos (add_pos hτ₀ (hτ₀.trans ht.1))]
  have h1 := lincomb_expIntegral_kernel_pair (k + 1) (c := 1 / 2) (r := r) hR_abs_l
    (integrableProd_of_dist_pos (k + 1) hκ hτ₀ (fun t ↦ |τ + t|) (by fun_prop)
      (fun t ht ↦ by rw [abs_of_pos (add_pos hτ₀ ht.1)]; linarith [ht.1]) hR_sub1)
  have h2 := lincomb_expIntegral_kernel_pair (k + 3) (c := 1 / 2) (r := r)
    (integrableProd_of_two_le (k + 3) (by omega) hκ (fun t ↦ |τ - t|) (by fun_prop)
      (fun _ _ ↦ abs_nonneg _) hP_sub1)
    (integrableProd_of_dist_pos (k + 3) hκ hτ₀ (fun t ↦ |τ + t|) (by fun_prop)
      (fun t ht ↦ by rw [abs_of_pos (add_pos hτ₀ ht.1)]; linarith [ht.1]) hP_sub1)
  have h3 := lincomb_expIntegral_kernel_pair (k + 1) (c := (-1 : ℝ) ^ k / 2) (r := r) hR_abs_r
    (integrableProd_of_dist_pos (k + 1) hκ hτ₀ (fun t ↦ |τ + t|) (by fun_prop)
      (fun t ht ↦ by rw [abs_of_pos (add_pos hτ₀ (hτ₀.trans ht.1))]; linarith [ht.1]) hR_sub2)
  have h4 := lincomb_expIntegral_kernel_pair (k + 3) (c := (-1 : ℝ) ^ k / 2) (r := r)
    (integrableProd_of_two_le (k + 3) (by omega) hκ (fun t ↦ |τ - t|) (by fun_prop)
      (fun _ _ ↦ abs_nonneg _) hP_sub2)
    (integrableProd_of_dist_pos (k + 3) hκ hτ₀ (fun t ↦ |τ + t|) (by fun_prop)
      (fun t ht ↦ by rw [abs_of_pos (add_pos hτ₀ (hτ₀.trans ht.1))]; linarith [ht.1]) hP_sub2)
  have hS_split : stratifiedBoundaryTerm (k + 3) κ Z r Q_plus Q_minus τ +
      (if Odd k then r * expIntegral (k + 3) (κ * (Z + τ)) * Q_minus else 0) =
      (1 / 2 : ℝ) * expIntegral (k + 3) (κ * τ) * Q_plus +
        (1 / 2 : ℝ) * (r * Q_minus * expIntegral (k + 3) (κ * (Z + τ))) +
        (1 / 2 : ℝ) * ((-1 : ℝ) ^ k * Q_minus * expIntegral (k + 3) (κ * (Z - τ))) := by
    rw [stratifiedBoundaryTerm_apply, show k + 3 - 1 = k + 2 by omega, pow_add, pow_two]
    rcases Nat.even_or_odd k with he | ho
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr he), he.neg_one_pow]; ring
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ho h, ho.neg_one_pow]; ring
  rw [integral_Icc_neg_one_one_eq_Ioo hint_full, hval_pos, hval_neg,
    setIntegral_Ioo_split hτ₀ hτZ (integrableOn_expIntegral_mul_of_prod (k + 1) (fun t ↦ τ + t) R
      (integrableProd_of_dist_pos (k + 1) hκ hτ₀ (fun t ↦ τ + t) (by fun_prop)
        (fun t ht ↦ by linarith [ht.1]) hR_int)),
    setIntegral_Ioo_split hτ₀ hτZ (integrableOn_expIntegral_mul_of_prod (k + 3) (fun t ↦ τ + t) P
      (integrableProd_of_dist_pos (k + 3) hκ hτ₀ (fun t ↦ τ + t) (by fun_prop)
        (fun t ht ↦ by linarith [ht.1]) hP_int)),
    h_abs_s1, h_abs_s1, h_abs_s2, h_abs_s2, ← h1, ← h2, ← h3, ← h4, hS_split]
  ring

/-- Exact mean-intensity equation ($J$, zeroth angular moment) for the characteristic radiance
with source $S(t, \mu) = R(t) + P(t) \mu^2$ (`\label{algo:two}`, `\eqref{algo:two}`):
$J(\tau) = S_3(\tau) + \kappa \int_0^Z F_1(\tau, t) R(t)\,\mathrm{d}t +
\kappa \int_0^Z F_3(\tau, t) P(t)\,\mathrm{d}t$. -/
theorem meanIntensity1D_charIntensity1D_eq {κ Z r Q_plus Q_minus τ : ℝ}
    {R P : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z)
    (hR_int : IntegrableOn R (Ioo 0 Z)) (hP_int : IntegrableOn P (Ioo 0 Z))
    {M : ℝ} (hM : 0 ≤ M) (hR_bdd : ∀ t ∈ Ioo 0 Z, ‖R t‖ ≤ M) :
    meanIntensity1D (charIntensity1D κ Z r Q_plus Q_minus (fun t μ ↦ R t + P t * μ ^ 2) τ) =
      stratifiedBoundaryTerm 3 κ Z r Q_plus Q_minus τ +
        κ * (∫ t in Ioo 0 Z, stratifiedGreenKernel 1 κ r τ t * R t) +
        κ * ∫ t in Ioo 0 Z, stratifiedGreenKernel 3 κ r τ t * P t := by
  have hR_sub1 : IntegrableOn R (Ioo 0 τ) := hR_int.mono_set (Ioo_subset_Ioo_right hτZ.le)
  have hR_sub2 : IntegrableOn R (Ioo τ Z) := hR_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  have hP_sub1 : IntegrableOn P (Ioo 0 τ) := hP_int.mono_set (Ioo_subset_Ioo_right hτZ.le)
  have hP_sub2 : IntegrableOn P (Ioo τ Z) := hP_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  have hRl : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (τ - q.2) / q.1) * q.1 ^ (((0 + 1 : ℕ) : ℝ) - 2) * R q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 τ))) := by
    simpa using integrableProd_order_one_bdd hκ hτ₀.le hM (fun t ↦ τ - t) (by fun_prop)
      (Or.inl fun _ ↦ rfl) hR_sub1 fun t ht ↦ hR_bdd t ⟨ht.1, ht.2.trans hτZ⟩
  have hRr : Integrable
      (fun q : ℝ × ℝ ↦ Real.exp (-κ * (q.2 - τ) / q.1) * q.1 ^ (((0 + 1 : ℕ) : ℝ) - 2) * R q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo τ Z))) := by
    simpa using integrableProd_order_one_bdd hκ hτZ.le hM (fun t ↦ t - τ) (by fun_prop)
      (Or.inr fun _ ↦ rfl) hR_sub2 fun t ht ↦ hR_bdd t ⟨hτ₀.trans ht.1, ht.2⟩
  have hPl := integrableProd_of_two_le 3 (by norm_num) hκ (fun t ↦ τ - t) (by fun_prop)
    (fun t ht ↦ by linarith [ht.2]) hP_sub1
  have hPr := integrableProd_of_two_le 3 (by norm_num) hκ (fun t ↦ t - τ) (by fun_prop)
    (fun t ht ↦ by linarith [ht.1]) hP_sub2
  have hgen := moment1D_charIntensity1D_general 0 (r := r) (Q_plus := Q_plus) (Q_minus := Q_minus)
    hκ hτ₀ hτZ hR_int hP_int hRl hRr
  simp only [pow_zero, one_mul, zero_add, Nat.not_odd_zero, ↓reduceIte, add_zero] at hgen
  have hsp1 := setIntegral_Ioo_split hτ₀ hτZ
    (integrableOn_stratifiedGreenKernel_mul 1 (r := r) hκ hτ₀ hτZ hR_int hRl hRr)
  have hsp3 := setIntegral_Ioo_split hτ₀ hτZ
    (integrableOn_stratifiedGreenKernel_mul 3 (r := r) hκ hτ₀ hτZ hP_int hPl hPr)
  simp only [stratifiedGreenKernel_apply] at hsp1 hsp3 ⊢
  rw [meanIntensity1D_apply, hgen, hsp1, hsp3]; ring

/-- Exact radiative-flux equation ($K$, first angular moment) for the characteristic radiance
with source $S(t, \mu) = R(t) + P(t) \mu^2$ (`\label{algo:two}`, `\eqref{algo:two}`). -/
theorem flux1D_charIntensity1D_eq {κ Z r Q_plus Q_minus τ : ℝ}
    {R P : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z)
    (hR_int : IntegrableOn R (Ioo 0 Z)) (hP_int : IntegrableOn P (Ioo 0 Z)) :
    flux1D (charIntensity1D κ Z r Q_plus Q_minus (fun t μ ↦ R t + P t * μ ^ 2) τ) =
      stratifiedBoundaryTerm 4 κ Z r Q_plus Q_minus τ +
        r * expIntegral 4 (κ * (Z + τ)) * Q_minus +
        κ * (∫ t in Ioo 0 τ, stratifiedGreenKernel 2 κ r τ t * R t) +
        κ * (∫ t in Ioo 0 τ, stratifiedGreenKernel 4 κ r τ t * P t) -
        κ * (∫ t in Ioo τ Z,
          ((1 / 2 : ℝ) * expIntegral 2 (κ * |τ - t|) -
            (r / 2) * expIntegral 2 (κ * |τ + t|)) * R t) -
        κ * ∫ t in Ioo τ Z,
          ((1 / 2 : ℝ) * expIntegral 4 (κ * |τ - t|) -
            (r / 2) * expIntegral 4 (κ * |τ + t|)) * P t := by
  have hR_sub1 : IntegrableOn R (Ioo 0 τ) := hR_int.mono_set (Ioo_subset_Ioo_right hτZ.le)
  have hR_sub2 : IntegrableOn R (Ioo τ Z) := hR_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  have hRl := integrableProd_of_two_le 2 (by norm_num) hκ (fun t ↦ τ - t) (by fun_prop)
    (fun t ht ↦ by linarith [ht.2]) hR_sub1
  have hRr := integrableProd_of_two_le 2 (by norm_num) hκ (fun t ↦ t - τ) (by fun_prop)
    (fun t ht ↦ by linarith [ht.1]) hR_sub2
  have hgen := moment1D_charIntensity1D_general 1 (r := r) (Q_plus := Q_plus) (Q_minus := Q_minus)
    hκ hτ₀ hτZ hR_int hP_int hRl hRr
  have hodd1 : Odd 1 := by decide
  simp only [pow_one, hodd1.neg_one_pow, Nat.reduceAdd, hodd1, ↓reduceIte] at hgen
  have hnegR : (∫ t in Ioo τ Z,
      ((-1 / 2 : ℝ) * expIntegral 2 (κ * |τ - t|) +
        (r / 2) * expIntegral 2 (κ * |τ + t|)) * R t) =
      -(∫ t in Ioo τ Z,
        ((1 / 2 : ℝ) * expIntegral 2 (κ * |τ - t|) -
          (r / 2) * expIntegral 2 (κ * |τ + t|)) * R t) := by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hnegP : (∫ t in Ioo τ Z,
      ((-1 / 2 : ℝ) * expIntegral 4 (κ * |τ - t|) +
        (r / 2) * expIntegral 4 (κ * |τ + t|)) * P t) =
      -(∫ t in Ioo τ Z,
        ((1 / 2 : ℝ) * expIntegral 4 (κ * |τ - t|) -
          (r / 2) * expIntegral 4 (κ * |τ + t|)) * P t) := by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  rw [flux1D_apply, hgen, hnegR, hnegP]; simp only [stratifiedGreenKernel_apply]; ring

/-- Exact second-moment equation ($L$, second angular moment) for the characteristic radiance
with source $S(t, \mu) = R(t) + P(t) \mu^2$ (`\label{algo:two}`, `\eqref{algo:two}`):
$L(\tau) = S_5(\tau) + \kappa \int_0^Z F_3(\tau, t) R(t)\,\mathrm{d}t +
\kappa \int_0^Z F_5(\tau, t) P(t)\,\mathrm{d}t$. -/
theorem secondMoment1D_charIntensity1D_eq {κ Z r Q_plus Q_minus τ : ℝ}
    {R P : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z)
    (hR_int : IntegrableOn R (Ioo 0 Z)) (hP_int : IntegrableOn P (Ioo 0 Z)) :
    secondMoment1D (charIntensity1D κ Z r Q_plus Q_minus (fun t μ ↦ R t + P t * μ ^ 2) τ) =
      stratifiedBoundaryTerm 5 κ Z r Q_plus Q_minus τ +
        κ * (∫ t in Ioo 0 Z, stratifiedGreenKernel 3 κ r τ t * R t) +
        κ * ∫ t in Ioo 0 Z, stratifiedGreenKernel 5 κ r τ t * P t := by
  have hR_sub1 : IntegrableOn R (Ioo 0 τ) := hR_int.mono_set (Ioo_subset_Ioo_right hτZ.le)
  have hR_sub2 : IntegrableOn R (Ioo τ Z) := hR_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  have hP_sub1 : IntegrableOn P (Ioo 0 τ) := hP_int.mono_set (Ioo_subset_Ioo_right hτZ.le)
  have hP_sub2 : IntegrableOn P (Ioo τ Z) := hP_int.mono_set (Ioo_subset_Ioo_left hτ₀.le)
  have hRl := integrableProd_of_two_le 3 (by norm_num) hκ (fun t ↦ τ - t) (by fun_prop)
    (fun t ht ↦ by linarith [ht.2]) hR_sub1
  have hRr := integrableProd_of_two_le 3 (by norm_num) hκ (fun t ↦ t - τ) (by fun_prop)
    (fun t ht ↦ by linarith [ht.1]) hR_sub2
  have hPl := integrableProd_of_two_le 5 (by norm_num) hκ (fun t ↦ τ - t) (by fun_prop)
    (fun t ht ↦ by linarith [ht.2]) hP_sub1
  have hPr := integrableProd_of_two_le 5 (by norm_num) hκ (fun t ↦ t - τ) (by fun_prop)
    (fun t ht ↦ by linarith [ht.1]) hP_sub2
  have hgen := moment1D_charIntensity1D_general 2 (r := r) (Q_plus := Q_plus) (Q_minus := Q_minus)
    hκ hτ₀ hτZ hR_int hP_int hRl hRr
  simp only [Nat.not_odd_iff_even.mpr (by decide : Even 2), ↓reduceIte,
    Even.neg_one_pow (by decide : Even 2), Nat.reduceAdd] at hgen
  have hsp3 := setIntegral_Ioo_split hτ₀ hτZ
    (integrableOn_stratifiedGreenKernel_mul 3 (r := r) hκ hτ₀ hτZ hR_int hRl hRr)
  have hsp5 := setIntegral_Ioo_split hτ₀ hτZ
    (integrableOn_stratifiedGreenKernel_mul 5 (r := r) hκ hτ₀ hτZ hP_int hPl hPr)
  simp only [stratifiedGreenKernel_apply] at hsp3 hsp5 ⊢
  rw [secondMoment1D_apply, hgen, hsp3, hsp5]; ring

/-- Scaled mean-intensity equation (`\eqref{RTSlab2R}`, `\eqref{algo:two}`):
when $(\mu \partial_\tau + \kappa) I = R_{\mathrm{src}}(\tau) + P_{\mathrm{src}}(\tau) \mu^2$,
$J(\tau) = S_3(\tau) + \int_0^Z F_1(\tau, t) R_{\mathrm{src}}(t)\,\mathrm{d}t +
\int_0^Z F_3(\tau, t) P_{\mathrm{src}}(t)\,\mathrm{d}t$. -/
theorem meanIntensity1D_charIntensity1D_RP_eq {κ Z r Q_plus Q_minus τ : ℝ}
    {R_src P_src : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z)
    (hR_int : IntegrableOn R_src (Ioo 0 Z)) (hP_int : IntegrableOn P_src (Ioo 0 Z))
    {M : ℝ} (hM : 0 ≤ M) (hR_bdd : ∀ t ∈ Ioo 0 Z, ‖R_src t‖ ≤ M) :
    meanIntensity1D
        (charIntensity1D κ Z r Q_plus Q_minus (fun t μ ↦ R_src t / κ + (P_src t / κ) * μ ^ 2) τ) =
      stratifiedBoundaryTerm 3 κ Z r Q_plus Q_minus τ +
        (∫ t in Ioo 0 Z, stratifiedGreenKernel 1 κ r τ t * R_src t) +
        ∫ t in Ioo 0 Z, stratifiedGreenKernel 3 κ r τ t * P_src t := by
  have h := meanIntensity1D_charIntensity1D_eq (r := r) (Q_plus := Q_plus) (Q_minus := Q_minus)
    hκ hτ₀ hτZ (hR_int.div_const κ) (hP_int.div_const κ)
    (div_nonneg hM hκ.le) fun t ht ↦ by
      rw [norm_div, Real.norm_of_nonneg hκ.le]
      exact div_le_div_of_nonneg_right (hR_bdd t ht) hκ.le
  have h1 : κ * ∫ t in Ioo 0 Z, stratifiedGreenKernel 1 κ r τ t * (R_src t / κ) =
      ∫ t in Ioo 0 Z, stratifiedGreenKernel 1 κ r τ t * R_src t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by field_simp [hκ.ne']
  have h2 : κ * ∫ t in Ioo 0 Z, stratifiedGreenKernel 3 κ r τ t * (P_src t / κ) =
      ∫ t in Ioo 0 Z, stratifiedGreenKernel 3 κ r τ t * P_src t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by field_simp [hκ.ne']
  rw [h, h1, h2]

/-- Scaled radiative-flux equation (`\eqref{RTSlab2R}`, `\eqref{algo:two}`). -/
theorem flux1D_charIntensity1D_RP_eq {κ Z r Q_plus Q_minus τ : ℝ}
    {R_src P_src : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z)
    (hR_int : IntegrableOn R_src (Ioo 0 Z)) (hP_int : IntegrableOn P_src (Ioo 0 Z)) :
    flux1D
        (charIntensity1D κ Z r Q_plus Q_minus (fun t μ ↦ R_src t / κ + (P_src t / κ) * μ ^ 2) τ) =
      stratifiedBoundaryTerm 4 κ Z r Q_plus Q_minus τ +
        r * expIntegral 4 (κ * (Z + τ)) * Q_minus +
        (∫ t in Ioo 0 τ, stratifiedGreenKernel 2 κ r τ t * R_src t) +
        (∫ t in Ioo 0 τ, stratifiedGreenKernel 4 κ r τ t * P_src t) -
        (∫ t in Ioo τ Z,
          ((1 / 2 : ℝ) * expIntegral 2 (κ * |τ - t|) -
            (r / 2) * expIntegral 2 (κ * |τ + t|)) * R_src t) -
        ∫ t in Ioo τ Z,
          ((1 / 2 : ℝ) * expIntegral 4 (κ * |τ - t|) -
            (r / 2) * expIntegral 4 (κ * |τ + t|)) * P_src t := by
  have h := flux1D_charIntensity1D_eq (r := r) (Q_plus := Q_plus) (Q_minus := Q_minus)
    hκ hτ₀ hτZ (hR_int.div_const κ) (hP_int.div_const κ)
  have h1 : κ * ∫ t in Ioo 0 τ, stratifiedGreenKernel 2 κ r τ t * (R_src t / κ) =
      ∫ t in Ioo 0 τ, stratifiedGreenKernel 2 κ r τ t * R_src t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by field_simp [hκ.ne']
  have h2 : κ * ∫ t in Ioo 0 τ, stratifiedGreenKernel 4 κ r τ t * (P_src t / κ) =
      ∫ t in Ioo 0 τ, stratifiedGreenKernel 4 κ r τ t * P_src t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by field_simp [hκ.ne']
  have h3 : κ * ∫ t in Ioo τ Z,
      ((1 / 2 : ℝ) * expIntegral 2 (κ * |τ - t|) -
        (r / 2) * expIntegral 2 (κ * |τ + t|)) * (R_src t / κ) =
      ∫ t in Ioo τ Z,
        ((1 / 2 : ℝ) * expIntegral 2 (κ * |τ - t|) -
          (r / 2) * expIntegral 2 (κ * |τ + t|)) * R_src t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by field_simp [hκ.ne']
  have h4 : κ * ∫ t in Ioo τ Z,
      ((1 / 2 : ℝ) * expIntegral 4 (κ * |τ - t|) -
        (r / 2) * expIntegral 4 (κ * |τ + t|)) * (P_src t / κ) =
      ∫ t in Ioo τ Z,
        ((1 / 2 : ℝ) * expIntegral 4 (κ * |τ - t|) -
          (r / 2) * expIntegral 4 (κ * |τ + t|)) * P_src t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by field_simp [hκ.ne']
  rw [h, h1, h2, h3, h4]

/-- Scaled second-moment equation (`\eqref{RTSlab2R}`, `\eqref{algo:two}`):
$L(\tau) = S_5(\tau) + \int_0^Z F_3(\tau, t) R_{\mathrm{src}}(t)\,\mathrm{d}t +
\int_0^Z F_5(\tau, t) P_{\mathrm{src}}(t)\,\mathrm{d}t$. -/
theorem secondMoment1D_charIntensity1D_RP_eq {κ Z r Q_plus Q_minus τ : ℝ}
    {R_src P_src : ℝ → ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ) (hτZ : τ < Z)
    (hR_int : IntegrableOn R_src (Ioo 0 Z)) (hP_int : IntegrableOn P_src (Ioo 0 Z)) :
    secondMoment1D
        (charIntensity1D κ Z r Q_plus Q_minus (fun t μ ↦ R_src t / κ + (P_src t / κ) * μ ^ 2) τ) =
      stratifiedBoundaryTerm 5 κ Z r Q_plus Q_minus τ +
        (∫ t in Ioo 0 Z, stratifiedGreenKernel 3 κ r τ t * R_src t) +
        ∫ t in Ioo 0 Z, stratifiedGreenKernel 5 κ r τ t * P_src t := by
  have h := secondMoment1D_charIntensity1D_eq (r := r) (Q_plus := Q_plus) (Q_minus := Q_minus)
    hκ hτ₀ hτZ (hR_int.div_const κ) (hP_int.div_const κ)
  have h1 : κ * ∫ t in Ioo 0 Z, stratifiedGreenKernel 3 κ r τ t * (R_src t / κ) =
      ∫ t in Ioo 0 Z, stratifiedGreenKernel 3 κ r τ t * R_src t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by field_simp [hκ.ne']
  have h2 : κ * ∫ t in Ioo 0 Z, stratifiedGreenKernel 5 κ r τ t * (P_src t / κ) =
      ∫ t in Ioo 0 Z, stratifiedGreenKernel 5 κ r τ t * P_src t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by field_simp [hκ.ne']
  rw [h, h1, h2]

end Papers.arxiv_2306_05833
