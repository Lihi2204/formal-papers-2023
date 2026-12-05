module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03165.LiquidFixedPoint
public import Papers.arxiv_2311_03165.SolidFixedPoint

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples to Statement Discrepancies in Sections 1–3 (Liquid Phase & Interface)

Explicit non-degenerate counterexamples on genuine real-analytic and function-space carriers
(`ℝ → ℝ` and `C(Set.Icc α₀ ξ, ℝ)`) satisfying all standing thermal and physical assumptions for
the compiled-source statement discrepancies in Sections 1–3 (vapor/liquid zones, interface flux,
and liquid-phase modulus) of Julieta Bollati, Adriana C. Briozzo, Stanislav N. Kharin, and
Targyn A. Nauryz, *Mathematical model of thermal phenomena of closure electrical contact with Joule
heat source and nonlinear thermal coefficients* (`arXiv:2311.03165`,
`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`, lines 160–675).
Solid-phase counterexamples appear in `Papers.arxiv_2311_03165.SolidErrata`.

## Main declarations

* **Printed source formulas**: `StefanJoule.auxIPrinted`, `StefanJoule.auxIPrinted_def`,
  `StefanJoule.fluxQPrinted`, `StefanJoule.fluxQPrinted_def`, `StefanJoule.tildePhi1Printed`,
  `StefanJoule.tildePhi1Printed_def`.
* **Section 1–2 counterexamples**: `StefanJoule.eq8_time_vs_space_deriv_counterexample`,
  `StefanJoule.eq33_eq40_power_parameter_counterexample`, `StefanJoule.eqQ_auxI_counterexample`,
  `StefanJoule.eqQ_eq39_ode_coupling_counterexample`.
* **Section 3 liquid-phase counterexample**: `StefanJoule.tildePhi1_eq62_counterexample`.

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
* `\eqref{8}` (line 206): `StefanJoule.eq8_time_vs_space_deriv_counterexample`.
* `\eqref{33}` and `\eqref{40}` (lines 328, 375):
  `StefanJoule.eq33_eq40_power_parameter_counterexample`.
* `\eqref{Q}` and `\eqref{39}` (lines 335, 358): `StefanJoule.auxIPrinted`,
  `StefanJoule.fluxQPrinted`, `StefanJoule.eqQ_auxI_counterexample`,
  `StefanJoule.eqQ_eq39_ode_coupling_counterexample`.
* `\eqref{tildePhi}` and `\eqref{62}` in `\label{lem3}`(1) (lines 603–614):
  `StefanJoule.tildePhi1Printed`, `StefanJoule.tildePhi1_eq62_counterexample`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### Printed formulas from the source -/

/-- Printed auxiliary integral $\int_{\alpha_0}^{\xi} K_1^*(u_1(s)) / (s^2 L_1^*(u_1(s)))\,ds$
with `L₁` in place of the integrating factor `integE1` in the denominator. -/
def auxIPrinted (L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) (u₁ : ℝ → ℝ) : ℝ :=
  ∫ s in α₀..ξ, K₁ (u₁ s) / (s ^ 2 * L₁ (u₁ s))

/-- Defining formula for `StefanJoule.auxIPrinted`. -/
theorem auxIPrinted_def (L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) (u₁ : ℝ → ℝ) :
    auxIPrinted L₁ K₁ α₀ ξ u₁ = ∫ s in α₀..ξ, K₁ (u₁ s) / (s ^ 2 * L₁ (u₁ s)) := rfl

/-- Printed liquid-zone flux factor built from `StefanJoule.auxIPrinted`. -/
def fluxQPrinted (a k Pstar : ℝ) (L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) (u₁ : ℝ → ℝ) : ℝ :=
  α₀ ^ 2 * Pstar + k ^ 2 * auxIPrinted L₁ K₁ α₀ ξ u₁ / (16 * a ^ 2 * Real.pi ^ 2)

/-- Defining formula for `StefanJoule.fluxQPrinted`. -/
theorem fluxQPrinted_def (a k Pstar : ℝ) (L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) (u₁ : ℝ → ℝ) :
    fluxQPrinted a k Pstar L₁ K₁ α₀ ξ u₁ =
      α₀ ^ 2 * Pstar + k ^ 2 * auxIPrinted L₁ K₁ α₀ ξ u₁ / (16 * a ^ 2 * Real.pi ^ 2) := rfl

/-- Printed liquid-phase modulus $\widetilde{\Phi}_1(\eta, \alpha_0)$ with `N_m / L_M` in the first
exponential and `(K_M / L_m^2 + (Ktilde₁ / L_m) * Ltilde₁)` in the second summand. -/
def tildePhi1Printed (a k N_m N_M L_m L_M K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η : ℝ) : ℝ :=
  (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m) * a ^ 2 *
      (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
      Real.exp (a ^ 2 * (N_m / L_M) * (η ^ 2 - α₀ ^ 2)) *
      (Real.log |α₀ / η| + η / α₀ + α₀ / η - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2) +
    (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m ^ 2 + (Ktilde₁ / L_m) * Ltilde₁) *
      Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) *
      (1 / (2 * α₀ ^ 2) + 1 / (2 * η ^ 2) - 1 / (α₀ * η)) +
    (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m) * a ^ 2 *
      (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
      Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) ^ 2 *
      (Real.log |η / α₀| - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2 + 2 * α₀ / η)

/-- Defining formula for `StefanJoule.tildePhi1Printed`. -/
theorem tildePhi1Printed_def (a k N_m N_M L_m L_M K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η : ℝ) :
    tildePhi1Printed a k N_m N_M L_m L_M K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η =
      (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m) * a ^ 2 *
          (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          Real.exp (a ^ 2 * (N_m / L_M) * (η ^ 2 - α₀ ^ 2)) *
          (Real.log |α₀ / η| + η / α₀ + α₀ / η - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2) +
        (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m ^ 2 + (Ktilde₁ / L_m) * Ltilde₁) *
          Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) *
          (1 / (2 * α₀ ^ 2) + 1 / (2 * η ^ 2) - 1 / (α₀ * η)) +
        (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m) * a ^ 2 *
          (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) ^ 2 *
          (Real.log |η / α₀| - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2 + 2 * α₀ / η) := rfl

/-! ### Private calculus and analytic helpers -/

private lemma hasDerivAt_integral_Ioi_of_contOn {x₀ η : ℝ} {f : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hη : 0 < η) (hf : ContinuousOn f (Set.Ioi 0)) :
    HasDerivAt (fun τ ↦ ∫ v in x₀..τ, f v) (f η) η :=
  intervalIntegral.integral_hasDerivAt_right ((hf.mono fun _ hv ↦ by
    rcases Set.mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hx₀.trans_le h1
    · exact hη.trans_le h1).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi η hη) (hf.continuousAt (Ioi_mem_nhds hη))

private lemma hasDerivAt_integE1_of_cont {a α₀ η : ℝ} {N₁ L₁ u : ℝ → ℝ}
    (hu : Continuous u) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hL₁pos : ∀ y, 0 < L₁ y) :
    HasDerivAt (integE1 a N₁ L₁ α₀ u)
      (-2 * a ^ 2 * η * (N₁ (u η) / L₁ (u η)) * integE1 a N₁ L₁ α₀ u η) η := by
  have hf : Continuous (fun v ↦ v * (N₁ (u v) / L₁ (u v))) :=
    continuous_id.mul ((hcN₁.comp hu).div (hcL₁.comp hu) fun v ↦ (hL₁pos (u v)).ne')
  have hI : HasDerivAt (fun τ ↦ ∫ v in α₀..τ, v * (N₁ (u v) / L₁ (u v)))
      (η * (N₁ (u η) / L₁ (u η))) η :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable α₀ η)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hexp := (hI.const_mul (-2 * a ^ 2)).exp
  have hfn : (fun τ ↦ Real.exp (-2 * a ^ 2 * ∫ v in α₀..τ, v * (N₁ (u v) / L₁ (u v)))) =
      integE1 a N₁ L₁ α₀ u := by ext τ; rw [integE1_def]
  rw [hfn] at hexp; refine hexp.congr_deriv ?_; rw [integE1_def]; ring

private lemma hasDerivAt_chi1_of_cont {a α₀ η : ℝ} {N₁ L₁ u : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hη : 0 < η) (hu : Continuous u) (hcN₁ : Continuous N₁)
    (hcL₁ : Continuous L₁) (hL₁pos : ∀ y, 0 < L₁ y) :
    HasDerivAt (chi1 a N₁ L₁ α₀ u) (integE1 a N₁ L₁ α₀ u η / (η ^ 2 * L₁ (u η))) η := by
  have hcE := continuous_integE1_of_continuous a α₀ hu hcN₁ hcL₁ hL₁pos
  have hf : ContinuousOn (fun v ↦ integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) (Set.Ioi 0) :=
    hcE.continuousOn.div ((continuousOn_pow 2).mul (hcL₁.comp hu).continuousOn)
      fun v hv ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hv)) (hL₁pos (u v)).ne'
  have hI := hasDerivAt_integral_Ioi_of_contOn hα₀ hη hf
  have hfn : (fun τ ↦ ∫ v in α₀..τ, integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) =
      chi1 a N₁ L₁ α₀ u := by ext τ; rw [chi1_def]
  rwa [hfn] at hI

private lemma hasDerivAt_auxI_of_cont {a α₀ η : ℝ} {N₁ L₁ K₁ u : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hη : 0 < η) (hu : Continuous u) (hcN₁ : Continuous N₁)
    (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁) (hL₁pos : ∀ y, 0 < L₁ y) :
    HasDerivAt (fun τ ↦ auxI a N₁ L₁ K₁ α₀ τ u)
      (K₁ (u η) / (η ^ 2 * integE1 a N₁ L₁ α₀ u η)) η := by
  have hcE := continuous_integE1_of_continuous a α₀ hu hcN₁ hcL₁ hL₁pos
  have hf : ContinuousOn (fun s ↦ K₁ (u s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u s)) (Set.Ioi 0) :=
    (hcK₁.comp hu).continuousOn.div ((continuousOn_pow 2).mul hcE.continuousOn)
      fun s hs ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hs)) (integE1_pos _ _ _ _ _ _).ne'
  have hI := hasDerivAt_integral_Ioi_of_contOn hα₀ hη hf
  have hfn : (fun τ ↦ ∫ s in α₀..τ, K₁ (u s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u s)) =
      fun τ ↦ auxI a N₁ L₁ K₁ α₀ τ u := by ext τ; rw [auxI_def]
  rwa [hfn] at hI

private lemma hasDerivAt_phi1_of_cont {a k α₀ η : ℝ} {N₁ L₁ K₁ u : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hη : 0 < η) (hu : Continuous u) (hcN₁ : Continuous N₁)
    (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁) (hL₁pos : ∀ y, 0 < L₁ y) :
    HasDerivAt (phi1 a k N₁ L₁ K₁ α₀ u)
      (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
        (integE1 a N₁ L₁ α₀ u η / (η ^ 2 * L₁ (u η)) * auxI a N₁ L₁ K₁ α₀ η u)) η := by
  have hcE := continuous_integE1_of_continuous a α₀ hu hcN₁ hcL₁ hL₁pos
  have hcChi : ContinuousOn (fun v ↦ integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) (Set.Ioi 0) :=
    hcE.continuousOn.div ((continuousOn_pow 2).mul (hcL₁.comp hu).continuousOn)
      fun v hv ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hv)) (hL₁pos (u v)).ne'
  have hcAux : ContinuousOn (fun v ↦ auxI a N₁ L₁ K₁ α₀ v u) (Set.Ioi 0) := fun _ hv ↦
    (hasDerivAt_auxI_of_cont hα₀ hv hu hcN₁ hcL₁ hcK₁ hL₁pos).continuousAt.continuousWithinAt
  have hI := (hasDerivAt_integral_Ioi_of_contOn hα₀ hη (hcChi.mul hcAux)).const_mul
    (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2))
  have hfn : (fun τ ↦ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
      ∫ v in α₀..τ, ((fun v ↦ integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) *
        fun v ↦ auxI a N₁ L₁ K₁ α₀ v u) v) = phi1 a k N₁ L₁ K₁ α₀ u := by
    ext τ; rw [phi1_def]; simp only [Pi.mul_apply, auxI_def]
  rw [hfn] at hI; simpa only [Pi.mul_apply] using hI

private lemma max_min_affine_lip {lo hi slope offset : ℝ} (hlo : lo ≤ hi) (hs : 0 ≤ slope) :
    (∀ x, lo ≤ max lo (min hi (1 + slope * (x + offset))) ∧
      max lo (min hi (1 + slope * (x + offset))) ≤ hi) ∧
    (∀ x y, |max lo (min hi (1 + slope * (x + offset))) -
        max lo (min hi (1 + slope * (y + offset)))| ≤ slope * |x - y|) := by
  have hmax : ∀ c a b : ℝ, |max c a - max c b| ≤ |a - b| := fun c a b ↦ by
    rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_le]
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
    · rw [max_eq_left ha, max_eq_right hb, abs_le]
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ c a b : ℝ, |min c a - min c b| ≤ |a - b| := fun c a b ↦ by
    rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_le]
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
    · rw [min_eq_right ha, min_eq_left hb, abs_le]
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
    · rw [min_eq_right ha, min_eq_right hb]
  refine ⟨fun _ ↦ ⟨le_max_left _ _, max_le hlo (min_le_left _ _)⟩, fun x y ↦ ?_⟩
  refine (hmax _ _ _).trans ((hmin _ _ _).trans_eq ?_)
  rw [show (1 + slope * (x + offset)) - (1 + slope * (y + offset)) = slope * (x - y) by ring,
    abs_mul, abs_of_nonneg hs]

private lemma exp_neg_lt_inv_pow {x : ℝ} {n : ℕ} {b : ℝ} (hn : 0 < n) (hx : x ≤ (n : ℝ))
    (hb : (3 : ℝ) ^ n ≤ b) : 1 / b ≤ Real.exp (-x) := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h3 : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  have h4 : Real.exp x < b :=
    ((Real.exp_le_exp.mpr hx).trans_eq h3).trans_lt
      ((pow_lt_pow_left₀ h1 (Real.exp_pos _).le hn.ne').trans_le hb)
  rw [Real.exp_neg]; exact (inv_anti₀ (Real.exp_pos _) h4.le).trans_eq' (one_div b).symm

/-! ### Section 1–2 counterexamples -/

/-- Counterexample demonstrating that with positive physical parameters and a liquid-phase
similarity solution `u₁` satisfying the ODE and boundary flux balance at `α₀`, the spatial
flux condition at `r = α(t)` holds for all `t > 0`, whereas the time-derivative flux term
`lam₁ (θ₁ (α t) t) * deriv (fun s ↦ θ₁ (α t) s) t` is strictly positive while the right-hand
side is strictly negative. -/
theorem eq8_time_vs_space_deriv_counterexample :
    let a : ℝ := 1
    let θm : ℝ := 1
    let θb : ℝ := 2
    let θion : ℝ := 3
    let lamB : ℝ := 1
    let Lb : ℝ := 1
    let γb : ℝ := 1
    let P : ℝ := 3 * √Real.pi
    let k : ℝ := 1
    let c₁ : ℝ → ℝ := fun _ ↦ 1
    let γ₁ : ℝ → ℝ := fun _ ↦ 1
    let lam₁ : ℝ → ℝ := fun _ ↦ 1
    let ρ₁ : ℝ → ℝ := fun _ ↦ 1
    let α₀ := alpha0 a θb θion lamB Lb γb P
    let Pstar := pStar a θm θb θion lamB Lb γb P
    let ξ : ℝ := 2
    let N₁ := dimlessN c₁ γ₁ θm
    let L₁ := dimlessL lam₁ θm
    let K₁ := dimlessK ρ₁ θm
    let u₁ : ℝ → ℝ := fun η ↦
      α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ (fun _ ↦ 0) ξ - chi1 a N₁ L₁ α₀ (fun _ ↦ 0) η) +
        (phi1 a k N₁ L₁ K₁ α₀ (fun _ ↦ 0) ξ - phi1 a k N₁ L₁ K₁ α₀ (fun _ ↦ 0) η)
    let θ₁ : ℝ → ℝ → ℝ := fun r t ↦ θm * u₁ (r / (2 * a * √t)) + θm
    let α : ℝ → ℝ := boilingBoundary a α₀
    criticalPower a θb θion lamB Lb γb ≤ P ∧ 0 < α₀ ∧ α₀ < ξ ∧
    HasDerivAt u₁ (-Pstar / L₁ (u₁ α₀)) α₀ ∧ L₁ (u₁ α₀) * deriv u₁ α₀ = -Pstar ∧ u₁ ξ = 0 ∧
    (∀ η ∈ Set.Ioo α₀ ξ,
      DifferentiableAt ℝ (fun τ ↦ L₁ (u₁ τ) * τ ^ 2 * deriv u₁ τ) η ∧
      deriv (fun τ ↦ L₁ (u₁ τ) * τ ^ 2 * deriv u₁ τ) η +
        2 * a ^ 2 * η ^ 3 * N₁ (u₁ η) * deriv u₁ η +
        k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * η ^ 2) * K₁ (u₁ η) = 0) ∧
    ∀ t > 0,
      lam₁ (θ₁ (α t) t) * derivWithin (fun x ↦ θ₁ x t)
          (Set.Icc (α t) (boilingBoundary a ξ t)) (α t) =
        -(P * Real.exp (-((α t) ^ 2 / (4 * a ^ 2 * t))) / (2 * a * √(Real.pi * t))) ∧
      0 < lam₁ (θ₁ (α t) t) * deriv (fun s ↦ θ₁ (α t) s) t ∧
      -(P * Real.exp (-((α t) ^ 2 / (4 * a ^ 2 * t))) / (2 * a * √(Real.pi * t))) < 0 ∧
      lam₁ (θ₁ (α t) t) * deriv (fun s ↦ θ₁ (α t) s) t ≠
        -(P * Real.exp (-((α t) ^ 2 / (4 * a ^ 2 * t))) / (2 * a * √(Real.pi * t))) := by
  intro a θm θb θion lamB Lb γb P k c₁ γ₁ lam₁ ρ₁ α₀ Pstar ξ N₁ L₁ K₁ u₁ θ₁ α
  have hpi0 : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcrit : criticalPower a θb θion lamB Lb γb ≤ P := by
    rw [criticalPower_def]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [show (1 * 1 * 1 * (3 - 2) : ℝ) = 1 by norm_num, Real.sqrt_one, mul_one, mul_pow,
      mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt Real.pi_nonneg]
    linarith [Real.pi_pos]
  have hα₀_eq : α₀ = 1 := by
    dsimp only [α₀]; rw [alpha0_def]
    have hdisc : (3 * √Real.pi) ^ 2 - 8 * 1 ^ 2 * Real.pi * 1 * 1 * 1 * (3 - 2) = Real.pi := by
      rw [mul_pow, Real.sq_sqrt Real.pi_nonneg]; ring
    change 2 * √Real.pi * 1 * (3 - 2) / (3 * √Real.pi -
      √((3 * √Real.pi) ^ 2 - 8 * 1 ^ 2 * Real.pi * 1 * 1 * 1 * (3 - 2))) = 1
    rw [hdisc, show (3 : ℝ) - 2 = 1 by norm_num,
      show 3 * √Real.pi - √Real.pi = 2 * √Real.pi by ring, mul_one, mul_one,
      div_self (mul_ne_zero two_ne_zero hpi0)]
  have hα₀_pos : 0 < α₀ := by rw [hα₀_eq]; norm_num
  have hαξ : α₀ < ξ := by rw [hα₀_eq]; norm_num
  have hPstar_pos : 0 < Pstar := pStar_pos (by positivity) one_pos
  have hN1 : N₁ = fun _ ↦ 1 := by ext _; simp [N₁, dimlessN_def, c₁, γ₁]
  have hL1 : L₁ = fun _ ↦ 1 := by ext _; simp [L₁, dimlessL_def, lam₁]
  have hK1 : K₁ = fun _ ↦ 1 := by dsimp only [K₁, θm]; ext _; simp [dimlessK_def, ρ₁]
  have hcN1 : Continuous N₁ := by rw [hN1]; exact continuous_const
  have hcL1 : Continuous L₁ := by rw [hL1]; exact continuous_const
  have hcK1 : Continuous K₁ := by rw [hK1]; exact continuous_const
  have hL1pos : ∀ y, 0 < L₁ y := fun y ↦ by rw [hL1]; norm_num
  have hdu_all : ∀ η > 0, HasDerivAt u₁ (-(Pstar * α₀ ^ 2 * (integE1 a N₁ L₁ α₀ (fun _ ↦ 0) η /
      (η ^ 2 * L₁ 0)) + k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
      (integE1 a N₁ L₁ α₀ (fun _ ↦ 0) η / (η ^ 2 * L₁ 0) *
        auxI a N₁ L₁ K₁ α₀ η (fun _ ↦ 0)))) η := fun η hη ↦ by
    have hchi := hasDerivAt_chi1_of_cont (a := a) (u := fun _ ↦ 0) hα₀_pos hη
      (continuous_const (y := (0 : ℝ))) hcN1 hcL1 hL1pos
    have hphi := hasDerivAt_phi1_of_cont (a := a) (k := k) (u := fun _ ↦ 0) hα₀_pos hη
      (continuous_const (y := (0 : ℝ))) hcN1 hcL1 hcK1 hL1pos
    dsimp only [u₁]
    exact (((hchi.const_sub _).const_mul (α₀ ^ 2 * Pstar)).add
      (hphi.const_sub _)).congr_deriv (by ring)
  have hdu_α₀ : HasDerivAt u₁ (-Pstar / L₁ (u₁ α₀)) α₀ := by
    have h := hdu_all α₀ hα₀_pos
    simp only [integE1_self, auxI_self, mul_zero, add_zero] at h
    refine h.congr_deriv ?_; rw [hL1]; field_simp [hα₀_pos.ne']
  refine ⟨hcrit, hα₀_pos, hαξ, hdu_α₀, by rw [hdu_α₀.deriv, hL1]; ring, by simp [u₁], ?_, ?_⟩
  · intro η hη
    have hη_pos : 0 < η := hα₀_pos.trans hη.1
    let g : ℝ → ℝ := fun τ ↦ -(α₀ ^ 2 * Pstar +
        k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * auxI a N₁ L₁ K₁ α₀ τ (fun _ ↦ 0)) *
      integE1 a N₁ L₁ α₀ (fun _ ↦ 0) τ
    have hflux_eq : (fun τ ↦ L₁ (u₁ τ) * τ ^ 2 * deriv u₁ τ) =ᶠ[𝓝 η] g := by
      filter_upwards [Ioi_mem_nhds hη_pos] with τ hτ
      rw [(hdu_all τ hτ).deriv]; dsimp only [g]; rw [hL1]; field_simp [hτ.ne']
    have hneg : HasDerivAt (fun τ ↦ -(α₀ ^ 2 * Pstar +
        k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * auxI a N₁ L₁ K₁ α₀ τ (fun _ ↦ 0)))
        (-(k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
          (K₁ 0 / (η ^ 2 * integE1 a N₁ L₁ α₀ (fun _ ↦ 0) η)))) η :=
      (((hasDerivAt_auxI_of_cont (a := a) (u := fun _ ↦ 0) hα₀_pos hη_pos
        (continuous_const (y := (0 : ℝ))) hcN1 hcL1 hcK1 hL1pos).const_mul
        (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2))).const_add (α₀ ^ 2 * Pstar)).neg
    have hdg : HasDerivAt g _ η := hneg.mul (hasDerivAt_integE1_of_cont (a := a) (u := fun _ ↦ 0)
      (continuous_const (y := (0 : ℝ))) hcN1 hcL1 hL1pos (η := η) (α₀ := α₀))
    have hd_lhs := hdg.congr_of_eventuallyEq hflux_eq
    refine ⟨hd_lhs.differentiableAt, ?_⟩
    rw [hd_lhs.deriv, (hdu_all η hη_pos).deriv, hN1, hL1, hK1]
    have hE0 := (integE1_pos a (fun _ ↦ 1) (fun _ ↦ 1) α₀ (fun _ ↦ 0) η).ne'
    field_simp [hE0, hη_pos.ne', Real.pi_ne_zero]; ring
  · intro t ht
    have hsqt : 0 < √t := Real.sqrt_pos.mpr ht
    have hc0 : 0 < 2 * a * √t := by positivity
    have hαβ : α t < boilingBoundary a ξ t := by
      dsimp only [α]; rw [boilingBoundary_def, boilingBoundary_def]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hαξ (by positivity)) hsqt
    have hdiv_α : α t / (2 * a * √t) = α₀ := by
      dsimp only [α, a]; rw [boilingBoundary_def]; field_simp [hc0.ne']
    have hdu' : HasDerivAt u₁ (-Pstar / L₁ (u₁ α₀)) (α t / (2 * a * √t)) := hdiv_α.symm ▸ hdu_α₀
    have hd_r : HasDerivWithinAt (fun x ↦ θ₁ x t) (θm * (-Pstar / L₁ (u₁ α₀)) * (1 / (2 * a * √t)))
        (Set.Icc (α t) (boilingBoundary a ξ t)) (α t) := by
      have hinner : HasDerivAt (fun x : ℝ ↦ x / (2 * a * √t)) (1 / (2 * a * √t)) (α t) := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (α t)).div_const (2 * a * √t)
      simpa only [θ₁, Function.comp_apply, mul_assoc] using
        (((hdu'.comp (α t) hinner).const_mul θm).add_const θm).hasDerivWithinAt
    have hd_r_val := hd_r.derivWithin ((uniqueDiffOn_Icc hαβ) _ ⟨le_rfl, hαβ.le⟩)
    have hd_eta : HasDerivAt (fun s : ℝ ↦ α t / (2 * a * √s))
        (-(α t * (2 * a * (1 / (2 * √t)))) / (2 * a * √t) ^ 2) t := by
      convert (hasDerivAt_const t (α t)).fun_div ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * a))
        hc0.ne' using 1; ring
    have hd_s : HasDerivAt (fun s ↦ θ₁ (α t) s)
        (θm * ((-Pstar / L₁ (u₁ α₀)) *
          (-(α t * (2 * a * (1 / (2 * √t)))) / (2 * a * √t) ^ 2))) t := by
      simpa only [θ₁, Function.comp_apply] using (((hdu'.comp t hd_eta).const_mul θm).add_const θm)
    have hdt_val : lam₁ (θ₁ (α t) t) * deriv (fun s ↦ θ₁ (α t) s) t =
        θm * Pstar * α₀ / (2 * t) := by
      rw [hd_s.deriv, show L₁ (u₁ α₀) = 1 from by rw [hL1], show lam₁ (θ₁ (α t) t) = 1 from rfl]
      dsimp only [α, a]; rw [boilingBoundary_def]
      field_simp [hsqt.ne', ht.ne']; rw [Real.sq_sqrt ht.le]
    have hspace : lam₁ (θ₁ (α t) t) * derivWithin (fun x ↦ θ₁ x t)
        (Set.Icc (α t) (boilingBoundary a ξ t)) (α t) =
        -(P * Real.exp (-((α t) ^ 2 / (4 * a ^ 2 * t))) / (2 * a * √(Real.pi * t))) := by
      rw [hd_r_val, hL1, show lam₁ (θ₁ (α t) t) = 1 from rfl]
      dsimp only [Pstar, a, θm]
      rw [pStar_def, pStarOf_def, ← show α₀ = alpha0 1 θb θion lamB Lb γb P from rfl, hα₀_eq]
      dsimp only [α]; rw [boilingBoundary_def, hα₀_eq, Real.sqrt_mul Real.pi_nonneg t]
      have hsqt2 : √t ^ 2 = t := Real.sq_sqrt ht.le
      rw [show (2 * 1 * 1 * √t) ^ 2 / (4 * 1 ^ 2 * t) = 1 by field_simp [ht.ne']; rw [hsqt2]; ring]
      field_simp [hsqt.ne', hpi0]
    have hpos_lhs : 0 < lam₁ (θ₁ (α t) t) * deriv (fun s ↦ θ₁ (α t) s) t := by
      rw [hdt_val]; positivity
    have hneg_rhs : -(P * Real.exp (-((α t) ^ 2 / (4 * a ^ 2 * t))) /
        (2 * a * √(Real.pi * t))) < 0 := by
      have := Real.pi_pos
      linarith [div_pos (show 0 < P * Real.exp (-((α t) ^ 2 / (4 * a ^ 2 * t))) by positivity)
        (show 0 < 2 * a * √(Real.pi * t) by positivity)]
    exact ⟨hspace, hpos_lhs, hneg_rhs, (hneg_rhs.trans hpos_lhs).ne'⟩

/-- Counterexample demonstrating that with positive physical parameters satisfying
`P ≥ criticalPower` and `pStar ≠ P`, the printed liquid-phase integral operator (with `P` in place
of `P^*`) admits a unique fixed point whose boundary derivative yields `-P` rather than `-P^*`. -/
theorem eq33_eq40_power_parameter_counterexample :
    let a : ℝ := 1
    let θm : ℝ := 1
    let θb : ℝ := 1
    let θion : ℝ := 2
    let Lb : ℝ := 1 / (3 * √Real.pi)
    let γb : ℝ := 1
    let lamB : ℝ := 1 / (3 * √Real.pi)
    let P : ℝ := 1
    let k : ℝ := 1
    let ξ : ℝ := 11 / 10
    let c₁ : ℝ → ℝ := fun _ ↦ 1
    let γ₁ : ℝ → ℝ := fun _ ↦ 1
    let lam₁ : ℝ → ℝ := fun _ ↦ 1
    let ρ₁ : ℝ → ℝ := fun _ ↦ 1
    let α₀ := alpha0 a θb θion lamB Lb γb P
    let N₁ := dimlessN c₁ γ₁ θm
    let L₁ := dimlessL lam₁ θm
    let K₁ := dimlessK ρ₁ θm
    criticalPower a θb θion lamB Lb γb ≤ P ∧ 0 < α₀ ∧ α₀ < ξ ∧
    pStar a θm θb θion lamB Lb γb P ≠ P ∧
    ∀ (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
      (hcK₁ : Continuous K₁) (hL₁pos : ∀ x, 0 < L₁ x),
      (∃! u : C(Set.Icc α₀ ξ, ℝ),
        liquidOp a k P N₁ L₁ K₁ α₀ ξ hα₀ hαξ hcN₁ hcL₁ hcK₁ hL₁pos u = u) ∧
      ∀ u : C(Set.Icc α₀ ξ, ℝ),
        liquidOp a k P N₁ L₁ K₁ α₀ ξ hα₀ hαξ hcN₁ hcL₁ hcK₁ hL₁pos u = u →
        let u₁ := liquidExt α₀ ξ hαξ u
        L₁ (u₁ α₀) * derivWithin u₁ (Set.Icc α₀ ξ) α₀ = -P ∧
        L₁ (u₁ α₀) * derivWithin u₁ (Set.Icc α₀ ξ) α₀ ≠ -pStarOf α₀ θm P := by
  intro a θm θb θion Lb γb lamB P k ξ c₁ γ₁ lam₁ ρ₁ α₀ N₁ L₁ K₁
  have hpi0 : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcrit : criticalPower a θb θion lamB Lb γb ≤ P := by
    rw [criticalPower_def]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have hsq1 : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hsq2 : √((1 / (3 * √Real.pi)) * (1 / (3 * √Real.pi)) * 1 * (2 - 1)) ^ 2 =
        1 / (9 * Real.pi) := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [hpi0]
      rw [Real.sq_sqrt Real.pi_nonneg]; ring
    rw [mul_pow, mul_pow, hsq1, hsq2]
    have : 4 * (2 * Real.pi) * (1 / (9 * Real.pi)) = 8 / 9 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hα₀_eq : α₀ = 1 := by
    dsimp only [α₀]; rw [alpha0_def]
    have hdisc : 1 ^ 2 - 8 * 1 ^ 2 * Real.pi * (1 / (3 * √Real.pi)) * 1 *
        (1 / (3 * √Real.pi)) * (2 - 1) = 1 / 9 := by
      field_simp [hpi0, Real.pi_ne_zero]; rw [Real.sq_sqrt Real.pi_nonneg]; ring
    have hsq19 : √(1 / 9 : ℝ) = 1 / 3 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    change 2 * √Real.pi * (1 / (3 * √Real.pi)) * (2 - 1) / (1 - √(1 ^ 2 -
      8 * 1 ^ 2 * Real.pi * (1 / (3 * √Real.pi)) * 1 * (1 / (3 * √Real.pi)) * (2 - 1))) = 1
    rw [hdisc, hsq19, show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      mul_one, show 2 * √Real.pi * (1 / (3 * √Real.pi)) = 2 / 3 by field_simp [hpi0],
      div_self (by norm_num)]
  have hα₀_pos : 0 < α₀ := by rw [hα₀_eq]; norm_num
  have hαξ : α₀ < ξ := by rw [hα₀_eq]; norm_num
  have hpstar_lt : pStar a θm θb θion lamB Lb γb P < P := by
    rw [pStar_def, pStarOf_def]; change P * Real.exp (-α₀ ^ 2) / (√Real.pi * θm) < P; rw [hα₀_eq]
    have hexp : Real.exp (-1 ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpi1 : 1 < √Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
    rw [div_lt_one (by positivity)]; linarith
  have hN1 : N₁ = fun _ ↦ 1 := by ext _; simp [N₁, dimlessN_def, c₁, γ₁]
  have hL1 : L₁ = fun _ ↦ 1 := by ext _; simp [L₁, dimlessL_def, lam₁]
  have hK1 : K₁ = fun _ ↦ 1 := by dsimp only [K₁, θm]; ext _; simp [dimlessK_def, ρ₁]
  refine ⟨hcrit, hα₀_pos, hαξ, hpstar_lt.ne, fun hα₀ hαξ_le hcN₁ hcL₁ hcK₁ hL₁pos ↦ ⟨?_, ?_⟩⟩
  · let op := liquidOp a k P N₁ L₁ K₁ α₀ ξ hα₀ hαξ_le hcN₁ hcL₁ hcK₁ hL₁pos
    have hconst : ∀ u v : C(Set.Icc α₀ ξ, ℝ), op u = op v := fun u v ↦ by
      ext η; dsimp only [op]
      simp only [liquidOp_apply, chi1_def, phi1_def, integE1_def, hN1, hL1, hK1]
    exact ⟨op (ContinuousMap.const _ 0), hconst _ _, fun u hu ↦ hu.symm.trans (hconst u _)⟩
  · intro u hu u₁
    have hu_eq : ∀ η ∈ Set.Icc α₀ ξ,
        u₁ η = α₀ ^ 2 * P * (chi1 a N₁ L₁ α₀ u₁ ξ - chi1 a N₁ L₁ α₀ u₁ η) +
          (phi1 a k N₁ L₁ K₁ α₀ u₁ ξ - phi1 a k N₁ L₁ K₁ α₀ u₁ η) := fun η hη ↦ by
      have hpt := DFunLike.congr_fun hu ⟨η, hη⟩
      rw [liquidOp_apply] at hpt; dsimp only at hpt
      rw [← liquidExt_of_mem hαξ_le u hη] at hpt; exact hpt.symm
    have hcu₁ : Continuous u₁ := continuous_liquidExt α₀ ξ hαξ_le u
    have hchi := (hasDerivAt_chi1_of_cont (a := a) hα₀ hα₀ hcu₁ hcN₁ hcL₁
      hL₁pos).hasDerivWithinAt (s := Set.Icc α₀ ξ)
    have hphi := hasDerivWithinAt_phi1 (a := a) (k := k) hα₀ hαξ ⟨le_rfl, hαξ.le⟩
      hcu₁.continuousOn hcN₁ hcL₁ hcK₁ hL₁pos
    have hcomb := (((hchi.const_sub (chi1 a N₁ L₁ α₀ u₁ ξ)).const_mul (α₀ ^ 2 * P)).add
      (hphi.const_sub (phi1 a k N₁ L₁ K₁ α₀ u₁ ξ))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun η hη ↦ hu_eq η hη)
      (hu_eq α₀ ⟨le_rfl, hαξ.le⟩)
    have hdw := hcomb.derivWithin ((uniqueDiffOn_Icc hαξ) _ ⟨le_rfl, hαξ.le⟩)
    simp only [integE1_self, auxI_self, mul_zero, neg_zero, add_zero] at hdw
    have hlhs : L₁ (u₁ α₀) * derivWithin u₁ (Set.Icc α₀ ξ) α₀ = -P := by
      rw [hdw]; field_simp [hα₀.ne', (hL₁pos _).ne']
    have hp : pStarOf α₀ θm P < P := by rwa [← pStar_def]
    exact ⟨hlhs, by rw [hlhs]; linarith⟩

/-- Counterexample demonstrating that the printed integral `auxIPrinted` with `L₁` in the
denominator strictly differs from `auxI` with `integE1` in the denominator. -/
theorem eqQ_auxI_counterexample :
    let a : ℝ := 1
    let α₀ : ℝ := 1
    let ξ : ℝ := 2
    let N₁ : ℝ → ℝ := fun _ ↦ 1
    let L₁ : ℝ → ℝ := fun _ ↦ 2
    let K₁ : ℝ → ℝ := fun _ ↦ 1
    ∀ u₁ : ℝ → ℝ,
      auxIPrinted L₁ K₁ α₀ ξ u₁ < auxI a N₁ L₁ K₁ α₀ ξ u₁ ∧
      auxIPrinted L₁ K₁ α₀ ξ u₁ ≠ auxI a N₁ L₁ K₁ α₀ ξ u₁ := by
  intro a α₀ ξ N₁ L₁ K₁ u₁
  have h1 : auxIPrinted L₁ K₁ α₀ ξ u₁ = 1 / 4 := by
    rw [auxIPrinted_def]
    have hcongr : ∫ s in α₀..ξ, K₁ (u₁ s) / (s ^ 2 * L₁ (u₁ s)) =
        ∫ s in (1 : ℝ)..2, (1 / 2 : ℝ) * (s ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp only [K₁, L₁]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_sq one_pos (by norm_num)]
    norm_num
  have h2 : 1 / 2 ≤ auxI a N₁ L₁ K₁ α₀ ξ u₁ := by
    rw [auxI_def]
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (s ^ 2)⁻¹) volume (1 : ℝ) 2 :=
      ((continuousOn_pow 2).inv₀ (s := Set.Icc (1 : ℝ) 2)
        fun s hs ↦ pow_ne_zero 2 (by linarith [hs.1])).intervalIntegrable_of_Icc (by norm_num)
    have hE_cont : Continuous (integE1 a N₁ L₁ α₀ u₁) := by
      rw [funext fun η ↦ integE1_def a N₁ L₁ α₀ u₁ η]
      have hf : Continuous (fun v : ℝ ↦ v * (1 / 2)) := continuous_id.mul continuous_const
      exact Real.continuous_exp.comp (continuous_const.mul
        (intervalIntegral.continuous_primitive (fun p q ↦ hf.intervalIntegrable p q) α₀))
    have hi2 : IntervalIntegrable (fun s ↦ K₁ (u₁ s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u₁ s))
        volume (1 : ℝ) 2 :=
      ((continuousOn_const.div ((continuousOn_pow 2).mul hE_cont.continuousOn)
        (s := Set.Icc (1 : ℝ) 2) fun s hs ↦ mul_ne_zero (pow_ne_zero 2 (by linarith [hs.1]))
          (integE1_pos _ _ _ _ _ _).ne')).intervalIntegrable_of_Icc (by norm_num)
    have hle := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2) hi1 hi2 fun s hs ↦ by
      have hE_le : integE1 a N₁ L₁ α₀ u₁ s ≤ 1 := by
        rw [integE1_def, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (intervalIntegral.integral_nonneg hs.1 fun v hv ↦ by
            dsimp only [N₁, L₁]; linarith [hs.1, hv.1])
      dsimp only [K₁]; rw [one_div]
      exact inv_anti₀ (mul_pos (sq_pos_of_pos (by linarith [hs.1])) (integE1_pos _ _ _ _ _ _))
        (mul_le_of_le_one_right (sq_nonneg s) hE_le)
    rw [integral_inv_sq one_pos (by norm_num)] at hle; linarith
  have hlt : auxIPrinted L₁ K₁ α₀ ξ u₁ < auxI a N₁ L₁ K₁ α₀ ξ u₁ := by linarith
  exact ⟨hlt, hlt.ne⟩

/-- Counterexample demonstrating that an explicit similarity ODE solution `(u₁, u₂)` with
positive coefficients and `M > 0` fails to satisfy the printed algebraic interface equation using
`fluxQPrinted` in place of `fluxQ`. -/
theorem eqQ_eq39_ode_coupling_counterexample :
    let a : ℝ := 1
    let α₀ : ℝ := 1
    let ξ : ℝ := 2
    let k : ℝ := 4 * Real.pi
    let Pstar : ℝ := 5000
    let N₁ : ℝ → ℝ := fun _ ↦ 1
    let N₂ : ℝ → ℝ := fun _ ↦ 1
    let L₁ : ℝ → ℝ := fun _ ↦ 2
    let L₂ : ℝ → ℝ := fun _ ↦ 2
    let K₁ : ℝ → ℝ := fun _ ↦ 1
    let K₂ : ℝ → ℝ := fun _ ↦ 1
    ∃ M > 0, ∃ u₁ u₂ : ℝ → ℝ,
      IsSimilarityODESolution a k Pstar M N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ ∧
      (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ +
        fluxQPrinted a k Pstar L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ ≠ M * ξ ^ 3 := by
  intro a α₀ ξ k Pstar N₁ N₂ L₁ L₂ K₁ K₂
  have hc2 : ∀ x : ℝ, (2 : ℝ) ≤ L₂ x := fun _ ↦ le_rfl
  have hN2 : ∀ x : ℝ, (0 : ℝ) ≤ N₂ x := fun _ ↦ by norm_num
  have hK2 : ∀ x : ℝ, (0 : ℝ) ≤ K₂ x ∧ K₂ x ≤ 1 := fun _ ↦ by norm_num
  let u₁C := liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ one_pos (by norm_num) continuous_const
    continuous_const continuous_const (fun _ ↦ by norm_num) (ContinuousMap.const _ 0)
  let u₁ : ℝ → ℝ := liquidExt α₀ ξ (by norm_num) u₁C
  let u₂S := solidOp a k N₂ L₂ K₂ ξ (by norm_num) (by norm_num) hc2 hN2 hK2 continuous_const
    continuous_const continuous_const (solidWitness ξ)
  let u₂ : ℝ → ℝ := solidExt ξ u₂S
  have hchi_pos := chi2Inf_pos (L_m := 2) (ξ := ξ) (by dsimp only [ξ]; norm_num) (by norm_num)
    hc2 hN2 (continuous_solidExt ξ u₂S).continuousOn continuous_const continuous_const (a := a)
  have hphi_nn := phi2Inf_nonneg (L_m := 2) (ξ := ξ) (by dsimp only [ξ]; norm_num) (by norm_num)
    hc2 hN2 hK2 (continuous_solidExt ξ u₂S).continuousOn continuous_const continuous_const
    continuous_const (a := a) (k := k)
  have hchi_ge : 1 / 486 ≤ chi2Inf a N₂ L₂ ξ u₂ := by
    have hint_E : IntegrableOn (fun v ↦ integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)))
        (Set.Ioi ξ) := by
      by_contra hnot; rw [chi2Inf_def, integral_undef hnot] at hchi_pos; linarith
    have hmono_set : ∫ v in Set.Ioc (2 : ℝ) 3,
        integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) ≤ chi2Inf a N₂ L₂ ξ u₂ := by
      rw [chi2Inf_def]
      exact integral_mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioi_self : Set.Ioc (2 : ℝ) 3 ⊆ Set.Ioi 2) le_rfl)
        (ae_of_all _ fun v ↦ div_nonneg (integE2_pos _ _ _ _ _ _).le
          (mul_nonneg (sq_nonneg v) (by norm_num))) hint_E
    rw [← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hmono_set
    have hexp_ge : 1 / 27 ≤ Real.exp (-(5 / 2 : ℝ)) :=
      exp_neg_lt_inv_pow (n := 3) (by norm_num) (by norm_num) (by norm_num)
    have hhi_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (2 : ℝ) ≤ 3)).mpr
      (hint_E.mono_set Set.Ioc_subset_Ioi_self)
    have hlb := intervalIntegral.integral_mono_on (by norm_num : (2 : ℝ) ≤ 3)
      (continuous_const.intervalIntegrable _ _) hhi_int fun v hv ↦ by
        have hEv : Real.exp (-(5 / 2 : ℝ)) ≤ integE2 a N₂ L₂ ξ u₂ v := by
          rw [integE2_def, Real.exp_le_exp]
          have hc : ∫ τ in (2 : ℝ)..v, τ * (N₂ (u₂ τ) / L₂ (u₂ τ)) =
              ∫ τ in (2 : ℝ)..v, (1 / 2 : ℝ) * τ :=
            intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [N₂, L₂]; ring
          rw [hc, intervalIntegral.integral_const_mul, integral_id]; nlinarith [hv.1, hv.2]
        have hv2 : v ^ 2 * L₂ (u₂ v) ≤ 18 := by dsimp only [L₂]; nlinarith [hv.1, hv.2]
        exact (by norm_num : (1 / 486 : ℝ) = (1 / 27) / 18) ▸
          (div_le_div_of_nonneg_right hexp_ge (by norm_num)).trans
            (div_le_div₀ (Real.exp_pos _).le hEv
              (mul_pos (sq_pos_of_pos (by linarith [hv.1])) (by norm_num)) hv2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlb; linarith
  have hE1_ge : 1 / 9 ≤ integE1 a N₁ L₁ α₀ u₁ ξ := by
    rw [integE1_def]
    have hc : ∫ v in (1 : ℝ)..2, v * (N₁ (u₁ v) / L₁ (u₁ v)) =
        ∫ v in (1 : ℝ)..2, (1 / 2 : ℝ) * v :=
      intervalIntegral.integral_congr fun v _ ↦ by dsimp only [N₁, L₁]; ring
    rw [hc, intervalIntegral.integral_const_mul, integral_id,
      show -2 * a ^ 2 * ((1 / 2 : ℝ) * ((2 ^ 2 - 1 ^ 2) / 2)) = -(3 / 2 : ℝ) by
        dsimp only [a]; norm_num]
    exact exp_neg_lt_inv_pow (n := 2) (by norm_num) (by norm_num) (by norm_num)
  have hfluxQ_ge : 5000 ≤ fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ := by
    rw [fluxQ_def, auxI_def]
    have haux_nn : 0 ≤ ∫ s in α₀..ξ, K₁ (u₁ s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u₁ s) :=
      intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦
        div_nonneg (by norm_num) (mul_nonneg (sq_nonneg s) (integE1_pos _ _ _ _ _ _).le)
    have : 0 ≤ k ^ 2 * (∫ s in α₀..ξ, K₁ (u₁ s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u₁ s)) /
        (16 * a ^ 2 * Real.pi ^ 2) := by positivity
    dsimp only [α₀, Pstar]; linarith
  let M : ℝ := ((-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ +
    fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ) / ξ ^ 3
  have hM_pos : 0 < M := by
    have hterm1 : -486 ≤ (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ :=
      (by norm_num : (-486 : ℝ) = -1 / (1 / 486)) ▸
        (by rw [neg_div, neg_div, neg_le_neg_iff]
            exact one_div_le_one_div_of_le (by norm_num) hchi_ge :
          -1 / (1 / 486 : ℝ) ≤ -1 / chi2Inf a N₂ L₂ ξ u₂).trans
          (div_le_div_of_nonneg_right (by linarith) hchi_pos.le)
    have hterm2 := mul_le_mul hfluxQ_ge hE1_ge (by norm_num) (by positivity)
    dsimp only [M, ξ]; exact div_pos (by linarith) (by norm_num)
  refine ⟨M, hM_pos, u₁, u₂, ?_, ?_⟩
  · refine (isIntegralSystemSolution_iff_isSimilarityODESolution one_pos (by norm_num)
      (fun _ ↦ le_rfl) hc2 hN2 hK2 continuous_const continuous_const continuous_const
      continuous_const continuous_const continuous_const).mp ?_
    refine ⟨by norm_num, (continuous_liquidExt α₀ ξ (by norm_num) u₁C).continuousOn,
      (continuous_solidExt ξ u₂S).continuousOn, tendsto_solidExt_atTop ξ u₂S, ?_, ?_, ?_⟩
    · intro η hη; dsimp only [u₁]; rw [liquidExt_of_mem (by norm_num) u₁C hη]; rfl
    · intro η hη; dsimp only [u₂]; rw [solidExt_of_mem u₂S hη]; rfl
    · exact (div_mul_cancel₀ _ (by norm_num [ξ] : ξ ^ 3 ≠ 0)).symm
  · have haux := (eqQ_auxI_counterexample u₁).1
    have hQ_lt : fluxQPrinted a k Pstar L₁ K₁ α₀ ξ u₁ < fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ := by
      rw [fluxQPrinted_def, fluxQ_def]
      have hk_pos : 0 < k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) := by have := Real.pi_pos; positivity
      have hmul := mul_lt_mul_of_pos_left haux hk_pos
      have hQ_eq : ∀ x, k ^ 2 * x / (16 * a ^ 2 * Real.pi ^ 2) =
          (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * x := fun x ↦ by ring
      rw [hQ_eq, hQ_eq]; linarith
    have hM_eq : (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ +
        fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ = M * ξ ^ 3 :=
      (div_mul_cancel₀ _ (by norm_num [ξ] : ξ ^ 3 ≠ 0)).symm
    have hlt := mul_lt_mul_of_pos_right hQ_lt (integE1_pos a N₁ L₁ α₀ u₁ ξ)
    linarith

/-! ### Section 3 liquid-phase counterexample -/

private lemma phi1_const_Icc_bounds {a k cL : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} {u : C(Set.Icc (1 : ℝ) 2, ℝ)}
    (hcL : 0 < cL) (hk : k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) = 1)
    (hK : ∀ x, K₁ x = 1) (hLu : ∀ v, L₁ (liquidExt 1 2 (by norm_num) u v) = cL)
    (hcL1 : Continuous L₁) (hcN1 : Continuous N₁) (hLpos : ∀ x, 0 < L₁ x)
    (hE_bd : ∀ s ∈ Set.Icc (1 : ℝ) 2,
      1 / 2 ≤ integE1 a N₁ L₁ 1 (liquidExt 1 2 (by norm_num) u) s ∧
      integE1 a N₁ L₁ 1 (liquidExt 1 2 (by norm_num) u) s ≤ 1) :
    1 / (16 * cL) ≤ phi1 a k N₁ L₁ K₁ 1 (liquidExt 1 2 (by norm_num) u) 2 ∧
    phi1 a k N₁ L₁ K₁ 1 (liquidExt 1 2 (by norm_num) u) 2 ≤ 1 / (4 * cL) := by
  let uE := liquidExt 1 2 (by norm_num) u
  have hE_cont := continuous_integE1_of_continuous a 1
    (continuous_liquidExt 1 2 (by norm_num) u) hcN1 hcL1 hLpos
  have hcK1 : Continuous K₁ := by rw [funext hK]; exact continuous_const
  have h_dbl : ∫ v in (1 : ℝ)..2, (v ^ 2)⁻¹ * ∫ s in (1 : ℝ)..v, (s ^ 2)⁻¹ = 1 / 8 := by
    rw [integral_double_inv_sq one_pos (by norm_num)]; norm_num
  have hi_dbl : IntervalIntegrable (fun v : ℝ ↦ (v ^ 2)⁻¹ * ∫ s in (1 : ℝ)..v, (s ^ 2)⁻¹)
      volume 1 2 := by
    have hc : ContinuousOn (fun v : ℝ ↦ (v ^ 2)⁻¹ * (1 - 1 / v)) (Set.Icc 1 2) :=
      ((continuousOn_pow 2).inv₀ fun v hv ↦ pow_ne_zero 2 (by linarith [hv.1])).mul
        (continuousOn_const.sub (continuousOn_const.div continuousOn_id
          fun v hv ↦ (by linarith [hv.1] : 0 < v).ne'))
    refine (hc.intervalIntegrable_of_Icc (by norm_num)).congr fun v hv ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hv
    rw [integral_inv_sq one_pos (by linarith [hv.1]), one_div, div_one]
  have hi_phi : IntervalIntegrable (fun v ↦ integE1 a N₁ L₁ 1 uE v / (v ^ 2 * L₁ (uE v)) *
      ∫ s in (1 : ℝ)..v, K₁ (uE s) / (s ^ 2 * integE1 a N₁ L₁ 1 uE s)) volume 1 2 := by
    have hc1 : ContinuousOn (fun v ↦ integE1 a N₁ L₁ 1 uE v / (v ^ 2 * L₁ (uE v)))
        (Set.Icc (1 : ℝ) 2) := hE_cont.continuousOn.div
      ((continuousOn_pow 2).mul (hcL1.comp (continuous_liquidExt 1 2 (by norm_num) u)).continuousOn)
      fun v hv ↦ mul_ne_zero (pow_ne_zero 2 (by linarith [hv.1])) (hLpos _).ne'
    have hc2 : ContinuousOn (fun v ↦ ∫ s in (1 : ℝ)..v, K₁ (uE s) /
        (s ^ 2 * integE1 a N₁ L₁ 1 uE s)) (Set.Icc (1 : ℝ) 2) :=
      (continuousOn_intervalIntegral_Ioi one_pos ((hcK1.comp
        (continuous_liquidExt 1 2 (by norm_num) u)).continuousOn.div ((continuousOn_pow 2).mul
          hE_cont.continuousOn) fun s hs ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hs))
          (integE1_pos _ _ _ _ _ _).ne')).mono
        fun _ (hv : _ ∈ Set.Icc (1 : ℝ) 2) ↦ show 0 < _ by linarith [hv.1]
    exact (hc1.mul hc2).intervalIntegrable_of_Icc (by norm_num)
  have hi_inv : ∀ v ∈ Set.Icc (1 : ℝ) 2, IntervalIntegrable (fun s : ℝ ↦ (s ^ 2)⁻¹) volume 1 v :=
    fun v hv ↦ ((continuousOn_pow 2).inv₀ (s := Set.Icc (1 : ℝ) v)
      fun s hs ↦ pow_ne_zero 2 (by linarith [hs.1])).intervalIntegrable_of_Icc hv.1
  have hi_E : ∀ v ∈ Set.Icc (1 : ℝ) 2, IntervalIntegrable
      (fun s ↦ K₁ (uE s) / (s ^ 2 * integE1 a N₁ L₁ 1 uE s)) volume 1 v := fun v hv ↦
    ((hcK1.comp (continuous_liquidExt 1 2 (by norm_num) u)).continuousOn.div
      ((continuousOn_pow 2).mul hE_cont.continuousOn) (s := Set.Icc (1 : ℝ) v)
      fun s hs ↦ mul_ne_zero (pow_ne_zero 2 (by linarith [hs.1]))
        (integE1_pos _ _ _ _ _ _).ne').intervalIntegrable_of_Icc hv.1
  rw [phi1_def, hk, one_mul]
  constructor
  · have hlo := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      (hi_dbl.const_mul (1 / (2 * cL))) hi_phi fun v hv ↦ by
      have hinner := intervalIntegral.integral_mono_on hv.1 (hi_inv v hv) (hi_E v hv) fun s hs ↦ by
        rw [hK, one_div]
        exact inv_anti₀ (mul_pos (sq_pos_of_pos (by linarith [hs.1])) (integE1_pos _ _ _ _ _ _))
          (mul_le_of_le_one_right (sq_nonneg s) (hE_bd s ⟨hs.1, hs.2.trans hv.2⟩).2)
      have houter : (1 / (2 * cL)) * (v ^ 2)⁻¹ ≤ integE1 a N₁ L₁ 1 uE v / (v ^ 2 * L₁ (uE v)) := by
        rw [hLu v, show integE1 a N₁ L₁ 1 uE v / (v ^ 2 * cL) =
            (integE1 a N₁ L₁ 1 uE v / cL) * (v ^ 2)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_right
          ((div_le_div_of_nonneg_right (hE_bd v hv).1 hcL.le).trans_eq' (by ring))
          (inv_nonneg.mpr (sq_nonneg v))
      have hnn : 0 ≤ ∫ s in (1 : ℝ)..v, (s ^ 2)⁻¹ :=
        intervalIntegral.integral_nonneg hv.1 fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
      calc (1 / (2 * cL)) * ((v ^ 2)⁻¹ * ∫ s in (1 : ℝ)..v, (s ^ 2)⁻¹)
          = ((1 / (2 * cL)) * (v ^ 2)⁻¹) * ∫ s in (1 : ℝ)..v, (s ^ 2)⁻¹ := by ring
        _ ≤ _ := mul_le_mul houter hinner hnn
            (div_nonneg (integE1_pos _ _ _ _ _ _).le (mul_nonneg (sq_nonneg _) (hLpos _).le))
    rw [intervalIntegral.integral_const_mul, h_dbl] at hlo
    exact (by field_simp [hcL.ne']; ring : 1 / (16 * cL) = 1 / (2 * cL) * (1 / 8)) ▸ hlo
  · have hhi := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      hi_phi (hi_dbl.const_mul (2 / cL)) fun v hv ↦ by
      have hinner := intervalIntegral.integral_mono_on hv.1 (hi_E v hv)
        ((hi_inv v hv).const_mul 2) fun s hs ↦ by
          rw [hK, show (1 : ℝ) / (s ^ 2 * integE1 a N₁ L₁ 1 uE s) =
              (integE1 a N₁ L₁ 1 uE s)⁻¹ * (s ^ 2)⁻¹ by ring]
          exact mul_le_mul_of_nonneg_right
            ((inv_anti₀ (by norm_num) (hE_bd s ⟨hs.1, hs.2.trans hv.2⟩).1).trans_eq (by norm_num))
            (inv_nonneg.mpr (sq_nonneg s))
      rw [intervalIntegral.integral_const_mul] at hinner
      have houter : integE1 a N₁ L₁ 1 uE v / (v ^ 2 * L₁ (uE v)) ≤ (1 / cL) * (v ^ 2)⁻¹ := by
        rw [hLu v, show integE1 a N₁ L₁ 1 uE v / (v ^ 2 * cL) =
            (integE1 a N₁ L₁ 1 uE v / cL) * (v ^ 2)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hE_bd v hv).2 hcL.le) (inv_nonneg.mpr (sq_nonneg v))
      have hnn : 0 ≤ ∫ s in (1 : ℝ)..v, K₁ (uE s) / (s ^ 2 * integE1 a N₁ L₁ 1 uE s) :=
        intervalIntegral.integral_nonneg hv.1 fun _ _ ↦
          div_nonneg (by rw [hK]; norm_num) (mul_nonneg (sq_nonneg _) (integE1_pos _ _ _ _ _ _).le)
      calc _ ≤ ((1 / cL) * (v ^ 2)⁻¹) * (2 * ∫ s in (1 : ℝ)..v, (s ^ 2)⁻¹) :=
            mul_le_mul houter hinner hnn (by positivity)
        _ = (2 / cL) * ((v ^ 2)⁻¹ * ∫ s in (1 : ℝ)..v, (s ^ 2)⁻¹) := by ring
    rw [intervalIntegral.integral_const_mul, h_dbl] at hhi
    exact (by field_simp [hcL.ne']; ring : 2 / cL * (1 / 8) = 1 / (4 * cL)) ▸ hhi

/-- Counterexample demonstrating that the printed modulus `tildePhi1Printed` fails the Lipschitz
estimate for `phi1` under all standing assumptions on `[1, 2]`. -/
theorem tildePhi1_eq62_counterexample :
    let a : ℝ := 1 / 1000
    let k : ℝ := 4 * a * Real.pi
    let α₀ : ℝ := 1
    let ξ : ℝ := 2
    let N_m : ℝ := 1
    let N_M : ℝ := 1
    let Ntilde₁ : ℝ := 1 / 10 ^ 6
    let L_m : ℝ := 1
    let L_M : ℝ := 10
    let Ltilde₁ : ℝ := 900
    let K_m : ℝ := 1
    let K_M : ℝ := 1
    let Ktilde₁ : ℝ := 1 / 10 ^ 6
    let N₁ : ℝ → ℝ := fun _ ↦ 1
    let K₁ : ℝ → ℝ := fun _ ↦ 1
    let L₁ : ℝ → ℝ := fun x ↦ max 1 (min 10 (1 + 900 * x))
    let u₁ : C(Set.Icc α₀ ξ, ℝ) := ContinuousMap.const _ 0
    let u₁Star : C(Set.Icc α₀ ξ, ℝ) := ContinuousMap.const _ (1 / 100)
    (∀ x, L_m ≤ L₁ x ∧ L₁ x ≤ L_M) ∧ (∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|) ∧
    (∀ x, N_m ≤ N₁ x ∧ N₁ x ≤ N_M) ∧ (∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|) ∧
    (∀ x, K_m ≤ K₁ x ∧ K₁ x ≤ K_M) ∧ (∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) ∧
    tildePhi1Printed a k N_m N_M L_m L_M K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ 2 * dist u₁ u₁Star <
      |phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ (by norm_num) u₁) 2 -
        phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ (by norm_num) u₁Star) 2| := by
  intro a k α₀ ξ N_m N_M Ntilde₁ L_m L_M Ltilde₁ K_m K_M Ktilde₁ N₁ K₁ L₁ u₁ u₁Star
  have hL_prop := max_min_affine_lip (lo := 1) (hi := 10) (slope := 900) (offset := 0)
    (by norm_num) (by norm_num)
  have hL_bd : ∀ x, L_m ≤ L₁ x ∧ L₁ x ≤ L_M := fun x ↦ by simp [L₁, L_m, L_M]
  have hL_lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y| := fun x y ↦ by
    simpa [L₁, Ltilde₁] using hL_prop.2 x y
  have hN_bd : ∀ x, N_m ≤ N₁ x ∧ N₁ x ≤ N_M := fun _ ↦ by norm_num [N₁, N_m, N_M]
  have hN_lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y| := fun x y ↦ by
    dsimp only [N₁, Ntilde₁]; simp only [sub_self, abs_zero]; positivity
  have hK_bd : ∀ x, K_m ≤ K₁ x ∧ K₁ x ≤ K_M := fun _ ↦ by norm_num [K₁, K_m, K_M]
  have hK_lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y| := fun x y ↦ by
    dsimp only [K₁, Ktilde₁]; simp only [sub_self, abs_zero]; positivity
  refine ⟨hL_bd, hL_lip, hN_bd, hN_lip, hK_bd, hK_lip, ?_⟩
  have hdist : dist u₁ u₁Star = 1 / 100 := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.dist_le (by norm_num)]
      intro x; dsimp only [u₁, u₁Star]; rw [Real.dist_eq]; simp
    · have h := ContinuousMap.dist_apply_le_dist (f := u₁) (g := u₁Star)
        ⟨1, by norm_num, by norm_num⟩
      rw [Real.dist_eq] at h; dsimp only [u₁, u₁Star] at h
      rw [ContinuousMap.const_apply, ContinuousMap.const_apply] at h
      exact (by norm_num : (1 / 100 : ℝ) ≤ |(0 : ℝ) - 1 / 100|).trans h
  have hpref : k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) = 1 := by
    dsimp only [k, a]; field_simp [Real.pi_ne_zero]; ring
  have htilde_lt : tildePhi1Printed a k N_m N_M L_m L_M K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ 2 *
      dist u₁ u₁Star < 1 / 100 := by
    rw [hdist, tildePhi1Printed_def, hpref]
    have hexp1 : Real.exp (a ^ 2 * (N_m / L_M) * (2 ^ 2 - α₀ ^ 2)) ≤ 3 :=
      (Real.exp_le_exp.mpr (by dsimp only [a, N_m, L_M, α₀]; norm_num)).trans
        (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hexp2 : Real.exp (a ^ 2 * (N_M / L_m) * (2 ^ 2 - α₀ ^ 2)) ≤ 3 :=
      (Real.exp_le_exp.mpr (by dsimp only [a, N_M, L_m, α₀]; norm_num)).trans
        (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hlog1 : Real.log |α₀ / 2| ≤ 0 := by
      dsimp only [α₀]; rw [abs_of_pos (by norm_num)]
      exact (Real.log_neg (by norm_num) (by norm_num)).le
    have hlog2 : Real.log |(2 : ℝ) / α₀| ≤ 1 := by
      dsimp only [α₀]; rw [abs_of_pos (by norm_num)]
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hm1 : 0 ≤ Real.log |α₀ / 2| + 2 / α₀ + α₀ / 2 - α₀ ^ 2 / (2 * 2 ^ 2) - 3 / 2 := by
      dsimp only [α₀]
      rw [abs_of_pos (by norm_num), ← integral_double_inv_sq_mul one_pos (by norm_num)]
      exact intervalIntegral.integral_nonneg (by norm_num) fun v hv ↦ mul_nonneg
        (div_nonneg (sub_nonneg.mpr (by nlinarith [hv.1])) (sq_nonneg _))
        (intervalIntegral.integral_nonneg hv.1 fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _))
    have hm3 : 0 ≤ Real.log |(2 : ℝ) / α₀| - α₀ ^ 2 / (2 * 2 ^ 2) - 3 / 2 + 2 * α₀ / 2 := by
      dsimp only [α₀]
      rw [abs_of_pos (by norm_num),
        ← integral_inv_sq_mul_integral_one_sub_sq_div_sq one_pos (by norm_num)]
      exact intervalIntegral.integral_nonneg (by norm_num) fun v hv ↦ mul_nonneg
        (inv_nonneg.mpr (sq_nonneg _)) (intervalIntegral.integral_nonneg hv.1 fun s hs ↦
          div_nonneg (sub_nonneg.mpr (by nlinarith [hs.1])) (sq_nonneg _))
    have ht1 : 1 * (K_M / L_m) * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
        Real.exp (a ^ 2 * (N_m / L_M) * (2 ^ 2 - α₀ ^ 2)) *
        (Real.log |α₀ / 2| + 2 / α₀ + α₀ / 2 - α₀ ^ 2 / (2 * 2 ^ 2) - 3 / 2) ≤ 1 / 100 := by
      have hm_le : Real.log |α₀ / 2| + 2 / α₀ + α₀ / 2 - α₀ ^ 2 / (2 * 2 ^ 2) - 3 / 2 ≤ 1 := by
        dsimp only [α₀]; linarith
      have hp : 1 * (K_M / L_m) * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          Real.exp (a ^ 2 * (N_m / L_M) * (2 ^ 2 - α₀ ^ 2)) ≤ 1 / 100 :=
        (by gcongr : _ ≤ 1 * (K_M / L_m) * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          3).trans (by dsimp only [K_M, L_m, a, Ntilde₁, N_M, Ltilde₁]; norm_num)
      nlinarith
    have ht2 : 1 * (K_M / L_m ^ 2 + (Ktilde₁ / L_m) * Ltilde₁) *
        Real.exp (a ^ 2 * (N_M / L_m) * (2 ^ 2 - α₀ ^ 2)) *
        (1 / (2 * α₀ ^ 2) + 1 / (2 * 2 ^ 2) - 1 / (α₀ * 2)) ≤ 1 / 2 := by
      have hp : 1 * (K_M / L_m ^ 2 + (Ktilde₁ / L_m) * Ltilde₁) *
          Real.exp (a ^ 2 * (N_M / L_m) * (2 ^ 2 - α₀ ^ 2)) ≤ 4 :=
        (by gcongr : _ ≤ 1 * (K_M / L_m ^ 2 + (Ktilde₁ / L_m) * Ltilde₁) * 3).trans
          (by dsimp only [K_M, L_m, Ktilde₁, Ltilde₁]; norm_num)
      dsimp only [α₀]; nlinarith
    have ht3 : 1 * (K_M / L_m) * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
        Real.exp (a ^ 2 * (N_M / L_m) * (2 ^ 2 - α₀ ^ 2)) ^ 2 *
        (Real.log |(2 : ℝ) / α₀| - α₀ ^ 2 / (2 * 2 ^ 2) - 3 / 2 + 2 * α₀ / 2) ≤ 1 / 100 := by
      have hm_le : Real.log |(2 : ℝ) / α₀| - α₀ ^ 2 / (2 * 2 ^ 2) - 3 / 2 + 2 * α₀ / 2 ≤ 1 := by
        dsimp only [α₀]; linarith
      have hsq : Real.exp (a ^ 2 * (N_M / L_m) * (2 ^ 2 - α₀ ^ 2)) ^ 2 ≤ 9 :=
        (pow_le_pow_left₀ (Real.exp_pos _).le hexp2 2).trans (by norm_num)
      have hp : 1 * (K_M / L_m) * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          Real.exp (a ^ 2 * (N_M / L_m) * (2 ^ 2 - α₀ ^ 2)) ^ 2 ≤ 1 / 100 :=
        (by gcongr : _ ≤ 1 * (K_M / L_m) * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          9).trans (by dsimp only [K_M, L_m, a, Ntilde₁, N_M, Ltilde₁]; norm_num)
      nlinarith
    linarith
  have hcL : Continuous L₁ := continuous_of_abs_sub_le hL_lip
  have hLpos : ∀ x, 0 < L₁ x := fun x ↦ by linarith [(hL_bd x).1]
  have hE_bd : ∀ (u : C(Set.Icc α₀ ξ, ℝ)) (s : ℝ), s ∈ Set.Icc (1 : ℝ) 2 →
      1 / 2 ≤ integE1 a N₁ L₁ α₀ (liquidExt α₀ ξ (by norm_num) u) s ∧
      integE1 a N₁ L₁ α₀ (liquidExt α₀ ξ (by norm_num) u) s ≤ 1 := fun u s hs ↦ by
    have hbd := integE1_bounds (a := a) (N_m := N_m) (N_M := N_M) (L_m := L_m) (L_M := L_M)
      (N₁ := N₁) (L₁ := L₁) (u₁ := liquidExt α₀ ξ (by norm_num) u)
      (by norm_num) hs.1 (by norm_num) (by norm_num) hL_bd hN_bd
      continuous_const hcL (continuous_liquidExt _ _ _ _).continuousOn
    have hlow : (1 / 2 : ℝ) ≤ Real.exp (-a ^ 2 * (N_M / L_m) * (s ^ 2 - α₀ ^ 2)) :=
      (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))] :
        (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ))).trans
        (Real.exp_le_exp.mpr (by dsimp only [a, N_M, L_m, α₀]; nlinarith [hs.1, hs.2]))
    have hhi : Real.exp (-a ^ 2 * (N_m / L_M) * (s ^ 2 - α₀ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; dsimp only [a, N_m, L_M, α₀]; nlinarith [hs.1, hs.2]
    exact ⟨hlow.trans hbd.1, hbd.2.trans hhi⟩
  have hphi1 := (phi1_const_Icc_bounds (cL := 1) one_pos hpref (fun _ ↦ rfl) (fun v ↦ by
    rw [liquidExt_def]; dsimp only [u₁]; rw [ContinuousMap.const_apply]; dsimp only [L₁]; norm_num)
    hcL continuous_const hLpos (hE_bd u₁)).1
  have hphi2 := (phi1_const_Icc_bounds (cL := 10) (by norm_num) hpref (fun _ ↦ rfl) (fun v ↦ by
    rw [liquidExt_def]; dsimp only [u₁Star]; rw [ContinuousMap.const_apply]
    dsimp only [L₁]; norm_num) hcL continuous_const hLpos (hE_bd u₁Star)).2
  rw [show (1 / (16 * 1) : ℝ) = 1 / 16 by norm_num] at hphi1
  rw [show (1 / (4 * 10) : ℝ) = 1 / 40 by norm_num] at hphi2
  have hdiff_ge : 3 / 80 ≤ |phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ (by norm_num) u₁) 2 -
      phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ (by norm_num) u₁Star) 2| := by
    have h1 : phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ (by norm_num) u₁) 2 =
        phi1 a k (fun _ ↦ 1) L₁ (fun _ ↦ 1) 1 (liquidExt 1 2 (by norm_num) u₁) 2 := rfl
    have h2 : phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ (by norm_num) u₁Star) 2 =
        phi1 a k (fun _ ↦ 1) L₁ (fun _ ↦ 1) 1 (liquidExt 1 2 (by norm_num) u₁Star) 2 := rfl
    rw [h1, h2]
    exact (by linarith : 3 / 80 ≤ phi1 a k (fun _ ↦ 1) L₁ (fun _ ↦ 1) 1
        (liquidExt 1 2 (by norm_num) u₁) 2 -
      phi1 a k (fun _ ↦ 1) L₁ (fun _ ↦ 1) 1 (liquidExt 1 2 (by norm_num) u₁Star) 2).trans
      (le_abs_self _)
  exact (htilde_lt.trans (by norm_num : (1 / 100 : ℝ) < 3 / 80)).trans_le hdiff_ge

end StefanJoule
end Papers.arxiv_2311_03165

end
