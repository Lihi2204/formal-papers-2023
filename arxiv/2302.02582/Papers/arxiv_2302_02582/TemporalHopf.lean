module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import Papers.arxiv_2302_02582.TemporalEquilibria

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Hopf Bifurcation Analysis of the Dimensionless Temporal Prey–Predator Model (§2.2.3)

This module formalizes §2.2.3 (`main.tex`, lines 307–325) of Subrata Dey, S Ghorai, and Malay
Banerjee, *Analytical detection of stationary and dynamic patterns in a prey-predator model with
reproductive Allee effect in prey growth* (`arXiv:2302.02582v1`):
1. Implicit zero-trace threshold characterizations `coexistenceTrace_eq_zero_iff_hopfThresholdExpr`
   and `equilibriumJacobian_trace_eq_zero_iff` for both the printed Jacobian `coexistenceJacobian`
   and the exact Jacobian `equilibriumJacobian`.
2. Purely imaginary conjugate eigenvalues `± i √det` under `trace = 0` and `C1` (`0 < det`) via
   `planar_charpoly_roots_of_trace_zero_det_pos`.
3. Smooth implicit-function continuation of the interior coexistence equilibrium branch
   `(u_*(σ), v_*(σ))` near any point with `0 < det J(E_*)`
   (`exists_interiorEquilibrium_curve_at_det_pos`).
4. Local stability transition under `C2` (`deriv trace σ_H < 0`) for both `coexistenceJacobian`
   (`hopf_stability_above_threshold`) and full nonlinear stability exchange for
   `equilibriumJacobian` (`hopf_true_stability_exchange`).
5. Explicit positive rational witnesses satisfying all Hopf non-hyperbolicity and transversality
   conditions simultaneously (`hopf_conditions_rational_witness` and
   `hopf_true_trace_rational_witness`).

## Main declarations

* `coexistenceTrace_eq_zero_iff_hopfThresholdExpr`, `equilibriumJacobian_trace_eq_zero_iff`,
  `planar_charpoly_roots_of_trace_zero_det_pos`, `exists_interiorEquilibrium_curve_at_det_pos`,
  `hopf_stability_above_threshold`, `hopf_true_stability_exchange`,
  `hopf_conditions_rational_witness`, `hopf_true_trace_rational_witness`.
-/

public section

open Filter Matrix Metric Polynomial Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### Private Smoothness & Calculus Helpers -/

private lemma contDiffAt_axialRoot₂ {σ η : ℝ} (hη : 0 < η) (h4 : 4 * η < σ) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun s ↦ axialRoot₂ s η) σ := by
  have hσ_pos : 0 < σ := by linarith
  have hdisc : 0 < σ ^ 2 - 4 * σ * η := by nlinarith
  have h2σ : 2 * σ ≠ 0 := by positivity
  have : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun s ↦ (s - Real.sqrt (s ^ 2 - 4 * s * η)) / (2 * s)) σ := by
    fun_prop (disch := first | exact hdisc.ne' | exact h2σ)
  simpa only [axialRoot₂_def] using this

private lemma deriv_interiorCubic_eq (α β γ σ η u : ℝ) :
    deriv (interiorCubic α β γ σ η) u =
      3 * (σ * γ * β) * u ^ 2 - 2 * (σ * γ * β) * u + (β * η * γ + γ - 1) := by
  have hd : HasDerivAt (interiorCubic α β γ σ η)
      ((σ * γ * β) * (3 * u ^ (3 - 1)) - (σ * γ * β) * (2 * u ^ (2 - 1)) +
        (β * η * γ + γ - 1) * 1 - 0) u := by
    rw [interiorCubic_def]
    exact ((((hasDerivAt_pow 3 u).const_mul (σ * γ * β)).fun_sub
      ((hasDerivAt_pow 2 u).const_mul (σ * γ * β))).fun_add
      ((hasDerivAt_id u).const_mul (β * η * γ + γ - 1))).fun_sub (hasDerivAt_const u α)
  rw [hd.deriv]; ring

private lemma exists_sign_crossing_of_deriv_neg {T D : ℝ → ℝ} {σ₀ δ : ℝ} (hδ : 0 < δ)
    (hT_diff : DifferentiableAt ℝ T σ₀) (hT0 : T σ₀ = 0) (hdT : deriv T σ₀ < 0)
    (hD_cont : ContinuousAt D σ₀) (hD0 : 0 < D σ₀) :
    ∃ δ₁ ∈ Ioo 0 δ,
      (∀ σ ∈ Ioo (σ₀ - δ₁) σ₀, 0 < T σ ∧ 0 < D σ) ∧
      (∀ σ ∈ Ioo σ₀ (σ₀ + δ₁), T σ < 0 ∧ 0 < D σ) := by
  have hd_neg : ∀ᶠ σ in 𝓝 σ₀, dslope T σ₀ σ < 0 :=
    (continuousAt_dslope_same.mpr hT_diff).eventually
      ((isOpen_lt continuous_id continuous_const).mem_nhds (by rwa [dslope_same]))
  have hD_pos : ∀ᶠ σ in 𝓝 σ₀, 0 < D σ :=
    hD_cont.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hD0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hd_neg hD_pos)
  set δ₁ := min (δ / 2) r
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ) hr
  have hδ₁_r : δ₁ ≤ r := min_le_right _ _
  refine ⟨δ₁, ⟨hδ₁_pos, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩, ?_, ?_⟩
  · intro σ hσ
    have hmem_b : σ ∈ Metric.ball σ₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hσ.1, hδ₁_r], by linarith [hσ.2, hr]⟩
    obtain ⟨hsl, hDp⟩ := hball hmem_b
    change dslope T σ₀ σ < 0 at hsl
    change 0 < D σ at hDp
    rw [dslope_of_ne T hσ.2.ne, slope_def_field, hT0, sub_zero, div_neg_iff] at hsl
    rcases hsl with ⟨hpos, _⟩ | ⟨_, hpos⟩
    · exact ⟨hpos, hDp⟩
    · exact absurd hpos (by linarith [hσ.2])
  · intro σ hσ
    have hmem_b : σ ∈ Metric.ball σ₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hσ.1, hr], by linarith [hσ.2, hδ₁_r]⟩
    obtain ⟨hsl, hDp⟩ := hball hmem_b
    change dslope T σ₀ σ < 0 at hsl
    change 0 < D σ at hDp
    rw [dslope_of_ne T hσ.1.ne', slope_def_field, hT0, sub_zero, div_neg_iff] at hsl
    rcases hsl with ⟨_, hneg⟩ | ⟨hneg, _⟩
    · exact absurd hneg (by linarith [hσ.1])
    · exact ⟨hneg, hDp⟩

/-! ### 1. Hopf Bifurcation -/

/-- At any interior equilibrium `(u_*, v_*)` (`α, β, γ > 0`, `u_* ≠ 1 / 2`),
`coexistenceTrace σ α β u_* v_* = 0` holds if and only if
`σ = hopfThresholdExpr α β γ u_* v_*`. -/
theorem coexistenceTrace_eq_zero_iff_hopfThresholdExpr {σ η α β γ uStar vStar : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hu_half : uStar ≠ 1 / 2) :
    coexistenceTrace σ α β uStar vStar = 0 ↔ σ = hopfThresholdExpr α β γ uStar vStar := by
  have hden_eq := interior_denom_eq_mul hα.le hβ.le hE
  obtain ⟨hu, _, _⟩ := (isInteriorEquilibrium_iff σ η α β γ (uStar, vStar)).mp hE
  have hD : β * vStar + α + uStar = γ * uStar := by linarith
  have h2u : 2 * uStar - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu_half (by linarith))
  have hgu : γ * uStar ≠ 0 := mul_ne_zero hγ.ne' hu.ne'
  have hden_h : γ ^ 2 * uStar ^ 3 * (2 * uStar - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hγ.ne') (pow_ne_zero 3 hu.ne')) h2u
  rw [coexistenceTrace_apply, coexistenceJacA10_apply, coexistenceJacB01_apply,
    hopfThresholdExpr_apply, hD, eq_div_iff hden_h]
  have hnum : 1 - β * (γ * uStar) = 1 - vStar * β ^ 2 - (α + uStar) * β := by rw [← hD]; ring
  have hmul : (-uStar * (2 * uStar - 1) * σ + vStar / (γ * uStar) ^ 2 +
      -(β * vStar / (γ * uStar)) = 0) ↔
      (-uStar * (2 * uStar - 1) * σ + vStar / (γ * uStar) ^ 2 +
        -(β * vStar / (γ * uStar))) * (γ * uStar) ^ 2 = 0 :=
    ⟨fun h ↦ by rw [h, zero_mul], fun h ↦ (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hgu)⟩
  rw [hmul, show (-uStar * (2 * uStar - 1) * σ + vStar / (γ * uStar) ^ 2 +
      -(β * vStar / (γ * uStar))) * (γ * uStar) ^ 2 =
      -σ * (γ ^ 2 * uStar ^ 3 * (2 * uStar - 1)) + vStar * (1 - β * (γ * uStar)) by
      field_simp [hgu]; ring, hnum]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact zero-trace threshold for the true Jacobian `equilibriumJacobian` at any interior
coexistence equilibrium `(u_*, v_*)` (`u_* ≠ 1 / 2`). -/
theorem equilibriumJacobian_trace_eq_zero_iff {σ η α β γ uStar vStar : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hu_half : uStar ≠ 1 / 2) :
    (equilibriumJacobian σ η α β γ uStar vStar).trace = 0 ↔
      σ = (uStar - vStar * β ^ 2 - (α + uStar) * β) * vStar /
        (γ ^ 2 * uStar ^ 3 * (2 * uStar - 1)) := by
  have hden_eq := interior_denom_eq_mul hα.le hβ.le hE
  obtain ⟨hu, _, _⟩ := (isInteriorEquilibrium_iff σ η α β γ (uStar, vStar)).mp hE
  have hD : β * vStar + α + uStar = γ * uStar := by linarith
  have h2u : 2 * uStar - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu_half (by linarith))
  have hgu : γ * uStar ≠ 0 := mul_ne_zero hγ.ne' hu.ne'
  have hden_h : γ ^ 2 * uStar ^ 3 * (2 * uStar - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hγ.ne') (pow_ne_zero 3 hu.ne')) h2u
  rw [equilibriumJacobian_coexistence_rel hα hβ hE, Matrix.trace_fin_two, coexistenceJacobian_def,
    eq_div_iff hden_h]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
    coexistenceJacA10_apply, coexistenceJacB01_apply, hD]
  have hnum : uStar - β * (γ * uStar) = uStar - vStar * β ^ 2 - (α + uStar) * β := by
    rw [← hD]; ring
  set lhs := -uStar * (2 * uStar - 1) * σ + vStar / (γ * uStar) ^ 2 -
    (1 - uStar) * vStar / (γ * uStar) ^ 2 + -(β * vStar / (γ * uStar))
  have hmul : (lhs = 0) ↔ lhs * (γ * uStar) ^ 2 = 0 :=
    ⟨fun h ↦ by rw [h, zero_mul], fun h ↦ (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hgu)⟩
  rw [hmul, show lhs * (γ * uStar) ^ 2 =
      -σ * (γ ^ 2 * uStar ^ 3 * (2 * uStar - 1)) + vStar * (uStar - β * (γ * uStar)) by
      dsimp [lhs]; field_simp [hgu]; ring, hnum]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any `2 × 2` real matrix with `trace = 0` and `0 < det` has purely imaginary nonzero conjugate
eigenvalues `± i √det`. -/
theorem planar_charpoly_roots_of_trace_zero_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) (hdet : 0 < M.det) (μ : ℂ) :
    (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = Complex.I * Real.sqrt M.det ∨ μ = -Complex.I * Real.sqrt M.det := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  rw [Matrix.trace_fin_two] at htr; rw [Matrix.det_fin_two] at hdet ⊢
  have hsq : ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℝ) : ℂ) =
      -((Complex.I * Real.sqrt (M 0 0 * M 1 1 - M 0 1 * M 1 0)) ^ 2) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul, neg_neg, ← Complex.ofReal_pow, Real.sq_sqrt hdet.le]
  rw [htr, Complex.ofReal_zero, zero_mul, sub_zero, hsq]
  set z₀ : ℂ := Complex.I * Real.sqrt (M 0 0 * M 1 1 - M 0 1 * M 1 0)
  rw [show μ ^ 2 + -z₀ ^ 2 = (μ - z₀) * (μ + z₀) by ring, mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg, neg_mul]

/-- Smooth implicit continuation of an interior coexistence equilibrium `(u_*(σ), v_*(σ))` near any
parameter `σ₀` with `0 < (equilibriumJacobian σ₀ η α β γ u₀ v₀).det`. -/
theorem exists_interiorEquilibrium_curve_at_det_pos {σ₀ η α β γ u₀ v₀ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hη : 0 < η)
    (hE : IsInteriorEquilibrium σ₀ η α β γ (u₀, v₀))
    (hdet : 0 < (equilibriumJacobian σ₀ η α β γ u₀ v₀).det) :
    0 < deriv (interiorCubic α β γ σ₀ η) u₀ ∧
      ∃ δ > (0 : ℝ), ∃ uCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) uCurve (Ioo (σ₀ - δ) (σ₀ + δ)) ∧ uCurve σ₀ = u₀ ∧
        deriv uCurve σ₀ = -γ * β * u₀ ^ 2 * (u₀ - 1) / deriv (interiorCubic α β γ σ₀ η) u₀ ∧
        0 < deriv uCurve σ₀ ∧
        ∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ),
          IsInteriorEquilibrium σ η α β γ
            (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ)) := by
  obtain ⟨hγ1, h4, hmax, hu_lt1, hcub0, _⟩ :=
    (isInteriorEquilibrium_iff_cubic hα hβ hγ hσ₀ hη).mp hE
  obtain ⟨hu₀, hv₀, _⟩ := (isInteriorEquilibrium_iff σ₀ η α β γ (u₀, v₀)).mp hE
  obtain ⟨_, _, _, h1_lt1, _, _⟩ := axialRoots_bounds_and_vieta hσ₀ hη h4
  have hu₀_lt1 : u₀ < 1 := hu_lt1.trans h1_lt1
  rw [equilibriumJacobian_coexistence_det_eq_deriv_cubic hα hβ hγ hE] at hdet
  have hdQ_pos : 0 < deriv (interiorCubic α β γ σ₀ η) u₀ := by
    nlinarith [show 0 < v₀ / (γ ^ 2 * u₀) by positivity]
  refine ⟨hdQ_pos, ?_⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ interiorCubic α β γ p.1 η p.2
  have hF_at : ContDiffAt ℝ (⊤ : ℕ∞ω) F (σ₀, u₀) := by
    have hF_eq : F = fun p : ℝ × ℝ ↦ p.1 * γ * β * p.2 ^ 3 - p.1 * γ * β * p.2 ^ 2 +
        (β * η * γ + γ - 1) * p.2 - α := by ext p; simp [F]
    rw [hF_eq]; exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞ω) _).contDiffAt
  have hval_r : (fderiv ℝ F (σ₀, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      deriv (interiorCubic α β γ σ₀ η) u₀ := by
    have hd := (hasFDerivAt_timeSlice (hF_at.differentiableAt (by simp))).hasDerivAt.deriv.symm
    change (fderiv ℝ F (σ₀, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = deriv (fun y ↦ F (σ₀, y)) u₀
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hd
  have hinv : (fderiv ℝ F (σ₀, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨Units.mk0 _ (hval_r.symm ▸ hdQ_pos.ne') • ContinuousLinearEquiv.refl ℝ ℝ,
      ContinuousLinearMap.ext_ring (by simp)⟩
  set uCurve := hF_at.implicitFunction (by simp) hinv
  have huC0 : uCurve σ₀ = u₀ := hF_at.implicitFunction_apply_self (by simp) hinv
  have huC_at : ContDiffAt ℝ (⊤ : ℕ∞ω) uCurve σ₀ :=
    hF_at.contDiffAt_implicitFunction (by simp) hinv
  have hev_cub : (fun σ ↦ interiorCubic α β γ σ η (uCurve σ)) =ᶠ[𝓝 σ₀] fun _ ↦ (0 : ℝ) :=
    (hF_at.eventually_apply_implicitFunction (by simp) hinv).mono fun σ hσ ↦ by
      dsimp [F] at hσ; rwa [hcub0] at hσ
  have hduC : deriv uCurve σ₀ =
      -γ * β * u₀ ^ 2 * (u₀ - 1) / deriv (interiorCubic α β γ σ₀ η) u₀ := by
    have hd_u : HasDerivAt uCurve (deriv uCurve σ₀) σ₀ :=
      (huC_at.differentiableAt (by simp)).hasDerivAt
    have hd_comp : HasDerivAt (fun σ ↦ interiorCubic α β γ σ η (uCurve σ))
        (γ * β * u₀ ^ 2 * (u₀ - 1) + deriv (interiorCubic α β γ σ₀ η) u₀ * deriv uCurve σ₀) σ₀ := by
      have p3 := ((hasDerivAt_id σ₀).mul_const (γ * β)).fun_mul (hd_u.fun_pow 3)
      have p2 := ((hasDerivAt_id σ₀).mul_const (γ * β)).fun_mul (hd_u.fun_pow 2)
      have p1 := hd_u.const_mul (β * η * γ + γ - 1)
      refine (((p3.fun_sub p2).fun_add p1).fun_sub (hasDerivAt_const σ₀ α)).congr_of_eventuallyEq
        (f₁ := fun σ ↦ interiorCubic α β γ σ η (uCurve σ))
        (Eventually.of_forall fun σ ↦ by simp [interiorCubic_apply, mul_assoc]) |>.congr_deriv ?_
      simp only [id_eq]; rw [huC0, deriv_interiorCubic_eq]; ring
    have h0 := hd_comp.unique ((hasDerivAt_const σ₀ (0 : ℝ)).congr_of_eventuallyEq hev_cub)
    rw [eq_div_iff hdQ_pos.ne']; linarith
  have hduC_pos : 0 < deriv uCurve σ₀ :=
    hduC ▸ div_pos (by nlinarith [mul_pos (mul_pos hγ hβ) (sq_pos_of_pos hu₀)]) hdQ_pos
  obtain ⟨U, hU_nhds, huC_on⟩ := huC_at.contDiffOn (m := (⊤ : ℕ∞)) le_top (by simp)
  have h2σ : 2 * σ₀ ≠ 0 := by positivity
  have hu1_cont : ContinuousAt (fun σ ↦ axialRoot₁ σ η) σ₀ := by
    have : ContinuousAt (fun σ ↦ (σ + Real.sqrt (σ ^ 2 - 4 * σ * η)) / (2 * σ)) σ₀ := by
      fun_prop (disch := exact h2σ)
    simpa only [axialRoot₁_def] using this
  have hu2_cont : ContinuousAt (fun σ ↦ axialRoot₂ σ η) σ₀ :=
    (contDiffAt_axialRoot₂ hη h4).continuousAt
  have hcond_ev : ∀ᶠ σ in 𝓝 σ₀, σ ∈ U ∧ 0 < σ ∧ 4 * η < σ ∧
      max (α / (γ - 1)) (axialRoot₂ σ η) < uCurve σ ∧ uCurve σ < axialRoot₁ σ η ∧
      interiorCubic α β γ σ η (uCurve σ) = 0 := by
    filter_upwards [hU_nhds, (isOpen_lt continuous_const continuous_id).mem_nhds hσ₀,
      (isOpen_lt continuous_const continuous_id).mem_nhds h4,
      (continuousAt_const.max hu2_cont).eventually_lt huC_at.continuousAt (huC0 ▸ hmax),
      huC_at.continuousAt.eventually_lt hu1_cont (huC0 ▸ hu_lt1), hev_cub]
      with σ h1 h2 h3 h4' h5 h6
    exact ⟨h1, h2, h3, h4', h5, h6⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hcond_ev
  refine ⟨δ, hδ, uCurve, huC_on.mono (fun σ hσ ↦ (hball (by rwa [Real.ball_eq_Ioo])).1),
    huC0, hduC, hduC_pos, fun σ hσ ↦ ?_⟩
  obtain ⟨_, hσ_pos, h4', hlo', hhi', hcub'⟩ := hball (by rwa [Real.ball_eq_Ioo])
  exact (isInteriorEquilibrium_iff_cubic hα hβ hγ hσ_pos hη).mpr
    ⟨hγ1, h4', hlo', hhi', hcub', rfl⟩

/-- Under `coexistenceTrace = 0`, `C1` (`0 < coexistenceDet`), and negative trace-crossing slope
(`C2`), the coexistence branch `(uCurve σ, vCurve σ)` becomes Hurwitz and nonlinearly locally
asymptotically stable for `σ > σ_H` near `σ_H`. -/
theorem hopf_stability_above_threshold {σ_H η α β γ : ℝ} {uCurve : ℝ → ℝ} {δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hσ_H : 0 < σ_H) (hη : 0 < η) (hδ : 0 < δ)
    (huC : ContDiffOn ℝ (⊤ : ℕ∞) uCurve (Ioo (σ_H - δ) (σ_H + δ)))
    (hE : ∀ σ ∈ Ioo (σ_H - δ) (σ_H + δ),
      IsInteriorEquilibrium σ η α β γ (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ)))
    (htr0 : coexistenceTrace σ_H α β (uCurve σ_H)
      (predatorEquilibriumCoord α β γ (uCurve σ_H)) = 0)
    (hdet0 : 0 < coexistenceDet σ_H α β γ (uCurve σ_H)
      (predatorEquilibriumCoord α β γ (uCurve σ_H)))
    (htrans : deriv (fun σ ↦ coexistenceTrace σ α β (uCurve σ)
      (predatorEquilibriumCoord α β γ (uCurve σ))) σ_H < 0) :
    ∃ δ₁ ∈ Ioo 0 δ,
      (∀ σ ∈ Ioo (σ_H - δ₁) σ_H,
        0 < coexistenceTrace σ α β (uCurve σ) (predatorEquilibriumCoord α β γ (uCurve σ)) ∧
        0 < coexistenceDet σ α β γ (uCurve σ) (predatorEquilibriumCoord α β γ (uCurve σ))) ∧
      (∀ σ ∈ Ioo σ_H (σ_H + δ₁),
        coexistenceTrace σ α β (uCurve σ) (predatorEquilibriumCoord α β γ (uCurve σ)) < 0 ∧
        0 < coexistenceDet σ α β γ (uCurve σ) (predatorEquilibriumCoord α β γ (uCurve σ)) ∧
        ODE.IsLocallyAsymptoticallyStable (temporalField σ η α β γ)
          (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ))) := by
  have hmem0 : σ_H ∈ Ioo (σ_H - δ) (σ_H + δ) := ⟨by linarith, by linarith⟩
  have huC_at : ContDiffAt ℝ (⊤ : ℕ∞) uCurve σ_H := huC.contDiffAt (isOpen_Ioo.mem_nhds hmem0)
  obtain ⟨hu0, hv0, _⟩ := (isInteriorEquilibrium_iff _ _ _ _ _ _).mp (hE σ_H hmem0)
  have hdn1 : β * ((γ * uCurve σ_H - α - uCurve σ_H) / β) + α + uCurve σ_H ≠ 0 := by
    have : 0 < β * predatorEquilibriumCoord α β γ (uCurve σ_H) + α + uCurve σ_H := by nlinarith
    simpa [predatorEquilibriumCoord_apply] using this.ne'
  have hdn2 : (β * ((γ * uCurve σ_H - α - uCurve σ_H) / β) + α + uCurve σ_H) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hdn1
  let T : ℝ → ℝ := fun σ ↦
    coexistenceTrace σ α β (uCurve σ) (predatorEquilibriumCoord α β γ (uCurve σ))
  let D : ℝ → ℝ := fun σ ↦
    coexistenceDet σ α β γ (uCurve σ) (predatorEquilibriumCoord α β γ (uCurve σ))
  have hT_diff : DifferentiableAt ℝ T σ_H := by
    have hu_d : DifferentiableAt ℝ uCurve σ_H := huC_at.differentiableAt (by simp)
    have hv_d : DifferentiableAt ℝ (fun σ ↦ (γ * uCurve σ - α - uCurve σ) / β) σ_H :=
      (((hu_d.const_mul γ).sub_const α).sub hu_d).div_const β
    have hD_d : DifferentiableAt ℝ
        (fun σ ↦ β * ((γ * uCurve σ - α - uCurve σ) / β) + α + uCurve σ) σ_H :=
      ((hv_d.const_mul β).add_const α).add hu_d
    have hT_eq : T = fun σ ↦ -uCurve σ * (2 * uCurve σ - 1) * σ +
        ((γ * uCurve σ - α - uCurve σ) / β) /
          (β * ((γ * uCurve σ - α - uCurve σ) / β) + α + uCurve σ) ^ 2 +
        -(β * ((γ * uCurve σ - α - uCurve σ) / β) /
          (β * ((γ * uCurve σ - α - uCurve σ) / β) + α + uCurve σ)) := by ext σ; simp [T]
    rw [hT_eq]
    exact (((hu_d.neg.mul ((hu_d.const_mul 2).sub_const 1)).mul differentiableAt_id).add
      (hv_d.div (hD_d.pow 2) hdn2)).add ((hv_d.const_mul β).div hD_d hdn1).neg
  have hD_cont : ContinuousAt D σ_H := by
    have hu_c : ContinuousAt uCurve σ_H := huC_at.continuousAt
    have hv_c : ContinuousAt (fun σ ↦ (γ * uCurve σ - α - uCurve σ) / β) σ_H :=
      (((hu_c.const_mul γ).sub continuousAt_const).sub hu_c).div_const β
    have hD_c : ContinuousAt
        (fun σ ↦ β * ((γ * uCurve σ - α - uCurve σ) / β) + α + uCurve σ) σ_H :=
      ((hv_c.const_mul β).add continuousAt_const).add hu_c
    have hD_eq : D = fun σ ↦
        (-uCurve σ * (2 * uCurve σ - 1) * σ + ((γ * uCurve σ - α - uCurve σ) / β) /
          (β * ((γ * uCurve σ - α - uCurve σ) / β) + α + uCurve σ) ^ 2) *
          (-(β * ((γ * uCurve σ - α - uCurve σ) / β) /
            (β * ((γ * uCurve σ - α - uCurve σ) / β) + α + uCurve σ))) -
        (-(uCurve σ * (α + uCurve σ) /
          (β * ((γ * uCurve σ - α - uCurve σ) / β) + α + uCurve σ) ^ 2)) *
          (γ * ((γ * uCurve σ - α - uCurve σ) / β) *
            (β * ((γ * uCurve σ - α - uCurve σ) / β) + α) /
            (β * ((γ * uCurve σ - α - uCurve σ) / β) + α + uCurve σ) ^ 2) := by
      ext σ; simp [D]
    rw [hD_eq]
    have ha10 := ((hu_c.neg.mul ((hu_c.const_mul 2).sub (continuousAt_const (y := 1)))).mul
      continuousAt_id).add (hv_c.div (hD_c.pow 2) hdn2)
    have hb01 := ((hv_c.const_mul β).div hD_c hdn1).neg
    have ha01 := ((hu_c.mul ((continuousAt_const (y := α)).add hu_c)).div (hD_c.pow 2) hdn2).neg
    have hb10 := ((hv_c.const_mul γ).mul
      ((hv_c.const_mul β).add (continuousAt_const (y := α)))).div (hD_c.pow 2) hdn2
    exact (ha10.mul hb01).sub (ha01.mul hb10)
  obtain ⟨δ₀, ⟨hδ₀_pos, hδ₀_lt⟩, hleft, hright⟩ :=
    exists_sign_crossing_of_deriv_neg (lt_min hδ hσ_H) hT_diff htr0 htrans hD_cont hdet0
  have hδ₀_δ : δ₀ < δ := hδ₀_lt.trans_le (min_le_left _ _)
  refine ⟨δ₀, ⟨hδ₀_pos, hδ₀_δ⟩, hleft, fun σ hσ ↦ ?_⟩
  obtain ⟨hTn, hDp⟩ := hright σ hσ
  refine ⟨hTn, hDp, isLocallyAsymptoticallyStable_coexistence hα hβ hγ (by linarith [hσ.1]) hη
    (hE σ ⟨by linarith [hσ.1], by linarith [hσ.2, hδ₀_δ]⟩) hTn hDp⟩

/-- Full nonlinear stability exchange across a true Hopf point `(equilibriumJacobian ...).trace = 0`
with `0 < det` and negative trace derivative: `¬ IsLyapunovStable` for `σ < σ_H` and
`IsLocallyAsymptoticallyStable` for `σ > σ_H`. -/
theorem hopf_true_stability_exchange {σ_H η α β γ : ℝ} {uCurve : ℝ → ℝ} {δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (huC : ContDiffOn ℝ (⊤ : ℕ∞) uCurve (Ioo (σ_H - δ) (σ_H + δ)))
    (hE : ∀ σ ∈ Ioo (σ_H - δ) (σ_H + δ),
      IsInteriorEquilibrium σ η α β γ (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ)))
    (htr0 : (equilibriumJacobian σ_H η α β γ (uCurve σ_H)
      (predatorEquilibriumCoord α β γ (uCurve σ_H))).trace = 0)
    (hdet0 : 0 < (equilibriumJacobian σ_H η α β γ (uCurve σ_H)
      (predatorEquilibriumCoord α β γ (uCurve σ_H))).det)
    (htrans : deriv (fun σ ↦ (equilibriumJacobian σ η α β γ (uCurve σ)
      (predatorEquilibriumCoord α β γ (uCurve σ))).trace) σ_H < 0) :
    ∃ δ₁ ∈ Ioo 0 δ,
      (∀ σ ∈ Ioo (σ_H - δ₁) σ_H,
        ¬ ODE.IsLyapunovStable (temporalField σ η α β γ)
          (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ))) ∧
      (∀ σ ∈ Ioo σ_H (σ_H + δ₁),
        ODE.IsLocallyAsymptoticallyStable (temporalField σ η α β γ)
          (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ))) := by
  have hmem0 : σ_H ∈ Ioo (σ_H - δ) (σ_H + δ) := ⟨by linarith, by linarith⟩
  have huC_at : ContDiffAt ℝ (⊤ : ℕ∞) uCurve σ_H := huC.contDiffAt (isOpen_Ioo.mem_nhds hmem0)
  obtain ⟨hu0, _, _⟩ := (isInteriorEquilibrium_iff _ _ _ _ _ _).mp (hE σ_H hmem0)
  let trF : ℝ → ℝ := fun σ ↦ (equilibriumJacobian σ η α β γ (uCurve σ)
    (predatorEquilibriumCoord α β γ (uCurve σ))).trace
  let detF : ℝ → ℝ := fun σ ↦ (equilibriumJacobian σ η α β γ (uCurve σ)
    (predatorEquilibriumCoord α β γ (uCurve σ))).det
  have htr_ev : trF =ᶠ[𝓝 σ_H] fun σ ↦
      -uCurve σ * (2 * uCurve σ - 1) * σ +
        uCurve σ * ((γ * uCurve σ - α - uCurve σ) / β) / (γ * uCurve σ) ^ 2 -
        β * ((γ * uCurve σ - α - uCurve σ) / β) / (γ * uCurve σ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem0] with σ hσ
    have hEs := hE σ hσ
    obtain ⟨hus, _, _⟩ := (isInteriorEquilibrium_iff _ _ _ _ _ _).mp hEs
    dsimp [trF]
    rw [equilibriumJacobian_coexistence_rel hα hβ hEs, Matrix.trace_fin_two,
      coexistenceJacobian_def]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, coexistenceJacA10_apply, coexistenceJacB01_apply, predatorEquilibriumCoord_apply]
    rw [show β * ((γ * uCurve σ - α - uCurve σ) / β) + α + uCurve σ = γ * uCurve σ by
      field_simp [hβ.ne']; ring]
    have hgu : γ * uCurve σ ≠ 0 := mul_ne_zero hγ.ne' hus.ne'
    field_simp [hβ.ne', hgu]; ring
  have hdet_ev : detF =ᶠ[𝓝 σ_H] fun σ ↦
      ((γ * uCurve σ - α - uCurve σ) / β) / (γ ^ 2 * uCurve σ) *
        (3 * (σ * γ * β) * uCurve σ ^ 2 - 2 * (σ * γ * β) * uCurve σ + (β * η * γ + γ - 1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem0] with σ hσ
    dsimp [detF]
    rw [equilibriumJacobian_coexistence_det_eq_deriv_cubic hα hβ hγ (hE σ hσ),
      deriv_interiorCubic_eq, predatorEquilibriumCoord_apply]
  have htr_diff : DifferentiableAt ℝ trF σ_H := by
    have hu_d : DifferentiableAt ℝ uCurve σ_H := huC_at.differentiableAt (by simp)
    have hv_d : DifferentiableAt ℝ (fun σ ↦ (γ * uCurve σ - α - uCurve σ) / β) σ_H :=
      (((hu_d.const_mul γ).sub_const α).sub hu_d).div_const β
    have hgu0 : γ * uCurve σ_H ≠ 0 := mul_ne_zero hγ.ne' hu0.ne'
    have hgu2 : (γ * uCurve σ_H) ^ 2 ≠ 0 := pow_ne_zero 2 hgu0
    have hd_rhs : DifferentiableAt ℝ (fun σ ↦ -uCurve σ * (2 * uCurve σ - 1) * σ +
        uCurve σ * ((γ * uCurve σ - α - uCurve σ) / β) / (γ * uCurve σ) ^ 2 -
        β * ((γ * uCurve σ - α - uCurve σ) / β) / (γ * uCurve σ)) σ_H :=
      (((hu_d.neg.mul ((hu_d.const_mul 2).sub_const 1)).mul differentiableAt_id).add
        ((hu_d.mul hv_d).div ((hu_d.const_mul γ).pow 2) hgu2)).sub
        ((hv_d.const_mul β).div (hu_d.const_mul γ) hgu0)
    exact (hd_rhs.hasDerivAt.congr_of_eventuallyEq htr_ev).differentiableAt
  have hdet_cont : ContinuousAt detF σ_H := by
    have hu_c : ContinuousAt uCurve σ_H := huC_at.continuousAt
    have hv_c : ContinuousAt (fun σ ↦ (γ * uCurve σ - α - uCurve σ) / β) σ_H :=
      (((hu_c.const_mul γ).sub continuousAt_const).sub hu_c).div_const β
    have hgu0 : γ ^ 2 * uCurve σ_H ≠ 0 := mul_ne_zero (pow_ne_zero 2 hγ.ne') hu0.ne'
    have hcoef_c : ContinuousAt (fun σ ↦ 3 * (σ * γ * β)) σ_H :=
      continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).mul continuousAt_const)
    have hlin_c : ContinuousAt (fun σ ↦ 2 * (σ * γ * β)) σ_H :=
      continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).mul continuousAt_const)
    have hc_rhs : ContinuousAt (fun σ ↦ ((γ * uCurve σ - α - uCurve σ) / β) /
        (γ ^ 2 * uCurve σ) * (3 * (σ * γ * β) * uCurve σ ^ 2 - 2 * (σ * γ * β) * uCurve σ +
          (β * η * γ + γ - 1))) σ_H :=
      (hv_c.div (continuousAt_const.mul hu_c) hgu0).mul
        (((hcoef_c.mul (hu_c.pow 2)).sub (hlin_c.mul hu_c)).add continuousAt_const)
    exact hc_rhs.congr hdet_ev.symm
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, hleft, hright⟩ :=
    exists_sign_crossing_of_deriv_neg hδ htr_diff htr0 htrans hdet_cont hdet0
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · obtain ⟨htp, hDp⟩ := hleft σ hσ
    exact not_isLyapunovStable_coexistence_of_trace_pos hα.le hβ.le
      (hE σ ⟨by linarith [hσ.1, hδ₁_lt], by linarith [hσ.2, hδ]⟩) htp hDp
  · obtain ⟨htn, hDp⟩ := hright σ hσ
    exact isLocallyAsymptoticallyStable_coexistence_true hα.le hβ.le
      (hE σ ⟨by linarith [hσ.1, hδ], by linarith [hσ.2, hδ₁_lt]⟩) htn hDp

/-- Concrete positive rational witness (`α = 1/5, β = 1/5, γ = 2, η = 4/9, σ_H = 475/54`,
`(u_*, v_*) = (3/5, 2)`) satisfying `IsInteriorEquilibrium`, `σ_H = hopfThresholdExpr`,
`0 < coexistenceDet` (`= 4/9`), and negative trace derivative (`= -993/850 < 0`) simultaneously. -/
theorem hopf_conditions_rational_witness :
    let α : ℝ := 1 / 5
    let β : ℝ := 1 / 5
    let γ : ℝ := 2
    let η : ℝ := 4 / 9
    let σ_H : ℝ := 475 / 54
    let u₀ : ℝ := 3 / 5
    let v₀ : ℝ := 2
    IsInteriorEquilibrium σ_H η α β γ (u₀, v₀) ∧
      σ_H = hopfThresholdExpr α β γ u₀ v₀ ∧
      coexistenceTrace σ_H α β u₀ v₀ = 0 ∧
      coexistenceDet σ_H α β γ u₀ v₀ = 4 / 9 ∧
      ∃ δ > (0 : ℝ), ∃ uCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) uCurve (Ioo (σ_H - δ) (σ_H + δ)) ∧ uCurve σ_H = u₀ ∧
        (∀ σ ∈ Ioo (σ_H - δ) (σ_H + δ),
          IsInteriorEquilibrium σ η α β γ (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ))) ∧
        deriv (fun σ ↦ coexistenceTrace σ α β (uCurve σ)
          (predatorEquilibriumCoord α β γ (uCurve σ))) σ_H = -993 / 850 := by
  intro α β γ η σ_H u₀ v₀
  have hE : IsInteriorEquilibrium σ_H η α β γ (u₀, v₀) := by
    rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply]
    norm_num [α, β, γ, η, σ_H, u₀, v₀]
  have hhopf : σ_H = hopfThresholdExpr α β γ u₀ v₀ := by
    rw [hopfThresholdExpr_apply]; norm_num [α, β, γ, η, σ_H, u₀, v₀]
  have htr0 : coexistenceTrace σ_H α β u₀ v₀ = 0 := by
    rw [coexistenceTrace_apply, coexistenceJacA10_apply, coexistenceJacB01_apply]
    norm_num [α, β, σ_H, u₀, v₀]
  have hdet0 : coexistenceDet σ_H α β γ u₀ v₀ = 4 / 9 := by
    rw [coexistenceDet_apply, coexistenceJacA10_apply, coexistenceJacA01_apply,
      coexistenceJacB10_apply, coexistenceJacB01_apply]
    norm_num [α, β, γ, σ_H, u₀, v₀]
  have hdet_true : 0 < (equilibriumJacobian σ_H η α β γ u₀ v₀).det :=
    (by rw [hdet0]; norm_num : (0 : ℝ) < coexistenceDet σ_H α β γ u₀ v₀).trans
      (equilibriumJacobian_coexistence_det_gt (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hE)
  obtain ⟨_, δ, hδ, uCurve, huC, huC0, hduC, _, hE_curve⟩ :=
    exists_interiorEquilibrium_curve_at_det_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hE hdet_true
  refine ⟨hE, hhopf, htr0, hdet0, δ, hδ, uCurve, huC, huC0, hE_curve, ?_⟩
  have hdu_val : deriv uCurve σ_H = 162 / 2125 := by
    rw [hduC, deriv_interiorCubic_eq]; norm_num [α, β, γ, η, σ_H, u₀]
  have hmem0 : σ_H ∈ Ioo (σ_H - δ) (σ_H + δ) := ⟨by linarith, by linarith⟩
  have hu_at : HasDerivAt uCurve (162 / 2125) σ_H :=
    hdu_val ▸ ((huC.contDiffAt (isOpen_Ioo.mem_nhds hmem0)).differentiableAt (by simp)).hasDerivAt
  have hu_ne : ∀ᶠ σ in 𝓝 σ_H, uCurve σ ≠ 0 :=
    hu_at.continuousAt.eventually_ne (by rw [huC0]; norm_num [u₀])
  have heq_ev : (fun σ ↦ coexistenceTrace σ α β (uCurve σ)
      (predatorEquilibriumCoord α β γ (uCurve σ))) =ᶠ[𝓝 σ_H]
      fun σ ↦ -uCurve σ * (2 * uCurve σ - 1) * σ +
        (5 * uCurve σ - 1) / (4 * uCurve σ ^ 2) - (5 * uCurve σ - 1) / (10 * uCurve σ) := by
    filter_upwards [hu_ne] with σ hu_s
    simp only [coexistenceTrace_apply, coexistenceJacA10_apply, coexistenceJacB01_apply,
      predatorEquilibriumCoord_apply, α, β, γ]
    have hds : 1 / 5 * ((2 * uCurve σ - 1 / 5 - uCurve σ) / (1 / 5)) + 1 / 5 + uCurve σ =
        2 * uCurve σ := by ring
    rw [hds]; field_simp [hu_s]; ring
  rw [heq_ev.deriv_eq]
  have hp : HasDerivAt (fun σ ↦ -uCurve σ * (2 * uCurve σ - 1))
      (-(4 * u₀ - 1) * (162 / 2125)) σ_H :=
    (hu_at.fun_neg.fun_mul ((hu_at.const_mul 2).fun_sub (hasDerivAt_const σ_H 1))).congr_deriv
      (by simp only [huC0]; ring)
  have p1 : HasDerivAt (fun σ ↦ -uCurve σ * (2 * uCurve σ - 1) * σ)
      ((-(4 * u₀ - 1) * (162 / 2125)) * σ_H + (-u₀ * (2 * u₀ - 1)) * 1) σ_H := by
    refine (hp.fun_mul (hasDerivAt_id σ_H)).congr_deriv ?_
    simp only [id_eq, huC0]
  have p2 : HasDerivAt (fun σ ↦ (5 * uCurve σ - 1) / (4 * uCurve σ ^ 2))
      ((5 * (162 / 2125) * (4 * u₀ ^ 2) - (5 * u₀ - 1) * (8 * u₀ * (162 / 2125))) /
        (4 * u₀ ^ 2) ^ 2) σ_H := by
    have pn : HasDerivAt (fun σ ↦ 5 * uCurve σ - 1) (5 * (162 / 2125)) σ_H :=
      ((hu_at.const_mul 5).fun_sub (hasDerivAt_const σ_H 1)).congr_deriv (by ring)
    have pd : HasDerivAt (fun σ ↦ 4 * uCurve σ ^ 2) (8 * u₀ * (162 / 2125)) σ_H :=
      ((hu_at.fun_pow 2).const_mul 4).congr_deriv (by push_cast; rw [huC0]; ring)
    exact (pn.fun_div pd (by rw [huC0]; norm_num [u₀])).congr_deriv (by rw [huC0])
  have p3 : HasDerivAt (fun σ ↦ (5 * uCurve σ - 1) / (10 * uCurve σ))
      ((5 * (162 / 2125) * (10 * u₀) - (5 * u₀ - 1) * (10 * (162 / 2125))) /
        (10 * u₀) ^ 2) σ_H := by
    have pn : HasDerivAt (fun σ ↦ 5 * uCurve σ - 1) (5 * (162 / 2125)) σ_H :=
      ((hu_at.const_mul 5).fun_sub (hasDerivAt_const σ_H 1)).congr_deriv (by ring)
    exact (pn.fun_div (hu_at.const_mul 10) (by rw [huC0]; norm_num [u₀])).congr_deriv
      (by rw [huC0])
  rw [((p1.fun_add p2).fun_sub p3).deriv]; norm_num [σ_H, u₀]

/-- Concrete positive rational witness (`α = 7/100, β = 1/5, γ = 6/5, η = 5/54, σ_H = 2375/1296`,
`(u_*, v_*) = (3/5, 1/4)`) certifying a genuine Hopf bifurcation point of the true Jacobian
`equilibriumJacobian` (`trace = 0`, `det = 1525/31104 > 0`, and
`deriv trace σ_H = -4107/7625 < 0`), hence nonlinear stability transition from
`¬ IsLyapunovStable` to `IsLocallyAsymptoticallyStable`. -/
theorem hopf_true_trace_rational_witness :
    let α : ℝ := 7 / 100
    let β : ℝ := 1 / 5
    let γ : ℝ := 6 / 5
    let η : ℝ := 5 / 54
    let σ_H : ℝ := 2375 / 1296
    let u₀ : ℝ := 3 / 5
    let v₀ : ℝ := 1 / 4
    IsInteriorEquilibrium σ_H η α β γ (u₀, v₀) ∧
      (equilibriumJacobian σ_H η α β γ u₀ v₀).trace = 0 ∧
      (equilibriumJacobian σ_H η α β γ u₀ v₀).det = 1525 / 31104 ∧
      ∃ δ₁ > (0 : ℝ), ∃ uCurve : ℝ → ℝ, uCurve σ_H = u₀ ∧
        (∀ σ ∈ Ioo (σ_H - δ₁) σ_H,
          IsInteriorEquilibrium σ η α β γ (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ)) ∧
          ¬ ODE.IsLyapunovStable (temporalField σ η α β γ)
            (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ))) ∧
        (∀ σ ∈ Ioo σ_H (σ_H + δ₁),
          IsInteriorEquilibrium σ η α β γ (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ)) ∧
          ODE.IsLocallyAsymptoticallyStable (temporalField σ η α β γ)
            (uCurve σ, predatorEquilibriumCoord α β γ (uCurve σ))) := by
  intro α β γ η σ_H u₀ v₀
  have hE : IsInteriorEquilibrium σ_H η α β γ (u₀, v₀) := by
    rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply]
    norm_num [α, β, γ, η, σ_H, u₀, v₀]
  have htr0 : (equilibriumJacobian σ_H η α β γ u₀ v₀).trace = 0 := by
    rw [equilibriumJacobian_def, Matrix.trace_fin_two]; norm_num [α, β, γ, η, σ_H, u₀, v₀]
  have hdet_val : (equilibriumJacobian σ_H η α β γ u₀ v₀).det = 1525 / 31104 := by
    rw [equilibriumJacobian_def, Matrix.det_fin_two]; norm_num [α, β, γ, η, σ_H, u₀, v₀]
  obtain ⟨_, δ, hδ, uCurve, huC, huC0, hduC, _, hE_curve⟩ :=
    exists_interiorEquilibrium_curve_at_det_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hE (by rw [hdet_val]; norm_num)
  have hdu_val : deriv uCurve σ_H = 7776 / 38125 := by
    rw [hduC, deriv_interiorCubic_eq]; norm_num [α, β, γ, η, σ_H, u₀]
  have hmem0 : σ_H ∈ Ioo (σ_H - δ) (σ_H + δ) := ⟨by linarith, by linarith⟩
  have hu_at : HasDerivAt uCurve (7776 / 38125) σ_H :=
    hdu_val ▸ ((huC.contDiffAt (isOpen_Ioo.mem_nhds hmem0)).differentiableAt (by simp)).hasDerivAt
  have hv0_eq : predatorEquilibriumCoord α β γ u₀ = v₀ := by
    rw [predatorEquilibriumCoord_apply]; norm_num [α, β, γ, u₀, v₀]
  have heq_ev : (fun σ ↦ (equilibriumJacobian σ η α β γ (uCurve σ)
      (predatorEquilibriumCoord α β γ (uCurve σ))).trace) =ᶠ[𝓝 σ_H]
      fun σ ↦ -uCurve σ * (2 * uCurve σ - 1) * σ +
        19 * (20 * uCurve σ - 7) / (720 * uCurve σ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem0] with σ hσ
    have hEs := hE_curve σ hσ
    obtain ⟨hus, _, _⟩ := (isInteriorEquilibrium_iff _ _ _ _ _ _).mp hEs
    rw [equilibriumJacobian_coexistence_rel (by norm_num) (by norm_num) hEs, Matrix.trace_fin_two,
      coexistenceJacobian_def]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, coexistenceJacA10_apply, coexistenceJacB01_apply, predatorEquilibriumCoord_apply,
      α, β, γ]
    have hds : 1 / 5 * ((6 / 5 * uCurve σ - 7 / 100 - uCurve σ) / (1 / 5)) + 7 / 100 +
        uCurve σ = 6 / 5 * uCurve σ := by ring
    rw [hds]; field_simp [hus.ne']; ring
  have hd_tr : deriv (fun σ ↦ (equilibriumJacobian σ η α β γ (uCurve σ)
      (predatorEquilibriumCoord α β γ (uCurve σ))).trace) σ_H = -4107 / 7625 := by
    rw [heq_ev.deriv_eq]
    have hp : HasDerivAt (fun σ ↦ -uCurve σ * (2 * uCurve σ - 1))
        (-(4 * u₀ - 1) * (7776 / 38125)) σ_H :=
      (hu_at.fun_neg.fun_mul ((hu_at.const_mul 2).fun_sub (hasDerivAt_const σ_H 1))).congr_deriv
        (by simp only [huC0]; ring)
    have p1 : HasDerivAt (fun σ ↦ -uCurve σ * (2 * uCurve σ - 1) * σ)
        ((-(4 * u₀ - 1) * (7776 / 38125)) * σ_H + (-u₀ * (2 * u₀ - 1)) * 1) σ_H := by
      refine (hp.fun_mul (hasDerivAt_id σ_H)).congr_deriv ?_
      simp only [id_eq, huC0]
    have p2 : HasDerivAt (fun σ ↦ 19 * (20 * uCurve σ - 7) / (720 * uCurve σ))
        ((380 * (7776 / 38125) * (720 * u₀) - 19 * (20 * u₀ - 7) * (720 * (7776 / 38125))) /
          (720 * u₀) ^ 2) σ_H := by
      have pn : HasDerivAt (fun σ ↦ 19 * (20 * uCurve σ - 7)) (380 * (7776 / 38125)) σ_H :=
        (((hu_at.const_mul 20).fun_sub (hasDerivAt_const σ_H 7)).const_mul 19).congr_deriv (by ring)
      exact (pn.fun_div (hu_at.const_mul 720) (by rw [huC0]; norm_num [u₀])).congr_deriv
        (by rw [huC0])
    rw [(p1.fun_add p2).deriv]; norm_num [σ_H, u₀]
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, hleft, hright⟩ :=
    hopf_true_stability_exchange (by norm_num) (by norm_num) (by norm_num) hδ huC hE_curve
      (by rwa [huC0, hv0_eq]) (by rw [huC0, hv0_eq, hdet_val]; norm_num) (by rw [hd_tr]; norm_num)
  refine ⟨hE, htr0, hdet_val, δ₁, hδ₁_pos, uCurve, huC0, ?_, ?_⟩
  · intro σ hσ
    exact ⟨hE_curve σ ⟨by linarith [hσ.1, hδ₁_lt], by linarith [hσ.2, hδ]⟩, hleft σ hσ⟩
  · intro σ hσ
    exact ⟨hE_curve σ ⟨by linarith [hσ.1, hδ], by linarith [hσ.2, hδ₁_lt]⟩, hright σ hσ⟩

end Papers.arxiv_2302_02582
