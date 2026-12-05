module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, James Jackaman, Davide
   Murari, Brynjulf Owren, "Predictions Based on Pixel Data: Insights from PDEs and Finite
   Differences", arXiv:2305.00723, https://arxiv.org/abs/2305.00723. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00723.PeriodicHatFubini

/-!
# Doubly Periodic `Q₁` Crank–Nicolson Finite Element Schemes

Weak Crank–Nicolson finite element schemes and discrete conservation / dissipation laws in
Appendix A of Celledoni, Jackaman, Murari, and Owren (`arXiv:2305.00723`):
mass and `L²`/momentum conservation for linear advection, sharp
`2 δt α` discrete heat dissipation and energy monotonicity, repaired
Fisher Crank–Nicolson weak residual, and a non-vacuity witness for
linear advection (`exists_nontrivial_q1_advection_step`). Concrete heat/Fisher witnesses,
discrepancy counterexamples, and initial-condition periodicity live in
`Papers.arxiv_2305_00723.PeriodicQ1FEMExamples`.
-/

public section

namespace Papers.arxiv_2305_00723

open scoped Matrix.Norms.Frobenius

/-! ### Appendix A: Weak Crank–Nicolson Schemes and Conservation / Dissipation Theorems -/

/-- Discrete Crank–Nicolson `Q₁` bilinear form for linear advection
`\partial_t u = b \cdot \nabla u` on `Ω = [0, 1]²`. -/
noncomputable def advectionCNResidual {p : ℕ}
    (b : ℝ × ℝ) (δt : ℝ) (U₀ U₁ : Matrix (Fin p) (Fin p) ℝ)
    (φ : ℝ → ℝ → ℝ) : ℝ :=
  let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
  squareIntegral fun x y ↦
    ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt +
      b.1 * periodicQ1GradX U_half x y + b.2 * periodicQ1GradY U_half x y) * φ x y

/-- Unfolding lemma for `advectionCNResidual`. -/
theorem advectionCNResidual_def {p : ℕ}
    (b : ℝ × ℝ) (δt : ℝ) (U₀ U₁ : Matrix (Fin p) (Fin p) ℝ)
    (φ : ℝ → ℝ → ℝ) :
    advectionCNResidual b δt U₀ U₁ φ =
      let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
      squareIntegral fun x y ↦
        ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt +
          b.1 * periodicQ1GradX U_half x y + b.2 * periodicQ1GradY U_half x y) * φ x y := by
  unfold advectionCNResidual; rfl

/-- Discrete Crank–Nicolson `Q₁` weak bilinear form for the heat equation
`\partial_t u = \alpha \Delta u` on `Ω = [0, 1]²`. -/
noncomputable def heatCNWeakResidual {p : ℕ}
    (α δt : ℝ) (U₀ U₁ V : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
  squareIntegral fun x y ↦
    ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval V x y +
      α * (periodicQ1GradX U_half x y * periodicQ1GradX V x y +
        periodicQ1GradY U_half x y * periodicQ1GradY V x y)

/-- Unfolding lemma for `heatCNWeakResidual`. -/
theorem heatCNWeakResidual_def {p : ℕ}
    (α δt : ℝ) (U₀ U₁ V : Matrix (Fin p) (Fin p) ℝ) :
    heatCNWeakResidual α δt U₀ U₁ V =
      let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
      squareIntegral fun x y ↦
        ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval V x y +
          α * (periodicQ1GradX U_half x y * periodicQ1GradX V x y +
            periodicQ1GradY U_half x y * periodicQ1GradY V x y) := by
  unfold heatCNWeakResidual; rfl

/-- Discrete Crank–Nicolson `Q₁` weak residual for the Fisher reaction–diffusion equation
`\partial_t u = \alpha \Delta u + u (1 - u)` on `Ω = [0, 1]²` (,
line 702 repaired with `-(U_{1/2} - (1/3)(U₁² + U₁ U₀ + U₀²))`). -/
noncomputable def fisherCNWeakResidual {p : ℕ}
    (α δt : ℝ) (U₀ U₁ V : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
  squareIntegral fun x y ↦
    ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval V x y +
      α * (periodicQ1GradX U_half x y * periodicQ1GradX V x y +
        periodicQ1GradY U_half x y * periodicQ1GradY V x y) -
      (periodicQ1Eval U_half x y -
        (1 / 3 : ℝ) * ((periodicQ1Eval U₁ x y) ^ 2 +
          periodicQ1Eval U₁ x y * periodicQ1Eval U₀ x y +
          (periodicQ1Eval U₀ x y) ^ 2)) * periodicQ1Eval V x y

/-- Unfolding lemma for `fisherCNWeakResidual`. -/
theorem fisherCNWeakResidual_def {p : ℕ}
    (α δt : ℝ) (U₀ U₁ V : Matrix (Fin p) (Fin p) ℝ) :
    fisherCNWeakResidual α δt U₀ U₁ V =
      let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
      squareIntegral fun x y ↦
        ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval V x y +
          α * (periodicQ1GradX U_half x y * periodicQ1GradX V x y +
            periodicQ1GradY U_half x y * periodicQ1GradY V x y) -
          (periodicQ1Eval U_half x y -
            (1 / 3 : ℝ) * ((periodicQ1Eval U₁ x y) ^ 2 +
              periodicQ1Eval U₁ x y * periodicQ1Eval U₀ x y +
              (periodicQ1Eval U₀ x y) ^ 2)) * periodicQ1Eval V x y := by
  unfold fisherCNWeakResidual; rfl

private lemma advectionCNResidual_q1_split {p : ℕ} (hp : 2 ≤ p)
    (b : ℝ × ℝ) (δt : ℝ) (U₀ U₁ : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin p) ℝ) :
    let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
    advectionCNResidual b δt U₀ U₁ (periodicQ1Eval W) =
      squareIntegral (fun x y ↦
        ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval W x y) +
      b.1 * squareIntegral (fun x y ↦ periodicQ1GradX U_half x y * periodicQ1Eval W x y) +
      b.2 * squareIntegral (fun x y ↦ periodicQ1GradY U_half x y * periodicQ1Eval W x y) := by
  intro U_half
  have hcont₀ := periodicQ1Eval_continuous hp U₀
  have hcont₁ := periodicQ1Eval_continuous hp U₁
  have hcontW := periodicQ1Eval_continuous hp W
  have hfx_cont (i i' : Fin p) :
      IntervalIntegrable (fun x ↦ periodicHat1D p i x * periodicHat1D p i' x)
        MeasureTheory.volume 0 1 :=
    ((periodicHat1D_continuous hp i).mul (periodicHat1D_continuous hp i')).intervalIntegrable 0 1
  have hfx_dx (i i' : Fin p) :
      IntervalIntegrable (fun x ↦ periodicHatDeriv1D p i x * periodicHat1D p i' x)
        MeasureTheory.volume 0 1 :=
    (intervalIntegrable_periodicHatDeriv1D hp i).mul_continuousOn
      (periodicHat1D_continuous hp i').continuousOn
  have hfy_dy (j j' : Fin p) :
      IntervalIntegrable (fun y ↦ periodicHatDeriv1D p j y * periodicHat1D p j' y)
        MeasureTheory.volume 0 1 :=
    (intervalIntegrable_periodicHatDeriv1D hp j).mul_continuousOn
      (periodicHat1D_continuous hp j').continuousOn
  have hy1 (x : ℝ) :
      IntervalIntegrable (fun y ↦
        ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval W x y)
        MeasureTheory.volume 0 1 :=
    ((((hcont₁.sub hcont₀).div_const δt).mul hcontW).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hy2 (x : ℝ) :
      IntervalIntegrable (fun y ↦ b.1 * (periodicQ1GradX U_half x y * periodicQ1Eval W x y))
        MeasureTheory.volume 0 1 := by
    simp only [periodicQ1GradX_def, periodicQ1Eval_def]
    exact (intervalIntegrable_q1_product_y U_half W (periodicHatDeriv1D p) (periodicHat1D p)
      (periodicHat1D p) (periodicHat1D p) hfx_cont x).const_mul _
  have hy3 (x : ℝ) :
      IntervalIntegrable (fun y ↦ b.2 * (periodicQ1GradY U_half x y * periodicQ1Eval W x y))
        MeasureTheory.volume 0 1 := by
    simp only [periodicQ1GradY_def, periodicQ1Eval_def]
    exact (intervalIntegrable_q1_product_y U_half W (periodicHat1D p) (periodicHat1D p)
      (periodicHatDeriv1D p) (periodicHat1D p) hfy_dy x).const_mul _
  have hx1 :
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1,
        ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval W x y)
        MeasureTheory.volume 0 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hcont₁.sub hcont₀).div_const δt).mul hcontW) 0 1).intervalIntegrable 0 1
  have hx2 :
      IntervalIntegrable (fun x ↦
        ∫ y in (0 : ℝ)..1, b.1 * (periodicQ1GradX U_half x y * periodicQ1Eval W x y))
        MeasureTheory.volume 0 1 := by
    simp_rw [intervalIntegral.integral_const_mul]; simp only [periodicQ1GradX_def,
      periodicQ1Eval_def]
    exact (intervalIntegrable_q1_product_x U_half W (periodicHatDeriv1D p) (periodicHat1D p)
      (periodicHat1D p) (periodicHat1D p) hfx_dx hfx_cont).const_mul _
  have hx3 :
      IntervalIntegrable (fun x ↦
        ∫ y in (0 : ℝ)..1, b.2 * (periodicQ1GradY U_half x y * periodicQ1Eval W x y))
        MeasureTheory.volume 0 1 := by
    simp_rw [intervalIntegral.integral_const_mul]; simp only [periodicQ1GradY_def,
      periodicQ1Eval_def]
    exact (intervalIntegrable_q1_product_x U_half W (periodicHat1D p) (periodicHat1D p)
      (periodicHatDeriv1D p) (periodicHat1D p) hfx_cont hfy_dy).const_mul _
  have hrew :
      advectionCNResidual b δt U₀ U₁ (periodicQ1Eval W) =
        squareIntegral (fun x y ↦
          (((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval W x y +
            b.1 * (periodicQ1GradX U_half x y * periodicQ1Eval W x y)) +
          b.2 * (periodicQ1GradY U_half x y * periodicQ1Eval W x y)) := by
    dsimp only [advectionCNResidual]; congr 1; ext x y; ring
  rw [hrew,
    squareIntegral_add_of_integrable (fun x ↦ (hy1 x).add (hy2 x)) hy3
      (by simp_rw [fun x ↦ intervalIntegral.integral_add (hy1 x) (hy2 x)]; exact hx1.add hx2) hx3,
    squareIntegral_add_of_integrable hy1 hy2 hx1 hx2,
    squareIntegral_const_mul, squareIntegral_const_mul]

/-- **Discrete mass conservation (, line 625)**: for `2 ≤ p` and `δt ≠ 0`,
any doubly periodic `Q₁` Crank–Nicolson linear advection step satisfies
`∫_Ω U₁ dx dy = ∫_Ω U₀ dx dy` (obtained by testing with `φ ≡ 1`). -/
theorem q1_crank_nicolson_advection_mass_conserved {p : ℕ} (hp : 2 ≤ p)
    (b : ℝ × ℝ) {δt : ℝ} (hδt : δt ≠ 0) (U₀ U₁ : Matrix (Fin p) (Fin p) ℝ)
    (hweak : advectionCNResidual b δt U₀ U₁ (fun _ _ ↦ 1) = 0) :
    squareIntegral (periodicQ1Eval U₁) = squareIntegral (periodicQ1Eval U₀) := by
  let U_one : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
  have hone_eval : (fun x y ↦ (1 : ℝ)) = periodicQ1Eval U_one := by
    ext x y; exact (periodicQ1Eval_const_one hp x y).symm
  rw [hone_eval, advectionCNResidual_q1_split hp b δt U₀ U₁ U_one, ← hone_eval] at hweak
  simp only [mul_one] at hweak
  let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
  have hstep :
      squareIntegral (fun x y ↦ (periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) =
        (squareIntegral (periodicQ1Eval U₁) - squareIntegral (periodicQ1Eval U₀)) / δt := by
    have hrew' :
        (fun x y ↦ (periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) =
          fun x y ↦ δt⁻¹ * (periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) := by ext x y; ring
    rw [hrew', squareIntegral_const_mul,
      squareIntegral_sub_of_continuous (periodicQ1Eval_continuous hp U₁)
        (periodicQ1Eval_continuous hp U₀), div_eq_inv_mul]
  rw [hstep, squareIntegral_periodicQ1GradX_eq_zero hp U_half,
    squareIntegral_periodicQ1GradY_eq_zero hp U_half] at hweak
  simp only [mul_zero, add_zero] at hweak
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hweak).resolve_right hδt)

private lemma squareIntegral_time_diff_mul_half {p : ℕ} (hp : 2 ≤ p) {δt : ℝ} (hδt : δt ≠ 0)
    (U₀ U₁ : Matrix (Fin p) (Fin p) ℝ) :
    squareIntegral (fun x y ↦
      ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) *
        periodicQ1Eval ((1 / 2 : ℝ) • (U₀ + U₁)) x y) =
    (squareIntegral (fun x y ↦ (periodicQ1Eval U₁ x y) ^ 2) -
      squareIntegral (fun x y ↦ (periodicQ1Eval U₀ x y) ^ 2)) / (2 * δt) := by
  have hcont₀ : Continuous (Function.uncurry fun x y ↦ (periodicQ1Eval U₀ x y) ^ 2) :=
    (periodicQ1Eval_continuous hp U₀).pow 2
  have hcont₁ : Continuous (Function.uncurry fun x y ↦ (periodicQ1Eval U₁ x y) ^ 2) :=
    (periodicQ1Eval_continuous hp U₁).pow 2
  have hpt (x y : ℝ) :
      ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) *
        periodicQ1Eval ((1 / 2 : ℝ) • (U₀ + U₁)) x y =
        (2 * δt)⁻¹ * ((periodicQ1Eval U₁ x y) ^ 2 - (periodicQ1Eval U₀ x y) ^ 2) := by
    rw [periodicQ1Eval_half_apply]; field_simp [hδt]; ring
  simp_rw [hpt]
  rw [squareIntegral_const_mul, squareIntegral_sub_of_continuous hcont₁ hcont₀, div_eq_inv_mul]

/-- **Discrete `L²` / momentum conservation (, line 629)**: for `2 ≤ p`
and `δt ≠ 0`, testing the doubly periodic `Q₁` Crank–Nicolson linear advection scheme with
`φ = U_{1/2}` yields `∫_Ω U₁² dx dy = ∫_Ω U₀² dx dy`. -/
theorem q1_crank_nicolson_advection_energy_conserved {p : ℕ} (hp : 2 ≤ p)
    (b : ℝ × ℝ) {δt : ℝ} (hδt : δt ≠ 0) (U₀ U₁ : Matrix (Fin p) (Fin p) ℝ)
    (hweak : advectionCNResidual b δt U₀ U₁ (periodicQ1Eval ((1 / 2 : ℝ) • (U₀ + U₁))) = 0) :
    squareIntegral (fun x y ↦ (periodicQ1Eval U₁ x y) ^ 2) =
      squareIntegral (fun x y ↦ (periodicQ1Eval U₀ x y) ^ 2) := by
  let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
  rw [advectionCNResidual_q1_split hp b δt U₀ U₁ U_half,
    squareIntegral_time_diff_mul_half hp hδt U₀ U₁,
    squareIntegral_periodicQ1GradX_mul_self_eq_zero hp U_half,
    squareIntegral_periodicQ1GradY_mul_self_eq_zero hp U_half] at hweak
  simp only [mul_zero, add_zero] at hweak
  have h2dt : 2 * δt ≠ 0 := mul_ne_zero (by norm_num) hδt
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hweak).resolve_right h2dt)

/-- **Sharp discrete heat dissipation identity (, line 667 repaired)**:
for `2 ≤ p` and `δt ≠ 0`, testing the doubly periodic `Q₁` Crank–Nicolson heat scheme with
`V = U_{1/2}` yields
`∫_Ω U₁² dx dy = ∫_Ω U₀² dx dy - 2 δt α ∫_Ω (‖∇ U_{1/2}‖²) dx dy`. -/
theorem q1_crank_nicolson_heat_dissipation {p : ℕ} (hp : 2 ≤ p)
    (α : ℝ) {δt : ℝ} (hδt : δt ≠ 0) (U₀ U₁ : Matrix (Fin p) (Fin p) ℝ)
    (hweak : heatCNWeakResidual α δt U₀ U₁ ((1 / 2 : ℝ) • (U₀ + U₁)) = 0) :
    squareIntegral (fun x y ↦ (periodicQ1Eval U₁ x y) ^ 2) =
      squareIntegral (fun x y ↦ (periodicQ1Eval U₀ x y) ^ 2) -
        2 * δt * α *
          squareIntegral (fun x y ↦
            (periodicQ1GradX ((1 / 2 : ℝ) • (U₀ + U₁)) x y) ^ 2 +
              (periodicQ1GradY ((1 / 2 : ℝ) • (U₀ + U₁)) x y) ^ 2) := by
  let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
  have hfx_cont (i i' : Fin p) :
      IntervalIntegrable (fun x ↦ periodicHat1D p i x * periodicHat1D p i' x)
        MeasureTheory.volume 0 1 :=
    ((periodicHat1D_continuous hp i).mul (periodicHat1D_continuous hp i')).intervalIntegrable 0 1
  have hy1 (x : ℝ) :
      IntervalIntegrable (fun y ↦
        ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval U_half x y)
        MeasureTheory.volume 0 1 :=
    ((((periodicQ1Eval_continuous hp U₁).sub (periodicQ1Eval_continuous hp U₀)).div_const δt).mul
      (periodicQ1Eval_continuous hp U_half) |>.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hy_gx (x : ℝ) :
      IntervalIntegrable (fun y ↦ (periodicQ1GradX U_half x y) ^ 2) MeasureTheory.volume 0 1 := by
    simp only [sq, periodicQ1GradX_def]
    exact intervalIntegrable_q1_product_y U_half U_half
      (periodicHatDeriv1D p) (periodicHatDeriv1D p)
      (periodicHat1D p) (periodicHat1D p) hfx_cont x
  have hy_gy (x : ℝ) :
      IntervalIntegrable (fun y ↦ (periodicQ1GradY U_half x y) ^ 2) MeasureTheory.volume 0 1 := by
    simp only [sq, periodicQ1GradY_def]
    exact intervalIntegrable_q1_product_y U_half U_half
      (periodicHat1D p) (periodicHat1D p)
      (periodicHatDeriv1D p) (periodicHatDeriv1D p)
      (intervalIntegrable_periodicHatDeriv1D_mul hp) x
  have hx1 :
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1,
        ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval U_half x y)
        MeasureTheory.volume 0 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((((periodicQ1Eval_continuous hp U₁).sub (periodicQ1Eval_continuous hp U₀)).div_const δt).mul
        (periodicQ1Eval_continuous hp U_half)) 0 1).intervalIntegrable 0 1
  have hx_gx :
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, (periodicQ1GradX U_half x y) ^ 2)
        MeasureTheory.volume 0 1 := by
    simp only [sq, periodicQ1GradX_def]
    exact intervalIntegrable_q1_product_x U_half U_half
      (periodicHatDeriv1D p) (periodicHatDeriv1D p)
      (periodicHat1D p) (periodicHat1D p)
      (intervalIntegrable_periodicHatDeriv1D_mul hp) hfx_cont
  have hx_gy :
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, (periodicQ1GradY U_half x y) ^ 2)
        MeasureTheory.volume 0 1 := by
    simp only [sq, periodicQ1GradY_def]
    exact intervalIntegrable_q1_product_x U_half U_half
      (periodicHat1D p) (periodicHat1D p)
      (periodicHatDeriv1D p) (periodicHatDeriv1D p)
      hfx_cont (intervalIntegrable_periodicHatDeriv1D_mul hp)
  have hrew :
      heatCNWeakResidual α δt U₀ U₁ U_half =
        squareIntegral (fun x y ↦
          ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / δt) * periodicQ1Eval U_half x y +
            α * ((periodicQ1GradX U_half x y) ^ 2 + (periodicQ1GradY U_half x y) ^ 2)) := by
    dsimp only [heatCNWeakResidual]; congr 1; ext x y; ring
  rw [hrew,
    squareIntegral_add_of_integrable hy1 (fun x ↦ ((hy_gx x).add (hy_gy x)).const_mul _)
      hx1 (by
        simp_rw [intervalIntegral.integral_const_mul,
          fun x ↦ intervalIntegral.integral_add (hy_gx x) (hy_gy x)]
        exact (hx_gx.add hx_gy).const_mul _),
    squareIntegral_const_mul, squareIntegral_time_diff_mul_half hp hδt U₀ U₁] at hweak
  have h2dt : 2 * δt ≠ 0 := mul_ne_zero (by norm_num) hδt
  have hsub := eq_neg_of_add_eq_zero_left hweak
  rw [div_eq_iff h2dt] at hsub
  linarith

/-- **Discrete heat energy dissipation inequality (, line 674)**:
for `2 ≤ p`, `0 ≤ α`, `δt ≠ 0`, and `0 ≤ δt`, any doubly periodic `Q₁` Crank–Nicolson heat
step satisfies `∫_Ω U₁² dx dy ≤ ∫_Ω U₀² dx dy`. -/
theorem q1_crank_nicolson_heat_energy_le {p : ℕ} (hp : 2 ≤ p)
    {α δt : ℝ} (hα : 0 ≤ α) (hδt_ne : δt ≠ 0) (hδt : 0 ≤ δt)
    (U₀ U₁ : Matrix (Fin p) (Fin p) ℝ)
    (hweak : heatCNWeakResidual α δt U₀ U₁ ((1 / 2 : ℝ) • (U₀ + U₁)) = 0) :
    squareIntegral (fun x y ↦ (periodicQ1Eval U₁ x y) ^ 2) ≤
      squareIntegral (fun x y ↦ (periodicQ1Eval U₀ x y) ^ 2) := by
  have hdiss := q1_crank_nicolson_heat_dissipation hp α hδt_ne U₀ U₁ hweak
  let U_half := (1 / 2 : ℝ) • (U₀ + U₁)
  have hgrad_nonneg :
      0 ≤ squareIntegral (fun x y ↦
        (periodicQ1GradX U_half x y) ^ 2 + (periodicQ1GradY U_half x y) ^ 2) := by
    simp only [squareIntegral_def]
    refine intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun x _ ↦ ?_
    exact intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun y _ ↦ by positivity
  have hterm_nonneg :
      0 ≤ 2 * δt * α *
        squareIntegral (fun x y ↦
          (periodicQ1GradX U_half x y) ^ 2 + (periodicQ1GradY U_half x y) ^ 2) := by
    positivity
  dsimp [U_half] at hterm_nonneg
  linarith

private lemma squareIntegral_const_one_eq {p : ℕ} (hp : 2 ≤ p)
    (f : ℝ → ℝ → ℝ) (c : ℝ)
    (hf : ∀ x y,
      periodicQ1GradX (Matrix.of fun _ _ : Fin p ↦ (1 : ℝ)) x y = 0 →
      periodicQ1GradY (Matrix.of fun _ _ : Fin p ↦ (1 : ℝ)) x y = 0 →
      f x y = c) :
    squareIntegral f = c := by
  let U_one : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
  simp only [squareIntegral_def]
  have haex : ∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, f x y) = c := by
    filter_upwards [sum_periodicHatDeriv1D_ae_zero hp] with x hx hxmem
    have hgx (y : ℝ) : periodicQ1GradX U_one x y = 0 := by
      simp only [periodicQ1GradX_def, U_one, Matrix.of_apply, one_mul, ← Finset.mul_sum,
        ← Finset.sum_mul, hx hxmem, zero_mul]
    have haey : ∀ᵐ y, y ∈ Set.uIoc (0 : ℝ) 1 → f x y = c := by
      filter_upwards [sum_periodicHatDeriv1D_ae_zero hp] with y hy hymem
      have hgy : periodicQ1GradY U_one x y = 0 := by
        simp only [periodicQ1GradY_def, U_one, Matrix.of_apply, one_mul, ← Finset.mul_sum,
          hy hymem, mul_zero, Finset.sum_const_zero]
      exact hf x y (hgx y) hgy
    rw [intervalIntegral.integral_congr_ae haey]; simp
  rw [intervalIntegral.integral_congr_ae haex]; simp

/-- Non-vacuity witness showing that the doubly periodic `Q₁` Crank–Nicolson linear advection
hypotheses (`p = 2`, `b = (1, 1)`, `δt = 0.02`, `U₀ = U₁ = 1`) are jointly satisfiable on a
nonzero nodal state (, line 643). -/
theorem exists_nontrivial_q1_advection_step :
    ∃ (U₀ U₁ : Matrix (Fin 2) (Fin 2) ℝ),
      U₀ ≠ 0 ∧
      advectionCNResidual (1, 1) (0.02 : ℝ) U₀ U₁ (fun _ _ ↦ 1) = 0 ∧
      advectionCNResidual (1, 1) (0.02 : ℝ) U₀ U₁
        (periodicQ1Eval ((1 / 2 : ℝ) • (U₀ + U₁))) = 0 := by
  let U_one : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hhalf : (1 / 2 : ℝ) • (U_one + U_one) = U_one := by
    ext i j; simp [U_one]; norm_num
  have hres (φ : ℝ → ℝ → ℝ) : advectionCNResidual (1, 1) (0.02 : ℝ) U_one U_one φ = 0 := by
    rw [advectionCNResidual_def]; dsimp only; rw [hhalf]
    exact squareIntegral_const_one_eq (by decide : 2 ≤ 2) _ 0 fun x y hgx hgy ↦ by
      rw [hgx, hgy]; ring
  refine ⟨U_one, U_one, ?_, hres _, hres _⟩
  intro h0
  have h00 : U_one 0 0 = 0 := congrFun (congrFun h0 0) 0
  simp [U_one] at h00

end Papers.arxiv_2305_00723
