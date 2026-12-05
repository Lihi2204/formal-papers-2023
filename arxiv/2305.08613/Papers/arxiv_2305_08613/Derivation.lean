module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Iakunin, Luis Vega, "Reconnection of
   infinitely thin antiparallel vortices and coherent structures", arXiv:2305.08613,
   https://arxiv.org/abs/2305.08613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_08613.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2: Derivation of the Antiparallel Vortex Filament Equation

Formalizes Section 2 (`derivation.tex`, `arXiv:2305.08613v2`):
Biot–Savart and Rosenhead-regularized integrands (`\label{eq:biot-savart}`,
`\label{eq:rosenhead_regularization}`), reflection symmetry across `x₁ = 0`
(`\label{eq:external_flow}`), the cutoff local self-induction integral and `ρ → 0⁺` logarithmic
binormal-flow limit (`\label{eq:si_expansion}`, `\label{eq:vfe}`, `\label{eq:epsilon}`), the
linearized Rosenhead external-flow integral and `α → +∞` limit (`\label{eq:ext_velocity}`), and
time rescaling `[t] = 8 π ε / Γ` to `SatisfiesAntiparallelVortexPDE` (`\label{eq:main_equation}`).

## Formalization notes

* **Self-induction cutoff half-width vs total window (`derivation.tex`, lines 82, 85 vs 96–104)**:
  `\label{eq:si_expansion}` writes limits `\int_{s - L_{lia}}^{s + L_{lia}}`, whereas lines 96–99
  (`4 ρ² / L_{lia}²`) and `\label{eq:vfe}` (`-1 + ln(L_{lia} ‖X_s‖ / ρ)`) correspond to total
  window length `L_{lia}` (`[s - L_{lia} / 2, s + L_{lia} / 2]`,
  `integral_selfInduction_binormal_halfWidth`, `tendsto_selfInduction_log_asymptotic`). Integrating
  over `[s - L_{lia}, s + L_{lia}]` yields `ρ² / L_{lia}²` and `-1 + ln(2 L_{lia} ‖X_s‖ / ρ)`
  (`integral_selfInduction_binormal_fullWidth`, `tendsto_selfInduction_log_asymptotic_fullWidth`).
* **Factor-of-`4` denominator slip in `\label{eq:external_flow}` → `\label{eq:ext_velocity}`
  (`derivation.tex`, lines 123–124 vs 131–142)**: factoring `8 (x₁² + r_c²)^{3/2}` out of
  `(4 r_c² + 4 x₁² + 4 x₁ (y₁(s) - y₁(q)) + ‖Y(s) - Y(q)‖²)^{3/2}` divides `‖Y(s) - Y(q)‖²` by
  `4 (x₁² + r_c²)` rather than `x₁² + r_c²`. On an exact straight antiparallel pair, the cutoff
  limit of `\label{eq:external_flow}` equals `2 • asymptoticExternalVelocity` rather than
  `asymptoticExternalVelocity` (`tendsto_exactStraightRosenhead_atTop`,
  `errata_external_flow_straight_counterexample`).
* **Factor-of-`4` LIA prefactor mismatch between `\label{eq:vfe}`, `\label{eq:epsilon}`, and
  `[t] = 8 π ε / Γ` (`derivation.tex`, lines 103, 110, 146–152)**: substituting
  `ε = 2 / (-1 + ln(\tilde{L}_{lia} / ρ))` into `\label{eq:vfe}` gives prefactor `Γ / (2 π ε)`
  rather than `Γ / (8 π ε)` (`vfeVelocity_eq_smul_liaInteractionParam`), so rescaling by
  `[t] = 8 π ε / Γ` yields `4 • liaVelocity + interactionVelocity` instead of
  `SatisfiesAntiparallelVortexPDE` (`errata_vfe_rescaled_prefactor_counterexample`); both prefactor
  slips cancel under `ε_eff = 1 / (-1 + ln(\tilde{L}_{lia} / ρ))` and `[t] = 4 π ε_eff / Γ` paired
  with `2 • asymptoticExternalVelocity` (`repaired_rescaled_vortexPDE_iff`).
-/

public section

namespace Papers.arxiv_2305_08613

/-- Unregularized Biot–Savart integrand `(x - γ(q)) ∧ γ'(q) / ‖x - γ(q)‖³` (`eq:biot-savart`). -/
noncomputable def biotSavartIntegrand (x : EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (‖x - γ q‖ ^ 3)⁻¹ • vec3Cross (x - γ q) (deriv γ q)
lemma biotSavartIntegrand_def (x : EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ) :
    biotSavartIntegrand x γ q = (‖x - γ q‖ ^ 3)⁻¹ • vec3Cross (x - γ q) (deriv γ q) := by rfl

/-- Antiparallel Biot–Savart integrand `-(Γ / (4π)) (K(x, X) - K(x, Y))` (`eq:biot-savart`). -/
noncomputable def antiparallelBiotSavartIntegrand (Γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  -(Γ / (4 * Real.pi)) • (biotSavartIntegrand x X q - biotSavartIntegrand x Y q)
lemma antiparallelBiotSavartIntegrand_def (Γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ) : antiparallelBiotSavartIntegrand Γ x X Y q =
      -(Γ / (4 * Real.pi)) • (biotSavartIntegrand x X q - biotSavartIntegrand x Y q) := by rfl

/-- Decomposition into self-induction and external-flow integrands (lines 20–30). -/
lemma antiparallelBiotSavartIntegrand_decomp (Γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ) :
    antiparallelBiotSavartIntegrand Γ x X Y q = -(Γ / (4 * Real.pi)) • biotSavartIntegrand x X q +
      (Γ / (4 * Real.pi)) • biotSavartIntegrand x Y q := by
  rw [antiparallelBiotSavartIntegrand_def, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]

/-- Rosenhead integrand `(x - Y(q)) ∧ Y'(q) / (4 r_c² + ‖x - Y(q)‖²)^{3/2}`. -/
noncomputable def rosenheadIntegrand (r_c : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (Y : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((4 * r_c ^ 2 + ‖x - Y q‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ • vec3Cross (x - Y q) (deriv Y q)
lemma rosenheadIntegrand_def (r_c : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (Y : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ) : rosenheadIntegrand r_c x Y q =
      ((4 * r_c ^ 2 + ‖x - Y q‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ • vec3Cross (x - Y q) (deriv Y q) := by rfl

/-- Rosenhead external velocity `(Γ / (4π)) ∫ rosenheadIntegrand` (lines 44–50). -/
noncomputable def rosenheadExternalVelocity (Γ r_c : ℝ)
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Γ / (4 * Real.pi)) • ∫ q : ℝ, rosenheadIntegrand r_c (X s) Y q
lemma rosenheadExternalVelocity_def (Γ r_c : ℝ) (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    rosenheadExternalVelocity Γ r_c X Y s =
      (Γ / (4 * Real.pi)) • ∫ q : ℝ, rosenheadIntegrand r_c (X s) Y q := by rfl

/-- At `r_c = 0` for `x ≠ Y(q)`, `rosenheadIntegrand` recovers `biotSavartIntegrand`. -/
theorem rosenheadIntegrand_zero {x : EuclideanSpace ℝ (Fin 3)}
    {Y : ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℝ} (hx : x ≠ Y q) :
    0 < ‖x - Y q‖ ^ 3 ∧ rosenheadIntegrand 0 x Y q = biotSavartIntegrand x Y q := by
  have hnorm : 0 < ‖x - Y q‖ := norm_sub_pos_iff.mpr hx
  have hpow : (4 * (0 : ℝ) ^ 2 + ‖x - Y q‖ ^ 2) ^ ((3 : ℝ) / 2) = ‖x - Y q‖ ^ 3 := by
    rw [show 4 * (0 : ℝ) ^ 2 + ‖x - Y q‖ ^ 2 = ‖x - Y q‖ ^ (2 : ℝ) by simp,
      ← Real.rpow_mul hnorm.le]; norm_num
  exact ⟨pow_pos hnorm 3, by rw [rosenheadIntegrand_def, biotSavartIntegrand_def, hpow]⟩

/-- Reflection across `x₁ = 0` preserves tangent modulus `‖Y_q(q)‖ = ‖X_q(q)‖` (line 153). -/
theorem norm_deriv_partner_eq {X Y : ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℝ}
    (hY : ∀ r, Y r = reflectX1 (X r)) (hX : DifferentiableAt ℝ X q) :
    ‖deriv Y q‖ = ‖deriv X q‖ := by rw [funext hY, deriv_reflectX1 hX, norm_reflectX1]

/-- Reflection across `x₁ = 0` preserves `Y_q(q) ∧ e₁ = X_q(q) ∧ e₁` (line 154). -/
theorem vec3Cross_deriv_partner_e₁ {X Y : ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℝ}
    (hY : ∀ r, Y r = reflectX1 (X r)) (hX : DifferentiableAt ℝ X q) :
    vec3Cross (deriv Y q) e₁ = vec3Cross (deriv X q) e₁ := by
  rw [funext hY, deriv_reflectX1 hX, vec3Cross_reflectX1_e₁]

/-- Chord decomposition `X(s) - Y(q) = 2 x₁(s) e₁ + (Y(s) - Y(q))` (`\label{eq:external_flow}`). -/
theorem sub_partner_eq_two_x1_add_sub {X Y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ r, Y r = reflectX1 (X r)) (s q : ℝ) :
    X s - Y q = (2 * X s 0) • e₁ + (Y s - Y q) := by apply vec3_ext <;> simp [hY s]; ring

/-- Rosenhead denominator identity under reflection across `x₁ = 0` (`\label{eq:external_flow}`). -/
theorem rosenhead_denom_partner_eq {X Y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ r, Y r = reflectX1 (X r)) (r_c s q : ℝ) : 4 * r_c ^ 2 + ‖X s - Y q‖ ^ 2 =
      4 * r_c ^ 2 + 4 * X s 0 ^ 2 + 4 * X s 0 * (Y s 0 - Y q 0) + ‖Y s - Y q‖ ^ 2 := by
  rw [sub_partner_eq_two_x1_add_sub hY]
  simp only [norm_sq_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    e₁_apply_zero, e₁_apply_one, e₁_apply_two]; ring

/-- Symmetric Rosenhead integrand identity (`\label{eq:external_flow}`, lines 121–125). -/
theorem rosenheadIntegrand_partner_eq {X Y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ r, Y r = reflectX1 (X r)) (r_c s q : ℝ) : rosenheadIntegrand r_c (X s) Y q =
      ((4 * r_c ^ 2 + 4 * X s 0 ^ 2 + 4 * X s 0 * (Y s 0 - Y q 0) +
          ‖Y s - Y q‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ •
        vec3Cross ((2 * X s 0) • e₁ + (Y s - Y q)) (deriv Y q) := by
  rw [rosenheadIntegrand_def, rosenhead_denom_partner_eq hY, sub_partner_eq_two_x1_add_sub hY]

/-- Integral form of the symmetric Rosenhead external velocity (`\label{eq:external_flow}`). -/
theorem rosenheadExternalVelocity_partner_eq {X Y : ℝ → EuclideanSpace ℝ (Fin 3)} {Γ r_c s : ℝ}
    (hY : ∀ r, Y r = reflectX1 (X r))
    (hint : MeasureTheory.Integrable (rosenheadIntegrand r_c (X s) Y)) :
    MeasureTheory.Integrable (fun q ↦ ((4 * r_c ^ 2 + 4 * X s 0 ^ 2 +
        4 * X s 0 * (Y s 0 - Y q 0) + ‖Y s - Y q‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ •
        vec3Cross ((2 * X s 0) • e₁ + (Y s - Y q)) (deriv Y q)) ∧
      rosenheadExternalVelocity Γ r_c X Y s = (Γ / (4 * Real.pi)) • ∫ q : ℝ,
        ((4 * r_c ^ 2 + 4 * X s 0 ^ 2 + 4 * X s 0 * (Y s 0 - Y q 0) +
            ‖Y s - Y q‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ •
          vec3Cross ((2 * X s 0) • e₁ + (Y s - Y q)) (deriv Y q) := by
  have hfun := funext (rosenheadIntegrand_partner_eq hY r_c s)
  exact ⟨hfun ▸ hint, by rw [rosenheadExternalVelocity_def, hfun]⟩

/-- Taylor-expanded self-induction numerator identity (`\label{eq:si_expansion}`, lines 85–89). -/
theorem selfInduction_taylor_numerator (ρ u : ℝ) (ξ X_s X_ss : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (ρ • ξ - u • X_s - (u ^ 2 / 2) • X_ss) (X_s + u • X_ss) =
      vec3Cross (ρ • ξ) (X_s + u • X_ss) - (u ^ 2 / 2) • vec3Cross X_s X_ss := by
  apply vec3_ext <;> simp <;> ring

/-- For `‖ξ‖ = 1` orthogonal to `X_s`, `‖ρ ξ - u X_s‖² = ρ² + u² ‖X_s‖²` (lines 91–92). -/
theorem selfInduction_taylor_denom_sq {ξ X_s : EuclideanSpace ℝ (Fin 3)}
    (hξ : ‖ξ‖ = 1) (horth : inner ℝ ξ X_s = 0) (ρ u : ℝ) :
    ‖ρ • ξ - u • X_s‖ ^ 2 = ρ ^ 2 + u ^ 2 * ‖X_s‖ ^ 2 := by
  have hξ2 : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 = 1 := by rw [← norm_sq_vec3, hξ, one_pow]
  rw [inner_vec3] at horth
  simp only [norm_sq_vec3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ρ ^ 2 * hξ2 - 2 * ρ * u * horth

/-- Taylor-expanded local self-induction integrand (`\label{eq:si_expansion}`, lines 85–90). -/
noncomputable def selfInductionIntegrand (ρ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s q : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((ρ ^ 2 + (q - s) ^ 2 * ‖deriv X s‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ •
      vec3Cross (ρ • ξ) (deriv X s + (q - s) • deriv (deriv X) s) -
    ((q - s) ^ 2 / (2 * (ρ ^ 2 + (q - s) ^ 2 * ‖deriv X s‖ ^ 2) ^ ((3 : ℝ) / 2))) •
      vec3Cross (deriv X s) (deriv (deriv X) s)
lemma selfInductionIntegrand_def (ρ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s q : ℝ) : selfInductionIntegrand ρ ξ X s q =
      ((ρ ^ 2 + (q - s) ^ 2 * ‖deriv X s‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ •
          vec3Cross (ρ • ξ) (deriv X s + (q - s) • deriv (deriv X) s) -
        ((q - s) ^ 2 / (2 * (ρ ^ 2 + (q - s) ^ 2 * ‖deriv X s‖ ^ 2) ^ ((3 : ℝ) / 2))) •
          vec3Cross (deriv X s) (deriv (deriv X) s) := by rfl

/-- Cutoff self-induction integral `-(Γ / (4π)) ∫_{s - H}^{s + H} selfInductionIntegrand`. -/
noncomputable def cutoffSelfInductionIntegral (Γ ρ H : ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  -(Γ / (4 * Real.pi)) • ∫ q in (s - H)..(s + H), selfInductionIntegrand ρ ξ X s q
lemma cutoffSelfInductionIntegral_def (Γ ρ H : ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : cutoffSelfInductionIntegral Γ ρ H ξ X s =
      -(Γ / (4 * Real.pi)) • ∫ q in (s - H)..(s + H), selfInductionIntegrand ρ ξ X s q := by rfl

/-- For `0 < ρ`, the odd first-order perturbation term integrates to `0` on `[s - H, s + H]`. -/
theorem integral_selfInduction_odd_perturbation_eq_zero {ρ : ℝ} (hρ : 0 < ρ)
    (H A s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    IntervalIntegrable
        (fun q ↦ (((ρ ^ 2 + (q - s) ^ 2 * A ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * (q - s)) • v)
        MeasureTheory.volume (s - H) (s + H) ∧
      (∫ q in (s - H)..(s + H),
          (((ρ ^ 2 + (q - s) ^ 2 * A ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * (q - s)) • v) = 0 := by
  have hk_cont : Continuous (fun q ↦
      (((ρ ^ 2 + (q - s) ^ 2 * A ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * (q - s)) • v) := by
    refine ((Continuous.inv₀ ?_ fun q ↦ (Real.rpow_pos_of_pos (by positivity) _).ne').mul
      (continuous_id.sub continuous_const)).smul continuous_const
    exact (continuous_const.add (((continuous_id.sub continuous_const).pow 2).mul
      continuous_const)).rpow_const fun _ ↦ Or.inr (by positivity)
  refine ⟨hk_cont.intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_smul_const]
  set g : ℝ → ℝ := fun u ↦ ((ρ ^ 2 + u ^ 2 * A ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * u
  have hshift : (∫ q in (s - H)..(s + H), g (q - s)) = ∫ u in (-H)..H, g u := by simp
  have h1 : (∫ u in (-H)..H, g (-u)) = ∫ u in (-H)..H, g u := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -H) (b := H) (f := g)
  have h2 : (∫ u in (-H)..H, g (-u)) = -∫ u in (-H)..H, g u := by simp [g]
  change (∫ q in (s - H)..(s + H), g (q - s)) • v = 0
  rw [hshift, show (∫ u in (-H)..H, g u) = 0 by linarith, zero_smul]

/-- `ρ (ξ ∧ X_s)` is orthogonal to both `ξ` and `X_s` (`derivation.tex`, lines 92–93). -/
theorem coreRotation_orthogonal (ρ : ℝ) (ξ X_s : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ ξ (ρ • vec3Cross ξ X_s) = 0 ∧ inner ℝ X_s (ρ • vec3Cross ξ X_s) = 0 := by
  simp [real_inner_smul_right]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
  rcases hx.eq_or_lt with rfl | hpos; · norm_num
  rw [Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma hasDerivAt_binormalAntideriv {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (u : ℝ) :
    HasDerivAt (fun x ↦ (1 / (2 * A ^ 3)) * (-(A * x / Real.sqrt (ρ ^ 2 + x ^ 2 * A ^ 2)) +
      Real.log (Real.sqrt (ρ ^ 2 + x ^ 2 * A ^ 2) + A * x)))
      (u ^ 2 / (2 * (ρ ^ 2 + u ^ 2 * A ^ 2) ^ ((3 : ℝ) / 2))) u := by
  set S : ℝ := Real.sqrt (ρ ^ 2 + u ^ 2 * A ^ 2)
  have hP : 0 < ρ ^ 2 + u ^ 2 * A ^ 2 := by positivity
  have hS : 0 < S := Real.sqrt_pos.mpr hP
  have hS_sq : S ^ 2 = ρ ^ 2 + u ^ 2 * A ^ 2 := Real.sq_sqrt hP.le
  have hSA_pos : 0 < S + A * u := by
    have habs : |A * u| < S := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hρ])
    linarith [neg_abs_le (A * u)]
  have hp_deriv : HasDerivAt (fun x ↦ ρ ^ 2 + x ^ 2 * A ^ 2) (2 * u * A ^ 2) u := by
    simpa using (((hasDerivAt_pow 2 u).mul_const (A ^ 2)).const_add (ρ ^ 2))
  have hAx_deriv : HasDerivAt (fun x ↦ A * x) A u := by simpa using (hasDerivAt_id' u).const_mul A
  refine ((((hAx_deriv.div (hp_deriv.sqrt hP.ne') hS.ne').neg).add
      (((hp_deriv.sqrt hP.ne').add hAx_deriv).log hSA_pos.ne')).const_mul
      (1 / (2 * A ^ 3))).congr_deriv ?_
  rw [rpow_three_halves_eq_mul_sqrt hP.le]
  change 1 / (2 * A ^ 3) * (-((A * S - A * u * (2 * u * A ^ 2 / (2 * S))) / S ^ 2) +
    (2 * u * A ^ 2 / (2 * S) + A) / (S + A * u)) = u ^ 2 / (2 * ((ρ ^ 2 + u ^ 2 * A ^ 2) * S))
  have ⟨hA_ne, hS_ne, hSA_ne, hP_ne⟩ : A ≠ 0 ∧ S ≠ 0 ∧ S + A * u ≠ 0 ∧ ρ ^ 2 + u ^ 2 * A ^ 2 ≠ 0 :=
    ⟨hA.ne', hS.ne', hSA_pos.ne', hP.ne'⟩
  rw [← hS_sq] at hP_ne ⊢; field_simp; ring

/-- Closed-form binormal self-induction integral on `[s - L / 2, s + L / 2]` (lines 96–99). -/
theorem integral_selfInduction_binormal_halfWidth {ρ L A : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hA : 0 < A) (s : ℝ) :
    (∫ q in (s - L / 2)..(s + L / 2),
        (q - s) ^ 2 / (2 * (ρ ^ 2 + (q - s) ^ 2 * A ^ 2) ^ ((3 : ℝ) / 2))) =
      (1 / (2 * A ^ 3)) * (-(2 * A / Real.sqrt (A ^ 2 + 4 * (ρ ^ 2 / L ^ 2))) +
        Real.log ((Real.sqrt (A ^ 2 + 4 * (ρ ^ 2 / L ^ 2)) + A) /
          (Real.sqrt (A ^ 2 + 4 * (ρ ^ 2 / L ^ 2)) - A))) := by
  set f : ℝ → ℝ := fun u ↦ u ^ 2 / (2 * (ρ ^ 2 + u ^ 2 * A ^ 2) ^ ((3 : ℝ) / 2))
  have hshift : (∫ q in (s - L / 2)..(s + L / 2), f (q - s)) = ∫ u in (-(L / 2))..(L / 2), f u := by
    simp
  have hf_cont : Continuous f := (continuous_pow 2).div (continuous_const.mul <|
      (continuous_const.add ((continuous_pow 2).mul continuous_const)).rpow_const
        fun _ ↦ Or.inr (by positivity))
    fun _ ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(L / 2)) (b := L / 2)
    (fun u _ ↦ hasDerivAt_binormalAntideriv hρ hA u) (hf_cont.intervalIntegrable _ _)
  change (∫ q in (s - L / 2)..(s + L / 2), f (q - s)) = _; rw [hshift, hftc]
  set Q : ℝ := Real.sqrt (A ^ 2 + 4 * (ρ ^ 2 / L ^ 2))
  have hQ_pos : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hQ_gt_A : A < Q := by
    rw [← Real.sqrt_sq hA.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [show 0 < 4 * (ρ ^ 2 / L ^ 2) by positivity])
  have hS_eq : Real.sqrt (ρ ^ 2 + (L / 2) ^ 2 * A ^ 2) = (L / 2) * Q := by
    rw [show ρ ^ 2 + (L / 2) ^ 2 * A ^ 2 = (L / 2) ^ 2 * (A ^ 2 + 4 * (ρ ^ 2 / L ^ 2)) by
      field_simp; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hlog : Real.log ((L / 2) * Q + A * (L / 2)) - Real.log ((L / 2) * Q + A * -(L / 2)) =
      Real.log ((Q + A) / (Q - A)) := by
    rw [← Real.log_div (by positivity) (by nlinarith)]; congr 1
    rw [show (L / 2) * Q + A * -(L / 2) = (L / 2) * (Q - A) by ring,
      show (L / 2) * Q + A * (L / 2) = (L / 2) * (Q + A) by ring,
      mul_div_mul_left _ _ (by positivity)]
  have hrat : -(A * (L / 2) / ((L / 2) * Q)) - -(A * -(L / 2) / ((L / 2) * Q)) = -(2 * A / Q) := by
    have ⟨hL2, hQ_ne⟩ : (L / 2 : ℝ) ≠ 0 ∧ Q ≠ 0 := ⟨by positivity, hQ_pos.ne'⟩; field_simp; ring
  rw [neg_sq, hS_eq]
  linear_combination (1 / (2 * A ^ 3)) * hrat + (1 / (2 * A ^ 3)) * hlog

/-- Closed-form binormal self-induction cutoff integral on `[s - L, s + L]` (`L` = half-width). -/
theorem integral_selfInduction_binormal_fullWidth {ρ L A : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hA : 0 < A) (s : ℝ) :
    (∫ q in (s - L)..(s + L),
        (q - s) ^ 2 / (2 * (ρ ^ 2 + (q - s) ^ 2 * A ^ 2) ^ ((3 : ℝ) / 2))) =
      (1 / (2 * A ^ 3)) * (-(2 * A / Real.sqrt (A ^ 2 + ρ ^ 2 / L ^ 2)) +
        Real.log ((Real.sqrt (A ^ 2 + ρ ^ 2 / L ^ 2) + A) /
          (Real.sqrt (A ^ 2 + ρ ^ 2 / L ^ 2) - A))) := by
  simpa only [show 2 * L / 2 = L by ring, show 4 * (ρ ^ 2 / (2 * L) ^ 2) = ρ ^ 2 / L ^ 2 by
    field_simp; ring] using integral_selfInduction_binormal_halfWidth hρ (mul_pos two_pos hL) hA s

/-- Vector decomposition of `cutoffSelfInductionIntegral` (lines 92–99). -/
theorem cutoffSelfInductionIntegral_eq_coreRotation_add_binormal
    {Γ ρ L : ℝ} {ξ : EuclideanSpace ℝ (Fin 3)} {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hA : 0 < ‖deriv X s‖) :
    cutoffSelfInductionIntegral Γ ρ (L / 2) ξ X s =
      -((Γ / (4 * Real.pi)) * ∫ q in (s - L / 2)..(s + L / 2),
          ((ρ ^ 2 + (q - s) ^ 2 * ‖deriv X s‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹) •
        (ρ • vec3Cross ξ (deriv X s)) +
      ((Γ / (4 * Real.pi)) * (1 / 2) *
        (-(2 * ‖deriv X s‖ / Real.sqrt (‖deriv X s‖ ^ 2 + 4 * (ρ ^ 2 / L ^ 2))) +
          Real.log ((Real.sqrt (‖deriv X s‖ ^ 2 + 4 * (ρ ^ 2 / L ^ 2)) + ‖deriv X s‖) /
            (Real.sqrt (‖deriv X s‖ ^ 2 + 4 * (ρ ^ 2 / L ^ 2)) - ‖deriv X s‖)))) •
        liaVelocity X s := by
  set A : ℝ := ‖deriv X s‖
  set k : ℝ → ℝ := fun q ↦ ((ρ ^ 2 + (q - s) ^ 2 * A ^ 2) ^ ((3 : ℝ) / 2))⁻¹
  set b : ℝ → ℝ := fun q ↦ (q - s) ^ 2 / (2 * (ρ ^ 2 + (q - s) ^ 2 * A ^ 2) ^ ((3 : ℝ) / 2))
  have hk_cont : Continuous k := Continuous.inv₀
    ((continuous_const.add (((continuous_id.sub continuous_const).pow 2).mul
      continuous_const)).rpow_const fun _ ↦ Or.inr (by positivity))
    fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hb_cont : Continuous b := ((continuous_id.sub continuous_const).pow 2).div
    (continuous_const.mul <| (continuous_const.add (((continuous_id.sub
      continuous_const).pow 2).mul continuous_const)).rpow_const fun _ ↦ Or.inr (by positivity))
    fun _ ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hp_eq : ∀ q, selfInductionIntegrand ρ ξ X s q =
      (k q • (ρ • vec3Cross ξ (deriv X s)) + (k q * (q - s)) •
        (ρ • vec3Cross ξ (deriv (deriv X) s))) -
        b q • vec3Cross (deriv X s) (deriv (deriv X) s) := fun q ↦ by
    rw [selfInductionIntegrand_def, vec3Cross_add_right, vec3Cross_smul_right,
      vec3Cross_smul_left, vec3Cross_smul_left, smul_add, smul_smul, smul_smul]
  have hodd := integral_selfInduction_odd_perturbation_eq_zero hρ (L / 2) A s
    (ρ • vec3Cross ξ (deriv (deriv X) s))
  have hint1 : IntervalIntegrable (fun q ↦ k q • (ρ • vec3Cross ξ (deriv X s)))
      MeasureTheory.volume (s - L / 2) (s + L / 2) :=
    (hk_cont.smul continuous_const).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun q ↦ b q • vec3Cross (deriv X s) (deriv (deriv X) s))
      MeasureTheory.volume (s - L / 2) (s + L / 2) :=
    (hb_cont.smul continuous_const).intervalIntegrable _ _
  have hbin : (∫ q in (s - L / 2)..(s + L / 2), b q) = _ :=
    integral_selfInduction_binormal_halfWidth hρ hL hA s
  rw [cutoffSelfInductionIntegral_def]; simp_rw [hp_eq]
  rw [intervalIntegral.integral_sub (hint1.add hodd.1) hint3,
    intervalIntegral.integral_add hint1 hodd.1]
  change -(Γ / (4 * Real.pi)) • ((∫ q in (s - L / 2)..(s + L / 2), _) +
    (∫ q in (s - L / 2)..(s + L / 2), (k q * (q - s)) • (ρ • vec3Cross ξ (deriv (deriv X) s))) -
    _) = _
  rw [hodd.2, add_zero, intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    hbin, liaVelocity_def, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  congr 1
  · rw [← neg_smul, smul_smul, neg_mul]
  · rw [smul_smul, smul_smul]; congr 1; have := hA.ne'; dsimp [A]; field_simp

/-- Logarithmic asymptotic limit as `ρ → 0⁺` establishing `\label{eq:vfe}` (lines 101–105). -/
theorem tendsto_selfInduction_log_asymptotic {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    Filter.Tendsto (fun ρ ↦ (1 / 2) * (-(2 * A / Real.sqrt (A ^ 2 + 4 * (ρ ^ 2 / L ^ 2))) +
      Real.log ((Real.sqrt (A ^ 2 + 4 * (ρ ^ 2 / L ^ 2)) + A) /
        (Real.sqrt (A ^ 2 + 4 * (ρ ^ 2 / L ^ 2)) - A))) - (-1 + Real.log (L * A / ρ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set Q : ℝ → ℝ := fun ρ ↦ Real.sqrt (A ^ 2 + 4 * (ρ ^ 2 / L ^ 2))
  have hQ_lim : Filter.Tendsto Q (nhds 0) (nhds A) := by
    have hcont : Continuous (fun ρ : ℝ ↦ A ^ 2 + 4 * (ρ ^ 2 / L ^ 2)) :=
      continuous_const.add (continuous_const.mul ((continuous_pow 2).div_const (L ^ 2)))
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp
      (by simpa using hcont.continuousAt (x := 0).tendsto :
        Filter.Tendsto (fun ρ ↦ A ^ 2 + 4 * (ρ ^ 2 / L ^ 2)) (nhds 0) (nhds (A ^ 2)))
    rwa [Real.sqrt_sq hA.le] at hsq
  have hterm1 : Filter.Tendsto (fun ρ ↦ 1 - A / Q ρ) (nhds 0) (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := A)).div hQ_lim hA.ne')
    rwa [div_self hA.ne', sub_self] at h
  have hterm2 : Filter.Tendsto (fun ρ ↦ Real.log ((Q ρ + A) / (2 * A))) (nhds 0) (nhds 0) := by
    have harg := (hQ_lim.add (tendsto_const_nhds (x := A))).div_const (2 * A)
    rw [show (A + A) / (2 * A) = 1 by field_simp; ring] at harg
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp harg; rwa [Real.log_one] at h
  refine (by simpa using (hterm1.add hterm2).mono_left nhdsWithin_le_nhds :
      Filter.Tendsto (fun ρ ↦ (1 - A / Q ρ) + Real.log ((Q ρ + A) / (2 * A)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hQ_gt : A < Q ρ := by
    rw [← Real.sqrt_sq hA.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [show 0 < 4 * (ρ ^ 2 / L ^ 2) by positivity])
  have hconj : (Q ρ + A) / (Q ρ - A) = ((L * A / ρ) * ((Q ρ + A) / (2 * A))) ^ 2 := by
    have hdiff : (Q ρ + A) * (Q ρ - A) = 4 * (ρ ^ 2 / L ^ 2) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ A ^ 2 + 4 * (ρ ^ 2 / L ^ 2) by positivity)]
    have ⟨hQA_ne, hL_ne, hA_ne, hρ_ne⟩ : Q ρ - A ≠ 0 ∧ L ≠ 0 ∧ A ≠ 0 ∧ ρ ≠ 0 :=
      ⟨sub_ne_zero.mpr hQ_gt.ne', hL.ne', hA.ne', hρ.ne'⟩
    rw [show (Q ρ + A) / (Q ρ - A) = (Q ρ + A) ^ 2 / ((Q ρ + A) * (Q ρ - A)) by field_simp, hdiff]
    field_simp; ring
  rw [hconj, Real.log_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity)]; ring

/-- Adaptive cutoff `L_{lia} = \tilde{L}_{lia} / ‖X_s(s)‖` eliminates `‖X_s(s)‖` (lines 106–111). -/
theorem adaptiveCutoff_log_prefactor {L_tilde ρ : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hL : 0 < L_tilde) (hρ : 0 < ρ) (hA : 0 < ‖deriv X s‖) :
    0 < L_tilde / ρ ∧ -1 + Real.log ((L_tilde / ‖deriv X s‖) * ‖deriv X s‖ / ρ) =
      -1 + Real.log (L_tilde / ρ) :=
  ⟨div_pos hL hρ, by rw [div_mul_cancel₀ L_tilde hA.ne']⟩

/-- Model parameter `ε = 2 / (-1 + ln(\tilde{L}_{lia} / ρ))` (`\label{eq:epsilon}`, line 110). -/
noncomputable def liaInteractionParam (L_tilde ρ : ℝ) : ℝ := 2 / (-1 + Real.log (L_tilde / ρ))
lemma liaInteractionParam_def (L_tilde ρ : ℝ) :
    liaInteractionParam L_tilde ρ = 2 / (-1 + Real.log (L_tilde / ρ)) := by rfl

/-- Positivity and inversion `-1 + ln(\tilde{L}_{lia} / ρ) = 2 / ε` (`\label{eq:epsilon}`). -/
theorem log_prefactor_eq_two_div_liaInteractionParam {L_tilde ρ : ℝ}
    (hρ : 0 < ρ) (hL : Real.exp 1 * ρ < L_tilde) : 0 < liaInteractionParam L_tilde ρ ∧
      -1 + Real.log (L_tilde / ρ) = 2 / liaInteractionParam L_tilde ρ := by
  have hlog : 1 < Real.log (L_tilde / ρ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) ((lt_div_iff₀ hρ).mpr hL)
  have hden : 0 < -1 + Real.log (L_tilde / ρ) := by linarith
  rw [liaInteractionParam_def]; exact ⟨by positivity, by field_simp⟩

/-- Linearized Rosenhead numerator identity (`derivation.tex`, lines 122, 130). -/
theorem linearized_external_numerator_eq (x₁ u : ℝ) (Y_s : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross ((2 * x₁) • e₁ - u • Y_s) Y_s = (2 * x₁) • vec3Cross e₁ Y_s := by
  rw [vec3Cross_sub_left, vec3Cross_smul_left, vec3Cross_smul_left, vec3Cross_self, smul_zero,
    sub_zero]

/-- Linearized Rosenhead external-flow cutoff integral (`derivation.tex`, lines 128–136). -/
noncomputable def linearizedExternalVelocity (Γ r_c α : ℝ)
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Γ / (32 * Real.pi * (X s 0 ^ 2 + r_c ^ 2) ^ ((3 : ℝ) / 2))) •
    ∫ q in (s - α * Real.sqrt (X s 0 ^ 2 + r_c ^ 2))..(s + α * Real.sqrt (X s 0 ^ 2 + r_c ^ 2)),
      ((1 + (q - s) ^ 2 * ‖deriv Y s‖ ^ 2 / (X s 0 ^ 2 + r_c ^ 2)) ^ ((3 : ℝ) / 2))⁻¹ •
        ((2 * X s 0) • vec3Cross e₁ (deriv Y s))
lemma linearizedExternalVelocity_def (Γ r_c α : ℝ)
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : linearizedExternalVelocity Γ r_c α X Y s =
      (Γ / (32 * Real.pi * (X s 0 ^ 2 + r_c ^ 2) ^ ((3 : ℝ) / 2))) •
        ∫ q in (s - α * Real.sqrt (X s 0 ^ 2 + r_c ^ 2))..(s + α * Real.sqrt (X s 0 ^ 2 + r_c ^ 2)),
          ((1 + (q - s) ^ 2 * ‖deriv Y s‖ ^ 2 / (X s 0 ^ 2 + r_c ^ 2)) ^ ((3 : ℝ) / 2))⁻¹ •
            ((2 * X s 0) • vec3Cross e₁ (deriv Y s)) := by rfl

private lemma hasDerivAt_rosenheadAntideriv {R : ℝ} (hR : 0 < R) (A u : ℝ) :
    HasDerivAt (fun x ↦ x / Real.sqrt (1 + x ^ 2 * A ^ 2 / R ^ 2))
      (((1 + u ^ 2 * A ^ 2 / R ^ 2) ^ ((3 : ℝ) / 2))⁻¹) u := by
  set S : ℝ := Real.sqrt (1 + u ^ 2 * A ^ 2 / R ^ 2)
  have hh : 0 < 1 + u ^ 2 * A ^ 2 / R ^ 2 := by positivity
  have hS : 0 < S := Real.sqrt_pos.mpr hh
  have hS_sq : S ^ 2 = 1 + u ^ 2 * A ^ 2 / R ^ 2 := Real.sq_sqrt hh.le
  have hh_deriv : HasDerivAt (fun x ↦ 1 + x ^ 2 * A ^ 2 / R ^ 2) (2 * u * A ^ 2 / R ^ 2) u := by
    simpa [mul_div_assoc] using
      (((hasDerivAt_pow 2 u).mul_const (A ^ 2)).div_const (R ^ 2)).const_add 1
  refine ((hasDerivAt_id' u).div (hh_deriv.sqrt hh.ne') hS.ne').congr_deriv ?_
  rw [rpow_three_halves_eq_mul_sqrt hh.le]
  change (1 * S - u * (2 * u * A ^ 2 / R ^ 2 / (2 * S))) / S ^ 2 =
    ((1 + u ^ 2 * A ^ 2 / R ^ 2) * S)⁻¹
  have ⟨hR_ne, hS_ne⟩ : R ≠ 0 ∧ S ≠ 0 := ⟨hR.ne', hS.ne'⟩
  rw [← hS_sq]; field_simp; rw [hS_sq]; field_simp; ring

/-- Exact scalar integral of the linearized Rosenhead kernel on `[s - α R, s + α R]`. -/
theorem integral_linearizedRosenhead_kernel {R : ℝ} (hR : 0 < R) (A α s : ℝ) :
    (∫ q in (s - α * R)..(s + α * R), ((1 + (q - s) ^ 2 * A ^ 2 / R ^ 2) ^ ((3 : ℝ) / 2))⁻¹) =
      2 * α * R / Real.sqrt (1 + α ^ 2 * A ^ 2) := by
  set f : ℝ → ℝ := fun u ↦ ((1 + u ^ 2 * A ^ 2 / R ^ 2) ^ ((3 : ℝ) / 2))⁻¹
  have hshift : (∫ q in (s - α * R)..(s + α * R), f (q - s)) = ∫ u in (-(α * R))..(α * R), f u := by
    simp
  have hf_cont : Continuous f := Continuous.inv₀
    ((continuous_const.add (((continuous_pow 2).mul continuous_const).div_const
      _)).rpow_const fun _ ↦ Or.inr (by positivity))
    fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(α * R)) (b := α * R)
    (fun u _ ↦ hasDerivAt_rosenheadAntideriv hR A u) (hf_cont.intervalIntegrable _ _)
  change (∫ q in (s - α * R)..(s + α * R), f (q - s)) = _; rw [hshift, hftc]
  have hR_ne : R ≠ 0 := hR.ne'
  rw [neg_sq, show (α * R) ^ 2 * A ^ 2 / R ^ 2 = α ^ 2 * A ^ 2 by field_simp]; ring

/-- Closed-form `linearizedExternalVelocity`, matching `\label{eq:ext_velocity}` (lines 137–139). -/
theorem linearizedExternalVelocity_eq {Γ r_c : ℝ} {X Y : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hR : 0 < X s 0 ^ 2 + r_c ^ 2) (hA : 0 < ‖deriv Y s‖) (α : ℝ) :
    linearizedExternalVelocity Γ r_c α X Y s =
      ((Γ * X s 0 / (16 * Real.pi * (X s 0 ^ 2 + r_c ^ 2) * ‖deriv Y s‖)) *
        (2 * α * ‖deriv Y s‖ / Real.sqrt (1 + α ^ 2 * ‖deriv Y s‖ ^ 2))) •
        vec3Cross e₁ (deriv Y s) := by
  set D : ℝ := X s 0 ^ 2 + r_c ^ 2; set R : ℝ := Real.sqrt D
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hR.le
  rw [linearizedExternalVelocity_def, intervalIntegral.integral_smul_const]
  change (Γ / (32 * Real.pi * D ^ ((3 : ℝ) / 2))) • ((∫ q in (s - α * R)..(s + α * R),
    ((1 + (q - s) ^ 2 * ‖deriv Y s‖ ^ 2 / D) ^ ((3 : ℝ) / 2))⁻¹) •
    ((2 * X s 0) • vec3Cross e₁ (deriv Y s))) = _
  rw [← hR_sq, integral_linearizedRosenhead_kernel hR_pos ‖deriv Y s‖ α s, hR_sq,
    rpow_three_halves_eq_mul_sqrt hR.le, smul_smul, smul_smul]; congr 1
  have ⟨hD_ne, hR_ne, hA_ne, hpi, hsq⟩ : D ≠ 0 ∧ R ≠ 0 ∧ ‖deriv Y s‖ ≠ 0 ∧ Real.pi ≠ 0 ∧
      Real.sqrt (1 + α ^ 2 * ‖deriv Y s‖ ^ 2) ≠ 0 :=
    ⟨hR.ne', hR_pos.ne', hA.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr (by positivity)).ne'⟩
  dsimp [R, D] at *; field_simp; ring

/-- As `α → +∞`, `2 α A / √(1 + α² A²) → 2` (`derivation.tex`, lines 139–143). -/
theorem tendsto_linearizedRosenhead_factor_atTop {A : ℝ} (hA : 0 < A) :
    Filter.Tendsto (fun α ↦ 2 * α * A / Real.sqrt (1 + α ^ 2 * A ^ 2)) Filter.atTop (nhds 2) := by
  have hlim_sqrt : Filter.Tendsto (fun α : ℝ ↦ Real.sqrt ((α⁻¹) ^ 2 + A ^ 2))
      Filter.atTop (nhds A) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp
      (by simpa using (tendsto_inv_atTop_zero.pow 2).add (tendsto_const_nhds (x := A ^ 2)) :
        Filter.Tendsto (fun α : ℝ ↦ (α⁻¹) ^ 2 + A ^ 2) Filter.atTop (nhds (A ^ 2)))
    rwa [Real.sqrt_sq hA.le] at h
  have hlim_div : Filter.Tendsto (fun α : ℝ ↦ 2 * A / Real.sqrt ((α⁻¹) ^ 2 + A ^ 2))
      Filter.atTop (nhds 2) := by
    have h := (tendsto_const_nhds (x := 2 * A)).div hlim_sqrt hA.ne'
    rwa [show 2 * A / A = 2 by field_simp] at h
  refine hlim_div.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
  have ⟨hα_ne, hsq⟩ : α ≠ 0 ∧ Real.sqrt ((α⁻¹) ^ 2 + A ^ 2) ≠ 0 :=
    ⟨hα.ne', (Real.sqrt_pos.mpr (by positivity)).ne'⟩
  rw [show 1 + α ^ 2 * A ^ 2 = α ^ 2 * ((α⁻¹) ^ 2 + A ^ 2) by field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα.le]; field_simp

/-- Asymptotic Rosenhead external velocity (`\label{eq:ext_velocity}`, lines 140–141). -/
noncomputable def asymptoticExternalVelocity (Γ r_c : ℝ)
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Γ * X s 0 / (8 * Real.pi * (X s 0 ^ 2 + r_c ^ 2) * ‖deriv Y s‖)) • vec3Cross e₁ (deriv Y s)
lemma asymptoticExternalVelocity_def (Γ r_c : ℝ)
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : asymptoticExternalVelocity Γ r_c X Y s =
      (Γ * X s 0 / (8 * Real.pi * (X s 0 ^ 2 + r_c ^ 2) * ‖deriv Y s‖)) •
        vec3Cross e₁ (deriv Y s) := by rfl

/-- Large-`α` limit of `linearizedExternalVelocity` (`\label{eq:ext_velocity}`, lines 140–143). -/
theorem tendsto_linearizedExternalVelocity_atTop {Γ r_c : ℝ}
    {X Y : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hR : 0 < X s 0 ^ 2 + r_c ^ 2) (hA : 0 < ‖deriv Y s‖) :
    Filter.Tendsto (fun α ↦ linearizedExternalVelocity Γ r_c α X Y s) Filter.atTop
      (nhds (asymptoticExternalVelocity Γ r_c X Y s)) := by
  simp_rw [linearizedExternalVelocity_eq hR hA]; rw [asymptoticExternalVelocity_def]
  have hmul := (tendsto_const_nhds (x :=
    Γ * X s 0 / (16 * Real.pi * (X s 0 ^ 2 + r_c ^ 2) * ‖deriv Y s‖))).mul
    (tendsto_linearizedRosenhead_factor_atTop hA)
  have ⟨hpi, hD, hAn⟩ : Real.pi ≠ 0 ∧ X s 0 ^ 2 + r_c ^ 2 ≠ 0 ∧ ‖deriv Y s‖ ≠ 0 :=
    ⟨Real.pi_ne_zero, hR.ne', hA.ne'⟩
  rw [show (Γ * X s 0 / (16 * Real.pi * (X s 0 ^ 2 + r_c ^ 2) * ‖deriv Y s‖)) * 2 =
    Γ * X s 0 / (8 * Real.pi * (X s 0 ^ 2 + r_c ^ 2) * ‖deriv Y s‖) by field_simp; ring] at hmul
  exact hmul.smul_const (vec3Cross e₁ (deriv Y s))

/-- Rewrite of `asymptoticExternalVelocity` via `Y = reflectX1 ∘ X` (lines 153–154). -/
theorem asymptoticExternalVelocity_partner_eq {Γ ε r_c : ℝ}
    {X Y : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hε : ε ≠ 0) (hY : ∀ q, Y q = reflectX1 (X q)) (hX : DifferentiableAt ℝ X s) :
    asymptoticExternalVelocity Γ r_c X Y s =
      (Γ / (8 * Real.pi * ε)) • interactionVelocity ε r_c X s := by
  rw [asymptoticExternalVelocity_def, norm_deriv_partner_eq hY hX,
    vec3Cross_anticomm e₁ (deriv Y s), vec3Cross_deriv_partner_e₁ hY hX,
    interactionVelocity_def, interactionFactor_def, smul_neg, neg_smul, smul_neg, smul_smul]
  congr 2; simp only [div_eq_mul_inv, mul_inv]
  linear_combination -(Γ * X s 0 * 8⁻¹ * (Real.pi)⁻¹ * (X s 0 ^ 2 + r_c ^ 2)⁻¹ *
    ‖deriv X s‖⁻¹) * (mul_inv_cancel₀ hε)

/-- Time-rescaled vortex curve `(s, τ) ↦ X(s, (8 π ε / Γ) τ)` under `[t] = 8 π ε / Γ` (line 147). -/
noncomputable def rescaledVortexCurve (Γ ε : ℝ)
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  X s ((8 * Real.pi * ε / Γ) * τ)
lemma rescaledVortexCurve_def (Γ ε : ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s τ : ℝ) :
    rescaledVortexCurve Γ ε X s τ = X s ((8 * Real.pi * ε / Γ) * τ) := by rfl

/-- Rescaling time by `[t] = 8 π ε / Γ` yields `SatisfiesAntiparallelVortexPDE` (lines 146–154). -/
theorem satisfiesAntiparallelVortexPDE_rescaledVortexCurve_iff
    {Γ ε r_c : ℝ} {X Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s τ : ℝ}
    (hΓ : Γ ≠ 0) (hε : ε ≠ 0) (hY : ∀ q t, Y q t = reflectX1 (X q t))
    (hXt : DifferentiableAt ℝ (fun u ↦ X s u) ((8 * Real.pi * ε / Γ) * τ))
    (hXs : DifferentiableAt ℝ (fun q ↦ X q ((8 * Real.pi * ε / Γ) * τ)) s) :
    SatisfiesAntiparallelVortexPDE ε r_c (rescaledVortexCurve Γ ε X) s τ ↔
      deriv (fun u ↦ X s u) ((8 * Real.pi * ε / Γ) * τ) =
        (Γ / (8 * Real.pi * ε)) • liaVelocity (fun q ↦ X q ((8 * Real.pi * ε / Γ) * τ)) s +
          asymptoticExternalVelocity Γ r_c (fun q ↦ X q ((8 * Real.pi * ε / Γ) * τ))
            (fun q ↦ Y q ((8 * Real.pi * ε / Γ) * τ)) s := by
  set c : ℝ := 8 * Real.pi * ε / Γ
  have hc_ne : c ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hε) hΓ
  have hchain : HasDerivAt (fun τ' ↦ rescaledVortexCurve Γ ε X s τ')
      (c • deriv (fun u ↦ X s u) (c * τ)) τ :=
    hXt.hasDerivAt.scomp τ (by simpa using (hasDerivAt_id' τ).const_mul c)
  rw [satisfiesAntiparallelVortexPDE_iff, hchain.deriv,
    asymptoticExternalVelocity_partner_eq (Γ := Γ) (r_c := r_c) hε (fun q ↦ hY q (c * τ)) hXs,
    ← smul_add, ← antiparallelFilamentRHS_def, show Γ / (8 * Real.pi * ε) = c⁻¹ by
      dsimp [c]; rw [inv_div],
    show (fun q ↦ rescaledVortexCurve Γ ε X q τ) = fun q ↦ X q (c * τ) from
      funext fun q ↦ rescaledVortexCurve_def Γ ε X q τ]
  exact ⟨fun h ↦ by rw [← inv_smul_smul₀ hc_ne (deriv _ _), h],
    fun h ↦ by rw [h, smul_inv_smul₀ hc_ne]⟩

/-- Physical translating straight antiparallel filament (`derivation.tex`, lines 155–158). -/
noncomputable def physicalStraightVortex (Γ r_c b s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  b • e₁ - ((Γ * b / (8 * Real.pi * (b ^ 2 + r_c ^ 2))) * t) • e₂ + s • e₃
lemma physicalStraightVortex_def (Γ r_c b s t : ℝ) : physicalStraightVortex Γ r_c b s t =
    b • e₁ - ((Γ * b / (8 * Real.pi * (b ^ 2 + r_c ^ 2))) * t) • e₂ + s • e₃ := by rfl

/-- Reference-state and non-vacuity verification on `physicalStraightVortex` (lines 155–158). -/
theorem physicalStraightVortex_satisfies_rescaled_pde {Γ ε r_c b : ℝ}
    (hΓ : Γ ≠ 0) (hε : ε ≠ 0) (hb : 0 < b) (s τ : ℝ) :
    let t := (8 * Real.pi * ε / Γ) * τ; let X := physicalStraightVortex Γ r_c b
    ‖deriv (fun q ↦ X q t) s‖ = 1 ∧ 0 < X s t 0 ^ 2 + r_c ^ 2 ∧
      SatisfiesAntiparallelVortexPDE ε r_c (rescaledVortexCurve Γ ε X) s τ := by
  intro t X
  have hXs : ∀ r, HasDerivAt (fun q ↦ X q t) e₃ r := fun r ↦
    (by simpa using (hasDerivAt_id' r).smul_const e₃ : HasDerivAt (fun q : ℝ ↦ q • e₃) e₃ r
      ).const_add (b • e₁ - ((Γ * b / (8 * Real.pi * (b ^ 2 + r_c ^ 2))) * t) • e₂)
  have hderiv_eq : deriv (fun q ↦ X q t) = fun _ ↦ e₃ := funext fun r ↦ (hXs r).deriv
  have hX0 : X s t 0 = b := by simp [X, physicalStraightVortex_def]
  set v : ℝ := Γ * b / (8 * Real.pi * (b ^ 2 + r_c ^ 2))
  have hXt : HasDerivAt (fun u ↦ X s u) ((-v) • e₂) t :=
    ((((by simpa using ((hasDerivAt_id' t).const_mul (-v)).smul_const e₂ :
      HasDerivAt (fun u : ℝ ↦ (-v * u) • e₂) ((-v) • e₂) t).const_add (b • e₁)).add_const
      (s • e₃)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        simp [X, physicalStraightVortex_def, v, sub_eq_add_neg, neg_mul, neg_smul]))
  refine ⟨by rw [hderiv_eq, norm_e₃], by rw [hX0]; positivity, ?_⟩
  rw [satisfiesAntiparallelVortexPDE_rescaledVortexCurve_iff hΓ hε
    (Y := fun q u ↦ reflectX1 (X q u)) (fun _ _ ↦ rfl) hXt.differentiableAt
    (hXs s).differentiableAt, hXt.deriv, liaVelocity_def, hderiv_eq, deriv_const,
    vec3Cross_zero_right, smul_zero, smul_zero, zero_add,
    asymptoticExternalVelocity_partner_eq hε (fun _ ↦ rfl) (hXs s).differentiableAt,
    interactionVelocity_def, interactionFactor_def, hderiv_eq, hX0, norm_e₃, vec3Cross_e₃_e₁,
    smul_smul]
  congr 1; have ⟨hpi, hb2⟩ : Real.pi ≠ 0 ∧ b ^ 2 + r_c ^ 2 ≠ 0 := ⟨Real.pi_ne_zero, by positivity⟩
  dsimp [v]; field_simp

/-- Full-width `[s - L, s + L]` logarithmic limit `-1 + ln(2 L A / ρ)` (lines 82, 85 vs 103). -/
theorem tendsto_selfInduction_log_asymptotic_fullWidth {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    Filter.Tendsto (fun ρ ↦ (1 / 2) * (-(2 * A / Real.sqrt (A ^ 2 + ρ ^ 2 / L ^ 2)) +
      Real.log ((Real.sqrt (A ^ 2 + ρ ^ 2 / L ^ 2) + A) /
        (Real.sqrt (A ^ 2 + ρ ^ 2 / L ^ 2) - A))) - (-1 + Real.log (2 * L * A / ρ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine (tendsto_selfInduction_log_asymptotic (mul_pos two_pos hL) hA).congr fun ρ ↦ ?_
  have h4 : 4 * (ρ ^ 2 / (2 * L) ^ 2) = ρ ^ 2 / L ^ 2 := by
    have := hL.ne'; field_simp; ring
  rw [h4]

/-- Local induction approximation velocity `\label{eq:vfe}` under adaptive cutoff
`L_{lia} = \tilde{L}_{lia} / ‖X_s(s)‖` (`derivation.tex`, lines 103–107). -/
noncomputable def vfeVelocity (Γ L_tilde ρ : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((Γ / (4 * Real.pi)) * (-1 + Real.log (L_tilde / ρ))) • liaVelocity X s

private lemma vfeVelocity_def (Γ L_tilde ρ : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : vfeVelocity Γ L_tilde ρ X s =
      ((Γ / (4 * Real.pi)) * (-1 + Real.log (L_tilde / ρ))) • liaVelocity X s := by rfl

/-- Substituting `\label{eq:epsilon}` into `\label{eq:vfe}` gives prefactor `Γ / (2 π ε)` rather
than `Γ / (8 π ε)` (`derivation.tex`, lines 103, 110). -/
theorem vfeVelocity_eq_smul_liaInteractionParam {Γ L_tilde ρ : ℝ}
    (hρ : 0 < ρ) (hL : Real.exp 1 * ρ < L_tilde)
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    vfeVelocity Γ L_tilde ρ X s =
      (Γ / (2 * Real.pi * liaInteractionParam L_tilde ρ)) • liaVelocity X s := by
  obtain ⟨hε, hlog⟩ := log_prefactor_eq_two_div_liaInteractionParam hρ hL
  rw [vfeVelocity_def, hlog]; congr 1
  have ⟨hpi, hε_ne⟩ : Real.pi ≠ 0 ∧ liaInteractionParam L_tilde ρ ≠ 0 := ⟨Real.pi_ne_zero, hε.ne'⟩
  field_simp; ring

/-- Exact Rosenhead cutoff limit on a straight antiparallel filament (`X(q) = b e₁ + q e₃`,
`Y(q) = reflectX1 (X q)`, zero Taylor truncation error): `\label{eq:external_flow}` converges to
`2 • asymptoticExternalVelocity` rather than `\label{eq:ext_velocity}` (`derivation.tex`,
lines 121–125 vs 131–142). -/
theorem tendsto_exactStraightRosenhead_atTop {Γ r_c b : ℝ} (hR : 0 < b ^ 2 + r_c ^ 2) (s : ℝ) :
    let X : ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ b • e₁ + q • e₃
    let Y : ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ reflectX1 (X q)
    let R₂ : ℝ := 2 * Real.sqrt (b ^ 2 + r_c ^ 2)
    Filter.Tendsto (fun α ↦ (Γ / (4 * Real.pi)) •
        ∫ q in (s - α * R₂)..(s + α * R₂), rosenheadIntegrand r_c (X s) Y q)
      Filter.atTop (nhds ((2 : ℝ) • asymptoticExternalVelocity Γ r_c X Y s)) := by
  intro X Y R₂
  have hY_eq : ∀ q, Y q = (-b) • e₁ + q • e₃ := fun q ↦ by
    apply vec3_ext <;> simp [Y, X]
  have hdY : ∀ q, deriv Y q = e₃ := fun q ↦ by
    rw [funext hY_eq]
    exact ((by simpa using (hasDerivAt_id' q).smul_const e₃ :
      HasDerivAt (fun r : ℝ ↦ r • e₃) e₃ q).const_add ((-b) • e₁)).deriv
  have hR₂_pos : 0 < R₂ := mul_pos two_pos (Real.sqrt_pos.mpr hR)
  have hR₂_sq : R₂ ^ 2 = 4 * (b ^ 2 + r_c ^ 2) := by
    dsimp [R₂]; rw [mul_pow, Real.sq_sqrt hR.le]; ring
  have hint_eq : ∀ q, rosenheadIntegrand r_c (X s) Y q =
      ((R₂ ^ 3)⁻¹ * ((1 + (q - s) ^ 2 * 1 ^ 2 / R₂ ^ 2) ^ ((3 : ℝ) / 2))⁻¹) •
        ((2 * b) • vec3Cross e₁ e₃) := fun q ↦ by
    have hsub : X s - Y q = (2 * b) • e₁ - (q - s) • e₃ := by
      rw [hY_eq q]; dsimp [X]; apply vec3_ext <;> simp; ring
    have hnorm : ‖X s - Y q‖ ^ 2 = 4 * b ^ 2 + (q - s) ^ 2 := by
      rw [hsub, norm_sq_vec3]; simp; ring
    have hden : 4 * r_c ^ 2 + ‖X s - Y q‖ ^ 2 =
        R₂ ^ 2 * (1 + (q - s) ^ 2 * 1 ^ 2 / R₂ ^ 2) := by
      rw [hnorm, hR₂_sq]; have := hR₂_pos.ne'; field_simp; ring
    have hrpow : (4 * r_c ^ 2 + ‖X s - Y q‖ ^ 2) ^ ((3 : ℝ) / 2) =
        R₂ ^ 3 * (1 + (q - s) ^ 2 * 1 ^ 2 / R₂ ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [hden, Real.mul_rpow (sq_nonneg _) (by positivity),
        show (R₂ ^ 2) ^ ((3 : ℝ) / 2) = R₂ ^ 3 by
          rw [← Real.rpow_natCast R₂ 2, ← Real.rpow_mul hR₂_pos.le]; norm_num]
    have hcr : vec3Cross (X s - Y q) (deriv Y q) = (2 * b) • vec3Cross e₁ e₃ := by
      rw [hsub, hdY q, vec3Cross_sub_left, vec3Cross_smul_left, vec3Cross_smul_left,
        vec3Cross_self, smul_zero, sub_zero]
    rw [rosenheadIntegrand_def, hrpow, hcr, mul_inv]
  have heval : ∀ α : ℝ, (Γ / (4 * Real.pi)) •
      (∫ q in (s - α * R₂)..(s + α * R₂), rosenheadIntegrand r_c (X s) Y q) =
      ((Γ * b / (8 * Real.pi * (b ^ 2 + r_c ^ 2))) *
        (2 * α * 1 / Real.sqrt (1 + α ^ 2 * 1 ^ 2))) • vec3Cross e₁ e₃ := fun α ↦ by
    simp_rw [hint_eq, smul_smul]
    rw [intervalIntegral.integral_smul_const, smul_smul]
    change (Γ / (4 * Real.pi) *
      (∫ q in (s - α * R₂)..(s + α * R₂),
        (R₂ ^ 3)⁻¹ * ((1 + (q - s) ^ 2 * 1 ^ 2 / R₂ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * (2 * b))) •
      vec3Cross e₁ e₃ = _
    simp_rw [show ∀ q, (R₂ ^ 3)⁻¹ * ((1 + (q - s) ^ 2 * 1 ^ 2 / R₂ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ *
        (2 * b) = ((2 * b) * (R₂ ^ 3)⁻¹) *
        ((1 + (q - s) ^ 2 * 1 ^ 2 / R₂ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ from fun _ ↦ by ring]
    rw [intervalIntegral.integral_const_mul, integral_linearizedRosenhead_kernel hR₂_pos 1 α s]
    congr 1
    have hR₂_cube : R₂ ^ 3 = 4 * (b ^ 2 + r_c ^ 2) * R₂ := by rw [pow_succ, hR₂_sq]
    have ⟨hpi, hD, hR₂_ne, hsq⟩ : Real.pi ≠ 0 ∧ b ^ 2 + r_c ^ 2 ≠ 0 ∧ R₂ ≠ 0 ∧
        Real.sqrt (1 + α ^ 2 * 1 ^ 2) ≠ 0 :=
      ⟨Real.pi_ne_zero, hR.ne', hR₂_pos.ne', (Real.sqrt_pos.mpr (by positivity)).ne'⟩
    rw [hR₂_cube]; field_simp; ring
  simp_rw [heval]
  have hasymp : (2 : ℝ) • asymptoticExternalVelocity Γ r_c X Y s =
      ((Γ * b / (8 * Real.pi * (b ^ 2 + r_c ^ 2))) * 2) • vec3Cross e₁ e₃ := by
    have hX0 : X s 0 = b := by simp [X]
    rw [asymptoticExternalVelocity_def, hX0, hdY s, norm_e₃, smul_smul]; congr 1; ring
  rw [hasymp]
  exact ((tendsto_const_nhds (x := Γ * b / (8 * Real.pi * (b ^ 2 + r_c ^ 2)))).mul
    (tendsto_linearizedRosenhead_factor_atTop zero_lt_one)).smul_const (vec3Cross e₁ e₃)

/-- Counterexample on a straight antiparallel pair (`Γ = 1`, `r_c = 1`, `b = 1`): the exact
cutoff limit of `\label{eq:external_flow}` differs from `\label{eq:ext_velocity}` by a factor of `2`
(`derivation.tex`, lines 121–125 vs 140–142). -/
theorem errata_external_flow_straight_counterexample :
    let X : ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ (1 : ℝ) • e₁ + q • e₃
    let Y : ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ reflectX1 (X q)
    let R₂ : ℝ := 2 * Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2)
    0 < X 0 0 ∧ ‖deriv X 0‖ = 1 ∧ ‖deriv Y 0‖ = 1 ∧
      Filter.Tendsto (fun α ↦ ((1 : ℝ) / (4 * Real.pi)) •
          ∫ q in (0 - α * R₂)..(0 + α * R₂), rosenheadIntegrand 1 (X 0) Y q)
        Filter.atTop (nhds ((2 : ℝ) • asymptoticExternalVelocity 1 1 X Y 0)) ∧
      (2 : ℝ) • asymptoticExternalVelocity 1 1 X Y 0 ≠
        asymptoticExternalVelocity 1 1 X Y 0 := by
  intro X Y R₂
  have hdX : HasDerivAt X e₃ 0 :=
    (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const e₃ :
      HasDerivAt (fun q : ℝ ↦ q • e₃) e₃ 0).const_add ((1 : ℝ) • e₁)
  have hnormX : ‖deriv X 0‖ = 1 := by rw [hdX.deriv, norm_e₃]
  have hnormY : ‖deriv Y 0‖ = 1 := by
    rw [norm_deriv_partner_eq (fun _ ↦ rfl) hdX.differentiableAt, hnormX]
  refine ⟨by simp [X], hnormX, hnormY,
    tendsto_exactStraightRosenhead_atTop (by norm_num) 0, ?_⟩
  intro h2
  have hsub := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h2
  have hdY : deriv Y 0 = e₃ := by
    dsimp only [Y]; rw [deriv_reflectX1 hdX.differentiableAt, hdX.deriv]
    apply vec3_ext <;> simp
  have hv1 : asymptoticExternalVelocity 1 1 X Y 0 1 = -(1 / (16 * Real.pi)) := by
    rw [asymptoticExternalVelocity_def, hdY, norm_e₃]; simp [X]; ring
  rw [PiLp.smul_apply, smul_eq_mul, hv1] at hsub
  have := Real.pi_ne_zero; field_simp at hsub; linarith

/-- Repaired time-rescaling equivalence: with `ε_eff = 1 / (-1 + ln(\tilde{L}_{lia} / ρ))`
(`= liaInteractionParam L_tilde ρ / 2`) and `[t] = 4 π ε_eff / Γ` (`= 2 π ε / Γ`), summing
`\label{eq:vfe}` (`vfeVelocity`) with the exact factor-of-`2` external velocity
`2 • asymptoticExternalVelocity` yields `SatisfiesAntiparallelVortexPDE ε_eff r_c`. -/
theorem repaired_rescaled_vortexPDE_iff
    {Γ L_tilde ρ r_c : ℝ} {X Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s τ : ℝ}
    (hΓ : Γ ≠ 0) (hρ : 0 < ρ) (hL : Real.exp 1 * ρ < L_tilde)
    (hY : ∀ q t, Y q t = reflectX1 (X q t))
    (hXt : DifferentiableAt ℝ (fun u ↦ X s u)
      ((4 * Real.pi * (liaInteractionParam L_tilde ρ / 2) / Γ) * τ))
    (hXs : DifferentiableAt ℝ
      (fun q ↦ X q ((4 * Real.pi * (liaInteractionParam L_tilde ρ / 2) / Γ) * τ)) s) :
    let ε_eff := liaInteractionParam L_tilde ρ / 2
    let c := 4 * Real.pi * ε_eff / Γ
    SatisfiesAntiparallelVortexPDE ε_eff r_c (fun q τ' ↦ X q (c * τ')) s τ ↔
      deriv (fun u ↦ X s u) (c * τ) =
        vfeVelocity Γ L_tilde ρ (fun q ↦ X q (c * τ)) s +
          (2 : ℝ) • asymptoticExternalVelocity Γ r_c (fun q ↦ X q (c * τ))
            (fun q ↦ Y q (c * τ)) s := by
  intro ε_eff c
  obtain ⟨hε, _⟩ := log_prefactor_eq_two_div_liaInteractionParam hρ hL
  have hε_eff : ε_eff ≠ 0 := div_ne_zero hε.ne' two_ne_zero
  have hc_ne : c ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hε_eff) hΓ
  have hchain : HasDerivAt (fun τ' ↦ X s (c * τ')) (c • deriv (fun u ↦ X s u) (c * τ)) τ :=
    hXt.hasDerivAt.scomp τ (by simpa using (hasDerivAt_id' τ).const_mul c)
  have hvfe : vfeVelocity Γ L_tilde ρ (fun q ↦ X q (c * τ)) s =
      c⁻¹ • liaVelocity (fun q ↦ X q (c * τ)) s := by
    rw [vfeVelocity_eq_smul_liaInteractionParam hρ hL]
    congr 1; dsimp [c, ε_eff]
    have ⟨hpi, hε_ne⟩ : Real.pi ≠ 0 ∧ liaInteractionParam L_tilde ρ ≠ 0 := ⟨Real.pi_ne_zero, hε.ne'⟩
    field_simp; ring
  have hext : (2 : ℝ) • asymptoticExternalVelocity Γ r_c (fun q ↦ X q (c * τ))
        (fun q ↦ Y q (c * τ)) s =
      c⁻¹ • interactionVelocity ε_eff r_c (fun q ↦ X q (c * τ)) s := by
    rw [asymptoticExternalVelocity_partner_eq hε_eff (fun q ↦ hY q (c * τ)) hXs, smul_smul]
    congr 1; dsimp [c]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  rw [satisfiesAntiparallelVortexPDE_iff, hchain.deriv, hvfe, hext, ← smul_add,
    ← antiparallelFilamentRHS_def]
  exact ⟨fun h ↦ by rw [← inv_smul_smul₀ hc_ne (deriv _ _), h],
    fun h ↦ by rw [h, smul_inv_smul₀ hc_ne]⟩

/-- Smooth `2π`-periodic counterexample (`Γ = 1`, `r_c = 1`, `ρ = 1`, `\tilde{L}_{lia} = e³`, so
`liaInteractionParam = 1`): a curve evolving at `(0, 0)` by the literal sum of `\label{eq:vfe}` and
`\label{eq:ext_velocity}` fails `SatisfiesAntiparallelVortexPDE` after rescaling time by
`[t] = 8 π ε / Γ` (`derivation.tex`, lines 103, 110, 146–152). -/
theorem errata_vfe_rescaled_prefactor_counterexample :
    ∃ X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ⊤ (Function.uncurry X) ∧
      (∀ t, Function.Periodic (fun s ↦ X s t) (2 * Real.pi)) ∧
      0 < X 0 0 0 ∧
      ‖deriv (fun q ↦ X q 0) 0‖ = 1 ∧
      deriv (fun u ↦ X 0 u) 0 =
        vfeVelocity 1 (Real.exp 3) 1 (fun q ↦ X q 0) 0 +
          asymptoticExternalVelocity 1 1 (fun q ↦ X q 0) (fun q ↦ reflectX1 (X q 0)) 0 ∧
      ¬ SatisfiesAntiparallelVortexPDE (liaInteractionParam (Real.exp 3) 1) 1
          (rescaledVortexCurve 1 (liaInteractionParam (Real.exp 3) 1) X) 0 0 := by
  let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s t ↦ (2 + Real.cos s) • e₁ + Real.sin s • e₂ + ((43 / (80 * Real.pi)) * t) • e₃
  have hε1 : liaInteractionParam (Real.exp 3) 1 = 1 := by
    rw [liaInteractionParam_def, div_one, Real.log_exp]; norm_num
  have hX_s : ∀ q, HasDerivAt (fun r ↦ X r 0) ((-Real.sin q) • e₁ + Real.cos q • e₂) q := fun q ↦ by
    have h1 := ((Real.hasDerivAt_cos q).const_add 2).smul_const e₁
    have h2 := (Real.hasDerivAt_sin q).smul_const e₂
    exact ((h1.add h2).add_const (((43 / (80 * Real.pi)) * (0 : ℝ)) • e₃)).congr_deriv (by simp)
  have hdX_eq : deriv (fun r ↦ X r 0) = fun q ↦ (-Real.sin q) • e₁ + Real.cos q • e₂ :=
    funext fun q ↦ (hX_s q).deriv
  have hdX0 : deriv (fun r ↦ X r 0) 0 = e₂ := by rw [hdX_eq]; simp
  have hd2X0 : deriv (deriv (fun r ↦ X r 0)) 0 = -e₁ := by
    rw [hdX_eq]
    have hd2 : HasDerivAt (fun q ↦ (-Real.sin q) • e₁ + Real.cos q • e₂) (-e₁) 0 := by
      have h1 : HasDerivAt (fun q ↦ (-Real.sin q) • e₁) ((-Real.cos 0) • e₁) 0 :=
        ((Real.hasDerivAt_sin 0).neg).smul_const e₁
      have h2 : HasDerivAt (fun q ↦ Real.cos q • e₂) ((-Real.sin 0) • e₂) 0 :=
        (Real.hasDerivAt_cos 0).smul_const e₂
      exact (h1.add h2).congr_deriv (by simp)
    exact hd2.deriv
  have hlia0 : liaVelocity (fun q ↦ X q 0) 0 = e₃ := by
    rw [liaVelocity_def, hdX0, hd2X0, norm_e₂, vec3Cross_neg_right, vec3Cross_anticomm e₂ e₁,
      vec3Cross_e₁_e₂, neg_neg]; simp
  have hvfe0 : vfeVelocity 1 (Real.exp 3) 1 (fun q ↦ X q 0) 0 = (1 / (2 * Real.pi)) • e₃ := by
    rw [vfeVelocity_eq_smul_liaInteractionParam zero_lt_one (by simp), hε1, hlia0]
    congr 1; ring
  have hint0 : interactionVelocity 1 1 (fun q ↦ X q 0) 0 = (3 / 10 : ℝ) • e₃ := by
    have hX00 : X 0 0 0 = 3 := by simp [X]; norm_num
    rw [interactionVelocity_def, interactionFactor_def, hX00, hdX0, norm_e₂,
      vec3Cross_anticomm e₂ e₁, vec3Cross_e₁_e₂, smul_neg, neg_smul, neg_neg]
    congr 1; norm_num
  have hext0 : asymptoticExternalVelocity 1 1 (fun q ↦ X q 0) (fun q ↦ reflectX1 (X q 0)) 0 =
      (3 / (80 * Real.pi)) • e₃ := by
    rw [asymptoticExternalVelocity_partner_eq (ε := 1) one_ne_zero (fun _ ↦ rfl)
      (hX_s 0).differentiableAt, hint0, smul_smul]
    congr 1; ring
  have hXt0 : HasDerivAt (fun u ↦ X 0 u) ((43 / (80 * Real.pi)) • e₃) 0 := by
    have ht := ((hasDerivAt_id' (0 : ℝ)).const_mul (43 / (80 * Real.pi))).smul_const e₃
    exact (((hasDerivAt_const (0 : ℝ) ((2 + Real.cos 0) • e₁ + Real.sin 0 • e₂)).add
      ht).congr_deriv (by simp))
  refine ⟨X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (2 + Real.cos p.1) • e₁) :=
      (contDiff_const.add (Real.contDiff_cos.comp contDiff_fst)).smul contDiff_const
    have hc2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sin p.1 • e₂) :=
      (Real.contDiff_sin.comp contDiff_fst).smul contDiff_const
    have hc3 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ((43 / (80 * Real.pi)) * p.2) • e₃) :=
      (contDiff_const.mul contDiff_snd).smul contDiff_const
    exact (hc1.add hc2).add hc3
  · intro t s
    dsimp [X]; rw [Real.cos_periodic s, Real.sin_periodic s]
  · simp [X]; norm_num
  · rw [hdX0, norm_e₂]
  · rw [hXt0.deriv, hvfe0, hext0, ← add_smul]
    congr 1; have := Real.pi_ne_zero; field_simp; ring
  · rw [hε1, satisfiesAntiparallelVortexPDE_iff]
    have hresc_t : HasDerivAt (fun τ ↦ rescaledVortexCurve 1 1 X 0 τ) ((43 / 10 : ℝ) • e₃) 0 := by
      have hc : HasDerivAt (fun τ : ℝ ↦ (8 * Real.pi * 1 / 1) * τ) (8 * Real.pi * 1 / 1) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (8 * Real.pi * 1 / 1)
      have hXt_at : HasDerivAt (fun u ↦ X 0 u) ((43 / (80 * Real.pi)) • e₃)
          ((8 * Real.pi * 1 / 1) * 0) := by simpa using hXt0
      refine (hXt_at.scomp 0 hc).congr_deriv ?_
      rw [smul_smul]; congr 1
      have := Real.pi_ne_zero; field_simp; ring
    have hresc_s : (fun q ↦ rescaledVortexCurve 1 1 X q 0) = fun q ↦ X q 0 :=
      funext fun q ↦ by simp [rescaledVortexCurve_def]
    rw [hresc_t.deriv, hresc_s, antiparallelFilamentRHS_def, hlia0, hint0]
    intro heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    simp at h2; norm_num at h2


end Papers.arxiv_2305_08613

end
