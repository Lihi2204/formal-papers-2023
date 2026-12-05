module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo,
"Characterization of Singular Arcs in Spacecraft Trajectory Optimization", arXiv:2311.04123
(2023-11-07), https://arxiv.org/abs/2311.04123. Original paper copyright (c) 2023 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_04123.SingularSurface

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Closed-Form Singular Thrust Control and Degeneracy Classification

Formalization of Theorem 2 (`\label{theorem2}`, parts 1 and 2(a)–(b)) in Morelli, Giordano,
Bonalli, and Topputo, *Characterization of Singular Arcs in Spacecraft Trajectory Optimization*
(`03_strategy.tex`, `arXiv:2311.04123`).

## Main declarations

- `singularDenomA`, `singularAuxD`, `singularNumB`, `singularControlAction`: closed-form
  denominator $A(\beta)$, auxiliary second-derivative term $D(\|r\|, e, \theta, \beta, s)$,
  numerator $B(\|r\|, \beta, e, \theta, m, s)$, and singular throttle feedback
  $c_s = B / A$ (Eqs. (504)–(539)).
- `gauss_variational_H1_add_H2_eq`, `singular_arc_alpha_second_deriv`,
  `singular_arc_beta_second_deriv`: Gauss variational cancellation $H_1 + H_2 = \sin\beta / \|r\|$
  and exact second derivatives $\ddot{\alpha}, \ddot{\beta}$ (Eqs. (488)–(507)).
- `theorem2_part1_singular_control`: closed-form singular throttle formula
  $c(t) = B(\|r(t)\|, \beta(t), e, \theta(t), m(t), s) / A(\beta(t))$ whenever $A(\beta(t)) \ne 0$
  (`\label{theorem2}`, part 1).
- `theorem2_part2_denom_zero_iff`, `theorem2_part2_cos_eq_zero_of_one_sub_three_cos_sq_nonneg`,
  `theorem2_part2_ecc_or_sin_trueAnomaly_eq_zero`, `theorem2_part2a_circular_gauss_edot`,
  `theorem2_part2a_circular_subinterval`, `theorem2_part2b_apsis_isolated`,
  `theorem2_part2a_circular_witness`: full classification of $A(\beta) = 0$ on the singular
  surface (`\label{theorem2}`, part 2(a)–(b)).

## Source correspondence

- `03_strategy.tex` (`arXiv:2311.04123`):
  - `\label{theorem2}` (lines 18–32, proof lines 354–578, Eqs. (358)–(576)).

## Formalization Notes

See `README.md#formalization-notes`:
- In Eqs. (380)–(383), (504), and (533)–(536) of `03_strategy.tex`, differentiating $D_3 = 0$ and
  solving for $\ddot{\beta}$ and $B$ omits a factor of $(\mathbf{r}\cdot\mathbf{v})^2 / \|r\|^2$
  in passing from Eq. (364) to Eq. (381) and flips ${\color{red}\pm}$ to ${\color{red}\mp}$ in the
  leading fraction of $D$ (Eq. (504)). `singularAuxD` and `singularNumB` formalize the exact
  third-derivative expressions from $\dot{D}_3 = 0$.
- In Theorem 2.2 (lines 25, 28) and Eq. (556), $\sin\theta = 0$ on $\mathbb{R}$ corresponds to
  $\theta = k\pi$ ($k \in \mathbb{Z}$, covering both periapsis and apoapsis), rather than only
  $\theta = 2k\pi$.
-/

@[expose] public section

namespace Papers.arxiv_2311_04123

open Dynamics
open scoped InnerProductSpace Topology

/-! ### Closed-form singular throttle expressions (`A`, `D`, `B`, `c_s`) -/

section SingularControlFormulas

/-- Denominator $A(\beta) = (1 - 3\cos^2\beta)\cos\beta + 2\cos\beta\sin^2\beta$ in Theorem 2
(Eq. (527)). -/
noncomputable def singularDenomA (β : ℝ) : ℝ :=
  (1 - 3 * (Real.cos β) ^ 2) * Real.cos β + 2 * Real.cos β * (Real.sin β) ^ 2

/-- Definitional formula for `singularDenomA`. -/
lemma singularDenomA_def (β : ℝ) :
    singularDenomA β =
      (1 - 3 * (Real.cos β) ^ 2) * Real.cos β + 2 * Real.cos β * (Real.sin β) ^ 2 := rfl

/-- Factored form `A(β) = cos β * (-2 + 5 sin^2 β)` (Eq. (549)). -/
theorem singularDenomA_eq_cos_mul (β : ℝ) :
    singularDenomA β = Real.cos β * (-2 + 5 * (Real.sin β) ^ 2) := by
  rw [singularDenomA_def]
  have hsc : (Real.cos β) ^ 2 = 1 - (Real.sin β) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq β]
  rw [hsc]; ring

/-- Factored form `A(β) = cos β * (3 - 5 cos^2 β)`. -/
theorem singularDenomA_eq_cos_mul_cos_sq (β : ℝ) :
    singularDenomA β = Real.cos β * (3 - 5 * (Real.cos β) ^ 2) := by
  rw [singularDenomA_def]
  have hsc : (Real.sin β) ^ 2 = 1 - (Real.cos β) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq β]
  rw [hsc]; ring

/-- Auxiliary acceleration term $D(\|r\|, e, \theta, \beta, s_{\text{red}})$ in
$\ddot{\beta} = D - c \frac{T_{\max}}{m} \frac{\sin\beta}{\|r\|}$ (Eq. (504)). -/
noncomputable def singularAuxD (μ rNorm e θ β sRed : ℝ) : ℝ :=
  sRed *
    ((6 * Real.cos β * Real.sin β *
        Real.sqrt (μ ^ 3 / rNorm ^ 3 * (1 + e * Real.cos θ)) *
        (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ))) -
      3 * Real.sqrt (μ ^ 3 / rNorm ^ 3) *
        (e * Real.sin θ / Real.sqrt (1 + e * Real.cos θ)) *
        (1 - 3 * (Real.cos β) ^ 2)) /
    (2 * Real.sqrt (μ * rNorm ^ 3 * (1 - 3 * (Real.cos β) ^ 2)))) +
  2 * (μ / rNorm ^ 3) * e * Real.sin θ

/-- Definitional formula for `singularAuxD`. -/
lemma singularAuxD_def (μ rNorm e θ β sRed : ℝ) :
    singularAuxD μ rNorm e θ β sRed =
      sRed *
        ((6 * Real.cos β * Real.sin β *
            Real.sqrt (μ ^ 3 / rNorm ^ 3 * (1 + e * Real.cos θ)) *
            (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ))) -
          3 * Real.sqrt (μ ^ 3 / rNorm ^ 3) *
            (e * Real.sin θ / Real.sqrt (1 + e * Real.cos θ)) *
            (1 - 3 * (Real.cos β) ^ 2)) /
        (2 * Real.sqrt (μ * rNorm ^ 3 * (1 - 3 * (Real.cos β) ^ 2)))) +
      2 * (μ / rNorm ^ 3) * e * Real.sin θ := rfl

/-- Numerator $B(\|r\|, \beta, e, \theta, m, s_{\text{red}})$ of the singular throttle feedback
law (Eq. (533)). -/
noncomputable def singularNumB (P : SpacecraftParams)
    (rNorm β e θ m sRed : ℝ) : ℝ :=
  rNorm * (m / P.Tmax) *
    (sRed * (2 * P.mu / rNorm ^ 3) * Real.sqrt (1 - 3 * (Real.cos β) ^ 2) *
        ((Real.cos β) ^ 2 - (Real.sin β) ^ 2) * Real.sqrt (1 + e * Real.cos θ) *
        (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ))) -
      (P.mu / rNorm ^ 3) * (e ^ 2 * (Real.sin θ) ^ 2 / (1 + e * Real.cos θ)) *
        (1 - 3 * (Real.cos β) ^ 2) -
      (P.mu / rNorm ^ 3) * (1 - 3 * (Real.cos β) ^ 2) *
        (((1 + e * Real.cos θ) ^ 2 + e ^ 2 * (Real.sin θ) ^ 2) / (1 + e * Real.cos θ) - 1) +
      2 * (P.mu / rNorm ^ 3) * ((Real.cos β) ^ 2 - (Real.sin β) ^ 2) *
        (1 + e * Real.cos θ) *
        (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ))) ^ 2 +
      2 * (Real.cos β * Real.sin β -
        sRed * Real.sqrt (1 - 3 * (Real.cos β) ^ 2) *
          (e * Real.sin θ / Real.sqrt (1 + e * Real.cos θ))) *
        (singularAuxD P.mu rNorm e θ β sRed - 2 * (P.mu / rNorm ^ 3) * e * Real.sin θ) +
      2 * Real.cos β * Real.sin β * singularAuxD P.mu rNorm e θ β sRed)

/-- Definitional formula for `singularNumB`. -/
lemma singularNumB_def (P : SpacecraftParams) (rNorm β e θ m sRed : ℝ) :
    singularNumB P rNorm β e θ m sRed =
      rNorm * (m / P.Tmax) *
        (sRed * (2 * P.mu / rNorm ^ 3) * Real.sqrt (1 - 3 * (Real.cos β) ^ 2) *
            ((Real.cos β) ^ 2 - (Real.sin β) ^ 2) * Real.sqrt (1 + e * Real.cos θ) *
            (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ))) -
          (P.mu / rNorm ^ 3) * (e ^ 2 * (Real.sin θ) ^ 2 / (1 + e * Real.cos θ)) *
            (1 - 3 * (Real.cos β) ^ 2) -
          (P.mu / rNorm ^ 3) * (1 - 3 * (Real.cos β) ^ 2) *
            (((1 + e * Real.cos θ) ^ 2 + e ^ 2 * (Real.sin θ) ^ 2) / (1 + e * Real.cos θ) - 1) +
          2 * (P.mu / rNorm ^ 3) * ((Real.cos β) ^ 2 - (Real.sin β) ^ 2) *
            (1 + e * Real.cos θ) *
            (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ))) ^ 2 +
          2 * (Real.cos β * Real.sin β -
            sRed * Real.sqrt (1 - 3 * (Real.cos β) ^ 2) *
              (e * Real.sin θ / Real.sqrt (1 + e * Real.cos θ))) *
            (singularAuxD P.mu rNorm e θ β sRed - 2 * (P.mu / rNorm ^ 3) * e * Real.sin θ) +
          2 * Real.cos β * Real.sin β * singularAuxD P.mu rNorm e θ β sRed) := rfl

/-- Closed-form singular thrust throttle feedback $c_s = B / A$ (Eq. (521)). -/
noncomputable def singularControlAction (P : SpacecraftParams)
    (rNorm β e θ m sRed : ℝ) : ℝ :=
  singularNumB P rNorm β e θ m sRed / singularDenomA β

/-- Definitional formula for `singularControlAction`. -/
lemma singularControlAction_def (P : SpacecraftParams) (rNorm β e θ m sRed : ℝ) :
    singularControlAction P rNorm β e θ m sRed =
      singularNumB P rNorm β e θ m sRed / singularDenomA β := rfl

end SingularControlFormulas

/-! ### Gauss variational second derivatives of `α` and `β` -/

section SecondDerivatives

/-- Algebraic cancellation $H_1(\|r\|, e, \theta, \beta) + H_2(\|r\|, e, \theta, \beta) =
\frac{\sin\beta}{\|r\|}$ in the Gauss variational expansion of $\ddot{\alpha}$
(Eqs. (488)–(495)). -/
theorem gauss_variational_H1_add_H2_eq {rNorm e θ β : ℝ}
    (hr : rNorm ≠ 0) (h1c : 1 + e * Real.cos θ ≠ 0) :
    (1 / (2 * rNorm)) *
        (Real.cos θ * Real.sin θ * Real.cos β +
          (Real.cos θ) ^ 2 * (2 + e * Real.cos θ) / (1 + e * Real.cos θ) * Real.sin β +
          e * Real.cos θ / (1 + e * Real.cos θ) * Real.sin β) +
      (1 / (2 * rNorm)) *
        (-Real.cos θ * Real.sin θ * Real.cos β +
          (Real.sin θ) ^ 2 * (2 + e * Real.cos θ) / (1 + e * Real.cos θ) * Real.sin β) =
      Real.sin β / rNorm := by
  have h1 :
      (1 / (2 * rNorm)) *
          (Real.cos θ * Real.sin θ * Real.cos β +
            (Real.cos θ) ^ 2 * (2 + e * Real.cos θ) / (1 + e * Real.cos θ) * Real.sin β +
            e * Real.cos θ / (1 + e * Real.cos θ) * Real.sin β) +
        (1 / (2 * rNorm)) *
          (-Real.cos θ * Real.sin θ * Real.cos β +
            (Real.sin θ) ^ 2 * (2 + e * Real.cos θ) / (1 + e * Real.cos θ) * Real.sin β) =
      (((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) * (2 + e * Real.cos θ) + e * Real.cos θ) *
        Real.sin β / (2 * rNorm * (1 + e * Real.cos θ)) := by
    field_simp [hr, h1c]; ring
  rw [h1, Real.cos_sq_add_sin_sq]
  field_simp [hr, h1c]; ring

private lemma planarCross_unit_angles (a b : ℝ) :
    planarCross !₂[Real.cos a, Real.sin a] !₂[Real.cos (a + b), Real.sin (a + b)] =
      Real.sin b := by
  rw [planarCross_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_add, Real.cos_add]
  linear_combination Real.sin b * Real.cos_sq_add_sin_sq a

private lemma inner_unit_angles (a b : ℝ) :
    ⟪!₂[Real.cos a, Real.sin a], !₂[Real.cos (a + b), Real.sin (a + b)]⟫_ℝ = Real.cos b := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cos_add, Real.sin_add]
  linear_combination Real.cos b * Real.cos_sq_add_sin_sq a

private lemma radial_transverse_thrust_of_singular
    {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m c pm α β : ℝ → ℝ} {I : Set ℝ}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    {t : ℝ} (ht : t ∈ I) :
    radialPerturb (r t) (planarThrustAccel P m c n t) =
        (P.Tmax * c t / m t) * Real.cos (β t) ∧
      transversePerturb (r t) (planarThrustAccel P m c n t) =
        (P.Tmax * c t / m t) * Real.sin (β t) := by
  have hr_ne : r t ≠ 0 := (h.2.2.1 t ht).1
  have hrn_ne : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr_ne
  rcases eq_or_lt_of_le (h.2.2.2.2.1 t ht).1.1 with hc0 | hc_pos
  · have ha0 : planarThrustAccel P m c n t = 0 := by
      rw [planarThrustAccel_def, ← hc0]; simp
    rw [ha0, ← hc0]
    simp [radialPerturb_def, transversePerturb_def]
  · have hr_eq : r t = ‖r t‖ • !₂[Real.cos (α t), Real.sin (α t)] := by
      rw [← hα t ht, smul_inv_smul₀ hrn_ne]
    have hn_eq : n t = !₂[Real.cos (α t + β t), Real.sin (α t + β t)] := by
      rw [(h.thrustDir_eq_normalize_pv ht).2 hc_pos, hβ t ht]
    have hrad : radialPerturb (r t) (planarThrustAccel P m c n t) =
        (P.Tmax * c t / m t) * Real.cos (β t) := by
      rw [radialPerturb_def, planarThrustAccel_def, real_inner_smul_right]
      conv_lhs => rw [hr_eq, hn_eq]
      rw [real_inner_smul_left, inner_unit_angles, ← hr_eq]
      field_simp [hrn_ne]
    have htrans : transversePerturb (r t) (planarThrustAccel P m c n t) =
        (P.Tmax * c t / m t) * Real.sin (β t) := by
      rw [transversePerturb_def, planarThrustAccel_def, planarCross_smul_right]
      conv_lhs => rw [hr_eq, hn_eq]
      rw [planarCross_smul_left, planarCross_unit_angles, ← hr_eq]
      field_simp [hrn_ne]
    exact ⟨hrad, htrans⟩

/-- **Polar angular acceleration along a planar singular extremal (Eq. (498))**:
`α'' = -2 (μ / ‖r t‖^3) e sin(θ t) + (c t * T_max / m t) * (sin(β t) / ‖r t‖)`. -/
theorem singular_arc_alpha_second_deriv
    {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m c pm α β θ : ℝ → ℝ} {I : Set ℝ}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hθ : IsTrueAnomalyOn P.mu r v θ I)
    {t : ℝ} (ht_mem : I ∈ 𝓝 t) {α' : ℝ → ℝ} {α'' : ℝ}
    (hα_ev : ∀ᶠ s in 𝓝 t, HasDerivAt α (α' s) s) (hα'' : HasDerivAt α' α'' t) :
    let e := eccentricity P.mu (r t) (v t)
    α'' = -2 * (P.mu / ‖r t‖ ^ 3) * e * Real.sin (θ t) +
      (c t * P.Tmax / m t) * (Real.sin (β t) / ‖r t‖) := by
  intro e
  have ht : t ∈ I := mem_of_mem_nhds ht_mem
  have hdir_ev : ∀ᶠ s in 𝓝 t, ‖r s‖⁻¹ • r s = !₂[Real.cos (α s), Real.sin (α s)] :=
    Filter.eventually_of_mem ht_mem fun s hs ↦ hα s hs
  obtain ⟨_, hα'_der⟩ := hasDerivAt_polarAngle_rate_of_mem_nhds P.mu_ne_zero
    h.2.2.1.toPerturbedKeplerSol ht_mem hα_ev hdir_ev
  have heq : α'' = -2 * P.mu / ‖r t‖ ^ 3 * eccentricitySin P.mu (r t) (v t) +
      transversePerturb (r t) (planarThrustAccel P m c n t) / ‖r t‖ :=
    hα''.unique hα'_der
  obtain ⟨_, hsin_e⟩ := hθ t ht
  obtain ⟨_, htrans⟩ := radial_transverse_thrust_of_singular h hα hβ ht
  rw [heq, hsin_e, htrans]; ring

/-- **Thrust-angle second derivative along a planar singular extremal (Eq. (506))**:
when `0 < 1 - 3 * cos^2 (β t)` and `α' t + β' t = sRed * √(μ / ‖r t‖^3 * (1 - 3 * cos^2 (β t)))`,
`β'' = singularAuxD P.mu ‖r t‖ e (θ t) (β t) sRed - (c t * P.Tmax / m t) * (sin(β t) / ‖r t‖)`. -/
theorem singular_arc_beta_second_deriv
    {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m c pm α β θ : ℝ → ℝ} {I : Set ℝ}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hθ : IsTrueAnomalyOn P.mu r v θ I)
    {t : ℝ} (ht_mem : I ∈ 𝓝 t) {α' β' : ℝ → ℝ} {α'' β'' : ℝ}
    (hα_ev : ∀ᶠ s in 𝓝 t, HasDerivAt α (α' s) s)
    (hβ_ev : ∀ᶠ s in 𝓝 t, HasDerivAt β (β' s) s)
    (hα'' : HasDerivAt α' α'' t) (hβ'' : HasDerivAt β' β'' t)
    (hh : 0 < specificAngMom (r t) (v t))
    (htrig_pos : 0 < 1 - 3 * (Real.cos (β t)) ^ 2) :
    let e := eccentricity P.mu (r t) (v t)
    ∃ sRed ∈ ({-1, 1} : Set ℝ),
      α' t + β' t = sRed * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) ∧
      α'' + β'' = singularAuxD P.mu ‖r t‖ e (θ t) (β t) sRed -
        2 * (P.mu / ‖r t‖ ^ 3) * e * Real.sin (θ t) ∧
      β'' = singularAuxD P.mu ‖r t‖ e (θ t) (β t) sRed -
        (c t * P.Tmax / m t) * (Real.sin (β t) / ‖r t‖) := by
  intro e
  have ht : t ∈ I := mem_of_mem_nhds ht_mem
  have hr_ne : r t ≠ 0 := (h.2.2.1 t ht).1
  have hrn_pos : 0 < ‖r t‖ := norm_pos_iff.mpr hr_ne
  have hrn_ne : ‖r t‖ ≠ 0 := hrn_pos.ne'
  obtain ⟨h1c_pos, _, hrv, sRed, hsRed_mem, hab_eq, hβ'_eq⟩ :=
    singular_arc_beta_deriv_signed h hα hβ hθ ht_mem hα_ev.self_of_nhds hβ_ev.self_of_nhds hh
  let F2 : ℝ → ℝ := fun s ↦
    -‖r s‖ ^ 3 * (α' s + β' s) ^ 2 + P.mu * (1 - 3 * (Real.cos (β s)) ^ 2)
  have hF2_ev : ∀ᶠ s in 𝓝 t, F2 s = 0 := by
    filter_upwards [ht_mem, hα_ev, hβ_ev] with s hs hαs hβs
    exact lemma3_singular_arc_rate_sq h hα hβ hs hαs hβs
  have hd_r3 : HasDerivAt (fun s ↦ ‖r s‖ ^ 3) (3 * ‖r t‖ * ⟪r t, v t⟫_ℝ) t := by
    have hnr := hasDerivAt_norm_of_ne_zero (h.2.2.1 t ht).2.2.1 hr_ne
    refine (hnr.pow 3).congr_deriv ?_
    norm_num; field_simp [hrn_ne]
  have hd_ab2 : HasDerivAt (fun s ↦ (α' s + β' s) ^ 2)
      (2 * (α' t + β' t) * (α'' + β'')) t := by
    refine ((hα''.add hβ'').pow 2).congr_deriv ?_
    norm_num
  have hd_trig : HasDerivAt (fun s ↦ 1 - 3 * (Real.cos (β s)) ^ 2)
      (6 * Real.cos (β t) * Real.sin (β t) * β' t) t := by
    have hc : HasDerivAt (fun s ↦ Real.cos (β s)) (-Real.sin (β t) * β' t) t :=
      (Real.hasDerivAt_cos (β t)).comp t hβ_ev.self_of_nhds
    refine (((hc.pow 2).const_mul 3).const_sub (1 : ℝ)).congr_deriv ?_; ring
  have hd_F2 : HasDerivAt F2
      (-3 * ‖r t‖ * ⟪r t, v t⟫_ℝ * (α' t + β' t) ^ 2 -
        2 * ‖r t‖ ^ 3 * (α' t + β' t) * (α'' + β'') +
        6 * P.mu * Real.cos (β t) * Real.sin (β t) * β' t) t := by
    refine (((hd_r3.neg.mul hd_ab2).add (hd_trig.const_mul P.mu))).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  have hD2_dot : -3 * ‖r t‖ * ⟪r t, v t⟫_ℝ * (α' t + β' t) ^ 2 -
      2 * ‖r t‖ ^ 3 * (α' t + β' t) * (α'' + β'') +
      6 * P.mu * Real.cos (β t) * Real.sin (β t) * β' t = 0 :=
    (hd_F2.congr_of_eventuallyEq (Filter.EventuallyEq.symm hF2_ev)).unique
      (hasDerivAt_const t (0 : ℝ))
  have hsRed_sq : sRed ^ 2 = 1 := by
    rcases hsRed_mem with rfl | rfl <;> norm_num
  have hsRed_ne : sRed ≠ 0 := by
    rcases hsRed_mem with rfl | rfl <;> norm_num
  have h1c_pos' : 0 < 1 + e * Real.cos (θ t) := h1c_pos
  have hrad_pos : 0 < P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) :=
    mul_pos (div_pos P.mu_pos (pow_pos hrn_pos 3)) htrig_pos
  have hab_ne : α' t + β' t ≠ 0 := by
    rw [hab_eq]; exact mul_ne_zero hsRed_ne (Real.sqrt_pos.mpr hrad_pos).ne'
  have hsq_ab : (α' t + β' t) ^ 2 = P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) := by
    rw [hab_eq, mul_pow, hsRed_sq, one_mul, Real.sq_sqrt hrad_pos.le]
  have hden_pos : 0 < 2 * Real.sqrt (P.mu * ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) :=
    mul_pos two_pos (Real.sqrt_pos.mpr
      (mul_pos (mul_pos P.mu_pos (pow_pos hrn_pos 3)) htrig_pos))
  have hden_rel : 2 * ‖r t‖ ^ 3 * (α' t + β' t) =
      sRed * (2 * Real.sqrt (P.mu * ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2))) := by
    rw [hab_eq]
    have hnn1 : 0 ≤ P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) := hrad_pos.le
    have hnn2 : 0 ≤ P.mu * ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) :=
      mul_nonneg (mul_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3)) htrig_pos.le
    have hsq_eq : ‖r t‖ ^ 3 * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) =
        Real.sqrt (P.mu * ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) := by
      rw [← sq_eq_sq₀ (mul_nonneg (pow_nonneg hrn_pos.le 3) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      field_simp [hrn_ne]
    calc 2 * ‖r t‖ ^ 3 * (sRed * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)))
        = sRed * (2 * (‖r t‖ ^ 3 *
            Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)))) := by ring
      _ = sRed * (2 * Real.sqrt (P.mu * ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2))) := by
          rw [hsq_eq]
  have hnum_rel :
      6 * P.mu * Real.cos (β t) * Real.sin (β t) * β' t -
          3 * ‖r t‖ * ⟪r t, v t⟫_ℝ * (α' t + β' t) ^ 2 =
        6 * Real.cos (β t) * Real.sin (β t) *
            Real.sqrt (P.mu ^ 3 / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) *
            (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos (β t)) ^ 2) /
              (1 + e * Real.cos (θ t)))) -
          3 * Real.sqrt (P.mu ^ 3 / ‖r t‖ ^ 3) *
            (e * Real.sin (θ t) / Real.sqrt (1 + e * Real.cos (θ t))) *
            (1 - 3 * (Real.cos (β t)) ^ 2) := by
    have hmu_sq : P.mu * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) =
        Real.sqrt (P.mu ^ 3 / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) := by
      have h1 : 0 ≤ P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t)) :=
        mul_nonneg (div_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3)) h1c_pos'.le
      have h2 : 0 ≤ P.mu ^ 3 / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t)) :=
        mul_nonneg (div_nonneg (pow_nonneg P.mu_pos.le 3) (pow_nonneg hrn_pos.le 3)) h1c_pos'.le
      rw [← sq_eq_sq₀ (mul_nonneg P.mu_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
      ring
    have hrv_rel : ‖r t‖ * (P.mu / ‖r t‖ ^ 3) * ⟪r t, v t⟫_ℝ =
        Real.sqrt (P.mu ^ 3 / ‖r t‖ ^ 3) *
          (e * Real.sin (θ t) / Real.sqrt (1 + e * Real.cos (θ t))) := by
      rw [hrv]
      have h1 : 0 ≤ P.mu * ‖r t‖ / (1 + e * Real.cos (θ t)) :=
        div_nonneg (mul_nonneg P.mu_pos.le hrn_pos.le) h1c_pos'.le
      have h2 : 0 ≤ P.mu ^ 3 / ‖r t‖ ^ 3 :=
        div_nonneg (pow_nonneg P.mu_pos.le 3) (pow_nonneg hrn_pos.le 3)
      have hsq_r : ‖r t‖ * (P.mu / ‖r t‖ ^ 3) *
          Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t))) =
          Real.sqrt (P.mu ^ 3 / ‖r t‖ ^ 3) / Real.sqrt (1 + e * Real.cos (θ t)) := by
        have hpos_l : 0 ≤ ‖r t‖ * (P.mu / ‖r t‖ ^ 3) *
            Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t))) :=
          mul_nonneg (mul_nonneg hrn_pos.le
            (div_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3))) (Real.sqrt_nonneg _)
        rw [← sq_eq_sq₀ hpos_l (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
          mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt h1, Real.sq_sqrt h2,
          Real.sq_sqrt h1c_pos'.le]
        field_simp [hrn_ne, h1c_pos'.ne']
      calc ‖r t‖ * (P.mu / ‖r t‖ ^ 3) *
            (e * Real.sin (θ t) * Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t))))
          = (e * Real.sin (θ t)) * (‖r t‖ * (P.mu / ‖r t‖ ^ 3) *
              Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t)))) := by ring
        _ = (e * Real.sin (θ t)) *
              (Real.sqrt (P.mu ^ 3 / ‖r t‖ ^ 3) / Real.sqrt (1 + e * Real.cos (θ t))) := by
            rw [hsq_r]
        _ = Real.sqrt (P.mu ^ 3 / ‖r t‖ ^ 3) *
              (e * Real.sin (θ t) / Real.sqrt (1 + e * Real.cos (θ t))) := by ring
    rw [hsq_ab, hβ'_eq]
    calc 6 * P.mu * Real.cos (β t) * Real.sin (β t) *
            (Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) *
              (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos (β t)) ^ 2) /
                (1 + e * Real.cos (θ t))))) -
          3 * ‖r t‖ * ⟪r t, v t⟫_ℝ * (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2))
        = 6 * Real.cos (β t) * Real.sin (β t) *
            (P.mu * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t)))) *
            (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos (β t)) ^ 2) /
              (1 + e * Real.cos (θ t)))) -
          3 * (‖r t‖ * (P.mu / ‖r t‖ ^ 3) * ⟪r t, v t⟫_ℝ) *
            (1 - 3 * (Real.cos (β t)) ^ 2) := by ring
      _ = _ := by rw [hmu_sq, hrv_rel]; ring
  have hab''_eq : α'' + β'' = singularAuxD P.mu ‖r t‖ e (θ t) (β t) sRed -
      2 * (P.mu / ‖r t‖ ^ 3) * e * Real.sin (θ t) := by
    have h1 : (α'' + β'') * (2 * ‖r t‖ ^ 3 * (α' t + β' t)) =
        6 * P.mu * Real.cos (β t) * Real.sin (β t) * β' t -
          3 * ‖r t‖ * ⟪r t, v t⟫_ℝ * (α' t + β' t) ^ 2 := by linarith
    rw [hden_rel, hnum_rel] at h1
    have h2 : α'' + β'' =
        (6 * Real.cos (β t) * Real.sin (β t) *
            Real.sqrt (P.mu ^ 3 / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) *
            (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos (β t)) ^ 2) /
              (1 + e * Real.cos (θ t)))) -
          3 * Real.sqrt (P.mu ^ 3 / ‖r t‖ ^ 3) *
            (e * Real.sin (θ t) / Real.sqrt (1 + e * Real.cos (θ t))) *
            (1 - 3 * (Real.cos (β t)) ^ 2)) /
        (sRed * (2 * Real.sqrt (P.mu * ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)))) := by
      exact (eq_div_iff (mul_ne_zero hsRed_ne hden_pos.ne')).mpr h1
    rw [h2, singularAuxD_def]
    have hs_inv : sRed⁻¹ = sRed := by
      rcases hsRed_mem with rfl | rfl <;> norm_num
    rw [div_mul_eq_div_div_swap, div_eq_mul_inv, hs_inv]
    ring
  have hα''_eq := singular_arc_alpha_second_deriv h hα hβ hθ ht_mem hα_ev hα''
  refine ⟨sRed, hsRed_mem, hab_eq, hab''_eq, ?_⟩
  calc β'' = (α'' + β'') - α'' := by ring
    _ = (singularAuxD P.mu ‖r t‖ e (θ t) (β t) sRed -
          2 * (P.mu / ‖r t‖ ^ 3) * e * Real.sin (θ t)) -
        (-2 * (P.mu / ‖r t‖ ^ 3) * e * Real.sin (θ t) +
          (c t * P.Tmax / m t) * (Real.sin (β t) / ‖r t‖)) := by rw [hab''_eq, hα''_eq]
    _ = singularAuxD P.mu ‖r t‖ e (θ t) (β t) sRed -
          (c t * P.Tmax / m t) * (Real.sin (β t) / ‖r t‖) := by ring

end SecondDerivatives

/-! ### Theorem 2.1 (`\label{theorem2}`, part 1): Singular Throttle Feedback -/

section Theorem2Part1

private lemma one_sub_three_cos_sq_pos_of_singular
    {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m c pm α β θ : ℝ → ℝ} {I : Set ℝ}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hθ : IsTrueAnomalyOn P.mu r v θ I)
    (hα_diff : ∀ s ∈ I, ∃ αs', HasDerivAt α αs' s)
    (hβ_diff : ∀ s ∈ I, ∃ βs', HasDerivAt β βs' s)
    {t : ℝ} (ht_mem : I ∈ 𝓝 t) {α' β' : ℝ} (hα' : HasDerivAt α α' t) (hβ' : HasDerivAt β β' t)
    (hh : 0 < specificAngMom (r t) (v t)) :
    0 < 1 - 3 * (Real.cos (β t)) ^ 2 := by
  have ht : t ∈ I := mem_of_mem_nhds ht_mem
  have hnn := (corollary1_one_sub_three_cos_sq_nonneg h hα hβ ht hα' hβ').1
  refine lt_of_le_of_ne hnn fun heq0 ↦ ?_
  obtain ⟨sRed, sBlue, _, _, hpsi⟩ :=
    theorem1_singular_arc_algebraic_surface h hα hβ hθ hα_diff hβ_diff ht_mem hα' hβ' hh
  rw [psiGeneral_def, ← heq0, zero_div, Real.sqrt_zero, mul_zero, mul_zero,
    zero_mul, sub_zero] at hpsi
  have hcs_zero : Real.cos (β t) * Real.sin (β t) = 0 := by linarith
  have hcos_sq : (Real.cos (β t)) ^ 2 = 1 / 3 := by linarith
  have hsin_sq : (Real.sin (β t)) ^ 2 = 2 / 3 := by linarith [Real.sin_sq_add_cos_sq (β t)]
  have hsq : (Real.cos (β t) * Real.sin (β t)) ^ 2 = 0 := by rw [hcs_zero, zero_pow two_ne_zero]
  rw [mul_pow, hcos_sq, hsin_sq] at hsq
  norm_num at hsq

private lemma singular_third_order_reduced_on
    {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m c pm α β : ℝ → ℝ} {I : Set ℝ}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hα_diff : ∀ s ∈ I, ∃ αs', HasDerivAt α αs' s)
    (hβ_diff : ∀ s ∈ I, ∃ βs', HasDerivAt β βs' s)
    {s : ℝ} (hs : s ∈ I) {αs' βs' : ℝ} (hαs' : HasDerivAt α αs' s) (hβs' : HasDerivAt β βs' s) :
    2 * P.mu * Real.cos (β s) * Real.sin (β s) * (αs' + βs') -
      ‖r s‖ * (αs' + βs') ^ 2 * ⟪r s, v s⟫_ℝ +
      2 * P.mu * Real.cos (β s) * Real.sin (β s) * βs' = 0 := by
  have hr_ne : r s ≠ 0 := (h.2.2.1 s hs).1
  have hpv_ne : pv s ≠ 0 := h.pv_ne_zero hs
  have hrn_ne : ‖r s‖ ≠ 0 := norm_ne_zero_iff.mpr hr_ne
  have hpvn_ne : ‖pv s‖ ≠ 0 := norm_ne_zero_iff.mpr hpv_ne
  obtain ⟨_, hnorm_pr, hinner_r_pr⟩ := lemma3_costate_pr_eq h hα hβ hs hαs' hβs'
  have hrpv : ⟪r s, pv s⟫_ℝ = ‖r s‖ * ‖pv s‖ * Real.cos (β s) := by
    have hr_eq : r s = ‖r s‖ • !₂[Real.cos (α s), Real.sin (α s)] := by
      rw [← hα s hs, smul_inv_smul₀ hrn_ne]
    have hpv_eq : pv s = ‖pv s‖ • !₂[Real.cos (α s + β s), Real.sin (α s + β s)] := by
      rw [← hβ s hs, smul_inv_smul₀ hpvn_ne]
    calc ⟪r s, pv s⟫_ℝ
        = ⟪‖r s‖ • !₂[Real.cos (α s), Real.sin (α s)],
            ‖pv s‖ • !₂[Real.cos (α s + β s), Real.sin (α s + β s)]⟫_ℝ := by
          conv_lhs => rw [hr_eq, hpv_eq]
      _ = ‖r s‖ * ‖pv s‖ *
            ⟪!₂[Real.cos (α s), Real.sin (α s)],
              !₂[Real.cos (α s + β s), Real.sin (α s + β s)]⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_smul_right]; ring
      _ = ‖r s‖ * ‖pv s‖ * Real.cos (β s) := by rw [inner_unit_angles]
  have hD3 := singular_arc_third_order_costate_eq h hα hβ hα_diff hβ_diff hs hβs'
  have hpr_prdot :
      ⟪pr s, -(3 * P.mu / ‖r s‖ ^ 5 * ⟪r s, pv s⟫_ℝ) • r s +
          (P.mu / ‖r s‖ ^ 3) • pv s⟫_ℝ =
        -(3 * P.mu / ‖r s‖ ^ 3) * ‖pv s‖ ^ 2 * Real.cos (β s) * Real.sin (β s) * (αs' + βs') := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (pv s) (pr s), h.inner_pv_pr_eq_zero hs, mul_zero, add_zero,
      real_inner_comm (r s) (pr s), hrpv, hinner_r_pr]
    field_simp [hrn_ne]
  have hpr_sq : ‖pr s‖ ^ 2 = ‖pv s‖ ^ 2 * (αs' + βs') ^ 2 := by
    rw [hnorm_pr, mul_pow, sq_abs]
  rw [hpr_prdot, hpr_sq] at hD3
  have hfac : -2 * ‖r s‖ ^ 3 *
        (-(3 * P.mu / ‖r s‖ ^ 3) * ‖pv s‖ ^ 2 * Real.cos (β s) * Real.sin (β s) * (αs' + βs')) -
      3 * ‖r s‖ * (‖pv s‖ ^ 2 * (αs' + βs') ^ 2) * ⟪r s, v s⟫_ℝ +
      6 * P.mu * ‖pv s‖ ^ 2 * Real.cos (β s) * Real.sin (β s) * βs' =
      (3 * ‖pv s‖ ^ 2) * (2 * P.mu * Real.cos (β s) * Real.sin (β s) * (αs' + βs') -
        ‖r s‖ * (αs' + βs') ^ 2 * ⟪r s, v s⟫_ℝ +
        2 * P.mu * Real.cos (β s) * Real.sin (β s) * βs') := by
    field_simp [hrn_ne]; ring
  rw [hfac] at hD3
  exact (mul_eq_zero.mp hD3).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpvn_ne))

/-- **Theorem 2.1 (`\label{theorem2}`, part 1, Eq. (521))**: at an interior point `I ∈ 𝓝 t` of a
planar singular extremal with positive angular momentum `0 < specificAngMom (r t) (v t)`, twice
differentiable polar and thrust angles `α, β`, and `singularDenomA (β t) ≠ 0`, the singular
throttle factor satisfies `c t = singularControlAction P ‖r t‖ (β t) e (θ t) (m t) sRed` for a
sign `sRed ∈ {-1, 1}` on the algebraic surface `psiGeneral sRed sRed e (θ t) (β t) = 0`. -/
theorem theorem2_part1_singular_control
    {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m c pm α β θ : ℝ → ℝ} {I : Set ℝ}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hθ : IsTrueAnomalyOn P.mu r v θ I)
    (hα_diff : ∀ s ∈ I, ∃ αs', HasDerivAt α αs' s)
    (hβ_diff : ∀ s ∈ I, ∃ βs', HasDerivAt β βs' s)
    {t : ℝ} (ht_mem : I ∈ 𝓝 t) {α' β' : ℝ → ℝ} {α'' β'' : ℝ}
    (hα_ev : ∀ᶠ s in 𝓝 t, HasDerivAt α (α' s) s)
    (hβ_ev : ∀ᶠ s in 𝓝 t, HasDerivAt β (β' s) s)
    (hα'' : HasDerivAt α' α'' t) (hβ'' : HasDerivAt β' β'' t)
    (hh : 0 < specificAngMom (r t) (v t))
    (hA_ne : singularDenomA (β t) ≠ 0) :
    let e := eccentricity P.mu (r t) (v t)
    ∃ sRed ∈ ({-1, 1} : Set ℝ),
      psiGeneral sRed sRed e (θ t) (β t) = 0 ∧
      c t = singularControlAction P ‖r t‖ (β t) e (θ t) (m t) sRed := by
  intro e
  have ht : t ∈ I := mem_of_mem_nhds ht_mem
  have hr_ne : r t ≠ 0 := (h.2.2.1 t ht).1
  have hm_pos : 0 < m t := (h.2.2.1 t ht).2.1
  have hrn_pos : 0 < ‖r t‖ := norm_pos_iff.mpr hr_ne
  have hrn_ne : ‖r t‖ ≠ 0 := hrn_pos.ne'
  have htrig_pos : 0 < 1 - 3 * (Real.cos (β t)) ^ 2 :=
    one_sub_three_cos_sq_pos_of_singular h hα hβ hθ hα_diff hβ_diff ht_mem
      hα_ev.self_of_nhds hβ_ev.self_of_nhds hh
  obtain ⟨h1c_pos, _, hrv, sRed, hsRed_mem, hab_eq, hβ'_eq⟩ :=
    singular_arc_beta_deriv_signed h hα hβ hθ ht_mem hα_ev.self_of_nhds hβ_ev.self_of_nhds hh
  have h1c_pos' : 0 < 1 + e * Real.cos (θ t) := h1c_pos
  obtain ⟨sRed', hsRed'_mem, hab_eq', hab''_eq, hβ''_eq⟩ :=
    singular_arc_beta_second_deriv h hα hβ hθ ht_mem hα_ev hβ_ev hα'' hβ'' hh htrig_pos
  have hsRed_eq : sRed' = sRed := by
    have hpos : 0 < Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos (div_pos P.mu_pos (pow_pos hrn_pos 3)) htrig_pos)
    have hmul : sRed' * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) =
        sRed * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) :=
      hab_eq'.symm.trans hab_eq
    exact mul_right_cancel₀ hpos.ne' hmul
  rw [hsRed_eq] at hab''_eq hβ''_eq
  let G : ℝ → ℝ := fun s ↦
    2 * P.mu * Real.cos (β s) * Real.sin (β s) * (α' s + β' s) -
      ‖r s‖ * (α' s + β' s) ^ 2 * ⟪r s, v s⟫_ℝ +
      2 * P.mu * Real.cos (β s) * Real.sin (β s) * β' s
  have hG_ev : ∀ᶠ s in 𝓝 t, G s = 0 := by
    filter_upwards [ht_mem, hα_ev, hβ_ev] with s hs hαs hβs
    exact singular_third_order_reduced_on h hα hβ hα_diff hβ_diff hs hαs hβs
  have hd_trig_prod : HasDerivAt (fun s ↦ Real.cos (β s) * Real.sin (β s))
      (((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * β' t) t := by
    have hc : HasDerivAt (fun s ↦ Real.cos (β s)) (-Real.sin (β t) * β' t) t :=
      (Real.hasDerivAt_cos (β t)).comp t hβ_ev.self_of_nhds
    have hs : HasDerivAt (fun s ↦ Real.sin (β s)) (Real.cos (β t) * β' t) t :=
      (Real.hasDerivAt_sin (β t)).comp t hβ_ev.self_of_nhds
    refine (hc.mul hs).congr_deriv ?_; ring
  have hd_nr : HasDerivAt (fun s ↦ ‖r s‖) (⟪r t, v t⟫_ℝ / ‖r t‖) t :=
    hasDerivAt_norm_of_ne_zero (h.2.2.1 t ht).2.2.1 hr_ne
  have hd_ab2 : HasDerivAt (fun s ↦ (α' s + β' s) ^ 2)
      (2 * (α' t + β' t) * (α'' + β'')) t := by
    refine ((hα''.add hβ'').pow 2).congr_deriv ?_; norm_num
  have hd_rv : HasDerivAt (fun s ↦ ⟪r s, v s⟫_ℝ)
      (⟪v t, v t⟫_ℝ + ⟪r t, -(P.mu / ‖r t‖ ^ 3) • r t +
        (P.Tmax / m t * c t) • n t⟫_ℝ) t :=
    ((h.2.2.1 t ht).2.2.1.inner ℝ (h.2.2.1 t ht).2.2.2.1).congr_deriv (add_comm _ _)
  have hrv_dot : ⟪v t, v t⟫_ℝ +
      ⟪r t, -(P.mu / ‖r t‖ ^ 3) • r t + (P.Tmax / m t * c t) • n t⟫_ℝ =
      ‖v t‖ ^ 2 - P.mu / ‖r t‖ + (P.Tmax * c t / m t) * ‖r t‖ * Real.cos (β t) := by
    obtain ⟨hrad, _⟩ := radial_transverse_thrust_of_singular h hα hβ ht
    rw [radialPerturb_def, planarThrustAccel_def, real_inner_smul_right] at hrad
    have hmul : (P.Tmax * c t / m t) * ⟪r t, n t⟫_ℝ =
        (P.Tmax * c t / m t) * ‖r t‖ * Real.cos (β t) := by
      have h1 := (div_eq_iff hrn_ne).mp hrad
      linarith
    rw [real_inner_self_eq_norm_sq, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_eq_mul_div, hmul]
    field_simp [hrn_ne]; ring
  have hd_term1 : HasDerivAt
      (fun s ↦ 2 * P.mu * Real.cos (β s) * Real.sin (β s) * (α' s + β' s))
      (2 * P.mu * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * β' t * (α' t + β' t) +
        2 * P.mu * Real.cos (β t) * Real.sin (β t) * (α'' + β'')) t := by
    have h1 := ((hd_trig_prod.const_mul (2 * P.mu)).mul (hα''.add hβ''))
    convert h1 using 1
    · ext s; dsimp only [Pi.mul_apply, Pi.add_apply]; ring
    · dsimp only [Pi.mul_apply, Pi.add_apply]; ring
  have hd_term2 : HasDerivAt (fun s ↦ ‖r s‖ * (α' s + β' s) ^ 2 * ⟪r s, v s⟫_ℝ)
      ((⟪r t, v t⟫_ℝ ^ 2 / ‖r t‖) * (α' t + β' t) ^ 2 +
        2 * ‖r t‖ * (α' t + β' t) * (α'' + β'') * ⟪r t, v t⟫_ℝ +
        ‖r t‖ * (α' t + β' t) ^ 2 *
          (‖v t‖ ^ 2 - P.mu / ‖r t‖ + (P.Tmax * c t / m t) * ‖r t‖ * Real.cos (β t))) t := by
    have h1 := ((hd_nr.mul hd_ab2).mul hd_rv)
    rw [hrv_dot] at h1
    convert h1 using 1
    dsimp only [Pi.mul_apply]; ring
  have hd_term3 : HasDerivAt (fun s ↦ 2 * P.mu * Real.cos (β s) * Real.sin (β s) * β' s)
      (2 * P.mu * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * (β' t) ^ 2 +
        2 * P.mu * Real.cos (β t) * Real.sin (β t) * β'') t := by
    have h1 := ((hd_trig_prod.const_mul (2 * P.mu)).mul hβ'')
    convert h1 using 1
    · ext s; dsimp only [Pi.mul_apply]; ring
    · ring
  have hd_G : HasDerivAt G
      (2 * P.mu * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * β' t * (α' t + β' t) +
        2 * P.mu * Real.cos (β t) * Real.sin (β t) * (α'' + β'') -
        ((⟪r t, v t⟫_ℝ ^ 2 / ‖r t‖) * (α' t + β' t) ^ 2 +
          2 * ‖r t‖ * (α' t + β' t) * (α'' + β'') * ⟪r t, v t⟫_ℝ +
          ‖r t‖ * (α' t + β' t) ^ 2 *
            (‖v t‖ ^ 2 - P.mu / ‖r t‖ + (P.Tmax * c t / m t) * ‖r t‖ * Real.cos (β t))) +
        (2 * P.mu * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * (β' t) ^ 2 +
          2 * P.mu * Real.cos (β t) * Real.sin (β t) * β'')) t := by
    refine ((hd_term1.sub hd_term2).add hd_term3).congr_deriv ?_; ring
  have hG_dot : 2 * P.mu * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * β' t * (α' t + β' t) +
      2 * P.mu * Real.cos (β t) * Real.sin (β t) * (α'' + β'') -
      ((⟪r t, v t⟫_ℝ ^ 2 / ‖r t‖) * (α' t + β' t) ^ 2 +
        2 * ‖r t‖ * (α' t + β' t) * (α'' + β'') * ⟪r t, v t⟫_ℝ +
        ‖r t‖ * (α' t + β' t) ^ 2 *
          (‖v t‖ ^ 2 - P.mu / ‖r t‖ + (P.Tmax * c t / m t) * ‖r t‖ * Real.cos (β t))) +
      (2 * P.mu * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * (β' t) ^ 2 +
        2 * P.mu * Real.cos (β t) * Real.sin (β t) * β'') = 0 :=
    (hd_G.congr_of_eventuallyEq (Filter.EventuallyEq.symm hG_ev)).unique
      (hasDerivAt_const t (0 : ℝ))
  -- Now evaluate state/kinematic quantities in terms of `(‖r t‖, e, θ t, β t)`
  obtain ⟨hcos_e, hsin_e⟩ := hθ t ht
  have hsRed_sq : sRed ^ 2 = 1 := by
    rcases hsRed_mem with rfl | rfl <;> norm_num
  have hrad_nn : 0 ≤ P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) :=
    mul_nonneg (div_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3)) htrig_pos.le
  have hsq_ab : (α' t + β' t) ^ 2 = P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) := by
    rw [hab_eq, mul_pow, hsRed_sq, one_mul, Real.sq_sqrt hrad_nn]
  have hrv_sq : ⟪r t, v t⟫_ℝ ^ 2 / ‖r t‖ =
      P.mu * (e ^ 2 * (Real.sin (θ t)) ^ 2 / (1 + e * Real.cos (θ t))) := by
    rw [hrv, mul_pow, mul_pow, Real.sq_sqrt
      (div_nonneg (mul_nonneg P.mu_pos.le hrn_pos.le) h1c_pos'.le)]
    dsimp only [e]; field_simp [hrn_ne, h1c_pos.ne']
  have hv_sq : ‖v t‖ ^ 2 =
      (P.mu / ‖r t‖) *
        (((1 + e * Real.cos (θ t)) ^ 2 + e ^ 2 * (Real.sin (θ t)) ^ 2) /
          (1 + e * Real.cos (θ t))) := by
    have hv := norm_sq_velocity_eq_orbital P.mu_ne_zero hr_ne hh.ne'
    have h1c_eq : 1 + e * Real.cos (θ t) =
        specificAngMom (r t) (v t) ^ 2 / (P.mu * ‖r t‖) := by
      rw [← hcos_e, one_add_eccentricityCos_eq P.mu_ne_zero hr_ne]
    rw [hv, hcos_e, hsin_e, h1c_eq]
    field_simp [P.mu_ne_zero, hrn_ne, hh.ne']; ring
  let Q0 : ℝ := Real.sqrt ((1 - 3 * (Real.cos (β t)) ^ 2) / (1 + e * Real.cos (θ t)))
  have hterm1_ab : 2 * P.mu * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) *
      β' t * (α' t + β' t) =
      sRed * (2 * P.mu ^ 2 / ‖r t‖ ^ 3) * Real.sqrt (1 - 3 * (Real.cos (β t)) ^ 2) *
        ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * Real.sqrt (1 + e * Real.cos (θ t)) *
        (-1 + sRed * Q0) := by
    rw [hab_eq, hβ'_eq]
    have h1 : 0 ≤ P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t)) :=
      mul_nonneg (div_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3)) h1c_pos'.le
    have h2 : 0 ≤ P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) := hrad_nn
    have h3 : 0 ≤ (1 - 3 * (Real.cos (β t)) ^ 2) * (1 + e * Real.cos (θ t)) :=
      mul_nonneg htrig_pos.le h1c_pos'.le
    have hsq_p : Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) *
        Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) =
        (P.mu / ‖r t‖ ^ 3) *
          (Real.sqrt (1 - 3 * (Real.cos (β t)) ^ 2) * Real.sqrt (1 + e * Real.cos (θ t))) := by
      have hl : 0 ≤ Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) *
          Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hr_nn : 0 ≤ (P.mu / ‖r t‖ ^ 3) *
          (Real.sqrt (1 - 3 * (Real.cos (β t)) ^ 2) * Real.sqrt (1 + e * Real.cos (θ t))) :=
        mul_nonneg (div_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [← sq_eq_sq₀ hl hr_nn, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2,
        Real.sq_sqrt htrig_pos.le, Real.sq_sqrt h1c_pos'.le]
      ring
    calc 2 * P.mu * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) *
          (Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) * (-1 + sRed * Q0)) *
          (sRed * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)))
        = 2 * P.mu * sRed * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * (-1 + sRed * Q0) *
            (Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) *
              Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2))) := by ring
      _ = 2 * P.mu * sRed * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * (-1 + sRed * Q0) *
            ((P.mu / ‖r t‖ ^ 3) *
              (Real.sqrt (1 - 3 * (Real.cos (β t)) ^ 2) * Real.sqrt (1 + e * Real.cos (θ t)))) := by
          rw [hsq_p]
      _ = _ := by ring
  have hterm3_b2 : 2 * P.mu * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * (β' t) ^ 2 =
      2 * (P.mu ^ 2 / ‖r t‖ ^ 3) * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) *
        (1 + e * Real.cos (θ t)) * (-1 + sRed * Q0) ^ 2 := by
    rw [hβ'_eq, mul_pow, Real.sq_sqrt
      (mul_nonneg (div_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3)) h1c_pos'.le)]
    ring
  have hab_rv : ‖r t‖ * (α' t + β' t) * ⟪r t, v t⟫_ℝ =
      P.mu * (sRed * Real.sqrt (1 - 3 * (Real.cos (β t)) ^ 2) *
        (e * Real.sin (θ t) / Real.sqrt (1 + e * Real.cos (θ t)))) := by
    rw [hab_eq, hrv]
    have h1 : 0 ≤ P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) := hrad_nn
    have h2 : 0 ≤ P.mu * ‖r t‖ / (1 + e * Real.cos (θ t)) :=
      div_nonneg (mul_nonneg P.mu_pos.le hrn_pos.le) h1c_pos'.le
    have hsq_p : ‖r t‖ * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) *
        Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t))) =
        P.mu * Real.sqrt (1 - 3 * (Real.cos (β t)) ^ 2) /
          Real.sqrt (1 + e * Real.cos (θ t)) := by
      have hl : 0 ≤ ‖r t‖ * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) *
          Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t))) :=
        mul_nonneg (mul_nonneg hrn_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hr_nn : 0 ≤ P.mu * Real.sqrt (1 - 3 * (Real.cos (β t)) ^ 2) /
          Real.sqrt (1 + e * Real.cos (θ t)) :=
        div_nonneg (mul_nonneg P.mu_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      rw [← sq_eq_sq₀ hl hr_nn, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt h1,
        Real.sq_sqrt h2, Real.sq_sqrt htrig_pos.le, Real.sq_sqrt h1c_pos'.le]
      field_simp [hrn_ne, h1c_pos'.ne']
    calc ‖r t‖ * (sRed * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2))) *
          (e * Real.sin (θ t) * Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t))))
        = sRed * (e * Real.sin (θ t)) *
            (‖r t‖ * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) *
              Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t)))) := by ring
      _ = sRed * (e * Real.sin (θ t)) *
            (P.mu * Real.sqrt (1 - 3 * (Real.cos (β t)) ^ 2) /
              Real.sqrt (1 + e * Real.cos (θ t))) := by rw [hsq_p]
      _ = _ := by ring
  -- Substitute everything into `hG_dot` and factor out `(P.mu / ‖r t‖)`
  rw [hterm1_ab, hterm3_b2, hab''_eq, hβ''_eq] at hG_dot
  have hlin : (P.mu / ‖r t‖) *
      ((P.Tmax / m t) *
        (singularNumB P ‖r t‖ (β t) e (θ t) (m t) sRed -
          singularDenomA (β t) * c t)) = 0 := by
    have hrearr :
        sRed * (2 * P.mu ^ 2 / ‖r t‖ ^ 3) * Real.sqrt (1 - 3 * (Real.cos (β t)) ^ 2) *
            ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) * Real.sqrt (1 + e * Real.cos (θ t)) *
            (-1 + sRed * Q0) +
          2 * P.mu * Real.cos (β t) * Real.sin (β t) *
            (singularAuxD P.mu ‖r t‖ e (θ t) (β t) sRed -
              2 * (P.mu / ‖r t‖ ^ 3) * e * Real.sin (θ t)) -
          ((⟪r t, v t⟫_ℝ ^ 2 / ‖r t‖) * (α' t + β' t) ^ 2 +
            2 * (‖r t‖ * (α' t + β' t) * ⟪r t, v t⟫_ℝ) *
              (singularAuxD P.mu ‖r t‖ e (θ t) (β t) sRed -
                2 * (P.mu / ‖r t‖ ^ 3) * e * Real.sin (θ t)) +
            ‖r t‖ * (α' t + β' t) ^ 2 *
              (‖v t‖ ^ 2 - P.mu / ‖r t‖ + (P.Tmax * c t / m t) * ‖r t‖ * Real.cos (β t))) +
          (2 * (P.mu ^ 2 / ‖r t‖ ^ 3) * ((Real.cos (β t)) ^ 2 - (Real.sin (β t)) ^ 2) *
              (1 + e * Real.cos (θ t)) * (-1 + sRed * Q0) ^ 2 +
            2 * P.mu * Real.cos (β t) * Real.sin (β t) *
              (singularAuxD P.mu ‖r t‖ e (θ t) (β t) sRed -
                (c t * P.Tmax / m t) * (Real.sin (β t) / ‖r t‖))) =
          (P.mu / ‖r t‖) *
            ((P.Tmax / m t) *
              (singularNumB P ‖r t‖ (β t) e (θ t) (m t) sRed -
                singularDenomA (β t) * c t)) := by
      rw [hrv_sq, hsq_ab, hv_sq, hab_rv, singularNumB_def, singularDenomA_def]
      dsimp only [e]
      have hQ0_eq :
          Real.sqrt ((1 - 3 * (Real.cos (β t)) ^ 2) /
            (1 + eccentricity P.mu (r t) (v t) * Real.cos (θ t))) = Q0 := rfl
      rw [hQ0_eq]
      field_simp [P.mu_ne_zero, P.Tmax_ne_zero, hrn_ne, hm_pos.ne', h1c_pos.ne']
      ring
    linarith [hrearr, hG_dot]
  have hnum_eq : singularNumB P ‖r t‖ (β t) e (θ t) (m t) sRed -
      singularDenomA (β t) * c t = 0 := by
    have h1 := (mul_eq_zero.mp hlin).resolve_left (div_ne_zero P.mu_ne_zero hrn_ne)
    exact (mul_eq_zero.mp h1).resolve_left (div_ne_zero P.Tmax_ne_zero hm_pos.ne')
  have hc_eq : c t = singularControlAction P ‖r t‖ (β t) e (θ t) (m t) sRed := by
    rw [singularControlAction_def, eq_div_iff hA_ne]
    linarith
  have hpsi_eq : psiGeneral sRed sRed e (θ t) (β t) = 0 := by
    have hD3_red := singular_third_order_reduced_on h hα hβ hα_diff hβ_diff ht
      hα_ev.self_of_nhds hβ_ev.self_of_nhds
    let A0 : ℝ := Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t)))
    have hA0_pos : 0 < A0 :=
      Real.sqrt_pos.mpr (mul_pos (div_pos P.mu_pos (pow_pos hrn_pos 3)) h1c_pos)
    have hab_AQ : α' t + β' t = sRed * (A0 * Q0) := by
      rw [hab_eq]; dsimp only [A0, Q0]
      rw [← Real.sqrt_mul
        (mul_nonneg (div_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3)) h1c_pos.le)]
      congr 2; rw [mul_assoc, mul_div_cancel₀ _ h1c_pos.ne']
    have hrv_A0 : ‖r t‖ * (α' t + β' t) ^ 2 * ⟪r t, v t⟫_ℝ =
        P.mu * A0 * ((1 - 3 * (Real.cos (β t)) ^ 2) * (e * Real.sin (θ t) /
          (1 + e * Real.cos (θ t)))) := by
      have hnum_nn : 0 ≤ P.mu * ‖r t‖ / (1 + e * Real.cos (θ t)) :=
        div_nonneg (mul_nonneg P.mu_pos.le hrn_pos.le) h1c_pos.le
      have hrad_nn : 0 ≤ P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t)) :=
        mul_nonneg (div_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3)) h1c_pos.le
      have hrhs_nn : 0 ≤ ‖r t‖ ^ 2 * A0 / (1 + e * Real.cos (θ t)) :=
        div_nonneg (mul_nonneg (sq_nonneg _) hA0_pos.le) h1c_pos.le
      have hsqrt_rel : Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t))) =
          ‖r t‖ ^ 2 * A0 / (1 + e * Real.cos (θ t)) := by
        dsimp only [A0]
        rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) hrhs_nn,
          Real.sq_sqrt hnum_nn, div_pow, mul_pow, Real.sq_sqrt hrad_nn]
        field_simp [hrn_ne, h1c_pos.ne']
      rw [hsq_ab, hrv, hsqrt_rel]
      field_simp [hrn_ne, h1c_pos.ne']; ring
    have hscaled : (P.mu * A0) * psiGeneral sRed sRed e (θ t) (β t) = 0 := by
      rw [hab_AQ, hβ'_eq] at hD3_red
      have hrv_A0' : ‖r t‖ * (sRed * (A0 * Q0)) ^ 2 * ⟪r t, v t⟫_ℝ =
          P.mu * A0 * ((1 - 3 * (Real.cos (β t)) ^ 2) * (e * Real.sin (θ t) /
            (1 + e * Real.cos (θ t)))) := by
        rw [← hab_AQ]; exact hrv_A0
      rw [hrv_A0'] at hD3_red
      rw [psiGeneral_def]; dsimp only [A0, Q0] at hD3_red ⊢; linarith
    exact (mul_eq_zero.mp hscaled).resolve_left (mul_ne_zero P.mu_ne_zero hA0_pos.ne')
  exact ⟨sRed, hsRed_mem, hpsi_eq, hc_eq⟩

end Theorem2Part1

/-! ### Theorem 2.2 (`\label{theorem2}`, part 2(a)–(b)): Zeroes of `A(β)` -/

section Theorem2Part2

/-- **Theorem 2.2 (characterization of `A(β) = 0`, Eq. (554))**:
`singularDenomA β = 0` holds if and only if `cos β = 0` or `sin^2 β = 2 / 5`. -/
theorem theorem2_part2_denom_zero_iff (β : ℝ) :
    singularDenomA β = 0 ↔ Real.cos β = 0 ∨ (Real.sin β) ^ 2 = 2 / 5 := by
  rw [singularDenomA_eq_cos_mul, mul_eq_zero]
  constructor
  · rintro (hc | hs)
    · exact Or.inl hc
    · exact Or.inr (by linarith)
  · rintro (hc | hs)
    · exact Or.inl hc
    · exact Or.inr (by linarith)

/-- **Theorem 2.2 (incompatibility of `sin^2 β = 2/5` with Corollary 1)**:
whenever `0 ≤ 1 - 3 * cos^2 β`, `singularDenomA β = 0` holds if and only if `cos β = 0`, i.e.
`∃ k : ℤ, β = Real.pi / 2 + k * Real.pi`. -/
theorem theorem2_part2_cos_eq_zero_of_one_sub_three_cos_sq_nonneg {β : ℝ}
    (hcor1 : 0 ≤ 1 - 3 * (Real.cos β) ^ 2) :
    singularDenomA β = 0 ↔ Real.cos β = 0 ∧ ∃ k : ℤ, β = Real.pi / 2 + k * Real.pi := by
  rw [theorem2_part2_denom_zero_iff]
  constructor
  · rintro (hc | hs)
    · refine ⟨hc, ?_⟩
      have hs0 : Real.sin (β - Real.pi / 2) = 0 := by
        rw [Real.sin_sub_pi_div_two, hc, neg_zero]
      rcases Real.sin_eq_zero_iff.mp hs0 with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · exfalso
      have hcos_sq : (Real.cos β) ^ 2 = 3 / 5 := by linarith [Real.sin_sq_add_cos_sq β]
      linarith
  · rintro ⟨hc, _⟩; exact Or.inl hc

/-- **Theorem 2.2 (singular surface restriction when `A(β) = 0`, Eq. (556))**:
if `(e, θ, β)` lies on `psiGeneral sRed sBlue e θ β = 0` (`1 + e * cos θ ≠ 0`), satisfies
Corollary 1 (`0 ≤ 1 - 3 * cos^2 β`), and `singularDenomA β = 0`, then `e = 0` or `sin θ = 0` (i.e.
`∃ k : ℤ, θ = k * Real.pi`). -/
theorem theorem2_part2_ecc_or_sin_trueAnomaly_eq_zero
    {sRed sBlue e θ β : ℝ} (h1c : 1 + e * Real.cos θ ≠ 0)
    (hcor1 : 0 ≤ 1 - 3 * (Real.cos β) ^ 2)
    (hpsi : psiGeneral sRed sBlue e θ β = 0) (hA : singularDenomA β = 0) :
    e = 0 ∨ (Real.sin θ = 0 ∧ ∃ k : ℤ, θ = k * Real.pi) := by
  obtain ⟨hc0, _⟩ := (theorem2_part2_cos_eq_zero_of_one_sub_three_cos_sq_nonneg hcor1).mp hA
  rw [psiGeneral_def, hc0] at hpsi
  have hquot : e * Real.sin θ / (1 + e * Real.cos θ) = 0 := by linarith
  have hprod : e * Real.sin θ = 0 := (div_eq_zero_iff.mp hquot).resolve_right h1c
  rcases mul_eq_zero.mp hprod with he0 | hs0
  · exact Or.inl he0
  · exact Or.inr ⟨hs0, (Real.sin_eq_zero_iff.mp hs0).imp fun k hk ↦ hk.symm⟩

/-- **Theorem 2.2(a) (radial-transverse Gauss evolution at `cos β = 0`, Eqs. (559)–(569))**:
along a planar singular extremal with positive angular momentum `0 < specificAngMom (r t) (v t)`,
if `cos (β t) = 0` (so `β t = π/2 + kπ`, radial thrust `a_r = 0`, and transverse thrust
`a_s = s_β * (P.Tmax * c t / m t)` with `s_β = sin (β t) ∈ {-1, 1}`), then when `0 < e(t)` the
scalar eccentricity derivative satisfies
`e'(t) = s_β * (P.Tmax * c t / m t) * √(‖r t‖ / (P.mu * (1 + e * cos θ))) *`
`((2 + e cos θ) cos θ + e)`,
which simplifies as `e → 0` to
`s_β * (2 * √(‖r t‖ / P.mu) * cos (θ t) * (c t * P.Tmax / m t))`. -/
theorem theorem2_part2a_circular_gauss_edot
    {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m c pm α β θ : ℝ → ℝ} {I : Set ℝ}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hθ : IsTrueAnomalyOn P.mu r v θ I)
    {t : ℝ} (ht : t ∈ I) (hcosβ : Real.cos (β t) = 0)
    (hh : 0 < specificAngMom (r t) (v t)) :
    Real.sin (β t) ∈ ({-1, 1} : Set ℝ) ∧
      radialPerturb (r t) (planarThrustAccel P m c n t) = 0 ∧
      transversePerturb (r t) (planarThrustAccel P m c n t) =
        Real.sin (β t) * (P.Tmax * c t / m t) ∧
      (0 < eccentricity P.mu (r t) (v t) →
        let e := eccentricity P.mu (r t) (v t)
        HasDerivAt (fun s ↦ eccentricity P.mu (r s) (v s))
          (Real.sin (β t) * (P.Tmax * c t / m t) *
            Real.sqrt (‖r t‖ / (P.mu * (1 + e * Real.cos (θ t)))) *
            ((2 + e * Real.cos (θ t)) * Real.cos (θ t) + e)) t) := by
  have hr_ne : r t ≠ 0 := (h.2.2.1 t ht).1
  obtain ⟨hrad, htrans⟩ := radial_transverse_thrust_of_singular h hα hβ ht
  rw [hcosβ, mul_zero] at hrad
  have hsin_sq : (Real.sin (β t)) ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq (β t)
    rw [hcosβ] at h1; linarith
  have hsin_mem : Real.sin (β t) ∈ ({-1, 1} : Set ℝ) := by
    rcases sq_eq_one_iff.mp hsin_sq with h1 | h1 <;> simp [h1]
  refine ⟨hsin_mem, hrad, by rw [htrans]; ring, ?_⟩
  intro he_pos e
  have hcos_div : Real.cos (θ t) =
      eccentricityCos P.mu (r t) (v t) / eccentricity P.mu (r t) (v t) := by
    rw [(hθ t ht).1, mul_div_cancel_left₀ _ he_pos.ne']
  have hsin_div : Real.sin (θ t) =
      eccentricitySin P.mu (r t) (v t) / eccentricity P.mu (r t) (v t) := by
    rw [(hθ t ht).2, mul_div_cancel_left₀ _ he_pos.ne']
  have he_der := hasDerivAt_eccentricity_of_perturbed_pos P.mu_pos h.2.2.1.toPerturbedKeplerSol
    ht he_pos hh hcos_div hsin_div
  refine he_der.congr_deriv ?_
  rw [hrad, mul_zero, zero_add, htrans]
  ring

/-- **Theorem 2.2(a) (subinterval persistence for `e = 0` and `A(β) = 0`)**:
along a planar singular extremal on `I`, if a nondegenerate order-connected subinterval
`tildeI ⊆ I` satisfies `e(t) = 0` and `cos (β t) = 0` for all `t ∈ tildeI`, then
`singularDenomA (β t) = 0` and `c t = 0` identically on `tildeI` (so `tildeI` is a coasting
singular subarc on which `A(β)` vanishes identically). -/
theorem theorem2_part2a_circular_subinterval
    {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m c pm β : ℝ → ℝ} {I tildeI : Set ℝ}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hsub : tildeI ⊆ I) (hord : tildeI.OrdConnected) (hnt : tildeI.Nontrivial)
    (he0 : ∀ t ∈ tildeI, eccentricity P.mu (r t) (v t) = 0)
    (hcosβ : ∀ t ∈ tildeI, Real.cos (β t) = 0) :
    ∀ t ∈ tildeI, singularDenomA (β t) = 0 ∧ c t = 0 := by
  have hobs := circular_obstruction_of_perturbed P.mu_pos h.2.2.1.toPerturbedKeplerSol
    hsub hord hnt he0
  intro t ht
  have hA0 : singularDenomA (β t) = 0 := by
    rw [singularDenomA_eq_cos_mul, hcosβ t ht, zero_mul]
  obtain ⟨_, _, haT0, _, _, _⟩ := hobs t ht
  have hm_pos : 0 < m t := (h.2.2.1 t (hsub ht)).2.1
  have hn_norm : ‖n t‖ = 1 := (h.2.2.2.2.1 t (hsub ht)).2
  have hn_ne : n t ≠ 0 := by
    intro hn0; rw [hn0, norm_zero] at hn_norm; exact zero_ne_one hn_norm
  have hnorm_aT : ‖planarThrustAccel P m c n t‖ = 0 := by rw [haT0, norm_zero]
  rw [planarThrustAccel_def, norm_smul, hn_norm, mul_one, norm_eq_zero,
    div_eq_zero_iff, mul_eq_zero] at hnorm_aT
  have hc0 : c t = 0 := by
    rcases hnorm_aT with (hP | hc) | hm
    · exact False.elim (P.Tmax_ne_zero hP)
    · exact hc
    · exact False.elim (hm_pos.ne' hm)
  exact ⟨hA0, hc0⟩

/-- **Theorem 2.2(b) (apsidal zeros `sin θ = 0` are isolated, Eq. (573))**:
along a planar singular extremal on `I`, if on a nondegenerate order-connected subinterval
`tildeI ⊆ I` we have `0 < specificAngMom (r t) (v t)`, `0 < eccentricity P.mu (r t) (v t)`, and
`cos (β t) = 0` (so `singularDenomA (β t) = 0` and radial perturbation `a_r = 0`), then `sin (θ t)`
cannot vanish identically on `tildeI` — hence the case `A(β) = 0` with `0 < e` and `sin θ = 0`
occurs only at isolated points of `I`. -/
theorem theorem2_part2b_apsis_isolated
    {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m c pm α β θ : ℝ → ℝ} {I tildeI : Set ℝ}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hθ : IsTrueAnomalyOn P.mu r v θ I)
    (hsub : tildeI ⊆ I) (hord : tildeI.OrdConnected) (hnt : tildeI.Nontrivial)
    (hh : ∀ t ∈ tildeI, 0 < specificAngMom (r t) (v t))
    (he_pos : ∀ t ∈ tildeI, 0 < eccentricity P.mu (r t) (v t))
    (hcosβ : ∀ t ∈ tildeI, Real.cos (β t) = 0) :
    ¬ ∀ t ∈ tildeI, Real.sin (θ t) = 0 := by
  refine not_forall_sin_eq_zero_of_trueAnomaly P.mu_pos h.2.2.1.toPerturbedKeplerSol
    hsub hord hnt (fun t ht ↦ ?_) hh he_pos (fun t ht ↦ ?_)
  · obtain ⟨hrad, _⟩ := radial_transverse_thrust_of_singular h hα hβ (hsub ht)
    rw [hrad, hcosβ t ht, mul_zero]
  · have hsin_e := (hθ t (hsub ht)).2
    rw [hsin_e, mul_div_cancel_left₀ _ (he_pos t ht).ne']

/-- Non-vacuity witness for Theorem 2.2(a): on the unit circular singular extremal over
`I = Set.Icc 0 1`, the subinterval `tildeI = Set.Icc (1/4) (3/4) ⊆ I` has `e = 0`, `β = π/2`,
`singularDenomA (β t) = 0`, and `c t = 0` identically on `tildeI`. -/
theorem theorem2_part2a_circular_witness :
    let β : ℝ → ℝ := fun _ ↦ Real.pi / 2
    let tildeI : Set ℝ := Set.Icc (1 / 4 : ℝ) (3 / 4)
    tildeI ⊆ Set.Icc (0 : ℝ) 1 ∧
      tildeI.OrdConnected ∧
      tildeI.Nontrivial ∧
      (∀ t ∈ tildeI, eccentricity SpacecraftParams.unit.mu (circPos2D t) (circVel2D t) = 0) ∧
      (∀ t ∈ tildeI, singularDenomA (β t) = 0) := by
  intro β tildeI
  obtain ⟨_, _, _, _, _, hpsi⟩ := theorem1_circular_singular_witness
  have hsub : tildeI ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnt : tildeI.Nontrivial :=
    ⟨1 / 4, ⟨le_rfl, by norm_num⟩, 3 / 4, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  have hang : ∀ t, specificAngMom (circPos2D t) (circVel2D t) = 1 := fun t ↦ by
    rw [specificAngMom_def, planarCross_apply]
    change Real.cos t * Real.cos t - Real.sin t * -Real.sin t = 1
    calc Real.cos t * Real.cos t - Real.sin t * -Real.sin t
        = Real.cos t ^ 2 + Real.sin t ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq t
  have hnorm : ∀ t, ‖circPos2D t‖ = 1 := fun t ↦ by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    change √(‖Real.cos t‖ ^ 2 + ‖Real.sin t‖ ^ 2) = 1; simp [Real.cos_sq_add_sin_sq]
  have hevec : ∀ t, eccentricityVec 1 (circPos2D t) (circVel2D t) = 0 := fun t ↦ by
    rw [eccentricityVec_def, hang t, hnorm t]
    ext i; match i with
    | 0 =>
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.neg_apply, rot90_apply_zero,
        PiLp.zero_apply]
      change (1 / 1) * - -(Real.cos t) - 1⁻¹ * Real.cos t = 0
      ring
    | 1 =>
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.neg_apply, rot90_apply_one,
        PiLp.zero_apply]
      change (1 / 1) * -(-Real.sin t) - 1⁻¹ * Real.sin t = 0
      ring
  refine ⟨hsub, Set.ordConnected_Icc, hnt, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [SpacecraftParams.unit_mu, eccentricity_def, hevec t, norm_zero]
  · rw [singularDenomA_eq_cos_mul]; simp [β, Real.cos_pi_div_two]

end Theorem2Part2

end Papers.arxiv_2311_04123
