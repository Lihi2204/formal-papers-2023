module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Akter, M. M. Rizvi, M. Forkan, "A new
   mathematical model and algorithm for the optimal path to intercept a moving target",
   arXiv:2310.17856, https://arxiv.org/abs/2310.17856. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17856.InterceptionModel
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Speed-Dependent Turning Radius, Analytical Special Cases, and Numerical Scenarios

Formalization of the turning-radius speed-dynamics law `R = |V_P| / |θ̇|`, closed-form global
optimality for collinear moving-target interception, special-case analyses (equal pursuer and
target speeds, and targets starting strictly inside the pursuer's turning circle), and benchmark
problem configurations from `arXiv:2310.17856`.

## Main declarations

* `Papers.arxiv_2310_17856.turningRadiusFromSpeeds` and
  `Papers.arxiv_2310_17856.curvatureFromSpeeds`: turning radius `R = vP / ω` and maximum
  curvature `a = ω / vP` determined by linear speed `vP` and angular speed `ω`.
* `Papers.arxiv_2310_17856.curvatureFromSpeeds_eq_inv_turningRadius`,
  `Papers.arxiv_2310_17856.turningRadiusFromSpeeds_strictAnti_angularSpeed`, and
  `Papers.arxiv_2310_17856.turningRadiusFromSpeeds_strictMono_linearSpeed`: reciprocal and
  monotonicity laws relating turning radius to angular and linear speeds.
* `Papers.arxiv_2310_17856.chord_le_pursuerLength`: Euclidean chord-length bound `‖I - P₀‖ ≤
  ξ₁ + ξ₂ + ξ₃` for any concatenated `LRS` Dubins path.
* `Papers.arxiv_2310_17856.collinear_straight_feasible` and
  `Papers.arxiv_2310_17856.collinear_straight_global_optimal`: closed-form feasibility and
  global optimality of the straight-line interception path `ξ₁ = ξ₂ = 0` for collinear motion.
* `Papers.arxiv_2310_17856.exists_equalSpeed_collinear_feasible` and
  `Papers.arxiv_2310_17856.headOn_equalSpeed_global_optimal`: equal-velocity (`vP = vT`)
  interception feasibility and head-on global optimality.
* `Papers.arxiv_2310_17856.leftTurningCircleCenter`,
  `Papers.arxiv_2310_17856.leftTurningCircle_dist_sq_eq`,
  `Papers.arxiv_2310_17856.targetInsideTurningCircleProblem`,
  `Papers.arxiv_2310_17856.targetInsideTurningCircleProblem_mem_interior`,
  `Papers.arxiv_2310_17856.targetInsideTurningCircleProblem_exists_ls`, and
  `Papers.arxiv_2310_17856.targetInsideTurningCircleProblem_ls_exits_circle`: exclusion of
  interception strictly inside the turning circle and constructive `LS + S_T` interception outside
  the circle when the target starts inside.
* `Papers.arxiv_2310_17856.example1Problem`,
  `Papers.arxiv_2310_17856.example1RightTargetProblem`,
  `Papers.arxiv_2310_17856.example3Problem`,
  `Papers.arxiv_2310_17856.example1LargeRadiusProblem1`,
  `Papers.arxiv_2310_17856.example1LargeRadiusProblem2`,
  `Papers.arxiv_2310_17856.example2Problem`,
  `Papers.arxiv_2310_17856.example2SpeedDynamicsRadii`, and
  `Papers.arxiv_2310_17856.lookerComparisonProblem`: benchmark problem definitions and exact
  turning-radius evaluations for the numerical experiments.

## Source correspondence

* Section 3 (`Proposition \ref{turnradi}`): geometric exclusion of interception inside the
  pursuer's turning circle.
* Section 6 (`\label{sec6}`, Examples 1–3, Tables 1–4): numerical experiment configurations and
  feasibility verification.
* Subsection 6.1 (Example 2, Tables 5–6): turning radius `R = |V_P| / |θ̇|` via linear and angular
  speeds, target initially inside the turning circle, and equal-velocity (`|V_P| = |V_T|`)
  interception.
* Subsection 6.2 (Table 7): benchmark comparison configuration against Looker (2008).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_17856

/-! ### Turning Radius via Linear and Angular Speed Dynamics -/

/-- Minimum turning radius `R = vP / ω` determined by linear speed `vP` and angular speed `ω`. -/
noncomputable def turningRadiusFromSpeeds (vP ω : ℝ) : ℝ :=
  vP / ω

/-- Maximum turning curvature `a = ω / vP` determined by linear speed `vP` and angular speed `ω`.
-/
noncomputable def curvatureFromSpeeds (vP ω : ℝ) : ℝ :=
  ω / vP

/-- Curvature `ω / vP` equals the reciprocal `1 / R` of the turning radius `R = vP / ω`. -/
theorem curvatureFromSpeeds_eq_inv_turningRadius (vP ω : ℝ) :
    curvatureFromSpeeds vP ω = 1 / turningRadiusFromSpeeds vP ω := by
  simp only [curvatureFromSpeeds, turningRadiusFromSpeeds, one_div, inv_div]

/-- At a fixed positive linear speed `vP > 0`, the turning radius `vP / ω` is strictly antitone in
the positive angular speed `ω` (faster turning produces a tighter turning circle). -/
theorem turningRadiusFromSpeeds_strictAnti_angularSpeed {vP ω₁ ω₂ : ℝ}
    (hvP : 0 < vP) (hω₁ : 0 < ω₁) (hω₁₂ : ω₁ < ω₂) :
    turningRadiusFromSpeeds vP ω₂ < turningRadiusFromSpeeds vP ω₁ :=
  div_lt_div_of_pos_left hvP hω₁ hω₁₂

/-- At a fixed positive angular speed `ω > 0`, the turning radius `vP / ω` is strictly monotone in
the linear speed `vP` (higher linear speed requires a wider turning circle). -/
theorem turningRadiusFromSpeeds_strictMono_linearSpeed {ω vP₁ vP₂ : ℝ}
    (hω : 0 < ω) (hvP₁₂ : vP₁ < vP₂) :
    turningRadiusFromSpeeds vP₁ ω < turningRadiusFromSpeeds vP₂ ω :=
  div_lt_div_of_pos_right hvP₁₂ hω

/-- Along a constant-curvature turn with `a > 0` and linear speed `vP > 0`, the angular rate is
`ω = a * vP`, yielding turning radius `1 / a` and curvature `a`. -/
theorem turningRadiusFromSpeeds_and_curvature_of_rate {vP a : ℝ} (hvP : 0 < vP) (ha : 0 < a) :
    turningRadiusFromSpeeds vP (a * vP) = 1 / a ∧
      curvatureFromSpeeds vP (a * vP) = a := by
  simp only [turningRadiusFromSpeeds, curvatureFromSpeeds]
  constructor
  · field_simp [hvP.ne', ha.ne']
  · field_simp [hvP.ne']

/-! ### Euclidean Chord-Length Bound and Collinear Global Optimality -/

/-- Helper: Euclidean chord length of a single constant-curvature circular arc of radius `1 / a`
(`a > 0`) subtending signed angle `δ` satisfies `‖(Δx, Δy)‖ ≤ |δ| / a`. -/
private theorem arc_chord_norm_le {a δ θ₁ θ₂ : ℝ} (ha : 0 < a) (hdiff : θ₁ - θ₂ = δ) :
    ‖planeVec ((1 / a) * (Real.sin θ₁ - Real.sin θ₂))
      (-(1 / a) * (Real.cos θ₁ - Real.cos θ₂))‖ ≤ |δ| / a := by
  have hsq :
      ‖planeVec ((1 / a) * (Real.sin θ₁ - Real.sin θ₂))
        (-(1 / a) * (Real.cos θ₁ - Real.cos θ₂))‖ ^ 2 ≤ (|δ| / a) ^ 2 := by
    rw [norm_sq_planeVec]
    have htrig :
        (Real.sin θ₁ - Real.sin θ₂) ^ 2 + (Real.cos θ₁ - Real.cos θ₂) ^ 2 =
          4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have hcos_sub : Real.cos (θ₁ - θ₂) =
          Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ := Real.cos_sub θ₁ θ₂
      have hhalf : Real.sin ((θ₁ - θ₂) / 2) ^ 2 = (1 - Real.cos (θ₁ - θ₂)) / 2 := by
        have h0 := Real.sin_sq_eq_half_sub ((θ₁ - θ₂) / 2)
        have hangle : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
        rw [hangle] at h0
        linarith
      have h1 := Real.cos_sq_add_sin_sq θ₁
      have h2 := Real.cos_sq_add_sin_sq θ₂
      linarith
    have hsin_bound : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ (δ / 2) ^ 2 := by
      have habs : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |δ / 2| := by
        rw [hdiff]
        exact @Real.abs_sin_le_abs (δ / 2)
      have hmul := mul_self_le_mul_self (abs_nonneg _) habs
      have hsq1 : |Real.sin ((θ₁ - θ₂) / 2)| * |Real.sin ((θ₁ - θ₂) / 2)| =
          Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
        rw [← sq, sq_abs]
      have hsq2 : |δ / 2| * |δ / 2| = (δ / 2) ^ 2 := by
        rw [← sq, sq_abs]
      linarith
    have hinv_nonneg : 0 ≤ (1 / a) ^ 2 := by positivity
    calc
      ((1 / a) * (Real.sin θ₁ - Real.sin θ₂)) ^ 2 +
          (-(1 / a) * (Real.cos θ₁ - Real.cos θ₂)) ^ 2
        = (1 / a) ^ 2 * ((Real.sin θ₁ - Real.sin θ₂) ^ 2 + (Real.cos θ₁ - Real.cos θ₂) ^ 2) := by
          ring
      _ = (1 / a) ^ 2 * (4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2) := by rw [htrig]
      _ ≤ (1 / a) ^ 2 * (4 * (δ / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hinv_nonneg
      _ = (|δ| / a) ^ 2 := by
          have : |δ| ^ 2 = δ ^ 2 := sq_abs δ
          calc
            (1 / a) ^ 2 * (4 * (δ / 2) ^ 2) = δ ^ 2 / a ^ 2 := by ring
            _ = |δ| ^ 2 / a ^ 2 := by rw [this]
            _ = (|δ| / a) ^ 2 := by ring
  have hnonneg : 0 ≤ |δ| / a := div_nonneg (abs_nonneg δ) ha.le
  nlinarith [norm_nonneg (planeVec ((1 / a) * (Real.sin θ₁ - Real.sin θ₂))
    (-(1 / a) * (Real.cos θ₁ - Real.cos θ₂)))]

/-- Helper: Euclidean displacement along any constant-curvature `dubinsArc` segment of speed `1`
over `[t₀, t₁]` (`t₀ ≤ t₁`, `u ≠ 0`) is bounded above by the elapsed duration `t₁ - t₀`. -/
private theorem dubinsArc_chord_le {x₀ y₀ θ₀ u t₀ t₁ : ℝ} (hu : u ≠ 0) (ht : t₀ ≤ t₁) :
    ‖planeVec (dubinsArcX x₀ θ₀ u 1 t₀ t₁) (dubinsArcY y₀ θ₀ u 1 t₀ t₁) - planeVec x₀ y₀‖ ≤
      t₁ - t₀ := by
  have htraj := dubinsArc_isTrajectory (vP := 1) (a := |u|) (x₀ := x₀) (y₀ := y₀) (θ₀ := θ₀)
    (t₀ := t₀) (tf := t₁) hu le_rfl
  rw [isDubinsPursuerTrajectory_iff] at htraj
  obtain ⟨hx₀, hy₀, _, hode⟩ := htraj
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    planeVec (dubinsArcX x₀ θ₀ u 1 t₀ t) (dubinsArcY y₀ θ₀ u 1 t₀ t)
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    planeVec (Real.cos (θ₀ + u * 1 * (t - t₀))) (Real.sin (θ₀ + u * 1 * (t - t₀)))
  have hv_norm : ∀ t : ℝ, ‖v t‖ = 1 := by
    intro t
    dsimp only [v]
    rw [norm_planeVec, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt γ (v t) t := by
    intro t ht_mem
    obtain ⟨hx, hy, _, _⟩ := hode t ht_mem
    have hfun : γ = fun s ↦
        dubinsArcX x₀ θ₀ u 1 t₀ s • planeVec 1 0 +
          dubinsArcY y₀ θ₀ u 1 t₀ s • planeVec 0 1 := by
      funext s
      exact planeVec_eq_smul_add_smul _ _
    rw [hfun]
    have hd := (hx.smul_const (planeVec 1 0)).add (hy.smul_const (planeVec 0 1))
    convert hd using 1
    ext i
    fin_cases i <;> simp [v, mul_comm]
  have hv_cont : Continuous v := by
    have hfun : v = fun t ↦
        Real.cos (θ₀ + u * 1 * (t - t₀)) • planeVec 1 0 +
          Real.sin (θ₀ + u * 1 * (t - t₀)) • planeVec 0 1 := by
      funext t
      exact planeVec_eq_smul_add_smul _ _
    rw [hfun]
    fun_prop
  have hint : (∫ t in t₀..t₁, v t) = γ t₁ - γ t₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht_mem ↦ ?_)
      (hv_cont.intervalIntegrable t₀ t₁)
    rw [Set.uIcc_of_le ht] at ht_mem
    exact hderiv t ht_mem
  have hγ₀ : γ t₀ = planeVec x₀ y₀ := by
    dsimp only [γ]
    rw [hx₀, hy₀]
  have hnorm_int : ‖∫ t in t₀..t₁, v t‖ ≤ ∫ t in t₀..t₁, ‖v t‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht
  have hunit : (∫ t in t₀..t₁, ‖v t‖) = t₁ - t₀ := by
    simp only [hv_norm, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [← hγ₀, ← hint]
  exact hnorm_int.trans_eq hunit

/-- Helper: Euclidean displacement along any straight-line `dubinsStraight` segment of speed `1`
over `[t₀, t₁]` (`t₀ ≤ t₁`) is bounded above by the elapsed duration `t₁ - t₀`. -/
private theorem dubinsStraight_chord_le {x₀ y₀ θ₀ t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    ‖planeVec (dubinsStraightX x₀ θ₀ 1 t₀ t₁) (dubinsStraightY y₀ θ₀ 1 t₀ t₁) -
      planeVec x₀ y₀‖ ≤ t₁ - t₀ := by
  have htraj := dubinsStraight_isTrajectory (vP := 1) (a := 0) (x₀ := x₀) (y₀ := y₀) (θ₀ := θ₀)
    (t₀ := t₀) (tf := t₁) le_rfl
  rw [isDubinsPursuerTrajectory_iff] at htraj
  obtain ⟨hx₀, hy₀, _, hode⟩ := htraj
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    planeVec (dubinsStraightX x₀ θ₀ 1 t₀ t) (dubinsStraightY y₀ θ₀ 1 t₀ t)
  have hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt γ (unitTangent θ₀) t := by
    intro t ht_mem
    obtain ⟨hx, hy, _, _⟩ := hode t ht_mem
    have hfun : γ = fun s ↦
        dubinsStraightX x₀ θ₀ 1 t₀ s • planeVec 1 0 +
          dubinsStraightY y₀ θ₀ 1 t₀ s • planeVec 0 1 := by
      funext s
      exact planeVec_eq_smul_add_smul _ _
    rw [hfun]
    have hd := (hx.smul_const (planeVec 1 0)).add (hy.smul_const (planeVec 0 1))
    convert hd using 1
    ext i
    fin_cases i <;> simp [mul_comm]
  have hint : (∫ _ in t₀..t₁, unitTangent θ₀) = γ t₁ - γ t₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht_mem ↦ ?_)
      intervalIntegrable_const
    rw [Set.uIcc_of_le ht] at ht_mem
    exact hderiv t ht_mem
  have hγ₀ : γ t₀ = planeVec x₀ y₀ := by
    dsimp only [γ]
    rw [hx₀, hy₀]
  have hnorm_int : ‖∫ _ in t₀..t₁, unitTangent θ₀‖ ≤ ∫ _ in t₀..t₁, ‖unitTangent θ₀‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht
  have hunit : (∫ _ in t₀..t₁, ‖unitTangent θ₀‖) = t₁ - t₀ := by
    simp only [norm_unitTangent, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [← hγ₀, ← hint]
  exact hnorm_int.trans_eq hunit

/-- For any `a > 0` and nonnegative segment lengths `ξ₁, ξ₂, ξ₃ ≥ 0`, the Euclidean distance
between the pursuer's initial point `P₀` and terminal point `(pursuerEndX, pursuerEndY)` is
bounded above by the total pursuer path length `ξ₁ + ξ₂ + ξ₃`. -/
theorem chord_le_pursuerLength {xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ}
    (ha : 0 < a) (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hξ₃ : 0 ≤ ξ₃) :
    ‖planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃) (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃) -
      planeVec xP₀ yP₀‖ ≤ ξ₁ + ξ₂ + ξ₃ := by
  have hseg := pursuerEnd_from_segments (xP₀ := xP₀) (yP₀ := yP₀) (θP₀ := θP₀)
    (a := a) (vP := 1) (ξ₁ := ξ₁) (ξ₂ := ξ₂) (ξ₃ := ξ₃) ha.ne' one_ne_zero
  dsimp only at hseg
  set x₁ := dubinsArcX xP₀ θP₀ a 1 0 (ξ₁ / 1)
  set y₁ := dubinsArcY yP₀ θP₀ a 1 0 (ξ₁ / 1)
  set θ₁ := thetaP1 θP₀ a ξ₁
  set x₂ := dubinsArcX x₁ θ₁ (-a) 1 (ξ₁ / 1) ((ξ₁ + ξ₂) / 1)
  set y₂ := dubinsArcY y₁ θ₁ (-a) 1 (ξ₁ / 1) ((ξ₁ + ξ₂) / 1)
  set θ₂ := thetaP2 θP₀ a ξ₁ ξ₂
  have h1 : ‖planeVec x₁ y₁ - planeVec xP₀ yP₀‖ ≤ ξ₁ := by
    have hb := dubinsArc_chord_le (x₀ := xP₀) (y₀ := yP₀) (θ₀ := θP₀) (u := a)
      (t₀ := 0) (t₁ := ξ₁ / 1) ha.ne' (by linarith)
    linarith [show ξ₁ / 1 - 0 = ξ₁ by ring]
  have h2 : ‖planeVec x₂ y₂ - planeVec x₁ y₁‖ ≤ ξ₂ := by
    have hb := dubinsArc_chord_le (x₀ := x₁) (y₀ := y₁) (θ₀ := θ₁) (u := -a)
      (t₀ := ξ₁ / 1) (t₁ := (ξ₁ + ξ₂) / 1) (neg_ne_zero.2 ha.ne') (by linarith)
    linarith [show (ξ₁ + ξ₂) / 1 - ξ₁ / 1 = ξ₂ by ring]
  have h3 :
      ‖planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃) (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃) -
        planeVec x₂ y₂‖ ≤ ξ₃ := by
    rw [← hseg.1, ← hseg.2]
    have hb := dubinsStraight_chord_le (x₀ := x₂) (y₀ := y₂) (θ₀ := θ₂)
      (t₀ := (ξ₁ + ξ₂) / 1) (t₁ := (ξ₁ + ξ₂ + ξ₃) / 1) (by linarith)
    linarith [show (ξ₁ + ξ₂ + ξ₃) / 1 - (ξ₁ + ξ₂) / 1 = ξ₃ by ring]
  have htri1 := norm_add_le
    (planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃) (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃) - planeVec x₂ y₂)
    (planeVec x₂ y₂ - planeVec x₁ y₁)
  have htri2 := norm_add_le
    (planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃) (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃) - planeVec x₁ y₁)
    (planeVec x₁ y₁ - planeVec xP₀ yP₀)
  have hsub1 :
      (planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃) (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃) -
        planeVec x₂ y₂) + (planeVec x₂ y₂ - planeVec x₁ y₁) =
      planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃) (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃) -
        planeVec x₁ y₁ := sub_add_sub_cancel _ _ _
  have hsub2 :
      (planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃) (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃) -
        planeVec x₁ y₁) + (planeVec x₁ y₁ - planeVec xP₀ yP₀) =
      planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃) (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃) -
        planeVec xP₀ yP₀ := sub_add_sub_cancel _ _ _
  rw [hsub1] at htri1
  rw [hsub2] at htri2
  linarith

/-- Closed-form straight-chase pursuer length `ξ₃ = d * vP / (vP - vT * cos(θT - θP₀))` for a
target starting at distance `d` ahead along the pursuer's initial heading ray. -/
noncomputable def collinearStraightPursuerLength (prob : InterceptionProblem) (d : ℝ) : ℝ :=
  d * prob.vP / (prob.vP - prob.vT * Real.cos (prob.θT - prob.θP₀))

/-- Closed-form straight-chase target distance `ξ₄ = d * vT / (vP - vT * cos(θT - θP₀))` for a
target starting at distance `d` ahead along the pursuer's initial heading ray. -/
noncomputable def collinearStraightTargetLength (prob : InterceptionProblem) (d : ℝ) : ℝ :=
  d * prob.vT / (prob.vP - prob.vT * Real.cos (prob.θT - prob.θP₀))

/-- Closed-form straight-line interception path `⟨0, 0, ξ₃, ξ₄⟩` (`S + S_T` with zero turning arcs)
for collinear interception. -/
noncomputable def collinearStraightPath (prob : InterceptionProblem) (d : ℝ) : PathLengths :=
  ⟨0, 0, collinearStraightPursuerLength prob d, collinearStraightTargetLength prob d⟩

/-- When the target starts at distance `d ≥ 0` ahead along the pursuer's initial heading ray and
moves collinearly (`sin(θT - θP₀) = 0`) with positive closing speed `vP - vT * cos(θT - θP₀) > 0`,
the closed-form straight path `collinearStraightPath prob d` satisfies all interception and
equal-travel-time constraints. -/
theorem collinear_straight_feasible (prob : InterceptionProblem) {d : ℝ}
    (hvP : 0 < prob.vP) (hvT : 0 < prob.vT)
    (hclosing : prob.vT * Real.cos (prob.θT - prob.θP₀) < prob.vP)
    (hd : 0 ≤ d)
    (hxT : prob.xT₀ = prob.xP₀ + d * Real.cos prob.θP₀)
    (hyT : prob.yT₀ = prob.yP₀ + d * Real.sin prob.θP₀)
    (hcollinearDir : Real.sin (prob.θT - prob.θP₀) = 0) :
    let ξ := collinearStraightPath prob d
    pursuerEndX prob.xP₀ prob.θP₀ prob.a ξ.leftArc ξ.rightArc ξ.straight =
      prob.xT₀ + ξ.target * Real.cos prob.θT ∧
    pursuerEndY prob.yP₀ prob.θP₀ prob.a ξ.leftArc ξ.rightArc ξ.straight =
      prob.yT₀ + ξ.target * Real.sin prob.θT ∧
    prob.vT * (ξ.leftArc + ξ.rightArc + ξ.straight) - prob.vP * ξ.target = 0 ∧
    0 ≤ ξ.leftArc ∧ 0 ≤ ξ.rightArc ∧ 0 ≤ ξ.straight ∧ 0 ≤ ξ.target := by
  dsimp only [collinearStraightPath]
  have hdenom : 0 < prob.vP - prob.vT * Real.cos (prob.θT - prob.θP₀) := sub_pos.2 hclosing
  have hcosT : Real.cos prob.θT = Real.cos (prob.θT - prob.θP₀) * Real.cos prob.θP₀ := by
    have hang : prob.θT = (prob.θT - prob.θP₀) + prob.θP₀ := (sub_add_cancel prob.θT prob.θP₀).symm
    nth_rw 1 [hang]
    rw [Real.cos_add, hcollinearDir]
    ring
  have hsinT : Real.sin prob.θT = Real.cos (prob.θT - prob.θP₀) * Real.sin prob.θP₀ := by
    have hang : prob.θT = (prob.θT - prob.θP₀) + prob.θP₀ := (sub_add_cancel prob.θT prob.θP₀).symm
    nth_rw 1 [hang]
    rw [Real.sin_add, hcollinearDir]
    ring
  have hend := pursuerEnd_ls prob.xP₀ prob.yP₀ prob.θP₀ prob.a 0
    (collinearStraightPursuerLength prob d)
  simp only [mul_zero, add_zero, sub_self] at hend
  refine ⟨?_, ?_, ?_, le_rfl, le_rfl, ?_, ?_⟩
  · rw [hend.1]
    simp only [collinearStraightPursuerLength, collinearStraightTargetLength, hxT, hcosT]
    field_simp [hdenom.ne']
    ring
  · rw [hend.2]
    simp only [collinearStraightPursuerLength, collinearStraightTargetLength, hyT, hsinT]
    field_simp [hdenom.ne']
    ring
  · simp only [collinearStraightPursuerLength, collinearStraightTargetLength, zero_add]
    field_simp [hdenom.ne']
    ring
  · exact div_nonneg (mul_nonneg hd hvP.le) hdenom.le
  · exact div_nonneg (mul_nonneg hd hvT.le) hdenom.le

/-- Global optimality lower bound for the closed-form straight path `collinearStraightPath prob d`:
whenever `prob.a > 0`, `prob.vP > 0`, `prob.vT > 0`, the target starts at
`(prob.xP₀ + d * cos θP₀, prob.yP₀ + d * sin θP₀)`, and `vP - vT * cos(θT - θP₀) > 0`,
`collinearStraightPath prob d` bounds from below the target distance, pursuer length, and
combined path length `ξ₁ + ξ₂ + ξ₃ + ξ₄` of every feasible `LRS + S_T` trajectory. -/
theorem collinear_straight_global_optimal (prob : InterceptionProblem) {d : ℝ}
    (ha : 0 < prob.a) (hvP : 0 < prob.vP) (hvT : 0 < prob.vT)
    (hclosing : prob.vT * Real.cos (prob.θT - prob.θP₀) < prob.vP)
    (hxT : prob.xT₀ = prob.xP₀ + d * Real.cos prob.θP₀)
    (hyT : prob.yT₀ = prob.yP₀ + d * Real.sin prob.θP₀)
    (η : PathLengths)
    (hcoincX : pursuerEndX prob.xP₀ prob.θP₀ prob.a η.leftArc η.rightArc η.straight =
      prob.xT₀ + η.target * Real.cos prob.θT)
    (hcoincY : pursuerEndY prob.yP₀ prob.θP₀ prob.a η.leftArc η.rightArc η.straight =
      prob.yT₀ + η.target * Real.sin prob.θT)
    (hsync : prob.vT * (η.leftArc + η.rightArc + η.straight) - prob.vP * η.target = 0)
    (hη₁ : 0 ≤ η.leftArc) (hη₂ : 0 ≤ η.rightArc) (hη₃ : 0 ≤ η.straight) :
    let ξ := collinearStraightPath prob d
    ξ.target ≤ η.target ∧
    ξ.leftArc + ξ.rightArc + ξ.straight ≤ η.leftArc + η.rightArc + η.straight ∧
    ξ.leftArc + ξ.rightArc + ξ.straight + ξ.target ≤
      η.leftArc + η.rightArc + η.straight + η.target := by
  dsimp only [collinearStraightPath]
  have hdenom : 0 < prob.vP - prob.vT * Real.cos (prob.θT - prob.θP₀) := sub_pos.2 hclosing
  have hchord :
      ‖planeVec (prob.xT₀ + η.target * Real.cos prob.θT) (prob.yT₀ + η.target * Real.sin prob.θT) -
        planeVec prob.xP₀ prob.yP₀‖ ≤ η.leftArc + η.rightArc + η.straight := by
    rw [← hcoincX, ← hcoincY]
    exact chord_le_pursuerLength ha hη₁ hη₂ hη₃
  have hproj :
      d + η.target * Real.cos (prob.θT - prob.θP₀) ≤ η.leftArc + η.rightArc + η.straight := by
    have hinner :
        inner ℝ
          (planeVec (prob.xT₀ + η.target * Real.cos prob.θT)
            (prob.yT₀ + η.target * Real.sin prob.θT) - planeVec prob.xP₀ prob.yP₀)
          (unitTangent prob.θP₀) = d + η.target * Real.cos (prob.θT - prob.θP₀) := by
      have hvec :
          planeVec (prob.xT₀ + η.target * Real.cos prob.θT)
            (prob.yT₀ + η.target * Real.sin prob.θT) - planeVec prob.xP₀ prob.yP₀ =
          planeVec (d * Real.cos prob.θP₀ + η.target * Real.cos prob.θT)
            (d * Real.sin prob.θP₀ + η.target * Real.sin prob.θT) := by
        ext i
        fin_cases i
        · simp [hxT]; ring
        · simp [hyT]; ring
      have hut : unitTangent prob.θP₀ = planeVec (Real.cos prob.θP₀) (Real.sin prob.θP₀) := by
        ext i
        fin_cases i <;> simp
      rw [hvec, hut, inner_planeVec]
      have hcs := Real.cos_sq_add_sin_sq prob.θP₀
      have hcos_sub := Real.cos_sub prob.θT prob.θP₀
      calc
        (d * Real.cos prob.θP₀ + η.target * Real.cos prob.θT) * Real.cos prob.θP₀ +
            (d * Real.sin prob.θP₀ + η.target * Real.sin prob.θT) * Real.sin prob.θP₀
          = d * (Real.cos prob.θP₀ ^ 2 + Real.sin prob.θP₀ ^ 2) +
              η.target * (Real.cos prob.θT * Real.cos prob.θP₀ +
                Real.sin prob.θT * Real.sin prob.θP₀) := by ring
        _ = d * 1 + η.target * Real.cos (prob.θT - prob.θP₀) := by rw [hcs, hcos_sub]
        _ = d + η.target * Real.cos (prob.θT - prob.θP₀) := by ring
    have hcs_ineq :=
      real_inner_le_norm
        (planeVec (prob.xT₀ + η.target * Real.cos prob.θT)
          (prob.yT₀ + η.target * Real.sin prob.θT) - planeVec prob.xP₀ prob.yP₀)
        (unitTangent prob.θP₀)
    rw [hinner, norm_unitTangent, mul_one] at hcs_ineq
    exact hcs_ineq.trans hchord
  have htarget_ge : collinearStraightTargetLength prob d ≤ η.target := by
    have hmul : prob.vT * (d + η.target * Real.cos (prob.θT - prob.θP₀)) ≤
        prob.vT * (η.leftArc + η.rightArc + η.straight) :=
      mul_le_mul_of_nonneg_left hproj hvT.le
    have hlin : d * prob.vT ≤ (prob.vP - prob.vT * Real.cos (prob.θT - prob.θP₀)) * η.target := by
      linarith
    simp only [collinearStraightTargetLength]
    exact (div_le_iff₀ hdenom).2 (by linarith)
  have hpursuer_ge :
      0 + 0 + collinearStraightPursuerLength prob d ≤ η.leftArc + η.rightArc + η.straight := by
    have hsync0 : prob.vT * (0 + 0 + collinearStraightPursuerLength prob d) =
        prob.vP * collinearStraightTargetLength prob d := by
      simp only [collinearStraightPursuerLength, collinearStraightTargetLength, zero_add]
      field_simp [hdenom.ne']
    have hmul : prob.vT * (0 + 0 + collinearStraightPursuerLength prob d) ≤
        prob.vT * (η.leftArc + η.rightArc + η.straight) := by
      have := mul_le_mul_of_nonneg_left htarget_ge hvP.le
      linarith
    exact le_of_mul_le_mul_left hmul hvT
  exact ⟨htarget_ge, hpursuer_ge, by linarith⟩

/-! ### Special Case 1: Equal Pursuer and Target Speeds (`vP = vT`) -/

/-- Equal-velocity (`vP = vT > 0`) collinear interception: whenever the target starts at distance
`d ≥ 0` ahead along the pursuer's heading ray and does not travel in the identical direction
(`sin(θT - θP₀) = 0` and `cos(θT - θP₀) < 1`), the straight-line path `collinearStraightPath`
satisfies all interception and equal-travel-time constraints. -/
theorem exists_equalSpeed_collinear_feasible (prob : InterceptionProblem) {d : ℝ}
    (hvP : 0 < prob.vP) (hvEq : prob.vT = prob.vP) (hd : 0 ≤ d)
    (hxT : prob.xT₀ = prob.xP₀ + d * Real.cos prob.θP₀)
    (hyT : prob.yT₀ = prob.yP₀ + d * Real.sin prob.θP₀)
    (hcollinearDir : Real.sin (prob.θT - prob.θP₀) = 0)
    (hnotSameDir : Real.cos (prob.θT - prob.θP₀) < 1) :
    ∃ ξ : PathLengths,
      pursuerEndX prob.xP₀ prob.θP₀ prob.a ξ.leftArc ξ.rightArc ξ.straight =
        prob.xT₀ + ξ.target * Real.cos prob.θT ∧
      pursuerEndY prob.yP₀ prob.θP₀ prob.a ξ.leftArc ξ.rightArc ξ.straight =
        prob.yT₀ + ξ.target * Real.sin prob.θT ∧
      prob.vT * (ξ.leftArc + ξ.rightArc + ξ.straight) - prob.vP * ξ.target = 0 ∧
      0 ≤ ξ.leftArc ∧ 0 ≤ ξ.rightArc ∧ 0 ≤ ξ.straight ∧ 0 ≤ ξ.target := by
  have hvT : 0 < prob.vT := hvEq.symm ▸ hvP
  have hclosing : prob.vT * Real.cos (prob.θT - prob.θP₀) < prob.vP := by
    rw [hvEq]
    nlinarith
  exact ⟨collinearStraightPath prob d,
    collinear_straight_feasible prob hvP hvT hclosing hd hxT hyT hcollinearDir⟩

/-- Head-on equal-velocity (`vP = vT > 0`, `θT = θP₀ + π`) global optimality: the midpoint
meeting path `⟨0, 0, d / 2, d / 2⟩` is feasible and globally minimizes total path length
whenever `0 < prob.a`, `0 < prob.vP`, and `0 ≤ d`. -/
theorem headOn_equalSpeed_global_optimal (prob : InterceptionProblem) {d : ℝ}
    (ha : 0 < prob.a) (hvP : 0 < prob.vP) (hvEq : prob.vT = prob.vP) (hd : 0 ≤ d)
    (hxT : prob.xT₀ = prob.xP₀ + d * Real.cos prob.θP₀)
    (hyT : prob.yT₀ = prob.yP₀ + d * Real.sin prob.θP₀)
    (hheadOn : prob.θT = prob.θP₀ + Real.pi) :
    (pursuerEndX prob.xP₀ prob.θP₀ prob.a 0 0 (d / 2) =
      prob.xT₀ + (d / 2) * Real.cos prob.θT ∧
     pursuerEndY prob.yP₀ prob.θP₀ prob.a 0 0 (d / 2) =
      prob.yT₀ + (d / 2) * Real.sin prob.θT ∧
     prob.vT * (0 + 0 + d / 2) - prob.vP * (d / 2) = 0 ∧
     0 ≤ d / 2) ∧
    (∀ η : PathLengths,
      pursuerEndX prob.xP₀ prob.θP₀ prob.a η.leftArc η.rightArc η.straight =
        prob.xT₀ + η.target * Real.cos prob.θT →
      pursuerEndY prob.yP₀ prob.θP₀ prob.a η.leftArc η.rightArc η.straight =
        prob.yT₀ + η.target * Real.sin prob.θT →
      prob.vT * (η.leftArc + η.rightArc + η.straight) - prob.vP * η.target = 0 →
      0 ≤ η.leftArc → 0 ≤ η.rightArc → 0 ≤ η.straight →
      d / 2 + d / 2 ≤ η.leftArc + η.rightArc + η.straight + η.target) := by
  have hvT : 0 < prob.vT := hvEq.symm ▸ hvP
  have hdiff : prob.θT - prob.θP₀ = Real.pi := by linarith
  have hsin : Real.sin (prob.θT - prob.θP₀) = 0 := by rw [hdiff, Real.sin_pi]
  have hcos : Real.cos (prob.θT - prob.θP₀) = -1 := by rw [hdiff, Real.cos_pi]
  have hclosing : prob.vT * Real.cos (prob.θT - prob.θP₀) < prob.vP := by
    rw [hcos, hvEq]
    linarith
  have hlen : collinearStraightPursuerLength prob d = d / 2 ∧
      collinearStraightTargetLength prob d = d / 2 := by
    simp only [collinearStraightPursuerLength, collinearStraightTargetLength, hcos, hvEq]
    constructor <;> · field_simp [hvP.ne']; ring
  have hfeas := collinear_straight_feasible prob hvP hvT hclosing hd hxT hyT hsin
  dsimp only [collinearStraightPath] at hfeas
  rw [hlen.1, hlen.2] at hfeas
  refine ⟨⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.2.2.1⟩, ?_⟩
  intro η hcx hcy hsync hη₁ hη₂ hη₃
  have hopt := collinear_straight_global_optimal prob ha hvP hvT hclosing hxT hyT
    η hcx hcy hsync hη₁ hη₂ hη₃
  dsimp only [collinearStraightPath] at hopt
  rw [hlen.1, hlen.2] at hopt
  linarith [hopt.2.2]

/-! ### Special Case 2: Target Initially Inside the Pursuer's Turning Circle -/

/-- Center `(xP₀ - (1 / a) * sin θP₀, yP₀ + (1 / a) * cos θP₀)` of the pursuer's left-turn
circle of radius `R = 1 / a`. -/
noncomputable def leftTurningCircleCenter (prob : InterceptionProblem) :
    EuclideanSpace ℝ (Fin 2) :=
  planeVec
    (prob.xP₀ - (1 / prob.a) * Real.sin prob.θP₀)
    (prob.yP₀ + (1 / prob.a) * Real.cos prob.θP₀)

/-- Pythagorean distance identity from the left turning circle center `C_L` to the terminal point
of any `LS` pursuer trajectory (`ξ₂ = 0`): `‖I - C_L‖ ^ 2 = (1 / a) ^ 2 + ξ₃ ^ 2`. In particular,
no `LS + S_T` interception point can lie strictly inside the turning circle (`‖I - C_L‖ < 1 / a`).
-/
theorem leftTurningCircle_dist_sq_eq (prob : InterceptionProblem) (ξ₁ ξ₃ : ℝ) :
    ‖planeVec (pursuerEndX prob.xP₀ prob.θP₀ prob.a ξ₁ 0 ξ₃)
        (pursuerEndY prob.yP₀ prob.θP₀ prob.a ξ₁ 0 ξ₃) -
      leftTurningCircleCenter prob‖ ^ 2 = (1 / prob.a) ^ 2 + ξ₃ ^ 2 := by
  have hend := pursuerEnd_ls prob.xP₀ prob.yP₀ prob.θP₀ prob.a ξ₁ ξ₃
  have hdiff :
      planeVec (pursuerEndX prob.xP₀ prob.θP₀ prob.a ξ₁ 0 ξ₃)
        (pursuerEndY prob.yP₀ prob.θP₀ prob.a ξ₁ 0 ξ₃) -
      leftTurningCircleCenter prob =
      planeVec ((1 / prob.a) * Real.sin (prob.θP₀ + prob.a * ξ₁) +
          ξ₃ * Real.cos (prob.θP₀ + prob.a * ξ₁))
        (-(1 / prob.a) * Real.cos (prob.θP₀ + prob.a * ξ₁) +
          ξ₃ * Real.sin (prob.θP₀ + prob.a * ξ₁)) := by
    rw [hend.1, hend.2]
    ext i
    fin_cases i
    · simp [leftTurningCircleCenter]; ring
    · simp [leftTurningCircleCenter]; ring
  rw [hdiff, norm_sq_planeVec]
  set θ₁ := prob.θP₀ + prob.a * ξ₁
  have hcs := Real.cos_sq_add_sin_sq θ₁
  calc
    ((1 / prob.a) * Real.sin θ₁ + ξ₃ * Real.cos θ₁) ^ 2 +
        (-(1 / prob.a) * Real.cos θ₁ + ξ₃ * Real.sin θ₁) ^ 2
      = ((1 / prob.a) ^ 2 + ξ₃ ^ 2) * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by ring
    _ = ((1 / prob.a) ^ 2 + ξ₃ ^ 2) * 1 := by rw [hcs]
    _ = (1 / prob.a) ^ 2 + ξ₃ ^ 2 := mul_one _

/-- Concrete interception scenario in which the target starts at `(0, 5)` strictly inside the
pursuer's left turning circle of radius `R = 10` (`a = 1 / 10`) centered at `(0, 10)`, with
pursuer initial state `P(0, 0, 0)`, target heading `0`, and speeds `vP = 5`, `vT = 1`. -/
noncomputable def targetInsideTurningCircleProblem : InterceptionProblem where
  xP₀ := 0
  yP₀ := 0
  θP₀ := 0
  xT₀ := 0
  yT₀ := 5
  θT := 0
  vP := 5
  vT := 1
  a := 1 / 10

/-- In `targetInsideTurningCircleProblem`, the target's initial position `(0, 5)` lies strictly
inside the pursuer's left turning circle of radius `1 / a = 10`. -/
theorem targetInsideTurningCircleProblem_mem_interior :
    ‖planeVec targetInsideTurningCircleProblem.xT₀ targetInsideTurningCircleProblem.yT₀ -
      leftTurningCircleCenter targetInsideTurningCircleProblem‖ <
      1 / targetInsideTurningCircleProblem.a := by
  have hdist :
      ‖planeVec targetInsideTurningCircleProblem.xT₀ targetInsideTurningCircleProblem.yT₀ -
        leftTurningCircleCenter targetInsideTurningCircleProblem‖ = 5 := by
    have hvec :
        planeVec targetInsideTurningCircleProblem.xT₀ targetInsideTurningCircleProblem.yT₀ -
          leftTurningCircleCenter targetInsideTurningCircleProblem = planeVec 0 (-5) := by
      ext i
      fin_cases i <;>
        simp [targetInsideTurningCircleProblem, leftTurningCircleCenter]; norm_num
    rw [hvec, norm_planeVec]
    have h25 : (0 : ℝ) ^ 2 + (-5) ^ 2 = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  rw [hdist]
  norm_num [targetInsideTurningCircleProblem]

/-- Even though the target in `targetInsideTurningCircleProblem` starts strictly inside the
pursuer's turning circle, a feasible `LS + S_T` interception path exists. -/
theorem targetInsideTurningCircleProblem_exists_ls :
    ∃ ξ : PathLengths, targetInsideTurningCircleProblem.IsLSFeasible ξ :=
  exists_isLSFeasible_of_lt_speed targetInsideTurningCircleProblem
    (by norm_num [targetInsideTurningCircleProblem])
    (by norm_num [targetInsideTurningCircleProblem])
    (by norm_num [targetInsideTurningCircleProblem])

/-- Any `LS + S_T` interception solution `(ξ₁, 0, ξ₃, ξ₄)` for `targetInsideTurningCircleProblem`
has strictly positive straight exit segment `0 < ξ₃`, so interception occurs strictly outside the
pursuer's left turning circle (`1 / a < ‖I - C_L‖`). -/
theorem targetInsideTurningCircleProblem_ls_exits_circle {ξ₁ ξ₃ ξ₄ : ℝ}
    (hξ₃_nonneg : 0 ≤ ξ₃) (hξ₄_nonneg : 0 ≤ ξ₄)
    (hcx : pursuerEndX targetInsideTurningCircleProblem.xP₀
      targetInsideTurningCircleProblem.θP₀ targetInsideTurningCircleProblem.a ξ₁ 0 ξ₃ =
      targetInsideTurningCircleProblem.xT₀ +
        ξ₄ * Real.cos targetInsideTurningCircleProblem.θT)
    (hcy : pursuerEndY targetInsideTurningCircleProblem.yP₀
      targetInsideTurningCircleProblem.θP₀ targetInsideTurningCircleProblem.a ξ₁ 0 ξ₃ =
      targetInsideTurningCircleProblem.yT₀ +
        ξ₄ * Real.sin targetInsideTurningCircleProblem.θT)
    (hsync : targetInsideTurningCircleProblem.vT * (ξ₁ + 0 + ξ₃) -
      targetInsideTurningCircleProblem.vP * ξ₄ = 0) :
    0 < ξ₃ ∧
    1 / targetInsideTurningCircleProblem.a <
      ‖planeVec
          (pursuerEndX targetInsideTurningCircleProblem.xP₀
            targetInsideTurningCircleProblem.θP₀ targetInsideTurningCircleProblem.a ξ₁ 0 ξ₃)
          (pursuerEndY targetInsideTurningCircleProblem.yP₀
            targetInsideTurningCircleProblem.θP₀ targetInsideTurningCircleProblem.a ξ₁ 0 ξ₃) -
        leftTurningCircleCenter targetInsideTurningCircleProblem‖ := by
  have hstraight_pos : 0 < ξ₃ := by
    by_contra hle
    push Not at hle
    have hξ₃_zero : ξ₃ = 0 := le_antisymm hle hξ₃_nonneg
    have hend := pursuerEnd_ls targetInsideTurningCircleProblem.xP₀
      targetInsideTurningCircleProblem.yP₀ targetInsideTurningCircleProblem.θP₀
      targetInsideTurningCircleProblem.a ξ₁ 0
    rw [hξ₃_zero] at hcx hcy hsync
    rw [hend.1] at hcx
    rw [hend.2] at hcy
    simp only [targetInsideTurningCircleProblem, Real.sin_zero, Real.cos_zero,
      zero_add, sub_zero, zero_mul, add_zero, one_mul] at hcx hcy hsync
    have hcos_eq : Real.cos (1 / 10 * ξ₁) = 1 / 2 := by linarith
    have hsin_eq : 10 * Real.sin (1 / 10 * ξ₁) = ξ₄ := by linarith
    have hsync_eq : ξ₁ = 5 * ξ₄ := by linarith
    have hsin_sq : Real.sin (1 / 10 * ξ₁) ^ 2 = 3 / 4 := by
      have hcs := Real.cos_sq_add_sin_sq (1 / 10 * ξ₁)
      rw [hcos_eq] at hcs
      linarith
    have hξ₄_sq : ξ₄ ^ 2 = 75 := by
      calc
        ξ₄ ^ 2 = (10 * Real.sin (1 / 10 * ξ₁)) ^ 2 := by rw [hsin_eq]
        _ = 100 * Real.sin (1 / 10 * ξ₁) ^ 2 := by ring
        _ = 100 * (3 / 4) := by rw [hsin_sq]
        _ = 75 := by norm_num
    have hξ₄_gt : 8 < ξ₄ := by nlinarith
    have hξ₄_le : ξ₄ ≤ 10 := by
      have h1 := Real.abs_sin_le_one (1 / 10 * ξ₁)
      have h2 : Real.sin (1 / 10 * ξ₁) ≤ 1 := (abs_le.1 h1).2
      linarith
    set α := 1 / 10 * ξ₁
    have hα_gt : 4 < α := by dsimp only [α]; linarith
    have hα_le : α ≤ 5 := by dsimp only [α]; linarith
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hsub_mem : 2 * Real.pi - α ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith, by linarith⟩
    have hpi3_mem : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith, by linarith⟩
    have hpi3_lt : Real.pi / 3 < 2 * Real.pi - α := by linarith
    have hcos_lt : Real.cos α < 1 / 2 := by
      have hper : Real.cos (2 * Real.pi - α) = Real.cos α := by simp
      rw [← hper, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos hpi3_mem hsub_mem hpi3_lt
    linarith
  refine ⟨hstraight_pos, ?_⟩
  have hpyth := leftTurningCircle_dist_sq_eq targetInsideTurningCircleProblem ξ₁ ξ₃
  have hrad_pos : 0 < 1 / targetInsideTurningCircleProblem.a := by
    norm_num [targetInsideTurningCircleProblem]
  have hsq_gt :
      (1 / targetInsideTurningCircleProblem.a) ^ 2 <
        ‖planeVec
            (pursuerEndX targetInsideTurningCircleProblem.xP₀
              targetInsideTurningCircleProblem.θP₀ targetInsideTurningCircleProblem.a ξ₁ 0 ξ₃)
            (pursuerEndY targetInsideTurningCircleProblem.yP₀
              targetInsideTurningCircleProblem.θP₀ targetInsideTurningCircleProblem.a ξ₁ 0 ξ₃) -
          leftTurningCircleCenter targetInsideTurningCircleProblem‖ ^ 2 := by
    rw [hpyth]
    nlinarith
  nlinarith [norm_nonneg (planeVec
    (pursuerEndX targetInsideTurningCircleProblem.xP₀
      targetInsideTurningCircleProblem.θP₀ targetInsideTurningCircleProblem.a ξ₁ 0 ξ₃)
    (pursuerEndY targetInsideTurningCircleProblem.yP₀
      targetInsideTurningCircleProblem.θP₀ targetInsideTurningCircleProblem.a ξ₁ 0 ξ₃) -
    leftTurningCircleCenter targetInsideTurningCircleProblem)]

/-! ### Numerical Experiment Parameter Configurations -/

/-- Benchmark interception problem with pursuer `P(0, 0, 2π/3)`, target `T(-5, 0, π/2)`, speeds
`vP = 5`, `vT = 1`, and turning radius `R = 1` (`a = 1`). -/
noncomputable def example1Problem : InterceptionProblem where
  xP₀ := 0
  yP₀ := 0
  θP₀ := 2 * Real.pi / 3
  xT₀ := -5
  yT₀ := 0
  θT := Real.pi / 2
  vP := 5
  vT := 1
  a := 1

/-- Benchmark interception problem with target to the right of the pursuer: `P(0, 0, π/3)`,
`T(8, -2, 2π/3)`, speeds `vP = 5`, `vT = 2`, and turning radius `R = 1` (`a = 1`). -/
noncomputable def example1RightTargetProblem : InterceptionProblem where
  xP₀ := 0
  yP₀ := 0
  θP₀ := Real.pi / 3
  xT₀ := 8
  yT₀ := -2
  θT := 2 * Real.pi / 3
  vP := 5
  vT := 2
  a := 1

/-- Benchmark interception problem with horizontally moving target: `P(0, 0, π/3)`, `T(8, 3, π)`,
speeds `vP = 5`, `vT = 2`, and turning radius `R = 1` (`a = 1`). -/
noncomputable def example3Problem : InterceptionProblem where
  xP₀ := 0
  yP₀ := 0
  θP₀ := Real.pi / 3
  xT₀ := 8
  yT₀ := 3
  θT := Real.pi
  vP := 5
  vT := 2
  a := 1

/-- Benchmark interception problem with larger turning radius `R = 3` (`a = 1 / 3`), pursuer
`P(0, 0, π/3)`, target `T(8, 3, π)`, and speeds `vP = 5`, `vT = 2`. -/
noncomputable def example1LargeRadiusProblem1 : InterceptionProblem where
  xP₀ := 0
  yP₀ := 0
  θP₀ := Real.pi / 3
  xT₀ := 8
  yT₀ := 3
  θT := Real.pi
  vP := 5
  vT := 2
  a := 1 / 3

/-- Benchmark interception problem with larger turning radius `R = 3` (`a = 1 / 3`), pursuer
`P(0, 0, π/3)`, target `T(-1, 10, 3π/2)`, and speeds `vP = 5`, `vT = 2`. -/
noncomputable def example1LargeRadiusProblem2 : InterceptionProblem where
  xP₀ := 0
  yP₀ := 0
  θP₀ := Real.pi / 3
  xT₀ := -1
  yT₀ := 10
  θT := 3 * Real.pi / 2
  vP := 5
  vT := 2
  a := 1 / 3

/-- Speed-dynamics benchmark interception problem parameterized by pursuer angular speed `ω`, with
pursuer `P(0, 0, 2π/3)`, target `T(-100, 0, π/2)`, linear speeds `vP = 12`, `vT = 5`, and
curvature `a = ω / 12`. -/
noncomputable def example2Problem (ω : ℝ) : InterceptionProblem where
  xP₀ := 0
  yP₀ := 0
  θP₀ := 2 * Real.pi / 3
  xT₀ := -100
  yT₀ := 0
  θT := Real.pi / 2
  vP := 12
  vT := 5
  a := curvatureFromSpeeds 12 ω

/-- Benchmark interception problem comparing against Looker (2008), with pursuer `P(1, 0, 0)`,
target `T(2, 2, 5π/4)`, speeds `vP = 10`, `vT = 1`, and turning radius `R = 1` (`a = 1`). -/
noncomputable def lookerComparisonProblem : InterceptionProblem where
  xP₀ := 1
  yP₀ := 0
  θP₀ := 0
  xT₀ := 2
  yT₀ := 2
  θT := 5 * Real.pi / 4
  vP := 10
  vT := 1
  a := 1

/-- Exact turning radii `R = 48`, `R = 12`, and `R = 3` obtained from `R = vP / ω` at linear speed
`vP = 12` for angular speeds `ω = 1 / 4`, `ω = 1`, and `ω = 4`. -/
theorem example2SpeedDynamicsRadii :
    turningRadiusFromSpeeds 12 (1 / 4) = 48 ∧
    turningRadiusFromSpeeds 12 1 = 12 ∧
    turningRadiusFromSpeeds 12 4 = 3 := by
  norm_num [turningRadiusFromSpeeds]

/-- Existence of feasible `LS + S_T` and `RS + S_T` interception paths for the benchmark
configurations `example1Problem`, `example1RightTargetProblem`, `example3Problem`,
`example1LargeRadiusProblem1`, `example1LargeRadiusProblem2`, `example2Problem ω` (for `ω > 0`),
and `lookerComparisonProblem`. -/
theorem benchmarkProblems_have_feasible_paths {ω : ℝ} (hω : 0 < ω) :
    ((∃ ξ, example1Problem.IsLSFeasible ξ) ∧ (∃ ξ, example1Problem.IsRSFeasible ξ)) ∧
    ((∃ ξ, example1RightTargetProblem.IsLSFeasible ξ) ∧
      (∃ ξ, example1RightTargetProblem.IsRSFeasible ξ)) ∧
    ((∃ ξ, example3Problem.IsLSFeasible ξ) ∧ (∃ ξ, example3Problem.IsRSFeasible ξ)) ∧
    ((∃ ξ, example1LargeRadiusProblem1.IsLSFeasible ξ) ∧
      (∃ ξ, example1LargeRadiusProblem1.IsRSFeasible ξ)) ∧
    ((∃ ξ, example1LargeRadiusProblem2.IsLSFeasible ξ) ∧
      (∃ ξ, example1LargeRadiusProblem2.IsRSFeasible ξ)) ∧
    ((∃ ξ, (example2Problem ω).IsLSFeasible ξ) ∧
      (∃ ξ, (example2Problem ω).IsRSFeasible ξ)) ∧
    ((∃ ξ, lookerComparisonProblem.IsLSFeasible ξ) ∧
      (∃ ξ, lookerComparisonProblem.IsRSFeasible ξ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨exists_isLSFeasible_of_lt_speed example1Problem
        (by norm_num [example1Problem]) (by norm_num [example1Problem])
        (by norm_num [example1Problem]),
      exists_isRSFeasible_of_lt_speed example1Problem
        (by norm_num [example1Problem]) (by norm_num [example1Problem])
        (by norm_num [example1Problem])⟩
  · exact ⟨exists_isLSFeasible_of_lt_speed example1RightTargetProblem
        (by norm_num [example1RightTargetProblem]) (by norm_num [example1RightTargetProblem])
        (by norm_num [example1RightTargetProblem]),
      exists_isRSFeasible_of_lt_speed example1RightTargetProblem
        (by norm_num [example1RightTargetProblem]) (by norm_num [example1RightTargetProblem])
        (by norm_num [example1RightTargetProblem])⟩
  · exact ⟨exists_isLSFeasible_of_lt_speed example3Problem
        (by norm_num [example3Problem]) (by norm_num [example3Problem])
        (by norm_num [example3Problem]),
      exists_isRSFeasible_of_lt_speed example3Problem
        (by norm_num [example3Problem]) (by norm_num [example3Problem])
        (by norm_num [example3Problem])⟩
  · exact ⟨exists_isLSFeasible_of_lt_speed example1LargeRadiusProblem1
        (by norm_num [example1LargeRadiusProblem1]) (by norm_num [example1LargeRadiusProblem1])
        (by norm_num [example1LargeRadiusProblem1]),
      exists_isRSFeasible_of_lt_speed example1LargeRadiusProblem1
        (by norm_num [example1LargeRadiusProblem1]) (by norm_num [example1LargeRadiusProblem1])
        (by norm_num [example1LargeRadiusProblem1])⟩
  · exact ⟨exists_isLSFeasible_of_lt_speed example1LargeRadiusProblem2
        (by norm_num [example1LargeRadiusProblem2]) (by norm_num [example1LargeRadiusProblem2])
        (by norm_num [example1LargeRadiusProblem2]),
      exists_isRSFeasible_of_lt_speed example1LargeRadiusProblem2
        (by norm_num [example1LargeRadiusProblem2]) (by norm_num [example1LargeRadiusProblem2])
        (by norm_num [example1LargeRadiusProblem2])⟩
  · have ha : 0 < (example2Problem ω).a := by
      dsimp only [example2Problem, curvatureFromSpeeds]
      positivity
    exact ⟨exists_isLSFeasible_of_lt_speed (example2Problem ω) ha
        (by norm_num [example2Problem]) (by norm_num [example2Problem]),
      exists_isRSFeasible_of_lt_speed (example2Problem ω) ha
        (by norm_num [example2Problem]) (by norm_num [example2Problem])⟩
  · exact ⟨exists_isLSFeasible_of_lt_speed lookerComparisonProblem
        (by norm_num [lookerComparisonProblem]) (by norm_num [lookerComparisonProblem])
        (by norm_num [lookerComparisonProblem]),
      exists_isRSFeasible_of_lt_speed lookerComparisonProblem
        (by norm_num [lookerComparisonProblem]) (by norm_num [lookerComparisonProblem])
        (by norm_num [lookerComparisonProblem])⟩

end Papers.arxiv_2310_17856
