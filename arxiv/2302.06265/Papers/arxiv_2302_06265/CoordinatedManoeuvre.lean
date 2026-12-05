module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_06265.RollExtraction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aerodynamic Velocity, Coordinated Manoeuvres, and Roll Angle Inversion

Lean 4 formalization of the aerodynamic velocity parameterization, the coordinated manoeuvre
condition, the algebraic roll estimator $\phi_{\mathrm{av}}$, Lemma 1, the flat-coordinated turn
decomposition, and the benchmark comparison roll estimators from Nicola Mimmo and Matteo Zanzi,
*High-Performance Motorbike Lean Angle Estimation* (`arXiv:2302.06265`).

## Main declarations

- **Aerodynamic velocity parameterization**:
  `Papers.«arxiv-2302.06265».velFromAero`, `Papers.«arxiv-2302.06265».velDotFromAero`,
  `Papers.«arxiv-2302.06265».hasDerivAt_velFromAero`,
  `Papers.«arxiv-2302.06265».gravityVec`,
  `Papers.«arxiv-2302.06265».navToInertialRot_mulVec_velFromAero`,
  `Papers.«arxiv-2302.06265».navToInertialRot_mulVec_velDot_sub_gravityVec`.
- **Coordinated manoeuvres & Lemma 1**:
  `Papers.«arxiv-2302.06265».IsCoordinatedManoeuvre`,
  `Papers.«arxiv-2302.06265».phiAvNum`, `Papers.«arxiv-2302.06265».phiAvDen`,
  `Papers.«arxiv-2302.06265».phiAv`, `Papers.«arxiv-2302.06265».fTheta`,
  `Papers.«arxiv-2302.06265».NonBallisticCond`,
  `Papers.«arxiv-2302.06265».isCoordinatedManoeuvre_of_eq`,
  `Papers.«arxiv-2302.06265».pitch_yaw_eq_of_isCoordinatedManoeuvre`,
  `Papers.«arxiv-2302.06265».phiAv_eq_roll_of_coordinated`,
  `Papers.«arxiv-2302.06265».lemma_phiAv`,
  `Papers.«arxiv-2302.06265».not_lemma_phiAv_of_zeroSpeed`,
  `Papers.«arxiv-2302.06265».not_lemma_phiAv_of_twoPiRoll`.
- **Flat-coordinated turn decomposition & comparison estimators**:
  `Papers.«arxiv-2302.06265».phiV`, `Papers.«arxiv-2302.06265».phiA`,
  `Papers.«arxiv-2302.06265».phiAv_eq_phiA_add_phiV_of_flat`,
  `Papers.«arxiv-2302.06265».phiA_eq_neg_deltaPhi_of_flat`,
  `Papers.«arxiv-2302.06265».phiEstBonioloZ`, `Papers.«arxiv-2302.06265».phiEstBonioloY`,
  `Papers.«arxiv-2302.06265».phiEstBonioloYZ`,
  `Papers.«arxiv-2302.06265».IsSchlipsingRollEst`, `Papers.«arxiv-2302.06265».phiEstMaceira`,
  `Papers.«arxiv-2302.06265».bankedTurn_witness`.

## Source correspondence

- Section 2 (`\label{eq:v_aero}`, `\label{eq:phi_av}`, `\label{hyp:Non-Ballistic}`, lines
  137–207, 350–360): `velFromAero`, `velDotFromAero`, `phiAv`, `fTheta`, `NonBallisticCond`.
- Section 3.1 (`\label{sec:Coordinated}`, lines 400–468) & Appendix A.2 (`\label{sec:ProofPhiAv}`,
  lines 1273–1295): `IsCoordinatedManoeuvre`, `lemma_phiAv` (`Lemma \ref{lemma:PhiAv}`),
  `not_lemma_phiAv_of_zeroSpeed`, `not_lemma_phiAv_of_twoPiRoll`,
  `phiV` (`\eqref{eq:Phiv}`), `phiA` (`\eqref{eq:TanPhiA}`),
  `phiAv_eq_phiA_add_phiV_of_flat` (`\eqref{eq:CoordinatedTurnC}`),
  `phiA_eq_neg_deltaPhi_of_flat` (`\eqref{eq:Inclinometer}`–`\eqref{eq:CoordinatedTurn}`,
  Figure `CoordinatedTurn`).
- Section 4.4 (`\label{sec:Simulation}`, lines 1064–1089): `phiEstBonioloZ`, `phiEstBonioloY`,
  `phiEstBonioloYZ`, `IsSchlipsingRollEst`, `phiEstMaceira`.

## Formalization Notes

- Section 2 (line 205): the codomain of $f_{\Theta}$ is typeset as $\mathbb{R}^4$ instead of
  $\mathbb{R}^3$, whereas the definition $\mathtt{col}(\phi_{\mathrm{av}}, \gamma, \chi)$ has
  three entries; `fTheta` uses the intended codomain `Fin 3 → ℝ`.
- Section 3.1 Lemma 1 (`\label{lemma:PhiAv}`, lines 409–419): literal Lemma 1 omits strict
  positive speed $\mathtt{v} > 0$ and principal-branch Euler intervals
  $\varphi, \theta, \gamma \in (-\pi/2, \pi/2)$ and $\psi, \chi \in (-\pi, \pi]$; without these
  conditions the inversion fails even under Assumption 2 (`not_lemma_phiAv_of_zeroSpeed` at
  $\mathtt{v} = 0$, $\psi = \pi/2$, and `not_lemma_phiAv_of_twoPiRoll` at $\varphi = 2\pi$).
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix

/-! ### Aerodynamic velocity parameterization -/

/-- Aerodynamic velocity parameterization $h_v(\xi)$ mapping $(\mathtt{v}, \gamma, \chi)$ to
the inertial velocity vector $v \in \mathbb{R}^3$. -/
def velFromAero (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ξ 0 • ![Real.cos (ξ 2) * Real.cos (ξ 1), Real.sin (ξ 2) * Real.cos (ξ 1), -Real.sin (ξ 1)]

theorem velFromAero_def (ξ : Fin 3 → ℝ) : velFromAero ξ =
    ξ 0 • ![Real.cos (ξ 2) * Real.cos (ξ 1), Real.sin (ξ 2) * Real.cos (ξ 1),
      -Real.sin (ξ 1)] := by
  unfold velFromAero; rfl

@[simp]
theorem velFromAero_apply (ξ : Fin 3 → ℝ) (i : Fin 3) : velFromAero ξ i =
    ξ 0 * ![Real.cos (ξ 2) * Real.cos (ξ 1), Real.sin (ξ 2) * Real.cos (ξ 1),
      -Real.sin (ξ 1)] i := by
  unfold velFromAero; rfl

theorem velFromAero_dot_self (ξ : Fin 3 → ℝ) : velFromAero ξ ⬝ᵥ velFromAero ξ = ξ 0 ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three, velFromAero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc ξ 0 * (Real.cos (ξ 2) * Real.cos (ξ 1)) * (ξ 0 * (Real.cos (ξ 2) * Real.cos (ξ 1))) +
        ξ 0 * (Real.sin (ξ 2) * Real.cos (ξ 1)) * (ξ 0 * (Real.sin (ξ 2) * Real.cos (ξ 1))) +
        ξ 0 * -Real.sin (ξ 1) * (ξ 0 * -Real.sin (ξ 1))
      = ξ 0 ^ 2 * ((Real.sin (ξ 2) ^ 2 + Real.cos (ξ 2) ^ 2) * Real.cos (ξ 1) ^ 2 +
          Real.sin (ξ 1) ^ 2) := by ring
    _ = ξ 0 ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, one_mul, add_comm, Real.sin_sq_add_cos_sq, mul_one]

theorem navToInertialRot_mulVec_velFromAero (v γ χ : ℝ) :
    navToInertialRot γ χ *ᵥ velFromAero ![v, γ, χ] = ![v, 0, 0] := by
  ext i
  fin_cases i
  · simp [navToInertialRot_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three,
      rotY_apply, rotZ_apply, velFromAero_apply]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [navToInertialRot_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three,
      rotY_apply, rotZ_apply, velFromAero_apply]; ring
  · simp [navToInertialRot_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three,
      rotY_apply, rotZ_apply, velFromAero_apply]; ring_nf; simp only [Real.cos_sq']; ring

/-- Time derivative $\dot{v} = J_{h_v}(\xi)\dot{\xi}$ of the aerodynamic velocity vector for
extended state $\xi_e = (\mathtt{v}, \gamma, \chi, \dot{\mathtt{v}}, \dot{\gamma}, \dot{\chi})$. -/
def velDotFromAero (ξe : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![ξe 3 * Real.cos (ξe 2) * Real.cos (ξe 1) -
      ξe 0 * ξe 5 * Real.sin (ξe 2) * Real.cos (ξe 1) -
      ξe 0 * ξe 4 * Real.cos (ξe 2) * Real.sin (ξe 1),
    ξe 3 * Real.sin (ξe 2) * Real.cos (ξe 1) +
      ξe 0 * ξe 5 * Real.cos (ξe 2) * Real.cos (ξe 1) -
      ξe 0 * ξe 4 * Real.sin (ξe 2) * Real.sin (ξe 1),
    -(ξe 3 * Real.sin (ξe 1)) - ξe 0 * ξe 4 * Real.cos (ξe 1)]

theorem velDotFromAero_def (ξe : Fin 6 → ℝ) : velDotFromAero ξe =
    ![ξe 3 * Real.cos (ξe 2) * Real.cos (ξe 1) -
        ξe 0 * ξe 5 * Real.sin (ξe 2) * Real.cos (ξe 1) -
        ξe 0 * ξe 4 * Real.cos (ξe 2) * Real.sin (ξe 1),
      ξe 3 * Real.sin (ξe 2) * Real.cos (ξe 1) +
        ξe 0 * ξe 5 * Real.cos (ξe 2) * Real.cos (ξe 1) -
        ξe 0 * ξe 4 * Real.sin (ξe 2) * Real.sin (ξe 1),
      -(ξe 3 * Real.sin (ξe 1)) - ξe 0 * ξe 4 * Real.cos (ξe 1)] := by
  unfold velDotFromAero; rfl

@[simp]
theorem velDotFromAero_apply (ξe : Fin 6 → ℝ) (i : Fin 3) : velDotFromAero ξe i =
    ![ξe 3 * Real.cos (ξe 2) * Real.cos (ξe 1) -
        ξe 0 * ξe 5 * Real.sin (ξe 2) * Real.cos (ξe 1) -
        ξe 0 * ξe 4 * Real.cos (ξe 2) * Real.sin (ξe 1),
      ξe 3 * Real.sin (ξe 2) * Real.cos (ξe 1) +
        ξe 0 * ξe 5 * Real.cos (ξe 2) * Real.cos (ξe 1) -
        ξe 0 * ξe 4 * Real.sin (ξe 2) * Real.sin (ξe 1),
      -(ξe 3 * Real.sin (ξe 1)) - ξe 0 * ξe 4 * Real.cos (ξe 1)] i := by
  unfold velDotFromAero; rfl

theorem hasDerivAt_velFromAero_components {v γ χ : ℝ → ℝ} {v' γ' χ' t : ℝ}
    (hv : HasDerivAt v v' t) (hγ : HasDerivAt γ γ' t) (hχ : HasDerivAt χ χ' t) :
    HasDerivAt (fun s => velFromAero ![v s, γ s, χ s])
      (velDotFromAero ![v t, γ t, χ t, v', γ', χ']) t := by
  rw [hasDerivAt_pi]
  intro i
  have hcγ := hγ.cos
  have hsγ := hγ.sin
  have hcχ := hχ.cos
  have hsχ := hχ.sin
  fin_cases i
  · exact ((hv.mul (hcχ.mul hcγ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [velFromAero_apply])).congr_deriv
      (by simp [velDotFromAero_apply]; ring)
  · exact ((hv.mul (hsχ.mul hcγ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [velFromAero_apply])).congr_deriv
      (by simp [velDotFromAero_apply]; ring)
  · exact ((hv.mul hsγ.neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [velFromAero_apply])).congr_deriv
      (by simp [velDotFromAero_apply]; ring)

/-- `velDotFromAero` is the exact time derivative $\frac{d}{dt} h_v(\xi(t))$ along any
differentiable trajectory $\xi : \mathbb{R} \to \mathbb{R}^3$. -/
theorem hasDerivAt_velFromAero {ξ : ℝ → Fin 3 → ℝ} {ξ' : Fin 3 → ℝ} {t : ℝ}
    (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun s => velFromAero (ξ s))
      (velDotFromAero ![ξ t 0, ξ t 1, ξ t 2, ξ' 0, ξ' 1, ξ' 2]) t := by
  have hpi := hasDerivAt_pi.mp hξ
  have hvec : ∀ s : ℝ, ![ξ s 0, ξ s 1, ξ s 2] = ξ s := fun s => by ext i; fin_cases i <;> rfl
  exact (hasDerivAt_velFromAero_components (hpi 0) (hpi 1) (hpi 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp only [hvec])

theorem navToInertialRot_mulVec_velDotFromAero (v γ χ vDot γDot χDot : ℝ) :
    navToInertialRot γ χ *ᵥ velDotFromAero ![v, γ, χ, vDot, γDot, χDot] =
      ![vDot, v * χDot * Real.cos γ, -(v * γDot)] := by
  ext i
  fin_cases i
  · simp [navToInertialRot_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three,
      rotY_apply, rotZ_apply, velDotFromAero_apply]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [navToInertialRot_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three,
      rotY_apply, rotZ_apply, velDotFromAero_apply]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [navToInertialRot_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three,
      rotY_apply, rotZ_apply, velDotFromAero_apply]; ring_nf; simp only [Real.cos_sq']; ring

/-- Gravity acceleration vector $g = \mathtt{col}(0, 0, -\mathtt{g})$ in the inertial frame. -/
def gravityVec (gMag : ℝ) : Fin 3 → ℝ := ![0, 0, -gMag]

theorem gravityVec_def (gMag : ℝ) : gravityVec gMag = ![0, 0, -gMag] := by
  unfold gravityVec; rfl

@[simp]
theorem gravityVec_apply (gMag : ℝ) (i : Fin 3) : gravityVec gMag i = ![0, 0, -gMag] i := by
  unfold gravityVec; rfl

theorem navToInertialRot_mulVec_gravityVec (γ χ gMag : ℝ) :
    navToInertialRot γ χ *ᵥ gravityVec gMag = ![gMag * Real.sin γ, 0, -(gMag * Real.cos γ)] := by
  ext i
  fin_cases i <;>
    simp [navToInertialRot_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three,
      rotY_apply, rotZ_apply, gravityVec_apply] <;> ring

theorem navToInertialRot_mulVec_velDot_sub_gravityVec (v γ χ vDot γDot χDot gMag : ℝ) :
    navToInertialRot γ χ *ᵥ
        (velDotFromAero ![v, γ, χ, vDot, γDot, χDot] - gravityVec gMag) =
      ![vDot - gMag * Real.sin γ, v * χDot * Real.cos γ, gMag * Real.cos γ - v * γDot] := by
  rw [Matrix.mulVec_sub, navToInertialRot_mulVec_velDotFromAero, navToInertialRot_mulVec_gravityVec]
  ext i; fin_cases i <;> simp; ring

/-! ### Coordinated manoeuvres and Lemma 1 -/

/-- Coordinated manoeuvre condition $v^B = T(\Theta) v = \mathtt{col}(\mathtt{v}, 0, 0)$. -/
def IsCoordinatedManoeuvre (Θ v : Fin 3 → ℝ) (vMag : ℝ) : Prop :=
  eulerToRotMat Θ *ᵥ v = ![vMag, 0, 0]

theorem isCoordinatedManoeuvre_iff (Θ v : Fin 3 → ℝ) (vMag : ℝ) :
    IsCoordinatedManoeuvre Θ v vMag ↔ eulerToRotMat Θ *ᵥ v = ![vMag, 0, 0] := by
  unfold IsCoordinatedManoeuvre; exact Iff.rfl

/-- Any Euler attitude $\Theta = (\varphi, \gamma, \chi)$ matching the aerodynamic grade and
course angles satisfies the coordinated manoeuvre condition for
$v = h_v(\mathtt{v}, \gamma, \chi)$. -/
theorem isCoordinatedManoeuvre_of_eq (φ γ χ vMag : ℝ) :
    IsCoordinatedManoeuvre ![φ, γ, χ] (velFromAero ![vMag, γ, χ]) vMag := by
  rw [isCoordinatedManoeuvre_iff, eulerToRotMat_eq_rotX_mul_navToInertialRot,
    ← Matrix.mulVec_mulVec, navToInertialRot_mulVec_velFromAero, rotX_mulVec]
  ext i; fin_cases i <;> simp

/-- Uniqueness of pitch and yaw in a coordinated manoeuvre: for $\mathtt{v} > 0$,
$\theta, \gamma \in (-\pi/2, \pi/2)$, and $\psi, \chi \in (-\pi, \pi]$,
$T(\varphi, \theta, \psi) h_v(\mathtt{v}, \gamma, \chi) = (\mathtt{v}, 0, 0)$ implies
$\theta = \gamma$ and $\psi = \chi$. -/
theorem pitch_yaw_eq_of_isCoordinatedManoeuvre {φ θ ψ v γ χ : ℝ} (hv : 0 < v)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hψ : ψ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hχ : χ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hCoord : IsCoordinatedManoeuvre ![φ, θ, ψ] (velFromAero ![v, γ, χ]) v) :
    θ = γ ∧ ψ = χ := by
  have h0 : (eulerToRotMat ![φ, θ, ψ] *ᵥ velFromAero ![v, γ, χ]) 0 = v := by
    rw [isCoordinatedManoeuvre_iff] at hCoord; simpa using congrArg (fun u => u 0) hCoord
  have hrow0 : v * (Real.cos θ * Real.cos γ * Real.cos (ψ - χ) + Real.sin θ * Real.sin γ) =
      v := by
    trans (eulerToRotMat ![φ, θ, ψ] *ᵥ velFromAero ![v, γ, χ]) 0
    · rw [Real.cos_sub]
      simp [eulerToRotMat_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three,
        rotX_apply, rotY_apply, rotZ_apply, velFromAero_apply]; ring
    · exact h0
  have htrig : Real.cos θ * Real.cos γ * Real.cos (ψ - χ) + Real.sin θ * Real.sin γ = 1 :=
    mul_left_cancel₀ hv.ne' (by simpa using hrow0)
  have hcosθ := Real.cos_pos_of_mem_Ioo hθ
  have hcosγ := Real.cos_pos_of_mem_Ioo hγ
  have hcos_θγ_ge : 1 ≤ Real.cos (θ - γ) := by
    rw [Real.cos_sub]; nlinarith [mul_pos hcosθ hcosγ, Real.cos_le_one (ψ - χ)]
  have hθγ : θ = γ := sub_eq_zero.mp <| (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hθ.1, hγ.2, Real.pi_pos]) (by linarith [hθ.2, hγ.1, Real.pi_pos])).mp
    (le_antisymm (Real.cos_le_one _) hcos_θγ_ge)
  subst hθγ
  have hcos_ψχ : Real.cos (ψ - χ) = 1 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_pos_of_pos hcosθ]
  have hψχ : ψ = χ := sub_eq_zero.mp <| (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hψ.1, hχ.2]) (by linarith [hψ.2, hχ.1])).mp hcos_ψχ
  exact ⟨rfl, hψχ⟩

/-- Numerator of the roll angle tangent formula $\phi_{\mathrm{av}}(a, \xi_e, \mathtt{g})$. -/
def phiAvNum (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) : ℝ :=
  (gMag * Real.cos (ξe 1) - ξe 0 * ξe 4) * a 1 - ξe 0 * ξe 5 * a 2 * Real.cos (ξe 1)

theorem phiAvNum_def (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) : phiAvNum a ξe gMag =
    (gMag * Real.cos (ξe 1) - ξe 0 * ξe 4) * a 1 - ξe 0 * ξe 5 * a 2 * Real.cos (ξe 1) := by
  unfold phiAvNum; rfl

/-- Denominator of the roll angle tangent formula $\phi_{\mathrm{av}}(a, \xi_e, \mathtt{g})$. -/
def phiAvDen (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) : ℝ :=
  (gMag * Real.cos (ξe 1) - ξe 0 * ξe 4) * a 2 + ξe 0 * ξe 5 * a 1 * Real.cos (ξe 1)

theorem phiAvDen_def (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) : phiAvDen a ξe gMag =
    (gMag * Real.cos (ξe 1) - ξe 0 * ξe 4) * a 2 + ξe 0 * ξe 5 * a 1 * Real.cos (ξe 1) := by
  unfold phiAvDen; rfl

/-- Algebraic roll angle estimator $\phi_{\mathrm{av}}(a, \xi_e, \mathtt{g})$ under the
coordinated manoeuvre assumption. -/
def phiAv (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) : ℝ :=
  Real.arctan (phiAvNum a ξe gMag / phiAvDen a ξe gMag)

theorem phiAv_def (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) :
    phiAv a ξe gMag = Real.arctan (phiAvNum a ξe gMag / phiAvDen a ξe gMag) := by
  unfold phiAv; rfl

/-- Estimated Euler angle vector $f_\Theta(a, \xi_e, \mathtt{g}) = (\phi_{\mathrm{av}}(a, \xi_e,
\mathtt{g}), \gamma, \chi)$. -/
def fTheta (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) : Fin 3 → ℝ :=
  ![phiAv a ξe gMag, ξe 1, ξe 2]

theorem fTheta_def (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) :
    fTheta a ξe gMag = ![phiAv a ξe gMag, ξe 1, ξe 2] := by
  unfold fTheta; rfl

/-- Non-ballistic manoeuvre condition ensuring the denominator of $\phi_{\mathrm{av}}$ stays
bounded below by $\underline{a}$. -/
def NonBallisticCond (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag aMin : ℝ) : Prop :=
  aMin < phiAvDen a ξe gMag

theorem nonBallisticCond_iff (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag aMin : ℝ) :
    NonBallisticCond a ξe gMag aMin ↔ aMin < phiAvDen a ξe gMag := by
  unfold NonBallisticCond; exact Iff.rfl

theorem phiAvNum_of_coordinated (φ v γ χ vDot γDot χDot gMag : ℝ) :
    let ξe : Fin 6 → ℝ := ![v, γ, χ, vDot, γDot, χDot]
    let a : Fin 3 → ℝ := eulerToRotMat ![φ, γ, χ] *ᵥ (velDotFromAero ξe - gravityVec gMag)
    phiAvNum a ξe gMag =
      ((v * χDot * Real.cos γ) ^ 2 + (gMag * Real.cos γ - v * γDot) ^ 2) * Real.sin φ := by
  intro ξe a
  have ha : a = rotX φ *ᵥ
      ![vDot - gMag * Real.sin γ, v * χDot * Real.cos γ, gMag * Real.cos γ - v * γDot] := by
    dsimp [a]
    rw [eulerToRotMat_eq_rotX_mul_navToInertialRot, ← Matrix.mulVec_mulVec,
      navToInertialRot_mulVec_velDot_sub_gravityVec]
  rw [ha, rotX_mulVec]
  simp only [phiAvNum_def, ξe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem phiAvDen_of_coordinated (φ v γ χ vDot γDot χDot gMag : ℝ) :
    let ξe : Fin 6 → ℝ := ![v, γ, χ, vDot, γDot, χDot]
    let a : Fin 3 → ℝ := eulerToRotMat ![φ, γ, χ] *ᵥ (velDotFromAero ξe - gravityVec gMag)
    phiAvDen a ξe gMag =
      ((v * χDot * Real.cos γ) ^ 2 + (gMag * Real.cos γ - v * γDot) ^ 2) * Real.cos φ := by
  intro ξe a
  have ha : a = rotX φ *ᵥ
      ![vDot - gMag * Real.sin γ, v * χDot * Real.cos γ, gMag * Real.cos γ - v * γDot] := by
    dsimp [a]
    rw [eulerToRotMat_eq_rotX_mul_navToInertialRot, ← Matrix.mulVec_mulVec,
      navToInertialRot_mulVec_velDot_sub_gravityVec]
  rw [ha, rotX_mulVec]
  simp only [phiAvDen_def, ξe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Roll angle recovery during coordinated manoeuvres: if
$a = T(\varphi, \gamma, \chi)(\dot{v} - g)$ satisfies the non-ballistic condition and
$\varphi \in (-\pi/2, \pi/2)$, then $\phi_{\mathrm{av}}(a, \xi_e, \mathtt{g}) = \varphi$. -/
theorem phiAv_eq_roll_of_coordinated {φ v γ χ vDot γDot χDot gMag : ℝ} {a : Fin 3 → ℝ}
    (ha : a = eulerToRotMat ![φ, γ, χ] *ᵥ
      (velDotFromAero ![v, γ, χ, vDot, γDot, χDot] - gravityVec gMag))
    (hden : 0 < phiAvDen a ![v, γ, χ, vDot, γDot, χDot] gMag)
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    phiAv a ![v, γ, χ, vDot, γDot, χDot] gMag = φ := by
  subst ha
  rw [phiAv_def, phiAvNum_of_coordinated, phiAvDen_of_coordinated]
  have hden' : 0 < ((v * χDot * Real.cos γ) ^ 2 + (gMag * Real.cos γ - v * γDot) ^ 2) *
      Real.cos φ := by simpa [phiAvDen_of_coordinated] using hden
  have hnorm_ne : (v * χDot * Real.cos γ) ^ 2 + (gMag * Real.cos γ - v * γDot) ^ 2 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hden'; exact lt_irrefl 0 hden'
  rw [mul_div_mul_left _ _ hnorm_ne, ← Real.tan_eq_sin_div_cos, Real.arctan_tan hφ.1 hφ.2]

theorem fTheta_eq_of_coordinated {φ v γ χ vDot γDot χDot gMag : ℝ} {a : Fin 3 → ℝ}
    (ha : a = eulerToRotMat ![φ, γ, χ] *ᵥ
      (velDotFromAero ![v, γ, χ, vDot, γDot, χDot] - gravityVec gMag))
    (hden : 0 < phiAvDen a ![v, γ, χ, vDot, γDot, χDot] gMag)
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    fTheta a ![v, γ, χ, vDot, γDot, χDot] gMag = ![φ, γ, χ] := by
  rw [fTheta_def, phiAv_eq_roll_of_coordinated ha hden hφ]; ext i; fin_cases i <;> rfl

/-- Full algebraic inversion on principal Euler angle branches: during any coordinated manoeuvre
verifying the non-ballistic condition with $\mathtt{v} > 0$,
$\varphi, \theta, \gamma \in (-\pi/2, \pi/2)$, and $\psi, \chi \in (-\pi, \pi]$, the map
$f_{\Theta}(a, \xi_e, \mathtt{g})$ recovers $\Theta = (\varphi, \theta, \psi)$ exactly. -/
theorem lemma_phiAv {Θ : Fin 3 → ℝ} {ξe : Fin 6 → ℝ} {a : Fin 3 → ℝ} {gMag aMin : ℝ}
    (hv : 0 < ξe 0)
    (hφ : Θ 0 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ : Θ 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hγ : ξe 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hψ : Θ 2 ∈ Set.Ioc (-Real.pi) Real.pi)
    (hχ : ξe 2 ∈ Set.Ioc (-Real.pi) Real.pi)
    (hCoord : IsCoordinatedManoeuvre Θ (velFromAero ![ξe 0, ξe 1, ξe 2]) (ξe 0))
    (ha : a = eulerToRotMat Θ *ᵥ (velDotFromAero ξe - gravityVec gMag))
    (haMin : 0 ≤ aMin)
    (hNB : NonBallisticCond a ξe gMag aMin) :
    Θ = fTheta a ξe gMag := by
  have hΘ_eq : Θ = ![Θ 0, Θ 1, Θ 2] := by ext i; fin_cases i <;> rfl
  have hξe_eq : ξe = ![ξe 0, ξe 1, ξe 2, ξe 3, ξe 4, ξe 5] := by ext i; fin_cases i <;> rfl
  rw [hΘ_eq] at hCoord ha
  obtain ⟨hθγ, hψχ⟩ := pitch_yaw_eq_of_isCoordinatedManoeuvre hv hθ hγ hψ hχ hCoord
  have ha' : a = eulerToRotMat ![Θ 0, ξe 1, ξe 2] *ᵥ
      (velDotFromAero ![ξe 0, ξe 1, ξe 2, ξe 3, ξe 4, ξe 5] - gravityVec gMag) := by
    rw [hθγ, hψχ] at ha
    rw [← hξe_eq]
    exact ha
  have hden : 0 < phiAvDen a ![ξe 0, ξe 1, ξe 2, ξe 3, ξe 4, ξe 5] gMag := by
    rw [← hξe_eq]; exact haMin.trans_lt ((nonBallisticCond_iff a ξe gMag aMin).mp hNB)
  have hf := fTheta_eq_of_coordinated ha' hden hφ
  rw [← hξe_eq] at hf
  rw [hΘ_eq, hθγ, hψχ, hf]

/-- Counterexample showing literal Lemma 1 fails without strict positive speed $\mathtt{v} > 0$:
at $\mathtt{v} = 0$, $\Theta = [0, 0, \pi/2]$ still satisfies `IsCoordinatedManoeuvre` and
`NonBallisticCond`, yet $f_\Theta(a, \xi_e, 1) = [0, 0, 0] \ne \Theta$. -/
theorem not_lemma_phiAv_of_zeroSpeed :
    let Θ : Fin 3 → ℝ := ![0, 0, Real.pi / 2]
    let ξe : Fin 6 → ℝ := 0
    let a : Fin 3 → ℝ := eulerToRotMat Θ *ᵥ (velDotFromAero ξe - gravityVec 1)
    IsCoordinatedManoeuvre Θ (velFromAero ![ξe 0, ξe 1, ξe 2]) (ξe 0) ∧
      NonBallisticCond a ξe 1 (1 / 2) ∧ Θ ≠ fTheta a ξe 1 := by
  intro Θ ξe a
  have hCoord : IsCoordinatedManoeuvre Θ (velFromAero ![ξe 0, ξe 1, ξe 2]) (ξe 0) := by
    rw [isCoordinatedManoeuvre_iff]
    have hv0 : velFromAero ![ξe 0, ξe 1, ξe 2] = 0 := by
      ext i; simp [ξe, velFromAero_apply]
    rw [hv0, Matrix.mulVec_zero]
    ext i; fin_cases i <;> simp [ξe]
  have hNB : NonBallisticCond a ξe 1 (1 / 2) := by
    rw [nonBallisticCond_iff]
    have ha_val : a = ![0, 0, 1] := by
      have hvdot0 : velDotFromAero ξe = 0 := by
        ext i; fin_cases i <;> simp [ξe, velDotFromAero_apply]
      ext i
      fin_cases i <;>
        simp [a, hvdot0, eulerToRotMat_def, Θ, Matrix.mulVec, Matrix.mul_apply, dotProduct,
          Fin.sum_univ_three, rotX_apply, rotY_apply, rotZ_apply, gravityVec_apply]
    rw [ha_val, phiAvDen_def]
    simp [ξe, Real.cos_zero]
    norm_num
  have hne : Θ ≠ fTheta a ξe 1 := fun h => by
    have h2 := congrFun h 2
    simp [Θ, fTheta_def, ξe] at h2
  exact ⟨hCoord, hNB, hne⟩

/-- Counterexample showing literal Lemma 1 fails without principal-branch Euler intervals: at
$\mathtt{v} = 1 > 0$ and $\Theta = [2\pi, 0, 0]$, both `IsCoordinatedManoeuvre` and
`NonBallisticCond` hold, yet $f_\Theta(a, \xi_e, 1) = [0, 0, 0] \ne \Theta$. -/
theorem not_lemma_phiAv_of_twoPiRoll :
    let Θ : Fin 3 → ℝ := ![2 * Real.pi, 0, 0]
    let ξe : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    let a : Fin 3 → ℝ := eulerToRotMat Θ *ᵥ (velDotFromAero ξe - gravityVec 1)
    IsCoordinatedManoeuvre Θ (velFromAero ![ξe 0, ξe 1, ξe 2]) (ξe 0) ∧
      NonBallisticCond a ξe 1 (1 / 2) ∧ Θ ≠ fTheta a ξe 1 := by
  intro Θ ξe a
  have hCoord : IsCoordinatedManoeuvre Θ (velFromAero ![ξe 0, ξe 1, ξe 2]) (ξe 0) := by
    rw [isCoordinatedManoeuvre_iff]
    have hrot : eulerToRotMat Θ = eulerToRotMat ![0, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Θ, eulerToRotMat_def, Matrix.mul_apply, Fin.sum_univ_three, rotX_apply, rotY_apply,
          rotZ_apply, Real.sin_two_pi, Real.cos_two_pi]
    rw [hrot, ← isCoordinatedManoeuvre_iff]
    simpa [ξe] using (isCoordinatedManoeuvre_of_eq 0 0 0 1)
  have hNB : NonBallisticCond a ξe 1 (1 / 2) := by
    rw [nonBallisticCond_iff]
    have hden : phiAvDen a ξe 1 =
        ((1 * 0 * Real.cos 0) ^ 2 + (1 * Real.cos 0 - 1 * 0) ^ 2) *
          Real.cos (2 * Real.pi) := by
      simpa [a, Θ, ξe] using phiAvDen_of_coordinated (2 * Real.pi) 1 0 0 0 0 0 1
    rw [hden, Real.cos_zero, Real.cos_two_pi]
    norm_num
  have hne : Θ ≠ fTheta a ξe 1 := fun h => by
    have h0 := congrFun h 0
    have hphi : phiAv a ξe 1 = 0 := by
      have hnum : phiAvNum a ξe 1 = 0 := by
        simpa [a, Θ, ξe, Real.sin_two_pi] using
          phiAvNum_of_coordinated (2 * Real.pi) 1 0 0 0 0 0 1
      rw [phiAv_def, hnum, zero_div, Real.arctan_zero]
    simp [Θ, fTheta_def, hphi] at h0
  exact ⟨hCoord, hNB, hne⟩

/-! ### Flat-coordinated turn decomposition and comparison estimators -/

/-- Idealized flat-turn equilibrium lean angle $\phi_v(\xi_e, \mathtt{g}) =
-\tan^{-1}(\mathtt{v}\dot{\chi} / \mathtt{g})$. -/
def phiV (ξe : Fin 6 → ℝ) (gMag : ℝ) : ℝ := -Real.arctan (ξe 0 * ξe 5 / gMag)

theorem phiV_def (ξe : Fin 6 → ℝ) (gMag : ℝ) :
    phiV ξe gMag = -Real.arctan (ξe 0 * ξe 5 / gMag) := by
  unfold phiV; rfl

/-- Inclinometer-style body-acceleration roll angle $\phi_a(a) = \tan^{-1}(a_y / a_z)$. -/
def phiA (a : Fin 3 → ℝ) : ℝ := Real.arctan (a 1 / a 2)

theorem phiA_def (a : Fin 3 → ℝ) : phiA a = Real.arctan (a 1 / a 2) := by
  unfold phiA; rfl

/-- Flat-coordinated turn decomposition ($\gamma = 0$, $\dot{\gamma} = 0$): whenever the
non-ballistic condition holds, $a_z \neq 0$, $\mathtt{g} > 0$, and
$\phi_a(a) + \phi_v(\xi_e, \mathtt{g}) \in (-\pi/2, \pi/2)$, we have
$\phi_{\mathrm{av}}(a, \xi_e, \mathtt{g}) = \phi_a(a) + \phi_v(\xi_e, \mathtt{g})$. -/
theorem phiAv_eq_phiA_add_phiV_of_flat {a : Fin 3 → ℝ} {ξe : Fin 6 → ℝ} {gMag : ℝ}
    (hγ : ξe 1 = 0) (hγDot : ξe 4 = 0) (hg : 0 < gMag) (ha2 : a 2 ≠ 0)
    (hden : 0 < phiAvDen a ξe gMag)
    (hsum : phiA a + phiV ξe gMag ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    phiAv a ξe gMag = phiA a + phiV ξe gMag := by
  have hcosA : 0 < Real.cos (phiA a) := Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo _)
  have hcosV : 0 < Real.cos (phiV ξe gMag) := by
    rw [phiV_def, Real.cos_neg]; exact Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo _)
  have hne_cos : ∀ x : ℝ, 0 < Real.cos x → ∀ k : ℤ, x ≠ (2 * k + 1) * Real.pi / 2 := by
    intro x hx k hk
    have : Real.cos x = 0 := Real.cos_eq_zero_iff.mpr ⟨k, hk⟩
    linarith
  have htanA : Real.tan (phiA a) = a 1 / a 2 := Real.tan_arctan _
  have htanV : Real.tan (phiV ξe gMag) = -(ξe 0 * ξe 5 / gMag) := by
    rw [phiV_def, Real.tan_neg, Real.tan_arctan]
  have htanSum := Real.tan_add' ⟨hne_cos _ hcosA, hne_cos _ hcosV⟩
  have hden_flat : phiAvDen a ξe gMag = gMag * a 2 + ξe 0 * ξe 5 * a 1 := by
    simp [phiAvDen_def, hγ, hγDot]
  have hnum_flat : phiAvNum a ξe gMag = gMag * a 1 - ξe 0 * ξe 5 * a 2 := by
    simp [phiAvNum_def, hγ, hγDot]
  have hden_ne : gMag * a 2 + ξe 0 * ξe 5 * a 1 ≠ 0 := by linarith [hden, hden_flat]
  have hprod_ne : 1 - (a 1 / a 2) * -(ξe 0 * ξe 5 / gMag) ≠ 0 := by
    intro h0
    apply hden_ne
    field_simp [hg.ne', ha2] at h0
    linarith
  have hquot : phiAvNum a ξe gMag / phiAvDen a ξe gMag = Real.tan (phiA a + phiV ξe gMag) := by
    rw [htanSum, htanA, htanV, hnum_flat, hden_flat]
    field_simp [hg.ne', ha2, hden_ne, hprod_ne]; ring
  rw [phiAv_def, hquot, Real.arctan_tan hsum.1 hsum.2]

/-- Flat-coordinated turn inclination identity
(`\eqref{eq:Inclinometer}`–`\eqref{eq:CoordinatedTurn}`, Figure `CoordinatedTurn`): during a
flat-coordinated turn ($\gamma = 0$, $\dot{\gamma} = 0$, $a = R_1(\varphi) R_3(\chi)(\dot{v} - g)$)
with $\varphi = \phi_v - \Delta\phi$ and $-\Delta\phi \in (-\pi/2, \pi/2)$, the body vertical
acceleration satisfies $a_z > 0$ and the inclinometer angle satisfies $\phi_a(a) = -\Delta\phi$. -/
theorem phiA_eq_neg_deltaPhi_of_flat {V χ vDot χDot gMag φ Δφ : ℝ}
    (hg : 0 < gMag)
    (hΔφ : -Δφ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hφ : φ = phiV ![V, 0, χ, vDot, 0, χDot] gMag - Δφ) :
    let ξe : Fin 6 → ℝ := ![V, 0, χ, vDot, 0, χDot]
    let a : Fin 3 → ℝ := rotX φ *ᵥ (rotZ χ *ᵥ (velDotFromAero ξe - gravityVec gMag))
    0 < a 2 ∧ phiA a = -Δφ := by
  intro ξe a
  set φv : ℝ := phiV ξe gMag
  have hrotY0 : rotY 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotY_apply]
  have hnav : rotZ χ *ᵥ (velDotFromAero ξe - gravityVec gMag) = ![vDot, V * χDot, gMag] := by
    have hrot : rotZ χ = navToInertialRot 0 χ := by
      rw [navToInertialRot_def, hrotY0, Matrix.one_mul]
    rw [hrot]
    simpa [ξe] using navToInertialRot_mulVec_velDot_sub_gravityVec V 0 χ vDot 0 χDot gMag
  have ha_eq : a =
      ![vDot, Real.cos φ * (V * χDot) + Real.sin φ * gMag,
        -Real.sin φ * (V * χDot) + Real.cos φ * gMag] := by
    dsimp [a]; rw [hnav, rotX_mulVec]; rfl
  have hcos_φv_pos : 0 < Real.cos φv := by
    dsimp [φv]; rw [phiV_def, Real.cos_neg]; exact Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo _)
  have htan_φv : Real.sin φv / Real.cos φv = -(V * χDot / gMag) := by
    rw [← Real.tan_eq_sin_div_cos]
    dsimp [φv, ξe]
    rw [phiV_def, Real.tan_neg, Real.tan_arctan]
    rfl
  have hrel : V * χDot * Real.cos φv = -(gMag * Real.sin φv) := by
    field_simp [hg.ne', hcos_φv_pos.ne'] at htan_φv
    linarith
  have ha1 : Real.cos φv * a 1 = gMag * Real.sin (-Δφ) := by
    have ha1_val : a 1 = Real.cos φ * (V * χDot) + Real.sin φ * gMag := by
      rw [ha_eq]; rfl
    have hdiff : φ - φv = -Δφ := by dsimp [φv, ξe] at hφ ⊢; linarith
    rw [ha1_val, ← hdiff, Real.sin_sub]
    calc Real.cos φv * (Real.cos φ * (V * χDot) + Real.sin φ * gMag)
        = Real.cos φ * (V * χDot * Real.cos φv) + gMag * (Real.sin φ * Real.cos φv) := by ring
      _ = Real.cos φ * (-(gMag * Real.sin φv)) + gMag * (Real.sin φ * Real.cos φv) := by rw [hrel]
      _ = gMag * (Real.sin φ * Real.cos φv - Real.cos φ * Real.sin φv) := by ring
  have ha2 : Real.cos φv * a 2 = gMag * Real.cos (-Δφ) := by
    have ha2_val : a 2 = -Real.sin φ * (V * χDot) + Real.cos φ * gMag := by
      rw [ha_eq]; rfl
    have hdiff : φ - φv = -Δφ := by dsimp [φv, ξe] at hφ ⊢; linarith
    rw [ha2_val, ← hdiff, Real.cos_sub]
    calc Real.cos φv * (-Real.sin φ * (V * χDot) + Real.cos φ * gMag)
        = -(Real.sin φ * (V * χDot * Real.cos φv)) + gMag * (Real.cos φ * Real.cos φv) := by ring
      _ = -(Real.sin φ * (-(gMag * Real.sin φv))) +
          gMag * (Real.cos φ * Real.cos φv) := by rw [hrel]
      _ = gMag * (Real.cos φ * Real.cos φv + Real.sin φ * Real.sin φv) := by ring
  have hcosΔ_pos : 0 < Real.cos (-Δφ) := Real.cos_pos_of_mem_Ioo hΔφ
  have ha2_pos : 0 < a 2 := pos_of_mul_pos_right (ha2 ▸ mul_pos hg hcosΔ_pos) hcos_φv_pos.le
  refine ⟨ha2_pos, ?_⟩
  have hquot : a 1 / a 2 = Real.tan (-Δφ) := by
    rw [Real.tan_eq_sin_div_cos]
    have hmul : a 1 / a 2 = (Real.cos φv * a 1) / (Real.cos φv * a 2) := by
      field_simp [hcos_φv_pos.ne', ha2_pos.ne']
    rw [hmul, ha1, ha2]
    field_simp [hg.ne', hcosΔ_pos.ne']
  rw [phiA_def, hquot, Real.arctan_tan hΔφ.1 hΔφ.2]

private def realSign (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0

/-- Flat-turn comparison roll estimator $\phi_1$ using longitudinal speed $v_x^B$ and yaw rate
$y_{2z}$. -/
def phiEstBonioloZ (vxB y2z gMag : ℝ) : ℝ := -Real.arctan (vxB * y2z / gMag)

theorem phiEstBonioloZ_def (vxB y2z gMag : ℝ) :
    phiEstBonioloZ vxB y2z gMag = -Real.arctan (vxB * y2z / gMag) := by
  unfold phiEstBonioloZ; rfl

/-- Flat-turn comparison roll estimator $\phi_2$ using longitudinal speed $v_x^B$ and pitch/yaw
rates $(y_{2y}, y_{2z})$. -/
def phiEstBonioloY (vxB y2y y2z gMag : ℝ) : ℝ :=
  let bigPhi := vxB * |y2y| / (2 * gMag);
  -(realSign y2z) * Real.arccos (Real.sqrt (1 + bigPhi ^ 2) - bigPhi)

theorem phiEstBonioloY_def (vxB y2y y2z gMag : ℝ) :
    phiEstBonioloY vxB y2y y2z gMag =
      -(if y2z < 0 then -1 else if 0 < y2z then 1 else 0) *
        Real.arccos (Real.sqrt (1 + (vxB * |y2y| / (2 * gMag)) ^ 2) -
          vxB * |y2y| / (2 * gMag)) := by
  unfold phiEstBonioloY realSign; rfl

/-- Flat-turn comparison roll estimator $\phi_3$ combining $y_{2y}$ and $y_{2z}$. -/
def phiEstBonioloYZ (vxB y2y y2z gMag : ℝ) : ℝ :=
  -Real.arctan ((vxB / gMag) * realSign y2z * Real.sqrt (y2y ^ 2 + y2z ^ 2))

theorem phiEstBonioloYZ_def (vxB y2y y2z gMag : ℝ) :
    phiEstBonioloYZ vxB y2y y2z gMag =
      -Real.arctan ((vxB / gMag) * (if y2z < 0 then -1 else if 0 < y2z then 1 else 0) *
        Real.sqrt (y2y ^ 2 + y2z ^ 2)) := by
  unfold phiEstBonioloYZ realSign; rfl

/-- Implicit trigonometric condition defining the heuristic comparison roll angle $\phi_4$. -/
def IsSchlipsingRollEst (vxB y2z gMag φ4 : ℝ) : Prop :=
  Real.tan ((9 / 10 : ℝ) * φ4) * Real.cos φ4 = -(vxB * y2z / gMag)

theorem isSchlipsingRollEst_iff (vxB y2z gMag φ4 : ℝ) :
    IsSchlipsingRollEst vxB y2z gMag φ4 ↔
      Real.tan ((9 / 10 : ℝ) * φ4) * Real.cos φ4 = -(vxB * y2z / gMag) := by
  unfold IsSchlipsingRollEst; exact Iff.rfl

/-- Heuristic weighted-mixture comparison roll estimator $\phi_5$. -/
def phiEstMaceira (vxB y2y y2z gMag : ℝ) : ℝ :=
  let φ1 := phiEstBonioloZ vxB y2z gMag;
  let w := Real.exp (-25 * φ1 ^ 2);
  w * φ1 - (1 - w) * realSign y2z * Real.arcsin (y2y / Real.sqrt (y2y ^ 2 + y2z ^ 2))

theorem phiEstMaceira_def (vxB y2y y2z gMag : ℝ) :
    phiEstMaceira vxB y2y y2z gMag =
      let φ1 := phiEstBonioloZ vxB y2z gMag;
      let w := Real.exp (-25 * φ1 ^ 2);
      w * φ1 - (1 - w) * (if y2z < 0 then -1 else if 0 < y2z then 1 else 0) *
        Real.arcsin (y2y / Real.sqrt (y2y ^ 2 + y2z ^ 2)) := by
  unfold phiEstMaceira realSign; rfl

/-! ### Concrete non-degenerate intended-domain witness -/

/-- Concrete steady banked-turn witness ($\varphi = \pi/6$, $\gamma = \chi = 0$,
$\mathtt{v} = 30$, $\dot{\chi} = 1/5$, $\mathtt{g} = 9.81$) jointly satisfying coordinated
manoeuvre, the non-ballistic condition (`aMin = 1`), the pitch bound $|\theta| < \pi/2$, exact
roll recovery via $\phi_{\mathrm{av}}$, and exact roll extraction from $\bar{h}(\Theta)$. -/
theorem bankedTurn_witness :
    let Θ : Fin 3 → ℝ := ![Real.pi / 6, 0, 0]
    let ξ : Fin 3 → ℝ := ![30, 0, 0]
    let ξe : Fin 6 → ℝ := ![30, 0, 0, 0, 0, 1 / 5]
    let gMag : ℝ := 981 / 100
    let a : Fin 3 → ℝ := eulerToRotMat Θ *ᵥ (velDotFromAero ξe - gravityVec gMag)
    IsCoordinatedManoeuvre Θ (velFromAero ξ) 30 ∧
      NonBallisticCond a ξe gMag 1 ∧
      |Θ 1| < Real.pi / 2 ∧
      phiAv a ξe gMag = Real.pi / 6 ∧
      quatRollExtract (eulerToQuat Θ) = Real.pi / 6 := by
  intro Θ ξ ξe gMag a
  have hCoord := isCoordinatedManoeuvre_of_eq (Real.pi / 6) 0 0 30
  have hden_eq : phiAvDen a ξe gMag =
      ((30 * (1 / 5) * Real.cos 0) ^ 2 + (981 / 100 * Real.cos 0 - 30 * 0) ^ 2) *
        Real.cos (Real.pi / 6) := by
    simpa [a, Θ, ξe, gMag] using
      phiAvDen_of_coordinated (Real.pi / 6) 30 0 0 0 0 (1 / 5) (981 / 100)
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hNB : NonBallisticCond a ξe gMag 1 := by
    rw [nonBallisticCond_iff, hden_eq, Real.cos_zero, Real.cos_pi_div_six]; nlinarith
  have hden_pos : 0 < phiAvDen a ξe gMag := lt_trans zero_lt_one hNB
  have hφ_Ioo : Real.pi / 6 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hφ_Ioc : Real.pi / 6 ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨hCoord, hNB, by simpa [Θ] using Real.pi_div_two_pos,
    phiAv_eq_roll_of_coordinated rfl hden_pos hφ_Ioo,
    quatRollExtract_eulerToQuat hφ_Ioc (by simpa [Θ] using Real.pi_div_two_pos)⟩

end

end Papers.arxiv_2302_06265

end
