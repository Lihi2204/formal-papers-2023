module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Yevgeniia Yevgenieva,
   Alexander Zuyev, "Partial Stabilization of an Orbiting Satellite Model with a Flexible
   Attachment", arXiv:2311.09691, https://arxiv.org/abs/2311.09691v1, DOI:
   https://doi.org/10.1007/s10958-025-07875-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Physical and Control Parameters of the Orbiting Flexible Satellite Model

Shared parameter structures, diagonal inertia-tensor action, positivity predicates, and concrete
triaxial parameter witnesses for the hybrid rigid-carrier and Euler--Bernoulli cantilever-boom
satellite model.

## Main declarations

* `Papers.arxiv_2311_09691.SatelliteParams`: physical parameters of the rigid carrier body and
  attached Euler--Bernoulli cantilever boom (`ρ`, `A`, `youngModulus`, `areaInertia`, `ℓ`, `ℓ₀`,
  `I₁`, `I₂`, `I₃`, `ω₀`, `κ`), with linear mass density `ρA`, flexural rigidity `EI`, and diagonal
  inertia operator `inertiaVec`.
* `Papers.arxiv_2311_09691.SatelliteParams.IsPhysical`: strict positivity of the mass, stiffness,
  length, principal moments of inertia, and attitude inner-product weight (`ω₀` and `ℓ₀` remain
  arbitrary real numbers).
* `Papers.arxiv_2311_09691.FeedbackGains`, `Papers.arxiv_2311_09691.FeedbackGains.IsPositive`:
  constant feedback gain parameters `(ν₁, ν₂, ν₃)` and their positivity predicate.
* `Papers.arxiv_2311_09691.sampleSatelliteParams`,
  `Papers.arxiv_2311_09691.sampleFeedbackGains`: concrete non-degenerate, triaxial physical and
  control parameter witnesses.

## Source correspondence

* `satellite.tex` (`arXiv:2311.09691v1`):
  * Section `\ref{sec_model}` (, beam parameters $\rho, A, E, I, \ell, \ell_0$,
    orbital rate $\omega_0$, principal moments $I_1, I_2, I_3$):
    `Papers.arxiv_2311_09691.SatelliteParams`,
    `Papers.arxiv_2311_09691.SatelliteParams.ρA`,
    `Papers.arxiv_2311_09691.SatelliteParams.EI`,
    `Papers.arxiv_2311_09691.SatelliteParams.inertiaVec`.
  * Section `\ref{sec_control}` (positive feedback gains $\nu_1, \nu_2, \nu_3$):
    `Papers.arxiv_2311_09691.FeedbackGains`,
    `Papers.arxiv_2311_09691.FeedbackGains.IsPositive`.
  * Section `\ref{sec_abstract}` (positive weight $\varkappa$ in $\langle\cdot,\cdot\rangle_X$):
    `Papers.arxiv_2311_09691.SatelliteParams.IsPhysical`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_09691

/-- Physical parameters of an orbiting rigid carrier body with an attached flexible cantilever
boom: beam mass density `ρ`, cross-sectional area `A`, Young's modulus `youngModulus` ($E$),
cross-sectional area moment of inertia `areaInertia` ($I$), boom length `ℓ`, attachment offset
`(0, 0, ℓ₀)` along the third body axis, principal moments of inertia `(I₁, I₂, I₃)` of the
satellite with frozen boom, constant orbital rate `ω₀`, and attitude inner-product weight `κ`. -/
@[ext]
structure SatelliteParams where
  /-- Mass density $\rho$ of the beam (mass per unit volume). -/
  ρ : ℝ
  /-- Cross-sectional area $A$ of the beam. -/
  A : ℝ
  /-- Young's modulus $E$ of the beam. -/
  youngModulus : ℝ
  /-- Cross-sectional area moment of inertia $I$ of the beam. -/
  areaInertia : ℝ
  /-- Length $\ell$ of the cantilever boom. -/
  ℓ : ℝ
  /-- Attachment coordinate $\ell_0$ of the boom root $(0, 0, \ell_0)$ in the body frame. -/
  ℓ₀ : ℝ
  /-- First principal moment of inertia $I_1$ of the satellite with frozen boom. -/
  I₁ : ℝ
  /-- Second principal moment of inertia $I_2$ of the satellite with frozen boom. -/
  I₂ : ℝ
  /-- Third principal moment of inertia $I_3$ of the satellite with frozen boom. -/
  I₃ : ℝ
  /-- Constant orbital angular velocity parameter $\omega_0$ of the circular orbit. -/
  ω₀ : ℝ
  /-- Scalar weight $\varkappa$ on the quaternion coordinates in the state Hilbert space. -/
  κ : ℝ

namespace SatelliteParams

/-- Linear mass density $\rho A$ of the Euler--Bernoulli boom. -/
def ρA (P : SatelliteParams) : ℝ :=
  P.ρ * P.A

@[simp]
theorem ρA_def (P : SatelliteParams) : P.ρA = P.ρ * P.A :=
  (rfl)

/-- Flexural rigidity $E I$ of the Euler--Bernoulli boom. -/
def EI (P : SatelliteParams) : ℝ :=
  P.youngModulus * P.areaInertia

@[simp]
theorem EI_def (P : SatelliteParams) : P.EI = P.youngModulus * P.areaInertia :=
  (rfl)

/-- Action of the diagonal inertia tensor $\hat I = \mathrm{diag}(I_1, I_2, I_3)$ in the principal
body coordinate system. -/
def inertiaVec (P : SatelliteParams) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![P.I₁ * v 0, P.I₂ * v 1, P.I₃ * v 2]

@[simp]
theorem inertiaVec_apply_zero (P : SatelliteParams) (v : EuclideanSpace ℝ (Fin 3)) :
    P.inertiaVec v 0 = P.I₁ * v 0 :=
  (rfl)

@[simp]
theorem inertiaVec_apply_one (P : SatelliteParams) (v : EuclideanSpace ℝ (Fin 3)) :
    P.inertiaVec v 1 = P.I₂ * v 1 :=
  (rfl)

@[simp]
theorem inertiaVec_apply_two (P : SatelliteParams) (v : EuclideanSpace ℝ (Fin 3)) :
    P.inertiaVec v 2 = P.I₃ * v 2 :=
  (rfl)

@[simp]
theorem inertiaVec_add (P : SatelliteParams) (u v : EuclideanSpace ℝ (Fin 3)) :
    P.inertiaVec (u + v) = P.inertiaVec u + P.inertiaVec v := by
  ext i
  fin_cases i <;> simp [mul_add]

@[simp]
theorem inertiaVec_smul (P : SatelliteParams) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    P.inertiaVec (c • v) = c • P.inertiaVec v := by
  ext i
  fin_cases i <;> simp [mul_left_comm]

/-- Standing physical positivity conditions on the satellite and boom parameters: strictly positive
density, cross-sectional area, Young's modulus, area moment of inertia, boom length, principal
moments of inertia, and attitude inner-product weight, with unconstrained real attachment offset
$\ell_0$ and orbital rate $\omega_0$. -/
def IsPhysical (P : SatelliteParams) : Prop :=
  0 < P.ρ ∧ 0 < P.A ∧ 0 < P.youngModulus ∧ 0 < P.areaInertia ∧ 0 < P.ℓ ∧
    0 < P.I₁ ∧ 0 < P.I₂ ∧ 0 < P.I₃ ∧ 0 < P.κ

theorem isPhysical_iff (P : SatelliteParams) :
    P.IsPhysical ↔
      0 < P.ρ ∧ 0 < P.A ∧ 0 < P.youngModulus ∧ 0 < P.areaInertia ∧ 0 < P.ℓ ∧
        0 < P.I₁ ∧ 0 < P.I₂ ∧ 0 < P.I₃ ∧ 0 < P.κ :=
  Iff.rfl

/-- Mass density $\rho$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.ρ_pos {P : SatelliteParams} (hP : P.IsPhysical) : 0 < P.ρ :=
  hP.1

/-- Cross-sectional area $A$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.A_pos {P : SatelliteParams} (hP : P.IsPhysical) : 0 < P.A :=
  hP.2.1

/-- Young's modulus $E$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.youngModulus_pos {P : SatelliteParams} (hP : P.IsPhysical) :
    0 < P.youngModulus :=
  hP.2.2.1

/-- Cross-sectional area moment of inertia $I$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.areaInertia_pos {P : SatelliteParams} (hP : P.IsPhysical) :
    0 < P.areaInertia :=
  hP.2.2.2.1

/-- Boom length $\ell$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.ℓ_pos {P : SatelliteParams} (hP : P.IsPhysical) : 0 < P.ℓ :=
  hP.2.2.2.2.1

/-- First principal moment of inertia $I_1$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.I₁_pos {P : SatelliteParams} (hP : P.IsPhysical) : 0 < P.I₁ :=
  hP.2.2.2.2.2.1

/-- Second principal moment of inertia $I_2$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.I₂_pos {P : SatelliteParams} (hP : P.IsPhysical) : 0 < P.I₂ :=
  hP.2.2.2.2.2.2.1

/-- Third principal moment of inertia $I_3$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.I₃_pos {P : SatelliteParams} (hP : P.IsPhysical) : 0 < P.I₃ :=
  hP.2.2.2.2.2.2.2.1

/-- Attitude inner-product weight $\varkappa$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.κ_pos {P : SatelliteParams} (hP : P.IsPhysical) : 0 < P.κ :=
  hP.2.2.2.2.2.2.2.2

/-- Linear mass density $\rho A$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.ρA_pos {P : SatelliteParams} (hP : P.IsPhysical) : 0 < P.ρA := by
  rw [ρA_def]
  exact mul_pos hP.ρ_pos hP.A_pos

/-- Flexural rigidity $E I$ is strictly positive under `IsPhysical`. -/
theorem IsPhysical.EI_pos {P : SatelliteParams} (hP : P.IsPhysical) : 0 < P.EI := by
  rw [EI_def]
  exact mul_pos hP.youngModulus_pos hP.areaInertia_pos

/-- Linear mass density $\rho A$ is nonzero under `IsPhysical`. -/
theorem IsPhysical.ρA_ne_zero {P : SatelliteParams} (hP : P.IsPhysical) : P.ρA ≠ 0 :=
  hP.ρA_pos.ne'

/-- Flexural rigidity $E I$ is nonzero under `IsPhysical`. -/
theorem IsPhysical.EI_ne_zero {P : SatelliteParams} (hP : P.IsPhysical) : P.EI ≠ 0 :=
  hP.EI_pos.ne'

/-- First principal moment of inertia $I_1$ is nonzero under `IsPhysical`. -/
theorem IsPhysical.I₁_ne_zero {P : SatelliteParams} (hP : P.IsPhysical) : P.I₁ ≠ 0 :=
  hP.I₁_pos.ne'

/-- Second principal moment of inertia $I_2$ is nonzero under `IsPhysical`. -/
theorem IsPhysical.I₂_ne_zero {P : SatelliteParams} (hP : P.IsPhysical) : P.I₂ ≠ 0 :=
  hP.I₂_pos.ne'

/-- Third principal moment of inertia $I_3$ is nonzero under `IsPhysical`. -/
theorem IsPhysical.I₃_ne_zero {P : SatelliteParams} (hP : P.IsPhysical) : P.I₃ ≠ 0 :=
  hP.I₃_pos.ne'

end SatelliteParams

/-- Constant state-feedback gain triple $(\nu_1, \nu_2, \nu_3)$. -/
@[ext]
structure FeedbackGains where
  /-- First damping gain parameter $\nu_1$. -/
  ν₁ : ℝ
  /-- Second damping gain parameter $\nu_2$. -/
  ν₂ : ℝ
  /-- Third damping gain parameter $\nu_3$. -/
  ν₃ : ℝ

namespace FeedbackGains

/-- Strict positivity condition $\nu_1 > 0$, $\nu_2 > 0$, $\nu_3 > 0$ on the feedback gains. -/
def IsPositive (G : FeedbackGains) : Prop :=
  0 < G.ν₁ ∧ 0 < G.ν₂ ∧ 0 < G.ν₃

theorem isPositive_iff (G : FeedbackGains) :
    G.IsPositive ↔ 0 < G.ν₁ ∧ 0 < G.ν₂ ∧ 0 < G.ν₃ :=
  Iff.rfl

/-- First feedback gain $\nu_1$ is strictly positive under `IsPositive`. -/
theorem IsPositive.ν₁_pos {G : FeedbackGains} (hG : FeedbackGains.IsPositive G) : 0 < G.ν₁ :=
  hG.1

/-- Second feedback gain $\nu_2$ is strictly positive under `IsPositive`. -/
theorem IsPositive.ν₂_pos {G : FeedbackGains} (hG : FeedbackGains.IsPositive G) : 0 < G.ν₂ :=
  hG.2.1

/-- Third feedback gain $\nu_3$ is strictly positive under `IsPositive`. -/
theorem IsPositive.ν₃_pos {G : FeedbackGains} (hG : FeedbackGains.IsPositive G) : 0 < G.ν₃ :=
  hG.2.2

end FeedbackGains

/-- Concrete non-degenerate triaxial satellite parameters with pairwise distinct principal moments
of inertia ($I_1 = 120$, $I_2 = 150$, $I_3 = 180$), nonzero orbital rate $\omega_0 = 1 / 1000$,
and nonzero attachment offset $\ell_0 = 1$. -/
def sampleSatelliteParams : SatelliteParams where
  ρ := 2700
  A := 1 / 1000
  youngModulus := 7 * 10 ^ 10
  areaInertia := 1 / 10 ^ 8
  ℓ := 5
  ℓ₀ := 1
  I₁ := 120
  I₂ := 150
  I₃ := 180
  ω₀ := 1 / 1000
  κ := 1

/-- `sampleSatelliteParams` satisfies all physical positivity conditions and has pairwise distinct
principal moments of inertia and nonzero orbital rate. -/
theorem isPhysical_sampleSatelliteParams :
    sampleSatelliteParams.IsPhysical ∧
      sampleSatelliteParams.I₁ ≠ sampleSatelliteParams.I₂ ∧
      sampleSatelliteParams.I₂ ≠ sampleSatelliteParams.I₃ ∧
      sampleSatelliteParams.I₃ ≠ sampleSatelliteParams.I₁ ∧
      sampleSatelliteParams.ω₀ ≠ 0 := by
  rw [SatelliteParams.isPhysical_iff]
  norm_num [sampleSatelliteParams]

/-- Concrete strictly positive feedback gain triple $(\nu_1, \nu_2, \nu_3) = (1, 2, 3)$. -/
def sampleFeedbackGains : FeedbackGains where
  ν₁ := 1
  ν₂ := 2
  ν₃ := 3

/-- `sampleFeedbackGains` has strictly positive gain constants. -/
theorem isPositive_sampleFeedbackGains : sampleFeedbackGains.IsPositive := by
  rw [FeedbackGains.isPositive_iff]
  norm_num [sampleFeedbackGains]

end Papers.arxiv_2311_09691
