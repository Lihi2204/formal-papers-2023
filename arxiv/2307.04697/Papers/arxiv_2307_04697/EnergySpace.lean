module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afaf Ahmima, Abdelfeteh Fareh, "On the time
   behavior of a porous thermoelastic system with only thermal dissipation given by
   Gurtin–Pipkin law", arXiv:2307.04697, https://arxiv.org/abs/2307.04697, DOI:
   https://doi.org/10.1007/s40687-025-00549-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04697.SpatialSpaces

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Energy Phase Space, Coercivity, and Energy Functionals

Hilbert space structure on the six-component porous thermoelastic phase space
$\mathcal{H} = H_0^1(0, \pi) \times L^2(0, \pi) \times H_*^1(0, \pi) \times L_*^2(0, \pi) \times
L^2(0, \pi) \times \mathcal{V}$, coupled mechanical potential-energy coercivity under $b^2 < \mu
\xi$, continuous coordinate projections, normalized and unnormalized energy functionals, and a
non-degenerate phase-space witness for Ahmima and Fareh (`arXiv:2307.04697`, Section 2 and Section
3), formalized under standard Lean axioms.

## Main declarations

* Coupled mechanical energy coercivity (Remark 1, `\eqref{6}`): `mechanical_energy_identity`,
  `mechanical_energy_identity_symm`, `mechanical_energy_ge_phi_sq`, `mechanical_energy_ge_ux_sq`,
  `mechanical_energy_lower_bound`, `mechanical_energy_upper_bound`, `mechanical_energy_nonneg`,
  `mechanical_energy_pos`.
* `EnergySpace` Hilbert space API (`\eqref{5}`): `EnergySpace.instAddCommGroup`,
  `EnergySpace.instModuleReal`, `EnergySpace.instNormedAddCommGroup`,
  `EnergySpace.instInnerProductSpace`, `EnergySpace.instCompleteSpace`, `EnergySpace.equivProd`,
  `EnergySpace.inner_eq`, `EnergySpace.norm_sq_eq`, coordinate norm bounds, and continuous linear
  projections `EnergySpace.uL`, `EnergySpace.vL`, `EnergySpace.phiL`, `EnergySpace.psiL`,
  `EnergySpace.thetaL`, `EnergySpace.etaL`.
* Energy functionals and non-degeneracy (`\eqref{e}`): `energy`, `paperEnergy`,
  `energy_eq_explicit`, `paperEnergy_eq_explicit`, `energy_le_paperEnergy`,
  `paperEnergy_le_two_mul_energy`, `exists_all_components_nonzero`,
  `energy_nondegenerate_witness`.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 2, `\eqref{5}`, Remark 1, `\eqref{6}`: `mechanical_energy_identity`,
  `mechanical_energy_lower_bound`, `EnergySpace.inner_eq`, `EnergySpace.norm_sq_eq`,
  `EnergySpace.equivProd`.
* Section 3, `\eqref{e}`: `energy`, `paperEnergy`, `energy_le_paperEnergy`,
  `paperEnergy_le_two_mul_energy`.

## Formalization Notes

* In Section 3, `\eqref{e}` writes weight $1$ (rather than $1 / 2$) before the past-history norm
  $\int_0^\infty \kappa(s) \|\eta_x(s)\|^2\,ds$, whereas Lemma `\ref{e1}` differentiates
  $\frac{1}{2} \|U\|_{\mathcal{H}}^2$ using `\eqref{5}`; `energy` defines the $1/2$-normalized
  functional matching $\frac{1}{2} \|U\|_{\mathcal{H}}^2$, and `paperEnergy` records the literal
  expression in `\eqref{e}`, with two-sided equivalence `energy_le_paperEnergy` and
  `paperEnergy_le_two_mul_energy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open scoped ENNReal InnerProductSpace Real Topology

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  have hle := sq_le_sq.mp h
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at hle

/-! ### Section 1: Coupled Mechanical Potential-Energy Coercivity (Remark 1, `\eqref{6}`) -/

/-- Completion-of-the-square identity for the coupled elastic–porous potential energy:
$\mu \|u_x\|^2 + \xi \|\varphi\|^2 + 2 b \langle \varphi, u_x \rangle =
\|\sqrt{\mu}\,u_x + (b / \sqrt{\mu})\,\varphi\|^2 + (\xi - b^2 / \mu)\|\varphi\|^2$. -/
theorem mechanical_energy_identity (P : PorousMedium) (u_x φ : L2ZeroPi) :
    P.μ * ‖u_x‖ ^ 2 + P.ξ * ‖φ‖ ^ 2 + 2 * P.b * ⟪φ, u_x⟫_ℝ =
      ‖Real.sqrt P.μ • u_x + (P.b / Real.sqrt P.μ) • φ‖ ^ 2 +
        (P.ξ - P.b ^ 2 / P.μ) * ‖φ‖ ^ 2 := by
  have hsqrt_ne : Real.sqrt P.μ ≠ 0 := (Real.sqrt_pos.2 P.hμ).ne'
  have hsq : Real.sqrt P.μ ^ 2 = P.μ := Real.sq_sqrt P.hμ.le
  rw [← real_inner_self_eq_norm_sq (Real.sqrt P.μ • u_x + (P.b / Real.sqrt P.μ) • φ)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq u_x, real_inner_self_eq_norm_sq φ, real_inner_comm u_x φ]
  field_simp [hsqrt_ne, P.hμ.ne']
  rw [hsq]
  ring

/-- Dual completion-of-the-square identity eliminating $\varphi$:
$\mu \|u_x\|^2 + \xi \|\varphi\|^2 + 2 b \langle \varphi, u_x \rangle =
\|\sqrt{\xi}\,\varphi + (b / \sqrt{\xi})\,u_x\|^2 + (\mu - b^2 / \xi)\|u_x\|^2$. -/
theorem mechanical_energy_identity_symm (P : PorousMedium) (u_x φ : L2ZeroPi) :
    P.μ * ‖u_x‖ ^ 2 + P.ξ * ‖φ‖ ^ 2 + 2 * P.b * ⟪φ, u_x⟫_ℝ =
      ‖Real.sqrt P.ξ • φ + (P.b / Real.sqrt P.ξ) • u_x‖ ^ 2 +
        (P.μ - P.b ^ 2 / P.ξ) * ‖u_x‖ ^ 2 := by
  have hsqrt_ne : Real.sqrt P.ξ ≠ 0 := (Real.sqrt_pos.2 P.hξ).ne'
  have hsq : Real.sqrt P.ξ ^ 2 = P.ξ := Real.sq_sqrt P.hξ.le
  rw [← real_inner_self_eq_norm_sq (Real.sqrt P.ξ • φ + (P.b / Real.sqrt P.ξ) • u_x)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq u_x, real_inner_self_eq_norm_sq φ, real_inner_comm u_x φ]
  field_simp [hsqrt_ne, P.hξ.ne']
  rw [hsq]
  ring

/-- Schur-complement lower bound in $\varphi$ for the coupled mechanical energy density. -/
theorem mechanical_energy_ge_phi_sq (P : PorousMedium) (u_x φ : L2ZeroPi) :
    (P.ξ - P.b ^ 2 / P.μ) * ‖φ‖ ^ 2 ≤
      P.μ * ‖u_x‖ ^ 2 + P.ξ * ‖φ‖ ^ 2 + 2 * P.b * ⟪φ, u_x⟫_ℝ := by
  rw [mechanical_energy_identity]
  linarith [sq_nonneg ‖Real.sqrt P.μ • u_x + (P.b / Real.sqrt P.μ) • φ‖]

/-- Schur-complement lower bound in $u_x$ for the coupled mechanical energy density. -/
theorem mechanical_energy_ge_ux_sq (P : PorousMedium) (u_x φ : L2ZeroPi) :
    (P.μ - P.b ^ 2 / P.ξ) * ‖u_x‖ ^ 2 ≤
      P.μ * ‖u_x‖ ^ 2 + P.ξ * ‖φ‖ ^ 2 + 2 * P.b * ⟪φ, u_x⟫_ℝ := by
  rw [mechanical_energy_identity_symm]
  linarith [sq_nonneg ‖Real.sqrt P.ξ • φ + (P.b / Real.sqrt P.ξ) • u_x‖]

/-- Uniform coercivity lower bound for the coupled mechanical energy density with positive constant
`P.mechLowerConst`. -/
theorem mechanical_energy_lower_bound (P : PorousMedium) (u_x φ : L2ZeroPi) :
    P.mechLowerConst * (‖u_x‖ ^ 2 + ‖φ‖ ^ 2) ≤
      P.μ * ‖u_x‖ ^ 2 + P.ξ * ‖φ‖ ^ 2 + 2 * P.b * ⟪φ, u_x⟫_ℝ := by
  have hm1 : 2 * P.mechLowerConst ≤ P.μ - P.b ^ 2 / P.ξ := by
    rw [PorousMedium.mechLowerConst_def]
    linarith [min_le_left (P.μ - P.b ^ 2 / P.ξ) (P.ξ - P.b ^ 2 / P.μ)]
  have hm2 : 2 * P.mechLowerConst ≤ P.ξ - P.b ^ 2 / P.μ := by
    rw [PorousMedium.mechLowerConst_def]
    linarith [min_le_right (P.μ - P.b ^ 2 / P.ξ) (P.ξ - P.b ^ 2 / P.μ)]
  linarith [mechanical_energy_ge_ux_sq P u_x φ, mechanical_energy_ge_phi_sq P u_x φ,
    mul_le_mul_of_nonneg_right hm1 (sq_nonneg ‖u_x‖),
    mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖φ‖)]

/-- Nonnegativity of the coupled mechanical energy density. -/
theorem mechanical_energy_nonneg (P : PorousMedium) (u_x φ : L2ZeroPi) :
    0 ≤ P.μ * ‖u_x‖ ^ 2 + P.ξ * ‖φ‖ ^ 2 + 2 * P.b * ⟪φ, u_x⟫_ℝ :=
  le_trans (mul_nonneg P.mechLowerConst_pos.le (by positivity))
    (mechanical_energy_lower_bound P u_x φ)

/-- Strict positivity of the coupled mechanical energy density whenever $(u_x, \varphi) \neq 0$. -/
theorem mechanical_energy_pos (P : PorousMedium) {u_x φ : L2ZeroPi}
    (h : u_x ≠ 0 ∨ φ ≠ 0) :
    0 < P.μ * ‖u_x‖ ^ 2 + P.ξ * ‖φ‖ ^ 2 + 2 * P.b * ⟪φ, u_x⟫_ℝ := by
  have hsum : 0 < ‖u_x‖ ^ 2 + ‖φ‖ ^ 2 := by
    rcases h with hu | hp
    · linarith [sq_pos_of_pos (norm_pos_iff.mpr hu), sq_nonneg ‖φ‖]
    · linarith [sq_pos_of_pos (norm_pos_iff.mpr hp), sq_nonneg ‖u_x‖]
  exact lt_of_lt_of_le (mul_pos P.mechLowerConst_pos hsum)
    (mechanical_energy_lower_bound P u_x φ)

/-- Upper bound $\mu \|u_x\|^2 + \xi \|\varphi\|^2 + 2 b \langle \varphi, u_x \rangle \le
(\max(\mu, \xi) + b)(\|u_x\|^2 + \|\varphi\|^2)$. -/
theorem mechanical_energy_upper_bound (P : PorousMedium) (u_x φ : L2ZeroPi) :
    P.μ * ‖u_x‖ ^ 2 + P.ξ * ‖φ‖ ^ 2 + 2 * P.b * ⟪φ, u_x⟫_ℝ ≤
      P.mechUpperConst * (‖u_x‖ ^ 2 + ‖φ‖ ^ 2) := by
  have hcs : ⟪φ, u_x⟫_ℝ ≤ ‖φ‖ * ‖u_x‖ :=
    le_trans (le_abs_self _) (abs_real_inner_le_norm φ u_x)
  have h2ab : 2 * (‖φ‖ * ‖u_x‖) ≤ ‖u_x‖ ^ 2 + ‖φ‖ ^ 2 := by nlinarith [sq_nonneg (‖u_x‖ - ‖φ‖)]
  have hb_term : 2 * P.b * ⟪φ, u_x⟫_ℝ ≤ P.b * (‖u_x‖ ^ 2 + ‖φ‖ ^ 2) :=
    le_trans (by nlinarith [P.hb] : 2 * P.b * ⟪φ, u_x⟫_ℝ ≤ P.b * (2 * (‖φ‖ * ‖u_x‖)))
      (mul_le_mul_of_nonneg_left h2ab P.hb.le)
  rw [PorousMedium.mechUpperConst_def]
  linarith [mul_le_mul_of_nonneg_right (le_max_left P.μ P.ξ) (sq_nonneg ‖u_x‖),
    mul_le_mul_of_nonneg_right (le_max_right P.μ P.ξ) (sq_nonneg ‖φ‖)]

/-! ### Section 2: Energy Space $\mathcal{H}$ (`EnergySpace P K`) Hilbert Structure -/

namespace EnergySpace

section Algebraic

variable {P : PorousMedium} {K : MemoryKernel}

/-- Raw six-component tuple underlying `EnergySpace P K`. -/
def toTuple (U : EnergySpace P K) :
    DirichletH1 × L2ZeroPi × H1ZeroMean × L2ZeroMean × L2ZeroPi × HistorySpace K :=
  (U.u, U.v, U.phi, U.psi, U.theta, U.eta)

/-- Definitional formula for `EnergySpace.toTuple`. -/
theorem toTuple_def (U : EnergySpace P K) :
    toTuple U = (U.u, U.v, U.phi, U.psi, U.theta, U.eta) := by
  rfl

/-- Injectivity of `EnergySpace.toTuple`. -/
theorem toTuple_injective : Function.Injective (toTuple (P := P) (K := K)) := by
  intro U V h
  simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨hu, hv, hphi, hpsi, htheta, heta⟩
  exact EnergySpace.ext hu hv hphi hpsi htheta heta

/-- Zero element of `EnergySpace P K`. -/
instance instZero : Zero (EnergySpace P K) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
/-- Componentwise addition on `EnergySpace P K`. -/
instance instAdd : Add (EnergySpace P K) :=
  ⟨fun U V ↦ ⟨U.u + V.u, U.v + V.v, U.phi + V.phi, U.psi + V.psi, U.theta + V.theta,
    U.eta + V.eta⟩⟩
/-- Componentwise negation on `EnergySpace P K`. -/
instance instNeg : Neg (EnergySpace P K) :=
  ⟨fun U ↦ ⟨-U.u, -U.v, -U.phi, -U.psi, -U.theta, -U.eta⟩⟩
/-- Componentwise subtraction on `EnergySpace P K`. -/
instance instSub : Sub (EnergySpace P K) :=
  ⟨fun U V ↦ ⟨U.u - V.u, U.v - V.v, U.phi - V.phi, U.psi - V.psi, U.theta - V.theta,
    U.eta - V.eta⟩⟩
/-- Componentwise real scalar multiplication on `EnergySpace P K`. -/
instance instSMulReal : SMul ℝ (EnergySpace P K) :=
  ⟨fun r U ↦ ⟨r • U.u, r • U.v, r • U.phi, r • U.psi, r • U.theta, r • U.eta⟩⟩
/-- Componentwise natural-number scalar multiplication on `EnergySpace P K`. -/
instance instSMulNat : SMul ℕ (EnergySpace P K) :=
  ⟨fun n U ↦ ⟨n • U.u, n • U.v, n • U.phi, n • U.psi, n • U.theta, n • U.eta⟩⟩
/-- Componentwise integer scalar multiplication on `EnergySpace P K`. -/
instance instSMulInt : SMul ℤ (EnergySpace P K) :=
  ⟨fun n U ↦ ⟨n • U.u, n • U.v, n • U.phi, n • U.psi, n • U.theta, n • U.eta⟩⟩

@[simp] theorem u_zero : (0 : EnergySpace P K).u = 0 := by rfl
@[simp] theorem v_zero : (0 : EnergySpace P K).v = 0 := by rfl
@[simp] theorem phi_zero : (0 : EnergySpace P K).phi = 0 := by rfl
@[simp] theorem psi_zero : (0 : EnergySpace P K).psi = 0 := by rfl
@[simp] theorem theta_zero : (0 : EnergySpace P K).theta = 0 := by rfl
@[simp] theorem eta_zero : (0 : EnergySpace P K).eta = 0 := by rfl

@[simp] theorem u_add (U V : EnergySpace P K) : (U + V).u = U.u + V.u := by rfl
@[simp] theorem v_add (U V : EnergySpace P K) : (U + V).v = U.v + V.v := by rfl
@[simp] theorem phi_add (U V : EnergySpace P K) : (U + V).phi = U.phi + V.phi := by rfl
@[simp] theorem psi_add (U V : EnergySpace P K) : (U + V).psi = U.psi + V.psi := by rfl
@[simp] theorem theta_add (U V : EnergySpace P K) : (U + V).theta = U.theta + V.theta := by rfl
@[simp] theorem eta_add (U V : EnergySpace P K) : (U + V).eta = U.eta + V.eta := by rfl

@[simp] theorem u_neg (U : EnergySpace P K) : (-U).u = -U.u := by rfl
@[simp] theorem v_neg (U : EnergySpace P K) : (-U).v = -U.v := by rfl
@[simp] theorem phi_neg (U : EnergySpace P K) : (-U).phi = -U.phi := by rfl
@[simp] theorem psi_neg (U : EnergySpace P K) : (-U).psi = -U.psi := by rfl
@[simp] theorem theta_neg (U : EnergySpace P K) : (-U).theta = -U.theta := by rfl
@[simp] theorem eta_neg (U : EnergySpace P K) : (-U).eta = -U.eta := by rfl

@[simp] theorem u_sub (U V : EnergySpace P K) : (U - V).u = U.u - V.u := by rfl
@[simp] theorem v_sub (U V : EnergySpace P K) : (U - V).v = U.v - V.v := by rfl
@[simp] theorem phi_sub (U V : EnergySpace P K) : (U - V).phi = U.phi - V.phi := by rfl
@[simp] theorem psi_sub (U V : EnergySpace P K) : (U - V).psi = U.psi - V.psi := by rfl
@[simp] theorem theta_sub (U V : EnergySpace P K) : (U - V).theta = U.theta - V.theta := by rfl
@[simp] theorem eta_sub (U V : EnergySpace P K) : (U - V).eta = U.eta - V.eta := by rfl

@[simp] theorem u_smul (r : ℝ) (U : EnergySpace P K) : (r • U).u = r • U.u := by rfl
@[simp] theorem v_smul (r : ℝ) (U : EnergySpace P K) : (r • U).v = r • U.v := by rfl
@[simp] theorem phi_smul (r : ℝ) (U : EnergySpace P K) : (r • U).phi = r • U.phi := by rfl
@[simp] theorem psi_smul (r : ℝ) (U : EnergySpace P K) : (r • U).psi = r • U.psi := by rfl
@[simp] theorem theta_smul (r : ℝ) (U : EnergySpace P K) : (r • U).theta = r • U.theta := by rfl
@[simp] theorem eta_smul (r : ℝ) (U : EnergySpace P K) : (r • U).eta = r • U.eta := by rfl

private theorem toTuple_zero : toTuple (0 : EnergySpace P K) = 0 := by rfl
private theorem toTuple_add (U V : EnergySpace P K) :
    toTuple (U + V) = toTuple U + toTuple V := by rfl
private theorem toTuple_neg (U : EnergySpace P K) : toTuple (-U) = -toTuple U := by rfl
private theorem toTuple_sub (U V : EnergySpace P K) :
    toTuple (U - V) = toTuple U - toTuple V := by rfl
private theorem toTuple_nsmul (n : ℕ) (U : EnergySpace P K) :
    toTuple (n • U) = n • toTuple U := by rfl
private theorem toTuple_zsmul (n : ℤ) (U : EnergySpace P K) :
    toTuple (n • U) = n • toTuple U := by rfl
private theorem toTuple_smul (r : ℝ) (U : EnergySpace P K) :
    toTuple (r • U) = r • toTuple U := by rfl

/-- Additive commutative group structure on `EnergySpace P K`. -/
instance instAddCommGroup : AddCommGroup (EnergySpace P K) :=
  fast_instance% toTuple_injective.addCommGroup _ (by exact toTuple_zero) (by exact toTuple_add)
    (by exact toTuple_neg) (by exact toTuple_sub)
    (fun U n ↦ by exact toTuple_nsmul n U) (fun U n ↦ by exact toTuple_zsmul n U)

/-- Real vector space structure on `EnergySpace P K`. -/
instance instModuleReal : Module ℝ (EnergySpace P K) :=
  fast_instance% toTuple_injective.module ℝ
    { toFun := toTuple, map_zero' := by exact toTuple_zero, map_add' := by exact toTuple_add }
    (by exact toTuple_smul)

/-- Underlying tuple in `EnergyProd K`. -/
def toProd (U : EnergySpace P K) : EnergyProd K :=
  WithLp.toLp 2 (U.u, U.v, U.phi, U.psi, U.theta, U.eta)

/-- Definitional formula for `EnergySpace.toProd`. -/
theorem toProd_def (U : EnergySpace P K) :
    toProd U = WithLp.toLp 2 (U.u, U.v, U.phi, U.psi, U.theta, U.eta) := by
  rfl

/-- Reconstruct an element of `EnergySpace P K` from `EnergyProd K`. -/
def ofProd (W : EnergyProd K) : EnergySpace P K :=
  let t := WithLp.ofLp W
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

/-- Definitional formula for `EnergySpace.ofProd`. -/
theorem ofProd_def (W : EnergyProd K) :
    ofProd (P := P) W =
      let t := WithLp.ofLp W
      ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩ := by
  rfl

@[simp] theorem toProd_add (U V : EnergySpace P K) : toProd (U + V) = toProd U + toProd V := by rfl
@[simp] theorem toProd_smul (r : ℝ) (U : EnergySpace P K) : toProd (r • U) = r • toProd U := by
  apply (WithLp.equiv 2 _).injective; rfl
@[simp] theorem ofProd_add (W₁ W₂ : EnergyProd K) :
    ofProd (P := P) (W₁ + W₂) = ofProd W₁ + ofProd W₂ := by
  apply EnergySpace.ext <;> rfl
@[simp] theorem ofProd_smul (r : ℝ) (W : EnergyProd K) :
    ofProd (P := P) (r • W) = r • ofProd W := by
  apply EnergySpace.ext <;> rfl
@[simp] theorem ofProd_toProd (U : EnergySpace P K) : ofProd (P := P) (toProd U) = U := by rfl
@[simp] theorem toProd_ofProd (W : EnergyProd K) : toProd (ofProd (P := P) W) = W := by rfl

end Algebraic

section Hilbert

private def energyQuadForm {E₁ E₆ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₆] [InnerProductSpace ℝ E₆] (P : PorousMedium)
    (v₁ u₁ pv₁ pg₁ ps₁ th₁ : E₁) (et₁ : E₆)
    (v₂ u₂ pv₂ pg₂ ps₂ th₂ : E₁) (et₂ : E₆) : ℝ :=
  P.ρ * ⟪v₁, v₂⟫_ℝ + P.μ * ⟪u₁, u₂⟫_ℝ + P.ξ * ⟪pv₁, pv₂⟫_ℝ + P.α * ⟪pg₁, pg₂⟫_ℝ +
    P.J * ⟪ps₁, ps₂⟫_ℝ + P.b * ⟪pv₁, u₂⟫_ℝ + P.b * ⟪u₁, pv₂⟫_ℝ +
    P.c * ⟪th₁, th₂⟫_ℝ + ⟪et₁, et₂⟫_ℝ

private theorem energyQuadForm_self {E₁ E₆ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₆] [InnerProductSpace ℝ E₆]
    (P : PorousMedium) (v u pv pg ps th : E₁) (et : E₆) :
    energyQuadForm P v u pv pg ps th et v u pv pg ps th et =
      (P.μ * ‖u‖ ^ 2 + P.ξ * ‖pv‖ ^ 2 + 2 * P.b * ⟪pv, u⟫_ℝ) +
      P.ρ * ‖v‖ ^ 2 + P.α * ‖pg‖ ^ 2 + P.J * ‖ps‖ ^ 2 + P.c * ‖th‖ ^ 2 + ‖et‖ ^ 2 := by
  unfold energyQuadForm
  rw [real_inner_comm u pv, real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq u,
    real_inner_self_eq_norm_sq pv, real_inner_self_eq_norm_sq pg,
    real_inner_self_eq_norm_sq ps, real_inner_self_eq_norm_sq th,
    real_inner_self_eq_norm_sq et]
  ring

private theorem energyQuadForm_symm {E₁ E₆ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₆] [InnerProductSpace ℝ E₆]
    (P : PorousMedium) (v₁ u₁ pv₁ pg₁ ps₁ th₁ : E₁) (et₁ : E₆)
    (v₂ u₂ pv₂ pg₂ ps₂ th₂ : E₁) (et₂ : E₆) :
    energyQuadForm P v₂ u₂ pv₂ pg₂ ps₂ th₂ et₂ v₁ u₁ pv₁ pg₁ ps₁ th₁ et₁ =
      energyQuadForm P v₁ u₁ pv₁ pg₁ ps₁ th₁ et₁ v₂ u₂ pv₂ pg₂ ps₂ th₂ et₂ := by
  unfold energyQuadForm
  rw [real_inner_comm v₂ v₁, real_inner_comm u₂ u₁, real_inner_comm pv₂ pv₁,
    real_inner_comm pg₂ pg₁, real_inner_comm ps₂ ps₁, real_inner_comm pv₂ u₁,
    real_inner_comm u₂ pv₁, real_inner_comm th₂ th₁, real_inner_comm et₂ et₁]
  ring

private theorem energyQuadForm_add_left {E₁ E₆ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₆] [InnerProductSpace ℝ E₆]
    (P : PorousMedium) (v₁ u₁ pv₁ pg₁ ps₁ th₁ : E₁) (et₁ : E₆)
    (v₂ u₂ pv₂ pg₂ ps₂ th₂ : E₁) (et₂ : E₆)
    (v₃ u₃ pv₃ pg₃ ps₃ th₃ : E₁) (et₃ : E₆) :
    energyQuadForm P (v₁ + v₂) (u₁ + u₂) (pv₁ + pv₂) (pg₁ + pg₂) (ps₁ + ps₂) (th₁ + th₂)
      (et₁ + et₂) v₃ u₃ pv₃ pg₃ ps₃ th₃ et₃ =
    energyQuadForm P v₁ u₁ pv₁ pg₁ ps₁ th₁ et₁ v₃ u₃ pv₃ pg₃ ps₃ th₃ et₃ +
      energyQuadForm P v₂ u₂ pv₂ pg₂ ps₂ th₂ et₂ v₃ u₃ pv₃ pg₃ ps₃ th₃ et₃ := by
  unfold energyQuadForm
  simp only [inner_add_left]
  ring

private theorem energyQuadForm_smul_left {E₁ E₆ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₆] [InnerProductSpace ℝ E₆]
    (P : PorousMedium) (r : ℝ) (v₁ u₁ pv₁ pg₁ ps₁ th₁ : E₁) (et₁ : E₆)
    (v₂ u₂ pv₂ pg₂ ps₂ th₂ : E₁) (et₂ : E₆) :
    energyQuadForm P (r • v₁) (r • u₁) (r • pv₁) (r • pg₁) (r • ps₁) (r • th₁) (r • et₁)
      v₂ u₂ pv₂ pg₂ ps₂ th₂ et₂ =
    r * energyQuadForm P v₁ u₁ pv₁ pg₁ ps₁ th₁ et₁ v₂ u₂ pv₂ pg₂ ps₂ th₂ et₂ := by
  unfold energyQuadForm
  simp only [real_inner_smul_left]
  ring

/-- Constitutive bilinear inner product form on `EnergySpace P K` (`\eqref{5}`). -/
def energyInner (P : PorousMedium) (K : MemoryKernel) (U V : EnergySpace P K) : ℝ :=
  P.ρ * ⟪U.v, V.v⟫_ℝ +
    P.μ * ⟪DirichletH1.gradientL U.u, DirichletH1.gradientL V.u⟫_ℝ +
    P.ξ * ⟪H1ZeroMean.valueL U.phi, H1ZeroMean.valueL V.phi⟫_ℝ +
    P.α * ⟪H1ZeroMean.gradientL U.phi, H1ZeroMean.gradientL V.phi⟫_ℝ +
    P.J * ⟪(U.psi : L2ZeroPi), (V.psi : L2ZeroPi)⟫_ℝ +
    P.b * ⟪H1ZeroMean.valueL U.phi, DirichletH1.gradientL V.u⟫_ℝ +
    P.b * ⟪DirichletH1.gradientL U.u, H1ZeroMean.valueL V.phi⟫_ℝ +
    P.c * ⟪U.theta, V.theta⟫_ℝ +
    ⟪U.eta, V.eta⟫_ℝ

/-- Definitional formula for `EnergySpace.energyInner`. -/
theorem energyInner_def (P : PorousMedium) (K : MemoryKernel) (U V : EnergySpace P K) :
    energyInner P K U V =
      P.ρ * ⟪U.v, V.v⟫_ℝ +
        P.μ * ⟪DirichletH1.gradientL U.u, DirichletH1.gradientL V.u⟫_ℝ +
        P.ξ * ⟪H1ZeroMean.valueL U.phi, H1ZeroMean.valueL V.phi⟫_ℝ +
        P.α * ⟪H1ZeroMean.gradientL U.phi, H1ZeroMean.gradientL V.phi⟫_ℝ +
        P.J * ⟪(U.psi : L2ZeroPi), (V.psi : L2ZeroPi)⟫_ℝ +
        P.b * ⟪H1ZeroMean.valueL U.phi, DirichletH1.gradientL V.u⟫_ℝ +
        P.b * ⟪DirichletH1.gradientL U.u, H1ZeroMean.valueL V.phi⟫_ℝ +
        P.c * ⟪U.theta, V.theta⟫_ℝ +
        ⟪U.eta, V.eta⟫_ℝ := by
  rfl

private theorem energyInner_eq_quadForm (P : PorousMedium) (K : MemoryKernel)
    (U V : EnergySpace P K) :
    energyInner P K U V =
      energyQuadForm P U.v (DirichletH1.gradientL U.u) (H1ZeroMean.valueL U.phi)
        (H1ZeroMean.gradientL U.phi) (L2ZeroMean.toL2L U.psi) U.theta U.eta
        V.v (DirichletH1.gradientL V.u) (H1ZeroMean.valueL V.phi)
        (H1ZeroMean.gradientL V.phi) (L2ZeroMean.toL2L V.psi) V.theta V.eta := by
  unfold energyInner energyQuadForm
  simp only [L2ZeroMean.toL2L_apply]

private theorem energyInner_self (P : PorousMedium) (K : MemoryKernel)
    (U : EnergySpace P K) :
    energyInner P K U U =
      (P.μ * ‖DirichletH1.gradientL U.u‖ ^ 2 +
        P.ξ * ‖H1ZeroMean.valueL U.phi‖ ^ 2 +
        2 * P.b * ⟪H1ZeroMean.valueL U.phi, DirichletH1.gradientL U.u⟫_ℝ) +
      P.ρ * ‖U.v‖ ^ 2 +
      P.α * ‖H1ZeroMean.gradientL U.phi‖ ^ 2 +
      P.J * ‖L2ZeroMean.toL2L U.psi‖ ^ 2 +
      P.c * ‖U.theta‖ ^ 2 +
      ‖U.eta‖ ^ 2 := by
  rw [energyInner_eq_quadForm]
  exact energyQuadForm_self P _ _ _ _ _ _ _

private theorem energyInner_symm (P : PorousMedium) (K : MemoryKernel)
    (U V : EnergySpace P K) :
    energyInner P K V U = energyInner P K U V := by
  rw [energyInner_eq_quadForm P K V U, energyInner_eq_quadForm P K U V]
  exact energyQuadForm_symm P _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem energyInner_nonneg (P : PorousMedium) (K : MemoryKernel)
    (U : EnergySpace P K) : 0 ≤ energyInner P K U U := by
  rw [energyInner_self]
  have hmech := mechanical_energy_nonneg P (DirichletH1.gradientL U.u) (H1ZeroMean.valueL U.phi)
  linarith [mul_nonneg P.hρ.le (sq_nonneg ‖U.v‖),
    mul_nonneg P.hα.le (sq_nonneg ‖H1ZeroMean.gradientL U.phi‖),
    mul_nonneg P.hJ.le (sq_nonneg ‖L2ZeroMean.toL2L U.psi‖),
    mul_nonneg P.hc.le (sq_nonneg ‖U.theta‖), sq_nonneg ‖U.eta‖]

private theorem energyInner_definite (P : PorousMedium) (K : MemoryKernel)
    (U : EnergySpace P K) (hU : energyInner P K U U = 0) : U = 0 := by
  rw [energyInner_self] at hU
  have hmech := mechanical_energy_lower_bound P (DirichletH1.gradientL U.u)
    (H1ZeroMean.valueL U.phi)
  have hρ_nn := mul_nonneg P.hρ.le (sq_nonneg ‖U.v‖)
  have hα_nn := mul_nonneg P.hα.le (sq_nonneg ‖H1ZeroMean.gradientL U.phi‖)
  have hJ_nn := mul_nonneg P.hJ.le (sq_nonneg ‖L2ZeroMean.toL2L U.psi‖)
  have hc_nn := mul_nonneg P.hc.le (sq_nonneg ‖U.theta‖)
  have hη_nn := sq_nonneg ‖U.eta‖
  have hml_nn := mul_nonneg P.mechLowerConst_pos.le
    (add_nonneg (sq_nonneg ‖DirichletH1.gradientL U.u‖) (sq_nonneg ‖H1ZeroMean.valueL U.phi‖))
  have hsum_zero : ‖DirichletH1.gradientL U.u‖ ^ 2 + ‖H1ZeroMean.valueL U.phi‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : P.mechLowerConst * _ = 0)).resolve_left
      P.mechLowerConst_pos.ne'
  have hu_sq : ‖U.u‖ ^ 2 = 0 := by
    rw [DirichletH1.norm_sq_eq]
    linarith [sq_nonneg ‖DirichletH1.gradientL U.u‖, sq_nonneg ‖H1ZeroMean.valueL U.phi‖]
  have hv_sq : ‖U.v‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : P.ρ * ‖U.v‖ ^ 2 = 0)).resolve_left P.hρ.ne'
  have hphiv_sq : ‖H1ZeroMean.valueL U.phi‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖DirichletH1.gradientL U.u‖, sq_nonneg ‖H1ZeroMean.valueL U.phi‖]
  have hphig_sq : ‖H1ZeroMean.gradientL U.phi‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : P.α * ‖H1ZeroMean.gradientL U.phi‖ ^ 2 = 0)).resolve_left
      P.hα.ne'
  have hpsi_l2 : ‖L2ZeroMean.toL2L U.psi‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : P.J * ‖L2ZeroMean.toL2L U.psi‖ ^ 2 = 0)).resolve_left P.hJ.ne'
  have hpsi_sq : ‖U.psi‖ ^ 2 = 0 := by
    rw [L2ZeroMean.toL2L_apply] at hpsi_l2; exact hpsi_l2
  have htheta_sq : ‖U.theta‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : P.c * ‖U.theta‖ ^ 2 = 0)).resolve_left P.hc.ne'
  have heta_sq : ‖U.eta‖ ^ 2 = 0 := by linarith
  have hphi_sq : ‖U.phi‖ ^ 2 = 0 := by
    rw [H1ZeroMean.norm_sq_eq]
    linarith
  exact EnergySpace.ext
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hphi_sq))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hpsi_sq))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp htheta_sq))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp heta_sq))

private lemma congr4 {α β γ δ ε : Type*} (f : α → β → γ → δ → ε)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} {d₁ d₂ : δ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    f a₁ b₁ c₁ d₁ = f a₂ b₂ c₂ d₂ := by
  subst ha hb hc hd; rfl

private theorem energyInner_add_left (P : PorousMedium) (K : MemoryKernel)
    (U V W : EnergySpace P K) :
    energyInner P K (U + V) W = energyInner P K U W + energyInner P K V W :=
  (energyInner_eq_quadForm P K (U + V) W).trans
    ((congr4
      (fun a b c d ↦ energyQuadForm P (U.v + V.v) a b c d (U.theta + V.theta) (U.eta + V.eta)
        W.v (DirichletH1.gradientL W.u) (H1ZeroMean.valueL W.phi)
        (H1ZeroMean.gradientL W.phi) (L2ZeroMean.toL2L W.psi) W.theta W.eta)
      (map_add DirichletH1.gradientL U.u V.u) (map_add H1ZeroMean.valueL U.phi V.phi)
      (map_add H1ZeroMean.gradientL U.phi V.phi) (map_add L2ZeroMean.toL2L U.psi V.psi)).trans
      ((energyQuadForm_add_left P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
        (congrArg₂ (· + ·) (energyInner_eq_quadForm P K U W).symm
          (energyInner_eq_quadForm P K V W).symm)))

private theorem energyInner_smul_left (P : PorousMedium) (K : MemoryKernel)
    (U V : EnergySpace P K) (r : ℝ) :
    energyInner P K (r • U) V = r * energyInner P K U V :=
  (energyInner_eq_quadForm P K (r • U) V).trans
    ((congr4
      (fun a b c d ↦ energyQuadForm P (r • U.v) a b c d (r • U.theta) (r • U.eta)
        V.v (DirichletH1.gradientL V.u) (H1ZeroMean.valueL V.phi)
        (H1ZeroMean.gradientL V.phi) (L2ZeroMean.toL2L V.psi) V.theta V.eta)
      (map_smul DirichletH1.gradientL r U.u) (map_smul H1ZeroMean.valueL r U.phi)
      (map_smul H1ZeroMean.gradientL r U.phi) (map_smul L2ZeroMean.toL2L r U.psi)).trans
      ((energyQuadForm_smul_left P r _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
        (congrArg (r * ·) (energyInner_eq_quadForm P K U V).symm)))

/-- Inner product core on `EnergySpace P K` equipping $\mathcal{H}$ with the constitutive
thermo-poro-elastic inner product (`\eqref{5}`). -/
abbrev innerCore (P : PorousMedium) (K : MemoryKernel) :
    InnerProductSpace.Core ℝ (EnergySpace P K) where
  inner := energyInner P K
  conj_inner_symm U V := by simp only [conj_trivial]; exact energyInner_symm P K U V
  re_inner_nonneg U := by simp only [RCLike.re_to_real]; exact energyInner_nonneg P K U
  definite U hU := by exact energyInner_definite P K U hU
  add_left U V W := by exact energyInner_add_left P K U V W
  smul_left U V r := by simp only [conj_trivial]; exact energyInner_smul_left P K U V r

/-- Normed additive commutative group structure on `EnergySpace P K`. -/
instance instNormedAddCommGroup (P : PorousMedium) (K : MemoryKernel) :
    NormedAddCommGroup (EnergySpace P K) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore P K)

/-- Real Hilbert inner product space structure on `EnergySpace P K`. -/
instance instInnerProductSpace (P : PorousMedium) (K : MemoryKernel) :
    InnerProductSpace ℝ (EnergySpace P K) :=
  fast_instance% InnerProductSpace.ofCore (innerCore P K).toCore

section InnerAndBounds

variable {P : PorousMedium} {K : MemoryKernel}

/-- Explicit constitutive inner product formula on $\mathcal{H}$ (`EnergySpace P K`, `\eqref{5}`).
-/
theorem inner_eq (U V : EnergySpace P K) :
    ⟪U, V⟫_ℝ =
      P.ρ * ⟪U.v, V.v⟫_ℝ +
        P.μ * ⟪DirichletH1.gradientL U.u, DirichletH1.gradientL V.u⟫_ℝ +
        P.ξ * ⟪H1ZeroMean.valueL U.phi, H1ZeroMean.valueL V.phi⟫_ℝ +
        P.α * ⟪H1ZeroMean.gradientL U.phi, H1ZeroMean.gradientL V.phi⟫_ℝ +
        P.J * ⟪(U.psi : L2ZeroPi), (V.psi : L2ZeroPi)⟫_ℝ +
        P.b * ⟪H1ZeroMean.valueL U.phi, DirichletH1.gradientL V.u⟫_ℝ +
        P.b * ⟪DirichletH1.gradientL U.u, H1ZeroMean.valueL V.phi⟫_ℝ +
        P.c * ⟪U.theta, V.theta⟫_ℝ +
        ⟪U.eta, V.eta⟫_ℝ := by
  rfl

/-- Explicit squared norm formula on $\mathcal{H}$ (`EnergySpace P K`):
$\|U\|_{\mathcal{H}}^2 = \mu \|u_x\|^2 + \xi \|\phi\|^2 + 2 b \langle \phi, u_x \rangle +
\rho \|v\|^2 + \alpha \|\phi_x\|^2 + J \|\psi\|^2 + c \|\theta\|^2 + \|\eta\|_{\mathcal{V}}^2$. -/
theorem norm_sq_eq (U : EnergySpace P K) :
    ‖U‖ ^ 2 =
      P.μ * ‖DirichletH1.gradientL U.u‖ ^ 2 +
        P.ξ * ‖H1ZeroMean.valueL U.phi‖ ^ 2 +
        2 * P.b * ⟪H1ZeroMean.valueL U.phi, DirichletH1.gradientL U.u⟫_ℝ +
        P.ρ * ‖U.v‖ ^ 2 +
        P.α * ‖H1ZeroMean.gradientL U.phi‖ ^ 2 +
        P.J * ‖(U.psi : L2ZeroPi)‖ ^ 2 +
        P.c * ‖U.theta‖ ^ 2 +
        ‖U.eta‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq U]
  change energyInner P K U U = _
  rw [energyInner_self, L2ZeroMean.toL2L_apply]

private theorem norm_sq_ge_pieces (U : EnergySpace P K) :
    (P.μ * ‖DirichletH1.gradientL U.u‖ ^ 2 +
        P.ξ * ‖H1ZeroMean.valueL U.phi‖ ^ 2 +
        2 * P.b * ⟪H1ZeroMean.valueL U.phi, DirichletH1.gradientL U.u⟫_ℝ ≤
          ‖U‖ ^ 2) ∧
      P.ρ * ‖U.v‖ ^ 2 ≤ ‖U‖ ^ 2 ∧
      P.α * ‖H1ZeroMean.gradientL U.phi‖ ^ 2 ≤ ‖U‖ ^ 2 ∧
      P.J * ‖U.psi‖ ^ 2 ≤ ‖U‖ ^ 2 ∧
      P.c * ‖U.theta‖ ^ 2 ≤ ‖U‖ ^ 2 ∧
      ‖U.eta‖ ^ 2 ≤ ‖U‖ ^ 2 := by
  have hnorm := norm_sq_eq U
  have hcoe : ‖(U.psi : L2ZeroPi)‖ = ‖U.psi‖ := rfl
  rw [hcoe] at hnorm
  have hmech := mechanical_energy_nonneg P (DirichletH1.gradientL U.u) (H1ZeroMean.valueL U.phi)
  have hρ := mul_nonneg P.hρ.le (sq_nonneg ‖U.v‖)
  have hα := mul_nonneg P.hα.le (sq_nonneg ‖H1ZeroMean.gradientL U.phi‖)
  have hJ := mul_nonneg P.hJ.le (sq_nonneg ‖U.psi‖)
  have hc := mul_nonneg P.hc.le (sq_nonneg ‖U.theta‖)
  have hη := sq_nonneg ‖U.eta‖
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Coordinate squared-norm bound $\|v\|_{L^2}^2 \le \rho^{-1} \|U\|_{\mathcal{H}}^2$. -/
theorem norm_v_sq_le_norm_sq (U : EnergySpace P K) : ‖U.v‖ ^ 2 ≤ P.ρ⁻¹ * ‖U‖ ^ 2 :=
  (le_inv_mul_iff₀ P.hρ).2 (norm_sq_ge_pieces U).2.1

/-- Coordinate squared-norm bound
$\|u\|_{H_0^1}^2 \le (\mu - b^2/\xi)^{-1} \|U\|_{\mathcal{H}}^2$. -/
theorem norm_u_sq_le_norm_sq (U : EnergySpace P K) :
    ‖U.u‖ ^ 2 ≤ (P.μ - P.b ^ 2 / P.ξ)⁻¹ * ‖U‖ ^ 2 := by
  refine (le_inv_mul_iff₀ P.mu_sub_sq_div_xi_pos).2 ?_
  rw [DirichletH1.norm_sq_eq]
  exact le_trans (mechanical_energy_ge_ux_sq P _ _) (norm_sq_ge_pieces U).1

/-- Coordinate squared-norm bound
$\|\phi\|_{L^2}^2 \le (\xi - b^2/\mu)^{-1} \|U\|_{\mathcal{H}}^2$. -/
theorem norm_phi_value_sq_le_norm_sq (U : EnergySpace P K) :
    ‖H1ZeroMean.valueL U.phi‖ ^ 2 ≤ (P.ξ - P.b ^ 2 / P.μ)⁻¹ * ‖U‖ ^ 2 :=
  (le_inv_mul_iff₀ P.xi_sub_sq_div_mu_pos).2
    (le_trans (mechanical_energy_ge_phi_sq P _ _) (norm_sq_ge_pieces U).1)

/-- Coordinate squared-norm bound $\|\phi_x\|_{L^2}^2 \le \alpha^{-1} \|U\|_{\mathcal{H}}^2$. -/
theorem norm_phi_grad_sq_le_norm_sq (U : EnergySpace P K) :
    ‖H1ZeroMean.gradientL U.phi‖ ^ 2 ≤ P.α⁻¹ * ‖U‖ ^ 2 :=
  (le_inv_mul_iff₀ P.hα).2 (norm_sq_ge_pieces U).2.2.1

/-- Full $H^1$ squared-norm bound on the porosity component $\phi \in H_*^1(0, \pi)$. -/
theorem norm_phi_sq_le_norm_sq (U : EnergySpace P K) :
    ‖U.phi‖ ^ 2 ≤ ((P.ξ - P.b ^ 2 / P.μ)⁻¹ + P.α⁻¹) * ‖U‖ ^ 2 := by
  rw [H1ZeroMean.norm_sq_eq]
  linarith [norm_phi_value_sq_le_norm_sq U, norm_phi_grad_sq_le_norm_sq U]

/-- Coordinate squared-norm bound $\|\psi\|_{L_*^2}^2 \le J^{-1} \|U\|_{\mathcal{H}}^2$. -/
theorem norm_psi_sq_le_norm_sq (U : EnergySpace P K) : ‖U.psi‖ ^ 2 ≤ P.J⁻¹ * ‖U‖ ^ 2 :=
  (le_inv_mul_iff₀ P.hJ).2 (norm_sq_ge_pieces U).2.2.2.1

/-- Coordinate squared-norm bound $\|\theta\|_{L^2}^2 \le c^{-1} \|U\|_{\mathcal{H}}^2$. -/
theorem norm_theta_sq_le_norm_sq (U : EnergySpace P K) : ‖U.theta‖ ^ 2 ≤ P.c⁻¹ * ‖U‖ ^ 2 :=
  (le_inv_mul_iff₀ P.hc).2 (norm_sq_ge_pieces U).2.2.2.2.1

/-- Coordinate squared-norm bound $\|\eta\|_{\mathcal{V}}^2 \le \|U\|_{\mathcal{H}}^2$. -/
theorem norm_eta_sq_le_norm_sq (U : EnergySpace P K) : ‖U.eta‖ ^ 2 ≤ ‖U‖ ^ 2 :=
  (norm_sq_ge_pieces U).2.2.2.2.2

private lemma prod_norm_sq_le_add {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (x : X) (y : Y) : ‖(x, y)‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg ‖x‖]
  · rw [max_eq_left h]; linarith [sq_nonneg ‖y‖]

private theorem norm_toProd_sq_le_sum (U : EnergySpace P K) :
    ‖toProd U‖ ^ 2 ≤
      ‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + ‖U.phi‖ ^ 2 + ‖U.psi‖ ^ 2 + ‖U.theta‖ ^ 2 + ‖U.eta‖ ^ 2 := by
  have h0 : ‖toProd U‖ ^ 2 = ‖U.u‖ ^ 2 + ‖(U.v, U.phi, U.psi, U.theta, U.eta)‖ ^ 2 := by
    simpa [toProd] using WithLp.prod_norm_sq_eq_of_L2
      (WithLp.toLp 2 (U.u, (U.v, U.phi, U.psi, U.theta, U.eta)))
  linarith [prod_norm_sq_le_add U.v (U.phi, U.psi, U.theta, U.eta),
    prod_norm_sq_le_add U.phi (U.psi, U.theta, U.eta),
    prod_norm_sq_le_add U.psi (U.theta, U.eta), prod_norm_sq_le_add U.theta U.eta]

private theorem sum_sq_le_six_mul_norm_prod_sq (W : EnergyProd K) :
    let U : EnergySpace P K := ofProd W
    ‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + ‖U.phi‖ ^ 2 + ‖U.psi‖ ^ 2 + ‖U.theta‖ ^ 2 + ‖U.eta‖ ^ 2 ≤
      6 * ‖W‖ ^ 2 := by
  intro U
  let r1 := WithLp.snd W
  have hu : ‖U.u‖ ≤ ‖W‖ := WithLp.norm_fst_le _ W
  have hr1 : ‖r1‖ ≤ ‖W‖ := WithLp.norm_snd_le _ W
  have hv : ‖U.v‖ ≤ ‖W‖ := (norm_fst_le r1).trans hr1
  have hr2 : ‖r1.2‖ ≤ ‖W‖ := (norm_snd_le r1).trans hr1
  have hphi : ‖U.phi‖ ≤ ‖W‖ := (norm_fst_le r1.2).trans hr2
  have hr3 : ‖r1.2.2‖ ≤ ‖W‖ := (norm_snd_le r1.2).trans hr2
  have hpsi : ‖U.psi‖ ≤ ‖W‖ := (norm_fst_le r1.2.2).trans hr3
  have hr4 : ‖r1.2.2.2‖ ≤ ‖W‖ := (norm_snd_le r1.2.2).trans hr3
  have htheta : ‖U.theta‖ ≤ ‖W‖ := (norm_fst_le r1.2.2.2).trans hr4
  have heta : ‖U.eta‖ ≤ ‖W‖ := (norm_snd_le r1.2.2.2).trans hr4
  linarith [pow_le_pow_left₀ (norm_nonneg _) hu 2, pow_le_pow_left₀ (norm_nonneg _) hv 2,
    pow_le_pow_left₀ (norm_nonneg _) hphi 2, pow_le_pow_left₀ (norm_nonneg _) hpsi 2,
    pow_le_pow_left₀ (norm_nonneg _) htheta 2, pow_le_pow_left₀ (norm_nonneg _) heta 2]

private def toProdBoundConst (P : PorousMedium) : ℝ :=
  (P.μ - P.b ^ 2 / P.ξ)⁻¹ + P.ρ⁻¹ + ((P.ξ - P.b ^ 2 / P.μ)⁻¹ + P.α⁻¹) + P.J⁻¹ + P.c⁻¹ + 1

private theorem norm_toProd_sq_le (U : EnergySpace P K) :
    ‖toProd U‖ ^ 2 ≤ toProdBoundConst P * ‖U‖ ^ 2 := by
  unfold toProdBoundConst
  linarith [norm_toProd_sq_le_sum U, norm_u_sq_le_norm_sq U, norm_v_sq_le_norm_sq U,
    norm_phi_sq_le_norm_sq U, norm_psi_sq_le_norm_sq U, norm_theta_sq_le_norm_sq U,
    norm_eta_sq_le_norm_sq U]

private def ofProdBoundConst (P : PorousMedium) : ℝ :=
  6 * (P.mechUpperConst + P.ρ + P.α + P.J + P.c + 1)

private theorem norm_ofProd_sq_le (W : EnergyProd K) :
    ‖ofProd (P := P) W‖ ^ 2 ≤ ofProdBoundConst P * ‖W‖ ^ 2 := by
  let U : EnergySpace P K := ofProd W
  change ‖U‖ ^ 2 ≤ ofProdBoundConst P * ‖W‖ ^ 2
  have hnorm := norm_sq_eq U
  have hmech := mechanical_energy_upper_bound P (DirichletH1.gradientL U.u)
    (H1ZeroMean.valueL U.phi)
  have hux : ‖DirichletH1.gradientL U.u‖ ^ 2 = ‖U.u‖ ^ 2 := (DirichletH1.norm_sq_eq U.u).symm
  have hphi_split := (H1ZeroMean.norm_sq_eq U.phi).symm
  have hphiv_le : ‖H1ZeroMean.valueL U.phi‖ ^ 2 ≤ ‖U.phi‖ ^ 2 := by
    linarith [sq_nonneg ‖H1ZeroMean.gradientL U.phi‖]
  have hphig_le : ‖H1ZeroMean.gradientL U.phi‖ ^ 2 ≤ ‖U.phi‖ ^ 2 := by
    linarith [sq_nonneg ‖H1ZeroMean.valueL U.phi‖]
  have hpsi_coe : ‖(U.psi : L2ZeroPi)‖ ^ 2 = ‖U.psi‖ ^ 2 := rfl
  let C : ℝ := P.mechUpperConst + P.ρ + P.α + P.J + P.c + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith [P.mechUpperConst_pos, P.hρ, P.hα, P.hJ, P.hc]
  have hm' : P.mechUpperConst * (‖DirichletH1.gradientL U.u‖ ^ 2 +
      ‖H1ZeroMean.valueL U.phi‖ ^ 2) ≤
      P.mechUpperConst * (‖U.u‖ ^ 2 + ‖U.phi‖ ^ 2) := by
    rw [hux]; exact mul_le_mul_of_nonneg_left (by linarith) P.mechUpperConst_pos.le
  have hα' := mul_le_mul_of_nonneg_left hphig_le P.hα.le
  have hsum_step : ‖U‖ ^ 2 ≤ P.mechUpperConst * (‖U.u‖ ^ 2 + ‖U.phi‖ ^ 2) +
      P.ρ * ‖U.v‖ ^ 2 + P.α * ‖U.phi‖ ^ 2 + P.J * ‖U.psi‖ ^ 2 +
      P.c * ‖U.theta‖ ^ 2 + ‖U.eta‖ ^ 2 := by
    rw [hpsi_coe] at hnorm; linarith
  have hU_le_sum : ‖U‖ ^ 2 ≤
      C * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + ‖U.phi‖ ^ 2 + ‖U.psi‖ ^ 2 + ‖U.theta‖ ^ 2 + ‖U.eta‖ ^ 2) := by
    have hc1 : P.mechUpperConst ≤ C := by dsimp [C]; linarith [P.hρ, P.hα, P.hJ, P.hc]
    have hc2 : P.ρ ≤ C := by dsimp [C]; linarith [P.mechUpperConst_pos, P.hα, P.hJ, P.hc]
    have hc3 : P.mechUpperConst + P.α ≤ C := by dsimp [C]; linarith [P.hρ, P.hJ, P.hc]
    have hc4 : P.J ≤ C := by dsimp [C]; linarith [P.mechUpperConst_pos, P.hρ, P.hα, P.hc]
    have hc5 : P.c ≤ C := by dsimp [C]; linarith [P.mechUpperConst_pos, P.hρ, P.hα, P.hJ]
    have hc6 : (1 : ℝ) ≤ C := by
      dsimp [C]; linarith [P.mechUpperConst_pos, P.hρ, P.hα, P.hJ, P.hc]
    linarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖U.u‖),
      mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖U.v‖),
      mul_le_mul_of_nonneg_right hc3 (sq_nonneg ‖U.phi‖),
      mul_le_mul_of_nonneg_right hc4 (sq_nonneg ‖U.psi‖),
      mul_le_mul_of_nonneg_right hc5 (sq_nonneg ‖U.theta‖),
      mul_le_mul_of_nonneg_right hc6 (sq_nonneg ‖U.eta‖)]
  have hmul := mul_le_mul_of_nonneg_left (sum_sq_le_six_mul_norm_prod_sq (P := P) W) hC_pos.le
  unfold ofProdBoundConst
  dsimp [C] at hU_le_sum hmul
  linarith

/-- Continuous linear map from `EnergySpace P K` to the unweighted product `EnergyProd K`. -/
def toProdL : EnergySpace P K →L[ℝ] EnergyProd K :=
  LinearMap.mkContinuous { toFun := toProd, map_add' := toProd_add, map_smul' := toProd_smul }
    (Real.sqrt (toProdBoundConst P)) fun U ↦ by
      change ‖toProd U‖ ≤ Real.sqrt (toProdBoundConst P) * ‖U‖
      have hnn : 0 ≤ toProdBoundConst P := by
        unfold toProdBoundConst
        linarith [inv_pos.2 P.mu_sub_sq_div_xi_pos, inv_pos.2 P.hρ,
          inv_pos.2 P.xi_sub_sq_div_mu_pos, inv_pos.2 P.hα, inv_pos.2 P.hJ, inv_pos.2 P.hc]
      refine le_of_sq_le_sq_nonneg (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg U)) ?_
      rw [mul_pow, Real.sq_sqrt hnn]
      exact norm_toProd_sq_le U

/-- Continuous linear map from the unweighted product `EnergyProd K` to `EnergySpace P K`. -/
def ofProdL : EnergyProd K →L[ℝ] EnergySpace P K :=
  LinearMap.mkContinuous { toFun := ofProd, map_add' := ofProd_add, map_smul' := ofProd_smul }
    (Real.sqrt (ofProdBoundConst P)) fun W ↦ by
      change ‖ofProd (P := P) W‖ ≤ Real.sqrt (ofProdBoundConst P) * ‖W‖
      have hnn : 0 ≤ ofProdBoundConst P := by
        unfold ofProdBoundConst
        linarith [P.mechUpperConst_pos, P.hρ, P.hα, P.hJ, P.hc]
      refine le_of_sq_le_sq_nonneg (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg W)) ?_
      rw [mul_pow, Real.sq_sqrt hnn]
      exact norm_ofProd_sq_le W

@[simp] theorem toProdL_apply (U : EnergySpace P K) : toProdL U = toProd U := by rfl
@[simp] theorem ofProdL_apply (W : EnergyProd K) : ofProdL (P := P) W = ofProd W := by rfl

/-- Continuous linear equivalence between `EnergySpace P K` (coupled energy norm) and
`EnergyProd K` (`\eqref{6}`). -/
def equivProd : EnergySpace P K ≃L[ℝ] EnergyProd K :=
  ContinuousLinearEquiv.equivOfInverse toProdL ofProdL ofProd_toProd toProd_ofProd

@[simp] theorem equivProd_apply (U : EnergySpace P K) : equivProd U = toProd U := by rfl
@[simp] theorem equivProd_symm_apply (W : EnergyProd K) :
    equivProd.symm W = ofProd (P := P) W := by
  rfl

end InnerAndBounds

/-- Completeness of the energy Hilbert space `EnergySpace P K`, transferred from `EnergyProd K`
via `EnergySpace.equivProd`. -/
instance instCompleteSpace (P : PorousMedium) (K : MemoryKernel) :
    CompleteSpace (EnergySpace P K) :=
  (UniformEquiv.completeSpace_iff
    ⟨(equivProd (P := P) (K := K)).toEquiv,
      (equivProd (P := P) (K := K)).toContinuousLinearMap.uniformContinuous,
      (equivProd (P := P) (K := K)).symm.toContinuousLinearMap.uniformContinuous⟩).2
    inferInstance

section Projections

variable {P : PorousMedium} {K : MemoryKernel}

private def tail1L : EnergySpace P K →L[ℝ]
    L2ZeroPi × H1ZeroMean × L2ZeroMean × L2ZeroPi × HistorySpace K :=
  (WithLp.sndL 2 ℝ DirichletH1 _).comp toProdL
private def tail2L : EnergySpace P K →L[ℝ]
    H1ZeroMean × L2ZeroMean × L2ZeroPi × HistorySpace K :=
  (ContinuousLinearMap.snd ℝ L2ZeroPi _).comp tail1L
private def tail3L : EnergySpace P K →L[ℝ] L2ZeroMean × L2ZeroPi × HistorySpace K :=
  (ContinuousLinearMap.snd ℝ H1ZeroMean _).comp tail2L
private def tail4L : EnergySpace P K →L[ℝ] L2ZeroPi × HistorySpace K :=
  (ContinuousLinearMap.snd ℝ L2ZeroMean _).comp tail3L

/-- Continuous linear projection onto the elastic displacement $u \in H_0^1(0, \pi)$. -/
def uL : EnergySpace P K →L[ℝ] DirichletH1 := (WithLp.fstL 2 ℝ DirichletH1 _).comp toProdL
/-- Continuous linear projection onto the elastic velocity $v \in L^2(0, \pi)$. -/
def vL : EnergySpace P K →L[ℝ] L2ZeroPi := (ContinuousLinearMap.fst ℝ L2ZeroPi _).comp tail1L
/-- Continuous linear projection onto the porosity $\phi \in H_*^1(0, \pi)$. -/
def phiL : EnergySpace P K →L[ℝ] H1ZeroMean := (ContinuousLinearMap.fst ℝ H1ZeroMean _).comp tail2L
/-- Continuous linear projection onto the porosity velocity $\psi \in L_*^2(0, \pi)$. -/
def psiL : EnergySpace P K →L[ℝ] L2ZeroMean := (ContinuousLinearMap.fst ℝ L2ZeroMean _).comp tail3L
/-- Continuous linear projection onto the temperature $\theta \in L^2(0, \pi)$. -/
def thetaL : EnergySpace P K →L[ℝ] L2ZeroPi := (ContinuousLinearMap.fst ℝ L2ZeroPi _).comp tail4L
/-- Continuous linear projection onto the thermal history $\eta \in \mathcal{V}$. -/
def etaL : EnergySpace P K →L[ℝ] HistorySpace K :=
  (ContinuousLinearMap.snd ℝ L2ZeroPi _).comp tail4L

@[simp] theorem uL_apply (U : EnergySpace P K) : uL U = U.u := by rfl
@[simp] theorem vL_apply (U : EnergySpace P K) : vL U = U.v := by rfl
@[grind =] theorem phiL_apply (U : EnergySpace P K) : phiL U = U.phi := by rfl
@[simp] theorem psiL_apply (U : EnergySpace P K) : psiL U = U.psi := by rfl
@[simp] theorem thetaL_apply (U : EnergySpace P K) : thetaL U = U.theta := by rfl
@[simp] theorem etaL_apply (U : EnergySpace P K) : etaL U = U.eta := by rfl

end Projections

end Hilbert

end EnergySpace

/-! ### Section 3: Energy Functionals and Non-Degenerate Witness -/

section EnergyFunctional

variable {P : PorousMedium} {K : MemoryKernel}

/-- Normalized phase-space energy functional $E(U) = \frac{1}{2} \|U\|_{\mathcal{H}}^2$. -/
def energy (U : EnergySpace P K) : ℝ := (1 / 2 : ℝ) * ‖U‖ ^ 2

/-- Definitional formula for `energy`. -/
theorem energy_def (U : EnergySpace P K) : energy U = (1 / 2 : ℝ) * ‖U‖ ^ 2 := by
  rfl

/-- Explicit expansion of `energy U` in terms of all six phase-space components. -/
theorem energy_eq_explicit (U : EnergySpace P K) :
    energy U =
      (1 / 2 : ℝ) *
        (P.ρ * ‖U.v‖ ^ 2 + P.J * ‖(U.psi : L2ZeroPi)‖ ^ 2 +
          P.μ * ‖DirichletH1.gradientL U.u‖ ^ 2 +
          P.ξ * ‖H1ZeroMean.valueL U.phi‖ ^ 2 +
          2 * P.b * ⟪H1ZeroMean.valueL U.phi, DirichletH1.gradientL U.u⟫_ℝ +
          P.α * ‖H1ZeroMean.gradientL U.phi‖ ^ 2 +
          P.c * ‖U.theta‖ ^ 2 + ‖U.eta‖ ^ 2) := by
  rw [energy_def, EnergySpace.norm_sq_eq]
  ring

/-- Literal unnormalized-history energy functional $E_{\mathrm{paper}}(U) = E(U) +
\frac{1}{2} \|\eta\|_{\mathcal{V}}^2$ matching `\eqref{e}`. -/
def paperEnergy (U : EnergySpace P K) : ℝ := energy U + (1 / 2 : ℝ) * ‖U.eta‖ ^ 2

/-- Definitional formula for `paperEnergy`. -/
theorem paperEnergy_def (U : EnergySpace P K) :
    paperEnergy U = energy U + (1 / 2 : ℝ) * ‖U.eta‖ ^ 2 := by
  rfl

/-- Explicit expansion of `paperEnergy U` separating the $1/2$-weighted spatial energy and the
unit-weighted history norm $\|\eta\|_{\mathcal{V}}^2$. -/
theorem paperEnergy_eq_explicit (U : EnergySpace P K) :
    paperEnergy U =
      (1 / 2 : ℝ) *
        (P.ρ * ‖U.v‖ ^ 2 + P.J * ‖(U.psi : L2ZeroPi)‖ ^ 2 +
          P.μ * ‖DirichletH1.gradientL U.u‖ ^ 2 +
          P.ξ * ‖H1ZeroMean.valueL U.phi‖ ^ 2 +
          2 * P.b * ⟪H1ZeroMean.valueL U.phi, DirichletH1.gradientL U.u⟫_ℝ +
          P.α * ‖H1ZeroMean.gradientL U.phi‖ ^ 2 +
          P.c * ‖U.theta‖ ^ 2) +
        ‖U.eta‖ ^ 2 := by
  rw [paperEnergy_def, energy_eq_explicit]
  ring

/-- Nonnegativity of `energy U`. -/
theorem energy_nonneg (U : EnergySpace P K) : 0 ≤ energy U := by
  rw [energy_def]
  positivity

@[simp]
theorem energy_zero : energy (0 : EnergySpace P K) = 0 := by
  rw [energy_def, norm_zero (E := EnergySpace P K)]
  norm_num

/-- `energy U = 0` if and only if $U = 0$ in $\mathcal{H}$. -/
@[simp]
theorem energy_eq_zero_iff (U : EnergySpace P K) : energy U = 0 ↔ U = 0 := by
  rw [energy_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  exact or_iff_right (by norm_num)

/-- Strict positivity of `energy U` is equivalent to $U \neq 0$. -/
theorem energy_pos_iff (U : EnergySpace P K) : 0 < energy U ↔ U ≠ 0 := by
  constructor
  · intro h h0
    rw [h0, energy_zero] at h
    exact lt_irrefl 0 h
  · intro hne
    exact lt_of_le_of_ne (energy_nonneg U) (Ne.symm (mt (energy_eq_zero_iff U).mp hne))

/-- Lower comparison `energy U ≤ paperEnergy U`. -/
theorem energy_le_paperEnergy (U : EnergySpace P K) : energy U ≤ paperEnergy U := by
  rw [paperEnergy_def]
  linarith [sq_nonneg ‖U.eta‖]

/-- Upper comparison `paperEnergy U ≤ 2 * energy U`. -/
theorem paperEnergy_le_two_mul_energy (U : EnergySpace P K) :
    paperEnergy U ≤ 2 * energy U := by
  rw [paperEnergy_def, energy_def]
  linarith [EnergySpace.norm_eta_sq_le_norm_sq U]

/-- Nonnegativity of `paperEnergy U`. -/
theorem paperEnergy_nonneg (U : EnergySpace P K) : 0 ≤ paperEnergy U :=
  le_trans (energy_nonneg U) (energy_le_paperEnergy U)

/-- `paperEnergy U = 0` if and only if $U = 0$ in $\mathcal{H}$. -/
@[simp]
theorem paperEnergy_eq_zero_iff (U : EnergySpace P K) : paperEnergy U = 0 ↔ U = 0 := by
  constructor
  · intro h0
    exact (energy_eq_zero_iff U).mp
      (le_antisymm ((energy_le_paperEnergy U).trans_eq h0) (energy_nonneg U))
  · rintro rfl
    simp [paperEnergy_def]

end EnergyFunctional

private lemma lp_zero_on_Ioo_pi_contradiction {f : L2ZeroPi} {g : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hb_le : b ≤ Real.pi)
    (hfg : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] g)
    (hg_pos : ∀ x ∈ Ioo 0 b, 0 < g x) (hf0 : f = 0) : False := by
  have h0ae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] (0 : ℝ → ℝ) := by
    rw [hf0]
    exact Lp.coeFn_zero ℝ 2 _
  have hsub : g =ᵐ[volume.restrict (Ioo 0 b)] (0 : ℝ → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb_le) (hfg.symm.trans h0ae)
  have hne : (ae (volume.restrict (Ioo 0 b))).NeBot :=
    ae_restrict_neBot.2 (by simp [hb])
  obtain ⟨x, hx0, hxI⟩ := (hsub.and (ae_restrict_mem measurableSet_Ioo)).exists
  simp only [Pi.zero_apply] at hx0
  linarith [hg_pos x hxI]

/-- For arbitrary constitutive parameters `P` and memory kernel `K`, there exists a phase-space
vector $U \in \mathcal{H}$ with all six components simultaneously nonzero and strictly positive
energy. -/
theorem exists_all_components_nonzero (P : PorousMedium) (K : MemoryKernel) :
    ∃ U : EnergySpace P K,
      U.u ≠ 0 ∧ U.v ≠ 0 ∧ U.phi ≠ 0 ∧ U.psi ≠ 0 ∧ U.theta ≠ 0 ∧ U.eta ≠ 0 ∧
      0 < energy U := by
  obtain ⟨Usin, _, _, hUsin_val, _, hUsin_w1p0, _, _⟩ :=
    IntervalSobolev.exists_dirichlet_sin_Ioo_pi
  obtain ⟨Φcos, gcos, _, hΦcos_val, hgcos_ae, hgcos_mem, hΦcos_mem, _, _, _⟩ :=
    IntervalSobolev.exists_neumann_cos_Ioo_pi
  let u1 : H1ZeroPi := Wkp.lowerOrder 1 Usin
  have hu1_val : (W1p.value u1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] Real.sin := by
    simpa only [u1, Wkp.value_lowerOrder_one] using hUsin_val
  let u₀ : DirichletH1 := ⟨⟨u1, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hUsin_w1p0⟩⟩
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hv0 : DirichletH1.valueL u₀ = 0 := by rw [h0, map_zero]
    rw [DirichletH1.valueL_apply] at hv0
    exact lp_zero_on_Ioo_pi_contradiction Real.pi_pos le_rfl hu1_val
      (fun x hx ↦ Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) hv0
  have hgcos_ne : gcos ≠ 0 :=
    lp_zero_on_Ioo_pi_contradiction (half_pos Real.pi_pos) (by linarith [Real.pi_pos]) hgcos_ae
      (fun x hx ↦ Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  let phi1 : H1ZeroPi := Wkp.lowerOrder 1 Φcos
  have hphi1_val : (W1p.value phi1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] Real.cos := by
    simpa only [phi1, Wkp.value_lowerOrder_one] using hΦcos_val
  let phi₀ : H1ZeroMean := ⟨phi1, hΦcos_mem⟩
  have hphi₀_ne : phi₀ ≠ 0 := by
    intro h0
    have hv0 : H1ZeroMean.valueL phi₀ = 0 := by rw [h0, map_zero]
    rw [H1ZeroMean.valueL_apply] at hv0
    exact lp_zero_on_Ioo_pi_contradiction (half_pos Real.pi_pos) (by linarith [Real.pi_pos])
      hphi1_val (fun x hx ↦ Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩) hv0
  let psi₀ : L2ZeroMean := ⟨gcos, hgcos_mem⟩
  have hpsi₀_ne : psi₀ ≠ 0 := fun h0 ↦ hgcos_ne (congrArg Subtype.val h0)
  let eta₀ : HistorySpace K := historyConstL K u₀
  have heta₀_ne : eta₀ ≠ 0 := by
    intro h0
    have hsq := norm_sq_historyConstL K u₀
    change ‖eta₀‖ ^ 2 = K.gZero * ‖u₀‖ ^ 2 at hsq
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    linarith [mul_pos K.gZero_pos (sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne))]
  let U : EnergySpace P K := ⟨u₀, gcos, phi₀, psi₀, gcos, eta₀⟩
  have hU_ne : U ≠ 0 := fun h0 ↦ hu₀_ne (congrArg EnergySpace.u h0)
  exact ⟨U, hu₀_ne, hgcos_ne, hphi₀_ne, hpsi₀_ne, hgcos_ne, heta₀_ne,
    (energy_pos_iff U).mpr hU_ne⟩

/-- Explicit non-degenerate witness in the energy space associated to `stableMedium` and
`expMemoryKernel`. -/
theorem energy_nondegenerate_witness :
    ∃ U : EnergySpace stableMedium expMemoryKernel, 0 < energy U := by
  obtain ⟨U, _, _, _, _, _, _, hpos⟩ :=
    exists_all_components_nonzero stableMedium expMemoryKernel
  exact ⟨U, hpos⟩

end Papers.arxiv_2307_04697

end
