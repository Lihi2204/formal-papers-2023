module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredy M. Sobrado Suárez, Lesly D. Barbosa
   Sobrado, Gabriel L. Lacerda de Araujo, Filomena B. Rodrigues Mendes, "Stability and
   Regularity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Thermoelastic
   Effects and Intermediate Damping", arXiv:2309.04906 (v1), https://arxiv.org/abs/2309.04906.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2309_04906.DirichletPowers

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Physical Parameter Records and Hilbert Phase Spaces $\mathbb{H}_1, \mathbb{H}_2$

This module formalizes the physical parameter structures and energy phase spaces
$\mathbb{H}_1 = [\mathfrak{D}(A^{1/2}) \times \mathfrak{D}(A^0)]^4 \times \mathfrak{D}(A^{1/2})$
and $\mathbb{H}_2 = [\mathfrak{D}(A^{1/2}) \times \mathfrak{D}(A^0)]^4 \times \mathfrak{D}(A^0)$
for the two thermoelastic double-walled carbon nanotube (DWCNT) Timoshenko beam systems of
`arXiv:2309.04906v1`, endowed with their exact complex Hilbert space structures, component
projections, norm bounds, and finite sine mode density under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.04906».NanotubeCoeffs`,
  `Papers.«arxiv-2309.04906».NanotubeSystem1Coeffs`,
  `Papers.«arxiv-2309.04906».NanotubeSystem2Coeffs`
* `Papers.«arxiv-2309.04906».PhaseSpace1`, `Papers.«arxiv-2309.04906».PhaseSpace2`
* `Papers.«arxiv-2309.04906».PhaseSpace1.energyNormSq`,
  `Papers.«arxiv-2309.04906».PhaseSpace1.toPiLp`,
  `Papers.«arxiv-2309.04906».PhaseSpace1.instInnerProductSpace`,
  `Papers.«arxiv-2309.04906».PhaseSpace1.instCompleteSpace`
* `Papers.«arxiv-2309.04906».PhaseSpace2.energyNormSq`,
  `Papers.«arxiv-2309.04906».PhaseSpace2.toPiLp`,
  `Papers.«arxiv-2309.04906».PhaseSpace2.instInnerProductSpace`,
  `Papers.«arxiv-2309.04906».PhaseSpace2.instCompleteSpace`
* Component norm bounds (`norm_u_le`, `norm_psi_deriv_le`, `norm_phi_deriv_sub_psi_le`, etc.)
  and finite sine mode density (`dense_phaseSpace1_finiteModes`, `dense_phaseSpace2_finiteModes`).

## Source correspondence

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 2, lines 377–391: Hilbert phase space
  $\mathbb{H}_1$, its inner product, and energy norm `\eqref{NORM}`.
* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 3.1, lines 675–688: Hilbert phase space
  $\mathbb{H}_2$, its inner product, and energy norm `\eqref{NORM2}`.

## Formalization notes

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), lines 383, 389, 680–682, and 686:
  lines 383 and 680 print $\rho_2 \langle v_1, v_1 \rangle$ in place of
  $\rho_2 \langle v_1, v_2 \rangle$; lines 389 and 686 swap $\rho_3, \rho_4$ on $\|w\|^2$ and
  $\|s\|^2$ compared with the inner product; line 682 prints $+\rho_5 \delta \langle \theta_1,
  \theta_2 \rangle$ instead of $+\rho_5 \langle \theta_1, \theta_2 \rangle$ (which contradicts
  `\eqref{NORM2}` and breaks dissipativity of $\mathbb{B}_2$ when $\delta \ne 1$). Here
  `PhaseSpace1` and `PhaseSpace2` use the consistent positive-definite Hermitian inner products
  matching `\eqref{NORM}` (with corrected $\rho_3 \|s\|^2 + \rho_4 \|w\|^2$) and `\eqref{NORM2}`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2309_04906

/-! ### 1. Physical Parameter Structures -/

section ParameterStructures

/-- Common strictly positive physical parameters for the thermoelastic DWCNT Timoshenko beam
systems: spatial length $l > 0$, mass/rotational/thermal inertias $\rho_1, \dots, \rho_5 > 0$,
shear moduli $\kappa_1, \kappa_2 > 0$, bending stiffnesses $b_1, b_2 > 0$, van der Waals coupling
$\jmath > 0$, fractional damping coefficients $\gamma_1, \gamma_2, \gamma_3 > 0$, thermal
conductivity $K > 0$, and thermal coupling $\delta > 0$. -/
@[ext]
structure NanotubeCoeffs where
  /-- Spatial beam length $l > 0$. -/
  l : ℝ
  /-- First beam transverse inertia $\rho_1 > 0$. -/
  ρ₁ : ℝ
  /-- First beam rotational inertia $\rho_2 > 0$. -/
  ρ₂ : ℝ
  /-- Second beam transverse inertia $\rho_3 > 0$. -/
  ρ₃ : ℝ
  /-- Second beam rotational inertia $\rho_4 > 0$. -/
  ρ₄ : ℝ
  /-- Thermal inertia $\rho_5 > 0$. -/
  ρ₅ : ℝ
  /-- First beam shear modulus $\kappa_1 > 0$. -/
  κ₁ : ℝ
  /-- Second beam shear modulus $\kappa_2 > 0$. -/
  κ₂ : ℝ
  /-- First beam bending stiffness $b_1 > 0$. -/
  b₁ : ℝ
  /-- Second beam bending stiffness $b_2 > 0$. -/
  b₂ : ℝ
  /-- Interlayer van der Waals coefficient $\jmath > 0$. -/
  jmath : ℝ
  /-- First beam fractional damping coefficient $\gamma_1 > 0$. -/
  γ₁ : ℝ
  /-- Second beam transverse fractional damping coefficient $\gamma_2 > 0$. -/
  γ₂ : ℝ
  /-- Second beam rotational fractional damping coefficient $\gamma_3 > 0$. -/
  γ₃ : ℝ
  /-- Thermal conductivity $K > 0$. -/
  K : ℝ
  /-- Thermoelastic coupling $\delta > 0$. -/
  δ : ℝ
  hl : 0 < l
  hρ₁ : 0 < ρ₁
  hρ₂ : 0 < ρ₂
  hρ₃ : 0 < ρ₃
  hρ₄ : 0 < ρ₄
  hρ₅ : 0 < ρ₅
  hκ₁ : 0 < κ₁
  hκ₂ : 0 < κ₂
  hb₁ : 0 < b₁
  hb₂ : 0 < b₂
  hjmath : 0 < jmath
  hγ₁ : 0 < γ₁
  hγ₂ : 0 < γ₂
  hγ₃ : 0 < γ₃
  hK : 0 < K
  hδ : 0 < δ

/-- Parameter record for System 01: `NanotubeCoeffs` together with thermal velocity coupling
$\beta > 0$ and fractional damping orders $(\tau_1, \tau_2, \tau_3) \in [0, 1]^3$. -/
@[ext]
structure NanotubeSystem1Coeffs extends NanotubeCoeffs where
  /-- First-system thermal velocity coupling $\beta > 0$. -/
  β : ℝ
  /-- Fractional damping order $\tau_1 \in [0, 1]$ on $\varphi_t$. -/
  τ₁ : ℝ
  /-- Fractional damping order $\tau_2 \in [0, 1]$ on $y_t$. -/
  τ₂ : ℝ
  /-- Fractional damping order $\tau_3 \in [0, 1]$ on $z_t$. -/
  τ₃ : ℝ
  hβ : 0 < β
  hτ₁ : τ₁ ∈ Set.Icc 0 1
  hτ₂ : τ₂ ∈ Set.Icc 0 1
  hτ₃ : τ₃ ∈ Set.Icc 0 1

/-- Parameter record for System 02: `NanotubeCoeffs` together with fractional damping orders
$(\beta_1, \beta_2, \beta_3) \in [0, 1]^3$. -/
@[ext]
structure NanotubeSystem2Coeffs extends NanotubeCoeffs where
  /-- Fractional damping order $\beta_1 \in [0, 1]$ on $\varphi_t$. -/
  β₁ : ℝ
  /-- Fractional damping order $\beta_2 \in [0, 1]$ on $y_t$. -/
  β₂ : ℝ
  /-- Fractional damping order $\beta_3 \in [0, 1]$ on $z_t$. -/
  β₃ : ℝ
  hβ₁ : β₁ ∈ Set.Icc 0 1
  hβ₂ : β₂ ∈ Set.Icc 0 1
  hβ₃ : β₃ ∈ Set.Icc 0 1

/-- Canonical thermal weight $\rho_5 \delta / \beta > 0$ appearing in $\mathbb{H}_1$. -/
@[expose] def NanotubeSystem1Coeffs.thermalWeight (P : NanotubeSystem1Coeffs) : ℝ :=
  P.ρ₅ * P.δ / P.β

theorem NanotubeSystem1Coeffs.thermalWeight_def (P : NanotubeSystem1Coeffs) :
    P.thermalWeight = P.ρ₅ * P.δ / P.β := rfl

theorem NanotubeSystem1Coeffs.thermalWeight_pos (P : NanotubeSystem1Coeffs) :
    0 < P.thermalWeight := by
  unfold thermalWeight
  exact div_pos (mul_pos P.hρ₅ P.hδ) P.hβ

/-- Poincaré constant bound for $H_0^1(0, l)$ packaged on `NanotubeCoeffs`. -/
theorem NanotubeCoeffs.poincare_norm_le (P : NanotubeCoeffs) (u : h1ZeroSubmodule P.l) :
    ‖(u : L2Interval P.l)‖ ≤ (P.l / Real.pi) * ‖weakDeriv P.l P.hl u‖ :=
  norm_le_poincare P.hl u

end ParameterStructures

/-! ### 2. Phase Space $\mathbb{H}_1$ as a Complete Complex Hilbert Space -/

section PhaseSpace1Section

/-- Energy phase space $\mathbb{H}_1 = [\mathfrak{D}(A^{1/2}) \times \mathfrak{D}(A^0)]^4
\times \mathfrak{D}(A^{1/2})$ for System 01, with state vector
$U = (\varphi, u, \psi, v, y, s, z, w, \theta)^T$. -/
@[ext]
structure PhaseSpace1 (P : NanotubeSystem1Coeffs) where
  /-- First beam transverse displacement $\varphi \in \mathfrak{D}(A^{1/2})$. -/
  φ : h1ZeroSubmodule P.l
  /-- First beam transverse velocity $u = \varphi_t \in \mathfrak{D}(A^0)$. -/
  u : L2Interval P.l
  /-- First beam rotation angle $\psi \in \mathfrak{D}(A^{1/2})$. -/
  ψ : h1ZeroSubmodule P.l
  /-- First beam angular velocity $v = \psi_t \in \mathfrak{D}(A^0)$. -/
  v : L2Interval P.l
  /-- Second beam transverse displacement $y \in \mathfrak{D}(A^{1/2})$. -/
  y : h1ZeroSubmodule P.l
  /-- Second beam transverse velocity $s = y_t \in \mathfrak{D}(A^0)$. -/
  s : L2Interval P.l
  /-- Second beam rotation angle $z \in \mathfrak{D}(A^{1/2})$. -/
  z : h1ZeroSubmodule P.l
  /-- Second beam angular velocity $w = z_t \in \mathfrak{D}(A^0)$. -/
  w : L2Interval P.l
  /-- Temperature $\theta \in \mathfrak{D}(A^{1/2})$. -/
  θ : h1ZeroSubmodule P.l

namespace PhaseSpace1

variable {P : NanotubeSystem1Coeffs}

instance : Zero (PhaseSpace1 P) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

instance : Add (PhaseSpace1 P) :=
  ⟨fun U V ↦ ⟨U.φ + V.φ, U.u + V.u, U.ψ + V.ψ, U.v + V.v, U.y + V.y, U.s + V.s,
    U.z + V.z, U.w + V.w, U.θ + V.θ⟩⟩

instance : Neg (PhaseSpace1 P) :=
  ⟨fun U ↦ ⟨-U.φ, -U.u, -U.ψ, -U.v, -U.y, -U.s, -U.z, -U.w, -U.θ⟩⟩

instance : Sub (PhaseSpace1 P) :=
  ⟨fun U V ↦ ⟨U.φ - V.φ, U.u - V.u, U.ψ - V.ψ, U.v - V.v, U.y - V.y, U.s - V.s,
    U.z - V.z, U.w - V.w, U.θ - V.θ⟩⟩

instance : SMul ℂ (PhaseSpace1 P) :=
  ⟨fun c U ↦ ⟨c • U.φ, c • U.u, c • U.ψ, c • U.v, c • U.y, c • U.s, c • U.z, c • U.w, c • U.θ⟩⟩

instance : SMul ℝ (PhaseSpace1 P) :=
  ⟨fun c U ↦ (c : ℂ) • U⟩

@[simp] theorem zero_φ : (0 : PhaseSpace1 P).φ = 0 := rfl
@[simp] theorem zero_u : (0 : PhaseSpace1 P).u = 0 := rfl
@[simp] theorem zero_ψ : (0 : PhaseSpace1 P).ψ = 0 := rfl
@[simp] theorem zero_v : (0 : PhaseSpace1 P).v = 0 := rfl
@[simp] theorem zero_y : (0 : PhaseSpace1 P).y = 0 := rfl
@[simp] theorem zero_s : (0 : PhaseSpace1 P).s = 0 := rfl
@[simp] theorem zero_z : (0 : PhaseSpace1 P).z = 0 := rfl
@[simp] theorem zero_w : (0 : PhaseSpace1 P).w = 0 := rfl
@[simp] theorem zero_θ : (0 : PhaseSpace1 P).θ = 0 := rfl

@[simp] theorem add_φ (U V : PhaseSpace1 P) : (U + V).φ = U.φ + V.φ := rfl
@[simp] theorem add_u (U V : PhaseSpace1 P) : (U + V).u = U.u + V.u := rfl
@[simp] theorem add_ψ (U V : PhaseSpace1 P) : (U + V).ψ = U.ψ + V.ψ := rfl
@[simp] theorem add_v (U V : PhaseSpace1 P) : (U + V).v = U.v + V.v := rfl
@[simp] theorem add_y (U V : PhaseSpace1 P) : (U + V).y = U.y + V.y := rfl
@[simp] theorem add_s (U V : PhaseSpace1 P) : (U + V).s = U.s + V.s := rfl
@[simp] theorem add_z (U V : PhaseSpace1 P) : (U + V).z = U.z + V.z := rfl
@[simp] theorem add_w (U V : PhaseSpace1 P) : (U + V).w = U.w + V.w := rfl
@[simp] theorem add_θ (U V : PhaseSpace1 P) : (U + V).θ = U.θ + V.θ := rfl

@[simp] theorem neg_φ (U : PhaseSpace1 P) : (-U).φ = -U.φ := rfl
@[simp] theorem neg_u (U : PhaseSpace1 P) : (-U).u = -U.u := rfl
@[simp] theorem neg_ψ (U : PhaseSpace1 P) : (-U).ψ = -U.ψ := rfl
@[simp] theorem neg_v (U : PhaseSpace1 P) : (-U).v = -U.v := rfl
@[simp] theorem neg_y (U : PhaseSpace1 P) : (-U).y = -U.y := rfl
@[simp] theorem neg_s (U : PhaseSpace1 P) : (-U).s = -U.s := rfl
@[simp] theorem neg_z (U : PhaseSpace1 P) : (-U).z = -U.z := rfl
@[simp] theorem neg_w (U : PhaseSpace1 P) : (-U).w = -U.w := rfl
@[simp] theorem neg_θ (U : PhaseSpace1 P) : (-U).θ = -U.θ := rfl

@[simp] theorem sub_φ (U V : PhaseSpace1 P) : (U - V).φ = U.φ - V.φ := rfl
@[simp] theorem sub_u (U V : PhaseSpace1 P) : (U - V).u = U.u - V.u := rfl
@[simp] theorem sub_ψ (U V : PhaseSpace1 P) : (U - V).ψ = U.ψ - V.ψ := rfl
@[simp] theorem sub_v (U V : PhaseSpace1 P) : (U - V).v = U.v - V.v := rfl
@[simp] theorem sub_y (U V : PhaseSpace1 P) : (U - V).y = U.y - V.y := rfl
@[simp] theorem sub_s (U V : PhaseSpace1 P) : (U - V).s = U.s - V.s := rfl
@[simp] theorem sub_z (U V : PhaseSpace1 P) : (U - V).z = U.z - V.z := rfl
@[simp] theorem sub_w (U V : PhaseSpace1 P) : (U - V).w = U.w - V.w := rfl
@[simp] theorem sub_θ (U V : PhaseSpace1 P) : (U - V).θ = U.θ - V.θ := rfl

@[simp] theorem smul_φ (c : ℂ) (U : PhaseSpace1 P) : (c • U).φ = c • U.φ := rfl
@[simp] theorem smul_u (c : ℂ) (U : PhaseSpace1 P) : (c • U).u = c • U.u := rfl
@[simp] theorem smul_ψ (c : ℂ) (U : PhaseSpace1 P) : (c • U).ψ = c • U.ψ := rfl
@[simp] theorem smul_v (c : ℂ) (U : PhaseSpace1 P) : (c • U).v = c • U.v := rfl
@[simp] theorem smul_y (c : ℂ) (U : PhaseSpace1 P) : (c • U).y = c • U.y := rfl
@[simp] theorem smul_s (c : ℂ) (U : PhaseSpace1 P) : (c • U).s = c • U.s := rfl
@[simp] theorem smul_z (c : ℂ) (U : PhaseSpace1 P) : (c • U).z = c • U.z := rfl
@[simp] theorem smul_w (c : ℂ) (U : PhaseSpace1 P) : (c • U).w = c • U.w := rfl
@[simp] theorem smul_θ (c : ℂ) (U : PhaseSpace1 P) : (c • U).θ = c • U.θ := rfl

instance instAddCommGroup : AddCommGroup (PhaseSpace1 P) where
  add_assoc a b c := by ext : 1 <;> exact add_assoc _ _ _
  zero_add a := by ext : 1 <;> exact zero_add _
  add_zero a := by ext : 1 <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext : 1 <;> exact neg_add_cancel _
  add_comm a b := by ext : 1 <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext : 1 <;> exact sub_eq_add_neg _ _

instance instModule : Module ℂ (PhaseSpace1 P) where
  one_smul a := by ext : 1 <;> exact one_smul ℂ _
  mul_smul c d a := by ext : 1 <;> exact mul_smul c d _
  smul_zero c := by ext : 1 <;> exact smul_zero c
  smul_add c a b := by ext : 1 <;> exact smul_add c _ _
  add_smul c d a := by ext : 1 <;> exact add_smul c d _
  zero_smul a := by ext : 1 <;> exact zero_smul ℂ _

instance instModuleReal : Module ℝ (PhaseSpace1 P) :=
  Module.compHom (PhaseSpace1 P) (algebraMap ℝ ℂ)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (PhaseSpace1 P) where
  smul_assoc r c U := by
    change ((r : ℂ) * c) • U = (r : ℂ) • (c • U)
    ext : 1 <;> simp [smul_smul]

/-- Ambient weighted Hilbert space `(Fin 10) → L2Interval P.l` into which `PhaseSpace1 P` embeds
isometrically. -/
abbrev Ambient1 (P : NanotubeSystem1Coeffs) : Type :=
  PiLp 2 (fun _ : Fin 10 ↦ L2Interval P.l)

/-- Isometric linear embedding of `PhaseSpace1 P` into `Ambient1 P`, placing weighted kinetic,
bending, shear, interlayer, and thermal energy components into the 10 slots. -/
def toPiLpFun (U : PhaseSpace1 P) : Ambient1 P :=
  WithLp.equiv 2 (∀ _ : Fin 10, L2Interval P.l) |>.symm ![
    (Real.sqrt P.ρ₁ : ℂ) • U.u,
    (Real.sqrt P.ρ₂ : ℂ) • U.v,
    (Real.sqrt P.ρ₃ : ℂ) • U.s,
    (Real.sqrt P.ρ₄ : ℂ) • U.w,
    (Real.sqrt P.b₁ : ℂ) • weakDeriv P.l P.hl U.ψ,
    (Real.sqrt P.b₂ : ℂ) • weakDeriv P.l P.hl U.z,
    (Real.sqrt P.κ₁ : ℂ) • (weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)),
    (Real.sqrt P.κ₂ : ℂ) • (weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)),
    (Real.sqrt P.jmath : ℂ) • ((U.y : L2Interval P.l) - (U.φ : L2Interval P.l)),
    (Real.sqrt P.thermalWeight : ℂ) • weakDeriv P.l P.hl U.θ
  ]

/-- Linear map `PhaseSpace1 P →ₗ[ℂ] Ambient1 P` realizing the $\mathbb{H}_1$ energy inner
product. -/
def toPiLp : PhaseSpace1 P →ₗ[ℂ] Ambient1 P where
  toFun := toPiLpFun
  map_add' U V := by
    refine PiLp.ext fun i ↦ ?_
    have h4 : ∀ (k : ℂ) (a b c d : L2Interval P.l),
        k • (a + c - (b + d)) = k • (a - b) + k • (c - d) := fun k a b c d ↦ by
      simp only [smul_add, smul_sub]; abel
    fin_cases i <;>
      dsimp [toPiLpFun] <;>
      (try simp only [map_add]) <;>
      first | exact smul_add _ _ _ | exact h4 _ _ _ _ _
  map_smul' c U := by
    refine PiLp.ext fun i ↦ ?_
    have h2 : ∀ (k c : ℂ) (a b : L2Interval P.l),
        k • (c • a - c • b) = c • (k • (a - b)) := fun k c a b ↦ by
      simp only [smul_sub, smul_comm k c]
    fin_cases i <;>
      dsimp [toPiLpFun, RingHom.id_apply] <;>
      (try simp only [map_smul]) <;>
      first | exact smul_comm _ c _ | exact h2 _ c _ _

theorem toPiLp_apply (U : PhaseSpace1 P) (i : Fin 10) :
    toPiLp U i = toPiLpFun U i := by
  rfl

theorem toPiLp_injective : Function.Injective (toPiLp (P := P)) := by
  rw [injective_iff_map_eq_zero]
  intro U hU
  have hcoord : ∀ i : Fin 10, toPiLpFun U i = 0 := fun i ↦ by
    rw [← toPiLp_apply, hU]; rfl
  have hz : ∀ {c : ℝ} (hc : 0 < c) {x : L2Interval P.l},
      (Real.sqrt c : ℂ) • x = 0 → x = 0 := by
    intro c hc x hx
    have hx' := smul_eq_zero.mp hx
    rw [Complex.ofReal_eq_zero, Real.sqrt_eq_zero hc.le] at hx'
    exact hx'.resolve_left hc.ne'
  have h0 : U.u = 0 := hz P.hρ₁ (hcoord 0)
  have h1 : U.v = 0 := hz P.hρ₂ (hcoord 1)
  have h2 : U.s = 0 := hz P.hρ₃ (hcoord 2)
  have h3 : U.w = 0 := hz P.hρ₄ (hcoord 3)
  have h4 : weakDeriv P.l P.hl U.ψ = 0 := hz P.hb₁ (hcoord 4)
  have hψ0 : U.ψ = 0 := by
    have hle := norm_le_poincare P.hl U.ψ
    rw [h4, norm_zero, mul_zero] at hle
    exact Subtype.ext (norm_le_zero_iff.mp hle)
  have h5 : weakDeriv P.l P.hl U.z = 0 := hz P.hb₂ (hcoord 5)
  have hz0 : U.z = 0 := by
    have hle := norm_le_poincare P.hl U.z
    rw [h5, norm_zero, mul_zero] at hle
    exact Subtype.ext (norm_le_zero_iff.mp hle)
  have h6 : weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l) = 0 := hz P.hκ₁ (hcoord 6)
  have hφ0 : U.φ = 0 := by
    rw [hψ0, ZeroMemClass.coe_zero, sub_zero] at h6
    have hle := norm_le_poincare P.hl U.φ
    rw [h6, norm_zero, mul_zero] at hle
    exact Subtype.ext (norm_le_zero_iff.mp hle)
  have h7 : weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l) = 0 := hz P.hκ₂ (hcoord 7)
  have hy0 : U.y = 0 := by
    rw [hz0, ZeroMemClass.coe_zero, sub_zero] at h7
    have hle := norm_le_poincare P.hl U.y
    rw [h7, norm_zero, mul_zero] at hle
    exact Subtype.ext (norm_le_zero_iff.mp hle)
  have h9 : weakDeriv P.l P.hl U.θ = 0 := hz P.thermalWeight_pos (hcoord 9)
  have hθ0 : U.θ = 0 := by
    have hle := norm_le_poincare P.hl U.θ
    rw [h9, norm_zero, mul_zero] at hle
    exact Subtype.ext (norm_le_zero_iff.mp hle)
  ext : 1 <;> simp [hφ0, h0, hψ0, h1, hy0, h2, hz0, h3, hθ0]

instance instNormedAddCommGroup : NormedAddCommGroup (PhaseSpace1 P) :=
  NormedAddCommGroup.induced (PhaseSpace1 P) (Ambient1 P) toPiLp toPiLp_injective

instance instInnerProductSpace : InnerProductSpace ℂ (PhaseSpace1 P) :=
  fast_instance% InnerProductSpace.induced toPiLp

instance instNormedSpaceReal : NormedSpace ℝ (PhaseSpace1 P) :=
  NormedSpace.restrictScalars ℝ ℂ (PhaseSpace1 P)

/-- Isometric linear embedding `PhaseSpace1 P →ₗᵢ[ℂ] Ambient1 P`. -/
def toPiLpₗᵢ : PhaseSpace1 P →ₗᵢ[ℂ] Ambient1 P where
  toLinearMap := toPiLp
  norm_map' _ := rfl

@[simp]
theorem toPiLpₗᵢ_apply (U : PhaseSpace1 P) : toPiLpₗᵢ U = toPiLp U := by
  rfl

theorem norm_sq_eq (U : PhaseSpace1 P) :
    ‖U‖ ^ 2 =
      P.ρ₁ * ‖U.u‖ ^ 2 + P.ρ₂ * ‖U.v‖ ^ 2 + P.ρ₃ * ‖U.s‖ ^ 2 + P.ρ₄ * ‖U.w‖ ^ 2 +
        P.b₁ * ‖weakDeriv P.l P.hl U.ψ‖ ^ 2 + P.b₂ * ‖weakDeriv P.l P.hl U.z‖ ^ 2 +
        P.κ₁ * ‖weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)‖ ^ 2 +
        P.κ₂ * ‖weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)‖ ^ 2 +
        P.jmath * ‖(U.y : L2Interval P.l) - (U.φ : L2Interval P.l)‖ ^ 2 +
        P.thermalWeight * ‖weakDeriv P.l P.hl U.θ‖ ^ 2 := by
  change ‖toPiLp U‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [toPiLp_apply, toPiLpFun]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero,
    WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt P.hρ₁.le, Real.sq_sqrt P.hρ₂.le, Real.sq_sqrt P.hρ₃.le, Real.sq_sqrt P.hρ₄.le,
    Real.sq_sqrt P.hb₁.le, Real.sq_sqrt P.hb₂.le, Real.sq_sqrt P.hκ₁.le, Real.sq_sqrt P.hκ₂.le,
    Real.sq_sqrt P.hjmath.le, Real.sq_sqrt P.thermalWeight_pos.le]
  ring

theorem inner_eq (U₁ U₂ : PhaseSpace1 P) :
    ⟪U₁, U₂⟫_ℂ =
      (P.ρ₁ : ℂ) * ⟪U₁.u, U₂.u⟫_ℂ + (P.ρ₂ : ℂ) * ⟪U₁.v, U₂.v⟫_ℂ +
        (P.ρ₃ : ℂ) * ⟪U₁.s, U₂.s⟫_ℂ + (P.ρ₄ : ℂ) * ⟪U₁.w, U₂.w⟫_ℂ +
        (P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl U₁.ψ, weakDeriv P.l P.hl U₂.ψ⟫_ℂ +
        (P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl U₁.z, weakDeriv P.l P.hl U₂.z⟫_ℂ +
        (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U₁.φ - (U₁.ψ : L2Interval P.l),
          weakDeriv P.l P.hl U₂.φ - (U₂.ψ : L2Interval P.l)⟫_ℂ +
        (P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U₁.y - (U₁.z : L2Interval P.l),
          weakDeriv P.l P.hl U₂.y - (U₂.z : L2Interval P.l)⟫_ℂ +
        (P.jmath : ℂ) * ⟪(U₁.y : L2Interval P.l) - (U₁.φ : L2Interval P.l),
          (U₂.y : L2Interval P.l) - (U₂.φ : L2Interval P.l)⟫_ℂ +
        (P.thermalWeight : ℂ) * ⟪weakDeriv P.l P.hl U₁.θ, weakDeriv P.l P.hl U₂.θ⟫_ℂ := by
  change ⟪toPiLp U₁, toPiLp U₂⟫_ℂ = _
  rw [PiLp.inner_apply]
  simp_rw [toPiLp_apply, toPiLpFun]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero,
    WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt P.hρ₁.le, Real.mul_self_sqrt P.hρ₂.le, Real.mul_self_sqrt P.hρ₃.le,
    Real.mul_self_sqrt P.hρ₄.le, Real.mul_self_sqrt P.hb₁.le, Real.mul_self_sqrt P.hb₂.le,
    Real.mul_self_sqrt P.hκ₁.le, Real.mul_self_sqrt P.hκ₂.le, Real.mul_self_sqrt P.hjmath.le,
    Real.mul_self_sqrt P.thermalWeight_pos.le]
  ring

private lemma closed_range_toPiLp :
    IsClosed (Set.range (toPiLp (P := P))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f y hf hy_lim
  choose U hU using hf
  have hU_lim : Tendsto (fun n ↦ toPiLp (U n)) atTop (𝓝 y) :=
    hy_lim.congr fun n ↦ (hU n).symm
  have hcomp_lim : ∀ i : Fin 10,
      Tendsto (fun n ↦ toPiLp (U n) i) atTop (𝓝 (y i)) := fun i ↦
    (PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin 10 ↦ L2Interval P.l) i).continuousAt.tendsto.comp
      hU_lim
  have hlim_smul : ∀ {r : ℝ} (hr : 0 < r) (i : Fin 10),
      ∀ {g : ℕ → L2Interval P.l}, (∀ n, toPiLp (U n) i = (Real.sqrt r : ℂ) • g n) →
        ∃ l : L2Interval P.l, Tendsto g atTop (𝓝 l) := by
    intro r hr i g hg
    refine ⟨(Real.sqrt r : ℂ)⁻¹ • y i, ?_⟩
    have hsm := (tendsto_const_nhds (x := (Real.sqrt r : ℂ)⁻¹)).smul (hcomp_lim i)
    refine hsm.congr fun n ↦ ?_
    rw [hg n, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr)),
      one_smul]
  have hlim_u : ∃ u : L2Interval P.l, Tendsto (fun n ↦ (U n).u) atTop (𝓝 u) :=
    hlim_smul P.hρ₁ 0 fun _ ↦ rfl
  have hlim_v : ∃ v : L2Interval P.l, Tendsto (fun n ↦ (U n).v) atTop (𝓝 v) :=
    hlim_smul P.hρ₂ 1 fun _ ↦ rfl
  have hlim_s : ∃ s : L2Interval P.l, Tendsto (fun n ↦ (U n).s) atTop (𝓝 s) :=
    hlim_smul P.hρ₃ 2 fun _ ↦ rfl
  have hlim_w : ∃ w : L2Interval P.l, Tendsto (fun n ↦ (U n).w) atTop (𝓝 w) :=
    hlim_smul P.hρ₄ 3 fun _ ↦ rfl
  have hlim_dψ : ∃ dψ : L2Interval P.l,
      Tendsto (fun n ↦ weakDeriv P.l P.hl (U n).ψ) atTop (𝓝 dψ) :=
    hlim_smul P.hb₁ 4 fun _ ↦ rfl
  have hlim_dz : ∃ dz : L2Interval P.l,
      Tendsto (fun n ↦ weakDeriv P.l P.hl (U n).z) atTop (𝓝 dz) :=
    hlim_smul P.hb₂ 5 fun _ ↦ rfl
  have hlim_dφψ : ∃ dφψ : L2Interval P.l,
      Tendsto (fun n ↦ weakDeriv P.l P.hl (U n).φ - ((U n).ψ : L2Interval P.l))
        atTop (𝓝 dφψ) :=
    hlim_smul P.hκ₁ 6 fun _ ↦ rfl
  have hlim_dyz : ∃ dyz : L2Interval P.l,
      Tendsto (fun n ↦ weakDeriv P.l P.hl (U n).y - ((U n).z : L2Interval P.l))
        atTop (𝓝 dyz) :=
    hlim_smul P.hκ₂ 7 fun _ ↦ rfl
  have hlim_dθ : ∃ dθ : L2Interval P.l,
      Tendsto (fun n ↦ weakDeriv P.l P.hl (U n).θ) atTop (𝓝 dθ) :=
    hlim_smul P.thermalWeight_pos 9 fun _ ↦ rfl
  have h_h1_of_deriv : ∀ (f : ℕ → h1ZeroSubmodule P.l) (df : L2Interval P.l),
      Tendsto (fun n ↦ weakDeriv P.l P.hl (f n)) atTop (𝓝 df) →
        ∃ f₀ : h1ZeroSubmodule P.l,
          Tendsto (fun n ↦ (f n : L2Interval P.l)) atTop (𝓝 (f₀ : L2Interval P.l)) ∧
          Tendsto (fun n ↦ weakDeriv P.l P.hl (f n)) atTop (𝓝 (weakDeriv P.l P.hl f₀)) := by
    intro f df hdf
    have hc_df : CauchySeq (fun n ↦ weakDeriv P.l P.hl (f n)) := hdf.cauchySeq
    have hc_f : CauchySeq (fun n ↦ (f n : L2Interval P.l)) := by
      rw [Metric.cauchySeq_iff] at hc_df ⊢
      intro ε hε
      have hcpos : 0 < P.l / Real.pi := div_pos P.hl Real.pi_pos
      obtain ⟨N, hN⟩ := hc_df (ε / (P.l / Real.pi)) (div_pos hε hcpos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hsub := hN m hm n hn
      rw [dist_eq_norm, ← map_sub] at hsub
      rw [dist_eq_norm]
      have hpo := norm_le_poincare P.hl (f m - f n)
      calc ‖((f m - f n : h1ZeroSubmodule P.l) : L2Interval P.l)‖
          ≤ (P.l / Real.pi) * ‖weakDeriv P.l P.hl (f m - f n)‖ := hpo
        _ < (P.l / Real.pi) * (ε / (P.l / Real.pi)) := mul_lt_mul_of_pos_left hsub hcpos
        _ = ε := mul_div_cancel₀ ε hcpos.ne'
    obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hc_f
    have hcoeff : ∀ k : ℕ, Tendsto (fun n ↦ (sineBasis P.l P.hl).repr (f n : L2Interval P.l) k)
        atTop (𝓝 ((sineBasis P.l P.hl).repr f₀ k)) := fun k ↦ by
      simpa only [HilbertBasis.repr_apply_apply] using
        (tendsto_const_nhds (x := sineBasis P.l P.hl k)).inner hf₀
    have hterm_tendsto : ∀ (g : L2Interval P.l) (k : ℕ),
        Tendsto (fun n ↦ dirichletEigval P.l k *
            ‖(sineBasis P.l P.hl).repr ((f n : L2Interval P.l) - g) k‖ ^ 2)
          atTop (𝓝 (dirichletEigval P.l k * ‖(sineBasis P.l P.hl).repr (f₀ - g) k‖ ^ 2)) := by
      intro g k
      have hsub : Tendsto (fun n ↦ (sineBasis P.l P.hl).repr ((f n : L2Interval P.l) - g) k)
          atTop (𝓝 ((sineBasis P.l P.hl).repr (f₀ - g) k)) := by
        simpa only [map_sub, lp.coeFn_sub, Pi.sub_apply] using (hcoeff k).sub tendsto_const_nhds
      exact tendsto_const_nhds.mul (hsub.norm.pow 2)
    have hsum_range : ∀ (M : ℕ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ),
        (∀ k, Tendsto (fun n ↦ a n k) atTop (𝓝 (b k))) →
          Tendsto (fun n ↦ ∑ k ∈ Finset.range M, a n k) atTop
            (𝓝 (∑ k ∈ Finset.range M, b k)) := fun M a b hab ↦ by
      induction M with
      | zero => simp
      | succ M ih => simpa only [Finset.sum_range_succ] using ih.add (hab M)
    have hrange_bound : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, dirichletEigval P.l k * ‖(sineBasis P.l P.hl).repr f₀ k‖ ^ 2 ≤
          ‖df‖ ^ 2 := by
      intro M
      have hlim_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range M, dirichletEigval P.l k *
          ‖(sineBasis P.l P.hl).repr (f n : L2Interval P.l) k‖ ^ 2) atTop
          (𝓝 (∑ k ∈ Finset.range M, dirichletEigval P.l k *
            ‖(sineBasis P.l P.hl).repr f₀ k‖ ^ 2)) :=
        hsum_range M _ _ fun k ↦ by simpa only [sub_zero] using hterm_tendsto 0 k
      have hle_n : ∀ n : ℕ, ∑ k ∈ Finset.range M, dirichletEigval P.l k *
          ‖(sineBasis P.l P.hl).repr (f n : L2Interval P.l) k‖ ^ 2 ≤
          ‖weakDeriv P.l P.hl (f n)‖ ^ 2 := fun n ↦ by
        rw [norm_weakDeriv_sq_eq_tsum P.hl (f n)]
        exact ((mem_h1ZeroSubmodule_iff_summable P.hl (f n).1).mp (f n).2).sum_le_tsum
          (Finset.range M) fun k _ ↦
            mul_nonneg (dirichletEigval_pos P.hl k).le (sq_nonneg _)
      exact le_of_tendsto_of_tendsto hlim_sum (hdf.norm.pow 2) (Eventually.of_forall hle_n)
    have hf₀_mem : f₀ ∈ h1ZeroSubmodule P.l := by
      rw [mem_h1ZeroSubmodule_iff_summable P.hl f₀]
      exact summable_of_sum_range_le
        (fun k ↦ mul_nonneg (dirichletEigval_pos P.hl k).le (sq_nonneg _)) hrange_bound
    let f₀' : h1ZeroSubmodule P.l := ⟨f₀, hf₀_mem⟩
    refine ⟨f₀', hf₀, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖weakDeriv P.l P.hl (f n) - weakDeriv P.l P.hl f₀'‖ ≤
        ‖df - weakDeriv P.l P.hl (f n)‖ := by
      intro n
      have hsq : ‖weakDeriv P.l P.hl (f n) - weakDeriv P.l P.hl f₀'‖ ^ 2 ≤
          ‖df - weakDeriv P.l P.hl (f n)‖ ^ 2 := by
        rw [← norm_neg (weakDeriv P.l P.hl (f n) - weakDeriv P.l P.hl f₀'), neg_sub,
          ← map_sub, norm_weakDeriv_sq_eq_tsum P.hl (f₀' - f n)]
        have hrange_diff : ∀ M : ℕ, ∑ k ∈ Finset.range M, dirichletEigval P.l k *
            ‖(sineBasis P.l P.hl).repr
              ((f₀' - f n : h1ZeroSubmodule P.l) : L2Interval P.l) k‖ ^ 2 ≤
            ‖df - weakDeriv P.l P.hl (f n)‖ ^ 2 := by
          intro M
          have hlim_sum : Tendsto (fun m ↦ ∑ k ∈ Finset.range M, dirichletEigval P.l k *
              ‖(sineBasis P.l P.hl).repr
                ((f m : L2Interval P.l) - (f n : L2Interval P.l)) k‖ ^ 2)
              atTop (𝓝 (∑ k ∈ Finset.range M, dirichletEigval P.l k *
                ‖(sineBasis P.l P.hl).repr
                  ((f₀' - f n : h1ZeroSubmodule P.l) : L2Interval P.l) k‖ ^ 2)) :=
            hsum_range M _ _ fun k ↦ by
              simpa only [Submodule.coe_sub] using hterm_tendsto (f n : L2Interval P.l) k
          have hlim_rhs : Tendsto (fun m ↦
              ‖weakDeriv P.l P.hl (f m) - weakDeriv P.l P.hl (f n)‖ ^ 2)
              atTop (𝓝 (‖df - weakDeriv P.l P.hl (f n)‖ ^ 2)) :=
            ((hdf.sub tendsto_const_nhds).norm).pow 2
          have hle_m : ∀ m : ℕ, ∑ k ∈ Finset.range M, dirichletEigval P.l k *
              ‖(sineBasis P.l P.hl).repr
                ((f m : L2Interval P.l) - (f n : L2Interval P.l)) k‖ ^ 2 ≤
              ‖weakDeriv P.l P.hl (f m) - weakDeriv P.l P.hl (f n)‖ ^ 2 := fun m ↦ by
            rw [← map_sub, norm_weakDeriv_sq_eq_tsum P.hl (f m - f n)]
            exact ((mem_h1ZeroSubmodule_iff_summable P.hl (f m - f n).1).mp
              (f m - f n).2).sum_le_tsum (Finset.range M) fun k _ ↦
                mul_nonneg (dirichletEigval_pos P.hl k).le (sq_nonneg _)
          exact le_of_tendsto_of_tendsto hlim_sum hlim_rhs (Eventually.of_forall hle_m)
        have hsum_diff := (mem_h1ZeroSubmodule_iff_summable P.hl (f₀' - f n).1).mp (f₀' - f n).2
        exact le_of_tendsto hsum_diff.hasSum.tendsto_sum_nat (Eventually.of_forall hrange_diff)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hzero : Tendsto (fun n ↦ ‖df - weakDeriv P.l P.hl (f n)‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hdf
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hzero
  obtain ⟨u₀, hu₀⟩ := hlim_u
  obtain ⟨v₀, hv₀⟩ := hlim_v
  obtain ⟨s₀, hs₀⟩ := hlim_s
  obtain ⟨w₀, hw₀⟩ := hlim_w
  obtain ⟨dψ, hdψ⟩ := hlim_dψ
  obtain ⟨dz, hdz⟩ := hlim_dz
  obtain ⟨dφψ, hdφψ⟩ := hlim_dφψ
  obtain ⟨dyz, hdyz⟩ := hlim_dyz
  obtain ⟨dθ, hdθ⟩ := hlim_dθ
  obtain ⟨ψ₀, hψ₀, hdψ₀⟩ := h_h1_of_deriv (fun n ↦ (U n).ψ) dψ hdψ
  obtain ⟨z₀, hz₀, hdz₀⟩ := h_h1_of_deriv (fun n ↦ (U n).z) dz hdz
  obtain ⟨θ₀, hθ₀, hdθ₀⟩ := h_h1_of_deriv (fun n ↦ (U n).θ) dθ hdθ
  have hdφ_lim : Tendsto (fun n ↦ weakDeriv P.l P.hl (U n).φ) atTop
      (𝓝 (dφψ + (ψ₀ : L2Interval P.l))) :=
    (hdφψ.add hψ₀).congr fun n ↦ by simp only [sub_add_cancel]
  have hdy_lim : Tendsto (fun n ↦ weakDeriv P.l P.hl (U n).y) atTop
      (𝓝 (dyz + (z₀ : L2Interval P.l))) :=
    (hdyz.add hz₀).congr fun n ↦ by simp only [sub_add_cancel]
  obtain ⟨φ₀, hφ₀, hdφ₀⟩ := h_h1_of_deriv (fun n ↦ (U n).φ) _ hdφ_lim
  obtain ⟨y₀, hy₀, hdy₀⟩ := h_h1_of_deriv (fun n ↦ (U n).y) _ hdy_lim
  let U₀ : PhaseSpace1 P := ⟨φ₀, u₀, ψ₀, v₀, y₀, s₀, z₀, w₀, θ₀⟩
  have hU_lim' : Tendsto (fun n ↦ toPiLp (U n)) atTop (𝓝 (toPiLp U₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : Tendsto (fun n ↦ ‖toPiLp (U n) - toPiLp U₀‖ ^ 2) atTop (𝓝 0) := by
      have ht0 : ∀ {X : Type} [NormedAddCommGroup X] {f : ℕ → X} {a : X} (c : ℝ),
          Tendsto f atTop (𝓝 a) → Tendsto (fun n ↦ c * ‖f n - a‖ ^ 2) atTop (𝓝 0) := by
        intro X _ f a c hf
        have h1 : Tendsto (fun n ↦ ‖f n - a‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hf
        simpa using tendsto_const_nhds.mul (h1.pow 2)
      have h0 := ht0 P.ρ₁ hu₀
      have h1 := ht0 P.ρ₂ hv₀
      have h2 := ht0 P.ρ₃ hs₀
      have h3 := ht0 P.ρ₄ hw₀
      have h4 := ht0 P.b₁ hdψ₀
      have h5 := ht0 P.b₂ hdz₀
      have h6 := ht0 P.κ₁ (hdφ₀.sub hψ₀)
      have h7 := ht0 P.κ₂ (hdy₀.sub hz₀)
      have h8 := ht0 P.jmath (hy₀.sub hφ₀)
      have h9 := ht0 P.thermalWeight hdθ₀
      have hsum := ((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9
      simp only [add_zero] at hsum
      refine hsum.congr fun n ↦ ?_
      have hmap : ‖toPiLp (U n) - toPiLp U₀‖ ^ 2 = ‖U n - U₀‖ ^ 2 := by
        rw [← map_sub]; rfl
      have hcomm : ∀ (a b c d : L2Interval P.l), (a - b) - (c - d) = (a - c) - (b - d) :=
        fun _ _ _ _ ↦ by abel
      rw [hmap, norm_sq_eq (U n - U₀)]
      simp only [sub_u, sub_v, sub_s, sub_w, sub_ψ, sub_z, sub_φ, sub_y, sub_θ, map_sub,
        Submodule.coe_sub]
      rw [hcomm (weakDeriv P.l P.hl (U n).φ) _ _ _,
        hcomm (weakDeriv P.l P.hl (U n).y) _ _ _,
        hcomm ((U n).y : L2Interval P.l) _ _ _]
    have hsq_r : Tendsto (fun n ↦ Real.sqrt (‖toPiLp (U n) - toPiLp U₀‖ ^ 2)) atTop
        (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq
    rw [Real.sqrt_zero] at hsq_r
    refine hsq_r.congr fun n ↦ ?_
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hy_eq : y = toPiLp U₀ := tendsto_nhds_unique hU_lim hU_lim'
  exact hy_eq ▸ ⟨U₀, rfl⟩

instance instCompleteSpace : CompleteSpace (PhaseSpace1 P) := by
  refine Metric.complete_of_cauchySeq_tendsto fun U hU ↦ ?_
  have hpi : CauchySeq (fun n ↦ toPiLp (U n)) := by
    rw [Metric.cauchySeq_iff] at hU ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hU ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hpi
  obtain ⟨U₀, rfl⟩ := closed_range_toPiLp.isSeqClosed (fun _ ↦ ⟨_, rfl⟩) hy
  refine ⟨U₀, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hy ⊢
  exact hy.congr fun n ↦ by rw [← map_sub]; rfl

/-! ### 3. Component Norm Bounds and Finite-Mode Density on $\mathbb{H}_1$ -/

private lemma norm_le_of_toPiLp_apply {c : ℝ} (hc : 0 < c) {U : PhaseSpace1 P}
    {i : Fin 10} {x : L2Interval P.l} (h : toPiLp U i = (Real.sqrt c : ℂ) • x) :
    ‖x‖ ≤ (Real.sqrt c)⁻¹ * ‖U‖ := by
  have hle : ‖toPiLp U i‖ ≤ ‖toPiLp U‖ := PiLp.norm_apply_le (toPiLp U) i
  rw [h, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hle
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc)).mpr hle

theorem norm_u_le (U : PhaseSpace1 P) : ‖U.u‖ ≤ (Real.sqrt P.ρ₁)⁻¹ * ‖U‖ :=
  norm_le_of_toPiLp_apply P.hρ₁ (i := 0) rfl

theorem norm_v_le (U : PhaseSpace1 P) : ‖U.v‖ ≤ (Real.sqrt P.ρ₂)⁻¹ * ‖U‖ :=
  norm_le_of_toPiLp_apply P.hρ₂ (i := 1) rfl

theorem norm_s_le (U : PhaseSpace1 P) : ‖U.s‖ ≤ (Real.sqrt P.ρ₃)⁻¹ * ‖U‖ :=
  norm_le_of_toPiLp_apply P.hρ₃ (i := 2) rfl

theorem norm_w_le (U : PhaseSpace1 P) : ‖U.w‖ ≤ (Real.sqrt P.ρ₄)⁻¹ * ‖U‖ :=
  norm_le_of_toPiLp_apply P.hρ₄ (i := 3) rfl

theorem norm_weakDeriv_psi_le (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.ψ‖ ≤ (Real.sqrt P.b₁)⁻¹ * ‖U‖ :=
  norm_le_of_toPiLp_apply P.hb₁ (i := 4) rfl

theorem norm_weakDeriv_z_le (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.z‖ ≤ (Real.sqrt P.b₂)⁻¹ * ‖U‖ :=
  norm_le_of_toPiLp_apply P.hb₂ (i := 5) rfl

theorem norm_weakDeriv_phi_sub_psi_le (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)‖ ≤ (Real.sqrt P.κ₁)⁻¹ * ‖U‖ :=
  norm_le_of_toPiLp_apply P.hκ₁ (i := 6) rfl

theorem norm_weakDeriv_y_sub_z_le (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)‖ ≤ (Real.sqrt P.κ₂)⁻¹ * ‖U‖ :=
  norm_le_of_toPiLp_apply P.hκ₂ (i := 7) rfl

theorem norm_y_sub_phi_le (U : PhaseSpace1 P) :
    ‖(U.y : L2Interval P.l) - (U.φ : L2Interval P.l)‖ ≤ (Real.sqrt P.jmath)⁻¹ * ‖U‖ :=
  norm_le_of_toPiLp_apply P.hjmath (i := 8) rfl

theorem norm_weakDeriv_theta_le (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.θ‖ ≤ (Real.sqrt P.thermalWeight)⁻¹ * ‖U‖ :=
  norm_le_of_toPiLp_apply P.thermalWeight_pos (i := 9) rfl

theorem norm_psi_le (U : PhaseSpace1 P) :
    ‖(U.ψ : L2Interval P.l)‖ ≤ (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹ * ‖U‖ := by
  calc ‖(U.ψ : L2Interval P.l)‖
      ≤ (P.l / Real.pi) * ‖weakDeriv P.l P.hl U.ψ‖ := norm_le_poincare P.hl U.ψ
    _ ≤ (P.l / Real.pi) * ((Real.sqrt P.b₁)⁻¹ * ‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_weakDeriv_psi_le U) (div_pos P.hl Real.pi_pos).le
    _ = (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹ * ‖U‖ := by ring

theorem norm_z_le (U : PhaseSpace1 P) :
    ‖(U.z : L2Interval P.l)‖ ≤ (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹ * ‖U‖ := by
  calc ‖(U.z : L2Interval P.l)‖
      ≤ (P.l / Real.pi) * ‖weakDeriv P.l P.hl U.z‖ := norm_le_poincare P.hl U.z
    _ ≤ (P.l / Real.pi) * ((Real.sqrt P.b₂)⁻¹ * ‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_weakDeriv_z_le U) (div_pos P.hl Real.pi_pos).le
    _ = (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹ * ‖U‖ := by ring

theorem norm_theta_le (U : PhaseSpace1 P) :
    ‖(U.θ : L2Interval P.l)‖ ≤ (P.l / Real.pi) * (Real.sqrt P.thermalWeight)⁻¹ * ‖U‖ := by
  calc ‖(U.θ : L2Interval P.l)‖
      ≤ (P.l / Real.pi) * ‖weakDeriv P.l P.hl U.θ‖ := norm_le_poincare P.hl U.θ
    _ ≤ (P.l / Real.pi) * ((Real.sqrt P.thermalWeight)⁻¹ * ‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_weakDeriv_theta_le U) (div_pos P.hl Real.pi_pos).le
    _ = (P.l / Real.pi) * (Real.sqrt P.thermalWeight)⁻¹ * ‖U‖ := by ring

theorem norm_weakDeriv_phi_le (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.φ‖ ≤
      ((Real.sqrt P.κ₁)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹) * ‖U‖ := by
  calc ‖weakDeriv P.l P.hl U.φ‖
      = ‖(weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)) + (U.ψ : L2Interval P.l)‖ := by
        abel
    _ ≤ ‖weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)‖ + ‖(U.ψ : L2Interval P.l)‖ :=
        norm_add_le _ _
    _ ≤ (Real.sqrt P.κ₁)⁻¹ * ‖U‖ + (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹ * ‖U‖ :=
        add_le_add (norm_weakDeriv_phi_sub_psi_le U) (norm_psi_le U)
    _ = ((Real.sqrt P.κ₁)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹) * ‖U‖ := by ring

theorem norm_weakDeriv_y_le (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.y‖ ≤
      ((Real.sqrt P.κ₂)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹) * ‖U‖ := by
  calc ‖weakDeriv P.l P.hl U.y‖
      = ‖(weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)) + (U.z : L2Interval P.l)‖ := by
        abel
    _ ≤ ‖weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)‖ + ‖(U.z : L2Interval P.l)‖ :=
        norm_add_le _ _
    _ ≤ (Real.sqrt P.κ₂)⁻¹ * ‖U‖ + (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹ * ‖U‖ :=
        add_le_add (norm_weakDeriv_y_sub_z_le U) (norm_z_le U)
    _ = ((Real.sqrt P.κ₂)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹) * ‖U‖ := by ring

theorem norm_phi_le (U : PhaseSpace1 P) :
    ‖(U.φ : L2Interval P.l)‖ ≤
      (P.l / Real.pi) * ((Real.sqrt P.κ₁)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹) * ‖U‖ := by
  calc ‖(U.φ : L2Interval P.l)‖
      ≤ (P.l / Real.pi) * ‖weakDeriv P.l P.hl U.φ‖ := norm_le_poincare P.hl U.φ
    _ ≤ (P.l / Real.pi) *
          (((Real.sqrt P.κ₁)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹) * ‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_weakDeriv_phi_le U) (div_pos P.hl Real.pi_pos).le
    _ = (P.l / Real.pi) * ((Real.sqrt P.κ₁)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹) *
          ‖U‖ := by
        ring

theorem norm_y_le (U : PhaseSpace1 P) :
    ‖(U.y : L2Interval P.l)‖ ≤
      (P.l / Real.pi) * ((Real.sqrt P.κ₂)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹) * ‖U‖ := by
  calc ‖(U.y : L2Interval P.l)‖
      ≤ (P.l / Real.pi) * ‖weakDeriv P.l P.hl U.y‖ := norm_le_poincare P.hl U.y
    _ ≤ (P.l / Real.pi) *
          (((Real.sqrt P.κ₂)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹) * ‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_weakDeriv_y_le U) (div_pos P.hl Real.pi_pos).le
    _ = (P.l / Real.pi) * ((Real.sqrt P.κ₂)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹) *
          ‖U‖ := by
        ring

/-- Componentwise $N$-mode Fourier sine truncation on `PhaseSpace1 P`. -/
def partialTrunc (U : PhaseSpace1 P) (N : ℕ) : PhaseSpace1 P where
  φ := ⟨partialSineSum P.l P.hl N U.φ.1,
    finiteSineModes_le_h1Zero P.l P.hl (partialSineSum_mem_finiteSineModes P.hl N U.φ.1)⟩
  u := partialSineSum P.l P.hl N U.u
  ψ := ⟨partialSineSum P.l P.hl N U.ψ.1,
    finiteSineModes_le_h1Zero P.l P.hl (partialSineSum_mem_finiteSineModes P.hl N U.ψ.1)⟩
  v := partialSineSum P.l P.hl N U.v
  y := ⟨partialSineSum P.l P.hl N U.y.1,
    finiteSineModes_le_h1Zero P.l P.hl (partialSineSum_mem_finiteSineModes P.hl N U.y.1)⟩
  s := partialSineSum P.l P.hl N U.s
  z := ⟨partialSineSum P.l P.hl N U.z.1,
    finiteSineModes_le_h1Zero P.l P.hl (partialSineSum_mem_finiteSineModes P.hl N U.z.1)⟩
  w := partialSineSum P.l P.hl N U.w
  θ := ⟨partialSineSum P.l P.hl N U.θ.1,
    finiteSineModes_le_h1Zero P.l P.hl (partialSineSum_mem_finiteSineModes P.hl N U.θ.1)⟩

theorem tendsto_partialTrunc (U : PhaseSpace1 P) :
    Tendsto (fun N ↦ U.partialTrunc N) atTop (𝓝 U) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht0 : ∀ {X : Type} [NormedAddCommGroup X] {f : ℕ → X} {a : X} (c : ℝ),
      Tendsto f atTop (𝓝 a) → Tendsto (fun n ↦ c * ‖f n - a‖ ^ 2) atTop (𝓝 0) := by
    intro X _ f a c hf
    have h1 : Tendsto (fun n ↦ ‖f n - a‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hf
    simpa using tendsto_const_nhds.mul (h1.pow 2)
  have hnorm_sq : Tendsto (fun N ↦ ‖U.partialTrunc N - U‖ ^ 2) atTop (𝓝 0) := by
    have h0 := ht0 P.ρ₁ (tendsto_partialSineSum P.hl U.u)
    have h1 := ht0 P.ρ₂ (tendsto_partialSineSum P.hl U.v)
    have h2 := ht0 P.ρ₃ (tendsto_partialSineSum P.hl U.s)
    have h3 := ht0 P.ρ₄ (tendsto_partialSineSum P.hl U.w)
    have h4 := ht0 P.b₁ (tendsto_weakDeriv_partialSineSum P.hl U.ψ)
    have h5 := ht0 P.b₂ (tendsto_weakDeriv_partialSineSum P.hl U.z)
    have h6 := ht0 P.κ₁
      ((tendsto_weakDeriv_partialSineSum P.hl U.φ).sub (tendsto_partialSineSum P.hl U.ψ.1))
    have h7 := ht0 P.κ₂
      ((tendsto_weakDeriv_partialSineSum P.hl U.y).sub (tendsto_partialSineSum P.hl U.z.1))
    have h8 := ht0 P.jmath
      ((tendsto_partialSineSum P.hl U.y.1).sub (tendsto_partialSineSum P.hl U.φ.1))
    have h9 := ht0 P.thermalWeight (tendsto_weakDeriv_partialSineSum P.hl U.θ)
    have hsum := ((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9
    simp only [add_zero] at hsum
    refine hsum.congr fun N ↦ ?_
    rw [norm_sq_eq (U.partialTrunc N - U)]
    have hcomm : ∀ (a b c d : L2Interval P.l), (a - b) - (c - d) = (a - c) - (b - d) :=
      fun _ _ _ _ ↦ by abel
    simp only [sub_u, sub_v, sub_s, sub_w, sub_ψ, sub_z, sub_φ, sub_y, sub_θ, map_sub,
      Submodule.coe_sub]
    rw [hcomm (weakDeriv P.l P.hl (U.partialTrunc N).φ) _ _ _,
      hcomm (weakDeriv P.l P.hl (U.partialTrunc N).y) _ _ _,
      hcomm ((U.partialTrunc N).y : L2Interval P.l) _ _ _]
    rfl
  have hsq_r : Tendsto (fun N ↦ Real.sqrt (‖U.partialTrunc N - U‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq
  rw [Real.sqrt_zero] at hsq_r
  exact hsq_r.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)

/-- Subtype density: finite Fourier sine truncations are dense in `PhaseSpace1 P` and have every
component in `finiteSineModes P.l P.hl`. -/
theorem dense_phaseSpace1_finiteModes :
    Dense {U : PhaseSpace1 P |
      (U.φ : L2Interval P.l) ∈ finiteSineModes P.l P.hl ∧ U.u ∈ finiteSineModes P.l P.hl ∧
      (U.ψ : L2Interval P.l) ∈ finiteSineModes P.l P.hl ∧ U.v ∈ finiteSineModes P.l P.hl ∧
      (U.y : L2Interval P.l) ∈ finiteSineModes P.l P.hl ∧ U.s ∈ finiteSineModes P.l P.hl ∧
      (U.z : L2Interval P.l) ∈ finiteSineModes P.l P.hl ∧ U.w ∈ finiteSineModes P.l P.hl ∧
      (U.θ : L2Interval P.l) ∈ finiteSineModes P.l P.hl} := by
  refine Metric.dense_iff.mpr fun U r hr ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp U.tendsto_partialTrunc r hr
  refine ⟨U.partialTrunc N, hN N le_rfl, ?_⟩
  exact ⟨partialSineSum_mem_finiteSineModes P.hl N U.φ.1,
    partialSineSum_mem_finiteSineModes P.hl N U.u,
    partialSineSum_mem_finiteSineModes P.hl N U.ψ.1,
    partialSineSum_mem_finiteSineModes P.hl N U.v,
    partialSineSum_mem_finiteSineModes P.hl N U.y.1,
    partialSineSum_mem_finiteSineModes P.hl N U.s,
    partialSineSum_mem_finiteSineModes P.hl N U.z.1,
    partialSineSum_mem_finiteSineModes P.hl N U.w,
    partialSineSum_mem_finiteSineModes P.hl N U.θ.1⟩

end PhaseSpace1

end PhaseSpace1Section

end Papers.arxiv_2309_04906
