module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v3), https://arxiv.org/abs/2310.03201v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.SpaceTimeCalculus

/-!
# Dual Variational Formulation for Continuum Mechanics and First-Order Elastostatics

This module formalizes Section 2 and Appendix B of Amit Acharya, *A Hidden Convexity in Continuum
Mechanics, with application to classical, continuous-time, rate-(in)dependent plasticity*
(`arXiv:2310.03201v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_03201.primalGovResidual`,
  `Papers.arxiv_2310_03201.IsPrimalContinuumSolution`: general first-order continuum-mechanics
  governing equations, initial conditions, and normal-flux boundary conditions.
- `Papers.arxiv_2310_03201.DualJet`, `Papers.arxiv_2310_03201.dualJetOfField`,
  `Papers.arxiv_2310_03201.dualLagrangian`, `Papers.arxiv_2310_03201.preDualFunctional`,
  `Papers.arxiv_2310_03201.dualFunctional`: dual jet, Lagrangian, and action functionals.
- `Papers.arxiv_2310_03201.deriv_dualLagrangian_along_jet`,
  `Papers.arxiv_2310_03201.dualFirstVariation_eq_eulerLagrange`,
  `Papers.arxiv_2310_03201.dualFirstVariation_eq_zero_of_primalSolution`,
  `Papers.arxiv_2310_03201.primalGov_and_initial_of_dualFirstVariation_eq_zero`: DtP chain-rule
  elimination, space-time integration by parts, soundness, and converse PDE/initial recovery.
- `Papers.arxiv_2310_03201.fderiv_dualLagrangian_shiftedPower`,
  `Papers.arxiv_2310_03201.fderiv_dualLagrangian_shiftedPower_zero_jet_eq_zero_iff`,
  `Papers.arxiv_2310_03201.dual_zero_solution_of_primalSolution`: shifted power-law consistency
  and $D = 0$ dual existence (instantiated on the 3D unit ball).
- `Papers.arxiv_2310_03201.elastostaticsPack`, `Papers.arxiv_2310_03201.elastostaticsA`,
  `Papers.arxiv_2310_03201.elastostaticsB`,
  `Papers.arxiv_2310_03201.elastostatics_firstOrder_iff`,
  `Papers.arxiv_2310_03201.elastostatics_dirichlet_flux_iff`: Appendix B compatibility and
  Dirichlet boundary flux encoding.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 2 (lines 96–204) and
  Appendix B (, lines 680–736).

## Source notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology

/-! ### 1. General first-order continuum-mechanics primal system -/

section PrimalContinuumMechanics

/-- Pointwise residual of the general first-order continuum-mechanics PDE
$\mathcal{C}_{\Gamma I} \partial_t U_I + \partial_j \mathcal{F}_{\Gamma j}(U) + G_\Gamma(U,x,t)$. -/
def primalGovResidual {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N)) (Γ : Fin NStar)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (∑ I : Fin N, C Γ I * timePartial (fun y s ↦ U y s I) x t) +
    (∑ j : Fin 3, spatialPartial j (fun y ↦ flux Γ j (U y t)) x) + G Γ (U x t) x t

theorem primalGovResidual_def {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N)) :
    primalGovResidual C flux G U = fun Γ x t ↦
      (∑ I : Fin N, C Γ I * timePartial (fun y s ↦ U y s I) x t) +
        (∑ j : Fin 3, spatialPartial j (fun y ↦ flux Γ j (U y t)) x) + G Γ (U x t) x t := by rfl

@[simp, grind =] theorem primalGovResidual_apply {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N)) (Γ : Fin NStar)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    primalGovResidual C flux G U Γ x t =
      (∑ I : Fin N, C Γ I * timePartial (fun y s ↦ U y s I) x t) +
        (∑ j : Fin 3, spatialPartial j (fun y ↦ flux Γ j (U y t)) x) + G Γ (U x t) x t := by rfl

/-- Classical solution predicate for the general first-order continuum-mechanics IBVP on
$\Omega \times (0, T)$: governing PDE, initial data on $\Omega$, normal-flux conditions on
$\partial\Omega_\Gamma \times (0, T)$, and pointwise temporal differentiability of $U$ and
spatial differentiability of $\mathcal{F}_{\Gamma j}(U(\cdot, t))$ on $\Omega \times (0, T)$. -/
def IsPrimalContinuumSolution {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (U : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ Γ : Fin NStar, ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, primalGovResidual C flux G U Γ x t = 0) ∧
    (∀ Γ : Fin NStar, ∀ x ∈ Ω, (∑ I : Fin N, C Γ I * U x 0 I) = ∑ I : Fin N, C Γ I * U0 x I) ∧
    (∀ Γ : Fin NStar, ∀ x ∈ bdryPart Γ, ∀ t ∈ Ioo 0 T,
      (∑ j : Fin 3, flux Γ j (U x t) * DΩ.outwardNormal x j) =
        ∑ j : Fin 3, B Γ j x t * DΩ.outwardNormal x j) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U x s) t) ∧
    (∀ Γ : Fin NStar, ∀ j : Fin 3, ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (fun y ↦ flux Γ j (U y t)) x)

theorem isPrimalContinuumSolution_def {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3))) :
    IsPrimalContinuumSolution Ω DΩ T C flux G U0 B bdryPart = fun U ↦
      (∀ Γ : Fin NStar, ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, primalGovResidual C flux G U Γ x t = 0) ∧
        (∀ Γ : Fin NStar, ∀ x ∈ Ω,
          (∑ I : Fin N, C Γ I * U x 0 I) = ∑ I : Fin N, C Γ I * U0 x I) ∧
        (∀ Γ : Fin NStar, ∀ x ∈ bdryPart Γ, ∀ t ∈ Ioo 0 T,
          (∑ j : Fin 3, flux Γ j (U x t) * DΩ.outwardNormal x j) =
            ∑ j : Fin 3, B Γ j x t * DΩ.outwardNormal x j) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U x s) t) ∧
        (∀ Γ : Fin NStar, ∀ j : Fin 3, ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ (fun y ↦ flux Γ j (U y t)) x) := by rfl

@[grind =] theorem isPrimalContinuumSolution_iff {N NStar : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3) (T : ℝ)
    (C : Matrix (Fin NStar) (Fin N) ℝ) (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (U : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N)) :
    IsPrimalContinuumSolution Ω DΩ T C flux G U0 B bdryPart U ↔
      (∀ Γ : Fin NStar, ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, primalGovResidual C flux G U Γ x t = 0) ∧
        (∀ Γ : Fin NStar, ∀ x ∈ Ω,
          (∑ I : Fin N, C Γ I * U x 0 I) = ∑ I : Fin N, C Γ I * U0 x I) ∧
        (∀ Γ : Fin NStar, ∀ x ∈ bdryPart Γ, ∀ t ∈ Ioo 0 T,
          (∑ j : Fin 3, flux Γ j (U x t) * DΩ.outwardNormal x j) =
            ∑ j : Fin 3, B Γ j x t * DΩ.outwardNormal x j) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U x s) t) ∧
        (∀ Γ : Fin NStar, ∀ j : Fin 3, ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ (fun y ↦ flux Γ j (U y t)) x) := by rfl

end PrimalContinuumMechanics

/-! ### 2. Dual jet, dual Lagrangian, pre-dual & dual functionals, and first variation -/

section DualVariationalFormulation

/-- Pointwise space-time 1-jet $\mathcal{D} = (\partial_t D, \nabla D, D)$ of an $N^*$-component
dual field $D$. -/
@[ext] structure DualJet (NStar : ℕ) where
  /-- Temporal partial derivative vector $\partial_t D \in \mathbb{R}^{N^*}$. -/
  dtD : EuclideanSpace ℝ (Fin NStar)
  /-- Spatial gradient matrix $(\partial_j D_\Gamma) \in \mathbb{R}^{N^* \times 3}$. -/
  gradD : Matrix (Fin NStar) (Fin 3) ℝ
  /-- Undifferentiated dual value $D \in \mathbb{R}^{N^*}$. -/
  valD : EuclideanSpace ℝ (Fin NStar)

/-- Zero element of the pointwise space-time 1-jet space `DualJet NStar`. -/
scoped instance instZeroDualJet (NStar : ℕ) : Zero (DualJet NStar) := ⟨⟨0, 0, 0⟩⟩
/-- Pointwise addition on the space-time 1-jet space `DualJet NStar`. -/
scoped instance instAddDualJet (NStar : ℕ) : Add (DualJet NStar) :=
  ⟨fun A B ↦ ⟨A.dtD + B.dtD, A.gradD + B.gradD, A.valD + B.valD⟩⟩
/-- Real scalar multiplication on the space-time 1-jet space `DualJet NStar`. -/
scoped instance instSMulRealDualJet (NStar : ℕ) : SMul ℝ (DualJet NStar) :=
  ⟨fun c A ↦ ⟨c • A.dtD, c • A.gradD, c • A.valD⟩⟩
/-- Nontriviality of `DualJet NStar` when `NStar ≠ 0`. -/
scoped instance instNontrivialDualJet {NStar : ℕ} [NeZero NStar] : Nontrivial (DualJet NStar) := by
  refine ⟨0, ⟨EuclideanSpace.single 0 1, 0, 0⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun J : DualJet NStar ↦ J.dtD (0 : Fin NStar)) h
  change (0 : EuclideanSpace ℝ (Fin NStar)) (0 : Fin NStar) =
    (EuclideanSpace.single (0 : Fin NStar) (1 : ℝ)) (0 : Fin NStar) at h0
  simp at h0

@[simp, grind =] theorem DualJet.zero_dtD (NStar : ℕ) : (0 : DualJet NStar).dtD = 0 := by rfl
@[simp, grind =] theorem DualJet.zero_gradD (NStar : ℕ) : (0 : DualJet NStar).gradD = 0 := by rfl
@[simp, grind =] theorem DualJet.zero_valD (NStar : ℕ) : (0 : DualJet NStar).valD = 0 := by rfl
@[simp, grind =] theorem DualJet.add_dtD {NStar : ℕ} (A B : DualJet NStar) :
    (A + B).dtD = A.dtD + B.dtD := by rfl
@[simp, grind =] theorem DualJet.add_gradD {NStar : ℕ} (A B : DualJet NStar) :
    (A + B).gradD = A.gradD + B.gradD := by rfl
@[simp, grind =] theorem DualJet.add_valD {NStar : ℕ} (A B : DualJet NStar) :
    (A + B).valD = A.valD + B.valD := by rfl
@[simp, grind =] theorem DualJet.smul_dtD {NStar : ℕ} (c : ℝ) (A : DualJet NStar) :
    (c • A).dtD = c • A.dtD := by rfl
@[simp, grind =] theorem DualJet.smul_gradD {NStar : ℕ} (c : ℝ) (A : DualJet NStar) :
    (c • A).gradD = c • A.gradD := by rfl
@[simp, grind =] theorem DualJet.smul_valD {NStar : ℕ} (c : ℝ) (A : DualJet NStar) :
    (c • A).valD = c • A.valD := by rfl

/-- Evaluation of the space-time 1-jet $\mathcal{D}(x, t) = (\partial_t D(x, t), \nabla D(x, t),
D(x, t))$ of a dual field `D`. -/
def dualJetOfField {NStar : ℕ} (D : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : DualJet NStar where
  dtD := WithLp.toLp 2 fun Γ ↦ timePartial (fun y s ↦ D y s Γ) x t
  gradD := Matrix.of fun Γ j ↦ spatialPartial j (fun y ↦ D y t Γ) x
  valD := D x t

theorem dualJetOfField_def {NStar : ℕ}
    (D : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar)) :
    dualJetOfField D = fun x t ↦
      { dtD := WithLp.toLp 2 fun Γ ↦ timePartial (fun y s ↦ D y s Γ) x t
        gradD := Matrix.of fun Γ j ↦ spatialPartial j (fun y ↦ D y t Γ) x
        valD := D x t } := by rfl

@[simp, grind =] theorem dualJetOfField_dtD_apply {NStar : ℕ}
    (D : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (Γ : Fin NStar) :
    (dualJetOfField D x t).dtD Γ = timePartial (fun y s ↦ D y s Γ) x t := by rfl

@[simp, grind =] theorem dualJetOfField_gradD_apply {NStar : ℕ}
    (D : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (Γ : Fin NStar) (j : Fin 3) :
    (dualJetOfField D x t).gradD Γ j = spatialPartial j (fun y ↦ D y t Γ) x := by rfl

@[simp, grind =] theorem dualJetOfField_valD {NStar : ℕ}
    (D : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : (dualJetOfField D x t).valD = D x t := by rfl

@[simp] theorem dualJetOfField_zero {NStar : ℕ} (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    dualJetOfField (0 : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar)) x t = 0 := by
  ext Γ j <;> simp

/-- Dual Lagrangian density
$\mathcal{L}_H(U, \mathcal{D}, x, t) = -\mathcal{C}_{\Gamma I} U_I \partial_t D_\Gamma
- \mathcal{F}_{\Gamma j}(U) \partial_j D_\Gamma + G_\Gamma(U, x, t) D_\Gamma + H(U, x, t)$. -/
def dualLagrangian {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin N)) (𝒟 : DualJet NStar) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  -(∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U I * 𝒟.dtD Γ) -
    (∑ Γ : Fin NStar, ∑ j : Fin 3, flux Γ j U * 𝒟.gradD Γ j) +
    (∑ Γ : Fin NStar, G Γ U x t * 𝒟.valD Γ) + H U x t

theorem dualLagrangian_def {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    dualLagrangian C flux G H = fun U 𝒟 x t ↦
      -(∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U I * 𝒟.dtD Γ) -
        (∑ Γ : Fin NStar, ∑ j : Fin 3, flux Γ j U * 𝒟.gradD Γ j) +
        (∑ Γ : Fin NStar, G Γ U x t * 𝒟.valD Γ) + H U x t := by rfl

@[simp, grind =] theorem dualLagrangian_apply {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin N)) (𝒟 : DualJet NStar) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    dualLagrangian C flux G H U 𝒟 x t =
      -(∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U I * 𝒟.dtD Γ) -
        (∑ Γ : Fin NStar, ∑ j : Fin 3, flux Γ j U * 𝒟.gradD Γ j) +
        (∑ Γ : Fin NStar, G Γ U x t * 𝒟.valD Γ) + H U x t := by rfl

/-- Linear pairing $\frac{\partial \mathcal{L}_H}{\partial \mathcal{D}} \cdot \delta\mathcal{D}$
representing the homogeneous linear part of `dualLagrangian` with respect to $\mathcal{D}$. -/
def dualLagrangianJetPairing {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin N)) (δ𝒟 : DualJet NStar) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ℝ :=
  -(∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U I * δ𝒟.dtD Γ) -
    (∑ Γ : Fin NStar, ∑ j : Fin 3, flux Γ j U * δ𝒟.gradD Γ j) +
    (∑ Γ : Fin NStar, G Γ U x t * δ𝒟.valD Γ)

theorem dualLagrangianJetPairing_def {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    dualLagrangianJetPairing C flux G = fun U δ𝒟 x t ↦
      -(∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U I * δ𝒟.dtD Γ) -
        (∑ Γ : Fin NStar, ∑ j : Fin 3, flux Γ j U * δ𝒟.gradD Γ j) +
        (∑ Γ : Fin NStar, G Γ U x t * δ𝒟.valD Γ) := by rfl

@[simp, grind =] theorem dualLagrangianJetPairing_apply {N NStar : ℕ}
    (C : Matrix (Fin NStar) (Fin N) ℝ) (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin N)) (δ𝒟 : DualJet NStar) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    dualLagrangianJetPairing C flux G U δ𝒟 x t =
      -(∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U I * δ𝒟.dtD Γ) -
        (∑ Γ : Fin NStar, ∑ j : Fin 3, flux Γ j U * δ𝒟.gradD Γ j) +
        (∑ Γ : Fin NStar, G Γ U x t * δ𝒟.valD Γ) := by rfl

/-- Exact affinity of $\mathcal{L}_H(U, \mathcal{D}, x, t)$ in its second argument $\mathcal{D}$. -/
theorem dualLagrangian_add_jet {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin N)) (𝒟 δ𝒟 : DualJet NStar) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    dualLagrangian C flux G H U (𝒟 + δ𝒟) x t =
      dualLagrangian C flux G H U 𝒟 x t + dualLagrangianJetPairing C flux G U δ𝒟 x t := by
  simp only [dualLagrangian_apply, dualLagrangianJetPairing_apply, DualJet.add_dtD,
    DualJet.add_gradD, DualJet.add_valD, WithLp.ofLp_add, Pi.add_apply, Matrix.add_apply,
    mul_add, Finset.sum_add_distrib]; ring

/-- Homogeneity of `dualLagrangianJetPairing` under scalar multiplication of the dual jet. -/
theorem dualLagrangianJetPairing_smul_jet {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin N)) (ε : ℝ) (δ𝒟 : DualJet NStar)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    dualLagrangianJetPairing C flux G U (ε • δ𝒟) x t =
      ε * dualLagrangianJetPairing C flux G U δ𝒟 x t := by
  simp only [dualLagrangianJetPairing_apply, DualJet.smul_dtD, DualJet.smul_gradD,
    DualJet.smul_valD, WithLp.ofLp_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    mul_add, mul_sub, mul_neg, Finset.mul_sum]
  simp_rw [mul_left_comm (C _ _ * _) ε, mul_left_comm (flux _ _ _) ε,
    mul_left_comm (G _ _ _ _) ε]

/-- Affine line expansion of
$\mathcal{L}_H(U, \mathcal{D} + \varepsilon \delta\mathcal{D}, x, t)$. -/
theorem dualLagrangian_add_smul_jet {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin N)) (𝒟 δ𝒟 : DualJet NStar) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    dualLagrangian C flux G H U (𝒟 + ε • δ𝒟) x t =
      dualLagrangian C flux G H U 𝒟 x t + ε * dualLagrangianJetPairing C flux G U δ𝒟 x t := by
  rw [dualLagrangian_add_jet, dualLagrangianJetPairing_smul_jet]

/-- Pre-dual action functional $\widehat{S}_H[U, D]$. -/
def preDualFunctional {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (D : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar)) : ℝ :=
  (∫ x in Ω, ∫ t in (0 : ℝ)..T, dualLagrangian C flux G H (U x t) (dualJetOfField D x t) x t) -
    (∫ x in Ω, ∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U0 x I * D x 0 Γ) +
    ∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
      ∑ j : Fin 3, B Γ j x t * D x t Γ * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure

theorem preDualFunctional_def {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    preDualFunctional Ω DΩ T C flux G U0 B bdryPart H = fun U D ↦
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, dualLagrangian C flux G H (U x t) (dualJetOfField D x t) x t) -
        (∫ x in Ω, ∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U0 x I * D x 0 Γ) +
        ∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
          ∑ j : Fin 3, B Γ j x t * D x t Γ * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure := by rfl

@[simp, grind =] theorem preDualFunctional_apply {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (D : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar)) :
    preDualFunctional Ω DΩ T C flux G U0 B bdryPart H U D =
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, dualLagrangian C flux G H (U x t) (dualJetOfField D x t) x t) -
        (∫ x in Ω, ∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U0 x I * D x 0 Γ) +
        ∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
          ∑ j : Fin 3, B Γ j x t * D x t Γ * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure := by rfl

/-- Dual action functional $S_H[D] := \widehat{S}_H[U^{(H)}(\mathcal{D}, \cdot, \cdot), D]$. -/
def dualFunctional {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (D : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar)) : ℝ :=
  preDualFunctional Ω DΩ T C flux G U0 B bdryPart H (fun x t ↦ uDtP (dualJetOfField D x t) x t) D

theorem dualFunctional_def {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N)) :
    dualFunctional Ω DΩ T C flux G U0 B bdryPart H uDtP = fun D ↦
      preDualFunctional Ω DΩ T C flux G U0 B bdryPart H
        (fun x t ↦ uDtP (dualJetOfField D x t) x t) D := by rfl

@[simp, grind =] theorem dualFunctional_apply {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (D : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar)) :
    dualFunctional Ω DΩ T C flux G U0 B bdryPart H uDtP D =
      preDualFunctional Ω DΩ T C flux G U0 B bdryPart H
        (fun x t ↦ uDtP (dualJetOfField D x t) x t) D := by rfl

private lemma hasDerivAt_mul_of_continuousAt_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun ε : ℝ ↦ ε * f ε) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcongr : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * f (0 + t) - 0 * f 0)) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with t ht; simp [smul_eq_mul, inv_mul_cancel_left₀ ht]
  exact (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hcongr.symm

private lemma differentiableAt_dualLagrangianJetPairing {N NStar : ℕ}
    {C : Matrix (Fin NStar) (Fin N) ℝ} {flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ}
    {G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {U₀ : EuclideanSpace ℝ (Fin N)} (𝒟 : DualJet NStar) {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hflux : ∀ Γ j, DifferentiableAt ℝ (flux Γ j) U₀)
    (hG : ∀ Γ, DifferentiableAt ℝ (fun U ↦ G Γ U x t) U₀) :
    DifferentiableAt ℝ (fun U ↦ dualLagrangianJetPairing C flux G U 𝒟 x t) U₀ := by
  rw [dualLagrangianJetPairing_def]
  have h1 : DifferentiableAt ℝ (fun U : EuclideanSpace ℝ (Fin N) ↦
      ∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U I * 𝒟.dtD Γ) U₀ :=
    DifferentiableAt.fun_sum fun Γ _ ↦ DifferentiableAt.fun_sum fun I _ ↦
      (((EuclideanSpace.proj I : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).differentiableAt).const_mul
        (C Γ I)).mul_const (𝒟.dtD Γ)
  have h2 : DifferentiableAt ℝ (fun U : EuclideanSpace ℝ (Fin N) ↦
      ∑ Γ : Fin NStar, ∑ j : Fin 3, flux Γ j U * 𝒟.gradD Γ j) U₀ :=
    DifferentiableAt.fun_sum fun Γ _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hflux Γ j).mul_const (𝒟.gradD Γ j)
  have h3 : DifferentiableAt ℝ
      (fun U : EuclideanSpace ℝ (Fin N) ↦ ∑ Γ : Fin NStar, G Γ U x t * 𝒟.valD Γ) U₀ :=
    DifferentiableAt.fun_sum fun Γ _ ↦ (hG Γ).mul_const (𝒟.valD Γ)
  exact (h1.neg.sub h2).add h3

/-- Pointwise first-variation chain-rule theorem: when `uDtP` satisfies
$\frac{\partial \mathcal{L}_H}{\partial U}(U^{(H)}(\mathcal{D}, x, t), \mathcal{D}, x, t) = 0$,
the directional derivative along $\mathcal{D} + \varepsilon \delta\mathcal{D}$ at $\varepsilon = 0$
equals only the $\frac{\partial \mathcal{L}_H}{\partial \mathcal{D}} \cdot \delta\mathcal{D}$
pairing. -/
theorem deriv_dualLagrangian_along_jet {N NStar : ℕ} (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (hDtP : ∀ 𝒟 x t, fderiv ℝ (fun U ↦ dualLagrangian C flux G H U 𝒟 x t) (uDtP 𝒟 x t) = 0)
    (D δD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hflux : ∀ Γ j, DifferentiableAt ℝ (flux Γ j) (uDtP (dualJetOfField D x t) x t))
    (hG : ∀ Γ, DifferentiableAt ℝ (fun U ↦ G Γ U x t) (uDtP (dualJetOfField D x t) x t))
    (hH : DifferentiableAt ℝ (fun U ↦ H U x t) (uDtP (dualJetOfField D x t) x t))
    (hu : DifferentiableAt ℝ
      (fun ε : ℝ ↦ uDtP (dualJetOfField D x t + ε • dualJetOfField δD x t) x t) 0) :
    deriv (fun ε : ℝ ↦ dualLagrangian C flux G H
        (uDtP (dualJetOfField D x t + ε • dualJetOfField δD x t) x t)
        (dualJetOfField D x t + ε • dualJetOfField δD x t) x t) 0 =
      -(∑ Γ : Fin NStar, ∑ I : Fin N,
          C Γ I * (uDtP (dualJetOfField D x t) x t) I * timePartial (fun y s ↦ δD y s Γ) x t) -
        (∑ Γ : Fin NStar, ∑ j : Fin 3,
          flux Γ j (uDtP (dualJetOfField D x t) x t) * spatialPartial j (fun y ↦ δD y t Γ) x) +
        (∑ Γ : Fin NStar, G Γ (uDtP (dualJetOfField D x t) x t) x t * δD x t Γ) := by
  set 𝒟₀ := dualJetOfField D x t; set δ𝒟 := dualJetOfField δD x t
  set u : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ uDtP (𝒟₀ + ε • δ𝒟) x t
  have hu0 : u 0 = uDtP 𝒟₀ x t :=
    congrArg (fun J ↦ uDtP J x t) (by ext Γ j <;> simp : 𝒟₀ + (0 : ℝ) • δ𝒟 = 𝒟₀)
  have hdiffL : DifferentiableAt ℝ (fun U ↦ dualLagrangian C flux G H U 𝒟₀ x t) (u 0) := by
    rw [hu0]; exact (differentiableAt_dualLagrangianJetPairing 𝒟₀ hflux hG).add hH
  have hpart1 : HasDerivAt (fun ε : ℝ ↦ dualLagrangian C flux G H (u ε) 𝒟₀ x t) 0 0 := by
    have hcomp := hdiffL.hasFDerivAt.comp_hasDerivAt 0 hu.hasDerivAt
    rwa [hu0, hDtP 𝒟₀ x t, zero_apply] at hcomp
  have hcont_pair :
      ContinuousAt (fun ε : ℝ ↦ dualLagrangianJetPairing C flux G (u ε) δ𝒟 x t) 0 := by
    have hcU : ContinuousAt (fun U ↦ dualLagrangianJetPairing C flux G U δ𝒟 x t) (u 0) := by
      rw [hu0]; exact (differentiableAt_dualLagrangianJetPairing δ𝒟 hflux hG).continuousAt
    exact hcU.comp hu.continuousAt
  have hsum : HasDerivAt (fun ε : ℝ ↦ dualLagrangian C flux G H (u ε) (𝒟₀ + ε • δ𝒟) x t)
      (0 + dualLagrangianJetPairing C flux G (u 0) δ𝒟 x t) 0 :=
    (hpart1.add (hasDerivAt_mul_of_continuousAt_zero hcont_pair)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ dualLagrangian_add_smul_jet C flux G H (u ε) 𝒟₀ δ𝒟 ε x t)
  rw [hsum.deriv, zero_add, hu0, dualLagrangianJetPairing_apply]; rfl

/-- First variation $\delta S_H|_{\delta D}[D]$ of the dual functional about `D` in direction
`δD`. -/
def dualFirstVariation {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (D δD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar)) : ℝ :=
  (∫ x in Ω, ∫ t in (0 : ℝ)..T, dualLagrangianJetPairing C flux G
      (uDtP (dualJetOfField D x t) x t) (dualJetOfField δD x t) x t) -
    (∫ x in Ω, ∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U0 x I * δD x 0 Γ) +
    ∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
      ∑ j : Fin 3, B Γ j x t * δD x t Γ * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure

theorem dualFirstVariation_def {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N)) :
    dualFirstVariation Ω DΩ T C flux G U0 B bdryPart uDtP = fun D δD ↦
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, dualLagrangianJetPairing C flux G
          (uDtP (dualJetOfField D x t) x t) (dualJetOfField δD x t) x t) -
        (∫ x in Ω, ∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U0 x I * δD x 0 Γ) +
        ∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
          ∑ j : Fin 3, B Γ j x t * δD x t Γ * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure := by rfl

@[simp, grind =] theorem dualFirstVariation_apply {N NStar : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (T : ℝ) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (D δD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar)) :
    dualFirstVariation Ω DΩ T C flux G U0 B bdryPart uDtP D δD =
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, dualLagrangianJetPairing C flux G
          (uDtP (dualJetOfField D x t) x t) (dualJetOfField δD x t) x t) -
        (∫ x in Ω, ∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U0 x I * δD x 0 Γ) +
        ∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
          ∑ j : Fin 3, B Γ j x t * δD x t Γ * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure := by rfl

private lemma single_ofLp_apply {m : ℕ} (k j : Fin m) (c : ℝ) :
    (c • EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then c else 0 := by
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hs : (EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then (1 : ℝ) else 0 :=
    Pi.single_apply k (1 : ℝ) j
  rw [hs]; split_ifs <;> ring

private lemma sum_smul_single_apply {m : ℕ} (c : Fin m → ℝ) (j : Fin m) :
    (∑ k : Fin m, c k • EuclideanSpace.single k (1 : ℝ)).ofLp j = c j := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp_rw [single_ofLp_apply]; simp

private lemma intervalIntegral_eq_zero_of_forall_Ioo {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo 0 T, f t = 0) : (∫ t in (0 : ℝ)..T, f t) = 0 := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero hf

private lemma intervalIntegral_sum_univ {ι : Type*} [Fintype ι] {T : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i, IntervalIntegrable (f i) volume 0 T) :
    (∫ t in (0 : ℝ)..T, ∑ i : ι, f i t) = ∑ i : ι, ∫ t in (0 : ℝ)..T, f i t := by
  classical
  have hgen : ∀ s : Finset ι, (∀ i ∈ s, IntervalIntegrable (f i) volume 0 T) →
      IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume 0 T ∧
        (∫ t in (0 : ℝ)..T, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..T, f i t := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs; have ha_int := hs a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [intervalIntegral.integral_add ha_int hs_int, hs_eq]⟩
  exact (hgen Finset.univ fun i _ ↦ hf i).2

private lemma integrableOn_and_setIntegral_sum_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {Ω : Set α} {f : ι → α → ℝ} (hf : ∀ i, IntegrableOn (f i) Ω μ) :
    IntegrableOn (fun x ↦ ∑ i : ι, f i x) Ω μ ∧
      (∫ x in Ω, ∑ i : ι, f i x ∂μ) = ∑ i : ι, ∫ x in Ω, f i x ∂μ := by
  classical
  have hgen : ∀ s : Finset ι, (∀ i ∈ s, IntegrableOn (f i) Ω μ) →
      IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) Ω μ ∧
        (∫ x in Ω, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x in Ω, f i x ∂μ := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs; have ha_int := hs a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
  exact hgen Finset.univ fun i _ ↦ hf i

private lemma integrable_spaceTime_set_interval
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, f x t) Ω volume ∧
      ∀ x, IntervalIntegrable (f x) volume 0 T := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hprod := integrable_uncurry_on_prod_Ioc hΩb hΩm Subset.rfl hvol (T := T) hf
  refine ⟨?_, fun x ↦ (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T⟩
  simpa [IntegrableOn, intervalIntegral.integral_of_le hT, uncurry] using hprod.integral_prod_left

private lemma integrableOn_boundary_interval
    {Ω s : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hs : s ⊆ frontier Ω) (hsm : MeasurableSet s) {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)} (hg : Continuous (uncurry g)) :
    IntegrableOn
      (fun x ↦ ∫ t in (0 : ℝ)..T, ⟪g x t, DΩ.outwardNormal x⟫_ℝ) s DΩ.boundaryMeasure := by
  have : IsFiniteMeasure DΩ.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.1
  have hmeasN := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.2.2.1
  have hnormN := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.2.2.2.1
  have hK : IsCompact (closure (frontier Ω) ×ˢ Icc 0 T) :=
    (hΩb.closure.subset frontier_subset_closure).isCompact_closure.prod isCompact_Icc
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have : IsFiniteMeasure (DΩ.boundaryMeasure.restrict s) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have hprod : Integrable (uncurry fun x t ↦ ⟪g x t, DΩ.outwardNormal x⟫_ℝ)
      ((DΩ.boundaryMeasure.restrict s).prod (volume.restrict (Ioc 0 T))) := by
    refine (integrable_const |Cg|).mono' ((continuous_inner.measurable.comp
      (hg.measurable.prodMk (hmeasN.comp measurable_fst))).aestronglyMeasurable) ?_
    have hmem : ∀ᵐ p ∂((DΩ.boundaryMeasure.restrict s).prod (volume.restrict (Ioc 0 T))),
        p ∈ s ×ˢ Ioc 0 T := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (hsm.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    have hpf : p.1 ∈ frontier Ω := hs hp.1
    change |⟪g p.1 p.2, DΩ.outwardNormal p.1⟫_ℝ| ≤ |Cg|
    calc |⟪g p.1 p.2, DΩ.outwardNormal p.1⟫_ℝ|
        ≤ ‖g p.1 p.2‖ * ‖DΩ.outwardNormal p.1‖ := abs_real_inner_le_norm _ _
      _ = ‖g p.1 p.2‖ := by rw [hnormN p.1 hpf, mul_one]
      _ ≤ Cg := hCg p ⟨subset_closure hpf, Ioc_subset_Icc_self hp.2⟩
      _ ≤ |Cg| := le_abs_self Cg
  simpa [IntegrableOn, intervalIntegral.integral_of_le hT, uncurry] using hprod.integral_prod_left

private lemma continuous_uncurry_primalGovResidual {N NStar : ℕ}
    {C : Matrix (Fin NStar) (Fin N) ℝ} {flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ}
    {G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {UD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hUD : ContDiff ℝ 1 (uncurry UD)) (hflux : ∀ Γ j, ContDiff ℝ 1 (flux Γ j))
    (hG : ∀ Γ, Continuous fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      G Γ p.1 p.2.1 p.2.2) (Γ : Fin NStar) :
    Continuous (uncurry (primalGovResidual C flux G UD Γ)) := by
  change Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
    (∑ I : Fin N, C Γ I * timePartial (fun y s ↦ UD y s I) p.1 p.2) +
      (∑ j : Fin 3, spatialPartial j (fun y ↦ flux Γ j (UD y p.2)) p.1) + G Γ (UD p.1 p.2) p.1 p.2
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      ∑ I : Fin N, C Γ I * timePartial (fun y s ↦ UD y s I) p.1 p.2 := by
    refine continuous_finsetSum _ fun I _ ↦ continuous_const.mul ?_
    have hUDI : ContDiff ℝ 1 (uncurry fun y s ↦ UD y s I) :=
      (EuclideanSpace.proj I : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp hUD
    exact continuous_uncurry_timePartial hUDI
  have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      ∑ j : Fin 3, spatialPartial j (fun y ↦ flux Γ j (UD y p.2)) p.1 := by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hfj : ContDiff ℝ 1 (uncurry fun y s ↦ flux Γ j (UD y s)) := (hflux Γ j).comp hUD
    exact continuous_uncurry_spatialPartial hfj j
  have hcG : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ G Γ (UD p.1 p.2) p.1 p.2 :=
    (hG Γ).comp (hUD.continuous.prodMk (continuous_fst.prodMk continuous_snd))
  exact (hc1.add hc2).add hcG

/-- Space-time integration-by-parts identity for the dual first variation $\delta S_H$: when the
composite primal field $U_D(x, t) := U^{(H)}(\mathcal{D}(x, t), x, t)$ and variation $\delta D$
are $C^1$ and $\delta D$ vanishes at $t = T$ on $\Omega$ and on $(\partial\Omega \setminus
\partial\Omega_\Gamma) \times [0, T]$, `dualFirstVariation` equals the exact three-term
Euler–Lagrange, natural-boundary, and initial-condition integral. -/
theorem dualFirstVariation_eq_eulerLagrange {N NStar : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (hbdry : ∀ Γ, bdryPart Γ ⊆ frontier Ω) (hbdrym : ∀ Γ, MeasurableSet (bdryPart Γ))
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (D δD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar))
    (hUD : ContDiff ℝ 1 (uncurry fun x t ↦ uDtP (dualJetOfField D x t) x t))
    (hδD : ContDiff ℝ 1 (uncurry δD)) (hflux : ∀ Γ j, ContDiff ℝ 1 (flux Γ j))
    (hG : ∀ Γ, Continuous fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      G Γ p.1 p.2.1 p.2.2)
    (hU0 : Continuous U0) (hB : ∀ Γ j, Continuous (uncurry (B Γ j)))
    (hδDT : ∀ Γ, ∀ x ∈ Ω, δD x T Γ = 0)
    (hδDbdry : ∀ Γ, ∀ x ∈ frontier Ω, x ∉ bdryPart Γ → ∀ t ∈ Icc 0 T, δD x t Γ = 0) :
    dualFirstVariation Ω DΩ T C flux G U0 B bdryPart uDtP D δD =
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, ∑ Γ : Fin NStar,
          primalGovResidual C flux G (fun y s ↦ uDtP (dualJetOfField D y s) y s) Γ x t *
            δD x t Γ) +
        (∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
          (∑ j : Fin 3,
            (B Γ j x t - flux Γ j (uDtP (dualJetOfField D x t) x t)) * DΩ.outwardNormal x j) *
            δD x t Γ) ∂DΩ.boundaryMeasure) +
        (∫ x in Ω, ∑ Γ : Fin NStar,
          (∑ I : Fin N, C Γ I * (uDtP (dualJetOfField D x 0) x 0 I - U0 x I)) * δD x 0 Γ) := by
  let UD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N) :=
    fun x t ↦ uDtP (dualJetOfField D x t) x t
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  let uC : Fin NStar → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun Γ x t ↦ ∑ I : Fin N, C Γ I * UD x t I
  let dC : Fin NStar → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun Γ x t ↦ δD x t Γ
  let FC : Fin NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun Γ x t ↦ ∑ j : Fin 3, flux Γ j (UD x t) • EuclideanSpace.single j (1 : ℝ)
  have huC : ∀ Γ, ContDiff ℝ 1 (uncurry (uC Γ)) := fun Γ ↦ ContDiff.sum fun I _ ↦
    contDiff_const.mul
      ((EuclideanSpace.proj I : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp hUD)
  have hdC : ∀ Γ, ContDiff ℝ 1 (uncurry (dC Γ)) := fun Γ ↦
    (EuclideanSpace.proj Γ : EuclideanSpace ℝ (Fin NStar) →L[ℝ] ℝ).contDiff.comp hδD
  have hFC_apply : ∀ Γ x t j, FC Γ x t j = flux Γ j (UD x t) := fun Γ x t j ↦
    sum_smul_single_apply (fun k ↦ flux Γ k (UD x t)) j
  have hFC : ∀ Γ, ContDiff ℝ 1 (uncurry (FC Γ)) := fun Γ ↦
    ContDiff.sum fun j _ ↦ ((hflux Γ j).comp hUD).smul contDiff_const
  let termΓ : Fin NStar → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun Γ x t ↦
    -(uC Γ x t * timePartial (dC Γ) x t) +
      (-(∑ j : Fin 3, FC Γ x t j * spatialPartial j (fun y ↦ dC Γ y t) x)) +
      G Γ (UD x t) x t * dC Γ x t
  have hterm_eq : ∀ x t, dualLagrangianJetPairing C flux G (UD x t) (dualJetOfField δD x t) x t =
      ∑ Γ : Fin NStar, termΓ Γ x t := fun x t ↦ by
    simp only [dualLagrangianJetPairing_apply, dualJetOfField_dtD_apply, dualJetOfField_gradD_apply,
      dualJetOfField_valD, termΓ, uC, dC, hFC_apply, Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]; ring
  have hcont_t1 : ∀ Γ, Continuous (uncurry fun x t ↦ -(uC Γ x t * timePartial (dC Γ) x t)) :=
    fun Γ ↦ ((huC Γ).continuous.mul (continuous_uncurry_timePartial (hdC Γ))).neg
  have hcont_t2 : ∀ Γ, Continuous (uncurry fun x t ↦
      -(∑ j : Fin 3, FC Γ x t j * spatialPartial j (fun y ↦ dC Γ y t) x)) := fun Γ ↦
    Continuous.neg (continuous_finsetSum _ fun j _ ↦
      (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (hFC Γ)).continuous).mul (continuous_uncurry_spatialPartial (hdC Γ) j))
  have hcont_t3 : ∀ Γ, Continuous (uncurry fun x t ↦ G Γ (UD x t) x t * dC Γ x t) := fun Γ ↦
    ((hG Γ).comp (hUD.continuous.prodMk (continuous_fst.prodMk continuous_snd))).mul
      (hdC Γ).continuous
  have hcont_termΓ : ∀ Γ, Continuous (uncurry (termΓ Γ)) := fun Γ ↦
    ((hcont_t1 Γ).add (hcont_t2 Γ)).add (hcont_t3 Γ)
  have hbulk_split : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        dualLagrangianJetPairing C flux G (UD x t) (dualJetOfField δD x t) x t) =
      ∑ Γ : Fin NStar, ∫ x in Ω, ∫ t in (0 : ℝ)..T, termΓ Γ x t := by
    simp_rw [hterm_eq]
    rw [setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral_sum_univ fun Γ ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hcont_termΓ Γ)).2 x]
    exact (integrableOn_and_setIntegral_sum_univ fun Γ ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hcont_termΓ Γ)).1).2
  have hΓ_ibp : ∀ Γ : Fin NStar, (∫ x in Ω, ∫ t in (0 : ℝ)..T, termΓ Γ x t) =
      (∫ x in Ω, uC Γ x 0 * dC Γ x 0) -
        (∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
          ⟪FC Γ x t, DΩ.outwardNormal x⟫_ℝ * dC Γ x t) ∂DΩ.boundaryMeasure) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, primalGovResidual C flux G UD Γ x t * dC Γ x t) := by
    intro Γ
    let f1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ ∫ t in (0 : ℝ)..T, -(uC Γ x t * timePartial (dC Γ) x t)
    let f2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ∫ t in (0 : ℝ)..T,
      -(∑ j : Fin 3, FC Γ x t j * spatialPartial j (fun y ↦ dC Γ y t) x)
    let f3 : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ ∫ t in (0 : ℝ)..T, G Γ (UD x t) x t * dC Γ x t
    have hi1 := integrable_spaceTime_set_interval hΩb hΩm hT (hcont_t1 Γ)
    have hi2 := integrable_spaceTime_set_interval hΩb hΩm hT (hcont_t2 Γ)
    have hi3 := integrable_spaceTime_set_interval hΩb hΩm hT (hcont_t3 Γ)
    have hsplit_x : ∀ x ∈ Ω, (∫ t in (0 : ℝ)..T, termΓ Γ x t) = (f1 x + f2 x) + f3 x := fun x _ ↦ by
      dsimp only [termΓ, f1, f2, f3]
      rw [intervalIntegral.integral_add ((hi1.2 x).add (hi2.2 x)) (hi3.2 x),
        intervalIntegral.integral_add (hi1.2 x) (hi2.2 x)]
    have hadd12 : IntegrableOn (fun x ↦ f1 x + f2 x) Ω volume := hi1.1.add hi2.1
    rw [setIntegral_congr_fun hΩm hsplit_x, integral_add hadd12 hi3.1, integral_add hi1.1 hi2.1]
    dsimp only [f1, f2]
    rw [integral_neg_mul_timePartial hΩb hΩm hT (huC Γ) (hdC Γ) (hδDT Γ),
      integral_neg_sum_mul_spatialPartial hDΩ hΩb hΩm (hbdry Γ) (hbdrym Γ) hT
        (hFC Γ) (hdC Γ) (hδDbdry Γ)]
    have htime_uC : ∀ x t, timePartial (uC Γ) x t =
        ∑ I : Fin N, C Γ I * timePartial (fun y s ↦ UD y s I) x t := fun x t ↦ by
      simp only [timePartial_apply, uC]; refine (HasDerivAt.fun_sum fun I _ ↦ ?_).deriv
      have hsliceI : ContDiff ℝ 1 (fun s ↦ UD x s I) :=
        (EuclideanSpace.proj I : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp
          (contDiff_timeSlice hUD x)
      have hdI : DifferentiableAt ℝ (fun s ↦ UD x s I) t :=
        (hsliceI.contDiffAt (x := t)).differentiableAt one_ne_zero
      simpa using (hdI.hasFDerivAt.const_mul (C Γ I)).hasDerivAt
    have hc_dt : Continuous (uncurry fun x t ↦ timePartial (uC Γ) x t * dC Γ x t) :=
      (continuous_uncurry_timePartial (huC Γ)).mul (hdC Γ).continuous
    have hc_sp : Continuous (uncurry fun x t ↦
        (∑ j : Fin 3, spatialPartial j (fun y ↦ FC Γ y t j) x) * dC Γ x t) := by
      refine (continuous_finsetSum _ fun j _ ↦ ?_).mul (hdC Γ).continuous
      have hFCj : ContDiff ℝ 1 (uncurry fun y t ↦ FC Γ y t j) :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (hFC Γ)
      exact continuous_uncurry_spatialPartial hFCj j
    have hi_dt := integrable_spaceTime_set_interval hΩb hΩm hT hc_dt
    have hi_sp := integrable_spaceTime_set_interval hΩb hΩm hT hc_sp
    let g1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ ∫ t in (0 : ℝ)..T, timePartial (uC Γ) x t * dC Γ x t
    let g2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ∫ t in (0 : ℝ)..T,
      (∑ j : Fin 3, spatialPartial j (fun y ↦ FC Γ y t j) x) * dC Γ x t
    have hg12 : IntegrableOn (fun x ↦ g1 x + g2 x) Ω volume := hi_dt.1.add hi_sp.1
    have hcomb : (∫ x in Ω, g1 x) + (∫ x in Ω, g2 x) + (∫ x in Ω, f3 x) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T, primalGovResidual C flux G UD Γ x t * dC Γ x t := by
      rw [← integral_add hi_dt.1 hi_sp.1, ← integral_add hg12 hi3.1]
      refine setIntegral_congr_fun hΩm fun x _ ↦ ?_; change (g1 x + g2 x) + f3 x = _
      rw [← intervalIntegral.integral_add (hi_dt.2 x) (hi_sp.2 x),
        ← intervalIntegral.integral_add ((hi_dt.2 x).add (hi_sp.2 x)) (hi3.2 x)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [primalGovResidual_apply, htime_uC, hFC_apply]; ring
    linarith [hcomb]
  rw [dualFirstVariation_apply, hbulk_split]
  simp_rw [hΓ_ibp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hc_res : ∀ Γ,
      Continuous (uncurry fun x t ↦ primalGovResidual C flux G UD Γ x t * dC Γ x t) :=
    fun Γ ↦ (continuous_uncurry_primalGovResidual hUD hflux hG Γ).mul (hdC Γ).continuous
  have hres_sum : (∑ Γ : Fin NStar, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        primalGovResidual C flux G UD Γ x t * dC Γ x t) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ Γ : Fin NStar, primalGovResidual C flux G UD Γ x t * δD x t Γ := by
    rw [← (integrableOn_and_setIntegral_sum_univ fun Γ ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hc_res Γ)).1).2]
    exact setIntegral_congr_fun hΩm fun x _ ↦ (intervalIntegral_sum_univ fun Γ ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hc_res Γ)).2 x).symm
  have hint_init1 : ∀ Γ, IntegrableOn (fun x ↦ uC Γ x 0 * dC Γ x 0) Ω volume := fun Γ ↦
    integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol
      ((contDiff_spaceSlice (huC Γ) 0).continuous.mul (contDiff_spaceSlice (hdC Γ) 0).continuous)
  have hint_init2 : IntegrableOn
      (fun x ↦ ∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U0 x I * δD x 0 Γ) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol
      (continuous_finsetSum _ fun Γ _ ↦ continuous_finsetSum _ fun I _ ↦
        (continuous_const.mul ((EuclideanSpace.proj I :
          EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp hU0)).mul
          (contDiff_spaceSlice (hdC Γ) 0).continuous)
  have hinit_comb : (∑ Γ : Fin NStar, ∫ x in Ω, uC Γ x 0 * dC Γ x 0) -
        (∫ x in Ω, ∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * U0 x I * δD x 0 Γ) =
      ∫ x in Ω, ∑ Γ : Fin NStar, (∑ I : Fin N, C Γ I * (UD x 0 I - U0 x I)) * δD x 0 Γ := by
    obtain ⟨hint_init_sum, hinit_sum_eq⟩ := integrableOn_and_setIntegral_sum_univ hint_init1
    rw [← hinit_sum_eq, ← integral_sub hint_init_sum hint_init2]
    exact setIntegral_congr_fun hΩm fun x _ ↦ by
      simp only [uC, dC, ← Finset.sum_sub_distrib, Finset.sum_mul, mul_sub, sub_mul]
  have hbdry_comb : ∀ Γ : Fin NStar,
      (∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
          ∑ j : Fin 3, B Γ j x t * δD x t Γ * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure) -
        (∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
          ⟪FC Γ x t, DΩ.outwardNormal x⟫_ℝ * dC Γ x t) ∂DΩ.boundaryMeasure) =
      ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
        (∑ j : Fin 3, (B Γ j x t - flux Γ j (UD x t)) * DΩ.outwardNormal x j) * δD x t Γ)
        ∂DΩ.boundaryMeasure := fun Γ ↦ by
    let gB : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun x t ↦ ∑ j : Fin 3, (B Γ j x t * δD x t Γ) • EuclideanSpace.single j (1 : ℝ)
    let gF : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun x t ↦ dC Γ x t • FC Γ x t
    have hgB_cont : Continuous (uncurry gB) := continuous_finsetSum _ fun j _ ↦
      ((hB Γ j).mul (hdC Γ).continuous).smul continuous_const
    have hgF_cont : Continuous (uncurry gF) := (hdC Γ).continuous.smul (hFC Γ).continuous
    have hgB_eq : ∀ x t, (∑ j : Fin 3, B Γ j x t * δD x t Γ * DΩ.outwardNormal x j) =
        ⟪gB x t, DΩ.outwardNormal x⟫_ℝ := fun x t ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_trivial, sum_smul_single_apply (fun k ↦ B Γ k x t * δD x t Γ) j]; ring
    have hgF_eq : ∀ x t, ⟪FC Γ x t, DΩ.outwardNormal x⟫_ℝ * dC Γ x t =
        ⟪gF x t, DΩ.outwardNormal x⟫_ℝ := fun x t ↦ by simp [gF, real_inner_smul_left, mul_comm]
    simp_rw [hgB_eq, hgF_eq]
    rw [← integral_sub (integrableOn_boundary_interval hDΩ hΩb (hbdry Γ) (hbdrym Γ) hT hgB_cont)
      (integrableOn_boundary_interval hDΩ hΩb (hbdry Γ) (hbdrym Γ) hT hgF_cont)]
    refine setIntegral_congr_fun (hbdrym Γ) fun x _ ↦ ?_
    have hiBx : IntervalIntegrable (fun t ↦ ⟪gB x t, DΩ.outwardNormal x⟫_ℝ) volume 0 T :=
      (continuous_inner.comp ((hgB_cont.comp (continuous_const.prodMk continuous_id)).prodMk
        continuous_const)).intervalIntegrable 0 T
    have hiFx : IntervalIntegrable (fun t ↦ ⟪gF x t, DΩ.outwardNormal x⟫_ℝ) volume 0 T :=
      (continuous_inner.comp ((hgF_cont.comp (continuous_const.prodMk continuous_id)).prodMk
        continuous_const)).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_sub hiBx hiFx]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← hgB_eq x t, ← hgF_eq x t, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, hFC_apply, dC, Finset.sum_mul, sub_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbdry_sum :
      (∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
          ∑ j : Fin 3, B Γ j x t * δD x t Γ * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure) -
        (∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
          ⟪FC Γ x t, DΩ.outwardNormal x⟫_ℝ * dC Γ x t) ∂DΩ.boundaryMeasure) =
      ∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
        (∑ j : Fin 3, (B Γ j x t - flux Γ j (UD x t)) * DΩ.outwardNormal x j) * δD x t Γ)
        ∂DΩ.boundaryMeasure := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun Γ _ ↦ hbdry_comb Γ
  dsimp only [UD] at hres_sum hinit_comb hbdry_sum
  linarith [hres_sum, hinit_comb, hbdry_sum]

/-- Variational soundness: if the composite field $U_D(x, t) = U^{(H)}(\mathcal{D}(x, t), x, t)$
is a $C^1$ solution of the primal continuum-mechanics initial-boundary value problem, then
`dualFirstVariation` vanishes for every admissible $C^1$ variation $\delta D$. -/
theorem dualFirstVariation_eq_zero_of_primalSolution {N NStar : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (hbdry : ∀ Γ, bdryPart Γ ⊆ frontier Ω) (hbdrym : ∀ Γ, MeasurableSet (bdryPart Γ))
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (D δD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar))
    (hUD : ContDiff ℝ 1 (uncurry fun x t ↦ uDtP (dualJetOfField D x t) x t))
    (hδD : ContDiff ℝ 1 (uncurry δD)) (hflux : ∀ Γ j, ContDiff ℝ 1 (flux Γ j))
    (hG : ∀ Γ, Continuous fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      G Γ p.1 p.2.1 p.2.2)
    (hU0 : Continuous U0) (hB : ∀ Γ j, Continuous (uncurry (B Γ j)))
    (hsol : IsPrimalContinuumSolution Ω DΩ T C flux G U0 B bdryPart
      (fun x t ↦ uDtP (dualJetOfField D x t) x t))
    (hδDT : ∀ Γ, ∀ x ∈ Ω, δD x T Γ = 0)
    (hδDbdry : ∀ Γ, ∀ x ∈ frontier Ω, x ∉ bdryPart Γ → ∀ t ∈ Icc 0 T, δD x t Γ = 0) :
    dualFirstVariation Ω DΩ T C flux G U0 B bdryPart uDtP D δD = 0 := by
  rw [dualFirstVariation_eq_eulerLagrange hDΩ hΩb hΩm hT C flux G U0 B bdryPart hbdry hbdrym
    uDtP D δD hUD hδD hflux hG hU0 hB hδDT hδDbdry]
  obtain ⟨hgov, hinit, hbc, -⟩ := hsol
  rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        intervalIntegral_eq_zero_of_forall_Ioo hT fun t ht ↦
          Finset.sum_eq_zero fun Γ _ ↦ by rw [hgov Γ x hx t ht, zero_mul],
      Finset.sum_eq_zero fun Γ _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        intervalIntegral_eq_zero_of_forall_Ioo hT fun t ht ↦ by
          simp only [sub_mul, Finset.sum_sub_distrib, hbc Γ x hx t ht, sub_self, zero_mul],
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ Finset.sum_eq_zero fun Γ _ ↦ by
        simp only [mul_sub, Finset.sum_sub_distrib, hinit Γ x hx, sub_self, zero_mul],
      add_zero, add_zero]

/-- Converse Euler–Lagrange and initial-condition recovery: if $\Omega$ is open, $T > 0$, and
`dualFirstVariation` vanishes for every smooth compactly supported admissible variation $\delta D$,
then $U_D(x, t) = U^{(H)}(\mathcal{D}(x, t), x, t)$ satisfies both the primal governing PDE
pointwise on $\Omega \times (0, T)$ and the initial condition pointwise on $\Omega$. -/
theorem primalGov_and_initial_of_dualFirstVariation_eq_zero {N NStar : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    {T : ℝ} (hT : 0 < T) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (hbdry : ∀ Γ, bdryPart Γ ⊆ frontier Ω) (hbdrym : ∀ Γ, MeasurableSet (bdryPart Γ))
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (D : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar))
    (hUD : ContDiff ℝ 1 (uncurry fun x t ↦ uDtP (dualJetOfField D x t) x t))
    (hflux : ∀ Γ j, ContDiff ℝ 1 (flux Γ j))
    (hG : ∀ Γ, Continuous fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      G Γ p.1 p.2.1 p.2.2)
    (hU0 : Continuous U0) (hB : ∀ Γ j, Continuous (uncurry (B Γ j)))
    (hstat : ∀ δD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar),
      ContDiff ℝ ∞ (uncurry δD) → HasCompactSupport (uncurry δD) →
      (∀ Γ, ∀ x ∈ Ω, δD x T Γ = 0) →
      (∀ Γ, ∀ x ∈ frontier Ω, x ∉ bdryPart Γ → ∀ t ∈ Icc 0 T, δD x t Γ = 0) →
      dualFirstVariation Ω DΩ T C flux G U0 B bdryPart uDtP D δD = 0) :
    (∀ Γ : Fin NStar, ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      primalGovResidual C flux G (fun y s ↦ uDtP (dualJetOfField D y s) y s) Γ x t = 0) ∧
    (∀ Γ : Fin NStar, ∀ x ∈ Ω,
      (∑ I : Fin N, C Γ I * uDtP (dualJetOfField D x 0) x 0 I) =
        ∑ I : Fin N, C Γ I * U0 x I) := by
  set UD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N) :=
    fun x t ↦ uDtP (dualJetOfField D x t) x t
  have htest : ∀ (Γ₀ : Fin NStar) (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
      (∀ x, φ x T = 0) → (∀ x ∈ frontier Ω, ∀ t, φ x t = 0) →
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, primalGovResidual C flux G UD Γ₀ x t * φ x t) +
        (∫ x in Ω, (∑ I : Fin N, C Γ₀ I * (UD x 0 I - U0 x I)) * φ x 0) = 0 := by
    intro Γ₀ φ hφ_smooth hφ_supp hφ_T hφ_bdry
    let δD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar) :=
      fun x t ↦ φ x t • EuclideanSpace.single Γ₀ (1 : ℝ)
    have hδD_smooth : ContDiff ℝ ∞ (uncurry δD) := hφ_smooth.smul contDiff_const
    have hδD_supp : HasCompactSupport (uncurry δD) :=
      HasCompactSupport.intro hφ_supp.isCompact fun p hp ↦ by
        change uncurry φ p • EuclideanSpace.single Γ₀ (1 : ℝ) = 0
        rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
    have hzero := hstat δD hδD_smooth hδD_supp (fun Γ x _ ↦ by simp [δD, hφ_T x])
      (fun Γ x hxf _ t _ ↦ by simp [δD, hφ_bdry x hxf t])
    rw [dualFirstVariation_eq_eulerLagrange hDΩ hΩb hΩ.measurableSet hT.le C flux G U0 B bdryPart
      hbdry hbdrym uDtP D δD hUD (hδD_smooth.of_le (by simp)) hflux hG hU0 hB
      (fun Γ x _ ↦ by simp [δD, hφ_T x])
      (fun Γ x hxf _ t _ ↦ by simp [δD, hφ_bdry x hxf t])] at hzero
    have hb0 : (∑ Γ : Fin NStar, ∫ x in bdryPart Γ, (∫ t in (0 : ℝ)..T,
        (∑ j : Fin 3, (B Γ j x t - flux Γ j (UD x t)) * DΩ.outwardNormal x j) * δD x t Γ)
        ∂DΩ.boundaryMeasure) = 0 :=
      Finset.sum_eq_zero fun Γ _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        intervalIntegral_eq_zero_of_forall_Ioo hT.le fun t _ ↦ by
          simp [δD, hφ_bdry x (hbdry Γ hx) t]
    dsimp only [UD] at hb0; rw [hb0, add_zero] at hzero
    have h1 : ∀ x t, (∑ Γ : Fin NStar,
          primalGovResidual C flux G (fun y s ↦ uDtP (dualJetOfField D y s) y s) Γ x t *
            (δD x t).ofLp Γ) = primalGovResidual C flux G UD Γ₀ x t * φ x t := fun x t ↦ by
      simp_rw [show ∀ Γ, (δD x t).ofLp Γ = if Γ = Γ₀ then φ x t else 0 from
        fun Γ ↦ single_ofLp_apply Γ₀ Γ (φ x t)]; simp [UD]
    have h2 : ∀ x, (∑ Γ : Fin NStar, (∑ I : Fin N,
          C Γ I * (uDtP (dualJetOfField D x 0) x 0 I - U0 x I)) * (δD x 0).ofLp Γ) =
          (∑ I : Fin N, C Γ₀ I * (UD x 0 I - U0 x I)) * φ x 0 := fun x ↦ by
      simp_rw [show ∀ Γ, (δD x 0).ofLp Γ = if Γ = Γ₀ then φ x 0 else 0 from
        fun Γ ↦ single_ofLp_apply Γ₀ Γ (φ x 0)]; simp [UD]
    simp_rw [h1, h2] at hzero; exact hzero
  have hgov : ∀ Γ : Fin NStar, ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      primalGovResidual C flux G UD Γ x t = 0 := fun Γ₀ ↦
    eq_zero_on_spaceTime_of_integral_eq_zero hΩ hT
      (continuous_uncurry_primalGovResidual hUD hflux hG Γ₀) fun φ hφ_smooth hφ_supp hφ_sub ↦ by
        have hφ_T : ∀ x, φ x T = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport
          (f := uncurry φ) (x := (x, T)) fun hm ↦ (hφ_sub hm).2.2.ne rfl
        have hφ_0 : ∀ x, φ x 0 = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport
          (f := uncurry φ) (x := (x, (0 : ℝ))) fun hm ↦ (hφ_sub hm).2.1.ne' rfl
        have hφ_bdry : ∀ x ∈ frontier Ω, ∀ t, φ x t = 0 := fun x hxf t ↦ by
          have hxnot : x ∉ Ω := by rw [← hΩ.interior_eq]; exact hxf.2
          exact image_eq_zero_of_notMem_tsupport (f := uncurry φ) (x := (x, t))
            fun hm ↦ hxnot (hφ_sub hm).1
        have hsum := htest Γ₀ φ hφ_smooth hφ_supp hφ_T hφ_bdry
        have hi0 : (∫ x in Ω, (∑ I : Fin N, C Γ₀ I * (UD x 0 I - U0 x I)) * φ x 0) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [hφ_0 x]
        linarith
  refine ⟨hgov, fun Γ₀ x hx ↦ ?_⟩
  have hr₀_cont : Continuous (fun y ↦ ∑ I : Fin N, C Γ₀ I * (UD y 0 I - U0 y I)) :=
    continuous_finsetSum _ fun I _ ↦ continuous_const.mul
      (((EuclideanSpace.proj I : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp
        (contDiff_spaceSlice hUD 0).continuous).sub
        ((EuclideanSpace.proj I : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp hU0))
  have hr₀_zero := eq_zero_on_initial_of_integral_eq_zero hΩ hT hr₀_cont
    fun φ hφ_smooth hφ_supp hφ_T hφ_bdry ↦ by
      have hsum := htest Γ₀ φ hφ_smooth hφ_supp hφ_T hφ_bdry
      have hbulk0 :
          (∫ y in Ω, ∫ t in (0 : ℝ)..T, primalGovResidual C flux G UD Γ₀ y t * φ y t) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
          intervalIntegral_eq_zero_of_forall_Ioo hT.le fun t ht ↦ by
            rw [hgov Γ₀ y hy t ht, zero_mul]
      linarith
  have hsub := hr₀_zero x hx; simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hsub
  exact hsub

end DualVariationalFormulation

/-! ### 3. Shifted power-law consistency and dual existence -/

section ShiftedPowerConsistency

/-- Exact Fréchet derivative of $\mathcal{L}_H(\cdot, \mathcal{D}, x, t)$ with respect to $U$ for
the shifted quadratic plus power-law potential $H(U, x, t) = \frac{1}{2} a_U \|U - \bar{U}(x,t)\|^2
+ \frac{1}{p} b_U \|U - \bar{U}(x,t)\|^p$ ($p > 2$). -/
theorem fderiv_dualLagrangian_shiftedPower {N NStar : ℕ}
    (C : Matrix (Fin NStar) (Fin N) ℝ) (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (aU bU : ℝ) {p : ℝ} (hp : 2 < p)
    (UBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (U : EuclideanSpace ℝ (Fin N)) (𝒟 : DualJet NStar) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hflux : ∀ Γ j, DifferentiableAt ℝ (flux Γ j) U)
    (hG : ∀ Γ, DifferentiableAt ℝ (fun V ↦ G Γ V x t) U) :
    fderiv ℝ (fun V ↦ dualLagrangian C flux G
        (fun W y s ↦ shiftedPowerPotential aU bU p (UBar y s) W) V 𝒟 x t) U =
      -(∑ Γ : Fin NStar, ∑ I : Fin N,
          (C Γ I * 𝒟.dtD Γ) • (EuclideanSpace.proj I : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) -
        (∑ Γ : Fin NStar, ∑ j : Fin 3, 𝒟.gradD Γ j • fderiv ℝ (flux Γ j) U) +
        (∑ Γ : Fin NStar, 𝒟.valD Γ • fderiv ℝ (fun V ↦ G Γ V x t) U) +
        innerSL ℝ (shiftedPowerScale aU bU p (UBar x t) U • (U - UBar x t)) := by
  have h1 : HasFDerivAt
      (fun V : EuclideanSpace ℝ (Fin N) ↦ ∑ Γ : Fin NStar, ∑ I : Fin N, C Γ I * V I * 𝒟.dtD Γ)
      (∑ Γ : Fin NStar, ∑ I : Fin N,
        (C Γ I * 𝒟.dtD Γ) • (EuclideanSpace.proj I : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) U :=
    HasFDerivAt.fun_sum fun Γ _ ↦ HasFDerivAt.fun_sum fun I _ ↦
      (((EuclideanSpace.proj I : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt
        (x := U)).const_mul (C Γ I * 𝒟.dtD Γ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun V ↦ by
          change C Γ I * V I * 𝒟.dtD Γ = (C Γ I * 𝒟.dtD Γ) * V I; ring)
  have h2 : HasFDerivAt
      (fun V : EuclideanSpace ℝ (Fin N) ↦ ∑ Γ : Fin NStar, ∑ j : Fin 3, flux Γ j V * 𝒟.gradD Γ j)
      (∑ Γ : Fin NStar, ∑ j : Fin 3, 𝒟.gradD Γ j • fderiv ℝ (flux Γ j) U) U :=
    HasFDerivAt.fun_sum fun Γ _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      ((hflux Γ j).hasFDerivAt.const_mul (𝒟.gradD Γ j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun V ↦ by
          change flux Γ j V * 𝒟.gradD Γ j = 𝒟.gradD Γ j * flux Γ j V; ring)
  have h3 : HasFDerivAt
      (fun V : EuclideanSpace ℝ (Fin N) ↦ ∑ Γ : Fin NStar, G Γ V x t * 𝒟.valD Γ)
      (∑ Γ : Fin NStar, 𝒟.valD Γ • fderiv ℝ (fun V ↦ G Γ V x t) U) U :=
    HasFDerivAt.fun_sum fun Γ _ ↦
      ((hG Γ).hasFDerivAt.const_mul (𝒟.valD Γ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun V ↦ by
          change G Γ V x t * 𝒟.valD Γ = 𝒟.valD Γ * G Γ V x t; ring)
  exact (((h1.neg.sub h2).add h3).add
    (hasFDerivAt_shiftedPowerPotential aU bU hp (UBar x t) U)).fderiv

/-- Coordinate evaluation of $\frac{\partial \mathcal{L}_H}{\partial U_I}$ for the shifted
power-law potential. -/
theorem fderiv_dualLagrangian_shiftedPower_coord {N NStar : ℕ}
    (C : Matrix (Fin NStar) (Fin N) ℝ) (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (aU bU : ℝ) {p : ℝ} (hp : 2 < p)
    (UBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (U : EuclideanSpace ℝ (Fin N)) (𝒟 : DualJet NStar) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hflux : ∀ Γ j, DifferentiableAt ℝ (flux Γ j) U)
    (hG : ∀ Γ, DifferentiableAt ℝ (fun V ↦ G Γ V x t) U) (I : Fin N) :
    fderiv ℝ (fun V ↦ dualLagrangian C flux G
        (fun W y s ↦ shiftedPowerPotential aU bU p (UBar y s) W) V 𝒟 x t) U
      (EuclideanSpace.single I 1) =
      -(∑ Γ : Fin NStar, C Γ I * 𝒟.dtD Γ) -
        (∑ Γ : Fin NStar, ∑ j : Fin 3,
          fderiv ℝ (flux Γ j) U (EuclideanSpace.single I 1) * 𝒟.gradD Γ j) +
        (∑ Γ : Fin NStar,
          fderiv ℝ (fun V ↦ G Γ V x t) U (EuclideanSpace.single I 1) * 𝒟.valD Γ) +
        shiftedPowerScale aU bU p (UBar x t) U * (U I - UBar x t I) := by
  rw [fderiv_dualLagrangian_shiftedPower C flux G aU bU hp UBar U 𝒟 x t hflux hG]
  simp only [add_apply, sub_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply]
  have hproj : ∀ Γ : Fin NStar, (∑ K : Fin N, C Γ K * 𝒟.dtD.ofLp Γ *
      (EuclideanSpace.proj K : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (EuclideanSpace.single I 1)) =
      C Γ I * 𝒟.dtD.ofLp Γ := fun _ ↦ by simp [EuclideanSpace.single]
  have hinner : ⟪shiftedPowerScale aU bU p (UBar x t) U • (U - UBar x t),
      EuclideanSpace.single I (1 : ℝ)⟫_ℝ =
      shiftedPowerScale aU bU p (UBar x t) U * (U.ofLp I - (UBar x t).ofLp I) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single I]
    · simp
    · intro K _ hKI; simp [hKI]
    · intro hI; exact absurd (Finset.mem_univ I) hI
  simp_rw [hproj, hinner, mul_comm (𝒟.gradD _ _), mul_comm (𝒟.valD.ofLp _)]

/-- At the zero dual jet $\mathcal{D} = (0, 0, 0)$ with $a_U > 0$, $b_U \ge 0$, and $p > 2$,
$U = \bar{U}(x, t)$ is the unique solution of $\frac{\partial \mathcal{L}_H}{\partial U}(U, 0,
x, t) = 0$. -/
theorem fderiv_dualLagrangian_shiftedPower_zero_jet_eq_zero_iff {N NStar : ℕ}
    (C : Matrix (Fin NStar) (Fin N) ℝ) (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    {aU bU p : ℝ} (haU : 0 < aU) (hbU : 0 ≤ bU) (hp : 2 < p)
    (UBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (U : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    fderiv ℝ (fun V ↦ dualLagrangian C flux G
        (fun W y s ↦ shiftedPowerPotential aU bU p (UBar y s) W) V 0 x t) U = 0 ↔
      U = UBar x t := by
  have hfun : (fun V ↦ dualLagrangian C flux G
      (fun W y s ↦ shiftedPowerPotential aU bU p (UBar y s) W) V 0 x t) =
      shiftedPowerPotential aU bU p (UBar x t) := by ext V; simp [dualLagrangian_apply]
  rw [hfun, (hasFDerivAt_shiftedPowerPotential aU bU hp (UBar x t) U).fderiv]
  let w := shiftedPowerScale aU bU p (UBar x t) U • (U - UBar x t)
  have hinner_zero : innerSL ℝ w = 0 ↔ w = 0 := by
    refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw]; simp⟩
    have hw0 : ⟪w, w⟫_ℝ = 0 := by
      simpa using congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L w) hw
    exact inner_self_eq_zero.mp hw0
  rw [hinner_zero]; exact shiftedPowerScale_smul_sub_eq_zero_iff haU hbU hp (UBar x t) U

/-- Dual existence and completeness theorem: if $\bar{U}$ is any $C^1$ solution of the primal
continuum-mechanics system and `uDtP` solves the shifted power-law DtP stationarity condition
($a_U > 0$, $b_U \ge 0$, $p > 2$), then `uDtP` recovers $\bar{U}$ along $D = 0$ and $D = 0$
satisfies `dualFirstVariation = 0` for every admissible $C^1$ variation $\delta D$. -/
theorem dual_zero_solution_of_primalSolution {N NStar : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) (C : Matrix (Fin NStar) (Fin N) ℝ)
    (flux : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin N))
    (B : Fin NStar → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (bdryPart : Fin NStar → Set (EuclideanSpace ℝ (Fin 3)))
    (hbdry : ∀ Γ, bdryPart Γ ⊆ frontier Ω) (hbdrym : ∀ Γ, MeasurableSet (bdryPart Γ))
    {aU bU p : ℝ} (haU : 0 < aU) (hbU : 0 ≤ bU) (hp : 2 < p)
    (UBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (hUBar : ContDiff ℝ 1 (uncurry UBar))
    (hsol : IsPrimalContinuumSolution Ω DΩ T C flux G U0 B bdryPart UBar)
    (hflux : ∀ Γ j, ContDiff ℝ 1 (flux Γ j))
    (hG : ∀ Γ, Continuous fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      G Γ q.1 q.2.1 q.2.2)
    (hU0 : Continuous U0) (hB : ∀ Γ j, Continuous (uncurry (B Γ j)))
    (uDtP : DualJet NStar → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin N))
    (hDtP : ∀ 𝒟 x t, fderiv ℝ (fun V ↦ dualLagrangian C flux G
      (fun W y s ↦ shiftedPowerPotential aU bU p (UBar y s) W) V 𝒟 x t) (uDtP 𝒟 x t) = 0) :
    (∀ x t, uDtP (dualJetOfField 0 x t) x t = UBar x t) ∧
      ∀ δD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin NStar),
        ContDiff ℝ 1 (uncurry δD) → (∀ Γ, ∀ x ∈ Ω, δD x T Γ = 0) →
        (∀ Γ, ∀ x ∈ frontier Ω, x ∉ bdryPart Γ → ∀ t ∈ Icc 0 T, δD x t Γ = 0) →
        dualFirstVariation Ω DΩ T C flux G U0 B bdryPart uDtP 0 δD = 0 := by
  have hrec : ∀ x t, uDtP (dualJetOfField 0 x t) x t = UBar x t := fun x t ↦ by
    rw [dualJetOfField_zero]
    exact (fderiv_dualLagrangian_shiftedPower_zero_jet_eq_zero_iff C flux G haU hbU hp UBar
      (uDtP 0 x t) x t).mp (hDtP 0 x t)
  refine ⟨hrec, fun δD hδD hδDT hδDbdry ↦ ?_⟩
  have hfun : (fun x t ↦ uDtP (dualJetOfField 0 x t) x t) = UBar := by ext x t I; rw [hrec x t]
  exact dualFirstVariation_eq_zero_of_primalSolution hDΩ hΩb hΩm hT C flux G U0 B bdryPart
    hbdry hbdrym uDtP 0 δD (hfun.symm ▸ hUBar) hδD hflux hG hU0 hB (hfun.symm ▸ hsol) hδDT hδDbdry

/-- Non-vacuous instantiation on the 3D unit ball $B(0, 1) \subset \mathbb{R}^3$: there exist a
non-constant smooth traveling-wave solution $\bar{U}$ of the primal continuum-mechanics IBVP on
$B(0, 1) \times (0, 1)$ and an explicit DtP mapping solving the shifted power-law stationarity
equation everywhere such that $D = 0$ recovers $\bar{U}$ and satisfies `dualFirstVariation = 0`. -/
theorem exists_nontrivial_dual_zero_solution_on_unitBall3 :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let DΩ : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
    ∃ (C : Matrix (Fin 1) (Fin 1) ℝ) (flux : Fin 1 → Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (G : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1))
      (B : Fin 1 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (bdryPart : Fin 1 → Set (EuclideanSpace ℝ (Fin 3)))
      (UBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 1))
      (uDtP : DualJet 1 → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 1)),
      IsGaussGreenBoundaryDomain Ω DΩ ∧ UBar 0 0 ≠ UBar 0 1 ∧
      IsPrimalContinuumSolution Ω DΩ 1 C flux G U0 B bdryPart UBar ∧
      (∀ 𝒟 x t, fderiv ℝ (fun V ↦ dualLagrangian C flux G
          (fun W y s ↦ shiftedPowerPotential 1 0 4 (UBar y s) W) V 𝒟 x t) (uDtP 𝒟 x t) = 0) ∧
      (∀ x t, uDtP (dualJetOfField 0 x t) x t = UBar x t) ∧
      (∀ δD : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 1),
        ContDiff ℝ 1 (uncurry δD) → (∀ Γ, ∀ x ∈ Ω, δD x 1 Γ = 0) →
        (∀ Γ, ∀ x ∈ frontier Ω, x ∉ bdryPart Γ → ∀ t ∈ Icc 0 1, δD x t Γ = 0) →
        dualFirstVariation Ω DΩ 1 C flux G U0 B bdryPart uDtP 0 δD = 0) := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let DΩ : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
  have hDΩ : IsGaussGreenBoundaryDomain Ω DΩ := isGaussGreenBoundaryDomain_ball3 0 zero_lt_one
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let flux : Fin 1 → Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ U ↦ U 0
  let G : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ _ _ ↦ 0
  let wave : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦ (∑ j : Fin 3, x j) - 3 * t
  let UBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun x t ↦ wave x t • EuclideanSpace.single 0 (1 : ℝ)
  let U0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) := fun x ↦ UBar x 0
  let B : Fin 1 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ x t ↦ wave x t
  let bdryPart : Fin 1 → Set (EuclideanSpace ℝ (Fin 3)) := fun _ ↦ frontier Ω
  let uDtP : DualJet 1 → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun 𝒟 x t ↦ UBar x t + (𝒟.dtD 0 + ∑ j : Fin 3, 𝒟.gradD 0 j) • EuclideanSpace.single 0 (1 : ℝ)
  have hUBar0 : ∀ x t, (UBar x t) 0 = wave x t := fun x t ↦ by simp [UBar]
  have hwave_smooth : ContDiff ℝ 1 (uncurry wave) := by
    change ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (∑ j : Fin 3, p.1 j) - 3 * p.2
    exact (ContDiff.sum fun j _ ↦ (EuclideanSpace.proj j :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_fst).sub
      (contDiff_const.mul contDiff_snd)
  have hUBar_smooth : ContDiff ℝ 1 (uncurry UBar) := hwave_smooth.smul contDiff_const
  have hsol : IsPrimalContinuumSolution Ω DΩ 1 C flux G U0 B bdryPart UBar := by
    refine ⟨fun Γ x _ t _ ↦ ?_, fun _ _ _ ↦ rfl, fun Γ x _ t _ ↦ ?_,
      fun x _ t _ ↦ (contDiff_timeSlice hUBar_smooth x).differentiable one_ne_zero t,
      fun _ _ x _ t _ ↦ ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
        (contDiff_spaceSlice hUBar_smooth t)).differentiable one_ne_zero x⟩
    · rw [Subsingleton.elim Γ 0, primalGovResidual_apply]
      have hdt : timePartial (fun y s ↦ UBar y s 0) x t = -3 := by
        simp only [timePartial_apply, hUBar0, wave]
        have hd : HasDerivAt (fun s : ℝ ↦ (∑ j : Fin 3, x j) - 3 * s) (0 - 3 * 1) t :=
          (hasDerivAt_const t (∑ j : Fin 3, x j)).sub
            (((hasFDerivAt_id t).const_mul (3 : ℝ)).hasDerivAt)
        simpa using hd.deriv
      have hdx : ∀ j : Fin 3, spatialPartial j (fun y ↦ flux 0 j (UBar y t)) x = 1 := fun j ↦ by
        simp only [spatialPartial_apply, flux, hUBar0, wave]
        have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (∑ k : Fin 3, y k) - 3 * t)
            ((∑ k : Fin 3, (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) - 0) x :=
          (HasFDerivAt.fun_sum fun k _ ↦
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).sub
            (hasFDerivAt_const (3 * t) x)
        rw [hf.fderiv, sub_zero, sum_apply]
        simp [EuclideanSpace.single]
      rw [Fin.sum_univ_one, hdt]; simp_rw [hdx]; simp [C, G]
    · rw [Subsingleton.elim Γ 0]; simp [flux, B, hUBar0]
  have hDtP : ∀ 𝒟 x t, fderiv ℝ (fun V ↦ dualLagrangian C flux G
      (fun W y s ↦ shiftedPowerPotential 1 0 4 (UBar y s) W) V 𝒟 x t) (uDtP 𝒟 x t) = 0 := by
    intro 𝒟 x t; ext δV
    have hcoord := fderiv_dualLagrangian_shiftedPower_coord C flux G 1 0 (by norm_num : (2 : ℝ) < 4)
      UBar (uDtP 𝒟 x t) 𝒟 x t
      (fun _ _ ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt)
      (fun _ ↦ differentiableAt_const 0) 0
    have hδV : δV = δV 0 • EuclideanSpace.single 0 (1 : ℝ) := by
      ext k; rw [Subsingleton.elim k 0]; simp
    rw [hδV, map_smul, hcoord]
    have hu0 : (uDtP 𝒟 x t) 0 - (UBar x t) 0 = 𝒟.dtD 0 + ∑ j : Fin 3, 𝒟.gradD 0 j := by
      simp [uDtP]
    have hfx : ∀ j : Fin 3, fderiv ℝ (flux 0 j) (uDtP 𝒟 x t) (EuclideanSpace.single 0 1) = 1 :=
      fun _ ↦ by
        change fderiv ℝ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (uDtP 𝒟 x t)
          (EuclideanSpace.single 0 1) = 1
        rw [(EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).fderiv]; simp
    have hGx : ∀ Γ, fderiv ℝ (fun V ↦ G Γ V x t) (uDtP 𝒟 x t) (EuclideanSpace.single 0 1) = 0 :=
      fun _ ↦ by simp [G]
    simp only [C, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, shiftedPowerScale_apply, zero_mul,
      add_zero, hfx, hGx, hu0, smul_eq_mul, zero_apply]; ring
  have hdual := dual_zero_solution_of_primalSolution hDΩ isBounded_ball isOpen_ball.measurableSet
    zero_le_one C flux G U0 B bdryPart (fun _ ↦ Subset.rfl)
    (fun _ ↦ isClosed_frontier.measurableSet) zero_lt_one le_rfl (by norm_num : (2 : ℝ) < 4)
    UBar hUBar_smooth hsol
    (fun _ _ ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff)
    (fun _ ↦ continuous_const) (contDiff_spaceSlice hUBar_smooth 0).continuous
    (fun _ _ ↦ hwave_smooth.continuous) uDtP hDtP
  refine ⟨C, flux, G, U0, B, bdryPart, UBar, uDtP, hDΩ, fun heq ↦ ?_, hsol, hDtP, hdual.1, hdual.2⟩
  have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq; simp [hUBar0, wave] at h01

end ShiftedPowerConsistency

/-! ### 4. Nonlinear elastostatics in first-order form and Appendix B -/

section ElastostaticsFirstOrder

/-- Packing of deformation $y \in \mathbb{R}^3$ and deformation gradient
$F \in \mathbb{R}^{3 \times 3}$ into $U = (y_1, y_2, y_3, F_{11}, \ldots, F_{33})$. -/
def elastostaticsPack (y : EuclideanSpace ℝ (Fin 3)) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 fun I : Fin 12 ↦ if h : I.val < 3 then y ⟨I.val, h⟩
    else F ⟨(I.val - 3) / 3, by omega⟩ ⟨(I.val - 3) % 3, by omega⟩

theorem elastostaticsPack_def : elastostaticsPack = fun y F ↦ WithLp.toLp 2 fun I : Fin 12 ↦
    if h : I.val < 3 then y ⟨I.val, h⟩
    else F ⟨(I.val - 3) / 3, by omega⟩ ⟨(I.val - 3) % 3, by omega⟩ := by rfl

@[simp, grind =] theorem elastostaticsPack_apply (y : EuclideanSpace ℝ (Fin 3))
    (F : Matrix (Fin 3) (Fin 3) ℝ) (I : Fin 12) : elastostaticsPack y F I =
      if h : I.val < 3 then y ⟨I.val, h⟩
      else F ⟨(I.val - 3) / 3, by omega⟩ ⟨(I.val - 3) % 3, by omega⟩ := by rfl

/-- Projection of the first three components $(U_1, U_2, U_3)$ from `EuclideanSpace ℝ (Fin 12)`. -/
def elastostaticsDisp (U : EuclideanSpace ℝ (Fin 12)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ U ⟨i.val, by omega⟩
theorem elastostaticsDisp_def :
    elastostaticsDisp = fun U ↦ WithLp.toLp 2 fun i : Fin 3 ↦ U ⟨i.val, by omega⟩ := by rfl
@[simp, grind =] theorem elastostaticsDisp_apply (U : EuclideanSpace ℝ (Fin 12)) (i : Fin 3) :
    elastostaticsDisp U i = U ⟨i.val, by omega⟩ := by rfl

/-- Projection of the $3 \times 3$ deformation gradient block $(U_4, \ldots, U_{12})$. -/
def elastostaticsGrad (U : EuclideanSpace ℝ (Fin 12)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ U ⟨3 + 3 * i.val + j.val, by omega⟩
theorem elastostaticsGrad_def : elastostaticsGrad = fun U ↦
    Matrix.of fun i j : Fin 3 ↦ U ⟨3 + 3 * i.val + j.val, by omega⟩ := by rfl
@[simp, grind =] theorem elastostaticsGrad_apply (U : EuclideanSpace ℝ (Fin 12)) (i j : Fin 3) :
    elastostaticsGrad U i j = U ⟨3 + 3 * i.val + j.val, by omega⟩ := by rfl

@[simp] theorem elastostaticsDisp_pack (y : EuclideanSpace ℝ (Fin 3))
    (F : Matrix (Fin 3) (Fin 3) ℝ) : elastostaticsDisp (elastostaticsPack y F) = y := by
  ext i; simp [i.isLt]

@[simp] theorem elastostaticsGrad_pack (y : EuclideanSpace ℝ (Fin 3))
    (F : Matrix (Fin 3) (Fin 3) ℝ) : elastostaticsGrad (elastostaticsPack y F) = F := by
  ext i j
  simp [show ¬ (3 + 3 * i.val + j.val < 3) by omega,
    show (3 + 3 * i.val + j.val - 3) / 3 = i.val by omega,
    show (3 + 3 * i.val + j.val - 3) % 3 = j.val by omega]

@[simp] theorem elastostaticsPack_disp_grad (U : EuclideanSpace ℝ (Fin 12)) :
    elastostaticsPack (elastostaticsDisp U) (elastostaticsGrad U) = U := by
  ext I; by_cases hI : I.val < 3
  · simp [hI]
  · simp [hI, show 3 + 3 * ((I.val - 3) / 3) + (I.val - 3) % 3 = I.val by omega]

/-- Classical primal solution predicate for first-order nonlinear elastostatics on $\Omega$:
equilibrium $\partial_j \hat{P}_{ij}(F) = 0$, compatibility $\partial_j y_i - F_{ij} = 0$,
traction condition $\hat{P}_{ij}(F) n_j = p_i$ on $\partial\Omega_p$, Dirichlet condition
$y_i = y^{(b)}_i$ on $\partial\Omega_y$, and pointwise differentiability of $\hat{P}(F)_{ij}$
and $y$ on $\Omega$. -/
def IsElastostaticsPrimalSolution (Ω : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (Phat : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (pTraction yBdry : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ i : Fin 3, ∀ x ∈ Ω, (∑ j : Fin 3, spatialPartial j (fun z ↦ Phat (F z) i j) x) = 0) ∧
    (∀ i j : Fin 3, ∀ x ∈ Ω, spatialPartial j (fun z ↦ y z i) x - F x i j = 0) ∧
    (∀ i : Fin 3, ∀ x ∈ bdryTraction,
      (∑ j : Fin 3, Phat (F x) i j * DΩ.outwardNormal x j) = pTraction x i) ∧
    (∀ i : Fin 3, ∀ x ∈ bdryDisp, y x i = yBdry x i) ∧
    (∀ i j : Fin 3, ∀ x ∈ Ω, DifferentiableAt ℝ (fun z ↦ Phat (F z) i j) x) ∧
    (∀ x ∈ Ω, DifferentiableAt ℝ y x)

theorem isElastostaticsPrimalSolution_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (Phat : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (pTraction yBdry : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) :
    IsElastostaticsPrimalSolution Ω DΩ Phat pTraction yBdry bdryTraction bdryDisp =
      fun (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
          (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) ↦
        (∀ i : Fin 3, ∀ x ∈ Ω, (∑ j : Fin 3, spatialPartial j (fun z ↦ Phat (F z) i j) x) = 0) ∧
          (∀ i j : Fin 3, ∀ x ∈ Ω, spatialPartial j (fun z ↦ y z i) x - F x i j = 0) ∧
          (∀ i : Fin 3, ∀ x ∈ bdryTraction,
            (∑ j : Fin 3, Phat (F x) i j * DΩ.outwardNormal x j) = pTraction x i) ∧
          (∀ i : Fin 3, ∀ x ∈ bdryDisp, y x i = yBdry x i) ∧
          (∀ i j : Fin 3, ∀ x ∈ Ω, DifferentiableAt ℝ (fun z ↦ Phat (F z) i j) x) ∧
          (∀ x ∈ Ω, DifferentiableAt ℝ y x) := by rfl

@[grind =] theorem isElastostaticsPrimalSolution_iff (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (DΩ : GaussGreenBundle 3) (Phat : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (pTraction yBdry : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    IsElastostaticsPrimalSolution Ω DΩ Phat pTraction yBdry bdryTraction bdryDisp y F ↔
      (∀ i : Fin 3, ∀ x ∈ Ω, (∑ j : Fin 3, spatialPartial j (fun z ↦ Phat (F z) i j) x) = 0) ∧
        (∀ i j : Fin 3, ∀ x ∈ Ω, spatialPartial j (fun z ↦ y z i) x - F x i j = 0) ∧
        (∀ i : Fin 3, ∀ x ∈ bdryTraction,
          (∑ j : Fin 3, Phat (F x) i j * DΩ.outwardNormal x j) = pTraction x i) ∧
        (∀ i : Fin 3, ∀ x ∈ bdryDisp, y x i = yBdry x i) ∧
        (∀ i j : Fin 3, ∀ x ∈ Ω, DifferentiableAt ℝ (fun z ↦ Phat (F z) i j) x) ∧
        (∀ x ∈ Ω, DifferentiableAt ℝ y x) := by rfl

example :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ x) 0 ≠ EuclideanSpace.single 0 1 ∧
      IsElastostaticsPrimalSolution Ω (ballGaussGreenBundle3 0 1) id (fun x ↦ x) (fun x ↦ x)
        (frontier Ω) (frontier Ω) (fun x ↦ x) (fun _ ↦ 1) := by
  intro Ω
  refine ⟨fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h.symm), ?_⟩
  rw [isElastostaticsPrimalSolution_iff]
  refine ⟨fun i x _ ↦ ?_, fun i j x _ ↦ ?_, fun i x hx ↦ ?_, fun _ _ _ ↦ rfl,
    fun _ _ x _ ↦ differentiableAt_const _, fun x _ ↦ differentiableAt_id⟩
  · simp [spatialPartial_apply]
  · have hf : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i) x =
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv
    simp [spatialPartial_apply, hf, EuclideanSpace.single, Matrix.one_apply]
  · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_sphere_zero_iff_norm] at hx
    simp [ballGaussGreenBundle3_outwardNormal, hx, Matrix.one_apply]

/-- Row-major index $3 i + k \in \{0, \ldots, 8\}$ labelling the nine compatibility equations
$\Gamma = 4, \ldots, 12$ of Appendix B. -/
def elastostaticsRowIndex (i k : Fin 3) : Fin 9 := ⟨3 * i.val + k.val, by omega⟩
theorem elastostaticsRowIndex_def :
    elastostaticsRowIndex = fun i k : Fin 3 ↦ ⟨3 * i.val + k.val, by omega⟩ := by rfl
@[simp, grind =] theorem elastostaticsRowIndex_val (i k : Fin 3) :
    (elastostaticsRowIndex i k).val = 3 * i.val + k.val := by rfl

/-- Constant $9 \times 12 \times 3$ coefficient array $\mathcal{A}_{\Gamma I j}$ of Appendix B
($\Gamma = 4, \ldots, 12$ indexed by `γ : Fin 9`). -/
def elastostaticsA (γ : Fin 9) (I : Fin 12) (j : Fin 3) : ℝ :=
  if I.val = γ.val / 3 ∧ j.val = γ.val % 3 then 1 else 0
theorem elastostaticsA_def :
    elastostaticsA = fun γ I j ↦ if I.val = γ.val / 3 ∧ j.val = γ.val % 3 then 1 else 0 := by rfl
@[simp, grind =] theorem elastostaticsA_apply (γ : Fin 9) (I : Fin 12) (j : Fin 3) :
    elastostaticsA γ I j = if I.val = γ.val / 3 ∧ j.val = γ.val % 3 then 1 else 0 := by rfl

/-- Constant $9 \times 12$ diagonal augmentation matrix $\mathcal{B}_{\Gamma I}$ of Appendix B
($\Gamma = 4, \ldots, 12$ indexed by `γ : Fin 9`). -/
def elastostaticsB (γ : Fin 9) (I : Fin 12) : ℝ := if I.val = γ.val + 3 then 1 else 0
theorem elastostaticsB_def :
    elastostaticsB = fun γ I ↦ if I.val = γ.val + 3 then 1 else 0 := by rfl
@[simp, grind =] theorem elastostaticsB_apply (γ : Fin 9) (I : Fin 12) :
    elastostaticsB γ I = if I.val = γ.val + 3 then 1 else 0 := by rfl

private lemma sum_elastostaticsA_mul (γ : Fin 9) (f : Fin 12 → Fin 3 → ℝ) :
    (∑ I : Fin 12, ∑ j : Fin 3, elastostaticsA γ I j * f I j) =
      f ⟨γ.val / 3, by omega⟩ ⟨γ.val % 3, by omega⟩ := by
  let I₀ : Fin 12 := ⟨γ.val / 3, by omega⟩; let j₀ : Fin 3 := ⟨γ.val % 3, by omega⟩
  rw [Finset.sum_eq_single I₀ (fun I _ hI ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [elastostaticsA_apply, show I.val ≠ γ.val / 3 from fun h ↦ hI (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single j₀ (fun j _ hj ↦ by
      simp [elastostaticsA_apply, show j.val ≠ γ.val % 3 from fun h ↦ hj (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [elastostaticsA_apply, I₀, j₀]

private lemma sum_elastostaticsB_mul (γ : Fin 9) (g : Fin 12 → ℝ) :
    (∑ I : Fin 12, elastostaticsB γ I * g I) = g ⟨γ.val + 3, by omega⟩ := by
  let I₀ : Fin 12 := ⟨γ.val + 3, by omega⟩
  rw [Finset.sum_eq_single I₀ (fun I _ hI ↦ by
      simp [elastostaticsB_apply, show I.val ≠ γ.val + 3 from fun h ↦ hI (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [elastostaticsB_apply, I₀]

/-- Equivalence between the nine first-order compatibility equations
$\mathcal{A}_{\Gamma I j} \partial_j U_I - \mathcal{B}_{\Gamma I} U_I = 0$ ($\Gamma = 4, \ldots,
12$) and $\partial_j y_i - F_{ij} = 0$ ($i, j \in \{1, 2, 3\}$). -/
theorem elastostatics_firstOrder_iff (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∀ γ : Fin 9,
      (∑ I : Fin 12, ∑ j : Fin 3, elastostaticsA γ I j *
          spatialPartial j (fun z ↦ (elastostaticsPack (y z) (F z)) I) x) -
        (∑ I : Fin 12, elastostaticsB γ I * (elastostaticsPack (y x) (F x)) I) = 0) ↔
      (∀ i j : Fin 3, spatialPartial j (fun z ↦ y z i) x - F x i j = 0) := by
  have hrow : ∀ γ : Fin 9,
      (∑ I : Fin 12, ∑ j : Fin 3, elastostaticsA γ I j *
          spatialPartial j (fun z ↦ (elastostaticsPack (y z) (F z)) I) x) -
        (∑ I : Fin 12, elastostaticsB γ I * (elastostaticsPack (y x) (F x)) I) =
        spatialPartial ⟨γ.val % 3, by omega⟩ (fun z ↦ y z ⟨γ.val / 3, by omega⟩) x -
          F x ⟨γ.val / 3, by omega⟩ ⟨γ.val % 3, by omega⟩ := fun γ ↦ by
    rw [sum_elastostaticsA_mul, sum_elastostaticsB_mul]
    have hlt : γ.val / 3 < 3 := by omega
    have hfun : (fun z ↦ (elastostaticsPack (y z) (F z)) ⟨γ.val / 3, by omega⟩) =
        fun z ↦ y z ⟨γ.val / 3, hlt⟩ := by ext z; simp [hlt]
    have hF : (elastostaticsPack (y x) (F x)) ⟨γ.val + 3, by omega⟩ =
        F x ⟨γ.val / 3, hlt⟩ ⟨γ.val % 3, by omega⟩ := by simp [show ¬ (γ.val + 3 < 3) by omega]
    rw [hfun, hF]
  simp_rw [hrow]
  refine ⟨fun h i j ↦ ?_, fun h γ ↦ h ⟨γ.val / 3, by omega⟩ ⟨γ.val % 3, by omega⟩⟩
  have hγ := h (elastostaticsRowIndex i j)
  have hdiv : (⟨(elastostaticsRowIndex i j).val / 3, by omega⟩ : Fin 3) = i := by
    ext; simp [elastostaticsRowIndex_val]; omega
  have hmod : (⟨(elastostaticsRowIndex i j).val % 3, by omega⟩ : Fin 3) = j := by
    ext; simp [elastostaticsRowIndex_val]
  rwa [hdiv, hmod] at hγ

/-- On any boundary point with unit outward normal `‖n‖ = 1`, the three normal-component equations
`(y x i - yStar x i) * n j = 0` (`j = 0, 1, 2`) are equivalent to `y x i = yStar x i`. -/
theorem dirichlet_normal_product_eq_zero_iff
    (y yStar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (i : Fin 3) :
    (∀ j : Fin 3, (y x i - yStar x i) * n j = 0) ↔ y x i = yStar x i := by
  refine ⟨fun h ↦ ?_, fun h j ↦ by rw [h, sub_self, zero_mul]⟩; by_contra hne
  have hn0 : n = 0 := by ext j; exact (mul_eq_zero.mp (h j)).resolve_left (sub_ne_zero.mpr hne)
  rw [hn0, norm_zero] at hn; exact zero_ne_one hn

/-- Appendix B Dirichlet boundary flux encoding: for any displacement component `i : Fin 3`, unit
outward normal `‖n‖ = 1`, packed primal state `U = elastostaticsPack (y x) (F x)`, and boundary
array `yStarVec` whose `i`-th entry equals `yStar x i` (e.g., `yStarVec_I = 0` for `I ≠ i`), the
three normal-flux boundary equations for `k = 0, 1, 2` hold if and only if `y x i = yStar x i`. -/
theorem elastostatics_dirichlet_flux_iff
    (y yStar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (i : Fin 3)
    (yStarVec : EuclideanSpace ℝ (Fin 12)) (hyStar : yStarVec ⟨i.val, by omega⟩ = yStar x i) :
    (∀ k : Fin 3, (∑ I : Fin 12, ∑ j : Fin 3, elastostaticsA (elastostaticsRowIndex i k) I j *
        (elastostaticsPack (y x) (F x)) I * n j) = ∑ I : Fin 12, ∑ j : Fin 3,
        elastostaticsA (elastostaticsRowIndex i k) I j * yStarVec I * n j) ↔
      y x i = yStar x i := by
  have heval : ∀ (V : EuclideanSpace ℝ (Fin 12)) (k : Fin 3),
      (∑ I : Fin 12, ∑ j : Fin 3, elastostaticsA (elastostaticsRowIndex i k) I j * V I * n j) =
        V ⟨i.val, by omega⟩ * n k := fun V k ↦ by
    simp_rw [mul_assoc, sum_elastostaticsA_mul]
    rw [show (⟨(elastostaticsRowIndex i k).val / 3, by omega⟩ : Fin 12) = ⟨i.val, by omega⟩ from
        Fin.ext (by simp [elastostaticsRowIndex_val]; omega),
      show (⟨(elastostaticsRowIndex i k).val % 3, by omega⟩ : Fin 3) = k from
        Fin.ext (by simp [elastostaticsRowIndex_val])]
  have hpack_i : (elastostaticsPack (y x) (F x)) ⟨i.val, by omega⟩ = y x i := by simp [i.isLt]
  simp_rw [heval, hpack_i, hyStar, ← sub_eq_zero (b := yStar x i * n _), ← sub_mul]
  exact dirichlet_normal_product_eq_zero_iff y yStar x n hn i
end ElastostaticsFirstOrder
end Papers.arxiv_2310_03201
