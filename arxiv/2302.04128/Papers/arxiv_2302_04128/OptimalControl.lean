module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant R. Hecht, Eleonora M. Botta,
   "Particle Swarm Optimization-Based Co-State Initialization for Low-Thrust Minimum-Fuel
   Trajectory Optimization", arXiv:2302.04128, https://arxiv.org/abs/2302.04128. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2302_04128.CR3BP

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# Indirect Optimal Control and Energy-to-Fuel Homotopy for Low-Thrust CR3BP

Formalizes the indirect Pontryagin optimal control formulation, energy-to-fuel homotopy cost,
costate differential equations, primer-vector thrust direction, switching function and its gradient,
optimal throttling law, transversality nonnegativity of the mass costate, and piecewise-smooth
14-dimensional state-costate dynamics from Hecht and Botta (`arXiv:2302.04128`) in Lean with
standard axioms.

## Main declarations

- `packState`, `posPart`, `velPart`, `massPart`, `packStateCLM`: 7-dimensional spacecraft state
  $(\mathbf{r}, \mathbf{v}, m)$ in `EuclideanSpace ℝ (Fin 7)` and continuous linear projections.
- `packFullState`, `statePart`, `costatePart`, `packFullStateCLM`, `fullPosPart`, `fullVelPart`,
  `fullMassPart`, `fullPosCostate`, `fullVelCostate`, `fullMassCostate`: 14-dimensional augmented
  state-costate packing in `EuclideanSpace ℝ (Fin 14)` and continuous linear projections.
- `cr3bpStateDomain`, `cr3bpFullDomain`: open regular state and state-costate domains avoiding
  primary collisions, nonpositive mass, and vanishing velocity costate.
- `cr3bpCtrlDyn`, `admissibleCtrlSet`, `minFuelRunningCost`, `homotopyRunningCost`,
  `minFuelCost`, `homotopyCost`, `minFuelCost_eq_one_sub_final_mass`: controlled CR3BP dynamics,
  minimum-fuel and homotopy Bolza functionals, and the fuel-mass identity $J_{mf} = 1 - m(t_f)$.
- `cr3bpHamiltonian`, `costateRHS`, `hasFDerivAt_cr3bpHamiltonian_state`: Pontryagin Hamiltonian
  and verification that $-(\partial H / \partial \mathbf{x})^T$ equals the costate dynamics.
- `primerVector`, `optThrustDir`, `cr3bpHamiltonian_optThrustDir_le`,
  `cr3bpHamiltonian_optThrustDir_lt`: Lawden's primer vector and unique Hamiltonian minimization
  over unit thrust directions.
- `switchingFun`, `switchingGradVec`, `hasFDerivAt_switchingFun`, `contDiffOn_switchingFun`,
  `optThrottle`, `cr3bpHamiltonian_optCtrl_le`, `contDiffOn_optThrottle_interior`: switching
  function $S$, its exact 14D gradient, optimal throttling $u^*$, global Hamiltonian optimality,
  and smoothness on the interior homotopy band.
- `massCostate_nonneg_of_transversality`, `fullODERHSWithThrottle`, `fullODERHS`,
  `contDiffOn_fullODERHSWithThrottle`, `contDiffOn_fullODERHS_coast`,
  `contDiffOn_fullODERHS_fullThrust`, `contDiffOn_fullODERHS_interior`: transversality
  nonnegativity of $\lambda_m$ and $C^\infty$ smoothness of the 14D augmented ODE on each regime.
- `sampleFullState`: concrete Earth–Moon witness in `cr3bpFullDomain earthMoonMu` certifying joint
  non-vacuity of the regular domain, unit primer direction, and Hamiltonian optimality.

## Source correspondence

- Section 2.1, Eq. (1) (`ms.tex:107-115`): `cr3bpCtrlDyn`, `admissibleCtrlSet`.
- Section 2.2, Eqs. (6)–(27) (`ms.tex:130-219`): `minFuelCost`, `homotopyCost`,
  `cr3bpHamiltonian`, `costateRHS`, `primerVector`, `optThrustDir`, `switchingFun`,
  `optThrottle`, `massCostate_nonneg_of_transversality`, `fullODERHSWithThrottle`, `fullODERHS`.
- Section 3.3, Eq. (37) (`ms.tex:287`): `switchingGradVec`, `hasFDerivAt_switchingFun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_04128

open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

/-! ### 7-Dimensional State Packing and Projections -/

/-- Pack position $\mathbf{r}$, velocity $\mathbf{v}$, and mass $m$ into a 7-dimensional
Euclidean state vector in `EuclideanSpace ℝ (Fin 7)`. -/
def packState (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) : EuclideanSpace ℝ (Fin 7) :=
  !₂[r 0, r 1, r 2, v 0, v 1, v 2, m]

theorem packState_def (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    packState r v m = !₂[r 0, r 1, r 2, v 0, v 1, v 2, m] := rfl

@[simp, grind =] theorem packState_apply_zero (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    packState r v m 0 = r 0 := rfl

@[simp, grind =] theorem packState_apply_one (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    packState r v m 1 = r 1 := rfl

@[simp, grind =] theorem packState_apply_two (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    packState r v m 2 = r 2 := rfl

@[simp, grind =] theorem packState_apply_three (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    packState r v m 3 = v 0 := rfl

@[simp, grind =] theorem packState_apply_four (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    packState r v m 4 = v 1 := rfl

@[simp, grind =] theorem packState_apply_five (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    packState r v m 5 = v 2 := rfl

@[simp, grind =] theorem packState_apply_six (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    packState r v m 6 = m := rfl

/-- Continuous linear projection onto the 3D position block of a 7D state vector. -/
def posPart : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => vec3 (x 0) (x 1) (x 2)
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Continuous linear projection onto the 3D velocity block of a 7D state vector. -/
def velPart : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => vec3 (x 3) (x 4) (x 5)
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Continuous linear projection onto the scalar mass coordinate of a 7D state vector. -/
def massPart : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ :=
  EuclideanSpace.proj 6

theorem posPart_apply (x : EuclideanSpace ℝ (Fin 7)) :
    posPart x = vec3 (x 0) (x 1) (x 2) := rfl

theorem velPart_apply (x : EuclideanSpace ℝ (Fin 7)) :
    velPart x = vec3 (x 3) (x 4) (x 5) := rfl

@[simp, grind =] theorem posPart_apply_zero (x : EuclideanSpace ℝ (Fin 7)) :
    posPart x 0 = x 0 := rfl

@[simp, grind =] theorem posPart_apply_one (x : EuclideanSpace ℝ (Fin 7)) :
    posPart x 1 = x 1 := rfl

@[simp, grind =] theorem posPart_apply_two (x : EuclideanSpace ℝ (Fin 7)) :
    posPart x 2 = x 2 := rfl

@[simp, grind =] theorem velPart_apply_zero (x : EuclideanSpace ℝ (Fin 7)) :
    velPart x 0 = x 3 := rfl

@[simp, grind =] theorem velPart_apply_one (x : EuclideanSpace ℝ (Fin 7)) :
    velPart x 1 = x 4 := rfl

@[simp, grind =] theorem velPart_apply_two (x : EuclideanSpace ℝ (Fin 7)) :
    velPart x 2 = x 5 := rfl

@[grind =] theorem massPart_apply (x : EuclideanSpace ℝ (Fin 7)) :
    massPart x = x 6 := rfl

@[simp, grind =] theorem posPart_packState (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    posPart (packState r v m) = r := vec3_eta r

@[simp, grind =] theorem velPart_packState (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    velPart (packState r v m) = v := vec3_eta v

@[simp, grind =] theorem massPart_packState (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    massPart (packState r v m) = m := rfl

@[simp, grind =]
theorem packState_eta (x : EuclideanSpace ℝ (Fin 7)) :
    packState (posPart x) (velPart x) (massPart x) = x := by
  ext i; fin_cases i <;> rfl

theorem packState_ext {x₁ x₂ : EuclideanSpace ℝ (Fin 7)}
    (hr : posPart x₁ = posPart x₂) (hv : velPart x₁ = velPart x₂)
    (hm : massPart x₁ = massPart x₂) : x₁ = x₂ := by
  rw [← packState_eta x₁, ← packState_eta x₂, hr, hv, hm]

@[simp]
theorem packState_inj {r₁ v₁ r₂ v₂ : EuclideanSpace ℝ (Fin 3)} {m₁ m₂ : ℝ} :
    packState r₁ v₁ m₁ = packState r₂ v₂ m₂ ↔ r₁ = r₂ ∧ v₁ = v₂ ∧ m₁ = m₂ := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using congrArg posPart h
  · simpa using congrArg velPart h
  · simpa using congrArg massPart h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

@[simp, grind =] theorem packState_zero : packState 0 0 0 = 0 := by
  apply packState_ext <;> simp

@[simp, grind =]
theorem packState_add (r₁ v₁ r₂ v₂ : EuclideanSpace ℝ (Fin 3)) (m₁ m₂ : ℝ) :
    packState r₁ v₁ m₁ + packState r₂ v₂ m₂ = packState (r₁ + r₂) (v₁ + v₂) (m₁ + m₂) := by
  apply packState_ext <;> simp

@[simp, grind =]
theorem packState_sub (r₁ v₁ r₂ v₂ : EuclideanSpace ℝ (Fin 3)) (m₁ m₂ : ℝ) :
    packState r₁ v₁ m₁ - packState r₂ v₂ m₂ = packState (r₁ - r₂) (v₁ - v₂) (m₁ - m₂) := by
  apply packState_ext <;> simp

@[simp, grind =]
theorem packState_neg (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    -packState r v m = packState (-r) (-v) (-m) := by
  apply packState_ext <;> simp

@[simp, grind =]
theorem packState_smul (a : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    a • packState r v m = packState (a • r) (a • v) (a * m) := by
  apply packState_ext <;> simp [smul_eq_mul]

/-- Continuous linear map packaging `packState` on
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ`. -/
def packStateCLM :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  let L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 7) :=
    { toFun := fun p => packState p.1 p.2.1 p.2.2
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  ⟨L, L.continuous_of_finiteDimensional⟩

@[simp, grind =] theorem packStateCLM_apply (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    packStateCLM (r, v, m) = packState r v m := rfl

theorem inner_packState_eq (x y : EuclideanSpace ℝ (Fin 7)) :
    inner ℝ x y = inner ℝ (posPart x) (posPart y) + inner ℝ (velPart x) (velPart y) +
      massPart x * massPart y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_seven,
    Fin.sum_univ_three, posPart_apply_zero, posPart_apply_one, posPart_apply_two,
    velPart_apply_zero, velPart_apply_one, velPart_apply_two, massPart_apply]
  ring

@[simp, grind =]
theorem inner_packState (r₁ v₁ : EuclideanSpace ℝ (Fin 3)) (m₁ : ℝ)
    (r₂ v₂ : EuclideanSpace ℝ (Fin 3)) (m₂ : ℝ) :
    inner ℝ (packState r₁ v₁ m₁) (packState r₂ v₂ m₂) =
      inner ℝ r₁ r₂ + inner ℝ v₁ v₂ + m₁ * m₂ := by
  simp [inner_packState_eq]

theorem norm_sq_packState_eq (x : EuclideanSpace ℝ (Fin 7)) :
    ‖x‖ ^ 2 = ‖posPart x‖ ^ 2 + ‖velPart x‖ ^ 2 + massPart x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_packState_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← sq]

@[simp, grind =]
theorem norm_sq_packState (r v : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    ‖packState r v m‖ ^ 2 = ‖r‖ ^ 2 + ‖v‖ ^ 2 + m ^ 2 := by
  simp [norm_sq_packState_eq]

/-- Blockwise Fréchet derivative of a map valued in `packState`. -/
theorem hasFDerivAt_packState {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r v : H → EuclideanSpace ℝ (Fin 3)} {m : H → ℝ}
    {r' v' : H →L[ℝ] EuclideanSpace ℝ (Fin 3)} {m' : H →L[ℝ] ℝ} {x : H}
    (hr : HasFDerivAt r r' x) (hv : HasFDerivAt v v' x) (hm : HasFDerivAt m m' x) :
    HasFDerivAt (fun z => packState (r z) (v z) (m z))
      (packStateCLM.comp (r'.prod (v'.prod m'))) x :=
  (packStateCLM.hasFDerivAt.comp x (hr.prodMk (hv.prodMk hm))).congr_of_eventuallyEq
    (.of_forall fun _ => rfl)

/-- Blockwise time derivative of a curve in `EuclideanSpace ℝ (Fin 7)` via `packState`. -/
theorem hasDerivAt_packState {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ}
    {r' v' : EuclideanSpace ℝ (Fin 3)} {m' t : ℝ}
    (hr : HasDerivAt r r' t) (hv : HasDerivAt v v' t) (hm : HasDerivAt m m' t) :
    HasDerivAt (fun s => packState (r s) (v s) (m s)) (packState r' v' m') t := by
  simpa using (hasFDerivAt_packState hr.hasFDerivAt hv.hasFDerivAt hm.hasFDerivAt).hasDerivAt

/-! ### 14-Dimensional Augmented State-Costate Packing and Projections -/

/-- Pack 7D state $\mathbf{x}$ and 7D costate $\boldsymbol{\lambda}$ into a 14D Euclidean vector
in `EuclideanSpace ℝ (Fin 14)`. -/
def packFullState (x lam : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 14) :=
  WithLp.toLp 2 fun i : Fin 14 =>
    if h : (i : ℕ) < 7 then x ⟨i, h⟩ else lam ⟨(i : ℕ) - 7, by omega⟩

theorem packFullState_def (x lam : EuclideanSpace ℝ (Fin 7)) :
    packFullState x lam = WithLp.toLp 2 fun i : Fin 14 =>
      if h : (i : ℕ) < 7 then x ⟨i, h⟩ else lam ⟨(i : ℕ) - 7, by omega⟩ := rfl

@[simp, grind =]
theorem packFullState_apply_castAdd (x lam : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    packFullState x lam (Fin.castAdd 7 i) = x i := by
  simp [packFullState_def, i.isLt]

@[simp, grind =]
theorem packFullState_apply_natAdd (x lam : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    packFullState x lam (Fin.natAdd 7 i) = lam i := by
  simp [packFullState_def]

/-- Continuous linear projection onto the 7D physical state block of a 14D vector. -/
def statePart : EuclideanSpace ℝ (Fin 14) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  let L : EuclideanSpace ℝ (Fin 14) →ₗ[ℝ] EuclideanSpace ℝ (Fin 7) :=
    { toFun := fun y => WithLp.toLp 2 fun i : Fin 7 => y (Fin.castAdd 7 i)
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Continuous linear projection onto the 7D costate block of a 14D vector. -/
def costatePart : EuclideanSpace ℝ (Fin 14) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  let L : EuclideanSpace ℝ (Fin 14) →ₗ[ℝ] EuclideanSpace ℝ (Fin 7) :=
    { toFun := fun y => WithLp.toLp 2 fun i : Fin 7 => y (Fin.natAdd 7 i)
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  ⟨L, L.continuous_of_finiteDimensional⟩

theorem statePart_apply (y : EuclideanSpace ℝ (Fin 14)) :
    statePart y = WithLp.toLp 2 fun i : Fin 7 => y (Fin.castAdd 7 i) := rfl

theorem costatePart_apply (y : EuclideanSpace ℝ (Fin 14)) :
    costatePart y = WithLp.toLp 2 fun i : Fin 7 => y (Fin.natAdd 7 i) := rfl

@[simp, grind =] theorem statePart_apply_fin (y : EuclideanSpace ℝ (Fin 14)) (i : Fin 7) :
    statePart y i = y (Fin.castAdd 7 i) := rfl

@[simp, grind =] theorem costatePart_apply_fin (y : EuclideanSpace ℝ (Fin 14)) (i : Fin 7) :
    costatePart y i = y (Fin.natAdd 7 i) := rfl

@[simp, grind =] theorem statePart_packFullState (x lam : EuclideanSpace ℝ (Fin 7)) :
    statePart (packFullState x lam) = x := by ext i; simp

@[simp, grind =] theorem costatePart_packFullState (x lam : EuclideanSpace ℝ (Fin 7)) :
    costatePart (packFullState x lam) = lam := by ext i; simp

@[simp, grind =]
theorem packFullState_eta (y : EuclideanSpace ℝ (Fin 14)) :
    packFullState (statePart y) (costatePart y) = y := by
  ext i
  have h14 : (i : ℕ) < 14 := i.isLt
  by_cases hi : (i : ℕ) < 7
  · have heq : i = Fin.castAdd 7 (⟨i, hi⟩ : Fin 7) := by ext; rfl
    rw [heq, packFullState_apply_castAdd, statePart_apply_fin]
  · have heq : i = Fin.natAdd 7 (⟨(i : ℕ) - 7, by omega⟩ : Fin 7) := by
      ext; simp; omega
    rw [heq, packFullState_apply_natAdd, costatePart_apply_fin]

theorem packFullState_ext {y₁ y₂ : EuclideanSpace ℝ (Fin 14)}
    (hx : statePart y₁ = statePart y₂) (hlam : costatePart y₁ = costatePart y₂) : y₁ = y₂ := by
  rw [← packFullState_eta y₁, ← packFullState_eta y₂, hx, hlam]

@[simp]
theorem packFullState_inj {x₁ lam₁ x₂ lam₂ : EuclideanSpace ℝ (Fin 7)} :
    packFullState x₁ lam₁ = packFullState x₂ lam₂ ↔ x₁ = x₂ ∧ lam₁ = lam₂ :=
  ⟨fun h => ⟨by simpa using congrArg statePart h, by simpa using congrArg costatePart h⟩,
   fun ⟨hx, hl⟩ => by rw [hx, hl]⟩

@[simp, grind =] theorem packFullState_zero : packFullState 0 0 = 0 := by
  apply packFullState_ext <;> simp

@[simp, grind =]
theorem packFullState_add (x₁ lam₁ x₂ lam₂ : EuclideanSpace ℝ (Fin 7)) :
    packFullState x₁ lam₁ + packFullState x₂ lam₂ =
      packFullState (x₁ + x₂) (lam₁ + lam₂) := by
  apply packFullState_ext <;> simp

@[simp, grind =]
theorem packFullState_sub (x₁ lam₁ x₂ lam₂ : EuclideanSpace ℝ (Fin 7)) :
    packFullState x₁ lam₁ - packFullState x₂ lam₂ =
      packFullState (x₁ - x₂) (lam₁ - lam₂) := by
  apply packFullState_ext <;> simp

@[simp, grind =]
theorem packFullState_neg (x lam : EuclideanSpace ℝ (Fin 7)) :
    -packFullState x lam = packFullState (-x) (-lam) := by
  apply packFullState_ext <;> simp

@[simp, grind =]
theorem packFullState_smul (a : ℝ) (x lam : EuclideanSpace ℝ (Fin 7)) :
    a • packFullState x lam = packFullState (a • x) (a • lam) := by
  apply packFullState_ext <;> simp

/-- Continuous linear map packaging `packFullState` on
`EuclideanSpace ℝ (Fin 7) × EuclideanSpace ℝ (Fin 7)`. -/
def packFullStateCLM :
    EuclideanSpace ℝ (Fin 7) × EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 14) :=
  let L : EuclideanSpace ℝ (Fin 7) × EuclideanSpace ℝ (Fin 7) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 14) :=
    { toFun := fun p => packFullState p.1 p.2
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  ⟨L, L.continuous_of_finiteDimensional⟩

@[simp, grind =] theorem packFullStateCLM_apply (x lam : EuclideanSpace ℝ (Fin 7)) :
    packFullStateCLM (x, lam) = packFullState x lam := rfl

/-- Continuous linear projection onto the 3D position state of a 14D augmented vector. -/
def fullPosPart : EuclideanSpace ℝ (Fin 14) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  posPart.comp statePart

/-- Continuous linear projection onto the 3D velocity state of a 14D augmented vector. -/
def fullVelPart : EuclideanSpace ℝ (Fin 14) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  velPart.comp statePart

/-- Continuous linear projection onto the scalar mass state of a 14D augmented vector. -/
def fullMassPart : EuclideanSpace ℝ (Fin 14) →L[ℝ] ℝ := massPart.comp statePart

/-- Continuous linear projection onto the 3D position costate of a 14D augmented vector. -/
def fullPosCostate : EuclideanSpace ℝ (Fin 14) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  posPart.comp costatePart

/-- Continuous linear projection onto the 3D velocity costate of a 14D augmented vector. -/
def fullVelCostate : EuclideanSpace ℝ (Fin 14) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  velPart.comp costatePart

/-- Continuous linear projection onto the scalar mass costate of a 14D augmented vector. -/
def fullMassCostate : EuclideanSpace ℝ (Fin 14) →L[ℝ] ℝ := massPart.comp costatePart

theorem fullPosPart_def (y : EuclideanSpace ℝ (Fin 14)) :
    fullPosPart y = posPart (statePart y) := rfl
theorem fullVelPart_def (y : EuclideanSpace ℝ (Fin 14)) :
    fullVelPart y = velPart (statePart y) := rfl
theorem fullMassPart_def (y : EuclideanSpace ℝ (Fin 14)) :
    fullMassPart y = massPart (statePart y) := rfl
theorem fullPosCostate_def (y : EuclideanSpace ℝ (Fin 14)) :
    fullPosCostate y = posPart (costatePart y) := rfl
theorem fullVelCostate_def (y : EuclideanSpace ℝ (Fin 14)) :
    fullVelCostate y = velPart (costatePart y) := rfl
theorem fullMassCostate_def (y : EuclideanSpace ℝ (Fin 14)) :
    fullMassCostate y = massPart (costatePart y) := rfl

@[simp, grind =] theorem fullPosPart_packFullState (x lam : EuclideanSpace ℝ (Fin 7)) :
    fullPosPart (packFullState x lam) = posPart x := by simp [fullPosPart_def]

@[simp, grind =] theorem fullVelPart_packFullState (x lam : EuclideanSpace ℝ (Fin 7)) :
    fullVelPart (packFullState x lam) = velPart x := by simp [fullVelPart_def]

@[simp, grind =] theorem fullMassPart_packFullState (x lam : EuclideanSpace ℝ (Fin 7)) :
    fullMassPart (packFullState x lam) = massPart x := by simp [fullMassPart_def]

@[simp, grind =] theorem fullPosCostate_packFullState (x lam : EuclideanSpace ℝ (Fin 7)) :
    fullPosCostate (packFullState x lam) = posPart lam := by simp [fullPosCostate_def]

@[simp, grind =] theorem fullVelCostate_packFullState (x lam : EuclideanSpace ℝ (Fin 7)) :
    fullVelCostate (packFullState x lam) = velPart lam := by simp [fullVelCostate_def]

@[simp, grind =] theorem fullMassCostate_packFullState (x lam : EuclideanSpace ℝ (Fin 7)) :
    fullMassCostate (packFullState x lam) = massPart lam := by simp [fullMassCostate_def]

theorem inner_packFullState_eq (y z : EuclideanSpace ℝ (Fin 14)) :
    inner ℝ y z =
      inner ℝ (statePart y) (statePart z) + inner ℝ (costatePart y) (costatePart z) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simpa [statePart_apply_fin, costatePart_apply_fin] using
    Fin.sum_univ_add (fun i : Fin 14 => z i * y i) (a := 7) (b := 7)

@[simp, grind =]
theorem inner_packFullState (x₁ lam₁ x₂ lam₂ : EuclideanSpace ℝ (Fin 7)) :
    inner ℝ (packFullState x₁ lam₁) (packFullState x₂ lam₂) =
      inner ℝ x₁ x₂ + inner ℝ lam₁ lam₂ := by
  simp [inner_packFullState_eq]

theorem norm_sq_packFullState_eq (y : EuclideanSpace ℝ (Fin 14)) :
    ‖y‖ ^ 2 = ‖statePart y‖ ^ 2 + ‖costatePart y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_packFullState_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

@[simp, grind =]
theorem norm_sq_packFullState (x lam : EuclideanSpace ℝ (Fin 7)) :
    ‖packFullState x lam‖ ^ 2 = ‖x‖ ^ 2 + ‖lam‖ ^ 2 := by
  simp [norm_sq_packFullState_eq]

/-- Blockwise Fréchet derivative of a map valued in `packFullState`. -/
theorem hasFDerivAt_packFullState {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x lam : H → EuclideanSpace ℝ (Fin 7)} {x' lam' : H →L[ℝ] EuclideanSpace ℝ (Fin 7)} {y : H}
    (hx : HasFDerivAt x x' y) (hlam : HasFDerivAt lam lam' y) :
    HasFDerivAt (fun z => packFullState (x z) (lam z)) (packFullStateCLM.comp (x'.prod lam')) y :=
  (packFullStateCLM.hasFDerivAt.comp y (hx.prodMk hlam)).congr_of_eventuallyEq
    (.of_forall fun _ => rfl)

/-- Blockwise time derivative of a curve in `EuclideanSpace ℝ (Fin 14)` via `packFullState`. -/
theorem hasDerivAt_packFullState {x lam : ℝ → EuclideanSpace ℝ (Fin 7)}
    {x' lam' : EuclideanSpace ℝ (Fin 7)} {t : ℝ}
    (hx : HasDerivAt x x' t) (hlam : HasDerivAt lam lam' t) :
    HasDerivAt (fun s => packFullState (x s) (lam s)) (packFullState x' lam') t := by
  simpa using (hasFDerivAt_packFullState hx.hasFDerivAt hlam.hasFDerivAt).hasDerivAt

/-! ### Open Regular Domains -/

/-- Open regular 7D state domain avoiding primary singularities and nonpositive mass. -/
def cr3bpStateDomain (μ : ℝ) : Set (EuclideanSpace ℝ (Fin 7)) :=
  {x | posPart x ∈ cr3bpPosDomain μ ∧ 0 < massPart x}

theorem cr3bpStateDomain_def (μ : ℝ) :
    cr3bpStateDomain μ = {x | posPart x ∈ cr3bpPosDomain μ ∧ 0 < massPart x} := rfl

theorem mem_cr3bpStateDomain_iff {μ : ℝ} {x : EuclideanSpace ℝ (Fin 7)} :
    x ∈ cr3bpStateDomain μ ↔ posPart x ∈ cr3bpPosDomain μ ∧ 0 < massPart x := Iff.rfl

theorem isOpen_cr3bpStateDomain (μ : ℝ) : IsOpen (cr3bpStateDomain μ) :=
  ((isOpen_cr3bpPosDomain μ).preimage posPart.continuous).inter
    (isOpen_Ioi.preimage massPart.continuous)

/-- Open regular 14D state-costate domain avoiding primary collisions, nonpositive mass, and
vanishing velocity costate $\boldsymbol{\lambda}_v = 0$. -/
def cr3bpFullDomain (μ : ℝ) : Set (EuclideanSpace ℝ (Fin 14)) :=
  {y | statePart y ∈ cr3bpStateDomain μ ∧ fullVelCostate y ≠ 0}

theorem cr3bpFullDomain_def (μ : ℝ) :
    cr3bpFullDomain μ = {y | statePart y ∈ cr3bpStateDomain μ ∧ fullVelCostate y ≠ 0} := rfl

theorem mem_cr3bpFullDomain_iff {μ : ℝ} {y : EuclideanSpace ℝ (Fin 14)} :
    y ∈ cr3bpFullDomain μ ↔ statePart y ∈ cr3bpStateDomain μ ∧ fullVelCostate y ≠ 0 := Iff.rfl

theorem isOpen_cr3bpFullDomain (μ : ℝ) : IsOpen (cr3bpFullDomain μ) :=
  ((isOpen_cr3bpStateDomain μ).preimage statePart.continuous).inter
    (isOpen_ne.preimage fullVelCostate.continuous)

/-! ### Controlled Dynamics, Cost Functionals, and Fuel-Mass Identity -/

/-- Controlled low-thrust CR3BP state dynamics
$\mathbf{f}(\mathbf{x}, \hat{\boldsymbol{\alpha}}, u)$ in the synodic frame. -/
def cr3bpCtrlDyn (μ Tmax c : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 7) → (EuclideanSpace ℝ (Fin 3) × ℝ) → EuclideanSpace ℝ (Fin 7) :=
  fun _ x ctrl =>
    packState (velPart x)
      (gravCentrifugal μ (posPart x) + coriolisAccel (velPart x) +
        (ctrl.2 * Tmax / massPart x) • ctrl.1)
      (-(ctrl.2 * Tmax / c))

theorem cr3bpCtrlDyn_def (μ Tmax c : ℝ) :
    cr3bpCtrlDyn μ Tmax c = fun _ x ctrl =>
      packState (velPart x)
        (gravCentrifugal μ (posPart x) + coriolisAccel (velPart x) +
          (ctrl.2 * Tmax / massPart x) • ctrl.1)
        (-(ctrl.2 * Tmax / c)) := rfl

@[simp, grind =]
theorem cr3bpCtrlDyn_apply (μ Tmax c t : ℝ) (x : EuclideanSpace ℝ (Fin 7))
    (ctrl : EuclideanSpace ℝ (Fin 3) × ℝ) :
    cr3bpCtrlDyn μ Tmax c t x ctrl =
      packState (velPart x)
        (gravCentrifugal μ (posPart x) + coriolisAccel (velPart x) +
          (ctrl.2 * Tmax / massPart x) • ctrl.1)
        (-(ctrl.2 * Tmax / c)) := rfl

theorem posPart_cr3bpCtrlDyn (μ Tmax c t : ℝ) (x : EuclideanSpace ℝ (Fin 7))
    (ctrl : EuclideanSpace ℝ (Fin 3) × ℝ) :
    posPart (cr3bpCtrlDyn μ Tmax c t x ctrl) = velPart x := by simp

theorem velPart_cr3bpCtrlDyn (μ Tmax c t : ℝ) (x : EuclideanSpace ℝ (Fin 7))
    (ctrl : EuclideanSpace ℝ (Fin 3) × ℝ) :
    velPart (cr3bpCtrlDyn μ Tmax c t x ctrl) =
      gravCentrifugal μ (posPart x) + coriolisAccel (velPart x) +
        (ctrl.2 * Tmax / massPart x) • ctrl.1 := by simp

theorem massPart_cr3bpCtrlDyn (μ Tmax c t : ℝ) (x : EuclideanSpace ℝ (Fin 7))
    (ctrl : EuclideanSpace ℝ (Fin 3) × ℝ) :
    massPart (cr3bpCtrlDyn μ Tmax c t x ctrl) = -(ctrl.2 * Tmax / c) := by simp

/-- Admissible low-thrust control set $\{(\hat{\boldsymbol{\alpha}}, u) :
\|\hat{\boldsymbol{\alpha}}\| = 1,\, u \in [0, 1]\}$. -/
def admissibleCtrlSet : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {ctrl | ‖ctrl.1‖ = 1 ∧ ctrl.2 ∈ Set.Icc 0 1}

theorem admissibleCtrlSet_def :
    admissibleCtrlSet = {ctrl | ‖ctrl.1‖ = 1 ∧ ctrl.2 ∈ Set.Icc 0 1} := rfl

theorem mem_admissibleCtrlSet_iff {ctrl : EuclideanSpace ℝ (Fin 3) × ℝ} :
    ctrl ∈ admissibleCtrlSet ↔ ‖ctrl.1‖ = 1 ∧ ctrl.2 ∈ Set.Icc 0 1 := Iff.rfl

/-- Minimum-fuel running cost $L_{mf}(\mathbf{x}, \hat{\boldsymbol{\alpha}}, u) =
(T_{\max} / c) u$. -/
def minFuelRunningCost (Tmax c : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 7) → (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ :=
  fun _ _ ctrl => (Tmax / c) * ctrl.2

theorem minFuelRunningCost_def (Tmax c : ℝ) :
    minFuelRunningCost Tmax c = fun _ _ ctrl => (Tmax / c) * ctrl.2 := rfl

@[simp, grind =] theorem minFuelRunningCost_apply (Tmax c t : ℝ) (x : EuclideanSpace ℝ (Fin 7))
    (ctrl : EuclideanSpace ℝ (Fin 3) × ℝ) :
    minFuelRunningCost Tmax c t x ctrl = (Tmax / c) * ctrl.2 := rfl

/-- Energy-to-fuel homotopy running cost $L_\epsilon(\mathbf{x}, \hat{\boldsymbol{\alpha}}, u) =
(T_{\max} / c) [u - \epsilon u (1 - u)]$. -/
def homotopyRunningCost (Tmax c ε : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 7) → (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ :=
  fun _ _ ctrl => (Tmax / c) * (ctrl.2 - ε * ctrl.2 * (1 - ctrl.2))

theorem homotopyRunningCost_def (Tmax c ε : ℝ) :
    homotopyRunningCost Tmax c ε =
      fun _ _ ctrl => (Tmax / c) * (ctrl.2 - ε * ctrl.2 * (1 - ctrl.2)) := rfl

@[simp, grind =] theorem homotopyRunningCost_apply (Tmax c ε t : ℝ) (x : EuclideanSpace ℝ (Fin 7))
    (ctrl : EuclideanSpace ℝ (Fin 3) × ℝ) :
    homotopyRunningCost Tmax c ε t x ctrl = (Tmax / c) * (ctrl.2 - ε * ctrl.2 * (1 - ctrl.2)) := rfl

/-- Minimum-fuel cost functional $J_{mf} = \frac{T_{\max}}{c} \int_{t_i}^{t_f} u\,dt$. -/
def minFuelCost (Tmax c ti tf : ℝ) :
    (ℝ → EuclideanSpace ℝ (Fin 7)) → (ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ :=
  Dynamics.bolzaCost (minFuelRunningCost Tmax c) (fun _ => 0) ti tf

theorem minFuelCost_def (Tmax c ti tf : ℝ) :
    minFuelCost Tmax c ti tf =
      Dynamics.bolzaCost (minFuelRunningCost Tmax c) (fun _ => 0) ti tf := rfl

theorem minFuelCost_apply (Tmax c ti tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 7))
    (ctrl : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) :
    minFuelCost Tmax c ti tf x ctrl = ∫ t in ti..tf, (Tmax / c) * (ctrl t).2 := by
  simp [minFuelCost_def, Dynamics.bolzaCost_apply]

/-- Energy-to-fuel homotopy cost functional
$J = \frac{T_{\max}}{c} \int_{t_i}^{t_f} [u - \epsilon u (1 - u)]\,dt$. -/
def homotopyCost (Tmax c ε ti tf : ℝ) :
    (ℝ → EuclideanSpace ℝ (Fin 7)) → (ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ :=
  Dynamics.bolzaCost (homotopyRunningCost Tmax c ε) (fun _ => 0) ti tf

theorem homotopyCost_def (Tmax c ε ti tf : ℝ) :
    homotopyCost Tmax c ε ti tf =
      Dynamics.bolzaCost (homotopyRunningCost Tmax c ε) (fun _ => 0) ti tf := rfl

theorem homotopyCost_apply (Tmax c ε ti tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 7))
    (ctrl : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) :
    homotopyCost Tmax c ε ti tf x ctrl =
      ∫ t in ti..tf, (Tmax / c) * ((ctrl t).2 - ε * (ctrl t).2 * (1 - (ctrl t).2)) := by
  simp [homotopyCost_def, Dynamics.bolzaCost_apply]

theorem homotopyRunningCost_zero (Tmax c : ℝ) :
    homotopyRunningCost Tmax c 0 = minFuelRunningCost Tmax c := by
  ext; simp [homotopyRunningCost_apply, minFuelRunningCost_apply]

theorem homotopyCost_zero (Tmax c ti tf : ℝ) :
    homotopyCost Tmax c 0 ti tf = minFuelCost Tmax c ti tf := by
  ext; simp [homotopyCost_def, minFuelCost_def, homotopyRunningCost_zero]

/-- Along any trajectory whose scaled initial mass is $m(t_i) = 1$ and whose mass satisfies
$\dot{m} = -u T_{\max}/c$ off a finite breakpoint set, the minimum-fuel cost equals
$1 - m(t_f)$. -/
theorem minFuelCost_eq_one_sub_final_mass {Tmax c ti tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} {alpha : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    {F : Finset ℝ} (htitf : ti ≤ tf)
    (hcont : ContinuousOn (massPart ∘ x) (Set.Icc ti tf)) (hinit : massPart (x ti) = 1)
    (hint : IntervalIntegrable u MeasureTheory.volume ti tf)
    (hderiv : ∀ t ∈ Set.Ioo ti tf \ (F : Set ℝ),
      HasDerivAt (massPart ∘ x) (-(u t * Tmax / c)) t) :
    minFuelCost Tmax c ti tf x (fun t => (alpha t, u t)) = 1 - massPart (x tf) := by
  have hint_g : IntervalIntegrable (fun t => -(u t * Tmax / c)) MeasureTheory.volume ti tf := by
    have heq : (fun t => -(u t * Tmax / c)) = fun t => -(Tmax / c) * u t := by ext t; ring
    rw [heq]
    exact hint.const_mul (-(Tmax / c))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (γ := massPart ∘ x) (g := fun t => -(u t * Tmax / c))
    ((Set.uIcc_of_le htitf).symm ▸ hcont)
    (by rw [min_eq_left htitf, max_eq_right htitf]; exact hderiv) hint_g
  have hneg : ∫ t in ti..tf, -(u t * Tmax / c) = -(∫ t in ti..tf, (Tmax / c) * u t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hneg] at hftc
  rw [minFuelCost_apply]
  dsimp only [Function.comp_apply] at hftc
  linarith

/-! ### Pontryagin Hamiltonian and Costate Differential Equations -/

/-- Normal Pontryagin Hamiltonian for the energy-to-fuel homotopy problem in the CR3BP. -/
def cr3bpHamiltonian (μ Tmax c ε : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) →
      (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ :=
  Dynamics.pontryaginHamiltonian (cr3bpCtrlDyn μ Tmax c) (homotopyRunningCost Tmax c ε)

theorem cr3bpHamiltonian_def (μ Tmax c ε : ℝ) :
    cr3bpHamiltonian μ Tmax c ε =
      Dynamics.pontryaginHamiltonian (cr3bpCtrlDyn μ Tmax c) (homotopyRunningCost Tmax c ε) := rfl

theorem cr3bpHamiltonian_apply (μ Tmax c ε t : ℝ) (x lam : EuclideanSpace ℝ (Fin 7))
    (alpha : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    cr3bpHamiltonian μ Tmax c ε t x lam (alpha, u) =
      inner ℝ (posPart lam) (velPart x) +
        inner ℝ (velPart lam) (gravCentrifugal μ (posPart x) + coriolisAccel (velPart x)) +
        (u * Tmax / massPart x) * inner ℝ (velPart lam) alpha -
        massPart lam * (u * Tmax / c) +
        (Tmax / c) * (u - ε * u * (1 - u)) := by
  simp only [cr3bpHamiltonian_def, Dynamics.pontryaginHamiltonian_apply,
    homotopyRunningCost_apply, cr3bpCtrlDyn_apply, inner_packState_eq, posPart_packState,
    velPart_packState, massPart_packState, inner_add_right, inner_smul_right]
  ring

/-- Right-hand side of the costate differential equation
$\dot{\boldsymbol{\lambda}} = -(\partial H / \partial \mathbf{x})^T$. -/
def costateRHS (μ Tmax : ℝ) (x lam : EuclideanSpace ℝ (Fin 7))
    (alpha : EuclideanSpace ℝ (Fin 3)) (u : ℝ) : EuclideanSpace ℝ (Fin 7) :=
  packState
    (-(gravityJac μ (posPart x))ᵀ.toEuclideanLin (velPart lam))
    (-posPart lam - coriolisJacᵀ.toEuclideanLin (velPart lam))
    (u * Tmax / massPart x ^ 2 * inner ℝ (velPart lam) alpha)

theorem costateRHS_def (μ Tmax : ℝ) (x lam : EuclideanSpace ℝ (Fin 7))
    (alpha : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    costateRHS μ Tmax x lam alpha u =
      packState (-(gravityJac μ (posPart x))ᵀ.toEuclideanLin (velPart lam))
        (-posPart lam - coriolisJacᵀ.toEuclideanLin (velPart lam))
        (u * Tmax / massPart x ^ 2 * inner ℝ (velPart lam) alpha) := rfl

@[simp, grind =] theorem posPart_costateRHS (μ Tmax : ℝ) (x lam : EuclideanSpace ℝ (Fin 7))
    (alpha : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    posPart (costateRHS μ Tmax x lam alpha u) =
      -(gravityJac μ (posPart x))ᵀ.toEuclideanLin (velPart lam) := by simp [costateRHS_def]

@[simp, grind =] theorem velPart_costateRHS (μ Tmax : ℝ) (x lam : EuclideanSpace ℝ (Fin 7))
    (alpha : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    velPart (costateRHS μ Tmax x lam alpha u) =
      -posPart lam - coriolisJacᵀ.toEuclideanLin (velPart lam) := by simp [costateRHS_def]

@[simp, grind =] theorem massPart_costateRHS (μ Tmax : ℝ) (x lam : EuclideanSpace ℝ (Fin 7))
    (alpha : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    massPart (costateRHS μ Tmax x lam alpha u) =
      u * Tmax / massPart x ^ 2 * inner ℝ (velPart lam) alpha := by simp [costateRHS_def]

private lemma inner_toEuclideanLin_eq_transpose (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ w (M.toEuclideanLin v) = inner ℝ (Mᵀ.toEuclideanLin w) v := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- Exact Fréchet derivative of the Pontryagin Hamiltonian with respect to the 7D state
$\mathbf{x}$, establishing $\dot{\boldsymbol{\lambda}} = -(\partial H / \partial \mathbf{x})^T$.
-/
theorem hasFDerivAt_cr3bpHamiltonian_state {μ Tmax c ε t : ℝ}
    {x lam : EuclideanSpace ℝ (Fin 7)} {alpha : EuclideanSpace ℝ (Fin 3)} {u : ℝ}
    (hx : x ∈ cr3bpStateDomain μ) :
    HasFDerivAt (fun z => cr3bpHamiltonian μ Tmax c ε t z lam (alpha, u))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7)) (-costateRHS μ Tmax x lam alpha u))
      x := by
  obtain ⟨hr, hm_pos⟩ := (mem_cr3bpStateDomain_iff).mp hx
  have h1 := ((innerSL ℝ (posPart lam)).comp velPart).hasFDerivAt (x := x)
  have h2 := (innerSL ℝ (velPart lam)).hasFDerivAt.comp x
    ((hasFDerivAt_gravCentrifugal hr).comp x posPart.hasFDerivAt)
  have h3 := (innerSL ℝ (velPart lam)).hasFDerivAt.comp x
    ((hasFDerivAt_coriolisAccel (velPart x)).comp x velPart.hasFDerivAt)
  let K : ℝ := u * Tmax * inner ℝ (velPart lam) alpha
  have h4 := ((hasFDerivAt_inv hm_pos.ne').comp x massPart.hasFDerivAt).const_mul K
  have h5 := hasFDerivAt_const (𝕜 := ℝ) (massPart lam * (u * Tmax / c) -
    (Tmax / c) * (u - ε * u * (1 - u))) x
  have hsum := (((h1.add h2).add h3).add h4).sub h5
  convert hsum using 1
  · ext z
    rw [cr3bpHamiltonian_apply, inner_add_right]
    simp only [K, Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, innerSL_apply_apply, div_eq_mul_inv]
    ring
  · ext δ
    simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left, inner_packState_eq,
      posPart_costateRHS, velPart_costateRHS, massPart_costateRHS, add_apply,
      ContinuousLinearMap.comp_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul, sub_zero]
    rw [inner_toEuclideanLin_eq_transpose, inner_toEuclideanLin_eq_transpose,
      inner_sub_left, inner_neg_left]
    simp only [K, div_eq_mul_inv]; ring

theorem fderiv_cr3bpHamiltonian_state {μ Tmax c ε t : ℝ}
    {x lam : EuclideanSpace ℝ (Fin 7)} {alpha : EuclideanSpace ℝ (Fin 3)} {u : ℝ}
    (hx : x ∈ cr3bpStateDomain μ) :
    fderiv ℝ (fun z => cr3bpHamiltonian μ Tmax c ε t z lam (alpha, u)) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7)) (-costateRHS μ Tmax x lam alpha u) :=
  (hasFDerivAt_cr3bpHamiltonian_state hx).fderiv

/-! ### Primer Vector, Switching Function, and Optimal Controls -/

/-- Lawden's primer vector $-\boldsymbol{\lambda}_v$. -/
def primerVector (lv : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := -lv

theorem primerVector_def (lv : EuclideanSpace ℝ (Fin 3)) : primerVector lv = -lv := rfl

/-- Optimal unit thrust direction $\hat{\boldsymbol{\alpha}}^* = -\boldsymbol{\lambda}_v /
\|\boldsymbol{\lambda}_v\|$. -/
def optThrustDir (lv : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := -(‖lv‖⁻¹ • lv)

theorem optThrustDir_def (lv : EuclideanSpace ℝ (Fin 3)) :
    optThrustDir lv = -(‖lv‖⁻¹ • lv) := rfl

theorem norm_optThrustDir {lv : EuclideanSpace ℝ (Fin 3)} (hlv : lv ≠ 0) :
    ‖optThrustDir lv‖ = 1 := by
  rw [optThrustDir_def, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg lv)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hlv)]

theorem inner_self_optThrustDir (lv : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ lv (optThrustDir lv) = -‖lv‖ := by
  by_cases hlv : lv = 0
  · simp [hlv, optThrustDir_def]
  · have hnorm : ‖lv‖ ≠ 0 := norm_ne_zero_iff.mpr hlv
    rw [optThrustDir_def, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

private lemma norm_smul_add_sq {lv alpha : EuclideanSpace ℝ (Fin 3)} (halpha : ‖alpha‖ = 1) :
    ‖‖lv‖ • alpha + lv‖ ^ 2 = 2 * ‖lv‖ * (‖lv‖ + inner ℝ lv alpha) := by
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg lv), halpha, mul_one,
    inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  ring

private lemma nonneg_norm_add_inner_of_norm_one (lv : EuclideanSpace ℝ (Fin 3))
    {alpha : EuclideanSpace ℝ (Fin 3)} (halpha : ‖alpha‖ = 1) :
    0 ≤ ‖lv‖ + inner ℝ lv alpha := by
  have hcs := abs_real_inner_le_norm lv alpha
  rw [halpha, mul_one] at hcs
  linarith [neg_le_of_abs_le hcs]

private lemma pos_norm_add_inner_of_ne {lv alpha : EuclideanSpace ℝ (Fin 3)}
    (hlv : lv ≠ 0) (halpha : ‖alpha‖ = 1) (hne : alpha ≠ optThrustDir lv) :
    0 < ‖lv‖ + inner ℝ lv alpha := by
  have hnorm_pos : 0 < ‖lv‖ := norm_pos_iff.mpr hlv
  have hsum_ne : ‖lv‖ • alpha + lv ≠ 0 := fun heq => hne <| by
    have h1 : ‖lv‖ • alpha = -lv := eq_neg_of_add_eq_zero_left heq
    have h2 := congrArg (fun v => ‖lv‖⁻¹ • v) h1
    simpa [optThrustDir_def, smul_smul, inv_mul_cancel₀ hnorm_pos.ne'] using h2
  have hsq_pos : 0 < ‖‖lv‖ • alpha + lv‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)
  rw [norm_smul_add_sq halpha] at hsq_pos
  nlinarith

/-- Pointwise Hamiltonian minimization over unit thrust directions $\hat{\boldsymbol{\alpha}}$. -/
theorem cr3bpHamiltonian_optThrustDir_le {μ Tmax c ε t u : ℝ}
    {x lam : EuclideanSpace ℝ (Fin 7)} {alpha : EuclideanSpace ℝ (Fin 3)}
    (hu : 0 ≤ u) (hTmax : 0 < Tmax) (hm : 0 < massPart x) (halpha : ‖alpha‖ = 1) :
    cr3bpHamiltonian μ Tmax c ε t x lam (optThrustDir (velPart lam), u) ≤
      cr3bpHamiltonian μ Tmax c ε t x lam (alpha, u) := by
  rw [cr3bpHamiltonian_apply, cr3bpHamiltonian_apply, inner_self_optThrustDir]
  have hprod : 0 ≤ (u * Tmax / massPart x) * (‖velPart lam‖ + inner ℝ (velPart lam) alpha) :=
    mul_nonneg (div_nonneg (mul_nonneg hu hTmax.le) hm.le)
      (nonneg_norm_add_inner_of_norm_one (velPart lam) halpha)
  linarith

/-- Strict Hamiltonian inequality whenever $u > 0$, $\boldsymbol{\lambda}_v \ne 0$, and
$\hat{\boldsymbol{\alpha}} \ne \hat{\boldsymbol{\alpha}}^*$. -/
theorem cr3bpHamiltonian_optThrustDir_lt {μ Tmax c ε t u : ℝ}
    {x lam : EuclideanSpace ℝ (Fin 7)} {alpha : EuclideanSpace ℝ (Fin 3)}
    (hu : 0 < u) (hTmax : 0 < Tmax) (hm : 0 < massPart x)
    (hlv : velPart lam ≠ 0) (halpha : ‖alpha‖ = 1)
    (hne : alpha ≠ optThrustDir (velPart lam)) :
    cr3bpHamiltonian μ Tmax c ε t x lam (optThrustDir (velPart lam), u) <
      cr3bpHamiltonian μ Tmax c ε t x lam (alpha, u) := by
  rw [cr3bpHamiltonian_apply, cr3bpHamiltonian_apply, inner_self_optThrustDir]
  have hprod : 0 < (u * Tmax / massPart x) * (‖velPart lam‖ + inner ℝ (velPart lam) alpha) :=
    mul_pos (div_pos (mul_pos hu hTmax) hm) (pos_norm_add_inner_of_ne hlv halpha hne)
  linarith

/-- Minimum-fuel / homotopy switching function
$S = -(c / m)\|\boldsymbol{\lambda}_v\| - \lambda_m + 1$. -/
def switchingFun (c : ℝ) (x lam : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  -(c / massPart x) * ‖velPart lam‖ - massPart lam + 1

theorem switchingFun_def (c : ℝ) (x lam : EuclideanSpace ℝ (Fin 7)) :
    switchingFun c x lam = -(c / massPart x) * ‖velPart lam‖ - massPart lam + 1 := rfl

/-- Hamiltonian evaluated at the optimal thrust direction in terms of the switching function. -/
theorem cr3bpHamiltonian_optThrustDir_eq_switching {μ Tmax c ε t u : ℝ}
    {x lam : EuclideanSpace ℝ (Fin 7)} (hc : c ≠ 0) (hm : massPart x ≠ 0) :
    cr3bpHamiltonian μ Tmax c ε t x lam (optThrustDir (velPart lam), u) =
      inner ℝ (posPart lam) (velPart x) +
        inner ℝ (velPart lam) (gravCentrifugal μ (posPart x) + coriolisAccel (velPart x)) +
        (u * Tmax / c) * (switchingFun c x lam - ε + ε * u) := by
  rw [cr3bpHamiltonian_apply, inner_self_optThrustDir, switchingFun_def]
  field_simp; ring

/-- Analytical 14-dimensional gradient vector $(\partial S / \partial \mathbf{y})^T$ of the
switching function. -/
def switchingGradVec (c : ℝ) (y : EuclideanSpace ℝ (Fin 14)) : EuclideanSpace ℝ (Fin 14) :=
  packFullState
    (packState 0 0 ((c / fullMassPart y ^ 2) * ‖fullVelCostate y‖))
    (packState 0 (-(c / fullMassPart y) • (‖fullVelCostate y‖⁻¹ • fullVelCostate y)) (-1))

theorem switchingGradVec_def (c : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    switchingGradVec c y =
      packFullState
        (packState 0 0 ((c / fullMassPart y ^ 2) * ‖fullVelCostate y‖))
        (packState 0 (-(c / fullMassPart y) • (‖fullVelCostate y‖⁻¹ • fullVelCostate y)) (-1)) :=
  rfl

private lemma hasFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : w ≠ 0) :
    HasFDerivAt (fun x : E => ‖x‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
  have hsq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hw).ne'
  have hsqrt := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sqrt hsq
  have hnorm : Real.sqrt (‖w‖ ^ 2) = ‖w‖ := Real.sqrt_sq (norm_nonneg w)
  convert hsqrt using 1
  · ext x; exact (Real.sqrt_sq (norm_nonneg x)).symm
  · ext δ
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, hnorm]
    field_simp

/-- Exact Fréchet derivative of the switching function $S$ on the regular 14D domain. -/
theorem hasFDerivAt_switchingFun {μ c : ℝ} {y : EuclideanSpace ℝ (Fin 14)}
    (hy : y ∈ cr3bpFullDomain μ) :
    HasFDerivAt (fun z => switchingFun c (statePart z) (costatePart z))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 14)) (switchingGradVec c y)) y := by
  obtain ⟨hx_dom, hlv_ne⟩ := (mem_cr3bpFullDomain_iff).mp hy
  have hm_ne : fullMassPart y ≠ 0 := (mem_cr3bpStateDomain_iff.mp hx_dom).2.ne'
  have h_inv_m := ((hasFDerivAt_inv hm_ne).comp y fullMassPart.hasFDerivAt).const_mul (-c)
  have h_norm_lv := (hasFDerivAt_norm_of_ne_zero hlv_ne).comp y fullVelCostate.hasFDerivAt
  have hS := ((h_inv_m.mul h_norm_lv).sub fullMassCostate.hasFDerivAt).add
    (hasFDerivAt_const (1 : ℝ) y)
  convert hS using 1
  · ext z
    simp only [switchingFun_def, fullMassPart_def, fullVelCostate_def, fullMassCostate_def,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv]
    ring
  · ext δ
    rw [InnerProductSpace.toDual_apply_apply, switchingGradVec_def, inner_packFullState_eq,
      statePart_packFullState, costatePart_packFullState, inner_packState_eq, inner_packState_eq]
    simp only [posPart_packState, velPart_packState, massPart_packState, inner_zero_left,
      zero_add, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, innerSL_apply_apply,
      fullMassPart_def, fullVelCostate_def, fullMassCostate_def, Function.comp_apply, add_zero]
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    simp only [velPart_apply, massPart_apply]
    ring

theorem fderiv_switchingFun {μ c : ℝ} {y : EuclideanSpace ℝ (Fin 14)}
    (hy : y ∈ cr3bpFullDomain μ) :
    fderiv ℝ (fun z => switchingFun c (statePart z) (costatePart z)) y =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 14)) (switchingGradVec c y) :=
  (hasFDerivAt_switchingFun hy).fderiv

/-- Smoothness ($C^\infty$) of the switching function $S$ on the regular 14D domain. -/
theorem contDiffOn_switchingFun (μ c : ℝ) :
    ContDiffOn ℝ ∞ (fun y => switchingFun c (statePart y) (costatePart y)) (cr3bpFullDomain μ) := by
  intro y hy
  obtain ⟨hx_dom, hlv_ne⟩ := (mem_cr3bpFullDomain_iff).mp hy
  have hm_ne : fullMassPart y ≠ 0 := (mem_cr3bpStateDomain_iff.mp hx_dom).2.ne'
  have h_inv_m : ContDiffWithinAt ℝ ∞ (fun z => -(c / fullMassPart z)) (cr3bpFullDomain μ) y :=
    ((contDiffWithinAt_const (c := c)).div fullMassPart.contDiff.contDiffWithinAt hm_ne).neg
  have h_norm_lv : ContDiffWithinAt ℝ ∞ (fun z => ‖fullVelCostate z‖) (cr3bpFullDomain μ) y :=
    fullVelCostate.contDiff.contDiffWithinAt.norm ℝ hlv_ne
  have h_all : ContDiffWithinAt ℝ ∞
      (fun z => -(c / fullMassPart z) * ‖fullVelCostate z‖ - fullMassCostate z + 1)
      (cr3bpFullDomain μ) y :=
    ((h_inv_m.mul h_norm_lv).sub fullMassCostate.contDiff.contDiffWithinAt).add
      contDiffWithinAt_const
  refine h_all.congr (fun z _ => ?_) ?_ <;>
    simp [switchingFun_def, fullMassPart_def, fullVelCostate_def, fullMassCostate_def]

/-- Optimal thrust throttling factor $u^*(\epsilon, S)$ for the energy-to-fuel homotopy
($\epsilon > 0$) and minimum-fuel bang-bang control law ($\epsilon = 0$). -/
def optThrottle (ε S : ℝ) : ℝ :=
  if 0 < ε then max 0 (min 1 ((ε - S) / (2 * ε)))
  else if 0 < S then 0
  else if S < 0 then 1
  else 0

theorem optThrottle_def (ε S : ℝ) :
    optThrottle ε S =
      if 0 < ε then max 0 (min 1 ((ε - S) / (2 * ε)))
      else if 0 < S then 0
      else if S < 0 then 1
      else 0 := rfl

theorem optThrottle_mem_Icc (ε S : ℝ) : optThrottle ε S ∈ Set.Icc 0 1 := by
  rw [optThrottle_def]
  split_ifs
  · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem optThrottle_of_pos_of_gt {ε S : ℝ} (hε : 0 < ε) (hS : ε < S) :
    optThrottle ε S = 0 := by
  have hneg : (ε - S) / (2 * ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hmin : min 1 ((ε - S) / (2 * ε)) ≤ 0 := (min_le_right 1 _).trans hneg
  simp only [optThrottle_def, hε, ↓reduceIte, max_eq_left hmin]

theorem optThrottle_of_pos_of_mem_Icc {ε S : ℝ} (hε : 0 < ε) (hS₁ : -ε ≤ S) (hS₂ : S ≤ ε) :
    optThrottle ε S = (ε - S) / (2 * ε) := by
  have hge : 0 ≤ (ε - S) / (2 * ε) := div_nonneg (by linarith) (by linarith)
  have hle : (ε - S) / (2 * ε) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  simp only [optThrottle_def, hε, ↓reduceIte, min_eq_right hle, max_eq_right hge]

theorem optThrottle_of_pos_of_lt {ε S : ℝ} (hε : 0 < ε) (hS : S < -ε) :
    optThrottle ε S = 1 := by
  have hge : 1 ≤ (ε - S) / (2 * ε) := by rw [le_div_iff₀ (by linarith)]; linarith
  simp only [optThrottle_def, hε, ↓reduceIte, min_eq_left hge, max_eq_right zero_le_one]

theorem optThrottle_zero_of_pos {S : ℝ} (hS : 0 < S) : optThrottle 0 S = 0 := by
  simp [optThrottle_def, hS]

theorem optThrottle_zero_of_neg {S : ℝ} (hS : S < 0) : optThrottle 0 S = 1 := by
  have hnot : ¬ 0 < S := not_lt.mpr hS.le
  simp [optThrottle_def, hnot, hS]

theorem optThrottle_zero_zero : optThrottle 0 0 = 0 := by simp [optThrottle_def]

private lemma throttle_linear_term_nonneg {ε S u : ℝ} (hε : 0 ≤ ε) (hu : u ∈ Set.Icc 0 1) :
    0 ≤ (S - ε + 2 * ε * optThrottle ε S) * (u - optThrottle ε S) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rcases lt_trichotomy S 0 with hS | rfl | hS
    · rw [optThrottle_zero_of_neg hS]; nlinarith [hu.2]
    · simp [optThrottle_zero_zero]
    · rw [optThrottle_zero_of_pos hS]; nlinarith [hu.1]
  · by_cases hgt : ε < S
    · rw [optThrottle_of_pos_of_gt hε_pos hgt]; nlinarith [hu.1]
    · by_cases hlt : S < -ε
      · rw [optThrottle_of_pos_of_lt hε_pos hlt]; nlinarith [hu.2]
      · rw [optThrottle_of_pos_of_mem_Icc hε_pos (not_lt.mp hlt) (not_lt.mp hgt)]
        have hzero : S - ε + 2 * ε * ((ε - S) / (2 * ε)) = 0 := by field_simp; ring
        rw [hzero, zero_mul]

private lemma throttle_quad_diff_eq (Tmax c ε S u uStar : ℝ) :
    (u * Tmax / c) * (S - ε + ε * u) - (uStar * Tmax / c) * (S - ε + ε * uStar) =
      (Tmax / c) * ((S - ε + 2 * ε * uStar) * (u - uStar) + ε * (u - uStar) ^ 2) := by
  ring

/-- Global pointwise minimization of the Pontryagin Hamiltonian over `admissibleCtrlSet` by
`(optThrustDir (velPart lam), optThrottle ε (switchingFun c x lam))`. -/
theorem cr3bpHamiltonian_optCtrl_le {μ Tmax c ε t : ℝ}
    {x lam : EuclideanSpace ℝ (Fin 7)} {ctrl : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hε : ε ∈ Set.Icc 0 1) (hTmax : 0 < Tmax) (hc : 0 < c) (hm : 0 < massPart x)
    (hctrl : ctrl ∈ admissibleCtrlSet) :
    cr3bpHamiltonian μ Tmax c ε t x lam
        (optThrustDir (velPart lam), optThrottle ε (switchingFun c x lam)) ≤
      cr3bpHamiltonian μ Tmax c ε t x lam ctrl := by
  obtain ⟨halpha, hu⟩ := mem_admissibleCtrlSet_iff.mp hctrl
  have h1 := cr3bpHamiltonian_optThrustDir_le (μ := μ) (c := c) (ε := ε) (t := t)
    (lam := lam) hu.1 hTmax hm halpha
  refine le_trans ?_ h1
  rw [cr3bpHamiltonian_optThrustDir_eq_switching hc.ne' hm.ne',
    cr3bpHamiltonian_optThrustDir_eq_switching hc.ne' hm.ne']
  have hnonneg : 0 ≤ (Tmax / c) *
      ((switchingFun c x lam - ε + 2 * ε * optThrottle ε (switchingFun c x lam)) *
        (ctrl.2 - optThrottle ε (switchingFun c x lam)) +
      ε * (ctrl.2 - optThrottle ε (switchingFun c x lam)) ^ 2) :=
    mul_nonneg (div_pos hTmax hc).le
      (add_nonneg (throttle_linear_term_nonneg hε.1 hu) (mul_nonneg hε.1 (sq_nonneg _)))
  linarith [throttle_quad_diff_eq Tmax c ε (switchingFun c x lam) ctrl.2
    (optThrottle ε (switchingFun c x lam))]

/-- Strict Hamiltonian penalty whenever the throttling factor differs from `optThrottle` on
regular homotopy ($\epsilon > 0$) or non-singular minimum-fuel ($S \ne 0$) regimes. -/
theorem cr3bpHamiltonian_optCtrl_lt_of_ne_throttle {μ Tmax c ε t : ℝ}
    {x lam : EuclideanSpace ℝ (Fin 7)} {ctrl : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hε : ε ∈ Set.Icc 0 1) (hreg : 0 < ε ∨ (ε = 0 ∧ switchingFun c x lam ≠ 0))
    (hTmax : 0 < Tmax) (hc : 0 < c) (hm : 0 < massPart x)
    (hctrl : ctrl ∈ admissibleCtrlSet)
    (hne : ctrl.2 ≠ optThrottle ε (switchingFun c x lam)) :
    cr3bpHamiltonian μ Tmax c ε t x lam
        (optThrustDir (velPart lam), optThrottle ε (switchingFun c x lam)) <
      cr3bpHamiltonian μ Tmax c ε t x lam ctrl := by
  obtain ⟨halpha, hu⟩ := mem_admissibleCtrlSet_iff.mp hctrl
  have h1 := cr3bpHamiltonian_optThrustDir_le (μ := μ) (c := c) (ε := ε) (t := t)
    (lam := lam) hu.1 hTmax hm halpha
  refine lt_of_lt_of_le ?_ h1
  rw [cr3bpHamiltonian_optThrustDir_eq_switching hc.ne' hm.ne',
    cr3bpHamiltonian_optThrustDir_eq_switching hc.ne' hm.ne']
  have hgap : 0 < (switchingFun c x lam - ε + 2 * ε * optThrottle ε (switchingFun c x lam)) *
      (ctrl.2 - optThrottle ε (switchingFun c x lam)) +
      ε * (ctrl.2 - optThrottle ε (switchingFun c x lam)) ^ 2 := by
    rcases hreg with hε_pos | ⟨rfl, hS_ne⟩
    · have hlin := throttle_linear_term_nonneg (S := switchingFun c x lam) hε.1 hu
      have hsq : 0 < ε * (ctrl.2 - optThrottle ε (switchingFun c x lam)) ^ 2 :=
        mul_pos hε_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith
    · rcases lt_or_gt_of_ne hS_ne with hlt | hgt
      · rw [optThrottle_zero_of_neg hlt] at hne ⊢
        have hlt1 : ctrl.2 < 1 := lt_of_le_of_ne hu.2 hne
        nlinarith
      · rw [optThrottle_zero_of_pos hgt] at hne ⊢
        have hgt0 : 0 < ctrl.2 := lt_of_le_of_ne hu.1 hne.symm
        nlinarith
  have hpos := mul_pos (div_pos hTmax hc) hgap
  linarith [throttle_quad_diff_eq Tmax c ε (switchingFun c x lam) ctrl.2
    (optThrottle ε (switchingFun c x lam))]

/-- Uniqueness of the optimal throttling factor when $\epsilon > 0$ or $(\epsilon = 0 \land
S \ne 0)$. -/
theorem cr3bpHamiltonian_optCtrl_throttle_unique {μ Tmax c ε t : ℝ}
    {x lam : EuclideanSpace ℝ (Fin 7)} {ctrl : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hε : ε ∈ Set.Icc 0 1) (hreg : 0 < ε ∨ (ε = 0 ∧ switchingFun c x lam ≠ 0))
    (hTmax : 0 < Tmax) (hc : 0 < c) (hm : 0 < massPart x)
    (hctrl : ctrl ∈ admissibleCtrlSet)
    (hle : cr3bpHamiltonian μ Tmax c ε t x lam ctrl ≤
      cr3bpHamiltonian μ Tmax c ε t x lam
        (optThrustDir (velPart lam), optThrottle ε (switchingFun c x lam))) :
    ctrl.2 = optThrottle ε (switchingFun c x lam) := by
  by_contra hne
  exact absurd hle (not_le_of_gt (cr3bpHamiltonian_optCtrl_lt_of_ne_throttle
    hε hreg hTmax hc hm hctrl hne))

/-- Full uniqueness of the optimal control pair $(\hat{\boldsymbol{\alpha}}^*, u^*)$ when
$u^* > 0$, $\boldsymbol{\lambda}_v \ne 0$, and either $\epsilon > 0$ or
$(\epsilon = 0 \land S \ne 0)$. -/
theorem cr3bpHamiltonian_optCtrl_unique {μ Tmax c ε t : ℝ}
    {x lam : EuclideanSpace ℝ (Fin 7)} {ctrl : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hε : ε ∈ Set.Icc 0 1) (hreg : 0 < ε ∨ (ε = 0 ∧ switchingFun c x lam ≠ 0))
    (hu_pos : 0 < optThrottle ε (switchingFun c x lam))
    (hTmax : 0 < Tmax) (hc : 0 < c) (hm : 0 < massPart x) (hlv : velPart lam ≠ 0)
    (hctrl : ctrl ∈ admissibleCtrlSet)
    (hle : cr3bpHamiltonian μ Tmax c ε t x lam ctrl ≤
      cr3bpHamiltonian μ Tmax c ε t x lam
        (optThrustDir (velPart lam), optThrottle ε (switchingFun c x lam))) :
    ctrl = (optThrustDir (velPart lam), optThrottle ε (switchingFun c x lam)) := by
  have hu_eq : ctrl.2 = optThrottle ε (switchingFun c x lam) :=
    cr3bpHamiltonian_optCtrl_throttle_unique hε hreg hTmax hc hm hctrl hle
  have ha_eq : ctrl.1 = optThrustDir (velPart lam) := by
    by_contra hne_a
    have hlt := cr3bpHamiltonian_optThrustDir_lt (μ := μ) (c := c) (ε := ε) (t := t)
      hu_pos hTmax hm hlv (mem_admissibleCtrlSet_iff.mp hctrl).1 hne_a
    have hctrl_eq : (ctrl.1, optThrottle ε (switchingFun c x lam)) = ctrl :=
      Prod.ext rfl hu_eq.symm
    rw [hctrl_eq] at hlt
    linarith
  exact Prod.ext ha_eq hu_eq

/-- Smoothness ($C^\infty$) of `optThrottle ε` on the interior homotopy band $\{S : -\epsilon < S
< \epsilon\}$ for $\epsilon > 0$. -/
theorem contDiffOn_optThrottle_interior {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (optThrottle ε) {S | -ε < S ∧ S < ε} :=
  ((contDiff_const.sub contDiff_id).div_const (2 * ε)).contDiffOn.congr fun _ hS =>
    optThrottle_of_pos_of_mem_Icc hε hS.1.le hS.2.le

/-! ### Transversality Nonnegativity of $\lambda_m$ and 14-Dimensional Augmented ODE -/

private lemma antitoneOn_Icc_of_hasDerivAt_off_finset {f f' : ℝ → ℝ} (F : Finset ℝ) :
    ∀ {a b : ℝ}, ContinuousOn f (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b \ (F : Set ℝ), HasDerivAt f (f' t) t) →
      (∀ t ∈ Set.Ioo a b \ (F : Set ℝ), f' t ≤ 0) →
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → f y ≤ f x := by
  induction F using Finset.induction_on with
  | empty =>
    intro a b hcont hderiv hnonpos x hx y hy hxy
    exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b) hcont
      (fun t ht => (hderiv t (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
      (fun t ht => hnonpos t (by simpa [interior_Icc] using ht)) hx hy hxy
  | insert c F' _ ih =>
    intro a b hcont hderiv hnonpos x hx y hy hxy
    by_cases hcab : c ∈ Set.Ioo a b
    · have hsub_ac : Set.Ioo a c \ (F' : Set ℝ) ⊆
          Set.Ioo a b \ ((insert c F' : Finset ℝ) : Set ℝ) := fun t ht =>
        ⟨⟨ht.1.1, ht.1.2.trans hcab.2⟩, fun hm => by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hm) with rfl | htF
          · exact lt_irrefl _ ht.1.2
          · exact ht.2 (Finset.mem_coe.mpr htF)⟩
      have hsub_cb : Set.Ioo c b \ (F' : Set ℝ) ⊆
          Set.Ioo a b \ ((insert c F' : Finset ℝ) : Set ℝ) := fun t ht =>
        ⟨⟨hcab.1.trans ht.1.1, ht.1.2⟩, fun hm => by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hm) with rfl | htF
          · exact lt_irrefl _ ht.1.1
          · exact ht.2 (Finset.mem_coe.mpr htF)⟩
      have ih_ac := ih (hcont.mono (Set.Icc_subset_Icc_right hcab.2.le))
        (fun t ht => hderiv t (hsub_ac ht)) (fun t ht => hnonpos t (hsub_ac ht))
      have ih_cb := ih (hcont.mono (Set.Icc_subset_Icc_left hcab.1.le))
        (fun t ht => hderiv t (hsub_cb ht)) (fun t ht => hnonpos t (hsub_cb ht))
      by_cases hyc : y ≤ c
      · exact ih_ac x ⟨hx.1, hxy.trans hyc⟩ y ⟨hy.1, hyc⟩ hxy
      · have hcy : c ≤ y := (not_le.mp hyc).le
        by_cases hxc : x ≤ c
        · exact (ih_cb c ⟨le_rfl, hcab.2.le⟩ y ⟨hcy, hy.2⟩ hcy).trans
            (ih_ac x ⟨hx.1, hxc⟩ c ⟨hcab.1.le, le_rfl⟩ hxc)
        · exact ih_cb x ⟨(not_le.mp hxc).le, hx.2⟩ y ⟨hcy, hy.2⟩ hxy
    · have hsub : Set.Ioo a b \ (F' : Set ℝ) ⊆
          Set.Ioo a b \ ((insert c F' : Finset ℝ) : Set ℝ) := fun t ht =>
        ⟨ht.1, fun hm => by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hm) with rfl | htF
          · exact hcab ht.1
          · exact ht.2 (Finset.mem_coe.mpr htF)⟩
      exact ih hcont (fun t ht => hderiv t (hsub ht)) (fun t ht => hnonpos t (hsub ht))
        x hx y hy hxy

/-- Along any continuous mass costate trajectory satisfying $\lambda_m(t_f) = 0$ and
$\dot{\lambda}_m = -u T_{\max} \|\boldsymbol{\lambda}_v\| / m^2 \le 0$ off a finite
breakpoint set, $\lambda_m(t) \ge 0$ holds on the entire interval $[t_i, t_f]$. -/
theorem massCostate_nonneg_of_transversality {ti tf Tmax : ℝ} {lamM u m lvNorm : ℝ → ℝ}
    {F : Finset ℝ} (htitf : ti ≤ tf)
    (hcont : ContinuousOn lamM (Set.Icc ti tf)) (hterm : lamM tf = 0) (hTmax : 0 ≤ Tmax)
    (hu : ∀ t ∈ Set.Ioo ti tf \ (F : Set ℝ), 0 ≤ u t)
    (hlv : ∀ t ∈ Set.Ioo ti tf \ (F : Set ℝ), 0 ≤ lvNorm t)
    (hderiv : ∀ t ∈ Set.Ioo ti tf \ (F : Set ℝ),
      HasDerivAt lamM (-(u t * Tmax / m t ^ 2) * lvNorm t) t) :
    ∀ t ∈ Set.Icc ti tf, 0 ≤ lamM t := by
  intro t ht
  have hanti := antitoneOn_Icc_of_hasDerivAt_off_finset F hcont hderiv
    (fun s hs => by
      have hus := hu s hs; have hlvs := hlv s hs
      have hpos : 0 ≤ u s * Tmax / m s ^ 2 * lvNorm s := by positivity
      linarith)
    t ht tf ⟨htitf, le_rfl⟩ ht.2
  linarith

/-- Right-hand side of the 14-dimensional augmented state-costate ODE for an arbitrary fixed or
evaluated throttle factor $u$. -/
def fullODERHSWithThrottle (μ Tmax c : ℝ) (u : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    EuclideanSpace ℝ (Fin 14) :=
  packFullState
    (cr3bpCtrlDyn μ Tmax c 0 (statePart y) (optThrustDir (fullVelCostate y), u))
    (costateRHS μ Tmax (statePart y) (costatePart y) (optThrustDir (fullVelCostate y)) u)

theorem fullODERHSWithThrottle_def (μ Tmax c u : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    fullODERHSWithThrottle μ Tmax c u y =
      packFullState
        (cr3bpCtrlDyn μ Tmax c 0 (statePart y) (optThrustDir (fullVelCostate y), u))
        (costateRHS μ Tmax (statePart y) (costatePart y) (optThrustDir (fullVelCostate y)) u) :=
  rfl

theorem fullPosPart_fullODERHSWithThrottle (μ Tmax c u : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    fullPosPart (fullODERHSWithThrottle μ Tmax c u y) = fullVelPart y := by
  simp [fullODERHSWithThrottle_def, fullVelPart_def]

theorem fullVelPart_fullODERHSWithThrottle (μ Tmax c u : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    fullVelPart (fullODERHSWithThrottle μ Tmax c u y) =
      gravCentrifugal μ (fullPosPart y) + coriolisAccel (fullVelPart y) -
        ((u * Tmax) / (‖fullVelCostate y‖ * fullMassPart y)) • fullVelCostate y := by
  simp only [fullODERHSWithThrottle_def, fullVelPart_def, statePart_packFullState,
    cr3bpCtrlDyn_apply, velPart_packState, optThrustDir_def, fullPosPart_def,
    fullMassPart_def, fullVelCostate_def]
  rw [smul_neg, smul_smul, ← sub_eq_add_neg]
  congr 2
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem fullMassPart_fullODERHSWithThrottle (μ Tmax c u : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    fullMassPart (fullODERHSWithThrottle μ Tmax c u y) = -(u * Tmax / c) := by
  simp [fullODERHSWithThrottle_def]

theorem fullPosCostate_fullODERHSWithThrottle (μ Tmax c u : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    fullPosCostate (fullODERHSWithThrottle μ Tmax c u y) =
      -(gravityJac μ (fullPosPart y))ᵀ.toEuclideanLin (fullVelCostate y) := by
  simp [fullODERHSWithThrottle_def, fullPosPart_def, fullVelCostate_def]

theorem fullVelCostate_fullODERHSWithThrottle (μ Tmax c u : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    fullVelCostate (fullODERHSWithThrottle μ Tmax c u y) =
      -fullPosCostate y - coriolisJacᵀ.toEuclideanLin (fullVelCostate y) := by
  simp [fullODERHSWithThrottle_def, fullPosCostate_def, fullVelCostate_def]

theorem fullMassCostate_fullODERHSWithThrottle (μ Tmax c u : ℝ)
    (y : EuclideanSpace ℝ (Fin 14)) :
    fullMassCostate (fullODERHSWithThrottle μ Tmax c u y) =
      -(‖fullVelCostate y‖ * u * Tmax / fullMassPart y ^ 2) := by
  simp only [fullODERHSWithThrottle_def, fullMassCostate_packFullState, massPart_costateRHS,
    fullMassPart_def, fullVelCostate_def]
  rw [inner_self_optThrustDir]; ring

/-- Closed-loop 14-dimensional state-costate ODE right-hand side substituting
$u^*(\epsilon, S(\mathbf{y}))$. -/
def fullODERHS (μ Tmax c ε : ℝ) (y : EuclideanSpace ℝ (Fin 14)) : EuclideanSpace ℝ (Fin 14) :=
  fullODERHSWithThrottle μ Tmax c (optThrottle ε (switchingFun c (statePart y) (costatePart y))) y

theorem fullODERHS_def (μ Tmax c ε : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    fullODERHS μ Tmax c ε y =
      fullODERHSWithThrottle μ Tmax c
        (optThrottle ε (switchingFun c (statePart y) (costatePart y))) y := rfl

private lemma contDiffOn_gravityJac (μ : ℝ) :
    ContDiffOn ℝ ∞ (fun r => (gravityJac μ r)ᵀ.toEuclideanLin.toContinuousLinearMap)
      (cr3bpPosDomain μ) := by
  intro r hr
  have hcd := (contDiffOn_gravCentrifugal μ).contDiffAt ((isOpen_cr3bpPosDomain μ).mem_nhds hr)
  refine (hcd.fderiv_right le_rfl).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
  filter_upwards [(isOpen_cr3bpPosDomain μ).mem_nhds hr] with z hz
  rw [gravityJac_transpose, fderiv_gravCentrifugal hz]

private lemma contDiffOn_fullODERHS_of_throttle {μ Tmax c : ℝ}
    {uFun : EuclideanSpace ℝ (Fin 14) → ℝ} {D : Set (EuclideanSpace ℝ (Fin 14))}
    (hD : D ⊆ cr3bpFullDomain μ) (hu : ContDiffOn ℝ ∞ uFun D)
    (hm_cd : ContDiffOn ℝ ∞ (fun y => -(uFun y * Tmax / c)) D) :
    ContDiffOn ℝ ∞ (fun y => fullODERHSWithThrottle μ Tmax c (uFun y) y) D := by
  have h_pos : Set.MapsTo fullPosPart D (cr3bpPosDomain μ) := fun y hy =>
    (mem_cr3bpStateDomain_iff.mp (mem_cr3bpFullDomain_iff.mp (hD hy)).1).1
  have hm_ne : ∀ y ∈ D, fullMassPart y ≠ 0 := fun y hy =>
    (mem_cr3bpStateDomain_iff.mp (mem_cr3bpFullDomain_iff.mp (hD hy)).1).2.ne'
  have hlv_ne : ∀ y ∈ D, fullVelCostate y ≠ 0 := fun y hy =>
    (mem_cr3bpFullDomain_iff.mp (hD hy)).2
  have h_norm_lv : ContDiffOn ℝ ∞ (fun y => ‖fullVelCostate y‖) D :=
    fullVelCostate.contDiff.contDiffOn.norm ℝ hlv_ne
  have h_den : ContDiffOn ℝ ∞ (fun y => ‖fullVelCostate y‖ * fullMassPart y) D :=
    h_norm_lv.mul fullMassPart.contDiff.contDiffOn
  have h_den_ne : ∀ y ∈ D, ‖fullVelCostate y‖ * fullMassPart y ≠ 0 := fun y hy =>
    mul_ne_zero (norm_ne_zero_iff.mpr (hlv_ne y hy)) (hm_ne y hy)
  have h_v := ((contDiffOn_gravCentrifugal μ).comp fullPosPart.contDiff.contDiffOn h_pos).add
    (contDiff_coriolisAccel.comp_contDiffOn fullVelPart.contDiff.contDiffOn) |>.sub
    (((hu.mul (contDiffOn_const (c := Tmax))).div h_den h_den_ne).smul
      fullVelCostate.contDiff.contDiffOn)
  have h_x := packStateCLM.contDiff.comp_contDiffOn
    (fullVelPart.contDiff.contDiffOn.prodMk (h_v.prodMk hm_cd))
  have h_lam_r := (((contDiffOn_gravityJac μ).comp fullPosPart.contDiff.contDiffOn h_pos).clm_apply
    fullVelCostate.contDiff.contDiffOn).neg
  have h_lam_v : ContDiffOn ℝ ∞
      (fun y => -fullPosCostate y - coriolisJacᵀ.toEuclideanLin (fullVelCostate y)) D :=
    fullPosCostate.contDiff.contDiffOn.neg.sub
      ((coriolisJacᵀ.toEuclideanLin.toContinuousLinearMap.comp
        fullVelCostate).contDiff.contDiffOn)
  have h_lam_m : ContDiffOn ℝ ∞
      (fun y => -(‖fullVelCostate y‖ * uFun y * Tmax / fullMassPart y ^ 2)) D :=
    (((h_norm_lv.mul hu).mul (contDiffOn_const (c := Tmax))).div
      (fullMassPart.contDiff.contDiffOn.pow 2) fun y hy => pow_ne_zero 2 (hm_ne y hy)).neg
  have h_lam := packStateCLM.contDiff.comp_contDiffOn (h_lam_r.prodMk (h_lam_v.prodMk h_lam_m))
  refine (packFullStateCLM.contDiff.comp_contDiffOn (h_x.prodMk h_lam)).congr fun y _ => ?_
  dsimp only [Function.comp_def]
  rw [packFullStateCLM_apply, packStateCLM_apply, packStateCLM_apply]
  apply packFullState_ext
  · apply packState_ext <;> simp only [statePart_packFullState, posPart_packState,
      velPart_packState, massPart_packState]
    · exact fullPosPart_fullODERHSWithThrottle μ Tmax c (uFun y) y
    · rw [← fullVelPart_def, fullVelPart_fullODERHSWithThrottle]; rfl
    · exact fullMassPart_fullODERHSWithThrottle μ Tmax c (uFun y) y
  · apply packState_ext <;> simp only [costatePart_packFullState, posPart_packState,
      velPart_packState, massPart_packState]
    · rw [← fullPosCostate_def, fullPosCostate_fullODERHSWithThrottle]; rfl
    · rw [← fullVelCostate_def, fullVelCostate_fullODERHSWithThrottle]
    · exact fullMassCostate_fullODERHSWithThrottle μ Tmax c (uFun y) y

/-- Smoothness ($C^\infty$) of the 14D augmented ODE right-hand side for any fixed throttle $u$ on
the regular domain `cr3bpFullDomain μ`. -/
theorem contDiffOn_fullODERHSWithThrottle (μ Tmax c u : ℝ) (hc : c ≠ 0) :
    ContDiffOn ℝ ∞ (fullODERHSWithThrottle μ Tmax c u) (cr3bpFullDomain μ) :=
  contDiffOn_fullODERHS_of_throttle Set.Subset.rfl contDiffOn_const
    ((contDiffOn_const.mul contDiffOn_const).div contDiffOn_const fun _ _ => hc).neg

/-- Smoothness ($C^\infty$) of the closed-loop 14D ODE on the coasting regime $\{S > \epsilon\}$
for $\epsilon \ge 0$. -/
theorem contDiffOn_fullODERHS_coast (μ Tmax c ε : ℝ) (hε : 0 ≤ ε) :
    ContDiffOn ℝ ∞ (fullODERHS μ Tmax c ε)
      {y ∈ cr3bpFullDomain μ | ε < switchingFun c (statePart y) (costatePart y)} := by
  refine (contDiffOn_fullODERHS_of_throttle (Tmax := Tmax) (c := c) (uFun := fun _ => (0 : ℝ))
    (Set.sep_subset (cr3bpFullDomain μ) _) contDiffOn_const contDiffOn_const).congr
    fun y hy => ?_
  rw [fullODERHS_def]
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [optThrottle_zero_of_pos hy.2]
  · rw [optThrottle_of_pos_of_gt hε_pos hy.2]

/-- Smoothness ($C^\infty$) of the closed-loop 14D ODE on the full-thrust regime $\{S < -\epsilon\}$
for $\epsilon \ge 0$. -/
theorem contDiffOn_fullODERHS_fullThrust (μ Tmax c ε : ℝ) (hε : 0 ≤ ε) :
    ContDiffOn ℝ ∞ (fullODERHS μ Tmax c ε)
      {y ∈ cr3bpFullDomain μ | switchingFun c (statePart y) (costatePart y) < -ε} := by
  refine (contDiffOn_fullODERHS_of_throttle (Tmax := Tmax) (c := c) (uFun := fun _ => (1 : ℝ))
    (Set.sep_subset (cr3bpFullDomain μ) _) contDiffOn_const contDiffOn_const).congr
    fun y hy => ?_
  rw [fullODERHS_def]
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [optThrottle_zero_of_neg (by simpa using hy.2)]
  · rw [optThrottle_of_pos_of_lt hε_pos hy.2]

/-- Smoothness ($C^\infty$) of the closed-loop 14D ODE on the interior homotopy regime
$\{-\epsilon < S < \epsilon\}$ for $\epsilon > 0$ and $c \ne 0$. -/
theorem contDiffOn_fullODERHS_interior (μ Tmax c ε : ℝ) (hε : 0 < ε) (hc : c ≠ 0) :
    ContDiffOn ℝ ∞ (fullODERHS μ Tmax c ε)
      {y ∈ cr3bpFullDomain μ |
        -ε < switchingFun c (statePart y) (costatePart y) ∧
          switchingFun c (statePart y) (costatePart y) < ε} := by
  let D : Set (EuclideanSpace ℝ (Fin 14)) :=
    {y ∈ cr3bpFullDomain μ |
      -ε < switchingFun c (statePart y) (costatePart y) ∧
        switchingFun c (statePart y) (costatePart y) < ε}
  have hD_sub : D ⊆ cr3bpFullDomain μ := Set.sep_subset (cr3bpFullDomain μ) _
  have hu : ContDiffOn ℝ ∞
      (fun y => (ε - switchingFun c (statePart y) (costatePart y)) / (2 * ε)) D :=
    (contDiffOn_const.sub ((contDiffOn_switchingFun μ c).mono hD_sub)).div_const (2 * ε)
  have hm_cd : ContDiffOn ℝ ∞
      (fun y => -((ε - switchingFun c (statePart y) (costatePart y)) / (2 * ε) * Tmax / c)) D :=
    ((hu.mul contDiffOn_const).div contDiffOn_const fun _ _ => hc).neg
  refine (contDiffOn_fullODERHS_of_throttle hD_sub hu hm_cd).congr fun y hy => ?_
  rw [fullODERHS_def, optThrottle_of_pos_of_mem_Icc hε hy.2.1.le hy.2.2.le]

/-! ### Non-Vacuity Earth–Moon Optimal Control Witness -/

/-- Non-degenerate Earth–Moon 14D state-costate witness with regular position
`sampleRegularPos`, positive unit mass, and nonzero velocity costate. -/
def sampleFullState : EuclideanSpace ℝ (Fin 14) :=
  packFullState
    (packState sampleRegularPos (vec3 0 (1 / 2) 0) 1)
    (packState (vec3 1 1 0) (vec3 1 0 0) (1 / 2))

theorem sampleFullState_def :
    sampleFullState =
      packFullState
        (packState sampleRegularPos (vec3 0 (1 / 2) 0) 1)
        (packState (vec3 1 1 0) (vec3 1 0 0) (1 / 2)) := rfl

theorem sampleFullState_mem_cr3bpFullDomain :
    sampleFullState ∈ cr3bpFullDomain earthMoonMu := by
  rw [mem_cr3bpFullDomain_iff, mem_cr3bpStateDomain_iff, sampleFullState_def]
  simp only [statePart_packFullState, posPart_packState, massPart_packState,
    fullVelCostate_packFullState, velPart_packState]
  refine ⟨⟨sampleRegularPos_mem_cr3bpPosDomain, zero_lt_one⟩, fun h => ?_⟩
  have h0 := congrArg (fun v => v 0) h
  simp at h0

theorem norm_optThrustDir_sampleFullState :
    ‖optThrustDir (fullVelCostate sampleFullState)‖ = 1 :=
  norm_optThrustDir (mem_cr3bpFullDomain_iff.mp sampleFullState_mem_cr3bpFullDomain).2

theorem cr3bpHamiltonian_optCtrl_le_sampleFullState {Tmax c ε t : ℝ}
    (hε : ε ∈ Set.Icc 0 1) (hTmax : 0 < Tmax) (hc : 0 < c)
    {ctrl : EuclideanSpace ℝ (Fin 3) × ℝ} (hctrl : ctrl ∈ admissibleCtrlSet) :
    cr3bpHamiltonian earthMoonMu Tmax c ε t (statePart sampleFullState)
        (costatePart sampleFullState)
        (optThrustDir (fullVelCostate sampleFullState),
          optThrottle ε
            (switchingFun c (statePart sampleFullState) (costatePart sampleFullState))) ≤
      cr3bpHamiltonian earthMoonMu Tmax c ε t (statePart sampleFullState)
        (costatePart sampleFullState) ctrl :=
  cr3bpHamiltonian_optCtrl_le hε hTmax hc
    (mem_cr3bpStateDomain_iff.mp
      (mem_cr3bpFullDomain_iff.mp sampleFullState_mem_cr3bpFullDomain).1).2
    hctrl

end

end Papers.arxiv_2302_04128
