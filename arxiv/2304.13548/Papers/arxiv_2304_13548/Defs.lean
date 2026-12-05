module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahad Al Basir, Jahangir Chowdhury, Delfim
   F. M. Torres, "Dynamics of a Double-Impulsive Control Model of Integrated Pest Management
   Using Perturbation Methods and Floquet Theory", arXiv:2304.13548 (v1),
   https://arxiv.org/abs/2304.13548, DOI: https://doi.org/10.3390/axioms12040391. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FinCases

/-!
# Double-Impulsive Integrated Pest Management Model: State Space, Schedule, and Periodic Orbits

This module formalizes under standard Lean axioms the canonical state space, biological
parameter regime, double-impulsive differential equation semantics, ordered impulse schedule,
periodic pesticide pulse profiles, pest-eradication trajectories, and stability definitions for
the five-compartment integrated pest management (IPM) model of Al Basir, Chowdhury, and Torres
(`arXiv:2304.13548v1`). Following standard left-continuous impulsive ODE convention on `(0, ∞)`,
initial data specify the post-initial right-hand limit `X(0⁺) = X₀`, interior impulses occur at
strictly positive multiples `n * τ₁` and `n * τ₂` (`n ≥ 1`), and simultaneous double impulses at
common multiples apply both pesticide jumps additively.

## Main declarations

- `Papers.arxiv_2304_13548.State`, `mkState`, `crop`, `susceptiblePest`, `infectedPest`,
  `biopesticide`, `chemPesticide`: five-dimensional Euclidean state carrier
  `EuclideanSpace ℝ (Fin 5)` with coordinate projections, extensionality, norm estimates, and
  coordinatewise characterizations of `Tendsto`, `ContinuousWithinAt`, `ContinuousOn`, and
  `HasDerivAt`.
- `Papers.arxiv_2304_13548.IPMParams`, `IPMParams.HasStandingAssumptions`: eighteen-parameter
  biological configuration and standing positivity/nonnegativity assumptions.
- `IPMParams.bioImpulseSet`, `IPMParams.chemImpulseSet`, `IPMParams.impulseSet`,
  `IPMParams.impulseJump`, `IPMParams.ipmDrift`, `IPMParams.IsSolutionFrom`,
  `IPMParams.IsSolution`: impulsive sets, jump vector, five-compartment drift field, and
  left-continuous right-limited solution predicates on `(0, ∞)`, together with full
  differentiability of `crop` across impulses (`IPMParams.IsSolutionFrom.hasDerivAt_crop`).
- `IPMParams.nextImpulse`, `IPMParams.impulseTime`, `IPMParams.sliceCurve`: strictly increasing
  enumeration of all impulse instants, unbounded linear growth, partition of `(0, ∞)` into
  half-open intervals `(t_k, t_{k+1}]`, and continuous slice extensions on `[t_k, t_{k+1}]`.
- `Papers.arxiv_2304_13548.periodicPulse`, `IPMParams.vStar`, `IPMParams.sStar`,
  `IPMParams.pestFreeOrbit`, `IPMParams.trivialPestFreeOrbit`: periodic impulsive decay profiles
  and exact verification that the crop-carrying-capacity and trivial pest-free trajectories
  solve the double-impulsive system.
- `IPMParams.IsLocallyStablePestFree`, `IPMParams.IsLocallyAsymptoticallyStablePestFree`,
  `IPMParams.IsGloballyAsymptoticallyStablePestFree`: Lyapunov, local asymptotic, and global
  asymptotic stability predicates around `pestFreeOrbit`.

## Source correspondence

- `\label{sec2}`, `\label{mod1}`: `State`, `IPMParams`, `IPMParams.HasStandingAssumptions`,
  `IPMParams.bioImpulseSet`, `IPMParams.chemImpulseSet`, `IPMParams.impulseJump`,
  `IPMParams.ipmDrift`, `IPMParams.IsSolutionFrom`, `IPMParams.IsSolution`,
  `IPMParams.nextImpulse`, `IPMParams.impulseTime`, `IPMParams.sliceCurve`.
- `\label{subsec3.2}`, `\label{mod7}`: `periodicPulse`, `IPMParams.vStar`,
  `IPMParams.sStar`, `IPMParams.vStarZeroPlus`, `IPMParams.sStarZeroPlus`,
  `IPMParams.pestFreeOrbit`, `IPMParams.pestFreeInitial`, `IPMParams.trivialPestFreeOrbit`,
  `IPMParams.isSolutionFrom_pestFreeOrbit`, `IPMParams.isSolutionFrom_trivialPestFreeOrbit`.
- `\label{subsec3.3}`: `IPMParams.IsLocallyStablePestFree`,
  `IPMParams.IsLocallyAsymptoticallyStablePestFree`,
  `IPMParams.IsGloballyAsymptoticallyStablePestFree`,
  `IPMParams.tendsto_sub_pestFreeOrbit_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Topology

namespace Papers.arxiv_2304_13548

/-! ## 1. Canonical Five-Compartment State Carrier -/

/-- Five-dimensional state space `EuclideanSpace ℝ (Fin 5)` for `(crop, susceptiblePest,
infectedPest, biopesticide, chemPesticide)`. -/
abbrev State : Type := EuclideanSpace ℝ (Fin 5)

/-- Constructs a five-compartment `State` vector `(x, y, z, v, s)` in `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def mkState (x y z v s : ℝ) : State := WithLp.toLp 2 ![x, y, z, v, s]

theorem mkState_def (x y z v s : ℝ) : mkState x y z v s = WithLp.toLp 2 ![x, y, z, v, s] := rfl
@[simp, grind =] theorem mkState_apply_zero (x y z v s : ℝ) : mkState x y z v s 0 = x := rfl
@[simp, grind =] theorem mkState_apply_one (x y z v s : ℝ) : mkState x y z v s 1 = y := rfl
@[simp, grind =] theorem mkState_apply_two (x y z v s : ℝ) : mkState x y z v s 2 = z := rfl
@[simp, grind =] theorem mkState_apply_three (x y z v s : ℝ) : mkState x y z v s 3 = v := rfl
@[simp, grind =] theorem mkState_apply_four (x y z v s : ℝ) : mkState x y z v s 4 = s := rfl

/-- Crop plant biomass coordinate `x = X 0`. -/
def crop (X : State) : ℝ := X 0
/-- Susceptible pest population coordinate `y = X 1`. -/
def susceptiblePest (X : State) : ℝ := X 1
/-- Infected pest population coordinate `z = X 2`. -/
def infectedPest (X : State) : ℝ := X 2
/-- Biopesticide (viral pathogen) concentration coordinate `v = X 3`. -/
def biopesticide (X : State) : ℝ := X 3
/-- Chemical pesticide concentration coordinate `s = X 4`. -/
def chemPesticide (X : State) : ℝ := X 4

theorem crop_def (X : State) : crop X = X 0 := rfl
theorem susceptiblePest_def (X : State) : susceptiblePest X = X 1 := rfl
theorem infectedPest_def (X : State) : infectedPest X = X 2 := rfl
theorem biopesticide_def (X : State) : biopesticide X = X 3 := rfl
theorem chemPesticide_def (X : State) : chemPesticide X = X 4 := rfl

@[simp, grind =] theorem crop_mkState (x y z v s : ℝ) : crop (mkState x y z v s) = x := rfl
@[simp, grind =] theorem susceptiblePest_mkState (x y z v s : ℝ) :
    susceptiblePest (mkState x y z v s) = y := rfl
@[simp, grind =] theorem infectedPest_mkState (x y z v s : ℝ) :
    infectedPest (mkState x y z v s) = z := rfl
@[simp, grind =] theorem biopesticide_mkState (x y z v s : ℝ) :
    biopesticide (mkState x y z v s) = v := rfl
@[simp, grind =] theorem chemPesticide_mkState (x y z v s : ℝ) :
    chemPesticide (mkState x y z v s) = s := rfl
@[simp, grind =] theorem crop_zero : crop 0 = 0 := rfl
@[simp, grind =] theorem susceptiblePest_zero : susceptiblePest 0 = 0 := rfl
@[simp, grind =] theorem infectedPest_zero : infectedPest 0 = 0 := rfl
@[simp, grind =] theorem biopesticide_zero : biopesticide 0 = 0 := rfl
@[simp, grind =] theorem chemPesticide_zero : chemPesticide 0 = 0 := rfl
@[simp, grind =] theorem crop_add (X Y : State) : crop (X + Y) = crop X + crop Y := rfl
@[simp, grind =] theorem susceptiblePest_add (X Y : State) :
    susceptiblePest (X + Y) = susceptiblePest X + susceptiblePest Y := rfl
@[simp, grind =] theorem infectedPest_add (X Y : State) :
    infectedPest (X + Y) = infectedPest X + infectedPest Y := rfl
@[simp, grind =] theorem biopesticide_add (X Y : State) :
    biopesticide (X + Y) = biopesticide X + biopesticide Y := rfl
@[simp, grind =] theorem chemPesticide_add (X Y : State) :
    chemPesticide (X + Y) = chemPesticide X + chemPesticide Y := rfl
@[simp, grind =] theorem crop_sub (X Y : State) : crop (X - Y) = crop X - crop Y := rfl
@[simp, grind =] theorem susceptiblePest_sub (X Y : State) :
    susceptiblePest (X - Y) = susceptiblePest X - susceptiblePest Y := rfl
@[simp, grind =] theorem infectedPest_sub (X Y : State) :
    infectedPest (X - Y) = infectedPest X - infectedPest Y := rfl
@[simp, grind =] theorem biopesticide_sub (X Y : State) :
    biopesticide (X - Y) = biopesticide X - biopesticide Y := rfl
@[simp, grind =] theorem chemPesticide_sub (X Y : State) :
    chemPesticide (X - Y) = chemPesticide X - chemPesticide Y := rfl
@[simp, grind =] theorem crop_neg (X : State) : crop (-X) = -crop X := rfl
@[simp, grind =] theorem susceptiblePest_neg (X : State) :
    susceptiblePest (-X) = -susceptiblePest X := rfl
@[simp, grind =] theorem infectedPest_neg (X : State) :
    infectedPest (-X) = -infectedPest X := rfl
@[simp, grind =] theorem biopesticide_neg (X : State) :
    biopesticide (-X) = -biopesticide X := rfl
@[simp, grind =] theorem chemPesticide_neg (X : State) :
    chemPesticide (-X) = -chemPesticide X := rfl
@[simp, grind =] theorem crop_smul (c : ℝ) (X : State) : crop (c • X) = c * crop X := rfl
@[simp, grind =] theorem susceptiblePest_smul (c : ℝ) (X : State) :
    susceptiblePest (c • X) = c * susceptiblePest X := rfl
@[simp, grind =] theorem infectedPest_smul (c : ℝ) (X : State) :
    infectedPest (c • X) = c * infectedPest X := rfl
@[simp, grind =] theorem biopesticide_smul (c : ℝ) (X : State) :
    biopesticide (c • X) = c * biopesticide X := rfl
@[simp, grind =] theorem chemPesticide_smul (c : ℝ) (X : State) :
    chemPesticide (c • X) = c * chemPesticide X := rfl

/-- Coordinatewise equality characterization for `State`. -/
theorem state_ext_iff {X Y : State} :
    X = Y ↔ crop X = crop Y ∧ susceptiblePest X = susceptiblePest Y ∧
      infectedPest X = infectedPest Y ∧ biopesticide X = biopesticide Y ∧
      chemPesticide X = chemPesticide Y :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩,
   fun ⟨h0, h1, h2, h3, h4⟩ ↦ by ext i; fin_cases i <;> assumption⟩

theorem state_ext {X Y : State} (h0 : crop X = crop Y)
    (h1 : susceptiblePest X = susceptiblePest Y) (h2 : infectedPest X = infectedPest Y)
    (h3 : biopesticide X = biopesticide Y) (h4 : chemPesticide X = chemPesticide Y) : X = Y :=
  state_ext_iff.mpr ⟨h0, h1, h2, h3, h4⟩

@[simp] theorem mkState_zero : mkState 0 0 0 0 0 = 0 := by rw [state_ext_iff]; simp
theorem mkState_add (x₁ y₁ z₁ v₁ s₁ x₂ y₂ z₂ v₂ s₂ : ℝ) :
    mkState (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) (v₁ + v₂) (s₁ + s₂) =
      mkState x₁ y₁ z₁ v₁ s₁ + mkState x₂ y₂ z₂ v₂ s₂ := by rw [state_ext_iff]; simp
theorem mkState_sub (x₁ y₁ z₁ v₁ s₁ x₂ y₂ z₂ v₂ s₂ : ℝ) :
    mkState (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) (v₁ - v₂) (s₁ - s₂) =
      mkState x₁ y₁ z₁ v₁ s₁ - mkState x₂ y₂ z₂ v₂ s₂ := by rw [state_ext_iff]; simp
theorem mkState_smul (c x y z v s : ℝ) :
    mkState (c * x) (c * y) (c * z) (c * v) (c * s) = c • mkState x y z v s := by
  rw [state_ext_iff]; simp

/-- Reconstructing any `State` from its five named biological coordinates. -/
@[simp] theorem mkState_eta (X : State) :
    mkState (crop X) (susceptiblePest X) (infectedPest X)
      (biopesticide X) (chemPesticide X) = X := by rw [state_ext_iff]; simp

/-- Characterization of `ODE.nonnegOrthant (Fin 5)` in terms of the five named coordinates. -/
theorem mem_nonnegOrthant_iff {X : State} :
    X ∈ ODE.nonnegOrthant (Fin 5) ↔ 0 ≤ crop X ∧ 0 ≤ susceptiblePest X ∧
      0 ≤ infectedPest X ∧ 0 ≤ biopesticide X ∧ 0 ≤ chemPesticide X := by
  rw [ODE.mem_nonnegOrthant_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ i ↦ by fin_cases i <;> assumption⟩

@[simp] theorem mkState_mem_nonnegOrthant_iff {x y z v s : ℝ} :
    mkState x y z v s ∈ ODE.nonnegOrthant (Fin 5) ↔
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ v ∧ 0 ≤ s := by rw [mem_nonnegOrthant_iff]; simp

/-- Euclidean squared norm of `X : State` as the sum of squares of its five coordinates. -/
theorem norm_sq_state (X : State) :
    ‖X‖ ^ 2 = crop X ^ 2 + susceptiblePest X ^ 2 + infectedPest X ^ 2 +
      biopesticide X ^ 2 + chemPesticide X ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]; rfl

theorem abs_crop_le_norm (X : State) : |crop X| ≤ ‖X‖ :=
  Real.norm_eq_abs (X 0) ▸ PiLp.norm_apply_le X 0
theorem abs_susceptiblePest_le_norm (X : State) : |susceptiblePest X| ≤ ‖X‖ :=
  Real.norm_eq_abs (X 1) ▸ PiLp.norm_apply_le X 1
theorem abs_infectedPest_le_norm (X : State) : |infectedPest X| ≤ ‖X‖ :=
  Real.norm_eq_abs (X 2) ▸ PiLp.norm_apply_le X 2
theorem abs_biopesticide_le_norm (X : State) : |biopesticide X| ≤ ‖X‖ :=
  Real.norm_eq_abs (X 3) ▸ PiLp.norm_apply_le X 3
theorem abs_chemPesticide_le_norm (X : State) : |chemPesticide X| ≤ ‖X‖ :=
  Real.norm_eq_abs (X 4) ▸ PiLp.norm_apply_le X 4

/-- Triangle-inequality upper bound on `‖X‖` by the `ℓ¹` sum of its coordinates. -/
theorem norm_state_le_sum_abs (X : State) :
    ‖X‖ ≤ |crop X| + |susceptiblePest X| + |infectedPest X| +
      |biopesticide X| + |chemPesticide X| := by
  have hsum : 0 ≤ |crop X| + |susceptiblePest X| + |infectedPest X| +
      |biopesticide X| + |chemPesticide X| := by positivity
  rw [← sq_le_sq₀ (norm_nonneg X) hsum, norm_sq_state]
  nlinarith [sq_abs (crop X), sq_abs (susceptiblePest X), sq_abs (infectedPest X),
    sq_abs (biopesticide X), sq_abs (chemPesticide X), abs_nonneg (crop X),
    abs_nonneg (susceptiblePest X), abs_nonneg (infectedPest X),
    abs_nonneg (biopesticide X), abs_nonneg (chemPesticide X)]

theorem norm_mkState_le (x y z v s : ℝ) :
    ‖mkState x y z v s‖ ≤ |x| + |y| + |z| + |v| + |s| := by
  simpa using norm_state_le_sum_abs (mkState x y z v s)

private noncomputable def stdBasisState (i : Fin 5) : State := EuclideanSpace.single i 1

private theorem state_eq_basis_sum (X : State) :
    X = crop X • stdBasisState 0 + susceptiblePest X • stdBasisState 1 +
      infectedPest X • stdBasisState 2 + biopesticide X • stdBasisState 3 +
      chemPesticide X • stdBasisState 4 := by
  ext j; fin_cases j <;> simp [stdBasisState, crop, susceptiblePest, infectedPest,
    biopesticide, chemPesticide]

@[fun_prop] theorem continuous_crop : Continuous crop :=
  (EuclideanSpace.proj (0 : Fin 5)).continuous
@[fun_prop] theorem continuous_susceptiblePest : Continuous susceptiblePest :=
  (EuclideanSpace.proj (1 : Fin 5)).continuous
@[fun_prop] theorem continuous_infectedPest : Continuous infectedPest :=
  (EuclideanSpace.proj (2 : Fin 5)).continuous
@[fun_prop] theorem continuous_biopesticide : Continuous biopesticide :=
  (EuclideanSpace.proj (3 : Fin 5)).continuous
@[fun_prop] theorem continuous_chemPesticide : Continuous chemPesticide :=
  (EuclideanSpace.proj (4 : Fin 5)).continuous

/-- Filter convergence in `State` is equivalent to convergence of all five coordinates. -/
theorem tendsto_state_iff {α : Type*} {f : α → State} {l : Filter α} {X : State} :
    Tendsto f l (𝓝 X) ↔
      Tendsto (fun a ↦ crop (f a)) l (𝓝 (crop X)) ∧
        Tendsto (fun a ↦ susceptiblePest (f a)) l (𝓝 (susceptiblePest X)) ∧
        Tendsto (fun a ↦ infectedPest (f a)) l (𝓝 (infectedPest X)) ∧
        Tendsto (fun a ↦ biopesticide (f a)) l (𝓝 (biopesticide X)) ∧
        Tendsto (fun a ↦ chemPesticide (f a)) l (𝓝 (chemPesticide X)) :=
  ⟨fun hf ↦ ⟨(continuous_crop.tendsto X).comp hf,
    (continuous_susceptiblePest.tendsto X).comp hf,
    (continuous_infectedPest.tendsto X).comp hf,
    (continuous_biopesticide.tendsto X).comp hf,
    (continuous_chemPesticide.tendsto X).comp hf⟩,
   fun ⟨h0, h1, h2, h3, h4⟩ ↦ by
    have hsum :=
      ((((h0.smul_const (stdBasisState 0)).add (h1.smul_const (stdBasisState 1))).add
        (h2.smul_const (stdBasisState 2))).add (h3.smul_const (stdBasisState 3))).add
        (h4.smul_const (stdBasisState 4))
    rw [← state_eq_basis_sum X] at hsum
    exact hsum.congr fun a ↦ (state_eq_basis_sum (f a)).symm⟩

theorem continuousWithinAt_state_iff {α : Type*} [TopologicalSpace α] {f : α → State}
    {s : Set α} {a : α} :
    ContinuousWithinAt f s a ↔
      ContinuousWithinAt (fun x ↦ crop (f x)) s a ∧
        ContinuousWithinAt (fun x ↦ susceptiblePest (f x)) s a ∧
        ContinuousWithinAt (fun x ↦ infectedPest (f x)) s a ∧
        ContinuousWithinAt (fun x ↦ biopesticide (f x)) s a ∧
        ContinuousWithinAt (fun x ↦ chemPesticide (f x)) s a := tendsto_state_iff

theorem continuousAt_state_iff {α : Type*} [TopologicalSpace α] {f : α → State} {a : α} :
    ContinuousAt f a ↔
      ContinuousAt (fun x ↦ crop (f x)) a ∧
        ContinuousAt (fun x ↦ susceptiblePest (f x)) a ∧
        ContinuousAt (fun x ↦ infectedPest (f x)) a ∧
        ContinuousAt (fun x ↦ biopesticide (f x)) a ∧
        ContinuousAt (fun x ↦ chemPesticide (f x)) a := tendsto_state_iff

theorem continuousOn_state_iff {α : Type*} [TopologicalSpace α] {f : α → State} {s : Set α} :
    ContinuousOn f s ↔
      ContinuousOn (fun x ↦ crop (f x)) s ∧
        ContinuousOn (fun x ↦ susceptiblePest (f x)) s ∧
        ContinuousOn (fun x ↦ infectedPest (f x)) s ∧
        ContinuousOn (fun x ↦ biopesticide (f x)) s ∧
        ContinuousOn (fun x ↦ chemPesticide (f x)) s := by
  simp only [ContinuousOn, continuousWithinAt_state_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2.1,
      fun x hx ↦ (h x hx).2.2.1, fun x hx ↦ (h x hx).2.2.2.1, fun x hx ↦ (h x hx).2.2.2.2⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ x hx ↦ ⟨h0 x hx, h1 x hx, h2 x hx, h3 x hx, h4 x hx⟩⟩

/-- `HasDerivAt` for `f : ℝ → State` is equivalent to `HasDerivAt` of its five coordinates. -/
theorem hasDerivAt_state_iff {f : ℝ → State} {f' : State} {t : ℝ} :
    HasDerivAt f f' t ↔
      HasDerivAt (fun s ↦ crop (f s)) (crop f') t ∧
        HasDerivAt (fun s ↦ susceptiblePest (f s)) (susceptiblePest f') t ∧
        HasDerivAt (fun s ↦ infectedPest (f s)) (infectedPest f') t ∧
        HasDerivAt (fun s ↦ biopesticide (f s)) (biopesticide f') t ∧
        HasDerivAt (fun s ↦ chemPesticide (f s)) (chemPesticide f') t := by
  constructor
  · intro hf
    have hcoord (i : Fin 5) : HasDerivAt (fun s ↦ f s i) (f' i) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
    exact ⟨hcoord 0, hcoord 1, hcoord 2, hcoord 3, hcoord 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have hsum :=
      ((((h0.smul_const (stdBasisState 0)).add (h1.smul_const (stdBasisState 1))).add
        (h2.smul_const (stdBasisState 2))).add (h3.smul_const (stdBasisState 3))).add
        (h4.smul_const (stdBasisState 4))
    rw [← state_eq_basis_sum f'] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ state_eq_basis_sum (f s))

/-! ## 2. Biological Parameters and Standing Assumptions -/

/-- The eighteen real parameters of the double-impulsive integrated pest management model. -/
@[ext]
structure IPMParams where
  /-- Intrinsic logistic growth rate $r$ of the crop biomass. -/
  r : ℝ
  /-- Environmental carrying capacity $k$ of the crop field. -/
  k : ℝ
  /-- Contact and consumption rate $\alpha$ between crop and susceptible pest. -/
  α : ℝ
  /-- Relative feeding factor $\phi$ of infected pests on crop biomass. -/
  φ : ℝ
  /-- Viral infection transmission rate $\lambda$ between biopesticide and susceptible pests. -/
  lmb : ℝ
  /-- Chemical pesticide induced mortality rate $m_1$ on susceptible pests. -/
  m₁ : ℝ
  /-- Chemical pesticide induced mortality rate $m_2$ on infected pests. -/
  m₂ : ℝ
  /-- Biomass conversion efficiency $c_1$ of susceptible pests consuming crop. -/
  c₁ : ℝ
  /-- Biomass conversion efficiency $c_2$ of infected pests consuming crop. -/
  c₂ : ℝ
  /-- Natural mortality rate $d$ of susceptible pests. -/
  d : ℝ
  /-- Additional disease-induced mortality rate $\delta$ of infected pests. -/
  δ : ℝ
  /-- Viral replication yield $\theta$ released upon lysis of infected pests. -/
  θ : ℝ
  /-- Natural decay (lysis/inactivation) rate $\gamma$ of biopesticide particles. -/
  γ : ℝ
  /-- Degradation rate $\mu$ of chemical pesticide concentration. -/
  μ : ℝ
  /-- Impulsive release strength $v_i$ of biopesticide at multiples of $\tau_1$. -/
  vᵢ : ℝ
  /-- Impulsive spray strength $s_i$ of chemical pesticide at multiples of $\tau_2$. -/
  sᵢ : ℝ
  /-- Time period $\tau_1$ between successive biopesticide applications. -/
  τ₁ : ℝ
  /-- Time period $\tau_2$ between successive chemical pesticide applications. -/
  τ₂ : ℝ

/-- Standing biological sign assumptions on the eighteen parameters of `IPMParams`. -/
def IPMParams.HasStandingAssumptions (p : IPMParams) : Prop :=
  0 < p.r ∧ 0 < p.k ∧ 0 ≤ p.α ∧ 0 ≤ p.φ ∧ 0 ≤ p.lmb ∧ 0 ≤ p.m₁ ∧ 0 ≤ p.m₂ ∧
    0 ≤ p.c₁ ∧ 0 ≤ p.c₂ ∧ 0 < p.d ∧ 0 ≤ p.δ ∧ 0 ≤ p.θ ∧ 0 < p.γ ∧ 0 < p.μ ∧
    0 ≤ p.vᵢ ∧ 0 ≤ p.sᵢ ∧ 0 < p.τ₁ ∧ 0 < p.τ₂

theorem IPMParams.hasStandingAssumptions_def (p : IPMParams) :
    p.HasStandingAssumptions = (0 < p.r ∧ 0 < p.k ∧ 0 ≤ p.α ∧ 0 ≤ p.φ ∧ 0 ≤ p.lmb ∧ 0 ≤ p.m₁ ∧
      0 ≤ p.m₂ ∧ 0 ≤ p.c₁ ∧ 0 ≤ p.c₂ ∧ 0 < p.d ∧ 0 ≤ p.δ ∧ 0 ≤ p.θ ∧ 0 < p.γ ∧ 0 < p.μ ∧
      0 ≤ p.vᵢ ∧ 0 ≤ p.sᵢ ∧ 0 < p.τ₁ ∧ 0 < p.τ₂) := rfl

theorem IPMParams.hasStandingAssumptions_iff {p : IPMParams} :
    p.HasStandingAssumptions ↔ 0 < p.r ∧ 0 < p.k ∧ 0 ≤ p.α ∧ 0 ≤ p.φ ∧ 0 ≤ p.lmb ∧ 0 ≤ p.m₁ ∧
      0 ≤ p.m₂ ∧ 0 ≤ p.c₁ ∧ 0 ≤ p.c₂ ∧ 0 < p.d ∧ 0 ≤ p.δ ∧ 0 ≤ p.θ ∧ 0 < p.γ ∧ 0 < p.μ ∧
      0 ≤ p.vᵢ ∧ 0 ≤ p.sᵢ ∧ 0 < p.τ₁ ∧ 0 < p.τ₂ := Iff.rfl

namespace IPMParams.HasStandingAssumptions

variable {p : IPMParams}

theorem r_pos (hp : p.HasStandingAssumptions) : 0 < p.r := hp.1
theorem k_pos (hp : p.HasStandingAssumptions) : 0 < p.k := hp.2.1
theorem α_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.α := hp.2.2.1
theorem φ_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.φ := hp.2.2.2.1
theorem lmb_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.lmb := hp.2.2.2.2.1
theorem m₁_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.m₁ := hp.2.2.2.2.2.1
theorem m₂_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.m₂ := hp.2.2.2.2.2.2.1
theorem c₁_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.c₁ := hp.2.2.2.2.2.2.2.1
theorem c₂_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.c₂ := hp.2.2.2.2.2.2.2.2.1
theorem d_pos (hp : p.HasStandingAssumptions) : 0 < p.d := hp.2.2.2.2.2.2.2.2.2.1
theorem δ_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.δ := hp.2.2.2.2.2.2.2.2.2.2.1
theorem θ_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.θ := hp.2.2.2.2.2.2.2.2.2.2.2.1
theorem γ_pos (hp : p.HasStandingAssumptions) : 0 < p.γ := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem μ_pos (hp : p.HasStandingAssumptions) : 0 < p.μ := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vᵢ_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.vᵢ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem sᵢ_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.sᵢ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem τ₁_pos (hp : p.HasStandingAssumptions) : 0 < p.τ₁ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem τ₂_pos (hp : p.HasStandingAssumptions) : 0 < p.τ₂ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem r_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.r := hp.r_pos.le
theorem r_ne_zero (hp : p.HasStandingAssumptions) : p.r ≠ 0 := hp.r_pos.ne'
theorem k_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.k := hp.k_pos.le
theorem k_ne_zero (hp : p.HasStandingAssumptions) : p.k ≠ 0 := hp.k_pos.ne'
theorem d_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.d := hp.d_pos.le
theorem d_add_δ_pos (hp : p.HasStandingAssumptions) : 0 < p.d + p.δ :=
  add_pos_of_pos_of_nonneg hp.d_pos hp.δ_nonneg
theorem d_add_δ_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.d + p.δ := hp.d_add_δ_pos.le
theorem γ_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.γ := hp.γ_pos.le
theorem γ_ne_zero (hp : p.HasStandingAssumptions) : p.γ ≠ 0 := hp.γ_pos.ne'
theorem μ_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.μ := hp.μ_pos.le
theorem μ_ne_zero (hp : p.HasStandingAssumptions) : p.μ ≠ 0 := hp.μ_pos.ne'
theorem τ₁_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.τ₁ := hp.τ₁_pos.le
theorem τ₁_ne_zero (hp : p.HasStandingAssumptions) : p.τ₁ ≠ 0 := hp.τ₁_pos.ne'
theorem τ₂_nonneg (hp : p.HasStandingAssumptions) : 0 ≤ p.τ₂ := hp.τ₂_pos.le
theorem τ₂_ne_zero (hp : p.HasStandingAssumptions) : p.τ₂ ≠ 0 := hp.τ₂_pos.ne'

theorem exp_neg_γ_τ₁_lt_one (hp : p.HasStandingAssumptions) : Real.exp (-p.γ * p.τ₁) < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hp.γ_pos) hp.τ₁_pos)
theorem exp_neg_μ_τ₂_lt_one (hp : p.HasStandingAssumptions) : Real.exp (-p.μ * p.τ₂) < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hp.μ_pos) hp.τ₂_pos)
theorem one_sub_exp_neg_γ_τ₁_pos (hp : p.HasStandingAssumptions) :
    0 < 1 - Real.exp (-p.γ * p.τ₁) := sub_pos.mpr hp.exp_neg_γ_τ₁_lt_one
theorem one_sub_exp_neg_μ_τ₂_pos (hp : p.HasStandingAssumptions) :
    0 < 1 - Real.exp (-p.μ * p.τ₂) := sub_pos.mpr hp.exp_neg_μ_τ₂_lt_one

end IPMParams.HasStandingAssumptions

/-! ## 3. Double-Impulsive Dynamics and Ordered Impulse Schedule -/

namespace IPMParams

/-- Strictly positive biopesticide release instants `{n * τ₁ | n ≥ 1}`. -/
def bioImpulseSet (p : IPMParams) : Set ℝ := {t : ℝ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * p.τ₁}
/-- Strictly positive chemical pesticide spray instants `{n * τ₂ | n ≥ 1}`. -/
def chemImpulseSet (p : IPMParams) : Set ℝ := {t : ℝ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * p.τ₂}
/-- Combined set of all impulsive control instants `bioImpulseSet ∪ chemImpulseSet`. -/
def impulseSet (p : IPMParams) : Set ℝ := p.bioImpulseSet ∪ p.chemImpulseSet

theorem bioImpulseSet_def (p : IPMParams) :
    p.bioImpulseSet = {t : ℝ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * p.τ₁} := rfl
theorem chemImpulseSet_def (p : IPMParams) :
    p.chemImpulseSet = {t : ℝ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * p.τ₂} := rfl
theorem impulseSet_def (p : IPMParams) : p.impulseSet = p.bioImpulseSet ∪ p.chemImpulseSet := rfl

@[simp, grind =] theorem mem_bioImpulseSet_iff {p : IPMParams} {t : ℝ} :
    t ∈ p.bioImpulseSet ↔ ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * p.τ₁ := Iff.rfl
@[simp, grind =] theorem mem_chemImpulseSet_iff {p : IPMParams} {t : ℝ} :
    t ∈ p.chemImpulseSet ↔ ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * p.τ₂ := Iff.rfl
@[simp, grind =] theorem mem_impulseSet_iff {p : IPMParams} {t : ℝ} :
    t ∈ p.impulseSet ↔ t ∈ p.bioImpulseSet ∨ t ∈ p.chemImpulseSet := Iff.rfl

/-- Simultaneous double impulses occur precisely at common positive multiples of `τ₁` and `τ₂`. -/
theorem mem_bioImpulseSet_inter_chemImpulseSet_iff {p : IPMParams} {t : ℝ} :
    t ∈ p.bioImpulseSet ∩ p.chemImpulseSet ↔
      ∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ t = (n₁ : ℝ) * p.τ₁ ∧ t = (n₂ : ℝ) * p.τ₂ :=
  ⟨fun ⟨⟨n₁, hn₁, ht₁⟩, ⟨n₂, hn₂, ht₂⟩⟩ ↦ ⟨n₁, n₂, hn₁, hn₂, ht₁, ht₂⟩,
    fun ⟨n₁, n₂, hn₁, hn₂, ht₁, ht₂⟩ ↦ ⟨⟨n₁, hn₁, ht₁⟩, ⟨n₂, hn₂, ht₂⟩⟩⟩

theorem bioImpulseSet_eq_chemImpulseSet_of_eq {p : IPMParams} (hτ : p.τ₁ = p.τ₂) :
    p.bioImpulseSet = p.chemImpulseSet := by ext t; simp [hτ]
theorem impulseSet_eq_bioImpulseSet_of_eq {p : IPMParams} (hτ : p.τ₁ = p.τ₂) :
    p.impulseSet = p.bioImpulseSet := by
  rw [impulseSet_def, bioImpulseSet_eq_chemImpulseSet_of_eq hτ, union_self]

theorem pos_of_mem_bioImpulseSet {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : t ∈ p.bioImpulseSet) : 0 < t := by
  rcases ht with ⟨n, hn, rfl⟩; exact mul_pos (Nat.cast_pos.mpr (by omega)) hp.τ₁_pos

theorem pos_of_mem_chemImpulseSet {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : t ∈ p.chemImpulseSet) : 0 < t := by
  rcases ht with ⟨n, hn, rfl⟩; exact mul_pos (Nat.cast_pos.mpr (by omega)) hp.τ₂_pos

theorem pos_of_mem_impulseSet {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : t ∈ p.impulseSet) : 0 < t :=
  ht.elim (pos_of_mem_bioImpulseSet hp) (pos_of_mem_chemImpulseSet hp)

theorem not_mem_impulseSet_of_nonpos {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : t ≤ 0) : t ∉ p.impulseSet := fun hmem ↦ (pos_of_mem_impulseSet hp hmem).not_ge ht

/-- Additive state jump applied at instant `t`: biopesticide increases by `vᵢ` on `bioImpulseSet`
and chemical pesticide increases by `sᵢ` on `chemImpulseSet` (both at common multiples). -/
noncomputable def impulseJump (p : IPMParams) (t : ℝ) : State := by
  classical
  exact mkState 0 0 0 (if t ∈ p.bioImpulseSet then p.vᵢ else 0)
    (if t ∈ p.chemImpulseSet then p.sᵢ else 0)

theorem impulseJump_def (p : IPMParams) (t : ℝ) :
    p.impulseJump t =
      mkState 0 0 0 (@ite ℝ (t ∈ p.bioImpulseSet) (Classical.propDecidable _) p.vᵢ 0)
        (@ite ℝ (t ∈ p.chemImpulseSet) (Classical.propDecidable _) p.sᵢ 0) := by
  classical simp [impulseJump]

@[simp, grind =] theorem crop_impulseJump (p : IPMParams) (t : ℝ) :
    crop (p.impulseJump t) = 0 := by rw [impulseJump_def]; rfl
@[simp, grind =] theorem susceptiblePest_impulseJump (p : IPMParams) (t : ℝ) :
    susceptiblePest (p.impulseJump t) = 0 := by rw [impulseJump_def]; rfl
@[simp, grind =] theorem infectedPest_impulseJump (p : IPMParams) (t : ℝ) :
    infectedPest (p.impulseJump t) = 0 := by rw [impulseJump_def]; rfl
@[simp, grind =] theorem biopesticide_impulseJump (p : IPMParams) (t : ℝ) :
    biopesticide (p.impulseJump t) =
      @ite ℝ (t ∈ p.bioImpulseSet) (Classical.propDecidable _) p.vᵢ 0 := by
  rw [impulseJump_def]; rfl
@[simp, grind =] theorem chemPesticide_impulseJump (p : IPMParams) (t : ℝ) :
    chemPesticide (p.impulseJump t) =
      @ite ℝ (t ∈ p.chemImpulseSet) (Classical.propDecidable _) p.sᵢ 0 := by
  rw [impulseJump_def]; rfl

theorem biopesticide_impulseJump_of_mem {p : IPMParams} {t : ℝ} (ht : t ∈ p.bioImpulseSet) :
    biopesticide (p.impulseJump t) = p.vᵢ := by classical simp [biopesticide_impulseJump, ht]
theorem biopesticide_impulseJump_of_not_mem {p : IPMParams} {t : ℝ}
    (ht : t ∉ p.bioImpulseSet) : biopesticide (p.impulseJump t) = 0 := by
  classical simp [biopesticide_impulseJump, ht]
theorem chemPesticide_impulseJump_of_mem {p : IPMParams} {t : ℝ} (ht : t ∈ p.chemImpulseSet) :
    chemPesticide (p.impulseJump t) = p.sᵢ := by classical simp [chemPesticide_impulseJump, ht]
theorem chemPesticide_impulseJump_of_not_mem {p : IPMParams} {t : ℝ}
    (ht : t ∉ p.chemImpulseSet) : chemPesticide (p.impulseJump t) = 0 := by
  classical simp [chemPesticide_impulseJump, ht]

theorem impulseJump_eq_zero_of_not_mem {p : IPMParams} {t : ℝ} (ht : t ∉ p.impulseSet) :
    p.impulseJump t = 0 := by
  rw [mem_impulseSet_iff] at ht; push Not at ht; rw [state_ext_iff]
  simp [biopesticide_impulseJump_of_not_mem ht.1, chemPesticide_impulseJump_of_not_mem ht.2]

theorem impulseJump_mem_nonnegOrthant {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    p.impulseJump t ∈ ODE.nonnegOrthant (Fin 5) := by
  classical
  rw [mem_nonnegOrthant_iff]
  simp only [crop_impulseJump, susceptiblePest_impulseJump, infectedPest_impulseJump,
    biopesticide_impulseJump, chemPesticide_impulseJump]
  refine ⟨le_rfl, le_rfl, le_rfl, ?_, ?_⟩ <;> split_ifs <;>
    first | exact hp.vᵢ_nonneg | exact hp.sᵢ_nonneg | exact le_rfl

/-- Continuous-time five-compartment ODE drift field between impulsive applications. -/
noncomputable def ipmDrift (p : IPMParams) (X : State) : State :=
  mkState
    (p.r * crop X * (1 - crop X / p.k) - p.α * crop X * susceptiblePest X -
      p.φ * p.α * crop X * infectedPest X)
    (p.c₁ * p.α * crop X * susceptiblePest X - p.lmb * susceptiblePest X * biopesticide X -
      p.d * susceptiblePest X - p.m₁ * chemPesticide X * susceptiblePest X)
    (p.c₂ * p.φ * p.α * crop X * infectedPest X + p.lmb * susceptiblePest X * biopesticide X -
      (p.d + p.δ) * infectedPest X - p.m₂ * chemPesticide X * infectedPest X)
    (p.θ * (p.d + p.δ) * infectedPest X - p.γ * biopesticide X)
    (-p.μ * chemPesticide X)

theorem ipmDrift_def (p : IPMParams) (X : State) :
    p.ipmDrift X = mkState
      (p.r * crop X * (1 - crop X / p.k) - p.α * crop X * susceptiblePest X -
        p.φ * p.α * crop X * infectedPest X)
      (p.c₁ * p.α * crop X * susceptiblePest X - p.lmb * susceptiblePest X * biopesticide X -
        p.d * susceptiblePest X - p.m₁ * chemPesticide X * susceptiblePest X)
      (p.c₂ * p.φ * p.α * crop X * infectedPest X + p.lmb * susceptiblePest X * biopesticide X -
        (p.d + p.δ) * infectedPest X - p.m₂ * chemPesticide X * infectedPest X)
      (p.θ * (p.d + p.δ) * infectedPest X - p.γ * biopesticide X)
      (-p.μ * chemPesticide X) := rfl

@[simp, grind =] theorem crop_ipmDrift (p : IPMParams) (X : State) :
    crop (p.ipmDrift X) = p.r * crop X * (1 - crop X / p.k) -
      p.α * crop X * susceptiblePest X - p.φ * p.α * crop X * infectedPest X := rfl
@[simp, grind =] theorem susceptiblePest_ipmDrift (p : IPMParams) (X : State) :
    susceptiblePest (p.ipmDrift X) = p.c₁ * p.α * crop X * susceptiblePest X -
      p.lmb * susceptiblePest X * biopesticide X - p.d * susceptiblePest X -
      p.m₁ * chemPesticide X * susceptiblePest X := rfl
@[simp, grind =] theorem infectedPest_ipmDrift (p : IPMParams) (X : State) :
    infectedPest (p.ipmDrift X) = p.c₂ * p.φ * p.α * crop X * infectedPest X +
      p.lmb * susceptiblePest X * biopesticide X - (p.d + p.δ) * infectedPest X -
      p.m₂ * chemPesticide X * infectedPest X := rfl
@[simp, grind =] theorem biopesticide_ipmDrift (p : IPMParams) (X : State) :
    biopesticide (p.ipmDrift X) = p.θ * (p.d + p.δ) * infectedPest X - p.γ * biopesticide X := rfl
@[simp, grind =] theorem chemPesticide_ipmDrift (p : IPMParams) (X : State) :
    chemPesticide (p.ipmDrift X) = -p.μ * chemPesticide X := rfl

@[fun_prop] theorem continuous_ipmDrift (p : IPMParams) : Continuous p.ipmDrift := by
  rw [continuous_iff_continuousAt]; intro X; rw [continuousAt_state_iff]
  simp only [crop_ipmDrift, susceptiblePest_ipmDrift, infectedPest_ipmDrift,
    biopesticide_ipmDrift, chemPesticide_ipmDrift]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop

/-- Predicate asserting that `X : ℝ → State` solves the double-impulsive IPM system on `(0, ∞)`
with initial right-limit `X(0⁺) = X₀`, classical derivative `ipmDrift` away from `impulseSet`,
left-continuity `X(t⁻) = X(t)` on `(0, ∞)`, and jump `X(t⁺) = X(t) + impulseJump t` on `(0, ∞)`. -/
def IsSolutionFrom (p : IPMParams) (X₀ : State) (X : ℝ → State) : Prop :=
  Tendsto X (𝓝[>] 0) (𝓝 X₀) ∧
    (∀ t > 0, t ∉ p.impulseSet → HasDerivAt X (p.ipmDrift (X t)) t) ∧
    (∀ t > 0, ContinuousWithinAt X (Iic t) t) ∧
    (∀ t > 0, Tendsto X (𝓝[>] t) (𝓝 (X t + p.impulseJump t)))

theorem isSolutionFrom_def (p : IPMParams) (X₀ : State) (X : ℝ → State) :
    p.IsSolutionFrom X₀ X = (Tendsto X (𝓝[>] 0) (𝓝 X₀) ∧
      (∀ t > 0, t ∉ p.impulseSet → HasDerivAt X (p.ipmDrift (X t)) t) ∧
      (∀ t > 0, ContinuousWithinAt X (Iic t) t) ∧
      (∀ t > 0, Tendsto X (𝓝[>] t) (𝓝 (X t + p.impulseJump t)))) := rfl

theorem isSolutionFrom_iff {p : IPMParams} {X₀ : State} {X : ℝ → State} :
    p.IsSolutionFrom X₀ X ↔ Tendsto X (𝓝[>] 0) (𝓝 X₀) ∧
      (∀ t > 0, t ∉ p.impulseSet → HasDerivAt X (p.ipmDrift (X t)) t) ∧
      (∀ t > 0, ContinuousWithinAt X (Iic t) t) ∧
      (∀ t > 0, Tendsto X (𝓝[>] t) (𝓝 (X t + p.impulseJump t))) := Iff.rfl

/-- Predicate asserting that `X` solves the double-impulsive IPM system from some `X₀`. -/
def IsSolution (p : IPMParams) (X : ℝ → State) : Prop := ∃ X₀ : State, p.IsSolutionFrom X₀ X
theorem isSolution_def (p : IPMParams) (X : ℝ → State) :
    p.IsSolution X = ∃ X₀ : State, p.IsSolutionFrom X₀ X := rfl
theorem isSolution_iff {p : IPMParams} {X : ℝ → State} :
    p.IsSolution X ↔ ∃ X₀ : State, p.IsSolutionFrom X₀ X := Iff.rfl

namespace IsSolutionFrom

theorem tendsto_zero_right {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) : Tendsto X (𝓝[>] 0) (𝓝 X₀) := hX.1
theorem hasDerivAt {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) (himp : t ∉ p.impulseSet) :
    HasDerivAt X (p.ipmDrift (X t)) t := hX.2.1 t ht himp
theorem continuousWithinAt_Iic {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    ContinuousWithinAt X (Iic t) t := hX.2.2.1 t ht
theorem tendsto_nhdsGT {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    Tendsto X (𝓝[>] t) (𝓝 (X t + p.impulseJump t)) := hX.2.2.2 t ht
theorem isSolution {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) : p.IsSolution X := ⟨X₀, hX⟩

/-- Uniqueness of the initial right-limit `X(0⁺) = X₀` for any trajectory on `(0, ∞)`. -/
theorem unique_initial {p : IPMParams} {X₀ X₀' : State} {X : ℝ → State}
    (h₁ : p.IsSolutionFrom X₀ X) (h₂ : p.IsSolutionFrom X₀' X) : X₀ = X₀' :=
  tendsto_nhds_unique h₁.1 h₂.1

private theorem continuousAt_proj_of_jump_zero {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {proj : State → ℝ} (hproj : Continuous proj)
    (hjump : ∀ s, proj (X s + p.impulseJump s) = proj (X s)) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s ↦ proj (X s)) t := by
  have hright_gt : ContinuousWithinAt (fun s ↦ proj (X s)) (Ioi t) t := by
    change Tendsto (proj ∘ X) (𝓝[>] t) (𝓝 (proj (X t)))
    rw [← hjump t]
    exact (hproj.tendsto (X t + p.impulseJump t)).comp (hX.tendsto_nhdsGT ht)
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨(hproj.tendsto (X t)).comp (hX.continuousWithinAt_Iic ht),
      continuousWithinAt_Ioi_iff_Ici.mp hright_gt⟩

/-- Because `crop` experiences zero jump at every impulse, `crop ∘ X` is continuous on `(0, ∞)`. -/
theorem continuousAt_crop {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s ↦ crop (X s)) t :=
  continuousAt_proj_of_jump_zero hX continuous_crop (by simp) ht

/-- Because `susceptiblePest` has zero jump, `susceptiblePest ∘ X` is continuous on `(0, ∞)`. -/
theorem continuousAt_susceptiblePest {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s ↦ susceptiblePest (X s)) t :=
  continuousAt_proj_of_jump_zero hX continuous_susceptiblePest (by simp) ht

/-- Because `infectedPest` has zero jump, `infectedPest ∘ X` is continuous on `(0, ∞)`. -/
theorem continuousAt_infectedPest {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s ↦ infectedPest (X s)) t :=
  continuousAt_proj_of_jump_zero hX continuous_infectedPest (by simp) ht

private theorem compl_mul_set_mem_nhdsGT (τ : ℝ) {t : ℝ} (ht : 0 < t) :
    {s : ℝ | ¬∃ n : ℕ, 1 ≤ n ∧ s = (n : ℝ) * τ} ∈ 𝓝[>] t := by
  by_cases hτ : 0 < τ
  · filter_upwards [Ioo_mem_nhdsGT ((div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ)))]
      with s hs ⟨n, _, hsn⟩
    have hn : ⌊t / τ⌋₊ < n :=
      (Nat.floor_lt (div_nonneg ht.le hτ.le)).mpr ((div_lt_iff₀ hτ).mpr (hsn ▸ hs.1))
    exact hs.2.not_ge (hsn ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hτ.le)
  · push Not at hτ
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s) ⟨n, _, hsn⟩
    exact (ht.trans hs).not_ge (hsn ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hτ)

private theorem compl_mul_set_mem_nhdsLT (τ : ℝ) {t : ℝ} (ht : 0 < t) :
    {s : ℝ | ¬∃ n : ℕ, 1 ≤ n ∧ s = (n : ℝ) * τ} ∈ 𝓝[<] t := by
  by_cases hτ : 0 < τ
  · let m : ℤ := ⌈t / τ⌉ - 1
    have hmt : (m : ℝ) * τ < t := by
      rw [← lt_div_iff₀ hτ]; dsimp [m]; push_cast; linarith [Int.ceil_lt_add_one (t / τ)]
    filter_upwards [Ioo_mem_nhdsLT (max_lt ht hmt)] with s hs ⟨n, _, hsn⟩
    have hm_lt_n : m < (n : ℤ) := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hτ).mp
        ((le_max_right 0 ((m : ℝ) * τ)).trans_lt (hsn ▸ hs.1))
    have hceil_le : ⌈t / τ⌉ ≤ (n : ℤ) := by omega
    exact hs.2.not_ge (hsn ▸ (div_le_iff₀ hτ).mp
      ((Int.le_ceil (t / τ)).trans (by exact_mod_cast hceil_le)))
  · push Not at hτ
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs ⟨n, _, hsn⟩
    exact hs.1.not_ge (hsn ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hτ)

/-- Because `crop_ipmDrift` depends only on `crop`, `susceptiblePest`, and `infectedPest` — all
three of which are continuous across impulses — `crop ∘ X` is everywhere differentiable on `(0, ∞)`
with derivative `crop (p.ipmDrift (X t))`, even at impulse instants. -/
theorem hasDerivAt_crop {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ crop (X s)) (crop (p.ipmDrift (X t))) t := by
  let S : Set ℝ := Ioi 0 \ p.impulseSet
  let f : ℝ → ℝ := fun s ↦ crop (X s)
  let g : ℝ → ℝ := fun s ↦
    p.r * crop (X s) * (1 - crop (X s) / p.k) - p.α * crop (X s) * susceptiblePest (X s) -
      p.φ * p.α * crop (X s) * infectedPest (X s)
  have hf_cont : ContinuousAt f t := hX.continuousAt_crop ht
  have hg_cont : ContinuousAt g t := by
    have hx := hX.continuousAt_crop ht
    exact (((continuousAt_const.mul hx).mul
      (continuousAt_const.sub (hx.div_const p.k))).sub
      ((continuousAt_const.mul hx).mul (hX.continuousAt_susceptiblePest ht))).sub
      ((continuousAt_const.mul hx).mul (hX.continuousAt_infectedPest ht))
  have hS_deriv : ∀ s ∈ S, HasDerivAt f (g s) s := fun s hs ↦
    (hasDerivAt_state_iff.mp (hX.hasDerivAt hs.1 hs.2)).1
  have hS_diff : DifferentiableOn ℝ f S := fun s hs ↦
    (hS_deriv s hs).differentiableAt.differentiableWithinAt
  have hS_gt : S ∈ 𝓝[>] t := by
    filter_upwards [self_mem_nhdsWithin, compl_mul_set_mem_nhdsGT p.τ₁ ht,
      compl_mul_set_mem_nhdsGT p.τ₂ ht] with s (hs : t < s) h1 h2
    exact ⟨ht.trans hs, fun himp ↦ himp.elim h1 h2⟩
  have hS_lt : S ∈ 𝓝[<] t := by
    filter_upwards [Ioo_mem_nhdsLT ht, compl_mul_set_mem_nhdsLT p.τ₁ ht,
      compl_mul_set_mem_nhdsLT p.τ₂ ht] with s hs h1 h2
    exact ⟨hs.1, fun himp ↦ himp.elim h1 h2⟩
  have hright : HasDerivWithinAt f (g t) (Ici t) t :=
    hasDerivWithinAt_Ici_of_tendsto_deriv hS_diff hf_cont.continuousWithinAt hS_gt
      ((hg_cont.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [hS_gt] with s hs using (hS_deriv s hs).deriv.symm))
  have hleft : HasDerivWithinAt f (g t) (Iic t) t :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hS_diff hf_cont.continuousWithinAt hS_lt
      ((hg_cont.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [hS_lt] with s hs using (hS_deriv s hs).deriv.symm))
  have hunion : HasDerivWithinAt f (g t) (Iic t ∪ Ici t) t := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

end IsSolutionFrom

/-- First impulsive instant strictly greater than `t` when `0 ≤ t`. -/
noncomputable def nextImpulse (p : IPMParams) (t : ℝ) : ℝ :=
  min ((⌊t / p.τ₁⌋₊ + 1 : ℝ) * p.τ₁) ((⌊t / p.τ₂⌋₊ + 1 : ℝ) * p.τ₂)

theorem nextImpulse_def (p : IPMParams) (t : ℝ) :
    p.nextImpulse t = min ((⌊t / p.τ₁⌋₊ + 1 : ℝ) * p.τ₁) ((⌊t / p.τ₂⌋₊ + 1 : ℝ) * p.τ₂) := rfl

/-- Canonical strictly increasing enumeration of `0` followed by all positive impulse instants. -/
noncomputable def impulseTime (p : IPMParams) : ℕ → ℝ
  | 0 => 0
  | n + 1 => p.nextImpulse (p.impulseTime n)

@[simp, grind =] theorem impulseTime_zero (p : IPMParams) : p.impulseTime 0 = 0 := rfl
@[simp, grind =] theorem impulseTime_succ (p : IPMParams) (n : ℕ) :
    p.impulseTime (n + 1) = p.nextImpulse (p.impulseTime n) := rfl

theorem lt_nextImpulse {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    t < p.nextImpulse t :=
  lt_min ((div_lt_iff₀ hp.τ₁_pos).mp (Nat.lt_floor_add_one (t / p.τ₁)))
    ((div_lt_iff₀ hp.τ₂_pos).mp (Nat.lt_floor_add_one (t / p.τ₂)))
theorem strictMono_impulseTime {p : IPMParams} (hp : p.HasStandingAssumptions) :
    StrictMono p.impulseTime :=
  strictMono_nat_of_lt_succ fun n ↦ p.lt_nextImpulse hp (p.impulseTime n)
theorem impulseTime_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions) (n : ℕ) :
    0 ≤ p.impulseTime n := by
  simpa using (p.strictMono_impulseTime hp).monotone (Nat.zero_le n)
theorem impulseTime_pos_of_pos {p : IPMParams} (hp : p.HasStandingAssumptions) {n : ℕ}
    (hn : 0 < n) : 0 < p.impulseTime n := by simpa using p.strictMono_impulseTime hp hn
theorem nextImpulse_mem_impulseSet (p : IPMParams) (t : ℝ) :
    p.nextImpulse t ∈ p.impulseSet := by
  rw [nextImpulse_def]
  rcases min_cases ((⌊t / p.τ₁⌋₊ + 1 : ℝ) * p.τ₁) ((⌊t / p.τ₂⌋₊ + 1 : ℝ) * p.τ₂) with
    ⟨hmin, _⟩ | ⟨hmin, _⟩
  · left; refine ⟨⌊t / p.τ₁⌋₊ + 1, Nat.le_add_left 1 _, ?_⟩; rw [hmin]; push_cast; rfl
  · right; refine ⟨⌊t / p.τ₂⌋₊ + 1, Nat.le_add_left 1 _, ?_⟩; rw [hmin]; push_cast; rfl
theorem impulseTime_succ_mem_impulseSet (p : IPMParams) (n : ℕ) :
    p.impulseTime (n + 1) ∈ p.impulseSet := p.nextImpulse_mem_impulseSet (p.impulseTime n)

private theorem next_mul_le_of_lt {τ t : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n)
    (ht : t < (n : ℝ) * τ) : ((⌊t / τ⌋₊ + 1 : ℝ) * τ) ≤ (n : ℝ) * τ := by
  refine mul_le_mul_of_nonneg_right ?_ hτ.le
  by_cases ht0 : 0 ≤ t
  · exact_mod_cast (Nat.floor_lt (div_nonneg ht0 hτ.le)).mpr ((div_lt_iff₀ hτ).mpr ht)
  · push Not at ht0
    rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht0.le hτ.le)]
    exact_mod_cast hn

theorem not_mem_impulseSet_of_mem_Ioo_nextImpulse {p : IPMParams}
    (hp : p.HasStandingAssumptions) (t : ℝ) {s : ℝ} (hs : s ∈ Ioo t (p.nextImpulse t)) :
    s ∉ p.impulseSet := by
  rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
  · exact hs.2.not_ge ((min_le_left _ _).trans (next_mul_le_of_lt hp.τ₁_pos hn hs.1))
  · exact hs.2.not_ge ((min_le_right _ _).trans (next_mul_le_of_lt hp.τ₂_pos hn hs.1))

/-- Every open slice `(impulseTime n, impulseTime (n + 1))` contains no impulse instants. -/
theorem disjoint_Ioo_impulseTime_impulseSet {p : IPMParams} (hp : p.HasStandingAssumptions)
    (n : ℕ) {s : ℝ} (hs : s ∈ Ioo (p.impulseTime n) (p.impulseTime (n + 1))) :
    s ∉ p.impulseSet :=
  p.not_mem_impulseSet_of_mem_Ioo_nextImpulse hp (p.impulseTime n) hs

/-- At step `k`, at least `k` total single-channel impulses have elapsed across `τ₁` and `τ₂`. -/
theorem le_floor_div_add_floor_div_impulseTime {p : IPMParams} (hp : p.HasStandingAssumptions)
    (k : ℕ) : k ≤ ⌊p.impulseTime k / p.τ₁⌋₊ + ⌊p.impulseTime k / p.τ₂⌋₊ := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have htt' : p.impulseTime k ≤ p.impulseTime (k + 1) :=
      (p.lt_nextImpulse hp (p.impulseTime k)).le
    have hmono₁ := Nat.floor_mono (div_le_div_of_nonneg_right htt' hp.τ₁_nonneg)
    have hmono₂ := Nat.floor_mono (div_le_div_of_nonneg_right htt' hp.τ₂_nonneg)
    have ht'_def : p.impulseTime (k + 1) = min ((⌊p.impulseTime k / p.τ₁⌋₊ + 1 : ℝ) * p.τ₁)
      ((⌊p.impulseTime k / p.τ₂⌋₊ + 1 : ℝ) * p.τ₂) := rfl
    rcases min_cases ((⌊p.impulseTime k / p.τ₁⌋₊ + 1 : ℝ) * p.τ₁)
        ((⌊p.impulseTime k / p.τ₂⌋₊ + 1 : ℝ) * p.τ₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have hfl₁ : ⌊p.impulseTime (k + 1) / p.τ₁⌋₊ = ⌊p.impulseTime k / p.τ₁⌋₊ + 1 := by
        rw [ht'_def, hmin, mul_div_cancel_right₀ _ hp.τ₁_ne_zero]
        exact_mod_cast Nat.floor_natCast (⌊p.impulseTime k / p.τ₁⌋₊ + 1)
      omega
    · have hfl₂ : ⌊p.impulseTime (k + 1) / p.τ₂⌋₊ = ⌊p.impulseTime k / p.τ₂⌋₊ + 1 := by
        rw [ht'_def, hmin, mul_div_cancel_right₀ _ hp.τ₂_ne_zero]
        exact_mod_cast Nat.floor_natCast (⌊p.impulseTime k / p.τ₂⌋₊ + 1)
      omega

/-- Linear lower bound `(k : ℝ) / (1 / τ₁ + 1 / τ₂) ≤ impulseTime k`. -/
theorem div_inv_sum_le_impulseTime {p : IPMParams} (hp : p.HasStandingAssumptions) (k : ℕ) :
    (k : ℝ) / (1 / p.τ₁ + 1 / p.τ₂) ≤ p.impulseTime k := by
  rw [div_le_iff₀ (add_pos (one_div_pos.mpr hp.τ₁_pos) (one_div_pos.mpr hp.τ₂_pos))]
  have hk : (k : ℝ) ≤ (⌊p.impulseTime k / p.τ₁⌋₊ : ℝ) + (⌊p.impulseTime k / p.τ₂⌋₊ : ℝ) := by
    exact_mod_cast p.le_floor_div_add_floor_div_impulseTime hp k
  have htk := p.impulseTime_nonneg hp k
  linarith [Nat.floor_le (div_nonneg htk hp.τ₁_nonneg),
    Nat.floor_le (div_nonneg htk hp.τ₂_nonneg),
    show p.impulseTime k * (1 / p.τ₁ + 1 / p.τ₂) =
      p.impulseTime k / p.τ₁ + p.impulseTime k / p.τ₂ by ring]

/-- The ordered impulse schedule diverges to `+∞`, ruling out Zeno accumulation. -/
theorem tendsto_impulseTime_atTop {p : IPMParams} (hp : p.HasStandingAssumptions) :
    Tendsto p.impulseTime atTop atTop :=
  tendsto_atTop_mono (p.div_inv_sum_le_impulseTime hp)
    (tendsto_natCast_atTop_atTop.atTop_div_const
      (add_pos (one_div_pos.mpr hp.τ₁_pos) (one_div_pos.mpr hp.τ₂_pos)))

/-- Every `t > 0` belongs to a unique half-open slice `(impulseTime k, impulseTime (k + 1)]`. -/
theorem existsUnique_mem_Ioc_impulseTime {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : 0 < t) : ∃! k : ℕ, t ∈ Ioc (p.impulseTime k) (p.impulseTime (k + 1)) := by
  classical
  have hex : ∃ n : ℕ, t ≤ p.impulseTime n :=
    ((tendsto_atTop.mp (p.tendsto_impulseTime_atTop hp)) t).exists
  let m := Nat.find hex
  have hm_spec : t ≤ p.impulseTime m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, impulseTime_zero] at hm_spec
    exact ht.not_ge hm_spec
  have hm_mem : t ∈ Ioc (p.impulseTime (m - 1)) (p.impulseTime (m - 1 + 1)) := by
    rw [Nat.sub_add_cancel hm_pos]
    exact ⟨lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)), hm_spec⟩
  refine ⟨m - 1, hm_mem, fun j hj ↦ ?_⟩
  rcases lt_trichotomy j (m - 1) with hlt | rfl | hgt
  · exact False.elim ((hj.2.trans
      ((p.strictMono_impulseTime hp).monotone (Nat.succ_le_of_lt hlt))).not_gt hm_mem.1)
  · rfl
  · exact False.elim ((hm_mem.2.trans
      ((p.strictMono_impulseTime hp).monotone (Nat.succ_le_of_lt hgt))).not_gt hj.1)

/-- The impulse set equals the range of positive schedule instants `impulseTime (k + 1)`. -/
theorem mem_impulseSet_iff_exists_impulseTime_succ {p : IPMParams}
    (hp : p.HasStandingAssumptions) {t : ℝ} :
    t ∈ p.impulseSet ↔ ∃ k : ℕ, t = p.impulseTime (k + 1) :=
  ⟨fun ht ↦ by
    obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp (p.pos_of_mem_impulseSet hp ht)
    exact hk.2.eq_or_lt.elim (fun h ↦ ⟨k, h⟩) fun hlt ↦
      (p.disjoint_Ioo_impulseTime_impulseSet hp k ⟨hk.1, hlt⟩ ht).elim,
   fun ⟨k, hk⟩ ↦ hk ▸ p.impulseTime_succ_mem_impulseSet k⟩

/-- When `τ₁ = τ₂`, the ordered impulse schedule reduces to `impulseTime k = k * τ₁`. -/
theorem impulseTime_eq_of_eq {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂) (k : ℕ) : p.impulseTime k = (k : ℝ) * p.τ₁ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [impulseTime_succ, ih, nextImpulse_def, ← hτ, min_self,
      mul_div_cancel_right₀ _ hp.τ₁_ne_zero, Nat.floor_natCast]
    push_cast; rfl

/-- Continuous extension of an impulsive trajectory `X` onto `[impulseTime k, impulseTime (k + 1)]`,
setting the left endpoint to `X₀` at `k = 0` or `X(t_k) + impulseJump t_k` at `k ≥ 1`. -/
noncomputable def sliceCurve (p : IPMParams) (X₀ : State) (X : ℝ → State) (k : ℕ) (t : ℝ) :
    State :=
  if t = p.impulseTime k then
    if k = 0 then X₀ else X (p.impulseTime k) + p.impulseJump (p.impulseTime k)
  else X t

theorem sliceCurve_def (p : IPMParams) (X₀ : State) (X : ℝ → State) (k : ℕ) (t : ℝ) :
    p.sliceCurve X₀ X k t =
      if t = p.impulseTime k then
        if k = 0 then X₀ else X (p.impulseTime k) + p.impulseJump (p.impulseTime k)
      else X t := rfl

@[simp] theorem sliceCurve_zero_left (p : IPMParams) (X₀ : State) (X : ℝ → State) :
    p.sliceCurve X₀ X 0 0 = X₀ := by simp [sliceCurve]
@[simp] theorem sliceCurve_succ_left (p : IPMParams) (X₀ : State) (X : ℝ → State) (k : ℕ) :
    p.sliceCurve X₀ X (k + 1) (p.nextImpulse (p.impulseTime k)) =
      X (p.nextImpulse (p.impulseTime k)) +
        p.impulseJump (p.nextImpulse (p.impulseTime k)) := by simp [sliceCurve]
theorem sliceCurve_left (p : IPMParams) (X₀ : State) (X : ℝ → State) (k : ℕ) :
    p.sliceCurve X₀ X k (p.impulseTime k) =
      if k = 0 then X₀ else X (p.impulseTime k) + p.impulseJump (p.impulseTime k) := by
  simp [sliceCurve]
theorem sliceCurve_eq_of_ne (p : IPMParams) (X₀ : State) (X : ℝ → State) (k : ℕ) {t : ℝ}
    (ht : t ≠ p.impulseTime k) : p.sliceCurve X₀ X k t = X t := by
  rw [sliceCurve_def, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
theorem sliceCurve_eq_of_mem_Ioc (p : IPMParams) (X₀ : State) (X : ℝ → State) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (p.impulseTime k) (p.impulseTime (k + 1))) :
    p.sliceCurve X₀ X k t = X t := p.sliceCurve_eq_of_ne X₀ X k ht.1.ne'

/-- For any solution `X`, `sliceCurve` is continuous on `[impulseTime k, impulseTime (k + 1)]`. -/
theorem IsSolutionFrom.continuousOn_sliceCurve {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) (k : ℕ) :
    ContinuousOn (p.sliceCurve X₀ X k) (Icc (p.impulseTime k) (p.impulseTime (k + 1))) := by
  let a := p.impulseTime k; let b := p.impulseTime (k + 1)
  have hab : a < b := p.strictMono_impulseTime hp (Nat.lt_succ_self k)
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hgt
  · refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
    have hev : p.sliceCurve X₀ X k =ᶠ[𝓝[>] a] X := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : a < s)
      exact p.sliceCurve_eq_of_ne X₀ X k hs.ne'
    change Tendsto (p.sliceCurve X₀ X k) (𝓝[>] a) (𝓝 (p.sliceCurve X₀ X k a))
    rw [p.sliceCurve_left X₀ X k]
    cases k with
    | zero =>
      simp only [↓reduceIte]; have ha0 : a = 0 := rfl; rw [ha0] at hev ⊢
      exact hX.tendsto_zero_right.congr' hev.symm
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (hX.tendsto_nhdsGT (p.impulseTime_pos_of_pos hp (Nat.succ_pos m))).congr' hev.symm
  · rcases ht.2.lt_or_eq with hlt | rfl
    · have hev : p.sliceCurve X₀ X k =ᶠ[𝓝 t] X := by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : a < s)
        exact p.sliceCurve_eq_of_ne X₀ X k hs.ne'
      exact ((hX.hasDerivAt ((p.impulseTime_nonneg hp k).trans_lt hgt)
        (p.disjoint_Ioo_impulseTime_impulseSet hp k ⟨hgt, hlt⟩)).continuousAt.congr
        hev.symm).continuousWithinAt
    · have hev : p.sliceCurve X₀ X k =ᶠ[𝓝[≤] b] X := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab)] with s (hs : a < s)
        exact p.sliceCurve_eq_of_ne X₀ X k hs.ne'
      have hleft : ContinuousWithinAt (p.sliceCurve X₀ X k) (Iic b) b := by
        rw [ContinuousWithinAt, p.sliceCurve_eq_of_ne X₀ X k hab.ne']
        exact (hX.continuousWithinAt_Iic ((p.impulseTime_nonneg hp k).trans_lt hab)).congr' hev.symm
      exact hleft.mono Icc_subset_Iic_self

/-- On every open slice `(impulseTime k, impulseTime (k + 1))`, `sliceCurve` satisfies the smooth
autonomous ODE `X' = ipmDrift X`. -/
theorem IsSolutionFrom.hasDerivAt_sliceCurve {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (p.impulseTime k) (p.impulseTime (k + 1))) :
    HasDerivAt (p.sliceCurve X₀ X k) (p.ipmDrift (p.sliceCurve X₀ X k t)) t := by
  have hev : p.sliceCurve X₀ X k =ᶠ[𝓝 t] X := by
    filter_upwards [Ioi_mem_nhds ht.1] with s hs using p.sliceCurve_eq_of_ne X₀ X k hs.ne'
  rw [p.sliceCurve_eq_of_ne X₀ X k ht.1.ne']
  exact (hX.hasDerivAt ((p.impulseTime_nonneg hp k).trans_lt ht.1)
    (p.disjoint_Ioo_impulseTime_impulseSet hp k ht)).congr_of_eventuallyEq hev

end IPMParams

/-! ## 4. Periodic Impulsive Decay Profiles and Pest-Free Orbits -/

/-- Exact left-continuous `period`-periodic impulsive exponential decay profile solving
`u' = -rate * u` between multiples of `period` with additive jump `pulse` at multiples of
`period`. -/
noncomputable def periodicPulse (pulse rate period t : ℝ) : ℝ :=
  pulse * Real.exp (-rate * (t - ((⌈t / period⌉ - 1 : ℤ) : ℝ) * period)) /
    (1 - Real.exp (-rate * period))

theorem periodicPulse_def (pulse rate period t : ℝ) :
    periodicPulse pulse rate period t =
      pulse * Real.exp (-rate * (t - ((⌈t / period⌉ - 1 : ℤ) : ℝ) * period)) /
        (1 - Real.exp (-rate * period)) := rfl

theorem periodicPulse_eq_of_mem_Ioc_int {pulse rate period t : ℝ} (hperiod : 0 < period) (n : ℤ)
    (ht : t ∈ Ioc ((n : ℝ) * period) (((n : ℝ) + 1) * period)) :
    periodicPulse pulse rate period t =
      pulse * Real.exp (-rate * (t - (n : ℝ) * period)) / (1 - Real.exp (-rate * period)) := by
  have hceil : ⌈t / period⌉ = n + 1 := by
    rw [Int.ceil_eq_iff]; push_cast
    exact ⟨by linarith [(lt_div_iff₀ hperiod).mpr ht.1], (div_le_iff₀ hperiod).mpr ht.2⟩
  rw [periodicPulse_def, hceil, add_sub_cancel_right]
theorem periodicPulse_eq_of_mem_Ioc {pulse rate period t : ℝ} (hperiod : 0 < period) (n : ℕ)
    (ht : t ∈ Ioc ((n : ℝ) * period) (((n : ℝ) + 1) * period)) :
    periodicPulse pulse rate period t =
      pulse * Real.exp (-rate * (t - (n : ℝ) * period)) / (1 - Real.exp (-rate * period)) := by
  simpa using periodicPulse_eq_of_mem_Ioc_int hperiod (n : ℤ) (by simpa using ht)
theorem periodic_periodicPulse (pulse rate : ℝ) {period : ℝ} (hperiod : period ≠ 0) :
    Function.Periodic (periodicPulse pulse rate period) period := fun t ↦ by
  have hdiv : (t + period) / period = t / period + 1 := by rw [add_div, div_self hperiod]
  rw [periodicPulse_def, periodicPulse_def, hdiv, Int.ceil_add_one, add_sub_cancel_right]
  congr 3; push_cast; ring
private theorem mem_Ioc_ceil_sub_one {period : ℝ} (hperiod : 0 < period) (t : ℝ) :
    t ∈ Ioc ((((⌈t / period⌉ - 1 : ℤ) : ℝ)) * period)
      (((((⌈t / period⌉ - 1 : ℤ) : ℝ)) + 1) * period) :=
  ⟨by rw [← lt_div_iff₀ hperiod]; push_cast; linarith [Int.ceil_lt_add_one (t / period)],
   by rw [← div_le_iff₀ hperiod]; push_cast; linarith [Int.le_ceil (t / period)]⟩
theorem periodicPulse_int_mul (pulse rate : ℝ) {period : ℝ} (hperiod : 0 < period) (m : ℤ) :
    periodicPulse pulse rate period ((m : ℝ) * period) =
      pulse * Real.exp (-rate * period) / (1 - Real.exp (-rate * period)) := by
  have hmem : (m : ℝ) * period ∈
      Ioc (((m - 1 : ℤ) : ℝ) * period) ((((m - 1 : ℤ) : ℝ) + 1) * period) := by
    push_cast; exact ⟨by nlinarith, by linarith⟩
  rw [periodicPulse_eq_of_mem_Ioc_int hperiod (m - 1) hmem]; congr 3; push_cast; ring

theorem periodicPulse_le_max {pulse rate period : ℝ} (hpulse : 0 ≤ pulse) (hrate : 0 < rate)
    (hperiod : 0 < period) (t : ℝ) :
    periodicPulse pulse rate period t ≤ pulse / (1 - Real.exp (-rate * period)) := by
  have hmem := mem_Ioc_ceil_sub_one hperiod t
  have hden : 0 < 1 - Real.exp (-rate * period) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hrate) hperiod))
  have hexp : Real.exp (-rate * (t - ((⌈t / period⌉ - 1 : ℤ) : ℝ) * period)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := sub_pos.mpr hmem.1; nlinarith)
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hpulse hexp) hden.le

theorem min_le_periodicPulse {pulse rate period : ℝ} (hpulse : 0 ≤ pulse) (hrate : 0 < rate)
    (hperiod : 0 < period) (t : ℝ) :
    pulse * Real.exp (-rate * period) / (1 - Real.exp (-rate * period)) ≤
      periodicPulse pulse rate period t := by
  have hmem := mem_Ioc_ceil_sub_one hperiod t
  have hden : 0 < 1 - Real.exp (-rate * period) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hrate) hperiod))
  have hexp : Real.exp (-rate * period) ≤
      Real.exp (-rate * (t - ((⌈t / period⌉ - 1 : ℤ) : ℝ) * period)) := by
    apply Real.exp_le_exp.mpr
    have hle : t - ((⌈t / period⌉ - 1 : ℤ) : ℝ) * period ≤ period := by linarith [hmem.2]
    nlinarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hpulse) hden.le

theorem continuousWithinAt_periodicPulse_Iic (pulse rate : ℝ) {period : ℝ} (hperiod : 0 < period)
    (t : ℝ) : ContinuousWithinAt (periodicPulse pulse rate period) (Iic t) t := by
  let n : ℤ := ⌈t / period⌉ - 1
  have hmem := mem_Ioc_ceil_sub_one hperiod t
  let g : ℝ → ℝ := fun s ↦
    pulse * Real.exp (-rate * (s - (n : ℝ) * period)) / (1 - Real.exp (-rate * period))
  have hg : ContinuousWithinAt g (Iic t) t :=
    ContinuousAt.continuousWithinAt (by dsimp [g]; fun_prop)
  have hev : periodicPulse pulse rate period =ᶠ[𝓝[≤] t] g := by
    filter_upwards [Ioc_mem_nhdsLE hmem.1] with s hs
    exact periodicPulse_eq_of_mem_Ioc_int hperiod n ⟨hs.1, hs.2.trans hmem.2⟩
  rw [ContinuousWithinAt, periodicPulse_eq_of_mem_Ioc_int hperiod n hmem]
  exact hg.tendsto.congr' hev.symm

theorem hasDerivAt_periodicPulse (pulse rate : ℝ) {period t : ℝ} (hperiod : 0 < period)
    (ht : ∀ m : ℤ, t ≠ (m : ℝ) * period) :
    HasDerivAt (periodicPulse pulse rate period) (-rate * periodicPulse pulse rate period t) t := by
  let n : ℤ := ⌈t / period⌉ - 1
  have hmem := mem_Ioc_ceil_sub_one hperiod t
  have hlt : t < ((n : ℝ) + 1) * period := lt_of_le_of_ne hmem.2 (by simpa using ht (n + 1))
  let g : ℝ → ℝ := fun s ↦
    pulse * Real.exp (-rate * (s - (n : ℝ) * period)) / (1 - Real.exp (-rate * period))
  have hev : periodicPulse pulse rate period =ᶠ[𝓝 t] g := by
    filter_upwards [Ioo_mem_nhds hmem.1 hlt] with s hs
    exact periodicPulse_eq_of_mem_Ioc_int hperiod n ⟨hs.1, hs.2.le⟩
  have hg_deriv : HasDerivAt g (-rate * g t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -rate * (s - (n : ℝ) * period)) (-rate) t := by
      simpa using ((hasDerivAt_id t).sub_const ((n : ℝ) * period)).const_mul (-rate)
    convert (hlin.exp.const_mul pulse).div_const (1 - Real.exp (-rate * period)) using 1
    dsimp [g]; ring
  rw [periodicPulse_eq_of_mem_Ioc_int hperiod n hmem]
  exact hg_deriv.congr_of_eventuallyEq hev

theorem tendsto_periodicPulse_int_mul_nhdsGT (pulse rate : ℝ) {period : ℝ} (hperiod : 0 < period)
    (m : ℤ) : Tendsto (periodicPulse pulse rate period) (𝓝[>] ((m : ℝ) * period))
      (𝓝 (pulse / (1 - Real.exp (-rate * period)))) := by
  let g : ℝ → ℝ := fun s ↦
    pulse * Real.exp (-rate * (s - (m : ℝ) * period)) / (1 - Real.exp (-rate * period))
  have hev : periodicPulse pulse rate period =ᶠ[𝓝[>] ((m : ℝ) * period)] g := by
    filter_upwards [Ioo_mem_nhdsGT (show (m : ℝ) * period < ((m : ℝ) + 1) * period by linarith)]
      with s hs using periodicPulse_eq_of_mem_Ioc_int hperiod m ⟨hs.1, hs.2.le⟩
  have hg_cont : ContinuousAt g ((m : ℝ) * period) := by dsimp [g]; fun_prop
  have hg_val : g ((m : ℝ) * period) = pulse / (1 - Real.exp (-rate * period)) := by simp [g]
  exact (hg_val ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

namespace IPMParams

/-- Periodic biopesticide profile `v^*(t)` solving `v' = -γ v` with jump `vᵢ` at `n * τ₁`. -/
noncomputable def vStar (p : IPMParams) (t : ℝ) : ℝ := periodicPulse p.vᵢ p.γ p.τ₁ t
/-- Periodic chemical pesticide profile `s^*(t)` solving `s' = -μ s` with jump `sᵢ` at `n * τ₂`. -/
noncomputable def sStar (p : IPMParams) (t : ℝ) : ℝ := periodicPulse p.sᵢ p.μ p.τ₂ t
/-- Post-impulse supremum `v^*(0⁺) = vᵢ / (1 - exp(-γ τ₁))` of `vStar`. -/
noncomputable def vStarZeroPlus (p : IPMParams) : ℝ := p.vᵢ / (1 - Real.exp (-p.γ * p.τ₁))
/-- Post-impulse supremum `s^*(0⁺) = sᵢ / (1 - exp(-μ τ₂))` of `sStar`. -/
noncomputable def sStarZeroPlus (p : IPMParams) : ℝ := p.sᵢ / (1 - Real.exp (-p.μ * p.τ₂))
/-- Pre-impulse minimum `v^*(τ₁) = vᵢ exp(-γ τ₁) / (1 - exp(-γ τ₁))` of `vStar`. -/
noncomputable def vStarMin (p : IPMParams) : ℝ :=
  p.vᵢ * Real.exp (-p.γ * p.τ₁) / (1 - Real.exp (-p.γ * p.τ₁))
/-- Pre-impulse minimum `s^*(τ₂) = sᵢ exp(-μ τ₂) / (1 - exp(-μ τ₂))` of `sStar`. -/
noncomputable def sStarMin (p : IPMParams) : ℝ :=
  p.sᵢ * Real.exp (-p.μ * p.τ₂) / (1 - Real.exp (-p.μ * p.τ₂))

theorem vStar_def (p : IPMParams) (t : ℝ) : p.vStar t = periodicPulse p.vᵢ p.γ p.τ₁ t := rfl
theorem sStar_def (p : IPMParams) (t : ℝ) : p.sStar t = periodicPulse p.sᵢ p.μ p.τ₂ t := rfl
theorem vStarZeroPlus_def (p : IPMParams) :
    p.vStarZeroPlus = p.vᵢ / (1 - Real.exp (-p.γ * p.τ₁)) := rfl
theorem sStarZeroPlus_def (p : IPMParams) :
    p.sStarZeroPlus = p.sᵢ / (1 - Real.exp (-p.μ * p.τ₂)) := rfl
theorem vStarMin_def (p : IPMParams) :
    p.vStarMin = p.vᵢ * Real.exp (-p.γ * p.τ₁) / (1 - Real.exp (-p.γ * p.τ₁)) := rfl
theorem sStarMin_def (p : IPMParams) :
    p.sStarMin = p.sᵢ * Real.exp (-p.μ * p.τ₂) / (1 - Real.exp (-p.μ * p.τ₂)) := rfl

theorem vStar_eq_of_mem_Ioc_int {p : IPMParams} (hp : p.HasStandingAssumptions) (n : ℤ) {t : ℝ}
    (ht : t ∈ Ioc ((n : ℝ) * p.τ₁) (((n : ℝ) + 1) * p.τ₁)) :
    p.vStar t = p.vᵢ * Real.exp (-p.γ * (t - (n : ℝ) * p.τ₁)) / (1 - Real.exp (-p.γ * p.τ₁)) :=
  periodicPulse_eq_of_mem_Ioc_int hp.τ₁_pos n ht

theorem sStar_eq_of_mem_Ioc_int {p : IPMParams} (hp : p.HasStandingAssumptions) (n : ℤ) {t : ℝ}
    (ht : t ∈ Ioc ((n : ℝ) * p.τ₂) (((n : ℝ) + 1) * p.τ₂)) :
    p.sStar t = p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₂)) / (1 - Real.exp (-p.μ * p.τ₂)) :=
  periodicPulse_eq_of_mem_Ioc_int hp.τ₂_pos n ht

/-- Explicit closed-form formula for `vStar` on `(n * τ₁, (n + 1) * τ₁]` (`n : ℕ`). -/
theorem vStar_eq_of_mem_Ioc {p : IPMParams} (hp : p.HasStandingAssumptions) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioc ((n : ℝ) * p.τ₁) (((n : ℝ) + 1) * p.τ₁)) :
    p.vStar t = p.vᵢ * Real.exp (-p.γ * (t - (n : ℝ) * p.τ₁)) / (1 - Real.exp (-p.γ * p.τ₁)) :=
  periodicPulse_eq_of_mem_Ioc hp.τ₁_pos n ht

/-- Explicit closed-form formula for `sStar` on `(n * τ₂, (n + 1) * τ₂]` (`n : ℕ`). -/
theorem sStar_eq_of_mem_Ioc {p : IPMParams} (hp : p.HasStandingAssumptions) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioc ((n : ℝ) * p.τ₂) (((n : ℝ) + 1) * p.τ₂)) :
    p.sStar t = p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₂)) / (1 - Real.exp (-p.μ * p.τ₂)) :=
  periodicPulse_eq_of_mem_Ioc hp.τ₂_pos n ht

theorem periodic_vStar {p : IPMParams} (hp : p.HasStandingAssumptions) :
    Function.Periodic p.vStar p.τ₁ := periodic_periodicPulse p.vᵢ p.γ hp.τ₁_ne_zero
theorem periodic_sStar {p : IPMParams} (hp : p.HasStandingAssumptions) :
    Function.Periodic p.sStar p.τ₂ := periodic_periodicPulse p.sᵢ p.μ hp.τ₂_ne_zero

theorem vStarMin_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions) : 0 ≤ p.vStarMin :=
  div_nonneg (mul_nonneg hp.vᵢ_nonneg (Real.exp_pos _).le) hp.one_sub_exp_neg_γ_τ₁_pos.le
theorem sStarMin_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions) : 0 ≤ p.sStarMin :=
  div_nonneg (mul_nonneg hp.sᵢ_nonneg (Real.exp_pos _).le) hp.one_sub_exp_neg_μ_τ₂_pos.le
theorem vStarMin_le_vStar {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    p.vStarMin ≤ p.vStar t := min_le_periodicPulse hp.vᵢ_nonneg hp.γ_pos hp.τ₁_pos t
theorem sStarMin_le_sStar {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    p.sStarMin ≤ p.sStar t := min_le_periodicPulse hp.sᵢ_nonneg hp.μ_pos hp.τ₂_pos t
theorem vStar_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) : 0 ≤ p.vStar t :=
  (p.vStarMin_nonneg hp).trans (p.vStarMin_le_vStar hp t)
theorem sStar_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) : 0 ≤ p.sStar t :=
  (p.sStarMin_nonneg hp).trans (p.sStarMin_le_sStar hp t)
theorem vStar_le_vStarZeroPlus {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    p.vStar t ≤ p.vStarZeroPlus := periodicPulse_le_max hp.vᵢ_nonneg hp.γ_pos hp.τ₁_pos t
theorem sStar_le_sStarZeroPlus {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    p.sStar t ≤ p.sStarZeroPlus := periodicPulse_le_max hp.sᵢ_nonneg hp.μ_pos hp.τ₂_pos t
theorem vStarZeroPlus_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions) :
    0 ≤ p.vStarZeroPlus := (p.vStar_nonneg hp 0).trans (p.vStar_le_vStarZeroPlus hp 0)
theorem sStarZeroPlus_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions) :
    0 ≤ p.sStarZeroPlus := (p.sStar_nonneg hp 0).trans (p.sStar_le_sStarZeroPlus hp 0)

theorem vStar_int_mul {p : IPMParams} (hp : p.HasStandingAssumptions) (m : ℤ) :
    p.vStar ((m : ℝ) * p.τ₁) = p.vStarMin := periodicPulse_int_mul p.vᵢ p.γ hp.τ₁_pos m
theorem sStar_int_mul {p : IPMParams} (hp : p.HasStandingAssumptions) (m : ℤ) :
    p.sStar ((m : ℝ) * p.τ₂) = p.sStarMin := periodicPulse_int_mul p.sᵢ p.μ hp.τ₂_pos m
theorem vStar_nat_add_one_mul {p : IPMParams} (hp : p.HasStandingAssumptions) (n : ℕ) :
    p.vStar (((n : ℝ) + 1) * p.τ₁) = p.vStarMin := by simpa using p.vStar_int_mul hp ((n : ℤ) + 1)
theorem sStar_nat_add_one_mul {p : IPMParams} (hp : p.HasStandingAssumptions) (n : ℕ) :
    p.sStar (((n : ℝ) + 1) * p.τ₂) = p.sStarMin := by simpa using p.sStar_int_mul hp ((n : ℤ) + 1)

theorem vStarMin_add_vᵢ_eq_vStarZeroPlus {p : IPMParams} (hp : p.HasStandingAssumptions) :
    p.vStarMin + p.vᵢ = p.vStarZeroPlus := by
  rw [vStarMin_def, vStarZeroPlus_def, div_add' _ _ _ hp.one_sub_exp_neg_γ_τ₁_pos.ne']
  congr 1; ring
theorem sStarMin_add_sᵢ_eq_sStarZeroPlus {p : IPMParams} (hp : p.HasStandingAssumptions) :
    p.sStarMin + p.sᵢ = p.sStarZeroPlus := by
  rw [sStarMin_def, sStarZeroPlus_def, div_add' _ _ _ hp.one_sub_exp_neg_μ_τ₂_pos.ne']
  congr 1; ring

theorem vStar_eq_zero_of_vᵢ_eq_zero {p : IPMParams} (hv : p.vᵢ = 0) (t : ℝ) : p.vStar t = 0 := by
  simp [vStar_def, periodicPulse_def, hv]
theorem vStarZeroPlus_eq_zero_of_vᵢ_eq_zero {p : IPMParams} (hv : p.vᵢ = 0) :
    p.vStarZeroPlus = 0 := by simp [vStarZeroPlus_def, hv]
theorem vStarMin_eq_zero_of_vᵢ_eq_zero {p : IPMParams} (hv : p.vᵢ = 0) : p.vStarMin = 0 := by
  simp [vStarMin_def, hv]
theorem sStar_eq_zero_of_sᵢ_eq_zero {p : IPMParams} (hs : p.sᵢ = 0) (t : ℝ) : p.sStar t = 0 := by
  simp [sStar_def, periodicPulse_def, hs]
theorem sStarZeroPlus_eq_zero_of_sᵢ_eq_zero {p : IPMParams} (hs : p.sᵢ = 0) :
    p.sStarZeroPlus = 0 := by simp [sStarZeroPlus_def, hs]
theorem sStarMin_eq_zero_of_sᵢ_eq_zero {p : IPMParams} (hs : p.sᵢ = 0) : p.sStarMin = 0 := by
  simp [sStarMin_def, hs]

theorem vStarMin_pos_of_vᵢ_pos {p : IPMParams} (hp : p.HasStandingAssumptions) (hv : 0 < p.vᵢ) :
    0 < p.vStarMin := div_pos (mul_pos hv (Real.exp_pos _)) hp.one_sub_exp_neg_γ_τ₁_pos
theorem vStar_pos_of_vᵢ_pos {p : IPMParams} (hp : p.HasStandingAssumptions) (hv : 0 < p.vᵢ)
    (t : ℝ) : 0 < p.vStar t := (p.vStarMin_pos_of_vᵢ_pos hp hv).trans_le (p.vStarMin_le_vStar hp t)
theorem sStarMin_pos_of_sᵢ_pos {p : IPMParams} (hp : p.HasStandingAssumptions) (hs : 0 < p.sᵢ) :
    0 < p.sStarMin := div_pos (mul_pos hs (Real.exp_pos _)) hp.one_sub_exp_neg_μ_τ₂_pos
theorem sStar_pos_of_sᵢ_pos {p : IPMParams} (hp : p.HasStandingAssumptions) (hs : 0 < p.sᵢ)
    (t : ℝ) : 0 < p.sStar t := (p.sStarMin_pos_of_sᵢ_pos hp hs).trans_le (p.sStarMin_le_sStar hp t)

private theorem forall_ne_int_mul_of_pos_not_mem {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t)
    (hnot : ¬∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * τ) : ∀ m : ℤ, t ≠ (m : ℝ) * τ := by
  intro m hm
  have hm_int_pos : 0 < m := by exact_mod_cast (mul_pos_iff_of_pos_right hτ).mp (hm ▸ ht)
  lift m to ℕ using hm_int_pos.le
  exact hnot ⟨m, by omega, by simpa using hm⟩

theorem hasDerivAt_vStar {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ} (ht : 0 < t)
    (hnot : t ∉ p.bioImpulseSet) : HasDerivAt p.vStar (-p.γ * p.vStar t) t :=
  hasDerivAt_periodicPulse p.vᵢ p.γ hp.τ₁_pos (forall_ne_int_mul_of_pos_not_mem hp.τ₁_pos ht hnot)

theorem hasDerivAt_sStar {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ} (ht : 0 < t)
    (hnot : t ∉ p.chemImpulseSet) : HasDerivAt p.sStar (-p.μ * p.sStar t) t :=
  hasDerivAt_periodicPulse p.sᵢ p.μ hp.τ₂_pos (forall_ne_int_mul_of_pos_not_mem hp.τ₂_pos ht hnot)

theorem continuousWithinAt_vStar_Iic {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    ContinuousWithinAt p.vStar (Iic t) t :=
  continuousWithinAt_periodicPulse_Iic p.vᵢ p.γ hp.τ₁_pos t
theorem continuousWithinAt_sStar_Iic {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    ContinuousWithinAt p.sStar (Iic t) t :=
  continuousWithinAt_periodicPulse_Iic p.sᵢ p.μ hp.τ₂_pos t

theorem tendsto_vStar_zero_right {p : IPMParams} (hp : p.HasStandingAssumptions) :
    Tendsto p.vStar (𝓝[>] 0) (𝓝 p.vStarZeroPlus) := by
  have h := tendsto_periodicPulse_int_mul_nhdsGT p.vᵢ p.γ hp.τ₁_pos 0
  rwa [Int.cast_zero, zero_mul] at h

theorem tendsto_sStar_zero_right {p : IPMParams} (hp : p.HasStandingAssumptions) :
    Tendsto p.sStar (𝓝[>] 0) (𝓝 p.sStarZeroPlus) := by
  have h := tendsto_periodicPulse_int_mul_nhdsGT p.sᵢ p.μ hp.τ₂_pos 0
  rwa [Int.cast_zero, zero_mul] at h

theorem tendsto_vStar_nhdsGT {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ} (ht : 0 < t) :
    Tendsto p.vStar (𝓝[>] t) (𝓝 (p.vStar t + biopesticide (p.impulseJump t))) := by
  classical
  rw [biopesticide_impulseJump]
  by_cases hmem : t ∈ p.bioImpulseSet
  · simp only [hmem, ↓reduceIte]; rcases hmem with ⟨n, _, rfl⟩
    have hmin : p.vStar ((n : ℝ) * p.τ₁) = p.vStarMin := by simpa using p.vStar_int_mul hp (n : ℤ)
    rw [hmin, p.vStarMin_add_vᵢ_eq_vStarZeroPlus hp]
    have h := tendsto_periodicPulse_int_mul_nhdsGT p.vᵢ p.γ hp.τ₁_pos (n : ℤ)
    rwa [Int.cast_natCast] at h
  · simp only [hmem, ↓reduceIte, add_zero]
    exact (p.hasDerivAt_vStar hp ht hmem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_sStar_nhdsGT {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ} (ht : 0 < t) :
    Tendsto p.sStar (𝓝[>] t) (𝓝 (p.sStar t + chemPesticide (p.impulseJump t))) := by
  classical
  rw [chemPesticide_impulseJump]
  by_cases hmem : t ∈ p.chemImpulseSet
  · simp only [hmem, ↓reduceIte]; rcases hmem with ⟨n, _, rfl⟩
    have hmin : p.sStar ((n : ℝ) * p.τ₂) = p.sStarMin := by simpa using p.sStar_int_mul hp (n : ℤ)
    rw [hmin, p.sStarMin_add_sᵢ_eq_sStarZeroPlus hp]
    have h := tendsto_periodicPulse_int_mul_nhdsGT p.sᵢ p.μ hp.τ₂_pos (n : ℤ)
    rwa [Int.cast_natCast] at h
  · simp only [hmem, ↓reduceIte, add_zero]
    exact (p.hasDerivAt_sStar hp ht hmem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_vStar_nhdsGT_of_mem {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : t ∈ p.bioImpulseSet) : Tendsto p.vStar (𝓝[>] t) (𝓝 (p.vStar t + p.vᵢ)) := by
  simpa [biopesticide_impulseJump_of_mem ht] using
    p.tendsto_vStar_nhdsGT hp (p.pos_of_mem_bioImpulseSet hp ht)

theorem tendsto_vStar_nhdsGT_of_not_mem {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : 0 < t) (hnot : t ∉ p.bioImpulseSet) : Tendsto p.vStar (𝓝[>] t) (𝓝 (p.vStar t)) := by
  simpa [biopesticide_impulseJump_of_not_mem hnot] using p.tendsto_vStar_nhdsGT hp ht

theorem tendsto_sStar_nhdsGT_of_mem {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : t ∈ p.chemImpulseSet) : Tendsto p.sStar (𝓝[>] t) (𝓝 (p.sStar t + p.sᵢ)) := by
  simpa [chemPesticide_impulseJump_of_mem ht] using
    p.tendsto_sStar_nhdsGT hp (p.pos_of_mem_chemImpulseSet hp ht)

theorem tendsto_sStar_nhdsGT_of_not_mem {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : 0 < t) (hnot : t ∉ p.chemImpulseSet) : Tendsto p.sStar (𝓝[>] t) (𝓝 (p.sStar t)) := by
  simpa [chemPesticide_impulseJump_of_not_mem hnot] using p.tendsto_sStar_nhdsGT hp ht

/-- Non-trivial pest-eradication trajectory `E(t) = (k, 0, 0, v^*(t), s^*(t))`. -/
noncomputable def pestFreeOrbit (p : IPMParams) (t : ℝ) : State :=
  mkState p.k 0 0 (p.vStar t) (p.sStar t)
/-- Initial post-impulse state `(k, 0, 0, v^*(0⁺), s^*(0⁺))` of `pestFreeOrbit`. -/
noncomputable def pestFreeInitial (p : IPMParams) : State :=
  mkState p.k 0 0 p.vStarZeroPlus p.sStarZeroPlus
/-- Crop-extinct pest-eradication trajectory `(0, 0, 0, v^*(t), s^*(t))`. -/
noncomputable def trivialPestFreeOrbit (p : IPMParams) (t : ℝ) : State :=
  mkState 0 0 0 (p.vStar t) (p.sStar t)
/-- Initial post-impulse state `(0, 0, 0, v^*(0⁺), s^*(0⁺))` of `trivialPestFreeOrbit`. -/
noncomputable def trivialPestFreeInitial (p : IPMParams) : State :=
  mkState 0 0 0 p.vStarZeroPlus p.sStarZeroPlus

theorem pestFreeOrbit_def (p : IPMParams) (t : ℝ) :
    p.pestFreeOrbit t = mkState p.k 0 0 (p.vStar t) (p.sStar t) := rfl
theorem pestFreeInitial_def (p : IPMParams) :
    p.pestFreeInitial = mkState p.k 0 0 p.vStarZeroPlus p.sStarZeroPlus := rfl
theorem trivialPestFreeOrbit_def (p : IPMParams) (t : ℝ) :
    p.trivialPestFreeOrbit t = mkState 0 0 0 (p.vStar t) (p.sStar t) := rfl
theorem trivialPestFreeInitial_def (p : IPMParams) :
    p.trivialPestFreeInitial = mkState 0 0 0 p.vStarZeroPlus p.sStarZeroPlus := rfl

@[simp, grind =] theorem crop_pestFreeOrbit (p : IPMParams) (t : ℝ) :
    crop (p.pestFreeOrbit t) = p.k := rfl
@[simp, grind =] theorem susceptiblePest_pestFreeOrbit (p : IPMParams) (t : ℝ) :
    susceptiblePest (p.pestFreeOrbit t) = 0 := rfl
@[simp, grind =] theorem infectedPest_pestFreeOrbit (p : IPMParams) (t : ℝ) :
    infectedPest (p.pestFreeOrbit t) = 0 := rfl
@[simp, grind =] theorem biopesticide_pestFreeOrbit (p : IPMParams) (t : ℝ) :
    biopesticide (p.pestFreeOrbit t) = p.vStar t := rfl
@[simp, grind =] theorem chemPesticide_pestFreeOrbit (p : IPMParams) (t : ℝ) :
    chemPesticide (p.pestFreeOrbit t) = p.sStar t := rfl
@[simp, grind =] theorem crop_pestFreeInitial (p : IPMParams) : crop p.pestFreeInitial = p.k := rfl
@[simp, grind =] theorem susceptiblePest_pestFreeInitial (p : IPMParams) :
    susceptiblePest p.pestFreeInitial = 0 := rfl
@[simp, grind =] theorem infectedPest_pestFreeInitial (p : IPMParams) :
    infectedPest p.pestFreeInitial = 0 := rfl
@[simp, grind =] theorem biopesticide_pestFreeInitial (p : IPMParams) :
    biopesticide p.pestFreeInitial = p.vStarZeroPlus := rfl
@[simp, grind =] theorem chemPesticide_pestFreeInitial (p : IPMParams) :
    chemPesticide p.pestFreeInitial = p.sStarZeroPlus := rfl
@[simp, grind =] theorem crop_trivialPestFreeOrbit (p : IPMParams) (t : ℝ) :
    crop (p.trivialPestFreeOrbit t) = 0 := rfl
@[simp, grind =] theorem susceptiblePest_trivialPestFreeOrbit (p : IPMParams) (t : ℝ) :
    susceptiblePest (p.trivialPestFreeOrbit t) = 0 := rfl
@[simp, grind =] theorem infectedPest_trivialPestFreeOrbit (p : IPMParams) (t : ℝ) :
    infectedPest (p.trivialPestFreeOrbit t) = 0 := rfl
@[simp, grind =] theorem biopesticide_trivialPestFreeOrbit (p : IPMParams) (t : ℝ) :
    biopesticide (p.trivialPestFreeOrbit t) = p.vStar t := rfl
@[simp, grind =] theorem chemPesticide_trivialPestFreeOrbit (p : IPMParams) (t : ℝ) :
    chemPesticide (p.trivialPestFreeOrbit t) = p.sStar t := rfl
@[simp, grind =] theorem crop_trivialPestFreeInitial (p : IPMParams) :
    crop p.trivialPestFreeInitial = 0 := rfl
@[simp, grind =] theorem susceptiblePest_trivialPestFreeInitial (p : IPMParams) :
    susceptiblePest p.trivialPestFreeInitial = 0 := rfl
@[simp, grind =] theorem infectedPest_trivialPestFreeInitial (p : IPMParams) :
    infectedPest p.trivialPestFreeInitial = 0 := rfl
@[simp, grind =] theorem biopesticide_trivialPestFreeInitial (p : IPMParams) :
    biopesticide p.trivialPestFreeInitial = p.vStarZeroPlus := rfl
@[simp, grind =] theorem chemPesticide_trivialPestFreeInitial (p : IPMParams) :
    chemPesticide p.trivialPestFreeInitial = p.sStarZeroPlus := rfl

theorem pestFreeOrbit_mem_nonnegOrthant {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    p.pestFreeOrbit t ∈ ODE.nonnegOrthant (Fin 5) :=
  mkState_mem_nonnegOrthant_iff.mpr ⟨hp.k_nonneg, le_rfl, le_rfl, p.vStar_nonneg hp t,
    p.sStar_nonneg hp t⟩

theorem pestFreeInitial_mem_nonnegOrthant {p : IPMParams} (hp : p.HasStandingAssumptions) :
    p.pestFreeInitial ∈ ODE.nonnegOrthant (Fin 5) :=
  mkState_mem_nonnegOrthant_iff.mpr ⟨hp.k_nonneg, le_rfl, le_rfl, p.vStarZeroPlus_nonneg hp,
    p.sStarZeroPlus_nonneg hp⟩

private theorem isSolutionFrom_const_crop_pestFree {p : IPMParams}
    (hp : p.HasStandingAssumptions) {x₀ : ℝ}
    (hx₀ : p.r * x₀ * (1 - x₀ / p.k) = 0) :
    p.IsSolutionFrom (mkState x₀ 0 0 p.vStarZeroPlus p.sStarZeroPlus)
      (fun t ↦ mkState x₀ 0 0 (p.vStar t) (p.sStar t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tendsto_state_iff]
    simp only [crop_mkState, susceptiblePest_mkState, infectedPest_mkState,
      biopesticide_mkState, chemPesticide_mkState]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
      p.tendsto_vStar_zero_right hp, p.tendsto_sStar_zero_right hp⟩
  · intro t ht himp
    rw [mem_impulseSet_iff] at himp; push Not at himp
    rw [hasDerivAt_state_iff]
    simp only [crop_mkState, susceptiblePest_mkState, infectedPest_mkState,
      biopesticide_mkState, chemPesticide_mkState, crop_ipmDrift, susceptiblePest_ipmDrift,
      infectedPest_ipmDrift, biopesticide_ipmDrift, chemPesticide_ipmDrift,
      hx₀, mul_zero, zero_mul, sub_zero, zero_sub, zero_add]
    exact ⟨hasDerivAt_const t x₀, hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ),
      by simpa [neg_mul] using p.hasDerivAt_vStar hp ht himp.1,
      p.hasDerivAt_sStar hp ht himp.2⟩
  · intro t _; rw [continuousWithinAt_state_iff]
    simp only [crop_mkState, susceptiblePest_mkState, infectedPest_mkState,
      biopesticide_mkState, chemPesticide_mkState]
    exact ⟨continuousWithinAt_const, continuousWithinAt_const, continuousWithinAt_const,
      p.continuousWithinAt_vStar_Iic hp t, p.continuousWithinAt_sStar_Iic hp t⟩
  · intro t ht; rw [tendsto_state_iff]
    simp only [crop_mkState, susceptiblePest_mkState, infectedPest_mkState,
      biopesticide_mkState, chemPesticide_mkState, crop_add, susceptiblePest_add,
      infectedPest_add, biopesticide_add, chemPesticide_add, crop_impulseJump,
      susceptiblePest_impulseJump, infectedPest_impulseJump, add_zero]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
      p.tendsto_vStar_nhdsGT hp ht, p.tendsto_sStar_nhdsGT hp ht⟩

/-- Under standing assumptions, `pestFreeOrbit` solves the double-impulsive IPM system from
`pestFreeInitial`. -/
theorem isSolutionFrom_pestFreeOrbit {p : IPMParams} (hp : p.HasStandingAssumptions) :
    p.IsSolutionFrom p.pestFreeInitial p.pestFreeOrbit :=
  isSolutionFrom_const_crop_pestFree hp (by simp [div_self hp.k_ne_zero])

/-- Under standing assumptions, `trivialPestFreeOrbit` solves the double-impulsive IPM system from
`trivialPestFreeInitial`. -/
theorem isSolutionFrom_trivialPestFreeOrbit {p : IPMParams} (hp : p.HasStandingAssumptions) :
    p.IsSolutionFrom p.trivialPestFreeInitial p.trivialPestFreeOrbit :=
  isSolutionFrom_const_crop_pestFree hp (by simp)

/-- When `τ₁ = τ₂`, `pestFreeOrbit` is periodic with period `τ₁`. -/
theorem periodic_pestFreeOrbit_of_eq {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂) : Function.Periodic p.pestFreeOrbit p.τ₁ := fun t ↦ by
  rw [state_ext_iff]
  have hs : p.sStar (t + p.τ₁) = p.sStar t := by rw [hτ]; exact p.periodic_sStar hp t
  simp [p.periodic_vStar hp t, hs]

/-- Whenever `n₁ * τ₁ = n₂ * τ₂`, `pestFreeOrbit` is periodic with period `n₁ * τ₁`. -/
theorem periodic_pestFreeOrbit_of_commensurable {p : IPMParams} (hp : p.HasStandingAssumptions)
    {n₁ n₂ : ℕ} (hcomm : (n₁ : ℝ) * p.τ₁ = (n₂ : ℝ) * p.τ₂) :
    Function.Periodic p.pestFreeOrbit ((n₁ : ℝ) * p.τ₁) := fun t ↦ by
  rw [state_ext_iff]
  have hs : p.sStar (t + (n₁ : ℝ) * p.τ₁) = p.sStar t := by
    rw [hcomm]; exact (p.periodic_sStar hp).nat_mul n₂ t
  simp [(p.periodic_vStar hp).nat_mul n₁ t, hs]

/-! ## 5. Lyapunov, Local Asymptotic, and Global Asymptotic Stability Definitions -/

/-- Local Lyapunov stability of `pestFreeOrbit`. -/
def IsLocallyStablePestFree (p : IPMParams) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ X₀ : State, ∀ X : ℝ → State,
    p.IsSolutionFrom X₀ X → ‖X₀ - p.pestFreeInitial‖ < δ →
      ∀ t > 0, ‖X t - p.pestFreeOrbit t‖ < ε

/-- Local asymptotic stability of `pestFreeOrbit`. -/
def IsLocallyAsymptoticallyStablePestFree (p : IPMParams) : Prop :=
  p.IsLocallyStablePestFree ∧
    ∃ δ₀ > 0, ∀ X₀ : State, ∀ X : ℝ → State,
      p.IsSolutionFrom X₀ X → ‖X₀ - p.pestFreeInitial‖ < δ₀ →
        Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0)

/-- Global asymptotic stability of `pestFreeOrbit` across all biologically feasible trajectories
in `ODE.nonnegOrthant (Fin 5)` with `0 < crop X₀`. -/
def IsGloballyAsymptoticallyStablePestFree (p : IPMParams) : Prop :=
  p.IsLocallyStablePestFree ∧
    ∀ X₀ ∈ ODE.nonnegOrthant (Fin 5), 0 < crop X₀ → ∀ X : ℝ → State,
      p.IsSolutionFrom X₀ X → Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0)

theorem isLocallyStablePestFree_def (p : IPMParams) :
    p.IsLocallyStablePestFree = (∀ ε > 0, ∃ δ > 0, ∀ X₀ : State, ∀ X : ℝ → State,
      p.IsSolutionFrom X₀ X → ‖X₀ - p.pestFreeInitial‖ < δ →
        ∀ t > 0, ‖X t - p.pestFreeOrbit t‖ < ε) := rfl
theorem isLocallyStablePestFree_iff {p : IPMParams} :
    p.IsLocallyStablePestFree ↔ ∀ ε > 0, ∃ δ > 0, ∀ X₀ : State, ∀ X : ℝ → State,
      p.IsSolutionFrom X₀ X → ‖X₀ - p.pestFreeInitial‖ < δ →
        ∀ t > 0, ‖X t - p.pestFreeOrbit t‖ < ε := Iff.rfl

theorem isLocallyAsymptoticallyStablePestFree_def (p : IPMParams) :
    p.IsLocallyAsymptoticallyStablePestFree = (p.IsLocallyStablePestFree ∧
      ∃ δ₀ > 0, ∀ X₀ : State, ∀ X : ℝ → State,
        p.IsSolutionFrom X₀ X → ‖X₀ - p.pestFreeInitial‖ < δ₀ →
          Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0)) := rfl
theorem isLocallyAsymptoticallyStablePestFree_iff {p : IPMParams} :
    p.IsLocallyAsymptoticallyStablePestFree ↔ p.IsLocallyStablePestFree ∧
      ∃ δ₀ > 0, ∀ X₀ : State, ∀ X : ℝ → State,
        p.IsSolutionFrom X₀ X → ‖X₀ - p.pestFreeInitial‖ < δ₀ →
          Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0) := Iff.rfl

theorem isGloballyAsymptoticallyStablePestFree_def (p : IPMParams) :
    p.IsGloballyAsymptoticallyStablePestFree = (p.IsLocallyStablePestFree ∧
      ∀ X₀ ∈ ODE.nonnegOrthant (Fin 5), 0 < crop X₀ → ∀ X : ℝ → State,
        p.IsSolutionFrom X₀ X → Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0)) := rfl
theorem isGloballyAsymptoticallyStablePestFree_iff {p : IPMParams} :
    p.IsGloballyAsymptoticallyStablePestFree ↔ p.IsLocallyStablePestFree ∧
      ∀ X₀ ∈ ODE.nonnegOrthant (Fin 5), 0 < crop X₀ → ∀ X : ℝ → State,
        p.IsSolutionFrom X₀ X → Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0) := Iff.rfl

/-- Coordinatewise characterization of `X(t) - pestFreeOrbit(t) → 0` as `t → ∞`. -/
theorem tendsto_sub_pestFreeOrbit_iff {p : IPMParams} {X : ℝ → State} :
    Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0) ↔
      Tendsto (crop ∘ X) atTop (𝓝 p.k) ∧
        Tendsto (susceptiblePest ∘ X) atTop (𝓝 0) ∧
        Tendsto (infectedPest ∘ X) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ biopesticide (X t) - p.vStar t) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ chemPesticide (X t) - p.sStar t) atTop (𝓝 0) := by
  rw [tendsto_state_iff]
  simp only [crop_sub, crop_pestFreeOrbit, crop_zero, susceptiblePest_sub,
    susceptiblePest_pestFreeOrbit, sub_zero, susceptiblePest_zero, infectedPest_sub,
    infectedPest_pestFreeOrbit, infectedPest_zero, biopesticide_sub, biopesticide_pestFreeOrbit,
    biopesticide_zero, chemPesticide_sub, chemPesticide_pestFreeOrbit, chemPesticide_zero,
    tendsto_sub_nhds_zero_iff]
  rfl

end IPMParams

end Papers.arxiv_2304_13548
