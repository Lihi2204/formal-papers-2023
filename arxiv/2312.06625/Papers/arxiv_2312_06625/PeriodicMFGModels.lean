module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v2), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2312_06625.TorusPeriodicSetup

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Stationary and Time-Dependent MFG Benchmark Models

This module formalizes all concrete periodic mean field game (MFG) systems from Section 5 of
Guo, Mou, Yang, and Zhou, "Decoding Mean Field Games from Population and Environment Observations
By Gaussian Processes" (`arXiv:2312.06625v2`), together with `UnitAddTorus (Fin 2)` equivalences,
potential shift invariance `(V, Hbar) ↦ (V + C, Hbar + C)`, and concrete non-trivial solution
witnesses, under standard Lean axioms.

## Main declarations

* `SolvesStationaryPeriodicMFGOn`, `SolvesStationaryQuadMFG`,
  `solvesStationaryQuadMFG_iff_unitSquareHalfIco`: general and quadratic periodic stationary MFG
  models over `Fin 2 → ℝ`.
* `SolvesStationaryTorusQuadMFG`, `solvesStationaryTorusQuadMFG_iff_lift`,
  `exists_solvesStationaryTorusQuadMFG_of_continuous`: quotient formulation on
  `UnitAddTorus (Fin 2)`.
* `SolvesStationaryLocalMFG`, `nonlocalGaussianCoupling`, `SolvesStationaryNonlocalMFG`,
  `IsMisspecifiedRecoveryPair`: local power-law coupling, nonlocal Gaussian-convolution coupling,
  and misspecified recovery model pair.
* `SolvesTimeDepPeriodicQuadMFG`: 1D time-dependent periodic MFG model (Section 5.5).
* `stationaryPeriodicMFGOn_potential_shift`, `stationaryQuadMFG_potential_shift`,
  `stationaryTorusQuadMFG_potential_shift`, `stationaryLocalMFG_potential_shift`,
  `stationaryNonlocalMFG_potential_shift`, `misspecifiedRecoveryPair_potential_shift`:
  potential-ergodic-constant shift invariance.
* `witness_stationaryQuadMFG_const`, `witness_stationaryTorusQuadMFG_const`,
  `witness_nonconstant_stationaryQuadMFG_and_gauge`, `witness_stationaryNonlocalMFG`,
  `witness_misspecifiedRecoveryPair`, `witness_timeDepPeriodicQuadMFG`: non-trivial solution
  witnesses across all benchmark models.

## Source correspondence

* Sections 5.1–5.5 (`arXiv:2312.06625v2`, `\eqref{exp:smfg}`, `\eqref{exp:smfguk}`, nonlocal
  coupling, misspecified recovery, and time-dependent periodic MFG).

## Formalization Notes

* In Section 5.3 (`main.tex` captions for `fig:contour3` and `tab:recovered lengthscale`), the
  exponent sign in the Gaussian kernel is misprinted as `+(x-y)^2/(2σ^2)` instead of
  `-|x-y|^2/(2σ^2)` as defined in the section body (`main.tex` line 1100);
  `nonlocalGaussianCoupling` uses the correct negative squared norm.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2312_06625

private theorem contDiff_coord_model {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff

/-! ### Stationary periodic MFG models -/

/-- Stationary periodic MFG system on `Fin 2 → ℝ` evaluated on `Ω`. -/
def SolvesStationaryPeriodicMFGOn (Ω : Set (Fin 2 → ℝ)) (ν : ℝ)
    (Γ : ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) : Prop :=
  IsLatticePeriodic u ∧ IsLatticePeriodic m ∧ IsLatticePeriodic V ∧ (∀ x, 0 ≤ m x) ∧
  (∫ x in unitSquare01, u x) = 0 ∧ (∫ x in unitSquare01, m x) = 1 ∧
  (∀ x ∈ Ω, -ν * coordLaplacian u x + sqEuclideanNorm (coordGrad u x) / 2 = Γ m x - V x + Hbar) ∧
  (∀ x ∈ Ω, -ν * coordLaplacian m x - coordDiv (fun y ↦ m y • coordGrad u y) x = 0)

theorem SolvesStationaryPeriodicMFGOn_def (Ω : Set (Fin 2 → ℝ)) (ν : ℝ)
    (Γ : ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) :
    SolvesStationaryPeriodicMFGOn Ω ν Γ u m V Hbar = (IsLatticePeriodic u ∧ IsLatticePeriodic m ∧
      IsLatticePeriodic V ∧ (∀ x, 0 ≤ m x) ∧ (∫ x in unitSquare01, u x) = 0 ∧
      (∫ x in unitSquare01, m x) = 1 ∧ (∀ x ∈ Ω, -ν * coordLaplacian u x +
        sqEuclideanNorm (coordGrad u x) / 2 = Γ m x - V x + Hbar) ∧
      (∀ x ∈ Ω, -ν * coordLaplacian m x - coordDiv (fun y ↦ m y • coordGrad u y) x = 0)) := by rfl

theorem SolvesStationaryPeriodicMFGOn_iff (Ω : Set (Fin 2 → ℝ)) (ν : ℝ)
    (Γ : ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) :
    SolvesStationaryPeriodicMFGOn Ω ν Γ u m V Hbar ↔ IsLatticePeriodic u ∧ IsLatticePeriodic m ∧
      IsLatticePeriodic V ∧ (∀ x, 0 ≤ m x) ∧ (∫ x in unitSquare01, u x) = 0 ∧
      (∫ x in unitSquare01, m x) = 1 ∧ (∀ x ∈ Ω, -ν * coordLaplacian u x +
        sqEuclideanNorm (coordGrad u x) / 2 = Γ m x - V x + Hbar) ∧
      (∀ x ∈ Ω, -ν * coordLaplacian m x - coordDiv (fun y ↦ m y • coordGrad u y) x = 0) := Iff.rfl

/-- Stationary periodic quadratic MFG with local coupling `m^2` over `Fin 2 → ℝ`. -/
def SolvesStationaryQuadMFG (ν : ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) : Prop :=
  SolvesStationaryPeriodicMFGOn Set.univ ν (fun m x ↦ (m x) ^ 2) u m V Hbar

theorem SolvesStationaryQuadMFG_def (ν : ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) :
    SolvesStationaryQuadMFG ν u m V Hbar =
      SolvesStationaryPeriodicMFGOn Set.univ ν (fun m x ↦ (m x) ^ 2) u m V Hbar := by rfl

@[simp] theorem SolvesStationaryQuadMFG_iff (ν : ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) :
    SolvesStationaryQuadMFG ν u m V Hbar ↔
      (∀ k : Fin 2 → ℤ, Function.Periodic u (fun i ↦ (k i : ℝ))) ∧
      (∀ k : Fin 2 → ℤ, Function.Periodic m (fun i ↦ (k i : ℝ))) ∧
      (∀ k : Fin 2 → ℤ, Function.Periodic V (fun i ↦ (k i : ℝ))) ∧ (∀ x, 0 ≤ m x) ∧
      (∫ x in unitSquare01, u x) = 0 ∧ (∫ x in unitSquare01, m x) = 1 ∧
      (∀ x, -ν * coordLaplacian u x + sqEuclideanNorm (coordGrad u x) / 2 = (m x) ^ 2 - V x + Hbar)
      ∧ (∀ x, -ν * coordLaplacian m x - coordDiv (fun y ↦ m y • coordGrad u y) x = 0) := by
  simp [SolvesStationaryQuadMFG_def, SolvesStationaryPeriodicMFGOn_def]

/-- Evaluating a `ℤ^2`-periodic local-coupling PDE on `[-1/2, 1/2)^2` equals all of `ℝ^2`. -/
theorem solvesStationaryQuadMFG_iff_unitSquareHalfIco (ν : ℝ) (u m V : (Fin 2 → ℝ) → ℝ)
    (Hbar : ℝ) : SolvesStationaryQuadMFG ν u m V Hbar ↔
      SolvesStationaryPeriodicMFGOn unitSquareHalfIco ν (fun m x ↦ (m x) ^ 2) u m V Hbar := by
  have hshift : ∀ x : Fin 2 → ℝ, ∃ (k : Fin 2 → ℤ) (y : Fin 2 → ℝ),
      y ∈ unitSquareHalfIco ∧ x = y + fun i ↦ (k i : ℝ) := fun x ↦ by
    let k : Fin 2 → ℤ := fun i ↦ Int.floor (x i + 1 / 2)
    let y : Fin 2 → ℝ := fun i ↦ x i - (k i : ℝ)
    exact ⟨k, y, (mem_unitSquareHalfIco_iff y).2 fun i ↦ ⟨by linarith [Int.floor_le (x i + 1 / 2)],
      by linarith [Int.lt_floor_add_one (x i + 1 / 2)]⟩, funext fun i ↦ by dsimp [y]; ring⟩
  rw [SolvesStationaryQuadMFG_def, SolvesStationaryPeriodicMFGOn_iff,
    SolvesStationaryPeriodicMFGOn_iff]
  refine ⟨fun ⟨hu, hm, hV, hpos, hiu, him, hhjb, hfp⟩ ↦
      ⟨hu, hm, hV, hpos, hiu, him, fun x _ ↦ hhjb x (Set.mem_univ x),
        fun x _ ↦ hfp x (Set.mem_univ x)⟩,
    fun ⟨hu, hm, hV, hpos, hiu, him, hhjb, hfp⟩ ↦ ⟨hu, hm, hV, hpos, hiu, him, fun x _ ↦ ?_,
      fun x _ ↦ ?_⟩⟩
  · obtain ⟨k, y, hy, rfl⟩ := hshift x
    have hu' := (IsLatticePeriodic_iff u).1 hu k
    have hm' := (IsLatticePeriodic_iff m).1 hm k
    have hV' := (IsLatticePeriodic_iff V).1 hV k
    rw [(IsLatticePeriodic_iff _).1 hu.coordLaplacian k y, coordGrad_periodic hu' y, hm' y, hV' y]
    exact hhjb y hy
  · obtain ⟨k, y, hy, rfl⟩ := hshift x
    have hu' := (IsLatticePeriodic_iff u).1 hu k
    have hm' := (IsLatticePeriodic_iff m).1 hm k
    have hflux_per : Function.Periodic (fun z ↦ m z • coordGrad u z) (fun i ↦ (k i : ℝ)) :=
      fun z ↦ by simp [hm' z, coordGrad_periodic hu' z]
    rw [(IsLatticePeriodic_iff _).1 hm.coordLaplacian k y, coordDiv_periodic hflux_per y]
    exact hfp y hy

/-- Stationary quadratic MFG formulated directly on `UnitAddTorus (Fin 2)`. -/
def SolvesStationaryTorusQuadMFG (ν : ℝ) (u m V : UnitAddTorus (Fin 2) → ℝ) (Hbar : ℝ) : Prop :=
  (∀ z, 0 ≤ m z) ∧ (∫ z : UnitAddTorus (Fin 2), u z) = 0 ∧
  (∫ z : UnitAddTorus (Fin 2), m z) = 1 ∧ (∀ x : Fin 2 → ℝ, -ν * coordLaplacian (torusLift u) x +
    sqEuclideanNorm (coordGrad (torusLift u) x) / 2 = (torusLift m x) ^ 2 - torusLift V x + Hbar) ∧
  (∀ x : Fin 2 → ℝ, -ν * coordLaplacian (torusLift m) x -
    coordDiv (fun y ↦ torusLift m y • coordGrad (torusLift u) y) x = 0)

theorem SolvesStationaryTorusQuadMFG_def (ν : ℝ) (u m V : UnitAddTorus (Fin 2) → ℝ)
    (Hbar : ℝ) : SolvesStationaryTorusQuadMFG ν u m V Hbar = ((∀ z, 0 ≤ m z) ∧
      (∫ z : UnitAddTorus (Fin 2), u z) = 0 ∧ (∫ z : UnitAddTorus (Fin 2), m z) = 1 ∧
      (∀ x : Fin 2 → ℝ, -ν * coordLaplacian (torusLift u) x +
        sqEuclideanNorm (coordGrad (torusLift u) x) / 2 =
        (torusLift m x) ^ 2 - torusLift V x + Hbar) ∧ (∀ x : Fin 2 → ℝ,
        -ν * coordLaplacian (torusLift m) x -
          coordDiv (fun y ↦ torusLift m y • coordGrad (torusLift u) y) x = 0)) := by rfl

@[simp] theorem SolvesStationaryTorusQuadMFG_iff (ν : ℝ) (u m V : UnitAddTorus (Fin 2) → ℝ)
    (Hbar : ℝ) : SolvesStationaryTorusQuadMFG ν u m V Hbar ↔ (∀ z, 0 ≤ m z) ∧
      (∫ z : UnitAddTorus (Fin 2), u z) = 0 ∧ (∫ z : UnitAddTorus (Fin 2), m z) = 1 ∧
      (∀ x : Fin 2 → ℝ, -ν * coordLaplacian (torusLift u) x +
        sqEuclideanNorm (coordGrad (torusLift u) x) / 2 =
        (torusLift m x) ^ 2 - torusLift V x + Hbar) ∧ (∀ x : Fin 2 → ℝ,
        -ν * coordLaplacian (torusLift m) x -
          coordDiv (fun y ↦ torusLift m y • coordGrad (torusLift u) y) x = 0) := Iff.rfl

/-- Equivalence between `UnitAddTorus (Fin 2)` solutions and lifted `ℤ²`-periodic solutions. -/
theorem solvesStationaryTorusQuadMFG_iff_lift (ν : ℝ) (u m V : UnitAddTorus (Fin 2) → ℝ)
    (Hbar : ℝ) : SolvesStationaryTorusQuadMFG ν u m V Hbar ↔
      SolvesStationaryQuadMFG ν (torusLift u) (torusLift m) (torusLift V) Hbar := by
  rw [SolvesStationaryTorusQuadMFG_iff, SolvesStationaryQuadMFG_def,
    SolvesStationaryPeriodicMFGOn_iff]
  have hiu := integral_unitAddTorus_finTwo_eq_setIntegral_unitSquare01 u
  have him := integral_unitAddTorus_finTwo_eq_setIntegral_unitSquare01 m
  have hpos : (∀ z : UnitAddTorus (Fin 2), 0 ≤ m z) ↔ ∀ x : Fin 2 → ℝ, 0 ≤ torusLift m x := by
    refine ⟨fun h x ↦ by rw [torusLift_apply]; exact h _, fun h z ↦ ?_⟩
    obtain ⟨x, hx⟩ := TauCeti.UnitAddTorus.surjective_coe z
    simpa [torusLift_apply, hx] using h x
  exact ⟨fun ⟨hm0, hu0, hm1, hhjb, hfp⟩ ↦ ⟨isLatticePeriodic_torusLift u,
    isLatticePeriodic_torusLift m, isLatticePeriodic_torusLift V, hpos.1 hm0, hiu ▸ hu0,
    him ▸ hm1, fun x _ ↦ hhjb x, fun x _ ↦ hfp x⟩, fun ⟨_, _, _, hm0, hu0, hm1, hhjb, hfp⟩ ↦
    ⟨hpos.2 hm0, hiu.trans hu0, him.trans hm1, fun x ↦ hhjb x (Set.mem_univ x),
      fun x ↦ hfp x (Set.mem_univ x)⟩⟩

/-- Continuous `ℤ²`-periodic solutions descend to continuous solutions on `UnitAddTorus (Fin 2)`. -/
theorem exists_solvesStationaryTorusQuadMFG_of_continuous {ν : ℝ} {u m V : (Fin 2 → ℝ) → ℝ}
    {Hbar : ℝ} (hsol : SolvesStationaryQuadMFG ν u m V Hbar)
    (hu_cont : Continuous u) (hm_cont : Continuous m) (hV_cont : Continuous V) :
    ∃ (uT mT VT : UnitAddTorus (Fin 2) → ℝ), Continuous uT ∧ Continuous mT ∧ Continuous VT ∧
      torusLift uT = u ∧ torusLift mT = m ∧ torusLift VT = V ∧
      SolvesStationaryTorusQuadMFG ν uT mT VT Hbar := by
  rw [SolvesStationaryQuadMFG_def, SolvesStationaryPeriodicMFGOn_iff] at hsol
  rcases hsol with ⟨hu_per, hm_per, hV_per, hpos, hiu, him, hhjb, hfp⟩
  obtain ⟨uT, huT_cont, huT_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq (d := Fin 2)
    hu_cont ((IsLatticePeriodic_iff u).1 hu_per)
  obtain ⟨mT, hmT_cont, hmT_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq (d := Fin 2)
    hm_cont ((IsLatticePeriodic_iff m).1 hm_per)
  obtain ⟨VT, hVT_cont, hVT_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq (d := Fin 2)
    hV_cont ((IsLatticePeriodic_iff V).1 hV_per)
  have huL : torusLift uT = u := funext fun x ↦ by rw [torusLift_apply]; exact huT_eq x
  have hmL : torusLift mT = m := funext fun x ↦ by rw [torusLift_apply]; exact hmT_eq x
  have hVL : torusLift VT = V := funext fun x ↦ by rw [torusLift_apply]; exact hVT_eq x
  refine ⟨uT, mT, VT, huT_cont, hmT_cont, hVT_cont, huL, hmL, hVL, ?_⟩
  rw [solvesStationaryTorusQuadMFG_iff_lift, huL, hmL, hVL, SolvesStationaryQuadMFG_def,
    SolvesStationaryPeriodicMFGOn_iff]
  exact ⟨hu_per, hm_per, hV_per, hpos, hiu, him, hhjb, hfp⟩

/-- Stationary periodic MFG with unknown local power-law coupling `Γ(m) = m ^ α` (`0 < α`). -/
def SolvesStationaryLocalMFG (α : ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) : Prop :=
  0 < α ∧ SolvesStationaryPeriodicMFGOn Set.univ 1 (fun m x ↦ (m x) ^ α) u m V Hbar

theorem SolvesStationaryLocalMFG_def (α : ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) :
    SolvesStationaryLocalMFG α u m V Hbar =
      (0 < α ∧ SolvesStationaryPeriodicMFGOn Set.univ 1 (fun m x ↦ (m x) ^ α) u m V Hbar) := by rfl

@[simp] theorem SolvesStationaryLocalMFG_iff (α : ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) :
    SolvesStationaryLocalMFG α u m V Hbar ↔ 0 < α ∧
      (∀ k : Fin 2 → ℤ, Function.Periodic u (fun i ↦ (k i : ℝ))) ∧
      (∀ k : Fin 2 → ℤ, Function.Periodic m (fun i ↦ (k i : ℝ))) ∧
      (∀ k : Fin 2 → ℤ, Function.Periodic V (fun i ↦ (k i : ℝ))) ∧ (∀ x, 0 ≤ m x) ∧
      (∫ x in unitSquare01, u x) = 0 ∧ (∫ x in unitSquare01, m x) = 1 ∧
      (∀ x, -coordLaplacian u x + sqEuclideanNorm (coordGrad u x) / 2 = (m x) ^ α - V x + Hbar) ∧
      (∀ x, -coordLaplacian m x - coordDiv (fun y ↦ m y • coordGrad u y) x = 0) := by
  simp [SolvesStationaryLocalMFG_def, SolvesStationaryPeriodicMFGOn_def]

theorem solvesStationaryLocalMFG_two_iff (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) :
    SolvesStationaryLocalMFG 2 u m V Hbar ↔ SolvesStationaryQuadMFG 1 u m V Hbar := by
  simp only [SolvesStationaryLocalMFG_iff, SolvesStationaryQuadMFG_iff,
    show (0 : ℝ) < 2 by norm_num, true_and, Real.rpow_two, neg_mul, one_mul]

/-- Nonlocal Gaussian-convolution coupling on `[0, 1]^2`. -/
def nonlocalGaussianCoupling (σ : ℝ) (m : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∫ y in unitSquare01, Real.exp (-sqEuclideanNorm (x - y) / (2 * σ ^ 2)) * m y

theorem nonlocalGaussianCoupling_def (σ : ℝ) (m : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    nonlocalGaussianCoupling σ m x =
      ∫ y in unitSquare01, Real.exp (-sqEuclideanNorm (x - y) / (2 * σ ^ 2)) * m y := by rfl

@[simp] theorem nonlocalGaussianCoupling_apply (σ : ℝ) (m : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    nonlocalGaussianCoupling σ m x =
      ∫ y in unitSquare01, Real.exp (-sqEuclideanNorm (x - y) / (2 * σ ^ 2)) * m y := by rfl

/-- Stationary periodic MFG with nonlocal Gaussian-convolution coupling (`0 < σ`). -/
def SolvesStationaryNonlocalMFG (σ : ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) : Prop :=
  0 < σ ∧ SolvesStationaryPeriodicMFGOn unitSquare01Ico 1 (nonlocalGaussianCoupling σ) u m V Hbar

theorem SolvesStationaryNonlocalMFG_def (σ : ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) :
    SolvesStationaryNonlocalMFG σ u m V Hbar = (0 < σ ∧
      SolvesStationaryPeriodicMFGOn unitSquare01Ico 1
        (nonlocalGaussianCoupling σ) u m V Hbar) := by rfl

@[simp] theorem SolvesStationaryNonlocalMFG_iff (σ : ℝ) (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ) :
    SolvesStationaryNonlocalMFG σ u m V Hbar ↔ 0 < σ ∧
      (∀ k : Fin 2 → ℤ, Function.Periodic u (fun i ↦ (k i : ℝ))) ∧
      (∀ k : Fin 2 → ℤ, Function.Periodic m (fun i ↦ (k i : ℝ))) ∧
      (∀ k : Fin 2 → ℤ, Function.Periodic V (fun i ↦ (k i : ℝ))) ∧ (∀ x, 0 ≤ m x) ∧
      (∫ x in unitSquare01, u x) = 0 ∧ (∫ x in unitSquare01, m x) = 1 ∧
      (∀ x ∈ unitSquare01Ico, -coordLaplacian u x + sqEuclideanNorm (coordGrad u x) / 2 =
        nonlocalGaussianCoupling σ m x - V x + Hbar) ∧ (∀ x ∈ unitSquare01Ico,
        -coordLaplacian m x - coordDiv (fun y ↦ m y • coordGrad u y) x = 0) := by
  simp [SolvesStationaryNonlocalMFG_def, SolvesStationaryPeriodicMFGOn_def]

/-- Misspecified recovery pairing: local `m^2` ground truth vs nonlocal Gaussian recovery. -/
def IsMisspecifiedRecoveryPair (σ : ℝ) (uTrue mTrue VTrue : (Fin 2 → ℝ) → ℝ) (HbarTrue : ℝ)
    (uRec mRec VRec : (Fin 2 → ℝ) → ℝ) (HbarRec : ℝ) : Prop :=
  SolvesStationaryLocalMFG 2 uTrue mTrue VTrue HbarTrue ∧
  SolvesStationaryNonlocalMFG σ uRec mRec VRec HbarRec

theorem IsMisspecifiedRecoveryPair_def (σ : ℝ) (uTrue mTrue VTrue : (Fin 2 → ℝ) → ℝ)
    (HbarTrue : ℝ) (uRec mRec VRec : (Fin 2 → ℝ) → ℝ) (HbarRec : ℝ) :
    IsMisspecifiedRecoveryPair σ uTrue mTrue VTrue HbarTrue uRec mRec VRec HbarRec =
      (SolvesStationaryLocalMFG 2 uTrue mTrue VTrue HbarTrue ∧
      SolvesStationaryNonlocalMFG σ uRec mRec VRec HbarRec) := by rfl

@[simp] theorem IsMisspecifiedRecoveryPair_iff (σ : ℝ) (uTrue mTrue VTrue : (Fin 2 → ℝ) → ℝ)
    (HbarTrue : ℝ) (uRec mRec VRec : (Fin 2 → ℝ) → ℝ) (HbarRec : ℝ) :
    IsMisspecifiedRecoveryPair σ uTrue mTrue VTrue HbarTrue uRec mRec VRec HbarRec ↔
      SolvesStationaryLocalMFG 2 uTrue mTrue VTrue HbarTrue ∧
      SolvesStationaryNonlocalMFG σ uRec mRec VRec HbarRec := Iff.rfl

/-- 1D time-dependent periodic MFG with quadratic Hamiltonian and `m^2 - V(x)` coupling on
`(0, T) × [-1/2, 1/2)`. -/
def SolvesTimeDepPeriodicQuadMFG (T ν : ℝ) (V m₀ uT : (Fin 1 → ℝ) → ℝ)
    (u m : ℝ → (Fin 1 → ℝ) → ℝ) : Prop :=
  0 < T ∧ IsLatticePeriodic V ∧
  (∀ t ∈ Set.Icc 0 T, IsLatticePeriodic (u t) ∧ IsLatticePeriodic (m t)) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin 1 → ℝ,
    -deriv (fun s ↦ u s x) t - ν * coordLaplacian (u t) x +
      sqEuclideanNorm (coordGrad (u t) x) / 2 = (m t x) ^ 2 - V x) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin 1 → ℝ,
    deriv (fun s ↦ m s x) t - ν * coordLaplacian (m t) x -
      coordDiv (fun y ↦ m t y • coordGrad (u t) y) x = 0) ∧
  (∀ x : Fin 1 → ℝ, m 0 x = m₀ x ∧ u T x = uT x) ∧
  (∀ t ∈ Set.Icc 0 T, (∀ x : Fin 1 → ℝ, 0 ≤ m t x) ∧
    (∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, m t x) = 1)

theorem SolvesTimeDepPeriodicQuadMFG_def (T ν : ℝ) (V m₀ uT : (Fin 1 → ℝ) → ℝ)
    (u m : ℝ → (Fin 1 → ℝ) → ℝ) :
    SolvesTimeDepPeriodicQuadMFG T ν V m₀ uT u m = (0 < T ∧ IsLatticePeriodic V ∧
      (∀ t ∈ Set.Icc 0 T, IsLatticePeriodic (u t) ∧ IsLatticePeriodic (m t)) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin 1 → ℝ,
        -deriv (fun s ↦ u s x) t - ν * coordLaplacian (u t) x +
          sqEuclideanNorm (coordGrad (u t) x) / 2 = (m t x) ^ 2 - V x) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin 1 → ℝ,
        deriv (fun s ↦ m s x) t - ν * coordLaplacian (m t) x -
          coordDiv (fun y ↦ m t y • coordGrad (u t) y) x = 0) ∧
      (∀ x : Fin 1 → ℝ, m 0 x = m₀ x ∧ u T x = uT x) ∧
      (∀ t ∈ Set.Icc 0 T, (∀ x : Fin 1 → ℝ, 0 ≤ m t x) ∧
        (∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, m t x) = 1)) := by rfl

@[simp] theorem SolvesTimeDepPeriodicQuadMFG_iff (T ν : ℝ) (V m₀ uT : (Fin 1 → ℝ) → ℝ)
    (u m : ℝ → (Fin 1 → ℝ) → ℝ) :
    SolvesTimeDepPeriodicQuadMFG T ν V m₀ uT u m ↔ 0 < T ∧ IsLatticePeriodic V ∧
      (∀ t ∈ Set.Icc 0 T, IsLatticePeriodic (u t) ∧ IsLatticePeriodic (m t)) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin 1 → ℝ,
        -deriv (fun s ↦ u s x) t - ν * coordLaplacian (u t) x +
          sqEuclideanNorm (coordGrad (u t) x) / 2 = (m t x) ^ 2 - V x) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin 1 → ℝ,
        deriv (fun s ↦ m s x) t - ν * coordLaplacian (m t) x -
          coordDiv (fun y ↦ m t y • coordGrad (u t) y) x = 0) ∧
      (∀ x : Fin 1 → ℝ, m 0 x = m₀ x ∧ u T x = uT x) ∧
      (∀ t ∈ Set.Icc 0 T, (∀ x : Fin 1 → ℝ, 0 ≤ m t x) ∧
        (∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, m t x) = 1) := Iff.rfl

/-! ### Potential shift invariance `(V, Hbar) ↦ (V + C, Hbar + C)` -/

/-- General potential shift invariance `(V, Hbar) ↦ (V + C, Hbar + C)`. -/
theorem stationaryPeriodicMFGOn_potential_shift {Ω : Set (Fin 2 → ℝ)} {ν : ℝ}
    {Γ : ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → ℝ} {u m V : (Fin 2 → ℝ) → ℝ} {Hbar : ℝ}
    (C : ℝ) (hsol : SolvesStationaryPeriodicMFGOn Ω ν Γ u m V Hbar) :
    SolvesStationaryPeriodicMFGOn Ω ν Γ u m (fun x ↦ V x + C) (Hbar + C) := by
  rcases hsol with ⟨hu, hm, hV, hpos, hiu, him, hhjb, hfp⟩
  exact ⟨hu, hm, hV.const_add C, hpos, hiu, him, fun x hx ↦ by linarith [hhjb x hx], hfp⟩

theorem stationaryQuadMFG_potential_shift {ν : ℝ} {u m V : (Fin 2 → ℝ) → ℝ} {Hbar : ℝ}
    (C : ℝ) (hsol : SolvesStationaryQuadMFG ν u m V Hbar) :
    SolvesStationaryQuadMFG ν u m (fun x ↦ V x + C) (Hbar + C) :=
  stationaryPeriodicMFGOn_potential_shift C hsol

theorem stationaryTorusQuadMFG_potential_shift {ν : ℝ} {u m V : UnitAddTorus (Fin 2) → ℝ}
    {Hbar : ℝ} (C : ℝ) (hsol : SolvesStationaryTorusQuadMFG ν u m V Hbar) :
    SolvesStationaryTorusQuadMFG ν u m (fun z ↦ V z + C) (Hbar + C) := by
  rw [solvesStationaryTorusQuadMFG_iff_lift] at hsol ⊢
  simpa [torusLift_def] using stationaryQuadMFG_potential_shift C hsol

theorem stationaryLocalMFG_potential_shift {α : ℝ} {u m V : (Fin 2 → ℝ) → ℝ} {Hbar : ℝ}
    (C : ℝ) (hsol : SolvesStationaryLocalMFG α u m V Hbar) :
    SolvesStationaryLocalMFG α u m (fun x ↦ V x + C) (Hbar + C) :=
  ⟨hsol.1, stationaryPeriodicMFGOn_potential_shift C hsol.2⟩

theorem stationaryNonlocalMFG_potential_shift {σ : ℝ} {u m V : (Fin 2 → ℝ) → ℝ} {Hbar : ℝ}
    (C : ℝ) (hsol : SolvesStationaryNonlocalMFG σ u m V Hbar) :
    SolvesStationaryNonlocalMFG σ u m (fun x ↦ V x + C) (Hbar + C) :=
  ⟨hsol.1, stationaryPeriodicMFGOn_potential_shift C hsol.2⟩

theorem misspecifiedRecoveryPair_potential_shift {σ : ℝ}
    {uTrue mTrue VTrue : (Fin 2 → ℝ) → ℝ} {HbarTrue : ℝ}
    {uRec mRec VRec : (Fin 2 → ℝ) → ℝ} {HbarRec : ℝ} (C_true C_rec : ℝ)
    (hpair : IsMisspecifiedRecoveryPair σ uTrue mTrue VTrue HbarTrue uRec mRec VRec HbarRec) :
    IsMisspecifiedRecoveryPair σ uTrue mTrue (fun x ↦ VTrue x + C_true) (HbarTrue + C_true)
      uRec mRec (fun x ↦ VRec x + C_rec) (HbarRec + C_rec) :=
  ⟨stationaryLocalMFG_potential_shift C_true hpair.1,
    stationaryNonlocalMFG_potential_shift C_rec hpair.2⟩

/-- Shifting `(V, Hbar)` by `(C, C)` leaves the difference `V - Hbar` pointwise invariant. -/
theorem potential_sub_hbar_invariant (V : (Fin 2 → ℝ) → ℝ) (Hbar C : ℝ) :
    (fun x ↦ (V x + C) - (Hbar + C)) = fun x ↦ V x - Hbar := funext fun _ ↦ by ring

/-! ### Concrete non-trivial solution witnesses -/

/-- Constant-density solution witness `(0, 1, c, c - 1)` for `SolvesStationaryQuadMFG`. -/
theorem witness_stationaryQuadMFG_const (ν c : ℝ) :
    SolvesStationaryQuadMFG ν 0 (fun _ ↦ 1) (fun _ ↦ c) (c - 1) := by
  rw [SolvesStationaryQuadMFG_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ zero_le_one,
    integral_unitSquare01_const 0, integral_unitSquare01_const 1,
    fun _ ↦ by simp [coordLaplacian_zero, coordGrad_zero],
    fun _ ↦ by simp [coordLaplacian_const, show (fun y ↦ coordGrad (0 : (Fin 2 → ℝ) → ℝ) y) = 0
      from funext coordGrad_zero]⟩

/-- Constant-density solution witness on `UnitAddTorus (Fin 2)` for
`SolvesStationaryTorusQuadMFG`. -/
theorem witness_stationaryTorusQuadMFG_const (ν c : ℝ) :
    SolvesStationaryTorusQuadMFG ν 0 (fun _ ↦ 1) (fun _ ↦ c) (c - 1) := by
  rw [solvesStationaryTorusQuadMFG_iff_lift,
    show torusLift (0 : UnitAddTorus (Fin 2) → ℝ) = 0 from funext fun _ ↦ by simp,
    show torusLift (fun _ : UnitAddTorus (Fin 2) ↦ (1 : ℝ)) = fun _ ↦ 1 from
      funext fun _ ↦ by simp,
    show torusLift (fun _ : UnitAddTorus (Fin 2) ↦ c) = fun _ ↦ c from
      funext fun _ ↦ by simp]
  exact witness_stationaryQuadMFG_const ν c

/-- Non-constant smooth `ℤ²`-periodic Gibbs solution `(u, m, V, 0)` of `SolvesStationaryQuadMFG`
for any `ν > 0`, together with the non-constant gauge family `(ν + C, u - C log m)`. -/
theorem witness_nonconstant_stationaryQuadMFG_and_gauge {ν : ℝ} (hν : 0 < ν) :
    ∃ (u m V : (Fin 2 → ℝ) → ℝ), ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ m ∧ ContDiff ℝ ⊤ V ∧
      (∀ x, 0 < m x) ∧ u 0 ≠ u ![1 / 4, 0] ∧ SolvesStationaryQuadMFG ν u m V 0 ∧
      (∀ C : ℝ, ∀ x : Fin 2 → ℝ,
        SolvesStationaryFokkerPlanck (ν + C) (fun y ↦ u y - C * Real.log (m y)) m x) ∧
      (∀ C₁ C₂ : ℝ, C₁ ≠ C₂ → coordGrad (fun y ↦ u y - C₁ * Real.log (m y)) 0 ≠
        coordGrad (fun y ↦ u y - C₂ * Real.log (m y)) 0) := by
  let u : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.sin (2 * π * x 0)
  let w : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.exp (-u x / ν)
  let Z : ℝ := ∫ x in unitSquare01, w x
  have hu_sm : ContDiff ℝ ⊤ u := (contDiff_const.mul (contDiff_coord_model (d := 2) 0)).sin
  have hw_sm : ContDiff ℝ ⊤ w := ((hu_sm.neg).div_const ν).exp
  have hu_per : IsLatticePeriodic u := by
    simpa [u] using periodic_sin_two_mul_pi_coord (d := 2) 1 0
  have hw_per : IsLatticePeriodic w := hu_per.comp (fun r ↦ Real.exp (-r / ν))
  have hZ_pos : 0 < Z := by
    have hc_int : IntegrableOn (fun _ : Fin 2 → ℝ ↦ Real.exp ((-1 : ℝ) / ν)) unitSquare01 :=
      integrableOn_const (by rw [volume_unitSquare01]; exact ENNReal.one_lt_top.ne)
    have hw_int : IntegrableOn w unitSquare01 := hw_sm.continuous.continuousOn.integrableOn_compact
      (by rw [unitSquare01_def]; exact isCompact_Icc)
    have hle : (∫ _ in unitSquare01, Real.exp ((-1 : ℝ) / ν)) ≤ ∫ x in unitSquare01, w x := by
      rw [unitSquare01_def] at hc_int hw_int ⊢
      exact setIntegral_mono_on hc_int hw_int measurableSet_Icc (fun x _ ↦
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by linarith [Real.sin_le_one (2 * π * x 0)]) hν.le))
    rw [integral_unitSquare01_const] at hle; exact lt_of_lt_of_le (Real.exp_pos _) hle
  let m : (Fin 2 → ℝ) → ℝ := fun x ↦ Z⁻¹ * w x
  have hm_sm : ContDiff ℝ ⊤ m := contDiff_const.mul hw_sm
  have hm_per : IsLatticePeriodic m := hw_per.const_mul Z⁻¹
  have hm_pos : ∀ x, 0 < m x := fun x ↦ mul_pos (inv_pos.2 hZ_pos) (Real.exp_pos _)
  have hm_int : (∫ x in unitSquare01, m x) = 1 := by
    change (∫ x in unitSquare01, Z⁻¹ * w x) = 1
    rw [integral_const_mul]; exact inv_mul_cancel₀ hZ_pos.ne'
  have hm_grad : ∀ y, m y • coordGrad u y = -(ν • coordGrad m y) := fun y ↦ by
    have h1 : HasFDerivAt (fun z ↦ -u z / ν) ((-ν⁻¹) • fderiv ℝ u y) y := by
      simpa [div_eq_inv_mul, neg_mul, neg_smul] using
        ((hu_sm.differentiable (by simp) y).hasFDerivAt.neg).const_mul ν⁻¹
    have hwy : HasFDerivAt w (w y • ((-ν⁻¹) • fderiv ℝ u y)) y := by simpa using h1.exp
    have hmy := hwy.const_mul Z⁻¹
    ext i; rw [Pi.smul_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      coordGrad_apply, coordGrad_apply, hmy.fderiv]
    simp only [m, smul_apply, smul_eq_mul]; field_simp [hν.ne']
  have hfp : ∀ x, SolvesStationaryFokkerPlanck ν u m x := fun x ↦ by
    rw [SolvesStationaryFokkerPlanck_iff, show (fun y ↦ m y • coordGrad u y) =
        fun y ↦ -(ν • coordGrad m y) from funext hm_grad, coordDiv_neg, coordDiv_const_smul,
      ← coordLaplacian_def]; ring
  let V : (Fin 2 → ℝ) → ℝ :=
    fun x ↦ (m x) ^ 2 + ν * coordLaplacian u x - sqEuclideanNorm (coordGrad u x) / 2
  have hV_sm : ContDiff ℝ ⊤ V := by
    have hg_comp : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun y ↦ coordGrad u y i) := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.comp
        (contDiff_coordGrad (n := ⊤) (by simpa using hu_sm))
    have hlap_sm : ContDiff ℝ ⊤ (coordLaplacian u) := by
      rw [show coordLaplacian u = fun x ↦
          ∑ i : Fin 2, fderiv ℝ (fun y ↦ coordGrad u y i) x (Pi.single i 1) from
        funext fun x ↦ by rw [coordLaplacian_def, coordDiv_def]]
      exact ContDiff.sum fun i _ ↦ ((hg_comp i).fderiv_right (by simp)).clm_apply contDiff_const
    simp_rw [V, sqEuclideanNorm_def]
    exact ((hm_sm.pow 2).add (contDiff_const.mul hlap_sm)).sub
      ((ContDiff.sum fun i _ ↦ (hg_comp i).pow 2).div_const 2)
  have hV_per : IsLatticePeriodic V := by
    refine IsLatticePeriodic.sub ((hm_per.comp (· ^ 2)).add (hu_per.coordLaplacian.const_mul ν)) ?_
    rw [IsLatticePeriodic_iff]
    intro k x
    dsimp only
    rw [sqEuclideanNorm_def, sqEuclideanNorm_def,
      coordGrad_periodic ((IsLatticePeriodic_iff u).1 hu_per k) x]
  have hu_ne : u 0 ≠ u ![1 / 4, 0] := by
    simp only [u, Pi.zero_apply, mul_zero, Real.sin_zero, Matrix.cons_val_zero]
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]; norm_num
  have hsol : SolvesStationaryQuadMFG ν u m V 0 := by
    rw [SolvesStationaryQuadMFG_def, SolvesStationaryPeriodicMFGOn_iff]
    exact ⟨hu_per, hm_per, hV_per, fun x ↦ (hm_pos x).le,
      setIntegral_unitSquare01_sin_two_pi_zero, hm_int, fun x _ ↦ by dsimp [V]; ring,
      fun x _ ↦ (SolvesStationaryFokkerPlanck_iff _ _ _ _).1 (hfp x)⟩
  have hgauge : ∀ C : ℝ, ∀ x : Fin 2 → ℝ,
      SolvesStationaryFokkerPlanck (ν + C) (fun y ↦ u y - C * Real.log (m y)) m x := fun C x ↦ by
    simpa only [add_zero] using stationary_fokkerPlanck_viscosity_gauge C (0 : ℝ)
      (hm_pos x) (hm_sm.contDiffAt.of_le le_top) (hu_sm.contDiffAt.of_le le_top) (hfp x)
  refine ⟨u, m, V, hu_sm, hm_sm, hV_sm, hm_pos, hu_ne, hsol, hgauge, ?_⟩
  have hgrad0 : ∀ C : ℝ, coordGrad (fun y ↦ u y - C * Real.log (m y)) 0 0 =
      2 * π * (1 + C / ν) := fun C ↦ by
    have hgu0 : coordGrad u 0 0 = 2 * π := by
      have hderiv := (Real.hasDerivAt_sin (2 * π * (0 : Fin 2 → ℝ) 0)).comp_hasFDerivAt 0
        ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (0 : Fin 2 → ℝ)).const_mul (2 * π))
      change HasFDerivAt u _ 0 at hderiv; rw [coordGrad_apply, hderiv.fderiv]; simp
    have hgm0 : coordGrad m 0 0 = -m 0 / ν * (2 * π) := by
      have h0 := congrFun (hm_grad 0) 0
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hgu0] at h0
      field_simp [hν.ne']; linarith
    rw [coordGrad_sub (hu_sm.differentiable (by simp) 0) (((hm_sm.differentiable (by simp) 0).log
        (hm_pos 0).ne').const_mul C), Pi.sub_apply, coordGrad_smul C (fun y ↦ Real.log (m y)) 0,
      coordGrad_log (hm_sm.differentiable (by simp) 0) (hm_pos 0).ne']
    simp only [Pi.smul_apply, smul_eq_mul, hgu0, hgm0]; field_simp [(hm_pos 0).ne', hν.ne']; ring
  intro C₁ C₂ hne heq; have h0 := congrFun heq 0; rw [hgrad0 C₁, hgrad0 C₂] at h0
  have h1 := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h0
  exact hne ((div_left_inj₀ hν.ne').1 (by linarith))

/-- Concrete solution witness for `SolvesStationaryNonlocalMFG` for every `σ > 0`. -/
theorem witness_stationaryNonlocalMFG {σ : ℝ} (hσ : 0 < σ) :
    ∃ (u m V : (Fin 2 → ℝ) → ℝ) (Hbar : ℝ), SolvesStationaryNonlocalMFG σ u m V Hbar := by
  let fractVec : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ Int.fract (x i)
  let V : (Fin 2 → ℝ) → ℝ := fun x ↦ nonlocalGaussianCoupling σ (fun _ ↦ 1) (fractVec x)
  have hV_per : IsLatticePeriodic V := by
    rw [IsLatticePeriodic_iff]
    intro k x
    have hf : fractVec (x + fun i ↦ (k i : ℝ)) = fractVec x := by
      ext i; simp [fractVec]
    simp only [V, hf]
  refine ⟨0, fun _ ↦ 1, V, 0, ?_⟩; rw [SolvesStationaryNonlocalMFG_iff]
  refine ⟨hσ, fun _ _ ↦ rfl, fun _ _ ↦ rfl, (IsLatticePeriodic_iff V).1 hV_per,
    fun _ ↦ zero_le_one, integral_unitSquare01_const 0, integral_unitSquare01_const 1,
    fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · have hfx : fractVec x = x :=
      funext fun i ↦ Int.fract_eq_self.2 ((mem_unitSquare01Ico_iff x).1 hx i)
    simp [V, hfx, coordLaplacian_zero, coordGrad_zero]
  · have hg : (fun y ↦ coordGrad (0 : (Fin 2 → ℝ) → ℝ) y) = 0 := funext coordGrad_zero
    simp [coordLaplacian_const, hg]

/-- Concrete witness for the misspecified local-to-nonlocal recovery model pair. -/
theorem witness_misspecifiedRecoveryPair :
    ∃ (σ : ℝ) (uTrue mTrue VTrue : (Fin 2 → ℝ) → ℝ) (HbarTrue : ℝ)
      (uRec mRec VRec : (Fin 2 → ℝ) → ℝ) (HbarRec : ℝ),
      IsMisspecifiedRecoveryPair σ uTrue mTrue VTrue HbarTrue uRec mRec VRec HbarRec := by
  obtain ⟨uRec, mRec, VRec, HbarRec, hrec⟩ :=
    witness_stationaryNonlocalMFG (σ := 1 / 2) (by norm_num)
  refine ⟨1 / 2, 0, fun _ ↦ 1, 0, -1, uRec, mRec, VRec, HbarRec, ?_, hrec⟩
  rw [solvesStationaryLocalMFG_two_iff]
  simpa using witness_stationaryQuadMFG_const 1 0

/-- Concrete non-constant-in-time witness for `SolvesTimeDepPeriodicQuadMFG` with
`u(t, x) = T - t`, `m(t, x) = 1`, and `V = 0` for any `T > 0` and viscosity `ν`. -/
theorem witness_timeDepPeriodicQuadMFG {T : ℝ} (hT : 0 < T) (ν : ℝ) :
    let u : ℝ → (Fin 1 → ℝ) → ℝ := fun t _ ↦ T - t
    let m : ℝ → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
    u 0 ≠ u T ∧ SolvesTimeDepPeriodicQuadMFG T ν 0 (fun _ ↦ 1) 0 u m := by
  intro u m
  have hu_ne : u 0 ≠ u T := fun h ↦ hT.ne' (by simpa [u] using congrFun h 0)
  refine ⟨hu_ne, ?_⟩
  rw [SolvesTimeDepPeriodicQuadMFG_iff]
  refine ⟨hT, (IsLatticePeriodic_iff _).2 fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨(IsLatticePeriodic_iff _).2 fun _ _ ↦ rfl,
      (IsLatticePeriodic_iff _).2 fun _ _ ↦ rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro t _ x
    have hdu : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
      have hsub := (hasDerivAt_const t T).sub (hasDerivAt_id t)
      rw [zero_sub] at hsub
      exact hsub
    dsimp only [u, m]
    rw [hdu.deriv]
    simp [coordLaplacian_const, coordGrad_const]
  · intro t _ x
    have hdm : deriv (fun s ↦ m s x) t = 0 := deriv_const t 1
    have hg : (fun y ↦ m t y • coordGrad (u t) y) = 0 :=
      funext fun y ↦ by simp [u, m, coordGrad_const]
    have hdiv : coordDiv (fun y ↦ m t y • coordGrad (u t) y) x = 0 := by
      rw [hg, coordDiv_zero]
    rw [hdm, hdiv]
    simp [m, coordLaplacian_const]
  · intro x; simp [u, m]
  · intro t _
    refine ⟨fun _ ↦ zero_le_one, ?_⟩
    have hvol : volume (Set.Icc (0 : Fin 1 → ℝ) 1) = 1 := by
      rw [Real.volume_Icc_pi]; simp
    rw [setIntegral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]

end Papers.arxiv_2312_06625

end
