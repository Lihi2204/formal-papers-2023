module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeraoulia Rafik, "Amazing behavior and
   transition to chaos of some sequences using Collatz like problems and Quibic duffing",
   arXiv:2302.01904 (v1), https://arxiv.org/abs/2302.01904v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.Topological.GluingOrbit
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.ExpDecay

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Positivity

/-!
# Devaney Chaos, Unperturbed Cubic-Quintic Duffing Oscillator, and Equilibria

This module formalizes Devaney chaos, the harmonically driven damped pendulum equation `(c_1)`,
and the unperturbed cubic-quintic Duffing ODE, planar reduction, equilibrium classification, and
counterexamples to the unguarded `Δ > 0` equilibrium claim from Section 5 (equations `(c_1)`,
`(r1)`–`(r3a)`) of Zeraoulia Rafik, *"Amazing behavior and transition to chaos of some sequences
using Collatz like problems and Quibic duffing"* (`arXiv:2302.01904v1`), in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2302_01904.IsDevaneyChaotic`,
  `Papers.arxiv_2302_01904.IsDevaneyChaotic.isTopologicallyTransitive`,
  `Papers.arxiv_2302_01904.isDevaneyChaotic_iff_of_uniformEquiv`,
  `Papers.arxiv_2302_01904.isDevaneyChaotic_oneSidedShift_bool`,
  `Papers.arxiv_2302_01904.IsDrivenDampedPendulumSol`,
  `Papers.arxiv_2302_01904.isDrivenDampedPendulumSol_zero`.
- `Papers.arxiv_2302_01904.IsCubicQuinticDuffingSol`,
  `Papers.arxiv_2302_01904.IsCubicQuinticPlanarSol`,
  `Papers.arxiv_2302_01904.duffingDiscriminant`,
  `Papers.arxiv_2302_01904.duffingEquilPos`,
  `Papers.arxiv_2302_01904.duffingEquilNeg`,
  `Papers.arxiv_2302_01904.IsCubicQuinticEquilibrium`,
  `Papers.arxiv_2302_01904.duffingStiffness`.
- `Papers.arxiv_2302_01904.duffingEquil_counterexample_neg_radicand`,
  `Papers.arxiv_2302_01904.duffingEquil_counterexample_extra_roots`,
  `Papers.arxiv_2302_01904.duffingEquil_counterexample_neg_c`,
  `Papers.arxiv_2302_01904.isCubicQuinticEquilibrium_iff_roots`,
  `Papers.arxiv_2302_01904.duffingStiffness_zero`,
  `Papers.arxiv_2302_01904.duffingStiffness_duffingEquilPos_eq`,
  `Papers.arxiv_2302_01904.duffingStiffness_duffingEquilNeg_eq`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.01904v1`):
  - Section 5, Devaney chaos & eq. `(c_1)` (lines 412–442): `IsDevaneyChaotic`,
    `IsDevaneyChaotic.isTopologicallyTransitive`, `isDevaneyChaotic_iff_of_uniformEquiv`,
    `isDevaneyChaotic_oneSidedShift_bool`, `IsDrivenDampedPendulumSol`,
    `isDrivenDampedPendulumSol_zero`.
  - Section 5, eqs. `(r1)`–`(r3a)` (lines 443–461): `IsCubicQuinticDuffingSol`,
    `IsCubicQuinticPlanarSol`, `duffingDiscriminant`, `duffingEquilPos`, `duffingEquilNeg`,
    `duffingEquil_counterexample_neg_radicand`, `duffingEquil_counterexample_extra_roots`,
    `duffingEquil_counterexample_neg_c`, `isCubicQuinticEquilibrium_iff_roots`,
    `duffingStiffness_zero`, `duffingStiffness_duffingEquilPos_eq`,
    `duffingStiffness_duffingEquilNeg_eq`.

## Formalization Notes

- In Section 5, eqs. `(r3)`–`(r3a)` (lines 452–461), `arXiv:2302.01904v1` asserts that for
  `Δ = b² + 4ac > 0`, the equilibrium points are `(±√((-b + √Δ)/(2c)), 0)` and are centers.
  Under `Δ > 0` alone with nonzero coefficients: (1) `(a, b, c) = (-1, 3, 1)` gives `Δ = 5 > 0`
  and `c = 1 > 0`, yet `(-b + √Δ)/(2c) < 0` so there are no nonzero real equilibria;
  (2) `(a, b, c) = (-1, -3, 1)` gives `Δ = 5 > 0` and an additional pair of nonzero real
  equilibria `(±√((-b - √Δ)/(2c)), 0)`; and (3) `(a, b, c) = (1, -3, -1)` gives `a = 1 > 0` and
  `Δ = 5 > 0` with `c = -1 < 0`, yet `(-b + √Δ)/(2c) < 0` and there are no nonzero real
  equilibria. Adding `0 < a` and `0 < c` restores exactness, yields `0 < x_e^+`, and gives
  positive linearized stiffness `2 (x_e^±)² √Δ > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2302_01904

open Filter Function Set TopologicalSpace
open scoped Topology

/-! ### 1. Devaney chaos and the harmonically driven damped pendulum -/

section DevaneyChaos

/-- Devaney's three-part topological definition of chaos on a pseudometric space: `g` is
sensitive to initial conditions, topologically mixing, and has dense periodic points. -/
def IsDevaneyChaotic {X : Type*} [PseudoMetricSpace X] (g : X → X) : Prop :=
  Dynamics.IsSensitive g ∧ Dynamics.IsTopologicallyMixing g ∧ Dense (Function.periodicPts g)

/-- Definitional unfolding of `IsDevaneyChaotic`. -/
lemma isDevaneyChaotic_def {X : Type*} [PseudoMetricSpace X] (g : X → X) :
    IsDevaneyChaotic g =
      (Dynamics.IsSensitive g ∧ Dynamics.IsTopologicallyMixing g ∧
        Dense (Function.periodicPts g)) :=
  rfl

/-- Characterization of `IsDevaneyChaotic`. -/
@[simp, grind =]
lemma isDevaneyChaotic_iff {X : Type*} [PseudoMetricSpace X] {g : X → X} :
    IsDevaneyChaotic g ↔
      Dynamics.IsSensitive g ∧ Dynamics.IsTopologicallyMixing g ∧
        Dense (Function.periodicPts g) :=
  Iff.rfl

/-- Every Devaney chaotic map is topologically transitive. -/
theorem IsDevaneyChaotic.isTopologicallyTransitive {X : Type*} [PseudoMetricSpace X]
    {g : X → X} (hg : IsDevaneyChaotic g) : Dynamics.IsTopologicallyTransitive g :=
  hg.2.1.isTopologicallyTransitive

private lemma semiconj_symm_uniformEquiv {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) : Semiconj e.symm g f :=
  fun y ↦ e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])

private lemma isTopologicallyMixing_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Semiconj h f g) (hf : Dynamics.IsTopologicallyMixing f) :
    Dynamics.IsTopologicallyMixing g := by
  intro U V hU hUne hV hVne
  obtain ⟨N, hN⟩ := hf (h ⁻¹' U) (h ⁻¹' V) (hU.preimage h.continuous)
    (by rcases hUne with ⟨y, hy⟩; exact ⟨h.symm y, by simpa using hy⟩)
    (hV.preimage h.continuous)
    (by rcases hVne with ⟨y, hy⟩; exact ⟨h.symm y, by simpa using hy⟩)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨x', ⟨x, hxU, rfl⟩, hx'V⟩ := hN n hn
  exact ⟨h (f^[n] x), ⟨h x, hxU, (hconj.iterate_right n x).symm⟩, hx'V⟩

private lemma dense_periodicPts_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Semiconj h f g) (hf : Dense (Function.periodicPts f)) :
    Dense (Function.periodicPts g) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨y, hyU⟩
  obtain ⟨x, hxpre, hxper⟩ := hf.inter_open_nonempty (h ⁻¹' U) (hU.preimage h.continuous)
    ⟨h.symm y, by simpa using hyU⟩
  refine ⟨h x, hxpre, ?_⟩
  obtain ⟨n, hn_pos, hfix⟩ := hxper
  refine ⟨n, hn_pos, ?_⟩
  change g^[n] (h x) = h x
  rw [← hconj.iterate_right n x, hfix]

/-- Devaney chaos is invariant under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`. -/
theorem isDevaneyChaotic_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) :
    IsDevaneyChaotic f ↔ IsDevaneyChaotic g := by
  have hs := semiconj_symm_uniformEquiv hconj
  refine ⟨fun ⟨hsens, hmix, hper⟩ ↦ ?_, fun ⟨hsens, hmix, hper⟩ ↦ ?_⟩
  · exact ⟨(Dynamics.isSensitive_iff_of_uniformEquiv hconj).mp hsens,
      isTopologicallyMixing_of_homeomorph (h := e.toHomeomorph) hconj hmix,
      dense_periodicPts_of_homeomorph (h := e.toHomeomorph) hconj hper⟩
  · exact ⟨(Dynamics.isSensitive_iff_of_uniformEquiv hconj).mpr hsens,
      isTopologicallyMixing_of_homeomorph (h := e.toHomeomorph.symm) hs hmix,
      dense_periodicPts_of_homeomorph (h := e.toHomeomorph.symm) hs hper⟩

private lemma isSensitive_oneSidedShift_bool :
    let _ : MetricSpace (ℕ → Bool) := Dynamics.oneSidedShiftMetricSpace Bool
    Dynamics.IsSensitive (Dynamics.oneSidedShift (A := Bool)) := by
  let _ : MetricSpace (ℕ → Bool) := Dynamics.oneSidedShiftMetricSpace Bool
  refine ⟨1 / 2, by norm_num, fun x δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let y : ℕ → Bool := fun k ↦ if k = n then !x n else x k
  have hy_ne : y ≠ x := fun h ↦ by
    have h0 := congrFun h n
    simp [y] at h0
  have hlt : n ≤ PiNat.firstDiff y x := by
    by_contra! hcontr
    have hdiff := PiNat.apply_firstDiff_ne hy_ne
    have hne_n : PiNat.firstDiff y x ≠ n := ne_of_lt hcontr
    simp [y, hne_n] at hdiff
  have hdist_lt : dist y x < δ := by
    rw [PiNat.dist_eq_of_ne hy_ne]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt) hn
  refine ⟨y, hdist_lt, n, ?_⟩
  have h0_ne : (Dynamics.oneSidedShift (A := Bool))^[n] x 0 ≠
      (Dynamics.oneSidedShift (A := Bool))^[n] y 0 := by
    simp only [Dynamics.oneSidedShift_iterate_apply, zero_add, y, ↓reduceIte]
    cases x n <;> decide
  have hne_iter : (Dynamics.oneSidedShift (A := Bool))^[n] x ≠
      (Dynamics.oneSidedShift (A := Bool))^[n] y := fun h ↦ h0_ne (congrFun h 0)
  have hfd0 : PiNat.firstDiff ((Dynamics.oneSidedShift (A := Bool))^[n] x)
      ((Dynamics.oneSidedShift (A := Bool))^[n] y) = 0 := by
    by_contra hpos
    exact h0_ne (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
  rw [PiNat.dist_eq_of_ne hne_iter, hfd0, pow_zero]
  norm_num

private lemma isTopologicallyMixing_oneSidedShift_bool :
    Dynamics.IsTopologicallyMixing (Dynamics.oneSidedShift (A := Bool)) := by
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨sU, _, htU, hsubU⟩ := isOpen_pi_iff.mp hU u hu
  obtain ⟨sV, _, htV, hsubV⟩ := isOpen_pi_iff.mp hV v hv
  let N := sU.sup id + 1
  refine ⟨N, fun n hn ↦ ?_⟩
  let w : ℕ → Bool := fun k ↦ if k < n then u k else v (k - n)
  have hwU : w ∈ U := hsubU fun i hi ↦ by
    have hin : i < n := lt_of_le_of_lt (Finset.le_sup (f := id) hi)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn)
    have hwi : w i = u i := by simp [w, hin]
    rw [hwi]
    exact (htU i hi).2
  have hwV : (Dynamics.oneSidedShift (A := Bool))^[n] w ∈ V := hsubV fun j hj ↦ by
    have hval : (Dynamics.oneSidedShift (A := Bool))^[n] w j = v j := by
      rw [Dynamics.oneSidedShift_iterate_apply]
      have hnot : ¬ j + n < n := by omega
      simp [w, hnot]
    rw [hval]
    exact (htV j hj).2
  exact ⟨(Dynamics.oneSidedShift (A := Bool))^[n] w, ⟨w, hwU, rfl⟩, hwV⟩

private lemma dense_periodicPts_oneSidedShift_bool :
    Dense (Function.periodicPts (Dynamics.oneSidedShift (A := Bool))) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨u, hu⟩
  obtain ⟨sU, _, htU, hsubU⟩ := isOpen_pi_iff.mp hU u hu
  let p : ℕ := sU.sup id + 1
  have hp : 0 < p := Nat.succ_pos _
  let w : ℕ → Bool := fun k ↦ u (k % p)
  have hwU : w ∈ U := hsubU fun i hi ↦ by
    have hip : i < p := lt_of_le_of_lt (Finset.le_sup (f := id) hi) (Nat.lt_succ_self _)
    have hwi : w i = u i := by simp [w, Nat.mod_eq_of_lt hip]
    rw [hwi]
    exact (htU i hi).2
  have hwper : w ∈ Function.periodicPts (Dynamics.oneSidedShift (A := Bool)) := by
    refine ⟨p, hp, ?_⟩
    change (Dynamics.oneSidedShift (A := Bool))^[p] w = w
    funext k
    rw [Dynamics.oneSidedShift_iterate_apply]
    simp only [w, Nat.add_mod_right]
  exact ⟨w, hwU, hwper⟩

/-- Positive non-vacuity benchmark for `IsDevaneyChaotic`: the one-sided full binary shift on
`ℕ → Bool` equipped with `Dynamics.oneSidedShiftMetricSpace Bool` is Devaney chaotic. -/
theorem isDevaneyChaotic_oneSidedShift_bool :
    let _ : MetricSpace (ℕ → Bool) := Dynamics.oneSidedShiftMetricSpace Bool
    IsDevaneyChaotic (Dynamics.oneSidedShift (A := Bool)) := by
  let _ : MetricSpace (ℕ → Bool) := Dynamics.oneSidedShiftMetricSpace Bool
  exact ⟨isSensitive_oneSidedShift_bool, isTopologicallyMixing_oneSidedShift_bool,
    dense_periodicPts_oneSidedShift_bool⟩

/-- Classical $C^2$ solution predicate for the harmonically driven damped pendulum equation
$\ddot{\varphi} + q^{-1}\dot{\varphi} + \sin\varphi = A \cos(\omega t)$ with damping factor
$q \neq 0$, forcing amplitude $A$, and forcing frequency $\omega$. -/
def IsDrivenDampedPendulumSol (q A ω : ℝ) (φ : ℝ → ℝ) : Prop :=
  q ≠ 0 ∧ ContDiff ℝ 2 φ ∧
    ∀ t : ℝ, deriv (deriv φ) t + (1 / q) * deriv φ t + Real.sin (φ t) = A * Real.cos (ω * t)

/-- Definitional unfolding of `IsDrivenDampedPendulumSol`. -/
lemma isDrivenDampedPendulumSol_def (q A ω : ℝ) (φ : ℝ → ℝ) :
    IsDrivenDampedPendulumSol q A ω φ =
      (q ≠ 0 ∧ ContDiff ℝ 2 φ ∧
        ∀ t : ℝ, deriv (deriv φ) t + (1 / q) * deriv φ t + Real.sin (φ t) = A * Real.cos (ω * t)) :=
  rfl

/-- Characterization of `IsDrivenDampedPendulumSol`. -/
@[simp, grind =]
lemma isDrivenDampedPendulumSol_iff {q A ω : ℝ} {φ : ℝ → ℝ} :
    IsDrivenDampedPendulumSol q A ω φ ↔
      q ≠ 0 ∧ ContDiff ℝ 2 φ ∧
        ∀ t : ℝ, deriv (deriv φ) t + (1 / q) * deriv φ t + Real.sin (φ t) = A * Real.cos (ω * t) :=
  Iff.rfl

/-- When the forcing amplitude vanishes (`A = 0`) and `q ≠ 0`, the constant rest state `φ = 0`
solves the damped pendulum equation. -/
theorem isDrivenDampedPendulumSol_zero {q ω : ℝ} (hq : q ≠ 0) :
    IsDrivenDampedPendulumSol q 0 ω (fun _ ↦ 0) :=
  ⟨hq, contDiff_const, fun t ↦ by simp⟩

end DevaneyChaos

/-! ### 2. Unperturbed cubic-quintic Duffing equation, equilibria, and linear centers -/

section CubicQuinticDuffingODE

/-- Classical $C^2$ solution predicate for the unperturbed cubic-quintic Duffing equation
$\ddot{x} - a x + b x^3 + c x^5 = 0$. -/
def IsCubicQuinticDuffingSol (a b c : ℝ) (x : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 x ∧
    ∀ t : ℝ, deriv (deriv x) t - a * x t + b * (x t) ^ 3 + c * (x t) ^ 5 = 0

/-- Definitional unfolding of `IsCubicQuinticDuffingSol`. -/
lemma isCubicQuinticDuffingSol_def (a b c : ℝ) (x : ℝ → ℝ) :
    IsCubicQuinticDuffingSol a b c x =
      (ContDiff ℝ 2 x ∧
        ∀ t : ℝ, deriv (deriv x) t - a * x t + b * (x t) ^ 3 + c * (x t) ^ 5 = 0) :=
  rfl

/-- Characterization of `IsCubicQuinticDuffingSol`. -/
@[simp, grind =]
lemma isCubicQuinticDuffingSol_iff {a b c : ℝ} {x : ℝ → ℝ} :
    IsCubicQuinticDuffingSol a b c x ↔
      ContDiff ℝ 2 x ∧
        ∀ t : ℝ, deriv (deriv x) t - a * x t + b * (x t) ^ 3 + c * (x t) ^ 5 = 0 :=
  Iff.rfl

/-- Classical $C^1$ solution predicate for the equivalent planar cubic-quintic Duffing system
$\dot{x} = y$, $\dot{y} = a x - b x^3 - c x^5$. -/
def IsCubicQuinticPlanarSol (a b c : ℝ) (x y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧
    ∀ t : ℝ, deriv x t = y t ∧ deriv y t = a * x t - b * (x t) ^ 3 - c * (x t) ^ 5

/-- Definitional unfolding of `IsCubicQuinticPlanarSol`. -/
lemma isCubicQuinticPlanarSol_def (a b c : ℝ) (x y : ℝ → ℝ) :
    IsCubicQuinticPlanarSol a b c x y =
      (ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧
        ∀ t : ℝ, deriv x t = y t ∧ deriv y t = a * x t - b * (x t) ^ 3 - c * (x t) ^ 5) :=
  rfl

/-- Characterization of `IsCubicQuinticPlanarSol`. -/
@[simp, grind =]
lemma isCubicQuinticPlanarSol_iff {a b c : ℝ} {x y : ℝ → ℝ} :
    IsCubicQuinticPlanarSol a b c x y ↔
      ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧
        ∀ t : ℝ, deriv x t = y t ∧ deriv y t = a * x t - b * (x t) ^ 3 - c * (x t) ^ 5 :=
  Iff.rfl

/-- Every classical $C^2$ solution `x` of the cubic-quintic Duffing ODE gives a planar solution
`(x, deriv x)`. -/
theorem IsCubicQuinticDuffingSol.planar {a b c : ℝ} {x : ℝ → ℝ}
    (hx : IsCubicQuinticDuffingSol a b c x) :
    IsCubicQuinticPlanarSol a b c x (deriv x) := by
  refine ⟨hx.1.of_le (by norm_num), ?_, fun t ↦ ⟨rfl, by linarith [hx.2 t]⟩⟩
  exact ((contDiff_succ_iff_deriv (n := 1)).mp hx.1).2.2

/-- Conversely, every planar cubic-quintic Duffing solution `(x, y)` yields a $C^2$ solution `x`
of the second-order Duffing ODE. -/
theorem IsCubicQuinticPlanarSol.secondOrder {a b c : ℝ} {x y : ℝ → ℝ}
    (hxy : IsCubicQuinticPlanarSol a b c x y) :
    IsCubicQuinticDuffingSol a b c x := by
  have hdx_eq : deriv x = y := funext fun t ↦ (hxy.2.2 t).1
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hxy.1.differentiable_one, fun h ↦ by simp at h, ?_⟩
    rw [hdx_eq]
    exact hxy.2.1
  · rw [hdx_eq]
    linarith [(hxy.2.2 t).2]

/-- Discriminant $\Delta = b^2 + 4ac$ governing the non-origin equilibria of the unperturbed
cubic-quintic Duffing oscillator. -/
def duffingDiscriminant (a b c : ℝ) : ℝ := b ^ 2 + 4 * a * c

/-- Definitional unfolding of `duffingDiscriminant`. -/
lemma duffingDiscriminant_def (a b c : ℝ) :
    duffingDiscriminant a b c = b ^ 2 + 4 * a * c := rfl

/-- Evaluation lemma for `duffingDiscriminant`. -/
@[simp, grind =]
lemma duffingDiscriminant_apply (a b c : ℝ) :
    duffingDiscriminant a b c = b ^ 2 + 4 * a * c := rfl

/-- Positive non-origin equilibrium coordinate
$x_e^+ = \sqrt{\frac{-b + \sqrt{b^2 + 4ac}}{2c}}$. -/
noncomputable def duffingEquilPos (a b c : ℝ) : ℝ :=
  Real.sqrt ((-b + Real.sqrt (duffingDiscriminant a b c)) / (2 * c))

/-- Definitional unfolding of `duffingEquilPos`. -/
lemma duffingEquilPos_def (a b c : ℝ) :
    duffingEquilPos a b c =
      Real.sqrt ((-b + Real.sqrt (duffingDiscriminant a b c)) / (2 * c)) := rfl

/-- Evaluation lemma for `duffingEquilPos`. -/
@[simp, grind =]
lemma duffingEquilPos_apply (a b c : ℝ) :
    duffingEquilPos a b c =
      Real.sqrt ((-b + Real.sqrt (duffingDiscriminant a b c)) / (2 * c)) := rfl

/-- Negative non-origin equilibrium coordinate $x_e^- = -x_e^+$. -/
noncomputable def duffingEquilNeg (a b c : ℝ) : ℝ :=
  -duffingEquilPos a b c

/-- Definitional unfolding of `duffingEquilNeg`. -/
lemma duffingEquilNeg_def (a b c : ℝ) :
    duffingEquilNeg a b c = -duffingEquilPos a b c := rfl

/-- Evaluation lemma for `duffingEquilNeg`. -/
@[simp, grind =]
lemma duffingEquilNeg_apply (a b c : ℝ) :
    duffingEquilNeg a b c = -duffingEquilPos a b c := rfl

/-- Planar equilibrium predicate for `(x₀, y₀)` in the unperturbed cubic-quintic Duffing system:
`y₀ = 0` and `-a x₀ + b x₀³ + c x₀⁵ = 0`. -/
def IsCubicQuinticEquilibrium (a b c x₀ y₀ : ℝ) : Prop :=
  y₀ = 0 ∧ -a * x₀ + b * x₀ ^ 3 + c * x₀ ^ 5 = 0

/-- Definitional unfolding of `IsCubicQuinticEquilibrium`. -/
lemma isCubicQuinticEquilibrium_def (a b c x₀ y₀ : ℝ) :
    IsCubicQuinticEquilibrium a b c x₀ y₀ =
      (y₀ = 0 ∧ -a * x₀ + b * x₀ ^ 3 + c * x₀ ^ 5 = 0) := rfl

/-- Characterization of `IsCubicQuinticEquilibrium`. -/
@[simp, grind =]
lemma isCubicQuinticEquilibrium_iff {a b c x₀ y₀ : ℝ} :
    IsCubicQuinticEquilibrium a b c x₀ y₀ ↔
      y₀ = 0 ∧ -a * x₀ + b * x₀ ^ 3 + c * x₀ ^ 5 = 0 := Iff.rfl

/-- Constant trajectories are classical Duffing solutions if and only if the value is a planar
equilibrium `(x₀, 0)`. -/
theorem isCubicQuinticDuffingSol_const_iff {a b c x₀ : ℝ} :
    IsCubicQuinticDuffingSol a b c (fun _ ↦ x₀) ↔ IsCubicQuinticEquilibrium a b c x₀ 0 := by
  simp only [isCubicQuinticDuffingSol_iff, isCubicQuinticEquilibrium_iff, contDiff_const,
    true_and, deriv_const', zero_sub, forall_const, neg_mul]

/-- Second derivative of the Duffing potential $V(x) = -\frac{a}{2}x^2 + \frac{b}{4}x^4 +
\frac{c}{6}x^6$, giving the linearized restoring stiffness $-V''(x)$ at equilibria `(x, 0)`. -/
def duffingStiffness (a b c x : ℝ) : ℝ := -a + 3 * b * x ^ 2 + 5 * c * x ^ 4

/-- Definitional unfolding of `duffingStiffness`. -/
lemma duffingStiffness_def (a b c x : ℝ) :
    duffingStiffness a b c x = -a + 3 * b * x ^ 2 + 5 * c * x ^ 4 := rfl

/-- Evaluation lemma for `duffingStiffness`. -/
@[simp, grind =]
lemma duffingStiffness_apply (a b c x : ℝ) :
    duffingStiffness a b c x = -a + 3 * b * x ^ 2 + 5 * c * x ^ 4 := rfl

/-- Counterexample showing `Δ > 0` and `c > 0` alone do not yield real nonzero equilibria: for
`(a, b, c) = (-1, 3, 1)`, all coefficients are nonzero with `Δ = 5 > 0` and `c = 1 > 0`, yet
`(-b + √Δ)/(2c) < 0` and `(0, 0)` is the unique real equilibrium. -/
theorem duffingEquil_counterexample_neg_radicand :
    0 < duffingDiscriminant (-1) 3 1 ∧
      (-3 + Real.sqrt (duffingDiscriminant (-1) 3 1)) / (2 * 1) < 0 ∧
      ∀ x₀ y₀ : ℝ, IsCubicQuinticEquilibrium (-1) 3 1 x₀ y₀ → x₀ = 0 ∧ y₀ = 0 := by
  have hΔ : duffingDiscriminant (-1) 3 1 = 5 := by norm_num [duffingDiscriminant]
  have hsqrt5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hrad : (-3 + Real.sqrt (duffingDiscriminant (-1) 3 1)) / (2 * 1) < 0 := by
    rw [hΔ]; linarith
  refine ⟨by rw [hΔ]; norm_num, hrad, fun x₀ y₀ ⟨hy₀, hx₀⟩ ↦ ⟨?_, hy₀⟩⟩
  have hfac : -(-1 : ℝ) * x₀ + 3 * x₀ ^ 3 + 1 * x₀ ^ 5 =
      x₀ * ((x₀ ^ 2 + 3 / 2) ^ 2 - 5 / 4) := by ring
  nlinarith [sq_nonneg (x₀ ^ 2)]

/-- Counterexample showing `Δ > 0` and real `x_e^±` alone can omit additional equilibria: for
`(a, b, c) = (-1, -3, 1)`, `Δ = 5 > 0` and `x_e^±` are real, yet there exists a second distinct
pair of nonzero real equilibria `(±√((3 - √5)/2), 0)` missing from `{0, x_e^+, x_e^-}`. -/
theorem duffingEquil_counterexample_extra_roots :
    let x₁ : ℝ := Real.sqrt ((3 - Real.sqrt 5) / 2)
    0 < duffingDiscriminant (-1) (-3) 1 ∧
      IsCubicQuinticEquilibrium (-1) (-3) 1 x₁ 0 ∧
      0 < x₁ ∧ x₁ ≠ duffingEquilPos (-1) (-3) 1 ∧ x₁ ≠ duffingEquilNeg (-1) (-3) 1 := by
  dsimp only
  have hΔ : duffingDiscriminant (-1) (-3) 1 = 5 := by norm_num [duffingDiscriminant]
  have hsqrt5_lt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hx1_sq : (Real.sqrt ((3 - Real.sqrt 5) / 2)) ^ 2 = (3 - Real.sqrt 5) / 2 :=
    Real.sq_sqrt (by linarith)
  have hx1_pos : 0 < Real.sqrt ((3 - Real.sqrt 5) / 2) :=
    Real.sqrt_pos.mpr (by linarith)
  have hpos_sq : (duffingEquilPos (-1) (-3) 1) ^ 2 = (3 + Real.sqrt 5) / 2 := by
    rw [duffingEquilPos_apply, hΔ]
    have heq : (-(-3 : ℝ) + Real.sqrt 5) / (2 * 1) = (3 + Real.sqrt 5) / 2 := by ring
    rw [heq]
    exact Real.sq_sqrt (by linarith)
  refine ⟨by rw [hΔ]; norm_num, ⟨rfl, ?_⟩, hx1_pos, ?_, ?_⟩
  · have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpoly : -(-1 : ℝ) * Real.sqrt ((3 - Real.sqrt 5) / 2) +
        (-3) * (Real.sqrt ((3 - Real.sqrt 5) / 2)) ^ 3 +
        1 * (Real.sqrt ((3 - Real.sqrt 5) / 2)) ^ 5 =
        Real.sqrt ((3 - Real.sqrt 5) / 2) *
          (1 - 3 * (Real.sqrt ((3 - Real.sqrt 5) / 2)) ^ 2 +
            ((Real.sqrt ((3 - Real.sqrt 5) / 2)) ^ 2) ^ 2) := by ring
    rw [hpoly, hx1_sq]
    nlinarith [h5]
  · intro heq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    rw [hx1_sq, hpos_sq] at hsq
    linarith
  · rw [duffingEquilNeg_apply]
    have hnonneg : 0 ≤ duffingEquilPos (-1) (-3) 1 := Real.sqrt_nonneg _
    linarith

/-- Counterexample showing `Δ > 0` and `a > 0` alone do not yield real nonzero equilibria when
`c < 0`: for `(a, b, c) = (1, -3, -1)`, all coefficients are nonzero with `a = 1 > 0`, `c = -1 < 0`,
and `Δ = 5 > 0`, yet `(-b + √Δ)/(2c) < 0` and `(0, 0)` is the unique real equilibrium. -/
theorem duffingEquil_counterexample_neg_c :
    0 < duffingDiscriminant 1 (-3) (-1) ∧
      (-(-3 : ℝ) + Real.sqrt (duffingDiscriminant 1 (-3) (-1))) / (2 * (-1)) < 0 ∧
      ∀ x₀ y₀ : ℝ, IsCubicQuinticEquilibrium 1 (-3) (-1) x₀ y₀ → x₀ = 0 ∧ y₀ = 0 := by
  have hΔ : duffingDiscriminant 1 (-3) (-1) = 5 := by norm_num [duffingDiscriminant]
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hrad : (-(-3 : ℝ) + Real.sqrt (duffingDiscriminant 1 (-3) (-1))) / (2 * (-1)) < 0 := by
    rw [hΔ]
    exact div_neg_of_pos_of_neg (by linarith) (by norm_num)
  refine ⟨by rw [hΔ]; norm_num, hrad, fun x₀ y₀ ⟨hy₀, hx₀⟩ ↦ ⟨?_, hy₀⟩⟩
  have hfac : -(1 : ℝ) * x₀ + (-3) * x₀ ^ 3 + (-1) * x₀ ^ 5 =
      -(x₀ * (1 + 3 * x₀ ^ 2 + x₀ ^ 4)) := by ring
  nlinarith [sq_nonneg x₀, sq_nonneg (x₀ ^ 2)]

/-- In the physical saddle-double-well regime `0 < a` and `0 < c`, the discriminant
`duffingDiscriminant a b c` is strictly positive and strictly greater than `b ^ 2`. -/
theorem sq_lt_duffingDiscriminant {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    b ^ 2 < duffingDiscriminant a b c := by
  rw [duffingDiscriminant_apply]
  linarith [mul_pos ha hc]

/-- For `0 < a` and `0 < c`, `0 < duffingDiscriminant a b c`. -/
theorem duffingDiscriminant_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < duffingDiscriminant a b c :=
  lt_of_le_of_lt (sq_nonneg b) (sq_lt_duffingDiscriminant ha hc)

/-- For `0 < a` and `0 < c`, the radicand `(-b + √Δ) / (2c)` defining `duffingEquilPos` is
strictly positive. -/
theorem duffingEquilPos_radicand_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < (-b + Real.sqrt (duffingDiscriminant a b c)) / (2 * c) := by
  have hnum : 0 < -b + Real.sqrt (duffingDiscriminant a b c) := by
    have : |b| < Real.sqrt (duffingDiscriminant a b c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg b) (sq_lt_duffingDiscriminant ha hc)
    linarith [le_abs_self b]
  exact div_pos hnum (by positivity)

/-- For `0 < a` and `0 < c`, `0 < duffingEquilPos a b c`. -/
theorem duffingEquilPos_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < duffingEquilPos a b c :=
  Real.sqrt_pos.mpr (duffingEquilPos_radicand_pos ha hc)

/-- For `0 < a` and `0 < c`, `duffingEquilNeg a b c < 0`. -/
theorem duffingEquilNeg_neg {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    duffingEquilNeg a b c < 0 :=
  neg_neg_of_pos (duffingEquilPos_pos ha hc)

/-- Exact square of `duffingEquilPos a b c` when `0 < a` and `0 < c`. -/
theorem duffingEquilPos_sq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (duffingEquilPos a b c) ^ 2 = (-b + Real.sqrt (duffingDiscriminant a b c)) / (2 * c) :=
  Real.sq_sqrt (duffingEquilPos_radicand_pos (b := b) ha hc).le

/-- Exact quadratic equation solved by `x²` at the equilibria `duffingEquilPos` and
`duffingEquilNeg`. -/
theorem duffingEquilPos_quartic {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    c * (duffingEquilPos a b c) ^ 4 + b * (duffingEquilPos a b c) ^ 2 - a = 0 := by
  have hsq := duffingEquilPos_sq (b := b) ha hc
  have hΔ : (Real.sqrt (duffingDiscriminant a b c)) ^ 2 = b ^ 2 + 4 * a * c := by
    rw [Real.sq_sqrt (duffingDiscriminant_pos ha hc).le, duffingDiscriminant_apply]
  have h2c : 2 * c * (duffingEquilPos a b c) ^ 2 + b = Real.sqrt (duffingDiscriminant a b c) := by
    rw [hsq]
    field_simp
    ring
  have hquad := congrArg (fun t : ℝ ↦ t ^ 2) h2c
  rw [hΔ] at hquad
  have hfactor : 4 * c * (c * (duffingEquilPos a b c) ^ 4 + b * (duffingEquilPos a b c) ^ 2 - a) =
      (2 * c * (duffingEquilPos a b c) ^ 2 + b) ^ 2 - (b ^ 2 + 4 * a * c) := by ring
  nlinarith [hc]

/-- Repaired exact equilibrium classification in the double-well saddle regime `0 < a`, `0 < c`:
`(x₀, y₀)` is an equilibrium if and only if `y₀ = 0` and `x₀ ∈ {0, x_e^+, x_e^-}`. -/
theorem isCubicQuinticEquilibrium_iff_roots {a b c x₀ y₀ : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsCubicQuinticEquilibrium a b c x₀ y₀ ↔
      y₀ = 0 ∧ (x₀ = 0 ∨ x₀ = duffingEquilPos a b c ∨ x₀ = duffingEquilNeg a b c) := by
  rw [isCubicQuinticEquilibrium_def]
  refine and_congr_right fun _ ↦ ?_
  have hxe := duffingEquilPos_quartic (b := b) ha hc
  have hxe_sq := duffingEquilPos_sq (b := b) ha hc
  have hdiff_factor : -a * x₀ + b * x₀ ^ 3 + c * x₀ ^ 5 =
      x₀ * ((x₀ ^ 2 - (duffingEquilPos a b c) ^ 2) *
        (c * (x₀ ^ 2 + (duffingEquilPos a b c) ^ 2) + b)) := by
    linear_combination x₀ * hxe
  have hother_pos : 0 < c * (x₀ ^ 2 + (duffingEquilPos a b c) ^ 2) + b := by
    have hcb : c * (duffingEquilPos a b c) ^ 2 + b =
        (b + Real.sqrt (duffingDiscriminant a b c)) / 2 := by
      rw [hxe_sq]
      field_simp
      ring
    have hb_gt : 0 < b + Real.sqrt (duffingDiscriminant a b c) := by
      have hgt : |b| < Real.sqrt (duffingDiscriminant a b c) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg b) (sq_lt_duffingDiscriminant ha hc)
      linarith [neg_le_abs b]
    nlinarith [sq_nonneg x₀, hc]
  constructor
  · intro hpoly
    rw [hdiff_factor] at hpoly
    rcases mul_eq_zero.mp hpoly with rfl | hrest
    · exact Or.inl rfl
    · rcases mul_eq_zero.mp hrest with hsq | hpos
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsq) with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (duffingEquilNeg_apply a b c).symm)
      · exact absurd hpos hother_pos.ne'
  · rintro (rfl | rfl | rfl)
    · ring
    · rw [hdiff_factor]; ring
    · rw [duffingEquilNeg_apply]; linear_combination -(duffingEquilPos a b c) * hxe

/-- At `(0, 0)`, the linearized potential stiffness is `-a < 0` (hyperbolic saddle with real
eigenvalues `±√a`). -/
theorem duffingStiffness_zero {a b c : ℝ} (ha : 0 < a) :
    duffingStiffness a b c 0 = -a ∧ duffingStiffness a b c 0 < 0 := by
  have hz : duffingStiffness a b c 0 = -a := by
    simp [duffingStiffness_apply]
  exact ⟨hz, hz ▸ neg_neg_of_pos ha⟩

/-- At the nonzero equilibria `(x_e^±, 0)` for `0 < a` and `0 < c`, the linearized potential
stiffness satisfies the exact identity `V''(x_e^±) = 2 (x_e^±)² √Δ > 0`, confirming that both
`(x_e^+, 0)` and `(x_e^-, 0)` are genuine linear centers. -/
theorem duffingStiffness_duffingEquilPos_eq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    duffingStiffness a b c (duffingEquilPos a b c) =
        2 * (duffingEquilPos a b c) ^ 2 * Real.sqrt (duffingDiscriminant a b c) ∧
      0 < duffingStiffness a b c (duffingEquilPos a b c) := by
  have hxe := duffingEquilPos_quartic (b := b) ha hc
  have hsq := duffingEquilPos_sq (b := b) ha hc
  have h2c : b + 2 * c * (duffingEquilPos a b c) ^ 2 = Real.sqrt (duffingDiscriminant a b c) := by
    rw [hsq]
    field_simp
    ring
  have hid : duffingStiffness a b c (duffingEquilPos a b c) =
      2 * (duffingEquilPos a b c) ^ 2 * Real.sqrt (duffingDiscriminant a b c) := by
    rw [duffingStiffness_apply, ← h2c]
    linear_combination hxe
  refine ⟨hid, hid ▸ ?_⟩
  exact mul_pos (mul_pos two_pos (sq_pos_of_pos (duffingEquilPos_pos ha hc)))
    (Real.sqrt_pos.mpr (duffingDiscriminant_pos ha hc))

/-- Symmetrically, `duffingStiffness a b c (duffingEquilNeg a b c) > 0` for `0 < a` and `0 < c`. -/
theorem duffingStiffness_duffingEquilNeg_eq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    duffingStiffness a b c (duffingEquilNeg a b c) =
        2 * (duffingEquilNeg a b c) ^ 2 * Real.sqrt (duffingDiscriminant a b c) ∧
      0 < duffingStiffness a b c (duffingEquilNeg a b c) := by
  have heq : duffingStiffness a b c (duffingEquilNeg a b c) =
      duffingStiffness a b c (duffingEquilPos a b c) := by
    simp only [duffingStiffness_apply, duffingEquilNeg_apply, even_two, Even.neg_pow]
    have h4 : (-duffingEquilPos a b c) ^ 4 = (duffingEquilPos a b c) ^ 4 := by ring
    rw [h4]
  have hsq_eq : (duffingEquilNeg a b c) ^ 2 = (duffingEquilPos a b c) ^ 2 := by
    simp [duffingEquilNeg_apply]
  rw [heq, hsq_eq]
  exact duffingStiffness_duffingEquilPos_eq ha hc

end CubicQuinticDuffingODE

end Papers.arxiv_2302_01904
