module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi, "Mixed-integer linearity in nonlinear optimization: a trust region approach",
arXiv:2310.17285 (v1), https://arxiv.org/abs/2310.17285. Original paper copyright (c) 2023 Alberto
De Marchi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2310_17285.ProblemSetup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Car with Hysteretic Turbo Charger Benchmark (`arXiv:2310.17285v1`, Section 4.1)

This module formalizes the direct trapezoidal discretization of the hysteretic turbo-car hybrid
optimal control benchmark from Section 4.1 of Alberto De Marchi, *Mixed-integer linearity in
nonlinear optimization: a trust region approach* (`arXiv:2310.17285v1`):

- Decision-variable indexing (`turboDim`, `turboQIdx`, `turboVIdx`, `turboAIdx`, `turboBIdx`,
  `turboFIdx`, `turboWIdx`, `turboIntIdx`), continuous polyhedral relaxation `turboPbar`,
  mixed-integer linear feasible set `turboSet`, and control-effort objective `turboObj`.
- Polyhedrality (`TauCeti.IsConvexPolyhedron`), closedness, and convexity of `turboPbar`, plus
  verification of standing assumptions `(A1)`–`(A3)` (`isC1LocLipGrad_turboObj`,
  `isLinearInIntVars_turboObj`, `hasBoundedIntVars_turboSet`).
- Exact algebraic big-M equivalence lemmas for thrust modes (`turbo_bigM_thrust_iff`) and velocity
  hysteresis (`turbo_bigM_hysteresis_iff`), together with a concrete non-vacuity witness
  `turboSet_nonempty` for the benchmark parameters.

## Main declarations

- `Papers.«arxiv-2310.17285».turboDim`, `Papers.«arxiv-2310.17285».turboQIdx`,
  `Papers.«arxiv-2310.17285».turboVIdx`, `Papers.«arxiv-2310.17285».turboAIdx`,
  `Papers.«arxiv-2310.17285».turboBIdx`, `Papers.«arxiv-2310.17285».turboFIdx`,
  `Papers.«arxiv-2310.17285».turboWIdx`, `Papers.«arxiv-2310.17285».turboIntIdx`.
- `Papers.«arxiv-2310.17285».turboPbar`, `Papers.«arxiv-2310.17285».turboSet`,
  `Papers.«arxiv-2310.17285».turboObj`.
- `Papers.«arxiv-2310.17285».isConvexPolyhedron_turboPbar`,
  `Papers.«arxiv-2310.17285».isClosed_turboPbar`,
  `Papers.«arxiv-2310.17285».convex_turboPbar`,
  `Papers.«arxiv-2310.17285».hasBoundedIntVars_turboSet`,
  `Papers.«arxiv-2310.17285».isC1LocLipGrad_turboObj`,
  `Papers.«arxiv-2310.17285».isLinearInIntVars_turboObj`.
- `Papers.«arxiv-2310.17285».turbo_bigM_thrust_iff`,
  `Papers.«arxiv-2310.17285».turbo_bigM_hysteresis_iff`,
  `Papers.«arxiv-2310.17285».turboSet_nonempty`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2310.17285v1`),
Section 4.1, Equations `\eqref{eq:turbo:cost}`–`\eqref{eq:turbo:bounds2}` (hysteretic turbo-car
discretization, big-M thrust and hysteresis reformulations, and physical benchmark parameters).

## Formalization notes

None in the results of this module; see `Papers/arxiv-2310.17285/README.md`
(`## Formalization Notes`) for compiled-source discrepancies in other sections.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2310_17285

/-! ### Section 4.1: Car with hysteretic turbo charger -/

section TurboChargerExample

/-- Ambient decision-variable dimension `6 * (N + 1)` (`5 * (N + 1)` continuous variables
`q, v, a, b, f` and `N + 1` binary variables `w`) for the discretized turbo-car problem. -/
def turboDim (N : ℕ) : ℕ := 6 * (N + 1)

/-- Coordinate index of position `q_k` in `Fin (turboDim N)`. -/
def turboQIdx (N : ℕ) (k : Fin (N + 1)) : Fin (turboDim N) := ⟨k.1, by simp [turboDim]; omega⟩

/-- Coordinate index of velocity `v_k` in `Fin (turboDim N)`. -/
def turboVIdx (N : ℕ) (k : Fin (N + 1)) : Fin (turboDim N) :=
  ⟨(N + 1) + k.1, by simp [turboDim]; omega⟩

/-- Coordinate index of acceleration control `a_k` in `Fin (turboDim N)`. -/
def turboAIdx (N : ℕ) (k : Fin (N + 1)) : Fin (turboDim N) :=
  ⟨2 * (N + 1) + k.1, by simp [turboDim]; omega⟩

/-- Coordinate index of brake control `b_k` in `Fin (turboDim N)`. -/
def turboBIdx (N : ℕ) (k : Fin (N + 1)) : Fin (turboDim N) :=
  ⟨3 * (N + 1) + k.1, by simp [turboDim]; omega⟩

/-- Coordinate index of auxiliary thrust `f_k` in `Fin (turboDim N)`. -/
def turboFIdx (N : ℕ) (k : Fin (N + 1)) : Fin (turboDim N) :=
  ⟨4 * (N + 1) + k.1, by simp [turboDim]; omega⟩

/-- Coordinate index of binary turbo state `w_k` in `Fin (turboDim N)`. -/
def turboWIdx (N : ℕ) (k : Fin (N + 1)) : Fin (turboDim N) :=
  ⟨5 * (N + 1) + k.1, by simp [turboDim]; omega⟩

/-- The `N + 1` integer-constrained indices `{5 * (N + 1) + k | k : Fin (N + 1)}` for the
turbo-car discretization. -/
def turboIntIdx (N : ℕ) : Finset (Fin (turboDim N)) :=
  Finset.univ.image (turboWIdx N)

private lemma turboAIdx_not_mem_turboIntIdx (N : ℕ) (k : Fin (N + 1)) :
    turboAIdx N k ∉ turboIntIdx N := by
  simp only [turboIntIdx, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro j h
  have hval := congr_arg Fin.val h
  simp only [turboWIdx, turboAIdx] at hval
  omega

private lemma turboBIdx_not_mem_turboIntIdx (N : ℕ) (k : Fin (N + 1)) :
    turboBIdx N k ∉ turboIntIdx N := by
  simp only [turboIntIdx, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro j h
  have hval := congr_arg Fin.val h
  simp only [turboWIdx, turboBIdx] at hval
  omega

/-- Continuous polyhedral relaxation `\bar{X}` of the discretized hysteretic turbo-car optimal
control problem (simple bounds, boundary conditions, trapezoidal dynamics, and big-M thrust and
hysteresis inequalities with thresholds `v_+ = 10`, `v_- = 5`). -/
def turboPbar (N : ℕ) (T qend amax bmax vmax M : ℝ) : Set (EuclideanSpace ℝ (Fin (turboDim N))) :=
  {x |
    (∀ k : Fin (N + 1),
      0 ≤ x (turboAIdx N k) ∧ x (turboAIdx N k) ≤ amax ∧
      0 ≤ x (turboBIdx N k) ∧ x (turboBIdx N k) ≤ bmax ∧
      -vmax ≤ x (turboVIdx N k) ∧ x (turboVIdx N k) ≤ vmax ∧
      0 ≤ x (turboWIdx N k) ∧ x (turboWIdx N k) ≤ 1) ∧
    (x (turboQIdx N ⟨0, Nat.succ_pos N⟩) = 0 ∧
      x (turboVIdx N ⟨0, Nat.succ_pos N⟩) = 0 ∧
      x (turboWIdx N ⟨0, Nat.succ_pos N⟩) = 0 ∧
      x (turboQIdx N ⟨N, Nat.lt_succ_self N⟩) = qend ∧
      x (turboVIdx N ⟨N, Nat.lt_succ_self N⟩) = 0) ∧
    (∀ k : Fin N,
      let k0 : Fin (N + 1) := ⟨k.1, by omega⟩
      let k1 : Fin (N + 1) := ⟨k.1 + 1, by omega⟩
      let h : ℝ := T / (N : ℝ)
      (x (turboQIdx N k1) - x (turboQIdx N k0)) / h =
        (x (turboVIdx N k1) + x (turboVIdx N k0)) / 2 ∧
      (x (turboVIdx N k1) - x (turboVIdx N k0)) / h =
        (x (turboFIdx N k1) + x (turboFIdx N k0)) / 2 -
          (x (turboBIdx N k1) + x (turboBIdx N k0)) / 2) ∧
    (∀ k : Fin (N + 1),
      x (turboFIdx N k) - x (turboAIdx N k) ≤ M * x (turboWIdx N k) ∧
      x (turboFIdx N k) - x (turboAIdx N k) ≥ -M * x (turboWIdx N k) ∧
      x (turboFIdx N k) - 3 * x (turboAIdx N k) ≤ M * (1 - x (turboWIdx N k)) ∧
      x (turboFIdx N k) - 3 * x (turboAIdx N k) ≥ -M * (1 - x (turboWIdx N k))) ∧
    (∀ k : Fin N,
      let k0 : Fin (N + 1) := ⟨k.1, by omega⟩
      let k1 : Fin (N + 1) := ⟨k.1 + 1, by omega⟩
      x (turboVIdx N k0) ≤ 10 + M * (x (turboWIdx N k0) + x (turboWIdx N k1)) ∧
      x (turboVIdx N k0) ≥ 5 - M * (2 - x (turboWIdx N k0) - x (turboWIdx N k1)) ∧
      x (turboVIdx N k0) ≥ 10 - M * (x (turboWIdx N k0) + 1 - x (turboWIdx N k1)) ∧
      x (turboVIdx N k0) ≤ 5 + M * (1 - x (turboWIdx N k0) + x (turboWIdx N k1)))}

/-- Mixed-integer linear feasible set `turboSet = mixedIntSet (turboPbar ...) (turboIntIdx N)`
for the discretized turbo-car problem. -/
def turboSet (N : ℕ) (T qend amax bmax vmax M : ℝ) : Set (EuclideanSpace ℝ (Fin (turboDim N))) :=
  mixedIntSet (turboPbar N T qend amax bmax vmax M) (turboIntIdx N)

/-- Trapezoidal discretized control-effort objective `\eqref{eq:turbo:cost}` for the turbo-car
problem. -/
noncomputable def turboObj (N : ℕ) (T αa αb : ℝ) (x : EuclideanSpace ℝ (Fin (turboDim N))) : ℝ :=
  let h : ℝ := T / (N : ℝ)
  αa * h * ∑ k : Fin N,
    ((x (turboAIdx N ⟨k.1, by omega⟩)) ^ 2 + (x (turboAIdx N ⟨k.1 + 1, by omega⟩)) ^ 2) / 2 +
  αb * h * ∑ k : Fin N,
    ((x (turboBIdx N ⟨k.1, by omega⟩)) ^ 3 + (x (turboBIdx N ⟨k.1 + 1, by omega⟩)) ^ 3) / 2

private noncomputable def turboAffCoord {N : ℕ} (i : Fin (turboDim N)) :
    EuclideanSpace ℝ (Fin (turboDim N)) →ᴬ[ℝ] ℝ :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ).toContinuousAffineMap

private noncomputable def turboAffConst {N : ℕ} (c : ℝ) :
    EuclideanSpace ℝ (Fin (turboDim N)) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin (turboDim N))) c

private lemma isConvexPolyhedron_turbo_le {N : ℕ}
    {p : EuclideanSpace ℝ (Fin (turboDim N)) → Prop}
    (f g : EuclideanSpace ℝ (Fin (turboDim N)) →ᴬ[ℝ] ℝ)
    (hp : ∀ x, p x ↔ f x ≤ g x) :
    TauCeti.IsConvexPolyhedron {x | p x} := by
  have hEq : {x | p x} = {x | (f - g) x ≤ 0} := by
    ext x
    simp [hp]
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_le (f - g)

private lemma isConvexPolyhedron_turbo_eq {N : ℕ}
    {p : EuclideanSpace ℝ (Fin (turboDim N)) → Prop}
    (f g : EuclideanSpace ℝ (Fin (turboDim N)) →ᴬ[ℝ] ℝ)
    (hp : ∀ x, p x ↔ f x = g x) :
    TauCeti.IsConvexPolyhedron {x | p x} := by
  have hEq : {x | p x} = {x | f x ≤ g x} ∩ {x | g x ≤ f x} := by
    ext x
    simp [hp, le_antisymm_iff]
  rw [hEq]
  exact (isConvexPolyhedron_turbo_le f g fun _ ↦ Iff.rfl).inter
    (isConvexPolyhedron_turbo_le g f fun _ ↦ Iff.rfl)

private lemma isConvexPolyhedron_turbo_forall {N m : ℕ}
    {P : Fin m → EuclideanSpace ℝ (Fin (turboDim N)) → Prop}
    (hP : ∀ k, TauCeti.IsConvexPolyhedron {x | P k x}) :
    TauCeti.IsConvexPolyhedron {x | ∀ k, P k x} := by
  induction m with
  | zero =>
    have hEq : {x : EuclideanSpace ℝ (Fin (turboDim N)) | ∀ k : Fin 0, P k x} = Set.univ := by
      ext x
      simp
    rw [hEq]
    exact TauCeti.isConvexPolyhedron_univ
  | succ m ih =>
    have hEq : {x | ∀ k : Fin (m + 1), P k x} =
        {x | P 0 x} ∩ {x | ∀ k : Fin m, P k.succ x} := by
      ext x
      exact Fin.forall_fin_succ
    rw [hEq]
    exact (hP 0).inter (ih fun k ↦ hP k.succ)

/-- `turboPbar` is a convex polyhedron. -/
theorem isConvexPolyhedron_turboPbar (N : ℕ) (T qend amax bmax vmax M : ℝ) :
    TauCeti.IsConvexPolyhedron (turboPbar N T qend amax bmax vmax M) := by
  let c : Fin (turboDim N) → (EuclideanSpace ℝ (Fin (turboDim N)) →ᴬ[ℝ] ℝ) := turboAffCoord
  let kst : ℝ → (EuclideanSpace ℝ (Fin (turboDim N)) →ᴬ[ℝ] ℝ) := turboAffConst
  have hbounds : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin (turboDim N)) |
      ∀ k : Fin (N + 1),
        0 ≤ x (turboAIdx N k) ∧ x (turboAIdx N k) ≤ amax ∧
        0 ≤ x (turboBIdx N k) ∧ x (turboBIdx N k) ≤ bmax ∧
        -vmax ≤ x (turboVIdx N k) ∧ x (turboVIdx N k) ≤ vmax ∧
        0 ≤ x (turboWIdx N k) ∧ x (turboWIdx N k) ≤ 1} := by
    refine isConvexPolyhedron_turbo_forall fun k ↦ ?_
    simp only [Set.ofPred_and]
    exact (isConvexPolyhedron_turbo_le (kst 0) (c (turboAIdx N k))
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      ((isConvexPolyhedron_turbo_le (c (turboAIdx N k)) (kst amax)
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      ((isConvexPolyhedron_turbo_le (kst 0) (c (turboBIdx N k))
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      ((isConvexPolyhedron_turbo_le (c (turboBIdx N k)) (kst bmax)
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      ((isConvexPolyhedron_turbo_le (kst (-vmax)) (c (turboVIdx N k))
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      ((isConvexPolyhedron_turbo_le (c (turboVIdx N k)) (kst vmax)
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      ((isConvexPolyhedron_turbo_le (kst 0) (c (turboWIdx N k))
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      (isConvexPolyhedron_turbo_le (c (turboWIdx N k)) (kst 1)
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst])))))))
  have hbc : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin (turboDim N)) |
      x (turboQIdx N ⟨0, Nat.succ_pos N⟩) = 0 ∧
      x (turboVIdx N ⟨0, Nat.succ_pos N⟩) = 0 ∧
      x (turboWIdx N ⟨0, Nat.succ_pos N⟩) = 0 ∧
      x (turboQIdx N ⟨N, Nat.lt_succ_self N⟩) = qend ∧
      x (turboVIdx N ⟨N, Nat.lt_succ_self N⟩) = 0} := by
    simp only [Set.ofPred_and]
    exact (isConvexPolyhedron_turbo_eq (c (turboQIdx N ⟨0, Nat.succ_pos N⟩)) (kst 0)
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      ((isConvexPolyhedron_turbo_eq (c (turboVIdx N ⟨0, Nat.succ_pos N⟩)) (kst 0)
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      ((isConvexPolyhedron_turbo_eq (c (turboWIdx N ⟨0, Nat.succ_pos N⟩)) (kst 0)
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      ((isConvexPolyhedron_turbo_eq (c (turboQIdx N ⟨N, Nat.lt_succ_self N⟩)) (kst qend)
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      (isConvexPolyhedron_turbo_eq (c (turboVIdx N ⟨N, Nat.lt_succ_self N⟩)) (kst 0)
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]))))
  let h : ℝ := T / (N : ℝ)
  have hdyn : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin (turboDim N)) |
      ∀ k : Fin N,
        let k0 : Fin (N + 1) := ⟨k.1, by omega⟩
        let k1 : Fin (N + 1) := ⟨k.1 + 1, by omega⟩
        (x (turboQIdx N k1) - x (turboQIdx N k0)) / h =
          (x (turboVIdx N k1) + x (turboVIdx N k0)) / 2 ∧
        (x (turboVIdx N k1) - x (turboVIdx N k0)) / h =
          (x (turboFIdx N k1) + x (turboFIdx N k0)) / 2 -
            (x (turboBIdx N k1) + x (turboBIdx N k0)) / 2} := by
    refine isConvexPolyhedron_turbo_forall fun k ↦ ?_
    dsimp only
    rw [Set.ofPred_and]
    let k0 : Fin (N + 1) := ⟨k.1, by omega⟩
    let k1 : Fin (N + 1) := ⟨k.1 + 1, by omega⟩
    exact (isConvexPolyhedron_turbo_eq
        (h⁻¹ • (c (turboQIdx N k1) - c (turboQIdx N k0)))
        ((2 : ℝ)⁻¹ • (c (turboVIdx N k1) + c (turboVIdx N k0)))
        fun _ ↦ by simp [c, k0, k1, turboAffCoord, div_eq_inv_mul, mul_add]).inter
      (isConvexPolyhedron_turbo_eq
        (h⁻¹ • (c (turboVIdx N k1) - c (turboVIdx N k0)))
        ((2 : ℝ)⁻¹ • (c (turboFIdx N k1) + c (turboFIdx N k0)) -
          (2 : ℝ)⁻¹ • (c (turboBIdx N k1) + c (turboBIdx N k0)))
        fun _ ↦ by simp [c, k0, k1, turboAffCoord, div_eq_inv_mul, mul_add])
  have hthrust : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin (turboDim N)) |
      ∀ k : Fin (N + 1),
        x (turboFIdx N k) - x (turboAIdx N k) ≤ M * x (turboWIdx N k) ∧
        x (turboFIdx N k) - x (turboAIdx N k) ≥ -M * x (turboWIdx N k) ∧
        x (turboFIdx N k) - 3 * x (turboAIdx N k) ≤ M * (1 - x (turboWIdx N k)) ∧
        x (turboFIdx N k) - 3 * x (turboAIdx N k) ≥ -M * (1 - x (turboWIdx N k))} := by
    refine isConvexPolyhedron_turbo_forall fun k ↦ ?_
    simp only [ge_iff_le, Set.ofPred_and]
    exact (isConvexPolyhedron_turbo_le
        (c (turboFIdx N k) - c (turboAIdx N k))
        (M • c (turboWIdx N k))
        fun _ ↦ by simp [c, turboAffCoord]).inter
      ((isConvexPolyhedron_turbo_le
        ((-M) • c (turboWIdx N k))
        (c (turboFIdx N k) - c (turboAIdx N k))
        fun _ ↦ by simp [c, turboAffCoord]).inter
      ((isConvexPolyhedron_turbo_le
        (c (turboFIdx N k) - (3 : ℝ) • c (turboAIdx N k))
        (M • (kst 1 - c (turboWIdx N k)))
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst]).inter
      (isConvexPolyhedron_turbo_le
        ((-M) • (kst 1 - c (turboWIdx N k)))
        (c (turboFIdx N k) - (3 : ℝ) • c (turboAIdx N k))
        fun _ ↦ by simp [c, kst, turboAffCoord, turboAffConst])))
  have hhyst : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin (turboDim N)) |
      ∀ k : Fin N,
        let k0 : Fin (N + 1) := ⟨k.1, by omega⟩
        let k1 : Fin (N + 1) := ⟨k.1 + 1, by omega⟩
        x (turboVIdx N k0) ≤ 10 + M * (x (turboWIdx N k0) + x (turboWIdx N k1)) ∧
        x (turboVIdx N k0) ≥ 5 - M * (2 - x (turboWIdx N k0) - x (turboWIdx N k1)) ∧
        x (turboVIdx N k0) ≥ 10 - M * (x (turboWIdx N k0) + 1 - x (turboWIdx N k1)) ∧
        x (turboVIdx N k0) ≤ 5 + M * (1 - x (turboWIdx N k0) + x (turboWIdx N k1))} := by
    refine isConvexPolyhedron_turbo_forall fun k ↦ ?_
    dsimp only
    simp only [ge_iff_le, Set.ofPred_and]
    let k0 : Fin (N + 1) := ⟨k.1, by omega⟩
    let k1 : Fin (N + 1) := ⟨k.1 + 1, by omega⟩
    exact (isConvexPolyhedron_turbo_le
        (c (turboVIdx N k0))
        (kst 10 + M • (c (turboWIdx N k0) + c (turboWIdx N k1)))
        fun _ ↦ by simp [c, kst, k0, k1, turboAffCoord, turboAffConst, mul_add]).inter
      ((isConvexPolyhedron_turbo_le
        (kst 5 - M • (kst 2 - c (turboWIdx N k0) - c (turboWIdx N k1)))
        (c (turboVIdx N k0))
        fun _ ↦ by simp [c, kst, k0, k1, turboAffCoord, turboAffConst]).inter
      ((isConvexPolyhedron_turbo_le
        (kst 10 - M • (c (turboWIdx N k0) + kst 1 - c (turboWIdx N k1)))
        (c (turboVIdx N k0))
        fun _ ↦ by simp [c, kst, k0, k1, turboAffCoord, turboAffConst]).inter
      (isConvexPolyhedron_turbo_le
        (c (turboVIdx N k0))
        (kst 5 + M • (kst 1 - c (turboWIdx N k0) + c (turboWIdx N k1)))
        fun _ ↦ by simp [c, kst, k0, k1, turboAffCoord, turboAffConst, mul_add])))
  exact hbounds.inter (hbc.inter (hdyn.inter (hthrust.inter hhyst)))

/-- `turboPbar` is closed. -/
theorem isClosed_turboPbar (N : ℕ) (T qend amax bmax vmax M : ℝ) :
    IsClosed (turboPbar N T qend amax bmax vmax M) :=
  (isConvexPolyhedron_turboPbar N T qend amax bmax vmax M).isClosed

/-- `turboPbar` is convex. -/
theorem convex_turboPbar (N : ℕ) (T qend amax bmax vmax M : ℝ) :
    Convex ℝ (turboPbar N T qend amax bmax vmax M) :=
  (isConvexPolyhedron_turboPbar N T qend amax bmax vmax M).convex

/-- `turboSet` satisfies `(A3)` (`HasBoundedIntVars`). -/
theorem hasBoundedIntVars_turboSet (N : ℕ) (T qend amax bmax vmax M : ℝ) :
    HasBoundedIntVars (turboIntIdx N) (turboSet N T qend amax bmax vmax M) := by
  rw [hasBoundedIntVars_def, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨(turboDim N : ℝ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_l1Norm _).trans ?_
  rw [l1Norm_def]
  have hle : ∀ i : Fin (turboDim N), |intPart (turboIntIdx N) x i| ≤ 1 := by
    intro i
    by_cases hi : i ∈ turboIntIdx N
    · simp only [turboIntIdx, Finset.mem_image, Finset.mem_univ, true_and] at hi
      obtain ⟨k, rfl⟩ := hi
      have hwk := hx.1.1 k
      simp only [intPart_apply, turboIntIdx, Finset.mem_image, Finset.mem_univ, true_and,
        exists_apply_eq_apply, ↓reduceIte, abs_le]
      constructor <;> linarith
    · simp [hi]
  calc ∑ i : Fin (turboDim N), |intPart (turboIntIdx N) x i|
      ≤ ∑ _i : Fin (turboDim N), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle i
    _ = (turboDim N : ℝ) := by simp

private noncomputable def turboDf (N : ℕ) (T αa αb : ℝ)
    (x : EuclideanSpace ℝ (Fin (turboDim N))) :
    EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ :=
  let h : ℝ := T / (N : ℝ)
  (αa * h) • ∑ k : Fin N,
    (x (turboAIdx N ⟨k.1, by omega⟩)) •
      (EuclideanSpace.proj (turboAIdx N ⟨k.1, by omega⟩) :
        EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ) +
  (αa * h) • ∑ k : Fin N,
    (x (turboAIdx N ⟨k.1 + 1, by omega⟩)) •
      (EuclideanSpace.proj (turboAIdx N ⟨k.1 + 1, by omega⟩) :
        EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ) +
  ((3 / 2 : ℝ) * αb * h) • ∑ k : Fin N,
    ((x (turboBIdx N ⟨k.1, by omega⟩)) ^ 2) •
      (EuclideanSpace.proj (turboBIdx N ⟨k.1, by omega⟩) :
        EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ) +
  ((3 / 2 : ℝ) * αb * h) • ∑ k : Fin N,
    ((x (turboBIdx N ⟨k.1 + 1, by omega⟩)) ^ 2) •
      (EuclideanSpace.proj (turboBIdx N ⟨k.1 + 1, by omega⟩) :
        EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)

private lemma hasFDerivAt_turboObj (N : ℕ) (T αa αb : ℝ)
    (x : EuclideanSpace ℝ (Fin (turboDim N))) :
    HasFDerivAt (turboObj N T αa αb) (turboDf N T αa αb x) x := by
  have hproj : ∀ i : Fin (turboDim N),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (turboDim N)) ↦ y i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ) x := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ).hasFDerivAt
  have hsq : ∀ i : Fin (turboDim N),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (turboDim N)) ↦ (y i) ^ 2)
        (((2 : ℝ) * x i) • (EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)) x := fun i ↦ by
    simpa [Nat.cast_ofNat] using (hproj i).pow 2
  have hcube : ∀ i : Fin (turboDim N),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (turboDim N)) ↦ (y i) ^ 3)
        (((3 : ℝ) * (x i) ^ 2) • (EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)) x := fun i ↦ by
    simpa [Nat.cast_ofNat] using (hproj i).pow 3
  have hsumA : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (turboDim N)) ↦ ∑ k : Fin N,
        ((y (turboAIdx N ⟨k.1, by omega⟩)) ^ 2 +
          (y (turboAIdx N ⟨k.1 + 1, by omega⟩)) ^ 2) / 2)
      (∑ k : Fin N,
        ((2 : ℝ)⁻¹) •
          (((2 : ℝ) * x (turboAIdx N ⟨k.1, by omega⟩)) •
              (EuclideanSpace.proj (turboAIdx N ⟨k.1, by omega⟩) :
                EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ) +
            ((2 : ℝ) * x (turboAIdx N ⟨k.1 + 1, by omega⟩)) •
              (EuclideanSpace.proj (turboAIdx N ⟨k.1 + 1, by omega⟩) :
                EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ))) x := by
    have h1 := HasFDerivAt.sum fun (k : Fin N) (_ : k ∈ Finset.univ) ↦
      ((hsq (turboAIdx N ⟨k.1, by omega⟩)).add
        (hsq (turboAIdx N ⟨k.1 + 1, by omega⟩))).const_mul ((2 : ℝ)⁻¹)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [Finset.sum_apply, div_eq_inv_mul]
  have hsumB : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (turboDim N)) ↦ ∑ k : Fin N,
        ((y (turboBIdx N ⟨k.1, by omega⟩)) ^ 3 +
          (y (turboBIdx N ⟨k.1 + 1, by omega⟩)) ^ 3) / 2)
      (∑ k : Fin N,
        ((2 : ℝ)⁻¹) •
          (((3 : ℝ) * (x (turboBIdx N ⟨k.1, by omega⟩)) ^ 2) •
              (EuclideanSpace.proj (turboBIdx N ⟨k.1, by omega⟩) :
                EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ) +
            ((3 : ℝ) * (x (turboBIdx N ⟨k.1 + 1, by omega⟩)) ^ 2) •
              (EuclideanSpace.proj (turboBIdx N ⟨k.1 + 1, by omega⟩) :
                EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ))) x := by
    have h1 := HasFDerivAt.sum fun (k : Fin N) (_ : k ∈ Finset.univ) ↦
      ((hcube (turboBIdx N ⟨k.1, by omega⟩)).add
        (hcube (turboBIdx N ⟨k.1 + 1, by omega⟩))).const_mul ((2 : ℝ)⁻¹)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [Finset.sum_apply, div_eq_inv_mul]
  let h : ℝ := T / (N : ℝ)
  refine ((hsumA.const_mul (αa * h)).add (hsumB.const_mul (αb * h))).congr_fderiv ?_
  ext v
  simp only [turboDf, h, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib, add_assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)) <;>
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma opNorm_proj_le_one (N : ℕ) (i : Fin (turboDim N)) :
    ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  simpa using PiLp.norm_apply_le v i

private lemma lipschitzOnWith_add_clm {N : ℕ}
    {f g : EuclideanSpace ℝ (Fin (turboDim N)) →
      EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ}
    {s : Set (EuclideanSpace ℝ (Fin (turboDim N)))} {Kf Kg : ℝ≥0}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s) :
    LipschitzOnWith (Kf + Kg) (fun x ↦ f x + g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, NNReal.coe_add, add_mul]
  calc ‖(f x + g x) - (f y + g y)‖
      = ‖(f x - f y) + (g x - g y)‖ := by abel_nf
    _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
    _ = dist (f x) (f y) + dist (g x) (g y) := by simp only [dist_eq_norm]
    _ ≤ (Kf : ℝ) * dist x y + (Kg : ℝ) * dist x y :=
        add_le_add (hf.dist_le_mul x hx y hy) (hg.dist_le_mul x hx y hy)

private lemma lipschitzOnWith_const_smul_clm {N : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin (turboDim N)) →
      EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ}
    {s : Set (EuclideanSpace ℝ (Fin (turboDim N)))} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    LipschitzOnWith (⟨|c|, abs_nonneg c⟩ * K) (fun x ↦ c • f x) s := by
  let Kc : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
  change LipschitzOnWith (Kc * K) (fun x ↦ c • f x) s
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
    NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x hx y hy) (abs_nonneg c)

private lemma exists_lipschitzOnWith_sum_clm {N : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin (turboDim N)) →
      EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)
    {s : Set (EuclideanSpace ℝ (Fin (turboDim N)))}
    (hf : ∀ k ∈ S, ∃ K : ℝ≥0, LipschitzOnWith K (f k) s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ ∑ k ∈ S, f k x) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    simp
  | @insert a S ha ih =>
    obtain ⟨Ka, haK⟩ := hf a (Finset.mem_insert_self a S)
    obtain ⟨KS, hSK⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    refine ⟨Ka + KS, ?_⟩
    simpa only [Finset.sum_insert ha] using lipschitzOnWith_add_clm haK hSK

private lemma lipschitzOnWith_coord_smul_proj (N : ℕ) (i : Fin (turboDim N))
    (s : Set (EuclideanSpace ℝ (Fin (turboDim N)))) :
    LipschitzOnWith 1 (fun x : EuclideanSpace ℝ (Fin (turboDim N)) ↦
      (x i) • (EuclideanSpace.proj i :
        EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, NNReal.coe_one, one_mul]
  have hcoord : |x i - y i| ≤ dist x y := by
    rw [dist_eq_norm]
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  calc |x i - y i| *
        ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)‖
      ≤ |x i - y i| * 1 :=
        mul_le_mul_of_nonneg_left (opNorm_proj_le_one N i) (abs_nonneg _)
    _ = |x i - y i| := mul_one _
    _ ≤ dist x y := hcoord

private lemma lipschitzOnWith_sq_coord_smul_proj (N : ℕ) (i : Fin (turboDim N))
    (x₀ : EuclideanSpace ℝ (Fin (turboDim N))) :
    LipschitzOnWith ⟨2 * (‖x₀‖ + 1), by positivity⟩
      (fun x : EuclideanSpace ℝ (Fin (turboDim N)) ↦
        ((x i) ^ 2) • (EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)) (Metric.ball x₀ 1) := by
  let R : ℝ := ‖x₀‖ + 1
  let Kq : ℝ≥0 := ⟨2 * R, by positivity⟩
  change LipschitzOnWith Kq _ (Metric.ball x₀ 1)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hxR : |x i| ≤ R := by
    have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hb : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
    dsimp [R]; linarith
  have hyR : |y i| ≤ R := by
    have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    have hb : ‖y - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
    have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (y - x₀) x₀
    dsimp [R]; linarith
  have hcoord : |x i - y i| ≤ dist x y := by
    rw [dist_eq_norm]
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hsq_diff : |(x i) ^ 2 - (y i) ^ 2| ≤ (Kq : ℝ) * dist x y := by
    rw [show (x i) ^ 2 - (y i) ^ 2 = (x i + y i) * (x i - y i) by ring, abs_mul]
    have hsum_le : |x i + y i| ≤ (Kq : ℝ) := by
      calc |x i + y i| ≤ |x i| + |y i| := abs_add_le _ _
        _ ≤ R + R := add_le_add hxR hyR
        _ = (Kq : ℝ) := by change R + R = 2 * R; ring
    exact mul_le_mul hsum_le hcoord (abs_nonneg _) (by positivity)
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  calc |(x i) ^ 2 - (y i) ^ 2| *
        ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)‖
      ≤ |(x i) ^ 2 - (y i) ^ 2| * 1 :=
        mul_le_mul_of_nonneg_left (opNorm_proj_le_one N i) (abs_nonneg _)
    _ = |(x i) ^ 2 - (y i) ^ 2| := mul_one _
    _ ≤ (Kq : ℝ) * dist x y := hsq_diff

private noncomputable def turboDfTerm (N : ℕ) (idx : Fin N → Fin (turboDim N)) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin (turboDim N))) :
    EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ :=
  ∑ k : Fin N, ((x (idx k)) ^ p) •
    (EuclideanSpace.proj (idx k) : EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)

private lemma exists_lipschitzOnWith_turboDfTerm (N : ℕ) (idx : Fin N → Fin (turboDim N))
    (p : ℕ) (hp : p = 1 ∨ p = 2) (x₀ : EuclideanSpace ℝ (Fin (turboDim N))) :
    ∃ K : ℝ≥0, LipschitzOnWith K (turboDfTerm N idx p) (Metric.ball x₀ 1) := by
  rcases hp with rfl | rfl
  · obtain ⟨K, hsum⟩ := exists_lipschitzOnWith_sum_clm (Finset.univ : Finset (Fin N))
      (fun (k : Fin N) (x : EuclideanSpace ℝ (Fin (turboDim N))) ↦
        (x (idx k)) • (EuclideanSpace.proj (idx k) :
          EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ))
      fun k _ ↦ ⟨1, lipschitzOnWith_coord_smul_proj N (idx k) (Metric.ball x₀ 1)⟩
    refine ⟨K, ?_⟩
    have heq :
        (fun x : EuclideanSpace ℝ (Fin (turboDim N)) ↦
          ∑ k : Fin N, (x (idx k)) • (EuclideanSpace.proj (idx k) :
            EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)) =
        turboDfTerm N idx 1 := by
      funext x
      simp [turboDfTerm]
    rwa [heq] at hsum
  · obtain ⟨K, hsum⟩ := exists_lipschitzOnWith_sum_clm (Finset.univ : Finset (Fin N))
      (fun (k : Fin N) (x : EuclideanSpace ℝ (Fin (turboDim N))) ↦
        ((x (idx k)) ^ 2) • (EuclideanSpace.proj (idx k) :
          EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ))
      fun k _ ↦ ⟨_, lipschitzOnWith_sq_coord_smul_proj N (idx k) x₀⟩
    refine ⟨K, ?_⟩
    have heq :
        (fun x : EuclideanSpace ℝ (Fin (turboDim N)) ↦
          ∑ k : Fin N, ((x (idx k)) ^ 2) • (EuclideanSpace.proj (idx k) :
            EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ)) =
        turboDfTerm N idx 2 := by
      funext x
      simp [turboDfTerm]
    rwa [heq] at hsum

private lemma locallyLipschitz_turboDf (N : ℕ) (T αa αb : ℝ) :
    LocallyLipschitz (turboDf N T αa αb) := by
  intro x₀
  obtain ⟨K1, h1⟩ := exists_lipschitzOnWith_turboDfTerm N
    (fun k : Fin N ↦ turboAIdx N ⟨k.1, by omega⟩) 1 (Or.inl rfl) x₀
  obtain ⟨K2, h2⟩ := exists_lipschitzOnWith_turboDfTerm N
    (fun k : Fin N ↦ turboAIdx N ⟨k.1 + 1, by omega⟩) 1 (Or.inl rfl) x₀
  obtain ⟨K3, h3⟩ := exists_lipschitzOnWith_turboDfTerm N
    (fun k : Fin N ↦ turboBIdx N ⟨k.1, by omega⟩) 2 (Or.inr rfl) x₀
  obtain ⟨K4, h4⟩ := exists_lipschitzOnWith_turboDfTerm N
    (fun k : Fin N ↦ turboBIdx N ⟨k.1 + 1, by omega⟩) 2 (Or.inr rfl) x₀
  let h : ℝ := T / (N : ℝ)
  have hs1 := lipschitzOnWith_const_smul_clm (αa * h) h1
  have hs2 := lipschitzOnWith_const_smul_clm (αa * h) h2
  have hs3 := lipschitzOnWith_const_smul_clm ((3 / 2 : ℝ) * αb * h) h3
  have hs4 := lipschitzOnWith_const_smul_clm ((3 / 2 : ℝ) * αb * h) h4
  have hsum :=
    lipschitzOnWith_add_clm (lipschitzOnWith_add_clm (lipschitzOnWith_add_clm hs1 hs2) hs3) hs4
  have heq :
      (fun x ↦
        (αa * h) • turboDfTerm N (fun k : Fin N ↦ turboAIdx N ⟨k.1, by omega⟩) 1 x +
        (αa * h) • turboDfTerm N (fun k : Fin N ↦ turboAIdx N ⟨k.1 + 1, by omega⟩) 1 x +
        ((3 / 2 : ℝ) * αb * h) • turboDfTerm N (fun k : Fin N ↦ turboBIdx N ⟨k.1, by omega⟩) 2 x +
        ((3 / 2 : ℝ) * αb * h) •
          turboDfTerm N (fun k : Fin N ↦ turboBIdx N ⟨k.1 + 1, by omega⟩) 2 x) =
      turboDf N T αa αb := by
    funext x
    ext v
    simp [turboDf, turboDfTerm, h]
  rw [heq] at hsum
  exact ⟨_, Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one, hsum⟩

/-- `turboObj` satisfies `(A1)` (`IsC1LocLipGrad`). -/
theorem isC1LocLipGrad_turboObj (N : ℕ) (T αa αb : ℝ) :
    IsC1LocLipGrad (turboObj N T αa αb) := by
  have hlipDf := locallyLipschitz_turboDf N T αa αb
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr
    ⟨turboDf N T αa αb, hlipDf.continuous, hasFDerivAt_turboObj N T αa αb⟩, ?_⟩
  have hgrad : gradient (turboObj N T αa αb) =
      fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (turboDim N)))).symm
        (turboDf N T αa αb x) :=
    funext fun x ↦ (hasFDerivAt_turboObj N T αa αb x).hasGradientAt.gradient
  rw [hgrad]
  have hiso : LipschitzWith 1
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (turboDim N)))).symm :
        (EuclideanSpace ℝ (Fin (turboDim N)) →L[ℝ] ℝ) →
          EuclideanSpace ℝ (Fin (turboDim N))) :=
    LipschitzWith.of_dist_le_mul fun L₁ L₂ ↦ by
      rw [NNReal.coe_one, one_mul, LinearIsometryEquiv.dist_map]
  exact hiso.locallyLipschitz.comp hlipDf

/-- `turboObj` satisfies `(A2)` (`IsLinearInIntVars (turboIntIdx N)`). -/
theorem isLinearInIntVars_turboObj (N : ℕ) (T αa αb : ℝ) :
    IsLinearInIntVars (turboIntIdx N) (turboObj N T αa αb) := by
  refine ⟨turboObj N T αa αb, 0, fun x ↦ ?_, by simp, fun x ↦ by simp⟩
  simp only [turboObj, realPart_apply, turboAIdx_not_mem_turboIntIdx,
    turboBIdx_not_mem_turboIntIdx, ↓reduceIte]

/-- Exact equivalence between the linear big-M thrust inequalities and the mode-dependent thrust
law `w = 0 → f = a` and `w = 1 → f = 3 a` for `w ∈ {0, 1}`, `0 ≤ a ≤ amax`, and `2 amax ≤ M`. -/
theorem turbo_bigM_thrust_iff {a f w amax M : ℝ}
    (hw : w = 0 ∨ w = 1) (ha0 : 0 ≤ a) (ha : a ≤ amax) (hM : 2 * amax ≤ M) :
    (f - a ≤ M * w ∧ f - a ≥ -M * w ∧
      f - 3 * a ≤ M * (1 - w) ∧ f - 3 * a ≥ -M * (1 - w)) ↔
    (w = 0 → f = a) ∧ (w = 1 → f = 3 * a) := by
  rcases hw with rfl | rfl
  · constructor
    · rintro ⟨h1, h2, _, _⟩
      refine ⟨fun _ ↦ by linarith, fun h ↦ by norm_num at h⟩
    · rintro ⟨h0, _⟩
      have hfa := h0 rfl
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, _, h3, h4⟩
      refine ⟨fun h ↦ by norm_num at h, fun _ ↦ by linarith⟩
    · rintro ⟨_, h1⟩
      have hfa := h1 rfl
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact equivalence between the algebraic big-M hysteresis inequalities and the four hysteresis
transition implications (`v_+ = 10`, `v_- = 5`) for `w, w' ∈ {0, 1}`, `|v| ≤ vmax`, and
`vmax + 10 ≤ M`. -/
theorem turbo_bigM_hysteresis_iff {v w w' vmax M : ℝ}
    (hw : w = 0 ∨ w = 1) (hw' : w' = 0 ∨ w' = 1) (hv : |v| ≤ vmax) (hM : vmax + 10 ≤ M) :
    (v ≤ 10 + M * (w + w') ∧
      v ≥ 5 - M * (2 - w - w') ∧
      v ≥ 10 - M * (w + 1 - w') ∧
      v ≤ 5 + M * (1 - w + w')) ↔
    (w = 0 ∧ 10 < v → w' = 1) ∧
    (w = 1 ∧ v < 5 → w' = 0) ∧
    (w = 0 ∧ v < 10 → w' = 0) ∧
    (w = 1 ∧ 5 < v → w' = 1) := by
  have hv_bounds := abs_le.mp hv
  rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
  · constructor
    · rintro ⟨h1, _, _, _⟩
      exact ⟨fun ⟨_, hgt⟩ ↦ by linarith, fun ⟨h, _⟩ ↦ by norm_num at h,
        fun _ ↦ rfl, fun ⟨h, _⟩ ↦ by norm_num at h⟩
    · rintro ⟨himp, _, _, _⟩
      have hvle : v ≤ 10 := by
        by_contra hgt; push Not at hgt
        have h10 := himp ⟨rfl, hgt⟩; norm_num at h10
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, _, h3, _⟩
      exact ⟨fun _ ↦ rfl, fun ⟨h, _⟩ ↦ by norm_num at h,
        fun ⟨_, hlt⟩ ↦ by linarith, fun ⟨h, _⟩ ↦ by norm_num at h⟩
    · rintro ⟨_, _, himp, _⟩
      have hvge : 10 ≤ v := by
        by_contra hlt; push Not at hlt
        have h01 := himp ⟨rfl, hlt⟩; norm_num at h01
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, _, _, h4⟩
      exact ⟨fun ⟨h, _⟩ ↦ by norm_num at h, fun _ ↦ rfl,
        fun ⟨h, _⟩ ↦ by norm_num at h, fun ⟨_, hgt⟩ ↦ by linarith⟩
    · rintro ⟨_, _, _, himp⟩
      have hvle : v ≤ 5 := by
        by_contra hgt; push Not at hgt
        have h01 := himp ⟨rfl, hgt⟩; norm_num at h01
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, h2, _, _⟩
      exact ⟨fun ⟨h, _⟩ ↦ by norm_num at h, fun ⟨_, hlt⟩ ↦ by linarith,
        fun ⟨h, _⟩ ↦ by norm_num at h, fun _ ↦ rfl⟩
    · rintro ⟨_, himp, _, _⟩
      have hvge : 5 ≤ v := by
        by_contra hlt; push Not at hlt
        have h10 := himp ⟨rfl, hlt⟩; norm_num at h10
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private def turboWitnessV : Fin 11 → ℝ := ![0, 5, 10, 20, 25, 25, 25, 20, 14, 6, 0]
private noncomputable def turboWitnessQ : Fin 11 → ℝ :=
  ![0, 5 / 2, 10, 25, 95 / 2, 145 / 2, 195 / 2, 120, 137, 147, 150]
private noncomputable def turboWitnessA : Fin 11 → ℝ :=
  ![5, 5, 5, 5, 5 / 3, 5 / 3, 5 / 3, 5 / 3, 1, 1 / 3, 0]
private def turboWitnessB : Fin 11 → ℝ := ![0, 0, 0, 0, 10, 0, 10, 10, 10, 10, 3]
private def turboWitnessF : Fin 11 → ℝ := ![5, 5, 5, 15, 5, 5, 5, 5, 3, 1, 0]
private def turboWitnessW : Fin 11 → ℝ := ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]

private noncomputable def turboWitness : EuclideanSpace ℝ (Fin (turboDim 10)) :=
  WithLp.toLp 2 fun i ↦
    let blk := i.1 / 11
    let idx : Fin 11 := ⟨i.1 % 11, Nat.mod_lt _ (by decide)⟩
    if blk = 0 then turboWitnessQ idx
    else if blk = 1 then turboWitnessV idx
    else if blk = 2 then turboWitnessA idx
    else if blk = 3 then turboWitnessB idx
    else if blk = 4 then turboWitnessF idx
    else turboWitnessW idx

private lemma turboWitness_q (k : Fin 11) : turboWitness (turboQIdx 10 k) = turboWitnessQ k := by
  have hk := k.2
  simp only [turboWitness, turboQIdx, WithLp.ofLp_toLp, Nat.div_eq_of_lt hk,
    Nat.mod_eq_of_lt hk, ↓reduceIte]

private lemma turboWitness_v (k : Fin 11) : turboWitness (turboVIdx 10 k) = turboWitnessV k := by
  have hk := k.2
  have hdiv : (11 + k.1) / 11 = 1 := by omega
  have hmod : (11 + k.1) % 11 = k.1 := by omega
  simp only [turboWitness, turboVIdx, WithLp.ofLp_toLp, hdiv, hmod, one_ne_zero, ↓reduceIte]

private lemma turboWitness_a (k : Fin 11) : turboWitness (turboAIdx 10 k) = turboWitnessA k := by
  have hk := k.2
  have hdiv : (2 * 11 + k.1) / 11 = 2 := by omega
  have hmod : (2 * 11 + k.1) % 11 = k.1 := by omega
  simp only [turboWitness, turboAIdx, WithLp.ofLp_toLp, hdiv, hmod, OfNat.ofNat_ne_zero,
    Nat.reduceEqDiff, ↓reduceIte]

private lemma turboWitness_b (k : Fin 11) : turboWitness (turboBIdx 10 k) = turboWitnessB k := by
  have hk := k.2
  have hdiv : (3 * 11 + k.1) / 11 = 3 := by omega
  have hmod : (3 * 11 + k.1) % 11 = k.1 := by omega
  simp only [turboWitness, turboBIdx, WithLp.ofLp_toLp, hdiv, hmod, OfNat.ofNat_ne_zero,
    Nat.reduceEqDiff, ↓reduceIte]

private lemma turboWitness_f (k : Fin 11) : turboWitness (turboFIdx 10 k) = turboWitnessF k := by
  have hk := k.2
  have hdiv : (4 * 11 + k.1) / 11 = 4 := by omega
  have hmod : (4 * 11 + k.1) % 11 = k.1 := by omega
  simp only [turboWitness, turboFIdx, WithLp.ofLp_toLp, hdiv, hmod, OfNat.ofNat_ne_zero,
    Nat.reduceEqDiff, ↓reduceIte]

private lemma turboWitness_w (k : Fin 11) : turboWitness (turboWIdx 10 k) = turboWitnessW k := by
  have hk := k.2
  have hdiv : (5 * 11 + k.1) / 11 = 5 := by omega
  have hmod : (5 * 11 + k.1) % 11 = k.1 := by omega
  simp only [turboWitness, turboWIdx, WithLp.ofLp_toLp, hdiv, hmod, OfNat.ofNat_ne_zero,
    Nat.reduceEqDiff, ↓reduceIte]

/-- Non-vacuity of the discretized turbo-car formulation: for the paper's physical benchmark
parameters (`T = 10`, `qend = 150`, `amax = 5`, `bmax = 10`, `vmax = 25`, `M = 20`) with `N = 10`
time intervals (`h = 1`), `turboSet` is nonempty. -/
theorem turboSet_nonempty :
    (turboSet 10 10 150 5 10 25 20).Nonempty := by
  refine ⟨turboWitness, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    rw [turboWitness_a, turboWitness_b, turboWitness_v, turboWitness_w]
    fin_cases k <;> norm_num [turboWitnessA, turboWitnessB, turboWitnessV, turboWitnessW]
  · simp [turboWitness_q, turboWitness_v, turboWitness_w, turboWitnessQ, turboWitnessV,
      turboWitnessW]
  · intro k
    dsimp only
    rw [turboWitness_q, turboWitness_q, turboWitness_v, turboWitness_v,
      turboWitness_f, turboWitness_f, turboWitness_b, turboWitness_b]
    fin_cases k <;> norm_num [turboWitnessQ, turboWitnessV, turboWitnessF, turboWitnessB]
  · intro k
    rw [turboWitness_f, turboWitness_a, turboWitness_w]
    fin_cases k <;> norm_num [turboWitnessF, turboWitnessA, turboWitnessW]
  · intro k
    dsimp only
    rw [turboWitness_v, turboWitness_w, turboWitness_w]
    fin_cases k <;> norm_num [turboWitnessV, turboWitnessW]
  · intro i hi
    simp only [turboIntIdx, Finset.mem_image, Finset.mem_univ, true_and] at hi
    obtain ⟨k, rfl⟩ := hi
    rw [turboWitness_w]
    fin_cases k
    · exact ⟨0, by norm_num [turboWitnessW]⟩
    · exact ⟨0, by norm_num [turboWitnessW]⟩
    · exact ⟨0, by norm_num [turboWitnessW]⟩
    · exact ⟨1, by norm_num [turboWitnessW]⟩
    · exact ⟨1, by norm_num [turboWitnessW]⟩
    · exact ⟨1, by norm_num [turboWitnessW]⟩
    · exact ⟨1, by norm_num [turboWitnessW]⟩
    · exact ⟨1, by norm_num [turboWitnessW]⟩
    · exact ⟨1, by norm_num [turboWitnessW]⟩
    · exact ⟨1, by norm_num [turboWitnessW]⟩
    · exact ⟨1, by norm_num [turboWitnessW]⟩

end TurboChargerExample

end Papers.arxiv_2310_17285
