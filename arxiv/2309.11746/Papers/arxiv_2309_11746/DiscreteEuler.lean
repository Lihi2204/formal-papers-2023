module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kiyoshi Sogo, "Discrete Spinning Tops -- Difference equations for Euler, Lagrange, and Kowalevski
tops", arXiv:2309.11746, https://arxiv.org/abs/2309.11746 (DOI: 10.7566/JPSJ.92.114002). Original
paper copyright (c) 2023 Kiyoshi Sogo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_11746.EulerPoisson

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Euler Top: Hirota–Kimura, Bobenko–Suris, and Implicit Midpoint Schemes

This module formalizes Section 1.2 of Kiyoshi Sogo,
*Discrete Spinning Tops -- Difference equations for Euler, Lagrange, and Kowalevski tops*
(`dKgeneric.tex`).

We formalize the three discrete Euler top schemes discussed in Section 1.2:
1. The Hirota–Kimura (HK) scheme in component and vector form, proving their equivalence,
   exact time-reversal symmetry, the exact `m²` defect formula
   `(m^{n+1})² - (m^n)² = (h/2) (ω^n - ω^{n+1}) · (m^n × m^{n+1})`, and explicit counterexamples
   demonstrating non-conservation of both `m²` and `m · ω`.
2. The Bobenko–Suris (BS) scheme `m^{n+1} - m^n = (h/2)(m^{n+1} + m^n) × ω^n`, proving exact
   conservation of `m²`, explicit closed-form Cayley update formula (making it an explicit solver),
   and an explicit witness showing that BS breaks time-reversal symmetry.
3. The implicit midpoint scheme `m^{n+1} - m^n = (h/4)(m^{n+1} + m^n) × (ω^{n+1} + ω^n)`,
   proving exact conservation of both `m²` and `m · ω` as well as exact time-reversal symmetry.

## Main declarations

- `RigidBody.IsEulerHKStep`, `RigidBody.isEulerHKStep_iff_vector`,
  `RigidBody.isEulerHKStep_timeReversal`, `RigidBody.IsEulerHKStep.angularMomentum_sq_diff`,
  `RigidBody.exists_eulerHKStep_not_conserves_angularMomentum_sq`,
  `RigidBody.exists_eulerHKStep_not_conserves_energy`.
- `RigidBody.IsEulerBSStep`, `RigidBody.cayleyStep`, `RigidBody.isEulerBSStep_iff_cayleyStep`,
  `RigidBody.IsEulerBSStep.angularMomentum_sq_eq`,
  `RigidBody.exists_eulerBSStep_not_timeReversal`.
- `RigidBody.IsEulerMidpointStep`, `RigidBody.isEulerMidpointStep_timeReversal`,
  `RigidBody.IsEulerMidpointStep.angularMomentum_sq_eq`,
  `RigidBody.IsEulerMidpointStep.energy_eq`,
  `RigidBody.exists_eulerMidpointStep_nonsteady`.

## Source correspondence

From `dKgeneric.tex` (Section 1.2, lines 141–211):
- Component and vector HK scheme (eqs. (1.15)–(1.16), lines 150–170):
  `IsEulerHKStep`, `isEulerHKStep_iff_vector`, `isEulerHKStep_timeReversal`.
- Non-conservation of `m²` and `m · ω` in HK (eq. (1.17), lines 171–185):
  `IsEulerHKStep.angularMomentum_sq_diff`,
  `exists_eulerHKStep_not_conserves_angularMomentum_sq`,
  `exists_eulerHKStep_not_conserves_energy`.
- BS scheme and Cayley explicit solver (`\label{EulerBS}`, lines 187–196):
  `IsEulerBSStep`, `cayleyStep`, `isEulerBSStep_iff_cayleyStep`,
  `IsEulerBSStep.angularMomentum_sq_eq`, `exists_eulerBSStep_not_timeReversal`.
- Implicit midpoint scheme (eqs. (1.19)–(1.20), lines 198–211):
  `IsEulerMidpointStep`, `isEulerMidpointStep_timeReversal`,
  `IsEulerMidpointStep.angularMomentum_sq_eq`, `IsEulerMidpointStep.energy_eq`,
  `exists_eulerMidpointStep_nonsteady`.

-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2309_11746.RigidBody

/-! ### Explicit Cayley Step for `v' - v = (v' + v) × u` -/

/-- Explicit closed-form solution `v'` of the linear Cayley equation `v' - v = (v' + v) × u`:
`v' = ((1 - u²) v + 2 (u · v) u + 2 (v × u)) / (1 + u²)`.
Since `1 + u² ≥ 1 > 0` for all `u ∈ ℝ³`, this formula is always well-defined without division by
zero. -/
noncomputable def cayleyStep (v u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / (1 + u ⬝ᵥ u)) • ((1 - u ⬝ᵥ u) • v + (2 * (u ⬝ᵥ v)) • u + (2 : ℝ) • (v ⨯₃ u))

theorem cayleyStep_def (v u : Fin 3 → ℝ) :
    cayleyStep v u =
      (1 / (1 + u ⬝ᵥ u)) • ((1 - u ⬝ᵥ u) • v + (2 * (u ⬝ᵥ v)) • u + (2 : ℝ) • (v ⨯₃ u)) := rfl

/-- The denominator `1 + u · u` of `cayleyStep` is always strictly positive. -/
theorem one_add_dot_self_pos (u : Fin 3 → ℝ) : 0 < 1 + u ⬝ᵥ u := by
  simp only [vec3_dotProduct]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

/-- `cayleyStep v u` satisfies the linear Cayley difference equation `v' - v = (v' + v) × u`. -/
theorem cayleyStep_sub_eq_add_cross (v u : Fin 3 → ℝ) :
    cayleyStep v u - v = (cayleyStep v u + v) ⨯₃ u := by
  have hpos : 1 + u ⬝ᵥ u ≠ 0 := ne_of_gt (one_add_dot_self_pos u)
  refine funext fun
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
  all_goals
    simp only [cayleyStep, cross_apply, vec3_dotProduct, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, cons_val]
    field_simp [hpos]
    ring

/-- Uniqueness of solutions to `v' - v = (v' + v) × u`: `v'` solves it iff `v' = cayleyStep v u`. -/
theorem sub_eq_add_cross_iff_eq_cayleyStep (v v' u : Fin 3 → ℝ) :
    v' - v = (v' + v) ⨯₃ u ↔ v' = cayleyStep v u := by
  constructor
  · intro h
    have hpos : 1 + u ⬝ᵥ u ≠ 0 := ne_of_gt (one_add_dot_self_pos u)
    have hc : ∀ i : Fin 3, (v' - v) i = ((v' + v) ⨯₃ u) i := fun i ↦ congr_fun h i
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    simp only [cross_apply, Pi.sub_apply, Pi.add_apply, cons_val] at h0 h1 h2
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    · simp only [cayleyStep, cross_apply, vec3_dotProduct, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val]
      field_simp [hpos]
      linear_combination (1 + u 0 ^ 2) * h0 + (u 2 + u 0 * u 1) * h1 +
        (u 0 * u 2 - u 1) * h2
    · simp only [cayleyStep, cross_apply, vec3_dotProduct, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val]
      field_simp [hpos]
      linear_combination (u 1 * u 0 - u 2) * h0 + (1 + u 1 ^ 2) * h1 +
        (u 0 + u 1 * u 2) * h2
    · simp only [cayleyStep, cross_apply, vec3_dotProduct, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val]
      field_simp [hpos]
      linear_combination (u 1 + u 2 * u 0) * h0 + (u 2 * u 1 - u 0) * h1 +
        (1 + u 2 ^ 2) * h2
  · rintro rfl
    exact cayleyStep_sub_eq_add_cross v u

/-- Every solution of `v' - v = (v' + v) × u` preserves the squared Euclidean norm:
`v' · v' = v · v`. -/
theorem dot_self_eq_of_sub_eq_add_cross {v v' u : Fin 3 → ℝ} (h : v' - v = (v' + v) ⨯₃ u) :
    v' ⬝ᵥ v' = v ⬝ᵥ v := by
  have h1 : (v' + v) ⬝ᵥ (v' - v) = 0 := by
    rw [h, dot_self_cross]
  have h2 : (v' + v) ⬝ᵥ (v' - v) = v' ⬝ᵥ v' - v ⬝ᵥ v := by
    simp only [vec3_dotProduct, Pi.add_apply, Pi.sub_apply]
    ring
  linarith

/-- `cayleyStep v u` preserves the squared Euclidean norm. -/
theorem cayleyStep_dot_self (v u : Fin 3 → ℝ) :
    cayleyStep v u ⬝ᵥ cayleyStep v u = v ⬝ᵥ v :=
  dot_self_eq_of_sub_eq_add_cross (cayleyStep_sub_eq_add_cross v u)

/-- Reversing `u` inverts `cayleyStep`: `cayleyStep (cayleyStep v u) (-u) = v`. -/
theorem cayleyStep_neg_cancel (v u : Fin 3 → ℝ) :
    cayleyStep (cayleyStep v u) (-u) = v := by
  symm
  rw [← sub_eq_add_cross_iff_eq_cayleyStep]
  have h := cayleyStep_sub_eq_add_cross v u
  have hneg : -(cayleyStep v u - v) = v - cayleyStep v u := by abel
  rw [← hneg, h, map_neg, add_comm]

/-! ### 1. Hirota–Kimura (HK) Scheme for the Discrete Euler Top -/

/-- One step of the Hirota–Kimura (HK) scheme for the Euler top in component form
(Sogo, eq. (1.15)), written in the denominator-free form
`A(ω₁' - ω₁) = (h/2)(B - C)(ω₂' ω₃ + ω₂ ω₃')` etc., which is equivalent to eq. (1.15) whenever
`A, B, C ≠ 0`. -/
def IsEulerHKStep (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ) : Prop :=
  p.A * (ω' 0 - ω 0) = (h / 2) * (p.B - p.C) * (ω' 1 * ω 2 + ω 1 * ω' 2) ∧
  p.B * (ω' 1 - ω 1) = (h / 2) * (p.C - p.A) * (ω' 2 * ω 0 + ω 2 * ω' 0) ∧
  p.C * (ω' 2 - ω 2) = (h / 2) * (p.A - p.B) * (ω' 0 * ω 1 + ω 0 * ω' 1)

theorem isEulerHKStep_def (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ) :
    IsEulerHKStep p h ω ω' ↔
      p.A * (ω' 0 - ω 0) = (h / 2) * (p.B - p.C) * (ω' 1 * ω 2 + ω 1 * ω' 2) ∧
      p.B * (ω' 1 - ω 1) = (h / 2) * (p.C - p.A) * (ω' 2 * ω 0 + ω 2 * ω' 0) ∧
      p.C * (ω' 2 - ω 2) = (h / 2) * (p.A - p.B) * (ω' 0 * ω 1 + ω 0 * ω' 1) := Iff.rfl

/-- Exact equivalence with the divided form of Sogo eq. (1.15) when `A, B, C ≠ 0`. -/
theorem isEulerHKStep_iff_div (p : TopParams) (hA : p.A ≠ 0) (hB : p.B ≠ 0) (hC : p.C ≠ 0)
    (h : ℝ) (ω ω' : Fin 3 → ℝ) :
    IsEulerHKStep p h ω ω' ↔
      ω' 0 - ω 0 = (h * (p.B - p.C) / (2 * p.A)) * (ω' 1 * ω 2 + ω 1 * ω' 2) ∧
      ω' 1 - ω 1 = (h * (p.C - p.A) / (2 * p.B)) * (ω' 2 * ω 0 + ω 2 * ω' 0) ∧
      ω' 2 - ω 2 = (h * (p.A - p.B) / (2 * p.C)) * (ω' 0 * ω 1 + ω 0 * ω' 1) := by
  simp only [IsEulerHKStep]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor <;> intro heq <;> [field_simp [hA]; field_simp [hA] at heq] <;> linarith
  · constructor <;> intro heq <;> [field_simp [hB]; field_simp [hB] at heq] <;> linarith
  · constructor <;> intro heq <;> [field_simp [hC]; field_simp [hC] at heq] <;> linarith

/-- Equivalence between the component HK scheme (1.15) and the vector HK scheme (1.16):
`m' - m = (h / 2) (m' × ω + m × ω')`. -/
theorem isEulerHKStep_iff_vector (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ) :
    IsEulerHKStep p h ω ω' ↔
      angularMomentum p ω' - angularMomentum p ω =
        (h / 2) • (angularMomentum p ω' ⨯₃ ω + angularMomentum p ω ⨯₃ ω') := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    all_goals
      simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val]
      linarith
  · intro hv
    have hc : ∀ i : Fin 3, (angularMomentum p ω' - angularMomentum p ω) i =
        ((h / 2) • (angularMomentum p ω' ⨯₃ ω + angularMomentum p ω ⨯₃ ω')) i :=
      fun i ↦ congr_fun hv i
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hc 0
      simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val] at h0
      linarith
    · have h1 := hc 1
      simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val] at h1
      linarith
    · have h2 := hc 2
      simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val] at h2
      linarith

/-- Time-reversal symmetry of the Euler HK scheme (Sogo, Section 1.2):
replacing `h` by `-h` is equivalent to exchanging `ω ↔ ω'`. -/
theorem isEulerHKStep_timeReversal (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ) :
    IsEulerHKStep p (-h) ω' ω ↔ IsEulerHKStep p h ω ω' := by
  simp only [IsEulerHKStep]
  refine and_congr ?_ (and_congr ?_ ?_) <;> (constructor <;> intro heq <;> linarith)

/-- Exact angular-momentum-squared defect identity for the HK scheme (Sogo, eq. (1.17)):
`(m')² - m² = (m' + m) · (m' - m) = (h / 2) (ω - ω') · (m × m')`. -/
theorem IsEulerHKStep.angularMomentum_sq_diff {p : TopParams} {h : ℝ} {ω ω' : Fin 3 → ℝ}
    (hk : IsEulerHKStep p h ω ω') :
    angularMomentum p ω' ⬝ᵥ angularMomentum p ω' - angularMomentum p ω ⬝ᵥ angularMomentum p ω =
      (h / 2) * ((ω - ω') ⬝ᵥ (angularMomentum p ω ⨯₃ angularMomentum p ω')) := by
  have hv := (isEulerHKStep_iff_vector p h ω ω').mp hk
  have hlhs : angularMomentum p ω' ⬝ᵥ angularMomentum p ω' -
      angularMomentum p ω ⬝ᵥ angularMomentum p ω =
      (angularMomentum p ω' + angularMomentum p ω) ⬝ᵥ
        (angularMomentum p ω' - angularMomentum p ω) := by
    simp only [vec3_dotProduct, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hlhs, hv, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, vec3_dotProduct, cross_apply, cons_val]
  ring

/-- Non-conservation of `m²` in the HK scheme (Sogo, eq. (1.17)):
there exist physical moments `A, B, C > 0`, step size `h > 0`, and states `ω, ω'` satisfying
`IsEulerHKStep p h ω ω'` for which `(m')² ≠ m²`. -/
theorem exists_eulerHKStep_not_conserves_angularMomentum_sq :
    ∃ (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ),
      0 < p.A ∧ 0 < p.B ∧ 0 < p.C ∧ p.g = 0 ∧ 0 < h ∧
      IsEulerHKStep p h ω ω' ∧
      angularMomentum p ω' ⬝ᵥ angularMomentum p ω' ≠
        angularMomentum p ω ⬝ᵥ angularMomentum p ω := by
  -- For `A = 1, B = 2, C = 3, h = 2, ω = (1, 1, 2)`, solving the HK linear system yields
  -- `ω' = (-19/11, 1/11, 28/11)`, with `m² = 41 ≠ 7421/121 = (m')²`.
  refine ⟨⟨1, 2, 3, 0⟩, 2, ![1, 1, 2], ![-19 / 11, 1 / 11, 28 / 11],
    by norm_num, by norm_num, by norm_num, rfl, by norm_num, ?_, ?_⟩
  · simp only [IsEulerHKStep, cons_val]
    norm_num
  · simp only [angularMomentum_def, vec3_dotProduct, cons_val]
    norm_num

/-- Non-conservation of energy `m · ω` in the HK scheme (Sogo, Section 1.2):
there exist physical moments `A, B, C > 0`, step size `h > 0`, and states `ω, ω'` satisfying
`IsEulerHKStep p h ω ω'` for which `m' · ω' ≠ m · ω`. -/
theorem exists_eulerHKStep_not_conserves_energy :
    ∃ (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ),
      0 < p.A ∧ 0 < p.B ∧ 0 < p.C ∧ p.g = 0 ∧ 0 < h ∧
      IsEulerHKStep p h ω ω' ∧
      angularMomentum p ω' ⬝ᵥ ω' ≠ angularMomentum p ω ⬝ᵥ ω := by
  refine ⟨⟨1, 2, 3, 0⟩, 2, ![1, 1, 2], ![-19 / 11, 1 / 11, 28 / 11],
    by norm_num, by norm_num, by norm_num, rfl, by norm_num, ?_, ?_⟩
  · simp only [IsEulerHKStep, cons_val]
    norm_num
  · simp only [angularMomentum_def, vec3_dotProduct, cons_val]
    norm_num

/-! ### 2. Bobenko–Suris (BS) Scheme for the Discrete Euler Top -/

/-- One step of the Bobenko–Suris (BS) scheme for the Euler top (Sogo, eq. (1.18)):
`m' - m = (h / 2) (m' + m) × ω`. -/
def IsEulerBSStep (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ) : Prop :=
  angularMomentum p ω' - angularMomentum p ω =
    (h / 2) • ((angularMomentum p ω' + angularMomentum p ω) ⨯₃ ω)

theorem isEulerBSStep_def (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ) :
    IsEulerBSStep p h ω ω' ↔
      angularMomentum p ω' - angularMomentum p ω =
        (h / 2) • ((angularMomentum p ω' + angularMomentum p ω) ⨯₃ ω) := Iff.rfl

/-- Explicit Cayley solver characterization of the Euler BS scheme:
`IsEulerBSStep p h ω ω'` holds iff `m(ω') = cayleyStep (m(ω)) ((h / 2) • ω)`. -/
theorem isEulerBSStep_iff_cayleyStep (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ) :
    IsEulerBSStep p h ω ω' ↔
      angularMomentum p ω' = cayleyStep (angularMomentum p ω) ((h / 2) • ω) := by
  rw [IsEulerBSStep, ← LinearMap.map_smul, sub_eq_add_cross_iff_eq_cayleyStep]

/-- Exact conservation of `m²` in the Euler BS scheme (Sogo, eq. (1.18)). -/
theorem IsEulerBSStep.angularMomentum_sq_eq {p : TopParams} {h : ℝ} {ω ω' : Fin 3 → ℝ}
    (hbs : IsEulerBSStep p h ω ω') :
    angularMomentum p ω' ⬝ᵥ angularMomentum p ω' =
      angularMomentum p ω ⬝ᵥ angularMomentum p ω := by
  rw [IsEulerBSStep, ← LinearMap.map_smul] at hbs
  exact dot_self_eq_of_sub_eq_add_cross hbs

/-- The implicit variant of the BS scheme `m' - m = (h / 2) (m' + m) × ω'` (mentioned below
Sogo eq. (1.18)) also preserves `m²` exactly. -/
theorem angularMomentum_sq_eq_of_eulerBS_implicit {p : TopParams} {h : ℝ} {ω ω' : Fin 3 → ℝ}
    (hbs : angularMomentum p ω' - angularMomentum p ω =
      (h / 2) • ((angularMomentum p ω' + angularMomentum p ω) ⨯₃ ω')) :
    angularMomentum p ω' ⬝ᵥ angularMomentum p ω' =
      angularMomentum p ω ⬝ᵥ angularMomentum p ω := by
  rw [← LinearMap.map_smul] at hbs
  exact dot_self_eq_of_sub_eq_add_cross hbs

/-- The Euler BS scheme breaks time-reversal symmetry (Sogo, Section 1.2):
there exist physical moments `A, B, C > 0`, `h > 0`, and `ω, ω'` with `IsEulerBSStep p h ω ω'`
but `¬ IsEulerBSStep p (-h) ω' ω`. -/
theorem exists_eulerBSStep_not_timeReversal :
    ∃ (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ),
      0 < p.A ∧ 0 < p.B ∧ 0 < p.C ∧ p.g = 0 ∧ 0 < h ∧
      IsEulerBSStep p h ω ω' ∧ ¬ IsEulerBSStep p (-h) ω' ω := by
  -- For `A = 1, B = 2, C = 3, h = 2, ω = (1, 1, 0)`, the Cayley update gives
  -- `m' = (5/3, 4/3, -2/3)`, i.e., `ω' = (5/3, 2/3, -2/9)`.
  refine ⟨⟨1, 2, 3, 0⟩, 2, ![1, 1, 0], ![5 / 3, 2 / 3, -2 / 9],
    by norm_num, by norm_num, by norm_num, rfl, by norm_num, ?_, ?_⟩
  · rw [IsEulerBSStep]
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    all_goals
      simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val]
      norm_num
  · intro hrev
    have h0 := congr_fun hrev 0
    simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, cons_val] at h0
    norm_num at h0

/-! ### 3. Implicit Midpoint Scheme for the Discrete Euler Top -/

/-- One step of the implicit midpoint scheme for the Euler top (Sogo, eq. (1.19)):
`m' - m = (h / 4) (m' + m) × (ω' + ω)`. -/
def IsEulerMidpointStep (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ) : Prop :=
  angularMomentum p ω' - angularMomentum p ω =
    (h / 4) • ((angularMomentum p ω' + angularMomentum p ω) ⨯₃ (ω' + ω))

theorem isEulerMidpointStep_def (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ) :
    IsEulerMidpointStep p h ω ω' ↔
      angularMomentum p ω' - angularMomentum p ω =
        (h / 4) • ((angularMomentum p ω' + angularMomentum p ω) ⨯₃ (ω' + ω)) := Iff.rfl

/-- Exact time-reversal symmetry of the implicit midpoint scheme (Sogo, Section 1.2). -/
theorem isEulerMidpointStep_timeReversal (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ) :
    IsEulerMidpointStep p (-h) ω' ω ↔ IsEulerMidpointStep p h ω ω' := by
  simp only [IsEulerMidpointStep]
  constructor <;> intro heq <;>
  · have hi0 := congr_fun heq 0
    have hi1 := congr_fun heq 1
    have hi2 := congr_fun heq 2
    simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, cons_val] at hi0 hi1 hi2
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    all_goals
      simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val]
      linarith

/-- Exact conservation of `m²` in the implicit midpoint scheme (Sogo, eq. (1.19)). -/
theorem IsEulerMidpointStep.angularMomentum_sq_eq {p : TopParams} {h : ℝ} {ω ω' : Fin 3 → ℝ}
    (hm : IsEulerMidpointStep p h ω ω') :
    angularMomentum p ω' ⬝ᵥ angularMomentum p ω' =
      angularMomentum p ω ⬝ᵥ angularMomentum p ω := by
  rw [IsEulerMidpointStep, ← LinearMap.map_smul] at hm
  exact dot_self_eq_of_sub_eq_add_cross hm

/-- Exact conservation of rotational energy `m · ω` (and hence `(1/2) m · ω`) in the implicit
midpoint scheme (Sogo, eq. (1.20)). -/
theorem IsEulerMidpointStep.energy_eq {p : TopParams} {h : ℝ} {ω ω' : Fin 3 → ℝ}
    (hm : IsEulerMidpointStep p h ω ω') :
    angularMomentum p ω' ⬝ᵥ ω' = angularMomentum p ω ⬝ᵥ ω := by
  have hperp : (ω' + ω) ⬝ᵥ (angularMomentum p ω' - angularMomentum p ω) = 0 := by
    rw [hm, dotProduct_smul, dot_cross_self, smul_zero]
  have hexpand : (ω' + ω) ⬝ᵥ (angularMomentum p ω' - angularMomentum p ω) =
      angularMomentum p ω' ⬝ᵥ ω' - angularMomentum p ω ⬝ᵥ ω := by
    have hsym := angularMomentum_dot_comm p ω' ω
    simp only [vec3_dotProduct, Pi.add_apply, Pi.sub_apply] at hsym ⊢
    linarith
  linarith

/-- Non-steady non-vacuity witness for `IsEulerMidpointStep`:
for `A = B = 1, C = 2`, `h = 2`, `ω = (1, 0, 1)` advances to `ω' = (0, 1, 1) ≠ ω` while
conserving both `m²` and `m · ω`. -/
theorem exists_eulerMidpointStep_nonsteady :
    ∃ (p : TopParams) (h : ℝ) (ω ω' : Fin 3 → ℝ),
      0 < p.A ∧ 0 < p.B ∧ 0 < p.C ∧ p.g = 0 ∧ 0 < h ∧
      ω' ≠ ω ∧ IsEulerMidpointStep p h ω ω' := by
  refine ⟨⟨1, 1, 2, 0⟩, 2, ![1, 0, 1], ![0, 1, 1],
    by norm_num, by norm_num, by norm_num, rfl, by norm_num, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · rw [IsEulerMidpointStep]
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    all_goals
      simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val]
      norm_num

end Papers.arxiv_2309_11746.RigidBody
