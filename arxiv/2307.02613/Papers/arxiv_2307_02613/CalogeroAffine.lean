module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Octavio
   Quintana, "Infinite affine, hyperbolic and Lorentzian Weyl groups with their associated
   Calogero models", arXiv:2307.02613, https://arxiv.org/abs/2307.02613, DOI:
   https://doi.org/10.1088/1751-8121/ad1d8f. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02613.FiniteAffineOrbits
public import PaperLib.Analysis.SpecialFunctions.RieszMellin

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# `(A₂)_{-2}` Calogero Kinetic Invariance and Affine Weyl Potentials (§4, §4.1.1)

This module formalizes Section 4 and Subsection 4.1.1 of Correa–Fring–Quintana (`arXiv:2307.02613`):

1. **Kinetic energy & duality (Eqs. (673–680))**: `calogeroKin`, its invariance under the full
   `(A₂)_{-2}` Weyl group `a2ExtWeylRep`, and the orthogonality duality `(w α) · q = α · (w⁻¹ q)`.
2. **Coordinate-space Weyl actions & Case-1 errata (Eqs. (684–695))**: explicit coordinate
   formulas for `a2ExtSimpleRefl 0..4` and the inverses `σ_a⁻¹`, `σ_h⁻¹`, `σ_L⁻¹` (matching the
   paper's left-to-right application order), plus Case-1 counterexamples for Eqs. (684),
   (693–694), and (695).
3. **Affine orbit potentials & bilateral series (Eqs. (716–766))**: exact `ℤ`-sum evaluation of
   `V_1(q)` via `Real.hasSum_inv_add_mul_pi_sq`, summation of the 9 Coxeter orbits into
   `affPot g q = (2π²g/(9q₅²)) (V₁₂ + ⋯ + V₂₃₅⁻)` (where the word-orbit terms use the same
   left-to-right coordinate convention `w_i(σ_a^n α_2) · q = σ_a^n(α_2) · w_i⁻¹(q)`), full
   verification of the permutation tables Eqs. (751–758) and (763), and full `(A₂)_0`-affine
   Weyl group invariance `affPot_affineWeyl_invariant`.
4. **Infinite-`q₅` limit (Eq. (772))**: `Filter.Tendsto` proofs for `q₅ → ±∞` recovering the
   standard `A₂` rational Calogero potential.
5. **Affine level-5 Diophantine–orbit correspondence (Eqs. (788–798))**: verification of all 30
   solutions up to level 5 and Case-1 counterexamples for `v_{122}` (Eq. (790)) and `v_{233}`
   (Eq. (792)).

## Source correspondence

* `LorentzianWeyl.tex` §4 & §4.1.1 (Eqs. (673–799)).

## Formalization Notes

* Eq. (684) (`σ_{-2}`): prints `q_6 ↦ -q_5 - q_6`, `q_7 ↦ q_5 - q_7` instead of
  `q_6 ↦ -q_5 + q_7`, `q_7 ↦ q_5 + q_6`.
* Eqs. (693–694) (`σ_h`): prints `q_4 ↦ q_1 - q_3 + q_4 - q_5` instead of
  `q_4 ↦ q_1 - q_3 + q_4 + q_5`.
* Eq. (695) (`σ_L`): prints `q_4 ↦ q_1 - q_3 + q_4 - 2 q_5 + q_6 - q_7` (wrong sign on `2 q_5`)
  and `q_6 ↦ -q_5 - q_6`, `q_7 ↦ q_5 - q_7` (inherited from Eq. (684)).
* Eq. (790) (`v_{122}`): prints `v_9(0) = v_{135}^-(1)`, whereas `v_9(0) = v_{135}^+(1)` and
  `v_{122} = v_1(-1) = v_{135}^-(1)`.
* Eq. (792) (`v_{233}`): prints `v_7(2) = v_{235}^-(2)` instead of `v_7(2) = v_{135}^-(2)`.
-/

public section

namespace Papers.arxiv_2307_02613

open LinearMap Filter Real Topology
open scoped Matrix

/-! ### Kinetic energy, duality, and coordinate Weyl actions (Eqs. (673–695)) -/

/-- The `(A₂)_{-2}` kinetic energy `H_kin = (1 / 2) p · p` (Eq. (673)). -/
noncomputable def calogeroKin (p : Fin 7 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * lorentzianBilin7 p p

theorem calogeroKin_def (p : Fin 7 → ℝ) :
    calogeroKin p = (1 / 2 : ℝ) * lorentzianBilin7 p p := (rfl)

theorem calogeroKin_eq (p : Fin 7 → ℝ) :
    calogeroKin p =
      (1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 2 * p 3 * p 4 - 2 * p 5 * p 6) := by
  rw [calogeroKin_def, lorentzianBilin7_apply]
  ring

/-- Invariance of `calogeroKin` under the full `(A₂)_{-2}` Weyl group. -/
theorem calogeroKin_weyl_invariant (w : a2ExtCoxeterMatrix.Group) (p : Fin 7 → ℝ) :
    calogeroKin (a2ExtWeylRep w p) = calogeroKin p := by
  rw [calogeroKin_def, lorentzianBilin7_a2ExtWeylRep, ← calogeroKin_def]

/-- Orthogonal duality `(w α) · q = α · (w⁻¹ q)` (Eq. (680)). -/
theorem lorentzianBilin7_weyl_adj (w : a2ExtCoxeterMatrix.Group) (α q : Fin 7 → ℝ) :
    lorentzianBilin7 (a2ExtWeylRep w α) q = lorentzianBilin7 α (a2ExtWeylRep w⁻¹ q) := by
  have h := lorentzianBilin7_a2ExtWeylRep w⁻¹ (a2ExtWeylRep w α) q
  have hcomp : a2ExtWeylRep w⁻¹ (a2ExtWeylRep w α) = α := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, FunLike.coe_one_eq_id, id_eq]
  rw [← h, hcomp]

theorem lorentzianBilin7_simpleRefl_adj (i : Fin 5) (α q : Fin 7 → ℝ) :
    lorentzianBilin7 (a2ExtSimpleRefl i α) q = lorentzianBilin7 α (a2ExtSimpleRefl i q) := by
  have h := lorentzianBilin7_weyl_adj (a2ExtCoxeterMatrix.simple i) α q
  have hinv : (a2ExtCoxeterMatrix.simple i)⁻¹ = a2ExtCoxeterMatrix.simple i :=
    a2ExtCoxeterMatrix.toCoxeterSystem.inv_simple i
  rwa [hinv, a2ExtWeylRep_simple] at h

/-- Explicit coordinate-space simple reflections `σ_{-2}, …, σ_2` on `Fin 7 → ℝ` (repaired
Eq. (684) and exact Eqs. (685–688)). -/
theorem a2ExtSimpleRefl_coord_explicit (q : Fin 7 → ℝ) :
    a2ExtSimpleRefl 0 q = ![q 0, q 1, q 2, q 3 + q 4 + q 5 - q 6, q 4, -q 4 + q 6, q 4 + q 5] ∧
    a2ExtSimpleRefl 1 q = ![q 0, q 1, q 2, q 4, q 3, q 5, q 6] ∧
    a2ExtSimpleRefl 2 q = ![q 2 - q 4, q 1, q 0 + q 4, q 0 - q 2 + q 3 + q 4, q 4, q 5, q 6] ∧
    a2ExtSimpleRefl 3 q = ![q 1, q 0, q 2, q 3, q 4, q 5, q 6] ∧
    a2ExtSimpleRefl 4 q = ![q 0, q 2, q 1, q 3, q 4, q 5, q 6] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i
    rw [a2ExtSimpleRefl_apply, lorentzianBilin7_apply]
    fin_cases i <;>
      simp [a2ExtSimpleRoot_zero, a2ExtSimpleRoot_one, a2ExtSimpleRoot_two,
        a2ExtSimpleRoot_three, a2ExtSimpleRoot_four] <;> ring

/-- Case-1 counterexample to Eq. (684): at `q = ![0, 0, 0, 0, 0, 1, 1]`, true `σ_{-2}(q)` has
`q'_6 = q'_7 = 1` (`q'_6 + q'_7 = 2`), whereas printed Eq. (684) gives `q'_6 = q'_7 = -1` (`-2`). -/
theorem eq684_printed_counterexample :
    let q : Fin 7 → ℝ := ![0, 0, 0, 0, 0, 1, 1]
    a2ExtSimpleRefl 0 q 5 = 1 ∧ a2ExtSimpleRefl 0 q 6 = 1 ∧
      a2ExtSimpleRefl 0 q 5 + a2ExtSimpleRefl 0 q 6 = 2 ∧
      (-q 4 - q 5 : ℝ) + (q 4 - q 6) = -2 ∧
      a2ExtSimpleRefl 0 q ≠
        ![q 0, q 1, q 2, q 3 + q 4 + q 5 - q 6, q 4, -q 4 - q 5, q 4 - q 6] := by
  intro q
  rw [(a2ExtSimpleRefl_coord_explicit q).1]
  refine ⟨by norm_num [q], by norm_num [q], by norm_num [q], by norm_num [q], ?_⟩
  intro h
  have h5 := congrFun h 5
  norm_num [q] at h5

/-- Coordinate actions of `σ_a⁻¹`, `σ_h⁻¹`, and `σ_L⁻¹`, matching left-to-right composition in
Eqs. (692–695) (with Eq. (694) and Eq. (695) repaired). -/
theorem coxeter_coord_inv_explicit (q : Fin 7 → ℝ) :
    a2ExtWeylRep sigmaA⁻¹ q =
      ![q 1, q 0 + q 4, q 2 - q 4, q 0 - q 2 + q 3 + q 4, q 4, q 5, q 6] ∧
    a2ExtWeylRep sigmaH⁻¹ q =
      ![q 1, q 0 + q 3, q 2 - q 3, q 0 - q 2 + q 3 + q 4, q 3, q 5, q 6] ∧
    a2ExtWeylRep sigmaL⁻¹ q =
      ![q 1, q 0 + q 3 + q 4 + q 5 - q 6, q 2 - q 3 - q 4 - q 5 + q 6,
        q 0 - q 2 + q 3 + 2 * q 4 + q 5 - q 6, q 3 + q 4 + q 5 - q 6,
        -q 4 + q 6, q 4 + q 5] := by
  have sinv (i : Fin 5) : (a2ExtCoxeterMatrix.simple i)⁻¹ = a2ExtCoxeterMatrix.simple i :=
    a2ExtCoxeterMatrix.toCoxeterSystem.inv_simple i
  have hrA : ∀ x : Fin 7 → ℝ, a2ExtWeylRep sigmaA⁻¹ x =
      ![x 1, x 0 + x 4, x 2 - x 4, x 0 - x 2 + x 3 + x 4, x 4, x 5, x 6] := by
    intro x
    have hc := a2ExtSimpleRefl_coord_explicit x
    have hc2 := a2ExtSimpleRefl_coord_explicit (a2ExtSimpleRefl 2 x)
    have hc3 := a2ExtSimpleRefl_coord_explicit (a2ExtSimpleRefl 3 (a2ExtSimpleRefl 2 x))
    rw [sigmaA_def, mul_inv_rev, mul_inv_rev, sinv, sinv, sinv, map_mul, map_mul,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple,
      mul_apply_eq_comp, mul_apply_eq_comp, hc3.2.2.2.2, hc2.2.2.2.1, hc.2.2.1]
    ext i; fin_cases i <;> simp
  have hrH : ∀ x : Fin 7 → ℝ, a2ExtWeylRep sigmaH⁻¹ x =
      ![x 1, x 0 + x 3, x 2 - x 3, x 0 - x 2 + x 3 + x 4, x 3, x 5, x 6] := by
    intro x
    have hs : a2ExtCoxeterMatrix.simple 1 * a2ExtCoxeterMatrix.simple 2 *
        a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 4 =
        a2ExtCoxeterMatrix.simple 1 * sigmaA := by
      rw [sigmaA_def]; simp only [mul_assoc]
    rw [sigmaH_def, hs, mul_inv_rev, sinv, map_mul, mul_apply_eq_comp, a2ExtWeylRep_simple,
      hrA, (a2ExtSimpleRefl_coord_explicit x).2.1]
    ext i; fin_cases i <;> simp; ring
  have hL : a2ExtWeylRep sigmaL⁻¹ q = a2ExtWeylRep sigmaH⁻¹ (a2ExtSimpleRefl 0 q) := by
    have hs : a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 1 *
        a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 3 *
        a2ExtCoxeterMatrix.simple 4 = a2ExtCoxeterMatrix.simple 0 * sigmaH := by
      rw [sigmaH_def]; simp only [mul_assoc]
    rw [sigmaL_def, hs, mul_inv_rev, sinv, map_mul, mul_apply_eq_comp, a2ExtWeylRep_simple]
  refine ⟨hrA q, hrH q, ?_⟩
  rw [hL, hrH, (a2ExtSimpleRefl_coord_explicit q).1]
  ext i; fin_cases i <;> simp <;> ring

/-- Case-1 counterexample to Eqs. (693–694): at `q = ![0, 0, 0, 1, 1, 0, 0]`, printed `q_4` reads
`q_1 - q_3 + q_4 - q_5 = 0`, whereas `σ_h⁻¹(q)_4 = 2` (and `σ_h(q)_4 = 1`). -/
theorem eq693_694_printed_counterexample :
    let q : Fin 7 → ℝ := ![0, 0, 0, 1, 1, 0, 0]
    a2ExtWeylRep sigmaH⁻¹ q 3 = 2 ∧
      a2ExtWeylRep sigmaH q 3 = 1 ∧
      (q 0 - q 2 + q 3 - q 4 : ℝ) = 0 := by
  intro q
  have hinv := (coxeter_coord_inv_explicit q).2.1
  have hfwd : a2ExtWeylRep sigmaH q =
      a2ExtSimpleRefl 1 (a2ExtSimpleRefl 2 (a2ExtSimpleRefl 3 (a2ExtSimpleRefl 4 q))) := by
    rw [sigmaH_def, map_mul, map_mul, map_mul, a2ExtWeylRep_simple, a2ExtWeylRep_simple,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp]
  refine ⟨?_, ?_, by norm_num [q]⟩
  · rw [hinv]; norm_num [q]
  · rw [hfwd, (a2ExtSimpleRefl_coord_explicit _).2.1, (a2ExtSimpleRefl_coord_explicit _).2.2.1,
      (a2ExtSimpleRefl_coord_explicit _).2.2.2.1, (a2ExtSimpleRefl_coord_explicit _).2.2.2.2]
    norm_num [q]

/-- Case-1 counterexample to Eq. (695): at `q = ![0, 0, 0, 0, 1, 1, 1]`, printed `σ_L(q)` gets
`q'_4 = -2` (true `2`), `q'_6 = -2` (true `0`), and `q'_7 = 0` (true `2`); at
`q' = ![0, 0, 0, 0, 1, 0, 0]`, both `σ_L(q')_4` and `σ_L⁻¹(q')_4` equal `2 ≠ -2`. -/
theorem eq695_printed_counterexample :
    let q : Fin 7 → ℝ := ![0, 0, 0, 0, 1, 1, 1]
    a2ExtWeylRep sigmaL⁻¹ q 3 = 2 ∧ (q 0 - q 2 + q 3 - 2 * q 4 + q 5 - q 6 : ℝ) = -2 ∧
      a2ExtWeylRep sigmaL⁻¹ q 5 = 0 ∧ (-q 4 - q 5 : ℝ) = -2 ∧
      a2ExtWeylRep sigmaL⁻¹ q 6 = 2 ∧ (q 4 - q 6 : ℝ) = 0 ∧
    let q' : Fin 7 → ℝ := ![0, 0, 0, 0, 1, 0, 0]
    a2ExtWeylRep sigmaL q' 3 = 2 ∧ a2ExtWeylRep sigmaL⁻¹ q' 3 = 2 ∧
      (q' 0 - q' 2 + q' 3 - 2 * q' 4 + q' 5 - q' 6 : ℝ) = -2 := by
  intro q
  have hinv := (coxeter_coord_inv_explicit q).2.2
  refine ⟨?_, by norm_num [q], ?_, by norm_num [q], ?_, by norm_num [q], ?_⟩
  · rw [hinv]; norm_num [q]
  · rw [hinv]; norm_num [q]
  · rw [hinv]; norm_num [q]
  intro q'
  have hinv' := (coxeter_coord_inv_explicit q').2.2
  have hfwd : a2ExtWeylRep sigmaL q' =
      a2ExtSimpleRefl 0 (a2ExtSimpleRefl 1 (a2ExtSimpleRefl 2
        (a2ExtSimpleRefl 3 (a2ExtSimpleRefl 4 q')))) := by
    rw [sigmaL_def, map_mul, map_mul, map_mul, map_mul, a2ExtWeylRep_simple, a2ExtWeylRep_simple,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple, mul_apply_eq_comp,
      mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]
  refine ⟨?_, ?_, by norm_num [q']⟩
  · rw [hfwd, (a2ExtSimpleRefl_coord_explicit _).1, (a2ExtSimpleRefl_coord_explicit _).2.1,
      (a2ExtSimpleRefl_coord_explicit _).2.2.1, (a2ExtSimpleRefl_coord_explicit _).2.2.2.1,
      (a2ExtSimpleRefl_coord_explicit _).2.2.2.2]
    norm_num [q']
  · rw [hinv']; norm_num [q']

/-! ### Single-orbit bilateral sum `V_1(q)` (Eqs. (716–726)) -/

/-- The `n`-th orbit term `g / (w (σ_a^n α_2) · q)^2 = g / (σ_a^n(α_2) · w⁻¹(q))^2`. -/
noncomputable def affOrbTerm (g : ℝ) (w : a2ExtCoxeterMatrix.Group) (n : ℤ)
    (q : Fin 7 → ℝ) : ℝ :=
  g / (lorentzianBilin7 (a2ExtWeylRep w (a2ExtWeylRep (sigmaA ^ n) (a2ExtSimpleRoot 4))) q) ^ 2

theorem affOrbTerm_def (g : ℝ) (w : a2ExtCoxeterMatrix.Group) (n : ℤ) (q : Fin 7 → ℝ) :
    affOrbTerm g w n q =
      g / (lorentzianBilin7 (a2ExtWeylRep w (a2ExtWeylRep (sigmaA ^ n) (a2ExtSimpleRoot 4))) q) ^
        2 := (rfl)

theorem affOrbTerm_eq_dual (g : ℝ) (w : a2ExtCoxeterMatrix.Group) (n : ℤ) (q : Fin 7 → ℝ) :
    affOrbTerm g w n q = affOrbTerm g 1 n (a2ExtWeylRep w⁻¹ q) := by
  rw [affOrbTerm_def, affOrbTerm_def, lorentzianBilin7_weyl_adj, map_one,
    FunLike.coe_one_eq_id, id_eq]

/-- Explicit formula for `(σ_a^n α_2) · q` for all `n : ℤ`. -/
theorem sigmaA_zpow_alpha2_bilin (n : ℤ) (q : Fin 7 → ℝ) :
    lorentzianBilin7 (a2ExtWeylRep (sigmaA ^ n) (a2ExtSimpleRoot 4)) q =
      -(2 * ((-1 : ℝ) ^ n - 1) * q 0 - 2 * ((-1 : ℝ) ^ n + 1) * q 1 +
          (-6 * (n : ℝ) + (-1 : ℝ) ^ n - 1) * q 4 + 4 * q 2) / 4 := by
  have hs4 : a2ExtSimpleRoot 4 = a2ExtRootVec ![0, 0, 0, 0, 1] := by
    rw [a2ExtRootVec_apply_coords]
    ext i; fin_cases i <;> simp [a2ExtSimpleRoot_four]
  rw [hs4, sigmaA_zpow_eq_closed, sigmaAClosedRootVec_def, Fin.sum_univ_five]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    a2ExtSimpleRoot_zero, a2ExtSimpleRoot_one, a2ExtSimpleRoot_two, a2ExtSimpleRoot_three,
    a2ExtSimpleRoot_four, lorentzianBilin7_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [sigmaAClosedCoeffs_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- Explicit summand of `V_1(q)` from Eq. (720). -/
theorem affOrbTerm_one_eq (g : ℝ) (n : ℤ) (q : Fin 7 → ℝ) :
    affOrbTerm g 1 n q =
      16 * g /
        (2 * ((-1 : ℝ) ^ n - 1) * q 0 - 2 * ((-1 : ℝ) ^ n + 1) * q 1 +
          (-6 * (n : ℝ) + (-1 : ℝ) ^ n - 1) * q 4 + 4 * q 2) ^ 2 := by
  rw [affOrbTerm_def, map_one, FunLike.coe_one_eq_id, id_eq, sigmaA_zpow_alpha2_bilin]
  have hsq : (-(2 * ((-1 : ℝ) ^ n - 1) * q 0 - 2 * ((-1 : ℝ) ^ n + 1) * q 1 +
      (-6 * (n : ℝ) + (-1 : ℝ) ^ n - 1) * q 4 + 4 * q 2) / 4) ^ 2 =
      (2 * ((-1 : ℝ) ^ n - 1) * q 0 - 2 * ((-1 : ℝ) ^ n + 1) * q 1 +
        (-6 * (n : ℝ) + (-1 : ℝ) ^ n - 1) * q 4 + 4 * q 2) ^ 2 / 16 := by ring
  rw [hsq, div_div_eq_mul_div, mul_comm g 16]

/-- Trigonometric potential building blocks `V_{ij}` and `V_{ijk}^±` (Eq. (746)). -/
noncomputable def calV2 (q : Fin 7 → ℝ) (i j : Fin 7) : ℝ :=
  ((Real.sin (Real.pi * (q i - q j) / (3 * q 4))) ^ 2)⁻¹

/-- Shifted trigonometric three-coordinate Calogero term `V_{ijk}^±` (Eq. (746)). -/
noncomputable def calV3 (s : ℝ) (q : Fin 7 → ℝ) (i j k : Fin 7) : ℝ :=
  ((Real.sin (Real.pi * (q i - q j + s * q k) / (3 * q 4))) ^ 2)⁻¹

theorem calV2_def (q : Fin 7 → ℝ) (i j : Fin 7) :
    calV2 q i j = ((Real.sin (Real.pi * (q i - q j) / (3 * q 4))) ^ 2)⁻¹ := (rfl)

theorem calV3_def (s : ℝ) (q : Fin 7 → ℝ) (i j k : Fin 7) :
    calV3 s q i j k = ((Real.sin (Real.pi * (q i - q j + s * q k) / (3 * q 4))) ^ 2)⁻¹ := (rfl)

/-- Closed form of the single-orbit bilateral sum `V_1(q)` (Eqs. (724–726)). -/
noncomputable def affV1Closed (g : ℝ) (q : Fin 7 → ℝ) : ℝ :=
  (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV2 q 1 2 + g * calV3 (-1) q 0 2 4)

theorem affV1Closed_def (g : ℝ) (q : Fin 7 → ℝ) :
    affV1Closed g q =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV2 q 1 2 + g * calV3 (-1) q 0 2 4) := (rfl)

private lemma hasSum_int_even_odd {f : ℤ → ℝ} {a b : ℝ}
    (heven : HasSum (fun k : ℤ ↦ f (2 * k)) a) (hodd : HasSum (fun k : ℤ ↦ f (2 * k - 1)) b) :
    HasSum f (a + b) := by
  let fe : ℤ → ℝ := fun n ↦ if Even n then f n else 0
  let fo : ℤ → ℝ := fun n ↦ if Even n then 0 else f n
  have hfe : HasSum fe a := by
    have hinj : Function.Injective (fun k : ℤ ↦ 2 * k) := fun x y h ↦ by dsimp at h; omega
    rw [← hinj.hasSum_iff]
    · convert heven using 1
      ext k
      simp [fe]
    · intro n hn
      simp only [Set.mem_range, not_exists] at hn
      dsimp [fe]
      rw [ite_eq_right_iff]
      rintro ⟨k, rfl⟩
      exact absurd (by omega) (hn k)
  have hfo : HasSum fo b := by
    have hinj : Function.Injective (fun k : ℤ ↦ 2 * k - 1) := fun x y h ↦ by dsimp at h; omega
    rw [← hinj.hasSum_iff]
    · convert hodd using 1
      ext k
      dsimp [fo]
      rw [ite_eq_right_iff]
      rintro ⟨r, hr⟩
      omega
    · intro n hn
      simp only [Set.mem_range, not_exists] at hn
      dsimp [fo]
      rw [ite_eq_left_iff]
      intro hne
      rcases Int.even_or_odd n with hev | ⟨k, rfl⟩
      · exact absurd hev hne
      · exact absurd (by omega) (hn (k + 1))
  convert hfe.add hfo using 1
  ext n
  by_cases hn : Even n <;> simp [fe, fo, hn]

/-- Exact evaluation of the bilateral sum `V_1(q)` (Eqs. (724–726)) via
`Real.hasSum_inv_add_mul_pi_sq`. -/
theorem hasSum_affOrbTerm_one {g : ℝ} {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0)
    (h23 : ∀ m : ℤ, q 1 - q 2 + 3 * (m : ℝ) * q 4 ≠ 0)
    (h135 : ∀ m : ℤ, q 0 - q 2 - q 4 + 3 * (m : ℝ) * q 4 ≠ 0) :
    HasSum (fun n : ℤ ↦ affOrbTerm g 1 n q) (affV1Closed g q) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden0 : 3 * q 4 ≠ 0 := mul_ne_zero (by norm_num) hq5
  have hhz23 : ∀ m : ℤ, Real.pi * (q 1 - q 2) / (3 * q 4) + m * Real.pi ≠ 0 := by
    intro m hm
    apply h23 m
    have hm' : Real.pi * (q 1 - q 2 + 3 * (m : ℝ) * q 4) / (3 * q 4) = 0 := by
      convert hm using 1; field_simp [hq5]
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hm').resolve_right hden0)).resolve_left hpi
  have hhz135 : ∀ m : ℤ, Real.pi * (q 0 - q 2 + (-1) * q 4) / (3 * q 4) + m * Real.pi ≠ 0 := by
    intro m hm
    apply h135 m
    have hm' : Real.pi * (q 0 - q 2 - q 4 + 3 * (m : ℝ) * q 4) / (3 * q 4) = 0 := by
      convert hm using 1; field_simp [hq5]; ring
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hm').resolve_right hden0)).resolve_left hpi
  have hev : HasSum (fun k : ℤ ↦ affOrbTerm g 1 (2 * k) q)
      ((Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV2 q 1 2)) := by
    have hs := (Real.hasSum_inv_add_mul_pi_sq hhz23).mul_left (g * Real.pi ^ 2 / (9 * q 4 ^ 2))
    convert hs using 1
    · ext k
      rw [affOrbTerm_one_eq]
      have hs1 : (-1 : ℝ) ^ (2 * k) = 1 := by
        rw [_root_.zpow_mul]; norm_num
      rw [hs1]
      push_cast
      have hden : 2 * (1 - 1) * q 0 - 2 * (1 + 1) * q 1 +
          (-6 * (2 * (k : ℝ)) + 1 - 1) * q 4 + 4 * q 2 =
          -4 * (q 1 - q 2 + 3 * (k : ℝ) * q 4) := by ring
      rw [hden]
      have harg : Real.pi * (q 1 - q 2) / (3 * q 4) + (k : ℝ) * Real.pi =
          Real.pi * (q 1 - q 2 + 3 * (k : ℝ) * q 4) / (3 * q 4) := by
        field_simp [hq5]
      rw [harg]
      field_simp [hq5, hpi]
      ring
    · rw [calV2_def]; ring
  have hodd : HasSum (fun k : ℤ ↦ affOrbTerm g 1 (2 * k - 1) q)
      ((Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV3 (-1) q 0 2 4)) := by
    have hs := (Real.hasSum_inv_add_mul_pi_sq hhz135).mul_left (g * Real.pi ^ 2 / (9 * q 4 ^ 2))
    convert hs using 1
    · ext k
      rw [affOrbTerm_one_eq]
      have hs1 : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
        rw [zpow_sub₀ (by norm_num), _root_.zpow_mul]; norm_num
      rw [hs1]
      push_cast
      have hden : 2 * (-1 - 1) * q 0 - 2 * (-1 + 1) * q 1 +
          (-6 * (2 * (k : ℝ) - 1) + -1 - 1) * q 4 + 4 * q 2 =
          -4 * (q 0 - q 2 - q 4 + 3 * (k : ℝ) * q 4) := by ring
      rw [hden]
      have harg : Real.pi * (q 0 - q 2 + (-1) * q 4) / (3 * q 4) + (k : ℝ) * Real.pi =
          Real.pi * (q 0 - q 2 - q 4 + 3 * (k : ℝ) * q 4) / (3 * q 4) := by
        field_simp [hq5]; ring
      rw [harg]
      field_simp [hq5, hpi]
      ring
    · rw [calV3_def]; ring
  rw [affV1Closed_def, mul_add]
  exact hasSum_int_even_odd hev hodd

/-! ### 9-orbit invariant affine Calogero potential and permutation tables (Eqs. (730–766)) -/

/-- The nine affine Weyl group representatives appearing in Eqs. (730–738). -/
def affOrbitWords : Fin 9 → a2ExtCoxeterMatrix.Group
  | 0 => 1
  | 1 => a2ExtCoxeterMatrix.simple 2
  | 2 => a2ExtCoxeterMatrix.simple 3
  | 3 => a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 2
  | 4 => a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 3
  | 5 => a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 2
  | 6 => a2ExtCoxeterMatrix.simple 4 * a2ExtCoxeterMatrix.simple 2
  | 7 => a2ExtCoxeterMatrix.simple 4 * a2ExtCoxeterMatrix.simple 3
  | 8 => a2ExtCoxeterMatrix.simple 4 * a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 4

theorem affOrbitWords_def (i : Fin 9) :
    affOrbitWords i = match i with
      | 0 => 1
      | 1 => a2ExtCoxeterMatrix.simple 2
      | 2 => a2ExtCoxeterMatrix.simple 3
      | 3 => a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 2
      | 4 => a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 3
      | 5 => a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 2
      | 6 => a2ExtCoxeterMatrix.simple 4 * a2ExtCoxeterMatrix.simple 2
      | 7 => a2ExtCoxeterMatrix.simple 4 * a2ExtCoxeterMatrix.simple 3
      | 8 => a2ExtCoxeterMatrix.simple 4 * a2ExtCoxeterMatrix.simple 2 *
          a2ExtCoxeterMatrix.simple 4 :=
  by fin_cases i <;> rfl

/-- The affine `(A₂)_0`-invariant Calogero potential `V(q)` (Eq. (742)). -/
noncomputable def affPot (g : ℝ) (q : Fin 7 → ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * g / (9 * q 4 ^ 2)) *
    (calV2 q 0 1 + calV2 q 0 2 + calV2 q 1 2 +
      calV3 1 q 0 1 4 + calV3 (-1) q 0 1 4 +
      calV3 1 q 0 2 4 + calV3 (-1) q 0 2 4 +
      calV3 1 q 1 2 4 + calV3 (-1) q 1 2 4)

theorem affPot_def (g : ℝ) (q : Fin 7 → ℝ) :
    affPot g q =
      (2 * Real.pi ^ 2 * g / (9 * q 4 ^ 2)) *
        (calV2 q 0 1 + calV2 q 0 2 + calV2 q 1 2 +
          calV3 1 q 0 1 4 + calV3 (-1) q 0 1 4 +
          calV3 1 q 0 2 4 + calV3 (-1) q 0 2 4 +
          calV3 1 q 1 2 4 + calV3 (-1) q 1 2 4) := (rfl)

private lemma sin_sq_neg_eq (x : ℝ) : (Real.sin (-x)) ^ 2 = (Real.sin x) ^ 2 := by
  rw [Real.sin_neg, neg_sq]

private lemma calV_period_eq {a b c : ℝ} (hc : c ≠ 0) (k : ℤ) (h : a - b = (k : ℝ) * (3 * c)) :
    ((Real.sin (Real.pi * a / (3 * c))) ^ 2)⁻¹ =
      ((Real.sin (Real.pi * b / (3 * c))) ^ 2)⁻¹ := by
  have harg : Real.pi * a / (3 * c) = Real.pi * b / (3 * c) + (k : ℝ) * Real.pi := by
    field_simp [hc]
    linarith [h]
  rw [harg, Real.sin_add_int_mul_pi, mul_pow]
  have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, _root_.zpow_mul]
    norm_num
  rw [hsq, one_mul]

private lemma calV_neg_period_eq {a b c : ℝ} (hc : c ≠ 0) (k : ℤ) (h : a + b = (k : ℝ) * (3 * c)) :
    ((Real.sin (Real.pi * a / (3 * c))) ^ 2)⁻¹ =
      ((Real.sin (Real.pi * b / (3 * c))) ^ 2)⁻¹ := by
  have hev : ((Real.sin (Real.pi * (-b) / (3 * c))) ^ 2)⁻¹ =
      ((Real.sin (Real.pi * b / (3 * c))) ^ 2)⁻¹ := by
    rw [show Real.pi * (-b) / (3 * c) = -(Real.pi * b / (3 * c)) by ring, sin_sq_neg_eq]
  rw [← hev]
  exact calV_period_eq hc k (by linarith)

/-- Permutation table Eq. (752) for `σ_0` on the 9 potential building blocks. -/
theorem sigma0_calV_table {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0) :
    let q' := a2ExtSimpleRefl 2 q
    calV2 q' 0 1 = calV3 1 q 1 2 4 ∧
    calV3 1 q' 1 2 4 = calV2 q 0 1 ∧
    calV2 q' 0 2 = calV3 (-1) q 0 2 4 ∧
    calV3 (-1) q' 0 2 4 = calV2 q 0 2 ∧
    calV2 q' 1 2 = calV3 1 q 0 1 4 ∧
    calV3 1 q' 0 1 4 = calV2 q 1 2 ∧
    calV3 (-1) q' 0 1 4 = calV3 (-1) q 1 2 4 ∧
    calV3 (-1) q' 1 2 4 = calV3 (-1) q 0 1 4 ∧
    calV3 1 q' 0 2 4 = calV3 1 q 0 2 4 := by
  intro q'
  have hq' := (a2ExtSimpleRefl_coord_explicit q).2.2.1
  dsimp [q']
  rw [hq']
  simp only [calV2_def, calV3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact calV_neg_period_eq hq5 0 (by ring)
  · exact calV_neg_period_eq hq5 0 (by ring)
  · exact calV_neg_period_eq hq5 (-1) (by ring)
  · exact calV_neg_period_eq hq5 (-1) (by ring)
  · exact calV_neg_period_eq hq5 0 (by ring)
  · exact calV_neg_period_eq hq5 0 (by ring)
  · exact calV_neg_period_eq hq5 (-1) (by ring)
  · exact calV_neg_period_eq hq5 (-1) (by ring)
  · exact calV_neg_period_eq hq5 0 (by ring)

/-- Permutation table Eq. (754) for `σ_1` on the 9 potential building blocks. -/
theorem sigma1_calV_table (q : Fin 7 → ℝ) :
    let q' := a2ExtSimpleRefl 3 q
    calV2 q' 0 2 = calV2 q 1 2 ∧
    calV2 q' 1 2 = calV2 q 0 2 ∧
    calV3 1 q' 0 1 4 = calV3 (-1) q 0 1 4 ∧
    calV3 (-1) q' 0 1 4 = calV3 1 q 0 1 4 ∧
    calV3 (-1) q' 0 2 4 = calV3 (-1) q 1 2 4 ∧
    calV3 (-1) q' 1 2 4 = calV3 (-1) q 0 2 4 ∧
    calV3 1 q' 0 2 4 = calV3 1 q 1 2 4 ∧
    calV3 1 q' 1 2 4 = calV3 1 q 0 2 4 ∧
    calV2 q' 0 1 = calV2 q 0 1 := by
  intro q'
  dsimp [q']
  rw [(a2ExtSimpleRefl_coord_explicit q).2.2.2.1]
  simp only [calV2_def, calV3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    true_and]
  refine ⟨?_, ?_, ?_⟩ <;> · congr 1; rw [← sin_sq_neg_eq]; congr 2; ring

/-- Permutation table Eq. (756) for `σ_2` on the 9 potential building blocks. -/
theorem sigma2_calV_table (q : Fin 7 → ℝ) :
    let q' := a2ExtSimpleRefl 4 q
    calV2 q' 0 1 = calV2 q 0 2 ∧
    calV2 q' 0 2 = calV2 q 0 1 ∧
    calV3 1 q' 0 1 4 = calV3 1 q 0 2 4 ∧
    calV3 1 q' 0 2 4 = calV3 1 q 0 1 4 ∧
    calV3 1 q' 1 2 4 = calV3 (-1) q 1 2 4 ∧
    calV3 (-1) q' 1 2 4 = calV3 1 q 1 2 4 ∧
    calV3 (-1) q' 0 1 4 = calV3 (-1) q 0 2 4 ∧
    calV3 (-1) q' 0 2 4 = calV3 (-1) q 0 1 4 ∧
    calV2 q' 1 2 = calV2 q 1 2 := by
  intro q'
  dsimp [q']
  rw [(a2ExtSimpleRefl_coord_explicit q).2.2.2.2]
  simp only [calV2_def, calV3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    true_and]
  refine ⟨?_, ?_, ?_⟩ <;> · congr 1; rw [← sin_sq_neg_eq]; congr 2; ring

/-- Permutation table Eq. (763) for the affine Coxeter element `σ_a` and its inverse `σ_a⁻¹`. -/
theorem sigmaA_calV_table {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0) :
    (let q' := a2ExtWeylRep sigmaA q
    calV2 q' 0 1 = calV3 1 q 0 1 4 ∧
    calV3 1 q' 0 1 4 = calV2 q 0 1 ∧
    calV2 q' 0 2 = calV3 1 q 1 2 4 ∧
    calV3 1 q' 1 2 4 = calV2 q 0 2 ∧
    calV2 q' 1 2 = calV3 (-1) q 0 2 4 ∧
    calV3 (-1) q' 0 2 4 = calV2 q 1 2 ∧
    calV3 (-1) q' 1 2 4 = calV3 1 q 0 2 4 ∧
    calV3 1 q' 0 2 4 = calV3 (-1) q 1 2 4 ∧
    calV3 (-1) q' 0 1 4 = calV3 (-1) q 0 1 4) ∧
    (let q' := a2ExtWeylRep sigmaA⁻¹ q
    calV2 q' 0 1 = calV3 1 q 0 1 4 ∧
    calV3 1 q' 0 1 4 = calV2 q 0 1 ∧
    calV2 q' 0 2 = calV3 1 q 1 2 4 ∧
    calV3 1 q' 1 2 4 = calV2 q 0 2 ∧
    calV2 q' 1 2 = calV3 (-1) q 0 2 4 ∧
    calV3 (-1) q' 0 2 4 = calV2 q 1 2 ∧
    calV3 (-1) q' 1 2 4 = calV3 1 q 0 2 4 ∧
    calV3 1 q' 0 2 4 = calV3 (-1) q 1 2 4 ∧
    calV3 (-1) q' 0 1 4 = calV3 (-1) q 0 1 4) := by
  constructor
  · intro q'
    have hqA : a2ExtWeylRep sigmaA q =
        a2ExtSimpleRefl 2 (a2ExtSimpleRefl 3 (a2ExtSimpleRefl 4 q)) := by
      rw [sigmaA_def, map_mul, map_mul, a2ExtWeylRep_simple, a2ExtWeylRep_simple,
        a2ExtWeylRep_simple, mul_apply_eq_comp, mul_apply_eq_comp]
    dsimp [q']
    rw [hqA]
    have t0 := sigma0_calV_table (q := a2ExtSimpleRefl 3 (a2ExtSimpleRefl 4 q)) (by
      rw [(a2ExtSimpleRefl_coord_explicit _).2.2.2.1,
        (a2ExtSimpleRefl_coord_explicit _).2.2.2.2]; exact hq5)
    have t1 := sigma1_calV_table (a2ExtSimpleRefl 4 q)
    have t2 := sigma2_calV_table q
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [t0.1, t0.2.1, t0.2.2.1, t0.2.2.2.1, t0.2.2.2.2.1, t0.2.2.2.2.2.1,
        t0.2.2.2.2.2.2.1, t0.2.2.2.2.2.2.2.1, t0.2.2.2.2.2.2.2.2,
        t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1, t1.2.2.2.2.1, t1.2.2.2.2.2.1,
        t1.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.2,
        t2.1, t2.2.1, t2.2.2.1, t2.2.2.2.1, t2.2.2.2.2.1, t2.2.2.2.2.2.1,
        t2.2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2.2]
  · intro q'
    dsimp [q']
    rw [(coxeter_coord_inv_explicit q).1]
    simp only [calV2_def, calV3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact calV_neg_period_eq hq5 0 (by ring)
    · exact calV_neg_period_eq hq5 0 (by ring)
    · exact calV_period_eq hq5 0 (by ring)
    · exact calV_period_eq hq5 1 (by ring)
    · exact calV_period_eq hq5 1 (by ring)
    · exact calV_period_eq hq5 0 (by ring)
    · exact calV_period_eq hq5 0 (by ring)
    · exact calV_period_eq hq5 1 (by ring)
    · exact calV_neg_period_eq hq5 (-1) (by ring)

/-- Exact identity between the sum of the 9 Coxeter-orbit closed forms and `affPot` (Eq. (742)). -/
theorem sum_affV1Closed_orbitWords_eq {g : ℝ} {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0) :
    ∑ i : Fin 9, affV1Closed g (a2ExtWeylRep (affOrbitWords i)⁻¹ q) = affPot g q := by
  have sinv (i : Fin 5) : (a2ExtCoxeterMatrix.simple i)⁻¹ = a2ExtCoxeterMatrix.simple i :=
    a2ExtCoxeterMatrix.toCoxeterSystem.inv_simple i
  have h5_2 (x : Fin 7 → ℝ) : (a2ExtSimpleRefl 2 x) 4 = x 4 := by
    rw [(a2ExtSimpleRefl_coord_explicit x).2.2.1]; rfl
  have h5_3 (x : Fin 7 → ℝ) : (a2ExtSimpleRefl 3 x) 4 = x 4 := by
    rw [(a2ExtSimpleRefl_coord_explicit x).2.2.2.1]; rfl
  have h5_4 (x : Fin 7 → ℝ) : (a2ExtSimpleRefl 4 x) 4 = x 4 := by
    rw [(a2ExtSimpleRefl_coord_explicit x).2.2.2.2]; rfl
  have hq0 : affV1Closed g (a2ExtWeylRep (affOrbitWords 0)⁻¹ q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV2 q 1 2 + g * calV3 (-1) q 0 2 4) := by
    simp [affOrbitWords_def, affV1Closed_def]
  have hq1 : affV1Closed g (a2ExtWeylRep (affOrbitWords 1)⁻¹ q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV3 1 q 0 1 4 + g * calV2 q 0 2) := by
    have t0 := sigma0_calV_table hq5
    rw [affOrbitWords_def, sinv, a2ExtWeylRep_simple, affV1Closed_def, h5_2,
      t0.2.2.2.2.1, t0.2.2.2.1]
  have hq2 : affV1Closed g (a2ExtWeylRep (affOrbitWords 2)⁻¹ q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV2 q 0 2 + g * calV3 (-1) q 1 2 4) := by
    have t1 := sigma1_calV_table q
    rw [affOrbitWords_def, sinv, a2ExtWeylRep_simple, affV1Closed_def, h5_3,
      t1.2.1, t1.2.2.2.2.1]
  have hq3 : affV1Closed g (a2ExtWeylRep (affOrbitWords 3)⁻¹ q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV3 (-1) q 0 1 4 + g * calV2 q 1 2) := by
    have t1 := sigma1_calV_table q
    have t0 := sigma0_calV_table (q := a2ExtSimpleRefl 3 q) (by rw [h5_3]; exact hq5)
    rw [affOrbitWords_def, mul_inv_rev, sinv, sinv, map_mul, mul_apply_eq_comp,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, affV1Closed_def, h5_2, h5_3,
      t0.2.2.2.2.1, t0.2.2.2.1, t1.2.2.1, t1.1]
  have hq4 : affV1Closed g (a2ExtWeylRep (affOrbitWords 4)⁻¹ q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV3 (-1) q 0 2 4 + g * calV3 (-1) q 0 1 4) := by
    have t0 := sigma0_calV_table hq5
    have t1 := sigma1_calV_table (a2ExtSimpleRefl 2 q)
    rw [affOrbitWords_def, mul_inv_rev, sinv, sinv, map_mul, mul_apply_eq_comp,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, affV1Closed_def, h5_3, h5_2,
      t1.2.1, t1.2.2.2.2.1, t0.2.2.1, t0.2.2.2.2.2.2.2.1]
  have hq5' : affV1Closed g (a2ExtWeylRep (affOrbitWords 5)⁻¹ q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV3 (-1) q 1 2 4 + g * calV3 1 q 0 1 4) := by
    have t0a := sigma0_calV_table hq5
    have t1 := sigma1_calV_table (a2ExtSimpleRefl 2 q)
    have t0b := sigma0_calV_table (q := a2ExtSimpleRefl 3 (a2ExtSimpleRefl 2 q))
      (by rw [h5_3, h5_2]; exact hq5)
    rw [affOrbitWords_def]
    simp only [mul_inv_rev, sinv, map_mul, mul_apply_eq_comp, a2ExtWeylRep_simple, affV1Closed_def]
    rw [h5_2, h5_3, h5_2, t0b.2.2.2.2.1, t0b.2.2.2.1, t1.2.2.1, t1.1, t0a.2.2.2.2.2.2.1,
      t0a.2.2.2.2.1]
  have hq6 : affV1Closed g (a2ExtWeylRep (affOrbitWords 6)⁻¹ q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV3 1 q 0 2 4 + g * calV2 q 0 1) := by
    have t2 := sigma2_calV_table q
    have t0 := sigma0_calV_table (q := a2ExtSimpleRefl 4 q) (by rw [h5_4]; exact hq5)
    rw [affOrbitWords_def, mul_inv_rev, sinv, sinv, map_mul, mul_apply_eq_comp,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, affV1Closed_def, h5_2, h5_4,
      t0.2.2.2.2.1, t0.2.2.2.1, t2.2.2.1, t2.2.1]
  have hq7 : affV1Closed g (a2ExtWeylRep (affOrbitWords 7)⁻¹ q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV2 q 0 1 + g * calV3 1 q 1 2 4) := by
    have t2 := sigma2_calV_table q
    have t1 := sigma1_calV_table (a2ExtSimpleRefl 4 q)
    rw [affOrbitWords_def, mul_inv_rev, sinv, sinv, map_mul, mul_apply_eq_comp,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, affV1Closed_def, h5_3, h5_4,
      t1.2.1, t1.2.2.2.2.1, t2.2.1, t2.2.2.2.2.2.1]
  have hq8 : affV1Closed g (a2ExtWeylRep (affOrbitWords 8)⁻¹ q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * calV3 1 q 0 2 4 + g * calV3 1 q 1 2 4) := by
    have t2a := sigma2_calV_table q
    have t0 := sigma0_calV_table (q := a2ExtSimpleRefl 4 q) (by rw [h5_4]; exact hq5)
    have t2b := sigma2_calV_table (a2ExtSimpleRefl 2 (a2ExtSimpleRefl 4 q))
    rw [affOrbitWords_def]
    simp only [mul_inv_rev, sinv, map_mul, mul_apply_eq_comp, a2ExtWeylRep_simple, affV1Closed_def]
    rw [h5_4, h5_2, h5_4, t2b.2.2.2.2.2.2.2.2, t2b.2.2.2.2.2.2.2.1,
      t0.2.2.2.2.1, t0.2.2.2.2.2.2.1, t2a.2.2.1, t2a.2.2.2.2.2.1]
  have hsum9 : ∀ f : Fin 9 → ℝ,
      ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
    intro f
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) = _
    ring
  rw [hsum9, hq0, hq1, hq2, hq3, hq4, hq5', hq6, hq7, hq8, affPot_def]
  ring

/-- Convergence of the 9-orbit series Eq. (730–738) to the closed-form potential `affPot g q`
(Eq. (742)). -/
theorem hasSum_affPot_orbitWords {g : ℝ} {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0)
    (h12 : ∀ m : ℤ, q 0 - q 1 + 3 * (m : ℝ) * q 4 ≠ 0)
    (h13 : ∀ m : ℤ, q 0 - q 2 + 3 * (m : ℝ) * q 4 ≠ 0)
    (h23 : ∀ m : ℤ, q 1 - q 2 + 3 * (m : ℝ) * q 4 ≠ 0)
    (h125p : ∀ m : ℤ, q 0 - q 1 + q 4 + 3 * (m : ℝ) * q 4 ≠ 0)
    (h125m : ∀ m : ℤ, q 0 - q 1 - q 4 + 3 * (m : ℝ) * q 4 ≠ 0)
    (h135p : ∀ m : ℤ, q 0 - q 2 + q 4 + 3 * (m : ℝ) * q 4 ≠ 0)
    (h135m : ∀ m : ℤ, q 0 - q 2 - q 4 + 3 * (m : ℝ) * q 4 ≠ 0)
    (h235p : ∀ m : ℤ, q 1 - q 2 + q 4 + 3 * (m : ℝ) * q 4 ≠ 0)
    (h235m : ∀ m : ℤ, q 1 - q 2 - q 4 + 3 * (m : ℝ) * q 4 ≠ 0) :
    HasSum (fun n : ℤ ↦ ∑ i : Fin 9, affOrbTerm g (affOrbitWords i) n q) (affPot g q) := by
  have sinv (i : Fin 5) : (a2ExtCoxeterMatrix.simple i)⁻¹ = a2ExtCoxeterMatrix.simple i :=
    a2ExtCoxeterMatrix.toCoxeterSystem.inv_simple i
  have hi : ∀ i : Fin 9,
      HasSum (fun n : ℤ ↦ affOrbTerm g (affOrbitWords i) n q)
        (affV1Closed g (a2ExtWeylRep (affOrbitWords i)⁻¹ q)) := by
    intro i
    have hd : (fun n : ℤ ↦ affOrbTerm g (affOrbitWords i) n q) =
        fun n : ℤ ↦ affOrbTerm g 1 n (a2ExtWeylRep (affOrbitWords i)⁻¹ q) :=
      funext fun n ↦ affOrbTerm_eq_dual g (affOrbitWords i) n q
    rw [hd]
    fin_cases i
    · rw [affOrbitWords_def, inv_one, map_one, FunLike.coe_one_eq_id, id_eq]
      exact hasSum_affOrbTerm_one hq5 h23 h135m
    · rw [affOrbitWords_def, sinv, a2ExtWeylRep_simple, (a2ExtSimpleRefl_coord_explicit q).2.2.1]
      apply hasSum_affOrbTerm_one (by simpa using hq5)
      · intro m hm; apply h125p (-m); dsimp at hm ⊢; push_cast; linarith
      · intro m hm; apply h13 (1 - m); dsimp at hm ⊢; push_cast; linarith
    · rw [affOrbitWords_def, sinv, a2ExtWeylRep_simple, (a2ExtSimpleRefl_coord_explicit q).2.2.2.1]
      apply hasSum_affOrbTerm_one (by simpa using hq5)
      · intro m hm; apply h13 m; dsimp at hm ⊢; linarith
      · intro m hm; apply h235m m; dsimp at hm ⊢; linarith
    · rw [affOrbitWords_def, mul_inv_rev, sinv, sinv, map_mul, mul_apply_eq_comp,
        a2ExtWeylRep_simple, a2ExtWeylRep_simple, (a2ExtSimpleRefl_coord_explicit q).2.2.2.1,
        (a2ExtSimpleRefl_coord_explicit _).2.2.1]
      apply hasSum_affOrbTerm_one (by simpa using hq5)
      · intro m hm; apply h125m m; dsimp at hm ⊢; linarith
      · intro m hm; apply h23 (1 - m); dsimp at hm ⊢; push_cast; linarith
    · rw [affOrbitWords_def, mul_inv_rev, sinv, sinv, map_mul, mul_apply_eq_comp,
        a2ExtWeylRep_simple, a2ExtWeylRep_simple, (a2ExtSimpleRefl_coord_explicit q).2.2.1,
        (a2ExtSimpleRefl_coord_explicit _).2.2.2.1]
      apply hasSum_affOrbTerm_one (by simpa using hq5)
      · intro m hm; apply h135m (1 - m); dsimp at hm ⊢; push_cast; linarith
      · intro m hm; apply h125m (1 - m); dsimp at hm ⊢; push_cast; linarith
    · rw [affOrbitWords_def]
      simp only [mul_inv_rev, sinv, map_mul, mul_apply_eq_comp, a2ExtWeylRep_simple]
      rw [(a2ExtSimpleRefl_coord_explicit q).2.2.1, (a2ExtSimpleRefl_coord_explicit _).2.2.2.1,
        (a2ExtSimpleRefl_coord_explicit _).2.2.1]
      apply hasSum_affOrbTerm_one (by simpa using hq5)
      · intro m hm; apply h235m (1 - m); dsimp at hm ⊢; push_cast; linarith
      · intro m hm; apply h125p (m - 1); dsimp at hm ⊢; push_cast; linarith
    · rw [affOrbitWords_def, mul_inv_rev, sinv, sinv, map_mul, mul_apply_eq_comp,
        a2ExtWeylRep_simple, a2ExtWeylRep_simple, (a2ExtSimpleRefl_coord_explicit q).2.2.2.2,
        (a2ExtSimpleRefl_coord_explicit _).2.2.1]
      apply hasSum_affOrbTerm_one (by simpa using hq5)
      · intro m hm; apply h135p (-m); dsimp at hm ⊢; push_cast; linarith
      · intro m hm; apply h12 (1 - m); dsimp at hm ⊢; push_cast; linarith
    · rw [affOrbitWords_def, mul_inv_rev, sinv, sinv, map_mul, mul_apply_eq_comp,
        a2ExtWeylRep_simple, a2ExtWeylRep_simple, (a2ExtSimpleRefl_coord_explicit q).2.2.2.2,
        (a2ExtSimpleRefl_coord_explicit _).2.2.2.1]
      apply hasSum_affOrbTerm_one (by simpa using hq5)
      · intro m hm; apply h12 m; dsimp at hm ⊢; linarith
      · intro m hm; apply h235p (-m); dsimp at hm ⊢; push_cast; linarith
    · rw [affOrbitWords_def]
      simp only [mul_inv_rev, sinv, map_mul, mul_apply_eq_comp, a2ExtWeylRep_simple]
      rw [(a2ExtSimpleRefl_coord_explicit q).2.2.2.2, (a2ExtSimpleRefl_coord_explicit _).2.2.1,
        (a2ExtSimpleRefl_coord_explicit _).2.2.2.2]
      apply hasSum_affOrbTerm_one (by simpa using hq5)
      · intro m hm; apply h135p m; dsimp at hm ⊢; linarith
      · intro m hm; apply h235p (m - 1); dsimp at hm ⊢; push_cast; linarith
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin 9))) fun i _ ↦ hi i
  simpa only [Finset.sum_apply, sum_affV1Closed_orbitWords_eq hq5] using hsum

/-- Full `(A₂)_0`-affine Weyl group invariance of `affPot g` on the subgroup `⟨σ_0, σ_1, σ_2⟩`
(Eq. (751–766)). -/
theorem affPot_affineWeyl_invariant (w : a2ExtCoxeterMatrix.Group)
    (hw : w ∈ Subgroup.closure
      {a2ExtCoxeterMatrix.simple 2, a2ExtCoxeterMatrix.simple 3, a2ExtCoxeterMatrix.simple 4})
    (g : ℝ) {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0) :
    affPot g (a2ExtWeylRep w q) = affPot g q := by
  have h5_2 (x : Fin 7 → ℝ) : (a2ExtSimpleRefl 2 x) 4 = x 4 := by
    rw [(a2ExtSimpleRefl_coord_explicit x).2.2.1]; rfl
  have h5_3 (x : Fin 7 → ℝ) : (a2ExtSimpleRefl 3 x) 4 = x 4 := by
    rw [(a2ExtSimpleRefl_coord_explicit x).2.2.2.1]; rfl
  have h5_4 (x : Fin 7 → ℝ) : (a2ExtSimpleRefl 4 x) 4 = x 4 := by
    rw [(a2ExtSimpleRefl_coord_explicit x).2.2.2.2]; rfl
  have hgen : ∀ (w : a2ExtCoxeterMatrix.Group),
      w ∈ Subgroup.closure
        {a2ExtCoxeterMatrix.simple 2, a2ExtCoxeterMatrix.simple 3, a2ExtCoxeterMatrix.simple 4} →
      ∀ (x : Fin 7 → ℝ), (a2ExtWeylRep w x) 4 = x 4 ∧
        (x 4 = q 4 → affPot g (a2ExtWeylRep w x) = affPot g x) := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem u hu =>
      intro x
      rcases hu with rfl | rfl | rfl
      · rw [a2ExtWeylRep_simple]
        refine ⟨h5_2 x, fun hx5 ↦ ?_⟩
        have t0 := sigma0_calV_table (hx5.symm ▸ hq5)
        simp only [affPot_def, h5_2, t0.1, t0.2.1, t0.2.2.1, t0.2.2.2.1, t0.2.2.2.2.1,
          t0.2.2.2.2.2.1, t0.2.2.2.2.2.2.1, t0.2.2.2.2.2.2.2.1, t0.2.2.2.2.2.2.2.2]
        ring
      · rw [a2ExtWeylRep_simple]
        refine ⟨h5_3 x, fun _ ↦ ?_⟩
        have t1 := sigma1_calV_table x
        simp only [affPot_def, h5_3, t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1, t1.2.2.2.2.1,
          t1.2.2.2.2.2.1, t1.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.2]
        ring
      · rw [a2ExtWeylRep_simple]
        refine ⟨h5_4 x, fun _ ↦ ?_⟩
        have t2 := sigma2_calV_table x
        simp only [affPot_def, h5_4, t2.1, t2.2.1, t2.2.2.1, t2.2.2.2.1, t2.2.2.2.2.1,
          t2.2.2.2.2.2.1, t2.2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2.2]
        ring
    | one => intro x; simp
    | mul u v _ _ ihu ihv =>
      intro x
      rw [map_mul, mul_apply_eq_comp]
      obtain ⟨hv5, hvpot⟩ := ihv x
      obtain ⟨hu5, hupot⟩ := ihu (a2ExtWeylRep v x)
      refine ⟨hu5.trans hv5, fun hx5 ↦ ?_⟩
      exact (hupot (hv5.trans hx5)).trans (hvpot hx5)
    | inv u _ ihu =>
      intro x
      have hcomp : a2ExtWeylRep u (a2ExtWeylRep u⁻¹ x) = x := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          FunLike.coe_one_eq_id, id_eq]
      obtain ⟨hu5, hupot⟩ := ihu (a2ExtWeylRep u⁻¹ x)
      have h5inv : (a2ExtWeylRep u⁻¹ x) 4 = x 4 := by
        rw [← hu5, hcomp]
      refine ⟨h5inv, fun hx5 ↦ ?_⟩
      have hp := hupot (h5inv.trans hx5)
      rw [hcomp] at hp
      exact hp.symm
  exact (hgen w hw q).2 rfl

/-! ### Infinite-`q₅` rational Calogero limit (Eq. (772)) -/

private lemma calV2_scaled_tendsto {d : ℝ} (hd : d ≠ 0) (l : Filter ℝ)
    (hinv : Tendsto (fun t : ℝ ↦ t⁻¹) l (𝓝 0)) (hne : ∀ᶠ t : ℝ in l, t ≠ 0) :
    Tendsto (fun t : ℝ ↦ (Real.pi ^ 2 / (9 * t ^ 2)) * ((Real.sin (Real.pi * d / (3 * t))) ^ 2)⁻¹)
      l (𝓝 (d⁻¹ ^ 2)) := by
  have harg_lim : Tendsto (fun t : ℝ ↦ Real.pi * d / (3 * t)) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : (fun t : ℝ ↦ Real.pi * d / (3 * t)) = fun t ↦ (Real.pi * d / 3) * t⁻¹ := by
        ext t; ring
      rw [h0, show (0 : ℝ) = (Real.pi * d / 3) * 0 by ring]
      exact tendsto_const_nhds.mul hinv
    · filter_upwards [hne] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hd) (mul_ne_zero (by norm_num) ht)
  have hsin_div : Tendsto (fun t : ℝ ↦ Real.sin (Real.pi * d / (3 * t)) /
      (Real.pi * d / (3 * t))) l (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp harg_lim
  have hratio : Tendsto (fun t : ℝ ↦ d⁻¹ ^ 2 *
      ((Real.sin (Real.pi * d / (3 * t)) / (Real.pi * d / (3 * t))) ^ 2)⁻¹) l
      (𝓝 (d⁻¹ ^ 2 * ((1 : ℝ) ^ 2)⁻¹)) :=
    tendsto_const_nhds.mul ((hsin_div.pow 2).inv₀ (by norm_num))
  rw [one_pow, inv_one, mul_one] at hratio
  refine hratio.congr' ?_
  filter_upwards [hne] with t ht
  field_simp [ht, hd, Real.pi_ne_zero]
  ring

private lemma calV3_scaled_tendsto (s d : ℝ) (hs : s = 1 ∨ s = -1) (l : Filter ℝ)
    (hinv : Tendsto (fun t : ℝ ↦ t⁻¹) l (𝓝 0)) (hne : ∀ᶠ t : ℝ in l, t ≠ 0) :
    Tendsto (fun t : ℝ ↦
        (Real.pi ^ 2 / (9 * t ^ 2)) *
          ((Real.sin (Real.pi * (d + s * t) / (3 * t))) ^ 2)⁻¹)
      l (𝓝 0) := by
  have hpref : Tendsto (fun t : ℝ ↦ Real.pi ^ 2 / (9 * t ^ 2)) l (𝓝 0) := by
    have h0 : (fun t : ℝ ↦ Real.pi ^ 2 / (9 * t ^ 2)) =
        fun t ↦ (Real.pi ^ 2 / 9) * (t⁻¹) ^ 2 := by
      ext t; ring
    rw [h0, show (0 : ℝ) = (Real.pi ^ 2 / 9) * (0 : ℝ) ^ 2 by ring]
    exact tendsto_const_nhds.mul (hinv.pow 2)
  have harg : Tendsto (fun t : ℝ ↦ Real.pi * d / (3 * t) + s * (Real.pi / 3)) l
      (𝓝 (s * (Real.pi / 3))) := by
    have hmul : Tendsto (fun t : ℝ ↦ Real.pi * d / (3 * t)) l (𝓝 0) := by
      rw [show (fun t : ℝ ↦ Real.pi * d / (3 * t)) = fun t ↦ (Real.pi * d / 3) * t⁻¹ by ext t; ring]
      simpa using (tendsto_const_nhds (x := Real.pi * d / 3)).mul hinv
    simpa using hmul.add (tendsto_const_nhds (x := s * (Real.pi / 3)))
  have hsin_sq : (Real.sin (s * (Real.pi / 3))) ^ 2 ≠ 0 := by
    rcases hs with rfl | rfl
    · rw [one_mul, Real.sin_pi_div_three]; norm_num
    · rw [neg_one_mul, Real.sin_neg, Real.sin_pi_div_three]; norm_num
  have hval : Tendsto (fun t : ℝ ↦
      ((Real.sin (Real.pi * d / (3 * t) + s * (Real.pi / 3))) ^ 2)⁻¹) l
      (𝓝 (((Real.sin (s * (Real.pi / 3))) ^ 2)⁻¹)) :=
    ((Real.continuous_sin.continuousAt.tendsto.comp harg).pow 2).inv₀ hsin_sq
  have hprod := hpref.mul hval
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hne] with t ht
  congr 2
  have hpi : Real.pi * (d + s * t) / (3 * t) =
      Real.pi * d / (3 * t) + s * (Real.pi / 3) := by
    field_simp [ht]
  rw [hpi]

private lemma affPot_tendsto_filter (g q₁ q₂ q₃ q₄ q₆ q₇ : ℝ)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (l : Filter ℝ) (hinv : Tendsto (fun t : ℝ ↦ t⁻¹) l (𝓝 0))
    (hne : ∀ᶠ t : ℝ in l, t ≠ 0) :
    Tendsto (fun q₅ : ℝ ↦ affPot g ![q₁, q₂, q₃, q₄, q₅, q₆, q₇]) l
      (𝓝 (2 * g * ((q₁ - q₂)⁻¹ ^ 2 + (q₁ - q₃)⁻¹ ^ 2 + (q₂ - q₃)⁻¹ ^ 2))) := by
  have h12' := calV2_scaled_tendsto (sub_ne_zero.mpr h12) l hinv hne
  have h13' := calV2_scaled_tendsto (sub_ne_zero.mpr h13) l hinv hne
  have h23' := calV2_scaled_tendsto (sub_ne_zero.mpr h23) l hinv hne
  have h12p := calV3_scaled_tendsto 1 (q₁ - q₂) (Or.inl rfl) l hinv hne
  have h12m := calV3_scaled_tendsto (-1) (q₁ - q₂) (Or.inr rfl) l hinv hne
  have h13p := calV3_scaled_tendsto 1 (q₁ - q₃) (Or.inl rfl) l hinv hne
  have h13m := calV3_scaled_tendsto (-1) (q₁ - q₃) (Or.inr rfl) l hinv hne
  have h23p := calV3_scaled_tendsto 1 (q₂ - q₃) (Or.inl rfl) l hinv hne
  have h23m := calV3_scaled_tendsto (-1) (q₂ - q₃) (Or.inr rfl) l hinv hne
  have hsum := (((((((h12'.add h13').add h23').add h12p).add h12m).add h13p).add h13m).add
    h23p).add h23m
  have hlim : (q₁ - q₂)⁻¹ ^ 2 + (q₁ - q₃)⁻¹ ^ 2 + (q₂ - q₃)⁻¹ ^ 2 +
      0 + 0 + 0 + 0 + 0 + 0 =
      (q₁ - q₂)⁻¹ ^ 2 + (q₁ - q₃)⁻¹ ^ 2 + (q₂ - q₃)⁻¹ ^ 2 := by ring
  rw [hlim] at hsum
  have hmul := tendsto_const_nhds.mul hsum (a := 2 * g)
  refine hmul.congr ?_
  intro q₅
  simp only [affPot_def, calV2_def, calV3_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Infinite limit `q₅ → +∞` recovering the `A₂` rational Calogero potential (Eq. (772)). -/
theorem affPot_tendsto_atTop (g q₁ q₂ q₃ q₄ q₆ q₇ : ℝ)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    Tendsto (fun q₅ : ℝ ↦ affPot g ![q₁, q₂, q₃, q₄, q₅, q₆, q₇]) atTop
      (𝓝 (2 * g * ((q₁ - q₂)⁻¹ ^ 2 + (q₁ - q₃)⁻¹ ^ 2 + (q₂ - q₃)⁻¹ ^ 2))) :=
  affPot_tendsto_filter g q₁ q₂ q₃ q₄ q₆ q₇ h12 h13 h23 atTop tendsto_inv_atTop_zero
    (eventually_ne_atTop 0)

/-- Infinite limit `q₅ → -∞` recovering the `A₂` rational Calogero potential (Eq. (772)). -/
theorem affPot_tendsto_atBot (g q₁ q₂ q₃ q₄ q₆ q₇ : ℝ)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    Tendsto (fun q₅ : ℝ ↦ affPot g ![q₁, q₂, q₃, q₄, q₅, q₆, q₇]) atBot
      (𝓝 (2 * g * ((q₁ - q₂)⁻¹ ^ 2 + (q₁ - q₃)⁻¹ ^ 2 + (q₂ - q₃)⁻¹ ^ 2))) :=
  affPot_tendsto_filter g q₁ q₂ q₃ q₄ q₆ q₇ h12 h13 h23 atBot tendsto_inv_atBot_zero
    (eventually_ne_atBot 0)

/-! ### Affine level-5 Diophantine–orbit correspondence and Case-1 errata (Eqs. (788–798)) -/

/-- Individual term `v_{lmn}` of the Diophantine potential sum `V_D(q)` for `p = q = 0`. -/
noncomputable def affVD (l m n : ℤ) (q : Fin 7 → ℝ) : ℝ :=
  ((lorentzianBilin7 (a2ExtRootVec ![0, 0, l, m, n]) q) ^ 2)⁻¹

/-- Individual term `v_i(n)` (with `g = 1`) of the orbit-sum potential `V_C(q)`. -/
noncomputable def affVC (i : Fin 9) (k : ℤ) (q : Fin 7 → ℝ) : ℝ :=
  affOrbTerm 1 (affOrbitWords i) k q

/-- Rational pair terms `v_{ij}` and shifted pair terms `v_{ijk}^±(n)` (Eq. (783)). -/
noncomputable def affRatV2 (q : Fin 7 → ℝ) (i j : Fin 7) : ℝ :=
  ((q i - q j) ^ 2)⁻¹

/-- Shifted rational three-coordinate Calogero term `v_{ijk}^±(n)` (Eq. (783)). -/
noncomputable def affRatV3 (s : ℝ) (q : Fin 7 → ℝ) (i j k : Fin 7) (n : ℤ) : ℝ :=
  ((q i - q j + s * (n : ℝ) * q k) ^ 2)⁻¹

theorem affVD_def (l m n : ℤ) (q : Fin 7 → ℝ) :
    affVD l m n q = ((lorentzianBilin7 (a2ExtRootVec ![0, 0, l, m, n]) q) ^ 2)⁻¹ := (rfl)

theorem affVC_def (i : Fin 9) (k : ℤ) (q : Fin 7 → ℝ) :
    affVC i k q = affOrbTerm 1 (affOrbitWords i) k q := (rfl)

theorem affRatV2_def (q : Fin 7 → ℝ) (i j : Fin 7) :
    affRatV2 q i j = ((q i - q j) ^ 2)⁻¹ := (rfl)

theorem affRatV3_def (s : ℝ) (q : Fin 7 → ℝ) (i j k : Fin 7) (n : ℤ) :
    affRatV3 s q i j k n = ((q i - q j + s * (n : ℝ) * q k) ^ 2)⁻¹ := (rfl)

private lemma sigmaA_alpha2_small_vec :
    a2ExtWeylRep (sigmaA ^ (0 : ℤ)) (a2ExtSimpleRoot 4) = a2ExtRootVec ![0, 0, 0, 0, 1] ∧
    a2ExtWeylRep (sigmaA ^ (1 : ℤ)) (a2ExtSimpleRoot 4) = a2ExtRootVec ![0, 0, -2, -1, -1] ∧
    a2ExtWeylRep (sigmaA ^ (-1 : ℤ)) (a2ExtSimpleRoot 4) = a2ExtRootVec ![0, 0, 1, 2, 2] ∧
    a2ExtWeylRep (sigmaA ^ (2 : ℤ)) (a2ExtSimpleRoot 4) = a2ExtRootVec ![0, 0, -3, -3, -2] ∧
    a2ExtWeylRep (sigmaA ^ (-2 : ℤ)) (a2ExtSimpleRoot 4) = a2ExtRootVec ![0, 0, 3, 3, 4] ∧
    a2ExtWeylRep (sigmaA ^ (3 : ℤ)) (a2ExtSimpleRoot 4) = a2ExtRootVec ![0, 0, -5, -4, -4] ∧
    a2ExtWeylRep (sigmaA ^ (-3 : ℤ)) (a2ExtSimpleRoot 4) = a2ExtRootVec ![0, 0, 4, 5, 5] := by
  have h0 : a2ExtSimpleRoot 4 = a2ExtRootVec ![0, 0, 0, 0, 1] := by
    rw [a2ExtRootVec_apply_coords]; ext i; fin_cases i <;> simp [a2ExtSimpleRoot_four]
  have hclose : ∀ (k : ℤ) (l m n : ℤ),
      sigmaAClosedCoeffs k 0 0 0 0 1 = ![(0 : ℚ), 0, (l : ℚ), (m : ℚ), (n : ℚ)] →
      a2ExtWeylRep (sigmaA ^ k) (a2ExtSimpleRoot 4) = a2ExtRootVec ![0, 0, l, m, n] := by
    intro k l m n hc
    rw [h0, sigmaA_zpow_eq_closed, sigmaAClosedRootVec_def, hc, a2ExtRootVec_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    fin_cases i <;> simp
  refine ⟨by rw [zpow_zero, map_one, FunLike.coe_one_eq_id, id_eq, h0],
    hclose 1 (-2) (-1) (-1) (by rw [sigmaAClosedCoeffs_def]; norm_num),
    hclose (-1) 1 2 2 (by rw [sigmaAClosedCoeffs_def]; norm_num),
    hclose 2 (-3) (-3) (-2) (by rw [sigmaAClosedCoeffs_def]; norm_num),
    hclose (-2) 3 3 4 (by rw [sigmaAClosedCoeffs_def]; norm_num),
    hclose 3 (-5) (-4) (-4) (by rw [sigmaAClosedCoeffs_def]; norm_num),
    hclose (-3) 4 5 5 (by rw [sigmaAClosedCoeffs_def]; norm_num)⟩

private def affWordFn (i : Fin 9) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let s2 := fun u : ℤ × ℤ × ℤ ↦ (u.2.1 + u.2.2 - u.1, u.2.1, u.2.2)
  let s3 := fun u : ℤ × ℤ × ℤ ↦ (u.1, u.1 + u.2.2 - u.2.1, u.2.2)
  let s4 := fun u : ℤ × ℤ × ℤ ↦ (u.1, u.2.1, u.1 + u.2.1 - u.2.2)
  match i with
  | 0 => t
  | 1 => s2 t
  | 2 => s3 t
  | 3 => s3 (s2 t)
  | 4 => s2 (s3 t)
  | 5 => s2 (s3 (s2 t))
  | 6 => s4 (s2 t)
  | 7 => s4 (s3 t)
  | 8 => s4 (s2 (s4 t))

private lemma affWordFn_rootVec (i : Fin 9) (t : ℤ × ℤ × ℤ) :
    a2ExtWeylRep (affOrbitWords i) (a2ExtRootVec ![0, 0, t.1, t.2.1, t.2.2]) =
      a2ExtRootVec ![0, 0, (affWordFn i t).1, (affWordFn i t).2.1, (affWordFn i t).2.2] := by
  have hs2 (l m n : ℤ) :
      a2ExtSimpleRefl 2 (a2ExtRootVec ![0, 0, l, m, n]) =
        a2ExtRootVec ![0, 0, m + n - l, m, n] := by
    simpa [add_assoc] using (a2ExtSimpleRefl_coords 0 0 l m n).2.2.1
  have hs3 (l m n : ℤ) :
      a2ExtSimpleRefl 3 (a2ExtRootVec ![0, 0, l, m, n]) =
        a2ExtRootVec ![0, 0, l, l + n - m, n] :=
    (a2ExtSimpleRefl_coords 0 0 l m n).2.2.2.1
  have hs4 (l m n : ℤ) :
      a2ExtSimpleRefl 4 (a2ExtRootVec ![0, 0, l, m, n]) =
        a2ExtRootVec ![0, 0, l, m, l + m - n] :=
    (a2ExtSimpleRefl_coords 0 0 l m n).2.2.2.2
  fin_cases i
  · simp [affOrbitWords_def, affWordFn]
  · simp [affOrbitWords_def, affWordFn, hs2]
  · simp [affOrbitWords_def, affWordFn, hs3]
  · simp [affOrbitWords_def, affWordFn, map_mul, mul_apply_eq_comp, hs2, hs3]
  · simp [affOrbitWords_def, affWordFn, map_mul, mul_apply_eq_comp, hs2, hs3]
  · simp [affOrbitWords_def, affWordFn, map_mul, mul_apply_eq_comp, hs2, hs3]
  · simp [affOrbitWords_def, affWordFn, map_mul, mul_apply_eq_comp, hs2, hs4]
  · simp [affOrbitWords_def, affWordFn, map_mul, mul_apply_eq_comp, hs3, hs4]
  · simp [affOrbitWords_def, affWordFn, map_mul, mul_apply_eq_comp, hs2, hs4]

private lemma affVD_neg_vec (l m n : ℤ) (q : Fin 7 → ℝ) :
    ((lorentzianBilin7 (a2ExtRootVec ![(0 : ℤ), 0, -l, -m, -n]) q) ^ 2)⁻¹ = affVD l m n q := by
  rw [affVD_def, a2ExtRootVec_apply_coords, a2ExtRootVec_apply_coords,
    lorentzianBilin7_apply, lorentzianBilin7_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero,
    Int.cast_neg]
  congr 1
  push_cast
  ring

private lemma affVD_eval_coords (l m n : ℤ) (q : Fin 7 → ℝ) :
    affVD l m n q = (((m - l : ℤ) : ℝ) * q 0 + ((n - m : ℤ) : ℝ) * q 1 +
      ((l - n : ℤ) : ℝ) * q 2 - (l : ℝ) * q 4)⁻¹ ^ 2 := by
  rw [affVD_def, a2ExtRootVec_apply_coords, lorentzianBilin7_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero,
    Int.cast_sub, Int.cast_neg]
  rw [inv_pow]
  congr 2
  push_cast
  ring

private lemma affVC_pos_step (i : Fin 9) (k l m n : ℤ) (t : ℤ × ℤ × ℤ)
    (hk : a2ExtWeylRep (sigmaA ^ k) (a2ExtSimpleRoot 4) =
      a2ExtRootVec ![0, 0, t.1, t.2.1, t.2.2])
    (heq : affWordFn i t = (l, m, n)) (q : Fin 7 → ℝ) :
    affVD l m n q = affVC i k q := by
  rw [affVC_def, affOrbTerm_def, hk, affWordFn_rootVec, heq, affVD_def, one_div]

private lemma affVC_neg_step (i : Fin 9) (k l m n : ℤ) (t : ℤ × ℤ × ℤ)
    (hk : a2ExtWeylRep (sigmaA ^ k) (a2ExtSimpleRoot 4) =
      a2ExtRootVec ![0, 0, t.1, t.2.1, t.2.2])
    (heq : affWordFn i t = (-l, -m, -n)) (q : Fin 7 → ℝ) :
    affVD l m n q = affVC i k q := by
  rw [affVC_def, affOrbTerm_def, hk, affWordFn_rootVec, heq, one_div, affVD_neg_vec]

private lemma aff_vd_rat_v2 (l m n : ℤ) (a b : Fin 7) (q : Fin 7 → ℝ)
    (hlin : ((m - l : ℤ) : ℝ) * q 0 + ((n - m : ℤ) : ℝ) * q 1 +
      ((l - n : ℤ) : ℝ) * q 2 - (l : ℝ) * q 4 = q a - q b ∨
      ((m - l : ℤ) : ℝ) * q 0 + ((n - m : ℤ) : ℝ) * q 1 +
      ((l - n : ℤ) : ℝ) * q 2 - (l : ℝ) * q 4 = -(q a - q b)) :
    affVD l m n q = affRatV2 q a b := by
  rw [affVD_eval_coords, affRatV2_def, inv_pow]
  rcases hlin with h | h <;> rw [h]
  rw [neg_sq]

private lemma aff_vd_rat_v3 (l m n : ℤ) (s : ℝ) (a b c : Fin 7) (r : ℤ) (q : Fin 7 → ℝ)
    (hlin : ((m - l : ℤ) : ℝ) * q 0 + ((n - m : ℤ) : ℝ) * q 1 +
      ((l - n : ℤ) : ℝ) * q 2 - (l : ℝ) * q 4 = q a - q b + s * (r : ℝ) * q c ∨
      ((m - l : ℤ) : ℝ) * q 0 + ((n - m : ℤ) : ℝ) * q 1 +
      ((l - n : ℤ) : ℝ) * q 2 - (l : ℝ) * q 4 = -(q a - q b + s * (r : ℝ) * q c)) :
    affVD l m n q = affRatV3 s q a b c r := by
  rw [affVD_eval_coords, affRatV3_def, inv_pow]
  rcases hlin with h | h <;> rw [h]
  rw [neg_sq]

/-- Exact affine level-5 Diophantine–orbit correspondence (all 30 solutions of Eq. (126) with
`p = q = 0` and `0 ≤ l, m, n ≤ 5` from Eqs. (788–798), with `v_{122}` and `v_{233}` repaired). -/
theorem aff_level5_correspondence (q : Fin 7 → ℝ) :
    (affVD 0 0 1 q = affVC 0 0 q ∧ affVC 0 0 q = affRatV2 q 1 2) ∧
    (affVD 0 1 0 q = affVC 7 0 q ∧ affVC 7 0 q = affRatV2 q 0 1) ∧
    (affVD 0 1 1 q = affVC 2 0 q ∧ affVC 2 0 q = affRatV2 q 0 2) ∧
    (affVD 1 0 0 q = affVC 6 0 q ∧ affVC 6 0 q = affRatV3 1 q 0 2 4 1) ∧
    (affVD 1 0 1 q = affVC 1 0 q ∧ affVC 1 0 q = affRatV3 1 q 0 1 4 1) ∧
    (affVD 1 1 0 q = affVC 8 1 q ∧ affVC 8 1 q = affRatV3 1 q 1 2 4 1) ∧
    (affVD 1 1 2 q = affVC 2 (-1) q ∧ affVC 2 (-1) q = affRatV3 (-1) q 1 2 4 1) ∧
    (affVD 1 2 1 q = affVC 3 0 q ∧ affVC 3 0 q = affRatV3 (-1) q 0 1 4 1) ∧
    (affVD 1 2 2 q = affVC 0 (-1) q ∧ affVC 0 (-1) q = affRatV3 (-1) q 0 2 4 1) ∧
    (affVD 2 1 1 q = affVC 4 0 q ∧ affVC 4 0 q = affRatV3 1 q 0 2 4 2) ∧
    (affVD 2 1 2 q = affVC 4 (-1) q ∧ affVC 4 (-1) q = affRatV3 1 q 0 1 4 2) ∧
    (affVD 2 2 1 q = affVC 5 0 q ∧ affVC 5 0 q = affRatV3 1 q 1 2 4 2) ∧
    (affVD 2 2 3 q = affVC 8 (-1) q ∧ affVC 8 (-1) q = affRatV3 (-1) q 1 2 4 2) ∧
    (affVD 2 3 2 q = affVC 5 (-1) q ∧ affVC 5 (-1) q = affRatV3 (-1) q 0 1 4 2) ∧
    (affVD 2 3 3 q = affVC 6 2 q ∧ affVC 6 2 q = affRatV3 (-1) q 0 2 4 2) ∧
    (affVD 3 2 2 q = affVC 2 2 q ∧ affVC 2 2 q = affRatV3 1 q 0 2 4 3) ∧
    (affVD 3 2 3 q = affVC 7 2 q ∧ affVC 7 2 q = affRatV3 1 q 0 1 4 3) ∧
    (affVD 3 3 2 q = affVC 0 2 q ∧ affVC 0 2 q = affRatV3 1 q 1 2 4 3) ∧
    (affVD 3 3 4 q = affVC 0 (-2) q ∧ affVC 0 (-2) q = affRatV3 (-1) q 1 2 4 3) ∧
    (affVD 3 4 3 q = affVC 7 (-2) q ∧ affVC 7 (-2) q = affRatV3 (-1) q 0 1 4 3) ∧
    (affVD 3 4 4 q = affVC 2 (-2) q ∧ affVC 2 (-2) q = affRatV3 (-1) q 0 2 4 3) ∧
    (affVD 4 3 3 q = affVC 8 2 q ∧ affVC 8 2 q = affRatV3 1 q 0 2 4 4) ∧
    (affVD 4 3 4 q = affVC 1 (-2) q ∧ affVC 1 (-2) q = affRatV3 1 q 0 1 4 4) ∧
    (affVD 4 4 3 q = affVC 8 3 q ∧ affVC 8 3 q = affRatV3 1 q 1 2 4 4) ∧
    (affVD 4 4 5 q = affVC 2 (-3) q ∧ affVC 2 (-3) q = affRatV3 (-1) q 1 2 4 4) ∧
    (affVD 4 5 4 q = affVC 4 3 q ∧ affVC 4 3 q = affRatV3 (-1) q 0 1 4 4) ∧
    (affVD 4 5 5 q = affVC 0 (-3) q ∧ affVC 0 (-3) q = affRatV3 (-1) q 0 2 4 4) ∧
    (affVD 5 4 4 q = affVC 0 3 q ∧ affVC 0 3 q = affRatV3 1 q 0 2 4 5) ∧
    (affVD 5 4 5 q = affVC 4 (-3) q ∧ affVC 4 (-3) q = affRatV3 1 q 0 1 4 5) ∧
    (affVD 5 5 4 q = affVC 2 3 q ∧ affVC 2 3 q = affRatV3 1 q 1 2 4 5) := by
  have ⟨hs0, hs1, hsm1, hs2, hsm2, hs3, hsm3⟩ := sigmaA_alpha2_small_vec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := affVC_pos_step 0 0 0 0 1 (0, 0, 1) hs0 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v2 0 0 1 1 2 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_pos_step 7 0 0 1 0 (0, 0, 1) hs0 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v2 0 1 0 0 1 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_pos_step 2 0 0 1 1 (0, 0, 1) hs0 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v2 0 1 1 0 2 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_pos_step 6 0 1 0 0 (0, 0, 1) hs0 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 1 0 0 1 0 2 4 1 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_pos_step 1 0 1 0 1 (0, 0, 1) hs0 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 1 0 1 1 0 1 4 1 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_neg_step 8 1 1 1 0 (-2, -1, -1) hs1 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 1 1 0 1 1 2 4 1 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_pos_step 2 (-1) 1 1 2 (1, 2, 2) hsm1 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 1 1 2 (-1) 1 2 4 1 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_pos_step 3 0 1 2 1 (0, 0, 1) hs0 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 1 2 1 (-1) 0 1 4 1 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_pos_step 0 (-1) 1 2 2 (1, 2, 2) hsm1 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 1 2 2 (-1) 0 2 4 1 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_pos_step 4 0 2 1 1 (0, 0, 1) hs0 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 2 1 1 1 0 2 4 2 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_pos_step 4 (-1) 2 1 2 (1, 2, 2) hsm1 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 2 1 2 1 0 1 4 2 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_pos_step 5 0 2 2 1 (0, 0, 1) hs0 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 2 2 1 1 1 2 4 2 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_pos_step 8 (-1) 2 2 3 (1, 2, 2) hsm1 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 2 2 3 (-1) 1 2 4 2 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_pos_step 5 (-1) 2 3 2 (1, 2, 2) hsm1 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 2 3 2 (-1) 0 1 4 2 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_neg_step 6 2 2 3 3 (-3, -3, -2) hs2 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 2 3 3 (-1) 0 2 4 2 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_neg_step 2 2 3 2 2 (-3, -3, -2) hs2 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 3 2 2 1 0 2 4 3 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_neg_step 7 2 3 2 3 (-3, -3, -2) hs2 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 3 2 3 1 0 1 4 3 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_neg_step 0 2 3 3 2 (-3, -3, -2) hs2 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 3 3 2 1 1 2 4 3 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_pos_step 0 (-2) 3 3 4 (3, 3, 4) hsm2 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 3 3 4 (-1) 1 2 4 3 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_pos_step 7 (-2) 3 4 3 (3, 3, 4) hsm2 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 3 4 3 (-1) 0 1 4 3 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_pos_step 2 (-2) 3 4 4 (3, 3, 4) hsm2 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 3 4 4 (-1) 0 2 4 3 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_neg_step 8 2 4 3 3 (-3, -3, -2) hs2 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 4 3 3 1 0 2 4 4 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_pos_step 1 (-2) 4 3 4 (3, 3, 4) hsm2 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 4 3 4 1 0 1 4 4 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_neg_step 8 3 4 4 3 (-5, -4, -4) hs3 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 4 4 3 1 1 2 4 4 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_pos_step 2 (-3) 4 4 5 (4, 5, 5) hsm3 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 4 4 5 (-1) 1 2 4 4 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_neg_step 4 3 4 5 4 (-5, -4, -4) hs3 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 4 5 4 (-1) 0 1 4 4 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_pos_step 0 (-3) 4 5 5 (4, 5, 5) hsm3 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 4 5 5 (-1) 0 2 4 4 q (Or.inl (by norm_num; ring)))⟩
  · have h := affVC_neg_step 0 3 5 4 4 (-5, -4, -4) hs3 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 5 4 4 1 0 2 4 5 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_pos_step 4 (-3) 5 4 5 (4, 5, 5) hsm3 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 5 4 5 1 0 1 4 5 q (Or.inr (by norm_num; ring)))⟩
  · have h := affVC_neg_step 2 3 5 5 4 (-5, -4, -4) hs3 (by decide) q
    exact ⟨h, h.symm.trans (aff_vd_rat_v3 5 5 4 1 1 2 4 5 q (Or.inr (by norm_num; ring)))⟩

/-- Exhaustive completeness of the 30 level-5 triples in `aff_level5_correspondence`:
a triple `(l, m, n) ∈ Fin 6 × Fin 6 × Fin 6` satisfies the Diophantine root norm equation
(Eq. (126)) at `p = q = 0` iff it is one of those 30 triples. -/
theorem aff_level5_diophantine_complete (l m n : Fin 6) :
    lorentzianBilin7 (a2ExtRootVec ![0, 0, (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)])
        (a2ExtRootVec ![0, 0, (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)]) = 2 ↔
      (l.val, m.val, n.val) ∈
        ([(0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 2), (1, 2, 1),
          (1, 2, 2), (2, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 2, 2),
          (3, 2, 3), (3, 3, 2), (3, 3, 4), (3, 4, 3), (3, 4, 4), (4, 3, 3), (4, 3, 4), (4, 4, 3),
          (4, 4, 5), (4, 5, 4), (4, 5, 5), (5, 4, 4), (5, 4, 5), (5, 5, 4)] :
            List (ℕ × ℕ × ℕ)) := by
  rw [show lorentzianBilin7 (a2ExtRootVec ![0, 0, (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)])
      (a2ExtRootVec ![0, 0, (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)]) = 2 ↔
      (l.val : ℤ) ^ 2 - (l.val : ℤ) * ((m.val : ℤ) + (n.val : ℤ) + 0) +
        (m.val : ℤ) ^ 2 - (m.val : ℤ) * (n.val : ℤ) + (n.val : ℤ) ^ 2 +
        (0 : ℤ) ^ 2 - 0 * 0 + (0 : ℤ) ^ 2 = 1
    from a2ExtDiophantine_iff 0 0 l.val m.val n.val]
  revert l m n
  decide

/-- Case-1 counterexample to Eq. (790): printed `v_{122} = v_9(0) = v_{135}^-(1)` conflates
`v_9(0) = v_{135}^+(1)` with `v_{122} = v_1(-1) = v_{135}^-(1)`. At `q = ![1, 2, 0, 0, 4, 0, 0]`,
`v_9(0) = 1/25` whereas `v_{122} = 1/9`. -/
theorem eq790_v122_printed_counterexample :
    let q : Fin 7 → ℝ := ![1, 2, 0, 0, 4, 0, 0]
    affVC 8 0 q = affRatV3 1 q 0 2 4 1 ∧
      affVC 8 0 q = (1 / 25 : ℝ) ∧
      affVD 1 2 2 q = affVC 0 (-1) q ∧
      affVD 1 2 2 q = (1 / 9 : ℝ) ∧
      affVC 8 0 q ≠ affVD 1 2 2 q := by
  intro q
  have h0 : affVC 8 0 q = affVD 1 0 0 q := by
    have ⟨hs0, _⟩ := sigmaA_alpha2_small_vec
    exact (affVC_neg_step 8 0 1 0 0 (0, 0, 1) hs0 (by decide) q).symm
  have hv9 : affVC 8 0 q = affRatV3 1 q 0 2 4 1 := by
    rw [h0]
    exact aff_vd_rat_v3 1 0 0 1 0 2 4 1 q (Or.inr (by norm_num; ring))
  have h122 := (aff_level5_correspondence q).2.2.2.2.2.2.2.2.1
  have hval9 : affVC 8 0 q = (1 / 25 : ℝ) := by
    rw [hv9, affRatV3_def]
    norm_num [q]
  have hval122 : affVD 1 2 2 q = (1 / 9 : ℝ) := by
    rw [h122.1, h122.2, affRatV3_def]
    norm_num [q]
  refine ⟨hv9, hval9, h122.1, hval122, ?_⟩
  rw [hval9, hval122]
  norm_num

/-- Case-1 counterexample to Eq. (792): printed `v_{233} = v_7(2) = v_{235}^-(2)` gives the wrong
`v_{235}^-(2)` label for `v_7(2) = v_{135}^-(2)`. At `q = ![1, 2, 0, 0, 4, 0, 0]`,
`v_{233} = v_7(2) = 1/49` whereas `v_{235}^-(2) = 1/36`. -/
theorem eq792_v233_printed_counterexample :
    let q : Fin 7 → ℝ := ![1, 2, 0, 0, 4, 0, 0]
    affVD 2 3 3 q = affVC 6 2 q ∧
      affVC 6 2 q = affRatV3 (-1) q 0 2 4 2 ∧
      affVC 6 2 q = (1 / 49 : ℝ) ∧
      affRatV3 (-1) q 1 2 4 2 = (1 / 36 : ℝ) ∧
      affVC 6 2 q ≠ affRatV3 (-1) q 1 2 4 2 := by
  intro q
  have h233 := (aff_level5_correspondence q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv7 : affVC 6 2 q = (1 / 49 : ℝ) := by
    rw [h233.2, affRatV3_def]
    norm_num [q]
  have hv235 : affRatV3 (-1) q 1 2 4 2 = (1 / 36 : ℝ) := by
    rw [affRatV3_def]
    norm_num [q]
  refine ⟨h233.1, h233.2, hv7, hv235, ?_⟩
  rw [hv7, hv235]
  norm_num

end Papers.arxiv_2307_02613
