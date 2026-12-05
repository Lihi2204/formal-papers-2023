module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On difference equations
   with `$B$'-type solitons on three dimensional lattice", arXiv:2303.17726 (v1),
   https://arxiv.org/abs/2303.17726. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17726.EulerLattice
public import Papers.arxiv_2303_17726.AKPFayIdentities
public import Papers.arxiv_2303_17726.BKPFactorization

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# KdV and B-Type Soliton Solutions to the 3D Euler Lattice Equation

Formalization of Section 4 (`main.tex:328-379`) of Sergey M. Sergeev, *"On difference equations
with `$B$'-type solitons on three dimensional lattice"* (`arXiv:2303.17726v1`), proving that both
`g`-soliton KdV rational theta functions and `2g`-soliton paired `B`-type rational theta functions
satisfy the factorized radical relation (`\label{factor3}`, `\label{H}`) and the 3D Euler lattice
equation (`\label{EU}`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `akpLatticeShiftMode`, `bkpLatticeShiftMode`, `kdvLatticeShiftMode`: discrete 3D lattice shifts
  `F ↦ F ω₁^{n₁} ω₂^{n₂} ω₃^{n₃}` (`\label{lvar}`, `\label{shifts}`).
* `kdvLatticeField`, `kdvAuxField`, `kdvLatticeField_factor3`, `kdvLatticeField_isEulerRadicalSq`,
  `kdvLatticeField_satisfiesEulerLatticeEq`: Statement 4.1 (`\label{factor3}`, `\label{H}`,
  `\label{EU}`) for arbitrary `g`-soliton KdV modes.
* `bkpEqualPairModes`, `bkpEqualPairAuxModes`, `bkpTypeALatticeField`, `bkpTypeAAuxField`,
  `bkpTypeALatticeField_factor3`, `bkpTypeALatticeField_isEulerRadicalSq`,
  `bkpTypeALatticeField_satisfiesEulerLatticeEq`: Statement 4.2 (`\label{EU}`, `\label{H}`) for
  arbitrary `2g`-soliton `B`-type paired modes.
* `kdvLatticeField_nonvacuity_witness`, `bkpTypeALatticeField_nonvacuity_witness`: explicit
  rational witnesses confirming joint satisfiability and nontriviality.

## Source correspondence

* `\label{etas}` (`main.tex:333`): `couplingEta` (defined in `ThetaFunctions.lean`).
* Statement 4.1 (`main.tex:343-360`): `kdvLatticeField`, `kdvAuxField`,
  `kdvLatticeField_factor3`, `kdvLatticeField_isEulerRadicalSq`,
  `kdvLatticeField_satisfiesEulerLatticeEq`.
* Statement 4.2 (`main.tex:367-378`): `bkpEqualPairModes`, `bkpEqualPairAuxModes`,
  `bkpTypeALatticeField`, `bkpTypeAAuxField`, `bkpTypeALatticeField_factor3`,
  `bkpTypeALatticeField_isEulerRadicalSq`, `bkpTypeALatticeField_satisfiesEulerLatticeEq`.
-/

public section

namespace Papers.arxiv_2303_17726

/-! ### 1. Discrete 3D lattice evolution on soliton modes -/

section LatticeModes

variable {K : Type*} [Field K]

/-- Discrete 3D lattice evolution `F ↦ F ω₁^{n₁} ω₂^{n₂} ω₃^{n₃}` on a single AKP mode
(`\label{lvar}`, `\label{shifts}`). -/
def akpLatticeShiftMode (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : AKPMode K) : AKPMode K :=
  { m with
    amp := m.amp *
      (solitonShiftOmega p₁ m.paramX m.paramY) ^ n.1 *
      (solitonShiftOmega p₂ m.paramX m.paramY) ^ n.2.1 *
      (solitonShiftOmega p₃ m.paramX m.paramY) ^ n.2.2 }

theorem akpLatticeShiftMode_def (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : AKPMode K) :
    akpLatticeShiftMode p₁ p₂ p₃ n m =
      { m with
        amp := m.amp *
          (solitonShiftOmega p₁ m.paramX m.paramY) ^ n.1 *
          (solitonShiftOmega p₂ m.paramX m.paramY) ^ n.2.1 *
          (solitonShiftOmega p₃ m.paramX m.paramY) ^ n.2.2 } := by
  delta akpLatticeShiftMode; rfl

@[simp] theorem akpLatticeShiftMode_amp (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : AKPMode K) :
    (akpLatticeShiftMode p₁ p₂ p₃ n m).amp = m.amp *
      (solitonShiftOmega p₁ m.paramX m.paramY) ^ n.1 *
      (solitonShiftOmega p₂ m.paramX m.paramY) ^ n.2.1 *
      (solitonShiftOmega p₃ m.paramX m.paramY) ^ n.2.2 := by
  delta akpLatticeShiftMode; rfl

@[simp] theorem akpLatticeShiftMode_paramX (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : AKPMode K) :
    (akpLatticeShiftMode p₁ p₂ p₃ n m).paramX = m.paramX := by
  delta akpLatticeShiftMode; rfl

@[simp] theorem akpLatticeShiftMode_paramY (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : AKPMode K) :
    (akpLatticeShiftMode p₁ p₂ p₃ n m).paramY = m.paramY := by
  delta akpLatticeShiftMode; rfl

theorem solitonShiftOmega_ne_zero {p x y : K}
    (hxm : x - p ≠ 0) (hxp : x + p ≠ 0) (hym : y - p ≠ 0) (hyp : y + p ≠ 0) :
    solitonShiftOmega p x y ≠ 0 := by
  rw [solitonShiftOmega_def, cayleyE_def, cayleyE_def]
  exact div_ne_zero (div_ne_zero hxm hxp) (div_ne_zero hym hyp)

theorem akpLatticeShiftMode_step1 {p₁ p₂ p₃ : K} (n : ℤ × ℤ × ℤ) {m : AKPMode K}
    (hω : solitonShiftOmega p₁ m.paramX m.paramY ≠ 0) :
    akpLatticeShiftMode p₁ p₂ p₃ (n.1 + 1, n.2.1, n.2.2) m =
      shiftAKPMode p₁ (akpLatticeShiftMode p₁ p₂ p₃ n m) := by
  ext <;> simp [akpLatticeShiftMode_def, shiftAKPMode_def, zpow_add_one₀ hω]; ring

theorem akpLatticeShiftMode_step2 {p₁ p₂ p₃ : K} (n : ℤ × ℤ × ℤ) {m : AKPMode K}
    (hω : solitonShiftOmega p₂ m.paramX m.paramY ≠ 0) :
    akpLatticeShiftMode p₁ p₂ p₃ (n.1, n.2.1 + 1, n.2.2) m =
      shiftAKPMode p₂ (akpLatticeShiftMode p₁ p₂ p₃ n m) := by
  ext <;> simp [akpLatticeShiftMode_def, shiftAKPMode_def, zpow_add_one₀ hω]; ring

theorem akpLatticeShiftMode_step3 {p₁ p₂ p₃ : K} (n : ℤ × ℤ × ℤ) {m : AKPMode K}
    (hω : solitonShiftOmega p₃ m.paramX m.paramY ≠ 0) :
    akpLatticeShiftMode p₁ p₂ p₃ (n.1, n.2.1, n.2.2 + 1) m =
      shiftAKPMode p₃ (akpLatticeShiftMode p₁ p₂ p₃ n m) := by
  ext <;> simp [akpLatticeShiftMode_def, shiftAKPMode_def, zpow_add_one₀ hω]; ring

/-- Discrete 3D lattice evolution `f ↦ f ω₁^{n₁} ω₂^{n₂} ω₃^{n₃}` on a single BKP mode. -/
def bkpLatticeShiftMode (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : BKPMode K) : BKPMode K :=
  { m with
    amp := m.amp *
      (solitonShiftOmega p₁ m.paramX m.paramY) ^ n.1 *
      (solitonShiftOmega p₂ m.paramX m.paramY) ^ n.2.1 *
      (solitonShiftOmega p₃ m.paramX m.paramY) ^ n.2.2 }

theorem bkpLatticeShiftMode_def (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : BKPMode K) :
    bkpLatticeShiftMode p₁ p₂ p₃ n m =
      { m with
        amp := m.amp *
          (solitonShiftOmega p₁ m.paramX m.paramY) ^ n.1 *
          (solitonShiftOmega p₂ m.paramX m.paramY) ^ n.2.1 *
          (solitonShiftOmega p₃ m.paramX m.paramY) ^ n.2.2 } := by
  delta bkpLatticeShiftMode; rfl

@[simp] theorem bkpLatticeShiftMode_amp (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : BKPMode K) :
    (bkpLatticeShiftMode p₁ p₂ p₃ n m).amp = m.amp *
      (solitonShiftOmega p₁ m.paramX m.paramY) ^ n.1 *
      (solitonShiftOmega p₂ m.paramX m.paramY) ^ n.2.1 *
      (solitonShiftOmega p₃ m.paramX m.paramY) ^ n.2.2 := by
  delta bkpLatticeShiftMode; rfl

@[simp] theorem bkpLatticeShiftMode_paramX (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : BKPMode K) :
    (bkpLatticeShiftMode p₁ p₂ p₃ n m).paramX = m.paramX := by
  delta bkpLatticeShiftMode; rfl

@[simp] theorem bkpLatticeShiftMode_paramY (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : BKPMode K) :
    (bkpLatticeShiftMode p₁ p₂ p₃ n m).paramY = m.paramY := by
  delta bkpLatticeShiftMode; rfl

theorem bkpLatticeShiftMode_step1 {p₁ p₂ p₃ : K} (n : ℤ × ℤ × ℤ) {m : BKPMode K}
    (hω : solitonShiftOmega p₁ m.paramX m.paramY ≠ 0) :
    bkpLatticeShiftMode p₁ p₂ p₃ (n.1 + 1, n.2.1, n.2.2) m =
      shiftBKPMode p₁ (bkpLatticeShiftMode p₁ p₂ p₃ n m) := by
  ext <;> simp [bkpLatticeShiftMode_def, shiftBKPMode_def, zpow_add_one₀ hω]; ring

theorem bkpLatticeShiftMode_step2 {p₁ p₂ p₃ : K} (n : ℤ × ℤ × ℤ) {m : BKPMode K}
    (hω : solitonShiftOmega p₂ m.paramX m.paramY ≠ 0) :
    bkpLatticeShiftMode p₁ p₂ p₃ (n.1, n.2.1 + 1, n.2.2) m =
      shiftBKPMode p₂ (bkpLatticeShiftMode p₁ p₂ p₃ n m) := by
  ext <;> simp [bkpLatticeShiftMode_def, shiftBKPMode_def, zpow_add_one₀ hω]; ring

theorem bkpLatticeShiftMode_step3 {p₁ p₂ p₃ : K} (n : ℤ × ℤ × ℤ) {m : BKPMode K}
    (hω : solitonShiftOmega p₃ m.paramX m.paramY ≠ 0) :
    bkpLatticeShiftMode p₁ p₂ p₃ (n.1, n.2.1, n.2.2 + 1) m =
      shiftBKPMode p₃ (bkpLatticeShiftMode p₁ p₂ p₃ n m) := by
  ext <;> simp [bkpLatticeShiftMode_def, shiftBKPMode_def, zpow_add_one₀ hω]; ring

end LatticeModes

/-! ### 2. Polynomial amplitude lifting and general AKP Euler-lattice elimination -/

section Elimination

variable {K : Type*} [Field K]

private noncomputable def liftAKPMode (s : RatFunc K) (m : AKPMode K) : AKPMode (RatFunc K) :=
  ⟨RatFunc.C m.amp * s, RatFunc.C m.paramX, RatFunc.C m.paramY⟩

private noncomputable def thetaAPoly {N : ℕ} (modes : Fin N → AKPMode K) (sp : Polynomial K) :
    Polynomial K :=
  ∑ I : Finset (Fin N), Polynomial.C (akpSubsetTerm modes I) * sp ^ I.card

private theorem algebraMap_thetaAPoly {N : ℕ} (modes : Fin N → AKPMode K) (sp : Polynomial K) :
    algebraMap (Polynomial K) (RatFunc K) (thetaAPoly modes sp) =
      thetaAFin (fun i ↦ liftAKPMode (algebraMap (Polynomial K) (RatFunc K) sp) (modes i)) := by
  rw [thetaAPoly, map_sum, thetaAFin_eq_sum_powerset]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [akpSubsetTerm_def, liftAKPMode]
  have hp1 : (∏ i ∈ I, (RatFunc.C (modes i).amp *
      algebraMap (Polynomial K) (RatFunc K) sp)) =
      (∏ i ∈ I, RatFunc.C (modes i).amp) *
        (algebraMap (Polynomial K) (RatFunc K) sp) ^ I.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hp2 : (∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
      akpPhase (RatFunc.C (modes i).paramX) (RatFunc.C (modes i).paramY)
        (RatFunc.C (modes j).paramX) (RatFunc.C (modes j).paramY)) =
      RatFunc.C (∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
        akpPhase (modes i).paramX (modes i).paramY (modes j).paramX (modes j).paramY) := by
    simp only [akpPhase_def, map_prod, map_sub, map_mul, map_div₀]
  rw [map_mul, map_pow, RatFunc.algebraMap_C, map_mul, map_prod RatFunc.C, hp1, hp2]
  ring

private theorem eval_zero_thetaAPoly {N : ℕ} (modes : Fin N → AKPMode K) :
    (thetaAPoly modes (1 - Polynomial.X)).eval 0 = thetaAFin modes := by
  change (Polynomial.evalRingHom (0 : K)) (thetaAPoly modes (1 - Polynomial.X)) = thetaAFin modes
  rw [thetaAPoly, map_sum, thetaAFin_eq_sum_powerset]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp

private theorem eval_one_thetaAPoly {N : ℕ} (modes : Fin N → AKPMode K) :
    (thetaAPoly modes (1 - Polynomial.X)).eval 1 = 1 := by
  change (Polynomial.evalRingHom (1 : K)) (thetaAPoly modes (1 - Polynomial.X)) = 1
  rw [thetaAPoly, map_sum, Finset.sum_eq_single ∅]
  · simp; simp [akpSubsetTerm_def]
  · intro I _ hI
    have hc : I.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
    simp [zero_pow hc]
  · intro h; exact (h (Finset.mem_univ ∅)).elim

private theorem thetaAPoly_ne_zero {N : ℕ} (modes : Fin N → AKPMode K) :
    thetaAPoly modes (1 - Polynomial.X) ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  rw [eval_one_thetaAPoly, Polynomial.eval_zero] at h1
  exact one_ne_zero h1

private theorem liftAKPMode_shiftAKPMode (s : RatFunc K) (p : K) (m : AKPMode K) :
    liftAKPMode s (shiftAKPMode p m) = shiftAKPMode (RatFunc.C p) (liftAKPMode s m) := by
  ext <;> simp only [liftAKPMode, shiftAKPMode_def, solitonShiftOmega_def, cayleyE_def]
  simp only [map_div₀, map_sub, map_add, map_mul]
  ring

private theorem liftAKPMode_bilinearU (s : RatFunc K) (a b : K) (m : AKPMode K) :
    liftAKPMode s (akpBilinearShiftU a b m) =
      akpBilinearShiftU (RatFunc.C a) (RatFunc.C b) (liftAKPMode s m) := by
  ext <;> simp only [liftAKPMode, akpBilinearShiftU_amp, akpBilinearShiftU_paramX,
    akpBilinearShiftU_paramY]
  simp only [map_div₀, map_sub, map_add, map_mul]
  ring

private theorem liftAKPMode_bilinearV (s : RatFunc K) (a b : K) (m : AKPMode K) :
    liftAKPMode s (akpBilinearShiftV a b m) =
      akpBilinearShiftV (RatFunc.C a) (RatFunc.C b) (liftAKPMode s m) := by
  ext <;> simp only [liftAKPMode, akpBilinearShiftV_amp, akpBilinearShiftV_paramX,
    akpBilinearShiftV_paramY]
  simp only [map_div₀, map_sub, map_add, map_mul]
  ring

private theorem one_sub_cayleyE_sq {a b : K} (hab : a + b ≠ 0) :
    1 - (cayleyE a b) ^ 2 = 4 * a * b / (a + b) ^ 2 := by
  rw [cayleyE_def]
  field_simp
  ring

private theorem shift_shift_comm {N : ℕ} (p q : K) (modes : Fin N → AKPMode K) :
    shiftAKPModesFin p (shiftAKPModesFin q modes) =
      shiftAKPModesFin q (shiftAKPModesFin p modes) := by
  funext i; ext <;> simp [shiftAKPModesFin_def, shiftAKPMode_def]; ring

private theorem shift_bilinearU_comm {N : ℕ} (p a b : K) (modes : Fin N → AKPMode K) :
    shiftAKPModesFin p (fun i ↦ akpBilinearShiftU a b (modes i)) =
      fun i ↦ akpBilinearShiftU a b (shiftAKPModesFin p modes i) := by
  funext i; ext <;> simp [shiftAKPModesFin_def, shiftAKPMode_def, akpBilinearShiftU_amp,
    akpBilinearShiftU_paramX, akpBilinearShiftU_paramY, div_eq_mul_inv]; ring

private theorem akpEulerElimination_core {N : ℕ} (modes : Fin N → AKPMode K) (p₁ p₂ p₃ : K)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0) (hyp₁m : ∀ i, (modes i).paramY - p₁ ≠ 0)
    (hyp₁p : ∀ i, (modes i).paramY + p₁ ≠ 0) (hyp₂m : ∀ i, (modes i).paramY - p₂ ≠ 0)
    (hyp₂p : ∀ i, (modes i).paramY + p₂ ≠ 0) (hyp₃m : ∀ i, (modes i).paramY - p₃ ≠ 0)
    (hyp₃p : ∀ i, (modes i).paramY + p₃ ≠ 0)
    (hUV12 : thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i)) =
      thetaAFin (fun i ↦ akpBilinearShiftV p₁ p₂ (modes i)))
    (hUV13 : thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i)) =
      thetaAFin (fun i ↦ akpBilinearShiftV p₁ p₃ (modes i)))
    (hUV23 : thetaAFin (fun i ↦ akpBilinearShiftU p₂ p₃ (modes i)) =
      thetaAFin (fun i ↦ akpBilinearShiftV p₂ p₃ (modes i)))
    (hUV13_2 : thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₃ (shiftAKPModesFin p₂ modes i)) =
      thetaAFin (fun i ↦ akpBilinearShiftV p₁ p₃ (shiftAKPModesFin p₂ modes i))) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let t := thetaAFin modes
    let t₁ := thetaAFin (shiftAKPModesFin p₁ modes)
    let t₂ := thetaAFin (shiftAKPModesFin p₂ modes)
    let t₃ := thetaAFin (shiftAKPModesFin p₃ modes)
    let t₁₂ := thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modes))
    let t₁₃ := thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₃ modes))
    let t₂₃ := thetaAFin (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modes))
    let t₁₂₃ := thetaAFin
      (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modes)))
    let A₁₂ := thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i))
    let A₁₃ := thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i))
    let A₂₃ := thetaAFin (fun i ↦ akpBilinearShiftU p₂ p₃ (modes i))
    let H := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) * A₁₂ * A₁₃ * A₂₃
    (t₁ * t₂ - η₃ ^ 2 * t * t₁₂ = (1 - η₃ ^ 2) * A₁₂ ^ 2 ∧
     t₁ * t₃ - η₂ ^ 2 * t * t₁₃ = (1 - η₂ ^ 2) * A₁₃ ^ 2 ∧
     t₂ * t₃ - η₁ ^ 2 * t * t₂₃ = (1 - η₁ ^ 2) * A₂₃ ^ 2) ∧
    H ^ 2 = (t₁ * t₂ - η₃ ^ 2 * t * t₁₂) * (t₁ * t₃ - η₂ ^ 2 * t * t₁₃) *
      (t₂ * t₃ - η₁ ^ 2 * t * t₂₃) ∧
    t₂ * (η₁ ^ 2 * η₂ ^ 2 * η₃ ^ 2 * t ^ 2 * t₁₂₃ - η₁ ^ 2 * t * t₁ * t₂₃ -
      η₂ ^ 2 * t * t₂ * t₁₃ - η₃ ^ 2 * t * t₃ * t₁₂ + 2 * (t₁ * t₂ * t₃ - H)) = 0 := by
  rw [couplingEta_def]; dsimp only
  set η₁ := cayleyE p₂ p₃
  set η₂ := cayleyE p₃ p₁
  set η₃ := cayleyE p₁ p₂
  set t := thetaAFin modes
  set t₁ := thetaAFin (shiftAKPModesFin p₁ modes)
  set t₂ := thetaAFin (shiftAKPModesFin p₂ modes)
  set t₃ := thetaAFin (shiftAKPModesFin p₃ modes)
  set t₁₂ := thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modes))
  set t₁₃ := thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₃ modes))
  set t₂₃ := thetaAFin (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modes))
  set t₁₂₃ := thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modes)))
  set A₁₂ := thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i))
  set A₁₃ := thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i))
  set A₂₃ := thetaAFin (fun i ↦ akpBilinearShiftU p₂ p₃ (modes i))
  set κ : K := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁))
  set H := κ * A₁₂ * A₁₃ * A₂₃
  have hp₁₃ : p₁ + p₃ ≠ 0 := by rw [add_comm]; exact hp₃₁
  have hb12 : t₁ * t₂ - η₃ ^ 2 * t * t₁₂ = (1 - η₃ ^ 2) * A₁₂ ^ 2 := by
    have h := akpBilinearShift modes p₁ p₂ hxy hp₁₂ hxp₁p hyp₁p hyp₁m hxp₂p hyp₂p hyp₂m
    rw [← hUV12] at h
    linear_combination h
  have hb13 : t₁ * t₃ - η₂ ^ 2 * t * t₁₃ = (1 - η₂ ^ 2) * A₁₃ ^ 2 := by
    have h := akpBilinearShift modes p₁ p₃ hxy hp₁₃ hxp₁p hyp₁p hyp₁m hxp₃p hyp₃p hyp₃m
    have hsw : (cayleyE p₁ p₃) ^ 2 = η₂ ^ 2 := by simp [η₂, cayleyE_swap p₁ p₃]
    rw [← hUV13, hsw] at h
    linear_combination h
  have hb23 : t₂ * t₃ - η₁ ^ 2 * t * t₂₃ = (1 - η₁ ^ 2) * A₂₃ ^ 2 := by
    have h := akpBilinearShift modes p₂ p₃ hxy hp₂₃ hxp₂p hyp₂p hyp₂m hxp₃p hyp₃p hyp₃m
    rw [← hUV23] at h
    linear_combination h
  have hrad : H ^ 2 = (t₁ * t₂ - η₃ ^ 2 * t * t₁₂) * (t₁ * t₃ - η₂ ^ 2 * t * t₁₃) *
      (t₂ * t₃ - η₁ ^ 2 * t * t₂₃) := by
    rw [hb12, hb13, hb23]
    have h1 : 1 - η₁ ^ 2 = 4 * p₂ * p₃ / (p₂ + p₃) ^ 2 := one_sub_cayleyE_sq hp₂₃
    have h2 : 1 - η₂ ^ 2 = 4 * p₃ * p₁ / (p₃ + p₁) ^ 2 := one_sub_cayleyE_sq hp₃₁
    have h3 : 1 - η₃ ^ 2 = 4 * p₁ * p₂ / (p₁ + p₂) ^ 2 := one_sub_cayleyE_sq hp₁₂
    have hκ : κ ^ 2 = (1 - η₃ ^ 2) * (1 - η₂ ^ 2) * (1 - η₁ ^ 2) := by
      rw [h1, h2, h3]; dsimp [κ]; field_simp; ring
    calc H ^ 2 = κ ^ 2 * (A₁₂ ^ 2 * A₁₃ ^ 2 * A₂₃ ^ 2) := by dsimp [H]; ring
      _ = ((1 - η₃ ^ 2) * (1 - η₂ ^ 2) * (1 - η₁ ^ 2)) *
          (A₁₂ ^ 2 * A₁₃ ^ 2 * A₂₃ ^ 2) := by rw [hκ]
      _ = ((1 - η₃ ^ 2) * A₁₂ ^ 2) * ((1 - η₂ ^ 2) * A₁₃ ^ 2) *
          ((1 - η₁ ^ 2) * A₂₃ ^ 2) := by ring
  refine ⟨⟨hb12, hb13, hb23⟩, hrad, ?_⟩
  set modes₂ := shiftAKPModesFin p₂ modes
  have hxy2 : ∀ i j : Fin N, (modes₂ i).paramX - (modes₂ j).paramY ≠ 0 := by
    simpa only [modes₂, shiftAKPModesFin_def, shiftAKPMode_def] using hxy
  have hxp1_2 : ∀ i : Fin N, (modes₂ i).paramX + p₁ ≠ 0 := by
    simpa only [modes₂, shiftAKPModesFin_def, shiftAKPMode_def] using hxp₁p
  have hyp1p_2 : ∀ i : Fin N, (modes₂ i).paramY + p₁ ≠ 0 := by
    simpa only [modes₂, shiftAKPModesFin_def, shiftAKPMode_def] using hyp₁p
  have hyp1m_2 : ∀ i : Fin N, (modes₂ i).paramY - p₁ ≠ 0 := by
    simpa only [modes₂, shiftAKPModesFin_def, shiftAKPMode_def] using hyp₁m
  have hxp3_2 : ∀ i : Fin N, (modes₂ i).paramX + p₃ ≠ 0 := by
    simpa only [modes₂, shiftAKPModesFin_def, shiftAKPMode_def] using hxp₃p
  have hyp3p_2 : ∀ i : Fin N, (modes₂ i).paramY + p₃ ≠ 0 := by
    simpa only [modes₂, shiftAKPModesFin_def, shiftAKPMode_def] using hyp₃p
  have hyp3m_2 : ∀ i : Fin N, (modes₂ i).paramY - p₃ ≠ 0 := by
    simpa only [modes₂, shiftAKPModesFin_def, shiftAKPMode_def] using hyp₃m
  set B₁₃ := thetaAFin (shiftAKPModesFin p₂ (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i)))
  have hB₁₃_eq : thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₃ (modes₂ i)) = B₁₃ := by
    dsimp [B₁₃, modes₂]; rw [shift_bilinearU_comm]
  have ht12_eq : thetaAFin (shiftAKPModesFin p₁ modes₂) = t₁₂ := rfl
  have ht23_eq : thetaAFin (shiftAKPModesFin p₃ modes₂) = t₂₃ := by
    dsimp [t₂₃, modes₂]; rw [shift_shift_comm p₃ p₂ modes]
  have ht123_eq : thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₃ modes₂)) = t₁₂₃ := by
    dsimp [t₁₂₃, modes₂]; rw [shift_shift_comm p₃ p₂ modes]
  have hb13_2 : t₁₂ * t₂₃ - η₂ ^ 2 * t₂ * t₁₂₃ = (1 - η₂ ^ 2) * B₁₃ ^ 2 := by
    have h := akpBilinearShift modes₂ p₁ p₃ hxy2 hp₁₃ hxp1_2 hyp1p_2 hyp1m_2
      hxp3_2 hyp3p_2 hyp3m_2
    have hsw : (cayleyE p₁ p₃) ^ 2 = η₂ ^ 2 := by simp [η₂, cayleyE_swap p₁ p₃]
    rw [← hUV13_2, hB₁₃_eq, ht12_eq, ht23_eq, ht123_eq, hsw] at h
    linear_combination h
  set c₂ : K := 2 * p₂ * (p₁ + p₃) / ((p₁ + p₂) * (p₂ + p₃))
  have hcross : η₁ * η₃ * t * B₁₃ + t₂ * A₁₃ = c₂ * A₁₂ * A₂₃ :=
    akpCrossShift_u modes p₁ p₂ p₃ hxy hp₁₂ hp₂₃ hxp₂p hxp₃p hyp₁m hyp₂p hyp₂m hyp₃p
  have hc2κ : (1 - η₂ ^ 2) * c₂ = κ := by
    simp only [η₂, cayleyE_def, c₂, κ]; field_simp; ring
  have hc2_sq : (1 - η₂ ^ 2) * c₂ ^ 2 = (1 - η₃ ^ 2) * (1 - η₁ ^ 2) := by
    rw [one_sub_cayleyE_sq hp₃₁, one_sub_cayleyE_sq hp₁₂, one_sub_cayleyE_sq hp₂₃]
    dsimp [c₂]; field_simp; ring
  have hpoly_id : t₂ * (η₁ ^ 2 * η₂ ^ 2 * η₃ ^ 2 * t ^ 2 * t₁₂₃ - η₁ ^ 2 * t * t₁ * t₂₃ -
      η₂ ^ 2 * t * t₂ * t₁₃ - η₃ ^ 2 * t * t₃ * t₁₂ + 2 * (t₁ * t₂ * t₃ - H)) =
      (t₁ * t₂ - η₃ ^ 2 * t * t₁₂) * (t₂ * t₃ - η₁ ^ 2 * t * t₂₃) +
        t₂ ^ 2 * (t₁ * t₃ - η₂ ^ 2 * t * t₁₃) -
        η₁ ^ 2 * η₃ ^ 2 * t ^ 2 * (t₁₂ * t₂₃ - η₂ ^ 2 * t₂ * t₁₂₃) -
        2 * H * t₂ := by
    ring
  rw [hpoly_id, hb12, hb23, hb13, hb13_2]
  calc ((1 - η₃ ^ 2) * A₁₂ ^ 2) * ((1 - η₁ ^ 2) * A₂₃ ^ 2) +
        t₂ ^ 2 * ((1 - η₂ ^ 2) * A₁₃ ^ 2) -
        η₁ ^ 2 * η₃ ^ 2 * t ^ 2 * ((1 - η₂ ^ 2) * B₁₃ ^ 2) - 2 * H * t₂
      = ((1 - η₃ ^ 2) * (1 - η₁ ^ 2)) * (A₁₂ ^ 2 * A₂₃ ^ 2) +
          (1 - η₂ ^ 2) * (t₂ ^ 2 * A₁₃ ^ 2 - (η₁ * η₃ * t * B₁₃) ^ 2) -
          2 * (κ * A₁₂ * A₁₃ * A₂₃) * t₂ := by
          dsimp [H]; ring
    _ = ((1 - η₂ ^ 2) * c₂ ^ 2) * (A₁₂ ^ 2 * A₂₃ ^ 2) +
          (1 - η₂ ^ 2) * (t₂ ^ 2 * A₁₃ ^ 2 - (η₁ * η₃ * t * B₁₃) ^ 2) -
          2 * (((1 - η₂ ^ 2) * c₂) * A₁₂ * A₁₃ * A₂₃) * t₂ := by
          rw [← hc2_sq, ← hc2κ]
    _ = (1 - η₂ ^ 2) * ((c₂ * A₁₂ * A₂₃ - t₂ * A₁₃) ^ 2 - (η₁ * η₃ * t * B₁₃) ^ 2) := by ring
    _ = (1 - η₂ ^ 2) * ((c₂ * A₁₂ * A₂₃ - (η₁ * η₃ * t * B₁₃ + t₂ * A₁₃)) *
          (c₂ * A₁₂ * A₂₃ - t₂ * A₁₃ + η₁ * η₃ * t * B₁₃)) := by ring
    _ = 0 := by rw [← hcross]; ring

private theorem akpEulerElimination_of_liftSymm {N : ℕ} (modes : Fin N → AKPMode K)
    (p₁ p₂ p₃ : K)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0) (hyp₁m : ∀ i, (modes i).paramY - p₁ ≠ 0)
    (hyp₁p : ∀ i, (modes i).paramY + p₁ ≠ 0) (hyp₂m : ∀ i, (modes i).paramY - p₂ ≠ 0)
    (hyp₂p : ∀ i, (modes i).paramY + p₂ ≠ 0) (hyp₃m : ∀ i, (modes i).paramY - p₃ ≠ 0)
    (hyp₃p : ∀ i, (modes i).paramY + p₃ ≠ 0)
    (hlift : ∀ (s : RatFunc K) (a b : K),
      (thetaAFin (fun i ↦ akpBilinearShiftU (RatFunc.C a) (RatFunc.C b)
        (liftAKPMode s (modes i))) =
       thetaAFin (fun i ↦ akpBilinearShiftV (RatFunc.C a) (RatFunc.C b)
        (liftAKPMode s (modes i)))) ∧
      (thetaAFin (fun i ↦ akpBilinearShiftU (RatFunc.C a) (RatFunc.C b)
        (liftAKPMode s (shiftAKPModesFin p₂ modes i))) =
       thetaAFin (fun i ↦ akpBilinearShiftV (RatFunc.C a) (RatFunc.C b)
        (liftAKPMode s (shiftAKPModesFin p₂ modes i))))) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let t := thetaAFin modes
    let t₁ := thetaAFin (shiftAKPModesFin p₁ modes)
    let t₂ := thetaAFin (shiftAKPModesFin p₂ modes)
    let t₃ := thetaAFin (shiftAKPModesFin p₃ modes)
    let t₁₂ := thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modes))
    let t₁₃ := thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₃ modes))
    let t₂₃ := thetaAFin (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modes))
    let t₁₂₃ := thetaAFin
      (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modes)))
    let A₁₂ := thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i))
    let A₁₃ := thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i))
    let A₂₃ := thetaAFin (fun i ↦ akpBilinearShiftU p₂ p₃ (modes i))
    let H := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) * A₁₂ * A₁₃ * A₂₃
    (t₁ * t₂ - η₃ ^ 2 * t * t₁₂ = (1 - η₃ ^ 2) * A₁₂ ^ 2 ∧
     t₁ * t₃ - η₂ ^ 2 * t * t₁₃ = (1 - η₂ ^ 2) * A₁₃ ^ 2 ∧
     t₂ * t₃ - η₁ ^ 2 * t * t₂₃ = (1 - η₁ ^ 2) * A₂₃ ^ 2) ∧
    H ^ 2 = (t₁ * t₂ - η₃ ^ 2 * t * t₁₂) * (t₁ * t₃ - η₂ ^ 2 * t * t₁₃) *
      (t₂ * t₃ - η₁ ^ 2 * t * t₂₃) ∧
    η₁ ^ 2 * η₂ ^ 2 * η₃ ^ 2 * t ^ 2 * t₁₂₃ - η₁ ^ 2 * t * t₁ * t₂₃ -
      η₂ ^ 2 * t * t₂ * t₁₃ - η₃ ^ 2 * t * t₃ * t₁₂ + 2 * (t₁ * t₂ * t₃ - H) = 0 := by
  let sp : Polynomial K := 1 - Polynomial.X
  let s : RatFunc K := algebraMap (Polynomial K) (RatFunc K) sp
  have descend : ∀ (ms : Fin N → AKPMode K) (a b : K),
      thetaAFin (fun i ↦ akpBilinearShiftU (RatFunc.C a) (RatFunc.C b) (liftAKPMode s (ms i))) =
      thetaAFin (fun i ↦ akpBilinearShiftV (RatFunc.C a) (RatFunc.C b) (liftAKPMode s (ms i))) →
      thetaAFin (fun i ↦ akpBilinearShiftU a b (ms i)) =
        thetaAFin (fun i ↦ akpBilinearShiftV a b (ms i)) := by
    intro ms a b hL
    have hU : (fun i ↦ akpBilinearShiftU (RatFunc.C a) (RatFunc.C b) (liftAKPMode s (ms i))) =
        fun i ↦ liftAKPMode s (akpBilinearShiftU a b (ms i)) := by
      funext i; exact (liftAKPMode_bilinearU s a b (ms i)).symm
    have hV : (fun i ↦ akpBilinearShiftV (RatFunc.C a) (RatFunc.C b) (liftAKPMode s (ms i))) =
        fun i ↦ liftAKPMode s (akpBilinearShiftV a b (ms i)) := by
      funext i; exact (liftAKPMode_bilinearV s a b (ms i)).symm
    rw [hU, hV, ← algebraMap_thetaAPoly, ← algebraMap_thetaAPoly] at hL
    have hP := RatFunc.algebraMap_injective K hL
    have hev := congrArg (Polynomial.eval 0) hP
    rwa [eval_zero_thetaAPoly, eval_zero_thetaAPoly] at hev
  have hK := akpEulerElimination_core modes p₁ p₂ p₃ hxy hp₁₂ hp₂₃ hp₃₁
    hxp₁p hxp₂p hxp₃p hyp₁m hyp₁p hyp₂m hyp₂p hyp₃m hyp₃p
    (descend modes p₁ p₂ (hlift s p₁ p₂).1)
    (descend modes p₁ p₃ (hlift s p₁ p₃).1)
    (descend modes p₂ p₃ (hlift s p₂ p₃).1)
    (descend (shiftAKPModesFin p₂ modes) p₁ p₃ (hlift s p₁ p₃).2)
  refine ⟨hK.1, hK.2.1, ?_⟩
  let modesR : Fin N → AKPMode (RatFunc K) := fun i ↦ liftAKPMode s (modes i)
  have hC_ne : ∀ {c : K}, c ≠ 0 → RatFunc.C c ≠ 0 := fun hc h ↦
    hc (RatFunc.C_injective (h.trans (_root_.map_zero _).symm))
  have hxyR : ∀ i j : Fin N, (modesR i).paramX - (modesR j).paramY ≠ 0 := fun i j ↦ by
    have h := hC_ne (hxy i j); rw [map_sub] at h; exact h
  have hp12R : RatFunc.C p₁ + RatFunc.C p₂ ≠ 0 := by rw [← map_add]; exact hC_ne hp₁₂
  have hp23R : RatFunc.C p₂ + RatFunc.C p₃ ≠ 0 := by rw [← map_add]; exact hC_ne hp₂₃
  have hp31R : RatFunc.C p₃ + RatFunc.C p₁ ≠ 0 := by rw [← map_add]; exact hC_ne hp₃₁
  have hR := akpEulerElimination_core modesR (RatFunc.C p₁) (RatFunc.C p₂) (RatFunc.C p₃)
    hxyR hp12R hp23R hp31R
    (fun i ↦ by dsimp only [modesR, liftAKPMode]; rw [← map_add]; exact hC_ne (hxp₁p i))
    (fun i ↦ by dsimp only [modesR, liftAKPMode]; rw [← map_add]; exact hC_ne (hxp₂p i))
    (fun i ↦ by dsimp only [modesR, liftAKPMode]; rw [← map_add]; exact hC_ne (hxp₃p i))
    (fun i ↦ by dsimp only [modesR, liftAKPMode]; rw [← map_sub]; exact hC_ne (hyp₁m i))
    (fun i ↦ by dsimp only [modesR, liftAKPMode]; rw [← map_add]; exact hC_ne (hyp₁p i))
    (fun i ↦ by dsimp only [modesR, liftAKPMode]; rw [← map_sub]; exact hC_ne (hyp₂m i))
    (fun i ↦ by dsimp only [modesR, liftAKPMode]; rw [← map_add]; exact hC_ne (hyp₂p i))
    (fun i ↦ by dsimp only [modesR, liftAKPMode]; rw [← map_sub]; exact hC_ne (hyp₃m i))
    (fun i ↦ by dsimp only [modesR, liftAKPMode]; rw [← map_add]; exact hC_ne (hyp₃p i))
    (hlift s p₁ p₂).1
    (hlift s p₁ p₃).1
    (hlift s p₂ p₃).1
    (by
      have hcomm : shiftAKPModesFin (RatFunc.C p₂) modesR =
          fun i ↦ liftAKPMode s (shiftAKPModesFin p₂ modes i) := by
        funext i; simp only [shiftAKPModesFin_def]
        dsimp only [modesR]
        exact (liftAKPMode_shiftAKPMode s p₂ (modes i)).symm
      rw [hcomm]
      exact (hlift s p₁ p₃).2)
  have hzero := hR.2.2
  rw [couplingEta_def] at hzero
  dsimp only at hzero
  have hP0 : (thetaAPoly (shiftAKPModesFin p₂ modes) sp) *
      (Polynomial.C (cayleyE p₂ p₃) ^ 2 * Polynomial.C (cayleyE p₃ p₁) ^ 2 *
          Polynomial.C (cayleyE p₁ p₂) ^ 2 *
          thetaAPoly modes sp ^ 2 *
          thetaAPoly (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modes))) sp -
        Polynomial.C (cayleyE p₂ p₃) ^ 2 * thetaAPoly modes sp *
          thetaAPoly (shiftAKPModesFin p₁ modes) sp *
          thetaAPoly (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modes)) sp -
        Polynomial.C (cayleyE p₃ p₁) ^ 2 * thetaAPoly modes sp *
          thetaAPoly (shiftAKPModesFin p₂ modes) sp *
          thetaAPoly (shiftAKPModesFin p₁ (shiftAKPModesFin p₃ modes)) sp -
        Polynomial.C (cayleyE p₁ p₂) ^ 2 * thetaAPoly modes sp *
          thetaAPoly (shiftAKPModesFin p₃ modes) sp *
          thetaAPoly (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modes)) sp +
        Polynomial.C 2 * (thetaAPoly (shiftAKPModesFin p₁ modes) sp *
            thetaAPoly (shiftAKPModesFin p₂ modes) sp *
            thetaAPoly (shiftAKPModesFin p₃ modes) sp -
          Polynomial.C (8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁))) *
            thetaAPoly (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i)) sp *
            thetaAPoly (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i)) sp *
            thetaAPoly (fun i ↦ akpBilinearShiftU p₂ p₃ (modes i)) sp)) = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [map_zero]
    rw [← hzero]
    simp only [map_mul, map_sub, map_add, map_pow, RatFunc.algebraMap_C, map_ofNat,
      algebraMap_thetaAPoly]
    have hs1 : ∀ (q : K) (ms : Fin N → AKPMode K),
        shiftAKPModesFin (RatFunc.C q) (fun i ↦ liftAKPMode s (ms i)) =
          fun i ↦ liftAKPMode s (shiftAKPModesFin q ms i) := fun q ms ↦ by
      funext i; simp only [shiftAKPModesFin_def]
      exact (liftAKPMode_shiftAKPMode s q (ms i)).symm
    have hbu : ∀ a b,
        (fun i ↦ akpBilinearShiftU (RatFunc.C a) (RatFunc.C b) (modesR i)) =
          fun i ↦ liftAKPMode s (akpBilinearShiftU a b (modes i)) := fun a b ↦ by
      funext i; exact (liftAKPMode_bilinearU s a b (modes i)).symm
    have he : ∀ a b : K, cayleyE (RatFunc.C a) (RatFunc.C b) = RatFunc.C (cayleyE a b) :=
      fun a b ↦ by simp only [cayleyE_def, map_div₀, map_sub, map_add]
    have hκ : (8 : RatFunc K) * RatFunc.C p₁ * RatFunc.C p₂ * RatFunc.C p₃ /
          ((RatFunc.C p₁ + RatFunc.C p₂) * (RatFunc.C p₂ + RatFunc.C p₃) *
            (RatFunc.C p₃ + RatFunc.C p₁)) =
        RatFunc.C (8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁))) := by
      simp only [← map_ofNat (RatFunc.C) 8, map_div₀, map_mul, map_add]
    simp only [modesR, hs1, hbu, he, hκ]
    rfl
  have hP0' :
      Polynomial.C (cayleyE p₂ p₃) ^ 2 * Polynomial.C (cayleyE p₃ p₁) ^ 2 *
          Polynomial.C (cayleyE p₁ p₂) ^ 2 *
          thetaAPoly modes sp ^ 2 *
          thetaAPoly (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modes))) sp -
        Polynomial.C (cayleyE p₂ p₃) ^ 2 * thetaAPoly modes sp *
          thetaAPoly (shiftAKPModesFin p₁ modes) sp *
          thetaAPoly (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modes)) sp -
        Polynomial.C (cayleyE p₃ p₁) ^ 2 * thetaAPoly modes sp *
          thetaAPoly (shiftAKPModesFin p₂ modes) sp *
          thetaAPoly (shiftAKPModesFin p₁ (shiftAKPModesFin p₃ modes)) sp -
        Polynomial.C (cayleyE p₁ p₂) ^ 2 * thetaAPoly modes sp *
          thetaAPoly (shiftAKPModesFin p₃ modes) sp *
          thetaAPoly (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modes)) sp +
        Polynomial.C 2 * (thetaAPoly (shiftAKPModesFin p₁ modes) sp *
            thetaAPoly (shiftAKPModesFin p₂ modes) sp *
            thetaAPoly (shiftAKPModesFin p₃ modes) sp -
          Polynomial.C (8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁))) *
            thetaAPoly (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i)) sp *
            thetaAPoly (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i)) sp *
            thetaAPoly (fun i ↦ akpBilinearShiftU p₂ p₃ (modes i)) sp) = 0 :=
    (mul_eq_zero.mp hP0).resolve_left (thetaAPoly_ne_zero (shiftAKPModesFin p₂ modes))
  have hev := congrArg (Polynomial.eval 0) hP0'
  rw [couplingEta_def]
  dsimp only
  dsimp only [sp] at hev
  simpa only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, eval_zero_thetaAPoly] using hev

end Elimination

/-! ### 3. Statement 4.1: KdV soliton solutions (`main.tex:337-360`) -/

section KDVSolutions

variable {K : Type*} [Field K]

/-- Discrete 3D lattice shift on a single KdV mode (`main.tex:339`):
`F ↦ F (E(x, p₁)^2)^{n₁} (E(x, p₂)^2)^{n₂} (E(x, p₃)^2)^{n₃}`. -/
def kdvLatticeShiftMode (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : KDVMode K) : KDVMode K :=
  { m with
    amp := m.amp *
      ((cayleyE m.paramX p₁) ^ 2) ^ n.1 *
      ((cayleyE m.paramX p₂) ^ 2) ^ n.2.1 *
      ((cayleyE m.paramX p₃) ^ 2) ^ n.2.2 }

theorem kdvLatticeShiftMode_def (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : KDVMode K) :
    kdvLatticeShiftMode p₁ p₂ p₃ n m =
      { m with
        amp := m.amp *
          ((cayleyE m.paramX p₁) ^ 2) ^ n.1 *
          ((cayleyE m.paramX p₂) ^ 2) ^ n.2.1 *
          ((cayleyE m.paramX p₃) ^ 2) ^ n.2.2 } := by
  delta kdvLatticeShiftMode; rfl

@[simp] theorem kdvLatticeShiftMode_amp (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : KDVMode K) :
    (kdvLatticeShiftMode p₁ p₂ p₃ n m).amp = m.amp *
      ((cayleyE m.paramX p₁) ^ 2) ^ n.1 *
      ((cayleyE m.paramX p₂) ^ 2) ^ n.2.1 *
      ((cayleyE m.paramX p₃) ^ 2) ^ n.2.2 := by
  delta kdvLatticeShiftMode; rfl

@[simp] theorem kdvLatticeShiftMode_paramX (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (m : KDVMode K) :
    (kdvLatticeShiftMode p₁ p₂ p₃ n m).paramX = m.paramX := by
  delta kdvLatticeShiftMode; rfl

/-- Auxiliary bilinear KdV mode `F ↦ F E(x, a) E(x, b)` (`main.tex:354`). -/
def kdvAuxMode (a b : K) (m : KDVMode K) : KDVMode K :=
  { m with amp := m.amp * cayleyE m.paramX a * cayleyE m.paramX b }

theorem kdvAuxMode_def (a b : K) (m : KDVMode K) :
    kdvAuxMode a b m = { m with amp := m.amp * cayleyE m.paramX a * cayleyE m.paramX b } := by
  delta kdvAuxMode; rfl

@[simp] theorem kdvAuxMode_amp (a b : K) (m : KDVMode K) :
    (kdvAuxMode a b m).amp = m.amp * cayleyE m.paramX a * cayleyE m.paramX b := by
  delta kdvAuxMode; rfl

@[simp] theorem kdvAuxMode_paramX (a b : K) (m : KDVMode K) :
    (kdvAuxMode a b m).paramX = m.paramX := by delta kdvAuxMode; rfl

/-- 3D lattice-evolved KdV theta field `ϑ(n) = Θ_KDV([F ω₁^{n₁} ω₂^{n₂} ω₃^{n₃}, ...])`. -/
def kdvLatticeField {g : ℕ} (modes : Fin g → KDVMode K) (p₁ p₂ p₃ : K)
    (n : ℤ × ℤ × ℤ) : K :=
  thetaKDVFin fun i ↦ kdvLatticeShiftMode p₁ p₂ p₃ n (modes i)

theorem kdvLatticeField_def {g : ℕ} (modes : Fin g → KDVMode K) (p₁ p₂ p₃ : K) :
    kdvLatticeField modes p₁ p₂ p₃ =
      fun n ↦ thetaKDVFin fun i ↦ kdvLatticeShiftMode p₁ p₂ p₃ n (modes i) := by
  delta kdvLatticeField; rfl

theorem kdvLatticeField_apply {g : ℕ} (modes : Fin g → KDVMode K) (p₁ p₂ p₃ : K)
    (n : ℤ × ℤ × ℤ) :
    kdvLatticeField modes p₁ p₂ p₃ n =
      thetaKDVFin fun i ↦ kdvLatticeShiftMode p₁ p₂ p₃ n (modes i) := by
  delta kdvLatticeField; rfl

/-- Auxiliary factor `A_{ab}(n) = Θ_KDV([F(n) ε_a ε_b, ...])` (`main.tex:354`). -/
def kdvAuxField {g : ℕ} (modes : Fin g → KDVMode K) (p₁ p₂ p₃ a b : K)
    (n : ℤ × ℤ × ℤ) : K :=
  thetaKDVFin fun i ↦ kdvAuxMode a b (kdvLatticeShiftMode p₁ p₂ p₃ n (modes i))

theorem kdvAuxField_def {g : ℕ} (modes : Fin g → KDVMode K) (p₁ p₂ p₃ a b : K) :
    kdvAuxField modes p₁ p₂ p₃ a b = fun n ↦
      thetaKDVFin fun i ↦ kdvAuxMode a b (kdvLatticeShiftMode p₁ p₂ p₃ n (modes i)) := by
  delta kdvAuxField; rfl

theorem kdvAuxField_apply {g : ℕ} (modes : Fin g → KDVMode K) (p₁ p₂ p₃ a b : K)
    (n : ℤ × ℤ × ℤ) :
    kdvAuxField modes p₁ p₂ p₃ a b n =
      thetaKDVFin fun i ↦ kdvAuxMode a b (kdvLatticeShiftMode p₁ p₂ p₃ n (modes i)) := by
  delta kdvAuxField; rfl

private theorem kdvToAKPMode_aux (a b : K) (m : KDVMode K) :
    akpBilinearShiftU a b (kdvToAKPMode m) = kdvToAKPMode (kdvAuxMode a b m) := by
  ext <;> simp only [akpBilinearShiftU_amp, akpBilinearShiftU_paramX, akpBilinearShiftU_paramY,
    kdvToAKPMode_def, kdvAuxMode_amp, kdvAuxMode_paramX, cayleyE_def]
  rw [show (-m.paramX + b) = -(m.paramX - b) by ring,
    show (-m.paramX - a) = -(m.paramX + a) by ring]
  simp only [mul_neg, neg_mul, neg_div_neg_eq, mul_div_mul_comm]
  ring

private theorem akpBilinearShiftU_eq_V_of_paramY_neg {a b : K} {m : AKPMode K}
    (hy : m.paramY = -m.paramX) :
    akpBilinearShiftU a b m = akpBilinearShiftV a b m := by
  ext <;> simp only [akpBilinearShiftU_amp, akpBilinearShiftU_paramX, akpBilinearShiftU_paramY,
    akpBilinearShiftV_amp, akpBilinearShiftV_paramX, akpBilinearShiftV_paramY, hy]
  rw [show (-m.paramX + b) = -(m.paramX - b) by ring,
    show (-m.paramX - a) = -(m.paramX + a) by ring,
    show (-m.paramX + a) = -(m.paramX - a) by ring,
    show (-m.paramX - b) = -(m.paramX + b) by ring]
  simp only [mul_neg, neg_mul, neg_div_neg_eq]

private theorem kdvLattice_matches_akp {g : ℕ} (modes : Fin g → KDVMode K) (p₁ p₂ p₃ : K)
    (n : ℤ × ℤ × ℤ)
    (hxp₁m : ∀ i : Fin g, (modes i).paramX - p₁ ≠ 0)
    (hxp₁p : ∀ i : Fin g, (modes i).paramX + p₁ ≠ 0)
    (hxp₂m : ∀ i : Fin g, (modes i).paramX - p₂ ≠ 0)
    (hxp₂p : ∀ i : Fin g, (modes i).paramX + p₂ ≠ 0)
    (hxp₃m : ∀ i : Fin g, (modes i).paramX - p₃ ≠ 0)
    (hxp₃p : ∀ i : Fin g, (modes i).paramX + p₃ ≠ 0) :
    let modesN : Fin g → AKPMode K := fun i ↦
      kdvToAKPMode (kdvLatticeShiftMode p₁ p₂ p₃ n (modes i))
    kdvLatticeField modes p₁ p₂ p₃ n = thetaAFin modesN ∧
    latShift1 (kdvLatticeField modes p₁ p₂ p₃) n = thetaAFin (shiftAKPModesFin p₁ modesN) ∧
    latShift2 (kdvLatticeField modes p₁ p₂ p₃) n = thetaAFin (shiftAKPModesFin p₂ modesN) ∧
    latShift3 (kdvLatticeField modes p₁ p₂ p₃) n = thetaAFin (shiftAKPModesFin p₃ modesN) ∧
    latShift12 (kdvLatticeField modes p₁ p₂ p₃) n =
      thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modesN)) ∧
    latShift13 (kdvLatticeField modes p₁ p₂ p₃) n =
      thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₃ modesN)) ∧
    latShift23 (kdvLatticeField modes p₁ p₂ p₃) n =
      thetaAFin (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modesN)) ∧
    latShift123 (kdvLatticeField modes p₁ p₂ p₃) n =
      thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modesN))) := by
  have hc1 : ∀ i, (cayleyE (modes i).paramX p₁) ^ 2 ≠ 0 := fun i ↦
    pow_ne_zero 2 (by rw [cayleyE_def]; exact div_ne_zero (hxp₁m i) (hxp₁p i))
  have hc2 : ∀ i, (cayleyE (modes i).paramX p₂) ^ 2 ≠ 0 := fun i ↦
    pow_ne_zero 2 (by rw [cayleyE_def]; exact div_ne_zero (hxp₂m i) (hxp₂p i))
  have hc3 : ∀ i, (cayleyE (modes i).paramX p₃) ^ 2 ≠ 0 := fun i ↦
    pow_ne_zero 2 (by rw [cayleyE_def]; exact div_ne_zero (hxp₃m i) (hxp₃p i))
  have hst1 : ∀ n' i, kdvToAKPMode (kdvLatticeShiftMode p₁ p₂ p₃ (n'.1 + 1, n'.2.1, n'.2.2)
      (modes i)) = shiftAKPMode p₁ (kdvToAKPMode (kdvLatticeShiftMode p₁ p₂ p₃ n' (modes i))) :=
    fun n' i ↦ by
      ext <;> simp only [kdvToAKPMode_def, kdvLatticeShiftMode_amp, kdvLatticeShiftMode_paramX,
        shiftAKPMode_def, solitonShiftOmega_kdv (hxp₁m i) (hxp₁p i), zpow_add_one₀ (hc1 i)]
      ring
  have hst2 : ∀ n' i, kdvToAKPMode (kdvLatticeShiftMode p₁ p₂ p₃ (n'.1, n'.2.1 + 1, n'.2.2)
      (modes i)) = shiftAKPMode p₂ (kdvToAKPMode (kdvLatticeShiftMode p₁ p₂ p₃ n' (modes i))) :=
    fun n' i ↦ by
      ext <;> simp only [kdvToAKPMode_def, kdvLatticeShiftMode_amp, kdvLatticeShiftMode_paramX,
        shiftAKPMode_def, solitonShiftOmega_kdv (hxp₂m i) (hxp₂p i), zpow_add_one₀ (hc2 i)]
      ring
  have hst3 : ∀ n' i, kdvToAKPMode (kdvLatticeShiftMode p₁ p₂ p₃ (n'.1, n'.2.1, n'.2.2 + 1)
      (modes i)) = shiftAKPMode p₃ (kdvToAKPMode (kdvLatticeShiftMode p₁ p₂ p₃ n' (modes i))) :=
    fun n' i ↦ by
      ext <;> simp only [kdvToAKPMode_def, kdvLatticeShiftMode_amp, kdvLatticeShiftMode_paramX,
        shiftAKPMode_def, solitonShiftOmega_kdv (hxp₃m i) (hxp₃p i), zpow_add_one₀ (hc3 i)]
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact thetaKDVFin_eq_thetaAFin _
  · rw [latShift1_apply, kdvLatticeField_apply, thetaKDVFin_eq_thetaAFin]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [Function.comp_apply, shiftAKPModesFin_def, hst1 n i]
  · rw [latShift2_apply, kdvLatticeField_apply, thetaKDVFin_eq_thetaAFin]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [Function.comp_apply, shiftAKPModesFin_def, hst2 n i]
  · rw [latShift3_apply, kdvLatticeField_apply, thetaKDVFin_eq_thetaAFin]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [Function.comp_apply, shiftAKPModesFin_def, hst3 n i]
  · rw [latShift12_apply, kdvLatticeField_apply, thetaKDVFin_eq_thetaAFin]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [Function.comp_apply, shiftAKPModesFin_def, shiftAKPModesFin_def,
      hst1 (n.1, n.2.1 + 1, n.2.2) i, hst2 n i]
  · rw [latShift13_apply, kdvLatticeField_apply, thetaKDVFin_eq_thetaAFin]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [Function.comp_apply, shiftAKPModesFin_def, shiftAKPModesFin_def,
      hst1 (n.1, n.2.1, n.2.2 + 1) i, hst3 n i]
  · rw [latShift23_apply, kdvLatticeField_apply, thetaKDVFin_eq_thetaAFin]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [Function.comp_apply, shiftAKPModesFin_def, shiftAKPModesFin_def,
      hst2 (n.1, n.2.1, n.2.2 + 1) i, hst3 n i]
  · rw [latShift123_apply, kdvLatticeField_apply, thetaKDVFin_eq_thetaAFin]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [Function.comp_apply, shiftAKPModesFin_def, shiftAKPModesFin_def, shiftAKPModesFin_def,
      hst1 (n.1, n.2.1 + 1, n.2.2 + 1) i, hst2 (n.1, n.2.1, n.2.2 + 1) i, hst3 n i]

/-- **Statement 4.1 (`main.tex:343-360`)**: for arbitrary `g`-soliton KdV modes, the lattice field
satisfies the `(1,2)`, `(1,3)`, `(2,3)` square factorizations (`\label{factor3}`), the radical
square relation (`\label{H}`), and—wherever `kdvLatticeField modes p₁ p₂ p₃ n ≠ 0`—the 3D Euler
lattice equation (`\label{EU}`). -/
theorem kdvLatticeField_statement {g : ℕ} (modes : Fin g → KDVMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let ϑ := kdvLatticeField modes p₁ p₂ p₃
    let A₁₂ := kdvAuxField modes p₁ p₂ p₃ p₁ p₂ n
    let A₁₃ := kdvAuxField modes p₁ p₂ p₃ p₁ p₃ n
    let A₂₃ := kdvAuxField modes p₁ p₂ p₃ p₂ p₃ n
    let H := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) * A₁₂ * A₁₃ * A₂₃
    (latShift1 ϑ n * latShift2 ϑ n - η₃ ^ 2 * ϑ n * latShift12 ϑ n = (1 - η₃ ^ 2) * A₁₂ ^ 2 ∧
     latShift1 ϑ n * latShift3 ϑ n - η₂ ^ 2 * ϑ n * latShift13 ϑ n = (1 - η₂ ^ 2) * A₁₃ ^ 2 ∧
     latShift2 ϑ n * latShift3 ϑ n - η₁ ^ 2 * ϑ n * latShift23 ϑ n = (1 - η₁ ^ 2) * A₂₃ ^ 2) ∧
    IsEulerRadicalSq ϑ η₁ η₂ η₃ n H ∧
    (ϑ n ≠ 0 → SatisfiesEulerLatticeEq ϑ η₁ η₂ η₃ n H) := by
  let modesN : Fin g → AKPMode K := fun i ↦
    kdvToAKPMode (kdvLatticeShiftMode p₁ p₂ p₃ n (modes i))
  have hxy : ∀ i j : Fin g, (modesN i).paramX - (modesN j).paramY ≠ 0 := fun i j ↦ by
    simp only [modesN, kdvToAKPMode_def, kdvLatticeShiftMode_paramX, sub_neg_eq_add]
    exact hxx i j
  have hyp_chk : ∀ (p : K),
      (∀ i : Fin g, (modes i).paramX - p ≠ 0) → (∀ i : Fin g, (modes i).paramX + p ≠ 0) →
      (∀ i : Fin g, (modesN i).paramX + p ≠ 0) ∧
      (∀ i : Fin g, (modesN i).paramY - p ≠ 0) ∧
      (∀ i : Fin g, (modesN i).paramY + p ≠ 0) := fun p hm hp ↦
    ⟨fun i ↦ by simp only [modesN, kdvToAKPMode_def, kdvLatticeShiftMode_paramX]; exact hp i,
     fun i h ↦ hp i (by
       simp only [modesN, kdvToAKPMode_def, kdvLatticeShiftMode_paramX] at h
       linear_combination -h),
     fun i h ↦ hm i (by
       simp only [modesN, kdvToAKPMode_def, kdvLatticeShiftMode_paramX] at h
       linear_combination -h)⟩
  have hc1 := hyp_chk p₁ hxp₁m hxp₁p
  have hc2 := hyp_chk p₂ hxp₂m hxp₂p
  have hc3 := hyp_chk p₃ hxp₃m hxp₃p
  have hE := akpEulerElimination_of_liftSymm modesN p₁ p₂ p₃ hxy hp₁₂ hp₂₃ hp₃₁
    hc1.1 hc2.1 hc3.1 hc1.2.1 hc1.2.2 hc2.2.1 hc2.2.2 hc3.2.1 hc3.2.2 (fun s a b ↦ ⟨by
      congr 1; funext i
      exact akpBilinearShiftU_eq_V_of_paramY_neg (by
        simp [liftAKPMode, modesN, kdvToAKPMode_def]), by
      congr 1; funext i
      exact akpBilinearShiftU_eq_V_of_paramY_neg (by
        simp [liftAKPMode, shiftAKPModesFin_def, shiftAKPMode_def, modesN, kdvToAKPMode_def])⟩)
  have hm := kdvLattice_matches_akp modes p₁ p₂ p₃ n
    hxp₁m hxp₁p hxp₂m hxp₂p hxp₃m hxp₃p
  have haux : ∀ a b, kdvAuxField modes p₁ p₂ p₃ a b n =
      thetaAFin (fun i ↦ akpBilinearShiftU a b (modesN i)) := fun a b ↦ by
    rw [kdvAuxField_apply, thetaKDVFin_eq_thetaAFin]
    congr 1; funext i
    exact (kdvToAKPMode_aux a b (kdvLatticeShiftMode p₁ p₂ p₃ n (modes i))).symm
  dsimp only
  rw [couplingEta_def] at hE ⊢
  dsimp only at hE ⊢
  refine ⟨?_, ?_, fun hϑ ↦ ?_⟩
  · simpa only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.1, haux p₁ p₂, haux p₁ p₃, haux p₂ p₃] using hE.1
  · rw [isEulerRadicalSq_iff]
    simpa only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.1, haux p₁ p₂, haux p₁ p₃, haux p₂ p₃] using hE.2.1
  · rw [satisfiesEulerLatticeEq_iff]
    have hcl := hE.2.2
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2, haux p₁ p₂, haux p₁ p₃, haux p₂ p₃] at hϑ ⊢
    dsimp only [modesN] at hcl hϑ ⊢
    rw [← mul_left_inj' hϑ, sub_mul, div_mul_cancel₀ _ hϑ]
    linear_combination hcl

/-- **Statement 4.1 (`main.tex:348-355`, `\label{factor3}`)**: the `(1,2)`, `(1,3)`, `(2,3)`
bilinear square factorizations for the `g`-soliton KdV lattice field. -/
theorem kdvLatticeField_factor3 {g : ℕ} (modes : Fin g → KDVMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let ϑ := kdvLatticeField modes p₁ p₂ p₃
    let A₁₂ := kdvAuxField modes p₁ p₂ p₃ p₁ p₂ n
    let A₁₃ := kdvAuxField modes p₁ p₂ p₃ p₁ p₃ n
    let A₂₃ := kdvAuxField modes p₁ p₂ p₃ p₂ p₃ n
    latShift1 ϑ n * latShift2 ϑ n - η₃ ^ 2 * ϑ n * latShift12 ϑ n = (1 - η₃ ^ 2) * A₁₂ ^ 2 ∧
    latShift1 ϑ n * latShift3 ϑ n - η₂ ^ 2 * ϑ n * latShift13 ϑ n = (1 - η₂ ^ 2) * A₁₃ ^ 2 ∧
    latShift2 ϑ n * latShift3 ϑ n - η₁ ^ 2 * ϑ n * latShift23 ϑ n = (1 - η₁ ^ 2) * A₂₃ ^ 2 :=
  (kdvLatticeField_statement modes p₁ p₂ p₃ n hxx hp₁₂ hp₂₃ hp₃₁
    hxp₁m hxp₁p hxp₂m hxp₂p hxp₃m hxp₃p).1

/-- **Statement 4.1 (`main.tex:357-359`, `\label{H}`)**: the radical-square identity for the
`g`-soliton KdV lattice field. -/
theorem kdvLatticeField_isEulerRadicalSq {g : ℕ} (modes : Fin g → KDVMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let H := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) *
      kdvAuxField modes p₁ p₂ p₃ p₁ p₂ n *
      kdvAuxField modes p₁ p₂ p₃ p₁ p₃ n *
      kdvAuxField modes p₁ p₂ p₃ p₂ p₃ n
    IsEulerRadicalSq (kdvLatticeField modes p₁ p₂ p₃) η₁ η₂ η₃ n H :=
  (kdvLatticeField_statement modes p₁ p₂ p₃ n hxx hp₁₂ hp₂₃ hp₃₁
    hxp₁m hxp₁p hxp₂m hxp₂p hxp₃m hxp₃p).2.1

/-- **Statement 4.1 (`main.tex:343-347`, `\label{EU}`)**: the `g`-soliton KdV lattice field
solves the 3D Euler lattice equation `SatisfiesEulerLatticeEq`. -/
theorem kdvLatticeField_satisfiesEulerLatticeEq {g : ℕ} (modes : Fin g → KDVMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0)
    (hϑ : kdvLatticeField modes p₁ p₂ p₃ n ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let H := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) *
      kdvAuxField modes p₁ p₂ p₃ p₁ p₂ n *
      kdvAuxField modes p₁ p₂ p₃ p₁ p₃ n *
      kdvAuxField modes p₁ p₂ p₃ p₂ p₃ n
    SatisfiesEulerLatticeEq (kdvLatticeField modes p₁ p₂ p₃) η₁ η₂ η₃ n H :=
  (kdvLatticeField_statement modes p₁ p₂ p₃ n hxx hp₁₂ hp₂₃ hp₃₁
    hxp₁m hxp₁p hxp₂m hxp₂p hxp₃m hxp₃p).2.2 hϑ

end KDVSolutions

/-! ### 4. Statement 4.2: `B`-type paired `2g`-soliton solutions (`main.tex:367-378`) -/

section BKPLatticeSolutions

variable {K : Type*} [Field K]

/-- Equal-amplitude `B`-type pairing `[(f_i, x_i, y_i), (f_i, -y_i, -x_i), ...]` (`main.tex:370`).
-/
def bkpEqualPairModes {g : ℕ} (modes : Fin g → BKPMode K) (i : Fin (2 * g)) : AKPMode K :=
  let m := modes ⟨(i : ℕ) / 2, by omega⟩
  if (i : ℕ) % 2 = 0 then ⟨m.amp, m.paramX, m.paramY⟩ else ⟨m.amp, -m.paramY, -m.paramX⟩

theorem bkpEqualPairModes_def {g : ℕ} (modes : Fin g → BKPMode K) (i : Fin (2 * g)) :
    bkpEqualPairModes modes i =
      let m := modes ⟨(i : ℕ) / 2, by omega⟩
      if (i : ℕ) % 2 = 0 then ⟨m.amp, m.paramX, m.paramY⟩ else ⟨m.amp, -m.paramY, -m.paramX⟩ := by
  delta bkpEqualPairModes; rfl

@[simp, grind =] theorem bkpEqualPairModes_apply {g : ℕ} (modes : Fin g → BKPMode K)
    (i : Fin (2 * g)) :
    bkpEqualPairModes modes i =
      let m := modes ⟨(i : ℕ) / 2, by omega⟩
      if (i : ℕ) % 2 = 0 then ⟨m.amp, m.paramX, m.paramY⟩
      else ⟨m.amp, -m.paramY, -m.paramX⟩ := by
  delta bkpEqualPairModes; rfl

/-- Auxiliary `2g`-soliton mode family for `A_{ab}` in Statement 4.2 (`main.tex:374-375`). -/
def bkpEqualPairAuxModes {g : ℕ} (a b : K) (modes : Fin g → BKPMode K)
    (i : Fin (2 * g)) : AKPMode K :=
  let m := modes ⟨(i : ℕ) / 2, by omega⟩
  if (i : ℕ) % 2 = 0 then
    ⟨m.amp * ((m.paramX - a) * (m.paramY + b)) / ((m.paramY - a) * (m.paramX + b)),
      m.paramX, m.paramY⟩
  else
    ⟨m.amp * ((m.paramY + a) * (m.paramX - b)) / ((m.paramX + a) * (m.paramY - b)),
      -m.paramY, -m.paramX⟩

theorem bkpEqualPairAuxModes_def {g : ℕ} (a b : K) (modes : Fin g → BKPMode K)
    (i : Fin (2 * g)) :
    bkpEqualPairAuxModes a b modes i =
      let m := modes ⟨(i : ℕ) / 2, by omega⟩
      if (i : ℕ) % 2 = 0 then
        ⟨m.amp * ((m.paramX - a) * (m.paramY + b)) / ((m.paramY - a) * (m.paramX + b)),
          m.paramX, m.paramY⟩
      else
        ⟨m.amp * ((m.paramY + a) * (m.paramX - b)) / ((m.paramX + a) * (m.paramY - b)),
          -m.paramY, -m.paramX⟩ := by
  delta bkpEqualPairAuxModes; rfl

/-- 3D lattice-evolved `B`-type `2g`-soliton field `ϑ(n) = Θ([(f(n), f(n)), ...])`. -/
def bkpTypeALatticeField {g : ℕ} (modes : Fin g → BKPMode K) (p₁ p₂ p₃ : K)
    (n : ℤ × ℤ × ℤ) : K :=
  thetaAFin (bkpEqualPairModes (fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i)))

theorem bkpTypeALatticeField_def {g : ℕ} (modes : Fin g → BKPMode K) (p₁ p₂ p₃ : K) :
    bkpTypeALatticeField modes p₁ p₂ p₃ = fun n ↦
      thetaAFin (bkpEqualPairModes (fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i))) := by
  delta bkpTypeALatticeField; rfl

theorem bkpTypeALatticeField_apply {g : ℕ} (modes : Fin g → BKPMode K) (p₁ p₂ p₃ : K)
    (n : ℤ × ℤ × ℤ) :
    bkpTypeALatticeField modes p₁ p₂ p₃ n =
      thetaAFin (bkpEqualPairModes (fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i))) := by
  delta bkpTypeALatticeField; rfl

/-- Auxiliary `B`-type paired factor `A_{ab}(n)` (`main.tex:374-375`). -/
def bkpTypeAAuxField {g : ℕ} (modes : Fin g → BKPMode K) (p₁ p₂ p₃ a b : K)
    (n : ℤ × ℤ × ℤ) : K :=
  thetaAFin (bkpEqualPairAuxModes a b (fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i)))

theorem bkpTypeAAuxField_def {g : ℕ} (modes : Fin g → BKPMode K) (p₁ p₂ p₃ a b : K) :
    bkpTypeAAuxField modes p₁ p₂ p₃ a b = fun n ↦
      thetaAFin (bkpEqualPairAuxModes a b (fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i))) := by
  delta bkpTypeAAuxField; rfl

theorem bkpTypeAAuxField_apply {g : ℕ} (modes : Fin g → BKPMode K) (p₁ p₂ p₃ a b : K)
    (n : ℤ × ℤ × ℤ) :
    bkpTypeAAuxField modes p₁ p₂ p₃ a b n =
      thetaAFin (bkpEqualPairAuxModes a b (fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i))) := by
  delta bkpTypeAAuxField; rfl

private def equalPairColSwap (g : ℕ) : Equiv.Perm (Fin (2 * g)) where
  toFun a :=
    ⟨if (a : ℕ) % 2 = 0 then (a : ℕ) + 1 else (a : ℕ) - 1,
      by have ha := a.isLt; split_ifs <;> omega⟩
  invFun a :=
    ⟨if (a : ℕ) % 2 = 0 then (a : ℕ) + 1 else (a : ℕ) - 1,
      by have ha := a.isLt; split_ifs <;> omega⟩
  left_inv a := Fin.ext (by dsimp only; split_ifs <;> omega)
  right_inv a := Fin.ext (by dsimp only; split_ifs <;> omega)

private theorem equalPairColSwap_div {g : ℕ} (a : Fin (2 * g)) :
    (equalPairColSwap g a : ℕ) / 2 = (a : ℕ) / 2 := by
  dsimp [equalPairColSwap]; split_ifs <;> omega

private theorem equalPairColSwap_mod {g : ℕ} (a : Fin (2 * g)) :
    ((equalPairColSwap g a : ℕ) % 2 = 0) ↔ ((a : ℕ) % 2 ≠ 0) := by
  dsimp [equalPairColSwap]; split_ifs <;> omega

private theorem bkpEqualPairModes_sub_ne_zero {g : ℕ} (modes : Fin g → BKPMode K)
    (hxy_sub : ∀ i j, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j, (modes i).paramY + (modes j).paramY ≠ 0)
    (a b : Fin (2 * g)) :
    (bkpEqualPairModes modes a).paramX - (bkpEqualPairModes modes b).paramY ≠ 0 := by
  rw [bkpEqualPairModes_def, bkpEqualPairModes_def]
  split_ifs with ha hb hb
  · exact hxy_sub _ _
  · rw [sub_neg_eq_add]; exact hxx _ _
  · exact fun he ↦ hyy ⟨(a : ℕ) / 2, by omega⟩ ⟨(b : ℕ) / 2, by omega⟩
      (by linear_combination -he)
  · exact fun he ↦ hxy_sub ⟨(b : ℕ) / 2, by omega⟩ ⟨(a : ℕ) / 2, by omega⟩
      (by linear_combination he)

private theorem bkpEqualPairAuxModes_eq_akpBilinearShiftU {g : ℕ} (a b : K)
    (modes : Fin g → BKPMode K) :
    bkpEqualPairAuxModes a b modes =
      fun i ↦ akpBilinearShiftU a b (bkpEqualPairModes modes i) := by
  funext i
  rw [bkpEqualPairAuxModes_def, bkpEqualPairModes_def]
  split_ifs with hi
  · ext <;> simp [akpBilinearShiftU_amp, akpBilinearShiftU_paramX, akpBilinearShiftU_paramY]
  · ext <;> simp only [akpBilinearShiftU_amp, akpBilinearShiftU_paramX, akpBilinearShiftU_paramY]
    set m := modes ⟨(i : ℕ) / 2, by omega⟩
    rw [show (-m.paramY - a) * (-m.paramX + b) = (m.paramY + a) * (m.paramX - b) by ring,
      show (-m.paramX - a) * (-m.paramY + b) = (m.paramX + a) * (m.paramY - b) by ring]

private theorem thetaAFin_bkpEqualPair_bilinearV_eq_U {g : ℕ} (a b : K)
    (modes : Fin g → BKPMode K)
    (hxy_sub : ∀ i j, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j, (modes i).paramY + (modes j).paramY ≠ 0) :
    thetaAFin (fun i ↦ akpBilinearShiftU a b (bkpEqualPairModes modes i)) =
      thetaAFin (fun i ↦ akpBilinearShiftV a b (bkpEqualPairModes modes i)) := by
  let U : Fin (2 * g) → AKPMode K := fun i ↦ akpBilinearShiftU a b (bkpEqualPairModes modes i)
  let V : Fin (2 * g) → AKPMode K := fun i ↦ akpBilinearShiftV a b (bkpEqualPairModes modes i)
  have hflipV : V = fun i ↦ ⟨(U (equalPairColSwap g i)).amp,
      -(U (equalPairColSwap g i)).paramY, -(U (equalPairColSwap g i)).paramX⟩ := by
    funext i
    simp only [V, U, bkpEqualPairModes_apply, equalPairColSwap_mod, equalPairColSwap_div]
    set m := modes ⟨(i : ℕ) / 2, by omega⟩
    by_cases hi : (i : ℕ) % 2 = 0
    · simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false]
      ext <;> simp only [akpBilinearShiftV_amp, akpBilinearShiftV_paramX,
        akpBilinearShiftV_paramY, akpBilinearShiftU_amp, akpBilinearShiftU_paramX,
        akpBilinearShiftU_paramY, neg_neg]
      rw [show (-m.paramY - a) * (-m.paramX + b) = (m.paramY + a) * (m.paramX - b) by ring,
        show (-m.paramX - a) * (-m.paramY + b) = (m.paramX + a) * (m.paramY - b) by ring]
    · simp only [hi, ↓reduceIte, ne_eq, not_false_eq_true]
      ext <;> simp only [akpBilinearShiftV_amp, akpBilinearShiftV_paramX,
        akpBilinearShiftV_paramY, akpBilinearShiftU_amp, akpBilinearShiftU_paramX,
        akpBilinearShiftU_paramY]
      rw [show (-m.paramX + a) * (-m.paramY - b) = (m.paramX - a) * (m.paramY + b) by ring,
        show (-m.paramY + a) * (-m.paramX - b) = (m.paramY - a) * (m.paramX + b) by ring]
  have hflip := thetaAFin_flip (U ∘ equalPairColSwap g)
  change thetaAFin (fun i ↦ ⟨(U (equalPairColSwap g i)).amp,
    -(U (equalPairColSwap g i)).paramY, -(U (equalPairColSwap g i)).paramX⟩) =
    thetaAFin (U ∘ equalPairColSwap g) at hflip
  have hUxy : ∀ i j : Fin (2 * g), (U i).paramX - (U j).paramY ≠ 0 := fun i j ↦ by
    simpa [U] using bkpEqualPairModes_sub_ne_zero modes hxy_sub hxx hyy i j
  rw [show V = fun i ↦ akpBilinearShiftV a b (bkpEqualPairModes modes i) from rfl] at hflipV
  rw [hflipV, hflip, thetaAFin_comp_equiv U (equalPairColSwap g) hUxy]

private theorem akpLatticeShiftMode_bkpEqualPair {g : ℕ} (modes : Fin g → BKPMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i, (modes i).paramY - p₁ ≠ 0) (hyp₁p : ∀ i, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i, (modes i).paramY - p₂ ≠ 0) (hyp₂p : ∀ i, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i, (modes i).paramY - p₃ ≠ 0) (hyp₃p : ∀ i, (modes i).paramY + p₃ ≠ 0) :
    (fun i ↦ akpLatticeShiftMode p₁ p₂ p₃ n (bkpEqualPairModes modes i)) =
      bkpEqualPairModes (fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i)) := by
  funext i
  rw [bkpEqualPairModes_def, bkpEqualPairModes_def]
  split_ifs with hi
  · ext <;> simp [akpLatticeShiftMode_def, bkpLatticeShiftMode_def]
  · ext <;> simp only [akpLatticeShiftMode_amp, akpLatticeShiftMode_paramX,
      akpLatticeShiftMode_paramY, bkpLatticeShiftMode_amp, bkpLatticeShiftMode_paramX,
      bkpLatticeShiftMode_paramY]
    rw [solitonShiftOmega_pair (hxp₁m _) (hxp₁p _) (hyp₁m _) (hyp₁p _),
      solitonShiftOmega_pair (hxp₂m _) (hxp₂p _) (hyp₂m _) (hyp₂p _),
      solitonShiftOmega_pair (hxp₃m _) (hxp₃p _) (hyp₃m _) (hyp₃p _)]

private theorem bkpTypeALattice_matches_akp {g : ℕ} (modes : Fin g → BKPMode K) (p₁ p₂ p₃ : K)
    (n : ℤ × ℤ × ℤ)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i, (modes i).paramY - p₁ ≠ 0) (hyp₁p : ∀ i, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i, (modes i).paramY - p₂ ≠ 0) (hyp₂p : ∀ i, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i, (modes i).paramY - p₃ ≠ 0) (hyp₃p : ∀ i, (modes i).paramY + p₃ ≠ 0) :
    let modesN := bkpEqualPairModes (fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i))
    bkpTypeALatticeField modes p₁ p₂ p₃ n = thetaAFin modesN ∧
    latShift1 (bkpTypeALatticeField modes p₁ p₂ p₃) n = thetaAFin (shiftAKPModesFin p₁ modesN) ∧
    latShift2 (bkpTypeALatticeField modes p₁ p₂ p₃) n = thetaAFin (shiftAKPModesFin p₂ modesN) ∧
    latShift3 (bkpTypeALatticeField modes p₁ p₂ p₃) n = thetaAFin (shiftAKPModesFin p₃ modesN) ∧
    latShift12 (bkpTypeALatticeField modes p₁ p₂ p₃) n =
      thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modesN)) ∧
    latShift13 (bkpTypeALatticeField modes p₁ p₂ p₃) n =
      thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₃ modesN)) ∧
    latShift23 (bkpTypeALatticeField modes p₁ p₂ p₃) n =
      thetaAFin (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modesN)) ∧
    latShift123 (bkpTypeALatticeField modes p₁ p₂ p₃) n =
      thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ (shiftAKPModesFin p₃ modesN))) := by
  have hω_mk : ∀ p : K,
      (∀ i, (modes i).paramX - p ≠ 0) → (∀ i, (modes i).paramX + p ≠ 0) →
      (∀ i, (modes i).paramY - p ≠ 0) → (∀ i, (modes i).paramY + p ≠ 0) →
      ∀ i : Fin (2 * g), solitonShiftOmega p (bkpEqualPairModes modes i).paramX
        (bkpEqualPairModes modes i).paramY ≠ 0 := fun p hxm hxp hym hyp i ↦ by
    rw [bkpEqualPairModes_def]; split_ifs
    · exact solitonShiftOmega_ne_zero (hxm _) (hxp _) (hym _) (hyp _)
    · exact solitonShiftOmega_ne_zero
        (fun h ↦ hyp _ (by linear_combination -h)) (fun h ↦ hym _ (by linear_combination -h))
        (fun h ↦ hxp _ (by linear_combination -h)) (fun h ↦ hxm _ (by linear_combination -h))
  have hω₁ := hω_mk p₁ hxp₁m hxp₁p hyp₁m hyp₁p
  have hω₂ := hω_mk p₂ hxp₂m hxp₂p hyp₂m hyp₂p
  have hω₃ := hω_mk p₃ hxp₃m hxp₃p hyp₃m hyp₃p
  have hlat : ∀ m', bkpTypeALatticeField modes p₁ p₂ p₃ m' =
      thetaAFin (fun i ↦ akpLatticeShiftMode p₁ p₂ p₃ m' (bkpEqualPairModes modes i)) := by
    intro m'
    rw [bkpTypeALatticeField_apply, akpLatticeShiftMode_bkpEqualPair modes p₁ p₂ p₃ m'
      hxp₁m hxp₁p hyp₁m hyp₁p hxp₂m hxp₂p hyp₂m hyp₂p hxp₃m hxp₃p hyp₃m hyp₃p]
  have hlatN : bkpEqualPairModes (fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i)) =
      fun i ↦ akpLatticeShiftMode p₁ p₂ p₃ n (bkpEqualPairModes modes i) :=
    (akpLatticeShiftMode_bkpEqualPair modes p₁ p₂ p₃ n
      hxp₁m hxp₁p hyp₁m hyp₁p hxp₂m hxp₂p hyp₂m hyp₂p hxp₃m hxp₃p hyp₃m hyp₃p).symm
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [latShift1_apply, hlat, hlatN]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [shiftAKPModesFin_def, akpLatticeShiftMode_step1 n (hω₁ i)]
  · rw [latShift2_apply, hlat, hlatN]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [shiftAKPModesFin_def, akpLatticeShiftMode_step2 n (hω₂ i)]
  · rw [latShift3_apply, hlat, hlatN]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [shiftAKPModesFin_def, akpLatticeShiftMode_step3 n (hω₃ i)]
  · rw [latShift12_apply, hlat, hlatN]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    simp only [shiftAKPModesFin_def]
    rw [akpLatticeShiftMode_step1 (n.1, n.2.1 + 1, n.2.2) (hω₁ i),
      akpLatticeShiftMode_step2 n (hω₂ i)]
  · rw [latShift13_apply, hlat, hlatN]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    simp only [shiftAKPModesFin_def]
    rw [akpLatticeShiftMode_step1 (n.1, n.2.1, n.2.2 + 1) (hω₁ i),
      akpLatticeShiftMode_step3 n (hω₃ i)]
  · rw [latShift23_apply, hlat, hlatN]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    simp only [shiftAKPModesFin_def]
    rw [akpLatticeShiftMode_step2 (n.1, n.2.1, n.2.2 + 1) (hω₂ i),
      akpLatticeShiftMode_step3 n (hω₃ i)]
  · rw [latShift123_apply, hlat, hlatN]
    refine congrArg thetaAFin (funext fun i ↦ ?_)
    simp only [shiftAKPModesFin_def]
    rw [akpLatticeShiftMode_step1 (n.1, n.2.1 + 1, n.2.2 + 1) (hω₁ i),
      akpLatticeShiftMode_step2 (n.1, n.2.1, n.2.2 + 1) (hω₂ i),
      akpLatticeShiftMode_step3 n (hω₃ i)]

/-- **Statement 4.2 (`main.tex:367-378`)**: for arbitrary `g`-soliton BKP modes, the equal-pair
`2g`-soliton AKP field `bkpTypeALatticeField` satisfies the `(1,2)`, `(1,3)`, `(2,3)` square
factorizations (`\label{factor3}`), the radical square relation (`\label{H}`), and—wherever
`bkpTypeALatticeField modes p₁ p₂ p₃ n ≠ 0`—the 3D Euler lattice equation (`\label{EU}`). -/
theorem bkpTypeALatticeField_statement {g : ℕ} (modes : Fin g → BKPMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxy_sub : ∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j : Fin g, (modes i).paramY + (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i, (modes i).paramY - p₁ ≠ 0) (hyp₁p : ∀ i, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i, (modes i).paramY - p₂ ≠ 0) (hyp₂p : ∀ i, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i, (modes i).paramY - p₃ ≠ 0) (hyp₃p : ∀ i, (modes i).paramY + p₃ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let ϑ := bkpTypeALatticeField modes p₁ p₂ p₃
    let A₁₂ := bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₂ n
    let A₁₃ := bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₃ n
    let A₂₃ := bkpTypeAAuxField modes p₁ p₂ p₃ p₂ p₃ n
    let H := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) * A₁₂ * A₁₃ * A₂₃
    (latShift1 ϑ n * latShift2 ϑ n - η₃ ^ 2 * ϑ n * latShift12 ϑ n = (1 - η₃ ^ 2) * A₁₂ ^ 2 ∧
     latShift1 ϑ n * latShift3 ϑ n - η₂ ^ 2 * ϑ n * latShift13 ϑ n = (1 - η₂ ^ 2) * A₁₃ ^ 2 ∧
     latShift2 ϑ n * latShift3 ϑ n - η₁ ^ 2 * ϑ n * latShift23 ϑ n = (1 - η₁ ^ 2) * A₂₃ ^ 2) ∧
    IsEulerRadicalSq ϑ η₁ η₂ η₃ n H ∧
    (ϑ n ≠ 0 → SatisfiesEulerLatticeEq ϑ η₁ η₂ η₃ n H) := by
  let modesB : Fin g → BKPMode K := fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i)
  let modesN : Fin (2 * g) → AKPMode K := bkpEqualPairModes modesB
  have hxy : ∀ i j : Fin (2 * g), (modesN i).paramX - (modesN j).paramY ≠ 0 :=
    bkpEqualPairModes_sub_ne_zero modesB hxy_sub hxx hyy
  have hp_chk : ∀ p : K,
      (∀ i, (modes i).paramX - p ≠ 0) → (∀ i, (modes i).paramX + p ≠ 0) →
      (∀ i, (modes i).paramY - p ≠ 0) → (∀ i, (modes i).paramY + p ≠ 0) →
      (∀ a : Fin (2 * g), (modesN a).paramX + p ≠ 0) ∧
      (∀ a : Fin (2 * g), (modesN a).paramY - p ≠ 0) ∧
      (∀ a : Fin (2 * g), (modesN a).paramY + p ≠ 0) := by
    intro p hxm hxp hym hyp
    refine ⟨?_, ?_, ?_⟩ <;> intro a <;>
      simp only [modesN, bkpEqualPairModes_apply, modesB, bkpLatticeShiftMode_paramX,
        bkpLatticeShiftMode_paramY] <;> split_ifs
    · exact hxp _
    · intro h; exact hym _ (by linear_combination -h)
    · exact hym _
    · intro h; exact hxp _ (by linear_combination -h)
    · exact hyp _
    · intro h; exact hxm _ (by linear_combination -h)
  have hc1 := hp_chk p₁ hxp₁m hxp₁p hyp₁m hyp₁p
  have hc2 := hp_chk p₂ hxp₂m hxp₂p hyp₂m hyp₂p
  have hc3 := hp_chk p₃ hxp₃m hxp₃p hyp₃m hyp₃p
  have hC_ne : ∀ {c : K}, c ≠ 0 → RatFunc.C c ≠ 0 := fun hc h ↦
    hc (RatFunc.C_injective (h.trans (_root_.map_zero _).symm))
  have hsubR : ∀ i j : Fin g,
      RatFunc.C (modesB i).paramX - RatFunc.C (modesB j).paramY ≠ 0 := fun i j ↦ by
    rw [← map_sub]; exact hC_ne (hxy_sub i j)
  have hxxR : ∀ i j : Fin g,
      RatFunc.C (modesB i).paramX + RatFunc.C (modesB j).paramX ≠ 0 := fun i j ↦ by
    rw [← map_add]; exact hC_ne (hxx i j)
  have hyyR : ∀ i j : Fin g,
      RatFunc.C (modesB i).paramY + RatFunc.C (modesB j).paramY ≠ 0 := fun i j ↦ by
    rw [← map_add]; exact hC_ne (hyy i j)
  have hE := akpEulerElimination_of_liftSymm modesN p₁ p₂ p₃ hxy hp₁₂ hp₂₃ hp₃₁
    hc1.1 hc2.1 hc3.1 hc1.2.1 hc1.2.2 hc2.2.1 hc2.2.2 hc3.2.1 hc3.2.2 (fun s a b ↦ by
      let modesR : Fin g → BKPMode (RatFunc K) := fun k ↦
        ⟨RatFunc.C (modesB k).amp * s, RatFunc.C (modesB k).paramX, RatFunc.C (modesB k).paramY⟩
      let modesR2 : Fin g → BKPMode (RatFunc K) := fun k ↦
        ⟨RatFunc.C (shiftBKPMode p₂ (modesB k)).amp * s,
          RatFunc.C (modesB k).paramX, RatFunc.C (modesB k).paramY⟩
      have heq1 : ∀ i, liftAKPMode s (modesN i) = bkpEqualPairModes modesR i := fun i ↦ by
        dsimp only [modesN]
        rw [bkpEqualPairModes_def, bkpEqualPairModes_def]
        split_ifs <;> simp [liftAKPMode, modesR]
      have hsh_pair : shiftAKPModesFin p₂ modesN =
          bkpEqualPairModes (fun k ↦ shiftBKPMode p₂ (modesB k)) := by
        funext i
        dsimp only [modesN]
        simp only [shiftAKPModesFin_def]
        rw [bkpEqualPairModes_def, bkpEqualPairModes_def]
        split_ifs
        · ext <;> simp [shiftAKPMode_def, shiftBKPMode_def, modesB]
        · ext <;> simp only [shiftAKPMode_def, shiftBKPMode_def, modesB,
            bkpLatticeShiftMode_paramX, bkpLatticeShiftMode_paramY]
          rw [solitonShiftOmega_pair (hxp₂m _) (hxp₂p _) (hyp₂m _) (hyp₂p _)]
      have heq2 : ∀ i, liftAKPMode s (shiftAKPModesFin p₂ modesN i) =
          bkpEqualPairModes modesR2 i := fun i ↦ by
        rw [hsh_pair, bkpEqualPairModes_def, bkpEqualPairModes_def]
        split_ifs <;> simp [liftAKPMode, modesR2, shiftBKPMode_def]
      constructor
      · simp only [heq1]
        exact thetaAFin_bkpEqualPair_bilinearV_eq_U (RatFunc.C a) (RatFunc.C b) modesR
          hsubR hxxR hyyR
      · simp only [heq2]
        exact thetaAFin_bkpEqualPair_bilinearV_eq_U (RatFunc.C a) (RatFunc.C b) modesR2
          hsubR hxxR hyyR)
  have hm := bkpTypeALattice_matches_akp modes p₁ p₂ p₃ n
    hxp₁m hxp₁p hyp₁m hyp₁p hxp₂m hxp₂p hyp₂m hyp₂p hxp₃m hxp₃p hyp₃m hyp₃p
  have haux : ∀ a b, bkpTypeAAuxField modes p₁ p₂ p₃ a b n =
      thetaAFin (fun i ↦ akpBilinearShiftU a b (modesN i)) := fun a b ↦ by
    rw [bkpTypeAAuxField_apply, bkpEqualPairAuxModes_eq_akpBilinearShiftU]
  dsimp only
  rw [couplingEta_def] at hE ⊢
  dsimp only at hE ⊢
  refine ⟨?_, ?_, fun hϑ ↦ ?_⟩
  · simpa only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.1, haux p₁ p₂, haux p₁ p₃, haux p₂ p₃] using hE.1
  · rw [isEulerRadicalSq_iff]
    simpa only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.1, haux p₁ p₂, haux p₁ p₃, haux p₂ p₃] using hE.2.1
  · rw [satisfiesEulerLatticeEq_iff]
    have hcl := hE.2.2
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2, haux p₁ p₂, haux p₁ p₃, haux p₂ p₃] at hϑ ⊢
    dsimp only [modesN, modesB] at hcl hϑ ⊢
    rw [← mul_left_inj' hϑ, sub_mul, div_mul_cancel₀ _ hϑ]
    linear_combination hcl

/-- **Statement 4.2 (`main.tex:372-375`, `\label{factor3}`)**: the `(1,2)`, `(1,3)`, `(2,3)`
bilinear square factorizations for the `B`-type paired `2g`-soliton lattice field. -/
theorem bkpTypeALatticeField_factor3 {g : ℕ} (modes : Fin g → BKPMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxy_sub : ∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j : Fin g, (modes i).paramY + (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i, (modes i).paramY - p₁ ≠ 0) (hyp₁p : ∀ i, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i, (modes i).paramY - p₂ ≠ 0) (hyp₂p : ∀ i, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i, (modes i).paramY - p₃ ≠ 0) (hyp₃p : ∀ i, (modes i).paramY + p₃ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let ϑ := bkpTypeALatticeField modes p₁ p₂ p₃
    let A₁₂ := bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₂ n
    let A₁₃ := bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₃ n
    let A₂₃ := bkpTypeAAuxField modes p₁ p₂ p₃ p₂ p₃ n
    latShift1 ϑ n * latShift2 ϑ n - η₃ ^ 2 * ϑ n * latShift12 ϑ n = (1 - η₃ ^ 2) * A₁₂ ^ 2 ∧
    latShift1 ϑ n * latShift3 ϑ n - η₂ ^ 2 * ϑ n * latShift13 ϑ n = (1 - η₂ ^ 2) * A₁₃ ^ 2 ∧
    latShift2 ϑ n * latShift3 ϑ n - η₁ ^ 2 * ϑ n * latShift23 ϑ n = (1 - η₁ ^ 2) * A₂₃ ^ 2 :=
  (bkpTypeALatticeField_statement modes p₁ p₂ p₃ n hxy_sub hxx hyy hp₁₂ hp₂₃ hp₃₁
    hxp₁m hxp₁p hyp₁m hyp₁p hxp₂m hxp₂p hyp₂m hyp₂p hxp₃m hxp₃p hyp₃m hyp₃p).1

/-- **Statement 4.2 (`main.tex:377`, `\label{H}`)**: the radical-square identity for the
`B`-type paired `2g`-soliton field. -/
theorem bkpTypeALatticeField_isEulerRadicalSq {g : ℕ} (modes : Fin g → BKPMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxy_sub : ∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j : Fin g, (modes i).paramY + (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i, (modes i).paramY - p₁ ≠ 0) (hyp₁p : ∀ i, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i, (modes i).paramY - p₂ ≠ 0) (hyp₂p : ∀ i, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i, (modes i).paramY - p₃ ≠ 0) (hyp₃p : ∀ i, (modes i).paramY + p₃ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let H := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₂ n *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₃ n *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₂ p₃ n
    IsEulerRadicalSq (bkpTypeALatticeField modes p₁ p₂ p₃) η₁ η₂ η₃ n H :=
  (bkpTypeALatticeField_statement modes p₁ p₂ p₃ n hxy_sub hxx hyy hp₁₂ hp₂₃ hp₃₁
    hxp₁m hxp₁p hyp₁m hyp₁p hxp₂m hxp₂p hyp₂m hyp₂p hxp₃m hxp₃p hyp₃m hyp₃p).2.1

/-- **Statement 4.2 (`main.tex:367-372`, `\label{EU}`)**: the `B`-type paired `2g`-soliton
field solves the 3D Euler lattice equation `SatisfiesEulerLatticeEq`. -/
theorem bkpTypeALatticeField_satisfiesEulerLatticeEq {g : ℕ} (modes : Fin g → BKPMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxy_sub : ∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j : Fin g, (modes i).paramY + (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i, (modes i).paramY - p₁ ≠ 0) (hyp₁p : ∀ i, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i, (modes i).paramY - p₂ ≠ 0) (hyp₂p : ∀ i, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i, (modes i).paramY - p₃ ≠ 0) (hyp₃p : ∀ i, (modes i).paramY + p₃ ≠ 0)
    (hϑ : bkpTypeALatticeField modes p₁ p₂ p₃ n ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let H := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₂ n *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₃ n *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₂ p₃ n
    SatisfiesEulerLatticeEq (bkpTypeALatticeField modes p₁ p₂ p₃) η₁ η₂ η₃ n H :=
  (bkpTypeALatticeField_statement modes p₁ p₂ p₃ n hxy_sub hxx hyy hp₁₂ hp₂₃ hp₃₁
    hxp₁m hxp₁p hyp₁m hyp₁p hxp₂m hxp₂p hyp₂m hyp₂p hxp₃m hxp₃p hyp₃m hyp₃p).2.2 hϑ

end BKPLatticeSolutions

/-! ### 5. Non-vacuity witnesses -/

section NonVacuity

/-- **Non-vacuity witness for Statement 4.1**: a 2-soliton KdV configuration over `ℚ` at
`n = (0, 1, -1)` with `(p₁, p₂, p₃) = (1, 2, 4)` jointly satisfies all nondegeneracy hypotheses,
`ϑ(n) ≠ 0`, `H ≠ 0`, `IsEulerRadicalSq`, and `SatisfiesEulerLatticeEq`. -/
theorem kdvLatticeField_nonvacuity_witness :
    let modes : Fin 2 → KDVMode ℚ := ![⟨1, 3⟩, ⟨2, 5⟩]
    let p₁ : ℚ := 1; let p₂ : ℚ := 2; let p₃ : ℚ := 4
    let n : ℤ × ℤ × ℤ := (0, 1, -1)
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let H := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) *
      kdvAuxField modes p₁ p₂ p₃ p₁ p₂ n *
      kdvAuxField modes p₁ p₂ p₃ p₁ p₃ n *
      kdvAuxField modes p₁ p₂ p₃ p₂ p₃ n
    kdvLatticeField modes p₁ p₂ p₃ n ≠ 0 ∧ H ≠ 0 ∧
    IsEulerRadicalSq (kdvLatticeField modes p₁ p₂ p₃) η₁ η₂ η₃ n H ∧
    SatisfiesEulerLatticeEq (kdvLatticeField modes p₁ p₂ p₃) η₁ η₂ η₃ n H := by
  let modes : Fin 2 → KDVMode ℚ := ![⟨1, 3⟩, ⟨2, 5⟩]
  let p₁ : ℚ := 1; let p₂ : ℚ := 2; let p₃ : ℚ := 4; let n : ℤ × ℤ × ℤ := (0, 1, -1)
  have hxx : ∀ i j : Fin 2, (modes i).paramX + (modes j).paramX ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [modes]
  have hp₁₂ : p₁ + p₂ ≠ 0 := by norm_num [p₁, p₂]
  have hp₂₃ : p₂ + p₃ ≠ 0 := by norm_num [p₂, p₃]
  have hp₃₁ : p₃ + p₁ ≠ 0 := by norm_num [p₃, p₁]
  have h1m : ∀ i : Fin 2, (modes i).paramX - p₁ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₁]
  have h1p : ∀ i : Fin 2, (modes i).paramX + p₁ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₁]
  have h2m : ∀ i : Fin 2, (modes i).paramX - p₂ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₂]
  have h2p : ∀ i : Fin 2, (modes i).paramX + p₂ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₂]
  have h3m : ∀ i : Fin 2, (modes i).paramX - p₃ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₃]
  have h3p : ∀ i : Fin 2, (modes i).paramX + p₃ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₃]
  have hϑ : kdvLatticeField modes p₁ p₂ p₃ n ≠ 0 := by
    norm_num [kdvLatticeField_apply, thetaKDVFin_def, kdvLatticeShiftMode_def, cayleyE_def,
      List.ofFn_succ, thetaKDV_cons, thetaKDV_nil, kdvContract_def, kdvPhase_def,
      modes, p₁, p₂, p₃, n]
  have hH : 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) *
      kdvAuxField modes p₁ p₂ p₃ p₁ p₂ n *
      kdvAuxField modes p₁ p₂ p₃ p₁ p₃ n *
      kdvAuxField modes p₁ p₂ p₃ p₂ p₃ n ≠ 0 := by
    norm_num [kdvAuxField_apply, thetaKDVFin_def, kdvAuxMode_def, kdvLatticeShiftMode_def,
      cayleyE_def, List.ofFn_succ, thetaKDV_cons, thetaKDV_nil, kdvContract_def, kdvPhase_def,
      modes, p₁, p₂, p₃, n]
  exact ⟨hϑ, hH,
    kdvLatticeField_isEulerRadicalSq modes p₁ p₂ p₃ n hxx hp₁₂ hp₂₃ hp₃₁
      h1m h1p h2m h2p h3m h3p,
    kdvLatticeField_satisfiesEulerLatticeEq modes p₁ p₂ p₃ n hxx hp₁₂ hp₂₃ hp₃₁
      h1m h1p h2m h2p h3m h3p hϑ⟩

/-- **Non-vacuity witness for Statement 4.2**: a paired `2`-mode `B`-type configuration over `ℚ`
at `n = (1, 0, -1)` with `(p₁, p₂, p₃) = (1, 2, 4)` jointly satisfies all nondegeneracy
hypotheses, `ϑ(n) ≠ 0`, `H ≠ 0`, `IsEulerRadicalSq`, and `SatisfiesEulerLatticeEq`. -/
theorem bkpTypeALatticeField_nonvacuity_witness :
    let modes : Fin 1 → BKPMode ℚ := ![⟨1, 3, 5⟩]
    let p₁ : ℚ := 1; let p₂ : ℚ := 2; let p₃ : ℚ := 4
    let n : ℤ × ℤ × ℤ := (1, 0, -1)
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let H := 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₂ n *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₃ n *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₂ p₃ n
    bkpTypeALatticeField modes p₁ p₂ p₃ n ≠ 0 ∧ H ≠ 0 ∧
    IsEulerRadicalSq (bkpTypeALatticeField modes p₁ p₂ p₃) η₁ η₂ η₃ n H ∧
    SatisfiesEulerLatticeEq (bkpTypeALatticeField modes p₁ p₂ p₃) η₁ η₂ η₃ n H := by
  let modes : Fin 1 → BKPMode ℚ := ![⟨1, 3, 5⟩]
  let p₁ : ℚ := 1; let p₂ : ℚ := 2; let p₃ : ℚ := 4; let n : ℤ × ℤ × ℤ := (1, 0, -1)
  have hxy : ∀ i j : Fin 1, (modes i).paramX - (modes j).paramY ≠ 0 := by
    intro i j; fin_cases i; fin_cases j; norm_num [modes]
  have hxx : ∀ i j : Fin 1, (modes i).paramX + (modes j).paramX ≠ 0 := by
    intro i j; fin_cases i; fin_cases j; norm_num [modes]
  have hyy : ∀ i j : Fin 1, (modes i).paramY + (modes j).paramY ≠ 0 := by
    intro i j; fin_cases i; fin_cases j; norm_num [modes]
  have hp₁₂ : p₁ + p₂ ≠ 0 := by norm_num [p₁, p₂]
  have hp₂₃ : p₂ + p₃ ≠ 0 := by norm_num [p₂, p₃]
  have hp₃₁ : p₃ + p₁ ≠ 0 := by norm_num [p₃, p₁]
  have hx1m (i : Fin 1) : (modes i).paramX - p₁ ≠ 0 := by fin_cases i; norm_num [modes, p₁]
  have hx1p (i : Fin 1) : (modes i).paramX + p₁ ≠ 0 := by fin_cases i; norm_num [modes, p₁]
  have hy1m (i : Fin 1) : (modes i).paramY - p₁ ≠ 0 := by fin_cases i; norm_num [modes, p₁]
  have hy1p (i : Fin 1) : (modes i).paramY + p₁ ≠ 0 := by fin_cases i; norm_num [modes, p₁]
  have hx2m (i : Fin 1) : (modes i).paramX - p₂ ≠ 0 := by fin_cases i; norm_num [modes, p₂]
  have hx2p (i : Fin 1) : (modes i).paramX + p₂ ≠ 0 := by fin_cases i; norm_num [modes, p₂]
  have hy2m (i : Fin 1) : (modes i).paramY - p₂ ≠ 0 := by fin_cases i; norm_num [modes, p₂]
  have hy2p (i : Fin 1) : (modes i).paramY + p₂ ≠ 0 := by fin_cases i; norm_num [modes, p₂]
  have hx3m (i : Fin 1) : (modes i).paramX - p₃ ≠ 0 := by fin_cases i; norm_num [modes, p₃]
  have hx3p (i : Fin 1) : (modes i).paramX + p₃ ≠ 0 := by fin_cases i; norm_num [modes, p₃]
  have hy3m (i : Fin 1) : (modes i).paramY - p₃ ≠ 0 := by fin_cases i; norm_num [modes, p₃]
  have hy3p (i : Fin 1) : (modes i).paramY + p₃ ≠ 0 := by fin_cases i; norm_num [modes, p₃]
  have hof : ∀ f : Fin (2 * 1) → AKPMode ℚ, thetaAFin f = thetaA [f 0, f 1] := fun f ↦ by
    rw [thetaAFin_def]
    exact congrArg thetaA (List.ext_getElem (by simp) fun i hi1 hi2 ↦ by
      simp at hi2; match i with | 0 => simp | 1 => simp | _ + 2 => omega)
  have hϑ : bkpTypeALatticeField modes p₁ p₂ p₃ n ≠ 0 := by
    rw [bkpTypeALatticeField_apply, hof]
    simp only [thetaA_cons, thetaA_nil]
    norm_num [modes, p₁, p₂, p₃, n]
    norm_num [solitonShiftOmega_def, cayleyE_def, akpPhase_def]
  have hH : 8 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₂ n *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₁ p₃ n *
      bkpTypeAAuxField modes p₁ p₂ p₃ p₂ p₃ n ≠ 0 := by
    rw [bkpTypeAAuxField_apply, bkpTypeAAuxField_apply, bkpTypeAAuxField_apply, hof, hof, hof]
    simp only [thetaA_cons, thetaA_nil, bkpEqualPairAuxModes_def]
    norm_num [modes, p₁, p₂, p₃, n]
    norm_num [solitonShiftOmega_def, cayleyE_def, akpPhase_def]
  exact ⟨hϑ, hH,
    bkpTypeALatticeField_isEulerRadicalSq modes p₁ p₂ p₃ n hxy hxx hyy hp₁₂ hp₂₃ hp₃₁
      hx1m hx1p hy1m hy1p hx2m hx2p hy2m hy2p hx3m hx3p hy3m hy3p,
    bkpTypeALatticeField_satisfiesEulerLatticeEq modes p₁ p₂ p₃ n hxy hxx hyy hp₁₂ hp₂₃ hp₃₁
      hx1m hx1p hy1m hy1p hx2m hx2p hy2m hy2p hx3m hx3p hy3m hy3p hϑ⟩

end NonVacuity

end Papers.arxiv_2303_17726
