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

public import Papers.arxiv_2303_17726.LatticeSolutions

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Appendix A: AKP Cubic System and Reduction to the Hirota–Miwa Equation

Formalization of Appendix A (`main.tex:382-415`) of Sergey M. Sergeev, *"On difference equations
with `$B$'-type solitons on three dimensional lattice"* (`arXiv:2303.17726v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Statement 4.3 (Appendix A, Eq. (A.1), `main.tex:385-408`): the AKP triple field
   `ϑ^{(j)}(n) = Θ([(y + p_j)/(x + p_j) F(n), ...])` solves the three coupled cubic lattice
   equations `SatisfiesAKPCubicSystem`.
2. Reduction (`main.tex:410-414`): under the `B`-type pairing `bkpPairedModes`, Statement 3.2
   (`thetaAFin_bkpShiftedPaired_eq_tauBFin_mul_shift`) factors `ϑ^{(j)}(n) = τ(n) τ_j(n)`,
   reducing every equation of `SatisfiesAKPCubicSystem` to the Hirota–Miwa bilinear equation
   `SatisfiesHirotaMiwaEq` (Eq. (A.4)) for `tauBLatticeField`.

## Main declarations

* `SatisfiesAKPCubicSystem`, `akpTripleField`, `akpTripleField_satisfiesAKPCubicSystem`: Statement
  4.3 (Appendix A, Eq. (A.1)).
* `SatisfiesHirotaMiwaEq`, `tauBLatticeField`: the 3D Hirota–Miwa equation (Eq. (A.4)) and BKP
  lattice field.
* `akpTripleField_bkpPairedModes_eq`, `akpCubicSystem_bkpPaired_factor`,
  `tauBLatticeField_satisfiesHirotaMiwaEq`: Statement 3.2 factorization and reduction to
  Eq. (A.4) for arbitrary soliton genus `g`.
* `appendixA_nonvacuity_witness`: explicit 2-soliton rational witness satisfying Statement 4.3
  (Appendix A) and the Hirota–Miwa equation with nonvanishing factors.

## Source correspondence

* Eq. (A.1) (`main.tex:385-408`): `SatisfiesAKPCubicSystem`, `akpTripleField`,
  `akpTripleField_satisfiesAKPCubicSystem`.
* Eq. (A.4) (`main.tex:410-414`): `SatisfiesHirotaMiwaEq`, `tauBLatticeField`,
  `akpTripleField_bkpPairedModes_eq`, `akpCubicSystem_bkpPaired_factor`,
  `tauBLatticeField_satisfiesHirotaMiwaEq`.
-/

public section

namespace Papers.arxiv_2303_17726

/-! ### 1. Statement 4.3 (Appendix A): AKP triple solution to the cubic system (Eq. (A.1)) -/

section AppendixACubicSystem

/-- The coupled three-dimensional cubic lattice system (`\label{main}`, `main.tex:385-397`). -/
def SatisfiesAKPCubicSystem {R : Type*} [CommRing R]
    (ϑ₁ ϑ₂ ϑ₃ : ℤ × ℤ × ℤ → R) (η₁ η₂ η₃ η₀ : R) (n : ℤ × ℤ × ℤ) : Prop :=
  η₁ * ϑ₁ n * ϑ₂ (n.1, n.2.1, n.2.2 + 1) * ϑ₃ (n.1, n.2.1 + 1, n.2.2) +
    η₂ * ϑ₁ (n.1, n.2.1, n.2.2 + 1) * ϑ₂ n * ϑ₃ (n.1, n.2.1 + 1, n.2.2) +
    η₃ * ϑ₁ (n.1, n.2.1 + 1, n.2.2) * ϑ₂ (n.1, n.2.1, n.2.2 + 1) * ϑ₃ n +
    η₀ * ϑ₁ (n.1, n.2.1 + 1, n.2.2 + 1) * ϑ₂ n * ϑ₃ n = 0 ∧
  η₁ * ϑ₁ n * ϑ₂ (n.1, n.2.1, n.2.2 + 1) * ϑ₃ (n.1 + 1, n.2.1, n.2.2) +
    η₂ * ϑ₁ (n.1, n.2.1, n.2.2 + 1) * ϑ₂ n * ϑ₃ (n.1 + 1, n.2.1, n.2.2) +
    η₃ * ϑ₁ (n.1, n.2.1, n.2.2 + 1) * ϑ₂ (n.1 + 1, n.2.1, n.2.2) * ϑ₃ n +
    η₀ * ϑ₁ n * ϑ₂ (n.1 + 1, n.2.1, n.2.2 + 1) * ϑ₃ n = 0 ∧
  η₁ * ϑ₁ n * ϑ₂ (n.1 + 1, n.2.1, n.2.2) * ϑ₃ (n.1, n.2.1 + 1, n.2.2) +
    η₂ * ϑ₁ (n.1, n.2.1 + 1, n.2.2) * ϑ₂ n * ϑ₃ (n.1 + 1, n.2.1, n.2.2) +
    η₃ * ϑ₁ (n.1, n.2.1 + 1, n.2.2) * ϑ₂ (n.1 + 1, n.2.1, n.2.2) * ϑ₃ n +
    η₀ * ϑ₁ n * ϑ₂ n * ϑ₃ (n.1 + 1, n.2.1 + 1, n.2.2) = 0

theorem satisfiesAKPCubicSystem_def {R : Type*} [CommRing R]
    (ϑ₁ ϑ₂ ϑ₃ : ℤ × ℤ × ℤ → R) (η₁ η₂ η₃ η₀ : R) (n : ℤ × ℤ × ℤ) :
    SatisfiesAKPCubicSystem ϑ₁ ϑ₂ ϑ₃ η₁ η₂ η₃ η₀ n =
      (η₁ * ϑ₁ n * ϑ₂ (n.1, n.2.1, n.2.2 + 1) * ϑ₃ (n.1, n.2.1 + 1, n.2.2) +
        η₂ * ϑ₁ (n.1, n.2.1, n.2.2 + 1) * ϑ₂ n * ϑ₃ (n.1, n.2.1 + 1, n.2.2) +
        η₃ * ϑ₁ (n.1, n.2.1 + 1, n.2.2) * ϑ₂ (n.1, n.2.1, n.2.2 + 1) * ϑ₃ n +
        η₀ * ϑ₁ (n.1, n.2.1 + 1, n.2.2 + 1) * ϑ₂ n * ϑ₃ n = 0 ∧
      η₁ * ϑ₁ n * ϑ₂ (n.1, n.2.1, n.2.2 + 1) * ϑ₃ (n.1 + 1, n.2.1, n.2.2) +
        η₂ * ϑ₁ (n.1, n.2.1, n.2.2 + 1) * ϑ₂ n * ϑ₃ (n.1 + 1, n.2.1, n.2.2) +
        η₃ * ϑ₁ (n.1, n.2.1, n.2.2 + 1) * ϑ₂ (n.1 + 1, n.2.1, n.2.2) * ϑ₃ n +
        η₀ * ϑ₁ n * ϑ₂ (n.1 + 1, n.2.1, n.2.2 + 1) * ϑ₃ n = 0 ∧
      η₁ * ϑ₁ n * ϑ₂ (n.1 + 1, n.2.1, n.2.2) * ϑ₃ (n.1, n.2.1 + 1, n.2.2) +
        η₂ * ϑ₁ (n.1, n.2.1 + 1, n.2.2) * ϑ₂ n * ϑ₃ (n.1 + 1, n.2.1, n.2.2) +
        η₃ * ϑ₁ (n.1, n.2.1 + 1, n.2.2) * ϑ₂ (n.1 + 1, n.2.1, n.2.2) * ϑ₃ n +
        η₀ * ϑ₁ n * ϑ₂ n * ϑ₃ (n.1 + 1, n.2.1 + 1, n.2.2) = 0) := by
  delta SatisfiesAKPCubicSystem; rfl

theorem satisfiesAKPCubicSystem_iff {R : Type*} [CommRing R]
    (ϑ₁ ϑ₂ ϑ₃ : ℤ × ℤ × ℤ → R) (η₁ η₂ η₃ η₀ : R) (n : ℤ × ℤ × ℤ) :
    SatisfiesAKPCubicSystem ϑ₁ ϑ₂ ϑ₃ η₁ η₂ η₃ η₀ n ↔
      η₁ * ϑ₁ n * ϑ₂ (n.1, n.2.1, n.2.2 + 1) * ϑ₃ (n.1, n.2.1 + 1, n.2.2) +
        η₂ * ϑ₁ (n.1, n.2.1, n.2.2 + 1) * ϑ₂ n * ϑ₃ (n.1, n.2.1 + 1, n.2.2) +
        η₃ * ϑ₁ (n.1, n.2.1 + 1, n.2.2) * ϑ₂ (n.1, n.2.1, n.2.2 + 1) * ϑ₃ n +
        η₀ * ϑ₁ (n.1, n.2.1 + 1, n.2.2 + 1) * ϑ₂ n * ϑ₃ n = 0 ∧
      η₁ * ϑ₁ n * ϑ₂ (n.1, n.2.1, n.2.2 + 1) * ϑ₃ (n.1 + 1, n.2.1, n.2.2) +
        η₂ * ϑ₁ (n.1, n.2.1, n.2.2 + 1) * ϑ₂ n * ϑ₃ (n.1 + 1, n.2.1, n.2.2) +
        η₃ * ϑ₁ (n.1, n.2.1, n.2.2 + 1) * ϑ₂ (n.1 + 1, n.2.1, n.2.2) * ϑ₃ n +
        η₀ * ϑ₁ n * ϑ₂ (n.1 + 1, n.2.1, n.2.2 + 1) * ϑ₃ n = 0 ∧
      η₁ * ϑ₁ n * ϑ₂ (n.1 + 1, n.2.1, n.2.2) * ϑ₃ (n.1, n.2.1 + 1, n.2.2) +
        η₂ * ϑ₁ (n.1, n.2.1 + 1, n.2.2) * ϑ₂ n * ϑ₃ (n.1 + 1, n.2.1, n.2.2) +
        η₃ * ϑ₁ (n.1, n.2.1 + 1, n.2.2) * ϑ₂ (n.1 + 1, n.2.1, n.2.2) * ϑ₃ n +
        η₀ * ϑ₁ n * ϑ₂ n * ϑ₃ (n.1 + 1, n.2.1 + 1, n.2.2) = 0 := by
  rw [satisfiesAKPCubicSystem_def]

variable {K : Type*} [Field K]

/-- Lattice-shifted `j`-th AKP field `ϑ^{(j)}(n) = Θ([(y + p_j)/(x + p_j) F(n), ...])`
(`main.tex:406`). -/
def akpTripleField {N : ℕ} (modes : Fin N → AKPMode K) (p₁ p₂ p₃ : K) (j : Fin 3)
    (n : ℤ × ℤ × ℤ) : K :=
  let pj := match j with | 0 => p₁ | 1 => p₂ | 2 => p₃
  thetaAFin fun i ↦ akpHalfShiftPlus pj (akpLatticeShiftMode p₁ p₂ p₃ n (modes i))

theorem akpTripleField_def {N : ℕ} (modes : Fin N → AKPMode K) (p₁ p₂ p₃ : K) (j : Fin 3) :
    akpTripleField modes p₁ p₂ p₃ j = fun n ↦
      let pj := match j with | 0 => p₁ | 1 => p₂ | 2 => p₃
      thetaAFin fun i ↦ akpHalfShiftPlus pj (akpLatticeShiftMode p₁ p₂ p₃ n (modes i)) := by
  delta akpTripleField; rfl

theorem akpTripleField_apply {N : ℕ} (modes : Fin N → AKPMode K) (p₁ p₂ p₃ : K) (j : Fin 3)
    (n : ℤ × ℤ × ℤ) :
    akpTripleField modes p₁ p₂ p₃ j n =
      let pj := match j with | 0 => p₁ | 1 => p₂ | 2 => p₃
      thetaAFin fun i ↦ akpHalfShiftPlus pj (akpLatticeShiftMode p₁ p₂ p₃ n (modes i)) := by
  delta akpTripleField; rfl

private theorem akpCubicEq1_general {N : ℕ} (modes : Fin N → AKPMode K) (p₁ p₂ p₃ : K)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁ : ∀ i : Fin N, (modes i).paramX + p₁ ≠ 0)
    (hyp₁p : ∀ i : Fin N, (modes i).paramY + p₁ ≠ 0)
    (hxp₂ : ∀ i : Fin N, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i : Fin N, (modes i).paramY - p₂ ≠ 0)
    (hyp₂p : ∀ i : Fin N, (modes i).paramY + p₂ ≠ 0)
    (hxp₃ : ∀ i : Fin N, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i : Fin N, (modes i).paramY - p₃ ≠ 0)
    (hyp₃p : ∀ i : Fin N, (modes i).paramY + p₃ ≠ 0) :
    let η₁ := cayleyE p₂ p₃; let η₂ := cayleyE p₃ p₁; let η₃ := cayleyE p₁ p₂
    let η₀ := η₁ * η₂ * η₃
    let t1 := thetaAFin fun i ↦ akpHalfShiftPlus p₁ (modes i)
    let t1_2 := thetaAFin fun i ↦ akpHalfShiftPlus p₁ (shiftAKPMode p₂ (modes i))
    let t1_3 := thetaAFin fun i ↦ akpHalfShiftPlus p₁ (shiftAKPMode p₃ (modes i))
    let t1_23 := thetaAFin fun i ↦
      akpHalfShiftPlus p₁ (shiftAKPMode p₂ (shiftAKPMode p₃ (modes i)))
    let t2 := thetaAFin fun i ↦ akpHalfShiftPlus p₂ (modes i)
    let t2_3 := thetaAFin fun i ↦ akpHalfShiftPlus p₂ (shiftAKPMode p₃ (modes i))
    let t3 := thetaAFin fun i ↦ akpHalfShiftPlus p₃ (modes i)
    let t3_2 := thetaAFin fun i ↦ akpHalfShiftPlus p₃ (shiftAKPMode p₂ (modes i))
    η₁ * t1 * t2_3 * t3_2 + η₂ * t1_3 * t2 * t3_2 +
      η₃ * t1_2 * t2_3 * t3 + η₀ * t1_23 * t2 * t3 = 0 := by
  intro η₁ η₂ η₃ η₀ t1 t1_2 t1_3 t1_23 t2 t2_3 t3 t3_2
  let base : Fin N → AKPMode K := fun i ↦
    akpHalfShiftPlus p₁ (akpHalfShiftPlus p₂ (akpHalfShiftPlus p₃ (modes i)))
  let aux := thetaAFin fun i ↦ akpElemShift (-p₃) (akpElemShift p₃ (base i))
  have ht1 : thetaAFin (fun i ↦ akpElemShift (-p₂) (akpElemShift (-p₃) (base i))) = t1 := by
    congr 1; funext i; ext <;> simp only [base, akpElemShift_amp, akpHalfShiftPlus_amp,
      akpElemShift_paramX, akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY,
      sub_neg_eq_add]
    have := hxp₁ i; have := hxp₂ i; have := hyp₂p i; have := hxp₃ i; have := hyp₃p i; field_simp
  have ht1_2 : thetaAFin (fun i ↦ akpElemShift p₂ (akpElemShift (-p₃) (base i))) = t1_2 := by
    congr 1; funext i; ext <;> simp only [base, shiftAKPMode_def, solitonShiftOmega_def,
      cayleyE_def, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY, sub_neg_eq_add]
    have := hxp₁ i; have := hxp₂ i; have := hyp₂m i; have := hyp₂p i
    have := hxp₃ i; have := hyp₃p i; field_simp
  have ht1_3 : thetaAFin (fun i ↦ akpElemShift (-p₂) (akpElemShift p₃ (base i))) = t1_3 := by
    congr 1; funext i; ext <;> simp only [base, shiftAKPMode_def, solitonShiftOmega_def,
      cayleyE_def, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY, sub_neg_eq_add]
    have := hxp₁ i; have := hxp₂ i; have := hyp₂p i
    have := hxp₃ i; have := hyp₃m i; have := hyp₃p i; field_simp
  have ht1_23 : thetaAFin (fun i ↦ akpElemShift p₂ (akpElemShift p₃ (base i))) = t1_23 := by
    congr 1; funext i; ext <;> simp only [base, shiftAKPMode_def, solitonShiftOmega_def,
      cayleyE_def, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY]
    have := hxp₁ i; have := hxp₂ i; have := hyp₂m i; have := hyp₂p i
    have := hxp₃ i; have := hyp₃m i; have := hyp₃p i; field_simp
  have ht2 : thetaAFin (fun i ↦ akpElemShift (-p₁) (akpElemShift (-p₃) (base i))) = t2 := by
    congr 1; funext i; ext <;> simp only [base, akpElemShift_amp, akpHalfShiftPlus_amp,
      akpElemShift_paramX, akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY,
      sub_neg_eq_add]
    have := hxp₁ i; have := hyp₁p i; have := hxp₂ i; have := hxp₃ i; have := hyp₃p i; field_simp
  have ht2_3 : thetaAFin (fun i ↦ akpElemShift (-p₁) (akpElemShift p₃ (base i))) = t2_3 := by
    congr 1; funext i; ext <;> simp only [base, shiftAKPMode_def, solitonShiftOmega_def,
      cayleyE_def, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY, sub_neg_eq_add]
    have := hxp₁ i; have := hyp₁p i; have := hxp₂ i
    have := hxp₃ i; have := hyp₃m i; have := hyp₃p i; field_simp
  have ht3 : thetaAFin (fun i ↦ akpElemShift (-p₁) (akpElemShift (-p₂) (base i))) = t3 := by
    congr 1; funext i; ext <;> simp only [base, akpElemShift_amp, akpHalfShiftPlus_amp,
      akpElemShift_paramX, akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY,
      sub_neg_eq_add]
    have := hxp₁ i; have := hyp₁p i; have := hxp₂ i; have := hyp₂p i; have := hxp₃ i; field_simp
  have ht3_2 : thetaAFin (fun i ↦ akpElemShift (-p₁) (akpElemShift p₂ (base i))) = t3_2 := by
    congr 1; funext i; ext <;> simp only [base, shiftAKPMode_def, solitonShiftOmega_def,
      cayleyE_def, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY, sub_neg_eq_add]
    have := hxp₁ i; have := hyp₁p i; have := hxp₂ i; have := hyp₂m i; have := hyp₂p i
    have := hxp₃ i; field_simp
  have hxy_base : ∀ i j : Fin N, (base i).paramX - (base j).paramY ≠ 0 := by
    simpa only [base, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY] using hxy
  have hfay1 := akpFay4 base (-p₁) (-p₂) (-p₃) p₃ hxy_base
    (fun i ↦ by simpa [base, sub_neg_eq_add] using hyp₁p i)
    (fun i ↦ by simpa [base, sub_neg_eq_add] using hyp₂p i)
    (fun i ↦ by simpa [base, sub_neg_eq_add] using hyp₃p i)
    (fun i ↦ by simpa [base] using hyp₃m i)
  rw [ht2, ht1_3, ht1, ht2_3, ht3] at hfay1
  have hp₁₃ : p₁ + p₃ ≠ 0 := by rw [add_comm]; exact hp₃₁
  have heq1 : η₁ * t1 * t2_3 + η₂ * t1_3 * t2 = (η₁ + η₂) * t3 * aux := by
    have hdiv := congrArg (fun x : K ↦ x / ((p₁ + p₃) * (p₂ + p₃))) hfay1
    simp only [η₁, η₂, cayleyE_def]
    have hA : (-p₁ - -p₃) * (-p₂ - p₃) * t2 * t1_3 / ((p₁ + p₃) * (p₂ + p₃)) =
        -((p₃ - p₁) / (p₃ + p₁)) * t1_3 * t2 := by field_simp; ring
    have hB : ((-p₁ - p₃) * (-p₂ - -p₃) * t1 * t2_3 +
        (-p₁ - -p₂) * (-p₃ - p₃) * t3 * aux) / ((p₁ + p₃) * (p₂ + p₃)) =
        (p₂ - p₃) / (p₂ + p₃) * t1 * t2_3 -
          ((p₂ - p₃) / (p₂ + p₃) + (p₃ - p₁) / (p₃ + p₁)) * t3 * aux := by field_simp; ring
    rw [hA, hB] at hdiv; linear_combination -hdiv
  have hfay2 := akpFay4 base (-p₁) p₂ (-p₃) p₃ hxy_base
    (fun i ↦ by simpa [base, sub_neg_eq_add] using hyp₁p i)
    (fun i ↦ by simpa [base] using hyp₂m i)
    (fun i ↦ by simpa [base, sub_neg_eq_add] using hyp₃p i)
    (fun i ↦ by simpa [base] using hyp₃m i)
  rw [ht2, ht1_23, ht1_2, ht2_3, ht3_2] at hfay2
  have heq2 : η₃ * t1_2 * t2_3 + η₀ * t1_23 * t2 = -(η₁ + η₂) * t3_2 * aux := by
    have hdiv := congrArg (fun x : K ↦ (p₁ - p₂) / ((p₁ + p₂) * (p₁ + p₃) * (p₂ + p₃)) * x) hfay2
    simp only [η₀, η₁, η₂, η₃, cayleyE_def]
    have hA : (p₁ - p₂) / ((p₁ + p₂) * (p₁ + p₃) * (p₂ + p₃)) *
        ((-p₁ - -p₃) * (p₂ - p₃) * t2 * t1_23) =
        (p₂ - p₃) / (p₂ + p₃) * ((p₃ - p₁) / (p₃ + p₁)) * ((p₁ - p₂) / (p₁ + p₂)) *
          t1_23 * t2 := by field_simp; ring
    have hB : (p₁ - p₂) / ((p₁ + p₂) * (p₁ + p₃) * (p₂ + p₃)) *
        ((-p₁ - p₃) * (p₂ - -p₃) * t1_2 * t2_3 + (-p₁ - p₂) * (-p₃ - p₃) * t3_2 * aux) =
        -((p₁ - p₂) / (p₁ + p₂) * t1_2 * t2_3) -
          ((p₂ - p₃) / (p₂ + p₃) + (p₃ - p₁) / (p₃ + p₁)) * t3_2 * aux := by field_simp; ring
    rw [hA, hB] at hdiv; linear_combination hdiv
  calc η₁ * t1 * t2_3 * t3_2 + η₂ * t1_3 * t2 * t3_2 +
        η₃ * t1_2 * t2_3 * t3 + η₀ * t1_23 * t2 * t3
      = (η₁ * t1 * t2_3 + η₂ * t1_3 * t2) * t3_2 + (η₃ * t1_2 * t2_3 + η₀ * t1_23 * t2) * t3 := by
        ring
    _ = ((η₁ + η₂) * t3 * aux) * t3_2 + (-(η₁ + η₂) * t3_2 * aux) * t3 := by rw [heq1, heq2]
    _ = 0 := by ring

/-- **Statement 4.3 (Appendix A, `main.tex:385-408`, Eq. (A.1))**: for every `N : ℕ`, every `n :
ℤ³`,
and every nondegenerate mode family `modes : Fin N → AKPMode K`, the lattice-shifted AKP triple
`(akpTripleField modes p₁ p₂ p₃ 0, ... 1, ... 2)` satisfies all three equations of
`SatisfiesAKPCubicSystem`. -/
theorem akpTripleField_satisfiesAKPCubicSystem {N : ℕ} (modes : Fin N → AKPMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i : Fin N, (modes i).paramX - p₁ ≠ 0)
    (hxp₁p : ∀ i : Fin N, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i : Fin N, (modes i).paramY - p₁ ≠ 0)
    (hyp₁p : ∀ i : Fin N, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i : Fin N, (modes i).paramX - p₂ ≠ 0)
    (hxp₂p : ∀ i : Fin N, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i : Fin N, (modes i).paramY - p₂ ≠ 0)
    (hyp₂p : ∀ i : Fin N, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i : Fin N, (modes i).paramX - p₃ ≠ 0)
    (hxp₃p : ∀ i : Fin N, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i : Fin N, (modes i).paramY - p₃ ≠ 0)
    (hyp₃p : ∀ i : Fin N, (modes i).paramY + p₃ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    SatisfiesAKPCubicSystem
      (akpTripleField modes p₁ p₂ p₃ 0)
      (akpTripleField modes p₁ p₂ p₃ 1)
      (akpTripleField modes p₁ p₂ p₃ 2)
      η₁ η₂ η₃ (η₁ * η₂ * η₃) n := by
  let modesN : Fin N → AKPMode K := fun i ↦ akpLatticeShiftMode p₁ p₂ p₃ n (modes i)
  have hω₁ : ∀ i : Fin N, solitonShiftOmega p₁ (modes i).paramX (modes i).paramY ≠ 0 :=
    fun i ↦ solitonShiftOmega_ne_zero (hxp₁m i) (hxp₁p i) (hyp₁m i) (hyp₁p i)
  have hω₂ : ∀ i : Fin N, solitonShiftOmega p₂ (modes i).paramX (modes i).paramY ≠ 0 :=
    fun i ↦ solitonShiftOmega_ne_zero (hxp₂m i) (hxp₂p i) (hyp₂m i) (hyp₂p i)
  have hω₃ : ∀ i : Fin N, solitonShiftOmega p₃ (modes i).paramX (modes i).paramY ≠ 0 :=
    fun i ↦ solitonShiftOmega_ne_zero (hxp₃m i) (hxp₃p i) (hyp₃m i) (hyp₃p i)
  have hshift1 : ∀ j : Fin 3, akpTripleField modes p₁ p₂ p₃ j (n.1 + 1, n.2.1, n.2.2) =
      let pj := match j with | 0 => p₁ | 1 => p₂ | 2 => p₃
      thetaAFin fun i ↦ akpHalfShiftPlus pj (shiftAKPMode p₁ (modesN i)) := fun j ↦ by
    rw [akpTripleField_apply]; refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [akpLatticeShiftMode_step1 n (hω₁ i)]; fin_cases j <;> rfl
  have hshift2 : ∀ j : Fin 3, akpTripleField modes p₁ p₂ p₃ j (n.1, n.2.1 + 1, n.2.2) =
      let pj := match j with | 0 => p₁ | 1 => p₂ | 2 => p₃
      thetaAFin fun i ↦ akpHalfShiftPlus pj (shiftAKPMode p₂ (modesN i)) := fun j ↦ by
    rw [akpTripleField_apply]; refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [akpLatticeShiftMode_step2 n (hω₂ i)]; fin_cases j <;> rfl
  have hshift3 : ∀ j : Fin 3, akpTripleField modes p₁ p₂ p₃ j (n.1, n.2.1, n.2.2 + 1) =
      let pj := match j with | 0 => p₁ | 1 => p₂ | 2 => p₃
      thetaAFin fun i ↦ akpHalfShiftPlus pj (shiftAKPMode p₃ (modesN i)) := fun j ↦ by
    rw [akpTripleField_apply]; refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [akpLatticeShiftMode_step3 n (hω₃ i)]; fin_cases j <;> rfl
  have hshift23 : akpTripleField modes p₁ p₂ p₃ 0 (n.1, n.2.1 + 1, n.2.2 + 1) =
      thetaAFin fun i ↦ akpHalfShiftPlus p₁ (shiftAKPMode p₂ (shiftAKPMode p₃ (modesN i))) := by
    rw [akpTripleField_apply]; refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [akpLatticeShiftMode_step2 (n.1, n.2.1, n.2.2 + 1) (hω₂ i),
      akpLatticeShiftMode_step3 n (hω₃ i)]
  have hshift13 : akpTripleField modes p₁ p₂ p₃ 1 (n.1 + 1, n.2.1, n.2.2 + 1) =
      thetaAFin fun i ↦ akpHalfShiftPlus p₂ (shiftAKPMode p₁ (shiftAKPMode p₃ (modesN i))) := by
    rw [akpTripleField_apply]; refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [akpLatticeShiftMode_step1 (n.1, n.2.1, n.2.2 + 1) (hω₁ i),
      akpLatticeShiftMode_step3 n (hω₃ i)]
  have hshift12 : akpTripleField modes p₁ p₂ p₃ 2 (n.1 + 1, n.2.1 + 1, n.2.2) =
      thetaAFin fun i ↦ akpHalfShiftPlus p₃ (shiftAKPMode p₁ (shiftAKPMode p₂ (modesN i))) := by
    rw [akpTripleField_apply]; refine congrArg thetaAFin (funext fun i ↦ ?_)
    rw [akpLatticeShiftMode_step1 (n.1, n.2.1 + 1, n.2.2) (hω₁ i),
      akpLatticeShiftMode_step2 n (hω₂ i)]
  have hbase0 : akpTripleField modes p₁ p₂ p₃ 0 n =
      thetaAFin fun i ↦ akpHalfShiftPlus p₁ (modesN i) := akpTripleField_apply modes p₁ p₂ p₃ 0 n
  have hbase1 : akpTripleField modes p₁ p₂ p₃ 1 n =
      thetaAFin fun i ↦ akpHalfShiftPlus p₂ (modesN i) := akpTripleField_apply modes p₁ p₂ p₃ 1 n
  have hbase2 : akpTripleField modes p₁ p₂ p₃ 2 n =
      thetaAFin fun i ↦ akpHalfShiftPlus p₃ (modesN i) := akpTripleField_apply modes p₁ p₂ p₃ 2 n
  have hxyN : ∀ i j : Fin N, (modesN i).paramX - (modesN j).paramY ≠ 0 := by
    simpa only [modesN, akpLatticeShiftMode_paramX, akpLatticeShiftMode_paramY] using hxy
  have hxN1 : ∀ i : Fin N, (modesN i).paramX + p₁ ≠ 0 := by
    simpa only [modesN, akpLatticeShiftMode_paramX] using hxp₁p
  have hyN1p : ∀ i : Fin N, (modesN i).paramY + p₁ ≠ 0 := by
    simpa only [modesN, akpLatticeShiftMode_paramY] using hyp₁p
  have hyN1m : ∀ i : Fin N, (modesN i).paramY - p₁ ≠ 0 := by
    simpa only [modesN, akpLatticeShiftMode_paramY] using hyp₁m
  have hxN2 : ∀ i : Fin N, (modesN i).paramX + p₂ ≠ 0 := by
    simpa only [modesN, akpLatticeShiftMode_paramX] using hxp₂p
  have hyN2m : ∀ i : Fin N, (modesN i).paramY - p₂ ≠ 0 := by
    simpa only [modesN, akpLatticeShiftMode_paramY] using hyp₂m
  have hyN2p : ∀ i : Fin N, (modesN i).paramY + p₂ ≠ 0 := by
    simpa only [modesN, akpLatticeShiftMode_paramY] using hyp₂p
  have hxN3 : ∀ i : Fin N, (modesN i).paramX + p₃ ≠ 0 := by
    simpa only [modesN, akpLatticeShiftMode_paramX] using hxp₃p
  have hyN3m : ∀ i : Fin N, (modesN i).paramY - p₃ ≠ 0 := by
    simpa only [modesN, akpLatticeShiftMode_paramY] using hyp₃m
  have hyN3p : ∀ i : Fin N, (modesN i).paramY + p₃ ≠ 0 := by
    simpa only [modesN, akpLatticeShiftMode_paramY] using hyp₃p
  have heq1 := akpCubicEq1_general modesN p₁ p₂ p₃ hxyN hp₁₂ hp₂₃ hp₃₁
    hxN1 hyN1p hxN2 hyN2m hyN2p hxN3 hyN3m hyN3p
  have heq2 := akpCubicEq1_general modesN p₂ p₁ p₃ hxyN (by rw [add_comm]; exact hp₁₂)
    (by rw [add_comm]; exact hp₃₁) (by rw [add_comm]; exact hp₂₃)
    hxN2 hyN2p hxN1 hyN1m hyN1p hxN3 hyN3m hyN3p
  have heq3 := akpCubicEq1_general modesN p₃ p₁ p₂ hxyN hp₃₁ hp₁₂ hp₂₃
    hxN3 hyN3p hxN1 hyN1m hyN1p hxN2 hyN2m hyN2p
  rw [couplingEta_def]
  dsimp only
  rw [satisfiesAKPCubicSystem_iff]
  simp only [hbase0, hbase1, hbase2, hshift1, hshift2, hshift3, hshift23, hshift13, hshift12]
  refine ⟨heq1, ?_, ?_⟩
  · dsimp only at heq2 ⊢
    rw [cayleyE_swap p₃ p₁, cayleyE_swap p₂ p₃, cayleyE_swap p₁ p₂] at heq2
    linear_combination -heq2
  · dsimp only at heq3 ⊢
    linear_combination heq3

end AppendixACubicSystem

/-! ### 2. Factorization via Statement 3.2 and reduction to Hirota–Miwa (`\label{HM}`) -/

section HirotaMiwa

/-- The 3D Hirota–Miwa discrete BKP equation (`\label{HM}`, `main.tex:413`):
`η₁ τ₁ τ₂₃ + η₂ τ₂ τ₁₃ + η₃ τ₃ τ₁₂ + η₀ τ τ₁₂₃ = 0`. -/
def SatisfiesHirotaMiwaEq {R : Type*} [CommRing R]
    (τ : ℤ × ℤ × ℤ → R) (η₁ η₂ η₃ η₀ : R) (n : ℤ × ℤ × ℤ) : Prop :=
  η₁ * latShift1 τ n * latShift23 τ n +
    η₂ * latShift2 τ n * latShift13 τ n +
    η₃ * latShift3 τ n * latShift12 τ n +
    η₀ * τ n * latShift123 τ n = 0

theorem satisfiesHirotaMiwaEq_def {R : Type*} [CommRing R]
    (τ : ℤ × ℤ × ℤ → R) (η₁ η₂ η₃ η₀ : R) (n : ℤ × ℤ × ℤ) :
    SatisfiesHirotaMiwaEq τ η₁ η₂ η₃ η₀ n =
      (η₁ * latShift1 τ n * latShift23 τ n +
        η₂ * latShift2 τ n * latShift13 τ n +
        η₃ * latShift3 τ n * latShift12 τ n +
        η₀ * τ n * latShift123 τ n = 0) := by
  delta SatisfiesHirotaMiwaEq; rfl

theorem satisfiesHirotaMiwaEq_iff {R : Type*} [CommRing R]
    (τ : ℤ × ℤ × ℤ → R) (η₁ η₂ η₃ η₀ : R) (n : ℤ × ℤ × ℤ) :
    SatisfiesHirotaMiwaEq τ η₁ η₂ η₃ η₀ n ↔
      η₁ * latShift1 τ n * latShift23 τ n +
        η₂ * latShift2 τ n * latShift13 τ n +
        η₃ * latShift3 τ n * latShift12 τ n +
        η₀ * τ n * latShift123 τ n = 0 := by
  rw [satisfiesHirotaMiwaEq_def]

variable {K : Type*} [Field K]

/-- Lattice-evolved `g`-soliton BKP `τ`-function `τ(n) = τ_B([f ω₁^{n₁} ω₂^{n₂} ω₃^{n₃}, ...])`. -/
def tauBLatticeField {g : ℕ} (modes : Fin g → BKPMode K) (p₁ p₂ p₃ : K)
    (n : ℤ × ℤ × ℤ) : K :=
  tauBFin fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i)

theorem tauBLatticeField_def {g : ℕ} (modes : Fin g → BKPMode K) (p₁ p₂ p₃ : K) :
    tauBLatticeField modes p₁ p₂ p₃ =
      fun n ↦ tauBFin fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i) := by
  delta tauBLatticeField; rfl

theorem tauBLatticeField_apply {g : ℕ} (modes : Fin g → BKPMode K) (p₁ p₂ p₃ : K)
    (n : ℤ × ℤ × ℤ) :
    tauBLatticeField modes p₁ p₂ p₃ n =
      tauBFin fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i) := by
  delta tauBLatticeField; rfl

theorem akpHalfShiftPlus_bkpPairedModes {g : ℕ} (p : K) (modes : Fin g → BKPMode K) :
    (fun c ↦ akpHalfShiftPlus p (bkpPairedModes modes c)) = bkpShiftedPairedModes p modes := by
  funext c
  rw [bkpPairedModes_def, bkpShiftedPairedModes_def]
  split_ifs with hc
  · ext <;> simp only [akpHalfShiftPlus_amp, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY,
      bkpPairAKP_fst_amp, bkpPairAKP_fst_paramX, bkpPairAKP_fst_paramY,
      bkpShiftedPairAKP_fst_amp, bkpShiftedPairAKP_fst_paramX, bkpShiftedPairAKP_fst_paramY]
    ring
  · ext <;> simp only [akpHalfShiftPlus_amp, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY,
      bkpPairAKP_snd_amp, bkpPairAKP_snd_paramX, bkpPairAKP_snd_paramY,
      bkpShiftedPairAKP_snd_amp, bkpShiftedPairAKP_snd_paramX, bkpShiftedPairAKP_snd_paramY]
    set m := modes ⟨(c : ℕ) / 2, by omega⟩
    rw [mul_div_assoc, show (-m.paramX + p) / (-m.paramY + p) = (m.paramX - p) / (m.paramY - p) by
      rw [show -m.paramX + p = -(m.paramX - p) by ring,
        show -m.paramY + p = -(m.paramY - p) by ring, neg_div_neg_eq]]
    ring

theorem akpLatticeShiftMode_bkpPairedModes {g : ℕ} (modes : Fin g → BKPMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ)
    (hxp₁m : ∀ i, (modes i).paramX - p₁ ≠ 0) (hxp₁p : ∀ i, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i, (modes i).paramY - p₁ ≠ 0) (hyp₁p : ∀ i, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i, (modes i).paramX - p₂ ≠ 0) (hxp₂p : ∀ i, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i, (modes i).paramY - p₂ ≠ 0) (hyp₂p : ∀ i, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i, (modes i).paramX - p₃ ≠ 0) (hxp₃p : ∀ i, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i, (modes i).paramY - p₃ ≠ 0) (hyp₃p : ∀ i, (modes i).paramY + p₃ ≠ 0) :
    (fun c ↦ akpLatticeShiftMode p₁ p₂ p₃ n (bkpPairedModes modes c)) =
      bkpPairedModes (fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i)) := by
  funext c
  rw [bkpPairedModes_def, bkpPairedModes_def]
  split_ifs with hc
  · ext <;> simp [akpLatticeShiftMode_def, bkpLatticeShiftMode_def, bkpPairAKP_def]; ring
  · ext <;> simp only [akpLatticeShiftMode_amp, akpLatticeShiftMode_paramX,
      akpLatticeShiftMode_paramY, bkpPairAKP_snd_amp, bkpPairAKP_snd_paramX,
      bkpPairAKP_snd_paramY, bkpLatticeShiftMode_amp, bkpLatticeShiftMode_paramX,
      bkpLatticeShiftMode_paramY]
    rw [solitonShiftOmega_pair (hxp₁m _) (hxp₁p _) (hyp₁m _) (hyp₁p _),
      solitonShiftOmega_pair (hxp₂m _) (hxp₂p _) (hyp₂m _) (hyp₂p _),
      solitonShiftOmega_pair (hxp₃m _) (hxp₃p _) (hyp₃m _) (hyp₃p _)]
    ring

/-- **Statement 3.2 factorization on the 3D lattice (`main.tex:410-411`, `\label{factor2}`)**:
under the `B`-type pairing `bkpPairedModes`, the AKP triple field factors as
`ϑ^{(0)}(n) = τ(n) τ₁(n)`, `ϑ^{(1)}(n) = τ(n) τ₂(n)`, `ϑ^{(2)}(n) = τ(n) τ₃(n)`. -/
theorem akpTripleField_bkpPairedModes_eq {g : ℕ} (modes : Fin g → BKPMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (h2 : (2 : K) ≠ 0)
    (hxy_add : ∀ i : Fin g, (modes i).paramX + (modes i).paramY ≠ 0)
    (hxy_sub : ∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j : Fin g, (modes i).paramY + (modes j).paramY ≠ 0)
    (hxp₁m : ∀ i : Fin g, (modes i).paramX - p₁ ≠ 0)
    (hxp₁p : ∀ i : Fin g, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i : Fin g, (modes i).paramY - p₁ ≠ 0)
    (hyp₁p : ∀ i : Fin g, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i : Fin g, (modes i).paramX - p₂ ≠ 0)
    (hxp₂p : ∀ i : Fin g, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i : Fin g, (modes i).paramY - p₂ ≠ 0)
    (hyp₂p : ∀ i : Fin g, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i : Fin g, (modes i).paramX - p₃ ≠ 0)
    (hxp₃p : ∀ i : Fin g, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i : Fin g, (modes i).paramY - p₃ ≠ 0)
    (hyp₃p : ∀ i : Fin g, (modes i).paramY + p₃ ≠ 0) :
    let τ := tauBLatticeField modes p₁ p₂ p₃
    akpTripleField (bkpPairedModes modes) p₁ p₂ p₃ 0 n = τ n * latShift1 τ n ∧
    akpTripleField (bkpPairedModes modes) p₁ p₂ p₃ 1 n = τ n * latShift2 τ n ∧
    akpTripleField (bkpPairedModes modes) p₁ p₂ p₃ 2 n = τ n * latShift3 τ n := by
  let modesN : Fin g → BKPMode K := fun i ↦ bkpLatticeShiftMode p₁ p₂ p₃ n (modes i)
  have hlat : ∀ c, akpLatticeShiftMode p₁ p₂ p₃ n (bkpPairedModes modes c) =
      bkpPairedModes modesN c :=
    congrFun (akpLatticeShiftMode_bkpPairedModes modes p₁ p₂ p₃ n
      hxp₁m hxp₁p hyp₁m hyp₁p hxp₂m hxp₂p hyp₂m hyp₂p hxp₃m hxp₃p hyp₃m hyp₃p)
  have hω₁ : ∀ i, solitonShiftOmega p₁ (modes i).paramX (modes i).paramY ≠ 0 :=
    fun i ↦ solitonShiftOmega_ne_zero (hxp₁m i) (hxp₁p i) (hyp₁m i) (hyp₁p i)
  have hω₂ : ∀ i, solitonShiftOmega p₂ (modes i).paramX (modes i).paramY ≠ 0 :=
    fun i ↦ solitonShiftOmega_ne_zero (hxp₂m i) (hxp₂p i) (hyp₂m i) (hyp₂p i)
  have hω₃ : ∀ i, solitonShiftOmega p₃ (modes i).paramX (modes i).paramY ≠ 0 :=
    fun i ↦ solitonShiftOmega_ne_zero (hxp₃m i) (hxp₃p i) (hyp₃m i) (hyp₃p i)
  have hxy_addN : ∀ i : Fin g, (modesN i).paramX + (modesN i).paramY ≠ 0 := by
    simpa only [modesN, bkpLatticeShiftMode_paramX, bkpLatticeShiftMode_paramY] using hxy_add
  have hxy_subN : ∀ i j : Fin g, (modesN i).paramX - (modesN j).paramY ≠ 0 := by
    simpa only [modesN, bkpLatticeShiftMode_paramX, bkpLatticeShiftMode_paramY] using hxy_sub
  have hxxN : ∀ i j : Fin g, (modesN i).paramX + (modesN j).paramX ≠ 0 := by
    simpa only [modesN, bkpLatticeShiftMode_paramX] using hxx
  have hyyN : ∀ i j : Fin g, (modesN i).paramY + (modesN j).paramY ≠ 0 := by
    simpa only [modesN, bkpLatticeShiftMode_paramY] using hyy
  refine ⟨?_, ?_, ?_⟩
  · rw [akpTripleField_apply]; dsimp only
    simp_rw [hlat]
    rw [akpHalfShiftPlus_bkpPairedModes,
      thetaAFin_bkpShiftedPaired_eq_tauBFin_mul_shift p₁ modesN h2 hxy_addN hxy_subN hxxN hyyN
        (fun i ↦ by simpa only [modesN, bkpLatticeShiftMode_paramX] using hxp₁p i)
        (fun i ↦ by simpa only [modesN, bkpLatticeShiftMode_paramY] using hyp₁p i)
        (fun i ↦ by simpa only [modesN, bkpLatticeShiftMode_paramY] using hyp₁m i),
      latShift1_apply, tauBLatticeField_apply, tauBLatticeField_apply]
    congr 2; funext i; rw [shiftBKPModesFin_def]
    exact (bkpLatticeShiftMode_step1 n (hω₁ i)).symm
  · rw [akpTripleField_apply]; dsimp only
    simp_rw [hlat]
    rw [akpHalfShiftPlus_bkpPairedModes,
      thetaAFin_bkpShiftedPaired_eq_tauBFin_mul_shift p₂ modesN h2 hxy_addN hxy_subN hxxN hyyN
        (fun i ↦ by simpa only [modesN, bkpLatticeShiftMode_paramX] using hxp₂p i)
        (fun i ↦ by simpa only [modesN, bkpLatticeShiftMode_paramY] using hyp₂p i)
        (fun i ↦ by simpa only [modesN, bkpLatticeShiftMode_paramY] using hyp₂m i),
      latShift2_apply, tauBLatticeField_apply, tauBLatticeField_apply]
    congr 2; funext i; rw [shiftBKPModesFin_def]
    exact (bkpLatticeShiftMode_step2 n (hω₂ i)).symm
  · rw [akpTripleField_apply]; dsimp only
    simp_rw [hlat]
    rw [akpHalfShiftPlus_bkpPairedModes,
      thetaAFin_bkpShiftedPaired_eq_tauBFin_mul_shift p₃ modesN h2 hxy_addN hxy_subN hxxN hyyN
        (fun i ↦ by simpa only [modesN, bkpLatticeShiftMode_paramX] using hxp₃p i)
        (fun i ↦ by simpa only [modesN, bkpLatticeShiftMode_paramY] using hyp₃p i)
        (fun i ↦ by simpa only [modesN, bkpLatticeShiftMode_paramY] using hyp₃m i),
      latShift3_apply, tauBLatticeField_apply, tauBLatticeField_apply]
    congr 2; funext i; rw [shiftBKPModesFin_def]
    exact (bkpLatticeShiftMode_step3 n (hω₃ i)).symm

/-- **Cubic system factorization (`main.tex:410-414`)**: under `bkpPairedModes`, all three
equations of `SatisfiesAKPCubicSystem` factor explicitly into products of four `τ` values with the
Hirota–Miwa expression `η₁ τ₁ τ₂₃ + η₂ τ₂ τ₁₃ + η₃ τ₃ τ₁₂ + η₁ η₂ η₃ τ τ₁₂₃`. -/
theorem akpCubicSystem_bkpPaired_factor {g : ℕ} (modes : Fin g → BKPMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (h2 : (2 : K) ≠ 0)
    (hxy_add : ∀ i : Fin g, (modes i).paramX + (modes i).paramY ≠ 0)
    (hxy_sub : ∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j : Fin g, (modes i).paramY + (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i : Fin g, (modes i).paramX - p₁ ≠ 0)
    (hxp₁p : ∀ i : Fin g, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i : Fin g, (modes i).paramY - p₁ ≠ 0)
    (hyp₁p : ∀ i : Fin g, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i : Fin g, (modes i).paramX - p₂ ≠ 0)
    (hxp₂p : ∀ i : Fin g, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i : Fin g, (modes i).paramY - p₂ ≠ 0)
    (hyp₂p : ∀ i : Fin g, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i : Fin g, (modes i).paramX - p₃ ≠ 0)
    (hxp₃p : ∀ i : Fin g, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i : Fin g, (modes i).paramY - p₃ ≠ 0)
    (hyp₃p : ∀ i : Fin g, (modes i).paramY + p₃ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let τ := tauBLatticeField modes p₁ p₂ p₃
    let hm := η₁ * latShift1 τ n * latShift23 τ n + η₂ * latShift2 τ n * latShift13 τ n +
      η₃ * latShift3 τ n * latShift12 τ n + (η₁ * η₂ * η₃) * τ n * latShift123 τ n
    (τ n * latShift2 τ n * latShift3 τ n * latShift23 τ n) * hm = 0 ∧
    (τ n * latShift1 τ n * latShift3 τ n * latShift13 τ n) * hm = 0 ∧
    (τ n * latShift1 τ n * latShift2 τ n * latShift12 τ n) * hm = 0 := by
  have hpair_xy : ∀ a b : Fin (2 * g),
      (bkpPairedModes modes a).paramX - (bkpPairedModes modes b).paramY ≠ 0 := fun a b ↦ by
    rw [bkpPairedModes_def, bkpPairedModes_def]
    split_ifs <;> simp only [bkpPairAKP_fst_paramX, bkpPairAKP_fst_paramY,
      bkpPairAKP_snd_paramX, bkpPairAKP_snd_paramY]
    · exact hxy_sub _ _
    · rw [sub_neg_eq_add]; exact hxx _ _
    · exact fun he ↦ hyy ⟨(a : ℕ) / 2, by omega⟩ ⟨(b : ℕ) / 2, by omega⟩
        (by linear_combination -he)
    · exact fun he ↦ hxy_sub ⟨(b : ℕ) / 2, by omega⟩ ⟨(a : ℕ) / 2, by omega⟩
        (by linear_combination he)
  have hp_chk : ∀ (p : K),
      (∀ i, (modes i).paramX - p ≠ 0) → (∀ i, (modes i).paramX + p ≠ 0) →
      (∀ i, (modes i).paramY - p ≠ 0) → (∀ i, (modes i).paramY + p ≠ 0) →
      (∀ a, (bkpPairedModes modes a).paramX - p ≠ 0) ∧
      (∀ a, (bkpPairedModes modes a).paramX + p ≠ 0) ∧
      (∀ a, (bkpPairedModes modes a).paramY - p ≠ 0) ∧
      (∀ a, (bkpPairedModes modes a).paramY + p ≠ 0) := by
    intro p hxm hxp hym hyp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a <;> rw [bkpPairedModes_def] <;> split_ifs <;>
      simp only [bkpPairAKP_fst_paramX, bkpPairAKP_fst_paramY, bkpPairAKP_snd_paramX,
        bkpPairAKP_snd_paramY]
    · exact hxm _
    · intro h; exact hyp _ (by linear_combination -h)
    · exact hxp _
    · intro h; exact hym _ (by linear_combination -h)
    · exact hym _
    · intro h; exact hxp _ (by linear_combination -h)
    · exact hyp _
    · intro h; exact hxm _ (by linear_combination -h)
  have hc1 := hp_chk p₁ hxp₁m hxp₁p hyp₁m hyp₁p
  have hc2 := hp_chk p₂ hxp₂m hxp₂p hyp₂m hyp₂p
  have hc3 := hp_chk p₃ hxp₃m hxp₃p hyp₃m hyp₃p
  have hcubic := akpTripleField_satisfiesAKPCubicSystem (bkpPairedModes modes) p₁ p₂ p₃ n
    hpair_xy hp₁₂ hp₂₃ hp₃₁
    hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2
    hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
    hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2
  have hf := fun m' ↦ akpTripleField_bkpPairedModes_eq modes p₁ p₂ p₃ m' h2
    hxy_add hxy_sub hxx hyy
    hxp₁m hxp₁p hyp₁m hyp₁p hxp₂m hxp₂p hyp₂m hyp₂p hxp₃m hxp₃p hyp₃m hyp₃p
  have h0 := hf n
  have h1 := hf (n.1 + 1, n.2.1, n.2.2)
  have h2s := hf (n.1, n.2.1 + 1, n.2.2)
  have h3 := hf (n.1, n.2.1, n.2.2 + 1)
  have h23 := hf (n.1, n.2.1 + 1, n.2.2 + 1)
  have h13 := hf (n.1 + 1, n.2.1, n.2.2 + 1)
  have h12 := hf (n.1 + 1, n.2.1 + 1, n.2.2)
  rw [couplingEta_def] at hcubic ⊢
  dsimp only at hcubic ⊢
  rw [satisfiesAKPCubicSystem_iff] at hcubic
  rcases hcubic with ⟨eq1, eq2, eq3⟩
  rw [h0.1, h0.2.1, h0.2.2, h2s.1, h2s.2.2, h3.1, h3.2.1, h23.1] at eq1
  rw [h0.1, h0.2.1, h0.2.2, h1.2.1, h1.2.2, h3.1, h3.2.1, h13.2.1] at eq2
  rw [h0.1, h0.2.1, h0.2.2, h1.2.1, h1.2.2, h2s.1, h2s.2.2, h12.2.2] at eq3
  simp only [latShift1_apply, latShift2_apply, latShift3_apply,
    latShift12_apply, latShift13_apply, latShift23_apply, latShift123_apply] at eq1 eq2 eq3 ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination eq1
  · linear_combination eq2
  · linear_combination eq3

private noncomputable def liftBKPMode (s : RatFunc K) (m : BKPMode K) : BKPMode (RatFunc K) :=
  ⟨RatFunc.C m.amp * s, RatFunc.C m.paramX, RatFunc.C m.paramY⟩

private noncomputable def tauBPoly {g : ℕ} (modes : Fin g → BKPMode K) (sp : Polynomial K) :
    Polynomial K :=
  ∑ I : Finset (Fin g), Polynomial.C (bkpSubsetTerm modes I) * sp ^ I.card

private theorem algebraMap_tauBPoly {g : ℕ} (modes : Fin g → BKPMode K) (sp : Polynomial K) :
    algebraMap (Polynomial K) (RatFunc K) (tauBPoly modes sp) =
      tauBFin (fun i ↦ liftBKPMode (algebraMap (Polynomial K) (RatFunc K) sp) (modes i)) := by
  rw [tauBPoly, map_sum, tauBFin_eq_sum_powerset]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [bkpSubsetTerm_def, liftBKPMode]
  have hp1 : (∏ i ∈ I, (RatFunc.C (modes i).amp *
      algebraMap (Polynomial K) (RatFunc K) sp)) =
      (∏ i ∈ I, RatFunc.C (modes i).amp) *
        (algebraMap (Polynomial K) (RatFunc K) sp) ^ I.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hp2 : (∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
      bkpPhase (RatFunc.C (modes i).paramX) (RatFunc.C (modes i).paramY)
        (RatFunc.C (modes j).paramX) (RatFunc.C (modes j).paramY)) =
      RatFunc.C (∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
        bkpPhase (modes i).paramX (modes i).paramY (modes j).paramX (modes j).paramY) := by
    simp only [bkpPhase_def, cayleyE_def, map_prod, map_sub, map_add, map_mul, map_div₀]
  rw [map_mul, map_pow, RatFunc.algebraMap_C, map_mul, map_prod RatFunc.C, hp1, hp2]
  ring

private theorem eval_zero_tauBPoly {g : ℕ} (modes : Fin g → BKPMode K) :
    (tauBPoly modes (1 - Polynomial.X)).eval 0 = tauBFin modes := by
  change (Polynomial.evalRingHom (0 : K)) (tauBPoly modes (1 - Polynomial.X)) = tauBFin modes
  rw [tauBPoly, map_sum, tauBFin_eq_sum_powerset]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp

private theorem eval_one_tauBPoly {g : ℕ} (modes : Fin g → BKPMode K) :
    (tauBPoly modes (1 - Polynomial.X)).eval 1 = 1 := by
  change (Polynomial.evalRingHom (1 : K)) (tauBPoly modes (1 - Polynomial.X)) = 1
  rw [tauBPoly, map_sum, Finset.sum_eq_single ∅]
  · simp; simp [bkpSubsetTerm_def]
  · intro I _ hI
    have hc : I.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
    simp [zero_pow hc]
  · intro h; exact (h (Finset.mem_univ ∅)).elim

private theorem tauBPoly_ne_zero {g : ℕ} (modes : Fin g → BKPMode K) :
    tauBPoly modes (1 - Polynomial.X) ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  rw [eval_one_tauBPoly, Polynomial.eval_zero] at h1
  exact one_ne_zero h1

/-- **Hirota–Miwa bilinear equation for `tauBLatticeField` (`\label{HM}`, `main.tex:410-414`)**:
for every soliton genus `g : ℕ`, every nondegenerate mode family `modes : Fin g → BKPMode K` over a
field `K` with `2 ≠ 0`, and every lattice site `n : ℤ × ℤ × ℤ`, `tauBLatticeField` satisfies
`SatisfiesHirotaMiwaEq`. -/
theorem tauBLatticeField_satisfiesHirotaMiwaEq {g : ℕ} (modes : Fin g → BKPMode K)
    (p₁ p₂ p₃ : K) (n : ℤ × ℤ × ℤ) (h2 : (2 : K) ≠ 0)
    (hxy_add : ∀ i : Fin g, (modes i).paramX + (modes i).paramY ≠ 0)
    (hxy_sub : ∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j : Fin g, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j : Fin g, (modes i).paramY + (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0) (hp₃₁ : p₃ + p₁ ≠ 0)
    (hxp₁m : ∀ i : Fin g, (modes i).paramX - p₁ ≠ 0)
    (hxp₁p : ∀ i : Fin g, (modes i).paramX + p₁ ≠ 0)
    (hyp₁m : ∀ i : Fin g, (modes i).paramY - p₁ ≠ 0)
    (hyp₁p : ∀ i : Fin g, (modes i).paramY + p₁ ≠ 0)
    (hxp₂m : ∀ i : Fin g, (modes i).paramX - p₂ ≠ 0)
    (hxp₂p : ∀ i : Fin g, (modes i).paramX + p₂ ≠ 0)
    (hyp₂m : ∀ i : Fin g, (modes i).paramY - p₂ ≠ 0)
    (hyp₂p : ∀ i : Fin g, (modes i).paramY + p₂ ≠ 0)
    (hxp₃m : ∀ i : Fin g, (modes i).paramX - p₃ ≠ 0)
    (hxp₃p : ∀ i : Fin g, (modes i).paramX + p₃ ≠ 0)
    (hyp₃m : ∀ i : Fin g, (modes i).paramY - p₃ ≠ 0)
    (hyp₃p : ∀ i : Fin g, (modes i).paramY + p₃ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    SatisfiesHirotaMiwaEq (tauBLatticeField modes p₁ p₂ p₃) η₁ η₂ η₃ (η₁ * η₂ * η₃) n := by
  let sp : Polynomial K := 1 - Polynomial.X
  let s : RatFunc K := algebraMap (Polynomial K) (RatFunc K) sp
  let modesR : Fin g → BKPMode (RatFunc K) := fun i ↦ liftBKPMode s (modes i)
  have hC_ne : ∀ {c : K}, c ≠ 0 → RatFunc.C c ≠ 0 := fun hc h ↦
    hc (RatFunc.C_injective (h.trans (_root_.map_zero _).symm))
  have h2R : (2 : RatFunc K) ≠ 0 := by
    rw [show (2 : RatFunc K) = RatFunc.C 2 from (map_ofNat RatFunc.C 2).symm]
    exact hC_ne h2
  have hpx : ∀ i, (modesR i).paramX = RatFunc.C (modes i).paramX := fun _ ↦ rfl
  have hpy : ∀ i, (modesR i).paramY = RatFunc.C (modes i).paramY := fun _ ↦ rfl
  have hfac := (akpCubicSystem_bkpPaired_factor modesR (RatFunc.C p₁) (RatFunc.C p₂)
    (RatFunc.C p₃) n h2R
    (fun i ↦ by rw [hpx, hpy, ← map_add]; exact hC_ne (hxy_add i))
    (fun i j ↦ by rw [hpx, hpy, ← map_sub]; exact hC_ne (hxy_sub i j))
    (fun i j ↦ by rw [hpx i, hpx j, ← map_add]; exact hC_ne (hxx i j))
    (fun i j ↦ by rw [hpy i, hpy j, ← map_add]; exact hC_ne (hyy i j))
    (by rw [← map_add]; exact hC_ne hp₁₂)
    (by rw [← map_add]; exact hC_ne hp₂₃)
    (by rw [← map_add]; exact hC_ne hp₃₁)
    (fun i ↦ by rw [hpx, ← map_sub]; exact hC_ne (hxp₁m i))
    (fun i ↦ by rw [hpx, ← map_add]; exact hC_ne (hxp₁p i))
    (fun i ↦ by rw [hpy, ← map_sub]; exact hC_ne (hyp₁m i))
    (fun i ↦ by rw [hpy, ← map_add]; exact hC_ne (hyp₁p i))
    (fun i ↦ by rw [hpx, ← map_sub]; exact hC_ne (hxp₂m i))
    (fun i ↦ by rw [hpx, ← map_add]; exact hC_ne (hxp₂p i))
    (fun i ↦ by rw [hpy, ← map_sub]; exact hC_ne (hyp₂m i))
    (fun i ↦ by rw [hpy, ← map_add]; exact hC_ne (hyp₂p i))
    (fun i ↦ by rw [hpx, ← map_sub]; exact hC_ne (hxp₃m i))
    (fun i ↦ by rw [hpx, ← map_add]; exact hC_ne (hxp₃p i))
    (fun i ↦ by rw [hpy, ← map_sub]; exact hC_ne (hyp₃m i))
    (fun i ↦ by rw [hpy, ← map_add]; exact hC_ne (hyp₃p i))).1
  let ms : (ℤ × ℤ × ℤ) → Fin g → BKPMode K := fun m' i ↦
    bkpLatticeShiftMode p₁ p₂ p₃ m' (modes i)
  have hlat_eq : ∀ m', tauBLatticeField modesR (RatFunc.C p₁) (RatFunc.C p₂) (RatFunc.C p₃) m' =
      algebraMap (Polynomial K) (RatFunc K) (tauBPoly (ms m') sp) := fun m' ↦ by
    rw [tauBLatticeField_apply, algebraMap_tauBPoly]
    congr 1; funext i
    ext <;> simp only [modesR, ms, liftBKPMode, bkpLatticeShiftMode_amp,
      bkpLatticeShiftMode_paramX, bkpLatticeShiftMode_paramY, solitonShiftOmega_def, cayleyE_def]
    simp only [map_div₀, map_sub, map_add, map_mul, map_zpow₀]; ring
  let n2 := (n.1, n.2.1 + 1, n.2.2)
  let n3 := (n.1, n.2.1, n.2.2 + 1)
  let n23 := (n.1, n.2.1 + 1, n.2.2 + 1)
  let n1 := (n.1 + 1, n.2.1, n.2.2)
  let n13 := (n.1 + 1, n.2.1, n.2.2 + 1)
  let n12 := (n.1 + 1, n.2.1 + 1, n.2.2)
  let n123 := (n.1 + 1, n.2.1 + 1, n.2.2 + 1)
  have hP0 : (tauBPoly (ms n) sp * tauBPoly (ms n2) sp *
        tauBPoly (ms n3) sp * tauBPoly (ms n23) sp) *
      (Polynomial.C (cayleyE p₂ p₃) * tauBPoly (ms n1) sp * tauBPoly (ms n23) sp +
        Polynomial.C (cayleyE p₃ p₁) * tauBPoly (ms n2) sp * tauBPoly (ms n13) sp +
        Polynomial.C (cayleyE p₁ p₂) * tauBPoly (ms n3) sp * tauBPoly (ms n12) sp +
        (Polynomial.C (cayleyE p₂ p₃) * Polynomial.C (cayleyE p₃ p₁) *
          Polynomial.C (cayleyE p₁ p₂)) * tauBPoly (ms n) sp * tauBPoly (ms n123) sp) = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [map_zero]
    simp only [map_mul, map_add, RatFunc.algebraMap_C]
    have he : ∀ a b : K, RatFunc.C (cayleyE a b) = cayleyE (RatFunc.C a) (RatFunc.C b) :=
      fun a b ↦ by rw [cayleyE_def, cayleyE_def, map_div₀, map_sub, map_add]
    rw [he p₂ p₃, he p₃ p₁, he p₁ p₂]
    rw [couplingEta_def] at hfac
    dsimp only [latShift1_apply, latShift2_apply, latShift3_apply,
      latShift12_apply, latShift13_apply, latShift23_apply, latShift123_apply] at hfac
    simp only [hlat_eq] at hfac
    simpa only [n1, n2, n3, n12, n13, n23, n123] using hfac
  have hnz : tauBPoly (ms n) sp * tauBPoly (ms n2) sp *
      tauBPoly (ms n3) sp * tauBPoly (ms n23) sp ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (tauBPoly_ne_zero _) (tauBPoly_ne_zero _))
      (tauBPoly_ne_zero _)) (tauBPoly_ne_zero _)
  have hHM_poly : Polynomial.C (cayleyE p₂ p₃) * tauBPoly (ms n1) sp * tauBPoly (ms n23) sp +
      Polynomial.C (cayleyE p₃ p₁) * tauBPoly (ms n2) sp * tauBPoly (ms n13) sp +
      Polynomial.C (cayleyE p₁ p₂) * tauBPoly (ms n3) sp * tauBPoly (ms n12) sp +
      (Polynomial.C (cayleyE p₂ p₃) * Polynomial.C (cayleyE p₃ p₁) *
        Polynomial.C (cayleyE p₁ p₂)) * tauBPoly (ms n) sp * tauBPoly (ms n123) sp = 0 :=
    (mul_eq_zero.mp hP0).resolve_left hnz
  have hev := congrArg (Polynomial.eval 0) hHM_poly
  dsimp only [sp] at hev
  simp only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_zero_tauBPoly] at hev
  dsimp only [ms] at hev
  rw [couplingEta_def]
  dsimp only
  rw [satisfiesHirotaMiwaEq_iff]
  simpa only [latShift1_apply, latShift2_apply, latShift3_apply,
    latShift12_apply, latShift13_apply, latShift23_apply, latShift123_apply,
    tauBLatticeField_apply, n1, n2, n3, n12, n13, n23, n123] using hev

end HirotaMiwa

/-! ### 3. Non-vacuity witness -/

section NonVacuity

/-- **Non-vacuity witness for Appendix A (Statement 4.3)**: an explicit 2-soliton rational `B`-type
configuration over `ℚ` at `n = (1, 0, -1)` with `(p₁, p₂, p₃) = (1, 2, 4)` jointly satisfies all
nondegeneracy hypotheses, yields nonvanishing `τ` and `ϑ^{(j)}` factors, satisfies
`SatisfiesAKPCubicSystem` on `bkpPairedModes`, and satisfies `SatisfiesHirotaMiwaEq`. -/
theorem appendixA_nonvacuity_witness :
    let modes : Fin 2 → BKPMode ℚ := ![⟨1, 3, 5⟩, ⟨2, 7, 11⟩]
    let p₁ : ℚ := 1; let p₂ : ℚ := 2; let p₃ : ℚ := 4
    let n : ℤ × ℤ × ℤ := (1, 0, -1)
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    let τ := tauBLatticeField modes p₁ p₂ p₃
    τ n ≠ 0 ∧
    akpTripleField (bkpPairedModes modes) p₁ p₂ p₃ 0 n = τ n * latShift1 τ n ∧
    SatisfiesAKPCubicSystem
      (akpTripleField (bkpPairedModes modes) p₁ p₂ p₃ 0)
      (akpTripleField (bkpPairedModes modes) p₁ p₂ p₃ 1)
      (akpTripleField (bkpPairedModes modes) p₁ p₂ p₃ 2)
      η₁ η₂ η₃ (η₁ * η₂ * η₃) n ∧
    SatisfiesHirotaMiwaEq τ η₁ η₂ η₃ (η₁ * η₂ * η₃) n := by
  let modes : Fin 2 → BKPMode ℚ := ![⟨1, 3, 5⟩, ⟨2, 7, 11⟩]
  let p₁ : ℚ := 1; let p₂ : ℚ := 2; let p₃ : ℚ := 4; let n : ℤ × ℤ × ℤ := (1, 0, -1)
  have hxy_add : ∀ i : Fin 2, (modes i).paramX + (modes i).paramY ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes]
  have hxy_sub : ∀ i j : Fin 2, (modes i).paramX - (modes j).paramY ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [modes]
  have hxx : ∀ i j : Fin 2, (modes i).paramX + (modes j).paramX ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [modes]
  have hyy : ∀ i j : Fin 2, (modes i).paramY + (modes j).paramY ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [modes]
  have hp₁₂ : p₁ + p₂ ≠ 0 := by norm_num [p₁, p₂]
  have hp₂₃ : p₂ + p₃ ≠ 0 := by norm_num [p₂, p₃]
  have hp₃₁ : p₃ + p₁ ≠ 0 := by norm_num [p₃, p₁]
  have hx1m : ∀ i : Fin 2, (modes i).paramX - p₁ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₁]
  have hx1p : ∀ i : Fin 2, (modes i).paramX + p₁ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₁]
  have hy1m : ∀ i : Fin 2, (modes i).paramY - p₁ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₁]
  have hy1p : ∀ i : Fin 2, (modes i).paramY + p₁ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₁]
  have hx2m : ∀ i : Fin 2, (modes i).paramX - p₂ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₂]
  have hx2p : ∀ i : Fin 2, (modes i).paramX + p₂ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₂]
  have hy2m : ∀ i : Fin 2, (modes i).paramY - p₂ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₂]
  have hy2p : ∀ i : Fin 2, (modes i).paramY + p₂ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₂]
  have hx3m : ∀ i : Fin 2, (modes i).paramX - p₃ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₃]
  have hx3p : ∀ i : Fin 2, (modes i).paramX + p₃ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₃]
  have hy3m : ∀ i : Fin 2, (modes i).paramY - p₃ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₃]
  have hy3p : ∀ i : Fin 2, (modes i).paramY + p₃ ≠ 0 := by
    intro i; fin_cases i <;> norm_num [modes, p₃]
  have hpair_xy : ∀ a b : Fin (2 * 2),
      (bkpPairedModes modes a).paramX - (bkpPairedModes modes b).paramY ≠ 0 := fun a b ↦ by
    rw [bkpPairedModes_def, bkpPairedModes_def]
    split_ifs <;> simp only [bkpPairAKP_fst_paramX, bkpPairAKP_fst_paramY,
      bkpPairAKP_snd_paramX, bkpPairAKP_snd_paramY]
    · exact hxy_sub _ _
    · rw [sub_neg_eq_add]; exact hxx _ _
    · exact fun he ↦ hyy ⟨(a : ℕ) / 2, by omega⟩ ⟨(b : ℕ) / 2, by omega⟩
        (by linear_combination -he)
    · exact fun he ↦ hxy_sub ⟨(b : ℕ) / 2, by omega⟩ ⟨(a : ℕ) / 2, by omega⟩
        (by linear_combination he)
  have hp_chk : ∀ (p : ℚ),
      (∀ i, (modes i).paramX - p ≠ 0) → (∀ i, (modes i).paramX + p ≠ 0) →
      (∀ i, (modes i).paramY - p ≠ 0) → (∀ i, (modes i).paramY + p ≠ 0) →
      (∀ a : Fin (2 * 2), (bkpPairedModes modes a).paramX - p ≠ 0) ∧
      (∀ a : Fin (2 * 2), (bkpPairedModes modes a).paramX + p ≠ 0) ∧
      (∀ a : Fin (2 * 2), (bkpPairedModes modes a).paramY - p ≠ 0) ∧
      (∀ a : Fin (2 * 2), (bkpPairedModes modes a).paramY + p ≠ 0) := by
    intro p hxm hxp hym hyp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a <;> rw [bkpPairedModes_def] <;> split_ifs <;>
      simp only [bkpPairAKP_fst_paramX, bkpPairAKP_fst_paramY, bkpPairAKP_snd_paramX,
        bkpPairAKP_snd_paramY]
    · exact hxm _
    · intro h; exact hyp _ (by linear_combination -h)
    · exact hxp _
    · intro h; exact hym _ (by linear_combination -h)
    · exact hym _
    · intro h; exact hxp _ (by linear_combination -h)
    · exact hyp _
    · intro h; exact hxm _ (by linear_combination -h)
  have hc1 := hp_chk p₁ hx1m hx1p hy1m hy1p
  have hc2 := hp_chk p₂ hx2m hx2p hy2m hy2p
  have hc3 := hp_chk p₃ hx3m hx3p hy3m hy3p
  have hτ : tauBLatticeField modes p₁ p₂ p₃ n ≠ 0 := by
    norm_num [tauBLatticeField_apply, tauBFin_def, bkpLatticeShiftMode_def,
      solitonShiftOmega_def, cayleyE_def, List.ofFn_succ, tauB_cons, tauB_nil,
      bkpContract_def, bkpPhase_def, modes, p₁, p₂, p₃, n]
  exact ⟨hτ,
    (akpTripleField_bkpPairedModes_eq modes p₁ p₂ p₃ n (by norm_num) hxy_add hxy_sub hxx hyy
      hx1m hx1p hy1m hy1p hx2m hx2p hy2m hy2p hx3m hx3p hy3m hy3p).1,
    akpTripleField_satisfiesAKPCubicSystem (bkpPairedModes modes) p₁ p₂ p₃ n
      hpair_xy hp₁₂ hp₂₃ hp₃₁
      hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2
      hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
      hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2,
    tauBLatticeField_satisfiesHirotaMiwaEq modes p₁ p₂ p₃ n (by norm_num) hxy_add hxy_sub hxx hyy
      hp₁₂ hp₂₃ hp₃₁ hx1m hx1p hy1m hy1p hx2m hx2p hy2m hy2p hx3m hx3p hy3m hy3p⟩

end NonVacuity

end Papers.arxiv_2303_17726
