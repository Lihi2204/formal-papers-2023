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

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Papers.arxiv_2303_17726.ThetaFunctions

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Four-Parameter AKP Fay Identities and Bilinear Shift Identities

Formalization of permutation invariance, elementary and half Miwa shifts, the master 4-parameter
AKP Fay identity (via Desnanot–Jacobi condensation `Matrix.det_interiorCore_mul_det` and rational
function specialization), and bilinear 2-shift and cross-shift identities supporting Sections 4 and
Appendix A of Sergey M. Sergeev, *"On difference equations with `$B$'-type solitons on three
dimensional lattice"* (`arXiv:2303.17726v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `thetaAFin_comp_equiv`: permutation invariance of `thetaAFin`.
* `akpElemShift`, `akpHalfShiftPlus`, `akpHalfShiftMinus`: elementary and half Miwa shifts on
  `AKPMode K`.
* `akpBilinearShiftU`, `akpBilinearShiftV`: mixed bilinear shift maps on `AKPMode K`.
* `akpFay4`: general 4-parameter AKP Fay identity over any field `K`.
* `akpBilinearShift`, `akpCrossShift_u`, `akpCrossShift_v`: general 2-shift and cross-shift
  bilinear identities for `thetaAFin`.

## Source correspondence

* Section 4 and Appendix A prerequisites (`main.tex:337-415`): `akpHalfShiftPlus`
  (`main.tex:406`), `akpBilinearShift`, `akpCrossShift_u`, `akpCrossShift_v`.
-/

public section

namespace Papers.arxiv_2303_17726

/-! ### 1. Permutation invariance of `thetaAFin` -/

section Permutation

variable {K : Type*} [Field K]

/-- Permutation invariance of the `g`-soliton AKP `Θ`-function when all Cauchy denominators
`x_i - y_j` are nonzero. -/
theorem thetaAFin_comp_equiv {g : ℕ} (modes : Fin g → AKPMode K) (e : Fin g ≃ Fin g)
    (hxy : ∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0) :
    thetaAFin (modes ∘ e) = thetaAFin modes := by
  rw [thetaAFin_eq_det (modes ∘ e) (fun i j ↦ hxy (e i) (e j)), thetaAFin_eq_det modes hxy]
  have hmat : akpMatrix (modes ∘ e) = (akpMatrix modes).submatrix e e := by
    ext i j
    simp only [akpMatrix_apply, Function.comp_apply, Matrix.submatrix_apply, e.apply_eq_iff_eq]
  rw [hmat, Matrix.det_submatrix_equiv_self]

end Permutation

/-! ### 2. Elementary, half, and bilinear Miwa shifts on `AKPMode` -/

section MiwaShifts

variable {K : Type*} [Field K]

/-- Elementary Miwa shift `F ↦ F * (x - q) / (y - q)` on an AKP mode. -/
def akpElemShift (q : K) (m : AKPMode K) : AKPMode K :=
  { m with amp := m.amp * (m.paramX - q) / (m.paramY - q) }
theorem akpElemShift_def (q : K) (m : AKPMode K) :
    akpElemShift q m = { m with amp := m.amp * (m.paramX - q) / (m.paramY - q) } := by
  delta akpElemShift; rfl
@[simp] theorem akpElemShift_amp (q : K) (m : AKPMode K) :
    (akpElemShift q m).amp = m.amp * (m.paramX - q) / (m.paramY - q) := by
  delta akpElemShift; rfl
@[simp] theorem akpElemShift_paramX (q : K) (m : AKPMode K) :
    (akpElemShift q m).paramX = m.paramX := by delta akpElemShift; rfl
@[simp] theorem akpElemShift_paramY (q : K) (m : AKPMode K) :
    (akpElemShift q m).paramY = m.paramY := by delta akpElemShift; rfl

theorem akpElemShift_comm (q₁ q₂ : K) (m : AKPMode K) :
    akpElemShift q₁ (akpElemShift q₂ m) = akpElemShift q₂ (akpElemShift q₁ m) := by
  ext <;> simp [div_eq_mul_inv]; ring

/-- Positive half Miwa shift `F ↦ F * (y + p) / (x + p)` on an AKP mode (`main.tex:406`). -/
def akpHalfShiftPlus (p : K) (m : AKPMode K) : AKPMode K :=
  { m with amp := m.amp * (m.paramY + p) / (m.paramX + p) }
theorem akpHalfShiftPlus_def (p : K) (m : AKPMode K) :
    akpHalfShiftPlus p m = { m with amp := m.amp * (m.paramY + p) / (m.paramX + p) } := by
  delta akpHalfShiftPlus; rfl
@[simp] theorem akpHalfShiftPlus_amp (p : K) (m : AKPMode K) :
    (akpHalfShiftPlus p m).amp = m.amp * (m.paramY + p) / (m.paramX + p) := by
  delta akpHalfShiftPlus; rfl
@[simp] theorem akpHalfShiftPlus_paramX (p : K) (m : AKPMode K) :
    (akpHalfShiftPlus p m).paramX = m.paramX := by delta akpHalfShiftPlus; rfl
@[simp] theorem akpHalfShiftPlus_paramY (p : K) (m : AKPMode K) :
    (akpHalfShiftPlus p m).paramY = m.paramY := by delta akpHalfShiftPlus; rfl

theorem akpHalfShiftPlus_comm (p₁ p₂ : K) (m : AKPMode K) :
    akpHalfShiftPlus p₁ (akpHalfShiftPlus p₂ m) =
      akpHalfShiftPlus p₂ (akpHalfShiftPlus p₁ m) := by
  ext <;> simp [div_eq_mul_inv]; ring

/-- Negative half Miwa shift `F ↦ F * (x - p) / (y - p)` on an AKP mode. -/
def akpHalfShiftMinus (p : K) (m : AKPMode K) : AKPMode K := akpElemShift p m
theorem akpHalfShiftMinus_def (p : K) (m : AKPMode K) :
    akpHalfShiftMinus p m = akpElemShift p m := by delta akpHalfShiftMinus; rfl
@[simp] theorem akpHalfShiftMinus_amp (p : K) (m : AKPMode K) :
    (akpHalfShiftMinus p m).amp = m.amp * (m.paramX - p) / (m.paramY - p) := by
  delta akpHalfShiftMinus; simp
@[simp] theorem akpHalfShiftMinus_paramX (p : K) (m : AKPMode K) :
    (akpHalfShiftMinus p m).paramX = m.paramX := by delta akpHalfShiftMinus; simp
@[simp] theorem akpHalfShiftMinus_paramY (p : K) (m : AKPMode K) :
    (akpHalfShiftMinus p m).paramY = m.paramY := by delta akpHalfShiftMinus; simp

theorem akpHalfShiftMinus_eq_akpElemShift (p : K) (m : AKPMode K) :
    akpHalfShiftMinus p m = akpElemShift p m := akpHalfShiftMinus_def p m

/-- Bilinear auxiliary shift `u₁₂(x, y) = ((x - p₁)(y + p₂)) / ((y - p₁)(x + p₂))`
(`main.tex:374`). -/
def akpBilinearShiftU (p₁ p₂ : K) (m : AKPMode K) : AKPMode K :=
  { m with amp := m.amp * ((m.paramX - p₁) * (m.paramY + p₂)) /
      ((m.paramY - p₁) * (m.paramX + p₂)) }
theorem akpBilinearShiftU_def (p₁ p₂ : K) (m : AKPMode K) :
    akpBilinearShiftU p₁ p₂ m =
      { m with amp := m.amp * ((m.paramX - p₁) * (m.paramY + p₂)) /
          ((m.paramY - p₁) * (m.paramX + p₂)) } := by
  delta akpBilinearShiftU; rfl
@[simp] theorem akpBilinearShiftU_amp (p₁ p₂ : K) (m : AKPMode K) :
    (akpBilinearShiftU p₁ p₂ m).amp =
      m.amp * ((m.paramX - p₁) * (m.paramY + p₂)) / ((m.paramY - p₁) * (m.paramX + p₂)) := by
  delta akpBilinearShiftU; rfl
@[simp] theorem akpBilinearShiftU_paramX (p₁ p₂ : K) (m : AKPMode K) :
    (akpBilinearShiftU p₁ p₂ m).paramX = m.paramX := by delta akpBilinearShiftU; rfl
@[simp] theorem akpBilinearShiftU_paramY (p₁ p₂ : K) (m : AKPMode K) :
    (akpBilinearShiftU p₁ p₂ m).paramY = m.paramY := by delta akpBilinearShiftU; rfl

/-- Partner bilinear auxiliary shift `v₁₂(x, y) = ((y + p₁)(x - p₂)) / ((x + p₁)(y - p₂))`
(`main.tex:375`). -/
def akpBilinearShiftV (p₁ p₂ : K) (m : AKPMode K) : AKPMode K :=
  { m with amp := m.amp * ((m.paramY + p₁) * (m.paramX - p₂)) /
      ((m.paramX + p₁) * (m.paramY - p₂)) }
theorem akpBilinearShiftV_def (p₁ p₂ : K) (m : AKPMode K) :
    akpBilinearShiftV p₁ p₂ m =
      { m with amp := m.amp * ((m.paramY + p₁) * (m.paramX - p₂)) /
          ((m.paramX + p₁) * (m.paramY - p₂)) } := by
  delta akpBilinearShiftV; rfl
@[simp] theorem akpBilinearShiftV_amp (p₁ p₂ : K) (m : AKPMode K) :
    (akpBilinearShiftV p₁ p₂ m).amp =
      m.amp * ((m.paramY + p₁) * (m.paramX - p₂)) / ((m.paramX + p₁) * (m.paramY - p₂)) := by
  delta akpBilinearShiftV; rfl
@[simp] theorem akpBilinearShiftV_paramX (p₁ p₂ : K) (m : AKPMode K) :
    (akpBilinearShiftV p₁ p₂ m).paramX = m.paramX := by delta akpBilinearShiftV; rfl
@[simp] theorem akpBilinearShiftV_paramY (p₁ p₂ : K) (m : AKPMode K) :
    (akpBilinearShiftV p₁ p₂ m).paramY = m.paramY := by delta akpBilinearShiftV; rfl

theorem akpBilinearShiftV_eq_swap (p₁ p₂ : K) (m : AKPMode K) :
    akpBilinearShiftV p₁ p₂ m = akpBilinearShiftU p₂ p₁ m := by
  ext <;> simp [div_eq_mul_inv]; ring

theorem akpElemShift_neg_comp_akpHalfShiftPlus {p : K} {m : AKPMode K}
    (hx : m.paramX + p ≠ 0) (hy : m.paramY + p ≠ 0) :
    akpElemShift (-p) (akpHalfShiftPlus p m) = m := by
  ext <;> simp only [akpElemShift_amp, akpHalfShiftPlus_amp, akpHalfShiftPlus_paramX,
    akpHalfShiftPlus_paramY, akpElemShift_paramX, akpElemShift_paramY, sub_neg_eq_add]
  field_simp

theorem akpElemShift_comp_akpHalfShiftPlus {p : K} {m : AKPMode K}
    (hx : m.paramX + p ≠ 0) (hym : m.paramY - p ≠ 0) (hyp : m.paramY + p ≠ 0) :
    akpElemShift p (akpHalfShiftPlus p m) = shiftAKPMode p m := by
  ext <;> simp only [akpElemShift_amp, akpHalfShiftPlus_amp, akpHalfShiftPlus_paramX,
    akpHalfShiftPlus_paramY, akpElemShift_paramX, akpElemShift_paramY,
    shiftAKPMode_def, solitonShiftOmega_def, cayleyE_def]
  field_simp

theorem akpElemShift_comp_akpHalfShiftPlus_eq_u (p₁ p₂ : K) (m : AKPMode K) :
    akpElemShift p₁ (akpHalfShiftPlus p₂ m) = akpBilinearShiftU p₁ p₂ m := by
  ext <;> simp [div_eq_mul_inv]; ring

theorem akpBilinearShiftU_eq_elemShift {p₁ p₂ : K} {m : AKPMode K}
    (hx : m.paramX + p₁ ≠ 0) (hy : m.paramY + p₁ ≠ 0) :
    akpElemShift p₁ (akpElemShift (-p₁) (akpHalfShiftPlus p₁ (akpHalfShiftPlus p₂ m))) =
      akpBilinearShiftU p₁ p₂ m := by
  have hx' : (akpHalfShiftPlus p₂ m).paramX + p₁ ≠ 0 := by simpa using hx
  have hy' : (akpHalfShiftPlus p₂ m).paramY + p₁ ≠ 0 := by simpa using hy
  rw [akpElemShift_neg_comp_akpHalfShiftPlus hx' hy', akpElemShift_comp_akpHalfShiftPlus_eq_u]

theorem akpBilinearShiftV_eq_elemShift {p₁ p₂ : K} {m : AKPMode K}
    (hx : m.paramX + p₂ ≠ 0) (hy : m.paramY + p₂ ≠ 0) :
    akpElemShift p₂ (akpElemShift (-p₂) (akpHalfShiftPlus p₁ (akpHalfShiftPlus p₂ m))) =
      akpBilinearShiftV p₁ p₂ m := by
  have hx' : (akpHalfShiftPlus p₁ m).paramX + p₂ ≠ 0 := by simpa using hx
  have hy' : (akpHalfShiftPlus p₁ m).paramY + p₂ ≠ 0 := by simpa using hy
  rw [akpHalfShiftPlus_comm p₁ p₂, akpElemShift_neg_comp_akpHalfShiftPlus hx' hy',
    akpElemShift_comp_akpHalfShiftPlus_eq_u, akpBilinearShiftV_eq_swap]

theorem akpHalfShiftPlus_shiftAKPMode_comm (q p : K) (m : AKPMode K) :
    akpHalfShiftPlus q (shiftAKPMode p m) = shiftAKPMode p (akpHalfShiftPlus q m) := by
  ext <;> simp [shiftAKPMode_def, solitonShiftOmega_def, cayleyE_def, div_eq_mul_inv]; ring

theorem akpElemShift_shiftAKPMode_comm (q p : K) (m : AKPMode K) :
    akpElemShift q (shiftAKPMode p m) = shiftAKPMode p (akpElemShift q m) := by
  ext <;> simp [shiftAKPMode_def, solitonShiftOmega_def, cayleyE_def, div_eq_mul_inv]; ring

end MiwaShifts

/-! ### 3. Master 4-parameter AKP Fay identity -/

section Fay4

variable {K : Type*} [Field K]

private def shiftBorderPerm (m : ℕ) : Equiv.Perm (Fin (m + 1)) :=
  finAddFlip.trans (finCongr (Nat.add_comm 1 m))

private theorem sign_shiftBorderPerm (m : ℕ) :
    Equiv.Perm.sign (shiftBorderPerm m) = (-1) ^ m := by
  simpa [shiftBorderPerm] using TauCeti.sign_finAddFlip_trans_finCongr m 1

private theorem shiftBorderPerm_castAdd (m : ℕ) (r : Fin m) :
    shiftBorderPerm m (Fin.castAdd 1 r) = r.succ := by
  ext; simp [shiftBorderPerm, finAddFlip, Fin.val_succ]

private theorem shiftBorderPerm_natAdd (m : ℕ) (u : Fin 1) :
    shiftBorderPerm m (Fin.natAdd m u) = 0 := by
  rw [Subsingleton.elim u 0]
  ext; simp [shiftBorderPerm, finAddFlip]

private theorem det_akpBorderOne {N : ℕ} (modes : Fin N → AKPMode K) (q_a q_b dLast : K)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxqb : ∀ i : Fin N, (modes i).paramX - q_b ≠ 0)
    (hyqa : ∀ i : Fin N, (modes i).paramY - q_a ≠ 0)
    (hyqb : ∀ i : Fin N, (modes i).paramY - q_b ≠ 0)
    (hqab : q_a - q_b ≠ 0) (hdLast : dLast ≠ 0) :
    (Matrix.fromBlocks
      (akpMatrix modes)
      (Matrix.of fun i (_ : Fin 1) ↦
        (modes i).amp * ((modes i).paramX - (modes i).paramY) / ((modes i).paramX - q_b))
      (Matrix.of fun (_ : Fin 1) j ↦ dLast / (q_a - (modes j).paramY))
      (Matrix.of fun (_ _ : Fin 1) ↦ dLast / (q_a - q_b))).det =
      (dLast / (q_a - q_b)) *
        thetaAFin fun i ↦
          { modes i with
            amp := (modes i).amp * ((modes i).paramX - q_a) * ((modes i).paramY - q_b) /
              (((modes i).paramY - q_a) * ((modes i).paramX - q_b)) } := by
  let P := akpMatrix modes
  let B : Matrix (Fin N) (Fin 1) K := Matrix.of fun i _ ↦
    (modes i).amp * ((modes i).paramX - (modes i).paramY) / ((modes i).paramX - q_b)
  let C : Matrix (Fin 1) (Fin N) K := Matrix.of fun _ j ↦ dLast / (q_a - (modes j).paramY)
  let D : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ dLast / (q_a - q_b)
  let Dinv : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ (q_a - q_b) / dLast
  have hD_left : Dinv * D = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Dinv, D, Matrix.of_apply, Matrix.one_apply_eq]
    field_simp
  have hD_right : D * Dinv = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Dinv, D, Matrix.of_apply, Matrix.one_apply_eq]
    field_simp
  let : Invertible D := ⟨Dinv, hD_left, hD_right⟩
  have hschur : (Matrix.fromBlocks P B C D).det = D.det * (P - B * ⅟D * C).det :=
    Matrix.det_fromBlocks₂₂ P B C D
  have hDdet : D.det = dLast / (q_a - q_b) := by rw [Matrix.det_fin_one]; rfl
  let c : Fin N → K := fun i ↦ ((modes i).paramY - q_b) / ((modes i).paramY - q_a)
  let cinv : Fin N → K := fun i ↦ ((modes i).paramY - q_a) / ((modes i).paramY - q_b)
  let modes' : Fin N → AKPMode K := fun i ↦
    { modes i with
      amp := (modes i).amp * ((modes i).paramX - q_a) * ((modes i).paramY - q_b) /
        (((modes i).paramY - q_a) * ((modes i).paramX - q_b)) }
  have hc_det : (Matrix.diagonal c).det * (Matrix.diagonal cinv).det = 1 := by
    rw [Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp [c, cinv]; have := hyqa i; have := hyqb i; field_simp
  have hBDC (i j : Fin N) : (B * ⅟D * C) i j =
      ((modes i).amp * ((modes i).paramX - (modes i).paramY) / ((modes i).paramX - q_b)) *
        ((q_a - q_b) / dLast) * (dLast / (q_a - (modes j).paramY)) := by
    have hinv_eq : ⅟D = Dinv := rfl
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      B, C, hinv_eq, Dinv, Matrix.of_apply]
  have hconj : Matrix.diagonal c * (P - B * ⅟D * C) * Matrix.diagonal cinv = akpMatrix modes' := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, hBDC i j]
    simp only [P, akpMatrix_apply, modes']
    have hqa_y : q_a - (modes j).paramY ≠ 0 := fun h ↦ hyqa j (by linear_combination -h)
    dsimp only [c, cinv]
    by_cases hij : i = j
    · subst hij
      have := hxy i i; have := hxqb i; have := hyqa i; have := hyqb i
      simp only [↓reduceIte]; field_simp; ring
    · have := hxy i j; have := hxqb i; have := hyqa i; have := hyqb i
      have := hyqa j; have := hyqb j
      simp only [hij, ↓reduceIte]; field_simp; ring
  have hdet_conj : (P - B * ⅟D * C).det = (akpMatrix modes').det := by
    have h := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (P - B * ⅟D * C).det, ← mul_assoc,
      hc_det, one_mul] at h
    exact h
  rw [hschur, hDdet, hdet_conj, thetaAFin_eq_det modes' hxy]

private theorem akpBorderTwo_entry_core {x y' q₁ q₂ q₃ q₄ : K}
    (hxy' : x - y' ≠ 0) (hx₁ : x - q₁ ≠ 0) (hx₃ : x - q₃ ≠ 0)
    (hy'₁ : y' - q₁ ≠ 0) (hy'₃ : y' - q₃ ≠ 0)
    (hq₁₃ : q₁ - q₃ ≠ 0) (hq₂₃ : q₂ - q₃ ≠ 0) (hq₂₄ : q₂ - q₄ ≠ 0)
    (hq₄₁ : q₄ - q₁ ≠ 0) (hq₂y' : q₂ - y' ≠ 0) (hq₄y' : q₄ - y' ≠ 0) :
    ((x - q₁) * (x - q₃) / ((y' - q₁) * (y' - q₃))) *
      (1 / (x - y') -
        (((q₁ - q₃) * (q₂ - q₄)) / ((q₁ - q₄) * (q₂ - q₃)))⁻¹ *
          ((1 / (x - q₁) - 1 / (x - q₃) * ((q₄ - q₃) / (q₄ - q₁))) *
              ((q₂ - q₁) / (q₂ - y')) +
            (1 / (x - q₃) - 1 / (x - q₁) * ((q₂ - q₁) / (q₂ - q₃))) *
              ((q₄ - q₃) / (q₄ - y')))) *
      ((y' - q₂) * (y' - q₄)) =
    (x - q₂) * (x - q₄) / (x - y') := by
  field_simp; ring

private theorem akpBorderTwo_entry_eq {diag F x y y' q₁ q₂ q₃ q₄ : K}
    (hxy' : x - y' ≠ 0) (hx₁ : x - q₁ ≠ 0) (hx₃ : x - q₃ ≠ 0)
    (hy₁ : y - q₁ ≠ 0) (hy₂ : y - q₂ ≠ 0) (hy₃ : y - q₃ ≠ 0) (hy₄ : y - q₄ ≠ 0)
    (hy'₁ : y' - q₁ ≠ 0) (hy'₃ : y' - q₃ ≠ 0)
    (hq₁₃ : q₁ - q₃ ≠ 0) (hq₂₃ : q₂ - q₃ ≠ 0) (hq₂₄ : q₂ - q₄ ≠ 0)
    (hq₄₁ : q₄ - q₁ ≠ 0) (hq₂y' : q₂ - y' ≠ 0) (hq₄y' : q₄ - y' ≠ 0) :
    (((y - q₁) * (y - q₃)) / ((y - q₂) * (y - q₄))) *
      (diag +
        F * (x - q₃) / (y - q₃) * (x - q₁) / (y - q₁) * (x - y) / (x - y') -
        (((q₁ - q₃) * (q₂ - q₄)) / ((q₁ - q₄) * (q₂ - q₃)))⁻¹ *
          ((F * (x - q₃) / (y - q₃) * (x - q₁) / (y - q₁) * (x - y) / (x - q₁) -
            F * (x - q₃) / (y - q₃) * (x - q₁) / (y - q₁) * (x - y) / (x - q₃) *
              ((q₄ - q₃) / (q₄ - q₁))) * ((q₂ - q₁) / (q₂ - y')) +
          (F * (x - q₃) / (y - q₃) * (x - q₁) / (y - q₁) * (x - y) / (x - q₃) -
            F * (x - q₃) / (y - q₃) * (x - q₁) / (y - q₁) * (x - y) / (x - q₁) *
              ((q₂ - q₁) / (q₂ - q₃))) * ((q₄ - q₃) / (q₄ - y')))) *
      (((y' - q₂) * (y' - q₄)) / ((y' - q₁) * (y' - q₃))) =
    (((y - q₁) * (y - q₃)) / ((y - q₂) * (y - q₄))) * diag *
      (((y' - q₂) * (y' - q₄)) / ((y' - q₁) * (y' - q₃))) +
      F * (x - q₄) / (y - q₄) * (x - q₂) / (y - q₂) * (x - y) / (x - y') := by
  have hcore := akpBorderTwo_entry_core hxy' hx₁ hx₃ hy'₁ hy'₃
    hq₁₃ hq₂₃ hq₂₄ hq₄₁ hq₂y' hq₄y'
  have hcA : (((y - q₁) * (y - q₃)) / ((y - q₂) * (y - q₄))) *
      (F * (x - q₃) / (y - q₃) * (x - q₁) / (y - q₁)) =
      F / ((y - q₂) * (y - q₄)) * ((x - q₁) * (x - q₃)) := by
    field_simp
  calc (((y - q₁) * (y - q₃)) / ((y - q₂) * (y - q₄))) * (diag + _ - _) *
        (((y' - q₂) * (y' - q₄)) / ((y' - q₁) * (y' - q₃)))
      = (((y - q₁) * (y - q₃)) / ((y - q₂) * (y - q₄))) * diag *
          (((y' - q₂) * (y' - q₄)) / ((y' - q₁) * (y' - q₃))) +
          ((((y - q₁) * (y - q₃)) / ((y - q₂) * (y - q₄))) *
            (F * (x - q₃) / (y - q₃) * (x - q₁) / (y - q₁))) * (x - y) *
          (1 / (x - y') - (((q₁ - q₃) * (q₂ - q₄)) / ((q₁ - q₄) * (q₂ - q₃)))⁻¹ *
            ((1 / (x - q₁) - 1 / (x - q₃) * ((q₄ - q₃) / (q₄ - q₁))) * ((q₂ - q₁) / (q₂ - y')) +
              (1 / (x - q₃) - 1 / (x - q₁) * ((q₂ - q₁) / (q₂ - q₃))) *
                ((q₄ - q₃) / (q₄ - y')))) *
          (((y' - q₂) * (y' - q₄)) / ((y' - q₁) * (y' - q₃))) := by ring
    _ = (((y - q₁) * (y - q₃)) / ((y - q₂) * (y - q₄))) * diag *
          (((y' - q₂) * (y' - q₄)) / ((y' - q₁) * (y' - q₃))) +
          F * (x - y) / ((y - q₂) * (y - q₄)) *
          (((x - q₁) * (x - q₃) / ((y' - q₁) * (y' - q₃))) *
            (1 / (x - y') - (((q₁ - q₃) * (q₂ - q₄)) / ((q₁ - q₄) * (q₂ - q₃)))⁻¹ *
              ((1 / (x - q₁) - 1 / (x - q₃) * ((q₄ - q₃) / (q₄ - q₁))) *
                  ((q₂ - q₁) / (q₂ - y')) +
                (1 / (x - q₃) - 1 / (x - q₁) * ((q₂ - q₁) / (q₂ - q₃))) *
                  ((q₄ - q₃) / (q₄ - y')))) *
            ((y' - q₂) * (y' - q₄))) := by rw [hcA]; ring
    _ = (((y - q₁) * (y - q₃)) / ((y - q₂) * (y - q₄))) * diag *
          (((y' - q₂) * (y' - q₄)) / ((y' - q₁) * (y' - q₃))) +
          F * (x - y) / ((y - q₂) * (y - q₄)) * ((x - q₂) * (x - q₄) / (x - y')) := by
        rw [hcore]
    _ = (((y - q₁) * (y - q₃)) / ((y - q₂) * (y - q₄))) * diag *
          (((y' - q₂) * (y' - q₄)) / ((y' - q₁) * (y' - q₃))) +
          F * (x - q₄) / (y - q₄) * (x - q₂) / (y - q₂) * (x - y) / (x - y') := by
        field_simp

private theorem det_akpBorderTwo {N : ℕ} (modes : Fin N → AKPMode K) (q₁ q₂ q₃ q₄ : K)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxq₁ : ∀ i : Fin N, (modes i).paramX - q₁ ≠ 0)
    (hxq₃ : ∀ i : Fin N, (modes i).paramX - q₃ ≠ 0)
    (hyq₁ : ∀ i : Fin N, (modes i).paramY - q₁ ≠ 0)
    (hyq₂ : ∀ i : Fin N, (modes i).paramY - q₂ ≠ 0)
    (hyq₃ : ∀ i : Fin N, (modes i).paramY - q₃ ≠ 0)
    (hyq₄ : ∀ i : Fin N, (modes i).paramY - q₄ ≠ 0)
    (hq₁₂ : q₁ - q₂ ≠ 0) (hq₁₃ : q₁ - q₃ ≠ 0) (hq₁₄ : q₁ - q₄ ≠ 0)
    (hq₂₃ : q₂ - q₃ ≠ 0) (hq₂₄ : q₂ - q₄ ≠ 0) (hq₃₄ : q₃ - q₄ ≠ 0) :
    (Matrix.fromBlocks
      (akpMatrix (fun i ↦ akpElemShift q₁ (akpElemShift q₃ (modes i))))
      (Matrix.of fun i (b : Fin 2) ↦
        (akpElemShift q₁ (akpElemShift q₃ (modes i))).amp *
          ((modes i).paramX - (modes i).paramY) /
          ((modes i).paramX - (if b = 0 then q₁ else q₃)))
      (Matrix.of fun (a : Fin 2) j ↦
        (if a = 0 then q₂ - q₁ else q₄ - q₃) /
          ((if a = 0 then q₂ else q₄) - (modes j).paramY))
      (Matrix.of fun (a b : Fin 2) ↦
        (if a = 0 then q₂ - q₁ else q₄ - q₃) /
          ((if a = 0 then q₂ else q₄) - (if b = 0 then q₁ else q₃)))).det =
      ((q₁ - q₃) * (q₂ - q₄) / ((q₁ - q₄) * (q₂ - q₃))) *
        thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₄ (modes i))) := by
  let modes₁₃ : Fin N → AKPMode K := fun i ↦ akpElemShift q₁ (akpElemShift q₃ (modes i))
  let modes₂₄ : Fin N → AKPMode K := fun i ↦ akpElemShift q₂ (akpElemShift q₄ (modes i))
  let P := akpMatrix modes₁₃
  let B : Matrix (Fin N) (Fin 2) K := Matrix.of fun i (b : Fin 2) ↦
    (modes₁₃ i).amp * ((modes i).paramX - (modes i).paramY) /
      ((modes i).paramX - (if b = 0 then q₁ else q₃))
  let C : Matrix (Fin 2) (Fin N) K := Matrix.of fun (a : Fin 2) j ↦
    (if a = 0 then q₂ - q₁ else q₄ - q₃) / ((if a = 0 then q₂ else q₄) - (modes j).paramY)
  let D : Matrix (Fin 2) (Fin 2) K := Matrix.of fun (a b : Fin 2) ↦
    (if a = 0 then q₂ - q₁ else q₄ - q₃) /
      ((if a = 0 then q₂ else q₄) - (if b = 0 then q₁ else q₃))
  let a : K := (q₂ - q₁) / (q₂ - q₃)
  let b : K := (q₄ - q₃) / (q₄ - q₁)
  let δ : K := ((q₁ - q₃) * (q₂ - q₄)) / ((q₁ - q₄) * (q₂ - q₃))
  have hδ : δ ≠ 0 := div_ne_zero (mul_ne_zero hq₁₃ hq₂₄) (mul_ne_zero hq₁₄ hq₂₃)
  have hq₂₁ : q₂ - q₁ ≠ 0 := fun h ↦ hq₁₂ (by linear_combination -h)
  have hq₄₃ : q₄ - q₃ ≠ 0 := fun h ↦ hq₃₄ (by linear_combination -h)
  have hq₄₁ : q₄ - q₁ ≠ 0 := fun h ↦ hq₁₄ (by linear_combination -h)
  have hD_eq : D = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 1 | 0, 1 => a | 1, 0 => b | 1, 1 => 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, a, b, hq₂₁, hq₄₃]
  have h1ab : 1 - a * b = δ := by dsimp [a, b, δ]; field_simp; ring
  have hD_det : D.det = δ := by
    rw [hD_eq, Matrix.det_fin_two]
    simp [h1ab]
  let Dinv : Matrix (Fin 2) (Fin 2) K :=
    δ⁻¹ • Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 1 | 0, 1 => -a | 1, 0 => -b | 1, 1 => 1
  have hmul_inv : δ⁻¹ * (1 - a * b) = 1 := by rw [h1ab, inv_mul_cancel₀ hδ]
  have hD_left : Dinv * D = 1 := by
    rw [hD_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Dinv, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination hmul_inv
  have hD_right : D * Dinv = 1 := by
    rw [hD_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Dinv, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hmul_inv
    · ring
    · ring
    · linear_combination hmul_inv
  let : Invertible D := ⟨Dinv, hD_left, hD_right⟩
  have hschur : (Matrix.fromBlocks P B C D).det = D.det * (P - B * ⅟D * C).det :=
    Matrix.det_fromBlocks₂₂ P B C D
  let c : Fin N → K := fun i ↦
    (((modes i).paramY - q₁) * ((modes i).paramY - q₃)) /
      (((modes i).paramY - q₂) * ((modes i).paramY - q₄))
  let cinv : Fin N → K := fun i ↦
    (((modes i).paramY - q₂) * ((modes i).paramY - q₄)) /
      (((modes i).paramY - q₁) * ((modes i).paramY - q₃))
  have hc_det : (Matrix.diagonal c).det * (Matrix.diagonal cinv).det = 1 := by
    rw [Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp [c, cinv]
    have := hyq₁ i; have := hyq₂ i; have := hyq₃ i; have := hyq₄ i; field_simp
  have hBDC (i j : Fin N) : (B * ⅟D * C) i j =
      δ⁻¹ * ((B i 0 - B i 1 * b) * C 0 j + (B i 1 - B i 0 * a) * C 1 j) := by
    have hinv_eq : ⅟D = Dinv := rfl
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv_eq, Dinv]
    ring
  have hm13_x (k : Fin N) : (modes₁₃ k).paramX = (modes k).paramX := by simp [modes₁₃]
  have hm13_y (k : Fin N) : (modes₁₃ k).paramY = (modes k).paramY := by simp [modes₁₃]
  have hm13_a (k : Fin N) : (modes₁₃ k).amp = (modes k).amp *
      ((modes k).paramX - q₃) / ((modes k).paramY - q₃) *
      ((modes k).paramX - q₁) / ((modes k).paramY - q₁) := by simp [modes₁₃]
  have hm24_x (k : Fin N) : (modes₂₄ k).paramX = (modes k).paramX := by simp [modes₂₄]
  have hm24_y (k : Fin N) : (modes₂₄ k).paramY = (modes k).paramY := by simp [modes₂₄]
  have hm24_a (k : Fin N) : (modes₂₄ k).amp = (modes k).amp *
      ((modes k).paramX - q₄) / ((modes k).paramY - q₄) *
      ((modes k).paramX - q₂) / ((modes k).paramY - q₂) := by simp [modes₂₄]
  have hconj : Matrix.diagonal c * (P - B * ⅟D * C) * Matrix.diagonal cinv =
      akpMatrix modes₂₄ := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, hBDC i j]
    simp only [P, B, C, Matrix.of_apply, ↓reduceIte, one_ne_zero, akpMatrix_apply,
      hm13_x, hm13_y, hm13_a, hm24_x, hm24_y, hm24_a]
    have hq₂y : q₂ - (modes j).paramY ≠ 0 := fun h ↦ hyq₂ j (by linear_combination -h)
    have hq₄y : q₄ - (modes j).paramY ≠ 0 := fun h ↦ hyq₄ j (by linear_combination -h)
    dsimp only [c, cinv, a, b, δ]
    rw [akpBorderTwo_entry_eq (diag := if i = j then 1 else 0) (hxy i j) (hxq₁ i) (hxq₃ i)
      (hyq₁ i) (hyq₂ i) (hyq₃ i) (hyq₄ i) (hyq₁ j) (hyq₃ j)
      hq₁₃ hq₂₃ hq₂₄ hq₄₁ hq₂y hq₄y]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have := hyq₁ i; have := hyq₂ i; have := hyq₃ i; have := hyq₄ i; field_simp
    · simp only [hij, ↓reduceIte, zero_mul, mul_zero, zero_add]
  have hdet_conj : (P - B * ⅟D * C).det = (akpMatrix modes₂₄).det := by
    have h := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (P - B * ⅟D * C).det, ← mul_assoc,
      hc_det, one_mul] at h
    exact h
  rw [hschur, hD_det, hdet_conj, thetaAFin_eq_det modes₂₄ hxy]

private theorem akpFay4_distinct {N : ℕ} (modes : Fin N → AKPMode K) (q₁ q₂ q₃ q₄ : K)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxq₁ : ∀ i : Fin N, (modes i).paramX - q₁ ≠ 0)
    (hxq₃ : ∀ i : Fin N, (modes i).paramX - q₃ ≠ 0)
    (hyq₁ : ∀ i : Fin N, (modes i).paramY - q₁ ≠ 0)
    (hyq₂ : ∀ i : Fin N, (modes i).paramY - q₂ ≠ 0)
    (hyq₃ : ∀ i : Fin N, (modes i).paramY - q₃ ≠ 0)
    (hyq₄ : ∀ i : Fin N, (modes i).paramY - q₄ ≠ 0)
    (hq₁₂ : q₁ - q₂ ≠ 0) (hq₁₃ : q₁ - q₃ ≠ 0) (hq₁₄ : q₁ - q₄ ≠ 0)
    (hq₂₃ : q₂ - q₃ ≠ 0) (hq₂₄ : q₂ - q₄ ≠ 0) (hq₃₄ : q₃ - q₄ ≠ 0) :
    (q₁ - q₃) * (q₂ - q₄) *
      thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₃ (modes i))) *
      thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₄ (modes i))) =
    (q₁ - q₄) * (q₂ - q₃) *
      thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₃ (modes i))) *
      thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₄ (modes i))) +
    (q₁ - q₂) * (q₃ - q₄) *
      thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₂ (modes i))) *
      thetaAFin (fun i ↦ akpElemShift q₃ (akpElemShift q₄ (modes i))) := by
  let modes₁₃ : Fin N → AKPMode K := fun i ↦ akpElemShift q₁ (akpElemShift q₃ (modes i))
  let B₂ : Matrix (Fin N ⊕ Fin 2) (Fin N ⊕ Fin 2) K := Matrix.fromBlocks
    (akpMatrix modes₁₃)
    (Matrix.of fun i (b : Fin 2) ↦
      (modes₁₃ i).amp * ((modes i).paramX - (modes i).paramY) /
        ((modes i).paramX - (if b = 0 then q₁ else q₃)))
    (Matrix.of fun (a : Fin 2) j ↦
      (if a = 0 then q₂ - q₁ else q₄ - q₃) / ((if a = 0 then q₂ else q₄) - (modes j).paramY))
    (Matrix.of fun (a b : Fin 2) ↦
      (if a = 0 then q₂ - q₁ else q₄ - q₃) /
        ((if a = 0 then q₂ else q₄) - (if b = 0 then q₁ else q₃)))
  let e₂ : Fin N ⊕ Fin 2 ≃ Fin (N + 2) :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => i.castSucc.succ
        | Sum.inr 0 => 0
        | Sum.inr 1 => Fin.last (N + 1)
      invFun := fun a ↦ if ha0 : a = 0 then Sum.inr 0 else if haL : a = Fin.last (N + 1) then
        Sum.inr 1 else Sum.inl ⟨a.1 - 1, by
          have ha_lt : a.1 < N + 2 := a.isLt
          have ha_ne : a.1 ≠ N + 1 := fun h ↦ haL (Fin.ext (by simpa using h))
          have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero (fun h ↦ ha0 (Fin.ext h))
          omega⟩
      left_inv := fun x ↦ by
        rcases x with i | b
        · have hi0 : i.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
          have hiL : i.castSucc.succ ≠ Fin.last (N + 1) :=
            (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i)).ne
          simp [hi0, hiL]
        · fin_cases b
          · simp
          · have hL0 : Fin.last (N + 1) ≠ (0 : Fin (N + 2)) := Fin.ne_of_val_ne (by simp)
            simp [hL0]
      right_inv := fun a ↦ by
        by_cases ha0 : a = 0
        · simp [ha0]
        · by_cases haL : a = Fin.last (N + 1)
          · simp [haL]
          · simp only [ha0, ↓reduceDIte, haL]
            ext; dsimp; have : 0 < a.1 := Nat.pos_of_ne_zero (fun h ↦ ha0 (Fin.ext h)); omega }
  let M : Matrix (Fin (N + 2)) (Fin (N + 2)) K := B₂.submatrix e₂.symm e₂.symm
  have he₂s_inl : ∀ i : Fin N, e₂.symm i.castSucc.succ = Sum.inl i :=
    fun i ↦ e₂.symm_apply_eq.mpr rfl
  have he₂s_0 : e₂.symm 0 = Sum.inr 0 := e₂.symm_apply_eq.mpr rfl
  have he₂s_L : e₂.symm (Fin.last (N + 1)) = Sum.inr 1 := e₂.symm_apply_eq.mpr rfl
  have hcore : (Matrix.interiorCore M).det = thetaAFin modes₁₃ := by
    have hmat : Matrix.interiorCore M = akpMatrix modes₁₃ := by
      ext i j; simp [M, he₂s_inl, B₂]
    rw [hmat, thetaAFin_eq_det modes₁₃ hxy]
  have hM_det : M.det = ((q₁ - q₃) * (q₂ - q₄) / ((q₁ - q₄) * (q₂ - q₃))) *
      thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₄ (modes i))) := by
    rw [← Matrix.det_submatrix_equiv_self e₂ M]
    have hsub : M.submatrix e₂ e₂ = B₂ := by ext a b; simp [M]
    rw [hsub]
    exact det_akpBorderTwo modes q₁ q₂ q₃ q₄ hxy hxq₁ hxq₃ hyq₁ hyq₂ hyq₃ hyq₄
      hq₁₂ hq₁₃ hq₁₄ hq₂₃ hq₂₄ hq₃₄
  let e₁₁ : Fin N ⊕ Fin 1 ≃ Fin (N + 1) := finSumFinEquiv
  let e₁₀ : Fin N ⊕ Fin 1 ≃ Fin (N + 1) := e₁₁.trans (shiftBorderPerm N)
  have he₁₀_inl : ∀ i : Fin N, e₁₀ (Sum.inl i) = i.succ := fun i ↦ by
    simp [e₁₀, e₁₁, shiftBorderPerm_castAdd]
  have he₁₀_inr : ∀ u : Fin 1, e₁₀ (Sum.inr u) = 0 := fun u ↦ by
    simp [e₁₀, e₁₁, shiftBorderPerm_natAdd]
  have he₁₁_inl : ∀ i : Fin N, e₁₁ (Sum.inl i) = i.castSucc := fun i ↦ by ext; simp [e₁₁]
  have he₁₁_inr : ∀ u : Fin 1, e₁₁ (Sum.inr u) = Fin.last N := fun u ↦ by
    rw [Subsingleton.elim u 0]; ext; simp [e₁₁]
  have hm13_x : ∀ k : Fin N, (modes₁₃ k).paramX = (modes k).paramX := fun k ↦ by simp [modes₁₃]
  have hm13_y : ∀ k : Fin N, (modes₁₃ k).paramY = (modes k).paramY := fun k ↦ by simp [modes₁₃]
  have hq₂₁ : q₂ - q₁ ≠ 0 := fun h ↦ hq₁₂ (by linear_combination -h)
  have hq₄₃ : q₄ - q₃ ≠ 0 := fun h ↦ hq₃₄ (by linear_combination -h)
  have hq₄₁ : q₄ - q₁ ≠ 0 := fun h ↦ hq₁₄ (by linear_combination -h)
  have hsign : (-1 : K) ^ N * (-1 : K) ^ N = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hM_LL : (M.submatrix (Fin.last (N + 1)).succAbove
      (Fin.last (N + 1)).succAbove).det =
      thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₃ (modes i))) := by
    rw [← Matrix.det_submatrix_equiv_self e₁₀]
    have hblk : ((M.submatrix (Fin.last (N + 1)).succAbove
        (Fin.last (N + 1)).succAbove).submatrix e₁₀ e₁₀) =
        Matrix.fromBlocks (akpMatrix modes₁₃)
          (Matrix.of fun i (_ : Fin 1) ↦ (modes₁₃ i).amp *
            ((modes₁₃ i).paramX - (modes₁₃ i).paramY) / ((modes₁₃ i).paramX - q₁))
          (Matrix.of fun (_ : Fin 1) j ↦ (q₂ - q₁) / (q₂ - (modes₁₃ j).paramY))
          (Matrix.of fun (_ _ : Fin 1) ↦ (q₂ - q₁) / (q₂ - q₁)) := by
      ext (i | u) (j | v) <;>
        simp [M, B₂, he₁₀_inl, he₁₀_inr, he₂s_inl, he₂s_0, hm13_x, hm13_y]
    rw [hblk, det_akpBorderOne modes₁₃ q₂ q₁ (q₂ - q₁) hxy hxq₁ hyq₂ hyq₁ hq₂₁ hq₂₁,
      div_self hq₂₁, one_mul]
    congr 1; funext i; ext <;>
      simp only [modes₁₃, akpElemShift_amp, akpElemShift_paramX, akpElemShift_paramY]
    have := hxq₁ i; have := hyq₁ i; field_simp
  have hM_00 : (M.submatrix (0 : Fin (N + 2)).succAbove
      (0 : Fin (N + 2)).succAbove).det =
      thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₄ (modes i))) := by
    rw [← Matrix.det_submatrix_equiv_self e₁₁]
    have hblk : ((M.submatrix (0 : Fin (N + 2)).succAbove
        (0 : Fin (N + 2)).succAbove).submatrix e₁₁ e₁₁) =
        Matrix.fromBlocks (akpMatrix modes₁₃)
          (Matrix.of fun i (_ : Fin 1) ↦ (modes₁₃ i).amp *
            ((modes₁₃ i).paramX - (modes₁₃ i).paramY) / ((modes₁₃ i).paramX - q₃))
          (Matrix.of fun (_ : Fin 1) j ↦ (q₄ - q₃) / (q₄ - (modes₁₃ j).paramY))
          (Matrix.of fun (_ _ : Fin 1) ↦ (q₄ - q₃) / (q₄ - q₃)) := by
      ext (i | u) (j | v) <;>
        simp [M, B₂, he₁₁_inl, he₁₁_inr, he₂s_inl, he₂s_L, hm13_x, hm13_y]
    rw [hblk, det_akpBorderOne modes₁₃ q₄ q₃ (q₄ - q₃) hxy hxq₃ hyq₄ hyq₃ hq₄₃ hq₄₃,
      div_self hq₄₃, one_mul]
    congr 1; funext i; ext <;>
      simp only [modes₁₃, akpElemShift_amp, akpElemShift_paramX, akpElemShift_paramY]
    have := hxq₃ i; have := hyq₃ i; field_simp
  have hM_L0 : (M.submatrix (Fin.last (N + 1)).succAbove
      (0 : Fin (N + 2)).succAbove).det =
      (-1 : K) ^ N * ((q₂ - q₁) / (q₂ - q₃)) *
        thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₂ (modes i))) := by
    let A := M.submatrix (Fin.last (N + 1)).succAbove (0 : Fin (N + 2)).succAbove
    have hdet_perm : (A.submatrix e₁₀ e₁₁).det = (-1 : K) ^ N * A.det := by
      have hsub : A.submatrix e₁₀ e₁₁ = (A.submatrix (shiftBorderPerm N) id).submatrix e₁₁ e₁₁ :=
        rfl
      rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute, sign_shiftBorderPerm]
      simp
    have hblk : A.submatrix e₁₀ e₁₁ =
        Matrix.fromBlocks (akpMatrix modes₁₃)
          (Matrix.of fun i (_ : Fin 1) ↦ (modes₁₃ i).amp *
            ((modes₁₃ i).paramX - (modes₁₃ i).paramY) / ((modes₁₃ i).paramX - q₃))
          (Matrix.of fun (_ : Fin 1) j ↦ (q₂ - q₁) / (q₂ - (modes₁₃ j).paramY))
          (Matrix.of fun (_ _ : Fin 1) ↦ (q₂ - q₁) / (q₂ - q₃)) := by
      ext (i | u) (j | v) <;>
        simp [A, M, B₂, he₁₀_inl, he₁₀_inr, he₁₁_inl, he₁₁_inr, he₂s_inl, he₂s_0, he₂s_L,
          hm13_x, hm13_y]
    rw [hblk, det_akpBorderOne modes₁₃ q₂ q₃ (q₂ - q₁) hxy hxq₃ hyq₂ hyq₃ hq₂₃ hq₂₁] at hdet_perm
    have hA_val : A.det = (-1 : K) ^ N * ((-1 : K) ^ N * A.det) := by
      rw [← mul_assoc, hsign, one_mul]
    rw [hA_val, ← hdet_perm, mul_assoc]; congr 3; funext i; ext <;>
      simp only [modes₁₃, akpElemShift_amp, akpElemShift_paramX, akpElemShift_paramY]
    have := hxq₃ i; have := hyq₃ i; field_simp
  have hM_0L : (M.submatrix (0 : Fin (N + 2)).succAbove
      (Fin.last (N + 1)).succAbove).det =
      (-1 : K) ^ N * ((q₄ - q₃) / (q₄ - q₁)) *
        thetaAFin (fun i ↦ akpElemShift q₃ (akpElemShift q₄ (modes i))) := by
    let B := M.submatrix (0 : Fin (N + 2)).succAbove (Fin.last (N + 1)).succAbove
    have hdet_perm : (B.submatrix e₁₁ e₁₀).det = (-1 : K) ^ N * B.det := by
      have hsub : B.submatrix e₁₁ e₁₀ = (B.submatrix id (shiftBorderPerm N)).submatrix e₁₁ e₁₁ :=
        rfl
      rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute', sign_shiftBorderPerm]
      simp
    have hblk : B.submatrix e₁₁ e₁₀ =
        Matrix.fromBlocks (akpMatrix modes₁₃)
          (Matrix.of fun i (_ : Fin 1) ↦ (modes₁₃ i).amp *
            ((modes₁₃ i).paramX - (modes₁₃ i).paramY) / ((modes₁₃ i).paramX - q₁))
          (Matrix.of fun (_ : Fin 1) j ↦ (q₄ - q₃) / (q₄ - (modes₁₃ j).paramY))
          (Matrix.of fun (_ _ : Fin 1) ↦ (q₄ - q₃) / (q₄ - q₁)) := by
      ext (i | u) (j | v) <;>
        simp [B, M, B₂, he₁₁_inl, he₁₁_inr, he₁₀_inl, he₁₀_inr, he₂s_inl, he₂s_0, he₂s_L,
          hm13_x, hm13_y]
    rw [hblk, det_akpBorderOne modes₁₃ q₄ q₁ (q₄ - q₃) hxy hxq₁ hyq₄ hyq₁ hq₄₁ hq₄₃] at hdet_perm
    have hB_val : B.det = (-1 : K) ^ N * ((-1 : K) ^ N * B.det) := by
      rw [← mul_assoc, hsign, one_mul]
    rw [hB_val, ← hdet_perm, mul_assoc]; congr 3; funext i; ext <;>
      simp only [modes₁₃, akpElemShift_amp, akpElemShift_paramX, akpElemShift_paramY]
    have := hxq₁ i; have := hyq₁ i; field_simp
  have hdj := congrArg (fun x : K ↦ (q₁ - q₄) * (q₂ - q₃) * x) (Matrix.det_interiorCore_mul_det M)
  rw [hcore, hM_det, hM_LL, hM_00, hM_L0, hM_0L] at hdj
  have hlhs : (q₁ - q₄) * (q₂ - q₃) * (thetaAFin modes₁₃ *
      (((q₁ - q₃) * (q₂ - q₄) / ((q₁ - q₄) * (q₂ - q₃))) *
        thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₄ (modes i))))) =
      (q₁ - q₃) * (q₂ - q₄) * thetaAFin modes₁₃ *
        thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₄ (modes i))) := by field_simp
  have hrhs : (q₁ - q₄) * (q₂ - q₃) *
      (thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₃ (modes i))) *
        thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₄ (modes i))) -
      (-1 : K) ^ N * ((q₂ - q₁) / (q₂ - q₃)) *
        thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₂ (modes i))) *
        ((-1 : K) ^ N * ((q₄ - q₃) / (q₄ - q₁)) *
          thetaAFin (fun i ↦ akpElemShift q₃ (akpElemShift q₄ (modes i))))) =
      (q₁ - q₄) * (q₂ - q₃) *
        thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₃ (modes i))) *
        thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₄ (modes i))) +
      (q₁ - q₂) * (q₃ - q₄) *
        thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₂ (modes i))) *
        thetaAFin (fun i ↦ akpElemShift q₃ (akpElemShift q₄ (modes i))) := by
    have hpow : (-1 : K) ^ N * ((q₂ - q₁) / (q₂ - q₃)) *
        thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₂ (modes i))) *
        ((-1 : K) ^ N * ((q₄ - q₃) / (q₄ - q₁)) *
          thetaAFin (fun i ↦ akpElemShift q₃ (akpElemShift q₄ (modes i)))) =
        ((q₂ - q₁) / (q₂ - q₃)) * ((q₄ - q₃) / (q₄ - q₁)) *
          thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₂ (modes i))) *
          thetaAFin (fun i ↦ akpElemShift q₃ (akpElemShift q₄ (modes i))) := by
      calc _ = ((-1 : K) ^ N * (-1 : K) ^ N) * ((q₂ - q₁) / (q₂ - q₃)) *
              ((q₄ - q₃) / (q₄ - q₁)) *
              thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₂ (modes i))) *
              thetaAFin (fun i ↦ akpElemShift q₃ (akpElemShift q₄ (modes i))) := by ring
        _ = _ := by rw [hsign, one_mul]
    rw [hpow]; field_simp; ring
  rw [hlhs, hrhs] at hdj
  exact hdj

section RatFuncLift

private def HasZeroVal (f : RatFunc K) : Prop := f.denom.eval₂ (RingHom.id K) 0 ≠ 0
private noncomputable def evalZero (f : RatFunc K) : K := RatFunc.eval (RingHom.id K) 0 f

private theorem hasZeroVal_C (c : K) : HasZeroVal (RatFunc.C c) := by simp [HasZeroVal]
private theorem hasZeroVal_X : HasZeroVal (RatFunc.X : RatFunc K) := by simp [HasZeroVal]
private theorem hasZeroVal_one : HasZeroVal (1 : RatFunc K) := by simp [HasZeroVal]
private theorem evalZero_C (c : K) : evalZero (RatFunc.C c) = c := by simp [evalZero]
private theorem evalZero_X : evalZero (RatFunc.X : RatFunc K) = 0 := by simp [evalZero]
private theorem evalZero_one : evalZero (1 : RatFunc K) = 1 := by simp [evalZero]

private theorem hasZeroVal_add {x y : RatFunc K} (hx : HasZeroVal x) (hy : HasZeroVal y) :
    HasZeroVal (x + y) := fun h0 ↦ by
  have hm := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id K) 0
    (RatFunc.denom_add_dvd x y) h0
  rw [Polynomial.eval₂_mul] at hm; exact (mul_eq_zero.mp hm).elim hx hy

private theorem evalZero_add {x y : RatFunc K} (hx : HasZeroVal x) (hy : HasZeroVal y) :
    evalZero (x + y) = evalZero x + evalZero y :=
  RatFunc.eval_add (RingHom.id K) 0 hx hy

private theorem hasZeroVal_neg {x : RatFunc K} (hx : HasZeroVal x) :
    HasZeroVal (-x) := fun h0 ↦ by
  have hdvd : (-x).denom ∣ x.denom := by
    rw [RatFunc.denom_dvd (RatFunc.denom_ne_zero x)]
    exact ⟨-x.num, by rw [map_neg, neg_div, RatFunc.num_div_denom]⟩
  exact hx (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id K) 0 hdvd h0)

private theorem evalZero_neg {x : RatFunc K} (hx : HasZeroVal x) :
    evalZero (-x) = -evalZero x := by
  have h := evalZero_add (hasZeroVal_neg hx) hx
  rw [neg_add_cancel, show evalZero (0 : RatFunc K) = 0 by simp [evalZero]] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem hasZeroVal_sub {x y : RatFunc K} (hx : HasZeroVal x) (hy : HasZeroVal y) :
    HasZeroVal (x - y) := by rw [sub_eq_add_neg]; exact hasZeroVal_add hx (hasZeroVal_neg hy)

private theorem evalZero_sub {x y : RatFunc K} (hx : HasZeroVal x) (hy : HasZeroVal y) :
    evalZero (x - y) = evalZero x - evalZero y := by
  rw [sub_eq_add_neg, evalZero_add hx (hasZeroVal_neg hy), evalZero_neg hy, ← sub_eq_add_neg]

private theorem hasZeroVal_mul {x y : RatFunc K} (hx : HasZeroVal x) (hy : HasZeroVal y) :
    HasZeroVal (x * y) := fun h0 ↦ by
  have hm := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id K) 0
    (RatFunc.denom_mul_dvd x y) h0
  rw [Polynomial.eval₂_mul] at hm; exact (mul_eq_zero.mp hm).elim hx hy

private theorem evalZero_mul {x y : RatFunc K} (hx : HasZeroVal x) (hy : HasZeroVal y) :
    evalZero (x * y) = evalZero x * evalZero y :=
  RatFunc.eval_mul (RingHom.id K) 0 hx hy

private theorem hasZeroVal_pow (k : ℕ) {x : RatFunc K} (hx : HasZeroVal x) :
    HasZeroVal (x ^ k) := by
  induction k with
  | zero => simpa using hasZeroVal_one (K := K)
  | succ k ih => rw [pow_succ]; exact hasZeroVal_mul ih hx

private theorem evalZero_pow (k : ℕ) {x : RatFunc K} (hx : HasZeroVal x) :
    evalZero (x ^ k) = evalZero x ^ k := by
  induction k with
  | zero => simp [evalZero_one]
  | succ k ih => rw [pow_succ, evalZero_mul (hasZeroVal_pow k hx) hx, ih, pow_succ]

private theorem hasZeroVal_algebraMap (p : Polynomial K) :
    HasZeroVal (algebraMap (Polynomial K) (RatFunc K) p) := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    rw [RatFunc.algebraMap_C]
    exact hasZeroVal_C a
  · intro p q hp hq
    rw [map_add]
    exact hasZeroVal_add hp hq
  · intro n a ih
    rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
    exact hasZeroVal_mul ih hasZeroVal_X

private theorem evalZero_algebraMap (p : Polynomial K) :
    evalZero (algebraMap (Polynomial K) (RatFunc K) p) = p.eval₂ (RingHom.id K) 0 := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    rw [RatFunc.algebraMap_C, evalZero_C, Polynomial.eval₂_C]
    rfl
  · intro p q hp hq
    rw [map_add, evalZero_add (hasZeroVal_algebraMap p) (hasZeroVal_algebraMap q), hp, hq,
      Polynomial.eval₂_add]
  · intro n a _
    rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X,
      evalZero_mul (hasZeroVal_algebraMap _) hasZeroVal_X, evalZero_X, mul_zero,
      Polynomial.eval₂_mul, Polynomial.eval₂_X, mul_zero]

private theorem hasZeroVal_inv {x : RatFunc K} (hx : HasZeroVal x) (hx0 : evalZero x ≠ 0) :
    HasZeroVal x⁻¹ := fun h0 ↦ by
  have hx_ne : x ≠ 0 := fun h ↦ by subst h; simp [evalZero] at hx0
  have hx_num_ne : x.num ≠ 0 := fun h ↦ hx_ne <| by
    rw [← RatFunc.num_div_denom x, h, map_zero, zero_div]
  have hdvd : x⁻¹.denom ∣ x.num := by
    rw [RatFunc.denom_dvd hx_num_ne]
    exact ⟨x.denom, by rw [← inv_div, RatFunc.num_div_denom]⟩
  have hnum : x.num.eval₂ (RingHom.id K) 0 = 0 :=
    Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id K) 0 hdvd h0
  have hmul_eq : x * algebraMap (Polynomial K) (RatFunc K) x.denom =
      algebraMap (Polynomial K) (RatFunc K) x.num := by
    calc x * algebraMap (Polynomial K) (RatFunc K) x.denom
        = (algebraMap (Polynomial K) (RatFunc K) x.num /
            algebraMap (Polynomial K) (RatFunc K) x.denom) *
            algebraMap (Polynomial K) (RatFunc K) x.denom := by rw [RatFunc.num_div_denom]
      _ = algebraMap (Polynomial K) (RatFunc K) x.num :=
            div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))
  have hev := congrArg evalZero hmul_eq
  rw [evalZero_mul hx (hasZeroVal_algebraMap x.denom),
    evalZero_algebraMap, evalZero_algebraMap, hnum] at hev
  exact (mul_eq_zero.mp hev).elim hx0 hx

private theorem evalZero_inv {x : RatFunc K} (hx : HasZeroVal x) (hx0 : evalZero x ≠ 0) :
    evalZero x⁻¹ = (evalZero x)⁻¹ := by
  have hx_ne : x ≠ 0 := fun h ↦ by subst h; simp [evalZero] at hx0
  have h := evalZero_mul (hasZeroVal_inv hx hx0) hx
  rw [inv_mul_cancel₀ hx_ne, evalZero_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private theorem hasZeroVal_div {x y : RatFunc K} (hx : HasZeroVal x) (hy : HasZeroVal y)
    (hy0 : evalZero y ≠ 0) : HasZeroVal (x / y) := by
  rw [div_eq_mul_inv]; exact hasZeroVal_mul hx (hasZeroVal_inv hy hy0)

private theorem evalZero_div {x y : RatFunc K} (hx : HasZeroVal x) (hy : HasZeroVal y)
    (hy0 : evalZero y ≠ 0) : evalZero (x / y) = evalZero x / evalZero y := by
  rw [div_eq_mul_inv, evalZero_mul hx (hasZeroVal_inv hy hy0), evalZero_inv hy hy0,
    ← div_eq_mul_inv]

private theorem hasZeroVal_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, HasZeroVal (f i)) : HasZeroVal (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hasZeroVal_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]; exact hasZeroVal_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem evalZero_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, HasZeroVal (f i)) :
    evalZero (∏ i ∈ s, f i) = ∏ i ∈ s, evalZero (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalZero_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalZero_mul (hf a (Finset.mem_insert_self a s))
        (hasZeroVal_prod s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem hasZeroVal_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, HasZeroVal (f i)) : HasZeroVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [HasZeroVal]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact hasZeroVal_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem evalZero_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, HasZeroVal (f i)) :
    evalZero (∑ i ∈ s, f i) = ∑ i ∈ s, evalZero (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalZero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalZero_add (hf a (Finset.mem_insert_self a s))
        (hasZeroVal_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def pertQ (q : K) (k : ℕ) : RatFunc K := RatFunc.C q + RatFunc.X ^ k

private theorem hasZeroVal_pertQ (q : K) (k : ℕ) : HasZeroVal (pertQ q k) :=
  hasZeroVal_add (hasZeroVal_C q) (hasZeroVal_pow k hasZeroVal_X)

private theorem evalZero_pertQ (q : K) {k : ℕ} (hk : 1 ≤ k) : evalZero (pertQ q k) = q := by
  rw [pertQ, evalZero_add (hasZeroVal_C q) (hasZeroVal_pow k hasZeroVal_X), evalZero_C,
    evalZero_pow k hasZeroVal_X, evalZero_X, zero_pow (by omega), add_zero]

private theorem pertQ_sub_pertQ_ne_zero (q₁ q₂ : K) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hne : k₁ ≠ k₂) :
    pertQ q₁ k₁ - pertQ q₂ k₂ ≠ 0 := fun h ↦ by
  have heq : RatFunc.C q₁ + (RatFunc.X : RatFunc K) ^ k₁ =
      RatFunc.C q₂ + (RatFunc.X : RatFunc K) ^ k₂ := sub_eq_zero.mp h
  have hpoly : Polynomial.C q₁ + Polynomial.X ^ k₁ = Polynomial.C q₂ + Polynomial.X ^ k₂ := by
    apply RatFunc.algebraMap_injective K
    simpa [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X] using heq
  have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff k₁) hpoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow,
    show k₁ ≠ 0 by omega, ↓reduceIte, zero_add, hne] at hcoeff
  exact one_ne_zero hcoeff

private theorem c_sub_pertQ_ne_zero (x q : K) {k : ℕ} (hk : 1 ≤ k) :
    RatFunc.C x - pertQ q k ≠ 0 := fun h ↦ by
  have heq : RatFunc.C x = RatFunc.C q + (RatFunc.X : RatFunc K) ^ k := sub_eq_zero.mp h
  have hpoly : Polynomial.C x = Polynomial.C q + Polynomial.X ^ k := by
    apply RatFunc.algebraMap_injective K
    simpa [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X] using heq
  have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff k) hpoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow,
    show k ≠ 0 by omega, ↓reduceIte, zero_add] at hcoeff
  exact zero_ne_one hcoeff

private theorem akpPhase_C (x y x' y' : K) :
    akpPhase (RatFunc.C x) (RatFunc.C y) (RatFunc.C x') (RatFunc.C y') =
      RatFunc.C (akpPhase x y x' y') := by
  simp only [akpPhase_def, map_div₀, map_mul, map_sub]

private theorem evalZero_akpElemShift {mR : AKPMode (RatFunc K)} {m : AKPMode K}
    {r : RatFunc K} {q : K}
    (ha : HasZeroVal mR.amp) (hx : HasZeroVal mR.paramX) (hy : HasZeroVal mR.paramY)
    (hr : HasZeroVal r) (heva : evalZero mR.amp = m.amp) (hevx : evalZero mR.paramX = m.paramX)
    (hevy : evalZero mR.paramY = m.paramY) (hevr : evalZero r = q) (hq : m.paramY - q ≠ 0) :
    HasZeroVal (akpElemShift r mR).amp ∧
      evalZero (akpElemShift r mR).amp = (akpElemShift q m).amp := by
  have hd : HasZeroVal (mR.paramY - r) := hasZeroVal_sub hy hr
  have hd0 : evalZero (mR.paramY - r) ≠ 0 := by
    rw [evalZero_sub hy hr, hevy, hevr]; exact hq
  have hn : HasZeroVal (mR.amp * (mR.paramX - r)) := hasZeroVal_mul ha (hasZeroVal_sub hx hr)
  refine ⟨by rw [akpElemShift_amp]; exact hasZeroVal_div hn hd hd0, ?_⟩
  rw [akpElemShift_amp, evalZero_div hn hd hd0, evalZero_mul ha (hasZeroVal_sub hx hr),
    evalZero_sub hx hr, evalZero_sub hy hr, heva, hevx, hevy, hevr, akpElemShift_amp]

private theorem thetaAFin_pert {N : ℕ} (modes : Fin N → AKPMode K)
    {r_a r_b : RatFunc K} {q_a q_b : K}
    (hra : HasZeroVal r_a) (hrb : HasZeroVal r_b)
    (heva : evalZero r_a = q_a) (hevb : evalZero r_b = q_b)
    (hqa : ∀ i : Fin N, (modes i).paramY - q_a ≠ 0)
    (hqb : ∀ i : Fin N, (modes i).paramY - q_b ≠ 0) :
    let modesR : Fin N → AKPMode (RatFunc K) := fun i ↦
      ⟨RatFunc.C (modes i).amp, RatFunc.C (modes i).paramX, RatFunc.C (modes i).paramY⟩
    HasZeroVal (thetaAFin (fun i ↦ akpElemShift r_a (akpElemShift r_b (modesR i)))) ∧
      evalZero (thetaAFin (fun i ↦ akpElemShift r_a (akpElemShift r_b (modesR i)))) =
        thetaAFin (fun i ↦ akpElemShift q_a (akpElemShift q_b (modes i))) := by
  intro modesR
  have hamp : ∀ i : Fin N,
      HasZeroVal (akpElemShift r_a (akpElemShift r_b (modesR i))).amp ∧
        evalZero (akpElemShift r_a (akpElemShift r_b (modesR i))).amp =
          (akpElemShift q_a (akpElemShift q_b (modes i))).amp := fun i ↦ by
    have hb := evalZero_akpElemShift (mR := modesR i) (m := modes i) (hasZeroVal_C _)
      (hasZeroVal_C _) (hasZeroVal_C _) hrb (evalZero_C _) (evalZero_C _) (evalZero_C _) hevb
      (hqb i)
    exact evalZero_akpElemShift hb.1 (hasZeroVal_C _) (hasZeroVal_C _) hra hb.2
      (evalZero_C _) (evalZero_C _) heva (hqa i)
  have hterm : ∀ I : Finset (Fin N),
      HasZeroVal (akpSubsetTerm (fun i ↦ akpElemShift r_a (akpElemShift r_b (modesR i))) I) ∧
        evalZero (akpSubsetTerm (fun i ↦ akpElemShift r_a (akpElemShift r_b (modesR i))) I) =
          akpSubsetTerm (fun i ↦ akpElemShift q_a (akpElemShift q_b (modes i))) I := fun I ↦ by
    simp only [akpSubsetTerm_def, akpElemShift_paramX, akpElemShift_paramY, modesR, akpPhase_C]
    have hp1 := hasZeroVal_prod I _ fun i _ ↦ (hamp i).1
    have hp2 : HasZeroVal (∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
        RatFunc.C (akpPhase (modes i).paramX (modes i).paramY
          (modes j).paramX (modes j).paramY)) :=
      hasZeroVal_prod I _ fun i _ ↦ hasZeroVal_prod _ _ fun j _ ↦ hasZeroVal_C _
    have he2 : evalZero (∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
          RatFunc.C (akpPhase (modes i).paramX (modes i).paramY
            (modes j).paramX (modes j).paramY)) =
        ∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
          akpPhase (modes i).paramX (modes i).paramY (modes j).paramX (modes j).paramY := by
      rw [evalZero_prod I _ fun i _ ↦ hasZeroVal_prod _ _ fun j _ ↦ hasZeroVal_C _]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [evalZero_prod _ _ fun j _ ↦ hasZeroVal_C _]
      exact Finset.prod_congr rfl fun j _ ↦ evalZero_C _
    refine ⟨hasZeroVal_mul hp1 hp2, ?_⟩
    rw [evalZero_mul hp1 hp2, evalZero_prod I _ (fun i _ ↦ (hamp i).1), he2]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ (hamp i).2
  rw [thetaAFin_eq_sum_powerset, thetaAFin_eq_sum_powerset]
  refine ⟨hasZeroVal_sum _ _ fun I _ ↦ (hterm I).1, ?_⟩
  rw [evalZero_sum _ _ fun I _ ↦ (hterm I).1]
  exact Finset.sum_congr rfl fun I _ ↦ (hterm I).2

end RatFuncLift

/-- **Master 4-parameter AKP Fay identity**: for arbitrary `N`-soliton modes and parameters
`q₁, q₂, q₃, q₄ : K` avoiding only the denominators `x_i - y_j` and `y_i - q_k`,
`(q₁ - q₃)(q₂ - q₄) Θ₁₃ Θ₂₄ = (q₁ - q₄)(q₂ - q₃) Θ₂₃ Θ₁₄ + (q₁ - q₂)(q₃ - q₄) Θ₁₂ Θ₃₄`. -/
theorem akpFay4 {N : ℕ} (modes : Fin N → AKPMode K) (q₁ q₂ q₃ q₄ : K)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hq₁ : ∀ i : Fin N, (modes i).paramY - q₁ ≠ 0)
    (hq₂ : ∀ i : Fin N, (modes i).paramY - q₂ ≠ 0)
    (hq₃ : ∀ i : Fin N, (modes i).paramY - q₃ ≠ 0)
    (hq₄ : ∀ i : Fin N, (modes i).paramY - q₄ ≠ 0) :
    (q₁ - q₃) * (q₂ - q₄) *
      thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₃ (modes i))) *
      thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₄ (modes i))) =
    (q₁ - q₄) * (q₂ - q₃) *
      thetaAFin (fun i ↦ akpElemShift q₂ (akpElemShift q₃ (modes i))) *
      thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₄ (modes i))) +
    (q₁ - q₂) * (q₃ - q₄) *
      thetaAFin (fun i ↦ akpElemShift q₁ (akpElemShift q₂ (modes i))) *
      thetaAFin (fun i ↦ akpElemShift q₃ (akpElemShift q₄ (modes i))) := by
  let modesR : Fin N → AKPMode (RatFunc K) := fun i ↦
    ⟨RatFunc.C (modes i).amp, RatFunc.C (modes i).paramX, RatFunc.C (modes i).paramY⟩
  let r₁ := pertQ q₁ 1; let r₂ := pertQ q₂ 2; let r₃ := pertQ q₃ 3; let r₄ := pertQ q₄ 4
  have hr₁ := hasZeroVal_pertQ q₁ 1; have hr₂ := hasZeroVal_pertQ q₂ 2
  have hr₃ := hasZeroVal_pertQ q₃ 3; have hr₄ := hasZeroVal_pertQ q₄ 4
  have hev₁ := evalZero_pertQ q₁ (k := 1) (by omega)
  have hev₂ := evalZero_pertQ q₂ (k := 2) (by omega)
  have hev₃ := evalZero_pertQ q₃ (k := 3) (by omega)
  have hev₄ := evalZero_pertQ q₄ (k := 4) (by omega)
  have hxyR : ∀ i j : Fin N, (modesR i).paramX - (modesR j).paramY ≠ 0 := fun i j h ↦ by
    apply hxy i j; apply RatFunc.C_injective (K := K)
    simpa [modesR, map_sub] using h
  have hfay := akpFay4_distinct modesR r₁ r₂ r₃ r₄ hxyR
    (fun i ↦ c_sub_pertQ_ne_zero _ q₁ (by omega)) (fun i ↦ c_sub_pertQ_ne_zero _ q₃ (by omega))
    (fun i ↦ c_sub_pertQ_ne_zero _ q₁ (by omega)) (fun i ↦ c_sub_pertQ_ne_zero _ q₂ (by omega))
    (fun i ↦ c_sub_pertQ_ne_zero _ q₃ (by omega)) (fun i ↦ c_sub_pertQ_ne_zero _ q₄ (by omega))
    (pertQ_sub_pertQ_ne_zero q₁ q₂ (by omega) (by omega))
    (pertQ_sub_pertQ_ne_zero q₁ q₃ (by omega) (by omega))
    (pertQ_sub_pertQ_ne_zero q₁ q₄ (by omega) (by omega))
    (pertQ_sub_pertQ_ne_zero q₂ q₃ (by omega) (by omega))
    (pertQ_sub_pertQ_ne_zero q₂ q₄ (by omega) (by omega))
    (pertQ_sub_pertQ_ne_zero q₃ q₄ (by omega) (by omega))
  have h13 := thetaAFin_pert modes hr₁ hr₃ hev₁ hev₃ hq₁ hq₃
  have h24 := thetaAFin_pert modes hr₂ hr₄ hev₂ hev₄ hq₂ hq₄
  have h23 := thetaAFin_pert modes hr₂ hr₃ hev₂ hev₃ hq₂ hq₃
  have h14 := thetaAFin_pert modes hr₁ hr₄ hev₁ hev₄ hq₁ hq₄
  have h12 := thetaAFin_pert modes hr₁ hr₂ hev₁ hev₂ hq₁ hq₂
  have h34 := thetaAFin_pert modes hr₃ hr₄ hev₃ hev₄ hq₃ hq₄
  have hd₁₃ := hasZeroVal_sub hr₁ hr₃; have hd₂₄ := hasZeroVal_sub hr₂ hr₄
  have hd₁₄ := hasZeroVal_sub hr₁ hr₄; have hd₂₃ := hasZeroVal_sub hr₂ hr₃
  have hd₁₂ := hasZeroVal_sub hr₁ hr₂; have hd₃₄ := hasZeroVal_sub hr₃ hr₄
  have hev := congrArg evalZero hfay
  rw [evalZero_mul (hasZeroVal_mul (hasZeroVal_mul hd₁₃ hd₂₄) h13.1) h24.1,
    evalZero_mul (hasZeroVal_mul hd₁₃ hd₂₄) h13.1, evalZero_mul hd₁₃ hd₂₄,
    evalZero_sub hr₁ hr₃, evalZero_sub hr₂ hr₄, hev₁, hev₂, hev₃, hev₄, h13.2, h24.2,
    evalZero_add
      (hasZeroVal_mul (hasZeroVal_mul (hasZeroVal_mul hd₁₄ hd₂₃) h23.1) h14.1)
      (hasZeroVal_mul (hasZeroVal_mul (hasZeroVal_mul hd₁₂ hd₃₄) h12.1) h34.1),
    evalZero_mul (hasZeroVal_mul (hasZeroVal_mul hd₁₄ hd₂₃) h23.1) h14.1,
    evalZero_mul (hasZeroVal_mul hd₁₄ hd₂₃) h23.1, evalZero_mul hd₁₄ hd₂₃,
    evalZero_sub hr₁ hr₄, evalZero_sub hr₂ hr₃, hev₁, hev₂, hev₃, hev₄, h23.2, h14.2,
    evalZero_mul (hasZeroVal_mul (hasZeroVal_mul hd₁₂ hd₃₄) h12.1) h34.1,
    evalZero_mul (hasZeroVal_mul hd₁₂ hd₃₄) h12.1, evalZero_mul hd₁₂ hd₃₄,
    evalZero_sub hr₁ hr₂, evalZero_sub hr₃ hr₄, hev₁, hev₂, hev₃, hev₄, h12.2, h34.2] at hev
  exact hev

end Fay4

/-! ### 4. General AKP 2-shift and cross-shift bilinear identities -/

section BilinearIdentities

variable {K : Type*} [Field K]

/-- **General AKP 2-shift bilinear identity**:
`Θ₁ Θ₂ - E(p₁, p₂)^2 Θ Θ₁₂ = (1 - E(p₁, p₂)^2) Θ(U₁₂) Θ(V₁₂)`. -/
theorem akpBilinearShift {N : ℕ} (modes : Fin N → AKPMode K) (p₁ p₂ : K)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0)
    (hxp₁ : ∀ i : Fin N, (modes i).paramX + p₁ ≠ 0)
    (hyp₁p : ∀ i : Fin N, (modes i).paramY + p₁ ≠ 0)
    (hyp₁m : ∀ i : Fin N, (modes i).paramY - p₁ ≠ 0)
    (hxp₂ : ∀ i : Fin N, (modes i).paramX + p₂ ≠ 0)
    (hyp₂p : ∀ i : Fin N, (modes i).paramY + p₂ ≠ 0)
    (hyp₂m : ∀ i : Fin N, (modes i).paramY - p₂ ≠ 0) :
    thetaAFin (shiftAKPModesFin p₁ modes) * thetaAFin (shiftAKPModesFin p₂ modes) -
      (cayleyE p₁ p₂) ^ 2 * thetaAFin modes *
        thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modes)) =
    (1 - (cayleyE p₁ p₂) ^ 2) *
      thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i)) *
      thetaAFin (fun i ↦ akpBilinearShiftV p₁ p₂ (modes i)) := by
  let base : Fin N → AKPMode K := fun i ↦
    akpHalfShiftPlus p₁ (akpHalfShiftPlus p₂ (modes i))
  have hfay := akpFay4 base (-p₁) p₁ (-p₂) p₂ hxy
    (fun i ↦ by simpa [base, sub_neg_eq_add] using hyp₁p i)
    (fun i ↦ by simpa [base] using hyp₁m i)
    (fun i ↦ by simpa [base, sub_neg_eq_add] using hyp₂p i)
    (fun i ↦ by simpa [base] using hyp₂m i)
  have h13 : (fun i ↦ akpElemShift (-p₁) (akpElemShift (-p₂) (base i))) = modes := by
    funext i; ext <;> simp only [base, akpElemShift_amp, akpHalfShiftPlus_amp,
      akpElemShift_paramX, akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY,
      sub_neg_eq_add]
    have := hxp₁ i; have := hyp₁p i; have := hxp₂ i; have := hyp₂p i; field_simp
  have h24 : (fun i ↦ akpElemShift p₁ (akpElemShift p₂ (base i))) =
      shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modes) := by
    funext i; ext <;> simp only [base, shiftAKPModesFin_def, shiftAKPMode_def,
      solitonShiftOmega_def, cayleyE_def, akpElemShift_amp, akpHalfShiftPlus_amp,
      akpElemShift_paramX, akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY]
    have := hxp₁ i; have := hyp₁m i; have := hyp₁p i
    have := hxp₂ i; have := hyp₂m i; have := hyp₂p i; field_simp
  have h23 : (fun i ↦ akpElemShift p₁ (akpElemShift (-p₂) (base i))) =
      shiftAKPModesFin p₁ modes := by
    funext i; ext <;> simp only [base, shiftAKPModesFin_def, shiftAKPMode_def,
      solitonShiftOmega_def, cayleyE_def, akpElemShift_amp, akpHalfShiftPlus_amp,
      akpElemShift_paramX, akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY,
      sub_neg_eq_add]
    have := hxp₁ i; have := hyp₁m i; have := hyp₁p i; have := hxp₂ i; have := hyp₂p i
    field_simp
  have h14 : (fun i ↦ akpElemShift (-p₁) (akpElemShift p₂ (base i))) =
      shiftAKPModesFin p₂ modes := by
    funext i; ext <;> simp only [base, shiftAKPModesFin_def, shiftAKPMode_def,
      solitonShiftOmega_def, cayleyE_def, akpElemShift_amp, akpHalfShiftPlus_amp,
      akpElemShift_paramX, akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY,
      sub_neg_eq_add]
    have := hxp₁ i; have := hyp₁p i; have := hxp₂ i; have := hyp₂m i; have := hyp₂p i
    field_simp
  have h12 : (fun i ↦ akpElemShift (-p₁) (akpElemShift p₁ (base i))) =
      fun i ↦ akpBilinearShiftU p₁ p₂ (modes i) := by
    funext i; ext <;> simp only [base, akpBilinearShiftU_amp, akpBilinearShiftU_paramX,
      akpBilinearShiftU_paramY, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY, sub_neg_eq_add]
    have := hxp₁ i; have := hyp₁p i; have := hxp₂ i; have := hyp₁m i; field_simp
  have h34 : (fun i ↦ akpElemShift (-p₂) (akpElemShift p₂ (base i))) =
      fun i ↦ akpBilinearShiftV p₁ p₂ (modes i) := by
    funext i; ext <;> simp only [base, akpBilinearShiftV_amp, akpBilinearShiftV_paramX,
      akpBilinearShiftV_paramY, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY, sub_neg_eq_add]
    have := hxp₁ i; have := hxp₂ i; have := hyp₂p i; have := hyp₂m i; field_simp
  rw [h13, h24, h23, h14, h12, h34] at hfay
  have hcoeff := congrArg (fun x : K ↦ -(x / (p₁ + p₂) ^ 2)) hfay
  rw [cayleyE_def]
  have hL : -((-p₁ - -p₂) * (p₁ - p₂) * thetaAFin modes *
      thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modes)) / (p₁ + p₂) ^ 2) =
      ((p₁ - p₂) / (p₁ + p₂)) ^ 2 * thetaAFin modes *
        thetaAFin (shiftAKPModesFin p₁ (shiftAKPModesFin p₂ modes)) := by field_simp; ring
  have hR : -(((-p₁ - p₂) * (p₁ - -p₂) * thetaAFin (shiftAKPModesFin p₁ modes) *
      thetaAFin (shiftAKPModesFin p₂ modes) +
      (-p₁ - p₁) * (-p₂ - p₂) * thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i)) *
        thetaAFin (fun i ↦ akpBilinearShiftV p₁ p₂ (modes i))) / (p₁ + p₂) ^ 2) =
      thetaAFin (shiftAKPModesFin p₁ modes) * thetaAFin (shiftAKPModesFin p₂ modes) -
        (1 - ((p₁ - p₂) / (p₁ + p₂)) ^ 2) *
          thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i)) *
          thetaAFin (fun i ↦ akpBilinearShiftV p₁ p₂ (modes i)) := by field_simp; ring
  rw [hL, hR] at hcoeff
  linear_combination -hcoeff

/-- **Cross-shift bilinear identity for `akpBilinearShiftU`**. -/
theorem akpCrossShift_u {N : ℕ} (modes : Fin N → AKPMode K) (p₁ p₂ p₃ : K)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0)
    (hxp₂ : ∀ i : Fin N, (modes i).paramX + p₂ ≠ 0)
    (hxp₃ : ∀ i : Fin N, (modes i).paramX + p₃ ≠ 0)
    (hyp₁m : ∀ i : Fin N, (modes i).paramY - p₁ ≠ 0)
    (hyp₂p : ∀ i : Fin N, (modes i).paramY + p₂ ≠ 0)
    (hyp₂m : ∀ i : Fin N, (modes i).paramY - p₂ ≠ 0)
    (hyp₃p : ∀ i : Fin N, (modes i).paramY + p₃ ≠ 0) :
    cayleyE p₂ p₃ * cayleyE p₁ p₂ * thetaAFin modes *
        thetaAFin (shiftAKPModesFin p₂ (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i))) +
      thetaAFin (shiftAKPModesFin p₂ modes) *
        thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i)) =
    2 * p₂ * (p₁ + p₃) / ((p₁ + p₂) * (p₂ + p₃)) *
      thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i)) *
      thetaAFin (fun i ↦ akpBilinearShiftU p₂ p₃ (modes i)) := by
  let base : Fin N → AKPMode K := fun i ↦
    akpHalfShiftPlus p₂ (akpHalfShiftPlus p₃ (modes i))
  have hfay := akpFay4 base p₁ p₂ (-p₂) (-p₃) hxy
    (fun i ↦ by simpa [base] using hyp₁m i)
    (fun i ↦ by simpa [base] using hyp₂m i)
    (fun i ↦ by simpa [base, sub_neg_eq_add] using hyp₂p i)
    (fun i ↦ by simpa [base, sub_neg_eq_add] using hyp₃p i)
  have h13 : (fun i ↦ akpElemShift p₁ (akpElemShift (-p₂) (base i))) =
      fun i ↦ akpBilinearShiftU p₁ p₃ (modes i) := by
    funext i; ext <;> simp only [base, akpBilinearShiftU_amp, akpBilinearShiftU_paramX,
      akpBilinearShiftU_paramY, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY, sub_neg_eq_add]
    have := hxp₂ i; have := hyp₂p i; have := hxp₃ i; have := hyp₁m i; field_simp
  have h24 : (fun i ↦ akpElemShift p₂ (akpElemShift (-p₃) (base i))) =
      shiftAKPModesFin p₂ modes := by
    funext i; ext <;> simp only [base, shiftAKPModesFin_def, shiftAKPMode_def,
      solitonShiftOmega_def, cayleyE_def, akpElemShift_amp, akpHalfShiftPlus_amp,
      akpElemShift_paramX, akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY,
      sub_neg_eq_add]
    have := hxp₃ i; have := hyp₃p i; have := hxp₂ i; have := hyp₂m i; have := hyp₂p i
    field_simp
  have h23 : (fun i ↦ akpElemShift p₂ (akpElemShift (-p₂) (base i))) =
      fun i ↦ akpBilinearShiftU p₂ p₃ (modes i) := by
    funext i; ext <;> simp only [base, akpBilinearShiftU_amp, akpBilinearShiftU_paramX,
      akpBilinearShiftU_paramY, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY, sub_neg_eq_add]
    have := hxp₂ i; have := hyp₂p i; have := hxp₃ i; have := hyp₂m i; field_simp
  have h14 : (fun i ↦ akpElemShift p₁ (akpElemShift (-p₃) (base i))) =
      fun i ↦ akpBilinearShiftU p₁ p₂ (modes i) := by
    funext i; ext <;> simp only [base, akpBilinearShiftU_amp, akpBilinearShiftU_paramX,
      akpBilinearShiftU_paramY, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY, sub_neg_eq_add]
    have := hxp₃ i; have := hyp₃p i; have := hxp₂ i; have := hyp₁m i; field_simp
  have h12 : (fun i ↦ akpElemShift p₁ (akpElemShift p₂ (base i))) =
      shiftAKPModesFin p₂ (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i)) := by
    funext i; ext <;> simp only [base, shiftAKPModesFin_def, shiftAKPMode_def,
      solitonShiftOmega_def, cayleyE_def, akpBilinearShiftU_amp, akpBilinearShiftU_paramX,
      akpBilinearShiftU_paramY, akpElemShift_amp, akpHalfShiftPlus_amp, akpElemShift_paramX,
      akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY]
    have := hxp₂ i; have := hyp₂m i; have := hyp₂p i; have := hxp₃ i; have := hyp₁m i
    field_simp
  have h34 : (fun i ↦ akpElemShift (-p₂) (akpElemShift (-p₃) (base i))) = modes := by
    funext i; ext <;> simp only [base, akpElemShift_amp, akpHalfShiftPlus_amp,
      akpElemShift_paramX, akpElemShift_paramY, akpHalfShiftPlus_paramX, akpHalfShiftPlus_paramY,
      sub_neg_eq_add]
    have := hxp₃ i; have := hyp₃p i; have := hxp₂ i; have := hyp₂p i; field_simp
  rw [h13, h24, h23, h14, h12, h34] at hfay
  have hdiv := congrArg (fun x : K ↦ x / ((p₁ + p₂) * (p₂ + p₃))) hfay
  rw [cayleyE_def, cayleyE_def]
  have hL : (p₁ - -p₂) * (p₂ - -p₃) *
      thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i)) *
      thetaAFin (shiftAKPModesFin p₂ modes) / ((p₁ + p₂) * (p₂ + p₃)) =
      thetaAFin (shiftAKPModesFin p₂ modes) *
        thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i)) := by field_simp; ring
  have hR : ((p₁ - -p₃) * (p₂ - -p₂) *
      thetaAFin (fun i ↦ akpBilinearShiftU p₂ p₃ (modes i)) *
      thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i)) +
      (p₁ - p₂) * (-p₂ - -p₃) *
        thetaAFin (shiftAKPModesFin p₂ (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i))) *
        thetaAFin modes) / ((p₁ + p₂) * (p₂ + p₃)) =
      2 * p₂ * (p₁ + p₃) / ((p₁ + p₂) * (p₂ + p₃)) *
        thetaAFin (fun i ↦ akpBilinearShiftU p₁ p₂ (modes i)) *
        thetaAFin (fun i ↦ akpBilinearShiftU p₂ p₃ (modes i)) -
      (p₂ - p₃) / (p₂ + p₃) * ((p₁ - p₂) / (p₁ + p₂)) * thetaAFin modes *
        thetaAFin (shiftAKPModesFin p₂ (fun i ↦ akpBilinearShiftU p₁ p₃ (modes i))) := by
    field_simp; ring
  rw [hL, hR] at hdiv
  rw [hdiv]; ring

/-- **Cross-shift bilinear identity for `akpBilinearShiftV`**. -/
theorem akpCrossShift_v {N : ℕ} (modes : Fin N → AKPMode K) (p₁ p₂ p₃ : K)
    (hxy : ∀ i j : Fin N, (modes i).paramX - (modes j).paramY ≠ 0)
    (hp₁₂ : p₁ + p₂ ≠ 0) (hp₂₃ : p₂ + p₃ ≠ 0)
    (hxp₁ : ∀ i : Fin N, (modes i).paramX + p₁ ≠ 0)
    (hxp₂ : ∀ i : Fin N, (modes i).paramX + p₂ ≠ 0)
    (hyp₁p : ∀ i : Fin N, (modes i).paramY + p₁ ≠ 0)
    (hyp₂p : ∀ i : Fin N, (modes i).paramY + p₂ ≠ 0)
    (hyp₂m : ∀ i : Fin N, (modes i).paramY - p₂ ≠ 0)
    (hyp₃m : ∀ i : Fin N, (modes i).paramY - p₃ ≠ 0) :
    cayleyE p₂ p₃ * cayleyE p₁ p₂ * thetaAFin modes *
        thetaAFin (shiftAKPModesFin p₂ (fun i ↦ akpBilinearShiftV p₁ p₃ (modes i))) +
      thetaAFin (shiftAKPModesFin p₂ modes) *
        thetaAFin (fun i ↦ akpBilinearShiftV p₁ p₃ (modes i)) =
    2 * p₂ * (p₁ + p₃) / ((p₁ + p₂) * (p₂ + p₃)) *
      thetaAFin (fun i ↦ akpBilinearShiftV p₁ p₂ (modes i)) *
      thetaAFin (fun i ↦ akpBilinearShiftV p₂ p₃ (modes i)) := by
  have hu := akpCrossShift_u modes p₃ p₂ p₁ hxy
    (by rw [add_comm]; exact hp₂₃) (by rw [add_comm]; exact hp₁₂)
    hxp₂ hxp₁ hyp₃m hyp₂p hyp₂m hyp₁p
  have hv13 : (fun i ↦ akpBilinearShiftV p₁ p₃ (modes i)) =
      fun i ↦ akpBilinearShiftU p₃ p₁ (modes i) := by
    funext i; exact akpBilinearShiftV_eq_swap p₁ p₃ (modes i)
  have hv12 : (fun i ↦ akpBilinearShiftV p₁ p₂ (modes i)) =
      fun i ↦ akpBilinearShiftU p₂ p₁ (modes i) := by
    funext i; exact akpBilinearShiftV_eq_swap p₁ p₂ (modes i)
  have hv23 : (fun i ↦ akpBilinearShiftV p₂ p₃ (modes i)) =
      fun i ↦ akpBilinearShiftU p₃ p₂ (modes i) := by
    funext i; exact akpBilinearShiftV_eq_swap p₂ p₃ (modes i)
  have hE : cayleyE p₂ p₁ * cayleyE p₃ p₂ = cayleyE p₂ p₃ * cayleyE p₁ p₂ := by
    rw [cayleyE_swap p₁ p₂, cayleyE_swap p₂ p₃]; ring
  rw [hv13, hv12, hv23, ← hE, add_comm p₁ p₃, add_comm p₁ p₂, add_comm p₂ p₃,
    mul_comm (p₂ + p₁) (p₃ + p₂),
    mul_right_comm (2 * p₂ * (p₃ + p₁) / ((p₃ + p₂) * (p₂ + p₁)))]
  exact hu

end BilinearIdentities

end Papers.arxiv_2303_17726
