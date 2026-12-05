module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ji, "A note on regular polyhedra over
   finite fields", arXiv:2304.03345v1 (2023-04-06), https://arxiv.org/abs/2304.03345v1. Original
   paper copyright (c) 2023 Caleb Ji, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Modular
public import Papers.arxiv_2304_03345.Cartographic
public import Papers.arxiv_2304_03345.UniversalPolyhedron
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

/-!
# Genus-1 Regular Polyhedra, Modulo-$n$ Square-Grid Reductions, and Elliptic Curves

Following Section 3.2 of Caleb Ji, *A note on regular polyhedra over finite fields*
(`arXiv:2304.03345v1`), this module formalizes under standard Lean axioms the integral linear
realization of the infinite square-grid polyhedron group $G_{4, 4}$ in $\mathrm{GL}_3(\mathbb{Z})$,
its sharp modulo-$n$ congruence kernel and torus-grid reduction for all $n \ge 3$, the associated
complex elliptic curves and period lattices at $j = 1728$ ($G_{4, 4}$) and $j = 0$ ($G_{6, 3}$), a
tilted index-$8$ checkerboard quotient of $G_{4, 4}$ not of the form $4k^2$, and the arbitrary
finite-order divisibility property of $\mathrm{GL}_3(\mathbb{F}_q)$.

## Main declarations

* `Papers.arxiv_2304_03345.shiftRightMat`, `Papers.arxiv_2304_03345.shiftUpMat`,
  `Papers.arxiv_2304_03345.gridTransMat`, `Papers.arxiv_2304_03345.gridTrans`: nilpotent
  horizontal and vertical shift matrices $R, U \in M_3(\mathbb{Z})$ satisfying
  $R^2 = U^2 = R U = U R = 0$, unipotent translation matrices $I_3 + a R + b U$, and the injective
  lattice homomorphism $(\mathbb{Z} \times \mathbb{Z}) \hookrightarrow \mathrm{GL}_3(\mathbb{Z})$.
* `Papers.arxiv_2304_03345.squareFlagCoord`, `Papers.arxiv_2304_03345.squareFlagShift`,
  `Papers.arxiv_2304_03345.squareFlagCoord_mul_gridTransMat`: planar rational flag coordinates
  $V = (1, 0)$, $E = (1/2, 0)$, $F = (1/2, 1/2)$ and their exact affine translation law under
  $I_3 + a R + b U$.
* `Papers.arxiv_2304_03345.polyhedronGroupG44Int_realCosTheta_realCosGamma`,
  `Papers.arxiv_2304_03345.polyhedronGroupG44IntEquivWallpaper`,
  `Papers.arxiv_2304_03345.polyhedronGroupG44IntEquiv`: verification of
  $(\cos\theta, \cos\gamma) = (0, -1)$ for $(4, 4)$ and explicit group isomorphisms
  $(\mathbb{Z} \times \mathbb{Z}) \rtimes (\mathbb{Z}/4\mathbb{Z}) \simeq^*
  \mathrm{polyhedronGroup}\,\mathbb{Z}\,0\,(-1)$ and
  $G_{4, 4} \simeq^* \mathrm{polyhedronGroup}\,\mathbb{Z}\,0\,(-1)$.
* `Papers.arxiv_2304_03345.gridSideLength`,
  `Papers.arxiv_2304_03345.polyhedronGroupG44ZMod_congruence_ker_iff`,
  `Papers.arxiv_2304_03345.polyhedronGroupG44ZModEquiv`,
  `Papers.arxiv_2304_03345.polyhedronGroupG44ZModEvenEquiv`,
  `Papers.arxiv_2304_03345.polyhedronGroupG44ZModOddEquiv`: modulo-$n$ square-grid side length
  ($n/2$ for $n$ even, $n$ for $n$ odd), exact congruence kernel characterization for all $n \ge 3$,
  isomorphism $\mathrm{polyhedronGroup}\,(\mathbb{Z}/n\mathbb{Z})\,0\,(-1) \simeq^*
  \mathrm{SquareGridGroup}(\mathrm{gridSideLength}\,n)$, even/odd cardinalities $n^2$ and $4n^2$,
  exact generator orders $(4, 2, 4)$, and genus-$1$ regular-map realization.
* `Papers.arxiv_2304_03345.squareGridEllipticCurve`,
  `Papers.arxiv_2304_03345.gaussianPeriodLattice`,
  `Papers.arxiv_2304_03345.triangularEllipticCurve`,
  `Papers.arxiv_2304_03345.triangularPeriodLattice`,
  `Papers.arxiv_2304_03345.triangularModuliPoint`: elliptic curves $y^2 = x^3 + x$ ($j = 1728$,
  pointed automorphism group $\mathbb{Z}/4\mathbb{Z}$) and $y^2 = x^3 + 1$ ($j = 0$, pointed
  automorphism group $\mathbb{Z}/6\mathbb{Z}$), Gaussian and Eisenstein period lattices
  $\langle 1, i \rangle$ and $\langle 1, e^{i\pi/3} \rangle = \langle 1, \rho \rangle$, rotational
  invariance, and complex modular $j$-values $j(i) = 1728$ and $j(e^{i\pi/3}) = 0$.
* `Papers.arxiv_2304_03345.polyhedronGroupG44ZModPrime_card`,
  `Papers.arxiv_2304_03345.checkerboardNormalSubgroup`,
  `Papers.arxiv_2304_03345.exists_checkerboard_tilted_quotient`,
  `Papers.arxiv_2304_03345.exists_gl3_card_dvd`: odd-prime specialization order $4p^2$, explicit
  index-$8$ normal checkerboard subgroup of $G_{4, 4}$, and divisibility of
  $|\mathrm{GL}_3(\mathbb{F}_{p^k})|$ by any positive integer $m$.

## Source correspondence

* Section 3.2, integral matrix realization of $G_{4, 4}$ (lines 458–507):
  `polyhedronGroupG44Int_realCosTheta_realCosGamma`, `shiftRightMat`, `shiftUpMat`,
  `shiftRightMat_mul_shiftRightMat`, `shiftUpMat_mul_shiftUpMat`, `shiftRightMat_mul_shiftUpMat`,
  `shiftUpMat_mul_shiftRightMat`, `gridTransMat`, `gridTrans`, `gridTrans_injective`,
  `gridTrans_one_zero`, `gridTrans_zero_one`, `gridTrans_rotV_decomp`, `gridTrans_conj_rotF`,
  `squareFlagCoord`, `squareFlagShift`, `squareFlagCoord_mul_gridTransMat`,
  `polyhedronGroupG44IntEquivWallpaper`, `polyhedronGroupG44IntEquiv`.
* Section 3.2, Proposition 3.2 for $n \ge 3$ (lines 454–509):
  `gridSideLength`, `gridSideLength_of_even`, `gridSideLength_of_odd`, `gridSideLength_pos`,
  `polyhedronGroupG44ZMod_congruence_ker_iff`, `polyhedronGroupG44ZModEquiv`,
  `polyhedronGroupG44ZModEvenEquiv`, `polyhedronGroupG44ZModEven_card`,
  `polyhedronGroupG44ZModOddEquiv`, `polyhedronGroupG44ZModOdd_card`,
  `polyhedronGroupG44ZMod_orderOf_rotV`, `polyhedronGroupG44ZMod_orderOf_rotE`,
  `polyhedronGroupG44ZMod_orderOf_rotF`, `polyhedronGroupG44ZMod_genus_squareGridRegularMap`,
  `polyhedronGroupG44ZModMonodromyEquiv`.
* Section 3.2, elliptic curves and complex period lattices for $G_{4, 4}$ and $G_{6, 3}$
  (lines 455–456, 510, 519): `squareGridEllipticCurve`, `squareGridEllipticCurve_equation_iff`,
  `squareGridEllipticCurve_isElliptic`, `squareGridEllipticCurve_j`,
  `squareGridEllipticCurveAutEquiv`, `gaussianPeriodLattice`, `gaussianPeriodLattice_mul_I_mem`,
  `gaussianPeriodLattice_modular_j`, `triangularEllipticCurve_realCosTheta_realCosGamma`,
  `triangularEllipticCurve`, `triangularEllipticCurve_isElliptic`, `triangularEllipticCurve_j`,
  `triangularEllipticCurveAutEquiv`, `triangularPeriodLattice`,
  `triangularPeriodLattice_mul_exp_mem`, `triangularPeriodLattice_eq_span_one_rho`,
  `triangularModuliPoint`, `triangularModuliPoint_modular_j`.
* Section 3.2, Remark 3.3 (lines 513–517): `polyhedronGroupG44ZModPrime_card`,
  `checkerboardLatticeSubgroup`, `checkerboardQuotientHom`, `checkerboardNormalSubgroup`,
  `exists_checkerboard_tilted_quotient`, `exists_gl3_card_dvd`.

## Formalization Notes

* In Section 3.2, Proposition 3.2 (`arXiv:2304.03345v1`, lines 454–456), the hypothesis $n \ge 2$
  must be $n \ge 3$: at $n = 2$, $\rho_f^2 \equiv I_3 \pmod{2}$, so the reduced group in
  $\mathrm{GL}_3(\mathbb{Z}/2\mathbb{Z})$ has cardinality $2$ rather than $2^2 = 4$ and defines a
  degenerate genus-$0$ map rather than a $1 \times 1$ square-grid torus map (the $n = 2$
  counterexample is formalized in `Papers.arxiv_2304_03345.Errata`; the sharp theorem for all
  $n \ge 3$ is proved here as `polyhedronGroupG44ZModEquiv`).
-/

public section

namespace Papers.arxiv_2304_03345

/-! ### 1. Integral Matrix Realization of $G_{4, 4}$ in $\mathrm{GL}_3(\mathbb{Z})$ -/

section IntegralSquareGridRealization

/-- For the Euclidean square tiling $(p, q) = (4, 4)$, the face-angle and dihedral-angle cosines
over $\mathbb{R}$ equal $(0, -1)$. -/
theorem polyhedronGroupG44Int_realCosTheta_realCosGamma :
    (realCosTheta 4, realCosGamma 4 4) = (0, -1) := by
  ext
  · rw [realCosTheta_def]
    have hang : (((4 : ℕ) : ℝ) - 2) * Real.pi / (4 : ℕ) = Real.pi / 2 := by push_cast; ring
    rw [hang, Real.cos_pi_div_two]
  · rw [realCosGamma_def]; push_cast
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hne : (Real.sqrt 2 / 2) ^ 2 ≠ 0 := by positivity
    rw [mul_div_assoc, div_self hne]; norm_num

private def shiftRightEntry : Fin 3 → Fin 3 → ℤ
  | 0, _ => -2 | 1, _ => 2 | 2, _ => 0

private def shiftUpEntry : Fin 3 → Fin 3 → ℤ
  | 0, _ => 0 | 1, _ => -2 | 2, _ => 2

/-- Nilpotent horizontal shift matrix $R \in M_3(\mathbb{Z})$ with rows $[-2, -2, -2]$,
$[2, 2, 2]$, and $[0, 0, 0]$. -/
def shiftRightMat : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of shiftRightEntry
/-- Entrywise defining formula for `shiftRightMat`. -/
theorem shiftRightMat_def (i j : Fin 3) :
    shiftRightMat i j = match i with | 0 => -2 | 1 => 2 | 2 => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Nilpotent vertical shift matrix $U \in M_3(\mathbb{Z})$ with rows $[0, 0, 0]$,
$[-2, -2, -2]$, and $[2, 2, 2]$. -/
def shiftUpMat : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of shiftUpEntry
/-- Entrywise defining formula for `shiftUpMat`. -/
theorem shiftUpMat_def (i j : Fin 3) :
    shiftUpMat i j = match i with | 0 => 0 | 1 => -2 | 2 => 2 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Row `0` entries of `shiftRightMat` equal `-2`. -/
@[simp, grind =] theorem shiftRightMat_zero (j : Fin 3) : shiftRightMat 0 j = -2 := (rfl)
/-- Row `1` entries of `shiftRightMat` equal `2`. -/
@[simp, grind =] theorem shiftRightMat_one (j : Fin 3) : shiftRightMat 1 j = 2 := (rfl)
/-- Row `2` entries of `shiftRightMat` equal `0`. -/
@[simp, grind =] theorem shiftRightMat_two (j : Fin 3) : shiftRightMat 2 j = 0 := (rfl)
/-- Row `0` entries of `shiftUpMat` equal `0`. -/
@[simp, grind =] theorem shiftUpMat_zero (j : Fin 3) : shiftUpMat 0 j = 0 := (rfl)
/-- Row `1` entries of `shiftUpMat` equal `-2`. -/
@[simp, grind =] theorem shiftUpMat_one (j : Fin 3) : shiftUpMat 1 j = -2 := (rfl)
/-- Row `2` entries of `shiftUpMat` equal `2`. -/
@[simp, grind =] theorem shiftUpMat_two (j : Fin 3) : shiftUpMat 2 j = 2 := (rfl)

/-- Nilpotency relation $R^2 = 0$ for `shiftRightMat`. -/
@[simp, grind =] theorem shiftRightMat_mul_shiftRightMat : shiftRightMat * shiftRightMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Nilpotency relation $U^2 = 0$ for `shiftUpMat`. -/
@[simp, grind =] theorem shiftUpMat_mul_shiftUpMat : shiftUpMat * shiftUpMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Mutual annihilation $R U = 0$ between `shiftRightMat` and `shiftUpMat`. -/
@[simp, grind =] theorem shiftRightMat_mul_shiftUpMat : shiftRightMat * shiftUpMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Mutual annihilation $U R = 0$ between `shiftUpMat` and `shiftRightMat`. -/
@[simp, grind =] theorem shiftUpMat_mul_shiftRightMat : shiftUpMat * shiftRightMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Unipotent `3 × 3` integer matrix $I_3 + a R + b U$ representing lattice translation by
$(a, b) \in \mathbb{Z}^2$. -/
def gridTransMat (a b : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := 1 + a • shiftRightMat + b • shiftUpMat
/-- Defining formula for `gridTransMat`. -/
theorem gridTransMat_def (a b : ℤ) :
    gridTransMat a b = 1 + a • shiftRightMat + b • shiftUpMat := (rfl)
/-- Entrywise expansion of `gridTransMat a b`. -/
theorem gridTransMat_apply (a b : ℤ) (i j : Fin 3) :
    gridTransMat a b i j =
      (1 : Matrix (Fin 3) (Fin 3) ℤ) i j + a * shiftRightMat i j + b * shiftUpMat i j := by
  simp only [gridTransMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
/-- At $(0, 0)$, `gridTransMat 0 0` is the `3 × 3` identity matrix. -/
@[simp, grind =] theorem gridTransMat_zero_zero : gridTransMat 0 0 = 1 := by simp [gridTransMat]

/-- Additivity of `gridTransMat` under matrix multiplication:
$(I_3 + a_1 R + b_1 U)(I_3 + a_2 R + b_2 U) = I_3 + (a_1 + a_2) R + (b_1 + b_2) U$. -/
@[simp, grind =] theorem gridTransMat_mul (a₁ b₁ a₂ b₂ : ℤ) :
    gridTransMat a₁ b₁ * gridTransMat a₂ b₂ = gridTransMat (a₁ + a₂) (b₁ + b₂) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp only [gridTransMat_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring

private def gridTransUnit (a b : ℤ) : Matrix.GeneralLinearGroup (Fin 3) ℤ where
  val := gridTransMat a b
  inv := gridTransMat (-a) (-b)
  val_inv := by rw [gridTransMat_mul, add_neg_cancel, add_neg_cancel, gridTransMat_zero_zero]
  inv_val := by rw [gridTransMat_mul, neg_add_cancel, neg_add_cancel, gridTransMat_zero_zero]

/-- Multiplicative lattice translation homomorphism
$\mathrm{Multiplicative}(\mathbb{Z} \times \mathbb{Z}) \to \mathrm{GL}_3(\mathbb{Z})$ sending
$(a, b) \mapsto I_3 + a R + b U$. -/
def gridTrans : Multiplicative (ℤ × ℤ) →* Matrix.GeneralLinearGroup (Fin 3) ℤ where
  toFun m := gridTransUnit (Multiplicative.toAdd m).1 (Multiplicative.toAdd m).2
  map_one' := Units.ext gridTransMat_zero_zero
  map_mul' _ _ := Units.ext (gridTransMat_mul _ _ _ _).symm

/-- Defining formula for `gridTrans` on `Multiplicative.ofAdd (a, b)` upon coercion to matrices. -/
theorem gridTrans_def (a b : ℤ) :
    (gridTrans (Multiplicative.ofAdd (a, b)) : Matrix (Fin 3) (Fin 3) ℤ) = gridTransMat a b :=
  (rfl)
/-- Matrix coercion of `gridTrans (Multiplicative.ofAdd (a, b))` equals `gridTransMat a b`. -/
@[simp, grind =] theorem gridTrans_val_ofAdd (a b : ℤ) :
    (gridTrans (Multiplicative.ofAdd (a, b)) : Matrix (Fin 3) (Fin 3) ℤ) = gridTransMat a b :=
  (rfl)

/-- The integral translation representation `gridTrans` is injective. -/
theorem gridTrans_injective : Function.Injective gridTrans := by
  intro m₁ m₂ h
  have h01 := (Matrix.GeneralLinearGroup.ext_iff _ _).mp h 0 1
  have h20 := (Matrix.GeneralLinearGroup.ext_iff _ _).mp h 2 0
  change gridTransMat (Multiplicative.toAdd m₁).1 (Multiplicative.toAdd m₁).2 0 1 =
    gridTransMat (Multiplicative.toAdd m₂).1 (Multiplicative.toAdd m₂).2 0 1 at h01
  change gridTransMat (Multiplicative.toAdd m₁).1 (Multiplicative.toAdd m₁).2 2 0 =
    gridTransMat (Multiplicative.toAdd m₂).1 (Multiplicative.toAdd m₂).2 2 0 at h20
  simp only [gridTransMat_apply, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
    shiftRightMat_zero, shiftUpMat_zero, shiftRightMat_two, shiftUpMat_two] at h01 h20
  exact Multiplicative.toAdd.injective (Prod.ext (by omega) (by omega))

/-- Horizontal unit translation in $\mathrm{GL}_3(\mathbb{Z})$ equals $\rho_f \rho_v^3$. -/
theorem gridTrans_one_zero :
    gridTrans (Multiplicative.ofAdd (1, 0)) = rotF ℤ 0 * rotV ℤ 0 (-1) ^ 3 := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gridTransMat_apply, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- Vertical unit translation in $\mathrm{GL}_3(\mathbb{Z})$ equals $\rho_f^3 \rho_v$. -/
theorem gridTrans_zero_one :
    gridTrans (Multiplicative.ofAdd (0, 1)) = rotF ℤ 0 ^ 3 * rotV ℤ 0 (-1) := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gridTransMat_apply, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- Decomposition of $\rho_v$ as $(I_3 - R) \rho_f$ in $\mathrm{GL}_3(\mathbb{Z})$. -/
theorem gridTrans_rotV_decomp :
    rotV ℤ 0 (-1) = gridTrans (Multiplicative.ofAdd (-1, 0)) * rotF ℤ 0 := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gridTransMat_apply, Matrix.mul_apply, Fin.sum_univ_three]

private theorem polyhedronGroupG44Int_rotF_pow_four : rotF ℤ 0 ^ 4 = 1 := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

private theorem polyhedronGroupG44Int_rotV_pow_four : rotV ℤ 0 (-1) ^ 4 = 1 := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

private theorem shiftRightMat_mul_rotFMat : shiftRightMat * rotFMat ℤ 0 = shiftRightMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem shiftUpMat_mul_rotFMat : shiftUpMat * rotFMat ℤ 0 = shiftUpMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem shiftRightMat_mul_rotFMat_pow (k : ℕ) :
    shiftRightMat * rotFMat ℤ 0 ^ k = shiftRightMat := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, shiftRightMat_mul_rotFMat]

private theorem shiftUpMat_mul_rotFMat_pow (k : ℕ) :
    shiftUpMat * rotFMat ℤ 0 ^ k = shiftUpMat := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, shiftUpMat_mul_rotFMat]

/-- Right multiplication of `gridTransMat a b` by any power of `rotFMat ℤ 0` is additive:
$(I_3 + a R + b U) \rho_f^k = \rho_f^k + a R + b U$. -/
theorem gridTransMat_mul_rotFMat_pow (a b : ℤ) (k : ℕ) :
    gridTransMat a b * rotFMat ℤ 0 ^ k =
      rotFMat ℤ 0 ^ k + a • shiftRightMat + b • shiftUpMat := by
  rw [gridTransMat_def, add_mul, add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
    shiftRightMat_mul_rotFMat_pow, shiftUpMat_mul_rotFMat_pow]

private theorem val_rotF_int_pow (k : ℕ) :
    ((rotF ℤ 0 ^ k : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      rotFMat ℤ 0 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Units.val_mul, ih, val_rotF, pow_succ]

private theorem val_gridTrans_mul_rotF_pow (a b : ℤ) (k : ℕ) :
    ((gridTrans (Multiplicative.ofAdd (a, b)) * rotF ℤ 0 ^ k :
      Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      rotFMat ℤ 0 ^ k + a • shiftRightMat + b • shiftUpMat := by
  rw [Units.val_mul, gridTrans_val_ofAdd, val_rotF_int_pow, gridTransMat_mul_rotFMat_pow]

/-- Conjugating `gridTrans (a, b)` by `rotF ℤ 0` rotates the translation vector by $90^\circ$ to
`(-b, a)`. -/
theorem gridTrans_conj_rotF (a b : ℤ) :
    rotF ℤ 0 * gridTrans (Multiplicative.ofAdd (a, b)) * (rotF ℤ 0)⁻¹ =
      gridTrans (Multiplicative.ofAdd (-b, a)) := by
  have hinv : (rotF ℤ 0)⁻¹ = rotF ℤ 0 ^ 3 :=
    (eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using polyhedronGroupG44Int_rotF_pow_four)).symm
  rw [hinv]
  have hmat :
      ((rotF ℤ 0 * gridTrans (Multiplicative.ofAdd (a, b)) * rotF ℤ 0 ^ 3 :
        Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
        gridTransMat (-b) a := by
    rw [Units.val_mul, Units.val_mul, val_rotF, gridTrans_val_ofAdd, val_rotF_int_pow]
    ext i j
    simp only [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three,
      gridTransMat_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  exact Units.ext hmat

private def squareFlagEntry : Fin 2 → Fin 3 → ℚ
  | 0, 0 => 1 | 0, 1 => 1 / 2 | 0, 2 => 1 / 2
  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 / 2

/-- Planar rational coordinate matrix of the base unit-square flag with columns
$V = (1, 0)$, $E = (1/2, 0)$, and $F = (1/2, 1/2)$. -/
def squareFlagCoord : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of squareFlagEntry
/-- Entrywise defining formula for `squareFlagCoord`. -/
theorem squareFlagCoord_def (i : Fin 2) (j : Fin 3) :
    squareFlagCoord i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1 / 2 | 0, 2 => 1 / 2
      | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 / 2 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Uniform planar shift matrix adding `(dx, dy)` to all three flag columns `(V, E, F)`. -/
def squareFlagShift (dx dy : ℚ) : Matrix (Fin 2) (Fin 3) ℚ :=
  Matrix.of fun i _ ↦ match i with | 0 => dx | 1 => dy
/-- Entrywise defining formula for `squareFlagShift`. -/
theorem squareFlagShift_def (dx dy : ℚ) (i : Fin 2) (j : Fin 3) :
    squareFlagShift dx dy i j = match i with | 0 => dx | 1 => dy := by
  fin_cases i <;> rfl

/-- Exact affine shift action of `gridTransMat a b` on the planar flag coordinates `(V, E, F)`:
right multiplication by $I_3 + a R + b U$ translates all three flag points by $(-a, b)$. -/
theorem squareFlagCoord_mul_gridTransMat (a b : ℤ) :
    squareFlagCoord * (gridTransMat a b).map (Int.castRingHom ℚ) =
      squareFlagCoord + squareFlagShift (-a) b := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, squareFlagShift_def]
  simp only [Matrix.map_apply, gridTransMat_apply, Int.coe_castRingHom]
  fin_cases i <;> fin_cases j <;>
    simp [squareFlagCoord, squareFlagEntry, Matrix.one_apply] <;> ring

/-- Right multiplication by $(I_3 + R)^{-1} = I_3 - R$ shifts the base square flag one unit to the
right (`(+1, 0)`), while $I_3 + R$ shifts it by `(-1, 0)`. -/
theorem squareFlagCoord_mul_shiftRight (a : ℤ) :
    squareFlagCoord * (gridTransMat (-1) 0).map (Int.castRingHom ℚ) =
        squareFlagCoord + squareFlagShift 1 0 ∧
      squareFlagCoord * (gridTransMat a 0).map (Int.castRingHom ℚ) =
        squareFlagCoord + squareFlagShift (-a) 0 :=
  ⟨by simpa using squareFlagCoord_mul_gridTransMat (-1) 0,
    by simpa using squareFlagCoord_mul_gridTransMat a 0⟩

/-- Right multiplication by $I_3 + U$ shifts the base square flag one unit upward (`(0, +1)`). -/
theorem squareFlagCoord_mul_shiftUp :
    squareFlagCoord * (gridTransMat 0 1).map (Int.castRingHom ℚ) =
      squareFlagCoord + squareFlagShift 0 1 := by
  simpa using squareFlagCoord_mul_gridTransMat 0 1

private def polyhedronGroupG44IntRotFZModHom :
    Multiplicative (ZMod 4) →* Matrix.GeneralLinearGroup (Fin 3) ℤ where
  toFun r := rotF ℤ 0 ^ (Multiplicative.toAdd r).val
  map_one' := by simp
  map_mul' r₁ r₂ := by
    have hmod : ∀ m : ℕ, rotF ℤ 0 ^ (m % 4) = rotF ℤ 0 ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul,
        polyhedronGroupG44Int_rotF_pow_four, one_pow, one_mul]
    change rotF ℤ 0 ^ (Multiplicative.toAdd r₁ + Multiplicative.toAdd r₂).val = _
    rw [ZMod.val_add, hmod, pow_add]

private theorem gridTrans_conj_rotF_pow (k : ℕ) (p : ℤ × ℤ) :
    rotF ℤ 0 ^ k * gridTrans (Multiplicative.ofAdd p) * (rotF ℤ 0 ^ k)⁻¹ =
      gridTrans (Multiplicative.ofAdd ((k • TauCeti.TriangleGroup.latticeRot4) p)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      rotF ℤ 0 ^ (k + 1) * gridTrans (Multiplicative.ofAdd p) * (rotF ℤ 0 ^ (k + 1))⁻¹
          = rotF ℤ 0 *
              (rotF ℤ 0 ^ k * gridTrans (Multiplicative.ofAdd p) * (rotF ℤ 0 ^ k)⁻¹) *
              (rotF ℤ 0)⁻¹ := by rw [pow_succ']; group
      _ = rotF ℤ 0 *
            gridTrans (Multiplicative.ofAdd ((k • TauCeti.TriangleGroup.latticeRot4) p)) *
            (rotF ℤ 0)⁻¹ := by rw [ih]
      _ = gridTrans (Multiplicative.ofAdd (((k + 1) • TauCeti.TriangleGroup.latticeRot4) p)) := by
        rw [succ_nsmul', AddAut.add_apply, TauCeti.TriangleGroup.latticeRot4_apply,
          gridTrans_conj_rotF]

/-- Group homomorphism from the planar wallpaper group
$(\mathbb{Z} \times \mathbb{Z}) \rtimes (\mathbb{Z}/4\mathbb{Z})$ into $\mathrm{GL}_3(\mathbb{Z})$
sending $((a, b), r) \mapsto (I_3 + a R + b U) \rho_f^r$. -/
def polyhedronGroupG44IntWallpaperToGL :
    Multiplicative (ℤ × ℤ) ⋊[TauCeti.TriangleGroup.wallpaperAct4] Multiplicative (ZMod 4) →*
      Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  SemidirectProduct.lift gridTrans polyhedronGroupG44IntRotFZModHom fun r ↦ by
    refine DFunLike.ext _ _ fun m ↦ ?_
    change gridTrans (TauCeti.TriangleGroup.wallpaperAct4 r
      (Multiplicative.ofAdd (Multiplicative.toAdd m))) =
      rotF ℤ 0 ^ (Multiplicative.toAdd r).val *
        gridTrans (Multiplicative.ofAdd (Multiplicative.toAdd m)) *
        (rotF ℤ 0 ^ (Multiplicative.toAdd r).val)⁻¹
    rw [TauCeti.TriangleGroup.wallpaperAct4_apply, gridTrans_conj_rotF_pow]

/-- Defining evaluation of `polyhedronGroupG44IntWallpaperToGL` on semidirect elements. -/
theorem polyhedronGroupG44IntWallpaperToGL_def (a b : ℤ) (r : Multiplicative (ZMod 4)) :
    polyhedronGroupG44IntWallpaperToGL ⟨Multiplicative.ofAdd (a, b), r⟩ =
      gridTrans (Multiplicative.ofAdd (a, b)) * rotF ℤ 0 ^ (Multiplicative.toAdd r).val := by
  dsimp [polyhedronGroupG44IntWallpaperToGL]
  rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul, SemidirectProduct.lift_inl,
    SemidirectProduct.lift_inr]; rfl

private theorem polyhedronGroupG44IntWallpaperToGL_injective :
    Function.Injective polyhedronGroupG44IntWallpaperToGL := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  rintro ⟨m, r⟩ hker
  rw [MonoidHom.mem_ker] at hker
  set a := (Multiplicative.toAdd m).1; set b := (Multiplicative.toAdd m).2
  obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective r
  have hm : m = Multiplicative.ofAdd (a, b) := (ofAdd_toAdd m).symm
  rw [hm, polyhedronGroupG44IntWallpaperToGL_def, toAdd_ofAdd] at hker
  have hmat : rotFMat ℤ 0 ^ s.val + a • shiftRightMat + b • shiftUpMat = 1 := by
    rw [← val_gridTrans_mul_rotF_pow, hker, Units.val_one]
  fin_cases s
  · have h01 := congrFun (congrFun hmat 0) 1
    have h20 := congrFun (congrFun hmat 2) 0
    change (rotFMat ℤ 0 ^ 0 + a • shiftRightMat + b • shiftUpMat) 0 1 = 0 at h01
    change (rotFMat ℤ 0 ^ 0 + a • shiftRightMat + b • shiftUpMat) 2 0 = 0 at h20
    simp only [pow_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
      shiftRightMat_zero, shiftUpMat_zero, shiftRightMat_two, shiftUpMat_two] at h01 h20
    exact SemidirectProduct.ext
      (hm.trans (by simp [show a = 0 by omega, show b = 0 by omega])) rfl
  · exfalso
    have h01 := congrFun (congrFun hmat 0) 1; have h02 := congrFun (congrFun hmat 0) 2
    change (rotFMat ℤ 0 ^ 1 + a • shiftRightMat + b • shiftUpMat) 0 1 = 0 at h01
    change (rotFMat ℤ 0 ^ 1 + a • shiftRightMat + b • shiftUpMat) 0 2 = 0 at h02
    simp only [pow_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      rotFMat_zero_one, rotFMat_zero_two, shiftRightMat_zero, shiftUpMat_zero] at h01 h02; omega
  · exfalso
    have h00 := congrFun (congrFun hmat 0) 0; have h01 := congrFun (congrFun hmat 0) 1
    change (rotFMat ℤ 0 ^ 2 + a • shiftRightMat + b • shiftUpMat) 0 0 = 1 at h00
    change (rotFMat ℤ 0 ^ 2 + a • shiftRightMat + b • shiftUpMat) 0 1 = 0 at h01
    simp only [sq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_three, rotFMat_zero_zero, rotFMat_zero_one, rotFMat_one_zero,
      rotFMat_one_one, rotFMat_zero_two, rotFMat_two_zero, rotFMat_two_one,
      shiftRightMat_zero, shiftUpMat_zero] at h00 h01; omega
  · exfalso
    have h01 := congrFun (congrFun hmat 0) 1; have h02 := congrFun (congrFun hmat 0) 2
    change (rotFMat ℤ 0 ^ 3 + a • shiftRightMat + b • shiftUpMat) 0 1 = 0 at h01
    change (rotFMat ℤ 0 ^ 3 + a • shiftRightMat + b • shiftUpMat) 0 2 = 0 at h02
    have hf3_01 : (rotFMat ℤ 0 ^ 3) 0 1 = 1 := by
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    have hf3_02 : (rotFMat ℤ 0 ^ 3) 0 2 = 0 := by
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hf3_01, hf3_02,
      shiftRightMat_zero, shiftUpMat_zero] at h01 h02; omega

private theorem polyhedronGroupG44Int_range_wallpaperToGL :
    polyhedronGroupG44IntWallpaperToGL.range = polyhedronGroup ℤ 0 (-1) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨m, r⟩, rfl⟩
    set a := (Multiplicative.toAdd m).1; set b := (Multiplicative.toAdd m).2
    have hm : m = Multiplicative.ofAdd (1, 0) ^ a * Multiplicative.ofAdd (0, 1) ^ b := by
      apply Multiplicative.toAdd.injective; ext <;> simp [a, b]
    have h10 : gridTrans (Multiplicative.ofAdd (1, 0)) ∈ polyhedronGroup ℤ 0 (-1) := by
      rw [gridTrans_one_zero]
      exact mul_mem (rotF_mem_polyhedronGroup ℤ 0 (-1))
        (pow_mem (rotV_mem_polyhedronGroup ℤ 0 (-1)) 3)
    have h01 : gridTrans (Multiplicative.ofAdd (0, 1)) ∈ polyhedronGroup ℤ 0 (-1) := by
      rw [gridTrans_zero_one]
      exact mul_mem (pow_mem (rotF_mem_polyhedronGroup ℤ 0 (-1)) 3)
        (rotV_mem_polyhedronGroup ℤ 0 (-1))
    have hgt : gridTrans m ∈ polyhedronGroup ℤ 0 (-1) := by
      rw [hm, map_mul, map_zpow, map_zpow]; exact mul_mem (zpow_mem h10 a) (zpow_mem h01 b)
    have hm' : m = Multiplicative.ofAdd (a, b) := (ofAdd_toAdd m).symm
    rw [hm', polyhedronGroupG44IntWallpaperToGL_def, ← hm']
    exact mul_mem hgt (pow_mem (rotF_mem_polyhedronGroup ℤ 0 (-1)) _)
  · rw [polyhedronGroup_eq_closure_rotV_rotF, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · refine ⟨⟨Multiplicative.ofAdd (-1, 0), Multiplicative.ofAdd 1⟩, ?_⟩
      rw [polyhedronGroupG44IntWallpaperToGL_def]
      have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 4))).val = 1 := rfl
      rw [h1, pow_one, ← gridTrans_rotV_decomp]
    · refine ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd 1⟩, ?_⟩
      rw [polyhedronGroupG44IntWallpaperToGL_def]
      have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 4))).val = 1 := rfl
      have h0 : Multiplicative.ofAdd ((0, 0) : ℤ × ℤ) = 1 := rfl
      rw [h1, pow_one, h0, map_one, one_mul]

/-- Explicit group isomorphism identifying the crystallographic wallpaper group
$(\mathbb{Z} \times \mathbb{Z}) \rtimes (\mathbb{Z}/4\mathbb{Z})$ with the integral polyhedron
group `polyhedronGroup ℤ 0 (-1)` via $((a, b), r) \mapsto (I_3 + a R + b U) \rho_f^r$. -/
noncomputable def polyhedronGroupG44IntEquivWallpaper :
    Multiplicative (ℤ × ℤ) ⋊[TauCeti.TriangleGroup.wallpaperAct4] Multiplicative (ZMod 4) ≃*
      polyhedronGroup ℤ 0 (-1) :=
  (MonoidHom.ofInjective polyhedronGroupG44IntWallpaperToGL_injective).trans
    (MulEquiv.subgroupCongr polyhedronGroupG44Int_range_wallpaperToGL)

/-- Coercion to `GL(3, ℤ)` of `polyhedronGroupG44IntEquivWallpaper` applied to any wallpaper
element. -/
@[simp, grind =] theorem coe_polyhedronGroupG44IntEquivWallpaper_apply
    (w : Multiplicative (ℤ × ℤ) ⋊[TauCeti.TriangleGroup.wallpaperAct4] Multiplicative (ZMod 4)) :
    (polyhedronGroupG44IntEquivWallpaper w : Matrix.GeneralLinearGroup (Fin 3) ℤ) =
      polyhedronGroupG44IntWallpaperToGL w := (rfl)

/-- Defining formula for `polyhedronGroupG44IntEquivWallpaper` upon coercion to `GL(3, ℤ)`. -/
theorem polyhedronGroupG44IntEquivWallpaper_def (a b : ℤ) (r : Multiplicative (ZMod 4)) :
    (polyhedronGroupG44IntEquivWallpaper ⟨Multiplicative.ofAdd (a, b), r⟩ :
      Matrix.GeneralLinearGroup (Fin 3) ℤ) =
        gridTrans (Multiplicative.ofAdd (a, b)) * rotF ℤ 0 ^ (Multiplicative.toAdd r).val := by
  rw [coe_polyhedronGroupG44IntEquivWallpaper_apply, polyhedronGroupG44IntWallpaperToGL_def]

/-- Explicit group isomorphism $G_{4, 4} \simeq^* \mathrm{polyhedronGroup}\,\mathbb{Z}\,0\,(-1)$
establishing that $\rho_v$ and $\rho_f$ generate a faithful copy of $G_{4, 4}$ inside
$\mathrm{GL}_3(\mathbb{Z})$. -/
noncomputable def polyhedronGroupG44IntEquiv :
    RegularPolyhedronQuotient 4 4 ≃* polyhedronGroup ℤ 0 (-1) :=
  (((regularPolyhedronQuotientEquivTriangle 4 4).trans
    (TauCeti.TriangleGroup.swapXY 4 2 4)).trans
      TauCeti.TriangleGroup.equivWallpaper4).trans
    polyhedronGroupG44IntEquivWallpaper

/-- Defining composition formula for `polyhedronGroupG44IntEquiv`. -/
theorem polyhedronGroupG44IntEquiv_def :
    polyhedronGroupG44IntEquiv =
      (((regularPolyhedronQuotientEquivTriangle 4 4).trans
        (TauCeti.TriangleGroup.swapXY 4 2 4)).trans
          TauCeti.TriangleGroup.equivWallpaper4).trans
        polyhedronGroupG44IntEquivWallpaper := (rfl)

end IntegralSquareGridRealization

/-! ### 2. Modulo-$n$ Congruence Kernel and Torus Square-Grid Isomorphism ($n \ge 3$) -/

section ModuloNSquareGridReduction

/-- Side length of the square-grid torus quotient obtained by reducing $G_{4, 4}$ modulo $n$:
$n / 2$ when $n$ is even, and $n$ when $n$ is odd. -/
def gridSideLength (n : ℕ) : ℕ := if Even n then n / 2 else n
/-- Defining formula for `gridSideLength`. -/
theorem gridSideLength_def (n : ℕ) : gridSideLength n = if Even n then n / 2 else n := (rfl)
/-- For even $n$, `gridSideLength n` equals $n / 2$. -/
@[simp, grind =] theorem gridSideLength_of_even {n : ℕ} (heven : Even n) :
    gridSideLength n = n / 2 := ite_eq_left heven
/-- For odd $n$, `gridSideLength n` equals $n$. -/
@[simp, grind =] theorem gridSideLength_of_odd {n : ℕ} (hodd : Odd n) :
    gridSideLength n = n := ite_eq_right (Nat.not_even_iff_odd.mpr hodd)

/-- For every $n \ge 3$, `gridSideLength n` is strictly positive. -/
theorem gridSideLength_pos {n : ℕ} (hn : 3 ≤ n) : 0 < gridSideLength n := by
  rw [gridSideLength_def]; split_ifs with heven
  · obtain ⟨k, rfl⟩ := heven; omega
  · omega

private theorem two_ne_zero_zmod_of_three_le {n : ℕ} (hn : 3 ≤ n) : ((2 : ℕ) : ZMod n) ≠ 0 := by
  intro h2
  have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 n).mp h2)
  omega

private theorem one_ne_zero_zmod_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h1
  have hle := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h1))
  omega

private theorem two_mul_intCast_eq_zero_iff_gridSideLength_dvd (n : ℕ) (a : ℤ) :
    ((2 * a : ℤ) : ZMod n) = 0 ↔ (gridSideLength n : ℤ) ∣ a := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, gridSideLength_def]
  split_ifs with heven
  · have hn2 : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' heven.two_dvd).symm
    rw [hn2, mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)]
  · refine ⟨?_, fun h ↦ dvd_mul_of_dvd_right h 2⟩
    rintro ⟨c, hc⟩
    have hodd : n % 2 = 1 := Nat.not_even_iff.mp heven
    set m : ℤ := n / 2
    have hn_eq : (n : ℤ) = 2 * m + 1 := by omega
    exact ⟨a - m * c, by linear_combination -a * hn_eq - m * hc⟩

private theorem val_map_intCast_gl (n : ℕ) (u : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
    ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod n)) u :
      Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) : Matrix (Fin 3) (Fin 3) (ZMod n)) =
      (u : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom (ZMod n)) := by
  ext i j; simp [Matrix.GeneralLinearGroup.map_apply]

/-- Exact modulo-$n$ congruence kernel characterization: for all $n \ge 3$,
$(a, b) \in \mathbb{Z}^2$, and $r \in \mathbb{Z}/4\mathbb{Z}$, the element
$(I_3 + a R + b U) \rho_f^r \in \mathrm{GL}_3(\mathbb{Z})$ reduces to the identity in
$\mathrm{GL}_3(\mathbb{Z}/n\mathbb{Z})$ if and only if $r = 0$ and both $a$ and $b$ are divisible
by `gridSideLength n`. -/
theorem polyhedronGroupG44ZMod_congruence_ker_iff {n : ℕ} (hn : 3 ≤ n) (a b : ℤ)
    (r : Multiplicative (ZMod 4)) :
    Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod n))
        (gridTrans (Multiplicative.ofAdd (a, b)) * rotF ℤ 0 ^ (Multiplicative.toAdd r).val) = 1 ↔
      r = 1 ∧ (gridSideLength n : ℤ) ∣ a ∧ (gridSideLength n : ℤ) ∣ b := by
  have hiff :
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod n))
          (gridTrans (Multiplicative.ofAdd (a, b)) * rotF ℤ 0 ^ (Multiplicative.toAdd r).val) = 1 ↔
        (rotFMat ℤ 0 ^ (Multiplicative.toAdd r).val +
          a • shiftRightMat + b • shiftUpMat).map (Int.castRingHom (ZMod n)) = 1 := by
    rw [← Units.val_inj, val_map_intCast_gl, val_gridTrans_mul_rotF_pow, Units.val_one]
  rw [hiff]
  constructor
  · intro hmat
    obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective r
    rw [toAdd_ofAdd] at hmat
    fin_cases s
    · have h01 := congrFun (congrFun hmat 0) 1; have h20 := congrFun (congrFun hmat 2) 0
      change (((rotFMat ℤ 0 ^ 0 + a • shiftRightMat + b • shiftUpMat) 0 1 : ℤ) : ZMod n) = 0 at h01
      change (((rotFMat ℤ 0 ^ 0 + a • shiftRightMat + b • shiftUpMat) 2 0 : ℤ) : ZMod n) = 0 at h20
      simp only [pow_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
        Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
        shiftRightMat_zero, shiftUpMat_zero, shiftRightMat_two, shiftUpMat_two,
        zero_add, add_zero, mul_zero] at h01 h20
      have ha2 : ((2 * a : ℤ) : ZMod n) = 0 := by
        have hneg : ((-(2 * a) : ℤ) : ZMod n) = 0 := by
          simpa [show a * (-2 : ℤ) = -(2 * a) by ring] using h01
        rwa [Int.cast_neg, neg_eq_zero] at hneg
      have hb2 : ((2 * b : ℤ) : ZMod n) = 0 := by simpa [mul_comm] using h20
      exact ⟨rfl,
        (two_mul_intCast_eq_zero_iff_gridSideLength_dvd n a).mp ha2,
        (two_mul_intCast_eq_zero_iff_gridSideLength_dvd n b).mp hb2⟩
    · exfalso
      have h01 := congrFun (congrFun hmat 0) 1; have h02 := congrFun (congrFun hmat 0) 2
      change (((rotFMat ℤ 0 ^ 1 + a • shiftRightMat + b • shiftUpMat) 0 1 : ℤ) : ZMod n) = 0 at h01
      change (((rotFMat ℤ 0 ^ 1 + a • shiftRightMat + b • shiftUpMat) 0 2 : ℤ) : ZMod n) = 0 at h02
      simp only [pow_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        rotFMat_zero_one, rotFMat_zero_two, shiftRightMat_zero, shiftUpMat_zero,
        mul_zero, add_zero, zero_add, Int.cast_add, Int.cast_mul, Int.cast_neg,
        Int.cast_one, Int.cast_ofNat] at h01 h02
      exact one_ne_zero_zmod_of_three_le hn (by linear_combination h02 - h01)
    · exfalso
      have h00 := congrFun (congrFun hmat 0) 0; have h01 := congrFun (congrFun hmat 0) 1
      change (((rotFMat ℤ 0 ^ 2 + a • shiftRightMat + b • shiftUpMat) 0 0 : ℤ) : ZMod n) = 1 at h00
      change (((rotFMat ℤ 0 ^ 2 + a • shiftRightMat + b • shiftUpMat) 0 1 : ℤ) : ZMod n) = 0 at h01
      have hf2_00 : (rotFMat ℤ 0 ^ 2) 0 0 = -1 := by simp [sq, Matrix.mul_apply, Fin.sum_univ_three]
      have hf2_01 : (rotFMat ℤ 0 ^ 2) 0 1 = 0 := by simp [sq, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hf2_00, hf2_01,
        shiftRightMat_zero, shiftUpMat_zero, mul_zero, add_zero, zero_add,
        Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h00 h01
      have h2 : ((2 : ℕ) : ZMod n) = 0 := by change (2 : ZMod n) = 0; linear_combination h01 - h00
      exact two_ne_zero_zmod_of_three_le hn h2
    · exfalso
      have h01 := congrFun (congrFun hmat 0) 1; have h02 := congrFun (congrFun hmat 0) 2
      change (((rotFMat ℤ 0 ^ 3 + a • shiftRightMat + b • shiftUpMat) 0 1 : ℤ) : ZMod n) = 0 at h01
      change (((rotFMat ℤ 0 ^ 3 + a • shiftRightMat + b • shiftUpMat) 0 2 : ℤ) : ZMod n) = 0 at h02
      have hf3_01 : (rotFMat ℤ 0 ^ 3) 0 1 = 1 := by
        simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      have hf3_02 : (rotFMat ℤ 0 ^ 3) 0 2 = 0 := by
        simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hf3_01, hf3_02,
        shiftRightMat_zero, shiftUpMat_zero, mul_zero, add_zero, zero_add,
        Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h01 h02
      exact one_ne_zero_zmod_of_three_le hn (by linear_combination h01 - h02)
  · rintro ⟨rfl, ha, hb⟩
    have ha2 : (a : ZMod n) * 2 = 0 := by
      simpa [mul_comm] using (two_mul_intCast_eq_zero_iff_gridSideLength_dvd n a).mpr ha
    have hb2 : (b : ZMod n) * 2 = 0 := by
      simpa [mul_comm] using (two_mul_intCast_eq_zero_iff_gridSideLength_dvd n b).mpr hb
    have hval0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod 4))).val = 0 := rfl
    rw [hval0, pow_zero, ← gridTransMat_def]
    ext i j
    change ((gridTransMat a b i j : ℤ) : ZMod n) = (1 : Matrix (Fin 3) (Fin 3) (ZMod n)) i j
    rw [gridTransMat_apply]
    fin_cases i <;> fin_cases j <;> simp [ha2, hb2]

private theorem polyhedronGroup_zmod_cast_eq (n : ℕ) :
    polyhedronGroup (ZMod n)
        (Int.castRingHom (ZMod n) 0) (Int.castRingHom (ZMod n) (-1)) =
      polyhedronGroup (ZMod n) 0 (-1) := by simp

private noncomputable def wallpaperToPolyhedronZModHom (n : ℕ) :
    Multiplicative (ℤ × ℤ) ⋊[TauCeti.TriangleGroup.wallpaperAct4] Multiplicative (ZMod 4) →*
      polyhedronGroup (ZMod n) 0 (-1) :=
  (MulEquiv.subgroupCongr (polyhedronGroup_zmod_cast_eq n)).toMonoidHom.comp
    ((specializeHom (Int.castRingHom (ZMod n)) (0 : ℤ) (-1 : ℤ)).comp
      polyhedronGroupG44IntEquivWallpaper.toMonoidHom)

private theorem wallpaperToPolyhedronZModHom_surjective (n : ℕ) :
    Function.Surjective (wallpaperToPolyhedronZModHom n) :=
  (MulEquiv.subgroupCongr (polyhedronGroup_zmod_cast_eq n)).surjective.comp
    ((specializeHom_surjective (Int.castRingHom (ZMod n)) (0 : ℤ) (-1 : ℤ)).comp
      polyhedronGroupG44IntEquivWallpaper.surjective)

private theorem coe_wallpaperToPolyhedronZModHom_apply (n : ℕ)
    (w : Multiplicative (ℤ × ℤ) ⋊[TauCeti.TriangleGroup.wallpaperAct4] Multiplicative (ZMod 4)) :
    (wallpaperToPolyhedronZModHom n w : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod n))
        (polyhedronGroupG44IntWallpaperToGL w) := by
  dsimp [wallpaperToPolyhedronZModHom]
  rw [specializeHom_def, coe_polyhedronGroupG44IntEquivWallpaper_apply]

private def wallpaperToSquareGridHom (k : ℕ) :
    Multiplicative (ℤ × ℤ) ⋊[TauCeti.TriangleGroup.wallpaperAct4] Multiplicative (ZMod 4) →*
      SquareGridGroup k :=
  (TauCeti.TriangleGroup.torusQuotientHom isEuclideanSignature_two_four_four k).comp
    TauCeti.TriangleGroup.equivWallpaper4.symm.toMonoidHom

private theorem wallpaperToSquareGridHom_surjective (k : ℕ) :
    Function.Surjective (wallpaperToSquareGridHom k) :=
  (TauCeti.TriangleGroup.torusQuotientHom_surjective isEuclideanSignature_two_four_four k).comp
    TauCeti.TriangleGroup.equivWallpaper4.symm.surjective

private theorem wallpaperToSquareGridHom_apply (k : ℕ) (a b : ℤ)
    (r : Multiplicative (ZMod 4)) :
    wallpaperToSquareGridHom k ⟨Multiplicative.ofAdd (a, b), r⟩ =
      ⟨Multiplicative.ofAdd ((a : ZMod k), (b : ZMod k)), r⟩ := by
  dsimp [wallpaperToSquareGridHom]; refine SemidirectProduct.ext ?_ ?_
  · rw [TauCeti.TriangleGroup.torusQuotientHom_left,
      TauCeti.TriangleGroup.equivWallpaperOfEuclidean_two_four_four_left,
      MulEquiv.apply_symm_apply]; rfl
  · rw [TauCeti.TriangleGroup.torusQuotientHom_right,
      TauCeti.TriangleGroup.equivWallpaperOfEuclidean_two_four_four_right,
      MulEquiv.apply_symm_apply]

private theorem ker_wallpaperToPolyhedronZModHom_eq_ker_squareGrid {n : ℕ} (hn : 3 ≤ n) :
    (wallpaperToPolyhedronZModHom n).ker =
      (wallpaperToSquareGridHom (gridSideLength n)).ker := by
  ext ⟨m, r⟩
  set a := (Multiplicative.toAdd m).1; set b := (Multiplicative.toAdd m).2
  have hm : m = Multiplicative.ofAdd (a, b) := (ofAdd_toAdd m).symm
  rw [hm, MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff,
    coe_wallpaperToPolyhedronZModHom_apply, polyhedronGroupG44IntWallpaperToGL_def,
    Subgroup.coe_one, polyhedronGroupG44ZMod_congruence_ker_iff hn a b r,
    wallpaperToSquareGridHom_apply, SemidirectProduct.ext_iff,
    SemidirectProduct.one_left, SemidirectProduct.one_right]
  have hleft :
      Multiplicative.ofAdd ((a : ZMod (gridSideLength n)), (b : ZMod (gridSideLength n))) = 1 ↔
        (gridSideLength n : ℤ) ∣ a ∧ (gridSideLength n : ℤ) ∣ b := by
    rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd,
      toAdd_one, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (r = 1 ∧ (gridSideLength n : ℤ) ∣ a ∧ (gridSideLength n : ℤ) ∣ b) ↔
    Multiplicative.ofAdd ((a : ZMod (gridSideLength n)), (b : ZMod (gridSideLength n))) = 1 ∧
      r = 1
  rw [hleft, and_comm]

/-- Group isomorphism identifying the modulo-$n$ regular polyhedron group
`polyhedronGroup (ZMod n) 0 (-1)` with `SquareGridGroup (gridSideLength n)` for every $n \ge 3$. -/
noncomputable def polyhedronGroupG44ZModEquiv {n : ℕ} (hn : 3 ≤ n) :
    polyhedronGroup (ZMod n) 0 (-1) ≃* SquareGridGroup (gridSideLength n) :=
  ((QuotientGroup.quotientKerEquivOfSurjective (wallpaperToPolyhedronZModHom n)
      (wallpaperToPolyhedronZModHom_surjective n)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq
      (ker_wallpaperToPolyhedronZModHom_eq_ker_squareGrid hn))).trans
    (QuotientGroup.quotientKerEquivOfSurjective (wallpaperToSquareGridHom (gridSideLength n))
      (wallpaperToSquareGridHom_surjective (gridSideLength n)))

/-- Explicit action of `polyhedronGroupG44ZModEquiv` on the face rotation generator
`rotF (ZMod n) 0`: it maps to `⟨1, ofAdd 1⟩` in `SquareGridGroup (gridSideLength n)`. -/
theorem polyhedronGroupG44ZModEquiv_rotF {n : ℕ} (hn : 3 ≤ n) :
    polyhedronGroupG44ZModEquiv hn
        ⟨rotF (ZMod n) 0, rotF_mem_polyhedronGroup (ZMod n) 0 (-1)⟩ =
      ⟨1, Multiplicative.ofAdd 1⟩ := by
  let w : Multiplicative (ℤ × ℤ) ⋊[TauCeti.TriangleGroup.wallpaperAct4] Multiplicative (ZMod 4) :=
    ⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd 1⟩
  have hw : wallpaperToPolyhedronZModHom n w =
      ⟨rotF (ZMod n) 0, rotF_mem_polyhedronGroup (ZMod n) 0 (-1)⟩ := by
    apply Subtype.ext; rw [coe_wallpaperToPolyhedronZModHom_apply]
    have hw_int : polyhedronGroupG44IntWallpaperToGL w = rotF ℤ 0 := by
      dsimp [w]; rw [polyhedronGroupG44IntWallpaperToGL_def]
      have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 4))).val = 1 := rfl
      have h0 : Multiplicative.ofAdd ((0, 0) : ℤ × ℤ) = 1 := rfl
      rw [h1, pow_one, h0, map_one, one_mul]
    rw [hw_int, map_rotF, map_zero]
  rw [← hw]
  let e₁ := QuotientGroup.quotientKerEquivOfSurjective (wallpaperToPolyhedronZModHom n)
    (wallpaperToPolyhedronZModHom_surjective n)
  let eEq := QuotientGroup.quotientMulEquivOfEq
    (ker_wallpaperToPolyhedronZModHom_eq_ker_squareGrid hn)
  let e₂ := QuotientGroup.quotientKerEquivOfSurjective
    (wallpaperToSquareGridHom (gridSideLength n))
    (wallpaperToSquareGridHom_surjective (gridSideLength n))
  change e₂ (eEq (e₁.symm (e₁ (QuotientGroup.mk w)))) = _
  rw [MulEquiv.symm_apply_apply]
  change wallpaperToSquareGridHom (gridSideLength n) w = _
  dsimp [w]; rw [wallpaperToSquareGridHom_apply, Int.cast_zero]; rfl

/-- Cardinality of `polyhedronGroup (ZMod n) 0 (-1)` equals $4 \cdot (\mathrm{gridSideLength}\,n)^2$
for all $n \ge 3$. -/
theorem polyhedronGroupG44ZMod_card {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (polyhedronGroup (ZMod n) 0 (-1)) = 4 * gridSideLength n ^ 2 := by
  rw [Nat.card_congr (polyhedronGroupG44ZModEquiv hn).toEquiv, natCard_squareGridGroup]

private def squareGridGroupCongr {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    SquareGridGroup k₁ ≃* SquareGridGroup k₂ :=
  h ▸ MulEquiv.refl (SquareGridGroup k₁)

/-- Even-modulus specialization ($n \ge 4$, $n$ even): reducing $G_{4, 4}$ modulo $n$ yields the
$(n/2) \times (n/2)$ square-grid group `SquareGridGroup (n / 2)`. -/
noncomputable def polyhedronGroupG44ZModEvenEquiv {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    polyhedronGroup (ZMod n) 0 (-1) ≃* SquareGridGroup (n / 2) :=
  (polyhedronGroupG44ZModEquiv (by omega : 3 ≤ n)).trans
    (squareGridGroupCongr (gridSideLength_of_even heven))

/-- For every even integer $n \ge 4$, `polyhedronGroup (ZMod n) 0 (-1)` has cardinality $n^2$ and
$2 \mid n$. -/
theorem polyhedronGroupG44ZModEven_card {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    Nat.card (polyhedronGroup (ZMod n) 0 (-1)) = n ^ 2 ∧ 2 ∣ n := by
  refine ⟨?_, heven.two_dvd⟩
  rw [Nat.card_congr (polyhedronGroupG44ZModEvenEquiv hn heven).toEquiv, natCard_squareGridGroup]
  have hn2 := Nat.mul_div_cancel' heven.two_dvd
  calc 4 * (n / 2) ^ 2 = (2 * (n / 2)) ^ 2 := by ring
    _ = n ^ 2 := by rw [hn2]

/-- Odd-modulus specialization ($n \ge 3$, $n$ odd): reducing $G_{4, 4}$ modulo $n$ yields the
$n \times n$ square-grid group `SquareGridGroup n`. -/
noncomputable def polyhedronGroupG44ZModOddEquiv {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    polyhedronGroup (ZMod n) 0 (-1) ≃* SquareGridGroup n :=
  (polyhedronGroupG44ZModEquiv hn).trans (squareGridGroupCongr (gridSideLength_of_odd hodd))

/-- For every odd integer $n \ge 3$, `polyhedronGroup (ZMod n) 0 (-1)` has cardinality $4 n^2$. -/
theorem polyhedronGroupG44ZModOdd_card {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Nat.card (polyhedronGroup (ZMod n) 0 (-1)) = 4 * n ^ 2 := by
  rw [Nat.card_congr (polyhedronGroupG44ZModOddEquiv hn hodd).toEquiv, natCard_squareGridGroup]

private theorem orderOf_eq_four_of_pow_four_of_sq_ne_one {G : Type*} [Group G] {g : G}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 := by
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < orderOf g := (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, h4⟩).orderOf_pos
  set d := orderOf g with hd_def
  interval_cases d
  · have hg1 : g = 1 := orderOf_eq_one_iff.mp hd_def.symm
    exact absurd (by rw [hg1, one_pow]) h2
  · exact absurd (hd_def ▸ pow_orderOf_eq_one g) h2
  · omega
  · rfl

/-- For every $n \ge 3$, the vertex rotation `rotV (ZMod n) 0 (-1)` has exact order $4$ in
$\mathrm{GL}_3(\mathbb{Z}/n\mathbb{Z})$. -/
theorem polyhedronGroupG44ZMod_orderOf_rotV {n : ℕ} (hn : 3 ≤ n) :
    orderOf (rotV (ZMod n) 0 (-1)) = 4 := by
  have hmap : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod n)) (rotV ℤ 0 (-1)) =
      rotV (ZMod n) 0 (-1) := by simp
  refine orderOf_eq_four_of_pow_four_of_sq_ne_one
    (by rw [← hmap, ← map_pow, polyhedronGroupG44Int_rotV_pow_four, map_one]) (fun hsq ↦ ?_)
  have hmat : ((rotV (ZMod n) 0 (-1) ^ 2 : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) :
      Matrix (Fin 3) (Fin 3) (ZMod n)) = 1 := by rw [hsq, Units.val_one]
  rw [sq, Units.val_mul, val_rotV] at hmat
  have h11 := congrFun (congrFun hmat 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three, rotVMat_one_zero, rotVMat_zero_one,
    rotVMat_one_one, rotVMat_one_two, rotVMat_two_one, Matrix.one_apply_eq] at h11
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by change (2 : ZMod n) = 0; linear_combination -h11
  exact two_ne_zero_zmod_of_three_le hn h2

/-- For every $n \ge 3$, the edge rotation `rotE (ZMod n) (-1)` has exact order $2$ in
$\mathrm{GL}_3(\mathbb{Z}/n\mathbb{Z})$. -/
theorem polyhedronGroupG44ZMod_orderOf_rotE {n : ℕ} (hn : 3 ≤ n) :
    orderOf (rotE (ZMod n) (-1)) = 2 := by
  refine orderOf_eq_prime (rotE_sq (ZMod n) (-1)) fun h1 ↦ ?_
  have hmat : ((rotE (ZMod n) (-1) : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) :
      Matrix (Fin 3) (Fin 3) (ZMod n)) = 1 := by rw [h1, Units.val_one]
  rw [val_rotE] at hmat
  have h00 := congrFun (congrFun hmat 0) 0
  simp only [rotEMat_zero_zero, Matrix.one_apply_eq] at h00
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by change (2 : ZMod n) = 0; linear_combination -h00
  exact two_ne_zero_zmod_of_three_le hn h2

/-- For every $n \ge 3$, the face rotation `rotF (ZMod n) 0` has exact order $4$ in
$\mathrm{GL}_3(\mathbb{Z}/n\mathbb{Z})$. -/
theorem polyhedronGroupG44ZMod_orderOf_rotF {n : ℕ} (hn : 3 ≤ n) :
    orderOf (rotF (ZMod n) 0) = 4 := by
  have hmap : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod n)) (rotF ℤ 0) =
      rotF (ZMod n) 0 := by simp
  refine orderOf_eq_four_of_pow_four_of_sq_ne_one
    (by rw [← hmap, ← map_pow, polyhedronGroupG44Int_rotF_pow_four, map_one]) (fun hsq ↦ ?_)
  have hmat : ((rotF (ZMod n) 0 ^ 2 : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) :
      Matrix (Fin 3) (Fin 3) (ZMod n)) = 1 := by rw [hsq, Units.val_one]
  rw [sq, Units.val_mul, val_rotF] at hmat
  have h00 := congrFun (congrFun hmat 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, rotFMat_zero_zero, rotFMat_zero_one,
    rotFMat_one_zero, rotFMat_zero_two, rotFMat_two_zero, Matrix.one_apply_eq] at h00
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by change (2 : ZMod n) = 0; linear_combination -h00
  exact two_ne_zero_zmod_of_three_le hn h2

/-- For every $n \ge 3$, the regular map associated to the modulo-$n$ square-grid reduction of
$G_{4, 4}$ has genus $1$. -/
theorem polyhedronGroupG44ZMod_genus_squareGridRegularMap {n : ℕ} (hn : 3 ≤ n) :
    (squareGridRegularMap (gridSideLength_pos hn)).genus = 1 :=
  genus_squareGridRegularMap (gridSideLength_pos hn)

/-- Isomorphism between the monodromy group of the genus-$1$ modulo-$n$ square-grid regular map and
`polyhedronGroup (ZMod n) 0 (-1)` for all $n \ge 3$. -/
noncomputable def polyhedronGroupG44ZModMonodromyEquiv {n : ℕ} (hn : 3 ≤ n) :
    (squareGridRegularMap (gridSideLength_pos hn)).monodromyGroup ≃*
      polyhedronGroup (ZMod n) 0 (-1) :=
  (monodromyGroupSquareGridEquiv (gridSideLength_pos hn)).trans
    (polyhedronGroupG44ZModEquiv hn).symm

end ModuloNSquareGridReduction

/-! ### 3. Associated Elliptic Curves and Period Lattices at $j = 1728$ and $j = 0$ -/

section AssociatedEllipticCurvesAndLattices

/-- The square-grid Weierstrass curve $y^2 = x^3 + x$ of $j$-invariant $1728$ over any commutative
ring $R$. -/
def squareGridEllipticCurve (R : Type*) [CommRing R] : WeierstrassCurve R :=
  WeierstrassCurve.ofJ1728 R
/-- Defining formula for `squareGridEllipticCurve R`. -/
theorem squareGridEllipticCurve_def (R : Type*) [CommRing R] :
    squareGridEllipticCurve R = WeierstrassCurve.ofJ1728 R := (rfl)
/-- Identification of `WeierstrassCurve.ofJ1728 R` with `WeierstrassCurve.shortCurve 1 0`. -/
theorem squareGridEllipticCurve_ofJ1728_eq_shortCurve (R : Type*) [CommRing R] :
    WeierstrassCurve.ofJ1728 R = WeierstrassCurve.shortCurve 1 0 := by
  ext <;> simp [WeierstrassCurve.ofJ1728]

/-- Affine points on `WeierstrassCurve.ofJ1728 R` satisfy $y^2 = x^3 + x$. -/
theorem squareGridEllipticCurve_equation_iff {R : Type*} [CommRing R] (x y : R) :
    (WeierstrassCurve.ofJ1728 R).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  rw [squareGridEllipticCurve_ofJ1728_eq_shortCurve, WeierstrassCurve.shortCurve_equation_iff,
    one_mul, add_zero]

/-- Over $\mathbb{C}$, `WeierstrassCurve.ofJ1728 ℂ` ($y^2 = x^3 + x$) is nonsingular
(`IsElliptic`). -/
theorem squareGridEllipticCurve_isElliptic : (WeierstrassCurve.ofJ1728 ℂ).IsElliptic := by
  have : Fact (IsUnit (2 : ℂ)) := ⟨(two_ne_zero : (2 : ℂ) ≠ 0).isUnit⟩; infer_instance

/-- Over $\mathbb{C}$, the $j$-invariant of `WeierstrassCurve.ofJ1728 ℂ` ($y^2 = x^3 + x$) equals
$1728$. -/
theorem squareGridEllipticCurve_j :
    let _ := squareGridEllipticCurve_isElliptic
    (WeierstrassCurve.ofJ1728 ℂ).j = 1728 := by
  have : Fact (IsUnit (2 : ℂ)) := ⟨(two_ne_zero : (2 : ℂ) ≠ 0).isUnit⟩
  exact WeierstrassCurve.ofJ1728_j ℂ

/-- Pointed automorphism group isomorphism $\mathrm{Aut}_{\mathbb{C}}(y^2 = x^3 + x) \simeq^*
\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ reflecting the four-fold symmetry of the square
grid. -/
noncomputable def squareGridEllipticCurveAutEquiv :
    (WeierstrassCurve.shortCurve (1 : ℂ) 0).autGroup ≃* Multiplicative (ZMod 4) :=
  WeierstrassCurve.autGroupShortCurveZeroRightZModFourEquiv
    (two_ne_zero : (2 : ℂ) ≠ 0) (by norm_num : (3 : ℂ) ≠ 0) one_ne_zero Complex.I_sq

/-- The pointed automorphism group of $y^2 = x^3 + x$ over $\mathbb{C}$ has cardinality $4$. -/
theorem squareGridEllipticCurve_natCard_autGroup :
    Nat.card (WeierstrassCurve.shortCurve (1 : ℂ) 0).autGroup = 4 :=
  (WeierstrassCurve.natCard_autGroup_shortCurve_zero_right_of_sq_eq_neg_one
    (two_ne_zero : (2 : ℂ) ≠ 0) (by norm_num : (3 : ℂ) ≠ 0) one_ne_zero Complex.I_sq).1

/-- The Gaussian period lattice $\mathbb{Z} + \mathbb{Z} i = \mathrm{span}_{\mathbb{Z}}\{1, i\}
\subseteq \mathbb{C}$ associated to the square-grid elliptic curve. -/
def gaussianPeriodLattice : Submodule ℤ ℂ := Submodule.span ℤ ({1, Complex.I} : Set ℂ)
/-- Defining formula for `gaussianPeriodLattice`. -/
theorem gaussianPeriodLattice_def :
    gaussianPeriodLattice = Submodule.span ℤ ({1, Complex.I} : Set ℂ) := (rfl)
/-- `1` belongs to `gaussianPeriodLattice`. -/
theorem gaussianPeriodLattice_one_mem : (1 : ℂ) ∈ gaussianPeriodLattice :=
  Submodule.subset_span (Set.mem_insert 1 {Complex.I})
/-- `Complex.I` belongs to `gaussianPeriodLattice`. -/
theorem gaussianPeriodLattice_I_mem : Complex.I ∈ gaussianPeriodLattice :=
  Submodule.subset_span (Set.mem_insert_of_mem 1 rfl)

/-- Coordinate characterization of `gaussianPeriodLattice` as
$\{a + b i \mid a, b \in \mathbb{Z}\}$. -/
theorem gaussianPeriodLattice_mem_iff (z : ℂ) :
    z ∈ gaussianPeriodLattice ↔ ∃ a b : ℤ, (a : ℂ) + (b : ℂ) * Complex.I = z := by
  constructor
  · intro hz; refine Submodule.span_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hz
    · rintro w (rfl | rfl)
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
    · rintro c _ _ ⟨a, b, rfl⟩
      exact ⟨c * a, c * b, by rw [zsmul_eq_mul]; push_cast; ring⟩
  · rintro ⟨a, b, rfl⟩
    have h1 : (a : ℂ) = a • (1 : ℂ) := by simp [zsmul_eq_mul]
    have h2 : (b : ℂ) * Complex.I = b • Complex.I := by simp [zsmul_eq_mul]
    rw [h1, h2]
    exact add_mem (Submodule.smul_mem _ a gaussianPeriodLattice_one_mem)
      (Submodule.smul_mem _ b gaussianPeriodLattice_I_mem)

/-- Invariance of `gaussianPeriodLattice` under four-fold rotation $z \mapsto i z$, matching the
planar lattice rotation `latticeRot4`. -/
theorem gaussianPeriodLattice_mul_I_mem {z : ℂ} (hz : z ∈ gaussianPeriodLattice) :
    Complex.I * z ∈ gaussianPeriodLattice := by
  obtain ⟨a, b, rfl⟩ := (gaussianPeriodLattice_mem_iff z).mp hz
  refine (gaussianPeriodLattice_mem_iff _).mpr ⟨-b, a, ?_⟩
  calc ((-b : ℤ) : ℂ) + (a : ℂ) * Complex.I
      = (a : ℂ) * Complex.I + (b : ℂ) * Complex.I ^ 2 := by rw [Complex.I_sq]; push_cast; ring
    _ = Complex.I * ((a : ℂ) + (b : ℂ) * Complex.I) := by ring

/-- At the Gaussian period ratio $\tau = i \in \mathbb{H}$, the analytic modular $j$-function agrees
with the algebraic $j$-invariant $1728$ of `WeierstrassCurve.ofJ1728 ℂ`. -/
theorem gaussianPeriodLattice_modular_j :
    let _ := squareGridEllipticCurve_isElliptic
    TauCeti.ModularForm.j UpperHalfPlane.I = 1728 ∧
      TauCeti.ModularForm.j UpperHalfPlane.I = (WeierstrassCurve.ofJ1728 ℂ).j :=
  ⟨TauCeti.ModularForm.j_I, by rw [TauCeti.ModularForm.j_I, squareGridEllipticCurve_j]⟩

/-- For the Euclidean triangular tiling $(p, q) = (6, 3)$, the face-angle and dihedral-angle cosines
over $\mathbb{R}$ equal $(1 / 2, -1)$. -/
theorem triangularEllipticCurve_realCosTheta_realCosGamma :
    (realCosTheta 3, realCosGamma 6 3) = (1 / 2, -1) := by
  ext
  · rw [realCosTheta_def]
    have hang : (((3 : ℕ) : ℝ) - 2) * Real.pi / (3 : ℕ) = Real.pi / 3 := by push_cast; ring
    rw [hang, Real.cos_pi_div_three]
  · rw [realCosGamma_def]; push_cast
    rw [Real.cos_pi_div_six, Real.sin_pi_div_three]
    have hne : (Real.sqrt 3 / 2) ^ 2 ≠ 0 := by positivity
    rw [mul_div_assoc, div_self hne]; norm_num

/-- The short Weierstrass curve $y^2 = x^3 + 1$ of $j$-invariant $0$ associated to the triangular
tiling $G_{6, 3}$. -/
def triangularEllipticCurve (R : Type*) [CommRing R] : WeierstrassCurve R :=
  WeierstrassCurve.shortCurve 0 1
/-- Defining formula for `triangularEllipticCurve R`. -/
theorem triangularEllipticCurve_def (R : Type*) [CommRing R] :
    triangularEllipticCurve R = WeierstrassCurve.shortCurve 0 1 := (rfl)
/-- Affine points on `triangularEllipticCurve R` satisfy $y^2 = x^3 + 1$. -/
theorem triangularEllipticCurve_equation_iff {R : Type*} [CommRing R] (x y : R) :
    (triangularEllipticCurve R).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 1 := by
  rw [triangularEllipticCurve_def, WeierstrassCurve.shortCurve_equation_iff, zero_mul, add_zero]

/-- Over $\mathbb{C}$, both `WeierstrassCurve.shortCurve (0 : ℂ) 1` ($y^2 = x^3 + 1$) and
`WeierstrassCurve.ofJ0 ℂ` ($y^2 + y = x^3$) are nonsingular elliptic curves. -/
theorem triangularEllipticCurve_isElliptic :
    (WeierstrassCurve.shortCurve (0 : ℂ) 1).IsElliptic ∧
      (WeierstrassCurve.ofJ0 ℂ).IsElliptic := by
  have hshort : (WeierstrassCurve.shortCurve (0 : ℂ) 1).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ_of_isShortNF]
    simp only [WeierstrassCurve.shortCurve_a₄, WeierstrassCurve.shortCurve_a₆]
    exact (by norm_num : (-16 * (4 * (0 : ℂ) ^ 3 + 27 * 1 ^ 2)) ≠ 0).isUnit
  have : Fact (IsUnit (3 : ℂ)) := ⟨(by norm_num : (3 : ℂ) ≠ 0).isUnit⟩
  exact ⟨hshort, inferInstance⟩

/-- Over $\mathbb{C}$, both `WeierstrassCurve.shortCurve (0 : ℂ) 1` and `WeierstrassCurve.ofJ0 ℂ`
have $j$-invariant $0$. -/
theorem triangularEllipticCurve_j :
    let _ := triangularEllipticCurve_isElliptic.1
    let _ := triangularEllipticCurve_isElliptic.2
    (WeierstrassCurve.shortCurve (0 : ℂ) 1).j = 0 ∧ (WeierstrassCurve.ofJ0 ℂ).j = 0 := by
  let _ := triangularEllipticCurve_isElliptic.1
  have : Fact (IsUnit (3 : ℂ)) := ⟨(by norm_num : (3 : ℂ) ≠ 0).isUnit⟩
  exact ⟨by rw [WeierstrassCurve.j_of_isShortNF]; simp, WeierstrassCurve.ofJ0_j ℂ⟩

private theorem rho_sq_add_rho_add_one :
    (UpperHalfPlane.ρ : ℂ) ^ 2 + (UpperHalfPlane.ρ : ℂ) + 1 = 0 := by
  linear_combination UpperHalfPlane.ρ_sq

/-- Pointed automorphism group isomorphism $\mathrm{Aut}_{\mathbb{C}}(y^2 = x^3 + 1) \simeq^*
\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$ reflecting the six-fold symmetry of the triangular
grid. -/
noncomputable def triangularEllipticCurveAutEquiv :
    (WeierstrassCurve.shortCurve (0 : ℂ) 1).autGroup ≃* Multiplicative (ZMod 6) :=
  WeierstrassCurve.autGroupShortCurveZeroLeftZModSixEquiv
    (two_ne_zero : (2 : ℂ) ≠ 0) (by norm_num : (3 : ℂ) ≠ 0) one_ne_zero rho_sq_add_rho_add_one

/-- The pointed automorphism group of $y^2 = x^3 + 1$ over $\mathbb{C}$ has cardinality $6$. -/
theorem triangularEllipticCurve_natCard_autGroup :
    Nat.card (WeierstrassCurve.shortCurve (0 : ℂ) 1).autGroup = 6 :=
  (WeierstrassCurve.natCard_autGroup_shortCurve_zero_left_of_sq_add_self_add_one
    (two_ne_zero : (2 : ℂ) ≠ 0) (by norm_num : (3 : ℂ) ≠ 0) one_ne_zero rho_sq_add_rho_add_one).1

private theorem exp_I_pi_div_three_eq_rho_add_one :
    Complex.exp (Complex.I * Real.pi / 3) = (UpperHalfPlane.ρ : ℂ) + 1 := by
  rw [UpperHalfPlane.ρ_add_one_eq_exp]; congr 1; push_cast; ring

/-- The triangular (Eisenstein) period lattice $\mathrm{span}_{\mathbb{Z}}\{1, e^{i\pi/3}\}
\subseteq \mathbb{C}$ associated to $G_{6, 3}$. -/
noncomputable def triangularPeriodLattice : Submodule ℤ ℂ :=
  Submodule.span ℤ ({1, Complex.exp (Complex.I * Real.pi / 3)} : Set ℂ)
/-- Defining formula for `triangularPeriodLattice`. -/
theorem triangularPeriodLattice_def :
    triangularPeriodLattice =
      Submodule.span ℤ ({1, Complex.exp (Complex.I * Real.pi / 3)} : Set ℂ) := (rfl)

/-- Equality $\mathrm{span}_{\mathbb{Z}}\{1, e^{i\pi/3}\} = \mathrm{span}_{\mathbb{Z}}\{1, \rho\}$
identifying `triangularPeriodLattice` with the standard Eisenstein period lattice. -/
theorem triangularPeriodLattice_eq_span_one_rho :
    triangularPeriodLattice = Submodule.span ℤ ({1, (UpperHalfPlane.ρ : ℂ)} : Set ℂ) := by
  rw [triangularPeriodLattice_def, exp_I_pi_div_three_eq_rho_add_one]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro z (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_insert 1 _)
    · exact add_mem (Submodule.subset_span (Set.mem_insert_of_mem 1 rfl))
        (Submodule.subset_span (Set.mem_insert 1 _))
  · rintro z (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_insert 1 _)
    · have h1 := Submodule.subset_span (R := ℤ)
        (Set.mem_insert (1 : ℂ) {(UpperHalfPlane.ρ : ℂ) + 1})
      have hρ1 := Submodule.subset_span (R := ℤ)
        (Set.mem_insert_of_mem (1 : ℂ) (Set.mem_singleton ((UpperHalfPlane.ρ : ℂ) + 1)))
      simpa using sub_mem hρ1 h1

/-- Invariance of `triangularPeriodLattice` under six-fold rotation $z \mapsto e^{i\pi/3} z$. -/
theorem triangularPeriodLattice_mul_exp_mem {z : ℂ} (hz : z ∈ triangularPeriodLattice) :
    Complex.exp (Complex.I * Real.pi / 3) * z ∈ triangularPeriodLattice := by
  have h1_mem : (1 : ℂ) ∈ triangularPeriodLattice := Submodule.subset_span (Set.mem_insert 1 _)
  have hexp_mem : Complex.exp (Complex.I * Real.pi / 3) ∈ triangularPeriodLattice :=
    Submodule.subset_span (Set.mem_insert_of_mem 1 rfl)
  have hexp_sq :
      Complex.exp (Complex.I * Real.pi / 3) * Complex.exp (Complex.I * Real.pi / 3) =
        Complex.exp (Complex.I * Real.pi / 3) - 1 := by
    rw [exp_I_pi_div_three_eq_rho_add_one]; linear_combination UpperHalfPlane.ρ_sq
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hz
  · rintro w (rfl | rfl)
    · simpa using hexp_mem
    · rw [hexp_sq]; exact sub_mem hexp_mem h1_mem
  · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- Upper half-plane moduli point $\tau = e^{i\pi/3} = \rho + 1 \in \mathbb{H}$ of the triangular
period lattice $\langle 1, e^{i\pi/3} \rangle$. -/
noncomputable def triangularModuliPoint : UpperHalfPlane :=
  ⟨Complex.exp (Complex.I * Real.pi / 3), by
    rw [exp_I_pi_div_three_eq_rho_add_one, Complex.add_im, Complex.one_im, add_zero]
    exact UpperHalfPlane.ρ.im_pos⟩

/-- Underlying complex coordinate of `triangularModuliPoint`. -/
@[simp, grind =] theorem triangularModuliPoint_coe :
    (triangularModuliPoint : ℂ) = Complex.exp (Complex.I * Real.pi / 3) := (rfl)

/-- Modular translation identity $T \cdot \rho = e^{i\pi/3}$ in `UpperHalfPlane`. -/
theorem triangularModuliPoint_eq_T_smul_rho :
    ModularGroup.T • UpperHalfPlane.ρ = triangularModuliPoint := by
  apply UpperHalfPlane.ext
  have hT : ((ModularGroup.T • UpperHalfPlane.ρ : UpperHalfPlane) : ℂ) =
      (UpperHalfPlane.ρ : ℂ) + 1 := by
    simpa using ModularGroup.coe_T_zpow_smul_eq UpperHalfPlane.ρ (n := 1)
  rw [hT, triangularModuliPoint_coe, exp_I_pi_div_three_eq_rho_add_one]

/-- The modular $j$-invariant vanishes at `triangularModuliPoint` ($j(e^{i\pi/3}) = 0$). -/
@[simp, grind =] theorem triangularModuliPoint_modular_j :
    TauCeti.ModularForm.j triangularModuliPoint = 0 := by
  rw [← triangularModuliPoint_eq_T_smul_rho, TauCeti.ModularForm.j_smul_SL2Z,
    TauCeti.ModularForm.j_ρ]

end AssociatedEllipticCurvesAndLattices

/-! ### 4. Prime Orders, Tilted Checkerboard Quotient, and $\mathrm{GL}_3(\mathbb{F}_q)$ Orders -/

section PrimeOrdersCheckerboardAndGL3

/-- For every odd prime $p \ne 2$, reducing $G_{4, 4}$ modulo $p$ produces a group of cardinality
$4 p^2$. -/
theorem polyhedronGroupG44ZModPrime_card {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (polyhedronGroup (ZMod p) 0 (-1)) = 4 * p ^ 2 := by
  have hp_ge : 2 ≤ p := hp.two_le
  exact polyhedronGroupG44ZModOdd_card (by omega : 3 ≤ p) (hp.odd_of_ne_two hp2)

/-- Additive parity homomorphism $\mathbb{Z} \times \mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ sending
$(a, b) \mapsto a + b \bmod 2$. -/
def checkerboardParityAddHom : ℤ × ℤ →+ ZMod 2 where
  toFun p := (p.1 : ZMod 2) + (p.2 : ZMod 2)
  map_zero' := by simp
  map_add' p q := by simp; ring

/-- Defining evaluation formula for `checkerboardParityAddHom`. -/
@[simp, grind =] theorem checkerboardParityAddHom_apply (p : ℤ × ℤ) :
    checkerboardParityAddHom p = (p.1 : ZMod 2) + (p.2 : ZMod 2) := (rfl)

/-- The index-$2$ checkerboard lattice subgroup $\{(a, b) \in \mathbb{Z}^2 \mid 2 \mid (a + b)\}$,
invariant under the four-fold planar rotation `latticeRot4`. -/
def checkerboardLatticeSubgroup : AddSubgroup (ℤ × ℤ) := checkerboardParityAddHom.ker
/-- Defining kernel formula for `checkerboardLatticeSubgroup`. -/
theorem checkerboardLatticeSubgroup_def :
    checkerboardLatticeSubgroup = checkerboardParityAddHom.ker := (rfl)

/-- Membership in `checkerboardLatticeSubgroup` is equivalent to `Even (p.1 + p.2)`. -/
@[simp, grind =] theorem checkerboardLatticeSubgroup_mem_iff (p : ℤ × ℤ) :
    p ∈ checkerboardLatticeSubgroup ↔ Even (p.1 + p.2) := by
  change ((p.1 : ZMod 2) + (p.2 : ZMod 2) = 0) ↔ Even (p.1 + p.2)
  rw [← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using (even_iff_two_dvd (a := p.1 + p.2)).symm

/-- The checkerboard lattice subgroup is invariant under `latticeRot4` (`(a, b) ↦ (-b, a)`). -/
theorem checkerboardLatticeSubgroup_rot4_mem {p : ℤ × ℤ} (hp : p ∈ checkerboardLatticeSubgroup) :
    TauCeti.TriangleGroup.latticeRot4 p ∈ checkerboardLatticeSubgroup := by
  rw [checkerboardLatticeSubgroup_mem_iff] at hp ⊢
  obtain ⟨k, hk⟩ := hp
  exact ⟨k - p.2, by rw [TauCeti.TriangleGroup.latticeRot4_apply]; omega⟩

private theorem checkerboardParityAddHom_rot4 (p : ℤ × ℤ) :
    checkerboardParityAddHom (TauCeti.TriangleGroup.latticeRot4 p) =
      checkerboardParityAddHom p := by
  rw [TauCeti.TriangleGroup.latticeRot4_apply, checkerboardParityAddHom_apply,
    checkerboardParityAddHom_apply]
  apply sub_eq_zero.mp
  have h2 : (-2 * (p.2 : ZMod 2)) = 0 := by
    have h0 : (2 : ZMod 2) = 0 := by decide
    rw [neg_mul, h0, zero_mul, neg_zero]
  simp only [Int.cast_neg]
  linear_combination h2

private theorem checkerboardParityAddHom_wallpaperAct4 (r : Multiplicative (ZMod 4))
    (p : ℤ × ℤ) :
    checkerboardParityAddHom
        (((Multiplicative.toAdd r).val • TauCeti.TriangleGroup.latticeRot4) p) =
      checkerboardParityAddHom p := by
  set n := (Multiplicative.toAdd r).val
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul', AddAut.add_apply, checkerboardParityAddHom_rot4, ih]

/-- Homomorphism from the planar wallpaper group $(\mathbb{Z} \times \mathbb{Z}) \rtimes
(\mathbb{Z}/4\mathbb{Z})$ onto $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$
projecting the lattice component modulo `checkerboardLatticeSubgroup`. -/
def checkerboardWallpaperHom :
    Multiplicative (ℤ × ℤ) ⋊[TauCeti.TriangleGroup.wallpaperAct4] Multiplicative (ZMod 4) →*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 4) where
  toFun w :=
    (Multiplicative.ofAdd (checkerboardParityAddHom (Multiplicative.toAdd w.left)), w.right)
  map_one' := by simp
  map_mul' w₁ w₂ := by
    ext
    · simp only [SemidirectProduct.mul_left, Prod.fst_mul, toAdd_mul, map_add, ofAdd_add]
      congr 2
      have hm₂ : w₂.left = Multiplicative.ofAdd (Multiplicative.toAdd w₂.left) :=
        (ofAdd_toAdd _).symm
      conv_lhs => rw [hm₂, TauCeti.TriangleGroup.wallpaperAct4_apply, toAdd_ofAdd]
      exact checkerboardParityAddHom_wallpaperAct4 w₁.right (Multiplicative.toAdd w₂.left)
    · rfl

private theorem checkerboardWallpaperHom_surjective :
    Function.Surjective checkerboardWallpaperHom := by
  rintro ⟨s, r⟩
  refine ⟨⟨Multiplicative.ofAdd ((Multiplicative.toAdd s).val, 0), r⟩, ?_⟩
  ext
  · change Multiplicative.ofAdd
      ((((Multiplicative.toAdd s).val : ℤ) : ZMod 2) + (0 : ZMod 2)) = s
    simp
  · rfl

/-- Surjective quotient homomorphism from $G_{4, 4}$ onto
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ induced by reducing the translation lattice modulo
the tilted checkerboard subgroup. -/
def checkerboardQuotientHom :
    RegularPolyhedronQuotient 4 4 →* Multiplicative (ZMod 2) × Multiplicative (ZMod 4) :=
  checkerboardWallpaperHom.comp
    (TauCeti.TriangleGroup.equivWallpaper4.toMonoidHom.comp
      ((TauCeti.TriangleGroup.swapXY 4 2 4).toMonoidHom.comp
        (regularPolyhedronQuotientEquivTriangle 4 4).toMonoidHom))

/-- Defining formula for `checkerboardQuotientHom`. -/
theorem checkerboardQuotientHom_def :
    checkerboardQuotientHom =
      checkerboardWallpaperHom.comp
        (TauCeti.TriangleGroup.equivWallpaper4.toMonoidHom.comp
          ((TauCeti.TriangleGroup.swapXY 4 2 4).toMonoidHom.comp
            (regularPolyhedronQuotientEquivTriangle 4 4).toMonoidHom)) := (rfl)

/-- `checkerboardQuotientHom` is surjective. -/
theorem checkerboardQuotientHom_surjective : Function.Surjective checkerboardQuotientHom :=
  checkerboardWallpaperHom_surjective.comp
    (TauCeti.TriangleGroup.equivWallpaper4.surjective.comp
      ((TauCeti.TriangleGroup.swapXY 4 2 4).surjective.comp
        (regularPolyhedronQuotientEquivTriangle 4 4).surjective))

/-- Normal subgroup of $G_{4, 4}$ of index $8$ defined as the kernel of
`checkerboardQuotientHom`. -/
def checkerboardNormalSubgroup : Subgroup (RegularPolyhedronQuotient 4 4) :=
  checkerboardQuotientHom.ker
/-- Defining formula for `checkerboardNormalSubgroup`. -/
theorem checkerboardNormalSubgroup_def :
    checkerboardNormalSubgroup = checkerboardQuotientHom.ker := (rfl)
/-- `checkerboardNormalSubgroup` is normal in `RegularPolyhedronQuotient 4 4`. -/
instance checkerboardNormalSubgroup_normal : checkerboardNormalSubgroup.Normal :=
  checkerboardQuotientHom.normal_ker

/-- `checkerboardNormalSubgroup` has exact index $8$ in `RegularPolyhedronQuotient 4 4`. -/
@[simp, grind =]
theorem checkerboardNormalSubgroup_index : checkerboardNormalSubgroup.index = 8 := by
  rw [checkerboardNormalSubgroup_def, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr checkerboardQuotientHom_surjective, Subgroup.card_top,
    Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod]

/-- Existence of a normal subgroup of $G_{4, 4}$ of index $8$, demonstrating that $G_{4, 4}$ admits
finite quotients whose order $8$ is not of the axis-aligned square-grid form $4 k^2$. -/
theorem exists_checkerboard_tilted_quotient :
    ∃ N : Subgroup (RegularPolyhedronQuotient 4 4),
      N.Normal ∧ N.index = 8 ∧ ¬ ∃ k : ℕ, 4 * k ^ 2 = 8 := by
  refine ⟨checkerboardNormalSubgroup, checkerboardNormalSubgroup_normal,
    checkerboardNormalSubgroup_index, ?_⟩
  rintro ⟨k, hk⟩; have hk2 : k < 2 := by nlinarith
  interval_cases k <;> omega

private def diagFirstVec {R : Type*} [CommRing R] (a : R) (i : Fin 3) : R :=
  if i = 0 then a else 1

private def diagFirstGL3Hom (R : Type*) [CommRing R] :
    Rˣ →* Matrix.GeneralLinearGroup (Fin 3) R where
  toFun u :=
    { val := Matrix.diagonal (diagFirstVec (u : R))
      inv := Matrix.diagonal (diagFirstVec (↑u⁻¹ : R))
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; by_cases hi : i = 0 <;> simp [diagFirstVec, hi]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; by_cases hi : i = 0 <;> simp [diagFirstVec, hi] }
  map_one' := by
    apply Units.ext
    change Matrix.diagonal (diagFirstVec (1 : R)) = 1
    have hfun : diagFirstVec (1 : R) = fun _ : Fin 3 ↦ (1 : R) := by ext i; simp [diagFirstVec]
    rw [hfun, Matrix.diagonal_one]
  map_mul' u v := by
    apply Units.ext
    change Matrix.diagonal (diagFirstVec ((u * v : Rˣ) : R)) =
      Matrix.diagonal (diagFirstVec (u : R)) * Matrix.diagonal (diagFirstVec (v : R))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; by_cases hi : i = 0 <;> simp [diagFirstVec, hi]

private theorem diagFirstGL3Hom_injective (R : Type*) [CommRing R] :
    Function.Injective (diagFirstGL3Hom R) := by
  intro u v h
  have hmat :
      ((diagFirstGL3Hom R u : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
        (diagFirstGL3Hom R v : Matrix (Fin 3) (Fin 3) R) :=
    congrArg Units.val h
  exact Units.ext (by simpa [diagFirstGL3Hom, diagFirstVec] using congrFun (congrFun hmat 0) 0)

/-- For every positive integer $m > 0$, there exist a prime $p$ and an extension degree $k > 0$
such that $m$ divides $|\mathrm{GL}_3(\mathbb{F}_{p^k})|$. -/
theorem exists_gl3_card_dvd {m : ℕ} (hm : 0 < m) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ),
      0 < k ∧ m ∣ Nat.card (Matrix.GeneralLinearGroup (Fin 3) (GaloisField p k)) := by
  by_cases hm1 : m = 1
  · subst hm1; exact ⟨2, ⟨Nat.prime_two⟩, 1, Nat.one_pos, one_dvd _⟩
  · obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (m + 1)
    let hp_fact : Fact p.Prime := ⟨hp_prime⟩
    have hcop : p.Coprime m := hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd hm hdvd; omega
    have : NeZero m := ⟨hm.ne'⟩
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime p hcop
    let k : ℕ := orderOf u
    have hu_fin : IsOfFinOrder u := finite_powers.mp (Set.toFinite _)
    have hk : 0 < k := hu_fin.orderOf_pos
    have hpow_zmod : (p : ZMod m) ^ k = 1 := by
      have hval : ((u ^ k : (ZMod m)ˣ) : ZMod m) = ((1 : (ZMod m)ˣ) : ZMod m) :=
        congrArg Units.val (pow_orderOf_eq_one u)
      rw [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime] at hval
      exact hval
    have hp_pow_ge : 1 ≤ p ^ k := Nat.one_le_pow k p hp_prime.pos
    have hdvd_sub : m ∣ p ^ k - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp_pow_ge, Nat.cast_pow, Nat.cast_one,
        hpow_zmod, sub_self]
    let H := (diagFirstGL3Hom (GaloisField p k)).range
    have hcard_H : Nat.card H = p ^ k - 1 := by
      have hequiv := MonoidHom.ofInjective (diagFirstGL3Hom_injective (GaloisField p k))
      rw [← Nat.card_congr hequiv.toEquiv, Nat.card_units, GaloisField.card p k hk.ne']
    have hdvd_gl : p ^ k - 1 ∣ Nat.card (Matrix.GeneralLinearGroup (Fin 3) (GaloisField p k)) := by
      rw [← hcard_H]; exact ⟨H.index, (Subgroup.card_mul_index H).symm⟩
    exact ⟨p, hp_fact, k, hk, dvd_trans hdvd_sub hdvd_gl⟩

end PrimeOrdersCheckerboardAndGL3

end Papers.arxiv_2304_03345

end
