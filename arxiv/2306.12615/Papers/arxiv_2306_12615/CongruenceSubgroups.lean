module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ming Chan, "Wedge product matrices and
   orbits of principal congruence subgroups", arXiv:2306.12615,
   https://arxiv.org/abs/2306.12615, DOI: https://doi.org/10.1016/j.laa.2024.05.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2306_12615.BlockEmbeddings
public import Papers.arxiv_2306_12615.EisensteinTransversals

/-!
# Level-3 Congruence and Borel Subgroups of $\mathrm{SL}_3(\mathbb{Z}[\omega])$

This module formalizes the principal congruence subgroup $\Gamma(3)$, the upper-triangular subgroup
$U \subseteq \mathrm{SL}_3(\mathbb{Z}[\omega])$, the unipotent congruence subgroup
$\Gamma_\infty(3)$, the diagonal subgroup $D(3)$, the modulo-$3\mathfrak{o}$ unipotent transversal
$U(3)$, and unique right and left Borel factorizations from Subsections 2.1, 2.2, and 3.1 of Yao
Ming Chan, *Wedge product matrices and orbits of principal congruence subgroups*
(`arXiv:2306.12615`, `main.tex`).

## Main declarations

* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.gammaThree`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.upperTriangularSL3`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.gammaInftyThree`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.mem_gammaInftyThree_iff_unipotent`:
  principal congruence subgroup $\Gamma(3)$, upper-triangular subgroup, and unipotent subgroup
  $\Gamma_\infty(3)$.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.diagonalThree`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.mkDiagonalThree`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.mkUpperUnipotent`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.unipotentModThree`: diagonal subgroup $D(3)$
  and modulo-$3\mathfrak{o}$ unipotent transversal $U(3)$.
* `Matrix.SpecialLinearGroup.existsUnique_unipotentModThree_mul_gammaInftyThree`,
  `Matrix.SpecialLinearGroup.existsUnique_gammaInftyThree_mul_unipotentModThree`,
  `Matrix.SpecialLinearGroup.diagonalThree_mul_unipotentModThree_mul_gammaInftyThree_eq_iff`,
  `Matrix.SpecialLinearGroup.gammaInftyThree_mul_unipotentModThree_mul_diagonalThree_eq_iff`,
  `Matrix.SpecialLinearGroup.exists_upperTriangularSL3_eq_borel_right`,
  `Matrix.SpecialLinearGroup.exists_left_borel_of_upperTriangularSL3`:
  unique right and left Borel factorizations of upper-triangular matrices (all inside
  `namespace Papers.arxiv_2306_12615`).

## Source correspondence

* Subsection 2.1 (Definition 2.1, lines 362–375):
  `Matrix.SpecialLinearGroup.gammaThree`, `Matrix.SpecialLinearGroup.upperTriangularSL3`,
  `Matrix.SpecialLinearGroup.gammaInftyThree`,
  `Matrix.SpecialLinearGroup.mem_gammaInftyThree_iff_unipotent`.
* Subsection 2.2 (Eqs. (2.9)–(2.10) & (2.16)–(2.17), lines 644–660 & 789–858) and Subsection 3.1
  (lines 1317–1357):
  `Matrix.SpecialLinearGroup.diagonalThree`, `Matrix.SpecialLinearGroup.unipotentModThree`,
  `Matrix.SpecialLinearGroup.existsUnique_unipotentModThree_mul_gammaInftyThree`,
  `Matrix.SpecialLinearGroup.existsUnique_gammaInftyThree_mul_unipotentModThree`,
  `Matrix.SpecialLinearGroup.exists_upperTriangularSL3_eq_borel_right`,
  `Matrix.SpecialLinearGroup.exists_left_borel_of_upperTriangularSL3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12615

namespace Matrix
open _root_.Matrix

namespace SpecialLinearGroup
open _root_.Matrix.SpecialLinearGroup

/-! ### Level-3 congruence and Borel subgroups $\Gamma(3)$, $\Gamma_\infty(3)$, $D(3)$, $U(3)$ -/
private theorem dvd_mul_sub_mul {R : Type*} [CommRing R] {d a b a' b' : R}
    (ha : d ∣ a - a') (hb : d ∣ b - b') : d ∣ a * b - a' * b' := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a')
private theorem matrix_wedgeTwo_congr_three {M : Matrix (Fin 3) (Fin 3) EisensteinInt}
    (hM : ∀ i j : Fin 3,
      (3 : EisensteinInt) ∣ M i j - (1 : Matrix (Fin 3) (Fin 3) EisensteinInt) i j)
    (i j : Fin 3) :
    (3 : EisensteinInt) ∣
      Matrix.wedgeTwo M i j - (1 : Matrix (Fin 3) (Fin 3) EisensteinInt) i j := by
  rw [← Matrix.wedgeTwo_one, Matrix.wedgeTwo_eq_det_submatrix,
    Matrix.wedgeTwo_eq_det_submatrix, det_fin_two, det_fin_two]
  simp only [submatrix_apply]
  rw [sub_sub_sub_comm]
  exact dvd_sub (dvd_mul_sub_mul (hM _ _) (hM _ _)) (dvd_mul_sub_mul (hM _ _) (hM _ _))
private theorem matrix_upsilonOne_congr_three {M : Matrix (Fin 3) (Fin 3) EisensteinInt}
    (hM : ∀ i j : Fin 3,
      (3 : EisensteinInt) ∣ M i j - (1 : Matrix (Fin 3) (Fin 3) EisensteinInt) i j)
    (i j : Fin 3) :
    (3 : EisensteinInt) ∣
      Matrix.upsilonOne M i j - (1 : Matrix (Fin 3) (Fin 3) EisensteinInt) i j := by
  rw [← Matrix.upsilonOne_one, Matrix.upsilonOne_apply_eq, Matrix.upsilonOne_apply_eq, ← mul_sub]
  exact dvd_mul_of_dvd_right (hM j.rev i.rev) _
/-- The principal congruence subgroup $\Gamma(3) = \{A \in \mathrm{SL}_3(\mathbb{Z}[\omega]) \mid
A \equiv I_3 \pmod{3\mathfrak{o}}\}$. -/
@[nolint defsWithUnderscore]
def gammaThree : Subgroup (SpecialLinearGroup (Fin 3) EisensteinInt) where
  carrier := {A : SpecialLinearGroup (Fin 3) EisensteinInt | ∀ i j : Fin 3,
    (3 : EisensteinInt) ∣
      (A : Matrix (Fin 3) (Fin 3) EisensteinInt) i j -
        (1 : Matrix (Fin 3) (Fin 3) EisensteinInt) i j}
  one_mem' _ _ := by simp
  mul_mem' {A B} hA hB i j := by
    let X := (A : Matrix (Fin 3) (Fin 3) EisensteinInt) - 1
    let Y := (B : Matrix (Fin 3) (Fin 3) EisensteinInt) - 1
    have hprod : ((A * B : SpecialLinearGroup (Fin 3) EisensteinInt) :
        Matrix (Fin 3) (Fin 3) EisensteinInt) - 1 = X + Y + X * Y := by
      rw [coe_mul]; dsimp [X, Y]; noncomm_ring
    change (3 : EisensteinInt) ∣
      (((A * B : SpecialLinearGroup (Fin 3) EisensteinInt) :
        Matrix (Fin 3) (Fin 3) EisensteinInt) - 1) i j
    rw [congr_fun (congr_fun hprod i) j]
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (dvd_add (hA i j) (hB i j))
      (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hA i k) (Y k j))
  inv_mem' {A} hA i j := by
    change (3 : EisensteinInt) ∣
      ((A⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt) :
        Matrix (Fin 3) (Fin 3) EisensteinInt) i j -
        (1 : Matrix (Fin 3) (Fin 3) EisensteinInt) i j
    rw [SpecialLinearGroup.coe_inv, ← Matrix.upsilonOne_wedgeTwo_eq_adjugate]
    exact matrix_upsilonOne_congr_three (matrix_wedgeTwo_congr_three hA) i j
/-- Entrywise divisibility criterion for `Matrix.SpecialLinearGroup.gammaThree`. -/
@[grind =] theorem mem_gammaThree_iff (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ gammaThree ↔ ∀ i j : Fin 3, (3 : EisensteinInt) ∣
      (A : Matrix (Fin 3) (Fin 3) EisensteinInt) i j -
        (1 : Matrix (Fin 3) (Fin 3) EisensteinInt) i j := by rfl
/-- Characterization of $\Gamma(3)$ via `EisensteinInt.modThree`. -/
theorem mem_gammaThree_iff_modThree (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ gammaThree ↔ ∀ i j : Fin 3,
      EisensteinInt.modThree ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) i j) =
        (1 : Matrix (Fin 3) (Fin 3) EisensteinInt) i j := by
  rw [mem_gammaThree_iff]; refine forall₂_congr fun i j ↦ ?_
  have h1 : EisensteinInt.IsModThreeRep ((1 : Matrix (Fin 3) (Fin 3) EisensteinInt) i j) := by
    by_cases hij : i = j
    · subst hij; simpa using EisensteinInt.isModThreeRep_one
    · rw [Matrix.one_apply_ne hij]; exact EisensteinInt.isModThreeRep_zero
  rw [← EisensteinInt.modThree_eq_modThree_iff, EisensteinInt.modThree_eq_self_of_isModThreeRep h1]
/-- $\Lambda^2$ preserves $\Gamma(3)$. -/
theorem wedgeTwo_mem_gammaThree {A : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hA : A ∈ gammaThree) : wedgeTwo A ∈ gammaThree := matrix_wedgeTwo_congr_three hA
/-- $\Upsilon^1$ preserves $\Gamma(3)$. -/
theorem upsilonOne_mem_gammaThree {A : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hA : A ∈ gammaThree) : upsilonOne A ∈ gammaThree := matrix_upsilonOne_congr_three hA
private theorem blockTriangular_id_iff_entries {R : Type*} [Zero R]
    (M : Matrix (Fin 3) (Fin 3) R) :
    M.BlockTriangular id ↔ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 := by
  refine ⟨fun h ↦ ⟨h (by decide : (0 : Fin 3) < 1), h (by decide : (0 : Fin 3) < 2),
    h (by decide : (1 : Fin 3) < 2)⟩, fun ⟨h10, h20, h21⟩ i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all
/-- The Borel subgroup of upper-triangular matrices in $\mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
@[nolint defsWithUnderscore]
def upperTriangularSL3 : Subgroup (SpecialLinearGroup (Fin 3) EisensteinInt) where
  carrier := {A | (A : Matrix (Fin 3) (Fin 3) EisensteinInt).BlockTriangular id}
  one_mem' _ _ hij := Matrix.one_apply_ne (ne_of_gt hij)
  mul_mem' {A B} hA hB := by
    change ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) *
      (B : Matrix (Fin 3) (Fin 3) EisensteinInt)).BlockTriangular id
    exact Matrix.BlockTriangular.mul hA hB
  inv_mem' {A} hA := by
    change (((A⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt) :
      Matrix (Fin 3) (Fin 3) EisensteinInt)).BlockTriangular id
    rw [SpecialLinearGroup.coe_inv, ← Matrix.upsilonOne_wedgeTwo_eq_adjugate,
      blockTriangular_id_iff_entries]
    have hw := Matrix.wedgeTwo_upperTriangular
      (C := (A : Matrix (Fin 3) (Fin 3) EisensteinInt)) fun _ _ hij ↦ hA hij
    exact ⟨by rw [Matrix.upsilonOne_one_zero, hw 2 1 (by decide), neg_zero],
      by rw [Matrix.upsilonOne_two_zero, hw 2 0 (by decide)],
      by rw [Matrix.upsilonOne_two_one, hw 1 0 (by decide), neg_zero]⟩
/-- Membership criterion for `Matrix.SpecialLinearGroup.upperTriangularSL3`. -/
@[simp, grind =] theorem mem_upperTriangularSL3_iff (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ upperTriangularSL3 ↔ (A : Matrix (Fin 3) (Fin 3) EisensteinInt).BlockTriangular id := by
  rfl
/-- Concrete strict-lower-entry characterization of `upperTriangularSL3`. -/
theorem mem_upperTriangularSL3_iff_entries (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ upperTriangularSL3 ↔
      (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 = 0 ∧
        (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 ∧
        (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 1 = 0 :=
  (mem_upperTriangularSL3_iff A).trans
    (blockTriangular_id_iff_entries (A : Matrix (Fin 3) (Fin 3) EisensteinInt))
/-- The upper-triangular congruence subgroup $\Gamma_\infty(3) = \Gamma(3) \cap U$. -/
@[nolint defsWithUnderscore]
def gammaInftyThree : Subgroup (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  gammaThree ⊓ upperTriangularSL3
/-- Definitional equation for `Matrix.SpecialLinearGroup.gammaInftyThree`. -/
theorem gammaInftyThree_def : gammaInftyThree = gammaThree ⊓ upperTriangularSL3 := by rfl
/-- Membership criterion for `Matrix.SpecialLinearGroup.gammaInftyThree`. -/
@[grind =] theorem mem_gammaInftyThree_iff (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ gammaInftyThree ↔ A ∈ gammaThree ∧ A ∈ upperTriangularSL3 := by rfl
/-- **Unipotent characterization of $\Gamma_\infty(3)$.** Every matrix in $\Gamma_\infty(3)$ has
diagonal $(1, 1, 1)$ by mod-$3$ unit rigidity in $\mathbb{Z}[\omega]$. -/
theorem mem_gammaInftyThree_iff_unipotent (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ gammaInftyThree ↔
      A ∈ gammaThree ∧
        (A : Matrix (Fin 3) (Fin 3) EisensteinInt).BlockTriangular id ∧
        ∀ i : Fin 3, (A : Matrix (Fin 3) (Fin 3) EisensteinInt) i i = 1 := by
  rw [mem_gammaInftyThree_iff, mem_upperTriangularSL3_iff]
  refine ⟨fun ⟨hG, hU⟩ ↦ ⟨hG, hU, fun i ↦ ?_⟩, fun ⟨hG, hU, _⟩ ↦ ⟨hG, hU⟩⟩
  have hprod : ∏ k : Fin 3, (A : Matrix (Fin 3) (Fin 3) EisensteinInt) k k = 1 :=
    (det_of_isUpperTriangular hU).symm.trans A.det_coe
  have hdvd1 : (A : Matrix (Fin 3) (Fin 3) EisensteinInt) i i ∣ 1 := by
    have hdvd := Finset.dvd_prod_of_mem
      (fun k : Fin 3 ↦ (A : Matrix (Fin 3) (Fin 3) EisensteinInt) k k) (Finset.mem_univ i)
    rwa [hprod] at hdvd
  exact EisensteinInt.eq_one_of_isUnit_of_three_dvd_sub_one (isUnit_of_dvd_one hdvd1)
    (by simpa using hG i i)
/-- $\Upsilon^1$ preserves $\Gamma_\infty(3)$. -/
theorem upsilonOne_mem_gammaInftyThree {C : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hC : C ∈ gammaInftyThree) : upsilonOne C ∈ gammaInftyThree := by
  rw [mem_gammaInftyThree_iff] at hC ⊢
  rcases hC with ⟨hG, hU⟩
  rw [mem_upperTriangularSL3_iff] at hU
  have hU' := (blockTriangular_id_iff_entries (C : Matrix (Fin 3) (Fin 3) EisensteinInt)).mp hU
  exact ⟨upsilonOne_mem_gammaThree hG, (mem_upperTriangularSL3_iff_entries _).mpr
    ⟨by simp [hU'.2.2], by simp [hU'.2.1], by simp [hU'.1]⟩⟩
/-- $\Lambda^2$ preserves $\Gamma_\infty(3)$. -/
theorem wedgeTwo_mem_gammaInftyThree {C : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hC : C ∈ gammaInftyThree) : wedgeTwo C ∈ gammaInftyThree := by
  rw [mem_gammaInftyThree_iff] at hC ⊢
  rcases hC with ⟨hG, hU⟩
  rw [mem_upperTriangularSL3_iff] at hU ⊢
  have hw := Matrix.wedgeTwo_upperTriangular
    (C := (C : Matrix (Fin 3) (Fin 3) EisensteinInt)) fun _ _ hij ↦ hU hij
  exact ⟨wedgeTwo_mem_gammaThree hG, fun i j hij ↦ hw i j hij⟩
/-- The diagonal torus subgroup $D(3) = \{\mathrm{diag}(i, j, k) \in
\mathrm{SL}_3(\mathbb{Z}[\omega]) \mid i j k = 1\}$. -/
@[nolint defsWithUnderscore]
def diagonalThree : Subgroup (SpecialLinearGroup (Fin 3) EisensteinInt) where
  carrier := {d : SpecialLinearGroup (Fin 3) EisensteinInt |
    (d : Matrix (Fin 3) (Fin 3) EisensteinInt).IsDiag}
  one_mem' _ _ hij := Matrix.one_apply_ne hij
  mul_mem' {A B} hA hB i j hij := by
    change ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) *
      (B : Matrix (Fin 3) (Fin 3) EisensteinInt)) i j = 0
    have hA' : (A : Matrix (Fin 3) (Fin 3) EisensteinInt).IsDiag := hA
    have hB' : (B : Matrix (Fin 3) (Fin 3) EisensteinInt).IsDiag := hB
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; rw [hB' hij, mul_zero]
    · rw [hA' hik, zero_mul]
  inv_mem' {d} hd i j hij := by
    change (((d⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt) :
      Matrix (Fin 3) (Fin 3) EisensteinInt)) i j = 0
    rw [SpecialLinearGroup.coe_inv, ← Matrix.upsilonOne_wedgeTwo_eq_adjugate,
      Matrix.upsilonOne_apply_eq, Matrix.wedgeTwo_eq_det_submatrix, det_fin_two]
    have hd' : (d : Matrix (Fin 3) (Fin 3) EisensteinInt).IsDiag := hd
    have h01 := hd' (by decide : (0 : Fin 3) ≠ 1); have h02 := hd' (by decide : (0 : Fin 3) ≠ 2)
    have h10 := hd' (by decide : (1 : Fin 3) ≠ 0); have h12 := hd' (by decide : (1 : Fin 3) ≠ 2)
    have h20 := hd' (by decide : (2 : Fin 3) ≠ 0); have h21 := hd' (by decide : (2 : Fin 3) ≠ 1)
    fin_cases i <;> fin_cases j <;> simp_all
/-- Membership criterion for `Matrix.SpecialLinearGroup.diagonalThree`. -/
@[simp, grind =] theorem mem_diagonalThree_iff (d : SpecialLinearGroup (Fin 3) EisensteinInt) :
    d ∈ diagonalThree ↔ (d : Matrix (Fin 3) (Fin 3) EisensteinInt).IsDiag := by rfl
/-- Constructor for diagonal matrices $\mathrm{diag}(i, j, k) \in D(3)$ with $i j k = 1$. -/
@[expose,
  nolint defsWithUnderscore] def mkDiagonalThree (i j k : EisensteinInt) (h : i * j * k = 1) :
    SpecialLinearGroup (Fin 3) EisensteinInt :=
  ⟨Matrix.diagonal ![i, j, k], by rw [det_diagonal, Fin.prod_univ_three]; simpa [mul_assoc] using h⟩
/-- Definitional formula for `Matrix.SpecialLinearGroup.mkDiagonalThree`. -/
theorem mkDiagonalThree_def (i j k : EisensteinInt) (h : i * j * k = 1) :
    (mkDiagonalThree i j k h : Matrix (Fin 3) (Fin 3) EisensteinInt) =
      Matrix.diagonal ![i, j, k] := rfl
/-- `mkDiagonalThree i j k h` belongs to `diagonalThree`. -/
theorem mkDiagonalThree_mem_diagonalThree (i j k : EisensteinInt) (h : i * j * k = 1) :
    mkDiagonalThree i j k h ∈ diagonalThree := by
  rw [mem_diagonalThree_iff, mkDiagonalThree_def]; exact isDiag_diagonal _
/-- Explicit diagonal-entry characterization of `diagonalThree`. -/
theorem mem_diagonalThree_iff_exists (d : SpecialLinearGroup (Fin 3) EisensteinInt) :
    d ∈ diagonalThree ↔ ∃ i j k : EisensteinInt, i * j * k = 1 ∧
      (d : Matrix (Fin 3) (Fin 3) EisensteinInt) = Matrix.diagonal ![i, j, k] := by
  refine ⟨fun hd ↦ ?_, fun ⟨_, _, _, _, hEq⟩ ↦ ?_⟩
  · let D : Matrix (Fin 3) (Fin 3) EisensteinInt := d
    have hd' : D.IsDiag := (mem_diagonalThree_iff d).mp hd
    have hEq : D = Matrix.diagonal ![D 0 0, D 1 1, D 2 2] := Matrix.ext fun r s ↦ by
      by_cases hrs : r = s
      · subst hrs; fin_cases r <;> rfl
      · rw [hd' hrs, diagonal_apply_ne _ hrs]
    have hdet : D.det = 1 := d.det_coe
    rw [hEq, det_diagonal, Fin.prod_univ_three] at hdet
    exact ⟨D 0 0, D 1 1, D 2 2, by simpa [mul_assoc] using hdet, hEq⟩
  · rw [mem_diagonalThree_iff, hEq]; exact isDiag_diagonal _
/-- $\Upsilon^1$ preserves the diagonal subgroup `diagonalThree`. -/
theorem upsilonOne_mem_diagonalThree {d : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hd : d ∈ diagonalThree) : upsilonOne d ∈ diagonalThree := by
  rw [mem_diagonalThree_iff] at hd ⊢
  intro i j hij
  change Matrix.upsilonOne (d : Matrix (Fin 3) (Fin 3) EisensteinInt) i j = 0
  rw [Matrix.upsilonOne_apply_eq, hd (mt Fin.rev_inj.mp hij.symm), mul_zero]

/-! ### Upper-triangular unipotent matrices and Borel factorizations over $U(3)$ -/

section UpperUnipotent
variable {R : Type*} [CommRing R]
/-- Upper-triangular unipotent matrix $u(\alpha, \beta, \gamma) \in \mathrm{SL}_3(R)$. -/
@[expose,
  nolint defsWithUnderscore] def mkUpperUnipotent (α β γ : R) : SpecialLinearGroup (Fin 3) R :=
  ⟨Matrix.of ![![1, α, β], ![0, 1, γ], ![0, 0, 1]], by simp [det_fin_three]⟩
/-- Definitional formula for `Matrix.SpecialLinearGroup.mkUpperUnipotent`. -/
theorem mkUpperUnipotent_def (α β γ : R) :
    (mkUpperUnipotent α β γ : Matrix (Fin 3) (Fin 3) R) =
      Matrix.of ![![1, α, β], ![0, 1, γ], ![0, 0, 1]] := rfl
/-- The $(0, 0)$ entry of `mkUpperUnipotent α β γ`. -/
@[simp, grind =] theorem mkUpperUnipotent_zero_zero (α β γ : R) :
    (mkUpperUnipotent α β γ : Matrix (Fin 3) (Fin 3) R) 0 0 = 1 := rfl
/-- The $(0, 1)$ entry of `mkUpperUnipotent α β γ`. -/
@[simp, grind =] theorem mkUpperUnipotent_zero_one (α β γ : R) :
    (mkUpperUnipotent α β γ : Matrix (Fin 3) (Fin 3) R) 0 1 = α := rfl
/-- The $(0, 2)$ entry of `mkUpperUnipotent α β γ`. -/
@[simp, grind =] theorem mkUpperUnipotent_zero_two (α β γ : R) :
    (mkUpperUnipotent α β γ : Matrix (Fin 3) (Fin 3) R) 0 2 = β := rfl
/-- The $(1, 0)$ entry of `mkUpperUnipotent α β γ`. -/
@[simp, grind =] theorem mkUpperUnipotent_one_zero (α β γ : R) :
    (mkUpperUnipotent α β γ : Matrix (Fin 3) (Fin 3) R) 1 0 = 0 := rfl
/-- The $(1, 1)$ entry of `mkUpperUnipotent α β γ`. -/
@[simp, grind =] theorem mkUpperUnipotent_one_one (α β γ : R) :
    (mkUpperUnipotent α β γ : Matrix (Fin 3) (Fin 3) R) 1 1 = 1 := rfl
/-- The $(1, 2)$ entry of `mkUpperUnipotent α β γ`. -/
@[simp, grind =] theorem mkUpperUnipotent_one_two (α β γ : R) :
    (mkUpperUnipotent α β γ : Matrix (Fin 3) (Fin 3) R) 1 2 = γ := rfl
/-- The $(2, 0)$ entry of `mkUpperUnipotent α β γ`. -/
@[simp, grind =] theorem mkUpperUnipotent_two_zero (α β γ : R) :
    (mkUpperUnipotent α β γ : Matrix (Fin 3) (Fin 3) R) 2 0 = 0 := rfl
/-- The $(2, 1)$ entry of `mkUpperUnipotent α β γ`. -/
@[simp, grind =] theorem mkUpperUnipotent_two_one (α β γ : R) :
    (mkUpperUnipotent α β γ : Matrix (Fin 3) (Fin 3) R) 2 1 = 0 := rfl
/-- The $(2, 2)$ entry of `mkUpperUnipotent α β γ`. -/
@[simp, grind =] theorem mkUpperUnipotent_two_two (α β γ : R) :
    (mkUpperUnipotent α β γ : Matrix (Fin 3) (Fin 3) R) 2 2 = 1 := rfl
/-- `mkUpperUnipotent 0 0 0 = 1`. -/
@[simp] theorem mkUpperUnipotent_zero_zero_zero :
    mkUpperUnipotent (0 : R) 0 0 = (1 : SpecialLinearGroup (Fin 3) R) := by
  apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> rfl
/-- Heisenberg multiplication law for $3 \times 3$ upper-triangular unipotent matrices. -/
theorem mkUpperUnipotent_mul (α β γ α' β' γ' : R) :
    mkUpperUnipotent α β γ * mkUpperUnipotent α' β' γ' =
      mkUpperUnipotent (α + α') (β + α * γ' + β') (γ + γ') := by
  apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_
  (fin_cases i <;> fin_cases j <;>
    simp [mkUpperUnipotent_def, Matrix.mul_apply, Fin.sum_univ_three]) <;> ring
/-- `mkUpperUnipotent` is injective in all three coordinates. -/
theorem mkUpperUnipotent_inj {α β γ α' β' γ' : R} :
    mkUpperUnipotent α β γ = mkUpperUnipotent α' β' γ' ↔ α = α' ∧ β = β' ∧ γ = γ' :=
  ⟨fun h ↦ let hm := congrArg Subtype.val h; ⟨congr($hm 0 1), congr($hm 0 2), congr($hm 1 2)⟩,
    fun ⟨hα, hβ, hγ⟩ ↦ by rw [hα, hβ, hγ]⟩
/-- Action of $\Upsilon^1$ on `mkUpperUnipotent`: $u(\alpha, \beta, \gamma) \mapsto
u(-\gamma, \beta, -\alpha)$. -/
@[simp, grind =] theorem upsilonOne_mkUpperUnipotent (α β γ : R) :
    upsilonOne (mkUpperUnipotent α β γ) = mkUpperUnipotent (-γ) β (-α) := by
  apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [mkUpperUnipotent_def]
end UpperUnipotent
/-- `mkUpperUnipotent α β γ ∈ gammaInftyThree` iff $3$ divides $\alpha$, $\beta$, and $\gamma$. -/
theorem mkUpperUnipotent_mem_gammaInftyThree_iff (α β γ : EisensteinInt) :
    mkUpperUnipotent α β γ ∈ gammaInftyThree ↔
      (3 : EisensteinInt) ∣ α ∧ (3 : EisensteinInt) ∣ β ∧ (3 : EisensteinInt) ∣ γ := by
  rw [mem_gammaInftyThree_iff, mem_gammaThree_iff, mem_upperTriangularSL3_iff_entries]
  refine ⟨fun ⟨hG, _⟩ ↦ ⟨by simpa using hG 0 1, by simpa using hG 0 2, by simpa using hG 1 2⟩,
    fun ⟨hα, hβ, hγ⟩ ↦ ⟨fun i j ↦ ?_, rfl, rfl, rfl⟩⟩
  fin_cases i <;> fin_cases j <;> simp [hα, hβ, hγ]
/-- Set $U(3)$ of upper-triangular unipotents with entries in $\{0, 1, 2\} + \{0, 1, 2\}\omega$. -/
@[nolint defsWithUnderscore]
def unipotentModThree : Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {u | ∃ α β γ, EisensteinInt.IsModThreeRep α ∧ EisensteinInt.IsModThreeRep β ∧
    EisensteinInt.IsModThreeRep γ ∧ u = mkUpperUnipotent α β γ}
/-- Definitional formula for `Matrix.SpecialLinearGroup.unipotentModThree`. -/
theorem unipotentModThree_def : unipotentModThree =
    {u | ∃ α β γ, EisensteinInt.IsModThreeRep α ∧ EisensteinInt.IsModThreeRep β ∧
      EisensteinInt.IsModThreeRep γ ∧ u = mkUpperUnipotent α β γ} := by rfl
/-- $I_3$ belongs to `unipotentModThree`. -/
@[simp] theorem one_mem_unipotentModThree :
    (1 : SpecialLinearGroup (Fin 3) EisensteinInt) ∈ unipotentModThree := by
  exact ⟨0, 0, 0, EisensteinInt.isModThreeRep_zero, EisensteinInt.isModThreeRep_zero,
    EisensteinInt.isModThreeRep_zero, mkUpperUnipotent_zero_zero_zero.symm⟩
/-- Membership of `mkUpperUnipotent α β γ` in `unipotentModThree`. -/
theorem mkUpperUnipotent_mem_unipotentModThree_iff (α β γ : EisensteinInt) :
    mkUpperUnipotent α β γ ∈ unipotentModThree ↔
      EisensteinInt.IsModThreeRep α ∧ EisensteinInt.IsModThreeRep β ∧
        EisensteinInt.IsModThreeRep γ := by
  rw [unipotentModThree_def, Set.mem_ofPred_eq]
  refine ⟨fun ⟨α', β', γ', hα', hβ', hγ', heq⟩ ↦ ?_, fun ⟨hα, hβ, hγ⟩ ↦ ⟨α, β, γ, hα, hβ, hγ, rfl⟩⟩
  obtain ⟨rfl, rfl, rfl⟩ := mkUpperUnipotent_inj.mp heq; exact ⟨hα', hβ', hγ'⟩
private theorem eq_mkUpperUnipotent_of_unipotent {R : Type*} [CommRing R]
    {M : SpecialLinearGroup (Fin 3) R}
    (hU : (M : Matrix (Fin 3) (Fin 3) R).BlockTriangular id)
    (hD : ∀ i : Fin 3, (M : Matrix (Fin 3) (Fin 3) R) i i = 1) :
    M = mkUpperUnipotent ((M : Matrix (Fin 3) (Fin 3) R) 0 1)
      ((M : Matrix (Fin 3) (Fin 3) R) 0 2) ((M : Matrix (Fin 3) (Fin 3) R) 1 2) := by
  obtain ⟨h10, h20, h21⟩ := (blockTriangular_id_iff_entries (M : Matrix (Fin 3) (Fin 3) R)).mp hU
  have h00 := hD 0; have h11 := hD 1; have h22 := hD 2
  apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [h10, h20, h21, h00, h11, h22]
private theorem modThree_eq_of_eq_add_dvd {x α c : EisensteinInt}
    (hα : EisensteinInt.IsModThreeRep α) (heq : x - α = c) (hc : (3 : EisensteinInt) ∣ c) :
    α = EisensteinInt.modThree x :=
  (EisensteinInt.existsUnique_modThreeRep x).unique ⟨hα, heq ▸ hc⟩
    ⟨EisensteinInt.isModThreeRep_modThree x, EisensteinInt.three_dvd_sub_modThree x⟩
/-- **Unique right unipotent factorization $M = u C$ ($u \in U(3), C \in \Gamma_\infty(3)$).** -/
theorem existsUnique_unipotentModThree_mul_gammaInftyThree
    {M : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hU : (M : Matrix (Fin 3) (Fin 3) EisensteinInt).BlockTriangular id)
    (hD : ∀ i : Fin 3, (M : Matrix (Fin 3) (Fin 3) EisensteinInt) i i = 1) :
    ∃! uC : SpecialLinearGroup (Fin 3) EisensteinInt × SpecialLinearGroup (Fin 3) EisensteinInt,
      uC.1 ∈ unipotentModThree ∧ uC.2 ∈ gammaInftyThree ∧ M = uC.1 * uC.2 := by
  let MM : Matrix (Fin 3) (Fin 3) EisensteinInt := M
  set x := MM 0 1; set y := MM 0 2; set z := MM 1 2
  have hM_eq : M = mkUpperUnipotent x y z := eq_mkUpperUnipotent_of_unipotent hU hD
  let α := EisensteinInt.modThree x; let γ := EisensteinInt.modThree z
  let β := EisensteinInt.modThree (y - α * (z - γ))
  let u := mkUpperUnipotent α β γ
  let C := mkUpperUnipotent (x - α) (y - α * (z - γ) - β) (z - γ)
  have hu : u ∈ unipotentModThree := (mkUpperUnipotent_mem_unipotentModThree_iff α β γ).mpr
    ⟨EisensteinInt.isModThreeRep_modThree _, EisensteinInt.isModThreeRep_modThree _,
      EisensteinInt.isModThreeRep_modThree _⟩
  have hC : C ∈ gammaInftyThree := (mkUpperUnipotent_mem_gammaInftyThree_iff _ _ _).mpr
    ⟨EisensteinInt.three_dvd_sub_modThree x,
      EisensteinInt.three_dvd_sub_modThree (y - α * (z - γ)),
      EisensteinInt.three_dvd_sub_modThree z⟩
  have hmul : M = u * C := by
    rw [hM_eq]; dsimp [u, C]; rw [mkUpperUnipotent_mul, mkUpperUnipotent_inj]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨(u, C), ⟨hu, hC, hmul⟩, ?_⟩
  rintro ⟨u', C'⟩ ⟨⟨α', β', γ', hα', hβ', hγ', rfl⟩, hC', hmul'⟩
  dsimp only at hC' hmul'
  obtain ⟨_, hC'U, hC'D⟩ := (mem_gammaInftyThree_iff_unipotent C').mp hC'
  have hC'_eq := eq_mkUpperUnipotent_of_unipotent hC'U hC'D
  obtain ⟨hc1, hc2, hc3⟩ := (mkUpperUnipotent_mem_gammaInftyThree_iff _ _ _).mp (hC'_eq ▸ hC')
  obtain ⟨hx_eq, hy_eq, hz_eq⟩ := mkUpperUnipotent_inj.mp
    (hM_eq.symm.trans (hmul'.trans (by rw [hC'_eq, mkUpperUnipotent_mul])))
  have hα_eq : α' = α := modThree_eq_of_eq_add_dvd hα' (by linear_combination hx_eq) hc1
  have hγ_eq : γ' = γ := modThree_eq_of_eq_add_dvd hγ' (by linear_combination hz_eq) hc3
  subst hα_eq hγ_eq
  have hc12_eq : (C' : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 2 = z - γ := by
    linear_combination -hz_eq
  have hβ_eq : β' = β := modThree_eq_of_eq_add_dvd hβ'
    (by linear_combination hy_eq + α * hc12_eq) hc2
  subst hβ_eq
  exact Prod.ext rfl (mul_left_cancel (hmul'.symm.trans hmul))
/-- **Unique left unipotent factorization $M = C u$ ($C \in \Gamma_\infty(3), u \in U(3)$).** -/
theorem existsUnique_gammaInftyThree_mul_unipotentModThree
    {M : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hU : (M : Matrix (Fin 3) (Fin 3) EisensteinInt).BlockTriangular id)
    (hD : ∀ i : Fin 3, (M : Matrix (Fin 3) (Fin 3) EisensteinInt) i i = 1) :
    ∃! Cu : SpecialLinearGroup (Fin 3) EisensteinInt × SpecialLinearGroup (Fin 3) EisensteinInt,
      Cu.1 ∈ gammaInftyThree ∧ Cu.2 ∈ unipotentModThree ∧ M = Cu.1 * Cu.2 := by
  let MM : Matrix (Fin 3) (Fin 3) EisensteinInt := M
  set x := MM 0 1; set y := MM 0 2; set z := MM 1 2
  have hM_eq : M = mkUpperUnipotent x y z := eq_mkUpperUnipotent_of_unipotent hU hD
  let α := EisensteinInt.modThree x; let γ := EisensteinInt.modThree z
  let β := EisensteinInt.modThree (y - (x - α) * γ)
  let C := mkUpperUnipotent (x - α) (y - (x - α) * γ - β) (z - γ)
  let u := mkUpperUnipotent α β γ
  have hC : C ∈ gammaInftyThree := (mkUpperUnipotent_mem_gammaInftyThree_iff _ _ _).mpr
    ⟨EisensteinInt.three_dvd_sub_modThree x,
      EisensteinInt.three_dvd_sub_modThree (y - (x - α) * γ),
      EisensteinInt.three_dvd_sub_modThree z⟩
  have hu : u ∈ unipotentModThree := (mkUpperUnipotent_mem_unipotentModThree_iff α β γ).mpr
    ⟨EisensteinInt.isModThreeRep_modThree _, EisensteinInt.isModThreeRep_modThree _,
      EisensteinInt.isModThreeRep_modThree _⟩
  have hmul : M = C * u := by
    rw [hM_eq]; dsimp [C, u]; rw [mkUpperUnipotent_mul, mkUpperUnipotent_inj]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨(C, u), ⟨hC, hu, hmul⟩, ?_⟩
  rintro ⟨C', u'⟩ ⟨hC', ⟨α', β', γ', hα', hβ', hγ', rfl⟩, hmul'⟩
  dsimp only at hC' hmul'
  obtain ⟨_, hC'U, hC'D⟩ := (mem_gammaInftyThree_iff_unipotent C').mp hC'
  have hC'_eq := eq_mkUpperUnipotent_of_unipotent hC'U hC'D
  obtain ⟨hc1, hc2, hc3⟩ := (mkUpperUnipotent_mem_gammaInftyThree_iff _ _ _).mp (hC'_eq ▸ hC')
  obtain ⟨hx_eq, hy_eq, hz_eq⟩ := mkUpperUnipotent_inj.mp
    (hM_eq.symm.trans (hmul'.trans (by rw [hC'_eq, mkUpperUnipotent_mul])))
  have hα_eq : α' = α := modThree_eq_of_eq_add_dvd hα' (by linear_combination hx_eq) hc1
  have hγ_eq : γ' = γ := modThree_eq_of_eq_add_dvd hγ' (by linear_combination hz_eq) hc3
  subst hα_eq hγ_eq
  have hc01_eq : (C' : Matrix (Fin 3) (Fin 3) EisensteinInt) 0 1 = x - α := by
    linear_combination -hx_eq
  have hβ_eq : β' = β := modThree_eq_of_eq_add_dvd hβ'
    (by linear_combination hy_eq + γ * hc01_eq) hc2
  subst hβ_eq
  exact Prod.ext (mul_right_cancel (hmul'.symm.trans hmul)) rfl
private theorem upperTriangular_mul_diag_apply {R : Type*} [CommRing R]
    {M N : Matrix (Fin 3) (Fin 3) R} (hM : M.BlockTriangular id) (hN : N.BlockTriangular id)
    (i : Fin 3) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hM hlt, zero_mul]
    · rw [hN hgt, mul_zero]
  · simp
private theorem unipotent_of_mem_unipotentModThree
    {u : SpecialLinearGroup (Fin 3) EisensteinInt} (hu : u ∈ unipotentModThree) :
    (u : Matrix (Fin 3) (Fin 3) EisensteinInt).BlockTriangular id ∧
      ∀ i : Fin 3, (u : Matrix (Fin 3) (Fin 3) EisensteinInt) i i = 1 := by
  rcases hu with ⟨α, β, γ, _, _, _, rfl⟩
  exact ⟨(blockTriangular_id_iff_entries _).mpr ⟨rfl, rfl, rfl⟩, fun i ↦ by fin_cases i <;> rfl⟩
private theorem blockTriangular_of_mem_diagonalThree
    {d : SpecialLinearGroup (Fin 3) EisensteinInt} (hd : d ∈ diagonalThree) :
    (d : Matrix (Fin 3) (Fin 3) EisensteinInt).BlockTriangular id := by
  have hd' : (d : Matrix (Fin 3) (Fin 3) EisensteinInt).IsDiag := hd
  exact fun _ _ hij ↦ hd' (ne_of_gt hij)
private theorem eq_of_diagonalThree_diag_eq {d d' : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hd : d ∈ diagonalThree) (hd' : d' ∈ diagonalThree)
    (hii : ∀ i : Fin 3,
      (d : Matrix (Fin 3) (Fin 3) EisensteinInt) i i =
        (d' : Matrix (Fin 3) (Fin 3) EisensteinInt) i i) : d = d' := by
  have hd₁ : (d : Matrix (Fin 3) (Fin 3) EisensteinInt).IsDiag := hd
  have hd₂ : (d' : Matrix (Fin 3) (Fin 3) EisensteinInt).IsDiag := hd'
  apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · exact hij ▸ hii i
  · rw [hd₁ hij, hd₂ hij]
/-- **Right Borel uniqueness $d u C = d' u' C' \iff d = d' \wedge u = u' \wedge C = C'$.** -/
theorem diagonalThree_mul_unipotentModThree_mul_gammaInftyThree_eq_iff
    {d d' u u' C C' : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hd : d ∈ diagonalThree) (hd' : d' ∈ diagonalThree)
    (hu : u ∈ unipotentModThree) (hu' : u' ∈ unipotentModThree)
    (hC : C ∈ gammaInftyThree) (hC' : C' ∈ gammaInftyThree) :
    d * u * C = d' * u' * C' ↔ d = d' ∧ u = u' ∧ C = C' := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  obtain ⟨huU, huD⟩ := unipotent_of_mem_unipotentModThree hu
  obtain ⟨hu'U, hu'D⟩ := unipotent_of_mem_unipotentModThree hu'
  obtain ⟨_, hCU, hCD⟩ := (mem_gammaInftyThree_iff_unipotent C).mp hC
  obtain ⟨_, hC'U, hC'D⟩ := (mem_gammaInftyThree_iff_unipotent C').mp hC'
  have hdU := blockTriangular_of_mem_diagonalThree hd
  have hd'U := blockTriangular_of_mem_diagonalThree hd'
  have hd_eq : d = d' := eq_of_diagonalThree_diag_eq hd hd' fun i ↦ by
    simpa [coe_mul, upperTriangular_mul_diag_apply hdU huU,
      upperTriangular_mul_diag_apply (Matrix.BlockTriangular.mul hdU huU) hCU,
      upperTriangular_mul_diag_apply hd'U hu'U,
      upperTriangular_mul_diag_apply (Matrix.BlockTriangular.mul hd'U hu'U) hC'U,
      huD i, hCD i, hu'D i, hC'D i] using
      congrArg (fun X : SpecialLinearGroup (Fin 3) EisensteinInt ↦
        (X : Matrix (Fin 3) (Fin 3) EisensteinInt) i i) h
  subst hd_eq
  have huC_eq : u * C = u' * C' := by simpa [mul_assoc] using h
  have hM_D : ∀ i : Fin 3, ((u * C : SpecialLinearGroup (Fin 3) EisensteinInt) :
      Matrix (Fin 3) (Fin 3) EisensteinInt) i i = 1 :=
    fun i ↦ by rw [coe_mul, upperTriangular_mul_diag_apply huU hCU, huD i, hCD i, mul_one]
  have hpair := (existsUnique_unipotentModThree_mul_gammaInftyThree
    (Matrix.BlockTriangular.mul huU hCU) hM_D).unique
    (y₁ := (u, C)) (y₂ := (u', C')) ⟨hu, hC, rfl⟩ ⟨hu', hC', huC_eq⟩
  exact ⟨rfl, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
/-- **Left Borel uniqueness $C u d = C' u' d' \iff C = C' \wedge u = u' \wedge d = d'$.** -/
theorem gammaInftyThree_mul_unipotentModThree_mul_diagonalThree_eq_iff
    {C C' u u' d d' : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hC : C ∈ gammaInftyThree) (hC' : C' ∈ gammaInftyThree)
    (hu : u ∈ unipotentModThree) (hu' : u' ∈ unipotentModThree)
    (hd : d ∈ diagonalThree) (hd' : d' ∈ diagonalThree) :
    C * u * d = C' * u' * d' ↔ C = C' ∧ u = u' ∧ d = d' := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  obtain ⟨huU, huD⟩ := unipotent_of_mem_unipotentModThree hu
  obtain ⟨hu'U, hu'D⟩ := unipotent_of_mem_unipotentModThree hu'
  obtain ⟨_, hCU, hCD⟩ := (mem_gammaInftyThree_iff_unipotent C).mp hC
  obtain ⟨_, hC'U, hC'D⟩ := (mem_gammaInftyThree_iff_unipotent C').mp hC'
  have hdU := blockTriangular_of_mem_diagonalThree hd
  have hd'U := blockTriangular_of_mem_diagonalThree hd'
  have hd_eq : d = d' := eq_of_diagonalThree_diag_eq hd hd' fun i ↦ by
    simpa [coe_mul, upperTriangular_mul_diag_apply hCU huU,
      upperTriangular_mul_diag_apply (Matrix.BlockTriangular.mul hCU huU) hdU,
      upperTriangular_mul_diag_apply hC'U hu'U,
      upperTriangular_mul_diag_apply (Matrix.BlockTriangular.mul hC'U hu'U) hd'U,
      hCD i, huD i, hC'D i, hu'D i] using
      congrArg (fun X : SpecialLinearGroup (Fin 3) EisensteinInt ↦
        (X : Matrix (Fin 3) (Fin 3) EisensteinInt) i i) h
  subst hd_eq
  have hCu_eq : C * u = C' * u' := mul_right_cancel h
  have hM_D : ∀ i : Fin 3, ((C * u : SpecialLinearGroup (Fin 3) EisensteinInt) :
      Matrix (Fin 3) (Fin 3) EisensteinInt) i i = 1 :=
    fun i ↦ by rw [coe_mul, upperTriangular_mul_diag_apply hCU huU, hCD i, huD i, mul_one]
  have hpair := (existsUnique_gammaInftyThree_mul_unipotentModThree
    (Matrix.BlockTriangular.mul hCU huU) hM_D).unique
    (y₁ := (C, u)) (y₂ := (C', u')) ⟨hC, hu, rfl⟩ ⟨hC', hu', hCu_eq⟩
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair, rfl⟩
/-- Every upper-triangular matrix $B \in \mathrm{SL}_3(\mathbb{Z}[\omega])$ factors as
$B = d u C$ with $d \in D(3)$, $u \in U(3)$, and $C \in \Gamma_\infty(3)$. -/
theorem exists_upperTriangularSL3_eq_borel_right
    {B : SpecialLinearGroup (Fin 3) EisensteinInt} (hB : B ∈ upperTriangularSL3) :
    ∃ d u C : SpecialLinearGroup (Fin 3) EisensteinInt,
      d ∈ diagonalThree ∧ u ∈ unipotentModThree ∧ C ∈ gammaInftyThree ∧ B = d * u * C := by
  let MB : Matrix (Fin 3) (Fin 3) EisensteinInt := B
  have hBU : MB.BlockTriangular id := hB
  set p := MB 0 0; set q := MB 1 1; set r := MB 2 2
  have hpqr : p * q * r = 1 := by
    have hd : MB.det = 1 := B.det_coe
    rw [det_of_isUpperTriangular hBU, Fin.prod_univ_three] at hd; exact hd
  let d := mkDiagonalThree p q r hpqr
  have hdM : d ∈ upperTriangularSL3 :=
    blockTriangular_of_mem_diagonalThree (mkDiagonalThree_mem_diagonalThree p q r hpqr)
  let M := d⁻¹ * B
  have hMU : (M : Matrix (Fin 3) (Fin 3) EisensteinInt).BlockTriangular id :=
    upperTriangularSL3.mul_mem (upperTriangularSL3.inv_mem hdM) hB
  have hMD : ∀ i : Fin 3, (M : Matrix (Fin 3) (Fin 3) EisensteinInt) i i = 1 := fun i ↦ by
    have h1 := congrArg (fun X : SpecialLinearGroup (Fin 3) EisensteinInt ↦
      (X : Matrix (Fin 3) (Fin 3) EisensteinInt) i i) (mul_inv_cancel d)
    rw [coe_mul, upperTriangular_mul_diag_apply hdM (upperTriangularSL3.inv_mem hdM),
      coe_one, Matrix.one_apply_eq] at h1
    have hdi : (d : Matrix (Fin 3) (Fin 3) EisensteinInt) i i = MB i i := by fin_cases i <;> rfl
    rw [coe_mul, upperTriangular_mul_diag_apply (upperTriangularSL3.inv_mem hdM) hBU, ← hdi,
      mul_comm, h1]
  obtain ⟨⟨u, C⟩, ⟨hu, hC, hM_eq⟩, _⟩ := existsUnique_unipotentModThree_mul_gammaInftyThree hMU hMD
  exact ⟨d, u, C, mkDiagonalThree_mem_diagonalThree p q r hpqr, hu, hC,
    by rw [← mul_inv_cancel_left d B, show d⁻¹ * B = M from rfl, hM_eq, mul_assoc]⟩


/-- Every diagonal matrix in $D(3)$ is upper triangular. -/
theorem diagonalThree_mem_upperTriangularSL3
    {d : SpecialLinearGroup (Fin 3) EisensteinInt} (hd : d ∈ diagonalThree) :
    d ∈ upperTriangularSL3 := by
  have hd' : (d : Matrix (Fin 3) (Fin 3) EisensteinInt).IsDiag := (mem_diagonalThree_iff d).mp hd
  exact (mem_upperTriangularSL3_iff d).mpr fun _ _ hij ↦ hd' (ne_of_gt hij)
/-- Every modulo-$3$ unipotent matrix in $U(3)$ is upper triangular. -/
theorem unipotentModThree_mem_upperTriangularSL3
    {u : SpecialLinearGroup (Fin 3) EisensteinInt} (hu : u ∈ unipotentModThree) :
    u ∈ upperTriangularSL3 := by
  rw [unipotentModThree_def, Set.mem_ofPred_eq] at hu
  rcases hu with ⟨_, _, _, _, _, _, rfl⟩
  exact (mem_upperTriangularSL3_iff_entries _).mpr ⟨rfl, rfl, rfl⟩
/-- Every right Borel product $d u C$ with $d \in D(3)$, $u \in U(3)$, $C \in \Gamma_\infty(3)$ is
upper triangular. -/
theorem rightBorel_mem_upperTriangularSL3 {d u C : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hd : d ∈ diagonalThree) (hu : u ∈ unipotentModThree) (hC : C ∈ gammaInftyThree) :
    d * u * C ∈ upperTriangularSL3 :=
  upperTriangularSL3.mul_mem
    (upperTriangularSL3.mul_mem (diagonalThree_mem_upperTriangularSL3 hd)
      (unipotentModThree_mem_upperTriangularSL3 hu))
    ((mem_gammaInftyThree_iff C).mp hC).2
/-- Every left Borel product $C u d$ with $C \in \Gamma_\infty(3)$, $u \in U(3)$, $d \in D(3)$ is
upper triangular. -/
theorem leftBorel_mem_upperTriangularSL3 {C u d : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hC : C ∈ gammaInftyThree) (hu : u ∈ unipotentModThree) (hd : d ∈ diagonalThree) :
    C * u * d ∈ upperTriangularSL3 :=
  upperTriangularSL3.mul_mem
    (upperTriangularSL3.mul_mem ((mem_gammaInftyThree_iff C).mp hC).2
      (unipotentModThree_mem_upperTriangularSL3 hu))
    (diagonalThree_mem_upperTriangularSL3 hd)
/-- The first adjugate $\Upsilon^1$ preserves the upper-triangular subgroup of
$\mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
theorem upsilonOne_mem_upperTriangularSL3
    {B : SpecialLinearGroup (Fin 3) EisensteinInt} (hB : B ∈ upperTriangularSL3) :
    upsilonOne B ∈ upperTriangularSL3 := by
  obtain ⟨h10, h20, h21⟩ := (mem_upperTriangularSL3_iff_entries B).mp hB
  rw [mem_upperTriangularSL3_iff_entries]; simp [h10, h20, h21]
/-- Applying $\Upsilon^1$ to a left Borel product $C u d$ yields an upper-triangular matrix. -/
theorem upsilonOne_leftBorel_mem_upperTriangularSL3
    {C u d : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hC : C ∈ gammaInftyThree) (hu : u ∈ unipotentModThree) (hd : d ∈ diagonalThree) :
    upsilonOne (C * u * d) ∈ upperTriangularSL3 :=
  upsilonOne_mem_upperTriangularSL3 (leftBorel_mem_upperTriangularSL3 hC hu hd)
/-- Equality of $\Upsilon^1(C u d)$ and $\Upsilon^1(C' u' d')$ forces $C = C'$, $u = u'$, and
$d = d'$. -/
theorem leftBorel_eq_of_upsilonOne_eq
    {C C' u u' d d' : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hC : C ∈ gammaInftyThree) (hC' : C' ∈ gammaInftyThree)
    (hu : u ∈ unipotentModThree) (hu' : u' ∈ unipotentModThree)
    (hd : d ∈ diagonalThree) (hd' : d' ∈ diagonalThree)
    (hEq : upsilonOne (C * u * d) = upsilonOne (C' * u' * d')) :
    C = C' ∧ u = u' ∧ d = d' := by
  have h2 := congrArg upsilonOne hEq
  rw [upsilonOne_upsilonOne, upsilonOne_upsilonOne] at h2
  exact (gammaInftyThree_mul_unipotentModThree_mul_diagonalThree_eq_iff
    hC hC' hu hu' hd hd').mp h2
/-- The second wedge product $\Lambda^2$ preserves the upper-triangular subgroup of
$\mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
theorem wedgeTwo_mem_upperTriangularSL3
    {B : SpecialLinearGroup (Fin 3) EisensteinInt} (hB : B ∈ upperTriangularSL3) :
    wedgeTwo B ∈ upperTriangularSL3 := by
  have hBU := (mem_upperTriangularSL3_iff B).mp hB
  exact (mem_upperTriangularSL3_iff _).mpr fun i j hij ↦
    Matrix.wedgeTwo_upperTriangular (fun _ _ hlt ↦ hBU hlt) i j hij
/-- Every diagonal entry of an upper-triangular matrix in $\mathrm{SL}_3(\mathbb{Z}[\omega])$ is
nonzero. -/
theorem diag_ne_zero_of_mem_upperTriangularSL3
    {B : SpecialLinearGroup (Fin 3) EisensteinInt} (hB : B ∈ upperTriangularSL3) (i : Fin 3) :
    (B : Matrix (Fin 3) (Fin 3) EisensteinInt) i i ≠ 0 := by
  have hdet : ∏ k : Fin 3, (B : Matrix (Fin 3) (Fin 3) EisensteinInt) k k = 1 :=
    (det_of_isUpperTriangular ((mem_upperTriangularSL3_iff B).mp hB)).symm.trans B.det_coe
  exact fun h0 ↦ one_ne_zero (hdet.symm.trans (Finset.prod_eq_zero
    (f := fun k : Fin 3 ↦ (B : Matrix (Fin 3) (Fin 3) EisensteinInt) k k) (Finset.mem_univ i) h0))
/-- Every upper-triangular matrix $B \in \mathrm{SL}_3(\mathbb{Z}[\omega])$ factors as $B = C u d$
with $C \in \Gamma_\infty(3)$, $u \in U(3)$, and $d \in D(3)$. -/
theorem exists_left_borel_of_upperTriangularSL3
    {B : SpecialLinearGroup (Fin 3) EisensteinInt} (hB : B ∈ upperTriangularSL3) :
    ∃ C u d : SpecialLinearGroup (Fin 3) EisensteinInt,
      C ∈ gammaInftyThree ∧ u ∈ unipotentModThree ∧ d ∈ diagonalThree ∧ B = C * u * d := by
  let MB : Matrix (Fin 3) (Fin 3) EisensteinInt := B
  have hBU : MB.BlockTriangular id := (mem_upperTriangularSL3_iff B).mp hB
  have hpqr : MB 0 0 * MB 1 1 * MB 2 2 = 1 := by
    have hd : MB.det = 1 := B.det_coe
    rwa [det_of_isUpperTriangular hBU, Fin.prod_univ_three] at hd
  let d := mkDiagonalThree (MB 0 0) (MB 1 1) (MB 2 2) hpqr
  have hd_diag : d ∈ diagonalThree := mkDiagonalThree_mem_diagonalThree _ _ _ hpqr
  have hdU : d ∈ upperTriangularSL3 := diagonalThree_mem_upperTriangularSL3 hd_diag
  let M := B * d⁻¹
  have hMU : (M : Matrix (Fin 3) (Fin 3) EisensteinInt).BlockTriangular id :=
    (mem_upperTriangularSL3_iff M).mp
      (upperTriangularSL3.mul_mem hB (upperTriangularSL3.inv_mem hdU))
  have hdU_blk : (d : Matrix (Fin 3) (Fin 3) EisensteinInt).BlockTriangular id :=
    (mem_upperTriangularSL3_iff d).mp hdU
  have hMD : ∀ i : Fin 3, (M : Matrix (Fin 3) (Fin 3) EisensteinInt) i i = 1 := fun i ↦ by
    have hii := congrArg (fun X : SpecialLinearGroup (Fin 3) EisensteinInt ↦
      (X : Matrix (Fin 3) (Fin 3) EisensteinInt) i i) (inv_mul_cancel_right B d)
    have hdiag_mul : ((M * d : SpecialLinearGroup (Fin 3) EisensteinInt) :
        Matrix (Fin 3) (Fin 3) EisensteinInt) i i =
        (M : Matrix (Fin 3) (Fin 3) EisensteinInt) i i *
          (d : Matrix (Fin 3) (Fin 3) EisensteinInt) i i := by
      rw [coe_mul, Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hMU hlt, zero_mul]
        · rw [hdU_blk hgt, mul_zero]
      · simp
    have hdi : (d : Matrix (Fin 3) (Fin 3) EisensteinInt) i i = MB i i := by fin_cases i <;> rfl
    rw [hdiag_mul, hdi] at hii
    exact mul_right_cancel₀ (diag_ne_zero_of_mem_upperTriangularSL3 hB i)
      (hii.trans (one_mul _).symm)
  obtain ⟨⟨C, u⟩, ⟨hC, hu, hM_eq⟩, _⟩ := existsUnique_gammaInftyThree_mul_unipotentModThree hMU hMD
  exact ⟨C, u, d, hC, hu, hd_diag,
    by rw [← inv_mul_cancel_right B d, show B * d⁻¹ = M from rfl, hM_eq]⟩

end SpecialLinearGroup
end Matrix

end Papers.arxiv_2306_12615

end
