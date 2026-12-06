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

public import PaperLib.AlgebraicGeometry.EllipticCurve.EisensteinCM
public import Papers.arxiv_2306_12615.WedgeMatrix

/-!
# Block Embeddings, the Bump–Hoffstein Involution, and Special Linear Lifts

This module formalizes the $2 \times 2$ block embeddings $\varphi_1, \varphi_2$, the Bump–Hoffstein
involution ${}^\iota A = J (A^{-1})^{\mathsf{T}} J$, the $\mathrm{SL}_3(R)$ lifts of $\Lambda^2$
and $\Upsilon^1$, and the block-interchange identities for $\Lambda^2(\varphi_i(y))$ from Section 2
and Theorem 3.1 of Yao Ming Chan, *Wedge product matrices and orbits of principal congruence
subgroups* (`arXiv:2306.12615`, `main.tex`).

## Main declarations

* `Papers.arxiv_2306_12615.Matrix.phiOne`, `Papers.arxiv_2306_12615.Matrix.phiTwo`,
  `Papers.arxiv_2306_12615.Matrix.wedgeTwo_phiOne_eq_phiTwo_iff`,
  `Papers.arxiv_2306_12615.Matrix.wedgeTwo_phiTwo_eq_phiOne_iff`: matrix-level $2 \times 2$ block
  embeddings and sharp $\det(y) = 1$ criteria for $\Lambda^2(\varphi_1(y)) = \varphi_2(y)$ and
  $\Lambda^2(\varphi_2(y)) = \varphi_1(y)$.
* `Papers.arxiv_2306_12615.Matrix.GeneralLinearGroup.bumpHoffsteinInvolution`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.bumpHoffsteinInvolution`,
  `Matrix.SpecialLinearGroup.wedgeTwo_eq_altDiagThree_mul_bumpHoffsteinInvolution`,
  `Matrix.SpecialLinearGroup.wedgeTwo_bottom_row_bumpHoffsteinInvolution`:
  Bump–Hoffstein involution ${}^\iota A$ on $\mathrm{GL}_3(R)$ and $\mathrm{SL}_3(R)$ and
  conjugation link to $\Lambda^2(A)$.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.wedgeTwo`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.upsilonOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.phiOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.phiTwo`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.wedgeTwo_phiOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.wedgeTwo_phiTwo`: $\mathrm{SL}_3(R)$ and
  $\mathrm{SL}_2(R)$ lifts, $\Upsilon^1$ inversion formulas, and block-interchange identities.
* `Papers.arxiv_2306_12615.Matrix.exists_nonsingular_counterexample_lemma_wedge_two`,
  `Papers.arxiv_2306_12615.Matrix.exists_unit_det_counterexample_lemma_wedge_two`,
  `Papers.arxiv_2306_12615.Matrix.erratum_lemma_wedge_two_part_two_false`,
  `Papers.arxiv_2306_12615.Matrix.erratum_lemma_wedge_two_part_three_false`: counterexamples on
  $M_{2 \times 2}(\mathbb{Z}[\omega])$ when $\det(y) \ne 1$.

## Source correspondence

* Subsection 2.1 (Remark 2.4 & Eq. (2.8), lines 605–638):
  `Matrix.GeneralLinearGroup.bumpHoffsteinInvolution`,
  `Matrix.SpecialLinearGroup.bumpHoffsteinInvolution`,
  `Matrix.SpecialLinearGroup.wedgeTwo_eq_altDiagThree_mul_bumpHoffsteinInvolution`,
  `Matrix.SpecialLinearGroup.wedgeTwo_bottom_row_bumpHoffsteinInvolution`.
* Subsection 2.2 (lines 661–684) & Subsection 3.1 (lines 1309–1316): $\varphi_1, \varphi_2$ ->
  `Matrix.phiOne`, `Matrix.phiTwo`, `Matrix.SpecialLinearGroup.phiOne`,
  `Matrix.SpecialLinearGroup.phiTwo`, `Matrix.SpecialLinearGroup.upsilonOne_phiOne_inv`,
  `Matrix.SpecialLinearGroup.upsilonOne_phiTwo_inv`.
* Subsection 2.3 (Lemma 2.6, lines 919–927):
  `Matrix.SpecialLinearGroup.wedgeTwo_mul`,
  `Matrix.SpecialLinearGroup.wedgeTwo_phiOne`, `Matrix.SpecialLinearGroup.wedgeTwo_phiTwo`,
  `Matrix.wedgeTwo_phiOne_eq_phiTwo_iff`, `Matrix.wedgeTwo_phiTwo_eq_phiOne_iff`.

## Formalization Notes

* Statement discrepancy in Lemma 2.6 (`main.tex`, lines 919–927): parts (2)–(3) quantify over
  all $y \in M_{2 \times 2}(\mathfrak{o})$, whereas
  $(\Lambda^2(\varphi_1(y)))_{0,0} = \det(y)$ and $(\Lambda^2(\varphi_2(y)))_{2,2} = \det(y)$, so
  both identities hold if and only if $\det(y) = 1$ (`Matrix.wedgeTwo_phiOne_eq_phiTwo_iff`,
  `Matrix.wedgeTwo_phiTwo_eq_phiOne_iff`; counterexamples for $\det(y) \ne 1$ in
  `Matrix.erratum_lemma_wedge_two_part_two_false`,
  `Matrix.erratum_lemma_wedge_two_part_three_false`,
  `Matrix.exists_nonsingular_counterexample_lemma_wedge_two`, and
  `Matrix.exists_unit_det_counterexample_lemma_wedge_two`; repaired on $\mathrm{SL}_2(R)$ in
  `Matrix.SpecialLinearGroup.wedgeTwo_phiOne` and `Matrix.SpecialLinearGroup.wedgeTwo_phiTwo`).
-/

public section

namespace Papers.arxiv_2306_12615

namespace Matrix

open _root_.Matrix

/-! ### Block embeddings $\varphi_1, \varphi_2$ at the matrix level -/

section BlockEmbeddings

variable {R : Type*} [CommRing R]

/-- Upper-left $2 \times 2$ block embedding $\varphi_1 : M_{2 \times 2}(R) \to M_{3 \times 3}(R)$
placing `y` in rows/columns `{0, 1}` and `1` at `(2, 2)`. -/
@[expose,
  nolint defsWithUnderscore] def phiOne (y : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![y 0 0, y 0 1, 0], ![y 1 0, y 1 1, 0], ![0, 0, 1]]

/-- Definitional equation for `Matrix.phiOne`. -/
theorem phiOne_def (y : Matrix (Fin 2) (Fin 2) R) :
    phiOne y = Matrix.of ![![y 0 0, y 0 1, 0], ![y 1 0, y 1 1, 0], ![0, 0, 1]] := rfl

/-- Lower-right $2 \times 2$ block embedding $\varphi_2 : M_{2 \times 2}(R) \to M_{3 \times 3}(R)$
placing `1` at `(0, 0)` and `y` in rows/columns `{1, 2}`. -/
@[expose,
  nolint defsWithUnderscore] def phiTwo (y : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, 0, 0], ![0, y 0 0, y 0 1], ![0, y 1 0, y 1 1]]

/-- Definitional equation for `Matrix.phiTwo`. -/
theorem phiTwo_def (y : Matrix (Fin 2) (Fin 2) R) :
    phiTwo y = Matrix.of ![![1, 0, 0], ![0, y 0 0, y 0 1], ![0, y 1 0, y 1 1]] := rfl

section PhiEntries
variable (y : Matrix (Fin 2) (Fin 2) R)
@[simp, grind =] theorem phiOne_zero_zero : phiOne y 0 0 = y 0 0 := rfl
@[simp, grind =] theorem phiOne_zero_one : phiOne y 0 1 = y 0 1 := rfl
@[simp, grind =] theorem phiOne_zero_two : phiOne y 0 2 = 0 := rfl
@[simp, grind =] theorem phiOne_one_zero : phiOne y 1 0 = y 1 0 := rfl
@[simp, grind =] theorem phiOne_one_one : phiOne y 1 1 = y 1 1 := rfl
@[simp, grind =] theorem phiOne_one_two : phiOne y 1 2 = 0 := rfl
@[simp, grind =] theorem phiOne_two_zero : phiOne y 2 0 = 0 := rfl
@[simp, grind =] theorem phiOne_two_one : phiOne y 2 1 = 0 := rfl
@[simp, grind =] theorem phiOne_two_two : phiOne y 2 2 = 1 := rfl
@[simp, grind =] theorem phiTwo_zero_zero : phiTwo y 0 0 = 1 := rfl
@[simp, grind =] theorem phiTwo_zero_one : phiTwo y 0 1 = 0 := rfl
@[simp, grind =] theorem phiTwo_zero_two : phiTwo y 0 2 = 0 := rfl
@[simp, grind =] theorem phiTwo_one_zero : phiTwo y 1 0 = 0 := rfl
@[simp, grind =] theorem phiTwo_one_one : phiTwo y 1 1 = y 0 0 := rfl
@[simp, grind =] theorem phiTwo_one_two : phiTwo y 1 2 = y 0 1 := rfl
@[simp, grind =] theorem phiTwo_two_zero : phiTwo y 2 0 = 0 := rfl
@[simp, grind =] theorem phiTwo_two_one : phiTwo y 2 1 = y 1 0 := rfl
@[simp, grind =] theorem phiTwo_two_two : phiTwo y 2 2 = y 1 1 := rfl
end PhiEntries

@[simp] theorem phiOne_one : phiOne (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem phiTwo_one : phiTwo (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Multiplicativity of the upper-left block embedding `Matrix.phiOne`. -/
theorem phiOne_mul (x y : Matrix (Fin 2) (Fin 2) R) : phiOne (x * y) = phiOne x * phiOne y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiOne, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-- Multiplicativity of the lower-right block embedding `Matrix.phiTwo`. -/
theorem phiTwo_mul (x y : Matrix (Fin 2) (Fin 2) R) : phiTwo (x * y) = phiTwo x * phiTwo y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiTwo, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-- `Matrix.phiOne` preserves determinants: $\det(\varphi_1(y)) = \det(y)$. -/
@[simp] theorem det_phiOne (y : Matrix (Fin 2) (Fin 2) R) : (phiOne y).det = y.det := by
  simp [phiOne, det_fin_three, det_fin_two]

/-- `Matrix.phiTwo` preserves determinants: $\det(\varphi_2(y)) = \det(y)$. -/
@[simp] theorem det_phiTwo (y : Matrix (Fin 2) (Fin 2) R) : (phiTwo y).det = y.det := by
  simp [phiTwo, det_fin_three, det_fin_two]

/-- `Matrix.phiOne` is injective on $M_{2 \times 2}(R)$. -/
theorem phiOne_injective : Function.Injective (phiOne (R := R)) := fun _ _ h ↦ by
  ext i j; fin_cases i <;> fin_cases j
  · exact congr($h 0 0)
  · exact congr($h 0 1)
  · exact congr($h 1 0)
  · exact congr($h 1 1)

/-- `Matrix.phiTwo` is injective on $M_{2 \times 2}(R)$. -/
theorem phiTwo_injective : Function.Injective (phiTwo (R := R)) := fun _ _ h ↦ by
  ext i j; fin_cases i <;> fin_cases j
  · exact congr($h 1 1)
  · exact congr($h 1 2)
  · exact congr($h 2 1)
  · exact congr($h 2 2)

@[simp] theorem phiOne_inj {x y : Matrix (Fin 2) (Fin 2) R} : phiOne x = phiOne y ↔ x = y :=
  phiOne_injective.eq_iff

@[simp] theorem phiTwo_inj {x y : Matrix (Fin 2) (Fin 2) R} : phiTwo x = phiTwo y ↔ x = y :=
  phiTwo_injective.eq_iff

/-- Exact interaction $\Upsilon^1(\varphi_1(y)) = \varphi_2(\mathrm{adj}(y))$ on
$M_{2 \times 2}(R)$. -/
theorem upsilonOne_phiOne_eq_phiTwo_adjugate (y : Matrix (Fin 2) (Fin 2) R) :
    upsilonOne (phiOne y) = phiTwo y.adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

/-- Exact interaction $\Upsilon^1(\varphi_2(y)) = \varphi_1(\mathrm{adj}(y))$ on
$M_{2 \times 2}(R)$. -/
theorem upsilonOne_phiTwo_eq_phiOne_adjugate (y : Matrix (Fin 2) (Fin 2) R) :
    upsilonOne (phiTwo y) = phiOne y.adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

/-- Exact formula for $\Lambda^2(\varphi_1(y))$ over any commutative ring. -/
theorem wedgeTwo_phiOne_eq (y : Matrix (Fin 2) (Fin 2) R) :
    wedgeTwo (phiOne y) = Matrix.of ![![y.det, 0, 0], ![0, y 0 0, y 0 1], ![0, y 1 0, y 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [det_fin_two]

/-- Exact formula for $\Lambda^2(\varphi_2(y))$ over any commutative ring. -/
theorem wedgeTwo_phiTwo_eq (y : Matrix (Fin 2) (Fin 2) R) :
    wedgeTwo (phiTwo y) = Matrix.of ![![y 0 0, y 0 1, 0], ![y 1 0, y 1 1, 0], ![0, 0, y.det]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [det_fin_two]

/-- **Sharp matrix-level criterion for $\Lambda^2(\varphi_1(y)) = \varphi_2(y)$.** Over any
commutative ring $R$, `wedgeTwo (phiOne y) = phiTwo y` holds if and only if `y.det = 1`. -/
@[simp, grind =] theorem wedgeTwo_phiOne_eq_phiTwo_iff (y : Matrix (Fin 2) (Fin 2) R) :
    wedgeTwo (phiOne y) = phiTwo y ↔ y.det = 1 := by
  refine ⟨fun h ↦ ?_, fun hdet ↦ by rw [wedgeTwo_phiOne_eq, hdet, phiTwo_def]⟩
  have h00 := congr($h 0 0); rw [wedgeTwo_phiOne_eq] at h00; exact h00

/-- **Sharp matrix-level criterion for $\Lambda^2(\varphi_2(y)) = \varphi_1(y)$.** Over any
commutative ring $R$, `wedgeTwo (phiTwo y) = phiOne y` holds if and only if `y.det = 1`. -/
@[simp, grind =] theorem wedgeTwo_phiTwo_eq_phiOne_iff (y : Matrix (Fin 2) (Fin 2) R) :
    wedgeTwo (phiTwo y) = phiOne y ↔ y.det = 1 := by
  refine ⟨fun h ↦ ?_, fun hdet ↦ by rw [wedgeTwo_phiTwo_eq, hdet, phiOne_def]⟩
  have h22 := congr($h 2 2); rw [wedgeTwo_phiTwo_eq] at h22; exact h22

end BlockEmbeddings

/-! ### Bump–Hoffstein involution on $\mathrm{GL}_3(R)$ -/

namespace GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R]

/-- The Bump–Hoffstein involution ${}^\iota A = J (A^{-1})^{\mathsf{T}} J$ as a multiplicative
group automorphism of $\mathrm{GL}_3(R)$, where $J = \mathrm{antiDiagThree}\,R$. -/
@[nolint defsWithUnderscore] def bumpHoffsteinInvolution : GL (Fin 3) R ≃* GL (Fin 3) R :=
  ((MulEquiv.inv' (GL (Fin 3) R)).trans
    (_root_.Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 3)).symm).trans
    (MulAut.conj ⟨antiDiagThree R, antiDiagThree R,
      antiDiagThree_mul_self, antiDiagThree_mul_self⟩)

@[simp] theorem coe_bumpHoffsteinInvolution (A : GL (Fin 3) R) :
    (bumpHoffsteinInvolution A : Matrix (Fin 3) (Fin 3) R) =
      antiDiagThree R * (↑A⁻¹ : Matrix (Fin 3) (Fin 3) R)ᵀ * antiDiagThree R := by rfl

/-- The Bump–Hoffstein automorphism on $\mathrm{GL}_3(R)$ is involutive. -/
@[simp] theorem bumpHoffsteinInvolution_bumpHoffsteinInvolution (A : GL (Fin 3) R) :
    bumpHoffsteinInvolution (bumpHoffsteinInvolution A) = A := by
  apply Units.ext
  rw [coe_bumpHoffsteinInvolution, ← map_inv, coe_bumpHoffsteinInvolution, inv_inv,
    transpose_mul, transpose_mul, transpose_transpose, antiDiagThree_transpose]
  calc
    antiDiagThree R * (antiDiagThree R * ((A : Matrix (Fin 3) (Fin 3) R) * antiDiagThree R)) *
        antiDiagThree R
      = (antiDiagThree R * antiDiagThree R) * A * (antiDiagThree R * antiDiagThree R) := by
          simp only [Matrix.mul_assoc]
    _ = A := by rw [antiDiagThree_mul_self, Matrix.one_mul, Matrix.mul_one]

@[simp] theorem bumpHoffsteinInvolution_symm :
    (bumpHoffsteinInvolution : GL (Fin 3) R ≃* GL (Fin 3) R).symm = bumpHoffsteinInvolution := by
  ext A : 1
  exact bumpHoffsteinInvolution.injective
    (by simp [bumpHoffsteinInvolution_bumpHoffsteinInvolution])

@[simp] theorem det_bumpHoffsteinInvolution (A : GL (Fin 3) R) :
    _root_.Matrix.GeneralLinearGroup.det (bumpHoffsteinInvolution A) =
      (_root_.Matrix.GeneralLinearGroup.det A)⁻¹ := by
  ext; simp [det_mul, det_transpose]

end GeneralLinearGroup

/-! ### Lifts to $\mathrm{SL}_3(R)$, Bump–Hoffstein conjugation, and $\varphi_1, \varphi_2$ -/

namespace SpecialLinearGroup

open _root_.Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The second wedge product lifted as a group endomorphism
$\Lambda^2 : \mathrm{SL}_3(R) \to \mathrm{SL}_3(R)$. -/
@[expose,
  nolint defsWithUnderscore]
def wedgeTwo : SpecialLinearGroup (Fin 3) R →* SpecialLinearGroup (Fin 3) R where
  toFun A :=
    ⟨Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) R), by
      rw [Matrix.det_wedgeTwo, A.det_coe, one_pow]⟩
  map_one' := by apply Subtype.ext; exact Matrix.wedgeTwo_one
  map_mul' A B := by
    apply Subtype.ext
    exact Matrix.wedgeTwo_mul (A : Matrix (Fin 3) (Fin 3) R) (B : Matrix (Fin 3) (Fin 3) R)

@[simp] theorem coe_wedgeTwo (A : SpecialLinearGroup (Fin 3) R) :
    ((SpecialLinearGroup.wedgeTwo A : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) := rfl

/-- Multiplicativity of $\Lambda^2$ on $\mathrm{SL}_3(R)$:
$\Lambda^2(A B) = \Lambda^2(A)\,\Lambda^2(B)$. -/
theorem wedgeTwo_mul (A B : SpecialLinearGroup (Fin 3) R) :
    SpecialLinearGroup.wedgeTwo (A * B) =
      SpecialLinearGroup.wedgeTwo A * SpecialLinearGroup.wedgeTwo B :=
  map_mul SpecialLinearGroup.wedgeTwo A B

/-- The first adjugate $\Upsilon^1$ lifted as an involutive anti-automorphism of
$\mathrm{SL}_3(R)$. -/
@[expose,
  nolint defsWithUnderscore]
def upsilonOne (A : SpecialLinearGroup (Fin 3) R) : SpecialLinearGroup (Fin 3) R :=
  ⟨Matrix.upsilonOne (A : Matrix (Fin 3) (Fin 3) R), by rw [Matrix.det_upsilonOne, A.det_coe]⟩

@[simp] theorem coe_upsilonOne (A : SpecialLinearGroup (Fin 3) R) :
    ((SpecialLinearGroup.upsilonOne A : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      Matrix.upsilonOne (A : Matrix (Fin 3) (Fin 3) R) := rfl

/-- $\Upsilon^1(A B) = \Upsilon^1(B)\,\Upsilon^1(A)$ in $\mathrm{SL}_3(R)$. -/
theorem upsilonOne_mul (A B : SpecialLinearGroup (Fin 3) R) :
    SpecialLinearGroup.upsilonOne (A * B) =
      SpecialLinearGroup.upsilonOne B * SpecialLinearGroup.upsilonOne A := by
  apply Subtype.ext
  exact Matrix.upsilonOne_mul (A : Matrix (Fin 3) (Fin 3) R) (B : Matrix (Fin 3) (Fin 3) R)

@[simp] theorem upsilonOne_one :
    SpecialLinearGroup.upsilonOne (1 : SpecialLinearGroup (Fin 3) R) = 1 := by
  apply Subtype.ext; exact Matrix.upsilonOne_one

@[simp] theorem upsilonOne_upsilonOne (A : SpecialLinearGroup (Fin 3) R) :
    SpecialLinearGroup.upsilonOne (SpecialLinearGroup.upsilonOne A) = A := by
  apply Subtype.ext; exact Matrix.upsilonOne_upsilonOne (A : Matrix (Fin 3) (Fin 3) R)

/-- `SpecialLinearGroup.upsilonOne` is bijective on $\mathrm{SL}_3(R)$. -/
theorem upsilonOne_bijective : Function.Bijective (SpecialLinearGroup.upsilonOne (R := R)) :=
  Function.Involutive.bijective upsilonOne_upsilonOne

/-- For $A \in \mathrm{SL}_3(R)$, the group inverse of $\Lambda^2(A)$ equals $\Upsilon^1(A)$. -/
theorem wedgeTwo_inv_eq_upsilonOne (A : SpecialLinearGroup (Fin 3) R) :
    (SpecialLinearGroup.wedgeTwo A)⁻¹ = SpecialLinearGroup.upsilonOne A := by
  apply inv_eq_of_mul_eq_one_right; apply Subtype.ext
  simp [Matrix.wedgeTwo_mul_upsilonOne, A.det_coe]

/-- For $A \in \mathrm{SL}_3(R)$, the group inverse of $\Upsilon^1(A)$ equals $\Lambda^2(A)$. -/
theorem upsilonOne_inv_eq_wedgeTwo (A : SpecialLinearGroup (Fin 3) R) :
    (SpecialLinearGroup.upsilonOne A)⁻¹ = SpecialLinearGroup.wedgeTwo A := by
  rw [← wedgeTwo_inv_eq_upsilonOne, inv_inv]

@[simp] theorem upsilonOne_inv (A : SpecialLinearGroup (Fin 3) R) :
    SpecialLinearGroup.upsilonOne A⁻¹ = (SpecialLinearGroup.upsilonOne A)⁻¹ := by
  rw [upsilonOne_inv_eq_wedgeTwo]; apply Subtype.ext
  exact Matrix.upsilonOne_adjugate_eq_wedgeTwo (A : Matrix (Fin 3) (Fin 3) R)

private theorem bumpHoffsteinSL_det (A : SpecialLinearGroup (Fin 3) R) :
    (GeneralLinearGroup.bumpHoffsteinInvolution (toGL A) : Matrix (Fin 3) (Fin 3) R).det = 1 := by
  have hdet := GeneralLinearGroup.det_bumpHoffsteinInvolution (toGL A)
  rw [coeToGL_det, inv_one] at hdet
  exact congrArg Units.val hdet

private theorem bumpHoffsteinSL_invol (A : SpecialLinearGroup (Fin 3) R) :
    (⟨(GeneralLinearGroup.bumpHoffsteinInvolution
      (toGL (⟨(GeneralLinearGroup.bumpHoffsteinInvolution (toGL A) : Matrix (Fin 3) (Fin 3) R),
        bumpHoffsteinSL_det A⟩ : SpecialLinearGroup (Fin 3) R)) : Matrix (Fin 3) (Fin 3) R),
      bumpHoffsteinSL_det _⟩ : SpecialLinearGroup (Fin 3) R) = A := by
  apply toGL_injective
  have h1 (X : GL (Fin 3) R) (hX : (X : Matrix (Fin 3) (Fin 3) R).det = 1) :
      toGL (⟨(X : Matrix (Fin 3) (Fin 3) R), hX⟩ : SpecialLinearGroup (Fin 3) R) = X :=
    Units.ext rfl
  rw [h1, h1, GeneralLinearGroup.bumpHoffsteinInvolution_bumpHoffsteinInvolution]

/-- The Bump–Hoffstein involution ${}^\iota A = J (A^{-1})^{\mathsf{T}} J$ restricted to a group
automorphism of $\mathrm{SL}_3(R)$. -/
@[nolint defsWithUnderscore] def bumpHoffsteinInvolution :
    SpecialLinearGroup (Fin 3) R ≃* SpecialLinearGroup (Fin 3) R where
  toFun A :=
    (⟨(GeneralLinearGroup.bumpHoffsteinInvolution (toGL A) : Matrix (Fin 3) (Fin 3) R), by
      exact bumpHoffsteinSL_det A⟩ : SpecialLinearGroup (Fin 3) R)
  invFun A :=
    (⟨(GeneralLinearGroup.bumpHoffsteinInvolution (toGL A) : Matrix (Fin 3) (Fin 3) R), by
      exact bumpHoffsteinSL_det A⟩ : SpecialLinearGroup (Fin 3) R)
  left_inv A := by exact bumpHoffsteinSL_invol A
  right_inv A := by exact bumpHoffsteinSL_invol A
  map_mul' A B := by apply Subtype.ext; simp; rfl

@[simp] theorem toGL_bumpHoffsteinInvolution (A : SpecialLinearGroup (Fin 3) R) :
    toGL (bumpHoffsteinInvolution A) = GeneralLinearGroup.bumpHoffsteinInvolution (toGL A) := by
  exact Units.ext rfl

@[simp] theorem coe_bumpHoffsteinInvolution (A : SpecialLinearGroup (Fin 3) R) :
    ((bumpHoffsteinInvolution A : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      antiDiagThree R * ((A⁻¹ : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)ᵀ *
        antiDiagThree R := by rfl

@[simp] theorem bumpHoffsteinInvolution_symm :
    (bumpHoffsteinInvolution :
      SpecialLinearGroup (Fin 3) R ≃* SpecialLinearGroup (Fin 3) R).symm =
      bumpHoffsteinInvolution := by rfl

/-- The Bump–Hoffstein automorphism on $\mathrm{SL}_3(R)$ is involutive. -/
@[simp] theorem bumpHoffsteinInvolution_bumpHoffsteinInvolution (A : SpecialLinearGroup (Fin 3) R) :
    bumpHoffsteinInvolution (bumpHoffsteinInvolution A) = A :=
  bumpHoffsteinInvolution.left_inv A

/-- **Conjugation identity linking $\Lambda^2(A)$ and the Bump–Hoffstein involution.** For every
$A \in \mathrm{SL}_3(R)$,
$\Lambda^2(A) = \mathrm{diag}(1, -1, 1)\,({}^\iota A)\,\mathrm{diag}(1, -1, 1)$. -/
theorem wedgeTwo_eq_altDiagThree_mul_bumpHoffsteinInvolution (A : SpecialLinearGroup (Fin 3) R) :
    Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) =
      altDiagThree R * (bumpHoffsteinInvolution A : Matrix (Fin 3) (Fin 3) R) *
        altDiagThree R := by
  rw [coe_bumpHoffsteinInvolution, coe_inv, ← Matrix.upsilonOne_adjugate_eq_wedgeTwo,
    Matrix.upsilonOne_eq_altDiagThree_antiDiagThree_conj]

/-- On $\mathrm{SL}_3(R)$, the bottom row of $\Lambda^2(A)$ agrees with the bottom row of
${}^\iota A$ at columns `0` and `2` and negates the middle entry `(2, 1)`. -/
theorem wedgeTwo_bottom_row_bumpHoffsteinInvolution (A : SpecialLinearGroup (Fin 3) R) :
    Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) 2 0 =
        (bumpHoffsteinInvolution A : Matrix (Fin 3) (Fin 3) R) 2 0 ∧
      Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) 2 1 =
        -((bumpHoffsteinInvolution A : Matrix (Fin 3) (Fin 3) R) 2 1) ∧
      Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) 2 2 =
        (bumpHoffsteinInvolution A : Matrix (Fin 3) (Fin 3) R) 2 2 := by
  set B : Matrix (Fin 3) (Fin 3) R := (bumpHoffsteinInvolution A : Matrix (Fin 3) (Fin 3) R)
  rw [wedgeTwo_eq_altDiagThree_mul_bumpHoffsteinInvolution, altDiagThree_def]
  change (diagonal ![(1 : R), -1, 1] * B * diagonal ![(1 : R), -1, 1]) 2 0 = B 2 0 ∧
    (diagonal ![(1 : R), -1, 1] * B * diagonal ![(1 : R), -1, 1]) 2 1 = -B 2 1 ∧
    (diagonal ![(1 : R), -1, 1] * B * diagonal ![(1 : R), -1, 1]) 2 2 = B 2 2
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Upper-left $2 \times 2$ block group homomorphism
$\varphi_1 : \mathrm{SL}_2(R) \to \mathrm{SL}_3(R)$. -/
@[expose,
  nolint defsWithUnderscore]
def phiOne : SpecialLinearGroup (Fin 2) R →* SpecialLinearGroup (Fin 3) R where
  toFun y := ⟨Matrix.phiOne (y : Matrix (Fin 2) (Fin 2) R), by rw [Matrix.det_phiOne, y.det_coe]⟩
  map_one' := by apply Subtype.ext; exact Matrix.phiOne_one
  map_mul' x y := by
    apply Subtype.ext
    exact Matrix.phiOne_mul (x : Matrix (Fin 2) (Fin 2) R) (y : Matrix (Fin 2) (Fin 2) R)

@[simp] theorem coe_phiOne (y : SpecialLinearGroup (Fin 2) R) :
    ((SpecialLinearGroup.phiOne y : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      Matrix.phiOne (y : Matrix (Fin 2) (Fin 2) R) := rfl

/-- Lower-right $2 \times 2$ block group homomorphism
$\varphi_2 : \mathrm{SL}_2(R) \to \mathrm{SL}_3(R)$. -/
@[expose,
  nolint defsWithUnderscore]
def phiTwo : SpecialLinearGroup (Fin 2) R →* SpecialLinearGroup (Fin 3) R where
  toFun y := ⟨Matrix.phiTwo (y : Matrix (Fin 2) (Fin 2) R), by rw [Matrix.det_phiTwo, y.det_coe]⟩
  map_one' := by apply Subtype.ext; exact Matrix.phiTwo_one
  map_mul' x y := by
    apply Subtype.ext
    exact Matrix.phiTwo_mul (x : Matrix (Fin 2) (Fin 2) R) (y : Matrix (Fin 2) (Fin 2) R)

@[simp] theorem coe_phiTwo (y : SpecialLinearGroup (Fin 2) R) :
    ((SpecialLinearGroup.phiTwo y : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      Matrix.phiTwo (y : Matrix (Fin 2) (Fin 2) R) := rfl

/-- `SpecialLinearGroup.phiOne` is injective. -/
theorem phiOne_injective : Function.Injective (SpecialLinearGroup.phiOne (R := R)) := fun _ _ h ↦
  Subtype.ext (Matrix.phiOne_injective (congrArg Subtype.val h))

/-- `SpecialLinearGroup.phiTwo` is injective. -/
theorem phiTwo_injective : Function.Injective (SpecialLinearGroup.phiTwo (R := R)) := fun _ _ h ↦
  Subtype.ext (Matrix.phiTwo_injective (congrArg Subtype.val h))

@[simp] theorem phiOne_inj {x y : SpecialLinearGroup (Fin 2) R} :
    SpecialLinearGroup.phiOne x = SpecialLinearGroup.phiOne y ↔ x = y := phiOne_injective.eq_iff

@[simp] theorem phiTwo_inj {x y : SpecialLinearGroup (Fin 2) R} :
    SpecialLinearGroup.phiTwo x = SpecialLinearGroup.phiTwo y ↔ x = y := phiTwo_injective.eq_iff

/-- Applying $\Upsilon^1$ to $\varphi_2(y)$ in $\mathrm{SL}_3(R)$ yields $\varphi_1(y^{-1})$. -/
@[simp] theorem upsilonOne_phiTwo (y : SpecialLinearGroup (Fin 2) R) :
    SpecialLinearGroup.upsilonOne (SpecialLinearGroup.phiTwo y) =
      SpecialLinearGroup.phiOne y⁻¹ := by
  apply Subtype.ext
  exact Matrix.upsilonOne_phiTwo_eq_phiOne_adjugate (y : Matrix (Fin 2) (Fin 2) R)

/-- Applying $\Upsilon^1$ to $\varphi_1(y)$ in $\mathrm{SL}_3(R)$ yields $\varphi_2(y^{-1})$. -/
@[simp] theorem upsilonOne_phiOne (y : SpecialLinearGroup (Fin 2) R) :
    SpecialLinearGroup.upsilonOne (SpecialLinearGroup.phiOne y) =
      SpecialLinearGroup.phiTwo y⁻¹ := by
  apply Subtype.ext
  exact Matrix.upsilonOne_phiOne_eq_phiTwo_adjugate (y : Matrix (Fin 2) (Fin 2) R)

/-- Inversion formula $\Upsilon^1(\varphi_2(y^{-1})) = \varphi_1(y)$ in $\mathrm{SL}_3(R)$. -/
@[grind =] theorem upsilonOne_phiTwo_inv (y : SpecialLinearGroup (Fin 2) R) :
    SpecialLinearGroup.upsilonOne (SpecialLinearGroup.phiTwo y⁻¹) =
      SpecialLinearGroup.phiOne y := by simp

/-- Inversion formula $\Upsilon^1(\varphi_1(y^{-1})) = \varphi_2(y)$ in $\mathrm{SL}_3(R)$. -/
@[grind =] theorem upsilonOne_phiOne_inv (y : SpecialLinearGroup (Fin 2) R) :
    SpecialLinearGroup.upsilonOne (SpecialLinearGroup.phiOne y⁻¹) =
      SpecialLinearGroup.phiTwo y := by simp

/-- **Repaired block-interchange identity (part 2) on $\mathrm{SL}_2(R)$.** For every
$y \in \mathrm{SL}_2(R)$, $\Lambda^2(\varphi_1(y)) = \varphi_2(y)$. -/
@[simp, grind =] theorem wedgeTwo_phiOne (y : SpecialLinearGroup (Fin 2) R) :
    SpecialLinearGroup.wedgeTwo (SpecialLinearGroup.phiOne y) = SpecialLinearGroup.phiTwo y := by
  apply Subtype.ext
  exact (Matrix.wedgeTwo_phiOne_eq_phiTwo_iff (y : Matrix (Fin 2) (Fin 2) R)).mpr y.det_coe

/-- **Repaired block-interchange identity (part 3) on $\mathrm{SL}_2(R)$.** For every
$y \in \mathrm{SL}_2(R)$, $\Lambda^2(\varphi_2(y)) = \varphi_1(y)$. -/
@[simp, grind =] theorem wedgeTwo_phiTwo (y : SpecialLinearGroup (Fin 2) R) :
    SpecialLinearGroup.wedgeTwo (SpecialLinearGroup.phiTwo y) = SpecialLinearGroup.phiOne y := by
  apply Subtype.ext
  exact (Matrix.wedgeTwo_phiTwo_eq_phiOne_iff (y : Matrix (Fin 2) (Fin 2) R)).mpr y.det_coe

end SpecialLinearGroup

section SL2MatrixBridge

open _root_.Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

@[simp] theorem wedgeTwo_phiOne_coe (y : SpecialLinearGroup (Fin 2) R) :
    wedgeTwo (phiOne (y : Matrix (Fin 2) (Fin 2) R)) = phiTwo (y : Matrix (Fin 2) (Fin 2) R) :=
  (wedgeTwo_phiOne_eq_phiTwo_iff (y : Matrix (Fin 2) (Fin 2) R)).mpr y.det_coe

@[simp] theorem wedgeTwo_phiTwo_coe (y : SpecialLinearGroup (Fin 2) R) :
    wedgeTwo (phiTwo (y : Matrix (Fin 2) (Fin 2) R)) = phiOne (y : Matrix (Fin 2) (Fin 2) R) :=
  (wedgeTwo_phiTwo_eq_phiOne_iff (y : Matrix (Fin 2) (Fin 2) R)).mpr y.det_coe

end SL2MatrixBridge

/-! ### Counterexamples on $M_{2 \times 2}(\mathbb{Z}[\omega])$ when $\det(y) \ne 1$ -/

section ErratumWedgeTwo

/-- **Non-singular counterexample over the Eisenstein integers $\mathbb{Z}[\omega]$.** Witnessed by
$y = 2 I_2$ ($\det(y) = 4 \ne 0$), both $\Lambda^2(\varphi_1(y)) \ne \varphi_2(y)$ and
$\Lambda^2(\varphi_2(y)) \ne \varphi_1(y)$. -/
theorem exists_nonsingular_counterexample_lemma_wedge_two :
    ∃ y : Matrix (Fin 2) (Fin 2) EisensteinInt,
      y.det ≠ 0 ∧ wedgeTwo (phiOne y) ≠ phiTwo y ∧ wedgeTwo (phiTwo y) ≠ phiOne y := by
  refine ⟨(2 : EisensteinInt) • (1 : Matrix (Fin 2) (Fin 2) EisensteinInt), ?_, ?_, ?_⟩
  · rw [det_smul, Fintype.card_fin, det_one, mul_one]; norm_num
  · rw [ne_eq, wedgeTwo_phiOne_eq_phiTwo_iff, det_smul, Fintype.card_fin, det_one, mul_one]
    norm_num
  · rw [ne_eq, wedgeTwo_phiTwo_eq_phiOne_iff, det_smul, Fintype.card_fin, det_one, mul_one]
    norm_num

/-- **Refutation of the unrestricted $M_{2 \times 2}(\mathbb{Z}[\omega])$ claim
$\Lambda^2(\varphi_1(y)) = \varphi_2(y)$.** -/
theorem erratum_lemma_wedge_two_part_two_false :
    ¬ ∀ y : Matrix (Fin 2) (Fin 2) EisensteinInt, wedgeTwo (phiOne y) = phiTwo y := by
  intro hall
  obtain ⟨y, _, hne, _⟩ := exists_nonsingular_counterexample_lemma_wedge_two
  exact hne (hall y)

/-- **Refutation of the unrestricted $M_{2 \times 2}(\mathbb{Z}[\omega])$ claim
$\Lambda^2(\varphi_2(y)) = \varphi_1(y)$.** -/
theorem erratum_lemma_wedge_two_part_three_false :
    ¬ ∀ y : Matrix (Fin 2) (Fin 2) EisensteinInt, wedgeTwo (phiTwo y) = phiOne y := by
  intro hall
  obtain ⟨y, _, _, hne⟩ := exists_nonsingular_counterexample_lemma_wedge_two
  exact hne (hall y)

/-- Even among invertible matrices $y \in \mathrm{GL}_2(\mathbb{Z}[\omega])$ with unit determinant
in $\mathbb{Z}[\omega]^\times$, $\Lambda^2(\varphi_1(y)) = \varphi_2(y)$ and
$\Lambda^2(\varphi_2(y)) = \varphi_1(y)$ fail whenever $\det(y) \ne 1$ (witnessed by
$\mathrm{diag}(\omega, 1)$ of determinant $\omega$). -/
theorem exists_unit_det_counterexample_lemma_wedge_two :
    ∃ y : Matrix (Fin 2) (Fin 2) EisensteinInt,
      IsUnit y.det ∧ wedgeTwo (phiOne y) ≠ phiTwo y ∧ wedgeTwo (phiTwo y) ≠ phiOne y := by
  let y : Matrix (Fin 2) (Fin 2) EisensteinInt := diagonal ![QuadraticAlgebra.omega, 1]
  have hdet : y.det = QuadraticAlgebra.omega := by simp [y]
  have homega_unit : IsUnit (QuadraticAlgebra.omega : EisensteinInt) :=
    IsUnit.of_mul_eq_one (QuadraticAlgebra.omega ^ 2) <| by
      rw [← pow_succ', EisensteinInt.omega_pow_three]
  have homega_ne_one : (QuadraticAlgebra.omega : EisensteinInt) ≠ 1 := by
    intro h; simpa [QuadraticAlgebra.im_one] using congrArg QuadraticAlgebra.im h
  refine ⟨y, hdet ▸ homega_unit, ?_, ?_⟩
  · rw [ne_eq, wedgeTwo_phiOne_eq_phiTwo_iff, hdet]; exact homega_ne_one
  · rw [ne_eq, wedgeTwo_phiTwo_eq_phiOne_iff, hdet]; exact homega_ne_one

end ErratumWedgeTwo

end Matrix

end Papers.arxiv_2306_12615

end
