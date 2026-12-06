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

public import Papers.arxiv_2306_12615.RightBruhat

/-!
# Left Bruhat-Like Cell Decompositions of $\mathrm{SL}_3(\mathbb{Z}[\omega])$ and Worked Example

This module formalizes Subsection 3.1 of Yao Ming Chan, *Wedge product matrices and orbits of
principal congruence subgroups* (`arXiv:2306.12615`, `main.tex`).
Applying the involutive anti-automorphism $\Upsilon^1$ to the right cell decompositions yields the
disjoint left $\Gamma_\infty(3)$-coset cell decompositions of $\mathrm{SL}_3(\mathbb{Z}[\omega])$,
their bottom-row characterizations, and the worked level-$3$ factorization of Subsection 3.1.

## Main declarations

* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.leftLocusDeltaTwo`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.leftLocusDeltaOneZero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.leftLocusDeltaOneOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.upsilonOne_col_zero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.wedgeTwo_upsilonOne_col_zero`:
  left $\Upsilon^1$-loci, column-to-bottom-row identities, and bottom-row locus characterizations.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.leftCellDeltaTwo`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.leftCellDeltaOneZero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.leftCellDeltaOneOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.existsUnique_left_bruhat_deltaTwo`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.existsUnique_left_bruhat_deltaOneZero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.existsUnique_left_bruhat_deltaOneOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.bruhat_left_decomposition`:
  uniqueness and disjoint left Bruhat-like cell decompositions of
  $\mathrm{SL}_3(\mathbb{Z}[\omega])$.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.example31Matrix`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.example31Matrix_eq_left_bruhat`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.example31Matrix_mem_leftCellDeltaOneOne`:
  worked matrix in $\Gamma(3)$ and its verified left Bruhat factorization.

## Source correspondence

* Subsection 3.1 (lines 1276–1431): Theorem 3.1 &
  Eqs. (3.1)–(3.3) -> `bruhat_left_decomposition`,
  `leftLocusDeltaTwo_eq_iUnion_leftCellDeltaTwo`,
  `leftLocusDeltaOneZero_eq_iUnion_leftCellDeltaOneZero`,
  `leftLocusDeltaOneOne_eq_iUnion_leftCellDeltaOneOne`; Remark 3.2 -> `upsilonOne_col_zero`,
  `wedgeTwo_upsilonOne_col_zero`, `mem_leftLocusDeltaTwo_iff`, `mem_leftLocusDeltaOneZero_iff`,
  `mem_leftLocusDeltaOneOne_iff`; Example 3.1 -> `example31Matrix`,
  `example31Matrix_eq_left_bruhat`, `example31Matrix_mem_leftCellDeltaOneOne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12615

namespace Matrix
open _root_.Matrix
namespace SpecialLinearGroup
open _root_.Matrix.SpecialLinearGroup

/-! ### Subsection 3.1: Left Bruhat Loci, Left Cell Decomposition, and Example 3.1 -/
/-- The left Bruhat locus $\Upsilon^1(\Delta_2) \subseteq \mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
@[nolint defsWithUnderscore]
def leftLocusDeltaTwo : Set (SpecialLinearGroup (Fin 3) EisensteinInt) := upsilonOne '' deltaTwo
/-- Definitional formula for `Matrix.SpecialLinearGroup.leftLocusDeltaTwo`. -/
theorem leftLocusDeltaTwo_def : leftLocusDeltaTwo = upsilonOne '' deltaTwo := by rfl
/-- The left Bruhat locus $\Upsilon^1(\Delta_{1,0}) \subseteq \mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
@[nolint defsWithUnderscore]
def leftLocusDeltaOneZero : Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  upsilonOne '' deltaOneZero
/-- Definitional formula for `Matrix.SpecialLinearGroup.leftLocusDeltaOneZero`. -/
theorem leftLocusDeltaOneZero_def : leftLocusDeltaOneZero = upsilonOne '' deltaOneZero := by rfl
/-- The left Bruhat locus $\Upsilon^1(\Delta_{1,1}) \subseteq \mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
@[nolint defsWithUnderscore]
def leftLocusDeltaOneOne : Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  upsilonOne '' deltaOneOne
/-- Definitional formula for `Matrix.SpecialLinearGroup.leftLocusDeltaOneOne`. -/
theorem leftLocusDeltaOneOne_def : leftLocusDeltaOneOne = upsilonOne '' deltaOneOne := by rfl

private lemma mem_upsilonOne_image_iff {S : Set (SpecialLinearGroup (Fin 3) EisensteinInt)}
    {A : SpecialLinearGroup (Fin 3) EisensteinInt} :
    A ∈ upsilonOne '' S ↔ upsilonOne A ∈ S :=
  ⟨fun ⟨B, hB, hEq⟩ ↦ hEq ▸ (upsilonOne_upsilonOne B).symm ▸ hB,
    fun hA ↦ ⟨upsilonOne A, hA, upsilonOne_upsilonOne A⟩⟩
private lemma upsilonOne_left_deltaOneZero {R : Type*} [CommRing R]
    (K : SpecialLinearGroup (Fin 3) R) (y₁ y₂ : SpecialLinearGroup (Fin 2) R) :
    upsilonOne (K * phiTwo y₂ * phiOne y₁) = phiTwo y₁⁻¹ * (phiOne y₂⁻¹ * upsilonOne K) := by
  rw [upsilonOne_mul (K * phiTwo y₂) (phiOne y₁), upsilonOne_mul K (phiTwo y₂),
    upsilonOne_phiOne, upsilonOne_phiTwo]
private lemma upsilonOne_right_deltaOneZero {R : Type*} [CommRing R]
    (y₁ y₂ : SpecialLinearGroup (Fin 2) R) (B₀ : SpecialLinearGroup (Fin 3) R) :
    upsilonOne (phiTwo y₁⁻¹ * phiOne y₂⁻¹ * B₀) = upsilonOne B₀ * phiTwo y₂ * phiOne y₁ := by
  rw [upsilonOne_mul (phiTwo y₁⁻¹ * phiOne y₂⁻¹) B₀, upsilonOne_mul (phiTwo y₁⁻¹) (phiOne y₂⁻¹),
    upsilonOne_phiTwo_inv, upsilonOne_phiOne_inv, ← mul_assoc]
private lemma upsilonOne_left_deltaOneOne {R : Type*} [CommRing R]
    (K : SpecialLinearGroup (Fin 3) R) (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) R) :
    upsilonOne (K * phiOne y₃ * phiTwo y₂ * phiOne y₁) =
      phiTwo y₁⁻¹ * (phiOne y₂⁻¹ * (phiTwo y₃⁻¹ * upsilonOne K)) := by
  rw [upsilonOne_mul (K * phiOne y₃ * phiTwo y₂) (phiOne y₁),
    upsilonOne_mul (K * phiOne y₃) (phiTwo y₂), upsilonOne_mul K (phiOne y₃),
    upsilonOne_phiOne, upsilonOne_phiTwo, upsilonOne_phiOne]
private lemma upsilonOne_right_deltaOneOne {R : Type*} [CommRing R]
    (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) R) (B₀ : SpecialLinearGroup (Fin 3) R) :
    upsilonOne (phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * B₀) =
      upsilonOne B₀ * phiOne y₃ * phiTwo y₂ * phiOne y₁ := by
  rw [upsilonOne_mul (phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹) B₀,
    upsilonOne_mul (phiTwo y₁⁻¹ * phiOne y₂⁻¹) (phiTwo y₃⁻¹),
    upsilonOne_mul (phiTwo y₁⁻¹) (phiOne y₂⁻¹),
    upsilonOne_phiTwo_inv, upsilonOne_phiOne_inv, upsilonOne_phiTwo_inv]
  simp only [mul_assoc]

/-- First column of $\Upsilon^1(A)$ in terms of the bottom row of $A$. -/
theorem upsilonOne_col_zero {R : Type*} [CommRing R] (A : SpecialLinearGroup (Fin 3) R) :
    ((upsilonOne A : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 0 =
        (A : Matrix (Fin 3) (Fin 3) R) 2 2 ∧
      ((upsilonOne A : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 1 0 =
        -(A : Matrix (Fin 3) (Fin 3) R) 2 1 ∧
      ((upsilonOne A : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 2 0 =
        (A : Matrix (Fin 3) (Fin 3) R) 2 0 := ⟨rfl, rfl, rfl⟩
/-- First column of $\Lambda^2(\Upsilon^1(A))$ in terms of the bottom row of $\Lambda^2(A)$. -/
theorem wedgeTwo_upsilonOne_col_zero {R : Type*} [CommRing R] (A : SpecialLinearGroup (Fin 3) R) :
    Matrix.wedgeTwo ((upsilonOne A : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)
        0 0 = Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) 2 2 ∧
      Matrix.wedgeTwo ((upsilonOne A : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)
        1 0 = -Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) 2 1 ∧
      Matrix.wedgeTwo ((upsilonOne A : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)
        2 0 = Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) 2 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring
/-- Bottom-row entry characterization $A \in \Upsilon^1(\Delta_2) \iff A_{2,0} = A_{2,1} = 0$. -/
@[grind =] theorem mem_leftLocusDeltaTwo_iff (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ leftLocusDeltaTwo ↔
      (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 ∧
        (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 1 = 0 := by
  rw [leftLocusDeltaTwo_def, mem_upsilonOne_image_iff, mem_deltaTwo_iff,
    (upsilonOne_col_zero A).2.1, (upsilonOne_col_zero A).2.2, neg_eq_zero, and_comm]
/-- Bottom-row entry characterization of `leftLocusDeltaOneZero`. -/
@[grind =] theorem mem_leftLocusDeltaOneZero_iff
    (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ leftLocusDeltaOneZero ↔
      ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 ≠ 0 ∨
        (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 1 ≠ 0) ∧
        Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 := by
  rw [leftLocusDeltaOneZero_def, mem_upsilonOne_image_iff, mem_deltaOneZero_iff, mem_deltaOne_iff,
    (upsilonOne_col_zero A).2.1, (upsilonOne_col_zero A).2.2, (wedgeTwo_upsilonOne_col_zero A).2.2,
    ne_eq, neg_eq_zero, ← ne_eq, or_comm]
/-- Minor characterization $A \in \Upsilon^1(\Delta_{1,1}) \iff (\Lambda^2(A))_{2,0} \ne 0$. -/
@[simp, grind =] theorem mem_leftLocusDeltaOneOne_iff
    (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ leftLocusDeltaOneOne ↔
      Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 ≠ 0 := by
  rw [leftLocusDeltaOneOne_def, mem_upsilonOne_image_iff, mem_deltaOneOne_iff,
    (wedgeTwo_upsilonOne_col_zero A).2.2]
/-- `leftLocusDeltaTwo` and `leftLocusDeltaOneZero` are disjoint. -/
theorem disjoint_leftLocusDeltaTwo_leftLocusDeltaOneZero :
    Disjoint leftLocusDeltaTwo leftLocusDeltaOneZero :=
  Set.disjoint_left.mpr fun _ h2 h10 ↦ Set.disjoint_left.mp disjoint_deltaOneZero_deltaTwo
    (mem_upsilonOne_image_iff.mp h10) (mem_upsilonOne_image_iff.mp h2)
/-- `leftLocusDeltaTwo` and `leftLocusDeltaOneOne` are disjoint. -/
theorem disjoint_leftLocusDeltaTwo_leftLocusDeltaOneOne :
    Disjoint leftLocusDeltaTwo leftLocusDeltaOneOne :=
  Set.disjoint_left.mpr fun _ h2 h11 ↦ Set.disjoint_left.mp disjoint_deltaOneOne_deltaTwo
    (mem_upsilonOne_image_iff.mp h11) (mem_upsilonOne_image_iff.mp h2)
/-- `leftLocusDeltaOneZero` and `leftLocusDeltaOneOne` are disjoint. -/
theorem disjoint_leftLocusDeltaOneZero_leftLocusDeltaOneOne :
    Disjoint leftLocusDeltaOneZero leftLocusDeltaOneOne :=
  Set.disjoint_left.mpr fun _ h10 h11 ↦ Set.disjoint_left.mp disjoint_deltaOneZero_deltaOneOne
    (mem_upsilonOne_image_iff.mp h10) (mem_upsilonOne_image_iff.mp h11)
/-- Three-way partition $\Upsilon^1(\Delta_2) \cup \Upsilon^1(\Delta_{1,0}) \cup
\Upsilon^1(\Delta_{1,1}) = \mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
theorem leftLocus_union_eq_univ :
    leftLocusDeltaTwo ∪ leftLocusDeltaOneZero ∪ leftLocusDeltaOneOne = Set.univ := by
  ext A; simp only [Set.mem_union, leftLocusDeltaTwo_def, leftLocusDeltaOneZero_def,
    leftLocusDeltaOneOne_def, mem_upsilonOne_image_iff, Set.mem_univ, iff_true]
  have huiv := Set.eq_univ_iff_forall.mp deltaOneZero_union_deltaOneOne_union_deltaTwo_eq_univ
    (upsilonOne A)
  simp only [Set.mem_union] at huiv; tauto

/-- Left $\Gamma_\infty(3)$-coset cell $\Gamma_\infty(3)\,u\,d\,\varphi_1(y)$ in
$\Upsilon^1(\Delta_2)$. -/
@[nolint defsWithUnderscore] def leftCellDeltaTwo (y : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {A | ∃ C ∈ gammaInftyThree, A = C * u * d * phiOne y}
/-- Definitional formula for `Matrix.SpecialLinearGroup.leftCellDeltaTwo`. -/
theorem leftCellDeltaTwo_def (y : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    leftCellDeltaTwo y d u = {A | ∃ C ∈ gammaInftyThree, A = C * u * d * phiOne y} := by rfl
@[grind =] theorem mem_leftCellDeltaTwo_iff (A : SpecialLinearGroup (Fin 3) EisensteinInt)
    (y : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ leftCellDeltaTwo y d u ↔ ∃ C ∈ gammaInftyThree, A = C * u * d * phiOne y := by rfl
/-- Left $\Gamma_\infty(3)$-coset cell
$\Gamma_\infty(3)\,u\,d\,\varphi_2(y_2)\,\varphi_1(y_1)$ in $\Upsilon^1(\Delta_{1,0})$. -/
@[nolint defsWithUnderscore]
def leftCellDeltaOneZero (y₁ y₂ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {A | ∃ C ∈ gammaInftyThree, A = C * u * d * phiTwo y₂ * phiOne y₁}
/-- Definitional formula for `Matrix.SpecialLinearGroup.leftCellDeltaOneZero`. -/
theorem leftCellDeltaOneZero_def (y₁ y₂ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    leftCellDeltaOneZero y₁ y₂ d u =
      {A | ∃ C ∈ gammaInftyThree, A = C * u * d * phiTwo y₂ * phiOne y₁} := by rfl
@[grind =] theorem mem_leftCellDeltaOneZero_iff
    (A : SpecialLinearGroup (Fin 3) EisensteinInt)
    (y₁ y₂ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ leftCellDeltaOneZero y₁ y₂ d u ↔
      ∃ C ∈ gammaInftyThree, A = C * u * d * phiTwo y₂ * phiOne y₁ := by rfl
/-- Left $\Gamma_\infty(3)$-coset cell
$\Gamma_\infty(3)\,u\,d\,\varphi_1(y_3)\,\varphi_2(y_2)\,\varphi_1(y_1)$ in
$\Upsilon^1(\Delta_{1,1})$. -/
@[nolint defsWithUnderscore]
def leftCellDeltaOneOne (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {A | ∃ C ∈ gammaInftyThree, A = C * u * d * phiOne y₃ * phiTwo y₂ * phiOne y₁}
/-- Definitional formula for `Matrix.SpecialLinearGroup.leftCellDeltaOneOne`. -/
theorem leftCellDeltaOneOne_def (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    leftCellDeltaOneOne y₁ y₂ y₃ d u =
      {A | ∃ C ∈ gammaInftyThree, A = C * u * d * phiOne y₃ * phiTwo y₂ * phiOne y₁} := by rfl
@[grind =] theorem mem_leftCellDeltaOneOne_iff
    (A : SpecialLinearGroup (Fin 3) EisensteinInt)
    (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ leftCellDeltaOneOne y₁ y₂ y₃ d u ↔
      ∃ C ∈ gammaInftyThree, A = C * u * d * phiOne y₃ * phiTwo y₂ * phiOne y₁ := by rfl

/-- **Existence of the left Bruhat decomposition on $\mathrm{SL}_3(\mathbb{Z}[\omega])$.** -/
theorem exists_left_bruhat_decomposition (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    ∃ (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt)
      (d u C : SpecialLinearGroup (Fin 3) EisensteinInt),
      y₁ ∈ steinbergY ∧ y₂ ∈ steinbergY ∧ y₃ ∈ steinbergY ∧
        d ∈ diagonalThree ∧ u ∈ unipotentModThree ∧ C ∈ gammaInftyThree ∧
        A = C * u * d * phiOne y₃ * phiTwo y₂ * phiOne y₁ := by
  obtain ⟨y₁, y₂, y₃, d₀, u₀, C₀, hy₁, hy₂, hy₃, hd₀, hu₀, hC₀, hUp⟩ :=
    exists_right_bruhat_decomposition (upsilonOne A)
  obtain ⟨C, u, d, hC, hu, hd, hB_eq⟩ := exists_left_borel_of_upperTriangularSL3
    (upsilonOne_mem_upperTriangularSL3 (rightBorel_mem_upperTriangularSL3 hd₀ hu₀ hC₀))
  refine ⟨y₁, y₂, y₃, d, u, C, hy₁, hy₂, hy₃, hd, hu, hC, ?_⟩
  have hA := congrArg upsilonOne hUp
  rw [upsilonOne_upsilonOne, show phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * d₀ * u₀ * C₀ =
    phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * (d₀ * u₀ * C₀) by simp only [mul_assoc],
    upsilonOne_right_deltaOneOne, hB_eq] at hA
  exact hA
/-- **Left Bruhat parameter uniqueness on $\Upsilon^1(\Delta_2)$.** -/
theorem left_bruhat_deltaTwo_eq_iff {y z} {d d' u u' C C'}
    (hy : y ∈ steinbergY) (hz : z ∈ steinbergY) (hd : d ∈ diagonalThree) (hd' : d' ∈ diagonalThree)
    (hu : u ∈ unipotentModThree) (hu' : u' ∈ unipotentModThree)
    (hC : C ∈ gammaInftyThree) (hC' : C' ∈ gammaInftyThree) :
    C * u * d * phiOne y = C' * u' * d' * phiOne z ↔ C = C' ∧ u = u' ∧ d = d' ∧ y = z := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl, rfl⟩ ↦ rfl⟩
  have hUp := congrArg upsilonOne h
  rw [upsilonOne_mul (C * u * d) (phiOne y), upsilonOne_mul (C' * u' * d') (phiOne z),
    upsilonOne_phiOne, upsilonOne_phiOne] at hUp
  obtain ⟨hy_eq, hB_eq⟩ := phiTwo_inv_mul_upperTriangular_eq hy hz
    (upsilonOne_leftBorel_mem_upperTriangularSL3 hC hu hd)
    (upsilonOne_leftBorel_mem_upperTriangularSL3 hC' hu' hd') hUp
  obtain ⟨hC_eq, hu_eq, hd_eq⟩ := leftBorel_eq_of_upsilonOne_eq hC hC' hu hu' hd hd' hB_eq
  exact ⟨hC_eq, hu_eq, hd_eq, hy_eq⟩
/-- **Unique element-level left Bruhat decomposition on `leftLocusDeltaTwo`.** -/
theorem existsUnique_left_bruhat_deltaTwo {A} (hA : A ∈ leftLocusDeltaTwo) :
    ∃! p : _ × _ × _ × _, p.1 ∈ steinbergY ∧ p.2.1 ∈ diagonalThree ∧ p.2.2.1 ∈ unipotentModThree ∧
      p.2.2.2 ∈ gammaInftyThree ∧ A = p.2.2.2 * p.2.2.1 * p.2.1 * phiOne p.1 := by
  rw [leftLocusDeltaTwo_def, mem_upsilonOne_image_iff] at hA
  obtain ⟨y, d₀, u₀, C₀, hy, hd₀, hu₀, hC₀, hUp⟩ := exists_right_bruhat_deltaTwo hA
  obtain ⟨C, u, d, hC, hu, hd, hB_eq⟩ := exists_left_borel_of_upperTriangularSL3
    (upsilonOne_mem_upperTriangularSL3 (rightBorel_mem_upperTriangularSL3 hd₀ hu₀ hC₀))
  have hEq : A = C * u * d * phiOne y := by
    have hA_eq := congrArg upsilonOne hUp
    rw [upsilonOne_upsilonOne, show phiTwo y⁻¹ * d₀ * u₀ * C₀ =
      phiTwo y⁻¹ * (d₀ * u₀ * C₀) by simp only [mul_assoc],
      upsilonOne_mul (phiTwo y⁻¹) (d₀ * u₀ * C₀), upsilonOne_phiTwo_inv, hB_eq] at hA_eq
    exact hA_eq
  refine ⟨(y, d, u, C), ⟨hy, hd, hu, hC, hEq⟩, ?_⟩
  rintro ⟨z, d', u', C'⟩ ⟨hz, hd', hu', hC', hEq'⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (left_bruhat_deltaTwo_eq_iff hz hy hd' hd hu' hu hC' hC).mp
    (hEq'.symm.trans hEq)
  rfl
/-- **Disjointness of the left $\Gamma_\infty(3)$-coset cells on `leftLocusDeltaTwo`.** -/
theorem pairwiseDisjoint_leftCellDeltaTwo :
    Set.PairwiseDisjoint
      {p : _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ diagonalThree ∧ p.2.2 ∈ unipotentModThree}
      (fun p ↦ leftCellDeltaTwo p.1 p.2.1 p.2.2) := by
  rintro ⟨y, d, u⟩ ⟨hy, hd, hu⟩ ⟨z, d', u'⟩ ⟨hz, hd', hu'⟩ hne
  refine Set.disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
  obtain ⟨C, hC, hEq₁⟩ := (mem_leftCellDeltaTwo_iff A y d u).mp hA₁
  obtain ⟨C', hC', hEq₂⟩ := (mem_leftCellDeltaTwo_iff A z d' u').mp hA₂
  obtain ⟨_, rfl, rfl, rfl⟩ :=
    (left_bruhat_deltaTwo_eq_iff hy hz hd hd' hu hu' hC hC').mp (hEq₁.symm.trans hEq₂)
  rfl
/-- **Indexed-union cell decomposition of `leftLocusDeltaTwo`.** -/
theorem leftLocusDeltaTwo_eq_iUnion_leftCellDeltaTwo :
    leftLocusDeltaTwo =
      ⋃ y ∈ steinbergY, ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, leftCellDeltaTwo y d u := by
  ext A; simp only [Set.mem_iUnion, mem_leftCellDeltaTwo_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨y, _, d, hd, u, hu, C, hC, hEq⟩ ↦ ?_⟩
  · obtain ⟨⟨y, d, u, C⟩, ⟨hy, hd, hu, hC, hEq⟩, _⟩ := existsUnique_left_bruhat_deltaTwo hA
    exact ⟨y, hy, d, hd, u, hu, C, hC, hEq⟩
  · rw [leftLocusDeltaTwo_def, mem_upsilonOne_image_iff, hEq,
      upsilonOne_mul (C * u * d) (phiOne y), upsilonOne_phiOne]
    exact mem_deltaTwo_of_phiTwo_mul_upperTriangular
      (upsilonOne_leftBorel_mem_upperTriangularSL3 hC hu hd)

/-- **Left Bruhat parameter uniqueness on $\Upsilon^1(\Delta_{1,0})$.** -/
theorem left_bruhat_deltaOneZero_eq_iff {y₁ z₁ y₂ z₂} {d d' u u' C C'}
    (hy₁ : y₁ ∈ steinbergY) (hz₁ : z₁ ∈ steinbergY) (hy₂ : y₂ ∈ steinbergY) (hz₂ : z₂ ∈ steinbergY)
    (hy₂_ne : y₂ ≠ 1) (hz₂_ne : z₂ ≠ 1) (hd : d ∈ diagonalThree) (hd' : d' ∈ diagonalThree)
    (hu : u ∈ unipotentModThree) (hu' : u' ∈ unipotentModThree)
    (hC : C ∈ gammaInftyThree) (hC' : C' ∈ gammaInftyThree) :
    C * u * d * phiTwo y₂ * phiOne y₁ = C' * u' * d' * phiTwo z₂ * phiOne z₁ ↔
      C = C' ∧ u = u' ∧ d = d' ∧ y₁ = z₁ ∧ y₂ = z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl, rfl, rfl⟩ ↦ rfl⟩
  have hUp := congrArg upsilonOne h
  rw [upsilonOne_left_deltaOneZero (C * u * d), upsilonOne_left_deltaOneZero (C' * u' * d')] at hUp
  obtain ⟨hy₁_eq, hy₂_eq, hB_eq⟩ := phiTwo_phiOne_inv_mul_upperTriangular_eq
    hy₁ hz₁ hy₂ hz₂ hy₂_ne hz₂_ne
    (upsilonOne_leftBorel_mem_upperTriangularSL3 hC hu hd)
    (upsilonOne_leftBorel_mem_upperTriangularSL3 hC' hu' hd') hUp
  obtain ⟨hC_eq, hu_eq, hd_eq⟩ := leftBorel_eq_of_upsilonOne_eq hC hC' hu hu' hd hd' hB_eq
  exact ⟨hC_eq, hu_eq, hd_eq, hy₁_eq, hy₂_eq⟩
/-- **Unique element-level left Bruhat decomposition on `leftLocusDeltaOneZero`.** -/
theorem existsUnique_left_bruhat_deltaOneZero {A} (hA : A ∈ leftLocusDeltaOneZero) :
    ∃! p : _ × _ × _ × _ × _, p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧
      p.2.2.1 ∈ diagonalThree ∧ p.2.2.2.1 ∈ unipotentModThree ∧ p.2.2.2.2 ∈ gammaInftyThree ∧
      A = p.2.2.2.2 * p.2.2.2.1 * p.2.2.1 * phiTwo p.2.1 * phiOne p.1 := by
  rw [leftLocusDeltaOneZero_def, mem_upsilonOne_image_iff] at hA
  obtain ⟨y₁, y₂, d₀, u₀, C₀, hy₁, hy₂, hy₂_ne, hd₀, hu₀, hC₀, hUp⟩ :=
    exists_right_bruhat_deltaOneZero hA
  obtain ⟨C, u, d, hC, hu, hd, hB_eq⟩ := exists_left_borel_of_upperTriangularSL3
    (upsilonOne_mem_upperTriangularSL3 (rightBorel_mem_upperTriangularSL3 hd₀ hu₀ hC₀))
  have hEq : A = C * u * d * phiTwo y₂ * phiOne y₁ := by
    have hA_eq := congrArg upsilonOne hUp
    rw [upsilonOne_upsilonOne, show phiTwo y₁⁻¹ * phiOne y₂⁻¹ * d₀ * u₀ * C₀ =
      phiTwo y₁⁻¹ * phiOne y₂⁻¹ * (d₀ * u₀ * C₀) by simp only [mul_assoc],
      upsilonOne_right_deltaOneZero, hB_eq] at hA_eq
    exact hA_eq
  refine ⟨(y₁, y₂, d, u, C), ⟨hy₁, hy₂, hy₂_ne, hd, hu, hC, hEq⟩, ?_⟩
  rintro ⟨z₁, z₂, d', u', C'⟩ ⟨hz₁, hz₂, hz₂_ne, hd', hu', hC', hEq'⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := (left_bruhat_deltaOneZero_eq_iff
    hz₁ hy₁ hz₂ hy₂ hz₂_ne hy₂_ne hd' hd hu' hu hC' hC).mp (hEq'.symm.trans hEq)
  rfl
/-- **Disjointness of the left $\Gamma_\infty(3)$-coset cells on `leftLocusDeltaOneZero`.** -/
theorem pairwiseDisjoint_leftCellDeltaOneZero :
    Set.PairwiseDisjoint
      {p : _ × _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧
        p.2.2.1 ∈ diagonalThree ∧ p.2.2.2 ∈ unipotentModThree}
      (fun p ↦ leftCellDeltaOneZero p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨y₁, y₂, d, u⟩ ⟨hy₁, hy₂, hy₂_ne, hd, hu⟩
    ⟨z₁, z₂, d', u'⟩ ⟨hz₁, hz₂, hz₂_ne, hd', hu'⟩ hne
  refine Set.disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
  obtain ⟨C, hC, hEq₁⟩ := (mem_leftCellDeltaOneZero_iff A y₁ y₂ d u).mp hA₁
  obtain ⟨C', hC', hEq₂⟩ := (mem_leftCellDeltaOneZero_iff A z₁ z₂ d' u').mp hA₂
  obtain ⟨_, rfl, rfl, rfl, rfl⟩ := (left_bruhat_deltaOneZero_eq_iff
    hy₁ hz₁ hy₂ hz₂ hy₂_ne hz₂_ne hd hd' hu hu' hC hC').mp (hEq₁.symm.trans hEq₂)
  rfl
/-- **Indexed-union cell decomposition of `leftLocusDeltaOneZero`.** -/
theorem leftLocusDeltaOneZero_eq_iUnion_leftCellDeltaOneZero :
    leftLocusDeltaOneZero =
      ⋃ y₁ ∈ steinbergY, ⋃ y₂ ∈ steinbergY \ ({1} : Set _),
        ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, leftCellDeltaOneZero y₁ y₂ d u := by
  ext A
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, mem_leftCellDeltaOneZero_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨y₁, _, y₂, ⟨hy₂, hy₂_ne⟩, d, hd, u, hu, C, hC, hEq⟩ ↦ ?_⟩
  · obtain ⟨⟨y₁, y₂, d, u, C⟩, ⟨hy₁, hy₂, hy₂_ne, hd, hu, hC, hEq⟩, _⟩ :=
      existsUnique_left_bruhat_deltaOneZero hA
    exact ⟨y₁, hy₁, y₂, ⟨hy₂, hy₂_ne⟩, d, hd, u, hu, C, hC, hEq⟩
  · rw [leftLocusDeltaOneZero_def, mem_upsilonOne_image_iff, hEq,
      upsilonOne_left_deltaOneZero (C * u * d)]
    exact mem_deltaOneZero_of_phiTwo_phiOne_mul_upperTriangular hy₂ hy₂_ne
      (upsilonOne_leftBorel_mem_upperTriangularSL3 hC hu hd)

/-- **Left Bruhat parameter uniqueness on $\Upsilon^1(\Delta_{1,1})$.** -/
theorem left_bruhat_deltaOneOne_eq_iff {y₁ z₁ y₂ z₂ y₃ z₃} {d d' u u' C C'}
    (hy₁ : y₁ ∈ steinbergY) (hz₁ : z₁ ∈ steinbergY) (hy₂ : y₂ ∈ steinbergY) (hz₂ : z₂ ∈ steinbergY)
    (hy₃ : y₃ ∈ steinbergY) (hz₃ : z₃ ∈ steinbergY)
    (hy₂_ne : y₂ ≠ 1) (hz₂_ne : z₂ ≠ 1) (hy₃_ne : y₃ ≠ 1) (hz₃_ne : z₃ ≠ 1)
    (hd : d ∈ diagonalThree) (hd' : d' ∈ diagonalThree) (hu : u ∈ unipotentModThree)
    (hu' : u' ∈ unipotentModThree) (hC : C ∈ gammaInftyThree) (hC' : C' ∈ gammaInftyThree) :
    C * u * d * phiOne y₃ * phiTwo y₂ * phiOne y₁ =
        C' * u' * d' * phiOne z₃ * phiTwo z₂ * phiOne z₁ ↔
      C = C' ∧ u = u' ∧ d = d' ∧ y₁ = z₁ ∧ y₂ = z₂ ∧ y₃ = z₃ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ↦ rfl⟩
  have hUp := congrArg upsilonOne h
  rw [upsilonOne_left_deltaOneOne (C * u * d), upsilonOne_left_deltaOneOne (C' * u' * d')] at hUp
  obtain ⟨hy₁_eq, hy₂_eq, hy₃_eq, hB_eq⟩ := phiTwo_phiOne_phiTwo_inv_mul_upperTriangular_eq
    hy₁ hz₁ hy₂ hz₂ hy₃ hz₃ hy₂_ne hz₂_ne hy₃_ne hz₃_ne
    (upsilonOne_leftBorel_mem_upperTriangularSL3 hC hu hd)
    (upsilonOne_leftBorel_mem_upperTriangularSL3 hC' hu' hd') hUp
  obtain ⟨hC_eq, hu_eq, hd_eq⟩ := leftBorel_eq_of_upsilonOne_eq hC hC' hu hu' hd hd' hB_eq
  exact ⟨hC_eq, hu_eq, hd_eq, hy₁_eq, hy₂_eq, hy₃_eq⟩
/-- **Unique element-level left Bruhat decomposition on `leftLocusDeltaOneOne`.** -/
theorem existsUnique_left_bruhat_deltaOneOne {A} (hA : A ∈ leftLocusDeltaOneOne) :
    ∃! p : _ × _ × _ × _ × _ × _,
      p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧ p.2.2.1 ∈ steinbergY ∧ p.2.2.1 ≠ 1 ∧
        p.2.2.2.1 ∈ diagonalThree ∧ p.2.2.2.2.1 ∈ unipotentModThree ∧
        p.2.2.2.2.2 ∈ gammaInftyThree ∧
        A = p.2.2.2.2.2 * p.2.2.2.2.1 * p.2.2.2.1 *
          phiOne p.2.2.1 * phiTwo p.2.1 * phiOne p.1 := by
  rw [leftLocusDeltaOneOne_def, mem_upsilonOne_image_iff] at hA
  obtain ⟨⟨y₁, y₂, y₃, d₀, u₀, C₀⟩, ⟨hy₁, hy₂, hy₂_ne, hy₃, hy₃_ne, hd₀, hu₀, hC₀, hUp⟩, _⟩ :=
    existsUnique_right_bruhat_deltaOneOne hA
  obtain ⟨C, u, d, hC, hu, hd, hB_eq⟩ := exists_left_borel_of_upperTriangularSL3
    (upsilonOne_mem_upperTriangularSL3 (rightBorel_mem_upperTriangularSL3 hd₀ hu₀ hC₀))
  have hEq : A = C * u * d * phiOne y₃ * phiTwo y₂ * phiOne y₁ := by
    have hA_eq := congrArg upsilonOne hUp
    rw [upsilonOne_upsilonOne, show phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * d₀ * u₀ * C₀ =
      phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * (d₀ * u₀ * C₀) by simp only [mul_assoc],
      upsilonOne_right_deltaOneOne, hB_eq] at hA_eq
    exact hA_eq
  refine ⟨(y₁, y₂, y₃, d, u, C), ⟨hy₁, hy₂, hy₂_ne, hy₃, hy₃_ne, hd, hu, hC, hEq⟩, ?_⟩
  rintro ⟨z₁, z₂, z₃, d', u', C'⟩ ⟨hz₁, hz₂, hz₂_ne, hz₃, hz₃_ne, hd', hu', hC', hEq'⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := (left_bruhat_deltaOneOne_eq_iff
    hz₁ hy₁ hz₂ hy₂ hz₃ hy₃ hz₂_ne hy₂_ne hz₃_ne hy₃_ne hd' hd hu' hu hC' hC).mp
    (hEq'.symm.trans hEq)
  rfl
/-- **Disjointness of the left $\Gamma_\infty(3)$-coset cells on `leftLocusDeltaOneOne`.** -/
theorem pairwiseDisjoint_leftCellDeltaOneOne :
    Set.PairwiseDisjoint
      {p : _ × _ × _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧
        p.2.2.1 ∈ steinbergY ∧ p.2.2.1 ≠ 1 ∧
        p.2.2.2.1 ∈ diagonalThree ∧ p.2.2.2.2 ∈ unipotentModThree}
      (fun p ↦ leftCellDeltaOneOne p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  rintro ⟨y₁, y₂, y₃, d, u⟩ ⟨hy₁, hy₂, hy₂_ne, hy₃, hy₃_ne, hd, hu⟩
    ⟨z₁, z₂, z₃, d', u'⟩ ⟨hz₁, hz₂, hz₂_ne, hz₃, hz₃_ne, hd', hu'⟩ hne
  refine Set.disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
  obtain ⟨C, hC, hEq₁⟩ := (mem_leftCellDeltaOneOne_iff A y₁ y₂ y₃ d u).mp hA₁
  obtain ⟨C', hC', hEq₂⟩ := (mem_leftCellDeltaOneOne_iff A z₁ z₂ z₃ d' u').mp hA₂
  obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := (left_bruhat_deltaOneOne_eq_iff
    hy₁ hz₁ hy₂ hz₂ hy₃ hz₃ hy₂_ne hz₂_ne hy₃_ne hz₃_ne hd hd' hu hu' hC hC').mp
    (hEq₁.symm.trans hEq₂)
  rfl
/-- **Indexed-union cell decomposition of `leftLocusDeltaOneOne`.** -/
theorem leftLocusDeltaOneOne_eq_iUnion_leftCellDeltaOneOne :
    leftLocusDeltaOneOne =
      ⋃ y₁ ∈ steinbergY, ⋃ y₂ ∈ steinbergY \ ({1} : Set _), ⋃ y₃ ∈ steinbergY \ ({1} : Set _),
        ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, leftCellDeltaOneOne y₁ y₂ y₃ d u := by
  ext A
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, mem_leftCellDeltaOneOne_iff]
  refine ⟨fun hA ↦ ?_,
      fun ⟨y₁, _, y₂, ⟨hy₂, hy₂_ne⟩, y₃, ⟨hy₃, hy₃_ne⟩, d, hd, u, hu, C, hC, hEq⟩ ↦ ?_⟩
  · obtain ⟨⟨y₁, y₂, y₃, d, u, C⟩, ⟨hy₁, hy₂, hy₂_ne, hy₃, hy₃_ne, hd, hu, hC, hEq⟩, _⟩ :=
      existsUnique_left_bruhat_deltaOneOne hA
    exact ⟨y₁, hy₁, y₂, ⟨hy₂, hy₂_ne⟩, y₃, ⟨hy₃, hy₃_ne⟩, d, hd, u, hu, C, hC, hEq⟩
  · rw [leftLocusDeltaOneOne_def, mem_upsilonOne_image_iff, hEq,
      upsilonOne_left_deltaOneOne (C * u * d)]
    exact mem_deltaOneOne_of_phiTwo_phiOne_phiTwo_mul_upperTriangular hy₂ hy₂_ne hy₃ hy₃_ne
      (upsilonOne_leftBorel_mem_upperTriangularSL3 hC hu hd)

/-- **Left Bruhat-like disjoint cell decomposition of $\mathrm{SL}_3(\mathbb{Z}[\omega])$.** -/
theorem bruhat_left_decomposition :
    (Set.univ : Set (SpecialLinearGroup (Fin 3) EisensteinInt)) =
        leftLocusDeltaTwo ∪ leftLocusDeltaOneZero ∪ leftLocusDeltaOneOne ∧
      Disjoint leftLocusDeltaTwo leftLocusDeltaOneZero ∧
      Disjoint leftLocusDeltaTwo leftLocusDeltaOneOne ∧
      Disjoint leftLocusDeltaOneZero leftLocusDeltaOneOne ∧
      (leftLocusDeltaTwo =
        ⋃ y ∈ steinbergY, ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, leftCellDeltaTwo y d u) ∧
      (leftLocusDeltaOneZero =
        ⋃ y₁ ∈ steinbergY, ⋃ y₂ ∈ steinbergY \ ({1} : Set _),
          ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, leftCellDeltaOneZero y₁ y₂ d u) ∧
      (leftLocusDeltaOneOne =
        ⋃ y₁ ∈ steinbergY, ⋃ y₂ ∈ steinbergY \ ({1} : Set _), ⋃ y₃ ∈ steinbergY \ ({1} : Set _),
          ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, leftCellDeltaOneOne y₁ y₂ y₃ d u) ∧
      Set.PairwiseDisjoint
        {p : _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ diagonalThree ∧ p.2.2 ∈ unipotentModThree}
        (fun p ↦ leftCellDeltaTwo p.1 p.2.1 p.2.2) ∧
      Set.PairwiseDisjoint
        {p : _ × _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧
          p.2.2.1 ∈ diagonalThree ∧ p.2.2.2 ∈ unipotentModThree}
        (fun p ↦ leftCellDeltaOneZero p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      Set.PairwiseDisjoint
        {p : _ × _ × _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧
          p.2.2.1 ∈ steinbergY ∧ p.2.2.1 ≠ 1 ∧
          p.2.2.2.1 ∈ diagonalThree ∧ p.2.2.2.2 ∈ unipotentModThree}
        (fun p ↦ leftCellDeltaOneOne p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  ⟨leftLocus_union_eq_univ.symm, disjoint_leftLocusDeltaTwo_leftLocusDeltaOneZero,
    disjoint_leftLocusDeltaTwo_leftLocusDeltaOneOne,
    disjoint_leftLocusDeltaOneZero_leftLocusDeltaOneOne,
    leftLocusDeltaTwo_eq_iUnion_leftCellDeltaTwo,
    leftLocusDeltaOneZero_eq_iUnion_leftCellDeltaOneZero,
    leftLocusDeltaOneOne_eq_iUnion_leftCellDeltaOneOne,
    pairwiseDisjoint_leftCellDeltaTwo, pairwiseDisjoint_leftCellDeltaOneZero,
    pairwiseDisjoint_leftCellDeltaOneOne⟩

/-! ### Example 3.1: Concrete Left Bruhat Factorization in $\Gamma(3)$ -/
/-- Concrete level-$3$ matrix
$A = \begin{pmatrix} 4 & -3 & -12 \\ -3 & 4 & 15 \\ -6 & 3 & 13 \end{pmatrix} \in
\mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
@[expose,
  nolint defsWithUnderscore] def example31Matrix : SpecialLinearGroup (Fin 3) EisensteinInt :=
  ⟨Matrix.of ![![4, -3, -12], ![-3, 4, 15], ![-6, 3, 13]], by simp [det_fin_three]; norm_num⟩
/-- Definitional formula for `Matrix.SpecialLinearGroup.example31Matrix`. -/
theorem example31Matrix_def :
    (example31Matrix : Matrix (Fin 3) (Fin 3) EisensteinInt) =
      Matrix.of ![![4, -3, -12], ![-3, 4, 15], ![-6, 3, 13]] := rfl
/-- `example31Matrix` belongs to the principal congruence subgroup $\Gamma(3)$. -/
theorem example31Matrix_mem_gammaThree : example31Matrix ∈ gammaThree := by
  rw [mem_gammaThree_iff_modThree]; intro i j; fin_cases i <;> fin_cases j <;> decide
/-- First Steinberg transversal factor $y_1 = \begin{pmatrix} 1 & -1 \\ 2 & -1 \end{pmatrix}$. -/
@[expose, nolint defsWithUnderscore] def example31Y1 : SpecialLinearGroup (Fin 2) EisensteinInt :=
  ⟨Matrix.of ![![1, -1], ![2, -1]], by simp [det_fin_two]; norm_num⟩
/-- Definitional formula for `Matrix.SpecialLinearGroup.example31Y1`. -/
theorem example31Y1_def :
    (example31Y1 : Matrix (Fin 2) (Fin 2) EisensteinInt) = Matrix.of ![![1, -1], ![2, -1]] := rfl
/-- Second Steinberg transversal factor $y_2 = \begin{pmatrix} 2 & -9 \\ 3 & -13 \end{pmatrix}$. -/
@[expose, nolint defsWithUnderscore] def example31Y2 : SpecialLinearGroup (Fin 2) EisensteinInt :=
  ⟨Matrix.of ![![2, -9], ![3, -13]], by simp [det_fin_two]; norm_num⟩
/-- Definitional formula for `Matrix.SpecialLinearGroup.example31Y2`. -/
theorem example31Y2_def :
    (example31Y2 : Matrix (Fin 2) (Fin 2) EisensteinInt) = Matrix.of ![![2, -9], ![3, -13]] := rfl
/-- Third Steinberg transversal factor $y_3 = \begin{pmatrix} 2 & 23 \\ 5 & 58 \end{pmatrix}$. -/
@[expose, nolint defsWithUnderscore] def example31Y3 : SpecialLinearGroup (Fin 2) EisensteinInt :=
  ⟨Matrix.of ![![2, 23], ![5, 58]], by simp [det_fin_two]; norm_num⟩
/-- Definitional formula for `Matrix.SpecialLinearGroup.example31Y3`. -/
theorem example31Y3_def :
    (example31Y3 : Matrix (Fin 2) (Fin 2) EisensteinInt) = Matrix.of ![![2, 23], ![5, 58]] := rfl

private lemma mem_steinbergY_of_intCast {y : SpecialLinearGroup (Fin 2) EisensteinInt} (p r : ℤ)
    (h00 : (y : Matrix (Fin 2) (Fin 2) EisensteinInt) 0 0 = (p : EisensteinInt))
    (h10 : (y : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0 = (r : EisensteinInt))
    (hr : 0 < r) (hp0 : 0 ≤ p) (hpr : p < r) : y ∈ steinbergY ∧ y ≠ 1 := by
  rw [mem_steinbergY_and_ne_one_iff, h00, h10]
  exact ⟨EisensteinInt.isSectorRep_intCast hr,
    (EisensteinInt.isCanonicalResidue_intCast_iff hr (p : EisensteinInt)).mpr
      ⟨by simp, by simp [hr], by simp [hp0], by simp [hpr]⟩⟩

/-- `example31Y1` belongs to $Y(\mathfrak{o})$. -/
theorem example31Y1_mem_steinbergY : example31Y1 ∈ steinbergY :=
  (mem_steinbergY_of_intCast 1 2 rfl rfl (by omega) (by omega) (by omega)).1
/-- `example31Y1` is distinct from $I_2$. -/
theorem example31Y1_ne_one : example31Y1 ≠ 1 :=
  (mem_steinbergY_of_intCast 1 2 rfl rfl (by omega) (by omega) (by omega)).2
/-- `example31Y2` belongs to $Y(\mathfrak{o})$. -/
theorem example31Y2_mem_steinbergY : example31Y2 ∈ steinbergY :=
  (mem_steinbergY_of_intCast 2 3 rfl rfl (by omega) (by omega) (by omega)).1
/-- `example31Y2` is distinct from $I_2$. -/
theorem example31Y2_ne_one : example31Y2 ≠ 1 :=
  (mem_steinbergY_of_intCast 2 3 rfl rfl (by omega) (by omega) (by omega)).2
/-- `example31Y3` belongs to $Y(\mathfrak{o})$. -/
theorem example31Y3_mem_steinbergY : example31Y3 ∈ steinbergY :=
  (mem_steinbergY_of_intCast 2 5 rfl rfl (by omega) (by omega) (by omega)).1
/-- `example31Y3` is distinct from $I_2$. -/
theorem example31Y3_ne_one : example31Y3 ≠ 1 :=
  (mem_steinbergY_of_intCast 2 5 rfl rfl (by omega) (by omega) (by omega)).2
/-- Diagonal torus factor $d = \mathrm{diag}(1, -1, -1) \in D(3)$. -/
@[expose, nolint defsWithUnderscore] def example31D : SpecialLinearGroup (Fin 3) EisensteinInt :=
  mkDiagonalThree 1 (-1) (-1) (by norm_num)
/-- Definitional formula for `Matrix.SpecialLinearGroup.example31D`. -/
theorem example31D_def :
    (example31D : Matrix (Fin 3) (Fin 3) EisensteinInt) = Matrix.diagonal ![1, -1, -1] := rfl
/-- `example31D` belongs to `diagonalThree`. -/
theorem example31D_mem_diagonalThree : example31D ∈ diagonalThree :=
  mkDiagonalThree_mem_diagonalThree 1 (-1) (-1) _
/-- Upper-triangular congruence factor $C = u(0, 15, -39) \in \Gamma_\infty(3)$. -/
@[expose,
  nolint defsWithUnderscore]
def example31C : SpecialLinearGroup (Fin 3) EisensteinInt := mkUpperUnipotent 0 15 (-39)
/-- Definitional formula for `Matrix.SpecialLinearGroup.example31C`. -/
theorem example31C_def :
    (example31C : Matrix (Fin 3) (Fin 3) EisensteinInt) =
      Matrix.of ![![1, 0, 15], ![0, 1, -39], ![0, 0, 1]] := rfl
/-- `example31C` belongs to $\Gamma_\infty(3)$. -/
theorem example31C_mem_gammaInftyThree : example31C ∈ gammaInftyThree :=
  (mkUpperUnipotent_mem_gammaInftyThree_iff 0 15 (-39)).mpr
    ⟨dvd_zero _, ⟨5, by norm_num⟩, ⟨-13, by norm_num⟩⟩
/-- **Verified concrete left Bruhat factorization:**
$A = C \cdot I_3 \cdot d \cdot \varphi_1(y_3) \cdot \varphi_2(y_2) \cdot \varphi_1(y_1)$. -/
theorem example31Matrix_eq_left_bruhat :
    example31Matrix =
      example31C * 1 * example31D * phiOne example31Y3 * phiTwo example31Y2 *
        phiOne example31Y1 := by
  apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> decide
/-- `example31Matrix` belongs to the open left Bruhat cell
`leftCellDeltaOneOne example31Y1 example31Y2 example31Y3 example31D 1`. -/
theorem example31Matrix_mem_leftCellDeltaOneOne :
    example31Matrix ∈ leftCellDeltaOneOne example31Y1 example31Y2 example31Y3 example31D 1 := by
  exact ⟨example31C, example31C_mem_gammaInftyThree, example31Matrix_eq_left_bruhat⟩
/-- `example31Matrix` lies in the open left Bruhat locus `leftLocusDeltaOneOne`. -/
theorem example31Matrix_mem_leftLocusDeltaOneOne : example31Matrix ∈ leftLocusDeltaOneOne := by
  rw [mem_leftLocusDeltaOneOne_iff, example31Matrix_def, Matrix.wedgeTwo_two_zero]; decide

end SpecialLinearGroup
end Matrix

end Papers.arxiv_2306_12615

end
