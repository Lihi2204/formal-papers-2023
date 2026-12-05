module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, Xiaoqi Feng,
   "Some invariants of $U(1,1;\mathbb{H})$ and diagonalization", arXiv:2306.12052 (v1),
   https://arxiv.org/abs/2306.12052. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quaternion.SSpectrum
public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import Mathlib.Algebra.Algebra.Opposite

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Quaternionic Matrix Groups, Operator Spectra, and Real Trace

This module formalizes the matrix-group, similarity, trace, and operator-spectral foundations from
Section 1 of Cailing Yao, Bingzhe Hou, and Xiaoqi Feng, *Some invariants of $U(1,1;\mathbb{H})$
and diagonalization* (`arXiv:2306.12052v1`), under standard Lean axioms.

1. **Matrix groups, $\mathfrak{G}$-similarity, quaternion conjugacy, and real trace**:
   The quaternionic unitary group $\mathrm{Sp}_n(\mathbb{H})$ (`IsQuatUnitary`,
   `quatUnitaryGroup`), subgroup similarity $G^{-1} A G = B$ (`IsGroupSimilar`, `IsGLSimilar`,
   `IsSpSimilar`), the norm-and-real-part characterization of quaternion conjugacy
   $z = q \omega q^{-1}$, and the real-valued trace
   $\mathrm{Tr}(A) = \sum_i (a_{ii} + \overline{a_{ii}}) = 2\,\mathrm{Re}(\sum_i a_{ii})$ together
   with cyclic and similarity invariance (contrasted with an explicit witness that the ordinary
   quaternionic matrix trace fails to be similarity invariant).
2. **Two-sided quaternionic vector spaces and right, left, and $S$-spectra**:
   Right eigenvalues and right spectra (`opRightPointSpectrum`, `opRightSpectrum`) of right
   $\mathbb{H}$-linear operators, left eigenvalues and left spectra (`opLeftPointSpectrum`,
   `opLeftSpectrum`) of left $\mathbb{H}$-linear operators, and $S$-spectra and $S$-point spectra
   (`opSSpectrum`, `opSPointSpectrum`) of bounded right $\mathbb{H}$-linear operators in
   $\mathcal{B}^R(V)$, together with their coincidences in finite dimension and canonical matrix
   bridges on $\mathbb{H}^n$.

## Main declarations

* `Papers.arxiv_2306_12052.IsQuatUnitary`, `Papers.arxiv_2306_12052.quatUnitaryGroup`,
  `Papers.arxiv_2306_12052.IsGroupSimilar`, `Papers.arxiv_2306_12052.IsGLSimilar`,
  `Papers.arxiv_2306_12052.IsSpSimilar`, `Papers.arxiv_2306_12052.quatRealTrace`:
  $\mathrm{Sp}_n(\mathbb{H})$, $\mathfrak{G}$-similarity, and the similarity-invariant real trace.
* `Papers.arxiv_2306_12052.opRightPointSpectrum`, `Papers.arxiv_2306_12052.opRightSpectrum`,
  `Papers.arxiv_2306_12052.opLeftPointSpectrum`, `Papers.arxiv_2306_12052.opLeftSpectrum`,
  `Papers.arxiv_2306_12052.opSSpectrum`, `Papers.arxiv_2306_12052.opSPointSpectrum`,
  `Papers.arxiv_2306_12052.matrixBoundedRightAlgEquiv`:
  operator spectra on two-sided quaternionic spaces, finite-dimensional coincidences, and matrix
  identifications.

## Source correspondence

* `main.tex`, Section 1 (lines 60–133, 217–220):
  - Lines 64–77, 217–220 ($\mathrm{Sp}_n(\mathbb{H})$, $\mathfrak{G}$-similarity, quaternion
    conjugacy, real trace $\mathrm{Tr}$): `exists_ne_zero_conj_eq_iff`, `IsQuatUnitary`,
    `quatUnitaryGroup`, `IsGroupSimilar`, `IsGLSimilar`, `IsSpSimilar`, `quatRealTrace`,
    `coe_quatRealTrace_eq_sum_add_star`, `quatRealTrace_eq_two_mul_re_trace`,
    `quatRealTrace_fin_two`, `quatRealTrace_mul_comm`, `IsGroupSimilar.quatRealTrace_eq`,
    `exists_isGLSimilar_trace_ne`.
  - Lines 78–133, Definition 1.1, Definition 1.2, Definition 1.3, and finite-dimensional
    spectral coincidences:
    `opRightPointSpectrum`, `opRightSpectrum`, `opLeftPointSpectrum`, `opLeftSpectrum`,
    `opSSpectrum`, `opSPointSpectrum`, `opRightPointSpectrum_eq_opRightSpectrum`,
    `opLeftPointSpectrum_eq_opLeftSpectrum`, `opSPointSpectrum_eq_opSSpectrum`,
    `matrixLeftSpectrum_eq_leftEigenvalues`, `matrixBoundedRightAlgEquiv`,
    `opSSpectrum_matrixBoundedRightOp`, `mem_sSpectrum_matrix_iff_exists_ne_zero`.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2306_12052

/-! ### 1. Quaternion similarity, matrix groups, $\mathfrak{G}$-similarity, and real trace -/

section SimilarityAndTrace

/-- Bridge between left-conjugation $z = q \omega q^{-1}$ ($q \neq 0$) and
`Quaternion.IsQuatSimilar`. -/
theorem quatSimilar_iff_isQuatSimilar (z ω : ℍ[ℝ]) :
    (∃ q : ℍ[ℝ], q ≠ 0 ∧ z = q * ω * q⁻¹) ↔ Quaternion.IsQuatSimilar z ω := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hsim : Quaternion.IsQuatSimilar ω (q * ω * q⁻¹) :=
      (Quaternion.isQuatSimilar_iff ω (q * ω * q⁻¹)).mpr ⟨q⁻¹, inv_ne_zero hq, by simp⟩
    exact Quaternion.IsQuatSimilar.symm hsim
  · intro h
    obtain ⟨u, hu, hEq⟩ := (Quaternion.isQuatSimilar_iff _ _).mp
      (Quaternion.IsQuatSimilar.symm h)
    exact ⟨u⁻¹, inv_ne_zero hu, by simp [hEq]⟩

/-- Two real quaternions $z, \omega \in \mathbb{H}$ satisfy $z = q \omega q^{-1}$ for some
nonzero $q \in \mathbb{H}$ if and only if $\|z\| = \|\omega\|$ and
$\mathrm{Re}(z) = \mathrm{Re}(\omega)$. -/
theorem exists_ne_zero_conj_eq_iff (z ω : ℍ[ℝ]) :
    (∃ q : ℍ[ℝ], q ≠ 0 ∧ z = q * ω * q⁻¹) ↔ ‖z‖ = ‖ω‖ ∧ z.re = ω.re := by
  rw [quatSimilar_iff_isQuatSimilar, Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq, and_comm]
  refine and_congr ?_ Iff.rfl
  rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq, ← sq]
  exact sq_eq_sq₀ (norm_nonneg z) (norm_nonneg ω)

/-- Predicate that a square quaternionic matrix $U \in M_n(\mathbb{H})$ is unitary:
$U^* U = I_n$ and $U U^* = I_n$. -/
def IsQuatUnitary {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℍ[ℝ]) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- Definitional expansion of `IsQuatUnitary`. -/
theorem isQuatUnitary_def {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℍ[ℝ]) :
    IsQuatUnitary U = (Uᴴ * U = 1 ∧ U * Uᴴ = 1) := rfl

@[simp, grind =]
theorem isQuatUnitary_iff {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℍ[ℝ]) :
    IsQuatUnitary U ↔ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := Iff.rfl

/-- Over $\mathbb{H}$, $U$ is unitary iff $U^* U = I_n$. -/
theorem isQuatUnitary_iff_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ]) : IsQuatUnitary U ↔ Uᴴ * U = 1 :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Matrix.mul_eq_one_iff_eq_one_mul U Uᴴ).mpr h⟩⟩

/-- Over $\mathbb{H}$, $U$ is unitary iff $U U^* = I_n$. -/
theorem isQuatUnitary_iff_mul_conjTranspose_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ]) : IsQuatUnitary U ↔ U * Uᴴ = 1 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(Matrix.mul_eq_one_iff_eq_one_mul U Uᴴ).mp h, h⟩⟩

/-- Equivalence between `IsQuatUnitary` and membership in `unitary (Matrix n n ℍ[ℝ])`. -/
theorem isQuatUnitary_iff_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ]) : IsQuatUnitary U ↔ U ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, isQuatUnitary_iff]

/-- Every quaternionic unitary matrix is invertible in $M_n(\mathbb{H})$. -/
theorem IsQuatUnitary.isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℍ[ℝ]} (hU : IsQuatUnitary U) : IsUnit U :=
  ⟨⟨U, Uᴴ, hU.2, hU.1⟩, rfl⟩

/-- The quaternionic unitary group $\mathrm{Sp}_n(\mathbb{H})$ as a subgroup of
$\mathrm{GL}_n(\mathbb{H}) = (M_n(\mathbb{H}))^\times$. -/
def quatUnitaryGroup (n : Type*) [Fintype n] [DecidableEq n] :
    Subgroup (Matrix n n ℍ[ℝ])ˣ where
  carrier := { g | IsQuatUnitary (g : Matrix n n ℍ[ℝ]) }
  one_mem' := by simp [IsQuatUnitary]
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨?_, ?_⟩
    · calc
        ((g₁ * g₂ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ])ᴴ * (↑(g₁ * g₂) : Matrix n n ℍ[ℝ])
          = (g₂ : Matrix n n ℍ[ℝ])ᴴ * ((g₁ : Matrix n n ℍ[ℝ])ᴴ * (g₁ : Matrix n n ℍ[ℝ])) *
              (g₂ : Matrix n n ℍ[ℝ]) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h₁.1, Matrix.mul_one, h₂.1]
    · calc
        ((g₁ * g₂ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]) *
            ((g₁ * g₂ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ])ᴴ
          = (g₁ : Matrix n n ℍ[ℝ]) * ((g₂ : Matrix n n ℍ[ℝ]) * (g₂ : Matrix n n ℍ[ℝ])ᴴ) *
              (g₁ : Matrix n n ℍ[ℝ])ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h₂.2, Matrix.mul_one, h₁.2]
  inv_mem' {g} hg := by
    have hinv : ((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]) = (g : Matrix n n ℍ[ℝ])ᴴ := by
      calc
        ((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ])
          = ((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]) *
              ((g : Matrix n n ℍ[ℝ]) * (g : Matrix n n ℍ[ℝ])ᴴ) := by rw [hg.2, Matrix.mul_one]
        _ = (((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]) * (g : Matrix n n ℍ[ℝ])) *
              (g : Matrix n n ℍ[ℝ])ᴴ := by rw [Matrix.mul_assoc]
        _ = (g : Matrix n n ℍ[ℝ])ᴴ := by rw [Units.inv_mul, Matrix.one_mul]
    change IsQuatUnitary ((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ])
    rw [hinv]
    exact ⟨by simpa using hg.2, by simpa using hg.1⟩

@[simp, grind =]
theorem mem_quatUnitaryGroup_iff {n : Type*} [Fintype n] [DecidableEq n]
    (g : (Matrix n n ℍ[ℝ])ˣ) :
    g ∈ quatUnitaryGroup n ↔ IsQuatUnitary (g : Matrix n n ℍ[ℝ]) := Iff.rfl

/-- For $g \in \mathrm{Sp}_n(\mathbb{H})$, $g^{-1} = g^*$. -/
theorem val_inv_of_mem_quatUnitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {g : (Matrix n n ℍ[ℝ])ˣ} (hg : g ∈ quatUnitaryGroup n) :
    ((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]) = (g : Matrix n n ℍ[ℝ])ᴴ := by
  calc
    ((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ])
      = ((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]) *
          ((g : Matrix n n ℍ[ℝ]) * (g : Matrix n n ℍ[ℝ])ᴴ) := by rw [hg.2, Matrix.mul_one]
    _ = (((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]) * (g : Matrix n n ℍ[ℝ])) *
          (g : Matrix n n ℍ[ℝ])ᴴ := by rw [Matrix.mul_assoc]
    _ = (g : Matrix n n ℍ[ℝ])ᴴ := by rw [Units.inv_mul, Matrix.one_mul]

/-- Subgroup similarity ($\mathfrak{G}$-similarity) of square matrices over a ring $R$:
$A$ is $G$-similar to $B$ if there exists $g \in G$ such that $g^{-1} A g = B$. -/
def IsGroupSimilar {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (G : Subgroup (Matrix n n R)ˣ) (A B : Matrix n n R) : Prop :=
  ∃ g ∈ G, ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A * (g : Matrix n n R) = B

/-- Definitional expansion of `IsGroupSimilar`. -/
theorem isGroupSimilar_def {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (G : Subgroup (Matrix n n R)ˣ) (A B : Matrix n n R) :
    IsGroupSimilar G A B =
      (∃ g ∈ G, ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A * (g : Matrix n n R) = B) := rfl

@[simp, grind =]
theorem isGroupSimilar_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (G : Subgroup (Matrix n n R)ˣ) (A B : Matrix n n R) :
    IsGroupSimilar G A B ↔
      ∃ g ∈ G, ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A * (g : Matrix n n R) = B := Iff.rfl

/-- Equivalent formulation of `IsGroupSimilar` via left conjugation $x A x^{-1} = B$ ($x \in G$). -/
theorem isGroupSimilar_iff_exists_conj_inv {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (G : Subgroup (Matrix n n R)ˣ) (A B : Matrix n n R) :
    IsGroupSimilar G A B ↔
      ∃ x ∈ G, (x : Matrix n n R) * A * ((x⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) = B := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g⁻¹, G.inv_mem hg, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, G.inv_mem hx, by simp⟩

/-- `IsGroupSimilar G` is reflexive. -/
@[refl]
theorem IsGroupSimilar.refl {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (G : Subgroup (Matrix n n R)ˣ) (A : Matrix n n R) : IsGroupSimilar G A A :=
  ⟨1, G.one_mem, by simp⟩

/-- `IsGroupSimilar G` is symmetric. -/
@[symm]
theorem IsGroupSimilar.symm {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {G : Subgroup (Matrix n n R)ˣ} {A B : Matrix n n R} (h : IsGroupSimilar G A B) :
    IsGroupSimilar G B A := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
  calc
    (((g⁻¹)⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) *
        (((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A * (g : Matrix n n R)) *
        ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)
      = ((g : Matrix n n R) * ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) * A *
          ((g : Matrix n n R) * ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by
            simp only [inv_inv, Matrix.mul_assoc]
    _ = A := by simp only [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- `IsGroupSimilar G` is transitive. -/
@[trans]
theorem IsGroupSimilar.trans {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {G : Subgroup (Matrix n n R)ˣ} {A B C : Matrix n n R}
    (hAB : IsGroupSimilar G A B) (hBC : IsGroupSimilar G B C) : IsGroupSimilar G A C := by
  obtain ⟨g₁, hg₁, rfl⟩ := hAB
  obtain ⟨g₂, hg₂, rfl⟩ := hBC
  refine ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, ?_⟩
  simp [mul_inv_rev, Matrix.mul_assoc]

/-- `IsGroupSimilar G` is an equivalence relation on `Matrix n n R`. -/
theorem isGroupSimilar_equivalence {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (G : Subgroup (Matrix n n R)ˣ) : Equivalence (IsGroupSimilar G) :=
  ⟨IsGroupSimilar.refl G, IsGroupSimilar.symm, IsGroupSimilar.trans⟩

/-- Monotonicity of subgroup similarity with respect to subgroup inclusion. -/
theorem IsGroupSimilar.mono {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {G H : Subgroup (Matrix n n R)ˣ} (hGH : G ≤ H) {A B : Matrix n n R}
    (h : IsGroupSimilar G A B) : IsGroupSimilar H A B := by
  obtain ⟨g, hg, hEq⟩ := h
  exact ⟨g, hGH hg, hEq⟩

/-- General linear similarity ($\mathrm{GL}_n(R)$-similarity) of square matrices over $R$. -/
def IsGLSimilar {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A B : Matrix n n R) : Prop :=
  IsGroupSimilar ⊤ A B

/-- Definitional expansion of `IsGLSimilar`. -/
theorem isGLSimilar_def {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A B : Matrix n n R) : IsGLSimilar A B = IsGroupSimilar ⊤ A B := rfl

/-- Unconstrained unit characterization of `IsGLSimilar` via $g^{-1} A g = B$. -/
@[simp, grind =]
theorem isGLSimilar_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A B : Matrix n n R) :
    IsGLSimilar A B ↔
      ∃ g : (Matrix n n R)ˣ, ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A *
        (g : Matrix n n R) = B := by
  simp [IsGLSimilar]

/-- Equivalent unit characterization of `IsGLSimilar` via $x A x^{-1} = B$. -/
theorem isGLSimilar_iff_exists_conj_inv {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A B : Matrix n n R) :
    IsGLSimilar A B ↔
      ∃ x : (Matrix n n R)ˣ, (x : Matrix n n R) * A *
        ((x⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) = B := by
  simpa [IsGLSimilar] using isGroupSimilar_iff_exists_conj_inv (⊤ : Subgroup (Matrix n n R)ˣ) A B

/-- `IsGLSimilar` is an equivalence relation on `Matrix n n R`. -/
theorem isGLSimilar_equivalence {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] :
    Equivalence (IsGLSimilar (n := n) (R := R)) :=
  isGroupSimilar_equivalence ⊤

/-- Any $G$-similar pair of matrices is $\mathrm{GL}_n(R)$-similar. -/
theorem IsGroupSimilar.isGLSimilar {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {G : Subgroup (Matrix n n R)ˣ} {A B : Matrix n n R} (h : IsGroupSimilar G A B) :
    IsGLSimilar A B :=
  h.mono le_top

/-- Quaternionic unitary equivalence ($\mathrm{Sp}_n(\mathbb{H})$-similarity) on
$M_n(\mathbb{H})$. -/
def IsSpSimilar {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℍ[ℝ]) : Prop :=
  IsGroupSimilar (quatUnitaryGroup n) A B

/-- Definitional expansion of `IsSpSimilar`. -/
theorem isSpSimilar_def {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℍ[ℝ]) :
    IsSpSimilar A B = IsGroupSimilar (quatUnitaryGroup n) A B := rfl

/-- Characterization of `IsSpSimilar` via a unitary matrix $U$ satisfying $U^* A U = B$. -/
theorem isSpSimilar_iff_exists_isQuatUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℍ[ℝ]) :
    IsSpSimilar A B ↔ ∃ U : Matrix n n ℍ[ℝ], IsQuatUnitary U ∧ Uᴴ * A * U = B := by
  rw [isSpSimilar_def, isGroupSimilar_iff]
  constructor
  · rintro ⟨g, hg, hEq⟩
    exact ⟨g, hg, by rwa [val_inv_of_mem_quatUnitaryGroup hg] at hEq⟩
  · rintro ⟨U, hU, hEq⟩
    let g : (Matrix n n ℍ[ℝ])ˣ := ⟨U, Uᴴ, hU.2, hU.1⟩
    exact ⟨g, hU, hEq⟩

/-- The real-valued quaternionic matrix trace
$\mathrm{Tr}(A) = \sum_{i} \mathrm{Re}(A_{ii} + \overline{A_{ii}})$ on $M_n(\mathbb{H})$. -/
def quatRealTrace {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) : ℝ :=
  ∑ i : n, (A i i + star (A i i)).re

/-- Definitional expansion of `quatRealTrace`. -/
theorem quatRealTrace_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    quatRealTrace A = ∑ i : n, (A i i + star (A i i)).re := rfl

/-- The sum $\sum_i (A_{ii} + \overline{A_{ii}})$ in $\mathbb{H}$ lies in $\mathbb{R}$ and equals
`quatRealTrace A`. -/
theorem coe_quatRealTrace_eq_sum_add_star {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    ((quatRealTrace A : ℝ) : ℍ[ℝ]) = ∑ i : n, (A i i + star (A i i)) := by
  have hterm : ∀ q : ℍ[ℝ], (((q + star q).re : ℝ) : ℍ[ℝ]) = q + star q := fun q ↦ by
    ext <;> simp
  rw [quatRealTrace_def, ← Quaternion.algebraMap_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hterm (A i i)

/-- Formula $\mathrm{Tr}(A) = 2 \sum_i \mathrm{Re}(A_{ii})$. -/
theorem quatRealTrace_eq_two_mul_sum_re {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    quatRealTrace A = 2 * ∑ i : n, (A i i).re := by
  rw [quatRealTrace_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [two_mul]

/-- Formula $\mathrm{Tr}(A) = 2\,\mathrm{Re}(\mathrm{trace}(A))$. -/
theorem quatRealTrace_eq_two_mul_re_trace {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    quatRealTrace A = 2 * (Matrix.trace A).re := by
  rw [quatRealTrace_eq_two_mul_sum_re, Matrix.trace]
  congr 1
  exact (map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) (fun i : n ↦ A i i) Finset.univ).symm

/-- Explicit $2 \times 2$ formula
$\mathrm{Tr}(T) = 2(\mathrm{Re}(T_{00}) + \mathrm{Re}(T_{11}))$. -/
@[simp, grind =]
theorem quatRealTrace_fin_two (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    quatRealTrace T = 2 * ((T 0 0).re + (T 1 1).re) := by
  rw [quatRealTrace_eq_two_mul_sum_re, Fin.sum_univ_two]

@[simp, grind =]
theorem quatRealTrace_zero {n : Type*} [Fintype n] :
    quatRealTrace (0 : Matrix n n ℍ[ℝ]) = 0 := by
  simp [quatRealTrace_def]

@[simp, grind =]
theorem quatRealTrace_one {n : Type*} [Fintype n] [DecidableEq n] :
    quatRealTrace (1 : Matrix n n ℍ[ℝ]) = 2 * Fintype.card n := by
  rw [quatRealTrace_eq_two_mul_sum_re]
  simp

theorem quatRealTrace_add {n : Type*} [Fintype n] (A B : Matrix n n ℍ[ℝ]) :
    quatRealTrace (A + B) = quatRealTrace A + quatRealTrace B := by
  rw [quatRealTrace_eq_two_mul_sum_re, quatRealTrace_eq_two_mul_sum_re,
    quatRealTrace_eq_two_mul_sum_re]
  simp [Finset.sum_add_distrib, mul_add]

@[simp, grind =]
theorem quatRealTrace_neg {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    quatRealTrace (-A) = -quatRealTrace A := by
  rw [quatRealTrace_eq_two_mul_sum_re, quatRealTrace_eq_two_mul_sum_re]
  simp [Finset.sum_neg_distrib]

theorem quatRealTrace_sub {n : Type*} [Fintype n] (A B : Matrix n n ℍ[ℝ]) :
    quatRealTrace (A - B) = quatRealTrace A - quatRealTrace B := by
  rw [sub_eq_add_neg, quatRealTrace_add, quatRealTrace_neg, sub_eq_add_neg]

theorem quatRealTrace_smul {n : Type*} [Fintype n] (r : ℝ) (A : Matrix n n ℍ[ℝ]) :
    quatRealTrace (r • A) = r * quatRealTrace A := by
  rw [quatRealTrace_eq_two_mul_sum_re, quatRealTrace_eq_two_mul_sum_re]
  simp only [Matrix.smul_apply, Quaternion.re_smul, smul_eq_mul, ← Finset.mul_sum]
  ring

@[simp, grind =]
theorem quatRealTrace_conjTranspose {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    quatRealTrace Aᴴ = quatRealTrace A := by
  rw [quatRealTrace_eq_two_mul_sum_re, quatRealTrace_eq_two_mul_sum_re]
  simp

/-- Cyclic invariance $\mathrm{Tr}(A B) = \mathrm{Tr}(B A)$ of `quatRealTrace`. -/
theorem quatRealTrace_mul_comm {n : Type*} [Fintype n] (A B : Matrix n n ℍ[ℝ]) :
    quatRealTrace (A * B) = quatRealTrace (B * A) := by
  have hre_comm : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q ↦ by
    simp only [Quaternion.re_mul]; ring
  have hre_sum : ∀ f : n → ℍ[ℝ], (∑ j : n, f j).re = ∑ j : n, (f j).re := fun f ↦
    map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) f Finset.univ
  rw [quatRealTrace_eq_two_mul_sum_re, quatRealTrace_eq_two_mul_sum_re]
  congr 1
  simp only [Matrix.mul_apply, hre_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hre_comm (A j i) (B i j)

/-- Conjugation by inverse matrices $Q P = I_n$ preserves `quatRealTrace`. -/
theorem quatRealTrace_conj_of_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℍ[ℝ]} (hQP : Q * P = 1) (A : Matrix n n ℍ[ℝ]) :
    quatRealTrace (P * A * Q) = quatRealTrace A := by
  rw [quatRealTrace_mul_comm (P * A) Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

@[simp, grind =]
theorem quatRealTrace_units_inv_conj {n : Type*} [Fintype n] [DecidableEq n]
    (g : (Matrix n n ℍ[ℝ])ˣ) (A : Matrix n n ℍ[ℝ]) :
    quatRealTrace (((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]) * A *
      (g : Matrix n n ℍ[ℝ])) = quatRealTrace A :=
  quatRealTrace_conj_of_inv_mul (Units.mul_inv g) A

@[simp, grind =]
theorem quatRealTrace_units_conj {n : Type*} [Fintype n] [DecidableEq n]
    (g : (Matrix n n ℍ[ℝ])ˣ) (A : Matrix n n ℍ[ℝ]) :
    quatRealTrace ((g : Matrix n n ℍ[ℝ]) * A *
      ((g⁻¹ : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ])) = quatRealTrace A :=
  quatRealTrace_conj_of_inv_mul (Units.inv_mul g) A

/-- `quatRealTrace` is invariant under $\mathfrak{G}$-similarity for every subgroup
$G \le \mathrm{GL}_n(\mathbb{H})$. -/
theorem IsGroupSimilar.quatRealTrace_eq {n : Type*} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix n n ℍ[ℝ])ˣ} {A B : Matrix n n ℍ[ℝ]} (h : IsGroupSimilar G A B) :
    quatRealTrace A = quatRealTrace B := by
  obtain ⟨g, _, rfl⟩ := h
  exact (quatRealTrace_units_inv_conj g A).symm

/-- `quatRealTrace` is invariant under $\mathrm{GL}_n(\mathbb{H})$-similarity. -/
theorem IsGLSimilar.quatRealTrace_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℍ[ℝ]} (h : IsGLSimilar A B) :
    quatRealTrace A = quatRealTrace B :=
  IsGroupSimilar.quatRealTrace_eq h

/-- Witness that the ordinary quaternionic matrix trace `Matrix.trace` fails to be invariant under
$\mathrm{GL}_2(\mathbb{H})$-similarity (even $\mathrm{Sp}_2(\mathbb{H})$-similarity), whereas
`quatRealTrace` is preserved. -/
theorem exists_isGLSimilar_trace_ne :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsSpSimilar A B ∧ IsGLSimilar A B ∧
        Matrix.trace A ≠ Matrix.trace B ∧ quatRealTrace A = quatRealTrace B := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![qi, 0], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![-qi, 0], ![0, 0]]
  let U : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![qj, 0], ![0, 1]]
  have hU_unit : IsQuatUnitary U := by
    refine ⟨?_, ?_⟩ <;>
    · ext r c <;> fin_cases r <;> fin_cases c <;>
        simp [U, qj, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : Uᴴ * A * U = B := by
    ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [U, A, B, qi, qj, Matrix.mul_apply, Fin.sum_univ_two]
  have hSp : IsSpSimilar A B := (isSpSimilar_iff_exists_isQuatUnitary A B).mpr ⟨U, hU_unit, hconj⟩
  refine ⟨A, B, hSp, hSp.isGLSimilar, ?_, hSp.isGLSimilar.quatRealTrace_eq⟩
  intro htr
  have him : (Matrix.trace A).imI = (Matrix.trace B).imI := congrArg QuaternionAlgebra.imI htr
  simp [A, B, qi, Matrix.trace, Fin.sum_univ_two] at him
  norm_num at him

end SimilarityAndTrace

/-! ### 2. Two-sided quaternionic vector spaces and right, left, and $S$-spectra -/

section OperatorSpectra

private theorem module_finite_real_quat : Module.Finite ℝ ℍ[ℝ] :=
  inferInstance

private theorem module_finite_real_quat_op : Module.Finite ℝ ℍ[ℝ]ᵐᵒᵖ := by
  have : Module.Finite ℝ ℍ[ℝ] := module_finite_real_quat
  exact Module.Finite.equiv (MulOpposite.opLinearEquiv ℝ)

/-- The right point spectrum (set of right eigenvalues)
$\sigma_{Rp}(T) = \{s \in \mathbb{H} \mid \exists v \neq 0,\; T v - v s = 0\}$ of a right
$\mathbb{H}$-linear operator $T : V \to_{\mathbb{H}^{\mathrm{op}}} V$. -/
def opRightPointSpectrum {V : Type*} [AddCommGroup V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    (T : V →ₗ[ℍ[ℝ]ᵐᵒᵖ] V) : Set ℍ[ℝ] :=
  { s : ℍ[ℝ] | ∃ v : V, v ≠ 0 ∧ T v - MulOpposite.op s • v = 0 }

/-- Definitional expansion of `opRightPointSpectrum`. -/
theorem opRightPointSpectrum_def {V : Type*} [AddCommGroup V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    (T : V →ₗ[ℍ[ℝ]ᵐᵒᵖ] V) :
    opRightPointSpectrum T =
      { s : ℍ[ℝ] | ∃ v : V, v ≠ 0 ∧ T v - MulOpposite.op s • v = 0 } := rfl

@[simp, grind =]
theorem mem_opRightPointSpectrum_iff {V : Type*} [AddCommGroup V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    (T : V →ₗ[ℍ[ℝ]ᵐᵒᵖ] V) (s : ℍ[ℝ]) :
    s ∈ opRightPointSpectrum T ↔ ∃ v : V, v ≠ 0 ∧ T v - MulOpposite.op s • v = 0 := Iff.rfl

/-- The right spectrum $\sigma_R(T) = \{s \in \mathbb{H} \mid T - I s \text{ is not invertible}\}$
of a right $\mathbb{H}$-linear operator $T : V \to_{\mathbb{H}^{\mathrm{op}}} V$, where
$(I s)(v) = v s$. -/
def opRightSpectrum {V : Type*} [AddCommGroup V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    (T : V →ₗ[ℍ[ℝ]ᵐᵒᵖ] V) : Set ℍ[ℝ] :=
  { s : ℍ[ℝ] | ¬ Function.Bijective (fun v : V ↦ T v - MulOpposite.op s • v) }

/-- Definitional expansion of `opRightSpectrum`. -/
theorem opRightSpectrum_def {V : Type*} [AddCommGroup V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    (T : V →ₗ[ℍ[ℝ]ᵐᵒᵖ] V) :
    opRightSpectrum T =
      { s : ℍ[ℝ] | ¬ Function.Bijective (fun v : V ↦ T v - MulOpposite.op s • v) } := rfl

@[simp, grind =]
theorem mem_opRightSpectrum_iff {V : Type*} [AddCommGroup V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    (T : V →ₗ[ℍ[ℝ]ᵐᵒᵖ] V) (s : ℍ[ℝ]) :
    s ∈ opRightSpectrum T ↔ ¬ Function.Bijective (fun v : V ↦ T v - MulOpposite.op s • v) :=
  Iff.rfl

/-- Every right eigenvalue belongs to the right spectrum:
$\sigma_{Rp}(T) \subseteq \sigma_R(T)$. -/
theorem opRightPointSpectrum_subset_opRightSpectrum {V : Type*} [AddCommGroup V]
    [Module ℍ[ℝ]ᵐᵒᵖ V] (T : V →ₗ[ℍ[ℝ]ᵐᵒᵖ] V) :
    opRightPointSpectrum T ⊆ opRightSpectrum T := by
  rintro s ⟨v, hv0, hv⟩ hbij
  exact hv0 (hbij.1 (by simp [hv]))

/-- The left point spectrum (set of left eigenvalues)
$\sigma_{Lp}(T) = \{s \in \mathbb{H} \mid \exists v \neq 0,\; T v - s v = 0\}$ of a left
$\mathbb{H}$-linear operator $T : V \to_{\mathbb{H}} V$. -/
def opLeftPointSpectrum {V : Type*} [AddCommGroup V] [Module ℍ[ℝ] V]
    (T : V →ₗ[ℍ[ℝ]] V) : Set ℍ[ℝ] :=
  { s : ℍ[ℝ] | ∃ v : V, v ≠ 0 ∧ T v - s • v = 0 }

/-- Definitional expansion of `opLeftPointSpectrum`. -/
theorem opLeftPointSpectrum_def {V : Type*} [AddCommGroup V] [Module ℍ[ℝ] V]
    (T : V →ₗ[ℍ[ℝ]] V) :
    opLeftPointSpectrum T = { s : ℍ[ℝ] | ∃ v : V, v ≠ 0 ∧ T v - s • v = 0 } := rfl

@[simp, grind =]
theorem mem_opLeftPointSpectrum_iff {V : Type*} [AddCommGroup V] [Module ℍ[ℝ] V]
    (T : V →ₗ[ℍ[ℝ]] V) (s : ℍ[ℝ]) :
    s ∈ opLeftPointSpectrum T ↔ ∃ v : V, v ≠ 0 ∧ T v - s • v = 0 := Iff.rfl

/-- The left spectrum $\sigma_L(T) = \{s \in \mathbb{H} \mid T - s I \text{ is not invertible}\}$
of a left $\mathbb{H}$-linear operator $T : V \to_{\mathbb{H}} V$, where $(s I)(v) = s v$. -/
def opLeftSpectrum {V : Type*} [AddCommGroup V] [Module ℍ[ℝ] V]
    (T : V →ₗ[ℍ[ℝ]] V) : Set ℍ[ℝ] :=
  { s : ℍ[ℝ] | ¬ Function.Bijective (fun v : V ↦ T v - s • v) }

/-- Definitional expansion of `opLeftSpectrum`. -/
theorem opLeftSpectrum_def {V : Type*} [AddCommGroup V] [Module ℍ[ℝ] V]
    (T : V →ₗ[ℍ[ℝ]] V) :
    opLeftSpectrum T = { s : ℍ[ℝ] | ¬ Function.Bijective (fun v : V ↦ T v - s • v) } := rfl

@[simp, grind =]
theorem mem_opLeftSpectrum_iff {V : Type*} [AddCommGroup V] [Module ℍ[ℝ] V]
    (T : V →ₗ[ℍ[ℝ]] V) (s : ℍ[ℝ]) :
    s ∈ opLeftSpectrum T ↔ ¬ Function.Bijective (fun v : V ↦ T v - s • v) := Iff.rfl

/-- Every left eigenvalue belongs to the left spectrum:
$\sigma_{Lp}(T) \subseteq \sigma_L(T)$. -/
theorem opLeftPointSpectrum_subset_opLeftSpectrum {V : Type*} [AddCommGroup V] [Module ℍ[ℝ] V]
    (T : V →ₗ[ℍ[ℝ]] V) :
    opLeftPointSpectrum T ⊆ opLeftSpectrum T := by
  rintro s ⟨v, hv0, hv⟩ hbij
  exact hv0 (hbij.1 (by simp [hv]))

/-- Bounded $\mathbb{R}$-linear operator $v \mapsto T v - v s$ associated to
$T \in \mathcal{B}^R(V)$ and $s \in \mathbb{H}$. -/
noncomputable def rightShiftRealCLM {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Module ℍ[ℝ]ᵐᵒᵖ V] [IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ V] [ContinuousConstSMul ℍ[ℝ]ᵐᵒᵖ V]
    (T : V →L[ℍ[ℝ]ᵐᵒᵖ] V) (s : ℍ[ℝ]) : V →L[ℝ] V :=
  ContinuousLinearMap.mk
    { toFun := fun v ↦ T v - MulOpposite.op s • v
      map_add' := fun u v ↦ by simp [smul_add, sub_add_sub_comm]
      map_smul' := fun r v ↦ by
        have hT : T (r • v) = r • T v := by
          rw [← one_smul ℍ[ℝ]ᵐᵒᵖ v, ← smul_assoc, T.map_smul, smul_assoc, one_smul]
          simp
        have hS : MulOpposite.op s • (r • v) = r • (MulOpposite.op s • v) := by
          calc
            MulOpposite.op s • (r • v)
              = MulOpposite.op s • ((r • (1 : ℍ[ℝ]ᵐᵒᵖ)) • v) := by rw [smul_assoc, one_smul]
            _ = (MulOpposite.op s * (r • (1 : ℍ[ℝ]ᵐᵒᵖ))) • v := (mul_smul _ _ _).symm
            _ = (r • MulOpposite.op s) • v := by rw [Algebra.mul_smul_comm, mul_one]
            _ = r • (MulOpposite.op s • v) := smul_assoc _ _ _
        simp [hT, hS, smul_sub] }
    (T.continuous.sub (continuous_const_smul (MulOpposite.op s)))

/-- Bounded $\mathbb{R}$-linear operator $v \mapsto T v - s v$ associated to
$T \in \mathcal{B}^L(V)$ and $s \in \mathbb{H}$. -/
noncomputable def leftShiftRealCLM {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Module ℍ[ℝ] V] [IsScalarTower ℝ ℍ[ℝ] V] [ContinuousConstSMul ℍ[ℝ] V]
    (T : V →L[ℍ[ℝ]] V) (s : ℍ[ℝ]) : V →L[ℝ] V :=
  ContinuousLinearMap.mk
    { toFun := fun v ↦ T v - s • v
      map_add' := fun u v ↦ by simp [smul_add, sub_add_sub_comm]
      map_smul' := fun r v ↦ by
        have hT : T (r • v) = r • T v := by
          rw [← one_smul ℍ[ℝ] v, ← smul_assoc, T.map_smul, smul_assoc, one_smul]
          simp
        have hS : s • (r • v) = r • (s • v) := by
          calc
            s • (r • v) = s • ((r • (1 : ℍ[ℝ])) • v) := by rw [smul_assoc, one_smul]
            _ = (s * (r • (1 : ℍ[ℝ]))) • v := (mul_smul _ _ _).symm
            _ = (r • s) • v := by rw [Algebra.mul_smul_comm, mul_one]
            _ = r • (s • v) := smul_assoc _ _ _
        simp [hT, hS, smul_sub] }
    (T.continuous.sub (continuous_const_smul s))

/-- On a Banach space $V$ with bounded right $\mathbb{H}$-multiplication, $s \in \sigma_R(T)$ for
$T \in \mathcal{B}^R(V)$ iff `rightShiftRealCLM T s` is not a unit in $V \to_L[\mathbb{R}] V$. -/
theorem mem_opRightSpectrum_iff_not_isUnit_clm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [Module ℍ[ℝ]ᵐᵒᵖ V] [IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ V] [ContinuousConstSMul ℍ[ℝ]ᵐᵒᵖ V]
    (T : V →L[ℍ[ℝ]ᵐᵒᵖ] V) (s : ℍ[ℝ]) :
    s ∈ opRightSpectrum T.toLinearMap ↔ ¬ IsUnit (rightShiftRealCLM T s) := by
  let L := rightShiftRealCLM T s
  rw [mem_opRightSpectrum_iff]
  refine not_congr ⟨fun hbij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hker : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hbij.1
    have hran : L.range = ⊤ := LinearMap.range_eq_top.mpr hbij.2
    let e : V ≃L[ℝ] V := ContinuousLinearEquiv.ofBijective L hker hran
    exact ⟨⟨L, e.symm.toContinuousLinearMap,
      ContinuousLinearMap.ext e.apply_symm_apply,
      ContinuousLinearMap.ext e.symm_apply_apply⟩, rfl⟩
  · refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(↑u⁻¹ : V →L[ℝ] V) y, ?_⟩⟩
    · have h1 := congrArg (↑u⁻¹ : V →L[ℝ] V) (show (u : V →L[ℝ] V) x = (u : V →L[ℝ] V) y by
        simpa [L, rightShiftRealCLM, hu] using hxy)
      have h2 := congrArg (fun M : V →L[ℝ] V ↦ M x) (Units.inv_mul u)
      have h3 := congrArg (fun M : V →L[ℝ] V ↦ M y) (Units.inv_mul u)
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        one_apply_eq_self] at h2 h3
      exact h2.symm.trans (h1.trans h3)
    · have h2 := congrArg (fun M : V →L[ℝ] V ↦ M y) (Units.mul_inv u)
      simpa [ContinuousLinearMap.mul_def, L, rightShiftRealCLM, hu] using h2

/-- On a Banach space $V$ with bounded left $\mathbb{H}$-multiplication, $s \in \sigma_L(T)$ for
$T \in \mathcal{B}^L(V)$ iff `leftShiftRealCLM T s` is not a unit in $V \to_L[\mathbb{R}] V$. -/
theorem mem_opLeftSpectrum_iff_not_isUnit_clm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [Module ℍ[ℝ] V] [IsScalarTower ℝ ℍ[ℝ] V] [ContinuousConstSMul ℍ[ℝ] V]
    (T : V →L[ℍ[ℝ]] V) (s : ℍ[ℝ]) :
    s ∈ opLeftSpectrum T.toLinearMap ↔ ¬ IsUnit (leftShiftRealCLM T s) := by
  let L := leftShiftRealCLM T s
  rw [mem_opLeftSpectrum_iff]
  refine not_congr ⟨fun hbij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hker : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hbij.1
    have hran : L.range = ⊤ := LinearMap.range_eq_top.mpr hbij.2
    let e : V ≃L[ℝ] V := ContinuousLinearEquiv.ofBijective L hker hran
    exact ⟨⟨L, e.symm.toContinuousLinearMap,
      ContinuousLinearMap.ext e.apply_symm_apply,
      ContinuousLinearMap.ext e.symm_apply_apply⟩, rfl⟩
  · refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(↑u⁻¹ : V →L[ℝ] V) y, ?_⟩⟩
    · have h1 := congrArg (↑u⁻¹ : V →L[ℝ] V) (show (u : V →L[ℝ] V) x = (u : V →L[ℝ] V) y by
        simpa [L, leftShiftRealCLM, hu] using hxy)
      have h2 := congrArg (fun M : V →L[ℝ] V ↦ M x) (Units.inv_mul u)
      have h3 := congrArg (fun M : V →L[ℝ] V ↦ M y) (Units.inv_mul u)
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        one_apply_eq_self] at h2 h3
      exact h2.symm.trans (h1.trans h3)
    · have h2 := congrArg (fun M : V →L[ℝ] V ↦ M y) (Units.mul_inv u)
      simpa [ContinuousLinearMap.mul_def, L, leftShiftRealCLM, hu] using h2

/-- Real scalar algebra structure on `V →L[ℍ[ℝ]ᵐᵒᵖ] V` from compatible real and right
quaternionic scalar actions. -/
@[instance_reducible]
def clmRightQuatAlgebra {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousConstSMul ℝ V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    [SMulCommClass ℍ[ℝ]ᵐᵒᵖ ℝ V] [IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ V] :
    Algebra ℝ (V →L[ℍ[ℝ]ᵐᵒᵖ] V) :=
  Algebra.ofModule ContinuousLinearMap.smul_comp fun _ _ _ ↦
    ContinuousLinearMap.comp_smul _ _ _

/-- The $S$-spectrum
$\sigma_S(T) = \{s \in \mathbb{H} \mid T^2 - 2\,\mathrm{Re}(s)\,T + \|s\|^2 I
\text{ is not invertible in } \mathcal{B}^R(V)\}$ of a bounded right $\mathbb{H}$-linear operator
$T \in \mathcal{B}^R(V)$. -/
def opSSpectrum {V : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
    [Module ℝ V] [ContinuousConstSMul ℝ V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    [SMulCommClass ℍ[ℝ]ᵐᵒᵖ ℝ V] [IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ V] (T : V →L[ℍ[ℝ]ᵐᵒᵖ] V) : Set ℍ[ℝ] :=
  @Quaternion.sSpectrum (V →L[ℍ[ℝ]ᵐᵒᵖ] V) _ clmRightQuatAlgebra T

/-- Definitional expansion of `opSSpectrum`. -/
theorem opSSpectrum_def {V : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
    [Module ℝ V] [ContinuousConstSMul ℝ V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    [SMulCommClass ℍ[ℝ]ᵐᵒᵖ ℝ V] [IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ V] (T : V →L[ℍ[ℝ]ᵐᵒᵖ] V) :
    opSSpectrum T =
      { s : ℍ[ℝ] | ¬ IsUnit (T ^ 2 - (2 * s.re) • T + (‖s‖ ^ 2) • (1 : V →L[ℍ[ℝ]ᵐᵒᵖ] V)) } :=
  rfl

@[simp, grind =]
theorem mem_opSSpectrum_iff {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousConstSMul ℝ V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    [SMulCommClass ℍ[ℝ]ᵐᵒᵖ ℝ V] [IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ V]
    (T : V →L[ℍ[ℝ]ᵐᵒᵖ] V) (s : ℍ[ℝ]) :
    s ∈ opSSpectrum T ↔
      ¬ IsUnit (T ^ 2 - (2 * s.re) • T + (‖s‖ ^ 2) • (1 : V →L[ℍ[ℝ]ᵐᵒᵖ] V)) :=
  Iff.rfl

/-- The $S$-point spectrum
$\sigma_{Sp}(T) = \{s \in \mathbb{H} \mid \exists v \neq 0,\;
(T^2 - 2\,\mathrm{Re}(s)\,T + \|s\|^2 I) v = 0\}$ of a bounded right $\mathbb{H}$-linear operator
$T \in \mathcal{B}^R(V)$. -/
def opSPointSpectrum {V : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
    [Module ℝ V] [ContinuousConstSMul ℝ V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    [SMulCommClass ℍ[ℝ]ᵐᵒᵖ ℝ V] (T : V →L[ℍ[ℝ]ᵐᵒᵖ] V) : Set ℍ[ℝ] :=
  { s : ℍ[ℝ] | ∃ v : V, v ≠ 0 ∧
      (T ^ 2 - (2 * s.re) • T + (‖s‖ ^ 2) • (1 : V →L[ℍ[ℝ]ᵐᵒᵖ] V)) v = 0 }

/-- Definitional expansion of `opSPointSpectrum`. -/
theorem opSPointSpectrum_def {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousConstSMul ℝ V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    [SMulCommClass ℍ[ℝ]ᵐᵒᵖ ℝ V] (T : V →L[ℍ[ℝ]ᵐᵒᵖ] V) :
    opSPointSpectrum T =
      { s : ℍ[ℝ] | ∃ v : V, v ≠ 0 ∧
        (T ^ 2 - (2 * s.re) • T + (‖s‖ ^ 2) • (1 : V →L[ℍ[ℝ]ᵐᵒᵖ] V)) v = 0 } := rfl

@[simp, grind =]
theorem mem_opSPointSpectrum_iff {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousConstSMul ℝ V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    [SMulCommClass ℍ[ℝ]ᵐᵒᵖ ℝ V] (T : V →L[ℍ[ℝ]ᵐᵒᵖ] V) (s : ℍ[ℝ]) :
    s ∈ opSPointSpectrum T ↔
      ∃ v : V, v ≠ 0 ∧
        (T ^ 2 - (2 * s.re) • T + (‖s‖ ^ 2) • (1 : V →L[ℍ[ℝ]ᵐᵒᵖ] V)) v = 0 := Iff.rfl

/-- Every $S$-eigenvalue belongs to the $S$-spectrum: $\sigma_{Sp}(T) \subseteq \sigma_S(T)$. -/
theorem opSPointSpectrum_subset_opSSpectrum {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousConstSMul ℝ V] [Module ℍ[ℝ]ᵐᵒᵖ V]
    [SMulCommClass ℍ[ℝ]ᵐᵒᵖ ℝ V] [IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ V]
    (T : V →L[ℍ[ℝ]ᵐᵒᵖ] V) :
    opSPointSpectrum T ⊆ opSSpectrum T := by
  intro s hs
  obtain ⟨v, hv0, hv⟩ := hs
  rintro ⟨u, hu⟩
  have hu' : (u : V →L[ℍ[ℝ]ᵐᵒᵖ] V) =
      T ^ 2 - (2 * s.re) • T + (‖s‖ ^ 2) • (1 : V →L[ℍ[ℝ]ᵐᵒᵖ] V) := hu
  have h1 := congrArg (↑u⁻¹ : V →L[ℍ[ℝ]ᵐᵒᵖ] V)
    (show (u : V →L[ℍ[ℝ]ᵐᵒᵖ] V) v = 0 by simpa [hu'] using hv)
  have h2 := congrArg (fun M : V →L[ℍ[ℝ]ᵐᵒᵖ] V ↦ M v) (Units.inv_mul u)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    one_apply_eq_self] at h2
  exact hv0 (h2.symm.trans (by simpa using h1))

/-- Finite-dimensional coincidence $\sigma_{Rp}(T) = \sigma_R(T)$ for any right $\mathbb{H}$-linear
operator on a finite-dimensional right quaternionic vector space. -/
theorem opRightPointSpectrum_eq_opRightSpectrum {V : Type*} [AddCommGroup V]
    [Module ℍ[ℝ]ᵐᵒᵖ V] [Module.Finite ℍ[ℝ]ᵐᵒᵖ V] (T : V →ₗ[ℍ[ℝ]ᵐᵒᵖ] V) :
    opRightPointSpectrum T = opRightSpectrum T := by
  refine Set.Subset.antisymm (opRightPointSpectrum_subset_opRightSpectrum T) fun s hs ↦ ?_
  let _instR : Module ℝ V := Module.compHom V (algebraMap ℝ ℍ[ℝ]ᵐᵒᵖ)
  have _instTower : IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ V :=
    ⟨fun r q v ↦ by
      rw [Algebra.smul_def]
      exact mul_smul (algebraMap ℝ ℍ[ℝ]ᵐᵒᵖ r) q v⟩
  have _instFinH : Module.Finite ℝ ℍ[ℝ]ᵐᵒᵖ := module_finite_real_quat_op
  have _instFinV : FiniteDimensional ℝ V := Module.Finite.trans ℍ[ℝ]ᵐᵒᵖ V
  let L : Module.End ℝ V :=
    { toFun := fun v ↦ T v - MulOpposite.op s • v
      map_add' := fun u v ↦ by simp [smul_add, sub_add_sub_comm]
      map_smul' := fun r v ↦ by
        have hT : T (r • v) = r • T v := by
          change T (algebraMap ℝ ℍ[ℝ]ᵐᵒᵖ r • v) = algebraMap ℝ ℍ[ℝ]ᵐᵒᵖ r • T v
          exact T.map_smul _ v
        have hS : MulOpposite.op s • (r • v) = r • (MulOpposite.op s • v) := by
          calc
            MulOpposite.op s • (r • v)
              = MulOpposite.op s • (algebraMap ℝ ℍ[ℝ]ᵐᵒᵖ r • v) := rfl
            _ = (MulOpposite.op s * algebraMap ℝ ℍ[ℝ]ᵐᵒᵖ r) • v := (mul_smul _ _ _).symm
            _ = (algebraMap ℝ ℍ[ℝ]ᵐᵒᵖ r * MulOpposite.op s) • v := by rw [Algebra.commutes]
            _ = r • (MulOpposite.op s • v) := mul_smul _ _ _
        simp [hT, hS, smul_sub] }
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦
    hs ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
  exact ⟨v, hv_ne, hv_ker⟩

/-- Finite-dimensional coincidence $\sigma_{Lp}(T) = \sigma_L(T)$ for any left $\mathbb{H}$-linear
operator on a finite-dimensional left quaternionic vector space. -/
theorem opLeftPointSpectrum_eq_opLeftSpectrum {V : Type*} [AddCommGroup V]
    [Module ℍ[ℝ] V] [Module.Finite ℍ[ℝ] V] (T : V →ₗ[ℍ[ℝ]] V) :
    opLeftPointSpectrum T = opLeftSpectrum T := by
  refine Set.Subset.antisymm (opLeftPointSpectrum_subset_opLeftSpectrum T) fun s hs ↦ ?_
  let _instR : Module ℝ V := Module.compHom V (algebraMap ℝ ℍ[ℝ])
  have _instTower : IsScalarTower ℝ ℍ[ℝ] V :=
    ⟨fun r q v ↦ by
      rw [Algebra.smul_def]
      exact mul_smul (algebraMap ℝ ℍ[ℝ] r) q v⟩
  have _instFinH : Module.Finite ℝ ℍ[ℝ] := module_finite_real_quat
  have _instFinV : FiniteDimensional ℝ V := Module.Finite.trans ℍ[ℝ] V
  let L : Module.End ℝ V :=
    { toFun := fun v ↦ T v - s • v
      map_add' := fun u v ↦ by simp [smul_add, sub_add_sub_comm]
      map_smul' := fun r v ↦ by
        have hT : T (r • v) = r • T v := by
          change T (algebraMap ℝ ℍ[ℝ] r • v) = algebraMap ℝ ℍ[ℝ] r • T v
          exact T.map_smul _ v
        have hS : s • (r • v) = r • (s • v) := by
          calc
            s • (r • v) = s • (algebraMap ℝ ℍ[ℝ] r • v) := rfl
            _ = (s * algebraMap ℝ ℍ[ℝ] r) • v := (mul_smul _ _ _).symm
            _ = (algebraMap ℝ ℍ[ℝ] r * s) • v := by rw [Algebra.commutes]
            _ = r • (s • v) := mul_smul _ _ _
        simp [hT, hS, smul_sub] }
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦
    hs ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
  exact ⟨v, hv_ne, hv_ker⟩

/-- Finite-dimensional coincidence $\sigma_{Sp}(T) = \sigma_S(T)$ for any bounded right
$\mathbb{H}$-linear operator on a finite-dimensional normed right quaternionic space. -/
theorem opSPointSpectrum_eq_opSSpectrum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Module ℍ[ℝ]ᵐᵒᵖ V] [IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ V]
    [SMulCommClass ℍ[ℝ]ᵐᵒᵖ ℝ V] [Module.Finite ℍ[ℝ]ᵐᵒᵖ V] (T : V →L[ℍ[ℝ]ᵐᵒᵖ] V) :
    opSPointSpectrum T = opSSpectrum T := by
  refine Set.Subset.antisymm (opSPointSpectrum_subset_opSSpectrum T) fun s hs ↦ ?_
  have _instFinH : Module.Finite ℝ ℍ[ℝ]ᵐᵒᵖ := module_finite_real_quat_op
  have _instFinV : FiniteDimensional ℝ V := Module.Finite.trans ℍ[ℝ]ᵐᵒᵖ V
  let Q : V →L[ℍ[ℝ]ᵐᵒᵖ] V := T ^ 2 - (2 * s.re) • T + (‖s‖ ^ 2) • (1 : V →L[ℍ[ℝ]ᵐᵒᵖ] V)
  by_contra hno
  rw [opSPointSpectrum, Set.mem_ofPred_eq] at hno
  push Not at hno
  have hinj : Function.Injective Q.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact absurd hv (hno v hv0)
  let e : V ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] V := LinearMap.linearEquivOfInjective Q.toLinearMap hinj rfl
  let eR : V →ₗ[ℝ] V :=
    { toFun := e.symm
      map_add' := e.symm.map_add
      map_smul' := fun r v ↦ by
        change e.symm (r • v) = r • e.symm v
        rw [← one_smul ℍ[ℝ]ᵐᵒᵖ v, ← smul_assoc, e.symm.map_smul, smul_assoc, one_smul]
        simp }
  have hcont : Continuous e.symm := eR.continuous_of_finiteDimensional
  let invQ : V →L[ℍ[ℝ]ᵐᵒᵖ] V := ContinuousLinearMap.mk e.symm.toLinearMap hcont
  have hmul1 : Q * invQ = 1 := ContinuousLinearMap.ext fun v ↦ e.apply_symm_apply v
  have hmul2 : invQ * Q = 1 := ContinuousLinearMap.ext fun v ↦ e.symm_apply_apply v
  exact hs ⟨⟨Q, invQ, hmul1, hmul2⟩, rfl⟩

/-- Right point spectrum of `A.rightMulVecLin` on $\mathbb{H}^n$ coincides with
`Matrix.rightEigenvalues A`. -/
@[simp, grind =]
theorem opRightPointSpectrum_rightMulVecLin {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    opRightPointSpectrum A.rightMulVecLin = A.rightEigenvalues := by
  ext s
  simp only [mem_opRightPointSpectrum_iff, Matrix.rightMulVecLin_apply,
    Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff, sub_eq_zero]
  rfl

private def piOpLinearEquiv (n : Type*) : (n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ]ᵐᵒᵖ) where
  toFun x i := MulOpposite.op (x i)
  invFun x i := MulOpposite.unop (x i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    ext i
    change MulOpposite.op (x i * MulOpposite.unop c) = c * MulOpposite.op (x i)
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

/-- Right spectrum of `A.rightMulVecLin` on $\mathbb{H}^n$ coincides with
`Matrix.rightEigenvalues A`. -/
@[simp, grind =]
theorem opRightSpectrum_rightMulVecLin {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    opRightSpectrum A.rightMulVecLin = A.rightEigenvalues := by
  have _instFin : Module.Finite ℍ[ℝ]ᵐᵒᵖ (n → ℍ[ℝ]) :=
    Module.Finite.equiv (piOpLinearEquiv n).symm
  rw [← opRightPointSpectrum_eq_opRightSpectrum, opRightPointSpectrum_rightMulVecLin]

/-- Left spectrum $\sigma_L(A) = \{s \in \mathbb{H} \mid v \mapsto A v - s v
\text{ is not invertible}\}$ of a square quaternionic matrix acting on $\mathbb{H}^n$. -/
def matrixLeftSpectrum {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) : Set ℍ[ℝ] :=
  { s : ℍ[ℝ] | ¬ Function.Bijective (fun v : n → ℍ[ℝ] ↦ A *ᵥ v - s • v) }

/-- Definitional expansion of `matrixLeftSpectrum`. -/
theorem matrixLeftSpectrum_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    matrixLeftSpectrum A =
      { s : ℍ[ℝ] | ¬ Function.Bijective (fun v : n → ℍ[ℝ] ↦ A *ᵥ v - s • v) } := rfl

/-- For any square quaternionic matrix $A \in M_n(\mathbb{H})$, `matrixLeftSpectrum A` coincides
with `Matrix.leftEigenvalues A`. -/
@[simp, grind =]
theorem matrixLeftSpectrum_eq_leftEigenvalues {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    matrixLeftSpectrum A = A.leftEigenvalues := by
  have _instFinH : Module.Finite ℝ ℍ[ℝ] := module_finite_real_quat
  have _instFinPi : FiniteDimensional ℝ (n → ℍ[ℝ]) := inferInstance
  ext s
  let L : Module.End ℝ (n → ℍ[ℝ]) :=
    { toFun := fun v ↦ A *ᵥ v - s • v
      map_add' := fun u v ↦ by simp [Matrix.mulVec_add, smul_add, sub_add_sub_comm]
      map_smul' := fun r v ↦ by
        have hA : A *ᵥ (r • v) = r • (A *ᵥ v) := by
          ext i <;>
            simp [Matrix.mulVec, dotProduct, Algebra.mul_smul_comm, Finset.smul_sum]
        have hS : s • (r • v) = r • (s • v) := by
          ext i <;> simp [Algebra.mul_smul_comm]
        simp [hA, hS, smul_sub] }
  simp only [matrixLeftSpectrum_def, Set.mem_ofPred_eq, Matrix.mem_leftEigenvalues_iff,
    Matrix.isLeftEigenpair_iff, ← sub_eq_zero (a := A *ᵥ _) (b := s • _)]
  constructor
  · intro hnot
    have hnot_inj : ¬ Function.Injective L := fun hinj ↦
      hnot ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
    push Not at hnot_inj
    obtain ⟨x, hx_ker, hx_ne⟩ := hnot_inj
    exact ⟨x, hx_ne, hx_ker⟩
  · rintro ⟨x, hx0, hx⟩ hbij
    exact hx0 (hbij.1 (show L x = L 0 by simp [L, hx]))

/-- Bounded right $\mathbb{H}$-linear operator $v \mapsto A v$ in $\mathcal{B}^R(\mathbb{H}^n)$
associated to a square matrix $A \in M_n(\mathbb{H})$. -/
def matrixBoundedRightOp {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    (n → ℍ[ℝ]) →L[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ]) :=
  ContinuousLinearMap.mk A.rightMulVecLin <|
    continuous_pi fun i ↦ by
      change Continuous (fun v : n → ℍ[ℝ] ↦ ∑ j : n, A i j * v j)
      exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

@[simp, grind =]
theorem matrixBoundedRightOp_apply {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (v : n → ℍ[ℝ]) :
    matrixBoundedRightOp A v = A *ᵥ v := rfl

private instance instIsScalarTowerRealQuatOpFun (n : Type*) :
    IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ (n → ℍ[ℝ]) :=
  ⟨fun r q v ↦ funext fun i ↦ Algebra.mul_smul_comm r (v i) q.unop⟩

private theorem pi_eq_sum_single_op {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℍ[ℝ]) :
    v = ∑ j : n, MulOpposite.op (v j) • Pi.single j (1 : ℍ[ℝ]) :=
  funext fun k ↦ by simp [Finset.sum_apply, Pi.single_apply]

/-- Canonical unital $\mathbb{R}$-algebra isomorphism
$M_n(\mathbb{H}) \simeq_{\mathbb{R}} \mathcal{B}^R(\mathbb{H}^n)$ identifying square quaternionic
matrices with bounded right $\mathbb{H}$-linear operators on $\mathbb{H}^n$. -/
noncomputable def matrixBoundedRightAlgEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    @AlgEquiv ℝ (Matrix n n ℍ[ℝ]) ((n → ℍ[ℝ]) →L[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ])) _ _ _ _
      clmRightQuatAlgebra :=
  let _instAlg : Algebra ℝ ((n → ℍ[ℝ]) →L[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ])) := clmRightQuatAlgebra
  { toFun := matrixBoundedRightOp
    invFun := fun T ↦ Matrix.of fun i j ↦ T (Pi.single j 1) i
    left_inv := fun A ↦ by
      ext i j <;> simp [matrixBoundedRightOp_apply]
    right_inv := fun T ↦ ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by
      have hTv : T v = ∑ j : n, MulOpposite.op (v j) • T (Pi.single j 1) := by
        conv_lhs => rw [pi_eq_sum_single_op v]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ T.map_smul _ _
      simp [matrixBoundedRightOp_apply, Matrix.mulVec, dotProduct, hTv, Finset.sum_apply]
    map_mul' := fun A B ↦ ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by
      simp [matrixBoundedRightOp_apply, Matrix.mulVec_mulVec]
    map_add' := fun A B ↦ ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by
      simp [matrixBoundedRightOp_apply, Matrix.add_mulVec]
    commutes' := fun r ↦ ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by
      change matrixBoundedRightOp (algebraMap ℝ (Matrix n n ℍ[ℝ]) r) v i =
        (@algebraMap ℝ ((n → ℍ[ℝ]) →L[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ])) _ _ _instAlg r) v i
      simp [matrixBoundedRightOp_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec] }

/-- The operator $S$-spectrum of `matrixBoundedRightOp A` coincides with the matrix $S$-spectrum
`Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A`. -/
@[simp, grind =]
theorem opSSpectrum_matrixBoundedRightOp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    opSSpectrum (matrixBoundedRightOp A) = Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A := by
  let _instAlg : Algebra ℝ ((n → ℍ[ℝ]) →L[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ])) := clmRightQuatAlgebra
  exact Quaternion.sSpectrum_algEquiv (B := Matrix n n ℍ[ℝ])
    (B' := (n → ℍ[ℝ]) →L[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ]))
    (Φ := matrixBoundedRightAlgEquiv n) A

/-- The operator $S$-point spectrum of `matrixBoundedRightOp A` coincides with the matrix
$S$-spectrum `Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A`. -/
@[simp, grind =]
theorem opSPointSpectrum_matrixBoundedRightOp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    opSPointSpectrum (matrixBoundedRightOp A) = Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A := by
  have _instFin : Module.Finite ℍ[ℝ]ᵐᵒᵖ (n → ℍ[ℝ]) :=
    Module.Finite.equiv (piOpLinearEquiv n).symm
  rw [opSPointSpectrum_eq_opSSpectrum, opSSpectrum_matrixBoundedRightOp]

/-- Point-spectrum characterization of the matrix $S$-spectrum on $M_n(\mathbb{H})$:
$s \in \sigma_S(A)$ iff $\exists v \neq 0,\; (A^2 - 2\,\mathrm{Re}(s)\,A + \|s\|^2 I_n) v = 0$. -/
theorem mem_sSpectrum_matrix_iff_exists_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (s : ℍ[ℝ]) :
    s ∈ Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A ↔
      ∃ v : n → ℍ[ℝ], v ≠ 0 ∧ Quaternion.sQuadraticPencil s A *ᵥ v = 0 := by
  rw [Quaternion.mem_sSpectrum_iff, Matrix.isUnit_iff_injective_rightMulVecLin,
    ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  push Not
  simp only [LinearMap.mem_ker, Matrix.rightMulVecLin_apply, and_comm]

end OperatorSpectra

end Papers.arxiv_2306_12052
