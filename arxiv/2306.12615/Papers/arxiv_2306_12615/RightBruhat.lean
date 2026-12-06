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

public import Papers.arxiv_2306_12615.CongruenceSubgroups
public import Papers.arxiv_2306_12615.SteinbergReduction

/-!
# Right Bruhat-Like Cell Decompositions of $\mathrm{SL}_3(\mathbb{Z}[\omega])$

This module formalizes Subsections 2.2 and 2.3 of Yao Ming Chan, *Wedge product matrices and
orbits of principal congruence subgroups* (`arXiv:2306.12615`,
`main.tex`). Over $\mathfrak{o} = \mathbb{Z}[\omega]$, we partition
$\mathrm{SL}_3(\mathfrak{o}) = \Delta_{1,0} \sqcup \Delta_{1,1} \sqcup \Delta_2$, construct right
Steinberg decompositions over $Y(\mathfrak{o})$, $D(3)$, $U(3)$, and $\Gamma_\infty(3)$, and prove
uniqueness and pairwise disjointness of the right $\Gamma_\infty(3)$-coset cells.

## Main declarations

* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.deltaOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.deltaTwo`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.deltaOneZero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.deltaOneOne`,
  `Matrix.SpecialLinearGroup.deltaOneZero_union_deltaOneOne_union_deltaTwo_eq_univ`:
  loci $\Delta_1, \Delta_2, \Delta_{1,0}, \Delta_{1,1}$ partitioning
  $\mathrm{SL}_3(\mathbb{Z}[\omega])$.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.exists_right_bruhat_decomposition`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.exists_right_bruhat_deltaOneZero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.exists_right_bruhat_deltaTwo`:
  existence of right Steinberg decompositions.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.ne_one_of_right_bruhat_mem_deltaOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.ne_one_of_right_bruhat_mem_deltaOneOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.rightCellDeltaTwo`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.rightCellDeltaOneZero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.rightCellDeltaOneOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.existsUnique_right_bruhat_deltaTwo`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.existsUnique_right_bruhat_deltaOneZero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.existsUnique_right_bruhat_deltaOneOne`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.bruhat_right_decomposition`:
  non-identity criteria, uniqueness, and disjoint right coset cell decompositions.

## Source correspondence

* Subsection 2.2 (Definition 2.5, Eqs. (2.11)–(2.15) & (2.18)–(2.20), Theorem 2.5, lines
  687–914): Eqs. (2.11)–(2.15) -> `deltaOne`, `deltaTwo`, `deltaOneZero`, `deltaOneOne`,
  `deltaOneZero_union_deltaOneOne_union_deltaTwo_eq_univ`; Theorem 2.5 & Eqs. (2.18)–(2.20) ->
  `exists_right_bruhat_decomposition`, `exists_right_bruhat_deltaOneZero`,
  `exists_right_bruhat_deltaTwo`.
* Subsection 2.3 (lines 931–1272): Lemma 2.7 -> `ne_one_of_right_bruhat_mem_deltaOne`,
  `ne_one_of_right_bruhat_mem_deltaOneOne`; Theorem 2.9 -> `right_bruhat_deltaTwo_eq_iff`,
  `existsUnique_right_bruhat_deltaTwo`, `deltaTwo_eq_iUnion_rightCellDeltaTwo`,
  `pairwiseDisjoint_rightCellDeltaTwo`; Theorem 2.10 -> `right_bruhat_deltaOneZero_eq_iff`,
  `existsUnique_right_bruhat_deltaOneZero`, `deltaOneZero_eq_iUnion_rightCellDeltaOneZero`,
  `pairwiseDisjoint_rightCellDeltaOneZero`; Theorem 2.11 -> `right_bruhat_deltaOneOne_eq_iff`,
  `existsUnique_right_bruhat_deltaOneOne`, `deltaOneOne_eq_iUnion_rightCellDeltaOneOne`,
  `pairwiseDisjoint_rightCellDeltaOneOne`; Corollary 2.12 -> `bruhat_right_decomposition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12615

namespace Matrix
open _root_.Matrix
namespace SpecialLinearGroup
open _root_.Matrix.SpecialLinearGroup

/-! ### Private block-multiplication and Borel helper lemmas -/
private lemma phiOne_mul_entries {R : Type*} [CommRing R]
    (y : SpecialLinearGroup (Fin 2) R) (M : SpecialLinearGroup (Fin 3) R) (j : Fin 3) :
    ((phiOne y * M : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 j =
        ((y : Matrix (Fin 2) (Fin 2) R) *ᵥ
          ![(M : Matrix (Fin 3) (Fin 3) R) 0 j, (M : Matrix (Fin 3) (Fin 3) R) 1 j]) 0 ∧
      ((phiOne y * M : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 1 j =
        ((y : Matrix (Fin 2) (Fin 2) R) *ᵥ
          ![(M : Matrix (Fin 3) (Fin 3) R) 0 j, (M : Matrix (Fin 3) (Fin 3) R) 1 j]) 1 ∧
      ((phiOne y * M : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 2 j =
        (M : Matrix (Fin 3) (Fin 3) R) 2 j := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [coe_mul, coe_phiOne, Matrix.mul_apply, Fin.sum_univ_three, mulVec, dotProduct,
      Fin.sum_univ_two]
private lemma phiTwo_mul_entries {R : Type*} [CommRing R]
    (y : SpecialLinearGroup (Fin 2) R) (M : SpecialLinearGroup (Fin 3) R) (j : Fin 3) :
    ((phiTwo y * M : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 j =
        (M : Matrix (Fin 3) (Fin 3) R) 0 j ∧
      ((phiTwo y * M : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 1 j =
        ((y : Matrix (Fin 2) (Fin 2) R) *ᵥ
          ![(M : Matrix (Fin 3) (Fin 3) R) 1 j, (M : Matrix (Fin 3) (Fin 3) R) 2 j]) 0 ∧
      ((phiTwo y * M : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 2 j =
        ((y : Matrix (Fin 2) (Fin 2) R) *ᵥ
          ![(M : Matrix (Fin 3) (Fin 3) R) 1 j, (M : Matrix (Fin 3) (Fin 3) R) 2 j]) 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [coe_mul, coe_phiTwo, Matrix.mul_apply, Fin.sum_univ_three, mulVec, dotProduct,
      Fin.sum_univ_two]
private lemma mulVec_zero_pair {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (k : Fin 2) : (M *ᵥ ![0, 0]) k = 0 := by
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
private lemma sl2_inv_entry_one_zero {R : Type*} [CommRing R] (y : SpecialLinearGroup (Fin 2) R) :
    ((y⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 =
      -(y : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  rw [SpecialLinearGroup.coe_inv]; simp [adjugate_fin_two]
private lemma sl2_mul_inv_entry_one_zero {R : Type*} [CommRing R]
    (z y : SpecialLinearGroup (Fin 2) R) :
    ((z * y⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 =
      (z : Matrix (Fin 2) (Fin 2) R) 1 0 * (y : Matrix (Fin 2) (Fin 2) R) 1 1 -
        (y : Matrix (Fin 2) (Fin 2) R) 1 0 * (z : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  rw [coe_mul, SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_two]
  simp [adjugate_fin_two]; ring

/-! ### Subsection 2.2: Partition $\Delta_1, \Delta_2, \Delta_{1,0}, \Delta_{1,1}$ and Existence -/
/-- Subset $\Delta_1 \subseteq \mathrm{SL}_3(\mathbb{Z}[\omega])$ with $A_{1,0} \ne 0$ or
$A_{2,0} \ne 0$. -/
@[nolint defsWithUnderscore] def deltaOne : Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {A | (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 ≠ 0 ∨
    (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 ≠ 0}
/-- Definitional formula for `Matrix.SpecialLinearGroup.deltaOne`. -/
theorem deltaOne_def : deltaOne = {A : SpecialLinearGroup (Fin 3) EisensteinInt |
    (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 ≠ 0 ∨
      (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 ≠ 0} := by rfl
@[grind =] theorem mem_deltaOne_iff (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ deltaOne ↔ (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 ≠ 0 ∨
      (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 ≠ 0 := by rfl
/-- Subset $\Delta_2 \subseteq \mathrm{SL}_3(\mathbb{Z}[\omega])$ with $A_{1,0} = A_{2,0} = 0$. -/
@[nolint defsWithUnderscore] def deltaTwo : Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {A | (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 = 0 ∧
    (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0}
/-- Definitional formula for `Matrix.SpecialLinearGroup.deltaTwo`. -/
theorem deltaTwo_def : deltaTwo = {A : SpecialLinearGroup (Fin 3) EisensteinInt |
    (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 = 0 ∧
      (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0} := by rfl
@[grind =] theorem mem_deltaTwo_iff (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ deltaTwo ↔ (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 = 0 ∧
      (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 := by rfl
/-- Subset $\Delta_{1,0} \subseteq \Delta_1$ where $(\Lambda^2(A))_{2,0} = 0$. -/
@[nolint defsWithUnderscore] def deltaOneZero : Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {A | A ∈ deltaOne ∧ Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0}
/-- Definitional formula for `Matrix.SpecialLinearGroup.deltaOneZero`. -/
theorem deltaOneZero_def : deltaOneZero = {A : SpecialLinearGroup (Fin 3) EisensteinInt |
    A ∈ deltaOne ∧ Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0} := by rfl
@[grind =] theorem mem_deltaOneZero_iff (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ deltaOneZero ↔
      A ∈ deltaOne ∧ Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 := by rfl
/-- Subset $\Delta_{1,1} \subseteq \mathrm{SL}_3(\mathbb{Z}[\omega])$ where
$(\Lambda^2(A))_{2,0} \ne 0$. -/
@[nolint defsWithUnderscore] def deltaOneOne : Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {A | Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 ≠ 0}
/-- Definitional formula for `Matrix.SpecialLinearGroup.deltaOneOne`. -/
theorem deltaOneOne_def : deltaOneOne = {A : SpecialLinearGroup (Fin 3) EisensteinInt |
    Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 ≠ 0} := by rfl
@[simp, grind =] theorem mem_deltaOneOne_iff (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ deltaOneOne ↔ Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 ≠ 0 := by rfl
/-- Every matrix with $(\Lambda^2(A))_{2,0} \ne 0$ lies in $\Delta_1$. -/
theorem deltaOneOne_subset_deltaOne : deltaOneOne ⊆ deltaOne := by
  intro A hA; rw [mem_deltaOneOne_iff, Matrix.wedgeTwo_two_zero] at hA
  rw [mem_deltaOne_iff]; by_contra! h0
  exact hA (by rw [h0.1, h0.2, zero_mul, mul_zero, sub_zero])
/-- `deltaOneZero` and `deltaOneOne` are disjoint. -/
theorem disjoint_deltaOneZero_deltaOneOne : Disjoint deltaOneZero deltaOneOne :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦
    (mem_deltaOneOne_iff _).mp h1 ((mem_deltaOneZero_iff _).mp h0).2
/-- $\Delta_1$ splits as the union $\Delta_{1,0} \cup \Delta_{1,1}$. -/
theorem deltaOne_eq_deltaOneZero_union_deltaOneOne : deltaOne = deltaOneZero ∪ deltaOneOne := by
  ext A; simp only [Set.mem_union, mem_deltaOneZero_iff, mem_deltaOneOne_iff]
  by_cases h : Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0
  · simp [h]
  · exact ⟨fun _ ↦ Or.inr h, fun _ ↦ deltaOneOne_subset_deltaOne ((mem_deltaOneOne_iff A).mpr h)⟩
/-- `deltaOne` and `deltaTwo` are disjoint. -/
theorem disjoint_deltaOne_deltaTwo : Disjoint deltaOne deltaTwo :=
  Set.disjoint_left.mpr fun A h1 h2 ↦ by
    rw [mem_deltaOne_iff] at h1; rw [mem_deltaTwo_iff] at h2
    exact h1.elim (fun h ↦ h h2.1) (fun h ↦ h h2.2)
/-- $\Delta_1$ and $\Delta_2$ cover $\mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
theorem deltaOne_union_deltaTwo_eq_univ : deltaOne ∪ deltaTwo = Set.univ := by
  ext A
  simp only [Set.mem_union, mem_deltaOne_iff, mem_deltaTwo_iff, Set.mem_univ, iff_true]
  tauto
/-- `deltaOneZero` and `deltaTwo` are disjoint. -/
theorem disjoint_deltaOneZero_deltaTwo : Disjoint deltaOneZero deltaTwo :=
  disjoint_deltaOne_deltaTwo.mono_left fun _ h ↦ h.1
/-- `deltaOneOne` and `deltaTwo` are disjoint. -/
theorem disjoint_deltaOneOne_deltaTwo : Disjoint deltaOneOne deltaTwo :=
  disjoint_deltaOne_deltaTwo.mono_left deltaOneOne_subset_deltaOne
/-- Three-way partition $\Delta_{1,0} \cup \Delta_{1,1} \cup \Delta_2 =
\mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
theorem deltaOneZero_union_deltaOneOne_union_deltaTwo_eq_univ :
    deltaOneZero ∪ deltaOneOne ∪ deltaTwo = Set.univ := by
  rw [← deltaOne_eq_deltaOneZero_union_deltaOneOne, deltaOne_union_deltaTwo_eq_univ]

private noncomputable def steinbergStepY1 (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    SpecialLinearGroup (Fin 2) EisensteinInt :=
  steinbergReducer ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0)
    ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0)
private noncomputable def steinbergStepA1 (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    SpecialLinearGroup (Fin 3) EisensteinInt := phiTwo (steinbergStepY1 A) * A
private noncomputable def steinbergStepY2 (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    SpecialLinearGroup (Fin 2) EisensteinInt :=
  steinbergReducer ((steinbergStepA1 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 0 0)
    ((steinbergStepA1 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0)
private noncomputable def steinbergStepA2 (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    SpecialLinearGroup (Fin 3) EisensteinInt := phiOne (steinbergStepY2 A) * steinbergStepA1 A
private noncomputable def steinbergStepY3 (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    SpecialLinearGroup (Fin 2) EisensteinInt :=
  steinbergReducer ((steinbergStepA2 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 1)
    ((steinbergStepA2 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 1)
private lemma steinberg_three_step_upperTriangular (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    phiTwo (steinbergStepY3 A) * steinbergStepA2 A ∈ upperTriangularSL3 := by
  have hA₁_20 : (steinbergStepA1 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 :=
    (phiTwo_mul_entries (steinbergStepY1 A) A 0).2.2.trans (steinbergReducer_mulVec_snd _ _)
  have hA₂_10 : (steinbergStepA2 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 = 0 :=
    (phiOne_mul_entries (steinbergStepY2 A) (steinbergStepA1 A) 0).2.1.trans
      (steinbergReducer_mulVec_snd _ _)
  have hA₂_20 : (steinbergStepA2 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 :=
    (phiOne_mul_entries (steinbergStepY2 A) (steinbergStepA1 A) 0).2.2.trans hA₁_20
  refine (mem_upperTriangularSL3_iff_entries _).mpr ⟨?_, ?_,
    (phiTwo_mul_entries (steinbergStepY3 A) (steinbergStepA2 A) 1).2.2.trans
      (steinbergReducer_mulVec_snd _ _)⟩
  · rw [(phiTwo_mul_entries (steinbergStepY3 A) (steinbergStepA2 A) 0).2.1, hA₂_10, hA₂_20]
    exact mulVec_zero_pair _ 0
  · rw [(phiTwo_mul_entries (steinbergStepY3 A) (steinbergStepA2 A) 0).2.2, hA₂_10, hA₂_20]
    exact mulVec_zero_pair _ 1
private lemma eq_phi_inv_mul_of_mul_eq {G : Type*} [Group G] (g₁ g₂ g₃ A B : G)
    (h : g₃ * (g₂ * (g₁ * A)) = B) : A = g₁⁻¹ * g₂⁻¹ * g₃⁻¹ * B := by rw [← h]; group

/-- **Existence of the right Steinberg–Bruhat decomposition on
$\mathrm{SL}_3(\mathbb{Z}[\omega])$.** -/
theorem exists_right_bruhat_decomposition (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    ∃ (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt)
      (d u C : SpecialLinearGroup (Fin 3) EisensteinInt),
      y₁ ∈ steinbergY ∧ y₂ ∈ steinbergY ∧ y₃ ∈ steinbergY ∧
        d ∈ diagonalThree ∧ u ∈ unipotentModThree ∧ C ∈ gammaInftyThree ∧
        A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * d * u * C := by
  obtain ⟨d, u, C, hd, hu, hC, hB_eq⟩ :=
    exists_upperTriangularSL3_eq_borel_right
      (steinberg_three_step_upperTriangular A)
  refine ⟨steinbergStepY1 A, steinbergStepY2 A, steinbergStepY3 A, d, u, C,
    steinbergReducer_mem_steinbergY _ _, steinbergReducer_mem_steinbergY _ _,
    steinbergReducer_mem_steinbergY _ _, hd, hu, hC, ?_⟩
  have hA_eq := eq_phi_inv_mul_of_mul_eq (phiTwo (steinbergStepY1 A)) (phiOne (steinbergStepY2 A))
    (phiTwo (steinbergStepY3 A)) A (d * u * C) hB_eq
  simpa [map_inv, mul_assoc] using hA_eq
/-- Right Bruhat factorization $A = \varphi_2(y^{-1})\,d\,u\,C$ for $A \in \Delta_2$. -/
theorem exists_right_bruhat_deltaTwo {A : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hA : A ∈ deltaTwo) :
    ∃ (y : SpecialLinearGroup (Fin 2) EisensteinInt)
      (d u C : SpecialLinearGroup (Fin 3) EisensteinInt),
      y ∈ steinbergY ∧ d ∈ diagonalThree ∧ u ∈ unipotentModThree ∧ C ∈ gammaInftyThree ∧
        A = phiTwo y⁻¹ * d * u * C := by
  obtain ⟨h10, h20⟩ := (mem_deltaTwo_iff A).mp hA
  let y := steinbergReducer ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 1)
    ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 1)
  have hB : phiTwo y * A ∈ upperTriangularSL3 := by
    refine (mem_upperTriangularSL3_iff_entries _).mpr ⟨?_, ?_,
      (phiTwo_mul_entries y A 1).2.2.trans (steinbergReducer_mulVec_snd _ _)⟩
    · rw [(phiTwo_mul_entries y A 0).2.1, h10, h20]; exact mulVec_zero_pair _ 0
    · rw [(phiTwo_mul_entries y A 0).2.2, h10, h20]; exact mulVec_zero_pair _ 1
  obtain ⟨d, u, C, hd, hu, hC, hB_eq⟩ :=
    exists_upperTriangularSL3_eq_borel_right hB
  refine ⟨y, d, u, C, steinbergReducer_mem_steinbergY _ _, hd, hu, hC, ?_⟩
  calc
    A = (phiTwo y)⁻¹ * (phiTwo y * A) := (inv_mul_cancel_left (phiTwo y) A).symm
    _ = phiTwo y⁻¹ * d * u * C := by rw [hB_eq, map_inv]; simp only [mul_assoc]
/-- Right Bruhat factorization $A = \varphi_2(y_1^{-1})\,\varphi_1(y_2^{-1})\,d\,u\,C$ with
$y_2 \ne I_2$ for $A \in \Delta_{1,0}$. -/
theorem exists_right_bruhat_deltaOneZero {A : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hA : A ∈ deltaOneZero) :
    ∃ (y₁ y₂ : SpecialLinearGroup (Fin 2) EisensteinInt)
      (d u C : SpecialLinearGroup (Fin 3) EisensteinInt),
      y₁ ∈ steinbergY ∧ y₂ ∈ steinbergY ∧ y₂ ≠ 1 ∧
        d ∈ diagonalThree ∧ u ∈ unipotentModThree ∧ C ∈ gammaInftyThree ∧
        A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * d * u * C := by
  obtain ⟨hA_d1, hw20⟩ := (mem_deltaOneZero_iff A).mp hA
  have hA₁_20 : (steinbergStepA1 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 :=
    (phiTwo_mul_entries (steinbergStepY1 A) A 0).2.2.trans (steinbergReducer_mulVec_snd _ _)
  have hA₁_10_ne : (steinbergStepA1 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 ≠ 0 := by
    intro h0
    have hspan := span_steinbergReducer_mulVec_fst
      ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0)
      ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0)
    have h10_eq : ((steinbergReducer ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0)
        ((A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0) : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ
        ![(A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0,
          (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0]) 0 = 0 :=
      (phiTwo_mul_entries (steinbergStepY1 A) A 0).2.1.symm.trans h0
    rw [h10_eq] at hspan
    rcases (mem_deltaOne_iff A).mp hA_d1 with h10 | h20
    · exact h10
        (zero_dvd_iff.mp (Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span (by simp))))
    · exact h20
        (zero_dvd_iff.mp (Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span (by simp))))
  have hA₁_w20 :
      Matrix.wedgeTwo (steinbergStepA1 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 := by
    have hw : wedgeTwo (steinbergStepA1 A) = phiOne (steinbergStepY1 A) * wedgeTwo A := by
      rw [steinbergStepA1, wedgeTwo_mul, wedgeTwo_phiTwo]
    have h20 := (phiOne_mul_entries (steinbergStepY1 A) (wedgeTwo A) 0).2.2
    rw [← hw, coe_wedgeTwo, coe_wedgeTwo] at h20; exact h20.trans hw20
  have hA₁_21 : (steinbergStepA1 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 1 = 0 := by
    rw [Matrix.wedgeTwo_two_zero, hA₁_20, mul_zero, sub_zero] at hA₁_w20
    exact (mul_eq_zero.mp hA₁_w20).resolve_left hA₁_10_ne
  have hA₂_21 : (steinbergStepA2 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 1 = 0 :=
    (phiOne_mul_entries (steinbergStepY2 A) (steinbergStepA1 A) 1).2.2.trans hA₁_21
  have hy₃_eq : steinbergStepY3 A = 1 := by
    rw [steinbergStepY3, hA₂_21, steinbergReducer_zero_right]
  have hB : steinbergStepA2 A ∈ upperTriangularSL3 := by
    have h := steinberg_three_step_upperTriangular A; rwa [hy₃_eq, map_one, one_mul] at h
  have hy₂_ne : steinbergStepY2 A ≠ 1 := by
    intro hy₂1
    have h0 := steinbergReducer_mulVec_snd
      ((steinbergStepA1 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 0 0)
      ((steinbergStepA1 A : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0)
    rw [show steinbergReducer _ _ = steinbergStepY2 A from rfl, hy₂1] at h0
    simp [hA₁_10_ne] at h0
  obtain ⟨d, u, C, hd, hu, hC, hB_eq⟩ :=
    exists_upperTriangularSL3_eq_borel_right hB
  refine ⟨steinbergStepY1 A, steinbergStepY2 A, d, u, C, steinbergReducer_mem_steinbergY _ _,
    steinbergReducer_mem_steinbergY _ _, hy₂_ne, hd, hu, hC, ?_⟩
  calc
    A = (phiTwo (steinbergStepY1 A))⁻¹ * ((phiOne (steinbergStepY2 A))⁻¹ * steinbergStepA2 A) := by
      rw [steinbergStepA2, inv_mul_cancel_left, steinbergStepA1, inv_mul_cancel_left]
    _ = phiTwo (steinbergStepY1 A)⁻¹ * phiOne (steinbergStepY2 A)⁻¹ * d * u * C := by
      rw [hB_eq, map_inv, map_inv]; simp only [mul_assoc]

/-! ### Subsection 2.3: Non-identity criteria, Right Coset Cells, and Uniqueness -/
/-- Left-multiplying an upper-triangular matrix by $\varphi_2(y)$ lands in $\Delta_2$. -/
theorem mem_deltaTwo_of_phiTwo_mul_upperTriangular
    {y : SpecialLinearGroup (Fin 2) EisensteinInt}
    {B : SpecialLinearGroup (Fin 3) EisensteinInt} (hB : B ∈ upperTriangularSL3) :
    phiTwo y * B ∈ deltaTwo := by
  obtain ⟨h10, h20, _⟩ := (mem_upperTriangularSL3_iff_entries B).mp hB
  refine (mem_deltaTwo_iff _).mpr ⟨?_, ?_⟩
  · rw [(phiTwo_mul_entries y B 0).2.1, h10, h20]; exact mulVec_zero_pair _ 0
  · rw [(phiTwo_mul_entries y B 0).2.2, h10, h20]; exact mulVec_zero_pair _ 1
/-- If $A = \varphi_2(y_1^{-1})\,\varphi_1(y_2^{-1})\,\varphi_2(y_3^{-1})\,d\,u\,C$ with
$d \in D(3)$, $u \in U(3)$, $C \in \Gamma_\infty(3)$ belongs to $\Delta_1$, then $y_2 \ne I_2$. -/
theorem ne_one_of_right_bruhat_mem_deltaOne {A : SpecialLinearGroup (Fin 3) EisensteinInt}
    {y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt} {d u C}
    (hd : d ∈ diagonalThree) (hu : u ∈ unipotentModThree) (hC : C ∈ gammaInftyThree)
    (hA_eq : A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * d * u * C)
    (hA : A ∈ deltaOne) : y₂ ≠ 1 := by
  rintro rfl
  have hEq : A = phiTwo (y₁⁻¹ * y₃⁻¹) * (d * u * C) := by
    rw [hA_eq, inv_one, map_one, mul_one, map_mul]; simp only [mul_assoc]
  exact Set.disjoint_left.mp disjoint_deltaOne_deltaTwo hA
    (hEq ▸ mem_deltaTwo_of_phiTwo_mul_upperTriangular (rightBorel_mem_upperTriangularSL3 hd hu hC))
/-- If $A = \varphi_2(y_1^{-1})\,\varphi_1(y_2^{-1})\,\varphi_2(y_3^{-1})\,d\,u\,C$ with
$d \in D(3)$, $u \in U(3)$, $C \in \Gamma_\infty(3)$ belongs to $\Delta_{1,1}$, then
$y_3 \ne I_2$. -/
theorem ne_one_of_right_bruhat_mem_deltaOneOne {A : SpecialLinearGroup (Fin 3) EisensteinInt}
    {y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt} {d u C}
    (hd : d ∈ diagonalThree) (hu : u ∈ unipotentModThree) (hC : C ∈ gammaInftyThree)
    (hA_eq : A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * d * u * C)
    (hA : A ∈ deltaOneOne) : y₃ ≠ 1 := by
  rintro rfl
  have hWB := wedgeTwo_mem_upperTriangularSL3 (rightBorel_mem_upperTriangularSL3 hd hu hC)
  have hwA : wedgeTwo A = phiOne y₁⁻¹ * (phiTwo y₂⁻¹ * wedgeTwo (d * u * C)) := by
    have hEq : A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * (d * u * C) := by
      rw [hA_eq, inv_one, map_one, mul_one]; simp only [mul_assoc]
    rw [hEq, wedgeTwo_mul, wedgeTwo_mul, wedgeTwo_phiTwo, wedgeTwo_phiOne, mul_assoc]
  have hM_d2 := mem_deltaTwo_of_phiTwo_mul_upperTriangular (y := y₂⁻¹) hWB
  have hw20 : Matrix.wedgeTwo (A : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 := by
    rw [← coe_wedgeTwo, hwA]
    exact (phiOne_mul_entries y₁⁻¹ (phiTwo y₂⁻¹ * wedgeTwo (d * u * C)) 0).2.2.trans
      ((mem_deltaTwo_iff _).mp hM_d2).2
  exact (mem_deltaOneOne_iff A).mp hA hw20
/-- Right coset cell $\varphi_2(y^{-1})\,d\,u\,\Gamma_\infty(3)$ in $\Delta_2$. -/
@[nolint defsWithUnderscore] def rightCellDeltaTwo (y : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {A | ∃ C ∈ gammaInftyThree, A = phiTwo y⁻¹ * d * u * C}
/-- Definitional formula for `Matrix.SpecialLinearGroup.rightCellDeltaTwo`. -/
theorem rightCellDeltaTwo_def (y : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    rightCellDeltaTwo y d u = {A | ∃ C ∈ gammaInftyThree, A = phiTwo y⁻¹ * d * u * C} := by rfl
@[grind =] theorem mem_rightCellDeltaTwo_iff (A : SpecialLinearGroup (Fin 3) EisensteinInt)
    (y : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ rightCellDeltaTwo y d u ↔ ∃ C ∈ gammaInftyThree, A = phiTwo y⁻¹ * d * u * C := by rfl
/-- Right $\Gamma_\infty(3)$-coset cell
$\varphi_2(y_1^{-1})\,\varphi_1(y_2^{-1})\,d\,u\,\Gamma_\infty(3)$ in $\Delta_{1,0}$. -/
@[nolint defsWithUnderscore]
def rightCellDeltaOneZero (y₁ y₂ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {A | ∃ C ∈ gammaInftyThree, A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * d * u * C}
/-- Definitional formula for `Matrix.SpecialLinearGroup.rightCellDeltaOneZero`. -/
theorem rightCellDeltaOneZero_def (y₁ y₂ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    rightCellDeltaOneZero y₁ y₂ d u =
      {A | ∃ C ∈ gammaInftyThree, A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * d * u * C} := by rfl
@[grind =] theorem mem_rightCellDeltaOneZero_iff
    (A : SpecialLinearGroup (Fin 3) EisensteinInt)
    (y₁ y₂ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ rightCellDeltaOneZero y₁ y₂ d u ↔
      ∃ C ∈ gammaInftyThree, A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * d * u * C := by rfl
/-- Right $\Gamma_\infty(3)$-coset cell
$\varphi_2(y_1^{-1})\,\varphi_1(y_2^{-1})\,\varphi_2(y_3^{-1})\,d\,u\,\Gamma_\infty(3)$ in
$\Delta_{1,1}$. -/
@[nolint defsWithUnderscore]
def rightCellDeltaOneOne (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {A | ∃ C ∈ gammaInftyThree, A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * d * u * C}
/-- Definitional formula for `Matrix.SpecialLinearGroup.rightCellDeltaOneOne`. -/
theorem rightCellDeltaOneOne_def (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    rightCellDeltaOneOne y₁ y₂ y₃ d u =
      {A | ∃ C ∈ gammaInftyThree, A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * d * u * C} :=
  by rfl
@[grind =] theorem mem_rightCellDeltaOneOne_iff
    (A : SpecialLinearGroup (Fin 3) EisensteinInt)
    (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt)
    (d u : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ rightCellDeltaOneOne y₁ y₂ y₃ d u ↔
      ∃ C ∈ gammaInftyThree, A = phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * d * u * C := by rfl

/-- For $y_2 \in Y(\mathfrak{o}) \setminus \{I_2\}$ and upper-triangular $B$,
$\varphi_2(y_1^{-1})\,\varphi_1(y_2^{-1})\,B \in \Delta_{1,0}$. -/
theorem mem_deltaOneZero_of_phiTwo_phiOne_mul_upperTriangular
    {y₁ y₂ : SpecialLinearGroup (Fin 2) EisensteinInt}
    {B : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hy₂ : y₂ ∈ steinbergY) (hy₂_ne : y₂ ≠ 1) (hB : B ∈ upperTriangularSL3) :
    phiTwo y₁⁻¹ * (phiOne y₂⁻¹ * B) ∈ deltaOneZero := by
  obtain ⟨hB10, hB20, _⟩ := (mem_upperTriangularSL3_iff_entries B).mp hB
  have hp_ne := diag_ne_zero_of_mem_upperTriangularSL3 hB 0
  have hl₂_ne := mt (entry_one_zero_eq_zero_iff_of_mem_steinbergY hy₂).mp hy₂_ne
  let M := phiOne y₂⁻¹ * B
  have hM10_ne : (M : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 ≠ 0 := by
    rw [(phiOne_mul_entries y₂⁻¹ B 0).2.1, hB10]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, sl2_inv_entry_one_zero]
    exact mul_ne_zero (neg_ne_zero.mpr hl₂_ne) hp_ne
  have hM20 : (M : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 :=
    (phiOne_mul_entries y₂⁻¹ B 0).2.2.trans hB20
  have hd1 : phiTwo y₁⁻¹ * M ∈ deltaOne := by
    rw [mem_deltaOne_iff]; by_contra! h0
    have h1 := h0.1; have h2 := h0.2
    rw [(phiTwo_mul_entries y₁⁻¹ M 0).2.1, hM20] at h1
    rw [(phiTwo_mul_entries y₁⁻¹ M 0).2.2, hM20] at h2
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero] at h1 h2
    have hdet : ((y₁⁻¹ : SpecialLinearGroup (Fin 2) EisensteinInt) :
        Matrix (Fin 2) (Fin 2) EisensteinInt).det = 1 := y₁⁻¹.det_coe
    rw [det_fin_two, (mul_eq_zero.mp h1).resolve_right hM10_ne,
      (mul_eq_zero.mp h2).resolve_right hM10_ne, zero_mul, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  have hw20 : Matrix.wedgeTwo ((phiTwo y₁⁻¹ * M : SpecialLinearGroup (Fin 3) EisensteinInt) :
      Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 := by
    have hM_d2 := mem_deltaTwo_of_phiTwo_mul_upperTriangular (y := y₂⁻¹)
      (wedgeTwo_mem_upperTriangularSL3 hB)
    have hwEq : wedgeTwo (phiTwo y₁⁻¹ * M) = phiOne y₁⁻¹ * (phiTwo y₂⁻¹ * wedgeTwo B) := by
      rw [show M = phiOne y₂⁻¹ * B from rfl, wedgeTwo_mul, wedgeTwo_mul, wedgeTwo_phiTwo,
        wedgeTwo_phiOne]
    rw [← coe_wedgeTwo, hwEq]
    exact (phiOne_mul_entries y₁⁻¹ (phiTwo y₂⁻¹ * wedgeTwo B) 0).2.2.trans
      ((mem_deltaTwo_iff _).mp hM_d2).2
  exact (mem_deltaOneZero_iff _).mpr ⟨hd1, hw20⟩
/-- For $y_2, y_3 \in Y(\mathfrak{o}) \setminus \{I_2\}$ and upper-triangular $B$,
$\varphi_2(y_1^{-1})\,\varphi_1(y_2^{-1})\,\varphi_2(y_3^{-1})\,B \in \Delta_{1,1}$. -/
theorem mem_deltaOneOne_of_phiTwo_phiOne_phiTwo_mul_upperTriangular
    {y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt}
    {B : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hy₂ : y₂ ∈ steinbergY) (hy₂_ne : y₂ ≠ 1) (hy₃ : y₃ ∈ steinbergY) (hy₃_ne : y₃ ≠ 1)
    (hB : B ∈ upperTriangularSL3) :
    phiTwo y₁⁻¹ * (phiOne y₂⁻¹ * (phiTwo y₃⁻¹ * B)) ∈ deltaOneOne := by
  have hWB : wedgeTwo B ∈ upperTriangularSL3 := wedgeTwo_mem_upperTriangularSL3 hB
  obtain ⟨hW10, hW20, _⟩ := (mem_upperTriangularSL3_iff_entries (wedgeTwo B)).mp hWB
  have hW00_ne := diag_ne_zero_of_mem_upperTriangularSL3 hWB 0
  have hl₂_ne := mt (entry_one_zero_eq_zero_iff_of_mem_steinbergY hy₂).mp hy₂_ne
  have hl₃_ne := mt (entry_one_zero_eq_zero_iff_of_mem_steinbergY hy₃).mp hy₃_ne
  let W₃ := phiOne y₃⁻¹ * wedgeTwo B
  have hW₃_10 : (W₃ : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 =
      -((y₃ : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0) *
        (wedgeTwo B : Matrix (Fin 3) (Fin 3) EisensteinInt) 0 0 := by
    rw [(phiOne_mul_entries y₃⁻¹ (wedgeTwo B) 0).2.1, hW10]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, sl2_inv_entry_one_zero]
  have hW₃_20 : (W₃ : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 = 0 :=
    (phiOne_mul_entries y₃⁻¹ (wedgeTwo B) 0).2.2.trans hW20
  let W₂ := phiTwo y₂⁻¹ * W₃
  have hW₂_20 : (W₂ : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0 =
      (y₂ : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0 *
        (y₃ : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0 *
        (wedgeTwo B : Matrix (Fin 3) (Fin 3) EisensteinInt) 0 0 := by
    rw [(phiTwo_mul_entries y₂⁻¹ W₃ 0).2.2, hW₃_10, hW₃_20]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, sl2_inv_entry_one_zero]; ring
  rw [mem_deltaOneOne_iff, ← coe_wedgeTwo]
  have hwEq : wedgeTwo (phiTwo y₁⁻¹ * (phiOne y₂⁻¹ * (phiTwo y₃⁻¹ * B))) = phiOne y₁⁻¹ * W₂ := by
    dsimp only [W₂, W₃]
    rw [wedgeTwo_mul, wedgeTwo_mul, wedgeTwo_mul, wedgeTwo_phiTwo, wedgeTwo_phiOne, wedgeTwo_phiTwo]
  rw [hwEq, (phiOne_mul_entries y₁⁻¹ W₂ 0).2.2, hW₂_20]
  exact mul_ne_zero (mul_ne_zero hl₂_ne hl₃_ne) hW00_ne
private lemma steinbergY_eq_of_mul_inv_entry_one_zero
    {y z : SpecialLinearGroup (Fin 2) EisensteinInt} (hy : y ∈ steinbergY) (hz : z ∈ steinbergY)
    (h0 : ((z * y⁻¹ : SpecialLinearGroup (Fin 2) EisensteinInt) :
      Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0 = 0) : y = z := by
  by_cases hy1 : y = 1
  · subst hy1; rw [inv_one, mul_one] at h0
    exact ((entry_one_zero_eq_zero_iff_of_mem_steinbergY hz).mp h0).symm
  · by_cases hz1 : z = 1
    · subst hz1; rw [one_mul, sl2_inv_entry_one_zero, neg_eq_zero] at h0
      exact (entry_one_zero_eq_zero_iff_of_mem_steinbergY hy).mp h0
    · rw [sl2_mul_inv_entry_one_zero] at h0
      exact (steinbergY_eq_of_det_bottom_eq_zero hz hz1 hy hy1 h0).symm
/-- Uniqueness of $\varphi_2(y^{-1})\,B$ for $y \in Y(\mathfrak{o})$ and upper-triangular $B$. -/
theorem phiTwo_inv_mul_upperTriangular_eq
    {y z : SpecialLinearGroup (Fin 2) EisensteinInt}
    {B B' : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hy : y ∈ steinbergY) (hz : z ∈ steinbergY)
    (hB : B ∈ upperTriangularSL3) (hB' : B' ∈ upperTriangularSL3)
    (hEq : phiTwo y⁻¹ * B = phiTwo z⁻¹ * B') : y = z ∧ B = B' := by
  have hmul : phiTwo (z * y⁻¹) * B = B' := by
    rw [map_mul, mul_assoc, hEq, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have h21 := congrArg (fun X : SpecialLinearGroup (Fin 3) EisensteinInt ↦
    (X : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 1) hmul
  rw [(phiTwo_mul_entries (z * y⁻¹) B 1).2.2, ((mem_upperTriangularSL3_iff_entries B).mp hB).2.2,
    ((mem_upperTriangularSL3_iff_entries B').mp hB').2.2] at h21
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero] at h21
  have hz_eq : y = z := steinbergY_eq_of_mul_inv_entry_one_zero hy hz
    ((mul_eq_zero.mp h21).resolve_right (diag_ne_zero_of_mem_upperTriangularSL3 hB 1))
  subst hz_eq; exact ⟨rfl, mul_left_cancel hEq⟩
private lemma phiOne_inv_mul_upperTriangular_eq_of_ne_one
    {y z : SpecialLinearGroup (Fin 2) EisensteinInt}
    {B B' : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hy : y ∈ steinbergY) (hz : z ∈ steinbergY) (hy_ne : y ≠ 1) (hz_ne : z ≠ 1)
    (hB : B ∈ upperTriangularSL3) (hB' : B' ∈ upperTriangularSL3)
    (hEq : phiOne y⁻¹ * B = phiOne z⁻¹ * B') : y = z ∧ B = B' := by
  have hmul : phiOne (z * y⁻¹) * B = B' := by
    rw [map_mul, mul_assoc, hEq, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have h10 := congrArg (fun X : SpecialLinearGroup (Fin 3) EisensteinInt ↦
    (X : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0) hmul
  rw [(phiOne_mul_entries (z * y⁻¹) B 0).2.1, ((mem_upperTriangularSL3_iff_entries B).mp hB).1,
    ((mem_upperTriangularSL3_iff_entries B').mp hB').1] at h10
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero] at h10
  have hdet0 := (mul_eq_zero.mp h10).resolve_right (diag_ne_zero_of_mem_upperTriangularSL3 hB 0)
  rw [sl2_mul_inv_entry_one_zero] at hdet0
  have hy_eq : y = z := (steinbergY_eq_of_det_bottom_eq_zero hz hz_ne hy hy_ne hdet0).symm
  subst hy_eq; exact ⟨rfl, mul_left_cancel hEq⟩
private lemma mul_inv_one_zero_eq_zero_of_phiTwo_phiOne_mul_deltaTwo
    {y₁ z₁ y₂ z₂ : SpecialLinearGroup (Fin 2) EisensteinInt}
    {K K' : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hy₂ : y₂ ∈ steinbergY) (hy₂_ne : y₂ ≠ 1)
    (hK : K ∈ deltaTwo) (hK00 : (K : Matrix (Fin 3) (Fin 3) EisensteinInt) 0 0 ≠ 0)
    (hK' : K' ∈ deltaTwo)
    (hEq : phiTwo y₁⁻¹ * (phiOne y₂⁻¹ * K) = phiTwo z₁⁻¹ * (phiOne z₂⁻¹ * K')) :
    ((z₁ * y₁⁻¹ : SpecialLinearGroup (Fin 2) EisensteinInt) :
      Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0 = 0 := by
  have hmul : phiTwo (z₁ * y₁⁻¹) * (phiOne y₂⁻¹ * K) = phiOne z₂⁻¹ * K' := by
    rw [map_mul, mul_assoc, hEq, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  obtain ⟨hK10, hK20⟩ := (mem_deltaTwo_iff K).mp hK
  have hl₂_ne := mt (entry_one_zero_eq_zero_iff_of_mem_steinbergY hy₂).mp hy₂_ne
  let M := phiOne y₂⁻¹ * K
  have hM10_ne : (M : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 0 ≠ 0 := by
    rw [(phiOne_mul_entries y₂⁻¹ K 0).2.1, hK10]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, sl2_inv_entry_one_zero]
    exact mul_ne_zero (neg_ne_zero.mpr hl₂_ne) hK00
  have h20 := congrArg (fun X : SpecialLinearGroup (Fin 3) EisensteinInt ↦
    (X : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 0) hmul
  rw [(phiTwo_mul_entries (z₁ * y₁⁻¹) M 0).2.2, (phiOne_mul_entries y₂⁻¹ K 0).2.2.trans hK20,
    (phiOne_mul_entries z₂⁻¹ K' 0).2.2, ((mem_deltaTwo_iff K').mp hK').2] at h20
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero] at h20
  exact (mul_eq_zero.mp h20).resolve_right hM10_ne
/-- Uniqueness of $\varphi_2(y_1^{-1})\,\varphi_1(y_2^{-1})\,B$ on $\Delta_{1,0}$. -/
theorem phiTwo_phiOne_inv_mul_upperTriangular_eq
    {y₁ z₁ y₂ z₂ : SpecialLinearGroup (Fin 2) EisensteinInt}
    {B B' : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hy₁ : y₁ ∈ steinbergY) (hz₁ : z₁ ∈ steinbergY)
    (hy₂ : y₂ ∈ steinbergY) (hz₂ : z₂ ∈ steinbergY) (hy₂_ne : y₂ ≠ 1) (hz₂_ne : z₂ ≠ 1)
    (hB : B ∈ upperTriangularSL3) (hB' : B' ∈ upperTriangularSL3)
    (hEq : phiTwo y₁⁻¹ * (phiOne y₂⁻¹ * B) = phiTwo z₁⁻¹ * (phiOne z₂⁻¹ * B')) :
    y₁ = z₁ ∧ y₂ = z₂ ∧ B = B' := by
  have hB_d2 : B ∈ deltaTwo :=
    (mem_deltaTwo_iff B).mpr ⟨((mem_upperTriangularSL3_iff_entries B).mp hB).1,
      ((mem_upperTriangularSL3_iff_entries B).mp hB).2.1⟩
  have hB'_d2 : B' ∈ deltaTwo :=
    (mem_deltaTwo_iff B').mpr ⟨((mem_upperTriangularSL3_iff_entries B').mp hB').1,
      ((mem_upperTriangularSL3_iff_entries B').mp hB').2.1⟩
  have hy₁_eq : y₁ = z₁ := steinbergY_eq_of_mul_inv_entry_one_zero hy₁ hz₁
    (mul_inv_one_zero_eq_zero_of_phiTwo_phiOne_mul_deltaTwo hy₂ hy₂_ne hB_d2
      (diag_ne_zero_of_mem_upperTriangularSL3 hB 0) hB'_d2 hEq)
  subst hy₁_eq
  exact ⟨rfl, phiOne_inv_mul_upperTriangular_eq_of_ne_one hy₂ hz₂ hy₂_ne hz₂_ne hB hB'
    (mul_left_cancel hEq)⟩
/-- Uniqueness of $\varphi_2(y_1^{-1})\,\varphi_1(y_2^{-1})\,\varphi_2(y_3^{-1})\,B$ on
$\Delta_{1,1}$. -/
theorem phiTwo_phiOne_phiTwo_inv_mul_upperTriangular_eq
    {y₁ z₁ y₂ z₂ y₃ z₃ : SpecialLinearGroup (Fin 2) EisensteinInt}
    {B B' : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hy₁ : y₁ ∈ steinbergY) (hz₁ : z₁ ∈ steinbergY)
    (hy₂ : y₂ ∈ steinbergY) (hz₂ : z₂ ∈ steinbergY)
    (hy₃ : y₃ ∈ steinbergY) (hz₃ : z₃ ∈ steinbergY)
    (hy₂_ne : y₂ ≠ 1) (hz₂_ne : z₂ ≠ 1) (hy₃_ne : y₃ ≠ 1) (hz₃_ne : z₃ ≠ 1)
    (hB : B ∈ upperTriangularSL3) (hB' : B' ∈ upperTriangularSL3)
    (hEq : phiTwo y₁⁻¹ * (phiOne y₂⁻¹ * (phiTwo y₃⁻¹ * B)) =
      phiTwo z₁⁻¹ * (phiOne z₂⁻¹ * (phiTwo z₃⁻¹ * B'))) :
    y₁ = z₁ ∧ y₂ = z₂ ∧ y₃ = z₃ ∧ B = B' := by
  have hK00 : ((phiTwo y₃⁻¹ * B : SpecialLinearGroup (Fin 3) EisensteinInt) :
      Matrix (Fin 3) (Fin 3) EisensteinInt) 0 0 ≠ 0 :=
    (phiTwo_mul_entries y₃⁻¹ B 0).1.symm ▸ diag_ne_zero_of_mem_upperTriangularSL3 hB 0
  have hy₁_eq : y₁ = z₁ := steinbergY_eq_of_mul_inv_entry_one_zero hy₁ hz₁
    (mul_inv_one_zero_eq_zero_of_phiTwo_phiOne_mul_deltaTwo hy₂ hy₂_ne
      (mem_deltaTwo_of_phiTwo_mul_upperTriangular hB) hK00
      (mem_deltaTwo_of_phiTwo_mul_upperTriangular hB') hEq)
  subst hy₁_eq
  have hEq₂ : phiOne y₂⁻¹ * (phiTwo y₃⁻¹ * B) = phiOne z₂⁻¹ * (phiTwo z₃⁻¹ * B') :=
    mul_left_cancel hEq
  have hwEq₂ : phiTwo y₂⁻¹ * (phiOne y₃⁻¹ * wedgeTwo B) =
      phiTwo z₂⁻¹ * (phiOne z₃⁻¹ * wedgeTwo B') := by
    simpa only [wedgeTwo_mul, wedgeTwo_phiOne, wedgeTwo_phiTwo] using congrArg wedgeTwo hEq₂
  have hWB := wedgeTwo_mem_upperTriangularSL3 hB
  have hWB' := wedgeTwo_mem_upperTriangularSL3 hB'
  have hWB_d2 : wedgeTwo B ∈ deltaTwo :=
    (mem_deltaTwo_iff _).mpr ⟨((mem_upperTriangularSL3_iff_entries _).mp hWB).1,
      ((mem_upperTriangularSL3_iff_entries _).mp hWB).2.1⟩
  have hWB'_d2 : wedgeTwo B' ∈ deltaTwo :=
    (mem_deltaTwo_iff _).mpr ⟨((mem_upperTriangularSL3_iff_entries _).mp hWB').1,
      ((mem_upperTriangularSL3_iff_entries _).mp hWB').2.1⟩
  have hdet₂ := mul_inv_one_zero_eq_zero_of_phiTwo_phiOne_mul_deltaTwo hy₃ hy₃_ne hWB_d2
    (diag_ne_zero_of_mem_upperTriangularSL3 hWB 0) hWB'_d2 hwEq₂
  rw [sl2_mul_inv_entry_one_zero] at hdet₂
  have hy₂_eq : y₂ = z₂ := (steinbergY_eq_of_det_bottom_eq_zero hz₂ hz₂_ne hy₂ hy₂_ne hdet₂).symm
  subst hy₂_eq
  have hmul₃ : phiTwo (z₃ * y₃⁻¹) * B = B' := by
    have hEq₃ := mul_left_cancel hEq₂
    rw [map_mul, mul_assoc, hEq₃, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have h21 := congrArg (fun X : SpecialLinearGroup (Fin 3) EisensteinInt ↦
    (X : Matrix (Fin 3) (Fin 3) EisensteinInt) 2 1) hmul₃
  rw [(phiTwo_mul_entries (z₃ * y₃⁻¹) B 1).2.2,
    ((mem_upperTriangularSL3_iff_entries B).mp hB).2.2,
    ((mem_upperTriangularSL3_iff_entries B').mp hB').2.2] at h21
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero] at h21
  have hdet₃ := (mul_eq_zero.mp h21).resolve_right (diag_ne_zero_of_mem_upperTriangularSL3 hB 1)
  rw [sl2_mul_inv_entry_one_zero] at hdet₃
  have hy₃_eq : y₃ = z₃ := (steinbergY_eq_of_det_bottom_eq_zero hz₃ hz₃_ne hy₃ hy₃_ne hdet₃).symm
  subst hy₃_eq
  exact ⟨rfl, rfl, rfl, mul_left_cancel (mul_left_cancel hEq₂)⟩

/-- **Right Bruhat parameter uniqueness on $\Delta_2$.** -/
theorem right_bruhat_deltaTwo_eq_iff {y z} {d d' u u' C C'}
    (hy : y ∈ steinbergY) (hz : z ∈ steinbergY) (hd : d ∈ diagonalThree) (hd' : d' ∈ diagonalThree)
    (hu : u ∈ unipotentModThree) (hu' : u' ∈ unipotentModThree)
    (hC : C ∈ gammaInftyThree) (hC' : C' ∈ gammaInftyThree) :
    phiTwo y⁻¹ * d * u * C = phiTwo z⁻¹ * d' * u' * C' ↔
      y = z ∧ d = d' ∧ u = u' ∧ C = C' := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl, rfl⟩ ↦ rfl⟩
  obtain ⟨hy_eq, hB_eq⟩ := phiTwo_inv_mul_upperTriangular_eq hy hz
    (rightBorel_mem_upperTriangularSL3 hd hu hC) (rightBorel_mem_upperTriangularSL3 hd' hu' hC')
    (by simpa only [mul_assoc] using h)
  exact ⟨hy_eq, (diagonalThree_mul_unipotentModThree_mul_gammaInftyThree_eq_iff
    hd hd' hu hu' hC hC').mp hB_eq⟩
/-- **Unique element-level right Bruhat decomposition on $\Delta_2$.** -/
theorem existsUnique_right_bruhat_deltaTwo {A} (hA : A ∈ deltaTwo) :
    ∃! p : _ × _ × _ × _, p.1 ∈ steinbergY ∧ p.2.1 ∈ diagonalThree ∧ p.2.2.1 ∈ unipotentModThree ∧
      p.2.2.2 ∈ gammaInftyThree ∧ A = phiTwo p.1⁻¹ * p.2.1 * p.2.2.1 * p.2.2.2 := by
  obtain ⟨y, d, u, C, hy, hd, hu, hC, hEq⟩ := exists_right_bruhat_deltaTwo hA
  refine ⟨(y, d, u, C), ⟨hy, hd, hu, hC, hEq⟩, ?_⟩
  rintro ⟨z, d', u', C'⟩ ⟨hz, hd', hu', hC', hEq'⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (right_bruhat_deltaTwo_eq_iff hz hy hd' hd hu' hu hC' hC).mp
    (hEq'.symm.trans hEq)
  rfl
/-- **Disjointness of the right $\Gamma_\infty(3)$-coset cells on $\Delta_2$.** -/
theorem pairwiseDisjoint_rightCellDeltaTwo :
    Set.PairwiseDisjoint
      {p : _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ diagonalThree ∧ p.2.2 ∈ unipotentModThree}
      (fun p ↦ rightCellDeltaTwo p.1 p.2.1 p.2.2) := by
  rintro ⟨y, d, u⟩ ⟨hy, hd, hu⟩ ⟨z, d', u'⟩ ⟨hz, hd', hu'⟩ hne
  refine Set.disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
  obtain ⟨C, hC, hEq₁⟩ := (mem_rightCellDeltaTwo_iff A y d u).mp hA₁
  obtain ⟨C', hC', hEq₂⟩ := (mem_rightCellDeltaTwo_iff A z d' u').mp hA₂
  obtain ⟨rfl, rfl, rfl, _⟩ :=
    (right_bruhat_deltaTwo_eq_iff hy hz hd hd' hu hu' hC hC').mp (hEq₁.symm.trans hEq₂)
  rfl
/-- **Indexed-union cell decomposition of $\Delta_2$.** -/
theorem deltaTwo_eq_iUnion_rightCellDeltaTwo :
    deltaTwo =
      ⋃ y ∈ steinbergY, ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, rightCellDeltaTwo y d u := by
  ext A; simp only [Set.mem_iUnion, mem_rightCellDeltaTwo_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨y, _, d, hd, u, hu, C, hC, hEq⟩ ↦ ?_⟩
  · obtain ⟨y, d, u, C, hy, hd, hu, hC, hEq⟩ := exists_right_bruhat_deltaTwo hA
    exact ⟨y, hy, d, hd, u, hu, C, hC, hEq⟩
  · rw [hEq, mul_assoc, mul_assoc]
    exact mem_deltaTwo_of_phiTwo_mul_upperTriangular
      (by simpa [mul_assoc] using rightBorel_mem_upperTriangularSL3 hd hu hC)

/-- **Right Bruhat parameter uniqueness on $\Delta_{1,0}$.** -/
theorem right_bruhat_deltaOneZero_eq_iff {y₁ z₁ y₂ z₂} {d d' u u' C C'}
    (hy₁ : y₁ ∈ steinbergY) (hz₁ : z₁ ∈ steinbergY) (hy₂ : y₂ ∈ steinbergY) (hz₂ : z₂ ∈ steinbergY)
    (hy₂_ne : y₂ ≠ 1) (hz₂_ne : z₂ ≠ 1) (hd : d ∈ diagonalThree) (hd' : d' ∈ diagonalThree)
    (hu : u ∈ unipotentModThree) (hu' : u' ∈ unipotentModThree)
    (hC : C ∈ gammaInftyThree) (hC' : C' ∈ gammaInftyThree) :
    phiTwo y₁⁻¹ * phiOne y₂⁻¹ * d * u * C = phiTwo z₁⁻¹ * phiOne z₂⁻¹ * d' * u' * C' ↔
      y₁ = z₁ ∧ y₂ = z₂ ∧ d = d' ∧ u = u' ∧ C = C' := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl, rfl, rfl⟩ ↦ rfl⟩
  obtain ⟨hy₁_eq, hy₂_eq, hB_eq⟩ := phiTwo_phiOne_inv_mul_upperTriangular_eq
    hy₁ hz₁ hy₂ hz₂ hy₂_ne hz₂_ne
    (rightBorel_mem_upperTriangularSL3 hd hu hC) (rightBorel_mem_upperTriangularSL3 hd' hu' hC')
    (by simpa only [mul_assoc] using h)
  exact ⟨hy₁_eq, hy₂_eq, (diagonalThree_mul_unipotentModThree_mul_gammaInftyThree_eq_iff
    hd hd' hu hu' hC hC').mp hB_eq⟩
/-- **Unique element-level right Bruhat decomposition on $\Delta_{1,0}$.** -/
theorem existsUnique_right_bruhat_deltaOneZero {A} (hA : A ∈ deltaOneZero) :
    ∃! p : _ × _ × _ × _ × _, p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧
      p.2.2.1 ∈ diagonalThree ∧ p.2.2.2.1 ∈ unipotentModThree ∧ p.2.2.2.2 ∈ gammaInftyThree ∧
      A = phiTwo p.1⁻¹ * phiOne p.2.1⁻¹ * p.2.2.1 * p.2.2.2.1 * p.2.2.2.2 := by
  obtain ⟨y₁, y₂, d, u, C, hy₁, hy₂, hy₂_ne, hd, hu, hC, hEq⟩ := exists_right_bruhat_deltaOneZero hA
  refine ⟨(y₁, y₂, d, u, C), ⟨hy₁, hy₂, hy₂_ne, hd, hu, hC, hEq⟩, ?_⟩
  rintro ⟨z₁, z₂, d', u', C'⟩ ⟨hz₁, hz₂, hz₂_ne, hd', hu', hC', hEq'⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := (right_bruhat_deltaOneZero_eq_iff
    hz₁ hy₁ hz₂ hy₂ hz₂_ne hy₂_ne hd' hd hu' hu hC' hC).mp (hEq'.symm.trans hEq)
  rfl
/-- **Disjointness of the right $\Gamma_\infty(3)$-coset cells on $\Delta_{1,0}$.** -/
theorem pairwiseDisjoint_rightCellDeltaOneZero :
    Set.PairwiseDisjoint
      {p : _ × _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧
        p.2.2.1 ∈ diagonalThree ∧ p.2.2.2 ∈ unipotentModThree}
      (fun p ↦ rightCellDeltaOneZero p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨y₁, y₂, d, u⟩ ⟨hy₁, hy₂, hy₂_ne, hd, hu⟩ ⟨z₁, z₂, d', u'⟩ ⟨hz₁, hz₂, hz₂_ne, hd', hu'⟩ hne
  refine Set.disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
  obtain ⟨C, hC, hEq₁⟩ := (mem_rightCellDeltaOneZero_iff A y₁ y₂ d u).mp hA₁
  obtain ⟨C', hC', hEq₂⟩ := (mem_rightCellDeltaOneZero_iff A z₁ z₂ d' u').mp hA₂
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := (right_bruhat_deltaOneZero_eq_iff
    hy₁ hz₁ hy₂ hz₂ hy₂_ne hz₂_ne hd hd' hu hu' hC hC').mp (hEq₁.symm.trans hEq₂)
  rfl
/-- **Indexed-union cell decomposition of $\Delta_{1,0}$.** -/
theorem deltaOneZero_eq_iUnion_rightCellDeltaOneZero :
    deltaOneZero =
      ⋃ y₁ ∈ steinbergY, ⋃ y₂ ∈ steinbergY \ ({1} : Set _),
        ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, rightCellDeltaOneZero y₁ y₂ d u := by
  ext A
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, mem_rightCellDeltaOneZero_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨y₁, _, y₂, ⟨hy₂, hy₂_ne⟩, d, hd, u, hu, C, hC, hEq⟩ ↦ ?_⟩
  · obtain ⟨y₁, y₂, d, u, C, hy₁, hy₂, hy₂_ne, hd, hu, hC, hEq⟩ :=
      exists_right_bruhat_deltaOneZero hA
    exact ⟨y₁, hy₁, y₂, ⟨hy₂, hy₂_ne⟩, d, hd, u, hu, C, hC, hEq⟩
  · have hEq' : A = phiTwo y₁⁻¹ * (phiOne y₂⁻¹ * (d * u * C)) := by simpa only [mul_assoc] using hEq
    exact hEq' ▸ mem_deltaOneZero_of_phiTwo_phiOne_mul_upperTriangular hy₂ hy₂_ne
      (rightBorel_mem_upperTriangularSL3 hd hu hC)

/-- **Right Bruhat parameter uniqueness on $\Delta_{1,1}$.** -/
theorem right_bruhat_deltaOneOne_eq_iff {y₁ z₁ y₂ z₂ y₃ z₃} {d d' u u' C C'}
    (hy₁ : y₁ ∈ steinbergY) (hz₁ : z₁ ∈ steinbergY) (hy₂ : y₂ ∈ steinbergY) (hz₂ : z₂ ∈ steinbergY)
    (hy₃ : y₃ ∈ steinbergY) (hz₃ : z₃ ∈ steinbergY)
    (hy₂_ne : y₂ ≠ 1) (hz₂_ne : z₂ ≠ 1) (hy₃_ne : y₃ ≠ 1) (hz₃_ne : z₃ ≠ 1)
    (hd : d ∈ diagonalThree) (hd' : d' ∈ diagonalThree) (hu : u ∈ unipotentModThree)
    (hu' : u' ∈ unipotentModThree) (hC : C ∈ gammaInftyThree) (hC' : C' ∈ gammaInftyThree) :
    phiTwo y₁⁻¹ * phiOne y₂⁻¹ * phiTwo y₃⁻¹ * d * u * C =
        phiTwo z₁⁻¹ * phiOne z₂⁻¹ * phiTwo z₃⁻¹ * d' * u' * C' ↔
      y₁ = z₁ ∧ y₂ = z₂ ∧ y₃ = z₃ ∧ d = d' ∧ u = u' ∧ C = C' := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ↦ rfl⟩
  obtain ⟨hy₁_eq, hy₂_eq, hy₃_eq, hB_eq⟩ := phiTwo_phiOne_phiTwo_inv_mul_upperTriangular_eq
    hy₁ hz₁ hy₂ hz₂ hy₃ hz₃ hy₂_ne hz₂_ne hy₃_ne hz₃_ne
    (rightBorel_mem_upperTriangularSL3 hd hu hC) (rightBorel_mem_upperTriangularSL3 hd' hu' hC')
    (by simpa only [mul_assoc] using h)
  exact ⟨hy₁_eq, hy₂_eq, hy₃_eq, (diagonalThree_mul_unipotentModThree_mul_gammaInftyThree_eq_iff
    hd hd' hu hu' hC hC').mp hB_eq⟩
/-- **Unique element-level right Bruhat decomposition on $\Delta_{1,1}$.** -/
theorem existsUnique_right_bruhat_deltaOneOne {A} (hA : A ∈ deltaOneOne) :
    ∃! p : _ × _ × _ × _ × _ × _,
      p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧ p.2.2.1 ∈ steinbergY ∧ p.2.2.1 ≠ 1 ∧
        p.2.2.2.1 ∈ diagonalThree ∧ p.2.2.2.2.1 ∈ unipotentModThree ∧
        p.2.2.2.2.2 ∈ gammaInftyThree ∧
        A = phiTwo p.1⁻¹ * phiOne p.2.1⁻¹ * phiTwo p.2.2.1⁻¹ *
          p.2.2.2.1 * p.2.2.2.2.1 * p.2.2.2.2.2 := by
  obtain ⟨y₁, y₂, y₃, d, u, C, hy₁, hy₂, hy₃, hd, hu, hC, hEq⟩ :=
    exists_right_bruhat_decomposition A
  have hy₂_ne := ne_one_of_right_bruhat_mem_deltaOne hd hu hC hEq (deltaOneOne_subset_deltaOne hA)
  have hy₃_ne := ne_one_of_right_bruhat_mem_deltaOneOne hd hu hC hEq hA
  refine ⟨(y₁, y₂, y₃, d, u, C), ⟨hy₁, hy₂, hy₂_ne, hy₃, hy₃_ne, hd, hu, hC, hEq⟩, ?_⟩
  rintro ⟨z₁, z₂, z₃, d', u', C'⟩ ⟨hz₁, hz₂, hz₂_ne, hz₃, hz₃_ne, hd', hu', hC', hEq'⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := (right_bruhat_deltaOneOne_eq_iff
    hz₁ hy₁ hz₂ hy₂ hz₃ hy₃ hz₂_ne hy₂_ne hz₃_ne hy₃_ne hd' hd hu' hu hC' hC).mp
    (hEq'.symm.trans hEq)
  rfl
/-- **Disjointness of the right $\Gamma_\infty(3)$-coset cells on $\Delta_{1,1}$.** -/
theorem pairwiseDisjoint_rightCellDeltaOneOne :
    Set.PairwiseDisjoint
      {p : _ × _ × _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧
        p.2.2.1 ∈ steinbergY ∧ p.2.2.1 ≠ 1 ∧
        p.2.2.2.1 ∈ diagonalThree ∧ p.2.2.2.2 ∈ unipotentModThree}
      (fun p ↦ rightCellDeltaOneOne p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  rintro ⟨y₁, y₂, y₃, d, u⟩ ⟨hy₁, hy₂, hy₂_ne, hy₃, hy₃_ne, hd, hu⟩
    ⟨z₁, z₂, z₃, d', u'⟩ ⟨hz₁, hz₂, hz₂_ne, hz₃, hz₃_ne, hd', hu'⟩ hne
  refine Set.disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
  obtain ⟨C, hC, hEq₁⟩ := (mem_rightCellDeltaOneOne_iff A y₁ y₂ y₃ d u).mp hA₁
  obtain ⟨C', hC', hEq₂⟩ := (mem_rightCellDeltaOneOne_iff A z₁ z₂ z₃ d' u').mp hA₂
  obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := (right_bruhat_deltaOneOne_eq_iff
    hy₁ hz₁ hy₂ hz₂ hy₃ hz₃ hy₂_ne hz₂_ne hy₃_ne hz₃_ne hd hd' hu hu' hC hC').mp
    (hEq₁.symm.trans hEq₂)
  rfl
/-- **Indexed-union cell decomposition of $\Delta_{1,1}$.** -/
theorem deltaOneOne_eq_iUnion_rightCellDeltaOneOne :
    deltaOneOne =
      ⋃ y₁ ∈ steinbergY, ⋃ y₂ ∈ steinbergY \ ({1} : Set _), ⋃ y₃ ∈ steinbergY \ ({1} : Set _),
        ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, rightCellDeltaOneOne y₁ y₂ y₃ d u := by
  ext A
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, mem_rightCellDeltaOneOne_iff]
  refine ⟨fun hA ↦ ?_,
      fun ⟨y₁, _, y₂, ⟨hy₂, hy₂_ne⟩, y₃, ⟨hy₃, hy₃_ne⟩, d, hd, u, hu, C, hC, hEq⟩ ↦ ?_⟩
  · obtain ⟨⟨y₁, y₂, y₃, d, u, C⟩, ⟨hy₁, hy₂, hy₂_ne, hy₃, hy₃_ne, hd, hu, hC, hEq⟩, _⟩ :=
      existsUnique_right_bruhat_deltaOneOne hA
    exact ⟨y₁, hy₁, y₂, ⟨hy₂, hy₂_ne⟩, y₃, ⟨hy₃, hy₃_ne⟩, d, hd, u, hu, C, hC, hEq⟩
  · have hEq' : A = phiTwo y₁⁻¹ * (phiOne y₂⁻¹ * (phiTwo y₃⁻¹ * (d * u * C))) := by
      simpa only [mul_assoc] using hEq
    exact hEq' ▸ mem_deltaOneOne_of_phiTwo_phiOne_phiTwo_mul_upperTriangular hy₂ hy₂_ne hy₃ hy₃_ne
      (rightBorel_mem_upperTriangularSL3 hd hu hC)

/-- **Right Bruhat-like disjoint cell decomposition of $\mathrm{SL}_3(\mathbb{Z}[\omega])$.** -/
theorem bruhat_right_decomposition :
    (Set.univ : Set (SpecialLinearGroup (Fin 3) EisensteinInt)) =
        deltaTwo ∪ deltaOneZero ∪ deltaOneOne ∧
      Disjoint deltaTwo deltaOneZero ∧ Disjoint deltaTwo deltaOneOne ∧
      Disjoint deltaOneZero deltaOneOne ∧
      (deltaTwo =
        ⋃ y ∈ steinbergY, ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, rightCellDeltaTwo y d u) ∧
      (deltaOneZero =
        ⋃ y₁ ∈ steinbergY, ⋃ y₂ ∈ steinbergY \ ({1} : Set _),
          ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, rightCellDeltaOneZero y₁ y₂ d u) ∧
      (deltaOneOne =
        ⋃ y₁ ∈ steinbergY, ⋃ y₂ ∈ steinbergY \ ({1} : Set _), ⋃ y₃ ∈ steinbergY \ ({1} : Set _),
          ⋃ d ∈ diagonalThree, ⋃ u ∈ unipotentModThree, rightCellDeltaOneOne y₁ y₂ y₃ d u) ∧
      Set.PairwiseDisjoint
        {p : _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ diagonalThree ∧ p.2.2 ∈ unipotentModThree}
        (fun p ↦ rightCellDeltaTwo p.1 p.2.1 p.2.2) ∧
      Set.PairwiseDisjoint
        {p : _ × _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧
          p.2.2.1 ∈ diagonalThree ∧ p.2.2.2 ∈ unipotentModThree}
        (fun p ↦ rightCellDeltaOneZero p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      Set.PairwiseDisjoint
        {p : _ × _ × _ × _ × _ | p.1 ∈ steinbergY ∧ p.2.1 ∈ steinbergY ∧ p.2.1 ≠ 1 ∧
          p.2.2.1 ∈ steinbergY ∧ p.2.2.1 ≠ 1 ∧
          p.2.2.2.1 ∈ diagonalThree ∧ p.2.2.2.2 ∈ unipotentModThree}
        (fun p ↦ rightCellDeltaOneOne p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  refine ⟨?_, disjoint_deltaOneZero_deltaTwo.symm, disjoint_deltaOneOne_deltaTwo.symm,
    disjoint_deltaOneZero_deltaOneOne, deltaTwo_eq_iUnion_rightCellDeltaTwo,
    deltaOneZero_eq_iUnion_rightCellDeltaOneZero, deltaOneOne_eq_iUnion_rightCellDeltaOneOne,
    pairwiseDisjoint_rightCellDeltaTwo, pairwiseDisjoint_rightCellDeltaOneZero,
    pairwiseDisjoint_rightCellDeltaOneOne⟩
  rw [← deltaOneZero_union_deltaOneOne_union_deltaTwo_eq_univ]; ac_rfl

end SpecialLinearGroup
end Matrix

end Papers.arxiv_2306_12615

end
