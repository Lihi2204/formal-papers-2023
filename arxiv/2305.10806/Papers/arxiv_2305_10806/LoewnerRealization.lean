module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Adaptive choice of near-optimal expansion points for interpolation-based
   structure-preserving model reduction", arXiv:2305.10806, https://arxiv.org/abs/2305.10806,
   DOI: https://doi.org/10.1007/s10444-024-10166-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Loewner.Tangential
public import PaperLib.NumericalAnalysis.ModelReduction.Loewner.Hermite
public import Papers.arxiv_2305_10806.StructuredProjection
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Tangential Loewner Realizations, SVD Truncation, Realification, and TF-IRKA

Formalization of Sections 2.2 and 2.3 of Aumann & Werner (`arXiv:2305.10806`):

1. **Sampled tangential Loewner realization (Section 2.2)**: `loewnerRightData`,
   `loewnerLeftData`, `star_loewnerLeftData`, descriptor realization `(loewnerE, loewnerA,
   loewnerB, loewnerC)`, `loewnerTransfer`, barycentric equivalence
   `loewnerTransfer_eq_loewnerOutput_mul`, and square interpolation
   `loewnerTransfer_interp_right`, `loewnerTransfer_interp_left`.
2. **Minimal order and SVD rank truncation (Section 2.2)**: block ranges
   `range_fromCols_mulVecLin`, `range_conjTranspose_fromRows_mulVecLin`, rank & interpolation
   `loewner_svd_truncation_rank`, `loewner_svd_truncation_interp`, and `Fin 3 → Fin 2` witness
   `loewner_svd_truncation_witness_fin_three_to_two`.
3. **Reflection principle, realification, and Erratum 2 (Section 2.2)**: `HasConjugatePairs`,
   conjugate closure of Loewner data, realification `loewnerRealify_real_and_interp`, and
   refutation `erratum_loewnerRealify_swapped_VW_disproof` of the swapped tuple at `main.tex:753`.
4. **TF-IRKA, Hermite interpolation, $\mathcal{H}_2$-optimality, and Erratum 3 (Section 2.3)**:
   `tfirkaE`, `tfirkaA`, `tfirkaB`, `tfirkaC`, `tfirkaTransfer`, `tfirkaA_diag_eq_deriv_smul`,
   `tfirka_hermite_interp`, `tfirkaUpdate`, `tfirkaUpdateLiteral`,
   `tfirka_eq_petrovGalerkin_firstOrder`, `IsInterpolatoryH2Optimal`,
   `isInterpolatoryH2Optimal_of_tfirka_fixedPoint`, `deriv_conj_of_reflection`,
   `tfirka_realify_real_and_transfer`, and refutation `erratum_mirror_update_neg_vs_neg_star` of
   the un-conjugated `-λ_j` update in Algorithms 1–3 (`main.tex:792,961,1117`).

## Source correspondence & errata

* `main.tex` (`arXiv:2305.10806`):
  Section 2.2 (`\label{sec:loewner}`, `L624-756`, `(eqn:loewL)`, `(eqn:loewLs)`,
  `(eqn:loewWV)`, `(eqn:loew)`) and Section 2.3 (`\label{sec:tfirka}`, `L759-883`,
  `(eqn:tfirka_E)`, `(eqn:tfirka_A)`, `(eqn:tfirka_BC)`).
* **Erratum 2 (`main.tex:753`)**: The displayed realification swaps `W_L` and `V_L` as
  `(-Jᴴ L J, -Jᴴ L_σ J, Jᴴ W_L, V_L J)` (`erratum_loewnerRealify_swapped_VW_disproof`); the
  corrected realization is `(-Jᴴ L J, -Jᴴ L_σ J, Jᴴ V_L, W_L J)`.
* **Erratum 3 (`main.tex:792`, `961`, `1117`)**: Algorithms 1–3 write `σ_j ← -λ_j` instead of the
  imaginary-axis mirror `-star λ_j` (`erratum_mirror_update_neg_vs_neg_star`).
-/

public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_10806

private lemma matrix_map_star_mul {a b c : Type*} [Fintype b]
    (X : Matrix a b ℂ) (Y : Matrix b c ℂ) :
    (X * Y).map star = X.map star * Y.map star := by
  ext i j; simp [Matrix.mul_apply]

private lemma pencilTransfer_map_star_of_real {n m p : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ)
    (hE : E.map star = E) (hA : A.map star = A)
    (hB : B.map star = B) (hC : C.map star = C) (s : ℂ) :
    pencilTransfer E A B C (star s) = (pencilTransfer E A B C s).map star := by
  have hdet_map (M : Matrix n n ℂ) : (M.map star).det = star M.det := by
    have hM : M.map star = Mᵀᴴ := by ext i j; rfl
    rw [hM, det_conjTranspose, det_transpose]
  have hsub : (s • E - A).map star = star s • E - A := by
    ext i j
    have he := congrFun (congrFun hE i) j
    have ha := congrFun (congrFun hA i) j
    rw [Matrix.map_apply] at he ha
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub,
      star_mul', he, ha, mul_comm]
  have hinv : (s • E - A)⁻¹.map star = (star s • E - A)⁻¹ := by
    by_cases hu : IsUnit (s • E - A).det
    · refine (Matrix.inv_eq_right_inv ?_).symm
      rw [← hsub, ← matrix_map_star_mul, Matrix.mul_nonsing_inv _ hu]
      ext i j; simp [Matrix.one_apply, apply_ite]
    · have hnd : ¬ IsUnit (star s • E - A).det := fun h ↦ hu <| by
        rw [← hsub, hdet_map] at h; exact isUnit_star.mp h
      rw [nonsing_inv_apply_not_isUnit _ hnd, nonsing_inv_apply_not_isUnit _ hu]
      ext i j; simp
  rw [pencilTransfer_def, pencilTransfer_def, matrix_map_star_mul, matrix_map_star_mul,
    hC, hB, hinv]

/-! ### 1. Sampled Tangential Loewner Realization (Section 2.2) -/

section SampledLoewner

section DataExtraction

variable {F qL qR m p 𝕜 : Type*}

/-- Right tangential transfer-function data vector `w i = H (κ i) *ᵥ r_dir i`. -/
def loewnerRightData [Fintype m] [NonUnitalNonAssocSemiring 𝕜]
    (H : F → Matrix p m 𝕜) (κ : qR → F) (r_dir : qR → m → 𝕜) (i : qR) : p → 𝕜 :=
  H (κ i) *ᵥ r_dir i

/-- Definitional expansion of `loewnerRightData`. -/
theorem loewnerRightData_def [Fintype m] [NonUnitalNonAssocSemiring 𝕜]
    (H : F → Matrix p m 𝕜) (κ : qR → F) (r_dir : qR → m → 𝕜) (i : qR) :
    loewnerRightData H κ r_dir i = H (κ i) *ᵥ r_dir i := (rfl)

/-- Entrywise evaluation of `loewnerRightData`. -/
@[simp, grind =]
theorem loewnerRightData_apply [Fintype m] [NonUnitalNonAssocSemiring 𝕜]
    (H : F → Matrix p m 𝕜) (κ : qR → F) (r_dir : qR → m → 𝕜) (i : qR) (k : p) :
    loewnerRightData H κ r_dir i k = (H (κ i) *ᵥ r_dir i) k := (rfl)

/-- Left tangential transfer-function data vector `v j = (H (μ j))ᴴ *ᵥ l j`, equivalently
satisfying `star (v j) = star (l j) ᵥ* H (μ j)`. -/
def loewnerLeftData [Fintype p] [Semiring 𝕜] [StarRing 𝕜]
    (H : F → Matrix p m 𝕜) (μ : qL → F) (l : qL → p → 𝕜) (j : qL) : m → 𝕜 :=
  (H (μ j))ᴴ *ᵥ l j

/-- Definitional expansion of `loewnerLeftData`. -/
theorem loewnerLeftData_def [Fintype p] [Semiring 𝕜] [StarRing 𝕜]
    (H : F → Matrix p m 𝕜) (μ : qL → F) (l : qL → p → 𝕜) (j : qL) :
    loewnerLeftData H μ l j = (H (μ j))ᴴ *ᵥ l j := (rfl)

/-- Entrywise evaluation of `loewnerLeftData`. -/
@[simp, grind =]
theorem loewnerLeftData_apply [Fintype p] [Semiring 𝕜] [StarRing 𝕜]
    (H : F → Matrix p m 𝕜) (μ : qL → F) (l : qL → p → 𝕜) (j : qL) (k : m) :
    loewnerLeftData H μ l j k = ((H (μ j))ᴴ *ᵥ l j) k := (rfl)

/-- Row-vector identity `star (loewnerLeftData H μ l j) = star (l j) ᵥ* H (μ j)`, matching
`v_j^H = l_j^H H(μ_j)`. -/
@[simp, grind =]
theorem star_loewnerLeftData [Fintype p] [CommSemiring 𝕜] [StarRing 𝕜]
    (H : F → Matrix p m 𝕜) (μ : qL → F) (l : qL → p → 𝕜) (j : qL) :
    star (loewnerLeftData H μ l j) = star (l j) ᵥ* H (μ j) := by
  ext k; simp [loewnerLeftData_def, mulVec, vecMul, dotProduct, mul_comm]

end DataExtraction

section RealizationDefs

variable {qL qR q m p 𝕜 : Type*}

/-- Loewner realization input matrix `B_L := V_L = loewnerInput v`. -/
def loewnerB [Star 𝕜] (v : qL → m → 𝕜) : Matrix qL m 𝕜 := loewnerInput v

/-- Definitional expansion of `loewnerB`. -/
theorem loewnerB_def [Star 𝕜] (v : qL → m → 𝕜) : loewnerB v = loewnerInput v := (rfl)

/-- Entrywise evaluation of `loewnerB`. -/
@[simp, grind =]
theorem loewnerB_apply [Star 𝕜] (v : qL → m → 𝕜) (j : qL) (k : m) :
    loewnerB v j k = star (v j k) := by rw [loewnerB_def, loewnerInput_apply]

/-- Loewner realization output matrix `C_L := W_L = loewnerOutput w`. -/
def loewnerC (w : qR → p → 𝕜) : Matrix p qR 𝕜 := loewnerOutput w

/-- Definitional expansion of `loewnerC`. -/
theorem loewnerC_def (w : qR → p → 𝕜) : loewnerC w = loewnerOutput w := (rfl)

/-- Entrywise evaluation of `loewnerC`. -/
@[simp, grind =]
theorem loewnerC_apply (w : qR → p → 𝕜) (k : p) (i : qR) :
    loewnerC w k i = w i k := by rw [loewnerC_def, loewnerOutput_apply]

variable [Fintype m] [Fintype p] [Field 𝕜] [StarRing 𝕜]

/-- Loewner descriptor matrix `E_L := -L`. -/
def loewnerE (μ : qL → 𝕜) (κ : qR → 𝕜) (l : qL → p → 𝕜) (v : qL → m → 𝕜)
    (r_dir : qR → m → 𝕜) (w : qR → p → 𝕜) : Matrix qL qR 𝕜 :=
  -(tangentialLoewner μ κ l v r_dir w)

/-- Definitional expansion of `loewnerE`. -/
theorem loewnerE_def (μ : qL → 𝕜) (κ : qR → 𝕜) (l : qL → p → 𝕜) (v : qL → m → 𝕜)
    (r_dir : qR → m → 𝕜) (w : qR → p → 𝕜) :
    loewnerE μ κ l v r_dir w = -(tangentialLoewner μ κ l v r_dir w) := (rfl)

/-- Entrywise evaluation of `loewnerE`. -/
@[simp, grind =]
theorem loewnerE_apply (μ : qL → 𝕜) (κ : qR → 𝕜) (l : qL → p → 𝕜) (v : qL → m → 𝕜)
    (r_dir : qR → m → 𝕜) (w : qR → p → 𝕜) (j : qL) (i : qR) :
    loewnerE μ κ l v r_dir w j i =
      -((star (v j) ⬝ᵥ r_dir i - star (l j) ⬝ᵥ w i) / (μ j - κ i)) := by
  rw [loewnerE_def, Matrix.neg_apply, tangentialLoewner_apply]

/-- Loewner state matrix `A_L := -L_σ`. -/
def loewnerA (μ : qL → 𝕜) (κ : qR → 𝕜) (l : qL → p → 𝕜) (v : qL → m → 𝕜)
    (r_dir : qR → m → 𝕜) (w : qR → p → 𝕜) : Matrix qL qR 𝕜 :=
  -(tangentialShiftedLoewner μ κ l v r_dir w)

/-- Definitional expansion of `loewnerA`. -/
theorem loewnerA_def (μ : qL → 𝕜) (κ : qR → 𝕜) (l : qL → p → 𝕜) (v : qL → m → 𝕜)
    (r_dir : qR → m → 𝕜) (w : qR → p → 𝕜) :
    loewnerA μ κ l v r_dir w = -(tangentialShiftedLoewner μ κ l v r_dir w) := (rfl)

/-- Entrywise evaluation of `loewnerA`. -/
@[simp, grind =]
theorem loewnerA_apply (μ : qL → 𝕜) (κ : qR → 𝕜) (l : qL → p → 𝕜) (v : qL → m → 𝕜)
    (r_dir : qR → m → 𝕜) (w : qR → p → 𝕜) (j : qL) (i : qR) :
    loewnerA μ κ l v r_dir w j i =
      -((μ j * (star (v j) ⬝ᵥ r_dir i) - κ i * (star (l j) ⬝ᵥ w i)) / (μ j - κ i)) := by
  rw [loewnerA_def, Matrix.neg_apply, tangentialShiftedLoewner_apply]

/-- Transfer function `H_L(s) = C_L (s E_L - A_L)⁻¹ B_L` of the square tangential Loewner
realization, defined via `structuredTransfer`. -/
noncomputable def loewnerTransfer [Fintype q] [DecidableEq q] (μ κ : q → 𝕜)
    (l : q → p → 𝕜) (v r_dir : q → m → 𝕜) (w : q → p → 𝕜) (s : 𝕜) : Matrix p m 𝕜 :=
  structuredTransfer (fun z ↦ z • loewnerE μ κ l v r_dir w - loewnerA μ κ l v r_dir w)
    (fun _ ↦ loewnerB v) (fun _ ↦ loewnerC w) s

/-- Definitional expansion of `loewnerTransfer`. -/
theorem loewnerTransfer_def [Fintype q] [DecidableEq q] (μ κ : q → 𝕜)
    (l : q → p → 𝕜) (v r_dir : q → m → 𝕜) (w : q → p → 𝕜) (s : 𝕜) :
    loewnerTransfer μ κ l v r_dir w s =
      structuredTransfer (fun z ↦ z • loewnerE μ κ l v r_dir w - loewnerA μ κ l v r_dir w)
        (fun _ ↦ loewnerB v) (fun _ ↦ loewnerC w) s := (rfl)

/-- Entrywise formula for `loewnerTransfer`. -/
@[simp, grind =]
theorem loewnerTransfer_apply [Fintype q] [DecidableEq q] (μ κ : q → 𝕜)
    (l : q → p → 𝕜) (v r_dir : q → m → 𝕜) (w : q → p → 𝕜) (s : 𝕜) (a : p) (b : m) :
    loewnerTransfer μ κ l v r_dir w s a b =
      (loewnerC w * (s • loewnerE μ κ l v r_dir w - loewnerA μ κ l v r_dir w)⁻¹ *
        loewnerB v) a b := by rw [loewnerTransfer_def, structuredTransfer_def]

/-- Equivalence between `loewnerTransfer` and `pencilTransfer (-L) (-L_σ) V_L W_L`. -/
theorem loewnerTransfer_eq_pencilTransfer [Fintype q] [DecidableEq q] (μ κ : q → 𝕜)
    (l : q → p → 𝕜) (v r_dir : q → m → 𝕜) (w : q → p → 𝕜) (s : 𝕜) :
    loewnerTransfer μ κ l v r_dir w s =
      pencilTransfer (-tangentialLoewner μ κ l v r_dir w)
        (-tangentialShiftedLoewner μ κ l v r_dir w) (loewnerInput v) (loewnerOutput w) s := by
  rw [loewnerTransfer_def, structuredTransfer_pencil, loewnerE_def, loewnerA_def,
    loewnerB_def, loewnerC_def]

/-- Explicit barycentric-pencil form `H_L(s) = W_L (L_σ - s L)⁻¹ V_L`. -/
theorem loewnerTransfer_eq_loewnerOutput_mul [Fintype q] [DecidableEq q] (μ κ : q → 𝕜)
    (l : q → p → 𝕜) (v r_dir : q → m → 𝕜) (w : q → p → 𝕜) (s : 𝕜) :
    loewnerTransfer μ κ l v r_dir w s = loewnerOutput w *
      (tangentialShiftedLoewner μ κ l v r_dir w - s • tangentialLoewner μ κ l v r_dir w)⁻¹ *
      loewnerInput v := by
  rw [loewnerTransfer_eq_pencilTransfer, pencilTransfer_def, smul_neg, sub_neg_eq_add,
    neg_add_eq_sub]

/-- **Square right tangential Loewner interpolation**: with sampled data
`w i = loewnerRightData H κ r_dir i` and `v j = loewnerLeftData H μ l j`, at every regular
sampling node `κ i` disjoint from `μ`, `H_L (κ i) *ᵥ r_dir i = H (κ i) *ᵥ r_dir i`. -/
theorem loewnerTransfer_interp_right [Fintype q] [DecidableEq q]
    (H : 𝕜 → Matrix p m 𝕜) (μ κ : q → 𝕜) (l : q → p → 𝕜) (r_dir : q → m → 𝕜) {i : q}
    (hne : ∀ j, μ j ≠ κ i) (hunit : IsUnit (tangentialShiftedLoewner μ κ l
      (loewnerLeftData H μ l) r_dir (loewnerRightData H κ r_dir) - κ i • tangentialLoewner μ κ
      l (loewnerLeftData H μ l) r_dir (loewnerRightData H κ r_dir))) :
    loewnerTransfer μ κ l (loewnerLeftData H μ l) r_dir (loewnerRightData H κ r_dir) (κ i) *ᵥ
      r_dir i = H (κ i) *ᵥ r_dir i := by
  rw [loewnerTransfer_eq_pencilTransfer, pencilTransfer_tangentialLoewner_right μ κ l
    (loewnerLeftData H μ l) r_dir (loewnerRightData H κ r_dir) hne hunit, loewnerRightData_def]

/-- **Square left tangential Loewner interpolation**: with sampled data
`w i = loewnerRightData H κ r_dir i` and `v j = loewnerLeftData H μ l j`, at every regular
sampling node `μ j` disjoint from `κ`, `star (l j) ᵥ* H_L (μ j) = star (l j) ᵥ* H (μ j)`. -/
theorem loewnerTransfer_interp_left [Fintype q] [DecidableEq q]
    (H : 𝕜 → Matrix p m 𝕜) (μ κ : q → 𝕜) (l : q → p → 𝕜) (r_dir : q → m → 𝕜) {j : q}
    (hne : ∀ i, μ j ≠ κ i) (hunit : IsUnit (tangentialShiftedLoewner μ κ l
      (loewnerLeftData H μ l) r_dir (loewnerRightData H κ r_dir) - μ j • tangentialLoewner μ κ
      l (loewnerLeftData H μ l) r_dir (loewnerRightData H κ r_dir))) :
    star (l j) ᵥ* loewnerTransfer μ κ l (loewnerLeftData H μ l) r_dir
      (loewnerRightData H κ r_dir) (μ j) = star (l j) ᵥ* H (μ j) := by
  rw [loewnerTransfer_eq_pencilTransfer, pencilTransfer_tangentialLoewner_left μ κ l
    (loewnerLeftData H μ l) r_dir (loewnerRightData H κ r_dir) hne hunit, star_loewnerLeftData]

end RealizationDefs

end SampledLoewner

/-! ### 2. Minimal Order, SVD Rank Truncation, and `Fin 3 → Fin 2` Witness (Section 2.2) -/

section SVDTruncation

section BlockRange

/-- Conjugate transpose of a row-stacked matrix `[A; B]` equals `[Aᴴ Bᴴ]`. -/
theorem conjTranspose_fromRows {m n₁ n₂ R : Type*} [Star R]
    (A : Matrix n₁ m R) (B : Matrix n₂ m R) :
    (fromRows A B)ᴴ = fromCols Aᴴ Bᴴ := by ext j i; cases i <;> simp

/-- Conjugate transpose of a column-stacked matrix `[A B]` equals `[Aᴴ; Bᴴ]`. -/
theorem conjTranspose_fromCols {m n₁ n₂ R : Type*} [Star R]
    (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    (fromCols A B)ᴴ = fromRows Aᴴ Bᴴ := by ext i j; cases i <;> simp

variable {m n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [CommSemiring R]

/-- The column space of `[A B]` (`Matrix.fromCols A B`) equals the supremum of the column
spaces of `A` and `B`. -/
theorem range_fromCols_mulVecLin (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    LinearMap.range (fromCols A B).mulVecLin =
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    rw [show (fromCols A B).mulVecLin v = (fromCols A B) *ᵥ v from rfl, Matrix.fromCols_mulVec]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v ∘ Sum.inl, rfl⟩)
      (Submodule.mem_sup_right ⟨v ∘ Sum.inr, rfl⟩)
  · rintro _ ⟨u, rfl⟩; refine ⟨Sum.elim u 0, ?_⟩
    rw [show (fromCols A B).mulVecLin (Sum.elim u 0) = fromCols A B *ᵥ Sum.elim u 0 from rfl,
      Matrix.fromCols_mulVec, show Sum.elim u (0 : n₂ → R) ∘ Sum.inl = u from rfl,
      show Sum.elim u (0 : n₂ → R) ∘ Sum.inr = 0 from rfl, mulVec_zero, add_zero]; rfl
  · rintro _ ⟨u, rfl⟩; refine ⟨Sum.elim 0 u, ?_⟩
    rw [show (fromCols A B).mulVecLin (Sum.elim 0 u) = fromCols A B *ᵥ Sum.elim 0 u from rfl,
      Matrix.fromCols_mulVec, show Sum.elim (0 : n₁ → R) u ∘ Sum.inl = 0 from rfl,
      show Sum.elim (0 : n₁ → R) u ∘ Sum.inr = u from rfl, mulVec_zero, zero_add]; rfl

/-- The column space of `[A; B]ᴴ = [Aᴴ Bᴴ]` equals the supremum of the column spaces of
`Aᴴ` and `Bᴴ`. -/
theorem range_conjTranspose_fromRows_mulVecLin [Star R] (A : Matrix n₁ m R) (B : Matrix n₂ m R) :
    LinearMap.range (fromRows A B)ᴴ.mulVecLin =
      LinearMap.range Aᴴ.mulVecLin ⊔ LinearMap.range Bᴴ.mulVecLin := by
  rw [conjTranspose_fromRows, range_fromCols_mulVecLin]

end BlockRange

section TruncationTheorems

variable {qL qR r m p F : Type*} [Fintype qL] [Fintype qR] [Fintype r]
  [Fintype m] [Fintype p] [DecidableEq r] [Field F] [StarRing F]

/-- When unitary columns `W` span the column space of `[L L_σ]`, the minimal Loewner order
`n_L := (fromCols L Ls).rank` equals `Fintype.card r`. -/
theorem loewner_svd_truncation_rank (μ : qL → F) (κ : qR → F) (l : qL → p → F)
    (v : qL → m → F) (r_dir : qR → m → F) (w : qR → p → F) (W : Matrix qL r F)
    (hW : W.IsUnitaryCols) (hW_eq : LinearMap.range (fromCols (tangentialLoewner μ κ l v r_dir w)
      (tangentialShiftedLoewner μ κ l v r_dir w)).mulVecLin = LinearMap.range W.mulVecLin) :
    (fromCols (tangentialLoewner μ κ l v r_dir w)
      (tangentialShiftedLoewner μ κ l v r_dir w)).rank = Fintype.card r := by
  rw [Matrix.rank, hW_eq, ← Matrix.rank]; exact hW.rank_eq_card

/-- **Bitangential SVD / subspace rank truncation** of a Loewner realization: when `W` and `V`
have unitary columns capturing the column spaces of `[L L_σ]` and `[L; L_σ]ᴴ = [Lᴴ L_σᴴ]`,
together with `loewnerInput v` and `(loewnerOutput w)ᴴ`, the projected realization
`(Wᴴ * E_L * V, Wᴴ * A_L * V, Wᴴ * B_L, C_L * V)` preserves exact right and left tangential
interpolation at regular nodes. -/
theorem loewner_svd_truncation_interp
    (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F)
    (r_dir : qR → m → F) (w : qR → p → F) (W : Matrix qL r F) (V : Matrix qR r F)
    (hW : W.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (hW_range : LinearMap.range (fromCols (tangentialLoewner μ κ l v r_dir w)
        (tangentialShiftedLoewner μ κ l v r_dir w)).mulVecLin ≤ LinearMap.range W.mulVecLin)
    (hWIn : LinearMap.range (loewnerInput v).mulVecLin ≤ LinearMap.range W.mulVecLin)
    (hV_range : LinearMap.range (fromRows (tangentialLoewner μ κ l v r_dir w)
        (tangentialShiftedLoewner μ κ l v r_dir w))ᴴ.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hVOut : LinearMap.range (loewnerOutput w)ᴴ.mulVecLin ≤ LinearMap.range V.mulVecLin)
    {i : qR} {j : qL} (hneR : ∀ j', μ j' ≠ κ i) (hneL : ∀ i', μ j ≠ κ i')
    (hunitR : IsUnit (Wᴴ * (tangentialShiftedLoewner μ κ l v r_dir w -
      κ i • tangentialLoewner μ κ l v r_dir w) * V))
    (hunitL : IsUnit (Wᴴ * (tangentialShiftedLoewner μ κ l v r_dir w -
      μ j • tangentialLoewner μ κ l v r_dir w) * V)) :
    let E_r := Wᴴ * loewnerE μ κ l v r_dir w * V
    let A_r := Wᴴ * loewnerA μ κ l v r_dir w * V
    let B_r := Wᴴ * loewnerB v
    let C_r := loewnerC w * V
    pencilTransfer E_r A_r B_r C_r (κ i) *ᵥ r_dir i = w i ∧
      star (l j) ᵥ* pencilTransfer E_r A_r B_r C_r (μ j) = star (v j) := by
  rw [range_fromCols_mulVecLin, sup_le_iff] at hW_range
  rw [range_conjTranspose_fromRows_mulVecLin, sup_le_iff] at hV_range
  simpa only [loewnerE_def, loewnerA_def, loewnerB_def, loewnerC_def,
    Matrix.mul_neg, Matrix.neg_mul] using
    tangentialLoewner_svd_truncation_interp μ κ l v r_dir w W V hW hV
      hW_range.1 hW_range.2 hWIn hV_range.1 hV_range.2 hVOut hneR hneL hunitR hunitL

end TruncationTheorems

section FinThreeWitness

private lemma isUnit_diagonal_fin_two_loew {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (diagonal ![a, b]) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; exact (mul_ne_zero ha hb).isUnit

/-- **Concrete `Fin 3 → Fin 2` rank-2 SVD truncation witness**: for `H(s) = diag((s+1)⁻¹,
(s+2)⁻¹)` sampled at `μ = ![3, 2, 0]`, `κ = ![7, 5, 1]`, `l = r_dir = ![e₀, e₀, e₁]`, the
minimal order is `rank [L L_σ] = 2`, rank-2 truncation `(W, W)` interpolates at all 6 nodes, and
no rank-1 truncation `(W₁, V₁)` interpolates even at `{κ 0, κ 2}`. -/
theorem loewner_svd_truncation_witness_fin_three_to_two :
    let H : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ diagonal ![(s + 1)⁻¹, (s + 2)⁻¹]
    let e₀ : Fin 2 → ℂ := ![1, 0]
    let e₁ : Fin 2 → ℂ := ![0, 1]
    let μ : Fin 3 → ℂ := ![3, 2, 0]
    let κ : Fin 3 → ℂ := ![7, 5, 1]
    let dir : Fin 3 → Fin 2 → ℂ := ![e₀, e₀, e₁]
    let v := loewnerLeftData H μ dir
    let w := loewnerRightData H κ dir
    let L := tangentialLoewner μ κ dir v dir w
    let Ls := tangentialShiftedLoewner μ κ dir v dir w
    let W : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then (3 / 5 : ℂ) else if i = 1 then 4 / 5 else 0)
      else (if i = 2 then 1 else 0)
    (fromCols L Ls).rank = 2 ∧ W.IsUnitaryCols ∧
      (∀ i j : Fin 3,
        pencilTransfer (-(Wᴴ * L * W)) (-(Wᴴ * Ls * W))
            (Wᴴ * loewnerInput v) (loewnerOutput w * W) (κ i) *ᵥ dir i = w i ∧
          star (dir j) ᵥ* pencilTransfer (-(Wᴴ * L * W)) (-(Wᴴ * Ls * W))
            (Wᴴ * loewnerInput v) (loewnerOutput w * W) (μ j) = star (v j)) ∧
      (∀ W₁ V₁ : Matrix (Fin 3) (Fin 1) ℂ,
        ¬ (pencilTransfer (-(W₁ᴴ * L * V₁)) (-(W₁ᴴ * Ls * V₁))
              (W₁ᴴ * loewnerInput v) (loewnerOutput w * V₁) (κ 0) *ᵥ dir 0 = w 0 ∧
            pencilTransfer (-(W₁ᴴ * L * V₁)) (-(W₁ᴴ * Ls * V₁))
              (W₁ᴴ * loewnerInput v) (loewnerOutput w * V₁) (κ 2) *ᵥ dir 2 = w 2)) := by
  intro H e₀ e₁ μ κ dir v w L Ls W
  have hne : ∀ j i : Fin 3, μ j ≠ κ i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> norm_num [μ, κ]
  have hW_unitary : W.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext a b; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [W]; norm_num
  have hv0 : v 0 = ![1 / 4, 0] := by
    ext a; fin_cases a <;> simp [v, H, μ, dir, e₀, mulVec, dotProduct, map_ofNat]; norm_num
  have hv1 : v 1 = ![1 / 3, 0] := by
    ext a; fin_cases a <;> simp [v, H, μ, dir, e₀, mulVec, dotProduct, map_ofNat]; norm_num
  have hv2 : v 2 = ![0, 1 / 2] := by
    ext a; fin_cases a <;> simp [v, H, μ, dir, e₁, mulVec, dotProduct, map_ofNat]
  have hw0 : w 0 = ![1 / 8, 0] := by
    ext a; fin_cases a <;> simp [w, H, κ, dir, e₀, mulVec, dotProduct]; norm_num
  have hw1 : w 1 = ![1 / 6, 0] := by
    ext a; fin_cases a <;> simp [w, H, κ, dir, e₀, mulVec, dotProduct]; norm_num
  have hw2 : w 2 = ![0, 1 / 3] := by
    ext a; fin_cases a <;> simp [w, H, κ, dir, e₁, mulVec, dotProduct]; norm_num
  have hL_eq : L = Matrix.of fun j i : Fin 3 ↦
      if j = 0 ∧ i = 0 then -(1 / 32 : ℂ)
      else if (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) then -(1 / 24 : ℂ)
      else if j = 1 ∧ i = 1 then -(1 / 18 : ℂ) else if j = 2 ∧ i = 2 then -(1 / 6 : ℂ)
      else 0 := by
    ext j i; fin_cases j <;> fin_cases i <;>
      simp [L, tangentialLoewner_apply, hv0, hv1, hv2, hw0, hw1, hw2, μ, κ, dir, e₀, e₁,
        dotProduct, map_ofNat] <;> norm_num
  have hLs_eq : Ls = Matrix.of fun j i : Fin 3 ↦
      if j = 0 ∧ i = 0 then (1 / 32 : ℂ)
      else if (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) then (1 / 24 : ℂ)
      else if j = 1 ∧ i = 1 then (1 / 18 : ℂ) else if j = 2 ∧ i = 2 then (1 / 3 : ℂ)
      else 0 := by
    ext j i; fin_cases j <;> fin_cases i <;>
      simp [Ls, tangentialShiftedLoewner_apply, hv0, hv1, hv2, hw0, hw1, hw2, μ, κ, dir,
        e₀, e₁, dotProduct, map_ofNat] <;> norm_num
  have hWL : LinearMap.range L.mulVecLin ≤ LinearMap.range W.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨![-(5 / 96 : ℂ) * x 0 - (5 / 72 : ℂ) * x 1, -(1 / 6 : ℂ) * x 2], ?_⟩
    ext a; fin_cases a <;> simp [hL_eq, W, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hWLs : LinearMap.range Ls.mulVecLin ≤ LinearMap.range W.mulVecLin := by
    rintro _ ⟨x, rfl⟩; refine ⟨![(5 / 96 : ℂ) * x 0 + (5 / 72 : ℂ) * x 1, (1 / 3 : ℂ) * x 2], ?_⟩
    ext a; fin_cases a <;> simp [hLs_eq, W, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hW_le_L : LinearMap.range W.mulVecLin ≤ LinearMap.range L.mulVecLin := by
    rintro _ ⟨u, rfl⟩; refine ⟨![-(96 / 5 : ℂ) * u 0, 0, -6 * u 1], ?_⟩
    ext a; fin_cases a <;> simp [hL_eq, W, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hrank : (fromCols L Ls).rank = 2 := by
    have hrange : LinearMap.range (fromCols L Ls).mulVecLin = LinearMap.range W.mulVecLin := by
      rw [range_fromCols_mulVecLin]
      exact le_antisymm (sup_le hWL hWLs) (hW_le_L.trans le_sup_left)
    simpa using loewner_svd_truncation_rank μ κ dir v dir w W hW_unitary hrange
  have hLH_eq : Lᴴ = L := by ext a b; fin_cases a <;> fin_cases b <;> simp [hL_eq]
  have hLsH_eq : Lsᴴ = Ls := by ext a b; fin_cases a <;> fin_cases b <;> simp [hLs_eq]
  have hWIn : LinearMap.range (loewnerInput v).mulVecLin ≤ LinearMap.range W.mulVecLin := by
    rintro _ ⟨u, rfl⟩; refine ⟨![(5 / 12 : ℂ) * u 0, (1 / 2 : ℂ) * u 1], ?_⟩
    ext a; fin_cases a <;>
      simp [loewnerInput_apply, hv0, hv1, hv2, W, mulVec, dotProduct, map_ofNat] <;> ring
  have hVOut : LinearMap.range (loewnerOutput w)ᴴ.mulVecLin ≤ LinearMap.range W.mulVecLin := by
    rintro _ ⟨u, rfl⟩; refine ⟨![(5 / 24 : ℂ) * u 0, (1 / 3 : ℂ) * u 1], ?_⟩
    ext a; fin_cases a <;>
      simp [loewnerOutput_apply, hw0, hw1, hw2, W, mulVec, dotProduct, map_ofNat] <;> ring
  have hW_proj_pencil (s : ℂ) :
      Wᴴ * (Ls - s • L) * W = diagonal ![(25 / 288 : ℂ) * (1 + s), (2 + s) / 6] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [hL_eq, hLs_eq, W, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;> ring
  have hunit_of_ne (s : ℂ) (hs1 : s ≠ -1) (hs2 : s ≠ -2) : IsUnit (Wᴴ * (Ls - s • L) * W) :=
    (hW_proj_pencil s) ▸ isUnit_diagonal_fin_two_loew
      (mul_ne_zero (by norm_num) (fun h ↦ hs1 (eq_neg_of_add_eq_zero_right h)))
      (div_ne_zero (fun h ↦ hs2 (by linear_combination h)) (by norm_num))
  have hunit_κ (i : Fin 3) : IsUnit (Wᴴ * (Ls - κ i • L) * W) := by
    fin_cases i <;> exact hunit_of_ne _ (by norm_num [κ]) (by norm_num [κ])
  have hunit_μ (j : Fin 3) : IsUnit (Wᴴ * (Ls - μ j • L) * W) := by
    fin_cases j <;> exact hunit_of_ne _ (by norm_num [μ]) (by norm_num [μ])
  refine ⟨hrank, hW_unitary, fun i j ↦ tangentialLoewner_svd_truncation_interp μ κ dir v dir w W W
    hW_unitary hW_unitary hWL hWLs hWIn (by rw [hLH_eq]; exact hWL)
    (by rw [hLsH_eq]; exact hWLs) hVOut (fun j' ↦ hne j' i) (fun i' ↦ hne j i')
    (hunit_κ i) (hunit_μ j), fun W₁ V₁ ⟨h0, h2⟩ ↦ ?_⟩
  set C₁ := loewnerOutput w * V₁
  let y₀ : Fin 1 → ℂ := (κ 0 • (-(W₁ᴴ * L * V₁)) - (-(W₁ᴴ * Ls * V₁)))⁻¹ *ᵥ
    ((W₁ᴴ * loewnerInput v) *ᵥ dir 0)
  let y₂ : Fin 1 → ℂ := (κ 2 • (-(W₁ᴴ * L * V₁)) - (-(W₁ᴴ * Ls * V₁)))⁻¹ *ᵥ
    ((W₁ᴴ * loewnerInput v) *ᵥ dir 2)
  have h0_eq : C₁ *ᵥ y₀ = w 0 := by
    rw [pencilTransfer_def, ← mulVec_mulVec, ← mulVec_mulVec] at h0; exact h0
  have h2_eq : C₁ *ᵥ y₂ = w 2 := by
    rw [pencilTransfer_def, ← mulVec_mulVec, ← mulVec_mulVec] at h2; exact h2
  have h0_0 := congrFun h0_eq 0; have h0_1 := congrFun h0_eq 1; have h2_1 := congrFun h2_eq 1
  simp only [mulVec, dotProduct, Fin.sum_univ_one] at h0_0 h0_1 h2_1
  rw [show w 0 0 = 1 / 8 by simp [hw0]] at h0_0; rw [show w 0 1 = 0 by simp [hw0]] at h0_1
  rw [show w 2 1 = 1 / 3 by simp [hw2]] at h2_1
  have hy₀_ne : y₀ 0 ≠ 0 := fun hy0 ↦ by rw [hy0, mul_zero] at h0_0; norm_num at h0_0
  have hC₁_10 : C₁ 1 0 = 0 := (mul_eq_zero.1 h0_1).resolve_right hy₀_ne
  rw [hC₁_10, zero_mul] at h2_1; norm_num at h2_1

end FinThreeWitness

end SVDTruncation

/-! ### 3. Reflection Principle, Conjugate-Pair Realification, and Erratum 2 (Section 2.2) -/

section ConjugatePairsAndRealification

/-- A pair `(s, d)` indexed by `k × Fin 2` is closed under complex conjugation if every
partner `(i, 1)` is the entrywise conjugate `star` of `(i, 0)`. -/
def HasConjugatePairs {k n 𝕜 : Type*} [Star 𝕜]
    (s : k × Fin 2 → 𝕜) (d : k × Fin 2 → n → 𝕜) : Prop :=
  (∀ i : k, s (i, 1) = star (s (i, 0))) ∧ ∀ i : k, ∀ c : n, d (i, 1) c = star (d (i, 0) c)

/-- Characterization of `HasConjugatePairs`. -/
@[simp, grind =]
theorem hasConjugatePairs_iff {k n 𝕜 : Type*} [Star 𝕜]
    (s : k × Fin 2 → 𝕜) (d : k × Fin 2 → n → 𝕜) :
    HasConjugatePairs s d ↔
      (∀ i : k, s (i, 1) = star (s (i, 0))) ∧ ∀ i : k, ∀ c : n, d (i, 1) c = star (d (i, 0) c) :=
  Iff.rfl

/-- Under the reflection principle `H (star s) = (H s).map star`, right Loewner data extracted
from conjugate-paired `(κ, r_dir)` is closed under conjugation. -/
theorem loewnerRightData_conj_of_hasConjugatePairs {k m p : Type*} [Fintype m]
    (H : ℂ → Matrix p m ℂ) (hH : ∀ s : ℂ, H (star s) = (H s).map star)
    (κ : k × Fin 2 → ℂ) (r_dir : k × Fin 2 → m → ℂ)
    (hκr : HasConjugatePairs κ r_dir) (i : k) (a : p) :
    loewnerRightData H κ r_dir (i, 1) a = star (loewnerRightData H κ r_dir (i, 0) a) := by
  rw [loewnerRightData_def, loewnerRightData_def, hκr.1 i, hH]
  simp [mulVec, dotProduct, hκr.2]

/-- Under the reflection principle `H (star s) = (H s).map star`, left Loewner data extracted
from conjugate-paired `(μ, l)` is closed under conjugation. -/
theorem loewnerLeftData_conj_of_hasConjugatePairs {k m p : Type*} [Fintype p]
    (H : ℂ → Matrix p m ℂ) (hH : ∀ s : ℂ, H (star s) = (H s).map star)
    (μ : k × Fin 2 → ℂ) (l : k × Fin 2 → p → ℂ)
    (hμl : HasConjugatePairs μ l) (i : k) (c : m) :
    loewnerLeftData H μ l (i, 1) c = star (loewnerLeftData H μ l (i, 0) c) := by
  rw [loewnerLeftData_def, loewnerLeftData_def, hμl.1 i, hH]
  simp [mulVec, dotProduct, conjTranspose_apply, hμl.2]

/-- **Conjugate-pair Loewner realification with reflection principle**: given `H` satisfying
`H (star s) = (H s).map star` and conjugate-paired `(μ, l)`, `(κ, r_dir)` on `k × Fin 2`,
`(Jᴴ * E_L * J, Jᴴ * A_L * J, Jᴴ * B_L, C_L * J)` is entrywise real (`im = 0`), preserves
`loewnerTransfer` identically on `ℂ`, and preserves tangential interpolation at regular nodes. -/
theorem loewnerRealify_real_and_interp {k m p : Type*} [Fintype k] [Fintype m] [Fintype p]
    [DecidableEq k] (H : ℂ → Matrix p m ℂ) (hH : ∀ s : ℂ, H (star s) = (H s).map star)
    (μ κ : k × Fin 2 → ℂ) (l : k × Fin 2 → p → ℂ) (r_dir : k × Fin 2 → m → ℂ)
    (hμl : HasConjugatePairs μ l) (hκr : HasConjugatePairs κ r_dir) :
    let J := loewnerRealifyMatrix k
    let v := loewnerLeftData H μ l
    let w := loewnerRightData H κ r_dir
    let E_R := Jᴴ * loewnerE μ κ l v r_dir w * J
    let A_R := Jᴴ * loewnerA μ κ l v r_dir w * J
    let B_R := Jᴴ * loewnerB v
    let C_R := loewnerC w * J
    (∀ a b, (E_R a b).im = 0) ∧ (∀ a b, (A_R a b).im = 0) ∧
      (∀ a c, (B_R a c).im = 0) ∧ (∀ c b, (C_R c b).im = 0) ∧
      (∀ s : ℂ, pencilTransfer E_R A_R B_R C_R s = loewnerTransfer μ κ l v r_dir w s) ∧
      (∀ i : k × Fin 2, (∀ j, μ j ≠ κ i) →
        IsUnit (tangentialShiftedLoewner μ κ l v r_dir w -
          κ i • tangentialLoewner μ κ l v r_dir w) →
        pencilTransfer E_R A_R B_R C_R (κ i) *ᵥ r_dir i = H (κ i) *ᵥ r_dir i) ∧
      (∀ j : k × Fin 2, (∀ i, μ j ≠ κ i) →
        IsUnit (tangentialShiftedLoewner μ κ l v r_dir w -
          μ j • tangentialLoewner μ κ l v r_dir w) →
        star (l j) ᵥ* pencilTransfer E_R A_R B_R C_R (μ j) = star (l j) ᵥ* H (μ j)) := by
  intro J v w E_R A_R B_R C_R
  obtain ⟨hE, hA, hB, hC, htf⟩ := tangentialLoewner_realify_eq_map_ofReal μ κ l v r_dir w
    hμl.1 hκr.1 hμl.2 (loewnerLeftData_conj_of_hasConjugatePairs H hH μ l hμl)
    hκr.2 (loewnerRightData_conj_of_hasConjugatePairs H hH κ r_dir hκr)
  have htf' (s : ℂ) : pencilTransfer E_R A_R B_R C_R s = loewnerTransfer μ κ l v r_dir w s := by
    simp only [E_R, A_R, B_R, C_R, loewnerE_def, loewnerA_def, loewnerB_def, loewnerC_def,
      Matrix.mul_neg, Matrix.neg_mul]
    rw [htf s, loewnerTransfer_eq_pencilTransfer]
  exact ⟨by simpa only [E_R, loewnerE_def, Matrix.mul_neg, Matrix.neg_mul] using hE,
    by simpa only [A_R, loewnerA_def, Matrix.mul_neg, Matrix.neg_mul] using hA,
    by simpa only [B_R, loewnerB_def] using hB,
    by simpa only [C_R, loewnerC_def] using hC, htf',
    fun i hne hunit ↦ htf' (κ i) ▸ loewnerTransfer_interp_right H μ κ l r_dir hne hunit,
    fun j hne hunit ↦ htf' (μ j) ▸ loewnerTransfer_interp_left H μ κ l r_dir hne hunit⟩

/-- **Erratum 2 Disproof (`main.tex:753`)**: On a concrete `k = 1` (`Fin 1 × Fin 2`)
conjugate-paired sample set generated from a real `2 × 2` system (`m = p = Fin 1 × Fin 2`) with
regular Loewner pencil and reflection principle:
1. The corrected tuple `(-Jᴴ L J, -Jᴴ L_σ J, Jᴴ V_L, W_L J)` is entrywise real (`im = 0`) and
   preserves `H_L(s)` everywhere on `ℂ`.
2. The literal displayed tuple `(-Jᴴ L J, -Jᴴ L_σ J, Jᴴ W_L, V_L J)` fails entrywise realness on
   both `Jᴴ W_L` and `V_L J`, AND fails transfer-function invariance at `s = 0` under both
   `(E, A, B, C)` and `(E, A, C, B)` interpretations. -/
theorem erratum_loewnerRealify_swapped_VW_disproof :
    let E₀ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ := 1
    let A₀ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
      diagonal (fun idx : Fin 1 × Fin 2 ↦ if idx.2 = 0 then (-1 : ℂ) else -2)
    let H : ℂ → Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ := fun s ↦ pencilTransfer E₀ A₀ 1 1 s
    let μ : Fin 1 × Fin 2 → ℂ := fun idx ↦ if idx.2 = 0 then Complex.I else -Complex.I
    let κ : Fin 1 × Fin 2 → ℂ := fun idx ↦ if idx.2 = 0 then 1 + Complex.I else 1 - Complex.I
    let dir : Fin 1 × Fin 2 → Fin 1 × Fin 2 → ℂ := fun idx c ↦
      if c.2 = 0 then 1 else if idx.2 = 0 then Complex.I else -Complex.I
    let v := loewnerLeftData H μ dir
    let w := loewnerRightData H κ dir
    let L := tangentialLoewner μ κ dir v dir w
    let Ls := tangentialShiftedLoewner μ κ dir v dir w
    let V_L := loewnerInput v
    let W_L := loewnerOutput w
    let J := loewnerRealifyMatrix (Fin 1)
    (∀ s : ℂ, H (star s) = (H s).map star) ∧ (∀ j i, μ j ≠ κ i) ∧
      IsUnit (Ls - (0 : ℂ) • L) ∧
      ((∀ a b, ((-Jᴴ * L * J) a b).im = 0) ∧ (∀ a b, ((-Jᴴ * Ls * J) a b).im = 0) ∧
        (∀ a c, ((Jᴴ * V_L) a c).im = 0) ∧ (∀ c b, ((W_L * J) c b).im = 0) ∧
        ∀ s : ℂ, pencilTransfer (-(Jᴴ * L * J)) (-(Jᴴ * Ls * J)) (Jᴴ * V_L) (W_L * J) s =
          loewnerTransfer μ κ dir v dir w s) ∧
      (∃ a c, ((Jᴴ * W_L) a c).im ≠ 0) ∧ (∃ c b, ((V_L * J) c b).im ≠ 0) ∧
      pencilTransfer (-(Jᴴ * L * J)) (-(Jᴴ * Ls * J)) (Jᴴ * W_L) (V_L * J) 0 ≠
        loewnerTransfer μ κ dir v dir w 0 ∧
      pencilTransfer (-(Jᴴ * L * J)) (-(Jᴴ * Ls * J)) (V_L * J) (Jᴴ * W_L) 0 ≠
        loewnerTransfer μ κ dir v dir w 0 := by
  intro E₀ A₀ H μ κ dir v w L Ls V_L W_L J
  have hE₀_map : E₀.map star = E₀ := by ext a b; simp [E₀, Matrix.one_apply, apply_ite]
  have hA₀_map : A₀.map star = A₀ := by
    ext ⟨x, a⟩ ⟨y, b⟩; fin_cases x; fin_cases y
    fin_cases a <;> fin_cases b <;> simp [A₀, map_ofNat]
  have hH_refl : ∀ s : ℂ, H (star s) = (H s).map star :=
    fun s ↦ pencilTransfer_map_star_of_real E₀ A₀ 1 1 hE₀_map hA₀_map hE₀_map hE₀_map s
  have hne : ∀ j i : Fin 1 × Fin 2, μ j ≠ κ i := by
    rintro ⟨j₀, j₁⟩ ⟨i₀, i₁⟩
    fin_cases j₀; fin_cases i₀; fin_cases j₁ <;> fin_cases i₁ <;> simp [μ, κ, Complex.ext_iff]
  have hμ_conj : HasConjugatePairs μ dir :=
    ⟨fun i ↦ by fin_cases i; simp [μ], fun i ⟨_, c⟩ ↦ by fin_cases i; fin_cases c <;> simp [dir]⟩
  have hκ_conj : HasConjugatePairs κ dir :=
    ⟨fun i ↦ by fin_cases i; simp [κ, sub_eq_add_neg],
      fun i ⟨_, c⟩ ↦ by fin_cases i; fin_cases c <;> simp [dir]⟩
  have hH_inv (s : ℂ) (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0) :
      H s = diagonal (fun idx : Fin 1 × Fin 2 ↦ if idx.2 = 0 then (s + 1)⁻¹ else (s + 2)⁻¹) := by
    have hpen : s • E₀ - A₀ =
        diagonal (fun idx : Fin 1 × Fin 2 ↦ if idx.2 = 0 then s + 1 else s + 2) := by
      ext ⟨x, a⟩ ⟨y, b⟩; fin_cases x; fin_cases y
      fin_cases a <;> fin_cases b <;> simp [E₀, A₀]
    have hinv : (s • E₀ - A₀)⁻¹ =
        diagonal (fun idx : Fin 1 × Fin 2 ↦ if idx.2 = 0 then (s + 1)⁻¹ else (s + 2)⁻¹) := by
      rw [hpen]; refine Matrix.inv_eq_right_inv ?_
      ext ⟨x, a⟩ ⟨y, b⟩; fin_cases x; fin_cases y; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fintype.sum_prod_type] <;> simp [hs1, hs2]
    rw [show H s = (s • E₀ - A₀)⁻¹ by simp [H, pencilTransfer_def], hinv]
  have hH_I := hH_inv Complex.I (by simp [Complex.ext_iff]) (by simp [Complex.ext_iff])
  have hH_1pI := hH_inv (1 + Complex.I) (by simp [Complex.ext_iff]) (by simp [Complex.ext_iff])
  have hv_eq : v (0, 0) = (H Complex.I)ᴴ *ᵥ dir (0, 0) := by simp [v, loewnerLeftData_def, μ]
  have hw_eq : w (0, 0) = H (1 + Complex.I) *ᵥ dir (0, 0) := by
    simp [w, loewnerRightData_def, κ]
  have hv₀₀ : v (0, 0) (0, 0) = (1 + Complex.I) / 2 := by
    rw [hv_eq, hH_I]; apply Complex.ext <;> simp [mulVec, dotProduct, dir,
      Fintype.sum_prod_type, Complex.normSq_apply] <;> norm_num
  have hv₀₁ : v (0, 0) (0, 1) = (Complex.I * (2 + Complex.I)) / 5 := by
    rw [hv_eq, hH_I]; apply Complex.ext <;> simp [mulVec, dotProduct, dir,
      Fintype.sum_prod_type, Complex.normSq_apply, map_ofNat] <;> norm_num
  have hw₀₀ : w (0, 0) (0, 0) = (2 - Complex.I) / 5 := by
    rw [hw_eq, hH_1pI]; apply Complex.ext <;> simp [mulVec, dotProduct, dir,
      Fintype.sum_prod_type, Complex.normSq_apply] <;> norm_num
  have hw₀₁ : w (0, 0) (0, 1) = (Complex.I * (3 - Complex.I)) / 10 := by
    rw [hw_eq, hH_1pI]; apply Complex.ext <;> simp [mulVec, dotProduct, dir,
      Fintype.sum_prod_type, Complex.normSq_apply] <;> norm_num
  have hv1 := loewnerLeftData_conj_of_hasConjugatePairs H hH_refl μ dir hμ_conj 0
  have hw1 := loewnerRightData_conj_of_hasConjugatePairs H hH_refl κ dir hκ_conj 0
  have hv₁₀ : v (0, 1) (0, 0) = star (v (0, 0) (0, 0)) := hv1 (0, 0)
  have hv₁₁ : v (0, 1) (0, 1) = star (v (0, 0) (0, 1)) := hv1 (0, 1)
  have hw₁₀ : w (0, 1) (0, 0) = star (w (0, 0) (0, 0)) := hw1 (0, 0)
  have hw₁₁ : w (0, 1) (0, 1) = star (w (0, 0) (0, 1)) := hw1 (0, 1)
  have hLs_eq : Ls = Matrix.of fun a b : Fin 1 × Fin 2 ↦
      if a.2 = 0 ∧ b.2 = 0 then (3 / 10 : ℂ) - (1 / 2 : ℂ) * Complex.I
      else if a.2 = 0 ∧ b.2 = 1 then (1 / 50 : ℂ) - (3 / 50 : ℂ) * Complex.I
      else if a.2 = 1 ∧ b.2 = 0 then (1 / 50 : ℂ) + (3 / 50 : ℂ) * Complex.I
      else (3 / 10 : ℂ) + (1 / 2 : ℂ) * Complex.I := by
    ext ⟨x, a⟩ ⟨y, b⟩; fin_cases x; fin_cases y; fin_cases a <;> fin_cases b <;>
      (apply Complex.ext <;>
        simp [Ls, tangentialShiftedLoewner_apply, μ, κ, dir, dotProduct, Fintype.sum_prod_type,
          hv₀₀, hv₀₁, hw₀₀, hw₀₁, hv₁₀, hv₁₁, hw₁₀, hw₁₁, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, map_ofNat] <;> norm_num)
  let LsInv : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ := Matrix.of fun a b ↦
    if a.2 = 0 ∧ b.2 = 0 then (25 / 28 : ℂ) + (125 / 84 : ℂ) * Complex.I
    else if a.2 = 0 ∧ b.2 = 1 then -(5 / 84 : ℂ) + (5 / 28 : ℂ) * Complex.I
    else if a.2 = 1 ∧ b.2 = 0 then -(5 / 84 : ℂ) - (5 / 28 : ℂ) * Complex.I
    else (25 / 28 : ℂ) - (125 / 84 : ℂ) * Complex.I
  have hLs_mul : Ls * LsInv = 1 := by
    ext ⟨x, a⟩ ⟨y, b⟩; fin_cases x; fin_cases y; fin_cases a <;> fin_cases b <;>
      (apply Complex.ext <;> simp [hLs_eq, LsInv, Matrix.mul_apply, Fintype.sum_prod_type] <;>
        norm_num)
  have hLs_unit : IsUnit Ls := (isUnit_iff_exists_inv).2 ⟨LsInv, hLs_mul⟩
  have hLsInv_eq : Ls⁻¹ = LsInv := Matrix.inv_eq_right_inv hLs_mul
  obtain ⟨hE_im, hA_im, hB_im, hC_im, htf_real, _, _⟩ :=
    loewnerRealify_real_and_interp H hH_refl μ κ dir dir hμ_conj hκ_conj
  have hs2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
    (Complex.ofReal_inv (Real.sqrt 2)).symm
  have hsr : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    rw [hs2]; exact Complex.conj_ofReal _
  have hsi : star Complex.I = -Complex.I := Complex.conj_I
  have hJWL_im : ((Jᴴ * W_L) (0, 0) (0, 0)).im ≠ 0 := by
    have h : (Jᴴ * W_L) (0, 0) (0, 0) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((1 / 2 : ℂ) + (1 / 10 : ℂ) * Complex.I) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [J, W_L, conjTranspose_apply, loewnerRealifyMatrix_apply, ↓reduceIte,
        loewnerRealifyTwo_apply, loewnerOutput_apply, hw₀₀, hw₀₁, hs2, mul_one]
      apply Complex.ext <;> simp <;> ring
    rw [h]; intro him; simp [Complex.mul_im] at him
  have hVLJ_im : ((V_L * J) (0, 0) (0, 0)).im ≠ 0 := by
    have h : (V_L * J) (0, 0) (0, 0) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((3 / 10 : ℂ) - (9 / 10 : ℂ) * Complex.I) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [J, V_L, loewnerRealifyMatrix_apply, ↓reduceIte, loewnerRealifyTwo_apply,
        loewnerInput_apply, hv₀₀, hv₀₁, hs2, mul_one]
      apply Complex.ext <;> simp <;> ring
    rw [h]; intro him; simp [Complex.mul_im] at him
  have hHL0_00 : loewnerTransfer μ κ dir v dir w 0 (0, 0) (0, 0) = 1 := by
    rw [loewnerTransfer_eq_loewnerOutput_mul, show tangentialShiftedLoewner μ κ dir v dir w -
      (0 : ℂ) • tangentialLoewner μ κ dir v dir w = Ls by simp [Ls], hLsInv_eq]
    apply Complex.ext <;> simp [LsInv, Matrix.mul_apply, Fintype.sum_prod_type,
      hv₀₀, hw₀₀, hv₁₀, hw₁₀, map_ofNat] <;> norm_num
  have hJJH := loewnerRealifyMatrix_mul_conjTranspose_self (Fin 1)
  have hJHJ := loewnerRealifyMatrix_conjTranspose_mul_self (Fin 1)
  have hJLsJ_inv : ((0 : ℂ) • -(Jᴴ * L * J) - -(Jᴴ * Ls * J))⁻¹ = Jᴴ * Ls⁻¹ * J := by
    rw [zero_smul, zero_sub, neg_neg]; refine Matrix.inv_eq_right_inv ?_
    calc (Jᴴ * Ls * J) * (Jᴴ * Ls⁻¹ * J)
        = Jᴴ * (Ls * ((J * Jᴴ) * Ls⁻¹)) * J := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [show J * Jᴴ = 1 from hJJH, Matrix.one_mul, Matrix.mul_nonsing_inv Ls
          ((isUnit_iff_isUnit_det Ls).1 hLs_unit), Matrix.mul_one]; exact hJHJ
  have hswap1 : pencilTransfer (-(Jᴴ * L * J)) (-(Jᴴ * Ls * J)) (Jᴴ * W_L) (V_L * J) 0 ≠
      loewnerTransfer μ κ dir v dir w 0 := by
    intro heq; have h00 := congrFun (congrFun heq (0, 0)) (0, 0)
    rw [pencilTransfer_def, hJLsJ_inv, show (V_L * J) * (Jᴴ * Ls⁻¹ * J) * (Jᴴ * W_L) =
        V_L * (J * Jᴴ) * Ls⁻¹ * (J * Jᴴ) * W_L by simp only [Matrix.mul_assoc],
      show J * Jᴴ = 1 from hJJH, Matrix.mul_one, Matrix.mul_one, hLsInv_eq, hHL0_00] at h00
    have hre := congrArg Complex.re h00
    simp [V_L, W_L, LsInv, Matrix.mul_apply, Fintype.sum_prod_type, hv₀₀, hv₀₁, hw₀₀, hw₀₁,
      map_ofNat] at hre; norm_num at hre
  have hswap2 : pencilTransfer (-(Jᴴ * L * J)) (-(Jᴴ * Ls * J)) (V_L * J) (Jᴴ * W_L) 0 ≠
      loewnerTransfer μ κ dir v dir w 0 := by
    intro heq; have h00 := congrFun (congrFun heq (0, 0)) (0, 0)
    rw [pencilTransfer_def, hJLsJ_inv, hLsInv_eq, hHL0_00] at h00
    have hsqrt : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [inv_pow, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num)]
    have hJWJ00 : (Jᴴ * W_L * Jᴴ) (0, 0) (0, 0) = (2 : ℂ)⁻¹ * (w (0, 0) (0, 0) +
        w (0, 0) (0, 1) + Complex.I * (w (0, 1) (0, 0) + w (0, 1) (0, 1))) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, J,
        W_L, conjTranspose_apply, loewnerRealifyMatrix_apply, ↓reduceIte, loewnerRealifyTwo_apply,
        (by decide : (1 : Fin 2) ≠ 0), loewnerOutput_apply, hsr, hsi, star_neg, star_mul',
        mul_one]
      rw [← hsqrt]; ring
    have hJWJ01 : (Jᴴ * W_L * Jᴴ) (0, 0) (0, 1) = (2 : ℂ)⁻¹ * (w (0, 0) (0, 0) +
        w (0, 0) (0, 1) - Complex.I * (w (0, 1) (0, 0) + w (0, 1) (0, 1))) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, J,
        W_L, conjTranspose_apply, loewnerRealifyMatrix_apply, ↓reduceIte, loewnerRealifyTwo_apply,
        (by decide : (1 : Fin 2) ≠ 0), loewnerOutput_apply, hsr, hsi, star_mul', mul_one]
      rw [← hsqrt]; ring
    have hJVJ00 : (J * V_L * J) (0, 0) (0, 0) = (2 : ℂ)⁻¹ * (star (v (0, 0) (0, 0)) +
        star (v (0, 0) (0, 1)) - Complex.I * (star (v (0, 1) (0, 0)) +
        star (v (0, 1) (0, 1)))) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, J,
        V_L, loewnerRealifyMatrix_apply, ↓reduceIte, loewnerRealifyTwo_apply,
        (by decide : (1 : Fin 2) ≠ 0), loewnerInput_apply, mul_one]
      rw [← hsqrt]; ring
    have hJVJ10 : (J * V_L * J) (0, 1) (0, 0) = (2 : ℂ)⁻¹ * (star (v (0, 0) (0, 0)) +
        star (v (0, 0) (0, 1)) + Complex.I * (star (v (0, 1) (0, 0)) +
        star (v (0, 1) (0, 1)))) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, J,
        V_L, loewnerRealifyMatrix_apply, ↓reduceIte, loewnerRealifyTwo_apply,
        (by decide : (1 : Fin 2) ≠ 0), loewnerInput_apply, mul_one]
      rw [← hsqrt]; ring
    have hrow (b : Fin 2) : ((Jᴴ * W_L * Jᴴ) * LsInv) (0, 0) (0, b) = (Jᴴ * W_L * Jᴴ) (0, 0)
        (0, 0) * LsInv (0, 0) (0, b) + (Jᴴ * W_L * Jᴴ) (0, 0) (0, 1) * LsInv (0, 1) (0, b) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    rw [show ((Jᴴ * W_L) * (Jᴴ * LsInv * J) * (V_L * J)) (0, 0) (0, 0) =
        ((Jᴴ * W_L * Jᴴ) * LsInv * (J * V_L * J)) (0, 0) (0, 0) by simp only [Matrix.mul_assoc],
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, hrow 0, hrow 1,
      hJWJ00, hJWJ01, hJVJ00, hJVJ10] at h00
    have hre := congrArg Complex.re h00
    simp [LsInv, hv₀₀, hv₀₁, hw₀₀, hw₀₁, hv₁₀, hv₁₁, hw₁₀, hw₁₁] at hre; norm_num at hre
  exact ⟨hH_refl, hne, by simpa using hLs_unit,
    ⟨fun a b ↦ by simpa [loewnerE_def, Matrix.mul_neg, Matrix.neg_mul] using hE_im a b,
      fun a b ↦ by simpa [loewnerA_def, Matrix.mul_neg, Matrix.neg_mul] using hA_im a b,
      fun a c ↦ by simpa [loewnerB_def] using hB_im a c,
      fun c b ↦ by simpa [loewnerC_def] using hC_im c b,
      fun s ↦ by simpa [loewnerE_def, loewnerA_def, loewnerB_def, loewnerC_def, Matrix.mul_neg,
        Matrix.neg_mul] using htf_real s⟩,
    ⟨(0, 0), (0, 0), hJWL_im⟩, ⟨(0, 0), (0, 0), hVLJ_im⟩, hswap1, hswap2⟩

end ConjugatePairsAndRealification

/-! ### 4. TF-IRKA, Hermite Loewner Interpolation, $\mathcal{H}_2$-Optimality, and Erratum 3 -/

section TFIRKA

section TFIRKADefs

/-- TF-IRKA descriptor matrix `E_L` (`eqn:tfirka_E`) constructed from transfer function
samples `H (σ j)` and derivatives `deriv H (σ j)`. -/
noncomputable def tfirkaE {r m p : Type*} [Fintype m] [Fintype p] [DecidableEq r]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) : Matrix r r ℂ :=
  hermiteLoewnerE σ b c (fun j ↦ H (σ j)) (fun j ↦ deriv H (σ j))

/-- Definitional expansion of `tfirkaE`. -/
theorem tfirkaE_def {r m p : Type*} [Fintype m] [Fintype p] [DecidableEq r]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) :
    tfirkaE H σ b c = hermiteLoewnerE σ b c (fun j ↦ H (σ j)) (fun j ↦ deriv H (σ j)) := (rfl)

/-- Entrywise evaluation of `tfirkaE`. -/
@[simp, grind =]
theorem tfirkaE_apply {r m p : Type*} [Fintype m] [Fintype p] [DecidableEq r]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) (i j : r) :
    tfirkaE H σ b c i j =
      if i = j then -(star (c i) ⬝ᵥ (deriv H (σ i) *ᵥ b i))
      else -(star (c i) ⬝ᵥ ((H (σ i) - H (σ j)) *ᵥ b j)) / (σ i - σ j) := by
  rw [tfirkaE_def, hermiteLoewnerE_apply]

/-- TF-IRKA state matrix `A_L` (`eqn:tfirka_A`) constructed from `H (σ j)` and
`deriv H (σ j)`. -/
noncomputable def tfirkaA {r m p : Type*} [Fintype m] [Fintype p] [DecidableEq r]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) : Matrix r r ℂ :=
  hermiteLoewnerA σ b c (fun j ↦ H (σ j)) (fun j ↦ deriv H (σ j))

/-- Definitional expansion of `tfirkaA`. -/
theorem tfirkaA_def {r m p : Type*} [Fintype m] [Fintype p] [DecidableEq r]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) :
    tfirkaA H σ b c = hermiteLoewnerA σ b c (fun j ↦ H (σ j)) (fun j ↦ deriv H (σ j)) := (rfl)

/-- Entrywise evaluation of `tfirkaA`. -/
@[simp, grind =]
theorem tfirkaA_apply {r m p : Type*} [Fintype m] [Fintype p] [DecidableEq r]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) (i j : r) :
    tfirkaA H σ b c i j = if i = j then -(σ i * (star (c i) ⬝ᵥ (deriv H (σ i) *ᵥ b i)) +
        star (c i) ⬝ᵥ (H (σ i) *ᵥ b i))
      else -(star (c i) ⬝ᵥ ((σ i • H (σ i) - σ j • H (σ j)) *ᵥ b j)) / (σ i - σ j) := by
  rw [tfirkaA_def, hermiteLoewnerA_apply]

/-- TF-IRKA input matrix `B_L` (`eqn:tfirka_BC`). -/
noncomputable def tfirkaB {r m p : Type*} [Fintype p] (H : ℂ → Matrix p m ℂ) (σ : r → ℂ)
    (c : r → p → ℂ) : Matrix r m ℂ :=
  hermiteLoewnerB c (fun j ↦ H (σ j))

/-- Definitional expansion of `tfirkaB`. -/
theorem tfirkaB_def {r m p : Type*} [Fintype p] (H : ℂ → Matrix p m ℂ) (σ : r → ℂ)
    (c : r → p → ℂ) : tfirkaB H σ c = hermiteLoewnerB c (fun j ↦ H (σ j)) := (rfl)

/-- Entrywise evaluation of `tfirkaB`. -/
@[simp, grind =]
theorem tfirkaB_apply {r m p : Type*} [Fintype p] (H : ℂ → Matrix p m ℂ) (σ : r → ℂ)
    (c : r → p → ℂ) (i : r) (k : m) :
    tfirkaB H σ c i k = (star (c i) ᵥ* H (σ i)) k := by rw [tfirkaB_def, hermiteLoewnerB_apply]

/-- TF-IRKA output matrix `C_L` (`eqn:tfirka_BC`). -/
noncomputable def tfirkaC {r m p : Type*} [Fintype m] (H : ℂ → Matrix p m ℂ) (σ : r → ℂ)
    (b : r → m → ℂ) : Matrix p r ℂ :=
  hermiteLoewnerC b (fun j ↦ H (σ j))

/-- Definitional expansion of `tfirkaC`. -/
theorem tfirkaC_def {r m p : Type*} [Fintype m] (H : ℂ → Matrix p m ℂ) (σ : r → ℂ)
    (b : r → m → ℂ) : tfirkaC H σ b = hermiteLoewnerC b (fun j ↦ H (σ j)) := (rfl)

/-- Entrywise evaluation of `tfirkaC`. -/
@[simp, grind =]
theorem tfirkaC_apply {r m p : Type*} [Fintype m] (H : ℂ → Matrix p m ℂ) (σ : r → ℂ)
    (b : r → m → ℂ) (k : p) (j : r) :
    tfirkaC H σ b k j = (H (σ j) *ᵥ b j) k := by rw [tfirkaC_def, hermiteLoewnerC_apply]

/-- Product-rule formula `(s H(s))'(σ) = H(σ) + σ H'(σ)` for complex differentiable `H`. -/
theorem deriv_smul_transfer {m p : Type*} [Finite m] [Finite p]
    (H : ℂ → Matrix p m ℂ) {s : ℂ} (hH : DifferentiableAt ℂ H s) :
    deriv (fun z : ℂ ↦ z • H z) s = H s + s • deriv H s := by
  classical
  have _ := Fintype.ofFinite m; have _ := Fintype.ofFinite p
  have hH' : DifferentiableAt ℂ H s := by simpa using! hH
  have hd := ((hasDerivAt_id' s).smul hH'.hasDerivAt).deriv
  rw [one_smul, add_comm] at hd; simpa using! hd

/-- Diagonal formula `(A_L)_{i,i} = -(c_iᴴ (s H(s))'(σ_i) b_i)` matching `eqn:tfirka_A` (`L856`)
whenever `H` is complex differentiable at `σ i`. -/
theorem tfirkaA_diag_eq_deriv_smul {r m p : Type*} [Fintype m] [Fintype p] [DecidableEq r]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) (i : r)
    (hH : DifferentiableAt ℂ H (σ i)) :
    tfirkaA H σ b c i i = -(star (c i) ⬝ᵥ (deriv (fun z : ℂ ↦ z • H z) (σ i) *ᵥ b i)) := by
  rw [tfirkaA_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_smul_transfer H hH,
    add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_comm]

/-- Transfer function of the TF-IRKA Hermite Loewner realization via `structuredTransfer`. -/
noncomputable def tfirkaTransfer {r m p : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    [Fintype p] (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ)
    (s : ℂ) : Matrix p m ℂ :=
  structuredTransfer (fun z ↦ z • tfirkaE H σ b c - tfirkaA H σ b c)
    (fun _ ↦ tfirkaB H σ c) (fun _ ↦ tfirkaC H σ b) s

/-- Definitional expansion of `tfirkaTransfer`. -/
theorem tfirkaTransfer_def {r m p : Type*} [Fintype r] [DecidableEq r] [Fintype m] [Fintype p]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) (s : ℂ) :
    tfirkaTransfer H σ b c s = structuredTransfer (fun z ↦ z • tfirkaE H σ b c -
      tfirkaA H σ b c) (fun _ ↦ tfirkaB H σ c) (fun _ ↦ tfirkaC H σ b) s := (rfl)

/-- Entrywise evaluation of `tfirkaTransfer`. -/
@[simp, grind =]
theorem tfirkaTransfer_apply {r m p : Type*} [Fintype r] [DecidableEq r] [Fintype m] [Fintype p]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) (s : ℂ) (a : p) (d : m) :
    tfirkaTransfer H σ b c s a d =
      (tfirkaC H σ b * (s • tfirkaE H σ b c - tfirkaA H σ b c)⁻¹ * tfirkaB H σ c) a d := by
  rw [tfirkaTransfer_def, structuredTransfer_def]

/-- Equivalence between `tfirkaTransfer` and `pencilTransfer` of `(tfirkaE, tfirkaA, tfirkaB,
tfirkaC)`. -/
theorem tfirkaTransfer_eq_pencilTransfer {r m p : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    [Fintype p] (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) (s : ℂ) :
    tfirkaTransfer H σ b c s =
      pencilTransfer (tfirkaE H σ b c) (tfirkaA H σ b c) (tfirkaB H σ c) (tfirkaC H σ b) s := by
  rw [tfirkaTransfer_def, structuredTransfer_pencil]

/-- **Bitangential Hermite interpolation (`L828-834`)**: for injective nodes `σ` with regular
pencils `σ j • E_L - A_L`, `tfirkaTransfer` matches right values `H (σ j) *ᵥ b j`, left values
`star (c j) ᵥ* H (σ j)`, and bitangential derivatives `star (c j) ⬝ᵥ (deriv H (σ j) *ᵥ b j)`. -/
theorem tfirka_hermite_interp {r m p : Type*} [Fintype r] [DecidableEq r] [Fintype m] [Fintype p]
    (H : ℂ → Matrix p m ℂ) {σ : r → ℂ} (hσ : Function.Injective σ) (b : r → m → ℂ)
    (c : r → p → ℂ) {j : r} (hunit : IsUnit (σ j • tfirkaE H σ b c - tfirkaA H σ b c)) :
    tfirkaTransfer H σ b c (σ j) *ᵥ b j = H (σ j) *ᵥ b j ∧
      star (c j) ᵥ* tfirkaTransfer H σ b c (σ j) = star (c j) ᵥ* H (σ j) ∧
      star (c j) ⬝ᵥ (deriv (tfirkaTransfer H σ b c) (σ j) *ᵥ b j) =
        star (c j) ⬝ᵥ (deriv H (σ j) *ᵥ b j) := by
  have hfun : tfirkaTransfer H σ b c = pencilTransfer (tfirkaE H σ b c) (tfirkaA H σ b c)
      (tfirkaB H σ c) (tfirkaC H σ b) := funext (tfirkaTransfer_eq_pencilTransfer H σ b c)
  rw [hfun]
  simp only [tfirkaE_def, tfirkaA_def, tfirkaB_def, tfirkaC_def] at hunit ⊢
  exact ⟨pencilTransfer_hermiteLoewner_right hσ b c _ _ hunit,
    pencilTransfer_hermiteLoewner_left hσ b c _ _ hunit,
    deriv_pencilTransfer_hermiteLoewner hσ b c _ _ hunit⟩

end TFIRKADefs

section UpdateAndEquivalence

/-- Mirror-reflected TF-IRKA parameter update (`σ_new j = -star (Λ j)`, `b_new j = Bᴴ *ᵥ Y.col j`,
`c_new j = C *ᵥ X.col j`), using the imaginary-axis mirror `-star (Λ j)` matching the text and
Figure 1 of `arXiv:2305.10806`. -/
def tfirkaUpdate {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) :
    (r → 𝕜) × (r → m → 𝕜) × (r → p → 𝕜) :=
  (fun j ↦ -star (Λ j), fun j ↦ Bᴴ *ᵥ Y.col j, fun j ↦ C *ᵥ X.col j)

/-- Definitional expansion of `tfirkaUpdate`. -/
theorem tfirkaUpdate_def {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) :
    tfirkaUpdate B C X Y Λ = (fun j ↦ -star (Λ j),
      fun j ↦ Bᴴ *ᵥ Y.col j, fun j ↦ C *ᵥ X.col j) := (rfl)

/-- Updated interpolation point from `tfirkaUpdate`. -/
@[simp, grind =]
theorem tfirkaUpdate_fst {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) (j : r) :
    (tfirkaUpdate B C X Y Λ).1 j = -star (Λ j) := (rfl)

/-- Updated right tangential direction entry from `tfirkaUpdate`. -/
@[simp, grind =]
theorem tfirkaUpdate_snd_fst {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) (j : r) (k : m) :
    (tfirkaUpdate B C X Y Λ).2.1 j k = (Bᴴ *ᵥ Y.col j) k := (rfl)

/-- Updated left tangential direction entry from `tfirkaUpdate`. -/
@[simp, grind =]
theorem tfirkaUpdate_snd_snd {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) (j : r) (k : p) :
    (tfirkaUpdate B C X Y Λ).2.2 j k = (C *ᵥ X.col j) k := (rfl)

/-- Row-vector form `star ((tfirkaUpdate ...).2.1 j) = star (Y.col j) ᵥ* B`, matching
`b_jᴴ = y_jᴴ B_L`. -/
theorem star_tfirkaUpdate_b {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) (j : r) :
    star ((tfirkaUpdate B C X Y Λ).2.1 j) = star (Y.col j) ᵥ* B := by
  ext k; simp [tfirkaUpdate_def, mulVec, vecMul, dotProduct, mul_comm]

/-- Literal update written in Algorithms 1–3 of `arXiv:2305.10806` (`σ_new j = -Λ j`,
`b_new j = Bᴴ *ᵥ Y.col j`, `c_new j = C *ᵥ X.col j`). -/
def tfirkaUpdateLiteral {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) :
    (r → 𝕜) × (r → m → 𝕜) × (r → p → 𝕜) :=
  (fun j ↦ -Λ j, fun j ↦ Bᴴ *ᵥ Y.col j, fun j ↦ C *ᵥ X.col j)

/-- Definitional expansion of `tfirkaUpdateLiteral`. -/
theorem tfirkaUpdateLiteral_def {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) :
    tfirkaUpdateLiteral B C X Y Λ = (fun j ↦ -Λ j,
      fun j ↦ Bᴴ *ᵥ Y.col j, fun j ↦ C *ᵥ X.col j) := (rfl)

/-- Updated interpolation point from `tfirkaUpdateLiteral`. -/
@[simp, grind =]
theorem tfirkaUpdateLiteral_fst {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) (j : r) :
    (tfirkaUpdateLiteral B C X Y Λ).1 j = -Λ j := (rfl)

/-- Updated right tangential direction entry from `tfirkaUpdateLiteral`. -/
@[simp, grind =]
theorem tfirkaUpdateLiteral_snd_fst {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) (j : r) (k : m) :
    (tfirkaUpdateLiteral B C X Y Λ).2.1 j k = (Bᴴ *ᵥ Y.col j) k := (rfl)

/-- Updated left tangential direction entry from `tfirkaUpdateLiteral`. -/
@[simp, grind =]
theorem tfirkaUpdateLiteral_snd_snd {r m p 𝕜 : Type*} [Fintype r] [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix r m 𝕜) (C : Matrix p r 𝕜) (X Y : Matrix r r 𝕜) (Λ : r → 𝕜) (j : r) (k : p) :
    (tfirkaUpdateLiteral B C X Y Λ).2.2 j k = (C *ᵥ X.col j) k := (rfl)

/-- **IRKA / TF-IRKA first-order equivalence (`L876-878`)**: when `H = pencilTransfer E A B C`
and `σ` is injective with `IsUnit (σ j • E - A)` for all `j`, the Petrov–Galerkin Krylov
projection `(Wᴴ * E * V, Wᴴ * A * V, Wᴴ * B, C * V)` coincides identically with the TF-IRKA
Hermite Loewner realization `(E_L, A_L, B_L, C_L)`. -/
theorem tfirka_eq_petrovGalerkin_firstOrder {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [DecidableEq r]
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ)
    {σ : r → ℂ} (hσ : Function.Injective σ) (b : r → m → ℂ) (c : r → p → ℂ)
    (hunit : ∀ j : r, IsUnit (σ j • E - A)) :
    let H := pencilTransfer E A B C
    let V : Matrix n r ℂ := of fun k j ↦ ((σ j • E - A)⁻¹ *ᵥ (B *ᵥ b j)) k
    let W : Matrix n r ℂ := of fun k i ↦ ((star (σ i) • Eᴴ - Aᴴ)⁻¹ *ᵥ (Cᴴ *ᵥ c i)) k
    Wᴴ * E * V = tfirkaE H σ b c ∧ Wᴴ * A * V = tfirkaA H σ b c ∧
      Wᴴ * B = tfirkaB H σ c ∧ C * V = tfirkaC H σ b := by
  intro H V W; classical
  have hder : (fun j ↦ -(C * (σ j • E - A)⁻¹ * E * (σ j • E - A)⁻¹ * B)) =
      fun j ↦ deriv H (σ j) := funext fun j ↦ by
    have hp : HasDerivAt H (-(C * (σ j • E - A)⁻¹ * E * (σ j • E - A)⁻¹ * B)) (σ j) := by
      simpa using! hasDerivAt_pencilTransfer_l2Op E A B C (hunit j)
    simpa using! hp.deriv.symm
  obtain ⟨hE, hA, hB, hC⟩ := petrovGalerkin_eq_hermiteLoewner E A B C hσ b c hunit
  rw [tfirkaE_def, tfirkaA_def, tfirkaB_def, tfirkaC_def, ← hder]; exact ⟨hE, hA, hB, hC⟩

/-- **Meier–Luenberger interpolatory $\mathcal{H}_2$-optimality conditions (`L873-875`)**: a
reduced descriptor realization `(E_r, A_r, B_r, C_r)` biorthogonally diagonalized by `(S, T, Λ)`
satisfies bitangential Hermite interpolation with `H` at the mirror poles `σ_j = -star (Λ j)`
along `b_j = B_rᴴ *ᵥ S.col j` and `c_j = C_r *ᵥ T.col j`. -/
def IsInterpolatoryH2Optimal {r m p : Type*} [Fintype r] [DecidableEq r] [Fintype m] [Fintype p]
    (H : ℂ → Matrix p m ℂ) (E_r A_r : Matrix r r ℂ) (B_r : Matrix r m ℂ) (C_r : Matrix p r ℂ)
    (S T : Matrix r r ℂ) (Λ : r → ℂ) : Prop :=
  IsBiorthogonalPencil E_r A_r S T Λ ∧ ∀ j : r,
    let σj := -star (Λ j); let bj := B_rᴴ *ᵥ S.col j; let cj := C_r *ᵥ T.col j
    pencilTransfer E_r A_r B_r C_r σj *ᵥ bj = H σj *ᵥ bj ∧
      star cj ᵥ* pencilTransfer E_r A_r B_r C_r σj = star cj ᵥ* H σj ∧
      star cj ⬝ᵥ (deriv (pencilTransfer E_r A_r B_r C_r) σj *ᵥ bj) =
        star cj ⬝ᵥ (deriv H σj *ᵥ bj)

/-- Definitional characterization of `IsInterpolatoryH2Optimal`. -/
@[simp, grind =]
theorem isInterpolatoryH2Optimal_iff {r m p : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    [Fintype p] (H : ℂ → Matrix p m ℂ) (E_r A_r : Matrix r r ℂ) (B_r : Matrix r m ℂ)
    (C_r : Matrix p r ℂ) (S T : Matrix r r ℂ) (Λ : r → ℂ) :
    IsInterpolatoryH2Optimal H E_r A_r B_r C_r S T Λ ↔
      IsBiorthogonalPencil E_r A_r S T Λ ∧ ∀ j : r,
        let σj := -star (Λ j); let bj := B_rᴴ *ᵥ S.col j; let cj := C_r *ᵥ T.col j
        pencilTransfer E_r A_r B_r C_r σj *ᵥ bj = H σj *ᵥ bj ∧
          star cj ᵥ* pencilTransfer E_r A_r B_r C_r σj = star cj ᵥ* H σj ∧
          star cj ⬝ᵥ (deriv (pencilTransfer E_r A_r B_r C_r) σj *ᵥ bj) =
            star cj ⬝ᵥ (deriv H σj *ᵥ bj) := Iff.rfl

/-- **Interpolatory $\mathcal{H}_2$-optimality of mirror-reflected TF-IRKA fixed points
(`L873-875`)**: any fixed point `(σ, b, c)` of `tfirkaUpdate` with injective nodes `σ`,
biorthogonal `(E_L, A_L, S, T, Λ)`, and mirror poles avoiding the spectrum
(`∀ j k, -star (Λ j) ≠ Λ k`) satisfies `IsInterpolatoryH2Optimal`. -/
theorem isInterpolatoryH2Optimal_of_tfirka_fixedPoint {r m p : Type*}
    [Fintype r] [DecidableEq r] [Fintype m] [Fintype p]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ)
    (S T : Matrix r r ℂ) (Λ : r → ℂ) (hσ : Function.Injective σ)
    (hbio : IsBiorthogonalPencil (tfirkaE H σ b c) (tfirkaA H σ b c) S T Λ)
    (hne : ∀ j k : r, -star (Λ j) ≠ Λ k)
    (hfix : tfirkaUpdate (tfirkaB H σ c) (tfirkaC H σ b) T S Λ = (σ, b, c)) :
    IsInterpolatoryH2Optimal H (tfirkaE H σ b c) (tfirkaA H σ b c)
      (tfirkaB H σ c) (tfirkaC H σ b) S T Λ := by
  refine ⟨hbio, fun j ↦ ?_⟩
  have hσj : -star (Λ j) = σ j := congrFun (congrArg Prod.fst hfix) j
  have hbj : (tfirkaB H σ c)ᴴ *ᵥ S.col j = b j := congrFun (congrArg (fun x ↦ x.2.1) hfix) j
  have hcj : tfirkaC H σ b *ᵥ T.col j = c j := congrFun (congrArg (fun x ↦ x.2.2) hfix) j
  obtain ⟨hr, hl, hd⟩ := tfirka_hermite_interp H hσ b c
    ((isUnit_pencil_iff_forall_ne hbio (σ j)).2 fun k ↦ hσj ▸ hne j k)
  have hfun : tfirkaTransfer H σ b c = pencilTransfer (tfirkaE H σ b c) (tfirkaA H σ b c)
      (tfirkaB H σ c) (tfirkaC H σ b) := funext (tfirkaTransfer_eq_pencilTransfer H σ b c)
  rw [hfun] at hr hl hd; dsimp only; rw [hσj, hbj, hcj]; exact ⟨hr, hl, hd⟩

/-- Hurwitz specialization of `isInterpolatoryH2Optimal_of_tfirka_fixedPoint`: when `(E_L, A_L)`
is Hurwitz, `-star (Λ j) ≠ Λ k` holds automatically since `(Λ k).re < 0 < (-star (Λ j)).re`. -/
theorem isInterpolatoryH2Optimal_of_tfirka_fixedPoint_of_isHurwitz {r m p : Type*}
    [Fintype r] [DecidableEq r] [Fintype m] [Fintype p]
    (H : ℂ → Matrix p m ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ)
    (S T : Matrix r r ℂ) (Λ : r → ℂ) (hσ : Function.Injective σ)
    (hbio : IsBiorthogonalPencil (tfirkaE H σ b c) (tfirkaA H σ b c) S T Λ)
    (hhur : IsHurwitzPencil (tfirkaE H σ b c) (tfirkaA H σ b c))
    (hfix : tfirkaUpdate (tfirkaB H σ c) (tfirkaC H σ b) T S Λ = (σ, b, c)) :
    IsInterpolatoryH2Optimal H (tfirkaE H σ b c) (tfirkaA H σ b c)
      (tfirkaB H σ c) (tfirkaC H σ b) S T Λ := by
  have hre : ∀ k : r, (Λ k).re < 0 := (isHurwitzPencil_iff_re_neg hbio).1 hhur
  refine isInterpolatoryH2Optimal_of_tfirka_fixedPoint H σ b c S T Λ hσ hbio
    (fun j k heq ↦ ?_) hfix
  have hre_eq := congrArg Complex.re heq
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre_eq
  linarith [hre j, hre k]

end UpdateAndEquivalence

section RealnessPreservation

private lemma im_zero_of_conj_pair_tfirka {k l : Type*} [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] (M : Matrix (k × Fin 2) (l × Fin 2) ℂ)
    (h11 : ∀ i j, M (i, 1) (j, 1) = star (M (i, 0) (j, 0)))
    (h10 : ∀ i j, M (i, 1) (j, 0) = star (M (i, 0) (j, 1)))
    (a : k × Fin 2) (b : l × Fin 2) :
    (((loewnerRealifyMatrix k)ᴴ * M * loewnerRealifyMatrix l) a b).im = 0 := by
  obtain ⟨i, ai⟩ := a; obtain ⟨j, bj⟩ := b
  have hentry : ∀ x y : Fin 2,
      ((loewnerRealifyMatrix k)ᴴ * M * loewnerRealifyMatrix l) (i, x) (j, y) =
        ∑ d : Fin 2, (∑ c : Fin 2, star (loewnerRealifyTwo c x) * M (i, c) (j, d)) *
          loewnerRealifyTwo d y := fun x y ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [loewnerRealifyMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      congr 1; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [conjTranspose_apply, loewnerRealifyMatrix_apply, ite_eq_left_iff.mpr (by simp)]
      · exact fun c _ hci ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [conjTranspose_apply, loewnerRealifyMatrix_apply, hci]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    · exact fun d _ hdj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [loewnerRealifyMatrix_apply, hdj]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num)]
  have hsr : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
  have hsi : star Complex.I = -Complex.I := Complex.conj_I
  rw [hentry ai bj]; revert ai bj
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [show ∑ d : Fin 2, (∑ c : Fin 2, star (loewnerRealifyTwo c 0) * M (i, c) (j, d)) *
        loewnerRealifyTwo d 0 = (2 : ℂ)⁻¹ * ((M (i, 0) (j, 0) + star (M (i, 0) (j, 0))) +
        (M (i, 0) (j, 1) + star (M (i, 0) (j, 1)))) by
      simp only [Fin.sum_univ_two, h10, h11, loewnerRealifyTwo_apply, ↓reduceIte, mul_one, hsr]
      rw [← hsq]; ring]
    simp [Complex.add_im]
  · rw [show ∑ d : Fin 2, (∑ c : Fin 2, star (loewnerRealifyTwo c 0) * M (i, c) (j, d)) *
        loewnerRealifyTwo d 1 = (2 : ℂ)⁻¹ * (-(Complex.I * (M (i, 0) (j, 0) -
        star (M (i, 0) (j, 0)))) + Complex.I * (M (i, 0) (j, 1) - star (M (i, 0) (j, 1)))) by
      simp only [Fin.sum_univ_two, h10, h11, loewnerRealifyTwo_apply, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0), mul_one, hsr]
      rw [← hsq]; ring]
    simp [Complex.sub_im]
  · rw [show ∑ d : Fin 2, (∑ c : Fin 2, star (loewnerRealifyTwo c 1) * M (i, c) (j, d)) *
        loewnerRealifyTwo d 0 = (2 : ℂ)⁻¹ * (Complex.I * (M (i, 0) (j, 0) -
        star (M (i, 0) (j, 0))) + Complex.I * (M (i, 0) (j, 1) - star (M (i, 0) (j, 1)))) by
      simp only [Fin.sum_univ_two, h10, h11, loewnerRealifyTwo_apply, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0), mul_one, star_neg, star_mul', hsr, hsi]
      rw [← hsq]; ring]
    simp [Complex.sub_im]
  · rw [show ∑ d : Fin 2, (∑ c : Fin 2, star (loewnerRealifyTwo c 1) * M (i, c) (j, d)) *
        loewnerRealifyTwo d 1 = (2 : ℂ)⁻¹ * ((M (i, 0) (j, 0) + star (M (i, 0) (j, 0))) -
        (M (i, 0) (j, 1) + star (M (i, 0) (j, 1)))) by
      simp only [Fin.sum_univ_two, h10, h11, loewnerRealifyTwo_apply, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0), star_neg, star_mul', hsr, hsi]
      ring_nf; rw [hsq, Complex.I_sq]; ring]
    simp [Complex.add_im]

private lemma im_zero_conjTranspose_realify_mul {k m : Type*} [Fintype k] [DecidableEq k]
    (B : Matrix (k × Fin 2) m ℂ) (hB : ∀ i x, B (i, 1) x = star (B (i, 0) x))
    (a : k × Fin 2) (x : m) : (((loewnerRealifyMatrix k)ᴴ * B) a x).im = 0 := by
  obtain ⟨i, ai⟩ := a
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [Fin.sum_univ_two, conjTranspose_apply, loewnerRealifyMatrix_apply, ↓reduceIte, hB]
    revert ai; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [show star (loewnerRealifyTwo 0 0) * B (i, 0) x + star (loewnerRealifyTwo 1 0) *
          star (B (i, 0) x) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (B (i, 0) x + star (B (i, 0) x)) by
        simp [loewnerRealifyTwo_apply, Complex.conj_ofReal]; ring, Complex.mul_im]
      simp [Complex.add_im]
    · rw [show star (loewnerRealifyTwo 0 1) * B (i, 0) x + star (loewnerRealifyTwo 1 1) *
          star (B (i, 0) x) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (Complex.I *
          (B (i, 0) x - star (B (i, 0) x))) by
        simp [loewnerRealifyTwo_apply, Complex.conj_ofReal]; ring, Complex.mul_im]
      simp [Complex.sub_im]
  · exact fun r' _ hr' ↦ by simp [conjTranspose_apply, loewnerRealifyMatrix_apply, hr']
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma im_zero_mul_realify {k p : Type*} [Fintype k] [DecidableEq k]
    (C : Matrix p (k × Fin 2) ℂ) (hC : ∀ y j, C y (j, 1) = star (C y (j, 0)))
    (y : p) (b : k × Fin 2) : ((C * loewnerRealifyMatrix k) y b).im = 0 := by
  obtain ⟨j, bj⟩ := b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [Fin.sum_univ_two, loewnerRealifyMatrix_apply, ↓reduceIte, hC]
    revert bj; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [show C y (j, 0) * loewnerRealifyTwo 0 0 + star (C y (j, 0)) * loewnerRealifyTwo 1 0 =
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (C y (j, 0) + star (C y (j, 0))) by
        simp [loewnerRealifyTwo_apply]; ring, Complex.mul_im]
      simp [Complex.add_im]
    · rw [show C y (j, 0) * loewnerRealifyTwo 0 1 + star (C y (j, 0)) * loewnerRealifyTwo 1 1 =
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (Complex.I * (star (C y (j, 0)) - C y (j, 0))) by
        simp [loewnerRealifyTwo_apply]; ring, Complex.mul_im]
      simp [Complex.sub_im]
  · exact fun r' _ hr' ↦ by simp [loewnerRealifyMatrix_apply, hr']
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Under the reflection principle `H (star z) = (H z).map star`, complex differentiability at `s`
implies complex differentiability at `star s` and `deriv H (star s) = (deriv H s).map star`. -/
theorem deriv_conj_of_reflection {m p : Type*} [Finite m] [Finite p]
    (H : ℂ → Matrix p m ℂ) (hH : ∀ z : ℂ, H (star z) = (H z).map star)
    {s : ℂ} (hdiff : DifferentiableAt ℂ H s) :
    DifferentiableAt ℂ H (star s) ∧ deriv H (star s) = (deriv H s).map star := by
  classical
  have _ := Fintype.ofFinite m; have _ := Fintype.ofFinite p
  have hdiff' : DifferentiableAt ℂ H s := by simpa using! hdiff
  let conjMap : Matrix p m ℂ →ₗ[ℝ] Matrix p m ℂ :=
    { toFun := fun M ↦ M.map star
      map_add' := fun A B ↦ by ext i j; simp
      map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul, Complex.conj_ofReal] }
  have htend_star : Filter.Tendsto (fun z : ℂ ↦ star z)
      (nhdsWithin (star s) {star s}ᶜ) (nhdsWithin s {s}ᶜ) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa [star_star] using (continuous_star.tendsto (star s)).mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin fun z hz hzs ↦
          hz (by simpa using congrArg star hzs)⟩
  have hslope_eq : slope H (star s) = fun z ↦ (slope H s (star z)).map star := funext fun z ↦ by
    ext i j; have hz : H z = (H (star z)).map star := by rw [← hH, star_star]
    simp only [slope_def_module, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, hz, hH s, star_sub, star_mul, star_inv₀, star_star]; ring
  have hderiv : HasDerivAt H ((deriv H s).map star) (star s) := by
    rw [hasDerivAt_iff_tendsto_slope, hslope_eq]
    exact (conjMap.continuous_of_finiteDimensional.tendsto (deriv H s)).comp
      ((hasDerivAt_iff_tendsto_slope.1 hdiff'.hasDerivAt).comp htend_star)
  exact ⟨by simpa using! hderiv.differentiableAt, by simpa using! hderiv.deriv⟩

/-- **Realness preservation in TF-IRKA (`L880-882`)**: for conjugate-paired `(σ, b, c)` on
`k × Fin 2` and `H` satisfying the reflection principle `H (star s) = (H s).map star` and
differentiable at `σ (i, 0)`, the transformed realization
`(Jᴴ * E_L * J, Jᴴ * A_L * J, Jᴴ * B_L, C_L * J)` has all imaginary parts `0` and preserves
`tfirkaTransfer H σ b c` everywhere on `ℂ`. -/
theorem tfirka_realify_real_and_transfer {k m p : Type*} [Fintype k] [Fintype m] [Fintype p]
    [DecidableEq k] (H : ℂ → Matrix p m ℂ) (hH : ∀ z : ℂ, H (star z) = (H z).map star)
    (σ : k × Fin 2 → ℂ) (b : k × Fin 2 → m → ℂ) (c : k × Fin 2 → p → ℂ)
    (hσb : HasConjugatePairs σ b) (hσc : HasConjugatePairs σ c)
    (hdiff : ∀ i : k, DifferentiableAt ℂ H (σ (i, 0))) :
    let J := loewnerRealifyMatrix k
    let E_L := tfirkaE H σ b c
    let A_L := tfirkaA H σ b c
    let B_L := tfirkaB H σ c
    let C_L := tfirkaC H σ b
    (∀ a d, ((Jᴴ * E_L * J) a d).im = 0) ∧ (∀ a d, ((Jᴴ * A_L * J) a d).im = 0) ∧
      (∀ a x, ((Jᴴ * B_L) a x).im = 0) ∧ (∀ y d, ((C_L * J) y d).im = 0) ∧
      ∀ s : ℂ, pencilTransfer (Jᴴ * E_L * J) (Jᴴ * A_L * J) (Jᴴ * B_L) (C_L * J) s =
        tfirkaTransfer H σ b c s := by
  intro J E_L A_L B_L C_L
  have hH_val (i : k) (a : p) (d : m) : H (star (σ (i, 0))) a d = star (H (σ (i, 0)) a d) := by
    rw [hH, Matrix.map_apply]
  have hH_der (i : k) (a : p) (d : m) :
      deriv H (star (σ (i, 0))) a d = star (deriv H (σ (i, 0)) a d) := by
    rw [(deriv_conj_of_reflection H hH (hdiff i)).2, Matrix.map_apply]
  have hE11 : ∀ i j, E_L (i, 1) (j, 1) = star (E_L (i, 0) (j, 0)) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [E_L, tfirkaE_apply, ↓reduceIte, dotProduct, mulVec, Pi.star_apply,
        hσb.1, hσb.2, hσc.2, hH_der, star_neg, star_sum, star_mul', star_star]
    · simp only [E_L, tfirkaE_apply,
        show (i, (1 : Fin 2)) ≠ (j, 1) from fun h ↦ hij (congrArg Prod.fst h),
        show (i, (0 : Fin 2)) ≠ (j, 0) from fun h ↦ hij (congrArg Prod.fst h), ↓reduceIte,
        dotProduct, mulVec, Matrix.sub_apply, Pi.star_apply, hσb.1, hσb.2, hσc.2, hH_val,
        star_div₀, star_neg, star_sub, star_sum, star_mul', star_star]
  have hE10 : ∀ i j, E_L (i, 1) (j, 0) = star (E_L (i, 0) (j, 1)) := fun i j ↦ by
    simp only [E_L, tfirkaE_apply,
      show (i, (1 : Fin 2)) ≠ (j, 0) from (fun h ↦ by cases congrArg Prod.snd h),
      show (i, (0 : Fin 2)) ≠ (j, 1) from (fun h ↦ by cases congrArg Prod.snd h), ↓reduceIte,
      dotProduct, mulVec, Matrix.sub_apply, Pi.star_apply, hσb.1, hσb.2, hσc.2, hH_val,
      star_div₀, star_neg, star_sub, star_sum, star_mul', star_star]
  have hA11 : ∀ i j, A_L (i, 1) (j, 1) = star (A_L (i, 0) (j, 0)) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [A_L, tfirkaA_apply, ↓reduceIte, dotProduct, mulVec, Pi.star_apply,
        hσb.1, hσb.2, hσc.2, hH_val, hH_der, star_neg, star_add, star_sum, star_mul', star_star]
    · simp only [A_L, tfirkaA_apply,
        show (i, (1 : Fin 2)) ≠ (j, 1) from fun h ↦ hij (congrArg Prod.fst h),
        show (i, (0 : Fin 2)) ≠ (j, 0) from fun h ↦ hij (congrArg Prod.fst h), ↓reduceIte,
        dotProduct, mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
        hσb.1, hσb.2, hσc.2, hH_val, star_div₀, star_neg, star_sub, star_sum, star_mul',
        star_star]
  have hA10 : ∀ i j, A_L (i, 1) (j, 0) = star (A_L (i, 0) (j, 1)) := fun i j ↦ by
    simp only [A_L, tfirkaA_apply,
      show (i, (1 : Fin 2)) ≠ (j, 0) from (fun h ↦ by cases congrArg Prod.snd h),
      show (i, (0 : Fin 2)) ≠ (j, 1) from (fun h ↦ by cases congrArg Prod.snd h), ↓reduceIte,
      dotProduct, mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
      hσb.1, hσb.2, hσc.2, hH_val, star_div₀, star_neg, star_sub, star_sum, star_mul', star_star]
  have hB1 : ∀ i x, B_L (i, 1) x = star (B_L (i, 0) x) := fun i x ↦ by
    simp only [B_L, tfirkaB_apply, vecMul, dotProduct, Pi.star_apply, hσc.1, hσc.2, hH_val,
      star_sum, star_mul', star_star]
  have hC1 : ∀ y j, C_L y (j, 1) = star (C_L y (j, 0)) := fun y j ↦ by
    simp only [C_L, tfirkaC_apply, mulVec, dotProduct, hσb.1, hσb.2, hH_val, star_sum, star_mul']
  refine ⟨im_zero_of_conj_pair_tfirka E_L hE11 hE10, im_zero_of_conj_pair_tfirka A_L hA11 hA10,
    im_zero_conjTranspose_realify_mul B_L hB1, im_zero_mul_realify C_L hC1, fun s ↦ ?_⟩
  rw [Matrix.pencilTransfer_loewnerRealifyMatrix E_L A_L B_L C_L s,
    tfirkaTransfer_eq_pencilTransfer]

end RealnessPreservation

section ErratumThree

/-- **Erratum 3 Disproof (`main.tex:792`, `961`, `1117`)**:
1. For any non-real complex eigenvalue `λ`, the literal update `-λ` written in Algorithms 1–3
   differs from the imaginary-axis mirror `-star λ` described in the prose and Figure 1.
2. On a concrete `2 × 2` real MIMO descriptor realization `(E_r, A_r, B_r, C_r)` with conjugate
   poles `Λ = ![-1 + I, -1 - I]` and complex biorthogonal tangential vectors `(b_j, c_j)`,
   together with a reflective rational transfer function `H`, the system `(E_r, A_r, B_r, C_r)`
   satisfies all bitangential Hermite interpolation conditions at the literal update
   `(σ_lit, b_lit, c_lit) := tfirkaUpdateLiteral B_r C_r T S Λ`, yet fails the mirror-image
   interpolation condition at `-star (Λ 0)` (hence `¬ IsInterpolatoryH2Optimal ...`) unless the
   tangential directions are conjugated (`star ∘ b_lit 0`, `star ∘ c_lit 0`) or the interpolation
   points are replaced by `-star (Λ j)`. -/
theorem erratum_mirror_update_neg_vs_neg_star :
    (∀ z : ℂ, z.im ≠ 0 → -z ≠ -star z) ∧
      ∃ (E_r A_r B_r C_r S T : Matrix (Fin 2) (Fin 2) ℂ) (Λ : Fin 2 → ℂ)
        (H : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, (E_r a b).im = 0 ∧ (A_r a b).im = 0 ∧ (B_r a b).im = 0 ∧ (C_r a b).im = 0) ∧
        Λ = ![-1 + Complex.I, -1 - Complex.I] ∧
        IsBiorthogonalPencil E_r A_r S T Λ ∧
        (∀ s : ℂ, H (star s) = (H s).map star) ∧
        (let upd := tfirkaUpdateLiteral B_r C_r T S Λ
        let σ_lit := upd.1
        let b_lit := upd.2.1
        let c_lit := upd.2.2
        σ_lit 0 ≠ -star (Λ 0) ∧
          (∀ j : Fin 2,
            pencilTransfer E_r A_r B_r C_r (σ_lit j) *ᵥ b_lit j = H (σ_lit j) *ᵥ b_lit j ∧
            star (c_lit j) ᵥ* pencilTransfer E_r A_r B_r C_r (σ_lit j) =
              star (c_lit j) ᵥ* H (σ_lit j) ∧
            star (c_lit j) ⬝ᵥ (deriv (pencilTransfer E_r A_r B_r C_r) (σ_lit j) *ᵥ b_lit j) =
              star (c_lit j) ⬝ᵥ (deriv H (σ_lit j) *ᵥ b_lit j)) ∧
          pencilTransfer E_r A_r B_r C_r (-star (Λ 0)) *ᵥ b_lit 0 ≠
            H (-star (Λ 0)) *ᵥ b_lit 0 ∧
          star (c_lit 0) ᵥ* pencilTransfer E_r A_r B_r C_r (-star (Λ 0)) ≠
            star (c_lit 0) ᵥ* H (-star (Λ 0)) ∧
          ¬ IsInterpolatoryH2Optimal H E_r A_r B_r C_r S T Λ ∧
          pencilTransfer E_r A_r B_r C_r (-star (Λ 0)) *ᵥ (star (b_lit 0)) =
            H (-star (Λ 0)) *ᵥ (star (b_lit 0)) ∧
          star (star (c_lit 0)) ᵥ* pencilTransfer E_r A_r B_r C_r (-star (Λ 0)) =
            star (star (c_lit 0)) ᵥ* H (-star (Λ 0))) := by
  refine ⟨fun z hz heq ↦ hz ?_, ?_⟩
  · have him := congrArg Complex.im heq
    simp only [Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg] at him; linarith
  let E_r : Matrix (Fin 2) (Fin 2) ℂ := 1
  let A_r : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (-1 : ℂ) else if i = 0 then 1 else -1
  let B_r : Matrix (Fin 2) (Fin 2) ℂ := 1
  let C_r : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Λ : Fin 2 → ℂ := ![-1 + Complex.I, -1 - Complex.I]
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then Complex.I else -Complex.I
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 then (1 / 2 : ℂ) else if j = 0 then Complex.I / 2 else -Complex.I / 2
  let b₀ : Fin 2 → ℂ := B_rᴴ *ᵥ S.col 0; let b₁ : Fin 2 → ℂ := B_rᴴ *ᵥ S.col 1
  let c₀ : Fin 2 → ℂ := C_r *ᵥ T.col 0; let c₁ : Fin 2 → ℂ := C_r *ᵥ T.col 1
  let H : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ pencilTransfer E_r A_r B_r C_r s +
    (s - (1 - Complex.I)) ^ 2 • vecMulVec c₀ (star b₀) +
    (s - (1 + Complex.I)) ^ 2 • vecMulVec c₁ (star b₁)
  have hbio : IsBiorthogonalPencil E_r A_r S T Λ := by
    rw [isBiorthogonalPencil_iff]; constructor
    · ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;>
        simp [S, E_r, T, Matrix.mul_apply, conjTranspose_apply, map_ofNat]) <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;>
        simp [S, A_r, T, Λ, Matrix.mul_apply, conjTranspose_apply, map_ofNat] <;> norm_num)
  have hE_map : E_r.map star = E_r := by ext a b; simp [E_r, Matrix.one_apply, apply_ite]
  have hA_map : A_r.map star = A_r := by ext a b; fin_cases a <;> fin_cases b <;> simp [A_r]
  have hHr (s : ℂ) :
      pencilTransfer E_r A_r B_r C_r (star s) = (pencilTransfer E_r A_r B_r C_r s).map star :=
    pencilTransfer_map_star_of_real E_r A_r B_r C_r hE_map hA_map hE_map hE_map s
  have hb01 : ∀ k, b₁ k = star (b₀ k) := fun k ↦ by
    fin_cases k <;> (apply Complex.ext <;> simp [b₀, b₁, B_r, S, Function.swap])
  have hc01 : ∀ k, c₁ k = star (c₀ k) := fun k ↦ by
    fin_cases k <;> simp [c₀, c₁, C_r, T, Function.swap]
  refine ⟨E_r, A_r, B_r, C_r, S, T, Λ, H, ?_, rfl, hbio, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [E_r, A_r, B_r, C_r]
  · intro s; ext i j
    have h0 := congrFun (congrFun (hHr s) i) j
    have hsi : star Complex.I = -Complex.I := Complex.conj_I
    simp only [H, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      Matrix.map_apply, h0, hb01, hc01, Pi.star_apply, star_add, star_mul', star_pow, star_sub,
      star_one, star_star, hsi, sub_neg_eq_add]
    ring
  have hunit_pos (z : ℂ) (hz : 0 < z.re) : IsUnit (z • E_r - A_r) := by
    rw [isUnit_pencil_iff_forall_ne hbio]; intro k heq
    have hre := congrArg Complex.re heq; fin_cases k <;> simp [Λ] at hre <;> linarith
  have hb01d : star b₁ ⬝ᵥ b₀ = 0 := by
    apply Complex.ext <;>
      simp [b₀, b₁, B_r, S, dotProduct, Fin.sum_univ_two, Function.swap, Complex.div_re,
        Complex.div_im, Complex.normSq_apply]
  have hb10d : star b₀ ⬝ᵥ b₁ = 0 := by
    apply Complex.ext <;>
      simp [b₀, b₁, B_r, S, dotProduct, Fin.sum_univ_two, Function.swap, Complex.div_re,
        Complex.div_im, Complex.normSq_apply]; norm_num
  have hc01d : star c₀ ⬝ᵥ c₁ = 0 := by
    apply Complex.ext <;>
      simp [c₀, c₁, C_r, T, dotProduct, Fin.sum_univ_two, Function.swap]
  have hc10d : star c₁ ⬝ᵥ c₀ = 0 := by
    apply Complex.ext <;>
      simp [c₀, c₁, C_r, T, dotProduct, Fin.sum_univ_two, Function.swap]
  have hb0n : star b₀ ⬝ᵥ b₀ = (1 / 2 : ℂ) := by
    apply Complex.ext <;>
      simp [b₀, B_r, S, dotProduct, Fin.sum_univ_two, Function.swap, Complex.div_re,
        Complex.div_im, Complex.normSq_apply]; norm_num
  have hc0n : star c₀ ⬝ᵥ c₀ = 2 := by
    apply Complex.ext <;>
      simp [c₀, C_r, T, dotProduct, Fin.sum_univ_two, Function.swap]; norm_num
  have hvmR {u c' v' : Fin 2 → ℂ} (hd : star v' ⬝ᵥ u = 0) : vecMulVec c' (star v') *ᵥ u = 0 := by
    ext i; simp only [mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum,
      Pi.zero_apply]; rw [← dotProduct, hd, mul_zero]
  have hvmL {u c' v' : Fin 2 → ℂ} (hd : star u ⬝ᵥ c' = 0) :
      star u ᵥ* vecMulVec c' (star v') = 0 := by
    ext j; simp only [vecMul, dotProduct, vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul,
      Pi.zero_apply]; rw [← dotProduct, hd, zero_mul]
  let upd := tfirkaUpdateLiteral B_r C_r T S Λ
  let σ_lit := upd.1; let b_lit := upd.2.1; let c_lit := upd.2.2
  have hσ0_ne : σ_lit 0 ≠ -star (Λ 0) := fun heq ↦ by
    have him := congrArg Complex.im heq; simp [σ_lit, upd, Λ] at him; norm_num at him
  have hH_deriv (s : ℂ) (hs : IsUnit (s • E_r - A_r)) : HasDerivAt H
      (deriv (pencilTransfer E_r A_r B_r C_r) s +
        (2 * (s - (1 - Complex.I))) • vecMulVec c₀ (star b₀) +
        (2 * (s - (1 + Complex.I))) • vecMulVec c₁ (star b₁)) s := by
    have hp := hasDerivAt_pencilTransfer_l2Op E_r A_r B_r C_r hs
    rw [← hp.deriv] at hp; refine (hp.add ?_).add ?_
    · simpa [mul_one, pow_one] using (((hasDerivAt_id s).sub_const (1 - Complex.I)).pow
        2).smul_const (vecMulVec c₀ (star b₀))
    · simpa [mul_one, pow_one] using (((hasDerivAt_id s).sub_const (1 + Complex.I)).pow
        2).smul_const (vecMulVec c₁ (star b₁))
  have hlit_interp : ∀ j : Fin 2,
      pencilTransfer E_r A_r B_r C_r (σ_lit j) *ᵥ b_lit j = H (σ_lit j) *ᵥ b_lit j ∧
        star (c_lit j) ᵥ* pencilTransfer E_r A_r B_r C_r (σ_lit j) =
          star (c_lit j) ᵥ* H (σ_lit j) ∧
        star (c_lit j) ⬝ᵥ (deriv (pencilTransfer E_r A_r B_r C_r) (σ_lit j) *ᵥ b_lit j) =
          star (c_lit j) ⬝ᵥ (deriv H (σ_lit j) *ᵥ b_lit j) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have hσ : σ_lit 0 = 1 - Complex.I := by simp [σ_lit, upd, Λ]; ring
      have hd := (hH_deriv (σ_lit 0) (hunit_pos _ (by rw [hσ]; simp))).deriv
      rw [hσ] at hd ⊢; rw [show b_lit 0 = b₀ from rfl, show c_lit 0 = c₀ from rfl]
      exact ⟨by simp [H, add_mulVec, smul_mulVec, hvmR hb01d],
        by simp [H, vecMul_add, vecMul_smul, hvmL hc01d],
        by simp [hd, add_mulVec, smul_mulVec, hvmR hb01d]⟩
    · have hσ : σ_lit 1 = 1 + Complex.I := by simp [σ_lit, upd, Λ]; ring
      have hd := (hH_deriv (σ_lit 1) (hunit_pos _ (by rw [hσ]; simp))).deriv
      rw [hσ] at hd ⊢; rw [show b_lit 1 = b₁ from rfl, show c_lit 1 = c₁ from rfl]
      exact ⟨by simp [H, add_mulVec, smul_mulVec, hvmR hb10d],
        by simp [H, vecMul_add, vecMul_smul, hvmL hc10d],
        by simp [hd, add_mulVec, smul_mulVec, hvmR hb10d]⟩
  have hmir : -star (Λ 0) = 1 + Complex.I := by simp [Λ]; ring
  have hcoeff : (1 + Complex.I - (1 - Complex.I)) ^ 2 = -4 := by ring_nf; simp [Complex.I_sq]
  have hfail_right : pencilTransfer E_r A_r B_r C_r (-star (Λ 0)) *ᵥ b_lit 0 ≠
      H (-star (Λ 0)) *ᵥ b_lit 0 := by
    rw [hmir, show b_lit 0 = b₀ from rfl]; intro heq
    have hdiff : ((1 + Complex.I - (1 - Complex.I)) ^ 2 • vecMulVec c₀ (star b₀)) *ᵥ b₀ = 0 := by
      simpa only [H, add_mulVec, sub_self, smul_mulVec, hvmR hb01d, smul_zero, add_zero,
        add_sub_cancel_left] using (congrArg (· - pencilTransfer E_r A_r B_r C_r
        (1 + Complex.I) *ᵥ b₀) heq).symm
    have hvec : vecMulVec c₀ (star b₀) *ᵥ b₀ = (1 / 2 : ℂ) • c₀ := by
      ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ x, c₀ i * star b₀ x * b₀ x = c₀ i * (star b₀ ⬝ᵥ b₀) by
          simp [dotProduct, Fin.sum_univ_two]; ring, hb0n, mul_comm]
    rw [smul_mulVec, hcoeff, hvec, smul_smul] at hdiff
    have hc₀_0 := congrFun hdiff 0; have hc00 : c₀ 0 = 1 := by simp [c₀, C_r, T]
    rw [Pi.smul_apply, smul_eq_mul, hc00, Pi.zero_apply] at hc₀_0; norm_num at hc₀_0
  have hfail_left : star (c_lit 0) ᵥ* pencilTransfer E_r A_r B_r C_r (-star (Λ 0)) ≠
      star (c_lit 0) ᵥ* H (-star (Λ 0)) := by
    rw [hmir, show c_lit 0 = c₀ from rfl]; intro heq
    have hdiff :
        star c₀ ᵥ* ((1 + Complex.I - (1 - Complex.I)) ^ 2 • vecMulVec c₀ (star b₀)) = 0 := by
      simpa only [H, vecMul_add, vecMul_smul, sub_self, hvmL hc01d, smul_zero, add_zero,
        add_sub_cancel_left] using (congrArg (· - star c₀ ᵥ* pencilTransfer E_r A_r B_r C_r
        (1 + Complex.I)) heq).symm
    have hvec : star c₀ ᵥ* vecMulVec c₀ (star b₀) = (2 : ℂ) • star b₀ := by
      ext j; simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ x, star c₀ x * (c₀ x * star b₀ j) = (star c₀ ⬝ᵥ c₀) * star b₀ j by
          simp [dotProduct, Fin.sum_univ_two]; ring, hc0n]
    rw [vecMul_smul, hcoeff, hvec, smul_smul] at hdiff
    have hb₀_0 := congrFun hdiff 0
    have hb00 : star (b₀ 0) = 1 / 2 := by
      apply Complex.ext <;> simp [b₀, B_r, S, Function.swap]
    rw [Pi.smul_apply, smul_eq_mul, Pi.star_apply, hb00, Pi.zero_apply] at hb₀_0
    norm_num at hb₀_0
  have hnot_opt : ¬ IsInterpolatoryH2Optimal H E_r A_r B_r C_r S T Λ :=
    fun hopt ↦ hfail_right (hopt.2 0).1
  have hσ1 : -star (Λ 0) = σ_lit 1 := by simp [σ_lit, upd, Λ]
  have hconj_right : pencilTransfer E_r A_r B_r C_r (-star (Λ 0)) *ᵥ star (b_lit 0) =
      H (-star (Λ 0)) *ᵥ star (b_lit 0) := by
    rw [show star (b_lit 0) = b_lit 1 from funext fun k ↦ (hb01 k).symm, hσ1]
    exact (hlit_interp 1).1
  have hconj_left : star (star (c_lit 0)) ᵥ* pencilTransfer E_r A_r B_r C_r (-star (Λ 0)) =
      star (star (c_lit 0)) ᵥ* H (-star (Λ 0)) := by
    rw [show star (c_lit 0) = c_lit 1 from funext fun k ↦ (hc01 k).symm, hσ1]
    exact (hlit_interp 1).2.1
  exact ⟨hσ0_ne, hlit_interp, hfail_right, hfail_left, hnot_opt, hconj_right, hconj_left⟩

end ErratumThree

end TFIRKA

end Papers.arxiv_2305_10806
