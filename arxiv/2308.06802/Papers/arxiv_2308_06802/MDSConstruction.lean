module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangliang Kong, "Locally Repairable
   Convertible Codes With Optimal Access Costs", arXiv:2308.06802,
   https://arxiv.org/abs/2308.06802, DOI: https://doi.org/10.1109/tit.2024.3435346. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06802.AccessBounds

import Mathlib.FieldTheory.Finite.Basic

/-!
# Algebraic Constructions of MDS Convertible Codes in the Merge Regime

This module formalizes Generalized Reed–Solomon constructions of merge-regime Maximum Distance
Separable (MDS) convertible codes with optimal read and write access costs, together with an
explicit multiplicative-coset family over finite fields of linear size and hypothesis-sharpness
counterexamples over `ZMod 5`, under standard Lean axioms:

* Rectangular Vandermonde generator matrices `mdsVandermondeGen`, power evaluation vectors
  `mdsPowerVec`, and linear coefficient-space transformations `mdsPolyTransform` on degree-bounded
  polynomials `Polynomial.degreeLT F k`.
* Erased-locus nodal weight ratios `mdsNodalRatio`, conversion matrices `IsMDSConversionMatrix`, the
  annihilator-weighted polynomial merge isomorphism `mdsPolyMergeMap` / `mdsPolyMergeEquiv`, and the
  GRS merge constructions `mdsConstructionI` (`l^I = l^F = l`) and `mdsConstructionII` (`l^F ≤ l^I`)
  with their MDS convertibility, exact write/read access costs, and optimal access cost.
* Counterexamples over `ZMod 5` (`erratum_lemma_2_3_counterexample_overlap_B` and
  `erratum_lemma_2_3_counterexample_overlap_A`), the repaired conversion-matrix existence theorem
  `exists_mdsConversionMatrix` and multi-block corollary `exists_mdsConversionMatrix_family`, the
  explicit multiplicative-coset family `mdsCosetConvertibleCode`, and the concrete `(6, 4; 10, 8)`
  witness `mdsExampleConvertibleCode` over `ZMod 19`.

## Main declarations

* `Papers.arxiv_2308_06802.mdsVandermondeGen`, `Papers.arxiv_2308_06802.mdsPowerVec`,
  `Papers.arxiv_2308_06802.mdsPolyTransform`, `Papers.arxiv_2308_06802.eval_mdsPolyTransform`:
  Vandermonde matrices, power vectors, and polynomial action.
* `Papers.arxiv_2308_06802.mdsNodalRatio`, `Papers.arxiv_2308_06802.IsMDSConversionMatrix`,
  `Papers.arxiv_2308_06802.mdsPolyMergeMap`, `Papers.arxiv_2308_06802.mdsPolyMergeEquiv`,
  `Papers.arxiv_2308_06802.mdsFinalMultiplier`: nodal ratios, conversion matrix conditions, and
  polynomial merge isomorphism.
* `Papers.arxiv_2308_06802.mdsConstructionI`,
  `Papers.arxiv_2308_06802.mdsConstructionI_isMDSConvertible_and_costs`,
  `Papers.arxiv_2308_06802.mdsConstructionI_hasOptimalMDSAccessCost`,
  `Papers.arxiv_2308_06802.mdsConstructionII`,
  `Papers.arxiv_2308_06802.mdsConstructionII_isMDSConvertible_and_costs`,
  `Papers.arxiv_2308_06802.mdsConstructionII_hasOptimalMDSAccessCost`: GRS merge convertible code
  constructions, exact read/write access costs, and optimal access cost.
* `Papers.arxiv_2308_06802.erratum_lemma_2_3_counterexample_overlap_B`,
  `Papers.arxiv_2308_06802.erratum_lemma_2_3_counterexample_overlap_A`,
  `Papers.arxiv_2308_06802.exists_mdsConversionMatrix`,
  `Papers.arxiv_2308_06802.exists_mdsConversionMatrix_family`: counterexamples when `C` overlaps
  `B` or `A`, repaired conversion-matrix existence, and multi-block family corollary.
* `Papers.arxiv_2308_06802.mdsCosetConvertibleCode`,
  `Papers.arxiv_2308_06802.mdsCosetConvertibleCode_isMDSConvertible_and_costs`: explicit
  multiplicative-coset MDS convertible codes with optimal access cost over finite fields.
* `Papers.arxiv_2308_06802.mdsExampleMatrix`,
  `Papers.arxiv_2308_06802.mdsExampleConvertibleCode`,
  `Papers.arxiv_2308_06802.mdsExampleConvertibleCode_isMDSConvertible_and_costs`: concrete
  `(6, 4; 10, 8)` MDS convertible code over `ZMod 19` with optimal access cost.

## Source correspondence

* Xiangliang Kong, *Locally repairable convertible codes with optimal access costs*,
  `arXiv:2308.06802` (`main.tex`):
  `\label{sec_MDSC}`, `\label{coro2-2}`.

## Formalization Notes

* **Statement discrepancy**: the source statement quantifies over an arbitrary
  subset `C = {c_1, ..., c_l} ⊆ F_q` without assuming `C` is disjoint from `A` and `B`, whereas the
  proof (`main.tex:460–462`) factors `h_{(B ∪ C) \ {b_i}}(b_i) = h_{B \ {b_i}}(b_i) h_C(b_i)` and
  cancels `h_C(a_i)` in the denominator of `\theta_i`, which fails whenever `C ∩ B ≠ ∅` or
  `C ∩ A ≠ ∅`. Over `ZMod 5` with `k = 2, l = 1`, `A = {1, 2}`, `B = {3, 4}`, both `C = {3}`
  (`erratum_lemma_2_3_counterexample_overlap_B`, satisfying `Disjoint A C`) and `C = {1}`
  (`erratum_lemma_2_3_counterexample_overlap_A`, satisfying `Disjoint B C`) satisfy all stated
  hypotheses of `\label{lem2-1}` with `T = 1` yet admit no conversion matrix `M`. Restoring both
  `Disjoint A C` and `Disjoint B C` yields `exists_mdsConversionMatrix` across all `l ≤ k`
  (including `k = 1` and `l = k`), while `\label{coro2-1}` and `\label{coro2-2}` are unaffected
  because they already assume `A_1, ..., A_ζ, C` are mutually disjoint.
-/

public section

namespace Papers.arxiv_2308_06802

open Polynomial TauCeti InformationTheory
open scoped Matrix

/-! ### Vandermonde generator matrices, power vectors, and polynomial transformations -/

section VandermondeAndPolyTransform

section Semiring

variable {F : Type*} [Semiring F]

/-- Rectangular `t × s` **Vandermonde generator matrix** `(a j) ^ (i : ℕ)` generated by
`a : Fin s → F`. -/
def mdsVandermondeGen {s : ℕ} (a : Fin s → F) (t : ℕ) : Matrix (Fin t) (Fin s) F :=
  Matrix.of fun i j ↦ (a j) ^ (i : ℕ)

/-- Explicit constructor equation for `mdsVandermondeGen`. -/
theorem mdsVandermondeGen_def {s : ℕ} (a : Fin s → F) (t : ℕ) :
    mdsVandermondeGen a t = Matrix.of fun (i : Fin t) (j : Fin s) ↦ (a j) ^ (i : ℕ) := (rfl)

@[simp, grind =]
theorem mdsVandermondeGen_apply {s : ℕ} (a : Fin s → F) (t : ℕ) (i : Fin t) (j : Fin s) :
    mdsVandermondeGen a t i j = (a j) ^ (i : ℕ) := (rfl)

/-- Power evaluation column vector `(1, x, ..., x ^ (k - 1))` in `Fin k → F`. -/
def mdsPowerVec (k : ℕ) (x : F) : Fin k → F := fun r ↦ x ^ (r : ℕ)

/-- Explicit formula for `mdsPowerVec`. -/
theorem mdsPowerVec_def (k : ℕ) (x : F) :
    mdsPowerVec k x = fun r : Fin k ↦ x ^ (r : ℕ) := (rfl)

@[simp, grind =]
theorem mdsPowerVec_apply (k : ℕ) (x : F) (r : Fin k) :
    mdsPowerVec k x r = x ^ (r : ℕ) := (rfl)

/-- Linear equivalence version of `mergeSliceEquiv` over `F`. -/
def mdsMergeSliceLinearEquiv (k ζ : ℕ) : (Fin (ζ * k) → F) ≃ₗ[F] (Fin ζ → Fin k → F) where
  toFun := mergeSlice
  invFun := mergeSliceEquiv.symm
  left_inv := mergeSliceEquiv_symm_mergeSlice
  right_inv s := funext (mergeSlice_mergeSliceEquiv_symm s)
  map_add' m₁ m₂ := funext (mergeSlice_add m₁ m₂)
  map_smul' r m := funext (mergeSlice_smul r m)

@[simp]
theorem mdsMergeSliceLinearEquiv_apply {k ζ : ℕ} (m : Fin (ζ * k) → F) :
    mdsMergeSliceLinearEquiv k ζ m = mergeSlice m := (rfl)

end Semiring

section CommRing

variable {F : Type*} [CommRing F]

/-- When `t = s`, `mdsVandermondeGen a s` is the transpose of `Matrix.vandermonde a`. -/
theorem mdsVandermondeGen_eq_transpose_vandermonde {s : ℕ} (a : Fin s → F) :
    mdsVandermondeGen a s = (Matrix.vandermonde a)ᵀ := by ext i j; simp

/-- Column `j` of `mdsVandermondeGen a t` equals `mdsPowerVec t (a j)`. -/
@[simp]
theorem mdsVandermondeGen_col {s : ℕ} (a : Fin s → F) (t : ℕ) (j : Fin s) :
    (mdsVandermondeGen a t).col j = mdsPowerVec t (a j) := by ext i; simp

/-- Multiplying `mdsVandermondeGen a t` by `Pi.single j 1` extracts `mdsPowerVec t (a j)`. -/
theorem mdsVandermondeGen_mulVec_single {s : ℕ} [DecidableEq (Fin s)] (a : Fin s → F) (t : ℕ)
    (j : Fin s) : mdsVandermondeGen a t *ᵥ Pi.single j 1 = mdsPowerVec t (a j) := by
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Evaluation of `f : Polynomial.degreeLT F k` at `x` equals the dot product of its coefficient
vector `Polynomial.degreeLTEquiv F k f` with `mdsPowerVec k x`. -/
theorem degreeLTEquiv_dotProduct_mdsPowerVec {k : ℕ} (f : Polynomial.degreeLT F k) (x : F) :
    (Polynomial.degreeLTEquiv F k f) ⬝ᵥ mdsPowerVec k x = f.1.eval x := by
  rw [Polynomial.eval_eq_sum_degreeLTEquiv f.2, dotProduct]; rfl

/-- Linear endomorphism on `Polynomial.degreeLT F k` induced by right-multiplying the row
coefficient vector `Polynomial.degreeLTEquiv F k f` by `M : Matrix (Fin k) (Fin k) F`. -/
noncomputable def mdsPolyTransform {k : ℕ} (M : Matrix (Fin k) (Fin k) F) :
    Polynomial.degreeLT F k →ₗ[F] Polynomial.degreeLT F k :=
  (Polynomial.degreeLTEquiv F k).symm.toLinearMap ∘ₗ
    (Matrix.mulVecLin Mᵀ ∘ₗ (Polynomial.degreeLTEquiv F k).toLinearMap)

/-- Explicit composition formula for `mdsPolyTransform`. -/
theorem mdsPolyTransform_def {k : ℕ} (M : Matrix (Fin k) (Fin k) F) :
    mdsPolyTransform M =
      (Polynomial.degreeLTEquiv F k).symm.toLinearMap ∘ₗ
        (Matrix.mulVecLin Mᵀ ∘ₗ (Polynomial.degreeLTEquiv F k).toLinearMap) := (rfl)

@[simp, grind =]
theorem degreeLTEquiv_mdsPolyTransform {k : ℕ} (M : Matrix (Fin k) (Fin k) F)
    (f : Polynomial.degreeLT F k) :
    Polynomial.degreeLTEquiv F k (mdsPolyTransform M f) =
      Mᵀ *ᵥ Polynomial.degreeLTEquiv F k f :=
  (Polynomial.degreeLTEquiv F k).apply_symm_apply (Mᵀ *ᵥ Polynomial.degreeLTEquiv F k f)

@[simp]
theorem mdsPolyTransform_one {k : ℕ} (f : Polynomial.degreeLT F k) :
    mdsPolyTransform (1 : Matrix (Fin k) (Fin k) F) f = f := by
  apply (Polynomial.degreeLTEquiv F k).injective
  rw [degreeLTEquiv_mdsPolyTransform, Matrix.transpose_one, Matrix.one_mulVec]

/-- Pointwise evaluation formula `(mdsPolyTransform M f).1.eval x = v_f ⬝ᵥ (M *ᵥ mdsPowerVec k x)`.
-/
@[grind =]
theorem eval_mdsPolyTransform {k : ℕ} (M : Matrix (Fin k) (Fin k) F)
    (f : Polynomial.degreeLT F k) (x : F) :
    (mdsPolyTransform M f).1.eval x =
      (Polynomial.degreeLTEquiv F k f) ⬝ᵥ (M *ᵥ mdsPowerVec k x) := by
  rw [← degreeLTEquiv_dotProduct_mdsPowerVec, degreeLTEquiv_mdsPolyTransform,
    Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

end CommRing

section Field

variable {F : Type*} [Field F]

/-- Over a field, `mdsVandermondeGen a t` coincides with `grsVandermonde a 1 t`. -/
theorem mdsVandermondeGen_eq_grsVandermonde {s : ℕ} (a : Fin s → F) (t : ℕ) :
    mdsVandermondeGen a t = grsVandermonde a 1 t := by ext i j; simp [grsVandermonde_apply]

/-- For an injective tuple `a : Fin k → F` over a field, the square Vandermonde matrix
`mdsVandermondeGen a k` is invertible. -/
theorem isUnit_mdsVandermondeGen {k : ℕ} {a : Fin k → F} (ha : Function.Injective a) :
    IsUnit (mdsVandermondeGen a k) := by
  rw [mdsVandermondeGen_eq_transpose_vandermonde, Matrix.isUnit_transpose,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr (ha.ne (ne_of_gt (Finset.mem_Ioi.mp hj)))

end Field

end VandermondeAndPolyTransform

/-! ### Nodal ratios, conversion matrices, and the polynomial merge isomorphism -/

section ConversionMatrixAndMergeMap

section DecidableType

variable {F : Type*} [DecidableEq F]

/-- Union `⋃ i : Fin ζ, A_i` of the `ζ` evaluation point blocks `a : Fin ζ → Fin k → F`. -/
def mdsLocusUnion {ζ k : ℕ} (a : Fin ζ → Fin k → F) : Finset F :=
  Finset.univ.biUnion fun i ↦ Finset.univ.image (a i)

/-- Explicit biUnion formula for `mdsLocusUnion`. -/
theorem mdsLocusUnion_def {ζ k : ℕ} (a : Fin ζ → Fin k → F) :
    mdsLocusUnion a = Finset.univ.biUnion fun i ↦ Finset.univ.image (a i) := (rfl)

private lemma sdiff_mdsLocusUnion_eq_biUnion_erase {ζ k : ℕ} {a : Fin ζ → Fin k → F}
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (i : Fin ζ) :
    mdsLocusUnion a \ Finset.univ.image (a i) =
      (Finset.univ.erase i).biUnion fun s ↦ Finset.univ.image (a s) := by
  ext x
  simp only [mdsLocusUnion_def, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_erase]
  exact ⟨fun ⟨⟨s, hs⟩, hni⟩ ↦ ⟨s, ⟨fun hsi ↦ hni (hsi ▸ hs), trivial⟩, hs⟩,
    fun ⟨s, ⟨hsi, _⟩, hs⟩ ↦ ⟨⟨s, hs⟩, fun hi ↦ Finset.disjoint_left.mp (hA hsi) hs hi⟩⟩

private lemma erase_union_eq_of_disjoint {A C : Finset F} (hAC : Disjoint A C) {x : F}
    (hx : x ∈ A) : (A ∪ C).erase x = A.erase x ∪ C := by
  have hxC : x ∉ C := Finset.disjoint_left.mp hAC hx
  ext y; simp only [Finset.mem_erase, Finset.mem_union]
  exact ⟨fun ⟨hne, hy⟩ ↦ hy.elim (fun hA ↦ Or.inl ⟨hne, hA⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨hne, hA⟩ ↦ ⟨hne, Or.inl hA⟩)
      (fun hC ↦ ⟨fun hyx ↦ hxC (hyx ▸ hC), Or.inr hC⟩)⟩

end DecidableType

variable {F : Type*} [Field F] [DecidableEq F]

/-- Erased-locus nodal weight ratio
`h_{(A_i ∪ C) \ {a_i(j)}}(a_i(j)) / h_{(A_0 ∪ C) \ {a_0(j)}}(a_0(j))` comparing evaluation locus
`aᵢ` against reference locus `a₀` with parity locus `c`. -/
noncomputable def mdsNodalRatio {k l : ℕ} (a₀ aᵢ : Fin k → F) (c : Fin l → F) (j : Fin k) : F :=
  (annihilatorPoly ((Finset.univ.image aᵢ ∪ Finset.univ.image c).erase (aᵢ j))).eval (aᵢ j) /
    (annihilatorPoly ((Finset.univ.image a₀ ∪ Finset.univ.image c).erase (a₀ j))).eval (a₀ j)

/-- Explicit quotient formula for `mdsNodalRatio`. -/
theorem mdsNodalRatio_def {k l : ℕ} (a₀ aᵢ : Fin k → F) (c : Fin l → F) (j : Fin k) :
    mdsNodalRatio a₀ aᵢ c j =
      (annihilatorPoly ((Finset.univ.image aᵢ ∪ Finset.univ.image c).erase (aᵢ j))).eval (aᵢ j) /
        (annihilatorPoly ((Finset.univ.image a₀ ∪ Finset.univ.image c).erase (a₀ j))).eval (a₀ j) :=
  (rfl)

/-- Computable finite-product quotient expression for `mdsNodalRatio`. -/
@[grind =]
theorem mdsNodalRatio_eq_prod_div_prod {k l : ℕ} (a₀ aᵢ : Fin k → F) (c : Fin l → F) (j : Fin k) :
    mdsNodalRatio a₀ aᵢ c j =
      (∏ x ∈ (Finset.univ.image aᵢ ∪ Finset.univ.image c).erase (aᵢ j), (aᵢ j - x)) /
        (∏ x ∈ (Finset.univ.image a₀ ∪ Finset.univ.image c).erase (a₀ j), (a₀ j - x)) := by
  rw [mdsNodalRatio_def, eval_annihilatorPoly, eval_annihilatorPoly]

/-- Every nodal weight ratio `mdsNodalRatio a₀ aᵢ c j` is nonzero in `F`. -/
theorem mdsNodalRatio_ne_zero {k l : ℕ} (a₀ aᵢ : Fin k → F) (c : Fin l → F) (j : Fin k) :
    mdsNodalRatio a₀ aᵢ c j ≠ 0 :=
  div_ne_zero (eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_erase _ _))
    (eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_erase _ _))

@[simp]
theorem mdsNodalRatio_self {k l : ℕ} (a₀ : Fin k → F) (c : Fin l → F) (j : Fin k) :
    mdsNodalRatio a₀ a₀ c j = 1 :=
  div_self (eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_erase _ _))

/-- `IsMDSConversionMatrix a₀ aᵢ c M` states that `M : Matrix (Fin k) (Fin k) F` rescales each
information power vector `mdsPowerVec k (aᵢ j)` to `mdsNodalRatio a₀ aᵢ c j • mdsPowerVec k (a₀ j)`
and preserves the parity power-vector span `Span {mdsPowerVec k (c s) | s : Fin l}`. -/
def IsMDSConversionMatrix {k l : ℕ} (a₀ aᵢ : Fin k → F) (c : Fin l → F)
    (M : Matrix (Fin k) (Fin k) F) : Prop :=
  (∀ j : Fin k, M *ᵥ mdsPowerVec k (aᵢ j) = mdsNodalRatio a₀ aᵢ c j • mdsPowerVec k (a₀ j)) ∧
    (∀ j : Fin l,
      M *ᵥ mdsPowerVec k (c j) ∈ Submodule.span F (Set.range fun s : Fin l ↦ mdsPowerVec k (c s)))

/-- Defining conjunction for `IsMDSConversionMatrix`. -/
theorem isMDSConversionMatrix_def {k l : ℕ} (a₀ aᵢ : Fin k → F) (c : Fin l → F)
    (M : Matrix (Fin k) (Fin k) F) :
    IsMDSConversionMatrix a₀ aᵢ c M ↔
      (∀ j : Fin k, M *ᵥ mdsPowerVec k (aᵢ j) = mdsNodalRatio a₀ aᵢ c j • mdsPowerVec k (a₀ j)) ∧
        (∀ j : Fin l, M *ᵥ mdsPowerVec k (c j) ∈
          Submodule.span F (Set.range fun s : Fin l ↦ mdsPowerVec k (c s))) := Iff.rfl

@[grind =]
theorem isMDSConversionMatrix_iff {k l : ℕ} {a₀ aᵢ : Fin k → F} {c : Fin l → F}
    {M : Matrix (Fin k) (Fin k) F} :
    IsMDSConversionMatrix a₀ aᵢ c M ↔
      (∀ j : Fin k, M *ᵥ mdsPowerVec k (aᵢ j) = mdsNodalRatio a₀ aᵢ c j • mdsPowerVec k (a₀ j)) ∧
        (∀ j : Fin l, M *ᵥ mdsPowerVec k (c j) ∈
          Submodule.span F (Set.range fun s : Fin l ↦ mdsPowerVec k (c s))) := Iff.rfl

/-- The identity matrix `1` is always an MDS conversion matrix from `a₀` to itself. -/
theorem isMDSConversionMatrix_one {k l : ℕ} (a₀ : Fin k → F) (c : Fin l → F) :
    IsMDSConversionMatrix a₀ a₀ c 1 :=
  ⟨fun j ↦ by simp, fun j ↦ by rw [Matrix.one_mulVec]; exact Submodule.subset_span ⟨j, rfl⟩⟩

section MergeMap

variable {ζ k l : ℕ} [NeZero ζ] {a : Fin ζ → Fin k → F} {c : Fin l → F}

private lemma annihilatorPoly_sdiff_mul_mem_degreeLT (ha : ∀ i, Function.Injective (a i))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (i : Fin ζ) (g : Polynomial.degreeLT F k) :
    annihilatorPoly (mdsLocusUnion a \ Finset.univ.image (a i)) * g.1 ∈
      Polynomial.degreeLT F (ζ * k) := by
  have hcard : (mdsLocusUnion a \ Finset.univ.image (a i)).card = (ζ - 1) * k := by
    rw [sdiff_mdsLocusUnion_eq_biUnion_erase hA i, Finset.card_biUnion]
    · simp [Finset.card_image_of_injective _ (ha _)]
    · exact fun _ _ _ _ hne ↦ hA hne
  by_cases hg : g.1 = 0
  · simp [hg]
  · rw [Polynomial.mem_degreeLT, Polynomial.degree_mul, degree_annihilatorPoly, hcard]
    have hζ : 1 ≤ ζ := Nat.pos_of_ne_zero (NeZero.ne ζ)
    have hsum : (ζ - 1) * k + k = ζ * k := by
      simpa [Nat.sub_mul, one_mul] using Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hζ)
    calc (↑((ζ - 1) * k) : WithBot ℕ) + g.1.degree
        < ↑((ζ - 1) * k) + ↑k :=
          WithBot.add_lt_add_left WithBot.coe_ne_bot (Polynomial.mem_degreeLT.mp g.2)
      _ = ↑((ζ - 1) * k + k) := (Nat.cast_add _ _).symm
      _ = ↑(ζ * k) := by rw [hsum]

/-- Polynomial merge linear map `T : (Fin ζ → F[X]_{< k}) →ₗ[F] F[X]_{< ζ * k}` sending
`(f_0, ..., f_{ζ - 1})` to `∑ i, h_{A \ A_i} * M_i(f_i)` with `M_0 = 1`. -/
noncomputable def mdsPolyMergeMap (ha : ∀ i, Function.Injective (a i))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F) :
    (Fin ζ → Polynomial.degreeLT F k) →ₗ[F] Polynomial.degreeLT F (ζ * k) where
  toFun f := ∑ i : Fin ζ,
    ⟨annihilatorPoly (mdsLocusUnion a \ Finset.univ.image (a i)) *
      (mdsPolyTransform (if i = 0 then 1 else M i) (f i)).1,
      annihilatorPoly_sdiff_mul_mem_degreeLT ha hA i _⟩
  map_add' _ _ := by ext1; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext1; simp [Finset.smul_sum]

/-- Explicit linear-map formula for `mdsPolyMergeMap`. -/
theorem mdsPolyMergeMap_def (ha : ∀ i, Function.Injective (a i))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F) (f : Fin ζ → Polynomial.degreeLT F k) :
    (mdsPolyMergeMap ha hA M f).1 =
      ∑ i : Fin ζ, annihilatorPoly (mdsLocusUnion a \ Finset.univ.image (a i)) *
        (mdsPolyTransform (if i = 0 then 1 else M i) (f i)).1 := by
  simp [mdsPolyMergeMap]

/-- Column-multiplier unit vector `u` on `(Fin ζ × Fin k) ⊕ Fin l` equal to
`(θ_{i, j})⁻¹ * h_{A \ A_i}(a_i(j))⁻¹` on `Sum.inl (i, j)` and `1` on `Sum.inr s`. -/
noncomputable def mdsFinalMultiplier (a : Fin ζ → Fin k → F) (c : Fin l → F) :
    (Fin ζ × Fin k) ⊕ Fin l → Fˣ
  | Sum.inl (i, j) =>
      (Units.mk0 (mdsNodalRatio (a 0) (a i) c j) (mdsNodalRatio_ne_zero (a 0) (a i) c j))⁻¹ *
        (Units.mk0 ((annihilatorPoly (mdsLocusUnion a \ Finset.univ.image (a i))).eval (a i j))
          (eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_sdiff_of_mem_right
            (Finset.mem_image_of_mem (a i) (Finset.mem_univ j)))))⁻¹
  | Sum.inr _ => 1

/-- Explicit piecewise formula for `mdsFinalMultiplier`. -/
theorem mdsFinalMultiplier_def (a : Fin ζ → Fin k → F) (c : Fin l → F)
    (p : (Fin ζ × Fin k) ⊕ Fin l) :
    mdsFinalMultiplier a c p =
      match p with
      | Sum.inl (i, j) =>
          (Units.mk0 (mdsNodalRatio (a 0) (a i) c j) (mdsNodalRatio_ne_zero (a 0) (a i) c j))⁻¹ *
            (Units.mk0 ((annihilatorPoly (mdsLocusUnion a \ Finset.univ.image (a i))).eval (a i j))
              (eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_sdiff_of_mem_right
                (Finset.mem_image_of_mem (a i) (Finset.mem_univ j)))))⁻¹
      | Sum.inr _ => 1 := (rfl)

@[simp, grind =]
theorem coe_mdsFinalMultiplier_inl (a : Fin ζ → Fin k → F) (c : Fin l → F) (i : Fin ζ) (j : Fin k) :
    (mdsFinalMultiplier a c (Sum.inl (i, j)) : F) =
      (mdsNodalRatio (a 0) (a i) c j)⁻¹ *
        ((annihilatorPoly (mdsLocusUnion a \ Finset.univ.image (a i))).eval (a i j))⁻¹ := by
  simp [mdsFinalMultiplier_def]

@[simp, grind =]
theorem coe_mdsFinalMultiplier_inr (a : Fin ζ → Fin k → F) (c : Fin l → F) (s : Fin l) :
    (mdsFinalMultiplier a c (Sum.inr s) : F) = 1 := (rfl)

private lemma mdsEffConversionMatrix {M : Fin ζ → Matrix (Fin k) (Fin k) F}
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) (i : Fin ζ) :
    IsMDSConversionMatrix (a 0) (a i) c (if i = 0 then 1 else M i) := by
  by_cases hi : i = 0
  · subst hi; simpa using isMDSConversionMatrix_one (a 0) c
  · simpa [hi] using hM i hi

/-- Nodal reconstruction identity: at `a i j`, multiplying `(mdsPolyMergeMap ... f)` by
`mdsFinalMultiplier` recovers `(f i).1.eval (a 0 j)`. -/
theorem mul_eval_mdsPolyMergeMap_eq_eval (ha : ∀ i, Function.Injective (a i))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    {M : Fin ζ → Matrix (Fin k) (Fin k) F}
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i))
    (f : Fin ζ → Polynomial.degreeLT F k) (i : Fin ζ) (j : Fin k) :
    (mdsFinalMultiplier a c (Sum.inl (i, j)) : F) *
        (mdsPolyMergeMap ha hA M f).1.eval (a i j) = (f i).1.eval (a 0 j) := by
  have hM_eff := mdsEffConversionMatrix hM i
  rw [mdsPolyMergeMap_def, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single i]
  · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, eval_mdsPolyTransform, hM_eff.1 j,
      dotProduct_smul, smul_eq_mul, degreeLTEquiv_dotProduct_mdsPowerVec,
      coe_mdsFinalMultiplier_inl]
    have hθ := mdsNodalRatio_ne_zero (a 0) (a i) c j
    have hh : (annihilatorPoly (mdsLocusUnion a \ Finset.univ.image (a i))).eval (a i j) ≠ 0 :=
      eval_annihilatorPoly_ne_zero_of_notMem
        (Finset.notMem_sdiff_of_mem_right (Finset.mem_image_of_mem (a i) (Finset.mem_univ j)))
    field_simp [hθ, hh]
  · intro s _ hsi; simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul]
    have hmem : a i j ∈ mdsLocusUnion a \ Finset.univ.image (a s) := by
      rw [sdiff_mdsLocusUnion_eq_biUnion_erase hA s]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hsi.symm, Finset.mem_univ i⟩,
        Finset.mem_image_of_mem (a i) (Finset.mem_univ j)⟩
    rw [eval_annihilatorPoly_eq_zero_iff.mpr hmem, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- `mdsPolyMergeMap` is injective because `(f i).1` of degree `< k` is uniquely determined by its
values at the `k` distinct points `a 0 j`. -/
theorem injective_mdsPolyMergeMap (ha : ∀ i, Function.Injective (a i))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    {M : Fin ζ → Matrix (Fin k) (Fin k) F}
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    Function.Injective (mdsPolyMergeMap ha hA M) := by
  rw [injective_iff_map_eq_zero]; intro f hf0; ext i : 1; ext1
  have hdeg : (f i).1.degree < ↑(Finset.univ : Finset (Fin k)).card := by
    simpa using Polynomial.mem_degreeLT.mp (f i).2
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ (ha 0).injOn hdeg ?_
  intro j _
  rw [← mul_eval_mdsPolyMergeMap_eq_eval ha hA hM f i j, hf0, Submodule.coe_zero,
    Polynomial.eval_zero, mul_zero]

/-- Linear isomorphism `(Fin ζ → F[X]_{< k}) ≃ₗ[F] F[X]_{< ζ * k}` upgrading `mdsPolyMergeMap`. -/
noncomputable def mdsPolyMergeEquiv (ha : ∀ i, Function.Injective (a i))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    {M : Fin ζ → Matrix (Fin k) (Fin k) F}
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    (Fin ζ → Polynomial.degreeLT F k) ≃ₗ[F] Polynomial.degreeLT F (ζ * k) := by
  let e₁ : (Fin (ζ * k) → F) ≃ₗ[F] (Fin ζ → Polynomial.degreeLT F k) :=
    (mdsMergeSliceLinearEquiv k ζ).trans
      (LinearEquiv.piCongrRight fun _ ↦ (Polynomial.degreeLTEquiv F k).symm)
  let e₂ := Polynomial.degreeLTEquiv F (ζ * k)
  let L : Module.End F (Fin (ζ * k) → F) :=
    e₂.toLinearMap ∘ₗ (mdsPolyMergeMap ha hA M ∘ₗ e₁.toLinearMap)
  have hL_inj : Function.Injective L :=
    e₂.injective.comp ((injective_mdsPolyMergeMap ha hA hM).comp e₁.injective)
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  refine LinearEquiv.ofBijective (mdsPolyMergeMap ha hA M) ⟨injective_mdsPolyMergeMap ha hA hM, ?_⟩
  intro y; obtain ⟨v, hv⟩ := hL_surj (e₂ y); exact ⟨e₁ v, e₂.injective hv⟩

@[simp]
theorem mdsPolyMergeEquiv_apply (ha : ∀ i, Function.Injective (a i))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    {M : Fin ζ → Matrix (Fin k) (Fin k) F}
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i))
    (f : Fin ζ → Polynomial.degreeLT F k) :
    mdsPolyMergeEquiv (c := c) ha hA hM f = mdsPolyMergeMap ha hA M f := (rfl)

/-- Because `mdsPolyMergeMap` is surjective onto `F[X]_{< ζ * k}`, the final code defined by
evaluating `u_α * T(f_0, ..., f_{ζ - 1})(α)` equals the full `[ζ * k + l, ζ * k]` GRS code. -/
theorem range_grsEvalLinearMap_comp_mdsPolyMergeMap (ha : ∀ i, Function.Injective (a i))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    {M : Fin ζ → Matrix (Fin k) (Fin k) F}
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    LinearMap.range (grsEvalLinearMap (Sum.elim (fun p : Fin ζ × Fin k ↦ a p.1 p.2) c)
        (mdsFinalMultiplier a c) (ζ * k) ∘ₗ mdsPolyMergeMap ha hA M) =
      grsCode (Sum.elim (fun p : Fin ζ × Fin k ↦ a p.1 p.2) c)
        (mdsFinalMultiplier a c) (ζ * k) := by
  have hsurj : Function.Surjective (mdsPolyMergeMap ha hA M) :=
    (mdsPolyMergeEquiv (c := c) ha hA hM).surjective
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top, grsCode_def]

end MergeMap

end ConversionMatrixAndMergeMap

/-! ### Constructions I and II and MDS convertibility / read-write access costs -/

section ConstructionsIAndII

private noncomputable def unmapUniv {α β : Type*} [Fintype α] (e : α ↪ β)
    (u : (Finset.univ.map e : Finset β)) : α := (Finset.mem_map.mp u.2).choose

private lemma apply_unmapUniv {α β : Type*} [Fintype α] (e : α ↪ β)
    (u : (Finset.univ.map e : Finset β)) : e (unmapUniv e u) = u.1 :=
  (Finset.mem_map.mp u.2).choose_spec.2

private lemma injective_unmapUniv {α β : Type*} [Fintype α] (e : α ↪ β) :
    Function.Injective (unmapUniv e) :=
  fun u₁ u₂ h ↦ Subtype.ext (by rw [← apply_unmapUniv e u₁, ← apply_unmapUniv e u₂, h])

@[simp]
private lemma unmapUniv_mk {α β : Type*} [Fintype α] (e : α ↪ β) (a : α) :
    unmapUniv e ⟨e a, Finset.mem_map_of_mem e (Finset.mem_univ a)⟩ = a :=
  e.injective (apply_unmapUniv e _)

private lemma injective_sumElim_of_disjoint {F α β : Type*} [DecidableEq F] [Fintype α] [Fintype β]
    {f : α → F} {g : β → F} (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g)) :
    Function.Injective (Sum.elim f g) := by
  rintro (x₁ | y₁) (x₂ | y₂) h
  · exact congrArg Sum.inl (hf h)
  · simp only [Sum.elim_inl, Sum.elim_inr] at h
    exact (Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem f (Finset.mem_univ x₁))
      (h ▸ Finset.mem_image_of_mem g (Finset.mem_univ y₂))).elim
  · simp only [Sum.elim_inl, Sum.elim_inr] at h
    exact (Finset.disjoint_left.mp hdisj
      (h.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ x₂))
      (Finset.mem_image_of_mem g (Finset.mem_univ y₁))).elim
  · exact congrArg Sum.inr (hg h)

/-- Reed–Solomon `LinearEncodedCode F ι k` on an injective evaluation locus `α : ι → F`. -/
noncomputable def mdsReedSolomonEncoded {F ι : Type*} [Field F] [Fintype ι] {k : ℕ} {α : ι → F}
    (hα : Function.Injective α) (hk : k ≤ Fintype.card ι) : LinearEncodedCode F ι k where
  code := reedSolomonCode α k
  encodeLinear := (Polynomial.degreeLTEquiv F k).symm.trans <|
    (grsEncodingEquiv (k := k) hα 1 hk).trans
      (LinearEquiv.ofEq _ _ (reedSolomonCode_def α k).symm)

@[simp]
theorem mdsReedSolomonEncoded_code {F ι : Type*} [Field F] [Fintype ι] {k : ℕ} {α : ι → F}
    (hα : Function.Injective α) (hk : k ≤ Fintype.card ι) :
    (mdsReedSolomonEncoded hα hk).code = reedSolomonCode α k := (rfl)

@[simp, grind =]
theorem mdsReedSolomonEncoded_codeword {F ι : Type*} [Field F] [Fintype ι] {k : ℕ} {α : ι → F}
    (hα : Function.Injective α) (hk : k ≤ Fintype.card ι) (m : Fin k → F) (x : ι) :
    (mdsReedSolomonEncoded hα hk).codeword m x =
      ((Polynomial.degreeLTEquiv F k).symm m).1.eval (α x) := by
  simp [mdsReedSolomonEncoded, LinearEncodedCode.codeword_def]

private lemma injective_mdsFinalLocus {F : Type*} [DecidableEq F] {ζ k l : ℕ}
    {a : Fin ζ → Fin k → F} {c : Fin l → F}
    (ha : ∀ i, Function.Injective (a i)) (hc : Function.Injective c)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c)) :
    Function.Injective (Sum.elim (fun p : Fin ζ × Fin k ↦ a p.1 p.2) c) := by
  have hprod : Function.Injective (fun p : Fin ζ × Fin k ↦ a p.1 p.2) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; dsimp only at h
    by_cases hi : i₁ = i₂
    · subst hi; exact Prod.ext rfl (ha i₁ h)
    · exact (Finset.disjoint_left.mp (hA hi) (Finset.mem_image_of_mem (a i₁) (Finset.mem_univ j₁))
        (h ▸ Finset.mem_image_of_mem (a i₂) (Finset.mem_univ j₂))).elim
  refine injective_sumElim_of_disjoint hprod hc (Finset.disjoint_left.mpr fun _ hxA hxC ↦ ?_)
  obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hxA
  exact Finset.disjoint_left.mp (hAC i) (Finset.mem_image_of_mem (a i) (Finset.mem_univ j)) hxC

variable {F : Type*} [Field F] [DecidableEq F]

section ConstructionI

variable {ζ k l : ℕ} [NeZero ζ] {a : Fin ζ → Fin k → F} {c : Fin l → F}

/-- Final `[ζ * k + l, ζ * k]` Generalized Reed–Solomon `LinearEncodedCode` on
`(Fin ζ × Fin k) ⊕ Fin l` encoded via `mdsPolyMergeEquiv`. -/
noncomputable def mdsFinalCode (ha : ∀ i, Function.Injective (a i)) (hc : Function.Injective c)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    LinearEncodedCode F ((Fin ζ × Fin k) ⊕ Fin l) (ζ * k) where
  code := grsCode (Sum.elim (fun p : Fin ζ × Fin k ↦ a p.1 p.2) c) (mdsFinalMultiplier a c) (ζ * k)
  encodeLinear := (mdsMergeSliceLinearEquiv k ζ).trans <|
    (LinearEquiv.piCongrRight fun _ ↦ (Polynomial.degreeLTEquiv F k).symm).trans <|
      (mdsPolyMergeEquiv (c := c) ha hA hM).trans <|
        grsEncodingEquiv (k := ζ * k) (injective_mdsFinalLocus ha hc hA hAC)
          (mdsFinalMultiplier a c) (by simp)

@[simp, grind =]
theorem mdsFinalCode_codeword (ha : ∀ i, Function.Injective (a i)) (hc : Function.Injective c)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i))
    (m : Fin (ζ * k) → F) (p : (Fin ζ × Fin k) ⊕ Fin l) :
    (mdsFinalCode ha hc hA hAC M hM).codeword m p =
      (mdsFinalMultiplier a c p : F) *
        (mdsPolyMergeMap ha hA M
          (fun i ↦ (Polynomial.degreeLTEquiv F k).symm (mergeSlice m i))).1.eval
            (Sum.elim (fun q : Fin ζ × Fin k ↦ a q.1 q.2) c p) := by
  simp [mdsFinalCode, LinearEncodedCode.codeword_def]; rfl

private noncomputable def mdsParityCoeff {M : Fin ζ → Matrix (Fin k) (Fin k) F}
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i))
    (i : Fin ζ) (r : Fin l) : Fin l → F :=
  ((Submodule.mem_span_range_iff_exists_fun F).mp ((mdsEffConversionMatrix hM i).2 r)).choose

private lemma mdsParityCoeff_spec {M : Fin ζ → Matrix (Fin k) (Fin k) F}
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i))
    (i : Fin ζ) (r : Fin l) :
    ∑ s : Fin l, mdsParityCoeff hM i r s • mdsPowerVec k (c s) =
      (if i = 0 then 1 else M i) *ᵥ mdsPowerVec k (c r) :=
  ((Submodule.mem_span_range_iff_exists_fun F).mp ((mdsEffConversionMatrix hM i).2 r)).choose_spec

/-- **GRS merge convertible code construction (`l^I = l^F = l`)**: converts `ζ` initial `[k + l, k]`
Reed–Solomon codewords on `Fin k ⊕ Fin l` into a `[ζ * k + l, ζ * k]` GRS codeword on
`(Fin ζ × Fin k) ⊕ Fin l` by keeping all `k` information symbols of each initial codeword and
reading only the `l` parity symbols of each initial codeword. -/
noncomputable def mdsConstructionI (ha : ∀ i, Function.Injective (a i)) (hc : Function.Injective c)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    LinearMergeConvertibleCode F (Fin k ⊕ Fin l) ((Fin ζ × Fin k) ⊕ Fin l) k ζ where
  initialCode := mdsReedSolomonEncoded (injective_sumElim_of_disjoint (ha 0) hc (hAC 0)) (by simp)
  finalCode := mdsFinalCode ha hc hA hAC M hM
  readCoords _ := Finset.univ.map Function.Embedding.inr
  remainCoords _ := Finset.univ.map Function.Embedding.inl
  targetCoord i := ⟨fun u ↦ Sum.inl (i, unmapUniv Function.Embedding.inl u),
    fun _ _ h ↦ injective_unmapUniv _ (Prod.mk.inj (Sum.inl.inj h)).2⟩
  pairwiseDisjoint_target _ _ hij := Set.disjoint_left.mpr <| by
    rintro _ ⟨u₁, rfl⟩ ⟨u₂, heq⟩; exact hij (Prod.mk.inj (Sum.inl.inj heq)).1.symm
  reconstructNew r p := match p with
    | Sum.inl _ => 0
    | Sum.inr j => ∑ i : Fin ζ, ∑ s : Fin l,
        (annihilatorPoly (mdsLocusUnion a \ Finset.univ.image (a i))).eval (c j) *
          mdsParityCoeff hM i j s *
            r i ⟨Function.Embedding.inr s,
              Finset.mem_map_of_mem Function.Embedding.inr (Finset.mem_univ s)⟩
  remain_eq m i u := by
    have hu : u.1 = Sum.inl (unmapUniv Function.Embedding.inl u) :=
      (apply_unmapUniv Function.Embedding.inl u).symm
    change (mdsFinalCode ha hc hA hAC M hM).codeword m
        (Sum.inl (i, unmapUniv Function.Embedding.inl u)) =
      (mdsReedSolomonEncoded _ _).codeword (mergeSlice m i) u.1
    rw [mdsFinalCode_codeword, hu, mdsReedSolomonEncoded_codeword]
    exact mul_eval_mdsPolyMergeMap_eq_eval ha hA hM _ i _
  new_eq m p hp := by
    rcases p with ⟨i, j⟩ | j
    · refine (hp (Set.mem_iUnion.mpr ⟨i, ⟨Function.Embedding.inl j,
        Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ j)⟩, ?_⟩)).elim
      change Sum.inl (i, unmapUniv Function.Embedding.inl _) = Sum.inl (i, j)
      rw [unmapUniv_mk]
    · rw [mdsFinalCode_codeword, coe_mdsFinalMultiplier_inr, one_mul, mdsPolyMergeMap_def,
        ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, eval_mdsPolyTransform, Sum.elim_inr,
        ← mdsParityCoeff_spec hM i j, dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, LinearEquiv.apply_symm_apply]
      have hev : mergeSlice m i ⬝ᵥ mdsPowerVec k (c s) =
          (mdsReedSolomonEncoded (injective_sumElim_of_disjoint (ha 0) hc (hAC 0))
            (by simp)).codeword (mergeSlice m i) (Function.Embedding.inr s) := by
        rw [mdsReedSolomonEncoded_codeword, Function.Embedding.inr_apply, Sum.elim_inr,
          ← degreeLTEquiv_dotProduct_mdsPowerVec, LinearEquiv.apply_symm_apply]
      rw [hev]; dsimp only; ring

@[simp]
theorem writeAccessCost_mdsConstructionI (ha : ∀ i, Function.Injective (a i))
    (hc : Function.Injective c)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    (mdsConstructionI ha hc hA hAC M hM).writeAccessCost = l := by
  simp [LinearMergeConvertibleCode.writeAccessCost_def, mdsConstructionI]

@[simp]
theorem readAccessCost_mdsConstructionI (ha : ∀ i, Function.Injective (a i))
    (hc : Function.Injective c)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    (mdsConstructionI ha hc hA hAC M hM).readAccessCost = ζ * l := by
  simp [LinearMergeConvertibleCode.readAccessCost_def, mdsConstructionI]

/-- For `2 ≤ ζ` and `1 ≤ k` (including all `l ≤ k`), `mdsConstructionI` is a linear
`[k + l, k; ζ * k + l, ζ * k]` MDS convertible code with write access cost `l` and read access cost
`ζ * l`. -/
theorem mdsConstructionI_isMDSConvertible_and_costs (hζ : 2 ≤ ζ) (hk : 1 ≤ k)
    (ha : ∀ i, Function.Injective (a i)) (hc : Function.Injective c)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    (mdsConstructionI ha hc hA hAC M hM).IsMDSConvertible ∧
      (mdsConstructionI ha hc hA hAC M hM).writeAccessCost = l ∧
      (mdsConstructionI ha hc hA hAC M hM).readAccessCost = ζ * l := by
  refine ⟨?_, writeAccessCost_mdsConstructionI ha hc hA hAC M hM,
    readAccessCost_mdsConstructionI ha hc hA hAC M hM⟩
  rw [LinearMergeConvertibleCode.isMDSConvertible_def]
  change 2 ≤ ζ ∧ IsMDS (reedSolomonCode (Sum.elim (a 0) c) k) ∧
    IsMDS (grsCode (Sum.elim (fun p : Fin ζ × Fin k ↦ a p.1 p.2) c)
      (mdsFinalMultiplier a c) (ζ * k))
  exact ⟨hζ, isMDS_reedSolomonCode (injective_sumElim_of_disjoint (ha 0) hc (hAC 0)) hk (by simp),
    isMDS_grsCode (injective_mdsFinalLocus ha hc hA hAC) (mdsFinalMultiplier a c)
      (Nat.mul_pos (by omega) hk) (by simp)⟩

/-- Over a finite field `F`, for `2 ≤ ζ`, `1 ≤ k`, and `l ≤ k`, `mdsConstructionI` is a
`(k + l, k; ζ * k + l, ζ * k)` MDS convertible code with optimal access cost. -/
theorem mdsConstructionI_hasOptimalMDSAccessCost [Fintype F] (hζ : 2 ≤ ζ) (hk : 1 ≤ k)
    (hl : l ≤ k) (ha : ∀ i, Function.Injective (a i)) (hc : Function.Injective c)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    (mdsConstructionI ha hc hA hAC M hM).toMergeConvertibleCode.HasOptimalMDSAccessCost := by
  obtain ⟨hMDS, hw, hr⟩ :=
    mdsConstructionI_isMDSConvertible_and_costs hζ hk ha hc hA hAC M hM
  exact hMDS.hasOptimalMDSAccessCost_of_costs_eq (by simp) hl hw hr

end ConstructionI

section ConstructionII

variable {ζ k lI lF : ℕ} [NeZero ζ]
  {a : Fin ζ → Fin k → F} {c : Fin lF → F} {b : Fin (lI - lF) → F}

omit [Field F] in
private lemma injective_mdsInitialLocusII (ha : ∀ i, Function.Injective (a i))
    (hc : Function.Injective c) (hb : Function.Injective b)
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (hBA₀ : Disjoint (Finset.univ.image b) (Finset.univ.image (a 0)))
    (hBC : Disjoint (Finset.univ.image b) (Finset.univ.image c)) :
    Function.Injective (Sum.elim (Sum.elim (a 0) c) b) := by
  refine injective_sumElim_of_disjoint (injective_sumElim_of_disjoint (ha 0) hc (hAC 0)) hb ?_
  rw [Finset.disjoint_left]; intro x hx hxB
  obtain ⟨j | s, -, rfl⟩ := Finset.mem_image.mp hx
  · exact Finset.disjoint_left.mp hBA₀ hxB (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · exact Finset.disjoint_left.mp hBC hxB (Finset.mem_image_of_mem _ (Finset.mem_univ s))

/-- **GRS merge convertible code construction (`l^F ≤ l^I`)**: extends `mdsConstructionI` with
`lI - lF` unaccessed parity coordinates indexed by `b`, achieving write access cost `lF` and read
access cost `ζ * lF`. -/
noncomputable def mdsConstructionII (ha : ∀ i, Function.Injective (a i))
    (hc : Function.Injective c) (hb : Function.Injective b)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (hBA₀ : Disjoint (Finset.univ.image b) (Finset.univ.image (a 0)))
    (hBC : Disjoint (Finset.univ.image b) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    LinearMergeConvertibleCode F ((Fin k ⊕ Fin lF) ⊕ Fin (lI - lF))
      ((Fin ζ × Fin k) ⊕ Fin lF) k ζ :=
  let eRem : Fin k ↪ (Fin k ⊕ Fin lF) ⊕ Fin (lI - lF) :=
    Function.Embedding.inl.trans Function.Embedding.inl
  let eRead : Fin lF ↪ (Fin k ⊕ Fin lF) ⊕ Fin (lI - lF) :=
    Function.Embedding.inr.trans Function.Embedding.inl
  { initialCode := mdsReedSolomonEncoded (injective_mdsInitialLocusII ha hc hb hAC hBA₀ hBC)
      (by simp; omega)
    finalCode := mdsFinalCode ha hc hA hAC M hM
    readCoords _ := Finset.univ.map eRead
    remainCoords _ := Finset.univ.map eRem
    targetCoord i := ⟨fun u ↦ Sum.inl (i, unmapUniv eRem u),
      fun _ _ h ↦ injective_unmapUniv eRem (Prod.mk.inj (Sum.inl.inj h)).2⟩
    pairwiseDisjoint_target _ _ hij := Set.disjoint_left.mpr <| by
      rintro _ ⟨u₁, rfl⟩ ⟨u₂, heq⟩; exact hij (Prod.mk.inj (Sum.inl.inj heq)).1.symm
    reconstructNew r p :=
      (mdsConstructionI ha hc hA hAC M hM).reconstructNew
        (fun i x ↦ r i ⟨eRead (unmapUniv Function.Embedding.inr x),
          Finset.mem_map_of_mem eRead (Finset.mem_univ _)⟩) p
    remain_eq m i u := by
      have hu : u.1 = Sum.inl (Sum.inl (unmapUniv eRem u)) := (apply_unmapUniv eRem u).symm
      change (mdsFinalCode ha hc hA hAC M hM).codeword m (Sum.inl (i, unmapUniv eRem u)) =
        (mdsReedSolomonEncoded _ _).codeword (mergeSlice m i) u.1
      rw [mdsFinalCode_codeword, hu, mdsReedSolomonEncoded_codeword]
      exact mul_eval_mdsPolyMergeMap_eq_eval ha hA hM _ i _
    new_eq m p hp := by
      have hpI : p ∉ ⋃ i, Set.range ((mdsConstructionI ha hc hA hAC M hM).targetCoord i) := by
        intro hmem; obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.mp hmem
        let j := unmapUniv Function.Embedding.inl u
        refine hp (Set.mem_iUnion.mpr ⟨i, ⟨eRem j, Finset.mem_map_of_mem eRem (Finset.mem_univ j)⟩,
          ?_⟩)
        change Sum.inl (i, unmapUniv eRem _) = Sum.inl (i, j); rw [unmapUniv_mk]
      refine ((mdsConstructionI ha hc hA hAC M hM).new_eq m p hpI).trans ?_
      refine congrArg (fun f ↦ (mdsConstructionI ha hc hA hAC M hM).reconstructNew f p) ?_
      ext i x
      have hx : x.1 = Sum.inr (unmapUniv Function.Embedding.inr x) :=
        (apply_unmapUniv Function.Embedding.inr x).symm
      change (mdsReedSolomonEncoded _ _).codeword (mergeSlice m i) x.1 =
        (mdsReedSolomonEncoded _ _).codeword (mergeSlice m i) (eRead _)
      rw [hx, mdsReedSolomonEncoded_codeword, mdsReedSolomonEncoded_codeword]; rfl }

@[simp]
theorem writeAccessCost_mdsConstructionII (ha : ∀ i, Function.Injective (a i))
    (hc : Function.Injective c) (hb : Function.Injective b)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (hBA₀ : Disjoint (Finset.univ.image b) (Finset.univ.image (a 0)))
    (hBC : Disjoint (Finset.univ.image b) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    (mdsConstructionII ha hc hb hA hAC hBA₀ hBC M hM).writeAccessCost = lF := by
  simp [LinearMergeConvertibleCode.writeAccessCost_def, mdsConstructionII]

@[simp]
theorem readAccessCost_mdsConstructionII (ha : ∀ i, Function.Injective (a i))
    (hc : Function.Injective c) (hb : Function.Injective b)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (hBA₀ : Disjoint (Finset.univ.image b) (Finset.univ.image (a 0)))
    (hBC : Disjoint (Finset.univ.image b) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    (mdsConstructionII ha hc hb hA hAC hBA₀ hBC M hM).readAccessCost = ζ * lF := by
  simp [LinearMergeConvertibleCode.readAccessCost_def, mdsConstructionII]

/-- For `2 ≤ ζ`, `1 ≤ k`, and `lF ≤ lI` (including all `lF ≤ min k lI`), `mdsConstructionII` is a
linear `[k + lI, k; ζ * k + lF, ζ * k]` MDS convertible code with write access cost `lF` and read
access cost `ζ * lF`. -/
theorem mdsConstructionII_isMDSConvertible_and_costs (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hlF : lF ≤ lI)
    (ha : ∀ i, Function.Injective (a i)) (hc : Function.Injective c) (hb : Function.Injective b)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (hBA₀ : Disjoint (Finset.univ.image b) (Finset.univ.image (a 0)))
    (hBC : Disjoint (Finset.univ.image b) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    Fintype.card ((Fin k ⊕ Fin lF) ⊕ Fin (lI - lF)) = k + lI ∧
      (mdsConstructionII ha hc hb hA hAC hBA₀ hBC M hM).IsMDSConvertible ∧
      (mdsConstructionII ha hc hb hA hAC hBA₀ hBC M hM).writeAccessCost = lF ∧
      (mdsConstructionII ha hc hb hA hAC hBA₀ hBC M hM).readAccessCost = ζ * lF := by
  refine ⟨by simp; omega, ?_, writeAccessCost_mdsConstructionII ha hc hb hA hAC hBA₀ hBC M hM,
    readAccessCost_mdsConstructionII ha hc hb hA hAC hBA₀ hBC M hM⟩
  rw [LinearMergeConvertibleCode.isMDSConvertible_def]
  change 2 ≤ ζ ∧ IsMDS (reedSolomonCode (Sum.elim (Sum.elim (a 0) c) b) k) ∧
    IsMDS (grsCode (Sum.elim (fun p : Fin ζ × Fin k ↦ a p.1 p.2) c)
      (mdsFinalMultiplier a c) (ζ * k))
  exact ⟨hζ, isMDS_reedSolomonCode (injective_mdsInitialLocusII ha hc hb hAC hBA₀ hBC) hk
    (by simp; omega), isMDS_grsCode (injective_mdsFinalLocus ha hc hA hAC) (mdsFinalMultiplier a c)
      (Nat.mul_pos (by omega) hk) (by simp)⟩

/-- Over a finite field `F`, for `2 ≤ ζ`, `1 ≤ k`, and `lF ≤ min k lI`, `mdsConstructionII` is a
`(k + lI, k; ζ * k + lF, ζ * k)` MDS convertible code with optimal access cost. -/
theorem mdsConstructionII_hasOptimalMDSAccessCost [Fintype F] (hζ : 2 ≤ ζ) (hk : 1 ≤ k)
    (hlF : lF ≤ min k lI) (ha : ∀ i, Function.Injective (a i))
    (hc : Function.Injective c) (hb : Function.Injective b)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (hBA₀ : Disjoint (Finset.univ.image b) (Finset.univ.image (a 0)))
    (hBC : Disjoint (Finset.univ.image b) (Finset.univ.image c))
    (M : Fin ζ → Matrix (Fin k) (Fin k) F)
    (hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i)) :
    (mdsConstructionII ha hc hb hA hAC hBA₀ hBC M hM).toMergeConvertibleCode
      |>.HasOptimalMDSAccessCost := by
  have ⟨hlF_k, hlF_lI⟩ := le_min_iff.mp hlF
  obtain ⟨_, hMDS, hw, hr⟩ :=
    mdsConstructionII_isMDSConvertible_and_costs hζ hk hlF_lI ha hc hb hA hAC hBA₀ hBC M hM
  exact hMDS.hasOptimalMDSAccessCost_of_costs_eq (by simp) hlF_k hw hr

end ConstructionII

end ConstructionsIAndII

/-! ### Erratum 2 counterexamples, repaired conversion-matrix existence, and family corollary -/

section ErratumAndLemma2_3

section ErratumCounterexamples

local instance instFactPrimeFiveMDS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **Erratum 2 counterexample (`C ∩ B ≠ ∅`)**: over `ZMod 5` with `k = 2, l = 1`,
`a = ![1, 2]`, `b = ![3, 4]`, and `c = ![3]` satisfy `Disjoint A B`, `Disjoint A C`, and
`mdsVandermondeGen b 1 = T * mdsVandermondeGen a 1` with `IsUnit T`, yet no `2 × 2` matrix `M`
satisfies `IsMDSConversionMatrix a b c M`. -/
theorem erratum_lemma_2_3_counterexample_overlap_B :
    let a : Fin 2 → ZMod 5 := ![1, 2]
    let b : Fin 2 → ZMod 5 := ![3, 4]
    let c : Fin 1 → ZMod 5 := ![3]
    Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
      Disjoint (Finset.univ.image a) (Finset.univ.image b) ∧
      Disjoint (Finset.univ.image a) (Finset.univ.image c) ∧
      (∃ T : Matrix (Fin 1) (Fin 1) (ZMod 5),
        IsUnit T ∧ mdsVandermondeGen b 1 = T * mdsVandermondeGen a 1) ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 5), IsMDSConversionMatrix a b c M := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    ⟨1, isUnit_one, by ext i j; fin_cases i; simp⟩, ?_⟩
  rintro ⟨M, hM₁, hM₂⟩
  have hθ : mdsNodalRatio (![1, 2] : Fin 2 → ZMod 5) ![3, 4] ![3] 0 = 2 := by
    rw [mdsNodalRatio_eq_prod_div_prod, div_eq_iff (by decide)]; decide
  obtain ⟨η, hη⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 5)).mp (hM₂ 0)
  have hspan : η 0 • mdsPowerVec 2 (3 : ZMod 5) = (2 : ZMod 5) • mdsPowerVec 2 (1 : ZMod 5) := by
    simpa [hθ] using hη.trans (hM₁ 0)
  have hcontra : ¬ ∃ x : ZMod 5,
      x • mdsPowerVec 2 (3 : ZMod 5) = (2 : ZMod 5) • mdsPowerVec 2 (1 : ZMod 5) := by
    rintro ⟨x, hx⟩
    have h0 := congrFun hx 0; have h1 := congrFun hx 1
    simp only [Pi.smul_apply, mdsPowerVec_apply, smul_eq_mul] at h0 h1
    revert x h0 h1; decide
  exact hcontra ⟨η 0, hspan⟩

/-- **Erratum 2 counterexample (`C ∩ A ≠ ∅`)**: over `ZMod 5` with `k = 2, l = 1`,
`a = ![1, 2]`, `b = ![3, 4]`, and `c = ![1]` satisfy `Disjoint A B`, `Disjoint B C`, and
`mdsVandermondeGen b 1 = T * mdsVandermondeGen a 1` with `IsUnit T`, yet no `2 × 2` matrix `M`
satisfies `IsMDSConversionMatrix a b c M`, proving that `Disjoint A C` is also necessary. -/
theorem erratum_lemma_2_3_counterexample_overlap_A :
    let a : Fin 2 → ZMod 5 := ![1, 2]
    let b : Fin 2 → ZMod 5 := ![3, 4]
    let c : Fin 1 → ZMod 5 := ![1]
    Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
      Disjoint (Finset.univ.image a) (Finset.univ.image b) ∧
      Disjoint (Finset.univ.image b) (Finset.univ.image c) ∧
      (∃ T : Matrix (Fin 1) (Fin 1) (ZMod 5),
        IsUnit T ∧ mdsVandermondeGen b 1 = T * mdsVandermondeGen a 1) ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 5), IsMDSConversionMatrix a b c M := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    ⟨1, isUnit_one, by ext i j; fin_cases i; simp⟩, ?_⟩
  rintro ⟨M, hM₁, hM₂⟩
  have hθ₀ : mdsNodalRatio (![1, 2] : Fin 2 → ZMod 5) ![3, 4] ![1] 0 = 2 := by
    rw [mdsNodalRatio_eq_prod_div_prod, div_eq_iff (by decide)]; decide
  have hθ₁ : mdsNodalRatio (![1, 2] : Fin 2 → ZMod 5) ![3, 4] ![1] 1 = 3 := by
    rw [mdsNodalRatio_eq_prod_div_prod, div_eq_iff (by decide)]; decide
  have hlin : mdsPowerVec 2 (1 : ZMod 5) =
      (3 : ZMod 5) • mdsPowerVec 2 (3 : ZMod 5) + (3 : ZMod 5) • mdsPowerVec 2 (4 : ZMod 5) := by
    ext r; fin_cases r <;> decide
  have hMc : M *ᵥ mdsPowerVec 2 (1 : ZMod 5) =
      (3 : ZMod 5) • ((2 : ZMod 5) • mdsPowerVec 2 (1 : ZMod 5)) +
        (3 : ZMod 5) • ((3 : ZMod 5) • mdsPowerVec 2 (2 : ZMod 5)) := by
    conv_lhs => rw [hlin]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have h0 := hM₁ 0; have h1 := hM₁ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hθ₀, hθ₁] at h0 h1
    rw [h0, h1]
  obtain ⟨η, hη⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 5)).mp (hM₂ 0)
  have hspan : η 0 • mdsPowerVec 2 (1 : ZMod 5) =
      (3 : ZMod 5) • ((2 : ZMod 5) • mdsPowerVec 2 (1 : ZMod 5)) +
        (3 : ZMod 5) • ((3 : ZMod 5) • mdsPowerVec 2 (2 : ZMod 5)) := by
    simpa using hη.trans hMc
  have hcontra : ¬ ∃ x : ZMod 5, x • mdsPowerVec 2 (1 : ZMod 5) =
      (3 : ZMod 5) • ((2 : ZMod 5) • mdsPowerVec 2 (1 : ZMod 5)) +
        (3 : ZMod 5) • ((3 : ZMod 5) • mdsPowerVec 2 (2 : ZMod 5)) := by
    rintro ⟨x, hx⟩
    have h0 := congrFun hx 0; have h1 := congrFun hx 1
    simp only [Pi.add_apply, Pi.smul_apply, mdsPowerVec_apply, smul_eq_mul] at h0 h1
    revert x h0 h1; decide
  exact hcontra ⟨η 0, hspan⟩

end ErratumCounterexamples

section RepairedLemma

private lemma linearIndependent_mdsPowerVec_of_le {F : Type*} [Field F] {k l : ℕ} (hl : l ≤ k)
    {c : Fin l → F} (hc : Function.Injective c) :
    LinearIndependent F (fun s : Fin l ↦ mdsPowerVec k (c s)) := by
  rw [Fintype.linearIndependent_iff]; intro η hη
  have hcol : mdsVandermondeGen c l *ᵥ η = 0 := by
    ext r
    simpa [Matrix.mulVec, dotProduct, mul_comm] using
      congrFun hη ⟨r.1, Nat.lt_of_lt_of_le r.isLt hl⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mdsVandermondeGen hc)
  have hinv := congrArg ((mdsVandermondeGen c l)⁻¹ *ᵥ ·) hcol
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  exact fun s ↦ congrFun hinv s

private lemma mdsPowerVec_eq_sum_lagrangeBasis {F : Type*} [Field F] {k : ℕ}
    {b : Fin k → F} (hb : Function.Injective b) (x : F) :
    mdsPowerVec k x =
      ∑ i : Fin k, (Lagrange.basis Finset.univ b i).eval x • mdsPowerVec k (b i) := by
  classical
  ext r; simp only [mdsPowerVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hk0 : k = 0
  · subst hk0; exact Fin.elim0 r
  · have hdeg : (Polynomial.X ^ (r : ℕ) : F[X]).degree < ↑(Finset.univ : Finset (Fin k)).card := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]; exact Nat.cast_lt.mpr r.isLt
    have hev := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hb.injOn hdeg)
    rw [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.interpolate_apply,
      ← Polynomial.coe_evalRingHom, map_sum] at hev
    exact hev.trans (Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.coe_evalRingHom, mul_comm])

variable {F : Type*} [Field F] [DecidableEq F]

private lemma annihilatorPoly_image_mul_mem_degreeLT {k l : ℕ} (hl : l ≤ k) {c : Fin l → F}
    (hc : Function.Injective c) (f : Polynomial.degreeLT F (k - l)) :
    annihilatorPoly (Finset.univ.image c) * f.1 ∈ Polynomial.degreeLT F k := by
  have hcardC : (Finset.univ.image c).card = l := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  by_cases hf0 : f.1 = 0
  · simp [hf0]
  · rw [Polynomial.mem_degreeLT, Polynomial.degree_mul, degree_annihilatorPoly, hcardC]
    calc (↑l : WithBot ℕ) + f.1.degree < ↑l + ↑(k - l) :=
          WithBot.add_lt_add_left WithBot.coe_ne_bot (Polynomial.mem_degreeLT.mp f.2)
      _ = ↑k := by rw [← Nat.cast_add, Nat.add_sub_of_le hl]

private lemma mem_span_mdsPowerVec_of_ortho {k l : ℕ} (hl : l ≤ k) {c : Fin l → F}
    (hc : Function.Injective c) {v : Fin k → F}
    (hortho : ∀ f : Polynomial.degreeLT F (k - l),
      Polynomial.degreeLTEquiv F k
        ⟨annihilatorPoly (Finset.univ.image c) * f.1,
          annihilatorPoly_image_mul_mem_degreeLT hl hc f⟩ ⬝ᵥ v = 0) :
    v ∈ Submodule.span F (Set.range fun s : Fin l ↦ mdsPowerVec k (c s)) := by
  set C := Finset.univ.image c
  let φ : Polynomial.degreeLT F (k - l) →ₗ[F] (Fin k → F) :=
    (Polynomial.degreeLTEquiv F k).toLinearMap ∘ₗ
      { toFun := fun f ↦ ⟨annihilatorPoly C * f.1, annihilatorPoly_image_mul_mem_degreeLT hl hc f⟩
        map_add' := fun _ _ ↦ by ext1; simp [mul_add]
        map_smul' := fun _ _ ↦ by ext1; simp }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro f hf0; ext1
    have h0 : annihilatorPoly C * f.1 = 0 :=
      congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff (Polynomial.degreeLTEquiv F k)).mp hf0)
    exact (mul_eq_zero.mp h0).resolve_left (annihilatorPoly_ne_zero C)
  let L : (Fin (k - l) → F) →ₗ[F] (Fin k → F) :=
    φ ∘ₗ (Polynomial.degreeLTEquiv F (k - l)).symm.toLinearMap
  let P : Matrix (Fin (k - l)) (Fin k) F := Matrix.of fun r m ↦ L (Pi.single r 1) m
  have hrow_eq : P.row = fun r ↦ L (Pi.single r 1) := by ext r m; rfl
  have hP_li : LinearIndependent F P.row := by
    rw [hrow_eq]
    simpa [Function.comp_def, Pi.basisFun_apply] using
      (Pi.basisFun F (Fin (k - l))).linearIndependent.map' L
        (LinearMap.ker_eq_bot.mpr
          (hφ_inj.comp (Polynomial.degreeLTEquiv F (k - l)).symm.injective))
  have hker_dim : Module.finrank F (LinearMap.ker (Matrix.mulVecLin P)) = l := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin P)
    rw [← Matrix.rank, Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hP_li,
      Fintype.card_fin, Module.finrank_fin_fun] at hrn; omega
  let SC := Submodule.span F (Set.range fun s : Fin l ↦ mdsPowerVec k (c s))
  have hSC_le : SC ≤ LinearMap.ker (Matrix.mulVecLin P) := by
    rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext r; change P.row r ⬝ᵥ mdsPowerVec k (c s) = 0; rw [hrow_eq]
    change Polynomial.degreeLTEquiv F k ⟨annihilatorPoly C * _, _⟩ ⬝ᵥ mdsPowerVec k (c s) = 0
    rw [degreeLTEquiv_dotProduct_mdsPowerVec, Polynomial.eval_mul,
      eval_annihilatorPoly_eq_zero_iff.mpr (Finset.mem_image_of_mem c (Finset.mem_univ s)),
      zero_mul]
  have hSC_eq : SC = LinearMap.ker (Matrix.mulVecLin P) := by
    refine Submodule.eq_of_le_of_finrank_eq hSC_le ?_
    rw [finrank_span_eq_card (linearIndependent_mdsPowerVec_of_le hl hc), Fintype.card_fin,
      hker_dim]
  change v ∈ SC
  rw [hSC_eq, LinearMap.mem_ker]; ext r; change P.row r ⬝ᵥ v = 0; rw [hrow_eq]
  exact hortho ((Polynomial.degreeLTEquiv F (k - l)).symm (Pi.single r 1))

/-- **Repaired existence of MDS conversion matrices**: for `l ≤ k`, injective point tuples
`a b : Fin k → F` and `c : Fin l → F` whose image finsets `A`, `B` are both disjoint from `C`, if
`mdsVandermondeGen b l = T * mdsVandermondeGen a l` for an invertible `l × l` matrix `T`, then
`M = mdsVandermondeGen a k * Matrix.diagonal (mdsNodalRatio a b c) * (mdsVandermondeGen b k)⁻¹`
satisfies `IsMDSConversionMatrix a b c M`. -/
theorem exists_mdsConversionMatrix {k l : ℕ} (hl : l ≤ k)
    {a b : Fin k → F} {c : Fin l → F}
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c)
    (hAC : Disjoint (Finset.univ.image a) (Finset.univ.image c))
    (hBC : Disjoint (Finset.univ.image b) (Finset.univ.image c))
    (hT : ∃ T : Matrix (Fin l) (Fin l) F,
      IsUnit T ∧ mdsVandermondeGen b l = T * mdsVandermondeGen a l) :
    ∃ M : Matrix (Fin k) (Fin k) F, IsMDSConversionMatrix a b c M := by
  obtain ⟨T, -, hT_eq⟩ := hT
  let θ := mdsNodalRatio a b c
  let M := mdsVandermondeGen a k * Matrix.diagonal θ * (mdsVandermondeGen b k)⁻¹
  have hdetB := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mdsVandermondeGen hb)
  have hM₁ : ∀ i : Fin k, M *ᵥ mdsPowerVec k (b i) = θ i • mdsPowerVec k (a i) := fun i ↦ by
    rw [← mdsVandermondeGen_mulVec_single b k i, ← mdsVandermondeGen_mulVec_single a k i]
    simp only [M, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc _ _ (mdsVandermondeGen b k), Matrix.nonsing_inv_mul _ hdetB,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hdiag : Matrix.diagonal θ *ᵥ Pi.single i (1 : F) = θ i • Pi.single i 1 := by
      ext r; by_cases hri : r = i
      · subst hri; simp
      · simp [Pi.single_eq_of_ne hri]
    rw [hdiag, Matrix.mulVec_smul]
  refine ⟨M, hM₁, ?_⟩
  rcases Nat.lt_or_eq_of_le hl with hl_lt | rfl
  · intro j
    refine mem_span_mdsPowerVec_of_ortho hl hc fun f ↦ ?_
    set A := Finset.univ.image a; set B := Finset.univ.image b; set C := Finset.univ.image c
    have hcardC : C.card = l := by
      rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
    have hMcj : M *ᵥ mdsPowerVec k (c j) =
        ∑ i : Fin k, ((Lagrange.basis Finset.univ b i).eval (c j) * θ i) • mdsPowerVec k (a i) := by
      conv_lhs => rw [mdsPowerVec_eq_sum_lagrangeBasis hb (c j)]
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, hM₁ i, smul_smul]
    rw [hMcj, dotProduct_sum]
    have hcj_mem : c j ∈ C := Finset.mem_image_of_mem c (Finset.mem_univ j)
    have hl_pos : 1 ≤ l := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j
    have hCer_mem : annihilatorPoly (C.erase (c j)) ∈ Polynomial.degreeLT F l := by
      rw [Polynomial.mem_degreeLT, degree_annihilatorPoly, Finset.card_erase_of_mem hcj_mem, hcardC]
      exact Nat.cast_lt.mpr (by omega)
    let hvec : Fin l → F := Polynomial.degreeLTEquiv F l ⟨annihilatorPoly (C.erase (c j)), hCer_mem⟩
    let H : Polynomial.degreeLT F l := (Polynomial.degreeLTEquiv F l).symm (Tᵀ *ᵥ hvec)
    have hH_eval : ∀ i : Fin k,
        (annihilatorPoly (C.erase (c j))).eval (b i) = H.1.eval (a i) := fun i ↦ by
      have hbi : (annihilatorPoly (C.erase (c j))).eval (b i) =
          (hvec ᵥ* mdsVandermondeGen b l) i := by
        rw [← degreeLTEquiv_dotProduct_mdsPowerVec ⟨annihilatorPoly (C.erase (c j)), hCer_mem⟩]
        simp [hvec, Matrix.vecMul, dotProduct]
      have hai : H.1.eval (a i) = ((Tᵀ *ᵥ hvec) ᵥ* mdsVandermondeGen a l) i := by
        rw [← degreeLTEquiv_dotProduct_mdsPowerVec H, LinearEquiv.apply_symm_apply]
        simp [Matrix.vecMul, dotProduct]
      rw [hbi, hai, hT_eq, ← Matrix.vecMul_vecMul]; congr 2; ext s
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    have hterm : ∀ i : Fin k,
        Polynomial.degreeLTEquiv F k
            ⟨annihilatorPoly C * f.1, annihilatorPoly_image_mul_mem_degreeLT hl hc f⟩ ⬝ᵥ
          (((Lagrange.basis Finset.univ b i).eval (c j) * θ i) • mdsPowerVec k (a i)) =
          -(annihilatorPoly B).eval (c j) *
            ((grsNodalUnit ha i : F) * ((H.1 * f.1).eval (a i))) := fun i ↦ by
      rw [dotProduct_smul, smul_eq_mul, degreeLTEquiv_dotProduct_mdsPowerVec, Polynomial.eval_mul,
        eval_lagrangeBasis_eq_div_eval_annihilatorPoly hb.injOn (Finset.mem_univ i)]
      dsimp only [θ]; rw [mdsNodalRatio_def]
      have hai_A : a i ∈ A := Finset.mem_image_of_mem a (Finset.mem_univ i)
      have hbi_B : b i ∈ B := Finset.mem_image_of_mem b (Finset.mem_univ i)
      have hB_ne := eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_erase (b i) B)
      have hA_ne := eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_erase (a i) A)
      have hCa_ne := eval_annihilatorPoly_ne_zero_of_notMem (Finset.disjoint_left.mp hAC hai_A)
      change ((annihilatorPoly (B.erase (b i))).eval (c j) /
          (annihilatorPoly (B.erase (b i))).eval (b i) *
          ((annihilatorPoly ((B ∪ C).erase (b i))).eval (b i) /
            (annihilatorPoly ((A ∪ C).erase (a i))).eval (a i))) *
        ((annihilatorPoly C).eval (a i) * f.1.eval (a i)) = _
      rw [erase_union_eq_of_disjoint hBC hbi_B, erase_union_eq_of_disjoint hAC hai_A,
        annihilatorPoly_union (hBC.mono_left (Finset.erase_subset _ _)),
        annihilatorPoly_union (hAC.mono_left (Finset.erase_subset _ _)),
        Polynomial.eval_mul, Polynomial.eval_mul]
      have hcancel :
          ((annihilatorPoly (B.erase (b i))).eval (c j) /
              (annihilatorPoly (B.erase (b i))).eval (b i) *
              (((annihilatorPoly (B.erase (b i))).eval (b i) * (annihilatorPoly C).eval (b i)) /
                ((annihilatorPoly (A.erase (a i))).eval (a i) * (annihilatorPoly C).eval (a i)))) *
            ((annihilatorPoly C).eval (a i) * f.1.eval (a i)) =
          ((annihilatorPoly C).eval (b i) * (annihilatorPoly (B.erase (b i))).eval (c j)) *
            (((annihilatorPoly (A.erase (a i))).eval (a i))⁻¹ * f.1.eval (a i)) := by
        field_simp [hB_ne, hA_ne, hCa_ne]
      rw [hcancel, eval_annihilatorPoly_mul_eval_erase_eq_neg hbi_B hcj_mem, hH_eval i,
        ← coe_grsNodalUnit_eq_inv_eval_annihilatorPoly ha i, Polynomial.eval_mul]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
    have hp_deg : (H.1 * f.1).degree < ↑(Fintype.card (Fin k) - 1) := by
      rw [Fintype.card_fin]
      by_cases hHf : H.1 * f.1 = 0
      · rw [hHf, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hH0 := left_ne_zero_of_mul hHf; have hf0 := right_ne_zero_of_mul hHf
        have hH_nd :=
          (Polynomial.natDegree_lt_iff_degree_lt hH0).mpr (Polynomial.mem_degreeLT.mp H.2)
        have hf_nd :=
          (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp f.2)
        rw [Polynomial.degree_eq_natDegree hHf, Polynomial.natDegree_mul hH0 hf0]
        exact Nat.cast_lt.mpr (by omega)
    rw [sum_grsNodalUnit_mul_eval_eq_zero ha hp_deg, mul_zero]
  · intro j
    have hdetC := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mdsVandermondeGen hc)
    set w := M *ᵥ mdsPowerVec l (c j)
    let η : Fin l → F := (mdsVandermondeGen c l)⁻¹ *ᵥ w
    have hw : ∑ s : Fin l, η s • mdsPowerVec l (c s) = w := by
      have hmul : mdsVandermondeGen c l *ᵥ η = w := by
        simp only [η, Matrix.mulVec_mulVec]
        rw [Matrix.mul_nonsing_inv _ hdetC, Matrix.one_mulVec]
      rw [← hmul]; ext r; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [← hw]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- **Multi-block conversion-matrix family corollary**: given `l ≤ k`, injective evaluation blocks
`a : Fin ζ → Fin k → F`, and an injective parity locus `c : Fin l → F` disjoint from every `A_i`,
if `mdsVandermondeGen (a i) l = T_i * mdsVandermondeGen (a 0) l` with `IsUnit T_i` for every
`i ≠ 0`, then every `i ≠ 0` admits an `M_i` satisfying `IsMDSConversionMatrix (a 0) (a i) c M_i`.
-/
theorem exists_mdsConversionMatrix_family {ζ k l : ℕ} [NeZero ζ] (hl : l ≤ k)
    {a : Fin ζ → Fin k → F} {c : Fin l → F}
    (ha : ∀ i, Function.Injective (a i)) (hc : Function.Injective c)
    (hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c))
    (hT : ∀ i : Fin ζ, i ≠ 0 → ∃ T : Matrix (Fin l) (Fin l) F,
      IsUnit T ∧ mdsVandermondeGen (a i) l = T * mdsVandermondeGen (a 0) l) :
    ∀ i : Fin ζ, i ≠ 0 → ∃ M : Matrix (Fin k) (Fin k) F,
      IsMDSConversionMatrix (a 0) (a i) c M :=
  fun i hi ↦ exists_mdsConversionMatrix hl (ha 0) (ha i) hc (hAC 0) (hAC i) (hT i hi)

end RepairedLemma

end ErratumAndLemma2_3

/-! ### Multiplicative-coset family of MDS convertible codes over finite fields -/

section CosetConvertibleFamily

private lemma pow_injOn_lt_orderOf {G : Type*} [Group G] {g : G} {a b : ℕ}
    (ha : a < orderOf g) (hb : b < orderOf g) (h : g ^ a = g ^ b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha h.symm (Nat.le_of_not_le hab)).symm
  have hsub : g ^ (b - a) = 1 :=
    mul_left_cancel (a := g ^ a) (by rw [← pow_add, Nat.add_sub_of_le hab, mul_one, h])
  have hzero := Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_iff_pow_eq_one.mpr hsub) (by omega)
  omega

private lemma coset_index_inj {F : Type*} [Field F] {d m s₁ s₂ t₁ t₂ : ℕ} {g₀ : Fˣ}
    (hord : orderOf g₀ = d * m) (hs₁ : s₁ < d) (hs₂ : s₂ < d) (ht₁ : t₁ < m) (ht₂ : t₂ < m)
    (heq : ((g₀ ^ (s₁ + d * t₁) : Fˣ) : F) = ((g₀ ^ (s₂ + d * t₂) : Fˣ) : F)) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have hd_pos : 0 < d := by omega
  have hlt₁ : s₁ + d * t₁ < orderOf g₀ := by
    rw [hord]; calc s₁ + d * t₁ < d + d * t₁ := Nat.add_lt_add_right hs₁ _
      _ = d * (t₁ + 1) := by ring
      _ ≤ d * m := Nat.mul_le_mul_left d ht₁
  have hlt₂ : s₂ + d * t₂ < orderOf g₀ := by
    rw [hord]; calc s₂ + d * t₂ < d + d * t₂ := Nat.add_lt_add_right hs₂ _
      _ = d * (t₂ + 1) := by ring
      _ ≤ d * m := Nat.mul_le_mul_left d ht₂
  have hexp := pow_injOn_lt_orderOf hlt₁ hlt₂ (Units.ext heq)
  have hs : s₁ = s₂ := by
    have hm := congrArg (· % d) hexp
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at hm
  subst hs; exact ⟨rfl, Nat.mul_left_cancel hd_pos (Nat.add_left_cancel hexp)⟩

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def mdsCosetBundled {ζ k lI lF : ℕ}
    (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hlF : lF ≤ min k lI)
    (hdvd : max k lI ∣ Fintype.card F - 1)
    (hcard : (ζ + 1) * max k lI + 1 ≤ Fintype.card F) :
    { L : LinearMergeConvertibleCode F (Fin (k + lI)) (Fin (ζ * k + lF)) k ζ //
      L.IsMDSConvertible ∧ L.writeAccessCost = lF ∧ L.readAccessCost = ζ * lF } := by
  let _ : NeZero ζ := ⟨by omega⟩
  have ⟨hlF_k, hlF_lI⟩ := le_min_iff.mp hlF
  let g₀ : Fˣ := (IsCyclic.exists_generator (α := Fˣ)).choose
  have hg₀_ord : orderOf g₀ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (IsCyclic.exists_generator (α := Fˣ)).choose_spec,
      Nat.card_units, Nat.card_eq_fintype_card]
  let m := max k lI
  have hm_pos : 1 ≤ m := le_trans hk (le_max_left k lI)
  let d := (Fintype.card F - 1) / m
  have hdm : d * m = Fintype.card F - 1 := Nat.div_mul_cancel hdvd
  have hord : orderOf g₀ = d * m := hg₀_ord.trans hdm.symm
  change (ζ + 1) * m + 1 ≤ Fintype.card F at hcard
  have hd_ge : ζ + 1 ≤ d :=
    Nat.le_of_mul_le_mul_right (show (ζ + 1) * m ≤ d * m by rw [hdm]; omega) hm_pos
  let a : Fin ζ → Fin k → F := fun i j ↦ ((g₀ ^ (i.1 + d * j.1) : Fˣ) : F)
  let c : Fin lF → F := fun r ↦ ((g₀ ^ (ζ + d * r.1) : Fˣ) : F)
  let b : Fin (lI - lF) → F := fun u ↦ ((g₀ ^ (ζ + d * (lF + u.1)) : Fˣ) : F)
  have ha : ∀ i, Function.Injective (a i) := fun i j₁ j₂ h ↦ Fin.ext <|
    (coset_index_inj hord (by omega) (by omega) (lt_of_lt_of_le j₁.isLt (le_max_left k lI))
      (lt_of_lt_of_le j₂.isLt (le_max_left k lI)) h).2
  have hc : Function.Injective c := fun r₁ r₂ h ↦ Fin.ext <|
    (coset_index_inj hord (by omega) (by omega)
      (lt_of_lt_of_le r₁.isLt (hlF_k.trans (le_max_left k lI)))
      (lt_of_lt_of_le r₂.isLt (hlF_k.trans (le_max_left k lI))) h).2
  have hb : Function.Injective b := fun u₁ u₂ h ↦ Fin.ext <| Nat.add_left_cancel <|
    (coset_index_inj hord (by omega) (by omega)
      (lt_of_lt_of_le (by omega) (le_max_right k lI))
      (lt_of_lt_of_le (by omega) (le_max_right k lI)) h).2
  have hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)) :=
    fun i₁ i₂ hij ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hx₁; obtain ⟨j₂, -, heq⟩ := Finset.mem_image.mp hx₂
      exact hij (Fin.ext (coset_index_inj hord (by omega) (by omega)
        (lt_of_lt_of_le j₁.isLt (le_max_left k lI))
        (lt_of_lt_of_le j₂.isLt (le_max_left k lI)) heq.symm).1)
  have hAC : ∀ i, Disjoint (Finset.univ.image (a i)) (Finset.univ.image c) :=
    fun i ↦ Finset.disjoint_left.mpr fun _ hxA hxC ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxA; obtain ⟨r, -, heq⟩ := Finset.mem_image.mp hxC
      have hs := (coset_index_inj hord (by omega) (by omega)
        (lt_of_lt_of_le j.isLt (le_max_left k lI))
        (lt_of_lt_of_le r.isLt (hlF_k.trans (le_max_left k lI))) heq.symm).1
      omega
  have hBA₀ : Disjoint (Finset.univ.image b) (Finset.univ.image (a 0)) :=
    Finset.disjoint_left.mpr fun _ hxB hxA ↦ by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hxB; obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hxA
      have hs := (coset_index_inj hord (by omega) (by omega)
        (lt_of_lt_of_le (by omega) (le_max_right k lI))
        (lt_of_lt_of_le j.isLt (le_max_left k lI)) heq.symm).1
      exact absurd hs (by simp; omega)
  have hBC : Disjoint (Finset.univ.image b) (Finset.univ.image c) :=
    Finset.disjoint_left.mpr fun _ hxB hxC ↦ by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hxB; obtain ⟨r, -, heq⟩ := Finset.mem_image.mp hxC
      have ht := (coset_index_inj hord (by omega) (by omega)
        (lt_of_lt_of_le (by omega) (le_max_right k lI))
        (lt_of_lt_of_le r.isLt (hlF_k.trans (le_max_left k lI))) heq.symm).2
      omega
  have hT : ∀ i : Fin ζ, i ≠ 0 → ∃ T : Matrix (Fin lF) (Fin lF) F,
      IsUnit T ∧ mdsVandermondeGen (a i) lF = T * mdsVandermondeGen (a 0) lF := fun i _ ↦
    ⟨Matrix.diagonal fun r : Fin lF ↦ ((g₀ : F) ^ i.1) ^ (r : ℕ),
      Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun r ↦
        isUnit_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ (Units.ne_zero g₀)))),
      by ext r j; rw [Matrix.diagonal_mul, mdsVandermondeGen_apply, mdsVandermondeGen_apply]
         have hai : a i j = (g₀ : F) ^ i.1 * a 0 j := by simp [a, pow_add]
         rw [hai, mul_pow]⟩
  have hMex := exists_mdsConversionMatrix_family hlF_k ha hc hAC hT
  let M : Fin ζ → Matrix (Fin k) (Fin k) F := fun i ↦ if hi : i = 0 then 1 else (hMex i hi).choose
  have hM : ∀ i : Fin ζ, i ≠ 0 → IsMDSConversionMatrix (a 0) (a i) c (M i) :=
    fun i hi ↦ by simpa [M, hi] using (hMex i hi).choose_spec
  let eI : Fin (k + lI) ≃ (Fin k ⊕ Fin lF) ⊕ Fin (lI - lF) :=
    (finCongr (by omega : k + lI = (k + lF) + (lI - lF))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))
  let eF : Fin (ζ * k + lF) ≃ (Fin ζ × Fin k) ⊕ Fin lF :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (mergeIndexEquiv ζ k).symm (Equiv.refl _))
  have ⟨_, hMDS, _, _⟩ :=
    mdsConstructionII_isMDSConvertible_and_costs hζ hk hlF_lI ha hc hb hA hAC hBA₀ hBC M hM
  refine ⟨(mdsConstructionII ha hc hb hA hAC hBA₀ hBC M hM).reindex eI eF, ?_, ?_, ?_⟩
  · simpa using hMDS
  · simp
  · simp

/-- **Explicit multiplicative-coset `[k + lI, k; ζ * k + lF, ζ * k]` MDS convertible code** over a
finite field `F` whenever `max k lI ∣ Fintype.card F - 1` and
`(ζ + 1) * max k lI + 1 ≤ Fintype.card F`. -/
noncomputable def mdsCosetConvertibleCode {ζ k lI lF : ℕ}
    (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hlF : lF ≤ min k lI)
    (hdvd : max k lI ∣ Fintype.card F - 1)
    (hcard : (ζ + 1) * max k lI + 1 ≤ Fintype.card F) :
    LinearMergeConvertibleCode F (Fin (k + lI)) (Fin (ζ * k + lF)) k ζ :=
  (mdsCosetBundled hζ hk hlF hdvd hcard).1

/-- **Multiplicative-coset MDS convertible code theorem**: for `2 ≤ ζ`, `1 ≤ k`,
`lF ≤ min k lI`, `max k lI ∣ Fintype.card F - 1`, and `(ζ + 1) * max k lI + 1 ≤ Fintype.card F`,
`mdsCosetConvertibleCode` is a `[k + lI, k; ζ * k + lF, ζ * k]` MDS convertible code over `F` with
write access cost `lF`, read access cost `ζ * lF`, and optimal access cost. -/
theorem mdsCosetConvertibleCode_isMDSConvertible_and_costs {ζ k lI lF : ℕ}
    (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hlF : lF ≤ min k lI)
    (hdvd : max k lI ∣ Fintype.card F - 1)
    (hcard : (ζ + 1) * max k lI + 1 ≤ Fintype.card F) :
    let L := mdsCosetConvertibleCode hζ hk hlF hdvd hcard
    L.IsMDSConvertible ∧ L.writeAccessCost = lF ∧ L.readAccessCost = ζ * lF ∧
      L.toMergeConvertibleCode.HasOptimalMDSAccessCost := by
  obtain ⟨hMDS, hw, hr⟩ := (mdsCosetBundled hζ hk hlF hdvd hcard).2
  exact ⟨hMDS, hw, hr,
    hMDS.hasOptimalMDSAccessCost_of_costs_eq (by simp) (le_min_iff.mp hlF).1 hw hr⟩

end CosetConvertibleFamily

/-! ### Concrete `(6, 4; 10, 8)` MDS convertible code over `ZMod 19` -/

section Example2_1

local instance instFactPrimeNineteenMDS : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Information evaluation block `A = ![1, 8, 7, 18]` over `ZMod 19`. -/
def mdsExampleA : Fin 4 → ZMod 19 := ![1, 8, 7, 18]

/-- Second information evaluation block `B = ![2, 16, 14, 17]` over `ZMod 19`. -/
def mdsExampleB : Fin 4 → ZMod 19 := ![2, 16, 14, 17]

/-- Parity evaluation block `C = ![4, 9]` over `ZMod 19`. -/
def mdsExampleC : Fin 2 → ZMod 19 := ![4, 9]

/-- Explicit nodal ratio vector `θ = ![11, 3, 3, 6]` over `ZMod 19`. -/
def mdsExampleTheta : Fin 4 → ZMod 19 := ![11, 3, 3, 6]

/-- Explicit `4 × 4` conversion matrix `M` over `ZMod 19` for `mdsExampleA`, `mdsExampleB`, and
`mdsExampleC`. -/
def mdsExampleMatrix : Matrix (Fin 4) (Fin 4) (ZMod 19) :=
  Matrix.of ![![0, 16, 14, 7], ![1, 17, 17, 17], ![16, 16, 10, 7], ![1, 6, 17, 15]]

/-- The nodal weight ratio `mdsNodalRatio mdsExampleA mdsExampleB mdsExampleC` equals
`![11, 3, 3, 6]`. -/
theorem mdsNodalRatio_mdsExample :
    mdsNodalRatio mdsExampleA mdsExampleB mdsExampleC = mdsExampleTheta := by
  ext j; rw [mdsNodalRatio_eq_prod_div_prod]
  fin_cases j <;> simp only [mdsExampleA, mdsExampleB, mdsExampleC, mdsExampleTheta] <;>
    rw [div_eq_iff (by decide)] <;> decide

/-- `mdsExampleMatrix` equals `A^{(4)} * diag(θ) * (B^{(4)})⁻¹` over `ZMod 19`. -/
theorem mdsExampleMatrix_eq_vandermonde_mul :
    mdsExampleMatrix =
      mdsVandermondeGen mdsExampleA 4 * Matrix.diagonal mdsExampleTheta *
        (mdsVandermondeGen mdsExampleB 4)⁻¹ := by
  have hb_inj : Function.Injective mdsExampleB := by decide
  have hdetB := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mdsVandermondeGen hb_inj)
  have hmul : mdsExampleMatrix * mdsVandermondeGen mdsExampleB 4 =
      mdsVandermondeGen mdsExampleA 4 * Matrix.diagonal mdsExampleTheta := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mdsVandermondeGen_apply, mdsExampleMatrix,
      mdsExampleA, mdsExampleB, mdsExampleTheta, Matrix.of_apply]
    revert i j; decide
  calc mdsExampleMatrix
      = mdsExampleMatrix * (mdsVandermondeGen mdsExampleB 4 *
          (mdsVandermondeGen mdsExampleB 4)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdetB, Matrix.mul_one]
    _ = mdsExampleMatrix * mdsVandermondeGen mdsExampleB 4 *
          (mdsVandermondeGen mdsExampleB 4)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = mdsVandermondeGen mdsExampleA 4 * Matrix.diagonal mdsExampleTheta *
          (mdsVandermondeGen mdsExampleB 4)⁻¹ := by rw [hmul]

/-- `mdsExampleMatrix` satisfies `IsMDSConversionMatrix mdsExampleA mdsExampleB mdsExampleC`. -/
theorem isMDSConversionMatrix_mdsExample :
    IsMDSConversionMatrix mdsExampleA mdsExampleB mdsExampleC mdsExampleMatrix := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [congrFun mdsNodalRatio_mdsExample j]
    ext r
    simp only [Matrix.mulVec, dotProduct, mdsPowerVec_apply, Pi.smul_apply, smul_eq_mul,
      mdsExampleMatrix, mdsExampleA, mdsExampleB, mdsExampleTheta, Matrix.of_apply]
    revert j r; decide
  · rw [Submodule.mem_span_range_iff_exists_fun]
    fin_cases j
    · refine ⟨![13, 1], ?_⟩; ext r
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, mdsPowerVec_apply, mdsExampleMatrix, mdsExampleC, Matrix.of_apply]
      revert r; decide
    · refine ⟨![18, 17], ?_⟩; ext r
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, mdsPowerVec_apply, mdsExampleMatrix, mdsExampleC, Matrix.of_apply]
      revert r; decide

private lemma mdsExample_ha : ∀ i : Fin 2, Function.Injective (![mdsExampleA, mdsExampleB] i) := by
  intro i; fin_cases i <;> decide

private lemma mdsExample_hA :
    Pairwise fun i₁ i₂ : Fin 2 ↦
      Disjoint (Finset.univ.image (![mdsExampleA, mdsExampleB] i₁))
        (Finset.univ.image (![mdsExampleA, mdsExampleB] i₂)) := by
  intro i₁ i₂ hij; fin_cases i₁ <;> fin_cases i₂
  · exact (hij rfl).elim
  · decide
  · decide
  · exact (hij rfl).elim

private lemma mdsExample_hAC :
    ∀ i : Fin 2, Disjoint (Finset.univ.image (![mdsExampleA, mdsExampleB] i))
      (Finset.univ.image mdsExampleC) := by
  intro i; fin_cases i <;> decide

private lemma mdsExample_hM :
    ∀ i : Fin 2, i ≠ 0 → IsMDSConversionMatrix (![mdsExampleA, mdsExampleB] 0)
      (![mdsExampleA, mdsExampleB] i) mdsExampleC ((fun _ : Fin 2 ↦ mdsExampleMatrix) i) := by
  intro i hi; fin_cases i
  · exact (hi rfl).elim
  · exact isMDSConversionMatrix_mdsExample

/-- Concrete `[6, 4; 10, 8]` linear MDS convertible code over `ZMod 19` built from `mdsExampleA`,
`mdsExampleB`, `mdsExampleC`, and `mdsExampleMatrix`. -/
noncomputable def mdsExampleConvertibleCode :
    LinearMergeConvertibleCode (ZMod 19) (Fin 6) (Fin 10) 4 2 :=
  (mdsConstructionI mdsExample_ha (by decide : Function.Injective mdsExampleC)
    mdsExample_hA mdsExample_hAC (fun _ ↦ mdsExampleMatrix) mdsExample_hM).reindex
      (finSumFinEquiv (m := 4) (n := 2)).symm
      ((finSumFinEquiv (m := 2 * 4) (n := 2)).symm.trans
        (Equiv.sumCongr (mergeIndexEquiv 2 4).symm (Equiv.refl (Fin 2))))

/-- `mdsExampleConvertibleCode` is a `[6, 4; 10, 8]` MDS convertible code over `ZMod 19` with write
access cost `2`, read access cost `4`, and optimal access cost. -/
theorem mdsExampleConvertibleCode_isMDSConvertible_and_costs :
    mdsExampleConvertibleCode.IsMDSConvertible ∧
      mdsExampleConvertibleCode.writeAccessCost = 2 ∧
      mdsExampleConvertibleCode.readAccessCost = 4 ∧
      mdsExampleConvertibleCode.toMergeConvertibleCode.HasOptimalMDSAccessCost := by
  have ⟨hMDS, _, _⟩ := mdsConstructionI_isMDSConvertible_and_costs (by omega : 2 ≤ 2)
    (by omega : 1 ≤ 4) mdsExample_ha (by decide : Function.Injective mdsExampleC)
    mdsExample_hA mdsExample_hAC (fun _ ↦ mdsExampleMatrix) mdsExample_hM
  have hMDS' : mdsExampleConvertibleCode.IsMDSConvertible := by
    simpa [mdsExampleConvertibleCode] using hMDS
  have hw' : mdsExampleConvertibleCode.writeAccessCost = 2 := by simp [mdsExampleConvertibleCode]
  have hr' : mdsExampleConvertibleCode.readAccessCost = 4 := by simp [mdsExampleConvertibleCode]
  exact ⟨hMDS', hw', hr',
    hMDS'.hasOptimalMDSAccessCost_of_costs_eq (by decide) (by omega) hw' hr'⟩

end Example2_1

end Papers.arxiv_2308_06802
