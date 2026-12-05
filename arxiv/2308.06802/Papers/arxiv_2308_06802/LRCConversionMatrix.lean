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

public import Papers.arxiv_2308_06802.MDSConstruction

/-!
# Good-Polynomial Evaluation Properties and LRC Conversion Matrices

This module establishes the bivariate evaluation-vector properties from the paper's appendix and
develops the algebraic conversion-matrix interface for locally repairable convertible codes (LRCCs)
under standard Lean axioms:

* Block-tuple bridge `isGoodPoly_of_block_tuples` and block-value map `lrcBlockVal`, proving
  automatic injectivity of block values `g(A_i)` across pairwise disjoint `(r + 1)`-tuples.
* Bivariate evaluation linear independence, Lagrange interpolation expansion, and block Vandermonde
  vanishing (`goodPolyEvalVec_properties`).
* Coefficient-space linear endomorphisms `lrcPolyTransform` on `goodPolySubmodule g k r`, block
  nodal weight ratios `lrcNodalRatio`, and the LRC conversion matrix predicate
  `IsLRCConversionMatrix`.

## Main declarations

* `Papers.arxiv_2308_06802.lrcBlockVal`,
  `Papers.arxiv_2308_06802.isGoodPoly_of_block_tuples`,
  `Papers.arxiv_2308_06802.injective_lrcBlockVal`: block-value map and good-polynomial bridges.
* `Papers.arxiv_2308_06802.goodPolyEvalVec_properties`: linear independence, bivariate Lagrange
  expansion, and block Vandermonde vanishing for `{x^s g(x)^t}`.
* `Papers.arxiv_2308_06802.lrcPolyTransform`, `Papers.arxiv_2308_06802.eval_lrcPolyTransform`:
  linear transformations on `goodPolySubmodule g k r` and pointwise evaluation identity.
* `Papers.arxiv_2308_06802.lrcNodalRatio`, `Papers.arxiv_2308_06802.IsLRCConversionMatrix`,
  `Papers.arxiv_2308_06802.isLRCConversionMatrix_one`: block nodal weight ratios and conversion
  matrix conditions for Tamo–Barg LRCCs.

## Source correspondence

* Xiangliang Kong, *Locally repairable convertible codes with optimal access costs*,
  `arXiv:2308.06802` (`main.tex`):
  `\label{rmk3-2}`, `\label{eqa-1-2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06802

open Polynomial TauCeti InformationTheory
open scoped Matrix

/-! ### Block-value map, good-polynomial tuple bridges, and bivariate evaluation properties -/

section BlockTuplesAndAppendixA

variable {F : Type*} [Field F]

/-- Constant value `g(A_i) = g.eval (a i 0)` of `g : F[X]` on the `i`-th `(r + 1)`-tuple `a i`. -/
def lrcBlockVal {κ : Type*} {r : ℕ} (g : F[X]) (a : κ → Fin (r + 1) → F) (i : κ) : F :=
  g.eval (a i 0)

/-- Explicit evaluation formula for `lrcBlockVal`. -/
theorem lrcBlockVal_def {κ : Type*} {r : ℕ} (g : F[X]) (a : κ → Fin (r + 1) → F) (i : κ) :
    lrcBlockVal g a i = g.eval (a i 0) := (rfl)

@[simp, grind =]
theorem lrcBlockVal_apply {κ : Type*} {r : ℕ} (g : F[X]) (a : κ → Fin (r + 1) → F) (i : κ) :
    lrcBlockVal g a i = g.eval (a i 0) := (rfl)

/-- Pairwise disjoint injective `(r + 1)`-tuples `a : κ → Fin (r + 1) → F` on each of which
`g : F[X]` (`g.natDegree = r + 1`) is constant define a good polynomial `IsGoodPoly`. -/
theorem isGoodPoly_of_block_tuples {κ : Type*} [DecidableEq F] {r : ℕ} {g : F[X]}
    (hg_deg : g.natDegree = r + 1) {a : κ → Fin (r + 1) → F}
    (ha : ∀ i, Function.Injective (a i))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hg_const : ∀ i j, g.eval (a i j) = g.eval (a i 0)) :
    IsGoodPoly (fun i ↦ Finset.univ.image (a i)) r g where
  natDegree_eq := hg_deg
  card_block i := by
    rw [Finset.card_image_of_injective _ (ha i), Finset.card_univ, Fintype.card_fin]
  pairwiseDisjoint := hdisj
  const_on_block i x hx y hy := by
    obtain ⟨jx, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨jy, -, rfl⟩ := Finset.mem_image.mp hy
    rw [hg_const i jx, hg_const i jy]

/-- Under `isGoodPoly_of_block_tuples`, the block-value map `lrcBlockVal g a` is injective. -/
theorem injective_lrcBlockVal {κ : Type*} [DecidableEq F] {r : ℕ} {g : F[X]}
    (hg_deg : g.natDegree = r + 1) {a : κ → Fin (r + 1) → F}
    (ha : ∀ i, Function.Injective (a i))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hg_const : ∀ i j, g.eval (a i j) = g.eval (a i 0)) :
    Function.Injective (lrcBlockVal g a) := by
  have hg := isGoodPoly_of_block_tuples hg_deg ha hdisj hg_const
  have heq : lrcBlockVal g a = hg.blockVal := funext fun i ↦
    (hg.blockVal_eq_eval (Finset.mem_image_of_mem (a i) (Finset.mem_univ 0))).symm
  exact heq ▸ hg.injective_blockVal

/-- **Properties of bivariate good-polynomial evaluation vectors (`{x^s g(x)^t}`)**: for pairwise
disjoint `(r + 1)`-tuples `a : Fin k → Fin (r + 1) → F` on which `g` (`deg g = r + 1`) is constant,
the `k * r` punctured-block evaluation vectors `a_{i,j}` (`(i, j) ∈ Fin k × Fin r`) are linearly
independent over `F`, expand any `goodPolyEvalVec g k r c` via tensor-product Lagrange weights, and
satisfy the `((k - 1) * r) × r` block Vandermonde vanishing identity. -/
theorem goodPolyEvalVec_properties [DecidableEq F] {k r : ℕ} {g : F[X]}
    (hg_deg : g.natDegree = r + 1) {a : Fin k → Fin (r + 1) → F}
    (ha : ∀ i, Function.Injective (a i))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hg_const : ∀ i j, g.eval (a i j) = g.eval (a i 0)) :
    let aTilde : Fin k → Fin r → F := fun i j ↦ a i j.castSucc
    let gVal : Fin k → F := lrcBlockVal g a
    LinearIndependent F (fun ij : Fin k × Fin r ↦ goodPolyEvalVec g k r (aTilde ij.1 ij.2)) ∧
      (∀ c : F,
        goodPolyEvalVec g k r c =
          ∑ ij : Fin k × Fin r,
            (((annihilatorPoly ((Finset.univ.image gVal).erase (gVal ij.1))).eval (g.eval c) /
                (annihilatorPoly ((Finset.univ.image gVal).erase (gVal ij.1))).eval (gVal ij.1)) *
              ((annihilatorPoly
                  ((Finset.univ.image (aTilde ij.1)).erase (aTilde ij.1 ij.2))).eval c /
                (annihilatorPoly
                  ((Finset.univ.image (aTilde ij.1)).erase (aTilde ij.1 ij.2))).eval
                    (aTilde ij.1 ij.2))) •
              goodPolyEvalVec g k r (aTilde ij.1 ij.2)) ∧
      blockVandermondeMatrix aTilde gVal * blockVandermondeInvCol aTilde gVal = 0 := by
  intro aTilde gVal
  have haT : ∀ i, Function.Injective (aTilde i) :=
    fun i _ _ h ↦ Fin.castSucc_inj.mp (ha i h)
  have hgV : Function.Injective gVal := injective_lrcBlockVal hg_deg ha hA hg_const
  have hga : ∀ i j, g.eval (aTilde i j) = gVal i := fun i j ↦ hg_const i j.castSucc
  exact ⟨linearIndependent_goodPolyEvalVec haT hgV hga,
    goodPolyEvalVec_eq_sum_bivariate_lagrange haT hgV hga,
    blockVandermondeMatrix_mul_blockVandermondeInvCol haT hgV⟩

end BlockTuplesAndAppendixA

/-! ### Coefficient-space polynomial transformations and LRC conversion matrices -/

section PolyTransformAndConversionMatrix

variable {F : Type*} [Field F]

/-- Linear endomorphism `M(f)` on `goodPolySubmodule g k r` sending `f` with coefficient vector
`v_f = (goodPolyBasis hg k).repr f` to the polynomial with coefficient vector `v_f ᵥ* M`
(`Mᵀ *ᵥ v_f`). -/
noncomputable def lrcPolyTransform {g : F[X]} {k r : ℕ} (hg : g.natDegree = r + 1)
    (M : Matrix (Fin r × Fin k) (Fin r × Fin k) F) :
    goodPolySubmodule g k r →ₗ[F] goodPolySubmodule g k r :=
  (goodPolyBasis hg k).repr.symm.toLinearMap ∘ₗ
    (Finsupp.linearEquivFunOnFinite F F (Fin r × Fin k)).symm.toLinearMap ∘ₗ
    Matrix.mulVecLin Mᵀ ∘ₗ
    (Finsupp.linearEquivFunOnFinite F F (Fin r × Fin k)).toLinearMap ∘ₗ
    (goodPolyBasis hg k).repr.toLinearMap

/-- Explicit composition formula for `lrcPolyTransform`. -/
theorem lrcPolyTransform_def {g : F[X]} {k r : ℕ} (hg : g.natDegree = r + 1)
    (M : Matrix (Fin r × Fin k) (Fin r × Fin k) F) :
    lrcPolyTransform hg M =
      (goodPolyBasis hg k).repr.symm.toLinearMap ∘ₗ
        (Finsupp.linearEquivFunOnFinite F F (Fin r × Fin k)).symm.toLinearMap ∘ₗ
        Matrix.mulVecLin Mᵀ ∘ₗ
        (Finsupp.linearEquivFunOnFinite F F (Fin r × Fin k)).toLinearMap ∘ₗ
        (goodPolyBasis hg k).repr.toLinearMap := (rfl)

@[simp, grind =]
theorem coe_goodPolyBasis_repr_lrcPolyTransform {g : F[X]} {k r : ℕ} (hg : g.natDegree = r + 1)
    (M : Matrix (Fin r × Fin k) (Fin r × Fin k) F) (f : goodPolySubmodule g k r) :
    ⇑((goodPolyBasis hg k).repr (lrcPolyTransform hg M f)) =
      Mᵀ *ᵥ ⇑((goodPolyBasis hg k).repr f) := by
  rw [lrcPolyTransform_def]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, Matrix.mulVecLin_transpose, Matrix.mulVec_transpose]
  rfl

@[simp]
theorem lrcPolyTransform_one {g : F[X]} {k r : ℕ} (hg : g.natDegree = r + 1)
    (f : goodPolySubmodule g k r) :
    lrcPolyTransform hg (1 : Matrix (Fin r × Fin k) (Fin r × Fin k) F) f = f := by
  apply (goodPolyBasis hg k).repr.injective
  apply (Finsupp.linearEquivFunOnFinite F F (Fin r × Fin k)).injective
  change ⇑((goodPolyBasis hg k).repr (lrcPolyTransform hg 1 f)) = ⇑((goodPolyBasis hg k).repr f)
  rw [coe_goodPolyBasis_repr_lrcPolyTransform, Matrix.transpose_one, Matrix.one_mulVec]

/-- Pointwise evaluation identity `(lrcPolyTransform hg M f).1.eval x = v_f ⬝ᵥ (M *ᵥ evalVec x)`. -/
@[grind =]
theorem eval_lrcPolyTransform {g : F[X]} {k r : ℕ} (hg : g.natDegree = r + 1)
    (M : Matrix (Fin r × Fin k) (Fin r × Fin k) F) (f : goodPolySubmodule g k r) (x : F) :
    (lrcPolyTransform hg M f).1.eval x =
      ⇑((goodPolyBasis hg k).repr f) ⬝ᵥ (M *ᵥ goodPolyEvalVec g k r x) := by
  rw [← goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg k (lrcPolyTransform hg M f).2 x,
    Subtype.coe_eta, coe_goodPolyBasis_repr_lrcPolyTransform, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec]

section DecidableField

variable [DecidableEq F]

/-- Block-value nodal weight ratio
`θ_i = h_{(G₂ ∪ G₀) \ {g(B_i)}}(g(B_i)) / h_{(G₁ ∪ G₀) \ {g(A_i)}}(g(A_i))` comparing `g`-block
values on `b` against `a` with parity blocks `c`. -/
noncomputable def lrcNodalRatio {k l r : ℕ} (g : F[X])
    (a b : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F) (i : Fin k) : F :=
  mdsNodalRatio (lrcBlockVal g a) (lrcBlockVal g b) (lrcBlockVal g c) i

/-- Explicit `annihilatorPoly` quotient formula for `lrcNodalRatio`. -/
theorem lrcNodalRatio_def {k l r : ℕ} (g : F[X])
    (a b : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F) (i : Fin k) :
    lrcNodalRatio g a b c i =
      (annihilatorPoly
        ((Finset.univ.image (lrcBlockVal g b) ∪ Finset.univ.image (lrcBlockVal g c)).erase
          (lrcBlockVal g b i))).eval (lrcBlockVal g b i) /
      (annihilatorPoly
        ((Finset.univ.image (lrcBlockVal g a) ∪ Finset.univ.image (lrcBlockVal g c)).erase
          (lrcBlockVal g a i))).eval (lrcBlockVal g a i) :=
  mdsNodalRatio_def (lrcBlockVal g a) (lrcBlockVal g b) (lrcBlockVal g c) i

/-- `lrcNodalRatio` equals `mdsNodalRatio` applied to the block-value tuples `lrcBlockVal`. -/
theorem lrcNodalRatio_eq_mdsNodalRatio {k l r : ℕ} (g : F[X])
    (a b : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F) :
    lrcNodalRatio g a b c =
      mdsNodalRatio (lrcBlockVal g a) (lrcBlockVal g b) (lrcBlockVal g c) := (rfl)

/-- Every block-value nodal weight ratio `lrcNodalRatio g a b c i` is nonzero in `F`. -/
theorem lrcNodalRatio_ne_zero {k l r : ℕ} (g : F[X])
    (a b : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F) (i : Fin k) :
    lrcNodalRatio g a b c i ≠ 0 :=
  mdsNodalRatio_ne_zero _ _ _ i

@[simp]
theorem lrcNodalRatio_self {k l r : ℕ} (g : F[X])
    (a : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F) (i : Fin k) :
    lrcNodalRatio g a a c i = 1 :=
  mdsNodalRatio_self _ _ i

/-- `IsLRCConversionMatrix g a b c M` states that `M : Matrix (Fin r × Fin k) (Fin r × Fin k) F`
maps every information evaluation vector `goodPolyEvalVec g k r (b i j)`
(`(i, j) ∈ Fin k × Fin (r + 1)`) to `lrcNodalRatio g a b c i • goodPolyEvalVec g k r (a i j)` and
maps every punctured parity evaluation vector `goodPolyEvalVec g k r (c i j.castSucc)`
(`(i, j) ∈ Fin l × Fin r`) into the span of `{goodPolyEvalVec g k r (c i' j'.castSucc) |
(i', j') ∈ Fin l × Fin r}`. -/
def IsLRCConversionMatrix {k l r : ℕ} (g : F[X])
    (a b : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F)
    (M : Matrix (Fin r × Fin k) (Fin r × Fin k) F) : Prop :=
  (∀ (i : Fin k) (j : Fin (r + 1)),
    M *ᵥ goodPolyEvalVec g k r (b i j) =
      lrcNodalRatio g a b c i • goodPolyEvalVec g k r (a i j)) ∧
  (∀ (i : Fin l) (j : Fin r),
    M *ᵥ goodPolyEvalVec g k r (c i j.castSucc) ∈
      Submodule.span F
        (Set.range fun p : Fin l × Fin r ↦ goodPolyEvalVec g k r (c p.1 p.2.castSucc)))

/-- Defining conjunction for `IsLRCConversionMatrix`. -/
theorem isLRCConversionMatrix_def {k l r : ℕ} (g : F[X])
    (a b : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F)
    (M : Matrix (Fin r × Fin k) (Fin r × Fin k) F) :
    IsLRCConversionMatrix g a b c M ↔
      (∀ (i : Fin k) (j : Fin (r + 1)),
        M *ᵥ goodPolyEvalVec g k r (b i j) =
          lrcNodalRatio g a b c i • goodPolyEvalVec g k r (a i j)) ∧
      (∀ (i : Fin l) (j : Fin r),
        M *ᵥ goodPolyEvalVec g k r (c i j.castSucc) ∈
          Submodule.span F
            (Set.range fun p : Fin l × Fin r ↦
              goodPolyEvalVec g k r (c p.1 p.2.castSucc))) := Iff.rfl

@[grind =]
theorem isLRCConversionMatrix_iff {k l r : ℕ} {g : F[X]}
    {a b : Fin k → Fin (r + 1) → F} {c : Fin l → Fin (r + 1) → F}
    {M : Matrix (Fin r × Fin k) (Fin r × Fin k) F} :
    IsLRCConversionMatrix g a b c M ↔
      (∀ (i : Fin k) (j : Fin (r + 1)),
        M *ᵥ goodPolyEvalVec g k r (b i j) =
          lrcNodalRatio g a b c i • goodPolyEvalVec g k r (a i j)) ∧
      (∀ (i : Fin l) (j : Fin r),
        M *ᵥ goodPolyEvalVec g k r (c i j.castSucc) ∈
          Submodule.span F
            (Set.range fun p : Fin l × Fin r ↦
              goodPolyEvalVec g k r (c p.1 p.2.castSucc))) := Iff.rfl

@[simp]
theorem isLRCConversionMatrix_one {k l r : ℕ} (g : F[X])
    (a : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F) :
    IsLRCConversionMatrix g a a c 1 :=
  ⟨fun i j ↦ by rw [Matrix.one_mulVec, lrcNodalRatio_self, one_smul],
   fun i j ↦ by rw [Matrix.one_mulVec]; exact Submodule.subset_span ⟨(i, j), rfl⟩⟩

end DecidableField

end PolyTransformAndConversionMatrix

end Papers.arxiv_2308_06802
