module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13342.BouquetGenus
public import Papers.arxiv_2308_13342.ClassicalCriticalGroupExt

import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
import Mathlib.Combinatorics.Graph.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Bond

/-!
# The Critical Group of a Combinatorial Map, Duality Invariance, and Classical Connections

Formalization of Sections 3, 4 (concluding theorems), and 5 of Criel Merino, Iain Moffatt, and
Steven Noble, *The critical group of a combinatorial map* (`arXiv:2308.13342v2`), under standard
Lean axioms:

1. **Smith-form / unimodular pivot invariance & well-definedness (`\label{lem:smith}`,
   `\label{adhk}`)**: `exists_unimodular_mul_bouquetInterlacePivot_add_one`,
   `rowCokernelBouquetInterlacePivotEquiv`, `rowSpan_interlaceMatrix_add_one_eq`, and
   `rowCokernelInterlaceAddOneEquiv`.
2. **Definition of the critical group `K(M)` (`\label{dcrit}`)**: `interlaceRowSpan`,
   `interlaceCriticalGroup`, `mapCriticalGroup`, `mapCriticalGroupEquivInterlaceCokernel`,
   `mapCriticalGroupEquivPiComponent`, and `Iso.mapCriticalGroupEquiv`.
3. **Partial-dual, geometric-dual, and mirror invariance (`\label{dualiso}`,
   `\label{thm:planarsame}`)**: `mapCriticalGroupPartialDualEquiv`,
   `mapCriticalGroupChmutovDualEquiv`, and `mapCriticalGroupMirrorMapEquiv`.
4. **Connections with the classical critical group (`\label{sec:connections}`)**:
   - Fundamental cocycle row theorem (`\label{lem:remarksbefore}`):
     `interlaceMatrix_add_one_row_eq_signedFundCocycleVec`.
   - Plane-map equivalence (`\label{prop:plane}`):
     `IsPlaneMap.interlaceMatrix_add_one_eq_signedCycleCocycleMatrix` and
     `IsPlaneMap.mapCriticalGroupEquivClassical`.
   - Bouchet delta-matroid fundamental circuit remark (§5 Remark):
     `bouchetFundCircuitPair` and `support_interlaceMatrix_add_one_row_eq_bouchetFundCircuit`.
   - Block decomposition & topological perturbation presentation (`\label{thm:pet}`):
     `interlaceMatrix_add_one_submatrix_sumCompl`, `isPrincipallyUnimodular_cotreeSubmatrix`, and
     `mapCriticalGroupEquivPerturbedCokernel`.
-/

public section

namespace Papers.arxiv_2308_13342

open Equiv
open scoped Matrix Graph

universe u

/-! ### 1. Lemma 4.8 (`\label{lem:smith}`) and Theorem 3.4 (`\label{adhk}`) -/

private def equivTwoSumCompl' {E : Type*} [Fintype E] [DecidableEq E] {e f : E} (hef : e ≠ f) :
    Fin 2 ⊕ {x : E // x ∈ ({e, f} : Finset E)ᶜ} ≃ E where
  toFun | Sum.inl 0 => e | Sum.inl 1 => f | Sum.inr x => x.1
  invFun x :=
    if hxe : x = e then Sum.inl 0
    else if hxf : x = f then Sum.inl 1 else Sum.inr ⟨x, by simp [hxe, hxf]⟩
  left_inv s := by
    rcases s with i | ⟨x, hx⟩
    · fin_cases i <;> simp [hef.symm]
    · have hxe : x ≠ e := by intro h; subst h; simp at hx
      have hxf : x ≠ f := by intro h; subst h; simp at hx
      simp [hxe, hxf]
  right_inv x := by
    by_cases hxe : x = e
    · subst hxe; simp
    · by_cases hxf : x = f
      · subst hxf; simp [hxe]
      · simp [hxe, hxf]

private lemma exists_unimodular_mul_skewPivot_add_one {E : Type*} [Fintype E] [DecidableEq E]
    {A : Matrix E E ℤ} {e f : E} (hSkew : Aᵀ = -A) (hef : e ≠ f)
    (hz : A e f = 1 ∨ A e f = -1) :
    ∃ U V : Matrix E E ℤ, IsUnit U.det ∧ IsUnit V.det ∧ U * (A + 1) * V = skewPivot A e f + 1 := by
  have h1_case : ∀ {M : Matrix E E ℤ}, Mᵀ = -M → M e f = 1 →
      ∃ U V : Matrix E E ℤ, IsUnit U.det ∧ IsUnit V.det ∧
        U * (M + 1) * V = skewPivot M e f + 1 := by
    intro M hSM hz1
    have hfe_ne : f ≠ e := Ne.symm hef
    have hdiag : ∀ i, M i i = 0 := fun i ↦ by
      have hii : M i i = -M i i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hSM i) i
      omega
    have hfe : M f e = -1 := by
      simpa [Matrix.transpose_apply, hz1] using congrFun (congrFun hSM e) f
    let ε := equivTwoSumCompl' hef
    let E' := {x : E // x ∈ ({e, f} : Finset E)ᶜ}
    have hne_ef : ∀ x : E', x.1 ≠ e ∧ x.1 ≠ f := fun x ↦
      ⟨by intro h; have hx := x.2; simp [h] at hx, by intro h; have hx := x.2; simp [h] at hx⟩
    let P₀ : Matrix (Fin 2 ⊕ E') (Fin 2 ⊕ E') ℤ := Matrix.fromBlocks !![(0 : ℤ), 1; 1, 0] 0 0 1
    let Dneg : Matrix (Fin 2 ⊕ E') (Fin 2 ⊕ E') ℤ :=
      Matrix.fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 1
    let L : Matrix E' (Fin 2) ℤ := Matrix.of fun g i ↦ if i = 0 then -M e g.1 else M e g.1
    let K : Matrix (Fin 2) E' ℤ := Matrix.of fun _ h ↦ -M e h.1
    let U₀ : Matrix (Fin 2 ⊕ E') (Fin 2 ⊕ E') ℤ := Dneg * Matrix.fromBlocks 1 0 L 1 * P₀
    let V₀ : Matrix (Fin 2 ⊕ E') (Fin 2 ⊕ E') ℤ := P₀ * Matrix.fromBlocks 1 K 0 1 * Dneg
    have hP₀_det : P₀.det = -1 := by simp [P₀, Matrix.det_fin_two]
    have hDneg_det : Dneg.det = 1 := by simp [Dneg, Matrix.det_fin_two]
    have hU₀ : IsUnit U₀.det := by simp [U₀, Matrix.det_mul, hP₀_det, hDneg_det]
    have hV₀ : IsUnit V₀.det := by simp [V₀, Matrix.det_mul, hP₀_det, hDneg_det]
    let B : Matrix (Fin 2) E' ℤ := Matrix.of fun i h ↦ if i = 0 then M f h.1 else M e h.1
    let D₁ : Matrix E' E' ℤ := finsetSubmatrix M ({e, f}ᶜ) + 1
    have hM₀ : P₀ * (M + 1).submatrix ε ε * P₀ =
        Matrix.fromBlocks !![(1 : ℤ), -1; 1, 1] B (-Bᵀ) D₁ := by
      let B₀ : Matrix (Fin 2) E' ℤ := Matrix.of fun i h ↦ if i = 0 then M e h.1 else M f h.1
      let C₀ : Matrix E' (Fin 2) ℤ := Matrix.of fun g j ↦ if j = 0 then M g.1 e else M g.1 f
      have hsubM : (M + 1).submatrix ε ε =
          Matrix.fromBlocks !![(1 : ℤ), 1; -1, 1] B₀ C₀ D₁ := by
        ext (i | g) (j | h)
        · fin_cases i <;> fin_cases j <;>
            simp [ε, equivTwoSumCompl', hef, hfe_ne, hz1, hfe, hdiag]
        · obtain ⟨hhe, hhf⟩ := hne_ef h
          fin_cases i <;>
            simp [ε, equivTwoSumCompl', B₀, Matrix.one_apply_ne hhe.symm,
              Matrix.one_apply_ne hhf.symm]
        · obtain ⟨hge, hgf⟩ := hne_ef g
          fin_cases j <;>
            simp [ε, equivTwoSumCompl', C₀, Matrix.one_apply_ne hge, Matrix.one_apply_ne hgf]
        · simp only [Matrix.submatrix_apply, Matrix.add_apply, ε, equivTwoSumCompl',
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, D₁, finsetSubmatrix_apply]
          by_cases hgh : g = h
          · subst hgh; simp
          · have hgh' : g.1 ≠ h.1 := fun hc ↦ hgh (Subtype.ext hc)
            simp [hgh, hgh']
      rw [hsubM]
      simp only [P₀, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, one_mul, mul_one]
      ext (i | g) (j | h)
      · simp only [Matrix.fromBlocks_apply₁₁]
        fin_cases i <;> fin_cases j <;> decide
      · fin_cases i <;> (simp [B₀, B]; dsimp [Matrix.vecHead, Matrix.vecTail])
      · have h1 : M g.1 e = -M e g.1 := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hSM e) g.1
        have h2 : M g.1 f = -M f g.1 := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hSM f) g.1
        fin_cases j <;> simp [C₀, B, h1, h2, Matrix.mul_apply, Fin.sum_univ_two]
      · rfl
    have hmul₀ : U₀ * (M + 1).submatrix ε ε * V₀ = (skewPivot M e f + 1).submatrix ε ε := by
      have hassoc : U₀ * (M + 1).submatrix ε ε * V₀ =
          Dneg * (Matrix.fromBlocks 1 0 L 1 *
            ((P₀ * (M + 1).submatrix ε ε * P₀) * Matrix.fromBlocks 1 K 0 1)) * Dneg := by
        dsimp only [U₀, V₀]; simp only [Matrix.mul_assoc]
      rw [hassoc, hM₀]
      simp only [Dneg, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, one_mul, mul_one]
      ext (i | g) (j | h)
      · fin_cases i <;> fin_cases j <;>
          simp [ε, equivTwoSumCompl', skewPivot_apply_of_ne _ hef, hef, hfe_ne, hz1]
      · obtain ⟨hhe, hhf⟩ := hne_ef h
        fin_cases i <;>
          simp [ε, equivTwoSumCompl', skewPivot_apply_of_ne _ hef, hfe_ne, hz1, hhe, hhf,
            Matrix.one_apply_ne hhe.symm, Matrix.one_apply_ne hhf.symm, B, K,
            Matrix.vecHead, Matrix.vecTail]
      · obtain ⟨hge, hgf⟩ := hne_ef g
        fin_cases j <;>
          simp [ε, equivTwoSumCompl', skewPivot_apply_of_ne _ hef, hfe_ne, hz1, hge, hgf,
            Matrix.one_apply_ne hge, Matrix.one_apply_ne hgf, B, L, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail, Function.swap]
      · obtain ⟨hge, hgf⟩ := hne_ef g
        obtain ⟨hhe, hhf⟩ := hne_ef h
        by_cases hgh : g = h
        · subst hgh
          simp [ε, equivTwoSumCompl', D₁, finsetSubmatrix_apply, skewPivot_apply_of_ne _ hef,
            hge, hgf, hz1, B, K, L, Matrix.mul_apply, Fin.sum_univ_two]
          dsimp [Matrix.vecHead, Matrix.vecTail]
          simp; ring
        · have hgh' : g.1 ≠ h.1 := fun hc ↦ hgh (Subtype.ext hc)
          simp [ε, equivTwoSumCompl', D₁, finsetSubmatrix_apply, skewPivot_apply_of_ne _ hef,
            hge, hgf, hhe, hhf, hgh, hgh', hz1, B, K, L, Matrix.mul_apply, Fin.sum_univ_two]
          dsimp [Matrix.vecHead, Matrix.vecTail]
          simp; ring
    refine ⟨U₀.submatrix ε.symm ε.symm, V₀.submatrix ε.symm ε.symm,
      by simpa using hU₀, by simpa using hV₀, ?_⟩
    ext i j
    have hij := congrFun (congrFun hmul₀ (ε.symm i)) (ε.symm j)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply] at hij ⊢
    rw [← ε.sum_comp (fun k ↦ (∑ l, U₀ (ε.symm i) (ε.symm l) * (M + 1) l k) *
      V₀ (ε.symm k) (ε.symm j))]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hij
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [← ε.sum_comp (fun l ↦ U₀ (ε.symm i) (ε.symm l) * (M + 1) l (ε k))]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.symm_apply_apply]
  rcases hz with hz1 | hzm1
  · exact h1_case hSkew hz1
  · let A₁ := matrixNegSingle A f
    have hSM₁ : A₁ᵀ = -A₁ := by simp [A₁, matrixNegSingle_def, hSkew]
    have hz₁ : A₁ e f = 1 := by simp [A₁, hef, hzm1]
    obtain ⟨U₁, V₁, hU₁, hV₁, hmul₁⟩ := h1_case hSM₁ hz₁
    let S : Matrix E E ℤ := signDiag ℤ ({f} : Finset E)
    have hS_unit : IsUnit S.det := isUnit_det_signDiag ({f} : Finset E)
    refine ⟨S * U₁ * S, S * V₁ * S, ?_, ?_, ?_⟩
    · simp only [Matrix.det_mul]; exact (hS_unit.mul hU₁).mul hS_unit
    · simp only [Matrix.det_mul]; exact (hS_unit.mul hV₁).mul hS_unit
    · have hA₁ : A₁ + 1 = S * (A + 1) * S := by
        dsimp [A₁, S]; rw [matrixNegSingle_def, matrixNegSet_add_one]
      have hpiv₁ : skewPivot A₁ e f + 1 = S * (skewPivot A e f + 1) * S := by
        dsimp [A₁, S]; rw [skewPivot_matrixNegSingle, matrixNegSingle_def, matrixNegSet_add_one]
      have hSS : S * S = 1 := signDiag_mul_self ({f} : Finset E)
      calc
        (S * U₁ * S) * (A + 1) * (S * V₁ * S)
          = S * (U₁ * (S * (A + 1) * S) * V₁) * S := by simp only [Matrix.mul_assoc]
        _ = S * (S * (skewPivot A e f + 1) * S) * S := by rw [← hA₁, hmul₁, hpiv₁]
        _ = (S * S) * (skewPivot A e f + 1) * (S * S) := by simp only [Matrix.mul_assoc]
        _ = skewPivot A e f + 1 := by rw [hSS, one_mul, mul_one]

/-- **Lemma 4.8 (`\label{lem:smith}`, unimodular equivalence)**: for a directed bouquet `(B, ω)`
with interlaced edges `e` and `f`, `A(B) + 1` and `A(B^{e, f}) + 1` are two-sided unimodularly
equivalent over `ℤ` (and hence have identical Smith normal form and invariant factors). -/
theorem exists_unimodular_mul_bouquetInterlacePivot_add_one {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) {e f : B.Edge}
    (hinter : AreInterlacedEdges B e f) :
    ∃ U V : Matrix B.Edge B.Edge ℤ, IsUnit U.det ∧ IsUnit V.det ∧
      U * (bouquetInterlaceMatrix B ω + 1) * V =
        interlaceMatrix B ω {e, f} + 1 := by
  have hne : bouquetInterlaceMatrix B ω e f ≠ 0 := (areInterlacedEdges_iff ω e f).mp hinter
  have hinter' : AreInterlacedIn B B.rot e f := by rwa [← areInterlacedEdges_def]
  have hef : e ≠ f := ((areInterlacedIn_def B B.rot e f).mp hinter').1
  have hz : bouquetInterlaceMatrix B ω e f = 1 ∨ bouquetInterlaceMatrix B ω e f = -1 := by
    rcases interlaceEntry_mem_range B ω B.rot e f with h1 | hm1 | h0
    · exact Or.inl ((bouquetInterlaceMatrix_apply B ω e f).trans h1)
    · exact Or.inr ((bouquetInterlaceMatrix_apply B ω e f).trans hm1)
    · exact absurd ((bouquetInterlaceMatrix_apply B ω e f).trans h0) hne
  obtain ⟨U, V, hU, hV, hmul⟩ :=
    exists_unimodular_mul_skewPivot_add_one (bouquetInterlaceMatrix_transpose B ω) hef hz
  have hpiv : interlaceMatrix B ω {e, f} = skewPivot (bouquetInterlaceMatrix B ω) e f :=
    (bouquetInterlaceMatrix_partialDual B ω {e, f}).symm.trans
      (bouquetInterlaceMatrix_partialDual_pair hB ω hinter)
  exact ⟨U, V, hU, hV, hmul.trans (congrArg (· + 1) hpiv.symm)⟩

/-- **Lemma 4.8 (`\label{lem:smith}`, cokernel isomorphism)**: `rowCokernel` invariance of
`A(B) + 1` under two-edge bouquet partial duality. -/
noncomputable def rowCokernelBouquetInterlacePivotEquiv {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) {e f : B.Edge}
    (hinter : AreInterlacedEdges B e f) :
    rowCokernel (bouquetInterlaceMatrix (partialDual B {e, f}) (ω.toPartialDual {e, f}) + 1) ≃+
      rowCokernel (bouquetInterlaceMatrix B ω + 1) := by
  have hne : bouquetInterlaceMatrix B ω e f ≠ 0 := (areInterlacedEdges_iff ω e f).mp hinter
  have hinter' : AreInterlacedIn B B.rot e f := by rwa [← areInterlacedEdges_def]
  have hef : e ≠ f := ((areInterlacedIn_def B B.rot e f).mp hinter').1
  have hz : bouquetInterlaceMatrix B ω e f = 1 ∨ bouquetInterlaceMatrix B ω e f = -1 := by
    rcases interlaceEntry_mem_range B ω B.rot e f with h1 | hm1 | h0
    · exact Or.inl ((bouquetInterlaceMatrix_apply B ω e f).trans h1)
    · exact Or.inr ((bouquetInterlaceMatrix_apply B ω e f).trans hm1)
    · exact absurd ((bouquetInterlaceMatrix_apply B ω e f).trans h0) hne
  let φ : B.Edge ≃ (partialDual B {e, f}).Edge := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hpiv : (bouquetInterlaceMatrix (partialDual B {e, f}) (ω.toPartialDual {e, f}) + 1).submatrix
      φ φ = skewPivot (bouquetInterlaceMatrix B ω) e f + 1 := by
    ext i j
    have hij := congrFun (congrFun (bouquetInterlaceMatrix_partialDual_pair hB ω hinter) i) j
    by_cases h : i = j
    · subst h
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.one_apply_eq]
      exact congrArg (· + 1) hij
    · have hφ : φ i ≠ φ j := fun hc ↦ h (φ.injective hc)
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.one_apply_ne hφ, Matrix.one_apply_ne h, add_zero, add_zero]
      exact hij
  exact (rowCokernelEquivSubmatrix φ
      (bouquetInterlaceMatrix (partialDual B {e, f}) (ω.toPartialDual {e, f}) + 1)).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hpiv)).toAddEquiv.trans
      (rowCokernelSkewPivotAddOneEquiv (bouquetInterlaceMatrix_transpose B ω) hef hz)

/-- Exact equality of the integer row spaces `rowSpan (interlaceMatrix M ω T + 1)` across all
spanning quasi-trees `T` of `M` for a fixed orientation `ω`. -/
theorem rowSpan_interlaceMatrix_add_one_eq {M : PaperLib.RibbonGraph.{u}} {T₁ T₂ : Finset M.Edge}
    (hT₁ : IsSpanningQuasiTree M T₁) (hT₂ : IsSpanningQuasiTree M T₂) (ω : MapOrientation M) :
    rowSpan (interlaceMatrix M ω T₁ + 1) = rowSpan (interlaceMatrix M ω T₂ + 1) := by
  have hle : ∀ {S₁ S₂ : Finset M.Edge}, IsSpanningQuasiTree M S₁ → IsSpanningQuasiTree M S₂ →
      rowSpan (interlaceMatrix M ω S₁ + 1) ≤ rowSpan (interlaceMatrix M ω S₂ + 1) := by
    intro S₁ S₂ hS₁ hS₂ v hv
    rcases mem_rowSpan_iff.mp hv with ⟨x, rfl⟩
    let A₁ := interlaceMatrix M ω S₁
    let A₂ := interlaceMatrix M ω S₂
    let Δ := symmDiff S₁ S₂
    let x' : M.Edge → ℤ := fun j ↦ if j ∈ Δ then -(A₁ *ᵥ x) j else x j
    have hexch := interlaceMatrix_mulVec_symmDiff_of_isSpanningQuasiTree hS₁ hS₂ ω x
    have hvec_skew {A : Matrix M.Edge M.Edge ℤ} (hAS : Aᵀ = -A) (u : M.Edge → ℤ) (i : M.Edge) :
        (u ᵥ* (A + 1)) i = u i - (A *ᵥ u) i := by
      have ht : Aᵀ *ᵥ u = -A *ᵥ u := by rw [hAS]
      have hmul : u ᵥ* (A + 1) = (A + 1)ᵀ *ᵥ u := (Matrix.mulVec_transpose (A + 1) u).symm
      rw [hmul, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec,
        ht, Matrix.neg_mulVec]
      simp [sub_eq_add_neg, add_comm]
    refine mem_rowSpan_iff.mpr ⟨x', ?_⟩
    ext i
    rw [hvec_skew (interlaceMatrix_transpose M ω S₂) x' i,
      hvec_skew (interlaceMatrix_transpose M ω S₁) x i]
    have hi := congrFun hexch i
    change (A₂ *ᵥ x') i = (if i ∈ Δ then -x i else (A₁ *ᵥ x) i) at hi
    rw [hi]
    dsimp only [x']
    split_ifs <;> ring
  exact le_antisymm (hle hT₁ hT₂) (hle hT₂ hT₁)

/-- Set of edges on which two map orientations `ω₁` and `ω₂` assign opposite head darts. -/
noncomputable def MapOrientation.diffEdges {M : PaperLib.RibbonGraph.{u}}
    (ω₁ ω₂ : MapOrientation M) : Finset M.Edge :=
  @Finset.filter M.Edge (fun e ↦ ω₁.head e ≠ ω₂.head e) (Classical.decPred _) Finset.univ

/-- Any map orientation `ω₂` is obtained from `ω₁` by reversing `ω₁.diffEdges ω₂`. -/
theorem MapOrientation.reverseEdges_diffEdges {M : PaperLib.RibbonGraph.{u}}
    (ω₁ ω₂ : MapOrientation M) :
    ω₁.reverseEdges (ω₁.diffEdges ω₂) = ω₂ := by
  classical
  ext e
  simp only [MapOrientation.reverseEdges_head, MapOrientation.diffEdges, Finset.mem_filter,
    Finset.mem_univ, true_and]
  split_ifs with hne
  · rcases M.edgeOf_eq_edgeOf_iff.mp ((ω₂.edgeOf_head e).trans (ω₁.edgeOf_head e).symm) with h | h
    · exact absurd h.symm hne
    · rw [← MapOrientation.edgeRev_head, h]
  · exact Classical.not_not.mp hne

/-- **Theorem 3.4 (`\label{adhk}`)**: for any connected map `M`, orientations `ω₁, ω₂`, and
spanning quasi-trees `T₁, T₂` of `M`, the cokernels `rowCokernel (interlaceMatrix M ω₁ T₁ + 1)` and
`rowCokernel (interlaceMatrix M ω₂ T₂ + 1)` are isomorphic. -/
noncomputable def rowCokernelInterlaceAddOneEquiv {M : PaperLib.RibbonGraph.{u}}
    {T₁ T₂ : Finset M.Edge} (hT₁ : IsSpanningQuasiTree M T₁) (hT₂ : IsSpanningQuasiTree M T₂)
    (ω₁ ω₂ : MapOrientation M) :
    rowCokernel (interlaceMatrix M ω₁ T₁ + 1) ≃+
      rowCokernel (interlaceMatrix M ω₂ T₂ + 1) := by
  let S := ω₂.diffEdges ω₁
  have hω : ω₂.reverseEdges S = ω₁ := ω₂.reverseEdges_diffEdges ω₁
  have hspan := rowSpan_interlaceMatrix_add_one_eq hT₁ hT₂ ω₁
  have hrev : interlaceMatrix M ω₁ T₂ + 1 = matrixNegSet (interlaceMatrix M ω₂ T₂) S + 1 := by
    rw [← hω, interlaceMatrix_reverseEdges]
  exact (Submodule.quotEquivOfEq _ _ hspan).toAddEquiv.trans <|
    (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hrev)).toAddEquiv.trans
      (rowCokernelMatrixNegSetAddOneEquiv (interlaceMatrix M ω₂ T₂) S)

/-! ### 2. Definition 3.5 (`\label{dcrit}`): The Critical Group of a Combinatorial Map -/

/-- Canonical submodule of `M.Edge → ℤ` generated by `rowSpan (interlaceMatrix M ω T + 1)` over all
spanning quasi-trees `T` of `M` (which coincide by `rowSpan_interlaceMatrix_add_one_eq`). -/
noncomputable def interlaceRowSpan (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M) :
    Submodule ℤ (M.Edge → ℤ) :=
  ⨆ (T : Finset M.Edge) (_ : IsSpanningQuasiTree M T), rowSpan (interlaceMatrix M ω T + 1)

/-- For any spanning quasi-tree `T` of `M`, `interlaceRowSpan M ω` equals
`rowSpan (interlaceMatrix M ω T + 1)`. -/
theorem interlaceRowSpan_eq_rowSpan {M : PaperLib.RibbonGraph.{u}} {T : Finset M.Edge}
    (hT : IsSpanningQuasiTree M T) (ω : MapOrientation M) :
    interlaceRowSpan M ω = rowSpan (interlaceMatrix M ω T + 1) :=
  le_antisymm
    (iSup₂_le fun _T' hT' ↦ (rowSpan_interlaceMatrix_add_one_eq hT' hT ω).le)
    (le_iSup₂_of_le T hT le_rfl)

/-- Presentation `ℤ^{E(M)} / ⟨A(M, ω, T) + I⟩` of the critical group for a chosen orientation `ω`
and spanning quasi-tree `T`. -/
noncomputable abbrev interlaceCriticalGroup (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (T : Finset M.Edge) : Type u :=
  rowCokernel (interlaceMatrix M ω T + 1)

/-- **Definition 3.5 (`\label{dcrit}`)**: the critical group `K(M)` of a combinatorial map `M`,
defined as the direct product across its connected components `c : MapComponent M` of the canonical
interlace cokernel `((componentMap M c).Edge → ℤ) ⧸ interlaceRowSpan (componentMap M c) _`. -/
noncomputable abbrev mapCriticalGroup (M : PaperLib.RibbonGraph.{u}) : Type u :=
  ∀ c : MapComponent M,
    ((componentMap M c).Edge → ℤ) ⧸
      interlaceRowSpan (componentMap M c) (defaultMapOrientation (componentMap M c))

/-- Every ribbon-graph isomorphism `f : M.Iso N` induces an edge equivalence `M.Edge ≃ N.Edge`. -/
noncomputable def Iso.edgeEquiv {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) :
    M.Edge ≃ N.Edge where
  toFun := Quotient.lift (fun d : M.D ↦ N.edgeOf (f.dart d)) fun d₁ d₂ h ↦ by
    rcases (M.involutive_edgeRev.sameCycle_iff d₁ d₂).mp h with rfl | hrev
    · rfl
    · rw [hrev, f.map_edgeRev, N.edgeOf_edgeRev]
  invFun := Quotient.lift (fun d : N.D ↦ M.edgeOf (f.dart.symm d)) fun d₁ d₂ h ↦ by
    rcases (N.involutive_edgeRev.sameCycle_iff d₁ d₂).mp h with rfl | hrev
    · rfl
    · have hsymm : f.dart.symm (N.edgeRev d₂) = M.edgeRev (f.dart.symm d₂) := by
        apply f.dart.injective
        rw [f.map_edgeRev, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hrev, hsymm, M.edgeOf_edgeRev]
  left_inv q := by
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective q
    change M.edgeOf (f.dart.symm (f.dart d)) = M.edgeOf d
    rw [Equiv.symm_apply_apply]
  right_inv q := by
    obtain ⟨d, rfl⟩ := N.edgeOf_surjective q
    change N.edgeOf (f.dart (f.dart.symm d)) = N.edgeOf d
    rw [Equiv.apply_symm_apply]

/-- `Iso.edgeEquiv` maps `M.edgeOf d` to `N.edgeOf (f.dart d)`. -/
@[simp]
theorem Iso.edgeEquiv_edgeOf {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) (d : M.D) :
    Iso.edgeEquiv f (M.edgeOf d) = N.edgeOf (f.dart d) := by
  rfl

private noncomputable def Iso.pullOrientation {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N)
    (ωN : MapOrientation N) : MapOrientation M where
  head e := f.dart.symm (ωN.head (Iso.edgeEquiv f e))
  edgeOf_head e := by
    apply (Iso.edgeEquiv f).injective
    rw [Iso.edgeEquiv_edgeOf, Equiv.apply_symm_apply, ωN.edgeOf_head]

private lemma Iso.interlaceMatrix_eq {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N)
    (ωN : MapOrientation N) (TN : Finset N.Edge) :
    interlaceMatrix M (Iso.pullOrientation f ωN)
        (TN.map (Iso.edgeEquiv f).symm.toEmbedding) =
      (interlaceMatrix N ωN TN).submatrix (Iso.edgeEquiv f) (Iso.edgeEquiv f) := by
  let TM := TN.map (Iso.edgeEquiv f).symm.toEmbedding
  let rotM : Equiv.Perm M.D := (partialDual M TM).rot
  let rotN : Equiv.Perm N.D := (partialDual N TN).rot
  have hconj : f.dart.permCongr rotM = rotN := by
    ext d
    rw [Equiv.permCongr_apply]
    change f.dart (edgeRevRestrict M TM (M.rot (f.dart.symm d))) =
      edgeRevRestrict N TN (N.rot d)
    have hrot : M.rot (f.dart.symm d) = f.dart.symm (N.rot d) := by
      apply f.dart.injective
      rw [f.map_rot, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hrot]
    have hmem : M.edgeOf (f.dart.symm (N.rot d)) ∈ TM ↔ N.edgeOf (N.rot d) ∈ TN := by
      simp only [TM, Finset.mem_map_equiv]
      change (Iso.edgeEquiv f) (M.edgeOf (f.dart.symm (N.rot d))) ∈ TN ↔ _
      rw [Iso.edgeEquiv_edgeOf, Equiv.apply_symm_apply]
    simp only [edgeRevRestrict_apply]
    by_cases hN : N.edgeOf (N.rot d) ∈ TN
    · rw [ite_eq_left (hmem.mpr hN), ite_eq_left hN, f.map_edgeRev, Equiv.apply_symm_apply]
    · rw [ite_eq_right (mt hmem.mp hN), ite_eq_right hN, Equiv.apply_symm_apply]
  ext e₁ e₂
  rw [interlaceMatrix_apply, Matrix.submatrix_apply, interlaceMatrix_apply]
  change interlaceEntry M (Iso.pullOrientation f ωN) rotM e₁ e₂ =
    interlaceEntry N ωN rotN (Iso.edgeEquiv f e₁) (Iso.edgeEquiv f e₂)
  by_cases he : e₁ = e₂
  · subst he; simp
  · have heN : Iso.edgeEquiv f e₁ ≠ Iso.edgeEquiv f e₂ := (Iso.edgeEquiv f).injective.ne he
    rw [interlaceEntry_eq_quadSign _ rotM he, interlaceEntry_eq_quadSign _ rotN heN]
    have hq := quadSign_permCongr f.dart rotM
      ((Iso.pullOrientation f ωN).head e₁) ((Iso.pullOrientation f ωN).tail e₁)
      ((Iso.pullOrientation f ωN).head e₂) ((Iso.pullOrientation f ωN).tail e₂)
    rw [hconj] at hq
    have hh (e : M.Edge) : f.dart ((Iso.pullOrientation f ωN).head e) =
        ωN.head (Iso.edgeEquiv f e) := Equiv.apply_symm_apply _ _
    have ht (e : M.Edge) : f.dart ((Iso.pullOrientation f ωN).tail e) =
        ωN.tail (Iso.edgeEquiv f e) := by
      rw [← MapOrientation.edgeRev_head, f.map_edgeRev, hh e, MapOrientation.edgeRev_head]
    rw [hh e₁, ht e₁, hh e₂, ht e₂] at hq
    exact hq.symm

private lemma Iso.isSpanningQuasiTree_iff {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N)
    (TN : Finset N.Edge) :
    IsSpanningQuasiTree M (TN.map (Iso.edgeEquiv f).symm.toEmbedding) ↔
      IsSpanningQuasiTree N TN := by
  let TM := TN.map (Iso.edgeEquiv f).symm.toEmbedding
  have hconj : f.dart.permCongr (edgeRevRestrict M TM * M.rot) = edgeRevRestrict N TN * N.rot := by
    ext d
    rw [Equiv.permCongr_apply]
    change f.dart (edgeRevRestrict M TM (M.rot (f.dart.symm d))) =
      edgeRevRestrict N TN (N.rot d)
    have hrot : M.rot (f.dart.symm d) = f.dart.symm (N.rot d) := by
      apply f.dart.injective
      rw [f.map_rot, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hrot]
    have hmem : M.edgeOf (f.dart.symm (N.rot d)) ∈ TM ↔ N.edgeOf (N.rot d) ∈ TN := by
      simp only [TM, Finset.mem_map_equiv]
      change (Iso.edgeEquiv f) (M.edgeOf (f.dart.symm (N.rot d))) ∈ TN ↔ _
      rw [Iso.edgeEquiv_edgeOf, Equiv.apply_symm_apply]
    simp only [edgeRevRestrict_apply]
    by_cases hN : N.edgeOf (N.rot d) ∈ TN
    · rw [ite_eq_left (hmem.mpr hN), ite_eq_left hN, f.map_edgeRev, Equiv.apply_symm_apply]
    · rw [ite_eq_right (mt hmem.mp hN), ite_eq_right hN, Equiv.apply_symm_apply]
  rw [isSpanningQuasiTree_iff_isCyclicPerm, isSpanningQuasiTree_iff_isCyclicPerm, ← hconj,
    isCyclicPerm_permCongr]

private noncomputable def interlaceQuotEquivOfConnectedIso {M N : PaperLib.RibbonGraph.{u}}
    (hN : IsConnectedMap N) (f : M.Iso N) (ωM : MapOrientation M) (ωN : MapOrientation N) :
    ((M.Edge → ℤ) ⧸ interlaceRowSpan M ωM) ≃+ ((N.Edge → ℤ) ⧸ interlaceRowSpan N ωN) := by
  let TN := hN.exists_isSpanningQuasiTree.choose
  have hTN := hN.exists_isSpanningQuasiTree.choose_spec
  let TM := TN.map (Iso.edgeEquiv f).symm.toEmbedding
  have hTM : IsSpanningQuasiTree M TM := (Iso.isSpanningQuasiTree_iff f TN).mpr hTN
  have hsub : interlaceMatrix M (Iso.pullOrientation f ωN) TM + 1 =
      (interlaceMatrix N ωN TN + 1).submatrix (Iso.edgeEquiv f) (Iso.edgeEquiv f) := by
    rw [Iso.interlaceMatrix_eq]
    ext i j; simp [Matrix.one_apply, (Iso.edgeEquiv f).apply_eq_iff_eq]
  exact (Submodule.quotEquivOfEq _ _ (interlaceRowSpan_eq_rowSpan hTM ωM)).toAddEquiv.trans <|
    (rowCokernelInterlaceAddOneEquiv hTM hTM ωM (Iso.pullOrientation f ωN)).trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hsub)).toAddEquiv.trans <|
        (rowCokernelEquivSubmatrix (Iso.edgeEquiv f) (interlaceMatrix N ωN TN + 1)).trans
          (Submodule.quotEquivOfEq _ _ (interlaceRowSpan_eq_rowSpan hTN ωN).symm).toAddEquiv

/-- **Canonical presentation of `mapCriticalGroup M` (`\label{dcrit}`)**: for any connected map `M`,
orientation `ω`, and spanning quasi-tree `T` of `M`, `mapCriticalGroup M` is canonically isomorphic
to `rowCokernel (interlaceMatrix M ω T + 1)`. -/
noncomputable def mapCriticalGroupEquivInterlaceCokernel {M : PaperLib.RibbonGraph.{u}}
    {T : Finset M.Edge} (hT : IsSpanningQuasiTree M T) (ω : MapOrientation M) :
    mapCriticalGroup M ≃+ rowCokernel (interlaceMatrix M ω T + 1) := by
  have hM : IsConnectedMap M := hT.isConnectedMap
  by_cases hD : IsEmpty M.D
  · have hC : IsEmpty (MapComponent M) := isEmpty_mapComponent_of_isEmpty M
    have hE : IsEmpty M.Edge :=
      ⟨fun e ↦ by obtain ⟨d, _⟩ := M.edgeOf_surjective e; exact hD.false d⟩
    exact
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun x ↦ Subsingleton.elim _ _
        right_inv := fun y ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  · rw [not_isEmpty_iff] at hD
    let d₀ : M.D := Classical.choice hD
    let c₀ : MapComponent M := M.componentOf d₀
    have hsub : Subsingleton (MapComponent M) := subsingleton_mapComponent_of_isConnectedMap hM
    let _ : Unique (MapComponent M) := ⟨⟨c₀⟩, fun c ↦ hsub.elim c c₀⟩
    let eUnique : mapCriticalGroup M ≃+
        (((componentMap M default).Edge → ℤ) ⧸
          interlaceRowSpan (componentMap M default)
            (defaultMapOrientation (componentMap M default))) :=
      AddEquiv.piUnique fun c : MapComponent M ↦
        ((componentMap M c).Edge → ℤ) ⧸
          interlaceRowSpan (componentMap M c) (defaultMapOrientation (componentMap M c))
    let fIso : (componentMap M default).Iso M := componentMapIsoOfIsConnected hM default
    exact eUnique.trans <|
      (interlaceQuotEquivOfConnectedIso hM fIso
        (defaultMapOrientation (componentMap M default)) ω).trans
        (Submodule.quotEquivOfEq _ _ (interlaceRowSpan_eq_rowSpan hT ω)).toAddEquiv

/-- Decomposition of `mapCriticalGroup M` as the direct product of the critical groups of its
connected components `componentMap M c`. -/
noncomputable def mapCriticalGroupEquivPiComponent (M : PaperLib.RibbonGraph.{u}) :
    mapCriticalGroup M ≃+ ∀ c : MapComponent M, mapCriticalGroup (componentMap M c) := by
  refine AddEquiv.piCongrRight fun c ↦ ?_
  have hconn := isConnectedMap_componentMap M c
  let Tc := hconn.exists_isSpanningQuasiTree.choose
  have hTc := hconn.exists_isSpanningQuasiTree.choose_spec
  let ωc := defaultMapOrientation (componentMap M c)
  exact (Submodule.quotEquivOfEq _ _ (interlaceRowSpan_eq_rowSpan hTc ωc)).toAddEquiv.trans
    (mapCriticalGroupEquivInterlaceCokernel hTc ωc).symm

private noncomputable def addEquivPiCongrLeftMap {ι₁ ι₂ : Type*} (G : ι₂ → Type*)
    [∀ j, AddCommMonoid (G j)] (e : ι₁ ≃ ι₂) :
    (∀ i, G (e i)) ≃+ (∀ j, G j) where
  toEquiv := Equiv.piCongrLeft G e
  map_add' x y := by
    ext j; obtain ⟨i, rfl⟩ := e.surjective j; simp [Equiv.piCongrLeft_apply_apply]

/-- Ribbon-graph isomorphisms preserve `mapCriticalGroup` up to additive isomorphism. -/
noncomputable def Iso.mapCriticalGroupEquiv {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) :
    mapCriticalGroup M ≃+ mapCriticalGroup N := by
  have hmono : ∀ g ∈ M.monodromyGroup, ∀ d : M.D,
      N.componentOf (f.dart (g d)) = N.componentOf (f.dart d) := by
    intro g hg
    rw [M.monodromyGroup_def] at hg
    refine Subgroup.closure_induction (fun ρ hρ d ↦ ?_) (fun _ ↦ rfl)
      (fun _ _ _ _ ih₁ ih₂ d ↦ (ih₁ _).trans (ih₂ d))
      (fun ρ _ ih d ↦ (ih (ρ⁻¹ d)).symm.trans
        (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])) hg
    rcases hρ with rfl | rfl
    · rw [f.map_rot, N.componentOf_rot]
    · rw [f.map_edgeRev, N.componentOf_edgeRev]
  have hmonoN : ∀ g ∈ N.monodromyGroup, ∀ d : N.D,
      M.componentOf (f.dart.symm (g d)) = M.componentOf (f.dart.symm d) := by
    intro g hg
    rw [N.monodromyGroup_def] at hg
    refine Subgroup.closure_induction (fun ρ hρ d ↦ ?_) (fun _ ↦ rfl)
      (fun _ _ _ _ ih₁ ih₂ d ↦ (ih₁ _).trans (ih₂ d))
      (fun ρ _ ih d ↦ (ih (ρ⁻¹ d)).symm.trans
        (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])) hg
    rcases hρ with rfl | rfl
    · have hrot : f.dart.symm (N.rot d) = M.rot (f.dart.symm d) :=
        f.dart.injective (by rw [f.map_rot, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
      rw [hrot, M.componentOf_rot]
    · have hrev : f.dart.symm (N.edgeRev d) = M.edgeRev (f.dart.symm d) :=
        f.dart.injective (by rw [f.map_edgeRev, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
      rw [hrev, M.componentOf_edgeRev]
  let eComp : MapComponent M ≃ MapComponent N :=
    { toFun := Quotient.lift (fun d : M.D ↦ N.componentOf (f.dart d)) fun d₁ d₂ ⟨g, hg⟩ ↦ by
        rw [← hg]; exact hmono g.1 g.2 d₂
      invFun := Quotient.lift (fun d : N.D ↦ M.componentOf (f.dart.symm d)) fun d₁ d₂ ⟨g, hg⟩ ↦ by
        rw [← hg]; exact hmonoN g.1 g.2 d₂
      left_inv := fun c ↦ by
        obtain ⟨d, rfl⟩ := M.componentOf_surjective c
        change M.componentOf (f.dart.symm (f.dart d)) = M.componentOf d
        rw [Equiv.symm_apply_apply]
      right_inv := fun c ↦ by
        obtain ⟨d, rfl⟩ := N.componentOf_surjective c
        change N.componentOf (f.dart (f.dart.symm d)) = N.componentOf d
        rw [Equiv.apply_symm_apply] }
  have hcomp_iff (c : MapComponent M) (d : M.D) :
      M.componentOf d = c ↔ N.componentOf (f.dart d) = eComp c := by
    constructor
    · rintro rfl; rfl
    · intro h
      have h1 : eComp.symm (N.componentOf (f.dart d)) = M.componentOf d := by
        change M.componentOf (f.dart.symm (f.dart d)) = M.componentOf d
        rw [Equiv.symm_apply_apply]
      have h2 := congrArg eComp.symm h
      rw [h1, Equiv.symm_apply_apply] at h2
      exact h2
  let compIso (c : MapComponent M) : (componentMap M c).Iso (componentMap N (eComp c)) :=
    { dart :=
        { toFun := fun d ↦ ⟨f.dart d.1, (hcomp_iff c d.1).mp d.2⟩
          invFun := fun d ↦ ⟨f.dart.symm d.1,
            (hcomp_iff c _).mpr (by rw [Equiv.apply_symm_apply]; exact d.2)⟩
          left_inv := fun d ↦ Subtype.ext (f.dart.symm_apply_apply d.1)
          right_inv := fun d ↦ Subtype.ext (f.dart.apply_symm_apply d.1) }
      map_rot := fun d ↦ Subtype.ext (f.map_rot d.1)
      map_edgeRev := fun d ↦ Subtype.ext (f.map_edgeRev d.1) }
  refine (AddEquiv.piCongrRight fun c ↦
    interlaceQuotEquivOfConnectedIso (isConnectedMap_componentMap N (eComp c)) (compIso c)
      (defaultMapOrientation (componentMap M c))
      (defaultMapOrientation (componentMap N (eComp c)))).trans
    (addEquivPiCongrLeftMap
      (fun j ↦ ((componentMap N j).Edge → ℤ) ⧸
        interlaceRowSpan (componentMap N j) (defaultMapOrientation (componentMap N j)))
      eComp)

/-! ### 3. Theorem 4.9 (`\label{dualiso}`) and Theorem 4.10 (`\label{thm:planarsame}`) -/

private noncomputable def mapCriticalGroupPartialDualEquivOfConnected {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (A : Finset M.Edge) :
    mapCriticalGroup (partialDual M A) ≃+ mapCriticalGroup M := by
  let T := hM.exists_isSpanningQuasiTree.choose
  have hT := hM.exists_isSpanningQuasiTree.choose_spec
  let ω := defaultMapOrientation M
  let TA : Finset (partialDual M A).Edge := symmDiff T A
  have hTA : IsSpanningQuasiTree (partialDual M A) TA :=
    (isSpanningQuasiTree_partialDual_symmDiff_iff M A T).mp hT
  have hmat : interlaceMatrix (partialDual M A) (ω.toPartialDual A) TA = interlaceMatrix M ω T := by
    ext e f
    let e₀ : M.Edge := e; let f₀ : M.Edge := f
    let rotA : Equiv.Perm (partialDual M A).D :=
      edgeRevRestrict (partialDual M A) TA * (partialDual M A).rot
    let rotM : Equiv.Perm M.D := edgeRevRestrict M T * M.rot
    have hL : interlaceMatrix (partialDual M A) (ω.toPartialDual A) TA e f =
        interlaceEntry (partialDual M A) (ω.toPartialDual A) rotA e f :=
      interlaceMatrix_apply (partialDual M A) (ω.toPartialDual A) TA e f
    have hR : interlaceMatrix M ω T e₀ f₀ = interlaceEntry M ω rotM e₀ f₀ :=
      interlaceMatrix_apply M ω T e₀ f₀
    refine hL.trans ((?_ : interlaceEntry (partialDual M A) (ω.toPartialDual A) rotA e f =
      interlaceEntry M ω rotM e₀ f₀).trans hR.symm)
    let φ : (partialDual M A).D ≃ M.D := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hconj : φ.permCongr rotA = rotM := by
      ext d
      rw [Equiv.permCongr_apply]
      let uA : (partialDual M A).D := (partialDual M A).rot (φ.symm d)
      let uM : M.D := φ uA
      change φ (edgeRevRestrict (partialDual M A) TA uA) = edgeRevRestrict M T (M.rot d)
      have h1 : φ (edgeRevRestrict (partialDual M A) TA uA) =
          edgeRevRestrict M (symmDiff T A) uM := by
        have ha := congrArg φ (edgeRevRestrict_apply (partialDual M A) TA uA)
        have hb := edgeRevRestrict_apply M (symmDiff T A) uM
        refine ha.trans ((?_ : φ (if (partialDual M A).edgeOf uA ∈ TA
            then (partialDual M A).edgeRev uA else uA) = _).trans hb.symm)
        have hm : (partialDual M A).edgeOf uA ∈ TA ↔
            M.edgeOf uM ∈ symmDiff T A := Iff.rfl
        by_cases hc : M.edgeOf uM ∈ symmDiff T A
        · rw [ite_eq_left (hm.mpr hc), ite_eq_left hc]; rfl
        · rw [ite_eq_right (mt hm.mp hc), ite_eq_right hc]
      have h2 : edgeRevRestrict M (symmDiff T A) uM = edgeRevRestrict M T (M.rot d) := by
        change (edgeRevRestrict M (symmDiff T A) * (edgeRevRestrict M A * M.rot)) d =
          (edgeRevRestrict M T * M.rot) d
        have hsd : symmDiff (symmDiff T A) A = T := by
          ext x; simp only [Finset.mem_symmDiff]; tauto
        rw [← mul_assoc, edgeRevRestrict_mul_edgeRevRestrict, hsd]
      exact h1.trans h2
    by_cases hef : e = f
    · subst hef
      exact (interlaceEntry_self (partialDual M A) _ rotA e).trans
        (interlaceEntry_self M ω rotM e₀).symm
    · have hef₀ : e₀ ≠ f₀ := hef
      refine (interlaceEntry_eq_quadSign _ _ hef).trans
        ((?_ : quadSign rotA _ _ _ _ = quadSign rotM _ _ _ _).trans
          (interlaceEntry_eq_quadSign _ _ hef₀).symm)
      have hq := quadSign_permCongr φ rotA
        ((ω.toPartialDual A).head e) ((ω.toPartialDual A).tail e)
        ((ω.toPartialDual A).head f) ((ω.toPartialDual A).tail f)
      have h1 : φ ((ω.toPartialDual A).head e) = ω.head e₀ :=
        MapOrientation.toPartialDual_head ω A e
      have h2 : φ ((ω.toPartialDual A).tail e) = ω.tail e₀ :=
        MapOrientation.toPartialDual_tail ω A e
      have h3 : φ ((ω.toPartialDual A).head f) = ω.head f₀ :=
        MapOrientation.toPartialDual_head ω A f
      have h4 : φ ((ω.toPartialDual A).tail f) = ω.tail f₀ :=
        MapOrientation.toPartialDual_tail ω A f
      rw [hconj, h1, h2, h3, h4] at hq
      exact hq.symm
  let φE : M.Edge ≃ (partialDual M A).Edge := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmat' : (interlaceMatrix (partialDual M A) (ω.toPartialDual A) TA + 1).submatrix φE φE =
      interlaceMatrix M ω T + 1 := by
    ext i j
    have hij := congrFun (congrFun hmat (φE i)) (φE j)
    by_cases h : i = j
    · subst h
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.one_apply_eq]
      exact congrArg (· + 1) hij
    · have hφ : φE i ≠ φE j := fun hc ↦ h (φE.injective hc)
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.one_apply_ne hφ, Matrix.one_apply_ne h, add_zero, add_zero]
      exact hij
  exact (mapCriticalGroupEquivInterlaceCokernel hTA (ω.toPartialDual A)).trans <|
    (rowCokernelEquivSubmatrix φE
      (interlaceMatrix (partialDual M A) (ω.toPartialDual A) TA + 1)).symm.trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hmat')).toAddEquiv.trans
        (mapCriticalGroupEquivInterlaceCokernel hT ω).symm

/-- **Theorem 4.9 (`\label{dualiso}`)**: for any combinatorial map `M` and edge subset `A`,
`mapCriticalGroup (partialDual M A)` is isomorphic to `mapCriticalGroup M`. -/
noncomputable def mapCriticalGroupPartialDualEquiv (M : PaperLib.RibbonGraph.{u})
    (A : Finset M.Edge) :
    mapCriticalGroup (partialDual M A) ≃+ mapCriticalGroup M := by
  classical
  let P := partialDual M A
  have horb (x y : M.D) :
      P.componentOf x = P.componentOf y ↔ M.componentOf x = M.componentOf y := by
    let xP : P.D := x; let yP : P.D := y
    change P.componentOf xP = P.componentOf yP ↔ M.componentOf x = M.componentOf y
    rw [P.componentOf_eq_componentOf_iff, M.componentOf_eq_componentOf_iff]
    exact Setoid.ext_iff.mp (orbitRel_partialDual M A) x y
  let eComp : MapComponent P ≃ MapComponent M :=
    { toFun := Quotient.lift (fun d : M.D ↦ M.componentOf d)
        fun d₁ d₂ h ↦ (horb d₁ d₂).mp (Quotient.sound h)
      invFun := Quotient.lift (fun d : M.D ↦ P.componentOf d)
        fun d₁ d₂ h ↦ (horb d₁ d₂).mpr (Quotient.sound h)
      left_inv := fun c ↦ by obtain ⟨d, rfl⟩ := P.componentOf_surjective c; rfl
      right_inv := fun c ↦ by obtain ⟨d, rfl⟩ := M.componentOf_surjective c; rfl }
  have hmem (c' : MapComponent P) (d : M.D) :
      P.componentOf d = c' ↔ M.componentOf d = eComp c' := by
    constructor
    · rintro rfl; rfl
    · intro h; exact eComp.injective h
  let Ac (c : MapComponent M) : Finset (componentMap M c).Edge :=
    Finset.univ.filter fun e ↦ componentEdgeSigmaEquiv M ⟨c, e⟩ ∈ A
  let fIso (c' : MapComponent P) :
      (componentMap P c').Iso (partialDual (componentMap M (eComp c'))
        (Ac (eComp c'))) :=
    { dart := Equiv.subtypeEquivRight (hmem c')
      map_rot := fun d ↦ by
        apply Subtype.ext
        change edgeRevRestrict M A (M.rot d.1) =
          (edgeRevRestrict (componentMap M (eComp c')) (Ac (eComp c'))
            ((componentMap M (eComp c')).rot ⟨d.1, (hmem c' d.1).mp d.2⟩)).1
        rw [edgeRevRestrict_apply, edgeRevRestrict_apply]
        have hm : (componentMap M (eComp c')).edgeOf
            ((componentMap M (eComp c')).rot ⟨d.1, (hmem c' d.1).mp d.2⟩) ∈ Ac (eComp c') ↔
            M.edgeOf (M.rot d.1) ∈ A := by
          simp only [Ac, Finset.mem_filter, Finset.mem_univ, true_and,
            componentEdgeSigmaEquiv_edgeOf]
          rfl
        by_cases hA : M.edgeOf (M.rot d.1) ∈ A
        · rw [ite_eq_left hA, ite_eq_left (hm.mpr hA)]; rfl
        · rw [ite_eq_right hA, ite_eq_right (mt hm.mp hA)]; rfl
      map_edgeRev := fun _ ↦ rfl }
  refine (mapCriticalGroupEquivPiComponent P).trans <|
    (AddEquiv.piCongrRight fun c' ↦ (Iso.mapCriticalGroupEquiv (fIso c')).trans
      (mapCriticalGroupPartialDualEquivOfConnected
        (isConnectedMap_componentMap M (eComp c')) (Ac (eComp c')))).trans <|
      (addEquivPiCongrLeftMap (fun c ↦ mapCriticalGroup (componentMap M c)) eComp).trans
        (mapCriticalGroupEquivPiComponent M).symm

/-- Geometric-dual specialization `K(M^*) ≃+ K(M)` of Theorem 4.9 (`\label{dualiso}`). -/
noncomputable def mapCriticalGroupChmutovDualEquiv (M : PaperLib.RibbonGraph.{u}) :
    mapCriticalGroup (chmutovDual M) ≃+ mapCriticalGroup M :=
  mapCriticalGroupPartialDualEquiv M Finset.univ

private noncomputable def mapCriticalGroupMirrorMapEquivOfConnected {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) :
    mapCriticalGroup (mirrorMap M) ≃+ mapCriticalGroup M := by
  let T := hM.exists_isSpanningQuasiTree.choose
  have hT := hM.exists_isSpanningQuasiTree.choose_spec
  let ω := defaultMapOrientation M
  have hTm : IsSpanningQuasiTree (mirrorMap M) T := (isSpanningQuasiTree_mirrorMap_iff M T).mpr hT
  let φE : M.Edge ≃ (mirrorMap M).Edge := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmat : (interlaceMatrix (mirrorMap M) ω.toMirrorMap T + 1).submatrix φE φE =
      matrixNegSet (interlaceMatrix M ω T)ᵀ T + 1 := by
    ext i j
    have hij := congrFun (congrFun (interlaceMatrix_mirrorMap M ω T) (φE i)) (φE j)
    by_cases h : i = j
    · subst h
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.one_apply_eq]
      exact congrArg (· + 1) hij
    · have hφ : φE i ≠ φE j := fun hc ↦ h (φE.injective hc)
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.one_apply_ne hφ, Matrix.one_apply_ne h, add_zero, add_zero]
      exact hij
  have htr : (interlaceMatrix M ω T)ᵀ + 1 = (interlaceMatrix M ω T + 1)ᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_one]
  exact (mapCriticalGroupEquivInterlaceCokernel hTm ω.toMirrorMap).trans <|
    (rowCokernelEquivSubmatrix φE
      (interlaceMatrix (mirrorMap M) ω.toMirrorMap T + 1)).symm.trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hmat)).toAddEquiv.trans <|
        (rowCokernelMatrixNegSetAddOneEquiv (interlaceMatrix M ω T)ᵀ T).trans <|
          (Submodule.quotEquivOfEq _ _ (congrArg rowSpan htr)).toAddEquiv.trans <|
            (rowCokernelEquivTranspose (interlaceMatrix M ω T + 1)).trans
              (mapCriticalGroupEquivInterlaceCokernel hT ω).symm

/-- **Theorem 4.10 (`\label{thm:planarsame}`)**: reversing the surface orientation (`mirrorMap M`)
preserves the critical group `mapCriticalGroup M` up to additive isomorphism. -/
noncomputable def mapCriticalGroupMirrorMapEquiv (M : PaperLib.RibbonGraph.{u}) :
    mapCriticalGroup (mirrorMap M) ≃+ mapCriticalGroup M := by
  let P := mirrorMap M
  have horb (x y : M.D) :
      P.componentOf x = P.componentOf y ↔ M.componentOf x = M.componentOf y := by
    let xP : P.D := x; let yP : P.D := y
    change P.componentOf xP = P.componentOf yP ↔ M.componentOf x = M.componentOf y
    rw [P.componentOf_eq_componentOf_iff, M.componentOf_eq_componentOf_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g.1, (SetLike.ext_iff.mp (monodromyGroup_mirrorMap M) g.1).mp g.2⟩, hg⟩,
      fun ⟨g, hg⟩ ↦ ⟨⟨g.1, (SetLike.ext_iff.mp (monodromyGroup_mirrorMap M) g.1).mpr g.2⟩, hg⟩⟩
  let eComp : MapComponent (mirrorMap M) ≃ MapComponent M :=
    { toFun := Quotient.lift (fun d : M.D ↦ M.componentOf d)
        fun d₁ d₂ h ↦ (horb d₁ d₂).mp (Quotient.sound h)
      invFun := Quotient.lift (fun d : M.D ↦ (mirrorMap M).componentOf d)
        fun d₁ d₂ h ↦ (horb d₁ d₂).mpr (Quotient.sound h)
      left_inv := fun c ↦ by obtain ⟨d, rfl⟩ := (mirrorMap M).componentOf_surjective c; rfl
      right_inv := fun c ↦ by obtain ⟨d, rfl⟩ := M.componentOf_surjective c; rfl }
  have hmem (c' : MapComponent (mirrorMap M)) (d : M.D) :
      (mirrorMap M).componentOf d = c' ↔ M.componentOf d = eComp c' := by
    constructor
    · rintro rfl; rfl
    · intro h; exact eComp.injective h
  let fIso (c' : MapComponent (mirrorMap M)) :
      (componentMap (mirrorMap M) c').Iso (mirrorMap (componentMap M (eComp c'))) :=
    { dart := Equiv.subtypeEquivRight (hmem c')
      map_rot := fun d ↦ Subtype.ext rfl
      map_edgeRev := fun _ ↦ rfl }
  refine (mapCriticalGroupEquivPiComponent (mirrorMap M)).trans <|
    (AddEquiv.piCongrRight fun c' ↦ (Iso.mapCriticalGroupEquiv (fIso c')).trans
      (mapCriticalGroupMirrorMapEquivOfConnected
        (isConnectedMap_componentMap M (eComp c')))).trans <|
      (addEquivPiCongrLeftMap (fun c ↦ mapCriticalGroup (componentMap M c)) eComp).trans
        (mapCriticalGroupEquivPiComponent M).symm

/-! ### 4. Section 5 (`\label{sec:connections}`): Classical Critical Group Connections -/

private lemma card_le_of_spanningTree_of_isSpanningQuasiTree {M : PaperLib.RibbonGraph.{u}}
    {T T' : Finset M.Edge} (hT : (T : Set M.Edge) ∈ (underlyingGraph M).spanningTreeSets)
    (hT' : IsSpanningQuasiTree M T') :
    T.card ≤ T'.card := by
  have hT_card := ((mem_spanningTreeSets_underlyingGraph_iff M T).mp hT).2
  obtain ⟨hQ', hv'⟩ := (isSpanningQuasiTree_iff M T').mp hT'
  have hg' := two_mul_mapGenus_eq hQ'.isConnectedMap
  rw [hv', ← hT_card, edgeCount_inducedSubmap, (isQuasiTree_iff _).mp hQ'] at hg'
  omega

/-- **Lemma 5.1 (`\label{lem:remarksbefore}`)**: for a directed connected map `(M, ω)`, a spanning
tree `T` of `underlyingGraph M`, and an edge `e ∈ T`, row `e` of `interlaceMatrix M ω T + 1` equals
the signed incidence vector of the fundamental cocycle `C*(T, e)` in `underlyingGraph M`. -/
theorem interlaceMatrix_add_one_row_eq_signedFundCocycleVec {M : PaperLib.RibbonGraph.{u}}
    (ω : MapOrientation M) {T : Finset M.Edge}
    (hT : (T : Set M.Edge) ∈ (underlyingGraph M).spanningTreeSets)
    {e : M.Edge} (he : e ∈ T) (f : M.Edge) :
    (interlaceMatrix M ω T + 1) e f =
      signedFundCocycleVec (underlyingGraph M) ω.underlyingOrientation hT
        ⟨e, by simp⟩ he ⟨f, by simp⟩ := by
  classical
  have : Nonempty M.D := ⟨ω.head e⟩
  let G := underlyingGraph M
  let o := ω.underlyingOrientation
  let eG : E(G) := ⟨e, by simp [G]⟩
  let fG : E(G) := ⟨f, by simp [G]⟩
  have hT_sqt : IsSpanningQuasiTree M T := IsSpanningQuasiTree.of_mem_spanningTreeSets hT
  by_cases hfe : f = e
  · subst hfe
    rw [signedFundCocycleVec_self]
    simp
  · have htree_zero : ∀ {g : M.Edge}, g ∈ T → g ≠ e → interlaceMatrix M ω T e g = 0 := by
      intro g hg hge
      by_contra hne
      have hinter := (areInterlacedIn_partialDual_iff ω T e g).mpr hne
      have hT' := (isSpanningQuasiTree_symmDiff_pair_iff hT_sqt e g).mpr hinter
      have hle := card_le_of_spanningTree_of_isSpanningQuasiTree hT hT'
      have heq_set : symmDiff T {e, g} = (T.erase e).erase g := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        by_cases hxe : x = e <;> by_cases hxg : x = g
        · subst hxe; exact absurd hxg hge.symm
        · subst hxe; simp_all
        · subst hxg; simp_all
        · simp [hxe, hxg]
      rw [heq_set, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hge, hg⟩),
        Finset.card_erase_of_mem he] at hle
      have : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨e, he, g, hg, hge.symm⟩
      omega
    let τ : Equiv.Perm M.D := (partialDual M T).rot
    have hτ : IsCyclicPerm τ := (isSpanningQuasiTree_iff_isCyclicPerm M T).mp hT_sqt
    let eh := ω.head e; let et := ω.tail e
    let s := headToTailSteps M ω τ e
    have hs_eq : s = cyclicIdx hτ eh et := headToTailSteps_eq_cyclicIdx ω hτ e
    have hs_spec := headToTailSteps_spec M ω τ hτ e
    let N := Fintype.card M.D
    have hper := minimalPeriod_eq_card_of_isCyclicPerm hτ eh
    have hpowN : (τ ^ N) eh = eh := by
      have hp := Function.iterate_minimalPeriod (f := τ) (x := eh)
      rwa [hper, ← Equiv.Perm.coe_pow] at hp
    let Cplus : Set M.D := {d : M.D | cyclicIdx hτ eh d < s}
    have heh_mem : eh ∈ Cplus := by
      change cyclicIdx hτ eh eh < s
      rw [cyclicIdx_zero]
      exact hs_spec.1
    have het_not : et ∉ Cplus := by simp [Cplus, hs_eq]
    have hmem_int {d : M.D} (hdeh : d ≠ eh) :
        d ∈ dartInterval M ω τ e ↔ d ∈ Cplus := by
      rw [mem_dartInterval_iff_cyclicIdx ω hτ e d]
      have hpos : 0 < cyclicIdx hτ eh d := Nat.pos_of_ne_zero fun h ↦ by
        have hp := (cyclicIdx_spec hτ eh d).2
        rw [h, pow_zero, Equiv.Perm.one_apply] at hp
        exact hdeh hp.symm
      exact and_iff_right hpos
    have hσe_inv : ∀ d : M.D, (edgeRevRestrict M {e} * τ) d ∈ Cplus ↔ d ∈ Cplus := fun d ↦ by
      have hsingle : edgeRevRestrict M {e} = Equiv.swap eh et := by
        simpa [eh, et] using edgeRevRestrict_singleton M eh
      rw [Equiv.Perm.mul_apply, hsingle]
      set i := cyclicIdx hτ eh d
      have hi := cyclicIdx_spec hτ eh d
      by_cases his : i + 1 = s
      · have hτd : τ d = et := by
          rw [← hi.2, ← Equiv.Perm.mul_apply, ← pow_succ', his, hs_spec.2.2.1]
        rw [hτd, Equiv.swap_apply_right]
        exact ⟨fun _ ↦ by dsimp [Cplus]; omega, fun _ ↦ heh_mem⟩
      · by_cases hiN : i + 1 = N
        · have hτd : τ d = eh := by
            rw [← hi.2, ← Equiv.Perm.mul_apply, ← pow_succ', hiN, hpowN]
          rw [hτd, Equiv.swap_apply_left]
          exact ⟨fun h ↦ absurd h het_not, fun h ↦ by dsimp [Cplus] at h; omega⟩
        · have hi1_lt : i + 1 < N := by omega
          have hτd_eq : τ d = (τ ^ (i + 1)) eh := by
            rw [← hi.2, ← Equiv.Perm.mul_apply, ← pow_succ']
          have hidx_τd : cyclicIdx hτ eh (τ d) = i + 1 := by
            rw [hτd_eq]; exact cyclicIdx_pow hτ eh hi1_lt
          have hne_eh : τ d ≠ eh := fun h ↦ by
            rw [h, cyclicIdx_zero] at hidx_τd; omega
          have hne_et : τ d ≠ et := fun h ↦ by
            rw [h, ← hs_eq] at hidx_τd; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne_eh hne_et]
          simp only [Cplus, Set.mem_ofPred, hidx_τd]
          omega
    have htree_rev : ∀ d : M.D, M.edgeOf d ∈ T.erase e → (M.edgeRev d ∈ Cplus ↔ d ∈ Cplus) := by
      intro d hd
      obtain ⟨hne_e, hdT⟩ := Finset.mem_erase.mp hd
      let g := M.edgeOf d
      have hg0 : interlaceEntry M ω τ e g = 0 := by
        rw [← interlaceMatrix_apply M ω T e g]
        exact htree_zero hdT hne_e
      have h4 := fourDart_pairwise_ne ω hne_e.symm
      rw [interlaceEntry_eq_dartInterval_diff ω hτ e g,
        if_congr (hmem_int h4.2.1.symm) rfl rfl,
        if_congr (hmem_int h4.2.2.1.symm) rfl rfl] at hg0
      have hht : ω.head g ∈ Cplus ↔ ω.tail g ∈ Cplus := by
        by_cases hh : ω.head g ∈ Cplus <;> by_cases ht : ω.tail g ∈ Cplus
        · exact ⟨fun _ ↦ ht, fun _ ↦ hh⟩
        · rw [ite_eq_left hh, ite_eq_right ht] at hg0; norm_num at hg0
        · rw [ite_eq_right hh, ite_eq_left ht] at hg0; norm_num at hg0
        · exact ⟨fun h ↦ absurd h hh, fun h ↦ absurd h ht⟩
      rcases ω.eq_head_or_eq_tail d with hd_eq | hd_eq
      · change M.edgeRev d ∈ Cplus ↔ d ∈ Cplus
        rw [hd_eq, MapOrientation.edgeRev_head]; exact hht.symm
      · change M.edgeRev d ∈ Cplus ↔ d ∈ Cplus
        rw [hd_eq, MapOrientation.edgeRev_tail]; exact hht
    have hres_inv : ∀ z : M.D, edgeRevRestrict M (T.erase e) z ∈ Cplus ↔ z ∈ Cplus := fun z ↦ by
      rw [edgeRevRestrict_apply]
      split_ifs with hz
      · exact htree_rev z hz
      · exact Iff.rfl
    have hrot_inv : ∀ d : M.D, M.rot d ∈ Cplus ↔ d ∈ Cplus := fun d ↦ by
      have hsymm : symmDiff ({e} : Finset M.Edge) T = T.erase e := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hx : x = e
        · subst hx; simp [he]
        · simp [hx]
      have hmul : edgeRevRestrict M {e} * τ = edgeRevRestrict M (T.erase e) * M.rot := by
        dsimp only [τ]
        rw [rot_partialDual, ← mul_assoc, edgeRevRestrict_mul_edgeRevRestrict, hsymm]
      have h1 := hσe_inv d
      rwa [hmul, Equiv.Perm.mul_apply, hres_inv] at h1
    have hzpow_inv : ∀ (k : ℤ) (d : M.D), (M.rot ^ k) d ∈ Cplus ↔ d ∈ Cplus := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih =>
        intro d; rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, hrot_inv, ih]
      | pred k ih =>
        intro d
        rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        have := hrot_inv (M.rot⁻¹ ((M.rot ^ (-k : ℤ)) d))
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
        exact this.symm.trans (ih d)
    have hvert_inv : ∀ d₁ d₂ : M.D, M.vertexOf d₁ = M.vertexOf d₂ → (d₁ ∈ Cplus ↔ d₂ ∈ Cplus) := by
      intro d₁ d₂ hv
      obtain ⟨k, rfl⟩ := M.vertexOf_eq_vertexOf_iff.mp hv
      exact (hzpow_inv k d₁).symm
    let Vplus : Set (Option M.Vertex) := {v | ∃ d ∈ Cplus, v = some (M.vertexOf d)}
    have hsome_Vplus (d : M.D) : some (M.vertexOf d) ∈ Vplus ↔ d ∈ Cplus := by
      refine ⟨fun ⟨d', hd', hEq⟩ ↦ (hvert_inv d d' (Option.some.inj hEq)).mpr hd',
        fun hd ↦ ⟨d, hd, rfl⟩⟩
    have hwalk_inv : ∀ {u v : Option M.Vertex},
        ((G.restrict (T : Set M.Edge)).deleteEdges {e}).Reachable u v →
        (u ∈ Vplus ↔ v ∈ Vplus) := by
      intro u v hr
      obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
      clear hr
      induction p with
      | nil => exact Iff.rfl
      | @cons a b c g hlk _ ih =>
        rw [Graph.deleteEdges_isLink, Graph.restrict_isLink, isLink_underlyingGraph_iff] at hlk
        obtain ⟨⟨hgT, d, rfl, rfl, rfl⟩, hge⟩ := hlk
        have hd_era : M.edgeOf d ∈ T.erase e := Finset.mem_erase.mpr ⟨hge, hgT⟩
        exact ((hsome_Vplus d).trans ((htree_rev d hd_era).symm.trans
          (hsome_Vplus (M.edgeRev d)).symm)).trans ih
    have hhead_V : (o.head eG).1 ∈ Vplus := by
      dsimp only [o, eG]; rw [MapOrientation.coe_underlyingOrientation_head]
      exact (hsome_Vplus eh).mpr heh_mem
    have htail_notV : (o.tail eG).1 ∉ Vplus := by
      dsimp only [o, eG]; rw [MapOrientation.coe_underlyingOrientation_tail]
      exact mt (hsome_Vplus et).mp het_not
    have hlink_tree : (G.restrict (T : Set M.Edge)).IsLink eG.1 (o.tail eG).1 (o.head eG).1 :=
      ⟨he, o.isLink eG⟩
    have hVplus_iff (d : M.D) :
        some (M.vertexOf d) ∈ fundCocycleHeadSet o (T : Set M.Edge) eG ↔ d ∈ Cplus := by
      rw [← hsome_Vplus d, fundCocycleHeadSet_def, Set.mem_ofPred]
      constructor
      · intro hr
        exact (hwalk_inv hr).mp hhead_V
      · intro hv
        have hvV : some (M.vertexOf d) ∈ V(G) := by
          rw [vertexSet_underlyingGraph_of_nonempty]; exact ⟨_, rfl⟩
        have hreach : (G.restrict (T : Set M.Edge)).Reachable (o.tail eG).1 (some (M.vertexOf d)) :=
          hT.2.isTree.connected.reachable (by simp) (by simpa using hvV)
        rcases hlink_tree.reachable_iff_reachable_deleteEdges_or.mp hreach with htr | hhr
        · exact absurd ((hwalk_inv htr).mpr hv) htail_notV
        · exact hhr
    have h4f := fourDart_pairwise_ne ω (Ne.symm hfe)
    rw [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hfe), add_zero, interlaceMatrix_apply,
      interlaceEntry_eq_dartInterval_diff ω hτ e f,
      if_congr (hmem_int h4f.2.1.symm) rfl rfl,
      if_congr (hmem_int h4f.2.2.1.symm) rfl rfl,
      signedFundCocycleVec_def]
    change (if ω.head f ∈ Cplus then (1 : ℤ) else 0) - (if ω.tail f ∈ Cplus then 1 else 0) =
      (if (o.head fG).1 ∈ fundCocycleHeadSet o (T : Set M.Edge) eG then 1 else 0) -
        (if (o.tail fG).1 ∈ fundCocycleHeadSet o (T : Set M.Edge) eG then 1 else 0)
    dsimp only [o, fG]
    rw [MapOrientation.coe_underlyingOrientation_head,
      MapOrientation.coe_underlyingOrientation_tail,
      if_congr (hVplus_iff (ω.head f)) rfl rfl,
      if_congr (hVplus_iff (ω.tail f)) rfl rfl]

/-- Canonical edge equivalence `E(underlyingGraph M) ≃ M.Edge` since `E(underlyingGraph M) = univ`.
-/
def edgeEquivUnderlyingGraph (M : PaperLib.RibbonGraph.{u}) :
    E(underlyingGraph M) ≃ M.Edge where
  toFun e := e.1
  invFun e := ⟨e, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Theorem 5.3 (`\label{prop:plane}`, matrix equality)**: for any directed plane map `(M, ω)` and
spanning tree `T` of `underlyingGraph M`, the signed cycle--cocycle matrix `M(G⃗, T)` equals
`interlaceMatrix M ω T + 1`. -/
theorem IsPlaneMap.interlaceMatrix_add_one_eq_signedCycleCocycleMatrix
    {M : PaperLib.RibbonGraph.{u}} (hM : IsPlaneMap M) (ω : MapOrientation M) {T : Finset M.Edge}
    (hT : (T : Set M.Edge) ∈ (underlyingGraph M).spanningTreeSets) :
    (interlaceMatrix M ω T + 1).submatrix
        (edgeEquivUnderlyingGraph M) (edgeEquivUnderlyingGraph M) =
      signedCycleCocycleMatrix (underlyingGraph M) ω.underlyingOrientation hT := by
  classical
  have hT_sqt : IsSpanningQuasiTree M T := IsSpanningQuasiTree.of_mem_spanningTreeSets hT
  have hT_card := ((mem_spanningTreeSets_underlyingGraph_iff M T).mp hT).2
  ext e f
  simp only [Matrix.submatrix_apply, edgeEquivUnderlyingGraph, Equiv.coe_fn_mk]
  by_cases heT : e.1 ∈ (T : Set M.Edge)
  · rw [signedCycleCocycleMatrix_apply_mem _ hT heT]
    exact interlaceMatrix_add_one_row_eq_signedFundCocycleVec ω hT (Finset.mem_coe.mp heT) f.1
  · rw [signedCycleCocycleMatrix_apply_notMem _ hT heT]
    by_cases hef : e = f
    · subst hef; simp [signedFundCycleVec_self]
    · have hef_val : e.1 ≠ f.1 := fun h ↦ hef (Subtype.ext h)
      by_cases hfT : f.1 ∈ (T : Set M.Edge)
      · have hSkew := congrFun (congrFun (interlaceMatrix_transpose M ω T) f.1) e.1
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hSkew
        have hf_row := interlaceMatrix_add_one_row_eq_signedFundCocycleVec ω hT
          (Finset.mem_coe.mp hfT) e.1
        rw [Matrix.add_apply, Matrix.one_apply_ne hef_val.symm, add_zero] at hf_row
        rw [Matrix.add_apply, Matrix.one_apply_ne hef_val, add_zero, hSkew, hf_row,
          signedFundCycleVec_apply_eq_neg_signedFundCocycleVec _ hT f hfT e heT]
      · rw [signedFundCycleVec_apply_of_notMem_tree _ hT e heT hfT,
          ite_eq_right (Ne.symm hef), Matrix.add_apply, Matrix.one_apply_ne hef_val, add_zero]
        by_contra hne
        have hinter := (areInterlacedIn_partialDual_iff ω T e.1 f.1).mpr hne
        have hT' := (isSpanningQuasiTree_symmDiff_pair_iff hT_sqt e.1 f.1).mpr hinter
        have hT'_tree := (hM.isSpanningQuasiTree_iff_mem_spanningTreeSets _).mp hT'
        have hT'_card := ((mem_spanningTreeSets_underlyingGraph_iff M _).mp hT'_tree).2
        have hins : symmDiff T {e.1, f.1} = insert e.1 (insert f.1 T) := by
          ext x
          simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
          have he' : e.1 ∉ T := heT; have hf' : f.1 ∉ T := hfT
          by_cases hxe : x = e.1 <;> by_cases hxf : x = f.1 <;> simp_all
        rw [hins, Finset.card_insert_of_notMem (by simp [hef_val, show e.1 ∉ T from heT]),
          Finset.card_insert_of_notMem (show f.1 ∉ T from hfT)] at hT'_card
        omega

/-- **Theorem 5.3 (`\label{prop:plane}`, group isomorphism)**: the critical group of any plane map
is isomorphic to the classical critical group of its underlying abstract multigraph. -/
noncomputable def IsPlaneMap.mapCriticalGroupEquivClassical {M : PaperLib.RibbonGraph.{u}}
    (hM : IsPlaneMap M) :
    mapCriticalGroup M ≃+ classicalCriticalGroup (underlyingGraph M) := by
  classical
  let G := underlyingGraph M
  let _ : Finite V(G) := Set.toFinite _
  let _ : Fintype E(G) := Fintype.ofEquiv M.Edge (edgeEquivUnderlyingGraph M).symm
  have hconn : G.Connected := (connected_underlyingGraph_iff M).mpr ((isPlaneMap_iff M).mp hM).1
  have hpos := hconn.spanningTreeCount_pos
  rw [Graph.spanningTreeCount_def, Set.ncard_pos G.finite_spanningTreeSets] at hpos
  let S := hpos.choose
  have hS := hpos.choose_spec
  let T : Finset M.Edge := S.toFinset
  have hT : (T : Set M.Edge) ∈ G.spanningTreeSets := by rwa [Set.coe_toFinset]
  have hT_sqt : IsSpanningQuasiTree M T := IsSpanningQuasiTree.of_mem_spanningTreeSets hT
  let ω := defaultMapOrientation M
  have hmat := hM.interlaceMatrix_add_one_eq_signedCycleCocycleMatrix ω hT
  exact (mapCriticalGroupEquivInterlaceCokernel hT_sqt ω).trans <|
    (rowCokernelEquivSubmatrix (edgeEquivUnderlyingGraph M)
      (interlaceMatrix M ω T + 1)).symm.trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hmat)).toAddEquiv.trans
        (classicalCriticalGroupEquivCycleCocycle ω.underlyingOrientation hT).symm

/-- **Bouchet delta-matroid fundamental circuit pair (§5 Remark)**: for a spanning quasi-tree `T` of
`M` and edge `e`, the disjoint pair `(X, Y)` of subsets of `E \ {e}` indexing edges interlaced with
`e` in `(partialDual M T).rot` inside `T` and outside `T` respectively. -/
noncomputable def bouchetFundCircuitPair (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge)
    (e : M.Edge) : Finset M.Edge × Finset M.Edge :=
  let S : Finset M.Edge :=
    @Finset.filter M.Edge (fun f ↦ f ≠ e ∧ IsSpanningQuasiTree M (symmDiff T {e, f}))
      (Classical.decPred _) Finset.univ
  (S ∩ T, S \ T)

/-- **§5 Remark (Bouchet fundamental circuit blocking & row support)**: for any spanning quasi-tree
`T` of `M` and edge `e`, `(X, Y) = bouchetFundCircuitPair M T e` satisfies Bouchet's blocking
conditions (1)--(2) and `X ∪ Y ∪ {e}` is the exact support of row `e` of
`interlaceMatrix M ω T + 1`. -/
theorem bouchetFundCircuitPair_spec {M : PaperLib.RibbonGraph.{u}} {T : Finset M.Edge}
    (hT : IsSpanningQuasiTree M T) (ω : MapOrientation M) (e : M.Edge) :
    let XY := bouchetFundCircuitPair M T e
    Disjoint XY.1 XY.2 ∧ e ∉ XY.1 ∪ XY.2 ∧
      (e ∈ T → ¬ ∃ T' : Finset M.Edge, IsSpanningQuasiTree M T' ∧
        XY.1 ⊆ T' ∧ T' ⊆ (Finset.univ.erase e) \ XY.2) ∧
      (e ∉ T → ¬ ∃ T' : Finset M.Edge, IsSpanningQuasiTree M T' ∧
        insert e XY.1 ⊆ T' ∧ T' ⊆ Finset.univ \ XY.2) ∧
      ∀ f : M.Edge, (interlaceMatrix M ω T + 1) e f ≠ 0 ↔ f ∈ insert e (XY.1 ∪ XY.2) := by
  dsimp only [bouchetFundCircuitPair]
  let pS : M.Edge → Prop := fun f ↦ f ≠ e ∧ IsSpanningQuasiTree M (symmDiff T {e, f})
  set S : Finset M.Edge := @Finset.filter M.Edge pS (Classical.decPred _) Finset.univ with hS_def
  have hmem_S (f : M.Edge) : f ∈ S ↔ f ≠ e ∧ IsSpanningQuasiTree M (symmDiff T {e, f}) := by
    rw [hS_def]; exact @Finset.mem_filter M.Edge pS (Classical.decPred _) Finset.univ f |>.trans
      (and_iff_right (Finset.mem_univ f))
  classical
  let B_T := partialDual M T
  have hB : IsBouquet B_T := (isSpanningQuasiTree_iff_isBouquet_partialDual M T).mp hT
  have hblock : ¬ ∃ S' : Finset M.Edge, IsSpanningQuasiTree B_T S' ∧
      e ∈ S' ∧ Disjoint S' S := by
    rintro ⟨S', hS', heS', hdisj⟩
    let S'_B : Finset B_T.Edge := S'
    let eB : B_T.Edge := e
    have hdet1 :
        (finsetSubmatrix (bouquetInterlaceMatrix B_T (ω.toPartialDual T)) S'_B).det = 1 := by
      have hd := det_finsetSubmatrix_bouquetInterlaceMatrix hB (ω.toPartialDual T) S'_B
      rwa [ite_eq_left hS'] at hd
    have hrow0 : ∀ j : {x : B_T.Edge // x ∈ S'_B},
        finsetSubmatrix (bouquetInterlaceMatrix B_T (ω.toPartialDual T)) S'_B
          ⟨eB, heS'⟩ j = 0 := by
      intro j
      rw [finsetSubmatrix_apply]
      have hpd := congrFun (congrFun (bouquetInterlaceMatrix_partialDual M ω T) e) j.1
      change bouquetInterlaceMatrix B_T (ω.toPartialDual T) eB j.1 =
        interlaceMatrix M ω T e j.1 at hpd
      rw [hpd]
      by_cases hje : (j.1 : M.Edge) = e
      · rw [hje, interlaceMatrix_diag]
      · by_contra hne
        have hinter := (areInterlacedIn_partialDual_iff ω T e j.1).mpr hne
        have hsqt := (isSpanningQuasiTree_symmDiff_pair_iff hT e j.1).mpr hinter
        have hjS : (j.1 : M.Edge) ∈ S := (hmem_S j.1).mpr ⟨hje, hsqt⟩
        exact Finset.disjoint_left.mp hdisj j.2 hjS
    have hdet0 := Matrix.det_eq_zero_of_row_eq_zero (⟨eB, heS'⟩ : {x : B_T.Edge // x ∈ S'_B})
      (fun j ↦ hrow0 j)
    omega
  have hus : S ∩ T ∪ S \ T = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  refine ⟨Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2,
    fun hm ↦ ((hmem_S e).mp (hus ▸ hm)).1 rfl, ?_, ?_, ?_⟩
  · intro heT ⟨T', hT', hsub1, hsub2⟩
    refine hblock ⟨symmDiff T' T, (isSpanningQuasiTree_partialDual_symmDiff_iff M T T').mp hT', ?_,
      Finset.disjoint_left.mpr fun f hf_sd hfS ↦ ?_⟩
    · have he_not_T' : e ∉ T' := fun h ↦ by have := hsub2 h; simp at this
      simp [Finset.mem_symmDiff, heT, he_not_T']
    · by_cases hfT : f ∈ T
      · have hfT' : f ∈ T' := hsub1 (Finset.mem_inter.mpr ⟨hfS, hfT⟩)
        simp [Finset.mem_symmDiff, hfT, hfT'] at hf_sd
      · have hfT' : f ∉ T' := fun h ↦ (Finset.mem_sdiff.mp (hsub2 h)).2
          (Finset.mem_sdiff.mpr ⟨hfS, hfT⟩)
        simp [Finset.mem_symmDiff, hfT, hfT'] at hf_sd
  · intro he_not_T ⟨T', hT', hsub1, hsub2⟩
    refine hblock ⟨symmDiff T' T, (isSpanningQuasiTree_partialDual_symmDiff_iff M T T').mp hT', ?_,
      Finset.disjoint_left.mpr fun f hf_sd hfS ↦ ?_⟩
    · have heT' : e ∈ T' := hsub1 (Finset.mem_insert_self e _)
      simp [Finset.mem_symmDiff, he_not_T, heT']
    · by_cases hfT : f ∈ T
      · have hfT' : f ∈ T' := hsub1 (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hfS, hfT⟩))
        simp [Finset.mem_symmDiff, hfT, hfT'] at hf_sd
      · have hfT' : f ∉ T' := fun h ↦ (Finset.mem_sdiff.mp (hsub2 h)).2
          (Finset.mem_sdiff.mpr ⟨hfS, hfT⟩)
        simp [Finset.mem_symmDiff, hfT, hfT'] at hf_sd
  · intro f
    rw [hus]
    by_cases hfe : f = e
    · subst hfe; simp
    · rw [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hfe), add_zero,
        ← areInterlacedIn_partialDual_iff ω T e f, ← isSpanningQuasiTree_symmDiff_pair_iff hT e f,
        Finset.mem_insert, hmem_S]
      simp [hfe]

/-- Block index equivalence partitioning `M.Edge` into `{e : E(underlyingGraph M) // e.1 ∈ T}` and
`{e : E(underlyingGraph M) // e.1 ∉ T}`. -/
def treeCotreeEquiv (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge) :
    {e : E(underlyingGraph M) // e.1 ∈ (T : Set M.Edge)} ⊕
      {e : E(underlyingGraph M) // e.1 ∉ (T : Set M.Edge)} ≃ M.Edge :=
  (Equiv.sumCompl fun e : E(underlyingGraph M) ↦ e.1 ∈ (T : Set M.Edge)).trans
    (edgeEquivUnderlyingGraph M)

/-- Co-tree principal submatrix `D' = A(M, ω, T)[E \ T]` indexed over
`{e : E(underlyingGraph M) // e.1 ∉ T}`. -/
noncomputable def interlaceCotreeSubmatrix (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (T : Finset M.Edge) :
    Matrix {e : E(underlyingGraph M) // e.1 ∉ (T : Set M.Edge)}
      {e : E(underlyingGraph M) // e.1 ∉ (T : Set M.Edge)} ℤ :=
  (interlaceMatrix M ω T).submatrix (fun e ↦ e.1.1) (fun e ↦ e.1.1)

/-- **§5 Block Decomposition Lemma**: for a connected map `M` and spanning tree `T` of
`underlyingGraph M`, `interlaceMatrix M ω T + 1` decomposes as `fromBlocks 1 B (-Bᵀ) (D' + 1)`
where `B = fundCocycleCotreeBlock`, `fromCols 1 B` is totally unimodular, and `D'` is principally
unimodular. -/
theorem interlaceMatrix_add_one_submatrix_sumCompl {M : PaperLib.RibbonGraph.{u}}
    (ω : MapOrientation M) {T : Finset M.Edge}
    (hT : (T : Set M.Edge) ∈ (underlyingGraph M).spanningTreeSets) :
    let B := fundCocycleCotreeBlock (underlyingGraph M) ω.underlyingOrientation hT
    let D' := interlaceCotreeSubmatrix M ω T
    (interlaceMatrix M ω T + 1).submatrix (treeCotreeEquiv M T) (treeCotreeEquiv M T) =
      Matrix.fromBlocks 1 B (-Bᵀ) (D' + 1) ∧
    (Matrix.fromCols
      (1 : Matrix {e : E(underlyingGraph M) // e.1 ∈ (T : Set M.Edge)}
        {e : E(underlyingGraph M) // e.1 ∈ (T : Set M.Edge)} ℤ) B).IsTotallyUnimodular ∧
    IsPrincipallyUnimodular D' := by
  classical
  let G := underlyingGraph M
  let _ : Finite V(G) := Set.toFinite _
  let _ : Finite E(G) := Set.toFinite _
  let B := fundCocycleCotreeBlock G ω.underlyingOrientation hT
  let D' := interlaceCotreeSubmatrix M ω T
  refine ⟨?_, isTotallyUnimodular_one_fromCols_fundCocycleBlock ω.underlyingOrientation hT, ?_⟩
  · ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, treeCotreeEquiv, Equiv.trans_apply,
        Equiv.sumCompl_apply_inl, edgeEquivUnderlyingGraph, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₁₁]
      rw [interlaceMatrix_add_one_row_eq_signedFundCocycleVec ω hT (Finset.mem_coe.mp i.2) j.1.1,
        signedFundCocycleVec_apply_of_mem_tree _ hT ⟨i.1.1, by simp⟩ i.2 j.2]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show j.1 ≠ i.1 from fun h ↦ hij (Subtype.ext h.symm)]
    · simp only [Matrix.submatrix_apply, treeCotreeEquiv, Equiv.trans_apply,
        Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, edgeEquivUnderlyingGraph,
        Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, fundCocycleCotreeBlock_apply]
      exact interlaceMatrix_add_one_row_eq_signedFundCocycleVec ω hT (Finset.mem_coe.mp i.2) j.1.1
    · simp only [Matrix.submatrix_apply, treeCotreeEquiv, Equiv.trans_apply,
        Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl, edgeEquivUnderlyingGraph,
        Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply,
        fundCocycleCotreeBlock_apply]
      have hne : i.1.1 ≠ j.1.1 := fun h ↦ i.2 (h ▸ j.2)
      have hSkew := congrFun (congrFun (interlaceMatrix_transpose M ω T) j.1.1) i.1.1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hSkew
      have hj_row := interlaceMatrix_add_one_row_eq_signedFundCocycleVec ω hT
        (Finset.mem_coe.mp j.2) i.1.1
      rw [Matrix.add_apply, Matrix.one_apply_ne hne.symm, add_zero] at hj_row
      rw [Matrix.add_apply, Matrix.one_apply_ne hne, add_zero, hSkew, hj_row]
    · simp only [Matrix.submatrix_apply, treeCotreeEquiv, Equiv.trans_apply,
        Equiv.sumCompl_apply_inr, edgeEquivUnderlyingGraph, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₂₂, Matrix.add_apply, interlaceCotreeSubmatrix]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1.1 ≠ j.1.1 := fun h ↦ hij (Subtype.ext (Subtype.ext h))
        simp [hij, hne]
  · have hpu := isPrincipallyUnimodular_interlaceMatrix
      (IsSpanningQuasiTree.of_mem_spanningTreeSets hT) ω
    rw [isPrincipallyUnimodular_iff] at hpu ⊢
    intro X hdet
    let emb : {e : E(G) // e.1 ∉ (T : Set M.Edge)} ↪ M.Edge :=
      ⟨fun e ↦ e.1.1, fun a b h ↦ Subtype.ext (Subtype.ext h)⟩
    let X' : Finset M.Edge := X.map emb
    let invE (y : {y // y ∈ X'}) : {e : E(G) // e.1 ∉ (T : Set M.Edge)} :=
      ⟨⟨y.1, by simp [G]⟩, fun hyT ↦ by
        obtain ⟨z, _, hz⟩ := Finset.mem_map.mp y.2
        have hz' : z.1.1 = y.1 := hz
        exact z.2 (hz'.symm ▸ hyT)⟩
    have hinvE (y : {y // y ∈ X'}) : invE y ∈ X := by
      obtain ⟨z, hzX, hz⟩ := Finset.mem_map.mp y.2
      have hzeq : invE y = z := emb.injective hz.symm
      exact hzeq.symm ▸ hzX
    let eqv : {x // x ∈ X} ≃ {y // y ∈ X'} :=
      { toFun := fun x ↦ ⟨emb x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨invE y, hinvE y⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hsub : finsetSubmatrix D' X = (finsetSubmatrix (interlaceMatrix M ω T) X').submatrix
        eqv eqv := by
      ext a b
      rw [finsetSubmatrix_apply, Matrix.submatrix_apply, finsetSubmatrix_apply]
      rfl
    have hdet_eq : (finsetSubmatrix D' X).det =
        (finsetSubmatrix (interlaceMatrix M ω T) X').det := by
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rw [isUnimodularMatrix_iff, hdet_eq]
    exact isUnimodularMatrix_iff.mp (hpu X' (hdet_eq ▸ hdet))

/-- **Theorem 5.7 (`\label{thm:pet}`)**: for a directed connected map `(M, ω)` and spanning tree `T`
of `underlyingGraph M`, `mapCriticalGroup M ≃+ rowCokernel (Bᵀ * B + (D' + 1))` where
`B = fundCocycleCotreeBlock (underlyingGraph M) ω.underlyingOrientation hT` and
`D' = interlaceCotreeSubmatrix M ω T`. -/
noncomputable def mapCriticalGroupEquivPerturbedCokernel {M : PaperLib.RibbonGraph.{u}}
    (ω : MapOrientation M) {T : Finset M.Edge}
    (hT : (T : Set M.Edge) ∈ (underlyingGraph M).spanningTreeSets) :
    let _ : Fintype E(underlyingGraph M) := Fintype.ofEquiv M.Edge (edgeEquivUnderlyingGraph M).symm
    let _ : DecidablePred (fun e : E(underlyingGraph M) ↦ e.1 ∈ (T : Set M.Edge)) :=
      fun e ↦ Finset.decidableMem e.1 T
    let B := fundCocycleCotreeBlock (underlyingGraph M) ω.underlyingOrientation hT
    let D := interlaceCotreeSubmatrix M ω T + 1
    mapCriticalGroup M ≃+ rowCokernel (Bᵀ * B + D) := by
  dsimp only
  let _ : Fintype E(underlyingGraph M) := Fintype.ofEquiv M.Edge (edgeEquivUnderlyingGraph M).symm
  let _ : DecidablePred (fun e : E(underlyingGraph M) ↦ e.1 ∈ (T : Set M.Edge)) :=
    fun e ↦ Finset.decidableMem e.1 T
  let B := fundCocycleCotreeBlock (underlyingGraph M) ω.underlyingOrientation hT
  let D := interlaceCotreeSubmatrix M ω T + 1
  have hT_sqt : IsSpanningQuasiTree M T := IsSpanningQuasiTree.of_mem_spanningTreeSets hT
  have hblk := (interlaceMatrix_add_one_submatrix_sumCompl ω hT).1
  exact (mapCriticalGroupEquivInterlaceCokernel hT_sqt ω).trans <|
    (rowCokernelEquivSubmatrix (treeCotreeEquiv M T) (interlaceMatrix M ω T + 1)).symm.trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hblk)).toAddEquiv.trans
        (rowCokernelSchurRight B D)

end Papers.arxiv_2308_13342
