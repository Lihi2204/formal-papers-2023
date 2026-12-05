module

/-
Source paper attribution (adapted work):
- Authors: Maouche Youcef
- Title: Linear codes with arbitrary dimensional hull and pure LCD code
- Source: arXiv:2306.00285 (v1), https://arxiv.org/abs/2306.00285v1
- Copyright: Copyright © 2023 Maouche Youcef. Retained under the license below.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 legalcode).
- Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
  mathematical content of the source preprint.
- Non-endorsement notice: Adaptation does not imply endorsement by the original author(s) or
  attribution parties.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import Papers.arxiv_2306_00285.MatrixMinors

import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Preliminaries on Monomial Equivalence and Orthogonal Hull Bases

Formalization of Section 2 (*Preliminaries*, lines 111–147) of Maouche Youcef's paper
*Linear codes with arbitrary dimensional hull and pure LCD code* (`arXiv:2306.00285v1`) on
canonical `TauCeti.LinearCode F n` and `Matrix` carriers under standard Lean axioms.

Massey's LCD criterion (Theorem 2.3), the Guenda–Jitman–Gulliver Gram-matrix rank formulas
(Proposition 2.4), the Carlet–Mesnager–Tang–Qi–Pellikaan LCD equivalence theorem for $q > 3$
(Theorem 2.5), and concrete $\mathbb{F}_5$ non-vacuity witnesses are formalized in
`Papers.arxiv_2306_00285.GramRankAndLCD`.

## Source correspondence (`main.tex`, Section 2)

* Lines 113–125: `IsMonomialMatrix`, `isMonomialMatrix_def`,
  `isGeneratorMatrix_mul_diagonal_units`, `isGeneratorMatrix_submatrix_mul_diagonal_units`,
  `isMonomialEquivalent_iff_exists_isGeneratorMatrix`,
  `isMonomialEquivalent_iff_exists_isMonomialMatrix_mul`.
* Theorem 2.1 (`\label{theorem1}`, lines 130–139): `two_ne_zero_of_odd_card`,
  `exists_orthogonal_basis_euclideanHull`,
  `exists_orthogonal_basis_euclideanHull_of_ringChar_ne_two`,
  `exists_orthogonal_basis_euclideanHull_of_odd_card`, `iSup_span_singleton_eq_of_basis`,
  `iSupIndep_span_singleton_of_basis`, `directSum_isInternal_span_singleton_of_basis`.
* Corollary 2.2 (`\label{co1}`, lines 141–147):
  `exists_isGeneratorMatrix_mul_transpose_eq_diagonal`,
  `exists_isGeneratorMatrix_mul_transpose_eq_diagonal_of_ringChar_ne_two`,
  `exists_isGeneratorMatrix_mul_transpose_eq_diagonal_of_odd_card`.

## Formalization Notes

* Theorem 2.1 (`\label{theorem1}`, line 131): `$Hull(\Co)=h$` denotes
  `$\dim(\mathrm{Hull}(\Co)) = h$`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00285

open scoped Matrix

/-! ### 1. Monomial Equivalence, Monomial Matrices, and Generator Matrices -/

section MonomialEquivalence

variable {F n m κ : Type*} [Field F]

/-- A square matrix `M : Matrix n n F` is a *monomial matrix* if every row and every column
contains a unique nonzero entry (Section 2, lines 124–125 of `arXiv:2306.00285v1`). -/
def IsMonomialMatrix (M : Matrix n n F) : Prop :=
  (∀ i : n, ∃! j : n, M i j ≠ 0) ∧ (∀ j : n, ∃! i : n, M i j ≠ 0)

/-- Definitional unfolding of `Papers.arxiv_2306_00285.IsMonomialMatrix`. -/
theorem isMonomialMatrix_def (M : Matrix n n F) :
    IsMonomialMatrix M ↔ (∀ i : n, ∃! j : n, M i j ≠ 0) ∧ (∀ j : n, ∃! i : n, M i j ≠ 0) :=
  Iff.rfl

/-- Right-multiplying a generator matrix `G` of `C` by `Matrix.diagonal (fun i ↦ (a i : F))`
yields a generator matrix of `C.unitDiagScale a` ($C_a$). -/
theorem isGeneratorMatrix_mul_diagonal_units [Fintype n] [DecidableEq n] [Fintype κ]
    {C : TauCeti.LinearCode F n} {G : Matrix κ n F} (hG : C.IsGeneratorMatrix G) (a : n → Fˣ) :
    TauCeti.LinearCode.IsGeneratorMatrix (C.unitDiagScale a)
      (G * Matrix.diagonal fun i ↦ (a i : F)) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_mul_diagonal_units,
    (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]

/-- Scaling columns by `a : n → Fˣ` and permuting them along `e : n ≃ m` produces a generator
matrix of `C₁.map (TauCeti.monomialEquiv a e)`. -/
theorem isGeneratorMatrix_submatrix_mul_diagonal_units [Fintype n] [DecidableEq n] [Fintype κ]
    {C₁ : TauCeti.LinearCode F n} {G : Matrix κ n F}
    (hG : C₁.IsGeneratorMatrix G) (a : n → Fˣ) (e : n ≃ m) :
    TauCeti.LinearCode.IsGeneratorMatrix
      (C₁.map (TauCeti.monomialEquiv a e : (n → F) →ₗ[F] (m → F)))
      ((G * Matrix.diagonal fun i ↦ (a i : F)).submatrix id e.symm) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_submatrix_equiv,
    Matrix.generatedBy_mul_diagonal_units, (TauCeti.LinearCode.isGeneratorMatrix_def C₁ G).mp hG,
    Submodule.map_monomialEquiv_eq_map_funCongrLeft_unitDiagScale]

/-- **Generator-matrix characterization of monomial equivalence** (Section 2, lines 124–125). -/
theorem isMonomialEquivalent_iff_exists_isGeneratorMatrix [Fintype n] [DecidableEq n] [Fintype κ]
    {C₁ : TauCeti.LinearCode F n} {C₂ : TauCeti.LinearCode F m} {G₁ : Matrix κ n F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) :
    TauCeti.IsMonomialEquivalent C₁ C₂ ↔
      ∃ (a : n → Fˣ) (e : n ≃ m),
        C₂.IsGeneratorMatrix ((G₁ * Matrix.diagonal fun i ↦ (a i : F)).submatrix id e.symm) := by
  rw [TauCeti.isMonomialEquivalent_iff]
  refine exists_congr fun a ↦ exists_congr fun e ↦ ?_
  have hgen := isGeneratorMatrix_submatrix_mul_diagonal_units hG₁ a e
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hgen ⊢; rw [hgen]

/-- **Monomial-matrix characterization of monomial equivalence** (Section 2, lines 124–125):
`C₁` and `C₂` are monomially equivalent iff `G₁ * M` is a generator matrix of `C₂` for some
monomial matrix `M`. -/
theorem isMonomialEquivalent_iff_exists_isMonomialMatrix_mul [Fintype n] [Fintype κ]
    {C₁ C₂ : TauCeti.LinearCode F n} {G₁ : Matrix κ n F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) :
    TauCeti.IsMonomialEquivalent C₁ C₂ ↔
      ∃ M : Matrix n n F, IsMonomialMatrix M ∧ C₂.IsGeneratorMatrix (G₁ * M) := by
  classical
  rw [isMonomialEquivalent_iff_exists_isGeneratorMatrix hG₁]
  constructor
  · rintro ⟨a, e, hG₂⟩
    let M : Matrix n n F := (Matrix.diagonal fun i ↦ (a i : F)).submatrix id e.symm
    refine ⟨M, ?_, ?_⟩
    · rw [isMonomialMatrix_def]
      refine ⟨fun i ↦ ⟨e i, by simp [M, (a i).ne_zero], fun j hj ↦ ?_⟩,
        fun j ↦ ⟨e.symm j, by simp [M, (a (e.symm j)).ne_zero], fun i hi ↦ ?_⟩⟩
      · by_contra hne
        exact hj (by simp [M, show i ≠ e.symm j from fun h ↦ hne (by rw [h, e.apply_symm_apply])])
      · by_contra hne; exact hi (by simp [M, hne])
    · have hmul : G₁ * M = (G₁ * Matrix.diagonal fun i ↦ (a i : F)).submatrix id e.symm := by
        ext r j; simp [M, Matrix.mul_apply, Matrix.diagonal_apply]
      rwa [hmul]
  · rintro ⟨M, hM, hG₂⟩
    rw [isMonomialMatrix_def] at hM; rcases hM with ⟨hrow, hcol⟩
    let f : n → n := fun i ↦ (hrow i).exists.choose
    let g : n → n := fun j ↦ (hcol j).exists.choose
    have hf_ne : ∀ i, M i (f i) ≠ 0 := fun i ↦ (hrow i).exists.choose_spec
    have hg_ne : ∀ j, M (g j) j ≠ 0 := fun j ↦ (hcol j).exists.choose_spec
    have hf_uniq : ∀ i j, M i j ≠ 0 → j = f i := fun i j h ↦ (hrow i).unique h (hf_ne i)
    have hg_uniq : ∀ i j, M i j ≠ 0 → i = g j := fun i j h ↦ (hcol j).unique h (hg_ne j)
    let e : n ≃ n :=
      ⟨f, g, fun i ↦ (hg_uniq i (f i) (hf_ne i)).symm, fun j ↦ (hf_uniq (g j) j (hg_ne j)).symm⟩
    let a : n → Fˣ := fun i ↦ Units.mk0 (M i (e i)) (hf_ne i)
    have hmul : (G₁ * Matrix.diagonal fun i ↦ (a i : F)).submatrix id e.symm = G₁ * M := by
      ext r j; rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j)]
      · simp [a, Matrix.mul_diagonal]
      · intro i _ hi
        have hzero : M i j = 0 := by by_contra hnz; exact hi (hg_uniq i j hnz)
        simp [hzero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ (e.symm j)))
    exact ⟨a, e, hmul.symm ▸ hG₂⟩

end MonomialEquivalence

/-! ### 2. Orthogonal Basis Decomposition of a Code and its Hull in Odd Characteristic -/

section OrthogonalBasis

variable {F n : Type*} [Field F] [Fintype n]

/-- In any finite field `F` of odd cardinality, `(2 : F) ≠ 0`. -/
theorem two_ne_zero_of_odd_card [Fintype F] (hq : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2
  have h2' : 2 • (1 : F) = 0 := by simpa [two_smul, one_add_one_eq_two] using h2
  have hdvd2 : addOrderOf (1 : F) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2'
  have hord : addOrderOf (1 : F) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2eq
    · have hns := addOrderOf_nsmul_eq_zero (x := (1 : F))
      rw [h1, one_nsmul] at hns
      exact absurd hns one_ne_zero
    · exact h2eq
  have hdvd : 2 ∣ Fintype.card F := hord ▸ addOrderOf_dvd_card (x := (1 : F))
  exact Nat.not_even_iff_odd.mpr hq (even_iff_two_dvd.mpr hdvd)

private def hullSubmodule (C : TauCeti.LinearCode F n) : Submodule F C :=
  C.euclideanHull.comap C.subtype

private theorem map_subtype_hullSubmodule (C : TauCeti.LinearCode F n) :
    (hullSubmodule C).map C.subtype = C.euclideanHull := by
  rw [hullSubmodule, Submodule.map_comap_eq, Submodule.range_subtype,
    inf_eq_right.mpr C.euclideanHull_le_self]

private theorem finrank_hullSubmodule (C : TauCeti.LinearCode F n) :
    Module.finrank F (hullSubmodule C) = C.hullDim := by
  rw [Submodule.hullDim_def, ← map_subtype_hullSubmodule C, Submodule.finrank_map_subtype_eq]

private def restrictDotBilin {C : TauCeti.LinearCode F n} (W : Submodule F C) :
    LinearMap.BilinForm F W :=
  LinearMap.mk₂ F (fun x y : W ↦ (x.1 : n → F) ⬝ᵥ (y.1 : n → F))
    (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ dotProduct_add _ _ _) (fun _ _ _ ↦ dotProduct_smul _ _ _)

@[simp]
private theorem restrictDotBilin_apply {C : TauCeti.LinearCode F n} (W : Submodule F C) (x y : W) :
    restrictDotBilin W x y = (x.1 : n → F) ⬝ᵥ (y.1 : n → F) := rfl

private theorem isSymm_restrictDotBilin {C : TauCeti.LinearCode F n} (W : Submodule F C) :
    LinearMap.IsSymm (restrictDotBilin W) :=
  ⟨fun x y ↦ dotProduct_comm (x.1 : n → F) (y.1 : n → F)⟩

private theorem eq_zero_of_forall_restrictDotBilin_eq_zero {C : TauCeti.LinearCode F n}
    {W : Submodule F C} (hW : IsCompl (hullSubmodule C) W)
    {x : W} (hx : ∀ y : W, restrictDotBilin W x y = 0) : x = 0 := by
  have hx_hull : x.1 ∈ hullSubmodule C := by
    rw [hullSubmodule, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_euclideanHull]
    refine ⟨x.1.2, Submodule.mem_euclideanDual.mpr fun z hz ↦ ?_⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      (hW.sup_eq_top.symm ▸ (Submodule.mem_top : (⟨z, hz⟩ : C) ∈ ⊤))
    have hz_eq : z = (u : n → F) + (v : n → F) := by
      simpa using congrArg (fun w : C ↦ (w : n → F)) huv.symm
    have hxu : (u : n → F) ⬝ᵥ (x.1 : n → F) = 0 := by
      rw [dotProduct_comm]
      exact Submodule.mem_euclideanDual.mp (Submodule.mem_euclideanHull.mp hu).2 x.1.1 x.1.2
    have hxv : (v : n → F) ⬝ᵥ (x.1 : n → F) = 0 := by rw [dotProduct_comm]; exact hx ⟨v, hv⟩
    rw [hz_eq, add_dotProduct, hxu, hxv, add_zero]
  exact Subtype.ext ((Submodule.mem_bot F).mp (hW.inf_eq_bot ▸ ⟨hx_hull, x.2⟩))

/-- **Theorem 2.1** (`\label{theorem1}`, lines 130–139 of `arXiv:2306.00285v1`):
over any field `F` with `(2 : F) ≠ 0`, `C` admits a pairwise orthogonal basis whose first
`C.hullDim` vectors span `C.euclideanHull` and are self-orthogonal, while the remaining vectors
have nonvanishing self-dot-products. -/
theorem exists_orthogonal_basis_euclideanHull (C : TauCeti.LinearCode F n) (h2 : (2 : F) ≠ 0) :
    ∃ b : Module.Basis (Fin (Module.finrank F C)) F C,
      C.euclideanHull = Submodule.span F
        ((fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) '' {i | i.1 < C.hullDim}) ∧
      (∀ i j : Fin (Module.finrank F C), i ≠ j → (b i : n → F) ⬝ᵥ (b j : n → F) = 0) ∧
      (∀ i : Fin (Module.finrank F C), i.1 < C.hullDim → (b i : n → F) ⬝ᵥ (b i : n → F) = 0) ∧
      (∀ i : Fin (Module.finrank F C), C.hullDim ≤ i.1 → (b i : n → F) ⬝ᵥ (b i : n → F) ≠ 0) ∧
      (C.IsLCD ↔ ∀ i : Fin (Module.finrank F C), (b i : n → F) ⬝ᵥ (b i : n → F) ≠ 0) := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (hullSubmodule C)
  have hsum : C.hullDim + Module.finrank F W = Module.finrank F C := by
    rw [← finrank_hullSubmodule C, Submodule.finrank_add_eq_of_isCompl hW]
  have hW_dim : Module.finrank F W = Module.finrank F C - C.hullDim := by omega
  let bH : Module.Basis (Fin C.hullDim) F (hullSubmodule C) :=
    Module.finBasisOfFinrankEq F (hullSubmodule C) (finrank_hullSubmodule C)
  obtain ⟨bW₀, hbW₀_ortho⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (isSymm_restrictDotBilin W)
  have hbW₀_self : ∀ j : Fin (Module.finrank F W),
      ((bW₀ j : C) : n → F) ⬝ᵥ ((bW₀ j : C) : n → F) ≠ 0 := by
    intro j hj0
    have hall : ∀ k : Fin (Module.finrank F W), (restrictDotBilin W (bW₀ j)) (bW₀ k) = 0 := by
      intro k; by_cases hjk : j = k
      · subst hjk; exact hj0
      · exact hbW₀_ortho hjk
    have hmap_zero : restrictDotBilin W (bW₀ j) = 0 := bW₀.ext fun k ↦ by simp [hall k]
    exact bW₀.ne_zero j (eq_zero_of_forall_restrictDotBilin_eq_zero hW fun _ ↦ by simp [hmap_zero])
  let bW : Module.Basis (Fin (Module.finrank F C - C.hullDim)) F W := bW₀.reindex (finCongr hW_dim)
  have hbW_ortho : ∀ i j : Fin (Module.finrank F C - C.hullDim), i ≠ j →
      ((bW i : C) : n → F) ⬝ᵥ ((bW j : C) : n → F) = 0 := fun i j hij ↦ by
    simpa [bW] using hbW₀_ortho ((finCongr hW_dim).symm.injective.ne hij)
  have hbW_self : ∀ i : Fin (Module.finrank F C - C.hullDim),
      ((bW i : C) : n → F) ⬝ᵥ ((bW i : C) : n → F) ≠ 0 := fun i ↦ by
    simpa [bW] using hbW₀_self ((finCongr hW_dim).symm i)
  let eIdx : Fin C.hullDim ⊕ Fin (Module.finrank F C - C.hullDim) ≃ Fin (Module.finrank F C) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le C.hullDim_le_finrank))
  let bSum : Module.Basis (Fin C.hullDim ⊕ Fin (Module.finrank F C - C.hullDim)) F C :=
    (bH.prod bW).map (Submodule.prodEquivOfIsCompl (hullSubmodule C) W hW)
  let b : Module.Basis (Fin (Module.finrank F C)) F C := bSum.reindex eIdx
  have hb_lt : ∀ i : Fin (Module.finrank F C), (hi : i.1 < C.hullDim) →
      (b i : n → F) = ((bH ⟨i.1, hi⟩ : C) : n → F) := by
    intro i hi
    have he : eIdx.symm i = Sum.inl ⟨i.1, hi⟩ := by rw [Equiv.symm_apply_eq]; ext; simp [eIdx]
    simp [b, he, bSum]
  have hb_ge : ∀ i : Fin (Module.finrank F C), (hi : C.hullDim ≤ i.1) →
      (b i : n → F) =
        ((bW ⟨i.1 - C.hullDim, Nat.sub_lt_left_of_lt_add hi (by omega)⟩ : C) : n → F) := by
    intro i hi
    let j : Fin (Module.finrank F C - C.hullDim) :=
      ⟨i.1 - C.hullDim, Nat.sub_lt_left_of_lt_add hi (by omega)⟩
    have he : eIdx.symm i = Sum.inr j := by
      rw [Equiv.symm_apply_eq]; ext; simp [eIdx, j, Nat.add_sub_of_le hi]
    simp [b, he, bSum, j]
  have hspan : C.euclideanHull = Submodule.span F
      ((fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) '' {i | i.1 < C.hullDim}) := by
    have hset : ((fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) '' {i | i.1 < C.hullDim}) =
        Set.range (fun i : Fin C.hullDim ↦ ((bH i : C) : n → F)) := by
      ext x; constructor
      · rintro ⟨i, hi : i.1 < C.hullDim, rfl⟩; exact ⟨⟨i.1, hi⟩, (hb_lt i hi).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, lt_of_lt_of_le i.2 C.hullDim_le_finrank⟩, i.2, hb_lt _ i.2⟩
    have hspanH : Submodule.span F (Set.range fun i : Fin C.hullDim ↦ (bH i : C)) =
        hullSubmodule C :=
      (Submodule.span_range_subtype_eq_top_iff (hullSubmodule C) fun i ↦ (bH i).2).mp bH.span_eq
    have hmapH := congrArg (Submodule.map C.subtype) hspanH.symm
    rw [Submodule.map_span, ← Set.range_comp] at hmapH
    rw [hset, ← map_subtype_hullSubmodule C, hmapH]; rfl
  have hortho : ∀ i j : Fin (Module.finrank F C), i ≠ j → (b i : n → F) ⬝ᵥ (b j : n → F) = 0 := by
    intro i j hij; by_cases hi : i.1 < C.hullDim
    · rw [hb_lt i hi, dotProduct_comm]
      exact Submodule.mem_euclideanDual.mp
        (Submodule.mem_euclideanHull.mp (bH ⟨i.1, hi⟩).2).2 (b j : n → F) (b j).2
    · by_cases hj : j.1 < C.hullDim
      · rw [hb_lt j hj]
        exact Submodule.mem_euclideanDual.mp
          (Submodule.mem_euclideanHull.mp (bH ⟨j.1, hj⟩).2).2 (b i : n → F) (b i).2
      · push Not at hi hj; rw [hb_ge i hi, hb_ge j hj]
        refine hbW_ortho _ _ fun hsub ↦ hij ?_
        have hval : i.1 - C.hullDim = j.1 - C.hullDim := congrArg Fin.val hsub
        ext; omega
  have hself_lt : ∀ i : Fin (Module.finrank F C), i.1 < C.hullDim →
      (b i : n → F) ⬝ᵥ (b i : n → F) = 0 := by
    intro i hi
    have hmem : (b i : n → F) ∈ C.euclideanHull := by rw [hb_lt i hi]; exact (bH ⟨i.1, hi⟩).2
    exact Submodule.mem_euclideanDual.mp (Submodule.mem_euclideanHull.mp hmem).2 (b i : n → F)
      (b i).2
  have hself_ge : ∀ i : Fin (Module.finrank F C), C.hullDim ≤ i.1 →
      (b i : n → F) ⬝ᵥ (b i : n → F) ≠ 0 := fun i hi ↦ by
    rw [hb_ge i hi]; exact hbW_self ⟨i.1 - C.hullDim, Nat.sub_lt_left_of_lt_add hi (by omega)⟩
  have hLCD : C.IsLCD ↔ ∀ i : Fin (Module.finrank F C), (b i : n → F) ⬝ᵥ (b i : n → F) ≠ 0 := by
    rw [Submodule.isLCD_iff_hullDim_eq_zero]
    refine ⟨fun h0 i ↦ hself_ge i (by omega), fun hall ↦ ?_⟩
    by_contra hne; have hpos : 0 < C.hullDim := Nat.pos_of_ne_zero hne
    exact hall ⟨0, lt_of_lt_of_le hpos C.hullDim_le_finrank⟩ (hself_lt ⟨0, _⟩ hpos)
  exact ⟨b, hspan, hortho, hself_lt, hself_ge, hLCD⟩

/-- **Theorem 2.1 (`ringChar F ≠ 2` form)** (`\label{theorem1}`, lines 130–139). -/
theorem exists_orthogonal_basis_euclideanHull_of_ringChar_ne_two
    (C : TauCeti.LinearCode F n) (hchar : ringChar F ≠ 2) :
    ∃ b : Module.Basis (Fin (Module.finrank F C)) F C,
      C.euclideanHull = Submodule.span F
        ((fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) '' {i | i.1 < C.hullDim}) ∧
      (∀ i j : Fin (Module.finrank F C), i ≠ j → (b i : n → F) ⬝ᵥ (b j : n → F) = 0) ∧
      (∀ i : Fin (Module.finrank F C), i.1 < C.hullDim → (b i : n → F) ⬝ᵥ (b i : n → F) = 0) ∧
      (∀ i : Fin (Module.finrank F C), C.hullDim ≤ i.1 → (b i : n → F) ⬝ᵥ (b i : n → F) ≠ 0) ∧
      (C.IsLCD ↔ ∀ i : Fin (Module.finrank F C), (b i : n → F) ⬝ᵥ (b i : n → F) ≠ 0) :=
  exists_orthogonal_basis_euclideanHull C (Ring.two_ne_zero hchar)

/-- **Theorem 2.1 (odd finite-field cardinality form)** (`\label{theorem1}`, lines 130–139). -/
theorem exists_orthogonal_basis_euclideanHull_of_odd_card [Fintype F]
    (C : TauCeti.LinearCode F n) (hq : Odd (Fintype.card F)) :
    ∃ b : Module.Basis (Fin (Module.finrank F C)) F C,
      C.euclideanHull = Submodule.span F
        ((fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) '' {i | i.1 < C.hullDim}) ∧
      (∀ i j : Fin (Module.finrank F C), i ≠ j → (b i : n → F) ⬝ᵥ (b j : n → F) = 0) ∧
      (∀ i : Fin (Module.finrank F C), i.1 < C.hullDim → (b i : n → F) ⬝ᵥ (b i : n → F) = 0) ∧
      (∀ i : Fin (Module.finrank F C), C.hullDim ≤ i.1 → (b i : n → F) ⬝ᵥ (b i : n → F) ≠ 0) ∧
      (C.IsLCD ↔ ∀ i : Fin (Module.finrank F C), (b i : n → F) ⬝ᵥ (b i : n → F) ≠ 0) :=
  exists_orthogonal_basis_euclideanHull C (two_ne_zero_of_odd_card hq)

/-- **Theorem 2.1 (orthogonal `iSup` subspace decomposition)** (`\label{theorem1}`, lines 131–134
of `arXiv:2306.00285v1`): expresses `C` and `C.euclideanHull` as suprema of 1-dimensional spans. -/
theorem iSup_span_singleton_eq_of_basis
    (C : TauCeti.LinearCode F n) (b : Module.Basis (Fin (Module.finrank F C)) F C)
    (hspan : C.euclideanHull = Submodule.span F
      ((fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) '' {i | i.1 < C.hullDim})) :
    (⨆ i : Fin (Module.finrank F C), Submodule.span F {(b i : n → F)}) = C ∧
    (⨆ i : {i : Fin (Module.finrank F C) // i.1 < C.hullDim},
      Submodule.span F {(b i.1 : n → F)}) = C.euclideanHull := by
  constructor
  · have hmap : Submodule.map C.subtype (Submodule.span F (Set.range b)) =
        Submodule.span F (Set.range fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← Submodule.span_range_eq_iSup, ← hmap, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  · have hrange :
        ((fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) '' {i | i.1 < C.hullDim}) =
          Set.range (fun i : {i : Fin (Module.finrank F C) // i.1 < C.hullDim} ↦ (b i.1 : n → F)) :=
      Set.image_eq_range _ _
    rw [← Submodule.span_range_eq_iSup, ← hrange, ← hspan]

/-- **Theorem 2.1 (independence of the 1-dimensional spans)** (`\label{theorem1}`, lines 131–134
of `arXiv:2306.00285v1`): the 1-dimensional spans `Submodule.span F {(b i : n → F)}` for all
`i` (and for `i.1 < C.hullDim`) are linearly independent (`iSupIndep`). -/
theorem iSupIndep_span_singleton_of_basis
    (C : TauCeti.LinearCode F n) (b : Module.Basis (Fin (Module.finrank F C)) F C) :
    iSupIndep (fun i : Fin (Module.finrank F C) ↦ Submodule.span F {(b i : n → F)}) ∧
    iSupIndep (fun i : {i : Fin (Module.finrank F C) // i.1 < C.hullDim} ↦
      Submodule.span F {(b i.1 : n → F)}) := by
  have hli : LinearIndependent F (fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) :=
    b.linearIndependent.map' C.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  exact ⟨hli.iSupIndep_span_singleton,
    (hli.comp (Subtype.val : {i : Fin (Module.finrank F C) // i.1 < C.hullDim} →
      Fin (Module.finrank F C)) Subtype.val_injective).iSupIndep_span_singleton⟩

/-- **Theorem 2.1 (internal direct-sum decomposition)** (`\label{theorem1}`, lines 131–134
of `arXiv:2306.00285v1`): expresses `C` and `C.euclideanHull` as internal direct sums of
1-dimensional spans of `b`. -/
theorem directSum_isInternal_span_singleton_of_basis
    (C : TauCeti.LinearCode F n) (b : Module.Basis (Fin (Module.finrank F C)) F C)
    (hspan : C.euclideanHull = Submodule.span F
      ((fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) '' {i | i.1 < C.hullDim})) :
    DirectSum.IsInternal (fun i : Fin (Module.finrank F C) ↦ Submodule.span F {b i}) ∧
    DirectSum.IsInternal
      (fun i : {i : Fin (Module.finrank F C) // i.1 < C.hullDim} ↦
        Submodule.span F {(⟨(b i.1 : n → F),
          hspan ▸ Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ : C.euclideanHull)}) := by
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    b.linearIndependent.iSupIndep_span_singleton ?_, ?_⟩
  · rw [← Submodule.span_range_eq_iSup, b.span_eq]
  · let vHull : {i : Fin (Module.finrank F C) // i.1 < C.hullDim} → C.euclideanHull :=
      fun i ↦ ⟨(b i.1 : n → F), hspan ▸ Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩
    have hliAmb :
        LinearIndependent F (fun i : {i : Fin (Module.finrank F C) // i.1 < C.hullDim} ↦
          (b i.1 : n → F)) :=
      (b.linearIndependent.map' C.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)).comp
        _ Subtype.val_injective
    have hliHull : LinearIndependent F vHull :=
      LinearIndependent.of_comp C.euclideanHull.subtype hliAmb
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      hliHull.iSupIndep_span_singleton ?_
    rw [← Submodule.span_range_eq_iSup]
    apply Submodule.map_injective_of_injective C.euclideanHull.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    have hrange :
        Set.range (C.euclideanHull.subtype ∘ vHull) =
          (fun i : Fin (Module.finrank F C) ↦ (b i : n → F)) '' {i | i.1 < C.hullDim} := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    rw [hrange, ← hspan]

/-- **Corollary 2.2** (`\label{co1}`, lines 141–147 of `arXiv:2306.00285v1`):
over any field `F` with `(2 : F) ≠ 0`, `C` admits a full-row-rank generator matrix `G` with
`G * Gᵀ = Matrix.diagonal d`, nonzero on the first `finrank F C - hullDim` entries and zero on
the remaining `hullDim` entries. -/
theorem exists_isGeneratorMatrix_mul_transpose_eq_diagonal
    (C : TauCeti.LinearCode F n) (h2 : (2 : F) ≠ 0) :
    ∃ (G : Matrix (Fin (Module.finrank F C)) n F) (d : Fin (Module.finrank F C) → F),
      C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧ G * Gᵀ = Matrix.diagonal d ∧
      (∀ i : Fin (Module.finrank F C), i.1 < Module.finrank F C - C.hullDim → d i ≠ 0) ∧
      (∀ i : Fin (Module.finrank F C), Module.finrank F C - C.hullDim ≤ i.1 → d i = 0) := by
  obtain ⟨b, -, hortho, hself_lt, hself_ge, -⟩ := exists_orthogonal_basis_euclideanHull C h2
  have hle : C.hullDim ≤ Module.finrank F C := C.hullDim_le_finrank
  let eSwap : Fin (Module.finrank F C) ≃ Fin (Module.finrank F C) :=
    { toFun := fun i ↦
        if hi : i.1 < Module.finrank F C - C.hullDim then ⟨i.1 + C.hullDim, by omega⟩
        else ⟨i.1 - (Module.finrank F C - C.hullDim), by omega⟩
      invFun := fun j ↦
        if hj : j.1 < C.hullDim then ⟨j.1 + (Module.finrank F C - C.hullDim), by omega⟩
        else ⟨j.1 - C.hullDim, by omega⟩
      left_inv := fun i ↦ by
        ext; dsimp only
        by_cases hi : i.1 < Module.finrank F C - C.hullDim
        · simp only [hi, ↓reduceDIte]; rw [dite_eq_right (by omega)]; dsimp only; omega
        · simp only [hi, ↓reduceDIte]; rw [dite_eq_left (by omega)]; dsimp only; omega
      right_inv := fun j ↦ by
        ext; dsimp only
        by_cases hj : j.1 < C.hullDim
        · simp only [hj, ↓reduceDIte]; rw [dite_eq_right (by omega)]; dsimp only; omega
        · simp only [hj, ↓reduceDIte]; rw [dite_eq_left (by omega)]; dsimp only; omega }
  let b' : Module.Basis (Fin (Module.finrank F C)) F C := b.reindex eSwap.symm
  let G : Matrix (Fin (Module.finrank F C)) n F := Matrix.of fun i ↦ (b' i : n → F)
  let d : Fin (Module.finrank F C) → F := fun i ↦ (b' i : n → F) ⬝ᵥ (b' i : n → F)
  refine ⟨G, d, TauCeti.LinearCode.isGeneratorMatrix_of_basis b',
    TauCeti.LinearCode.linearIndependent_row_of_basis b', ?_, ?_, ?_⟩
  · ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [G, d, dotProduct]
    · simp only [hij, ↓reduceIte]
      simpa [G, b', dotProduct] using hortho (eSwap i) (eSwap j) (eSwap.injective.ne hij)
  · intro i hi; simpa [d, b'] using hself_ge (eSwap i)
      (by simp only [eSwap, Equiv.coe_fn_mk, hi, ↓reduceDIte]; omega)
  · intro i hi; have hnot : ¬ i.1 < Module.finrank F C - C.hullDim := not_lt.mpr hi
    simpa [d, b'] using hself_lt (eSwap i)
      (by simp only [eSwap, Equiv.coe_fn_mk, hnot, ↓reduceDIte]; omega)

/-- **Corollary 2.2 (`ringChar F ≠ 2` form)** (`\label{co1}`, lines 141–147). -/
theorem exists_isGeneratorMatrix_mul_transpose_eq_diagonal_of_ringChar_ne_two
    (C : TauCeti.LinearCode F n) (hchar : ringChar F ≠ 2) :
    ∃ (G : Matrix (Fin (Module.finrank F C)) n F) (d : Fin (Module.finrank F C) → F),
      C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧ G * Gᵀ = Matrix.diagonal d ∧
      (∀ i : Fin (Module.finrank F C), i.1 < Module.finrank F C - C.hullDim → d i ≠ 0) ∧
      (∀ i : Fin (Module.finrank F C), Module.finrank F C - C.hullDim ≤ i.1 → d i = 0) :=
  exists_isGeneratorMatrix_mul_transpose_eq_diagonal C (Ring.two_ne_zero hchar)

/-- **Corollary 2.2 (odd finite-field cardinality form)** (`\label{co1}`, lines 141–147). -/
theorem exists_isGeneratorMatrix_mul_transpose_eq_diagonal_of_odd_card [Fintype F]
    (C : TauCeti.LinearCode F n) (hq : Odd (Fintype.card F)) :
    ∃ (G : Matrix (Fin (Module.finrank F C)) n F) (d : Fin (Module.finrank F C) → F),
      C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧ G * Gᵀ = Matrix.diagonal d ∧
      (∀ i : Fin (Module.finrank F C), i.1 < Module.finrank F C - C.hullDim → d i ≠ 0) ∧
      (∀ i : Fin (Module.finrank F C), Module.finrank F C - C.hullDim ≤ i.1 → d i = 0) :=
  exists_isGeneratorMatrix_mul_transpose_eq_diagonal C (two_ne_zero_of_odd_card hq)

end OrthogonalBasis

end Papers.arxiv_2306_00285

end

end
