module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ousmane Ndiaye, Peter Arnaud Kidoudou, and Hervé Tale Kalachi, "Generalized Subspace Subcodes in
the Rank Metric", arXiv:2301.12523 (v2), https://arxiv.org/abs/2301.12523. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2301_12523.ExpandedCode
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Shortened Expanded Codes, Basis Completion, and Cardinality Lower Bounds

This module formalizes the second half of Section 3 of
Ndiaye--Kidoudou--Kalachi (*Generalized Subspace Subcodes in the Rank Metric*,
`arXiv:2301.12523v2`):

1. **Shortened and punctured expanded codes (`\label{short}`, Corollaries 1 & 2)**:
   - `shortenExpanded`, `punctureExpanded`, `finrank_span_basis_lt`, `subBasisOfSpanLt`,
     `coe_subBasisOfSpanLt_apply`, `shortenExpandedEquivRgss`, `shortenExpanded_eq_map_rgssCode`,
     `shortenExpanded_eq_map_rgssCode_of_subspaces`,
     `shortenExpanded_const_eq_map_subspaceSubcode`.
   - `shortenExpanded_eq_map_blockDiag`, `shortenExpanded_eq_map_blockDiag_of_subspaces`
     (Corollary 2), `shortenExpanded_const_eq_map_blockDiag`, and
     `shortenExpanded_const_eq_map_blockDiag_of_subspace` (Corollary 1).
   - `isParityCheckMatrix_shortenExpanded`: puncturing the columns of a parity-check matrix of
     `expandedCode C B_j` to `U` gives a parity-check matrix of `shortenExpanded C B_j U`.
2. **Basis completion for arbitrary subspaces (Algorithm 1, Step 2)**:
   - `exists_basis_extending_basis` and `exists_basis_extending_subspace`: completing any basis
     (or subspace) of dimension `s ≤ m` inside `L` to a `Fin m`-indexed `F`-basis whose first `s`
     elements span the subspace.
3. **Cardinality lower bounds (`\label{prop1}`, Gabidulin--Loidreau Corollary)**:
   - `sum_finrank_sub_le_finrank_rgssCode`, `pow_sum_finrank_sub_le_natCard_rgssCode`, and
     `pow_card_mul_finrank_sub_le_natCard_subspaceSubcode`.

## Main declarations

* `shortenExpanded`, `punctureExpanded`, `finrank_span_basis_lt`, `subBasisOfSpanLt`,
  `coe_subBasisOfSpanLt_apply`, `shortenExpandedEquivRgss`
* `shortenExpanded_eq_map_rgssCode`, `shortenExpanded_eq_map_rgssCode_of_subspaces`,
  `shortenExpanded_const_eq_map_subspaceSubcode`
* `shortenExpanded_eq_map_blockDiag`, `shortenExpanded_eq_map_blockDiag_of_subspaces`,
  `shortenExpanded_const_eq_map_blockDiag`, `shortenExpanded_const_eq_map_blockDiag_of_subspace`
* `isParityCheckMatrix_shortenExpanded`
* `exists_basis_extending_basis`, `exists_basis_extending_subspace`
* `sum_finrank_sub_le_finrank_rgssCode`, `pow_sum_finrank_sub_le_natCard_rgssCode`,
  `pow_card_mul_finrank_sub_le_natCard_subspaceSubcode`

## Source correspondence

* `Geralized_suspace_subcode.tex` (`arXiv:2301.12523v2`),
  Section 3, lines 406–429 and 453–518 (`\label{short}`, Corollaries 1 & 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12523

open scoped Matrix
open TauCeti

/-! ### 1. Shortened/Punctured Expanded Codes and Parity-Check Matrices -/

section ShortenedPunctured

variable {F L ι κ : Type*} [Field F] [Field L] [Algebra F L]

/-- The shortened expanded code `TauCeti.shorten (expandedCode C B) U`, retaining coordinates in
`U` and constraining coordinates outside `U` to `0`. -/
noncomputable def shortenExpanded [Finite κ] (C : LinearCode L ι)
    (B : ι → Module.Basis κ F L) (U : Set (ι × κ)) : LinearCode F U :=
  TauCeti.shorten (expandedCode C B) U

/-- Unfolding characterization of `shortenExpanded`. -/
lemma shortenExpanded_def [Finite κ] (C : LinearCode L ι) (B : ι → Module.Basis κ F L)
    (U : Set (ι × κ)) :
    shortenExpanded C B U = TauCeti.shorten (expandedCode C B) U := by
  unfold shortenExpanded; rfl

/-- Membership characterization for `shortenExpanded`. -/
@[simp, grind =]
lemma mem_shortenExpanded_iff [Finite κ] {C : LinearCode L ι}
    {B : ι → Module.Basis κ F L} {U : Set (ι × κ)} {y : U → F} :
    y ∈ shortenExpanded C B U ↔
      ∃ x ∈ C, (∀ p ∉ U, expBases B x p = 0) ∧ ∀ u : U, expBases B x u.1 = y u := by
  rw [shortenExpanded_def, TauCeti.mem_shorten]
  constructor
  · rintro ⟨z, hz, hz0, hzy⟩
    obtain ⟨x, rfl⟩ := (expBases B).surjective z
    exact ⟨x, expBases_mem_expandedCode_iff.mp hz, hz0, hzy⟩
  · rintro ⟨x, hx, hx0, hxy⟩
    exact ⟨expBases B x, expBases_mem_expandedCode_iff.mpr hx, hx0, hxy⟩

/-- The punctured expanded code `TauCeti.puncture (expandedCode C B) U`, retaining coordinates in
`U`. -/
noncomputable def punctureExpanded [Finite κ] (C : LinearCode L ι)
    (B : ι → Module.Basis κ F L) (U : Set (ι × κ)) : LinearCode F U :=
  TauCeti.puncture (expandedCode C B) U

/-- Unfolding characterization of `punctureExpanded`. -/
lemma punctureExpanded_def [Finite κ] (C : LinearCode L ι) (B : ι → Module.Basis κ F L)
    (U : Set (ι × κ)) :
    punctureExpanded C B U = TauCeti.puncture (expandedCode C B) U := by
  unfold punctureExpanded; rfl

/-- Membership characterization for `punctureExpanded`. -/
@[simp, grind =]
lemma mem_punctureExpanded_iff [Finite κ] {C : LinearCode L ι}
    {B : ι → Module.Basis κ F L} {U : Set (ι × κ)} {y : U → F} :
    y ∈ punctureExpanded C B U ↔ ∃ x ∈ C, ∀ u : U, expBases B x u.1 = y u := by
  rw [punctureExpanded_def, TauCeti.mem_puncture]
  constructor
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨x, rfl⟩ := (expBases B).surjective z
    exact ⟨x, expBases_mem_expandedCode_iff.mp hz, hzy⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨expBases B x, expBases_mem_expandedCode_iff.mpr hx, hxy⟩

private lemma mem_span_basis_lt_iff {m s : ℕ} (B : Module.Basis (Fin m) F L) {x : L} :
    x ∈ Submodule.span F (B '' {r : Fin m | r.val < s}) ↔
      ∀ r : Fin m, ¬ r.val < s → B.repr x r = 0 := by
  rw [B.mem_span_image]
  exact ⟨fun h r hr ↦ by_contra fun hnz ↦ hr (h (Finsupp.mem_support_iff.mpr hnz)),
    fun h r hr ↦ by_contra fun hnot ↦ absurd (h r hnot) (Finsupp.mem_support_iff.mp hr)⟩

/-- A prefix `{B r | r.val < s}` of a `Fin m`-indexed basis spans an `s`-dimensional subspace
when `s ≤ m`. -/
theorem finrank_span_basis_lt {m s : ℕ} (B : Module.Basis (Fin m) F L) (hs : s ≤ m) :
    Module.finrank F (Submodule.span F (B '' {r : Fin m | r.val < s})) = s := by
  let S : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ r.val < s)
  have hset : B '' {r : Fin m | r.val < s} = Set.range (fun r : S ↦ B r.1) := by ext x; simp [S]
  have hli : LinearIndependent F (fun r : S ↦ B r.1) :=
    B.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [hset, finrank_span_eq_card hli, Fintype.card_coe]
  refine (Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_).trans (Finset.card_range s)
  · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
  · intro a _ b _ hab; exact Fin.ext hab
  · intro r hr
    have hlt : r < m := lt_of_lt_of_le (Finset.mem_range.mp hr) hs
    exact ⟨⟨r, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩

/-- Explicit $F$-linear equivalence between the shortened expanded code
`shortenExpanded C B_j {p : ι × Fin m | p.2.val < s p.1}` and the RGSS code `rgssCode C V`
where `V i = Submodule.span F (B_j i '' {r : Fin m | r.val < s i})`. -/
noncomputable def shortenExpandedEquivRgss {m : ℕ} (C : LinearCode L ι)
    (B_j : ι → Module.Basis (Fin m) F L) (s : ι → ℕ) :
    shortenExpanded C B_j {p : ι × Fin m | p.2.val < s p.1} ≃ₗ[F]
      rgssCode C (fun i ↦ Submodule.span F (B_j i '' {r : Fin m | r.val < s i})) :=
  LinearEquiv.symm
    { toFun := fun x ↦
        ⟨fun u ↦ expBases B_j x.1 u.1, by
          rw [mem_shortenExpanded_iff]
          obtain ⟨hxC, hxV⟩ := mem_rgssCode_iff.mp x.2
          refine ⟨x.1, hxC, fun p hp ↦ ?_, fun _ ↦ rfl⟩
          rw [expBases_apply]
          exact (mem_span_basis_lt_iff (B_j p.1)).mp (hxV p.1) p.2 hp⟩
      invFun := fun y ↦
        ⟨(expBases B_j).symm (Subtype.val.extend y.1 0), by
          have hy := mem_expandedCode_iff.mp (TauCeti.mem_shorten_iff_extend_mem.mp y.2)
          rw [mem_rgssCode_iff]
          refine ⟨hy, fun i ↦ (mem_span_basis_lt_iff (B_j i)).mpr fun r hr ↦ ?_⟩
          have hr' : (i, r) ∉ {p : ι × Fin m | p.2.val < s p.1} := hr
          rw [repr_expBases_symm_apply, Function.extend_val_apply' hr', Pi.zero_apply]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext i; apply (B_j i).repr.injective; ext r
        simp only [repr_expBases_symm_apply]
        by_cases hr : r.val < s i
        · have hmem : (i, r) ∈ {p : ι × Fin m | p.2.val < s p.1} := hr
          rw [Function.extend_val_apply hmem, expBases_apply]
        · have hmem : (i, r) ∉ {p : ι × Fin m | p.2.val < s p.1} := hr
          rw [Function.extend_val_apply' hmem, Pi.zero_apply]
          exact ((mem_span_basis_lt_iff (B_j i)).mp ((mem_rgssCode_iff.mp x.2).2 i) r hr).symm
      right_inv := fun y ↦ by
        apply Subtype.ext; ext ⟨p, hp⟩
        simp only [LinearEquiv.apply_symm_apply]
        exact Subtype.val_injective.extend_apply y.1 0 ⟨p, hp⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- Forward application of `shortenExpandedEquivRgss`. -/
@[simp]
lemma shortenExpandedEquivRgss_apply {m : ℕ} (C : LinearCode L ι)
    (B_j : ι → Module.Basis (Fin m) F L) (s : ι → ℕ)
    (y : shortenExpanded C B_j {p : ι × Fin m | p.2.val < s p.1}) :
    (shortenExpandedEquivRgss C B_j s y : ι → L) =
      (expBases B_j).symm (Subtype.val.extend y.1 0) := by
  unfold shortenExpandedEquivRgss; rfl

/-- Inverse application of `shortenExpandedEquivRgss`. -/
@[simp]
lemma shortenExpandedEquivRgss_symm_apply {m : ℕ} (C : LinearCode L ι)
    (B_j : ι → Module.Basis (Fin m) F L) (s : ι → ℕ)
    (x : rgssCode C (fun i ↦ Submodule.span F (B_j i '' {r : Fin m | r.val < s i})))
    (u : {p : ι × Fin m | p.2.val < s p.1}) :
    ((shortenExpandedEquivRgss C B_j s).symm x : {p : ι × Fin m | p.2.val < s p.1} → F) u =
      expBases B_j x.1 u.1 := by
  unfold shortenExpandedEquivRgss; rfl

/-- **Proposition `\ref{short}` (general RGSS form)**: `S_U(C)` equals the $q$-ary image of
`rgssCode C V` in the partial bases `{B_j i r | r.val < s i}`. -/
theorem shortenExpanded_eq_map_rgssCode {m : ℕ} (C : LinearCode L ι)
    (B_j : ι → Module.Basis (Fin m) F L) (s : ι → ℕ) :
    shortenExpanded C B_j {p : ι × Fin m | p.2.val < s p.1} =
      (rgssCode C (fun i ↦ Submodule.span F (B_j i '' {r : Fin m | r.val < s i}))).map
        ((LinearMap.funLeft F F (Subtype.val :
          ({p : ι × Fin m | p.2.val < s p.1} → ι × Fin m))).comp
          (expBases B_j).toLinearMap) := by
  ext y
  constructor
  · intro hy
    refine ⟨(shortenExpandedEquivRgss C B_j s ⟨y, hy⟩).1,
      (shortenExpandedEquivRgss C B_j s ⟨y, hy⟩).2, ?_⟩
    have hinv := (shortenExpandedEquivRgss C B_j s).symm_apply_apply ⟨y, hy⟩
    ext u
    exact congrArg (fun z ↦ z.1 u) hinv
  · rintro ⟨x, hx, rfl⟩
    exact ((shortenExpandedEquivRgss C B_j s).symm ⟨x, hx⟩).2

/-- **Proposition `\ref{short}` (single-subspace specialization)**: `S_U(C)` equals the $q$-ary
image of `subspaceSubcode C V` in the partial basis `{B r | r.val < k}`. -/
theorem shortenExpanded_const_eq_map_subspaceSubcode {m : ℕ} (C : LinearCode L ι)
    (B : Module.Basis (Fin m) F L) (k : ℕ) :
    shortenExpanded C (fun _ ↦ B) {p : ι × Fin m | p.2.val < k} =
      (subspaceSubcode C (Submodule.span F (B '' {r : Fin m | r.val < k}))).map
        ((LinearMap.funLeft F F (Subtype.val :
          ({p : ι × Fin m | p.2.val < k} → ι × Fin m))).comp
          (expBasis B).toLinearMap) := by
  simpa [expBasis_def] using shortenExpanded_eq_map_rgssCode C (fun _ ↦ B) (fun _ ↦ k)

/-- **Corollary 2 (matrix action form)**: `S_U(C)` equals the $q$-ary image of `rgssCode C V`
in any fixed basis `B` multiplied on the right by the punctured block-diagonal change-of-basis
matrix `diag(Q_j)_{I_U}`. -/
theorem shortenExpanded_eq_map_blockDiag [DecidableEq ι] [Fintype ι] {m : ℕ}
    (C : LinearCode L ι) (B : Module.Basis (Fin m) F L)
    (B_j : ι → Module.Basis (Fin m) F L) (s : ι → ℕ) :
    shortenExpanded C B_j {p : ι × Fin m | p.2.val < s p.1} =
      ((rgssCode C (fun i ↦ Submodule.span F (B_j i '' {r : Fin m | r.val < s i}))).map
        (expBasis B).toLinearMap).map
          (Matrix.vecMulLinear
            ((blockDiagMatrix fun j ↦ changeOfBasisMatrix B (B_j j)).submatrix
              id (Subtype.val : {p : ι × Fin m | p.2.val < s p.1} → ι × Fin m))) := by
  rw [shortenExpanded_eq_map_rgssCode C B_j s, ← Submodule.map_comp]
  have hmap :
      (LinearMap.funLeft F F (Subtype.val :
          {p : ι × Fin m | p.2.val < s p.1} → ι × Fin m)).comp
          (expBases B_j).toLinearMap =
        (Matrix.vecMulLinear
          ((blockDiagMatrix fun j ↦ changeOfBasisMatrix B (B_j j)).submatrix
            id (Subtype.val : {p : ι × Fin m | p.2.val < s p.1} → ι × Fin m))).comp
          (expBasis B).toLinearMap := by
    refine LinearMap.ext fun x ↦ funext fun u ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.funLeft_apply,
      Matrix.vecMulLinear_apply, expBasis_def]
    have h := congrFun (expBases_eq_vecMul_blockDiag B B_j x) u.1
    rw [h]
    simp [Matrix.vecMul, dotProduct]
  rw [hmap]

/-- **Corollary 1 (matrix action form)**: for a subspace `V` with completed basis `D` and change
of basis matrix `Q = changeOfBasisMatrix B D`, `S_U(C)` equals the $q$-ary image of
`subspaceSubcode C V` in basis `B` multiplied by the punctured block-diagonal matrix
`diag(Q_u, ..., Q_u)`. -/
theorem shortenExpanded_const_eq_map_blockDiag [DecidableEq ι] [Fintype ι] {m : ℕ}
    (C : LinearCode L ι) (B D : Module.Basis (Fin m) F L) (k : ℕ) :
    shortenExpanded C (fun _ ↦ D) {p : ι × Fin m | p.2.val < k} =
      ((subspaceSubcode C (Submodule.span F (D '' {r : Fin m | r.val < k}))).map
        (expBasis B).toLinearMap).map
          (Matrix.vecMulLinear
            ((blockDiagMatrix fun _ : ι ↦ changeOfBasisMatrix B D).submatrix
              id (Subtype.val : {p : ι × Fin m | p.2.val < k} → ι × Fin m))) := by
  simpa using shortenExpanded_eq_map_blockDiag C B (fun _ ↦ D) (fun _ ↦ k)

/-- If `H_exp` is a parity-check matrix for `expandedCode C B_j`, then puncturing `H_exp` at
the columns outside `U` (keeping columns in `U`) yields a parity-check matrix for the shortened
expanded code `shortenExpanded C B_j U`. -/
theorem isParityCheckMatrix_shortenExpanded {ρ : Type*} [Fintype ι] [Fintype κ] [Finite ρ]
    {C : LinearCode L ι} {B_j : ι → Module.Basis κ F L} {U : Set (ι × κ)} [Fintype U]
    {H_exp : Matrix ρ (ι × κ) F}
    (hH : (expandedCode C B_j).IsParityCheckMatrix H_exp) :
    (shortenExpanded C B_j U).IsParityCheckMatrix (H_exp.submatrix id Subtype.val) := by
  have : Fintype ρ := Fintype.ofFinite ρ
  rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual] at hH ⊢
  rw [shortenExpanded_def, TauCeti.euclideanDual_shorten, LinearCode.isGeneratorMatrix_def]
  ext y
  rw [Matrix.mem_generatedBy_iff, TauCeti.mem_puncture]
  have hgen : H_exp.generatedBy = (expandedCode C B_j).euclideanDual :=
    (LinearCode.isGeneratorMatrix_def _ _).mp hH
  simp only [← hgen, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a ᵥ* H_exp, ⟨a, rfl⟩, fun u ↦ by simp [Matrix.vecMul, dotProduct]⟩
  · rintro ⟨x, ⟨a, rfl⟩, hay⟩
    exact ⟨a, funext fun u ↦ by simpa [Matrix.vecMul, dotProduct] using hay u⟩

/-- Given a `Fin m`-indexed `F`-basis `B` of `L` whose first `s ≤ m` elements span `V`,
construct the induced `Fin s`-indexed `F`-basis of `V`. -/
noncomputable def subBasisOfSpanLt {m : ℕ} (B : Module.Basis (Fin m) F L)
    (V : Submodule F L) (s : ℕ) (hs : s ≤ m)
    (hV : Submodule.span F (B '' {r : Fin m | r.val < s}) = V) :
    Module.Basis (Fin s) F V :=
  let v : Fin s → V := fun r ↦
    ⟨B ⟨r.val, lt_of_lt_of_le r.isLt hs⟩,
      hV ▸ Submodule.subset_span ⟨⟨r.val, lt_of_lt_of_le r.isLt hs⟩, r.isLt, rfl⟩⟩
  have hli : LinearIndependent F v :=
    LinearIndependent.of_comp V.subtype
      (B.linearIndependent.comp (fun r : Fin s ↦ ⟨r.val, lt_of_lt_of_le r.isLt hs⟩)
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  have hrange : (V.subtype '' Set.range v) = B '' {r : Fin m | r.val < s} := by
    ext y
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hs⟩, r.isLt, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨v ⟨r.val, hr⟩, ⟨⟨r.val, hr⟩, rfl⟩, rfl⟩
  have hsp : (⊤ : Submodule F V) ≤ Submodule.span F (Set.range v) := by
    intro x _
    have hxV : (x : L) ∈ Submodule.span F (V.subtype '' Set.range v) := by
      rw [hrange, hV]
      exact x.2
    rw [← Submodule.map_span, Submodule.mem_map] at hxV
    obtain ⟨y, hy, hyx⟩ := hxV
    rwa [← V.subtype_injective hyx]
  Module.Basis.mk hli hsp

/-- The `r`-th basis element of `subBasisOfSpanLt B V s hs hV` coerces to
`B ⟨r.val, lt_of_lt_of_le r.isLt hs⟩`. -/
@[simp]
lemma coe_subBasisOfSpanLt_apply {m : ℕ} (B : Module.Basis (Fin m) F L)
    (V : Submodule F L) (s : ℕ) (hs : s ≤ m)
    (hV : Submodule.span F (B '' {r : Fin m | r.val < s}) = V) (r : Fin s) :
    (subBasisOfSpanLt B V s hs hV r : L) = B ⟨r.val, lt_of_lt_of_le r.isLt hs⟩ := by
  simp [subBasisOfSpanLt]

private lemma span_basis_lt_eq_of_subBasis {m s : ℕ} (B : Module.Basis (Fin m) F L)
    (V : Submodule F L) (hs : s ≤ m) (D_sub : Module.Basis (Fin s) F V)
    (hB : ∀ (r : Fin s) (hr : r.val < m), B ⟨r.val, hr⟩ = (D_sub r : L)) :
    Submodule.span F (B '' {r : Fin m | r.val < s}) = V := by
  have hset : B '' {r : Fin m | r.val < s} = Set.range (fun r : Fin s ↦ (D_sub r : L)) := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r.val, hr⟩, (hB ⟨r.val, hr⟩ r.isLt).symm⟩
    · rintro ⟨r, rfl⟩
      have hr : r.val < m := lt_of_lt_of_le r.isLt hs
      exact ⟨⟨r.val, hr⟩, r.isLt, hB r hr⟩
  rw [hset]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact (D_sub r).2
  · intro x hx
    have hx_eq : x = ∑ r : Fin s, D_sub.repr ⟨x, hx⟩ r • (D_sub r : L) := by
      have hval := congrArg Subtype.val (D_sub.sum_repr ⟨x, hx⟩).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hval
    rw [hx_eq]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- **Proposition `\ref{short}` (general RGSS form for arbitrary subspaces)**: for any subspaces
`V i ≤ L` spanned by `{B_j i r | r.val < s i}`, `S_U(C)` equals the $q$-ary image of
`rgssCode C V` in those partial bases. -/
theorem shortenExpanded_eq_map_rgssCode_of_subspaces {m : ℕ} (C : LinearCode L ι)
    (B_j : ι → Module.Basis (Fin m) F L) (s : ι → ℕ) (V : ι → Submodule F L)
    (hV : ∀ i, Submodule.span F (B_j i '' {r : Fin m | r.val < s i}) = V i) :
    shortenExpanded C B_j {p : ι × Fin m | p.2.val < s p.1} =
      (rgssCode C V).map
        ((LinearMap.funLeft F F (Subtype.val :
          ({p : ι × Fin m | p.2.val < s p.1} → ι × Fin m))).comp
          (expBases B_j).toLinearMap) := by
  rw [← funext hV]
  exact shortenExpanded_eq_map_rgssCode C B_j s

/-- **Corollary 2 (completed-basis form for arbitrary subspaces)**: for subspaces `V i ≤ L` with
bases `D_sub i` extended to `Fin m`-indexed bases `B_j i` of `L`, `S_U(C)` equals the $q$-ary image
of `rgssCode C V` in any fixed basis `B` multiplied on the right by the punctured block-diagonal
change-of-basis matrix `diag(Q_j)_{I_U}`. -/
theorem shortenExpanded_eq_map_blockDiag_of_subspaces [DecidableEq ι] [Fintype ι] {m : ℕ}
    (C : LinearCode L ι) (B : Module.Basis (Fin m) F L)
    (B_j : ι → Module.Basis (Fin m) F L) (s : ι → ℕ) (V : ι → Submodule F L)
    (hs : ∀ i, s i ≤ m) (D_sub : ∀ i, Module.Basis (Fin (s i)) F (V i))
    (hB_j : ∀ i (r : Fin (s i)) (hr : r.val < m), B_j i ⟨r.val, hr⟩ = (D_sub i r : L)) :
    shortenExpanded C B_j {p : ι × Fin m | p.2.val < s p.1} =
      ((rgssCode C V).map (expBasis B).toLinearMap).map
        (Matrix.vecMulLinear
          ((blockDiagMatrix fun j ↦ changeOfBasisMatrix B (B_j j)).submatrix
            id (Subtype.val : {p : ι × Fin m | p.2.val < s p.1} → ι × Fin m))) := by
  have hV : ∀ i, Submodule.span F (B_j i '' {r : Fin m | r.val < s i}) = V i :=
    fun i ↦ span_basis_lt_eq_of_subBasis (B_j i) (V i) (hs i) (D_sub i) (hB_j i)
  rw [← funext hV]
  exact shortenExpanded_eq_map_blockDiag C B B_j s

/-- **Corollary 1 (completed-basis form for an arbitrary subspace)**: for any subspace `V ≤ L`
with basis `D_sub` extended to a `Fin m`-indexed basis `D` of `L`, `S_U(C)` equals the $q$-ary
image of `subspaceSubcode C V` in any fixed basis `B` multiplied on the right by the punctured
block-diagonal change-of-basis matrix `diag(Q, ..., Q)_{I_U}`. -/
theorem shortenExpanded_const_eq_map_blockDiag_of_subspace [DecidableEq ι] [Fintype ι] {m : ℕ}
    (C : LinearCode L ι) (B D : Module.Basis (Fin m) F L) (s : ℕ) (V : Submodule F L)
    (hs : s ≤ m) (D_sub : Module.Basis (Fin s) F V)
    (hD : ∀ (r : Fin s) (hr : r.val < m), D ⟨r.val, hr⟩ = (D_sub r : L)) :
    shortenExpanded C (fun _ ↦ D) {p : ι × Fin m | p.2.val < s} =
      ((subspaceSubcode C V).map (expBasis B).toLinearMap).map
        (Matrix.vecMulLinear
          ((blockDiagMatrix fun _ : ι ↦ changeOfBasisMatrix B D).submatrix
            id (Subtype.val : {p : ι × Fin m | p.2.val < s} → ι × Fin m))) := by
  simpa using shortenExpanded_eq_map_blockDiag_of_subspaces C B (fun _ ↦ D) (fun _ ↦ s)
    (fun _ ↦ V) (fun _ ↦ hs) (fun _ ↦ D_sub) (fun _ ↦ hD)

end ShortenedPunctured

/-! ### 2. Basis Completion for Arbitrary Subspaces -/

section BasisCompletion

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- **Basis completion (Algorithm 1, Step 2)**: any `Fin s`-indexed `F`-basis `D` of a subspace
`V ≤ L` extends to a `Fin m`-indexed `F`-basis `B` of `L` (`m = Module.finrank F L`) whose first
`s` elements agree with `D` and span `V`. -/
theorem exists_basis_extending_basis {m s : ℕ} (hm : Module.finrank F L = m)
    (V : Submodule F L) (D : Module.Basis (Fin s) F V) :
    ∃ B : Module.Basis (Fin m) F L,
      (∀ i : Fin s, (h : i.val < m) → B ⟨i.val, h⟩ = (D i : L)) ∧
      Submodule.span F (B '' {r : Fin m | r.val < s}) = V := by
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  have hs_eq : Module.finrank F V = s := by
    rw [Module.finrank_eq_card_basis D, Fintype.card_fin]
  have hadd : s + Module.finrank F W = m := by
    rw [← hs_eq, ← hm]
    exact Submodule.finrank_add_eq_of_isCompl hVW
  have hW_dim : Module.finrank F W = m - s := by omega
  let B_W : Module.Basis (Fin (m - s)) F W :=
    (Module.finBasis F W).reindex (Fintype.equivFinOfCardEq (by simp [hW_dim]))
  let eSum : Fin s ⊕ Fin (m - s) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (by omega : s + (m - s) = m))
  let B : Module.Basis (Fin m) F L :=
    ((D.prod B_W).map (Submodule.prodEquivOfIsCompl V W hVW)).reindex eSum
  have hB_prefix : ∀ (i : Fin s) (h : i.val < m), B ⟨i.val, h⟩ = (D i : L) := by
    intro i h
    have he : eSum (Sum.inl i) = ⟨i.val, h⟩ := by
      ext; simp [eSum, finSumFinEquiv_apply_left]
    rw [← he]
    simp only [B, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      Module.Basis.prod_apply, Submodule.prodEquivOfIsCompl]
    change (D i : L) + (0 : L) = (D i : L)
    exact add_zero _
  refine ⟨B, hB_prefix, ?_⟩
  have hs_le : s ≤ m := by omega
  have hset : B '' {r : Fin m | r.val < s} = Set.range (fun i : Fin s ↦ (D i : L)) := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r.val, hr⟩, (hB_prefix ⟨r.val, hr⟩ r.isLt).symm⟩
    · rintro ⟨i, rfl⟩
      have hi : i.val < m := lt_of_lt_of_le i.isLt hs_le
      exact ⟨⟨i.val, hi⟩, i.isLt, hB_prefix i hi⟩
  rw [hset]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (D i).2
  · intro x hx
    have hrepr := D.sum_repr ⟨x, hx⟩
    have hx_eq : x = ∑ i : Fin s, D.repr ⟨x, hx⟩ i • (D i : L) := by
      have hval := congrArg Subtype.val hrepr.symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hval
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every `F`-subspace `V ≤ L` of dimension `s` is spanned by the first `s` elements of some
`Fin m`-indexed `F`-basis `B` of `L` (`m = Module.finrank F L`). -/
theorem exists_basis_extending_subspace {m : ℕ} (hm : Module.finrank F L = m)
    (V : Submodule F L) :
    ∃ B : Module.Basis (Fin m) F L,
      Submodule.span F (B '' {r : Fin m | r.val < Module.finrank F V}) = V := by
  let D : Module.Basis (Fin (Module.finrank F V)) F V :=
    (Module.finBasis F V).reindex (Fintype.equivFinOfCardEq (by simp))
  obtain ⟨B, _, hspan⟩ := exists_basis_extending_basis hm V D
  exact ⟨B, hspan⟩

end BasisCompletion

/-! ### 3. General Cardinality Lower Bound via Grassmann's Formula -/

section CardinalityLowerBound

variable {F L ι : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L] [Fintype ι]

private noncomputable def piSubmoduleEquiv (V : ι → Submodule F L) :
    (Submodule.pi Set.univ V) ≃ₗ[F] (∀ i : ι, V i) where
  toFun x i := ⟨x.1 i, Submodule.mem_pi.mp x.2 i (Set.mem_univ i)⟩
  invFun y := ⟨fun i ↦ (y i).1, Submodule.mem_pi.mpr fun i _ ↦ (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_pi_univ (V : ι → Submodule F L) :
    Module.finrank F (Submodule.pi Set.univ V) = ∑ i, Module.finrank F (V i) := by
  have : ∀ i, Module.Finite F (V i) := fun _ ↦ inferInstance
  rw [(piSubmoduleEquiv V).finrank_eq, Module.finrank_pi_fintype]

/-- **Proposition `\ref{prop1}` (dimension form)**: unconditionally (without nestedness
assumptions), `(∑ i, finrank F (V i)) - finrank F L * (card ι - finrank L C) ≤
finrank F (rgssCode C V)`. -/
theorem sum_finrank_sub_le_finrank_rgssCode (C : LinearCode L ι) (V : ι → Submodule F L) :
    (∑ i, Module.finrank F (V i)) - Module.finrank F L * (Fintype.card ι - Module.finrank L C) ≤
      Module.finrank F (rgssCode C V) := by
  let W : Submodule F (ι → L) := Submodule.pi Set.univ V
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (C.restrictScalars F) W
  have hsup : Module.finrank F ((C.restrictScalars F ⊔ W : Submodule F (ι → L))) ≤
      Fintype.card ι * Module.finrank F L := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hC : Module.finrank F (C.restrictScalars F) = Module.finrank F L * Module.finrank L C := by
    have htower := Module.finrank_mul_finrank F L (C.restrictScalars F)
    rw [(C.restrictScalarsEquiv F).finrank_eq] at htower; exact htower.symm
  have hW : Module.finrank F W = ∑ i, Module.finrank F (V i) := finrank_pi_univ V
  have hk : Module.finrank L C ≤ Fintype.card ι := by
    have hle := Submodule.finrank_le C; rwa [Module.finrank_fintype_fun_eq_card] at hle
  have hmul : Module.finrank F L * Module.finrank L C +
      Module.finrank F L * (Fintype.card ι - Module.finrank L C) =
      Fintype.card ι * Module.finrank F L := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hk, mul_comm]
  rw [← rgssCode_def] at hgrass; rw [hC, hW] at hgrass; omega

/-- **Proposition `\ref{prop1}` (cardinality form)**: over a finite base field `F`,
`Nat.card F ^ ((∑ i, finrank F (V i)) - finrank F L * (card ι - finrank L C)) ≤
Nat.card (rgssCode C V)`. -/
theorem pow_sum_finrank_sub_le_natCard_rgssCode [Finite F]
    (C : LinearCode L ι) (V : ι → Submodule F L) :
    Nat.card F ^ ((∑ i, Module.finrank F (V i)) -
        Module.finrank F L * (Fintype.card ι - Module.finrank L C)) ≤
      Nat.card (rgssCode C V) := by
  rw [natCard_rgssCode_eq_pow_finrank]
  exact Nat.pow_le_pow_right Nat.card_pos (sum_finrank_sub_le_finrank_rgssCode C V)

/-- **Gabidulin--Loidreau Corollary (Proposition 1 of [GL08])**:
`Nat.card F ^ (card ι * finrank F V - finrank F L * (card ι - finrank L C)) ≤
Nat.card (subspaceSubcode C V)`. -/
theorem pow_card_mul_finrank_sub_le_natCard_subspaceSubcode [Finite F]
    (C : LinearCode L ι) (V : Submodule F L) :
    Nat.card F ^ (Fintype.card ι * Module.finrank F V -
        Module.finrank F L * (Fintype.card ι - Module.finrank L C)) ≤
      Nat.card (subspaceSubcode C V) := by
  have h := pow_sum_finrank_sub_le_natCard_rgssCode C (fun _ ↦ V)
  simpa [Finset.sum_const, smul_eq_mul] using h

end CardinalityLowerBound

end Papers.arxiv_2301_12523
