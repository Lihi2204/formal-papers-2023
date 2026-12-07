module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ousmane Ndiaye, Peter Arnaud Kidoudou, and Hervé Tale Kalachi, "Generalized Subspace Subcodes in
the Rank Metric", arXiv:2301.12523 (v2), https://arxiv.org/abs/2301.12523. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.InformationTheory.Coding.Matrix

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Subspace Subcodes, Expanded Codes, and the Basis-Change Theorem

This module formalizes the first part of Section 3 of
Ndiaye--Kidoudou--Kalachi (*Generalized Subspace Subcodes in the Rank Metric*,
`arXiv:2301.12523v2`):

1. **Subspace subcodes and RGSS codes**:
   - `subspaceSubcode`, `rgssCode`, `rgssCode_const_eq_subspaceSubcode`,
     `natCard_rgssCode_eq_pow_finrank`, `natCard_subspaceSubcode_eq_pow_finrank`.
2. **Coordinate expansion and expanded codes**:
   - `phiBasis`, `expBases`, `expBasis`, `expandedCode`, `finrank_expandedCode`.
3. **Expanded generator and parity-check matrices**:
   - `expGenMatBlock`, `expGenMatBlock_transpose_eq_toMatrix`, `expGenMat`,
     `isGeneratorMatrix_expGenMat`, `expParityCheckMat`, `isParityCheckMatrix_expParityCheckMat`,
     `isParityCheckMatrix_expGenMat_transpose`.
4. **Basis-change theorem**:
   - `changeOfBasisMatrix`, `basisOfChangeMatrix`, `blockDiagMatrix`,
     `expandedCode_eq_map_blockDiag`, `expGenMat_eq_mul_blockDiag`,
     `expParityCheckMat_eq_mul_blockDiag`, plus the explicit `GL_m(F)`-parameterized forms
     `expandedCode_basisOfChangeMatrix_eq_map_blockDiag`,
     `expGenMat_basisOfChangeMatrix_eq_mul_blockDiag`,
     `expParityCheckMat_basisOfChangeMatrix_eq_mul_blockDiag`, the general parity-check
     transformation `isParityCheckMatrix_mul_blockDiag_invTranspose`, and the explicit bijection
     `basisEquivGL` between `Fin m`-indexed `F`-bases of `L` and `GL_m(F)`.

## Main declarations

* `subspaceSubcode`, `rgssCode`, `rgssCode_const_eq_subspaceSubcode`
* `phiBasis`, `expBases`, `expBasis`, `expandedCode`, `finrank_expandedCode`
* `expGenMatBlock`, `expGenMat`, `isGeneratorMatrix_expGenMat`, `expParityCheckMat`,
  `isParityCheckMatrix_expParityCheckMat`, `isParityCheckMatrix_expGenMat_transpose`
* `changeOfBasisMatrix`, `basisOfChangeMatrix`, `blockDiagMatrix`, `expandedCode_eq_map_blockDiag`,
  `expGenMat_eq_mul_blockDiag`, `expParityCheckMat_eq_mul_blockDiag`,
  `expandedCode_basisOfChangeMatrix_eq_map_blockDiag`,
  `expGenMat_basisOfChangeMatrix_eq_mul_blockDiag`,
  `expParityCheckMat_basisOfChangeMatrix_eq_mul_blockDiag`,
  `isParityCheckMatrix_mul_blockDiag_invTranspose`, `basisEquivGL`, `coe_basisEquivGL_apply`,
  `basisEquivGL_symm_apply`

## Source correspondence

* `Geralized_suspace_subcode.tex` (`arXiv:2301.12523v2`), §3, lines 221–451.

## Formalization notes

* In Proposition 3 (lines 279–287), the source prose describes the matrix
  as a parity-check matrix "with respect to the $n - k$ bases" of the syndrome while codewords
  are expanded in `B`, whereas Theorem 3.1 uses the same symbol with `n` codeword bases
  and syndrome basis `B`. Here `expParityCheckMat` separates codeword bases `C_j` and syndrome
  bases `S_i`.
-/

public section

namespace Papers.arxiv_2301_12523

open scoped Matrix
open TauCeti

/-! ### 1. Subspace Subcodes and Rank Generalized Subspace Subcodes -/

section SubspaceSubcodes

variable {F L ι : Type*} [Field F] [Field L] [Algebra F L]

/-- The **subspace subcode** of an $L$-linear code `C` with respect to an $F$-subspace `V ≤ L`:
the $F$-subspace of codewords in `C` whose coordinates all lie in `V`. -/
def subspaceSubcode (C : LinearCode L ι) (V : Submodule F L) : Submodule F (ι → L) :=
  C.restrictScalars F ⊓ Submodule.pi Set.univ fun _ ↦ V

/-- Unfolding characterization of `subspaceSubcode`. -/
lemma subspaceSubcode_def (C : LinearCode L ι) (V : Submodule F L) :
    subspaceSubcode C V = C.restrictScalars F ⊓ Submodule.pi Set.univ fun _ ↦ V := by
  unfold subspaceSubcode; rfl

/-- Membership characterization for `subspaceSubcode`. -/
@[simp, grind =]
lemma mem_subspaceSubcode_iff {C : LinearCode L ι} {V : Submodule F L} {x : ι → L} :
    x ∈ subspaceSubcode C V ↔ x ∈ C ∧ ∀ i, x i ∈ V := by
  simp [subspaceSubcode_def, Submodule.mem_pi]

/-- The **rank generalized subspace subcode (RGSS)** of `C` with respect to a family of
$F$-subspaces `V : ι → Submodule F L`. -/
def rgssCode (C : LinearCode L ι) (V : ι → Submodule F L) : Submodule F (ι → L) :=
  C.restrictScalars F ⊓ Submodule.pi Set.univ V

/-- Unfolding characterization of `rgssCode`. -/
lemma rgssCode_def (C : LinearCode L ι) (V : ι → Submodule F L) :
    rgssCode C V = C.restrictScalars F ⊓ Submodule.pi Set.univ V := by
  unfold rgssCode; rfl

/-- Membership characterization for `rgssCode`. -/
@[simp, grind =]
lemma mem_rgssCode_iff {C : LinearCode L ι} {V : ι → Submodule F L} {x : ι → L} :
    x ∈ rgssCode C V ↔ x ∈ C ∧ ∀ i, x i ∈ V i := by
  simp [rgssCode_def, Submodule.mem_pi]

/-- When all coordinate subspaces coincide, `rgssCode` reduces to `subspaceSubcode`. -/
@[simp]
lemma rgssCode_const_eq_subspaceSubcode (C : LinearCode L ι) (V : Submodule F L) :
    rgssCode C (fun _ ↦ V) = subspaceSubcode C V := by
  rw [rgssCode_def, subspaceSubcode_def]

/-- Cardinality of a rank generalized subspace subcode in terms of its $F$-dimension. -/
theorem natCard_rgssCode_eq_pow_finrank [Finite ι] [Module.Finite F L]
    (C : LinearCode L ι) (V : ι → Submodule F L) :
    Nat.card (rgssCode C V) = Nat.card F ^ Module.finrank F (rgssCode C V) :=
  Module.natCard_eq_pow_finrank

/-- Cardinality of a subspace subcode in terms of its $F$-dimension. -/
theorem natCard_subspaceSubcode_eq_pow_finrank [Finite ι] [Module.Finite F L]
    (C : LinearCode L ι) (V : Submodule F L) :
    Nat.card (subspaceSubcode C V) = Nat.card F ^ Module.finrank F (subspaceSubcode C V) :=
  Module.natCard_eq_pow_finrank

end SubspaceSubcodes

/-! ### 2. Coordinate Expansion and Expanded Codes -/

section Expansion

variable {F L ι κ : Type*} [Field F] [Field L] [Algebra F L]

/-- The $F$-linear coordinate isomorphism `L ≃ₗ[F] (κ → F)` attached to a finite $F$-basis `B`. -/
noncomputable def phiBasis [Finite κ] (B : Module.Basis κ F L) : L ≃ₗ[F] (κ → F) :=
  B.equivFun

/-- Unfolding characterization of `phiBasis`. -/
lemma phiBasis_def [Finite κ] (B : Module.Basis κ F L) :
    phiBasis B = B.equivFun := by
  unfold phiBasis; rfl

/-- Forward application of `phiBasis`. -/
@[simp]
lemma phiBasis_apply [Finite κ] (B : Module.Basis κ F L) (x : L) :
    phiBasis B x = B.repr x := by
  unfold phiBasis; rfl

/-- Inverse application of `phiBasis`. -/
@[simp]
lemma phiBasis_symm_apply [Fintype κ] (B : Module.Basis κ F L) (c : κ → F) :
    (phiBasis B).symm c = ∑ r, c r • B r :=
  B.equivFun_symm_apply c

/-- The coordinate expansion isomorphism `(ι → L) ≃ₗ[F] (ι × κ → F)` with respect to a family of
bases `B : ι → Module.Basis κ F L`. -/
noncomputable def expBases [Finite κ] (B : ι → Module.Basis κ F L) :
    (ι → L) ≃ₗ[F] (ι × κ → F) :=
  (LinearEquiv.piCongrRight fun i ↦ (B i).equivFun).trans (LinearEquiv.curry F F ι κ).symm

/-- Unfolding characterization of `expBases`. -/
lemma expBases_def [Finite κ] (B : ι → Module.Basis κ F L) :
    expBases B =
      (LinearEquiv.piCongrRight fun i ↦ (B i).equivFun).trans (LinearEquiv.curry F F ι κ).symm := by
  unfold expBases; rfl

/-- Forward application of `expBases`. -/
@[simp]
lemma expBases_apply [Finite κ] (B : ι → Module.Basis κ F L) (x : ι → L) (p : ι × κ) :
    expBases B x p = (B p.1).repr (x p.1) p.2 := by
  simp [expBases_def, Function.uncurry]

/-- Inverse application of `expBases`. -/
@[simp]
lemma expBases_symm_apply [Fintype κ] (B : ι → Module.Basis κ F L)
    (y : ι × κ → F) (i : ι) :
    (expBases B).symm y i = ∑ r, y (i, r) • B i r := by simp [expBases_def]

/-- Basis coordinates of the inverse expansion `(expBases B).symm y`. -/
lemma repr_expBases_symm_apply [Finite κ] (B : ι → Module.Basis κ F L)
    (y : ι × κ → F) (i : ι) (r : κ) :
    (B i).repr ((expBases B).symm y i) r = y (i, r) := by
  have h := expBases_apply B ((expBases B).symm y) (i, r)
  rw [LinearEquiv.apply_symm_apply] at h; exact h.symm

/-- Coordinate expansion with respect to a single basis `B` across all coordinates. -/
noncomputable def expBasis [Finite κ] (B : Module.Basis κ F L) :
    (ι → L) ≃ₗ[F] (ι × κ → F) :=
  expBases (fun _ ↦ B)

/-- Unfolding characterization of `expBasis`. -/
lemma expBasis_def [Finite κ] (B : Module.Basis κ F L) :
    expBasis (ι := ι) B = expBases (fun _ ↦ B) := by
  unfold expBasis; rfl

/-- Forward application of `expBasis`. -/
@[simp]
lemma expBasis_apply [Finite κ] (B : Module.Basis κ F L) (x : ι → L) (p : ι × κ) :
    expBasis B x p = B.repr (x p.1) p.2 :=
  expBases_apply (fun _ ↦ B) x p

/-- Inverse application of `expBasis`. -/
@[simp]
lemma expBasis_symm_apply [Fintype κ] (B : Module.Basis κ F L) (y : ι × κ → F) (i : ι) :
    (expBasis B).symm y i = ∑ r, y (i, r) • B r :=
  expBases_symm_apply (fun _ ↦ B) y i

/-- The **expanded code** ($q$-ary image) of an $L$-linear code `C` with respect to a family of
bases `B : ι → Module.Basis κ F L`. -/
noncomputable def expandedCode [Finite κ] (C : LinearCode L ι)
    (B : ι → Module.Basis κ F L) : LinearCode F (ι × κ) :=
  (C.restrictScalars F).map (expBases B).toLinearMap

/-- Unfolding characterization of `expandedCode`. -/
lemma expandedCode_def [Finite κ] (C : LinearCode L ι) (B : ι → Module.Basis κ F L) :
    expandedCode C B = (C.restrictScalars F).map (expBases B).toLinearMap := by
  unfold expandedCode; rfl

/-- Membership characterization for `expandedCode` via the inverse expansion. -/
@[simp, grind =]
lemma mem_expandedCode_iff [Finite κ] {C : LinearCode L ι} {B : ι → Module.Basis κ F L}
    {y : ι × κ → F} :
    y ∈ expandedCode C B ↔ (expBases B).symm y ∈ C := by
  rw [expandedCode_def, Submodule.mem_map_equiv]; rfl

/-- Existential membership characterization for `expandedCode`. -/
lemma mem_expandedCode_iff_exists [Finite κ] {C : LinearCode L ι}
    {B : ι → Module.Basis κ F L} {y : ι × κ → F} :
    y ∈ expandedCode C B ↔ ∃ x ∈ C, expBases B x = y := by
  rw [expandedCode_def, Submodule.mem_map]; simp

/-- Forward-expansion membership characterization for `expandedCode`. -/
lemma expBases_mem_expandedCode_iff [Finite κ] {C : LinearCode L ι}
    {B : ι → Module.Basis κ F L} {x : ι → L} :
    expBases B x ∈ expandedCode C B ↔ x ∈ C := by simp

/-- The $F$-dimension of the expanded code is `Fintype.card κ * Module.finrank L C`. -/
theorem finrank_expandedCode [Fintype κ] (C : LinearCode L ι)
    (B : ι → Module.Basis κ F L) :
    Module.finrank F (expandedCode C B) = Fintype.card κ * Module.finrank L C := by
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    have : Module.Finite F L := Module.Finite.of_basis (B i)
    have htower := Module.finrank_mul_finrank F L (C.restrictScalars F)
    rw [(C.restrictScalarsEquiv F).finrank_eq] at htower
    rw [expandedCode_def, LinearEquiv.finrank_map_eq, ← htower,
      Module.finrank_eq_card_basis (B i)]
  · rw [not_nonempty_iff] at hι
    have : Subsingleton (ι → L) := inferInstance
    have : Subsingleton (ι × κ → F) := inferInstance
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton, mul_zero]

end Expansion

/-! ### 3. Expanded Generator and Parity-Check Matrices -/

section ExpandedMatrices

variable {F L ι κ ρ : Type*} [Field F] [Field L] [Algebra F L]

/-- The `κ × κ` block over `F` representing multiplication by `x : L` from basis `B` to basis `D`,
with rows indexed by `B` and columns indexed by `D`. -/
noncomputable def expGenMatBlock (B D : Module.Basis κ F L) (x : L) : Matrix κ κ F :=
  Matrix.of fun r c ↦ D.repr (B r * x) c

/-- Unfolding characterization of `expGenMatBlock`. -/
lemma expGenMatBlock_def (B D : Module.Basis κ F L) (x : L) :
    expGenMatBlock B D x = Matrix.of fun r c ↦ D.repr (B r * x) c := by
  unfold expGenMatBlock; rfl

/-- Entrywise formula for `expGenMatBlock`. -/
@[simp, grind =]
lemma expGenMatBlock_apply (B D : Module.Basis κ F L) (x : L) (r c : κ) :
    expGenMatBlock B D x r c = D.repr (B r * x) c := by
  unfold expGenMatBlock; rfl

/-- The transpose of `expGenMatBlock B D x` equals
`LinearMap.toMatrix B D (LinearMap.mulLeft F x)`. -/
theorem expGenMatBlock_transpose_eq_toMatrix [Fintype κ] [DecidableEq κ]
    (B D : Module.Basis κ F L) (x : L) :
    (expGenMatBlock B D x)ᵀ = LinearMap.toMatrix B D (LinearMap.mulLeft F x) := by
  ext c r; simp [LinearMap.toMatrix_apply, mul_comm]

/-- Expanded generator matrix of `G : Matrix ρ ι L` from source basis `B` with respect to
coordinate bases `B_j : ι → Module.Basis κ F L`. -/
noncomputable def expGenMat (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L)
    (G : Matrix ρ ι L) : Matrix (ρ × κ) (ι × κ) F :=
  Matrix.of fun p q ↦ (B_j q.1).repr (B p.2 * G p.1 q.1) q.2

/-- Unfolding characterization of `expGenMat`. -/
lemma expGenMat_def (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L)
    (G : Matrix ρ ι L) :
    expGenMat B B_j G = Matrix.of fun p q ↦ (B_j q.1).repr (B p.2 * G p.1 q.1) q.2 := by
  unfold expGenMat; rfl

/-- Entrywise formula for `expGenMat`. -/
@[simp, grind =]
lemma expGenMat_apply (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L)
    (G : Matrix ρ ι L) (p : ρ × κ) (q : ι × κ) :
    expGenMat B B_j G p q = (B_j q.1).repr (B p.2 * G p.1 q.1) q.2 := by
  unfold expGenMat; rfl

/-- The `(i, r)`-th row of `expGenMat B B_j G` is the expansion of `B r • G.row i`. -/
lemma expGenMat_row [Finite κ] (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L)
    (G : Matrix ρ ι L) (i : ρ) (r : κ) :
    (expGenMat B B_j G).row (i, r) = expBases B_j (B r • G.row i) := by
  ext ⟨j, c⟩; simp [smul_eq_mul]

/-- Each `(p.1, q.1)`-block of `expGenMat B B_j G` is `expGenMatBlock B (B_j q.1) (G p.1 q.1)`. -/
lemma expGenMat_block (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L)
    (G : Matrix ρ ι L) (p : ρ × κ) (q : ι × κ) :
    expGenMat B B_j G p q = expGenMatBlock B (B_j q.1) (G p.1 q.1) p.2 q.2 := by
  rw [expGenMat_apply, expGenMatBlock_apply]

private lemma vecMul_expGenMat_eq_expBases [Fintype ρ] [Fintype κ]
    (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L) (G : Matrix ρ ι L)
    (a : ρ × κ → F) :
    a ᵥ* expGenMat B B_j G = expBases B_j ((fun i ↦ ∑ r, a (i, r) • B r) ᵥ* G) := by
  ext ⟨j, s⟩
  simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    expGenMat_apply, expBases_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_comm

/-- **Proposition `\ref{ExtGenMat}` (part 1)**: if `G` is a generator matrix for `C`, then
`expGenMat B B_j G` is a generator matrix for `expandedCode C B_j`. -/
theorem isGeneratorMatrix_expGenMat [Fintype ρ] [Fintype κ] {C : LinearCode L ι}
    {G : Matrix ρ ι L} (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L)
    (hG : C.IsGeneratorMatrix G) :
    (expandedCode C B_j).IsGeneratorMatrix (expGenMat B B_j G) := by
  rw [LinearCode.isGeneratorMatrix_iff_forall]
  constructor
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_expandedCode_iff_exists.mp hx
    obtain ⟨m, hm⟩ := (LinearCode.isGeneratorMatrix_iff_forall.mp hG).1 c hc
    refine ⟨fun p ↦ B.repr (m p.1) p.2, ?_⟩
    rw [vecMul_expGenMat_eq_expBases]
    simp only [B.sum_repr, hm]
  · intro a
    rw [vecMul_expGenMat_eq_expBases, expBases_mem_expandedCode_iff]
    exact (LinearCode.isGeneratorMatrix_iff_forall.mp hG).2 _

/-- Expanded parity-check matrix of `H : Matrix ρ ι L` with respect to codeword-coordinate bases
`C_j : ι → Module.Basis κ F L` and syndrome-coordinate bases `S_i : ρ → Module.Basis κ F L`. -/
noncomputable def expParityCheckMat (C_j : ι → Module.Basis κ F L)
    (S_i : ρ → Module.Basis κ F L) (H : Matrix ρ ι L) : Matrix (ρ × κ) (ι × κ) F :=
  Matrix.of fun p q ↦ (S_i p.1).repr (C_j q.1 q.2 * H p.1 q.1) p.2

/-- Unfolding characterization of `expParityCheckMat`. -/
lemma expParityCheckMat_def (C_j : ι → Module.Basis κ F L) (S_i : ρ → Module.Basis κ F L)
    (H : Matrix ρ ι L) :
    expParityCheckMat C_j S_i H =
      Matrix.of fun p q ↦ (S_i p.1).repr (C_j q.1 q.2 * H p.1 q.1) p.2 := by
  unfold expParityCheckMat; rfl

/-- Entrywise formula for `expParityCheckMat`. -/
@[simp, grind =]
lemma expParityCheckMat_apply (C_j : ι → Module.Basis κ F L) (S_i : ρ → Module.Basis κ F L)
    (H : Matrix ρ ι L) (p : ρ × κ) (q : ι × κ) :
    expParityCheckMat C_j S_i H p q = (S_i p.1).repr (C_j q.1 q.2 * H p.1 q.1) p.2 := by
  unfold expParityCheckMat; rfl

/-- When all codeword coordinates use the same basis `B`, `expParityCheckMat` coincides with
`(expGenMat B S_i Hᵀ)ᵀ`. -/
theorem expParityCheckMat_const_eq_transpose_expGenMat (B : Module.Basis κ F L)
    (S_i : ρ → Module.Basis κ F L) (H : Matrix ρ ι L) :
    expParityCheckMat (fun _ ↦ B) S_i H = (expGenMat B S_i Hᵀ)ᵀ := by
  ext ⟨i, r⟩ ⟨j, t⟩; simp

/-- Expanding a word `y` in bases `C_j` and multiplying by `expParityCheckMat C_j S_i H`
computes the syndrome `H *ᵥ y` expanded in bases `S_i`. -/
theorem mulVec_expParityCheckMat_expBases [Fintype ι] [Fintype κ]
    (C_j : ι → Module.Basis κ F L) (S_i : ρ → Module.Basis κ F L) (H : Matrix ρ ι L)
    (y : ι → L) :
    expParityCheckMat C_j S_i H *ᵥ expBases C_j y = expBases S_i (H *ᵥ y) := by
  ext ⟨i, r⟩
  simp only [Matrix.mulVec, dotProduct, expParityCheckMat_apply, expBases_apply,
    Fintype.sum_prod_type]
  have hsum : ∑ j, H i j * y j = ∑ j, (∑ t, (C_j j).repr (y j) t • C_j j t) * H i j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Module.Basis.sum_repr, mul_comm]
  rw [hsum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

/-- **Proposition `\ref{ExtGenMat}` (part 2, general bases)**: if `H` is a parity-check matrix for
`C`, then `expParityCheckMat C_j S_i H` is a parity-check matrix for `expandedCode C C_j`. -/
theorem isParityCheckMatrix_expParityCheckMat [Fintype ι] [Fintype κ]
    {C : LinearCode L ι} {H : Matrix ρ ι L} (C_j : ι → Module.Basis κ F L)
    (S_i : ρ → Module.Basis κ F L) (hH : C.IsParityCheckMatrix H) :
    (expandedCode C C_j).IsParityCheckMatrix (expParityCheckMat C_j S_i H) := by
  rw [LinearCode.isParityCheckMatrix_iff_mem]
  intro z
  obtain ⟨y, rfl⟩ := (expBases C_j).surjective z
  rw [expBases_mem_expandedCode_iff, LinearCode.isParityCheckMatrix_iff_mem.mp hH y,
    mulVec_expParityCheckMat_expBases, ← map_zero (expBases S_i),
    (expBases S_i).injective.eq_iff]

/-- **Proposition `\ref{ExtGenMat}` (part 2, single codeword basis `B`)**: if `H` is a parity-check
matrix for `C`, then `(expGenMat B S_i Hᵀ)ᵀ` is a parity-check matrix for
`expandedCode C (fun _ ↦ B)`. -/
theorem isParityCheckMatrix_expGenMat_transpose [Fintype ι] [Fintype κ]
    {C : LinearCode L ι} {H : Matrix ρ ι L} (B : Module.Basis κ F L)
    (S_i : ρ → Module.Basis κ F L) (hH : C.IsParityCheckMatrix H) :
    (expandedCode C (fun _ ↦ B)).IsParityCheckMatrix (expGenMat B S_i Hᵀ)ᵀ := by
  rw [← expParityCheckMat_const_eq_transpose_expGenMat]
  exact isParityCheckMatrix_expParityCheckMat (fun _ ↦ B) S_i hH

end ExpandedMatrices

/-! ### 4. Basis-Change Theorem -/

section BasisChange

variable {F L ι κ : Type*} [Field F] [Field L] [Algebra F L]

/-- The change-of-basis matrix from `B` to `D` acting on row coordinate vectors, with `(t, r)`
entry `D.repr (B t) r`. -/
noncomputable def changeOfBasisMatrix (B D : Module.Basis κ F L) : Matrix κ κ F :=
  Matrix.of fun t r ↦ D.repr (B t) r

/-- Unfolding characterization of `changeOfBasisMatrix`. -/
lemma changeOfBasisMatrix_def (B D : Module.Basis κ F L) :
    changeOfBasisMatrix B D = Matrix.of fun t r ↦ D.repr (B t) r := by
  unfold changeOfBasisMatrix; rfl

/-- Entrywise formula for `changeOfBasisMatrix`. -/
@[simp, grind =]
lemma changeOfBasisMatrix_apply (B D : Module.Basis κ F L) (t r : κ) :
    changeOfBasisMatrix B D t r = D.repr (B t) r := by
  unfold changeOfBasisMatrix; rfl

/-- `changeOfBasisMatrix B D` is the transpose of Mathlib's `D.toMatrix B`. -/
lemma changeOfBasisMatrix_eq_toMatrix_transpose (B D : Module.Basis κ F L) :
    changeOfBasisMatrix B D = (D.toMatrix B)ᵀ := by
  ext t r; simp [Module.Basis.toMatrix_apply]

/-- Composition law for `changeOfBasisMatrix`. -/
@[simp]
lemma changeOfBasisMatrix_mul [Fintype κ] (B D E : Module.Basis κ F L) :
    changeOfBasisMatrix B D * changeOfBasisMatrix D E = changeOfBasisMatrix B E := by
  ext t s
  calc (changeOfBasisMatrix B D * changeOfBasisMatrix D E) t s
      = ∑ r, D.repr (B t) r * E.repr (D r) s := rfl
    _ = E.repr (∑ r, D.repr (B t) r • D r) s := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    _ = changeOfBasisMatrix B E t s := by rw [D.sum_repr]; rfl

/-- The change-of-basis matrix from `B` to itself is the identity matrix. -/
@[simp]
lemma changeOfBasisMatrix_self [DecidableEq κ] (B : Module.Basis κ F L) :
    changeOfBasisMatrix B B = 1 := by
  ext t r; simp [Matrix.one_apply, Finsupp.single_apply]

/-- `changeOfBasisMatrix B D` is invertible with inverse `changeOfBasisMatrix D B`. -/
theorem isUnit_changeOfBasisMatrix [Fintype κ] [DecidableEq κ] (B D : Module.Basis κ F L) :
    IsUnit (changeOfBasisMatrix B D) :=
  isUnit_iff_exists_inv.mpr ⟨changeOfBasisMatrix D B, by simp⟩

/-- The inverse of `changeOfBasisMatrix B D` is `changeOfBasisMatrix D B`. -/
@[simp]
theorem inv_changeOfBasisMatrix [Fintype κ] [DecidableEq κ] (B D : Module.Basis κ F L) :
    (changeOfBasisMatrix B D)⁻¹ = changeOfBasisMatrix D B :=
  Matrix.inv_eq_right_inv (by simp)

/-- Coordinate vectors transform via right multiplication by `changeOfBasisMatrix B D`. -/
theorem phiBasis_eq_vecMul_changeOfBasisMatrix [Fintype κ] (B D : Module.Basis κ F L) (x : L) :
    phiBasis D x = phiBasis B x ᵥ* changeOfBasisMatrix B D := by
  ext r
  calc phiBasis D x r = D.repr x r := rfl
    _ = D.repr (∑ t, B.repr x t • B t) r := by rw [B.sum_repr]
    _ = ∑ t, B.repr x t * D.repr (B t) r := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    _ = (phiBasis B x ᵥ* changeOfBasisMatrix B D) r := rfl

/-- Expressing the basis `D` in terms of `B` via the inverse change-of-basis matrix (`Q D = B`). -/
theorem basis_eq_sum_inv_changeOfBasisMatrix [Fintype κ] [DecidableEq κ]
    (B D : Module.Basis κ F L) (r : κ) :
    D r = ∑ t, (changeOfBasisMatrix B D)⁻¹ r t • B t := by
  simp [inv_changeOfBasisMatrix, B.sum_repr (D r)]

/-- Given a basis `B` and an invertible matrix `Q`, construct the basis `Q⁻¹ B` whose `r`-th
element is `∑ t, Q⁻¹ r t • B t` and whose change-of-basis matrix from `B` is `Q`. -/
noncomputable def basisOfChangeMatrix [Fintype κ] [DecidableEq κ] (B : Module.Basis κ F L)
    {Q : Matrix κ κ F} (hQ : IsUnit Q) : Module.Basis κ F L :=
  Module.Basis.ofEquivFun
    (B.equivFun.trans
      (Matrix.toLinearEquivRight'OfInv
        (Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ))
        (Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ))))

/-- Explicit formula for the `r`-th element of `basisOfChangeMatrix B hQ`. -/
@[simp]
theorem basisOfChangeMatrix_apply [Fintype κ] [DecidableEq κ] (B : Module.Basis κ F L)
    {Q : Matrix κ κ F} (hQ : IsUnit Q) (r : κ) :
    basisOfChangeMatrix B hQ r = ∑ t, Q⁻¹ r t • B t := by
  let hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  let e : (κ → F) ≃ₗ[F] (κ → F) :=
    Matrix.toLinearEquivRight'OfInv (Matrix.nonsing_inv_mul Q hdet) (Matrix.mul_nonsing_inv Q hdet)
  have hfun : (basisOfChangeMatrix B hQ).equivFun = B.equivFun.trans e :=
    Module.Basis.equivFun_ofEquivFun (B.equivFun.trans e)
  have hrepr : (B.equivFun.trans e) (basisOfChangeMatrix B hQ r) = Pi.single r (1 : F) := by
    rw [← hfun]; ext s; rw [Module.Basis.equivFun_self]; simp [Pi.single_apply, eq_comm]
  have he := congrArg (fun v ↦ B.equivFun.symm (e.symm v)) hrepr
  have hsymm : e.symm (Pi.single r (1 : F)) = Q⁻¹ r := by
    ext t; simp [e, Matrix.vecMul, dotProduct, Pi.single_apply]
  simpa [LinearEquiv.trans_apply, B.equivFun_symm_apply, hsymm] using he

/-- The change-of-basis matrix from `B` to `basisOfChangeMatrix B hQ` is `Q`. -/
@[simp]
theorem changeOfBasisMatrix_basisOfChangeMatrix [Fintype κ] [DecidableEq κ]
    (B : Module.Basis κ F L) {Q : Matrix κ κ F} (hQ : IsUnit Q) :
    changeOfBasisMatrix B (basisOfChangeMatrix B hQ) = Q := by
  let hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  let e : (κ → F) ≃ₗ[F] (κ → F) :=
    Matrix.toLinearEquivRight'OfInv (Matrix.nonsing_inv_mul Q hdet) (Matrix.mul_nonsing_inv Q hdet)
  ext t r
  rw [changeOfBasisMatrix_apply]
  change (basisOfChangeMatrix B hQ).equivFun (B t) r = Q t r
  rw [show (basisOfChangeMatrix B hQ).equivFun = B.equivFun.trans e from
    Module.Basis.equivFun_ofEquivFun _, LinearEquiv.trans_apply]
  simp [e, Matrix.vecMul, dotProduct, B.equivFun_apply, Finsupp.single_apply]

/-- Block-diagonal matrix on `ι × κ` built from a family of `κ × κ` matrices
`Q : ι → Matrix κ κ F`. -/
def blockDiagMatrix [DecidableEq ι] (Q : ι → Matrix κ κ F) :
    Matrix (ι × κ) (ι × κ) F :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Q p.1 p.2 q.2 else 0

/-- Unfolding characterization of `blockDiagMatrix`. -/
lemma blockDiagMatrix_def [DecidableEq ι] (Q : ι → Matrix κ κ F) :
    blockDiagMatrix Q = Matrix.of fun p q ↦ if p.1 = q.1 then Q p.1 p.2 q.2 else 0 := by
  unfold blockDiagMatrix; rfl

/-- Entrywise formula for `blockDiagMatrix`. -/
@[simp, grind =]
lemma blockDiagMatrix_apply [DecidableEq ι] (Q : ι → Matrix κ κ F) (p q : ι × κ) :
    blockDiagMatrix Q p q = if p.1 = q.1 then Q p.1 p.2 q.2 else 0 := by
  unfold blockDiagMatrix; rfl

/-- Transpose of a block-diagonal matrix. -/
@[simp]
theorem blockDiagMatrix_transpose [DecidableEq ι] (Q : ι → Matrix κ κ F) :
    (blockDiagMatrix Q)ᵀ = blockDiagMatrix fun j ↦ (Q j)ᵀ := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.transpose_apply, blockDiagMatrix_apply, eq_comm]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Multiplication of two block-diagonal matrices is blockwise. -/
@[simp]
theorem blockDiagMatrix_mul [DecidableEq ι] [Fintype ι] [Fintype κ]
    (P Q : ι → Matrix κ κ F) :
    blockDiagMatrix P * blockDiagMatrix Q = blockDiagMatrix fun j ↦ P j * Q j := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, blockDiagMatrix_apply, Fintype.sum_prod_type]
  by_cases h : i = j
  · subst h; simp [Finset.sum_ite_eq']
  · simp [h, Finset.sum_eq_zero]

/-- The block-diagonal matrix of identity blocks is the identity matrix. -/
@[simp]
theorem blockDiagMatrix_one [DecidableEq ι] [DecidableEq κ] :
    blockDiagMatrix (fun _ : ι ↦ (1 : Matrix κ κ F)) = 1 := by
  ext ⟨i, r⟩ ⟨j, c⟩
  by_cases h1 : i = j <;> by_cases h2 : r = c <;>
    simp [Matrix.one_apply, Prod.ext_iff, h1, h2]

/-- A block-diagonal matrix of invertible blocks is invertible. -/
theorem isUnit_blockDiagMatrix [DecidableEq ι] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Q : ι → Matrix κ κ F} (hQ : ∀ j, IsUnit (Q j)) :
    IsUnit (blockDiagMatrix Q) := by
  choose Qinv hinv using fun j ↦ isUnit_iff_exists_inv.mp (hQ j)
  refine isUnit_iff_exists_inv.mpr ⟨blockDiagMatrix Qinv, ?_⟩
  rw [blockDiagMatrix_mul]; simp [funext hinv]

/-- Inverse of a block-diagonal matrix of invertible blocks. -/
@[simp]
theorem inv_blockDiagMatrix [DecidableEq ι] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Q : ι → Matrix κ κ F} (hQ : ∀ j, IsUnit (Q j)) :
    (blockDiagMatrix Q)⁻¹ = blockDiagMatrix fun j ↦ (Q j)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [blockDiagMatrix_mul]
  have hmul : (fun j ↦ Q j * (Q j)⁻¹) = fun _ ↦ 1 := funext fun j ↦
    Matrix.mul_nonsing_inv (Q j) ((Matrix.isUnit_iff_isUnit_det _).mp (hQ j))
  rw [hmul, blockDiagMatrix_one]

/-- Blockwise formula for right multiplication by `blockDiagMatrix Q`. -/
lemma vecMul_blockDiagMatrix [DecidableEq ι] [Fintype ι] [Fintype κ]
    (v : ι × κ → F) (Q : ι → Matrix κ κ F) (j : ι) (r : κ) :
    (v ᵥ* blockDiagMatrix Q) (j, r) = ∑ t, v (j, t) * Q j t r := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]

/-- Expanding a word `c` in bases `B_j` equals its expansion in `B` multiplied on the right by
the block-diagonal change-of-basis matrix. -/
theorem expBases_eq_vecMul_blockDiag [DecidableEq ι] [Fintype ι] [Fintype κ]
    (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L) (c : ι → L) :
    expBases B_j c =
      expBases (fun _ ↦ B) c ᵥ* blockDiagMatrix fun j ↦ changeOfBasisMatrix B (B_j j) := by
  ext ⟨j, r⟩
  calc expBases B_j c (j, r) = (B_j j).repr (c j) r := expBases_apply B_j c (j, r)
    _ = (B_j j).repr (∑ t, B.repr (c j) t • B t) r := by rw [B.sum_repr]
    _ = ∑ t, B.repr (c j) t * changeOfBasisMatrix B (B_j j) t r := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, changeOfBasisMatrix_apply]
    _ = (expBases (fun _ ↦ B) c ᵥ*
          blockDiagMatrix fun j ↦ changeOfBasisMatrix B (B_j j)) (j, r) := by
      rw [vecMul_blockDiagMatrix]; rfl

/-- **Theorem `\ref{theo34}` (part 1, basis-family form)**: the expanded code with respect to
`B_j` is the image of the single-basis expanded code under right multiplication by
`blockDiagMatrix (fun j ↦ changeOfBasisMatrix B (B_j j))`. -/
theorem expandedCode_eq_map_blockDiag [DecidableEq ι] [Fintype ι] [Fintype κ]
    (C : LinearCode L ι) (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L) :
    expandedCode C B_j =
      (expandedCode C (fun _ ↦ B)).map
        (Matrix.vecMulLinear (blockDiagMatrix fun j ↦ changeOfBasisMatrix B (B_j j))) := by
  ext y
  simp only [mem_expandedCode_iff, Submodule.mem_map, Matrix.vecMulLinear_apply]
  constructor
  · intro hy
    refine ⟨expBases (fun _ ↦ B) ((expBases B_j).symm y), by simpa, ?_⟩
    rw [← expBases_eq_vecMul_blockDiag, LinearEquiv.apply_symm_apply]
  · rintro ⟨v, hv, rfl⟩
    rw [← LinearEquiv.apply_symm_apply (expBases (fun _ ↦ B)) v,
      ← expBases_eq_vecMul_blockDiag, LinearEquiv.symm_apply_apply]
    exact hv

/-- **Theorem `\ref{theo34}` (part 1, `GL_m(F)`-parameterized form)**: for any family of invertible
matrices `Q : ι → Matrix κ κ F` with `B_j = fun j ↦ basisOfChangeMatrix B (hQ j)`,
`expandedCode C B_j = (expandedCode C (fun _ ↦ B)).map (vecMulLinear (blockDiagMatrix Q))`. -/
theorem expandedCode_basisOfChangeMatrix_eq_map_blockDiag [DecidableEq ι] [Fintype ι]
    [Fintype κ] [DecidableEq κ] (C : LinearCode L ι) (B : Module.Basis κ F L)
    {Q : ι → Matrix κ κ F} (hQ : ∀ j, IsUnit (Q j)) :
    expandedCode C (fun j ↦ basisOfChangeMatrix B (hQ j)) =
      (expandedCode C (fun _ ↦ B)).map (Matrix.vecMulLinear (blockDiagMatrix Q)) := by
  simpa only [changeOfBasisMatrix_basisOfChangeMatrix] using
    expandedCode_eq_map_blockDiag C B (fun j ↦ basisOfChangeMatrix B (hQ j))

/-- **Theorem `\ref{theo34}` (part 2, basis-family form)**: `expGenMat B B_j G` equals
`expGenMat B (fun _ ↦ B) G` multiplied on the right by the block-diagonal change-of-basis matrix. -/
theorem expGenMat_eq_mul_blockDiag {ρ : Type*} [DecidableEq ι] [Fintype ι] [Fintype κ]
    (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L) (G : Matrix ρ ι L) :
    expGenMat B B_j G =
      expGenMat B (fun _ ↦ B) G * blockDiagMatrix fun j ↦ changeOfBasisMatrix B (B_j j) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  calc expGenMat B B_j G (i, r) (j, s)
      = (B_j j).repr (B r * G i j) s := rfl
    _ = (B_j j).repr (∑ t, B.repr (B r * G i j) t • B t) s := by rw [B.sum_repr]
    _ = ∑ t, B.repr (B r * G i j) t * (B_j j).repr (B t) s := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    _ = (expGenMat B (fun _ ↦ B) G *
          blockDiagMatrix fun j ↦ changeOfBasisMatrix B (B_j j)) (i, r) (j, s) := by
      simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- **Theorem `\ref{theo34}` (part 2, `GL_m(F)`-parameterized form)**. -/
theorem expGenMat_basisOfChangeMatrix_eq_mul_blockDiag {ρ : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype κ] [DecidableEq κ] (B : Module.Basis κ F L) {Q : ι → Matrix κ κ F}
    (hQ : ∀ j, IsUnit (Q j)) (G : Matrix ρ ι L) :
    expGenMat B (fun j ↦ basisOfChangeMatrix B (hQ j)) G =
      expGenMat B (fun _ ↦ B) G * blockDiagMatrix Q := by
  simpa only [changeOfBasisMatrix_basisOfChangeMatrix] using
    expGenMat_eq_mul_blockDiag B (fun j ↦ basisOfChangeMatrix B (hQ j)) G

/-- **Theorem `\ref{theo34}` (part 3, basis-family form)**: `expParityCheckMat B_j (fun _ ↦ B) H`
equals `expParityCheckMat (fun _ ↦ B) (fun _ ↦ B) H` multiplied on the right by the block-diagonal
matrix with blocks `(changeOfBasisMatrix B (B_j j))⁻¹ᵀ`. -/
theorem expParityCheckMat_eq_mul_blockDiag {ρ : Type*} [DecidableEq ι] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L) (H : Matrix ρ ι L) :
    expParityCheckMat B_j (fun _ ↦ B) H =
      expParityCheckMat (fun _ ↦ B) (fun _ ↦ B) H *
        blockDiagMatrix fun j ↦ (changeOfBasisMatrix B (B_j j))⁻¹ᵀ := by
  ext ⟨i, p⟩ ⟨j, r⟩
  calc expParityCheckMat B_j (fun _ ↦ B) H (i, p) (j, r)
      = B.repr (B_j j r * H i j) p := rfl
    _ = B.repr ((∑ t, B.repr (B_j j r) t • B t) * H i j) p := by rw [B.sum_repr]
    _ = ∑ t, B.repr (B t * H i j) p * B.repr (B_j j r) t := by
      simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul,
        Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    _ = (expParityCheckMat (fun _ ↦ B) (fun _ ↦ B) H *
          blockDiagMatrix fun j ↦ (changeOfBasisMatrix B (B_j j))⁻¹ᵀ) (i, p) (j, r) := by
      simp [Matrix.mul_apply, Fintype.sum_prod_type, inv_changeOfBasisMatrix]

/-- **Theorem `\ref{theo34}` (part 3, `GL_m(F)`-parameterized form)**. -/
theorem expParityCheckMat_basisOfChangeMatrix_eq_mul_blockDiag {ρ : Type*} [DecidableEq ι]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (B : Module.Basis κ F L) {Q : ι → Matrix κ κ F}
    (hQ : ∀ j, IsUnit (Q j)) (H : Matrix ρ ι L) :
    expParityCheckMat (fun j ↦ basisOfChangeMatrix B (hQ j)) (fun _ ↦ B) H =
      expParityCheckMat (fun _ ↦ B) (fun _ ↦ B) H *
        blockDiagMatrix fun j ↦ (Q j)⁻¹ᵀ := by
  simpa only [changeOfBasisMatrix_basisOfChangeMatrix] using
    expParityCheckMat_eq_mul_blockDiag B (fun j ↦ basisOfChangeMatrix B (hQ j)) H

/-- **General parity-check basis-change theorem (for Algorithm 1 Step 6)**: if `H_B` is *any*
parity-check matrix of `expandedCode C (fun _ ↦ B)`, then
`H_B * blockDiagMatrix (fun j ↦ (changeOfBasisMatrix B (B_j j))⁻¹ᵀ)` is a parity-check matrix
of `expandedCode C B_j`. -/
theorem isParityCheckMatrix_mul_blockDiag_invTranspose {ρ : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {C : LinearCode L ι} {H_B : Matrix ρ (ι × κ) F}
    (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L)
    (hH : (expandedCode C (fun _ ↦ B)).IsParityCheckMatrix H_B) :
    (expandedCode C B_j).IsParityCheckMatrix
      (H_B * blockDiagMatrix fun j ↦ (changeOfBasisMatrix B (B_j j))⁻¹ᵀ) := by
  let P : Matrix (ι × κ) (ι × κ) F :=
    blockDiagMatrix fun j ↦ changeOfBasisMatrix B (B_j j)
  let Pinv : Matrix (ι × κ) (ι × κ) F :=
    blockDiagMatrix fun j ↦ (changeOfBasisMatrix B (B_j j))⁻¹
  have hP_mul : P * Pinv = 1 := by
    simp [P, Pinv]
  have hPinv_mul : Pinv * P = 1 := by
    simp [P, Pinv]
  rw [LinearCode.isParityCheckMatrix_iff_mem] at hH ⊢
  intro y
  have hy_eq :
      (H_B * blockDiagMatrix fun j ↦ (changeOfBasisMatrix B (B_j j))⁻¹ᵀ) *ᵥ y =
        H_B *ᵥ (y ᵥ* Pinv) := by
    rw [← Matrix.mulVec_mulVec]
    congr 1
    rw [← blockDiagMatrix_transpose, Matrix.mulVec_transpose]
  rw [hy_eq, ← hH (y ᵥ* Pinv), expandedCode_eq_map_blockDiag C B B_j, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    change v ᵥ* P ᵥ* Pinv ∈ _
    rw [Matrix.vecMul_vecMul, hP_mul, Matrix.vecMul_one]
    exact hv
  · intro hv
    refine ⟨y ᵥ* Pinv, hv, ?_⟩
    change y ᵥ* Pinv ᵥ* P = y
    rw [Matrix.vecMul_vecMul, hPinv_mul, Matrix.vecMul_one]

/-- Explicit bijection between `Fin m`-indexed `F`-bases of `L` and `GL_m(F)` relative to a
reference basis `B₀ : Module.Basis (Fin m) F L`. -/
noncomputable def basisEquivGL {m : ℕ} (B₀ : Module.Basis (Fin m) F L) :
    Module.Basis (Fin m) F L ≃ Matrix.GeneralLinearGroup (Fin m) F where
  toFun D :=
    { val := changeOfBasisMatrix B₀ D
      inv := changeOfBasisMatrix D B₀
      val_inv := changeOfBasisMatrix_mul B₀ D B₀ |>.trans (changeOfBasisMatrix_self B₀)
      inv_val := changeOfBasisMatrix_mul D B₀ D |>.trans (changeOfBasisMatrix_self D) }
  invFun Q := basisOfChangeMatrix B₀ Q.isUnit
  left_inv D := by
    ext r
    rw [basisOfChangeMatrix_apply, ← basis_eq_sum_inv_changeOfBasisMatrix]
  right_inv Q := by
    ext t r
    exact congr_fun (congr_fun (changeOfBasisMatrix_basisOfChangeMatrix B₀ Q.isUnit) t) r

/-- The underlying matrix of `basisEquivGL B₀ D` is `changeOfBasisMatrix B₀ D`. -/
@[simp]
lemma coe_basisEquivGL_apply {m : ℕ} (B₀ D : Module.Basis (Fin m) F L) :
    (basisEquivGL B₀ D : Matrix (Fin m) (Fin m) F) = changeOfBasisMatrix B₀ D := by
  unfold basisEquivGL; rfl

/-- Inverse application of `basisEquivGL B₀` is `basisOfChangeMatrix B₀ Q.isUnit`. -/
@[simp]
lemma basisEquivGL_symm_apply {m : ℕ} (B₀ : Module.Basis (Fin m) F L)
    (Q : Matrix.GeneralLinearGroup (Fin m) F) :
    (basisEquivGL B₀).symm Q = basisOfChangeMatrix B₀ Q.isUnit := by
  unfold basisEquivGL; rfl

end BasisChange

end Papers.arxiv_2301_12523
