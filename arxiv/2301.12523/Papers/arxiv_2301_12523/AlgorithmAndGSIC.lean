module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ousmane Ndiaye, Peter Arnaud Kidoudou, and Hervé Tale Kalachi, "Generalized Subspace Subcodes in
the Rank Metric", arXiv:2301.12523 (v2), https://arxiv.org/abs/2301.12523. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2301_12523.GabidulinCode
public import Papers.arxiv_2301_12523.ShortenedExpanded
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Expanded Gabidulin Generator Matrices, Algorithm 1, and GSIC Equivalence

This module formalizes the algorithmic and cryptographic results in Section 4.2 (lines 620–642)
and Section 6 (`\label{sec:application}`, lines 675–722) of Ndiaye--Kidoudou--Kalachi
(*Generalized Subspace Subcodes in the Rank Metric*, `arXiv:2301.12523v2`):

1. **Expanded generator matrix of Gabidulin codes (Section 4.2 Proposition, lines 621–623)**:
   - `expGenMat_gabidulinGenMat_block`: general `(i, j)` block
     `expGenMatBlock B (B_j j) (frobPow F i.val (g j))`.
   - `expGenMatBlock_mul_self` and `expGenMat_gabidulinGenMat_block_self`: when `B_j = B`,
     the `(i, j)` block equals `(expGenMatBlock B B (g j)) ^ (Nat.card F ^ i.val)`.
   - `expGenMat_gabidulinGenMat_block_factor`: for arbitrary coordinate bases `B_j`, the `(i, j)`
     block factors as `((expGenMatBlock B B (g j)) ^ (Nat.card F ^ i.val)) *
     changeOfBasisMatrix B (B_j j)`.
   - `isGeneratorMatrix_expGenMat_gabidulin`, `isGeneratorMatrix_blockPow_gabidulin_self`,
     and `isGeneratorMatrix_blockPow_mul_changeOfBasis_gabidulin`.
2. **Algorithm 1 (`\label{alg:cap}`, lines 625–641)**:
   - `alg1ParityCheckMat`: computes $M_U = \mathrm{Punct}_{I_U}(\hat{H}_B \cdot
     \mathrm{Diag}((Q_1^{-1})^T, \dots, (Q_n^{-1})^T))$ from any parity-check matrix `H_hat_B`
     of `expandedCode C (fun _ ↦ B)`.
   - `isParityCheckMatrix_alg1ParityCheckMat_of_isParityCheckMatrix` and
     `isParityCheckMatrix_alg1ParityCheckMat`: proves $M_U$ is a parity-check matrix of $S_U(C)$.
   - `exists_alg1GeneratorMatrix`, `exists_alg1GeneratorMatrix_of_subspaces`,
     `exists_alg1GeneratorMatrix_from_genMat`, and `exists_alg1GeneratorMatrix_witness`:
     end-to-end correctness of Algorithm 1 from arbitrary subspace bases `D_1, ..., D_n` and an
     input generator matrix `G` through basis completion (Step 2), expanded generator/parity-check
     matrices (Steps 4–5), block-diagonal basis change and puncturing (Steps 6–7), to the output
     generator matrix `G_U` (Step 8), together with a concrete `[3, 2, 2]` joint witness over
     $\mathbb{F}_{16} / \mathbb{F}_2$.
3. **Cryptographic action, GSIC subcode equivalence, and basis-enumeration count
   (`\label{sec:application}`, Problem 1 `\label{prob1}`)**:
   - `matrixCodeAction`, `matrixCodeImage`, `mem_matrixCodeImage_iff`,
     `matrixCodeAction_const_apply`, `matrixCodeAction_eq_mul_basisCoordMatrix`, and
     `matrixCodeAction_const_eq_mul_basisCoordMatrix`.
   - `IsGSICSubcodeEquivalent`, `isGSICSubcodeEquivalent_iff`,
     `isGSICSubcodeEquivalent_const_iff`.
   - `natCard_pi_units_matrix_eq` and `natCard_pi_basis_eq`:
     $N_{q,m,n} = (\prod_{i=0}^{m-1}(q^m - q^i))^n =
     N_{q,m,1} \cdot (\prod_{i=0}^{m-1}(q^m - q^i))^{n-1}$.

## Main declarations

* `expGenMat_gabidulinGenMat_block`, `expGenMatBlock_mul_self`,
  `expGenMat_gabidulinGenMat_block_self`, `expGenMat_gabidulinGenMat_block_factor`,
  `isGeneratorMatrix_expGenMat_gabidulin`, `isGeneratorMatrix_blockPow_gabidulin_self`,
  `isGeneratorMatrix_blockPow_mul_changeOfBasis_gabidulin`
* `alg1ParityCheckMat`, `isParityCheckMatrix_alg1ParityCheckMat_of_isParityCheckMatrix`,
  `isParityCheckMatrix_alg1ParityCheckMat`, `exists_alg1GeneratorMatrix`,
  `exists_alg1GeneratorMatrix_of_subspaces`, `exists_alg1GeneratorMatrix_from_genMat`,
  `exists_alg1GeneratorMatrix_witness`
* `matrixCodeAction`, `matrixCodeImage`, `mem_matrixCodeImage_iff`,
  `matrixCodeAction_const_apply`, `matrixCodeAction_eq_mul_basisCoordMatrix`,
  `matrixCodeAction_const_eq_mul_basisCoordMatrix`, `IsGSICSubcodeEquivalent`,
  `isGSICSubcodeEquivalent_const_iff`, `isGSICSubcodeEquivalent_one_of_le`,
  `not_isGSICSubcodeEquivalent_top_bot`, `natCard_pi_units_matrix_eq`, `natCard_pi_basis_eq`

## Source correspondence

* `Geralized_suspace_subcode.tex` (`arXiv:2301.12523v2`),
  Section 4.2 (Proposition, line 621; Algorithm 1 `\label{alg:cap}`, lines 625–641) and
  Section 6 (`\label{sec:application}`, Problem 1 `\label{prob1}`, lines 675–722).

## Formalization notes

* In Section 4.2 (Proposition, lines 621–623), the paper writes the `(i, j)` block of the
  expanded generator matrix of $\mathrm{Gab}_k(\mathbf{g})$ with respect to arbitrary bases
  $(B_1, \dots, B_n)$ as $\mathbf{M}_{g_j}^{q^{i-1}}$. This matrix power formula holds when
  $B_j = B$ (`expGenMat_gabidulinGenMat_block_self`), whereas for general $B_j \ne B$ the true
  block is $\mathbf{M}_{B, B_j}(g_j^{[i-1]}) = \mathbf{M}_{B, B}(g_j)^{q^{i-1}} Q_j$
  (`expGenMat_gabidulinGenMat_block_factor`); a counterexample to the literal block-power matrix
  for $B_j \ne B$ is proved in `Papers/arxiv_2301_12523/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2301_12523

open scoped Matrix
open TauCeti

/-! ### 1. Expanded Generator Matrix of Gabidulin Codes and Algorithm 1 -/

section GabidulinAlgorithm1

variable {F L ι κ : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- **Section 4.2 Proposition (general block form)**: each `(i, j)` block of the expanded generator
matrix `expGenMat B B_j (gabidulinGenMat F g k)` is
`expGenMatBlock B (B_j j) (frobPow F i.val (g j))`. -/
theorem expGenMat_gabidulinGenMat_block {n : ℕ} (B : Module.Basis κ F L)
    (B_j : Fin n → Module.Basis κ F L) (g : Fin n → L) (k : ℕ) (i : Fin k) (j : Fin n)
    (r c : κ) :
    expGenMat B B_j (gabidulinGenMat F g k) (i, r) (j, c) =
      expGenMatBlock B (B_j j) (frobPow F i.val (g j)) r c := by
  rw [expGenMat_block, gabidulinGenMat_apply_eq_frobPow]

omit [Fintype F] in
/-- When source and target bases coincide (`D = B`), `expGenMatBlock B B` is multiplicative. -/
theorem expGenMatBlock_mul_self [Fintype κ] (B : Module.Basis κ F L) (x y : L) :
    expGenMatBlock B B (x * y) = expGenMatBlock B B x * expGenMatBlock B B y := by
  ext r c
  calc expGenMatBlock B B (x * y) r c
      = B.repr ((B r * x) * y) c := by rw [expGenMatBlock_apply, mul_assoc]
    _ = B.repr ((∑ t, B.repr (B r * x) t • B t) * y) c := by rw [B.sum_repr]
    _ = ∑ t, B.repr (B r * x) t * B.repr (B t * y) c := by
          simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul,
            Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    _ = (expGenMatBlock B B x * expGenMatBlock B B y) r c := by
          simp [Matrix.mul_apply, expGenMatBlock_apply]

omit [Fintype F] in
/-- General basis factorization of `expGenMatBlock B D x`:
`expGenMatBlock B D x = expGenMatBlock B B x * changeOfBasisMatrix B D`. -/
theorem expGenMatBlock_eq_mul_changeOfBasisMatrix [Fintype κ]
    (B D : Module.Basis κ F L) (x : L) :
    expGenMatBlock B D x = expGenMatBlock B B x * changeOfBasisMatrix B D := by
  ext r c
  calc expGenMatBlock B D x r c
      = D.repr (B r * x) c := expGenMatBlock_apply B D x r c
    _ = D.repr (∑ t, B.repr (B r * x) t • B t) c := by rw [B.sum_repr]
    _ = ∑ t, B.repr (B r * x) t * D.repr (B t) c := by
          simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
            Finsupp.smul_apply, smul_eq_mul]
    _ = (expGenMatBlock B B x * changeOfBasisMatrix B D) r c := by
          simp [Matrix.mul_apply, expGenMatBlock_apply, changeOfBasisMatrix_apply]

/-- When all coordinate bases equal `B`, the `(i, j)` block of `expGenMat` for `gabidulinGenMat`
is `(expGenMatBlock B B (g j)) ^ (Nat.card F ^ i.val)`. -/
theorem expGenMat_gabidulinGenMat_block_self [Fintype κ] [DecidableEq κ] {n : ℕ}
    (B : Module.Basis κ F L) (g : Fin n → L) (k : ℕ) (i : Fin k) (j : Fin n) (r c : κ) :
    expGenMat B (fun _ ↦ B) (gabidulinGenMat F g k) (i, r) (j, c) =
      ((expGenMatBlock B B (g j)) ^ (Nat.card F ^ i.val)) r c := by
  rw [expGenMat_gabidulinGenMat_block, frobPow_eq_pow]
  suffices hpow : ∀ m : ℕ, expGenMatBlock B B (g j ^ m) = (expGenMatBlock B B (g j)) ^ m by
    rw [hpow]
  intro m
  induction m with
  | zero =>
      ext a b
      simp [expGenMatBlock_apply, Matrix.one_apply, Finsupp.single_apply]
  | succ m ih =>
      rw [pow_succ, pow_succ, expGenMatBlock_mul_self, ih]

/-- **Repaired Section 4.2 Proposition (general basis factorization)**: for arbitrary coordinate
bases `B_j`, the `(i, j)` block of `expGenMat B B_j (gabidulinGenMat F g k)` equals
`((expGenMatBlock B B (g j)) ^ (Nat.card F ^ i.val)) * changeOfBasisMatrix B (B_j j)`. -/
theorem expGenMat_gabidulinGenMat_block_factor [Fintype κ] [DecidableEq κ] {n : ℕ}
    (B : Module.Basis κ F L) (B_j : Fin n → Module.Basis κ F L)
    (g : Fin n → L) (k : ℕ) (i : Fin k) (j : Fin n) (r c : κ) :
    expGenMat B B_j (gabidulinGenMat F g k) (i, r) (j, c) =
      (((expGenMatBlock B B (g j)) ^ (Nat.card F ^ i.val)) *
        changeOfBasisMatrix B (B_j j)) r c := by
  rw [expGenMat_gabidulinGenMat_block, expGenMatBlock_eq_mul_changeOfBasisMatrix]
  have hself : expGenMatBlock B B (frobPow F i.val (g j)) =
      (expGenMatBlock B B (g j)) ^ (Nat.card F ^ i.val) := by
    ext a b
    have h := expGenMat_gabidulinGenMat_block_self B g k i j a b
    rw [expGenMat_gabidulinGenMat_block] at h
    exact h
  rw [hself]

/-- `expGenMat B B_j (gabidulinGenMat F g k)` is a generator matrix of the expanded Gabidulin code
`expandedCode (gabidulinCode F g k) B_j`. -/
theorem isGeneratorMatrix_expGenMat_gabidulin [Fintype κ] {n : ℕ} (B : Module.Basis κ F L)
    (B_j : Fin n → Module.Basis κ F L) (g : Fin n → L) (k : ℕ) :
    (expandedCode (gabidulinCode F g k) B_j).IsGeneratorMatrix
      (expGenMat B B_j (gabidulinGenMat F g k)) :=
  isGeneratorMatrix_expGenMat B B_j (isGeneratorMatrix_gabidulinGenMat F g k)

/-- **Section 4.2 Proposition (single-basis block-power generator matrix)**: when all coordinate
bases equal `B`, the expanded Gabidulin code `expandedCode (gabidulinCode F g k) (fun _ ↦ B)`
is generated by the block matrix whose `(i, j)` block is
`(expGenMatBlock B B (g j)) ^ (Nat.card F ^ i.val)`. -/
theorem isGeneratorMatrix_blockPow_gabidulin_self [Fintype κ] [DecidableEq κ] {n : ℕ}
    (B : Module.Basis κ F L) (g : Fin n → L) (k : ℕ) :
    (expandedCode (gabidulinCode F g k) (fun _ ↦ B)).IsGeneratorMatrix
      (Matrix.of fun (ir : Fin k × κ) (jc : Fin n × κ) ↦
        ((expGenMatBlock B B (g jc.1)) ^ (Nat.card F ^ ir.1.val)) ir.2 jc.2) := by
  have hmat :
      (Matrix.of fun (ir : Fin k × κ) (jc : Fin n × κ) ↦
        ((expGenMatBlock B B (g jc.1)) ^ (Nat.card F ^ ir.1.val)) ir.2 jc.2) =
        expGenMat B (fun _ ↦ B) (gabidulinGenMat F g k) := by
    ext ⟨i, r⟩ ⟨j, c⟩
    exact (expGenMat_gabidulinGenMat_block_self B g k i j r c).symm
  rw [hmat]
  exact isGeneratorMatrix_expGenMat_gabidulin B (fun _ ↦ B) g k

/-- **Repaired Section 4.2 Proposition (general-basis block-power generator matrix)**: for
arbitrary coordinate bases `B_j`, the expanded Gabidulin code
`expandedCode (gabidulinCode F g k) B_j` is generated by the block matrix whose `(i, j)` block is
`((expGenMatBlock B B (g j)) ^ (Nat.card F ^ i.val)) * changeOfBasisMatrix B (B_j j)`. -/
theorem isGeneratorMatrix_blockPow_mul_changeOfBasis_gabidulin [Fintype κ] [DecidableEq κ] {n : ℕ}
    (B : Module.Basis κ F L) (B_j : Fin n → Module.Basis κ F L)
    (g : Fin n → L) (k : ℕ) :
    (expandedCode (gabidulinCode F g k) B_j).IsGeneratorMatrix
      (Matrix.of fun (ir : Fin k × κ) (jc : Fin n × κ) ↦
        (((expGenMatBlock B B (g jc.1)) ^ (Nat.card F ^ ir.1.val)) *
          changeOfBasisMatrix B (B_j jc.1)) ir.2 jc.2) := by
  have hmat :
      (Matrix.of fun (ir : Fin k × κ) (jc : Fin n × κ) ↦
        (((expGenMatBlock B B (g jc.1)) ^ (Nat.card F ^ ir.1.val)) *
          changeOfBasisMatrix B (B_j jc.1)) ir.2 jc.2) =
        expGenMat B B_j (gabidulinGenMat F g k) := by
    ext ⟨i, r⟩ ⟨j, c⟩
    exact (expGenMat_gabidulinGenMat_block_factor B B_j g k i j r c).symm
  rw [hmat]
  exact isGeneratorMatrix_expGenMat_gabidulin B B_j g k

omit [Fintype F] in
/-- **Algorithm 1 (`\label{alg:cap}`, Steps 6–7)**: parity-check matrix $M_U$ of the shortened
expanded code $S_U(C)$ obtained from any parity-check matrix `H_hat_B` of
`expandedCode C (fun _ ↦ B)`, block-diagonal inverse-transpose change-of-basis matrices
`Q_j = changeOfBasisMatrix B (B_j j)`, and column puncturing onto `U`. -/
noncomputable def alg1ParityCheckMat {ρ : Type*} [DecidableEq ι] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L)
    (H_hat_B : Matrix ρ (ι × κ) F) (U : Set (ι × κ)) :
    Matrix ρ U F :=
  (H_hat_B * blockDiagMatrix fun j ↦ (changeOfBasisMatrix B (B_j j))⁻¹ᵀ).submatrix
    id Subtype.val

omit [Fintype F] in
/-- **Algorithm 1 (`\label{alg:cap}`, Steps 5–7) general correctness**: for *any* parity-check
matrix `H_hat_B` of `expandedCode C (fun _ ↦ B)`, `alg1ParityCheckMat B B_j H_hat_B U` is a
parity-check matrix of `shortenExpanded C B_j U`. -/
theorem isParityCheckMatrix_alg1ParityCheckMat_of_isParityCheckMatrix {ρ : Type*}
    [DecidableEq ι] [Fintype ι] [Fintype κ] [DecidableEq κ] [Finite ρ]
    {C : LinearCode L ι} (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L)
    {H_hat_B : Matrix ρ (ι × κ) F}
    (hH : (expandedCode C (fun _ ↦ B)).IsParityCheckMatrix H_hat_B)
    (U : Set (ι × κ)) [Fintype U] :
    (shortenExpanded C B_j U).IsParityCheckMatrix (alg1ParityCheckMat B B_j H_hat_B U) := by
  exact isParityCheckMatrix_shortenExpanded
    (isParityCheckMatrix_mul_blockDiag_invTranspose B B_j hH)

omit [Fintype F] in
/-- **Algorithm 1 specialization to `expParityCheckMat`**: when `H` is a
parity-check matrix of `C`, `alg1ParityCheckMat` applied to
`expParityCheckMat (fun _ ↦ B) (fun _ ↦ B) H` is a parity-check matrix of
`shortenExpanded C B_j U`. -/
theorem isParityCheckMatrix_alg1ParityCheckMat {ρ : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype κ] [DecidableEq κ] [Finite ρ] {C : LinearCode L ι} {H : Matrix ρ ι L}
    (B : Module.Basis κ F L) (B_j : ι → Module.Basis κ F L)
    (hH : C.IsParityCheckMatrix H) (U : Set (ι × κ)) [Fintype U] :
    (shortenExpanded C B_j U).IsParityCheckMatrix
      (alg1ParityCheckMat B B_j (expParityCheckMat (fun _ ↦ B) (fun _ ↦ B) H) U) :=
  isParityCheckMatrix_alg1ParityCheckMat_of_isParityCheckMatrix B B_j
    (isParityCheckMatrix_expParityCheckMat (fun _ ↦ B) (fun _ ↦ B) hH) U

/-- **Algorithm 1 (`\label{alg:cap}`, Step 8)**: given completed bases `B_j`, the $q$-ary image of
`rgssCode (gabidulinCode F g k) V` in partial bases `{B_j i r | r.val < s i}` admits a generator
matrix `G_U` whose code equals `shortenExpanded (gabidulinCode F g k) B_j U` checked by
`alg1ParityCheckMat`. -/
theorem exists_alg1GeneratorMatrix {n m : ℕ}
    (B : Module.Basis (Fin m) F L) (B_j : Fin n → Module.Basis (Fin m) F L)
    {g : Fin n → L} (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (s : Fin n → ℕ) :
    let V : Fin n → Submodule F L := fun i ↦ Submodule.span F (B_j i '' {r : Fin m | r.val < s i})
    let U : Set (Fin n × Fin m) := {p : Fin n × Fin m | p.2.val < s p.1}
    ∃ (h : Fin n → L)
      (G_U : Matrix (Fin (Module.finrank F (rgssCode (gabidulinCode F g k) V))) U F),
      LinearIndependent F h ∧
      LinearCode.IsGeneratorMatrix
        ((rgssCode (gabidulinCode F g k) V).map
          ((LinearMap.funLeft F F (Subtype.val : U → Fin n × Fin m)).comp
            (expBases B_j).toLinearMap)) G_U ∧
      (shortenExpanded (gabidulinCode F g k) B_j U).IsParityCheckMatrix
        (alg1ParityCheckMat B B_j
          (expParityCheckMat (fun _ ↦ B) (fun _ ↦ B) (gabidulinGenMat F h (n - k))) U) := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis B
  obtain ⟨h, hh_li, _, hH⟩ := exists_gabidulin_parityCheckMat F hg hk1 hkn
  let V : Fin n → Submodule F L := fun i ↦ Submodule.span F (B_j i '' {r : Fin m | r.val < s i})
  let U : Set (Fin n × Fin m) := {p : Fin n × Fin m | p.2.val < s p.1}
  let C_img : LinearCode F U :=
    (rgssCode (gabidulinCode F g k) V).map
      ((LinearMap.funLeft F F (Subtype.val : U → Fin n × Fin m)).comp
        (expBases B_j).toLinearMap)
  have hC_eq : shortenExpanded (gabidulinCode F g k) B_j U = C_img :=
    shortenExpanded_eq_map_rgssCode (gabidulinCode F g k) B_j s
  have hdim_eq :
      Module.finrank F C_img = Module.finrank F (rgssCode (gabidulinCode F g k) V) := by
    rw [← hC_eq, (shortenExpandedEquivRgss (gabidulinCode F g k) B_j s).finrank_eq]
  let B_code : Module.Basis (Fin (Module.finrank F (rgssCode (gabidulinCode F g k) V))) F C_img :=
    (Module.finBasis F C_img).reindex (Fintype.equivFinOfCardEq (by simp [hdim_eq]))
  let G_U : Matrix (Fin (Module.finrank F (rgssCode (gabidulinCode F g k) V))) U F :=
    Matrix.of fun r u ↦ (B_code r).1 u
  refine ⟨h, G_U, hh_li, ?_, isParityCheckMatrix_alg1ParityCheckMat B B_j hH U⟩
  rw [LinearCode.isGeneratorMatrix_def]
  ext x
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    have hmem : (∑ r, a r • B_code r : C_img).1 ∈ C_img := (∑ r, a r • B_code r).2
    convert hmem using 1
    ext u
    simp [Matrix.vecMul, dotProduct, G_U, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · intro hx
    refine ⟨fun r ↦ B_code.repr ⟨x, hx⟩ r, funext fun u ↦ ?_⟩
    have hsum := B_code.sum_repr ⟨x, hx⟩
    have hu : (∑ i, B_code.repr ⟨x, hx⟩ i • B_code i : C_img).1 u = x u :=
      congrArg (fun z : C_img ↦ z.1 u) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hu
    simpa [Matrix.vecMul, dotProduct, G_U] using hu

/-- **Algorithm 1 (`\label{alg:cap}`, end-to-end Steps 1–8)**: starting from arbitrary subspaces
`V_j ≤ L` with bases `D_j : Module.Basis (Fin (s j)) F (V j)`, there exist completed bases
`B_j` extending `D_j`, a dual Gabidulin support `h`, and a generator matrix `G_U` of the $q$-ary
image of `rgssCode (gabidulinCode F g k) V` whose shortened expanded code is checked by
`alg1ParityCheckMat`. -/
theorem exists_alg1GeneratorMatrix_of_subspaces {n m : ℕ}
    (B : Module.Basis (Fin m) F L)
    {g : Fin n → L} (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (V : Fin n → Submodule F L) (s : Fin n → ℕ)
    (D : ∀ j : Fin n, Module.Basis (Fin (s j)) F (V j)) :
    let U : Set (Fin n × Fin m) := {p : Fin n × Fin m | p.2.val < s p.1}
    ∃ (B_j : Fin n → Module.Basis (Fin m) F L)
      (h : Fin n → L)
      (G_U : Matrix (Fin (Module.finrank F (rgssCode (gabidulinCode F g k) V))) U F),
      (∀ (j : Fin n) (i : Fin (s j)) (hi : i.val < m), B_j j ⟨i.val, hi⟩ = (D j i : L)) ∧
      (∀ j : Fin n, Submodule.span F (B_j j '' {r : Fin m | r.val < s j}) = V j) ∧
      LinearIndependent F h ∧
      LinearCode.IsGeneratorMatrix
        ((rgssCode (gabidulinCode F g k) V).map
          ((LinearMap.funLeft F F (Subtype.val : U → Fin n × Fin m)).comp
            (expBases B_j).toLinearMap)) G_U ∧
      (shortenExpanded (gabidulinCode F g k) B_j U).IsParityCheckMatrix
        (alg1ParityCheckMat B B_j
          (expParityCheckMat (fun _ ↦ B) (fun _ ↦ B) (gabidulinGenMat F h (n - k))) U) := by
  have : FiniteDimensional F L := Module.Finite.of_basis B
  have hm : Module.finrank F L = m := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis B
  have hex : ∀ j : Fin n, ∃ Bj : Module.Basis (Fin m) F L,
      (∀ (i : Fin (s j)) (hi : i.val < m), Bj ⟨i.val, hi⟩ = (D j i : L)) ∧
      Submodule.span F (Bj '' {r : Fin m | r.val < s j}) = V j :=
    fun j ↦ exists_basis_extending_basis hm (V j) (D j)
  choose B_j hprefix hspan using hex
  have hV_eq : (fun j : Fin n ↦ Submodule.span F (B_j j '' {r : Fin m | r.val < s j})) = V :=
    funext hspan
  obtain ⟨h, G_U, hh_li, hG_U, hM_U⟩ := exists_alg1GeneratorMatrix B B_j hg hk1 hkn s
  have hdim_eq :
      Module.finrank F (rgssCode (gabidulinCode F g k) V) =
        Module.finrank F
          (rgssCode (gabidulinCode F g k)
            fun j ↦ Submodule.span F (B_j j '' {r : Fin m | r.val < s j})) := by
    rw [hV_eq]
  let e : Fin (Module.finrank F (rgssCode (gabidulinCode F g k) V)) ≃
      Fin (Module.finrank F
        (rgssCode (gabidulinCode F g k)
          fun j ↦ Submodule.span F (B_j j '' {r : Fin m | r.val < s j}))) :=
    finCongr hdim_eq
  let G_U' : Matrix (Fin (Module.finrank F (rgssCode (gabidulinCode F g k) V)))
      {p : Fin n × Fin m | p.2.val < s p.1} F :=
    G_U.submatrix e id
  have hG_U' : LinearCode.IsGeneratorMatrix
      ((rgssCode (gabidulinCode F g k) V).map
        ((LinearMap.funLeft F F
          (Subtype.val : {p : Fin n × Fin m | p.2.val < s p.1} → Fin n × Fin m)).comp
          (expBases B_j).toLinearMap)) G_U' := by
    rw [LinearCode.isGeneratorMatrix_def]
    conv_rhs => rw [← hV_eq]
    rw [LinearCode.isGeneratorMatrix_def] at hG_U
    rw [← hG_U]
    ext x
    simp only [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e.symm, funext fun u ↦ ?_⟩
      simp only [Matrix.vecMul, dotProduct, G_U', Matrix.submatrix_apply, id_eq]
      exact (e.sum_comp fun r ↦ a (e.symm r) * G_U r u).symm.trans (by simp)
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e, funext fun u ↦ ?_⟩
      simp only [Matrix.vecMul, dotProduct, G_U', Matrix.submatrix_apply, id_eq]
      exact e.sum_comp fun r ↦ a r * G_U r u
  exact ⟨B_j, h, G_U', hprefix, hspan, hh_li, hG_U', hM_U⟩

/-- **Algorithm 1 (`\label{alg:cap}`, literal generator-matrix input, Steps 1–8)**: given any
generator matrix `G : Matrix (Fin k) (Fin n) L` of `gabidulinCode F g k` and bases
`D_j : Module.Basis (Fin (s j)) F (V j)` of $F$-subspaces `V_j ≤ L`, construct completed bases
`B_j` extending `D_j` (Step 2), the expanded generator matrix
`G_hat_B = expGenMat B (fun _ ↦ B) G` (Step 4), a full-row-rank parity-check matrix `H_hat_B`
of `G_hat_B.generatedBy` (Step 5), and a full-row-rank generator matrix `G_U` of the punctured
parity-check code `(alg1ParityCheckMat B B_j H_hat_B U).checkedBy` (Steps 6–8), proving equality
with both `shortenExpanded (gabidulinCode F g k) B_j U` and the $q$-ary image of
`rgssCode (gabidulinCode F g k) V`. -/
theorem exists_alg1GeneratorMatrix_from_genMat {n m k : ℕ}
    (B : Module.Basis (Fin m) F L)
    {g : Fin n → L} (G : Matrix (Fin k) (Fin n) L)
    (hG : (gabidulinCode F g k).IsGeneratorMatrix G)
    (V : Fin n → Submodule F L) (s : Fin n → ℕ)
    (D : ∀ j : Fin n, Module.Basis (Fin (s j)) F (V j)) :
    let U : Set (Fin n × Fin m) := {p : Fin n × Fin m | p.2.val < s p.1}
    ∃ (B_j : Fin n → Module.Basis (Fin m) F L)
      (G_hat_B : Matrix (Fin k × Fin m) (Fin n × Fin m) F)
      (H_hat_B : Matrix
        (Fin (Module.finrank F (expandedCode (gabidulinCode F g k) (fun _ ↦ B)).euclideanDual))
        (Fin n × Fin m) F)
      (G_U : Matrix (Fin (Module.finrank F (alg1ParityCheckMat B B_j H_hat_B U).checkedBy)) U F),
      (∀ (j : Fin n) (i : Fin (s j)) (hi : i.val < m), B_j j ⟨i.val, hi⟩ = (D j i : L)) ∧
      (∀ j : Fin n, Submodule.span F (B_j j '' {r : Fin m | r.val < s j}) = V j) ∧
      G_hat_B = expGenMat B (fun _ ↦ B) G ∧
      (expandedCode (gabidulinCode F g k) (fun _ ↦ B)).IsGeneratorMatrix G_hat_B ∧
      G_hat_B.generatedBy.IsParityCheckMatrix H_hat_B ∧
      LinearIndependent F H_hat_B.row ∧
      (expandedCode (gabidulinCode F g k) B_j).IsParityCheckMatrix
        (H_hat_B * blockDiagMatrix fun j ↦ (changeOfBasisMatrix B (B_j j))⁻¹ᵀ) ∧
      (shortenExpanded (gabidulinCode F g k) B_j U).IsParityCheckMatrix
        (alg1ParityCheckMat B B_j H_hat_B U) ∧
      (alg1ParityCheckMat B B_j H_hat_B U).checkedBy =
        shortenExpanded (gabidulinCode F g k) B_j U ∧
      shortenExpanded (gabidulinCode F g k) B_j U =
        (rgssCode (gabidulinCode F g k) V).map
          ((LinearMap.funLeft F F (Subtype.val : U → Fin n × Fin m)).comp
            (expBases B_j).toLinearMap) ∧
      (alg1ParityCheckMat B B_j H_hat_B U).checkedBy.IsGeneratorMatrix G_U ∧
      LinearCode.IsGeneratorMatrix
        ((rgssCode (gabidulinCode F g k) V).map
          ((LinearMap.funLeft F F (Subtype.val : U → Fin n × Fin m)).comp
            (expBases B_j).toLinearMap)) G_U ∧
      LinearIndependent F G_U.row := by
  have : FiniteDimensional F L := Module.Finite.of_basis B
  have hm : Module.finrank F L = m := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis B
  have hex : ∀ j : Fin n, ∃ Bj : Module.Basis (Fin m) F L,
      (∀ (i : Fin (s j)) (hi : i.val < m), Bj ⟨i.val, hi⟩ = (D j i : L)) ∧
      Submodule.span F (Bj '' {r : Fin m | r.val < s j}) = V j :=
    fun j ↦ exists_basis_extending_basis hm (V j) (D j)
  choose B_j hprefix hspan using hex
  let G_hat_B : Matrix (Fin k × Fin m) (Fin n × Fin m) F := expGenMat B (fun _ ↦ B) G
  have hG_hat_B : (expandedCode (gabidulinCode F g k) (fun _ ↦ B)).IsGeneratorMatrix G_hat_B :=
    isGeneratorMatrix_expGenMat B (fun _ ↦ B) hG
  have hG_gen_eq : G_hat_B.generatedBy = expandedCode (gabidulinCode F g k) (fun _ ↦ B) :=
    (LinearCode.isGeneratorMatrix_def _ _).mp hG_hat_B
  obtain ⟨H_hat_B, hH_dual_gen, hH_li⟩ :=
    TauCeti.LinearCode.exists_isGeneratorMatrix
      (expandedCode (gabidulinCode F g k) (fun _ ↦ B)).euclideanDual
  have hH_pcm_exp :
      (expandedCode (gabidulinCode F g k) (fun _ ↦ B)).IsParityCheckMatrix H_hat_B :=
    (LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual).mpr hH_dual_gen
  have hH_pcm_gen : G_hat_B.generatedBy.IsParityCheckMatrix H_hat_B := by
    rw [hG_gen_eq]; exact hH_pcm_exp
  have hH_Bj_pcm :
      (expandedCode (gabidulinCode F g k) B_j).IsParityCheckMatrix
        (H_hat_B * blockDiagMatrix fun j ↦ (changeOfBasisMatrix B (B_j j))⁻¹ᵀ) :=
    isParityCheckMatrix_mul_blockDiag_invTranspose B B_j hH_pcm_exp
  let U : Set (Fin n × Fin m) := {p : Fin n × Fin m | p.2.val < s p.1}
  let M_U := alg1ParityCheckMat B B_j H_hat_B U
  have hM_U_pcm : (shortenExpanded (gabidulinCode F g k) B_j U).IsParityCheckMatrix M_U :=
    isParityCheckMatrix_alg1ParityCheckMat_of_isParityCheckMatrix B B_j hH_pcm_exp U
  have hM_U_checkedBy : M_U.checkedBy = shortenExpanded (gabidulinCode F g k) B_j U :=
    (LinearCode.isParityCheckMatrix_def _ _).mp hM_U_pcm
  have hshort_eq :
      shortenExpanded (gabidulinCode F g k) B_j U =
        (rgssCode (gabidulinCode F g k) V).map
          ((LinearMap.funLeft F F (Subtype.val : U → Fin n × Fin m)).comp
            (expBases B_j).toLinearMap) :=
    shortenExpanded_eq_map_rgssCode_of_subspaces (gabidulinCode F g k) B_j s V hspan
  obtain ⟨G_U, hG_U_checkedBy, hG_U_li⟩ :=
    TauCeti.LinearCode.exists_isGeneratorMatrix M_U.checkedBy
  have hG_U_rgss :
      LinearCode.IsGeneratorMatrix
        ((rgssCode (gabidulinCode F g k) V).map
          ((LinearMap.funLeft F F (Subtype.val : U → Fin n × Fin m)).comp
            (expBases B_j).toLinearMap)) G_U := by
    rw [← hshort_eq, ← hM_U_checkedBy]
    exact hG_U_checkedBy
  exact ⟨B_j, G_hat_B, H_hat_B, G_U, hprefix, hspan, rfl, hG_hat_B, hH_pcm_gen, hH_li,
    hH_Bj_pcm, hM_U_pcm, hM_U_checkedBy, hshort_eq, hG_U_checkedBy, hG_U_rgss, hG_U_li⟩

/-- Joint non-vacuity witness for Algorithm 1: over $F = \mathbb{F}_2$ and
$L = \mathbb{F}_{16}$ ($m = 4, n = 3, k = 2$), exhibits a basis `B`, linearly independent
support `g`, generator matrix `G = gabidulinGenMat (ZMod 2) g 2` of the `[3, 2, 2]`-MRD code
`gabidulinCode (ZMod 2) g 2`, subspaces `V` with `finrank (ZMod 2) (V 0) = 2`,
`finrank (ZMod 2) (V 1) = 3`, `finrank (ZMod 2) (V 2) = 3`, bases `D`, completed bases `B_j`,
`G_hat_B`, `H_hat_B`, and `G_U` satisfying all hypotheses and conclusions of
`exists_alg1GeneratorMatrix_from_genMat`, with `rgssCode (gabidulinCode (ZMod 2) g 2) V ≠ ⊥` and
`1 ≤ Module.finrank (ZMod 2) (alg1ParityCheckMat B B_j H_hat_B U).checkedBy`. -/
theorem exists_alg1GeneratorMatrix_witness :
    let s : Fin 3 → ℕ := ![2, 3, 3]
    let U : Set (Fin 3 × Fin 4) := {p : Fin 3 × Fin 4 | p.2.val < s p.1}
    ∃ (B : Module.Basis (Fin 4) (ZMod 2) (GaloisField 2 4))
      (g : Fin 3 → GaloisField 2 4)
      (G : Matrix (Fin 2) (Fin 3) (GaloisField 2 4))
      (V : Fin 3 → Submodule (ZMod 2) (GaloisField 2 4))
      (D : ∀ j : Fin 3, Module.Basis (Fin (s j)) (ZMod 2) (V j))
      (B_j : Fin 3 → Module.Basis (Fin 4) (ZMod 2) (GaloisField 2 4))
      (G_hat_B : Matrix (Fin 2 × Fin 4) (Fin 3 × Fin 4) (ZMod 2))
      (H_hat_B : Matrix
        (Fin (Module.finrank (ZMod 2)
          (expandedCode (gabidulinCode (ZMod 2) g 2) (fun _ ↦ B)).euclideanDual))
        (Fin 3 × Fin 4) (ZMod 2))
      (G_U : Matrix
        (Fin (Module.finrank (ZMod 2) (alg1ParityCheckMat B B_j H_hat_B U).checkedBy))
        U (ZMod 2)),
      LinearIndependent (ZMod 2) g ∧
      G = gabidulinGenMat (ZMod 2) g 2 ∧
      (gabidulinCode (ZMod 2) g 2).IsGeneratorMatrix G ∧
      Module.finrank (GaloisField 2 4) (gabidulinCode (ZMod 2) g 2) = 2 ∧
      RankMetric.rankMinDist (ZMod 2) (GaloisField 2 4) (gabidulinCode (ZMod 2) g 2) = 2 ∧
      Module.finrank (ZMod 2) (V 0) = 2 ∧
      Module.finrank (ZMod 2) (V 1) = 3 ∧
      Module.finrank (ZMod 2) (V 2) = 3 ∧
      (∀ (j : Fin 3) (i : Fin (s j)) (hi : i.val < 4),
        B_j j ⟨i.val, hi⟩ = (D j i : GaloisField 2 4)) ∧
      (∀ j : Fin 3, Submodule.span (ZMod 2) (B_j j '' {r : Fin 4 | r.val < s j}) = V j) ∧
      G_hat_B = expGenMat B (fun _ ↦ B) G ∧
      (expandedCode (gabidulinCode (ZMod 2) g 2) (fun _ ↦ B)).IsGeneratorMatrix G_hat_B ∧
      G_hat_B.generatedBy.IsParityCheckMatrix H_hat_B ∧
      LinearIndependent (ZMod 2) H_hat_B.row ∧
      (expandedCode (gabidulinCode (ZMod 2) g 2) B_j).IsParityCheckMatrix
        (H_hat_B * blockDiagMatrix fun j ↦ (changeOfBasisMatrix B (B_j j))⁻¹ᵀ) ∧
      (shortenExpanded (gabidulinCode (ZMod 2) g 2) B_j U).IsParityCheckMatrix
        (alg1ParityCheckMat B B_j H_hat_B U) ∧
      (alg1ParityCheckMat B B_j H_hat_B U).checkedBy =
        shortenExpanded (gabidulinCode (ZMod 2) g 2) B_j U ∧
      shortenExpanded (gabidulinCode (ZMod 2) g 2) B_j U =
        (rgssCode (gabidulinCode (ZMod 2) g 2) V).map
          ((LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : U → Fin 3 × Fin 4)).comp
            (expBases B_j).toLinearMap) ∧
      (alg1ParityCheckMat B B_j H_hat_B U).checkedBy.IsGeneratorMatrix G_U ∧
      LinearCode.IsGeneratorMatrix
        ((rgssCode (gabidulinCode (ZMod 2) g 2) V).map
          ((LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : U → Fin 3 × Fin 4)).comp
            (expBases B_j).toLinearMap)) G_U ∧
      LinearIndependent (ZMod 2) G_U.row ∧
      rgssCode (gabidulinCode (ZMod 2) g 2) V ≠ ⊥ ∧
      1 ≤ Module.finrank (ZMod 2) (alg1ParityCheckMat B B_j H_hat_B U).checkedBy := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
    GaloisField.finrank 2 (by norm_num : (4 : ℕ) ≠ 0)
  let B : Module.Basis (Fin 4) (ZMod 2) (GaloisField 2 4) :=
    (Module.finBasis (ZMod 2) (GaloisField 2 4)).reindex
      (Fintype.equivFinOfCardEq (by simp [hm]))
  let g : Fin 3 → GaloisField 2 4 := fun i ↦ B ⟨i.val, by omega⟩
  have hg : LinearIndependent (ZMod 2) g :=
    B.linearIndependent.comp (fun i : Fin 3 ↦ ⟨i.val, by omega⟩)
      (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  let G : Matrix (Fin 2) (Fin 3) (GaloisField 2 4) := gabidulinGenMat (ZMod 2) g 2
  have hG : (gabidulinCode (ZMod 2) g 2).IsGeneratorMatrix G :=
    isGeneratorMatrix_gabidulinGenMat (ZMod 2) g 2
  have hdimC : Module.finrank (GaloisField 2 4) (gabidulinCode (ZMod 2) g 2) = 2 :=
    finrank_gabidulinCode (ZMod 2) hg (by simp)
  have hdC : RankMetric.rankMinDist (ZMod 2) (GaloisField 2 4) (gabidulinCode (ZMod 2) g 2) =
      2 := by
    simpa [Fintype.card_fin] using
      rankMinDist_gabidulinCode (ZMod 2) hg (by omega : 1 ≤ 2) (by simp)
  let f₀ : Fin 2 → Fin 4 := ![0, 1]
  let f₁ : Fin 3 → Fin 4 := ![0, 1, 2]
  let f₂ : Fin 3 → Fin 4 := ![1, 2, 3]
  have hf₀ : LinearIndependent (ZMod 2) (B ∘ f₀) :=
    B.linearIndependent.comp f₀ (by decide)
  have hf₁ : LinearIndependent (ZMod 2) (B ∘ f₁) :=
    B.linearIndependent.comp f₁ (by decide)
  have hf₂ : LinearIndependent (ZMod 2) (B ∘ f₂) :=
    B.linearIndependent.comp f₂ (by decide)
  let V₀ : Submodule (ZMod 2) (GaloisField 2 4) := Submodule.span (ZMod 2) (Set.range (B ∘ f₀))
  let V₁ : Submodule (ZMod 2) (GaloisField 2 4) := Submodule.span (ZMod 2) (Set.range (B ∘ f₁))
  let V₂ : Submodule (ZMod 2) (GaloisField 2 4) := Submodule.span (ZMod 2) (Set.range (B ∘ f₂))
  have hdimV₀ : Module.finrank (ZMod 2) V₀ = 2 := by
    simpa [V₀, Fintype.card_fin] using finrank_span_eq_card hf₀
  have hdimV₁ : Module.finrank (ZMod 2) V₁ = 3 := by
    simpa [V₁, Fintype.card_fin] using finrank_span_eq_card hf₁
  have hdimV₂ : Module.finrank (ZMod 2) V₂ = 3 := by
    simpa [V₂, Fintype.card_fin] using finrank_span_eq_card hf₂
  let s : Fin 3 → ℕ := ![2, 3, 3]
  let V : Fin 3 → Submodule (ZMod 2) (GaloisField 2 4) := ![V₀, V₁, V₂]
  let D : ∀ j : Fin 3, Module.Basis (Fin (s j)) (ZMod 2) (V j) := fun j ↦
    match j with
    | ⟨0, _⟩ => Module.Basis.span hf₀
    | ⟨1, _⟩ => Module.Basis.span hf₁
    | ⟨2, _⟩ => Module.Basis.span hf₂
  obtain ⟨B_j, G_hat_B, H_hat_B, G_U, hprefix, hspan, hG_hat_eq, hG_hat, hH_gen, hH_li,
      hH_Bj, hM_U_pcm, hM_U_checkedBy, hshort_eq, hG_U_checkedBy, hG_U_rgss, hG_U_li⟩ :=
    exists_alg1GeneratorMatrix_from_genMat B G hG V s D
  have hsumV : ∑ j : Fin 3, Module.finrank (ZMod 2) (V j) = 8 := by
    rw [Fin.sum_univ_three]
    change Module.finrank (ZMod 2) V₀ + Module.finrank (ZMod 2) V₁ +
      Module.finrank (ZMod 2) V₂ = 8
    rw [hdimV₀, hdimV₁, hdimV₂]
  have hdim_rgss : 4 ≤ Module.finrank (ZMod 2) (rgssCode (gabidulinCode (ZMod 2) g 2) V) := by
    have hlow := sum_finrank_sub_le_finrank_rgssCode (gabidulinCode (ZMod 2) g 2) V
    rw [hsumV, hm, Fintype.card_fin, hdimC] at hlow
    omega
  have hne : rgssCode (gabidulinCode (ZMod 2) g 2) V ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim_rgss
    omega
  let U : Set (Fin 3 × Fin 4) := {p : Fin 3 × Fin 4 | p.2.val < s p.1}
  have hdim_checked :
      1 ≤ Module.finrank (ZMod 2) (alg1ParityCheckMat B B_j H_hat_B U).checkedBy := by
    have heq1 : (alg1ParityCheckMat B B_j H_hat_B U).checkedBy =
        shortenExpanded (gabidulinCode (ZMod 2) g 2) B_j {p : Fin 3 × Fin 4 | p.2.val < s p.1} :=
      hM_U_checkedBy
    have heq2 :
        (fun j : Fin 3 ↦ Submodule.span (ZMod 2) (B_j j '' {r : Fin 4 | r.val < s j})) = V :=
      funext hspan
    have hdim_eq :
        Module.finrank (ZMod 2) (alg1ParityCheckMat B B_j H_hat_B U).checkedBy =
          Module.finrank (ZMod 2) (rgssCode (gabidulinCode (ZMod 2) g 2) V) := by
      rw [heq1, (shortenExpandedEquivRgss (gabidulinCode (ZMod 2) g 2) B_j s).finrank_eq, heq2]
    omega
  exact ⟨B, g, G, V, D, B_j, G_hat_B, H_hat_B, G_U, hg, rfl, hG, hdimC, hdC,
    hdimV₀, hdimV₁, hdimV₂, hprefix, hspan, hG_hat_eq, hG_hat, hH_gen, hH_li,
    hH_Bj, hM_U_pcm, hM_U_checkedBy, hshort_eq, hG_U_checkedBy, hG_U_rgss, hG_U_li,
    hne, hdim_checked⟩

end GabidulinAlgorithm1

/-! ### 2. Cryptographic Matrix-Code Equivalence Action and Basis-Enumeration Count -/

section CryptographicApplication

variable {F ι : Type*} [Field F]

/-- **Section 6 matrix-code action $\Phi_{(\mathbf{Q}_j), \mathbf{Q}}$ (eq. `(\ref{gsic})`)**:
viewing `c : ι × Fin m → F` as an $m \times \iota$ matrix with `(r, j)` entry `c (j, r)`, left
multiplying each column `j` by `Q_j j` and right multiplying the resulting matrix by `Q`. -/
def matrixCodeAction [Fintype ι] {m : ℕ}
    (Q_j : ι → Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F) :
    (ι × Fin m → F) →ₗ[F] (ι × Fin m → F) where
  toFun c p := ∑ j : ι, (∑ t : Fin m, Q_j j p.2 t * c (j, t)) * Q j p.1
  map_add' c₁ c₂ := by
    ext p
    simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ∑ t : Fin m, Q_j j p.2 t * (a * c (j, t)) =
        a * ∑ t : Fin m, Q_j j p.2 t * c (j, t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hinner, mul_assoc]

/-- Entrywise formula for `matrixCodeAction`. -/
@[simp]
lemma matrixCodeAction_apply [Fintype ι] {m : ℕ}
    (Q_j : ι → Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F)
    (c : ι × Fin m → F) (l : ι) (r : Fin m) :
    matrixCodeAction Q_j Q c (l, r) =
      ∑ j : ι, (∑ t : Fin m, Q_j j r t * c (j, t)) * Q j l := by
  unfold matrixCodeAction; rfl

/-- Image of a $q$-ary matrix code `D` under `matrixCodeAction Q_j Q`. -/
def matrixCodeImage [Fintype ι] {m : ℕ}
    (Q_j : ι → Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F)
    (D : Submodule F (ι × Fin m → F)) : Submodule F (ι × Fin m → F) :=
  D.map (matrixCodeAction Q_j Q)

/-- Membership characterization for `matrixCodeImage`, matching eq. `(\ref{gsic})`. -/
theorem mem_matrixCodeImage_iff [Fintype ι] {m : ℕ}
    (Q_j : ι → Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F)
    (D : Submodule F (ι × Fin m → F)) (y : ι × Fin m → F) :
    y ∈ matrixCodeImage Q_j Q D ↔
      ∃ c ∈ D, ∀ (l : ι) (r : Fin m),
        y (l, r) = ∑ j : ι, (∑ t : Fin m, Q_j j r t * c (j, t)) * Q j l := by
  rw [matrixCodeImage, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, fun _ _ ↦ rfl⟩
  · rintro ⟨c, hc, hy⟩
    exact ⟨c, hc, funext fun ⟨l, r⟩ ↦ (hy l r).symm⟩

/-- Specialization to a single left matrix `Q₁` (`Q_j = fun _ ↦ Q₁`), recovering the SEMC action
$\Phi_{\mathbf{Q}_1, \mathbf{Q}}(\mathcal{D})$ of Berger--Gaborit--Ruatta. -/
theorem matrixCodeAction_const_apply [Fintype ι] {m : ℕ}
    (Q₁ : Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F)
    (c : ι × Fin m → F) (l : ι) (r : Fin m) :
    matrixCodeAction (fun _ : ι ↦ Q₁) Q c (l, r) =
      ∑ j : ι, ∑ t : Fin m, Q₁ r t * c (j, t) * Q j l := by
  simp [Finset.sum_mul]

/-- Matrix-multiplication form of `matrixCodeAction` on `expBasis B x` in terms of
`RankMetric.basisCoordMatrix B x` (eq. `(\ref{gsic})`). -/
theorem matrixCodeAction_eq_mul_basisCoordMatrix {L : Type*} [Field L] [Algebra F L]
    [Fintype ι] {m : ℕ} (B : Module.Basis (Fin m) F L)
    (Q_j : ι → Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F) (x : ι → L) :
    Matrix.of (fun (r : Fin m) (l : ι) ↦ matrixCodeAction Q_j Q (expBasis B x) (l, r)) =
      (Matrix.of fun r j ↦ (Q_j j *ᵥ (RankMetric.basisCoordMatrix B x).col j) r) * Q := by
  ext r l
  simp only [Matrix.of_apply, matrixCodeAction_apply, expBasis_apply, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, RankMetric.col_basisCoordMatrix]

/-- Constant-left-matrix specialization of `matrixCodeAction_eq_mul_basisCoordMatrix`,
identifying the SEMC action with two-sided matrix multiplication
`Q₁ * RankMetric.basisCoordMatrix B x * Q`. -/
theorem matrixCodeAction_const_eq_mul_basisCoordMatrix {L : Type*} [Field L] [Algebra F L]
    [Fintype ι] {m : ℕ} (B : Module.Basis (Fin m) F L)
    (Q₁ : Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F) (x : ι → L) :
    Matrix.of (fun (r : Fin m) (l : ι) ↦
        matrixCodeAction (fun _ : ι ↦ Q₁) Q (expBasis B x) (l, r)) =
      Q₁ * RankMetric.basisCoordMatrix B x * Q := by
  rw [matrixCodeAction_eq_mul_basisCoordMatrix]
  rfl

/-- **Section 6 Problem 1 (GSIC)**: `(Q_j, Q)` witnesses Generalized Subcode
equivalence on $q$-ary image codes from `D` to `C` when `Q` and every `Q_j j` are invertible and
`matrixCodeImage Q_j Q D ≤ C`. -/
def IsGSICSubcodeEquivalent [Fintype ι] [DecidableEq ι] {m : ℕ}
    (Q_j : ι → Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F)
    (D C : Submodule F (ι × Fin m → F)) : Prop :=
  IsUnit Q ∧ (∀ j, IsUnit (Q_j j)) ∧ matrixCodeImage Q_j Q D ≤ C

/-- Unfolding characterization of `IsGSICSubcodeEquivalent`. -/
@[simp, grind =]
theorem isGSICSubcodeEquivalent_iff [Fintype ι] [DecidableEq ι] {m : ℕ}
    (Q_j : ι → Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F)
    (D C : Submodule F (ι × Fin m → F)) :
    IsGSICSubcodeEquivalent Q_j Q D C ↔
      IsUnit Q ∧ (∀ j, IsUnit (Q_j j)) ∧ matrixCodeImage Q_j Q D ≤ C := by
  unfold IsGSICSubcodeEquivalent; rfl

/-- When `Q_j` is constant (`Q_j = fun _ ↦ Q₁`) on a nonempty index set, GSIC subcode equivalence
reduces to the SEMC subcode equivalence condition of Berger--Gaborit--Ruatta. -/
theorem isGSICSubcodeEquivalent_const_iff [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}
    (Q₁ : Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F)
    (D C : Submodule F (ι × Fin m → F)) :
    IsGSICSubcodeEquivalent (fun _ : ι ↦ Q₁) Q D C ↔
      IsUnit Q ∧ IsUnit Q₁ ∧ matrixCodeImage (fun _ : ι ↦ Q₁) Q D ≤ C := by
  simp [IsGSICSubcodeEquivalent]

/-- Positive non-vacuity witness for `IsGSICSubcodeEquivalent`: taking identity matrices on any
subcode `D ≤ C` witnesses `IsGSICSubcodeEquivalent`. -/
theorem isGSICSubcodeEquivalent_one_of_le [Fintype ι] [DecidableEq ι] {m : ℕ}
    {D C : Submodule F (ι × Fin m → F)} (hDC : D ≤ C) :
    IsGSICSubcodeEquivalent (fun _ : ι ↦ (1 : Matrix (Fin m) (Fin m) F))
      (1 : Matrix ι ι F) D C := by
  refine ⟨isUnit_one, fun _ ↦ isUnit_one, ?_⟩
  intro y hy
  obtain ⟨c, hcD, hcy⟩ := (mem_matrixCodeImage_iff _ _ _ _).mp hy
  have hyc : y = c := by
    ext ⟨l, r⟩
    rw [hcy l r]
    simp [Matrix.one_apply]
  exact hyc ▸ hDC hcD

/-- Negative non-vacuity witness for `IsGSICSubcodeEquivalent`: on nonempty coordinates with
`m ≥ 1`, `⊤` is never GSIC-subcode-equivalent to `⊥` under any matrices. -/
theorem not_isGSICSubcodeEquivalent_top_bot [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}
    (hm : 1 ≤ m) (Q_j : ι → Matrix (Fin m) (Fin m) F) (Q : Matrix ι ι F) :
    ¬ IsGSICSubcodeEquivalent Q_j Q (⊤ : Submodule F (ι × Fin m → F))
        (⊥ : Submodule F (ι × Fin m → F)) := by
  rintro ⟨hQ, hQj, hle⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let r₀ : Fin m := ⟨0, hm⟩
  have hQjinv : ∀ j, Q_j j * (Q_j j)⁻¹ = 1 := fun j ↦
    Matrix.mul_nonsing_inv (Q_j j) ((Matrix.isUnit_iff_isUnit_det (Q_j j)).mp (hQj j))
  let c : ι × Fin m → F := fun p ↦ (Q_j p.1)⁻¹ p.2 r₀ * Q⁻¹ i₀ p.1
  have himg : matrixCodeAction Q_j Q c ∈
      matrixCodeImage Q_j Q (⊤ : Submodule F (ι × Fin m → F)) :=
    ⟨c, Submodule.mem_top, rfl⟩
  have hzero : matrixCodeAction Q_j Q c = 0 := (Submodule.mem_bot F).mp (hle himg)
  have hat : matrixCodeAction Q_j Q c (i₀, r₀) = 1 := by
    rw [matrixCodeAction_apply]
    have hinner : ∀ j : ι,
        (∑ t : Fin m, Q_j j r₀ t * c (j, t)) = Q⁻¹ i₀ j := fun j ↦ by
      have hmul : ∑ t : Fin m, Q_j j r₀ t * ((Q_j j)⁻¹ t r₀ * Q⁻¹ i₀ j) =
          (∑ t : Fin m, Q_j j r₀ t * (Q_j j)⁻¹ t r₀) * Q⁻¹ i₀ j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      calc ∑ t : Fin m, Q_j j r₀ t * c (j, t)
          = (∑ t : Fin m, Q_j j r₀ t * (Q_j j)⁻¹ t r₀) * Q⁻¹ i₀ j := hmul
        _ = (Q_j j * (Q_j j)⁻¹) r₀ r₀ * Q⁻¹ i₀ j := rfl
        _ = Q⁻¹ i₀ j := by rw [hQjinv j, Matrix.one_apply_eq, one_mul]
    simp_rw [hinner]
    have hQinv' : Q⁻¹ * Q = 1 :=
      Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
    calc ∑ j : ι, Q⁻¹ i₀ j * Q j i₀ = (Q⁻¹ * Q) i₀ i₀ := rfl
      _ = 1 := by rw [hQinv', Matrix.one_apply_eq]
  exact one_ne_zero (hat.symm.trans (congr_fun hzero (i₀, r₀)))

/-- **Section 6 basis-enumeration cardinality formula**: over a finite field `F` of size `q`,
the number of $n$-tuples of invertible $m \times m$ matrices is
$N_{q,m,n} = \left(\prod_{i=0}^{m-1}(q^m - q^i)\right)^n = N_{q,m,1} \cdot
\left(\prod_{i=0}^{m-1}(q^m - q^i)\right)^{n-1}$ for `1 ≤ n`. -/
theorem natCard_pi_units_matrix_eq [Finite F] [Fintype ι] (hι : 1 ≤ Fintype.card ι) (m : ℕ) :
    Nat.card (ι → Matrix.GeneralLinearGroup (Fin m) F) =
      (∏ i : Fin m, (Nat.card F ^ m - Nat.card F ^ i.val)) ^ Fintype.card ι ∧
    Nat.card (ι → Matrix.GeneralLinearGroup (Fin m) F) =
      Nat.card (Matrix.GeneralLinearGroup (Fin m) F) *
        (∏ i : Fin m, (Nat.card F ^ m - Nat.card F ^ i.val)) ^ (Fintype.card ι - 1) := by
  have : Fintype F := Fintype.ofFinite F
  have hgl : Nat.card (Matrix.GeneralLinearGroup (Fin m) F) =
      ∏ i : Fin m, (Nat.card F ^ m - Nat.card F ^ i.val) := by
    simpa [Nat.card_eq_fintype_card] using Matrix.card_GL_field (𝔽 := F) m
  have hpi : Nat.card (ι → Matrix.GeneralLinearGroup (Fin m) F) =
      (∏ i : Fin m, (Nat.card F ^ m - Nat.card F ^ i.val)) ^ Fintype.card ι := by
    rw [Nat.card_fun, hgl, ← Nat.card_eq_fintype_card]
  refine ⟨hpi, ?_⟩
  rw [hpi, hgl, ← pow_succ', Nat.sub_add_cancel hι]

/-- **Section 6 basis-enumeration cardinality formula (ordered $F$-bases of $L$)**: over a finite
field `F` of size `q` and an $m$-dimensional extension `L / F`, the number of `ι`-tuples of
ordered `F`-bases of `L` equals
$N_{q,m,|\iota|} = \left(\prod_{i=0}^{m-1}(q^m - q^i)\right)^{|\iota|} = N_{q,m,1} \cdot
\left(\prod_{i=0}^{m-1}(q^m - q^i)\right)^{|\iota|-1}$ for `1 ≤ |ι|`. -/
theorem natCard_pi_basis_eq {L : Type*} [Field L] [Algebra F L] [Finite F]
    [FiniteDimensional F L] [Fintype ι] {m : ℕ} (hm : Module.finrank F L = m)
    (hι : 1 ≤ Fintype.card ι) :
    Nat.card (ι → Module.Basis (Fin m) F L) =
      (∏ i : Fin m, (Nat.card F ^ m - Nat.card F ^ i.val)) ^ Fintype.card ι ∧
    Nat.card (ι → Module.Basis (Fin m) F L) =
      Nat.card (Module.Basis (Fin m) F L) *
        (∏ i : Fin m, (Nat.card F ^ m - Nat.card F ^ i.val)) ^ (Fintype.card ι - 1) := by
  let B₀ : Module.Basis (Fin m) F L :=
    (Module.finBasis F L).reindex (Fintype.equivFinOfCardEq (by simp [hm]))
  have hbasis_eq :
      Nat.card (Module.Basis (Fin m) F L) = Nat.card (Matrix.GeneralLinearGroup (Fin m) F) :=
    Nat.card_congr (basisEquivGL B₀)
  have hpi_eq :
      Nat.card (ι → Module.Basis (Fin m) F L) =
        Nat.card (ι → Matrix.GeneralLinearGroup (Fin m) F) :=
    Nat.card_congr (Equiv.piCongrRight fun _ : ι ↦ basisEquivGL B₀)
  obtain ⟨h1, h2⟩ := natCard_pi_units_matrix_eq (F := F) hι m
  exact ⟨hpi_eq.trans h1, by rw [hpi_eq, hbasis_eq, h2]⟩

end CryptographicApplication

end Papers.arxiv_2301_12523
