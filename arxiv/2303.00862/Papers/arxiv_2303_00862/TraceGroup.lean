module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.BlockNormalForm
public import Papers.arxiv_2303_00862.DeltaTrace
public import Papers.arxiv_2303_00862.RankOneAutomorphisms
public import Papers.arxiv_2303_00862.RankOneModels
public import Papers.arxiv_2303_00862.RankOneOrder

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Ring

/-!
# The Classification Family `E(τ)` and Symmetry Group `G = G_D · G_P`

Formalization of the `Δ`-trace family `E(τ)` (`IsInDeltaTraceFamily`), the block-diagonal
automorphism-similarity subgroup `G_D(τ)` (`blockDiagSubgroup`), the block-permutation subgroup
`G_P(τ)` (`blockPermSubgroup`), their product `G(τ) = G_D(τ) · G_P(τ)` (`traceGroup`), and the
right change-of-basis action `traceAction` from Calderón Martín, Fernández Ouaridi, and
Kaygorodov, *Non-degenerate evolution algebras* (`arXiv:2303.00862v1`), proved under standard Lean
axioms.

## Main declarations

- **Trace family `E(τ)`**: `IsInDeltaTraceFamily`, `isInDeltaTraceFamily_def`,
  `isInDeltaTraceFamily_iff`
- **Block automorphisms & diagonal subgroup `G_D(τ)`**: `IsBlockAutMatrix`,
  `isBlockAutMatrix_def`, `isBlockAutMatrix_iff`, `isBlockAutMatrix_O_iff`,
  `isBlockAutMatrix_E_iff`, `isBlockAutMatrix_I_iff`, `blockDiagSubgroup`,
  `mem_blockDiagSubgroup_iff`
- **Block permutations & subgroup `G_P(τ)`**: `blockPermEquiv`, `blockPermEquiv_fst`,
  `blockPermEquiv_symm_fst`, `blockPermSubgroup`, `mem_blockPermSubgroup_iff`
- **Symmetry group `G(τ)` and change-of-basis action**: `traceGroup`,
  `blockDiagSubgroup_le_traceGroup`, `blockPermSubgroup_le_traceGroup`, `mem_traceGroup_iff`,
  `traceAction`, `traceAction_def`, `traceAction_eq_inv_mul`, `traceAction_one`, `traceAction_mul`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`, Sections 1.1 and 2):
  - Renormalization / repeated-column preservation (lines 371–373) & Remark `\label{groups}`(i)–(ii)
    (lines 662–679): `IsInDeltaTraceFamily`, `IsBlockAutMatrix`, `blockDiagSubgroup`,
    `blockPermSubgroup`, `traceGroup`.
  - Remark `\label{groups}`(iii) (lines 680–686): `traceAction`, `traceAction_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### Classification family `E(τ)` and symmetry group `G(τ) = G_D(τ) · G_P(τ)` -/

section TraceGroup

/-- The family `E(τ)` of finite-dimensional non-degenerate evolution algebras with `Δ`-trace `τ`. -/
def IsInDeltaTraceFamily (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (τ : List CanonicalRankOneType) : Prop :=
  EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A ∧
    deltaTrace F A = τ

theorem isInDeltaTraceFamily_def (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (τ : List CanonicalRankOneType) :
    IsInDeltaTraceFamily F A τ =
      (EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A ∧
        deltaTrace F A = τ) := (rfl)

@[simp, grind =] theorem isInDeltaTraceFamily_iff {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] {τ : List CanonicalRankOneType} :
    IsInDeltaTraceFamily F A τ ↔
      EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A ∧
        deltaTrace F A = τ := (Iff.rfl)

/-- Diagonal block condition from Remark `\label{groups}`(i): `C` is the matrix of an automorphism
of `t.toAlg F iRoot` satisfying `Cᵀ * C = λ • 1` for some nonzero scalar `λ`. -/
def IsBlockAutMatrix (F : Type*) [Field F] (iRoot : F) (t : CanonicalRankOneType)
    (C : Matrix (Fin t.dim) (Fin t.dim) F) : Prop :=
  (∃ φ : t.toAlg F iRoot ≃ₙₐ[F] t.toAlg F iRoot, autMatrix φ = C) ∧
    (∃ lam : F, lam ≠ 0 ∧ C.transpose * C = lam • (1 : Matrix (Fin t.dim) (Fin t.dim) F))

theorem isBlockAutMatrix_def (F : Type*) [Field F] (iRoot : F) (t : CanonicalRankOneType)
    (C : Matrix (Fin t.dim) (Fin t.dim) F) :
    IsBlockAutMatrix F iRoot t C =
      ((∃ φ : t.toAlg F iRoot ≃ₙₐ[F] t.toAlg F iRoot, autMatrix φ = C) ∧
        (∃ lam : F, lam ≠ 0 ∧
          C.transpose * C = lam • (1 : Matrix (Fin t.dim) (Fin t.dim) F))) := (rfl)

@[simp, grind =] theorem isBlockAutMatrix_iff {F : Type*} [Field F] {iRoot : F}
    {t : CanonicalRankOneType} {C : Matrix (Fin t.dim) (Fin t.dim) F} :
    IsBlockAutMatrix F iRoot t C ↔
      (∃ φ : t.toAlg F iRoot ≃ₙₐ[F] t.toAlg F iRoot, autMatrix φ = C) ∧
        (∃ lam : F, lam ≠ 0 ∧
          C.transpose * C = lam • (1 : Matrix (Fin t.dim) (Fin t.dim) F)) := (Iff.rfl)

theorem isUnit_of_transpose_mul_self_smul {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] {C : Matrix ι ι F} {lam : F} (hlam : lam ≠ 0) (hC : C.transpose * C = lam • 1) :
    IsUnit C := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : C.det * C.det = lam ^ Fintype.card ι := by
    calc C.det * C.det = C.transpose.det * C.det := by rw [Matrix.det_transpose]
      _ = (C.transpose * C).det := (Matrix.det_mul _ _).symm
      _ = lam ^ Fintype.card ι := by rw [hC, Matrix.det_smul, Matrix.det_one, mul_one]
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ pow_ne_zero _ hlam (by rw [← hdet, h0, zero_mul])

private theorem inv_eq_inv_smul_transpose {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    {C : Matrix ι ι F} {lam : F} (hlam : lam ≠ 0) (hC : C.transpose * C = lam • 1) :
    C⁻¹ = lam⁻¹ • C.transpose := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, hC, smul_smul, inv_mul_cancel₀ hlam, one_smul]

theorem exists_aut_colOfMatrix_of_mul_eq {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] {N C : Matrix ι ι F} (hunit : IsUnit C) (hmul : C * N = N * hadamardSq C)
    (hortho : ∀ p q : ι, p ≠ q → ∀ k : ι, ∑ i : ι, N k i * (C i p * C i q) = 0) :
    ∃ φ : colOfMatrix N ≃ₙₐ[F] colOfMatrix N, autMatrix φ = C := by
  let b := colStdBasis N; let uC : (Matrix ι ι F)ˣ := hunit.unit
  let eLin : colOfMatrix N ≃ₗ[F] colOfMatrix N := Matrix.toLinOfInv b b uC.mul_inv uC.inv_mul
  have hf_toMat : LinearMap.toMatrix b b eLin.toLinearMap = C := by
    rw [show eLin.toLinearMap = Matrix.toLin b b C from rfl, LinearMap.toMatrix_toLin]
  have hf_basis (j k : ι) : eLin (b j) k = C k j := by
    simpa [LinearMap.toMatrix_apply, b] using congrArg (fun M ↦ M k j) hf_toMat
  have hmul_b (p q : ι) : eLin (b p * b q) = eLin (b p) * eLin (b q) := by
    by_cases hpq : p = q
    · subst hpq; funext k
      have h1 : eLin (b p * b p) k = (C * N) k p := by
        rw [mul_self_eq_sum_colStructureMatrix b p, colStructureMatrix_stdBasis, map_sum,
          colOfMatrix_sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, colOfMatrix_smul_apply, hf_basis r k]; ring
      have h2 : (eLin (b p) * eLin (b p)) k = (N * hadamardSq C) k p := by
        rw [colOfMatrix_mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hf_basis p i, hadamardSq_apply, sq]
      rw [h1, h2, hmul]
    · rw [isNaturalBasis_colStdBasis N p q hpq, map_zero]; funext k
      rw [colOfMatrix_zero_apply, colOfMatrix_mul_apply]
      simpa only [hf_basis] using (hortho p q hpq k).symm
  have hmap_mul (x y : colOfMatrix N) : eLin (x * y) = eLin x * eLin y := by
    rw [colOfMatrix_mul_eq_sum_basis x y, map_sum]
    conv_rhs => rw [(b.sum_repr x).symm, (b.sum_repr y).symm]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact congrArg (_ • ·) (hmul_b i j)
  let φ : colOfMatrix N ≃ₙₐ[F] colOfMatrix N := { eLin with map_mul' := hmap_mul }
  exact ⟨φ, (autMatrix_eq_toMatrix φ).trans hf_toMat⟩

/-- Concrete characterization of `IsBlockAutMatrix` for `O_n`: `Cᵀ * C = λ • 1` (`λ ≠ 0`). -/
theorem isBlockAutMatrix_O_iff {F : Type*} [Field F] (iRoot : F) {n : ℕ}
    {C : Matrix (Fin n) (Fin n) F} :
    IsBlockAutMatrix F iRoot (.O n) C ↔
      ∃ lam : F, lam ≠ 0 ∧ C.transpose * C = lam • (1 : Matrix (Fin n) (Fin n) F) := by
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨lam, hlam, hC⟩
    have hortho : ∀ p q : Fin n, p ≠ q → ∀ k : Fin n,
        ∑ i : Fin n, zeroAlgMatrix F n k i * (C i p * C i q) = 0 := by
      intro _ _ _ k; simp [zeroAlgMatrix_apply]
    refine ⟨exists_aut_colOfMatrix_of_mul_eq (isUnit_of_transpose_mul_self_smul hlam hC)
      ?_ hortho, ⟨lam, hlam, hC⟩⟩
    change C * zeroAlgMatrix F n = zeroAlgMatrix F n * hadamardSq C
    rw [zeroAlgMatrix_def, Matrix.mul_zero, Matrix.zero_mul]

/-- Concrete characterization of `IsBlockAutMatrix` for `E_n`: `IsEAlgAutMatrix F n C`. -/
theorem isBlockAutMatrix_E_iff {F : Type*} [Field F] (iRoot : F) {n : ℕ}
    {C : Matrix (Fin n) (Fin n) F} :
    IsBlockAutMatrix F iRoot (.E n) C ↔ IsEAlgAutMatrix F n C := by
  constructor
  · rintro ⟨⟨φ, rfl⟩, _⟩; exact isEAlgAutMatrix_autMatrix φ
  · intro hC
    obtain ⟨φ, hφ, _⟩ := exists_aut_matEAlg_of_isEAlgAutMatrix hC
    exact ⟨⟨φ, hφ⟩, ⟨1, one_ne_zero, by rw [one_smul]; exact (isEAlgAutMatrix_iff.mp hC).2⟩⟩

/-- Concrete characterization of `IsBlockAutMatrix` for `I_n` (`2 ≤ n`, `iRoot² = -1`):
`IsIAlgAutMatrix F n iRoot hn C`. -/
theorem isBlockAutMatrix_I_iff {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    {n : ℕ} (hn : 2 ≤ n) {C : Matrix (Fin n) (Fin n) F} :
    IsBlockAutMatrix F iRoot (.I n) C ↔ IsIAlgAutMatrix F n iRoot hn C := by
  constructor
  · rintro ⟨⟨φ, rfl⟩, _⟩; exact isIAlgAutMatrix_autMatrix hn hi φ
  · intro hC
    obtain ⟨φ, hφ, _⟩ := exists_aut_matIAlg_of_isIAlgAutMatrix hn hi hC
    have hI := isIAlgAutMatrix_iff.mp hC
    exact ⟨⟨φ, hφ⟩, ⟨_, hI.2.2.2.1, hI.2.2.2.2⟩⟩

private theorem autMatrix_mul_comp {ι F : Type*} [Fintype ι] [Field F]
    {N : Matrix ι ι F} (φ ψ : colOfMatrix N ≃ₙₐ[F] colOfMatrix N) :
    autMatrix (φ * ψ) = autMatrix φ * autMatrix ψ := by
  classical
  rw [autMatrix_eq_toMatrix, autMatrix_eq_toMatrix, autMatrix_eq_toMatrix,
    ← LinearMap.toMatrix_comp]
  rfl

private theorem autMatrix_one {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    {N : Matrix ι ι F} : autMatrix (1 : colOfMatrix N ≃ₙₐ[F] colOfMatrix N) = 1 := by
  rw [autMatrix_eq_toMatrix]
  exact LinearMap.toMatrix_id (v₁ := colStdBasis N)

private theorem autMatrix_inv {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    {N : Matrix ι ι F} (φ : colOfMatrix N ≃ₙₐ[F] colOfMatrix N) :
    autMatrix (φ⁻¹) = (autMatrix φ)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← autMatrix_mul_comp, inv_mul_cancel, autMatrix_one]

private theorem isBlockAutMatrix_one {F : Type*} [Field F] (iRoot : F)
    (t : CanonicalRankOneType) : IsBlockAutMatrix F iRoot t 1 :=
  ⟨⟨1, autMatrix_one⟩, ⟨1, one_ne_zero, by simp⟩⟩

private theorem isBlockAutMatrix_mul {F : Type*} [Field F] {iRoot : F} {t : CanonicalRankOneType}
    {C₁ C₂ : Matrix (Fin t.dim) (Fin t.dim) F} (h₁ : IsBlockAutMatrix F iRoot t C₁)
    (h₂ : IsBlockAutMatrix F iRoot t C₂) : IsBlockAutMatrix F iRoot t (C₁ * C₂) := by
  rcases h₁ with ⟨⟨φ₁, rfl⟩, ⟨l₁, hl₁, hC₁⟩⟩; rcases h₂ with ⟨⟨φ₂, rfl⟩, ⟨l₂, hl₂, hC₂⟩⟩
  refine ⟨⟨φ₁ * φ₂, autMatrix_mul_comp φ₁ φ₂⟩, ⟨l₁ * l₂, mul_ne_zero hl₁ hl₂, ?_⟩⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (autMatrix φ₁).transpose, hC₁,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hC₂, smul_smul]

private theorem isBlockAutMatrix_inv {F : Type*} [Field F] {iRoot : F} {t : CanonicalRankOneType}
    {C : Matrix (Fin t.dim) (Fin t.dim) F} (h : IsBlockAutMatrix F iRoot t C) :
    IsBlockAutMatrix F iRoot t C⁻¹ := by
  rcases h with ⟨⟨φ, rfl⟩, ⟨l, hl, hC⟩⟩
  refine ⟨⟨φ⁻¹, autMatrix_inv φ⟩, ⟨l⁻¹, inv_ne_zero hl, ?_⟩⟩
  have hinv := inv_eq_inv_smul_transpose hl hC
  have hmul : autMatrix φ * (autMatrix φ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_transpose_mul_self_smul hl hC))
  rw [hinv, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, ← hinv, hmul]

private theorem gl_inv_val {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] (g : GL ι F) :
    ((g⁻¹ : GL ι F) : Matrix ι ι F) = (g : Matrix ι ι F)⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])).symm

private theorem blockDiagonal'_one_fun {ι F : Type*} [DecidableEq ι] [Field F]
    {α : ι → Type*} [(i : ι) → DecidableEq (α i)] :
    Matrix.blockDiagonal' (fun k : ι ↦ (1 : Matrix (α k) (α k) F)) = 1 :=
  Matrix.blockDiagonal'_one

/-- The block-diagonal subgroup `G_D(τ)` of `GL (BlockIdx τ) F` (Remark `\label{groups}`(ii)). -/
def blockDiagSubgroup (F : Type*) [Field F] (iRoot : F) (τ : List CanonicalRankOneType) :
    Subgroup (GL (BlockIdx τ) F) where
  carrier := {g | ∃ D : ∀ k : Fin τ.length, Matrix (Fin (τ.get k).dim) (Fin (τ.get k).dim) F,
    (g : Matrix _ _ F) = Matrix.blockDiagonal' D ∧
    ∀ k : Fin τ.length, IsBlockAutMatrix F iRoot (τ.get k) (D k)}
  one_mem' := ⟨fun _ ↦ 1, by rw [Units.val_one, blockDiagonal'_one_fun],
    fun k ↦ isBlockAutMatrix_one iRoot (τ.get k)⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨D₁, h₁, hD₁⟩ ⟨D₂, h₂, hD₂⟩
    refine ⟨fun k ↦ D₁ k * D₂ k, ?_, fun k ↦ isBlockAutMatrix_mul (hD₁ k) (hD₂ k)⟩
    rw [Units.val_mul, h₁, h₂, Matrix.blockDiagonal'_mul]
  inv_mem' := by
    rintro g ⟨D, hD, hAut⟩
    refine ⟨fun k ↦ (D k)⁻¹, ?_, fun k ↦ isBlockAutMatrix_inv (hAut k)⟩
    have hmul : Matrix.blockDiagonal' (fun k ↦ (D k)⁻¹) * (g : Matrix _ _ F) = 1 := by
      rw [hD, ← Matrix.blockDiagonal'_mul]
      have h1 : (fun k ↦ (D k)⁻¹ * D k) = fun _ ↦ 1 := funext fun k ↦ by
        rcases (hAut k).2 with ⟨l, hl, hC⟩
        exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_of_transpose_mul_self_smul hl hC))
      rw [h1, blockDiagonal'_one_fun]
    rw [gl_inv_val, Matrix.inv_eq_left_inv hmul]

@[simp, grind =] theorem mem_blockDiagSubgroup_iff {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {g : GL (BlockIdx τ) F} :
    g ∈ blockDiagSubgroup F iRoot τ ↔
      ∃ D : ∀ k : Fin τ.length, Matrix (Fin (τ.get k).dim) (Fin (τ.get k).dim) F,
        (g : Matrix _ _ F) = Matrix.blockDiagonal' D ∧
        ∀ k : Fin τ.length, IsBlockAutMatrix F iRoot (τ.get k) (D k) := (Iff.rfl)

/-- Block-level permutation on `BlockIdx τ` induced by a block permutation `σ` preserving `τ`. -/
@[expose] def blockPermEquiv {τ : List CanonicalRankOneType} (σ : Equiv.Perm (Fin τ.length))
    (hσ : ∀ k : Fin τ.length, τ.get (σ k) = τ.get k) : Equiv.Perm (BlockIdx τ) where
  toFun p := ⟨σ p.1, Fin.cast (by rw [hσ p.1]) p.2⟩
  invFun p := ⟨σ.symm p.1, Fin.cast (by
    have h := hσ (σ.symm p.1); rw [σ.apply_symm_apply] at h; rw [h]) p.2⟩
  left_inv := fun ⟨k, j⟩ ↦ by refine Sigma.ext (σ.symm_apply_apply k) ?_; simp [Fin.heq_ext_iff]
  right_inv := fun ⟨k, j⟩ ↦ by refine Sigma.ext (σ.apply_symm_apply k) ?_; simp [Fin.heq_ext_iff]

@[simp, grind =] theorem blockPermEquiv_fst {τ : List CanonicalRankOneType}
    (σ : Equiv.Perm (Fin τ.length)) (hσ : ∀ k, τ.get (σ k) = τ.get k) (p : BlockIdx τ) :
    (blockPermEquiv σ hσ p).1 = σ p.1 := rfl

@[simp, grind =] theorem blockPermEquiv_symm_fst {τ : List CanonicalRankOneType}
    (σ : Equiv.Perm (Fin τ.length)) (hσ : ∀ k, τ.get (σ k) = τ.get k) (p : BlockIdx τ) :
    ((blockPermEquiv σ hσ).symm p).1 = σ.symm p.1 := rfl

private theorem blockPermEquiv_one {τ : List CanonicalRankOneType} :
    blockPermEquiv (1 : Equiv.Perm (Fin τ.length)) (fun _ ↦ rfl) = 1 :=
  Equiv.ext fun ⟨_, _⟩ ↦ Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr rfl)

private theorem blockPermEquiv_mul {τ : List CanonicalRankOneType}
    (σ₁ σ₂ : Equiv.Perm (Fin τ.length))
    (h₁ : ∀ k, τ.get (σ₁ k) = τ.get k) (h₂ : ∀ k, τ.get (σ₂ k) = τ.get k) :
    blockPermEquiv (σ₁ * σ₂) (fun k ↦ (h₁ (σ₂ k)).trans (h₂ k)) =
      blockPermEquiv σ₁ h₁ * blockPermEquiv σ₂ h₂ :=
  Equiv.ext fun ⟨_, _⟩ ↦ Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr rfl)

private theorem blockPermEquiv_inv {τ : List CanonicalRankOneType}
    (σ : Equiv.Perm (Fin τ.length)) (hσ : ∀ k, τ.get (σ k) = τ.get k) :
    blockPermEquiv σ⁻¹ (fun k ↦ by
      have h := hσ (σ.symm k); rw [σ.apply_symm_apply] at h; exact h.symm) =
      (blockPermEquiv σ hσ)⁻¹ :=
  Equiv.ext fun ⟨_, _⟩ ↦ Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr rfl)

/-- The block-permutation subgroup `G_P(τ)` of `GL (BlockIdx τ) F` (Remark `\label{groups}`(ii)). -/
def blockPermSubgroup (F : Type*) [Field F] (τ : List CanonicalRankOneType) :
    Subgroup (GL (BlockIdx τ) F) where
  carrier := {g | ∃ (σ : Equiv.Perm (Fin τ.length)) (hσ : ∀ k, τ.get (σ k) = τ.get k),
    (g : Matrix _ _ F) = (blockPermEquiv σ hσ).permMatrix F}
  one_mem' := ⟨1, fun _ ↦ rfl, by rw [blockPermEquiv_one, Matrix.permMatrix_one]; rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨σ₁, h₁, hg₁⟩ ⟨σ₂, h₂, hg₂⟩
    refine ⟨σ₂ * σ₁, fun k ↦ (h₂ (σ₁ k)).trans (h₁ k), ?_⟩
    rw [Units.val_mul, hg₁, hg₂, blockPermEquiv_mul, Matrix.permMatrix_mul]
  inv_mem' := by
    rintro g ⟨σ, hσ, hg⟩
    have hσ' : ∀ k, τ.get (σ⁻¹ k) = τ.get k := fun k ↦ by
      have h := hσ (σ.symm k); rw [σ.apply_symm_apply] at h; exact h.symm
    refine ⟨σ⁻¹, hσ', ?_⟩
    have hmul : (blockPermEquiv σ⁻¹ hσ').permMatrix F * (g : Matrix _ _ F) = 1 := by
      rw [hg, blockPermEquiv_inv σ hσ, ← Matrix.permMatrix_mul, mul_inv_cancel,
        Matrix.permMatrix_one]
    rw [gl_inv_val, Matrix.inv_eq_left_inv hmul]

@[simp, grind =] theorem mem_blockPermSubgroup_iff {F : Type*} [Field F]
    {τ : List CanonicalRankOneType} {g : GL (BlockIdx τ) F} :
    g ∈ blockPermSubgroup F τ ↔
      ∃ (σ : Equiv.Perm (Fin τ.length)) (hσ : ∀ k, τ.get (σ k) = τ.get k),
        (g : Matrix _ _ F) = (blockPermEquiv σ hσ).permMatrix F := (Iff.rfl)

theorem permMatrix_apply_eq_one {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (π : Equiv.Perm ι) {i j : ι} (h : π i = j) : π.permMatrix R i j = 1 := by
  subst h; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem permMatrix_apply_eq_zero {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (π : Equiv.Perm ι) {i j : ι} (h : π i ≠ j) : π.permMatrix R i j = 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  exact ite_eq_right_iff.mpr fun hm ↦ (h (Option.some.inj (Option.mem_def.mp hm))).elim

theorem permMatrix_apply_eq {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (π : Equiv.Perm ι) (i j : ι) :
    π.permMatrix R i j = if π i = j then 1 else 0 := by
  split_ifs with h
  · exact permMatrix_apply_eq_one π h
  · exact permMatrix_apply_eq_zero π h

private theorem isBlockAutMatrix_cast {F : Type*} [Field F] {iRoot : F}
    {t₁ t₂ : CanonicalRankOneType} (ht : t₁ = t₂)
    (M : Matrix (Fin t₁.dim) (Fin t₁.dim) F) (hM : IsBlockAutMatrix F iRoot t₁ M) :
    IsBlockAutMatrix F iRoot t₂
      (Matrix.of fun i j : Fin t₂.dim ↦
        M (Fin.cast (by rw [ht]) i) (Fin.cast (by rw [ht]) j)) := by
  subst ht
  have hEq : (Matrix.of fun i j : Fin t₁.dim ↦ M (Fin.cast rfl i) (Fin.cast rfl j)) = M := by
    ext i j; rfl
  rwa [hEq]

private theorem conj_blockDiag_mem {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {p d : GL (BlockIdx τ) F}
    (hp : p ∈ blockPermSubgroup F τ) (hd : d ∈ blockDiagSubgroup F iRoot τ) :
    p * d * p⁻¹ ∈ blockDiagSubgroup F iRoot τ := by
  rcases hp with ⟨σ, hσ, hpM⟩; rcases hd with ⟨D, hdM, hAut⟩
  let π := blockPermEquiv σ hσ
  let πInv : Equiv.Perm (BlockIdx τ) := π⁻¹
  have hpInv : ((p⁻¹ : GL (BlockIdx τ) F) : Matrix _ _ F) = πInv.permMatrix F := by
    have hmul : πInv.permMatrix F * (p : Matrix _ _ F) = 1 := by
      rw [hpM, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
    rw [gl_inv_val, Matrix.inv_eq_left_inv hmul]
  let D' : ∀ k : Fin τ.length, Matrix (Fin (τ.get k).dim) (Fin (τ.get k).dim) F := fun k ↦
    Matrix.of fun i j ↦ D (σ k) (Fin.cast (by rw [hσ k]) i) (Fin.cast (by rw [hσ k]) j)
  refine ⟨D', ?_, fun k ↦ isBlockAutMatrix_cast (hσ k) (D (σ k)) (hAut (σ k))⟩
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  rw [Units.val_mul, Units.val_mul, hpM, hdM, hpInv, Matrix.mul_apply,
    Fintype.sum_eq_single (π ⟨k₂, i₂⟩)]
  · rw [permMatrix_apply_eq_one πInv (π.symm_apply_apply _), mul_one, Matrix.mul_apply,
      Fintype.sum_eq_single (π ⟨k₁, i₁⟩)]
    · rw [permMatrix_apply_eq_one π rfl, one_mul]
      have hπ (k : Fin τ.length) (i : Fin (τ.get k).dim) :
          π ⟨k, i⟩ = ⟨σ k, Fin.cast (by rw [hσ k]) i⟩ := rfl
      rw [hπ k₁ i₁, hπ k₂ i₂]
      by_cases hk : k₁ = k₂
      · subst hk; rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]; rfl
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk,
          Matrix.blockDiagonal'_apply_ne _ _ _ (σ.injective.ne hk)]
    · intro q hq; rw [permMatrix_apply_eq_zero π hq.symm, zero_mul]
  · intro q hq; rw [permMatrix_apply_eq_zero πInv
      (fun h ↦ hq (π.symm.injective (h.trans (π.symm_apply_apply _).symm))), mul_zero]

/-- The classification symmetry group `G(τ) = G_D(τ) · G_P(τ)` (Remark `\label{groups}`(ii)). -/
def traceGroup (F : Type*) [Field F] (iRoot : F) (τ : List CanonicalRankOneType) :
    Subgroup (GL (BlockIdx τ) F) where
  carrier := {g | ∃ d ∈ blockDiagSubgroup F iRoot τ, ∃ p ∈ blockPermSubgroup F τ, g = d * p}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨d₁, hd₁, p₁, hp₁, rfl⟩ ⟨d₂, hd₂, p₂, hp₂, rfl⟩
    refine ⟨d₁ * (p₁ * d₂ * p₁⁻¹), mul_mem hd₁ (conj_blockDiag_mem hp₁ hd₂), p₁ * p₂,
      mul_mem hp₁ hp₂, by group⟩
  inv_mem' := by
    rintro _ ⟨d, hd, p, hp, rfl⟩
    refine ⟨p⁻¹ * d⁻¹ * p, by simpa using conj_blockDiag_mem (inv_mem hp) (inv_mem hd),
      p⁻¹, inv_mem hp, by group⟩

theorem blockDiagSubgroup_le_traceGroup (F : Type*) [Field F] (iRoot : F)
    (τ : List CanonicalRankOneType) :
    blockDiagSubgroup F iRoot τ ≤ traceGroup F iRoot τ :=
  fun d hd ↦ ⟨d, hd, 1, one_mem _, (mul_one d).symm⟩

theorem blockPermSubgroup_le_traceGroup (F : Type*) [Field F] (iRoot : F)
    (τ : List CanonicalRankOneType) :
    blockPermSubgroup F τ ≤ traceGroup F iRoot τ :=
  fun p hp ↦ ⟨1, one_mem _, p, hp, (one_mul p).symm⟩

/-- Factorization property of `G(τ)` (Remark `\label{groups}`(ii)): every element of `G(τ)` is
a product `d * p` with `d ∈ G_D(τ)` and `p ∈ G_P(τ)`. -/
@[simp, grind =] theorem mem_traceGroup_iff {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {g : GL (BlockIdx τ) F} :
    g ∈ traceGroup F iRoot τ ↔
      ∃ d ∈ blockDiagSubgroup F iRoot τ, ∃ p ∈ blockPermSubgroup F τ, g = d * p := (Iff.rfl)

/-- Change-of-basis action `(g, M) ↦ g⁻¹ * M * g^{(2)}` (Remark `\label{groups}`(iii)). -/
noncomputable def traceAction {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (g : GL ι F) (M : Matrix ι ι F) : Matrix ι ι F :=
  (g : Matrix ι ι F)⁻¹ * M * hadamardSq (g : Matrix ι ι F)

theorem traceAction_def {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (g : GL ι F) (M : Matrix ι ι F) :
    traceAction g M = (g : Matrix ι ι F)⁻¹ * M * hadamardSq (g : Matrix ι ι F) := (rfl)

theorem traceAction_eq_inv_mul {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (g : GL ι F) (M : Matrix ι ι F) :
    traceAction g M = (g : Matrix ι ι F)⁻¹ * M * hadamardSq (g : Matrix ι ι F) := (rfl)

theorem traceAction_eq_gl_inv {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (g : GL ι F) (M : Matrix ι ι F) :
    traceAction g M = ((g⁻¹ : GL ι F) : Matrix ι ι F) * M * hadamardSq (g : Matrix ι ι F) := by
  rw [traceAction_def, gl_inv_val]

@[simp, grind =] theorem traceAction_one {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (M : Matrix ι ι F) : traceAction (1 : GL ι F) M = M := by
  have hsq1 : hadamardSq (1 : Matrix ι ι F) = 1 := by
    ext i j; rw [hadamardSq_apply]; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hinv1 : (1 : Matrix ι ι F)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  rw [traceAction_def, Units.val_one, hinv1, hsq1, Matrix.one_mul, Matrix.mul_one]

theorem ortho_weighted_of_mem_traceGroup {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hrep : HasRepeatedBlockCols M) {g : GL (BlockIdx τ) F} (hg : g ∈ traceGroup F iRoot τ)
    (r s : BlockIdx τ) (hrs : r ≠ s) (p : BlockIdx τ) :
    ∑ i : BlockIdx τ, M p i * ((g : Matrix _ _ F) i r * (g : Matrix _ _ F) i s) = 0 := by
  rcases hg with ⟨d, ⟨D, hdM, hAut⟩, u, ⟨σ, hσ, huM⟩, rfl⟩
  let π := blockPermEquiv σ hσ
  have hg_entry (i q : BlockIdx τ) :
      ((d * u : GL (BlockIdx τ) F) : Matrix _ _ F) i q =
        Matrix.blockDiagonal' D i (π.symm q) := by
    rw [Units.val_mul, hdM, huM, Matrix.mul_apply, Fintype.sum_eq_single (π.symm q)]
    · rw [permMatrix_apply_eq_one _ (π.apply_symm_apply q), mul_one]
    · intro x hx; rw [permMatrix_apply_eq_zero _
        (fun h ↦ hx (π.injective (h.trans (π.apply_symm_apply q).symm))), mul_zero]
  simp_rw [hg_entry]
  rcases hpr : π.symm r with ⟨kr, jr⟩
  rcases hps : π.symm s with ⟨ks, js⟩
  by_cases hk : kr = ks
  · subst hk
    have hne_j : jr ≠ js := fun h ↦ by
      subst h; exact hrs (π.symm.injective (hpr.trans hps.symm))
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_eq_single kr]
    · rcases (hAut kr).2 with ⟨lam, _, hDk⟩
      have hortho_D : ∑ j : Fin (τ.get kr).dim, D kr j jr * D kr j js = 0 := by
        have h := congrArg (fun N ↦ N jr js) hDk
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne hne_j, smul_zero] at h
        simpa [Matrix.transpose_apply] using h
      have hterm (j : Fin (τ.get kr).dim) :
          M p ⟨kr, j⟩ * (Matrix.blockDiagonal' D ⟨kr, j⟩ ⟨kr, jr⟩ *
            Matrix.blockDiagonal' D ⟨kr, j⟩ ⟨kr, js⟩) =
          M p ⟨kr, jr⟩ * (D kr j jr * D kr j js) := by
        rw [(hasRepeatedBlockCols_iff.mp hrep) p kr j jr, Matrix.blockDiagonal'_apply_eq,
          Matrix.blockDiagonal'_apply_eq]
      simp_rw [hterm, ← Finset.mul_sum, hortho_D, mul_zero]
    · intro k' hk'; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk', zero_mul, mul_zero]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i.1 = kr
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun h ↦ hk (hi.symm.trans h)), mul_zero,
        mul_zero]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hi, zero_mul, mul_zero]

private theorem gl_mul_inv {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (g₁ g₂ : GL ι F) :
    ((g₁ * g₂ : GL ι F) : Matrix ι ι F)⁻¹ = (g₂ : Matrix ι ι F)⁻¹ * (g₁ : Matrix ι ι F)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Units.val_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (g₁ : Matrix ι ι F)⁻¹,
    ← gl_inv_val g₁, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
    ← gl_inv_val g₂, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- Right-action composition law for `traceAction` on repeated-column block matrices:
`traceAction (g₁ * g₂) M = traceAction g₂ (traceAction g₁ M)` whenever `g₁ ∈ traceGroup`. -/
theorem traceAction_mul {F : Type*} [Field F] {iRoot : F} {τ : List CanonicalRankOneType}
    {M : Matrix (BlockIdx τ) (BlockIdx τ) F} (hrep : HasRepeatedBlockCols M)
    {g₁ : GL (BlockIdx τ) F} (hg₁ : g₁ ∈ traceGroup F iRoot τ) (g₂ : GL (BlockIdx τ) F) :
    traceAction (g₁ * g₂) M = traceAction g₂ (traceAction g₁ M) := by
  have hhad : M * hadamardSq ((g₁ * g₂ : GL (BlockIdx τ) F) : Matrix _ _ F) =
      M * hadamardSq (g₁ : Matrix _ _ F) * hadamardSq (g₂ : Matrix _ _ F) := by
    ext p q
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsq_exp (i : BlockIdx τ) :
        hadamardSq ((g₁ * g₂ : GL (BlockIdx τ) F) : Matrix _ _ F) i q =
          ∑ r : BlockIdx τ, ∑ s : BlockIdx τ,
            ((g₁ : Matrix _ _ F) i r * (g₁ : Matrix _ _ F) i s) *
              ((g₂ : Matrix _ _ F) r q * (g₂ : Matrix _ _ F) s q) := by
      rw [hadamardSq_apply, sq, Units.val_mul, Matrix.mul_apply]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hsq_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hadamardSq_apply, sq]; ring
    · intro s _ hsr
      have hpull : ∑ i : BlockIdx τ, M p i * (((g₁ : Matrix _ _ F) i r * (g₁ : Matrix _ _ F) i s) *
            ((g₂ : Matrix _ _ F) r q * (g₂ : Matrix _ _ F) s q)) =
          ((g₂ : Matrix _ _ F) r q * (g₂ : Matrix _ _ F) s q) *
            ∑ i : BlockIdx τ, M p i * ((g₁ : Matrix _ _ F) i r * (g₁ : Matrix _ _ F) i s) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hpull, ortho_weighted_of_mem_traceGroup hrep hg₁ r s hsr.symm p, mul_zero]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  rw [traceAction_def, traceAction_def, traceAction_def, gl_mul_inv]
  simp only [Matrix.mul_assoc, hhad]

end TraceGroup

end Papers.arxiv_2303_00862
