module

/- Source paper attribution (adapted work):
   Adapted from: Arpan Kanrar and Saikat Panja, "Cycle matrices: A combinatorial
   approach to the solutions of Quantum Yang-Baxter Equations",
   arXiv:2303.09398 (v1), https://arxiv.org/abs/2303.09398v1.
   Copyright (c) 2023 Arpan Kanrar, Saikat Panja. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_09398.Defs

/-!
# Cycle Matrices and Set-Theoretic Yang--Baxter Preliminaries

This module formalizes the foundational objects and Section 1--2 preliminaries of Arpan Kanrar and
Saikat Panja, *Cycle matrices: A combinatorial approach to the solutions of Quantum Yang-Baxter
Equations* (`arXiv:2303.09398v1`), building on `Papers.arxiv_2303_09398.Defs`:

- **Cycle set and Yang--Baxter bridges**: row/diagonal permutations (`CycleMatrix.rowPerm`,
  `CycleMatrix.diagPerm`), canonical equivalences with bundled non-degenerate cycle sets
  (`CycleMatrix.equivNondegenerateCycleSet`) and involutive non-degenerate Yang--Baxter solutions
  (`CycleMatrix.equivYBESolution`), and the $1$-indexed integer matrix embedding
  (`CycleMatrix.intMatrix`, `isIntCycleMatrix_iff_entrywise`).
- **Permutation cycle matrices, isomorphism, automorphisms, and structural classes**:
  `CycleMatrix.ofPerm`, `CycleMatrix.exists_diagPerm_eq`, `CycleMatrix.trivial`,
  `CycleMatrix.IsIsomorphic`, `CycleMatrix.Aut`, `CycleMatrix.IsAutPerm`,
  `CycleMatrix.IsPermutation`, `CycleMatrix.IsSquareFree`, `CycleMatrix.IsTranspose`,
  `CycleMatrix.transpose`, `CycleMatrix.IsIrretractable`, `CycleMatrix.IsRetractable`,
  `CycleMatrix.IsMultipermutationOfLevel`, `CycleMatrix.IsMultipermutation`,
  `CycleMatrix.multipermLevel`, and the non-isomorphic $4 \times 4$ witness `exampleFourSwap`.
- **Permutation groups, decomposability, and $2 \times 2$ block matrices**:
  `CycleMatrix.permGroup`, `CycleMatrix.rightPermGroup`, `CycleMatrix.IsIndecomposable`,
  `CycleMatrix.IsDecomposable`, orbit equality
  (`CycleMatrix.orbit_rightPermGroup_eq_orbit_permGroup`), equivalence of indecomposability with
  transitivity of `rightPermGroup`, equivalence of set decomposability with non-indecomposability
  and sub-solution restriction, and `CycleMatrix.blockMatrix2x2`.
-/

public section

namespace Papers.arxiv_2303_09398

open YangBaxter PaperLib.YangBaxter

namespace CycleMatrix

section Bridges

variable {n : ℕ}

/-- The $i$-th row of a cycle matrix packaged as a permutation of `Fin n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rowPerm (M : CycleMatrix n) (i : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (M i) (M.bijective_row i)

lemma rowPerm_def (M : CycleMatrix n) (i : Fin n) :
    M.rowPerm i = Equiv.ofBijective (M i) (M.bijective_row i) := rfl

@[simp, grind =] lemma rowPerm_apply (M : CycleMatrix n) (i j : Fin n) :
    M.rowPerm i j = M i j := rfl

/-- The diagonal $i \mapsto M_{i,i}$ of a cycle matrix packaged as a permutation of `Fin n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def diagPerm (M : CycleMatrix n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i ↦ M i i) M.bijective_diag

lemma diagPerm_def (M : CycleMatrix n) :
    M.diagPerm = Equiv.ofBijective (fun i ↦ M i i) M.bijective_diag := rfl

@[simp, grind =] lemma diagPerm_apply (M : CycleMatrix n) (i : Fin n) :
    M.diagPerm i = M i i := rfl

/-- The `CycleSet (Fin n)` structure induced by a cycle matrix `M`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def toCycleSet (M : CycleMatrix n) :
    CycleSet (Fin n) where
  sigma := M.rowPerm
  cycle_eq := M.cycle_eq

lemma toCycleSet_def (M : CycleMatrix n) : M.toCycleSet = ⟨M.rowPerm, M.cycle_eq⟩ := rfl

@[simp] lemma toCycleSet_sigma_eq_rowPerm (M : CycleMatrix n) (i : Fin n) :
    @CycleSet.sigma (Fin n) M.toCycleSet i = M.rowPerm i := rfl

lemma toCycleSet_sigma_apply (M : CycleMatrix n) (i j : Fin n) :
    @CycleSet.sigma (Fin n) M.toCycleSet i j = M i j := rfl

@[simp] lemma toCycleSet_sqMap_apply (M : CycleMatrix n) (i : Fin n) :
    @CycleSet.sqMap (Fin n) M.toCycleSet i = M i i := rfl

theorem isNondegenerate_toCycleSet (M : CycleMatrix n) :
    @CycleSet.IsNondegenerate (Fin n) M.toCycleSet :=
  @CycleSet.IsNondegenerate.mk (Fin n) M.toCycleSet M.bijective_diag

/-- The bundled `NondegenerateCycleSet (Fin n)` associated to a cycle matrix `M`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def toNondegenerateCycleSet (M : CycleMatrix n) :
    NondegenerateCycleSet (Fin n) where
  toCycleSet := M.toCycleSet
  bijective_sqMap := M.bijective_diag

lemma toNondegenerateCycleSet_def (M : CycleMatrix n) :
    M.toNondegenerateCycleSet = ⟨M.toCycleSet, M.bijective_diag⟩ := rfl

@[simp, grind =] lemma toNondegenerateCycleSet_toCycleSet (M : CycleMatrix n) :
    M.toNondegenerateCycleSet.toCycleSet = M.toCycleSet := rfl

/-- Construct a `CycleMatrix n` from a bundled `NondegenerateCycleSet (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
def ofNondegenerateCycleSet (cs : NondegenerateCycleSet (Fin n)) : CycleMatrix n where
  toMatrix := Matrix.of fun i j ↦ cs.sigma i j
  isCycleMatrix' :=
    (isCycleMatrix_iff_explicit _).mpr
      ⟨fun i ↦ (cs.sigma i).bijective, cs.cycle_eq, cs.bijective_sqMap⟩

lemma ofNondegenerateCycleSet_def (cs : NondegenerateCycleSet (Fin n)) :
    (ofNondegenerateCycleSet cs).toMatrix = Matrix.of fun i j ↦ cs.sigma i j := rfl

@[simp, grind =] lemma ofNondegenerateCycleSet_apply (cs : NondegenerateCycleSet (Fin n))
    (i j : Fin n) : ofNondegenerateCycleSet cs i j = cs.sigma i j := rfl

variable (n) in
/-- Equivalence between `CycleMatrix n` and the subtype of $n \times n$ matrices satisfying
`IsCycleMatrix`. -/
@[expose, nolint defsWithUnderscore]
def equivSubtype :
    CycleMatrix n ≃ {M : Matrix (Fin n) (Fin n) (Fin n) // IsCycleMatrix M} where
  toFun M := ⟨M.toMatrix, M.isCycleMatrix'⟩
  invFun M := ⟨M.1, M.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma equivSubtype_def (M : CycleMatrix n) :
    (equivSubtype n M : Matrix (Fin n) (Fin n) (Fin n)) = M.toMatrix := rfl

@[simp, grind =] lemma coe_equivSubtype_apply (M : CycleMatrix n) :
    (equivSubtype n M : Matrix (Fin n) (Fin n) (Fin n)) = M.toMatrix := rfl

@[simp, grind =] lemma equivSubtype_symm_apply
    (M : {A : Matrix (Fin n) (Fin n) (Fin n) // IsCycleMatrix A}) (i j : Fin n) :
    (equivSubtype n).symm M i j = M.1 i j := rfl

variable (n) in
/-- Canonical bijection between $n \times n$ cycle matrices and bundled non-degenerate cycle sets on
`Fin n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def equivNondegenerateCycleSet :
    CycleMatrix n ≃ NondegenerateCycleSet (Fin n) where
  toFun := toNondegenerateCycleSet
  invFun := ofNondegenerateCycleSet
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := NondegenerateCycleSet.ext (funext fun _ ↦ Equiv.ext fun _ ↦ rfl)

lemma equivNondegenerateCycleSet_def (M : CycleMatrix n) :
    equivNondegenerateCycleSet n M = M.toNondegenerateCycleSet := rfl

@[simp, grind =] lemma equivNondegenerateCycleSet_apply (M : CycleMatrix n) :
    equivNondegenerateCycleSet n M = M.toNondegenerateCycleSet := rfl

@[simp, grind =] lemma equivNondegenerateCycleSet_symm_apply
    (cs : NondegenerateCycleSet (Fin n)) :
    (equivNondegenerateCycleSet n).symm cs = ofNondegenerateCycleSet cs := rfl

/-- The bundled involutive non-degenerate Yang--Baxter solution on `Fin n` associated to `M`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def toYBESolution (M : CycleMatrix n) :
    InvolutiveNondegenerateYBESolution (Fin n) :=
  M.toNondegenerateCycleSet.toInvolutiveNondegenerateYBESolution

lemma toYBESolution_def (M : CycleMatrix n) :
    M.toYBESolution = M.toNondegenerateCycleSet.toInvolutiveNondegenerateYBESolution := rfl

@[simp, grind =] lemma toYBESolution_apply (M : CycleMatrix n) (i j : Fin n) :
    M.toYBESolution (i, j) = ((M.rowPerm i).symm j, M ((M.rowPerm i).symm j) i) := rfl

@[simp, grind =] lemma toYBESolution_leftPerm_apply (M : CycleMatrix n) (i j : Fin n) :
    M.toYBESolution.leftPerm i j = (M.rowPerm i).symm j := rfl

@[simp, grind =] lemma toYBESolution_rightPerm_apply (M : CycleMatrix n) (j i : Fin n) :
    M.toYBESolution.rightPerm j i = M ((M.rowPerm i).symm j) i := rfl

variable (n) in
/-- Canonical bijection between $n \times n$ cycle matrices and involutive non-degenerate
set-theoretic solutions of the Yang--Baxter equation on `Fin n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def equivYBESolution :
    CycleMatrix n ≃ InvolutiveNondegenerateYBESolution (Fin n) :=
  (equivNondegenerateCycleSet n).trans
    (NondegenerateCycleSet.equivInvolutiveNondegenerateYBE (Fin n))

lemma equivYBESolution_def (M : CycleMatrix n) :
    equivYBESolution n M = M.toYBESolution := rfl

@[simp, grind =] lemma equivYBESolution_apply (M : CycleMatrix n) :
    equivYBESolution n M = M.toYBESolution := rfl

@[simp, grind =] lemma equivYBESolution_symm_apply
    (r : InvolutiveNondegenerateYBESolution (Fin n)) :
    (equivYBESolution n).symm r = ofNondegenerateCycleSet r.toNondegenerateCycleSet := rfl

theorem intMatrix_entry_mem_Icc (M : CycleMatrix n) (i j : Fin n) :
    M.intMatrix i j ∈ Set.Icc (1 : ℤ) n := by
  rw [Set.mem_Icc, intMatrix_apply]
  have hlt := (M i j).isLt
  omega

theorem intMatrix_injective : Function.Injective (@CycleMatrix.intMatrix n) := by
  intro M₁ M₂ h
  refine ext fun i j ↦ Fin.ext ?_
  have hij : M₁.intMatrix i j = M₂.intMatrix i j := congr_fun (congr_fun h i) j
  simp only [intMatrix_apply] at hij
  exact Int.ofNat.inj (add_right_cancel hij)

end Bridges

end CycleMatrix

theorem CycleMatrix.isIntCycleMatrix_intMatrix {n : ℕ} (M : CycleMatrix n) :
    IsIntCycleMatrix n M.intMatrix :=
  ⟨M, rfl⟩

/-- Entrywise characterization of `IsIntCycleMatrix`: an $n \times n$ integer matrix $A$ is a
$1$-indexed cycle matrix iff all entries lie in $[1, n]$, every row is injective, the $1$-indexed
cycloid identity holds, and the diagonal map is injective. -/
theorem isIntCycleMatrix_iff_entrywise {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsIntCycleMatrix n A ↔
      (∀ i j, 1 ≤ A i j ∧ A i j ≤ n) ∧
        (∀ i, Function.Injective (A i)) ∧
          (∀ i j k i₁ j₁ k₁ k₂ : Fin n,
            (i₁ : ℤ) + 1 = A i j → (j₁ : ℤ) + 1 = A j i →
              (k₁ : ℤ) + 1 = A i k → (k₂ : ℤ) + 1 = A j k →
                A i₁ k₁ = A j₁ k₂) ∧
            Function.Injective (fun i ↦ A i i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨M, rfl⟩
    refine ⟨fun i j ↦ M.intMatrix_entry_mem_Icc i j, fun i j₁ j₂ h ↦ ?_,
      fun i j k i₁ j₁ k₁ k₂ hi₁ hj₁ hk₁ hk₂ ↦ ?_, fun i₁ i₂ h ↦ ?_⟩
    · simp only [CycleMatrix.intMatrix_apply] at h
      exact (M.bijective_row i).1 (Fin.ext (Int.ofNat.inj (add_right_cancel h)))
    · simp only [CycleMatrix.intMatrix_apply] at hi₁ hj₁ hk₁ hk₂ ⊢
      have hi₁' : i₁ = M i j := Fin.ext (by omega)
      have hj₁' : j₁ = M j i := Fin.ext (by omega)
      have hk₁' : k₁ = M i k := Fin.ext (by omega)
      have hk₂' : k₂ = M j k := Fin.ext (by omega)
      rw [hi₁', hj₁', hk₁', hk₂', M.cycle_eq i j k]
    · simp only [CycleMatrix.intMatrix_apply] at h
      exact M.bijective_diag.1 (Fin.ext (Int.ofNat.inj (add_right_cancel h)))
  · rintro ⟨hbound, hrow, hcyc, hdiag⟩
    let M₀ : Matrix (Fin n) (Fin n) (Fin n) :=
      Matrix.of fun i j ↦ ⟨(A i j - 1).toNat, by have := hbound i j; omega⟩
    have hM₀_val : ∀ i j, ((M₀ i j : ℕ) : ℤ) + 1 = A i j := fun i j ↦ by
      have := hbound i j
      simp only [M₀, Matrix.of_apply]
      omega
    have hcycM : IsCycleMatrix M₀ := (isCycleMatrix_iff_explicit M₀).mpr
      ⟨fun i ↦ Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ hrow i <| by
        rw [← hM₀_val i j₁, ← hM₀_val i j₂, h],
      fun i j k ↦ Fin.ext <| by
        have hA := hcyc i j k (M₀ i j) (M₀ j i) (M₀ i k) (M₀ j k)
          (hM₀_val i j) (hM₀_val j i) (hM₀_val i k) (hM₀_val j k)
        rw [← hM₀_val (M₀ i j) (M₀ i k), ← hM₀_val (M₀ j i) (M₀ j k)] at hA
        omega,
      Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦ hdiag <| by
        change A i₁ i₁ = A i₂ i₂
        rw [← hM₀_val i₁ i₁, ← hM₀_val i₂ i₂, h]⟩
    exact ⟨⟨M₀, hcycM⟩, Matrix.ext fun i j ↦ hM₀_val i j⟩

namespace CycleMatrix

section PermAndIso

variable {n : ℕ}

/-- The permutation cycle matrix associated to $\sigma \in \mathrm{Sym}(\mathrm{Fin}\,n)$, whose
rows are all identically equal to $\sigma$. -/
@[expose, nolint defsWithUnderscore]
def ofPerm (σ : Equiv.Perm (Fin n)) : CycleMatrix n where
  toMatrix := Matrix.of fun _ j ↦ σ j
  isCycleMatrix' :=
    (isCycleMatrix_iff_explicit _).mpr ⟨fun _ ↦ σ.bijective, fun _ _ _ ↦ rfl, σ.bijective⟩

lemma ofPerm_def (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).toMatrix = Matrix.of fun _ j ↦ σ j := rfl

@[simp, grind =] lemma ofPerm_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ofPerm σ i j = σ j := rfl

@[simp, grind =] theorem rowPerm_ofPerm (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (ofPerm σ).rowPerm i = σ :=
  Equiv.ext fun _ ↦ rfl

@[simp, grind =] theorem diagPerm_ofPerm (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).diagPerm = σ :=
  Equiv.ext fun _ ↦ rfl

@[simp, grind =] theorem toCycleSet_ofPerm (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).toCycleSet = CycleSet.ofPerm σ :=
  CycleSet.ext fun _ _ ↦ rfl

/-- Injectivity of `CycleMatrix.ofPerm` for every $n \in \mathbb{N}$ (including $n = 0$). -/
theorem ofPerm_injective : Function.Injective (@CycleMatrix.ofPerm n) := by
  intro σ₁ σ₂ h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim σ₁ σ₂
  · refine Equiv.ext fun j ↦ ?_
    change ofPerm σ₁ ⟨0, hn⟩ j = ofPerm σ₂ ⟨0, hn⟩ j
    rw [h]

/-- Every permutation $\sigma \in \mathrm{Sym}(\mathrm{Fin}\,n)$ arises as the diagonal permutation
of some $n \times n$ cycle matrix. -/
theorem exists_diagPerm_eq (σ : Equiv.Perm (Fin n)) :
    ∃ M : CycleMatrix n, M.diagPerm = σ :=
  ⟨ofPerm σ, diagPerm_ofPerm σ⟩

variable (n) in
/-- The trivial $n \times n$ cycle matrix `ofPerm 1` with $M_{i,j} = j$. -/
@[expose, nolint defsWithUnderscore]
def trivial : CycleMatrix n := ofPerm 1

lemma trivial_def : trivial n = ofPerm 1 := rfl

@[nolint defsWithUnderscore]
instance instInhabited : Inhabited (CycleMatrix n) := ⟨trivial n⟩

@[simp, grind =] lemma trivial_apply (i j : Fin n) : trivial n i j = j := rfl

@[simp, grind =] theorem rowPerm_trivial (i : Fin n) : (trivial n).rowPerm i = 1 :=
  Equiv.ext fun _ ↦ rfl

@[simp, grind =] theorem diagPerm_trivial : (trivial n).diagPerm = 1 :=
  Equiv.ext fun _ ↦ rfl

@[simp, grind =] theorem toCycleSet_trivial :
    (trivial n).toCycleSet = CycleSet.trivial (Fin n) :=
  CycleSet.ext fun _ _ ↦ rfl

/-- Two $n \times n$ cycle matrices are isomorphic if their associated cycle sets on `Fin n` are
isomorphic. -/
@[expose, nolint defsWithUnderscore]
def IsIsomorphic (M₁ M₂ : CycleMatrix n) : Prop :=
  Nonempty (@CycleSetEquiv (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet)

lemma isIsomorphic_def (M₁ M₂ : CycleMatrix n) :
    M₁.IsIsomorphic M₂ =
      Nonempty (@CycleSetEquiv (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet) := rfl

@[simp, grind =] lemma isIsomorphic_iff (M₁ M₂ : CycleMatrix n) :
    M₁.IsIsomorphic M₂ ↔
      Nonempty (@CycleSetEquiv (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet) := Iff.rfl

/-- Permutation conjugation criterion for `CycleMatrix.IsIsomorphic`. -/
theorem isIsomorphic_iff_exists_perm (M₁ M₂ : CycleMatrix n) :
    M₁.IsIsomorphic M₂ ↔
      ∃ α : Equiv.Perm (Fin n), ∀ i j : Fin n, α (M₁ i j) = M₂ (α i) (α j) :=
  ⟨fun ⟨e⟩ ↦ ⟨@CycleSetEquiv.toEquiv (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet e,
      @CycleSetEquiv.map_sigma' (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet e⟩,
    fun ⟨α, hα⟩ ↦ ⟨@CycleSetEquiv.mk (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet α hα⟩⟩

theorem IsIsomorphic.refl (M : CycleMatrix n) : M.IsIsomorphic M :=
  ⟨@CycleSetEquiv.refl (Fin n) M.toCycleSet⟩

theorem IsIsomorphic.symm {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂) :
    M₂.IsIsomorphic M₁ :=
  h.map fun e ↦ @CycleSetEquiv.symm (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet e

theorem IsIsomorphic.trans {M₁ M₂ M₃ : CycleMatrix n}
    (h₁₂ : M₁.IsIsomorphic M₂) (h₂₃ : M₂.IsIsomorphic M₃) : M₁.IsIsomorphic M₃ := by
  obtain ⟨e₁⟩ := h₁₂
  obtain ⟨e₂⟩ := h₂₃
  exact ⟨@CycleSetEquiv.trans (Fin n) (Fin n) (Fin n)
    M₁.toCycleSet M₂.toCycleSet M₃.toCycleSet e₁ e₂⟩

variable (n) in
/-- Equivalence relation (`Setoid`) of cycle matrix isomorphism on `CycleMatrix n`. -/
@[expose, nolint defsWithUnderscore]
def isoSetoid : Setoid (CycleMatrix n) where
  r := IsIsomorphic
  iseqv := ⟨IsIsomorphic.refl, IsIsomorphic.symm, IsIsomorphic.trans⟩

lemma isoSetoid_def : (isoSetoid n).r = IsIsomorphic := rfl

@[simp, grind =] lemma isoSetoid_rel (M₁ M₂ : CycleMatrix n) :
    isoSetoid n M₁ M₂ ↔ M₁.IsIsomorphic M₂ := Iff.rfl

/-- The automorphism group $\mathrm{Aut}(M)$ of a cycle matrix `M`. -/
@[nolint defsWithUnderscore]
abbrev Aut (M : CycleMatrix n) : Type := @CycleSetAut (Fin n) M.toCycleSet

/-- Predicate that $\alpha \in \mathrm{Sym}(\mathrm{Fin}\,n)$ is an automorphism of `M`. -/
@[expose, nolint defsWithUnderscore]
def IsAutPerm (M : CycleMatrix n) (α : Equiv.Perm (Fin n)) : Prop :=
  @CycleSet.IsAutPerm (Fin n) M.toCycleSet α

lemma isAutPerm_def (M : CycleMatrix n) (α : Equiv.Perm (Fin n)) :
    M.IsAutPerm α = @CycleSet.IsAutPerm (Fin n) M.toCycleSet α := rfl

@[simp, grind =] theorem isAutPerm_iff (M : CycleMatrix n) (α : Equiv.Perm (Fin n)) :
    M.IsAutPerm α ↔ ∀ i j : Fin n, α (M i j) = M (α i) (α j) := Iff.rfl

end PermAndIso

section StructuralPredicates

variable {n : ℕ}

/-- Predicate that a cycle matrix `M : CycleMatrix n` is a permutation cycle matrix (all rows
coincide with a single permutation). -/
@[expose, nolint defsWithUnderscore]
def IsPermutation (M : CycleMatrix n) : Prop :=
  @CycleSet.IsPermutation (Fin n) M.toCycleSet

lemma isPermutation_def (M : CycleMatrix n) :
    M.IsPermutation = @CycleSet.IsPermutation (Fin n) M.toCycleSet := rfl

@[simp, grind =] lemma isPermutation_iff (M : CycleMatrix n) :
    M.IsPermutation ↔ @CycleSet.IsPermutation (Fin n) M.toCycleSet := Iff.rfl

theorem isPermutation_iff_exists_ofPerm (M : CycleMatrix n) :
    M.IsPermutation ↔ ∃ σ : Equiv.Perm (Fin n), M = ofPerm σ := by
  rw [isPermutation_iff, @CycleSet.isPermutation_iff (Fin n) M.toCycleSet]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, ext fun i j ↦ Equiv.congr_fun (hσ i) j⟩,
    fun ⟨σ, hM⟩ ↦ ⟨σ, fun i ↦ hM ▸ Equiv.ext fun _ ↦ rfl⟩⟩

theorem isPermutation_ofPerm (σ : Equiv.Perm (Fin n)) : (ofPerm σ).IsPermutation :=
  (isPermutation_iff_exists_ofPerm (ofPerm σ)).mpr ⟨σ, rfl⟩

theorem IsIsomorphic.isPermutation_iff {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂) :
    M₁.IsPermutation ↔ M₂.IsPermutation :=
  let ⟨e⟩ := h; @CycleSetEquiv.isPermutation_iff (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet e

/-- Predicate that a cycle matrix `M : CycleMatrix n` is square-free ($M_{i,i} = i$ for all $i$). -/
@[expose, nolint defsWithUnderscore]
def IsSquareFree (M : CycleMatrix n) : Prop :=
  @CycleSet.IsSquareFree (Fin n) M.toCycleSet

lemma isSquareFree_def (M : CycleMatrix n) :
    M.IsSquareFree = @CycleSet.IsSquareFree (Fin n) M.toCycleSet := rfl

@[simp, grind =] lemma isSquareFree_iff (M : CycleMatrix n) :
    M.IsSquareFree ↔ @CycleSet.IsSquareFree (Fin n) M.toCycleSet := Iff.rfl

theorem isSquareFree_iff_diag_eq (M : CycleMatrix n) :
    M.IsSquareFree ↔ ∀ i : Fin n, M i i = i :=
  @CycleSet.isSquareFree_iff (Fin n) M.toCycleSet

theorem IsIsomorphic.isSquareFree_iff {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂) :
    M₁.IsSquareFree ↔ M₂.IsSquareFree :=
  let ⟨e⟩ := h; @CycleSetEquiv.isSquareFree_iff (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet e

/-- Predicate that a cycle matrix `M : CycleMatrix n` is a transpose cycle matrix (its transpose
is also a cycle matrix). -/
@[expose, nolint defsWithUnderscore]
def IsTranspose (M : CycleMatrix n) : Prop :=
  @CycleSet.IsTranspose (Fin n) M.toCycleSet

lemma isTranspose_def (M : CycleMatrix n) :
    M.IsTranspose = @CycleSet.IsTranspose (Fin n) M.toCycleSet := rfl

@[simp, grind =] lemma isTranspose_iff (M : CycleMatrix n) :
    M.IsTranspose ↔ @CycleSet.IsTranspose (Fin n) M.toCycleSet := Iff.rfl

theorem isTranspose_iff_toMatrix_transpose (M : CycleMatrix n) :
    M.IsTranspose ↔ IsCycleMatrix M.toMatrix.transpose := by
  rw [isTranspose_iff, @CycleSet.isTranspose_iff (Fin n) M.toCycleSet,
    isCycleMatrix_iff_explicit]
  exact ⟨fun ⟨hcol, hcyc⟩ ↦ ⟨hcol, hcyc, M.bijective_diag⟩,
    fun ⟨hcol, hcyc, _⟩ ↦ ⟨hcol, hcyc⟩⟩

/-- The transpose cycle matrix `Mᵀ` associated to a proof `h : M.IsTranspose`. -/
@[expose, nolint defsWithUnderscore]
def transpose (M : CycleMatrix n) (h : M.IsTranspose) : CycleMatrix n :=
  ⟨M.toMatrix.transpose, M.isTranspose_iff_toMatrix_transpose.mp h⟩

lemma transpose_def (M : CycleMatrix n) (h : M.IsTranspose) :
    (M.transpose h).toMatrix = M.toMatrix.transpose := rfl

@[simp, grind =] lemma transpose_apply (M : CycleMatrix n) (h : M.IsTranspose) (i j : Fin n) :
    M.transpose h i j = M j i := rfl

@[simp, grind =] theorem toCycleSet_transpose (M : CycleMatrix n) (h : M.IsTranspose) :
    (M.transpose h).toCycleSet = @CycleSet.transpose (Fin n) M.toCycleSet h :=
  CycleSet.ext fun _ _ ↦ rfl

theorem isTranspose_transpose (M : CycleMatrix n) (h : M.IsTranspose) :
    (M.transpose h).IsTranspose := by
  rw [isTranspose_iff_toMatrix_transpose, transpose_def, Matrix.transpose_transpose]
  exact M.isCycleMatrix

theorem IsIsomorphic.isTranspose_iff {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂) :
    M₁.IsTranspose ↔ M₂.IsTranspose :=
  let ⟨e⟩ := h; @CycleSetEquiv.isTranspose_iff (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet e

/-- Predicate that a cycle matrix `M : CycleMatrix n` is irretractable (all rows are distinct). -/
@[expose, nolint defsWithUnderscore]
def IsIrretractable (M : CycleMatrix n) : Prop :=
  @CycleSet.IsIrretractable (Fin n) M.toCycleSet

lemma isIrretractable_def (M : CycleMatrix n) :
    M.IsIrretractable = @CycleSet.IsIrretractable (Fin n) M.toCycleSet := rfl

@[simp, grind =] lemma isIrretractable_iff (M : CycleMatrix n) :
    M.IsIrretractable ↔ @CycleSet.IsIrretractable (Fin n) M.toCycleSet := Iff.rfl

theorem IsTranspose.isIrretractable {M : CycleMatrix n} (h : M.IsTranspose) :
    M.IsIrretractable :=
  (@CycleSet.isIrretractable_iff (Fin n) M.toCycleSet).mpr
    (@CycleSet.IsTranspose.injective_sigma (Fin n) M.toCycleSet h)

theorem IsIsomorphic.isIrretractable_iff {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂) :
    M₁.IsIrretractable ↔ M₂.IsIrretractable :=
  let ⟨e⟩ := h; @CycleSetEquiv.isIrretractable_iff (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet e

/-- Predicate that a cycle matrix `M : CycleMatrix n` is retractable (two distinct rows agree). -/
@[expose, nolint defsWithUnderscore]
def IsRetractable (M : CycleMatrix n) : Prop :=
  @CycleSet.IsRetractable (Fin n) M.toCycleSet

lemma isRetractable_def (M : CycleMatrix n) :
    M.IsRetractable = @CycleSet.IsRetractable (Fin n) M.toCycleSet := rfl

@[simp, grind =] lemma isRetractable_iff (M : CycleMatrix n) :
    M.IsRetractable ↔ @CycleSet.IsRetractable (Fin n) M.toCycleSet := Iff.rfl

theorem IsIsomorphic.isRetractable_iff {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂) :
    M₁.IsRetractable ↔ M₂.IsRetractable :=
  let ⟨e⟩ := h; @CycleSetEquiv.isRetractable_iff (Fin n) (Fin n) M₁.toCycleSet M₂.toCycleSet e

/-- Predicate that a cycle matrix `M : CycleMatrix n` is a multipermutation solution of exact
level `r`. -/
@[expose, nolint defsWithUnderscore]
def IsMultipermutationOfLevel (M : CycleMatrix n) (r : ℕ) : Prop :=
  @CycleSet.IsMultipermutationOfLevel (Fin n) M.toCycleSet inferInstance r

lemma isMultipermutationOfLevel_def (M : CycleMatrix n) (r : ℕ) :
    M.IsMultipermutationOfLevel r =
      @CycleSet.IsMultipermutationOfLevel (Fin n) M.toCycleSet inferInstance r := rfl

@[simp, grind =] lemma isMultipermutationOfLevel_iff (M : CycleMatrix n) (r : ℕ) :
    M.IsMultipermutationOfLevel r ↔
      @CycleSet.IsMultipermutationOfLevel (Fin n) M.toCycleSet inferInstance r := Iff.rfl

theorem IsIsomorphic.isMultipermutationOfLevel_iff {M₁ M₂ : CycleMatrix n}
    (h : M₁.IsIsomorphic M₂) (r : ℕ) :
    M₁.IsMultipermutationOfLevel r ↔ M₂.IsMultipermutationOfLevel r :=
  let ⟨e⟩ := h
  @CycleSet.isMultipermutationOfLevel_congr (Fin n) (Fin n)
    M₁.toCycleSet inferInstance M₂.toCycleSet inferInstance e r

/-- Predicate that a cycle matrix `M : CycleMatrix n` is a multipermutation solution (some iterated
retraction is a subsingleton). -/
@[expose, nolint defsWithUnderscore]
def IsMultipermutation (M : CycleMatrix n) : Prop :=
  @CycleSet.IsMultipermutation (Fin n) M.toCycleSet inferInstance

lemma isMultipermutation_def (M : CycleMatrix n) :
    M.IsMultipermutation = @CycleSet.IsMultipermutation (Fin n) M.toCycleSet inferInstance := rfl

@[simp, grind =] lemma isMultipermutation_iff (M : CycleMatrix n) :
    M.IsMultipermutation ↔
      @CycleSet.IsMultipermutation (Fin n) M.toCycleSet inferInstance := Iff.rfl

theorem IsIsomorphic.isMultipermutation_iff {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂) :
    M₁.IsMultipermutation ↔ M₂.IsMultipermutation :=
  let ⟨e⟩ := h
  @CycleSet.isMultipermutation_congr (Fin n) (Fin n)
    M₁.toCycleSet inferInstance M₂.toCycleSet inferInstance e

/-- The multipermutation level of a cycle matrix `M : CycleMatrix n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def multipermLevel (M : CycleMatrix n) : ℕ :=
  @CycleSet.multipermLevel (Fin n) M.toCycleSet inferInstance

lemma multipermLevel_def (M : CycleMatrix n) :
    M.multipermLevel = @CycleSet.multipermLevel (Fin n) M.toCycleSet inferInstance := rfl

@[simp, grind =] lemma multipermLevel_eq (M : CycleMatrix n) :
    M.multipermLevel = @CycleSet.multipermLevel (Fin n) M.toCycleSet inferInstance := rfl

theorem IsIsomorphic.multipermLevel_eq {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂) :
    M₁.multipermLevel = M₂.multipermLevel :=
  let ⟨e⟩ := h
  @CycleSet.multipermLevel_congr (Fin n) (Fin n)
    M₁.toCycleSet inferInstance M₂.toCycleSet inferInstance e

/-- Concrete $4 \times 4$ cycle matrix with first three rows equal to the identity and fourth row
equal to the transposition $(1\;2)$ on `Fin 4` ($1$-indexed $(2\;3)$ on $U_4$). -/
@[expose, nolint defsWithUnderscore]
def exampleFourSwap : CycleMatrix 4 where
  toMatrix := Matrix.of fun i j : Fin 4 ↦ if i = 3 then Equiv.swap 1 2 j else j
  isCycleMatrix' := by decide

lemma exampleFourSwap_def :
    exampleFourSwap.toMatrix =
      Matrix.of fun i j : Fin 4 ↦ if i = 3 then Equiv.swap 1 2 j else j := rfl

/-- Explicit $1$-indexed integer matrix verification for `exampleFourSwap` (Example 2.2). -/
theorem exampleFourSwap_intMatrix_eq :
    exampleFourSwap.intMatrix =
      Matrix.of ![![1, 2, 3, 4], ![1, 2, 3, 4], ![1, 2, 3, 4], ![1, 3, 2, 4]] := by decide

/-- The two $4 \times 4$ cycle matrices `trivial 4` and `exampleFourSwap` are non-isomorphic. -/
theorem not_isIsomorphic_trivial_exampleFourSwap :
    ¬ (trivial 4).IsIsomorphic exampleFourSwap := by
  intro h
  have hp : exampleFourSwap.IsPermutation :=
    (h.isPermutation_iff).mp (isPermutation_ofPerm 1)
  obtain ⟨σ, hσ⟩ := (isPermutation_iff_exists_ofPerm exampleFourSwap).mp hp
  have h0 : exampleFourSwap 0 1 = σ 1 := congr_arg (fun M : CycleMatrix 4 ↦ M 0 1) hσ
  have h3 : exampleFourSwap 3 1 = σ 1 := congr_arg (fun M : CycleMatrix 4 ↦ M 3 1) hσ
  have h03 : exampleFourSwap 0 1 = exampleFourSwap 3 1 := h0.trans h3.symm
  exact absurd h03 (by decide)

end StructuralPredicates

section Decomposability

variable {n : ℕ}

/-- The cycle set permutation group $\langle \sigma_i \mid i \in \mathrm{Fin}\,n \rangle$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def permGroup (M : CycleMatrix n) : Subgroup (Equiv.Perm (Fin n)) :=
  @CycleSet.permGroup (Fin n) M.toCycleSet

lemma permGroup_def (M : CycleMatrix n) :
    M.permGroup = @CycleSet.permGroup (Fin n) M.toCycleSet := rfl

theorem rowPerm_mem_permGroup (M : CycleMatrix n) (i : Fin n) :
    M.rowPerm i ∈ M.permGroup :=
  @CycleSet.sigma_mem_permGroup (Fin n) M.toCycleSet i

/-- The right-component Yang--Baxter permutation group
$\mathcal{G} = \langle f_y \mid y \in \mathrm{Fin}\,n \rangle$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rightPermGroup (M : CycleMatrix n) : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure (Set.range M.toYBESolution.rightPerm)

lemma rightPermGroup_def (M : CycleMatrix n) :
    M.rightPermGroup = Subgroup.closure (Set.range M.toYBESolution.rightPerm) := rfl

theorem rightPerm_mem_rightPermGroup (M : CycleMatrix n) (y : Fin n) :
    M.toYBESolution.rightPerm y ∈ M.rightPermGroup :=
  Subgroup.subset_closure ⟨y, rfl⟩

/-- Predicate that a cycle matrix `M : CycleMatrix n` is indecomposable ($n > 0$ and the
permutation group acts pretransitively). -/
@[expose, nolint defsWithUnderscore]
def IsIndecomposable (M : CycleMatrix n) : Prop :=
  @CycleSet.IsIndecomposable (Fin n) M.toCycleSet

lemma isIndecomposable_def (M : CycleMatrix n) :
    M.IsIndecomposable = @CycleSet.IsIndecomposable (Fin n) M.toCycleSet := rfl

@[simp, grind =] lemma isIndecomposable_iff (M : CycleMatrix n) :
    M.IsIndecomposable ↔ @CycleSet.IsIndecomposable (Fin n) M.toCycleSet := Iff.rfl

theorem IsIsomorphic.isIndecomposable_iff {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂) :
    M₁.IsIndecomposable ↔ M₂.IsIndecomposable := by
  obtain ⟨e⟩ := h
  exact @CycleSet.isIndecomposable_congr (Fin n) M₁.toCycleSet (Fin n) M₂.toCycleSet e

/-- Predicate that a cycle matrix `M` is decomposable: `Fin n` admits a partition into two nonempty
disjoint subsets $X_1, X_2$ each closed under `M.toYBESolution` on $X_i \times X_i$. -/
@[expose, nolint defsWithUnderscore]
def IsDecomposable (M : CycleMatrix n) : Prop :=
  ∃ X₁ X₂ : Set (Fin n),
    X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧
      (∀ x ∈ X₁, ∀ y ∈ X₁, M.toYBESolution (x, y) ∈ X₁ ×ˢ X₁) ∧
      (∀ x ∈ X₂, ∀ y ∈ X₂, M.toYBESolution (x, y) ∈ X₂ ×ˢ X₂)

lemma isDecomposable_def (M : CycleMatrix n) :
    M.IsDecomposable = (∃ X₁ X₂ : Set (Fin n),
      X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧
        (∀ x ∈ X₁, ∀ y ∈ X₁, M.toYBESolution (x, y) ∈ X₁ ×ˢ X₁) ∧
        (∀ x ∈ X₂, ∀ y ∈ X₂, M.toYBESolution (x, y) ∈ X₂ ×ˢ X₂)) := rfl

@[simp, grind =] lemma isDecomposable_iff (M : CycleMatrix n) :
    M.IsDecomposable ↔ ∃ X₁ X₂ : Set (Fin n),
      X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧
        (∀ x ∈ X₁, ∀ y ∈ X₁, M.toYBESolution (x, y) ∈ X₁ ×ˢ X₁) ∧
        (∀ x ∈ X₂, ∀ y ∈ X₂, M.toYBESolution (x, y) ∈ X₂ ×ˢ X₂) := Iff.rfl

private lemma symm_mem_of_mapsTo {g : Equiv.Perm (Fin n)} {U : Set (Fin n)}
    (hU : ∀ a ∈ U, g a ∈ U) {b : Fin n} (hb : b ∈ U) : g⁻¹ b ∈ U := by
  let f : U → U := fun a ↦ ⟨g a.1, hU a.1 a.2⟩
  have hsurj : Function.Surjective f :=
    Finite.injective_iff_surjective.mp fun a₁ a₂ h ↦
      Subtype.ext (g.injective (congr_arg Subtype.val h))
  obtain ⟨⟨a, ha⟩, hab⟩ := hsurj ⟨b, hb⟩
  have hga : g a = b := congr_arg Subtype.val hab
  change g.symm b ∈ U
  rw [← hga, g.symm_apply_apply]
  exact ha

private lemma closure_mem_of_mapsTo {S : Set (Equiv.Perm (Fin n))} {U : Set (Fin n)}
    (hS : ∀ s ∈ S, ∀ a ∈ U, s a ∈ U) {g : Equiv.Perm (Fin n)}
    (hg : g ∈ Subgroup.closure S) {a : Fin n} (ha : a ∈ U) : g a ∈ U :=
  Subgroup.closure_induction
    (fun s hs _ hb ↦ hS s hs _ hb)
    (fun _ hb ↦ hb)
    (fun _ _ _ _ ih₁ ih₂ b hb ↦ ih₁ _ (ih₂ b hb))
    (fun _ _ ih _ hb ↦ symm_mem_of_mapsTo ih hb)
    hg a ha

/-- For every cycle matrix `M` and every $x \in \mathrm{Fin}\,n$, the orbit of $x$ under the
right-component Yang--Baxter group `M.rightPermGroup` coincides with its orbit under the row
permutation group `M.permGroup`. -/
theorem orbit_rightPermGroup_eq_orbit_permGroup (M : CycleMatrix n) (x : Fin n) :
    MulAction.orbit M.rightPermGroup x = MulAction.orbit M.permGroup x := by
  ext y
  refine ⟨fun ⟨⟨g, hg⟩, hgy⟩ ↦ ?_, fun ⟨⟨g, hg⟩, hgy⟩ ↦ ?_⟩
  · rw [← hgy]
    refine closure_mem_of_mapsTo ?_ hg (MulAction.mem_orbit_self x)
    rintro _ ⟨z, rfl⟩ _ ⟨h, rfl⟩
    let u := (M.rowPerm (h • x)).symm z
    exact ⟨⟨M.rowPerm u, M.rowPerm_mem_permGroup u⟩ * h, by
      simp only [mul_smul, Subgroup.mk_smul, Equiv.Perm.smul_def,
        toYBESolution_rightPerm_apply, rowPerm_apply, u]⟩
  · rw [← hgy]
    have hg' : g ∈ Subgroup.closure (Set.range M.rowPerm) := hg
    refine closure_mem_of_mapsTo ?_ hg' (MulAction.mem_orbit_self x)
    rintro _ ⟨z, rfl⟩ _ ⟨h, rfl⟩
    let w := M.rowPerm (h • x) z
    refine ⟨⟨M.toYBESolution.rightPerm w, M.rightPerm_mem_rightPermGroup w⟩ * h, ?_⟩
    change M.toYBESolution.rightPerm (M.rowPerm (h • x) z) (h • x) = M.rowPerm z (h • x)
    rw [toYBESolution_rightPerm_apply, Equiv.symm_apply_apply, rowPerm_apply]

/-- For $0 < n$, a cycle matrix `M : CycleMatrix n` is indecomposable if and only if its
right-component Yang--Baxter permutation group `M.rightPermGroup` acts pretransitively on
`Fin n`. -/
theorem isIndecomposable_iff_pretransitive_rightPermGroup (hn : 0 < n) (M : CycleMatrix n) :
    M.IsIndecomposable ↔ MulAction.IsPretransitive M.rightPermGroup (Fin n) := by
  rw [isIndecomposable_iff, @CycleSet.isIndecomposable_iff (Fin n) M.toCycleSet,
    and_iff_right ⟨⟨0, hn⟩⟩, ← permGroup_def]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · rw [← MulAction.mem_orbit_iff, orbit_rightPermGroup_eq_orbit_permGroup]
    exact h.exists_smul_eq x y
  · rw [← MulAction.mem_orbit_iff, ← orbit_rightPermGroup_eq_orbit_permGroup]
    exact h.exists_smul_eq x y

/-- For $0 < n$, a cycle matrix `M : CycleMatrix n` is decomposable if and only if it is not
indecomposable. -/
theorem isDecomposable_iff_not_isIndecomposable (hn : 0 < n) (M : CycleMatrix n) :
    M.IsDecomposable ↔ ¬ M.IsIndecomposable := by
  refine ⟨fun ⟨X₁, X₂, hX₁, hX₂, hdisj, huniv, hR₁, hR₂⟩ hind ↦ ?_, fun hnot ↦ ?_⟩
  · have hrow : ∀ z : Fin n, ∀ a ∈ X₁, M.rowPerm z a ∈ X₁ := by
      intro z a ha
      by_cases hz : z ∈ X₁
      · refine symm_mem_of_mapsTo (g := (M.rowPerm z)⁻¹) (fun y hy ↦ ?_) ha
        exact (hR₁ z hz y hy).1
      · have hz₂ : z ∈ X₂ := by
          rcases (Set.mem_union z X₁ X₂).mp (huniv ▸ Set.mem_univ z) with h₁ | h₂
          · exact absurd h₁ hz
          · exact h₂
        by_contra hza
        have hza₂ : M.rowPerm z a ∈ X₂ := by
          rcases (Set.mem_union (M.rowPerm z a) X₁ X₂).mp (huniv ▸ Set.mem_univ _) with h₁ | h₂
          · exact absurd h₁ hza
          · exact h₂
        have ha₂ : (M.rowPerm z).symm (M.rowPerm z a) ∈ X₂ := (hR₂ z hz₂ _ hza₂).1
        rw [Equiv.symm_apply_apply] at ha₂
        exact Set.disjoint_left.mp hdisj ha ha₂
    obtain ⟨a, ha⟩ := hX₁
    obtain ⟨b, hb⟩ := hX₂
    have hind' := (@CycleSet.isIndecomposable_iff (Fin n) M.toCycleSet).mp
      ((isIndecomposable_iff M).mp hind)
    obtain ⟨⟨g, hg⟩, hgab⟩ := hind'.2.exists_smul_eq a b
    have hg' : g ∈ Subgroup.closure (Set.range M.rowPerm) := hg
    have hb₁ : b ∈ X₁ := by
      rw [← hgab]
      exact closure_mem_of_mapsTo (S := Set.range M.rowPerm)
        (fun _ ⟨z, hz⟩ y hy ↦ hz ▸ hrow z y hy) hg' ha
    exact Set.disjoint_left.mp hdisj hb₁ hb
  · let x₀ : Fin n := ⟨0, hn⟩
    let X₁ : Set (Fin n) := MulAction.orbit M.permGroup x₀
    let X₂ : Set (Fin n) := X₁ᶜ
    have hX₂ : X₂.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
      have hpre : MulAction.IsPretransitive M.permGroup (Fin n) := ⟨fun a b ↦ by
        obtain ⟨g₁, rfl⟩ : a ∈ X₁ := hne ▸ Set.mem_univ a
        obtain ⟨g₂, rfl⟩ : b ∈ X₁ := hne ▸ Set.mem_univ b
        exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, inv_smul_smul]⟩⟩
      exact hnot ((isIndecomposable_iff M).mpr
        ((@CycleSet.isIndecomposable_iff (Fin n) M.toCycleSet).mpr ⟨⟨x₀⟩, hpre⟩))
    have hinv₁ : ∀ z : Fin n, ∀ a ∈ X₁, M.rowPerm z a ∈ X₁ ∧ (M.rowPerm z).symm a ∈ X₁ := by
      rintro z _ ⟨h, rfl⟩
      let g : M.permGroup := ⟨M.rowPerm z, M.rowPerm_mem_permGroup z⟩
      refine ⟨⟨g * h, ?_⟩, ⟨g⁻¹ * h, ?_⟩⟩
      · simp only [mul_smul, Subgroup.mk_smul, Equiv.Perm.smul_def, g]
      · simp only [mul_smul]; rfl
    have hinv₂ : ∀ z : Fin n, ∀ a ∈ X₂, M.rowPerm z a ∈ X₂ ∧ (M.rowPerm z).symm a ∈ X₂ := by
      intro z a ha
      refine ⟨fun h ↦ ha ?_, fun h ↦ ha ?_⟩
      · simpa only [Equiv.symm_apply_apply] using (hinv₁ z (M.rowPerm z a) h).2
      · simpa only [Equiv.apply_symm_apply] using (hinv₁ z ((M.rowPerm z).symm a) h).1
    refine ⟨X₁, X₂, ⟨x₀, MulAction.mem_orbit_self x₀⟩, hX₂, disjoint_compl_right,
      Set.union_compl_self X₁, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · refine ⟨(hinv₁ x y hy).2, ?_⟩
      simpa only [toYBESolution_apply, rowPerm_apply] using
        (hinv₁ ((M.rowPerm x).symm y) x hx).1
    · refine ⟨(hinv₂ x y hy).2, ?_⟩
      simpa only [toYBESolution_apply, rowPerm_apply] using
        (hinv₂ ((M.rowPerm x).symm y) x hx).1

/-- Restriction of a finite involutive non-degenerate Yang--Baxter solution `R` to an invariant
subset `S : Set X` yields an `InvolutiveNondegenerateYBESolution S`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def restrictYBESolution {X : Type*} [Finite X]
    (R : InvolutiveNondegenerateYBESolution X) (S : Set X)
    (hS : ∀ x ∈ S, ∀ y ∈ S, R (x, y) ∈ S ×ˢ S) :
    InvolutiveNondegenerateYBESolution S where
  toFun p :=
    (⟨(R (p.1.1, p.2.1)).1, (hS p.1.1 p.1.2 p.2.1 p.2.2).1⟩,
     ⟨(R (p.1.1, p.2.1)).2, (hS p.1.1 p.1.2 p.2.1 p.2.2).2⟩)
  isYBESolution' := (isYBESolution_iff_forall _).mpr fun x y z ↦ by
    have h := (isYBESolution_iff_forall R).mp R.isYBESolution x.1 y.1 z.1
    simp only [map12_apply, map23_apply] at h ⊢
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
  involutive' p := by
    have h := R.apply_apply (p.1.1, p.2.1)
    exact Prod.ext (Subtype.ext (congr_arg Prod.fst h)) (Subtype.ext (congr_arg Prod.snd h))
  bijective_left' x := Finite.injective_iff_bijective.mp fun y₁ y₂ hy ↦
    Subtype.ext ((R.bijective_left' x.1).1 (congr_arg Subtype.val hy))
  bijective_right' y := Finite.injective_iff_bijective.mp fun x₁ x₂ hx ↦
    Subtype.ext ((R.bijective_right' y.1).1 (congr_arg Subtype.val hx))

/-- Equivalence between `M.IsDecomposable` and the existence of a partition `Fin n = X₁ ⊔ X₂`
into nonempty invariant subsets such that the restrictions `(Xᵢ, R|_{Xᵢ × Xᵢ})` are solutions. -/
theorem isDecomposable_iff_exists_partition_subsolution (M : CycleMatrix n) :
    M.IsDecomposable ↔
      ∃ X₁ X₂ : Set (Fin n),
        X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧
          (∃ h₁ : ∀ x ∈ X₁, ∀ y ∈ X₁, M.toYBESolution (x, y) ∈ X₁ ×ˢ X₁,
            Nonempty (InvolutiveNondegenerateYBESolution X₁) ∧
              ∀ x y : X₁, (restrictYBESolution M.toYBESolution X₁ h₁ (x, y) : X₁ × X₁).1.1 =
                (M.toYBESolution (x.1, y.1)).1) ∧
          (∃ h₂ : ∀ x ∈ X₂, ∀ y ∈ X₂, M.toYBESolution (x, y) ∈ X₂ ×ˢ X₂,
            Nonempty (InvolutiveNondegenerateYBESolution X₂) ∧
              ∀ x y : X₂, (restrictYBESolution M.toYBESolution X₂ h₂ (x, y) : X₂ × X₂).1.1 =
                (M.toYBESolution (x.1, y.1)).1) := by
  refine ⟨fun ⟨X₁, X₂, hX₁, hX₂, hdisj, huniv, hR₁, hR₂⟩ ↦
    ⟨X₁, X₂, hX₁, hX₂, hdisj, huniv,
      ⟨hR₁, ⟨restrictYBESolution M.toYBESolution X₁ hR₁⟩, fun _ _ ↦ rfl⟩,
      ⟨hR₂, ⟨restrictYBESolution M.toYBESolution X₂ hR₂⟩, fun _ _ ↦ rfl⟩⟩,
    fun ⟨X₁, X₂, hX₁, hX₂, hdisj, huniv, ⟨hR₁, _⟩, ⟨hR₂, _⟩⟩ ↦
      ⟨X₁, X₂, hX₁, hX₂, hdisj, huniv, hR₁, hR₂⟩⟩

end Decomposability

/-! ### General $2 \times 2$ Block Matrix -/

section BlockMatrix2x2

/-- Construct a $(k_1 + k_2) \times (k_1 + k_2)$ block matrix from $k_1 \times k_1$ matrix `M₁`,
$k_2 \times k_2$ matrix `M₂`, row-indexed permutations `σ : Fin k₂ → Equiv.Perm (Fin k₁)` in the
bottom-left block, and row-indexed permutations `μ : Fin k₁ → Equiv.Perm (Fin k₂)` in the
top-right block. -/
@[expose, nolint defsWithUnderscore]
def blockMatrix2x2 {k₁ k₂ : ℕ} (M₁ : Matrix (Fin k₁) (Fin k₁) (Fin k₁))
    (M₂ : Matrix (Fin k₂) (Fin k₂) (Fin k₂)) (σ : Fin k₂ → Equiv.Perm (Fin k₁))
    (μ : Fin k₁ → Equiv.Perm (Fin k₂)) :
    Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) :=
  Matrix.of fun i j ↦ finSumFinEquiv <|
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl i₁, Sum.inl j₁ => Sum.inl (M₁ i₁ j₁)
    | Sum.inl i₁, Sum.inr j₂ => Sum.inr (μ i₁ j₂)
    | Sum.inr i₂, Sum.inl j₁ => Sum.inl (σ i₂ j₁)
    | Sum.inr i₂, Sum.inr j₂ => Sum.inr (M₂ i₂ j₂)

lemma blockMatrix2x2_def {k₁ k₂ : ℕ} (M₁ : Matrix (Fin k₁) (Fin k₁) (Fin k₁))
    (M₂ : Matrix (Fin k₂) (Fin k₂) (Fin k₂)) (σ : Fin k₂ → Equiv.Perm (Fin k₁))
    (μ : Fin k₁ → Equiv.Perm (Fin k₂)) :
    blockMatrix2x2 M₁ M₂ σ μ = Matrix.of fun i j ↦ finSumFinEquiv <|
      match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
      | Sum.inl i₁, Sum.inl j₁ => Sum.inl (M₁ i₁ j₁)
      | Sum.inl i₁, Sum.inr j₂ => Sum.inr (μ i₁ j₂)
      | Sum.inr i₂, Sum.inl j₁ => Sum.inl (σ i₂ j₁)
      | Sum.inr i₂, Sum.inr j₂ => Sum.inr (M₂ i₂ j₂) := rfl

@[simp, grind =] lemma blockMatrix2x2_castAdd_castAdd {k₁ k₂ : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin k₁) (Fin k₁)) (M₂ : Matrix (Fin k₂) (Fin k₂) (Fin k₂))
    (σ : Fin k₂ → Equiv.Perm (Fin k₁)) (μ : Fin k₁ → Equiv.Perm (Fin k₂)) (i j : Fin k₁) :
    blockMatrix2x2 M₁ M₂ σ μ (Fin.castAdd k₂ i) (Fin.castAdd k₂ j) = Fin.castAdd k₂ (M₁ i j) := by
  simp [blockMatrix2x2_def]

@[simp, grind =] lemma blockMatrix2x2_castAdd_natAdd {k₁ k₂ : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin k₁) (Fin k₁)) (M₂ : Matrix (Fin k₂) (Fin k₂) (Fin k₂))
    (σ : Fin k₂ → Equiv.Perm (Fin k₁)) (μ : Fin k₁ → Equiv.Perm (Fin k₂))
    (i : Fin k₁) (j : Fin k₂) :
    blockMatrix2x2 M₁ M₂ σ μ (Fin.castAdd k₂ i) (Fin.natAdd k₁ j) = Fin.natAdd k₁ (μ i j) := by
  simp [blockMatrix2x2_def]

@[simp, grind =] lemma blockMatrix2x2_natAdd_castAdd {k₁ k₂ : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin k₁) (Fin k₁)) (M₂ : Matrix (Fin k₂) (Fin k₂) (Fin k₂))
    (σ : Fin k₂ → Equiv.Perm (Fin k₁)) (μ : Fin k₁ → Equiv.Perm (Fin k₂))
    (i : Fin k₂) (j : Fin k₁) :
    blockMatrix2x2 M₁ M₂ σ μ (Fin.natAdd k₁ i) (Fin.castAdd k₂ j) = Fin.castAdd k₂ (σ i j) := by
  simp [blockMatrix2x2_def]

@[simp, grind =] lemma blockMatrix2x2_natAdd_natAdd {k₁ k₂ : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin k₁) (Fin k₁)) (M₂ : Matrix (Fin k₂) (Fin k₂) (Fin k₂))
    (σ : Fin k₂ → Equiv.Perm (Fin k₁)) (μ : Fin k₁ → Equiv.Perm (Fin k₂)) (i j : Fin k₂) :
    blockMatrix2x2 M₁ M₂ σ μ (Fin.natAdd k₁ i) (Fin.natAdd k₁ j) = Fin.natAdd k₁ (M₂ i j) := by
  simp [blockMatrix2x2_def]

theorem blockMatrix2x2_natAdd_natAdd_val {k₁ k₂ : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin k₁) (Fin k₁)) (M₂ : Matrix (Fin k₂) (Fin k₂) (Fin k₂))
    (σ : Fin k₂ → Equiv.Perm (Fin k₁)) (μ : Fin k₁ → Equiv.Perm (Fin k₂)) (i j : Fin k₂) :
    (blockMatrix2x2 M₁ M₂ σ μ (Fin.natAdd k₁ i) (Fin.natAdd k₁ j)).val = (M₂ i j).val + k₁ := by
  rw [blockMatrix2x2_natAdd_natAdd, Fin.val_natAdd, add_comm]

theorem blockMatrix2x2_castAdd_natAdd_val {k₁ k₂ : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin k₁) (Fin k₁)) (M₂ : Matrix (Fin k₂) (Fin k₂) (Fin k₂))
    (σ : Fin k₂ → Equiv.Perm (Fin k₁)) (μ : Fin k₁ → Equiv.Perm (Fin k₂))
    (i : Fin k₁) (j : Fin k₂) :
    (blockMatrix2x2 M₁ M₂ σ μ (Fin.castAdd k₂ i) (Fin.natAdd k₁ j)).val = (μ i j).val + k₁ := by
  rw [blockMatrix2x2_castAdd_natAdd, Fin.val_natAdd, add_comm]

end BlockMatrix2x2

end CycleMatrix

end Papers.arxiv_2303_09398
