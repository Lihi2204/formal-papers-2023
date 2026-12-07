module

/- Source paper attribution (adapted work):
   Adapted from: Arpan Kanrar and Saikat Panja, "Cycle matrices: A combinatorial
   approach to the solutions of Quantum Yang-Baxter Equations",
   arXiv:2303.09398 (v2), https://arxiv.org/abs/2303.09398v2.
   Copyright (c) 2023 Arpan Kanrar, Saikat Panja. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2303_09398.SymmetricAction

import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-!
# Row Cycle-Decomposition Invariant and Permutation Solutions

Formalization of Section 3 Part 2 (`sec_Sn_action.tex`,
lines 134--192) of Arpan Kanrar and Saikat Panja, *Cycle matrices: A combinatorial approach to the
solutions of Quantum Yang-Baxter Equations* (`arXiv:2303.09398v2`), scoped inside
`Papers.arxiv_2303_09398`:

- **Row cycle-decomposition invariant (`CycleMatrix.rowCycleTypes`)**: invariance of row cycle
  types under the symmetric-group action (`rowCycleTypes_smul`) and isomorphism
  (`IsIsomorphic.rowCycleTypes_eq`, `IsIsomorphic.card_rowCycleType_eq`).
- **Four-by-four same-cycle-type counterexample (`exampleFourSameCycleA`,
  `exampleFourSameCycleB`)**: two non-isomorphic $4 \times 4$ cycle matrices with identical row
  cycle types `{2}` (whose permutation groups are non-isomorphic,
  `not_nonempty_permGroup_mulEquiv_exampleFourSameCycle`).
- **Automorphisms and orbits of permutation solutions**: row-conjugation automorphism criterion
  (`CycleMatrix.isAutPerm_iff_mul_rowPerm`), centralizer isomorphism
  (`CycleMatrix.ofPermAutMulEquivCentralizer`), and cycle-type/partition orbit characterization
  (`CycleMatrix.orbit_ofPerm`, `CycleMatrix.orbit_ofPerm_eq_partition`).
- **Enumeration of permutation solutions**: bijection `isoPermCycleMatrixEquivPartition` between
  isomorphism classes of $n \times n$ permutation cycle matrices and `Nat.Partition n`
  (`card_isoPermCycleMatrix`, `fintypeCard_isoPermCycleMatrix`).
-/

public section

namespace Papers.arxiv_2303_09398

open YangBaxter PaperLib.YangBaxter

/-! ### Row Cycle-Decomposition Invariant and $4 \times 4$ Counterexample -/

namespace CycleMatrix

section RowCycleTypes

variable {n : ℕ}

/-- Multiset of cycle types of the $n$ row permutations of a cycle matrix `M : CycleMatrix n`. -/
@[nolint defsWithUnderscore]
noncomputable def rowCycleTypes (M : CycleMatrix n) : Multiset (Multiset ℕ) :=
  (Finset.univ : Finset (Fin n)).val.map fun i ↦ (M.rowPerm i).cycleType

lemma rowCycleTypes_def (M : CycleMatrix n) :
    M.rowCycleTypes = (Finset.univ : Finset (Fin n)).val.map fun i ↦ (M.rowPerm i).cycleType :=
  by rfl

/-- Invariance of `CycleMatrix.rowCycleTypes` under the symmetric-group action. -/
@[simp, grind =] theorem rowCycleTypes_smul (σ : Equiv.Perm (Fin n)) (M : CycleMatrix n) :
    (σ • M).rowCycleTypes = M.rowCycleTypes := by
  simp only [rowCycleTypes_def, rowPerm_smul, Equiv.Perm.cycleType_conj]
  let invFn : Fin n → Fin n := ⇑(σ⁻¹)
  have hu : (Finset.univ : Finset (Fin n)).map (σ⁻¹).toEmbedding = Finset.univ :=
    Finset.map_univ_equiv σ⁻¹
  have hv : (Finset.univ : Finset (Fin n)).val.map invFn = (Finset.univ : Finset (Fin n)).val :=
    congr_arg Finset.val hu
  change Multiset.map ((fun i : Fin n ↦ (M.rowPerm i).cycleType) ∘ invFn)
    (Finset.univ : Finset (Fin n)).val = _
  rw [← Multiset.map_map, hv]

/-- Isomorphic cycle matrices have the same multiset of row cycle types. -/
theorem IsIsomorphic.rowCycleTypes_eq {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂) :
    M₁.rowCycleTypes = M₂.rowCycleTypes := by
  obtain ⟨σ, rfl⟩ := (M₁.isIsomorphic_iff_mem_orbit M₂).mp h
  exact (rowCycleTypes_smul σ M₁).symm

open Finset in
/-- Isomorphic cycle matrices have the same number of rows of any prescribed cycle type `ct`. -/
theorem IsIsomorphic.card_rowCycleType_eq {M₁ M₂ : CycleMatrix n} (h : M₁.IsIsomorphic M₂)
    (ct : Multiset ℕ) :
    #{i : Fin n | (M₁.rowPerm i).cycleType = ct} =
      #{i : Fin n | (M₂.rowPerm i).cycleType = ct} := by
  obtain ⟨σ, rfl⟩ := (M₁.isIsomorphic_iff_mem_orbit M₂).mp h
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ hσ ↦ σ.injective hσ)
    (fun j hj ↦ ⟨σ⁻¹ j, ?_, σ.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowPerm_smul,
      show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, Equiv.Perm.cycleType_conj] at hi ⊢
    exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowPerm_smul,
      Equiv.Perm.cycleType_conj] at hj ⊢
    exact hj

end RowCycleTypes

end CycleMatrix

section CounterexampleFour

/-- Concrete $4 \times 4$ permutation cycle matrix $A = \mathrm{ofPerm}(\mathrm{swap}\;2\;3)$ whose
four rows are all equal to the transposition $(2\;3)$ on `Fin 4` ($1$-indexed $(3\;4)$). -/
@[expose, nolint defsWithUnderscore]
def exampleFourSameCycleA : CycleMatrix 4 :=
  CycleMatrix.ofPerm (Equiv.swap 2 3)

lemma exampleFourSameCycleA_def :
    exampleFourSameCycleA = CycleMatrix.ofPerm (Equiv.swap 2 3) := rfl

/-- Concrete $4 \times 4$ cycle matrix $B$ on `Fin 4` with first two rows $(2\;3)$ and last two
rows $(0\;1)$ ($1$-indexed $[1, 2, 4, 3]$ and $[2, 1, 3, 4]$). -/
@[expose, nolint defsWithUnderscore]
def exampleFourSameCycleB : CycleMatrix 4 where
  toMatrix := Matrix.of ![![0, 1, 3, 2], ![0, 1, 3, 2], ![1, 0, 2, 3], ![1, 0, 2, 3]]
  isCycleMatrix' :=
    (isCycleMatrix_iff_explicit _).mpr
      ⟨fun i ↦ Finite.injective_iff_bijective.mp (by fin_cases i <;> decide),
        fun i ↦ by fin_cases i <;> decide,
        Finite.injective_iff_bijective.mp (by decide)⟩

lemma exampleFourSameCycleB_def :
    exampleFourSameCycleB.toMatrix =
      Matrix.of ![![0, 1, 3, 2], ![0, 1, 3, 2], ![1, 0, 2, 3], ![1, 0, 2, 3]] := rfl

private lemma rowPerm_exampleFourSameCycleB (i : Fin 4) :
    exampleFourSameCycleB.rowPerm i =
      if i = 0 ∨ i = 1 then Equiv.swap 2 3 else Equiv.swap 0 1 := by
  refine Equiv.ext fun j ↦ ?_
  change exampleFourSameCycleB i j = (if i = 0 ∨ i = 1 then Equiv.swap 2 3 else Equiv.swap 0 1) j
  revert j
  fin_cases i <;> decide

/-- Both `exampleFourSameCycleA` and `exampleFourSameCycleB` have all four row cycle types equal to
`{2}`, yet they are not isomorphic cycle matrices. -/
theorem exampleFourSameCycle_rowCycleTypes_eq_and_not_isIsomorphic :
    exampleFourSameCycleA.rowCycleTypes = exampleFourSameCycleB.rowCycleTypes ∧
      ¬ exampleFourSameCycleA.IsIsomorphic exampleFourSameCycleB := by
  have h23 : (Equiv.swap (2 : Fin 4) 3).cycleType = {2} :=
    Equiv.Perm.isSwap_iff_cycleType.mp ⟨2, 3, by decide, rfl⟩
  have h01 : (Equiv.swap (0 : Fin 4) 1).cycleType = {2} :=
    Equiv.Perm.isSwap_iff_cycleType.mp ⟨0, 1, by decide, rfl⟩
  refine ⟨?_, fun hiso ↦ ?_⟩
  · rw [CycleMatrix.rowCycleTypes_def, CycleMatrix.rowCycleTypes_def]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    rw [exampleFourSameCycleA_def, CycleMatrix.rowPerm_ofPerm, h23,
      rowPerm_exampleFourSameCycleB i]
    split_ifs <;> simp only [h23, h01]
  · have hp : exampleFourSameCycleB.IsPermutation :=
      hiso.isPermutation_iff.mp (CycleMatrix.isPermutation_ofPerm _)
    obtain ⟨σ, hσ⟩ := (CycleMatrix.isPermutation_iff_exists_ofPerm _).mp hp
    have h0 : exampleFourSameCycleB 0 0 = σ 0 :=
      congr_arg (fun M : CycleMatrix 4 ↦ M 0 0) hσ
    have h2 : exampleFourSameCycleB 2 0 = σ 0 :=
      congr_arg (fun M : CycleMatrix 4 ↦ M 2 0) hσ
    exact absurd (h0.trans h2.symm) (by decide)

private lemma mem_permGroup_exampleFourSameCycleA (g : Equiv.Perm (Fin 4))
    (hg : g ∈ exampleFourSameCycleA.permGroup) :
    g = 1 ∨ g = Equiv.swap 2 3 := by
  have hmem : g ∈ Subgroup.closure (Set.range exampleFourSameCycleA.rowPerm) := hg
  refine Subgroup.closure_induction ?_ (Or.inl rfl) ?_ ?_ hmem
  · rintro _ ⟨i, rfl⟩
    rw [exampleFourSameCycleA_def, CycleMatrix.rowPerm_ofPerm]
    exact Or.inr rfl
  · rintro x y _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (Equiv.swap_mul_self 2 3)
  · rintro x _ (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (Equiv.swap_inv 2 3)

/-- The permutation groups of `exampleFourSameCycleA` (order $2$) and `exampleFourSameCycleB`
(order $4$) are non-isomorphic. -/
theorem not_nonempty_permGroup_mulEquiv_exampleFourSameCycle :
    ¬ Nonempty (exampleFourSameCycleA.permGroup ≃* exampleFourSameCycleB.permGroup) := by
  rintro ⟨e⟩
  let toBool : exampleFourSameCycleA.permGroup → Bool := fun g ↦ decide (g.1 = 1)
  have htoBool : Function.Injective toBool := by
    intro g₁ g₂ h
    rcases mem_permGroup_exampleFourSameCycleA g₁.1 g₁.2 with h1 | h1 <;>
      rcases mem_permGroup_exampleFourSameCycleA g₂.1 g₂.2 with h2 | h2
    · exact Subtype.ext (h1.trans h2.symm)
    · have hne : (Equiv.swap (2 : Fin 4) 3) ≠ 1 := by decide
      simp only [toBool, h1, h2, decide_true, decide_eq_false hne, Bool.true_eq_false] at h
    · have hne : (Equiv.swap (2 : Fin 4) 3) ≠ 1 := by decide
      simp only [toBool, h1, h2, decide_true, decide_eq_false hne, Bool.false_eq_true] at h
    · exact Subtype.ext (h1.trans h2.symm)
  have hcardA : Nat.card exampleFourSameCycleA.permGroup ≤ 2 := by
    calc Nat.card exampleFourSameCycleA.permGroup
        ≤ Nat.card Bool := Nat.card_le_card_of_injective toBool htoBool
      _ = 2 := by simp only [Nat.card_eq_fintype_card, Fintype.card_bool]
  let injB : Fin 3 → exampleFourSameCycleB.permGroup
    | 0 => ⟨1, exampleFourSameCycleB.permGroup.one_mem⟩
    | 1 => ⟨exampleFourSameCycleB.rowPerm 0, exampleFourSameCycleB.rowPerm_mem_permGroup 0⟩
    | 2 => ⟨exampleFourSameCycleB.rowPerm 2, exampleFourSameCycleB.rowPerm_mem_permGroup 2⟩
  have hinjB : Function.Injective injB := by
    intro i j hij
    have hval : (injB i).1 = (injB j).1 := congr_arg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp only [injB] at hval
    · rfl
    · have h0 := Equiv.congr_fun hval 2
      exact absurd h0 (by decide)
    · have h0 := Equiv.congr_fun hval 0
      exact absurd h0 (by decide)
    · have h0 := Equiv.congr_fun hval 2
      exact absurd h0 (by decide)
    · rfl
    · have h0 := Equiv.congr_fun hval 0
      exact absurd h0 (by decide)
    · have h0 := Equiv.congr_fun hval 0
      exact absurd h0 (by decide)
    · have h0 := Equiv.congr_fun hval 0
      exact absurd h0 (by decide)
    · rfl
  have hcardB : 3 ≤ Nat.card exampleFourSameCycleB.permGroup := by
    calc 3 = Nat.card (Fin 3) := by simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ Nat.card exampleFourSameCycleB.permGroup := Nat.card_le_card_of_injective injB hinjB
  have hEq := Nat.card_congr e.toEquiv
  omega

end CounterexampleFour

/-! ### Row-Conjugation Automorphism Criterion and Permutation Cycle Matrix Enumeration -/

namespace CycleMatrix

section AutAndPermOrbits

variable {n : ℕ}

/-- A permutation $\alpha \in \mathrm{Sym}_n$ is an automorphism of `M : CycleMatrix n` if and only
if $\alpha \psi_i = \psi_{\alpha(i)} \alpha$ in `Equiv.Perm (Fin n)` for every row $i$. -/
theorem isAutPerm_iff_mul_rowPerm (M : CycleMatrix n) (α : Equiv.Perm (Fin n)) :
    M.IsAutPerm α ↔ ∀ i : Fin n, α * M.rowPerm i = M.rowPerm (α i) * α :=
  @CycleSet.isAutPerm_iff_mul_eq (Fin n) M.toCycleSet α

/-- Acting on a permutation cycle matrix `ofPerm σ` by $\tau \in \mathrm{Sym}_n$ conjugates
$\sigma$ to $\tau \sigma \tau^{-1}$. -/
@[simp, grind =] theorem smul_ofPerm (τ σ : Equiv.Perm (Fin n)) :
    τ • CycleMatrix.ofPerm σ = CycleMatrix.ofPerm (τ * σ * τ⁻¹) :=
  ext fun _ _ ↦ rfl

/-- A permutation $\alpha \in \mathrm{Sym}_n$ is an automorphism of `ofPerm σ` if and only if
$\alpha$ commutes with $\sigma$ (unconditionally for all $n \in \mathbb{N}$). -/
theorem isAutPerm_ofPerm_iff (σ α : Equiv.Perm (Fin n)) :
    (CycleMatrix.ofPerm σ).IsAutPerm α ↔
      α ∈ Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n))) := by
  rw [isAutPerm_iff, Subgroup.mem_centralizer_singleton_iff]
  refine ⟨fun h ↦ Equiv.ext fun j ↦ ?_, fun h _ j ↦ ?_⟩
  · simpa only [ofPerm_apply, Equiv.Perm.mul_apply] using h j j
  · simpa only [ofPerm_apply, Equiv.Perm.mul_apply] using Equiv.congr_fun h j

/-- Canonical group isomorphism $\mathrm{Aut}(\mathrm{ofPerm}(\sigma)) \simeq
\mathcal{Z}_{\mathrm{Sym}_n}(\sigma)$ between the automorphism group of a permutation cycle matrix
and the centralizer of $\sigma$ in `Equiv.Perm (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def ofPermAutMulEquivCentralizer (σ : Equiv.Perm (Fin n)) :
    (CycleMatrix.ofPerm σ).Aut ≃* Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n))) :=
  let _ : CycleSet (Fin n) := (CycleMatrix.ofPerm σ).toCycleSet
  { toFun e := ⟨e.toEquiv, (isAutPerm_ofPerm_iff σ e.toEquiv).mp e.map_sigma'⟩
    invFun α := CycleSetAut.ofIsAutPerm ((isAutPerm_ofPerm_iff σ α.1).mpr α.2)
    left_inv _ := CycleSetEquiv.ext fun _ ↦ rfl
    right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
    map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ rfl) }

lemma ofPermAutMulEquivCentralizer_def (σ : Equiv.Perm (Fin n))
    (e : (CycleMatrix.ofPerm σ).Aut) :
    (ofPermAutMulEquivCentralizer σ e : Equiv.Perm (Fin n)) =
      @CycleSetEquiv.toEquiv (Fin n) (Fin n)
        (CycleMatrix.ofPerm σ).toCycleSet (CycleMatrix.ofPerm σ).toCycleSet e := by rfl

@[simp, grind =] lemma coe_ofPermAutMulEquivCentralizer_apply (σ : Equiv.Perm (Fin n))
    (e : (CycleMatrix.ofPerm σ).Aut) :
    (ofPermAutMulEquivCentralizer σ e : Equiv.Perm (Fin n)) =
      @CycleSetEquiv.toEquiv (Fin n) (Fin n)
        (CycleMatrix.ofPerm σ).toCycleSet (CycleMatrix.ofPerm σ).toCycleSet e := by rfl

@[simp, grind =] lemma ofPermAutMulEquivCentralizer_symm_apply (σ : Equiv.Perm (Fin n))
    (α : Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n)))) (i : Fin n) :
    (ofPermAutMulEquivCentralizer σ).symm α i = (α : Equiv.Perm (Fin n)) i := by rfl

/-- The $\mathrm{Sym}_n$-orbit of a permutation cycle matrix `ofPerm σ` consists precisely of all
permutation cycle matrices `ofPerm δ` whose permutation $\delta$ has the same `cycleType` as
$\sigma$. -/
theorem orbit_ofPerm (σ : Equiv.Perm (Fin n)) :
    MulAction.orbit (Equiv.Perm (Fin n)) (CycleMatrix.ofPerm σ) =
      CycleMatrix.ofPerm '' {δ : Equiv.Perm (Fin n) | δ.cycleType = σ.cycleType} := by
  ext M
  simp only [MulAction.mem_orbit_iff, smul_ofPerm, Set.mem_image, Set.mem_ofPred]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ * σ * τ⁻¹, Equiv.Perm.cycleType_conj, hτ⟩, fun ⟨δ, hct, hM⟩ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq hct.symm)
  exact ⟨τ, by rw [hτ, hM]⟩

/-- Characterization of the $\mathrm{Sym}_n$-orbit of `ofPerm σ` in terms of
`Equiv.Perm.partition`. -/
theorem orbit_ofPerm_eq_partition (σ : Equiv.Perm (Fin n)) :
    MulAction.orbit (Equiv.Perm (Fin n)) (CycleMatrix.ofPerm σ) =
      CycleMatrix.ofPerm '' {δ : Equiv.Perm (Fin n) | δ.partition = σ.partition} := by
  rw [orbit_ofPerm]
  ext M
  simp only [Set.mem_image, Set.mem_ofPred]
  refine exists_congr fun δ ↦ and_congr ?_ Iff.rfl
  rw [← Equiv.Perm.isConj_iff_cycleType_eq, Equiv.Perm.partition_eq_of_isConj]

/-- Computable `DecidablePred` instance for `CycleMatrix.IsPermutation`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredIsPermutation : DecidablePred (@CycleMatrix.IsPermutation n) :=
  fun M ↦ decidable_of_iff (∃ σ : Equiv.Perm (Fin n), M = CycleMatrix.ofPerm σ)
    (isPermutation_iff_exists_ofPerm M).symm

end AutAndPermOrbits

end CycleMatrix

section PermPartitionEnumeration

/-- Subtype of $n \times n$ permutation cycle matrices (`M : CycleMatrix n` satisfying
`M.IsPermutation`). -/
@[nolint defsWithUnderscore]
abbrev PermCycleMatrix (n : ℕ) : Type := {M : CycleMatrix n // M.IsPermutation}

/-- Cycle matrix isomorphism equivalence relation restricted to `PermCycleMatrix n`. -/
@[expose, nolint defsWithUnderscore]
def PermCycleMatrix.isoSetoid (n : ℕ) : Setoid (PermCycleMatrix n) :=
  Setoid.comap Subtype.val (CycleMatrix.isoSetoid n)

lemma PermCycleMatrix.isoSetoid_def (n : ℕ) (M₁ M₂ : PermCycleMatrix n) :
    (PermCycleMatrix.isoSetoid n).r M₁ M₂ = M₁.1.IsIsomorphic M₂.1 := rfl

@[simp, grind =] lemma PermCycleMatrix.isoSetoid_rel {n : ℕ} (M₁ M₂ : PermCycleMatrix n) :
    PermCycleMatrix.isoSetoid n M₁ M₂ ↔ M₁.1.IsIsomorphic M₂.1 := Iff.rfl

/-- Computable `DecidableRel` instance for `PermCycleMatrix.isoSetoid`. -/
@[nolint defsWithUnderscore]
instance PermCycleMatrix.instDecidableRelIsoSetoid (n : ℕ) :
    DecidableRel (PermCycleMatrix.isoSetoid n).r :=
  fun M₁ M₂ ↦ CycleMatrix.instDecidableRelIsIsomorphic M₁.1 M₂.1

/-- Canonical bijection between `Equiv.Perm (Fin n)` and `PermCycleMatrix n` sending $\sigma$ to
`CycleMatrix.ofPerm σ` (unconditionally for every $n \in \mathbb{N}$). -/
@[nolint defsWithUnderscore]
noncomputable def PermCycleMatrix.equivOfPerm (n : ℕ) :
    Equiv.Perm (Fin n) ≃ PermCycleMatrix n :=
  Equiv.ofBijective
    (fun σ : Equiv.Perm (Fin n) ↦ ⟨CycleMatrix.ofPerm σ, CycleMatrix.isPermutation_ofPerm σ⟩)
    ⟨fun _ _ h ↦ CycleMatrix.ofPerm_injective (congr_arg Subtype.val h),
      fun ⟨M, hM⟩ ↦ by
        obtain ⟨σ, rfl⟩ := (CycleMatrix.isPermutation_iff_exists_ofPerm M).mp hM
        exact ⟨σ, rfl⟩⟩

lemma PermCycleMatrix.equivOfPerm_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (PermCycleMatrix.equivOfPerm n σ).1 = CycleMatrix.ofPerm σ := by rfl

@[simp, grind =] lemma PermCycleMatrix.coe_equivOfPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (PermCycleMatrix.equivOfPerm n σ : CycleMatrix n) = CycleMatrix.ofPerm σ := by rfl

/-- Evaluating `(PermCycleMatrix.equivOfPerm n).symm` on `CycleMatrix.ofPerm σ` recovers `σ`. -/
@[simp, grind =] theorem PermCycleMatrix.equivOfPerm_symm_ofPerm {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (PermCycleMatrix.equivOfPerm n).symm
      ⟨CycleMatrix.ofPerm σ, CycleMatrix.isPermutation_ofPerm σ⟩ = σ :=
  (PermCycleMatrix.equivOfPerm n).symm_apply_eq.mpr (by rfl)

/-- Applying `CycleMatrix.ofPerm` after `(PermCycleMatrix.equivOfPerm n).symm` recovers the
underlying cycle matrix. -/
@[simp, grind =] theorem PermCycleMatrix.ofPerm_equivOfPerm_symm {n : ℕ}
    (M : PermCycleMatrix n) :
    CycleMatrix.ofPerm ((PermCycleMatrix.equivOfPerm n).symm M) = M.1 := by
  simpa only [PermCycleMatrix.coe_equivOfPerm_apply] using
    congr_arg Subtype.val ((PermCycleMatrix.equivOfPerm n).apply_symm_apply M)

/-- Integer partition of `n` associated to a permutation $\sigma \in \mathrm{Sym}(\mathrm{Fin}\,n)$
by reindexing `Equiv.Perm.partition σ` along `Fintype.card_fin n`. -/
@[expose, nolint defsWithUnderscore]
def permFinPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := σ.partition.parts
  parts_pos := σ.partition.parts_pos
  parts_sum := σ.partition.parts_sum.trans (Fintype.card_fin n)

lemma permFinPartition_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permFinPartition σ).parts = σ.partition.parts := rfl

@[simp, grind =] lemma permFinPartition_parts {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permFinPartition σ).parts = σ.partition.parts := rfl

/-- Every integer partition of `n` arises as `permFinPartition σ` for some permutation
$\sigma \in \mathrm{Sym}(\mathrm{Fin}\,n)$. -/
theorem permFinPartition_surjective (n : ℕ) : Function.Surjective (@permFinPartition n) := by
  intro p
  let m : Multiset ℕ := p.parts.filter (2 ≤ ·)
  let r : Multiset ℕ := p.parts.filter (fun a ↦ ¬ 2 ≤ a)
  have hpart : m + r = p.parts := Multiset.filter_add_not (2 ≤ ·) p.parts
  have hsum_mr : m.sum + r.sum = n := by rw [← Multiset.sum_add, hpart, p.parts_sum]
  have hle : m.sum ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have h2 : ∀ a ∈ m, 2 ≤ a := fun _ ha ↦ (Multiset.mem_filter.mp ha).2
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := Fin n)).mpr ⟨hle, h2⟩
  refine ⟨σ, Nat.Partition.ext ?_⟩
  change σ.partition.parts = p.parts
  have hr_eq : r = Multiset.replicate (Multiset.card r) 1 := by
    refine Multiset.eq_replicate_card.mpr fun a ha ↦ ?_
    obtain ⟨hap, han⟩ := Multiset.mem_filter.mp ha
    have hpos : 0 < a := p.parts_pos hap
    omega
  have hrcard : Multiset.card r = Fintype.card (Fin n) - σ.support.card := by
    have hrsum : r.sum = Multiset.card r := by
      conv_lhs => rw [hr_eq]
      rw [Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hsupp : σ.support.card = m.sum := by rw [← Equiv.Perm.sum_cycleType, hσ]
    rw [Fintype.card_fin, hsupp]
    omega
  rw [Equiv.Perm.parts_partition, hσ, ← hrcard, ← hr_eq, hpart]

/-- Canonical bijection between isomorphism classes of $n \times n$ permutation cycle matrices and
integer partitions `Nat.Partition n` (unconditionally for every $n \in \mathbb{N}$). -/
@[nolint defsWithUnderscore]
noncomputable def isoPermCycleMatrixEquivPartition (n : ℕ) :
    Quotient (PermCycleMatrix.isoSetoid n) ≃ Nat.Partition n :=
  have hrel : ∀ σ₁ σ₂ : Equiv.Perm (Fin n),
      Setoid.ker (@permFinPartition n) σ₁ σ₂ ↔
        PermCycleMatrix.isoSetoid n (PermCycleMatrix.equivOfPerm n σ₁)
          (PermCycleMatrix.equivOfPerm n σ₂) := by
    intro σ₁ σ₂
    change permFinPartition σ₁ = permFinPartition σ₂ ↔
      (CycleMatrix.ofPerm σ₁).IsIsomorphic (CycleMatrix.ofPerm σ₂)
    rw [Nat.Partition.ext_iff, permFinPartition_parts, permFinPartition_parts,
      ← Nat.Partition.ext_iff, ← Equiv.Perm.partition_eq_of_isConj, isConj_iff,
      CycleMatrix.isIsomorphic_iff_mem_orbit, MulAction.mem_orbit_iff]
    refine exists_congr fun τ ↦ ?_
    rw [CycleMatrix.smul_ofPerm, CycleMatrix.ofPerm_injective.eq_iff]
  (Quotient.congr (PermCycleMatrix.equivOfPerm n) hrel).symm.trans
    (Setoid.quotientKerEquivOfSurjective (@permFinPartition n) (permFinPartition_surjective n))

/-- Evaluation of `isoPermCycleMatrixEquivPartition` on the isomorphism class of `ofPerm σ`: its
parts coincide with `σ.partition.parts`. -/
@[simp, grind =] theorem isoPermCycleMatrixEquivPartition_mk_ofPerm_parts {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (isoPermCycleMatrixEquivPartition n
      (Quotient.mk (PermCycleMatrix.isoSetoid n)
        ⟨CycleMatrix.ofPerm σ, CycleMatrix.isPermutation_ofPerm σ⟩)).parts =
      σ.partition.parts := by
  change (permFinPartition
    ((PermCycleMatrix.equivOfPerm n).symm
      ⟨CycleMatrix.ofPerm σ, CycleMatrix.isPermutation_ofPerm σ⟩)).parts = σ.partition.parts
  rw [PermCycleMatrix.equivOfPerm_symm_ofPerm]
  rfl

/-- There are `Fintype.card (Nat.Partition n)` isomorphism classes of $n \times n$ permutation
cycle matrices (`Nat.card` formulation). -/
theorem card_isoPermCycleMatrix (n : ℕ) :
    Nat.card (Quotient (PermCycleMatrix.isoSetoid n)) = Fintype.card (Nat.Partition n) :=
  (Nat.card_congr (isoPermCycleMatrixEquivPartition n)).trans Nat.card_eq_fintype_card

/-- There are `Fintype.card (Nat.Partition n)` isomorphism classes of $n \times n$ permutation
cycle matrices (`Fintype.card` formulation). -/
theorem fintypeCard_isoPermCycleMatrix (n : ℕ) :
    Fintype.card (Quotient (PermCycleMatrix.isoSetoid n)) = Fintype.card (Nat.Partition n) :=
  Fintype.card_congr (isoPermCycleMatrixEquivPartition n)

end PermPartitionEnumeration

end Papers.arxiv_2303_09398
