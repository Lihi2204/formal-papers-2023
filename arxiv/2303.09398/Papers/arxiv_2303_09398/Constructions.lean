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

public import Papers.arxiv_2303_09398.Basic

/-!
# Partitioned Block Constructions of Cycle Matrices

This module formalizes Section 4, Part 1 (`sec_construction.tex`, lines 30--155) of Arpan Kanrar
and Saikat Panja, *Cycle matrices: A combinatorial approach to the solutions of Quantum Yang-Baxter
Equations* (`arXiv:2303.09398v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), scoped inside `Papers.arxiv_2303_09398`:

- **Concrete $5 \times 5$ block example (`CycleMatrix.exampleFiveBlockMatrix`)**: entrywise and
  $1$-indexed integer matrix verification of the $3 + 2$ block cycle matrix built over
  `CycleMatrix.blockMatrix2x2`.
- **Partitioned trivial extensions (`CycleMatrix.fiberPerm`,
  `CycleMatrix.partitionTrivialCycleMatrix`, `IntervalPartition.trivialCycleMatrix`)**: cycle
  matrices on `Fin (k₁ + k₂)` constructed from two trivial cycle matrices, a partition of
  `Fin k₁` (specialized to contiguous `IntervalPartition`s), fiber permutations on `Fin k₁`, and
  pairwise commuting permutations on `Fin k₂`.
- **Retractability, multipermutation level $\le 2$, and finite abelian group realization**: proof
  that the retraction of `partitionTrivialCycleMatrix` is trivial (hence multipermutation of level
  at most $2$), exact characterization of level $2$ together with a level-$1$ counterexample when
  all coupling permutations equal `1`, and realization of every finite abelian group as both
  `permGroup` and `rightPermGroup` of a finite cycle matrix.

## Main declarations

- `CycleMatrix.exampleFiveBlockMatrix`, `CycleMatrix.exampleFiveBlockMatrix_eq`,
  `CycleMatrix.exampleFiveBlockMatrix_int_eq`: $5 \times 5$ block matrix example.
- `CycleMatrix.fiberPerm`, `CycleMatrix.isCycleMatrix_partition`,
  `CycleMatrix.partitionTrivialCycleMatrix`: fiber-permutation and partition-based cycle matrix
  construction from trivial cycle matrices.
- `IntervalPartition.singletons`, `IntervalPartition.single`, `IntervalPartition.blockOf`,
  `IntervalPartition.trivialCycleMatrix`: contiguous interval partition API and specialized
  cycle matrix constructor.
- `CycleMatrix.isRetractable_partitionTrivialCycleMatrix`,
  `CycleMatrix.ret_partitionTrivialCycleMatrix_sigma_eq`,
  `CycleMatrix.isMultipermutation_partitionTrivialCycleMatrix`,
  `CycleMatrix.isMultipermutationOfLevel_two_partitionTrivialCycleMatrix_iff`,
  `IntervalPartition.isMultipermutationOfLevel_two_iff`,
  `CycleMatrix.not_isMultipermutationOfLevel_two_single_identity`,
  `CycleMatrix.exists_cycleMatrix_permGroup_mulEquiv_of_commGroup`: retractability, sharp level-$2$
  characterization, level-$1$ counterexample, and realization of finite abelian groups.

## Source correspondence

- Concrete $5 \times 5$ block example (`sec_construction.tex`, lines 30--52):
  `CycleMatrix.exampleFiveBlockMatrix`.
- Partitioned trivial-solution construction (`sec_construction.tex`, lines 53--141):
  `CycleMatrix.fiberPerm`, `CycleMatrix.partitionTrivialCycleMatrix`,
  `IntervalPartition.trivialCycleMatrix`.
- Retractability and multipermutation level (`sec_construction.tex`, lines 142--148):
  `CycleMatrix.isRetractable_partitionTrivialCycleMatrix`,
  `CycleMatrix.ret_partitionTrivialCycleMatrix_sigma_eq`,
  `CycleMatrix.isMultipermutation_partitionTrivialCycleMatrix`,
  `CycleMatrix.isMultipermutationOfLevel_two_partitionTrivialCycleMatrix_iff`,
  `CycleMatrix.not_isMultipermutationOfLevel_two_single_identity`.
- Finite abelian group corollary (`sec_construction.tex`, lines 149--155):
  `CycleMatrix.exists_cycleMatrix_permGroup_mulEquiv_of_commGroup`.

## Formalization Notes

- The multipermutation corollary (`sec_construction.tex`, lines 143--148) states unconditionally
  that $\mathbb{M}_{(X_i),(\alpha_i),(),[k]}$ has multipermutation level $2$. The proof establishes
  that $\mathrm{Ret}(\mathbb{M})$ is trivial (so the level is at most $2$); when all ${}^i\alpha_1$
  and ${}^i\alpha_2$ equal `1` (`CycleMatrix.not_isMultipermutationOfLevel_two_single_identity`),
  $\mathbb{M}$ is trivial of exact level $1$. For surjective partitions and $k_1, k_2 > 0$, exact
  level $2$ holds iff at least one ${}^i\alpha_1$ or ${}^i\alpha_2$ is non-identity
  (`CycleMatrix.isMultipermutationOfLevel_two_partitionTrivialCycleMatrix_iff`,
  `IntervalPartition.isMultipermutationOfLevel_two_iff`).
-/

public section

namespace Papers.arxiv_2303_09398

open YangBaxter PaperLib.YangBaxter

namespace CycleMatrix

/-! ### Concrete $5 \times 5$ Block Matrix Example -/

section ExampleFiveBlock

/-- Concrete $5 \times 5$ block matrix built from the $3 \times 3$ trivial cycle matrix, the
$2 \times 2$ swap cycle matrix, $\sigma_0 = (0\,1\,2)$, $\sigma_1 = (0\,1)$,
$\mu_0 = \mu_1 = (0\,1)$, and $\mu_2 = 1$. -/
@[expose, nolint defsWithUnderscore]
def exampleFiveBlockMatrix : Matrix (Fin 5) (Fin 5) (Fin 5) :=
  blockMatrix2x2 (CycleMatrix.trivial 3).toMatrix (CycleMatrix.ofPerm (Equiv.swap 0 1)).toMatrix
    (fun i : Fin 2 ↦ if i = 0 then Equiv.addRight (1 : Fin 3) else Equiv.swap 0 1)
    (fun i : Fin 3 ↦ if i.val < 2 then Equiv.swap 0 1 else 1)

/-- Entrywise verification of `exampleFiveBlockMatrix` against its explicit $5 \times 5$ array. -/
theorem exampleFiveBlockMatrix_eq :
    exampleFiveBlockMatrix =
      Matrix.of ![![0, 1, 2, 4, 3], ![0, 1, 2, 4, 3], ![0, 1, 2, 3, 4],
        ![1, 2, 0, 4, 3], ![1, 0, 2, 4, 3]] := by decide

/-- One-indexed integer verification of `exampleFiveBlockMatrix` on $\{1, \ldots, 5\}$. -/
theorem exampleFiveBlockMatrix_int_eq :
    (Matrix.of fun i j : Fin 5 ↦ ((exampleFiveBlockMatrix i j : ℕ) : ℤ) + 1) =
      Matrix.of ![![1, 2, 3, 5, 4], ![1, 2, 3, 5, 4], ![1, 2, 3, 4, 5],
        ![2, 3, 1, 5, 4], ![2, 1, 3, 5, 4]] := by decide

end ExampleFiveBlock

/-! ### Partition Construction from Trivial Solutions -/

section PartitionConstruction

/-- Combine fiber permutations `α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c}` across
a partition map `part : Fin k₁ → Fin k` into a single permutation of `Fin k₁`. -/
@[expose, nolint defsWithUnderscore]
def fiberPerm {k₁ k : ℕ} (part : Fin k₁ → Fin k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c}) : Equiv.Perm (Fin k₁) :=
  (Equiv.sigmaFiberEquiv part).permCongr (Equiv.Perm.sigmaCongrRight α₁)

/-- Definitional equality for `CycleMatrix.fiberPerm`. -/
lemma fiberPerm_def {k₁ k : ℕ} (part : Fin k₁ → Fin k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c}) :
    fiberPerm part α₁ =
      (Equiv.sigmaFiberEquiv part).permCongr (Equiv.Perm.sigmaCongrRight α₁) := rfl

@[simp, grind =] lemma fiberPerm_apply {k₁ k : ℕ} (part : Fin k₁ → Fin k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c}) (x : Fin k₁) :
    fiberPerm part α₁ x = (α₁ (part x) ⟨x, rfl⟩).1 := rfl

@[simp, grind =] lemma fiberPerm_symm_apply {k₁ k : ℕ} (part : Fin k₁ → Fin k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c}) (x : Fin k₁) :
    (fiberPerm part α₁).symm x = ((α₁ (part x)).symm ⟨x, rfl⟩).1 := rfl

/-- `fiberPerm part α₁` preserves every fiber of `part`. -/
theorem part_fiberPerm {k₁ k : ℕ} (part : Fin k₁ → Fin k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c}) (x : Fin k₁) :
    part (fiberPerm part α₁ x) = part x :=
  (α₁ (part x) ⟨x, rfl⟩).2

/-- `fiberPerm part α₁` equals `1` if and only if every fiber permutation `α₁ c` equals `1`. -/
theorem fiberPerm_eq_one_iff {k₁ k : ℕ} (part : Fin k₁ → Fin k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c}) :
    fiberPerm part α₁ = 1 ↔ ∀ c : Fin k, α₁ c = 1 := by
  refine ⟨fun h c ↦ Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_, fun h ↦ Equiv.ext fun x ↦ ?_⟩
  · subst hx
    exact Equiv.congr_fun h x
  · rw [fiberPerm_apply, h (part x), Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_one, id_eq]

/-- Block partition cycle matrix criterion: combining two trivial cycle matrices of sizes `k₁` and
`k₂` via fiber permutations `α₁` on the fibers of `part : Fin k₁ → Fin k` and pairwise commuting
permutations `α₂` on `Fin k₂` yields a cycle matrix on `Fin (k₁ + k₂)`. -/
theorem isCycleMatrix_partition {k₁ k₂ k : ℕ} (part : Fin k₁ → Fin k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂))
    (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    IsCycleMatrix
      (blockMatrix2x2 (trivial k₁).toMatrix (trivial k₂).toMatrix
        (fun _ ↦ fiberPerm part α₁) (fun x ↦ α₂ (part x))) := by
  let M := blockMatrix2x2 (trivial k₁).toMatrix (trivial k₂).toMatrix
    (fun _ ↦ fiberPerm part α₁) (fun x ↦ α₂ (part x))
  rw [isCycleMatrix_iff_explicit]
  refine ⟨fun i ↦ ?_, fun i j r ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · have hrow : M (Fin.castAdd k₂ i₁) =
          finSumFinEquiv.permCongr (Equiv.Perm.sumCongr 1 (α₂ (part i₁))) := by
        ext x; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) x <;> simp [M]
      change Function.Bijective (M (Fin.castAdd k₂ i₁)); rw [hrow]; exact Equiv.bijective _
    · have hrow : M (Fin.natAdd k₁ i₂) =
          finSumFinEquiv.permCongr (Equiv.Perm.sumCongr (fiberPerm part α₁) 1) := by
        ext x; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) x <;> simp [M]
      change Function.Bijective (M (Fin.natAdd k₁ i₂)); rw [hrow]; exact Equiv.bijective _
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
      refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
    · simp only [blockMatrix2x2_castAdd_castAdd, toMatrix_apply, trivial_apply]
    · simp only [blockMatrix2x2_castAdd_castAdd, toMatrix_apply, trivial_apply,
        blockMatrix2x2_castAdd_natAdd]
      exact congrArg (Fin.natAdd k₁) (Equiv.Perm.congr_fun (hcomm (part j₁) (part i₁)) r₂)
    · simp only [blockMatrix2x2_castAdd_natAdd, blockMatrix2x2_castAdd_castAdd,
        blockMatrix2x2_natAdd_castAdd, toMatrix_apply, trivial_apply]
    · simp only [blockMatrix2x2_castAdd_natAdd, blockMatrix2x2_natAdd_natAdd,
        blockMatrix2x2_natAdd_castAdd, toMatrix_apply, trivial_apply, part_fiberPerm]
    · simp only [blockMatrix2x2_natAdd_castAdd, blockMatrix2x2_castAdd_castAdd,
        blockMatrix2x2_castAdd_natAdd, toMatrix_apply, trivial_apply]
    · simp only [blockMatrix2x2_natAdd_castAdd, blockMatrix2x2_castAdd_natAdd,
        blockMatrix2x2_natAdd_natAdd, toMatrix_apply, trivial_apply, part_fiberPerm]
    · simp only [blockMatrix2x2_natAdd_natAdd, blockMatrix2x2_natAdd_castAdd, toMatrix_apply,
        trivial_apply]
    · simp only [blockMatrix2x2_natAdd_natAdd, toMatrix_apply, trivial_apply]
  · have hdiag : (fun i : Fin (k₁ + k₂) ↦ M i i) = id := by
      ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [M]
    rw [hdiag]; exact Function.bijective_id

/-- Cycle matrix built from two trivial cycle matrices of sizes `k₁` and `k₂`, a partition
`part : Fin k₁ → Fin k`, fiber permutations `α₁` on the fibers of `part`, and pairwise commuting
permutations `α₂` on `Fin k₂`. -/
@[expose, nolint defsWithUnderscore]
def partitionTrivialCycleMatrix {k₁ k₂ k : ℕ} (part : Fin k₁ → Fin k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂))
    (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    CycleMatrix (k₁ + k₂) where
  toMatrix :=
    blockMatrix2x2 (trivial k₁).toMatrix (trivial k₂).toMatrix
      (fun _ ↦ fiberPerm part α₁) (fun x ↦ α₂ (part x))
  isCycleMatrix' := isCycleMatrix_partition part α₁ α₂ hcomm

/-- Definitional equality for `CycleMatrix.partitionTrivialCycleMatrix`. -/
lemma partitionTrivialCycleMatrix_def {k₁ k₂ k : ℕ} (part : Fin k₁ → Fin k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂))
    (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    (partitionTrivialCycleMatrix part α₁ α₂ hcomm).toMatrix =
      blockMatrix2x2 (trivial k₁).toMatrix (trivial k₂).toMatrix
        (fun _ ↦ fiberPerm part α₁) (fun x ↦ α₂ (part x)) := rfl

@[simp, grind =] lemma partitionTrivialCycleMatrix_castAdd_castAdd {k₁ k₂ k : ℕ}
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂))
    (i j : Fin k₁) :
    partitionTrivialCycleMatrix part α₁ α₂ hcomm (Fin.castAdd k₂ i) (Fin.castAdd k₂ j) =
      Fin.castAdd k₂ j := by
  rw [← toMatrix_apply, partitionTrivialCycleMatrix_def, blockMatrix2x2_castAdd_castAdd,
    toMatrix_apply, trivial_apply]

@[simp, grind =] lemma partitionTrivialCycleMatrix_castAdd_natAdd {k₁ k₂ k : ℕ}
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂))
    (i : Fin k₁) (j : Fin k₂) :
    partitionTrivialCycleMatrix part α₁ α₂ hcomm (Fin.castAdd k₂ i) (Fin.natAdd k₁ j) =
      Fin.natAdd k₁ (α₂ (part i) j) := by
  rw [← toMatrix_apply, partitionTrivialCycleMatrix_def, blockMatrix2x2_castAdd_natAdd]

@[simp, grind =] lemma partitionTrivialCycleMatrix_natAdd_castAdd {k₁ k₂ k : ℕ}
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂))
    (i : Fin k₂) (j : Fin k₁) :
    partitionTrivialCycleMatrix part α₁ α₂ hcomm (Fin.natAdd k₁ i) (Fin.castAdd k₂ j) =
      Fin.castAdd k₂ (fiberPerm part α₁ j) := by
  rw [← toMatrix_apply, partitionTrivialCycleMatrix_def, blockMatrix2x2_natAdd_castAdd]

@[simp, grind =] lemma partitionTrivialCycleMatrix_natAdd_natAdd {k₁ k₂ k : ℕ}
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂))
    (i j : Fin k₂) :
    partitionTrivialCycleMatrix part α₁ α₂ hcomm (Fin.natAdd k₁ i) (Fin.natAdd k₁ j) =
      Fin.natAdd k₁ j := by
  rw [← toMatrix_apply, partitionTrivialCycleMatrix_def, blockMatrix2x2_natAdd_natAdd,
    toMatrix_apply, trivial_apply]

/-- Explicit row permutation of `partitionTrivialCycleMatrix` in the first block. -/
theorem rowPerm_partitionTrivialCycleMatrix_castAdd {k₁ k₂ k : ℕ}
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂))
    (i : Fin k₁) :
    (partitionTrivialCycleMatrix part α₁ α₂ hcomm).rowPerm (Fin.castAdd k₂ i) =
      finSumFinEquiv.permCongr (Equiv.Perm.sumCongr 1 (α₂ (part i))) := by
  ext x; refine Fin.addCases (fun x₁ ↦ ?_) (fun x₂ ↦ ?_) x <;> simp

/-- Explicit row permutation of `partitionTrivialCycleMatrix` in the second block. -/
theorem rowPerm_partitionTrivialCycleMatrix_natAdd {k₁ k₂ k : ℕ}
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂))
    (i : Fin k₂) :
    (partitionTrivialCycleMatrix part α₁ α₂ hcomm).rowPerm (Fin.natAdd k₁ i) =
      finSumFinEquiv.permCongr (Equiv.Perm.sumCongr (fiberPerm part α₁) 1) := by
  ext x; refine Fin.addCases (fun x₁ ↦ ?_) (fun x₂ ↦ ?_) x <;> simp

end PartitionConstruction

end CycleMatrix

/-! ### Interval Partition API and Specialization -/

namespace IntervalPartition

/-- The singleton interval partition of `Fin m` into `m` blocks of length $1$. -/
@[expose, nolint defsWithUnderscore]
def singletons (m : ℕ) : IntervalPartition m m where
  endpoints i := i.val
  endpoints_zero := rfl
  endpoints_last := rfl
  strictMono _ _ h := h

@[simp, grind =] lemma singletons_endpoints (m : ℕ) (i : Fin (m + 1)) :
    (singletons m).endpoints i = i.val := rfl

/-- The single-block interval partition of a nonempty `Fin k₁` into $1$ interval `[0, k₁)`. -/
@[expose, nolint defsWithUnderscore]
def single {k₁ : ℕ} (hk₁ : 0 < k₁) : IntervalPartition k₁ 1 where
  endpoints := ![0, k₁]
  endpoints_zero := rfl
  endpoints_last := rfl
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simpa using hk₁

@[simp, grind =] lemma single_endpoints_zero {k₁ : ℕ} (hk₁ : 0 < k₁) :
    (single hk₁).endpoints 0 = 0 := rfl

@[simp, grind =] lemma single_endpoints_last {k₁ : ℕ} (hk₁ : 0 < k₁) :
    (single hk₁).endpoints (Fin.last 1) = k₁ := rfl

/-- For any element `x : Fin k₁`, the set of interval blocks starting at or before `x` is
nonempty. -/
lemma nonempty_blocks {k₁ k : ℕ} (P : IntervalPartition k₁ k) (x : Fin k₁) :
    (Finset.univ.filter fun c : Fin k ↦ P.endpoints c.castSucc ≤ x.val).Nonempty := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hk₁ : k₁ = 0 := P.endpoints_last.symm.trans P.endpoints_zero
    subst hk₁; exact Fin.elim0 x
  · refine ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change P.endpoints 0 ≤ x.val; rw [P.endpoints_zero]; exact Nat.zero_le _

/-- The unique interval index `c : Fin k` such that `x.val ∈ [r_c, r_{c+1})`. -/
@[expose, nolint defsWithUnderscore]
def blockOf {k₁ k : ℕ} (P : IntervalPartition k₁ k) (x : Fin k₁) : Fin k :=
  (Finset.univ.filter fun c : Fin k ↦ P.endpoints c.castSucc ≤ x.val).max' (P.nonempty_blocks x)

/-- Definitional equality for `IntervalPartition.blockOf`. -/
lemma blockOf_def {k₁ k : ℕ} (P : IntervalPartition k₁ k) (x : Fin k₁) :
    P.blockOf x = (Finset.univ.filter fun c : Fin k ↦
      P.endpoints c.castSucc ≤ x.val).max' (P.nonempty_blocks x) := rfl

/-- Characterization of `P.blockOf x`: `x.val` lies in `[r_c, r_{c+1})`. -/
theorem endpoints_le_and_lt_of_blockOf {k₁ k : ℕ} (P : IntervalPartition k₁ k) (x : Fin k₁) :
    P.endpoints (P.blockOf x).castSucc ≤ x.val ∧ x.val < P.endpoints (P.blockOf x).succ := by
  let S : Finset (Fin k) := Finset.univ.filter fun c : Fin k ↦ P.endpoints c.castSucc ≤ x.val
  have hle : P.endpoints (P.blockOf x).castSucc ≤ x.val :=
    (Finset.mem_filter.mp (Finset.max'_mem S (P.nonempty_blocks x))).2
  refine ⟨hle, ?_⟩
  by_cases hlast : (P.blockOf x).val + 1 = k
  · have hsucc : (P.blockOf x).succ = Fin.last k := Fin.ext hlast
    rw [hsucc, P.endpoints_last]; exact x.isLt
  · let c' : Fin k := ⟨(P.blockOf x).val + 1, lt_of_le_of_ne (P.blockOf x).isLt hlast⟩
    have hc'nmem : c' ∉ S := fun h ↦
      not_le_of_gt (Nat.lt_succ_self _) (Finset.le_max' S c' h)
    exact lt_of_not_ge fun h ↦ hc'nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- Uniqueness characterization for `IntervalPartition.blockOf`. -/
theorem blockOf_eq_iff {k₁ k : ℕ} (P : IntervalPartition k₁ k) (x : Fin k₁) (c : Fin k) :
    P.blockOf x = c ↔ P.endpoints c.castSucc ≤ x.val ∧ x.val < P.endpoints c.succ := by
  refine ⟨fun h ↦ h ▸ P.endpoints_le_and_lt_of_blockOf x, fun ⟨hle, hlt⟩ ↦ ?_⟩
  obtain ⟨hle₀, hlt₀⟩ := P.endpoints_le_and_lt_of_blockOf x
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have := P.strictMono.monotone (show (P.blockOf x).succ ≤ c.castSucc from h1); omega
  · have := P.strictMono.monotone (show c.succ ≤ (P.blockOf x).castSucc from h2); omega

/-- Every block of an `IntervalPartition` is nonempty, so `P.blockOf` is surjective. -/
theorem blockOf_surjective {k₁ k : ℕ} (P : IntervalPartition k₁ k) :
    Function.Surjective P.blockOf := fun c ↦
  ⟨⟨P.endpoints c.castSucc,
    (P.strictMono (Fin.castSucc_lt_last c)).trans_eq P.endpoints_last⟩,
    (P.blockOf_eq_iff _ c).mpr ⟨le_rfl, P.strictMono (Fin.castSucc_lt_succ (i := c))⟩⟩

@[simp, grind =] theorem blockOf_singletons {m : ℕ} (x : Fin m) :
    (singletons m).blockOf x = x := (blockOf_eq_iff _ _ _).mpr ⟨le_rfl, Nat.lt_succ_self _⟩

@[simp, grind =] theorem blockOf_single {k₁ : ℕ} (hk₁ : 0 < k₁) (x : Fin k₁) :
    (single hk₁).blockOf x = 0 := (blockOf_eq_iff _ _ _).mpr ⟨Nat.zero_le _, x.isLt⟩

/-- Specialization of `CycleMatrix.partitionTrivialCycleMatrix` to an `IntervalPartition`. -/
@[expose, nolint defsWithUnderscore]
def trivialCycleMatrix {k₁ k₂ k : ℕ} (P : IntervalPartition k₁ k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // P.blockOf x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    CycleMatrix (k₁ + k₂) :=
  CycleMatrix.partitionTrivialCycleMatrix P.blockOf α₁ α₂ hcomm

/-- Definitional equality for `IntervalPartition.trivialCycleMatrix`. -/
lemma trivialCycleMatrix_def {k₁ k₂ k : ℕ} (P : IntervalPartition k₁ k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // P.blockOf x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    P.trivialCycleMatrix α₁ α₂ hcomm =
      CycleMatrix.partitionTrivialCycleMatrix P.blockOf α₁ α₂ hcomm := rfl

end IntervalPartition

/-! ### Multipermutation Level $\le 2$ and Realization of Finite Abelian Groups -/

namespace CycleMatrix

section MultipermutationAndAbelian

/-- When `0 < k₁` and `0 < k₂`, `partitionTrivialCycleMatrix` is retractable. -/
theorem isRetractable_partitionTrivialCycleMatrix {k₁ k₂ k : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    (partitionTrivialCycleMatrix part α₁ α₂ hcomm).IsRetractable := by
  let M := partitionTrivialCycleMatrix part α₁ α₂ hcomm
  let _ : CycleSet (Fin (k₁ + k₂)) := M.toCycleSet
  rw [isRetractable_iff, CycleSet.isRetractable_iff_exists_ne]
  rcases Nat.lt_or_ge 1 k₂ with hk₂_gt | hk₂_le
  · refine ⟨Fin.natAdd k₁ ⟨0, hk₂⟩, Fin.natAdd k₁ ⟨1, hk₂_gt⟩,
      fun h ↦ by simp [Fin.ext_iff] at h, ?_⟩
    rw [toCycleSet_sigma_eq_rowPerm, toCycleSet_sigma_eq_rowPerm,
      rowPerm_partitionTrivialCycleMatrix_natAdd, rowPerm_partitionTrivialCycleMatrix_natAdd]
  · have hk₂_eq : k₂ = 1 := by omega
    subst hk₂_eq; have hα₂ : ∀ c : Fin k, α₂ c = 1 := fun c ↦ Subsingleton.elim (α₂ c) 1
    rcases Nat.lt_or_ge 1 k₁ with hk₁_gt | hk₁_le
    · refine ⟨Fin.castAdd 1 ⟨0, hk₁⟩, Fin.castAdd 1 ⟨1, hk₁_gt⟩,
        fun h ↦ by simp [Fin.ext_iff] at h, ?_⟩
      rw [toCycleSet_sigma_eq_rowPerm, toCycleSet_sigma_eq_rowPerm,
        rowPerm_partitionTrivialCycleMatrix_castAdd, rowPerm_partitionTrivialCycleMatrix_castAdd,
        hα₂, hα₂]
    · have hk₁_eq : k₁ = 1 := by omega
      subst hk₁_eq; have hfib : fiberPerm part α₁ = 1 := Subsingleton.elim (fiberPerm part α₁) 1
      refine ⟨Fin.castAdd 1 0, Fin.natAdd 1 0, fun h ↦ ?_, ?_⟩
      · have h' := congr_arg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at h'; omega
      · rw [toCycleSet_sigma_eq_rowPerm, toCycleSet_sigma_eq_rowPerm,
          rowPerm_partitionTrivialCycleMatrix_castAdd, rowPerm_partitionTrivialCycleMatrix_natAdd,
          hα₂, hfib]

/-- On `partitionTrivialCycleMatrix`, every entry `M x y` has the same row permutation as `y`, i.e.,
`M.rowPerm (M x y) = M.rowPerm y`. -/
theorem rowPerm_partitionTrivialCycleMatrix_entry {k₁ k₂ k : ℕ}
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂))
    (x y : Fin (k₁ + k₂)) :
    (partitionTrivialCycleMatrix part α₁ α₂ hcomm).rowPerm
        (partitionTrivialCycleMatrix part α₁ α₂ hcomm x y) =
      (partitionTrivialCycleMatrix part α₁ α₂ hcomm).rowPerm y := by
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) x <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) y
  · rw [partitionTrivialCycleMatrix_castAdd_castAdd]
  · rw [partitionTrivialCycleMatrix_castAdd_natAdd,
      rowPerm_partitionTrivialCycleMatrix_natAdd, rowPerm_partitionTrivialCycleMatrix_natAdd]
  · rw [partitionTrivialCycleMatrix_natAdd_castAdd, rowPerm_partitionTrivialCycleMatrix_castAdd,
      rowPerm_partitionTrivialCycleMatrix_castAdd, part_fiberPerm part α₁ j₁]
  · rw [partitionTrivialCycleMatrix_natAdd_natAdd]

/-- The retraction of `partitionTrivialCycleMatrix part α₁ α₂ hcomm` is a trivial cycle set:
all left multiplications on `CycleSet.Ret M.toCycleSet` equal the identity. -/
theorem ret_partitionTrivialCycleMatrix_sigma_eq {k₁ k₂ k : ℕ}
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    let M := partitionTrivialCycleMatrix part α₁ α₂ hcomm
    ∀ q₁ q₂ : @CycleSet.Ret (Fin (k₁ + k₂)) M.toCycleSet,
      @CycleSet.sigma (@CycleSet.Ret (Fin (k₁ + k₂)) M.toCycleSet)
        (@CycleSet.instCycleSetRet (Fin (k₁ + k₂)) M.toCycleSet inferInstance) q₁ q₂ = q₂ := by
  intro M q₁ q₂
  let _ : CycleSet (Fin (k₁ + k₂)) := M.toCycleSet
  refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
  change @CycleSet.sigma (CycleSet.Ret (Fin (k₁ + k₂))) inferInstance
    (CycleSet.retMk x) (CycleSet.retMk y) = CycleSet.retMk y
  rw [CycleSet.sigma_retMk, CycleSet.retMk_eq_iff]
  exact rowPerm_partitionTrivialCycleMatrix_entry part α₁ α₂ hcomm x y

/-- The second iterated retraction of `partitionTrivialCycleMatrix` is always a subsingleton. -/
theorem subsingleton_iteratedRet_two_partitionTrivialCycleMatrix {k₁ k₂ k : ℕ}
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    let M := partitionTrivialCycleMatrix part α₁ α₂ hcomm
    Subsingleton (@CycleSet.IteratedRet 2 (Fin (k₁ + k₂)) M.toCycleSet inferInstance) := by
  intro M
  let _ : CycleSet (Fin (k₁ + k₂)) := M.toCycleSet
  have hsub1 : Subsingleton (CycleSet.Ret (CycleSet.Ret (Fin (k₁ + k₂)))) :=
    CycleSet.subsingleton_ret_iff.mpr fun q₁ q₂ ↦ Equiv.ext fun q ↦
      (ret_partitionTrivialCycleMatrix_sigma_eq part α₁ α₂ hcomm q₁ q).trans
        (ret_partitionTrivialCycleMatrix_sigma_eq part α₁ α₂ hcomm q₂ q).symm
  have hsub2 : Subsingleton (CycleSet.IteratedRet 1 (CycleSet.Ret (Fin (k₁ + k₂)))) :=
    (CycleSet.iteratedRetOneEquiv (CycleSet.Ret (Fin (k₁ + k₂)))).toEquiv.subsingleton_congr.mpr
      hsub1
  exact (CycleSet.iteratedRetSuccEquiv 1 (Fin (k₁ + k₂))).toEquiv.subsingleton_congr.mpr hsub2

/-- Every `partitionTrivialCycleMatrix` is a multipermutation cycle matrix (of level at most 2). -/
theorem isMultipermutation_partitionTrivialCycleMatrix {k₁ k₂ k : ℕ}
    (part : Fin k₁ → Fin k) (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    (partitionTrivialCycleMatrix part α₁ α₂ hcomm).IsMultipermutation :=
  ⟨2, subsingleton_iteratedRet_two_partitionTrivialCycleMatrix part α₁ α₂ hcomm⟩

/-- Sharp characterization of when `partitionTrivialCycleMatrix` has exact multipermutation level
$2$: for $k_1, k_2 > 0$ and a surjective partition map `part : Fin k₁ → Fin k`, the cycle matrix
has multipermutation level $2$ iff at least one coupling permutation $\alpha_1(c)$ or
$\alpha_2(c)$ is non-identity. -/
theorem isMultipermutationOfLevel_two_partitionTrivialCycleMatrix_iff {k₁ k₂ k : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (part : Fin k₁ → Fin k) (hsurj : Function.Surjective part)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // part x = c}) (α₂ : Fin k → Equiv.Perm (Fin k₂))
    (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    (partitionTrivialCycleMatrix part α₁ α₂ hcomm).IsMultipermutationOfLevel 2 ↔
      (∃ c : Fin k, α₁ c ≠ 1) ∨ (∃ c : Fin k, α₂ c ≠ 1) := by
  let M := partitionTrivialCycleMatrix part α₁ α₂ hcomm
  let _ : CycleSet (Fin (k₁ + k₂)) := M.toCycleSet
  rw [isMultipermutationOfLevel_iff, CycleSet.isMultipermutationOfLevel_succ_iff (r := 1) le_rfl,
    CycleSet.isMultipermutationOfLevel_one_iff]
  have htriv := ret_partitionTrivialCycleMatrix_sigma_eq part α₁ α₂ hcomm
  have heq : (∀ q₁ q₂ : CycleSet.Ret (Fin (k₁ + k₂)),
      CycleSet.sigma q₁ = CycleSet.sigma q₂) ↔ True :=
    ⟨fun _ ↦ _root_.trivial, fun _ q₁ q₂ ↦ Equiv.ext fun q ↦ (htriv q₁ q).trans (htriv q₂ q).symm⟩
  rw [heq, and_true, CycleSet.nontrivial_ret_iff]
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hall; obtain ⟨h1, h2⟩ := hall
    have hfib : fiberPerm part α₁ = 1 := (fiberPerm_eq_one_iff part α₁).mpr h1
    have hrow1 : ∀ z : Fin (k₁ + k₂), M.rowPerm z = 1 := fun z ↦
      Fin.addCases (fun i₁ ↦ by
        rw [rowPerm_partitionTrivialCycleMatrix_castAdd, h2, Equiv.Perm.sumCongr_one]
        exact Equiv.ext fun a ↦ by simp)
      (fun i₂ ↦ by
        rw [rowPerm_partitionTrivialCycleMatrix_natAdd, hfib, Equiv.Perm.sumCongr_one]
        exact Equiv.ext fun a ↦ by simp) z
    exact hxy ((toCycleSet_sigma_eq_rowPerm M x).trans
      ((hrow1 x).trans (hrow1 y).symm) |>.trans (toCycleSet_sigma_eq_rowPerm M y).symm)
  · rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hfib : fiberPerm part α₁ ≠ 1 := fun h ↦ hc ((fiberPerm_eq_one_iff part α₁).mp h c)
      refine ⟨Fin.castAdd k₂ ⟨0, hk₁⟩, Fin.natAdd k₁ ⟨0, hk₂⟩,
        fun hrow ↦ hfib (Equiv.ext fun j ↦ ?_)⟩
      have hj := Equiv.congr_fun hrow (Fin.castAdd k₂ j)
      change M (Fin.castAdd k₂ ⟨0, hk₁⟩) (Fin.castAdd k₂ j) =
        M (Fin.natAdd k₁ ⟨0, hk₂⟩) (Fin.castAdd k₂ j) at hj
      rw [partitionTrivialCycleMatrix_castAdd_castAdd,
        partitionTrivialCycleMatrix_natAdd_castAdd] at hj
      exact (Fin.castAdd_injective k₁ k₂ hj).symm
    · obtain ⟨i₁, hi₁⟩ := hsurj c
      refine ⟨Fin.castAdd k₂ i₁, Fin.natAdd k₁ ⟨0, hk₂⟩, fun hrow ↦ hc (Equiv.ext fun j ↦ ?_)⟩
      have hj := Equiv.congr_fun hrow (Fin.natAdd k₁ j)
      change M (Fin.castAdd k₂ i₁) (Fin.natAdd k₁ j) =
        M (Fin.natAdd k₁ ⟨0, hk₂⟩) (Fin.natAdd k₁ j) at hj
      rw [partitionTrivialCycleMatrix_castAdd_natAdd,
        partitionTrivialCycleMatrix_natAdd_natAdd, hi₁] at hj
      exact Fin.natAdd_injective (m := k₂) k₁ hj

/-- Counterexample showing that `partitionTrivialCycleMatrix` need not have multipermutation level
$2$ when all coupling permutations are the identity: taking `IntervalPartition.single` on `Fin 2`,
$k_2 = 2$, and identity permutations yields `trivial 4`, which has exact multipermutation level
$1$ rather than $2$. -/
theorem not_isMultipermutationOfLevel_two_single_identity :
    let P := IntervalPartition.single (k₁ := 2) (by decide)
    let M := P.trivialCycleMatrix (k₂ := 2) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ rfl)
    M.IsMultipermutationOfLevel 1 ∧ ¬ M.IsMultipermutationOfLevel 2 ∧ M.multipermLevel = 1 := by
  intro P M; let _ : CycleSet (Fin 4) := M.toCycleSet
  have hM : M = trivial 4 := by
    ext i j; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · change (partitionTrivialCycleMatrix P.blockOf (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ _ ↦ Commute.refl 1) (Fin.castAdd 2 i₁) (Fin.castAdd 2 j₁)).val = _
      rw [partitionTrivialCycleMatrix_castAdd_castAdd]; rfl
    · change (partitionTrivialCycleMatrix P.blockOf (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ _ ↦ Commute.refl 1) (Fin.castAdd 2 i₁) (Fin.natAdd 2 j₂)).val = _
      rw [partitionTrivialCycleMatrix_castAdd_natAdd]; rfl
    · change (partitionTrivialCycleMatrix P.blockOf (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ _ ↦ Commute.refl 1) (Fin.natAdd 2 i₂) (Fin.castAdd 2 j₁)).val = _
      rw [partitionTrivialCycleMatrix_natAdd_castAdd,
        (fiberPerm_eq_one_iff _ _).mpr (fun _ ↦ rfl)]; rfl
    · change (partitionTrivialCycleMatrix P.blockOf (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ _ ↦ Commute.refl 1) (Fin.natAdd 2 i₂) (Fin.natAdd 2 j₂)).val = _
      rw [partitionTrivialCycleMatrix_natAdd_natAdd]; rfl
  have hlvl1 : M.IsMultipermutationOfLevel 1 := by
    rw [hM, isMultipermutationOfLevel_iff, toCycleSet_trivial]
    exact CycleSet.isMultipermutationOfLevel_trivial
  refine ⟨hlvl1, fun hlvl2 ↦ ?_,
    @CycleSet.IsMultipermutationOfLevel.multipermLevel_eq (Fin 4) M.toCycleSet _ 1 hlvl1⟩
  have h12 : (1 : ℕ) = 2 :=
    @CycleSet.IsMultipermutationOfLevel.unique (Fin 4) M.toCycleSet _ 1 2 hlvl1 hlvl2
  omega

/-- Every finite abelian group `G` is isomorphic to both `M.permGroup` and `M.rightPermGroup`
for an explicitly constructed cycle matrix `M : CycleMatrix n` with `0 < n`. -/
theorem exists_cycleMatrix_permGroup_mulEquiv_of_commGroup
    (G : Type*) [CommGroup G] [Finite G] :
    ∃ (n : ℕ) (M : CycleMatrix n),
      0 < n ∧ Nonempty (M.permGroup ≃* G) ∧ Nonempty (M.rightPermGroup ≃* G) := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  let m := Fintype.card G
  have hm : 0 < m := Fintype.card_pos
  let e : Fin m ≃ G := (Fintype.equivFin G).symm
  let L : G →* Equiv.Perm (Fin m) :=
    { toFun := fun g ↦ e.symm.permCongr (Equiv.mulLeft g)
      map_one' := Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]
      map_mul' := fun _ _ ↦ Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply] }
  have hL_inj : Function.Injective L := fun g₁ g₂ h ↦ by
    simpa [L, Equiv.permCongr_apply] using Equiv.congr_fun h (e.symm 1)
  have hcomm : ∀ c₁ c₂ : Fin m, Commute (L (e c₁)) (L (e c₂)) := fun c₁ c₂ ↦ by
    change L (e c₁) * L (e c₂) = L (e c₂) * L (e c₁); rw [← L.map_mul, ← L.map_mul, mul_comm]
  let P := IntervalPartition.singletons m
  let M : CycleMatrix (m + m) := P.trivialCycleMatrix (fun _ ↦ 1) (fun c ↦ L (e c)) hcomm
  let φ : G →* Equiv.Perm (Fin (m + m)) :=
    { toFun := fun g ↦ finSumFinEquiv.permCongr (Equiv.Perm.sumCongr 1 (L g))
      map_one' := Equiv.ext fun x ↦ Fin.addCases (fun _ ↦ by simp [Equiv.permCongr_apply])
        (fun _ ↦ by simp [Equiv.permCongr_apply]) x
      map_mul' := fun _ _ ↦ Equiv.ext fun x ↦ Fin.addCases (fun _ ↦ by simp [Equiv.permCongr_apply])
        (fun _ ↦ by simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, map_mul]) x }
  have hφ_castAdd : ∀ g (i : Fin m), φ g (Fin.castAdd m i) = Fin.castAdd m i := fun g i ↦ by
    change finSumFinEquiv (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin m)) (L g)
      (finSumFinEquiv.symm (Fin.castAdd m i))) = Fin.castAdd m i
    rw [finSumFinEquiv_symm_apply_castAdd, Equiv.Perm.sumCongr_apply, Sum.map_inl,
      Equiv.Perm.coe_one, id_eq, finSumFinEquiv_apply_left]
  have hφ_natAdd : ∀ g (j : Fin m), φ g (Fin.natAdd m j) = Fin.natAdd m (L g j) := fun g j ↦ by
    change finSumFinEquiv (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin m)) (L g)
      (finSumFinEquiv.symm (Fin.natAdd m j))) = Fin.natAdd m (L g j)
    rw [finSumFinEquiv_symm_apply_natAdd, Equiv.Perm.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right]
  have hφ_inj : Function.Injective φ := fun g₁ g₂ h ↦ hL_inj <| Equiv.ext fun i ↦ by
    have hi := Equiv.congr_fun h (Fin.natAdd m i)
    rw [hφ_natAdd, hφ_natAdd] at hi; exact Fin.natAdd_injective (m := m) m hi
  have hrow_castAdd : ∀ i : Fin m, M.rowPerm (Fin.castAdd m i) = φ (e i) := fun i ↦ by
    change (partitionTrivialCycleMatrix P.blockOf (fun _ ↦ 1) (fun c ↦ L (e c)) hcomm).rowPerm
      (Fin.castAdd m i) = φ (e i)
    rw [rowPerm_partitionTrivialCycleMatrix_castAdd, IntervalPartition.blockOf_singletons]; rfl
  have hrow_natAdd : ∀ j : Fin m, M.rowPerm (Fin.natAdd m j) = φ 1 := fun j ↦ by
    change (partitionTrivialCycleMatrix P.blockOf (fun _ ↦ 1) (fun c ↦ L (e c)) hcomm).rowPerm
      (Fin.natAdd m j) = φ 1
    rw [rowPerm_partitionTrivialCycleMatrix_natAdd, (fiberPerm_eq_one_iff _ _).mpr (fun _ ↦ rfl),
      map_one]
    exact Equiv.ext fun x ↦ Fin.addCases (fun _ ↦ by simp [Equiv.permCongr_apply])
      (fun _ ↦ by simp [Equiv.permCongr_apply]) x
  have hrange_row : Set.range M.rowPerm = (φ.range : Set (Equiv.Perm (Fin (m + m)))) := by
    ext σ; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Fin.addCases (fun i ↦ hrow_castAdd i ▸ ⟨e i, rfl⟩)
        (fun j ↦ hrow_natAdd j ▸ ⟨1, rfl⟩) x,
      fun ⟨g, hg⟩ ↦ ⟨Fin.castAdd m (e.symm g), by rw [hrow_castAdd, e.apply_symm_apply, hg]⟩⟩
  have hpermGroup_eq : M.permGroup = φ.range := by
    change Subgroup.closure (Set.range M.rowPerm) = φ.range; rw [hrange_row, Subgroup.closure_eq]
  have hright_castAdd : ∀ i : Fin m, M.toYBESolution.rightPerm (Fin.castAdd m i) = φ (e i) := by
    intro i; ext x; rw [toYBESolution_rightPerm_apply]
    refine Fin.addCases (fun x₁ ↦ ?_) (fun x₂ ↦ ?_) x
    · have hinv : (M.rowPerm (Fin.castAdd m x₁)).symm (Fin.castAdd m i) = Fin.castAdd m i := by
        rw [(M.rowPerm (Fin.castAdd m x₁)).symm_apply_eq, hrow_castAdd, hφ_castAdd]
      rw [hinv]; change (partitionTrivialCycleMatrix P.blockOf (fun _ ↦ 1) (fun c ↦ L (e c))
        hcomm (Fin.castAdd m i) (Fin.castAdd m x₁)).val = (φ (e i) (Fin.castAdd m x₁)).val
      rw [partitionTrivialCycleMatrix_castAdd_castAdd, hφ_castAdd]
    · have hinv : (M.rowPerm (Fin.natAdd m x₂)).symm (Fin.castAdd m i) = Fin.castAdd m i := by
        rw [(M.rowPerm (Fin.natAdd m x₂)).symm_apply_eq, hrow_natAdd, map_one,
          Equiv.Perm.coe_one, id_eq]
      rw [hinv]; change (partitionTrivialCycleMatrix P.blockOf (fun _ ↦ 1) (fun c ↦ L (e c))
        hcomm (Fin.castAdd m i) (Fin.natAdd m x₂)).val = (φ (e i) (Fin.natAdd m x₂)).val
      rw [partitionTrivialCycleMatrix_castAdd_natAdd, IntervalPartition.blockOf_singletons,
        hφ_natAdd]
  have hright_natAdd : ∀ j : Fin m, M.toYBESolution.rightPerm (Fin.natAdd m j) = φ 1 := by
    intro j; ext x; rw [toYBESolution_rightPerm_apply]
    refine Fin.addCases (fun x₁ ↦ ?_) (fun x₂ ↦ ?_) x
    · let y₂ := (L (e x₁)).symm j
      have hinv : (M.rowPerm (Fin.castAdd m x₁)).symm (Fin.natAdd m j) = Fin.natAdd m y₂ := by
        rw [(M.rowPerm (Fin.castAdd m x₁)).symm_apply_eq, hrow_castAdd, hφ_natAdd,
          Equiv.apply_symm_apply]
      rw [hinv]; change (partitionTrivialCycleMatrix P.blockOf (fun _ ↦ 1) (fun c ↦ L (e c))
        hcomm (Fin.natAdd m y₂) (Fin.castAdd m x₁)).val = (φ 1 (Fin.castAdd m x₁)).val
      rw [partitionTrivialCycleMatrix_natAdd_castAdd,
        (fiberPerm_eq_one_iff _ _).mpr (fun _ ↦ rfl), Equiv.Perm.coe_one, id_eq, map_one,
        Equiv.Perm.coe_one, id_eq]
    · have hinv : (M.rowPerm (Fin.natAdd m x₂)).symm (Fin.natAdd m j) = Fin.natAdd m j := by
        rw [(M.rowPerm (Fin.natAdd m x₂)).symm_apply_eq, hrow_natAdd, map_one,
          Equiv.Perm.coe_one, id_eq]
      rw [hinv]; change (partitionTrivialCycleMatrix P.blockOf (fun _ ↦ 1) (fun c ↦ L (e c))
        hcomm (Fin.natAdd m j) (Fin.natAdd m x₂)).val = (φ 1 (Fin.natAdd m x₂)).val
      rw [partitionTrivialCycleMatrix_natAdd_natAdd, map_one, Equiv.Perm.coe_one, id_eq]
  have hrange_right :
      Set.range M.toYBESolution.rightPerm = (φ.range : Set (Equiv.Perm (Fin (m + m)))) := by
    ext σ; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Fin.addCases (fun i ↦ hright_castAdd i ▸ ⟨e i, rfl⟩)
        (fun j ↦ hright_natAdd j ▸ ⟨1, rfl⟩) x,
      fun ⟨g, hg⟩ ↦ ⟨Fin.castAdd m (e.symm g), by rw [hright_castAdd, e.apply_symm_apply, hg]⟩⟩
  have hrightPermGroup_eq : M.rightPermGroup = φ.range := by
    rw [rightPermGroup_def, hrange_right, Subgroup.closure_eq]
  have e_iso : G ≃* φ.range := MonoidHom.ofInjective hφ_inj
  exact ⟨m + m, M, Nat.add_pos_left hm m,
    ⟨((MulEquiv.subgroupCongr hpermGroup_eq).trans e_iso.symm)⟩,
    ⟨((MulEquiv.subgroupCongr hrightPermGroup_eq).trans e_iso.symm)⟩⟩

end MultipermutationAndAbelian

end CycleMatrix

namespace IntervalPartition

/-- Specialization of the level-2 multipermutation equivalence to an `IntervalPartition`. -/
theorem isMultipermutationOfLevel_two_iff {k₁ k₂ k : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (P : IntervalPartition k₁ k)
    (α₁ : ∀ c : Fin k, Equiv.Perm {x : Fin k₁ // P.blockOf x = c})
    (α₂ : Fin k → Equiv.Perm (Fin k₂)) (hcomm : ∀ c₁ c₂ : Fin k, Commute (α₂ c₁) (α₂ c₂)) :
    (P.trivialCycleMatrix α₁ α₂ hcomm).IsMultipermutationOfLevel 2 ↔
      (∃ c : Fin k, α₁ c ≠ 1) ∨ (∃ c : Fin k, α₂ c ≠ 1) :=
  CycleMatrix.isMultipermutationOfLevel_two_partitionTrivialCycleMatrix_iff
    hk₁ hk₂ P.blockOf P.blockOf_surjective α₁ α₂ hcomm

end IntervalPartition

end Papers.arxiv_2303_09398
