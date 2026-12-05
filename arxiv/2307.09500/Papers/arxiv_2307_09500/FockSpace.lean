module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Fermionic Fock Space, Canonical Anticommutation Relations, and Single-Hole Sector

This module constructs the canonical fermionic Fock space on a finite site set `V` with `N`
flavors `Fin N` via the exterior algebra `ExteriorAlgebra ℝ ((V ×ₗ Fin N) → ℝ)`, together with
fermionic creation and annihilation operators (`createOp`, `annihilateOp`), number operators
(`numOp`, `siteNumOp`, `flavorNumOp`, `totalNumOp`), global `𝔰𝔩_N` flavor raising/lowering
operators (`flavorRaiseLower`), the occupation-subset basis (`fockBasis`), and the `U = ∞`
single-hole subspace (`SingleHoleSubspace`).

## Main declarations

* `FockSpace`: the real fermionic Fock space `ExteriorAlgebra ℝ ((V ×ₗ Fin N) → ℝ)`.
* `vacuum`, `createOp`, `annihilateOp`: Fock vacuum and fermionic creation/annihilation operators.
* `createOp_comp_createOp_anticomm`, `annihilateOp_comp_annihilateOp_anticomm`,
  `annihilateOp_comp_createOp_anticomm`: canonical anticommutation relations (CAR).
* `numOp`, `siteNumOp`, `flavorNumOp`, `totalNumOp`, `flavorRaiseLower`: occupation and global
  flavor operators.
* `fockBasis`, `fockBasis_empty`, `createOp_fockBasis`, `annihilateOp_fockBasis`: canonical Fock
  basis indexed by finite subsets of `V ×ₗ Fin N`.
* `IsSingleOccupancy`, `IsSingleHoleConfig`, `SingleHoleSubspace`: single-occupancy (`U = ∞`)
  and single-hole subspace of the Fock space.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Eqs. (1)–(4), Footnote 1): vacuum `\vacuum`, creation/annihilation operators `c^\dagger_{i,a}`,
  `c_{i,a}`, on-site density `n_i = \sum_{a=1}^N c^\dagger_{i,a} c_{i,a}`, no-double-occupancy
  (`U = ∞`) single-hole sector, and global `SU(N)` flavor raising/lowering operators.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_09500

/-! ### 1. Fock space, vacuum, and creation/annihilation operators -/

section Operators

variable {V : Type*} {N : ℕ}

/-- The fermionic Fock space over a site set `V` with `N` flavors, realized as the exterior
algebra of the single-particle mode space `(V ×ₗ Fin N) → ℝ`. -/
abbrev FockSpace (V : Type*) (N : ℕ) :=
  ExteriorAlgebra ℝ ((V ×ₗ Fin N) → ℝ)

/-- Helper embedding a site-flavor pair `(i, a)` into the lexicographically ordered mode index
`V ×ₗ Fin N`. -/
@[expose] def modeIdx (i : V) (a : Fin N) : V ×ₗ Fin N :=
  toLex (i, a)

/-- The dual coordinate projection onto mode `(i, a)` in `(V ×ₗ Fin N) → ℝ`. -/
@[expose] noncomputable def modeProj (V : Type*) (N : ℕ) (i : V) (a : Fin N) :
    Module.Dual ℝ ((V ×ₗ Fin N) → ℝ) :=
  LinearMap.proj (R := ℝ) (φ := fun _ : V ×ₗ Fin N ↦ ℝ) (modeIdx i a)

/-- The fermionic Fock vacuum state `|∅⟩`, represented by the multiplicative identity `1` of the
exterior algebra. -/
@[expose] def vacuum : FockSpace V N := 1

/-- Definitional expansion of `vacuum`. -/
theorem vacuum_def : (vacuum : FockSpace V N) = 1 := rfl

/-- The fermionic creation operator `c†_{i,a}` at site `i` and flavor `a`, acting by left
exterior multiplication with the single-particle basis vector `Pi.single (modeIdx i a) 1`. -/
@[expose] noncomputable def createOp [DecidableEq V] (i : V) (a : Fin N) :
    Module.End ℝ (FockSpace V N) :=
  LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ (Pi.single (modeIdx i a) 1))

/-- Definitional expansion of `createOp`. -/
theorem createOp_def [DecidableEq V] (i : V) (a : Fin N) :
    createOp i a = LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ (Pi.single (modeIdx i a) 1)) := rfl

/-- Evaluation of `createOp i a` on a Fock state `ψ`. -/
theorem createOp_apply [DecidableEq V] (i : V) (a : Fin N) (ψ : FockSpace V N) :
    createOp i a ψ = ExteriorAlgebra.ι ℝ (Pi.single (modeIdx i a) 1) * ψ := rfl

/-- The fermionic annihilation operator `c_{i,a}` at site `i` and flavor `a`, acting by left
interior contraction with `modeProj V N i a`. -/
@[expose] noncomputable def annihilateOp (i : V) (a : Fin N) : Module.End ℝ (FockSpace V N) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ ((V ×ₗ Fin N) → ℝ))) (modeProj V N i a)

/-- Definitional expansion of `annihilateOp`. -/
theorem annihilateOp_def (i : V) (a : Fin N) :
    annihilateOp (V := V) (N := N) i a =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ ((V ×ₗ Fin N) → ℝ)))
        (modeProj V N i a) := rfl

/-- Evaluation of `annihilateOp i a` on a Fock state `ψ`. -/
theorem annihilateOp_apply (i : V) (a : Fin N) (ψ : FockSpace V N) :
    annihilateOp i a ψ =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ ((V ×ₗ Fin N) → ℝ)))
        (modeProj V N i a) ψ := rfl

/-- Annihilation operators annihilate the Fock vacuum `|∅⟩`. -/
@[simp]
theorem annihilateOp_vacuum (i : V) (a : Fin N) :
    annihilateOp i a (vacuum : FockSpace V N) = 0 := by
  simp [vacuum_def, annihilateOp_apply]

/-- Creation operators anticommute: `c†_{i,a} c†_{j,b} + c†_{j,b} c†_{i,a} = 0`. -/
theorem createOp_comp_createOp_anticomm [DecidableEq V] (i j : V) (a b : Fin N) :
    createOp i a ∘ₗ createOp j b + createOp j b ∘ₗ createOp i a = 0 := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, createOp_apply, LinearMap.zero_apply,
    ← mul_assoc, ← add_mul]
  rw [ExteriorAlgebra.ι_add_mul_swap, zero_mul]

/-- Creation operators square to zero (Pauli exclusion): `c†_{i,a} c†_{i,a} = 0`. -/
theorem createOp_comp_createOp_self [DecidableEq V] (i : V) (a : Fin N) :
    createOp i a ∘ₗ createOp i a = 0 := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, createOp_apply, LinearMap.zero_apply, ← mul_assoc]
  rw [ExteriorAlgebra.ι_sq_zero, zero_mul]

/-- Annihilation operators anticommute: `c_{i,a} c_{j,b} + c_{j,b} c_{i,a} = 0`. -/
theorem annihilateOp_comp_annihilateOp_anticomm (i j : V) (a b : Fin N) :
    annihilateOp (N := N) i a ∘ₗ annihilateOp j b + annihilateOp j b ∘ₗ annihilateOp i a = 0 := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, annihilateOp_apply, LinearMap.zero_apply]
  rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel]

/-- Annihilation operators square to zero: `c_{i,a} c_{i,a} = 0`. -/
theorem annihilateOp_comp_annihilateOp_self (i : V) (a : Fin N) :
    annihilateOp (N := N) i a ∘ₗ annihilateOp i a = 0 := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, annihilateOp_apply, LinearMap.zero_apply]
  exact CliffordAlgebra.contractLeft_contractLeft (modeProj V N i a) ψ

/-- Canonical anticommutation relation between annihilation and creation operators:
`c_{i,a} c†_{j,b} + c†_{j,b} c_{i,a} = δ_{(i,a),(j,b)} · 1`. -/
theorem annihilateOp_comp_createOp_anticomm [DecidableEq V] (i j : V) (a b : Fin N) :
    annihilateOp i a ∘ₗ createOp j b + createOp j b ∘ₗ annihilateOp i a =
      if (i, a) = (j, b) then (1 : Module.End ℝ (FockSpace V N)) else 0 := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, annihilateOp_apply, createOp_apply]
  rw [CliffordAlgebra.contractLeft_ι_mul, sub_add_cancel]
  by_cases h : (i, a) = (j, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [modeProj, modeIdx, one_apply_eq_self]
  · have hne : modeIdx j b ≠ modeIdx i a := by
      intro heq
      exact h (Prod.ext (congr_arg (fun x ↦ (ofLex x).1) heq).symm
        (congr_arg (fun x ↦ (ofLex x).2) heq).symm)
    simp only [h, ↓reduceIte, LinearMap.zero_apply, modeProj, LinearMap.proj_apply]
    rw [Pi.single_eq_of_ne hne.symm, zero_smul]

/-- Swapping `c_{i,a}` past `c†_{j,b}` when `(i, a) ≠ (j, b)` introduces a minus sign. -/
theorem annihilateOp_createOp_of_ne [DecidableEq V] {i j : V} {a b : Fin N}
    (h : (i, a) ≠ (j, b)) (ψ : FockSpace V N) :
    annihilateOp i a (createOp j b ψ) = - createOp j b (annihilateOp i a ψ) := by
  have hcar := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm i j a b) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, h, ↓reduceIte, LinearMap.zero_apply] at hcar
  exact eq_neg_of_add_eq_zero_left hcar

/-- Swapping `c_{i,a}` past `c†_{i,a}` satisfies
`c_{i,a} (c†_{i,a} ψ) = ψ - c†_{i,a} (c_{i,a} ψ)`. -/
theorem annihilateOp_createOp_self [DecidableEq V] (i : V) (a : Fin N) (ψ : FockSpace V N) :
    annihilateOp i a (createOp i a ψ) = ψ - createOp i a (annihilateOp i a ψ) := by
  have hcar := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm i i a a) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ↓reduceIte, one_apply_eq_self] at hcar
  exact eq_sub_of_add_eq hcar

end Operators

/-! ### 2. Number operators and global flavor operators -/

section NumberAndFlavorOps

variable {V : Type*} {N : ℕ}

/-- The mode number operator `n_{i,a} = c†_{i,a} c_{i,a}` for site `i` and flavor `a`. -/
@[expose] noncomputable def numOp [DecidableEq V] (i : V) (a : Fin N) :
    Module.End ℝ (FockSpace V N) :=
  createOp i a ∘ₗ annihilateOp i a

/-- Definitional expansion of `numOp`. -/
theorem numOp_def [DecidableEq V] (i : V) (a : Fin N) :
    numOp i a = createOp i a ∘ₗ annihilateOp i a := rfl

/-- Evaluation of `numOp i a` on a Fock state `ψ`. -/
theorem numOp_apply [DecidableEq V] (i : V) (a : Fin N) (ψ : FockSpace V N) :
    numOp i a ψ = createOp i a (annihilateOp i a ψ) := rfl

/-- The on-site fermion number operator `n_i = ∑_{a=1}^N c†_{i,a} c_{i,a}` (Eq. (2)). -/
@[expose] noncomputable def siteNumOp [DecidableEq V] (i : V) : Module.End ℝ (FockSpace V N) :=
  ∑ a : Fin N, numOp i a

/-- Definitional expansion of `siteNumOp`. -/
theorem siteNumOp_def [DecidableEq V] (i : V) :
    siteNumOp (N := N) i = ∑ a : Fin N, numOp i a := rfl

/-- Evaluation of `siteNumOp i` on a Fock state `ψ`. -/
@[simp]
theorem siteNumOp_apply [DecidableEq V] (i : V) (ψ : FockSpace V N) :
    siteNumOp i ψ = ∑ a : Fin N, numOp i a ψ := by
  simp [siteNumOp_def]

/-- The global flavor occupation operator `N_a = ∑_{i ∈ V} c†_{i,a} c_{i,a}`. -/
@[expose] noncomputable def flavorNumOp [Fintype V] [DecidableEq V] (a : Fin N) :
    Module.End ℝ (FockSpace V N) :=
  ∑ i : V, numOp i a

/-- Definitional expansion of `flavorNumOp`. -/
theorem flavorNumOp_def [Fintype V] [DecidableEq V] (a : Fin N) :
    flavorNumOp a = ∑ i : V, numOp i a := rfl

/-- Evaluation of `flavorNumOp a` on a Fock state `ψ`. -/
@[simp]
theorem flavorNumOp_apply [Fintype V] [DecidableEq V] (a : Fin N) (ψ : FockSpace V N) :
    flavorNumOp a ψ = ∑ i : V, numOp i a ψ := by
  simp [flavorNumOp_def]

/-- The total fermion number operator `N_tot = ∑_{i ∈ V} n_i`. -/
@[expose] noncomputable def totalNumOp [Fintype V] [DecidableEq V] : Module.End ℝ (FockSpace V N) :=
  ∑ i : V, siteNumOp i

/-- Definitional expansion of `totalNumOp`. -/
theorem totalNumOp_def [Fintype V] [DecidableEq V] :
    (totalNumOp : Module.End ℝ (FockSpace V N)) = ∑ i : V, siteNumOp i := rfl

/-- Evaluation of `totalNumOp` on a Fock state `ψ`. -/
@[simp]
theorem totalNumOp_apply [Fintype V] [DecidableEq V] (ψ : FockSpace V N) :
    totalNumOp ψ = ∑ i : V, siteNumOp i ψ := by
  simp [totalNumOp_def]

/-- The global flavor transfer (raising/lowering) operator `E_{ab} = ∑_{i ∈ V} c†_{i,a} c_{i,b}`
generating the `𝔰𝔩_N` flavor algebra on the Fock space. -/
@[expose] noncomputable def flavorRaiseLower [Fintype V] [DecidableEq V] (a b : Fin N) :
    Module.End ℝ (FockSpace V N) :=
  ∑ i : V, createOp i a ∘ₗ annihilateOp i b

/-- Definitional expansion of `flavorRaiseLower`. -/
theorem flavorRaiseLower_def [Fintype V] [DecidableEq V] (a b : Fin N) :
    flavorRaiseLower a b = ∑ i : V, createOp i a ∘ₗ annihilateOp i b := rfl

/-- Evaluation of `flavorRaiseLower a b` on a Fock state `ψ`. -/
@[simp]
theorem flavorRaiseLower_apply [Fintype V] [DecidableEq V] (a b : Fin N) (ψ : FockSpace V N) :
    flavorRaiseLower a b ψ = ∑ i : V, createOp i a (annihilateOp i b ψ) := by
  simp [flavorRaiseLower_def]

end NumberAndFlavorOps

/-! ### 3. Fock occupation basis and single-hole subspace -/

section OccupancyPredicates

variable {V : Type*} [DecidableEq V] {N : ℕ}

/-- A configuration `S : Finset (V ×ₗ Fin N)` satisfies the `U = ∞` no-double-occupancy constraint
if every site `i ∈ V` hosts at most one fermion. -/
@[expose] def IsSingleOccupancy (S : Finset (V ×ₗ Fin N)) : Prop :=
  ∀ i : V, (S.filter (fun p ↦ (ofLex p).1 = i)).card ≤ 1

/-- Definitional expansion of `IsSingleOccupancy`. -/
theorem isSingleOccupancy_def (S : Finset (V ×ₗ Fin N)) :
    IsSingleOccupancy S ↔ ∀ i : V, (S.filter (fun p ↦ (ofLex p).1 = i)).card ≤ 1 := Iff.rfl

/-- Characterization of `IsSingleOccupancy`. -/
@[simp]
theorem isSingleOccupancy_iff {S : Finset (V ×ₗ Fin N)} :
    IsSingleOccupancy S ↔ ∀ i : V, (S.filter (fun p ↦ (ofLex p).1 = i)).card ≤ 1 := Iff.rfl

/-- A configuration `S : Finset (V ×ₗ Fin N)` is a `U = ∞` single-hole configuration if it has no
doubly occupied sites and contains `Fintype.card V - 1` fermions (one empty site). -/
@[expose] def IsSingleHoleConfig [Fintype V] (S : Finset (V ×ₗ Fin N)) : Prop :=
  IsSingleOccupancy S ∧ S.card + 1 = Fintype.card V

/-- Definitional expansion of `IsSingleHoleConfig`. -/
theorem isSingleHoleConfig_def [Fintype V] (S : Finset (V ×ₗ Fin N)) :
    IsSingleHoleConfig S ↔ IsSingleOccupancy S ∧ S.card + 1 = Fintype.card V := Iff.rfl

/-- Characterization of `IsSingleHoleConfig`. -/
@[simp]
theorem isSingleHoleConfig_iff [Fintype V] {S : Finset (V ×ₗ Fin N)} :
    IsSingleHoleConfig S ↔ IsSingleOccupancy S ∧ S.card + 1 = Fintype.card V := Iff.rfl

end OccupancyPredicates

section BasisHelpers

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

private lemma extProd_mul_of_mem {α : Type*} {v : α → M} {p : α} :
    ∀ {l : List α}, p ∈ l →
      ExteriorAlgebra.ι ℝ (v p) * (l.map (fun q ↦ ExteriorAlgebra.ι ℝ (v q))).prod = 0
  | [], h => by simp at h
  | q :: t, h => by
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.mp h with rfl | ht
    · rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
    · have hswap : ExteriorAlgebra.ι ℝ (v p) * ExteriorAlgebra.ι ℝ (v q) =
          - (ExteriorAlgebra.ι ℝ (v q) * ExteriorAlgebra.ι ℝ (v p)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      rw [hswap, neg_mul, mul_assoc, extProd_mul_of_mem ht, mul_zero, neg_zero]

private lemma extProd_insert_sorted {α : Type*} [LinearOrder α] {v : α → M} {p : α} :
    ∀ {l : List α}, l.Pairwise (· < ·) → p ∉ l →
      ExteriorAlgebra.ι ℝ (v p) * (l.map (fun q ↦ ExteriorAlgebra.ι ℝ (v q))).prod =
        ((-1 : ℝ) ^ (l.filter (fun q ↦ decide (q < p))).length) •
          ((l.orderedInsert (· ≤ ·) p).map (fun q ↦ ExteriorAlgebra.ι ℝ (v q))).prod
  | [], _, _ => by
    simp
  | q :: t, hp, hnot => by
    have hqt : q < p ∨ p < q := lt_or_gt_of_ne (fun heq ↦ hnot (heq ▸ List.mem_cons_self))
    have ht_pair : t.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
    have hnot_t : p ∉ t := fun hpt ↦ hnot (List.mem_cons_of_mem _ hpt)
    rcases hqt with hlt | hgt
    · have hle : ¬ (p ≤ q) := not_le.mpr hlt
      simp only [List.orderedInsert_cons, hle, ↓reduceIte, List.map_cons,
        List.prod_cons, ← mul_assoc, List.filter_cons, decide_eq_true hlt, List.length_cons,
        pow_succ']
      have hswap : ExteriorAlgebra.ι ℝ (v p) * ExteriorAlgebra.ι ℝ (v q) =
          - (ExteriorAlgebra.ι ℝ (v q) * ExteriorAlgebra.ι ℝ (v p)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      rw [hswap, neg_mul, mul_assoc, extProd_insert_sorted ht_pair hnot_t,
        mul_smul_comm, ← neg_smul, neg_one_mul]
    · have hle : p ≤ q := le_of_lt hgt
      have hnot_lt : ¬ (q < p) := not_lt.mpr hle
      have hall : ∀ r ∈ t, ¬ (r < p) := fun r hr ↦
        not_lt.mpr (le_trans hle (le_of_lt ((List.pairwise_cons.mp hp).1 r hr)))
      have hfilt_t : (t.filter (fun r ↦ decide (r < p))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro r hr
        simp [hall r hr]
      simp [List.orderedInsert_cons, hle, hnot_lt, hfilt_t, ← mul_assoc]

private lemma sort_orderedInsert_eq {α : Type*} [LinearOrder α] (S : Finset α) (p : α)
    (hp : p ∉ S) :
    (S.sort (· ≤ ·)).orderedInsert (· ≤ ·) p = (insert p S).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    ((S.pairwise_sort (· ≤ ·)).orderedInsert p _) ((insert p S).pairwise_sort (· ≤ ·)) ?_
  refine (List.perm_orderedInsert (· ≤ ·) p (S.sort (· ≤ ·))).trans ?_
  rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, Finset.sort_eq, Finset.sort_eq]
  exact (Finset.insert_val_of_notMem hp).symm

end BasisHelpers

section BasisAndSubspace

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- The canonical occupation-subset basis of `FockSpace V N`, indexed by finite subsets
`S : Finset (V ×ₗ Fin N)` in lexicographic order. -/
@[expose] noncomputable def fockBasis :
    Module.Basis (Finset (V ×ₗ Fin N)) ℝ (FockSpace V N) :=
  (Pi.basisFun ℝ (V ×ₗ Fin N)).ExteriorAlgebra

/-- Definitional expansion of `fockBasis`. -/
theorem fockBasis_def :
    (fockBasis : Module.Basis (Finset (V ×ₗ Fin N)) ℝ (FockSpace V N)) =
      (Pi.basisFun ℝ (V ×ₗ Fin N)).ExteriorAlgebra := rfl

private noncomputable def modeProdList (l : List (V ×ₗ Fin N)) : FockSpace V N :=
  (l.map (fun p ↦ ExteriorAlgebra.ι ℝ (Pi.single p 1))).prod

private lemma fockBasis_eq_modeProdList (S : Finset (V ×ₗ Fin N)) :
    (fockBasis S : FockSpace V N) = modeProdList (S.sort (· ≤ ·)) := by
  rw [fockBasis_def, ExteriorAlgebra.basis_apply_ofCard _ (rfl : S.card = S.card)]
  dsimp only [ExteriorAlgebra.ιMulti_family]
  rw [ExteriorAlgebra.ιMulti_apply, modeProdList]
  congr 1
  rw [List.ofFn_eq_map]
  simp only [Function.comp_apply, Pi.basisFun_apply]
  change List.map ((fun p ↦ ExteriorAlgebra.ι ℝ (Pi.single p (1 : ℝ))) ∘
      fun k : Fin S.card ↦ (S.orderEmbOfFin rfl k : V ×ₗ Fin N)) (List.finRange S.card) = _
  rw [← List.map_map]
  congr 1
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) ?_
    (S.pairwise_sort (· ≤ ·)) ?_
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_finRange]
    exact (S.orderEmbOfFin rfl).monotone (le_of_lt hij)
  · rw [← Multiset.coe_eq_coe, Finset.sort_eq]
    refine (Multiset.Nodup.ext ?_ S.nodup).mpr fun x ↦ ?_
    · rw [Multiset.coe_nodup]
      exact (List.nodup_finRange _).map
        (fun i j hij ↦ (S.orderIsoOfFin rfl).injective (Subtype.val_injective hij))
    · simp only [Multiset.mem_coe, List.mem_map, List.mem_finRange, true_and, Finset.mem_val]
      refine ⟨?_, fun hx ↦ ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩, ?_⟩⟩
      · rintro ⟨k, rfl⟩
        exact S.orderEmbOfFin_mem rfl k
      · exact congr_arg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)

/-- The empty subset basis element `fockBasis ∅` equals the vacuum state `vacuum`. -/
@[simp]
theorem fockBasis_empty : (fockBasis (∅ : Finset (V ×ₗ Fin N)) : FockSpace V N) = vacuum := by
  rw [fockBasis_eq_modeProdList]
  simp [modeProdList, vacuum_def]

/-- Action of `createOp i a` on `fockBasis S`: vanishes if `modeIdx i a ∈ S`, and otherwise
produces `(-1)^(S.filter (· < modeIdx i a)).card • fockBasis (insert (modeIdx i a) S)`. -/
theorem createOp_fockBasis (i : V) (a : Fin N) (S : Finset (V ×ₗ Fin N)) :
    createOp i a (fockBasis S) =
      if modeIdx i a ∈ S then 0
      else ((-1 : ℝ) ^ (S.filter (· < modeIdx i a)).card) •
        fockBasis (insert (modeIdx i a) S) := by
  classical
  rw [createOp_apply, fockBasis_eq_modeProdList]
  by_cases hmem : modeIdx i a ∈ S
  · simp only [hmem, ↓reduceIte]
    exact extProd_mul_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hmem)
  · simp only [hmem, ↓reduceIte]
    have hnot_sort : modeIdx i a ∉ S.sort (· ≤ ·) := by
      rwa [Finset.mem_sort]
    have hsort_pair : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
      ((S.pairwise_sort (· ≤ ·)).and (Finset.sort_nodup _ _)).imp
        (fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne)
    rw [modeProdList,
      extProd_insert_sorted (v := fun p : V ×ₗ Fin N ↦ Pi.single p (1 : ℝ)) hsort_pair hnot_sort,
      fockBasis_eq_modeProdList, modeProdList, sort_orderedInsert_eq S (modeIdx i a) hmem]
    have hlen : ((S.sort (· ≤ ·)).filter (fun q ↦ decide (q < modeIdx i a))).length =
        (S.filter (· < modeIdx i a)).card := by
      rw [← Multiset.coe_card, ← Multiset.filter_coe, Finset.sort_eq]
      rfl
    rw [hlen]

/-- Action of `annihilateOp i a` on `fockBasis S`: vanishes if `modeIdx i a ∉ S`, and otherwise
produces `(-1)^(S.filter (· < modeIdx i a)).card • fockBasis (S.erase (modeIdx i a))`. -/
theorem annihilateOp_fockBasis (i : V) (a : Fin N) (S : Finset (V ×ₗ Fin N)) :
    annihilateOp i a (fockBasis S) =
      if modeIdx i a ∈ S then
        ((-1 : ℝ) ^ (S.filter (· < modeIdx i a)).card) • fockBasis (S.erase (modeIdx i a))
      else 0 := by
  classical
  by_cases hmem : modeIdx i a ∈ S
  · simp only [hmem, ↓reduceIte]
    set S' := S.erase (modeIdx i a)
    have hnot : modeIdx i a ∉ S' := Finset.notMem_erase (modeIdx i a) S
    have hins : insert (modeIdx i a) S' = S := Finset.insert_erase hmem
    have hfilt : (S'.filter (· < modeIdx i a)).card = (S.filter (· < modeIdx i a)).card := by
      congr 1
      ext p
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hpS⟩, hlt⟩ ↦ ⟨hpS, hlt⟩, fun ⟨hpS, hlt⟩ ↦ ⟨⟨?_, hpS⟩, hlt⟩⟩
      rintro rfl
      exact lt_irrefl _ hlt
    have hcre : createOp i a (fockBasis S') =
        ((-1 : ℝ) ^ (S.filter (· < modeIdx i a)).card) • fockBasis S := by
      simp only [createOp_fockBasis, hnot, ↓reduceIte, hins, hfilt]
    have hann_cre := annihilateOp_createOp_self i a (fockBasis S')
    rw [hcre, map_smul] at hann_cre
    have hself := congr_arg
      (fun ψ ↦ ((-1 : ℝ) ^ (S.filter (· < modeIdx i a)).card) • ψ) hann_cre
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at hself
    rw [hself]
    have hzero : ∀ U : Finset (V ×ₗ Fin N), modeIdx i a ∉ U →
        annihilateOp i a (fockBasis U) = 0 := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro _
        rw [fockBasis_empty, annihilateOp_vacuum]
      | @insert q T hq ih =>
        intro hnot'
        have hq_ne : q ≠ modeIdx i a := by
          rintro rfl
          exact hnot' (Finset.mem_insert_self _ _)
        have hnotT : modeIdx i a ∉ T := fun hT ↦ hnot' (Finset.mem_insert_of_mem hT)
        have hcreT := createOp_fockBasis (ofLex q).1 (ofLex q).2 T
        have hq' : modeIdx (ofLex q).1 (ofLex q).2 = q := rfl
        simp only [hq', hq, ↓reduceIte] at hcreT
        have hstep := congr_arg
          (fun ψ ↦ ((-1 : ℝ) ^ (T.filter (· < q)).card) • annihilateOp i a ψ) hcreT
        rw [map_smul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          one_smul] at hstep
        have hpair_ne : ((ofLex q).1, (ofLex q).2) ≠ (i, a) := fun heq ↦
          hq_ne (Prod.ext (congr_arg Prod.fst heq) (congr_arg Prod.snd heq))
        rw [← hstep, annihilateOp_createOp_of_ne hpair_ne.symm, ih hnotT, map_zero, neg_zero,
          smul_zero]
    rw [hzero S' hnot, map_zero, sub_zero]
  · simp only [hmem, ↓reduceIte]
    induction S using Finset.induction_on with
    | empty =>
      rw [fockBasis_empty, annihilateOp_vacuum]
    | @insert q T hq ih =>
      have hq_ne : q ≠ modeIdx i a := by
        rintro rfl
        exact hmem (Finset.mem_insert_self _ _)
      have hnotT : modeIdx i a ∉ T := fun hT ↦ hmem (Finset.mem_insert_of_mem hT)
      have hcreT := createOp_fockBasis (ofLex q).1 (ofLex q).2 T
      have hq' : modeIdx (ofLex q).1 (ofLex q).2 = q := rfl
      simp only [hq', hq, ↓reduceIte] at hcreT
      have hstep := congr_arg
        (fun ψ ↦ ((-1 : ℝ) ^ (T.filter (· < q)).card) • annihilateOp i a ψ) hcreT
      rw [map_smul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_smul] at hstep
      have hpair_ne : ((ofLex q).1, (ofLex q).2) ≠ (i, a) := fun heq ↦
        hq_ne (Prod.ext (congr_arg Prod.fst heq) (congr_arg Prod.snd heq))
      rw [← hstep, annihilateOp_createOp_of_ne hpair_ne.symm, ih hnotT, map_zero, neg_zero,
        smul_zero]

/-- Action of the mode number operator `numOp i a` on `fockBasis S`. -/
@[simp]
theorem numOp_fockBasis (i : V) (a : Fin N) (S : Finset (V ×ₗ Fin N)) :
    numOp i a (fockBasis S) = if modeIdx i a ∈ S then fockBasis S else 0 := by
  classical
  rw [numOp_apply, annihilateOp_fockBasis]
  by_cases hmem : modeIdx i a ∈ S
  · simp only [hmem, ↓reduceIte, map_smul, createOp_fockBasis, Finset.notMem_erase,
      Finset.insert_erase]
    have hfilt :
        ((S.erase (modeIdx i a)).filter (· < modeIdx i a)).card =
          (S.filter (· < modeIdx i a)).card := by
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hpS⟩, hlt⟩ ↦ ⟨hpS, hlt⟩, fun ⟨hpS, hlt⟩ ↦ ⟨⟨?_, hpS⟩, hlt⟩⟩
      rintro rfl
      exact lt_irrefl _ hlt
    rw [hfilt, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  · simp [hmem]

/-- Action of the on-site number operator `siteNumOp i` on `fockBasis S`: scales `fockBasis S` by
the number of fermions at site `i`. -/
theorem siteNumOp_fockBasis (i : V) (S : Finset (V ×ₗ Fin N)) :
    siteNumOp i (fockBasis S) =
      ((S.filter (fun p ↦ (ofLex p).1 = i)).card : ℝ) • fockBasis S := by
  classical
  rw [siteNumOp_apply]
  simp_rw [numOp_fockBasis]
  rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun a : Fin N ↦ modeIdx i a ∈ S)).card =
      (S.filter (fun p ↦ (ofLex p).1 = i)).card := by
    refine Finset.card_bij (fun a _ ↦ modeIdx i a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨ha, rfl⟩
    · intro a₁ _ a₂ _ heq
      exact congr_arg (fun x ↦ (ofLex x).2) heq
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨(ofLex p).2, ?_, ?_⟩
      · have hp_eq : modeIdx i (ofLex p).2 = p :=
          ofLex_inj.mp (Prod.ext hp.2.symm rfl)
        simp [hp_eq, hp.1]
      · exact ofLex_inj.mp (Prod.ext hp.2.symm rfl)
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard]

/-- Action of the global flavor number operator `flavorNumOp a` on `fockBasis S`: scales
`fockBasis S` by the number of fermions of flavor `a`. -/
theorem flavorNumOp_fockBasis (a : Fin N) (S : Finset (V ×ₗ Fin N)) :
    flavorNumOp a (fockBasis S) =
      ((S.filter (fun p ↦ (ofLex p).2 = a)).card : ℝ) • fockBasis S := by
  classical
  rw [flavorNumOp_apply]
  simp_rw [numOp_fockBasis]
  rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun i : V ↦ modeIdx i a ∈ S)).card =
      (S.filter (fun p ↦ (ofLex p).2 = a)).card := by
    refine Finset.card_bij (fun i _ ↦ modeIdx i a) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi, rfl⟩
    · intro i₁ _ i₂ _ heq
      exact congr_arg (fun x ↦ (ofLex x).1) heq
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨(ofLex p).1, ?_, ?_⟩
      · have hp_eq : modeIdx (ofLex p).1 a = p :=
          ofLex_inj.mp (Prod.ext rfl hp.2.symm)
        simp [hp_eq, hp.1]
      · exact ofLex_inj.mp (Prod.ext rfl hp.2.symm)
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard]

/-- Action of the total fermion number operator `totalNumOp` on `fockBasis S`. -/
theorem totalNumOp_fockBasis (S : Finset (V ×ₗ Fin N)) :
    totalNumOp (fockBasis S) = (S.card : ℝ) • fockBasis S := by
  rw [totalNumOp_apply]
  simp_rw [siteNumOp_fockBasis]
  rw [← Finset.sum_smul, ← Nat.cast_sum]
  have hpart : ∑ i : V, (S.filter (fun p ↦ (ofLex p).1 = i)).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
      simp only [Finset.mem_filter] at hpi hpj
      exact hij (hpi.2.symm.trans hpj.2)
  rw [hpart]

/-- The `U = ∞` single-hole subspace of `FockSpace V N`, spanned by all single-hole
single-occupancy Fock basis vectors `fockBasis S`. -/
@[expose] noncomputable def SingleHoleSubspace : Submodule ℝ (FockSpace V N) :=
  Submodule.span ℝ {fockBasis S | (S : Finset (V ×ₗ Fin N)) (_ : IsSingleHoleConfig S)}

/-- Definitional expansion of `SingleHoleSubspace`. -/
theorem singleHoleSubspace_def :
    SingleHoleSubspace (V := V) (N := N) =
      Submodule.span ℝ {fockBasis S | (S : Finset (V ×ₗ Fin N)) (_ : IsSingleHoleConfig S)} := rfl

/-- Any basis vector `fockBasis S` for a single-hole configuration `S` lies in
`SingleHoleSubspace V N`. -/
theorem fockBasis_mem_singleHoleSubspace {S : Finset (V ×ₗ Fin N)} (hS : IsSingleHoleConfig S) :
    fockBasis S ∈ SingleHoleSubspace (V := V) (N := N) :=
  Submodule.subset_span ⟨S, hS, rfl⟩

end BasisAndSubspace

end Papers.arxiv_2307_09500
