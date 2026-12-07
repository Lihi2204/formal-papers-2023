module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schröder, "Small Representations of
   Permutation Groups by Embedding the Domain in an Ordered Set", arXiv:2308.10394,
   https://arxiv.org/abs/2308.10394v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Transitive

/-! # Block Partitions and Induced Group Actions

Formalizes invariant block systems, orbit-cut block partitions, restricted permutations `G|_B`,
induced groups `G ↺ B` and `G ↺ ℬ`, the partition action kernel `N`, and the transitivity and
cardinality lemmas from Section 2 of Bernd Schröder, *Small Representations of Permutation
Groups by Embedding the Domain in an Ordered Set* (`arXiv:2308.10394v3`).

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_10394

open scoped Pointwise

variable {n : ℕ}

section BlockPartitions

/-- A `G`-invariant partition of `Fin n` into `G`-blocks (`MulAction.IsBlock G B`). -/
@[ext]
structure InvariantBlockSystem (G : Subgroup (Equiv.Perm (Fin n))) where
  /-- The underlying set of blocks partitioning `Fin n`. -/
  blocks : Set (Set (Fin n))
  /-- The blocks form a partition of `Fin n`. -/
  isPartition : Setoid.IsPartition blocks
  /-- Every member of the partition is a `G`-block. -/
  isBlock : ∀ B ∈ blocks, MulAction.IsBlock G B
  /-- The partition is closed under the pointwise `G`-action. -/
  smul_mem : ∀ (g : G) {B : Set (Fin n)}, B ∈ blocks → g • B ∈ blocks

/-- An invariant block system yields a Mathlib `MulAction.IsBlockSystem`. -/
theorem InvariantBlockSystem.isBlockSystem {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) : MulAction.IsBlockSystem G ℬ.blocks :=
  ⟨ℬ.isPartition, fun _ hB ↦ ℬ.isBlock _ hB⟩

/-- Every block in an invariant block system is nonempty. -/
theorem InvariantBlockSystem.nonempty_of_mem {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) {B : Set (Fin n)} (hB : B ∈ ℬ.blocks) : B.Nonempty :=
  Setoid.nonempty_of_mem_partition ℬ.isPartition hB

/-- Two blocks in an invariant block system sharing an element are equal. -/
theorem InvariantBlockSystem.eq_of_mem {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) {B₁ B₂ : Set (Fin n)} {x : Fin n}
    (h₁ : B₁ ∈ ℬ.blocks) (hx₁ : x ∈ B₁) (h₂ : B₂ ∈ ℬ.blocks) (hx₂ : x ∈ B₂) : B₁ = B₂ :=
  Setoid.eq_of_mem_eqv_class ℬ.isPartition.2 h₁ hx₁ h₂ hx₂

/-- The `G`-orbit of any block in an invariant block system is contained in `ℬ.blocks`. -/
theorem InvariantBlockSystem.orbit_subset {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) {B : Set (Fin n)} (hB : B ∈ ℬ.blocks) :
    MulAction.orbit G B ⊆ ℬ.blocks := by rintro _ ⟨g, rfl⟩; exact ℬ.smul_mem g hB

/-- A block partition for `G` is a `G`-invariant block system whose blocks each lie inside a
single `G`-orbit of `Fin n`. -/
@[ext]
structure BlockPartition (G : Subgroup (Equiv.Perm (Fin n))) extends
    InvariantBlockSystem G where
  /-- Each block is contained in an orbit of `G` on `Fin n`. -/
  subset_orbit : ∀ B ∈ blocks, ∃ x : Fin n, B ⊆ MulAction.orbit G x

/-- A block partition yields a Mathlib `MulAction.IsBlockSystem`. -/
theorem BlockPartition.isBlockSystem {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) : MulAction.IsBlockSystem G ℬ.blocks :=
  ℬ.toInvariantBlockSystem.isBlockSystem

/-- The trivial invariant block system `{Set.univ}` on `Fin n` for `0 < n`. -/
def trivialBlockSystem (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    InvariantBlockSystem G where
  blocks := {Set.univ}
  isPartition := by
    refine ⟨fun h ↦ ?_, fun x ↦ ⟨Set.univ, ⟨rfl, Set.mem_univ x⟩, fun _ h ↦ h.1⟩⟩
    exact (h ▸ Set.mem_univ (⟨0, hn⟩ : Fin n) : (⟨0, hn⟩ : Fin n) ∈ (∅ : Set (Fin n)))
  isBlock := by rintro B rfl; exact MulAction.IsBlock.univ
  smul_mem := by
    rintro g B rfl; simpa only [Set.mem_singleton_iff] using MulAction.IsFixedBlock.univ g

/-- The blocks of `trivialBlockSystem` are `{Set.univ}`. -/
@[simp]
theorem trivialBlockSystem_blocks (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    (trivialBlockSystem hn G).blocks = {Set.univ} := by rfl

/-- For a transitive group `G` on `Fin n` (`0 < n`), `{Set.univ}` is a block partition. -/
def trivialBlockPartition (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive G (Fin n)] : BlockPartition G where
  toInvariantBlockSystem := trivialBlockSystem hn G
  subset_orbit := by
    intro B hB
    rw [trivialBlockSystem_blocks, Set.mem_singleton_iff] at hB; subst hB
    exact ⟨⟨0, hn⟩, fun _ _ ↦ MulAction.orbit_eq_univ G (⟨0, hn⟩ : Fin n) ▸ Set.mem_univ _⟩

/-- Coercing `trivialBlockPartition` to `InvariantBlockSystem` yields `trivialBlockSystem`. -/
@[simp]
theorem trivialBlockPartition_toInvariantBlockSystem (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive G (Fin n)] :
    (trivialBlockPartition hn G).toInvariantBlockSystem = trivialBlockSystem hn G := by rfl

/-- The blocks of `trivialBlockPartition` are `{Set.univ}`. -/
theorem trivialBlockPartition_blocks (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive G (Fin n)] :
    (trivialBlockPartition hn G).blocks = {Set.univ} := by rfl

/-- The set of `G`-orbits partitioning `Fin n`. -/
def OrbitPartition (G : Subgroup (Equiv.Perm (Fin n))) : Set (Set (Fin n)) :=
  Set.range fun x : Fin n ↦ MulAction.orbit G x

/-- Unapplied definitional equation for `OrbitPartition`. -/
theorem orbitPartition_def :
    (OrbitPartition (n := n)) =
      fun G : Subgroup (Equiv.Perm (Fin n)) ↦ Set.range fun x : Fin n ↦ MulAction.orbit G x := by
  rfl

/-- Membership in `OrbitPartition G` means being the `G`-orbit of some element of `Fin n`. -/
@[simp]
theorem mem_orbitPartition_iff (G : Subgroup (Equiv.Perm (Fin n))) {O : Set (Fin n)} :
    O ∈ OrbitPartition G ↔ ∃ x : Fin n, MulAction.orbit G x = O := by rfl

/-- `OrbitPartition G` is a partition of `Fin n`. -/
theorem isPartition_orbitPartition (G : Subgroup (Equiv.Perm (Fin n))) :
    Setoid.IsPartition (OrbitPartition G) := by
  rw [orbitPartition_def]; exact MulAction.IsPartition.of_orbits

/-- Construct a `BlockPartition` from an orbit cut choosing a nonempty `G`-block inside each
orbit of `G` on `Fin n`. -/
def BlockPartition.ofOrbitCut (G : Subgroup (Equiv.Perm (Fin n)))
    (cut : (O : OrbitPartition G) → Set (Fin n))
    (hcut : ∀ O : OrbitPartition G,
      (cut O).Nonempty ∧ cut O ⊆ (O : Set (Fin n)) ∧ MulAction.IsBlock G (cut O)) :
    BlockPartition G where
  blocks := ⋃ O : OrbitPartition G, MulAction.orbit G (cut O)
  isPartition := by
    refine ⟨?_, fun x ↦ ?_⟩
    · simp only [Set.mem_iUnion, not_exists]
      intro O hO
      exact (hcut O).1.ne_empty
        (Set.smul_set_eq_empty.mp (MulAction.mem_orbit_iff.mp hO).choose_spec)
    · let O₀ : OrbitPartition G := ⟨MulAction.orbit G x, x, rfl⟩
      obtain ⟨y, hy⟩ := (hcut O₀).1
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp ((hcut O₀).2.1 hy)
      have hxmem : x ∈ g⁻¹ • cut O₀ := by
        rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, hg]; exact hy
      refine ⟨g⁻¹ • cut O₀, ⟨Set.mem_iUnion.mpr ⟨O₀, g⁻¹, rfl⟩, hxmem⟩, ?_⟩
      rintro B ⟨hB, hxB⟩
      obtain ⟨O₁, hBO₁⟩ := Set.mem_iUnion.mp hB
      obtain ⟨g₁, rfl⟩ := MulAction.mem_orbit_iff.mp hBO₁
      have hsub : ∀ (O : OrbitPartition G) (k : G), k • cut O ⊆ (O : Set (Fin n)) := by
        intro O k
        obtain ⟨z, hz⟩ := (mem_orbitPartition_iff G).mp O.2
        rw [← hz, ← MulAction.smul_orbit k z]; exact Set.smul_set_mono (hz.symm ▸ (hcut O).2.1)
      have hOeq : O₁ = O₀ := Subtype.ext <| Setoid.eq_of_mem_eqv_class
        (isPartition_orbitPartition G).2 O₁.2 (hsub O₁ g₁ hxB) O₀.2 (hsub O₀ g⁻¹ hxmem)
      rcases hOeq with rfl
      exact (hcut O₀).2.2.smul_eq_smul_of_nonempty ⟨x, hxB, hxmem⟩
  isBlock := by
    rintro B hB; obtain ⟨O, hBO⟩ := Set.mem_iUnion.mp hB
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hBO; exact (hcut O).2.2.translate g
  smul_mem := by
    rintro g B hB; obtain ⟨O, hBO⟩ := Set.mem_iUnion.mp hB
    obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hBO
    exact Set.mem_iUnion.mpr ⟨O, MulAction.mem_orbit_iff.mpr ⟨g * h, mul_smul g h (cut O)⟩⟩
  subset_orbit := by
    rintro B hB; obtain ⟨O, hBO⟩ := Set.mem_iUnion.mp hB
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hBO
    obtain ⟨z, hz⟩ := (mem_orbitPartition_iff G).mp O.2
    exact ⟨z, by
      rw [← MulAction.smul_orbit g z]; exact Set.smul_set_mono (hz.symm ▸ (hcut O).2.1)⟩

/-- The blocks of `BlockPartition.ofOrbitCut` are the union of the `G`-orbits of the cut. -/
theorem BlockPartition.ofOrbitCut_blocks (G : Subgroup (Equiv.Perm (Fin n)))
    (cut : (O : OrbitPartition G) → Set (Fin n))
    (hcut : ∀ O, (cut O).Nonempty ∧ cut O ⊆ (O : Set (Fin n)) ∧ MulAction.IsBlock G (cut O)) :
    (BlockPartition.ofOrbitCut G cut hcut).blocks =
      ⋃ O : OrbitPartition G, MulAction.orbit G (cut O) := by rfl

/-- Membership in `(BlockPartition.ofOrbitCut G cut hcut).blocks`. -/
@[simp]
theorem BlockPartition.mem_ofOrbitCut_blocks_iff (G : Subgroup (Equiv.Perm (Fin n)))
    (cut : (O : OrbitPartition G) → Set (Fin n))
    (hcut : ∀ O, (cut O).Nonempty ∧ cut O ⊆ (O : Set (Fin n)) ∧ MulAction.IsBlock G (cut O))
    {B : Set (Fin n)} :
    B ∈ (BlockPartition.ofOrbitCut G cut hcut).blocks ↔
      ∃ O : OrbitPartition G, B ∈ MulAction.orbit G (cut O) := by
  rw [BlockPartition.ofOrbitCut_blocks]; exact Set.mem_iUnion

/-- Every `G`-orbit contains at least one block from a given `BlockPartition`. -/
theorem BlockPartition.exists_block_subset_orbit {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) (O : OrbitPartition G) :
    ∃ B : ↥ℬ.blocks, (B : Set (Fin n)) ⊆ (O : Set (Fin n)) := by
  obtain ⟨x, hx⟩ := (mem_orbitPartition_iff G).mp O.2
  obtain ⟨B, ⟨hB, hxB⟩, _⟩ := ℬ.isPartition.2 x; obtain ⟨y, hy⟩ := ℬ.subset_orbit B hB
  exact ⟨⟨B, hB⟩, by rw [← hx, MulAction.orbit_eq_iff.mpr (hy hxB)]; exact hy⟩

/-- Noncomputable choice of an orbit cut for a `BlockPartition`. -/
noncomputable def BlockPartition.orbitCut {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) (O : OrbitPartition G) : ↥ℬ.blocks :=
  (ℬ.exists_block_subset_orbit O).choose

/-- Each chosen block in `ℬ.orbitCut` is contained in its corresponding `G`-orbit. -/
theorem BlockPartition.orbitCut_subset {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) (O : OrbitPartition G) :
    (ℬ.orbitCut O : Set (Fin n)) ⊆ (O : Set (Fin n)) :=
  (ℬ.exists_block_subset_orbit O).choose_spec

/-- Each chosen block in `ℬ.orbitCut` is nonempty. -/
theorem BlockPartition.orbitCut_nonempty {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) (O : OrbitPartition G) : (ℬ.orbitCut O : Set (Fin n)).Nonempty :=
  ℬ.toInvariantBlockSystem.nonempty_of_mem (ℬ.orbitCut O).2

/-- Each chosen block in `ℬ.orbitCut` is a `G`-block. -/
theorem BlockPartition.orbitCut_isBlock {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) (O : OrbitPartition G) :
    MulAction.IsBlock G (ℬ.orbitCut O : Set (Fin n)) :=
  ℬ.isBlock _ (ℬ.orbitCut O).2

/-- A block partition equals the union of the `G`-orbits of its `orbitCut`. -/
theorem BlockPartition.blocks_eq_iUnion_orbit_orbitCut {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) :
    ℬ.blocks = ⋃ O : OrbitPartition G, MulAction.orbit G (ℬ.orbitCut O : Set (Fin n)) := by
  ext B; constructor
  · intro hB
    obtain ⟨x, hx⟩ := ℬ.toInvariantBlockSystem.nonempty_of_mem hB
    let O : OrbitPartition G := ⟨MulAction.orbit G x, x, rfl⟩
    obtain ⟨y, hy⟩ := ℬ.orbitCut_nonempty O
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (ℬ.orbitCut_subset O hy)
    have heq : g • B = (ℬ.orbitCut O : Set (Fin n)) := ℬ.toInvariantBlockSystem.eq_of_mem
      (ℬ.smul_mem g hB) (hg ▸ Set.smul_mem_smul_set hx) (ℬ.orbitCut O).2 hy
    exact Set.mem_iUnion.mpr ⟨O, MulAction.mem_orbit_iff.mpr ⟨g⁻¹, by rw [← heq, inv_smul_smul]⟩⟩
  · intro hB; obtain ⟨O, hB'⟩ := Set.mem_iUnion.mp hB
    exact ℬ.toInvariantBlockSystem.orbit_subset (ℬ.orbitCut O).2 hB'

/-- Every `BlockPartition` admits an orbit cut generating it. -/
theorem BlockPartition.exists_orbitCut {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) :
    ∃ cut : OrbitPartition G → ↥ℬ.blocks,
      (∀ O : OrbitPartition G, (cut O : Set (Fin n)) ⊆ (O : Set (Fin n))) ∧
        ℬ.blocks = ⋃ O : OrbitPartition G, MulAction.orbit G (cut O : Set (Fin n)) :=
  ⟨ℬ.orbitCut, ℬ.orbitCut_subset, ℬ.blocks_eq_iUnion_orbit_orbitCut⟩

end BlockPartitions

section RestrictedPermutations

/-- Restriction of a permutation `θ` of `Fin n` to a subset `B`. -/
def restrictToBlock (B : Set (Fin n)) (θ : Equiv.Perm (Fin n)) : B → Fin n := fun x ↦ θ x.1

/-- Unapplied definitional equation for `restrictToBlock`. -/
theorem restrictToBlock_def (B : Set (Fin n)) (θ : Equiv.Perm (Fin n)) :
    restrictToBlock B θ = fun x ↦ θ x.1 := by rfl

/-- Evaluation of `restrictToBlock`. -/
@[simp]
theorem restrictToBlock_apply (B : Set (Fin n)) (θ : Equiv.Perm (Fin n)) (x : B) :
    restrictToBlock B θ x = θ x.1 := by rfl

/-- Every restricted permutation `restrictToBlock B θ` is injective. -/
theorem restrictToBlock_injective (B : Set (Fin n)) (θ : Equiv.Perm (Fin n)) :
    Function.Injective (restrictToBlock B θ) := by
  intro x y hxy; simp only [restrictToBlock_apply] at hxy; exact Subtype.ext (θ.injective hxy)

/-- The set `G|_B` of restrictions of elements of `G` to a block `B`. -/
def restrictedSet (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) : Set (B → Fin n) :=
  Set.range fun θ : G ↦ restrictToBlock B θ.1

/-- Unapplied definitional equation for `restrictedSet`. -/
theorem restrictedSet_def (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) :
    restrictedSet G B = Set.range fun θ : G ↦ restrictToBlock B θ.1 := by rfl

/-- Membership characterization for `restrictedSet G B`. -/
@[simp]
theorem mem_restrictedSet_iff {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Set (Fin n)} {μ : B → Fin n} :
    μ ∈ restrictedSet G B ↔ ∃ θ ∈ G, ∀ x : B, μ x = θ x.1 := by
  rw [restrictedSet_def]
  exact ⟨by rintro ⟨⟨θ, hθ⟩, rfl⟩; exact ⟨θ, hθ, fun _ ↦ rfl⟩,
    by rintro ⟨θ, hθ, hμ⟩; exact ⟨⟨θ, hθ⟩, funext fun x ↦ (hμ x).symm⟩⟩

/-- Every element of `restrictedSet G B` is injective. -/
theorem RestrictedSet.injective {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Set (Fin n)} {μ : B → Fin n} (hμ : μ ∈ restrictedSet G B) : Function.Injective μ := by
  obtain ⟨θ, _, hθ⟩ := mem_restrictedSet_iff.mp hμ
  exact fun x y hxy ↦ Subtype.ext (θ.injective (by rw [← hθ x, ← hθ y, hxy]))

/-- The image of any `μ ∈ restrictedSet G B` belongs to the `G`-orbit of `B`. -/
theorem restrictedSet_range_mem_orbit {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Set (Fin n)} {μ : B → Fin n} (hμ : μ ∈ restrictedSet G B) :
    Set.range μ ∈ MulAction.orbit G B := by
  obtain ⟨θ, hθ, h⟩ := mem_restrictedSet_iff.mp hμ
  refine ⟨⟨θ, hθ⟩, ?_⟩
  ext y; dsimp only; rw [Set.mem_smul_set, Set.mem_range]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, h ⟨x, hx⟩⟩,
    by rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, (h x).symm⟩⟩

/-- If `B` belongs to an invariant block system `ℬ`, then the image of every
`μ ∈ restrictedSet G B` is again a block in `ℬ`. -/
theorem restrictedSet_range_mem_blocks {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) {B : Set (Fin n)} (hB : B ∈ ℬ.blocks)
    {μ : B → Fin n} (hμ : μ ∈ restrictedSet G B) : Set.range μ ∈ ℬ.blocks :=
  ℬ.orbit_subset hB (restrictedSet_range_mem_orbit hμ)

/-- The size `m_j = |G · B|` of the `G`-orbit of a block `B`. -/
noncomputable def blockOrbitSize (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) : ℕ :=
  Nat.card (MulAction.orbit G B)

/-- Unapplied definitional equation for `blockOrbitSize`. -/
theorem blockOrbitSize_def (G : Subgroup (Equiv.Perm (Fin n))) :
    blockOrbitSize G = fun B ↦ Nat.card (MulAction.orbit G B) := by rfl

/-- Applied definitional equation for `blockOrbitSize`. -/
theorem blockOrbitSize_eq (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) :
    blockOrbitSize G B = Nat.card (MulAction.orbit G B) := by rfl

/-- Blocks in the same `G`-orbit have the same `blockOrbitSize`. -/
theorem blockOrbitSize_eq_of_mem_orbit {G : Subgroup (Equiv.Perm (Fin n))}
    {B B' : Set (Fin n)} (h : B' ∈ MulAction.orbit G B) :
    blockOrbitSize G B' = blockOrbitSize G B := by
  rw [blockOrbitSize_eq, blockOrbitSize_eq, MulAction.orbit_eq_iff.mpr h]

/-- Blocks in the same `G`-orbit have the same cardinality. -/
theorem card_eq_of_mem_orbit {G : Subgroup (Equiv.Perm (Fin n))}
    {B B' : Set (Fin n)} (h : B' ∈ MulAction.orbit G B) : Nat.card B' = Nat.card B := by
  obtain ⟨g, rfl⟩ := h
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨g.1⁻¹ x.1, Set.mem_smul_set_iff_inv_smul_mem.mp x.2⟩
      invFun := fun y ↦ ⟨g.1 y.1, Set.smul_mem_smul_set y.2⟩
      left_inv := fun x ↦ Subtype.ext (g.1.right_inv x.1)
      right_inv := fun y ↦ Subtype.ext (g.1.left_inv y.1) }

end RestrictedPermutations

section InducedGroups

/-- The homomorphism restricting elements of the setwise stabilizer of `B` in `G` to
permutations of `B`. -/
def blockStabilizerHom (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) :
    MulAction.stabilizer G B →* Equiv.Perm B where
  toFun g :=
    { toFun := fun x ↦ ⟨g.1.1 x.1, (MulAction.mem_stabilizer_set.mp g.2 x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨g.1.1⁻¹ x.1,
        (MulAction.mem_stabilizer_set.mp ((MulAction.stabilizer G B).inv_mem g.2) x.1).mpr x.2⟩
      left_inv := fun x ↦ Subtype.ext (g.1.1.left_inv x.1)
      right_inv := fun x ↦ Subtype.ext (g.1.1.right_inv x.1) }
  map_one' := Equiv.ext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ Subtype.ext rfl

/-- Evaluation of `blockStabilizerHom`. -/
@[simp]
theorem blockStabilizerHom_apply (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n))
    (g : MulAction.stabilizer G B) (x : B) :
    (blockStabilizerHom G B g x : Fin n) = g.1.1 x.1 := by rfl

/-- Evaluation of the inverse of `blockStabilizerHom`. -/
@[simp]
theorem blockStabilizerHom_symm_apply (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n))
    (g : MulAction.stabilizer G B) (x : B) :
    ((blockStabilizerHom G B g).symm x : Fin n) = g.1.1⁻¹ x.1 := by rfl

/-- The induced group `G ↺ B` of permutations of `B` arising from elements of `G` fixing `B`
setwise. -/
def blockInducedGroup (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) :
    Subgroup (Equiv.Perm B) := (blockStabilizerHom G B).range

/-- Definitional equation for `blockInducedGroup`. -/
theorem blockInducedGroup_def (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) :
    blockInducedGroup G B = (blockStabilizerHom G B).range := by rfl

/-- Membership characterization for `blockInducedGroup G B`. -/
@[simp]
theorem mem_blockInducedGroup_iff {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Set (Fin n)} {τ : Equiv.Perm B} :
    τ ∈ blockInducedGroup G B ↔
      ∃ σ ∈ G, σ • B = B ∧ ∀ x : B, (τ x : Fin n) = σ x.1 := by
  rw [blockInducedGroup_def]
  exact ⟨by rintro ⟨⟨⟨σ, hσ⟩, hstab⟩, rfl⟩; exact ⟨σ, hσ, hstab, fun _ ↦ rfl⟩, by
    rintro ⟨σ, hσ, hstab, hτ⟩
    exact ⟨⟨⟨σ, hσ⟩, hstab⟩, Equiv.ext fun x ↦ Subtype.ext (hτ x).symm⟩⟩

/-- Conjugation by `g : G` induces a group isomorphism `G ↺ B ≃* G ↺ (g • B)`. -/
def blockInducedGroupEquivSmul (G : Subgroup (Equiv.Perm (Fin n))) (g : G) (B : Set (Fin n)) :
    blockInducedGroup G B ≃* blockInducedGroup G (g • B) :=
  let e : B ≃ ↥(g • B) :=
    { toFun := fun x ↦ ⟨g.1 x.1, Set.smul_mem_smul_set x.2⟩
      invFun := fun y ↦ ⟨g.1⁻¹ y.1, Set.mem_smul_set_iff_inv_smul_mem.mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (g.1.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (g.1.right_inv y.1) }
  { toFun := fun τ ↦ ⟨Equiv.permCongrHom e τ.1, by
      obtain ⟨σ, hσ, hstab, hτ⟩ := mem_blockInducedGroup_iff.mp τ.2
      refine mem_blockInducedGroup_iff.mpr ⟨g.1 * σ * g.1⁻¹,
        G.mul_mem (G.mul_mem g.2 hσ) (G.inv_mem g.2), ?_, fun y ↦ ?_⟩
      · change (g * ⟨σ, hσ⟩ * g⁻¹) • (g • B) = g • B
        rw [mul_smul, mul_smul, inv_smul_smul]; exact congrArg (g • ·) hstab
      · change g.1 (τ.1 (e.symm y)).1 = (g.1 * σ * g.1⁻¹) y.1; exact congrArg g.1 (hτ (e.symm y))⟩
    invFun := fun τ' ↦ ⟨Equiv.permCongrHom e.symm τ'.1, by
      obtain ⟨σ', hσ', hstab', hτ'⟩ := mem_blockInducedGroup_iff.mp τ'.2
      refine mem_blockInducedGroup_iff.mpr ⟨g.1⁻¹ * σ' * g.1,
        G.mul_mem (G.mul_mem (G.inv_mem g.2) hσ') g.2, ?_, fun x ↦ ?_⟩
      · change (g⁻¹ * ⟨σ', hσ'⟩ * g) • B = B
        rw [mul_smul, mul_smul]; change g⁻¹ • (σ' • (g • B)) = B; rw [hstab', inv_smul_smul]
      · change (g.1⁻¹ : Equiv.Perm (Fin n)) (τ'.1 (e x)).1 = (g.1⁻¹ * σ' * g.1) x.1
        exact congrArg (g.1⁻¹ : Equiv.Perm (Fin n)) (hτ' (e x))⟩
    left_inv := fun τ ↦ Subtype.ext (Equiv.ext fun x ↦ by
      change e.symm (e (τ.1 (e.symm (e x)))) = τ.1 x; simp only [Equiv.symm_apply_apply])
    right_inv := fun τ' ↦ Subtype.ext (Equiv.ext fun y ↦ by
      change e (e.symm (τ'.1 (e (e.symm y)))) = τ'.1 y; simp only [Equiv.apply_symm_apply])
    map_mul' := fun τ₁ τ₂ ↦ Subtype.ext (map_mul (Equiv.permCongrHom e) τ₁.1 τ₂.1) }

/-- Blocks in the same `G`-orbit have isomorphic induced groups and hence equal cardinality. -/
theorem card_blockInducedGroup_eq_of_mem_orbit {G : Subgroup (Equiv.Perm (Fin n))}
    {B B' : Set (Fin n)} (h : B' ∈ MulAction.orbit G B) :
    Nat.card (blockInducedGroup G B') = Nat.card (blockInducedGroup G B) := by
  obtain ⟨g, rfl⟩ := h; exact (Nat.card_congr (blockInducedGroupEquivSmul G g B).toEquiv).symm

/-- The homomorphism giving the action of `G` on the blocks of an invariant block system `ℬ`. -/
def partitionActionHom (G : Subgroup (Equiv.Perm (Fin n))) (ℬ : InvariantBlockSystem G) :
    G →* Equiv.Perm ↥ℬ.blocks where
  toFun g :=
    { toFun := fun B ↦ ⟨g • B.1, ℬ.smul_mem g B.2⟩
      invFun := fun B ↦ ⟨g⁻¹ • B.1, ℬ.smul_mem g⁻¹ B.2⟩
      left_inv := fun B ↦ Subtype.ext (inv_smul_smul g B.1)
      right_inv := fun B ↦ Subtype.ext (smul_inv_smul g B.1) }
  map_one' := Equiv.ext fun B ↦ Subtype.ext (one_smul G B.1)
  map_mul' g h := Equiv.ext fun B ↦ Subtype.ext (mul_smul g h B.1)

/-- Evaluation of `partitionActionHom`. -/
@[simp]
theorem partitionActionHom_apply (G : Subgroup (Equiv.Perm (Fin n)))
    (ℬ : InvariantBlockSystem G) (g : G) (B : ↥ℬ.blocks) :
    (partitionActionHom G ℬ g B : Set (Fin n)) = g • (B : Set (Fin n)) := by rfl

/-- Evaluation of the inverse of `partitionActionHom`. -/
@[simp]
theorem partitionActionHom_symm_apply (G : Subgroup (Equiv.Perm (Fin n)))
    (ℬ : InvariantBlockSystem G) (g : G) (B : ↥ℬ.blocks) :
    ((partitionActionHom G ℬ g).symm B : Set (Fin n)) = g⁻¹ • (B : Set (Fin n)) := by rfl

/-- The induced permutation group `G ↺ ℬ` on the blocks of `ℬ`. -/
def partitionInducedGroup (G : Subgroup (Equiv.Perm (Fin n))) (ℬ : InvariantBlockSystem G) :
    Subgroup (Equiv.Perm ↥ℬ.blocks) := (partitionActionHom G ℬ).range

/-- Definitional equation for `partitionInducedGroup`. -/
theorem partitionInducedGroup_def (G : Subgroup (Equiv.Perm (Fin n)))
    (ℬ : InvariantBlockSystem G) :
    partitionInducedGroup G ℬ = (partitionActionHom G ℬ).range := by rfl

/-- Membership characterization for `partitionInducedGroup`. -/
theorem mem_partitionInducedGroup_iff {G : Subgroup (Equiv.Perm (Fin n))}
    {ℬ : InvariantBlockSystem G} {π : Equiv.Perm ↥ℬ.blocks} :
    π ∈ partitionInducedGroup G ℬ ↔
      ∃ g : G, ∀ B : ↥ℬ.blocks, (π B : Set (Fin n)) = g • (B : Set (Fin n)) := by
  rw [partitionInducedGroup_def]
  exact ⟨by rintro ⟨g, rfl⟩; exact ⟨g, fun _ ↦ rfl⟩,
    by rintro ⟨g, h⟩; exact ⟨g, Equiv.ext fun B ↦ Subtype.ext (h B).symm⟩⟩

/-- The kernel `N` of the `G`-action on the blocks of `ℬ`. -/
def partitionKernel (G : Subgroup (Equiv.Perm (Fin n))) (ℬ : InvariantBlockSystem G) :
    Subgroup G := (partitionActionHom G ℬ).ker

/-- Definitional equation for `partitionKernel`. -/
theorem partitionKernel_def (G : Subgroup (Equiv.Perm (Fin n))) (ℬ : InvariantBlockSystem G) :
    partitionKernel G ℬ = (partitionActionHom G ℬ).ker := by rfl

/-- `partitionKernel G ℬ` is a normal subgroup of `G`. -/
instance partitionKernel_normal (G : Subgroup (Equiv.Perm (Fin n))) (ℬ : InvariantBlockSystem G) :
    (partitionKernel G ℬ).Normal := by
  rw [partitionKernel_def]; exact (partitionActionHom G ℬ).normal_ker

/-- Membership characterization for `partitionKernel`. -/
@[simp]
theorem mem_partitionKernel_iff {G : Subgroup (Equiv.Perm (Fin n))}
    {ℬ : InvariantBlockSystem G} {σ : G} :
    σ ∈ partitionKernel G ℬ ↔ ∀ B ∈ ℬ.blocks, σ.1 • B = B := by
  rw [partitionKernel_def]; change partitionActionHom G ℬ σ = 1 ↔ _; rw [Equiv.ext_iff]
  simp only [Equiv.Perm.coe_one, id_eq, Subtype.forall, Subtype.ext_iff, partitionActionHom_apply]
  rfl

/-- The first isomorphism theorem `G ⧸ N ≃* G ↺ ℬ`. -/
noncomputable def partitionQuotientEquiv (G : Subgroup (Equiv.Perm (Fin n)))
    (ℬ : InvariantBlockSystem G) : G ⧸ partitionKernel G ℬ ≃* partitionInducedGroup G ℬ :=
  QuotientGroup.quotientKerEquivRange (partitionActionHom G ℬ)

/-- Evaluation of `partitionQuotientEquiv` on a coset representative. -/
@[simp]
theorem partitionQuotientEquiv_apply_mk (G : Subgroup (Equiv.Perm (Fin n)))
    (ℬ : InvariantBlockSystem G) (g : G) :
    (partitionQuotientEquiv G ℬ (QuotientGroup.mk g) : Equiv.Perm ↥ℬ.blocks) =
      partitionActionHom G ℬ g := by rfl

/-- `|G| = |N| * |G ↺ ℬ|`. -/
theorem card_eq_card_partitionKernel_mul_card_partitionInducedGroup
    (G : Subgroup (Equiv.Perm (Fin n))) (ℬ : InvariantBlockSystem G) :
    Nat.card G = Nat.card (partitionKernel G ℬ) * Nat.card (partitionInducedGroup G ℬ) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (partitionKernel G ℬ),
    Nat.card_congr (partitionQuotientEquiv G ℬ).toEquiv, mul_comm]

end InducedGroups

section Transitivity

/-- Transitivity of `G` on the blocks of `ℬ`. -/
def IsTransitiveOnBlocks {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) : Prop :=
  ∀ B₁ B₂ : ↥ℬ.blocks, ∃ g : G, g • (B₁ : Set (Fin n)) = B₂

/-- Definitional equation for `IsTransitiveOnBlocks`. -/
theorem isTransitiveOnBlocks_def {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) :
    IsTransitiveOnBlocks ℬ = ∀ B₁ B₂ : ↥ℬ.blocks, ∃ g : G, g • (B₁ : Set (Fin n)) = B₂ := by rfl

/-- `IsTransitiveOnBlocks ℬ` is equivalent to pretransitivity of `G ↺ ℬ` on `↥ℬ.blocks`. -/
theorem isTransitiveOnBlocks_iff_isPretransitive_partitionInducedGroup
    {G : Subgroup (Equiv.Perm (Fin n))} (ℬ : InvariantBlockSystem G) :
    IsTransitiveOnBlocks ℬ ↔ MulAction.IsPretransitive (partitionInducedGroup G ℬ) ↥ℬ.blocks := by
  rw [isTransitiveOnBlocks_def]
  constructor
  · intro htrans; refine ⟨fun B₁ B₂ ↦ ?_⟩; obtain ⟨g, hg⟩ := htrans B₁ B₂
    exact ⟨⟨partitionActionHom G ℬ g, mem_partitionInducedGroup_iff.mpr ⟨g, fun _ ↦ rfl⟩⟩,
      Subtype.ext hg⟩
  · intro hpre B₁ B₂; obtain ⟨π, hg⟩ := hpre.exists_smul_eq B₁ B₂
    obtain ⟨g, hg'⟩ := mem_partitionInducedGroup_iff.mp π.2
    exact ⟨g, (hg' B₁).symm.trans (congrArg Subtype.val hg)⟩

/-- For a `BlockPartition ℬ`, transitivity of `G` on the blocks of `ℬ` is equivalent to
transitivity of `G` on `Fin n`. -/
theorem isTransitiveOnBlocks_iff_isPretransitive {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) :
    IsTransitiveOnBlocks ℬ.toInvariantBlockSystem ↔ MulAction.IsPretransitive G (Fin n) := by
  rw [isTransitiveOnBlocks_def]
  constructor
  · intro htrans; refine ⟨fun x y ↦ ?_⟩
    obtain ⟨B₁, ⟨hB₁, hxB₁⟩, _⟩ := ℬ.isPartition.2 x
    obtain ⟨B₂, ⟨hB₂, hyB₂⟩, _⟩ := ℬ.isPartition.2 y
    obtain ⟨g, hg⟩ := htrans ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩; change g • B₁ = B₂ at hg
    obtain ⟨z, hz⟩ := ℬ.subset_orbit B₂ hB₂
    have hmem : y ∈ MulAction.orbit G (g • x) := by
      rw [MulAction.orbit_eq_iff.mpr (hz (hg ▸ Set.smul_mem_smul_set hxB₁)),
        ← MulAction.orbit_eq_iff.mpr (hz hyB₂)]
      exact MulAction.mem_orbit_self y
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hmem; exact ⟨h * g, by rw [mul_smul, hh]⟩
  · intro hpre B₁ B₂
    obtain ⟨x₁, hx₁⟩ := ℬ.toInvariantBlockSystem.nonempty_of_mem B₁.2
    obtain ⟨x₂, hx₂⟩ := ℬ.toInvariantBlockSystem.nonempty_of_mem B₂.2
    obtain ⟨g, hg⟩ := hpre.exists_smul_eq x₁ x₂
    exact ⟨g, ℬ.toInvariantBlockSystem.eq_of_mem
      (ℬ.smul_mem g B₁.2) (hg ▸ Set.smul_mem_smul_set hx₁) B₂.2 hx₂⟩

/-- If `G` acts transitively on the blocks of a `BlockPartition ℬ` and `0 < n`, there is only
one `G`-orbit on `Fin n`. -/
theorem card_orbitPartition_eq_one (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) (htrans : IsTransitiveOnBlocks ℬ.toInvariantBlockSystem) :
    Nat.card (OrbitPartition G) = 1 := by
  let _ : MulAction.IsPretransitive G (Fin n) :=
    (isTransitiveOnBlocks_iff_isPretransitive ℬ).mp htrans
  have hne : Nonempty (OrbitPartition G) := ⟨⟨MulAction.orbit G ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩⟩
  have hsub : Subsingleton (OrbitPartition G) := ⟨by
    rintro ⟨O₁, h₁⟩ ⟨O₂, h₂⟩
    obtain ⟨x₁, hx₁⟩ := (mem_orbitPartition_iff G).mp h₁
    obtain ⟨x₂, hx₂⟩ := (mem_orbitPartition_iff G).mp h₂
    refine Subtype.ext ?_; change O₁ = O₂
    rw [← hx₁, ← hx₂, MulAction.orbit_eq_univ G x₁, MulAction.orbit_eq_univ G x₂]⟩
  exact Nat.card_unique

/-- If `G` acts transitively on `ℬ.blocks`, the `G`-orbit of any `B₁ ∈ ℬ.blocks` equals
`ℬ.blocks`. -/
theorem orbit_eq_blocks_of_isTransitiveOnBlocks {G : Subgroup (Equiv.Perm (Fin n))}
    {ℬ : InvariantBlockSystem G} (htrans : IsTransitiveOnBlocks ℬ)
    {B₁ : Set (Fin n)} (hB₁ : B₁ ∈ ℬ.blocks) : MulAction.orbit G B₁ = ℬ.blocks := by
  rw [isTransitiveOnBlocks_def] at htrans; ext B₂
  exact ⟨fun h ↦ ℬ.orbit_subset hB₁ h, fun hB₂ ↦ htrans ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩⟩

/-- If `G` acts transitively on `ℬ.blocks`, then `|G · B₁| = |ℬ|` for every `B₁ ∈ ℬ.blocks`. -/
theorem card_orbit_eq_card_blocks {G : Subgroup (Equiv.Perm (Fin n))}
    {ℬ : InvariantBlockSystem G} (htrans : IsTransitiveOnBlocks ℬ)
    {B₁ : Set (Fin n)} (hB₁ : B₁ ∈ ℬ.blocks) :
    Nat.card (MulAction.orbit G B₁) = Nat.card ↥ℬ.blocks := by
  rw [orbit_eq_blocks_of_isTransitiveOnBlocks htrans hB₁]

/-- If `G` acts transitively on `ℬ.blocks`, then `blockOrbitSize G B₁ = |ℬ|` for every
`B₁ ∈ ℬ.blocks`. -/
theorem blockOrbitSize_eq_card_blocks {G : Subgroup (Equiv.Perm (Fin n))}
    {ℬ : InvariantBlockSystem G} (htrans : IsTransitiveOnBlocks ℬ)
    {B₁ : Set (Fin n)} (hB₁ : B₁ ∈ ℬ.blocks) : blockOrbitSize G B₁ = Nat.card ↥ℬ.blocks := by
  rw [blockOrbitSize_eq, card_orbit_eq_card_blocks htrans hB₁]

/-- If `G` acts transitively on the blocks of a `BlockPartition ℬ`, then `|B₁| * |ℬ| = n` for
every `B₁ ∈ ℬ.blocks`. -/
theorem card_block_mul_card_blocks_eq {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) (htrans : IsTransitiveOnBlocks ℬ.toInvariantBlockSystem)
    {B₁ : Set (Fin n)} (hB₁ : B₁ ∈ ℬ.blocks) : Nat.card B₁ * Nat.card ↥ℬ.blocks = n := by
  let _ : MulAction.IsPretransitive G (Fin n) :=
    (isTransitiveOnBlocks_iff_isPretransitive ℬ).mp htrans
  have hmul := (ℬ.isBlock B₁ hB₁).ncard_block_mul_ncard_orbit_eq
    (ℬ.toInvariantBlockSystem.nonempty_of_mem hB₁)
  rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_fin,
    card_orbit_eq_card_blocks htrans hB₁] at hmul

/-- If `G` acts transitively on `ℬ.blocks`, then `|ℬ| ≤ |G ↺ ℬ|`. -/
theorem card_blocks_le_card_partitionInducedGroup {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) (htrans : IsTransitiveOnBlocks ℬ) :
    Nat.card ↥ℬ.blocks ≤ Nat.card (partitionInducedGroup G ℬ) := by
  by_cases hne : Nonempty ↥ℬ.blocks
  · obtain ⟨B₁⟩ := hne; have hfin : Finite (partitionInducedGroup G ℬ) := Subtype.finite
    refine Nat.card_le_card_of_surjective (fun σ : partitionInducedGroup G ℬ ↦ σ.1 B₁) ?_
    intro B₂; rw [isTransitiveOnBlocks_def] at htrans; obtain ⟨g, hg⟩ := htrans B₁ B₂
    exact ⟨⟨partitionActionHom G ℬ g, mem_partitionInducedGroup_iff.mpr ⟨g, fun _ ↦ rfl⟩⟩,
      Subtype.ext hg⟩
  · have : IsEmpty ↥ℬ.blocks := not_nonempty_iff.mp hne; simp [Nat.card_of_isEmpty]

/-- If `G` acts transitively on `Fin n`, then `G ↺ B` acts transitively on any `G`-block `B`. -/
theorem isPretransitive_blockInducedGroup {G : Subgroup (Equiv.Perm (Fin n))}
    [MulAction.IsPretransitive G (Fin n)] {B : Set (Fin n)} (hB : MulAction.IsBlock G B) :
    MulAction.IsPretransitive (blockInducedGroup G B) B := by
  refine ⟨fun x y ↦ ?_⟩; obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x.1 y.1
  have hstab : g ∈ MulAction.stabilizer G B :=
    hB.smul_eq_of_nonempty ⟨y.1, hg ▸ Set.smul_mem_smul_set x.2, y.2⟩
  exact ⟨⟨blockStabilizerHom G B ⟨g, hstab⟩,
    mem_blockInducedGroup_iff.mpr ⟨g.1, g.2, hstab, fun _ ↦ rfl⟩⟩, Subtype.ext hg⟩

/-- If `G` acts transitively on the blocks of a `BlockPartition ℬ`, then `|B₁| ≤ |G ↺ B₁|` for
every `B₁ ∈ ℬ.blocks`. -/
theorem card_block_le_card_blockInducedGroup {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) (htrans : IsTransitiveOnBlocks ℬ.toInvariantBlockSystem)
    {B₁ : Set (Fin n)} (hB₁ : B₁ ∈ ℬ.blocks) :
    Nat.card B₁ ≤ Nat.card (blockInducedGroup G B₁) := by
  let _ : MulAction.IsPretransitive G (Fin n) :=
    (isTransitiveOnBlocks_iff_isPretransitive ℬ).mp htrans
  let _ : MulAction.IsPretransitive (blockInducedGroup G B₁) B₁ :=
    isPretransitive_blockInducedGroup (ℬ.isBlock B₁ hB₁)
  obtain ⟨x₀, hx₀⟩ := ℬ.toInvariantBlockSystem.nonempty_of_mem hB₁
  have hfin : Finite (blockInducedGroup G B₁) := Subtype.finite
  exact Nat.card_le_card_of_surjective (fun τ : blockInducedGroup G B₁ ↦ τ • ⟨x₀, hx₀⟩)
    (MulAction.surjective_smul (blockInducedGroup G B₁) (⟨x₀, hx₀⟩ : B₁))

end Transitivity

end Papers.arxiv_2308_10394
