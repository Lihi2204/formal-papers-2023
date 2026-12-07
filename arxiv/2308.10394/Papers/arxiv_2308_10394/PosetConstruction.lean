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

public import Papers.arxiv_2308_10394.Fence
public import Papers.arxiv_2308_10394.BlockPartition
public import Mathlib.Logic.Relation
public import Mathlib.Order.Antichain
public import Mathlib.Order.Setoid.Partition

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Perm.Fin

/-!
# Poset Construction `U_{G ⋊ ℬ}` and Structural Properties

This module formalizes the representing ordered set `RepElem G p` (denoted $U_{G \looparrowright
\mathcal{B}}$ in the paper) from a permutation group `G ≤ Equiv.Perm (Fin n)` and a partition
`p` of `Fin n`, establishes its partial order and equivalence with the reflexive-transitive
closure of the generating comparabilities, proves the layer-identification lemmas via minimal,
maximal, and chain-length conditions, and verifies the `S₃` example and subgroup-restriction
constructions. All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_10394

section Carrier

variable {n : ℕ}

/-- View an `InvariantBlockSystem G` as a partition `Setoid.Partitions (Fin n)`. -/
def InvariantBlockSystem.toPartitions {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) : Setoid.Partitions (Fin n) :=
  ⟨ℬ.blocks, ℬ.isPartition⟩

@[simp] theorem InvariantBlockSystem.coe_toPartitions {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) : ℬ.toPartitions.1 = ℬ.blocks := by rfl

theorem InvariantBlockSystem.toPartitions_toSet {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) : ℬ.toPartitions.toSet = ℬ.blocks := by rfl

/-- Underlying type of the representing ordered set `U_{G ⋊ p}`: the disjoint union of the
$2n$-element fence `Fence n`, the group `G`, the restricted-function fibers `D^μ`, and the
domain `Fin n`. -/
inductive RepElem (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) : Type
  | fence (x : Fence n) : RepElem G p
  | group (θ : G) : RepElem G p
  | restrict (B : ↥p.1) (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) : RepElem G p
  | dom (t : Fin n) : RepElem G p

/-- Equivalence between `RepElem G p` and its explicit four-layer disjoint sum. -/
def repElemEquivSum (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) :
    RepElem G p ≃
      Fence n ⊕ G ⊕ (Σ B : ↥p.1, ↥(restrictedSet G B.1) × ↥B.1) ⊕ Fin n where
  toFun
    | .fence x => Sum.inl x
    | .group θ => Sum.inr (Sum.inl θ)
    | .restrict B μ j => Sum.inr (Sum.inr (Sum.inl ⟨B, μ, j⟩))
    | .dom t => Sum.inr (Sum.inr (Sum.inr t))
  invFun
    | Sum.inl x => .fence x
    | Sum.inr (Sum.inl θ) => .group θ
    | Sum.inr (Sum.inr (Sum.inl ⟨B, μ, j⟩)) => .restrict B μ j
    | Sum.inr (Sum.inr (Sum.inr t)) => .dom t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | θ | ⟨B, μ, j⟩ | t <;> rfl

section RepElemAPI

variable {G : Subgroup (Equiv.Perm (Fin n))} {p : Setoid.Partitions (Fin n)}

@[simp] theorem repElemEquivSum_fence (x : Fence n) :
    repElemEquivSum G p (.fence x) = Sum.inl x := by simp [repElemEquivSum]

@[simp] theorem repElemEquivSum_group (θ : G) :
    repElemEquivSum G p (.group θ) = Sum.inr (Sum.inl θ) := by simp [repElemEquivSum]

@[simp] theorem repElemEquivSum_restrict (B : ↥p.1) (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    repElemEquivSum G p (.restrict B μ j) = Sum.inr (Sum.inr (Sum.inl ⟨B, μ, j⟩)) := by
  simp [repElemEquivSum]

@[simp] theorem repElemEquivSum_dom (t : Fin n) :
    repElemEquivSum G p (.dom t) = Sum.inr (Sum.inr (Sum.inr t)) := by simp [repElemEquivSum]

end RepElemAPI

/-- Finiteness of `RepElem G p`. -/
instance instFiniteRepElem (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) : Finite (RepElem G p) :=
  Finite.of_equiv _ (repElemEquivSum G p).symm

/-- The fence subset `F ⊆ RepElem G p`. -/
def fenceSet (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) : Set (RepElem G p) := Set.range .fence

/-- The lower fence subset `{\ell_0, ..., \ell_{n-1}} ⊆ RepElem G p`. -/
def lowerFenceSet (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) : Set (RepElem G p) :=
  Set.range fun i : Fin n ↦ RepElem.fence (.lower i)

/-- The upper fence subset `{u_0, ..., u_{n-1}} ⊆ RepElem G p`. -/
def upperFenceSet (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) : Set (RepElem G p) :=
  Set.range fun i : Fin n ↦ RepElem.fence (.upper i)

/-- The group subset `G ⊆ RepElem G p`. -/
def groupSet (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) : Set (RepElem G p) := Set.range .group

/-- The restricted-elements subset `⋃ D^μ ⊆ RepElem G p`. -/
def restrictSet (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) : Set (RepElem G p) := {x | ∃ B μ j, x = .restrict B μ j}

/-- The fiber `D^μ` associated to a block `B ∈ p` and restricted permutation `μ ∈ G|_B`. -/
def restrictFiber (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) (B : ↥p.1)
    (μ : ↥(restrictedSet G B.1)) : Set (RepElem G p) :=
  Set.range fun j : ↥B.1 ↦ RepElem.restrict B μ j

/-- The domain subset `T ⊆ RepElem G p`. -/
def domSet (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) : Set (RepElem G p) := Set.range .dom

section SetMem

variable {G : Subgroup (Equiv.Perm (Fin n))} {p : Setoid.Partitions (Fin n)}

@[simp] theorem mem_fenceSet_iff {x : RepElem G p} :
    x ∈ fenceSet G p ↔ ∃ a, x = .fence a := by simp [fenceSet, eq_comm]

@[simp] theorem mem_lowerFenceSet_iff {x : RepElem G p} :
    x ∈ lowerFenceSet G p ↔ ∃ i, x = .fence (.lower i) := by simp [lowerFenceSet, eq_comm]

@[simp] theorem mem_upperFenceSet_iff {x : RepElem G p} :
    x ∈ upperFenceSet G p ↔ ∃ i, x = .fence (.upper i) := by simp [upperFenceSet, eq_comm]

@[simp] theorem mem_groupSet_iff {x : RepElem G p} :
    x ∈ groupSet G p ↔ ∃ θ, x = .group θ := by simp [groupSet, eq_comm]

@[simp] theorem mem_restrictSet_iff {x : RepElem G p} :
    x ∈ restrictSet G p ↔ ∃ B μ j, x = .restrict B μ j := by simp [restrictSet]

@[simp] theorem mem_restrictFiber_iff {B : ↥p.1} {μ : ↥(restrictedSet G B.1)} {x : RepElem G p} :
    x ∈ restrictFiber G p B μ ↔ ∃ j : ↥B.1, x = .restrict B μ j := by
  simp [restrictFiber, eq_comm]

@[simp] theorem mem_domSet_iff {x : RepElem G p} :
    x ∈ domSet G p ↔ ∃ t, x = .dom t := by simp [domSet, eq_comm]

end SetMem

end Carrier

section Order

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} {p : Setoid.Partitions (Fin n)}

/-- Explicit partial order relation on `RepElem G p`. -/
def RepElem.le : RepElem G p → RepElem G p → Prop
  | .fence a, .fence b => a ≤ b
  | .fence (.lower i), .restrict _ _ j => i.val = j.1.val ∨ i.val = j.1.val + 1
  | .fence (.lower i), .dom t =>
      ∃ k : Fin n, (i.val = k.val ∨ i.val = k.val + 1) ∧ ∃ θ ∈ G, θ k = t
  | .fence (.upper k), .restrict _ _ j => k = j.1
  | .fence (.upper k), .dom t => ∃ θ ∈ G, θ k = t
  | .group θ, .restrict B μ _ => μ.1 = restrictToBlock B.1 θ.1
  | .group _, .dom _ => True
  | .restrict _ μ j, .dom t => μ.1 j = t
  | .group θ₁, .group θ₂ => θ₁ = θ₂
  | .restrict B₁ μ₁ j₁, .restrict B₂ μ₂ j₂ => B₁ = B₂ ∧ HEq μ₁ μ₂ ∧ HEq j₁ j₂
  | .dom t₁, .dom t₂ => t₁ = t₂
  | _, _ => False

/-- Partial order on `RepElem G p`. -/
instance instPartialOrderRepElem : PartialOrder (RepElem G p) where
  le := RepElem.le
  le_refl x := by
    rcases x with _ | _ | ⟨_, _, _⟩ | _ <;>
      first | exact le_rfl | rfl | exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  le_trans x y z hxy hyz := by
    rcases x with a | θ | ⟨B₁, μ₁, j₁⟩ | t₁ <;>
      rcases y with b | θ' | ⟨B₂, μ₂, j₂⟩ | t₂ <;>
      rcases z with c | θ'' | ⟨B₃, μ₃, j₃⟩ | t₃
    all_goals try exact False.elim hxy
    all_goals try exact False.elim hyz
    all_goals try trivial
    · exact le_trans hxy hyz
    · cases a <;> cases b <;> simp only [RepElem.le, fence_lower_le_lower_iff,
        fence_lower_le_upper_iff, not_fence_upper_le_lower, fence_upper_le_upper_iff] at hxy
      · subst hxy; exact hyz
      · dsimp only [RepElem.le] at hyz ⊢; exact hyz ▸ hxy
      · subst hxy; exact hyz
    · cases a <;> cases b <;> simp only [RepElem.le, fence_lower_le_lower_iff,
        fence_lower_le_upper_iff, not_fence_upper_le_lower, fence_upper_le_upper_iff] at hxy
      · subst hxy; exact hyz
      · dsimp only [RepElem.le] at hyz ⊢; exact ⟨_, hxy, hyz⟩
      · subst hxy; exact hyz
    · rcases hyz with ⟨rfl, hμ, hj⟩; cases hμ; cases hj; exact hxy
    · obtain ⟨θ, hθ, hμ⟩ := mem_restrictedSet_iff.mp μ₂.2
      cases a
      · exact ⟨j₂.1, hxy, θ, hθ, (hμ j₂).symm.trans hyz⟩
      · exact hxy ▸ ⟨θ, hθ, (hμ j₂).symm.trans hyz⟩
    · exact hyz ▸ hxy
    · exact hxy ▸ hyz
    · exact hxy ▸ hyz
    · rcases hyz with ⟨rfl, hμ, hj⟩; cases hμ; cases hj; exact hxy
    · rcases hxy with ⟨rfl, hμ₁, hj₁⟩; rcases hyz with ⟨rfl, hμ₂, hj₂⟩
      exact ⟨rfl, hμ₁.trans hμ₂, hj₁.trans hj₂⟩
    · rcases hxy with ⟨rfl, hμ, hj⟩; cases hμ; cases hj; exact hyz
    · exact hyz ▸ hxy
    · exact Eq.trans hxy hyz
  le_antisymm x y hxy hyx := by
    rcases x with a | θ | ⟨B₁, μ₁, j₁⟩ | t₁ <;>
      rcases y with b | θ' | ⟨B₂, μ₂, j₂⟩ | t₂ <;>
      first
      | exact False.elim hxy
      | exact False.elim hyx
      | exact congrArg RepElem.fence (le_antisymm hxy hyx)
      | exact congrArg RepElem.group hxy
      | exact congrArg RepElem.dom hxy
      | (rcases hxy with ⟨rfl, hμ, hj⟩; cases hμ; cases hj; rfl)

@[simp] theorem repElem_fence_le_fence_iff (a b : Fence n) :
    (RepElem.fence a : RepElem G p) ≤ .fence b ↔ a ≤ b := by simp [LE.le, RepElem.le]

@[simp] theorem repElem_fence_lower_le_restrict_iff (i : Fin n) (B : ↥p.1)
    (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    (RepElem.fence (.lower i) : RepElem G p) ≤ .restrict B μ j ↔
      i.val = j.1.val ∨ i.val = j.1.val + 1 := by simp [LE.le, RepElem.le]

@[simp] theorem repElem_fence_upper_le_restrict_iff (k : Fin n) (B : ↥p.1)
    (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    (RepElem.fence (.upper k) : RepElem G p) ≤ .restrict B μ j ↔ k = j.1 := by
  simp [LE.le, RepElem.le]

@[simp] theorem repElem_fence_lower_le_dom_iff (i t : Fin n) :
    (RepElem.fence (.lower i) : RepElem G p) ≤ .dom t ↔
      ∃ k : Fin n, (i.val = k.val ∨ i.val = k.val + 1) ∧ ∃ θ ∈ G, θ k = t := by
  simp [LE.le, RepElem.le]

@[simp] theorem repElem_fence_upper_le_dom_iff (k t : Fin n) :
    (RepElem.fence (.upper k) : RepElem G p) ≤ .dom t ↔ ∃ θ ∈ G, θ k = t := by
  simp [LE.le, RepElem.le]

@[simp] theorem repElem_group_le_group_iff (θ₁ θ₂ : G) :
    (RepElem.group θ₁ : RepElem G p) ≤ .group θ₂ ↔ θ₁ = θ₂ := by simp [LE.le, RepElem.le]

@[simp] theorem repElem_group_le_restrict_iff (θ : G) (B : ↥p.1)
    (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    (RepElem.group θ : RepElem G p) ≤ .restrict B μ j ↔ μ.1 = restrictToBlock B.1 θ.1 := by
  simp [LE.le, RepElem.le]

@[simp] theorem repElem_group_le_dom (θ : G) (t : Fin n) :
    (RepElem.group θ : RepElem G p) ≤ .dom t := by simp [LE.le, RepElem.le]

@[simp] theorem repElem_restrict_le_restrict_iff
    (B₁ : ↥p.1) (μ₁ : ↥(restrictedSet G B₁.1)) (j₁ : ↥B₁.1)
    (B₂ : ↥p.1) (μ₂ : ↥(restrictedSet G B₂.1)) (j₂ : ↥B₂.1) :
    RepElem.restrict (G := G) (p := p) B₁ μ₁ j₁ ≤ .restrict B₂ μ₂ j₂ ↔
      B₁ = B₂ ∧ HEq μ₁ μ₂ ∧ HEq j₁ j₂ := by simp [LE.le, RepElem.le]

@[simp] theorem repElem_restrict_le_dom_iff (B : ↥p.1) (μ : ↥(restrictedSet G B.1))
    (j : ↥B.1) (t : Fin n) :
    (RepElem.restrict B μ j : RepElem G p) ≤ .dom t ↔ μ.1 j = t := by simp [LE.le, RepElem.le]

@[simp] theorem repElem_dom_le_dom_iff (t₁ t₂ : Fin n) :
    (RepElem.dom t₁ : RepElem G p) ≤ .dom t₂ ↔ t₁ = t₂ := by simp [LE.le, RepElem.le]

@[simp] theorem not_repElem_fence_le_group (a : Fence n) (θ : G) :
    ¬ (RepElem.fence a : RepElem G p) ≤ .group θ := by cases a <;> simp [LE.le, RepElem.le]

@[simp] theorem not_repElem_group_le_fence (θ : G) (a : Fence n) :
    ¬ (RepElem.group θ : RepElem G p) ≤ .fence a := by cases a <;> simp [LE.le, RepElem.le]

@[simp] theorem not_repElem_restrict_le_fence (B : ↥p.1) (μ : ↥(restrictedSet G B.1))
    (j : ↥B.1) (a : Fence n) :
    ¬ (RepElem.restrict B μ j : RepElem G p) ≤ .fence a := by cases a <;> simp [LE.le, RepElem.le]

@[simp] theorem not_repElem_restrict_le_group (B : ↥p.1) (μ : ↥(restrictedSet G B.1))
    (j : ↥B.1) (θ : G) :
    ¬ (RepElem.restrict B μ j : RepElem G p) ≤ .group θ := by simp [LE.le, RepElem.le]

@[simp] theorem not_repElem_dom_le_fence (t : Fin n) (a : Fence n) :
    ¬ (RepElem.dom t : RepElem G p) ≤ .fence a := by cases a <;> simp [LE.le, RepElem.le]

@[simp] theorem not_repElem_dom_le_group (t : Fin n) (θ : G) :
    ¬ (RepElem.dom t : RepElem G p) ≤ .group θ := by simp [LE.le, RepElem.le]

@[simp] theorem not_repElem_dom_le_restrict (t : Fin n) (B : ↥p.1)
    (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    ¬ (RepElem.dom t : RepElem G p) ≤ .restrict B μ j := by simp [LE.le, RepElem.le]

@[simp] theorem repElem_fence_lt_fence_iff (a b : Fence n) :
    (RepElem.fence a : RepElem G p) < .fence b ↔ a < b := by simp [lt_iff_le_not_ge]

@[simp] theorem repElem_fence_lower_lt_restrict_iff (i : Fin n) (B : ↥p.1)
    (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    (RepElem.fence (.lower i) : RepElem G p) < .restrict B μ j ↔
      i.val = j.1.val ∨ i.val = j.1.val + 1 := by simp [lt_iff_le_not_ge]

@[simp] theorem repElem_fence_upper_lt_restrict_iff (k : Fin n) (B : ↥p.1)
    (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    (RepElem.fence (.upper k) : RepElem G p) < .restrict B μ j ↔ k = j.1 := by
  simp [lt_iff_le_not_ge]

@[simp] theorem repElem_fence_lower_lt_dom_iff (i t : Fin n) :
    (RepElem.fence (.lower i) : RepElem G p) < .dom t ↔
      ∃ k : Fin n, (i.val = k.val ∨ i.val = k.val + 1) ∧ ∃ θ ∈ G, θ k = t := by
  simp [lt_iff_le_not_ge]

@[simp] theorem repElem_fence_upper_lt_dom_iff (k t : Fin n) :
    (RepElem.fence (.upper k) : RepElem G p) < .dom t ↔ ∃ θ ∈ G, θ k = t := by
  simp [lt_iff_le_not_ge]

@[simp] theorem repElem_group_lt_restrict_iff (θ : G) (B : ↥p.1)
    (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    (RepElem.group θ : RepElem G p) < .restrict B μ j ↔ μ.1 = restrictToBlock B.1 θ.1 := by
  simp [lt_iff_le_not_ge]

@[simp] theorem repElem_group_lt_dom (θ : G) (t : Fin n) :
    (RepElem.group θ : RepElem G p) < .dom t := by simp [lt_iff_le_not_ge]

@[simp] theorem repElem_restrict_lt_dom_iff (B : ↥p.1) (μ : ↥(restrictedSet G B.1))
    (j : ↥B.1) (t : Fin n) :
    (RepElem.restrict B μ j : RepElem G p) < .dom t ↔ μ.1 j = t := by simp [lt_iff_le_not_ge]

@[simp] theorem not_repElem_dom_lt (t : Fin n) (y : RepElem G p) :
    ¬ (RepElem.dom t : RepElem G p) < y := by
  rw [lt_iff_le_not_ge]; rintro ⟨hle, hnot⟩
  rcases y with a | θ | ⟨B, μ, j⟩ | t'
  · exact not_repElem_dom_le_fence t a hle
  · exact not_repElem_dom_le_group t θ hle
  · exact not_repElem_dom_le_restrict t B μ j hle
  · have heq : t = t' := (repElem_dom_le_dom_iff t t').mp hle; subst heq; exact hnot le_rfl

@[simp] theorem not_repElem_lt_group (x : RepElem G p) (θ : G) : ¬ x < .group θ := by
  rw [lt_iff_le_not_ge]; rintro ⟨hle, hnot⟩
  rcases x with a | θ' | ⟨B, μ, j⟩ | t
  · exact not_repElem_fence_le_group a θ hle
  · have heq : θ' = θ := (repElem_group_le_group_iff θ' θ).mp hle; subst heq; exact hnot le_rfl
  · exact not_repElem_restrict_le_group B μ j θ hle
  · exact not_repElem_dom_le_group t θ hle

@[simp] theorem not_repElem_lt_fence_lower (x : RepElem G p) (i : Fin n) :
    ¬ x < .fence (.lower i) := by
  rw [lt_iff_le_not_ge]; rintro ⟨hle, hnot⟩
  rcases x with a | θ | ⟨B, μ, j⟩ | t
  · exact not_fence_lt_lower a i (lt_iff_le_not_ge.mpr
      ⟨(repElem_fence_le_fence_iff a (.lower i)).mp hle,
       fun h ↦ hnot ((repElem_fence_le_fence_iff (.lower i) a).mpr h)⟩)
  · exact not_repElem_group_le_fence θ (.lower i) hle
  · exact not_repElem_restrict_le_fence B μ j (.lower i) hle
  · exact not_repElem_dom_le_fence t (.lower i) hle

@[simp] theorem not_repElem_restrict_lt_fence (B : ↥p.1) (μ : ↥(restrictedSet G B.1))
    (j : ↥B.1) (a : Fence n) :
    ¬ (RepElem.restrict B μ j : RepElem G p) < .fence a := by simp [lt_iff_le_not_ge]

@[simp] theorem not_repElem_group_lt_fence (θ : G) (a : Fence n) :
    ¬ (RepElem.group θ : RepElem G p) < .fence a := by simp [lt_iff_le_not_ge]

theorem not_repElem_group_lt_group (θ₁ θ₂ : G) :
    ¬ (RepElem.group θ₁ : RepElem G p) < .group θ₂ := not_repElem_lt_group (.group θ₁) θ₂

theorem not_repElem_restrict_lt_restrict
    (B₁ : ↥p.1) (μ₁ : ↥(restrictedSet G B₁.1)) (j₁ : ↥B₁.1)
    (B₂ : ↥p.1) (μ₂ : ↥(restrictedSet G B₂.1)) (j₂ : ↥B₂.1) :
    ¬ RepElem.restrict (G := G) (p := p) B₁ μ₁ j₁ < .restrict B₂ μ₂ j₂ := by
  rw [lt_iff_le_not_ge]; rintro ⟨h1, h2⟩
  obtain ⟨rfl, hμ, hj⟩ := (repElem_restrict_le_restrict_iff B₁ μ₁ j₁ B₂ μ₂ j₂).mp h1
  cases hμ; cases hj; exact h2 le_rfl

theorem not_repElem_dom_lt_dom (t₁ t₂ : Fin n) :
    ¬ (RepElem.dom t₁ : RepElem G p) < .dom t₂ := not_repElem_dom_lt t₁ (.dom t₂)

theorem not_repElem_restrict_lt_group (B : ↥p.1) (μ : ↥(restrictedSet G B.1)) (j : ↥B.1)
    (θ : G) : ¬ (RepElem.restrict B μ j : RepElem G p) < .group θ :=
  not_repElem_lt_group (.restrict B μ j) θ

theorem repElem_fence_lt_dom_iff (a : Fence n) (t : Fin n) :
    (RepElem.fence a : RepElem G p) < .dom t ↔
      ∃ k : Fin n, (a = .upper k ∨ ∃ i : Fin n, a = .lower i ∧ (i.val = k.val ∨
        i.val = k.val + 1)) ∧ ∃ θ ∈ G, θ k = t := by
  cases a with
  | lower i => simp only [repElem_fence_lower_lt_dom_iff, reduceCtorEq, false_or,
      Fence.lower.injEq, exists_eq_left']
  | upper k => simp only [repElem_fence_upper_lt_dom_iff, Fence.upper.injEq, reduceCtorEq,
      false_and, exists_false, or_false, exists_eq_left']

/-- Generating comparabilities (rules 1, 3, 4 of Definition `nontrivblockrep`). -/
inductive RepElem.GenRel : RepElem G p → RepElem G p → Prop
  | fence {i j : Fin n} (h : i.val = j.val ∨ i.val = j.val + 1) :
      GenRel (.fence (.lower i)) (.fence (.upper j))
  | upper_restrict {k : Fin n} {B : ↥p.1} {μ : ↥(restrictedSet G B.1)} {j : ↥B.1}
      (h : k = j.1) : GenRel (.fence (.upper k)) (.restrict B μ j)
  | restrict_dom {B : ↥p.1} {μ : ↥(restrictedSet G B.1)} {j : ↥B.1} {t : Fin n}
      (h : μ.1 j = t) : GenRel (.restrict B μ j) (.dom t)
  | group_restrict {θ : G} {B : ↥p.1} {μ : ↥(restrictedSet G B.1)} {j : ↥B.1}
      (h : μ.1 = restrictToBlock B.1 θ.1) : GenRel (.group θ) (.restrict B μ j)

private theorem repElem_genRel_le {x y : RepElem G p} (h : RepElem.GenRel x y) : x ≤ y := by
  rcases h with h | h | h | h <;> simp [h]

private theorem exists_restrict_dom_path (θ : G) (k t : Fin n) (hθk : θ.1 k = t) :
    ∃ (B : ↥p.1) (μ : ↥(restrictedSet G B.1)) (j : ↥B.1),
      j.1 = k ∧ μ.1 = restrictToBlock B.1 θ.1 ∧ μ.1 j = t := by
  obtain ⟨B, ⟨hB, hkB⟩, _⟩ := p.2.2 k
  refine ⟨⟨B, hB⟩, ⟨restrictToBlock B θ.1,
    mem_restrictedSet_iff.mpr ⟨θ.1, θ.2, fun x ↦ restrictToBlock_apply B θ.1 x⟩⟩,
    ⟨k, hkB⟩, rfl, rfl, ?_⟩
  simpa [restrictToBlock_apply] using hθk

/-- The partial order on `RepElem G p` coincides with the reflexive-transitive closure of the
generating relations. -/
theorem repElem_le_iff_reflTransGen (x y : RepElem G p) :
    x ≤ y ↔ Relation.ReflTransGen RepElem.GenRel x y := by
  constructor
  · intro hxy
    rcases x with a | θ | ⟨B₁, μ₁, j₁⟩ | t₁ <;>
      rcases y with b | θ' | ⟨B₂, μ₂, j₂⟩ | t₂
    · cases a <;> cases b
      · rw [repElem_fence_le_fence_iff, fence_lower_le_lower_iff] at hxy; subst hxy; exact .refl
      · rw [repElem_fence_le_fence_iff, fence_lower_le_upper_iff] at hxy
        exact .single (.fence hxy)
      · exact False.elim (not_fence_upper_le_lower _ _ ((repElem_fence_le_fence_iff _ _).mp hxy))
      · rw [repElem_fence_le_fence_iff, fence_upper_le_upper_iff] at hxy; subst hxy; exact .refl
    · exact False.elim (not_repElem_fence_le_group _ _ hxy)
    · cases a
      · exact .head (.fence ((repElem_fence_lower_le_restrict_iff _ _ _ _).mp hxy))
          (.single (.upper_restrict rfl))
      · exact .single (.upper_restrict ((repElem_fence_upper_le_restrict_iff _ _ _ _).mp hxy))
    · cases a
      · obtain ⟨k, hik, θ, hθ, hθk⟩ := (repElem_fence_lower_le_dom_iff _ _).mp hxy
        obtain ⟨B, μ, j, hj, _, hμj⟩ := exists_restrict_dom_path ⟨θ, hθ⟩ k t₂ hθk
        exact .head (.fence hik) (.head (.upper_restrict hj.symm) (.single (.restrict_dom hμj)))
      · obtain ⟨θ, hθ, hθk⟩ := (repElem_fence_upper_le_dom_iff _ _).mp hxy
        obtain ⟨B, μ, j, hj, _, hμj⟩ := exists_restrict_dom_path ⟨θ, hθ⟩ _ t₂ hθk
        exact .head (.upper_restrict hj.symm) (.single (.restrict_dom hμj))
    · exact False.elim (not_repElem_group_le_fence _ _ hxy)
    · rw [repElem_group_le_group_iff] at hxy; subst hxy; exact .refl
    · exact .single (.group_restrict ((repElem_group_le_restrict_iff _ _ _ _).mp hxy))
    · obtain ⟨B, μ, j, _, hμ, hμj⟩ :=
        exists_restrict_dom_path θ (θ.1⁻¹ t₂) t₂ (θ.1.apply_symm_apply t₂)
      exact .head (.group_restrict hμ) (.single (.restrict_dom hμj))
    · exact False.elim (not_repElem_restrict_le_fence _ _ _ _ hxy)
    · exact False.elim (not_repElem_restrict_le_group _ _ _ _ hxy)
    · obtain ⟨rfl, hμ, hj⟩ := (repElem_restrict_le_restrict_iff _ _ _ _ _ _).mp hxy
      cases hμ; cases hj; exact .refl
    · exact .single (.restrict_dom ((repElem_restrict_le_dom_iff _ _ _ _).mp hxy))
    · exact False.elim (not_repElem_dom_le_fence _ _ hxy)
    · exact False.elim (not_repElem_dom_le_group _ _ hxy)
    · exact False.elim (not_repElem_dom_le_restrict _ _ _ _ hxy)
    · rw [repElem_dom_le_dom_iff] at hxy; subst hxy; exact .refl
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ hbc ih => exact le_trans ih (repElem_genRel_le hbc)

/-- Order embedding of `Fence n` into `RepElem G p`. -/
def fenceEmb (G : Subgroup (Equiv.Perm (Fin n))) (p : Setoid.Partitions (Fin n)) :
    Fence n ↪o RepElem G p where
  toFun := .fence
  inj' _ _ h := RepElem.fence.inj h
  map_rel_iff' := repElem_fence_le_fence_iff _ _

@[simp] theorem fenceEmb_apply (x : Fence n) : fenceEmb G p x = RepElem.fence x := by rfl

theorem isAntichain_groupSet : IsAntichain (· ≤ ·) (groupSet G p) := by
  rw [isAntichain_iff_forall_not_lt]; rintro _ ⟨θ₁, rfl⟩ _ ⟨θ₂, rfl⟩
  exact not_repElem_group_lt_group θ₁ θ₂

theorem isAntichain_restrictSet : IsAntichain (· ≤ ·) (restrictSet G p) := by
  rw [isAntichain_iff_forall_not_lt]; rintro _ ⟨B₁, μ₁, j₁, rfl⟩ _ ⟨B₂, μ₂, j₂, rfl⟩
  exact not_repElem_restrict_lt_restrict B₁ μ₁ j₁ B₂ μ₂ j₂

theorem isAntichain_restrictFiber (B : ↥p.1) (μ : ↥(restrictedSet G B.1)) :
    IsAntichain (· ≤ ·) (restrictFiber G p B μ) := by
  rw [isAntichain_iff_forall_not_lt]; rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
  exact not_repElem_restrict_lt_restrict B μ j₁ B μ j₂

theorem isAntichain_domSet : IsAntichain (· ≤ ·) (domSet G p) := by
  rw [isAntichain_iff_forall_not_lt]; rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
  exact not_repElem_dom_lt_dom t₁ t₂

end Order

section Layers

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} {p : Setoid.Partitions (Fin n)}

/-- When `0 < n`, the maximal elements of `RepElem G p` are precisely `domSet G p`. -/
theorem isMax_repElem_iff (hn : 0 < n) (x : RepElem G p) :
    IsMax x ↔ ∃ t : Fin n, x = .dom t := by
  rw [isMax_iff_forall_not_lt]
  rcases x with (i | k) | θ | ⟨B, μ, j⟩ | t
  · exact ⟨fun h ↦ False.elim (h (.fence (.upper i)) (by simp)), fun ⟨_, ht⟩ ↦ by cases ht⟩
  · refine ⟨fun h ↦ False.elim ?_, fun ⟨_, ht⟩ ↦ by cases ht⟩
    obtain ⟨B, ⟨hB, hkB⟩, _⟩ := p.2.2 k
    let μ : ↥(restrictedSet G B) := ⟨restrictToBlock B 1,
      mem_restrictedSet_iff.mpr ⟨1, G.one_mem, fun x ↦ restrictToBlock_apply B 1 x⟩⟩
    exact h (.restrict ⟨B, hB⟩ μ ⟨k, hkB⟩) (by simp)
  · exact ⟨fun h ↦ False.elim (h (.dom ⟨0, hn⟩) (by simp)), fun ⟨_, ht⟩ ↦ by cases ht⟩
  · exact ⟨fun h ↦ False.elim (h (.dom (μ.1 j)) (by simp)), fun ⟨_, ht⟩ ↦ by cases ht⟩
  · simp

/-- The minimal elements of `RepElem G p` are precisely the lower fence elements and `G`. -/
theorem isMin_repElem_iff (x : RepElem G p) :
    IsMin x ↔ (∃ i, x = .fence (.lower i)) ∨ (∃ θ, x = .group θ) := by
  rw [isMin_iff_forall_not_lt]
  rcases x with (i | k) | θ | ⟨B, μ, j⟩ | t
  · simp
  · exact ⟨fun h ↦ False.elim (h (.fence (.lower k)) (by simp)),
      by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)⟩
  · simp
  · exact ⟨fun h ↦ False.elim (h (.fence (.upper j.1)) (by simp)),
      by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)⟩
  · exact ⟨fun h ↦ False.elim (h (.group 1) (by simp)),
      by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)⟩

/-- Every lower fence element begins a 4-element chain in `RepElem G p`. -/
theorem exists_four_chain_of_fence_lower (i : Fin n) :
    ∃ b c d : RepElem G p, RepElem.fence (.lower i) < b ∧ b < c ∧ c < d := by
  obtain ⟨B, ⟨hB, hiB⟩, _⟩ := p.2.2 i
  let μ : ↥(restrictedSet G B) := ⟨restrictToBlock B 1,
    mem_restrictedSet_iff.mpr ⟨1, G.one_mem, fun x ↦ restrictToBlock_apply B 1 x⟩⟩
  exact ⟨.fence (.upper i), .restrict ⟨B, hB⟩ μ ⟨i, hiB⟩, .dom i,
    by simp, by simp, by simp [μ, restrictToBlock_apply]⟩

/-- No element of `groupSet G p` begins a 4-element chain in `RepElem G p`. -/
theorem not_exists_four_chain_of_group (θ : G) :
    ¬ ∃ b c d : RepElem G p, RepElem.group θ < b ∧ b < c ∧ c < d := by
  rintro ⟨b, c, d, h1, h2, h3⟩
  rcases b with a | θ' | ⟨B, μ, j⟩ | t
  · exact not_repElem_group_lt_fence θ a h1
  · exact not_repElem_group_lt_group θ θ' h1
  · rcases c with a' | θ' | ⟨B', μ', j'⟩ | t'
    · exact not_repElem_restrict_lt_fence B μ j a' h2
    · exact not_repElem_restrict_lt_group B μ j θ' h2
    · exact not_repElem_restrict_lt_restrict B μ j B' μ' j' h2
    · exact not_repElem_dom_lt t' d h3
  · exact not_repElem_dom_lt t c h2

/-- No element of `upperFenceSet G p` ends a 3-element chain in `RepElem G p`. -/
theorem not_exists_three_chain_to_fence_upper (i : Fin n) :
    ¬ ∃ a b : RepElem G p, a < b ∧ b < .fence (.upper i) := by
  rintro ⟨a, b, h1, h2⟩
  rcases b with (j | k) | θ | ⟨B, μ, j⟩ | t
  · exact not_repElem_lt_fence_lower a j h1
  · exact not_fence_upper_lt k (.upper i) ((repElem_fence_lt_fence_iff _ _).mp h2)
  · exact not_repElem_group_lt_fence θ (.upper i) h2
  · exact not_repElem_restrict_lt_fence B μ j (.upper i) h2
  · exact not_repElem_dom_lt t (.fence (.upper i)) h2

/-- Every element of `restrictSet G p` ends a 3-element chain in `RepElem G p`. -/
theorem exists_three_chain_to_restrict (B : ↥p.1) (μ : ↥(restrictedSet G B.1))
    (j : ↥B.1) : ∃ a b : RepElem G p, a < b ∧ b < .restrict B μ j :=
  ⟨.fence (.lower j.1), .fence (.upper j.1), by simp, by simp⟩

end Layers

section Examples

/-- Equivalence between `G` and `restrictedSet G Set.univ`. -/
noncomputable def trivialRestrictEquiv {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≃ ↥(restrictedSet G Set.univ) :=
  Equiv.ofBijective
    (fun θ ↦ ⟨restrictToBlock Set.univ θ.1,
      mem_restrictedSet_iff.mpr ⟨θ.1, θ.2, fun x ↦ restrictToBlock_apply Set.univ θ.1 x⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Equiv.ext fun x ↦ by
        simpa [restrictToBlock_apply] using congrArg (fun f ↦ f.1 ⟨x, Set.mem_univ x⟩) h),
      fun ⟨_, hμ⟩ ↦ let ⟨θ, hθ, h⟩ := mem_restrictedSet_iff.mp hμ
        ⟨⟨θ, hθ⟩, Subtype.ext (funext fun x ↦ by simp [restrictToBlock_apply, h x])⟩⟩

/-- `Set.univ` belongs to the trivial block system partition. -/
theorem mem_trivialBlockSystem_univ {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    Set.univ ∈ (trivialBlockSystem hn G).toPartitions.1 := by
  rw [InvariantBlockSystem.coe_toPartitions, trivialBlockSystem_blocks]; exact Set.mem_singleton _

/-- For the trivial partition `{Set.univ}` (`0 < n`) and any `θ : G`, the fiber `D^{θ|_univ}`
has cardinality `n`, is an antichain, and lies strictly above `group θ`. -/
theorem trivialPartition_restrictFiber_card {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) (θ : G) :
    let p := (trivialBlockSystem hn G).toPartitions
    let B : ↥p.1 := ⟨Set.univ, mem_trivialBlockSystem_univ hn G⟩
    let μ : ↥(restrictedSet G B.1) := ⟨restrictToBlock B.1 θ.1,
      mem_restrictedSet_iff.mpr ⟨θ.1, θ.2, fun x ↦ restrictToBlock_apply B.1 θ.1 x⟩⟩
    Nat.card (restrictFiber G p B μ) = n ∧
      IsAntichain (· ≤ ·) (restrictFiber G p B μ) ∧
      ∀ x ∈ restrictFiber G p B μ, RepElem.group θ < x := by
  intro p B μ
  refine ⟨?_, isAntichain_restrictFiber B μ, fun _ ⟨_, hj⟩ ↦ by subst hj; simp [μ]⟩
  have hcard : Nat.card (restrictFiber G p B μ) = Nat.card ↥B.1 := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun j : ↥B.1 ↦ ⟨RepElem.restrict B μ j, ⟨j, rfl⟩⟩)
      ⟨fun _ _ h ↦ by cases Subtype.mk.inj h; rfl, fun ⟨_, j, rfl⟩ ↦ ⟨j, rfl⟩⟩).symm
  rw [hcard]
  change Nat.card ↥(Set.univ : Set (Fin n)) = n
  rw [Nat.card_congr (Equiv.Set.univ (Fin n)), Nat.card_fin]

section SubgroupMaps

variable {n : ℕ} {G H : Subgroup (Equiv.Perm (Fin n))}

/-- Underlying map induced by subgroup inclusion `G ≤ H`. -/
def repElemSubgroupFun (hGH : G ≤ H) (p : Setoid.Partitions (Fin n)) :
    RepElem G p → RepElem H p
  | .fence x => .fence x
  | .group θ => .group ⟨θ.1, hGH θ.2⟩
  | .restrict B μ j =>
      .restrict B ⟨μ.1,
        let ⟨θ, hθ, h⟩ := mem_restrictedSet_iff.mp μ.2
        mem_restrictedSet_iff.mpr ⟨θ, hGH hθ, h⟩⟩ j
  | .dom t => .dom t

@[simp] theorem repElemSubgroupFun_fence (hGH : G ≤ H) (p : Setoid.Partitions (Fin n))
    (x : Fence n) : repElemSubgroupFun hGH p (.fence x) = .fence x := by simp [repElemSubgroupFun]

@[simp] theorem repElemSubgroupFun_group (hGH : G ≤ H) (p : Setoid.Partitions (Fin n))
    (θ : G) : repElemSubgroupFun hGH p (.group θ) = .group ⟨θ.1, hGH θ.2⟩ := by
  simp [repElemSubgroupFun]

@[simp] theorem repElemSubgroupFun_dom (hGH : G ≤ H) (p : Setoid.Partitions (Fin n))
    (t : Fin n) : repElemSubgroupFun hGH p (.dom t) = .dom t := by simp [repElemSubgroupFun]

theorem repElemSubgroupFun_injective (hGH : G ≤ H) (p : Setoid.Partitions (Fin n)) :
    Function.Injective (repElemSubgroupFun hGH p) := by
  intro x y hxy
  rcases x with a | θ₁ | ⟨B₁, μ₁, j₁⟩ | t₁ <;>
    rcases y with b | θ₂ | ⟨B₂, μ₂, j₂⟩ | t₂ <;>
    dsimp [repElemSubgroupFun] at hxy
  all_goals try cases hxy
  · rfl
  · congr 1; exact Subtype.ext (congrArg (fun g : H ↦ g.1) (RepElem.group.inj hxy))
  · obtain ⟨rfl, hμ, hj⟩ := RepElem.restrict.inj hxy
    have hμeq : μ₁ = μ₂ := Subtype.ext
      (congrArg (fun z : ↥(restrictedSet H B₁.1) ↦ z.1) (eq_of_heq hμ))
    subst hμeq; cases hj; rfl
  · rfl

/-- Subgroup inclusion `G ≤ H` embeds the generating relation `RepElem.GenRel` (deletion of
`θ ∉ G` and `D^θ` from the generating comparabilities). -/
def repElemSubgroupGenRelEmb (hGH : G ≤ H) (p : Setoid.Partitions (Fin n)) :
    RepElem.GenRel (G := G) (p := p) ↪r RepElem.GenRel (G := H) (p := p) where
  toFun := repElemSubgroupFun hGH p
  inj' := repElemSubgroupFun_injective hGH p
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h <;> constructor <;> assumption⟩
    rcases x with (i | k) | θ | ⟨B₁, μ₁, j₁⟩ | t₁ <;>
      rcases y with (i' | k') | θ' | ⟨B₂, μ₂, j₂⟩ | t₂ <;>
      dsimp [repElemSubgroupFun] at h
    all_goals try (exfalso; cases h; done)
    · cases h with | fence h => exact .fence h
    · cases h with | upper_restrict h => exact .upper_restrict h
    · cases h with | group_restrict h => exact .group_restrict h
    · cases h with | restrict_dom h => exact .restrict_dom h

/-- Subgroup inclusion `G ≤ H` induces an injective order homomorphism
`RepElem G p →o RepElem H p`. -/
def repElemSubgroupHom (hGH : G ≤ H) (p : Setoid.Partitions (Fin n)) :
    RepElem G p →o RepElem H p where
  toFun := repElemSubgroupFun hGH p
  monotone' x y hxy := by
    rw [repElem_le_iff_reflTransGen] at hxy ⊢
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((repElemSubgroupGenRelEmb hGH p).map_rel_iff.mpr hbc)

@[simp] theorem repElemSubgroupHom_apply (hGH : G ≤ H) (p : Setoid.Partitions (Fin n))
    (x : RepElem G p) : repElemSubgroupHom hGH p x = repElemSubgroupFun hGH p x := by rfl

/-- When `G` and `H` share the same orbits on `Fin n`, `repElemSubgroupFun` is an order
embedding `RepElem G p ↪o RepElem H p`. -/
def repElemSubgroupEmb (hGH : G ≤ H)
    (horb : ∀ k : Fin n, MulAction.orbit G k = MulAction.orbit H k)
    (p : Setoid.Partitions (Fin n)) : RepElem G p ↪o RepElem H p where
  toFun := repElemSubgroupFun hGH p
  inj' := repElemSubgroupFun_injective hGH p
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ (repElemSubgroupHom hGH p).monotone h⟩
    rcases x with a | θ | ⟨B₁, μ₁, j₁⟩ | t₁ <;>
      rcases y with b | θ' | ⟨B₂, μ₂, j₂⟩ | t₂ <;>
      dsimp [repElemSubgroupFun] at h
    · exact (repElem_fence_le_fence_iff a b).mp h
    · exact False.elim (not_repElem_fence_le_group _ _ h)
    · cases a
      · exact (repElem_fence_lower_le_restrict_iff _ _ _ _).mp h
      · exact (repElem_fence_upper_le_restrict_iff _ _ _ _).mp h
    · cases a
      · obtain ⟨k, hik, θ, hθH, hθk⟩ := (repElem_fence_lower_le_dom_iff _ _).mp h
        obtain ⟨⟨σ, hσG⟩, hσk⟩ := (Set.ext_iff.mp (horb k) t₂).mpr ⟨⟨θ, hθH⟩, hθk⟩
        exact (repElem_fence_lower_le_dom_iff _ _).mpr ⟨k, hik, σ, hσG, hσk⟩
      · obtain ⟨θ, hθH, hθk⟩ := (repElem_fence_upper_le_dom_iff _ _).mp h
        obtain ⟨⟨σ, hσG⟩, hσk⟩ := (Set.ext_iff.mp (horb _) t₂).mpr ⟨⟨θ, hθH⟩, hθk⟩
        exact (repElem_fence_upper_le_dom_iff _ _).mpr ⟨σ, hσG, hσk⟩
    · exact False.elim (not_repElem_group_le_fence _ _ h)
    · exact (repElem_group_le_group_iff _ _).mpr
        (Subtype.ext (congrArg (fun g : H ↦ g.1) ((repElem_group_le_group_iff _ _).mp h)))
    · rw [repElem_group_le_restrict_iff] at h ⊢; exact h
    · exact repElem_group_le_dom _ _
    · exact False.elim (not_repElem_restrict_le_fence _ _ _ _ h)
    · exact False.elim (not_repElem_restrict_le_group _ _ _ _ h)
    · obtain ⟨rfl, hμ, hj⟩ := (repElem_restrict_le_restrict_iff _ _ _ _ _ _).mp h
      exact (repElem_restrict_le_restrict_iff _ _ _ _ _ _).mpr ⟨rfl,
        heq_of_eq (Subtype.ext (congrArg (fun z : ↥(restrictedSet H B₁.1) ↦ z.1)
          (eq_of_heq hμ))), hj⟩
    · exact (repElem_restrict_le_dom_iff _ _ _ _).mp h
    · exact False.elim (not_repElem_dom_le_fence _ _ h)
    · exact False.elim (not_repElem_dom_le_group _ _ h)
    · exact False.elim (not_repElem_dom_le_restrict _ _ _ _ h)
    · exact (repElem_dom_le_dom_iff _ _).mp h

/-- For a transitive subgroup `G ≤ H`, `repElemSubgroupFun` is an order embedding
`RepElem G p ↪o RepElem H p`. -/
def repElemSubgroupEmbOfPretransitive (hGH : G ≤ H) [MulAction.IsPretransitive G (Fin n)]
    (p : Setoid.Partitions (Fin n)) : RepElem G p ↪o RepElem H p :=
  let _ : MulAction.IsPretransitive H (Fin n) :=
    ⟨fun x y ↦ let ⟨g, hg⟩ := MulAction.exists_smul_eq G x y; ⟨⟨g.1, hGH g.2⟩, hg⟩⟩
  repElemSubgroupEmb hGH
    (fun k ↦ by rw [MulAction.orbit_eq_univ G k, MulAction.orbit_eq_univ H k]) p

/-- `repElemSubgroupFun` reflects `≤` iff `G` and `H` have identical orbits on `Fin n`. -/
theorem repElemSubgroupFun_reflects_le_iff (hGH : G ≤ H) (p : Setoid.Partitions (Fin n)) :
    (∀ x y : RepElem G p, repElemSubgroupFun hGH p x ≤ repElemSubgroupFun hGH p y → x ≤ y) ↔
      ∀ k : Fin n, MulAction.orbit G k = MulAction.orbit H k := by
  refine ⟨fun href k ↦ Set.Subset.antisymm ?_ ?_,
    fun horb x y h ↦ (repElemSubgroupEmb hGH horb p).map_rel_iff.mp h⟩
  · rintro _ ⟨⟨θ, hθ⟩, rfl⟩; exact ⟨⟨θ, hGH hθ⟩, rfl⟩
  · rintro _ ⟨⟨θ, hθ⟩, rfl⟩
    obtain ⟨σ, hσ, hσk⟩ := (repElem_fence_upper_le_dom_iff k (θ k)).mp
      (href (.fence (.upper k)) (.dom (θ k))
        ((repElem_fence_upper_le_dom_iff k (θ k)).mpr ⟨θ, hθ, rfl⟩))
    exact ⟨⟨σ, hσ⟩, hσk⟩

/-- Counterexample showing `repElemSubgroupFun` need not be an order embedding for intransitive
subgroups (`⊥ ≤ ⊤` on `Fin 2`), where `u₀ ≤ t₁` holds in `U_{S₂}` but fails in `U_⊥`. -/
theorem not_orderEmbedding_repElemSubgroupFun_bot_top :
    let G : Subgroup (Equiv.Perm (Fin 2)) := ⊥
    let H : Subgroup (Equiv.Perm (Fin 2)) := ⊤
    let p := (trivialBlockSystem (by decide : 0 < 2) G).toPartitions
    ∃ x y : RepElem G p,
      repElemSubgroupFun (bot_le : G ≤ H) p x ≤ repElemSubgroupFun (bot_le : G ≤ H) p y ∧
        ¬ x ≤ y := by
  intro G H p
  refine ⟨.fence (.upper 0), .dom 1, ?_, fun h ↦ ?_⟩
  · exact (repElem_fence_upper_le_dom_iff 0 1).mpr ⟨Equiv.swap 0 1, trivial, by decide⟩
  · obtain ⟨θ, hθ, h01⟩ := (repElem_fence_upper_le_dom_iff 0 1).mp h
    rw [Subgroup.mem_bot] at hθ; subst hθ; exact absurd h01 (by decide)

end SubgroupMaps

/-- Concrete `S₃` representation from Figure 1 (`U_{S₃ ⋊ {{1,2,3}}}`): total cardinality `33`
(`6` fence elements, `6` group elements, `18` restricted-layer elements, and `3` domain
elements). -/
theorem s3_trivial_repres_card :
    let G : Subgroup (Equiv.Perm (Fin 3)) := ⊤
    let p := (trivialBlockSystem (by decide : 0 < 3) G).toPartitions
    Nat.card (Fence 3) = 6 ∧ Nat.card G = 6 ∧
      Nat.card (Σ B : ↥p.1, ↥(restrictedSet G B.1) × ↥B.1) = 18 ∧
      Nat.card (Fin 3) = 3 ∧ Nat.card (RepElem G p) = 33 := by
  intro G p
  have hF : Nat.card (Fence 3) = 6 := card_fence 3
  have hG : Nat.card G = 6 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hT : Nat.card (Fin 3) = 3 := Nat.card_fin 3
  have hD : Nat.card (Σ B : ↥p.1, ↥(restrictedSet G B.1) × ↥B.1) = 18 := by
    let B₀ : ↥p.1 := ⟨Set.univ, mem_trivialBlockSystem_univ (by decide : 0 < 3) G⟩
    have huniv : ∀ B : ↥p.1, B.1 = Set.univ := fun ⟨_, hB⟩ ↦ by
      rw [InvariantBlockSystem.coe_toPartitions, trivialBlockSystem_blocks] at hB; exact hB
    let eSig : (Σ B : ↥p.1, ↥(restrictedSet G B.1) × ↥B.1) ≃
        ↥(restrictedSet G Set.univ) × ↥(Set.univ : Set (Fin 3)) :=
      { toFun := fun ⟨B, μ, j⟩ ↦ ⟨(huniv B) ▸ μ, (huniv B) ▸ j⟩
        invFun := fun ⟨μ, j⟩ ↦ ⟨B₀, μ, j⟩
        left_inv := fun ⟨⟨B, hB⟩, μ, j⟩ ↦ by cases huniv ⟨B, hB⟩; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr eSig, Nat.card_prod,
      ← Nat.card_congr (trivialRestrictEquiv G), hG,
      Nat.card_congr (Equiv.Set.univ (Fin 3)), hT]
  refine ⟨hF, hG, hD, hT, ?_⟩
  rw [Nat.card_congr (repElemEquivSum G p), Nat.card_sum, Nat.card_sum, Nat.card_sum,
    hF, hG, hD, hT]

end Examples

end Papers.arxiv_2308_10394
