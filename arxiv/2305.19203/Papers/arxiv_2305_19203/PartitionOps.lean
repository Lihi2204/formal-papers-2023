module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eytan Singher, Shachar Itzhaky, "Colored
   E-Graph: Equality Reasoning with Conditions", arXiv:2305.19203,
   https://arxiv.org/abs/2305.19203. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.DisjointSet.Spec
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max

/-!
# Finite Partition Coarsening, Canonical Representatives, and Joins

This module provides coarsening order, canonical representative selection, computable lattice
joins, pair-list merging, and fresh-element extensions on
`Cslib.DataStructure.DisjointSet.Partition` for the formalization of Eytan Singher and Shachar
Itzhaky, *Colored E-Graph: Equality Reasoning with Conditions* (`arXiv:2305.19203`,
`main.tex`, Sections 2–4).

## Main definitions

* `Papers.arxiv_2305_19203.PartitionLe`: coarsening order (`p ≤ q`) on `Partition n`.
* `Papers.arxiv_2305_19203.partitionRep`: canonical representative (minimum element of each
  equivalence class) on `Partition n`.
* `Papers.arxiv_2305_19203.mergePairs` and `partitionJoin`: computable sequential merging and
  lattice join `p ⊔ q` of finite partitions.
* `Papers.arxiv_2305_19203.extendPartition` and `extendPartitionAttach`: extending a partition
  on `Fin n` to `Fin (n + 1)` by adding a singleton or attaching to an existing class.

## Main results

* `Papers.arxiv_2305_19203.classOf_eq_biUnion_of_partitionLe`: every coarsened equivalence class
  is the union of the finer classes it contains.
* `Papers.arxiv_2305_19203.numComponents_lt_of_partitionLe_ne`: strict coarsening strictly
  decreases `numComponents`.
* `Papers.arxiv_2305_19203.partitionJoin_toSetoid`, `partitionJoin_merge_left`,
  `partitionJoin_merge_right`: lattice join characterization and merge commutation laws.
-/

public section

namespace Papers.arxiv_2305_19203

open Cslib.DataStructure.DisjointSet

section PartitionAPI

variable {n : ℕ}

/-- Coarsening order on finite partitions: `PartitionLe p q` means every `p`-equivalence holds in
`q` (`main.tex:435-436`). -/
def PartitionLe (p q : Partition n) : Prop :=
  ∀ x y : Fin n, p.rel x y = true → q.rel x y = true

/-- Eliminate `PartitionLe p q` on an equivalent pair. -/
theorem PartitionLe.rel {p q : Partition n} (h : PartitionLe p q) {x y : Fin n}
    (hxy : p.rel x y = true) : q.rel x y = true :=
  h x y hxy

/-- Introduction rule for `PartitionLe`. -/
theorem partitionLe_intro {p q : Partition n}
    (h : ∀ x y : Fin n, p.rel x y = true → q.rel x y = true) : PartitionLe p q :=
  h

/-- `PartitionLe` coincides with the `Setoid` ordering on `toSetoid`. -/
theorem partitionLe_iff_toSetoid_le {p q : Partition n} :
    PartitionLe p q ↔ p.toSetoid ≤ q.toSetoid :=
  Iff.rfl

/-- Reflexivity of `PartitionLe`. -/
theorem partitionLe_refl (p : Partition n) : PartitionLe p p :=
  fun _ _ h ↦ h

/-- Transitivity of `PartitionLe`. -/
theorem partitionLe_trans {p q r : Partition n}
    (hpq : PartitionLe p q) (hqr : PartitionLe q r) : PartitionLe p r :=
  fun x y h ↦ hqr x y (hpq x y h)

/-- Antisymmetry of `PartitionLe`. -/
theorem partitionLe_antisymm {p q : Partition n}
    (hpq : PartitionLe p q) (hqp : PartitionLe q p) : p = q := by
  ext x y
  exact Bool.eq_iff_iff.mpr ⟨hpq x y, hqp x y⟩

/-- The discrete partition is coarsened by every partition on `Fin n`. -/
theorem partitionLe_discrete (p : Partition n) : PartitionLe (Partition.discrete n) p := by
  intro x y h
  have hxy : x = y := Partition.rel_discrete_eq_true.mp h
  subst hxy
  exact p.refl x

/-- Merging two classes coarsens a partition. -/
theorem partitionLe_merge (p : Partition n) (x y : Fin n) : PartitionLe p (p.merge x y) :=
  fun _ _ h ↦ Partition.rel_merge_eq_true.mpr (.inl h)

/-- Universal property of `Partition.merge` under `PartitionLe`. -/
theorem merge_le_of_le {p q : Partition n} {x y : Fin n}
    (hpq : PartitionLe p q) (hxy : q.rel x y = true) : PartitionLe (p.merge x y) q := by
  intro a b hab
  rcases Partition.rel_merge_eq_true.mp hab with h | ⟨hax, hyb⟩ | ⟨hay, hxb⟩
  · exact hpq a b h
  · exact q.trans (q.trans (hpq a x hax) hxy) (hpq y b hyb)
  · exact q.trans (q.trans (hpq a y hay) (q.symm hxy)) (hpq x b hxb)

/-- Monotonicity of `Partition.merge` under `PartitionLe`. -/
theorem merge_mono {p q : Partition n} (hpq : PartitionLe p q) (x y : Fin n) :
    PartitionLe (p.merge x y) (q.merge x y) :=
  merge_le_of_le (partitionLe_trans hpq (partitionLe_merge q x y))
    (Partition.rel_merge_eq_true.mpr (.inr (.inl ⟨q.refl x, q.refl y⟩)))

/-- If `q` coarsens `p`, then every `q`-class is the union of the `p`-classes of its elements
(`main.tex:451`). -/
theorem classOf_eq_biUnion_of_partitionLe {p q : Partition n} (hpq : PartitionLe p q) (x : Fin n) :
    q.classOf x = (q.classOf x).biUnion p.classOf := by
  ext z
  simp only [Partition.mem_classOf, Finset.mem_biUnion]
  constructor
  · intro hxz
    exact ⟨z, hxz, p.refl z⟩
  · rintro ⟨y, hxy, hyz⟩
    exact q.trans hxy (hpq y z hyz)

private theorem biUnion_classOf_eq {p q : Partition n} (hpq : PartitionLe p q) (x : Fin n) :
    (p.classOf x).biUnion q.classOf = q.classOf x := by
  ext z
  simp only [Finset.mem_biUnion, Partition.mem_classOf]
  constructor
  · rintro ⟨y, hxy, hyz⟩
    exact q.trans (hpq x y hxy) hyz
  · intro hxz
    exact ⟨x, p.refl x, hxz⟩

private theorem components_eq_image_of_partitionLe {p q : Partition n} (hpq : PartitionLe p q) :
    q.components = p.components.image (fun c ↦ c.biUnion q.classOf) := by
  ext s
  simp only [Partition.mem_components, Finset.mem_image]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨p.classOf x, ⟨x, rfl⟩, biUnion_classOf_eq hpq x⟩
  · rintro ⟨c, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (biUnion_classOf_eq hpq x).symm⟩

/-- Coarsening weakly decreases the number of equivalence classes. -/
theorem numComponents_le_of_partitionLe {p q : Partition n} (hpq : PartitionLe p q) :
    q.numComponents ≤ p.numComponents := by
  change q.components.card ≤ p.components.card
  rw [components_eq_image_of_partitionLe hpq]
  exact Finset.card_image_le

/-- A coarsening with the same number of components must equal the original partition. -/
theorem eq_of_partitionLe_of_numComponents_eq {p q : Partition n}
    (hpq : PartitionLe p q) (hcard : q.numComponents = p.numComponents) : p = q := by
  apply partitionLe_antisymm hpq
  have hcard' : (p.components.image (fun c ↦ c.biUnion q.classOf)).card = p.components.card := by
    rw [← components_eq_image_of_partitionLe hpq]
    exact hcard
  have hinj := Finset.injOn_of_card_image_eq hcard'
  intro x y hxy
  have hfx : (p.classOf x).biUnion q.classOf = (p.classOf y).biUnion q.classOf := by
    rw [biUnion_classOf_eq hpq x, biUnion_classOf_eq hpq y]
    exact Partition.classOf_eq_iff.mpr hxy
  have hcls : p.classOf x = p.classOf y :=
    hinj (p.classOf_mem_components x) (p.classOf_mem_components y) hfx
  exact Partition.classOf_eq_iff.mp hcls

/-- Any strict coarsening strictly decreases `numComponents`. -/
theorem numComponents_lt_of_partitionLe_ne {p q : Partition n}
    (hpq : PartitionLe p q) (hne : p ≠ q) : q.numComponents < p.numComponents := by
  have hle := numComponents_le_of_partitionLe hpq
  have hneq : q.numComponents ≠ p.numComponents :=
    fun heq ↦ hne (eq_of_partitionLe_of_numComponents_eq hpq heq)
  omega

/-- Canonical representative of `x` in `p`: the minimum element of `p.classOf x` (`main.tex:254`).
-/
def partitionRep (p : Partition n) (x : Fin n) : Fin n :=
  (p.classOf x).min' (p.classOf_nonempty x)

/-- The canonical representative `partitionRep p x` belongs to `p.classOf x`. -/
theorem partitionRep_mem_classOf (p : Partition n) (x : Fin n) :
    partitionRep p x ∈ p.classOf x :=
  Finset.min'_mem (p.classOf x) (p.classOf_nonempty x)

/-- Every element is `p`-equivalent to its canonical representative. -/
theorem rel_partitionRep (p : Partition n) (x : Fin n) : p.rel x (partitionRep p x) = true :=
  Partition.mem_classOf.mp (partitionRep_mem_classOf p x)

/-- Every canonical representative is `p`-equivalent to its element. -/
theorem partitionRep_rel (p : Partition n) (x : Fin n) : p.rel (partitionRep p x) x = true :=
  p.symm (rel_partitionRep p x)

/-- Two elements share the same canonical representative iff they are `p`-equivalent. -/
theorem partitionRep_eq_iff (p : Partition n) (x y : Fin n) :
    partitionRep p x = partitionRep p y ↔ p.rel x y = true := by
  constructor
  · intro h
    have hx := rel_partitionRep p x
    have hy := rel_partitionRep p y
    rw [h] at hx
    exact p.trans hx (p.symm hy)
  · intro h
    simp only [partitionRep, Partition.classOf_eq_iff.mpr h]

/-- `partitionRep` is idempotent. -/
@[simp]
theorem partitionRep_idem (p : Partition n) (x : Fin n) :
    partitionRep p (partitionRep p x) = partitionRep p x :=
  (partitionRep_eq_iff p _ _).mpr (partitionRep_rel p x)

/-- On the discrete partition, every element is its own canonical representative. -/
@[simp]
theorem partitionRep_discrete (x : Fin n) : partitionRep (Partition.discrete n) x = x :=
  Partition.rel_discrete_eq_true.mp (partitionRep_rel (Partition.discrete n) x)

/-- The canonical representatives of `p` are in bijection with `p.components`, so their count equals
`p.numComponents`. -/
theorem card_image_partitionRep (p : Partition n) :
    (Finset.univ.image (partitionRep p)).card = p.numComponents := by
  change (Finset.univ.image (partitionRep p)).card = p.components.card
  refine Finset.card_bij (fun r _ ↦ p.classOf r) ?_ ?_ ?_
  · intro r _
    exact p.classOf_mem_components r
  · intro r₁ hr₁ r₂ hr₂ heq
    rcases Finset.mem_image.mp hr₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨x₂, _, rfl⟩
    have hrel := Partition.classOf_eq_iff.mp heq
    rw [← partitionRep_idem p x₁, ← partitionRep_idem p x₂]
    exact (partitionRep_eq_iff p _ _).mpr hrel
  · intro s hs
    rcases Partition.mem_components.mp hs with ⟨x, rfl⟩
    refine ⟨partitionRep p x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, ?_⟩
    exact Partition.classOf_eq_iff.mpr (partitionRep_rel p x)

/-- Merging a list of pairs sequentially into a partition `p`. -/
def mergePairs (p : Partition n) (pairs : List (Fin n × Fin n)) : Partition n :=
  pairs.foldl (fun acc uv ↦ acc.merge uv.1 uv.2) p

@[simp]
theorem mergePairs_nil (p : Partition n) : mergePairs p [] = p := by
  rfl

@[simp]
theorem mergePairs_cons (p : Partition n) (uv : Fin n × Fin n) (rest : List (Fin n × Fin n)) :
    mergePairs p (uv :: rest) = mergePairs (p.merge uv.1 uv.2) rest := by
  rfl

/-- `mergePairs` coarsens the input partition. -/
theorem partitionLe_mergePairs (p : Partition n) (pairs : List (Fin n × Fin n)) :
    PartitionLe p (mergePairs p pairs) := by
  induction pairs generalizing p with
  | nil => exact partitionLe_refl p
  | cons uv rest ih =>
    exact partitionLe_trans (partitionLe_merge p uv.1 uv.2) (ih (p.merge uv.1 uv.2))

/-- Every pair in `pairs` is related in `mergePairs p pairs`. -/
theorem mergePairs_rel_of_mem {p : Partition n} {pairs : List (Fin n × Fin n)}
    {x y : Fin n} (hmem : (x, y) ∈ pairs) :
    (mergePairs p pairs).rel x y = true := by
  induction pairs generalizing p with
  | nil => cases hmem
  | cons uv rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact partitionLe_mergePairs (p.merge x y) rest x y
        (Partition.rel_merge_eq_true.mpr (.inr (.inl ⟨p.refl x, p.refl y⟩)))
    · exact ih hrest

/-- Universal minimality property of `mergePairs` against another `Partition n`. -/
theorem mergePairs_le {p q : Partition n} {pairs : List (Fin n × Fin n)}
    (hpq : PartitionLe p q) (hpairs : ∀ uv ∈ pairs, q.rel uv.1 uv.2 = true) :
    PartitionLe (mergePairs p pairs) q := by
  induction pairs generalizing p with
  | nil => exact hpq
  | cons uv rest ih =>
    refine ih (merge_le_of_le hpq (hpairs uv List.mem_cons_self)) ?_
    intro ab hab
    exact hpairs ab (List.mem_cons_of_mem uv hab)

/-- Universal minimality property of `mergePairs` against any `Setoid (Fin n)`. -/
theorem mergePairs_toSetoid_le {p : Partition n} {s : Setoid (Fin n)}
    {pairs : List (Fin n × Fin n)}
    (hp : p.toSetoid ≤ s) (hpairs : ∀ uv ∈ pairs, s uv.1 uv.2) :
    (mergePairs p pairs).toSetoid ≤ s := by
  induction pairs generalizing p with
  | nil => exact hp
  | cons uv rest ih =>
    refine ih ?_ (fun ab hab ↦ hpairs ab (List.mem_cons_of_mem uv hab))
    intro a b hab
    rcases Partition.rel_merge_eq_true.mp hab with h | ⟨hax, hyb⟩ | ⟨hay, hxb⟩
    · exact hp h
    · exact s.trans' (s.trans' (hp hax) (hpairs uv List.mem_cons_self)) (hp hyb)
    · exact s.trans' (s.trans' (hp hay) (s.symm' (hpairs uv List.mem_cons_self))) (hp hxb)

/-- Monotonicity of `mergePairs` in both the starting partition and the pair list. -/
theorem mergePairs_mono {p q : Partition n} {pairs₁ pairs₂ : List (Fin n × Fin n)}
    (hpq : PartitionLe p q) (hsub : ∀ uv ∈ pairs₁, uv ∈ pairs₂) :
    PartitionLe (mergePairs p pairs₁) (mergePairs q pairs₂) :=
  mergePairs_le (partitionLe_trans hpq (partitionLe_mergePairs q pairs₂))
    fun uv huv ↦ mergePairs_rel_of_mem (hsub uv huv)

/-- Computable lattice join `p ⊔ q` of two finite partitions on `Fin n`. -/
def partitionJoin (p q : Partition n) : Partition n :=
  mergePairs p ((List.finRange n).flatMap fun x ↦
    ((List.finRange n).filter fun y ↦ q.rel x y).map fun y ↦ (x, y))

/-- Left coarsening bound for `partitionJoin`. -/
theorem partitionLe_join_left (p q : Partition n) : PartitionLe p (partitionJoin p q) :=
  partitionLe_mergePairs p _

/-- Right coarsening bound for `partitionJoin`. -/
theorem partitionLe_join_right (p q : Partition n) : PartitionLe q (partitionJoin p q) := by
  intro x y hxy
  refine mergePairs_rel_of_mem ?_
  rw [List.mem_flatMap]
  refine ⟨x, List.mem_finRange x, ?_⟩
  rw [List.mem_map]
  exact ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, hxy⟩, rfl⟩

/-- Universal least-upper-bound property of `partitionJoin`. -/
theorem partitionJoin_le {p q r : Partition n}
    (hp : PartitionLe p r) (hq : PartitionLe q r) : PartitionLe (partitionJoin p q) r := by
  refine mergePairs_le hp ?_
  intro uv huv
  rw [List.mem_flatMap] at huv
  rcases huv with ⟨x, _, hmap⟩
  rw [List.mem_map] at hmap
  rcases hmap with ⟨y, hfilt, rfl⟩
  exact hq x y (List.mem_filter.mp hfilt).2

/-- `partitionJoin p q` induces the exact `Setoid` lattice join `p.toSetoid ⊔ q.toSetoid`. -/
theorem partitionJoin_toSetoid (p q : Partition n) :
    (partitionJoin p q).toSetoid = p.toSetoid ⊔ q.toSetoid := by
  apply le_antisymm
  · refine mergePairs_toSetoid_le le_sup_left ?_
    intro uv huv
    rw [List.mem_flatMap] at huv
    rcases huv with ⟨x, _, hmap⟩
    rw [List.mem_map] at hmap
    rcases hmap with ⟨y, hfilt, rfl⟩
    have hq : q.toSetoid x y := (List.mem_filter.mp hfilt).2
    exact (le_sup_right : q.toSetoid ≤ p.toSetoid ⊔ q.toSetoid) hq
  · exact sup_le (partitionLe_join_left p q) (partitionLe_join_right p q)

/-- Commutativity of `partitionJoin`. -/
theorem partitionJoin_comm (p q : Partition n) : partitionJoin p q = partitionJoin q p :=
  partitionLe_antisymm
    (partitionJoin_le (partitionLe_join_right q p) (partitionLe_join_left q p))
    (partitionJoin_le (partitionLe_join_right p q) (partitionLe_join_left p q))

/-- Associativity of `partitionJoin`. -/
theorem partitionJoin_assoc (p q r : Partition n) :
    partitionJoin (partitionJoin p q) r = partitionJoin p (partitionJoin q r) :=
  partitionLe_antisymm
    (partitionJoin_le
      (partitionJoin_le (partitionLe_join_left _ _)
        (partitionLe_trans (partitionLe_join_left _ _) (partitionLe_join_right _ _)))
      (partitionLe_trans (partitionLe_join_right _ _) (partitionLe_join_right _ _)))
    (partitionJoin_le
      (partitionLe_trans (partitionLe_join_left _ _) (partitionLe_join_left _ _))
      (partitionJoin_le
        (partitionLe_trans (partitionLe_join_right _ _) (partitionLe_join_left _ _))
        (partitionLe_join_right _ _)))

/-- Idempotence of `partitionJoin`. -/
@[simp]
theorem partitionJoin_idem (p : Partition n) : partitionJoin p p = p :=
  partitionLe_antisymm (partitionJoin_le (partitionLe_refl p) (partitionLe_refl p))
    (partitionLe_join_left p p)

/-- Monotonicity of `partitionJoin`. -/
theorem partitionJoin_mono {p₁ p₂ q₁ q₂ : Partition n}
    (hp : PartitionLe p₁ p₂) (hq : PartitionLe q₁ q₂) :
    PartitionLe (partitionJoin p₁ q₁) (partitionJoin p₂ q₂) :=
  partitionJoin_le
    (partitionLe_trans hp (partitionLe_join_left p₂ q₂))
    (partitionLe_trans hq (partitionLe_join_right p₂ q₂))

/-- Absorbing law when the left argument already coarsens the right. -/
theorem partitionJoin_of_le_left {p q : Partition n} (h : PartitionLe q p) :
    partitionJoin p q = p :=
  partitionLe_antisymm (partitionJoin_le (partitionLe_refl p) h) (partitionLe_join_left p q)

/-- Absorbing law when the right argument already coarsens the left. -/
theorem partitionJoin_of_le_right {p q : Partition n} (h : PartitionLe p q) :
    partitionJoin p q = q :=
  partitionLe_antisymm (partitionJoin_le h (partitionLe_refl q)) (partitionLe_join_right p q)

/-- Merging `(x, y)` on the left of a join equals merging `(x, y)` after the join. -/
theorem partitionJoin_merge_left (p q : Partition n) (x y : Fin n) :
    partitionJoin (p.merge x y) q = (partitionJoin p q).merge x y := by
  apply partitionLe_antisymm
  · refine partitionJoin_le ?_
      (partitionLe_trans (partitionLe_join_right p q) (partitionLe_merge _ x y))
    exact merge_le_of_le
      (partitionLe_trans (partitionLe_join_left p q) (partitionLe_merge _ x y))
      (Partition.rel_merge_eq_true.mpr (.inr (.inl ⟨(partitionJoin p q).refl x,
        (partitionJoin p q).refl y⟩)))
  · refine merge_le_of_le (partitionJoin_mono (partitionLe_merge p x y) (partitionLe_refl q)) ?_
    exact partitionLe_join_left (p.merge x y) q x y
      (Partition.rel_merge_eq_true.mpr (.inr (.inl ⟨p.refl x, p.refl y⟩)))

/-- Merging `(x, y)` on the right of a join equals merging `(x, y)` after the join. -/
theorem partitionJoin_merge_right (p q : Partition n) (x y : Fin n) :
    partitionJoin p (q.merge x y) = (partitionJoin p q).merge x y := by
  rw [partitionJoin_comm, partitionJoin_merge_left, partitionJoin_comm]

/-- Extend `p : Partition n` to `Fin (n + 1)` by adding `Fin.last n` as a fresh singleton class. -/
def extendPartition (p : Partition n) : Partition (n + 1) where
  rel a b :=
    a.lastCases (b.lastCases true fun _ ↦ false)
      fun x ↦ b.lastCases false fun y ↦ p.rel x y
  refl a := by
    induction a using Fin.lastCases with
    | last => simp
    | cast x => simp
  symm {a b} h := by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => simp
      | cast y => simp at h
    | cast x =>
      induction b using Fin.lastCases with
      | last => simp at h
      | cast y => simpa using p.symm (by simpa using h)
  trans {a b c} h₁ h₂ := by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last =>
        induction c using Fin.lastCases with
        | last => simp
        | cast z => simp at h₂
      | cast y => simp at h₁
    | cast x =>
      induction b using Fin.lastCases with
      | last => simp at h₁
      | cast y =>
        induction c using Fin.lastCases with
        | last => simp at h₂
        | cast z => simpa using p.trans (by simpa using h₁) (by simpa using h₂)

@[simp]
theorem rel_extendPartition_castSucc (p : Partition n) (x y : Fin n) :
    (extendPartition p).rel x.castSucc y.castSucc = p.rel x y := by
  simp [extendPartition]

@[simp]
theorem rel_extendPartition_last_castSucc (p : Partition n) (y : Fin n) :
    (extendPartition p).rel (Fin.last n) y.castSucc = false := by
  simp [extendPartition]

@[simp]
theorem rel_extendPartition_castSucc_last (p : Partition n) (x : Fin n) :
    (extendPartition p).rel x.castSucc (Fin.last n) = false := by
  simp [extendPartition]

/-- Reflexivity on the fresh element `Fin.last n` in `extendPartition p`. -/
theorem rel_extendPartition_last_last (p : Partition n) :
    (extendPartition p).rel (Fin.last n) (Fin.last n) = true := by
  simp [extendPartition]

/-- `extendPartition` is monotone under `PartitionLe`. -/
theorem extendPartition_mono {p q : Partition n} (hpq : PartitionLe p q) :
    PartitionLe (extendPartition p) (extendPartition q) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => simp
    | cast y => simp at hab
  | cast x =>
    induction b using Fin.lastCases with
    | last => simp at hab
    | cast y => simpa using hpq x y (by simpa using hab)

/-- `extendPartition` commutes with `partitionJoin`. -/
theorem extendPartition_join (p q : Partition n) :
    extendPartition (partitionJoin p q) =
      partitionJoin (extendPartition p) (extendPartition q) := by
  apply partitionLe_antisymm
  · intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact (partitionJoin _ _).refl _
      | cast y => simp at hab
    | cast x =>
      induction b using Fin.lastCases with
      | last => simp at hab
      | cast y =>
        have hxy : (partitionJoin p q).rel x y = true := by simpa using hab
        let r : Partition n := {
          rel u v := (partitionJoin (extendPartition p) (extendPartition q)).rel
            u.castSucc v.castSucc
          refl u := (partitionJoin _ _).refl _
          symm h := (partitionJoin _ _).symm h
          trans h₁ h₂ := (partitionJoin _ _).trans h₁ h₂
        }
        have hp : PartitionLe p r := fun u v huv ↦
          partitionLe_join_left (extendPartition p) (extendPartition q) u.castSucc v.castSucc
            (by simpa using huv)
        have hq : PartitionLe q r := fun u v huv ↦
          partitionLe_join_right (extendPartition p) (extendPartition q) u.castSucc v.castSucc
            (by simpa using huv)
        exact partitionJoin_le hp hq x y hxy
  · exact partitionJoin_le
      (extendPartition_mono (partitionLe_join_left p q))
      (extendPartition_mono (partitionLe_join_right p q))

/-- Extend `p : Partition n` to `Fin (n + 1)` by attaching `Fin.last n` to the equivalence class of
`w : Fin n`, leaving all relations on `Fin n` identical to `p`. -/
def extendPartitionAttach (p : Partition n) (w : Fin n) : Partition (n + 1) where
  rel a b :=
    a.lastCases (b.lastCases true fun y ↦ p.rel w y)
      fun x ↦ b.lastCases (p.rel x w) fun y ↦ p.rel x y
  refl a := by
    induction a using Fin.lastCases with
    | last => simp
    | cast x => simp
  symm {a b} h := by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => simp
      | cast y => simpa using p.symm (by simpa using h)
    | cast x =>
      induction b using Fin.lastCases with
      | last => simpa using p.symm (by simpa using h)
      | cast y => simpa using p.symm (by simpa using h)
  trans {a b c} h₁ h₂ := by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last =>
        induction c using Fin.lastCases with
        | last => simp
        | cast z => simpa using h₂
      | cast y =>
        induction c using Fin.lastCases with
        | last => simp
        | cast z => simpa using p.trans (by simpa using h₁) (by simpa using h₂)
    | cast x =>
      induction b using Fin.lastCases with
      | last =>
        induction c using Fin.lastCases with
        | last => simpa using h₁
        | cast z => simpa using p.trans (by simpa using h₁) (by simpa using h₂)
      | cast y =>
        induction c using Fin.lastCases with
        | last => simpa using p.trans (by simpa using h₁) (by simpa using h₂)
        | cast z => simpa using p.trans (by simpa using h₁) (by simpa using h₂)

@[simp]
theorem rel_extendPartitionAttach_castSucc (p : Partition n) (w x y : Fin n) :
    (extendPartitionAttach p w).rel x.castSucc y.castSucc = p.rel x y := by
  simp [extendPartitionAttach]

@[simp]
theorem rel_extendPartitionAttach_last_castSucc (p : Partition n) (w y : Fin n) :
    (extendPartitionAttach p w).rel (Fin.last n) y.castSucc = p.rel w y := by
  simp [extendPartitionAttach]

@[simp]
theorem rel_extendPartitionAttach_castSucc_last (p : Partition n) (w x : Fin n) :
    (extendPartitionAttach p w).rel x.castSucc (Fin.last n) = p.rel x w := by
  simp [extendPartitionAttach]

/-- `extendPartitionAttach p w` coarsens `extendPartition p`. -/
theorem extendPartition_le_attach (p : Partition n) (w : Fin n) :
    PartitionLe (extendPartition p) (extendPartitionAttach p w) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => exact (extendPartitionAttach p w).refl _
    | cast y => simp at hab
  | cast x =>
    induction b using Fin.lastCases with
    | last => simp at hab
    | cast y => simpa using hab

end PartitionAPI

end Papers.arxiv_2305_19203
