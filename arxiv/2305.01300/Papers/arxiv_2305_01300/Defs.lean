module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Adriani, Alberto G. Setti, "The
   L^1-Liouville property on graphs", arXiv:2305.01300, https://arxiv.org/abs/2305.01300, DOI:
   https://doi.org/10.1007/s00041-023-10025-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.FiniteHeatKernel
public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Ends.Properties

/-!
# Core Definitions and Subgraph Topology for the $L^1$-Liouville Property on Graphs

Subgraph topology, complement components, and the global and Dirichlet $L^1$-Liouville properties
for weighted graphs $G = (V, b, m)$, following A. Adriani and A. G. Setti, *The $L^1$-Liouville
property on graphs* (`arXiv:2305.01300v1`).

## Main declarations

- **Subgraph topology**: `subgraphInterior`, `subgraphBoundary`, `subgraphClosure`,
  `formalLaplacian_eq_of_mem_subgraphInterior`, `laplacian_eq_of_mem_subgraphInterior`,
  `connected_induce_subgraphInterior_subgraphClosure`.
- **Complement components**: `weight_eq_zero_of_componentCompl_ne`,
  `finite_subgraphBoundary_componentCompl`, `infinite_subgraphInterior_componentCompl`,
  `subgraphInterior_compl_eq_iUnion_componentCompl`, `finite_componentCompl`.
- **$L^1$-Liouville properties**: `IsL1Liouville`, `isL1Liouville_iff_abs`,
  `IsDirichletL1Liouville`, `isDirichletL1Liouville_iff_zero_outside`,
  `isDirichletL1Liouville_iff_abs`.

## Source correspondence

Corresponds to A. Adriani and A. G. Setti, *The $L^1$-Liouville property on graphs*,
`arXiv:2305.01300v1`: Section 2 (subgraph interior and inner boundary), Section 3
(Definition 3.1: $L^1$-Liouville property), and Section 5 (Definition 5.1:
$\mathcal{D}$-$L^1$-Liouville property and complement components).
-/

public section

namespace Papers.arxiv_2305_01300

open WeightedGraph

/-! ### Subgraph Interior, Inner Boundary, Closure, and Complement Components -/

section SubgraphTopology

variable {X : Type*} {b : X → X → ℝ}

/-- The interior $\mathrm{int}\, W = \{y \in W \mid \forall x \notin W,\, b(x, y) = 0\}$ of a
vertex subset $W$. -/
def subgraphInterior (b : X → X → ℝ) (W : Set X) : Set X :=
  {y ∈ W | ∀ x ∉ W, b x y = 0}

lemma subgraphInterior_def (b : X → X → ℝ) (W : Set X) :
    subgraphInterior b W = {y ∈ W | ∀ x ∉ W, b x y = 0} := by
  rfl

@[simp, grind =]
lemma mem_subgraphInterior_iff (b : X → X → ℝ) (W : Set X) (y : X) :
    y ∈ subgraphInterior b W ↔ y ∈ W ∧ ∀ x ∉ W, b x y = 0 :=
  Iff.rfl

lemma subgraphInterior_subset (b : X → X → ℝ) (W : Set X) :
    subgraphInterior b W ⊆ W :=
  fun _ hy ↦ hy.1

/-- Monotonicity of `subgraphInterior` with respect to set inclusion. -/
theorem subgraphInterior_mono (b : X → X → ℝ) {W₁ W₂ : Set X} (h : W₁ ⊆ W₂) :
    subgraphInterior b W₁ ⊆ subgraphInterior b W₂ :=
  fun _ hy ↦ ⟨h hy.1, fun x hx ↦ hy.2 x fun hx1 ↦ hx (h hx1)⟩

@[simp, grind =]
lemma subgraphInterior_univ (b : X → X → ℝ) :
    subgraphInterior b Set.univ = Set.univ := by
  ext y
  simp

/-- The inner boundary $\partial W = W \setminus \mathrm{int}\, W$ of a vertex subset $W$. -/
def subgraphBoundary (b : X → X → ℝ) (W : Set X) : Set X :=
  W \ subgraphInterior b W

lemma subgraphBoundary_def (b : X → X → ℝ) (W : Set X) :
    subgraphBoundary b W = W \ subgraphInterior b W := by
  rfl

@[simp, grind =]
lemma mem_subgraphBoundary_iff (b : X → X → ℝ) (W : Set X) (y : X) :
    y ∈ subgraphBoundary b W ↔ y ∈ W ∧ ∃ x ∉ W, b x y ≠ 0 := by
  rw [subgraphBoundary_def, Set.mem_sdiff, mem_subgraphInterior_iff]
  refine ⟨fun ⟨hy, hnot⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, x, hx, hne⟩ ↦ ⟨hy, fun h ↦ hne (h.2 x hx)⟩⟩
  by_contra hall
  push Not at hall
  exact hnot ⟨hy, hall⟩

lemma subgraphBoundary_subset (b : X → X → ℝ) (W : Set X) :
    subgraphBoundary b W ⊆ W :=
  Set.sdiff_subset

lemma disjoint_subgraphInterior_subgraphBoundary (b : X → X → ℝ) (W : Set X) :
    Disjoint (subgraphInterior b W) (subgraphBoundary b W) :=
  disjoint_sdiff_self_right

lemma subgraphInterior_union_subgraphBoundary (b : X → X → ℝ) (W : Set X) :
    subgraphInterior b W ∪ subgraphBoundary b W = W :=
  Set.union_sdiff_cancel (subgraphInterior_subset b W)

/-- Under `IsGraphWeight b`, $y \in \partial W$ iff $y \in W$ and $\exists x \notin W,\,
b(x, y) > 0$. -/
theorem mem_subgraphBoundary_iff_exists_pos (hb : IsGraphWeight b) (W : Set X) (y : X) :
    y ∈ subgraphBoundary b W ↔ y ∈ W ∧ ∃ x ∉ W, 0 < b x y := by
  rw [mem_subgraphBoundary_iff]
  refine and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦
    ⟨fun hne ↦ lt_of_le_of_ne (hb.nonneg x y) (Ne.symm hne), ne_of_gt⟩

/-- On a locally finite graph weight, if $W^c$ is finite then $\partial W$ is finite. -/
theorem finite_subgraphBoundary_of_finite_compl (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {W : Set X} (hW : Wᶜ.Finite) :
    (subgraphBoundary b W).Finite :=
  (hW.biUnion fun x _ ↦ hfin x).subset fun y hy ↦ by
    rcases (mem_subgraphBoundary_iff_exists_pos hb W y).mp hy with ⟨_, x, hx, hpos⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, ne_of_gt hpos⟩

/-- On a locally finite graph weight, if $W^c$ is finite then $(\mathrm{int}\, W)^c$ is finite. -/
theorem finite_compl_subgraphInterior_of_finite_compl (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {W : Set X} (hW : Wᶜ.Finite) :
    (subgraphInterior b W)ᶜ.Finite := by
  classical
  exact (hW.union (finite_subgraphBoundary_of_finite_compl hb hfin hW)).subset fun y hy ↦
    if hyW : y ∈ W then Or.inr ⟨hyW, hy⟩ else Or.inl hyW

/-- Locality of `formalLaplacian`: if $y \in \mathrm{int}\, W$ and $f = g$ on $W$, then
$(L_b f)(y) = (L_b g)(y)$. -/
theorem formalLaplacian_eq_of_mem_subgraphInterior (hb : IsGraphWeight b) {W : Set X} {y : X}
    (hy : y ∈ subgraphInterior b W) {f g : X → ℝ} (hfg : ∀ z ∈ W, f z = g z) :
    formalLaplacian b f y = formalLaplacian b g y := by
  rw [formalLaplacian_def, formalLaplacian_def]
  refine tsum_congr fun z ↦ ?_
  by_cases hz : z ∈ W
  · rw [hfg y hy.1, hfg z hz]
  · rw [hb.symm y z, hy.2 z hz, zero_mul, zero_mul]

/-- Locality of `weightedFormalLaplacian`: if $y \in \mathrm{int}\, W$ and $f = g$ on $W$, then
$(\Delta_{b, m} f)(y) = (\Delta_{b, m} g)(y)$. -/
theorem laplacian_eq_of_mem_subgraphInterior (hb : IsGraphWeight b) {m : X → ℝ} {W : Set X} {y : X}
    (hy : y ∈ subgraphInterior b W) {f g : X → ℝ} (hfg : ∀ z ∈ W, f z = g z) :
    weightedFormalLaplacian b m f y = weightedFormalLaplacian b m g y := by
  rw [weightedFormalLaplacian_apply, weightedFormalLaplacian_apply,
    formalLaplacian_eq_of_mem_subgraphInterior hb hy hfg]

/-- The one-step closure $\overline{U} = U \cup \{z \mid \exists y \in U,\, b(y, z) \ne 0\}$. -/
def subgraphClosure (b : X → X → ℝ) (U : Set X) : Set X :=
  U ∪ {z | ∃ y ∈ U, b y z ≠ 0}

lemma subgraphClosure_def (b : X → X → ℝ) (U : Set X) :
    subgraphClosure b U = U ∪ {z | ∃ y ∈ U, b y z ≠ 0} := by
  rfl

@[simp, grind =]
lemma mem_subgraphClosure_iff (b : X → X → ℝ) (U : Set X) (z : X) :
    z ∈ subgraphClosure b U ↔ z ∈ U ∨ ∃ y ∈ U, b y z ≠ 0 :=
  Iff.rfl

lemma subset_subgraphClosure (b : X → X → ℝ) (U : Set X) :
    U ⊆ subgraphClosure b U :=
  Set.subset_union_left

/-- Monotonicity of `subgraphClosure` with respect to set inclusion. -/
theorem subgraphClosure_mono (b : X → X → ℝ) {U₁ U₂ : Set X} (h : U₁ ⊆ U₂) :
    subgraphClosure b U₁ ⊆ subgraphClosure b U₂ :=
  fun _ hz ↦ hz.elim (fun hz1 ↦ Or.inl (h hz1)) fun ⟨y, hy, hne⟩ ↦ Or.inr ⟨y, h hy, hne⟩

/-- Every subset $U$ is contained in $\mathrm{int}(\overline{U})$. -/
theorem subset_subgraphInterior_subgraphClosure (hb : IsGraphWeight b) (U : Set X) :
    U ⊆ subgraphInterior b (subgraphClosure b U) := fun y hy ↦
  ⟨Or.inl hy, fun x hx ↦ by
    by_contra hne
    exact hx (Or.inr ⟨y, hy, by rw [hb.symm]; exact hne⟩)⟩

/-- If the induced subgraph on $U$ is connected, then the induced subgraph on
$\mathrm{int}(\overline{U})$ is connected. -/
theorem connected_induce_subgraphInterior_subgraphClosure (hb : IsGraphWeight b) {U : Set X}
    (hconn : ((supportGraph b hb).induce U).Connected) :
    ((supportGraph b hb).induce (subgraphInterior b (subgraphClosure b U))).Connected := by
  let I := subgraphInterior b (subgraphClosure b U)
  have hUI : U ⊆ I := subset_subgraphInterior_subgraphClosure hb U
  have hneU : Nonempty U := hconn.nonempty
  have : Nonempty I := ⟨⟨hneU.some.1, hUI hneU.some.2⟩⟩
  let f : ((supportGraph b hb).induce U) →g ((supportGraph b hb).induce I) :=
    { toFun := fun u ↦ ⟨u.1, hUI u.2⟩, map_rel' := fun h ↦ h }
  have htoU : ∀ v : I, ∃ u : U, ((supportGraph b hb).induce I).Reachable v (f u) := by
    rintro ⟨v, hv⟩
    rcases hv.1 with hvU | ⟨u, huU, hne⟩
    · exact ⟨⟨v, hvU⟩, SimpleGraph.Reachable.rfl⟩
    · refine ⟨⟨u, huU⟩, SimpleGraph.Adj.reachable ?_⟩
      change 0 < b v u
      rw [hb.symm]
      exact lt_of_le_of_ne (hb.nonneg u v) (Ne.symm hne)
  refine SimpleGraph.Connected.mk fun v₁ v₂ ↦ ?_
  obtain ⟨u₁, h1⟩ := htoU v₁
  obtain ⟨u₂, h2⟩ := htoU v₂
  obtain ⟨w⟩ := hconn u₁ u₂
  have hmid : ((supportGraph b hb).induce I).Reachable (f u₁) (f u₂) := ⟨w.map f⟩
  exact h1.trans (hmid.trans h2.symm)

/-- There are no positive-weight edges between distinct complement components of a finite $K$. -/
theorem weight_eq_zero_of_componentCompl_ne (hb : IsGraphWeight b) (K : Finset X)
    {C₁ C₂ : (supportGraph b hb).ComponentCompl (K : Set X)} (hne : C₁ ≠ C₂)
    {x y : X} (hx : x ∈ C₁) (hy : y ∈ C₂) : b x y = 0 := by
  by_contra h0
  have hadj : (supportGraph b hb).Adj x y := lt_of_le_of_ne (hb.nonneg x y) (Ne.symm h0)
  have hyC1 := SimpleGraph.ComponentCompl.mem_of_adj x y hx
    (SimpleGraph.ComponentCompl.notMem_of_mem hy) hadj
  exact Set.disjoint_left.mp (SimpleGraph.ComponentCompl.pairwise_disjoint hne) hyC1 hy

/-- Every component $C$ outside a finite set $K$ has finite inner boundary $\partial C$. -/
theorem finite_subgraphBoundary_componentCompl (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (K : Finset X)
    (C : (supportGraph b hb).ComponentCompl (K : Set X)) :
    (subgraphBoundary b (C : Set X)).Finite :=
  (K.finite_toSet.biUnion fun k _ ↦ hfin k).subset fun y hy ↦ by
    rcases (mem_subgraphBoundary_iff b (C : Set X) y).mp hy with ⟨hyC, x, hxC, hne⟩
    have hxK : x ∈ (K : Set X) := by
      by_contra hxnotK
      have hadj : (supportGraph b hb).Adj y x := by
        rw [supportGraph_adj, hb.symm]
        exact lt_of_le_of_ne (hb.nonneg x y) (Ne.symm hne)
      exact hxC (SimpleGraph.ComponentCompl.mem_of_adj y x hyC hxnotK hadj)
    exact Set.mem_iUnion₂.mpr ⟨x, hxK, hne⟩

/-- If a complement component $C$ of $K$ is infinite, then $\mathrm{int}\, C$ is also infinite. -/
theorem infinite_subgraphInterior_componentCompl (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (K : Finset X)
    (C : (supportGraph b hb).ComponentCompl (K : Set X)) (hC : (C : Set X).Infinite) :
    (subgraphInterior b (C : Set X)).Infinite := by
  have heq : (C : Set X) \ subgraphBoundary b (C : Set X) = subgraphInterior b (C : Set X) := by
    ext y
    simp only [Set.mem_sdiff, mem_subgraphBoundary_iff, mem_subgraphInterior_iff]
    refine ⟨fun ⟨hyC, hnot⟩ ↦ ⟨hyC, fun x hxC ↦ by by_contra hne; exact hnot ⟨hyC, x, hxC, hne⟩⟩,
      fun ⟨hyC, hall⟩ ↦ ⟨hyC, fun ⟨_, x, hxC, hne⟩ ↦ hne (hall x hxC)⟩⟩
  rw [← heq]
  exact hC.sdiff (finite_subgraphBoundary_componentCompl hb hfin K C)

/-- The interior of $K^c$ is the union of the interiors of the complement components of $K$. -/
theorem subgraphInterior_compl_eq_iUnion_componentCompl (hb : IsGraphWeight b) (K : Finset X) :
    subgraphInterior b (K : Set X)ᶜ =
      ⋃ C : (supportGraph b hb).ComponentCompl (K : Set X), subgraphInterior b (C : Set X) := by
  ext y
  simp only [mem_subgraphInterior_iff, Set.mem_iUnion, Set.mem_compl_iff]
  constructor
  · rintro ⟨hyK, hall⟩
    refine ⟨(supportGraph b hb).componentComplMk hyK,
      (supportGraph b hb).componentComplMk_mem hyK, fun x hxC ↦ ?_⟩
    by_cases hxK : x ∈ (K : Set X)
    · exact hall x (by simpa using hxK)
    · by_contra hne
      have hadj : (supportGraph b hb).Adj y x := by
        rw [supportGraph_adj, hb.symm]
        exact lt_of_le_of_ne (hb.nonneg x y) (Ne.symm hne)
      exact hxC (SimpleGraph.ComponentCompl.mem_of_adj y x
        ((supportGraph b hb).componentComplMk_mem hyK) hxK hadj)
  · rintro ⟨C, hyC, hall⟩
    exact ⟨SimpleGraph.ComponentCompl.notMem_of_mem hyC, fun x hx ↦
      hall x fun hxC ↦ SimpleGraph.ComponentCompl.notMem_of_mem hxC (not_not.mp hx)⟩

private lemma componentCompl_eq_of_mem_both {G : SimpleGraph X} {K : Set X}
    {C₁ C₂ : G.ComponentCompl K} {x : X} (h1 : x ∈ C₁) (h2 : x ∈ C₂) : C₁ = C₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (SimpleGraph.ComponentCompl.pairwise_disjoint hne) h1 h2

private lemma exists_adj_mem_of_walk_to_set {G : SimpleGraph X} {K : Set X} {u v : X}
    (p : G.Walk u v) (hu : u ∉ K) (hv : v ∈ K) :
    ∃ y ∈ (G.componentComplMk hu : Set X), ∃ k ∈ K, G.Adj k y := by
  induction p with
  | nil => exact absurd hv hu
  | @cons u w v hadj q ih =>
    by_cases hw : w ∈ K
    · exact ⟨u, G.componentComplMk_mem hu, w, hw, hadj.symm⟩
    · obtain ⟨y, hy, k, hk, hadj'⟩ := ih hw hv
      have hmem : w ∈ G.componentComplMk hu :=
        SimpleGraph.ComponentCompl.mem_of_adj u w (G.componentComplMk_mem hu) hw hadj
      have heq : G.componentComplMk hw = G.componentComplMk hu :=
        componentCompl_eq_of_mem_both (G.componentComplMk_mem hw) hmem
      exact ⟨y, heq ▸ hy, k, hk, hadj'⟩

private lemma componentCompl_eq_of_empty {G : SimpleGraph X} (hconn : G.Connected) {K : Set X}
    (hK : K = ∅) (C₁ C₂ : G.ComponentCompl K) : C₁ = C₂ := by
  obtain ⟨x, hx⟩ := C₁.nonempty
  obtain ⟨y, hy⟩ := C₂.nonempty
  obtain ⟨p⟩ := hconn x y
  have hwalk : ∀ {u v : X}, G.Walk u v → u ∈ C₁ → v ∈ C₁ := by
    intro u v q hu
    induction q with
    | nil => exact hu
    | @cons a b c hadj _ ih =>
      exact ih (SimpleGraph.ComponentCompl.mem_of_adj a b hu (by simp [hK]) hadj)
  exact componentCompl_eq_of_mem_both (hwalk p hx) hy

/-- A connected locally finite weighted graph has only finitely many complement components outside
any finite vertex set $K$. -/
theorem finite_componentCompl (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (K : Finset X) :
    Finite ((supportGraph b hb).ComponentCompl (K : Set X)) := by
  by_cases hK : K.Nonempty
  · let S : Set X := ⋃ k ∈ (K : Set X), {y | b k y ≠ 0}
    have hSfin : S.Finite := K.finite_toSet.biUnion fun k _ ↦ hfin k
    have hex : ∀ C : (supportGraph b hb).ComponentCompl (K : Set X), ∃ y ∈ S, y ∈ C := by
      intro C
      obtain ⟨x, hx⟩ := C.nonempty
      obtain ⟨k₀, hk₀⟩ := hK
      have hxK : x ∉ (K : Set X) := SimpleGraph.ComponentCompl.notMem_of_mem hx
      obtain ⟨p⟩ := hconn x k₀
      obtain ⟨y, hy, k, hk, hadj⟩ := exists_adj_mem_of_walk_to_set p hxK hk₀
      have hCeq : (supportGraph b hb).componentComplMk hxK = C :=
        componentCompl_eq_of_mem_both ((supportGraph b hb).componentComplMk_mem hxK) hx
      refine ⟨y, Set.mem_iUnion₂.mpr ⟨k, hk, ne_of_gt hadj⟩, hCeq ▸ hy⟩
    let f : (supportGraph b hb).ComponentCompl (K : Set X) → S :=
      fun C ↦ ⟨(hex C).choose, (hex C).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro C₁ C₂ hEq
      have hval : (hex C₁).choose = (hex C₂).choose := congrArg Subtype.val hEq
      have hmem1 : (hex C₁).choose ∈ C₁ := (hex C₁).choose_spec.2
      have hmem2 : (hex C₁).choose ∈ C₂ := hval ▸ (hex C₂).choose_spec.2
      exact componentCompl_eq_of_mem_both hmem1 hmem2
    have : Finite S := hSfin.to_subtype
    exact Finite.of_injective f hf
  · rw [Finset.not_nonempty_iff_eq_empty] at hK
    have hKcoe : (K : Set X) = ∅ := by simp [hK]
    have : Subsingleton ((supportGraph b hb).ComponentCompl (K : Set X)) :=
      ⟨fun C₁ C₂ ↦ componentCompl_eq_of_empty hconn hKcoe C₁ C₂⟩
    exact Finite.of_subsingleton

end SubgraphTopology

/-! ### Global and Dirichlet $L^1$-Liouville Properties -/

section L1Liouville

variable {X : Type*}

/-- A weighted graph $(V, b, m)$ satisfies the $L^1$-Liouville property if every nonnegative
superharmonic function in $L^1(V, m)$ is constant. -/
def IsL1Liouville (b : X → X → ℝ) (m : X → ℝ) : Prop :=
  ∀ u : X → ℝ, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ weightedFormalLaplacian b m u x) →
    Summable (fun x ↦ u x * m x) → ∀ x y, u x = u y

lemma isL1Liouville_def (b : X → X → ℝ) (m : X → ℝ) :
    IsL1Liouville b m =
      (∀ u : X → ℝ, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ weightedFormalLaplacian b m u x) →
        Summable (fun x ↦ u x * m x) → ∀ x y, u x = u y) := by
  rfl

@[simp, grind =]
lemma isL1Liouville_iff (b : X → X → ℝ) (m : X → ℝ) :
    IsL1Liouville b m ↔
      ∀ u : X → ℝ, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ weightedFormalLaplacian b m u x) →
        Summable (fun x ↦ u x * m x) → ∀ x y, u x = u y :=
  Iff.rfl

/-- Equivalent formulation of `IsL1Liouville` using `|u x| * m x` for $L^1(V, m)$ summability. -/
theorem isL1Liouville_iff_abs (b : X → X → ℝ) (m : X → ℝ) :
    IsL1Liouville b m ↔
      ∀ u : X → ℝ, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ weightedFormalLaplacian b m u x) →
        Summable (fun x ↦ |u x| * m x) → ∀ x y, u x = u y := by
  constructor
  · intro h u hu hΔ hsum
    refine h u hu hΔ (hsum.congr fun x ↦ ?_)
    rw [abs_of_nonneg (hu x)]
  · intro h u hu hΔ hsum
    refine h u hu hΔ (hsum.congr fun x ↦ ?_)
    rw [abs_of_nonneg (hu x)]

/-- A subgraph $W \subseteq V$ satisfies the Dirichlet $L^1$-Liouville property
($\mathcal{D}$-$L^1$-Liouville) if every nonnegative function on $W$ vanishing on $\partial W$,
summable on $W$ with respect to $m$, and satisfying $\Delta u \ge 0$ on $\mathrm{int}\, W$,
vanishes identically on $W$. -/
def IsDirichletL1Liouville (b : X → X → ℝ) (m : X → ℝ) (W : Set X) : Prop :=
  ∀ u : X → ℝ, (∀ x ∈ W, 0 ≤ u x) →
    (∀ x ∈ subgraphInterior b W, 0 ≤ weightedFormalLaplacian b m u x) →
    (∀ x ∈ subgraphBoundary b W, u x = 0) →
    Summable (fun x : W ↦ u x * m x) → ∀ x ∈ W, u x = 0

lemma isDirichletL1Liouville_def (b : X → X → ℝ) (m : X → ℝ) (W : Set X) :
    IsDirichletL1Liouville b m W =
      (∀ u : X → ℝ, (∀ x ∈ W, 0 ≤ u x) →
        (∀ x ∈ subgraphInterior b W, 0 ≤ weightedFormalLaplacian b m u x) →
        (∀ x ∈ subgraphBoundary b W, u x = 0) →
        Summable (fun x : W ↦ u x * m x) → ∀ x ∈ W, u x = 0) := by
  rfl

@[simp, grind =]
lemma isDirichletL1Liouville_iff (b : X → X → ℝ) (m : X → ℝ) (W : Set X) :
    IsDirichletL1Liouville b m W ↔
      ∀ u : X → ℝ, (∀ x ∈ W, 0 ≤ u x) →
        (∀ x ∈ subgraphInterior b W, 0 ≤ weightedFormalLaplacian b m u x) →
        (∀ x ∈ subgraphBoundary b W, u x = 0) →
        Summable (fun x : W ↦ u x * m x) → ∀ x ∈ W, u x = 0 :=
  Iff.rfl

/-- Equivalent formulation of `IsDirichletL1Liouville` using `|u x| * m x` on $W$. -/
theorem isDirichletL1Liouville_iff_abs (b : X → X → ℝ) (m : X → ℝ) (W : Set X) :
    IsDirichletL1Liouville b m W ↔
      ∀ u : X → ℝ, (∀ x ∈ W, 0 ≤ u x) →
        (∀ x ∈ subgraphInterior b W, 0 ≤ weightedFormalLaplacian b m u x) →
        (∀ x ∈ subgraphBoundary b W, u x = 0) →
        Summable (fun x : W ↦ |u x| * m x) → ∀ x ∈ W, u x = 0 := by
  constructor
  · intro h u hu hΔ hbd hsum
    refine h u hu hΔ hbd (hsum.congr fun x ↦ ?_)
    rw [abs_of_nonneg (hu x x.2)]
  · intro h u hu hΔ hbd hsum
    refine h u hu hΔ hbd (hsum.congr fun x ↦ ?_)
    rw [abs_of_nonneg (hu x x.2)]

/-- Equivalent formulation of `IsDirichletL1Liouville` for functions extended by $0$ outside $W$:
since $\Delta u$ on $\mathrm{int}\, W$ only depends on $u|_W$, requiring $u = 0$ on $W^c$ and
global summability yields an equivalent condition. -/
theorem isDirichletL1Liouville_iff_zero_outside {b : X → X → ℝ} (hb : IsGraphWeight b)
    (m : X → ℝ) (W : Set X) :
    IsDirichletL1Liouville b m W ↔
      ∀ u : X → ℝ, (∀ x, 0 ≤ u x) → (∀ x ∉ W, u x = 0) →
        (∀ x ∈ subgraphInterior b W, 0 ≤ weightedFormalLaplacian b m u x) →
        (∀ x ∈ subgraphBoundary b W, u x = 0) →
        Summable (fun x ↦ u x * m x) → ∀ x, u x = 0 := by
  classical
  constructor
  · intro hD u hu hout hΔ hbd hsum x
    by_cases hx : x ∈ W
    · exact hD u (fun y _ ↦ hu y) hΔ hbd (hsum.subtype (· ∈ W)) x hx
    · exact hout x hx
  · intro hZ u hu hΔ hbd hsum x hx
    let v : X → ℝ := fun y ↦ if y ∈ W then u y else 0
    have hv_eq : ∀ y ∈ W, v y = u y := fun y hy ↦ by simp [v, hy]
    have hv_nonneg : ∀ y, 0 ≤ v y := fun y ↦ by
      by_cases hy : y ∈ W
      · simp [v, hy, hu y hy]
      · simp [v, hy]
    have hv_out : ∀ y ∉ W, v y = 0 := fun y hy ↦ by simp [v, hy]
    have hv_lap : ∀ y ∈ subgraphInterior b W, 0 ≤ weightedFormalLaplacian b m v y := by
      intro y hy
      rw [laplacian_eq_of_mem_subgraphInterior hb hy hv_eq]
      exact hΔ y hy
    have hv_bd : ∀ y ∈ subgraphBoundary b W, v y = 0 := by
      intro y hy
      rw [hv_eq y (subgraphBoundary_subset b W hy)]
      exact hbd y hy
    have hv_sum : Summable (fun y ↦ v y * m y) := by
      have hind : Summable (W.indicator (fun y ↦ u y * m y)) :=
        (summable_subtype_iff_indicator (s := W) (f := fun y ↦ u y * m y)).mp hsum
      refine hind.congr fun y ↦ ?_
      by_cases hy : y ∈ W <;> simp [v, hy, Set.indicator]
    have hv0 := hZ v hv_nonneg hv_out hv_lap hv_bd hv_sum x
    simpa [v, hx] using hv0

end L1Liouville

end Papers.arxiv_2305_01300
