module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa, Yuuho Tanaka, "Convex
   subgraphs and spanning trees of the square cycles", arXiv:2302.09283 (v1),
   https://arxiv.org/abs/2302.09283. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09283.SquareCycle
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Triangle Convexity, Escape Routes, and Strip Graphs with Tails

This module formalizes triangle convexity on $C_n^2$, escape routes $ES(n, k, j)$, strip graphs
with tails $S_{n, k, j}$, the window circulant subgraph $(\mathbb{Z}_n, \mathcal{W}(n))$, and
trivial convex subgraphs from Section 2 of Akihiro Munemasa and Yuuho Tanaka, *Convex subgraphs and
spanning trees of the square cycles* (`arXiv:2302.09283v1`).

## Main declarations

- `Papers.arxiv_2302_09283.IsConvexAtTriangle`, `Papers.arxiv_2302_09283.IsTriangleConvex`,
  `Papers.arxiv_2302_09283.IsTriangleConvex.inf`: convexity with respect to $T_i$, global
  triangle convexity, two-edge completion rules, intersection closure, and translation invariance.
- `Papers.arxiv_2302_09283.escapeRoute`, `Papers.arxiv_2302_09283.stripGraphWithTails`,
  `Papers.arxiv_2302_09283.stripGraphWithTailsTranslateIso`: escape routes $ES(n, k, j)$, strip
  graphs with tails $S_{n, k, j}$, and cyclic translation isomorphisms.
- `Papers.arxiv_2302_09283.windowCycleGraph`,
  `Papers.arxiv_2302_09283.IsTrivialConvexSubgraph`: the window circulant graph, trivial
  connected spanning subgraphs, nontriviality of $S_{n, k, j}$, and triangle convexity of $C_n^2$
  and `windowCycleGraph n`.

## Source correspondence

- `arXiv:2302.09283v1`, Section 2 (`\label{sec:2}`, Preliminaries, lines 179–242):
  - Triangle convexity (lines 179–182): `IsConvexAtTriangle`, `IsTriangleConvex`.
  - Escape route $ES(n, k, j)$, strip graph with tails $S_{n, k, j}$, and trivial convex
    subgraphs (lines 223–242): `escapeRoute`, `stripGraphWithTails`, `windowCycleGraph`,
    `IsTrivialConvexSubgraph`, `not_isTrivialConvexSubgraph_stripGraphWithTails`,
    `isTriangleConvex_squareCycleGraph`, `isTriangleConvex_windowCycleGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### Private helpers -/

private lemma natCast_zmod_ne_zero' {n k : ℕ} (hk₀ : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero] at hval
  omega

private lemma ncard_le_one_of_subset_singleton {α : Type*} {s : Set α} {x : α} (h : s ⊆ {x}) :
    s.ncard ≤ 1 :=
  (Set.ncard_le_ncard h (Set.finite_singleton x)).trans_eq (Set.ncard_singleton x)

private lemma comap_squareCycleTranslateIso_cancel (n : ℕ) (G : SimpleGraph (ZMod n)) (d : ℤ) :
    (G.comap (squareCycleTranslateIso n d)).comap (squareCycleTranslateIso n (-d)) = G := by
  ext u v; simp

private lemma mem_edgeSet_comap_iff {V W : Type*} {G : SimpleGraph W} {f : V → W} {e : Sym2 V} :
    e ∈ (G.comap f).edgeSet ↔ Sym2.map f e ∈ G.edgeSet := by
  induction e with | h u v => rfl

/-! ### Triangle convexity -/

/-- A graph $G$ on `ZMod n` is convex with respect to the triangle $T_i$ if $|T_i \cap E(G)| \le 1$
or $T_i \subseteq E(G)$. -/
def IsConvexAtTriangle (n : ℕ) (G : SimpleGraph (ZMod n)) (i : ℤ) : Prop :=
  ((squareCycleTriangle n i : Set (Sym2 (ZMod n))) ∩ G.edgeSet).ncard ≤ 1 ∨
    (squareCycleTriangle n i : Set (Sym2 (ZMod n))) ⊆ G.edgeSet

/-- Definitional unfolding of `IsConvexAtTriangle`. -/
theorem isConvexAtTriangle_def (n : ℕ) (G : SimpleGraph (ZMod n)) (i : ℤ) :
    IsConvexAtTriangle n G i ↔
      ((squareCycleTriangle n i : Set (Sym2 (ZMod n))) ∩ G.edgeSet).ncard ≤ 1 ∨
        (squareCycleTriangle n i : Set (Sym2 (ZMod n))) ⊆ G.edgeSet := by
  exact Iff.rfl

/-- A graph $G$ on `ZMod n` is triangle-convex if it is convex with respect to $T_i$ for every
$i \in \mathbb{Z}$. -/
def IsTriangleConvex (n : ℕ) (G : SimpleGraph (ZMod n)) : Prop := ∀ i : ℤ, IsConvexAtTriangle n G i

/-- Definitional unfolding of `IsTriangleConvex`. -/
theorem isTriangleConvex_def (n : ℕ) (G : SimpleGraph (ZMod n)) :
    IsTriangleConvex n G ↔ ∀ i : ℤ, IsConvexAtTriangle n G i := by exact Iff.rfl

/-- `IsConvexAtTriangle n G i` depends only on the residue class `(i : ZMod n)`. -/
theorem isConvexAtTriangle_congr {n : ℕ} {G : SimpleGraph (ZMod n)} {i j : ℤ}
    (h : (i : ZMod n) = (j : ZMod n)) :
    IsConvexAtTriangle n G i ↔ IsConvexAtTriangle n G j := by
  simp only [isConvexAtTriangle_def, squareCycleTriangle_congr h]

@[simp, grind =]
theorem isConvexAtTriangle_add_natCast (n : ℕ) (G : SimpleGraph (ZMod n)) (i : ℤ) :
    IsConvexAtTriangle n G (i + n) ↔ IsConvexAtTriangle n G i :=
  isConvexAtTriangle_congr (by simp)

/-- For $n \ge 5$, triangle convexity over all $i \in \mathbb{Z}$ is equivalent to convexity at
$T_i$ for $0 \le i \le n - 1$. -/
theorem isTriangleConvex_iff_forall_Icc {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (ZMod n)} :
    IsTriangleConvex n G ↔
      ∀ i ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1), IsConvexAtTriangle n G i := by
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  have hn₀ : (0 : ℤ) < n := by omega
  have hmem : i % (n : ℤ) ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1) := by
    rw [Finset.mem_Icc]
    have := Int.emod_nonneg i hn₀.ne'
    have := Int.emod_lt_of_pos i hn₀
    omega
  exact (isConvexAtTriangle_congr (j := i % (n : ℤ)) (by simp)).mpr (h (i % (n : ℤ)) hmem)

/-- If a graph $G$ is convex at $T_i$ and contains two distinct edges of $T_i$, then $G$ contains
all of $T_i$. -/
theorem IsConvexAtTriangle.subset_edgeSet_of_mem_of_mem {n : ℕ} {G : SimpleGraph (ZMod n)} {i : ℤ}
    {e₁ e₂ : Sym2 (ZMod n)} (hG : IsConvexAtTriangle n G i)
    (he₁ : e₁ ∈ squareCycleTriangle n i) (he₂ : e₂ ∈ squareCycleTriangle n i)
    (hne : e₁ ≠ e₂) (h₁ : e₁ ∈ G.edgeSet) (h₂ : e₂ ∈ G.edgeSet) :
    (squareCycleTriangle n i : Set (Sym2 (ZMod n))) ⊆ G.edgeSet := by
  rcases hG with hle | hsub
  · exfalso
    have hfin : ((squareCycleTriangle n i : Set (Sym2 (ZMod n))) ∩ G.edgeSet).Finite :=
      (squareCycleTriangle n i).finite_toSet.inter_of_left _
    have hpair : ({e₁, e₂} : Set (Sym2 (ZMod n))) ⊆
        (squareCycleTriangle n i : Set (Sym2 (ZMod n))) ∩ G.edgeSet := by
      rintro e (rfl | rfl)
      · exact ⟨he₁, h₁⟩
      · exact ⟨he₂, h₂⟩
    have hcard : 2 ≤ ((squareCycleTriangle n i : Set (Sym2 (ZMod n))) ∩ G.edgeSet).ncard := by
      rw [← Set.ncard_pair hne]
      exact Set.ncard_le_ncard hpair hfin
    omega
  · exact hsub

/-- For $n \ge 5$, if $G$ is convex at $T_i$ and contains both $e_i$ and $e_{i+1}$, then $G$
contains $f_i$. -/
theorem IsConvexAtTriangle.windowEdge_mem_of_frameEdge_mem {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} {i : ℤ} (hG : IsConvexAtTriangle n G i)
    (he₀ : frameEdge n i ∈ G.edgeSet) (he₁ : frameEdge n (i + 1) ∈ G.edgeSet) :
    windowEdge n i ∈ G.edgeSet := by
  have h1 : (1 : ZMod n) ≠ 0 := by simpa using natCast_zmod_ne_zero' (k := 1) (by omega) (by omega)
  have hne : frameEdge n i ≠ frameEdge n (i + 1) := by
    rw [ne_eq, frameEdge_eq_frameEdge_iff hn, Int.cast_add, Int.cast_one]
    exact fun h ↦ h1 (by linear_combination -h)
  exact hG.subset_edgeSet_of_mem_of_mem
    (by simp [squareCycleTriangle_def]) (by simp [squareCycleTriangle_def]) hne he₀ he₁
    (by simp [squareCycleTriangle_def])

/-- For $n \ge 5$, if $G$ is convex at $T_i$ and contains both $e_i$ and $f_i$, then $G$ contains
$e_{i+1}$. -/
theorem IsConvexAtTriangle.frameEdge_add_one_mem_of_frameEdge_mem_of_windowEdge_mem {n : ℕ}
    (hn : 5 ≤ n) {G : SimpleGraph (ZMod n)} {i : ℤ} (hG : IsConvexAtTriangle n G i)
    (he₀ : frameEdge n i ∈ G.edgeSet) (hf : windowEdge n i ∈ G.edgeSet) :
    frameEdge n (i + 1) ∈ G.edgeSet :=
  hG.subset_edgeSet_of_mem_of_mem
    (by simp [squareCycleTriangle_def]) (by simp [squareCycleTriangle_def])
    (frameEdge_ne_windowEdge hn i i) he₀ hf (by simp [squareCycleTriangle_def])

/-- For $n \ge 5$, if $G$ is convex at $T_i$ and contains both $e_{i+1}$ and $f_i$, then $G$
contains $e_i$. -/
theorem IsConvexAtTriangle.frameEdge_mem_of_frameEdge_add_one_mem_of_windowEdge_mem {n : ℕ}
    (hn : 5 ≤ n) {G : SimpleGraph (ZMod n)} {i : ℤ} (hG : IsConvexAtTriangle n G i)
    (he₁ : frameEdge n (i + 1) ∈ G.edgeSet) (hf : windowEdge n i ∈ G.edgeSet) :
    frameEdge n i ∈ G.edgeSet :=
  hG.subset_edgeSet_of_mem_of_mem
    (by simp [squareCycleTriangle_def]) (by simp [squareCycleTriangle_def])
    (frameEdge_ne_windowEdge hn (i + 1) i) he₁ hf (by simp [squareCycleTriangle_def])

/-- For $n \ge 5$, if $G$ is triangle-convex and contains both $e_i$ and $e_{i+1}$, then $G$
contains $f_i$. -/
theorem IsTriangleConvex.windowEdge_mem_of_frameEdge_mem {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG : IsTriangleConvex n G) {i : ℤ}
    (he₀ : frameEdge n i ∈ G.edgeSet) (he₁ : frameEdge n (i + 1) ∈ G.edgeSet) :
    windowEdge n i ∈ G.edgeSet :=
  (hG i).windowEdge_mem_of_frameEdge_mem hn he₀ he₁

/-- For $n \ge 5$, if $G$ is triangle-convex and contains both $e_i$ and $f_i$, then $G$ contains
$e_{i+1}$. -/
theorem IsTriangleConvex.frameEdge_add_one_mem_of_frameEdge_mem_of_windowEdge_mem {n : ℕ}
    (hn : 5 ≤ n) {G : SimpleGraph (ZMod n)} (hG : IsTriangleConvex n G) {i : ℤ}
    (he₀ : frameEdge n i ∈ G.edgeSet) (hf : windowEdge n i ∈ G.edgeSet) :
    frameEdge n (i + 1) ∈ G.edgeSet :=
  (hG i).frameEdge_add_one_mem_of_frameEdge_mem_of_windowEdge_mem hn he₀ hf

/-- For $n \ge 5$, if $G$ is triangle-convex and contains both $e_{i+1}$ and $f_i$, then $G$
contains $e_i$. -/
theorem IsTriangleConvex.frameEdge_mem_of_frameEdge_add_one_mem_of_windowEdge_mem {n : ℕ}
    (hn : 5 ≤ n) {G : SimpleGraph (ZMod n)} (hG : IsTriangleConvex n G) {i : ℤ}
    (he₁ : frameEdge n (i + 1) ∈ G.edgeSet) (hf : windowEdge n i ∈ G.edgeSet) :
    frameEdge n i ∈ G.edgeSet :=
  (hG i).frameEdge_mem_of_frameEdge_add_one_mem_of_windowEdge_mem hn he₁ hf

/-- Convexity at triangle $T_i$ is closed under graph intersection `⊓`. -/
theorem IsConvexAtTriangle.inf {n : ℕ} {G₁ G₂ : SimpleGraph (ZMod n)} {i : ℤ}
    (h₁ : IsConvexAtTriangle n G₁ i) (h₂ : IsConvexAtTriangle n G₂ i) :
    IsConvexAtTriangle n (G₁ ⊓ G₂) i := by
  rw [isConvexAtTriangle_def, edgeSet_inf]
  rcases h₁ with h₁ | h₁
  · left
    refine (Set.ncard_le_ncard ?_ ((squareCycleTriangle n i).finite_toSet.inter_of_left _)).trans h₁
    exact fun _ ⟨heT, he₁, _⟩ ↦ ⟨heT, he₁⟩
  · rcases h₂ with h₂ | h₂
    · left
      refine (Set.ncard_le_ncard ?_
        ((squareCycleTriangle n i).finite_toSet.inter_of_left _)).trans h₂
      exact fun _ ⟨heT, _, he₂⟩ ↦ ⟨heT, he₂⟩
    · exact Or.inr (Set.subset_inter h₁ h₂)

/-- Triangle convexity is closed under graph intersection `⊓`. -/
theorem IsTriangleConvex.inf {n : ℕ} {G₁ G₂ : SimpleGraph (ZMod n)}
    (h₁ : IsTriangleConvex n G₁) (h₂ : IsTriangleConvex n G₂) :
    IsTriangleConvex n (G₁ ⊓ G₂) := fun i ↦ (h₁ i).inf (h₂ i)

@[simp, grind =]
theorem isConvexAtTriangle_comap_squareCycleTranslateIso (n : ℕ) (G : SimpleGraph (ZMod n))
    (d i : ℤ) :
    IsConvexAtTriangle n (G.comap (squareCycleTranslateIso n d)) i ↔
      IsConvexAtTriangle n G (i + d) := by
  let f : ZMod n → ZMod n := squareCycleTranslateIso n d
  have hfinj : Function.Injective (Sym2.map f) :=
    Sym2.map.injective (squareCycleTranslateIso n d).injective
  have himg_T : Sym2.map f '' (squareCycleTriangle n i : Set (Sym2 (ZMod n))) =
      (squareCycleTriangle n (i + d) : Set (Sym2 (ZMod n))) := by
    rw [← Finset.coe_image, image_squareCycleTriangle_squareCycleTranslateIso]
  have himg_inter :
      Sym2.map f '' ((squareCycleTriangle n i : Set (Sym2 (ZMod n))) ∩
          (G.comap f).edgeSet) =
        (squareCycleTriangle n (i + d) : Set (Sym2 (ZMod n))) ∩ G.edgeSet := by
    ext e'
    simp only [Set.mem_image, Set.mem_inter_iff, mem_edgeSet_comap_iff, ← himg_T]
    exact ⟨fun ⟨e, ⟨heT, heG⟩, hmap⟩ ↦ ⟨⟨e, heT, hmap⟩, hmap ▸ heG⟩,
      fun ⟨⟨e, heT, hmap⟩, heG⟩ ↦ ⟨e, ⟨heT, hmap.symm ▸ heG⟩, hmap⟩⟩
  rw [isConvexAtTriangle_def, isConvexAtTriangle_def]
  have hncard :
      ((squareCycleTriangle n i : Set (Sym2 (ZMod n))) ∩ (G.comap f).edgeSet).ncard =
        ((squareCycleTriangle n (i + d) : Set (Sym2 (ZMod n))) ∩ G.edgeSet).ncard := by
    rw [← himg_inter, Set.ncard_image_of_injective _ hfinj]
  have hsub :
      ((squareCycleTriangle n i : Set (Sym2 (ZMod n))) ⊆ (G.comap f).edgeSet) ↔
        (squareCycleTriangle n (i + d) : Set (Sym2 (ZMod n))) ⊆ G.edgeSet := by
    rw [← himg_T, Set.image_subset_iff]
    simp only [Set.subset_def, Set.mem_preimage, mem_edgeSet_comap_iff]
  rw [hncard, hsub]

@[simp, grind =]
theorem isConvexAtTriangle_map_squareCycleTranslateIso (n : ℕ) (G : SimpleGraph (ZMod n))
    (d i : ℤ) :
    IsConvexAtTriangle n (G.map (squareCycleTranslateIso n d)) i ↔
      IsConvexAtTriangle n G (i - d) := by
  rw [map_squareCycleTranslateIso_eq_comap, isConvexAtTriangle_comap_squareCycleTranslateIso,
    sub_eq_add_neg]

@[simp, grind =]
theorem isTriangleConvex_comap_squareCycleTranslateIso (n : ℕ) (G : SimpleGraph (ZMod n))
    (d : ℤ) :
    IsTriangleConvex n (G.comap (squareCycleTranslateIso n d)) ↔ IsTriangleConvex n G := by
  simp only [isTriangleConvex_def, isConvexAtTriangle_comap_squareCycleTranslateIso]
  exact ⟨fun h i ↦ by simpa only [sub_add_cancel] using h (i - d), fun h i ↦ h (i + d)⟩

@[simp, grind =]
theorem isTriangleConvex_map_squareCycleTranslateIso (n : ℕ) (G : SimpleGraph (ZMod n))
    (d : ℤ) :
    IsTriangleConvex n (G.map (squareCycleTranslateIso n d)) ↔ IsTriangleConvex n G := by
  rw [map_squareCycleTranslateIso_eq_comap, isTriangleConvex_comap_squareCycleTranslateIso]

/-! ### Escape routes, strip graphs with tails, and trivial convex subgraphs -/

/-- For $n \ge 1$, the rational ceiling $\lceil (n - 2) / 2 \rceil$ equals the integer division
$(n - 1) / 2$. -/
theorem ceil_sub_two_div_two_eq {n : ℕ} (hn : 1 ≤ n) :
    ⌈((n : ℚ) - 2) / 2⌉ = (((n - 1) / 2 : ℕ) : ℤ) := by
  set m : ℕ := (n - 1) / 2
  have hq₁ : (2 : ℚ) * m + 1 ≤ n := by exact_mod_cast (show 2 * m + 1 ≤ n by omega)
  have hq₂ : (n : ℚ) ≤ 2 * m + 2 := by exact_mod_cast (show n ≤ 2 * m + 2 by omega)
  rw [Int.ceil_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩

/-- For $n \ge 2$, the rational floor $\lfloor (n - 2) / 2 \rfloor$ equals the integer division
$(n - 2) / 2$. -/
theorem floor_sub_two_div_two_eq {n : ℕ} (hn : 2 ≤ n) :
    ⌊((n : ℚ) - 2) / 2⌋ = (((n - 2) / 2 : ℕ) : ℤ) := by
  set m : ℕ := (n - 2) / 2
  have hq₁ : (2 : ℚ) * m + 2 ≤ n := by exact_mod_cast (show 2 * m + 2 ≤ n by omega)
  have hq₂ : (n : ℚ) ≤ 2 * m + 3 := by exact_mod_cast (show n ≤ 2 * m + 3 by omega)
  rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩

/-- The escape route $ES(n, k, j) = \{f_j, f_{j+2k+1}\} \cup \{e_{j+1}, \dots, e_{j+2k+1}\}$. -/
def escapeRoute (n : ℕ) (k j : ℤ) : Finset (Sym2 (ZMod n)) :=
  {windowEdge n j, windowEdge n (j + 2 * k + 1)} ∪
    (Finset.Icc (j + 1) (j + 2 * k + 1)).image (frameEdge n)

/-- Definitional unfolding of `escapeRoute`. -/
theorem escapeRoute_def (n : ℕ) (k j : ℤ) :
    escapeRoute n k j =
      {windowEdge n j, windowEdge n (j + 2 * k + 1)} ∪
        (Finset.Icc (j + 1) (j + 2 * k + 1)).image (frameEdge n) := by rfl

/-- The strip graph with tails $S_{n, k, j}$, obtained by deleting the escape route $ES(n, k, j)$
from `squareCycleGraph n`. -/
def stripGraphWithTails (n : ℕ) (k j : ℤ) : SimpleGraph (ZMod n) :=
  (squareCycleGraph n).deleteEdges (escapeRoute n k j : Set (Sym2 (ZMod n)))

/-- Definitional unfolding of `stripGraphWithTails`. -/
theorem stripGraphWithTails_def (n : ℕ) (k j : ℤ) :
    stripGraphWithTails n k j =
      (squareCycleGraph n).deleteEdges (escapeRoute n k j : Set (Sym2 (ZMod n))) := by rfl

/-- Adjacency characterization in `stripGraphWithTails`. -/
@[simp, grind =]
theorem stripGraphWithTails_adj (n : ℕ) (k j : ℤ) (u v : ZMod n) :
    (stripGraphWithTails n k j).Adj u v ↔
      (squareCycleGraph n).Adj u v ∧
        s(u, v) ∉ (escapeRoute n k j : Set (Sym2 (ZMod n))) := by
  rw [stripGraphWithTails_def, deleteEdges_adj]

/-- Adjacency in `stripGraphWithTails n k j` is decidable for every `n : ℕ`. -/
scoped instance instDecidableRelStripGraphWithTailsAdj (n : ℕ) (k j : ℤ) :
    DecidableRel (stripGraphWithTails n k j).Adj :=
  fun u v ↦ decidable_of_iff
    ((squareCycleGraph n).Adj u v ∧ s(u, v) ∉ (escapeRoute n k j : Set (Sym2 (ZMod n))))
    (stripGraphWithTails_adj n k j u v).symm

/-- The window circulant graph on `ZMod n` with jump `{2}`, whose edge set for $n \ge 5$ is
$\mathcal{W}(n)$. -/
def windowCycleGraph (n : ℕ) : SimpleGraph (ZMod n) := circulantGraph ({2} : Set (ZMod n))

/-- Definitional unfolding of `windowCycleGraph`. -/
theorem windowCycleGraph_def (n : ℕ) :
    windowCycleGraph n = circulantGraph ({2} : Set (ZMod n)) := by rfl

@[simp, grind =]
theorem windowCycleGraph_adj {n : ℕ} {u v : ZMod n} :
    (windowCycleGraph n).Adj u v ↔ u ≠ v ∧ (u - v = 2 ∨ v - u = 2) := by
  simp [windowCycleGraph_def, circulantGraph_adj]

/-- Adjacency in `windowCycleGraph n` is decidable for every `n : ℕ`. -/
scoped instance instDecidableRelWindowCycleGraphAdj (n : ℕ) :
    DecidableRel (windowCycleGraph n).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (u - v = 2 ∨ v - u = 2)) windowCycleGraph_adj.symm

/-- `windowCycleGraph n` is a spanning subgraph of `squareCycleGraph n`. -/
theorem windowCycleGraph_le_squareCycleGraph (n : ℕ) :
    windowCycleGraph n ≤ squareCycleGraph n := by
  intro u v h; rw [windowCycleGraph_adj] at h; rw [squareCycleGraph_adj]; tauto

/-- A graph $G$ on `ZMod n` is a trivial connected spanning convex subgraph of $C_n^2$ if
$G = C_n^2$ or ($n$ is odd and $G$ is the window circulant graph). -/
def IsTrivialConvexSubgraph (n : ℕ) (G : SimpleGraph (ZMod n)) : Prop :=
  G = squareCycleGraph n ∨ (Odd n ∧ G = windowCycleGraph n)

/-- Definitional unfolding of `IsTrivialConvexSubgraph`. -/
theorem isTrivialConvexSubgraph_def (n : ℕ) (G : SimpleGraph (ZMod n)) :
    IsTrivialConvexSubgraph n G ↔ G = squareCycleGraph n ∨ (Odd n ∧ G = windowCycleGraph n) := by
  exact Iff.rfl

/-- `escapeRoute n k j` depends on `j` only through its residue class in `ZMod n`. -/
theorem escapeRoute_congr {n : ℕ} (k : ℤ) {j₁ j₂ : ℤ} (h : (j₁ : ZMod n) = (j₂ : ZMod n)) :
    escapeRoute n k j₁ = escapeRoute n k j₂ := by
  have hj' : ((j₁ + 2 * k + 1 : ℤ) : ZMod n) = ((j₂ + 2 * k + 1 : ℤ) : ZMod n) := by
    push_cast; rw [h]
  have himg : (Finset.Icc (j₁ + 1) (j₁ + 2 * k + 1)).image (frameEdge n) =
      (Finset.Icc (j₂ + 1) (j₂ + 2 * k + 1)).image (frameEdge n) := by
    ext e; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨i, hi, he⟩ ↦ ⟨i + (j₂ - j₁), ⟨by omega, by omega⟩,
        (frameEdge_congr (by push_cast; rw [h]; ring)).trans he⟩,
      fun ⟨i, hi, he⟩ ↦ ⟨i + (j₁ - j₂), ⟨by omega, by omega⟩,
        (frameEdge_congr (by push_cast; rw [h]; ring)).trans he⟩⟩
  rw [escapeRoute_def, escapeRoute_def, windowEdge_congr h, windowEdge_congr hj', himg]

@[simp, grind =]
theorem escapeRoute_add_natCast (n : ℕ) (k j : ℤ) :
    escapeRoute n k (j + n) = escapeRoute n k j := escapeRoute_congr k (by simp)

/-- `stripGraphWithTails n k j` depends on `j` only through its residue class in `ZMod n`. -/
theorem stripGraphWithTails_congr {n : ℕ} (k : ℤ) {j₁ j₂ : ℤ}
    (h : (j₁ : ZMod n) = (j₂ : ZMod n)) :
    stripGraphWithTails n k j₁ = stripGraphWithTails n k j₂ := by
  rw [stripGraphWithTails_def, stripGraphWithTails_def, escapeRoute_congr k h]

@[simp, grind =]
theorem stripGraphWithTails_add_natCast (n : ℕ) (k j : ℤ) :
    stripGraphWithTails n k (j + n) = stripGraphWithTails n k j :=
  stripGraphWithTails_congr k (by simp)

@[simp, grind =]
theorem image_escapeRoute_squareCycleTranslateIso (n : ℕ) (k j d : ℤ) :
    (escapeRoute n k j).image (Sym2.map (squareCycleTranslateIso n d)) =
      escapeRoute n k (j + d) := by
  simp only [escapeRoute_def, Finset.image_union, Finset.image_insert, Finset.image_singleton,
    Finset.image_image, map_windowEdge_squareCycleTranslateIso]
  rw [show j + 2 * k + 1 + d = j + d + 2 * k + 1 by ring]
  congr 1
  ext e
  simp only [Finset.mem_image, Finset.mem_Icc, Function.comp_apply,
    map_frameEdge_squareCycleTranslateIso]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + d, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i - d, ⟨by omega, by omega⟩, by rw [sub_add_cancel]⟩

@[simp, grind =]
theorem image_escapeRoute_squareCycleTranslateIso_symm (n : ℕ) (k j d : ℤ) :
    (escapeRoute n k j).image (Sym2.map (squareCycleTranslateIso n d).symm) =
      escapeRoute n k (j - d) := by
  rw [squareCycleTranslateIso_symm, image_escapeRoute_squareCycleTranslateIso, sub_eq_add_neg]

@[simp, grind =]
theorem comap_squareCycleTranslateIso_stripGraphWithTails (n : ℕ) (k j d : ℤ) :
    (stripGraphWithTails n k j).comap (squareCycleTranslateIso n d) =
      stripGraphWithTails n k (j - d) := by
  ext u v
  simp only [comap_adj, stripGraphWithTails_def, deleteEdges_adj, Finset.mem_coe]
  have hadj : (squareCycleGraph n).Adj (squareCycleTranslateIso n d u)
      (squareCycleTranslateIso n d v) ↔ (squareCycleGraph n).Adj u v :=
    (squareCycleTranslateIso n d).map_adj_iff
  have hj : escapeRoute n k j =
      (escapeRoute n k (j - d)).image (Sym2.map (squareCycleTranslateIso n d)) := by
    rw [image_escapeRoute_squareCycleTranslateIso, sub_add_cancel]
  have hmem : s(squareCycleTranslateIso n d u, squareCycleTranslateIso n d v) ∈
      escapeRoute n k j ↔ s(u, v) ∈ escapeRoute n k (j - d) := by
    rw [hj, Finset.mem_image]
    have hinj := Sym2.map.injective (squareCycleTranslateIso n d).injective
    exact ⟨fun ⟨e, he, hmap⟩ ↦ hinj (hmap.trans (Sym2.map_mk _ u v).symm) ▸ he,
      fun he ↦ ⟨s(u, v), he, Sym2.map_mk _ u v⟩⟩
  rw [hadj, hmem]

@[simp, grind =]
theorem map_squareCycleTranslateIso_stripGraphWithTails (n : ℕ) (k j d : ℤ) :
    (stripGraphWithTails n k j).map (squareCycleTranslateIso n d) =
      stripGraphWithTails n k (j + d) := by
  rw [map_squareCycleTranslateIso_eq_comap, comap_squareCycleTranslateIso_stripGraphWithTails,
    sub_neg_eq_add]

/-- Cyclic translation by `d` induces a graph isomorphism from `stripGraphWithTails n k j` to
`stripGraphWithTails n k (j + d)`. -/
def stripGraphWithTailsTranslateIso (n : ℕ) (k j d : ℤ) :
    stripGraphWithTails n k j ≃g stripGraphWithTails n k (j + d) where
  toFun := squareCycleTranslateIso n d
  invFun := (squareCycleTranslateIso n d).symm
  left_inv := (squareCycleTranslateIso n d).left_inv
  right_inv := (squareCycleTranslateIso n d).right_inv
  map_rel_iff' := by
    intro u v
    change ((stripGraphWithTails n k (j + d)).comap (squareCycleTranslateIso n d)).Adj u v ↔ _
    rw [comap_squareCycleTranslateIso_stripGraphWithTails, add_sub_cancel_right]

@[simp, grind =]
theorem stripGraphWithTailsTranslateIso_apply (n : ℕ) (k j d : ℤ) (x : ZMod n) :
    stripGraphWithTailsTranslateIso n k j d x = x + (d : ZMod n) := by
  change squareCycleTranslateIso n d x = x + (d : ZMod n)
  exact squareCycleTranslateIso_apply n d x

@[simp, grind =]
theorem stripGraphWithTailsTranslateIso_symm_apply (n : ℕ) (k j d : ℤ) (x : ZMod n) :
    (stripGraphWithTailsTranslateIso n k j d).symm x = x - (d : ZMod n) := by
  change (squareCycleTranslateIso n d).symm x = x - (d : ZMod n)
  exact squareCycleTranslateIso_symm_apply n d x

@[simp]
theorem comap_squareCycleTranslateIso_windowCycleGraph (n : ℕ) (d : ℤ) :
    (windowCycleGraph n).comap (squareCycleTranslateIso n d) = windowCycleGraph n := by
  ext u v; simp [windowCycleGraph_def]

@[simp]
theorem map_squareCycleTranslateIso_windowCycleGraph (n : ℕ) (d : ℤ) :
    (windowCycleGraph n).map (squareCycleTranslateIso n d) = windowCycleGraph n := by
  rw [map_squareCycleTranslateIso_eq_comap, comap_squareCycleTranslateIso_windowCycleGraph]

@[simp, grind =]
theorem isTrivialConvexSubgraph_comap_squareCycleTranslateIso (n : ℕ) (G : SimpleGraph (ZMod n))
    (d : ℤ) :
    IsTrivialConvexSubgraph n (G.comap (squareCycleTranslateIso n d)) ↔
      IsTrivialConvexSubgraph n G := by
  have hsq : G.comap (squareCycleTranslateIso n d) = squareCycleGraph n ↔
      G = squareCycleGraph n :=
    ⟨fun h ↦ by
      have hc := comap_squareCycleTranslateIso_cancel n G d
      rw [h, comap_squareCycleTranslateIso_squareCycleGraph] at hc
      exact hc.symm,
      fun h ↦ by rw [h, comap_squareCycleTranslateIso_squareCycleGraph]⟩
  have hwin : G.comap (squareCycleTranslateIso n d) = windowCycleGraph n ↔
      G = windowCycleGraph n :=
    ⟨fun h ↦ by
      have hc := comap_squareCycleTranslateIso_cancel n G d
      rw [h, comap_squareCycleTranslateIso_windowCycleGraph] at hc
      exact hc.symm,
      fun h ↦ by rw [h, comap_squareCycleTranslateIso_windowCycleGraph]⟩
  simp only [isTrivialConvexSubgraph_def]
  exact or_congr hsq (and_congr_right fun _ ↦ hwin)

@[simp, grind =]
theorem isTrivialConvexSubgraph_map_squareCycleTranslateIso (n : ℕ) (G : SimpleGraph (ZMod n))
    (d : ℤ) :
    IsTrivialConvexSubgraph n (G.map (squareCycleTranslateIso n d)) ↔
      IsTrivialConvexSubgraph n G := by
  rw [map_squareCycleTranslateIso_eq_comap, isTrivialConvexSubgraph_comap_squareCycleTranslateIso]

/-- Every strip graph with tails `stripGraphWithTails n k j` is a spanning subgraph of
`squareCycleGraph n`. -/
theorem stripGraphWithTails_le (n : ℕ) (k j : ℤ) :
    stripGraphWithTails n k j ≤ squareCycleGraph n := deleteEdges_le _

/-- The edge set of `stripGraphWithTails n k j` is `(squareCycleGraph n).edgeSet \ ES(n, k, j)`. -/
theorem edgeSet_stripGraphWithTails (n : ℕ) (k j : ℤ) :
    (stripGraphWithTails n k j).edgeSet =
      (squareCycleGraph n).edgeSet \ (escapeRoute n k j : Set (Sym2 (ZMod n))) :=
  edgeSet_deleteEdges _

/-- For $n \ge 5$, every edge in `escapeRoute n k j` lies in `(squareCycleGraph n).edgeSet`. -/
theorem escapeRoute_subset_edgeSet {n : ℕ} (hn : 5 ≤ n) (k j : ℤ) :
    (escapeRoute n k j : Set (Sym2 (ZMod n))) ⊆ (squareCycleGraph n).edgeSet := by
  intro e he
  simp only [escapeRoute_def, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton,
    Finset.coe_image, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_image] at he
  rcases he with (rfl | rfl) | ⟨i, _, rfl⟩
  · exact windowEdge_mem_edgeSet hn j
  · exact windowEdge_mem_edgeSet hn (j + 2 * k + 1)
  · exact frameEdge_mem_edgeSet hn i

/-- For $n \ge 5$, `escapeRoute n k j` is a subset of `(squareCycleGraph n).edgeFinset`. -/
theorem escapeRoute_subset_edgeFinset {n : ℕ} [NeZero n] (hn : 5 ≤ n) (k j : ℤ) :
    escapeRoute n k j ⊆ (squareCycleGraph n).edgeFinset := by
  rw [← Finset.coe_subset, coe_edgeFinset]; exact escapeRoute_subset_edgeSet hn k j

/-- For $n \ge 5$, the edge set of `windowCycleGraph n` is `windowFinset n`. -/
theorem edgeSet_windowCycleGraph {n : ℕ} (hn : 5 ≤ n) :
    (windowCycleGraph n).edgeSet = (windowFinset n : Set (Sym2 (ZMod n))) := by
  have h2 : (2 : ZMod n) ≠ 0 := by simpa using natCast_zmod_ne_zero' (k := 2) (by omega) (by omega)
  have hne0 : NeZero n := ⟨by omega⟩
  ext e
  rw [Finset.mem_coe, mem_windowFinset_iff hn]
  induction e with
  | h u v =>
    rw [mem_edgeSet, windowCycleGraph_adj]
    refine ⟨fun ⟨_, hdiff⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases hdiff with h | h
      · refine ⟨(v.val : ℤ), ?_⟩
        have hv : ((v.val : ℤ) : ZMod n) = v := by simp
        rw [windowEdge_def, Int.cast_add, Int.cast_ofNat, hv,
          show v + 2 = u by linear_combination -h, Sym2.eq_swap]
      · refine ⟨(u.val : ℤ), ?_⟩
        have hu : ((u.val : ℤ) : ZMod n) = u := by simp
        rw [windowEdge_def, Int.cast_add, Int.cast_ofNat, hu,
          show u + 2 = v by linear_combination -h]
    · have hadj : s((i : ZMod n), ((i + 2 : ℤ) : ZMod n)) ∈ (windowCycleGraph n).edgeSet := by
        rw [mem_edgeSet, windowCycleGraph_adj]
        have hsub : ((i + 2 : ℤ) : ZMod n) - (i : ZMod n) = 2 := by push_cast; ring
        exact ⟨fun heq ↦ h2 (by rw [← hsub, heq, sub_self]), Or.inr hsub⟩
      rw [← windowCycleGraph_adj, ← mem_edgeSet, ← hi, windowEdge_def]
      exact hadj

/-- For $n \ge 5$, the edge finset of `windowCycleGraph n` equals $\mathcal{W}(n)$. -/
theorem edgeFinset_windowCycleGraph {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (windowCycleGraph n).edgeFinset = windowFinset n := by
  rw [← Finset.coe_inj]; push_cast; exact edgeSet_windowCycleGraph hn

/-- For $n \ge 5$, no strip graph with tails $S_{n, k, j}$ is a trivial convex subgraph of
$C_n^2$. -/
theorem not_isTrivialConvexSubgraph_stripGraphWithTails {n : ℕ} (hn : 5 ≤ n) (k j : ℤ) :
    ¬IsTrivialConvexSubgraph n (stripGraphWithTails n k j) := by
  have hnotmem : windowEdge n j ∉ (stripGraphWithTails n k j).edgeSet := by
    rw [edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe]
    exact fun h ↦ h.2 (by simp [escapeRoute_def])
  rw [isTrivialConvexSubgraph_def]
  rintro (hsq | ⟨_, hwin⟩)
  · exact hnotmem (hsq ▸ windowEdge_mem_edgeSet hn j)
  · rw [hwin, edgeSet_windowCycleGraph hn, Finset.mem_coe, mem_windowFinset_iff hn] at hnotmem
    exact hnotmem ⟨j, rfl⟩

private lemma triangle_subset_edgeSet_of_ne_zero {n : ℕ} (h1 : (1 : ZMod n) ≠ 0)
    (h2 : (2 : ZMod n) ≠ 0) (i : ℤ) :
    (squareCycleTriangle n i : Set (Sym2 (ZMod n))) ⊆ (squareCycleGraph n).edgeSet := by
  have hfe : ∀ r : ℤ, frameEdge n r ∈ (squareCycleGraph n).edgeSet := fun r ↦ by
    rw [frameEdge_def, mem_edgeSet, squareCycleGraph_adj]
    have hsub : ((r + 1 : ℤ) : ZMod n) - (r : ZMod n) = 1 := by push_cast; ring
    exact ⟨fun he ↦ h1 (by rw [← hsub, he, sub_self]), Or.inr (Or.inr (Or.inl hsub))⟩
  have hwe : windowEdge n i ∈ (squareCycleGraph n).edgeSet := by
    rw [windowEdge_def, mem_edgeSet, squareCycleGraph_adj]
    have hsub : ((i + 2 : ℤ) : ZMod n) - (i : ZMod n) = 2 := by push_cast; ring
    exact ⟨fun he ↦ h2 (by rw [← hsub, he, sub_self]), Or.inr (Or.inr (Or.inr hsub))⟩
  intro e he
  simp only [Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
    Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact hfe i
  · exact hfe (i + 1)
  · exact hwe

/-- The square cycle `squareCycleGraph n` is triangle-convex for every `n : ℕ`. -/
theorem isTriangleConvex_squareCycleGraph (n : ℕ) : IsTriangleConvex n (squareCycleGraph n) := by
  intro i; rw [isConvexAtTriangle_def]
  match n with
  | 0 => exact Or.inr (triangle_subset_edgeSet_of_ne_zero (by decide) (by decide) i)
  | 1 =>
    refine Or.inl (ncard_le_one_of_subset_singleton (x := s(0, 0)) ?_)
    rintro e ⟨_, heG⟩
    induction e with
    | h u v => rw [mem_edgeSet] at heG; exact False.elim (heG.ne (Subsingleton.elim u v))
  | 2 =>
    refine Or.inl (ncard_le_one_of_subset_singleton (x := frameEdge 2 i) fun e ⟨heT, heG⟩ ↦ ?_)
    have h20 : (2 : ZMod 2) = 0 := rfl
    simp only [Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
      Finset.mem_singleton] at heT
    rcases heT with rfl | rfl | rfl
    · rfl
    · simp only [frameEdge_def]; rw [Sym2.eq_swap]; congr 1
      calc
        ((i + 1 + 1 : ℤ) : ZMod 2) = (i : ZMod 2) + (2 : ZMod 2) := by push_cast; ring
        _ = (i : ZMod 2) := by rw [h20, add_zero]
    · exfalso
      have hdiag : ((i + 2 : ℤ) : ZMod 2) = (i : ZMod 2) := by
        calc
          ((i + 2 : ℤ) : ZMod 2) = (i : ZMod 2) + (2 : ZMod 2) := by push_cast; ring
          _ = (i : ZMod 2) := by rw [h20, add_zero]
      rw [windowEdge_def, hdiag, mem_edgeSet] at heG; exact heG.ne rfl
  | m + 3 =>
    exact Or.inr (triangle_subset_edgeSet_of_ne_zero
      (by simpa using natCast_zmod_ne_zero' (k := 1) (by omega) (by omega))
      (by simpa using natCast_zmod_ne_zero' (k := 2) (by omega) (by omega)) i)

/-- For $n \ge 5$, the window circulant graph `windowCycleGraph n` is triangle-convex. -/
theorem isTriangleConvex_windowCycleGraph {n : ℕ} (hn : 5 ≤ n) :
    IsTriangleConvex n (windowCycleGraph n) := fun i ↦ by
  rw [isConvexAtTriangle_def]
  refine Or.inl (ncard_le_one_of_subset_singleton (x := windowEdge n i) fun e ⟨heT, heG⟩ ↦ ?_)
  obtain ⟨j, hj⟩ := (mem_windowFinset_iff hn).mp
    (by rwa [← Finset.mem_coe, ← edgeSet_windowCycleGraph hn])
  simp only [Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
    Finset.mem_singleton] at heT
  rcases heT with rfl | rfl | rfl
  · exact False.elim (frameEdge_ne_windowEdge hn i j hj.symm)
  · exact False.elim (frameEdge_ne_windowEdge hn (i + 1) j hj.symm)
  · rfl

end Papers.arxiv_2302_09283

end
