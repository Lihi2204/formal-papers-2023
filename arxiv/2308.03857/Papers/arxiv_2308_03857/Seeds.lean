module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Degrees in random $m$-ary hooking networks", arXiv:2308.03857 (v1),
   https://arxiv.org/abs/2308.03857v1, DOI: https://doi.org/10.32408/compositionality-5-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03857.Defs
import Mathlib.Tactic.FinCases

/-!
# Concrete Seed Multigraphs and Tenability of $m$-ary Hooking Networks

This module constructs as genuine `HookingSeed` multigraphs all concrete seed graphs studied in
Bhutani, Kalpathy, and Mahmoud (`arXiv:2308.03857v1`, Sections 1 and 3--5), verifies their degree
spectra, self-loop contributions, and admissible-degree collisions, and characterizes tenability of
the underlying Pólya urn in terms of the seed order `τ₀`.

## Main declarations

* `Papers.arxiv_2308_03857.triangleSeed`: triangle seed `K₃` (`\label{Fig:triangle}`, Section 1.1)
  with `τ₀ = 3`, `k = 1`, `d₁ = 2`, `n₁ = 3`, and `h = 2`.
* `Papers.arxiv_2308_03857.loopedK4Seed`: `K₄` with two self-loops at vertex `2`
  (`\label{Fig:virtual}`, Sections 1.1, 5.2, and 5.4), realizing degrees `3`
  (multiplicity `3`) and `7` (multiplicity `1`) with hook degree `3`.
* `Papers.arxiv_2308_03857.pawSeed`: paw graph (`\label{Fig:degen}`, Section 5.3) with `k = 3`,
  degrees `(1, 2, 3)`, multiplicities `(1, 2, 1)`, hook degree `1`, and active/inactive degree
  collisions at degrees `2` and `3`.
* `Papers.arxiv_2308_03857.pathTwoSeed`: single-edge path `P₂` (Example 4.1) witnessing a tenable
  non-invertible unary network (`m = 1`, `τ₀ = 2`).
* `Papers.arxiv_2308_03857.duplicateDegreeSeed`: bowtie multigraph (`\label{Rem:duplicate}`,
  Section 3) with degrees `(2, 4)` and binary admissible-degree collision `2 + 1 · 2 = 4`.
* `Papers.arxiv_2308_03857.singletonSeed`: single-vertex edgeless seed (`τ₀ = 1`) witnessing
  urn depletion at `n = 1` when `m = 1`.
* `Papers.arxiv_2308_03857.HookingSeed.activeVirtualCount_pos_of_two_le_tau0`,
  `Papers.arxiv_2308_03857.HookingSeed.exists_activeCount_pos`,
  `Papers.arxiv_2308_03857.singletonSeed_step_virtualVec_eq_zero`: tenability of the hooking urn
  for all `m ≥ 1` and `τ₀ ≥ 2`, contrasted with depletion at `n = 1` when `τ₀ = 1` and `m = 1`.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.03857v1`):

* Section 1.1 (`\label{Fig:triangle}`, lines 165--458):
  `triangleSeed`, `loopedK4Seed`, `loopedK4Seed_binary_admissibleDegrees`.
* Section 2 (`\label{Sec:Polya}`, tenability, lines 750--756) and Section 3
  (`\label{Rem:duplicate}`, lines 885--903): `duplicateDegreeSeed`,
  `duplicateDegreeSeed_admissibleDegree_collision`,
  `HookingSeed.activeVirtualCount_pos_of_two_le_tau0`, `HookingSeed.exists_activeCount_pos`,
  `singletonSeed`, `singletonSeed_step_virtualVec_eq_zero`.
* Section 4 (Example 4.1, lines 1364--1371): `pathTwoSeed`, `pathTwoSeed_unary_activeVirtualCount`.
* Section 5.2 (`\label{Fig:admit}`, lines 1455--1525), Section 5.3 (`\label{Subsec:unarydegen}`,
  lines 1563--1645), and Section 5.4 (`\label{Subsec:binary}`,
  lines 1828--1858): `loopedK4Seed`, `pawSeed`, `pawSeed_admissibleDegree_collision_two`,
  `pawSeed_admissibleDegree_collision_three`.
-/

public section

open scoped BigOperators Graph

namespace Papers.arxiv_2308_03857

/-! ### Finite Multigraph Constructor and Degree Helpers -/

/-- Finite multigraph on `Fin Vn` and `Fin En` specified by an endpoint table `ends`. -/
def finEdgeGraph {Vn En : ℕ} (ends : Fin En → Fin Vn × Fin Vn) :
    Graph (Fin Vn) (Fin En) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := ends e = (x, y) ∨ ends e = (y, x)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y z w h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (Prod.mk.inj (h1.symm.trans h2)).1
    · exact Or.inr (Prod.mk.inj (h1.symm.trans h2)).1
    · exact Or.inr (Prod.mk.inj (h1.symm.trans h2)).2
    · exact Or.inl (Prod.mk.inj (h1.symm.trans h2)).2
  edge_mem_iff_exists_isLink := fun e ↦ by
    simp only [Set.mem_univ, true_iff]
    exact ⟨(ends e).1, (ends e).2, Or.inl rfl⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

private lemma finEdgeGraph_vertexSet {Vn En : ℕ} (ends : Fin En → Fin Vn × Fin Vn) :
    V(finEdgeGraph ends) = Set.univ := rfl

private lemma finEdgeGraph_reachable_refl {Vn En : ℕ} (ends : Fin En → Fin Vn × Fin Vn)
    (x : Fin Vn) :
    (finEdgeGraph ends).Reachable x x :=
  Graph.Walk.nil.reachable (Set.mem_univ x)

private lemma finEdgeGraph_reachable_of_edge {Vn En : ℕ} (ends : Fin En → Fin Vn × Fin Vn)
    (e : Fin En) {x y : Fin Vn} (h : ends e = (x, y) ∨ ends e = (y, x)) :
    (finEdgeGraph ends).Reachable x y :=
  (Graph.IsLink.toWalk (G := finEdgeGraph ends) h).reachable (Set.mem_univ x)

private lemma finEdgeGraph_connected_of_star {Vn En : ℕ} (ends : Fin En → Fin Vn × Fin Vn)
    (v₀ : Fin Vn) (h : ∀ y : Fin Vn, (finEdgeGraph ends).Reachable v₀ y) :
    (finEdgeGraph ends).Connected :=
  Graph.connected_iff_forall_reachable.mpr
    ⟨⟨v₀, Set.mem_univ v₀⟩, fun x y _ _ ↦ (h x).symm.trans (h y)⟩

private lemma finEdgeGraph_degree {Vn En : ℕ} (ends : Fin En → Fin Vn × Fin Vn) (x : Fin Vn) :
    (finEdgeGraph ends).degree x =
      (Finset.univ.filter fun e : Fin En ↦ (ends e).1 = x ∨ (ends e).2 = x).card +
        (Finset.univ.filter fun e : Fin En ↦ ends e = (x, x)).card := by
  have hfin : ((finEdgeGraph ends).incidenceSet x).Finite := Set.toFinite _
  rw [Graph.degree_eq_ncard_add_ncard hfin]
  have hinc : (finEdgeGraph ends).incidenceSet x =
      ↑(Finset.univ.filter fun e : Fin En ↦ (ends e).1 = x ∨ (ends e).2 = x) := by
    ext e
    simp only [Graph.incidenceSet, Set.mem_ofPred_eq, Graph.Inc, finEdgeGraph, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, h | h⟩
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.snd h)
    · rintro (h | h)
      · exact ⟨(ends e).2, Or.inl (Prod.ext h rfl)⟩
      · exact ⟨(ends e).1, Or.inr (Prod.ext rfl h)⟩
  have hloop : (finEdgeGraph ends).loopSet x =
      ↑(Finset.univ.filter fun e : Fin En ↦ ends e = (x, x)) := by
    ext e
    simp [Graph.loopSet, Graph.IsLoopAt, finEdgeGraph]
  rw [hinc, hloop, Set.ncard_coe_finset, Set.ncard_coe_finset]

private lemma degree_card_eq_of_vals {Vn k : ℕ} {E : Type*} {G : Graph (Fin Vn) E}
    (vdeg : Fin Vn → ℕ) (hvdeg : ∀ x : Fin Vn, G.degree x = vdeg x)
    (deg : Fin k → ℕ) (mult : Fin k → ℕ)
    (hmatch : ∀ x : Fin Vn, ∃ j : Fin k, vdeg x = deg j)
    (hcard : ∀ j : Fin k, (Finset.univ.filter fun x : Fin Vn ↦ vdeg x = deg j).card = mult j)
    (hmono : StrictMono deg) :
    ∀ (d : ℕ) [Fintype (Fin Vn)],
      (Finset.univ.filter fun x : Fin Vn ↦ G.degree x = d).card =
        ∑ j : Fin k, if deg j = d then mult j else 0 := by
  intro d inst
  rw [Subsingleton.elim inst (Fin.fintype Vn)]
  simp_rw [hvdeg]
  by_cases hd : ∃ j : Fin k, deg j = d
  · rcases hd with ⟨j₀, rfl⟩
    rw [hcard j₀, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      exact fun h ↦ absurd (hmono.injective h) hj
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  · push Not at hd
    rw [Finset.sum_eq_zero fun j _ ↦ by simp [hd j]]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hxd
    rcases hmatch x with ⟨j, hj⟩
    exact hd j (hj.symm.trans hxd)

/-! ### Concrete Hooking Seeds from `main.tex` -/

/-- Every `HookingSeed` has `NeZero S.numDistinctDegrees`, enabling numeral indices in
`Fin S.numDistinctDegrees`. -/
scoped instance instNeZeroNumDistinctDegrees {V E : Type*} (S : HookingSeed V E) :
    NeZero S.numDistinctDegrees :=
  ⟨Nat.ne_of_gt S.numDistinctDegrees_pos⟩

private lemma triangle_degree_eq :
    ∀ x : Fin 3,
      (finEdgeGraph ![(0, 1), (1, 2), (0, 2)]).degree x = (![2, 2, 2] : Fin 3 → ℕ) x := by
  intro x
  fin_cases x <;> rw [finEdgeGraph_degree] <;> decide

/-- Triangle seed `K₃` (`\label{Fig:triangle}`, Section 1.1, lines 165--260 and 333--335):
`3` vertices of degree `2`, `k = 1`, `d₁ = 2`, `n₁ = 3`, and hook degree `h = 2`. -/
@[expose] def triangleSeed : HookingSeed (Fin 3) (Fin 3) where
  G := finEdgeGraph ![(0, 1), (1, 2), (0, 2)]
  vertexSet_eq_univ := by exact finEdgeGraph_vertexSet _
  connected := by
    refine finEdgeGraph_connected_of_star _ 0 fun y ↦ ?_
    fin_cases y
    · exact finEdgeGraph_reachable_refl _ 0
    · exact finEdgeGraph_reachable_of_edge _ 0 (Or.inl rfl)
    · exact finEdgeGraph_reachable_of_edge _ 2 (Or.inl rfl)
  numDistinctDegrees := 1
  numDistinctDegrees_pos := by decide
  deg := ![2]
  deg_strictMono := by intro a b hab; fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
  mult := ![3]
  mult_pos := by intro j; fin_cases j; decide
  hookIdx := 0
  hook := 0
  degree_hook := by exact triangle_degree_eq 0
  degree_card_eq := by
    exact degree_card_eq_of_vals ![2, 2, 2] triangle_degree_eq ![2] ![3]
      (by decide) (by decide)
      (fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _))

@[simp]
theorem triangleSeed_numDistinctDegrees : triangleSeed.numDistinctDegrees = 1 := by rfl

@[simp]
theorem triangleSeed_deg : triangleSeed.deg = ![2] := by rfl

@[simp]
theorem triangleSeed_mult : triangleSeed.mult = ![3] := by rfl

@[simp]
theorem triangleSeed_hookIdx : triangleSeed.hookIdx = 0 := by rfl

@[simp]
theorem triangleSeed_hook : triangleSeed.hook = 0 := by rfl

@[simp]
theorem triangleSeed_tau0 : triangleSeed.tau0 = 3 := by
  rw [HookingSeed.tau0_def]
  decide

@[simp]
theorem triangleSeed_hookDegree : triangleSeed.hookDegree = 2 := by
  rw [HookingSeed.hookDegree_def]
  rfl

/-- Vertex counts `τ₀ = 3, τ₁ = 5, τ₂ = 7, τ₃ = 9, τ₄ = 11` for `triangleSeed` (line 335). -/
theorem triangleSeed_vertexCounts :
    triangleSeed.vertexCount 0 = 3 ∧
      triangleSeed.vertexCount 1 = 5 ∧
      triangleSeed.vertexCount 2 = 7 ∧
      triangleSeed.vertexCount 3 = 9 ∧
      triangleSeed.vertexCount 4 = 11 := by
  simp [HookingSeed.vertexCount_def]

private lemma loopedK4_degree_eq :
    ∀ x : Fin 4,
      (finEdgeGraph ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 2), (2, 2)]).degree x =
        (![3, 3, 7, 3] : Fin 4 → ℕ) x := by
  intro x
  fin_cases x <;> rw [finEdgeGraph_degree] <;> decide

private lemma loopedK4_deg_strictMono : StrictMono (![3, 7] : Fin 2 → ℕ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- Seed multigraph of Figures 2 and 4 (`\label{Fig:virtual}`, Sections 1.1,
5.2, and 5.4): `K₄` on `Fin 4` together with two self-loops at vertex `2`, giving three vertices
(`0, 1, 3`) of degree `3` and one vertex (`2`) of degree `7`, with `hook = 0` of degree `3`. -/
@[expose] def loopedK4Seed : HookingSeed (Fin 4) (Fin 8) where
  G := finEdgeGraph ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 2), (2, 2)]
  vertexSet_eq_univ := by exact finEdgeGraph_vertexSet _
  connected := by
    refine finEdgeGraph_connected_of_star _ 0 fun y ↦ ?_
    fin_cases y
    · exact finEdgeGraph_reachable_refl _ 0
    · exact finEdgeGraph_reachable_of_edge _ 0 (Or.inl rfl)
    · exact finEdgeGraph_reachable_of_edge _ 1 (Or.inl rfl)
    · exact finEdgeGraph_reachable_of_edge _ 2 (Or.inl rfl)
  numDistinctDegrees := 2
  numDistinctDegrees_pos := by decide
  deg := ![3, 7]
  deg_strictMono := by exact loopedK4_deg_strictMono
  mult := ![3, 1]
  mult_pos := by intro j; fin_cases j <;> decide
  hookIdx := 0
  hook := 0
  degree_hook := by exact loopedK4_degree_eq 0
  degree_card_eq := by
    exact degree_card_eq_of_vals ![3, 3, 7, 3] loopedK4_degree_eq ![3, 7] ![3, 1]
      (by decide) (by decide) loopedK4_deg_strictMono

@[simp]
theorem loopedK4Seed_numDistinctDegrees : loopedK4Seed.numDistinctDegrees = 2 := by rfl

@[simp]
theorem loopedK4Seed_deg : loopedK4Seed.deg = ![3, 7] := by rfl

@[simp]
theorem loopedK4Seed_mult : loopedK4Seed.mult = ![3, 1] := by rfl

@[simp]
theorem loopedK4Seed_hookIdx : loopedK4Seed.hookIdx = 0 := by rfl

@[simp]
theorem loopedK4Seed_hook : loopedK4Seed.hook = 0 := by rfl

@[simp]
theorem loopedK4Seed_tau0 : loopedK4Seed.tau0 = 4 := by
  rw [HookingSeed.tau0_def]
  decide

@[simp]
theorem loopedK4Seed_hookDegree : loopedK4Seed.hookDegree = 3 := by
  rw [HookingSeed.hookDegree_def]
  rfl

/-- Vertex degrees `(3, 3, 7, 3)` of `loopedK4Seed`, confirming that the two self-loops at vertex
`2` contribute `4` to its valency `3 + 4 = 7`. -/
theorem loopedK4Seed_vertex_degrees :
    loopedK4Seed.G.degree 0 = 3 ∧
      loopedK4Seed.G.degree 1 = 3 ∧
      loopedK4Seed.G.degree 2 = 7 ∧
      loopedK4Seed.G.degree 3 = 3 :=
  ⟨loopedK4_degree_eq 0, loopedK4_degree_eq 1, loopedK4_degree_eq 2, loopedK4_degree_eq 3⟩

/-- Admissible degrees `3, 7, 6, 10, 9, 13` for binary networks (`m = 2`) grown from `loopedK4Seed`
(Section 1.1, line 456 and Section 5.4, lines 1845--1850). -/
theorem loopedK4Seed_binary_admissibleDegrees :
    loopedK4Seed.admissibleDegree 0 0 = 3 ∧
      loopedK4Seed.admissibleDegree 1 0 = 7 ∧
      loopedK4Seed.admissibleDegree 0 1 = 6 ∧
      loopedK4Seed.admissibleDegree 1 1 = 10 ∧
      loopedK4Seed.admissibleDegree 0 2 = 9 ∧
      loopedK4Seed.admissibleDegree 1 2 = 13 := by
  simp

private lemma paw_degree_eq :
    ∀ x : Fin 4,
      (finEdgeGraph ![(0, 1), (1, 2), (1, 3), (2, 3)]).degree x =
        (![1, 3, 2, 2] : Fin 4 → ℕ) x := by
  intro x
  fin_cases x <;> rw [finEdgeGraph_degree] <;> decide

private lemma paw_deg_strictMono : StrictMono (![1, 2, 3] : Fin 3 → ℕ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- Paw seed (`\label{Fig:degen}`, Section 5.3, lines 1563--1624): triangle `{1, 2, 3}` with
pendant edge `{0, 1}` and hook vertex `0` of degree `1`, having distinct degrees `(1, 2, 3)` with
multiplicities `(1, 2, 1)`. -/
@[expose] def pawSeed : HookingSeed (Fin 4) (Fin 4) where
  G := finEdgeGraph ![(0, 1), (1, 2), (1, 3), (2, 3)]
  vertexSet_eq_univ := by exact finEdgeGraph_vertexSet _
  connected := by
    refine finEdgeGraph_connected_of_star _ 1 fun y ↦ ?_
    fin_cases y
    · exact finEdgeGraph_reachable_of_edge _ 0 (Or.inr rfl)
    · exact finEdgeGraph_reachable_refl _ 1
    · exact finEdgeGraph_reachable_of_edge _ 1 (Or.inl rfl)
    · exact finEdgeGraph_reachable_of_edge _ 2 (Or.inl rfl)
  numDistinctDegrees := 3
  numDistinctDegrees_pos := by decide
  deg := ![1, 2, 3]
  deg_strictMono := by exact paw_deg_strictMono
  mult := ![1, 2, 1]
  mult_pos := by intro j; fin_cases j <;> decide
  hookIdx := 0
  hook := 0
  degree_hook := by exact paw_degree_eq 0
  degree_card_eq := by
    exact degree_card_eq_of_vals ![1, 3, 2, 2] paw_degree_eq ![1, 2, 3] ![1, 2, 1]
      (by decide) (by decide) paw_deg_strictMono

@[simp]
theorem pawSeed_numDistinctDegrees : pawSeed.numDistinctDegrees = 3 := by rfl

@[simp]
theorem pawSeed_deg : pawSeed.deg = ![1, 2, 3] := by rfl

@[simp]
theorem pawSeed_mult : pawSeed.mult = ![1, 2, 1] := by rfl

@[simp]
theorem pawSeed_hookIdx : pawSeed.hookIdx = 0 := by rfl

@[simp]
theorem pawSeed_hook : pawSeed.hook = 0 := by rfl

@[simp]
theorem pawSeed_tau0 : pawSeed.tau0 = 4 := by
  rw [HookingSeed.tau0_def]
  decide

@[simp]
theorem pawSeed_hookDegree : pawSeed.hookDegree = 1 := by
  rw [HookingSeed.hookDegree_def]
  rfl

/-- Active degree-`2` nodes (`d₂ + 0 · h = 2`) and saturated degree-`1` nodes (`d₁ + 1 · h = 2`)
share plain graph degree `2` in the unary paw network (Section 5.3, lines 1633--1640). -/
theorem pawSeed_admissibleDegree_collision_two :
    pawSeed.admissibleDegree 1 0 = pawSeed.admissibleDegree 0 1 ∧
      pawSeed.admissibleDegree 1 0 = 2 := by
  simp

/-- Active degree-`3` nodes (`d₃ + 0 · h = 3`) and saturated degree-`2` nodes (`d₂ + 1 · h = 3`)
share plain graph degree `3` in the unary paw network (Section 5.3, lines 1633--1640). -/
theorem pawSeed_admissibleDegree_collision_three :
    pawSeed.admissibleDegree 2 0 = pawSeed.admissibleDegree 1 1 ∧
      pawSeed.admissibleDegree 2 0 = 3 := by
  simp

private lemma pathTwo_degree_eq :
    ∀ x : Fin 2, (finEdgeGraph ![(0, 1)]).degree x = (![1, 1] : Fin 2 → ℕ) x := by
  intro x
  fin_cases x <;> rw [finEdgeGraph_degree] <;> decide

/-- Single-edge path `P₂` on `2` vertices (Example 4.1, lines 1364--1371): `τ₀ = 2`, `k = 1`,
`d₁ = 1`, `n₁ = 2`, and `h = 1`, witnessing the unique tenable seed with non-invertible unary
replacement matrix (`m = 1`, `τ₀ = 2`). -/
@[expose] def pathTwoSeed : HookingSeed (Fin 2) (Fin 1) where
  G := finEdgeGraph ![(0, 1)]
  vertexSet_eq_univ := by exact finEdgeGraph_vertexSet _
  connected := by
    refine finEdgeGraph_connected_of_star _ 0 fun y ↦ ?_
    fin_cases y
    · exact finEdgeGraph_reachable_refl _ 0
    · exact finEdgeGraph_reachable_of_edge _ 0 (Or.inl rfl)
  numDistinctDegrees := 1
  numDistinctDegrees_pos := by decide
  deg := ![1]
  deg_strictMono := by intro a b hab; fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
  mult := ![2]
  mult_pos := by intro j; fin_cases j; decide
  hookIdx := 0
  hook := 0
  degree_hook := by exact pathTwo_degree_eq 0
  degree_card_eq := by
    exact degree_card_eq_of_vals ![1, 1] pathTwo_degree_eq ![1] ![2]
      (by decide) (by decide)
      (fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _))

@[simp]
theorem pathTwoSeed_numDistinctDegrees : pathTwoSeed.numDistinctDegrees = 1 := by rfl

@[simp]
theorem pathTwoSeed_deg : pathTwoSeed.deg = ![1] := by rfl

@[simp]
theorem pathTwoSeed_mult : pathTwoSeed.mult = ![2] := by rfl

@[simp]
theorem pathTwoSeed_hookIdx : pathTwoSeed.hookIdx = 0 := by rfl

@[simp]
theorem pathTwoSeed_hook : pathTwoSeed.hook = 0 := by rfl

@[simp]
theorem pathTwoSeed_tau0 : pathTwoSeed.tau0 = 2 := by
  rw [HookingSeed.tau0_def]
  decide

@[simp]
theorem pathTwoSeed_hookDegree : pathTwoSeed.hookDegree = 1 := by
  rw [HookingSeed.hookDegree_def]
  rfl

/-- In the unary `P₂` network (`m = 1`), the active virtual node count stays identically `2` at
every age `n` (the two endpoints of the growing path, Example 4.1, lines 1366--1367). -/
@[simp]
theorem pathTwoSeed_unary_activeVirtualCount (n : ℕ) :
    pathTwoSeed.activeVirtualCount 1 n = 2 := by
  simp [HookingSeed.activeVirtualCount_def]

private lemma duplicateDegree_degree_eq :
    ∀ x : Fin 5,
      (finEdgeGraph ![(0, 1), (0, 4), (1, 4), (2, 3), (2, 4), (3, 4)]).degree x =
        (![2, 2, 2, 2, 4] : Fin 5 → ℕ) x := by
  intro x
  fin_cases x <;> rw [finEdgeGraph_degree] <;> decide

private lemma duplicateDegree_deg_strictMono : StrictMono (![2, 4] : Fin 2 → ℕ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- Bowtie seed (`\label{Rem:duplicate}`, Section 3, lines 885--903): two triangles `{0, 1, 4}` and
`{2, 3, 4}` sharing vertex `4` of degree `4`, with four degree-`2` vertices (`0..3`) and `hook = 0`
of degree `2`. -/
@[expose] def duplicateDegreeSeed : HookingSeed (Fin 5) (Fin 6) where
  G := finEdgeGraph ![(0, 1), (0, 4), (1, 4), (2, 3), (2, 4), (3, 4)]
  vertexSet_eq_univ := by exact finEdgeGraph_vertexSet _
  connected := by
    refine finEdgeGraph_connected_of_star _ 4 fun y ↦ ?_
    fin_cases y
    · exact finEdgeGraph_reachable_of_edge _ 1 (Or.inr rfl)
    · exact finEdgeGraph_reachable_of_edge _ 2 (Or.inr rfl)
    · exact finEdgeGraph_reachable_of_edge _ 4 (Or.inr rfl)
    · exact finEdgeGraph_reachable_of_edge _ 5 (Or.inr rfl)
    · exact finEdgeGraph_reachable_refl _ 4
  numDistinctDegrees := 2
  numDistinctDegrees_pos := by decide
  deg := ![2, 4]
  deg_strictMono := by exact duplicateDegree_deg_strictMono
  mult := ![4, 1]
  mult_pos := by intro j; fin_cases j <;> decide
  hookIdx := 0
  hook := 0
  degree_hook := by exact duplicateDegree_degree_eq 0
  degree_card_eq := by
    exact degree_card_eq_of_vals ![2, 2, 2, 2, 4] duplicateDegree_degree_eq
      ![2, 4] ![4, 1] (by decide) (by decide) duplicateDegree_deg_strictMono

@[simp]
theorem duplicateDegreeSeed_numDistinctDegrees :
    duplicateDegreeSeed.numDistinctDegrees = 2 := by rfl

@[simp]
theorem duplicateDegreeSeed_deg : duplicateDegreeSeed.deg = ![2, 4] := by rfl

@[simp]
theorem duplicateDegreeSeed_mult : duplicateDegreeSeed.mult = ![4, 1] := by rfl

@[simp]
theorem duplicateDegreeSeed_hookIdx : duplicateDegreeSeed.hookIdx = 0 := by rfl

@[simp]
theorem duplicateDegreeSeed_hook : duplicateDegreeSeed.hook = 0 := by rfl

@[simp]
theorem duplicateDegreeSeed_tau0 : duplicateDegreeSeed.tau0 = 5 := by
  rw [HookingSeed.tau0_def]
  decide

@[simp]
theorem duplicateDegreeSeed_hookDegree : duplicateDegreeSeed.hookDegree = 2 := by
  rw [HookingSeed.hookDegree_def]
  rfl

/-- Active degree collision `d₁ + 1 · h = 4 = d₂ + 0 · h` in `duplicateDegreeSeed`
(`\label{Rem:duplicate}`, line 893). -/
theorem duplicateDegreeSeed_admissibleDegree_collision :
    duplicateDegreeSeed.admissibleDegree 0 1 = duplicateDegreeSeed.admissibleDegree 1 0 ∧
      duplicateDegreeSeed.admissibleDegree 0 1 = 4 := by
  simp

/-- Single-vertex edgeless seed (`τ₀ = 1`, `d₁ = 0`, `n₁ = 1`), witnessing the non-tenable boundary
case `τ₀ = 1` when `m = 1`. -/
@[expose] def singletonSeed : HookingSeed (Fin 1) Empty where
  G := Graph.noEdge Set.univ Empty
  vertexSet_eq_univ := by rfl
  connected := by
    refine Graph.connected_of_vertexSet_eq_singleton (x := (0 : Fin 1)) ?_
    ext x
    fin_cases x
    simp
  numDistinctDegrees := 1
  numDistinctDegrees_pos := by decide
  deg := ![0]
  deg_strictMono := by intro a b hab; fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
  mult := ![1]
  mult_pos := by intro j; fin_cases j; decide
  hookIdx := 0
  hook := 0
  degree_hook := by exact Graph.degree_noEdge Set.univ 0
  degree_card_eq := by
    exact degree_card_eq_of_vals ![0]
      (fun x ↦ by fin_cases x; exact Graph.degree_noEdge _ _)
      ![0] ![1] (by decide) (by decide)
      (fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _))

@[simp]
theorem singletonSeed_numDistinctDegrees : singletonSeed.numDistinctDegrees = 1 := by rfl

@[simp]
theorem singletonSeed_deg : singletonSeed.deg = ![0] := by rfl

@[simp]
theorem singletonSeed_mult : singletonSeed.mult = ![1] := by rfl

@[simp]
theorem singletonSeed_hookIdx : singletonSeed.hookIdx = 0 := by rfl

@[simp]
theorem singletonSeed_hook : singletonSeed.hook = 0 := by rfl

@[simp]
theorem singletonSeed_tau0 : singletonSeed.tau0 = 1 := by
  rw [HookingSeed.tau0_def]
  decide

@[simp]
theorem singletonSeed_hookDegree : singletonSeed.hookDegree = 0 := by
  rw [HookingSeed.hookDegree_def]
  rfl

/-! ### Tenability Characterization of the Hooking Network Urn -/

namespace HookingSeed

variable {V E : Type*}

/-- Strictly positive per-step ball gain `m τ₀ - m - 1 > 0` whenever `0 < m`, `2 ≤ τ₀`, and
`(m, τ₀) ≠ (1, 2)`. -/
theorem balance_nat_pos_of_two_le_tau0 (S : HookingSeed V E) {m : ℕ}
    (hm : 0 < m) (htau : 2 ≤ S.tau0) (hne : ¬ (m = 1 ∧ S.tau0 = 2)) :
    0 < m * S.tau0 - m - 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    have htau3 : 3 ≤ S.tau0 := by omega
    omega
  · have hm2 : 2 ≤ m := by omega
    have hsub : 2 * 1 ≤ m * (S.tau0 - 1) := Nat.mul_le_mul hm2 (by omega)
    rw [Nat.mul_sub_left_distrib, mul_one] at hsub
    omega

/-- For every `m ≥ 1` and every seed with `τ₀ ≥ 2` (including `m = 1, τ₀ = 2`), the active virtual
node count `S.activeVirtualCount m n` is strictly positive at every age `n : ℕ`. -/
theorem activeVirtualCount_pos_of_two_le_tau0 (S : HookingSeed V E) {m : ℕ}
    (hm : 0 < m) (htau : 2 ≤ S.tau0) (n : ℕ) :
    0 < S.activeVirtualCount m n := by
  rw [S.activeVirtualCount_def]
  have hinit : 0 < m * S.tau0 := Nat.mul_pos hm (by omega)
  omega

end HookingSeed

/-- Along any valid hooking trajectory with `0 < m` and `2 ≤ ∑ j, mult j`, the total number of
balls in the Pólya urn at step `t` equals `(m τ₀ - m - 1) t + m τ₀`. -/
theorem ValidHookingTrajectory.sum_virtualVec_eq {m k n : ℕ} {mult : Fin k → ℕ} {i : Fin k}
    (T : ValidHookingTrajectory mult i m n) (hmult : ∀ j, 0 < mult j)
    (hm : 0 < m) (htau : 2 ≤ ∑ j : Fin k, mult j) (t : Fin (n + 1)) :
    ∑ p : Fin m × Fin k, (T.state t).virtualVec p =
      (((m * (∑ j : Fin k, mult j) - m - 1) * t.val + m * (∑ j : Fin k, mult j) : ℕ) : ℝ) := by
  rcases t with ⟨t, ht⟩
  induction t with
  | zero =>
    have h0 : (⟨0, ht⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, T.init_eq]
    simp_rw [initialState_virtualVec]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hm⟩]
    · simp [Finset.mul_sum]
    · intro s _ hs
      have hs0 : s.val ≠ 0 := fun h ↦ hs (Fin.ext h)
      simp [hs0]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | succ t ih =>
    have hts : t < n := Nat.lt_of_succ_lt_succ ht
    let idx : Fin n := ⟨t, hts⟩
    have hsucc : (⟨t + 1, ht⟩ : Fin (n + 1)) = idx.succ := rfl
    have hprev := ih (Nat.lt_succ_of_lt hts)
    rw [hsucc, T.step_eq idx]
    rcases hc_eq : T.choice idx with ⟨sc, jc⟩
    have hc : 0 < (T.state idx.castSucc).activeCount sc jc := by
      have hv := T.valid_choice idx
      rwa [hc_eq] at hv
    have hstep_sum :
        ∑ p : Fin m × Fin k,
          ((hookingStep mult i (T.state idx.castSucc) (sc, jc)).virtualVec p -
            (T.state idx.castSucc).virtualVec p) =
        ((m * (∑ j : Fin k, mult j) - m - 1 : ℕ) : ℝ) := by
      have hterm : ∀ p : Fin m × Fin k,
          (hookingStep mult i (T.state idx.castSucc) (sc, jc)).virtualVec p -
            (T.state idx.castSucc).virtualVec p =
          (if p = (sc, jc) then -((m - sc.val : ℕ) : ℝ) else 0) +
          (if p.1.val = sc.val + 1 ∧ p.2 = jc then ((m - p.1.val : ℕ) : ℝ) else 0) +
          (if p.1.val = 0 then (m : ℝ) * ((if p.2 = i then mult p.2 - 1 else mult p.2 : ℕ) : ℝ)
            else 0) := by
        rintro ⟨s, l⟩
        simp only [HookingState.virtualVec_apply, hookingStep_activeCount, Prod.mk.injEq]
        have hle : (if s = sc ∧ l = jc then 1 else 0) ≤ (T.state idx.castSucc).activeCount s l := by
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; exact hc
          · exact Nat.zero_le _
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hle]
        split_ifs <;> simp_all <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hmid :
          (∑ p : Fin m × Fin k,
            if p.1.val = sc.val + 1 ∧ p.2 = jc then ((m - p.1.val : ℕ) : ℝ) else 0) =
          ((m - sc.val - 1 : ℕ) : ℝ) := by
        by_cases hlast : sc.val + 1 = m
        · have hzero : (∑ p : Fin m × Fin k,
              if p.1.val = sc.val + 1 ∧ p.2 = jc then ((m - p.1.val : ℕ) : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have : p.1.val ≠ sc.val + 1 := by omega
            simp [this]
          have hsub0 : m - sc.val - 1 = 0 := by omega
          rw [hzero, hsub0, Nat.cast_zero]
        · have hlt : sc.val + 1 < m := by omega
          rw [Finset.sum_eq_single (⟨sc.val + 1, hlt⟩, jc)]
          · have hw : m - (sc.val + 1) = m - sc.val - 1 := by omega
            simp [hw]
          · rintro ⟨s, l⟩ _ hne
            by_cases hs : s.val = sc.val + 1
            · have hl : l ≠ jc := fun h ↦ hne (Prod.ext (Fin.ext hs) h)
              simp [hs, hl]
            · simp [hs]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
      have hnew :
          (∑ p : Fin m × Fin k,
            if p.1.val = 0 then (m : ℝ) * ((if p.2 = i then mult p.2 - 1 else mult p.2 : ℕ) : ℝ)
            else 0) =
          (m : ℝ) * (((∑ j : Fin k, mult j) - 1 : ℕ) : ℝ) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hm⟩]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          congr 1
          rw [← Nat.cast_sum]
          congr 1
          have h1 := Finset.add_sum_erase Finset.univ
            (fun l : Fin k ↦ if l = i then mult l - 1 else mult l) (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase Finset.univ mult (Finset.mem_univ i)
          have heq : ∑ l ∈ Finset.univ.erase i, (if l = i then mult l - 1 else mult l) =
              ∑ l ∈ Finset.univ.erase i, mult l :=
            Finset.sum_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl]
          simp only [↓reduceIte, heq] at h1
          have hi_pos : 1 ≤ mult i := hmult i
          omega
        · intro s _ hs
          have hs0 : s.val ≠ 0 := fun h ↦ hs (Fin.ext h)
          simp [hs0]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hmid, hnew]
      have hsc_le : 1 ≤ m - sc.val := by omega
      have hbal_le : m + 1 ≤ m * ∑ j : Fin k, mult j := by
        have : m * 2 ≤ m * ∑ j : Fin k, mult j := Nat.mul_le_mul_left m htau
        omega
      have htau1 : 1 ≤ ∑ j : Fin k, mult j := by omega
      rw [Nat.cast_sub hsc_le, Nat.cast_sub htau1,
        Nat.cast_sub (by omega : 1 ≤ m * ∑ j, mult j - m),
        Nat.cast_sub (by omega : m ≤ m * ∑ j, mult j)]
      simp only [Nat.cast_mul, Nat.cast_one]
      ring
    rw [Finset.sum_sub_distrib] at hstep_sum
    dsimp [idx] at hprev hstep_sum ⊢
    have hgoal_cast :
        (((m * (∑ j : Fin k, mult j) - m - 1) * (t + 1) + m * ∑ j : Fin k, mult j : ℕ) : ℝ) =
        (((m * (∑ j : Fin k, mult j) - m - 1) * t + m * ∑ j : Fin k, mult j : ℕ) : ℝ) +
          ((m * (∑ j : Fin k, mult j) - m - 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hgoal_cast, ← hprev, ← hstep_sum]
    ring

namespace HookingSeed

variable {V E : Type*}

/-- Along any valid hooking trajectory for a seed `S` with `0 < m` and `2 ≤ S.tau0`, the urn ball
sum `∑ p, (T.state t).virtualVec p` equals `S.activeVirtualCount m t.val`. -/
theorem sum_virtualVec_eq_activeVirtualCount (S : HookingSeed V E) {m n : ℕ}
    (hm : 0 < m) (htau : 2 ≤ S.tau0)
    (T : ValidHookingTrajectory S.mult S.hookIdx m n) (t : Fin (n + 1)) :
    ∑ p : Fin m × Fin S.numDistinctDegrees, (T.state t).virtualVec p =
      (S.activeVirtualCount m t.val : ℝ) := by
  rw [S.activeVirtualCount_def, S.tau0_def]
  exact T.sum_virtualVec_eq S.mult_pos hm (S.tau0_def ▸ htau) t

/-- Pathwise tenability: when `0 < m` and `2 ≤ S.tau0`, at every step `t` of any valid hooking
trajectory there exists at least one active color `c` with `0 < activeCount`, so the urn never
becomes empty. -/
theorem exists_activeCount_pos (S : HookingSeed V E) {m n : ℕ}
    (hm : 0 < m) (htau : 2 ≤ S.tau0)
    (T : ValidHookingTrajectory S.mult S.hookIdx m n) (t : Fin (n + 1)) :
    ∃ c : Fin m × Fin S.numDistinctDegrees, 0 < (T.state t).activeCount c.1 c.2 := by
  by_contra! hall
  have hzero : ∑ p : Fin m × Fin S.numDistinctDegrees, (T.state t).virtualVec p = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp0 : (T.state t).activeCount p.1 p.2 = 0 := Nat.eq_zero_of_le_zero (hall p)
    simp [hp0]
  rw [S.sum_virtualVec_eq_activeVirtualCount hm htau T t] at hzero
  have hpos : (0 : ℝ) < (S.activeVirtualCount m t.val : ℝ) :=
    Nat.cast_pos.mpr (S.activeVirtualCount_pos_of_two_le_tau0 hm htau t.val)
  exact ne_of_gt hpos hzero

end HookingSeed

/-- After one draw in the unary `singletonSeed` network (`τ₀ = 1`, `m = 1`), no active vertex
remains available in any class (`activeCount = 0`). -/
theorem singletonSeed_step_activeCount_eq_zero (s : Fin 1)
    (j : Fin singletonSeed.numDistinctDegrees) :
    (hookingStep singletonSeed.mult singletonSeed.hookIdx
      (initialState singletonSeed.mult 1) (0, 0)).activeCount s j = 0 := by
  fin_cases s
  fin_cases j
  change (hookingStep (![1] : Fin 1 → ℕ) 0 (initialState (![1] : Fin 1 → ℕ) 1) (0, 0)).activeCount
    0 0 = 0
  simp

/-- In the unary `singletonSeed` network (`τ₀ = 1`, `m = 1`), executing one valid draw at `(0, 0)`
from `initialState` leaves the urn completely empty (`virtualVec = 0`). -/
theorem singletonSeed_step_virtualVec_eq_zero :
    (hookingStep singletonSeed.mult singletonSeed.hookIdx
      (initialState singletonSeed.mult 1) (0, 0)).virtualVec = 0 := by
  ext ⟨s, j⟩
  rw [HookingState.virtualVec_apply, singletonSeed_step_activeCount_eq_zero s j]
  simp

end Papers.arxiv_2308_03857
