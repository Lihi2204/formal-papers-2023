module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rian Febrian Umbara, A. N. M. Salman,
   Pritta Etriana Putri, "The Rainbow Connection Number of The Commuting Graph of a Finite
   Nonabelian Group", arXiv:2311.10308v3, https://arxiv.org/abs/2311.10308v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import PaperLib.Combinatorics.EdgeColoring.RainbowMetric
public import PaperLib.Combinatorics.SimpleGraph.CommutingRelation
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.GroupTheory.Order.InvolutionRank
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Preliminaries: Rainbow Connection, Maximal Abelian Subgroups, and Commuting Graphs

This module formalizes the definitions and preliminary properties from Section 1 and Section 2
of R. F. Umbara, A. N. M. Salman, and P. E. Putri, *"The Rainbow Connection Number of The
Commuting Graph of a Finite Non-abelian Group"* (`arXiv:2311.10308v3`).

## Main declarations

* `Papers.arxiv_2311_10308.IsMinimumRainbowColoring`: a rainbow-connected edge coloring of `G`
  whose color alphabet cardinality equals `G.rainbowConnectionNumber`.
* `Papers.arxiv_2311_10308.diam_le_rainbowConnectionNumber_and_le_edgeSet`: Section 2.2
  inequality `diam(G) ≤ rc(G) ≤ |E(G)|` for finite connected graphs (`main.tex:86`).
* `Papers.arxiv_2311_10308.ncard_isPendant_le_rainbowConnectionNumber`: Section 2.2 pendant
  lower bound `t ≤ rc(G)` for a finite graph `G` with `|V(G)| ≥ 3` and `t` pendant vertices
  (`main.tex:86`).
* `Papers.arxiv_2311_10308.thm1_rainbowConnectionNumber_eq_one_iff`: Theorem 2.1 (`\label{Thm:1}`,
  `main.tex:88-90`), `rc(G) = 1 ↔ G = ⊤` for a nontrivial graph `G`.
* `Papers.arxiv_2311_10308.IsIsolatedInvolution`,
  `Papers.arxiv_2311_10308.isolatedInvolutions`: involutions (`Group.IsInvolution`) that do not
  commute with any other non-identity element (`main.tex:110-112, 342-348`).
* `Papers.arxiv_2311_10308.IsAbelianSubgroup`,
  `Papers.arxiv_2311_10308.IsMaximalAbelianSubgroup`,
  `Papers.arxiv_2311_10308.maximalAbelianSubgroups`,
  `Papers.arxiv_2311_10308.maximalAbelianSubgroupsOfOrderTwo`: abelian and maximal abelian
  subgroups of a group (`main.tex:110-112`).
* `Papers.arxiv_2311_10308.isolatedInvolutionsEquivMaximalAbelianOfOrderTwo`,
  `Papers.arxiv_2311_10308.ncard_maximalAbelianSubgroupsOfOrderTwo_eq_ncard_isolatedInvolutions`:
  bijection between isolated involutions and maximal abelian subgroups of order 2 (`main.tex:112,
  342`).
* `Papers.arxiv_2311_10308.three_le_ncard_maximalAbelianSubgroups`: any finite nonabelian group
  has at least three maximal abelian subgroups (`main.tex:112`).
* `Papers.arxiv_2311_10308.ncard_maximalAbelianSubgroups_eq_one_iff`: a finite group has a unique
  maximal abelian subgroup if and only if it is abelian (`main.tex:112`).
* `Papers.arxiv_2311_10308.fullCommutingGraph`,
  `Papers.arxiv_2311_10308.subsetCommutingGraph`: the commuting graphs `CG(Γ)` and `CG(Γ, X)`
  built on `SimpleGraph.commutingGraph` (`main.tex:75, 114`).
-/

public section

namespace Papers.arxiv_2311_10308

open SimpleGraph

variable {V α Γ : Type*}

/-! ### 1. Section 1 & Section 2.2: Minimum Rainbow Colorings and Basic Rainbow Bounds -/

/-- A rainbow coloring `c : G.EdgeLabeling α` of `G` is a **minimum rainbow coloring**
(`main.tex:69`) if `G` is rainbow-connected under `c` and the number of colors `ENat.card α`
equals `G.rainbowConnectionNumber`. -/
def IsMinimumRainbowColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  G.IsRainbowConnectedColoring c ∧ ENat.card α = G.rainbowConnectionNumber

/-- Definitional expansion of `IsMinimumRainbowColoring`. -/
lemma isMinimumRainbowColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    IsMinimumRainbowColoring G c =
      (G.IsRainbowConnectedColoring c ∧ ENat.card α = G.rainbowConnectionNumber) := by rfl

/-- Characterization of `IsMinimumRainbowColoring`. -/
@[simp, grind =]
theorem isMinimumRainbowColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    IsMinimumRainbowColoring G c ↔
      G.IsRainbowConnectedColoring c ∧ ENat.card α = G.rainbowConnectionNumber := by rfl

/-- On a finite color alphabet `Fin k`, `c` is a minimum rainbow coloring of `G` if and only if
`G.IsRainbowConnectedColoring c` and `G.rainbowConnectionNumber = k`. -/
theorem isMinimumRainbowColoring_fin_iff {G : SimpleGraph V} {k : ℕ}
    {c : G.EdgeLabeling (Fin k)} :
    IsMinimumRainbowColoring G c ↔
      G.IsRainbowConnectedColoring c ∧ G.rainbowConnectionNumber = k := by
  simp [isMinimumRainbowColoring_iff, eq_comm]

/-- Section 2.2 (`main.tex:86`): For a finite connected graph `G`,
`diam(G) ≤ rc(G) ≤ |E(G)|`. -/
theorem diam_le_rainbowConnectionNumber_and_le_edgeSet [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (G.diam : ℕ∞) ≤ G.rainbowConnectionNumber ∧
      G.rainbowConnectionNumber ≤ G.edgeSet.ncard :=
  ⟨hG.diam_le_rainbowConnectionNumber, hG.rainbowConnectionNumber_le_ncard_edgeSet⟩

/-- In a connected graph `G` with `3 ≤ Nat.card V`, two pendant vertices cannot be adjacent to each
other. -/
theorem not_adj_of_isPendant_of_three_le_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 3 ≤ Nat.card V)
    {u v : V} (hu : G.IsPendant u) (hv : G.IsPendant v) : ¬ G.Adj u v := by
  intro hadj
  have hnu : G.neighborFinset u = {v} := hu.neighborFinset_eq_singleton hadj
  have hnv : G.neighborFinset v = {u} := hv.neighborFinset_eq_singleton hadj.symm
  have hwalk : ∀ {x y : V} (_ : G.Walk x y), (y = u ∨ y = v) → (x = u ∨ x = v) := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      intro hy
      rcases ih hy with rfl | rfl
      · have ha : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
        rw [hnu, Finset.mem_singleton] at ha
        exact Or.inr ha
      · have ha : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
        rw [hnv, Finset.mem_singleton] at ha
        exact Or.inl ha
  have hsub : ∀ w : V, w = u ∨ w = v := by
    intro w
    obtain ⟨p⟩ := hG.preconnected w u
    exact hwalk p (Or.inl rfl)
  have hle : Nat.card V ≤ 2 := by
    classical
    have huniv : (Finset.univ : Finset V) ⊆ {u, v} := by
      intro w _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hsub w
    calc Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
      _ = (Finset.univ : Finset V).card := rfl
      _ ≤ ({u, v} : Finset V).card := Finset.card_le_card huniv
      _ ≤ 2 := Finset.card_le_two
  omega

/-- In a rainbow-connected coloring of a connected graph `G` with `3 ≤ Nat.card V`, the unique
incident edges of distinct pendant vertices receive distinct colors. -/
theorem ne_color_of_isPendant [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : G.EdgeLabeling α} (hc : G.IsRainbowConnectedColoring c) (hcard : 3 ≤ Nat.card V)
    {u₁ u₂ w₁ w₂ : V} (hu₁ : G.IsPendant u₁) (hu₂ : G.IsPendant u₂)
    (hne : u₁ ≠ u₂) (h₁ : G.Adj u₁ w₁) (h₂ : G.Adj u₂ w₂) :
    c ⟨s(u₁, w₁), h₁⟩ ≠ c ⟨s(u₂, w₂), h₂⟩ := by
  have : Nonempty V := ⟨u₁⟩
  have hG : G.Connected := hc.connected
  obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff.mp hc hne
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ x _ hux q =>
    have hxw₁ : x = w₁ := by
      have hx : x ∈ G.neighborFinset u₁ := (G.mem_neighborFinset u₁ x).mpr hux
      rw [hu₁.neighborFinset_eq_singleton h₁, Finset.mem_singleton] at hx
      exact hx
    subst hxw₁
    cases q with
    | nil =>
      exact (not_adj_of_isPendant_of_three_le_card hG hcard hu₁ hu₂ hux).elim
    | @cons _ y _ hwy r =>
      have hlast : ⟨s(u₂, w₂), h₂⟩ ∈ (Walk.cons hwy r).edgeList := by
        cases hqrev : (Walk.cons hwy r).reverse with
        | nil =>
          have := congrArg Walk.length hqrev
          simp at this
        | @cons _ z _ hzu₂ r' =>
          have hzw₂ : z = w₂ := by
            have hz : z ∈ G.neighborFinset u₂ := (G.mem_neighborFinset u₂ z).mpr hzu₂
            rw [hu₂.neighborFinset_eq_singleton h₂, Finset.mem_singleton] at hz
            exact hz
          subst hzw₂
          have hmem : ⟨s(u₂, z), h₂⟩ ∈ ((Walk.cons hwy r).reverse).edgeList := by
            rw [hqrev, Walk.edgeList_cons]
            exact List.mem_cons_self
          rwa [Walk.edgeList_reverse, List.mem_reverse] at hmem
      rw [Walk.isRainbow_cons] at hp
      intro heq
      apply hp.1
      rw [heq]
      exact List.mem_map_of_mem hlast

/-- Section 2.2 (`main.tex:86`): For a finite graph `G` with `|V(G)| ≥ 3`, if `S` is a set of
pendant vertices of `G`, then `|S| ≤ rc(G)` (generalizes the connected case in `main.tex:86`, as
`rc(G) = ⊤` when `G` is disconnected). -/
theorem ncard_isPendant_le_rainbowConnectionNumber [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 3 ≤ Nat.card V)
    {S : Set V} (hS : ∀ u ∈ S, G.IsPendant u) :
    (S.ncard : ℕ∞) ≤ G.rainbowConnectionNumber := by
  rw [le_rainbowConnectionNumber_iff]
  intro m hm
  rcases hm with ⟨c, hc⟩
  classical
  have : Fintype S := Fintype.ofFinite S
  choose w hw using fun u : S ↦ (hS u.1 u.2).existsUnique_adj
  let f : S → Fin m := fun u ↦ c ⟨s(u.1, w u), (hw u).1⟩
  have hinj : Function.Injective f := by
    intro u₁ u₂ hfeq
    ext
    by_contra hne
    exact ne_color_of_isPendant hc hcard (hS u₁.1 u₁.2) (hS u₂.1 u₂.2) hne
      (hw u₁).1 (hw u₂).1 hfeq
  have hle : Fintype.card S ≤ Fintype.card (Fin m) := Fintype.card_le_of_injective f hinj
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa using hle

/-- Theorem 2.1 (`\label{Thm:1}`, `main.tex:88-90`, citing Chartrand et al. 2008):
For a nontrivial graph `G`, `rc(G) = 1` if and only if `G` is a complete graph (generalizes the
connected-graph statement in `main.tex:88-90`). -/
theorem thm1_rainbowConnectionNumber_eq_one_iff [Nontrivial V] {G : SimpleGraph V} :
    G.rainbowConnectionNumber = 1 ↔ G = ⊤ :=
  G.rainbowConnectionNumber_eq_one_iff_of_nontrivial

/-! ### 2. Section 2.3: Involutions, Isolated Involutions, and Maximal Abelian Subgroups -/

section Group

variable [Group Γ]

/-- An element `a ∈ Γ` is an **isolated involution** (`main.tex:112, 342-348`) if it is an
involution (`Group.IsInvolution`) that does not commute with any other non-identity element of
`Γ`. -/
def IsIsolatedInvolution (a : Γ) : Prop :=
  Group.IsInvolution a ∧ ∀ b : Γ, b ≠ 1 → Commute a b → b = a

/-- Definitional expansion of `IsIsolatedInvolution`. -/
lemma isIsolatedInvolution_def (a : Γ) :
    IsIsolatedInvolution a = (Group.IsInvolution a ∧ ∀ b : Γ, b ≠ 1 → Commute a b → b = a) := by
  rfl

/-- Characterization of `IsIsolatedInvolution`. -/
@[simp, grind =]
theorem isIsolatedInvolution_iff {a : Γ} :
    IsIsolatedInvolution a ↔ Group.IsInvolution a ∧ ∀ b : Γ, b ≠ 1 → Commute a b → b = a := by
  rfl

variable (Γ) in
/-- The set of all isolated involutions of `Γ` (`main.tex:342-348`). -/
def isolatedInvolutions : Set Γ :=
  {a : Γ | IsIsolatedInvolution a}

variable (Γ) in
/-- Definitional expansion of `isolatedInvolutions`. -/
lemma isolatedInvolutions_def :
    isolatedInvolutions Γ = {a : Γ | IsIsolatedInvolution a} := by rfl

/-- Membership in `isolatedInvolutions Γ`. -/
@[simp, grind =]
theorem mem_isolatedInvolutions_iff {a : Γ} :
    a ∈ isolatedInvolutions Γ ↔ IsIsolatedInvolution a := by rfl

/-- A subgroup `Λ ≤ Γ` is an **abelian subgroup** (`main.tex:110`) if every two elements of `Λ`
commute. -/
def IsAbelianSubgroup (Λ : Subgroup Γ) : Prop :=
  ∀ ⦃x : Γ⦄, x ∈ Λ → ∀ ⦃y : Γ⦄, y ∈ Λ → Commute x y

/-- Definitional expansion of `IsAbelianSubgroup`. -/
lemma isAbelianSubgroup_def (Λ : Subgroup Γ) :
    IsAbelianSubgroup Λ = (∀ ⦃x : Γ⦄, x ∈ Λ → ∀ ⦃y : Γ⦄, y ∈ Λ → Commute x y) := by rfl

/-- Characterization of `IsAbelianSubgroup`. -/
@[simp, grind =]
theorem isAbelianSubgroup_iff {Λ : Subgroup Γ} :
    IsAbelianSubgroup Λ ↔ ∀ ⦃x : Γ⦄, x ∈ Λ → ∀ ⦃y : Γ⦄, y ∈ Λ → Commute x y := by rfl

/-- `IsAbelianSubgroup Λ` is equivalent to `IsMulCommutative Λ`. -/
theorem isAbelianSubgroup_iff_isMulCommutative {Λ : Subgroup Γ} :
    IsAbelianSubgroup Λ ↔ IsMulCommutative Λ := by
  rw [isAbelianSubgroup_iff]
  constructor
  · intro h
    refine ⟨⟨fun a b ↦ Subtype.ext (h a.2 b.2)⟩⟩
  · intro h x hx y hy
    exact congrArg Subtype.val (h.is_comm.comm (⟨x, hx⟩ : Λ) ⟨y, hy⟩)

/-- A subgroup `Λ` is abelian if and only if `Λ ≤ Subgroup.centralizer (Λ : Set Γ)`. -/
theorem isAbelianSubgroup_iff_le_centralizer {Λ : Subgroup Γ} :
    IsAbelianSubgroup Λ ↔ Λ ≤ Subgroup.centralizer (Λ : Set Γ) := by
  rw [isAbelianSubgroup_iff]
  refine ⟨fun h x hx y hy ↦ h hy hx, fun h x hx y hy ↦ h hy x hx⟩

/-- The cyclic subgroup `Subgroup.zpowers a` is always an abelian subgroup. -/
theorem isAbelianSubgroup_zpowers (a : Γ) : IsAbelianSubgroup (Subgroup.zpowers a) := by
  rw [isAbelianSubgroup_iff_isMulCommutative]
  infer_instance

/-- The center `Subgroup.center Γ` is an abelian subgroup. -/
theorem isAbelianSubgroup_center : IsAbelianSubgroup (Subgroup.center Γ) := by
  rw [isAbelianSubgroup_iff]
  intro x hx y _
  exact (Subgroup.mem_center_iff.mp hx y).symm

/-- Adjoining an element commuting with all of an abelian subgroup `Λ` yields an abelian subgroup
`Λ ⊔ Subgroup.zpowers g`. -/
theorem IsAbelianSubgroup.sup_zpowers {Λ : Subgroup Γ} (hΛ : IsAbelianSubgroup Λ) {g : Γ}
    (hg : ∀ x ∈ Λ, Commute g x) :
    IsAbelianSubgroup (Λ ⊔ Subgroup.zpowers g) := by
  rw [isAbelianSubgroup_iff_le_centralizer]
  have h1 : Λ ⊔ Subgroup.zpowers g ≤ Subgroup.centralizer (Λ : Set Γ) := by
    refine sup_le (isAbelianSubgroup_iff_le_centralizer.mp hΛ) ?_
    rintro _ ⟨k, rfl⟩ x hx
    exact (hg x hx).symm.zpow_right k
  have h2 : Λ ⊔ Subgroup.zpowers g ≤ Subgroup.centralizer (Subgroup.zpowers g : Set Γ) := by
    refine sup_le ?_ (isAbelianSubgroup_iff_le_centralizer.mp (isAbelianSubgroup_zpowers g))
    rintro x hx _ ⟨k, rfl⟩
    exact (hg x hx).zpow_left k
  refine sup_le (fun x hx y hy ↦ (h1 hy x hx).symm) (fun x hx y hy ↦ (h2 hy x hx).symm)

/-- A subgroup `Λ ≤ Γ` is a **maximal abelian subgroup** (`main.tex:110`) if it is an abelian
subgroup and no strictly larger abelian subgroup of `Γ` contains `Λ`. -/
def IsMaximalAbelianSubgroup (Λ : Subgroup Γ) : Prop :=
  IsAbelianSubgroup Λ ∧ ∀ K : Subgroup Γ, IsAbelianSubgroup K → Λ ≤ K → K = Λ

/-- Definitional expansion of `IsMaximalAbelianSubgroup`. -/
lemma isMaximalAbelianSubgroup_def (Λ : Subgroup Γ) :
    IsMaximalAbelianSubgroup Λ =
      (IsAbelianSubgroup Λ ∧ ∀ K : Subgroup Γ, IsAbelianSubgroup K → Λ ≤ K → K = Λ) := by rfl

/-- Characterization of `IsMaximalAbelianSubgroup`. -/
@[simp, grind =]
theorem isMaximalAbelianSubgroup_iff {Λ : Subgroup Γ} :
    IsMaximalAbelianSubgroup Λ ↔
      IsAbelianSubgroup Λ ∧ ∀ K : Subgroup Γ, IsAbelianSubgroup K → Λ ≤ K → K = Λ := by rfl

variable (Γ) in
/-- The collection `\mathscr{C}` of all maximal abelian subgroups of `Γ` (`main.tex:112, 141`). -/
def maximalAbelianSubgroups : Set (Subgroup Γ) :=
  {Λ : Subgroup Γ | IsMaximalAbelianSubgroup Λ}

variable (Γ) in
/-- Definitional expansion of `maximalAbelianSubgroups`. -/
lemma maximalAbelianSubgroups_def :
    maximalAbelianSubgroups Γ = {Λ : Subgroup Γ | IsMaximalAbelianSubgroup Λ} := by rfl

/-- Membership in `maximalAbelianSubgroups Γ`. -/
@[simp, grind =]
theorem mem_maximalAbelianSubgroups_iff {Λ : Subgroup Γ} :
    Λ ∈ maximalAbelianSubgroups Γ ↔ IsMaximalAbelianSubgroup Λ := by rfl

variable (Γ) in
/-- The collection `\bar{\mathscr{C}}` of all maximal abelian subgroups of `Γ` of order 2
(`main.tex:112, 141`). -/
def maximalAbelianSubgroupsOfOrderTwo : Set (Subgroup Γ) :=
  {Λ : Subgroup Γ | IsMaximalAbelianSubgroup Λ ∧ Nat.card Λ = 2}

variable (Γ) in
/-- Definitional expansion of `maximalAbelianSubgroupsOfOrderTwo`. -/
lemma maximalAbelianSubgroupsOfOrderTwo_def :
    maximalAbelianSubgroupsOfOrderTwo Γ =
      {Λ : Subgroup Γ | IsMaximalAbelianSubgroup Λ ∧ Nat.card Λ = 2} := by rfl

/-- Membership in `maximalAbelianSubgroupsOfOrderTwo Γ`. -/
@[simp, grind =]
theorem mem_maximalAbelianSubgroupsOfOrderTwo_iff {Λ : Subgroup Γ} :
    Λ ∈ maximalAbelianSubgroupsOfOrderTwo Γ ↔
      IsMaximalAbelianSubgroup Λ ∧ Nat.card Λ = 2 := by rfl

/-- An element `g ∈ Γ` commutes with every element of a maximal abelian subgroup `Λ` if and only
if `g ∈ Λ`. -/
theorem IsMaximalAbelianSubgroup.mem_iff_forall_commute {Λ : Subgroup Γ}
    (hΛ : IsMaximalAbelianSubgroup Λ) {g : Γ} :
    g ∈ Λ ↔ ∀ x ∈ Λ, Commute g x := by
  rcases isMaximalAbelianSubgroup_iff.mp hΛ with ⟨hΛ1, hΛ2⟩
  refine ⟨fun hg x hx ↦ isAbelianSubgroup_iff.mp hΛ1 hg hx, fun hg ↦ ?_⟩
  have hsup : Λ ⊔ Subgroup.zpowers g = Λ :=
    hΛ2 (Λ ⊔ Subgroup.zpowers g) (hΛ1.sup_zpowers hg) le_sup_left
  have hmem : g ∈ Λ ⊔ Subgroup.zpowers g :=
    Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
  rwa [hsup] at hmem

/-- Every maximal abelian subgroup `Λ` equals its centralizer `Subgroup.centralizer (Λ : Set Γ)`. -/
theorem IsMaximalAbelianSubgroup.centralizer_eq {Λ : Subgroup Γ}
    (hΛ : IsMaximalAbelianSubgroup Λ) :
    Subgroup.centralizer (Λ : Set Γ) = Λ := by
  ext g
  rw [Subgroup.mem_centralizer_iff, hΛ.mem_iff_forall_commute]
  exact ⟨fun h x hx ↦ (h x hx).symm, fun h x hx ↦ (h x hx).symm⟩

/-- Every maximal abelian subgroup of `Γ` contains the center `Subgroup.center Γ`. -/
theorem IsMaximalAbelianSubgroup.center_le {Λ : Subgroup Γ}
    (hΛ : IsMaximalAbelianSubgroup Λ) :
    Subgroup.center Γ ≤ Λ := by
  intro z hz
  rw [hΛ.mem_iff_forall_commute]
  intro x _
  exact (Subgroup.mem_center_iff.mp hz x).symm

/-- Every abelian subgroup of a finite group is contained in a maximal abelian subgroup. -/
theorem IsAbelianSubgroup.exists_le_isMaximalAbelianSubgroup [Finite Γ] {A : Subgroup Γ}
    (hA : IsAbelianSubgroup A) :
    ∃ M : Subgroup Γ, IsMaximalAbelianSubgroup M ∧ A ≤ M := by
  classical
  have : Fintype (Subgroup Γ) := Fintype.ofFinite (Subgroup Γ)
  let S : Finset (Subgroup Γ) :=
    Finset.univ.filter fun K : Subgroup Γ ↦ IsAbelianSubgroup K ∧ A ≤ K
  have hAne : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, le_rfl⟩⟩
  obtain ⟨M, hmax⟩ := S.exists_maximal hAne
  rcases Finset.mem_filter.mp hmax.1 with ⟨_, hMab, hAM⟩
  refine ⟨M, isMaximalAbelianSubgroup_iff.mpr ⟨hMab, fun K hKab hMK ↦ ?_⟩, hAM⟩
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKab, hAM.trans hMK⟩
  exact (hmax.eq_of_le hKS hMK).symm

/-- Every element of a finite group belongs to at least one maximal abelian subgroup. -/
theorem exists_mem_maximalAbelianSubgroups [Finite Γ] (g : Γ) :
    ∃ M ∈ maximalAbelianSubgroups Γ, g ∈ M := by
  obtain ⟨M, hM, hle⟩ := (isAbelianSubgroup_zpowers g).exists_le_isMaximalAbelianSubgroup
  exact ⟨M, mem_maximalAbelianSubgroups_iff.mpr hM, hle (Subgroup.mem_zpowers g)⟩

/-- If `a` and `b` commute in a finite group `Γ`, they belong to a common maximal abelian
subgroup of `Γ`. -/
theorem Commute.exists_mem_maximalAbelianSubgroups [Finite Γ] {a b : Γ} (hab : Commute a b) :
    ∃ M ∈ maximalAbelianSubgroups Γ, a ∈ M ∧ b ∈ M := by
  have hab_sub : IsAbelianSubgroup (Subgroup.zpowers a ⊔ Subgroup.zpowers b) := by
    refine (isAbelianSubgroup_zpowers a).sup_zpowers ?_
    rintro _ ⟨k, rfl⟩
    exact hab.symm.zpow_right k
  obtain ⟨M, hM, hle⟩ := hab_sub.exists_le_isMaximalAbelianSubgroup
  refine ⟨M, mem_maximalAbelianSubgroups_iff.mpr hM,
    hle (Subgroup.mem_sup_left (Subgroup.mem_zpowers a)),
    hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers b))⟩

/-- Section 2.3 (`main.tex:112`): The union of all maximal abelian subgroups of a finite group `Γ`
is `Γ`. -/
theorem biUnion_maximalAbelianSubgroups_eq_univ [Finite Γ] :
    (⋃ M ∈ maximalAbelianSubgroups Γ, (M : Set Γ)) = Set.univ := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, SetLike.mem_coe, exists_prop]
  exact exists_mem_maximalAbelianSubgroups g

/-- Section 2.3 (`main.tex:112`): The cardinality of any maximal abelian subgroup of a finite
nontrivial group is at least 2. -/
theorem IsMaximalAbelianSubgroup.two_le_natCard [Finite Γ] [Nontrivial Γ] {Λ : Subgroup Γ}
    (hΛ : IsMaximalAbelianSubgroup Λ) : 2 ≤ Nat.card Λ := by
  by_contra hlt
  have hle : Nat.card Λ ≤ 1 := by omega
  have hbot : Λ = ⊥ := (Subgroup.card_le_one_iff_eq_bot Λ).mp hle
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have hmem : g ∈ Λ := by
    rw [hΛ.mem_iff_forall_commute]
    intro x hx
    rw [hbot, Subgroup.mem_bot] at hx
    subst hx
    exact Commute.one_right g
  rw [hbot, Subgroup.mem_bot] at hmem
  exact hg hmem

/-- If `a` is an involution (`Group.IsInvolution`), the carrier of `Subgroup.zpowers a` is
`{1, a}`. -/
theorem coe_zpowers_eq_of_isInvolution {a : Γ} (ha : Group.IsInvolution a) :
    (Subgroup.zpowers a : Set Γ) = {1, a} := by
  have hainv : a⁻¹ = a := ha.inv_eq
  have hsq : a * a = 1 := ha.mul_self
  let H : Subgroup Γ :=
    { carrier := {1, a}
      mul_mem' := by
        intro x y hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · left; exact mul_one 1
        · right; exact one_mul y
        · right; exact mul_one x
        · left; exact hsq
      one_mem' := Or.inl rfl
      inv_mem' := by
        intro x hx
        rcases hx with rfl | rfl
        · left; exact inv_one
        · right; exact hainv }
  have hle1 : Subgroup.zpowers a ≤ H := Subgroup.zpowers_le.mpr (Or.inr rfl)
  have hle2 : H ≤ Subgroup.zpowers a := by
    intro x hx
    rcases hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers x
  exact congrArg SetLike.coe (le_antisymm hle1 hle2)

/-- If `a` is an involution (`Group.IsInvolution`), `Nat.card (Subgroup.zpowers a) = 2`. -/
theorem natCard_zpowers_of_isInvolution {a : Γ} (ha : Group.IsInvolution a) :
    Nat.card (Subgroup.zpowers a) = 2 := by
  rw [Nat.card_zpowers]
  exact ha.orderOf_eq_two

/-- If `a` is an isolated involution, `Subgroup.zpowers a` is a maximal abelian subgroup of order
2. -/
theorem IsIsolatedInvolution.zpowers_mem_maximalAbelianSubgroupsOfOrderTwo {a : Γ}
    (ha : IsIsolatedInvolution a) :
    Subgroup.zpowers a ∈ maximalAbelianSubgroupsOfOrderTwo Γ := by
  rcases isIsolatedInvolution_iff.mp ha with ⟨hainv, haiso⟩
  rw [mem_maximalAbelianSubgroupsOfOrderTwo_iff]
  refine ⟨isMaximalAbelianSubgroup_iff.mpr ⟨isAbelianSubgroup_zpowers a, fun K hK hle ↦ ?_⟩,
    natCard_zpowers_of_isInvolution hainv⟩
  refine le_antisymm ?_ hle
  intro x hx
  have haK : a ∈ K := hle (Subgroup.mem_zpowers a)
  by_cases hx1 : x = 1
  · subst hx1; exact Subgroup.one_mem _
  · have hxa : x = a := haiso x hx1 (isAbelianSubgroup_iff.mp hK haK hx)
    rw [hxa]
    exact Subgroup.mem_zpowers a

/-- If `Λ` is a subgroup of `Γ` with `Nat.card Λ = 2`, there is a non-identity element `a ∈ Λ`
which is an involution satisfying `Λ = Subgroup.zpowers a` and `(Λ : Set Γ) = {1, a}`. -/
theorem exists_isInvolution_eq_zpowers_of_natCard_eq_two {Λ : Subgroup Γ}
    (hcard : Nat.card Λ = 2) :
    ∃ a ∈ Λ, Group.IsInvolution a ∧ Λ = Subgroup.zpowers a ∧ (Λ : Set Γ) = {1, a} := by
  have : Finite Λ := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial Λ := (Finite.one_lt_card_iff_nontrivial (α := Λ)).mp (by omega)
  obtain ⟨a, ha1⟩ := exists_ne (1 : Λ)
  have ha1_val : (a : Γ) ≠ 1 := fun h ↦ ha1 (Subtype.ext h)
  have hasq_sub : a ^ 2 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one'
  have hasq : (a : Γ) ^ 2 = 1 := by
    simpa using congrArg Subtype.val hasq_sub
  have hainv : Group.IsInvolution (a : Γ) := Group.isInvolution_iff.mpr ⟨hasq, ha1_val⟩
  have hle : Subgroup.zpowers (a : Γ) ≤ Λ := Subgroup.zpowers_le.mpr a.2
  have heq : Subgroup.zpowers (a : Γ) = Λ :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [natCard_zpowers_of_isInvolution hainv, hcard])
  exact ⟨a.1, a.2, hainv, heq.symm,
    (congrArg SetLike.coe heq).symm.trans (coe_zpowers_eq_of_isInvolution hainv)⟩

/-- Section 2.3 (`main.tex:112, 342`): A subgroup `Λ` is a maximal abelian subgroup of order 2 if
and only if `Λ = Subgroup.zpowers a` for some isolated involution `a ∈ Γ`. -/
theorem mem_maximalAbelianSubgroupsOfOrderTwo_iff_exists_isIsolatedInvolution {Λ : Subgroup Γ} :
    Λ ∈ maximalAbelianSubgroupsOfOrderTwo Γ ↔
      ∃ a : Γ, IsIsolatedInvolution a ∧ Λ = Subgroup.zpowers a := by
  refine ⟨fun hΛ ↦ ?_, ?_⟩
  · rcases mem_maximalAbelianSubgroupsOfOrderTwo_iff.mp hΛ with ⟨hmax, hcard⟩
    obtain ⟨a, _, hainv, hΛeq, hset⟩ := exists_isInvolution_eq_zpowers_of_natCard_eq_two hcard
    refine ⟨a, isIsolatedInvolution_iff.mpr ⟨hainv, fun b hb1 hab ↦ ?_⟩, hΛeq⟩
    have hbΛ : b ∈ Λ := by
      rw [hmax.mem_iff_forall_commute]
      intro x hx
      rw [← SetLike.mem_coe, hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Commute.one_right b
      · exact hab.symm
    rw [← SetLike.mem_coe, hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hbΛ
    rcases hbΛ with rfl | rfl
    · exact (hb1 rfl).elim
    · rfl
  · rintro ⟨a, ha, rfl⟩
    exact ha.zpowers_mem_maximalAbelianSubgroupsOfOrderTwo

variable (Γ) in
/-- The canonical bijection between isolated involutions of `Γ` and maximal abelian subgroups of
`Γ` of order 2 (`main.tex:112, 342`). -/
noncomputable def isolatedInvolutionsEquivMaximalAbelianOfOrderTwo :
    isolatedInvolutions Γ ≃ maximalAbelianSubgroupsOfOrderTwo Γ :=
  Equiv.ofBijective
    (fun a ↦ ⟨Subgroup.zpowers a.1,
      (mem_isolatedInvolutions_iff.mp a.2).zpowers_mem_maximalAbelianSubgroupsOfOrderTwo⟩)
    ⟨by
      intro a₁ a₂ heq
      ext
      have hset : (Subgroup.zpowers a₁.1 : Set Γ) = (Subgroup.zpowers a₂.1 : Set Γ) :=
        congrArg (fun H : maximalAbelianSubgroupsOfOrderTwo Γ ↦ (H.1 : Set Γ)) heq
      have ha₁ : Group.IsInvolution a₁.1 := (isIsolatedInvolution_iff.mp a₁.2).1
      have ha₂ : Group.IsInvolution a₂.1 := (isIsolatedInvolution_iff.mp a₂.2).1
      rw [coe_zpowers_eq_of_isInvolution ha₁, coe_zpowers_eq_of_isInvolution ha₂] at hset
      have hmem : a₁.1 ∈ ({1, a₂.1} : Set Γ) := by
        rw [← hset]
        exact Or.inr rfl
      rcases hmem with h1 | h2
      · exact (ha₁.ne_one h1).elim
      · exact h2,
    by
      rintro ⟨Λ, hΛ⟩
      obtain ⟨a, ha, rfl⟩ :=
        mem_maximalAbelianSubgroupsOfOrderTwo_iff_exists_isIsolatedInvolution.mp hΛ
      exact ⟨⟨a, mem_isolatedInvolutions_iff.mpr ha⟩, rfl⟩⟩

/-- Evaluation of `isolatedInvolutionsEquivMaximalAbelianOfOrderTwo`. -/
@[simp]
theorem isolatedInvolutionsEquivMaximalAbelianOfOrderTwo_apply (a : isolatedInvolutions Γ) :
    (isolatedInvolutionsEquivMaximalAbelianOfOrderTwo Γ a : Subgroup Γ) =
      Subgroup.zpowers a.1 := by rfl

/-- Section 2.3 & Section 3 (`main.tex:112, 342`): The number of maximal abelian subgroups of
order 2 of `Γ` equals the number of isolated involutions of `Γ`. -/
theorem ncard_maximalAbelianSubgroupsOfOrderTwo_eq_ncard_isolatedInvolutions :
    (maximalAbelianSubgroupsOfOrderTwo Γ).ncard = (isolatedInvolutions Γ).ncard := by
  simp only [Set.ncard_def]
  exact (Nat.card_congr (isolatedInvolutionsEquivMaximalAbelianOfOrderTwo Γ)).symm

/-- If `a` and `b` do not commute, then `a` and `a * b` do not commute (`main.tex:112`). -/
theorem not_commute_mul_right_of_not_commute {a b : Γ} (hab : ¬ Commute a b) :
    ¬ Commute a (a * b) := by
  intro h
  apply hab
  have h' : a * (a * b) = a * (b * a) := by
    simpa [mul_assoc] using h.eq
  exact mul_left_cancel h'

/-- If `a` and `b` do not commute, then `b` and `a * b` do not commute (`main.tex:112`). -/
theorem not_commute_mul_left_of_not_commute {a b : Γ} (hab : ¬ Commute a b) :
    ¬ Commute b (a * b) := by
  intro h
  apply hab
  have h' : (b * a) * b = (a * b) * b := by
    simpa [mul_assoc] using h.eq
  exact (mul_right_cancel h').symm

/-- Section 2.3 (`main.tex:112`): Any finite nonabelian group has at least three maximal abelian
subgroups. -/
theorem three_le_ncard_maximalAbelianSubgroups [Finite Γ] (hΓ : ¬ IsMulCommutative Γ) :
    3 ≤ (maximalAbelianSubgroups Γ).ncard := by
  have hnotall : ¬ ∀ a b : Γ, Commute a b := by
    intro hall
    exact hΓ ⟨⟨hall⟩⟩
  push Not at hnotall
  rcases hnotall with ⟨a, b, hab⟩
  obtain ⟨M₁, hM₁, ha₁⟩ := exists_mem_maximalAbelianSubgroups a
  obtain ⟨M₂, hM₂, hb₂⟩ := exists_mem_maximalAbelianSubgroups b
  obtain ⟨M₃, hM₃, hab₃⟩ := exists_mem_maximalAbelianSubgroups (a * b)
  have h12 : M₁ ≠ M₂ := by
    rintro rfl
    exact hab ((isMaximalAbelianSubgroup_iff.mp hM₁).1 ha₁ hb₂)
  have h13 : M₁ ≠ M₃ := by
    rintro rfl
    exact not_commute_mul_right_of_not_commute hab
      ((isMaximalAbelianSubgroup_iff.mp hM₁).1 ha₁ hab₃)
  have h23 : M₂ ≠ M₃ := by
    rintro rfl
    exact not_commute_mul_left_of_not_commute hab
      ((isMaximalAbelianSubgroup_iff.mp hM₂).1 hb₂ hab₃)
  classical
  have hsub : ({M₁, M₂, M₃} : Set (Subgroup Γ)) ⊆ maximalAbelianSubgroups Γ := by
    rintro M (rfl | rfl | rfl)
    · exact hM₁
    · exact hM₂
    · exact hM₃
  have hcard3 : ({M₁, M₂, M₃} : Set (Subgroup Γ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair h23]
    simp [h12, h13]
  rw [← hcard3]
  exact Set.ncard_le_ncard hsub

/-- If `Γ` is an abelian group, `⊤` is its unique maximal abelian subgroup (`main.tex:112`). -/
theorem maximalAbelianSubgroups_eq_singleton_top_of_isMulCommutative [h : IsMulCommutative Γ] :
    maximalAbelianSubgroups Γ = {⊤} := by
  have htop : IsAbelianSubgroup (⊤ : Subgroup Γ) :=
    isAbelianSubgroup_iff.mpr fun x _ y _ ↦ h.is_comm.comm x y
  ext M
  simp only [mem_maximalAbelianSubgroups_iff, isMaximalAbelianSubgroup_iff, Set.mem_singleton_iff]
  refine ⟨fun hM ↦ (hM.2 ⊤ htop le_top).symm, ?_⟩
  rintro rfl
  exact ⟨htop, fun K _ hK ↦ le_antisymm le_top hK⟩

/-- Section 2.3 (`main.tex:112`): A finite group `Γ` has only one maximal abelian subgroup if and
only if `Γ` is abelian. -/
theorem ncard_maximalAbelianSubgroups_eq_one_iff [Finite Γ] :
    (maximalAbelianSubgroups Γ).ncard = 1 ↔ IsMulCommutative Γ := by
  refine ⟨fun h1 ↦ ?_, fun hcomm ↦ ?_⟩
  · by_contra hnot
    have h3 := three_le_ncard_maximalAbelianSubgroups hnot
    omega
  · rw [maximalAbelianSubgroups_eq_singleton_top_of_isMulCommutative]
    exact Set.ncard_singleton ⊤

/-! ### 3. Section 2.3: The Commuting Graph `CG(Γ)` and `CG(Γ, X)` -/

variable (Γ) in
/-- The **commuting graph** `CG(Γ)` of a group `Γ` (`main.tex:75, 114`), whose vertex set is `Γ`
and where two distinct elements `a, b ∈ Γ` are adjacent if and only if `Commute a b`. Defined on
the canonical `SimpleGraph.commutingGraph` carrier. -/
def fullCommutingGraph : SimpleGraph Γ :=
  SimpleGraph.commutingGraph (r := (Commute : Γ → Γ → Prop)) ⟨fun _ _ h ↦ h.symm⟩

variable (Γ) in
/-- Definitional expansion of `fullCommutingGraph`. -/
lemma fullCommutingGraph_def :
    fullCommutingGraph Γ =
      SimpleGraph.commutingGraph (r := (Commute : Γ → Γ → Prop)) ⟨fun _ _ h ↦ h.symm⟩ := by rfl

/-- Adjacency in `fullCommutingGraph Γ` (`CG(Γ)`). -/
@[simp, grind =]
theorem fullCommutingGraph_adj {a b : Γ} :
    (fullCommutingGraph Γ).Adj a b ↔ a ≠ b ∧ Commute a b := by
  rw [fullCommutingGraph_def, SimpleGraph.commutingGraph_adj]

variable (Γ) in
/-- The **subset commuting graph** `CG(Γ, X)` (`main.tex:75, 114, 204`) on a subset `X : Set Γ`,
defined as the induced subgraph `(fullCommutingGraph Γ).induce X`. -/
def subsetCommutingGraph (X : Set Γ) : SimpleGraph X :=
  (fullCommutingGraph Γ).induce X

variable (Γ) in
/-- Definitional expansion of `subsetCommutingGraph`. -/
lemma subsetCommutingGraph_def (X : Set Γ) :
    subsetCommutingGraph Γ X = (fullCommutingGraph Γ).induce X := by rfl

/-- Adjacency in `subsetCommutingGraph Γ X` (`CG(Γ, X)`). -/
@[simp, grind =]
theorem subsetCommutingGraph_adj {X : Set Γ} {a b : X} :
    (subsetCommutingGraph Γ X).Adj a b ↔ a ≠ b ∧ Commute a.1 b.1 := by
  simp [subsetCommutingGraph_def, fullCommutingGraph_adj, Subtype.ext_iff]

/-- Every central element `z ∈ Subgroup.center Γ` is adjacent in `CG(Γ)` to every `x ≠ z`. -/
theorem fullCommutingGraph_adj_of_mem_center {z x : Γ} (hz : z ∈ Subgroup.center Γ) (hxz : x ≠ z) :
    (fullCommutingGraph Γ).Adj x z :=
  fullCommutingGraph_adj.mpr ⟨hxz, Subgroup.mem_center_iff.mp hz x⟩

/-- In particular, `1 ∈ Γ` is adjacent in `CG(Γ)` to every non-identity element `x ≠ 1`. -/
theorem fullCommutingGraph_adj_one {x : Γ} (hx : x ≠ 1) :
    (fullCommutingGraph Γ).Adj x 1 :=
  fullCommutingGraph_adj_of_mem_center (Subgroup.one_mem _) hx

variable (Γ) in
/-- Section 2.3 (`main.tex:114`): The commuting graph `CG(Γ)` of any group `Γ` is connected. -/
theorem fullCommutingGraph_connected :
    (fullCommutingGraph Γ).Connected := by
  refine Connected.mk ?_
  intro u v
  by_cases hu : u = 1
  · subst hu
    by_cases hv : v = 1
    · subst hv; exact Reachable.refl 1
    · exact (fullCommutingGraph_adj_one hv).symm.reachable
  · by_cases hv : v = 1
    · subst hv; exact (fullCommutingGraph_adj_one hu).reachable
    · exact ((fullCommutingGraph_adj_one hu).reachable).trans
        (fullCommutingGraph_adj_one hv).symm.reachable

/-- Section 2.3 (`main.tex:124`): Every abelian subgroup `Λ` of `Γ` forms a clique in `CG(Γ)`. -/
theorem IsAbelianSubgroup.isClique_fullCommutingGraph {Λ : Subgroup Γ}
    (hΛ : IsAbelianSubgroup Λ) :
    (fullCommutingGraph Γ).IsClique (Λ : Set Γ) := by
  intro x hx y hy hxy
  exact fullCommutingGraph_adj.mpr ⟨hxy, isAbelianSubgroup_iff.mp hΛ hx hy⟩

/-- Section 2.3 (`main.tex:124`): Every maximal abelian subgroup `Λ` of `Γ` forms a maximal clique
in `CG(Γ)`. -/
theorem IsMaximalAbelianSubgroup.isMaximal_isClique_fullCommutingGraph {Λ : Subgroup Γ}
    (hΛ : IsMaximalAbelianSubgroup Λ) :
    Maximal (fullCommutingGraph Γ).IsClique (Λ : Set Γ) := by
  refine ⟨(isMaximalAbelianSubgroup_iff.mp hΛ).1.isClique_fullCommutingGraph,
    fun S hS hle g hg ↦ ?_⟩
  rw [SetLike.mem_coe, hΛ.mem_iff_forall_commute]
  intro x hx
  by_cases hgx : g = x
  · exact hgx ▸ Commute.refl x
  · exact (fullCommutingGraph_adj.mp (hS hg (hle hx) hgx)).2

/-- Section 2.3 (`main.tex:124`): The commuting graph `CG(Γ)` is a complete graph if and only if
`Γ` is abelian. -/
theorem fullCommutingGraph_eq_top_iff :
    fullCommutingGraph Γ = ⊤ ↔ IsMulCommutative Γ := by
  refine ⟨fun htop ↦ ⟨⟨fun a b ↦ ?_⟩⟩, fun hcomm ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; rfl
    · have hadj : (fullCommutingGraph Γ).Adj a b := by
        rw [htop]
        exact (top_adj a b).mpr hab
      exact (fullCommutingGraph_adj.mp hadj).2
  · ext a b
    simp only [fullCommutingGraph_adj, top_adj, and_iff_left_iff_imp]
    intro _
    exact hcomm.is_comm.comm a b

/-- Section 2.3 (`main.tex:124`): For a nontrivial group `Γ`, `rc(CG(Γ)) = 1` if and only if `Γ`
is abelian. -/
theorem rainbowConnectionNumber_fullCommutingGraph_eq_one_iff [Nontrivial Γ] :
    (fullCommutingGraph Γ).rainbowConnectionNumber = 1 ↔ IsMulCommutative Γ := by
  rw [(fullCommutingGraph Γ).rainbowConnectionNumber_eq_one_iff_of_nontrivial,
    fullCommutingGraph_eq_top_iff]

/-- Section 3 (`main.tex:133`): If `Γ` is a nonabelian group, then `CG(Γ)` is not a complete graph
and `2 ≤ rc(CG(Γ))`. -/
theorem two_le_rainbowConnectionNumber_fullCommutingGraph (hΓ : ¬ IsMulCommutative Γ) :
    2 ≤ (fullCommutingGraph Γ).rainbowConnectionNumber := by
  have : Nontrivial Γ := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hΓ ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
  have h1 : ¬ (fullCommutingGraph Γ).IsKRainbowConnected 1 := by
    rw [isKRainbowConnected_one_iff, fullCommutingGraph_eq_top_iff]
    exact hΓ
  exact add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected h1

/-- If `a` is an isolated involution of `Γ`, its only neighbor in `CG(Γ)` is `1`. -/
theorem IsIsolatedInvolution.fullCommutingGraph_adj_iff_eq_one {a : Γ}
    (ha : IsIsolatedInvolution a) {x : Γ} :
    (fullCommutingGraph Γ).Adj a x ↔ x = 1 := by
  rcases isIsolatedInvolution_iff.mp ha with ⟨hainv, haiso⟩
  rw [fullCommutingGraph_adj]
  refine ⟨fun ⟨hne, hcomm⟩ ↦ ?_, ?_⟩
  · by_contra hx1
    exact hne (haiso x hx1 hcomm).symm
  · rintro rfl
    exact ⟨hainv.ne_one, Commute.one_right a⟩

/-- An element `a ∈ Γ` has `1` as its unique neighbor in `CG(Γ)` if and only if `a` is an
isolated involution of `Γ`. -/
theorem unique_adj_one_fullCommutingGraph_iff_isIsolatedInvolution {a : Γ} :
    ((fullCommutingGraph Γ).Adj a 1 ∧ ∀ x : Γ, (fullCommutingGraph Γ).Adj a x → x = 1) ↔
      IsIsolatedInvolution a := by
  refine ⟨fun ⟨ha1, huniq⟩ ↦ ?_, fun ha ↦
    ⟨ha.fullCommutingGraph_adj_iff_eq_one.mpr rfl,
      fun x hx ↦ ha.fullCommutingGraph_adj_iff_eq_one.mp hx⟩⟩
  have hne1 : a ≠ 1 := (fullCommutingGraph_adj.mp ha1).1
  have hainv1 : a⁻¹ ≠ 1 := inv_ne_one.mpr hne1
  have hadj_inv : a⁻¹ = a := by
    by_contra hne_inv
    have hadj : (fullCommutingGraph Γ).Adj a a⁻¹ :=
      fullCommutingGraph_adj.mpr ⟨Ne.symm hne_inv, (Commute.refl a).inv_right⟩
    exact hainv1 (huniq a⁻¹ hadj)
  have hasq : a ^ 2 = 1 := by
    calc a ^ 2 = a * a := sq a
      _ = a * a⁻¹ := by rw [hadj_inv]
      _ = 1 := mul_inv_cancel a
  refine isIsolatedInvolution_iff.mpr
    ⟨Group.isInvolution_iff.mpr ⟨hasq, hne1⟩, fun b hb1 hcomm ↦ ?_⟩
  by_contra hba
  have hadj : (fullCommutingGraph Γ).Adj a b :=
    fullCommutingGraph_adj.mpr ⟨Ne.symm hba, hcomm⟩
  exact hb1 (huniq b hadj)

/-- Section 2.3 & Section 3 (`main.tex:124, 175, 324`): For any finite group `Γ`, the number of
isolated involutions (and hence the number of maximal abelian subgroups of order 2) is at most
`rc(CG(Γ))`. -/
theorem ncard_isolatedInvolutions_le_rainbowConnectionNumber [Finite Γ] :
    ((isolatedInvolutions Γ).ncard : ℕ∞) ≤ (fullCommutingGraph Γ).rainbowConnectionNumber := by
  refine ncard_le_rainbowConnectionNumber_of_unique_adj_of_finite (w := (1 : Γ)) ?_
  intro a ha
  have ha' : IsIsolatedInvolution a := mem_isolatedInvolutions_iff.mp ha
  exact ⟨ha'.fullCommutingGraph_adj_iff_eq_one.mpr rfl,
    fun z hz ↦ ha'.fullCommutingGraph_adj_iff_eq_one.mp hz⟩

/-- Section 3 (`main.tex:175, 324`): The number of maximal abelian subgroups of order 2 of a
finite group `Γ` is at most `rc(CG(Γ))`. -/
theorem ncard_maximalAbelianSubgroupsOfOrderTwo_le_rainbowConnectionNumber [Finite Γ] :
    ((maximalAbelianSubgroupsOfOrderTwo Γ).ncard : ℕ∞) ≤
      (fullCommutingGraph Γ).rainbowConnectionNumber := by
  rw [ncard_maximalAbelianSubgroupsOfOrderTwo_eq_ncard_isolatedInvolutions]
  exact ncard_isolatedInvolutions_le_rainbowConnectionNumber

end Group

end Papers.arxiv_2311_10308
