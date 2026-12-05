module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevil Anto, Manu Basavaraju, Suresh
   Manjanath Hegde, Shashanka Kulamarva, "Upper bounds on the acyclic chromatic index of
   degenerate graphs", arXiv:2305.01948, https://arxiv.org/abs/2305.01948, DOI:
   https://doi.org/10.1016/j.disc.2024.113898. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2305_01948.ColorValidity
public import Papers.arxiv_2305_01948.SpecialEdge
import Mathlib.Tactic.Linarith

/-!
# Local Neighborhood Sets and Counting Claims for `k`-Degenerate Graphs (`k ≥ 4`)

This module formalizes the local color sets around a deleted low-degree edge `s(x, y)` and proves
the validity and double-counting claims for `k`-degenerate finite simple graphs (`k ≥ 4`) under
standard Lean axioms:

- Palette size `kDegPaletteSize k Δ = ⌈((k + 1 : ℝ) / 2) * (Δ : ℝ)⌉₊ + 1` together with the exact
  integer identity `⌈((k + 1 : ℝ) / 2) * (Δ : ℝ)⌉₊ = ((k + 1) * Δ + 1) / 2`.
- Local vertex, edge, and color finsets around `s(x, y)` on a partial coloring `g`:
  `commonColorNeighbors` (`S`), `localEdgeFinset` (`E* \ {xy}`), `localEdgeColors` (`g(E*)`),
  `incidentUnionColors` (`C''`), `candidateColorFinset` (`C'`), `tailColorMultiplicity`, and
  `uniqueTailColors` (`C*`).
- Sufficiency of avoiding `localEdgeColors g x y` for acyclic edge extension, and consequences when
  no single-edge extension is acyclic.
- Lower bound `((k : ℝ) - 3) / 2 < #(commonColorNeighbors g x y)` and resulting upper bound
  `(#(incidentUnionColors g x y) : ℝ) ≤ G.maxDegree + k / 2 - 1 / 2`.
- Bipartite double-counting bound on `candidateColorFinset` and `uniqueTailColors` yielding
  `2 ≤ #(uniqueTailColors g x y)`.

## Main declarations

- `Papers.arxiv_2305_01948.kDegPaletteSize`,
  `Papers.arxiv_2305_01948.ceil_half_add_one_mul`,
  `Papers.arxiv_2305_01948.kDegPaletteSize_eq`.
- `Papers.arxiv_2305_01948.commonColorNeighbors`,
  `Papers.arxiv_2305_01948.localEdgeFinset`,
  `Papers.arxiv_2305_01948.localEdgeColors`,
  `Papers.arxiv_2305_01948.incidentUnionColors`,
  `Papers.arxiv_2305_01948.candidateColorFinset`,
  `Papers.arxiv_2305_01948.tailColorMultiplicity`,
  `Papers.arxiv_2305_01948.uniqueTailColors`.
- `Papers.arxiv_2305_01948.isAcyclicEdgeColoring_extendDelete_of_notMem_localEdgeColors`,
  `Papers.arxiv_2305_01948.sub_three_div_two_lt_card_commonColorNeighbors`,
  `Papers.arxiv_2305_01948.card_incidentUnionColors_le_real`,
  `Papers.arxiv_2305_01948.two_le_card_uniqueTailColors`.

## Source correspondence

Corresponds to `Degenerate.tex` (`arXiv:2305.01948`), Section 3
(`prf:ACIkdegThm`, lines 120–249):
- Palette size `p` (lines 122–124): `kDegPaletteSize`, `ceil_half_add_one_mul`.
- Sets `S`, `E*`, `g(E*)`, `C'`, `C''`, `C*` (lines 130–134, 188): `commonColorNeighbors`,
  `localEdgeFinset`, `localEdgeColors`, `candidateColorFinset`, `incidentUnionColors`,
  `uniqueTailColors`, `card_commonColorNeighbors_eq`, `localEdgeColors_eq`.
- `clm:ColorsNotInGTildeValid` (Claim 1, lines 136–144):
  `isAcyclicEdgeColoring_extendDelete_of_notMem_localEdgeColors`,
  `localEdgeColors_eq_univ_of_forall_not_extendDelete`,
  `mem_biUnion_commonColorNeighbors_of_mem_candidateColorFinset`.
- `clm:SHasAtLeastKByTwo` (Claim 2, lines 190–225):
  `sub_three_div_two_lt_card_commonColorNeighbors`,
  `sub_two_le_two_mul_card_commonColorNeighbors`,
  `card_incidentUnionColors_le_real`.
- `clm:TildeCAtLeast2` (Claim 3, lines 228–249):
  `card_uniqueTailColors_add_two_mul_sdiff_le`,
  `two_mul_card_candidateColorFinset_sub_le`,
  `two_le_card_uniqueTailColors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01948

open SimpleGraph
open scoped Finset

section PaletteSize

/-- Target palette size `⌈((k + 1) / 2) * Δ⌉₊ + 1` for acyclic edge colorings of `k`-degenerate
graphs (`k ≥ 4`) of maximum degree `Δ`. -/
noncomputable def kDegPaletteSize (k Δ : ℕ) : ℕ :=
  ⌈((k + 1 : ℝ) / 2) * (Δ : ℝ)⌉₊ + 1

/-- Definitional expansion of `kDegPaletteSize`. -/
theorem kDegPaletteSize_def (k Δ : ℕ) :
    kDegPaletteSize k Δ = ⌈((k + 1 : ℝ) / 2) * (Δ : ℝ)⌉₊ + 1 := by
  rfl

/-- Exact integer formula for `⌈((k + 1 : ℝ) / 2) * (Δ : ℝ)⌉₊`. -/
theorem ceil_half_add_one_mul (k Δ : ℕ) :
    ⌈((k + 1 : ℝ) / 2) * (Δ : ℝ)⌉₊ = ((k + 1) * Δ + 1) / 2 := by
  have hcast : ((k + 1 : ℝ) / 2) * (Δ : ℝ) = (((k + 1) * Δ : ℕ) : ℝ) / 2 := by
    push_cast
    ring
  rw [hcast]
  rcases Nat.even_or_odd ((k + 1) * Δ) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm' : (((k + 1) * Δ : ℕ) : ℝ) / 2 = (m : ℝ) := by
      rw [hm]
      push_cast
      ring
    rw [hm', Nat.ceil_natCast, hm]
    omega
  · rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      Nat.mul_div_right _ (by omega : 0 < 2)]
    refine (Nat.ceil_eq_iff (Nat.succ_ne_zero m)).mpr ⟨?_, ?_⟩ <;>
    · push_cast
      linarith

/-- Integer division expansion of `kDegPaletteSize k Δ`. -/
theorem kDegPaletteSize_eq (k Δ : ℕ) :
    kDegPaletteSize k Δ = ((k + 1) * Δ + 1) / 2 + 1 := by
  rw [kDegPaletteSize_def, ceil_half_add_one_mul]

/-- Lower bound `(k + 1) * Δ + 2 ≤ 2 * kDegPaletteSize k Δ`. -/
theorem two_mul_kDegPaletteSize_ge (k Δ : ℕ) :
    (k + 1) * Δ + 2 ≤ 2 * kDegPaletteSize k Δ := by
  rw [kDegPaletteSize_eq]
  omega

/-- `kDegPaletteSize k Δ` is monotone in `k`. -/
theorem kDegPaletteSize_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (Δ : ℕ) :
    kDegPaletteSize k₁ Δ ≤ kDegPaletteSize k₂ Δ := by
  simp only [kDegPaletteSize_eq]
  have hmul : (k₁ + 1) * Δ ≤ (k₂ + 1) * Δ := Nat.mul_le_mul_right Δ (by omega)
  omega

/-- `kDegPaletteSize k Δ` is monotone in `Δ`. -/
theorem kDegPaletteSize_mono_right (k : ℕ) {Δ₁ Δ₂ : ℕ} (hΔ : Δ₁ ≤ Δ₂) :
    kDegPaletteSize k Δ₁ ≤ kDegPaletteSize k Δ₂ := by
  simp only [kDegPaletteSize_eq]
  have hmul : (k + 1) * Δ₁ ≤ (k + 1) * Δ₂ := Nat.mul_le_mul_left (k + 1) hΔ
  omega

end PaletteSize

section LocalSets

variable {V α : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The finset `S` of `H`-neighbors `u` of `x` whose incident edge color `g(xu)` also appears at
`y`. -/
def commonColorNeighbors [DecidableEq α] (g : H.EdgeLabeling α) (x y : V) : Finset V :=
  (H.neighborFinset x).filter fun u ↦
    ∃ hxu : H.Adj x u, g.get x u hxu ∈ incidentColors g y

/-- Definitional expansion of `commonColorNeighbors`. -/
theorem commonColorNeighbors_def [DecidableEq α] (g : H.EdgeLabeling α) (x y : V) :
    commonColorNeighbors g x y =
      (H.neighborFinset x).filter fun u ↦
        ∃ hxu : H.Adj x u, g.get x u hxu ∈ incidentColors g y := by
  rfl

@[simp]
theorem mem_commonColorNeighbors [DecidableEq α] {g : H.EdgeLabeling α} {x y u : V} :
    u ∈ commonColorNeighbors g x y ↔
      ∃ (hxu : H.Adj x u) (v : V) (hyv : H.Adj y v), g.get x u hxu = g.get y v hyv := by
  simp only [commonColorNeighbors, Finset.mem_filter, mem_neighborFinset, mem_incidentColors]
  constructor
  · rintro ⟨_, hxu, v, hyv, hcol⟩
    exact ⟨hxu, v, hyv, hcol.symm⟩
  · rintro ⟨hxu, v, hyv, hcol⟩
    exact ⟨hxu, hxu, v, hyv, hcol.symm⟩

/-- Every vertex in `commonColorNeighbors g x y` belongs to `H.neighborFinset x`. -/
theorem commonColorNeighbors_subset_neighborFinset [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) :
    commonColorNeighbors g x y ⊆ H.neighborFinset x :=
  Finset.filter_subset _ _

/-- Every vertex `u ∈ commonColorNeighbors g x y` is adjacent to `x` in `H`. -/
theorem adj_of_mem_commonColorNeighbors [DecidableEq α] {g : H.EdgeLabeling α} {x y u : V}
    (hu : u ∈ commonColorNeighbors g x y) : H.Adj x u :=
  (H.mem_neighborFinset x u).mp (commonColorNeighbors_subset_neighborFinset g x y hu)

/-- For `u ∈ commonColorNeighbors g x y`, the edge color `g(xu)` lies in
`incidentColors g x ∩ incidentColors g y`. -/
theorem get_mem_incidentColors_inter_of_mem_commonColorNeighbors [DecidableEq α]
    {g : H.EdgeLabeling α} {x y u : V} (hu : u ∈ commonColorNeighbors g x y)
    (hxu : H.Adj x u) :
    g.get x u hxu ∈ incidentColors g x ∩ incidentColors g y := by
  obtain ⟨_, v, hyv, hcol⟩ := mem_commonColorNeighbors.mp hu
  exact Finset.mem_inter.mpr ⟨mem_incidentColors.mpr ⟨u, hxu, rfl⟩,
    mem_incidentColors.mpr ⟨v, hyv, hcol.symm⟩⟩

/-- In a proper edge coloring, `#(commonColorNeighbors g x y)` equals
`#(incidentColors g x ∩ incidentColors g y)`. -/
theorem card_commonColorNeighbors_eq [DecidableEq α] {g : H.EdgeLabeling α}
    (hg : H.IsProperEdgeColoring g) (x y : V) :
    #(commonColorNeighbors g x y) = #(incidentColors g x ∩ incidentColors g y) := by
  rw [commonColorNeighbors_def,
    card_filter_neighborFinset_eq_card_image hg x (· ∈ incidentColors g y),
    Finset.filter_mem_eq_inter]

/-- When `g` is proper and `¬ H.Adj x y`, `#(commonColorNeighbors g x y)` equals
`#(tailColors g x y ∩ tailColors g y x)`. -/
theorem card_commonColorNeighbors_eq_tailColors_inter [DecidableEq V] [DecidableEq α]
    {g : H.EdgeLabeling α} (hg : H.IsProperEdgeColoring g) {x y : V} (hxy : ¬ H.Adj x y) :
    #(commonColorNeighbors g x y) = #(tailColors g x y ∩ tailColors g y x) := by
  rw [card_commonColorNeighbors_eq hg, tailColors_eq_incidentColors_of_not_adj g hxy,
    tailColors_eq_incidentColors_of_not_adj g (fun h ↦ hxy h.symm), Finset.inter_comm]

/-- The finset of edges of `H` incident to at least one vertex in
`insert x (insert y (commonColorNeighbors g x y))`. -/
def localEdgeFinset [DecidableEq V] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) : Finset (Sym2 V) :=
  H.edgeFinset.filter fun e ↦
    ∃ w ∈ insert x (insert y (commonColorNeighbors g x y)), w ∈ e

/-- Definitional expansion of `localEdgeFinset`. -/
theorem localEdgeFinset_def [DecidableEq V] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) :
    localEdgeFinset g x y = H.edgeFinset.filter fun e ↦
      ∃ w ∈ insert x (insert y (commonColorNeighbors g x y)), w ∈ e := by
  rfl

@[simp]
theorem mem_localEdgeFinset [DecidableEq V] [DecidableEq α]
    {g : H.EdgeLabeling α} {x y : V} {e : Sym2 V} :
    e ∈ localEdgeFinset g x y ↔
      e ∈ H.edgeFinset ∧ ∃ w ∈ insert x (insert y (commonColorNeighbors g x y)), w ∈ e := by
  simp [localEdgeFinset]

/-- Every edge in `localEdgeFinset g x y` belongs to `H.edgeSet`. -/
theorem mem_edgeSet_of_mem_localEdgeFinset [DecidableEq V] [DecidableEq α]
    {g : H.EdgeLabeling α} {x y : V} {e : Sym2 V} (he : e ∈ localEdgeFinset g x y) :
    e ∈ H.edgeSet :=
  H.mem_edgeFinset.mp (mem_localEdgeFinset.mp he).1

/-- The finset `g(E*)` of colors appearing on `localEdgeFinset g x y` under `g`. -/
def localEdgeColors [DecidableEq V] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) : Finset α :=
  (localEdgeFinset g x y).attach.image fun ⟨e, he⟩ ↦
    g ⟨e, mem_edgeSet_of_mem_localEdgeFinset he⟩

/-- Definitional expansion of `localEdgeColors`. -/
theorem localEdgeColors_def [DecidableEq V] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) :
    localEdgeColors g x y = (localEdgeFinset g x y).attach.image fun ⟨e, he⟩ ↦
      g ⟨e, mem_edgeSet_of_mem_localEdgeFinset he⟩ := by
  rfl

@[simp]
theorem mem_localEdgeColors [DecidableEq V] [DecidableEq α]
    {g : H.EdgeLabeling α} {x y : V} {c : α} :
    c ∈ localEdgeColors g x y ↔
      ∃ (e : Sym2 V) (he : e ∈ H.edgeSet),
        (∃ w ∈ insert x (insert y (commonColorNeighbors g x y)), w ∈ e) ∧ g ⟨e, he⟩ = c := by
  simp only [localEdgeColors, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    mem_localEdgeFinset, mem_edgeFinset]
  exact ⟨fun ⟨e, ⟨he, hw⟩, hc⟩ ↦ ⟨e, he, hw, hc⟩, fun ⟨e, he, hw, hc⟩ ↦ ⟨e, ⟨he, hw⟩, hc⟩⟩

/-- Decomposition of `localEdgeColors g x y` into colors incident to `y`, colors incident to `x`,
and tail colors at `commonColorNeighbors g x y`. -/
theorem localEdgeColors_eq [DecidableEq V] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) :
    localEdgeColors g x y =
      incidentColors g y ∪ incidentColors g x ∪
        (commonColorNeighbors g x y).biUnion (tailColors g x) := by
  ext c
  simp only [mem_localEdgeColors, Finset.mem_union, Finset.mem_biUnion, mem_incidentColors,
    mem_tailColors, Finset.mem_insert]
  constructor
  · rintro ⟨e, he, ⟨w, hw, hwe⟩, rfl⟩
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hwe
    have hwz : H.Adj w z := he
    rcases hw with rfl | rfl | hwS
    · exact Or.inl (Or.inr ⟨z, hwz, rfl⟩)
    · exact Or.inl (Or.inl ⟨z, hwz, rfl⟩)
    · by_cases hzx : z = x
      · subst hzx
        exact Or.inl (Or.inr ⟨w, hwz.symm, (g.get_comm z w hwz).symm⟩)
      · exact Or.inr ⟨w, hwS, z, hwz, hzx, rfl⟩
  · rintro ((⟨z, hyz, rfl⟩ | ⟨z, hxz, rfl⟩) | ⟨u, huS, z, huz, hzx, rfl⟩)
    · exact ⟨s(y, z), hyz, ⟨y, Or.inr (Or.inl rfl), Sym2.mem_mk_left y z⟩, rfl⟩
    · exact ⟨s(x, z), hxz, ⟨x, Or.inl rfl, Sym2.mem_mk_left x z⟩, rfl⟩
    · exact ⟨s(u, z), huz, ⟨u, Or.inr (Or.inr huS), Sym2.mem_mk_left u z⟩, rfl⟩

/-- The finset `C''` of colors incident to either `y` or `x` in `g`. -/
def incidentUnionColors [DecidableEq α] (g : H.EdgeLabeling α) (x y : V) : Finset α :=
  incidentColors g y ∪ incidentColors g x

/-- Definitional expansion of `incidentUnionColors`. -/
theorem incidentUnionColors_def [DecidableEq α] (g : H.EdgeLabeling α) (x y : V) :
    incidentUnionColors g x y = incidentColors g y ∪ incidentColors g x := by
  rfl

@[simp]
theorem mem_incidentUnionColors [DecidableEq α] {g : H.EdgeLabeling α} {x y : V} {c : α} :
    c ∈ incidentUnionColors g x y ↔ c ∈ incidentColors g y ∨ c ∈ incidentColors g x := by
  simp [incidentUnionColors]

/-- When `¬ H.Adj x y`, `incidentUnionColors g x y = tailColors g x y ∪ tailColors g y x`. -/
theorem incidentUnionColors_eq_tailColors_union [DecidableEq V] [DecidableEq α]
    (g : H.EdgeLabeling α) {x y : V} (hxy : ¬ H.Adj x y) :
    incidentUnionColors g x y = tailColors g x y ∪ tailColors g y x := by
  rw [incidentUnionColors_def, tailColors_eq_incidentColors_of_not_adj g hxy,
    tailColors_eq_incidentColors_of_not_adj g (fun h ↦ hxy h.symm)]

/-- The finset `C'` of candidate colors for `s(x, y)` in a finite palette `α`. -/
def candidateColorFinset [Fintype α] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) : Finset α :=
  Finset.univ \ incidentUnionColors g x y

/-- Definitional expansion of `candidateColorFinset`. -/
theorem candidateColorFinset_def [Fintype α] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) :
    candidateColorFinset g x y = Finset.univ \ incidentUnionColors g x y := by
  rfl

@[simp]
theorem mem_candidateColorFinset [Fintype α] [DecidableEq α]
    {g : H.EdgeLabeling α} {x y : V} {c : α} :
    c ∈ candidateColorFinset g x y ↔ c ∉ incidentColors g x ∧ c ∉ incidentColors g y := by
  simp only [candidateColorFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_incidentUnionColors, not_or, and_comm]

/-- Membership in `candidateColorFinset g x y` coincides with `IsCandidateColor g x y c`. -/
theorem mem_candidateColorFinset_iff_isCandidateColor [Fintype α] [DecidableEq α]
    {g : H.EdgeLabeling α} {x y : V} {c : α} :
    c ∈ candidateColorFinset g x y ↔ IsCandidateColor g x y c := by
  simp

/-- `candidateColorFinset` and `incidentUnionColors` partition `Finset.univ`. -/
theorem candidateColorFinset_union_incidentUnionColors [Fintype α] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) :
    candidateColorFinset g x y ∪ incidentUnionColors g x y = Finset.univ := by
  rw [candidateColorFinset_def, Finset.sdiff_union_self_eq_union]
  exact Finset.union_eq_left.mpr (Finset.subset_univ _)

/-- `#(candidateColorFinset g x y ∪ incidentUnionColors g x y) = Fintype.card α`. -/
theorem card_candidateColorFinset_union_incidentUnionColors [Fintype α] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) :
    #(candidateColorFinset g x y ∪ incidentUnionColors g x y) = Fintype.card α := by
  rw [candidateColorFinset_union_incidentUnionColors, Finset.card_univ]

/-- `#(candidateColorFinset g x y) + #(incidentUnionColors g x y) = Fintype.card α`. -/
theorem card_candidateColorFinset_add_card_incidentUnionColors [Fintype α] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) :
    #(candidateColorFinset g x y) + #(incidentUnionColors g x y) = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint
    (by rw [candidateColorFinset_def]; exact disjoint_sdiff_self_left),
    card_candidateColorFinset_union_incidentUnionColors]

/-- Number of `H`-neighbors `u` of `x` such that color `γ` lies in `tailColors g x u`. -/
def tailColorMultiplicity [DecidableEq V] [DecidableEq α]
    (g : H.EdgeLabeling α) (x : V) (γ : α) : ℕ :=
  #((H.neighborFinset x).filter fun u ↦ γ ∈ tailColors g x u)

/-- Definitional expansion of `tailColorMultiplicity`. -/
theorem tailColorMultiplicity_def [DecidableEq V] [DecidableEq α]
    (g : H.EdgeLabeling α) (x : V) (γ : α) :
    tailColorMultiplicity g x γ =
      #((H.neighborFinset x).filter fun u ↦ γ ∈ tailColors g x u) := by
  rfl

/-- The finset `C*` of candidate colors appearing in `tailColors g x u` for a unique neighbor `u`
of `x` in `H`. -/
def uniqueTailColors [DecidableEq V] [Fintype α] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) : Finset α :=
  (candidateColorFinset g x y).filter fun γ ↦ tailColorMultiplicity g x γ = 1

/-- Definitional expansion of `uniqueTailColors`. -/
theorem uniqueTailColors_def [DecidableEq V] [Fintype α] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) :
    uniqueTailColors g x y =
      (candidateColorFinset g x y).filter fun γ ↦ tailColorMultiplicity g x γ = 1 := by
  rfl

@[simp]
theorem mem_uniqueTailColors [DecidableEq V] [Fintype α] [DecidableEq α]
    {g : H.EdgeLabeling α} {x y : V} {γ : α} :
    γ ∈ uniqueTailColors g x y ↔
      γ ∈ candidateColorFinset g x y ∧ tailColorMultiplicity g x γ = 1 := by
  simp [uniqueTailColors]

/-- `uniqueTailColors g x y` is a subset of `candidateColorFinset g x y`. -/
theorem uniqueTailColors_subset_candidateColorFinset [DecidableEq V] [Fintype α] [DecidableEq α]
    (g : H.EdgeLabeling α) (x y : V) :
    uniqueTailColors g x y ⊆ candidateColorFinset g x y :=
  Finset.filter_subset _ _

/-- If `γ ∈ uniqueTailColors g x y` lies in `tailColors g x u` for `u ∈ H.neighborFinset x`, then
`γ ∉ tailColors g x v` for every neighbor `v ≠ u` of `x`. -/
theorem notMem_tailColors_of_mem_uniqueTailColors [DecidableEq V] [Fintype α] [DecidableEq α]
    {g : H.EdgeLabeling α} {x y u v : V} {γ : α}
    (hγ : γ ∈ uniqueTailColors g x y) (hu : H.Adj x u) (hγu : γ ∈ tailColors g x u)
    (hv : H.Adj x v) (hvu : v ≠ u) : γ ∉ tailColors g x v := by
  intro hγv
  have hmult : tailColorMultiplicity g x γ = 1 := (mem_uniqueTailColors.mp hγ).2
  rw [tailColorMultiplicity_def, Finset.card_eq_one] at hmult
  obtain ⟨w, hw⟩ := hmult
  have hu_mem : u ∈ ({w} : Finset V) :=
    hw ▸ Finset.mem_filter.mpr ⟨(H.mem_neighborFinset x u).mpr hu, hγu⟩
  have hv_mem : v ∈ ({w} : Finset V) :=
    hw ▸ Finset.mem_filter.mpr ⟨(H.mem_neighborFinset x v).mpr hv, hγv⟩
  exact hvu ((Finset.mem_singleton.mp hv_mem).trans (Finset.mem_singleton.mp hu_mem).symm)

/-- Bipartite double counting of incidences `(u, γ) ∈ U ×ˢ T` with `γ ∈ tailColors g x u`. -/
theorem sum_card_filter_tailColors_le [DecidableEq V] [DecidableEq α]
    (g : H.EdgeLabeling α) (x : V) (U : Finset V) (T : Finset α) {B : ℕ}
    (hB : ∀ u ∈ U, #(tailColors g x u) ≤ B) :
    ∑ γ ∈ T, #(U.filter fun u ↦ γ ∈ tailColors g x u) ≤ #U * B := by
  have hswap : ∑ γ ∈ T, #(U.filter fun u ↦ γ ∈ tailColors g x u) =
      ∑ u ∈ U, #(T.filter fun γ ↦ γ ∈ tailColors g x u) := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ u ∈ U, #(T.filter fun γ ↦ γ ∈ tailColors g x u)
      ≤ ∑ u ∈ U, #(tailColors g x u) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.card_le_card fun γ hγ ↦ ?_
        exact (Finset.mem_filter.mp hγ).2
    _ ≤ ∑ _u ∈ U, B := Finset.sum_le_sum hB
    _ = #U * B := by simp

end LocalSets

section KDegenerateClaims

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On `G' = G.deleteEdges {s(x, y)}`, `G'.degree x ≤ k - 1` whenever `G.Adj x y` and
`G.degree x ≤ k`. -/
theorem degree_deleteEdges_le_sub_one_of_le {x y : V} {k : ℕ}
    (hxy : G.Adj x y) (hx : G.degree x ≤ k) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).degree x ≤ k - 1 := by
  have hdeg := degree_deleteEdges_singleton_left hxy
  omega

/-- On `G' = G.deleteEdges {s(x, y)}`, `G'.degree y ≤ G.maxDegree - 1` whenever `G.Adj x y`. -/
theorem degree_deleteEdges_right_le_maxDegree_sub_one {x y : V} (hxy : G.Adj x y) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).degree y ≤ G.maxDegree - 1 := by
  have hdeg := degree_deleteEdges_singleton_right hxy
  have hle := G.degree_le_maxDegree y
  omega

/-- On `G' = G.deleteEdges {s(x, y)}`, `#(tailColors g x u) ≤ G.maxDegree - 1` for every `G'`-edge
`x ~ u`. -/
theorem card_tailColors_deleteEdges_le_maxDegree_sub_one {x y u : V}
    (g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α)
    (hxu : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x u) :
    #(tailColors g x u) ≤ G.maxDegree - 1 := by
  have hcard := card_tailColors_le_degree_sub_one g hxu
  have hdeg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).degree u ≤ G.maxDegree :=
    ((G.deleteEdges ({s(x, y)} : Set (Sym2 V))).degree_le_maxDegree u).trans
      (maxDegree_deleteEdges_singleton_le x y)
  omega

/-- Any color outside `localEdgeColors g x y` extends `g` on `s(x, y)` to an acyclic edge coloring
of `G`. -/
theorem isAcyclicEdgeColoring_extendDelete_of_notMem_localEdgeColors {x y : V} (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    {c : α} (hc : c ∉ localEdgeColors g x y) :
    G.IsAcyclicEdgeColoring (extendDelete g c) := by
  rw [localEdgeColors_eq] at hc
  simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hc
  obtain ⟨⟨hcy, hcx⟩, hS⟩ := hc
  rcases isAcyclicEdgeColoring_extendDelete_or_exists_criticalPath hxy hg hcx hcy with
    hac | ⟨β, hβ, hcrit⟩
  · exact hac
  · have hnot_adj : ¬ (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x y := by
      simp [deleteEdges_adj]
    obtain ⟨x', hx', hcol_x', hc_tail⟩ :=
      hcrit.mem_tailColors hg.isProperEdgeColoring hnot_adj
    obtain ⟨y', hy', hcol_y'⟩ := mem_incidentColors.mp (Finset.mem_inter.mp hβ).2
    have hx'S : x' ∈ commonColorNeighbors g x y :=
      mem_commonColorNeighbors.mpr ⟨hx', y', hy', hcol_x'.trans hcol_y'.symm⟩
    exact (hS x' hx'S hc_tail).elim

section FinitePalette

variable [Fintype α]

/-- If no color in `α` extends `g` acyclically to `G`, then `localEdgeColors g x y` exhausts the
entire palette `Finset.univ`. -/
theorem localEdgeColors_eq_univ_of_forall_not_extendDelete {x y : V} (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    localEdgeColors g x y = Finset.univ := by
  ext c
  refine ⟨fun _ ↦ Finset.mem_univ c, fun _ ↦ ?_⟩
  by_contra hc
  exact hno c (isAcyclicEdgeColoring_extendDelete_of_notMem_localEdgeColors hxy hg hc)

/-- Under non-extendability, `#(localEdgeColors g x y) = Fintype.card α`. -/
theorem card_localEdgeColors_eq_of_forall_not_extendDelete {x y : V} (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    #(localEdgeColors g x y) = Fintype.card α := by
  rw [localEdgeColors_eq_univ_of_forall_not_extendDelete hxy hg hno, Finset.card_univ]

/-- Under non-extendability, every candidate color `γ ∈ candidateColorFinset g x y` appears in
`tailColors g x u` for some `u ∈ commonColorNeighbors g x y`. -/
theorem mem_biUnion_commonColorNeighbors_of_mem_candidateColorFinset {x y : V} (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c))
    {γ : α} (hγ : γ ∈ candidateColorFinset g x y) :
    γ ∈ (commonColorNeighbors g x y).biUnion (tailColors g x) := by
  obtain ⟨hγx, hγy⟩ := mem_candidateColorFinset.mp hγ
  have hmem : γ ∈ localEdgeColors g x y := by
    rw [localEdgeColors_eq_univ_of_forall_not_extendDelete hxy hg hno]
    exact Finset.mem_univ γ
  rw [localEdgeColors_eq] at hmem
  rcases Finset.mem_union.mp hmem with hinc | hbi
  · rcases Finset.mem_union.mp hinc with hy | hx
    · exact (hγy hy).elim
    · exact (hγx hx).elim
  · exact hbi

/-- Under non-extendability, every candidate color has positive `tailColorMultiplicity`. -/
theorem one_le_tailColorMultiplicity_of_mem_candidateColorFinset {x y : V} (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c))
    {γ : α} (hγ : γ ∈ candidateColorFinset g x y) :
    1 ≤ tailColorMultiplicity g x γ := by
  obtain ⟨u, huS, hγu⟩ := Finset.mem_biUnion.mp
    (mem_biUnion_commonColorNeighbors_of_mem_candidateColorFinset hxy hg hno hγ)
  rw [tailColorMultiplicity_def]
  exact Finset.card_pos.mpr
    ⟨u, Finset.mem_filter.mpr ⟨commonColorNeighbors_subset_neighborFinset g x y huS, hγu⟩⟩

/-- Under non-extendability, the unique neighbor witnessing `γ ∈ uniqueTailColors g x y` belongs to
`commonColorNeighbors g x y`. -/
theorem exists_mem_commonColorNeighbors_of_mem_uniqueTailColors {x y : V} (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c))
    {γ : α} (hγ : γ ∈ uniqueTailColors g x y) :
    ∃ u ∈ commonColorNeighbors g x y, γ ∈ tailColors g x u := by
  exact Finset.mem_biUnion.mp (mem_biUnion_commonColorNeighbors_of_mem_candidateColorFinset
    hxy hg hno (uniqueTailColors_subset_candidateColorFinset g x y hγ))

/-- If `η ∈ uniqueTailColors g x y` lies in `tailColors g x u` for `hu : G'.Adj x u` and
`extendDelete g η` is not acyclic, then there is a `(g(xu), η, xy)`-critical path in `G'`. -/
theorem hasCriticalPath_of_mem_uniqueTailColors {x y u : V} (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    {η : α} (hη : η ∈ uniqueTailColors g x y)
    (hu : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x u)
    (hηu : η ∈ tailColors g x u)
    (hnot : ¬ G.IsAcyclicEdgeColoring (extendDelete g η)) :
    HasCriticalPath g (g.get x u hu) η x y := by
  obtain ⟨hηx, hηy⟩ :=
    mem_candidateColorFinset.mp (uniqueTailColors_subset_candidateColorFinset g x y hη)
  rcases isAcyclicEdgeColoring_extendDelete_or_exists_criticalPath hxy hg hηx hηy with
    hac | ⟨θ, _, hcrit⟩
  · exact (hnot hac).elim
  · have hnot_adj : ¬ (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x y := by
      simp [deleteEdges_adj]
    obtain ⟨u', hu', hcol, hηu'⟩ := hcrit.mem_tailColors hg.isProperEdgeColoring hnot_adj
    have hu'_eq : u' = u := by
      by_contra hne
      exact notMem_tailColors_of_mem_uniqueTailColors hη hu hηu hu' hne hηu'
    subst hu'_eq
    rwa [hcol]

/-- Integer form of the lower bound on `#(commonColorNeighbors g x y)`:
`k - 2 ≤ 2 * #(commonColorNeighbors g x y)`. -/
theorem sub_two_le_two_mul_card_commonColorNeighbors {x y : V} {k : ℕ}
    (hk : 4 ≤ k) (hkΔ : k ≤ G.maxDegree) (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hp : Fintype.card α = kDegPaletteSize k G.maxDegree)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    k - 2 ≤ 2 * #(commonColorNeighbors g x y) := by
  set Δ := G.maxDegree
  set q := #(commonColorNeighbors g x y)
  by_contra hlt
  have h2q : 2 * q + 3 ≤ k := by omega
  have hcard_x : #(incidentColors g x) ≤ k - 1 :=
    (card_incidentColors_le_degree g x).trans (degree_deleteEdges_le_sub_one_of_le hxy hx)
  have hcard_y : #(incidentColors g y) ≤ Δ - 1 :=
    (card_incidentColors_le_degree g y).trans (degree_deleteEdges_right_le_maxDegree_sub_one hxy)
  have hq_eq : q = #(incidentColors g y ∩ incidentColors g x) := by
    rw [Finset.inter_comm]
    exact card_commonColorNeighbors_eq hg.isProperEdgeColoring x y
  have hC''_add : #(incidentUnionColors g x y) + q ≤ (Δ - 1) + (k - 1) := by
    rw [incidentUnionColors_def, hq_eq, Finset.card_union_add_card_inter]
    exact Nat.add_le_add hcard_y hcard_x
  have hC'_sub : candidateColorFinset g x y ⊆
      (commonColorNeighbors g x y).biUnion (tailColors g x) :=
    fun _ hγ ↦ mem_biUnion_commonColorNeighbors_of_mem_candidateColorFinset hxy hg hno hγ
  have hC'_le : #(candidateColorFinset g x y) ≤ q * (Δ - 1) := by
    calc #(candidateColorFinset g x y)
        ≤ #((commonColorNeighbors g x y).biUnion (tailColors g x)) :=
          Finset.card_le_card hC'_sub
      _ ≤ ∑ u ∈ commonColorNeighbors g x y, #(tailColors g x u) := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ commonColorNeighbors g x y, (Δ - 1) :=
          Finset.sum_le_sum fun u hu ↦
            card_tailColors_deleteEdges_le_maxDegree_sub_one g (adj_of_mem_commonColorNeighbors hu)
      _ = q * (Δ - 1) := by simp [q]
  have hp_add : Fintype.card α + 2 * q ≤ (q + 1) * Δ + k - 2 := by
    have hsum_α := card_candidateColorFinset_add_card_incidentUnionColors g x y
    have hqΔ : q * (Δ - 1) + q = q * Δ := by
      rcases Δ with _ | d
      · omega
      · simp [Nat.mul_succ]
    have h1 : (q + 1) * Δ = q * Δ + Δ := Nat.add_one_mul q Δ
    omega
  have hp_lower : (k + 1) * Δ + 2 ≤ 2 * Fintype.card α := by
    rw [hp]
    exact two_mul_kDegPaletteSize_ge k Δ
  have hmul_q : (2 * q + 2) * Δ ≤ (k - 1) * Δ := Nat.mul_le_mul_right Δ (by omega)
  have h2_eq : 2 * ((q + 1) * Δ) = (2 * q + 2) * Δ := by ring
  have hk1_eq : (k - 1) * Δ + 2 * Δ = (k + 1) * Δ := by
    rcases k with _ | k'
    · omega
    · simp only [Nat.add_sub_cancel]
      ring
  omega

/-- Lower bound `((k : ℝ) - 3) / 2 < #(commonColorNeighbors g x y)`. -/
theorem sub_three_div_two_lt_card_commonColorNeighbors {x y : V} {k : ℕ}
    (hk : 4 ≤ k) (hkΔ : k ≤ G.maxDegree) (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hp : Fintype.card α = kDegPaletteSize k G.maxDegree)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    ((k : ℝ) - 3) / 2 < (#(commonColorNeighbors g x y) : ℝ) := by
  have h := sub_two_le_two_mul_card_commonColorNeighbors hk hkΔ hxy hx hg hp hno
  have hlt_nat : k - 3 < 2 * #(commonColorNeighbors g x y) := by omega
  have hcast : ((k : ℝ) - 3) < 2 * (#(commonColorNeighbors g x y) : ℝ) := by
    have hk3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ k)]
      norm_num
    have hlt_real : ((k - 3 : ℕ) : ℝ) < ((2 * #(commonColorNeighbors g x y) : ℕ) : ℝ) := by
      exact_mod_cast hlt_nat
    push_cast at hlt_real
    linarith
  linarith

/-- Integer upper bound `2 * #(incidentUnionColors g x y) ≤ 2 * G.maxDegree + k - 1`. -/
theorem two_mul_card_incidentUnionColors_le {x y : V} {k : ℕ}
    (hk : 4 ≤ k) (hkΔ : k ≤ G.maxDegree) (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hp : Fintype.card α = kDegPaletteSize k G.maxDegree)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    2 * #(incidentUnionColors g x y) ≤ 2 * G.maxDegree + k - 1 := by
  have hq := sub_two_le_two_mul_card_commonColorNeighbors hk hkΔ hxy hx hg hp hno
  have hcard_x : #(incidentColors g x) ≤ k - 1 :=
    (card_incidentColors_le_degree g x).trans (degree_deleteEdges_le_sub_one_of_le hxy hx)
  have hcard_y : #(incidentColors g y) ≤ G.maxDegree - 1 :=
    (card_incidentColors_le_degree g y).trans (degree_deleteEdges_right_le_maxDegree_sub_one hxy)
  have hq_eq : #(commonColorNeighbors g x y) = #(incidentColors g y ∩ incidentColors g x) := by
    rw [Finset.inter_comm]
    exact card_commonColorNeighbors_eq hg.isProperEdgeColoring x y
  have hC''_add : #(incidentUnionColors g x y) + #(commonColorNeighbors g x y) ≤
      (G.maxDegree - 1) + (k - 1) := by
    rw [incidentUnionColors_def, hq_eq, Finset.card_union_add_card_inter]
    exact Nat.add_le_add hcard_y hcard_x
  omega

/-- Real upper bound `(#(incidentUnionColors g x y) : ℝ) ≤ G.maxDegree + k / 2 - 1 / 2`. -/
theorem card_incidentUnionColors_le_real {x y : V} {k : ℕ}
    (hk : 4 ≤ k) (hkΔ : k ≤ G.maxDegree) (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hp : Fintype.card α = kDegPaletteSize k G.maxDegree)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    (#(incidentUnionColors g x y) : ℝ) ≤ (G.maxDegree : ℝ) + (k : ℝ) / 2 - 1 / 2 := by
  have h := two_mul_card_incidentUnionColors_le hk hkΔ hxy hx hg hp hno
  have hcast : ((2 * #(incidentUnionColors g x y) : ℕ) : ℝ) ≤
      ((2 * G.maxDegree + k - 1 : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * G.maxDegree + k)] at hcast
  push_cast at hcast
  linarith

/-- Bipartite double counting on `candidateColorFinset g x y`: colors in `uniqueTailColors` appear
once, and all remaining candidate colors appear at least twice across `N_{G'}(x)`. -/
theorem card_uniqueTailColors_add_two_mul_sdiff_le {x y : V} {k : ℕ}
    (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    #(uniqueTailColors g x y) + 2 * #(candidateColorFinset g x y \ uniqueTailColors g x y) ≤
      (k - 1) * (G.maxDegree - 1) := by
  let G' := G.deleteEdges ({s(x, y)} : Set (Sym2 V))
  let C' := candidateColorFinset g x y
  let Cstar := uniqueTailColors g x y
  have hpart : Cstar ∪ (C' \ Cstar) = C' :=
    Finset.union_sdiff_of_subset (uniqueTailColors_subset_candidateColorFinset g x y)
  have hdisj : Disjoint Cstar (C' \ Cstar) := disjoint_sdiff_self_right
  have hsum_low : #Cstar + 2 * #(C' \ Cstar) ≤ ∑ γ ∈ C', tailColorMultiplicity g x γ := by
    conv_rhs => rw [← hpart, Finset.sum_union hdisj]
    have h1 : #Cstar ≤ ∑ γ ∈ Cstar, tailColorMultiplicity g x γ := by
      calc #Cstar = ∑ _γ ∈ Cstar, 1 := by simp
        _ ≤ ∑ γ ∈ Cstar, tailColorMultiplicity g x γ :=
            Finset.sum_le_sum fun γ hγ ↦ le_of_eq (mem_uniqueTailColors.mp hγ).2.symm
    have h2 : 2 * #(C' \ Cstar) ≤ ∑ γ ∈ C' \ Cstar, tailColorMultiplicity g x γ := by
      calc 2 * #(C' \ Cstar) = ∑ _γ ∈ C' \ Cstar, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ γ ∈ C' \ Cstar, tailColorMultiplicity g x γ := by
            refine Finset.sum_le_sum fun γ hγ ↦ ?_
            obtain ⟨hγC', hγnot⟩ := Finset.mem_sdiff.mp hγ
            have hge1 := one_le_tailColorMultiplicity_of_mem_candidateColorFinset hxy hg hno hγC'
            have hne1 : tailColorMultiplicity g x γ ≠ 1 :=
              fun heq ↦ hγnot (mem_uniqueTailColors.mpr ⟨hγC', heq⟩)
            omega
    exact Nat.add_le_add h1 h2
  have hsum_up : ∑ γ ∈ C', tailColorMultiplicity g x γ ≤ (k - 1) * (G.maxDegree - 1) := by
    simp only [tailColorMultiplicity_def]
    calc ∑ γ ∈ C', #((G'.neighborFinset x).filter fun u ↦ γ ∈ tailColors g x u)
        ≤ #(G'.neighborFinset x) * (G.maxDegree - 1) :=
          sum_card_filter_tailColors_le g x (G'.neighborFinset x) C' fun u hu ↦
            card_tailColors_deleteEdges_le_maxDegree_sub_one g ((G'.mem_neighborFinset x u).mp hu)
      _ ≤ (k - 1) * (G.maxDegree - 1) := by
          rw [card_neighborFinset_eq_degree]
          exact Nat.mul_le_mul_right _ (degree_deleteEdges_le_sub_one_of_le hxy hx)
  exact hsum_low.trans hsum_up

/-- Equivalent form `2 * #(candidateColorFinset g x y) - #(uniqueTailColors g x y) ≤
(k - 1) * (G.maxDegree - 1)`. -/
theorem two_mul_card_candidateColorFinset_sub_le {x y : V} {k : ℕ}
    (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    2 * #(candidateColorFinset g x y) - #(uniqueTailColors g x y) ≤
      (k - 1) * (G.maxDegree - 1) := by
  have h := card_uniqueTailColors_add_two_mul_sdiff_le hxy hx hg hno
  have hcard : #(candidateColorFinset g x y \ uniqueTailColors g x y) + #(uniqueTailColors g x y) =
      #(candidateColorFinset g x y) :=
    Finset.card_sdiff_add_card_eq_card (uniqueTailColors_subset_candidateColorFinset g x y)
  omega

/-- At least two candidate colors have multiplicity `1` across `N_{G'}(x)`:
`2 ≤ #(uniqueTailColors g x y)`. -/
theorem two_le_card_uniqueTailColors {x y : V} {k : ℕ}
    (hk : 4 ≤ k) (hkΔ : k ≤ G.maxDegree) (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hp : Fintype.card α = kDegPaletteSize k G.maxDegree)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    2 ≤ #(uniqueTailColors g x y) := by
  have h1 := card_uniqueTailColors_add_two_mul_sdiff_le hxy hx hg hno
  have h2 : #(candidateColorFinset g x y \ uniqueTailColors g x y) + #(uniqueTailColors g x y) =
      #(candidateColorFinset g x y) :=
    Finset.card_sdiff_add_card_eq_card (uniqueTailColors_subset_candidateColorFinset g x y)
  have hC' : 2 * #(candidateColorFinset g x y) ≤
      (k - 1) * (G.maxDegree - 1) + #(uniqueTailColors g x y) := by
    omega
  have hC'' : 2 * #(incidentUnionColors g x y) ≤ 2 * G.maxDegree + k - 1 :=
    two_mul_card_incidentUnionColors_le hk hkΔ hxy hx hg hp hno
  have hsum : 2 * Fintype.card α =
      2 * #(candidateColorFinset g x y) + 2 * #(incidentUnionColors g x y) := by
    rw [← card_candidateColorFinset_add_card_incidentUnionColors g x y, Nat.mul_add]
  have hp_low : (k + 1) * G.maxDegree + 2 ≤ 2 * Fintype.card α := by
    rw [hp]
    exact two_mul_kDegPaletteSize_ge k G.maxDegree
  have halg : (k - 1) * (G.maxDegree - 1) + (2 * G.maxDegree + k - 1) = (k + 1) * G.maxDegree := by
    set Δ := G.maxDegree
    rcases k with _ | k'
    · omega
    · rcases Δ with _ | d'
      · omega
      · simp only [Nat.add_sub_cancel]
        calc k' * d' + (2 * (d' + 1) + (k' + 1) - 1)
            = k' * d' + 2 * d' + k' + 2 := by omega
          _ = (k' + 1 + 1) * (d' + 1) := by ring
  omega

end FinitePalette

end KDegenerateClaims

end Papers.arxiv_2305_01948
