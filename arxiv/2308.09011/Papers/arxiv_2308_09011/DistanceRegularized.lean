module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernández, Marija Maksimović, Sanja
   Rukavina, "Characterizing bipartite distance-regularized graphs with vertices of eccentricity
   4", arXiv:2308.09011, https://arxiv.org/abs/2308.09011. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Distance-Regularized, Bipartite Distance-Regularized, and Distance-Semiregular Graphs

This module formalizes the foundational definitions and structural uniformity theorems for
distance-regularized, bipartite distance-regularized, and distance-semiregular simple graphs from
Sections 1–2 of Fernández, Maksimović, and Rukavina (`arXiv:2308.09011`):

1. **Core predicates and local intersection parameters**: `eccentVal`, `bParam`, `cParam`,
   `IsDistanceRegularizedAt`, `IsDistanceRegularized`, `IsBipartitePartition`,
   `IsBipartiteDistanceRegularized`, and `IsDistanceSemiregular`.
2. **Bipartite parity and local sphere laws**: walk-length parity on `(Y, Y')`, vanishing of
   same-sphere neighbor counts $a_i(x, y) = 0$, local degree sums $c_i(x) + b_i(x)$, boundary
   values ($c_0 = 0$, $b_0 = \deg(x)$, $c_1 = 1$, $b_{\varepsilon(x)} = 0$), and sphere
   cardinality recurrences.
3. **Bipartite distance-regularized uniformity**: induction along edges showing that all vertices
   in the same color partition share a common eccentricity and intersection array
   (`IsBipartiteDistanceRegularized.isDistanceSemiregular`).

## Main declarations

- `Papers.arxiv_2308_09011.eccentVal`, `Papers.arxiv_2308_09011.bParam`,
  `Papers.arxiv_2308_09011.cParam`
- `Papers.arxiv_2308_09011.IsDistanceRegularizedAt`,
  `Papers.arxiv_2308_09011.IsDistanceRegularized`
- `Papers.arxiv_2308_09011.IsBipartitePartition`,
  `Papers.arxiv_2308_09011.IsBipartiteDistanceRegularized`,
  `Papers.arxiv_2308_09011.IsDistanceSemiregular`
- `Papers.arxiv_2308_09011.IsBipartiteDistanceRegularized.isDistanceSemiregular`

## Source correspondence

- `1designs-2-3-3.tex`:
  - Section 1 definitions: `IsDistanceRegularizedAt`, `IsDistanceRegularized`,
    `IsBipartitePartition`, `IsBipartiteDistanceRegularized`, `IsDistanceSemiregular`.
  - Section 2 bipartition uniformity: `IsBipartiteDistanceRegularized.isDistanceSemiregular`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_09011

open SimpleGraph Finset

section Definitions

variable {V : Type*}

/-- Natural-number eccentricity $\varepsilon(x)$ of vertex `x` in `G`. -/
noncomputable def eccentVal (G : SimpleGraph V) (x : V) : ℕ :=
  (G.eccent x).toNat

/-- Definitional expansion of `eccentVal`. -/
lemma eccentVal_def (G : SimpleGraph V) (x : V) :
    eccentVal G x = (G.eccent x).toNat := rfl

/-- Forward intersection parameter $b_i(x) = |\Gamma_{i+1}(x) \cap \Gamma(y)|$ chosen at any
witness $y \in \Gamma_i(x)$ (or `0` if $\Gamma_i(x) = \emptyset$). -/
noncomputable def bParam (G : SimpleGraph V) (x : V) (i : ℕ) : ℕ :=
  by
    classical
    exact if h : (G.distSphere x i).Nonempty then
      G.neighborSphereCount x h.choose (i + 1)
    else 0

/-- Backward intersection parameter $c_i(x) = |\Gamma_{i-1}(x) \cap \Gamma(y)|$ chosen at any
witness $y \in \Gamma_i(x)$ (or `0` if $\Gamma_i(x) = \emptyset$). -/
noncomputable def cParam (G : SimpleGraph V) (x : V) (i : ℕ) : ℕ :=
  by
    classical
    exact if h : (G.distSphere x i).Nonempty then
      G.neighborSphereCount x h.choose (i - 1)
    else 0

/-- A vertex `x` in a connected graph `G` is *distance-regularized* (`G` is distance-regular
around `x`) if `G.eccent x ≠ ⊤` and for every `0 ≤ i ≤ eccentVal G x` and
`y₁, y₂ ∈ G.distSphere x i`, the counts $a_i(x, y)$, $b_i(x, y)$, and $c_i(x, y)$ do not
depend on `y`. -/
def IsDistanceRegularizedAt (G : SimpleGraph V) (x : V) : Prop :=
  G.Connected ∧ G.eccent x ≠ ⊤ ∧
    ∀ i : ℕ, i ≤ eccentVal G x →
      ∀ ⦃y₁ y₂ : V⦄, y₁ ∈ G.distSphere x i → y₂ ∈ G.distSphere x i →
        G.neighborSphereCount x y₁ i = G.neighborSphereCount x y₂ i ∧
        G.neighborSphereCount x y₁ (i + 1) = G.neighborSphereCount x y₂ (i + 1) ∧
        G.neighborSphereCount x y₁ (i - 1) = G.neighborSphereCount x y₂ (i - 1)

/-- A simple graph `G` is *distance-regularized* if it is connected and every vertex is
distance-regularized. -/
def IsDistanceRegularized (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ x : V, IsDistanceRegularizedAt G x

/-- `(Y, Y')` is a nontrivial color partition of `G` when `G.IsBipartiteWith Y Y'`, `Y ∪ Y' = univ`,
and both `Y` and `Y'` are nonempty. -/
def IsBipartitePartition (G : SimpleGraph V) (Y Y' : Set V) : Prop :=
  G.IsBipartiteWith Y Y' ∧ Y ∪ Y' = Set.univ ∧ Y.Nonempty ∧ Y'.Nonempty

/-- `G` is a `(Y, Y')`-bipartite distance-regularized graph if `(Y, Y')` is a nontrivial color
partition of `G` and `G` is distance-regularized. -/
def IsBipartiteDistanceRegularized (G : SimpleGraph V) (Y Y' : Set V) : Prop :=
  IsBipartitePartition G Y Y' ∧ IsDistanceRegularized G

/-- A connected `(Y, Y')`-bipartite graph `G` is *distance-semiregular with respect to `Y`* if
every vertex in `Y` is distance-regularized and all vertices in `Y` have the same eccentricity and
the same intersection numbers $b_i, c_i$. -/
def IsDistanceSemiregular (G : SimpleGraph V) (Y Y' : Set V) : Prop :=
  G.Connected ∧ IsBipartitePartition G Y Y' ∧
    (∀ x ∈ Y, IsDistanceRegularizedAt G x) ∧
    (∀ ⦃x₁ x₂ : V⦄, x₁ ∈ Y → x₂ ∈ Y → eccentVal G x₁ = eccentVal G x₂) ∧
    (∀ ⦃x₁ x₂ : V⦄, x₁ ∈ Y → x₂ ∈ Y → ∀ i : ℕ,
      bParam G x₁ i = bParam G x₂ i ∧ cParam G x₁ i = cParam G x₂ i)

end Definitions

section BasicProperties

variable {V : Type*} {G : SimpleGraph V} {Y Y' : Set V}

lemma IsBipartitePartition.symm (h : IsBipartitePartition G Y Y') :
    IsBipartitePartition G Y' Y :=
  ⟨h.1.symm, Set.union_comm Y Y' ▸ h.2.1, h.2.2.2, h.2.2.1⟩

lemma IsBipartiteDistanceRegularized.symm (h : IsBipartiteDistanceRegularized G Y Y') :
    IsBipartiteDistanceRegularized G Y' Y :=
  ⟨h.1.symm, h.2⟩

lemma IsBipartitePartition.mem_or_mem (h : IsBipartitePartition G Y Y') (x : V) :
    x ∈ Y ∨ x ∈ Y' := by
  have hx : x ∈ Y ∪ Y' := h.2.1 ▸ Set.mem_univ x
  exact hx

lemma IsBipartitePartition.notMem_right_of_mem_left (h : IsBipartitePartition G Y Y')
    {x : V} (hx : x ∈ Y) : x ∉ Y' :=
  Set.disjoint_left.mp h.1.disjoint hx

lemma IsBipartitePartition.notMem_left_of_mem_right (h : IsBipartitePartition G Y Y')
    {x : V} (hx : x ∈ Y') : x ∉ Y :=
  Set.disjoint_right.mp h.1.disjoint hx

lemma IsBipartitePartition.mem_right_of_mem_left_of_adj (h : IsBipartitePartition G Y Y')
    {x y : V} (hx : x ∈ Y) (hadj : G.Adj x y) : y ∈ Y' :=
  h.1.mem_of_mem_adj hx hadj

lemma IsBipartitePartition.mem_left_of_mem_right_of_adj (h : IsBipartitePartition G Y Y')
    {x y : V} (hx : x ∈ Y') (hadj : G.Adj x y) : y ∈ Y :=
  h.1.mem_of_mem_adj' hx hadj.symm

/-- Walk parity on a `(Y, Y')`-bipartite partition: endpoints in the same part have even walk
length, and endpoints in opposite parts have odd walk length. -/
lemma IsBipartitePartition.even_walk_length_iff (h : IsBipartitePartition G Y Y')
    {u v : V} (p : G.Walk u v) :
    Even p.length ↔ (u ∈ Y ↔ v ∈ Y) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    simp only [Walk.length_cons, Nat.even_add_one, ih]
    rcases h.mem_or_mem a with ha | ha
    · have hb : b ∈ Y' := h.mem_right_of_mem_left_of_adj ha hab
      have hnb : b ∉ Y := h.notMem_left_of_mem_right hb
      simp [ha, hnb]
    · have hb : b ∈ Y := h.mem_left_of_mem_right_of_adj ha hab
      have hna : a ∉ Y := h.notMem_left_of_mem_right ha
      simp [hna, hb]

/-- In a connected `(Y, Y')`-bipartite graph, `G.dist u v` is even iff `u ∈ Y ↔ v ∈ Y`. -/
lemma IsBipartitePartition.even_dist_iff (h : IsBipartitePartition G Y Y') (hG : G.Connected)
    (u v : V) : Even (G.dist u v) ↔ (u ∈ Y ↔ v ∈ Y) := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  rw [← hp]
  exact h.even_walk_length_iff p

/-- In a connected `(Y, Y')`-bipartite graph, two adjacent vertices cannot have the same distance
from any root `x`. -/
lemma IsBipartitePartition.dist_ne_of_adj (h : IsBipartitePartition G Y Y') (hG : G.Connected)
    (x : V) {y z : V} (hyz : G.Adj y z) : G.dist x y ≠ G.dist x z := by
  intro heq
  rcases h.mem_or_mem y with hy | hy
  · have hz := h.mem_right_of_mem_left_of_adj hy hyz
    have hnz := h.notMem_left_of_mem_right hz
    by_cases hx : x ∈ Y
    · have hev : Even (G.dist x y) := (h.even_dist_iff hG x y).mpr (by simp [hx, hy])
      have hev' : Even (G.dist x z) := heq ▸ hev
      have hiff := (h.even_dist_iff hG x z).mp hev'
      simp [hx, hnz] at hiff
    · have hev : Even (G.dist x z) := (h.even_dist_iff hG x z).mpr (by simp [hx, hnz])
      have hev' : Even (G.dist x y) := heq.symm ▸ hev
      have hiff := (h.even_dist_iff hG x y).mp hev'
      simp [hx, hy] at hiff
  · have hz := h.mem_left_of_mem_right_of_adj hy hyz
    have hny := h.notMem_left_of_mem_right hy
    by_cases hx : x ∈ Y
    · have hev : Even (G.dist x z) := (h.even_dist_iff hG x z).mpr (by simp [hx, hz])
      have hev' : Even (G.dist x y) := heq.symm ▸ hev
      have hiff := (h.even_dist_iff hG x y).mp hev'
      simp [hx, hny] at hiff
    · have hev : Even (G.dist x y) := (h.even_dist_iff hG x y).mpr (by simp [hx, hny])
      have hev' : Even (G.dist x z) := heq ▸ hev
      have hiff := (h.even_dist_iff hG x z).mp hev'
      simp [hx, hz] at hiff

/-- In a connected `(Y, Y')`-bipartite graph, no neighbor of `y ∈ G.distSphere x i` lies at the same
distance from `x` as `y`, so `G.neighborSphereCount x y i = 0`. -/
lemma IsBipartitePartition.neighborSphereCount_self_eq_zero (h : IsBipartitePartition G Y Y')
    (hG : G.Connected) {x y : V} {i : ℕ} (hy : y ∈ G.distSphere x i) :
    G.neighborSphereCount x y i = 0 := by
  have hxy : G.dist x y = i := hG.mem_distSphere_iff.mp hy
  have hemp : G.neighborSet y ∩ G.distSphere x i = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, mem_neighborSet, hG.mem_distSphere_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hyz hxz
    have hne := h.dist_ne_of_adj hG x hyz
    omega
  rw [neighborSphereCount_def, hemp, Set.ncard_empty]

lemma IsDistanceRegularizedAt.coe_eccentVal {x : V} (hx : IsDistanceRegularizedAt G x) :
    (eccentVal G x : ℕ∞) = G.eccent x :=
  ENat.natCast_toNat hx.2.1

lemma IsDistanceRegularizedAt.dist_le_eccentVal {x : V} (hx : IsDistanceRegularizedAt G x) (y : V) :
    G.dist x y ≤ eccentVal G x := by
  have h1 : G.edist x y ≤ G.eccent x := edist_le_eccent
  rw [← (hx.1 x y).coe_dist_eq_edist, ← hx.coe_eccentVal] at h1
  exact Nat.cast_le.mp h1

lemma IsDistanceRegularizedAt.exists_dist_eq {x : V} (hx : IsDistanceRegularizedAt G x)
    {i : ℕ} (hi : i ≤ eccentVal G x) : ∃ y : V, y ∈ G.distSphere x i := by
  have := hx.1.nonempty
  obtain ⟨z, hz⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr hx.2.1)
  have hxz : G.dist x z = eccentVal G x := by
    rw [eccentVal, eccent_def]
    dsimp only
    rw [← hz, dist]
  obtain ⟨p, hp⟩ := hx.1.exists_walk_length_eq_dist x z
  have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [Walk.take_length, hp.trans hxz, Nat.min_eq_left hi] at hsub
  exact ⟨p.getVert i, (hx.1.mem_distSphere_iff).mpr hsub.symm⟩

lemma IsDistanceRegularizedAt.bParam_eq {x : V} (hx : IsDistanceRegularizedAt G x)
    {i : ℕ} (hi : i ≤ eccentVal G x) {y : V} (hy : y ∈ G.distSphere x i) :
    bParam G x i = G.neighborSphereCount x y (i + 1) := by
  unfold bParam
  split_ifs with hne
  · exact (hx.2.2 i hi hne.choose_spec hy).2.1
  · exact absurd ⟨y, hy⟩ hne

lemma IsDistanceRegularizedAt.cParam_eq {x : V} (hx : IsDistanceRegularizedAt G x)
    {i : ℕ} (hi : i ≤ eccentVal G x) {y : V} (hy : y ∈ G.distSphere x i) :
    cParam G x i = G.neighborSphereCount x y (i - 1) := by
  unfold cParam
  split_ifs with hne
  · exact (hx.2.2 i hi hne.choose_spec hy).2.2
  · exact absurd ⟨y, hy⟩ hne

lemma IsDistanceRegularizedAt.bParam_eq_zero_of_lt {x : V} (hx : IsDistanceRegularizedAt G x)
    {i : ℕ} (hi : eccentVal G x < i) : bParam G x i = 0 := by
  classical
  have hemp : ¬ (G.distSphere x i).Nonempty := by
    rintro ⟨y, hy⟩
    rw [hx.1.mem_distSphere_iff] at hy
    have := hx.dist_le_eccentVal y
    omega
  simp [bParam, hemp]

lemma IsDistanceRegularizedAt.cParam_eq_zero_of_lt {x : V} (hx : IsDistanceRegularizedAt G x)
    {i : ℕ} (hi : eccentVal G x < i) : cParam G x i = 0 := by
  classical
  have hemp : ¬ (G.distSphere x i).Nonempty := by
    rintro ⟨y, hy⟩
    rw [hx.1.mem_distSphere_iff] at hy
    have := hx.dist_le_eccentVal y
    omega
  simp [cParam, hemp]

lemma IsDistanceRegularizedAt.cParam_zero (G : SimpleGraph V) (x : V) :
    cParam G x 0 = 0 := by
  unfold cParam
  split_ifs with h
  · have h0 : h.choose = x := by
      have hc := h.choose_spec
      simp only [distSphere_zero, Set.mem_singleton_iff] at hc
      simpa using hc
    rw [neighborSphereCount_def, h0]
    have hemp : G.neighborSet x ∩ G.distSphere x 0 = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, mem_neighborSet, distSphere_zero, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hadj hz_eq
      exact G.ne_of_adj hadj hz_eq.symm
    rw [hemp, Set.ncard_empty]
  · rfl

lemma IsDistanceRegularizedAt.bParam_zero {x : V} (hx : IsDistanceRegularizedAt G x) :
    bParam G x 0 = (G.neighborSet x).ncard := by
  have hx0 : x ∈ G.distSphere x 0 := by simp
  rw [hx.bParam_eq (Nat.zero_le _) hx0, neighborSphereCount_def, distSphere_one, Set.inter_self]

lemma IsDistanceRegularizedAt.cParam_one {x : V} (hx : IsDistanceRegularizedAt G x)
    (h1 : 1 ≤ eccentVal G x) : cParam G x 1 = 1 := by
  obtain ⟨y, hy⟩ := hx.exists_dist_eq h1
  rw [hx.cParam_eq h1 hy, neighborSphereCount_def, Nat.sub_self, distSphere_zero]
  have hy1 : G.dist x y = 1 := hx.1.mem_distSphere_iff.mp hy
  have hadj : x ∈ G.neighborSet y := (dist_eq_one_iff_adj.mp hy1).symm
  rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hadj), Set.ncard_singleton]

lemma IsDistanceRegularizedAt.bParam_self {x : V} (hx : IsDistanceRegularizedAt G x) :
    bParam G x (eccentVal G x) = 0 := by
  obtain ⟨y, hy⟩ := hx.exists_dist_eq le_rfl
  have hemp : G.neighborSet y ∩ G.distSphere x (eccentVal G x + 1) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, mem_neighborSet, hx.1.mem_distSphere_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro _ hxz
    have := hx.dist_le_eccentVal z
    omega
  rw [hx.bParam_eq le_rfl hy, neighborSphereCount_def, hemp, Set.ncard_empty]

section FiniteGraph

variable [Finite V]

lemma IsDistanceRegularizedAt.pos_bParam {x : V} (hx : IsDistanceRegularizedAt G x)
    {i : ℕ} (hi : i < eccentVal G x) : 0 < bParam G x i := by
  obtain ⟨z, hz⟩ := hx.exists_dist_eq (Nat.succ_le_of_lt hi)
  rw [hx.1.mem_distSphere_iff] at hz
  obtain ⟨p, hp⟩ := hx.1.exists_walk_length_eq_dist x z
  have hp_len : p.length = i + 1 := hp.trans hz
  let y := p.getVert i
  let w := p.getVert (i + 1)
  have hy_dist : G.dist x y = i := by
    have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
    rw [Walk.take_length, hp_len, Nat.min_eq_left (Nat.le_succ i)] at hsub
    exact hsub.symm
  have hw_eq : w = z := by
    dsimp [w]
    rw [← hp_len, Walk.getVert_length]
  have hyw : G.Adj y w := p.adj_getVert_succ (by omega)
  have hy_sph : y ∈ G.distSphere x i := hx.1.mem_distSphere_iff.mpr hy_dist
  rw [hx.bParam_eq hi.le hy_sph, neighborSphereCount_def]
  exact (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨w, hyw, hx.1.mem_distSphere_iff.mpr (hw_eq ▸ hz)⟩

lemma IsDistanceRegularizedAt.pos_cParam {x : V} (hx : IsDistanceRegularizedAt G x)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ eccentVal G x) : 0 < cParam G x i := by
  obtain ⟨z, hz⟩ := hx.exists_dist_eq hi2
  rw [hx.1.mem_distSphere_iff] at hz
  obtain ⟨p, hp⟩ := hx.1.exists_walk_length_eq_dist x z
  have hp_len : p.length = i := hp.trans hz
  let y := p.getVert (i - 1)
  have hy_dist : G.dist x y = i - 1 := by
    have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take (i - 1))
    rw [Walk.take_length, hp_len, Nat.min_eq_left (Nat.sub_le i 1)] at hsub
    exact hsub.symm
  have hyz : G.Adj y z := by
    have hadj := p.adj_getVert_succ (i := i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    rw [hidx] at hadj
    have hw_eq : p.getVert i = z := by rw [← hp_len, Walk.getVert_length]
    rwa [hw_eq] at hadj
  rw [hx.cParam_eq hi2 (hx.1.mem_distSphere_iff.mpr hz), neighborSphereCount_def]
  exact (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨y, hyz.symm, hx.1.mem_distSphere_iff.mpr hy_dist⟩

/-- In a connected `(Y, Y')`-bipartite graph, the degree of any `y ∈ G.distSphere x i`
(`1 ≤ i ≤ eccentVal G x`) around a distance-regularized vertex `x` equals `c_i(x) + b_i(x)`. -/
lemma IsBipartitePartition.ncard_neighborSet_eq_cParam_add_bParam
    (hbip : IsBipartitePartition G Y Y') {x : V} (hx : IsDistanceRegularizedAt G x)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ eccentVal G x) {y : V} (hy : y ∈ G.distSphere x i) :
    (G.neighborSet y).ncard = cParam G x i + bParam G x i := by
  classical
  have := Fintype.ofFinite V
  have h1 : (G.neighborSet y).ncard =
      G.neighborSphereCount x y (i - 1) + G.neighborSphereCount x y i +
        G.neighborSphereCount x y (i + 1) := by
    let N : Finset V := Finset.univ.filter fun w ↦ G.Adj y w
    have hN : (N : Set V) = G.neighborSet y := by ext w; simp [N]
    let s₁ := G.neighborSphereFinset x y (i - 1)
    let s₂ := G.neighborSphereFinset x y i
    let s₃ := G.neighborSphereFinset x y (i + 1)
    have hdisj23 : Disjoint s₂ s₃ := Finset.disjoint_left.mpr fun w hw2 hw3 ↦ by
      simp only [s₂, s₃, hx.1.mem_neighborSphereFinset_iff] at hw2 hw3; omega
    have hdisj123 : Disjoint s₁ (s₂ ∪ s₃) := Finset.disjoint_left.mpr fun w hw1 hw23 ↦ by
      simp only [Finset.mem_union, s₁, s₂, s₃, hx.1.mem_neighborSphereFinset_iff] at hw1 hw23
      omega
    have hunion : N = s₁ ∪ (s₂ ∪ s₃) := by
      ext w
      simp only [N, s₁, s₂, s₃, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        hx.1.mem_neighborSphereFinset_iff]
      refine ⟨fun hadj ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
      have hxy := hx.1.mem_distSphere_iff.mp hy
      rcases hadj.diff_dist_adj (u := x) with h0 | h1' | h2'
      · exact Or.inr (Or.inl ⟨hadj, h0.trans hxy⟩)
      · exact Or.inr (Or.inr ⟨hadj, h1'.trans (congrArg (· + 1) hxy)⟩)
      · exact Or.inl ⟨hadj, h2'.trans (congrArg (· - 1) hxy)⟩
    rw [← hN, Set.ncard_coe_finset, hunion, Finset.card_union_of_disjoint hdisj123,
      Finset.card_union_of_disjoint hdisj23, ← add_assoc,
      ← neighborSphereCount_eq_card_neighborSphereFinset,
      ← neighborSphereCount_eq_card_neighborSphereFinset,
      ← neighborSphereCount_eq_card_neighborSphereFinset]
  rw [h1, hbip.neighborSphereCount_self_eq_zero hx.1 hy, add_zero,
    hx.cParam_eq hi2 hy, hx.bParam_eq hi2 hy]

/-- Sphere cardinality recurrence `(G.distSphere x (i + 1)).ncard * c_{i+1}(x) =
(G.distSphere x i).ncard * b_i(x)` for a distance-regularized vertex `x`. -/
lemma IsDistanceRegularizedAt.ncard_distSphere_succ_mul_cParam
    {x : V} (hx : IsDistanceRegularizedAt G x) {i : ℕ} (hi : i < eccentVal G x) :
    (G.distSphere x (i + 1)).ncard * cParam G x (i + 1) =
      (G.distSphere x i).ncard * bParam G x i := by
  classical
  have := Fintype.ofFinite V
  let S₁ := G.distSphereFinset x i
  let S₂ := G.distSphereFinset x (i + 1)
  have h1 : (G.distSphere x i).ncard = S₁.card := by
    rw [← coe_distSphereFinset, Set.ncard_coe_finset]
  have h2 : (G.distSphere x (i + 1)).ncard = S₂.card := by
    rw [← coe_distSphereFinset, Set.ncard_coe_finset]
  rw [h1, h2]
  have hsum1 : ∑ y ∈ S₁, bParam G x i = S₁.card * bParam G x i := by
    rw [Finset.sum_const, smul_eq_mul]
  have hsum2 : ∑ z ∈ S₂, cParam G x (i + 1) = S₂.card * cParam G x (i + 1) := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [← hsum1, ← hsum2]
  have heq1 : ∀ y ∈ S₁, bParam G x i = #(S₂.filter fun z ↦ G.Adj y z) := by
    intro y hy
    have hy' : y ∈ G.distSphere x i := by simpa [S₁] using hy
    rw [hx.bParam_eq hi.le hy', neighborSphereCount_eq_card_neighborSphereFinset]
    congr 1; ext z
    simp [S₂, and_comm]
  have heq2 : ∀ z ∈ S₂, cParam G x (i + 1) = #(S₁.filter fun y ↦ G.Adj y z) := by
    intro z hz
    have hz' : z ∈ G.distSphere x (i + 1) := by simpa [S₂] using hz
    rw [hx.cParam_eq (Nat.succ_le_of_lt hi) hz', neighborSphereCount_eq_card_neighborSphereFinset]
    congr 1; ext y
    simp [S₁, adj_comm, and_comm]
  rw [Finset.sum_congr rfl heq1, Finset.sum_congr rfl heq2]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

/-- Sphere cardinality equality up to level `n` for two distance-regularized vertices with matching
`bParam` and `cParam` on indices `≤ n`. -/
lemma IsDistanceRegularizedAt.ncard_distSphere_eq_of_params_le
    {x₁ x₂ : V} (hx₁ : IsDistanceRegularizedAt G x₁) (hx₂ : IsDistanceRegularizedAt G x₂)
    {n : ℕ}
    (hb : ∀ i : ℕ, i < n → bParam G x₁ i = bParam G x₂ i)
    (hc : ∀ i : ℕ, i ≤ n → cParam G x₁ i = cParam G x₂ i)
    {k : ℕ} (hk : k ≤ n) :
    (G.distSphere x₁ k).ncard = (G.distSphere x₂ k).ncard := by
  induction k with
  | zero => simp
  | succ i ih =>
    have hin : i < n := Nat.lt_of_succ_le hk
    have ih' := ih hin.le
    by_cases hi1 : i < eccentVal G x₁
    · have hb_pos : 0 < bParam G x₂ i := hb i hin ▸ hx₁.pos_bParam hi1
      have hi2 : i < eccentVal G x₂ := by
        by_contra! hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [← heq, hx₂.bParam_self] at hb_pos; omega
        · rw [hx₂.bParam_eq_zero_of_lt hlt] at hb_pos; omega
      have hpos := hx₁.pos_cParam (by omega : 1 ≤ i + 1) (Nat.succ_le_of_lt hi1)
      have hrec₁ := hx₁.ncard_distSphere_succ_mul_cParam hi1
      have hrec₂ := hx₂.ncard_distSphere_succ_mul_cParam hi2
      rw [← hc (i + 1) hk, ← hb i hin, ← ih'] at hrec₂
      exact Nat.eq_of_mul_eq_mul_right hpos (hrec₁.trans hrec₂.symm)
    · have hb2_zero : bParam G x₂ i = 0 := by
        rw [← hb i hin]
        rcases eq_or_lt_of_le (Nat.not_lt.mp hi1) with heq | hlt
        · rw [← heq]; exact hx₁.bParam_self
        · exact hx₁.bParam_eq_zero_of_lt hlt
      have hi2 : eccentVal G x₂ ≤ i := by
        by_contra! hlt
        have := hx₂.pos_bParam hlt; omega
      have hemp₁ : G.distSphere x₁ (i + 1) = ∅ := by
        ext z; simp only [hx₁.1.mem_distSphere_iff, Set.mem_empty_iff_false, iff_false]
        intro hz; have := hx₁.dist_le_eccentVal z; omega
      have hemp₂ : G.distSphere x₂ (i + 1) = ∅ := by
        ext z; simp only [hx₂.1.mem_distSphere_iff, Set.mem_empty_iff_false, iff_false]
        intro hz; have := hx₂.dist_le_eccentVal z; omega
      rw [hemp₁, hemp₂]

/-- Two distance-regularized vertices with identical `bParam` and `cParam` have the same
eccentricity. -/
lemma IsDistanceRegularizedAt.eccentVal_eq_of_params_eq
    {x₁ x₂ : V} (hx₁ : IsDistanceRegularizedAt G x₁) (hx₂ : IsDistanceRegularizedAt G x₂)
    (hb : ∀ i : ℕ, bParam G x₁ i = bParam G x₂ i)
    (hc : ∀ i : ℕ, cParam G x₁ i = cParam G x₂ i) :
    eccentVal G x₁ = eccentVal G x₂ := by
  have hle : ∀ {a b : V}, IsDistanceRegularizedAt G a → IsDistanceRegularizedAt G b →
      (∀ i : ℕ, bParam G a i = bParam G b i) →
      (∀ i : ℕ, cParam G a i = cParam G b i) →
      eccentVal G a ≤ eccentVal G b := by
    intro a b ha hb' hbp hcp
    obtain ⟨z, hz⟩ := ha.exists_dist_eq le_rfl
    have hpos : 0 < (G.distSphere a (eccentVal G a)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hz⟩
    rw [ha.ncard_distSphere_eq_of_params_le hb' (fun i _ ↦ hbp i) (fun i _ ↦ hcp i) le_rfl]
      at hpos
    obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    rw [hb'.1.mem_distSphere_iff] at hw
    exact hw ▸ hb'.dist_le_eccentVal w
  exact le_antisymm (hle hx₁ hx₂ hb hc)
    (hle hx₂ hx₁ (fun i ↦ (hb i).symm) (fun i ↦ (hc i).symm))

end FiniteGraph

end BasicProperties

section BipartiteUniformity

variable {V : Type*} [Finite V] {G : SimpleGraph V} {Y Y' : Set V}

lemma IsBipartiteDistanceRegularized.ncard_distSphere_split_adj
    (hG : IsBipartiteDistanceRegularized G Y Y') {x y : V} (hadj : G.Adj x y) (i : ℕ) :
    (G.distSphere x (i + 1)).ncard =
      (G.distSphere x (i + 1) ∩ G.distSphere y i).ncard +
      (G.distSphere x (i + 1) ∩ G.distSphere y (i + 2)).ncard := by
  have hdisj : Disjoint (G.distSphere x (i + 1) ∩ G.distSphere y i)
      (G.distSphere x (i + 1) ∩ G.distSphere y (i + 2)) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      simp only [Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hz1 hz2; omega
  have hunion : G.distSphere x (i + 1) =
      (G.distSphere x (i + 1) ∩ G.distSphere y i) ∪
      (G.distSphere x (i + 1) ∩ G.distSphere y (i + 2)) := by
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff, hG.2.1.mem_distSphere_iff]
    refine ⟨fun hxz ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    have hne := hG.1.dist_ne_of_adj hG.2.1 z hadj
    rw [dist_comm (u := z) (v := x), dist_comm (u := z) (v := y)] at hne
    rcases hadj.symm.diff_dist_adj (u := z) with h0 | h1' | h2'
    · rw [dist_comm (u := z) (v := x), dist_comm (u := z) (v := y)] at h0; omega
    · rw [dist_comm (u := z) (v := x), dist_comm (u := z) (v := y)] at h1'
      exact Or.inl ⟨hxz, by omega⟩
    · rw [dist_comm (u := z) (v := x), dist_comm (u := z) (v := y)] at h2'
      exact Or.inr ⟨hxz, by omega⟩
  conv_lhs => rw [hunion]
  exact Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)

lemma IsBipartiteDistanceRegularized.doubleCount_adj_spheres
    (hG : IsBipartiteDistanceRegularized G Y Y') {x y : V} (hadj : G.Adj x y) (i : ℕ) :
    (G.distSphere x i ∩ G.distSphere y (i + 1)).ncard * bParam G y (i + 1) =
      (G.distSphere x (i + 1) ∩ G.distSphere y (i + 2)).ncard * cParam G x (i + 1) := by
  classical
  have := Fintype.ofFinite V
  have hx := hG.2.2 x
  have hy := hG.2.2 y
  let L := (G.distSphere x i ∩ G.distSphere y (i + 1)).toFinset
  let R := (G.distSphere x (i + 1) ∩ G.distSphere y (i + 2)).toFinset
  have hL : (G.distSphere x i ∩ G.distSphere y (i + 1)).ncard = L.card := by
    rw [← Set.coe_toFinset (G.distSphere x i ∩ G.distSphere y (i + 1)), Set.ncard_coe_finset]
  have hR : (G.distSphere x (i + 1) ∩ G.distSphere y (i + 2)).ncard = R.card := by
    rw [← Set.coe_toFinset (G.distSphere x (i + 1) ∩ G.distSphere y (i + 2)), Set.ncard_coe_finset]
  rw [hL, hR]
  have hsumL : ∀ w ∈ L, bParam G y (i + 1) = #(R.filter fun u ↦ G.Adj w u) := by
    intro w hw
    have hw' : G.dist x w = i ∧ G.dist y w = i + 1 := by
      simpa [L, hG.2.1.mem_distSphere_iff] using hw
    have hy_le : i + 1 ≤ eccentVal G y := hw'.2 ▸ hy.dist_le_eccentVal w
    rw [hy.bParam_eq hy_le (hG.2.1.mem_distSphere_iff.mpr hw'.2),
      neighborSphereCount_eq_card_neighborSphereFinset]
    congr 1; ext u
    simp only [R, Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff,
      hG.2.1.mem_distSphere_iff, hG.2.1.mem_neighborSphereFinset_iff]
    refine ⟨fun ⟨hadj_wu, hyu⟩ ↦ ⟨⟨?_, hyu⟩, hadj_wu⟩,
      fun ⟨⟨_, hyu⟩, hadj_wu⟩ ↦ ⟨hadj_wu, hyu⟩⟩
    have hadj_yx : G.dist y x = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    have htri2 := hG.2.1.dist_triangle (u := y) (v := x) (w := u)
    rcases hadj_wu.diff_dist_adj (u := x) with h0 | h1' | h2'
    · have := hG.1.dist_ne_of_adj hG.2.1 x hadj_wu; omega
    · omega
    · omega
  have hsumR : ∀ u ∈ R, cParam G x (i + 1) = #(L.filter fun w ↦ G.Adj w u) := by
    intro u hu
    have hu' : G.dist x u = i + 1 ∧ G.dist y u = i + 2 := by
      simpa [R, hG.2.1.mem_distSphere_iff] using hu
    have hx_le : i + 1 ≤ eccentVal G x := hu'.1 ▸ hx.dist_le_eccentVal u
    rw [hx.cParam_eq hx_le (hG.2.1.mem_distSphere_iff.mpr hu'.1),
      neighborSphereCount_eq_card_neighborSphereFinset]
    congr 1; ext w
    simp only [L, Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff,
      hG.2.1.mem_distSphere_iff, hG.2.1.mem_neighborSphereFinset_iff]
    refine ⟨fun ⟨hadj_uw, hxw⟩ ↦ ⟨⟨hxw, ?_⟩, hadj_uw.symm⟩,
      fun ⟨⟨hxw, _⟩, hadj_wu⟩ ↦ ⟨hadj_wu.symm, hxw⟩⟩
    have hadj_yx : G.dist y x = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    have htri1 := hG.2.1.dist_triangle (u := y) (v := x) (w := w)
    rcases hadj_uw.diff_dist_adj (u := y) with h0 | h1' | h2'
    · have := hG.1.dist_ne_of_adj hG.2.1 y hadj_uw; omega
    · omega
    · omega
  calc
    L.card * bParam G y (i + 1) = ∑ w ∈ L, bParam G y (i + 1) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ w ∈ L, #(R.filter fun u ↦ G.Adj w u) := Finset.sum_congr rfl hsumL
    _ = ∑ u ∈ R, #(L.filter fun w ↦ G.Adj w u) := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    _ = ∑ u ∈ R, cParam G x (i + 1) := (Finset.sum_congr rfl hsumR).symm
    _ = R.card * cParam G x (i + 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Along an edge `G.Adj x y` in a bipartite distance-regularized graph, the intersection
parameters `(eccentVal G y, bParam G y, cParam G y)` are uniquely determined by
`(eccentVal G x, bParam G x, cParam G x)`. -/
lemma IsBipartiteDistanceRegularized.adj_params_congr
    (hG : IsBipartiteDistanceRegularized G Y Y')
    {x₁ y₁ x₂ y₂ : V} (h₁ : G.Adj x₁ y₁) (h₂ : G.Adj x₂ y₂)
    (hb : ∀ i : ℕ, bParam G x₁ i = bParam G x₂ i)
    (hc : ∀ i : ℕ, cParam G x₁ i = cParam G x₂ i) :
    eccentVal G y₁ = eccentVal G y₂ ∧
      (∀ i : ℕ, bParam G y₁ i = bParam G y₂ i) ∧
      (∀ i : ℕ, cParam G y₁ i = cParam G y₂ i) := by
  have hx₁ := hG.2.2 x₁
  have hx₂ := hG.2.2 x₂
  have hy₁ := hG.2.2 y₁
  have hy₂ := hG.2.2 y₂
  have hsphere_x : ∀ i : ℕ, (G.distSphere x₁ i).ncard = (G.distSphere x₂ i).ncard :=
    fun i ↦ hx₁.ncard_distSphere_eq_of_params_le hx₂ (fun j _ ↦ hb j) (fun j _ ↦ hc j) le_rfl
  have hdc_A : ∀ {x y : V}, G.Adj x y → ∀ i : ℕ,
      (G.distSphere x (i + 1) ∩ G.distSphere y i).ncard * bParam G x (i + 1) =
        (G.distSphere x (i + 2) ∩ G.distSphere y (i + 1)).ncard * cParam G y (i + 1) := by
    intro x y hadj i
    simpa only [Set.inter_comm] using hG.doubleCount_adj_spheres hadj.symm i
  have hind : ∀ i : ℕ,
      (G.distSphere x₁ (i + 1) ∩ G.distSphere y₁ i).ncard =
        (G.distSphere x₂ (i + 1) ∩ G.distSphere y₂ i).ncard ∧
      (G.distSphere x₁ i ∩ G.distSphere y₁ (i + 1)).ncard =
        (G.distSphere x₂ i ∩ G.distSphere y₂ (i + 1)).ncard ∧
      bParam G y₁ i = bParam G y₂ i ∧
      cParam G y₁ i = cParam G y₂ i ∧
      (G.distSphere y₁ i).ncard = (G.distSphere y₂ i).ncard := by
    intro i
    induction i with
    | zero =>
      have hA0 : ∀ {x y : V}, G.Adj x y →
          (G.distSphere x 1 ∩ G.distSphere y 0).ncard = 1 := by
        intro x y hadj
        have hsub : G.distSphere x 1 ∩ G.distSphere y 0 = {y} := by
          ext z; simp [distSphere_zero, distSphere_one, hadj]
        rw [hsub, Set.ncard_singleton]
      have hB0 : ∀ {x y : V}, G.Adj x y →
          (G.distSphere x 0 ∩ G.distSphere y 1).ncard = 1 := by
        intro x y hadj
        have hsub : G.distSphere x 0 ∩ G.distSphere y 1 = {x} := by
          ext z; simp [distSphere_zero, distSphere_one, hadj.symm]
        rw [hsub, Set.ncard_singleton]
      have hb0 : ∀ {x y : V}, IsDistanceRegularizedAt G x → IsDistanceRegularizedAt G y →
          G.Adj x y → bParam G y 0 = 1 + bParam G x 1 := by
        intro x y hx hy hadj
        have hy_sph : y ∈ G.distSphere x 1 := by simp [distSphere_one, hadj]
        have hx1 : 1 ≤ eccentVal G x := by
          have := hx.dist_le_eccentVal y; rw [dist_eq_one_iff_adj.mpr hadj] at this; exact this
        rw [hy.bParam_zero, hG.1.ncard_neighborSet_eq_cParam_add_bParam hx le_rfl hx1 hy_sph,
          hx.cParam_one hx1]
      refine ⟨(hA0 h₁).trans (hA0 h₂).symm, (hB0 h₁).trans (hB0 h₂).symm, ?_, ?_, by simp⟩
      · rw [hb0 hx₁ hy₁ h₁, hb0 hx₂ hy₂ h₂, hb 1]
      · rw [IsDistanceRegularizedAt.cParam_zero, IsDistanceRegularizedAt.cParam_zero]
    | succ i ih =>
      obtain ⟨ihA, ihB, ihb, ihc, ihsph⟩ := ih
      have hB_succ : (G.distSphere x₁ (i + 1) ∩ G.distSphere y₁ (i + 2)).ncard =
          (G.distSphere x₂ (i + 1) ∩ G.distSphere y₂ (i + 2)).ncard := by
        have hs1 := hG.ncard_distSphere_split_adj h₁ i
        have hs2 := hG.ncard_distSphere_split_adj h₂ i
        have hx_eq := hsphere_x (i + 1)
        omega
      have hemp_y : ∀ {y : V}, IsDistanceRegularizedAt G y →
          (G.distSphere y (i + 1)).ncard = 0 →
          bParam G y (i + 1) = 0 ∧ cParam G y (i + 1) = 0 := by
        intro y hy h0
        have hemp : G.distSphere y (i + 1) = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite _)).mp h0
        have hlt : eccentVal G y < i + 1 := by
          by_contra! hle
          obtain ⟨z, hz⟩ := hy.exists_dist_eq hle
          rw [hemp] at hz; exact hz
        exact ⟨hy.bParam_eq_zero_of_lt hlt, hy.cParam_eq_zero_of_lt hlt⟩
      have hsph_from_bc :
          bParam G y₁ (i + 1) = bParam G y₂ (i + 1) →
          cParam G y₁ (i + 1) = cParam G y₂ (i + 1) →
          (G.distSphere y₁ (i + 1)).ncard = (G.distSphere y₂ (i + 1)).ncard := by
        intro _ hc_succ
        by_cases hi1 : i < eccentVal G y₁
        · have hb_pos : 0 < bParam G y₂ i := ihb ▸ hy₁.pos_bParam hi1
          have hi2 : i < eccentVal G y₂ := by
            by_contra! hge
            rcases eq_or_lt_of_le hge with heq | hlt
            · rw [← heq, hy₂.bParam_self] at hb_pos; omega
            · rw [hy₂.bParam_eq_zero_of_lt hlt] at hb_pos; omega
          have hpos := hy₁.pos_cParam (by omega : 1 ≤ i + 1) (Nat.succ_le_of_lt hi1)
          have hrec₁ := hy₁.ncard_distSphere_succ_mul_cParam hi1
          have hrec₂ := hy₂.ncard_distSphere_succ_mul_cParam hi2
          rw [← hc_succ, ← ihb, ← ihsph] at hrec₂
          exact Nat.eq_of_mul_eq_mul_right hpos (hrec₁.trans hrec₂.symm)
        · have hb2_zero : bParam G y₂ i = 0 := by
            rw [← ihb]
            rcases eq_or_lt_of_le (Nat.not_lt.mp hi1) with heq | hlt
            · rw [← heq]; exact hy₁.bParam_self
            · exact hy₁.bParam_eq_zero_of_lt hlt
          have hi2 : eccentVal G y₂ ≤ i := by
            by_contra! hlt
            have := hy₂.pos_bParam hlt; omega
          have hemp₁ : G.distSphere y₁ (i + 1) = ∅ := by
            ext z; simp only [hy₁.1.mem_distSphere_iff, Set.mem_empty_iff_false, iff_false]
            intro hz; have := hy₁.dist_le_eccentVal z; omega
          have hemp₂ : G.distSphere y₂ (i + 1) = ∅ := by
            ext z; simp only [hy₂.1.mem_distSphere_iff, Set.mem_empty_iff_false, iff_false]
            intro hz; have := hy₂.dist_le_eccentVal z; omega
          rw [hemp₁, hemp₂]
      have hbc_sph :
          bParam G y₁ (i + 1) = bParam G y₂ (i + 1) ∧
          cParam G y₁ (i + 1) = cParam G y₂ (i + 1) ∧
          (G.distSphere y₁ (i + 1)).ncard = (G.distSphere y₂ (i + 1)).ncard := by
        by_cases hBi : 0 < (G.distSphere x₁ i ∩ G.distSphere y₁ (i + 1)).ncard
        · have hBi₂ : 0 < (G.distSphere x₂ i ∩ G.distSphere y₂ (i + 1)).ncard := ihB ▸ hBi
          have hb_succ : bParam G y₁ (i + 1) = bParam G y₂ (i + 1) := by
            have hd1 := hG.doubleCount_adj_spheres h₁ i
            have hd2 := hG.doubleCount_adj_spheres h₂ i
            rw [← ihB, ← hB_succ, ← hc (i + 1)] at hd2
            exact Nat.eq_of_mul_eq_mul_left hBi (hd1.trans hd2.symm)
          obtain ⟨w₁, hw₁⟩ := (Set.ncard_pos (Set.toFinite _)).mp hBi
          obtain ⟨w₂, hw₂⟩ := (Set.ncard_pos (Set.toFinite _)).mp hBi₂
          simp only [Set.mem_inter_iff] at hw₁ hw₂
          have hle1 : i + 1 ≤ eccentVal G y₁ := by
            have := hy₁.dist_le_eccentVal w₁
            rw [hy₁.1.mem_distSphere_iff.mp hw₁.2] at this; exact this
          have hle2 : i + 1 ≤ eccentVal G y₂ := by
            have := hy₂.dist_le_eccentVal w₂
            rw [hy₂.1.mem_distSphere_iff.mp hw₂.2] at this; exact this
          have hdeg_y1 := hG.1.ncard_neighborSet_eq_cParam_add_bParam hy₁
            (by omega : 1 ≤ i + 1) hle1 hw₁.2
          have hdeg_y2 := hG.1.ncard_neighborSet_eq_cParam_add_bParam hy₂
            (by omega : 1 ≤ i + 1) hle2 hw₂.2
          have hdeg_w : (G.neighborSet w₁).ncard = (G.neighborSet w₂).ncard := by
            rcases Nat.eq_zero_or_pos i with rfl | hipos
            · have hw1_eq : w₁ = x₁ := by simpa using hw₁.1
              have hw2_eq : w₂ = x₂ := by simpa using hw₂.1
              rw [hw1_eq, hw2_eq, ← hx₁.bParam_zero, ← hx₂.bParam_zero, hb 0]
            · have hxi1 : i ≤ eccentVal G x₁ := by
                have := hx₁.dist_le_eccentVal w₁
                rw [hx₁.1.mem_distSphere_iff.mp hw₁.1] at this; exact this
              have hxi2 : i ≤ eccentVal G x₂ := by
                have := hx₂.dist_le_eccentVal w₂
                rw [hx₂.1.mem_distSphere_iff.mp hw₂.1] at this; exact this
              rw [hG.1.ncard_neighborSet_eq_cParam_add_bParam hx₁ hipos hxi1 hw₁.1,
                hG.1.ncard_neighborSet_eq_cParam_add_bParam hx₂ hipos hxi2 hw₂.1,
                hc i, hb i]
          have hc_succ : cParam G y₁ (i + 1) = cParam G y₂ (i + 1) := by omega
          exact ⟨hb_succ, hc_succ, hsph_from_bc hb_succ hc_succ⟩
        · have hBi0 : (G.distSphere x₁ i ∩ G.distSphere y₁ (i + 1)).ncard = 0 := by omega
          have hBsucc0 : (G.distSphere x₁ (i + 1) ∩ G.distSphere y₁ (i + 2)).ncard = 0 := by
            have hd1 := hG.doubleCount_adj_spheres h₁ i
            rw [hBi0, zero_mul] at hd1
            by_contra! hne
            have hle1 : i + 1 ≤ eccentVal G x₁ := by
              obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero hne)
              simp only [Set.mem_inter_iff, hx₁.1.mem_distSphere_iff] at hu
              exact hu.1 ▸ hx₁.dist_le_eccentVal u
            have hcpos := hx₁.pos_cParam (by omega : 1 ≤ i + 1) hle1
            exact absurd hd1.symm (Nat.mul_ne_zero hne hcpos.ne')
          have hBsucc2_0 : (G.distSphere x₂ (i + 1) ∩ G.distSphere y₂ (i + 2)).ncard = 0 :=
            hB_succ ▸ hBsucc0
          by_cases hprod : (G.distSphere x₁ (i + 1) ∩ G.distSphere y₁ i).ncard *
              bParam G x₁ (i + 1) = 0
          · have hAsucc0 : (G.distSphere x₁ (i + 2) ∩ G.distSphere y₁ (i + 1)).ncard = 0 := by
              have hdA := hdc_A h₁ i
              rw [hprod] at hdA
              by_contra! hne
              have hle1 : i + 1 ≤ eccentVal G y₁ := by
                obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero hne)
                simp only [Set.mem_inter_iff, hy₁.1.mem_distSphere_iff] at hu
                exact hu.2 ▸ hy₁.dist_le_eccentVal u
              have hcpos := hy₁.pos_cParam (by omega : 1 ≤ i + 1) hle1
              have hne_mul : (G.distSphere x₁ (i + 2) ∩ G.distSphere y₁ (i + 1)).ncard *
                  cParam G y₁ (i + 1) ≠ 0 := Nat.mul_ne_zero hne hcpos.ne'
              exact absurd hdA.symm hne_mul
            have hsp1 : (G.distSphere y₁ (i + 1)).ncard = 0 := by
              have h1' := hG.ncard_distSphere_split_adj h₁.symm i
              simp only [Set.inter_comm] at h1'
              omega
            have hAsucc2_0 : (G.distSphere x₂ (i + 2) ∩ G.distSphere y₂ (i + 1)).ncard = 0 := by
              have hdA2 := hdc_A h₂ i
              rw [← ihA, ← hb (i + 1), hprod] at hdA2
              by_contra! hne
              have hle2 : i + 1 ≤ eccentVal G y₂ := by
                obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero hne)
                simp only [Set.mem_inter_iff, hy₂.1.mem_distSphere_iff] at hu
                exact hu.2 ▸ hy₂.dist_le_eccentVal u
              have hcpos := hy₂.pos_cParam (by omega : 1 ≤ i + 1) hle2
              exact absurd hdA2.symm (Nat.mul_ne_zero hne hcpos.ne')
            have hsp2 : (G.distSphere y₂ (i + 1)).ncard = 0 := by
              have h2' := hG.ncard_distSphere_split_adj h₂.symm i
              simp only [Set.inter_comm] at h2'
              omega
            exact ⟨(hemp_y hy₁ hsp1).1.trans (hemp_y hy₂ hsp2).1.symm,
              (hemp_y hy₁ hsp1).2.trans (hemp_y hy₂ hsp2).2.symm, hsp1.trans hsp2.symm⟩
          · have hAi_pos : 0 < (G.distSphere x₁ (i + 1) ∩ G.distSphere y₁ i).ncard :=
              Nat.pos_of_ne_zero (left_ne_zero_of_mul hprod)
            have hbx_pos : 0 < bParam G x₁ (i + 1) :=
              Nat.pos_of_ne_zero (right_ne_zero_of_mul hprod)
            have hAsucc_pos : 0 < (G.distSphere x₁ (i + 2) ∩ G.distSphere y₁ (i + 1)).ncard := by
              obtain ⟨z, hz⟩ := (Set.ncard_pos (Set.toFinite _)).mp hAi_pos
              simp only [Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hz
              have hle_x : i + 1 ≤ eccentVal G x₁ := hz.1 ▸ hx₁.dist_le_eccentVal z
              rw [hx₁.bParam_eq hle_x (hG.2.1.mem_distSphere_iff.mpr hz.1),
                neighborSphereCount_def] at hbx_pos
              obtain ⟨u, hadj_zu, hxu⟩ := (Set.ncard_pos (Set.toFinite _)).mp hbx_pos
              rw [hG.2.1.mem_distSphere_iff] at hxu
              refine (Set.ncard_pos (Set.toFinite _)).mpr
                ⟨u, hG.2.1.mem_distSphere_iff.mpr hxu, hG.2.1.mem_distSphere_iff.mpr ?_⟩
              have htri := hG.2.1.dist_triangle (u := x₁) (v := y₁) (w := u)
              have hadj_xy : G.dist x₁ y₁ = 1 := dist_eq_one_iff_adj.mpr h₁
              rcases hadj_zu.diff_dist_adj (u := y₁) with h0 | h1' | h2'
              · have := hG.1.dist_ne_of_adj hG.2.1 y₁ hadj_zu; omega
              · omega
              · omega
            have hAsucc2_pos : 0 < (G.distSphere x₂ (i + 2) ∩ G.distSphere y₂ (i + 1)).ncard := by
              have hdA2 := hdc_A h₂ i
              rw [← ihA, ← hb (i + 1)] at hdA2
              by_contra! hzero
              rw [Nat.le_zero.mp hzero, zero_mul] at hdA2
              exact absurd hdA2 hprod
            have hmatch : ∀ {x y : V}, IsDistanceRegularizedAt G x → IsDistanceRegularizedAt G y →
                G.Adj x y →
                (G.distSphere x (i + 1) ∩ G.distSphere y (i + 2)).ncard = 0 →
                0 < (G.distSphere x (i + 2) ∩ G.distSphere y (i + 1)).ncard →
                bParam G y (i + 1) = bParam G x (i + 2) ∧
                  cParam G y (i + 1) = cParam G x (i + 2) := by
              intro x y hx hy hadj hB0' hApos'
              obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp hApos'
              simp only [Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hu
              obtain ⟨hxu, hyu⟩ := hu
              have hle_x : i + 2 ≤ eccentVal G x := hxu ▸ hx.dist_le_eccentVal u
              have hle_y : i + 1 ≤ eccentVal G y := hyu ▸ hy.dist_le_eccentVal u
              have hemp_B : G.distSphere x (i + 1) ∩ G.distSphere y (i + 2) = ∅ :=
                (Set.ncard_eq_zero (Set.toFinite _)).mp hB0'
              rw [hy.bParam_eq hle_y (hG.2.1.mem_distSphere_iff.mpr hyu),
                hx.bParam_eq hle_x (hG.2.1.mem_distSphere_iff.mpr hxu),
                hy.cParam_eq hle_y (hG.2.1.mem_distSphere_iff.mpr hyu),
                hx.cParam_eq hle_x (hG.2.1.mem_distSphere_iff.mpr hxu)]
              have hsub1 : i + 1 - 1 = i := by omega
              have hsub2 : i + 2 - 1 = i + 1 := by omega
              rw [hsub1, hsub2]
              refine ⟨?_, ?_⟩
              · apply congrArg Set.ncard
                refine Set.ext fun w ↦ ?_
                simp only [Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff]
                refine ⟨fun ⟨hadj_uw, hyw⟩ ↦ ⟨hadj_uw, ?_⟩, fun ⟨hadj_uw, hxw⟩ ↦ ⟨hadj_uw, ?_⟩⟩
                · rcases hadj_uw.diff_dist_adj (u := x) with h0 | h1' | h2'
                  · have := hG.1.dist_ne_of_adj hG.2.1 x hadj_uw; omega
                  · omega
                  · exfalso
                    have hmem : w ∈ G.distSphere x (i + 1) ∩ G.distSphere y (i + 2) :=
                      ⟨hG.2.1.mem_distSphere_iff.mpr (by omega), hG.2.1.mem_distSphere_iff.mpr hyw⟩
                    rw [hemp_B] at hmem; exact hmem
                · have hadj_xy : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hadj
                  have htri := hG.2.1.dist_triangle (u := x) (v := y) (w := w)
                  rcases hadj_uw.diff_dist_adj (u := y) with h0 | h1' | h2'
                  · have := hG.1.dist_ne_of_adj hG.2.1 y hadj_uw; omega
                  · omega
                  · omega
              · apply congrArg Set.ncard
                refine Set.ext fun w ↦ ?_
                simp only [Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff]
                refine ⟨fun ⟨hadj_uw, hyw⟩ ↦ ⟨hadj_uw, ?_⟩, fun ⟨hadj_uw, hxw⟩ ↦ ⟨hadj_uw, ?_⟩⟩
                · have hadj_xy : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hadj
                  have htri := hG.2.1.dist_triangle (u := x) (v := y) (w := w)
                  rcases hadj_uw.diff_dist_adj (u := x) with h0 | h1' | h2'
                  · have := hG.1.dist_ne_of_adj hG.2.1 x hadj_uw; omega
                  · omega
                  · omega
                · rcases hadj_uw.diff_dist_adj (u := y) with h0 | h1' | h2'
                  · have := hG.1.dist_ne_of_adj hG.2.1 y hadj_uw; omega
                  · exfalso
                    have hmem : w ∈ G.distSphere x (i + 1) ∩ G.distSphere y (i + 2) :=
                      ⟨hG.2.1.mem_distSphere_iff.mpr hxw, hG.2.1.mem_distSphere_iff.mpr (by omega)⟩
                    rw [hemp_B] at hmem; exact hmem
                  · omega
            have hm1 := hmatch hx₁ hy₁ h₁ hBsucc0 hAsucc_pos
            have hm2 := hmatch hx₂ hy₂ h₂ hBsucc2_0 hAsucc2_pos
            have hb_succ := hm1.1.trans (hb (i + 2) |>.trans hm2.1.symm)
            have hc_succ := hm1.2.trans (hc (i + 2) |>.trans hm2.2.symm)
            exact ⟨hb_succ, hc_succ, hsph_from_bc hb_succ hc_succ⟩
      obtain ⟨hb_succ, hc_succ, hsph_y_succ⟩ := hbc_sph
      have hA_succ : (G.distSphere x₁ (i + 2) ∩ G.distSphere y₁ (i + 1)).ncard =
          (G.distSphere x₂ (i + 2) ∩ G.distSphere y₂ (i + 1)).ncard := by
        have h1' := hG.ncard_distSphere_split_adj h₁.symm i
        have h2' := hG.ncard_distSphere_split_adj h₂.symm i
        simp only [Set.inter_comm] at h1' h2'
        omega
      exact ⟨hA_succ, hB_succ, hb_succ, hc_succ, hsph_y_succ⟩
  have hb_all : ∀ i : ℕ, bParam G y₁ i = bParam G y₂ i := fun i ↦ (hind i).2.2.1
  have hc_all : ∀ i : ℕ, cParam G y₁ i = cParam G y₂ i := fun i ↦ (hind i).2.2.2.1
  exact ⟨hy₁.eccentVal_eq_of_params_eq hy₂ hb_all hc_all, hb_all, hc_all⟩

/-- Every finite `(Y, Y')`-bipartite distance-regularized graph is distance-semiregular with
respect to `Y` (and symmetrically with respect to `Y'`). -/
theorem IsBipartiteDistanceRegularized.isDistanceSemiregular
    (hG : IsBipartiteDistanceRegularized G Y Y') :
    IsDistanceSemiregular G Y Y' := by
  have hwalk : ∀ (k : ℕ) {u v : V} (p : G.Walk u v), p.length = 2 * k →
      eccentVal G u = eccentVal G v ∧
      (∀ i : ℕ, bParam G u i = bParam G v i) ∧
      (∀ i : ℕ, cParam G u i = cParam G v i) := by
    intro k
    induction k with
    | zero =>
      intro u v p hp
      cases p with
      | nil => exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
      | cons _ _ => simp at hp
    | succ k ih =>
      intro u v p hp
      cases p with
      | nil => simp at hp
      | @cons _ b _ hab q =>
        cases q with
        | nil => simp only [Walk.length_cons, Walk.length_nil] at hp; omega
        | @cons _ d _ hbd r =>
          simp only [Walk.length_cons] at hp
          have hr_len : r.length = 2 * k := by omega
          obtain ⟨hecc_dv, hb_dv, hc_dv⟩ := ih r hr_len
          have h_ud := hG.adj_params_congr hab.symm hbd (fun _ ↦ rfl) (fun _ ↦ rfl)
          exact ⟨h_ud.1.trans hecc_dv,
            fun i ↦ (h_ud.2.1 i).trans (hb_dv i),
            fun i ↦ (h_ud.2.2 i).trans (hc_dv i)⟩
  refine ⟨hG.2.1, hG.1, fun x _ ↦ hG.2.2 x, ?_, ?_⟩
  · intro x₁ x₂ hx₁ hx₂
    obtain ⟨p, hp⟩ := hG.2.1.exists_walk_length_eq_dist x₁ x₂
    obtain ⟨k, hk⟩ : Even p.length := by
      rw [hp, hG.1.even_dist_iff hG.2.1]
      exact ⟨fun _ ↦ hx₂, fun _ ↦ hx₁⟩
    exact (hwalk k p (by omega)).1
  · intro x₁ x₂ hx₁ hx₂ i
    obtain ⟨p, hp⟩ := hG.2.1.exists_walk_length_eq_dist x₁ x₂
    obtain ⟨k, hk⟩ : Even p.length := by
      rw [hp, hG.1.even_dist_iff hG.2.1]
      exact ⟨fun _ ↦ hx₂, fun _ ↦ hx₁⟩
    exact ⟨(hwalk k p (by omega)).2.1 i, (hwalk k p (by omega)).2.2 i⟩

end BipartiteUniformity

end Papers.arxiv_2308_09011
