module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Defs
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Extremal Graph Classes, Ceiling Arithmetic, and Bicyclic Graph Families

This module defines the graph classes and canonical bicyclic graph families studied in Jinwon Choi
and Jooyeon Park, *The minimal spectral radius with given independence number*
(`arXiv:2304.06290`), together with their vertex/edge counts, vertex degrees, symmetry
isomorphisms, and elementary edge-subdivision equivalences on `SimpleGraph.chainGraph`.

## Main declarations

* **Graph classes $\mathbb{G}_{n,\alpha}$ and $\mathbb{B}_n$, and spectral-radius minimizers**:
  `iso_indepNum_eq`, `IsInG`, `isInG_def`, `isInG_iff`, `iso_isInG_iff`, `IsMinimizerInG`,
  `isMinimizerInG_def`, `isMinimizerInG_iff`, `IsMinimizerInG.isInG`, `isMinimizerInG_of_forall`,
  `iso_isMinimizerInG_iff`, `IsMinimizerInG.adjSpectralRadius_le`, `IsInB`, `isInB_def`,
  `isInB_iff`, `iso_isInB_iff`, `IsMinimizerInB`, `isMinimizerInB_def`, `isMinimizerInB_iff`,
  `IsMinimizerInB.isInB`, `isMinimizerInB_of_forall`, `iso_isMinimizerInB_iff`,
  `IsMinimizerInB.adjSpectralRadius_le`.
* **Ceiling arithmetic and modulo-`6` order decomposition**:
  `ceil_half_nat_eq`, `ceil_third_nat_eq`, `even_ceil_third_and_eq_of_mod_six_eq_zero`,
  `even_ceil_third_and_eq_of_mod_six_eq_four`, `odd_ceil_third_and_eq_of_mod_six_eq_two`.
* **Elementary edge subdivisions on `SimpleGraph.chainGraph`**:
  `isSimpleSubdivision_update_succ`, `chainWalk_isInternalCycle`, `chainEdgeLeft`,
  `chainEdgeLeft_def`, `chainEdgeLeft_adj`, `chainEdgeLeft_mem_chainWalk_edges`,
  `chainEdgeLeft_mem_chainCycle_edges`, `chainSubdivideEquiv`, `chainGraphSubdivideIso`,
  `chainGraphSubdivideIsoOfEq`, `exists_subdivideEdge_iso_chainGraph_of_ne`,
  `exists_subdivideEdge_iso_chainGraph_of_eq`.
* **Canonical bicyclic families $P(m, p, q)$, $C(m, q)$, and $B(m, p, q)$**:
  `IsValidThetaParams`, `isValidThetaParams_def`, `isValidThetaParams_iff`,
  `IsValidThetaParams.swap12`, `IsValidThetaParams.swap23`, `IsValidThetaParams.swap13`,
  `IsValidThetaParams.succ_first`, `IsValidThetaParams.succ_second`,
  `IsValidThetaParams.succ_third`, `isSimpleSubdivision_theta_iff`, `thetaBicyclic`,
  `thetaBicyclic_def`, `instDecidableRelThetaBicyclic`, `card_verts_fin2_chain3`,
  `IsValidThetaParams.card_verts`, `degree_thetaBicyclic_inl`, `degree_thetaBicyclic_inl_zero`,
  `degree_thetaBicyclic_inl_one`, `degree_thetaBicyclic_inr`, `card_edgeFinset_thetaBicyclic`,
  `connected_thetaBicyclic`, `isBicyclic_thetaBicyclic`, `isInB_thetaBicyclic`,
  `thetaBicyclicSwap12Iso`, `thetaBicyclicSwap23Iso`, `thetaBicyclicSwap13Iso`,
  `adjSpectralRadius_thetaBicyclic_swap12`, `adjSpectralRadius_thetaBicyclic_swap23`,
  `adjSpectralRadius_thetaBicyclic_swap13`, `thetaBicyclicSubdivideFirstIso`,
  `thetaBicyclicSubdivideSecondIso`, `thetaBicyclicSubdivideThirdIso`,
  `exists_subdivideEdge_iso_thetaBicyclic_succ_first`,
  `exists_subdivideEdge_iso_thetaBicyclic_succ_second`,
  `exists_subdivideEdge_iso_thetaBicyclic_succ_third`, `isSimpleSubdivision_coalesced_iff`,
  `coalescedCycles`, `coalescedCycles_def`, `instDecidableRelCoalescedCycles`,
  `card_verts_fin1_chain2`, `degree_coalescedCycles_inl`, `degree_coalescedCycles_inl_zero`,
  `degree_coalescedCycles_inr`, `card_edgeFinset_coalescedCycles`, `connected_coalescedCycles`,
  `isBicyclic_coalescedCycles`, `isInB_coalescedCycles`, `coalescedCyclesSwapIso`,
  `adjSpectralRadius_coalescedCycles_swap`, `coalescedCyclesSubdivideFirstIso`,
  `coalescedCyclesSubdivideSecondIso`, `exists_subdivideEdge_iso_coalescedCycles_succ_first`,
  `exists_subdivideEdge_iso_coalescedCycles_succ_second`, `isSimpleSubdivision_dumbbell_iff`,
  `dumbbellBicyclic`, `dumbbellBicyclic_def`, `instDecidableRelDumbbellBicyclic`,
  `degree_dumbbellBicyclic_inl`, `degree_dumbbellBicyclic_inl_zero`,
  `degree_dumbbellBicyclic_inl_one`, `degree_dumbbellBicyclic_inr`,
  `card_edgeFinset_dumbbellBicyclic`, `connected_dumbbellBicyclic`, `isBicyclic_dumbbellBicyclic`,
  `isInB_dumbbellBicyclic`, `dumbbellBicyclicSymmIso`, `adjSpectralRadius_dumbbellBicyclic_symm`,
  `dumbbellBicyclicSubdivideFirstIso`, `dumbbellBicyclicSubdivideSecondIso`,
  `dumbbellBicyclicSubdivideThirdIso`, `exists_subdivideEdge_iso_dumbbellBicyclic_succ_first`,
  `exists_subdivideEdge_iso_dumbbellBicyclic_succ_second`,
  `exists_subdivideEdge_iso_dumbbellBicyclic_succ_third`.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`):

* Section 1 & Section 3 classes $\mathbb{G}_{n,\alpha}$ and $\mathbb{B}_n$ and minimizer graphs:
  `IsInG`, `IsMinimizerInG`, `IsInB`, `IsMinimizerInB`, `IsMinimizerInG.adjSpectralRadius_le`,
  `IsMinimizerInB.adjSpectralRadius_le`.
* Definition 3.1: `IsValidThetaParams`, `thetaBicyclic`,
  `coalescedCycles`, `dumbbellBicyclic`, together with vertex/edge counts, degrees, symmetries,
  and internal-path / internal-cycle edge subdivisions.
* Section 4 & Remark 4.5: `ceil_half_nat_eq`, `ceil_third_nat_eq`,
  `even_ceil_third_and_eq_of_mod_six_eq_zero`, `even_ceil_third_and_eq_of_mod_six_eq_four`,
  `odd_ceil_third_and_eq_of_mod_six_eq_two`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Lemma 2.7 and
Lemma 3.3(1).
-/

@[expose] public section

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Graph Classes `𝔾_{n, α}` and `𝔹_n` and Spectral-Radius Minimizers -/

section GraphClasses

private lemma iso_map_isNIndepSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {n : ℕ} {s : Finset V} (hs : G.IsNIndepSet n s) :
    H.IsNIndepSet n (s.map f.toEquiv.toEmbedding) := by
  rw [isNIndepSet_iff] at hs ⊢
  refine ⟨?_, by simp [hs.2]⟩
  rw [isIndepSet_iff]
  intro x hx y hy hxy
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  change ¬H.Adj (f a) (f b)
  rw [f.map_rel_iff]
  exact hs.1 ha hb fun hab ↦ hxy (congrArg f hab)

/-- Graph isomorphisms preserve the independence number. -/
theorem iso_indepNum_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum = H.indepNum := by
  change sSup {n | ∃ s, G.IsNIndepSet n s} = sSup {n | ∃ s, H.IsNIndepSet n s}
  congr 1; ext n
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨_, iso_map_isNIndepSet e hs⟩,
    fun ⟨t, ht⟩ ↦ ⟨_, iso_map_isNIndepSet e.symm ht⟩⟩

/-- Membership in the class $\mathbb{G}_{n,\alpha}$ of finite connected simple graphs of order `n`
and independence number `α`. -/
def IsInG {V : Type*} [Fintype V] (G : SimpleGraph V) (n α : ℕ) : Prop :=
  G.Connected ∧ Fintype.card V = n ∧ G.indepNum = α

theorem isInG_def {V : Type*} [Fintype V] (G : SimpleGraph V) (n α : ℕ) :
    IsInG G n α ↔ G.Connected ∧ Fintype.card V = n ∧ G.indepNum = α := Iff.rfl

@[simp, grind =]
theorem isInG_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {n α : ℕ} :
    IsInG G n α ↔ G.Connected ∧ Fintype.card V = n ∧ G.indepNum = α := Iff.rfl

/-- Graph isomorphisms preserve membership in $\mathbb{G}_{n,\alpha}$. -/
theorem iso_isInG_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {n α : ℕ} :
    IsInG G n α ↔ IsInG H n α := by
  simp only [isInG_iff, e.connected_iff, Fintype.card_congr e.toEquiv, iso_indepNum_eq e]

/-- A finite simple graph `G` is a minimizer graph in $\mathbb{G}_{n,\alpha}$ if it belongs to
$\mathbb{G}_{n,\alpha}$ and attains the minimum adjacency spectral radius over all graphs in
$\mathbb{G}_{n,\alpha}$. -/
def IsMinimizerInG {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n α : ℕ) : Prop :=
  IsInG G n α ∧ ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsInG H n α →
    G.adjSpectralRadius ≤ H.adjSpectralRadius

theorem isMinimizerInG_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n α : ℕ) :
    IsMinimizerInG G n α ↔ IsInG G n α ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsInG H n α →
        G.adjSpectralRadius ≤ H.adjSpectralRadius := Iff.rfl

theorem isMinimizerInG_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n α : ℕ} :
    IsMinimizerInG G n α ↔ IsInG G n α ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsInG H n α →
        G.adjSpectralRadius ≤ H.adjSpectralRadius := Iff.rfl

/-- Every minimizer in $\mathbb{G}_{n,\alpha}$ belongs to $\mathbb{G}_{n,\alpha}$. -/
theorem IsMinimizerInG.isInG {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n α : ℕ} (hG : IsMinimizerInG G n α) : IsInG G n α := hG.1

/-- Introduction rule for `IsMinimizerInG` from comparison against all graphs on `Fin n` in
$\mathbb{G}_{n,\alpha}$. -/
theorem isMinimizerInG_of_forall {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n α : ℕ} (hG : IsInG G n α)
    (hle : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsInG H n α →
      G.adjSpectralRadius ≤ H.adjSpectralRadius) :
    IsMinimizerInG G n α := ⟨hG, hle⟩

/-- Graph isomorphisms preserve spectral-radius minimizers in $\mathbb{G}_{n,\alpha}$. -/
theorem iso_isMinimizerInG_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {n α : ℕ} :
    IsMinimizerInG G n α ↔ IsMinimizerInG H n α := by
  simp only [isMinimizerInG_iff, iso_isInG_iff e, e.adjSpectralRadius_eq]

/-- Universe-polymorphic elimination for `IsMinimizerInG`: a minimizer in $\mathbb{G}_{n,\alpha}$
has adjacency spectral radius at most that of any graph `H` in $\mathbb{G}_{n,\alpha}$ on any
finite vertex type `W`. -/
theorem IsMinimizerInG.adjSpectralRadius_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {n α : ℕ} (hG : IsMinimizerInG G n α) (hH : IsInG H n α) :
    G.adjSpectralRadius ≤ H.adjSpectralRadius := by
  classical
  let eW : Fin n ≃ W := (Fintype.equivFinOfCardEq hH.2.1).symm
  let iso : H.comap eW ≃g H := Iso.comap eW H
  exact (hG.2 (H.comap eW) ((iso_isInG_iff iso).mpr hH)).trans_eq iso.adjSpectralRadius_eq

/-- Membership in the class $\mathbb{B}_n$ of bicyclic simple graphs of order `n`. -/
def IsInB {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : Prop :=
  G.IsBicyclic ∧ Fintype.card V = n

theorem isInB_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    IsInB G n ↔ G.IsBicyclic ∧ Fintype.card V = n := Iff.rfl

@[simp, grind =]
theorem isInB_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} :
    IsInB G n ↔ G.IsBicyclic ∧ Fintype.card V = n := Iff.rfl

/-- Graph isomorphisms preserve membership in $\mathbb{B}_n$. -/
theorem iso_isInB_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {n : ℕ} :
    IsInB G n ↔ IsInB H n := by
  simp only [isInB_iff, e.isBicyclic_iff, Fintype.card_congr e.toEquiv]

/-- A finite simple graph `G` is a minimizer graph in $\mathbb{B}_n$ if it belongs to
$\mathbb{B}_n$ and attains the minimum adjacency spectral radius over all bicyclic graphs of
order `n`. -/
def IsMinimizerInB {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) : Prop :=
  IsInB G n ∧ ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsInB H n →
    G.adjSpectralRadius ≤ H.adjSpectralRadius

theorem isMinimizerInB_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) :
    IsMinimizerInB G n ↔ IsInB G n ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsInB H n →
        G.adjSpectralRadius ≤ H.adjSpectralRadius := Iff.rfl

theorem isMinimizerInB_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} :
    IsMinimizerInB G n ↔ IsInB G n ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsInB H n →
        G.adjSpectralRadius ≤ H.adjSpectralRadius := Iff.rfl

/-- Every minimizer in $\mathbb{B}_n$ belongs to $\mathbb{B}_n$. -/
theorem IsMinimizerInB.isInB {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hG : IsMinimizerInB G n) : IsInB G n := hG.1

/-- Introduction rule for `IsMinimizerInB` from comparison against all bicyclic graphs on
`Fin n`. -/
theorem isMinimizerInB_of_forall {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hG : IsInB G n)
    (hle : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsInB H n →
      G.adjSpectralRadius ≤ H.adjSpectralRadius) :
    IsMinimizerInB G n := ⟨hG, hle⟩

/-- Graph isomorphisms preserve spectral-radius minimizers in $\mathbb{B}_n$. -/
theorem iso_isMinimizerInB_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {n : ℕ} :
    IsMinimizerInB G n ↔ IsMinimizerInB H n := by
  simp only [isMinimizerInB_iff, iso_isInB_iff e, e.adjSpectralRadius_eq]

/-- Universe-polymorphic elimination for `IsMinimizerInB`: a minimizer in $\mathbb{B}_n$ has
adjacency spectral radius at most that of any graph `H` in $\mathbb{B}_n$ on any finite vertex
type `W`. -/
theorem IsMinimizerInB.adjSpectralRadius_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {n : ℕ} (hG : IsMinimizerInB G n) (hH : IsInB H n) :
    G.adjSpectralRadius ≤ H.adjSpectralRadius := by
  classical
  let eW : Fin n ≃ W := (Fintype.equivFinOfCardEq hH.2).symm
  let iso : H.comap eW ≃g H := Iso.comap eW H
  exact (hG.2 (H.comap eW) ((iso_isInB_iff iso).mpr hH)).trans_eq iso.adjSpectralRadius_eq

end GraphClasses

/-! ### 2. Ceiling Arithmetic and Modulo-`6` Order Decomposition -/

section CeilingArithmetic

/-- For every natural number `n`, `⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2`. -/
theorem ceil_half_nat_eq (n : ℕ) : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]
    have hlt : 2 * ((n + 1) / 2 - 1) < n := by omega
    have hle : n ≤ 2 * ((n + 1) / 2) := by omega
    have hltQ : (2 : ℚ) * (((n + 1) / 2 - 1 : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast hlt
    have hleQ : (n : ℚ) ≤ (2 : ℚ) * (((n + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast hle
    exact ⟨by linarith, by linarith⟩

/-- For every natural number `n`, `⌈(n : ℚ) / 3⌉₊ = (n + 2) / 3`. -/
theorem ceil_third_nat_eq (n : ℕ) : ⌈(n : ℚ) / 3⌉₊ = (n + 2) / 3 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]
    have hlt : 3 * ((n + 2) / 3 - 1) < n := by omega
    have hle : n ≤ 3 * ((n + 2) / 3) := by omega
    have hltQ : (3 : ℚ) * (((n + 2) / 3 - 1 : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast hlt
    have hleQ : (n : ℚ) ≤ (3 : ℚ) * (((n + 2) / 3 : ℕ) : ℚ) := by exact_mod_cast hle
    exact ⟨by linarith, by linarith⟩

/-- When `n ≡ 0 (mod 6)`, `k = ⌈(n : ℚ) / 3⌉₊` is even and `n = 3 * k`. -/
theorem even_ceil_third_and_eq_of_mod_six_eq_zero {n : ℕ} (hn : n % 6 = 0) :
    Even ⌈(n : ℚ) / 3⌉₊ ∧ n = 3 * ⌈(n : ℚ) / 3⌉₊ := by
  rw [ceil_third_nat_eq]
  exact ⟨⟨n / 6, by omega⟩, by omega⟩

/-- When `n ≡ 4 (mod 6)`, `k = ⌈(n : ℚ) / 3⌉₊` is even and `n + 2 = 3 * k` (hence
`n = 3 * k - 2`). -/
theorem even_ceil_third_and_eq_of_mod_six_eq_four {n : ℕ} (hn : n % 6 = 4) :
    Even ⌈(n : ℚ) / 3⌉₊ ∧ n + 2 = 3 * ⌈(n : ℚ) / 3⌉₊ ∧ n = 3 * ⌈(n : ℚ) / 3⌉₊ - 2 := by
  rw [ceil_third_nat_eq]
  exact ⟨⟨n / 6 + 1, by omega⟩, by omega, by omega⟩

/-- When `n ≡ 2 (mod 6)`, `k = ⌈(n : ℚ) / 3⌉₊` is odd and `n + 1 = 3 * k` (hence
`n = 3 * k - 1`). -/
theorem odd_ceil_third_and_eq_of_mod_six_eq_two {n : ℕ} (hn : n % 6 = 2) :
    Odd ⌈(n : ℚ) / 3⌉₊ ∧ n + 1 = 3 * ⌈(n : ℚ) / 3⌉₊ ∧ n = 3 * ⌈(n : ℚ) / 3⌉₊ - 1 := by
  rw [ceil_third_nat_eq]
  exact ⟨⟨n / 6, by omega⟩, by omega, by omega⟩

end CeilingArithmetic

/-! ### 3. Elementary Edge Subdivisions on `chainGraph` -/

section ChainGraphSubdivision

variable {B E : Type*}

private lemma walk_getVert_mem_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {i : ℕ} (_hi : i < p.length),
      s(p.getVert i, p.getVert (i + 1)) ∈ p.edges
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ q, i + 1, hi =>
    List.mem_cons_of_mem _ (walk_getVert_mem_edges q (Nat.lt_of_succ_lt_succ hi))

/-- Incrementing the subdivision length of any chain `e` by `1` preserves
`IsSimpleSubdivision`. -/
theorem IsSimpleSubdivision.update_succ [DecidableEq E] {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) :
    IsSimpleSubdivision src dst (Function.update len e (len e + 1)) := by
  obtain ⟨h1, hloop, hpar⟩ := isSimpleSubdivision_iff.mp hValid
  refine isSimpleSubdivision_iff.mpr ⟨fun e' ↦ ?_, fun e' heq ↦ ?_, fun e₁ e₂ hne hl₁ hl₂ ↦ ?_⟩
  · by_cases h : e' = e
    · subst h; simp
    · simp [h, h1 e']
  · by_cases h : e' = e
    · subst h; have hl := hloop e' heq; simp; omega
    · simp [h, hloop e' heq]
  · have hne₁ : e₁ ≠ e := fun h ↦ by subst h; have := h1 e₁; simp at hl₁; omega
    have hne₂ : e₂ ≠ e := fun h ↦ by subst h; have := h1 e₂; simp at hl₂; omega
    simp only [Function.update_of_ne hne₁] at hl₁
    simp only [Function.update_of_ne hne₂] at hl₂
    exact hpar e₁ e₂ hne hl₁ hl₂

/-- If `src e = dst e` and the branch vertex `Sum.inl (src e)` has degree at least `3` in
`chainGraph src dst len`, then `chainWalk hValid e` (cast to a closed walk at `Sum.inl (src e)`)
is an internal cycle. -/
theorem chainWalk_isInternalCycle [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len) (e : E)
    (heq : src e = dst e) (hsrc : 3 ≤ (chainGraph src dst len).degree (Sum.inl (src e))) :
    ((chainWalk hValid e).copy rfl (congrArg Sum.inl heq.symm)).IsInternalCycle := by
  refine (Walk.isInternalCycle_def _ _).mpr ⟨chainWalk_isCycle hValid e heq, by omega,
    fun i hi0 hil ↦ ?_⟩
  rw [Walk.length_copy, chainWalk_length] at hil
  rw [Walk.getVert_copy, chainWalk_getVert_of_pos_of_lt hValid e hi0 hil]
  exact degree_chainGraph_inr hValid e ⟨i - 1, by omega⟩

/-- The penultimate vertex `(chainWalk hValid e).getVert (len e - 1)` preceding `Sum.inl (dst e)`
along chain `e`: `Sum.inl (src e)` when `len e = 1`, and `Sum.inr ⟨e, ⟨len e - 2, _⟩⟩` when
`len e ≥ 2`. -/
def chainEdgeLeft {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len)
    (e : E) : B ⊕ Σ e' : E, Fin (len e' - 1) :=
  if h1 : len e = 1 then Sum.inl (src e)
  else Sum.inr ⟨e, ⟨len e - 2, by have h := (isSimpleSubdivision_iff.mp hValid).1 e; omega⟩⟩

theorem chainEdgeLeft_def {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) :
    chainEdgeLeft hValid e =
      if h1 : len e = 1 then Sum.inl (src e)
      else Sum.inr ⟨e, ⟨len e - 2,
        by have h := (isSimpleSubdivision_iff.mp hValid).1 e; omega⟩⟩ := rfl

private lemma chainWalk_getVert_pred {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) :
    (chainWalk hValid e).getVert (len e - 1) = chainEdgeLeft hValid e := by
  have h1 := (isSimpleSubdivision_iff.mp hValid).1 e
  dsimp only [chainEdgeLeft]
  split_ifs with heq1
  · simp [heq1]
  · rw [chainWalk_getVert_of_pos_of_lt hValid e (by omega) (by omega)]
    congr 1

/-- The penultimate vertex `chainEdgeLeft hValid e` is adjacent to `Sum.inl (dst e)` in
`chainGraph src dst len`. -/
theorem chainEdgeLeft_adj {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) :
    (chainGraph src dst len).Adj (chainEdgeLeft hValid e) (Sum.inl (dst e)) := by
  have hlen := chainWalk_length hValid e
  have h1 := (isSimpleSubdivision_iff.mp hValid).1 e
  have hadj := (chainWalk hValid e).adj_getVert_succ (i := len e - 1) (by omega)
  rwa [chainWalk_getVert_pred hValid e, Nat.sub_add_cancel h1, ← hlen, Walk.getVert_length]
    at hadj

/-- The terminal edge `s(chainEdgeLeft hValid e, Sum.inl (dst e))` belongs to the edge list of
`chainWalk hValid e`. -/
theorem chainEdgeLeft_mem_chainWalk_edges {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) :
    s(chainEdgeLeft hValid e, Sum.inl (dst e)) ∈ (chainWalk hValid e).edges := by
  have hlen := chainWalk_length hValid e
  have h1 := (isSimpleSubdivision_iff.mp hValid).1 e
  have hmem := walk_getVert_mem_edges (chainWalk hValid e) (i := len e - 1) (by omega)
  rwa [chainWalk_getVert_pred hValid e, Nat.sub_add_cancel h1, ← hlen, Walk.getVert_length]
    at hmem

/-- When `src e = dst e`, the terminal edge `s(chainEdgeLeft hValid e, Sum.inl (dst e))` belongs
to the edge list of `(chainWalk hValid e).copy rfl (congrArg Sum.inl heq.symm)`. -/
theorem chainEdgeLeft_mem_chainCycle_edges {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) (heq : src e = dst e) :
    s(chainEdgeLeft hValid e, Sum.inl (dst e)) ∈
      ((chainWalk hValid e).copy rfl (congrArg Sum.inl heq.symm)).edges := by
  rw [Walk.edges_copy]
  exact chainEdgeLeft_mem_chainWalk_edges hValid e

/-- Canonical vertex equivalence identifying the elementary subdivision of chain `e` with
incrementing `len e` by `1`. -/
def chainSubdivideEquiv [DecidableEq E] {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) :
    (B ⊕ Σ e' : E, Fin (len e' - 1)) ⊕ Unit ≃
      (B ⊕ Σ e' : E, Fin (Function.update len e (len e + 1) e' - 1)) where
  toFun
    | Sum.inl (Sum.inl b) => Sum.inl b
    | Sum.inl (Sum.inr ⟨e', i⟩) =>
      Sum.inr ⟨e', ⟨i.1, by
        have hi := i.2
        by_cases h : e' = e
        · subst h; simp; omega
        · simp [h, hi]⟩⟩
    | Sum.inr () =>
      Sum.inr ⟨e, ⟨len e - 1, by
        have h1 := (isSimpleSubdivision_iff.mp hValid).1 e; simp; omega⟩⟩
  invFun
    | Sum.inl b => Sum.inl (Sum.inl b)
    | Sum.inr ⟨e', j⟩ =>
      if h : e' = e then
        if hj : j.1 < len e - 1 then Sum.inl (Sum.inr ⟨e, ⟨j.1, hj⟩⟩) else Sum.inr ()
      else
        Sum.inl (Sum.inr ⟨e', ⟨j.1, by
          have hj2 : j.1 < Function.update len e (len e + 1) e' - 1 := j.2
          have heq : Function.update len e (len e + 1) e' = len e' :=
            Function.update_of_ne h (len e + 1) len
          omega⟩⟩)
  left_inv := by
    rintro ((b | ⟨e', i⟩) | ⟨⟩)
    · rfl
    · dsimp only
      by_cases h : e' = e
      · subst h; simp [i.2]
      · simp [h]
    · simp
  right_inv := by
    rintro (b | ⟨e', j⟩)
    · rfl
    · dsimp only
      by_cases h : e' = e
      · subst h
        by_cases hj : j.1 < len e' - 1
        · simp [hj]
        · simp only [↓reduceDIte, hj, Sum.inr.injEq]
          have hj2 : j.1 < Function.update len e' (len e' + 1) e' - 1 := j.2
          simp only [Function.update_self, add_tsub_cancel_right] at hj2
          have h1 := (isSimpleSubdivision_iff.mp hValid).1 e'
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp [h]

/-- Subdividing the terminal edge `s(chainEdgeLeft hValid e, Sum.inl (dst e))` of chain `e` in
`chainGraph src dst len` is canonically isomorphic to incrementing `len e` by `1`. -/
def chainGraphSubdivideIso [DecidableEq E] {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) :
    (chainGraph src dst len).subdivideEdge s(chainEdgeLeft hValid e, Sum.inl (dst e)) ≃g
      chainGraph src dst (Function.update len e (len e + 1)) := by
  obtain ⟨hpos, hloop, hpar⟩ := isSimpleSubdivision_iff.mp hValid
  let len' : E → ℕ := Function.update len e (len e + 1)
  let eqv := chainSubdivideEquiv hValid e
  have hlen_self : len' e - 1 = len e := by simp [len']
  have hlen_ne : ∀ {e' : E}, e' ≠ e → len' e' = len e' := fun h ↦ Function.update_of_ne h _ _
  have h_inl_inl : ∀ b₁ b₂ : B,
      (chainGraph src dst len').Adj (eqv (Sum.inl (Sum.inl b₁))) (eqv (Sum.inl (Sum.inl b₂))) ↔
      ((chainGraph src dst len).subdivideEdge s(chainEdgeLeft hValid e, Sum.inl (dst e))).Adj
        (Sum.inl (Sum.inl b₁)) (Sum.inl (Sum.inl b₂)) := by
    intro b₁ b₂
    simp only [eqv, chainSubdivideEquiv, Equiv.coe_fn_mk, chainGraph_adj_inl_inl,
      subdivideEdge_adj_inl_inl, chainEdgeLeft_def]
    split_ifs with he1
    · refine ⟨fun ⟨hne, e₁, hl₁, hs₁⟩ ↦ ?_, fun ⟨⟨hne, e₁, hl₁, hs₁⟩, hnsym⟩ ↦ ?_⟩
      · have hne_e : e₁ ≠ e := fun h ↦ by subst h; simp [len', he1] at hl₁
        rw [hlen_ne hne_e] at hl₁
        refine ⟨⟨hne, e₁, hl₁, hs₁⟩, fun hsym ↦ hpar e₁ e hne_e hl₁ he1 ?_⟩
        rw [Sym2.eq_iff] at hsym; rw [hs₁, Sym2.eq_iff]
        exact hsym.imp (fun h ↦ ⟨Sum.inl.inj h.1, Sum.inl.inj h.2⟩)
          (fun h ↦ ⟨Sum.inl.inj h.1, Sum.inl.inj h.2⟩)
      · have hne_e : e₁ ≠ e := fun h ↦ by
          subst h; apply hnsym; rw [Sym2.eq_iff] at hs₁ ⊢
          exact hs₁.imp (fun h ↦ ⟨congrArg Sum.inl h.1.symm, congrArg Sum.inl h.2.symm⟩)
            (fun h ↦ ⟨congrArg Sum.inl h.2.symm, congrArg Sum.inl h.1.symm⟩)
        exact ⟨hne, e₁, by rwa [hlen_ne hne_e], hs₁⟩
    · refine ⟨fun ⟨hne, e₁, hl₁, hs₁⟩ ↦ ?_, fun ⟨⟨hne, e₁, hl₁, hs₁⟩, _⟩ ↦ ?_⟩
      · have hne_e : e₁ ≠ e := fun h ↦ by subst h; have := hpos e₁; simp [len'] at hl₁; omega
        rw [hlen_ne hne_e] at hl₁
        refine ⟨⟨hne, e₁, hl₁, hs₁⟩, fun hsym ↦ ?_⟩
        rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
      · have hne_e : e₁ ≠ e := fun h ↦ by subst h; exact he1 hl₁
        exact ⟨hne, e₁, by rwa [hlen_ne hne_e], hs₁⟩
  have h_inl_inr : ∀ (b : B) (e' : E) (i : Fin (len e' - 1)),
      (chainGraph src dst len').Adj (eqv (Sum.inl (Sum.inl b)))
        (eqv (Sum.inl (Sum.inr ⟨e', i⟩))) ↔
      ((chainGraph src dst len).subdivideEdge s(chainEdgeLeft hValid e, Sum.inl (dst e))).Adj
        (Sum.inl (Sum.inl b)) (Sum.inl (Sum.inr ⟨e', i⟩)) := by
    intro b e' i
    simp only [eqv, chainSubdivideEquiv, Equiv.coe_fn_mk, chainGraph_adj_inl_inr,
      subdivideEdge_adj_inl_inl, chainEdgeLeft_def]
    by_cases he : e' = e
    · subst he
      have hi2 := i.2; have he1 : len e' ≠ 1 := by omega
      rw [dite_eq_right he1, hlen_self]
      constructor
      · rintro (⟨rfl, hi0⟩ | ⟨_, hi_end⟩)
        · refine ⟨Or.inl ⟨rfl, hi0⟩, fun hsym ↦ ?_⟩
          rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨hb, hsig⟩
          · cases h
          · have h3 := hloop e' (Sum.inl.inj hb)
            have hval := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hsig)).2)
            dsimp only at hval; omega
        · omega
      · rintro ⟨⟨rfl, hi0⟩ | ⟨rfl, hi_end⟩, hnsym⟩
        · exact Or.inl ⟨rfl, hi0⟩
        · exfalso; apply hnsym; rw [Sym2.eq_iff]; right
          exact ⟨rfl, congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))⟩
    · rw [hlen_ne he]
      refine ⟨fun h ↦ ⟨h, fun hsym ↦ ?_⟩, fun h ↦ h.1⟩
      split_ifs at hsym with he1
      · rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Sum.inr_ne_inl h2
      · rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, hsig⟩
        · exact Sum.inl_ne_inr h1
        · exact he (Sigma.mk.inj_iff.mp (Sum.inr.inj hsig)).1
  have h_inr_inr : ∀ (e₁ e₂ : E) (i₁ : Fin (len e₁ - 1)) (i₂ : Fin (len e₂ - 1)),
      (chainGraph src dst len').Adj (eqv (Sum.inl (Sum.inr ⟨e₁, i₁⟩)))
        (eqv (Sum.inl (Sum.inr ⟨e₂, i₂⟩))) ↔
      ((chainGraph src dst len).subdivideEdge s(chainEdgeLeft hValid e, Sum.inl (dst e))).Adj
        (Sum.inl (Sum.inr ⟨e₁, i₁⟩)) (Sum.inl (Sum.inr ⟨e₂, i₂⟩)) := by
    intro e₁ e₂ i₁ i₂
    simp only [eqv, chainSubdivideEquiv, Equiv.coe_fn_mk, chainGraph_adj_inr_inr,
      subdivideEdge_adj_inl_inl, chainEdgeLeft_def]
    refine ⟨fun h ↦ ⟨h, fun hsym ↦ ?_⟩, fun h ↦ h.1⟩
    split_ifs at hsym
    · rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl h1
    · rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr_ne_inl h2
      · exact Sum.inr_ne_inl h1
  have h_inl_unit : ∀ b : B,
      (chainGraph src dst len').Adj (eqv (Sum.inl (Sum.inl b))) (eqv (Sum.inr ())) ↔
      ((chainGraph src dst len).subdivideEdge s(chainEdgeLeft hValid e, Sum.inl (dst e))).Adj
        (Sum.inl (Sum.inl b)) (Sum.inr ()) := by
    intro b
    simp only [eqv, chainSubdivideEquiv, Equiv.coe_fn_mk, chainGraph_adj_inl_inr,
      subdivideEdge_adj_inl_inr, Sym2.mem_iff, chainEdgeLeft_def, hlen_self]
    have h1 := hpos e
    split_ifs with he1
    · simp [he1]
    · simp only [Sum.inl.injEq, false_or]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h0⟩ ↦ by omega) And.left, fun h ↦ Or.inr ⟨h, by omega⟩⟩
  have h_inr_unit : ∀ (e' : E) (i : Fin (len e' - 1)),
      (chainGraph src dst len').Adj (eqv (Sum.inl (Sum.inr ⟨e', i⟩))) (eqv (Sum.inr ())) ↔
      ((chainGraph src dst len).subdivideEdge s(chainEdgeLeft hValid e, Sum.inl (dst e))).Adj
        (Sum.inl (Sum.inr ⟨e', i⟩)) (Sum.inr ()) := by
    intro e' i
    simp only [eqv, chainSubdivideEquiv, Equiv.coe_fn_mk, chainGraph_adj_inr_inr,
      subdivideEdge_adj_inl_inr, Sym2.mem_iff, chainEdgeLeft_def, reduceCtorEq, or_false]
    have hi2 := i.2
    split_ifs with he1
    · simp only [iff_false, not_and]; rintro rfl; omega
    · simp only [Sum.inr.injEq]
      refine ⟨?_, fun hsig ↦ ?_⟩
      · rintro ⟨rfl, h | h⟩
        · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
        · omega
      · obtain ⟨rfl, hfin⟩ := Sigma.mk.inj_iff.mp hsig
        have hval := congrArg Fin.val (eq_of_heq hfin); dsimp only at hval
        exact ⟨rfl, Or.inl (by omega)⟩
  refine { toEquiv := eqv, map_rel_iff' := ?_ }
  rintro ((b₁ | ⟨e₁, i₁⟩) | ⟨⟩) ((b₂ | ⟨e₂, i₂⟩) | ⟨⟩)
  · exact h_inl_inl b₁ b₂
  · exact h_inl_inr b₁ e₂ i₂
  · exact h_inl_unit b₁
  · rw [adj_comm, adj_comm (G := (chainGraph src dst len).subdivideEdge _)]
    exact h_inl_inr b₂ e₁ i₁
  · exact h_inr_inr e₁ e₂ i₁ i₂
  · exact h_inr_unit e₁ i₁
  · rw [adj_comm, adj_comm (G := (chainGraph src dst len).subdivideEdge _)]
    exact h_inl_unit b₂
  · rw [adj_comm, adj_comm (G := (chainGraph src dst len).subdivideEdge _)]
    exact h_inr_unit e₂ i₂
  · exact ⟨fun h ↦ ((chainGraph src dst len').loopless.irrefl _ h).elim,
      fun h ↦ (subdivideEdge_adj_inr_inr _ _ () () h).elim⟩

/-- Variant of `chainGraphSubdivideIso` for any target length function `len'` pointwise equal to
`Function.update len e (len e + 1)`. -/
def chainGraphSubdivideIsoOfEq [DecidableEq E] {src dst : E → B} {len len' : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E)
    (hlen' : ∀ e' : E, len' e' = Function.update len e (len e + 1) e') :
    (chainGraph src dst len).subdivideEdge s(chainEdgeLeft hValid e, Sum.inl (dst e)) ≃g
      chainGraph src dst len' :=
  (chainGraphSubdivideIso hValid e).trans
    (chainGraphReindexIso (Equiv.refl B) (Equiv.refl E) (fun _ ↦ false)
      (fun e' ↦ hlen' e') (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- For any non-loop chain `e` (`src e ≠ dst e`) whose endpoints have degree at least `3`, there
exists an edge `s(u, v)` on an internal path of `chainGraph src dst len` whose elementary
subdivision is isomorphic to `chainGraph src dst len'`. -/
theorem exists_subdivideEdge_iso_chainGraph_of_ne [Fintype B] [Fintype E] [DecidableEq B]
    [DecidableEq E] {src dst : E → B} {len len' : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) (hne : src e ≠ dst e)
    (hsrc : 3 ≤ (chainGraph src dst len).degree (Sum.inl (src e)))
    (hdst : 3 ≤ (chainGraph src dst len).degree (Sum.inl (dst e)))
    (hlen' : ∀ e' : E, len' e' = Function.update len e (len e + 1) e') :
    ∃ (u v : B ⊕ Σ e' : E, Fin (len e' - 1))
      (w : (chainGraph src dst len).Walk (Sum.inl (src e)) (Sum.inl (dst e))),
      (chainGraph src dst len).Adj u v ∧ s(u, v) ∈ w.edges ∧ w.IsInternalPath ∧
      Nonempty ((chainGraph src dst len).subdivideEdge s(u, v) ≃g chainGraph src dst len') :=
  ⟨chainEdgeLeft hValid e, Sum.inl (dst e), chainWalk hValid e,
    chainEdgeLeft_adj hValid e, chainEdgeLeft_mem_chainWalk_edges hValid e,
    chainWalk_isInternalPath hValid e hne hsrc hdst,
    ⟨chainGraphSubdivideIsoOfEq hValid e hlen'⟩⟩

/-- For any loop chain `e` (`src e = dst e`) whose base branch vertex has degree at least `3`,
there exists an edge `s(u, v)` on an internal cycle of `chainGraph src dst len` whose elementary
subdivision is isomorphic to `chainGraph src dst len'`. -/
theorem exists_subdivideEdge_iso_chainGraph_of_eq [Fintype B] [Fintype E] [DecidableEq B]
    [DecidableEq E] {src dst : E → B} {len len' : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) (heq : src e = dst e)
    (hsrc : 3 ≤ (chainGraph src dst len).degree (Sum.inl (src e)))
    (hlen' : ∀ e' : E, len' e' = Function.update len e (len e + 1) e') :
    ∃ (u v : B ⊕ Σ e' : E, Fin (len e' - 1))
      (c : (chainGraph src dst len).Walk (Sum.inl (src e)) (Sum.inl (src e))),
      (chainGraph src dst len).Adj u v ∧ s(u, v) ∈ c.edges ∧ c.IsInternalCycle ∧
      Nonempty ((chainGraph src dst len).subdivideEdge s(u, v) ≃g chainGraph src dst len') :=
  ⟨chainEdgeLeft hValid e, Sum.inl (dst e),
    (chainWalk hValid e).copy rfl (congrArg Sum.inl heq.symm),
    chainEdgeLeft_adj hValid e, chainEdgeLeft_mem_chainCycle_edges hValid e heq,
    chainWalk_isInternalCycle hValid e heq hsrc,
    ⟨chainGraphSubdivideIsoOfEq hValid e hlen'⟩⟩

end ChainGraphSubdivision

/-! ### 4. Theta Bicyclic Graphs `P(m, p, q)` (`thetaBicyclic`) -/

section ThetaBicyclic

/-- Validity predicate for the parameters `(m, p, q)` of a simple theta bicyclic graph
$P(m, p, q)$: `m, p, q ≥ 1` and at most one of `m, p, q` equals `1`. -/
def IsValidThetaParams (m p q : ℕ) : Prop :=
  1 ≤ m ∧ 1 ≤ p ∧ 1 ≤ q ∧ ((m = 1 → p ≠ 1 ∧ q ≠ 1) ∧ (p = 1 → q ≠ 1))

theorem isValidThetaParams_def (m p q : ℕ) :
    IsValidThetaParams m p q ↔
      1 ≤ m ∧ 1 ≤ p ∧ 1 ≤ q ∧ ((m = 1 → p ≠ 1 ∧ q ≠ 1) ∧ (p = 1 → q ≠ 1)) := Iff.rfl

@[simp, grind =]
theorem isValidThetaParams_iff {m p q : ℕ} :
    IsValidThetaParams m p q ↔
      1 ≤ m ∧ 1 ≤ p ∧ 1 ≤ q ∧ ((m = 1 → p ≠ 1 ∧ q ≠ 1) ∧ (p = 1 → q ≠ 1)) := Iff.rfl

/-- Swapping the first two parameters preserves `IsValidThetaParams`. -/
theorem IsValidThetaParams.swap12 {m p q : ℕ} (h : IsValidThetaParams m p q) :
    IsValidThetaParams p m q := by rw [isValidThetaParams_iff] at h ⊢; omega

/-- Swapping the last two parameters preserves `IsValidThetaParams`. -/
theorem IsValidThetaParams.swap23 {m p q : ℕ} (h : IsValidThetaParams m p q) :
    IsValidThetaParams m q p := by rw [isValidThetaParams_iff] at h ⊢; omega

/-- Swapping the first and third parameters preserves `IsValidThetaParams`. -/
theorem IsValidThetaParams.swap13 {m p q : ℕ} (h : IsValidThetaParams m p q) :
    IsValidThetaParams q p m := by rw [isValidThetaParams_iff] at h ⊢; omega

/-- Incrementing `m` preserves `IsValidThetaParams`. -/
theorem IsValidThetaParams.succ_first {m p q : ℕ} (h : IsValidThetaParams m p q) :
    IsValidThetaParams (m + 1) p q := by rw [isValidThetaParams_iff] at h ⊢; omega

/-- Incrementing `p` preserves `IsValidThetaParams`. -/
theorem IsValidThetaParams.succ_second {m p q : ℕ} (h : IsValidThetaParams m p q) :
    IsValidThetaParams m (p + 1) q := by rw [isValidThetaParams_iff] at h ⊢; omega

/-- Incrementing `q` preserves `IsValidThetaParams`. -/
theorem IsValidThetaParams.succ_third {m p q : ℕ} (h : IsValidThetaParams m p q) :
    IsValidThetaParams m p (q + 1) := by rw [isValidThetaParams_iff] at h ⊢; omega

/-- Characterization of `IsSimpleSubdivision` for the three-chain theta graph parameters. -/
@[grind =]
theorem isSimpleSubdivision_theta_iff {m p q : ℕ} :
    IsSimpleSubdivision (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) ![m, p, q] ↔
      IsValidThetaParams m p q := by
  rw [isSimpleSubdivision_iff, isValidThetaParams_iff]
  constructor
  · rintro ⟨h1, _, hpar⟩
    exact ⟨h1 0, h1 1, h1 2,
      ⟨fun hm1 ↦ ⟨fun hp1 ↦ hpar 0 1 (by decide) hm1 hp1 rfl,
                  fun hq1 ↦ hpar 0 2 (by decide) hm1 hq1 rfl⟩,
       fun hp1 hq1 ↦ hpar 1 2 (by decide) hp1 hq1 rfl⟩⟩
  · rintro ⟨hm, hp, hq, huniq⟩
    refine ⟨fun e ↦ by fin_cases e <;> simpa, fun _ h ↦ absurd h (by decide),
      fun e₁ e₂ hne hl₁ hl₂ ↦ ?_⟩
    exfalso; fin_cases e₁ <;> fin_cases e₂ <;> simp_all

/-- The theta bicyclic graph $P(m, p, q)$ obtained by identifying the endpoints of three paths of
edge lengths `m`, `p`, and `q` across two branch vertices `0, 1 : Fin 2`. -/
def thetaBicyclic (m p q : ℕ) :
    SimpleGraph (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) :=
  chainGraph (fun _ ↦ 0) (fun _ ↦ 1) ![m, p, q]

theorem thetaBicyclic_def (m p q : ℕ) :
    thetaBicyclic m p q = chainGraph (fun _ ↦ 0) (fun _ ↦ 1) ![m, p, q] := rfl

/-- Decidable adjacency on `thetaBicyclic m p q`. -/
instance instDecidableRelThetaBicyclic (m p q : ℕ) :
    DecidableRel (thetaBicyclic m p q).Adj :=
  inferInstanceAs
    (DecidableRel (chainGraph (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) ![m, p, q]).Adj)

@[simp, grind =]
theorem thetaBicyclic_adj_inl_inl (m p q : ℕ) (u v : Fin 2) :
    (thetaBicyclic m p q).Adj (Sum.inl u) (Sum.inl v) ↔
      u ≠ v ∧ ∃ e : Fin 3, ![m, p, q] e = 1 ∧ s((0 : Fin 2), 1) = s(u, v) := Iff.rfl

@[simp, grind =]
theorem thetaBicyclic_adj_inl_inr (m p q : ℕ) (u : Fin 2)
    (x : Σ e : Fin 3, Fin (![m, p, q] e - 1)) :
    (thetaBicyclic m p q).Adj (Sum.inl u) (Sum.inr x) ↔
      (u = 0 ∧ x.2.1 = 0) ∨ (u = 1 ∧ x.2.1 + 1 = ![m, p, q] x.1 - 1) := Iff.rfl

@[simp, grind =]
theorem thetaBicyclic_adj_inr_inl (m p q : ℕ)
    (x : Σ e : Fin 3, Fin (![m, p, q] e - 1)) (u : Fin 2) :
    (thetaBicyclic m p q).Adj (Sum.inr x) (Sum.inl u) ↔
      (u = 0 ∧ x.2.1 = 0) ∨ (u = 1 ∧ x.2.1 + 1 = ![m, p, q] x.1 - 1) := Iff.rfl

@[simp, grind =]
theorem thetaBicyclic_adj_inr_inr (m p q : ℕ)
    (x y : Σ e : Fin 3, Fin (![m, p, q] e - 1)) :
    (thetaBicyclic m p q).Adj (Sum.inr x) (Sum.inr y) ↔
      x.1 = y.1 ∧ (x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1) := Iff.rfl

/-- Exact cardinality `m + p + q - 1` of the vertex carrier
`Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)` whenever `1 ≤ m, p, q`. -/
theorem card_verts_fin2_chain3 {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) = m + p + q - 1 := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

/-- Vertex count `m + p + q - 1` of `thetaBicyclic m p q` under `IsValidThetaParams m p q`. -/
theorem IsValidThetaParams.card_verts {m p q : ℕ} (h : IsValidThetaParams m p q) :
    Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) = m + p + q - 1 :=
  card_verts_fin2_chain3 h.1 h.2.1 h.2.2.1

/-- Both branch vertices `Sum.inl b` of a valid `thetaBicyclic m p q` have degree `3`. -/
theorem degree_thetaBicyclic_inl {m p q : ℕ} (h : IsValidThetaParams m p q) (b : Fin 2) :
    (thetaBicyclic m p q).degree (Sum.inl b) = 3 := by
  have hdeg := degree_chainGraph_inl (isSimpleSubdivision_theta_iff.mpr h) b
  change (thetaBicyclic m p q).degree (Sum.inl b) = _ at hdeg
  rw [hdeg]; fin_cases b <;> decide

/-- Branch vertex `Sum.inl 0` of `thetaBicyclic m p q` has degree `3`. -/
theorem degree_thetaBicyclic_inl_zero {m p q : ℕ} (h : IsValidThetaParams m p q) :
    (thetaBicyclic m p q).degree (Sum.inl 0) = 3 := degree_thetaBicyclic_inl h 0

/-- Branch vertex `Sum.inl 1` of `thetaBicyclic m p q` has degree `3`. -/
theorem degree_thetaBicyclic_inl_one {m p q : ℕ} (h : IsValidThetaParams m p q) :
    (thetaBicyclic m p q).degree (Sum.inl 1) = 3 := degree_thetaBicyclic_inl h 1

/-- Every internal chain vertex `Sum.inr ⟨e, i⟩` of `thetaBicyclic m p q` has degree `2`. -/
theorem degree_thetaBicyclic_inr {m p q : ℕ} (h : IsValidThetaParams m p q) (e : Fin 3)
    (i : Fin (![m, p, q] e - 1)) :
    (thetaBicyclic m p q).degree (Sum.inr ⟨e, i⟩) = 2 :=
  degree_chainGraph_inr (isSimpleSubdivision_theta_iff.mpr h) e i

/-- Edge count `m + p + q` of `thetaBicyclic m p q` under `IsValidThetaParams m p q`. -/
theorem card_edgeFinset_thetaBicyclic {m p q : ℕ} (h : IsValidThetaParams m p q) :
    (thetaBicyclic m p q).edgeFinset.card = m + p + q := by
  have hc := card_edgeFinset_chainGraph (isSimpleSubdivision_theta_iff.mpr h)
  change (thetaBicyclic m p q).edgeFinset.card = _ at hc
  rw [hc, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Every valid theta graph `thetaBicyclic m p q` is connected. -/
theorem connected_thetaBicyclic {m p q : ℕ} (h : IsValidThetaParams m p q) :
    (thetaBicyclic m p q).Connected := by
  rw [thetaBicyclic_def, connected_chainGraph_iff (isSimpleSubdivision_theta_iff.mpr h)]
  intro u v; fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · exact .single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · exact .refl

/-- Every valid theta graph `thetaBicyclic m p q` is bicyclic. -/
theorem isBicyclic_thetaBicyclic {m p q : ℕ} (h : IsValidThetaParams m p q) :
    (thetaBicyclic m p q).IsBicyclic := by
  rw [isBicyclic_iff, card_edgeFinset_thetaBicyclic h, h.card_verts]
  have hm := h.1
  exact ⟨connected_thetaBicyclic h, by omega⟩

/-- Every valid theta graph `thetaBicyclic m p q` belongs to $\mathbb{B}_{m + p + q - 1}$. -/
theorem isInB_thetaBicyclic {m p q : ℕ} (h : IsValidThetaParams m p q) :
    IsInB (thetaBicyclic m p q) (m + p + q - 1) :=
  ⟨isBicyclic_thetaBicyclic h, h.card_verts⟩

/-- Canonical graph isomorphism `P(m, p, q) ≃g P(p, m, q)` swapping the first two chains. -/
def thetaBicyclicSwap12Iso (m p q : ℕ) : thetaBicyclic m p q ≃g thetaBicyclic p m q :=
  chainGraphReindexIso (Equiv.refl (Fin 2)) (Equiv.swap (0 : Fin 3) 1) (fun _ ↦ false)
    (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Canonical graph isomorphism `P(m, p, q) ≃g P(m, q, p)` swapping the last two chains. -/
def thetaBicyclicSwap23Iso (m p q : ℕ) : thetaBicyclic m p q ≃g thetaBicyclic m q p :=
  chainGraphReindexIso (Equiv.refl (Fin 2)) (Equiv.swap (1 : Fin 3) 2) (fun _ ↦ false)
    (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Canonical graph isomorphism `P(m, p, q) ≃g P(q, p, m)` swapping the first and third chains. -/
def thetaBicyclicSwap13Iso (m p q : ℕ) : thetaBicyclic m p q ≃g thetaBicyclic q p m :=
  chainGraphReindexIso (Equiv.refl (Fin 2)) (Equiv.swap (0 : Fin 3) 2) (fun _ ↦ false)
    (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] theorem thetaBicyclicSwap12Iso_inl (m p q : ℕ) (b : Fin 2) :
    thetaBicyclicSwap12Iso m p q (Sum.inl b) = Sum.inl b := rfl
@[simp] theorem thetaBicyclicSwap23Iso_inl (m p q : ℕ) (b : Fin 2) :
    thetaBicyclicSwap23Iso m p q (Sum.inl b) = Sum.inl b := rfl
@[simp] theorem thetaBicyclicSwap13Iso_inl (m p q : ℕ) (b : Fin 2) :
    thetaBicyclicSwap13Iso m p q (Sum.inl b) = Sum.inl b := rfl

/-- Spectral radius symmetry `ρ(P(m, p, q)) = ρ(P(p, m, q))`. -/
theorem adjSpectralRadius_thetaBicyclic_swap12 (m p q : ℕ) :
    (thetaBicyclic m p q).adjSpectralRadius = (thetaBicyclic p m q).adjSpectralRadius :=
  (thetaBicyclicSwap12Iso m p q).adjSpectralRadius_eq

/-- Spectral radius symmetry `ρ(P(m, p, q)) = ρ(P(m, q, p))`. -/
theorem adjSpectralRadius_thetaBicyclic_swap23 (m p q : ℕ) :
    (thetaBicyclic m p q).adjSpectralRadius = (thetaBicyclic m q p).adjSpectralRadius :=
  (thetaBicyclicSwap23Iso m p q).adjSpectralRadius_eq

/-- Spectral radius symmetry `ρ(P(m, p, q)) = ρ(P(q, p, m))`. -/
theorem adjSpectralRadius_thetaBicyclic_swap13 (m p q : ℕ) :
    (thetaBicyclic m p q).adjSpectralRadius = (thetaBicyclic q p m).adjSpectralRadius :=
  (thetaBicyclicSwap13Iso m p q).adjSpectralRadius_eq

/-- Subdividing the terminal edge of chain `0` in `thetaBicyclic m p q` yields a graph isomorphic
to `thetaBicyclic (m + 1) p q`. -/
def thetaBicyclicSubdivideFirstIso {m p q : ℕ} (h : IsValidThetaParams m p q) :
    (thetaBicyclic m p q).subdivideEdge
      s(chainEdgeLeft (isSimpleSubdivision_theta_iff.mpr h) 0, Sum.inl 1) ≃g
      thetaBicyclic (m + 1) p q :=
  chainGraphSubdivideIsoOfEq (isSimpleSubdivision_theta_iff.mpr h) 0
    (fun e ↦ by fin_cases e <;> simp)

/-- Subdividing the terminal edge of chain `1` in `thetaBicyclic m p q` yields a graph isomorphic
to `thetaBicyclic m (p + 1) q`. -/
def thetaBicyclicSubdivideSecondIso {m p q : ℕ} (h : IsValidThetaParams m p q) :
    (thetaBicyclic m p q).subdivideEdge
      s(chainEdgeLeft (isSimpleSubdivision_theta_iff.mpr h) 1, Sum.inl 1) ≃g
      thetaBicyclic m (p + 1) q :=
  chainGraphSubdivideIsoOfEq (isSimpleSubdivision_theta_iff.mpr h) 1
    (fun e ↦ by fin_cases e <;> simp)

/-- Subdividing the terminal edge of chain `2` in `thetaBicyclic m p q` yields a graph isomorphic
to `thetaBicyclic m p (q + 1)`. -/
def thetaBicyclicSubdivideThirdIso {m p q : ℕ} (h : IsValidThetaParams m p q) :
    (thetaBicyclic m p q).subdivideEdge
      s(chainEdgeLeft (isSimpleSubdivision_theta_iff.mpr h) 2, Sum.inl 1) ≃g
      thetaBicyclic m p (q + 1) :=
  chainGraphSubdivideIsoOfEq (isSimpleSubdivision_theta_iff.mpr h) 2
    (fun e ↦ by fin_cases e <;> simp)

/-- Internal-path edge subdivision witness incrementing `m` to `m + 1` in `thetaBicyclic m p q`. -/
theorem exists_subdivideEdge_iso_thetaBicyclic_succ_first {m p q : ℕ}
    (h : IsValidThetaParams m p q) :
    ∃ (u v : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1))
      (w : (thetaBicyclic m p q).Walk (Sum.inl 0) (Sum.inl 1)),
      (thetaBicyclic m p q).Adj u v ∧ s(u, v) ∈ w.edges ∧ w.IsInternalPath ∧
      Nonempty ((thetaBicyclic m p q).subdivideEdge s(u, v) ≃g thetaBicyclic (m + 1) p q) :=
  exists_subdivideEdge_iso_chainGraph_of_ne (isSimpleSubdivision_theta_iff.mpr h) 0 (by decide)
    (degree_thetaBicyclic_inl_zero h).ge (degree_thetaBicyclic_inl_one h).ge
    (fun e ↦ by fin_cases e <;> simp)

/-- Internal-path edge subdivision witness incrementing `p` to `p + 1` in `thetaBicyclic m p q`. -/
theorem exists_subdivideEdge_iso_thetaBicyclic_succ_second {m p q : ℕ}
    (h : IsValidThetaParams m p q) :
    ∃ (u v : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1))
      (w : (thetaBicyclic m p q).Walk (Sum.inl 0) (Sum.inl 1)),
      (thetaBicyclic m p q).Adj u v ∧ s(u, v) ∈ w.edges ∧ w.IsInternalPath ∧
      Nonempty ((thetaBicyclic m p q).subdivideEdge s(u, v) ≃g thetaBicyclic m (p + 1) q) :=
  exists_subdivideEdge_iso_chainGraph_of_ne (isSimpleSubdivision_theta_iff.mpr h) 1 (by decide)
    (degree_thetaBicyclic_inl_zero h).ge (degree_thetaBicyclic_inl_one h).ge
    (fun e ↦ by fin_cases e <;> simp)

/-- Internal-path edge subdivision witness incrementing `q` to `q + 1` in `thetaBicyclic m p q`. -/
theorem exists_subdivideEdge_iso_thetaBicyclic_succ_third {m p q : ℕ}
    (h : IsValidThetaParams m p q) :
    ∃ (u v : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1))
      (w : (thetaBicyclic m p q).Walk (Sum.inl 0) (Sum.inl 1)),
      (thetaBicyclic m p q).Adj u v ∧ s(u, v) ∈ w.edges ∧ w.IsInternalPath ∧
      Nonempty ((thetaBicyclic m p q).subdivideEdge s(u, v) ≃g thetaBicyclic m p (q + 1)) :=
  exists_subdivideEdge_iso_chainGraph_of_ne (isSimpleSubdivision_theta_iff.mpr h) 2 (by decide)
    (degree_thetaBicyclic_inl_zero h).ge (degree_thetaBicyclic_inl_one h).ge
    (fun e ↦ by fin_cases e <;> simp)

end ThetaBicyclic

/-! ### 5. Coalesced-Cycle Bicyclic Graphs `C(m, q)` (`coalescedCycles`) -/

section CoalescedCycles

/-- Characterization of `IsSimpleSubdivision` for the two-loop coalesced-cycles parameters. -/
@[grind =]
theorem isSimpleSubdivision_coalesced_iff {m q : ℕ} :
    IsSimpleSubdivision (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ ↦ 0) ![m, q] ↔ 3 ≤ m ∧ 3 ≤ q := by
  rw [isSimpleSubdivision_iff]
  refine ⟨fun ⟨_, hloop, _⟩ ↦ ⟨hloop 0 rfl, hloop 1 rfl⟩, fun ⟨hm, hq⟩ ↦
    ⟨fun e ↦ by fin_cases e <;> simp <;> omega, fun e _ ↦ by fin_cases e <;> simpa,
      fun e₁ _ _ hl₁ _ ↦ ?_⟩⟩
  exfalso; fin_cases e₁ <;> simp at hl₁ <;> omega

/-- The coalesced-cycles bicyclic graph $C(m, q)$ obtained by identifying one vertex of a cycle
of length `m` and one vertex of a cycle of length `q`. -/
def coalescedCycles (m q : ℕ) :
    SimpleGraph (Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1)) :=
  chainGraph (fun _ ↦ 0) (fun _ ↦ 0) ![m, q]

theorem coalescedCycles_def (m q : ℕ) :
    coalescedCycles m q = chainGraph (fun _ ↦ 0) (fun _ ↦ 0) ![m, q] := rfl

/-- Decidable adjacency on `coalescedCycles m q`. -/
instance instDecidableRelCoalescedCycles (m q : ℕ) :
    DecidableRel (coalescedCycles m q).Adj :=
  inferInstanceAs
    (DecidableRel (chainGraph (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ ↦ 0) ![m, q]).Adj)

@[simp, grind =]
theorem coalescedCycles_adj_inl_inl (m q : ℕ) (u v : Fin 1) :
    (coalescedCycles m q).Adj (Sum.inl u) (Sum.inl v) ↔ False := by
  change (u ≠ v ∧ _) ↔ False; simp [Subsingleton.elim u v]

@[simp, grind =]
theorem coalescedCycles_adj_inl_inr (m q : ℕ) (u : Fin 1)
    (x : Σ e : Fin 2, Fin (![m, q] e - 1)) :
    (coalescedCycles m q).Adj (Sum.inl u) (Sum.inr x) ↔
      (u = 0 ∧ x.2.1 = 0) ∨ (u = 0 ∧ x.2.1 + 1 = ![m, q] x.1 - 1) := Iff.rfl

@[simp, grind =]
theorem coalescedCycles_adj_inr_inl (m q : ℕ)
    (x : Σ e : Fin 2, Fin (![m, q] e - 1)) (u : Fin 1) :
    (coalescedCycles m q).Adj (Sum.inr x) (Sum.inl u) ↔
      (u = 0 ∧ x.2.1 = 0) ∨ (u = 0 ∧ x.2.1 + 1 = ![m, q] x.1 - 1) := Iff.rfl

@[simp, grind =]
theorem coalescedCycles_adj_inr_inr (m q : ℕ)
    (x y : Σ e : Fin 2, Fin (![m, q] e - 1)) :
    (coalescedCycles m q).Adj (Sum.inr x) (Sum.inr y) ↔
      x.1 = y.1 ∧ (x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1) := Iff.rfl

/-- Exact cardinality `m + q - 1` of the vertex carrier `Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1)`
of `coalescedCycles m q` whenever `1 ≤ m` and `1 ≤ q`. -/
theorem card_verts_fin1_chain2 {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    Fintype.card (Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1)) = m + q - 1 := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- The shared vertex `Sum.inl b` of `coalescedCycles m q` (`3 ≤ m`, `3 ≤ q`) has degree `4`. -/
theorem degree_coalescedCycles_inl {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) (b : Fin 1) :
    (coalescedCycles m q).degree (Sum.inl b) = 4 := by
  have hdeg := degree_chainGraph_inl (isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩) b
  change (coalescedCycles m q).degree (Sum.inl b) = _ at hdeg
  rw [hdeg]; fin_cases b; decide

/-- The shared vertex `Sum.inl 0` of `coalescedCycles m q` (`3 ≤ m`, `3 ≤ q`) has degree `4`. -/
theorem degree_coalescedCycles_inl_zero {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    (coalescedCycles m q).degree (Sum.inl 0) = 4 := degree_coalescedCycles_inl hm hq 0

/-- Every non-central vertex `Sum.inr ⟨e, i⟩` of `coalescedCycles m q` (`3 ≤ m`, `3 ≤ q`) has
degree `2`. -/
theorem degree_coalescedCycles_inr {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) (e : Fin 2)
    (i : Fin (![m, q] e - 1)) :
    (coalescedCycles m q).degree (Sum.inr ⟨e, i⟩) = 2 :=
  degree_chainGraph_inr (isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩) e i

/-- Edge count `m + q` of `coalescedCycles m q` when `3 ≤ m` and `3 ≤ q`. -/
theorem card_edgeFinset_coalescedCycles {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    (coalescedCycles m q).edgeFinset.card = m + q := by
  have hc := card_edgeFinset_chainGraph (isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩)
  change (coalescedCycles m q).edgeFinset.card = _ at hc
  rw [hc, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Every valid coalesced-cycles graph `coalescedCycles m q` (`3 ≤ m`, `3 ≤ q`) is connected. -/
theorem connected_coalescedCycles {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    (coalescedCycles m q).Connected := by
  rw [coalescedCycles_def,
    connected_chainGraph_iff (isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩)]
  intro u v; rw [Subsingleton.elim u v]

/-- Every valid coalesced-cycles graph `coalescedCycles m q` (`3 ≤ m`, `3 ≤ q`) is bicyclic. -/
theorem isBicyclic_coalescedCycles {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    (coalescedCycles m q).IsBicyclic := by
  rw [isBicyclic_iff, card_edgeFinset_coalescedCycles hm hq,
    card_verts_fin1_chain2 (by omega) (by omega)]
  exact ⟨connected_coalescedCycles hm hq, by omega⟩

/-- Every valid coalesced-cycles graph `coalescedCycles m q` (`3 ≤ m`, `3 ≤ q`) belongs to
$\mathbb{B}_{m + q - 1}$. -/
theorem isInB_coalescedCycles {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    IsInB (coalescedCycles m q) (m + q - 1) :=
  ⟨isBicyclic_coalescedCycles hm hq, card_verts_fin1_chain2 (by omega) (by omega)⟩

/-- Canonical graph isomorphism `C(m, q) ≃g C(q, m)` swapping the two cycles. -/
def coalescedCyclesSwapIso (m q : ℕ) : coalescedCycles m q ≃g coalescedCycles q m :=
  chainGraphReindexIso (Equiv.refl (Fin 1)) (Equiv.swap (0 : Fin 2) 1) (fun _ ↦ false)
    (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] theorem coalescedCyclesSwapIso_inl (m q : ℕ) (b : Fin 1) :
    coalescedCyclesSwapIso m q (Sum.inl b) = Sum.inl b := rfl

/-- Spectral radius symmetry `ρ(C(m, q)) = ρ(C(q, m))`. -/
theorem adjSpectralRadius_coalescedCycles_swap (m q : ℕ) :
    (coalescedCycles m q).adjSpectralRadius = (coalescedCycles q m).adjSpectralRadius :=
  (coalescedCyclesSwapIso m q).adjSpectralRadius_eq

/-- Subdividing the terminal edge of cycle `0` in `coalescedCycles m q` yields a graph isomorphic
to `coalescedCycles (m + 1) q`. -/
def coalescedCyclesSubdivideFirstIso {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    (coalescedCycles m q).subdivideEdge
      s(chainEdgeLeft (isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩) 0, Sum.inl 0) ≃g
      coalescedCycles (m + 1) q :=
  chainGraphSubdivideIsoOfEq (isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩) 0
    (fun e ↦ by fin_cases e <;> simp)

/-- Subdividing the terminal edge of cycle `1` in `coalescedCycles m q` yields a graph isomorphic
to `coalescedCycles m (q + 1)`. -/
def coalescedCyclesSubdivideSecondIso {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    (coalescedCycles m q).subdivideEdge
      s(chainEdgeLeft (isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩) 1, Sum.inl 0) ≃g
      coalescedCycles m (q + 1) :=
  chainGraphSubdivideIsoOfEq (isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩) 1
    (fun e ↦ by fin_cases e <;> simp)

/-- Internal-cycle edge subdivision witness incrementing `m` to `m + 1` in `coalescedCycles m q`. -/
theorem exists_subdivideEdge_iso_coalescedCycles_succ_first {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    ∃ (u v : Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1))
      (c : (coalescedCycles m q).Walk (Sum.inl 0) (Sum.inl 0)),
      (coalescedCycles m q).Adj u v ∧ s(u, v) ∈ c.edges ∧ c.IsInternalCycle ∧
      Nonempty ((coalescedCycles m q).subdivideEdge s(u, v) ≃g coalescedCycles (m + 1) q) :=
  exists_subdivideEdge_iso_chainGraph_of_eq (isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩) 0 rfl
    (Nat.le_trans (by decide : 3 ≤ 4) (degree_coalescedCycles_inl_zero hm hq).ge)
    (fun e ↦ by fin_cases e <;> simp)

/-- Internal-cycle edge subdivision witness incrementing `q` to `q + 1` in `coalescedCycles m q`. -/
theorem exists_subdivideEdge_iso_coalescedCycles_succ_second {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    ∃ (u v : Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1))
      (c : (coalescedCycles m q).Walk (Sum.inl 0) (Sum.inl 0)),
      (coalescedCycles m q).Adj u v ∧ s(u, v) ∈ c.edges ∧ c.IsInternalCycle ∧
      Nonempty ((coalescedCycles m q).subdivideEdge s(u, v) ≃g coalescedCycles m (q + 1)) :=
  exists_subdivideEdge_iso_chainGraph_of_eq (isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩) 1 rfl
    (Nat.le_trans (by decide : 3 ≤ 4) (degree_coalescedCycles_inl_zero hm hq).ge)
    (fun e ↦ by fin_cases e <;> simp)

end CoalescedCycles

/-! ### 6. Dumbbell Bicyclic Graphs `B(m, p, q)` (`dumbbellBicyclic`) -/

section DumbbellBicyclic

/-- Characterization of `IsSimpleSubdivision` for the dumbbell bicyclic parameters. -/
@[grind =]
theorem isSimpleSubdivision_dumbbell_iff {m p q : ℕ} :
    IsSimpleSubdivision (![0, 0, 1] : Fin 3 → Fin 2) ![0, 1, 1] ![m, p, q] ↔
      3 ≤ m ∧ 1 ≤ p ∧ 3 ≤ q := by
  rw [isSimpleSubdivision_iff]
  refine ⟨fun ⟨h1, hloop, _⟩ ↦ ⟨hloop 0 rfl, h1 1, hloop 2 rfl⟩, fun ⟨hm, hp, hq⟩ ↦
    ⟨fun e ↦ by fin_cases e <;> simp <;> omega,
      fun e heq ↦ by fin_cases e <;> simp at heq ⊢ <;> omega,
      fun e₁ e₂ hne hl₁ hl₂ ↦ ?_⟩⟩
  exfalso; fin_cases e₁ <;> fin_cases e₂ <;> simp at hne hl₁ hl₂ <;> omega

/-- The dumbbell bicyclic graph $B(m, p, q)$ obtained by attaching a cycle of length `m` (chain `0`
at branch vertex `0`) and a cycle of length `q` (chain `2` at branch vertex `1`) to the two
endpoints of a path of length `p` (chain `1` from `0` to `1`). -/
def dumbbellBicyclic (m p q : ℕ) :
    SimpleGraph (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) :=
  chainGraph ![0, 0, 1] ![0, 1, 1] ![m, p, q]

theorem dumbbellBicyclic_def (m p q : ℕ) :
    dumbbellBicyclic m p q = chainGraph ![0, 0, 1] ![0, 1, 1] ![m, p, q] := rfl

/-- Decidable adjacency on `dumbbellBicyclic m p q`. -/
instance instDecidableRelDumbbellBicyclic (m p q : ℕ) :
    DecidableRel (dumbbellBicyclic m p q).Adj :=
  inferInstanceAs
    (DecidableRel (chainGraph (![0, 0, 1] : Fin 3 → Fin 2) ![0, 1, 1] ![m, p, q]).Adj)

@[simp, grind =]
theorem dumbbellBicyclic_adj_inl_inl (m p q : ℕ) (u v : Fin 2) :
    (dumbbellBicyclic m p q).Adj (Sum.inl u) (Sum.inl v) ↔
      u ≠ v ∧ ∃ e : Fin 3, ![m, p, q] e = 1 ∧
        s((![0, 0, 1] : Fin 3 → Fin 2) e, (![0, 1, 1] : Fin 3 → Fin 2) e) = s(u, v) := Iff.rfl

@[simp, grind =]
theorem dumbbellBicyclic_adj_inl_inr (m p q : ℕ) (u : Fin 2)
    (x : Σ e : Fin 3, Fin (![m, p, q] e - 1)) :
    (dumbbellBicyclic m p q).Adj (Sum.inl u) (Sum.inr x) ↔
      (u = (![0, 0, 1] : Fin 3 → Fin 2) x.1 ∧ x.2.1 = 0) ∨
        (u = (![0, 1, 1] : Fin 3 → Fin 2) x.1 ∧ x.2.1 + 1 = ![m, p, q] x.1 - 1) := Iff.rfl

@[simp, grind =]
theorem dumbbellBicyclic_adj_inr_inl (m p q : ℕ)
    (x : Σ e : Fin 3, Fin (![m, p, q] e - 1)) (u : Fin 2) :
    (dumbbellBicyclic m p q).Adj (Sum.inr x) (Sum.inl u) ↔
      (u = (![0, 0, 1] : Fin 3 → Fin 2) x.1 ∧ x.2.1 = 0) ∨
        (u = (![0, 1, 1] : Fin 3 → Fin 2) x.1 ∧ x.2.1 + 1 = ![m, p, q] x.1 - 1) := Iff.rfl

@[simp, grind =]
theorem dumbbellBicyclic_adj_inr_inr (m p q : ℕ)
    (x y : Σ e : Fin 3, Fin (![m, p, q] e - 1)) :
    (dumbbellBicyclic m p q).Adj (Sum.inr x) (Sum.inr y) ↔
      x.1 = y.1 ∧ (x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1) := Iff.rfl

/-- Both branch vertices `Sum.inl b` of `dumbbellBicyclic m p q` (`3 ≤ m`, `1 ≤ p`, `3 ≤ q`) have
degree `3`. -/
theorem degree_dumbbellBicyclic_inl {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q)
    (b : Fin 2) :
    (dumbbellBicyclic m p q).degree (Sum.inl b) = 3 := by
  have hdeg := degree_chainGraph_inl (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩) b
  change (dumbbellBicyclic m p q).degree (Sum.inl b) = _ at hdeg
  rw [hdeg]; fin_cases b <;> decide

/-- Branch vertex `Sum.inl 0` of `dumbbellBicyclic m p q` (`3 ≤ m`, `1 ≤ p`, `3 ≤ q`) has
degree `3`. -/
theorem degree_dumbbellBicyclic_inl_zero {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic m p q).degree (Sum.inl 0) = 3 := degree_dumbbellBicyclic_inl hm hp hq 0

/-- Branch vertex `Sum.inl 1` of `dumbbellBicyclic m p q` (`3 ≤ m`, `1 ≤ p`, `3 ≤ q`) has
degree `3`. -/
theorem degree_dumbbellBicyclic_inl_one {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic m p q).degree (Sum.inl 1) = 3 := degree_dumbbellBicyclic_inl hm hp hq 1

/-- Every internal chain vertex `Sum.inr ⟨e, i⟩` of `dumbbellBicyclic m p q` (`3 ≤ m`, `1 ≤ p`,
`3 ≤ q`) has degree `2`. -/
theorem degree_dumbbellBicyclic_inr {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q)
    (e : Fin 3) (i : Fin (![m, p, q] e - 1)) :
    (dumbbellBicyclic m p q).degree (Sum.inr ⟨e, i⟩) = 2 :=
  degree_chainGraph_inr (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩) e i

/-- Edge count `m + p + q` of `dumbbellBicyclic m p q` when `3 ≤ m`, `1 ≤ p`, and `3 ≤ q`. -/
theorem card_edgeFinset_dumbbellBicyclic {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic m p q).edgeFinset.card = m + p + q := by
  have hc := card_edgeFinset_chainGraph (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩)
  change (dumbbellBicyclic m p q).edgeFinset.card = _ at hc
  rw [hc, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Every valid dumbbell graph `dumbbellBicyclic m p q` (`3 ≤ m`, `1 ≤ p`, `3 ≤ q`) is
connected. -/
theorem connected_dumbbellBicyclic {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic m p q).Connected := by
  rw [dumbbellBicyclic_def,
    connected_chainGraph_iff (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩)]
  intro u v; fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · exact .single ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · exact .refl

/-- Every valid dumbbell graph `dumbbellBicyclic m p q` (`3 ≤ m`, `1 ≤ p`, `3 ≤ q`) is
bicyclic. -/
theorem isBicyclic_dumbbellBicyclic {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic m p q).IsBicyclic := by
  rw [isBicyclic_iff, card_edgeFinset_dumbbellBicyclic hm hp hq,
    card_verts_fin2_chain3 (by omega) hp (by omega)]
  exact ⟨connected_dumbbellBicyclic hm hp hq, by omega⟩

/-- Every valid dumbbell graph `dumbbellBicyclic m p q` (`3 ≤ m`, `1 ≤ p`, `3 ≤ q`) belongs to
$\mathbb{B}_{m + p + q - 1}$. -/
theorem isInB_dumbbellBicyclic {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    IsInB (dumbbellBicyclic m p q) (m + p + q - 1) :=
  ⟨isBicyclic_dumbbellBicyclic hm hp hq, card_verts_fin2_chain3 (by omega) hp (by omega)⟩

/-- Canonical reflection isomorphism `B(m, p, q) ≃g B(q, p, m)` swapping branch vertices `0 ↔ 1`,
swapping end-cycles `0 ↔ 2`, and reversing the bridge chain `1`. -/
def dumbbellBicyclicSymmIso (m p q : ℕ) :
    dumbbellBicyclic m p q ≃g dumbbellBicyclic q p m :=
  chainGraphReindexIso (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 3) 2) ![false, true, false]
    (fun e ↦ by fin_cases e <;> rfl)
    (fun e ↦ by fin_cases e <;> decide)
    (fun e ↦ by fin_cases e <;> decide)

@[simp] theorem dumbbellBicyclicSymmIso_inl (m p q : ℕ) (b : Fin 2) :
    dumbbellBicyclicSymmIso m p q (Sum.inl b) = Sum.inl (Equiv.swap (0 : Fin 2) 1 b) := rfl

/-- Spectral radius symmetry `ρ(B(m, p, q)) = ρ(B(q, p, m))`. -/
theorem adjSpectralRadius_dumbbellBicyclic_symm (m p q : ℕ) :
    (dumbbellBicyclic m p q).adjSpectralRadius = (dumbbellBicyclic q p m).adjSpectralRadius :=
  (dumbbellBicyclicSymmIso m p q).adjSpectralRadius_eq

/-- Subdividing the terminal edge of cycle `0` in `dumbbellBicyclic m p q` yields a graph
isomorphic to `dumbbellBicyclic (m + 1) p q`. -/
def dumbbellBicyclicSubdivideFirstIso {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic m p q).subdivideEdge
      s(chainEdgeLeft (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩) 0, Sum.inl 0) ≃g
      dumbbellBicyclic (m + 1) p q :=
  chainGraphSubdivideIsoOfEq (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩) 0
    (fun e ↦ by fin_cases e <;> simp)

/-- Subdividing the terminal edge of bridge `1` in `dumbbellBicyclic m p q` yields a graph
isomorphic to `dumbbellBicyclic m (p + 1) q`. -/
def dumbbellBicyclicSubdivideSecondIso {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic m p q).subdivideEdge
      s(chainEdgeLeft (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩) 1, Sum.inl 1) ≃g
      dumbbellBicyclic m (p + 1) q :=
  chainGraphSubdivideIsoOfEq (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩) 1
    (fun e ↦ by fin_cases e <;> simp)

/-- Subdividing the terminal edge of cycle `2` in `dumbbellBicyclic m p q` yields a graph
isomorphic to `dumbbellBicyclic m p (q + 1)`. -/
def dumbbellBicyclicSubdivideThirdIso {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic m p q).subdivideEdge
      s(chainEdgeLeft (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩) 2, Sum.inl 1) ≃g
      dumbbellBicyclic m p (q + 1) :=
  chainGraphSubdivideIsoOfEq (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩) 2
    (fun e ↦ by fin_cases e <;> simp)

/-- Internal-cycle edge subdivision witness incrementing `m` to `m + 1` in
`dumbbellBicyclic m p q`. -/
theorem exists_subdivideEdge_iso_dumbbellBicyclic_succ_first {m p q : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    ∃ (u v : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1))
      (c : (dumbbellBicyclic m p q).Walk (Sum.inl 0) (Sum.inl 0)),
      (dumbbellBicyclic m p q).Adj u v ∧ s(u, v) ∈ c.edges ∧ c.IsInternalCycle ∧
      Nonempty ((dumbbellBicyclic m p q).subdivideEdge s(u, v) ≃g dumbbellBicyclic (m + 1) p q) :=
  exists_subdivideEdge_iso_chainGraph_of_eq (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩)
    0 rfl (degree_dumbbellBicyclic_inl_zero hm hp hq).ge (fun e ↦ by fin_cases e <;> simp)

/-- Internal-path edge subdivision witness incrementing `p` to `p + 1` in
`dumbbellBicyclic m p q`. -/
theorem exists_subdivideEdge_iso_dumbbellBicyclic_succ_second {m p q : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    ∃ (u v : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1))
      (w : (dumbbellBicyclic m p q).Walk (Sum.inl 0) (Sum.inl 1)),
      (dumbbellBicyclic m p q).Adj u v ∧ s(u, v) ∈ w.edges ∧ w.IsInternalPath ∧
      Nonempty ((dumbbellBicyclic m p q).subdivideEdge s(u, v) ≃g dumbbellBicyclic m (p + 1) q) :=
  exists_subdivideEdge_iso_chainGraph_of_ne (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩)
    1 (by decide) (degree_dumbbellBicyclic_inl_zero hm hp hq).ge
    (degree_dumbbellBicyclic_inl_one hm hp hq).ge (fun e ↦ by fin_cases e <;> simp)

/-- Internal-cycle edge subdivision witness incrementing `q` to `q + 1` in
`dumbbellBicyclic m p q`. -/
theorem exists_subdivideEdge_iso_dumbbellBicyclic_succ_third {m p q : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    ∃ (u v : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1))
      (c : (dumbbellBicyclic m p q).Walk (Sum.inl 1) (Sum.inl 1)),
      (dumbbellBicyclic m p q).Adj u v ∧ s(u, v) ∈ c.edges ∧ c.IsInternalCycle ∧
      Nonempty ((dumbbellBicyclic m p q).subdivideEdge s(u, v) ≃g dumbbellBicyclic m p (q + 1)) :=
  exists_subdivideEdge_iso_chainGraph_of_eq (isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩)
    2 rfl (degree_dumbbellBicyclic_inl_one hm hp hq).ge (fun e ↦ by fin_cases e <;> simp)

end DumbbellBicyclic

end Papers.arxiv_2304_06290
