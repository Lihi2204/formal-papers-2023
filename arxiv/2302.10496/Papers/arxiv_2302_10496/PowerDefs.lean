module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
public import PaperLib.LinearAlgebra.NonnegativeTensor.TraceFormula
public import Papers.arxiv_2302_10496.Defs

import Mathlib.Data.Set.Card

/-!
# Power Hypergraphs, Adjacency Tensors, Spectra, and Motif Weights

This module constructs the `k`-power hypergraph `G^{(k)}` of a simple graph `G` and its spectral
invariants on the canonical `Hypergraph` and `Hypermatrix` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), using `Hypermatrix.exists_hypermatrixDetPoly`
and `Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum` (both proved in
`PaperLib.LinearAlgebra.NonnegativeTensor` under standard Lean axioms):

1. **Power vertices and hyperedges**: `PowerVert`, `instFintypePowerVert`, `card_powerVert`,
   `powerHyperedge`, `powerHyperedgeFinset`, `ncard_powerHyperedge`, `powerHyperedge_injective`,
   `mem_powerHyperedge_unique_of_inr`, and `mem_powerHyperedge_inter_of_ne`.
2. **Power hypergraph structure**: `powerHypergraph`, `isUniform_powerHypergraph`,
   `powerHypergraph_isConnected_of_connected`, `powerVertEquiv`, and `powerHypergraphIso`.
3. **Adjacency tensor and spectral invariants**: `powerAdjTensor`, `powerAdjTensorC`,
   `powerCharpoly`, `powerSpectralMoment`, `powerSpectralRadius`, their symmetry, nonnegativity,
   weak irreducibility for connected `G`, graph-isomorphism invariance, monicity, and degree.
4. **Scalar motif weights**: `powerMomentWeight`, its evaluation at `k = 2`, positivity for `k ≥ 2`,
   and the tree specialization.
-/

public section

namespace Papers.arxiv_2302_10496

open scoped Finset Polynomial

/-! ### 1. Vertices and Hyperedges of the `k`-Power Hypergraph -/

/-- Vertex type of the `k`-power hypergraph `G^{(k)}`: original vertices `V` (left) together with
`k - 2` cored vertices `(e, i)` inserted on each edge `e ∈ G.edgeSet` (right). -/
abbrev PowerVert {V : Type*} (G : SimpleGraph V) (k : ℕ) : Type _ :=
  V ⊕ (G.edgeSet × Fin (k - 2))

/-- Finite type instance on `PowerVert G k` whenever `V` is finite. -/
noncomputable instance instFintypePowerVert {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Fintype (PowerVert G k) :=
  Fintype.ofFinite (PowerVert G k)

/-- Cardinality of `PowerVert G k` expressed via `Nat.card G.edgeSet`. -/
theorem card_powerVert_eq_natCard {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Fintype.card (PowerVert G k) = Fintype.card V + Nat.card G.edgeSet * (k - 2) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let instSum : Fintype (PowerVert G k) :=
    @instFintypeSum V (G.edgeSet × Fin (k - 2)) _ inferInstance
  have hcard : @Fintype.card (PowerVert G k) instSum =
      Fintype.card V + Fintype.card G.edgeSet * (k - 2) := by
    change @Fintype.card (V ⊕ (G.edgeSet × Fin (k - 2))) instSum = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [Subsingleton.elim (instFintypePowerVert G k) instSum, hcard, Nat.card_eq_fintype_card]

/-- Cardinality of `PowerVert G k`: `|V(G^{(k)})| = |V(G)| + |E(G)| * (k - 2)`. -/
theorem card_powerVert {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Fintype.card (PowerVert G k) = Fintype.card V + #G.edgeFinset * (k - 2) := by
  rw [card_powerVert_eq_natCard]
  simp [SimpleGraph.edgeFinset]

/-- The hyperedge of `G^{(k)}` corresponding to an edge `e : G.edgeSet`, consisting of the two
endpoints of `e` together with the `k - 2` cored vertices `(e, i)`. -/
def powerHyperedge {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    Set (PowerVert G k) :=
  { x : PowerVert G k | match x with | Sum.inl v => v ∈ e.1 | Sum.inr p => p.1 = e }

/-- Unapplied definition of `powerHyperedge`. -/
theorem powerHyperedge_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    powerHyperedge G k e =
      { x : PowerVert G k | match x with | Sum.inl v => v ∈ e.1 | Sum.inr p => p.1 = e } := by
  rfl

/-- Original-vertex membership in `powerHyperedge G k e`. -/
@[simp]
theorem mem_powerHyperedge_inl_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet)
    (v : V) : Sum.inl v ∈ powerHyperedge G k e ↔ v ∈ e.1 := by
  rfl

/-- Cored-vertex membership in `powerHyperedge G k e`. -/
@[simp]
theorem mem_powerHyperedge_inr_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet)
    (p : G.edgeSet × Fin (k - 2)) : Sum.inr p ∈ powerHyperedge G k e ↔ p.1 = e := by
  rfl

/-- Decomposition of `powerHyperedge G k e` into its original endpoints and its cored vertices. -/
private theorem powerHyperedge_eq_union {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    powerHyperedge G k e =
      Sum.inl '' { v : V | v ∈ e.1 } ∪ Set.range (fun i : Fin (k - 2) ↦ Sum.inr (e, i)) := by
  ext x
  cases x with
  | inl v =>
    simp
  | inr p =>
    rcases p with ⟨e', i⟩
    simp only [mem_powerHyperedge_inr_iff, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
      reduceCtorEq, and_false, exists_false, Set.mem_range, Sum.inr.injEq, Prod.mk.injEq,
      false_or]
    constructor
    · rintro rfl
      exact ⟨i, rfl, rfl⟩
    · rintro ⟨_, rfl, _⟩
      rfl

/-- Every hyperedge of `G^{(k)}` is finite. -/
theorem finite_powerHyperedge {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    (powerHyperedge G k e).Finite := by
  rw [powerHyperedge_eq_union]
  refine Set.Finite.union ?_ (Set.finite_range _)
  refine Set.Finite.image Sum.inl ?_
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hset : { w : V | w ∈ s(u, v) } = {u, v} := by
      ext w
      simp [Sym2.mem_iff]
    rw [hset]
    exact Set.toFinite _

/-- The hyperedge `powerHyperedge G k e` packaged as a `Finset (PowerVert G k)`. -/
noncomputable def powerHyperedgeFinset {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    Finset (PowerVert G k) :=
  (finite_powerHyperedge G k e).toFinset

/-- Unapplied definition of `powerHyperedgeFinset`. -/
theorem powerHyperedgeFinset_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    powerHyperedgeFinset G k e = (finite_powerHyperedge G k e).toFinset := by
  rfl

/-- Coercion of `powerHyperedgeFinset` back to `Set`. -/
@[simp]
theorem coe_powerHyperedgeFinset {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    (powerHyperedgeFinset G k e : Set (PowerVert G k)) = powerHyperedge G k e := by
  rw [powerHyperedgeFinset_def, Set.Finite.coe_toFinset]

/-- Membership in `powerHyperedgeFinset`. -/
@[simp]
theorem mem_powerHyperedgeFinset_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet)
    (x : PowerVert G k) : x ∈ powerHyperedgeFinset G k e ↔ x ∈ powerHyperedge G k e := by
  rw [powerHyperedgeFinset_def, Set.Finite.mem_toFinset]

/-- For `2 ≤ k`, every hyperedge of `G^{(k)}` has cardinality `k`. -/
theorem ncard_powerHyperedge {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (e : G.edgeSet) : (powerHyperedge G k e).ncard = k := by
  rw [powerHyperedge_eq_union]
  have hdisj : Disjoint (Sum.inl '' { v : V | v ∈ e.1 })
      (Set.range (fun i : Fin (k - 2) ↦ Sum.inr (e, i))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, _, rfl⟩ ⟨i, hi⟩
    exact Sum.inl_ne_inr hi.symm
  have hfinL : (Sum.inl '' { v : V | v ∈ e.1 } : Set (PowerVert G k)).Finite := by
    refine Set.Finite.image Sum.inl ?_
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hset : { w : V | w ∈ s(u, v) } = {u, v} := by
        ext w
        simp [Sym2.mem_iff]
      rw [hset]
      exact Set.toFinite _
  have hfinR : (Set.range (fun i : Fin (k - 2) ↦ (Sum.inr (e, i) : PowerVert G k))).Finite :=
    Set.finite_range _
  rw [Set.ncard_union_eq hdisj hfinL hfinR]
  have hL : (Sum.inl '' { v : V | v ∈ e.1 } : Set (PowerVert G k)).ncard = 2 := by
    rw [Set.ncard_image_of_injective _ Sum.inl_injective]
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp he)
      have hset : { w : V | w ∈ s(u, v) } = {u, v} := by
        ext w
        simp [Sym2.mem_iff]
      rw [hset, Set.ncard_pair huv]
  have hR : (Set.range (fun i : Fin (k - 2) ↦ (Sum.inr (e, i) : PowerVert G k))).ncard = k - 2 := by
    have hinj : Function.Injective (fun i : Fin (k - 2) ↦ (Sum.inr (e, i) : PowerVert G k)) := by
      intro i j hij
      simpa using hij
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hL, hR]
  omega

/-- For `2 ≤ k`, `#(powerHyperedgeFinset G k e) = k`. -/
theorem card_powerHyperedgeFinset {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (e : G.edgeSet) : #(powerHyperedgeFinset G k e) = k := by
  rw [← Set.ncard_coe_finset, coe_powerHyperedgeFinset, ncard_powerHyperedge G hk e]

/-- Distinct edges of `G` yield distinct hyperedges of `G^{(k)}`. -/
theorem powerHyperedge_injective {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Function.Injective (powerHyperedge G k) := by
  intro e₁ e₂ h
  apply Subtype.ext
  apply Sym2.ext
  intro v
  have hv := congrArg (fun s : Set (PowerVert G k) ↦ Sum.inl v ∈ s) h
  simpa using hv

/-- Every cored vertex `(e₀, i)` belongs to a unique hyperedge, namely that of `e₀`. -/
theorem mem_powerHyperedge_unique_of_inr {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {p : G.edgeSet × Fin (k - 2)} {e : G.edgeSet} (h : Sum.inr p ∈ powerHyperedge G k e) :
    e = p.1 :=
  ((mem_powerHyperedge_inr_iff G k e p).mp h).symm

/-- Any vertex shared by two distinct hyperedges of `G^{(k)}` is a common original endpoint. -/
theorem mem_powerHyperedge_inter_of_ne {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) {x : PowerVert G k}
    (hx : x ∈ powerHyperedge G k e₁ ∩ powerHyperedge G k e₂) :
    ∃ v : V, x = Sum.inl v ∧ v ∈ e₁.1 ∧ v ∈ e₂.1 := by
  rcases hx with ⟨hx₁, hx₂⟩
  cases x with
  | inl v =>
    exact ⟨v, rfl, (mem_powerHyperedge_inl_iff G k e₁ v).mp hx₁,
      (mem_powerHyperedge_inl_iff G k e₂ v).mp hx₂⟩
  | inr p =>
    exfalso
    exact hne ((mem_powerHyperedge_unique_of_inr hx₁).trans
      (mem_powerHyperedge_unique_of_inr hx₂).symm)

/-! ### 2. The `k`-Power Hypergraph `G^{(k)}` -/

/-- The `k`-power hypergraph `G^{(k)}` of a simple graph `G`. -/
def powerHypergraph {V : Type*} (G : SimpleGraph V) (k : ℕ) : Hypergraph (PowerVert G k) where
  vertexSet := Set.univ
  edgeSet := Set.range (powerHyperedge G k)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `powerHypergraph G k` is `Set.univ`. -/
@[simp]
theorem vertexSet_powerHypergraph {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (powerHypergraph G k).vertexSet = Set.univ := by
  rfl

/-- The edge set of `powerHypergraph G k` is the range of `powerHyperedge G k`. -/
@[simp]
theorem edgeSet_powerHypergraph {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (powerHypergraph G k).edgeSet = Set.range (powerHyperedge G k) := by
  rfl

/-- Membership characterization for the edge set of `powerHypergraph G k`. -/
theorem mem_edgeSet_powerHypergraph_iff {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (s : Set (PowerVert G k)) :
    s ∈ (powerHypergraph G k).edgeSet ↔ ∃ e : G.edgeSet, powerHyperedge G k e = s := by
  rfl

/-- For `2 ≤ k`, `powerHypergraph G k` is `k`-uniform. -/
theorem isUniform_powerHypergraph {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    (powerHypergraph G k).IsUniform k := by
  rw [Hypergraph.isUniform_def]
  rintro s ⟨e, rfl⟩
  exact ⟨finite_powerHyperedge G k e, ncard_powerHyperedge G hk e⟩

/-- If `G` is connected, then `powerHypergraph G k` is connected. -/
theorem powerHypergraph_isConnected_of_connected {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (k : ℕ) : (powerHypergraph G k).IsConnected := by
  have : Nonempty V := hG.nonempty
  have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
  rw [Hypergraph.isConnected_iff_forall_cut (vertexSet_powerHypergraph G k)]
  intro I hI_ne hI_univ
  by_contra hnocut
  push Not at hnocut
  have hconst : ∀ (e : G.edgeSet) (x y : PowerVert G k),
      x ∈ powerHyperedge G k e → y ∈ powerHyperedge G k e → (x ∈ I ↔ y ∈ I) := by
    intro e x y hx hy
    have hne := hnocut (powerHyperedge G k e) ⟨e, rfl⟩
    constructor
    · intro hxI
      exact hne ⟨x, hx, hxI⟩ y hy
    · intro hyI
      exact hne ⟨y, hy, hyI⟩ x hx
  have hadj : ∀ {u v : V}, G.Adj u v → (Sum.inl u ∈ I ↔ Sum.inl v ∈ I) := by
    intro u v huv
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    exact hconst e (Sum.inl u) (Sum.inl v)
      ((mem_powerHyperedge_inl_iff G k e u).mpr (Sym2.mem_mk_left u v))
      ((mem_powerHyperedge_inl_iff G k e v).mpr (Sym2.mem_mk_right u v))
  have hwalk : ∀ {u v : V} (_ : G.Walk u v), (Sum.inl u ∈ I ↔ Sum.inl v ∈ I) := by
    intro u v p
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨v₀⟩ := hG.nonempty
  have hallV : ∀ v : V, Sum.inl v ∈ I ↔ Sum.inl v₀ ∈ I := fun v ↦
    (hG.preconnected v v₀).elim fun p ↦ hwalk p
  have hallP : ∀ p : G.edgeSet × Fin (k - 2), Sum.inr p ∈ I ↔ Sum.inl v₀ ∈ I := by
    rintro ⟨⟨e, he⟩, i⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hu : Sum.inl u ∈ powerHyperedge G k ⟨s(u, v), he⟩ :=
        (mem_powerHyperedge_inl_iff G k ⟨s(u, v), he⟩ u).mpr (Sym2.mem_mk_left u v)
      have hp : Sum.inr (⟨s(u, v), he⟩, i) ∈ powerHyperedge G k ⟨s(u, v), he⟩ :=
        (mem_powerHyperedge_inr_iff G k ⟨s(u, v), he⟩ _).mpr rfl
      exact (hconst ⟨s(u, v), he⟩ _ _ hp hu).trans (hallV u)
  by_cases hv₀ : Sum.inl v₀ ∈ I
  · apply hI_univ
    ext x
    cases x with
    | inl v => simp [(hallV v).mpr hv₀]
    | inr p => simp [(hallP p).mpr hv₀]
  · obtain ⟨x, hxI⟩ := hI_ne
    cases x with
    | inl v => exact hv₀ ((hallV v).mp hxI)
    | inr p => exact hv₀ ((hallP p).mp hxI)

/-- The bijection `PowerVert G k ≃ PowerVert H k` induced by a graph isomorphism `φ : G ≃g H`. -/
def powerVertEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (k : ℕ) :
    PowerVert G k ≃ PowerVert H k :=
  Equiv.sumCongr φ.toEquiv (Equiv.prodCongr φ.mapEdgeSet (Equiv.refl (Fin (k - 2))))

/-- Unapplied definition of `powerVertEquiv`. -/
theorem powerVertEquiv_def {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (k : ℕ) :
    powerVertEquiv φ k =
      Equiv.sumCongr φ.toEquiv (Equiv.prodCongr φ.mapEdgeSet (Equiv.refl (Fin (k - 2)))) := by
  rfl

/-- Action of `powerVertEquiv` on original vertices. -/
@[simp]
theorem powerVertEquiv_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (k : ℕ) (v : V) : powerVertEquiv φ k (Sum.inl v) = Sum.inl (φ v) := by
  rfl

/-- Action of `powerVertEquiv` on cored vertices. -/
@[simp]
theorem powerVertEquiv_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (k : ℕ) (e : G.edgeSet) (i : Fin (k - 2)) :
    powerVertEquiv φ k (Sum.inr (e, i)) = Sum.inr (φ.mapEdgeSet e, i) := by
  rfl

/-- `powerVertEquiv φ k` preserves hyperedge membership. -/
theorem powerVertEquiv_mem_powerHyperedge_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (k : ℕ) (e : G.edgeSet) (x : PowerVert G k) :
    powerVertEquiv φ k x ∈ powerHyperedge H k (φ.mapEdgeSet e) ↔ x ∈ powerHyperedge G k e := by
  cases x with
  | inl v =>
    simp only [powerVertEquiv_inl, mem_powerHyperedge_inl_iff]
    change φ v ∈ Sym2.map φ e.1 ↔ v ∈ e.1
    rw [Sym2.mem_map]
    exact ⟨fun ⟨w, hw, h⟩ ↦ φ.injective h ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
  | inr p =>
    rcases p with ⟨e', i⟩
    simp only [powerVertEquiv_inr, mem_powerHyperedge_inr_iff]
    exact φ.mapEdgeSet.injective.eq_iff

/-- Image of a power hyperedge under `powerVertEquiv`. -/
theorem powerVertEquiv_image_powerHyperedge {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (k : ℕ) (e : G.edgeSet) :
    powerVertEquiv φ k '' powerHyperedge G k e = powerHyperedge H k (φ.mapEdgeSet e) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (powerVertEquiv_mem_powerHyperedge_iff φ k e x).mpr hx
  · intro hy
    refine ⟨(powerVertEquiv φ k).symm y, ?_, (powerVertEquiv φ k).apply_symm_apply y⟩
    rw [← powerVertEquiv_mem_powerHyperedge_iff φ k e, (powerVertEquiv φ k).apply_symm_apply]
    exact hy

/-- A graph isomorphism `φ : G ≃g H` induces a hypergraph isomorphism between `G^{(k)}` and
`H^{(k)}`. -/
def powerHypergraphIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (k : ℕ) : (powerHypergraph G k).Iso (powerHypergraph H k) where
  toEquiv :=
    { toFun := fun x ↦ ⟨powerVertEquiv φ k x.1, by simp [vertexSet_powerHypergraph]⟩
      invFun := fun y ↦ ⟨(powerVertEquiv φ k).symm y.1, by simp [vertexSet_powerHypergraph]⟩
      left_inv := fun x ↦ Subtype.ext ((powerVertEquiv φ k).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((powerVertEquiv φ k).apply_symm_apply y.1) }
  map_edgeSet' := by
    ext t
    simp only [Set.mem_image, edgeSet_powerHypergraph, Set.mem_range]
    constructor
    · rintro ⟨s, ⟨e, rfl⟩, rfl⟩
      refine ⟨φ.mapEdgeSet e, ?_⟩
      rw [← powerVertEquiv_image_powerHyperedge φ k e]
      ext y
      rw [Hypergraph.mapSet_def]
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨powerVertEquiv φ k x, by simp [vertexSet_powerHypergraph]⟩,
          ⟨⟨x, by simp [vertexSet_powerHypergraph]⟩, hx, rfl⟩, rfl⟩
      · rintro ⟨⟨z, _⟩, ⟨⟨x, _⟩, hx, hzx⟩, rfl⟩
        exact ⟨x, hx, congrArg Subtype.val hzx⟩
    · rintro ⟨e', rfl⟩
      refine ⟨powerHyperedge G k (φ.mapEdgeSet.symm e'), ⟨φ.mapEdgeSet.symm e', rfl⟩, ?_⟩
      have himg := powerVertEquiv_image_powerHyperedge φ k (φ.mapEdgeSet.symm e')
      rw [Equiv.apply_symm_apply] at himg
      rw [← himg]
      ext y
      rw [Hypergraph.mapSet_def]
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨⟨z, _⟩, ⟨⟨x, _⟩, hx, hzx⟩, rfl⟩
        exact ⟨x, hx, congrArg Subtype.val hzx⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨powerVertEquiv φ k x, by simp [vertexSet_powerHypergraph]⟩,
          ⟨⟨x, by simp [vertexSet_powerHypergraph]⟩, hx, rfl⟩, rfl⟩

/-! ### 3. Adjacency Tensor, Characteristic Polynomial, Spectral Moments, and Spectral Radius -/

/-- The real adjacency hypermatrix `𝒜(G^{(k)})` of the `k`-power hypergraph. -/
noncomputable def powerAdjTensor {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Hypermatrix k (PowerVert G k) ℝ :=
  (powerHypergraph G k).adjTensor k

/-- Unapplied definition of `powerAdjTensor`. -/
theorem powerAdjTensor_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    powerAdjTensor G k = (powerHypergraph G k).adjTensor k := by
  rfl

/-- The complex adjacency hypermatrix `𝒜(G^{(k)})` of the `k`-power hypergraph. -/
noncomputable def powerAdjTensorC {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Hypermatrix k (PowerVert G k) ℂ :=
  Hypermatrix.toComplex (powerAdjTensor G k)

/-- Unapplied definition of `powerAdjTensorC`. -/
theorem powerAdjTensorC_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    powerAdjTensorC G k = Hypermatrix.toComplex (powerAdjTensor G k) := by
  rfl

/-- Entrywise evaluation of `powerAdjTensorC`. -/
@[simp]
theorem powerAdjTensorC_apply {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (m : Fin k → PowerVert G k) :
    powerAdjTensorC G k m = (powerAdjTensor G k m : ℂ) := by
  rfl

/-- The adjacency tensor `powerAdjTensor G k` is symmetric. -/
theorem isSymmetric_powerAdjTensor {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (powerAdjTensor G k).IsSymmetric :=
  Hypergraph.isSymmetric_adjTensor k (powerHypergraph G k)

/-- The adjacency tensor `powerAdjTensor G k` is entrywise nonnegative. -/
theorem isNonneg_powerAdjTensor {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (powerAdjTensor G k).IsNonneg :=
  Hypergraph.isNonneg_adjTensor k (powerHypergraph G k)

/-- For `2 ≤ k` and a connected graph `G`, `powerAdjTensor G k` is weakly irreducible. -/
theorem isWeaklyIrreducible_powerAdjTensor_of_connected {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) (hG : G.Connected) :
    (powerAdjTensor G k).IsWeaklyIrreducible := by
  have : Nonempty V := hG.nonempty
  have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
  rw [Hypermatrix.isWeaklyIrreducible_iff_of_pos (by omega : 0 < k), powerAdjTensor_def]
  exact (Hypergraph.isConnected_iff_forall_cut_adjTensor_pos hk
    (vertexSet_powerHypergraph G k) (isUniform_powerHypergraph G hk)).mp
    (powerHypergraph_isConnected_of_connected hG k)

/-- Any tuple `m : Fin k → PowerVert G k` whose range equals `powerHyperedge G k e` (`2 ≤ k`)
is automatically injective. -/
private theorem injective_of_range_eq_powerHyperedge {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) {e : G.edgeSet} {m : Fin k → PowerVert G k}
    (hrange : Set.range m = powerHyperedge G k e) : Function.Injective m := by
  let f : Fin k → powerHyperedgeFinset G k e := fun i ↦
    ⟨m i, (mem_powerHyperedgeFinset_iff G k e (m i)).mpr (hrange ▸ Set.mem_range_self i)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Set.range m := hrange.symm ▸ (mem_powerHyperedgeFinset_iff G k e y).mp hy
    rcases hy' with ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  have hcard : Fintype.card (Fin k) = Fintype.card (powerHyperedgeFinset G k e) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_powerHyperedgeFinset G hk e]
  have hinj : Function.Injective f := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsurj, hcard⟩ |>.1
  intro i j hij
  exact hinj (Subtype.ext hij)

/-- Explicit entry formula for `powerAdjTensor G k` when `2 ≤ k`. -/
theorem powerAdjTensor_apply_eq {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (m : Fin k → PowerVert G k) :
    powerAdjTensor G k m =
      by classical exact
        if ∃ e : G.edgeSet, Function.Injective m ∧ Set.range m = powerHyperedge G k e
        then ((k - 1).factorial : ℝ)⁻¹ else 0 := by
  classical
  rw [powerAdjTensor_def, Hypergraph.adjTensor_apply, one_div]
  have hiff : Set.range m ∈ (powerHypergraph G k).edgeSet ↔
      ∃ e : G.edgeSet, Function.Injective m ∧ Set.range m = powerHyperedge G k e := by
    simp only [mem_edgeSet_powerHypergraph_iff]
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e, injective_of_range_eq_powerHyperedge G hk he.symm, he.symm⟩
    · rintro ⟨e, _, he⟩
      exact ⟨e, he.symm⟩
  simp only [hiff]

/-- Explicit entry formula for `powerAdjTensorC G k` when `2 ≤ k`. -/
theorem powerAdjTensorC_apply_eq {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (m : Fin k → PowerVert G k) :
    powerAdjTensorC G k m =
      by classical exact
        if ∃ e : G.edgeSet, Function.Injective m ∧ Set.range m = powerHyperedge G k e
        then ((k - 1).factorial : ℂ)⁻¹ else 0 := by
  classical
  rw [powerAdjTensorC_apply, powerAdjTensor_apply_eq G hk m]
  split_ifs <;> simp

/-- Reindexing `powerAdjTensor H k` along `powerVertEquiv φ k` recovers `powerAdjTensor G k`. -/
theorem powerAdjTensor_reindex_powerVertEquiv {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (k : ℕ) :
    (powerAdjTensor H k).reindex (powerVertEquiv φ k) = powerAdjTensor G k := by
  classical
  ext m
  rw [Hypermatrix.reindex_apply, powerAdjTensor_def, powerAdjTensor_def,
    Hypergraph.adjTensor_apply, Hypergraph.adjTensor_apply]
  have hiff : Set.range (powerVertEquiv φ k ∘ m) ∈ (powerHypergraph H k).edgeSet ↔
      Set.range m ∈ (powerHypergraph G k).edgeSet := by
    simp only [mem_edgeSet_powerHypergraph_iff, Set.range_comp]
    constructor
    · rintro ⟨e', he'⟩
      refine ⟨φ.mapEdgeSet.symm e', ?_⟩
      apply Set.image_injective.mpr (powerVertEquiv φ k).injective
      rw [powerVertEquiv_image_powerHyperedge φ k (φ.mapEdgeSet.symm e'),
        Equiv.apply_symm_apply, he']
    · rintro ⟨e, he⟩
      refine ⟨φ.mapEdgeSet e, ?_⟩
      rw [← powerVertEquiv_image_powerHyperedge φ k e, he]
  simp only [hiff]

/-- Reindexing `powerAdjTensorC H k` along `powerVertEquiv φ k` recovers `powerAdjTensorC G k`. -/
theorem powerAdjTensorC_reindex_powerVertEquiv {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (k : ℕ) :
    (powerAdjTensorC H k).reindex (powerVertEquiv φ k) = powerAdjTensorC G k := by
  ext m
  have h := congrFun (powerAdjTensor_reindex_powerVertEquiv φ k) m
  simpa [Hypermatrix.reindex_apply, powerAdjTensorC_apply] using congrArg Complex.ofReal h

/-- Characteristic polynomial `φ_{G^{(k)}}(λ)` of the `k`-power hypergraph over `ℂ`. -/
noncomputable def powerCharpoly {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℂ[X] := by
  classical
  exact (powerAdjTensorC G k).charpoly

/-- Unapplied definition of `powerCharpoly`. -/
theorem powerCharpoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    powerCharpoly G k = by classical exact (powerAdjTensorC G k).charpoly := by
  rfl

/-- Compatibility of `powerCharpoly` with any `[DecidableEq (PowerVert G k)]` instance. -/
theorem powerCharpoly_eq_charpoly {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    [DecidableEq (PowerVert G k)] :
    powerCharpoly G k = (powerAdjTensorC G k).charpoly := by
  rw [powerCharpoly_def]
  exact congrArg (fun inst ↦ @Hypermatrix.charpoly k (PowerVert G k) _ inst (powerAdjTensorC G k))
    (Subsingleton.elim _ _)

/-- The `d`-th spectral moment `S_d(G^{(k)})` of the `k`-power hypergraph over `ℂ`. -/
noncomputable def powerSpectralMoment {V : Type*} [Fintype V] (G : SimpleGraph V) (k d : ℕ) :
    ℂ := by
  classical
  exact (powerAdjTensorC G k).spectralMoment d

/-- Unapplied definition of `powerSpectralMoment`. -/
theorem powerSpectralMoment_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k d : ℕ) :
    powerSpectralMoment G k d = by classical exact (powerAdjTensorC G k).spectralMoment d := by
  rfl

/-- Compatibility of `powerSpectralMoment` with any `[DecidableEq (PowerVert G k)]` instance. -/
theorem powerSpectralMoment_eq_spectralMoment {V : Type*} [Fintype V] (G : SimpleGraph V) (k d : ℕ)
    [DecidableEq (PowerVert G k)] :
    powerSpectralMoment G k d = (powerAdjTensorC G k).spectralMoment d := by
  rw [powerSpectralMoment_def]
  exact congrArg
    (fun inst ↦ @Hypermatrix.spectralMoment k (PowerVert G k) _ inst (powerAdjTensorC G k) d)
    (Subsingleton.elim _ _)

/-- The spectral radius `ρ(G^{(k)})` of the `k`-power hypergraph. -/
noncomputable def powerSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  (powerHypergraph G k).spectralRadius k

/-- Unapplied definition of `powerSpectralRadius`. -/
theorem powerSpectralRadius_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    powerSpectralRadius G k = (powerHypergraph G k).spectralRadius k := by
  rfl

/-- `powerSpectralRadius G k` coincides with `(powerAdjTensor G k).spectralRadius`. -/
theorem powerSpectralRadius_eq_hypermatrix_spectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    powerSpectralRadius G k = (powerAdjTensor G k).spectralRadius := by
  rw [powerSpectralRadius_def, Hypergraph.spectralRadius_def, powerAdjTensor_def]

/-- `powerSpectralRadius G k` is nonnegative. -/
theorem powerSpectralRadius_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ powerSpectralRadius G k :=
  Hypergraph.spectralRadius_nonneg k (powerHypergraph G k)

/-- Isomorphic graphs have identical `k`-power characteristic polynomials (`2 ≤ k`). -/
theorem powerCharpoly_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} (hk : 2 ≤ k) :
    powerCharpoly G k = powerCharpoly H k := by
  classical
  rw [powerCharpoly_eq_charpoly, powerCharpoly_eq_charpoly,
    ← powerAdjTensorC_reindex_powerVertEquiv φ k, Hypermatrix.reindex_def]
  exact Hypermatrix.charpoly_reindex hk (powerVertEquiv φ k) (powerAdjTensorC H k)

/-- Isomorphic graphs have identical `k`-power spectral moments (`2 ≤ k`). -/
theorem powerSpectralMoment_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    powerSpectralMoment G k d = powerSpectralMoment H k d := by
  classical
  rw [powerSpectralMoment_eq_spectralMoment, powerSpectralMoment_eq_spectralMoment,
    ← powerAdjTensorC_reindex_powerVertEquiv φ k]
  exact Hypermatrix.spectralMoment_reindex hk (powerVertEquiv φ k) (powerAdjTensorC H k) d

/-- Isomorphic graphs have identical `k`-power spectral radii. -/
theorem powerSpectralRadius_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (k : ℕ) :
    powerSpectralRadius G k = powerSpectralRadius H k := by
  rw [powerSpectralRadius_eq_hypermatrix_spectralRadius,
    powerSpectralRadius_eq_hypermatrix_spectralRadius,
    Hypermatrix.spectralRadius_def, Hypermatrix.spectralRadius_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨μ, hμ, rfl⟩
  · refine ⟨μ, ?_, rfl⟩
    rw [← powerAdjTensorC_def, ← powerAdjTensorC_reindex_powerVertEquiv φ k,
      Hypermatrix.isEigenvalue_reindex_iff] at hμ
    exact hμ
  · refine ⟨μ, ?_, rfl⟩
    rw [← powerAdjTensorC_def, ← powerAdjTensorC_reindex_powerVertEquiv φ k,
      Hypermatrix.isEigenvalue_reindex_iff]
    exact hμ

/-- For `2 ≤ k`, `powerCharpoly G k` is monic. -/
theorem powerCharpoly_monic {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) : (powerCharpoly G k).Monic := by
  classical
  rw [powerCharpoly_eq_charpoly]
  exact Hypermatrix.monic_charpoly hk (powerAdjTensorC G k)

/-- For `2 ≤ k`, the degree of `powerCharpoly G k` is
`(|V| + |E|(k - 2)) * (k - 1)^(|V| + |E|(k - 2) - 1)`. -/
theorem natDegree_powerCharpoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    (powerCharpoly G k).natDegree =
      (Fintype.card V + #G.edgeFinset * (k - 2)) *
        (k - 1) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1) := by
  classical
  rw [powerCharpoly_eq_charpoly, Hypermatrix.natDegree_charpoly hk (powerAdjTensorC G k),
    card_powerVert G k]

/-! ### 4. Scalar Motif Weight for Power Spectral Moments -/

/-- The scalar motif weight
`2^(e - v) * k^(e * (k - 3) + v) / (k - 1)^(v + e * (k - 2) - 1)` appearing in the expansion of
`S_d(G^{(k)})` over connected subgraphs with `v` vertices and `e` edges. -/
noncomputable def powerMomentWeight (v e k : ℕ) : ℝ :=
  (2 : ℝ) ^ ((e : ℤ) - (v : ℤ)) * (k : ℝ) ^ ((e : ℤ) * ((k : ℤ) - 3) + (v : ℤ)) /
    ((k - 1 : ℝ) ^ (v + e * (k - 2) - 1))

/-- Unapplied definition of `powerMomentWeight`. -/
theorem powerMomentWeight_def (v e k : ℕ) :
    powerMomentWeight v e k =
      (2 : ℝ) ^ ((e : ℤ) - (v : ℤ)) * (k : ℝ) ^ ((e : ℤ) * ((k : ℤ) - 3) + (v : ℤ)) /
        ((k - 1 : ℝ) ^ (v + e * (k - 2) - 1)) := by
  rfl

/-- At `k = 2`, the scalar motif weight reduces identically to `1`. -/
@[simp]
theorem powerMomentWeight_two (v e : ℕ) : powerMomentWeight v e 2 = 1 := by
  rw [powerMomentWeight_def]
  have hden : ((2 : ℝ) - 1) ^ (v + e * (2 - 2) - 1) = 1 := by norm_num
  have hnum : (2 : ℝ) ^ ((e : ℤ) - (v : ℤ)) *
      (2 : ℝ) ^ ((e : ℤ) * ((2 : ℤ) - 3) + (v : ℤ)) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : ((e : ℤ) - (v : ℤ)) + ((e : ℤ) * ((2 : ℤ) - 3) + (v : ℤ)) = 0 := by ring
    rw [hexp, zpow_zero]
  norm_num [hden] at *
  simpa using hnum

/-- For `2 ≤ k`, the scalar motif weight is strictly positive. -/
theorem powerMomentWeight_pos {v e k : ℕ} (hk : 2 ≤ k) : 0 < powerMomentWeight v e k := by
  rw [powerMomentWeight_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact div_pos (mul_pos (zpow_pos (by norm_num) _) (zpow_pos hk_pos _)) (pow_pos hk1_pos _)

/-- Specialization of `powerMomentWeight` to a tree (`e = v - 1`, `1 ≤ v`, `3 ≤ k`). -/
theorem powerMomentWeight_tree {v k : ℕ} (hv : 1 ≤ v) (hk : 3 ≤ k) :
    powerMomentWeight v (v - 1) k =
      (k : ℝ) ^ ((v - 1) * (k - 2) + 1) /
        (2 * ((k - 1 : ℝ) ^ (v + (v - 1) * (k - 2) - 1))) := by
  rw [powerMomentWeight_def]
  have h2exp : ((v - 1 : ℕ) : ℤ) - (v : ℤ) = -1 := by omega
  have hkexp : ((v - 1 : ℕ) : ℤ) * ((k : ℤ) - 3) + (v : ℤ) =
      (((v - 1) * (k - 2) + 1 : ℕ) : ℤ) := by
    have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := Int.ofNat_sub hv
    have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := Int.ofNat_sub (by omega : 2 ≤ k)
    push_cast [hv1, hk2]
    ring
  rw [h2exp, hkexp, zpow_neg_one, zpow_natCast]
  ring

end Papers.arxiv_2302_10496
