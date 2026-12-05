module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Gexin Yu, "A
   sufficient condition for a hypergraph to have a Berge-$k$-factor", arXiv:2304.14172,
   https://arxiv.org/abs/2304.14172v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_14172/README.md.
-/

public import Papers.arxiv_2304_14172.Barrier

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Odd-Component Decomposition and Deficit Identity

Formalization under standard Lean axioms of the odd-component partition, Claim 3.2(i)–(iii), and
Eq. (5) from Section 3 of *A sufficient condition for a
hypergraph to have a Berge-$k$-factor* (`arXiv:2304.14172v3`, by Yuping Gao, Songling Shan, and
Gexin Yu):

- Partition of the odd components of `G - (A ∪ B)` into `singletonXOddComps` (`𝒞₁`) and
  `nonSingletonOddComps` (`𝒞 \ 𝒞₁`), with vertex sets `singletonXVerts` (`U₀`) and
  `remNonSingletonVerts` (`U \ U₀`).
- Structural properties of singleton and non-singleton odd components:
  `crossEdgeCount_singletonXOddComps_eq_one` (single-edge property for `𝒞₁`),
  `nonSingletonOddComps_singleton_Y` and `nonSingletonOddComps_ncard_eq_one` (Claim 3.2(i)),
  `crossEdgeCount_B_compVerts_eq_ncard_inter` and `crossEdgeCount_B_compVerts_le_ncard`
  (Claim 3.2(ii)), and `nonSingletonOddComps_mem_X_and_exists_Y_neighbor` /
  `exists_mem_Y_of_mem_nonSingletonOddComps` (Claim 3.2(iii)).
- Cross-edge decomposition `crossEdgeCount_B_remNonSingletonVerts_eq_sum` and the expanded
  deficit identity `partialParityDelta_eq_six` / `barrier_eq_six_lt_zero` (Eq. (5)).
-/

public section

namespace Papers.arxiv_2304_14172

open SimpleGraph

section OddPartitionAndEqSix

variable {V : Type*}

/-- The remaining vertex set `U = (A ∪ B)ᶜ`. -/
def remVerts (A B : Finset V) : Set V := ((A : Set V) ∪ (B : Set V))ᶜ

/-- Definitional unfolding of `remVerts`. -/
theorem remVerts_def (A B : Finset V) : remVerts A B = ((A : Set V) ∪ (B : Set V))ᶜ := (rfl)

/-- Membership characterization for `remVerts`. -/
@[simp, grind =]
theorem mem_remVerts_iff {A B : Finset V} {v : V} : v ∈ remVerts A B ↔ v ∉ A ∧ v ∉ B := by
  simp [remVerts_def]

/-- Odd components of `G - (A ∪ B)` consisting of a single vertex in `X`. -/
def singletonXOddComps [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ) (A B : Finset V) :
    Set ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent :=
  {D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k) (A : Set V) (B : Set V) |
    D.supp.ncard = 1 ∧ ∀ v ∈ D.supp, v.1 ∈ X}

/-- Definitional unfolding of `singletonXOddComps`. -/
theorem singletonXOddComps_def [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ)
    (A B : Finset V) :
    singletonXOddComps G X k A B =
      {D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
          (A : Set V) (B : Set V) |
        D.supp.ncard = 1 ∧ ∀ v ∈ D.supp, v.1 ∈ X} := (rfl)

/-- Membership characterization for `singletonXOddComps`. -/
@[simp, grind =]
theorem mem_singletonXOddComps_iff [Finite V] {G : SimpleGraph V} {X : Set V} {k : ℕ}
    {A B : Finset V}
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent} :
    D ∈ singletonXOddComps G X k A B ↔
      D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
          (A : Set V) (B : Set V) ∧
        D.supp.ncard = 1 ∧ ∀ v ∈ D.supp, v.1 ∈ X := Iff.rfl

/-- Odd components of `G - (A ∪ B)` that are not singletons in `X`. -/
noncomputable def nonSingletonOddComps [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ)
    (A B : Finset V) :
    Set ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent :=
  G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k) (A : Set V) (B : Set V) \
    singletonXOddComps G X k A B

/-- Definitional unfolding of `nonSingletonOddComps`. -/
theorem nonSingletonOddComps_def [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ)
    (A B : Finset V) :
    nonSingletonOddComps G X k A B =
      G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k) (A : Set V) (B : Set V) \
        singletonXOddComps G X k A B := (rfl)

/-- Membership characterization for `nonSingletonOddComps`. -/
@[simp, grind =]
theorem mem_nonSingletonOddComps_iff [Finite V] {G : SimpleGraph V} {X : Set V} {k : ℕ}
    {A B : Finset V}
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent} :
    D ∈ nonSingletonOddComps G X k A B ↔
      D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
          (A : Set V) (B : Set V) ∧
        D ∉ singletonXOddComps G X k A B := Iff.rfl

/-- The union `U₀` of vertex sets of all singleton `X`-odd components. -/
def singletonXVerts [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ) (A B : Finset V) :
    Set V :=
  ⋃ D ∈ singletonXOddComps G X k A B, Subtype.val '' D.supp

/-- Definitional unfolding of `singletonXVerts`. -/
theorem singletonXVerts_def [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ) (A B : Finset V) :
    singletonXVerts G X k A B =
      ⋃ D ∈ singletonXOddComps G X k A B, Subtype.val '' D.supp := (rfl)

/-- Membership characterization for `singletonXVerts`. -/
@[simp, grind =]
theorem mem_singletonXVerts_iff [Finite V] {G : SimpleGraph V} {X : Set V} {k : ℕ}
    {A B : Finset V} {v : V} :
    v ∈ singletonXVerts G X k A B ↔
      ∃ D ∈ singletonXOddComps G X k A B, v ∈ Subtype.val '' D.supp := by
  simp [singletonXVerts_def]

/-- The finite set of vertices `U \ U₀` outside `A ∪ B` and not in any singleton `X`-odd
component. -/
noncomputable def remNonSingletonVerts [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ)
    (A B : Finset V) : Finset V :=
  (Set.toFinite (remVerts A B \ singletonXVerts G X k A B)).toFinset

/-- Definitional unfolding of `remNonSingletonVerts`. -/
theorem remNonSingletonVerts_def [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ)
    (A B : Finset V) :
    remNonSingletonVerts G X k A B =
      (Set.toFinite (remVerts A B \ singletonXVerts G X k A B)).toFinset := (rfl)

/-- Coercion of `remNonSingletonVerts` to a set. -/
@[simp]
theorem coe_remNonSingletonVerts [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ)
    (A B : Finset V) :
    (remNonSingletonVerts G X k A B : Set V) = remVerts A B \ singletonXVerts G X k A B := by
  rw [remNonSingletonVerts_def, Set.Finite.coe_toFinset]

/-- Membership characterization for `remNonSingletonVerts`. -/
@[simp]
theorem mem_remNonSingletonVerts_iff [Finite V] {G : SimpleGraph V} {X : Set V} {k : ℕ}
    {A B : Finset V} {v : V} :
    v ∈ remNonSingletonVerts G X k A B ↔
      v ∈ remVerts A B ∧ v ∉ singletonXVerts G X k A B := by
  rw [← Finset.mem_coe, coe_remNonSingletonVerts, Set.mem_sdiff]

/-- Every singleton `X`-odd component sends exactly one edge to `B`. -/
theorem crossEdgeCount_singletonXOddComps_eq_one [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ singletonXOddComps G X k A B) :
    G.crossEdgeCount (compVerts D) B = 1 := by
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hD.2.1
  have hvD : v ∈ D.supp := hv ▸ Set.mem_singleton v
  have hvX : v.1 ∈ X := hD.2.2 v hvD
  have hcv : compVerts D = {v.1} := by
    apply Finset.coe_injective
    rw [coe_compVerts, hv, Set.image_singleton, Finset.coe_singleton]
  have hle1 : G.crossEdgeCount (compVerts D) B ≤ 1 := by
    rw [hcv]; exact hB.crossEdgeCount_le_one_of_odd hXY hcov heven hD.1 hvD
  have hodd := (isPartialParityOddComponent_twoK_iff G X k _ _ D).mp hD.1
  rw [partialParityCompWeight_eq_compVerts, hcv, Finset.sum_singleton,
    twoKUpper_of_mem k hvX, ← hcv] at hodd
  have hmod : (G.crossEdgeCount (compVerts D) B : ℤ) % 2 = 1 := by
    rw [Int.ModEq] at hodd; omega
  omega

/-- Claim 3.2(i) (`\label{claim0}` of `arXiv:2304.14172v3`, singleton `Y`-vertex form): if `D`
is a non-singleton odd component whose vertex set is `{y}` with `y ∈ Y`, then `D` has no edges
to `B` and `k` is odd. -/
theorem nonSingletonOddComps_singleton_Y [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ nonSingletonOddComps G X k A B) {y : V} (hyY : y ∈ Y)
    (hDy : Subtype.val '' D.supp = {y}) :
    (∀ v ∈ D.supp, Disjoint (G.neighborSet v.1) (B : Set V)) ∧
      G.crossEdgeCount (compVerts D) B = 0 ∧ Odd k := by
  classical
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hdisj : ∀ v ∈ D.supp, Disjoint (G.neighborSet v.1) (B : Set V) := by
    intro v hv
    have hvy : v.1 = y := Set.mem_singleton_iff.mp (hDy ▸ ⟨v, hv, rfl⟩)
    rw [Set.disjoint_left]
    intro b hbv hbB
    exact Set.disjoint_left.mp hXY.disjoint
      (hXY.mem_of_mem_adj' (hBY hbB) (hvy ▸ (G.mem_neighborSet v.1 b).mp hbv)) hyY
  have hcv : compVerts D = {y} := by
    apply Finset.coe_injective
    rw [coe_compVerts, hDy, Finset.coe_singleton]
  have hce0 : G.crossEdgeCount (compVerts D) B = 0 := by
    rw [hcv, SimpleGraph.crossEdgeCount_def, Finset.sum_singleton]
    refine Finset.sum_eq_zero fun b hbB ↦ ?_
    have hnot : ¬ G.Adj y b := fun hadj ↦
      Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' (hBY hbB) hadj) hyY
    simp only [hnot, ↓reduceIte]
  have hodd := (isPartialParityOddComponent_twoK_iff G X k _ _ D).mp hD.1
  rw [partialParityCompWeight_eq_compVerts, hce0, hcv, Finset.sum_singleton,
    twoKUpper_of_notMem k (Set.disjoint_right.mp hXY.disjoint hyY), Nat.cast_zero,
    add_zero] at hodd
  have hmod : (k : ℤ) % 2 = 1 := by rw [Int.ModEq] at hodd; omega
  have hodd_k : Odd k := Nat.odd_iff.mpr (by omega)
  exact ⟨hdisj, hce0, hodd_k⟩

/-- Claim 3.2(i) (`\label{claim0}` of `arXiv:2304.14172v3`): if a non-singleton odd
component `D` satisfies `|V(D)| = 1`, then `k` is odd and `e_G(D, B) = 0`. -/
theorem nonSingletonOddComps_ncard_eq_one [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ nonSingletonOddComps G X k A B) (hcard : D.supp.ncard = 1) :
    G.crossEdgeCount (compVerts D) B = 0 ∧ Odd k := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hcard
  have huY : u.1 ∈ Y := by
    have huXY : u.1 ∈ X ∨ u.1 ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ _
    refine huXY.resolve_left fun huX ↦ hD.2 ⟨hD.1, hcard, fun v hv ↦ ?_⟩
    rw [hu, Set.mem_singleton_iff] at hv
    exact hv ▸ huX
  have hDu : Subtype.val '' D.supp = {u.1} := by rw [hu, Set.image_singleton]
  exact (nonSingletonOddComps_singleton_Y hXY hcov hB hD huY hDu).2

/-- For any odd component `D` of `G - (A ∪ B)` under a biased barrier, the number of edges between
`B` and `D` equals the number of vertices of `D` having a neighbor in `B`. -/
theorem crossEdgeCount_B_compVerts_eq_ncard_inter [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V)) :
    G.crossEdgeCount B (compVerts D) =
      (Subtype.val '' D.supp ∩ ⋃ b ∈ (B : Set V), G.neighborSet b).ncard := by
  classical
  rw [SimpleGraph.crossEdgeCount_comm]
  have hsum : G.crossEdgeCount (compVerts D) B = ∑ u ∈ compVerts D, G.crossEdgeCount {u} B := by
    rw [SimpleGraph.crossEdgeCount_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton]
  have hterm : ∀ u ∈ compVerts D,
      G.crossEdgeCount {u} B =
        if u ∈ ⋃ b ∈ (B : Set V), G.neighborSet b then 1 else 0 := by
    intro u hu
    obtain ⟨huV, huD⟩ := mem_compVerts_iff.mp hu
    have hle1 := hB.crossEdgeCount_le_one_of_odd hXY hcov heven hD huD
    dsimp only at hle1
    by_cases hmem : u ∈ ⋃ b ∈ (B : Set V), G.neighborSet b
    · simp only [hmem, ↓reduceIte]
      simp only [Set.mem_iUnion, Finset.mem_coe, SimpleGraph.mem_neighborSet] at hmem
      obtain ⟨b, hbB, hbu⟩ := hmem
      have hge1 : 1 ≤ G.crossEdgeCount {u} B := by
        rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton]
        have h1 : (if G.Adj u b then 1 else 0) ≤
            ∑ w ∈ B, if G.Adj u w then 1 else 0 :=
          Finset.single_le_sum (f := fun w ↦ if G.Adj u w then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) hbB
        have hbu' : G.Adj u b := hbu.symm
        simpa only [hbu', ↓reduceIte] using h1
      omega
    · simp only [hmem, ↓reduceIte]
      rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton]
      refine Finset.sum_eq_zero fun b hbB ↦ ?_
      have hnot : ¬ G.Adj u b := fun hub ↦
        hmem (Set.mem_iUnion₂.mpr ⟨b, hbB, (G.mem_neighborSet b u).mpr hub.symm⟩)
      simp only [hnot, ↓reduceIte]
  rw [hsum, Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
  rw [← Set.ncard_coe_finset]
  congr 1; ext u
  simp

/-- Claim 3.2(ii) (`\label{claim0}` of `arXiv:2304.14172v3`): for every non-singleton odd
component `D`, `e_G(B, D) ≤ |V(D)|`. -/
theorem crossEdgeCount_B_compVerts_le_ncard [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ nonSingletonOddComps G X k A B) :
    G.crossEdgeCount B (compVerts D) ≤ D.supp.ncard := by
  rw [crossEdgeCount_B_compVerts_eq_ncard_inter hXY hcov heven hB hD.1,
    ← Set.ncard_image_of_injective D.supp Subtype.val_injective]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

/-- Helper: every `X`-vertex in a non-singleton odd component `D` has a `Y`-neighbor in `D`. -/
theorem exists_adj_mem_Y_of_mem_nonSingletonOddComps [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) {k : ℕ} {A B : Finset V}
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ nonSingletonOddComps G X k A B)
    {v : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts}
    (hvD : v ∈ D.supp) (hvX : v.1 ∈ X) :
    ∃ w ∈ D.supp, w.1 ∈ Y ∧ G.Adj v.1 w.1 := by
  have hne_sing : D.supp ≠ {v} := by
    intro heq
    apply hD.2
    refine ⟨hD.1, ?_, fun u hu ↦ ?_⟩
    · rw [heq, Set.ncard_singleton]
    · rw [heq, Set.mem_singleton_iff] at hu; exact hu ▸ hvX
  have hex_other : ∃ u ∈ D.supp, u ≠ v := by
    by_contra hall
    push Not at hall
    apply hne_sing
    ext u; exact ⟨fun hu ↦ hall u hu, fun hu ↦ (Set.mem_singleton_iff.mp hu) ▸ hvD⟩
  obtain ⟨u, huD, huv⟩ := hex_other
  have hreach : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.Reachable v u := by
    rw [ConnectedComponent.mem_supp_iff] at hvD huD
    exact ConnectedComponent.eq.mp (hvD.trans huD.symm)
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    have hadjG : G.Adj v.1 w.1 := deleteVerts_top_coe_adj.mp hadj
    have hwD : w ∈ D.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hvD ⊢
      exact (ConnectedComponent.sound hadj.reachable).symm.trans hvD
    exact ⟨w, hwD, hXY.mem_of_mem_adj hvX hadjG, hadjG⟩

/-- Claim 3.2(iii) (`\label{claim0}` of `arXiv:2304.14172v3`): every vertex `v` in a
non-singleton odd component `D` with a neighbor in `B` lies in `X` and has a `Y`-neighbor inside
`D`. -/
theorem nonSingletonOddComps_mem_X_and_exists_Y_neighbor [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ nonSingletonOddComps G X k A B)
    {v : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts}
    (hvD : v ∈ D.supp) (hne : (G.neighborSet v.1 ∩ (B : Set V)).Nonempty) :
    v.1 ∈ X ∧ ∃ w ∈ D.supp, w.1 ∈ Y ∧ G.Adj v.1 w.1 := by
  obtain ⟨b, hbv, hbB⟩ := hne
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hvX : v.1 ∈ X := hXY.mem_of_mem_adj' (hBY hbB) ((G.mem_neighborSet v.1 b).mp hbv)
  exact ⟨hvX, exists_adj_mem_Y_of_mem_nonSingletonOddComps hXY hD hvD hvX⟩

/-- Every non-singleton odd component contains at least one vertex in `Y`. -/
theorem exists_mem_Y_of_mem_nonSingletonOddComps [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ} {A B : Finset V}
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ nonSingletonOddComps G X k A B) :
    ∃ w ∈ D.supp, w.1 ∈ Y := by
  obtain ⟨v, hvD⟩ := D.nonempty_supp
  have hvXY : v.1 ∈ X ∨ v.1 ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ _
  rcases hvXY with hvX | hvY
  · obtain ⟨w, hwD, hwY, _⟩ := exists_adj_mem_Y_of_mem_nonSingletonOddComps hXY hD hvD hvX
    exact ⟨w, hwD, hwY⟩
  · exact ⟨v, hvD, hvY⟩

/-- Under a biased barrier, edges from `B` to `U \ U₀` decompose as the sum of edges from `B` to
each non-singleton odd component `D ∈ nonSingletonOddComps`. -/
theorem crossEdgeCount_B_remNonSingletonVerts_eq_sum [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B) :
    G.crossEdgeCount B (remNonSingletonVerts G X k A B) =
      ∑ D ∈ (Set.toFinite (nonSingletonOddComps G X k A B)).toFinset,
        G.crossEdgeCount B (compVerts D) := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.ind fun x ↦ ⟨x, rfl⟩
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let nonS1 : Finset H.ConnectedComponent :=
    Finset.univ.filter (· ∉ singletonXOddComps G X k A B)
  have hbiUnion : remNonSingletonVerts G X k A B = nonS1.biUnion compVerts := by
    ext v
    simp only [mem_remNonSingletonVerts_iff, mem_remVerts_iff, mem_singletonXVerts_iff,
      Finset.mem_biUnion, nonS1, Finset.mem_filter, Finset.mem_univ, true_and, mem_compVerts_iff]
    constructor
    · rintro ⟨⟨hvA, hvB⟩, hvU₀⟩
      have hv' : v ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
        ⟨Set.mem_univ v, by simp [hvA, hvB]⟩
      let C := H.connectedComponentMk ⟨v, hv'⟩
      have hvC : ⟨v, hv'⟩ ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
      refine ⟨C, fun hCS₁ ↦ hvU₀ ⟨C, hCS₁, ⟨v, hv'⟩, hvC, rfl⟩, hv', hvC⟩
    · rintro ⟨C, hCnS₁, hv', hvC⟩
      refine ⟨⟨fun h ↦ hv'.2 (Or.inl h), fun h ↦ hv'.2 (Or.inr h)⟩, ?_⟩
      rintro ⟨D, hDS₁, u, huD, huv⟩
      have hEq : (⟨v, hv'⟩ : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts) =
          u := Subtype.ext huv.symm
      have hCD : C = D := ConnectedComponent.eq_of_common_vertex hvC (hEq ▸ huD)
      exact hCnS₁ (hCD ▸ hDS₁)
  have hdisj : ∀ C₁ ∈ nonS1, ∀ C₂ ∈ nonS1, C₁ ≠ C₂ → Disjoint (compVerts C₁) (compVerts C₂) :=
    fun _ _ _ _ hne ↦ disjoint_compVerts hne
  rw [hbiUnion, crossEdgeCount_biUnion_right G B nonS1 compVerts hdisj]
  let nonSingFin := (Set.toFinite (nonSingletonOddComps G X k A B)).toFinset
  have hsub : nonSingFin ⊆ nonS1 := by
    intro D hD
    simp only [nonSingFin, Set.Finite.mem_toFinset, mem_nonSingletonOddComps_iff] at hD
    simp only [nonS1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hD.2
  symm
  refine Finset.sum_subset hsub fun D hD1 hDnot ↦ ?_
  have hDeven : D ∉ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V) := by
    intro hDodd
    apply hDnot
    rw [Set.Finite.mem_toFinset, mem_nonSingletonOddComps_iff]
    exact ⟨hDodd, (Finset.mem_filter.mp hD1).2⟩
  rw [SimpleGraph.crossEdgeCount_comm, SimpleGraph.crossEdgeCount_def]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  obtain ⟨hvV, hvD⟩ := mem_compVerts_iff.mp hv
  have h0 := hB.crossEdgeCount_eq_zero_of_even hXY hcov heven hDeven hvD
  simpa [SimpleGraph.crossEdgeCount_def] using h0

/-- Expanded deficit identity (Eq. (5), `\label{eq6}` of `arXiv:2304.14172v3`) for a biased
barrier `(A, B)`: `δ(A, B) = 2|A ∩ X| + k|A ∩ Y| - k|B| + e_G(B, U \ U₀) - |𝒞 \ 𝒞₁|`. -/
theorem partialParityDelta_eq_six [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B) :
    G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B =
      2 * (((A : Set V) ∩ X).ncard : ℤ) + (k : ℤ) * (((A : Set V) ∩ Y).ncard : ℤ) -
        (k : ℤ) * (B.card : ℤ) +
        (G.crossEdgeCount B (remNonSingletonVerts G X k A B) : ℤ) -
        ((nonSingletonOddComps G X k A B).ncard : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let H := ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.ind fun x ↦ ⟨x, rfl⟩
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hsumA : ∑ x ∈ A, twoKUpper X k x =
      2 * (((A : Set V) ∩ X).ncard : ℤ) + (k : ℤ) * (((A : Set V) ∩ Y).ncard : ℤ) :=
    sum_twoKUpper_eq hXY.disjoint hcov k A
  have hsumB : ∑ y ∈ B, twoKLower X k y = (k : ℤ) * (B.card : ℤ) := by
    rw [Finset.sum_congr rfl fun y hy ↦
        twoKLower_of_notMem k (Set.disjoint_right.mp hXY.disjoint (hBY hy)),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  let Ufin : Finset V := (Set.toFinite (remVerts A B)).toFinset
  have hdegB : ∑ y ∈ B, ((G.neighborSet y \ (A : Set V)).ncard : ℤ) =
      (G.crossEdgeCount B Ufin : ℤ) := by
    rw [SimpleGraph.crossEdgeCount_eq_sum_neighborFinset, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y hyB ↦ ?_
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1; ext w
    simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, Ufin, Set.Finite.mem_toFinset, mem_remVerts_iff]
    refine ⟨fun ⟨hyw, hwA⟩ ↦ ⟨hyw, hwA, fun hwB ↦ ?_⟩, fun ⟨hyw, hwA, _⟩ ↦ ⟨hyw, hwA⟩⟩
    exact Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' (hBY hyB) hyw.symm) (hBY hwB)
  let U0fin : Finset V := (Set.toFinite (singletonXVerts G X k A B)).toFinset
  have hU_split : Ufin = remNonSingletonVerts G X k A B ∪ U0fin := by
    ext v
    simp only [Ufin, U0fin, Finset.mem_union, Set.Finite.mem_toFinset,
      mem_remNonSingletonVerts_iff, mem_remVerts_iff, mem_singletonXVerts_iff]
    constructor
    · intro hv
      by_cases h : ∃ D ∈ singletonXOddComps G X k A B, v ∈ Subtype.val '' D.supp
      · exact Or.inr h
      · exact Or.inl ⟨hv, h⟩
    · rintro (⟨hv, _⟩ | ⟨D, _, u, _, rfl⟩)
      · exact hv
      · exact ⟨fun h ↦ u.2.2 (Or.inl h), fun h ↦ u.2.2 (Or.inr h)⟩
  have hdisj_U : Disjoint (remNonSingletonVerts G X k A B) U0fin :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦
      (mem_remNonSingletonVerts_iff.mp h1).2 ((Set.Finite.mem_toFinset _).mp h2)
  have hU0_biUnion : U0fin =
      (Set.toFinite (singletonXOddComps G X k A B)).toFinset.biUnion compVerts := by
    ext v
    rw [Set.Finite.mem_toFinset, mem_singletonXVerts_iff, Finset.mem_biUnion]
    refine exists_congr fun D ↦ and_congr (Set.Finite.mem_toFinset _).symm ?_
    rw [← Finset.mem_coe, coe_compVerts]
  have hce_U0 : G.crossEdgeCount B U0fin = (singletonXOddComps G X k A B).ncard := by
    rw [hU0_biUnion, crossEdgeCount_biUnion_right G B _ compVerts
      (fun _ _ _ _ hne ↦ disjoint_compVerts hne)]
    have h1 : ∀ D ∈ (Set.toFinite (singletonXOddComps G X k A B)).toFinset,
        G.crossEdgeCount B (compVerts D) = 1 := fun D hD ↦ by
      rw [SimpleGraph.crossEdgeCount_comm]
      exact crossEdgeCount_singletonXOddComps_eq_one hXY hcov heven hB
        ((Set.Finite.mem_toFinset _).mp hD)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hce_U : G.crossEdgeCount B Ufin =
      G.crossEdgeCount B (remNonSingletonVerts G X k A B) +
        (singletonXOddComps G X k A B).ncard := by
    rw [hU_split, SimpleGraph.crossEdgeCount_union_right G hdisj_U, hce_U0]
  have hodd_split : (nonSingletonOddComps G X k A B).ncard +
        (singletonXOddComps G X k A B).ncard =
      G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
        (A : Set V) (B : Set V) := by
    rw [SimpleGraph.partialParityOddComponentsCard_def, nonSingletonOddComps_def]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h ↦ h.1) (Set.toFinite _)
  rw [SimpleGraph.partialParityDelta_def, hsumA, hsumB, hdegB, hce_U]
  omega

/-- Strict negativity of the expanded deficit expression (Eq. (5), `\label{eq6}` of
`arXiv:2304.14172v3`) for any biased barrier `(A, B)`. -/
theorem barrier_eq_six_lt_zero [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B) :
    2 * (((A : Set V) ∩ X).ncard : ℤ) + (k : ℤ) * (((A : Set V) ∩ Y).ncard : ℤ) -
        (k : ℤ) * (B.card : ℤ) +
        (G.crossEdgeCount B (remNonSingletonVerts G X k A B) : ℤ) -
        ((nonSingletonOddComps G X k A B).ncard : ℤ) < 0 := by
  rw [← partialParityDelta_eq_six hXY hcov heven hB]
  rw [isBiasedBarrier_def] at hB
  exact (isBarrier_iff.mp hB.1).2

end OddPartitionAndEqSix

end Papers.arxiv_2304_14172
