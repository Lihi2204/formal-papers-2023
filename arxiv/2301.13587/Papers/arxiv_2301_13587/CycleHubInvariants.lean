module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchita Goyal, Rekha Santhanam,
   "Cofibration category structures on the category of graphs", arXiv:2301.13587,
   https://arxiv.org/abs/2301.13587. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13587.CofibrationObstruction

/-!
# Cycle-Hub and Attached-Cycle Invariants for Graph Pushouts

Provides graph invariants based on long degree-2 cycle chains and attached odd cycles used in
Proposition 3.2 and Corollary 3.3 of Goyal and Santhanam,
*Cofibration category structures on the category of graphs* (`arXiv:2301.13587v2`).

## Main Results

- `FinSymGraph.HasLongCycleHub4`, `FinSymGraph.HasLooplessLongCycleHub4`,
  `FinSymGraph.HasAttachedCycle`, `FinSymGraph.HasAdjacentAttachedCycles`, and their invariance
  under graph isomorphism.
- `FinSymGraph.exists_stiffSubgraph_hasLongCycleHub4` and
  `FinSymGraph.exists_stiffSubgraph_hasAdjacentAttachedCycles`: existence of rigid core stiff
  subgraphs carrying these invariants in `attachTwoCycles`.
- `FinSymGraph.not_hasLongCycleHub4_attachTwoCycles` and
  `FinSymGraph.not_hasLooplessLongCycleHub4_attachTwoCycles_self_looped`: impossibility of
  4-way cycle hubs on distinct or self-looped attachment vertices.
-/

public section

namespace Papers.arxiv_2301_13587

open CategoryTheory CategoryTheory.Limits

namespace FinSymGraph

/-! ### Cycle-Hub and Attached-Cycle Invariants for Pushouts -/

/-- `HasLongCycleHub4 G k` holds when `G` has a vertex `h` adjacent to 4 distinct vertices, each
starting a cycle chain of length `k + 1`. -/
@[expose] def HasLongCycleHub4 (G : FinSymGraph) (k : ℕ) : Prop :=
  ∃ (h : G.V) (v : Fin 4 → G.V), Function.Injective v ∧
    (∀ i, G.Adj h (v i)) ∧ (∀ i, HasCycleChain G k (v i))

/-- Isomorphisms preserve and reflect `HasLongCycleHub4`. -/
theorem hasLongCycleHub4_iff_of_iso {G H : FinSymGraph} (e : G ≅ H) (k : ℕ) :
    HasLongCycleHub4 G k ↔ HasLongCycleHub4 H k := by
  let φ := isoToDigraphIso e
  change HasLongCycleHub4 G k ↔ HasLongCycleHub4 H k
  refine ⟨fun ⟨h, v, hinj, hadj, hchain⟩ ↦
      ⟨φ h, fun i ↦ φ (v i), φ.injective.comp hinj,
       fun i ↦ φ.map_rel_iff.mpr (hadj i),
       fun i ↦ (hasCycleChain_iff_of_iso e k (v i)).mp (hchain i)⟩,
    fun ⟨h, v, hinj, hadj, hchain⟩ ↦
      ⟨φ.symm h, fun i ↦ φ.symm (v i), φ.symm.injective.comp hinj,
       fun i ↦ φ.symm.map_rel_iff.mpr (hadj i),
       fun i ↦ (hasCycleChain_iff_of_iso e.symm k (v i)).mp (hchain i)⟩⟩

/-- `HasLooplessLongCycleHub4 G k` holds when `G` has a loopless vertex `h` adjacent to 4
distinct vertices, each starting a cycle chain of length `k + 1`. -/
@[expose] def HasLooplessLongCycleHub4 (G : FinSymGraph) (k : ℕ) : Prop :=
  ∃ (h : G.V) (v : Fin 4 → G.V), ¬ G.Adj h h ∧ Function.Injective v ∧
    (∀ i, G.Adj h (v i)) ∧ (∀ i, HasCycleChain G k (v i))

/-- Isomorphisms preserve and reflect `HasLooplessLongCycleHub4`. -/
theorem hasLooplessLongCycleHub4_iff_of_iso {G H : FinSymGraph} (e : G ≅ H) (k : ℕ) :
    HasLooplessLongCycleHub4 G k ↔ HasLooplessLongCycleHub4 H k := by
  let φ := isoToDigraphIso e
  change HasLooplessLongCycleHub4 G k ↔ HasLooplessLongCycleHub4 H k
  refine ⟨fun ⟨h, v, hloop, hinj, hadj, hchain⟩ ↦
      ⟨φ h, fun i ↦ φ (v i), fun hl ↦ hloop (φ.map_rel_iff.mp hl), φ.injective.comp hinj,
       fun i ↦ φ.map_rel_iff.mpr (hadj i),
       fun i ↦ (hasCycleChain_iff_of_iso e k (v i)).mp (hchain i)⟩,
    fun ⟨h, v, hloop, hinj, hadj, hchain⟩ ↦
      ⟨φ.symm h, fun i ↦ φ.symm (v i), fun hl ↦ hloop (φ.symm.map_rel_iff.mp hl),
       φ.symm.injective.comp hinj, fun i ↦ φ.symm.map_rel_iff.mpr (hadj i),
       fun i ↦ (hasCycleChain_iff_of_iso e.symm k (v i)).mp (hchain i)⟩⟩

/-- `HasAttachedCycle G L u` holds when `G` contains an injective path `f 0, …, f (L - 1)` of
loopless degree-2 vertices whose two endpoints are both adjacent to `u`. -/
@[expose] def HasAttachedCycle (G : FinSymGraph) (L : ℕ) (u : G.V) : Prop :=
  ∃ (hL : 1 ≤ L) (f : Fin L → G.V), Function.Injective f ∧
    (∀ i, IsDeg2Loopless G (f i)) ∧
    (∀ i : Fin (L - 1), G.Adj (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)) ∧
    G.Adj u (f ⟨0, by omega⟩) ∧ G.Adj u (f ⟨L - 1, by omega⟩)

/-- Isomorphisms preserve and reflect `HasAttachedCycle`. -/
theorem hasAttachedCycle_iff_of_iso {G H : FinSymGraph} (e : G ≅ H) (L : ℕ) (u : G.V) :
    HasAttachedCycle G L u ↔ HasAttachedCycle H L (e.hom u) := by
  let φ := isoToDigraphIso e
  change HasAttachedCycle G L u ↔ HasAttachedCycle H L (φ u)
  refine ⟨fun ⟨hL, f, hinj, hdeg, hadj, hu0, hulast⟩ ↦
      ⟨hL, fun i ↦ φ (f i), φ.injective.comp hinj,
       fun i ↦ (isDeg2Loopless_iff_of_iso e (f i)).mp (hdeg i),
       fun i ↦ φ.map_rel_iff.mpr (hadj i),
       φ.map_rel_iff.mpr hu0, φ.map_rel_iff.mpr hulast⟩,
    fun ⟨hL, f, hinj, hdeg, hadj, hu0, hulast⟩ ↦
      ⟨hL, fun i ↦ φ.symm (f i), φ.symm.injective.comp hinj,
       fun i ↦ (isDeg2Loopless_iff_of_iso e.symm (f i)).mp (hdeg i),
       fun i ↦ φ.symm.map_rel_iff.mpr (hadj i),
       by simpa [φ] using φ.symm.map_rel_iff.mpr hu0,
       by simpa [φ] using φ.symm.map_rel_iff.mpr hulast⟩⟩

/-- `HasAdjacentAttachedCycles G N` holds when `G` has two adjacent vertices `u, v` carrying
attached cycles of lengths `2 * N + 1` and `2 * N + 3` respectively. -/
@[expose] def HasAdjacentAttachedCycles (G : FinSymGraph) (N : ℕ) : Prop :=
  ∃ u v : G.V, G.Adj u v ∧ HasAttachedCycle G (2 * N) u ∧ HasAttachedCycle G (2 * N + 2) v

/-- Isomorphisms preserve and reflect `HasAdjacentAttachedCycles`. -/
theorem hasAdjacentAttachedCycles_iff_of_iso {G H : FinSymGraph} (e : G ≅ H) (N : ℕ) :
    HasAdjacentAttachedCycles G N ↔ HasAdjacentAttachedCycles H N := by
  let φ := isoToDigraphIso e
  change HasAdjacentAttachedCycles G N ↔ HasAdjacentAttachedCycles H N
  refine ⟨fun ⟨u, v, hadj, hcu, hcv⟩ ↦
      ⟨φ u, φ v, φ.map_rel_iff.mpr hadj,
       (hasAttachedCycle_iff_of_iso e (2 * N) u).mp hcu,
       (hasAttachedCycle_iff_of_iso e (2 * N + 2) v).mp hcv⟩,
    fun ⟨u, v, hadj, hcu, hcv⟩ ↦
      ⟨φ.symm u, φ.symm v, φ.symm.map_rel_iff.mpr hadj,
       (hasAttachedCycle_iff_of_iso e.symm (2 * N) u).mp hcu,
       (hasAttachedCycle_iff_of_iso e.symm (2 * N + 2) v).mp hcv⟩⟩

private theorem isDeg2Loopless_induce_of_nbrs_mem {G : FinSymGraph} {S : Set G.V} [Fintype S]
    {v : G.V} (hv : v ∈ S) (hdeg : IsDeg2Loopless G v) (hnbrS : ∀ z, G.Adj v z → z ∈ S) :
    IsDeg2Loopless (G.induce S) ⟨v, hv⟩ := by
  obtain ⟨hloop, x, y, hxy, hnbr⟩ := hdeg
  have hxS : x ∈ S := hnbrS x ((hnbr x).mpr (Or.inl rfl))
  have hyS : y ∈ S := hnbrS y ((hnbr y).mpr (Or.inr rfl))
  refine ⟨fun h ↦ hloop ((induce_adj _ _ _ _).mp h), ⟨x, hxS⟩, ⟨y, hyS⟩,
    fun h ↦ hxy (congrArg Subtype.val h), fun z ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rcases (hnbr z.1).mp ((induce_adj _ _ _ _).mp h) with hzx | hzy
    · exact Or.inl (Subtype.ext hzx)
    · exact Or.inr (Subtype.ext hzy)
  · rcases h with rfl | rfl
    · exact (induce_adj _ _ _ _).mpr ((hnbr x).mpr (Or.inl rfl))
    · exact (induce_adj _ _ _ _).mpr ((hnbr y).mpr (Or.inr rfl))

private theorem isDeg2Loopless_induce_left (H : FinSymGraph) (u₁ u₂ : H.V)
    {N : ℕ} (hN : 4 ≤ N) {S : Set (attachTwoCycles H u₁ u₂ N).V} [Fintype S]
    (hS : IsRigidCoreSet H u₁ u₂ N S) (i : Fin (2 * N)) :
    IsDeg2Loopless ((attachTwoCycles H u₁ u₂ N).induce S)
      ⟨.inr (.inl i), hS.2.2 (.inl i)⟩ :=
  isDeg2Loopless_induce_of_nbrs_mem (hS.2.2 (.inl i))
    (isDeg2Loopless_attachTwoCycles_left H u₁ u₂ hN i) fun z hadj ↦ by
      cases z with
      | inl h => rcases hadj with ⟨rfl, _⟩; exact hS.1
      | inr w => exact hS.2.2 w

private theorem isDeg2Loopless_induce_right (H : FinSymGraph) (u₁ u₂ : H.V)
    {N : ℕ} (hN : 4 ≤ N) {S : Set (attachTwoCycles H u₁ u₂ N).V} [Fintype S]
    (hS : IsRigidCoreSet H u₁ u₂ N S) (j : Fin (2 * N + 2)) :
    IsDeg2Loopless ((attachTwoCycles H u₁ u₂ N).induce S)
      ⟨.inr (.inr j), hS.2.2 (.inr j)⟩ :=
  isDeg2Loopless_induce_of_nbrs_mem (hS.2.2 (.inr j))
    (isDeg2Loopless_attachTwoCycles_right H u₁ u₂ hN j) fun z hadj ↦ by
      cases z with
      | inl h => rcases hadj with ⟨rfl, _⟩; exact hS.2.1
      | inr w => exact hS.2.2 w

private theorem hasCycleChain_induce_left (H : FinSymGraph) (u₁ u₂ : H.V)
    {N : ℕ} (hN : 4 ≤ N) {S : Set (attachTwoCycles H u₁ u₂ N).V} [Fintype S]
    (hS : IsRigidCoreSet H u₁ u₂ N S) (i : Fin (2 * N)) :
    HasCycleChain ((attachTwoCycles H u₁ u₂ N).induce S) N
      ⟨.inr (.inl i), hS.2.2 (.inl i)⟩ := by
  by_cases hi : i.1 < N
  · refine ⟨fun t ↦ ⟨.inr (.inl ⟨i.1 + t.1, by omega⟩), hS.2.2 _⟩,
      fun t₁ t₂ h ↦ ?_, Subtype.ext rfl,
      fun t ↦ isDeg2Loopless_induce_left H u₁ u₂ hN hS _,
      fun t ↦ (induce_adj _ _ _ _).mpr (Or.inl (by dsimp; omega))⟩
    injection h with h1
    injection h1 with h2
    injection h2 with h3
    have := congrArg Fin.val h3
    dsimp at this
    exact Fin.ext (by omega)
  · refine ⟨fun t ↦ ⟨.inr (.inl ⟨i.1 - t.1, by omega⟩), hS.2.2 _⟩,
      fun t₁ t₂ h ↦ ?_, Subtype.ext rfl,
      fun t ↦ isDeg2Loopless_induce_left H u₁ u₂ hN hS _,
      fun t ↦ (induce_adj _ _ _ _).mpr (Or.inr (by dsimp; omega))⟩
    injection h with h1
    injection h1 with h2
    injection h2 with h3
    have := congrArg Fin.val h3
    dsimp at this
    exact Fin.ext (by omega)

private theorem hasCycleChain_induce_right (H : FinSymGraph) (u₁ u₂ : H.V)
    {N : ℕ} (hN : 4 ≤ N) {S : Set (attachTwoCycles H u₁ u₂ N).V} [Fintype S]
    (hS : IsRigidCoreSet H u₁ u₂ N S) (j : Fin (2 * N + 2)) :
    HasCycleChain ((attachTwoCycles H u₁ u₂ N).induce S) N
      ⟨.inr (.inr j), hS.2.2 (.inr j)⟩ := by
  by_cases hj : j.1 ≤ N
  · refine ⟨fun t ↦ ⟨.inr (.inr ⟨j.1 + t.1, by omega⟩), hS.2.2 _⟩,
      fun t₁ t₂ h ↦ ?_, Subtype.ext rfl,
      fun t ↦ isDeg2Loopless_induce_right H u₁ u₂ hN hS _,
      fun t ↦ (induce_adj _ _ _ _).mpr (Or.inl (by dsimp; omega))⟩
    injection h with h1
    injection h1 with h2
    injection h2 with h3
    have := congrArg Fin.val h3
    dsimp at this
    exact Fin.ext (by omega)
  · refine ⟨fun t ↦ ⟨.inr (.inr ⟨j.1 - t.1, by omega⟩), hS.2.2 _⟩,
      fun t₁ t₂ h ↦ ?_, Subtype.ext rfl,
      fun t ↦ isDeg2Loopless_induce_right H u₁ u₂ hN hS _,
      fun t ↦ (induce_adj _ _ _ _).mpr (Or.inr (by dsimp; omega))⟩
    injection h with h1
    injection h1 with h2
    injection h2 with h3
    have := congrArg Fin.val h3
    dsimp at this
    exact Fin.ext (by omega)

/-- `attachTwoCycles H u u N` contains a rigid core stiff subgraph with `HasLongCycleHub4`
(and `HasLooplessLongCycleHub4` when `¬ H.Adj u u`). -/
theorem exists_stiffSubgraph_hasLongCycleHub4 (H : FinSymGraph) (u : H.V)
    {N : ℕ} (hN : 4 ≤ N) :
    ∃ (S : Set (attachTwoCycles H u u N).V) (_ : Fintype S),
      (attachTwoCycles H u u N).IsStiffSubgraph S ∧
      HasLongCycleHub4 ((attachTwoCycles H u u N).induce S) N ∧
      (¬ H.Adj u u → HasLooplessLongCycleHub4 ((attachTwoCycles H u u N).induce S) N) := by
  obtain ⟨S, instS, hstiff, hcore⟩ := exists_stiffSubgraph_containing_core H u u hN
  let v : Fin 4 → S := ![
    ⟨.inr (.inl ⟨0, by omega⟩), hcore.2.2 _⟩,
    ⟨.inr (.inl ⟨2 * N - 1, by omega⟩), hcore.2.2 _⟩,
    ⟨.inr (.inr ⟨0, by omega⟩), hcore.2.2 _⟩,
    ⟨.inr (.inr ⟨2 * N + 1, by omega⟩), hcore.2.2 _⟩]
  have hvinj : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; injection hij with h1; injection h1 with h2;
         first | cases h2 | (injection h2 with h3; injection h3 with h4; omega))
  have hvadj : ∀ i, ((attachTwoCycles H u u N).induce S).Adj ⟨.inl u, hcore.1⟩ (v i) := by
    intro i
    fin_cases i
    · exact (induce_adj _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩
    · exact (induce_adj _ _ _ _).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩
    · exact (induce_adj _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩
    · exact (induce_adj _ _ _ _).mpr ⟨rfl, Or.inr rfl⟩
  have hvchain : ∀ i, HasCycleChain ((attachTwoCycles H u u N).induce S) N (v i) := by
    intro i
    fin_cases i <;> first
      | exact hasCycleChain_induce_left H u u hN hcore _
      | exact hasCycleChain_induce_right H u u hN hcore _
  exact ⟨S, instS, hstiff, ⟨⟨.inl u, hcore.1⟩, v, hvinj, hvadj, hvchain⟩,
    fun hloop ↦ ⟨⟨.inl u, hcore.1⟩, v, fun h ↦ hloop ((induce_adj _ _ _ _).mp h),
      hvinj, hvadj, hvchain⟩⟩

/-- When `H.Adj u₁ u₂`, `attachTwoCycles H u₁ u₂ N` contains a rigid core stiff subgraph with
`HasAdjacentAttachedCycles`. -/
theorem exists_stiffSubgraph_hasAdjacentAttachedCycles (H : FinSymGraph) {u₁ u₂ : H.V}
    {N : ℕ} (hN : 4 ≤ N) (hadj : H.Adj u₁ u₂) :
    ∃ (S : Set (attachTwoCycles H u₁ u₂ N).V) (_ : Fintype S),
      (attachTwoCycles H u₁ u₂ N).IsStiffSubgraph S ∧
      HasAdjacentAttachedCycles ((attachTwoCycles H u₁ u₂ N).induce S) N := by
  obtain ⟨S, instS, hstiff, hcore⟩ := exists_stiffSubgraph_containing_core H u₁ u₂ hN
  refine ⟨S, instS, hstiff, ⟨.inl u₁, hcore.1⟩, ⟨.inl u₂, hcore.2.1⟩,
    (induce_adj _ _ _ _).mpr hadj,
    ⟨by omega, fun i ↦ ⟨.inr (.inl i), hcore.2.2 _⟩,
      fun i j h ↦ by
        injection h with h1; injection h1 with h2; cases h2; rfl,
      fun i ↦ isDeg2Loopless_induce_left H u₁ u₂ hN hcore i,
      fun i ↦ (induce_adj _ _ _ _).mpr (Or.inl rfl),
      (induce_adj _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩,
      (induce_adj _ _ _ _).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩⟩,
    ⟨by omega, fun j ↦ ⟨.inr (.inr j), hcore.2.2 _⟩,
      fun i j h ↦ by
        injection h with h1; injection h1 with h2; cases h2; rfl,
      fun j ↦ isDeg2Loopless_induce_right H u₁ u₂ hN hcore j,
      fun j ↦ (induce_adj _ _ _ _).mpr (Or.inl rfl),
      (induce_adj _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩,
      (induce_adj _ _ _ _).mpr ⟨rfl, Or.inr rfl⟩⟩⟩

private theorem not_isDeg2Loopless_of_three_nbrs {G : FinSymGraph} {h u v w : G.V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hau : G.Adj h u) (hav : G.Adj h v) (haw : G.Adj h w) :
    ¬ IsDeg2Loopless G h := by
  rintro ⟨_, x, y, _, hnbr⟩
  rcases (hnbr u).mp hau with rfl | rfl <;>
    rcases (hnbr v).mp hav with rfl | rfl <;>
    rcases (hnbr w).mp haw with rfl | rfl <;>
    simp_all

private theorem not_isDeg2Loopless_inr_induce (H : FinSymGraph) (u₁ u₂ : H.V)
    {N : ℕ} (hN : 4 ≤ N) {S : Set (attachTwoCycles H u₁ u₂ N).V} [Fintype S]
    {h u v w : S} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hau : ((attachTwoCycles H u₁ u₂ N).induce S).Adj h u)
    (hav : ((attachTwoCycles H u₁ u₂ N).induce S).Adj h v)
    (haw : ((attachTwoCycles H u₁ u₂ N).induce S).Adj h w) :
    ∃ a : H.V, h.1 = .inl a := by
  cases hh : h.1 with
  | inl a => exact ⟨a, rfl⟩
  | inr y =>
    exfalso
    have hadju : (attachTwoCycles H u₁ u₂ N).Adj (.inr y) u.1 :=
      hh ▸ (induce_adj _ _ _ _).mp hau
    have hadjv : (attachTwoCycles H u₁ u₂ N).Adj (.inr y) v.1 :=
      hh ▸ (induce_adj _ _ _ _).mp hav
    have hadjw : (attachTwoCycles H u₁ u₂ N).Adj (.inr y) w.1 :=
      hh ▸ (induce_adj _ _ _ _).mp haw
    cases y with
    | inl i =>
      obtain ⟨_, x, y', _, hnbr⟩ := isDeg2Loopless_attachTwoCycles_left H u₁ u₂ hN i
      rcases (hnbr u.1).mp hadju with h1 | h2 <;>
        rcases (hnbr v.1).mp hadjv with h3 | h4 <;>
        rcases (hnbr w.1).mp hadjw with h5 | h6 <;>
        first
        | exact huv (Subtype.ext (Eq.trans h1 (Eq.symm h3)))
        | exact huv (Subtype.ext (Eq.trans h2 (Eq.symm h4)))
        | exact huw (Subtype.ext (Eq.trans h1 (Eq.symm h5)))
        | exact huw (Subtype.ext (Eq.trans h2 (Eq.symm h6)))
        | exact hvw (Subtype.ext (Eq.trans h3 (Eq.symm h5)))
        | exact hvw (Subtype.ext (Eq.trans h4 (Eq.symm h6)))
    | inr j =>
      obtain ⟨_, x, y', _, hnbr⟩ := isDeg2Loopless_attachTwoCycles_right H u₁ u₂ hN j
      rcases (hnbr u.1).mp hadju with h1 | h2 <;>
        rcases (hnbr v.1).mp hadjv with h3 | h4 <;>
        rcases (hnbr w.1).mp hadjw with h5 | h6 <;>
        first
        | exact huv (Subtype.ext (Eq.trans h1 (Eq.symm h3)))
        | exact huv (Subtype.ext (Eq.trans h2 (Eq.symm h4)))
        | exact huw (Subtype.ext (Eq.trans h1 (Eq.symm h5)))
        | exact huw (Subtype.ext (Eq.trans h2 (Eq.symm h6)))
        | exact hvw (Subtype.ext (Eq.trans h3 (Eq.symm h5)))
        | exact hvw (Subtype.ext (Eq.trans h4 (Eq.symm h6)))

private structure LeftChainEntry (H : FinSymGraph) (u₁ u₂ : H.V) (N : ℕ)
    (S : Set (attachTwoCycles H u₁ u₂ N).V) [Fintype S] (h v : S) where
  f : Fin (N + 1) → S
  hinj : Function.Injective f
  hf0 : f 0 = v
  hdeg : ∀ t : Fin (N + 1), IsDeg2Loopless ((attachTwoCycles H u₁ u₂ N).induce S) (f t)
  hadj : ∀ t : Fin N, ((attachTwoCycles H u₁ u₂ N).induce S).Adj (f t.castSucc) (f t.succ)
  m : ℕ
  hm_pos : 0 < m
  hm_lt : m < N
  c : H.V
  hc_u : c = u₁ ∨ c = u₂
  hpre : ∀ k (hk : k < m), ∃ a : H.V, (f ⟨k, by have := hm_lt; omega⟩).1 = .inl a
  hc_eq : (f ⟨m - 1, by have := hm_lt; omega⟩).1 = .inl c
  hm_inr : ∀ a : H.V, (f ⟨m, by have := hm_lt; omega⟩).1 ≠ .inl a
  hne_h : ∀ t : Fin (N + 1), f t ≠ h

private theorem exists_leftChainEntry (H : FinSymGraph) {u₁ u₂ : H.V}
    {N : ℕ} (hcard : Fintype.card H.V + 2 ≤ N)
    {S : Set (attachTwoCycles H u₁ u₂ N).V} [Fintype S]
    {h v : S} (hnotdeg : ¬ IsDeg2Loopless ((attachTwoCycles H u₁ u₂ N).induce S) h)
    {b : H.V} (hv : v.1 = .inl b)
    (hchain : HasCycleChain ((attachTwoCycles H u₁ u₂ N).induce S) N v) :
    Nonempty (LeftChainEntry H u₁ u₂ N S h v) := by
  classical
  obtain ⟨f, hinj, hf0, hdeg, hadj⟩ := hchain
  have hne_h : ∀ t : Fin (N + 1), f t ≠ h := fun t ht ↦ hnotdeg (ht ▸ hdeg t)
  have hex : ∃ t : Fin (N + 1), ∀ a : H.V, (f t).1 ≠ .inl a := by
    by_contra! hall
    choose g hg using hall
    have hginj : Function.Injective g := fun t₁ t₂ h ↦ hinj (Subtype.ext (by rw [hg t₁, hg t₂, h]))
    have := Fintype.card_le_of_injective g hginj
    simp at this
    omega
  let P : ℕ → Prop := fun m ↦ ∃ hm : m < N + 1, ∀ a : H.V, (f ⟨m, hm⟩).1 ≠ .inl a
  obtain ⟨t₀, ht₀⟩ := hex
  have hexNat : ∃ m, P m := ⟨t₀.1, t₀.2, ht₀⟩
  let m := Nat.find hexNat
  obtain ⟨hm, hm_inr⟩ := Nat.find_spec hexNat
  have hm' : m < N + 1 := hm
  have hm_pos : 0 < m := by
    by_contra! hm0
    have : f ⟨m, hm⟩ = v := by
      have : (⟨m, hm⟩ : Fin (N + 1)) = 0 := Fin.ext (by dsimp; omega)
      rw [this, hf0]
    exact hm_inr b (by rw [this, hv])
  have hpre : ∀ k (hk : k < m), ∃ a : H.V, (f ⟨k, Nat.lt_trans hk hm⟩).1 = .inl a := by
    intro k hk
    have hnot := Nat.find_min hexNat hk
    simp only [P, not_exists, not_forall, Classical.not_not] at hnot
    exact hnot (Nat.lt_trans hk hm)
  obtain ⟨c, hc_eq⟩ := hpre (m - 1) (by omega)
  have hm_lt : m < N := by
    by_contra! hge
    have hmN : m = N := by omega
    have hpreN : ∀ k : Fin N, ∃ a : H.V, (f ⟨k.1, by omega⟩).1 = .inl a :=
      fun k ↦ hpre k.1 (by omega)
    choose g hg using hpreN
    have hginj : Function.Injective g := fun k₁ k₂ h ↦ by
      have heq : (f ⟨k₁.1, by omega⟩).1 = (f ⟨k₂.1, by omega⟩).1 := by
        rw [hg k₁, hg k₂, h]
      have hfin : (⟨k₁.1, by omega⟩ : Fin (N + 1)) = ⟨k₂.1, by omega⟩ :=
        hinj (Subtype.ext heq)
      exact Fin.ext (congrArg (fun x : Fin (N + 1) ↦ x.1) hfin)
    have := Fintype.card_le_of_injective g hginj
    simp at this
    omega
  have hadj_entry : (attachTwoCycles H u₁ u₂ N).Adj (.inl c) (f ⟨m, hm⟩).1 := by
    have := (induce_adj _ _ _ _).mp (hadj ⟨m - 1, by omega⟩)
    have hidx₀ : (⟨m - 1, by omega⟩ : Fin N).castSucc =
        ⟨m - 1, Nat.lt_trans (by omega) hm⟩ := Fin.ext rfl
    have hidx : (⟨m - 1, by omega⟩ : Fin N).succ = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hidx₀, hc_eq] at this
    exact this
  have hc_u : c = u₁ ∨ c = u₂ := by
    cases hfm : (f ⟨m, hm⟩).1 with
    | inl a => exact absurd hfm (hm_inr a)
    | inr y =>
      rw [hfm] at hadj_entry
      cases y with
      | inl i => exact Or.inl hadj_entry.1
      | inr j => exact Or.inr hadj_entry.1
  exact ⟨⟨f, hinj, hf0, hdeg, hadj, m, hm_pos, hm_lt, c, hc_u, hpre, hc_eq, hm_inr, hne_h⟩⟩

private theorem no_two_distinct_left_nbrs_with_same_entry (H : FinSymGraph) {u₁ u₂ : H.V}
    {N : ℕ} {S : Set (attachTwoCycles H u₁ u₂ N).V} [Fintype S]
    {h v₂ v₃ : S} (hvne : v₂ ≠ v₃)
    (hadj₂ : ((attachTwoCycles H u₁ u₂ N).induce S).Adj h v₂)
    (hadj₃ : ((attachTwoCycles H u₁ u₂ N).induce S).Adj h v₃)
    (e₂ : LeftChainEntry H u₁ u₂ N S h v₂)
    (e₃ : LeftChainEntry H u₁ u₂ N S h v₃)
    (hc_eq : e₂.c = e₃.c) : False := by
  let G := attachTwoCycles H u₁ u₂ N
  have hm2_pos := e₂.hm_pos
  have hm2_lt := e₂.hm_lt
  have hm3_pos := e₃.hm_pos
  have hm3_lt := e₃.hm_lt
  have hw_eq : e₂.f ⟨e₂.m - 1, by omega⟩ = e₃.f ⟨e₃.m - 1, by omega⟩ :=
    Subtype.ext (e₂.hc_eq.trans ((congrArg Sum.inl hc_eq).trans e₃.hc_eq.symm))
  have hdeg_w := e₂.hdeg ⟨e₂.m - 1, by omega⟩
  obtain ⟨_, x, y, _, hnbr_w⟩ := hdeg_w
  have hw_y₂ : (G.induce S).Adj (e₂.f ⟨e₂.m - 1, by omega⟩) (e₂.f ⟨e₂.m, by omega⟩) := by
    have := e₂.hadj ⟨e₂.m - 1, by omega⟩
    have hidx : (⟨e₂.m - 1, by omega⟩ : Fin N).succ = ⟨e₂.m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at this
  have hw_y₃ : (G.induce S).Adj (e₂.f ⟨e₂.m - 1, by omega⟩) (e₃.f ⟨e₃.m, by omega⟩) := by
    rw [hw_eq]
    have := e₃.hadj ⟨e₃.m - 1, by omega⟩
    have hidx : (⟨e₃.m - 1, by omega⟩ : Fin N).succ = ⟨e₃.m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at this
  let p₂ : S := if hm2 : 2 ≤ e₂.m then e₂.f ⟨e₂.m - 2, by omega⟩ else h
  let p₃ : S := if hm3 : 2 ≤ e₃.m then e₃.f ⟨e₃.m - 2, by omega⟩ else h
  have hw_p₂ : (G.induce S).Adj (e₂.f ⟨e₂.m - 1, by omega⟩) p₂ := by
    dsimp only [p₂]
    split_ifs with hm2
    · have := e₂.hadj ⟨e₂.m - 2, by omega⟩
      have heq : (⟨e₂.m - 2, by omega⟩ : Fin N).succ = ⟨e₂.m - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq] at this
      exact (G.induce S).symm this
    · have hm1 : e₂.m = 1 := by omega
      have hfw : e₂.f ⟨e₂.m - 1, by omega⟩ = v₂ := by
        have : (⟨e₂.m - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp [hm1])
        rw [this, e₂.hf0]
      rw [hfw]
      exact (G.induce S).symm hadj₂
  have hw_p₃ : (G.induce S).Adj (e₂.f ⟨e₂.m - 1, by omega⟩) p₃ := by
    rw [hw_eq]
    dsimp only [p₃]
    split_ifs with hm3
    · have := e₃.hadj ⟨e₃.m - 2, by omega⟩
      have heq : (⟨e₃.m - 2, by omega⟩ : Fin N).succ = ⟨e₃.m - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq] at this
      exact (G.induce S).symm this
    · have hm1 : e₃.m = 1 := by omega
      have hfw : e₃.f ⟨e₃.m - 1, by omega⟩ = v₃ := by
        have : (⟨e₃.m - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp [hm1])
        rw [this, e₃.hf0]
      rw [hfw]
      exact (G.induce S).symm hadj₃
  have hy₂_ne_p₂ : e₂.f ⟨e₂.m, by omega⟩ ≠ p₂ := by
    dsimp only [p₂]
    split_ifs with hm2
    · intro heq
      have := congrArg Fin.val (e₂.hinj heq)
      dsimp at this; omega
    · exact e₂.hne_h _
  have hy₂_ne_p₃ : e₂.f ⟨e₂.m, by omega⟩ ≠ p₃ := by
    dsimp only [p₃]
    split_ifs with hm3
    · intro heq
      obtain ⟨a, ha⟩ := e₃.hpre (e₃.m - 2) (by omega)
      exact e₂.hm_inr a ((congrArg Subtype.val heq).trans ha)
    · exact e₂.hne_h _
  have hp₂_ne_y₃ : p₂ ≠ e₃.f ⟨e₃.m, by omega⟩ := by
    dsimp only [p₂]
    split_ifs with hm2
    · intro heq
      obtain ⟨a, ha⟩ := e₂.hpre (e₂.m - 2) (by omega)
      exact e₃.hm_inr a ((congrArg Subtype.val heq.symm).trans ha)
    · exact (e₃.hne_h _).symm
  have hp_eq : p₂ = p₃ := by
    rcases (hnbr_w _).mp hw_y₂ with h1 | h2 <;>
      rcases (hnbr_w _).mp hw_p₂ with h3 | h4 <;>
      rcases (hnbr_w _).mp hw_p₃ with h5 | h6 <;>
      first
      | exact absurd (h1.trans h3.symm) hy₂_ne_p₂
      | exact absurd (h2.trans h4.symm) hy₂_ne_p₂
      | exact absurd (h1.trans h5.symm) hy₂_ne_p₃
      | exact absurd (h2.trans h6.symm) hy₂_ne_p₃
      | exact h3.trans h5.symm
      | exact h4.trans h6.symm
  dsimp only [p₂, p₃] at hp_eq
  split_ifs at hp_eq with hm2 hm3 hm3
  · have hback : ∀ d ≤ min (e₂.m - 1) (e₃.m - 1),
        e₂.f ⟨e₂.m - 1 - d, by omega⟩ = e₃.f ⟨e₃.m - 1 - d, by omega⟩ := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro hd
        rcases d with _ | _ | k
        · simpa using hw_eq
        · have h1 : (⟨e₂.m - 1 - 1, by omega⟩ : Fin (N + 1)) = ⟨e₂.m - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨e₃.m - 1 - 1, by omega⟩ : Fin (N + 1)) = ⟨e₃.m - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1, h2]
          exact hp_eq
        · have hk_pp := ih k (by omega) (by omega)
          have hk_prev := ih (k + 1) (by omega) (by omega)
          obtain ⟨_, x', y', _, hnbr_mid⟩ := e₂.hdeg ⟨e₂.m - 1 - (k + 1), by omega⟩
          have hadj_prev₂ : (G.induce S).Adj (e₂.f ⟨e₂.m - 1 - (k + 1), by omega⟩)
              (e₂.f ⟨e₂.m - 1 - k, by omega⟩) := by
            have := e₂.hadj ⟨e₂.m - 1 - (k + 1), by omega⟩
            have heq : (⟨e₂.m - 1 - (k + 1), by omega⟩ : Fin N).succ =
                ⟨e₂.m - 1 - k, by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [heq] at this
          have hadj_next₂ : (G.induce S).Adj (e₂.f ⟨e₂.m - 1 - (k + 1), by omega⟩)
              (e₂.f ⟨e₂.m - 1 - (k + 2), by omega⟩) := by
            have := e₂.hadj ⟨e₂.m - 1 - (k + 2), by omega⟩
            have heq : (⟨e₂.m - 1 - (k + 2), by omega⟩ : Fin N).succ =
                ⟨e₂.m - 1 - (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at this
            exact (G.induce S).symm this
          have hadj_next₃ : (G.induce S).Adj (e₂.f ⟨e₂.m - 1 - (k + 1), by omega⟩)
              (e₃.f ⟨e₃.m - 1 - (k + 2), by omega⟩) := by
            rw [hk_prev]
            have := e₃.hadj ⟨e₃.m - 1 - (k + 2), by omega⟩
            have heq : (⟨e₃.m - 1 - (k + 2), by omega⟩ : Fin N).succ =
                ⟨e₃.m - 1 - (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at this
            exact (G.induce S).symm this
          have hne₂ : e₂.f ⟨e₂.m - 1 - k, by omega⟩ ≠ e₂.f ⟨e₂.m - 1 - (k + 2), by omega⟩ := by
            intro heq
            have := congrArg Fin.val (e₂.hinj heq); dsimp at this; omega
          have hne₃ : e₂.f ⟨e₂.m - 1 - k, by omega⟩ ≠ e₃.f ⟨e₃.m - 1 - (k + 2), by omega⟩ := by
            rw [hk_pp]
            intro heq
            have := congrArg Fin.val (e₃.hinj heq); dsimp at this; omega
          rcases (hnbr_mid _).mp hadj_prev₂ with h1 | h2 <;>
            rcases (hnbr_mid _).mp hadj_next₂ with h3 | h4 <;>
            rcases (hnbr_mid _).mp hadj_next₃ with h5 | h6 <;>
            first
            | exact absurd (h1.trans h3.symm) hne₂
            | exact absurd (h2.trans h4.symm) hne₂
            | exact absurd (h1.trans h5.symm) hne₃
            | exact absurd (h2.trans h6.symm) hne₃
            | exact h3.trans h5.symm
            | exact h4.trans h6.symm
    by_cases hmeq : e₂.m = e₃.m
    · have h0 := hback (e₂.m - 1) (by omega)
      have hv₂ : e₂.f ⟨e₂.m - 1 - (e₂.m - 1), by omega⟩ = v₂ := by
        have : (⟨e₂.m - 1 - (e₂.m - 1), by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [this, e₂.hf0]
      have hv₃ : e₃.f ⟨e₃.m - 1 - (e₂.m - 1), by omega⟩ = v₃ := by
        have : (⟨e₃.m - 1 - (e₂.m - 1), by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [this, e₃.hf0]
      exact hvne (hv₂.symm.trans (h0.trans hv₃))
    · by_cases hlt : e₂.m < e₃.m
      · have h0 := hback (e₂.m - 1) (by omega)
        have hv₂ : e₂.f ⟨e₂.m - 1 - (e₂.m - 1), by omega⟩ = v₂ := by
          have : (⟨e₂.m - 1 - (e₂.m - 1), by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [this, e₂.hf0]
        let idx := e₃.m - e₂.m
        have hidx_pos : 0 < idx := by omega
        have hidx_lt : idx < N := by omega
        have hv₂_eq : v₂ = e₃.f ⟨idx, by omega⟩ :=
          hv₂.symm.trans (h0.trans (congrArg e₃.f (Fin.ext (by dsimp [idx]; omega))))
        obtain ⟨_, x', y', _, hnbr_v₂⟩ := e₃.hdeg ⟨idx, by omega⟩
        have hadj_a : (G.induce S).Adj (e₃.f ⟨idx, by omega⟩) (e₃.f ⟨idx - 1, by omega⟩) := by
          have := e₃.hadj ⟨idx - 1, by omega⟩
          have heq : (⟨idx - 1, by omega⟩ : Fin N).succ = ⟨idx, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq] at this
          exact (G.induce S).symm this
        have hadj_b : (G.induce S).Adj (e₃.f ⟨idx, by omega⟩) (e₃.f ⟨idx + 1, by omega⟩) :=
          e₃.hadj ⟨idx, hidx_lt⟩
        have hadj_h : (G.induce S).Adj (e₃.f ⟨idx, by omega⟩) h :=
          hv₂_eq ▸ (G.induce S).symm hadj₂
        have hab : e₃.f ⟨idx - 1, by omega⟩ ≠ e₃.f ⟨idx + 1, by omega⟩ := by
          intro heq
          have := congrArg Fin.val (e₃.hinj heq); dsimp at this; omega
        rcases (hnbr_v₂ _).mp hadj_a with h1 | h2 <;>
          rcases (hnbr_v₂ _).mp hadj_b with h3 | h4 <;>
          rcases (hnbr_v₂ _).mp hadj_h with h5 | h6 <;>
          first
          | exact absurd (h1.trans h3.symm) hab
          | exact absurd (h2.trans h4.symm) hab
          | exact e₃.hne_h _ (h1.trans h5.symm)
          | exact e₃.hne_h _ (h2.trans h6.symm)
          | exact e₃.hne_h _ (h3.trans h5.symm)
          | exact e₃.hne_h _ (h4.trans h6.symm)
      · have hgt : e₃.m < e₂.m := by omega
        have h0 := hback (e₃.m - 1) (by omega)
        have hv₃ : e₃.f ⟨e₃.m - 1 - (e₃.m - 1), by omega⟩ = v₃ := by
          have : (⟨e₃.m - 1 - (e₃.m - 1), by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [this, e₃.hf0]
        let idx := e₂.m - e₃.m
        have hidx_pos : 0 < idx := by omega
        have hidx_lt : idx < N := by omega
        have hv₃_eq : v₃ = e₂.f ⟨idx, by omega⟩ :=
          hv₃.symm.trans (h0.symm.trans (congrArg e₂.f (Fin.ext (by dsimp [idx]; omega))))
        obtain ⟨_, x', y', _, hnbr_v₃⟩ := e₂.hdeg ⟨idx, by omega⟩
        have hadj_a : (G.induce S).Adj (e₂.f ⟨idx, by omega⟩) (e₂.f ⟨idx - 1, by omega⟩) := by
          have := e₂.hadj ⟨idx - 1, by omega⟩
          have heq : (⟨idx - 1, by omega⟩ : Fin N).succ = ⟨idx, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq] at this
          exact (G.induce S).symm this
        have hadj_b : (G.induce S).Adj (e₂.f ⟨idx, by omega⟩) (e₂.f ⟨idx + 1, by omega⟩) :=
          e₂.hadj ⟨idx, hidx_lt⟩
        have hadj_h : (G.induce S).Adj (e₂.f ⟨idx, by omega⟩) h :=
          hv₃_eq ▸ (G.induce S).symm hadj₃
        have hab : e₂.f ⟨idx - 1, by omega⟩ ≠ e₂.f ⟨idx + 1, by omega⟩ := by
          intro heq
          have := congrArg Fin.val (e₂.hinj heq); dsimp at this; omega
        rcases (hnbr_v₃ _).mp hadj_a with h1 | h2 <;>
          rcases (hnbr_v₃ _).mp hadj_b with h3 | h4 <;>
          rcases (hnbr_v₃ _).mp hadj_h with h5 | h6 <;>
          first
          | exact absurd (h1.trans h3.symm) hab
          | exact absurd (h2.trans h4.symm) hab
          | exact e₂.hne_h _ (h1.trans h5.symm)
          | exact e₂.hne_h _ (h2.trans h6.symm)
          | exact e₂.hne_h _ (h3.trans h5.symm)
          | exact e₂.hne_h _ (h4.trans h6.symm)
  · exact e₂.hne_h _ hp_eq
  · exact e₃.hne_h _ hp_eq.symm
  · have hm2_1 : e₂.m = 1 := by omega
    have hm3_1 : e₃.m = 1 := by omega
    have hv₂ : e₂.f ⟨e₂.m - 1, by omega⟩ = v₂ := by
      have : (⟨e₂.m - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp [hm2_1])
      rw [this, e₂.hf0]
    have hv₃ : e₃.f ⟨e₃.m - 1, by omega⟩ = v₃ := by
      have : (⟨e₃.m - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp [hm3_1])
      rw [this, e₃.hf0]
    exact hvne (hv₂.symm.trans (hw_eq.trans hv₃))

/-- When `a₁ ≠ a₂` and `Fintype.card H.V + 2 ≤ N`, no induced subgraph of
`attachTwoCycles H a₁ a₂ N` satisfies `HasLongCycleHub4`. -/
theorem not_hasLongCycleHub4_attachTwoCycles (H : FinSymGraph) {a₁ a₂ : H.V}
    (hne : a₁ ≠ a₂) {N : ℕ} (hN : 4 ≤ N) (hcard : Fintype.card H.V + 2 ≤ N)
    (S : Set (attachTwoCycles H a₁ a₂ N).V) [Fintype S] :
    ¬ HasLongCycleHub4 ((attachTwoCycles H a₁ a₂ N).induce S) N := by
  rintro ⟨h, v, hinj, hadj, hchain⟩
  have hnotdeg : ¬ IsDeg2Loopless ((attachTwoCycles H a₁ a₂ N).induce S) h :=
    not_isDeg2Loopless_of_three_nbrs (fun e ↦ by cases hinj e) (fun e ↦ by cases hinj e)
      (fun e ↦ by cases hinj e) (hadj 0) (hadj 1) (hadj 2)
  obtain ⟨a, ha⟩ := not_isDeg2Loopless_inr_induce H a₁ a₂ hN
    (fun e ↦ by cases hinj e) (fun e ↦ by cases hinj e) (fun e ↦ by cases hinj e)
    (hadj 0) (hadj 1) (hadj 2)
  have h_not_three_inr : ∀ (i₁ i₂ i₃ : Fin 4), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      (∃ b, (v i₁).1 = .inl b) ∨ (∃ b, (v i₂).1 = .inl b) ∨ (∃ b, (v i₃).1 = .inl b) := by
    intro i₁ i₂ i₃ h12 h13 h23
    by_contra! hall
    rcases hall with ⟨h1, h2, h3⟩
    have hadj₁ : (attachTwoCycles H a₁ a₂ N).Adj (.inl a) (v i₁).1 :=
      ha ▸ (induce_adj _ _ _ _).mp (hadj i₁)
    have hadj₂ : (attachTwoCycles H a₁ a₂ N).Adj (.inl a) (v i₂).1 :=
      ha ▸ (induce_adj _ _ _ _).mp (hadj i₂)
    have hadj₃ : (attachTwoCycles H a₁ a₂ N).Adj (.inl a) (v i₃).1 :=
      ha ▸ (induce_adj _ _ _ _).mp (hadj i₃)
    cases hv1 : (v i₁).1 with
    | inl b => exact h1 b hv1
    | inr y₁ =>
      cases hv2 : (v i₂).1 with
      | inl b => exact h2 b hv2
      | inr y₂ =>
        cases hv3 : (v i₃).1 with
        | inl b => exact h3 b hv3
        | inr y₃ =>
          rw [hv1] at hadj₁; rw [hv2] at hadj₂; rw [hv3] at hadj₃
          cases y₁ with
          | inl k₁ =>
            rcases hadj₁ with ⟨rfl, hk₁⟩
            cases y₂ with
            | inr j₂ => exact hne hadj₂.1
            | inl k₂ =>
              rcases hadj₂ with ⟨_, hk₂⟩
              cases y₃ with
              | inr j₃ => exact hne hadj₃.1
              | inl k₃ =>
                rcases hadj₃ with ⟨_, hk₃⟩
                rcases hk₁ with c1 | c1 <;> rcases hk₂ with c2 | c2 <;>
                  rcases hk₃ with c3 | c3 <;>
                  first
                  | exact h12 (hinj (Subtype.ext (hv1.trans (by
                      rw [hv2]; congr 2; exact Fin.ext (by omega)))))
                  | exact h13 (hinj (Subtype.ext (hv1.trans (by
                      rw [hv3]; congr 2; exact Fin.ext (by omega)))))
                  | exact h23 (hinj (Subtype.ext (hv2.trans (by
                      rw [hv3]; congr 2; exact Fin.ext (by omega)))))
          | inr j₁ =>
            rcases hadj₁ with ⟨rfl, hj₁⟩
            cases y₂ with
            | inl k₂ => exact hne hadj₂.1.symm
            | inr j₂ =>
              rcases hadj₂ with ⟨_, hj₂⟩
              cases y₃ with
              | inl k₃ => exact hne hadj₃.1.symm
              | inr j₃ =>
                rcases hadj₃ with ⟨_, hj₃⟩
                rcases hj₁ with c1 | c1 <;> rcases hj₂ with c2 | c2 <;>
                  rcases hj₃ with c3 | c3 <;>
                  first
                  | exact h12 (hinj (Subtype.ext (hv1.trans (by
                      rw [hv2]; congr 2; exact Fin.ext (by omega)))))
                  | exact h13 (hinj (Subtype.ext (hv1.trans (by
                      rw [hv3]; congr 2; exact Fin.ext (by omega)))))
                  | exact h23 (hinj (Subtype.ext (hv2.trans (by
                      rw [hv3]; congr 2; exact Fin.ext (by omega)))))
  by_cases ha_mem : a = a₁ ∨ a = a₂
  · have h_two_inl : ∃ (i j : Fin 4) (bi bj : H.V),
        i ≠ j ∧ (v i).1 = .inl bi ∧ (v j).1 = .inl bj := by
      rcases h_not_three_inr 0 1 2 (by decide) (by decide) (by decide) with
          ⟨b0, h0⟩ | ⟨b1, h1⟩ | ⟨b2, h2⟩
      · rcases h_not_three_inr 1 2 3 (by decide) (by decide) (by decide) with
            ⟨b1, h1⟩ | ⟨b2, h2⟩ | ⟨b3, h3⟩
        · exact ⟨0, 1, b0, b1, by decide, h0, h1⟩
        · exact ⟨0, 2, b0, b2, by decide, h0, h2⟩
        · exact ⟨0, 3, b0, b3, by decide, h0, h3⟩
      · rcases h_not_three_inr 0 2 3 (by decide) (by decide) (by decide) with
            ⟨b0, h0⟩ | ⟨b2, h2⟩ | ⟨b3, h3⟩
        · exact ⟨1, 0, b1, b0, by decide, h1, h0⟩
        · exact ⟨1, 2, b1, b2, by decide, h1, h2⟩
        · exact ⟨1, 3, b1, b3, by decide, h1, h3⟩
      · rcases h_not_three_inr 0 1 3 (by decide) (by decide) (by decide) with
            ⟨b0, h0⟩ | ⟨b1, h1⟩ | ⟨b3, h3⟩
        · exact ⟨2, 0, b2, b0, by decide, h2, h0⟩
        · exact ⟨2, 1, b2, b1, by decide, h2, h1⟩
        · exact ⟨2, 3, b2, b3, by decide, h2, h3⟩
    obtain ⟨i, j, bi, bj, hij, hbi, hbj⟩ := h_two_inl
    obtain ⟨ei⟩ := exists_leftChainEntry H hcard hnotdeg hbi (hchain i)
    obtain ⟨ej⟩ := exists_leftChainEntry H hcard hnotdeg hbj (hchain j)
    have hmi_pos := ei.hm_pos
    have hmi_lt := ei.hm_lt
    have hmj_pos := ej.hm_pos
    have hmj_lt := ej.hm_lt
    have hci_ne : ei.c ≠ a := fun hca ↦ ei.hne_h ⟨ei.m - 1, by omega⟩
      (Subtype.ext (ei.hc_eq.trans ((congrArg Sum.inl hca).trans ha.symm)))
    have hcj_ne : ej.c ≠ a := fun hca ↦ ej.hne_h ⟨ej.m - 1, by omega⟩
      (Subtype.ext (ej.hc_eq.trans ((congrArg Sum.inl hca).trans ha.symm)))
    exact no_two_distinct_left_nbrs_with_same_entry H (fun e ↦ hij (hinj e)) (hadj i) (hadj j)
      ei ej (by
        rcases ha_mem with rfl | rfl <;>
          rcases ei.hc_u with h1 | h1 <;> rcases ej.hc_u with h2 | h2 <;>
          first
          | exact h1.trans h2.symm
          | exact absurd h1 hci_ne
          | exact absurd h2 hcj_ne)
  · push Not at ha_mem
    have hall_inl : ∀ i : Fin 4, ∃ b : H.V, (v i).1 = .inl b := by
      intro i
      have hadji : (attachTwoCycles H a₁ a₂ N).Adj (.inl a) (v i).1 :=
        ha ▸ (induce_adj _ _ _ _).mp (hadj i)
      cases hvi : (v i).1 with
      | inl b => exact ⟨b, rfl⟩
      | inr y =>
        rw [hvi] at hadji
        cases y with
        | inl k => exact absurd hadji.1 ha_mem.1
        | inr j => exact absurd hadji.1 ha_mem.2
    choose b hb using hall_inl
    obtain ⟨e0⟩ := exists_leftChainEntry H hcard hnotdeg (hb 0) (hchain 0)
    obtain ⟨e1⟩ := exists_leftChainEntry H hcard hnotdeg (hb 1) (hchain 1)
    obtain ⟨e2⟩ := exists_leftChainEntry H hcard hnotdeg (hb 2) (hchain 2)
    rcases e0.hc_u with h0 | h0 <;> rcases e1.hc_u with h1 | h1 <;> rcases e2.hc_u with h2 | h2
    · exact no_two_distinct_left_nbrs_with_same_entry H (fun e ↦ by cases hinj e)
        (hadj 0) (hadj 1) e0 e1 (h0.trans h1.symm)
    · exact no_two_distinct_left_nbrs_with_same_entry H (fun e ↦ by cases hinj e)
        (hadj 0) (hadj 1) e0 e1 (h0.trans h1.symm)
    · exact no_two_distinct_left_nbrs_with_same_entry H (fun e ↦ by cases hinj e)
        (hadj 0) (hadj 2) e0 e2 (h0.trans h2.symm)
    · exact no_two_distinct_left_nbrs_with_same_entry H (fun e ↦ by cases hinj e)
        (hadj 1) (hadj 2) e1 e2 (h1.trans h2.symm)
    · exact no_two_distinct_left_nbrs_with_same_entry H (fun e ↦ by cases hinj e)
        (hadj 1) (hadj 2) e1 e2 (h1.trans h2.symm)
    · exact no_two_distinct_left_nbrs_with_same_entry H (fun e ↦ by cases hinj e)
        (hadj 0) (hadj 2) e0 e2 (h0.trans h2.symm)
    · exact no_two_distinct_left_nbrs_with_same_entry H (fun e ↦ by cases hinj e)
        (hadj 0) (hadj 1) e0 e1 (h0.trans h1.symm)
    · exact no_two_distinct_left_nbrs_with_same_entry H (fun e ↦ by cases hinj e)
        (hadj 0) (hadj 1) e0 e1 (h0.trans h1.symm)

/-- When `H.Adj u u` and `Fintype.card H.V + 2 ≤ N`, no induced subgraph of
`attachTwoCycles H u u N` satisfies `HasLooplessLongCycleHub4`. -/
theorem not_hasLooplessLongCycleHub4_attachTwoCycles_self_looped (H : FinSymGraph) {u : H.V}
    (hloop : H.Adj u u) {N : ℕ} (hN : 4 ≤ N) (hcard : Fintype.card H.V + 2 ≤ N)
    (S : Set (attachTwoCycles H u u N).V) [Fintype S] :
    ¬ HasLooplessLongCycleHub4 ((attachTwoCycles H u u N).induce S) N := by
  rintro ⟨h, v, hnloop, hinj, hadj, hchain⟩
  have hnotdeg : ¬ IsDeg2Loopless ((attachTwoCycles H u u N).induce S) h :=
    not_isDeg2Loopless_of_three_nbrs (fun e ↦ by cases hinj e) (fun e ↦ by cases hinj e)
      (fun e ↦ by cases hinj e) (hadj 0) (hadj 1) (hadj 2)
  obtain ⟨a, ha⟩ := not_isDeg2Loopless_inr_induce H u u hN
    (fun e ↦ by cases hinj e) (fun e ↦ by cases hinj e) (fun e ↦ by cases hinj e)
    (hadj 0) (hadj 1) (hadj 2)
  have hau_ne : a ≠ u := by
    rintro rfl
    apply hnloop
    exact (induce_adj _ _ _ _).mpr (by rw [ha]; exact hloop)
  have hv0_inl : ∃ b : H.V, (v 0).1 = .inl b := by
    have hadj0 : (attachTwoCycles H u u N).Adj (.inl a) (v 0).1 :=
      ha ▸ (induce_adj _ _ _ _).mp (hadj 0)
    cases hv0 : (v 0).1 with
    | inl b => exact ⟨b, rfl⟩
    | inr y =>
      rw [hv0] at hadj0
      cases y with
      | inl k => exact absurd hadj0.1 hau_ne
      | inr j => exact absurd hadj0.1 hau_ne
  obtain ⟨b, hb⟩ := hv0_inl
  obtain ⟨e0⟩ := exists_leftChainEntry H hcard hnotdeg hb (hchain 0)
  have hcu : e0.c = u := by
    rcases e0.hc_u with hcu | hcu <;> exact hcu
  have hm0_pos := e0.hm_pos
  have hm0_lt := e0.hm_lt
  have hdeg_u := e0.hdeg ⟨e0.m - 1, by omega⟩
  apply hdeg_u.1
  rw [induce_adj, e0.hc_eq, hcu]
  exact hloop

end FinSymGraph

end Papers.arxiv_2301_13587
