module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Fang and Xiying Yuan,
   "Turán problems for linear forests and cliques", arXiv:2304.11645v2,
   https://arxiv.org/abs/2304.11645v2. Original paper copyright (c) 2023 Tao Fang and Xiying Yuan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.NearOptimal
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Max

/-!
# Core Definitions and Preliminaries for `arXiv:2304.11645v2`

This module formalizes the foundational definitions from Sections 1 and 2 of Tao Fang and Xiying
Yuan, *"Turán problems for linear forests and cliques"* (`arXiv:2304.11645v2`), on canonical
`Mathlib` and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.IsLinearForest`,
`SimpleGraph.CliqueFree`, `SimpleGraph.turanGraph`, `SimpleGraph.turanNumber`,
`SimpleGraph.kelmans`, `SimpleGraph.rotateEdges`).

## Main declarations

- `Papers.arxiv_2304_11645.LinearForestFree`: $\mathcal{L}_{n,s}$-freeness (`main.tex:81, 87`).
- `Papers.arxiv_2304_11645.CliqueLinearForestFree`: $\{K_{r+1}, \mathcal{L}_{n,s}\}$-freeness.
- `Papers.arxiv_2304_11645.exCliqueLinearForest`: the Turán number
  $\mathrm{ex}(n, \{K_{r+1}, \mathcal{L}_{n,s}\})$ (`main.tex:82-85`).
- `Papers.arxiv_2304_11645.strongShift`: the strong-shifting operation $S'_{ij}(G)$
  (`main.tex:156-165`), realized via `SimpleGraph.rotateEdges`.
- `Papers.arxiv_2304_11645.IsKStable`, `Papers.arxiv_2304_11645.IsKClosed`,
  `Papers.arxiv_2304_11645.kClosure`: $k$-stability and $k$-closure $\mathrm{cl}_k(G)$
  (`main.tex:186`).
- `Papers.arxiv_2304_11645.lemma_turan`: Turán's theorem (Lemma 2.3, `main.tex:180-182`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2304_11645

section LinearForestHelpers

variable {V : Type*}

/-- Any spanning subgraph of a linear forest is again a linear forest. -/
theorem isLinearForest_of_le {H L : SimpleGraph V} (hHL : H ≤ L) (hL : L.IsLinearForest) :
    H.IsLinearForest := by
  rw [SimpleGraph.isLinearForest_def] at hL ⊢
  refine ⟨fun u p hp ↦ hL.1 (p.map (SimpleGraph.Hom.ofLE hHL)) ?_, fun v ↦ ?_⟩
  · exact hp.map (fun _ _ h ↦ h)
  · have hsub : H.neighborSet v ⊆ L.neighborSet v := SimpleGraph.neighborSet_mono hHL v
    exact ⟨(hL.2 v).1.subset hsub, (Set.ncard_le_ncard hsub (hL.2 v).1).trans (hL.2 v).2⟩

/-- Deleting edges from a linear forest yields a linear forest. -/
theorem isLinearForest_deleteEdges {L : SimpleGraph V} (hL : L.IsLinearForest) (s : Set (Sym2 V)) :
    (L.deleteEdges s).IsLinearForest :=
  isLinearForest_of_le (SimpleGraph.deleteEdges_le s) hL

/-- Deleting a single edge from a finite linear forest decreases the edge count by `1`. -/
theorem card_edgeFinset_deleteEdges_singleton [Fintype V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {e : Sym2 V} (he : e ∈ L.edgeFinset)
    [DecidableRel (L.deleteEdges {e}).Adj] :
    (L.deleteEdges {e}).edgeFinset.card = L.edgeFinset.card - 1 := by
  classical
  have h : (L.deleteEdges {e}).edgeFinset = L.edgeFinset.erase e := by
    ext x
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
  rw [h, Finset.card_erase_of_mem he]

/-- A finite linear forest with at least `s` edges contains a spanning linear forest with
exact edge count `s`. -/
theorem exists_le_isLinearForest_card_eq [Fintype V] {L : SimpleGraph V} [DecidableRel L.Adj]
    (hL : L.IsLinearForest) {s : ℕ} (hs : s ≤ L.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ L ∧ H.IsLinearForest ∧ Nat.card H.edgeSet = s := by
  classical
  induction hdiff : L.edgeFinset.card - s generalizing L with
  | zero =>
    have hcard : L.edgeFinset.card = s := by omega
    refine ⟨L, le_rfl, hL, ?_⟩
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard]
  | succ d ih =>
    have hpos : 0 < L.edgeFinset.card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    let L' := L.deleteEdges {e}
    have hL'_le : L' ≤ L := SimpleGraph.deleteEdges_le {e}
    have hL'_lf : L'.IsLinearForest := isLinearForest_of_le hL'_le hL
    have hL'_card : L'.edgeFinset.card = L.edgeFinset.card - 1 :=
      card_edgeFinset_deleteEdges_singleton L he
    have hs' : s ≤ L'.edgeFinset.card := by omega
    have hd' : L'.edgeFinset.card - s = d := by omega
    obtain ⟨H, hHL', hHlf, hHcard⟩ := ih hL'_lf hs' hd'
    exact ⟨H, hHL'.trans hL'_le, hHlf, hHcard⟩

/-- On a finite vertex type, a graph is a linear forest iff it is acyclic and every vertex has
`SimpleGraph.degree` at most `2`. -/
theorem isLinearForest_iff_isAcyclic_and_degree_le_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsLinearForest ↔ G.IsAcyclic ∧ ∀ v : V, G.degree v ≤ 2 := by
  rw [SimpleGraph.isLinearForest_iff_of_finite]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hcard : (G.neighborSet v).ncard = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
  rw [hcard]

end LinearForestHelpers

section FamilyFreeDefs

variable {V W : Type*}

/-- A graph `G` is **$\mathcal{L}_{n,s}$-free** (`main.tex:81, 87`) if it contains no copy of any
`n`-vertex linear forest having exactly `s` edges. -/
def LinearForestFree (n s : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ L : SimpleGraph (Fin n), L.IsLinearForest → Nat.card L.edgeSet = s → L.Free G

/-- Definitional unfolding of `LinearForestFree`. -/
theorem linearForestFree_def (n s : ℕ) (G : SimpleGraph V) :
    LinearForestFree n s G ↔
      ∀ L : SimpleGraph (Fin n), L.IsLinearForest → Nat.card L.edgeSet = s → L.Free G := by
  rfl

/-- `LinearForestFree` is downward closed under spanning subgraphs. -/
theorem LinearForestFree.mono {n s : ℕ} {G₁ G₂ : SimpleGraph V}
    (h : LinearForestFree n s G₂) (hle : G₁ ≤ G₂) : LinearForestFree n s G₁ :=
  fun L hL hcard hcopy ↦
    h L hL hcard (hcopy.trans ((SimpleGraph.Hom.ofLE hle).toCopy (fun _ _ h ↦ h)).isContained)

/-- Graph isomorphisms preserve `LinearForestFree`. -/
theorem linearForestFree_congr {n s : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : LinearForestFree n s G ↔ LinearForestFree n s H := by
  refine ⟨fun h L hL hcard hc ↦ h L hL hcard (hc.trans e.symm.toCopy.isContained),
    fun h L hL hcard hc ↦ h L hL hcard (hc.trans e.toCopy.isContained)⟩

/-- On an `n`-vertex finite graph `G`, `LinearForestFree n s G` holds iff every spanning linear
forest `H ≤ G` has strictly fewer than `s` edges. -/
theorem linearForestFree_iff_forall_le_edgeFinset_lt [Fintype V] {n s : ℕ}
    (hn : Fintype.card V = n) (G : SimpleGraph V) :
    LinearForestFree n s G ↔
      ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        H ≤ G → H.IsLinearForest → H.edgeFinset.card < s := by
  classical
  constructor
  · intro hfree H _ hHG hHlf
    by_contra hge
    push Not at hge
    obtain ⟨H', hH'H, hH'lf, hH'card⟩ := exists_le_isLinearForest_card_eq hHlf hge
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
    let L : SimpleGraph (Fin n) := H'.comap e
    have hIso : L ≃g H' := SimpleGraph.Iso.comap e H'
    have hLlf : L.IsLinearForest := hIso.isLinearForest_iff.mpr hH'lf
    have hLcard : Nat.card L.edgeSet = s := by
      have hEdgeEquiv : L.edgeSet ≃ H'.edgeSet := hIso.mapEdgeSet
      rw [Nat.card_congr hEdgeEquiv, hH'card]
    have hCopy : L ⊑ G :=
      (hIso.toCopy.isContained).trans
        (((SimpleGraph.Hom.ofLE (hH'H.trans hHG)).toCopy (fun _ _ h ↦ h)).isContained)
    exact hfree L hLlf hLcard hCopy
  · intro hlt L hLlf hLcard ⟨f⟩
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [Fintype.card_fin, hn]⟩
    let e : Fin n ≃ V := Equiv.ofBijective f hbij
    let H : SimpleGraph V := L.map e.toEmbedding
    have hIso : L ≃g H :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp only [H, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, a', b', hab', ha', hb'⟩
            rw [e.injective ha', e.injective hb'] at hab'
            exact hab'
          · intro hab
            exact ⟨fun heq ↦ L.ne_of_adj hab (e.injective heq), a, b, hab, rfl, rfl⟩ }
    have hHG : H ≤ G := by
      intro x y hxy
      obtain ⟨hne, a, b, hab, rfl, rfl⟩ := hxy
      exact f.toHom.map_rel hab
    have hHlf : H.IsLinearForest := hIso.isLinearForest_iff.mp hLlf
    have hHcard : H.edgeFinset.card = s := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, SimpleGraph.coe_edgeFinset]
      rw [← Nat.card_congr hIso.mapEdgeSet, hLcard]
    have hltH := hlt H hHG hHlf
    omega

/-- Convenient form of `linearForestFree_iff_forall_le_edgeFinset_lt` when `V = Fin n`. -/
theorem linearForestFree_fin_iff {n s : ℕ} (G : SimpleGraph (Fin n)) :
    LinearForestFree n s G ↔
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H ≤ G → H.IsLinearForest → H.edgeFinset.card < s :=
  linearForestFree_iff_forall_le_edgeFinset_lt (Fintype.card_fin n) G

/-- A graph `G` is **$\{K_{r+1}, \mathcal{L}_{n,s}\}$-free** if it is both `(r + 1)`-clique-free
and $\mathcal{L}_{n,s}$-free (`main.tex:81, 127`). -/
def CliqueLinearForestFree (n r s : ℕ) (G : SimpleGraph V) : Prop :=
  G.CliqueFree (r + 1) ∧ LinearForestFree n s G

/-- Definitional unfolding of `CliqueLinearForestFree`. -/
@[simp] theorem cliqueLinearForestFree_iff (n r s : ℕ) (G : SimpleGraph V) :
    CliqueLinearForestFree n r s G ↔ G.CliqueFree (r + 1) ∧ LinearForestFree n s G := by
  rfl

/-- `CliqueLinearForestFree` is downward closed under spanning subgraphs. -/
theorem CliqueLinearForestFree.mono {n r s : ℕ} {G₁ G₂ : SimpleGraph V}
    (h : CliqueLinearForestFree n r s G₂) (hle : G₁ ≤ G₂) : CliqueLinearForestFree n r s G₁ :=
  ⟨fun t ht ↦ h.1 t ⟨ht.1.mono hle, ht.2⟩, h.2.mono hle⟩

/-- Graph isomorphisms preserve `CliqueLinearForestFree`. -/
theorem cliqueLinearForestFree_congr {n r s : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : CliqueLinearForestFree n r s G ↔ CliqueLinearForestFree n r s H := by
  simp only [cliqueLinearForestFree_iff]
  refine and_congr ?_ (linearForestFree_congr e)
  constructor
  · intro hG t ht
    refine hG (t.map e.symm.toEquiv.toEmbedding) ⟨?_, by simp [ht.2]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact e.symm.map_rel_iff.mpr (ht.1 hx' hy' (fun heq ↦ hxy (by rw [heq])))
  · intro hH t ht
    refine hH (t.map e.toEquiv.toEmbedding) ⟨?_, by simp [ht.2]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact e.map_rel_iff.mpr (ht.1 hx' hy' (fun heq ↦ hxy (by rw [heq])))

/-- The Turán number $\mathrm{ex}(n, \{K_{r+1}, \mathcal{L}_{n,s}\})$ (`main.tex:82-85, 127`):
the maximum number of edges in an `n`-vertex $\{K_{r+1}, \mathcal{L}_{n,s}\}$-free simple graph. -/
noncomputable def exCliqueLinearForest (n r s : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), CliqueLinearForestFree n r s G ∧ Nat.card G.edgeSet = m}

/-- Definitional unfolding of `exCliqueLinearForest`. -/
theorem exCliqueLinearForest_def (n r s : ℕ) :
    exCliqueLinearForest n r s =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n),
        CliqueLinearForestFree n r s G ∧ Nat.card G.edgeSet = m} := by
  rfl

private lemma bddAbove_edgeCard_set (n r s : ℕ) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n),
      CliqueLinearForestFree n r s G ∧ Nat.card G.edgeSet = m} := by
  classical
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro m ⟨G, _, rfl⟩
  rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact Finset.card_le_univ _

/-- Every $\{K_{r+1}, \mathcal{L}_{n,s}\}$-free graph on `Fin n` has at most
`exCliqueLinearForest n r s` edges. -/
theorem card_edgeFinset_le_exCliqueLinearForest {n r s : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : CliqueLinearForestFree n r s G) :
    G.edgeFinset.card ≤ exCliqueLinearForest n r s := by
  rw [exCliqueLinearForest_def]
  refine le_csSup (bddAbove_edgeCard_set n r s) ⟨G, hG, ?_⟩
  rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Upper-bound characterization of `exCliqueLinearForest n r s`. -/
theorem exCliqueLinearForest_le_iff {n r s m : ℕ} :
    exCliqueLinearForest n r s ≤ m ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        CliqueLinearForestFree n r s G → G.edgeFinset.card ≤ m := by
  classical
  constructor
  · intro hle G _ hG
    exact (card_edgeFinset_le_exCliqueLinearForest hG).trans hle
  · intro h
    rw [exCliqueLinearForest_def]
    refine csSup_le' ?_
    rintro k ⟨G, hG, rfl⟩
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact h G hG

/-- Strict lower-bound characterization of `exCliqueLinearForest n r s`. -/
theorem lt_exCliqueLinearForest_of_exists {n r s m : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : CliqueLinearForestFree n r s G) (hlt : m < G.edgeFinset.card) :
    m < exCliqueLinearForest n r s :=
  lt_of_lt_of_le hlt (card_edgeFinset_le_exCliqueLinearForest hG)

/-- Whenever `1 ≤ r` and `0 < s` (so the empty graph `⊥` is admissible), there exists an extremal
$\{K_{r+1}, \mathcal{L}_{n,s}\}$-free graph on `Fin n` achieving `exCliqueLinearForest n r s`. -/
theorem exists_extremal_cliqueLinearForestFree {n r s : ℕ} (hr : 1 ≤ r) (hs : 0 < s) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      CliqueLinearForestFree n r s G ∧ G.edgeFinset.card = exCliqueLinearForest n r s := by
  classical
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin n),
      CliqueLinearForestFree n r s G ∧ Nat.card G.edgeSet = m}.Nonempty := by
    refine ⟨0, ⊥, ⟨SimpleGraph.cliqueFree_bot (by omega), ?_⟩, ?_⟩
    · rw [linearForestFree_fin_iff]
      intro H _ hH _
      have hbot : H = ⊥ := le_bot_iff.mp hH
      have hempty : H.edgeFinset = ∅ := by
        ext e
        simp [SimpleGraph.mem_edgeFinset, hbot]
      rw [hempty, Finset.card_empty]
      exact hs
    · simp
  have hmem := Nat.sSup_mem hne (bddAbove_edgeCard_set n r s)
  obtain ⟨G, hG, hcard⟩ := hmem
  refine ⟨G, Classical.decRel _, hG, ?_⟩
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, SimpleGraph.coe_edgeFinset, hcard]
  rfl

end FamilyFreeDefs

section StrongShiftAndClosure

variable {V α : Type*}

/-- The **strong-shifting operation** $S'_{ij}(G)$ (`main.tex:156-165`) relative to a vertex
coloring `c : V → α`: an edge `{j, k}` is shifted to `{i, k}` iff `{i, k} ∉ E(G)` and `c k ≠ c i`.
Defined directly via `SimpleGraph.rotateEdges`. -/
def strongShift (G : SimpleGraph V) (c : V → α) (i j : V) : SimpleGraph V :=
  G.rotateEdges i j {k : V | c k ≠ c i}

/-- Definitional unfolding of `strongShift`. -/
theorem strongShift_def (G : SimpleGraph V) (c : V → α) (i j : V) :
    strongShift G c i j = G.rotateEdges i j {k : V | c k ≠ c i} := by
  rfl

/-- Adjacency characterization of `strongShift`. -/
theorem strongShift_adj (G : SimpleGraph V) (c : V → α) (i j x y : V) :
    (strongShift G c i j).Adj x y ↔
      (G.Adj x y ∧ ¬ ((x = j ∧ c y ≠ c i ∧ G.Adj j y ∧ y ≠ i ∧ ¬ G.Adj i y) ∨
        (y = j ∧ c x ≠ c i ∧ G.Adj j x ∧ x ≠ i ∧ ¬ G.Adj i x))) ∨
      (x = i ∧ c y ≠ c i ∧ G.Adj j y ∧ y ≠ i ∧ ¬ G.Adj i y) ∨
      (y = i ∧ c x ≠ c i ∧ G.Adj j x ∧ x ≠ i ∧ ¬ G.Adj i x) :=
  SimpleGraph.rotateEdges_adj G i j {k : V | c k ≠ c i} x y

/-- Shifting preserves the number of edges (`main.tex:148`): $e(S_{ij}(G)) = e(G)$. -/
theorem card_edgeFinset_kelmans [Fintype V] (G : SimpleGraph V) (i j : V)
    [DecidableRel G.Adj] [DecidableRel (G.kelmans i j).Adj] :
    (G.kelmans i j).edgeFinset.card = G.edgeFinset.card :=
  SimpleGraph.kelmans_card_edgeFinset G i j

/-- Strong-shifting preserves the number of edges (`main.tex:165`): $e(S'_{ij}(G)) = e(G)$. -/
theorem card_edgeFinset_strongShift [Fintype V] (G : SimpleGraph V) (c : V → α) (i j : V)
    [DecidableRel G.Adj] [DecidableRel (strongShift G c i j).Adj] :
    (strongShift G c i j).edgeFinset.card = G.edgeFinset.card := by
  classical
  have h1 : (strongShift G c i j).edgeFinset =
      (G.rotateEdges i j {k : V | c k ≠ c i}).edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset, strongShift_def]
  rw [h1]
  exact SimpleGraph.rotateEdges_card_edgeFinset G i j {k : V | c k ≠ c i}

/-- A graph property `P` on `SimpleGraph V` is **$k$-stable** (`main.tex:186`) if whenever
`G ⊔ fromEdgeSet {s(u, v)}` satisfies `P` and `d_G(u) + d_G(v) ≥ k`, then `G` satisfies `P`. -/
def IsKStable (k : ℕ) (P : SimpleGraph V → Prop) : Prop :=
  ∀ (G : SimpleGraph V) (u v : V),
    u ≠ v → k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard →
      P (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) → P G

/-- Definitional unfolding of `IsKStable`. -/
theorem isKStable_def (k : ℕ) (P : SimpleGraph V → Prop) :
    IsKStable k P ↔
      ∀ (G : SimpleGraph V) (u v : V),
        u ≠ v → k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard →
          P (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) → P G := by
  rfl

/-- A graph `G` is **$k$-closed** (`main.tex:186`) if every pair of distinct non-adjacent vertices
has degree sum strictly less than `k`. -/
def IsKClosed (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard → G.Adj u v

/-- Definitional unfolding of `IsKClosed`. -/
theorem isKClosed_def (k : ℕ) (G : SimpleGraph V) :
    IsKClosed k G ↔
      ∀ ⦃u v : V⦄, u ≠ v → k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard → G.Adj u v := by
  rfl

private theorem isKClosed_sInf [Finite V] (k : ℕ) {S : Set (SimpleGraph V)}
    (hS : ∀ H ∈ S, IsKClosed k H) : IsKClosed k (sInf S) := fun u v huv hdeg ↦
  SimpleGraph.sInf_adj.mpr ⟨fun H hHS ↦ hS H hHS huv (hdeg.trans (Nat.add_le_add
    (Set.ncard_le_ncard (SimpleGraph.neighborSet_mono (sInf_le hHS) u))
    (Set.ncard_le_ncard (SimpleGraph.neighborSet_mono (sInf_le hHS) v)))), huv⟩

/-- The **$k$-closure** $\mathrm{cl}_k(G)$ (`main.tex:186`): the smallest $k$-closed spanning
supergraph of `G`. -/
noncomputable def kClosure [Finite V] (k : ℕ) : ClosureOperator (SimpleGraph V) :=
  ClosureOperator.ofCompletePred (IsKClosed k) fun _ hS ↦ isKClosed_sInf k hS

/-- `kClosure k G` is `k`-closed. -/
@[simp] theorem isKClosed_kClosure [Finite V] (k : ℕ) (G : SimpleGraph V) :
    IsKClosed k (kClosure k G) :=
  (kClosure k).isClosed_closure G

/-- Every graph is a spanning subgraph of its `k`-closure. -/
theorem le_kClosure [Finite V] (k : ℕ) (G : SimpleGraph V) : G ≤ kClosure k G :=
  (kClosure k).le_closure G

/-- If `P` is a `k`-stable property and `kClosure k G` satisfies `P`, then `G` satisfies `P`
(`main.tex:186`). -/
theorem IsKStable.of_kClosure [Finite V] {k : ℕ} {P : SimpleGraph V → Prop}
    (hP : IsKStable k P) (G : SimpleGraph V) (hcl : P (kClosure k G)) : P G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ m (H : SimpleGraph V),
      Fintype.card (Sym2 V) - Nat.card H.edgeSet = m → P (kClosure k H) → P H from
    this (Fintype.card (Sym2 V) - Nat.card G.edgeSet) G rfl hcl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H hm hclH
    by_cases hHclosed : IsKClosed k H
    · have heq : kClosure k H = H :=
        le_antisymm ((kClosure k).closure_min le_rfl hHclosed) ((kClosure k).le_closure H)
      rwa [heq] at hclH
    · unfold IsKClosed at hHclosed
      push Not at hHclosed
      obtain ⟨u, v, huv, hdeg, hnadj⟩ := hHclosed
      let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hHH' : H ≤ H' := le_sup_left
      have hH'le : H' ≤ kClosure k H := by
        refine sup_le ((kClosure k).le_closure H) ?_
        intro x y hxy
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        obtain ⟨hmem, _⟩ := hxy
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        have hdeg' : k ≤ ((kClosure k H).neighborSet u).ncard +
            ((kClosure k H).neighborSet v).ncard :=
          hdeg.trans (Nat.add_le_add
            (Set.ncard_le_ncard (SimpleGraph.neighborSet_mono (le_kClosure k H) u))
            (Set.ncard_le_ncard (SimpleGraph.neighborSet_mono (le_kClosure k H) v)))
        have hadj_uv : (kClosure k H).Adj u v := (isKClosed_kClosure k H) huv hdeg'
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj_uv
        · exact hadj_uv.symm
      have hcl_eq : kClosure k H' = kClosure k H :=
        le_antisymm ((kClosure k).closure_min hH'le (isKClosed_kClosure k H))
          ((kClosure k).monotone hHH')
      have hcardH : Nat.card H.edgeSet = H.edgeFinset.card := by
        rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have hcardH' : Nat.card H'.edgeSet = H'.edgeFinset.card := by
        rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have hlt_card : H.edgeFinset.card < H'.edgeFinset.card := by
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono hHH' he
        · intro hsub
          have hmem : s(u, v) ∈ H'.edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset]
            exact Or.inr ⟨Set.mem_singleton _, huv⟩
          have hmemH := hsub hmem
          rw [SimpleGraph.mem_edgeFinset] at hmemH
          exact hnadj hmemH
      have hle_univ : H'.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      have hm' : Fintype.card (Sym2 V) - Nat.card H'.edgeSet < m := by omega
      have hPH' : P H' := ih _ hm' H' rfl (hcl_eq.symm ▸ hclH)
      exact hP H u v huv hdeg hPH'

end StrongShiftAndClosure

section TuranLemma

/-- **Lemma 2.3 (Turán's Theorem, `main.tex:180-182`)**: Among `n`-vertex simple graphs with no
`(r + 1)`-clique, the Turán graph `T(n, r)` is `(r + 1)`-clique-free and maximizes the number
of edges (`turanNumber n r`). -/
theorem lemma_turan {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.CliqueFree (r + 1)) :
    G.edgeFinset.card ≤ SimpleGraph.turanNumber (Fintype.card V) r :=
  hG.card_edgeFinset_le

/-- Companion attainability of Lemma 2.3 (`main.tex:180-182`): for `0 < r`, `T(n, r)` is
`(r + 1)`-clique-free and has `turanNumber n r` edges. -/
theorem lemma_turan_attained (n r : ℕ) (hr : 0 < r) :
    (SimpleGraph.turanGraph n r).CliqueFree (r + 1) ∧
      (SimpleGraph.turanGraph n r).edgeFinset.card = SimpleGraph.turanNumber n r :=
  ⟨SimpleGraph.turanGraph_cliqueFree hr, rfl⟩

end TuranLemma

end Papers.arxiv_2304_11645
