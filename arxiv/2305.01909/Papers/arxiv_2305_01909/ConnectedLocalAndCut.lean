module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Sun, "Some Ramsey-type results",
   arXiv:2305.01909 (v1), https://arxiv.org/abs/2305.01909. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01909.ForbiddenFamilies

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Local Neighborhood Connectivity and Cut-Vertex Characterizations in Connected Graphs

Characterizations of finite graph families $\mathcal{H}$ whose connected $\mathcal{H}$-free graphs
have uniformly bounded domination number, connected domination number, cut-vertex count
($\mathrm{adh}(v) \ge 2$), or locally disconnected vertex count ($c(N(v)) \ge 2$), for Jin Sun,
*"Some Ramsey-type results"* (`arXiv:2305.01909v1`).

## Main declarations

- **Domination and connected-domination characterization**:
  `furuya_domination_family_tfae`.
- **Cut-vertex containment and bounded cut-vertex count**:
  `cutVertex_mem_of_isConnectedDominatingSet`,
  `two_le_vertexAdhesion_mem_of_isConnectedDominatingSet`,
  `bounded_connected_vertexAdhesion_ge_two_iff`,
  `bounded_connected_vertexAdhesion_ge_two_iff_multi`.
- **Bounded locally disconnected vertex count ($c(N(v)) \ge 2$)**:
  `bounded_connected_neighborComp_ge_two_iff`.
- **Intended-domain witness and separation**:
  `cycleGraph_four_adhesion_neighborComp_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.01909v1`):
- `main.tex:203-209, 376-397`: characterization of bounded
  $\#\{v \in V(G) : c(N(v)) \ge 2\}$ on connected $\mathcal{H}$-free graphs
  (`bounded_connected_neighborComp_ge_two_iff`).
- `main.tex:211-217, 401-414`: cut-vertex containment in connected
  dominating sets (`cutVertex_mem_of_isConnectedDominatingSet`,
  `two_le_vertexAdhesion_mem_of_isConnectedDominatingSet`) and characterization of bounded
  $\#\{v \in V(G) : \mathrm{adh}(v) \ge 2\}$ (`bounded_connected_vertexAdhesion_ge_two_iff`).
- `main.tex:361-374`: Furuya's domination characterization in family
  preorder form (`furuya_domination_family_tfae`).
- `main.tex:530-532`: multi-parameter family equivalence for cut-vertex boundedness
  (`bounded_connected_vertexAdhesion_ge_two_iff_multi`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01909

open SimpleGraph

/-! ### 1. Furuya's Domination Characterization on Graph Families -/

private lemma exists_mem_isIndContained_of_dominationNumber_ge.{u} {ℋ : FinGraphFamily} {c : ℕ}
    (hc : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree ℋ G → G.dominationNumber < c)
    {W : Type} [Fintype W] {F : SimpleGraph W} (hConn : F.Connected)
    (hge : c ≤ F.dominationNumber) : ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph F).2 := by
  refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
  let G := uliftGraph.{u} F
  have e : G ≃g F := uliftGraphIso.{u} F
  have hlt := hc G (e.connected_iff.mpr hConn) ((isFamilyFree_congr e).mpr hfree)
  rw [e.dominationNumber_eq] at hlt; omega

/-- Family-preorder formulation of Furuya's characterization: on connected $\mathcal{H}$-free
finite graphs, uniform boundedness of the connected domination number $\gamma_c(G)$, uniform
boundedness of the domination number $\gamma(G)$, and
$\mathcal{H} \le \{K_n^*, K_{1,n}^*, P_n\}$ for some $n \ge 1$ are equivalent. -/
theorem furuya_domination_family_tfae.{u} (ℋ : FinGraphFamily) :
    List.TFAE
      [∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
         G.Connected → IsFamilyFree ℋ G → G.connectedDominationNumber < (c : ℕ∞),
       ∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
         G.Connected → IsFamilyFree ℋ G → G.dominationNumber < c,
       ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (connectedAdhesionTwoForbiddenFamily n)] := by
  tfae_have 1 → 2 := fun ⟨c, hc⟩ ↦ ⟨c, fun {V} _ G hConn hFree ↦
    Nat.cast_lt.mp (lt_of_le_of_lt G.coe_dominationNumber_le_connectedDominationNumber
      (hc G hConn hFree))⟩
  tfae_have 2 → 3 := by
    rintro ⟨c, hc⟩
    let n := 3 * c + 1
    refine ⟨n, by omega, ?_⟩
    rw [connectedAdhesionTwoForbiddenFamily_def, familyLe_insert_right,
      familyLe_insert_right, familyLe_singleton_right]
    exact ⟨exists_mem_isIndContained_of_dominationNumber_ge.{u} hc
        (connected_pendantCliqueGraph (by omega))
        (le_trans (by omega) (le_dominationNumber_pendantCliqueGraph n)),
      exists_mem_isIndContained_of_dominationNumber_ge.{u} hc
        (connected_pendantStarGraph n)
        (le_trans (by omega) (le_dominationNumber_pendantStarGraph n)),
      exists_mem_isIndContained_of_dominationNumber_ge.{u} hc
        (connected_pathGraph_add_one (3 * c))
        (by have := le_three_mul_dominationNumber_pathGraph n; omega)⟩
  tfae_have 3 → 1 := by
    rintro ⟨n, _, hle⟩
    obtain ⟨C, _, hC⟩ :=
      exists_connectedDominationNumber_le_of_pendantStar_pendantClique_pathGraph_free.{u} n
    refine ⟨3 * C + 1, fun {V} _ G hConn hFree ↦ ?_⟩
    have hFreeA := hle.isFamilyFree hFree
    exact lt_of_le_of_lt (hC G hConn
      (hFreeA.free_of_mem_pack (by simp [connectedAdhesionTwoForbiddenFamily_def]))
      (hFreeA.free_of_mem_pack (by simp [connectedAdhesionTwoForbiddenFamily_def]))
      (hFreeA.free_of_mem_pack (by simp [connectedAdhesionTwoForbiddenFamily_def])))
      (Nat.cast_lt.mpr (Nat.lt_succ_self (3 * C)))
  tfae_finish

/-! ### 2. Cut-Vertex Containment and Bounded Cut-Vertex Count -/

/-- In a connected graph `G`, every connected dominating set `D` contains all cut vertices of
`G`. -/
theorem cutVertex_mem_of_isConnectedDominatingSet {V : Type*} {G : SimpleGraph V}
    {D : Set V} {v : V} (hG : G.Connected) (hD : G.IsConnectedDominatingSet D)
    (hv : G.IsCutVertex v) : v ∈ D := by
  by_contra hvD
  let H := G.induce ({v}ᶜ : Set V)
  obtain ⟨x₀⟩ := hG.nonempty
  obtain ⟨d₀, hd₀D⟩ : ∃ d₀, d₀ ∈ D := by
    by_cases hx₀ : x₀ ∈ D
    · exact ⟨x₀, hx₀⟩
    · obtain ⟨d₀, hd₀D, _⟩ := hD.isDominatingSet x₀ hx₀
      exact ⟨d₀, hd₀D⟩
  have hd₀v : d₀ ∈ ({v}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr fun h ↦ hvD (h ▸ hd₀D)
  let C₀ : H.ConnectedComponent := H.connectedComponentMk ⟨d₀, hd₀v⟩
  have hD_comp : ∀ d (hd : d ∈ D),
      H.connectedComponentMk ⟨d, Set.mem_compl_singleton_iff.mpr fun h ↦ hvD (h ▸ hd)⟩ = C₀ := by
    intro d hd
    let ι : G.induce D →g H :=
      { toFun := fun x ↦ ⟨x.1, Set.mem_compl_singleton_iff.mpr fun h ↦ hvD (h ▸ x.2)⟩
        map_rel' := fun hadj ↦ hadj }
    exact ConnectedComponent.sound ((hD.connected_induce ⟨d, hd⟩ ⟨d₀, hd₀D⟩).map ι)
  have hnot_pre : ¬ H.Preconnected := fun hpre ↦ by
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
    obtain ⟨u, w, huv, hwv, _, hsep⟩ := hv
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp
      (hpre ⟨u, Set.mem_compl_singleton_iff.mpr huv⟩ ⟨w, Set.mem_compl_singleton_iff.mpr hwv⟩)
    exact (hp v (hsep p)) rfl
  have hex_comp : ∃ C : H.ConnectedComponent, C ≠ C₀ := by
    by_contra hall
    push Not at hall
    exact hnot_pre fun a b ↦ ConnectedComponent.exact ((hall _).trans (hall _).symm)
  obtain ⟨C, hC⟩ := hex_comp
  obtain ⟨⟨x, hxv⟩, rfl⟩ := C.exists_rep
  have hxD : x ∉ D := fun hx ↦ hC (hD_comp x hx)
  obtain ⟨d, hdD, hadj⟩ := hD.isDominatingSet x hxD
  have hdv : d ∈ ({v}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr fun h ↦ hvD (h ▸ hdD)
  have hadjH : H.Adj ⟨x, hxv⟩ ⟨d, hdv⟩ := hadj
  exact hC ((ConnectedComponent.sound hadjH.reachable).trans (hD_comp d hdD))

/-- Finite vertex-adhesion form of cut-vertex containment: in a finite connected graph `G`, every
connected dominating set `D` contains every vertex `v` with `2 ≤ G.vertexAdhesion v`. -/
theorem two_le_vertexAdhesion_mem_of_isConnectedDominatingSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {D : Set V} {v : V} (hG : G.Connected)
    (hD : G.IsConnectedDominatingSet D) (hv : 2 ≤ G.vertexAdhesion v) : v ∈ D :=
  cutVertex_mem_of_isConnectedDominatingSet hG hD (two_le_vertexAdhesion_iff_isCutVertex.mp hv)

private lemma le_ncard_of_embedding {V : Type*} [Finite V] {P : V → Prop} {m : ℕ}
    (f : Fin m ↪ V) (hf : ∀ i, P (f i)) : m ≤ {v : V | P v}.ncard := by
  have hsub : Set.range f ⊆ {v : V | P v} := by
    rintro _ ⟨i, rfl⟩
    exact hf i
  calc m = (Set.univ : Set (Fin m)).ncard := by simp
    _ = (Set.range f).ncard := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ f.injective]
    _ ≤ {v : V | P v}.ncard := Set.ncard_le_ncard hsub

private lemma next_fin_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ i := fun h ↦ by
  have hval : (i.1 + 1) % n = i.1 := congrArg Fin.val h
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hval; omega

private lemma isCutVertex_of_pendant_neighbor {V : Type*} {G : SimpleGraph V} {v w u : V}
    (hvw : G.Adj v w) (huniq : ∀ z, G.Adj w z → z = v)
    (huv : u ≠ v) (huw : u ≠ w) (hreach : G.Reachable w u) : G.IsCutVertex v := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨w, u, (G.ne_of_adj hvw).symm, huv, hreach, fun p ↦ ?_⟩
  cases p with
  | nil => exact absurd rfl huw.symm
  | @cons _ b _ hwb q =>
    have hbv : b = v := huniq b hwb; subst hbv
    exact List.mem_cons_of_mem w q.start_mem_support

private lemma le_ncard_vertexAdhesion_pendantCliqueGraph {n : ℕ} (hn : 2 ≤ n) :
    n ≤ {v : Fin n ⊕ Fin n | 2 ≤ (pendantCliqueGraph n).vertexAdhesion v}.ncard := by
  refine le_ncard_of_embedding Function.Embedding.inl fun i ↦
    two_le_vertexAdhesion_iff_isCutVertex.mpr ?_
  let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  refine isCutVertex_of_pendant_neighbor (u := Sum.inl j)
    ((pendantCliqueGraph_adj_inl_inr n i i).mpr rfl) (fun z hz ↦ ?_)
    (fun h ↦ next_fin_ne hn i (Sum.inl.inj h)) (by simp)
    (connected_pendantCliqueGraph (by omega) _ _)
  rcases z with k | k
  · exact congrArg Sum.inl ((pendantCliqueGraph_adj_inr_inl n i k).mp hz).symm
  · simp at hz

private lemma le_ncard_vertexAdhesion_pendantStarGraph (n : ℕ) :
    n ≤ {v : Unit ⊕ Fin n ⊕ Fin n | 2 ≤ (pendantStarGraph n).vertexAdhesion v}.ncard := by
  refine le_ncard_of_embedding (Function.Embedding.inl.trans Function.Embedding.inr) fun i ↦
    two_le_vertexAdhesion_iff_isCutVertex.mpr ?_
  refine isCutVertex_of_pendant_neighbor (u := Sum.inl ())
    ((pendantStarGraph_adj_inr_inl_inr_inr n i i).mpr rfl) (fun z hz ↦ ?_) (by simp) (by simp)
    (connected_pendantStarGraph n _ _)
  rcases z with _ | (k | k) <;>
    [simp at hz;
     exact congrArg (fun t ↦ Sum.inr (Sum.inl t))
       ((pendantStarGraph_adj_inr_inr_inr_inl n i k).mp hz).symm;
     simp at hz]

private lemma le_ncard_vertexAdhesion_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    n - 2 ≤ {v : Fin n | 2 ≤ (pathGraph n).vertexAdhesion v}.ncard := by
  let emb : Fin (n - 2) ↪ Fin n :=
    ⟨fun k ↦ ⟨k.1 + 1, by omega⟩, fun a b h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  refine le_ncard_of_embedding emb fun k ↦ ?_
  change 2 ≤ (pathGraph n).vertexAdhesion ⟨k.1 + 1, _⟩
  rw [two_le_vertexAdhesion_iff_isCutVertex, isCutVertex_iff_exists_forall_walk_mem_support]
  have hconn : (pathGraph n).Connected :=
    (show n = (n - 1) + 1 by omega) ▸ connected_pathGraph_add_one (n - 1)
  exact ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega),
    Fin.ne_of_val_ne (by dsimp; omega), hconn _ _,
    fun p ↦ Walk.mem_support_hasse_of_ge_of_le (Fin n) p
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))⟩

private lemma exists_mem_isIndContained_of_vertexAdhesion_gt.{u} {ℋ : FinGraphFamily} {c : ℕ}
    (hc : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree ℋ G → {v : V | 2 ≤ G.vertexAdhesion v}.ncard ≤ c)
    {W : Type} [Fintype W] {F : SimpleGraph W} (hConn : F.Connected)
    (hgt : c < {w : W | 2 ≤ F.vertexAdhesion w}.ncard) :
    ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph F).2 := by
  refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
  let G := uliftGraph.{u} F; have e : G ≃g F := uliftGraphIso.{u} F
  have hle := hc G (e.connected_iff.mpr hConn) ((isFamilyFree_congr e).mpr hfree)
  rw [← ncard_setOf_le_congr e.toEquiv e.vertexAdhesion_eq 2] at hle; omega

/-- A finite graph family $\mathcal{H}$ has uniformly bounded cut-vertex count
$\#\{v \in V(G) : \mathrm{adh}(v) \ge 2\} \le c$ across all connected $\mathcal{H}$-free finite
graphs `G` if and only if $\mathcal{H} \le \{K_n^*, K_{1,n}^*, P_n\}$ for some `n ≥ 1`. -/
theorem bounded_connected_vertexAdhesion_ge_two_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree ℋ G → {v : V | 2 ≤ G.vertexAdhesion v}.ncard ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (connectedAdhesionTwoForbiddenFamily n) := by
  constructor
  · rintro ⟨c, hc⟩
    let n := c + 3
    refine ⟨n, by omega, ?_⟩
    rw [connectedAdhesionTwoForbiddenFamily_def, familyLe_insert_right,
      familyLe_insert_right, familyLe_singleton_right]
    exact ⟨exists_mem_isIndContained_of_vertexAdhesion_gt.{u} hc
        (connected_pendantCliqueGraph (by omega))
        (lt_of_lt_of_le (by omega) (le_ncard_vertexAdhesion_pendantCliqueGraph (by omega))),
      exists_mem_isIndContained_of_vertexAdhesion_gt.{u} hc
        (connected_pendantStarGraph n)
        (lt_of_lt_of_le (by omega) (le_ncard_vertexAdhesion_pendantStarGraph n)),
      exists_mem_isIndContained_of_vertexAdhesion_gt.{u} hc
        (connected_pathGraph_add_one (c + 2))
        (lt_of_lt_of_le (by omega) (le_ncard_vertexAdhesion_pathGraph (by omega)))⟩
  · intro hfam
    obtain ⟨c, hc⟩ := ((furuya_domination_family_tfae.{u} ℋ).out 3 1).mp hfam
    refine ⟨c, fun {V} _ G hConn hFree ↦ ?_⟩
    obtain ⟨D, hD, _, henat⟩ := hConn.exists_isConnectedDominatingSet_card_eq
    have hle := Set.ncard_le_ncard (show {v : V | 2 ≤ G.vertexAdhesion v} ⊆ (D : Set V) from
      fun v hv ↦ two_le_vertexAdhesion_mem_of_isConnectedDominatingSet hConn hD hv)
    rw [Set.ncard_coe_finset] at hle
    have hlt : (D.card : ℕ∞) < (c : ℕ∞) := henat ▸ hc G hConn hFree
    exact hle.trans (Nat.cast_lt.mp hlt).le

/-- Multi-parameter family characterization of bounded cut-vertex count on connected
$\mathcal{H}$-free graphs: allowing distinct positive parameters `n₁, n₂, n₃ ≥ 1` for
$K_{1,n_1}^*$, $K_{n_2}^*$, and $P_{n_3}$ is equivalent to the single-parameter condition. -/
theorem bounded_connected_vertexAdhesion_ge_two_iff_multi.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree ℋ G → {v : V | 2 ≤ G.vertexAdhesion v}.ncard ≤ c) ↔
      ∃ n₁ n₂ n₃ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 1 ≤ n₃ ∧
        FamilyLe ℋ {packFinGraph (pendantStarGraph n₁),
          packFinGraph (pendantCliqueGraph n₂), packFinGraph (pathGraph n₃)} := by
  rw [bounded_connected_vertexAdhesion_ge_two_iff]
  constructor
  · rintro ⟨n, hn, hle⟩
    rw [connectedAdhesionTwoForbiddenFamily_def, familyLe_insert_right,
      familyLe_insert_right, familyLe_singleton_right] at hle
    refine ⟨n, n, n, hn, hn, hn, ?_⟩
    rw [familyLe_insert_right, familyLe_insert_right, familyLe_singleton_right]
    exact ⟨hle.2.1, hle.1, hle.2.2⟩
  · rintro ⟨n₁, n₂, n₃, hn₁, _, _, hle⟩
    let n := max n₁ (max n₂ n₃)
    refine ⟨n, le_trans hn₁ (le_max_left _ _), hle.trans ?_⟩
    rw [connectedAdhesionTwoForbiddenFamily_def, familyLe_insert_right,
      familyLe_insert_right, familyLe_singleton_right]
    exact ⟨⟨packFinGraph (pendantCliqueGraph n₂), by simp,
        by simpa using pendantCliqueGraph_mono (le_trans (le_max_left _ _) (le_max_right _ _))⟩,
      ⟨packFinGraph (pendantStarGraph n₁), by simp,
        by simpa using pendantStarGraph_mono (le_max_left _ _)⟩,
      ⟨packFinGraph (pathGraph n₃), by simp, by
        simpa using isIndContained_pathGraph_mono
          (le_trans (le_max_right _ _) (le_max_right _ _))⟩⟩

/-! ### 3. Bounded Locally Disconnected Vertex Count ($c(N(v)) \ge 2$) -/

private lemma two_le_neighborComponentCount_of_isolated_neighbor {V : Type*} [Finite V]
    {G : SimpleGraph V} {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b)
    (hiso : ∀ z, G.Adj v z → ¬ G.Adj a z) : 2 ≤ G.neighborComponentCount v := by
  let H := G.induce (G.neighborSet v)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hne : H.connectedComponentMk ⟨a, ha⟩ ≠ H.connectedComponentMk ⟨b, hb⟩ := fun heq ↦ by
    obtain ⟨p⟩ := ConnectedComponent.exact heq
    cases p with
    | nil => exact hab rfl
    | @cons _ z _ hadj _ => exact hiso z.1 z.2 hadj
  rw [neighborComponentCount_def, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩

private lemma connected_completeBipartiteGraph_fin_two {n : ℕ} (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).Connected := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hreach : ∀ x : Fin 2 ⊕ Fin n,
      (completeBipartiteGraph (Fin 2) (Fin n)).Reachable (Sum.inl 0) x := by
    rintro (a | b)
    · exact (Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin n)).Adj
          (Sum.inl 0) (Sum.inr j₀))).trans
        (Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin n)).Adj
          (Sum.inr j₀) (Sum.inl a)))
    · exact Adj.reachable (by simp)
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl 0⟩ }

private lemma connected_ckGraph {n : ℕ} (hn : 1 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))).Connected := by
  let i₀ : Fin n := ⟨0, hn⟩
  let G := (⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))
  have hreach : ∀ p : Fin n × Fin 2, G.Reachable (i₀, 0) p := by
    rintro ⟨i, b⟩
    have h1 : G.Reachable (i₀, 0) (i, 0) := by
      by_cases hi : i₀ = i <;>
        [exact hi ▸ .rfl; exact Adj.reachable (boxProd_adj.mpr (.inl ⟨hi, rfl⟩))]
    have h2 : G.Reachable (i, 0) (i, b) := by
      by_cases hb : (0 : Fin 2) = b <;>
        [exact hb ▸ .rfl; exact Adj.reachable (boxProd_adj.mpr (.inr ⟨hb, rfl⟩))]
    exact h1.trans h2
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨(i₀, 0)⟩ }

private lemma le_ncard_neighborComp_pendantCliqueGraph {n : ℕ} (hn : 2 ≤ n) :
    n ≤ {v : Fin n ⊕ Fin n | 2 ≤ (pendantCliqueGraph n).neighborComponentCount v}.ncard :=
  le_ncard_of_embedding Function.Embedding.inl fun i ↦ by
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    refine two_le_neighborComponentCount_of_isolated_neighbor (a := Sum.inr i) (b := Sum.inl j)
      ((pendantCliqueGraph_adj_inl_inr n i i).mpr rfl)
      ((pendantCliqueGraph_adj_inl_inl n i j).mpr (next_fin_ne hn i).symm)
      (by simp) fun z hz hadj ↦ ?_
    rcases z with k | k
    · exact ((pendantCliqueGraph_adj_inl_inl n i k).mp hz)
        ((pendantCliqueGraph_adj_inr_inl n i k).mp hadj)
    · simp at hadj

private lemma le_ncard_neighborComp_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    n - 2 ≤ {v : Fin n | 2 ≤ (pathGraph n).neighborComponentCount v}.ncard := by
  let emb : Fin (n - 2) ↪ Fin n :=
    ⟨fun k ↦ ⟨k.1 + 1, by omega⟩, fun a b h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  refine le_ncard_of_embedding emb fun k ↦
    two_le_neighborComponentCount_of_isolated_neighbor
      (a := ⟨k.1, by omega⟩) (b := ⟨k.1 + 2, by omega⟩)
      (pathGraph_adj.mpr (Or.inr rfl)) (pathGraph_adj.mpr (Or.inl rfl))
      (Fin.ne_of_val_ne (by dsimp; omega)) fun z hz hadj ↦ ?_
  change (pathGraph n).Adj ⟨k.1 + 1, _⟩ z at hz
  rw [pathGraph_adj] at hz hadj; dsimp only at hz hadj; omega

private lemma le_ncard_neighborComp_pendantStarGraph (n : ℕ) :
    n ≤ {v : Unit ⊕ Fin n ⊕ Fin n |
      2 ≤ (pendantStarGraph n).neighborComponentCount v}.ncard :=
  le_ncard_of_embedding (Function.Embedding.inl.trans Function.Embedding.inr) fun i ↦
    two_le_neighborComponentCount_of_isolated_neighbor
      (a := Sum.inr (Sum.inr i)) (b := Sum.inl ())
      ((pendantStarGraph_adj_inr_inl_inr_inr n i i).mpr rfl)
      (pendantStarGraph_adj_inr_inl_inl n i ())
      (by simp) fun z hz hadj ↦ by rcases z with _ | (k | k) <;> simp at hz hadj

private lemma le_ncard_neighborComp_completeBipartite (n : ℕ) :
    n ≤ {v : Fin 2 ⊕ Fin n |
      2 ≤ (completeBipartiteGraph (Fin 2) (Fin n)).neighborComponentCount v}.ncard :=
  le_ncard_of_embedding Function.Embedding.inr fun i ↦
    two_le_neighborComponentCount_of_isolated_neighbor
      (a := Sum.inl 0) (b := Sum.inl 1) (by simp) (by simp) (by simp)
      fun z hz hadj ↦ by rcases z with a | b <;> simp at hz hadj

private lemma le_ncard_neighborComp_ckGraph {n : ℕ} (hn : 2 ≤ n) :
    n ≤ {v : Fin n × Fin 2 |
      2 ≤ ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))).neighborComponentCount
        v}.ncard :=
  le_ncard_of_embedding ⟨fun i ↦ (i, 0), fun i j h ↦ (Prod.mk.inj h).1⟩ fun i ↦ by
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    refine two_le_neighborComponentCount_of_isolated_neighbor (a := (i, 1)) (b := (j, 0))
      (boxProd_adj.mpr (Or.inr ⟨h01, rfl⟩))
      (boxProd_adj.mpr (Or.inl ⟨(next_fin_ne hn i).symm, rfl⟩))
      (by simp) fun ⟨k, t⟩ hz hadj ↦ ?_
    change ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))).Adj (i, 0) (k, t) at hz
    rw [boxProd_adj] at hz hadj; simp only [top_adj, ne_eq] at hz hadj
    rcases hz with ⟨hik, rfl⟩ | ⟨ht0, rfl⟩
    · rcases hadj with ⟨_, h10⟩ | ⟨_, rfl⟩ <;> [exact h01 h10.symm; exact hik rfl]
    · fin_cases t
      · exact ht0 rfl
      · rcases hadj with ⟨hii, _⟩ | ⟨h11, _⟩ <;> [exact hii rfl; exact h11 rfl]

private lemma le_ncard_neighborComp_splitApexGraph (n : ℕ) :
    n ≤ {v : (Fin n ⊕ Fin n) ⊕ Unit |
      2 ≤ (splitApexGraph n).neighborComponentCount v}.ncard :=
  le_ncard_of_embedding (Function.Embedding.inr.trans Function.Embedding.inl) fun i ↦
    two_le_neighborComponentCount_of_isolated_neighbor
      (a := Sum.inr ()) (b := Sum.inl (Sum.inl i))
      (splitApexGraph_adj_indep_apex n i ()) (splitApexGraph_adj_indep_clique n i i)
      (by simp) fun z hz hadj ↦ by rcases z with (k | k) | ⟨⟩ <;> simp at hz hadj

private lemma exists_mem_isIndContained_of_neighborComp_gt.{u} {ℋ : FinGraphFamily} {c : ℕ}
    (hc : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree ℋ G →
        {v : V | 2 ≤ G.neighborComponentCount v}.ncard ≤ c)
    {W : Type} [Fintype W] {F : SimpleGraph W} (hConn : F.Connected)
    (hgt : c < {w : W | 2 ≤ F.neighborComponentCount w}.ncard) :
    ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph F).2 := by
  refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
  let G := uliftGraph.{u} F; have e : G ≃g F := uliftGraphIso.{u} F
  have hle := hc G (e.connected_iff.mpr hConn) ((isFamilyFree_congr e).mpr hfree)
  rw [← ncard_setOf_le_congr e.toEquiv e.neighborComponentCount_eq 2] at hle; omega

private lemma exists_neighbor_not_reachable_in_neighborSet {V : Type*}
    {G : SimpleGraph V} {v w : V} (hw : G.Adj v w) (hncc : 2 ≤ G.neighborComponentCount v) :
    ∃ y : V, ∃ hy : G.Adj v y,
      ¬ (G.induce (G.neighborSet v)).Reachable ⟨w, hw⟩ ⟨y, hy⟩ := by
  by_contra hall; push Not at hall
  have hconn : (G.induce (G.neighborSet v)).Connected :=
    { preconnected := fun a b ↦ (hall a.1 a.2).symm.trans (hall b.1 b.2), nonempty := ⟨⟨w, hw⟩⟩ }
  rw [neighborComponentCount_def, card_connectedComponent_eq_one_iff.mpr hconn] at hncc; omega

private def pendantCliqueEmb {V : Type*} {G : SimpleGraph V} {n : ℕ} (a b : Fin n → V)
    (ha : ∀ i j : Fin n, i ≠ j → G.Adj (a i) (a j))
    (hb : ∀ i j : Fin n, i ≠ j → ¬ G.Adj (b i) (b j))
    (hab_ne : ∀ i j : Fin n, a i ≠ b j)
    (hab_adj : ∀ i j : Fin n, G.Adj (a i) (b j) ↔ i = j) :
    pendantCliqueGraph n ↪g G where
  toFun
    | .inl i => a i
    | .inr i => b i
  inj' := fun x y hxy ↦ by
    rcases x with i | i <;> rcases y with j | j <;> dsimp only at hxy
    · by_contra hij
      exact G.loopless.irrefl (a i) (hxy ▸ ha i j fun h ↦ hij (congrArg Sum.inl h))
    · exact absurd hxy (hab_ne i j)
    · exact absurd hxy.symm (hab_ne j i)
    · exact congrArg Sum.inr ((hab_adj i j).mp (hxy ▸ (hab_adj i i).mpr rfl))
  map_rel_iff' := fun {x y} ↦ by
    rcases x with i | i <;> rcases y with j | j
    · exact ⟨fun h heq ↦ G.loopless.irrefl _ (heq ▸ h), fun h ↦ ha i j h⟩
    · exact hab_adj i j
    · change G.Adj (b i) (a j) ↔ i = j
      rw [adj_comm, hab_adj j i, eq_comm]
    · simp only [pendantCliqueGraph_adj_inr_inr, iff_false]
      by_cases hij : i = j
      · subst hij; exact G.loopless.irrefl _
      · exact hb i j hij

private def ckEmb {V : Type*} {G : SimpleGraph V} {n : ℕ} (a b : Fin n → V)
    (ha : ∀ i j : Fin n, i ≠ j → G.Adj (a i) (a j))
    (hb : ∀ i j : Fin n, i ≠ j → G.Adj (b i) (b j))
    (hab_ne : ∀ i j : Fin n, a i ≠ b j)
    (hab_adj : ∀ i j : Fin n, G.Adj (a i) (b j) ↔ i = j) :
    ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))) ↪g G := by
  let φ : Fin n × Fin 2 → V := fun p ↦ if p.2 = 0 then a p.1 else b p.1
  have hφ_inj : Function.Injective φ := fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h ↦ by
    by_cases hk₁ : k₁ = 0 <;> by_cases hk₂ : k₂ = 0 <;>
      simp only [φ, hk₁, hk₂, ↓reduceIte] at h
    · by_cases hi : i₁ = i₂
      · exact Prod.ext hi (hk₁.trans hk₂.symm)
      · exact absurd (h ▸ ha i₁ i₂ hi) (G.loopless.irrefl _)
    · exact absurd h (hab_ne i₁ i₂)
    · exact absurd h.symm (hab_ne i₂ i₁)
    · have hk : k₁ = k₂ := Fin.ext (by omega)
      by_cases hi : i₁ = i₂
      · exact Prod.ext hi hk
      · exact absurd (h ▸ hb i₁ i₂ hi) (G.loopless.irrefl _)
  refine { toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }
  rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; change G.Adj (φ (i₁, k₁)) (φ (i₂, k₂)) ↔ _
  by_cases hk₁ : k₁ = 0 <;> by_cases hk₂ : k₂ = 0
  · have hk : k₁ = k₂ := hk₁.trans hk₂.symm; subst hk
    simp only [φ, hk₁, ↓reduceIte, boxProd_adj, top_adj, ne_eq, not_true_eq_false, and_true,
      false_and, or_false]
    exact ⟨fun h heq ↦ G.loopless.irrefl _ (heq ▸ h), fun h ↦ ha i₁ i₂ h⟩
  · subst hk₁; simp only [φ, ↓reduceIte, hk₂, boxProd_adj, top_adj, ne_eq, Ne.symm hk₂,
      not_false_eq_true, and_false, true_and, false_or]; exact hab_adj i₁ i₂
  · subst hk₂; simp only [φ, hk₁, ↓reduceIte, boxProd_adj, top_adj, ne_eq, not_false_eq_true,
      and_false, true_and, false_or]; rw [adj_comm, hab_adj i₂ i₁, eq_comm]
  · have hk : k₁ = k₂ := Fin.ext (by omega); subst hk
    simp only [φ, hk₁, ↓reduceIte, boxProd_adj, top_adj, ne_eq, not_true_eq_false, and_true,
      false_and, or_false]
    exact ⟨fun h heq ↦ G.loopless.irrefl _ (heq ▸ h), fun h ↦ hb i₁ i₂ h⟩

private def pendantStarEmb {V : Type*} {G : SimpleGraph V} {n : ℕ} (s : V) (a b : Fin n → V)
    (hsa : ∀ i, G.Adj s (a i)) (hsb_ne : ∀ i, s ≠ b i) (hsb_nadj : ∀ i, ¬ G.Adj s (b i))
    (ha : ∀ i j : Fin n, i ≠ j → ¬ G.Adj (a i) (a j))
    (hb : ∀ i j : Fin n, i ≠ j → ¬ G.Adj (b i) (b j))
    (hab_ne : ∀ i j : Fin n, a i ≠ b j)
    (hab_adj : ∀ i j : Fin n, G.Adj (a i) (b j) ↔ i = j) :
    pendantStarGraph n ↪g G where
  toFun | .inl () => s | .inr (.inl i) => a i | .inr (.inr i) => b i
  inj' := fun x y hxy ↦ by
    rcases x with ⟨⟩ | (i | i) <;> rcases y with ⟨⟩ | (j | j) <;> dsimp only at hxy
    · rfl
    · exact absurd hxy (G.ne_of_adj (hsa j))
    · exact absurd hxy (hsb_ne j)
    · exact absurd hxy.symm (G.ne_of_adj (hsa i))
    · exact congrArg (fun k ↦ Sum.inr (Sum.inl k))
        ((hab_adj i j).mp (hxy ▸ (hab_adj j j).mpr rfl))
    · exact absurd hxy (hab_ne i j)
    · exact absurd hxy.symm (hsb_ne i)
    · exact absurd hxy.symm (hab_ne j i)
    · exact congrArg (fun k ↦ Sum.inr (Sum.inr k))
        ((hab_adj i j).mp (hxy ▸ (hab_adj i i).mpr rfl))
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨⟩ | (i | i) <;> rcases y with ⟨⟩ | (j | j)
    · exact iff_of_false (G.loopless.irrefl _) id
    · exact iff_of_true (hsa j) trivial
    · exact iff_of_false (hsb_nadj j) id
    · exact iff_of_true (hsa i).symm trivial
    · simp only [pendantStarGraph_adj_inr_inl_inr_inl, iff_false]
      by_cases hij : i = j <;> [exact hij ▸ G.loopless.irrefl _; exact ha i j hij]
    · exact hab_adj i j
    · exact iff_of_false (fun h ↦ hsb_nadj i h.symm) id
    · change G.Adj (b i) (a j) ↔ i = j; rw [adj_comm, hab_adj j i, eq_comm]
    · simp only [pendantStarGraph_adj_inr_inr_inr_inr, iff_false]
      by_cases hij : i = j <;> [exact hij ▸ G.loopless.irrefl _; exact hb i j hij]

private def completeBipartiteTwoEmb {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (u₀ u₁ : V) (w : Fin n → V) (hu_ne : u₀ ≠ u₁) (hu_nadj : ¬ G.Adj u₀ u₁)
    (hw_inj : Function.Injective w) (hw_indep : ∀ i j : Fin n, i ≠ j → ¬ G.Adj (w i) (w j))
    (hu₀_adj : ∀ i, G.Adj u₀ (w i)) (hu₁_adj : ∀ i, G.Adj u₁ (w i)) :
    completeBipartiteGraph (Fin 2) (Fin n) ↪g G := by
  let φ : Fin 2 ⊕ Fin n → V := Sum.elim (fun k ↦ if k = 0 then u₀ else u₁) w
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    rcases x with k₁ | i <;> rcases y with k₂ | j
    · by_cases hk₁ : k₁ = 0 <;> by_cases hk₂ : k₂ = 0 <;>
        simp only [φ, Sum.elim_inl, hk₁, hk₂, ↓reduceIte] at hxy
      · exact congrArg Sum.inl (hk₁.trans hk₂.symm)
      · exact absurd hxy hu_ne
      · exact absurd hxy.symm hu_ne
      · exact congrArg Sum.inl (Fin.ext (by omega))
    · by_cases hk₁ : k₁ = 0 <;> simp only [φ, Sum.elim_inl, Sum.elim_inr, hk₁, ↓reduceIte] at hxy
      · exact absurd hxy (G.ne_of_adj (hu₀_adj j))
      · exact absurd hxy (G.ne_of_adj (hu₁_adj j))
    · by_cases hk₂ : k₂ = 0 <;> simp only [φ, Sum.elim_inl, Sum.elim_inr, hk₂, ↓reduceIte] at hxy
      · exact absurd hxy.symm (G.ne_of_adj (hu₀_adj i))
      · exact absurd hxy.symm (G.ne_of_adj (hu₁_adj i))
    · simp only [φ, Sum.elim_inr] at hxy; exact congrArg Sum.inr (hw_inj hxy)
  refine { toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }
  intro x y; change G.Adj (φ x) (φ y) ↔ _
  rcases x with k₁ | i <;> rcases y with k₂ | j
  · by_cases hk₁ : k₁ = 0 <;> by_cases hk₂ : k₂ = 0
    · simp [φ, hk₁, hk₂]
    · simp [φ, hk₁, hk₂, hu_nadj]
    · simp [φ, hk₁, hk₂, show ¬ G.Adj u₁ u₀ from fun h ↦ hu_nadj h.symm]
    · simp [φ, hk₁, hk₂]
  · by_cases hk₁ : k₁ = 0 <;> [simp [φ, hk₁, hu₀_adj j]; simp [φ, hk₁, hu₁_adj j]]
  · by_cases hk₂ : k₂ = 0 <;> [simp [φ, hk₂, adj_comm, hu₀_adj i];
      simp [φ, hk₂, adj_comm, hu₁_adj i]]
  · simp only [φ, Sum.elim_inr, completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr,
      Bool.false_eq_true, false_and, and_false, or_self, iff_false]
    by_cases hij : i = j <;> [exact hij ▸ G.loopless.irrefl _; exact hw_indep i j hij]

private lemma false_of_clique_in_neighborCompTwo {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hPClique : G.IsInducedSubgraphFree (pendantCliqueGraph n))
    (hCK : G.IsInducedSubgraphFree ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))))
    {N₁ : ℕ} (hN₁2 : 2 ≤ N₁) (hN₂_le : cliqueRamsey n n ≤ N₁)
    (x : Fin N₁ ↪ V) (hx_adj : ∀ i j : Fin N₁, i ≠ j → G.Adj (x i) (x j))
    (hx_ncc : ∀ i : Fin N₁, 2 ≤ G.neighborComponentCount (x i)) : False := by
  let partner : Fin N₁ → Fin N₁ := fun i ↦ ⟨(i.1 + 1) % N₁, Nat.mod_lt _ (by omega)⟩
  have hpart_ne : ∀ i, partner i ≠ i := next_fin_ne hN₁2
  have hex_y : ∀ i : Fin N₁, ∃ y : V, ∃ hy : G.Adj (x i) y,
      ¬ (G.induce (G.neighborSet (x i))).Reachable
        ⟨x (partner i), hx_adj i (partner i) (hpart_ne i).symm⟩ ⟨y, hy⟩ :=
    fun i ↦ exists_neighbor_not_reachable_in_neighborSet
      (hx_adj i (partner i) (hpart_ne i).symm) (hx_ncc i)
  choose y hy_adj hy_nreach using hex_y
  have hx_reach_partner : ∀ (i j : Fin N₁) (hij : j ≠ i),
      (G.induce (G.neighborSet (x i))).Reachable
        ⟨x (partner i), hx_adj i (partner i) (hpart_ne i).symm⟩
        ⟨x j, hx_adj i j hij.symm⟩ := fun i j hij ↦ by
    by_cases hjp : j = partner i
    · subst hjp; exact Reachable.rfl
    · exact Adj.reachable (show (G.induce (G.neighborSet (x i))).Adj _ _ from
        hx_adj (partner i) j (Ne.symm hjp))
  have hxy_nadj_of_ne : ∀ i j : Fin N₁, j ≠ i → ¬ G.Adj (x j) (y i) := fun i j hij hadj ↦
    hy_nreach i ((hx_reach_partner i j hij).trans
      (Adj.reachable (show (G.induce (G.neighborSet (x i))).Adj ⟨x j, hx_adj i j hij.symm⟩
        ⟨y i, hy_adj i⟩ from hadj)))
  have hxy_ne : ∀ j i : Fin N₁, x j ≠ y i := fun j i heq ↦ by
    by_cases hij : j = i
    · subst hij; exact G.ne_of_adj (hy_adj j) heq
    · exact hy_nreach i (by
        have hsub : (⟨x j, hx_adj i j (Ne.symm hij)⟩ : G.neighborSet (x i)) = ⟨y i, hy_adj i⟩ :=
          Subtype.ext heq
        rw [← hsub]; exact hx_reach_partner i j hij)
  have hxy_iff : ∀ j i : Fin N₁, G.Adj (x j) (y i) ↔ j = i := fun j i ↦
    ⟨fun h ↦ by by_contra hij; exact hxy_nadj_of_ne i j hij h, fun heq ↦ heq ▸ hy_adj i⟩
  have hy_inj : Function.Injective y := fun i₁ i₂ heq ↦ (hxy_iff i₁ i₂).mp (heq ▸ hy_adj i₁)
  let ι : Fin (cliqueRamsey n n) ↪ Fin N₁ := Fin.castLEEmb hN₂_le
  rcases exists_clique_or_indep_of_cliqueRamsey G n n (ι.trans ⟨y, hy_inj⟩) with
    ⟨f, hf⟩ | ⟨g, hg⟩
  · exact hCK ⟨ckEmb (fun k ↦ x (ι (f k))) (fun k ↦ y (ι (f k)))
      (fun k₁ k₂ hk ↦ hx_adj _ _ (ι.injective.ne (f.injective.ne hk))) hf
      (fun _ _ ↦ hxy_ne _ _)
      (fun _ _ ↦ by rw [hxy_iff, ι.injective.eq_iff, f.injective.eq_iff])⟩
  · exact hPClique ⟨pendantCliqueEmb (fun k ↦ x (ι (g k))) (fun k ↦ y (ι (g k)))
      (fun k₁ k₂ hk ↦ hx_adj _ _ (ι.injective.ne (g.injective.ne hk))) hg
      (fun _ _ ↦ hxy_ne _ _)
      (fun _ _ ↦ by rw [hxy_iff, ι.injective.eq_iff, g.injective.eq_iff])⟩

private lemma false_of_star_in_neighborCompTwo {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hn2 : 2 ≤ n)
    (hPClique : G.IsInducedSubgraphFree (pendantCliqueGraph n))
    (hPStar : G.IsInducedSubgraphFree (pendantStarGraph n))
    (hBip : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin n)))
    {N₁ : ℕ} (hN₁_bound : (n - 1) * (cliqueRamsey n n - 1) + 1 ≤ N₁)
    (s : V) (x : Fin N₁ ↪ V) (hs_adj : ∀ i : Fin N₁, G.Adj s (x i))
    (hx_indep : ∀ i j : Fin N₁, i ≠ j → ¬ G.Adj (x i) (x j))
    (hx_ncc : ∀ i : Fin N₁, 2 ≤ G.neighborComponentCount (x i)) : False := by
  classical
  have hex_y : ∀ i : Fin N₁, ∃ y : V, ∃ hy : G.Adj (x i) y,
      ¬ (G.induce (G.neighborSet (x i))).Reachable ⟨s, (hs_adj i).symm⟩ ⟨y, hy⟩ :=
    fun i ↦ exists_neighbor_not_reachable_in_neighborSet (hs_adj i).symm (hx_ncc i)
  choose y hy_adj hy_nreach using hex_y
  have hy_ne_s : ∀ i : Fin N₁, y i ≠ s := fun i heq ↦ hy_nreach i (by
    have hsub : (⟨y i, hy_adj i⟩ : G.neighborSet (x i)) = ⟨s, (hs_adj i).symm⟩ := Subtype.ext heq
    rw [hsub])
  have hy_nadj_s : ∀ i : Fin N₁, ¬ G.Adj s (y i) := fun i hadj ↦
    hy_nreach i (Adj.reachable (show (G.induce (G.neighborSet (x i))).Adj
      ⟨s, (hs_adj i).symm⟩ ⟨y i, hy_adj i⟩ from hadj))
  let X : Finset V := Finset.univ.map x
  let Y : Finset V := Finset.univ.image y
  have hX_indep : ∀ a₁ ∈ X, ∀ a₂ ∈ X, a₁ ≠ a₂ → ¬ G.Adj a₁ a₂ := fun a₁ ha₁ a₂ ha₂ hne ↦ by
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp ha₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp ha₂
    exact hx_indep i₁ i₂ fun h ↦ hne (congrArg x h)
  have hXY_disj : Disjoint X Y := Finset.disjoint_left.mpr fun v hvX hvY ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvX
    obtain ⟨i, _, hyi⟩ := Finset.mem_image.mp hvY
    have hadj : G.Adj (x i) (x j) := hyi ▸ hy_adj i
    by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _ hadj
    · exact hx_indep i j hij hadj
  by_cases hbig : ∃ b ∈ Y, n ≤ (X.filter fun a ↦ G.Adj a b).card
  · obtain ⟨b, hbY, hb_card⟩ := hbig
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hbY
    obtain ⟨X₀, hX₀_sub, hX₀_card⟩ := Finset.exists_subset_card_eq hb_card
    let eX₀ : Fin n ≃ X₀ := (Fintype.equivFinOfCardEq (by simp [hX₀_card])).symm
    exact hBip ⟨completeBipartiteTwoEmb s (y i₀) (fun k ↦ (eX₀ k).1)
      (hy_ne_s i₀).symm (hy_nadj_s i₀) (fun _ _ h ↦ eX₀.injective (Subtype.ext h))
      (fun k₁ k₂ hk ↦ hX_indep _ (Finset.mem_filter.mp (hX₀_sub (eX₀ k₁).2)).1
        _ (Finset.mem_filter.mp (hX₀_sub (eX₀ k₂).2)).1
        (fun h ↦ hk (eX₀.injective (Subtype.ext h))))
      (fun k ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (Finset.mem_filter.mp (hX₀_sub (eX₀ k).2)).1
        exact hj ▸ hs_adj j)
      (fun k ↦ ((Finset.mem_filter.mp (hX₀_sub (eX₀ k).2)).2).symm)⟩
  · push Not at hbig
    obtain ⟨x', y', hx'X, hy'Y, hx'_inj, hy'_inj, hxy'_ne, hxy'_adj⟩ :=
      exists_inducedMatching_between_disjoint_finsets (n := n - 1) (p := cliqueRamsey n n)
        hXY_disj
        (fun a ha ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
          exact ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i), hy_adj i⟩)
        (fun b hb ↦ by have := hbig b hb; omega)
        (by simpa [X] using hN₁_bound)
    have hx'_indep : ∀ k₁ k₂ : Fin (cliqueRamsey n n), k₁ ≠ k₂ → ¬ G.Adj (x' k₁) (x' k₂) :=
      fun k₁ k₂ hk ↦ hX_indep _ (hx'X k₁) _ (hx'X k₂) (hx'_inj.ne hk)
    have hs_x' : ∀ k : Fin (cliqueRamsey n n), G.Adj s (x' k) := fun k ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (hx'X k); exact hj ▸ hs_adj j
    have hs_y'_ne : ∀ k : Fin (cliqueRamsey n n), s ≠ y' k := fun k ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hy'Y k); exact hi ▸ (hy_ne_s i).symm
    have hs_y'_nadj : ∀ k : Fin (cliqueRamsey n n), ¬ G.Adj s (y' k) := fun k ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hy'Y k); exact hi ▸ hy_nadj_s i
    rcases exists_clique_or_indep_of_cliqueRamsey G n n ⟨y', hy'_inj⟩ with ⟨f, hf⟩ | ⟨g, hg⟩
    · exact hPClique ⟨pendantCliqueEmb (fun k ↦ y' (f k)) (fun k ↦ x' (f k))
        (fun k₁ k₂ hk ↦ hf k₁ k₂ hk) (fun k₁ k₂ hk ↦ hx'_indep _ _ (f.injective.ne hk))
        (fun k₁ k₂ ↦ (hxy'_ne (f k₂) (f k₁)).symm)
        (fun _ _ ↦ by rw [adj_comm, hxy'_adj, eq_comm, f.injective.eq_iff])⟩
    · exact hPStar ⟨pendantStarEmb s (fun k ↦ x' (g k)) (fun k ↦ y' (g k))
        (fun k ↦ hs_x' (g k)) (fun k ↦ hs_y'_ne (g k)) (fun k ↦ hs_y'_nadj (g k))
        (fun k₁ k₂ hk ↦ hx'_indep _ _ (g.injective.ne hk)) (fun k₁ k₂ hk ↦ hg k₁ k₂ hk)
        (fun k₁ k₂ ↦ hxy'_ne (g k₁) (g k₂))
        (fun _ _ ↦ by rw [hxy'_adj, g.injective.eq_iff])⟩

/-- A finite graph family $\mathcal{H}$ has uniformly bounded count
$\#\{v \in V(G) : c(N(v)) \ge 2\} \le c$ across all connected $\mathcal{H}$-free finite graphs
`G` if and only if $\mathcal{H} \le \{K_n^*, P_n, K_{1,n}^*, K_{2,n}, CK_n, T_n\}$ for some
`n ≥ 1`. -/
theorem bounded_connected_neighborComp_ge_two_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree ℋ G →
        {v : V | 2 ≤ G.neighborComponentCount v}.ncard ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (connectedNeighborCompTwoForbiddenFamily n) := by
  constructor
  · rintro ⟨c, hc⟩
    let n := c + 3
    refine ⟨n, by omega, ?_⟩
    rw [connectedNeighborCompTwoForbiddenFamily_def]
    simp only [familyLe_insert_right, familyLe_singleton_right]
    exact ⟨exists_mem_isIndContained_of_neighborComp_gt.{u} hc
        (connected_pendantCliqueGraph (by omega))
        (lt_of_lt_of_le (by omega) (le_ncard_neighborComp_pendantCliqueGraph (by omega))),
      exists_mem_isIndContained_of_neighborComp_gt.{u} hc
        (connected_pathGraph_add_one (c + 2))
        (lt_of_lt_of_le (by omega) (le_ncard_neighborComp_pathGraph (by omega))),
      exists_mem_isIndContained_of_neighborComp_gt.{u} hc
        (connected_pendantStarGraph n)
        (lt_of_lt_of_le (by omega) (le_ncard_neighborComp_pendantStarGraph n)),
      exists_mem_isIndContained_of_neighborComp_gt.{u} hc
        (connected_completeBipartiteGraph_fin_two (by omega))
        (lt_of_lt_of_le (by omega) (le_ncard_neighborComp_completeBipartite n)),
      exists_mem_isIndContained_of_neighborComp_gt.{u} hc
        (connected_ckGraph (by omega))
        (lt_of_lt_of_le (by omega) (le_ncard_neighborComp_ckGraph (by omega))),
      exists_mem_isIndContained_of_neighborComp_gt.{u} hc
        (connected_splitApexGraph n)
        (lt_of_lt_of_le (by omega) (le_ncard_neighborComp_splitApexGraph n))⟩
  · rintro ⟨n, hn, hle⟩
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨0, fun {V} _ G hConn hFree ↦ ?_⟩
      have hPath1 : G.IsInducedSubgraphFree (pathGraph 1) :=
        (hle.isFamilyFree hFree).free_of_mem_pack
          (by simp [connectedNeighborCompTwoForbiddenFamily_def])
      obtain ⟨v₀⟩ := hConn.nonempty
      exact absurd ⟨{
        toFun := fun _ ↦ v₀, inj' := fun a b _ ↦ Subsingleton.elim a b
        map_rel_iff' := fun {a b} ↦ by
          have ha := Subsingleton.elim a 0; have hb := Subsingleton.elim b 0
          subst ha hb; simp }⟩ hPath1
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨γₙ, _, hγ⟩ :=
        exists_dominationNumber_le_of_pendantStar_pendantClique_pathGraph_free.{u} n
      let N₂ := cliqueRamsey n n
      have hN₂2 : 2 ≤ N₂ :=
        (cliqueRamsey_two_left (by omega : 1 ≤ 2)).symm.trans_le (cliqueRamsey_mono hn2 hn2)
      let N₁ := n * N₂
      have hN₁2 : 2 ≤ N₁ := le_trans (by omega : 2 ≤ 2 * 2) (Nat.mul_le_mul hn2 hN₂2)
      have hN₂_le_N₁ : N₂ ≤ N₁ := by
        simpa using Nat.mul_le_mul_right N₂ (show 1 ≤ n by omega)
      have hN₁_match : (n - 1) * (N₂ - 1) + 1 ≤ N₁ := by
        have hmul : (n - 1) * (N₂ - 1) ≤ (n - 1) * N₂ :=
          Nat.mul_le_mul_left (n - 1) (Nat.sub_le N₂ 1)
        have hsplit : (n - 1) * N₂ + N₂ = n * N₂ := by
          simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
            (Nat.succ_mul (n - 1) N₂).symm
        dsimp [N₁]; omega
      let R₁ := cliqueRamsey N₁ N₁
      have hR₁1 : 1 ≤ R₁ :=
        (cliqueRamsey_one_left (by omega : 1 ≤ N₁)).symm.trans_le
          (cliqueRamsey_mono (by omega) le_rfl)
      refine ⟨γₙ * R₁, fun {V} _ G hConn hFree ↦ ?_⟩
      classical
      by_contra hgt; push Not at hgt
      have hFreeN := hle.isFamilyFree hFree
      have hPClique : G.IsInducedSubgraphFree (pendantCliqueGraph n) :=
        hFreeN.free_of_mem_pack (by simp [connectedNeighborCompTwoForbiddenFamily_def])
      have hPath : G.IsInducedSubgraphFree (pathGraph n) :=
        hFreeN.free_of_mem_pack (by simp [connectedNeighborCompTwoForbiddenFamily_def])
      have hPStar : G.IsInducedSubgraphFree (pendantStarGraph n) :=
        hFreeN.free_of_mem_pack (by simp [connectedNeighborCompTwoForbiddenFamily_def])
      have hBip : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin n)) :=
        hFreeN.free_of_mem_pack (by simp [connectedNeighborCompTwoForbiddenFamily_def])
      have hCK :
          G.IsInducedSubgraphFree ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))) :=
        hFreeN.free_of_mem_pack (by simp [connectedNeighborCompTwoForbiddenFamily_def])
      let G' : Finset V := Finset.univ.filter fun v ↦ 2 ≤ G.neighborComponentCount v
      have hG'_card : γₙ * R₁ < G'.card := by
        have hset : (G' : Set V) = {v : V | 2 ≤ G.neighborComponentCount v} := by ext v; simp [G']
        rwa [← hset, Set.ncard_coe_finset] at hgt
      obtain ⟨D, hD_dom, hD_eq⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
      have hD_le : D.card ≤ γₙ := hD_eq ▸ hγ G hConn hPStar hPClique hPath
      have hG'_sub : G' ⊆ D ∪ D.biUnion (fun d ↦ G'.filter (G.Adj d)) := fun v hv ↦ by
        by_cases hvD : v ∈ D
        · exact Finset.mem_union_left _ hvD
        · obtain ⟨d, hdD, hadj⟩ := hD_dom v hvD
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨d, hdD, Finset.mem_filter.mpr ⟨hv, hadj.symm⟩⟩)
      have hex_d : ∃ d ∈ D, R₁ ≤ (G'.filter (G.Adj d)).card := by
        by_contra hno; push Not at hno
        have hcard_le : G'.card ≤ D.card * R₁ := by
          calc G'.card ≤ (D ∪ D.biUnion (fun d ↦ G'.filter (G.Adj d))).card :=
                Finset.card_le_card hG'_sub
            _ ≤ D.card + ∑ d ∈ D, (G'.filter (G.Adj d)).card :=
                (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
            _ ≤ D.card + ∑ _d ∈ D, (R₁ - 1) :=
                Nat.add_le_add_left (Finset.sum_le_sum fun d hd ↦ by have := hno d hd; omega) _
            _ = D.card * R₁ := by
                rw [Finset.sum_const, smul_eq_mul]
                have hR : 1 + (R₁ - 1) = R₁ := by omega
                calc D.card + D.card * (R₁ - 1) = D.card * (1 + (R₁ - 1)) := by
                      rw [Nat.mul_add, mul_one]
                  _ = D.card * R₁ := by rw [hR]
        have := Nat.mul_le_mul_right R₁ hD_le; omega
      obtain ⟨d, _, hd_card⟩ := hex_d
      let M : Finset V := G'.filter (G.Adj d)
      have heqM : Fintype.card M = M.card := Fintype.card_coe M
      let embM : Fin R₁ ↪ V :=
        (Fin.castLEEmb hd_card).trans
          ((Fintype.equivFinOfCardEq heqM).symm.toEmbedding.trans (Function.Embedding.subtype _))
      have hembM_mem : ∀ t : Fin R₁, embM t ∈ M := fun t ↦
        ((Fintype.equivFinOfCardEq heqM).symm (Fin.castLEEmb hd_card t)).2
      rcases exists_clique_or_indep_of_cliqueRamsey G N₁ N₁ embM with ⟨f, hf⟩ | ⟨g, hg⟩
      · exact false_of_clique_in_neighborCompTwo hPClique hCK hN₁2 hN₂_le_N₁
          (f.trans embM) (fun i j hij ↦ hf i j hij)
          (fun i ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hembM_mem (f i))).1).2)
      · exact false_of_star_in_neighborCompTwo hn2 hPClique hPStar hBip hN₁_match
          d (g.trans embM)
          (fun i ↦ (Finset.mem_filter.mp (hembM_mem (g i))).2)
          (fun i j hij ↦ hg i j hij)
          (fun i ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hembM_mem (g i))).1).2)

/-! ### 4. Intended-Domain Non-Vacuity and Separation Witness (`cycleGraph 4`) -/

/-- Four-cycle separation witness: `cycleGraph 4` is connected and
`connectedAdhesionTwoForbiddenFamily 4`-free (`{K_4^*, K_{1,4}^*, P_4}`-free), has `0` cut
vertices (`{v | 2 ≤ vertexAdhesion v}.ncard = 0`), and has all `4` vertices with
`neighborComponentCount = 2` (`{v | 2 ≤ neighborComponentCount v}.ncard = 4`). -/
theorem cycleGraph_four_adhesion_neighborComp_witness :
    (cycleGraph 4).Connected ∧
      IsFamilyFree (connectedAdhesionTwoForbiddenFamily 4) (cycleGraph 4) ∧
      {v : Fin 4 | 2 ≤ (cycleGraph 4).vertexAdhesion v}.ncard = 0 ∧
      (∀ v : Fin 4, (cycleGraph 4).neighborComponentCount v = 2) ∧
      {v : Fin 4 | 2 ≤ (cycleGraph 4).neighborComponentCount v}.ncard = 4 := by
  have hadj : ∀ x y : Fin 4, (cycleGraph 4).Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
      (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> decide
  have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := fun v ↦ by fin_cases v <;> decide
  have hconn : (cycleGraph 4).Connected := by
    have h01 : (cycleGraph 4).Adj 0 1 := (hadj 0 1).mpr (by simp)
    have h12 : (cycleGraph 4).Adj 1 2 := (hadj 1 2).mpr (by simp)
    have h03 : (cycleGraph 4).Adj 0 3 := (hadj 0 3).mpr (by simp)
    have hr : ∀ v : Fin 4, (cycleGraph 4).Reachable 0 v := fun v ↦ by
      fin_cases v <;> [exact .rfl; exact h01.reachable;
        exact h01.reachable.trans h12.reachable; exact h03.reachable]
    exact { preconnected := fun a b ↦ (hr a).symm.trans (hr b), nonempty := ⟨0⟩ }
  have hfree : IsFamilyFree (connectedAdhesionTwoForbiddenFamily 4) (cycleGraph 4) := by
    rw [connectedAdhesionTwoForbiddenFamily_def]
    simp only [isFamilyFree_insert, isFamilyFree_singleton, isInducedSubgraphFree_packFinGraph]
    refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
    · have hcard := Fintype.card_le_of_injective f f.injective; simp at hcard
    · have hcard := Fintype.card_le_of_injective f f.injective; simp at hcard
    · have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩
      let e : pathGraph 4 ≃g cycleGraph 4 :=
        { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := f.map_rel_iff }
      have hdc := e.degree_eq 0
      rw [show (pathGraph 4).degree 0 = 1 by decide, hdeg (e 0)] at hdc; omega
  obtain ⟨hall_adh, _, _⟩ := cycleGraph_four_adhesion_witness
  have hadh0 : {v : Fin 4 | 2 ≤ (cycleGraph 4).vertexAdhesion v}.ncard = 0 := by
    have hempty : {v : Fin 4 | 2 ≤ (cycleGraph 4).vertexAdhesion v} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [(hall_adh v).2]; omega
    rw [hempty, Set.ncard_empty]
  have hncc : ∀ v : Fin 4, (cycleGraph 4).neighborComponentCount v = 2 := fun v ↦ by
    have hle := ((cycleGraph 4).neighborComponentCount_le_degree v).trans_eq (hdeg v)
    have hge : 2 ≤ (cycleGraph 4).neighborComponentCount v :=
      two_le_neighborComponentCount_of_isolated_neighbor (a := v - 1) (b := v + 1)
        (by fin_cases v <;> decide) (by fin_cases v <;> decide) (by fin_cases v <;> decide)
        (fun z hz hza ↦ by revert hz hza; fin_cases v <;> fin_cases z <;> decide)
    omega
  have hncc_card : {v : Fin 4 | 2 ≤ (cycleGraph 4).neighborComponentCount v}.ncard = 4 := by
    have huniv : {v : Fin 4 | 2 ≤ (cycleGraph 4).neighborComponentCount v} = Set.univ := by
      ext v; simp [hncc v]
    rw [huniv, Set.ncard_univ, Nat.card_fin]
  exact ⟨hconn, hfree, hadh0, hncc, hncc_card⟩

end Papers.arxiv_2305_01909
