module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseForkGeom

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.3 (`TreeCaseForkInv`): Invalid Trees (`def:invalidTrees`) & Involution (`lem:blah`)

This module proves `ForkInvalidAt`, `ForkInvalid`, `quotientForwardMap_not_ForkInvalid`,
`forkSwapSubgraph`, and the fixed-point-free involution `lem_blah` (`arXiv:2301.01696`,
Section 4.3, `main.tex:1668-1688`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 2. `ForkInvalidAt`, `ForkInvalid`, and Explicit Involution (`lem:blah`) -/

section ForkInvalidInvolution

/-- Pair adjacent entries `(L[2r], L[2r+1])` in a duplicate-free list `L` of even length. -/
def pairInEvenList (L : List ℕ) (a : ℕ) : ℕ :=
  let i := L.idxOf a
  if i % 2 = 0 then L.getD (i + 1) a else L.getD (i - 1) a

theorem pairInEvenList_mem {L : List ℕ} {a : ℕ}
    (heven : Even L.length) (ha : a ∈ L) : pairInEvenList L a ∈ L := by
  unfold pairInEvenList
  dsimp only
  have hi : L.idxOf a < L.length := List.idxOf_lt_length_of_mem ha
  rcases heven with ⟨m, hm⟩
  split_ifs with hev
  · rw [List.getD_eq_getElem L a (by omega)]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem L a (by omega)]; exact List.getElem_mem _

theorem pairInEvenList_ne {L : List ℕ} {a : ℕ}
    (hnd : L.Nodup) (heven : Even L.length) (ha : a ∈ L) : pairInEvenList L a ≠ a := by
  unfold pairInEvenList
  dsimp only
  have hi : L.idxOf a < L.length := List.idxOf_lt_length_of_mem ha
  have hget : L[L.idxOf a]'hi = a := List.getElem_idxOf hi
  rcases heven with ⟨m, hm⟩
  split_ifs with hev
  · intro h
    have hlt : L.idxOf a + 1 < L.length := by omega
    have h' : L[L.idxOf a + 1]'hlt = L[L.idxOf a]'hi := by
      rw [← List.getD_eq_getElem L a hlt, h, hget]
    have := hnd.getElem_inj_iff.mp h'
    omega
  · intro h
    have hlt : L.idxOf a - 1 < L.length := by omega
    have h' : L[L.idxOf a - 1]'hlt = L[L.idxOf a]'hi := by
      rw [← List.getD_eq_getElem L a hlt, h, hget]
    have := hnd.getElem_inj_iff.mp h'
    omega

theorem pairInEvenList_invol {L : List ℕ} {a : ℕ}
    (hnd : L.Nodup) (heven : Even L.length) (ha : a ∈ L) :
    pairInEvenList L (pairInEvenList L a) = a := by
  have hi : L.idxOf a < L.length := List.idxOf_lt_length_of_mem ha
  have hget : L[L.idxOf a]'hi = a := List.getElem_idxOf hi
  rcases heven with ⟨m, hm⟩
  by_cases hev : L.idxOf a % 2 = 0
  · have hlt1 : L.idxOf a + 1 < L.length := by omega
    have h1 : pairInEvenList L a = L[L.idxOf a + 1]'hlt1 := by
      unfold pairInEvenList; dsimp only; simp only [hev, ↓reduceIte]
      exact List.getD_eq_getElem L a hlt1
    rw [h1]
    have hidx1 : L.idxOf (L[L.idxOf a + 1]'hlt1) = L.idxOf a + 1 :=
      List.Nodup.idxOf_getElem hnd _ hlt1
    unfold pairInEvenList; dsimp only
    rw [hidx1]
    simp only [show ¬(L.idxOf a + 1) % 2 = 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem L _ hi, hget]
  · have hlt1 : L.idxOf a - 1 < L.length := by omega
    have h1 : pairInEvenList L a = L[L.idxOf a - 1]'hlt1 := by
      unfold pairInEvenList; dsimp only; simp only [hev, ↓reduceIte]
      exact List.getD_eq_getElem L a hlt1
    rw [h1]
    have hidx1 : L.idxOf (L[L.idxOf a - 1]'hlt1) = L.idxOf a - 1 :=
      List.Nodup.idxOf_getElem hnd _ hlt1
    unfold pairInEvenList; dsimp only
    rw [hidx1]
    simp only [show (L.idxOf a - 1) % 2 = 0 by omega, ↓reduceIte,
      show L.idxOf a - 1 + 1 = L.idxOf a by omega]
    rw [List.getD_eq_getElem L _ hi, hget]

/-- **Definition `def:invalidTrees`** (`arXiv:2301.01696`, Section 4.3, `main.tex:1668`):
a rainbow `T`-copy `S` in `quotientHost` is *invalid at* `idx < 2 * (2k)^2` if:
- (I) `S` contains precisely `2` even vertices of colour `forkSourceColor idx`, AND
- (II) the vertex `x₁ = 2 * rainbow_crossTarget (forkParent idx) (sources[idx])` adjacent to
  `embOdd (forkParent idx)` is NOT adjacent to any even vertex in `S` (equivalently, not incident
  to any `E'`-coloured edge in `S`). -/
def ForkInvalidAt {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    {x : CpHomInstance}
    (S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph)
    (idx : ℕ) (hidx : idx < 2 * (2 * k * (2 * k))) : Prop :=
  let p := forkParent hT hw idx hidx
  ((@Finset.univ S.verts (Fintype.ofFinite _)).filter (fun u =>
    u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx)).card = 2 ∧
  ∃ x₁ : S.verts, x₁.1.1 % 2 = 0 ∧
    lookupCol x.host x.colList (x₁.1.1 / 2) = forkSourceColor idx ∧
    (∃ hp : S.verts, hp.1.1 = 2 * p.1 + 1 ∧ S.coe.Adj x₁ hp) ∧
    (∀ w : S.verts, S.coe.Adj x₁ w → w.1.1 % 2 = 1)

/-- `S` is an *invalid tree* (`def:invalidTrees`) if it is invalid at some `idx < 2 * (2k)^2`. -/
def ForkInvalid {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    {x : CpHomInstance}
    (S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB),
      x)).2.toGraph.induced.Subgraph) :
    Prop :=
  ∃ idx, ∃ hidx : idx < 2 * (2 * k * (2 * k)), ForkInvalidAt hT hw S idx hidx

/-- Construct `ForkInvalid hT hw S` from an explicit witness at `idx < 2 * (2k)^2`. -/
theorem forkInvalid_of_witness {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [Fintype S.verts]
    (idx : ℕ) (hidx : idx < 2 * (2 * k * (2 * k)))
    (hcard : ((Finset.univ : Finset S.verts).filter (fun u =>
      u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx)).card = 2)
    (x₁ : S.verts) (hx₁_ev : x₁.1.1 % 2 = 0)
    (hx₁_col : lookupCol x.host x.colList (x₁.1.1 / 2) = forkSourceColor idx)
    (hpar : ∃ hp : S.verts, hp.1.1 = 2 * (forkParent hT hw idx hidx).1 + 1 ∧ S.coe.Adj x₁ hp)
    (hodd : ∀ w : S.verts, S.coe.Adj x₁ w → w.1.1 % 2 = 1) :
    ForkInvalid hT hw S := by
  refine ⟨idx, hidx, ?_, x₁, hx₁_ev, hx₁_col, hpar, hodd⟩
  have hfeq : ∀ i₁ i₂ : Fintype S.verts,
      ((@Finset.univ S.verts i₁).filter (fun u =>
        u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx)).card =
      ((@Finset.univ S.verts i₂).filter (fun u =>
        u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx)).card :=
    fun i₁ i₂ => by cases Subsingleton.elim i₁ i₂; rfl
  rw [hfeq _ ‹Fintype S.verts›]; exact hcard

/-- Every rainbow copy in `Set.range (quotientForwardMap hspec hx hpat)` is VALID
(`¬ForkInvalid`)! -/
theorem quotientForwardMap_not_ForkInvalid {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    (φ : ColEmb (canonicalCol (forkQ k a b).induced (coreFracture hspec))
      (hpat ▸ x.toQColoured hx :
        QColouredGraph (forkQ k a b).induced {v // v ∈ x.host.vertices})) :
    ¬ForkInvalid hT hw (quotientForwardMap hspec hx hpat φ).1 := by
  classical
  set S := (quotientForwardMap hspec hx hpat φ).1
  rintro ⟨idx, hidx, _, x₁, hx₁_ev, hx₁_col, ⟨hp, hhp_val, hxp_adj⟩, hno_ev⟩
  have hIso : Nonempty (S.coe ≃g T.induced) := (quotientForwardMap hspec hx hpat φ).2.1
  have hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S :=
    (quotientForwardMap hspec hx hpat φ).2.2
  let p := forkParent hT hw idx hidx
  have hp_nc := forkParent_not_mem_C hT hw hidx
  have hp_adj : T.toSimpleGraph.Adj p.1 (sources.getD idx 0) :=
    (forkParent_spec hT hw hidx).1.symm
  have hs_C := forkSource_mem_C hw hidx
  -- In `quotientForwardMap φ`, the cross-edge `(p, sources[idx])` lands on `2 * φ(coreBlock s)`.
  -- And `sources[idx]` has a core neighbour `raysA[idx][1] ∈ C`, whose image under `φ` is an
  -- EVEN neighbour of `x₁` in `S`, contradicting `hno_ev`!
  obtain ⟨w₀, hw₀, hrA, hlenA⟩ := hw.hrayA_at idx hidx
  have hw₀_sp := (mem_treeNbrs_iff T _ _).mp hw₀
  have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw hidx) hw₀_sp.1 hrA
  have hget1 : (raysA.getD idx []).getD 1 0 = w₀ := by
    have h1 : (raysA.getD idx [])[1]? = some w₀ := hpr.2.2.2.2.2.1
    rw [List.getD_eq_getElem _ 0 (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  have hw₀C : w₀ ∈ coreVerts (forkCoreMap k a b sources raysA raysB) := by
    rw [forkWitness_mem_coreVerts_iff hw]
    refine ⟨idx / 2, by omega, ?_⟩
    have ha := hw.ha
    by_cases hev : idx % 2 = 0
    · right; left
      refine ⟨0, by omega, ?_⟩
      rw [show 2 * (idx / 2) = idx by omega]
      exact hget1.symm
    · right; right; right; right; left
      refine ⟨0, by omega, ?_⟩
      rw [show 2 * (idx / 2) + 1 = idx by omega]
      exact hget1.symm
  -- Identify `x₁.1.1 = 2 * (rainbow_crossTarget p s).1` and use `quotientRainbow_mem_range_iff`!
  have hct_eq : x₁.1.1 = 2 * (rainbow_crossTarget hspec hIso hRain p.2 hp_nc hs_C hp_adj).1 := by
    have hx₁_g : x₁.1.1 / 2 ∈ x.host.vertices := by
      rcases (quotientHost_mem_vertices_iff x₁.1.1).mp x₁.1.2 with ⟨g, hg, hgx⟩ | ⟨w, _, _, hwx⟩
      · rw [hgx, Nat.mul_div_right _ (by omega)]; exact hg
      · omega
    have hmul : 2 * (x₁.1.1 / 2) = x₁.1.1 := by omega
    have huniq1 :=
      (quotientRainbow_unique_crossEdge hspec hIso hRain p.2 hp_nc hs_C hp_adj).choose_spec.2
        ⟨x₁.1.1 / 2, hx₁_g⟩ ⟨hx₁_col.trans (forkSource_coreVal hw hspec hidx).symm,
          ⟨by rw [← hhp_val]; exact hp.1.2, by rw [hmul]; exact x₁.1.2, by
            have hp_pt : (⟨2 * p.1 + 1, by rw [← hhp_val]; exact hp.1.2⟩ : {z // z ∈ _}) = hp.1 :=
              Subtype.ext hhp_val.symm
            have hx_pt : (⟨2 * (x₁.1.1 / 2), by rw [hmul]; exact x₁.1.2⟩ : {z // z ∈ _}) = x₁.1 :=
              Subtype.ext hmul
            rw [hp_pt, hx_pt]; exact hxp_adj.symm⟩⟩
    have huniq2 :=
      (quotientRainbow_unique_crossEdge hspec hIso hRain p.2 hp_nc hs_C hp_adj).choose_spec.2
        (rainbow_crossTarget hspec hIso hRain p.2 hp_nc hs_C hp_adj)
        (rainbow_crossTarget_spec hspec hIso hRain p.2 hp_nc hs_C hp_adj)
    have hge := congrArg Subtype.val (huniq1.trans huniq2.symm)
    dsimp only at hge; omega
  have hrig := (quotientRainbow_mem_range_iff hspec hx hpat
    (quotientForwardMap hspec hx hpat φ)).mp ⟨φ, rfl⟩
  have hce := hrig.2 p.2 hp_nc hs_C hw₀C hp_adj hw₀_sp.2
  have hce_sp := (rainbow_coreEndpt_spec hspec hIso hRain hs_C hw₀C hw₀_sp.2).2.2
  have hx₁_eq : (⟨2 * (rainbow_coreEndpt hspec hIso hRain hs_C hw₀C hw₀_sp.2).1,
      hce_sp.choose⟩ : {z // z ∈ _}) = x₁.1 :=
    Subtype.ext (by rw [hct_eq, hce])
  let wE : S.verts := ⟨⟨2 * (rainbow_coreEndpt hspec hIso hRain hw₀C hs_C hw₀_sp.2.symm).1,
    hce_sp.choose_spec.choose⟩, S.edge_vert hce_sp.choose_spec.choose_spec.symm⟩
  have hadj_ev : S.coe.Adj x₁ wE := by
    change S.Adj x₁.1 wE.1
    rw [← hx₁_eq]
    exact hce_sp.choose_spec.choose_spec
  have hodd := hno_ev wE hadj_ev
  dsimp only [wE] at hodd
  omega

/-- Swap a single even vertex `2 * g` of a subgraph `S` with `2 * g'` (`2 * g' ∉ S.verts`),
when every `S`-neighbour of `2 * g` is odd and `lookupCol ... g' = lookupCol ... g`. -/
def forkSwapSubgraph {T : Graph} {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    {x : CpHomInstance}
    (S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph)
    {g g' : ℕ} (hg : g ∈ x.host.vertices) (hg' : g' ∈ x.host.vertices)
    (hcol : lookupCol x.host x.colList g' = lookupCol x.host x.colList g)
    (hv1_not : (⟨2 * g', (quotientHost_mem_vertices_iff (2 * g')).mpr (Or.inl ⟨g', hg', rfl⟩)⟩ :
      {z // z ∈ (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices})
      ∉ S.verts)
    (hodd_nbr : ∀ u v : {z // z ∈
        (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices},
      S.Adj u v → u.1 = 2 * g → v.1 % 2 = 1) :
    (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph :=
  let coreMap := forkCoreMap k a b sources raysA raysB
  let H := (quotientHost ((T, coreMap), x)).2
  let v₀ : {z // z ∈ H.toGraph.vertices} :=
    ⟨2 * g, (quotientHost_mem_vertices_iff (2 * g)).mpr (Or.inl ⟨g, hg, rfl⟩)⟩
  let v₁ : {z // z ∈ H.toGraph.vertices} :=
    ⟨2 * g', (quotientHost_mem_vertices_iff (2 * g')).mpr (Or.inl ⟨g', hg', rfl⟩)⟩
  let sw := Equiv.swap v₀ v₁
  { verts := sw '' S.verts
    Adj := fun u w => S.Adj (sw u) (sw w)
    adj_sub := fun {u w} hadj => by
      have hadj_H : H.toGraph.induced.Adj (sw u) (sw w) := S.adj_sub hadj
      by_cases hu : u = v₁
      · subst hu
        have hsw_u : sw v₁ = v₀ := Equiv.swap_apply_right v₀ v₁
        rw [hsw_u] at hadj
        have hw_odd : (sw w).1 % 2 = 1 := hodd_nbr v₀ (sw w) hadj rfl
        have hw_ne0 : w ≠ v₀ := fun h => by
          subst h; rw [Equiv.swap_apply_left] at hw_odd; dsimp only [v₁] at hw_odd; omega
        have hw_ne1 : w ≠ v₁ := fun h => by
          subst h; rw [Equiv.swap_apply_right] at hw_odd; dsimp only [v₀] at hw_odd; omega
        have hsw_w : sw w = w := Equiv.swap_apply_of_ne_of_ne hw_ne0 hw_ne1
        rw [hsw_w] at hadj
        obtain ⟨e, he, hce⟩ := quotientRainbow_edge_has_color hadj
        have hce' : H.HasEdgeColor v₁.1 w.1 ((canonicalEdges T).idxOf e) := by
          rw [quotientHost_hasEdgeColor_iff] at hce ⊢
          rcases hce with ⟨e', he', hidx', hcase⟩
          refine ⟨e', he', hidx', ?_⟩
          rcases hcase with ⟨_, _, _, _, _, _, _, _, _, h2⟩ |
              ⟨h1c, h2nc, g₀, hg₀, hgc₀, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ |
              ⟨h1nc, h2c, g₀, hg₀, hgc₀, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ |
              ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · rw [hsw_w] at hw_odd; omega
          · right; left; refine ⟨h1c, h2nc, g', hg', ?_, Or.inl ⟨rfl, h2⟩⟩
            have hgg : g₀ = g := by dsimp only [v₀] at h1; omega
            rw [hcol, ← hgg]; exact hgc₀
          · dsimp only [v₀] at h1; omega
          · right; right; left; refine ⟨h1nc, h2c, g', hg', ?_, Or.inl ⟨rfl, h2⟩⟩
            have hgg : g₀ = g := by dsimp only [v₀] at h1; omega
            rw [hcol, ← hgg]; exact hgc₀
          · dsimp only [v₀] at h1; omega
          · dsimp only [v₀] at h1; omega
          · dsimp only [v₀] at h1; omega
        refine ⟨fun h => by
          dsimp only [Function.Embedding.subtype_apply] at h
          rw [hsw_w] at hw_odd; rw [← h] at hw_odd; dsimp only [v₁] at hw_odd; omega, ?_⟩
        rcases hce' with hmem | hmem
        · left; exact List.mem_map.mpr ⟨((v₁.1, w.1), _), hmem, rfl⟩
        · right; exact List.mem_map.mpr ⟨((w.1, v₁.1), _), hmem, rfl⟩
      · by_cases hw : w = v₁
        · subst hw
          have hsw_w : sw v₁ = v₀ := Equiv.swap_apply_right v₀ v₁
          rw [hsw_w] at hadj
          have hu_odd : (sw u).1 % 2 = 1 := hodd_nbr v₀ (sw u) hadj.symm rfl
          have hu_ne0 : u ≠ v₀ := fun h => by
            subst h; rw [Equiv.swap_apply_left] at hu_odd; dsimp only [v₁] at hu_odd; omega
          have hsw_u : sw u = u := Equiv.swap_apply_of_ne_of_ne hu_ne0 hu
          rw [hsw_u] at hadj
          obtain ⟨e, he, hce⟩ := quotientRainbow_edge_has_color hadj.symm
          have hce' : H.HasEdgeColor v₁.1 u.1 ((canonicalEdges T).idxOf e) := by
            rw [quotientHost_hasEdgeColor_iff] at hce ⊢
            rcases hce with ⟨e', he', hidx', hcase⟩
            refine ⟨e', he', hidx', ?_⟩
            rcases hcase with ⟨_, _, _, _, _, _, _, _, _, h2⟩ |
                ⟨h1c, h2nc, g₀, hg₀, hgc₀, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ |
                ⟨h1nc, h2c, g₀, hg₀, hgc₀, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ |
                ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · rw [hsw_u] at hu_odd; omega
            · right; left; refine ⟨h1c, h2nc, g', hg', ?_, Or.inl ⟨rfl, h2⟩⟩
              have hgg : g₀ = g := by dsimp only [v₀] at h1; omega
              rw [hcol, ← hgg]; exact hgc₀
            · dsimp only [v₀] at h1; omega
            · right; right; left; refine ⟨h1nc, h2c, g', hg', ?_, Or.inl ⟨rfl, h2⟩⟩
              have hgg : g₀ = g := by dsimp only [v₀] at h1; omega
              rw [hcol, ← hgg]; exact hgc₀
            · dsimp only [v₀] at h1; omega
            · dsimp only [v₀] at h1; omega
            · dsimp only [v₀] at h1; omega
          have hadj1 : H.toGraph.induced.Adj v₁ u := by
            refine ⟨fun h => by
              dsimp only [Function.Embedding.subtype_apply] at h
              rw [hsw_u] at hu_odd; rw [← h] at hu_odd; dsimp only [v₁] at hu_odd; omega, ?_⟩
            rcases hce' with hmem | hmem
            · left; exact List.mem_map.mpr ⟨((v₁.1, u.1), _), hmem, rfl⟩
            · right; exact List.mem_map.mpr ⟨((u.1, v₁.1), _), hmem, rfl⟩
          exact hadj1.symm
        · by_cases hu0 : u = v₀
          · subst hu0
            rw [Equiv.swap_apply_left] at hadj
            exact absurd (S.edge_vert hadj) hv1_not
          · by_cases hw0 : w = v₀
            · subst hw0
              rw [Equiv.swap_apply_left] at hadj
              exact absurd (S.edge_vert hadj.symm) hv1_not
            · rwa [Equiv.swap_apply_of_ne_of_ne hu0 hu,
                Equiv.swap_apply_of_ne_of_ne hw0 hw] at hadj_H
    edge_vert := fun {u w} hadj => ⟨sw u, S.edge_vert hadj, Equiv.swap_apply_self _ _ _⟩
    symm := ⟨fun _ _ h => h.symm⟩ }

/-- `forkSwapSubgraph` is isomorphic to `S` via `Equiv.swap v₀ v₁`. -/
def forkSwapSubgraph_iso {T : Graph} {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    {x : CpHomInstance}
    (S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph)
    {g g' : ℕ} (hg : g ∈ x.host.vertices) (hg' : g' ∈ x.host.vertices)
    (hcol : lookupCol x.host x.colList g' = lookupCol x.host x.colList g)
    (hv1_not : (⟨2 * g', (quotientHost_mem_vertices_iff (2 * g')).mpr (Or.inl ⟨g', hg', rfl⟩)⟩ :
      {z // z ∈ (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices})
      ∉ S.verts)
    (hodd_nbr : ∀ u v : {z // z ∈
        (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices},
      S.Adj u v → u.1 = 2 * g → v.1 % 2 = 1) :
    (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr).coe ≃g S.coe :=
  let coreMap := forkCoreMap k a b sources raysA raysB
  let H := (quotientHost ((T, coreMap), x)).2
  let v₀ : {z // z ∈ H.toGraph.vertices} :=
    ⟨2 * g, (quotientHost_mem_vertices_iff (2 * g)).mpr (Or.inl ⟨g, hg, rfl⟩)⟩
  let v₁ : {z // z ∈ H.toGraph.vertices} :=
    ⟨2 * g', (quotientHost_mem_vertices_iff (2 * g')).mpr (Or.inl ⟨g', hg', rfl⟩)⟩
  let sw := Equiv.swap v₀ v₁
  { toFun := fun u => ⟨sw u.1, by
      rcases u.2 with ⟨z, hz, hze⟩; rw [← hze, Equiv.swap_apply_self]; exact hz⟩
    invFun := fun z => ⟨sw z.1, ⟨z.1, z.2, rfl⟩⟩
    left_inv := fun u => Subtype.ext (Equiv.swap_apply_self v₀ v₁ u.1)
    right_inv := fun z => Subtype.ext (Equiv.swap_apply_self v₀ v₁ z.1)
    map_rel_iff' := fun {_ _} => Iff.rfl }

private abbrev forkEvenVert {T : Graph} {coreMap : List (ℕ × ℕ)} {x : CpHomInstance}
    {g : ℕ} (hg : g ∈ x.host.vertices) :
    {z // z ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices} :=
  ⟨2 * g, (quotientHost_mem_vertices_iff (2 * g)).mpr (Or.inl ⟨g, hg, rfl⟩)⟩

/-- `forkSwapSubgraph` preserves rainbow edge-colouring! -/
theorem forkSwapSubgraph_rainbow {T : Graph} {k a b : ℕ} {sources : List ℕ}
    {raysA raysB : List (List ℕ)} {x : CpHomInstance}
    (S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph)
    {g g' : ℕ} (hg : g ∈ x.host.vertices) (hg' : g' ∈ x.host.vertices)
    (hcol : lookupCol x.host x.colList g' = lookupCol x.host x.colList g)
    (hv1_not : (⟨2 * g', (quotientHost_mem_vertices_iff (2 * g')).mpr (Or.inl ⟨g', hg', rfl⟩)⟩ :
      {z // z ∈ (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices})
      ∉ S.verts)
    (hodd_nbr : ∀ u v : {z // z ∈
        (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices},
      S.Adj u v → u.1 = 2 * g → v.1 % 2 = 1)
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S) :
    (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow
      (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr) := by
  let coreMap := forkCoreMap k a b sources raysA raysB
  let H := (quotientHost ((T, coreMap), x)).2
  let v₀ : {z // z ∈ H.toGraph.vertices} := forkEvenVert hg
  let v₁ : {z // z ∈ H.toGraph.vertices} := forkEvenVert hg'
  let sw := Equiv.swap v₀ v₁
  intro c
  obtain ⟨u, w, hadj, hce⟩ := hRain c
  refine ⟨sw u, sw w, ?_, ?_⟩
  · change S.Adj (sw (sw u)) (sw (sw w))
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_self]
  · have hu_ne1 : u ≠ v₁ := fun h => by
      have hm := S.edge_vert hadj; rw [h] at hm; exact hv1_not hm
    have hw_ne1 : w ≠ v₁ := fun h => by
      have hm := S.edge_vert hadj.symm; rw [h] at hm; exact hv1_not hm
    by_cases hu0 : u = v₀
    · subst hu0
      have hw_odd : w.1 % 2 = 1 := hodd_nbr v₀ w hadj rfl
      have hw_ne0 : w ≠ v₀ := fun h => by subst h; dsimp only [v₀] at hw_odd; omega
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hw_ne0 hw_ne1]
      rw [quotientHost_hasEdgeColor_iff] at hce ⊢
      rcases hce with ⟨e', he', hidx', hcase⟩
      refine ⟨e', he', hidx', ?_⟩
      rcases hcase with ⟨_, _, _, _, _, _, _, _, _, h2⟩ |
          ⟨h1c, h2nc, g₀, hg₀, hgc₀, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ |
          ⟨h1nc, h2c, g₀, hg₀, hgc₀, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ |
          ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · omega
      · right; left; refine ⟨h1c, h2nc, g', hg', ?_, Or.inl ⟨rfl, h2⟩⟩
        have hgg : g₀ = g := by dsimp only [v₀] at h1; omega
        rw [hcol, ← hgg]; exact hgc₀
      · dsimp only [v₀] at h1; omega
      · right; right; left; refine ⟨h1nc, h2c, g', hg', ?_, Or.inl ⟨rfl, h2⟩⟩
        have hgg : g₀ = g := by dsimp only [v₀] at h1; omega
        rw [hcol, ← hgg]; exact hgc₀
      · dsimp only [v₀] at h1; omega
      · dsimp only [v₀] at h1; omega
      · dsimp only [v₀] at h1; omega
    · by_cases hw0 : w = v₀
      · subst hw0
        have hu_odd : u.1 % 2 = 1 := hodd_nbr v₀ u hadj.symm rfl
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu0 hu_ne1]
        rw [quotientHost_hasEdgeColor_iff] at hce ⊢
        rcases hce with ⟨e', he', hidx', hcase⟩
        refine ⟨e', he', hidx', ?_⟩
        rcases hcase with ⟨_, _, _, _, _, _, _, _, h1, _⟩ |
            ⟨h1c, h2nc, g₀, hg₀, hgc₀, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
            ⟨h1nc, h2c, g₀, hg₀, hgc₀, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
            ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩
        · omega
        · omega
        · right; left; refine ⟨h1c, h2nc, g', hg', ?_, Or.inr ⟨h1, rfl⟩⟩
          have hgg : g₀ = g := by dsimp only [v₀] at h2; omega
          rw [hcol, ← hgg]; exact hgc₀
        · omega
        · right; right; left; refine ⟨h1nc, h2c, g', hg', ?_, Or.inr ⟨h1, rfl⟩⟩
          have hgg : g₀ = g := by dsimp only [v₀] at h2; omega
          rw [hcol, ← hgg]; exact hgc₀
        · dsimp only [v₀] at h2; omega
        · dsimp only [v₀] at h2; omega
      · rwa [Equiv.swap_apply_of_ne_of_ne hu0 hu_ne1,
          Equiv.swap_apply_of_ne_of_ne hw0 hw_ne1]

/-- Swapping `g` with `g'` and then `g'` back with `g` recovers `S` identically. -/
theorem forkSwapSubgraph_swap_back {T : Graph} {k a b : ℕ} {sources : List ℕ}
    {raysA raysB : List (List ℕ)} {x : CpHomInstance}
    (S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph)
    {g g' : ℕ} (hg : g ∈ x.host.vertices) (hg' : g' ∈ x.host.vertices)
    (hcol : lookupCol x.host x.colList g' = lookupCol x.host x.colList g)
    (hv1_not : (⟨2 * g', (quotientHost_mem_vertices_iff (2 * g')).mpr (Or.inl ⟨g', hg', rfl⟩)⟩ :
      {z // z ∈ (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices})
      ∉ S.verts)
    (hodd_nbr : ∀ u v : {z // z ∈
        (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices},
      S.Adj u v → u.1 = 2 * g → v.1 % 2 = 1)
    (hv0_not' : (⟨2 * g, (quotientHost_mem_vertices_iff (2 * g)).mpr (Or.inl ⟨g, hg, rfl⟩)⟩ :
      {z // z ∈ (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices})
      ∉ (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr).verts)
    (hodd_nbr' : ∀ u v : {z // z ∈
        (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices},
      (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr).Adj u v → u.1 = 2 * g' → v.1 % 2 = 1) :
    forkSwapSubgraph (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr)
      hg' hg hcol.symm hv0_not' hodd_nbr' = S := by
  let v₀ := forkEvenVert (T := T) (coreMap := forkCoreMap k a b sources raysA raysB) hg
  let v₁ := forkEvenVert (T := T) (coreMap := forkCoreMap k a b sources raysA raysB) hg'
  have hcomm : Equiv.swap v₁ v₀ = Equiv.swap v₀ v₁ := Equiv.swap_comm v₁ v₀
  ext u w
  · constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hcomm, Equiv.swap_apply_self]; exact hz
    · intro hu
      exact ⟨Equiv.swap v₀ v₁ u, ⟨u, hu, rfl⟩, by rw [hcomm, Equiv.swap_apply_self]⟩
  · change S.Adj (Equiv.swap v₀ v₁ (Equiv.swap v₁ v₀ u))
      (Equiv.swap v₀ v₁ (Equiv.swap v₁ v₀ w)) ↔ S.Adj u w
    rw [hcomm, Equiv.swap_apply_self, Equiv.swap_apply_self]

/-- In any rainbow `T`-copy `S`, `embOdd (forkParent idx)` has a UNIQUE even neighbour of colour
`forkSourceColor idx`, namely `2 * rainbow_crossTarget (forkParent idx) (sources[idx])`! -/
theorem forkInvalidAt_unique_x1 {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    {idx : ℕ} (hidx : idx < 2 * (2 * k * (2 * k)))
    {x₁ : S.verts} (hx₁_ev : x₁.1.1 % 2 = 0)
    (hx₁_col : lookupCol x.host x.colList (x₁.1.1 / 2) = forkSourceColor idx)
    (hx₁_adj : ∃ hp : S.verts, hp.1.1 = 2 * (forkParent hT hw idx hidx).1 + 1 ∧ S.coe.Adj x₁ hp) :
    x₁.1.1 = 2 * (rainbow_crossTarget hspec hIso hRain (forkParent hT hw idx hidx).2
      (forkParent_not_mem_C hT hw hidx) (forkSource_mem_C hw hidx)
      (forkParent_spec hT hw hidx).1.symm).1 := by
  rcases hx₁_adj with ⟨hp, hhp_val, hxp_adj⟩
  have hx₁_g : x₁.1.1 / 2 ∈ x.host.vertices := by
    rcases (quotientHost_mem_vertices_iff x₁.1.1).mp x₁.1.2 with ⟨g, hg, hgx⟩ | ⟨w, _, _, hwx⟩
    · rw [hgx, Nat.mul_div_right _ (by omega)]; exact hg
    · omega
  have hmul : 2 * (x₁.1.1 / 2) = x₁.1.1 := by omega
  have huniq1 :=
    (quotientRainbow_unique_crossEdge hspec hIso hRain (forkParent hT hw idx hidx).2
      (forkParent_not_mem_C hT hw hidx) (forkSource_mem_C hw hidx)
      (forkParent_spec hT hw hidx).1.symm).choose_spec.2
      ⟨x₁.1.1 / 2, hx₁_g⟩ ⟨hx₁_col.trans (forkSource_coreVal hw hspec hidx).symm,
        ⟨by rw [← hhp_val]; exact hp.1.2, by rw [hmul]; exact x₁.1.2, by
          have hp_pt : (⟨2 * (forkParent hT hw idx hidx).1 + 1,
              by rw [← hhp_val]; exact hp.1.2⟩ : {z // z ∈ _}) = hp.1 := Subtype.ext hhp_val.symm
          have hx_pt : (⟨2 * (x₁.1.1 / 2), by rw [hmul]; exact x₁.1.2⟩ : {z // z ∈ _}) = x₁.1 :=
            Subtype.ext hmul
          rw [hp_pt, hx_pt]; exact hxp_adj.symm⟩⟩
  have huniq2 :=
    (quotientRainbow_unique_crossEdge hspec hIso hRain (forkParent hT hw idx hidx).2
      (forkParent_not_mem_C hT hw hidx) (forkSource_mem_C hw hidx)
      (forkParent_spec hT hw hidx).1.symm).choose_spec.2
      (rainbow_crossTarget hspec hIso hRain (forkParent hT hw idx hidx).2
        (forkParent_not_mem_C hT hw hidx) (forkSource_mem_C hw hidx)
        (forkParent_spec hT hw hidx).1.symm)
      (rainbow_crossTarget_spec hspec hIso hRain (forkParent hT hw idx hidx).2
        (forkParent_not_mem_C hT hw hidx) (forkSource_mem_C hw hidx)
        (forkParent_spec hT hw hidx).1.symm)
  have hge := congrArg Subtype.val (huniq1.trans huniq2.symm)
  dsimp only at hge; omega

/-- `forkSwapSubgraph` preserves `ForkInvalidAt` for EVERY `idx < 2 * (2k)^2`! -/
theorem forkSwapSubgraph_invalidAt_iff {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB) {x : CpHomInstance}
    (S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph)
    {g g' : ℕ} (hg : g ∈ x.host.vertices) (hg' : g' ∈ x.host.vertices)
    (hcol : lookupCol x.host x.colList g' = lookupCol x.host x.colList g)
    (hv1_not : (⟨2 * g', (quotientHost_mem_vertices_iff (2 * g')).mpr (Or.inl ⟨g', hg', rfl⟩)⟩ :
      {z // z ∈ (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices})
      ∉ S.verts)
    (hodd_nbr : ∀ u v : {z // z ∈
        (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices},
      S.Adj u v → u.1 = 2 * g → v.1 % 2 = 1)
    (idx : ℕ) (hidx : idx < 2 * (2 * k * (2 * k))) :
    ForkInvalidAt hT hw (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr) idx hidx ↔
      ForkInvalidAt hT hw S idx hidx := by
  classical
  let v₀ := forkEvenVert (T := T) (coreMap := forkCoreMap k a b sources raysA raysB) hg
  let v₁ := forkEvenVert (T := T) (coreMap := forkCoreMap k a b sources raysA raysB) hg'
  let sw := Equiv.swap v₀ v₁
  let eIso := forkSwapSubgraph_iso S hg hg' hcol hv1_not hodd_nbr
  -- `eIso` preserves parity (`% 2`), colour (`lookupCol ... (u / 2)` for even vertices), AND fixes
  -- every odd vertex!
  have he_par : ∀ u : (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr).verts,
      (eIso u).1.1 % 2 = u.1.1 % 2 := fun u => by
    change (sw u.1).1 % 2 = u.1.1 % 2
    by_cases h0 : u.1 = v₀
    · rw [h0, Equiv.swap_apply_left]; dsimp only [v₀, v₁]; omega
    · by_cases h1 : u.1 = v₁
      · rw [h1, Equiv.swap_apply_right]; dsimp only [v₀, v₁]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have he_col : ∀ u : (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr).verts,
      u.1.1 % 2 = 0 →
      lookupCol x.host x.colList ((eIso u).1.1 / 2) = lookupCol x.host x.colList (u.1.1 / 2) := by
    intro u _
    change lookupCol x.host x.colList ((sw u.1).1 / 2) = lookupCol x.host x.colList (u.1.1 / 2)
    by_cases h0 : u.1 = v₀
    · rw [h0, Equiv.swap_apply_left]; dsimp only [v₀, v₁]
      rw [Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; exact hcol
    · by_cases h1 : u.1 = v₁
      · rw [h1, Equiv.swap_apply_right]; dsimp only [v₀, v₁]
        rw [Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; exact hcol.symm
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have he_odd : ∀ u : (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr).verts,
      u.1.1 % 2 = 1 → (eIso u).1.1 = u.1.1 := fun u hodd => by
    change (sw u.1).1 = u.1.1
    have h0 : u.1 ≠ v₀ := fun h => by rw [h] at hodd; dsimp only [v₀] at hodd; omega
    have h1 : u.1 ≠ v₁ := fun h => by rw [h] at hodd; dsimp only [v₁] at hodd; omega
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hcard :
      ((Finset.univ : Finset (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr).verts).filter
      (fun u => u.1.1 % 2 = 0 ∧
        lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx)).card =
      ((Finset.univ : Finset S.verts).filter (fun u =>
        u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx)).card := by
    refine Finset.card_bij (fun u _ => eIso u) ?_ (fun _ _ _ _ h => eIso.injective h) ?_
    · intro u hu
      have huf := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [he_par]; exact huf.1, by rw [he_col u huf.1]; exact huf.2⟩
    · intro z hz
      have hzf := (Finset.mem_filter.mp hz).2
      refine ⟨eIso.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        eIso.apply_symm_apply z⟩
      · rw [← he_par (eIso.symm z), eIso.apply_symm_apply]; exact hzf.1
      · have hev : (eIso.symm z).1.1 % 2 = 0 := by
          rw [← he_par (eIso.symm z), eIso.apply_symm_apply]; exact hzf.1
        rw [← he_col (eIso.symm z) hev, eIso.apply_symm_apply]; exact hzf.2
  unfold ForkInvalidAt
  have hcard' :
      ((@Finset.univ _ (Fintype.ofFinite _)).filter (fun u :
        (forkSwapSubgraph S hg hg' hcol hv1_not hodd_nbr).verts =>
        u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx)).card =
      ((@Finset.univ _ (Fintype.ofFinite _)).filter (fun u : S.verts =>
        u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx)).card := by
    convert hcard
  dsimp only
  rw [hcard']
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨x₁, hx1_ev, hx1_col, ⟨hp, hhp_val, hxp_adj⟩, hno_ev⟩
    refine ⟨eIso x₁, by rw [he_par]; exact hx1_ev, by rw [he_col x₁ hx1_ev]; exact hx1_col,
      ⟨eIso hp, by rw [he_odd hp (by omega)]; exact hhp_val, eIso.map_rel_iff.mpr hxp_adj⟩,
      fun w hw => ?_⟩
    have hw' := hno_ev (eIso.symm w) (eIso.map_rel_iff.mp (by rwa [eIso.apply_symm_apply]))
    rwa [← he_par (eIso.symm w), eIso.apply_symm_apply] at hw'
  · rintro ⟨x₁, hx1_ev, hx1_col, ⟨hp, hhp_val, hxp_adj⟩, hno_ev⟩
    have hx1'_ev : (eIso.symm x₁).1.1 % 2 = 0 := by
      rw [← he_par (eIso.symm x₁), eIso.apply_symm_apply]; exact hx1_ev
    refine ⟨eIso.symm x₁, hx1'_ev,
      by rw [← he_col (eIso.symm x₁) hx1'_ev, eIso.apply_symm_apply]; exact hx1_col,
      ⟨eIso.symm hp, ?_, eIso.symm.map_rel_iff.mpr hxp_adj⟩,
      fun w hw => ?_⟩
    · have hodd' : (eIso.symm hp).1.1 % 2 = 1 := by
        rw [← he_par (eIso.symm hp), eIso.apply_symm_apply]; omega
      rw [← he_odd (eIso.symm hp) hodd', eIso.apply_symm_apply]; exact hhp_val
    · have hw' := hno_ev (eIso w) (by
        have h1 := eIso.map_rel_iff.mpr hw
        rwa [eIso.apply_symm_apply] at h1)
      rwa [he_par] at hw'

private structure ForkSwapData {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    {x : CpHomInstance}
    (S : {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB),
      x)).2.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g T.induced) ∧
        (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S})
    (hInv : ForkInvalid hT hw S.1) where
  idx₀ : ℕ
  hidx₀ : idx₀ < 2 * (2 * k * (2 * k))
  g₁ : ℕ
  g₂ : ℕ
  g₁' : ℕ
  hg₁ : g₁ ∈ x.host.vertices
  hg₁' : g₁' ∈ x.host.vertices
  hcol : lookupCol x.host x.colList g₁' = lookupCol x.host x.colList g₁
  hv1_not : (⟨2 * g₁', (quotientHost_mem_vertices_iff (2 * g₁')).mpr (Or.inl ⟨g₁', hg₁', rfl⟩)⟩ :
    {z // z ∈ (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.vertices})
    ∉ S.1.verts
  hodd_nbr : ∀ u v : {z // z ∈ (quotientHost ((T, forkCoreMap k a b sources raysA raysB),
      x)).2.toGraph.vertices}, S.1.Adj u v → u.1 = 2 * g₁ → v.1 % 2 = 1
  hidx_inv : ForkInvalidAt hT hw S.1 idx₀ hidx₀
  hidx_min : ∀ j (hj : j < 2 * (2 * k * (2 * k))), ForkInvalidAt hT hw S.1 j hj → idx₀ ≤ j
  hg1_ct : g₁ = (rainbow_crossTarget hspec S.2.1 S.2.2 (forkParent hT hw idx₀ hidx₀).2
    (forkParent_not_mem_C hT hw hidx₀) (forkSource_mem_C hw hidx₀)
    (forkParent_spec hT hw hidx₀).1.symm).1
  hF_iff : ∀ u : S.1.verts, u.1.1 % 2 = 0 ∧
    lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx₀ ↔
      u.1.1 = 2 * g₁ ∨ u.1.1 = 2 * g₂
  hg1_ne_g2 : g₁ ≠ g₂
  hg1'_eq : g₁' = pairInEvenList
    ((x.host.distinctVertices.filter
      (fun g => decide (lookupCol x.host x.colList g = forkSourceColor idx₀))).filter
      (fun g => decide (g ≠ g₂))) g₁

/-- **Lemma `lem:blah`** (`arXiv:2301.01696`, Section 4.3, `main.tex:1676`):
When every colour class in `x.host` has ODD cardinality, there is an explicit fixed-point-free
involution on the set of all INVALID rainbow `T`-copies in `quotientHost`! -/
theorem lem_blah {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    {x : CpHomInstance}
    (hodd : ∀ c ∈ (forkQ k a b).vertices,
      Odd ((x.host.distinctVertices.filter
        (fun g => decide (lookupCol x.host x.colList g = c))).length)) :
    let Inv := {S : {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB),
      x)).2.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g T.induced) ∧
        (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S} //
        ForkInvalid hT hw S.1}
    ∃ ι : Inv → Inv, Function.Involutive ι ∧ ∀ S, ι S ≠ S := by
  classical
  let coreMap := forkCoreMap k a b sources raysA raysB
  let H := (quotientHost ((T, coreMap), x)).2
  let Inv := {S : {S : H.toGraph.induced.Subgraph //
      Nonempty (S.coe ≃g T.induced) ∧ H.IsRainbow S} // ForkInvalid hT hw S.1}
  have hdata : ∀ S : Inv, Nonempty (ForkSwapData hT hw hspec S.1 S.2) := by
    intro S
    let idx₀ := Nat.find S.2
    have hspec₀ := Nat.find_spec S.2
    obtain ⟨hidx₀, hinv₀⟩ := hspec₀
    have hmin₀ : ∀ j (hj : j < 2 * (2 * k * (2 * k))), ForkInvalidAt hT hw S.1.1 j hj →
        idx₀ ≤ j := fun j hj h => Nat.find_min' S.2 ⟨hj, h⟩
    have ⟨hcard2, x₁, hx1_ev, hx1_col, hx1_adj, hx1_noev⟩ := hinv₀
    set c₀ := forkSourceColor idx₀
    have hg1_eq : x₁.1.1 = 2 * (rainbow_crossTarget hspec S.1.2.1 S.1.2.2
        (forkParent hT hw idx₀ hidx₀).2 (forkParent_not_mem_C hT hw hidx₀)
        (forkSource_mem_C hw hidx₀) (forkParent_spec hT hw hidx₀).1.symm).1 :=
      forkInvalidAt_unique_x1 hT hw hspec S.1.2.1 S.1.2.2 hidx₀ hx1_ev hx1_col hx1_adj
    set g₁ := (rainbow_crossTarget hspec S.1.2.1 S.1.2.2
      (forkParent hT hw idx₀ hidx₀).2 (forkParent_not_mem_C hT hw hidx₀)
      (forkSource_mem_C hw hidx₀) (forkParent_spec hT hw hidx₀).1.symm).1
    have hg₁ : g₁ ∈ x.host.vertices :=
      (rainbow_crossTarget hspec S.1.2.1 S.1.2.2 (forkParent hT hw idx₀ hidx₀).2
        (forkParent_not_mem_C hT hw hidx₀) (forkSource_mem_C hw hidx₀)
        (forkParent_spec hT hw hidx₀).1.symm).2
    have hg₁_col : lookupCol x.host x.colList g₁ = c₀ := by
      have := (rainbow_crossTarget_spec hspec S.1.2.1 S.1.2.2 (forkParent hT hw idx₀ hidx₀).2
        (forkParent_not_mem_C hT hw hidx₀) (forkSource_mem_C hw hidx₀)
        (forkParent_spec hT hw hidx₀).1.symm).1
      exact this.trans (forkSource_coreVal hw hspec hidx₀)
    let F : Finset S.1.1.verts := Finset.univ.filter fun u =>
      u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = c₀
    have hx1_F : x₁ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1_ev, hx1_col⟩
    have hF_er : (F.erase x₁).card = 1 := by
      rw [Finset.card_erase_of_mem hx1_F]; change F.card - 1 = 1
      have : F.card = 2 := by convert hcard2
      omega
    rcases Finset.card_eq_one.mp hF_er with ⟨x₂, hx2_eq⟩
    have hx2_F : x₂ ∈ F := by
      have : x₂ ∈ F.erase x₁ := by rw [hx2_eq]; exact Finset.mem_singleton_self x₂
      exact (Finset.mem_erase.mp this).2
    have hx2_ne : x₂ ≠ x₁ := by
      have : x₂ ∈ F.erase x₁ := by rw [hx2_eq]; exact Finset.mem_singleton_self x₂
      exact (Finset.mem_erase.mp this).1
    have hx2_ev : x₂.1.1 % 2 = 0 := (Finset.mem_filter.mp hx2_F).2.1
    have hx2_col : lookupCol x.host x.colList (x₂.1.1 / 2) = c₀ := (Finset.mem_filter.mp hx2_F).2.2
    set g₂ := x₂.1.1 / 2
    have hg₂_eq : x₂.1.1 = 2 * g₂ := by omega
    have hg₂ : g₂ ∈ x.host.vertices := by
      rcases (quotientHost_mem_vertices_iff x₂.1.1).mp x₂.1.2 with
        ⟨g, hg, hgx⟩ | ⟨w, _, _, hwx⟩
      · have : g₂ = g := by omega
        rwa [this]
      · omega
    have hg1_ne_g2 : g₁ ≠ g₂ := fun h => hx2_ne (Subtype.ext (Subtype.ext (by omega)))
    have hF_iff : ∀ u : S.1.1.verts, u.1.1 % 2 = 0 ∧
        lookupCol x.host x.colList (u.1.1 / 2) = c₀ ↔ u.1.1 = 2 * g₁ ∨ u.1.1 = 2 * g₂ := by
      intro u
      constructor
      · intro hu
        have huF : u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1, hu.2⟩
        by_cases hux : u = x₁
        · left; rw [hux, hg1_eq]
        · right
          have : u ∈ F.erase x₁ := Finset.mem_erase.mpr ⟨hux, huF⟩
          rw [hx2_eq, Finset.mem_singleton] at this
          rw [this, hg₂_eq]
      · rintro (h1 | h2)
        · have : u = x₁ := Subtype.ext (Subtype.ext (h1.trans hg1_eq.symm))
          rw [this]; exact ⟨hx1_ev, hx1_col⟩
        · have : u = x₂ := Subtype.ext (Subtype.ext (h2.trans hg₂_eq.symm))
          rw [this]; exact ⟨hx2_ev, hx2_col⟩
    let L0 := x.host.distinctVertices.filter fun g => decide (lookupCol x.host x.colList g = c₀)
    let L := L0.filter fun g => decide (g ≠ g₂)
    have hL0_nd : L0.Nodup := (Graph.nodup_distinctVertices x.host).filter _
    have hL_nd : L.Nodup := hL0_nd.filter _
    have hL0_odd : Odd L0.length := hodd c₀ (forkSourceColor_mem_Q hw.hk hidx₀)
    have hg2_L0 : g₂ ∈ L0 := List.mem_filter.mpr
      ⟨Graph.mem_distinctVertices.mpr hg₂, decide_eq_true_eq.mpr hx2_col⟩
    have hg1_L : g₁ ∈ L := List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr hg₁,
        decide_eq_true_eq.mpr hg₁_col⟩,
       decide_eq_true_eq.mpr hg1_ne_g2⟩
    have hL_even : Even L.length := by
      have hlen : L.length + 1 = L0.length := by
        have h1 := List.toFinset_card_of_nodup hL_nd
        have h2 := List.toFinset_card_of_nodup hL0_nd
        have heq_fs : L.toFinset = L0.toFinset.erase g₂ := by
          ext z; simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
            Finset.mem_erase]; tauto
        rw [← h1, heq_fs, Finset.card_erase_of_mem (List.mem_toFinset.mpr hg2_L0), h2]
        have hpos : 0 < L0.length := List.length_pos_of_mem hg2_L0
        omega
      rcases hL0_odd with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    let g₁' := pairInEvenList L g₁
    have hg1'_L : g₁' ∈ L := pairInEvenList_mem hL_even hg1_L
    have hg1'_ne : g₁' ≠ g₁ := pairInEvenList_ne hL_nd hL_even hg1_L
    have hg1'_sp := List.mem_filter.mp hg1'_L
    have hg1'_L0 := List.mem_filter.mp hg1'_sp.1
    have hg₁' : g₁' ∈ x.host.vertices := Graph.mem_distinctVertices.mp hg1'_L0.1
    have hg₁'_col : lookupCol x.host x.colList g₁' = c₀ := decide_eq_true_eq.mp hg1'_L0.2
    have hg₁'_ne_g2 : g₁' ≠ g₂ := decide_eq_true_eq.mp hg1'_sp.2
    have hv1_not : (⟨2 * g₁', (quotientHost_mem_vertices_iff (2 * g₁')).mpr
        (Or.inl ⟨g₁', hg₁', rfl⟩)⟩ : {z // z ∈ H.toGraph.vertices}) ∉ S.1.1.verts := by
      intro hm
      let u : S.1.1.verts := ⟨⟨2 * g₁', _⟩, hm⟩
      have huF : u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = c₀ := by
        refine ⟨by dsimp only [u]; omega, ?_⟩
        dsimp only [u]; rw [Nat.mul_div_right _ (by omega)]; exact hg₁'_col
      rcases (hF_iff u).mp huF with h1 | h2
      · dsimp only [u] at h1; exact hg1'_ne (by omega)
      · dsimp only [u] at h2; exact hg₁'_ne_g2 (by omega)
    have hodd_nbr : ∀ u v : {z // z ∈ H.toGraph.vertices},
        S.1.1.Adj u v → u.1 = 2 * g₁ → v.1 % 2 = 1 := by
      intro u v huv hu_eq
      have hu_x1 : (⟨u, S.1.1.edge_vert huv⟩ : S.1.1.verts) = x₁ :=
        Subtype.ext (Subtype.ext (hu_eq.trans hg1_eq.symm))
      exact hx1_noev ⟨v, S.1.1.edge_vert huv.symm⟩ (by rw [← hu_x1]; exact huv)
    exact ⟨⟨idx₀, hidx₀, g₁, g₂, g₁', hg₁, hg₁', hg₁'_col.trans hg₁_col.symm, hv1_not, hodd_nbr,
      hinv₀, hmin₀, rfl, hF_iff, hg1_ne_g2, rfl⟩⟩
  let getData (S : Inv) : ForkSwapData hT hw hspec S.1 S.2 := Classical.choice (hdata S)
  let ι : Inv → Inv := fun S =>
    let d := getData S
    let S' := forkSwapSubgraph S.1.1 d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr
    ⟨⟨S', ⟨(forkSwapSubgraph_iso S.1.1 d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr).trans
        S.1.2.1.some⟩,
      forkSwapSubgraph_rainbow S.1.1 d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr S.1.2.2⟩,
      by
        rcases S.2 with ⟨j, hj, hinv⟩
        exact ⟨j, hj, (forkSwapSubgraph_invalidAt_iff hT hw S.1.1
          d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr j hj).mpr hinv⟩⟩
  refine ⟨ι, ?_, ?_⟩
  · -- Involutivity: `ι (ι S) = S`!
    intro S
    generalize hS' : ι S = S'
    set d := getData S
    set d' := getData S'
    have hS'_val : S'.1.1 = forkSwapSubgraph S.1.1 d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr := by
      rw [← hS']
    -- Step 1: `d'.idx₀ = d.idx₀` (since `ForkInvalidAt` is identical on `S'` and `S`!).
    have hidx_eq : d'.idx₀ = d.idx₀ := by
      apply le_antisymm
      · exact d'.hidx_min d.idx₀ d.hidx₀ (by
          rw [hS'_val]
          exact (forkSwapSubgraph_invalidAt_iff hT hw S.1.1
            d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr d.idx₀ d.hidx₀).mpr d.hidx_inv)
      · exact d.hidx_min d'.idx₀ d'.hidx₀ (by
          have h := d'.hidx_inv
          rw [hS'_val] at h
          exact (forkSwapSubgraph_invalidAt_iff hT hw S.1.1
            d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr d'.idx₀ d'.hidx₀).mp h)
    -- Step 2: `d'.g₁ = d.g₁'`.
    have hg1b_eq : d'.g₁ = d.g₁' := by
      have hctS := rainbow_crossTarget_spec hspec S.1.2.1 S.1.2.2
        (forkParent hT hw d.idx₀ d.hidx₀).2 (forkParent_not_mem_C hT hw d.hidx₀)
        (forkSource_mem_C hw d.hidx₀) (forkParent_spec hT hw d.hidx₀).1.symm
      have hp_adj_S : S.1.1.Adj ⟨2 * (forkParent hT hw d.idx₀ d.hidx₀).1 + 1, hctS.2.choose⟩
          ⟨2 * d.g₁, by rw [d.hg1_ct]; exact hctS.2.choose_spec.choose⟩ := by
        have h1 : (⟨2 * d.g₁, by rw [d.hg1_ct]; exact hctS.2.choose_spec.choose⟩ :
            {z // z ∈ H.toGraph.vertices}) =
            ⟨2 * (rainbow_crossTarget hspec S.1.2.1 S.1.2.2
              (forkParent hT hw d.idx₀ d.hidx₀).2 (forkParent_not_mem_C hT hw d.hidx₀)
              (forkSource_mem_C hw d.hidx₀) (forkParent_spec hT hw d.hidx₀).1.symm).1,
              hctS.2.choose_spec.choose⟩ := Subtype.ext (congrArg (2 * ·) d.hg1_ct)
        rw [h1]; exact hctS.2.choose_spec.choose_spec
      let v₀ : {z // z ∈ H.toGraph.vertices} :=
        ⟨2 * d.g₁, (quotientHost_mem_vertices_iff (2 * d.g₁)).mpr (Or.inl ⟨d.g₁, d.hg₁, rfl⟩)⟩
      let v₁ : {z // z ∈ H.toGraph.vertices} :=
        ⟨2 * d.g₁', (quotientHost_mem_vertices_iff (2 * d.g₁')).mpr (Or.inl ⟨d.g₁', d.hg₁', rfl⟩)⟩
      let vp : {z // z ∈ H.toGraph.vertices} :=
        ⟨2 * (forkParent hT hw d.idx₀ d.hidx₀).1 + 1, hctS.2.choose⟩
      have hvp_ne0 : vp ≠ v₀ := fun h => by
        have := congrArg Subtype.val h; dsimp only [vp, v₀] at this; omega
      have hvp_ne1 : vp ≠ v₁ := fun h => by
        have := congrArg Subtype.val h; dsimp only [vp, v₁] at this; omega
      have hp_adj_S' : S'.1.1.Adj vp v₁ := by
        rw [hS'_val]
        change S.1.1.Adj (Equiv.swap v₀ v₁ vp) (Equiv.swap v₀ v₁ v₁)
        rw [Equiv.swap_apply_of_ne_of_ne hvp_ne0 hvp_ne1, Equiv.swap_apply_right]
        exact hp_adj_S
      have hcol_g1' : lookupCol x.host x.colList d.g₁' = forkSourceColor d.idx₀ := by
        rw [d.hcol, d.hg1_ct]
        exact hctS.1.trans (forkSource_coreVal hw hspec d.hidx₀)
      have hx1_eq := forkInvalidAt_unique_x1 hT hw hspec S'.1.2.1 S'.1.2.2 d.hidx₀
        (x₁ := ⟨v₁, S'.1.1.edge_vert hp_adj_S'.symm⟩) (by dsimp only [v₁]; omega)
        (by dsimp only [v₁]; rw [Nat.mul_div_right _ (by omega)]; exact hcol_g1')
        ⟨⟨vp, S'.1.1.edge_vert hp_adj_S'⟩, rfl, hp_adj_S'.symm⟩
      have hgb_aux : ∀ (i : ℕ) (hi : i < 2 * (2 * k * (2 * k))), i = d.idx₀ →
          d'.g₁ = (rainbow_crossTarget hspec S'.1.2.1 S'.1.2.2
            (forkParent hT hw i hi).2 (forkParent_not_mem_C hT hw hi)
            (forkSource_mem_C hw hi) (forkParent_spec hT hw hi).1.symm).1 →
          d'.g₁ = (rainbow_crossTarget hspec S'.1.2.1 S'.1.2.2
            (forkParent hT hw d.idx₀ d.hidx₀).2 (forkParent_not_mem_C hT hw d.hidx₀)
            (forkSource_mem_C hw d.hidx₀) (forkParent_spec hT hw d.hidx₀).1.symm).1 := by
        rintro _ _ rfl h; exact h
      have hgb := hgb_aux d'.idx₀ d'.hidx₀ hidx_eq d'.hg1_ct
      dsimp only [v₁] at hx1_eq; omega
    -- Step 3: `d'.g₂ = d.g₂`.
    have hg2_in_S : ∃ u : S.1.1.verts, u.1.1 = 2 * d.g₂ := by
      have hcard2 := d.hidx_inv.1
      let F : Finset S.1.1.verts := Finset.univ.filter fun u =>
        u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor d.idx₀
      have hF2 : F.card = 2 := by convert hcard2
      by_contra hno
      have hsub : F.image (fun u : S.1.1.verts => u.1.1) ⊆ {2 * d.g₁} := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
        rcases (d.hF_iff u).mp (Finset.mem_filter.mp hu).2 with h1 | h2
        · exact Finset.mem_singleton.mpr h1
        · exact absurd ⟨u, h2⟩ hno
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Subtype.ext h)),
        Finset.card_singleton, hF2] at hle
      omega
    have hg2b_eq : d'.g₂ = d.g₂ := by
      rcases hg2_in_S with ⟨u₂, hu2_val⟩
      let v₀ : {z // z ∈ H.toGraph.vertices} :=
        ⟨2 * d.g₁, (quotientHost_mem_vertices_iff (2 * d.g₁)).mpr (Or.inl ⟨d.g₁, d.hg₁, rfl⟩)⟩
      let v₁ : {z // z ∈ H.toGraph.vertices} :=
        ⟨2 * d.g₁', (quotientHost_mem_vertices_iff (2 * d.g₁')).mpr (Or.inl ⟨d.g₁', d.hg₁', rfl⟩)⟩
      have hu2_ne0 : u₂.1 ≠ v₀ := fun h =>
        d.hg1_ne_g2 (by have := congrArg Subtype.val h; dsimp only [v₀] at this; omega)
      have hu2_ne1 : u₂.1 ≠ v₁ := fun h => by
        have hm := u₂.2; rw [h] at hm; exact d.hv1_not hm
      have hu2_in_S' : u₂.1 ∈ S'.1.1.verts := by
        rw [hS'_val]; exact ⟨u₂.1, u₂.2, Equiv.swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1⟩
      have hu2_col : u₂.1.1 % 2 = 0 ∧
          lookupCol x.host x.colList (u₂.1.1 / 2) = forkSourceColor d.idx₀ :=
        (d.hF_iff u₂).mpr (Or.inr hu2_val)
      have hu2_in' := (d'.hF_iff ⟨u₂.1, hu2_in_S'⟩).mp
        ⟨hu2_col.1, by rw [hidx_eq]; exact hu2_col.2⟩
      rcases hu2_in' with h1 | h2
      · exfalso
        dsimp only at h1
        rw [hg1b_eq] at h1
        exact hu2_ne1 (Subtype.ext (by dsimp only [v₁]; exact h1))
      · dsimp only at h2; omega
    -- Step 4: `d'.g₁' = d.g₁` by `pairInEvenList_invol`!
    have hg1'b_eq : d'.g₁' = d.g₁ := by
      rw [d'.hg1'_eq, hidx_eq, hg2b_eq, hg1b_eq, d.hg1'_eq]
      let L0 := x.host.distinctVertices.filter fun g =>
        decide (lookupCol x.host x.colList g = forkSourceColor d.idx₀)
      let L := L0.filter fun g => decide (g ≠ d.g₂)
      have hL0_nd : L0.Nodup := (Graph.nodup_distinctVertices x.host).filter _
      have hL_nd : L.Nodup := hL0_nd.filter _
      have hL0_odd : Odd L0.length := hodd _ (forkSourceColor_mem_Q hw.hk d.hidx₀)
      have hctS := rainbow_crossTarget_spec hspec S.1.2.1 S.1.2.2
        (forkParent hT hw d.idx₀ d.hidx₀).2 (forkParent_not_mem_C hT hw d.hidx₀)
        (forkSource_mem_C hw d.hidx₀) (forkParent_spec hT hw d.hidx₀).1.symm
      have hg1_col : lookupCol x.host x.colList d.g₁ = forkSourceColor d.idx₀ := by
        rw [d.hg1_ct]; exact hctS.1.trans (forkSource_coreVal hw hspec d.hidx₀)
      have hg1_L : d.g₁ ∈ L := List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr d.hg₁,
          decide_eq_true_eq.mpr hg1_col⟩,
         decide_eq_true_eq.mpr d.hg1_ne_g2⟩
      have hg2_L0 : d.g₂ ∈ L0 := by
        rcases hg2_in_S with ⟨u₂, hu2_val⟩
        have hu2_col := ((d.hF_iff u₂).mpr (Or.inr hu2_val)).2
        rw [hu2_val, Nat.mul_div_right _ (by omega)] at hu2_col
        have hg₂V : d.g₂ ∈ x.host.vertices := by
          rcases (quotientHost_mem_vertices_iff u₂.1.1).mp u₂.1.2 with
            ⟨g, hg, hgx⟩ | ⟨w, _, _, hwx⟩
          · have : d.g₂ = g := by omega
            rwa [this]
          · omega
        exact List.mem_filter.mpr
          ⟨Graph.mem_distinctVertices.mpr hg₂V, decide_eq_true_eq.mpr hu2_col⟩
      have hL_even : Even L.length := by
        have hlen : L.length + 1 = L0.length := by
          have h1 := List.toFinset_card_of_nodup hL_nd
          have h2 := List.toFinset_card_of_nodup hL0_nd
          have heq_fs : L.toFinset = L0.toFinset.erase d.g₂ := by
            ext z; simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
              Finset.mem_erase]; tauto
          rw [← h1, heq_fs, Finset.card_erase_of_mem (List.mem_toFinset.mpr hg2_L0), h2]
          have hpos : 0 < L0.length := List.length_pos_of_mem hg2_L0
          omega
        rcases hL0_odd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      exact pairInEvenList_invol hL_nd hL_even hg1_L
    -- Step 5: `ι S' = S` by `forkSwapSubgraph_swap_back`!
    apply Subtype.ext; apply Subtype.ext
    change forkSwapSubgraph S'.1.1 d'.hg₁ d'.hg₁' d'.hcol d'.hv1_not d'.hodd_nbr = S.1.1
    have hsubst : ∀ (S₁ : H.toGraph.induced.Subgraph)
        (hS₁ : S₁ = forkSwapSubgraph S.1.1 d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr)
        {a b : ℕ} (ha : a = d.g₁') (hb : b = d.g₁)
        (haV : a ∈ x.host.vertices) (hbV : b ∈ x.host.vertices)
        (hc : lookupCol x.host x.colList b = lookupCol x.host x.colList a)
        (hn : (⟨2 * b, (quotientHost_mem_vertices_iff (2 * b)).mpr
            (Or.inl ⟨b, hbV, rfl⟩)⟩ : {z // z ∈ H.toGraph.vertices}) ∉ S₁.verts)
        (ho : ∀ u v : {z // z ∈ H.toGraph.vertices}, S₁.Adj u v → u.1 = 2 * a → v.1 % 2 = 1),
        forkSwapSubgraph S₁ haV hbV hc hn ho = S.1.1 := by
      intro S₁ hS₁ a b ha hb haV hbV hc hn ho
      subst hS₁ ha hb
      exact forkSwapSubgraph_swap_back S.1.1 d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr hn ho
    exact hsubst S'.1.1 hS'_val hg1b_eq hg1'b_eq d'.hg₁ d'.hg₁' d'.hcol d'.hv1_not d'.hodd_nbr
  · -- Fixed-point-free: `ι S ≠ S`!
    intro S heq
    set d := getData S
    have hS_eq : forkSwapSubgraph S.1.1 d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr = S.1.1 :=
      congrArg (fun Z : Inv => Z.1.1) heq
    have hctS := (rainbow_crossTarget_spec hspec S.1.2.1 S.1.2.2 (forkParent hT hw d.idx₀ d.hidx₀).2
      (forkParent_not_mem_C hT hw d.hidx₀) (forkSource_mem_C hw d.hidx₀)
      (forkParent_spec hT hw d.hidx₀).1.symm).2
    let v₀ : {z // z ∈ H.toGraph.vertices} :=
      ⟨2 * d.g₁, (quotientHost_mem_vertices_iff (2 * d.g₁)).mpr (Or.inl ⟨d.g₁, d.hg₁, rfl⟩)⟩
    let v₁ : {z // z ∈ H.toGraph.vertices} :=
      ⟨2 * d.g₁', (quotientHost_mem_vertices_iff (2 * d.g₁')).mpr (Or.inl ⟨d.g₁', d.hg₁', rfl⟩)⟩
    have hv0_in : v₀ ∈ S.1.1.verts := by
      have h1 : (⟨2 * (rainbow_crossTarget hspec S.1.2.1 S.1.2.2
          (forkParent hT hw d.idx₀ d.hidx₀).2 (forkParent_not_mem_C hT hw d.hidx₀)
          (forkSource_mem_C hw d.hidx₀) (forkParent_spec hT hw d.hidx₀).1.symm).1,
          hctS.choose_spec.choose⟩ : {z // z ∈ H.toGraph.vertices}) = v₀ :=
        Subtype.ext (by dsimp only [v₀]; rw [d.hg1_ct])
      rw [← h1]
      exact S.1.1.edge_vert hctS.choose_spec.choose_spec.symm
    have hv1_in : v₁ ∈ (forkSwapSubgraph S.1.1 d.hg₁ d.hg₁' d.hcol d.hv1_not d.hodd_nbr).verts :=
      ⟨v₀, hv0_in, Equiv.swap_apply_left v₀ v₁⟩
    rw [hS_eq] at hv1_in
    exact d.hv1_not hv1_in

end ForkInvalidInvolution

end Papers.arxiv_2301_01696
