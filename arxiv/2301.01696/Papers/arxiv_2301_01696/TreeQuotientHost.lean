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

public import Papers.arxiv_2301_01696.TreeQuotientHostDef

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Unified Core-Substitution Reverse Structure and Counting Corollaries (Section 4)

This module proves the reverse extraction and counting corollaries for `quotientHost`, shared by
`TreeCaseH`, `TreeCaseStar`, and `TreeCaseFork` of Goldberg and Roth (`arXiv:2301.01696`):

1. Every rainbow `T`-copy `S` in `quotientHost ((T, coreMap), x)` has a unique edge per colour of
   `canonicalEdges T`, yielding `rainbow_coreEndpt`, `rainbow_crossTarget`, and
   `rainbow_inducedFracture S : Fracture Q.induced`.
2. `quotientRainbow_crossTarget_is_coreEndpt`: whenever `rainbow_inducedFracture S = coreFracture`,
   every cross edge attaches to the core endpoint of some `y' ∈ C` with `γ(y') = γ(y)` (hence
   automatically to `y` whenever `y` is the unique `γ`-preimage).
3. `quotientRainbow_mem_range_iff`: exact characterization of `Set.range quotientForwardMap`.
4. `quotientHost_rainbow_card_eq` (exact bijection, for `TreeCaseH` and `TreeCaseStar`) and
   `quotientHost_rainbow_odd_iff_of_involution` (mod-2 involution, for `TreeCaseFork`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity

/-! ### 5. Reverse Structure of Rainbow Copies and Induced Fracture -/

section ReverseStructure

variable {T Q : Graph} {coreMap : List (ℕ × ℕ)} {x : CpHomInstance}

/-- In any rainbow `T`-copy `S` inside `quotientHost`, every colour `c < (canonicalEdges T).length`
occurs on a unique undirected edge of `S`. -/
theorem quotientRainbow_unique_edge_of_color (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S) :
    ∀ {c : ℕ}, c < (canonicalEdges T).length →
      ∃! s : S.coe.edgeSet, ∃ u v : S.verts,
        s.1 = s(u, v) ∧ (quotientHost ((T, coreMap), x)).2.HasEdgeColor u.1.1 v.1.1 c := by
  classical
  let H := (quotientHost ((T, coreMap), x)).2
  have hdisj := quotientHost_isColorDisjoint (x := x) hspec
  have hedge_col : ∀ s : S.coe.edgeSet,
      ∃! c : ℕ, c < (canonicalEdges T).length ∧
        ∃ u v : S.verts, s.1 = s(u, v) ∧ H.HasEdgeColor u.1.1 v.1.1 c := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have hadj : H.toGraph.induced.Adj u.1 v.1 := S.adj_sub hs
      have hmem := hadj.2
      simp only [H, quotientHost_def, EdgeColHost.toGraph_def, List.nil_append,
        List.mem_map] at hmem
      have hex : ∃ c, H.HasEdgeColor u.1.1 v.1.1 c := by
        rcases hmem with ⟨⟨ed, c⟩, hmc, hed⟩ | ⟨⟨ed, c⟩, hmc, hed⟩
        · exact ⟨c, Or.inl (by change ed = (u.1.1, v.1.1) at hed; rwa [← hed])⟩
        · exact ⟨c, Or.inr (by change ed = (v.1.1, u.1.1) at hed; rwa [← hed])⟩
      rcases hex with ⟨c, hc⟩
      have hclt : c < (canonicalEdges T).length := by
        rcases hc with h | h <;> exact hdisj.1 _ h
      refine ⟨c, ⟨hclt, u, v, rfl, hc⟩, ?_⟩
      rintro c' ⟨_, u', v', hse, hc'⟩
      rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj.2.2 _ _ _ _ hc' hc
      · exact hdisj.2.2 _ _ _ _ (Or.symm hc') hc
  let colOf : S.coe.edgeSet → Fin (canonicalEdges T).length :=
    fun s => ⟨(hedge_col s).choose, (hedge_col s).choose_spec.1.1⟩
  have hsurj : Function.Surjective colOf := by
    intro ⟨c, hc⟩
    obtain ⟨u, v, huv, hcol⟩ := hRain ⟨c, hc⟩
    let s : S.coe.edgeSet := ⟨s(⟨u, S.edge_vert huv⟩, ⟨v, S.edge_vert huv.symm⟩), huv⟩
    refine ⟨s, Fin.ext ?_⟩
    exact ((hedge_col s).choose_spec.2 c ⟨hc, _, _, rfl, hcol⟩).symm
  have hcard_eq : Fintype.card S.coe.edgeSet = Fintype.card (Fin (canonicalEdges T).length) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, canonicalEdges_length_eq_card_edgeSet]
    exact Nat.card_congr hIso.some.mapEdgeSet
  have hbij : Function.Bijective colOf :=
    (Fintype.bijective_iff_surjective_and_card colOf).mpr ⟨hsurj, hcard_eq⟩
  intro c hc
  obtain ⟨s, hs⟩ := hbij.2 ⟨c, hc⟩
  refine ⟨s, ?_, ?_⟩
  · have hsp := (hedge_col s).choose_spec.1.2
    rwa [show (hedge_col s).choose = c from congrArg Fin.val hs] at hsp
  · intro s' hs'
    apply hbij.1
    rw [hs]
    apply Fin.ext
    exact ((hedge_col s').choose_spec.2 c ⟨hc, hs'⟩).symm

/-- Every edge `{u, v}` of `S` has a canonical `T`-edge `e ∈ canonicalEdges T` whose colour class
contains `{u, v}`. -/
theorem quotientRainbow_edge_has_color
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    {u v : {w // w ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices}}
    (hadj : S.Adj u v) :
    ∃ e ∈ canonicalEdges T,
      (quotientHost ((T, coreMap), x)).2.HasEdgeColor u.1 v.1 ((canonicalEdges T).idxOf e) := by
  have hmem := (S.adj_sub hadj).2
  simp only [quotientHost_def, EdgeColHost.toGraph_def, List.nil_append, List.mem_map] at hmem
  have hex : ∃ c, (quotientHost ((T, coreMap), x)).2.HasEdgeColor u.1 v.1 c := by
    rcases hmem with ⟨⟨ed, c⟩, hmc, hed⟩ | ⟨⟨ed, c⟩, hmc, hed⟩
    · exact ⟨c, Or.inl (by change ed = (u.1, v.1) at hed; rwa [← hed])⟩
    · exact ⟨c, Or.inr (by change ed = (v.1, u.1) at hed; rwa [← hed])⟩
  rcases hex with ⟨c, hc⟩
  have hc' := hc
  rw [quotientHost_hasEdgeColor_iff] at hc'
  rcases hc' with ⟨e, he, rfl, _⟩
  exact ⟨e, he, hc⟩

/-- For every core edge `(u, v)` (`u, v ∈ C`, `T.Adj u v`), a rainbow `T`-copy `S` contains a unique
directed host edge `(g_u, g_v)` with `c(g_u) = γ(u)` and `c(g_v) = γ(v)` whose image
`(2 * g_u, 2 * g_v)` is an edge of `S` of colour `ordPair u v`. -/
theorem quotientRainbow_unique_coreEdge (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    {u v : ℕ} (hu : u ∈ coreVerts coreMap) (hv : v ∈ coreVerts coreMap)
    (huv : T.toSimpleGraph.Adj u v) :
    ∃! p : {g // g ∈ x.host.vertices} × {g // g ∈ x.host.vertices},
      lookupCol x.host x.colList p.1.1 = coreVal coreMap u ∧
      lookupCol x.host x.colList p.2.1 = coreVal coreMap v ∧
      x.host.toSimpleGraph.Adj p.1.1 p.2.1 ∧
      ∃ hp1 hp2, S.Adj ⟨2 * p.1.1, hp1⟩ ⟨2 * p.2.1, hp2⟩ := by
  have hne : u ≠ v := T.toSimpleGraph.ne_of_adj huv
  have he_mem : ordPair u v ∈ canonicalEdges T := by
    refine (mem_canonicalEdges_iff T _).mpr ⟨ordPair_fst_lt_snd hne, ?_, ?_, ?_⟩
    · simp only [ordPair_def]
      split_ifs <;> [exact hspec.core_sub_T u hu; exact hspec.core_sub_T v hv]
    · simp only [ordPair_def]
      split_ifs <;> [exact hspec.core_sub_T v hv; exact hspec.core_sub_T u hu]
    · simp only [ordPair_def]; split_ifs <;> [exact huv; exact huv.symm]
  have hc_lt : (canonicalEdges T).idxOf (ordPair u v) < (canonicalEdges T).length :=
    List.idxOf_lt_length_of_mem he_mem
  have hqne : coreVal coreMap u ≠ coreVal coreMap v :=
    Q.toSimpleGraph.ne_of_adj (hspec.edge_maps u v hu hv huv)
  obtain ⟨⟨s, hs⟩, ⟨a, b, hsa, hcol⟩, hsu⟩ :=
    quotientRainbow_unique_edge_of_color hspec hIso hRain hc_lt
  have hcol' := hcol
  rw [quotientHost_hasEdgeColor_iff] at hcol'
  rcases hcol' with ⟨e', he', hidx', hcase⟩
  have he'_eq : e' = ordPair u v := by
    have h1 := List.getElem_idxOf hc_lt
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem he')
    rw [← h1, ← h2]
    congr 1; exact hidx'.symm
  subst he'_eq
  have h1c : (ordPair u v).1 ∈ coreVerts coreMap := by
    simp only [ordPair_def]; split_ifs <;> assumption
  have h2c : (ordPair u v).2 ∈ coreVerts coreMap := by
    simp only [ordPair_def]; split_ifs <;> assumption
  rcases hcase with ⟨_, _, g₁, g₂, hg₁, hg₂, hadjG, hordc, ha_eq, hb_eq⟩ |
      ⟨_, h2n, _⟩ | ⟨h1n, _, _⟩ | ⟨h1n, _, _⟩
  · have hord_uv : ordPair (coreVal coreMap (ordPair u v).1) (coreVal coreMap (ordPair u v).2) =
        ordPair (coreVal coreMap u) (coreVal coreMap v) := by
      by_cases hlt : u < v
      · simp [ordPair_def, hlt]
      · simp only [ordPair_def, hlt, ↓reduceIte]
        exact ordPair_comm _ _
    rw [hord_uv] at hordc
    have hSadj : S.Adj a.1 b.1 := by dsimp only at hsa; rw [hsa] at hs; exact hs
    have hmem1 : 2 * g₁ ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
      (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨g₁, hg₁, rfl⟩)
    have hmem2 : 2 * g₂ ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
      (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨g₂, hg₂, rfl⟩)
    have ha_sub : a.1 = ⟨2 * g₁, hmem1⟩ := Subtype.ext ha_eq
    have hb_sub : b.1 = ⟨2 * g₂, hmem2⟩ := Subtype.ext hb_eq
    have hS12 : S.Adj ⟨2 * g₁, hmem1⟩ ⟨2 * g₂, hmem2⟩ := by rwa [ha_sub, hb_sub] at hSadj
    have hex_pair : ∃ p : {g // g ∈ x.host.vertices} × {g // g ∈ x.host.vertices},
        lookupCol x.host x.colList p.1.1 = coreVal coreMap u ∧
        lookupCol x.host x.colList p.2.1 = coreVal coreMap v ∧
        x.host.toSimpleGraph.Adj p.1.1 p.2.1 ∧
        ∃ hp1 hp2, S.Adj ⟨2 * p.1.1, hp1⟩ ⟨2 * p.2.1, hp2⟩ := by
      rcases ordPair_eq_iff.mp hordc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · exact ⟨(⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩), hc1, hc2, hadjG, hmem1, hmem2, hS12⟩
      · exact ⟨(⟨g₂, hg₂⟩, ⟨g₁, hg₁⟩), hc2, hc1, hadjG.symm, hmem2, hmem1, hS12.symm⟩
    rcases hex_pair with ⟨p₀, hp₀⟩
    refine ⟨p₀, hp₀, ?_⟩
    rintro ⟨g_u, g_v⟩ ⟨hcu, hcv, hadj', hpu, hpv, hS'⟩
    have hcol_g : (quotientHost ((T, coreMap), x)).2.HasEdgeColor
        (2 * g_u.1) (2 * g_v.1) ((canonicalEdges T).idxOf (ordPair u v)) := by
      rw [quotientHost_hasEdgeColor_iff]
      refine ⟨ordPair u v, he_mem, rfl, Or.inl ⟨h1c, h2c, g_u.1, g_v.1, g_u.2, g_v.2, hadj', ?_,
        rfl, rfl⟩⟩
      rw [hcu, hcv, hord_uv]
    have hs'_eq : (⟨s(⟨⟨2 * g_u.1, hpu⟩, S.edge_vert hS'⟩,
          ⟨⟨2 * g_v.1, hpv⟩, S.edge_vert hS'.symm⟩), hS'⟩ : S.coe.edgeSet) = ⟨s, hs⟩ :=
      hsu _ ⟨_, _, rfl, hcol_g⟩
    have hcol0 : (quotientHost ((T, coreMap), x)).2.HasEdgeColor
        (2 * p₀.1.1) (2 * p₀.2.1) ((canonicalEdges T).idxOf (ordPair u v)) := by
      rw [quotientHost_hasEdgeColor_iff]
      refine ⟨ordPair u v, he_mem, rfl, Or.inl ⟨h1c, h2c, p₀.1.1, p₀.2.1, p₀.1.2, p₀.2.2,
        hp₀.2.2.1, ?_, rfl, rfl⟩⟩
      rw [hp₀.1, hp₀.2.1, hord_uv]
    rcases hp₀.2.2.2 with ⟨hp1, hp2, hS0⟩
    have hs0_eq : (⟨s(⟨⟨2 * p₀.1.1, hp1⟩, S.edge_vert hS0⟩,
          ⟨⟨2 * p₀.2.1, hp2⟩, S.edge_vert hS0.symm⟩), hS0⟩ : S.coe.edgeSet) = ⟨s, hs⟩ :=
      hsu _ ⟨_, _, rfl, hcol0⟩
    have hsym := congrArg Subtype.val (hs'_eq.trans hs0_eq.symm)
    rcases Sym2.eq_iff.mp hsym with ⟨e1, e2⟩ | ⟨e1, _⟩
    · have h1 : 2 * g_u.1 = 2 * p₀.1.1 := congrArg (fun z : S.verts => z.1.1) e1
      have h2 : 2 * g_v.1 = 2 * p₀.2.1 := congrArg (fun z : S.verts => z.1.1) e2
      exact Prod.ext (Subtype.ext (by change g_u.1 = p₀.1.1; omega))
        (Subtype.ext (by change g_v.1 = p₀.2.1; omega))
    · exfalso
      have h1 : 2 * g_u.1 = 2 * p₀.2.1 := congrArg (fun z : S.verts => z.1.1) e1
      have hg : g_u.1 = p₀.2.1 := by omega
      have hce : lookupCol x.host x.colList g_u.1 = lookupCol x.host x.colList p₀.2.1 :=
        congrArg _ hg
      rw [hcu, hp₀.2.1] at hce
      exact hqne hce
  · exact absurd h2c h2n
  · exact absurd h1c h1n
  · exact absurd h1c h1n

/-- Unique `u`-endpoint in `V(G)` of the unique `S`-edge representing core edge `(u, v)`. -/
noncomputable def rainbow_coreEndpt (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    {u v : ℕ} (hu : u ∈ coreVerts coreMap) (hv : v ∈ coreVerts coreMap)
    (huv : T.toSimpleGraph.Adj u v) : {g // g ∈ x.host.vertices} :=
  (quotientRainbow_unique_coreEdge hspec hIso hRain hu hv huv).choose.1

theorem rainbow_coreEndpt_spec (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    {u v : ℕ} (hu : u ∈ coreVerts coreMap) (hv : v ∈ coreVerts coreMap)
    (huv : T.toSimpleGraph.Adj u v) :
    lookupCol x.host x.colList (rainbow_coreEndpt hspec hIso hRain hu hv huv).1 =
      coreVal coreMap u ∧
    x.host.toSimpleGraph.Adj
      (rainbow_coreEndpt hspec hIso hRain hu hv huv).1
      (rainbow_coreEndpt hspec hIso hRain hv hu huv.symm).1 ∧
    ∃ hp1 hp2, S.Adj ⟨2 * (rainbow_coreEndpt hspec hIso hRain hu hv huv).1, hp1⟩
      ⟨2 * (rainbow_coreEndpt hspec hIso hRain hv hu huv.symm).1, hp2⟩ := by
  have h1 := (quotientRainbow_unique_coreEdge hspec hIso hRain hu hv huv).choose_spec.1
  have h2 := (quotientRainbow_unique_coreEdge hspec hIso hRain hv hu huv.symm).choose_spec.2
    ((quotientRainbow_unique_coreEdge hspec hIso hRain hu hv huv).choose.2,
     (quotientRainbow_unique_coreEdge hspec hIso hRain hu hv huv).choose.1)
    ⟨h1.2.1, h1.1, h1.2.2.1.symm, by
      rcases h1.2.2.2 with ⟨hp1, hp2, hadj⟩; exact ⟨hp2, hp1, hadj.symm⟩⟩
  have heq : rainbow_coreEndpt hspec hIso hRain hv hu huv.symm =
      (quotientRainbow_unique_coreEdge hspec hIso hRain hu hv huv).choose.2 :=
    (congrArg Prod.fst h2).symm
  rw [heq]
  exact ⟨h1.1, h1.2.2.1, h1.2.2.2⟩

theorem rainbow_coreEndpt_eq_of_adj (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    {u v : ℕ} (hu : u ∈ coreVerts coreMap) (hv : v ∈ coreVerts coreMap)
    (huv : T.toSimpleGraph.Adj u v)
    {g₁ g₂ : {g // g ∈ x.host.vertices}}
    (hc1 : lookupCol x.host x.colList g₁.1 = coreVal coreMap u)
    (hc2 : lookupCol x.host x.colList g₂.1 = coreVal coreMap v)
    (hadjG : x.host.toSimpleGraph.Adj g₁.1 g₂.1)
    {hp1 hp2} (hSadj : S.Adj ⟨2 * g₁.1, hp1⟩ ⟨2 * g₂.1, hp2⟩) :
    g₁ = rainbow_coreEndpt hspec hIso hRain hu hv huv ∧
    g₂ = rainbow_coreEndpt hspec hIso hRain hv hu huv.symm := by
  have h1 := (quotientRainbow_unique_coreEdge hspec hIso hRain hu hv huv).choose_spec.2
    (g₁, g₂) ⟨hc1, hc2, hadjG, hp1, hp2, hSadj⟩
  have h2 := (quotientRainbow_unique_coreEdge hspec hIso hRain hv hu huv.symm).choose_spec.2
    (g₂, g₁) ⟨hc2, hc1, hadjG.symm, hp2, hp1, hSadj.symm⟩
  exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩

/-- Every non-core edge `(z₁, z₂)` of `T` is present in every rainbow `T`-copy `S`. -/
theorem quotientRainbow_nonCore_adj
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    {z₁ z₂ : ℕ} (hz₁ : z₁ ∈ T.vertices) (hz₂ : z₂ ∈ T.vertices)
    (hzn₁ : z₁ ∉ coreVerts coreMap) (hzn₂ : z₂ ∉ coreVerts coreMap)
    (hadj : T.toSimpleGraph.Adj z₁ z₂) :
    ∃ hp1 hp2, S.Adj ⟨2 * z₁ + 1, hp1⟩ ⟨2 * z₂ + 1, hp2⟩ := by
  have hne : z₁ ≠ z₂ := T.toSimpleGraph.ne_of_adj hadj
  have he_mem : ordPair z₁ z₂ ∈ canonicalEdges T := by
    refine (mem_canonicalEdges_iff T _).mpr ⟨ordPair_fst_lt_snd hne, ?_, ?_, ?_⟩
    · simp only [ordPair_def]; split_ifs <;> assumption
    · simp only [ordPair_def]; split_ifs <;> assumption
    · simp only [ordPair_def]; split_ifs <;> [exact hadj; exact hadj.symm]
  have hclt := List.idxOf_lt_length_of_mem he_mem
  obtain ⟨a, b, hab, hcol⟩ := hRain ⟨_, hclt⟩
  rw [quotientHost_hasEdgeColor_iff] at hcol
  rcases hcol with ⟨e', he', hidx', hcase⟩
  have he'_eq : e' = ordPair z₁ z₂ := by
    have h1 := List.getElem_idxOf hclt
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem he')
    rw [← h1, ← h2]; congr 1; exact hidx'.symm
  subst he'_eq
  have hn1 : (ordPair z₁ z₂).1 ∉ coreVerts coreMap := by
    simp only [ordPair_def]; split_ifs <;> assumption
  have hn2 : (ordPair z₁ z₂).2 ∉ coreVerts coreMap := by
    simp only [ordPair_def]; split_ifs <;> assumption
  rcases hcase with ⟨h1c, _⟩ | ⟨h1c, _⟩ | ⟨_, h2c, _⟩ | ⟨_, _, hpair⟩
  · exact absurd h1c hn1
  · exact absurd h1c hn1
  · exact absurd h2c hn2
  · have hp1 : 2 * z₁ + 1 ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
      (quotientHost_mem_vertices_iff _).mpr (Or.inr ⟨z₁, hz₁, hzn₁, rfl⟩)
    have hp2 : 2 * z₂ + 1 ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
      (quotientHost_mem_vertices_iff _).mpr (Or.inr ⟨z₂, hz₂, hzn₂, rfl⟩)
    refine ⟨hp1, hp2, ?_⟩
    by_cases hlt : z₁ < z₂
    · have hop : ordPair z₁ z₂ = (z₁, z₂) := by simp [ordPair_def, hlt]
      rw [hop] at hpair
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 : a = ⟨2 * z₁ + 1, hp1⟩ := Subtype.ext ha
        have h2 : b = ⟨2 * z₂ + 1, hp2⟩ := Subtype.ext hb
        rwa [h1, h2] at hab
      · have h1 : a = ⟨2 * z₂ + 1, hp2⟩ := Subtype.ext ha
        have h2 : b = ⟨2 * z₁ + 1, hp1⟩ := Subtype.ext hb
        have hab' := hab.symm
        rwa [h1, h2] at hab'
    · have hop : ordPair z₁ z₂ = (z₂, z₁) := by simp [ordPair_def, hlt]
      rw [hop] at hpair
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 : a = ⟨2 * z₂ + 1, hp2⟩ := Subtype.ext ha
        have h2 : b = ⟨2 * z₁ + 1, hp1⟩ := Subtype.ext hb
        have hab' := hab.symm
        rwa [h1, h2] at hab'
      · have h1 : a = ⟨2 * z₁ + 1, hp1⟩ := Subtype.ext ha
        have h2 : b = ⟨2 * z₂ + 1, hp2⟩ := Subtype.ext hb
        rwa [h1, h2] at hab

/-- For every cross edge `(z, y)` (`z ∈ V(T) \ C`, `y ∈ C`, `T.Adj z y`), a rainbow `T`-copy `S`
contains a unique host vertex `g ∈ V(G)` with `c(g) = γ(y)` adjacent to `2 * z + 1` in `S`. -/
theorem quotientRainbow_unique_crossEdge (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    {z y : ℕ} (hz : z ∈ T.vertices) (hzn : z ∉ coreVerts coreMap)
    (hy : y ∈ coreVerts coreMap) (hadj : T.toSimpleGraph.Adj z y) :
    ∃! g : {g // g ∈ x.host.vertices},
      lookupCol x.host x.colList g.1 = coreVal coreMap y ∧
      ∃ hp1 hp2, S.Adj ⟨2 * z + 1, hp1⟩ ⟨2 * g.1, hp2⟩ := by
  have hne : z ≠ y := T.toSimpleGraph.ne_of_adj hadj
  have he_mem : ordPair z y ∈ canonicalEdges T := by
    refine (mem_canonicalEdges_iff T _).mpr ⟨ordPair_fst_lt_snd hne, ?_, ?_, ?_⟩
    · simp only [ordPair_def]; split_ifs <;> [exact hz; exact hspec.core_sub_T y hy]
    · simp only [ordPair_def]; split_ifs <;> [exact hspec.core_sub_T y hy; exact hz]
    · simp only [ordPair_def]; split_ifs <;> [exact hadj; exact hadj.symm]
  have hc_lt := List.idxOf_lt_length_of_mem he_mem
  obtain ⟨⟨s, hs⟩, ⟨a, b, hsa, hcol⟩, hsu⟩ :=
    quotientRainbow_unique_edge_of_color hspec hIso hRain hc_lt
  have hcol' := hcol
  rw [quotientHost_hasEdgeColor_iff] at hcol'
  rcases hcol' with ⟨e', he', hidx', hcase⟩
  have he'_eq : e' = ordPair z y := by
    have h1 := List.getElem_idxOf hc_lt
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem he')
    rw [← h1, ← h2]; congr 1; exact hidx'.symm
  subst he'_eq
  have hSadj : S.Adj a.1 b.1 := by dsimp only at hsa; rw [hsa] at hs; exact hs
  have hpz : 2 * z + 1 ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
    (quotientHost_mem_vertices_iff _).mpr (Or.inr ⟨z, hz, hzn, rfl⟩)
  have hex_g : ∃ g : {g // g ∈ x.host.vertices},
      lookupCol x.host x.colList g.1 = coreVal coreMap y ∧
      ∃ hp1 hp2, S.Adj ⟨2 * z + 1, hp1⟩ ⟨2 * g.1, hp2⟩ := by
    by_cases hlt : z < y
    · have hop : ordPair z y = (z, y) := by simp [ordPair_def, hlt]
      rw [hop] at hcase
      rcases hcase with ⟨hzc, _⟩ | ⟨hzc, _⟩ | ⟨_, _, g, hg, hcg, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨_, hyn, _⟩
      · exact absurd hzc hzn
      · exact absurd hzc hzn
      · have hpg : 2 * g ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
          (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨g, hg, rfl⟩)
        have h1 : a.1 = ⟨2 * g, hpg⟩ := Subtype.ext ha
        have h2 : b.1 = ⟨2 * z + 1, hpz⟩ := Subtype.ext hb
        have hSadj' := hSadj.symm
        exact ⟨⟨g, hg⟩, hcg, hpz, hpg, by rwa [h1, h2] at hSadj'⟩
      · have hpg : 2 * g ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
          (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨g, hg, rfl⟩)
        have h1 : a.1 = ⟨2 * z + 1, hpz⟩ := Subtype.ext ha
        have h2 : b.1 = ⟨2 * g, hpg⟩ := Subtype.ext hb
        exact ⟨⟨g, hg⟩, hcg, hpz, hpg, by rwa [h1, h2] at hSadj⟩
      · exact absurd hy hyn
    · have hop : ordPair z y = (y, z) := by simp [ordPair_def, hlt]
      rw [hop] at hcase
      rcases hcase with ⟨_, hzc, _⟩ | ⟨_, _, g, hg, hcg, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨hyn, _⟩ | ⟨hyn, _⟩
      · exact absurd hzc hzn
      · have hpg : 2 * g ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
          (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨g, hg, rfl⟩)
        have h1 : a.1 = ⟨2 * g, hpg⟩ := Subtype.ext ha
        have h2 : b.1 = ⟨2 * z + 1, hpz⟩ := Subtype.ext hb
        have hSadj' := hSadj.symm
        exact ⟨⟨g, hg⟩, hcg, hpz, hpg, by rwa [h1, h2] at hSadj'⟩
      · have hpg : 2 * g ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
          (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨g, hg, rfl⟩)
        have h1 : a.1 = ⟨2 * z + 1, hpz⟩ := Subtype.ext ha
        have h2 : b.1 = ⟨2 * g, hpg⟩ := Subtype.ext hb
        exact ⟨⟨g, hg⟩, hcg, hpz, hpg, by rwa [h1, h2] at hSadj⟩
      · exact absurd hy hyn
      · exact absurd hy hyn
  rcases hex_g with ⟨g₀, hg₀⟩
  refine ⟨g₀, hg₀, ?_⟩
  rintro g ⟨hcg, hp1, hp2, hS'⟩
  have mk_col : ∀ (g' : {g // g ∈ x.host.vertices}),
      lookupCol x.host x.colList g'.1 = coreVal coreMap y →
      (quotientHost ((T, coreMap), x)).2.HasEdgeColor
        (2 * z + 1) (2 * g'.1) ((canonicalEdges T).idxOf (ordPair z y)) := fun g' hcg' => by
    rw [quotientHost_hasEdgeColor_iff]
    refine ⟨ordPair z y, he_mem, rfl, ?_⟩
    by_cases hlt : z < y
    · have hop : ordPair z y = (z, y) := by simp [ordPair_def, hlt]
      rw [hop]; exact Or.inr (Or.inr (Or.inl ⟨hzn, hy, g'.1, g'.2, hcg', Or.inr ⟨rfl, rfl⟩⟩))
    · have hop : ordPair z y = (y, z) := by simp [ordPair_def, hlt]
      rw [hop]; exact Or.inr (Or.inl ⟨hy, hzn, g'.1, g'.2, hcg', Or.inr ⟨rfl, rfl⟩⟩)
  have hs'_eq : (⟨s(⟨⟨2 * z + 1, hp1⟩, S.edge_vert hS'⟩,
        ⟨⟨2 * g.1, hp2⟩, S.edge_vert hS'.symm⟩), hS'⟩ : S.coe.edgeSet) = ⟨s, hs⟩ :=
    hsu _ ⟨_, _, rfl, mk_col g hcg⟩
  rcases hg₀.2 with ⟨hp1', hp2', hS0⟩
  have hs0_eq : (⟨s(⟨⟨2 * z + 1, hp1'⟩, S.edge_vert hS0⟩,
        ⟨⟨2 * g₀.1, hp2'⟩, S.edge_vert hS0.symm⟩), hS0⟩ : S.coe.edgeSet) = ⟨s, hs⟩ :=
    hsu _ ⟨_, _, rfl, mk_col g₀ hg₀.1⟩
  have hsym := congrArg Subtype.val (hs'_eq.trans hs0_eq.symm)
  rcases Sym2.eq_iff.mp hsym with ⟨_, e2⟩ | ⟨e1, _⟩
  · have h2 : 2 * g.1 = 2 * g₀.1 := congrArg (fun w : S.verts => w.1.1) e2
    exact Subtype.ext (by omega)
  · have h1 : 2 * z + 1 = 2 * g₀.1 := congrArg (fun w : S.verts => w.1.1) e1; omega

/-- Unique host vertex `g ∈ V(G)` attached to `2 * z + 1` in `S` along cross edge `(z, y)`. -/
noncomputable def rainbow_crossTarget (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    {z y : ℕ} (hz : z ∈ T.vertices) (hzn : z ∉ coreVerts coreMap)
    (hy : y ∈ coreVerts coreMap) (hadj : T.toSimpleGraph.Adj z y) :
    {g // g ∈ x.host.vertices} :=
  (quotientRainbow_unique_crossEdge hspec hIso hRain hz hzn hy hadj).choose

theorem rainbow_crossTarget_spec (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    {z y : ℕ} (hz : z ∈ T.vertices) (hzn : z ∉ coreVerts coreMap)
    (hy : y ∈ coreVerts coreMap) (hadj : T.toSimpleGraph.Adj z y) :
    lookupCol x.host x.colList (rainbow_crossTarget hspec hIso hRain hz hzn hy hadj).1 =
      coreVal coreMap y ∧
    ∃ hp1 hp2, S.Adj ⟨2 * z + 1, hp1⟩
      ⟨2 * (rainbow_crossTarget hspec hIso hRain hz hzn hy hadj).1, hp2⟩ :=
  (quotientRainbow_unique_crossEdge hspec hIso hRain hz hzn hy hadj).choose_spec.1

/-- Every non-core vertex `2 * z + 1` (`z ∈ V(T) \ C`) belongs to every rainbow `T`-copy `S`. -/
theorem quotientRainbow_nonCore_mem (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    {z : ℕ} (hz : z ∈ T.vertices) (hzn : z ∉ coreVerts coreMap) :
    ∃ hp, ⟨2 * z + 1, hp⟩ ∈ S.verts := by
  obtain ⟨y, hyadj⟩ := hspec.T_noIso ⟨z, hz⟩
  by_cases hyc : y.1 ∈ coreVerts coreMap
  · rcases (rainbow_crossTarget_spec hspec hIso hRain hz hzn hyc hyadj).2 with ⟨hp1, _, hadj⟩
    exact ⟨hp1, S.edge_vert hadj⟩
  · rcases quotientRainbow_nonCore_adj hRain hz y.2 hzn hyc hyadj with ⟨hp1, _, hadj⟩
    exact ⟨hp1, S.edge_vert hadj⟩

/-- For an incident edge `e` at `q ∈ V(Q)`, the unique `q`-coloured host vertex in `S` incident to
the unique `S`-edge representing `e`. -/
noncomputable def rainbow_incidentVert (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    (q : {v // v ∈ Q.vertices}) (e : IncidentEdge Q.induced q) : {g // g ∈ x.host.vertices} :=
  let other : {v // v ∈ Q.vertices} := (Sym2.mem_iff_exists.mp e.2).choose
  have hother : s(q, other) = e.1.1 := (Sym2.mem_iff_exists.mp e.2).choose_spec.symm
  have hadj : Q.induced.Adj q other := by have := e.1.2; rw [← hother] at this; exact this
  let p := (hspec.existsUnique_coreEdge hadj).choose
  have hp := (hspec.existsUnique_coreEdge hadj).choose_spec.1
  rainbow_coreEndpt hspec hIso hRain hp.1 hp.2.1 hp.2.2.1

theorem rainbow_incidentVert_eq_coreEndpt (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    {q₁ q₂ : {v // v ∈ Q.vertices}} (hadj : Q.induced.Adj q₁ q₂)
    {u v : ℕ} (hu : u ∈ coreVerts coreMap) (hv : v ∈ coreVerts coreMap)
    (huv : T.toSimpleGraph.Adj u v) (hcu : coreVal coreMap u = q₁.1)
    (hcv : coreVal coreMap v = q₂.1) :
    rainbow_incidentVert hspec hIso hRain q₁ (incidentEdgeOfAdj hadj) =
      rainbow_coreEndpt hspec hIso hRain hu hv huv := by
  unfold rainbow_incidentVert
  dsimp only
  let e := incidentEdgeOfAdj hadj
  let other := (Sym2.mem_iff_exists.mp e.2).choose
  have hother : s(q₁, other) = s(q₁, q₂) := (Sym2.mem_iff_exists.mp e.2).choose_spec.symm
  have ho_eq : other = q₂ := by
    rcases Sym2.eq_iff.mp hother with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (Q.induced.ne_of_adj hadj)
  have hadj' : Q.induced.Adj q₁ other := by rw [ho_eq]; exact hadj
  have huniq := (hspec.existsUnique_coreEdge hadj').choose_spec.2 (u, v)
    ⟨hu, hv, huv, hcu, by rw [ho_eq]; exact hcv⟩
  let p := (hspec.existsUnique_coreEdge hadj').choose
  have hp := (hspec.existsUnique_coreEdge hadj').choose_spec.1
  have hp1 : p.1 = u := (congrArg Prod.fst huniq).symm
  have hp2 : p.2 = v := (congrArg Prod.snd huniq).symm
  have hspec_p := rainbow_coreEndpt_spec hspec hIso hRain hp.1 hp.2.1 hp.2.2.1
  rcases hspec_p.2.2 with ⟨hx1, hx2, hSadj⟩
  have hcol1 : lookupCol x.host x.colList
      (rainbow_coreEndpt hspec hIso hRain hp.1 hp.2.1 hp.2.2.1).1 = coreVal coreMap u := by
    rw [hspec_p.1, hp1]
  have hcol2 : lookupCol x.host x.colList
      (rainbow_coreEndpt hspec hIso hRain hp.2.1 hp.1 hp.2.2.1.symm).1 = coreVal coreMap v := by
    rw [(rainbow_coreEndpt_spec hspec hIso hRain hp.2.1 hp.1 hp.2.2.1.symm).1, hp2]
  exact (rainbow_coreEndpt_eq_of_adj hspec hIso hRain hu hv huv hcol1 hcol2
    hspec_p.2.1 hSadj).1

/-- The fracture `ρ(S)` of `Q` induced by the core part `S[G]` of a rainbow `T`-copy `S`. -/
noncomputable def rainbow_inducedFracture (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S) : Fracture Q.induced where
  rel q := Setoid.ker (rainbow_incidentVert hspec hIso hRain q)

/-- Characterization of `rainbow_inducedFracture S = coreFracture hspec`: for every pair of core
edges `(u₁, v₁)` and `(u₂, v₂)` with `γ(u₁) = γ(u₂)`, their `S`-endpoints coincide iff `u₁ = u₂`. -/
theorem rainbow_inducedFracture_eq_coreFracture_iff (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S) :
    rainbow_inducedFracture hspec hIso hRain = coreFracture hspec ↔
      ∀ {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : u₁ ∈ coreVerts coreMap) (hv₁ : v₁ ∈ coreVerts coreMap)
        (hu₂ : u₂ ∈ coreVerts coreMap) (hv₂ : v₂ ∈ coreVerts coreMap)
        (h1 : T.toSimpleGraph.Adj u₁ v₁) (h2 : T.toSimpleGraph.Adj u₂ v₂),
        coreVal coreMap u₁ = coreVal coreMap u₂ →
        (rainbow_coreEndpt hspec hIso hRain hu₁ hv₁ h1 =
          rainbow_coreEndpt hspec hIso hRain hu₂ hv₂ h2 ↔ u₁ = u₂) := by
  constructor
  · intro heq u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2 hcol
    let q : {v // v ∈ Q.vertices} := ⟨coreVal coreMap u₁, hspec.val_mem_Q u₁ hu₁⟩
    let q₁ : {v // v ∈ Q.vertices} := ⟨coreVal coreMap v₁, hspec.val_mem_Q v₁ hv₁⟩
    let q₂ : {v // v ∈ Q.vertices} := ⟨coreVal coreMap v₂, hspec.val_mem_Q v₂ hv₂⟩
    have hQ1 : Q.induced.Adj q q₁ := hspec.edge_maps u₁ v₁ hu₁ hv₁ h1
    have hQ2 : Q.induced.Adj q q₂ := by
      change Q.toSimpleGraph.Adj (coreVal coreMap u₁) (coreVal coreMap v₂)
      rw [hcol]; exact hspec.edge_maps u₂ v₂ hu₂ hv₂ h2
    have hrel := congrFun (congrArg (fun f : Fracture Q.induced => (f.rel q).r) heq)
      (incidentEdgeOfAdj hQ1)
    have hiff : (rainbow_inducedFracture hspec hIso hRain |>.rel q).r
          (incidentEdgeOfAdj hQ1) (incidentEdgeOfAdj hQ2) ↔
        ((coreFracture hspec).rel q).r
          (incidentEdgeOfAdj hQ1) (incidentEdgeOfAdj hQ2) :=
      iff_of_eq (congrFun hrel (incidentEdgeOfAdj hQ2))
    change rainbow_incidentVert hspec hIso hRain q (incidentEdgeOfAdj hQ1) =
        rainbow_incidentVert hspec hIso hRain q (incidentEdgeOfAdj hQ2) ↔
      hspec.coreEndOfIncident q (incidentEdgeOfAdj hQ1) =
        hspec.coreEndOfIncident q (incidentEdgeOfAdj hQ2) at hiff
    rw [rainbow_incidentVert_eq_coreEndpt hspec hIso hRain hQ1 hu₁ hv₁ h1 rfl rfl,
      rainbow_incidentVert_eq_coreEndpt hspec hIso hRain hQ2 hu₂ hv₂ h2 hcol.symm rfl] at hiff
    rw [hiff, Subtype.ext_iff,
      hspec.coreEndOfIncident_spec hQ1 hu₁ hv₁ h1 rfl rfl,
      hspec.coreEndOfIncident_spec hQ2 hu₂ hv₂ h2 hcol.symm rfl]
  · intro hall
    ext q e₁ e₂
    have hinc : ∀ (e : IncidentEdge Q.induced q),
        ∃ (q' : {v // v ∈ Q.vertices}) (hq : Q.induced.Adj q q')
          (u v : ℕ) (hu : u ∈ coreVerts coreMap) (hv : v ∈ coreVerts coreMap)
          (huv : T.toSimpleGraph.Adj u v),
          coreVal coreMap u = q.1 ∧ coreVal coreMap v = q'.1 ∧ e = incidentEdgeOfAdj hq := by
      intro e
      let q' := (Sym2.mem_iff_exists.mp e.2).choose
      have hq' : s(q, q') = e.1.1 := (Sym2.mem_iff_exists.mp e.2).choose_spec.symm
      have hq : Q.induced.Adj q q' := by have := e.1.2; rw [← hq'] at this; exact this
      obtain ⟨u, v, hu, hv, huv, hcu, hcv⟩ := hspec.edge_surj q.1 q'.1 q.2 q'.2 hq
      exact ⟨q', hq, u, v, hu, hv, huv, hcu, hcv, Subtype.ext (Subtype.ext hq'.symm)⟩
    obtain ⟨q₁, hq₁, u₁, v₁, hu₁, hv₁, h1, hcu₁, hcv₁, rfl⟩ := hinc e₁
    obtain ⟨q₂, hq₂, u₂, v₂, hu₂, hv₂, h2, hcu₂, hcv₂, rfl⟩ := hinc e₂
    change rainbow_incidentVert hspec hIso hRain q (incidentEdgeOfAdj hq₁) =
        rainbow_incidentVert hspec hIso hRain q (incidentEdgeOfAdj hq₂) ↔
      hspec.coreEndOfIncident q (incidentEdgeOfAdj hq₁) =
        hspec.coreEndOfIncident q (incidentEdgeOfAdj hq₂)
    rw [rainbow_incidentVert_eq_coreEndpt hspec hIso hRain hq₁ hu₁ hv₁ h1 hcu₁ hcv₁,
      rainbow_incidentVert_eq_coreEndpt hspec hIso hRain hq₂ hu₂ hv₂ h2 hcu₂ hcv₂,
      ← Subtype.val_inj (a := hspec.coreEndOfIncident q (incidentEdgeOfAdj hq₁)),
      hspec.coreEndOfIncident_spec hq₁ hu₁ hv₁ h1 hcu₁ hcv₁,
      hspec.coreEndOfIncident_spec hq₂ hu₂ hv₂ h2 hcu₂ hcv₂]
    exact hall hu₁ hv₁ hu₂ hv₂ h1 h2 (hcu₁.trans hcu₂.symm)

/-- When `rainbow_inducedFracture S = coreFracture hspec`, the `|C|` core endpoints in `S` together
with the `|V(T) \ C|` non-core vertices exhaust all vertices of `S`, so every `rainbow_crossTarget`
equals `rainbow_coreEndpt` for some core vertex `y'` with `γ(y') = γ(y)`. -/
theorem quotientRainbow_crossTarget_is_coreEndpt (hspec : QuotientCoreSpec T Q coreMap)
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    (hfrac : rainbow_inducedFracture hspec hIso hRain = coreFracture hspec)
    {z y : ℕ} (hz : z ∈ T.vertices) (hzn : z ∉ coreVerts coreMap)
    (hy : y ∈ coreVerts coreMap) (hadj : T.toSimpleGraph.Adj z y) :
    ∃ (y' y'' : ℕ) (hy' : y' ∈ coreVerts coreMap) (hy'' : y'' ∈ coreVerts coreMap)
      (h' : T.toSimpleGraph.Adj y' y''),
      coreVal coreMap y' = coreVal coreMap y ∧
      rainbow_crossTarget hspec hIso hRain hz hzn hy hadj =
        rainbow_coreEndpt hspec hIso hRain hy' hy'' h' := by
  classical
  rw [rainbow_inducedFracture_eq_coreFracture_iff] at hfrac
  let ψ : {v // v ∈ T.vertices} → S.verts := fun t =>
    if ht : t.1 ∈ coreVerts coreMap then
      let t' := (hspec.core_noIso t.1 ht).choose
      let ht' := (hspec.core_noIso t.1 ht).choose_spec.1
      let hadj' := (hspec.core_noIso t.1 ht).choose_spec.2
      let g := rainbow_coreEndpt hspec hIso hRain ht ht' hadj'
      have hsp := (rainbow_coreEndpt_spec hspec hIso hRain ht ht' hadj').2.2
      ⟨⟨2 * g.1, hsp.choose⟩, S.edge_vert hsp.choose_spec.choose_spec⟩
    else
      have hm := quotientRainbow_nonCore_mem hspec hIso hRain t.2 ht
      ⟨⟨2 * t.1 + 1, hm.choose⟩, hm.choose_spec⟩
  have hψ_inj : Function.Injective ψ := by
    intro t₁ t₂ heq
    have hval := congrArg (fun w : S.verts => w.1.1) heq
    dsimp only [ψ] at hval
    by_cases h1 : t₁.1 ∈ coreVerts coreMap <;> by_cases h2 : t₂.1 ∈ coreVerts coreMap
    · simp only [h1, h2, ↓reduceDIte] at hval
      let g₁ := rainbow_coreEndpt hspec hIso hRain h1 (hspec.core_noIso t₁.1 h1).choose_spec.1
        (hspec.core_noIso t₁.1 h1).choose_spec.2
      let g₂ := rainbow_coreEndpt hspec hIso hRain h2 (hspec.core_noIso t₂.1 h2).choose_spec.1
        (hspec.core_noIso t₂.1 h2).choose_spec.2
      have hval' : 2 * g₁.1 = 2 * g₂.1 := hval
      have hgeq : g₁ = g₂ := Subtype.ext (by omega)
      have hcol : coreVal coreMap t₁.1 = coreVal coreMap t₂.1 := by
        have hc1 := (rainbow_coreEndpt_spec hspec hIso hRain h1
          (hspec.core_noIso t₁.1 h1).choose_spec.1 (hspec.core_noIso t₁.1 h1).choose_spec.2).1
        have hc2 := (rainbow_coreEndpt_spec hspec hIso hRain h2
          (hspec.core_noIso t₂.1 h2).choose_spec.1 (hspec.core_noIso t₂.1 h2).choose_spec.2).1
        rw [← hc1, ← hc2]
        exact congrArg (fun g : {v // v ∈ x.host.vertices} => lookupCol x.host x.colList g.1) hgeq
      exact Subtype.ext ((hfrac h1 (hspec.core_noIso t₁.1 h1).choose_spec.1 h2
        (hspec.core_noIso t₂.1 h2).choose_spec.1 (hspec.core_noIso t₁.1 h1).choose_spec.2
        (hspec.core_noIso t₂.1 h2).choose_spec.2 hcol).mp hgeq)
    · simp only [h1, h2, ↓reduceDIte] at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at hval; exact Subtype.ext (by omega)
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr
      ⟨hψ_inj, Fintype.card_congr hIso.some.toEquiv.symm⟩
  let g := rainbow_crossTarget hspec hIso hRain hz hzn hy hadj
  have hg_sp := rainbow_crossTarget_spec hspec hIso hRain hz hzn hy hadj
  rcases hg_sp.2 with ⟨hp1, hp2, hSadj⟩
  obtain ⟨t, ht⟩ := hψ_bij.2 ⟨⟨2 * g.1, hp2⟩, S.edge_vert hSadj.symm⟩
  have hval := congrArg (fun w : S.verts => w.1.1) ht
  dsimp only [ψ] at hval
  by_cases htc : t.1 ∈ coreVerts coreMap
  · simp only [htc, ↓reduceDIte] at hval
    let y'' := (hspec.core_noIso t.1 htc).choose
    have hy'' := (hspec.core_noIso t.1 htc).choose_spec.1
    have h' := (hspec.core_noIso t.1 htc).choose_spec.2
    have hgeq : rainbow_coreEndpt hspec hIso hRain htc hy'' h' = g := Subtype.ext (by omega)
    have hcol : coreVal coreMap t.1 = coreVal coreMap y := by
      have hc := (rainbow_coreEndpt_spec hspec hIso hRain htc hy'' h').1
      rw [hgeq, hg_sp.1] at hc; exact hc.symm
    exact ⟨t.1, y'', htc, hy'', h', hcol, hgeq.symm⟩
  · simp only [htc, ↓reduceDIte] at hval; omega

/-- Helper to construct a `ColEmb` under `hpat : x.pattern = Q` cleanly without dependent `▸`
rewrites. -/
private noncomputable def mkColEmbOnPattern {ρ : Fracture Q.induced} (hx : x.IsValidSurjective)
    (hpat : x.pattern = Q) (f : FractureVert Q.induced ρ → {v // v ∈ x.host.vertices})
    (hadj : ∀ {b₁ b₂}, (fractureGraph Q.induced ρ).Adj b₁ b₂ →
      x.host.toSimpleGraph.Adj (f b₁).1 (f b₂).1)
    (hcol : ∀ b, lookupCol x.host x.colList (f b).1 = b.1.1)
    (hinj : Function.Injective f) :
    ColEmb (canonicalCol Q.induced ρ)
      (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices}) := by
  subst hpat
  exact
    { toHom := ⟨f, fun h => hadj h⟩
      col_comp := fun b => Subtype.ext (hcol b)
      injective := hinj }

private theorem mkColEmbOnPattern_apply {ρ : Fracture Q.induced} (hx : x.IsValidSurjective)
    (hpat : x.pattern = Q) (f : FractureVert Q.induced ρ → {v // v ∈ x.host.vertices})
    (hadj : ∀ {b₁ b₂}, (fractureGraph Q.induced ρ).Adj b₁ b₂ →
      x.host.toSimpleGraph.Adj (f b₁).1 (f b₂).1)
    (hcol : ∀ b, lookupCol x.host x.colList (f b).1 = b.1.1)
    (hinj : Function.Injective f) (b : FractureVert Q.induced ρ) :
    (mkColEmbOnPattern hx hpat f hadj hcol hinj).toHom b = f b := by
  subst hpat; rfl

/-- Characterization of the range of `quotientForwardMap`: a rainbow `T`-copy `S` comes from a
colour-preserving embedding `φ : (Q ♯ τ, c_τ) ↪ (G, c)` iff (1) `rainbow_inducedFracture S = τ`
and (2) every cross edge `(z, y)` attaches to the core endpoint of `y`. -/
theorem quotientRainbow_mem_range_iff (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q)
    (S : {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph //
      Nonempty (S.coe ≃g T.induced) ∧ (quotientHost ((T, coreMap), x)).2.IsRainbow S}) :
    S ∈ Set.range (quotientForwardMap hspec hx hpat) ↔
      rainbow_inducedFracture hspec S.2.1 S.2.2 = coreFracture hspec ∧
      (∀ {z y y' : ℕ} (hz : z ∈ T.vertices) (hzn : z ∉ coreVerts coreMap)
        (hy : y ∈ coreVerts coreMap) (hy' : y' ∈ coreVerts coreMap)
        (hzy : T.toSimpleGraph.Adj z y) (hyy' : T.toSimpleGraph.Adj y y'),
        rainbow_crossTarget hspec S.2.1 S.2.2 hz hzn hy hzy =
          rainbow_coreEndpt hspec S.2.1 S.2.2 hy hy' hyy') := by
  classical
  constructor
  · rintro ⟨φ, rfl⟩
    let S₀ := quotientForwardMap hspec hx hpat φ
    have hcore_eq : ∀ {u v : ℕ} (hu : u ∈ coreVerts coreMap) (hv : v ∈ coreVerts coreMap)
        (huv : T.toSimpleGraph.Adj u v),
        rainbow_coreEndpt hspec S₀.2.1 S₀.2.2 hu hv huv =
          φ.toHom ((coreFractureEquiv hspec).symm ⟨u, hu⟩) := by
      intro u v hu hv huv
      let tu : {w // w ∈ T.vertices} := ⟨u, hspec.core_sub_T u hu⟩
      let tv : {w // w ∈ T.vertices} := ⟨v, hspec.core_sub_T v hv⟩
      have hSadj : S₀.1.Adj (quotientForwardVert hspec hx hpat φ tu)
          (quotientForwardVert hspec hx hpat φ tv) :=
        (quotientForwardMap_adj_iff hspec hx hpat φ _ _).mpr ⟨tu, tv, huv, rfl, rfl⟩
      have hfadj : (fractureGraph Q.induced (coreFracture hspec)).Adj
          ((coreFractureEquiv hspec).symm ⟨u, hu⟩)
          ((coreFractureEquiv hspec).symm ⟨v, hv⟩) := by
        rw [coreFractureEquiv_adj_iff]; simp [huv]
      have hGadj := colEmb_map_adj_host φ hfadj
      have hp1 : 2 * (φ.toHom ((coreFractureEquiv hspec).symm ⟨u, hu⟩)).1 ∈
          (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
        (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨_, (φ.toHom _).2, rfl⟩)
      have hp2 : 2 * (φ.toHom ((coreFractureEquiv hspec).symm ⟨v, hv⟩)).1 ∈
          (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
        (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨_, (φ.toHom _).2, rfl⟩)
      have hfu : quotientForwardVert hspec hx hpat φ tu =
          ⟨2 * (φ.toHom ((coreFractureEquiv hspec).symm ⟨u, hu⟩)).1, hp1⟩ :=
        Subtype.ext (by simp [quotientForwardVert_def, tu, hu])
      have hfv : quotientForwardVert hspec hx hpat φ tv =
          ⟨2 * (φ.toHom ((coreFractureEquiv hspec).symm ⟨v, hv⟩)).1, hp2⟩ :=
        Subtype.ext (by simp [quotientForwardVert_def, tv, hv])
      have hSadj' : S₀.1.Adj ⟨2 * (φ.toHom ((coreFractureEquiv hspec).symm ⟨u, hu⟩)).1, hp1⟩
          ⟨2 * (φ.toHom ((coreFractureEquiv hspec).symm ⟨v, hv⟩)).1, hp2⟩ := by
        rwa [hfu, hfv] at hSadj
      exact (rainbow_coreEndpt_eq_of_adj hspec S₀.2.1 S₀.2.2 hu hv huv
        (quotientForwardVert_col_core hspec hx hpat φ hu)
        (quotientForwardVert_col_core hspec hx hpat φ hv)
        hGadj hSadj').1.symm
    refine ⟨?_, ?_⟩
    · rw [rainbow_inducedFracture_eq_coreFracture_iff]
      intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2 _
      rw [hcore_eq hu₁ hv₁ h1, hcore_eq hu₂ hv₂ h2]
      constructor
      · intro heq
        exact congrArg Subtype.val ((coreFractureEquiv hspec).symm.injective (φ.injective heq))
      · rintro rfl; rfl
    · intro z y y' hz hzn hy hy' hzy hyy'
      rw [hcore_eq hy hy' hyy']
      let tz : {w // w ∈ T.vertices} := ⟨z, hz⟩
      let ty : {w // w ∈ T.vertices} := ⟨y, hspec.core_sub_T y hy⟩
      have hSadj : S₀.1.Adj (quotientForwardVert hspec hx hpat φ tz)
          (quotientForwardVert hspec hx hpat φ ty) :=
        (quotientForwardMap_adj_iff hspec hx hpat φ _ _).mpr ⟨tz, ty, hzy, rfl, rfl⟩
      have hpz : 2 * z + 1 ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
        (quotientHost_mem_vertices_iff _).mpr (Or.inr ⟨z, hz, hzn, rfl⟩)
      have hpy : 2 * (φ.toHom ((coreFractureEquiv hspec).symm ⟨y, hy⟩)).1 ∈
          (quotientHost ((T, coreMap), x)).2.toGraph.vertices :=
        (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨_, (φ.toHom _).2, rfl⟩)
      have hfz : quotientForwardVert hspec hx hpat φ tz = ⟨2 * z + 1, hpz⟩ :=
        Subtype.ext (by simp [quotientForwardVert_def, tz, hzn])
      have hfy : quotientForwardVert hspec hx hpat φ ty =
          ⟨2 * (φ.toHom ((coreFractureEquiv hspec).symm ⟨y, hy⟩)).1, hpy⟩ :=
        Subtype.ext (by simp [quotientForwardVert_def, ty, hy])
      have hSadj' : S₀.1.Adj ⟨2 * z + 1, hpz⟩
          ⟨2 * (φ.toHom ((coreFractureEquiv hspec).symm ⟨y, hy⟩)).1, hpy⟩ := by
        rwa [hfz, hfy] at hSadj
      exact ((quotientRainbow_unique_crossEdge hspec S₀.2.1 S₀.2.2 hz hzn hy hzy).choose_spec.2 _
        ⟨quotientForwardVert_col_core hspec hx hpat φ hy, hpz, hpy, hSadj'⟩).symm
  · rintro ⟨hfrac, hcross⟩
    rw [rainbow_inducedFracture_eq_coreFracture_iff] at hfrac
    let gOf : {t // t ∈ coreVerts coreMap} → {g // g ∈ x.host.vertices} := fun t =>
      rainbow_coreEndpt hspec S.2.1 S.2.2 t.2 (hspec.core_noIso t.1 t.2).choose_spec.1
        (hspec.core_noIso t.1 t.2).choose_spec.2
    have hgOf_eq : ∀ {u v : ℕ} (hu : u ∈ coreVerts coreMap) (hv : v ∈ coreVerts coreMap)
        (huv : T.toSimpleGraph.Adj u v),
        gOf ⟨u, hu⟩ = rainbow_coreEndpt hspec S.2.1 S.2.2 hu hv huv := fun {u _} hu hv huv =>
      (hfrac hu (hspec.core_noIso u hu).choose_spec.1 hu hv
        (hspec.core_noIso u hu).choose_spec.2 huv rfl).mpr rfl
    have hgOf_col : ∀ t : {t // t ∈ coreVerts coreMap},
        lookupCol x.host x.colList (gOf t).1 = coreVal coreMap t.1 := fun t =>
      (rainbow_coreEndpt_spec hspec S.2.1 S.2.2 t.2 _ _).1
    have hgOf_inj : Function.Injective gOf := by
      intro t₁ t₂ heq
      have hcol : coreVal coreMap t₁.1 = coreVal coreMap t₂.1 := by
        rw [← hgOf_col t₁, ← hgOf_col t₂, heq]
      exact Subtype.ext ((hfrac t₁.2 (hspec.core_noIso t₁.1 t₁.2).choose_spec.1 t₂.2
        (hspec.core_noIso t₂.1 t₂.2).choose_spec.1 (hspec.core_noIso t₁.1 t₁.2).choose_spec.2
        (hspec.core_noIso t₂.1 t₂.2).choose_spec.2 hcol).mp heq)
    let φ := mkColEmbOnPattern hx hpat (fun b => gOf (coreFractureEquiv hspec b))
      (fun {b₁ b₂} hadj => by
        rw [coreFractureEquiv_adj_iff] at hadj
        let t₁ := coreFractureEquiv hspec b₁
        let t₂ := coreFractureEquiv hspec b₂
        rw [hgOf_eq t₁.2 t₂.2 hadj, hgOf_eq t₂.2 t₁.2 hadj.symm]
        exact (rainbow_coreEndpt_spec hspec S.2.1 S.2.2 t₁.2 t₂.2 hadj).2.1)
      (fun b => by rw [hgOf_col, coreFractureEquiv_col])
      (hgOf_inj.comp (coreFractureEquiv hspec).injective)
    have hφ_app : ∀ (t : {t // t ∈ coreVerts coreMap}),
        φ.toHom ((coreFractureEquiv hspec).symm t) = gOf t := fun t => by
      rw [mkColEmbOnPattern_apply, (coreFractureEquiv hspec).apply_symm_apply]
    refine ⟨φ, Subtype.ext ?_⟩
    let S₁ := (quotientForwardMap hspec hx hpat φ).1
    have hsub_adj : ∀ u v, S₁.Adj u v → S.1.Adj u v := by
      intro u v hadj1
      rcases (quotientForwardMap_adj_iff hspec hx hpat φ u v).mp hadj1 with
        ⟨t₁, t₂, hadj, rfl, rfl⟩
      have hTadj : T.toSimpleGraph.Adj t₁.1 t₂.1 := hadj
      by_cases h1 : t₁.1 ∈ coreVerts coreMap <;> by_cases h2 : t₂.1 ∈ coreVerts coreMap
      · rcases (rainbow_coreEndpt_spec hspec S.2.1 S.2.2 h1 h2 hTadj).2.2 with ⟨hp1, hp2, hSadj⟩
        have e1 : quotientForwardVert hspec hx hpat φ t₁ =
            ⟨2 * (rainbow_coreEndpt hspec S.2.1 S.2.2 h1 h2 hTadj).1, hp1⟩ := by
          apply Subtype.ext
          simp only [quotientForwardVert_def, h1, ↓reduceDIte]
          rw [hφ_app ⟨t₁.1, h1⟩, hgOf_eq h1 h2 hTadj]
        have e2 : quotientForwardVert hspec hx hpat φ t₂ =
            ⟨2 * (rainbow_coreEndpt hspec S.2.1 S.2.2 h2 h1 hTadj.symm).1, hp2⟩ := by
          apply Subtype.ext
          simp only [quotientForwardVert_def, h2, ↓reduceDIte]
          rw [hφ_app ⟨t₂.1, h2⟩, hgOf_eq h2 h1 hTadj.symm]
        rw [e1, e2]; exact hSadj
      · obtain ⟨y', hy', hyy'⟩ := hspec.core_noIso t₁.1 h1
        have hct := hcross t₂.2 h2 h1 hy' hTadj.symm hyy'
        rcases (rainbow_crossTarget_spec hspec S.2.1 S.2.2 t₂.2 h2 h1 hTadj.symm).2 with
          ⟨hpz, hpg, hSadj⟩
        have e1 : quotientForwardVert hspec hx hpat φ t₁ =
            ⟨2 * (rainbow_crossTarget hspec S.2.1 S.2.2 t₂.2 h2 h1 hTadj.symm).1, hpg⟩ := by
          apply Subtype.ext
          simp only [quotientForwardVert_def, h1, ↓reduceDIte]
          rw [hφ_app ⟨t₁.1, h1⟩, hgOf_eq h1 hy' hyy', ← hct]
        have e2 : quotientForwardVert hspec hx hpat φ t₂ = ⟨2 * t₂.1 + 1, hpz⟩ :=
          Subtype.ext (by simp [quotientForwardVert_def, h2])
        rw [e1, e2]; exact hSadj.symm
      · obtain ⟨y', hy', hyy'⟩ := hspec.core_noIso t₂.1 h2
        have hct := hcross t₁.2 h1 h2 hy' hTadj hyy'
        rcases (rainbow_crossTarget_spec hspec S.2.1 S.2.2 t₁.2 h1 h2 hTadj).2 with
          ⟨hpz, hpg, hSadj⟩
        have e1 : quotientForwardVert hspec hx hpat φ t₁ = ⟨2 * t₁.1 + 1, hpz⟩ :=
          Subtype.ext (by simp [quotientForwardVert_def, h1])
        have e2 : quotientForwardVert hspec hx hpat φ t₂ =
            ⟨2 * (rainbow_crossTarget hspec S.2.1 S.2.2 t₁.2 h1 h2 hTadj).1, hpg⟩ := by
          apply Subtype.ext
          simp only [quotientForwardVert_def, h2, ↓reduceDIte]
          rw [hφ_app ⟨t₂.1, h2⟩, hgOf_eq h2 hy' hyy', ← hct]
        rw [e1, e2]; exact hSadj
      · rcases quotientRainbow_nonCore_adj S.2.2 t₁.2 t₂.2 h1 h2 hTadj with ⟨hp1, hp2, hSadj⟩
        have e1 : quotientForwardVert hspec hx hpat φ t₁ = ⟨2 * t₁.1 + 1, hp1⟩ :=
          Subtype.ext (by simp [quotientForwardVert_def, h1])
        have e2 : quotientForwardVert hspec hx hpat φ t₂ = ⟨2 * t₂.1 + 1, hp2⟩ :=
          Subtype.ext (by simp [quotientForwardVert_def, h2])
        rw [e1, e2]; exact hSadj
    have hnoIso1 : NoIsolated S₁.coe :=
      noIsolated_of_iso (quotientForwardMap hspec hx hpat φ).2.1.some.symm hspec.T_noIso
    have hsub_verts : S₁.verts ⊆ S.1.verts := fun v hv => by
      obtain ⟨w, hw⟩ := hnoIso1 ⟨v, hv⟩
      exact S.1.edge_vert (hsub_adj v w.1 hw)
    have hverts_eq : S₁.verts = S.1.verts := by
      have hle : S₁.verts.toFinset ⊆ S.1.verts.toFinset := fun v hv =>
        Set.mem_toFinset.mpr (hsub_verts (Set.mem_toFinset.mp hv))
      have hcard : S₁.verts.toFinset.card = S.1.verts.toFinset.card := by
        rw [Set.toFinset_card, Set.toFinset_card]
        exact Fintype.card_congr ((quotientForwardMap hspec hx hpat φ).2.1.some.toEquiv.trans
          S.2.1.some.toEquiv.symm)
      have heq_f := Finset.eq_of_subset_of_card_le hle hcard.ge
      ext v; rw [← Set.mem_toFinset, ← Set.mem_toFinset, heq_f]
    have hadj_eq : ∀ u v, S₁.Adj u v ↔ S.1.Adj u v := by
      let fE : S₁.coe.edgeSet → S.1.coe.edgeSet := fun ⟨e, he⟩ =>
        ⟨e.map (fun w => ⟨w.1, hsub_verts w.2⟩), by
          induction e using Sym2.ind with
          | _ a b => exact hsub_adj a.1 b.1 he⟩
      have hfE_inj : Function.Injective fE := by
        rintro ⟨e₁, h1⟩ ⟨e₂, h2⟩ heq
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have hs := congrArg Subtype.val heq
            apply Subtype.ext
            rcases Sym2.eq_iff.mp hs with ⟨p1, p2⟩ | ⟨p1, p2⟩
            · exact Sym2.eq_iff.mpr (Or.inl
                ⟨Subtype.ext (congrArg (fun x : S.1.verts => x.1) p1),
                 Subtype.ext (congrArg (fun x : S.1.verts => x.1) p2)⟩)
            · exact Sym2.eq_iff.mpr (Or.inr
                ⟨Subtype.ext (congrArg (fun x : S.1.verts => x.1) p1),
                 Subtype.ext (congrArg (fun x : S.1.verts => x.1) p2)⟩)
      have hfE_bij : Function.Bijective fE :=
        (Fintype.bijective_iff_injective_and_card fE).mpr ⟨hfE_inj,
          Fintype.card_congr ((quotientForwardMap hspec hx hpat φ).2.1.some.mapEdgeSet.trans
            S.2.1.some.mapEdgeSet.symm)⟩
      intro u v
      refine ⟨hsub_adj u v, fun hSadj => ?_⟩
      obtain ⟨⟨e₁, h1⟩, he₁⟩ := hfE_bij.2
        ⟨s(⟨u, S.1.edge_vert hSadj⟩, ⟨v, S.1.edge_vert hSadj.symm⟩), hSadj⟩
      induction e₁ using Sym2.ind with
      | _ a b =>
        have hs := congrArg Subtype.val he₁
        have h1' : S₁.Adj a.1 b.1 := h1
        rcases Sym2.eq_iff.mp hs with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · have hu : a.1 = u := congrArg (fun x : S.1.verts => x.1) p1
          have hv : b.1 = v := congrArg (fun x : S.1.verts => x.1) p2
          rw [← hu, ← hv]; exact h1'
        · have hu : a.1 = v := congrArg (fun x : S.1.verts => x.1) p1
          have hv : b.1 = u := congrArg (fun x : S.1.verts => x.1) p2
          rw [← hu, ← hv]; exact h1'.symm
    ext u v
    · exact Set.ext_iff.mp hverts_eq u
    · exact hadj_eq u v

/-! ### 6. Counting Corollaries: Exact Bijection & Mod-2 Involution -/

/-- **Exact-Bijection Corollary** (used by `TreeCaseH` and `TreeCaseStar`): if every rainbow
`T`-copy `S` has `rainbow_inducedFracture S = coreFracture hspec` and attaches every cross edge to
the core endpoint of its `C`-incident vertex, then the rainbow `T`-copies biject with
`ColEmb (Q ♯ τ, c_τ) (G, c)`. -/
theorem quotientHost_rainbow_card_eq (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q)
    (hunique : ∀ (S : {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g T.induced) ∧ (quotientHost ((T, coreMap), x)).2.IsRainbow S}),
      rainbow_inducedFracture hspec S.2.1 S.2.2 = coreFracture hspec ∧
      (∀ {z y y' : ℕ} (hz : z ∈ T.vertices) (hzn : z ∉ coreVerts coreMap)
        (hy : y ∈ coreVerts coreMap) (hy' : y' ∈ coreVerts coreMap)
        (hzy : T.toSimpleGraph.Adj z y) (hyy' : T.toSimpleGraph.Adj y y'),
        rainbow_crossTarget hspec S.2.1 S.2.2 hz hzn hy hzy =
          rainbow_coreEndpt hspec S.2.1 S.2.2 hy hy' hyy')) :
    Nat.card {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g T.induced) ∧ (quotientHost ((T, coreMap), x)).2.IsRainbow S} =
      colEmbCount (canonicalCol Q.induced (coreFracture hspec))
        (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices}) := by
  have hbij : Function.Bijective (quotientForwardMap hspec hx hpat) :=
    ⟨quotientForwardMap_injective hspec hx hpat, fun S =>
      (quotientRainbow_mem_range_iff hspec hx hpat S).mpr (hunique S)⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

private theorem card_odd_iff_of_inj_and_involution {α β : Type} [Finite α] [Finite β]
    (f : β → α) (hf : Function.Injective f)
    (ι : {a : α // a ∉ Set.range f} → {a : α // a ∉ Set.range f})
    (hinv : Function.Involutive ι) (hfp : ∀ a, ι a ≠ a) :
    Odd (Nat.card α) ↔ Odd (Nat.card β) := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let Good : Finset α := Finset.univ.filter fun a => a ∈ Set.range f
  let Bad : Finset α := Finset.univ.filter fun a => a ∉ Set.range f
  have hsplit : Fintype.card α = Good.card + Bad.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hgood_card : Good.card = Fintype.card β := by
    refine (Finset.card_bij (fun b _ => f b)
      (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, rfl⟩⟩)
      (fun _ _ _ _ h => hf h)
      (fun a ha => by
        obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp ha).2
        exact ⟨b, Finset.mem_univ _, rfl⟩)).symm
  have hbad_even : Even Bad.card := by
    let γ := {a : α // a ∉ Set.range f}
    have hcard_eq : Bad.card = Fintype.card γ := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨a, ha⟩ => ⟨a, (Finset.mem_filter.mp ha).2⟩
          invFun := fun ⟨a, ha⟩ => ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_eq]
    have heven : ∀ (s : Finset γ), (∀ a ∈ s, ι a ∈ s) → Even s.card := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        intro hcl
        by_cases hemp : s = ∅
        · subst hemp; exact ⟨0, rfl⟩
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hia : ι a ∈ s := hcl a ha
          have hne : ι a ≠ a := hfp a
          let s' := (s.erase a).erase (ι a)
          have hsub : s' ⊂ s := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h => ?_⟩
            · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
            · have : a ∈ s' := h ▸ ha
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
          have hcl' : ∀ b ∈ s', ι b ∈ s' := by
            intro b hb
            have hb1 := Finset.mem_erase.mp hb
            have hb2 := Finset.mem_erase.mp hb1.2
            refine Finset.mem_erase.mpr ⟨fun h => hb2.1 (by rw [← hinv b, h, hinv a]),
              Finset.mem_erase.mpr ⟨fun h => hb1.1 (by rw [← hinv b, h]),
                hcl b hb2.2⟩⟩
          obtain ⟨k, hk⟩ := ih s' hsub hcl'
          have hcard_s : s.card = s'.card + 2 := by
            have h1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
            have h2 : s'.card + 1 = (s.erase a).card :=
              Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne, hia⟩)
            omega
          exact ⟨k + 1, by omega⟩
    exact heven Finset.univ (fun _ _ => Finset.mem_univ _)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsplit, hgood_card]
  rcases hbad_even with ⟨k, hk⟩
  rw [hk]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m - k, by omega⟩
  · rintro ⟨m, hm⟩; exact ⟨m + k, by omega⟩

/-- **Mod-2 Involution Corollary** (used by `TreeCaseFork`): if there is a fixed-point-free
involution on the rainbow `T`-copies outside `Set.range (quotientForwardMap hspec hx hpat)`, then
the number of rainbow `T`-copies has the same parity as `#ColEmb((Q ♯ τ, c_τ) → (G, c))`. -/
theorem quotientHost_rainbow_odd_iff_of_involution (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q)
    (ι : {S : {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g T.induced) ∧ (quotientHost ((T, coreMap), x)).2.IsRainbow S} //
        S ∉ Set.range (quotientForwardMap hspec hx hpat)} →
      {S : {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g T.induced) ∧ (quotientHost ((T, coreMap), x)).2.IsRainbow S} //
        S ∉ Set.range (quotientForwardMap hspec hx hpat)})
    (hinv : Function.Involutive ι)
    (hfp : ∀ S, ι S ≠ S) :
    Odd (Nat.card {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g T.induced) ∧ (quotientHost ((T, coreMap), x)).2.IsRainbow S}) ↔
      Odd (colEmbCount (canonicalCol Q.induced (coreFracture hspec))
        (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices})) := by
  have hfin : Finite (ColEmb (canonicalCol Q.induced (coreFracture hspec))
      (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices})) :=
    Finite.of_injective
      (fun φ => (φ.toHom : FractureVert Q.induced (coreFracture hspec) →
        {v // v ∈ x.host.vertices}))
      (fun φ₁ φ₂ h => by ext v; exact congrArg Subtype.val (congrFun h v))
  rw [colEmbCount_def]
  exact card_odd_iff_of_inj_and_involution (quotientForwardMap hspec hx hpat)
    (quotientForwardMap_injective hspec hx hpat) ι hinv hfp

end ReverseStructure

end Papers.arxiv_2301_01696
