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


public import Papers.arxiv_2301_01696.TreeCaseForkValid
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 3 (Forks): Bridge Endpoint Degree & Orientation Dichotomy

Proves `fork_valid_orient_dichot`: in any valid (`¬ForkInvalid`) rainbow `T`-copy `S`,
every `xB idx ≠ z idx` has degree `1`, and every bridge `E_v^a` satisfies either
Orientation 0 (`xB (2v+1) = z (2v+1) ∧ xB (2v) ≠ z (2v)`) or
Orientation 1 (`xB (2v) = z (2v) ∧ xB (2v+1) ≠ z (2v+1)`).
Also exports `fork_odd_emb_all` and `fork_odd_adj_of_val` for reuse in `TreeCaseForkOrient`
and `TreeCaseFork`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

section ForkOrientAux

/-- Every non-core vertex `w ∈ T.vertices` (`w ∉ C`) appears as `2 * w + 1` in any rainbow
`T`-copy `S`, and adjacency between non-core vertices is preserved verbatim on odd vertices. -/
theorem fork_odd_emb_spec {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S) :
    let C := coreVerts (forkCoreMap k a b sources raysA raysB)
    (∀ w : {v // v ∈ T.vertices}, w.1 ∉ C →
      ∃ hwV, (⟨2 * w.1 + 1, hwV⟩ : {z // z ∈ _}) ∈ S.verts) ∧
    (∀ (w₁ w₂ : {v // v ∈ T.vertices}), w₁.1 ∉ C → w₂.1 ∉ C →
      ∀ (u₁ u₂ : S.verts), u₁.1.1 = 2 * w₁.1 + 1 → u₂.1.1 = 2 * w₂.1 + 1 →
        (T.induced.Adj w₁ w₂ ↔ S.coe.Adj u₁ u₂)) := by
  classical
  let N := 2 * k * (2 * k)
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  have hk := hw.hk
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  obtain ⟨eIso⟩ := hIso
  have hodd_all : ∀ w : {v // v ∈ T.vertices}, w.1 ∉ C →
      ∃ hwV, (⟨2 * w.1 + 1, hwV⟩ : {z // z ∈ _}) ∈ S.verts := fun w hwn => by
    have hne_deg : ∃ y ∈ T.vertices, T.toSimpleGraph.Adj w.1 y := by
      obtain ⟨p⟩ := hT.1 w ⟨sources.getD 0 0, forkSource_mem_T hw (by omega)⟩
      cases p with
      | nil => exact absurd (forkSource_mem_C hw (by omega)) hwn
      | @cons _ y _ hadj _ => exact ⟨y.1, y.2, hadj⟩
    rcases hne_deg with ⟨y, hyV, hwy⟩
    by_cases hyC : y ∈ C
    · have hct := (rainbow_crossTarget_spec hspec ⟨eIso⟩ hRain w.2 hwn hyC hwy).2
      exact ⟨hct.choose, S.edge_vert hct.choose_spec.choose_spec⟩
    · have hne : w.1 ≠ y := T.toSimpleGraph.ne_of_adj hwy
      have hmem : ordPair w.1 y ∈ canonicalEdges T := (mem_canonicalEdges_iff T _).mpr
        ⟨by simp only [ordPair_def]; split_ifs <;> omega,
         by simp only [ordPair_def]; split_ifs; exacts [w.2, hyV],
         by simp only [ordPair_def]; split_ifs; exacts [hyV, w.2],
         by simp only [ordPair_def]; split_ifs; exacts [hwy, hwy.symm]⟩
      obtain ⟨⟨_, _⟩, ⟨a₁, a₂, _, hcol⟩, _⟩ :=
        quotientRainbow_unique_edge_of_color hspec ⟨eIso⟩ hRain (List.idxOf_lt_length_of_mem hmem)
      rw [quotientHost_hasEdgeColor_iff] at hcol
      rcases hcol with ⟨e', he', hidx', hcase⟩
      have heq : e' = ordPair w.1 y := by
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem he')
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        have g1' : (canonicalEdges T)[(canonicalEdges T).idxOf (ordPair w.1 y)]'
            (List.idxOf_lt_length_of_mem hmem) = e' := by simpa [hidx'.symm] using g1
        exact g1'.symm.trans g2
      subst heq
      have h1nc : (ordPair w.1 y).1 ∉ C := by simp only [ordPair_def]; split_ifs; exacts [hwn, hyC]
      have h2nc : (ordPair w.1 y).2 ∉ C := by simp only [ordPair_def]; split_ifs; exacts [hyC, hwn]
      rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact absurd h1 h1nc
      · exact absurd h1 h1nc
      · exact absurd h2 h2nc
      · simp only [ordPair_def] at h1 h2; split_ifs at h1 h2
        · exact ⟨by rw [← h1]; exact a₁.1.2, by
            have : (⟨2 * w.1 + 1, by rw [← h1]; exact a₁.1.2⟩ : {z // z ∈ _}) = a₁.1 :=
              Subtype.ext h1.symm
            rw [this]; exact a₁.2⟩
        · exact ⟨by rw [← h2]; exact a₂.1.2, by
            have : (⟨2 * w.1 + 1, by rw [← h2]; exact a₂.1.2⟩ : {z // z ∈ _}) = a₂.1 :=
              Subtype.ext h2.symm
            rw [this]; exact a₂.2⟩
      · simp only [ordPair_def] at h1 h2; split_ifs at h1 h2
        · exact ⟨by rw [← h2]; exact a₂.1.2, by
            have : (⟨2 * w.1 + 1, by rw [← h2]; exact a₂.1.2⟩ : {z // z ∈ _}) = a₂.1 :=
              Subtype.ext h2.symm
            rw [this]; exact a₂.2⟩
        · exact ⟨by rw [← h1]; exact a₁.1.2, by
            have : (⟨2 * w.1 + 1, by rw [← h1]; exact a₁.1.2⟩ : {z // z ∈ _}) = a₁.1 :=
              Subtype.ext h1.symm
            rw [this]; exact a₁.2⟩
  let embOdd : {w : {v // v ∈ T.vertices} // w.1 ∉ C} → S.verts := fun w =>
    ⟨⟨2 * w.1.1 + 1, (hodd_all w.1 w.2).choose⟩, (hodd_all w.1 w.2).choose_spec⟩
  have hodd_adj : ∀ (w₁ w₂ : {v // v ∈ T.vertices}) (h1 : w₁.1 ∉ C) (h2 : w₂.1 ∉ C),
      T.induced.Adj w₁ w₂ ↔ S.coe.Adj (embOdd ⟨w₁, h1⟩) (embOdd ⟨w₂, h2⟩) := by
    intro w₁ w₂ h1 h2
    constructor
    · intro hadj
      have hne : w₁.1 ≠ w₂.1 := T.toSimpleGraph.ne_of_adj hadj
      have hmem : ordPair w₁.1 w₂.1 ∈ canonicalEdges T := (mem_canonicalEdges_iff T _).mpr
        ⟨by simp only [ordPair_def]; split_ifs <;> omega,
         by simp only [ordPair_def]; split_ifs; exacts [w₁.2, w₂.2],
         by simp only [ordPair_def]; split_ifs; exacts [w₂.2, w₁.2],
         by simp only [ordPair_def]; split_ifs; exacts [hadj, hadj.symm]⟩
      obtain ⟨⟨_, hs⟩, ⟨a₁, a₂, hse, hcol⟩, _⟩ :=
        quotientRainbow_unique_edge_of_color hspec ⟨eIso⟩ hRain (List.idxOf_lt_length_of_mem hmem)
      rw [quotientHost_hasEdgeColor_iff] at hcol
      rcases hcol with ⟨e', he', hidx', hcase⟩
      have heq : e' = ordPair w₁.1 w₂.1 := by
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem he')
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        have g1' : (canonicalEdges T)[(canonicalEdges T).idxOf (ordPair w₁.1 w₂.1)]'
            (List.idxOf_lt_length_of_mem hmem) = e' := by simpa [hidx'.symm] using g1
        exact g1'.symm.trans g2
      subst heq
      have h1nc : (ordPair w₁.1 w₂.1).1 ∉ C := by
        simp only [ordPair_def]; split_ifs; exacts [h1, h2]
      have h2nc : (ordPair w₁.1 w₂.1).2 ∉ C := by
        simp only [ordPair_def]; split_ifs; exacts [h2, h1]
      have hs_adj : S.coe.Adj a₁ a₂ := by
        dsimp only at hse; rw [hse, SimpleGraph.mem_edgeSet] at hs; exact hs
      rcases hcase with ⟨hc1, _⟩ | ⟨hc1, _⟩ | ⟨_, hc2, _⟩ | ⟨_, _, ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩⟩
      · exact absurd hc1 h1nc
      · exact absurd hc1 h1nc
      · exact absurd hc2 h2nc
      · simp only [ordPair_def] at ha1 ha2; split_ifs at ha1 ha2
        · have e1 : a₁ = embOdd ⟨w₁, h1⟩ := Subtype.ext (Subtype.ext ha1)
          have e2 : a₂ = embOdd ⟨w₂, h2⟩ := Subtype.ext (Subtype.ext ha2)
          rwa [e1, e2] at hs_adj
        · have e1 : a₁ = embOdd ⟨w₂, h2⟩ := Subtype.ext (Subtype.ext ha1)
          have e2 : a₂ = embOdd ⟨w₁, h1⟩ := Subtype.ext (Subtype.ext ha2)
          rw [e1, e2] at hs_adj; exact hs_adj.symm
      · simp only [ordPair_def] at ha1 ha2; split_ifs at ha1 ha2
        · have e1 : a₁ = embOdd ⟨w₂, h2⟩ := Subtype.ext (Subtype.ext ha1)
          have e2 : a₂ = embOdd ⟨w₁, h1⟩ := Subtype.ext (Subtype.ext ha2)
          rw [e1, e2] at hs_adj; exact hs_adj.symm
        · have e1 : a₁ = embOdd ⟨w₁, h1⟩ := Subtype.ext (Subtype.ext ha1)
          have e2 : a₂ = embOdd ⟨w₂, h2⟩ := Subtype.ext (Subtype.ext ha2)
          rwa [e1, e2] at hs_adj
    · intro hadj
      obtain ⟨_, _, hcol⟩ := quotientRainbow_edge_has_color hadj
      rw [quotientHost_hasEdgeColor_iff] at hcol
      rcases hcol with ⟨e', he', _, hcase⟩
      have heT := (mem_canonicalEdges_iff T e').mp he'
      rcases hcase with ⟨_, _, _, _, _, _, _, _, h1', _⟩ |
          ⟨_, _, _, _, _, ⟨h1', _⟩ | ⟨_, h2'⟩⟩ | ⟨_, _, _, _, _, ⟨h1', _⟩ | ⟨_, h2'⟩⟩ |
          ⟨_, _, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
      · dsimp only [embOdd] at h1'; omega
      · dsimp only [embOdd] at h1'; omega
      · dsimp only [embOdd] at h2'; omega
      · dsimp only [embOdd] at h1'; omega
      · dsimp only [embOdd] at h2'; omega
      · dsimp only [embOdd] at h1' h2'
        have e1 : w₁.1 = e'.1 := by omega
        have e2 : w₂.1 = e'.2 := by omega
        change T.toSimpleGraph.Adj w₁.1 w₂.1; rw [e1, e2]; exact heT.2.2.2
      · dsimp only [embOdd] at h1' h2'
        have e1 : w₁.1 = e'.2 := by omega
        have e2 : w₂.1 = e'.1 := by omega
        change T.toSimpleGraph.Adj w₁.1 w₂.1; rw [e1, e2]; exact heT.2.2.2.symm
  refine ⟨hodd_all, fun w₁ w₂ h1 h2 u₁ u₂ hu₁ hu₂ => ?_⟩
  have e1 : u₁ = embOdd ⟨w₁, h1⟩ := Subtype.ext (Subtype.ext hu₁)
  have e2 : u₂ = embOdd ⟨w₂, h2⟩ := Subtype.ext (Subtype.ext hu₂)
  rw [e1, e2]; exact hodd_adj w₁ w₂ h1 h2

/-- Core of `fork_valid_orient_dichot`, parameterized abstractly over `S.coe.LocallyFinite`. -/
private theorem fork_valid_orient_dichot_aux {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    {instLF instLF1 : S.coe.LocallyFinite}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    (hClaims : have : S.coe.LocallyFinite := instLF1
      let N := 2 * k * (2 * k)
      let C := coreVerts (forkCoreMap k a b sources raysA raysB)
      let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
      ∃ (z xB : Fin (2 * N) → S.verts) (leafS leafM leafL : Fin N → S.verts),
        (∀ idx : Fin (2 * N), (z idx).1.1 % 2 = 0 ∧ col (z idx) = forkSourceColor idx.1 ∧
          3 ≤ S.coe.degree (z idx) ∧
          ∃ hp : S.verts, hp.1.1 = 2 * (forkParent hT hw idx.1 idx.2).1 + 1 ∧
            S.coe.Adj (z idx) hp) ∧
        (∀ u : S.verts, u.1.1 % 2 = 0 → (3 ≤ S.coe.degree u ↔ ∃ idx : Fin (2 * N), u = z idx)) ∧
        (∀ idx : Fin (2 * N), (xB idx).1.1 % 2 = 0 ∧ col (xB idx) = forkSourceColor idx.1 ∧
          ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
            u = z idx ∨ u = xB idx) ∧
        Function.Injective leafS ∧ Function.Injective leafM ∧ Function.Injective leafL ∧
        (∀ v : Fin N,
          (∃ R : S.coe.Walk (z ⟨2 * v.1, by omega⟩) (leafS v), IsRay S.coe a R ∧
            ∀ d ≤ a, (R.getVert d).1.1 % 2 = 0 ∧
              col (R.getVert d) = (if d = 0 then forkV1 v.1
                else if d < a then forkSInt k a v.1 d else forkMid k a b 0 v.1)) ∧
          (∃ R : S.coe.Walk (z ⟨2 * v.1, by omega⟩) (leafM v), IsRay S.coe b R ∧
            ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
              col (R.getVert d) = (if d = 0 then forkV1 v.1
                else if d < b then forkMInt k a b v.1 d else forkMid k a b 1 v.1)) ∧
          (∃ R : S.coe.Walk (z ⟨2 * v.1 + 1, by omega⟩) (leafL v), IsRay S.coe b R ∧
            ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
              col (R.getVert d) = (if d = 0 then forkV2 v.1
                else if d < b then forkLInt k a b v.1 d else forkMid k a b 2 v.1))) ∧
        (∀ (idx : Fin (2 * N)) (r₁ : {w // w ∈ T.vertices}), r₁.1 ∉ C →
          T.toSimpleGraph.Adj r₁.1 (sources.getD idx.1 0) →
          ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
            (∃ w : S.verts, w.1.1 = 2 * r₁.1 + 1 ∧ S.coe.Adj u w) → u = z idx) ∧
        (∀ v : Fin N,
          ∃ W : S.coe.Walk (xB ⟨2 * v.1 + 1, by omega⟩) (xB ⟨2 * v.1, by omega⟩),
            W.IsPath ∧ W.length = a ∧
            (∀ d ≤ a, (W.getVert d).1.1 % 2 = 0 ∧
              col (W.getVert d) = (if d = 0 then forkV2 v.1
                else if d < a then forkBInt k a b v.1 d else forkV1 v.1)) ∧
            (∀ d, 0 < d → d < a → S.coe.degree (W.getVert d) = 2))) :
    have : S.coe.LocallyFinite := instLF
    let N := 2 * k * (2 * k)
    let C := coreVerts (forkCoreMap k a b sources raysA raysB)
    let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
    ∃ (z xB : Fin (2 * N) → S.verts) (leafS leafM leafL : Fin N → S.verts),
      (∀ idx : Fin (2 * N), (z idx).1.1 % 2 = 0 ∧ col (z idx) = forkSourceColor idx.1 ∧
        3 ≤ S.coe.degree (z idx) ∧
        ∃ hp : S.verts, hp.1.1 = 2 * (forkParent hT hw idx.1 idx.2).1 + 1 ∧
          S.coe.Adj (z idx) hp) ∧
      (∀ u : S.verts, u.1.1 % 2 = 0 → (3 ≤ S.coe.degree u ↔ ∃ idx : Fin (2 * N), u = z idx)) ∧
      (∀ idx : Fin (2 * N), (xB idx).1.1 % 2 = 0 ∧ col (xB idx) = forkSourceColor idx.1 ∧
        ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
          u = z idx ∨ u = xB idx) ∧
      Function.Injective leafS ∧ Function.Injective leafM ∧ Function.Injective leafL ∧
      (∀ v : Fin N,
        (∃ R : S.coe.Walk (z ⟨2 * v.1, by omega⟩) (leafS v), IsRay S.coe a R ∧
          ∀ d ≤ a, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV1 v.1
              else if d < a then forkSInt k a v.1 d else forkMid k a b 0 v.1)) ∧
        (∃ R : S.coe.Walk (z ⟨2 * v.1, by omega⟩) (leafM v), IsRay S.coe b R ∧
          ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV1 v.1
              else if d < b then forkMInt k a b v.1 d else forkMid k a b 1 v.1)) ∧
        (∃ R : S.coe.Walk (z ⟨2 * v.1 + 1, by omega⟩) (leafL v), IsRay S.coe b R ∧
          ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV2 v.1
              else if d < b then forkLInt k a b v.1 d else forkMid k a b 2 v.1))) ∧
      (∀ (idx : Fin (2 * N)) (r₁ : {w // w ∈ T.vertices}), r₁.1 ∉ C →
        T.toSimpleGraph.Adj r₁.1 (sources.getD idx.1 0) →
        ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
          (∃ w : S.verts, w.1.1 = 2 * r₁.1 + 1 ∧ S.coe.Adj u w) → u = z idx) ∧
      (∀ v : Fin N,
        ∃ W : S.coe.Walk (xB ⟨2 * v.1 + 1, by omega⟩) (xB ⟨2 * v.1, by omega⟩),
          W.IsPath ∧ W.length = a ∧
          (∀ d ≤ a, (W.getVert d).1.1 % 2 = 0 ∧
            col (W.getVert d) = (if d = 0 then forkV2 v.1
              else if d < a then forkBInt k a b v.1 d else forkV1 v.1)) ∧
          (∀ d, 0 < d → d < a → S.coe.degree (W.getVert d) = 2)) ∧
      (∀ idx : Fin (2 * N), xB idx ≠ z idx → S.coe.degree (xB idx) = 1) ∧
      (∀ v : Fin N,
        (xB ⟨2 * v.1 + 1, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩ ∧
          xB ⟨2 * v.1, by omega⟩ ≠ z ⟨2 * v.1, by omega⟩) ∨
        (xB ⟨2 * v.1, by omega⟩ = z ⟨2 * v.1, by omega⟩ ∧
          xB ⟨2 * v.1 + 1, by omega⟩ ≠ z ⟨2 * v.1 + 1, by omega⟩)) := by
  let _ : S.coe.LocallyFinite := instLF
  cases Subsingleton.elim instLF1 instLF
  let N := 2 * k * (2 * k)
  let Q := forkQ k a b
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
  have hk := hw.hk
  have ha := hw.ha
  have hab := hw.hab
  have hb : 1 ≤ b := by omega
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  have hsrcCol_inj : ∀ {i₁ i₂ : ℕ}, forkSourceColor i₁ = forkSourceColor i₂ → i₁ = i₂ := by
    intro i₁ i₂ h; simp only [forkSourceColor_def] at h
    split_ifs at h with h1 h2 h2
    all_goals try simp only [forkV1_def] at h
    all_goals try simp only [forkV2_def] at h
    all_goals omega
  obtain ⟨eIso⟩ := hIso
  have hS_tree : S.coe.IsTree := iso_isTree eIso hT
  have hS_src : ∃ w : S.verts, 3 ≤ S.coe.degree w := by
    have hs0 := forkSource_mem_T hw (by omega : 0 < 2 * N)
    have hm0 : sources.getD 0 0 ∈ sources := by
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]; exact List.getElem_mem _
    refine ⟨eIso.symm ⟨sources.getD 0 0, hs0⟩, ?_⟩
    have hd := eIso.degree_eq (eIso.symm ⟨sources.getD 0 0, hs0⟩)
    rw [eIso.apply_symm_apply] at hd; rw [← hd]; exact (hw.hsrc_fork _ hm0).2.2.1
  -- Unpack `fork_valid_claims`.
  obtain ⟨z, xB, leafS, leafM, leafL, hz_sp, heven_src, hxB_sub,
      hS_inj, hM_inj, hL_inj, hR_all, huniv_nonCore, hB_unbroken⟩ := hClaims
  have hz_inj : Function.Injective z := fun i₁ i₂ h => by
    have hc : col (z i₁) = col (z i₂) := congrArg col h
    have h1 := (hz_sp i₁).2.1; have h2 := (hz_sp i₂).2.1
    dsimp only [col] at hc; dsimp only at h1 h2; rw [h1, h2] at hc
    exact Fin.ext (hsrcCol_inj hc)
  -- Canonical odd embedding `embOdd` for all `w ∉ C`, with degree & adjacency preservation.
  obtain ⟨hodd_all, hodd_adj_val⟩ := fork_odd_emb_spec hT hw hspec ⟨eIso⟩ hRain
  let embOdd : {w : {v // v ∈ T.vertices} // w.1 ∉ C} → S.verts := fun w =>
    ⟨⟨2 * w.1.1 + 1, (hodd_all w.1 w.2).choose⟩, (hodd_all w.1 w.2).choose_spec⟩
  have hembOdd_inj : Function.Injective embOdd := fun w₁ w₂ h => by
    have := congrArg (fun u : S.verts => u.1.1) h; dsimp only [embOdd] at this
    exact Subtype.ext (Subtype.ext (by omega))
  have hodd_adj : ∀ (w₁ w₂ : {v // v ∈ T.vertices}) (h1 : w₁.1 ∉ C) (h2 : w₂.1 ∉ C),
      T.induced.Adj w₁ w₂ ↔ S.coe.Adj (embOdd ⟨w₁, h1⟩) (embOdd ⟨w₂, h2⟩) :=
    fun w₁ w₂ h1 h2 => hodd_adj_val w₁ w₂ h1 h2 _ _ rfl rfl
  have hodd_is_emb : ∀ u : S.verts, u.1.1 % 2 = 1 →
      ∃ (w : {v // v ∈ T.vertices}) (hwn : w.1 ∉ C), u = embOdd ⟨w, hwn⟩ := fun u huo => by
    rcases (quotientHost_mem_vertices_iff u.1.1).mp u.1.2 with ⟨g, _, hg⟩ | ⟨w, hwV, hwn, hwu⟩
    · omega
    · exact ⟨⟨w, hwV⟩, hwn, Subtype.ext (Subtype.ext (by dsimp only [embOdd]; exact hwu))⟩
  -- Helper: any even vertex adjacent to an odd vertex `embOdd w` is some `z idx` (hence `deg ≥ 3`)!
  have hev_adj_odd_is_z : ∀ (u w : S.verts), u.1.1 % 2 = 0 → w.1.1 % 2 = 1 →
      S.coe.Adj u w → ∃ idx : Fin (2 * N), u = z idx ∧
        T.toSimpleGraph.Adj (w.1.1 / 2) (sources.getD idx.1 0) := by
    intro u w hue hwo huw
    rcases fork_even_adj_char hw hspec hcross_src hx hpat hue huw with
      ⟨hwe, _⟩ | ⟨_, idx, hidx, hcu, hwT, hwNC, hadjT⟩
    · omega
    · exact ⟨⟨idx, hidx⟩,
        huniv_nonCore ⟨idx, hidx⟩ ⟨w.1.1 / 2, hwT⟩ hwNC hadjT u hue hcu
          ⟨w, by dsimp only; omega, huw⟩, hadjT⟩
  -- Helper: every `z idx` is adjacent to `embOdd (forkParent idx)`.
  have hz_adj_par : ∀ idx : Fin (2 * N),
      S.coe.Adj (z idx) (embOdd ⟨forkParent hT hw idx.1 idx.2,
        forkParent_not_mem_C hT hw idx.2⟩) := fun idx => by
    obtain ⟨hp, hp_val, hadj⟩ := (hz_sp idx).2.2.2
    have hEq : hp = embOdd ⟨forkParent hT hw idx.1 idx.2, forkParent_not_mem_C hT hw idx.2⟩ :=
      Subtype.ext (Subtype.ext (by dsimp only [embOdd]; exact hp_val))
    rwa [← hEq]
  -- Helper: `xB idx ≠ z idx → S.coe.degree (xB idx) = 1`!
  have hxB_deg1 : ∀ idx : Fin (2 * N), xB idx ≠ z idx → S.coe.degree (xB idx) = 1 := by
    intro idx hne
    let v : Fin N := ⟨idx.1 / 2, by omega⟩
    obtain ⟨W, hWp, hWlen, hWcol, _⟩ := hB_unbroken v
    have hx_ev := (hxB_sub idx).1
    have hx_col := (hxB_sub idx).2.1
    -- The unique neighbour of `xB idx` along `E_v^a` is `W.getVert (a - 1)` (if `2 ∣ idx`) or
    -- `W.getVert 1` (if `2 ∤ idx`).
    have hray_edge_u : ∀ {u₀ ℓ₀ : S.verts} {len : ℕ} (hlen : 1 ≤ len) (R : S.coe.Walk u₀ ℓ₀),
        IsRay S.coe len R → (∀ d, d ≤ len → (R.getVert d).1.1 % 2 = 0) →
        ∀ (u w : S.verts), u.1.1 % 2 = 0 → w.1.1 % 2 = 0 → S.coe.Adj u w →
          col u = col u₀ → col w = col (R.getVert 1) → u = u₀ := by
      intro u₀ ℓ₀ len hlen R hR hRev u w hue hwe huw hcu hcw
      rcases fork_even_adj_char hw hspec hcross_src hx hpat hue huw with
        ⟨_, hq1, hq2, hqadj⟩ | ⟨hwo, _⟩
      · obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain hq1 hq2 hqadj
        have h01 : S.coe.Adj u₀ (R.getVert 1) := by
          have := R.adj_getVert_succ (i := 0) (by have := hR.1.2.1; omega)
          rwa [R.getVert_zero] at this
        have h1 := huniq (u, w) ⟨hue, hwe, rfl, rfl, huw⟩
        have h2 := huniq (u₀, R.getVert 1)
          ⟨by have h0 := hRev 0 (Nat.zero_le _); rwa [R.getVert_zero] at h0, hRev 1 hlen,
            hcu.symm, hcw.symm, h01⟩
        exact congrArg Prod.fst (h1.trans h2.symm)
      · omega
    by_cases hev : idx.1 % 2 = 0
    · have hidx_eq : idx = ⟨2 * v.1, by omega⟩ := Fin.ext (by dsimp only [v]; omega)
      rw [hidx_eq] at hx_ev hx_col hne ⊢
      have hcol_x : col (xB ⟨2 * v.1, by omega⟩) = forkV1 v.1 := by
        dsimp only [col]; dsimp only at hx_col; rw [hx_col]; simp only [forkSourceColor_def]
        simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
      have hW_end : W.getVert a = xB ⟨2 * v.1, by omega⟩ := by
        simpa [hWlen] using W.getVert_length
      have hadjB : S.coe.Adj (xB ⟨2 * v.1, by omega⟩) (W.getVert (a - 1)) := by
        have h := (W.adj_getVert_succ (i := a - 1) (by omega)).symm
        rwa [show a - 1 + 1 = a by omega, hW_end] at h
      have huniq_n : ∀ w : S.verts, S.coe.Adj (xB ⟨2 * v.1, by omega⟩) w →
          w = W.getVert (a - 1) := by
        intro w hadj
        rcases fork_even_adj_char hw hspec hcross_src hx hpat hx_ev hadj with
          ⟨hw_ev, hq1, hq2, hqadj⟩ | ⟨hw_odd, idx', hidx', hcu', hwT, hwNC, hadjT⟩
        · have hqadj' : Q.toSimpleGraph.Adj (forkV1 v.1) (col w) := by
            change Q.toSimpleGraph.Adj (col (xB ⟨2 * v.1, by omega⟩)) (col w) at hqadj
            rwa [hcol_x] at hqadj
          rcases forkQ_adj_forkV1 ha hb v.2 hqadj' with hqS | hqM | hqB
          · exfalso
            obtain ⟨RS, hRS, hRScol⟩ := (hR_all v).1
            have hc1 : col (RS.getVert 1) = (if a = 1 then forkMid k a b 0 v.1
                else forkSInt k a v.1 1) := by
              have := (hRScol 1 ha).2
              by_cases ha1 : a = 1
              · simp only [ha1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
              · simp only [ha1, show ¬(1 = 0) by omega, show 1 < a by omega, ↓reduceIte] at this ⊢
                exact this
            have hc0 : col (z ⟨2 * v.1, by omega⟩) = forkV1 v.1 := by
              rw [← RS.getVert_zero]; exact (hRScol 0 (Nat.zero_le _)).2
            exact hne (hray_edge_u ha RS hRS (fun d hd => (hRScol d hd).1) _ w hx_ev hw_ev hadj
              (hcol_x.trans hc0.symm) (hqS.trans hc1.symm))
          · exfalso
            obtain ⟨RM, hRM, hRMcol⟩ := (hR_all v).2.1
            have hc1 : col (RM.getVert 1) = (if b = 1 then forkMid k a b 1 v.1
                else forkMInt k a b v.1 1) := by
              have := (hRMcol 1 hb).2
              by_cases hb1 : b = 1
              · simp only [hb1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
              · simp only [hb1, show ¬(1 = 0) by omega, show 1 < b by omega, ↓reduceIte] at this ⊢
                exact this
            have hc0 : col (z ⟨2 * v.1, by omega⟩) = forkV1 v.1 := by
              rw [← RM.getVert_zero]; exact (hRMcol 0 (Nat.zero_le _)).2
            exact hne (hray_edge_u hb RM hRM (fun d hd => (hRMcol d hd).1) _ w hx_ev hw_ev hadj
              (hcol_x.trans hc0.symm) (hqM.trans hc1.symm))
          · obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain hq1 hq2 hqadj
            have hcol_prev : col (W.getVert (a - 1)) = col w := by
              rw [hqB]; have := (hWcol (a - 1) (by omega)).2
              by_cases ha1 : a = 1
              · simp only [ha1, Nat.sub_self, ↓reduceIte] at this ⊢; exact this
              · simp only [ha1, show a - 1 ≠ 0 by omega, show a - 1 < a by omega,
                  ↓reduceIte] at this ⊢; exact this
            have h1 := huniq (xB ⟨2 * v.1, by omega⟩, w) ⟨hx_ev, hw_ev, rfl, rfl, hadj⟩
            have h2 := huniq (xB ⟨2 * v.1, by omega⟩, W.getVert (a - 1))
              ⟨hx_ev, (hWcol (a - 1) (by omega)).1, rfl, hcol_prev, hadjB⟩
            exact congrArg Prod.snd (h1.trans h2.symm)
        · exfalso
          have hi : idx' = 2 * v.1 := hsrcCol_inj (hcu'.symm.trans hx_col)
          subst hi
          exact hne (huniv_nonCore ⟨2 * v.1, by omega⟩ ⟨w.1.1 / 2, hwT⟩ hwNC hadjT _ hx_ev hx_col
            ⟨w, by dsimp only; omega, hadj⟩)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : S.coe.neighborFinset (xB ⟨2 * v.1, by omega⟩) = {W.getVert (a - 1)} := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨huniq_n w, fun h => h ▸ hadjB⟩
      rw [heq, Finset.card_singleton]
    · have hidx_eq : idx = ⟨2 * v.1 + 1, by omega⟩ := Fin.ext (by dsimp only [v]; omega)
      rw [hidx_eq] at hx_ev hx_col hne ⊢
      have hcol_x : col (xB ⟨2 * v.1 + 1, by omega⟩) = forkV2 v.1 := by
        dsimp only [col]; dsimp only at hx_col; rw [hx_col]; simp only [forkSourceColor_def]
        simp only [show ¬(2 * v.1 + 1) % 2 = 0 by omega, ↓reduceIte,
          show (2 * v.1 + 1) / 2 = v.1 by omega]
      have hadjB : S.coe.Adj (xB ⟨2 * v.1 + 1, by omega⟩) (W.getVert 1) := by
        have h := W.adj_getVert_succ (i := 0) (by omega)
        rwa [W.getVert_zero] at h
      have huniq_n : ∀ w : S.verts, S.coe.Adj (xB ⟨2 * v.1 + 1, by omega⟩) w →
          w = W.getVert 1 := by
        intro w hadj
        rcases fork_even_adj_char hw hspec hcross_src hx hpat hx_ev hadj with
          ⟨hw_ev, hq1, hq2, hqadj⟩ | ⟨hw_odd, idx', hidx', hcu', hwT, hwNC, hadjT⟩
        · have hqadj' : Q.toSimpleGraph.Adj (forkV2 v.1) (col w) := by
            change Q.toSimpleGraph.Adj (col (xB ⟨2 * v.1 + 1, by omega⟩)) (col w) at hqadj
            rwa [hcol_x] at hqadj
          rcases forkQ_adj_forkV2 ha hb v.2 hqadj' with hqB | hqL
          · obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain hq1 hq2 hqadj
            have hcol_next : col (W.getVert 1) = col w := by
              rw [hqB]; have := (hWcol 1 ha).2
              by_cases ha1 : a = 1
              · simp only [ha1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
              · simp only [ha1, show ¬(1 = 0) by omega, show 1 < a by omega, ↓reduceIte] at this ⊢
                exact this
            have h1 := huniq (xB ⟨2 * v.1 + 1, by omega⟩, w) ⟨hx_ev, hw_ev, rfl, rfl, hadj⟩
            have h2 := huniq (xB ⟨2 * v.1 + 1, by omega⟩, W.getVert 1)
              ⟨hx_ev, (hWcol 1 ha).1, rfl, hcol_next, hadjB⟩
            exact congrArg Prod.snd (h1.trans h2.symm)
          · exfalso
            obtain ⟨RL, hRL, hRLcol⟩ := (hR_all v).2.2
            have hc1 : col (RL.getVert 1) = (if b = 1 then forkMid k a b 2 v.1
                else forkLInt k a b v.1 1) := by
              have := (hRLcol 1 hb).2
              by_cases hb1 : b = 1
              · simp only [hb1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
              · simp only [hb1, show ¬(1 = 0) by omega, show 1 < b by omega, ↓reduceIte] at this ⊢
                exact this
            have hc0 : col (z ⟨2 * v.1 + 1, by omega⟩) = forkV2 v.1 := by
              rw [← RL.getVert_zero]; exact (hRLcol 0 (Nat.zero_le _)).2
            exact hne (hray_edge_u hb RL hRL (fun d hd => (hRLcol d hd).1) _ w hx_ev hw_ev hadj
              (hcol_x.trans hc0.symm) (hqL.trans hc1.symm))
        · exfalso
          have hi : idx' = 2 * v.1 + 1 := hsrcCol_inj (hcu'.symm.trans hx_col)
          subst hi
          exact hne (huniv_nonCore ⟨2 * v.1 + 1, by omega⟩ ⟨w.1.1 / 2, hwT⟩ hwNC hadjT _ hx_ev
            hx_col ⟨w, by dsimp only; omega, hadj⟩)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : S.coe.neighborFinset (xB ⟨2 * v.1 + 1, by omega⟩) = {W.getVert 1} := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨huniq_n w, fun h => h ▸ hadjB⟩
      rw [heq, Finset.card_singleton]
  -- Helper: in `T`, the unique path between `forkParent idx₁` and `forkParent idx₂` avoids `C`!
  have hpar_path_nc : ∀ (idx₁ idx₂ : Fin (2 * N)),
      let Q_T := hT.uniquePath (forkParent hT hw idx₁.1 idx₁.2) (forkParent hT hw idx₂.1 idx₂.2)
      ∀ d, d ≤ Q_T.length → (Q_T.getVert d).1 ∉ C := by
    intro idx₁ idx₂ Q_T d hd hwC
    have hpar_not_ray : ∀ (idx : Fin (2 * N)) (s' w' : {v // v ∈ T.vertices}),
        s'.1 ∈ sources → IsRayNbr T.induced s' w' →
        ∀ (m : ℕ) (ℓ : {v // v ∈ T.vertices}) (R : T.induced.Walk s' ℓ),
          IsRay T.induced m R → R.getVert 1 = w' →
          ∀ j, 1 ≤ j → j ≤ m → forkParent hT hw idx.1 idx.2 ≠ R.getVert j := by
      intro idx s' w' hs' _ m ℓ R hR hR1 j hj1 hjm heq
      have hpar_sp := forkParent_spec hT hw idx.2
      have hsrc_deg : 3 ≤ T.induced.degree ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩ := by
        have hm : sources.getD idx.1 0 ∈ sources := by
          rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact idx.2)]
          exact List.getElem_mem _
        exact (hw.hsrc_fork _ hm).2.2.1
      -- `R.getVert j` (`1 ≤ j ≤ m`) has ONLY neighbours in `R` (`deg ≤ 2`), and its ONLY neighbour
      -- of degree `≥ 3` can be `s' = R.getVert 0` (when `j = 1`)!
      have hadj_s : T.induced.Adj (R.getVert j) ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩ :=
        heq ▸ hpar_sp.1.symm
      have hRlen : R.length = m := hR.1.2.1
      by_cases hjm' : j = m
      · subst j
        have hdeg1 : T.induced.degree (R.getVert m) = 1 := by
          rw [← hRlen, R.getVert_length]; exact hR.2.2
        have hprev_adj : T.induced.Adj (R.getVert m) (R.getVert (m - 1)) := by
          have h := (R.adj_getVert_succ (i := m - 1) (by omega)).symm
          rwa [show m - 1 + 1 = m by omega] at h
        have hsub : ({R.getVert (m - 1)} : Finset {v // v ∈ T.vertices}) ⊆
            T.induced.neighborFinset (R.getVert m) :=
          Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hprev_adj)
        have heq_nb := Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdeg1])
        have hs_eq : ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩ = R.getVert (m - 1) :=
          Finset.mem_singleton.mp (heq_nb ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_s)
        by_cases hm1 : m = 1
        · subst hm1
          rw [Nat.sub_self, R.getVert_zero] at hs_eq
          exact hpar_sp.2 ⟨1, hpar_sp.1, ℓ, R.copy hs_eq.symm rfl, by
            have hcp : ∀ {a₁ a₂ b₁ : {v // v ∈ T.vertices}} (he : a₁ = a₂)
                (P : T.induced.Walk a₁ b₁), IsRay T.induced 1 P →
                IsRay T.induced 1 (P.copy he rfl) := by
              rintro _ _ _ rfl P hP; exact hP
            exact hcp hs_eq.symm R hR, by rw [SimpleGraph.Walk.getVert_copy]; exact heq.symm⟩
        · have hdeg2 := hR.1.2.2.2.2.2 (m - 1) (by omega) (by omega)
          rw [← hs_eq] at hdeg2; omega
      · have hdeg2 := hR.1.2.2.2.2.2 j (by omega) (by omega)
        have hprev_adj : T.induced.Adj (R.getVert j) (R.getVert (j - 1)) := by
          have h := (R.adj_getVert_succ (i := j - 1) (by omega)).symm
          rwa [show j - 1 + 1 = j by omega] at h
        have hnext_adj : T.induced.Adj (R.getVert j) (R.getVert (j + 1)) :=
          R.adj_getVert_succ (by omega)
        have hne_pn : R.getVert (j - 1) ≠ R.getVert (j + 1) := fun h => by
          rw [SimpleGraph.Walk.getVert_eq_support_getElem R (by omega),
            SimpleGraph.Walk.getVert_eq_support_getElem R (by omega)] at h
          have := hR.1.1.support_nodup.getElem_inj_iff.mp h; omega
        have hsub : ({R.getVert (j - 1), R.getVert (j + 1)} : Finset {v // v ∈ T.vertices}) ⊆
            T.induced.neighborFinset (R.getVert j) := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rw [SimpleGraph.mem_neighborFinset]; rcases hq with rfl | rfl <;> assumption
        have heq_nb := Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hne_pn, SimpleGraph.card_neighborFinset_eq_degree, hdeg2])
        have hmem := heq_nb ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_s
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hs_eq | hs_eq
        · by_cases hj1' : j = 1
          · subst hj1'
            rw [Nat.sub_self, R.getVert_zero] at hs_eq
            exact hpar_sp.2 ⟨m, hpar_sp.1, ℓ, R.copy hs_eq.symm rfl, by
              have hcp : ∀ {a₁ a₂ b₁ : {v // v ∈ T.vertices}} (he : a₁ = a₂)
                  (P : T.induced.Walk a₁ b₁), IsRay T.induced m P →
                  IsRay T.induced m (P.copy he rfl) := by rintro _ _ _ rfl P hP; exact hP
              exact hcp hs_eq.symm R hR, by rw [SimpleGraph.Walk.getVert_copy]; exact heq.symm⟩
          · have h2 := hR.1.2.2.2.2.2 (j - 1) (by omega) (by omega); rw [← hs_eq] at h2; omega
        · by_cases hj1' : j + 1 = m
          · have h1 : T.induced.degree (R.getVert (j + 1)) = 1 := by
              rw [hj1', ← hRlen, R.getVert_length]; exact hR.2.2
            rw [← hs_eq] at h1; omega
          · have h2 := hR.1.2.2.2.2.2 (j + 1) (by omega) (by omega); rw [← hs_eq] at h2; omega
    -- Let `d₀` be the FIRST index on `Q_T` hitting `C`!
    let Hits : Finset ℕ := (Finset.range (Q_T.length + 1)).filter fun j => (Q_T.getVert j).1 ∈ C
    have hHits_ne : Hits.Nonempty := ⟨d, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hwC⟩⟩
    let d₀ := Hits.min' hHits_ne
    have hd₀_mem := Finset.mem_filter.mp (Finset.min'_mem Hits hHits_ne)
    have hd₀_le : d₀ ≤ Q_T.length := by have := Finset.mem_range.mp hd₀_mem.1; omega
    have hd₀_C : (Q_T.getVert d₀).1 ∈ C := hd₀_mem.2
    have hd₀_pos : 0 < d₀ := by
      by_contra h0; have hd0 : d₀ = 0 := by omega
      rw [hd0, Q_T.getVert_zero] at hd₀_C
      exact forkParent_not_mem_C hT hw idx₁.2 hd₀_C
    have hd₀_lt : d₀ < Q_T.length := by
      by_contra hge; have hdL : d₀ = Q_T.length := by omega
      rw [hdL, Q_T.getVert_length] at hd₀_C
      exact forkParent_not_mem_C hT hw idx₂.2 hd₀_C
    have hprev_nc : (Q_T.getVert (d₀ - 1)).1 ∉ C := fun h => by
      have hm : d₀ - 1 ∈ Hits := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
      have := Finset.min'_le Hits (d₀ - 1) hm; omega
    have hprev_adj : T.induced.Adj (Q_T.getVert (d₀ - 1)) (Q_T.getVert d₀) := by
      have h := Q_T.adj_getVert_succ (i := d₀ - 1) (by omega)
      rwa [show d₀ - 1 + 1 = d₀ by omega] at h
    have hd₀_src : (Q_T.getVert d₀).1 ∈ sources :=
      hcross_src _ _ (Q_T.getVert (d₀ - 1)).2 hprev_nc hd₀_C hprev_adj
    obtain ⟨idx', hidx', hsrc_eq⟩ := List.getElem_of_mem hd₀_src
    have hidx'_lt : idx' < 2 * N := by rw [← hw.hsrc_len]; exact hidx'
    have hd₀_eq_s : Q_T.getVert d₀ = ⟨sources.getD idx' 0, forkSource_mem_T hw hidx'_lt⟩ :=
      Subtype.ext (by dsimp only; rw [List.getD_eq_getElem sources 0 hidx']; exact hsrc_eq.symm)
    -- `Q_T.getVert (d₀ - 1)` and `Q_T.getVert (d₀ + 1)` are distinct neighbours of `sources[idx']`.
    -- At least one of them is a ray neighbour of `sources[idx']` (since `degnl = 1`), contradicting
    -- `tree_uniquePath_getVert_one_ne_of_ray` + `hpar_not_ray`!
    have hne_pn : Q_T.getVert (d₀ - 1) ≠ Q_T.getVert (d₀ + 1) := fun h => by
      rw [SimpleGraph.Walk.getVert_eq_support_getElem Q_T (by omega),
        SimpleGraph.Walk.getVert_eq_support_getElem Q_T (by omega)] at h
      have := (hT.uniquePath_isPath _ _).support_nodup.getElem_inj_iff.mp h; omega
    have hnext_adj : T.induced.Adj (Q_T.getVert d₀) (Q_T.getVert (d₀ + 1)) :=
      Q_T.adj_getVert_succ hd₀_lt
    have hor_ray : IsRayNbr T.induced (Q_T.getVert d₀) (Q_T.getVert (d₀ - 1)) ∨
        IsRayNbr T.induced (Q_T.getVert d₀) (Q_T.getVert (d₀ + 1)) := by
      by_contra hneither; push Not at hneither
      have h1 := (forkParent_exists_unique hT hw hidx'_lt).choose_spec.2 (Q_T.getVert (d₀ - 1))
        ⟨hd₀_eq_s ▸ hprev_adj.symm, hd₀_eq_s ▸ hneither.1⟩
      have h2 := (forkParent_exists_unique hT hw hidx'_lt).choose_spec.2 (Q_T.getVert (d₀ + 1))
        ⟨hd₀_eq_s ▸ hnext_adj, hd₀_eq_s ▸ hneither.2⟩
      exact hne_pn (h1.trans h2.symm)
    rcases hor_ray with hrayL | hrayR
    · rcases hrayL with ⟨m, hadj_r, ℓ, R, hR, hR1⟩
      have hm1 : 1 ≤ m := hR.1.2.2.1
      have hQ1 : (hT.uniquePath (Q_T.getVert d₀) (forkParent hT hw idx₁.1 idx₁.2)).getVert 1 =
          Q_T.getVert (d₀ - 1) := by
        let Wl := (Q_T.takeUntil (Q_T.getVert d₀) (Q_T.getVert_mem_support d₀)).reverse
        have hWl_p : Wl.IsPath := ((hT.uniquePath_isPath _ _).takeUntil _).reverse
        have hup_eq := (hT.uniquePath_eq_of_isPath hWl_p).symm
        have hlen_t :
            (Q_T.takeUntil (Q_T.getVert d₀) (Q_T.getVert_mem_support d₀)).length = d₀ := by
          have hp := hT.uniquePath_isPath (forkParent hT hw idx₁.1 idx₁.2)
            (forkParent hT hw idx₂.1 idx₂.2)
          have hspec_t := SimpleGraph.Walk.take_spec Q_T (Q_T.getVert_mem_support d₀)
          have hgv := congrArg (fun W => W.getVert (Q_T.takeUntil (Q_T.getVert d₀)
            (Q_T.getVert_mem_support d₀)).length) hspec_t
          rw [SimpleGraph.Walk.getVert_append] at hgv
          simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at hgv
          have hle_t : (Q_T.takeUntil (Q_T.getVert d₀) (Q_T.getVert_mem_support d₀)).length ≤
              Q_T.length := by
            have := congrArg SimpleGraph.Walk.length hspec_t
            rw [SimpleGraph.Walk.length_append] at this; omega
          generalize (Q_T.takeUntil (Q_T.getVert d₀) (Q_T.getVert_mem_support d₀)).length = tlen
            at hgv hle_t ⊢
          rw [SimpleGraph.Walk.getVert_eq_support_getElem Q_T hle_t,
            SimpleGraph.Walk.getVert_eq_support_getElem Q_T hd₀_le] at hgv
          exact hp.support_nodup.getElem_inj_iff.mp hgv.symm
        rw [hup_eq]; dsimp only [Wl]
        rw [SimpleGraph.Walk.getVert_reverse _ 1, hlen_t]
        have hspec_t := SimpleGraph.Walk.take_spec Q_T (Q_T.getVert_mem_support d₀)
        have hgv := congrArg (fun W => W.getVert (d₀ - 1)) hspec_t
        rw [SimpleGraph.Walk.getVert_append] at hgv
        simp only [hlen_t, show d₀ - 1 < d₀ by omega, ↓reduceIte] at hgv
        exact hgv
      have hne0 : forkParent hT hw idx₁.1 idx₁.2 ≠ Q_T.getVert d₀ := fun h =>
        forkParent_not_mem_C hT hw idx₁.2 (h ▸ hd₀_C)
      exact tree_uniquePath_getVert_one_ne_of_ray hT R hR.1.1 (by have := hR.1.2.1; omega)
        (fun j hj1 hj2 => hR.1.2.2.2.2.2 j hj1 (by have := hR.1.2.1; omega)) hR.2.2 hne0
        (fun j hj1 hjL => hpar_not_ray idx₁ (Q_T.getVert d₀) (Q_T.getVert (d₀ - 1)) hd₀_src
          ⟨m, hadj_r, ℓ, R, hR, hR1⟩ m ℓ R hR hR1 j hj1 (by have := hR.1.2.1; omega))
        (hQ1.trans hR1.symm)
    · rcases hrayR with ⟨m, hadj_r, ℓ, R, hR, hR1⟩
      have hm1 : 1 ≤ m := hR.1.2.2.1
      have hQ1 : (hT.uniquePath (Q_T.getVert d₀) (forkParent hT hw idx₂.1 idx₂.2)).getVert 1 =
          Q_T.getVert (d₀ + 1) := by
        let Wr := Q_T.dropUntil (Q_T.getVert d₀) (Q_T.getVert_mem_support d₀)
        have hWr_p : Wr.IsPath := (hT.uniquePath_isPath _ _).dropUntil _
        have hup_eq := (hT.uniquePath_eq_of_isPath hWr_p).symm
        have hlen_t :
            (Q_T.takeUntil (Q_T.getVert d₀) (Q_T.getVert_mem_support d₀)).length = d₀ := by
          have hp := hT.uniquePath_isPath (forkParent hT hw idx₁.1 idx₁.2)
            (forkParent hT hw idx₂.1 idx₂.2)
          have hspec_t := SimpleGraph.Walk.take_spec Q_T (Q_T.getVert_mem_support d₀)
          have hgv := congrArg (fun W => W.getVert (Q_T.takeUntil (Q_T.getVert d₀)
            (Q_T.getVert_mem_support d₀)).length) hspec_t
          rw [SimpleGraph.Walk.getVert_append] at hgv
          simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at hgv
          have hle_t : (Q_T.takeUntil (Q_T.getVert d₀) (Q_T.getVert_mem_support d₀)).length ≤
              Q_T.length := by
            have := congrArg SimpleGraph.Walk.length hspec_t
            rw [SimpleGraph.Walk.length_append] at this; omega
          generalize (Q_T.takeUntil (Q_T.getVert d₀) (Q_T.getVert_mem_support d₀)).length = tlen
            at hgv hle_t ⊢
          rw [SimpleGraph.Walk.getVert_eq_support_getElem Q_T hle_t,
            SimpleGraph.Walk.getVert_eq_support_getElem Q_T hd₀_le] at hgv
          exact hp.support_nodup.getElem_inj_iff.mp hgv.symm
        rw [hup_eq]; dsimp only [Wr]
        have hspec_t := SimpleGraph.Walk.take_spec Q_T (Q_T.getVert_mem_support d₀)
        have hgv := congrArg (fun W => W.getVert (d₀ + 1)) hspec_t
        rw [SimpleGraph.Walk.getVert_append] at hgv
        simp only [hlen_t, show ¬(d₀ + 1 < d₀) by omega, ↓reduceIte,
          show d₀ + 1 - d₀ = 1 by omega] at hgv
        exact hgv
      have hne0 : forkParent hT hw idx₂.1 idx₂.2 ≠ Q_T.getVert d₀ := fun h =>
        forkParent_not_mem_C hT hw idx₂.2 (h ▸ hd₀_C)
      exact tree_uniquePath_getVert_one_ne_of_ray hT R hR.1.1 (by have := hR.1.2.1; omega)
        (fun j hj1 hj2 => hR.1.2.2.2.2.2 j hj1 (by have := hR.1.2.1; omega)) hR.2.2 hne0
        (fun j hj1 hjL => hpar_not_ray idx₂ (Q_T.getVert d₀) (Q_T.getVert (d₀ + 1)) hd₀_src
          ⟨m, hadj_r, ℓ, R, hR, hR1⟩ m ℓ R hR hR1 j hj1 (by have := hR.1.2.1; omega))
        (hQ1.trans hR1.symm)
  -- For every `v : Fin N`, EXACTLY ONE of Orientation 0 or Orientation 1 holds!
  have horient_dichot : ∀ v : Fin N,
      (xB ⟨2 * v.1 + 1, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩ ∧
        xB ⟨2 * v.1, by omega⟩ ≠ z ⟨2 * v.1, by omega⟩) ∨
      (xB ⟨2 * v.1, by omega⟩ = z ⟨2 * v.1, by omega⟩ ∧
        xB ⟨2 * v.1 + 1, by omega⟩ ≠ z ⟨2 * v.1 + 1, by omega⟩) := by
    intro v
    obtain ⟨W, hWp, hWlen, hWcol, hWdeg2⟩ := hB_unbroken v
    by_cases h21 : xB ⟨2 * v.1 + 1, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩
    · by_cases h20 : xB ⟨2 * v.1, by omega⟩ = z ⟨2 * v.1, by omega⟩
      · -- Both equal `z`: `W` (all even) and the lifted `forkParent` path (all internal odd) give
        -- TWO distinct paths in the tree `S.coe` between `z (2v+1)` and `z (2v)`!
        exfalso
        let idx1 : Fin (2 * N) := ⟨2 * v.1 + 1, by omega⟩
        let idx0 : Fin (2 * N) := ⟨2 * v.1, by omega⟩
        let Q_T := hT.uniquePath (forkParent hT hw idx1.1 idx1.2) (forkParent hT hw idx0.1 idx0.2)
        have hQT_nc : ∀ d ≤ Q_T.length, (Q_T.getVert d).1 ∉ C := hpar_path_nc idx1 idx0
        let f : Fin (Q_T.length + 3) → S.verts := fun d =>
          if hd0 : d.1 = 0 then z idx1
          else if hdL : d.1 ≤ Q_T.length + 1 then
            embOdd ⟨Q_T.getVert (d.1 - 1), hQT_nc (d.1 - 1) (by omega)⟩
          else z idx0
        have hf_inj : Function.Injective f := fun d₁ d₂ h => by
          dsimp only [f] at h
          split_ifs at h
          · exact Fin.ext (by omega)
          · exfalso; have e1 := (hz_sp idx1).1
            have := congrArg (fun u : S.verts => u.1.1) h; dsimp only [embOdd] at this; omega
          · exfalso; have := congrArg Fin.val (hz_inj h); dsimp only [idx1, idx0] at this; omega
          · exfalso; have e1 := (hz_sp idx1).1
            have := congrArg (fun u : S.verts => u.1.1) h; dsimp only [embOdd] at this; omega
          · have he := congrArg Subtype.val (hembOdd_inj h)
            dsimp only at he
            rw [SimpleGraph.Walk.getVert_eq_support_getElem Q_T (by omega),
              SimpleGraph.Walk.getVert_eq_support_getElem Q_T (by omega)] at he
            have := (hT.uniquePath_isPath _ _).support_nodup.getElem_inj_iff.mp he
            exact Fin.ext (by omega)
          · exfalso; have e0 := (hz_sp idx0).1
            have := congrArg (fun u : S.verts => u.1.1) h; dsimp only [embOdd] at this; omega
          · exfalso; have := congrArg Fin.val (hz_inj h); dsimp only [idx1, idx0] at this; omega
          · exfalso; have e0 := (hz_sp idx0).1
            have := congrArg (fun u : S.verts => u.1.1) h; dsimp only [embOdd] at this; omega
          · exact Fin.ext (by omega)
        have hf_adj : ∀ d : Fin (Q_T.length + 2), S.coe.Adj (f d.castSucc) (f d.succ) := fun d => by
          have hd_lt : d.1 < Q_T.length + 2 := d.2
          dsimp only [f]; simp only [Fin.val_castSucc, Fin.val_succ]
          by_cases h0 : d.1 = 0
          · simp only [h0, ↓reduceDIte, show ¬(0 + 1 = 0) by omega,
              show 0 + 1 ≤ Q_T.length + 1 by omega]
            have hq0 : Q_T.getVert (0 + 1 - 1) = forkParent hT hw idx1.1 idx1.2 := by
              rw [show 0 + 1 - 1 = 0 by omega, Q_T.getVert_zero]
            have heq : embOdd ⟨Q_T.getVert (0 + 1 - 1), hQT_nc _ (by omega)⟩ =
                embOdd ⟨forkParent hT hw idx1.1 idx1.2, forkParent_not_mem_C hT hw idx1.2⟩ :=
              congrArg embOdd (Subtype.ext hq0)
            rw [heq]; exact hz_adj_par idx1
          · by_cases h1 : d.1 ≤ Q_T.length
            · simp only [h0, show d.1 ≤ Q_T.length + 1 by omega, show ¬(d.1 + 1 = 0) by omega,
                show d.1 + 1 ≤ Q_T.length + 1 by omega, ↓reduceDIte]
              exact (hodd_adj _ _ _ _).mp (by
                have h := Q_T.adj_getVert_succ (i := d.1 - 1) (by omega)
                rwa [show d.1 - 1 + 1 = d.1 + 1 - 1 by omega] at h)
            · simp only [h0, show d.1 ≤ Q_T.length + 1 by omega, show ¬(d.1 + 1 = 0) by omega,
                show ¬(d.1 + 1 ≤ Q_T.length + 1) by omega, ↓reduceDIte]
              have hqL : Q_T.getVert (d.1 - 1) = forkParent hT hw idx0.1 idx0.2 := by
                rw [show d.1 - 1 = Q_T.length by omega, Q_T.getVert_length]
              have heq : embOdd ⟨Q_T.getVert (d.1 - 1), hQT_nc _ (by omega)⟩ =
                  embOdd ⟨forkParent hT hw idx0.1 idx0.2, forkParent_not_mem_C hT hw idx0.2⟩ :=
                congrArg embOdd (Subtype.ext hqL)
              rw [heq]; exact (hz_adj_par idx0).symm
        let P_odd : S.coe.Walk (z idx1) (z idx0) := (walkOfPath f hf_adj).copy
          (by dsimp only [f]; rfl)
          (by dsimp only [f]; simp only [show ¬(Q_T.length + 2 = 0) by omega,
                show ¬(Q_T.length + 2 ≤ Q_T.length + 1) by omega, ↓reduceDIte])
        have hcp : ∀ {a₁ a₂ b₁ b₂ : S.verts} (ha1 : a₁ = a₂) (hb1 : b₁ = b₂)
            (P : S.coe.Walk a₁ b₁), P.IsPath → (P.copy ha1 hb1).IsPath := by
          rintro _ _ _ _ rfl rfl P hP; exact hP
        have hPodd_p : P_odd.IsPath := hcp _ _ _ (walkOfPath_isPath f hf_inj hf_adj)
        have hW_p' : (W.copy h21 h20).IsPath := hcp _ _ _ hWp
        have hsame := (hS_tree.uniquePath_eq_of_isPath hW_p').trans
          (hS_tree.uniquePath_eq_of_isPath hPodd_p).symm
        have hgv1 := congrArg (fun P => P.getVert 1) hsame
        rw [SimpleGraph.Walk.getVert_copy] at hgv1
        have hev1 := (hWcol 1 ha).1
        have hodd1 : (P_odd.getVert 1).1.1 % 2 = 1 := by
          dsimp only [P_odd]
          rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert f hf_adj 1 (by omega)]
          dsimp only [f]; simp only [show ¬(1 = 0) by omega, show 1 ≤ Q_T.length + 1 by omega,
            ↓reduceDIte, embOdd]; omega
        rw [hgv1] at hev1; omega
      · exact Or.inl ⟨h21, h20⟩
    · by_cases h20 : xB ⟨2 * v.1, by omega⟩ = z ⟨2 * v.1, by omega⟩
      · exact Or.inr ⟨h20, h21⟩
      · exfalso
        exact tree_path_not_both_leaves hS_tree.1 hS_src W hWp (by omega)
          (fun d h0 hL => hWdeg2 d h0 (by omega))
          (hxB_deg1 ⟨2 * v.1 + 1, by omega⟩ h21) (hxB_deg1 ⟨2 * v.1, by omega⟩ h20)
  exact ⟨z, xB, leafS, leafM, leafL, hz_sp, heven_src, hxB_sub, hS_inj, hM_inj, hL_inj,
    hR_all, huniv_nonCore, hB_unbroken, hxB_deg1, horient_dichot⟩

/-- **Orientation Dichotomy**: For every valid (`¬ForkInvalid`) rainbow `T`-copy `S`,
augments `fork_valid_claims` with `xB idx ≠ z idx → deg (xB idx) = 1` and the orientation
dichotomy on every bridge `E_v^a` (`v < N`). -/
theorem fork_valid_orient_dichot {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    (hValid : ¬ForkInvalid hT hw S) :
    have : S.coe.LocallyFinite := by classical infer_instance
    let N := 2 * k * (2 * k)
    let C := coreVerts (forkCoreMap k a b sources raysA raysB)
    let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
    ∃ (z xB : Fin (2 * N) → S.verts) (leafS leafM leafL : Fin N → S.verts),
      (∀ idx : Fin (2 * N), (z idx).1.1 % 2 = 0 ∧ col (z idx) = forkSourceColor idx.1 ∧
        3 ≤ S.coe.degree (z idx) ∧
        ∃ hp : S.verts, hp.1.1 = 2 * (forkParent hT hw idx.1 idx.2).1 + 1 ∧
          S.coe.Adj (z idx) hp) ∧
      (∀ u : S.verts, u.1.1 % 2 = 0 → (3 ≤ S.coe.degree u ↔ ∃ idx : Fin (2 * N), u = z idx)) ∧
      (∀ idx : Fin (2 * N), (xB idx).1.1 % 2 = 0 ∧ col (xB idx) = forkSourceColor idx.1 ∧
        ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
          u = z idx ∨ u = xB idx) ∧
      Function.Injective leafS ∧ Function.Injective leafM ∧ Function.Injective leafL ∧
      (∀ v : Fin N,
        (∃ R : S.coe.Walk (z ⟨2 * v.1, by omega⟩) (leafS v), IsRay S.coe a R ∧
          ∀ d ≤ a, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV1 v.1
              else if d < a then forkSInt k a v.1 d else forkMid k a b 0 v.1)) ∧
        (∃ R : S.coe.Walk (z ⟨2 * v.1, by omega⟩) (leafM v), IsRay S.coe b R ∧
          ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV1 v.1
              else if d < b then forkMInt k a b v.1 d else forkMid k a b 1 v.1)) ∧
        (∃ R : S.coe.Walk (z ⟨2 * v.1 + 1, by omega⟩) (leafL v), IsRay S.coe b R ∧
          ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV2 v.1
              else if d < b then forkLInt k a b v.1 d else forkMid k a b 2 v.1))) ∧
      (∀ (idx : Fin (2 * N)) (r₁ : {w // w ∈ T.vertices}), r₁.1 ∉ C →
        T.toSimpleGraph.Adj r₁.1 (sources.getD idx.1 0) →
        ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
          (∃ w : S.verts, w.1.1 = 2 * r₁.1 + 1 ∧ S.coe.Adj u w) → u = z idx) ∧
      (∀ v : Fin N,
        ∃ W : S.coe.Walk (xB ⟨2 * v.1 + 1, by omega⟩) (xB ⟨2 * v.1, by omega⟩),
          W.IsPath ∧ W.length = a ∧
          (∀ d ≤ a, (W.getVert d).1.1 % 2 = 0 ∧
            col (W.getVert d) = (if d = 0 then forkV2 v.1
              else if d < a then forkBInt k a b v.1 d else forkV1 v.1)) ∧
          (∀ d, 0 < d → d < a → S.coe.degree (W.getVert d) = 2)) ∧
      (∀ idx : Fin (2 * N), xB idx ≠ z idx → S.coe.degree (xB idx) = 1) ∧
      (∀ v : Fin N,
        (xB ⟨2 * v.1 + 1, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩ ∧
          xB ⟨2 * v.1, by omega⟩ ≠ z ⟨2 * v.1, by omega⟩) ∨
        (xB ⟨2 * v.1, by omega⟩ = z ⟨2 * v.1, by omega⟩ ∧
          xB ⟨2 * v.1 + 1, by omega⟩ ≠ z ⟨2 * v.1 + 1, by omega⟩)) :=
  @fork_valid_orient_dichot_aux T hT k a b sources raysA raysB hw hspec hcross_src x hx hpat S
    _ _ hIso hRain (fork_valid_claims hT hw hspec hcross_src hx hpat hIso hRain hValid)

end ForkOrientAux

end Papers.arxiv_2301_01696
