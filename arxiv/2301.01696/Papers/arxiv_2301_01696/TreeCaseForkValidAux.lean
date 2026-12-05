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

public import Papers.arxiv_2301_01696.TreeCaseForkClaims

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 3 (Forks): Auxiliary Valid-Copy Helpers (`odd_emb`, `B_chain`, `lift_nonCore_ray`, `glue`)

Modular helpers for `TreeCaseForkValid.lean`, all parameterized abstractly over
`[S.coe.LocallyFinite]` to avoid `Fintype`/`LocallyFinite` `whnf` blowup.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

section ForkValidAux

/-- Every non-core vertex `w ∈ V(T) \ C` appears in `S` as the odd vertex `2 * w + 1`, with the
same degree as in `T` and preserving adjacency between non-core vertices. -/
theorem fork_valid_odd_emb {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [S.coe.LocallyFinite]
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S) :
    let C := coreVerts (forkCoreMap k a b sources raysA raysB)
    ∃ (embOdd : {w : {v // v ∈ T.vertices} // w.1 ∉ C} → S.verts),
      (∀ w, (embOdd w).1.1 = 2 * w.1.1 + 1) ∧
      Function.Injective embOdd ∧
      (∀ w (hwn : w.1 ∉ C), S.coe.degree (embOdd ⟨w, hwn⟩) = T.induced.degree w) ∧
      (∀ (w₁ w₂ : {v // v ∈ T.vertices}) (h1 : w₁.1 ∉ C) (h2 : w₂.1 ∉ C),
        T.induced.Adj w₁ w₂ → S.coe.Adj (embOdd ⟨w₁, h1⟩) (embOdd ⟨w₂, h2⟩)) := by
  let N := 2 * k * (2 * k)
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  have hk := hw.hk
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  obtain ⟨eIso⟩ := hIso
  have hodd_all : ∀ w : {v // v ∈ T.vertices}, w.1 ∉ C →
      ∃ hwV, (⟨2 * w.1 + 1, hwV⟩ : {z // z ∈ _}) ∈ S.verts := fun w hwn => by
    have hne_deg : ∃ y ∈ T.vertices, T.toSimpleGraph.Adj w.1 y := by
      have h1 : ∃ s ∈ T.vertices, s ≠ w.1 :=
        ⟨sources.getD 0 0, forkSource_mem_T hw (by omega),
          fun h => hwn (h ▸ forkSource_mem_C hw (by omega))⟩
      rcases h1 with ⟨s, hs, hne⟩
      obtain ⟨p⟩ := hT.1 w ⟨s, hs⟩
      cases p with
      | nil => exact absurd rfl hne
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
  refine ⟨embOdd, fun _ => rfl, fun w₁ w₂ h => ?_, fun w hwn => ?_, fun w₁ w₂ h1 h2 hadj => ?_⟩
  · have := congrArg (fun u : S.verts => u.1.1) h; dsimp only [embOdd] at this
    exact Subtype.ext (Subtype.ext (by omega))
  · have huS : ⟨2 * w.1 + 1, (quotientHost_mem_vertices_iff (2 * w.1 + 1)).mpr
        (Or.inr ⟨w.1, w.2, hwn, rfl⟩)⟩ ∈ S.verts := by
      convert (hodd_all w hwn).choose_spec
    have hd := fork_nonCore_deg_eq hT hw hspec hcross_src ⟨eIso⟩ hRain hwn huS
    convert hd using 2
  · have hne : w₁.1 ≠ w₂.1 := T.toSimpleGraph.ne_of_adj hadj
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
    have h1nc : (ordPair w₁.1 w₂.1).1 ∉ C := by simp only [ordPair_def]; split_ifs; exacts [h1, h2]
    have h2nc : (ordPair w₁.1 w₂.1).2 ∉ C := by simp only [ordPair_def]; split_ifs; exacts [h2, h1]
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

/-- Bridge chain decomposition (`E_v^a`) via `fork_deg2_chain_split`, parameterized abstractly over
`[S.coe.LocallyFinite]`. -/
theorem fork_valid_B_chain {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [S.coe.LocallyFinite]
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    (v : Fin (2 * k * (2 * k))) :
    let qB : Fin (a + 1) → ℕ := fun i =>
      if i.1 = 0 then forkV2 v.1
      else if i.1 < a then forkBInt k a b v.1 i.1
      else forkV1 v.1
    let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
    ∃ (uB vB : Fin a → S.verts),
      (∀ i : Fin a, (uB i).1.1 % 2 = 0 ∧ (vB i).1.1 % 2 = 0 ∧
        col (uB i) = qB i.castSucc ∧ col (vB i) = qB i.succ ∧ S.coe.Adj (uB i) (vB i)) ∧
      (∀ (j : ℕ) (h0 : 0 < j) (hL : j < a),
        (vB ⟨j - 1, by omega⟩ = uB ⟨j, hL⟩ → S.coe.degree (uB ⟨j, hL⟩) = 2) ∧
        (vB ⟨j - 1, by omega⟩ ≠ uB ⟨j, hL⟩ →
          S.coe.degree (vB ⟨j - 1, by omega⟩) = 1 ∧ S.coe.degree (uB ⟨j, hL⟩) = 1)) ∧
      (∀ (i₁ i₂ : ℕ) (h10 : 0 < i₁) (h1L : i₁ < a) (h20 : 0 < i₂) (h2L : i₂ < a),
        vB ⟨i₁ - 1, by omega⟩ ≠ uB ⟨i₁, h1L⟩ →
        vB ⟨i₂ - 1, by omega⟩ ≠ uB ⟨i₂, h2L⟩ → i₁ = i₂) ∧
      (∀ (l r : ℕ) (hlr : l < r) (hrL : r ≤ a),
        (∀ j, (hj1 : l < j) → (hj2 : j < r) → vB ⟨j - 1, by omega⟩ = uB ⟨j, by omega⟩) →
        ∃ W : S.coe.Walk (uB ⟨l, by omega⟩) (vB ⟨r - 1, by omega⟩),
          W.IsPath ∧ W.length = r - l ∧
          (∀ d (hd : d ≤ r - l), (W.getVert d).1.1 % 2 = 0 ∧
            col (W.getVert d) = qB ⟨l + d, by omega⟩) ∧
          (∀ d, 0 < d → d < r - l → S.coe.degree (W.getVert d) = 2)) := by
  let N := 2 * k * (2 * k)
  let Q := forkQ k a b
  have hk := hw.hk
  have ha := hw.ha
  have hab := hw.hab
  have hb : 1 ≤ b := by omega
  let qB : Fin (a + 1) → ℕ := fun i =>
    if i.1 = 0 then forkV2 v.1
    else if i.1 < a then forkBInt k a b v.1 i.1
    else forkV1 v.1
  have hq_mem : ∀ i, qB i ∈ Q.vertices := fun i => by
    dsimp only [qB]; rw [forkQ_mem_vertices_iff hk]
    split_ifs with h0 h1
    · left; exact ⟨v.1, v.2, Or.inr rfl⟩
    · right; right; right; left; exact ⟨v.1, v.2, i.1, by omega, h1, rfl⟩
    · left; exact ⟨v.1, v.2, Or.inl rfl⟩
  have hq_inj : Function.Injective qB := fun i₁ i₂ heq => by
    dsimp only [qB] at heq
    have hV1 := forkV1_lt v.2; have hV2 := forkV2_lt v.2
    have hB : ∀ t, 1 ≤ t → t < a → 2 * N ≤ forkBInt k a b v.1 t := fun t h1 h2 => by
      have := (forkBInt_bounds (b := b) v.2 h1 h2).1; omega
    split_ifs at heq
    all_goals try exact Fin.ext (by omega)
    all_goals try (have := hB i₁.1 (by omega) (by omega); omega)
    all_goals try (have := hB i₂.1 (by omega) (by omega); omega)
    all_goals try exact absurd heq (forkV1_ne_forkV2 v.1 v.1).symm
    all_goals try exact absurd heq (forkV1_ne_forkV2 v.1 v.1)
    · exact Fin.ext (forkBInt_inj (by omega) (by omega) (by omega) (by omega) heq).2
  have hq_adj : ∀ i : Fin a, Q.toSimpleGraph.Adj (qB i.castSucc) (qB i.succ) := fun i => by
    have hne : qB i.castSucc ≠ qB i.succ := fun h => by
      have := congrArg Fin.val (hq_inj h); simp at this
    dsimp only [qB] at hne ⊢; simp only [Fin.val_castSucc, Fin.val_succ] at hne ⊢
    by_cases hi0 : i.1 = 0
    · by_cases ha1 : a = 1
      · simp only [hi0, ha1, ↓reduceIte, show ¬(0 + 1 = 0) by omega, lt_irrefl] at hne ⊢
        exact forkQ_adj_of_mem_edges hne
          (forkQ_mem_edges_iff.mpr ⟨v.1, v.2, Or.inr (Or.inr (Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inl ⟨ha1, rfl⟩))))⟩)
      · simp only [hi0, ↓reduceIte, show ¬(0 + 1 = 0) by omega,
          show 0 + 1 < a by omega] at hne ⊢
        exact forkQ_adj_of_mem_edges hne
          (forkQ_mem_edges_iff.mpr ⟨v.1, v.2, Or.inr (Or.inr (Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inl rfl⟩))))⟩)
    · by_cases hia : i.1 + 1 < a
      · simp only [hi0, show i.1 < a by omega, show ¬(i.1 + 1 = 0) by omega, hia,
          ↓reduceIte] at hne ⊢
        exact forkQ_adj_of_mem_edges hne
          (forkQ_mem_edges_iff.mpr ⟨v.1, v.2, Or.inr (Or.inr (Or.inl
            ((mem_forkPathEdges_iff ha).mpr
              (Or.inr ⟨by omega, Or.inr (Or.inl ⟨i.1, by omega, hia, rfl⟩)⟩))))⟩)
      · simp only [hi0, show i.1 < a by omega, show ¬(i.1 + 1 = 0) by omega, hia,
          ↓reduceIte] at hne ⊢
        have hai : i.1 = a - 1 := by omega
        rw [hai] at hne ⊢
        exact forkQ_adj_of_mem_edges hne
          (forkQ_mem_edges_iff.mpr ⟨v.1, v.2, Or.inr (Or.inr (Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))))⟩)
  have hq_ge : ∀ i : Fin (a + 1), 0 < i.1 → i.1 < a → 2 * N ≤ qB i := fun i h0 h1 => by
    dsimp only [qB]; simp only [show i.1 ≠ 0 by omega, h1, ↓reduceIte]
    have := (forkBInt_bounds (b := b) v.2 (by omega) h1).1; omega
  have hq_nbr : ∀ (i : Fin (a + 1)) (h0 : 0 < i.1) (h1 : i.1 < a) (q' : ℕ),
      Q.toSimpleGraph.Adj (qB i) q' →
      q' = qB ⟨i.1 - 1, by omega⟩ ∨ q' = qB ⟨i.1 + 1, by omega⟩ := by
    intro i h0 h1 q' hadj
    dsimp only [qB] at hadj ⊢
    simp only [show i.1 ≠ 0 by omega, h1, ↓reduceIte] at hadj
    rcases forkQ_adj_forkBInt v.2 (by omega) h1 hb hadj with rfl | rfl
    · left
      simp only [show (i.1 - 1 = 0) ↔ (i.1 = 1) by omega, show i.1 - 1 < a by omega, ↓reduceIte]
    · right
      simp only [show ¬(i.1 + 1 = 0) by omega, ↓reduceIte]
  exact fork_deg2_chain_split hT hw hspec hcross_src hx hpat hIso hRain ha qB hq_mem hq_inj
    hq_adj hq_ge hq_nbr

/-- Lift any non-core ray `r_0 = sources[idx], r_1, ..., r_m` (`r_1 ∉ C`, `IsRayNbr`) from any even
vertex `y` adjacent in `S` to `embOdd r_1`. -/
theorem fork_valid_lift_nonCore_ray {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [S.coe.LocallyFinite]
    (embOdd : {w : {v // v ∈ T.vertices} //
      w.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB)} → S.verts)
    (hembOdd_val : ∀ w, (embOdd w).1.1 = 2 * w.1.1 + 1)
    (hembOdd_inj : Function.Injective embOdd)
    (hdeg_odd : ∀ w (hwn : w.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB)),
      S.coe.degree (embOdd ⟨w, hwn⟩) = T.induced.degree w)
    (hodd_adj : ∀ (w₁ w₂ : {v // v ∈ T.vertices})
      (h1 : w₁.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB))
      (h2 : w₂.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB)),
      T.induced.Adj w₁ w₂ → S.coe.Adj (embOdd ⟨w₁, h1⟩) (embOdd ⟨w₂, h2⟩))
    (idx : Fin (2 * (2 * k * (2 * k)))) (r₁ : {w // w ∈ T.vertices})
    (hr₁ : r₁.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB))
    (hrayN : IsRayNbr T.induced ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩ r₁)
    (y : S.verts) (hy_ev : y.1.1 % 2 = 0) (hyr1 : S.coe.Adj y (embOdd ⟨r₁, hr₁⟩)) :
    let C := coreVerts (forkCoreMap k a b sources raysA raysB)
    ∃ (m : ℕ) (ℓ : {w // w ∈ T.vertices}) (hℓ : ℓ.1 ∉ C) (R : S.coe.Walk y (embOdd ⟨ℓ, hℓ⟩)),
      1 ≤ m ∧ R.IsPath ∧ R.length = m ∧ R.getVert 1 = embOdd ⟨r₁, hr₁⟩ ∧
      (∀ d, 1 ≤ d → d ≤ m → ∃ w : {u // u ∈ T.vertices}, ∃ hw' : w.1 ∉ C,
        R.getVert d = embOdd ⟨w, hw'⟩ ∧
        w ≠ forkParent hT hw idx.1 idx.2) ∧
      (∀ d, 0 < d → d < m → S.coe.degree (R.getVert d) = 2) ∧
      S.coe.degree (embOdd ⟨ℓ, hℓ⟩) = 1 := by
  let N := 2 * k * (2 * k)
  let C := coreVerts (forkCoreMap k a b sources raysA raysB)
  rcases hrayN with ⟨m, hray_adj, ℓ, p, hp, hp1⟩
  have hm1 : 1 ≤ m := hp.1.2.2.1
  have hlen_p : p.length = m := hp.1.2.1
  have hnot_ch : ℓ ∉ forkChosenLeaves hw m := by
    intro hmem
    rw [forkChosenLeaves_def, Finset.mem_filter] at hmem
    have hcontra_ch : ∀ (idx' : ℕ) (hidx' : idx' < 2 * N) (r : List ℕ) (len : ℕ)
        (w₀ : ℕ) (hw₀ : w₀ ∈ treeNbrs T (sources.getD idx' 0))
        (hr : rayEndLen T (sources.getD idx' 0) w₀ = some r) (hrlen : r.length = len + 1),
        m = len → ℓ.1 = r.getD len 0 →
        (∀ j < len, r.getD (j + 1) 0 ∈ C) → False := by
      intro idx' hidx' r len w₀ hw₀ hr hrlen hml hℓr hrC
      have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
      have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw hidx') hw₀V hr
      rcases hpr.1.2 with ⟨ℓr, qr, hqr, hqr1⟩
      have hqr' : IsRay T.induced len qr := by rwa [hrlen, Nat.add_sub_cancel] at hqr
      have hwalk : ∀ d (hd : d ≤ len), (qr.getVert d).1 = r[d]'(by omega) := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ihd =>
          intro hd
          match d with
          | 0 =>
            rw [qr.getVert_zero]
            have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
            exact (Option.some.inj h0).symm
          | 1 =>
            rw [hqr1]
            have h1 := hpr.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1
            exact (Option.some.inj h1).symm
          | d' + 2 =>
            have hcur := ihd (d' + 1) (by omega) (by omega)
            have hprv := ihd d' (by omega) (by omega)
            have hadj : T.toSimpleGraph.Adj (r[d' + 1]'(by omega)) (qr.getVert (d' + 2)).1 := by
              rw [← hcur]; exact qr.adj_getVert_succ (by have := hqr'.1.2.1; omega)
            rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw hidx') hw₀V hr
                (t := d' + 1) (by omega) (by omega) (qr.getVert (d' + 2)).2 hadj with
                hback | ⟨_, hfwd⟩
            · exfalso
              have hne : qr.getVert d' ≠ qr.getVert (d' + 2) := fun h => by
                rw [SimpleGraph.Walk.getVert_eq_support_getElem qr (by have := hqr'.1.2.1; omega),
                  SimpleGraph.Walk.getVert_eq_support_getElem qr (by have := hqr'.1.2.1; omega)]
                  at h
                have := hqr'.1.1.support_nodup.getElem_inj_iff.mp h; omega
              exact hne (Subtype.ext (hprv.trans hback.symm))
            · exact hfwd
      have hℓr_eq : ℓr = ℓ := Subtype.ext (by
        have hlb := hwalk len le_rfl
        have hqlen : qr.length = len := hqr'.1.2.1
        have hgl : qr.getVert len = ℓr := by rw [← hqlen, qr.getVert_length]
        rw [hgl] at hlb
        rw [hlb, ← List.getD_eq_getElem r 0 (by omega), ← hℓr])
      subst hℓr_eq
      have hp' : IsRay T.induced len p := by rwa [← hml]
      obtain ⟨_, hs_eq⟩ := tree_ray_unique_of_leaf hp' hqr'
      have hcp : ∀ {a₁ a₂ b₁ : {v // v ∈ T.vertices}} (h : a₁ = a₂)
          (W : T.induced.Walk a₁ b₁), W.IsPath → (W.copy h rfl).IsPath := by
        rintro _ _ _ rfl W hW; exact hW
      have hp_eq : p = qr.copy hs_eq.symm rfl :=
        (hT.uniquePath_eq_of_isPath hp'.1.1).trans
          (hT.uniquePath_eq_of_isPath (hcp hs_eq.symm qr hqr'.1.1)).symm
      have hr1_eq : p.getVert 1 = qr.getVert 1 := by
        rw [hp_eq, SimpleGraph.Walk.getVert_copy]
      rw [hp1, hqr1] at hr1_eq
      have hr1_val : r₁.1 = r.getD 1 0 := by
        have := congrArg Subtype.val hr1_eq
        have h1 := hpr.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1
        rw [this, List.getD_eq_getElem r 0 (by omega), Option.some.inj h1]
      exact hr₁ (hr1_val ▸ hrC 0 (by omega))
    rcases hmem.2 with ⟨hma, idx', hidx', hℓe⟩ | ⟨hmb, idx', hidx', hℓe⟩
    · obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at idx' hidx'
      exact hcontra_ch idx' hidx' _ a w₀ hw₀ hr hlen hma hℓe (fun j hj => by
        rw [forkWitness_mem_coreVerts_iff hw]
        refine ⟨idx' / 2, by omega, ?_⟩
        by_cases hev : idx' % 2 = 0
        · right; left; exact ⟨j, hj, by rw [show 2 * (idx' / 2) = idx' by omega]⟩
        · right; right; right; right; left
          exact ⟨j, hj, by rw [show 2 * (idx' / 2) + 1 = idx' by omega]⟩)
    · obtain ⟨w₀, hw₀, hr, hlen, _⟩ := hw.hrayB_at idx' hidx'
      exact hcontra_ch idx' hidx' _ b w₀ hw₀ hr hlen hmb hℓe (fun j hj => by
        rw [forkWitness_mem_coreVerts_iff hw]
        refine ⟨idx' / 2, by omega, ?_⟩
        by_cases hev : idx' % 2 = 0
        · right; right; left; exact ⟨j, hj, by rw [show 2 * (idx' / 2) = idx' by omega]⟩
        · right; right; right; right; right
          exact ⟨j, hj, by rw [show 2 * (idx' / 2) + 1 = idx' by omega]⟩)
  have htail_nc : ∀ d, 1 ≤ d → d ≤ p.length → (p.getVert d).1 ∉ C :=
    fork_nonChosen_ray_tail_not_C hT hw hcross_src hp hnot_ch
  have hℓnc : ℓ.1 ∉ C := by
    have := htail_nc p.length (by omega) le_rfl
    rwa [p.getVert_length] at this
  have hpar_ne : ∀ d, 1 ≤ d → d ≤ m → p.getVert d ≠ forkParent hT hw idx.1 idx.2 := by
    intro d hd1 hdm heq
    have hpar_sp := forkParent_spec hT hw idx.2
    have hne_r1 : r₁ ≠ forkParent hT hw idx.1 idx.2 := fun h =>
      hpar_sp.2 (h ▸ ⟨m, hray_adj, ℓ, p, hp, hp1⟩)
    have hup_p : SimpleGraph.Walk.cons hpar_sp.1 SimpleGraph.Walk.nil =
        hT.uniquePath ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩
          (forkParent hT hw idx.1 idx.2) :=
      hT.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
        (by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
          exact T.induced.ne_of_adj hpar_sp.1))
    have htake_path : (p.takeUntil (p.getVert d) (p.getVert_mem_support d)).IsPath :=
      hp.1.1.takeUntil _
    have htake_eq : (p.takeUntil (p.getVert d) (p.getVert_mem_support d)).copy rfl heq =
        hT.uniquePath ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩
          (forkParent hT hw idx.1 idx.2) :=
      hT.uniquePath_eq_of_isPath (by
        have hcp : ∀ {a₁ a₂ b₁ b₂ : {v // v ∈ T.vertices}} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
            (W : T.induced.Walk a₁ b₁), W.IsPath → (W.copy h1 h2).IsPath := by
          rintro _ _ _ _ rfl rfl W hW; exact hW
        exact hcp rfl heq _ htake_path)
    have htake_cons := htake_eq.trans hup_p.symm
    have h1_eq : ((p.takeUntil (p.getVert d) (p.getVert_mem_support d)).copy rfl heq).getVert 1 =
        forkParent hT hw idx.1 idx.2 := by
      rw [htake_cons]; rfl
    have hlen_eq := congrArg SimpleGraph.Walk.length htake_cons
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil] at hlen_eq
    have hgv1 : p.getVert 1 =
        (p.takeUntil (p.getVert d) (p.getVert_mem_support d)).getVert 1 := by
      have happ := SimpleGraph.Walk.take_spec p (p.getVert_mem_support d)
      conv_lhs => rw [← happ]
      rw [SimpleGraph.Walk.getVert_append]
      simp only [hlen_eq, lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
      have hgl := (p.takeUntil (p.getVert d) (p.getVert_mem_support d)).getVert_length
      rw [hlen_eq] at hgl; exact hgl.symm
    rw [SimpleGraph.Walk.getVert_copy] at h1_eq
    rw [← hgv1, hp1] at h1_eq
    exact hne_r1 h1_eq
  let f : Fin (m + 1) → S.verts := fun d =>
    if hd0 : d.1 = 0 then y
    else embOdd ⟨p.getVert d.1, htail_nc d.1 (by omega) (by omega)⟩
  have hf_inj : Function.Injective f := fun d₁ d₂ h => by
    dsimp only [f] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by omega)
    · exfalso
      have hv := congrArg (fun u : S.verts => u.1.1) h
      rw [hembOdd_val] at hv; omega
    · exfalso
      have hv := congrArg (fun u : S.verts => u.1.1) h
      rw [hembOdd_val] at hv; omega
    · have he : p.getVert d₁.1 = p.getVert d₂.1 := congrArg Subtype.val (hembOdd_inj h)
      rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
        SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at he
      exact Fin.ext (hp.1.1.support_nodup.getElem_inj_iff.mp he)
  have hf_adj : ∀ d : Fin m, S.coe.Adj (f d.castSucc) (f d.succ) := fun d => by
    dsimp only [f]
    by_cases hd0 : d.1 = 0
    · simp only [Fin.val_castSucc, hd0, ↓reduceDIte, Fin.val_succ,
        show ¬(0 + 1 = 0) by omega]
      have heq1 : embOdd ⟨p.getVert 1, htail_nc 1 (by omega) (by omega)⟩ =
          embOdd ⟨r₁, hr₁⟩ := congrArg embOdd (Subtype.ext hp1)
      rwa [heq1]
    · simp only [Fin.val_castSucc, hd0, ↓reduceDIte, Fin.val_succ,
        show ¬(d.1 + 1 = 0) by omega]
      exact hodd_adj _ _ _ _ (p.adj_getVert_succ (by omega))
  have hf0 : f 0 = y := by dsimp only [f]; rfl
  have hfm : f ⟨m, by omega⟩ = embOdd ⟨ℓ, hℓnc⟩ := by
    dsimp only [f]; simp only [show ¬(m = 0) by omega, ↓reduceDIte]
    have hpm : p.getVert m = ℓ := by rw [← hlen_p, p.getVert_length]
    exact congrArg embOdd (Subtype.ext hpm)
  let R : S.coe.Walk y (embOdd ⟨ℓ, hℓnc⟩) := (walkOfPath f hf_adj).copy hf0 hfm
  have hR_gv : ∀ d (hd : d ≤ m), R.getVert d = f ⟨d, by omega⟩ := fun d hd => by
    dsimp only [R]; rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert f hf_adj d hd]
  refine ⟨m, ℓ, hℓnc, R, hm1, ?_, by dsimp only [R]; rw [SimpleGraph.Walk.length_copy,
    walkOfPath_length], ?_, ?_, ?_, ?_⟩
  · have hcp : ∀ {a₁ a₂ b₁ b₂ : S.verts} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
        (W : S.coe.Walk a₁ b₁), W.IsPath → (W.copy h1 h2).IsPath := by
      rintro _ _ _ _ rfl rfl W hW; exact hW
    exact hcp hf0 hfm _ (walkOfPath_isPath f hf_inj hf_adj)
  · rw [hR_gv 1 hm1]; dsimp only [f]; simp only [show ¬(1 = 0) by omega, ↓reduceDIte]
    exact congrArg embOdd (Subtype.ext hp1)
  · intro d hd1 hdm
    rw [hR_gv d hdm]; dsimp only [f]; simp only [show ¬(d = 0) by omega, ↓reduceDIte]
    exact ⟨p.getVert d, htail_nc d hd1 (by omega), rfl, hpar_ne d hd1 hdm⟩
  · intro d hd0 hdm
    have hRd : R.getVert d = embOdd ⟨p.getVert d, htail_nc d (by omega) (by omega)⟩ := by
      rw [hR_gv d (by omega)]; dsimp only [f]; simp only [show ¬(d = 0) by omega, ↓reduceDIte]
    rw [hRd, hdeg_odd]; exact hp.1.2.2.2.2.2 d hd0 (by omega)
  · rw [hdeg_odd]; exact hp.2.2

/-- Glue an all-even path `W : Walk w₀ u` with an odd-tail ray `R : Walk u ℓ` through a
degree-`2` junction `u`. -/
theorem fork_valid_glue_even_odd {T : Graph}
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [S.coe.LocallyFinite]
    {w₀ u ℓ : S.verts} (W : S.coe.Walk w₀ u) (R : S.coe.Walk u ℓ)
    (hWp : W.IsPath)
    (hWev : ∀ d, d ≤ W.length → (W.getVert d).1.1 % 2 = 0)
    (hWdeg2 : ∀ d, 0 < d → d < W.length → S.coe.degree (W.getVert d) = 2)
    (hu2 : S.coe.degree u = 2)
    (hRp : R.IsPath) (hRlen : 1 ≤ R.length)
    (hRodd : ∀ d, 1 ≤ d → d ≤ R.length → (R.getVert d).1.1 % 2 = 1)
    (hRdeg2 : ∀ d, 0 < d → d < R.length → S.coe.degree (R.getVert d) = 2) :
    ∃ Qp : S.coe.Walk w₀ ℓ, Qp.IsPath ∧ Qp.length = W.length + R.length ∧
      u ∈ Qp.support ∧
      (∀ d, 0 < d → d < Qp.length → S.coe.degree (Qp.getVert d) = 2) := by
  let f : Fin (W.length + R.length + 1) → S.verts := fun d =>
    if hd : d.1 ≤ W.length then W.getVert d.1 else R.getVert (d.1 - W.length)
  have hf_inj : Function.Injective f := fun d₁ d₂ h => by
    dsimp only [f] at h
    split_ifs at h with h1 h2 h2
    · rw [SimpleGraph.Walk.getVert_eq_support_getElem W h1,
        SimpleGraph.Walk.getVert_eq_support_getElem W h2] at h
      exact Fin.ext (hWp.support_nodup.getElem_inj_iff.mp h)
    · exfalso
      have e1 := hWev d₁.1 h1; have e2 := hRodd (d₂.1 - W.length) (by omega) (by omega)
      rw [h] at e1; omega
    · exfalso
      have e1 := hRodd (d₁.1 - W.length) (by omega) (by omega); have e2 := hWev d₂.1 h2
      rw [h] at e1; omega
    · rw [SimpleGraph.Walk.getVert_eq_support_getElem R (by omega),
        SimpleGraph.Walk.getVert_eq_support_getElem R (by omega)] at h
      have := hRp.support_nodup.getElem_inj_iff.mp h; exact Fin.ext (by omega)
  have hf_adj : ∀ d : Fin (W.length + R.length), S.coe.Adj (f d.castSucc) (f d.succ) := fun d => by
    dsimp only [f]; simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs with h1 h2 h2
    · exact W.adj_getVert_succ (by omega)
    · have hdW : d.1 = W.length := by omega
      have heq1 : W.getVert d.1 = R.getVert 0 := by rw [hdW, W.getVert_length, R.getVert_zero]
      have heq2 : d.1 + 1 - W.length = 1 := by omega
      rw [heq1, heq2]; exact R.adj_getVert_succ (by omega)
    · omega
    · have h := R.adj_getVert_succ (i := d.1 - W.length) (by omega)
      rwa [show d.1 - W.length + 1 = d.1 + 1 - W.length by omega] at h
  have hf0 : f 0 = w₀ := by dsimp only [f]; simp [W.getVert_zero]
  have hfl : f ⟨W.length + R.length, by omega⟩ = ℓ := by
    dsimp only [f]; simp only [show ¬(W.length + R.length ≤ W.length) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left, R.getVert_length]
  let Qp : S.coe.Walk w₀ ℓ := (walkOfPath f hf_adj).copy hf0 hfl
  have hQp_gv : ∀ d (hd : d ≤ W.length + R.length), Qp.getVert d = f ⟨d, by omega⟩ := fun d hd => by
    dsimp only [Qp]; rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert f hf_adj d hd]
  refine ⟨Qp, ?_, by dsimp only [Qp]; rw [SimpleGraph.Walk.length_copy, walkOfPath_length],
    ?_, ?_⟩
  · have hcp : ∀ {a₁ a₂ b₁ b₂ : S.verts} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
        (P : S.coe.Walk a₁ b₁), P.IsPath → (P.copy h1 h2).IsPath := by
      rintro _ _ _ _ rfl rfl P hP; exact hP
    exact hcp hf0 hfl _ (walkOfPath_isPath f hf_inj hf_adj)
  · have hu_gv : Qp.getVert W.length = u := by
      rw [hQp_gv W.length (by omega)]; dsimp only [f]; simp [W.getVert_length]
    rw [← hu_gv]; exact Qp.getVert_mem_support W.length
  · intro d hd0 hdL
    have hlenQ : Qp.length = W.length + R.length := by
      dsimp only [Qp]; rw [SimpleGraph.Walk.length_copy, walkOfPath_length]
    by_cases h1 : d ≤ W.length
    · have hQd : Qp.getVert d = W.getVert d := by
        rw [hQp_gv d (by omega)]; dsimp only [f]; simp only [h1, ↓reduceDIte]
      rw [hQd]
      by_cases hEq : d = W.length
      · rw [hEq, W.getVert_length]; exact hu2
      · exact hWdeg2 d hd0 (by omega)
    · have hQd : Qp.getVert d = R.getVert (d - W.length) := by
        rw [hQp_gv d (by omega)]; dsimp only [f]; simp only [h1, ↓reduceDIte]
      rw [hQd]; exact hRdeg2 (d - W.length) (by omega) (by omega)

end ForkValidAux

end Papers.arxiv_2301_01696
