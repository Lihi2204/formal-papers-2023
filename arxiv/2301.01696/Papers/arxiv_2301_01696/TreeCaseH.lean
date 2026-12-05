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


public import Papers.arxiv_2301_01696.TreeCaseHPhase3
public import Papers.arxiv_2301_01696.TreeCaseH2Path
public import Papers.arxiv_2301_01696.TreeCaseHPrimrec
public import Papers.arxiv_2301_01696.TreeHalGadget

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 (`lem:TreeHardnessCaseH`): Unique Fracture and `⊕W[1]`-Hardness for `hal`-Number

This module completes Section 4.1 of `arXiv:2301.01696`:
1. `caseH_rainbow_rigid` / `lem_unique_fracture_caseH` (`lem:unique_fracture_caseH`): pigeonhole
   over the `N / 2` disjoint chord vertex bags `B r` plus the Phase-2 depth bound `≤ d` forces
   every chord to split exclusively at its midpoint `caseHMidVert`, yielding
   `rainbow_inducedFracture = coreFracture` and cross-edge target rigidity.
2. `lem_success_Hgadgets` (`lem:success_Hgadgets`): exact cardinality (hence mod-2 parity)
   correspondence between rainbow `T`-copies in `quotientHost` and colour-preserving embeddings
   `(Q_H ♯ τ, c_τ) → (G, c)`.
3. `lem_TreeHardnessCaseH` (`lem:TreeHardnessCaseH`): unconditional `⊕W[1]`-hardness of
   `ParitySub 𝒯` for every recursively enumerable class `𝒯` of trees of unbounded `hal`-number,
   combining the unbounded `2`-path case (`TreeCaseH2Path`) and the bounded `2`-path case
   (`cor_strongHgadget` + `findCaseH`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Unique Fracture & Rigidity (`lem:unique_fracture_caseH`, `lem:success_Hgadgets`) -/

section CaseHUniqueFracture

/-- Helper: in `S_even`, if a sequence of `m + 1` distinct colours `c 0, ..., c m` in `Q` with
`m > d` forms a `Q`-path starting at spine colour `c 0 = pStart.1`, with `c 1 > L` and every
colour `c t` (`t < m`) having a unique `S_even`-preimage, then lifting the path into `S_even`
produces an off-spine vertex at distance `m > d`, contradicting `hdepth_le_d`. -/
private theorem caseH_no_long_offSpine_colorPath {V : Type*}
    {G : SimpleGraph V} (hG : G.IsTree)
    {Q : Graph} {L d : ℕ} {a0 aL : V} {colE : V → ℕ}
    {spineV : Fin (L + 1) → V}
    (hunique_edge : ∀ {q₁ q₂ : ℕ}, q₁ ∈ Q.vertices → q₂ ∈ Q.vertices →
      Q.toSimpleGraph.Adj q₁ q₂ →
      ∃! p : V × V, G.Adj p.1 p.2 ∧ colE p.1 = q₁ ∧ colE p.2 = q₂)
    (hspineV_col : ∀ s : Fin (L + 1), colE (spineV s) = s.1)
    (hmem_P_iff : ∀ u : V, u ∈ (hG.uniquePath a0 aL).support ↔ ∃ s, u = spineV s)
    (hdepth_le_d : ∀ u w : V, u ∈ (hG.uniquePath a0 aL).support → G.Adj u w →
      w ∉ (hG.uniquePath a0 aL).support → ∀ z ∈ hG.sector u w, G.dist u z ≤ d)
    {m : ℕ} (hm : d < m) (c : ℕ → ℕ) (pStart : Fin (L + 1))
    (hc0 : c 0 = pStart.1)
    (hc1_gt : L < c 1)
    (hc_mem : ∀ t ≤ m, c t ∈ Q.vertices)
    (hc_adj : ∀ t < m, Q.toSimpleGraph.Adj (c t) (c (t + 1)))
    (hc_inj : ∀ t₁ ≤ m, ∀ t₂ ≤ m, c t₁ = c t₂ → t₁ = t₂)
    (huniqF : ∀ t < m, ∀ u₁ u₂ : V, colE u₁ = c t → colE u₂ = c t → u₁ = u₂) :
    False := by
  classical
  have hce : ∀ t (ht : t < m),
      ∃ u w : V, G.Adj u w ∧ colE u = c t ∧ colE w = c (t + 1) := fun t ht => by
    obtain ⟨⟨u, w⟩, hsp, _⟩ := hunique_edge (hc_mem t (by omega)) (hc_mem (t + 1) (by omega))
      (hc_adj t ht)
    exact ⟨u, w, hsp⟩
  let chL (t : ℕ) (ht : t < m) : V := (hce t ht).choose
  let chR (t : ℕ) (ht : t < m) : V := (hce t ht).choose_spec.choose
  have hch_adj : ∀ t (ht : t < m), G.Adj (chL t ht) (chR t ht) :=
    fun t ht => (hce t ht).choose_spec.choose_spec.1
  have hch_colL : ∀ t (ht : t < m), colE (chL t ht) = c t :=
    fun t ht => (hce t ht).choose_spec.choose_spec.2.1
  have hch_colR : ∀ t (ht : t < m), colE (chR t ht) = c (t + 1) :=
    fun t ht => (hce t ht).choose_spec.choose_spec.2.2
  let wV : Fin (m + 1) → V := fun t =>
    if ht : t.1 < m then chL t.1 ht else chR (m - 1) (by omega)
  have hwV_col : ∀ t : Fin (m + 1), colE (wV t) = c t.1 := fun t => by
    dsimp only [wV]; split_ifs with ht
    · exact hch_colL t.1 ht
    · rw [hch_colR (m - 1) (by omega)]; congr 1; omega
  have hwV_inj : Function.Injective wV := fun t₁ t₂ h =>
    Fin.ext (hc_inj t₁.1 (by omega) t₂.1 (by omega) (by rw [← hwV_col t₁, ← hwV_col t₂, h]))
  have hwV_adj : ∀ t : Fin m, G.Adj (wV t.castSucc) (wV t.succ) := fun t => by
    dsimp only [wV]
    simp only [Fin.val_castSucc, t.2, ↓reduceDIte, Fin.val_succ]
    split_ifs with ht1
    · rw [← huniqF (t.1 + 1) ht1 (chR t.1 t.2) (chL (t.1 + 1) ht1)
        (hch_colR t.1 t.2) (hch_colL (t.1 + 1) ht1)]
      exact hch_adj t.1 t.2
    · have hsub : (⟨t.1, t.2⟩ : {n // n < m}) = ⟨m - 1, by omega⟩ :=
        Subtype.ext (by dsimp only; omega)
      have h1 : chR t.1 t.2 = chR (m - 1) (by omega) :=
        congrArg (fun x : {n // n < m} => chR x.1 x.2) hsub
      rw [← h1]; exact hch_adj t.1 t.2
  have hwV0 : wV 0 = spineV pStart :=
    huniqF 0 (by omega) _ _ (hwV_col 0) ((hspineV_col pStart).trans hc0.symm)
  have hwV1_notP : wV ⟨1, by omega⟩ ∉ (hG.uniquePath a0 aL).support := by
    rw [hmem_P_iff]
    rintro ⟨t, ht⟩
    have hc := congrArg colE ht
    rw [hwV_col, hspineV_col] at hc
    dsimp only at hc
    have ht_lt := t.2
    omega
  have hup := hG.uniquePath_eq_of_isPath (walkOfPath_isPath wV hwV_inj hwV_adj)
  have hsec : wV ⟨m, by omega⟩ ∈ hG.sector (wV 0) (wV ⟨1, by omega⟩) := by
    rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def,
      ← hup, walkOfPath_support, List.mem_map]
    exact ⟨⟨1, by omega⟩, List.mem_finRange _, rfl⟩
  have hdist : G.dist (wV 0) (wV ⟨m, by omega⟩) = m := by
    rw [← hG.uniquePath_length_eq_dist, ← hup, walkOfPath_length]
  have hle := hdepth_le_d (wV 0) (wV ⟨1, by omega⟩)
    ((hmem_P_iff _).mpr ⟨pStart, hwV0⟩) (hwV_adj ⟨0, by omega⟩) hwV1_notP _ hsec
  omega

/-- **Phase 3b fibre cardinality characterization (`caseH_rainbow_fibre_cards`)**:
In the even subtree `S_even` of a rainbow `T`-copy `S` in `quotientHost`, every midpoint vertex
`caseHMidVert k L d r` has fibre cardinality `2` and every other vertex of `caseHQ k d juncs`
has fibre cardinality `1`. -/
private theorem caseH_rainbow_fibre_cards {T : Graph} (hT : T.induced.IsTree)
    {k d : ℕ} {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays)
    (hspec : QuotientCoreSpec T (caseHQ k d juncs) (caseHCoreMap k d path juncs rays))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = caseHQ k d juncs)
    {S : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.IsRainbow S)
    [Fintype {u : S.verts // u.1.1 % 2 = 0}] :
    ∀ q ∈ (caseHQ k d juncs).vertices,
      (Finset.univ.filter fun u : {u : S.verts // u.1.1 % 2 = 0} =>
        lookupCol x.host x.colList (u.1.1.1 / 2) = q).card =
        if (∃ r < 2 * k * (2 * k), q = caseHMidVert k (caseHCoreLen k juncs) d r) then 2
        else 1 := by
  classical
  set N := 2 * k * (2 * k) with hN
  set L := caseHCoreLen k juncs with hL
  set i0 := juncs.getD 0 0 with hi0
  let coreMap := caseHCoreMap k d path juncs rays
  let C := coreVerts coreMap
  let Q := caseHQ k d juncs
  have hk := hw.hk
  have hd := hw.hd
  have hN4 : 4 ≤ N := by rw [hN]; nlinarith
  have hjPos_inj : ∀ r₁ r₂, r₁ < N → r₂ < N →
      caseHJPos juncs r₁ = caseHJPos juncs r₂ → r₁ = r₂ := fun r₁ r₂ hr₁ hr₂ heq => by
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have := caseHJPos_strictMono hw.hjunc hlt hr₂; omega
    · rfl
    · have := caseHJPos_strictMono hw.hjunc hgt hr₁; omega
  let EvenV := {u : S.verts // u.1.1 % 2 = 0}
  let S_even : SimpleGraph EvenV := S.coe.induce {u : S.verts | u.1.1 % 2 = 0}
  let colE : EvenV → ℕ := fun u => lookupCol x.host x.colList (u.1.1.1 / 2)
  let F : ℕ → Finset EvenV := fun q => Finset.univ.filter fun u : EvenV => colE u = q
  obtain ⟨hSev, a0, aL, spineV, hcolE_mem_Q, hunique_Sev_edge, _, _,
      hspineV_col', hspineV_adj, hmem_Peven_iff, hdepth_le_d⟩ :=
    caseH_rainbow_spine_path hT hw hspec hx hpat hIso hRain
  have hspineV_col : ∀ s, colE (spineV s) = s.1 := hspineV_col'
  set P_even := hSev.uniquePath a0 aL
  have hspineV_inj : Function.Injective spineV := fun s₁ s₂ h =>
    Fin.ext (by
      have h1 := hspineV_col s₁
      have h2 := hspineV_col s₂
      rw [h] at h1
      exact h1.symm.trans h2)
  have hF_pos : ∀ q ∈ Q.vertices, 1 ≤ (F q).card := fun q hq => by
    obtain ⟨⟨q', hq'⟩, hqadj⟩ := caseHQ_noIsolated hw.hjunc ⟨q, hq⟩
    obtain ⟨⟨u, _⟩, ⟨_, hcu, _⟩, _⟩ := hunique_Sev_edge hq hq' hqadj
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩⟩
  -- STEP 3: Pigeonhole on the `N / 2` disjoint chord sets `B(r)` (`r < chordPartner k r`)!
  -- First compute `Fintype.card EvenV = (L + 1) + N * d` and
  -- `Fintype.card {q // q ∈ Q.vertices} = (L + 1) + N * (d - 1) + N / 2`.
  have hEven_card : Fintype.card EvenV = (L + 1) + N * d := by
    have hS_tot : Fintype.card S.verts = Fintype.card {v // v ∈ T.vertices} :=
      Fintype.card_congr (Classical.choice hIso).toEquiv
    have hsplit : Fintype.card EvenV + Fintype.card {u : S.verts // u.1.1 % 2 = 1} =
        Fintype.card S.verts := by
      have h1 : Fintype.card {u : S.verts // ¬u.1.1 % 2 = 0} =
          Fintype.card S.verts - Fintype.card EvenV :=
        Fintype.card_subtype_compl (fun u : S.verts => u.1.1 % 2 = 0)
      have hle : Fintype.card EvenV ≤ Fintype.card S.verts :=
        Fintype.card_subtype_le (fun u : S.verts => u.1.1 % 2 = 0)
      have h2 : Fintype.card {u : S.verts // ¬u.1.1 % 2 = 0} =
          Fintype.card {u : S.verts // u.1.1 % 2 = 1} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun u => by omega)
      omega
    have hOdd_card : Fintype.card {u : S.verts // u.1.1 % 2 = 1} =
        Fintype.card {t : {v // v ∈ T.vertices} // t.1 ∉ C} := by
      refine Fintype.card_congr
        { toFun := fun u =>
            let hm := (quotientHost_mem_vertices_iff u.1.1.1).mp u.1.1.2
            ⟨⟨u.1.1.1 / 2, by
              rcases hm with ⟨g, _, hge⟩ | ⟨t, htV, _, hte⟩
              · have := u.2; omega
              · have : u.1.1.1 / 2 = t := by omega
                rwa [this]⟩, by
              dsimp only
              rcases hm with ⟨g, _, hge⟩ | ⟨t, _, htnc, hte⟩
              · have := u.2; omega
              · have : u.1.1.1 / 2 = t := by omega
                rwa [this]⟩
          invFun := fun t =>
            let hm := quotientRainbow_nonCore_mem hspec hIso hRain t.1.2 t.2
            ⟨⟨⟨2 * t.1.1 + 1, hm.choose⟩, hm.choose_spec⟩, by dsimp only; omega⟩
          left_inv := fun u => by
            apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
            have := u.2; dsimp only; omega
          right_inv := fun t => by
            apply Subtype.ext; apply Subtype.ext; dsimp only; omega }
    have hT_split : Fintype.card {t : {v // v ∈ T.vertices} // t.1 ∈ C} +
        Fintype.card {t : {v // v ∈ T.vertices} // t.1 ∉ C} =
        Fintype.card {v // v ∈ T.vertices} := by
      have h1 := Fintype.card_subtype_compl (fun t : {v // v ∈ T.vertices} => t.1 ∈ C)
      have h2 := Fintype.card_subtype_le (fun t : {v // v ∈ T.vertices} => t.1 ∈ C)
      omega
    have hC_card : Fintype.card {t : {v // v ∈ T.vertices} // t.1 ∈ C} = C.length := by
      rw [← List.toFinset_card_of_nodup hspec.nodup_fst, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun t => ⟨t.1.1, List.mem_toFinset.mpr t.2⟩
          invFun := fun x => ⟨⟨x.1, hspec.core_sub_T x.1 (List.mem_toFinset.mp x.2)⟩,
            List.mem_toFinset.mp x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hC_len : C.length = (L + 1) + N * d := by
      dsimp only [C, coreMap, coreVerts_def, caseHCoreMap_def]
      rw [List.length_map, List.length_append, List.length_map, List.length_range,
        List.length_flatMap]
      simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
        smul_eq_mul, ← hL, ← hN]
    omega
  let QVerts : Finset ℕ := (Q.vertices).toFinset
  have hQ_card : QVerts.card = (L + 1) + N * (d - 1) + N / 2 := by
    let S_sp : Finset ℕ := Finset.range (L + 1)
    let S_ray : Finset ℕ := (Finset.range N).biUnion fun r =>
      (Finset.range (d - 1)).image fun s => caseHRayVert L d r (s + 1)
    let Chords : Finset ℕ := (Finset.range N).filter fun r => r < chordPartner k r
    let S_mid : Finset ℕ := Chords.image fun r => caseHMidVert k L d r
    have hChords_card : Chords.card = N / 2 := by
      have hpart : (Finset.range N).card = Chords.card +
          ((Finset.range N).filter fun r => ¬r < chordPartner k r).card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hbij_card : Chords.card =
          ((Finset.range N).filter fun r => ¬r < chordPartner k r).card := by
        refine Finset.card_bij (fun r _ => chordPartner k r) ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_filter, Finset.mem_range] at hr ⊢
          refine ⟨chordPartner_lt hk hr.1, ?_⟩
          rw [chordPartner_invol hk hr.1]; omega
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
          have := congrArg (chordPartner k) heq
          rwa [chordPartner_invol hk hr₁.1, chordPartner_invol hk hr₂.1] at this
        · intro r hr
          rw [Finset.mem_filter, Finset.mem_range] at hr
          have hne := (chordPartner_ne hk hr.1).1
          refine ⟨chordPartner k r, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (chordPartner_lt hk hr.1), ?_⟩, chordPartner_invol hk hr.1⟩
          rw [chordPartner_invol hk hr.1]; omega
      rw [Finset.card_range] at hpart; omega
    have hS_sp_card : S_sp.card = L + 1 := Finset.card_range _
    have hS_ray_card : S_ray.card = N * (d - 1) := by
      rw [Finset.card_biUnion]
      · have h1 : ∀ r ∈ Finset.range N,
            ((Finset.range (d - 1)).image fun s => caseHRayVert L d r (s + 1)).card = d - 1 := by
          intro r _
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
          have := (caseHRayVert_inj (by omega) (by omega) (by omega) (by omega) heq).2; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul]
      · intro r₁ hr₁ r₂ hr₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rw [Finset.mem_image] at hq1 hq2
        rcases hq1 with ⟨s₁, hs₁, rfl⟩
        rcases hq2 with ⟨s₂, hs₂, heq⟩
        rw [Finset.mem_range] at hs₁ hs₂
        exact hne (caseHRayVert_inj (by omega) (by omega) (by omega) (by omega) heq.symm).1
    have hS_mid_card : S_mid.card = N / 2 := by
      rw [Finset.card_image_of_injOn, hChords_card]
      intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      rcases (caseHMidVert_eq_iff hk hr₁.1 hr₂.1).mp heq with rfl | hcp
      · rfl
      · have := hr₁.2; rw [hcp, chordPartner_invol hk hr₂.1] at this; omega
    have hQ_eq : QVerts = S_sp ∪ S_ray ∪ S_mid := by
      ext q
      simp only [QVerts, Q, List.mem_toFinset, caseHQ_mem_vertices_iff hk, Finset.mem_union,
        S_sp, S_ray, S_mid, Chords, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter]
      constructor
      · rintro (hq | ⟨r, hr, t, ht1, ht2, rfl⟩ | ⟨r, hr, rfl⟩)
        · left; left; omega
        · left; right; exact ⟨r, hr, t - 1, by omega, by congr 1; omega⟩
        · right
          rcases lt_or_gt_of_ne (chordPartner_ne hk hr).1.symm with hlt | hgt
          · exact ⟨r, ⟨hr, hlt⟩, rfl⟩
          · refine ⟨chordPartner k r, ⟨chordPartner_lt hk hr, ?_⟩, caseHMidVert_symm hk hr⟩
            rw [chordPartner_invol hk hr]; exact hgt
      · rintro ((hq | ⟨r, hr, s, hs, rfl⟩) | ⟨r, ⟨hr, _⟩, rfl⟩)
        · left; omega
        · right; left; exact ⟨r, hr, s + 1, by omega, by omega, rfl⟩
        · right; right; exact ⟨r, hr, rfl⟩
    have hdisj1 : Disjoint S_sp S_ray := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [S_sp, S_ray, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image] at h1 h2
      rcases h2 with ⟨r, hr, s, hs, rfl⟩
      have := (caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ s + 1) (by omega : s + 1 < d)).1
      omega
    have hdisj2 : Disjoint (S_sp ∪ S_ray) S_mid := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [S_sp, S_ray, S_mid, Chords, Finset.mem_union, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at h1 h2
      rcases h2 with ⟨r, ⟨hr, _⟩, rfl⟩
      have hge := caseHMidVert_ge k L d r
      rcases h1 with h1 | ⟨r', hr', s, hs, heq⟩
      · omega
      · have := (caseHRayVert_bounds (L := L) hr' (by omega : 1 ≤ s + 1) (by omega : s + 1 < d)).2
        rw [heq] at this; omega
    rw [hQ_eq, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hS_sp_card, hS_ray_card, hS_mid_card]
  -- Total excess `∑ q ∈ QVerts, ((F q).card - 1) = N / 2`!
  have hsum_excess : ∑ q ∈ QVerts, ((F q).card - 1) = N / 2 := by
    have hsum_F : ∑ q ∈ QVerts, (F q).card = Fintype.card EvenV := by
      rw [← Finset.card_biUnion]
      · have hunion : QVerts.biUnion F = Finset.univ := by
          ext u; simp only [Finset.mem_biUnion, QVerts, List.mem_toFinset, F, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          exact ⟨colE u, hcolE_mem_Q u, rfl⟩
        rw [hunion, Finset.card_univ]
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hsub_sum : ∑ q ∈ QVerts, ((F q).card - 1) + QVerts.card = ∑ q ∈ QVerts, (F q).card := by
      have h1 : ∀ q ∈ QVerts, ((F q).card - 1) + 1 = (F q).card := fun q hq => by
        have := hF_pos q (List.mem_toFinset.mp hq); omega
      calc ∑ q ∈ QVerts, ((F q).card - 1) + QVerts.card
          = ∑ q ∈ QVerts, (((F q).card - 1) + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ q ∈ QVerts, (F q).card := Finset.sum_congr rfl h1
    have hNd : N * d = N * (d - 1) + N := by
      cases d with
      | zero => omega
      | succ d' => simp [Nat.mul_succ]
    have hN_even : 2 * (N / 2) = N := by
      have h2 : N = 2 * (k * (2 * k)) := by rw [hN]; ring
      omega
    omega
  -- Define the `N / 2` chord paths `fullChordVert r s` (`0 ≤ s ≤ 2 * d`) for `r < chordPartner k r`
  -- and their pairwise disjoint vertex bags `B r ⊆ QVerts`!
  let Chords : Finset ℕ := (Finset.range N).filter fun r => r < chordPartner k r
  let chordVert (r t : ℕ) : ℕ :=
    if t = 0 then caseHJPos juncs r
    else if t < d then caseHRayVert L d r t
    else caseHMidVert k L d r
  let fullChordVert (r s : ℕ) : ℕ :=
    if s ≤ d then chordVert r s else chordVert (chordPartner k r) (2 * d - s)
  let B (r : ℕ) : Finset ℕ := (Finset.range (2 * d + 1)).image (fullChordVert r)
  have hfull_mem_Q : ∀ r (hr : r < N) s (hs : s ≤ 2 * d), fullChordVert r s ∈ Q.vertices := by
    intro r hr s hs
    have hcp := chordPartner_lt hk hr
    dsimp only [fullChordVert, chordVert]
    rw [caseHQ_mem_vertices_iff hk]
    split_ifs with h1 h2 h3 h4 h5
    · exact Or.inl (caseHJPos_le_coreLen hw.hjunc hr)
    · exact Or.inr (Or.inl ⟨r, hr, s, by omega, h3, rfl⟩)
    · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
    · exact Or.inl (caseHJPos_le_coreLen hw.hjunc hcp)
    · exact Or.inr (Or.inl ⟨chordPartner k r, hcp, 2 * d - s, by omega, h5, rfl⟩)
    · exact Or.inr (Or.inr ⟨chordPartner k r, hcp, rfl⟩)
  have hfull_adj : ∀ r (hr : r < N) s (hs : s < 2 * d),
      Q.toSimpleGraph.Adj (fullChordVert r s) (fullChordVert r (s + 1)) := by
    intro r hr s hs
    have hcp := chordPartner_lt hk hr
    dsimp only [fullChordVert, chordVert]
    by_cases hsd : s + 1 ≤ d
    · by_cases hs0 : s = 0
      · rcases hs0 with rfl
        by_cases hd1 : d = 1
        · simp only [Nat.zero_le, ↓reduceIte, hsd, show (1 : ℕ) ≠ 0 by omega,
            show ¬(1 < d) by omega]
          exact caseHQ_adj_junc_mid hw.hjunc hd1 hr
        · simp only [Nat.zero_le, ↓reduceIte, hsd, show (1 : ℕ) ≠ 0 by omega,
            show 1 < d by omega]
          exact caseHQ_adj_junc_ray hw.hjunc (by omega) hr
      · by_cases hs1 : s + 1 < d
        · simp only [show s ≤ d by omega, hs0, show s < d by omega, hsd,
            show s + 1 ≠ 0 by omega, hs1, ↓reduceIte]
          exact caseHQ_adj_ray_step (d := d) (by omega) hr (by omega) hs1
        · have hse : s = d - 1 := by omega
          simp only [show s ≤ d by omega, hs0, show s < d by omega, hsd,
            show s + 1 ≠ 0 by omega, hs1, ↓reduceIte]
          rw [hse]
          exact caseHQ_adj_ray_mid (d := d) (juncs := juncs) (by omega) hr
    · by_cases hsd0 : s = d
      · rw [hsd0]
        by_cases hd1 : d = 1
        · simp only [le_refl, show d ≠ 0 by omega, lt_self_iff_false,
            show ¬(d + 1 ≤ d) by omega, show 2 * d - (d + 1) = 0 by omega, ↓reduceIte]
          rw [← caseHMidVert_symm hk hr]
          exact (caseHQ_adj_junc_mid hw.hjunc hd1 hcp).symm
        · simp only [le_refl, show d ≠ 0 by omega, lt_self_iff_false,
            show ¬(d + 1 ≤ d) by omega, show 2 * d - (d + 1) ≠ 0 by omega,
            show 2 * d - (d + 1) < d by omega, ↓reduceIte]
          rw [← caseHMidVert_symm hk hr, show 2 * d - (d + 1) = d - 1 by omega]
          exact (caseHQ_adj_ray_mid (d := d) (juncs := juncs) (by omega) hcp).symm
      · by_cases hs2 : s + 1 = 2 * d
        · simp only [show ¬(s ≤ d) by omega, hsd, show 2 * d - s ≠ 0 by omega,
            show 2 * d - s < d by omega, show 2 * d - (s + 1) = 0 by omega, ↓reduceIte]
          rw [show 2 * d - s = 1 by omega]
          exact (caseHQ_adj_junc_ray hw.hjunc (by omega) hcp).symm
        · simp only [show ¬(s ≤ d) by omega, hsd, show 2 * d - s ≠ 0 by omega,
            show 2 * d - s < d by omega, show 2 * d - (s + 1) ≠ 0 by omega,
            show 2 * d - (s + 1) < d by omega, ↓reduceIte]
          have hstep := (caseHQ_adj_ray_step (d := d) (juncs := juncs) (by omega) hcp
            (t := 2 * d - (s + 1)) (by omega) (by omega)).symm
          simpa [show 2 * d - (s + 1) + 1 = 2 * d - s by omega] using hstep
  have hfull_class : ∀ r (hr : r < N) s (hs : s ≤ 2 * d),
      (fullChordVert r s ≤ L ∧
        ((s = 0 ∧ fullChordVert r s = caseHJPos juncs r) ∨
         (s = 2 * d ∧ fullChordVert r s = caseHJPos juncs (chordPartner k r)))) ∨
      (L + 1 ≤ fullChordVert r s ∧ fullChordVert r s < (L + 1) + 2 * k * (2 * k) * (d - 1) ∧
        ((0 < s ∧ s < d ∧ fullChordVert r s = caseHRayVert L d r s) ∨
         (d < s ∧ s < 2 * d ∧
           fullChordVert r s = caseHRayVert L d (chordPartner k r) (2 * d - s)))) ∨
      ((L + 1) + 2 * k * (2 * k) * (d - 1) ≤ fullChordVert r s ∧
        s = d ∧ fullChordVert r s = caseHMidVert k L d r) := by
    intro r hr s hs
    have hcp := chordPartner_lt hk hr
    dsimp only [fullChordVert, chordVert]
    by_cases hs0 : s = 0
    · rcases hs0 with rfl
      left
      simp only [Nat.zero_le, ↓reduceIte]
      exact ⟨caseHJPos_le_coreLen hw.hjunc hr, Or.inl ⟨trivial, trivial⟩⟩
    · by_cases hsd : s < d
      · right; left
        have hle : s ≤ d := by omega
        have hb := caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ s) hsd
        simp only [hle, hs0, hsd, ↓reduceIte]
        exact ⟨hb.1, hb.2, Or.inl ⟨by omega, trivial, trivial⟩⟩
      · by_cases hseq : s = d
        · rw [hseq]
          right; right
          simp only [le_refl, ↓reduceIte, show d ≠ 0 by omega, lt_self_iff_false]
          exact ⟨caseHMidVert_ge k L d r, trivial, trivial⟩
        · by_cases hs2d : s = 2 * d
          · rcases hs2d with rfl
            left
            simp only [show ¬(2 * d ≤ d) by omega, ↓reduceIte, Nat.sub_self]
            exact ⟨caseHJPos_le_coreLen hw.hjunc hcp, Or.inr ⟨trivial, trivial⟩⟩
          · right; left
            have hb := caseHRayVert_bounds (L := L) hcp
              (by omega : 1 ≤ 2 * d - s) (by omega : 2 * d - s < d)
            simp only [show ¬(s ≤ d) by omega, ↓reduceIte,
              show 2 * d - s ≠ 0 by omega, show 2 * d - s < d by omega]
            exact ⟨hb.1, hb.2, Or.inr ⟨by omega, by omega, trivial⟩⟩
  have hfull_inj : ∀ r (hr : r < N) s₁ s₂, s₁ ≤ 2 * d → s₂ ≤ 2 * d →
      fullChordVert r s₁ = fullChordVert r s₂ → s₁ = s₂ := by
    intro r hr s₁ s₂ hs₁ hs₂ heq
    have hcp := chordPartner_lt hk hr
    have hne := (chordPartner_ne hk hr).1
    rcases hfull_class r hr s₁ hs₁ with
        ⟨hb1, ⟨rfl, hv1⟩ | ⟨rfl, hv1⟩⟩ |
        ⟨hb1a, hb1b, ⟨hs1a, hs1b, hv1⟩ | ⟨hs1a, hs1b, hv1⟩⟩ |
        ⟨hb1, rfl, hv1⟩ <;>
      rcases hfull_class r hr s₂ hs₂ with
        ⟨hb2, ⟨rfl, hv2⟩ | ⟨rfl, hv2⟩⟩ |
        ⟨hb2a, hb2b, ⟨hs2a, hs2b, hv2⟩ | ⟨hs2a, hs2b, hv2⟩⟩ |
        ⟨hb2, rfl, hv2⟩ <;>
      try omega
    · exact absurd (hjPos_inj r (chordPartner k r) hr hcp (hv1.symm.trans (heq.trans hv2))).symm hne
    · exact absurd (hjPos_inj (chordPartner k r) r hcp hr (hv1.symm.trans (heq.trans hv2))) hne
    · exact (caseHRayVert_inj (by omega) hs1b (by omega) hs2b (hv1.symm.trans (heq.trans hv2))).2
    · exact absurd
        (caseHRayVert_inj (by omega) hs1b (by omega) (by omega)
          (hv1.symm.trans (heq.trans hv2))).1.symm hne
    · exact absurd
        (caseHRayVert_inj (by omega) (by omega) (by omega) hs2b
          (hv1.symm.trans (heq.trans hv2))).1 hne
    · have := (caseHRayVert_inj (by omega) (by omega) (by omega) (by omega)
        (hv1.symm.trans (heq.trans hv2))).2
      omega
  -- Pairwise disjointness of `B r` for distinct `r₁, r₂ ∈ Chords`, and `B r ⊆ QVerts`.
  have hB_sub : ∀ r ∈ Chords, B r ⊆ QVerts := by
    intro r hr q hq
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_image] at hq
    rcases hq with ⟨s, hs, rfl⟩
    rw [Finset.mem_range] at hs
    exact List.mem_toFinset.mpr (hfull_mem_Q r hr.1 s (by omega))
  have hB_disj : (↑Chords : Set ℕ).PairwiseDisjoint B := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    change Disjoint (B r₁) (B r₂)
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨s₁, hs₁, rfl⟩
    rcases h2 with ⟨s₂, hs₂, heq⟩
    rw [Finset.mem_range] at hs₁ hs₂
    have hcp1 := chordPartner_lt hk hr₁.1
    have hcp2 := chordPartner_lt hk hr₂.1
    have hne_cp : r₁ ≠ chordPartner k r₂ ∧ chordPartner k r₁ ≠ r₂ ∧
        chordPartner k r₁ ≠ chordPartner k r₂ := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := hr₁.2; rw [h, chordPartner_invol hk hr₂.1] at this; omega
      · have := hr₂.2; rw [← h, chordPartner_invol hk hr₁.1] at this; omega
      · have := congrArg (chordPartner k) h
        rw [chordPartner_invol hk hr₁.1, chordPartner_invol hk hr₂.1] at this
        exact hne this
    rcases hfull_class r₁ hr₁.1 s₁ (by omega) with
        ⟨hb1, ⟨rfl, hv1⟩ | ⟨rfl, hv1⟩⟩ |
        ⟨hb1a, hb1b, ⟨hs1a, hs1b, hv1⟩ | ⟨hs1a, hs1b, hv1⟩⟩ |
        ⟨hb1, rfl, hv1⟩ <;>
      rcases hfull_class r₂ hr₂.1 s₂ (by omega) with
        ⟨hb2, ⟨rfl, hv2⟩ | ⟨rfl, hv2⟩⟩ |
        ⟨hb2a, hb2b, ⟨hs2a, hs2b, hv2⟩ | ⟨hs2a, hs2b, hv2⟩⟩ |
        ⟨hb2, rfl, hv2⟩ <;>
      try omega
    · exact hne (hjPos_inj r₁ r₂ hr₁.1 hr₂.1 (hv1.symm.trans (heq.symm.trans hv2)))
    · exact hne_cp.1 (hjPos_inj r₁ (chordPartner k r₂) hr₁.1 hcp2
        (hv1.symm.trans (heq.symm.trans hv2)))
    · exact hne_cp.2.1 (hjPos_inj (chordPartner k r₁) r₂ hcp1 hr₂.1
        (hv1.symm.trans (heq.symm.trans hv2)))
    · exact hne_cp.2.2 (hjPos_inj (chordPartner k r₁) (chordPartner k r₂) hcp1 hcp2
        (hv1.symm.trans (heq.symm.trans hv2)))
    · exact hne (caseHRayVert_inj (by omega) hs1b (by omega) hs2b
        (hv1.symm.trans (heq.symm.trans hv2))).1
    · exact hne_cp.1 (caseHRayVert_inj (by omega) hs1b (by omega) (by omega)
        (hv1.symm.trans (heq.symm.trans hv2))).1
    · exact hne_cp.2.1 (caseHRayVert_inj (by omega) (by omega) (by omega) hs2b
        (hv1.symm.trans (heq.symm.trans hv2))).1
    · exact hne_cp.2.2 (caseHRayVert_inj (by omega) (by omega) (by omega) (by omega)
        (hv1.symm.trans (heq.symm.trans hv2))).1
    · rcases (caseHMidVert_eq_iff hk hr₁.1 hr₂.1).mp (hv1.symm.trans (heq.symm.trans hv2)) with
          h | h
      · exact hne h
      · exact hne_cp.1 h
  -- Every chord `r ∈ Chords` must have `∑ q ∈ B r, ((F q).card - 1) ≥ 1` (else it forms a cycle
  -- with `P_even` in the tree `S_even`)!
  have hB_ge1 : ∀ r ∈ Chords, 1 ≤ ∑ q ∈ B r, ((F q).card - 1) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    by_contra h0
    have hall1 : ∀ s ≤ 2 * d, (F (fullChordVert r s)).card = 1 := by
      intro s hs
      have hmem : fullChordVert r s ∈ B r :=
        Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩
      have hle := Finset.single_le_sum (f := fun q => (F q).card - 1)
        (fun _ _ => Nat.zero_le _) hmem
      have hpos := hF_pos _ (hfull_mem_Q r hr.1 s hs)
      omega
    -- Every `s ≤ 2 * d` has a unique vertex `cV s ∈ F (fullChordVert r s)`, forming a path in
    -- `S_even` from `spineV (caseHJPos r)` to `spineV (caseHJPos (chordPartner k r))` whose first
    -- interior vertex has colour `fullChordVert r 1 > L`, hence NOT on `P_even`!
    let cV : Fin (2 * d + 1) → EvenV := fun s =>
      (Finset.card_pos.mp (by rw [hall1 s.1 (by omega)]; omega)).choose
    have hcV_mem : ∀ s : Fin (2 * d + 1), cV s ∈ F (fullChordVert r s.1) := fun s =>
      (Finset.card_pos.mp (by rw [hall1 s.1 (by omega)]; omega)).choose_spec
    have hcV_uniq : ∀ (s : Fin (2 * d + 1)) (u : EvenV),
        colE u = fullChordVert r s.1 → u = cV s := fun s u hcu => by
      have hcard1 := hall1 s.1 (by omega)
      rcases Finset.card_eq_one.mp hcard1 with ⟨v₀, hv₀⟩
      have h1 : u ∈ ({v₀} : Finset EvenV) := hv₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
      have h2 : cV s ∈ ({v₀} : Finset EvenV) := hv₀ ▸ hcV_mem s
      simp only [Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    have hcV_col : ∀ s : Fin (2 * d + 1), colE (cV s) = fullChordVert r s.1 := fun s =>
      (Finset.mem_filter.mp (hcV_mem s)).2
    have hcV_inj : Function.Injective cV := fun s₁ s₂ h =>
      Fin.ext (hfull_inj r hr.1 s₁.1 s₂.1 (by omega) (by omega)
        (by rw [← hcV_col s₁, ← hcV_col s₂, h]))
    have hcV_adj : ∀ s : Fin (2 * d), S_even.Adj (cV s.castSucc) (cV s.succ) := fun s => by
      obtain ⟨⟨u, w⟩, ⟨huw, hcu, hcw⟩, _⟩ := hunique_Sev_edge
        (hfull_mem_Q r hr.1 s.1 (by omega)) (hfull_mem_Q r hr.1 (s.1 + 1) (by omega))
        (hfull_adj r hr.1 s.1 s.2)
      rw [← hcV_uniq s.castSucc u hcu, ← hcV_uniq s.succ w hcw]
      exact huw
    -- `cV 0` and `cV (2*d)` are spine vertices `spineV p₀` and `spineV p₁`!
    have hcp := chordPartner_lt hk hr.1
    let pA : Fin (L + 1) :=
      ⟨caseHJPos juncs r, Nat.lt_succ_of_le (caseHJPos_le_coreLen hw.hjunc hr.1)⟩
    let pB : Fin (L + 1) := ⟨caseHJPos juncs (chordPartner k r),
      Nat.lt_succ_of_le (caseHJPos_le_coreLen hw.hjunc hcp)⟩
    have hcV0 : cV 0 = spineV pA := (hcV_uniq 0 (spineV pA) (by
      rw [hspineV_col]; dsimp only [pA, fullChordVert, chordVert]; simp)).symm
    have hcVL : cV ⟨2 * d, by omega⟩ = spineV pB := (hcV_uniq ⟨2 * d, by omega⟩ (spineV pB) (by
      rw [hspineV_col]; dsimp only [pB, fullChordVert, chordVert]
      simp [show ¬(2 * d ≤ d) by omega])).symm
    -- Yet `walkOfPath cV hcV_adj` and the spine subpath from `pA` to `pB` are TWO DISTINCT paths
    -- between `spineV pA` and `spineV pB` in the tree `S_even`, contradiction!
    have hpAB : pA.1 < pB.1 := by
      have := caseHJPos_strictMono hw.hjunc hr.2 hcp
      dsimp only [pA, pB]; omega
    let spSub : Fin (pB.1 - pA.1 + 1) → EvenV := fun t => spineV ⟨pA.1 + t.1, by omega⟩
    have hspSub_inj : Function.Injective spSub := fun t₁ t₂ h =>
      Fin.ext (by have := congrArg Fin.val (hspineV_inj h); dsimp only at this; omega)
    have hspSub_adj : ∀ t : Fin (pB.1 - pA.1), S_even.Adj (spSub t.castSucc) (spSub t.succ) :=
      fun t => hspineV_adj ⟨pA.1 + t.1, by omega⟩
    have hcp_p : ∀ {u u' v v' : EvenV} (h1 : u = u') (h2 : v = v') (w : S_even.Walk u v),
        w.IsPath → (w.copy h1 h2).IsPath := by intros; subst_vars; assumption
    have hpath1 := hSev.uniquePath_eq_of_isPath
      (hcp_p hcV0 hcVL _ (walkOfPath_isPath cV hcV_inj hcV_adj))
    have hsp0 : spSub 0 = spineV pA := by
      dsimp only [spSub]; exact congrArg spineV (Fin.ext (by simp))
    have hspL : spSub ⟨pB.1 - pA.1, by omega⟩ = spineV pB := by
      dsimp only [spSub]; exact congrArg spineV (Fin.ext (by dsimp only; omega))
    have hpath2 := hSev.uniquePath_eq_of_isPath
      (hcp_p hsp0 hspL _ (walkOfPath_isPath spSub hspSub_inj hspSub_adj))
    have hmem_c1 : cV ⟨1, by omega⟩ ∈ (hSev.uniquePath (spineV pA) (spineV pB)).support := by
      rw [← hpath1, SimpleGraph.Walk.support_copy, walkOfPath_support, List.mem_map]
      exact ⟨⟨1, by omega⟩, List.mem_finRange _, rfl⟩
    rw [← hpath2, SimpleGraph.Walk.support_copy, walkOfPath_support, List.mem_map] at hmem_c1
    rcases hmem_c1 with ⟨t, _, ht⟩
    have hcol_eq := congrArg colE ht
    rw [hcV_col] at hcol_eq
    dsimp only [spSub] at hcol_eq
    rw [hspineV_col] at hcol_eq
    rcases hfull_class r hr.1 1 (by omega) with ⟨_, h1 | h1⟩ | ⟨hge, _⟩ | ⟨hge, _⟩
    · omega
    · omega
    · dsimp only at hcol_eq; omega
    · dsimp only at hcol_eq; omega
  -- Pigeonhole: `∑ r ∈ Chords, ∑ q ∈ B r, ((F q).card - 1) ≤ N / 2`, and `Chords.card = N / 2`!
  have hChords_card : Chords.card = N / 2 := by
    have hpart : (Finset.range N).card = Chords.card +
        ((Finset.range N).filter fun r => ¬r < chordPartner k r).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hbij : Chords.card =
        ((Finset.range N).filter fun r => ¬r < chordPartner k r).card := by
      refine Finset.card_bij (fun r _ => chordPartner k r) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr ⊢
        refine ⟨chordPartner_lt hk hr.1, ?_⟩
        rw [chordPartner_invol hk hr.1]; omega
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
        have := congrArg (chordPartner k) heq
        rwa [chordPartner_invol hk hr₁.1, chordPartner_invol hk hr₂.1] at this
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        have hne := (chordPartner_ne hk hr.1).1
        refine ⟨chordPartner k r, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (chordPartner_lt hk hr.1), ?_⟩, chordPartner_invol hk hr.1⟩
        rw [chordPartner_invol hk hr.1]; omega
    rw [Finset.card_range] at hpart; omega
  have hB_exact_one : ∀ r ∈ Chords, ∑ q ∈ B r, ((F q).card - 1) = 1 := by
    have hle_tot : ∑ r ∈ Chords, ∑ q ∈ B r, ((F q).card - 1) ≤ N / 2 := by
      rw [← Finset.sum_biUnion hB_disj, ← hsum_excess]
      refine Finset.sum_le_sum_of_subset fun q hq => ?_
      rw [Finset.mem_biUnion] at hq
      rcases hq with ⟨r, hr, hqB⟩
      exact hB_sub r hr hqB
    intro r hr
    by_contra hne
    have hge2 : 2 ≤ ∑ q ∈ B r, ((F q).card - 1) := by have := hB_ge1 r hr; omega
    have hrest : Chords.card - 1 ≤ ∑ r' ∈ Chords.erase r, ∑ q ∈ B r', ((F q).card - 1) := by
      calc Chords.card - 1 = (Chords.erase r).card := (Finset.card_erase_of_mem hr).symm
        _ = ∑ _r' ∈ Chords.erase r, 1 := by simp
        _ ≤ ∑ r' ∈ Chords.erase r, ∑ q ∈ B r', ((F q).card - 1) :=
            Finset.sum_le_sum fun r' hr' => hB_ge1 r' (Finset.mem_of_mem_erase hr')
    have hadd := Finset.add_sum_erase Chords (fun r' => ∑ q ∈ B r', ((F q).card - 1)) hr
    omega
  have hout_B_one : ∀ q ∈ QVerts, (∀ r ∈ Chords, q ∉ B r) → (F q).card = 1 := by
    intro q hq hnotB
    have hbi_sum : ∑ x ∈ Chords.biUnion B, ((F x).card - 1) = N / 2 := by
      rw [Finset.sum_biUnion hB_disj, Finset.sum_congr rfl hB_exact_one,
        Finset.sum_const, smul_eq_mul, mul_one, hChords_card]
    have hq_not_bi : q ∉ Chords.biUnion B := by
      rw [Finset.mem_biUnion]; push Not; exact hnotB
    have hsub : insert q (Chords.biUnion B) ⊆ QVerts := by
      intro z hz; rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact hq
      · rw [Finset.mem_biUnion] at hz
        rcases hz with ⟨r, hr, hzr⟩; exact hB_sub r hr hzr
    have hle := Finset.sum_le_sum_of_subset (f := fun x => (F x).card - 1) hsub
    rw [Finset.sum_insert hq_not_bi, hbi_sum, hsum_excess] at hle
    have hpos := hF_pos q (List.mem_toFinset.mp hq)
    omega
  -- For EVERY chord `r ∈ Chords`, the UNIQUE vertex in `B r` with `|F q| = 2` is
  -- `fullChordVert r d` (`= caseHMidVert k L d r`)!
  have hB_split_mid : ∀ r ∈ Chords, ∀ s (hs : s ≤ 2 * d),
      (F (fullChordVert r s)).card = if s = d then 2 else 1 := by
    intro r hr
    have hr_f := Finset.mem_filter.mp hr
    have hr_lt : r < N := Finset.mem_range.mp hr_f.1
    have hcp := chordPartner_lt hk hr_lt
    have hsum1 := hB_exact_one r hr
    -- Map `B r` back to `Finset.range (2 * d + 1)` via `hfull_inj`.
    have hsum_range : ∑ s ∈ Finset.range (2 * d + 1), ((F (fullChordVert r s)).card - 1) = 1 := by
      rw [← Finset.sum_image (s := Finset.range (2 * d + 1)) (g := fullChordVert r)
        (f := fun q => (F q).card - 1)]
      · exact hsum1
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
        exact hfull_inj r hr_lt s₁ s₂ (by omega) (by omega) heq
    -- Obtain the unique `s₀ ≤ 2 * d` with `(F (fullChordVert r s₀)).card = 2`.
    have hex_s0 : ∃ s₀ ≤ 2 * d, (F (fullChordVert r s₀)).card = 2 ∧
        ∀ s ≤ 2 * d, s ≠ s₀ → (F (fullChordVert r s)).card = 1 := by
      have hex : ∃ s₀ ∈ Finset.range (2 * d + 1), 1 ≤ (F (fullChordVert r s₀)).card - 1 := by
        by_contra hnone
        push Not at hnone
        have hz : ∑ s ∈ Finset.range (2 * d + 1), ((F (fullChordVert r s)).card - 1) = 0 :=
          Finset.sum_eq_zero fun s hs => by have := hnone s hs; omega
        omega
      rcases hex with ⟨s₀, hs₀, hge1⟩
      rw [Finset.mem_range] at hs₀
      have hadd := Finset.add_sum_erase (Finset.range (2 * d + 1))
        (fun s => (F (fullChordVert r s)).card - 1) (Finset.mem_range.mpr hs₀)
      rw [hsum_range] at hadd
      have hs0_eq : (F (fullChordVert r s₀)).card - 1 = 1 := by omega
      have hrest0 : ∑ s ∈ (Finset.range (2 * d + 1)).erase s₀,
          ((F (fullChordVert r s)).card - 1) = 0 := by omega
      have hpos0 := hF_pos _ (hfull_mem_Q r hr_lt s₀ (by omega))
      refine ⟨s₀, by omega, by omega, fun s hs hne => ?_⟩
      have hmem : s ∈ (Finset.range (2 * d + 1)).erase s₀ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩
      have hle0 := Finset.single_le_sum (f := fun x => (F (fullChordVert r x)).card - 1)
        (fun _ _ => Nat.zero_le _) hmem
      have hpos := hF_pos _ (hfull_mem_Q r hr_lt s hs)
      omega
    rcases hex_s0 with ⟨s₀, hs₀_le, hs₀_card, hother_card⟩
    have huniq_of_card1 : ∀ q, (F q).card = 1 →
        ∀ u₁ u₂ : EvenV, colE u₁ = q → colE u₂ = q → u₁ = u₂ := by
      intro q hq1 u₁ u₂ h1 h2
      rcases Finset.card_eq_one.mp hq1 with ⟨v₀, hv₀⟩
      have hm1 : u₁ ∈ ({v₀} : Finset EvenV) :=
        hv₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      have hm2 : u₂ ∈ ({v₀} : Finset EvenV) :=
        hv₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      simp only [Finset.mem_singleton] at hm1 hm2
      exact hm1.trans hm2.symm
    -- Prove `s₀ = d` using `caseH_no_long_offSpine_colorPath`!
    have hs₀_le_d : s₀ ≤ d := by
      by_contra hgt
      let pA : Fin (L + 1) := ⟨caseHJPos juncs r,
        Nat.lt_succ_of_le (caseHJPos_le_coreLen hw.hjunc hr_lt)⟩
      refine caseH_no_long_offSpine_colorPath hSev hunique_Sev_edge hspineV_col
        hmem_Peven_iff hdepth_le_d (by omega : d < s₀) (fullChordVert r) pA ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp only [pA, fullChordVert, chordVert]; simp
      · rcases hfull_class r hr_lt 1 (by omega) with ⟨_, h1 | h1⟩ | ⟨hge, _⟩ | ⟨hge, _⟩
        · omega
        · omega
        · omega
        · omega
      · exact fun t ht => hfull_mem_Q r hr_lt t (by omega)
      · exact fun t ht => hfull_adj r hr_lt t (by omega)
      · exact fun t₁ ht₁ t₂ ht₂ heq => hfull_inj r hr_lt t₁ t₂ (by omega) (by omega) heq
      · exact fun t ht => huniq_of_card1 _ (hother_card t (by omega) (by omega))
    have hd_le_s₀ : d ≤ s₀ := by
      by_contra hlt
      let pB : Fin (L + 1) := ⟨caseHJPos juncs (chordPartner k r),
        Nat.lt_succ_of_le (caseHJPos_le_coreLen hw.hjunc hcp)⟩
      refine caseH_no_long_offSpine_colorPath hSev hunique_Sev_edge hspineV_col
        hmem_Peven_iff hdepth_le_d (by omega : d < 2 * d - s₀)
        (fun t => fullChordVert r (2 * d - t)) pB ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp only [pB, fullChordVert, chordVert]; simp [show ¬(2 * d ≤ d) by omega]
      · rcases hfull_class r hr_lt (2 * d - 1) (by omega) with ⟨_, h1 | h1⟩ | ⟨hge, _⟩ | ⟨hge, _⟩
        · omega
        · omega
        · omega
        · omega
      · exact fun t ht => hfull_mem_Q r hr_lt (2 * d - t) (by omega)
      · intro t ht
        have hadj := (hfull_adj r hr_lt (2 * d - (t + 1)) (by omega)).symm
        rwa [show 2 * d - (t + 1) + 1 = 2 * d - t by omega] at hadj
      · intro t₁ ht₁ t₂ ht₂ heq
        have := hfull_inj r hr_lt (2 * d - t₁) (2 * d - t₂) (by omega) (by omega) heq
        omega
      · exact fun t ht => huniq_of_card1 _ (hother_card (2 * d - t) (by omega) (by omega))
    have hs₀_eq : s₀ = d := by omega
    subst hs₀_eq
    intro s hs
    split_ifs with hsd
    · subst hsd; exact hs₀_card
    · exact hother_card s hs hsd
  -- Combine into the clean fibre cardinality characterization for EVERY `q ∈ Q.vertices`!
  intro q hq
  by_cases hmid : ∃ r < N, q = caseHMidVert k L d r
  · simp only [hmid, ↓reduceIte]
    rcases hmid with ⟨r, hr, rfl⟩
    rcases lt_or_gt_of_ne (chordPartner_ne hk hr).1.symm with hlt | hgt
    · have h1 := hB_split_mid r
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hlt⟩) d (by omega)
      dsimp only [fullChordVert, chordVert] at h1
      simpa [show d ≠ 0 by omega] using h1
    · have hcp := chordPartner_lt hk hr
      have hmem : chordPartner k r ∈ Chords := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hcp, by rw [chordPartner_invol hk hr]; exact hgt⟩
      have h1 := hB_split_mid (chordPartner k r) hmem d (by omega)
      dsimp only [fullChordVert, chordVert] at h1
      rw [caseHMidVert_symm hk hr] at h1
      simpa [show d ≠ 0 by omega] using h1
  · simp only [hmid, ↓reduceIte]
    by_cases hinB : ∃ r ∈ Chords, q ∈ B r
    · rcases hinB with ⟨r, hr, hqB⟩
      rw [Finset.mem_image] at hqB
      rcases hqB with ⟨s, hs, rfl⟩
      rw [Finset.mem_range] at hs
      have hsd : s ≠ d := by
        intro h; apply hmid
        refine ⟨r, Finset.mem_range.mp (Finset.mem_filter.mp hr).1, ?_⟩
        rw [h]; dsimp only [fullChordVert, chordVert]; simp [show d ≠ 0 by omega]
      simpa [hsd] using hB_split_mid r hr s (by omega)
    · push Not at hinB
      exact hout_B_one q (List.mem_toFinset.mpr hq) hinB

/-- **Phase 3b + Rigidity (`caseH_rainbow_rigid`)**: Every rainbow `T`-copy `S` in
`quotientHost ((T, caseHCoreMap ...), x)` induces `coreFracture hspec` AND preserves all
cross-edge targets. -/
theorem caseH_rainbow_rigid {T : Graph} (hT : T.induced.IsTree)
    {k d : ℕ} {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays)
    (hspec : QuotientCoreSpec T (caseHQ k d juncs) (caseHCoreMap k d path juncs rays))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = caseHQ k d juncs)
    {S : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.IsRainbow S) :
    rainbow_inducedFracture hspec hIso hRain = coreFracture hspec ∧
      ∀ z y y' (hz : z ∈ T.vertices) (hzn : z ∉ coreVerts (caseHCoreMap k d path juncs rays))
        (hy : y ∈ coreVerts (caseHCoreMap k d path juncs rays))
        (hy' : y' ∈ coreVerts (caseHCoreMap k d path juncs rays))
        (hzy : T.toSimpleGraph.Adj z y) (hyy' : T.toSimpleGraph.Adj y y'),
        rainbow_crossTarget hspec hIso hRain hz hzn hy hzy =
          rainbow_coreEndpt hspec hIso hRain hy hy' hyy' := by
  classical
  set N := 2 * k * (2 * k) with hN
  set L := caseHCoreLen k juncs with hL
  set i0 := juncs.getD 0 0 with hi0
  let coreMap := caseHCoreMap k d path juncs rays
  let C := coreVerts coreMap
  let Q := caseHQ k d juncs
  have hk := hw.hk
  have hd := hw.hd
  have hj_lt : ∀ r, r < N → juncs.getD r 0 < path.length := fun r hr => by
    have h1 := hw.hbounds.2
    by_cases hlast : r = N - 1
    · rw [hlast, hN]; omega
    · have hlt : r < N - 1 := by omega
      have hst := caseHJPos_strictMono hw.hjunc hlt (by omega : N - 1 < 2 * k * (2 * k))
      dsimp only [caseHJPos_def] at hst
      rw [hN] at hst; omega
  have hcross_spine := (caseHWitness_out_props hT hw).2.2.2.2
  let EvenV := {u : S.verts // u.1.1 % 2 = 0}
  let S_even : SimpleGraph EvenV := S.coe.induce {u : S.verts | u.1.1 % 2 = 0}
  let colE : EvenV → ℕ := fun u => lookupCol x.host x.colList (u.1.1.1 / 2)
  let F : ℕ → Finset EvenV := fun q => Finset.univ.filter fun u : EvenV => colE u = q
  obtain ⟨_, _, _, _, _, _, hdeg_sum, hdeg_pos, _, _, _, _⟩ :=
    caseH_rainbow_spine_path hT hw hspec hx hpat hIso hRain
  have hEven_eq_of_div : ∀ u₁ u₂ : EvenV, u₁.1.1.1 / 2 = u₂.1.1.1 / 2 → u₁ = u₂ := fun u₁ u₂ h =>
    Subtype.ext (Subtype.ext (Subtype.ext (by have := u₁.2; have := u₂.2; omega)))
  have hQ_deg_mid := (caseHQ_degree_bounds hw.hjunc).2.2.2.2
  have hF_le2_of_deg2 : ∀ {q : ℕ} (hq : q ∈ Q.vertices), Q.induced.degree ⟨q, hq⟩ ≤ 2 →
      (F q).card ≤ 2 ∧
      ∀ u₁ u₂, u₁ ∈ F q → u₂ ∈ F q → u₁ ≠ u₂ → S_even.degree u₁ = 1 ∧ S_even.degree u₂ = 1 := by
    intro q hq hdeg2
    have hsum : ∑ u ∈ F q, S_even.degree u = Q.induced.degree ⟨q, hq⟩ := hdeg_sum q hq
    have hcard_le : (F q).card ≤ ∑ u ∈ F q, S_even.degree u := by
      calc (F q).card = ∑ _u ∈ F q, 1 := by simp
        _ ≤ ∑ u ∈ F q, S_even.degree u := Finset.sum_le_sum fun u _ => hdeg_pos u
    refine ⟨by omega, fun u₁ u₂ hu₁ hu₂ hne => ?_⟩
    have hsub : ({u₁, u₂} : Finset EvenV) ⊆ F q := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun u => S_even.degree u) hsub
    rw [Finset.sum_pair hne] at hle
    have hd1 : 1 ≤ S_even.degree u₁ := hdeg_pos u₁
    have hd2 : 1 ≤ S_even.degree u₂ := hdeg_pos u₂
    exact ⟨by omega, by omega⟩
  have hF_card_all : ∀ q ∈ Q.vertices,
      (F q).card = if (∃ r < N, q = caseHMidVert k L d r) then 2 else 1 :=
    caseH_rainbow_fibre_cards hT hw hspec hx hpat hIso hRain
  -- STEP 4: Deduce BOTH `rainbow_inducedFracture = coreFracture` AND cross-target equality!
  -- First note: for any `u ∈ C`, `u` is uniquely determined by `coreVal coreMap u` EXCEPT at
  -- midpoints, where `u = rays[r][d]` has a UNIQUE neighbour in `C`.
  have hmem_C : ∀ x, x ∈ C ↔
      (∃ p ≤ L, x = path.getD (i0 + p) 0) ∨
      (∃ r < N, ∃ s < d, x = (rays.getD r []).getD (s + 1) 0) := by
    intro x
    dsimp only [C, coreMap, coreVerts_def, caseHCoreMap_def]
    simp only [List.map_append, List.mem_append, List.map_map, List.mem_map, List.mem_range,
      List.mem_flatMap, Function.comp_def]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨⟨a, b⟩, ⟨r, hr, s, hs, heq⟩, rfl⟩)
      · left; exact ⟨p, by omega, rfl⟩
      · right; exact ⟨r, hr, s, hs, (Prod.mk.inj heq).1.symm⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨r, hr, s, hs, rfl⟩)
      · left; exact ⟨p, by omega, rfl⟩
      · right
        exact ⟨((rays.getD r []).getD (s + 1) 0, _), ⟨r, hr, s, hs, rfl⟩, rfl⟩
  have hcoreVal_spine : ∀ p (hp : p ≤ L),
      coreVal coreMap (path.getD (i0 + p) 0) = p := fun p hp =>
    coreVal_eq_of_mem hspec.nodup_fst (by
      dsimp only [coreMap, caseHCoreMap_def]
      rw [List.mem_append]; left; rw [List.mem_map]
      exact ⟨p, List.mem_range.mpr (by omega), rfl⟩)
  have hcoreVal_ray : ∀ r (hr : r < N) s (hs : s < d),
      coreVal coreMap ((rays.getD r []).getD (s + 1) 0) =
        if s + 1 < d then caseHRayVert L d r (s + 1) else caseHMidVert k L d r := fun r hr s hs =>
    coreVal_eq_of_mem hspec.nodup_fst (by
      dsimp only [coreMap, caseHCoreMap_def]
      rw [List.mem_append]; right; rw [List.mem_flatMap]
      refine ⟨r, List.mem_range.mpr hr, ?_⟩
      rw [List.mem_map]
      exact ⟨s, List.mem_range.mpr hs, rfl⟩)
  have hcoreVal_inj_nonMid : ∀ {u₁ u₂ : ℕ}, u₁ ∈ C → u₂ ∈ C →
      coreVal coreMap u₁ = coreVal coreMap u₂ →
      (¬∃ r < N, coreVal coreMap u₁ = caseHMidVert k L d r) → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ hcol hnm
    rcases (hmem_C u₁).mp hu₁ with ⟨p₁, hp₁, rfl⟩ | ⟨r₁, hr₁, s₁, hs₁, rfl⟩ <;>
      rcases (hmem_C u₂).mp hu₂ with ⟨p₂, hp₂, rfl⟩ | ⟨r₂, hr₂, s₂, hs₂, rfl⟩
    · rw [hcoreVal_spine p₁ hp₁, hcoreVal_spine p₂ hp₂] at hcol; rw [hcol]
    · rw [hcoreVal_spine p₁ hp₁, hcoreVal_ray r₂ hr₂ s₂ hs₂] at hcol
      split_ifs at hcol with hs2d
      · have := (caseHRayVert_bounds (L := L) hr₂ (by omega : 1 ≤ s₂ + 1) hs2d).1; omega
      · have := caseHMidVert_ge k L d r₂; omega
    · rw [hcoreVal_ray r₁ hr₁ s₁ hs₁, hcoreVal_spine p₂ hp₂] at hcol
      split_ifs at hcol with hs1d
      · have := (caseHRayVert_bounds (L := L) hr₁ (by omega : 1 ≤ s₁ + 1) hs1d).1; omega
      · have := caseHMidVert_ge k L d r₁; omega
    · rw [hcoreVal_ray r₁ hr₁ s₁ hs₁] at hcol hnm
      rw [hcoreVal_ray r₂ hr₂ s₂ hs₂] at hcol
      split_ifs at hcol hnm with hs1d hs2d
      · obtain ⟨rfl, hs⟩ := caseHRayVert_inj (by omega) hs1d (by omega) hs2d hcol
        have : s₁ = s₂ := by omega
        subst this; rfl
      · exfalso
        have := (caseHRayVert_bounds (L := L) hr₁ (by omega : 1 ≤ s₁ + 1) hs1d).2
        have := caseHMidVert_ge k L d r₂; omega
      · exact absurd ⟨r₁, hr₁, rfl⟩ hnm
      · exact absurd ⟨r₁, hr₁, rfl⟩ hnm
  -- Prove `rainbow_inducedFracture = coreFracture`.
  have hfrac : rainbow_inducedFracture hspec hIso hRain = coreFracture hspec := by
    rw [rainbow_inducedFracture_eq_coreFracture_iff]
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2 hcol
    have hq_mem : coreVal coreMap u₁ ∈ Q.vertices := hspec.val_mem_Q u₁ hu₁
    -- Helper: lift `rainbow_coreEndpt` to `EvenV`.
    let liftE : ∀ {a b : ℕ} (ha : a ∈ C) (hb : b ∈ C) (hab : T.toSimpleGraph.Adj a b), EvenV :=
      fun ha hb hab =>
        let sp := rainbow_coreEndpt_spec hspec hIso hRain ha hb hab
        ⟨⟨⟨2 * (rainbow_coreEndpt hspec hIso hRain ha hb hab).1, sp.2.2.choose⟩,
          S.edge_vert sp.2.2.choose_spec.choose_spec⟩, Nat.mul_mod_right 2 _⟩
    have hlift_col : ∀ {a b : ℕ} (ha : a ∈ C) (hb : b ∈ C) (hab : T.toSimpleGraph.Adj a b),
        colE (liftE ha hb hab) = coreVal coreMap a := fun ha hb hab => by
      dsimp only [colE, liftE]
      rw [Nat.mul_div_right _ (by omega)]
      exact (rainbow_coreEndpt_spec hspec hIso hRain ha hb hab).1
    have hlift_adj : ∀ {a b : ℕ} (ha : a ∈ C) (hb : b ∈ C) (hab : T.toSimpleGraph.Adj a b),
        S_even.Adj (liftE ha hb hab) (liftE hb ha hab.symm) := fun ha hb hab =>
      (rainbow_coreEndpt_spec hspec hIso hRain ha hb hab).2.2.choose_spec.choose_spec
    have hlift_eq_iff : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ C) (hb₁ : b₁ ∈ C)
        (ha₂ : a₂ ∈ C) (hb₂ : b₂ ∈ C) (h1' : T.toSimpleGraph.Adj a₁ b₁)
        (h2' : T.toSimpleGraph.Adj a₂ b₂),
        rainbow_coreEndpt hspec hIso hRain ha₁ hb₁ h1' =
          rainbow_coreEndpt hspec hIso hRain ha₂ hb₂ h2' ↔
        liftE ha₁ hb₁ h1' = liftE ha₂ hb₂ h2' := by
      intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h1' h2'
      constructor
      · intro h
        exact hEven_eq_of_div _ _ (by
          dsimp only [liftE]
          rw [Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega), h])
      · intro h
        have hv := congrArg (fun w : EvenV => w.1.1.1) h
        dsimp only [liftE] at hv
        exact Subtype.ext (by omega)
    rw [hlift_eq_iff hu₁ hv₁ hu₂ hv₂ h1 h2]
    by_cases hmid : ∃ r < N, coreVal coreMap u₁ = caseHMidVert k L d r
    · -- Midpoint colour `q`: `|F q| = 2` and `deg_Q(q) ≤ 2`, so EVERY vertex in `F q` has degree 1!
      rcases hmid with ⟨r, hr, hq_eq⟩
      have hcard2 : (F (coreVal coreMap u₁)).card = 2 := by
        rw [hF_card_all _ hq_mem]
        have hex : ∃ r' < N, coreVal coreMap u₁ = caseHMidVert k L d r' := ⟨r, hr, hq_eq⟩
        simp only [hex, ↓reduceIte]
      have hdeg_le2 : Q.induced.degree ⟨coreVal coreMap u₁, hq_mem⟩ ≤ 2 := by
        have h2 := hQ_deg_mid r hr
        have heqQ : (⟨caseHMidVert k L d r,
            (caseHQ_mem_vertices_iff hk).mpr (Or.inr (Or.inr ⟨r, hr, rfl⟩))⟩ :
            {v // v ∈ Q.vertices}) = ⟨coreVal coreMap u₁, hq_mem⟩ := Subtype.ext hq_eq.symm
        rw [← congrArg (fun v => Q.induced.degree v) heqQ]; exact h2
      have hall_deg1 : ∀ u ∈ F (coreVal coreMap u₁), S_even.degree u = 1 := by
        intro u hu
        rcases Finset.card_eq_two.mp hcard2 with ⟨x₁, x₂, hne, hFx⟩
        have h12 := (hF_le2_of_deg2 hq_mem hdeg_le2).2 x₁ x₂
          (by rw [hFx]; simp) (by rw [hFx]; simp) hne
        rw [hFx] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact h12.1
        · exact h12.2
      -- Each ray tip `rays[r'][d]` has degree 1 in `T` (so `u₁ = u₂ → v₁ = v₂`)!
      have hmid_deg1 : ∀ u ∈ C, coreVal coreMap u = caseHMidVert k L d r →
          ∀ w₁ w₂, w₁ ∈ T.vertices → w₂ ∈ T.vertices →
            T.toSimpleGraph.Adj u w₁ → T.toSimpleGraph.Adj u w₂ → w₁ = w₂ := by
        intro u hu hcu w₁ w₂ hw₁ hw₂ huw₁ huw₂
        rcases (hmem_C u).mp hu with ⟨p, hp, rfl⟩ | ⟨r', hr', s, hs, rfl⟩
        · rw [hcoreVal_spine p hp] at hcu; have := caseHMidVert_ge k L d r; omega
        · rw [hcoreVal_ray r' hr' s hs] at hcu
          split_ifs at hcu with hsd
          · have := (caseHRayVert_bounds (L := L) hr' (by omega : 1 ≤ s + 1) hsd).2
            have := caseHMidVert_ge k L d r; omega
          · have hse : s + 1 = d := by omega
            obtain ⟨hl, w₀, hwn, _, _, hrel⟩ := hw.hray_at r' hr'
            have hjlt := hj_lt r' hr'
            have hwsp := (mem_treeNbrs_iff T _ _).mp hwn
            rw [List.getD_eq_getElem _ _ (by omega)] at hrel hwsp
            have hrp := rayEndLen_eq_some_props hT (hw.hpath_mem _ (List.getElem_mem _)) hwsp.1 hrel
            set ray := rays.getD r' []
            have hlrev : ray.reverse.headD w₀ = ray[d]'(by omega) := by
              cases hlr : ray.reverse with
              | nil => exact absurd (List.reverse_eq_nil_iff.mp hlr) (by intro h; simp [h] at hl)
              | cons b bs =>
                have hrev : ray = bs.reverse ++ [b] := by simpa using congrArg List.reverse hlr
                have hlen_r : ray.length = bs.reverse.length + 1 := by simp [hrev]
                have hde : d = bs.reverse.length := by omega
                simp [hrev, hde]
            have hdeg1 : (treeNbrs T (ray.getD (s + 1) 0)).length = 1 := by
              rw [List.getD_eq_getElem ray 0 (by omega),
                show ray[s + 1]'(by omega) = ray[d]'(by omega) by congr 1, ← hlrev]
              exact hrp.2.2.2.2.2.2.2.2
            have hm1 := (mem_treeNbrs_iff T _ _).mpr ⟨hw₁, huw₁⟩
            have hm2 := (mem_treeNbrs_iff T _ _).mpr ⟨hw₂, huw₂⟩
            rcases List.length_eq_one_iff.mp hdeg1 with ⟨a, ha⟩
            rw [ha] at hm1 hm2; simp only [List.mem_singleton] at hm1 hm2
            exact hm1.trans hm2.symm
      constructor
      · intro heq_e
        by_contra hne_u
        -- Since `u₁ ≠ u₂` and both map to `caseHMidVert`, their edges map to DISTINCT `Q`-edges
        -- (`coreVal v₁ ≠ coreVal v₂`), contradicting `S_even.degree (liftE hu₁ hv₁ h1) = 1`!
        have hne_vcol : coreVal coreMap v₁ ≠ coreVal coreMap v₂ := by
          intro hvc
          have hord := hspec.edge_inj u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2 (by rw [hcol, hvc])
          rcases ordPair_eq_iff.mp hord with ⟨h, _⟩ | ⟨_, h2'⟩
          · exact hne_u h
          · have hqne := Q.toSimpleGraph.ne_of_adj (hspec.edge_maps u₁ v₁ hu₁ hv₁ h1)
            exact hqne (by rw [hcol, ← h2'])
        have hne_nbr : liftE hv₁ hu₁ h1.symm ≠ liftE hv₂ hu₂ h2.symm := fun h => by
          have := congrArg colE h
          rw [hlift_col, hlift_col] at this
          exact hne_vcol this
        have hadj1 : S_even.Adj (liftE hu₁ hv₁ h1) (liftE hv₁ hu₁ h1.symm) := hlift_adj hu₁ hv₁ h1
        have hadj2 : S_even.Adj (liftE hu₁ hv₁ h1) (liftE hv₂ hu₂ h2.symm) := by
          rw [heq_e]; exact hlift_adj hu₂ hv₂ h2
        have hsub : ({liftE hv₁ hu₁ h1.symm, liftE hv₂ hu₂ h2.symm} : Finset EvenV) ⊆
            S_even.neighborFinset (liftE hu₁ hv₁ h1) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl <;> assumption
        have hge2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne_nbr, SimpleGraph.card_neighborFinset_eq_degree] at hge2
        have hd1 := hall_deg1 (liftE hu₁ hv₁ h1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_col hu₁ hv₁ h1⟩)
        omega
      · intro hu_eq
        subst hu_eq
        have hv_eq : v₁ = v₂ := hmid_deg1 u₁ hu₁ hq_eq v₁ v₂
          (hspec.core_sub_T v₁ hv₁) (hspec.core_sub_T v₂ hv₂) h1 h2
        subst hv_eq; rfl
    · -- Non-midpoint colour `q`: `|F q| = 1`, AND `u₁ = u₂` automatically!
      have hcard1 : (F (coreVal coreMap u₁)).card = 1 := by
        rw [hF_card_all _ hq_mem]; simp [hmid]
      have hu_eq : u₁ = u₂ := hcoreVal_inj_nonMid hu₁ hu₂ hcol hmid
      have he_eq : liftE hu₁ hv₁ h1 = liftE hu₂ hv₂ h2 := by
        rcases Finset.card_eq_one.mp hcard1 with ⟨v₀, hv₀⟩
        have hm1 : liftE hu₁ hv₁ h1 ∈ ({v₀} : Finset EvenV) :=
          hv₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_col hu₁ hv₁ h1⟩
        have hm2 : liftE hu₂ hv₂ h2 ∈ ({v₀} : Finset EvenV) :=
          hv₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlift_col hu₂ hv₂ h2).trans hcol.symm⟩
        simp only [Finset.mem_singleton] at hm1 hm2
        exact hm1.trans hm2.symm
      exact ⟨fun _ => hu_eq, fun _ => he_eq⟩
  -- Deduce cross-target equality via `hcross_spine` + `quotientRainbow_crossTarget_is_coreEndpt`!
  refine ⟨hfrac, ?_⟩
  intro z y y' hz hzn hy hy' hzy hyy'
  obtain ⟨y₁, y₂, hy₁, hy₂, h12, hcol_y, hct_eq⟩ :=
    quotientRainbow_crossTarget_is_coreEndpt hspec hIso hRain hfrac hz hzn hy hzy
  obtain ⟨p, hp, hyeq⟩ := hcross_spine z y hz hzn hy hzy
  have hcol_p : coreVal coreMap y = p := by rw [hyeq]; exact hcoreVal_spine p hp
  have hnm : ¬∃ r < N, coreVal coreMap y₁ = caseHMidVert k L d r := by
    rintro ⟨r, hr, heq⟩
    rw [hcol_y, hcol_p] at heq
    have := caseHMidVert_ge k L d r; omega
  have hy1_eq : y₁ = y := hcoreVal_inj_nonMid hy₁ hy hcol_y hnm
  rw [hct_eq]
  exact ((rainbow_inducedFracture_eq_coreFracture_iff hspec hIso hRain).mp hfrac
    hy₁ hy₂ hy hy' h12 hyy' hcol_y).mpr hy1_eq

/-- **Lemma `lem:unique_fracture_caseH`** (`arXiv:2301.01696`, Section 4.1, `main.tex:1165`):
Every rainbow `T`-copy `S` in `quotientHost ((T, caseHCoreMap ...), x)` induces the target
fracture `coreFracture hspec`. -/
theorem lem_unique_fracture_caseH {T : Graph} (hT : T.induced.IsTree)
    {k d : ℕ} {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays)
    (hspec : QuotientCoreSpec T (caseHQ k d juncs) (caseHCoreMap k d path juncs rays))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = caseHQ k d juncs)
    {S : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.IsRainbow S) :
    rainbow_inducedFracture hspec hIso hRain = coreFracture hspec :=
  (caseH_rainbow_rigid hT hw hspec hx hpat hIso hRain).1

/-- **Lemma `lem:success_Hgadgets`** (`arXiv:2301.01696`, Section 4.1, `main.tex:1252`):
Exact bijection (hence mod-2 parity equality) between rainbow `T`-copies in `quotientHost` and
colour-preserving embeddings `(Q_H ♯ τ, c_τ) → (G, c)`. -/
theorem lem_success_Hgadgets {T : Graph} (hT : T.induced.IsTree)
    {k d : ℕ} {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays)
    (hspec : QuotientCoreSpec T (caseHQ k d juncs) (caseHCoreMap k d path juncs rays))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = caseHQ k d juncs) :
    Nat.card {S : (quotientHost ((T, caseHCoreMap k d path juncs rays),
      x)).2.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g T.induced) ∧
        (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.IsRainbow S} =
      colEmbCount (canonicalCol (caseHQ k d juncs).induced (coreFracture hspec))
        (hpat ▸ x.toQColoured hx :
          QColouredGraph (caseHQ k d juncs).induced {v // v ∈ x.host.vertices}) :=
  quotientHost_rainbow_card_eq hspec hx hpat fun S =>
    caseH_rainbow_rigid hT hw hspec hx hpat S.2.1 S.2.2

end CaseHUniqueFracture

/-! ### 3. `⊕W[1]`-Hardness for Unbounded `hal`-Number (`lem:TreeHardnessCaseH`) -/

section CaseHHardness

/-- **Lemma `lem:TreeHardnessCaseH`** (`arXiv:2301.01696`, Section 4.1, `main.tex:1265`):
For every recursively enumerable class `𝒯` of trees of unbounded `hal`-number, `ParitySub 𝒯` is
`⊕W[1]`-hard (unconditionally under standard Lean axioms). -/
theorem lem_TreeHardnessCaseH {𝒯 : Set Graph}
    (hRE : IsRecursivelyEnumerable 𝒯)
    (hTree : ∀ T ∈ 𝒯, T.induced.IsTree)
    (hUnb : UnboundedHalNumber 𝒯) :
    ParityW1Hard (encSubInstanceOn 𝒯) (paramSub 𝒯) (ParitySub 𝒯) := by
  classical
  by_cases h2p : HasBoundedTwoPaths 𝒯
  · -- Bounded `2`-path lengths: combine `cor_strongHgadget` + `findCaseH`!
    rcases h2p with ⟨d₂, hd₂1, hd₂⟩
    rcases hUnb with ⟨d₁, hd₁1, hhal⟩
    let d := max d₁ d₂
    have hd1 : 1 ≤ d := le_trans hd₁1 (le_max_left _ _)
    refine parityW1Hard_paritySub_of_computableQuotientCheck hRE none computable_findCaseH
      (fun k hk => ?_) (fun k _ T hT c coreMap hfind => ?_)
    · obtain ⟨T, hT, L, hL, x, hx⟩ :=
        hhal (halLenBound d (2 * k * (2 * k) + 2) d) (by
          have hpos : ∀ r, 1 ≤ halLenBound d (2 * k * (2 * k) + 2) r := fun r => by
            cases r <;> simp only [halLenBound_zero, halLenBound_succ] <;> nlinarith
          exact hpos d)
      have hx_d : IsHalGadget T.induced d L x := by
        refine ⟨hx.1, hx.2.1, fun i hi0 hiL => ?_⟩
        rcases hx.2.2 i hi0 hiL with h2 | ⟨hsrc, hray⟩
        · exact Or.inl h2
        · refine Or.inr ⟨hsrc, fun w hadj h1 h2 => ?_⟩
          obtain ⟨a, ha, hr⟩ := hray w hadj h1 h2
          exact ⟨a, le_trans ha (le_max_left _ _), hr⟩
      have h2p_T : ∀ {u v : {w // w ∈ T.vertices}} (a : ℕ) (p : T.induced.Walk u v),
          IsTwoPath T.induced a p → a ≤ d := fun a p hp =>
        le_trans (hd₂ T hT a p hp) (le_max_right _ _)
      obtain ⟨d', L', _, _, y, idx, hclosed⟩ :=
        cor_strongHgadget (hTree T hT) hd1 (by nlinarith : 1 ≤ 2 * k * (2 * k)) h2p_T hL x hx_d
      obtain ⟨out, hout⟩ := findCaseH_complete (hTree T hT) hk y idx hclosed
      exact ⟨T, hT, by simp [hout]⟩
    · obtain ⟨d', path, juncs, rays, hw, rfl, rfl⟩ := findCaseH_sound (hTree T hT) hfind
      obtain ⟨hspec, hblk⟩ := caseHCoreSpec_and_blocks (hTree T hT) hw
      refine ⟨caseHQCert_valid hw.hjunc, rfl, caseHQ_noIsolated hw.hjunc, hspec, hblk, ?_⟩
      intro x hx hpat
      simp only [applyPadMode_def]
      rw [lem_success_Hgadgets (hTree T hT) hw hspec hx hpat]
      rfl
  · -- Unbounded `2`-path lengths: directly invoke `lem_TreeHardnessCaseH_unboundedTwoPaths`!
    exact lem_TreeHardnessCaseH_unboundedTwoPaths hRE hTree h2p

end CaseHHardness

end Papers.arxiv_2301_01696
