module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2306_13785.BalanceFlatten
public import Papers.arxiv_2306_13785.BatchedContains
public import Papers.arxiv_2306_13785.BatchedInsert
public import Papers.arxiv_2306_13785.IST
public import Papers.arxiv_2306_13785.InterpolationIndex
public import Papers.arxiv_2306_13785.MergeRank
public import Papers.arxiv_2306_13785.Primitives
public import Papers.arxiv_2306_13785.Rebuilding
public import Papers.arxiv_2306_13785.UpdateHelpers
public import Papers.arxiv_2306_13785.WorkSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel-Batched `Remove`, Rebuilding, and `ParallelBatchedSet` Instance (Sections 6–7)

This module formalizes `RemoveBatched` (Section 6, `main.tex:614-642`) and amortized subtree
rebuilding (Section 7.1, `main.tex:684-703`) for Kokorin, Aksenov, and Martsenyuk,
*Parallel-batched Interpolation Search Tree* (`arXiv:2306.13785`), and assembles the full
`ParallelBatchedSet K (IST K)` implementation (Definition 2, `main.tex:159-161`):

- `removePresentTimed`: recursive parallel logical removal of strictly sorted keys present in
  `t.liveKeys`, clearing `Exists` flags in leaves or `Rep` arrays and triggering
  `rebuildWithRemoveTimed` whenever `q * (t.modCnt + |keys|) > p * t.initSize`.
- `removeBatchedTimed`: top-level `RemoveBatched` filtering absent keys via `containsBatchedTimed`
  and `filterTimed`, then calling `removePresentTimed`.
- Full verification under standard Lean axioms:
  - exact set semantics `liveSet = t.liveSet \ keys.toFinset`,
  - preservation of `IsMaintained H p q` (`3 ≤ H`, `0 < p < q`),
  - amortized sequential-matching work bound using potential `Φ(t) = 160 * (q + p) * t.potential`,
  - polylogarithmic span `O((t.height + 1) * log^2(t.physSize + |keys| + 2))`.
- `istParallelBatchedSet`: `ParallelBatchedSet K (IST K)` instance for maintained ISTs.
-/

namespace Papers.arxiv_2306_13785

public section

/-! ### Parallel-Batched Removal of Present Keys (Sections 6, 7.1) -/

/-- Recursive parallel removal of a strictly sorted batch `keys ⊆ t.liveKeys`
(`main.tex:614-642, 684-703`).
Triggers `rebuildWithRemoveTimed` whenever `q * (t.modCnt + keys.length) > p * t.initSize`;
otherwise logically deletes matching keys by setting `Exists := false` and recurses in parallel on
non-empty child runs. -/
def removePresentTimed {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (t : IST K) (keys : List K) : Timed (IST K) :=
  if keys.isEmpty then
    Timed.pure t
  else if p * t.initSize < q * (t.modCnt + keys.length) then
    rebuildWithRemoveTimed H t keys
  else
    match t with
    | .leaf entries s i m =>
      let ranksT := prank keys (entries.map Prod.fst)
      let buildLeafT := Timed.pforMap (entries.zip ranksT.val) fun (e, r) ↦
        Timed.pure (e.1, e.2 && !(if h : 0 < r ∧ r ≤ keys.length then
          decide (keys[r - 1]'(by omega) = e.1) else false))
      ⟨.leaf buildLeafT.val (s - keys.length) i (m + keys.length),
        .seq ranksT.dag buildLeafT.dag⟩
    | .node first rest s i m =>
      let rep := rest.map Prod.fst
      let ranksT := batchLocateTimed approxPos rep keys
      let tagged := keys.zip ranksT.val
      let hitsT := filterTimed tagged (updRepHit rest)
      let missT := filterTimed tagged (fun xr ↦ !updRepHit rest xr)
      let runsT := splitRunsTimed (missT.val.map fun xr ↦ (xr.2, xr.1))
      let recList : List (ℕ × Timed (IST K)) :=
        runsT.val.map fun rs ↦
          (rs.1, removePresentTimed H p q approxPos (childAt first rest rs.1) rs.2)
      let parDag := ForkJoin.pforList (recList.map fun p ↦ p.2.dag)
      let writeHitsDag := ForkJoin.pfor (fun (_ : Fin hitsT.val.length) ↦ .atomic)
      let writeChildrenDag := ForkJoin.pfor (fun (_ : Fin runsT.val.length) ↦ .atomic)
      let updates := recList.map fun p ↦ (p.1, p.2.val)
      let first' := lookupChild updates 0 first
      let rest' := updateRest rest (hitsT.val.map Prod.snd) false updates
      ⟨.node first' rest' (s - keys.length) i (m + keys.length),
        .seq ranksT.dag (.seq hitsT.dag (.seq missT.dag (.seq runsT.dag
          (.seq parDag (.seq writeHitsDag writeChildrenDag)))))⟩
termination_by t.height
decreasing_by
  exact IST.height_child_lt (childAt_mem_children first rest _ _ _ rs.1)

private theorem removePresentTimed_nil {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (t : IST K) :
    removePresentTimed H p q approxPos t [] = Timed.pure t := by
  unfold removePresentTimed; rfl

private theorem removePresentTimed_cons_rebuild {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (t : IST K) (khd : K) (ktl : List K)
    (hreb : p * t.initSize < q * (t.modCnt + (khd :: ktl).length)) :
    removePresentTimed H p q approxPos t (khd :: ktl) =
      rebuildWithRemoveTimed H t (khd :: ktl) := by
  conv_lhs => unfold removePresentTimed
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hreb]

private theorem removePresentTimed_cons_leaf {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (entries : List (K × Bool)) (s i m : ℕ)
    (khd : K) (ktl : List K)
    (hno : ¬ (p * i < q * (m + (khd :: ktl).length))) :
    removePresentTimed H p q approxPos (.leaf entries s i m) (khd :: ktl) =
      let ks := khd :: ktl
      let ranksT := prank ks (entries.map Prod.fst)
      let buildLeafT := Timed.pforMap (entries.zip ranksT.val) fun (e, r) ↦
        Timed.pure (e.1, e.2 && !(if h : 0 < r ∧ r ≤ ks.length then
          decide (ks[r - 1]'(by omega) = e.1) else false))
      ⟨.leaf buildLeafT.val (s - ks.length) i (m + ks.length),
        .seq ranksT.dag buildLeafT.dag⟩ := by
  conv_lhs => unfold removePresentTimed
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, IST.initSize_leaf,
    IST.modCnt_leaf, hno]

private theorem removePresentTimed_cons_node {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (first : IST K) (rest : List (K × Bool × IST K)) (s i m : ℕ)
    (khd : K) (ktl : List K)
    (hno : ¬ (p * i < q * (m + (khd :: ktl).length))) :
    removePresentTimed H p q approxPos (.node first rest s i m) (khd :: ktl) =
      let ks := khd :: ktl
      let rep := rest.map Prod.fst
      let ranksT := batchLocateTimed approxPos rep ks
      let tagged := ks.zip ranksT.val
      let hitsT := filterTimed tagged (updRepHit rest)
      let missT := filterTimed tagged (fun xr ↦ !updRepHit rest xr)
      let runsT := splitRunsTimed (missT.val.map fun xr ↦ (xr.2, xr.1))
      let recList : List (ℕ × Timed (IST K)) :=
        runsT.val.map fun rs ↦
          (rs.1, removePresentTimed H p q approxPos (childAt first rest rs.1) rs.2)
      let parDag := ForkJoin.pforList (recList.map fun p ↦ p.2.dag)
      let writeHitsDag := ForkJoin.pfor (fun (_ : Fin hitsT.val.length) ↦ .atomic)
      let writeChildrenDag := ForkJoin.pfor (fun (_ : Fin runsT.val.length) ↦ .atomic)
      let updates := recList.map fun p ↦ (p.1, p.2.val)
      let first' := lookupChild updates 0 first
      let rest' := updateRest rest (hitsT.val.map Prod.snd) false updates
      ⟨.node first' rest' (s - ks.length) i (m + ks.length),
        .seq ranksT.dag (.seq hitsT.dag (.seq missT.dag (.seq runsT.dag
          (.seq parDag (.seq writeHitsDag writeChildrenDag)))))⟩ := by
  conv_lhs => unfold removePresentTimed
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    IST.initSize_node, IST.modCnt_node, hno]

private theorem rebuildWithRemove_branch {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) {t : IST K} (hm : IsMaintained H p q t)
    {ks : List K} (hkeys : ks.Pairwise (· < ·)) :
    let t' := (rebuildWithRemoveTimed H t ks).val
    IsMaintained H p q t' ∧
      (∀ x, x ∈ t'.liveKeys ↔ x ∈ t.liveKeys ∧ x ∉ ks) ∧
      (∀ x, x ∈ t'.physKeys → x ∈ t.physKeys) ∧
      t'.physSize ≤ t.physSize ∧
      t'.initSize + t'.modCnt ≤ t.initSize + t.modCnt + ks.length := by
  have hr := rebuildWithRemoveTimed_spec hH hm.valid hkeys
  set t' := (rebuildWithRemoveTimed H t ks).val
  have hm' : IsMaintained H p q t' := hr.2.2.1.isMaintained hH
  have hall : t'.AllLive := hr.2.2.1.allLive
  have hphys_eq : t'.physKeys = t'.liveKeys := (IST.liveKeys_eq_physKeys_of_allLive hall).symm
  have hphys_sub : ∀ x, x ∈ t'.physKeys → x ∈ t.physKeys := by
    intro x hx
    rw [hphys_eq, hr.1] at hx
    exact t.liveKeys_sublist_physKeys.subset hx.1
  have hlive_sz : t'.liveSize ≤ t.liveSize := by
    have hcard : t'.liveSet.card = t'.liveSize := by
      simp only [IST.liveSet_eq_toFinset, IST.liveSize_eq_length_liveKeys]
      exact List.toFinset_card_of_nodup (nodup_of_pairwise_lt hm'.valid.pairwise_liveKeys)
    rw [← hcard, hr.2.1]
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) (List.toFinset_card_le _)
  have hphys_le : t'.physSize ≤ t.physSize := by
    have h1 : t'.physSize = t'.liveSize := by simp [IST.physSize_eq_length_physKeys,
      IST.liveSize_eq_length_liveKeys, hphys_eq]
    have h2 := t.liveSize_le_physSize
    omega
  have him_le : t'.initSize + t'.modCnt ≤ t.initSize + t.modCnt + ks.length := by
    have hi_eq := hr.2.2.1.initSize_eq
    have hm_eq := hr.2.2.1.modCnt_eq_zero
    have h1 := hm.physSize_le_init_add_mod
    have h2 := t.liveSize_le_physSize
    omega
  exact ⟨hm', hr.1, hphys_sub, hphys_le, him_le⟩

/-- Combined correctness, maintained-balance preservation, physical-key inclusion, and size
invariants for `removePresentTimed`. -/
theorem removePresentTimed_spec {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (approxPos : List K → K → ℕ)
    {t : IST K} (hm : IsMaintained H p q t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·))
    (hsub_live : ∀ x ∈ keys, x ∈ t.liveKeys) :
    let t' := (removePresentTimed H p q approxPos t keys).val
    IsMaintained H p q t' ∧
      (∀ x, x ∈ t'.liveKeys ↔ x ∈ t.liveKeys ∧ x ∉ keys) ∧
      (∀ x, x ∈ t'.physKeys → x ∈ t.physKeys) ∧
      t'.physSize ≤ t.physSize ∧
      t'.initSize + t'.modCnt ≤ t.initSize + t.modCnt + keys.length := by
  induction t using IST.induction generalizing keys with
  | hleaf entries s i m =>
    cases keys with
    | nil =>
      rw [removePresentTimed_nil]
      refine ⟨hm, fun x ↦ by simp, fun x hx ↦ hx, le_rfl, by simp⟩
    | cons khd ktl =>
      set ks := khd :: ktl
      by_cases hreb : p * (IST.leaf entries s i m).initSize <
          q * ((IST.leaf entries s i m).modCnt + ks.length)
      · rw [removePresentTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact rebuildWithRemove_branch hH hm hkeys
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [removePresentTimed_cons_leaf H p q approxPos entries s i m khd ktl hno]
        dsimp only
        have hv := hm.valid
        have hpw_ent : (entries.map Prod.fst).Pairwise (· < ·) := by
          simpa [IST.physKeys_leaf] using hv.pairwise_physKeys
        have hranks_eq : (prank ks (entries.map Prod.fst)).val =
            (entries.map Prod.fst).map (elemRank ks) := prank_spec hkeys hpw_ent
        set entries' := (Timed.pforMap (entries.zip (prank ks (entries.map Prod.fst)).val)
          fun (e, r) ↦ Timed.pure (e.1, e.2 && !(if h : 0 < r ∧ r ≤ ks.length then
            decide (ks[r - 1]'(by omega) = e.1) else false))).val
        have hentries'_eq : entries' = entries.map fun e ↦ (e.1, e.2 && !decide (e.1 ∈ ks)) := by
          rw [show entries' = _ from Timed.pforMap_val _ _, hranks_eq, List.map_map]
          have hzip : entries.zip (entries.map (elemRank ks ∘ Prod.fst)) =
              entries.map fun e ↦ (e, elemRank ks e.1) := by
            simpa [Function.comp_def] using zip_map_eq_map_pair entries (elemRank ks ∘ Prod.fst)
          rw [hzip, List.map_map]
          refine List.map_congr_left fun e _ ↦ ?_
          simp only [Function.comp_apply, Timed.pure_val, Prod.mk.injEq, true_and]
          congr 2
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_eq, mem_iff_elemRank hkeys e.1]
          have hrle := elemRank_le_length ks e.1
          by_cases hpos : 0 < elemRank ks e.1
          · simp [hpos, hrle]
          · simp [hpos]
        have hphys'_eq : (IST.leaf entries' (s - ks.length) i (m + ks.length)).physKeys =
            (IST.leaf entries s i m).physKeys := by
          rw [IST.physKeys_leaf, IST.physKeys_leaf, hentries'_eq, List.map_map]
          rfl
        have hlive'_mem : ∀ x,
            x ∈ (IST.leaf entries' (s - ks.length) i (m + ks.length)).liveKeys ↔
              x ∈ (IST.leaf entries s i m).liveKeys ∧ x ∉ ks := by
          intro x
          rw [IST.liveKeys_leaf, IST.liveKeys_leaf, hentries'_eq, List.mem_map, List.mem_map]
          constructor
          · rintro ⟨⟨y, b⟩, hmem, rfl⟩
            rw [List.mem_filter] at hmem
            rcases List.mem_map.mp hmem.1 with ⟨⟨z, b0⟩, hz_mem, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            have hb_and : b0 = true ∧ z ∉ ks := by simpa using hmem.2
            exact ⟨⟨(z, b0), List.mem_filter.mpr ⟨hz_mem, hb_and.1⟩, rfl⟩, hb_and.2⟩
          · rintro ⟨⟨⟨z, b0⟩, hz_f, rfl⟩, hnot⟩
            rw [List.mem_filter] at hz_f
            rcases hz_f with ⟨hz_mem, hzb⟩
            dsimp only at hzb hnot
            refine ⟨(z, true), ?_, rfl⟩
            rw [List.mem_filter]
            exact ⟨List.mem_map.mpr ⟨(z, b0), hz_mem, by simp [hzb, hnot]⟩, rfl⟩
        have hpw_phys' : (IST.leaf entries' (s - ks.length) i (m + ks.length)).physKeys.Pairwise
            (· < ·) := by rw [hphys'_eq]; exact hv.pairwise_physKeys
        have hpw_live' : (IST.leaf entries' (s - ks.length) i (m + ks.length)).liveKeys.Pairwise
            (· < ·) := hpw_phys'.sublist (IST.liveKeys_sublist_physKeys _)
        have hks_le_live : ks.length ≤ (IST.leaf entries s i m).liveSize := by
          have hsub_fs : ks.toFinset ⊆ (IST.leaf entries s i m).liveSet := fun x hx ↦
            (IST.mem_liveSet _ x).mpr (hsub_live x (List.mem_toFinset.mp hx))
          have hc1 : ks.length = ks.toFinset.card :=
            (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hkeys)).symm
          have hc2 : (IST.leaf entries s i m).liveSize = (IST.leaf entries s i m).liveSet.card :=
            (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hv.pairwise_liveKeys)).symm
          rw [hc1, hc2]; exact Finset.card_le_card hsub_fs
        have hlive_sz' : (IST.leaf entries' (s - ks.length) i (m + ks.length)).liveSize =
            s - ks.length := by
          have hcard1 : (IST.leaf entries' (s - ks.length) i (m + ks.length)).liveSize =
              (IST.leaf entries' (s - ks.length) i (m + ks.length)).liveSet.card :=
            (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hpw_live')).symm
          have hcard2 : (IST.leaf entries s i m).liveSize =
              (IST.leaf entries s i m).liveSet.card :=
            (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hv.pairwise_liveKeys)).symm
          have hcard3 : ks.length = ks.toFinset.card :=
            (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hkeys)).symm
          have hset_eq : (IST.leaf entries' (s - ks.length) i (m + ks.length)).liveSet =
              (IST.leaf entries s i m).liveSet \ ks.toFinset := by
            ext x; simp [IST.mem_liveSet, hlive'_mem]
          have hsub_fs : ks.toFinset ⊆ (IST.leaf entries s i m).liveSet := fun x hx ↦
            (IST.mem_liveSet _ x).mpr (hsub_live x (List.mem_toFinset.mp hx))
          have hs_eq : s = (IST.leaf entries s i m).liveSize := hv.sizeMatches.storedSize_eq
          rw [hcard1, hset_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_fs,
            ← hcard2, ← hcard3, ← hs_eq]
        have hv' : IsValidIST (.leaf entries' (s - ks.length) i (m + ks.length)) :=
          ⟨hpw_phys', IST.SizeMatches.leaf hlive_sz'.symm, IST.NonEmptyRep.leaf⟩
        cases hm with
        | leaf _ _ hphys_old hlive_old hiH =>
          have hphys_sz' : (IST.leaf entries' (s - ks.length) i (m + ks.length)).physSize =
              (IST.leaf entries s i m).physSize := by simp [IST.physSize_eq_length_physKeys,
                hphys'_eq]
          have hs_eq : s = (IST.leaf entries s i m).liveSize := hv.sizeMatches.storedSize_eq
          have hm' : IsMaintained H p q (.leaf entries' (s - ks.length) i (m + ks.length)) :=
            IsMaintained.leaf hv' (by omega) (by omega) (by omega) hiH
          have hks_len : (khd :: ktl).length = ks.length := rfl
          exact ⟨hm', hlive'_mem, fun x hx ↦ hphys'_eq ▸ hx, by rw [hks_len]; omega,
            by simp only [IST.initSize_leaf, IST.modCnt_leaf,
              hks_len]; omega⟩
  | hnode first rest s i m ihf ihr =>
    cases keys with
    | nil =>
      rw [removePresentTimed_nil]
      refine ⟨hm, fun x ↦ by simp, fun x hx ↦ hx, le_rfl, by simp⟩
    | cons khd ktl =>
      set ks := khd :: ktl
      by_cases hreb : p * (IST.node first rest s i m).initSize <
          q * ((IST.node first rest s i m).modCnt + ks.length)
      · rw [removePresentTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact rebuildWithRemove_branch hH hm hkeys
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [removePresentTimed_cons_node H p q approxPos first rest s i m khd ktl hno]
        dsimp only
        cases hm with
        | node hv _ hphys_old hlive_old hiH hfc hfs hrc hrs hmf hmr =>
          have hne_rest : rest ≠ [] := by
            cases hv.nonEmptyRep with
            | node hne _ _ => exact hne
          have hpw_rep : (rest.map Prod.fst).Pairwise (· < ·) := by
            have h1 := hv.pairwise_repKeys
            simp only [IST.repKeys_node] at h1
            exact h1
          set rep := rest.map Prod.fst
          have hrep_len : rep.length = rest.length := List.length_map _
          have hloc_val : (batchLocateTimed approxPos rep ks).val = ks.map (elemRank rep) :=
            batchLocateTimed_val approxPos hpw_rep hkeys
          set tagged := ks.zip (batchLocateTimed approxPos rep ks).val
          have htagged_eq : tagged = ks.map fun x ↦ (x, elemRank rep x) := by
            rw [show tagged = ks.zip (ks.map (elemRank rep)) by rw [← hloc_val]]
            exact zip_map_eq_map_pair ks (elemRank rep)
          set hits := (filterTimed tagged (updRepHit rest)).val
          have hhits_eq : hits = tagged.filter (updRepHit rest) := filterTimed_val _ _
          set miss := (filterTimed tagged fun xr ↦ !updRepHit rest xr).val
          have hmiss_eq : miss = tagged.filter (fun xr ↦ !updRepHit rest xr) := filterTimed_val _ _
          set runs := (splitRunsTimed (miss.map fun xr ↦ (xr.2, xr.1))).val
          have hruns_eq : runs = groupRuns (miss.map fun xr ↦ (xr.2, xr.1)) := splitRunsTimed_val _
          have hmrp := miss_runs_props (rest := rest) hkeys
          dsimp only at hmrp
          have htagged_eq' : tagged = ks.map fun x ↦ (x, elemRank (rest.map Prod.fst) x) :=
            htagged_eq
          rw [← htagged_eq', ← hmiss_eq, ← hruns_eq] at hmrp
          rcases hmrp with ⟨hmiss_keys_sub, hmiss_rank, hruns_nd, hruns_bnd⟩
          have hrun_elem_miss : ∀ rs ∈ runs, ∀ x ∈ rs.2,
              elemRank (rest.map Prod.fst) x = rs.1 ∧
                updRepHit rest (x, elemRank (rest.map Prod.fst) x) = false := by
            intro rs hrs x hx
            have hmem := groupRuns_mem_tag _ rs (hruns_eq ▸ hrs) x hx
            rcases List.mem_map.mp hmem with ⟨⟨x', r'⟩, hxr, heq⟩
            rcases Prod.mk.inj heq with ⟨hr1, hx1⟩
            dsimp only at hr1 hx1
            subst hx1
            rcases hmiss_rank (x', r') hxr with ⟨hr2, hmf_xr⟩
            dsimp only [rep] at hr2
            exact ⟨hr2.symm.trans hr1, hr2 ▸ hmf_xr⟩
          have hrun_ih : ∀ rs ∈ runs,
              let c := childAt first rest rs.1
              let c' := (removePresentTimed H p q approxPos c rs.2).val
              IsMaintained H p q c' ∧
                (∀ x, x ∈ c'.liveKeys ↔ x ∈ c.liveKeys ∧ x ∉ rs.2) ∧
                (∀ x, x ∈ c'.physKeys → x ∈ c.physKeys) ∧
                c'.physSize ≤ c.physSize ∧
                c'.initSize + c'.modCnt ≤ c.initSize + c.modCnt + rs.2.length := by
            intro rs hrs
            have hsub : rs.2.Sublist ks := run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)
            have hpw_sub : rs.2.Pairwise (· < ·) := hkeys.sublist hsub
            have hsub_child : ∀ x ∈ rs.2, x ∈ (childAt first rest rs.1).liveKeys := by
              intro x hx
              rcases hrun_elem_miss rs hrs x hx with ⟨hrx, hmf_x⟩
              have hiff := miss_liveKeys_iff_child hv hmf_x
              rw [hrx] at hiff
              exact hiff.mp (hsub_live x (hsub.subset hx))
            cases hr_eq : rs.1 with
            | zero =>
              rw [hr_eq, childAt_zero] at hsub_child
              rw [childAt_zero]
              exact ihf hmf hpw_sub hsub_child
            | succ j =>
              rw [hr_eq, childAt_succ] at hsub_child
              rw [childAt_succ]
              split_ifs at hsub_child ⊢ with hj
              · exact ihr (rest[j]'hj) (List.getElem_mem hj)
                  (hmr _ (List.getElem_mem hj)) hpw_sub hsub_child
              · exact ihf hmf hpw_sub hsub_child
          set updates : List (ℕ × IST K) :=
            (runs.map fun rs ↦
              (rs.1, removePresentTimed H p q approxPos (childAt first rest rs.1) rs.2)).map
                fun p ↦ (p.1, p.2.val)
          have hupd_eq : updates = runs.map fun rs ↦
              (rs.1, (removePresentTimed H p q approxPos (childAt first rest rs.1) rs.2).val) := by
            simp [updates, List.map_map]
          have hupd_nd : (updates.map Prod.fst).Nodup := by
            rw [hupd_eq, List.map_map]; exact hruns_nd
          have hupd_bnd : ∀ p ∈ updates, p.1 ≤ rest.length := by
            intro p hp
            rw [hupd_eq, List.mem_map] at hp
            rcases hp with ⟨rs, hrs, rfl⟩
            exact hruns_bnd rs hrs
          set first' := lookupChild updates 0 first
          set rest' := updateRest rest (hits.map Prod.snd) false updates
          have hfeq : first' = lookupChild updates 0 first := rfl
          have hreq : rest' = updateRest rest (hits.map Prod.snd) false updates := rfl
          have hchild_prop : ∀ r (hr : r ≤ rest.length),
              let c := childAt first rest r
              let c' := lookupChild updates r c
              IsMaintained H p q c' ∧
                (∀ x ∈ c'.physKeys, x ∈ c.physKeys) ∧
                c'.initSize + c'.modCnt ≤ c.initSize + c.modCnt + ks.length ∧
                (∀ x, x ∈ c'.liveKeys ↔
                  x ∈ c.liveKeys ∧ ∀ rs ∈ runs, rs.1 = r → x ∉ rs.2) := by
            intro r hr
            have hcm : IsMaintained H p q (childAt first rest r) := by
              cases r with
              | zero => rw [childAt_zero]; exact hmf
              | succ j =>
                rw [childAt_succ_of_lt _ _ (by omega)]
                exact hmr _ (List.getElem_mem (by omega))
            by_cases hex : ∃ rs ∈ runs, rs.1 = r
            · rcases hex with ⟨rs, hrs, rfl⟩
              have hmem_u : (rs.1, (removePresentTimed H p q approxPos
                  (childAt first rest rs.1) rs.2).val) ∈ updates := by
                rw [hupd_eq]; exact List.mem_map.mpr ⟨rs, hrs, rfl⟩
              have hlu : lookupChild updates rs.1 (childAt first rest rs.1) =
                  (removePresentTimed H p q approxPos (childAt first rest rs.1) rs.2).val :=
                lookupChild_eq_of_mem hupd_nd hmem_u _
              have hih := hrun_ih rs hrs
              have hsub_len : rs.2.length ≤ ks.length :=
                (run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)).length_le
              dsimp only
              rw [hlu]
              refine ⟨hih.1, hih.2.2.1, by omega, fun x ↦ ?_⟩
              rw [hih.2.1 x]
              constructor
              · rintro ⟨hxl, hxnot⟩
                refine ⟨hxl, fun rs' hrs' htag ↦ ?_⟩
                have heq_rs : rs' = rs := by
                  rcases List.mem_iff_getElem.mp hrs with ⟨a, ha, rfl⟩
                  rcases List.mem_iff_getElem.mp hrs' with ⟨b, hb, rfl⟩
                  have hab : a = b := by
                    by_contra hne
                    have hpw_nd := List.pairwise_iff_getElem.mp hruns_nd
                    have hne_tag : (runs.map Prod.fst)[a]'(by simp; omega) ≠
                        (runs.map Prod.fst)[b]'(by simp; omega) := by
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · exact hpw_nd a b (by simp; omega) (by simp; omega) hlt
                      · exact Ne.symm (hpw_nd b a (by simp; omega) (by simp; omega) hgt)
                    simp only [List.getElem_map] at hne_tag
                    exact hne_tag htag.symm
                  subst hab; rfl
                exact heq_rs ▸ hxnot
              · rintro ⟨hxl, hall⟩
                exact ⟨hxl, hall rs hrs rfl⟩
            · have hnot_u : ∀ p ∈ updates, p.1 ≠ r := by
                intro p hp heq
                rw [hupd_eq, List.mem_map] at hp
                rcases hp with ⟨rs, hrs, rfl⟩
                exact hex ⟨rs, hrs, heq⟩
              have hlu : lookupChild updates r (childAt first rest r) = childAt first rest r :=
                lookupChild_eq_default hnot_u _
              dsimp only
              rw [hlu]
              refine ⟨hcm, fun _ h ↦ h, by omega, fun x ↦ ?_⟩
              constructor
              · intro hx; exact ⟨hx, fun rs hrs htag _ ↦ hex ⟨rs, hrs, htag⟩⟩
              · exact And.left
          have hfirst'_prop := hchild_prop 0 (Nat.zero_le _)
          dsimp only at hfirst'_prop
          rw [childAt_zero, ← hfeq] at hfirst'_prop
          have hrest'_ne : rest' ≠ [] := by
            intro h; apply hne_rest
            exact List.eq_nil_of_length_eq_zero (by
              have := updateRest_length rest (hits.map Prod.snd) false updates
              rw [← hreq, h] at this; exact this.symm)
          have hfirst'_lt : ∀ x ∈ first'.physKeys,
              x < (rest'[0]'(List.length_pos_of_ne_nil hrest'_ne)).1 := by
            intro x hx
            have h0 : 0 < rest.length := List.length_pos_of_ne_nil hne_rest
            have hr0 : (rest'[0]'(List.length_pos_of_ne_nil hrest'_ne)).1 = (rest[0]'h0).1 := by
              simpa [rest'] using
                congrArg Prod.fst (updateRest_getElem rest (hits.map Prod.snd) false updates h0)
            rw [hr0]
            exact hv.first_lt_rep0 h0 (hfirst'_prop.2.1 x hx)
          have hrest'_gt : ∀ j (hj : j < rest'.length),
              ∀ x ∈ (rest'[j]'hj).2.2.physKeys, (rest'[j]'hj).1 < x := by
            intro j hj x hx
            have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
            have hget := updateRest_getElem rest (hits.map Prod.snd) false updates hj'
            simp only [rest', hget] at hx ⊢
            have hcp := hchild_prop (j + 1) (by omega)
            rw [childAt_succ_of_lt _ _ hj'] at hcp
            exact hv.child_gt_rep hj' (hcp.2.1 x hx)
          have hrest'_lt : ∀ j (hj : j + 1 < rest'.length),
              ∀ x ∈ (rest'[j]'(by omega)).2.2.physKeys, x < (rest'[j + 1]'hj).1 := by
            intro j hj x hx
            have hj1 : j + 1 < rest.length := by rwa [hreq, updateRest_length] at hj
            have hj' : j < rest.length := by omega
            have hget1 := updateRest_getElem rest (hits.map Prod.snd) false updates hj'
            have hget2 := updateRest_getElem rest (hits.map Prod.snd) false updates hj1
            simp only [rest', hget1, hget2] at hx ⊢
            have hcp := hchild_prop (j + 1) (by omega)
            rw [childAt_succ_of_lt _ _ hj'] at hcp
            exact (hv.child_between_rep hj1 (hcp.2.1 x hx)).2
          have hrest'_m : ∀ e ∈ rest', IsMaintained H p q e.2.2 := by
            intro e he
            rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
            have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
            have hget := updateRest_getElem rest (hits.map Prod.snd) false updates hj'
            simp only [rest', hget]
            have hcp := hchild_prop (j + 1) (by omega)
            rw [childAt_succ_of_lt _ _ hj'] at hcp
            exact hcp.1
          have hpw_phys' :
              (IST.node first' rest' (s - ks.length) i (m + ks.length)).physKeys.Pairwise (· < ·) :=
            pairwise_physKeys_node_of_bounds hrest'_ne
              (by rw [hreq, updateRest_map_fst]; exact hpw_rep)
              hfirst'_prop.1.valid.pairwise_physKeys
              (fun e he ↦ (hrest'_m e he).valid.pairwise_physKeys)
              hfirst'_lt hrest'_gt hrest'_lt
          have hhit_iff : ∀ j (hj : j < rest.length),
              (j + 1) ∈ hits.map Prod.snd ↔ (rest[j]'hj).1 ∈ ks := by
            intro j hj
            have h1 := hit_rank_mem_iff hpw_rep ks hj
            simpa only [hhits_eq, htagged_eq, rep] using h1
          have hlive'_mem : ∀ x,
              x ∈ (IST.node first' rest' (s - ks.length) i (m + ks.length)).liveKeys ↔
                x ∈ (IST.node first rest s i m).liveKeys ∧ x ∉ ks := by
            intro x
            rw [mem_liveKeys_node_iff_or, mem_liveKeys_node_iff_or]
            constructor
            · rintro (hf | ⟨j, hj, hrest_j⟩)
              · rcases (hfirst'_prop.2.2.2 x).mp hf with ⟨hfl, hnot_rs⟩
                refine ⟨Or.inl hfl, fun hxk ↦ ?_⟩
                have hxp : x ∈ first.physKeys := first.liveKeys_sublist_physKeys.subset hfl
                have h0 : 0 < rest.length := List.length_pos_of_ne_nil hne_rest
                have hlt0 : x < (rest[0]'h0).1 := hv.first_lt_rep0 h0 hxp
                have hr0 : elemRank rep x = 0 := by
                  refine elemRank_eq_zero_of_forall_gt fun y hy ↦ ?_
                  rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
                  have hj' : j < rest.length := by simpa [rep] using hj
                  have hle : (rest[0]'h0).1 ≤ (rest[j]'hj').1 := by
                    have h1 := getElem_le_getElem_of_pairwise_lt hpw_rep
                      (by rw [List.length_map]; exact h0)
                      (by rw [List.length_map]; exact hj') (Nat.zero_le j)
                    simp only [rep, List.getElem_map] at h1
                    exact h1
                  have hy_eq : rep[j]'hj = (rest[j]'hj').1 := by simp [rep]
                  rw [hy_eq]; exact lt_of_lt_of_le hlt0 hle
                have hxt : (x, 0) ∈ tagged := by
                  rw [htagged_eq, List.mem_map]; exact ⟨x, hxk, by simp [hr0]⟩
                have hmem_m : (x, 0) ∈ miss := by
                  rw [hmiss_eq, List.mem_filter]; exact ⟨hxt, by simp [updRepHit_zero]⟩
                have hfm := groupRuns_flatMap_tagged (miss.map fun xr ↦ (xr.2, xr.1))
                have hmem_fm : (0, x) ∈
                    (groupRuns (miss.map fun xr ↦ (xr.2, xr.1))).flatMap
                      (fun p ↦ p.2.map fun y ↦ (p.1, y)) := by
                  rw [hfm]; exact List.mem_map.mpr ⟨(x, 0), hmem_m, rfl⟩
                rcases List.mem_flatMap.mp hmem_fm with ⟨rs, hrs, hxy⟩
                rcases List.mem_map.mp hxy with ⟨y, hy, heq⟩
                rcases Prod.mk.inj heq with ⟨hr_rs, hyx⟩
                subst hyx
                exact hnot_rs rs (hruns_eq.symm ▸ hrs) hr_rs hy
              · have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
                have hget := updateRest_getElem rest (hits.map Prod.snd) false updates hj'
                simp only [rest', hget] at hrest_j
                rcases hrest_j with ⟨hfl, rfl⟩ | hc
                · by_cases hmem_h : (j + 1) ∈ hits.map Prod.snd
                  · simp [hmem_h] at hfl
                  · simp only [hmem_h, ↓reduceIte] at hfl
                    exact ⟨Or.inr ⟨j, hj', Or.inl ⟨hfl, rfl⟩⟩, mt (hhit_iff j hj').mpr hmem_h⟩
                · have hcp := hchild_prop (j + 1) (by omega)
                  rw [childAt_succ_of_lt _ _ hj'] at hcp
                  rcases (hcp.2.2.2 x).mp hc with ⟨hcl, hnot_rs⟩
                  refine ⟨Or.inr ⟨j, hj', Or.inr hcl⟩, fun hxk ↦ ?_⟩
                  have hxp : x ∈ (rest[j]'hj').2.2.physKeys :=
                    (rest[j]'hj').2.2.liveKeys_sublist_physKeys.subset hcl
                  have hgt_j : (rest[j]'hj').1 < x := hv.child_gt_rep hj' hxp
                  have hrj : elemRank rep x = j + 1 := by
                    refine elemRank_eq_of_split x (by simp [rep]; omega) ?_ ?_
                    · intro y hy
                      rcases List.mem_iff_getElem.mp hy with ⟨k, hk, rfl⟩
                      have hk_lt : k < j + 1 := by
                        rw [List.length_take] at hk; simp [rep] at hk; omega
                      have hk' : k < rest.length := by omega
                      have hg : (rep.take (j + 1))[k]'hk = (rest[k]'hk').1 := by
                        rw [List.getElem_take]; simp [rep]
                      rw [hg]
                      have hle_j : (rest[k]'hk').1 ≤ (rest[j]'hj').1 := by
                        have h1 := getElem_le_getElem_of_pairwise_lt hpw_rep
                          (by rw [List.length_map]; exact hk')
                          (by rw [List.length_map]; exact hj') (by omega)
                        simp only [rep, List.getElem_map] at h1
                        exact h1
                      exact le_of_lt (lt_of_le_of_lt hle_j hgt_j)
                    · intro y hy
                      rcases List.mem_iff_getElem.mp hy with ⟨k, hk, rfl⟩
                      have hlen_d : (rep.drop (j + 1)).length = rest.length - (j + 1) := by
                        rw [List.length_drop]; simp [rep]
                      have hj1 : j + 1 < rest.length := by omega
                      have hk' : j + 1 + k < rest.length := by omega
                      have hg : (rep.drop (j + 1))[k]'hk = (rest[j + 1 + k]'hk').1 := by
                        rw [List.getElem_drop]; simp [rep]
                      rw [hg]
                      have hlt1 : x < (rest[j + 1]'hj1).1 := (hv.child_between_rep hj1 hxp).2
                      have hle2 : (rest[j + 1]'hj1).1 ≤ (rest[j + 1 + k]'hk').1 := by
                        have h1 := getElem_le_getElem_of_pairwise_lt hpw_rep
                          (by rw [List.length_map]; exact hj1)
                          (by rw [List.length_map]; exact hk') (by omega)
                        simp only [rep, List.getElem_map] at h1
                        exact h1
                      exact lt_of_lt_of_le hlt1 hle2
                  have hxt : (x, j + 1) ∈ tagged := by
                    rw [htagged_eq, List.mem_map]; exact ⟨x, hxk, by simp [hrj]⟩
                  have hnh : updRepHit rest (x, j + 1) = false := by
                    rw [updRepHit_succ rest x hj']
                    exact decide_eq_false (ne_of_lt hgt_j)
                  have hmem_m : (x, j + 1) ∈ miss := by
                    rw [hmiss_eq, List.mem_filter]; exact ⟨hxt, by simp [hnh]⟩
                  have hfm := groupRuns_flatMap_tagged (miss.map fun xr ↦ (xr.2, xr.1))
                  have hmem_fm : (j + 1, x) ∈
                      (groupRuns (miss.map fun xr ↦ (xr.2, xr.1))).flatMap
                        (fun p ↦ p.2.map fun y ↦ (p.1, y)) := by
                    rw [hfm]; exact List.mem_map.mpr ⟨(x, j + 1), hmem_m, rfl⟩
                  rcases List.mem_flatMap.mp hmem_fm with ⟨rs, hrs, hxy⟩
                  rcases List.mem_map.mp hxy with ⟨y, hy, heq⟩
                  rcases Prod.mk.inj heq with ⟨hr_rs, hyx⟩
                  subst hyx
                  exact hnot_rs rs (hruns_eq.symm ▸ hrs) hr_rs hy
            · rintro ⟨hf | ⟨j, hj, hrest_j⟩, hnot_k⟩
              · left
                refine (hfirst'_prop.2.2.2 x).mpr ⟨hf, fun rs hrs _ hxm ↦ ?_⟩
                exact hnot_k ((run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)).subset hxm)
              · right
                refine ⟨j, by rw [hreq, updateRest_length]; exact hj, ?_⟩
                have hget := updateRest_getElem rest (hits.map Prod.snd) false updates hj
                simp only [rest', hget]
                rcases hrest_j with ⟨hfl, rfl⟩ | hc
                · left
                  have hnh : (j + 1) ∉ hits.map Prod.snd := mt (hhit_iff j hj).mp hnot_k
                  simp [hnh, hfl]
                · right
                  have hcp := hchild_prop (j + 1) (by omega)
                  rw [childAt_succ_of_lt _ _ hj] at hcp
                  refine (hcp.2.2.2 x).mpr ⟨hc, fun rs hrs _ hxm ↦ ?_⟩
                  exact hnot_k ((run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)).subset hxm)
          have hpw_live' :
              (IST.node first' rest' (s - ks.length) i (m + ks.length)).liveKeys.Pairwise (· < ·) :=
            hpw_phys'.sublist (IST.liveKeys_sublist_physKeys _)
          have hks_le_live : ks.length ≤ (IST.node first rest s i m).liveSize := by
            have hsub_fs : ks.toFinset ⊆ (IST.node first rest s i m).liveSet := fun x hx ↦
              (IST.mem_liveSet _ x).mpr (hsub_live x (List.mem_toFinset.mp hx))
            have hc1 : ks.length = ks.toFinset.card :=
              (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hkeys)).symm
            have hc2 : (IST.node first rest s i m).liveSize =
                (IST.node first rest s i m).liveSet.card :=
              (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hv.pairwise_liveKeys)).symm
            rw [hc1, hc2]; exact Finset.card_le_card hsub_fs
          have hlive_sz' : (IST.node first' rest' (s - ks.length) i (m + ks.length)).liveSize =
              s - ks.length := by
            have hcard1 : (IST.node first' rest' (s - ks.length) i (m + ks.length)).liveSize =
                (IST.node first' rest' (s - ks.length) i (m + ks.length)).liveSet.card :=
              (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hpw_live')).symm
            have hcard2 : (IST.node first rest s i m).liveSize =
                (IST.node first rest s i m).liveSet.card :=
              (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hv.pairwise_liveKeys)).symm
            have hcard3 : ks.length = ks.toFinset.card :=
              (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hkeys)).symm
            have hset_eq : (IST.node first' rest' (s - ks.length) i (m + ks.length)).liveSet =
                (IST.node first rest s i m).liveSet \ ks.toFinset := by
              ext x; simp [IST.mem_liveSet, hlive'_mem]
            have hsub_fs : ks.toFinset ⊆ (IST.node first rest s i m).liveSet := fun x hx ↦
              (IST.mem_liveSet _ x).mpr (hsub_live x (List.mem_toFinset.mp hx))
            have hs_eq : s = (IST.node first rest s i m).liveSize := hv.sizeMatches.storedSize_eq
            rw [hcard1, hset_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_fs,
              ← hcard2, ← hcard3, ← hs_eq]
          have hv' : IsValidIST (.node first' rest' (s - ks.length) i (m + ks.length)) :=
            ⟨hpw_phys',
              IST.SizeMatches.node hlive_sz'.symm hfirst'_prop.1.valid.sizeMatches
                fun e he ↦ (hrest'_m e he).valid.sizeMatches,
              IST.NonEmptyRep.node hrest'_ne hfirst'_prop.1.valid.nonEmptyRep
                fun e he ↦ (hrest'_m e he).valid.nonEmptyRep⟩
          have hphys_le : (IST.node first' rest' (s - ks.length) i (m + ks.length)).physSize ≤
              (IST.node first rest s i m).physSize := by
            have hlen_r : rest'.length = rest.length := by rw [hreq, updateRest_length]
            rw [IST.physSize_node, IST.physSize_node, hlen_r]
            have hsum := sum_updated_children IST.physSize first rest (hits.map Prod.snd) false
              updates hupd_nd hupd_bnd
            rw [← hfeq, ← hreq] at hsum
            have hdiff : (updates.map fun p ↦ p.2.physSize).sum ≤
                (updates.map fun p ↦ (childAt first rest p.1).physSize).sum := by
              rw [hupd_eq, List.map_map, List.map_map]
              have haux : ∀ l : List (ℕ × List K), (∀ rs ∈ l, rs ∈ runs) →
                  (l.map fun rs ↦
                    (removePresentTimed H p q approxPos
                      (childAt first rest rs.1) rs.2).val.physSize).sum ≤
                  (l.map fun rs ↦ (childAt first rest rs.1).physSize).sum := by
                intro l hl
                induction l with
                | nil => simp
                | cons rs tl ihtl =>
                  simp only [List.map_cons, List.sum_cons]
                  have h1 := (hrun_ih rs (hl rs List.mem_cons_self)).2.2.2.1
                  have h2 := ihtl fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
                  omega
              exact haux runs fun _ h ↦ h
            omega
          have hphys_sub : ∀ x,
              x ∈ (IST.node first' rest' (s - ks.length) i (m + ks.length)).physKeys →
                x ∈ (IST.node first rest s i m).physKeys := by
            intro x hx
            rw [IST.physKeys_node, List.mem_append, List.mem_flatMap] at hx
            rw [IST.physKeys_node, List.mem_append, List.mem_flatMap]
            rcases hx with hf | ⟨e, he, hxe⟩
            · exact Or.inl (hfirst'_prop.2.1 x hf)
            · rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
              have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
              have hget := updateRest_getElem rest (hits.map Prod.snd) false updates hj'
              simp only [rest', hget] at hxe
              right
              refine ⟨rest[j]'hj', List.getElem_mem hj', ?_⟩
              rcases List.mem_cons.mp hxe with rfl | hxc
              · exact List.mem_cons_self
              · have hcp := hchild_prop (j + 1) (by omega)
                rw [childAt_succ_of_lt _ _ hj'] at hcp
                exact List.mem_cons_of_mem _ (hcp.2.1 x hxc)
          have hm' : IsMaintained H p q (.node first' rest' (s - ks.length) i (m + ks.length)) := by
            have hfim := hfirst'_prop.2.2.1
            have hs_eq : s = (IST.node first rest s i m).liveSize := hv.sizeMatches.storedSize_eq
            refine IsMaintained.node hv' (by omega) (by omega) (by omega) hiH
              (by omega) (by omega) ?_ ?_ hfirst'_prop.1 hrest'_m
            · intro e he
              rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
              have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
              have hget := updateRest_getElem rest (hits.map Prod.snd) false updates hj'
              simp only [rest', hget]
              have hcp := hchild_prop (j + 1) (by omega)
              rw [childAt_succ_of_lt _ _ hj'] at hcp
              have h1 := hrc _ (List.getElem_mem hj')
              have h2 := hcp.2.2.1
              omega
            · intro e he
              rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
              have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
              have hget := updateRest_getElem rest (hits.map Prod.snd) false updates hj'
              simp only [rest', hget]
              have hcp := hchild_prop (j + 1) (by omega)
              rw [childAt_succ_of_lt _ _ hj'] at hcp
              have h1 := hrs _ (List.getElem_mem hj')
              have h2 := hcp.2.2.1
              omega
          have hks_len : (khd :: ktl).length = ks.length := rfl
          exact ⟨hm', hlive'_mem, hphys_sub, hphys_le,
            by simp only [IST.initSize_node, IST.modCnt_node,
              hks_len]; omega⟩

/-! ### Amortized Work Bound for `removePresentTimed` (`main.tex:832`) -/

/-- Amortized sequential-matching work bound for `removePresentTimed` on non-empty batches
(`main.tex:832`): with potential `Φ(t) = potentialCoeff p q * t.potential`,
`work + Φ(t') ≤ Φ(t) + (330 * H + 300 + 2 * potentialCoeff p q) * ∑ seqSearchWork`. -/
theorem work_removePresentTimed_le_nonempty {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (hp : 0 < p) (hpq : p < q)
    (approxPos : List K → K → ℕ) (nodeCost : List K → K → ℕ)
    (hcost : ∀ rep x, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x)
    {t : IST K} (hm : IsMaintained H p q t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·))
    (hsub_live : ∀ x ∈ keys, x ∈ t.liveKeys) (hne : keys ≠ []) :
    let γ := potentialCoeff p q
    let C := 330 * H + 300 + 2 * γ
    (removePresentTimed H p q approxPos t keys).dag.work +
        γ * (removePresentTimed H p q approxPos t keys).val.potential ≤
      γ * t.potential + C * (keys.map (seqSearchWork nodeCost t)).sum := by
  intro γ C
  have hγ_def : γ = 160 * (q + p) := rfl
  have hC_def : C = 330 * H + 300 + 2 * γ := rfl
  have hreb_work : ∀ (u : IST K) (ks : List K), IsMaintained H p q u → ks.Pairwise (· < ·) →
      1 ≤ ks.length → p * u.initSize < q * (u.modCnt + ks.length) →
      (rebuildWithRemoveTimed H u ks).dag.work +
        γ * (rebuildWithRemoveTimed H u ks).val.potential ≤
      γ * u.potential + C * (ks.map (seqSearchWork nodeCost u)).sum := by
    intro u ks hmu hks hk_pos hreb
    have hr := rebuildWithRemoveTimed_spec hH hmu.valid hks
    have hpot0 : (rebuildWithRemoveTimed H u ks).val.potential = 0 := hr.2.2.1.potential_eq_zero
    have hphys_le := hmu.physSize_le_init_add_mod
    have hmod_le := u.modCnt_le_potential
    have hi_le : u.initSize ≤ q * (u.modCnt + ks.length) := by
      have : u.initSize ≤ p * u.initSize := Nat.le_mul_of_pos_left _ hp
      omega
    have hps_bnd : u.physSize ≤ (q + p) * u.modCnt + (q + p) * ks.length := by nlinarith
    have hW := hr.2.2.2.1
    have hseq_ge := length_le_sum_seqSearchWork nodeCost u ks
    rw [hpot0, mul_zero, add_zero]
    nlinarith
  induction t using IST.induction generalizing keys with
  | hleaf entries s i m =>
    cases keys with
    | nil => exact absurd rfl hne
    | cons khd ktl =>
      set ks := khd :: ktl
      have hk_pos : 1 ≤ ks.length := Nat.succ_pos _
      have hseq_ge : ks.length ≤ (ks.map (seqSearchWork nodeCost (.leaf entries s i m))).sum :=
        length_le_sum_seqSearchWork nodeCost _ ks
      by_cases hreb : p * (IST.leaf entries s i m).initSize <
          q * ((IST.leaf entries s i m).modCnt + ks.length)
      · rw [removePresentTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact hreb_work _ ks hm hkeys hk_pos hreb
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [removePresentTimed_cons_leaf H p q approxPos entries s i m khd ktl hno]
        simp only [ForkJoin.work_seq]
        rw [IST.potential_leaf, IST.potential_leaf]
        have hleaf_len : entries.length ≤ 2 * H := by
          have h1 := hm.leaf_length_le
          have h2 : q * entries.length ≤ q * (2 * H) := by nlinarith
          exact Nat.le_of_mul_le_mul_left h2 (by omega)
        have hw1 := work_prank_le ks (entries.map Prod.fst)
        simp only [List.length_map] at hw1
        have hw2 := Timed.work_pforMap_le (entries.zip (prank ks (entries.map Prod.fst)).val)
          (fun er ↦ Timed.pure (er.1.1, er.1.2 && !(if h : 0 < er.2 ∧ er.2 ≤ ks.length then
            decide (ks[er.2 - 1]'(by omega) = er.1.1) else false)))
        have hsum2 : ((entries.zip (prank ks (entries.map Prod.fst)).val).map fun er ↦
            (Timed.pure (er.1.1, er.1.2 && !(if h : 0 < er.2 ∧ er.2 ≤ ks.length then
              decide (ks[er.2 - 1]'(by omega) = er.1.1) else false))).dag.work).sum =
            (entries.zip (prank ks (entries.map Prod.fst)).val).length := by
          simp [Timed.pure_dag]
        have hzip_le : (entries.zip (prank ks (entries.map Prod.fst)).val).length ≤
            entries.length := by simp [List.length_zip]
        nlinarith
  | hnode first rest s i m ihf ihr =>
    cases keys with
    | nil => exact absurd rfl hne
    | cons khd ktl =>
      set ks := khd :: ktl
      have hk_pos : 1 ≤ ks.length := Nat.succ_pos _
      by_cases hreb : p * (IST.node first rest s i m).initSize <
          q * ((IST.node first rest s i m).modCnt + ks.length)
      · rw [removePresentTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact hreb_work _ ks hm hkeys hk_pos hreb
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [removePresentTimed_cons_node H p q approxPos first rest s i m khd ktl hno]
        simp only [ForkJoin.work_seq]
        cases hm with
        | node hv _ _ _ _ _ _ _ _ hmf hmr =>
          have hpw_rep : (rest.map Prod.fst).Pairwise (· < ·) := by
            have h1 := hv.pairwise_repKeys
            simp only [IST.repKeys_node] at h1
            exact h1
          set rep := rest.map Prod.fst
          have hrep_len : rep.length = rest.length := List.length_map _
          have hloc_val := batchLocateTimed_val approxPos hpw_rep hkeys
          have hloc_w := work_batchLocateTimed_le approxPos nodeCost (List.cons_ne_nil khd ktl)
            (fun x _ ↦ hcost rep x)
          set tagged := ks.zip (batchLocateTimed approxPos rep ks).val
          have htagged_eq : tagged = ks.map fun x ↦ (x, elemRank rep x) := by
            rw [show tagged = ks.zip (ks.map (elemRank rep)) by rw [← hloc_val]]
            exact zip_map_eq_map_pair ks (elemRank rep)
          have htagged_len : tagged.length = ks.length := by rw [htagged_eq, List.length_map]
          set hits := (filterTimed tagged (updRepHit rest)).val
          have hhits_eq : hits = tagged.filter (updRepHit rest) := filterTimed_val _ _
          have hhits_le : hits.length ≤ ks.length := by
            rw [hhits_eq, ← htagged_len]; exact List.length_filter_le _ _
          set miss := (filterTimed tagged fun xr ↦ !updRepHit rest xr).val
          have hmiss_eq : miss = tagged.filter (fun xr ↦ !updRepHit rest xr) := filterTimed_val _ _
          have hmiss_le : miss.length ≤ ks.length := by
            rw [hmiss_eq, ← htagged_len]; exact List.length_filter_le _ _
          have hfilt1_w := work_filterTimed_le tagged (updRepHit rest)
          have hfilt2_w := work_filterTimed_le tagged (fun xr ↦ !updRepHit rest xr)
          have hsplit_w := work_splitRunsTimed_le (miss.map fun xr ↦ (xr.2, xr.1))
          rw [List.length_map] at hsplit_w
          set runs := (splitRunsTimed (miss.map fun xr ↦ (xr.2, xr.1))).val
          have hruns_eq : runs = groupRuns (miss.map fun xr ↦ (xr.2, xr.1)) := splitRunsTimed_val _
          have hruns_len : runs.length ≤ miss.length := by
            rw [hruns_eq]
            simpa [List.length_map] using groupRuns_length_le (miss.map fun xr ↦ (xr.2, xr.1))
          have hwh := ForkJoin.work_pfor_le (fun (_ : Fin hits.length) ↦ ForkJoin.atomic)
          simp only [ForkJoin.work_atomic, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hwh
          have hwc := ForkJoin.work_pfor_le (fun (_ : Fin runs.length) ↦ ForkJoin.atomic)
          simp only [ForkJoin.work_atomic, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hwc
          set recList := runs.map fun rs ↦
            (rs.1, removePresentTimed H p q approxPos (childAt first rest rs.1) rs.2)
          have hmrp := miss_runs_props (rest := rest) hkeys
          dsimp only at hmrp
          have htagged_eq' : tagged = ks.map fun x ↦ (x, elemRank (rest.map Prod.fst) x) :=
            htagged_eq
          rw [← htagged_eq', ← hmiss_eq, ← hruns_eq] at hmrp
          rcases hmrp with ⟨hmiss_keys_sub, hmiss_rank, hruns_nd, hruns_bnd⟩
          set updates := recList.map fun p ↦ (p.1, p.2.val)
          have hupd_eq : updates = runs.map fun rs ↦
              (rs.1, (removePresentTimed H p q approxPos (childAt first rest rs.1) rs.2).val) := by
            simp [updates, recList, List.map_map]
          have hupd_nd : (updates.map Prod.fst).Nodup := by
            rw [hupd_eq, List.map_map]; exact hruns_nd
          have hupd_bnd : ∀ p ∈ updates, p.1 ≤ rest.length := by
            intro p hp
            rw [hupd_eq, List.mem_map] at hp
            rcases hp with ⟨rs, hrs, rfl⟩
            exact hruns_bnd rs hrs
          have hpot_tel :
              (IST.node (lookupChild updates 0 first)
                (updateRest rest (hits.map Prod.snd) false updates)
                (s - ks.length) i (m + ks.length)).potential +
                (runs.map fun rs ↦ (childAt first rest rs.1).potential).sum =
              (IST.node first rest s i m).potential + ks.length +
                (runs.map fun rs ↦
                  (removePresentTimed H p q approxPos
                    (childAt first rest rs.1) rs.2).val.potential).sum := by
            rw [IST.potential_node, IST.potential_node]
            have hsum := sum_updated_children IST.potential first rest (hits.map Prod.snd) false
              updates hupd_nd hupd_bnd
            have hm1 : (updates.map fun p ↦ (childAt first rest p.1).potential).sum =
                (runs.map fun rs ↦ (childAt first rest rs.1).potential).sum := by
              rw [hupd_eq, List.map_map]; rfl
            have hm2 : (updates.map fun p ↦ p.2.potential).sum =
                (runs.map fun rs ↦
                  (removePresentTimed H p q approxPos
                    (childAt first rest rs.1) rs.2).val.potential).sum := by
              rw [hupd_eq, List.map_map]; rfl
            rw [hm1, hm2] at hsum
            omega
          have hrec_sum :
              ((recList.map fun p ↦ p.2.dag).map ForkJoin.work).sum +
                γ * (runs.map fun rs ↦
                  (removePresentTimed H p q approxPos
                    (childAt first rest rs.1) rs.2).val.potential).sum ≤
              γ * (runs.map fun rs ↦ (childAt first rest rs.1).potential).sum +
                C * (miss.map fun xr ↦
                  seqSearchWork nodeCost (childAt first rest xr.2) xr.1).sum := by
            have h1 : ((recList.map fun p ↦ p.2.dag).map ForkJoin.work).sum =
                (runs.map fun rs ↦
                  (removePresentTimed H p q approxPos
                    (childAt first rest rs.1) rs.2).dag.work).sum := by
              simp [recList, List.map_map, Function.comp_def]
            rw [h1]
            have hsum_each : ∀ l : List (ℕ × List K), (∀ rs ∈ l, rs ∈ runs) →
                (l.map fun rs ↦
                  (removePresentTimed H p q approxPos
                    (childAt first rest rs.1) rs.2).dag.work).sum +
                  γ * (l.map fun rs ↦
                    (removePresentTimed H p q approxPos
                      (childAt first rest rs.1) rs.2).val.potential).sum ≤
                γ * (l.map fun rs ↦ (childAt first rest rs.1).potential).sum +
                  C * (l.map fun rs ↦
                    (rs.2.map (seqSearchWork nodeCost (childAt first rest rs.1))).sum).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons rs tl ihtl =>
                simp only [List.map_cons, List.sum_cons]
                have hrs : rs ∈ groupRuns (miss.map fun xr ↦ (xr.2, xr.1)) :=
                  hruns_eq ▸ hl rs List.mem_cons_self
                have hrs_ne : rs.2 ≠ [] := groupRuns_nonempty _ rs hrs
                have hsub : rs.2.Sublist ks := run_sublist_of_miss hmiss_keys_sub rs hrs
                have hpw_sub : rs.2.Pairwise (· < ·) := hkeys.sublist hsub
                have hsub_child : ∀ x ∈ rs.2, x ∈ (childAt first rest rs.1).liveKeys := by
                  intro x hx
                  have hmem := groupRuns_mem_tag _ rs hrs x hx
                  rcases List.mem_map.mp hmem with ⟨⟨x', r'⟩, hxr, heq⟩
                  rcases Prod.mk.inj heq with ⟨hr1, hx1⟩
                  dsimp only at hr1 hx1
                  subst hx1
                  rcases hmiss_rank (x', r') hxr with ⟨hr2, hmf_xr⟩
                  dsimp only [rep] at hr2
                  have hiff := miss_liveKeys_iff_child hv (hr2 ▸ hmf_xr)
                  rw [hr2.symm.trans hr1] at hiff
                  exact hiff.mp (hsub_live x' (hsub.subset hx))
                have hstep :
                    (removePresentTimed H p q approxPos (childAt first rest rs.1) rs.2).dag.work +
                      γ * (removePresentTimed H p q approxPos
                        (childAt first rest rs.1) rs.2).val.potential ≤
                    γ * (childAt first rest rs.1).potential +
                      C * (rs.2.map (seqSearchWork nodeCost (childAt first rest rs.1))).sum := by
                  cases hr_eq : rs.1 with
                  | zero =>
                    rw [hr_eq, childAt_zero] at hsub_child
                    rw [childAt_zero]
                    exact ihf hmf hpw_sub hsub_child hrs_ne
                  | succ j =>
                    rw [hr_eq, childAt_succ] at hsub_child
                    rw [childAt_succ]
                    split_ifs at hsub_child ⊢ with hj
                    · exact ihr (rest[j]'hj) (List.getElem_mem hj)
                        (hmr _ (List.getElem_mem hj)) hpw_sub hsub_child hrs_ne
                    · exact ihf hmf hpw_sub hsub_child hrs_ne
                have htl := ihtl fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
                simp only [mul_add]
                omega
            have hstep1 := hsum_each runs fun _ h ↦ h
            have hstep2 :
                (runs.map fun rs ↦
                  (rs.2.map (seqSearchWork nodeCost (childAt first rest rs.1))).sum).sum =
                (miss.map fun xr ↦ seqSearchWork nodeCost (childAt first rest xr.2) xr.1).sum := by
              have hfm := groupRuns_flatMap_tagged (miss.map fun xr ↦ (xr.2, xr.1))
              rw [← hruns_eq] at hfm
              have haux :
                  (runs.map fun rs ↦
                    (rs.2.map (seqSearchWork nodeCost (childAt first rest rs.1))).sum).sum =
                  ((runs.flatMap fun rs ↦ rs.2.map fun x ↦ (rs.1, x)).map
                    fun rx ↦ seqSearchWork nodeCost (childAt first rest rx.1) rx.2).sum := by
                clear hfm hstep1 hsum_each
                induction runs with
                | nil => simp
                | cons rs tl ih =>
                  simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
                    List.sum_append, List.map_map, Function.comp_def, ih]
              rw [haux, hfm, List.map_map]; rfl
            rw [← hstep2]; exact hstep1
          have hseq_split :
              (ks.map (seqSearchWork nodeCost (.node first rest s i m))).sum =
              (ks.map fun x ↦ nodeCost rep x + 1).sum +
                (miss.map fun xr ↦ seqSearchWork nodeCost (childAt first rest xr.2) xr.1).sum := by
            rw [hmiss_eq, ← sum_if_eq_filter_sum tagged (updRepHit rest)
              (fun xr ↦ seqSearchWork nodeCost (childAt first rest xr.2) xr.1),
              htagged_eq, List.map_map]
            have haux : ∀ l : List K,
                (l.map (seqSearchWork nodeCost (.node first rest s i m))).sum =
                (l.map fun x ↦ nodeCost rep x + 1).sum +
                  (l.map ((fun xr ↦ if updRepHit rest xr then 0 else
                    seqSearchWork nodeCost (childAt first rest xr.2) xr.1) ∘
                    fun x ↦ (x, elemRank rep x))).sum := by
              intro l
              induction l with
              | nil => simp
              | cons a tl ih =>
                simp only [List.map_cons, List.sum_cons, Function.comp_apply]
                have hnode := seqSearchWork_node_updRepHit nodeCost first rest s i m a
                dsimp only [rep] at ih ⊢
                omega
            exact haux ks
          have hsum_ge := length_le_sum_succ ks (nodeCost rep)
          rw [hseq_split, mul_add]
          have hpot_mul := congrArg (γ * ·) hpot_tel
          simp only [mul_add] at hpot_mul
          have hγ_le : γ * ks.length ≤ γ * (ks.map fun x ↦ nodeCost rep x + 1).sum :=
            Nat.mul_le_mul_left γ hsum_ge
          have hC_ge : 172 + γ ≤ C := by omega
          have hC_mul : (172 + γ) * (ks.map fun x ↦ nodeCost rep x + 1).sum ≤
              C * (ks.map fun x ↦ nodeCost rep x + 1).sum :=
            Nat.mul_le_mul_right _ hC_ge
          rw [add_mul] at hC_mul
          have hrec_len : (recList.map fun p ↦ p.2.dag).length = runs.length := by simp [recList]
          have hpfor' := ForkJoin.work_pforList_le (recList.map fun p ↦ p.2.dag)
          rw [hrec_len] at hpfor'
          change (batchLocateTimed approxPos rep ks).dag.work +
              ((filterTimed tagged (updRepHit rest)).dag.work +
                ((filterTimed tagged fun xr ↦ !updRepHit rest xr).dag.work +
                  ((splitRunsTimed (miss.map fun xr ↦ (xr.2, xr.1))).dag.work +
                    ((ForkJoin.pforList (recList.map fun p ↦ p.2.dag)).work +
                      ((ForkJoin.pfor fun (_ : Fin hits.length) ↦ ForkJoin.atomic).work +
                        (ForkJoin.pfor fun (_ : Fin runs.length) ↦ ForkJoin.atomic).work))))) +
              γ * (IST.node (lookupChild updates 0 first)
                (updateRest rest (hits.map Prod.snd) false updates)
                (s - ks.length) i (m + ks.length)).potential ≤ _
          have hloc_w' : (batchLocateTimed approxPos rep ks).dag.work ≤
              90 * (ks.map fun x ↦ nodeCost rep x + 1).sum := hloc_w
          omega

/-! ### Polylogarithmic Span Bound for `removePresentTimed` (`main.tex:832, 836`) -/

/-- Polylogarithmic span bound for `removePresentTimed`:
`span ≤ (t.height + 1) * (130 * (clog₂(t.physSize + |keys| + 2) + 1)^2 + 30)`. -/
theorem span_removePresentTimed_le {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (approxPos : List K → K → ℕ)
    {t : IST K} (hv : IsValidIST t) {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    (removePresentTimed H p q approxPos t keys).dag.span ≤
      (t.height + 1) * (130 * (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 + 30) := by
  have hreb_bound : ∀ (u : IST K) (ks : List K), IsValidIST u → ks.Pairwise (· < ·) →
      (rebuildWithRemoveTimed H u ks).dag.span ≤
        (u.height + 1) * (130 * (Nat.clog 2 (u.physSize + ks.length + 2) + 1) ^ 2 + 30) := by
    intro u ks hvu hks
    have hr := (rebuildWithRemoveTimed_spec hH hvu hks).2.2.2.2
    set L := Nat.clog 2 (u.physSize + ks.length + 2)
    have hcl_u : Nat.clog 2 (u.physSize + 2) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hcl_log : Nat.clog 2 (Nat.clog 2 (u.physSize + 2) + 1) ≤ L := by
      have h1 : Nat.clog 2 (u.physSize + 2) + 1 ≤ 2 ^ L := by
        rcases eq_or_ne L 0 with h0 | hne
        · have : Nat.clog 2 (u.physSize + 2) = 0 := by omega
          simp [h0, this]
        · have : L < 2 ^ L := Nat.lt_two_pow_self
          omega
      exact Nat.clog_le_of_le_pow h1
    have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
    have hflat_part : (u.height + 1) * (10 * Nat.clog 2 (u.physSize + 2) + 12) ≤
        (u.height + 1) * (12 * (L + 1) ^ 2) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have hbuild_part : (Nat.clog 2 (Nat.clog 2 (u.physSize + 2) + 1) + 6) *
        (4 * Nat.clog 2 (u.physSize + 2) + 4) ≤ 56 * (L + 1) ^ 2 := by
      have h1 : (Nat.clog 2 (Nat.clog 2 (u.physSize + 2) + 1) + 6) *
          (4 * Nat.clog 2 (u.physSize + 2) + 4) ≤ (L + 6) * (4 * L + 4) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hht_pos : 1 ≤ u.height + 1 := Nat.succ_pos _
    have h2 : 26 * (L + 1) ^ 2 + 5 + 56 * (L + 1) ^ 2 ≤
        (u.height + 1) * (87 * (L + 1) ^ 2) := by
      have h3 : 26 * (L + 1) ^ 2 + 5 + 56 * (L + 1) ^ 2 ≤ 87 * (L + 1) ^ 2 := by nlinarith
      have h4 := Nat.mul_le_mul_right (87 * (L + 1) ^ 2) hht_pos
      nlinarith
    nlinarith
  induction t using IST.induction generalizing keys with
  | hleaf entries s i m =>
    cases keys with
    | nil =>
      rw [removePresentTimed_nil]
      simp only [Timed.pure_dag, ForkJoin.span_atomic,
        IST.height_leaf]
      nlinarith
    | cons khd ktl =>
      set ks := khd :: ktl
      by_cases hreb : p * (IST.leaf entries s i m).initSize <
          q * ((IST.leaf entries s i m).modCnt + ks.length)
      · rw [removePresentTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact hreb_bound _ ks hv hkeys
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [removePresentTimed_cons_leaf H p q approxPos entries s i m khd ktl hno]
        simp only [ForkJoin.span_seq, IST.height_leaf]
        set L := Nat.clog 2 ((IST.leaf entries s i m).physSize + ks.length + 2)
        have hps_eq : (IST.leaf entries s i m).physSize = entries.length := by
          simp [IST.physSize_eq_length_physKeys, IST.physKeys_leaf]
        have hs1 := span_prank_le ks (entries.map Prod.fst)
        simp only [List.length_map] at hs1
        have hcl1 : Nat.clog 2 (ks.length + entries.length + 2) ≤ L :=
          Nat.clog_mono_right 2 (by omega)
        have hs1' : (prank ks (entries.map Prod.fst)).dag.span ≤ 20 * (L + 1) ^ 2 := by
          have hpow := Nat.pow_le_pow_left
            (show Nat.clog 2 (ks.length + entries.length + 2) + 1 ≤ L + 1 by omega) 2
          nlinarith
        have hs2 := Timed.span_pforMap_le (B := 1) le_rfl
          (entries.zip (prank ks (entries.map Prod.fst)).val)
          (fun er ↦ Timed.pure (er.1.1, er.1.2 && !(if h : 0 < er.2 ∧ er.2 ≤ ks.length then
            decide (ks[er.2 - 1]'(by omega) = er.1.1) else false)))
          (fun _ _ ↦ le_rfl)
        have hcl2 : Nat.clog 2 (entries.zip (prank ks (entries.map Prod.fst)).val).length ≤ L :=
          Nat.clog_mono_right 2 (by simp [List.length_zip]; omega)
        have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
        nlinarith
  | hnode first rest s i m ihf ihr =>
    cases keys with
    | nil =>
      rw [removePresentTimed_nil]
      simp only [Timed.pure_dag, ForkJoin.span_atomic]
      have : 1 ≤ (IST.node first rest s i m).height + 1 := Nat.succ_pos _
      nlinarith
    | cons khd ktl =>
      set ks := khd :: ktl
      by_cases hreb : p * (IST.node first rest s i m).initSize <
          q * ((IST.node first rest s i m).modCnt + ks.length)
      · rw [removePresentTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact hreb_bound _ ks hv hkeys
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [removePresentTimed_cons_node H p q approxPos first rest s i m khd ktl hno]
        simp only [ForkJoin.span_seq]
        set N := (IST.node first rest s i m).physSize
        set Ht := (IST.node first rest s i m).height
        set L := Nat.clog 2 (N + ks.length + 2)
        set B := 130 * (L + 1) ^ 2 + 30
        have hB_def : B = 130 * (L + 1) ^ 2 + 30 := rfl
        have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
        have hpw_rep : (rest.map Prod.fst).Pairwise (· < ·) := by
          have h1 := hv.pairwise_repKeys
          simp only [IST.repKeys_node] at h1
          exact h1
        set rep := rest.map Prod.fst
        have hrep_le : rep.length ≤ N := by
          have h1 := (IST.node first rest s i m).repKeys_sublist_physKeys.length_le
          simpa [rep, List.map_map, IST.physSize_eq_length_physKeys, N] using h1
        have hloc_sp := span_batchLocateTimed_le approxPos hpw_rep ks
        have hcl_loc : Nat.clog 2 (rep.length + ks.length + 2) ≤ L :=
          Nat.clog_mono_right 2 (by omega)
        have hloc_sp' : (batchLocateTimed approxPos rep ks).dag.span ≤ 25 * (L + 1) ^ 2 :=
          le_trans hloc_sp (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (by omega) 2))
        set tagged := ks.zip (batchLocateTimed approxPos rep ks).val
        have htagged_le : tagged.length ≤ ks.length := by simp [tagged, List.length_zip]
        have hf1_sp := span_filterTimed_le tagged (updRepHit rest)
        have hf2_sp := span_filterTimed_le tagged (fun xr ↦ !updRepHit rest xr)
        have hcl_t : Nat.clog 2 tagged.length ≤ L := Nat.clog_mono_right 2 (by omega)
        set hits := (filterTimed tagged (updRepHit rest)).val
        have hhits_le : hits.length ≤ ks.length := by
          rw [show hits = tagged.filter (updRepHit rest) from filterTimed_val _ _]
          exact le_trans (List.length_filter_le _ _) htagged_le
        set miss := (filterTimed tagged fun xr ↦ !updRepHit rest xr).val
        have hmiss_le : miss.length ≤ ks.length := by
          rw [show miss = tagged.filter (fun xr ↦ !updRepHit rest xr) from filterTimed_val _ _]
          exact le_trans (List.length_filter_le _ _) htagged_le
        have hsp_sp := span_splitRunsTimed_le (miss.map fun xr ↦ (xr.2, xr.1))
        rw [List.length_map] at hsp_sp
        have hcl_m : Nat.clog 2 miss.length ≤ L := Nat.clog_mono_right 2 (by omega)
        set runs := (splitRunsTimed (miss.map fun xr ↦ (xr.2, xr.1))).val
        have hruns_eq : runs = groupRuns (miss.map fun xr ↦ (xr.2, xr.1)) := splitRunsTimed_val _
        have hruns_len : runs.length ≤ miss.length := by
          rw [hruns_eq]
          simpa [List.length_map] using groupRuns_length_le (miss.map fun xr ↦ (xr.2, xr.1))
        have hcl_r : Nat.clog 2 runs.length ≤ L := Nat.clog_mono_right 2 (by omega)
        have hwh_sp := ForkJoin.span_pfor_le_of_forall (B := 1) le_rfl
          (fun (_ : Fin hits.length) ↦ ForkJoin.atomic) (fun _ ↦ le_rfl)
        have hcl_h : Nat.clog 2 hits.length ≤ L := Nat.clog_mono_right 2 (by omega)
        have hwc_sp := ForkJoin.span_pfor_le_of_forall (B := 1) le_rfl
          (fun (_ : Fin runs.length) ↦ ForkJoin.atomic) (fun _ ↦ le_rfl)
        have hH_pos : 1 ≤ Ht := by
          have : first.height < Ht := IST.height_child_lt (by simp)
          omega
        have hHB_pos : 1 ≤ Ht * B := Nat.mul_pos hH_pos (by omega)
        have hloc_val := batchLocateTimed_val approxPos hpw_rep hkeys
        have htagged_eq : tagged = ks.map fun x ↦ (x, elemRank rep x) := by
          rw [show tagged = ks.zip (ks.map (elemRank rep)) by rw [← hloc_val]]
          exact zip_map_eq_map_pair ks (elemRank rep)
        have hmiss_keys_sub : (miss.map Prod.fst).Sublist ks := by
          have h1 : miss.Sublist tagged := by
            rw [show miss = tagged.filter (fun xr ↦ !updRepHit rest xr) from filterTimed_val _ _]
            exact List.filter_sublist
          have h2 := h1.map Prod.fst
          have h3 : tagged.map Prod.fst = ks := by
            rw [htagged_eq, List.map_map]; exact List.map_id'' (fun _ ↦ rfl) ks
          rwa [h3] at h2
        set recList := runs.map fun rs ↦
          (rs.1, removePresentTimed H p q approxPos (childAt first rest rs.1) rs.2)
        have hrec_each : ∀ d ∈ recList.map (fun p ↦ p.2.dag), d.span ≤ Ht * B := by
          intro d hd
          simp only [recList, List.map_map, Function.comp_def, List.mem_map] at hd
          rcases hd with ⟨rs, hrs, rfl⟩
          have hsub : rs.2.Sublist ks := run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)
          have hpw_sub := hkeys.sublist hsub
          have hch_mem := childAt_mem_children first rest s i m rs.1
          have hch_v := hv.child_valid hch_mem
          have hch_h : (childAt first rest rs.1).height < Ht := IST.height_child_lt hch_mem
          have hch_ps : (childAt first rest rs.1).physSize ≤ N := by
            rw [show N = first.physSize + rest.length + (rest.map fun e ↦ e.2.2.physSize).sum from
              IST.physSize_node first rest s i m]
            cases hr_eq : rs.1 with
            | zero => rw [childAt_zero]; omega
            | succ j =>
              rw [childAt_succ]
              split_ifs with hj
              · have hsum : (rest[j]'hj).2.2.physSize ≤ (rest.map fun e ↦ e.2.2.physSize).sum :=
                  List.le_sum_of_mem (List.mem_map.mpr ⟨rest[j]'hj, List.getElem_mem hj, rfl⟩)
                omega
              · omega
          have hsub_len : rs.2.length ≤ ks.length := hsub.length_le
          have hcl_sub : Nat.clog 2 ((childAt first rest rs.1).physSize + rs.2.length + 2) ≤ L :=
            Nat.clog_mono_right 2 (by omega)
          have hB_sub :
              130 * (Nat.clog 2 ((childAt first rest rs.1).physSize + rs.2.length + 2) + 1) ^ 2 +
                30 ≤ B := by
            have hpow := Nat.pow_le_pow_left
              (show Nat.clog 2 ((childAt first rest rs.1).physSize + rs.2.length + 2) + 1 ≤ L + 1
                by omega) 2
            omega
          have hih : (removePresentTimed H p q approxPos (childAt first rest rs.1) rs.2).dag.span ≤
              ((childAt first rest rs.1).height + 1) *
                (130 * (Nat.clog 2 ((childAt first rest rs.1).physSize + rs.2.length + 2) + 1) ^ 2 +
                  30) := by
            cases hr_eq : rs.1 with
            | zero =>
              rw [hr_eq, childAt_zero] at hch_v
              rw [childAt_zero]
              exact ihf hch_v hpw_sub
            | succ j =>
              rw [hr_eq, childAt_succ] at hch_v
              rw [childAt_succ]
              split_ifs at hch_v ⊢ with hj
              · exact ihr (rest[j]'hj) (List.getElem_mem hj) hch_v hpw_sub
              · exact ihf hch_v hpw_sub
          exact le_trans hih (Nat.mul_le_mul (by omega) hB_sub)
        have hpfor := ForkJoin.span_pforList_le_of_forall (B := Ht * B) hHB_pos _ hrec_each
        have hrec_len : (recList.map fun p ↦ p.2.dag).length = runs.length := by
          simp [recList]
        rw [hrec_len] at hpfor
        have hloc_tot :
            (batchLocateTimed approxPos rep ks).dag.span +
              (filterTimed tagged (updRepHit rest)).dag.span +
              (filterTimed tagged fun xr ↦ !updRepHit rest xr).dag.span +
              (splitRunsTimed (miss.map fun xr ↦ (xr.2, xr.1))).dag.span +
              2 * Nat.clog 2 runs.length +
              (ForkJoin.pfor fun (_ : Fin hits.length) ↦ ForkJoin.atomic).span +
              (ForkJoin.pfor fun (_ : Fin runs.length) ↦ ForkJoin.atomic).span ≤ B := by
          omega
        have hmul : Ht * B + B = (Ht + 1) * B := by ring
        change (batchLocateTimed approxPos rep ks).dag.span +
          ((filterTimed tagged (updRepHit rest)).dag.span +
            ((filterTimed tagged fun xr ↦ !updRepHit rest xr).dag.span +
              ((splitRunsTimed (miss.map fun xr ↦ (xr.2, xr.1))).dag.span +
                ((ForkJoin.pforList (recList.map fun p ↦ p.2.dag)).span +
                  ((ForkJoin.pfor fun (_ : Fin hits.length) ↦ ForkJoin.atomic).span +
                    (ForkJoin.pfor fun (_ : Fin runs.length) ↦ ForkJoin.atomic).span))))) ≤
          (Ht + 1) * B
        omega

/-! ### Top-Level `RemoveBatched` and `ParallelBatchedSet` Instance (Sections 2.2 & 6) -/

/-- Parallel-batched `RemoveBatched` (`main.tex:614-642, 684-703`):
filters out keys absent from `t` via `containsBatchedTimed` and `filterTimed`, then calls
`removePresentTimed`. -/
def removeBatchedTimed {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (t : IST K) (keys : List K) : Timed (IST K) :=
  let containsT := containsBatchedTimed approxPos t keys
  let filtT := filterTimed (keys.zip containsT.val) Prod.snd
  let presKeys := filtT.val.map Prod.fst
  let remT := removePresentTimed H p q approxPos t presKeys
  ⟨remT.val, .seq containsT.dag (.seq filtT.dag remT.dag)⟩

/-- Functional correctness and `IsMaintained` preservation of `removeBatchedTimed`
(`main.tex:152, 621-633`). -/
theorem removeBatchedTimed_spec {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (approxPos : List K → K → ℕ)
    {t : IST K} (hm : IsMaintained H p q t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    IsMaintained H p q (removeBatchedTimed H p q approxPos t keys).val ∧
      (removeBatchedTimed H p q approxPos t keys).val.liveSet = t.liveSet \ keys.toFinset := by
  unfold removeBatchedTimed
  dsimp only
  have hcb := containsBatchedTimed_val approxPos hm.valid hkeys
  rw [hcb, filterTimed_val, zip_map_eq_map_pair]
  set presKeys := ((keys.map fun x ↦ (x, decide (x ∈ t.liveKeys))).filter Prod.snd).map Prod.fst
  have hpk_eq : presKeys = keys.filter fun x ↦ decide (x ∈ t.liveKeys) := by
    simp only [presKeys]
    clear hkeys hm hcb
    induction keys with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons]
      cases decide (a ∈ t.liveKeys) <;> simp [ih]
  have hpk_pw : presKeys.Pairwise (· < ·) := by
    rw [hpk_eq]; exact hkeys.sublist List.filter_sublist
  have hpk_sub : ∀ x ∈ presKeys, x ∈ t.liveKeys := by
    intro x hx
    rw [hpk_eq, List.mem_filter] at hx
    simpa using hx.2
  have hrem := removePresentTimed_spec hH approxPos hm hpk_pw hpk_sub
  refine ⟨hrem.1, ?_⟩
  ext x
  rw [IST.mem_liveSet, hrem.2.1, Finset.mem_sdiff, IST.mem_liveSet, List.mem_toFinset, hpk_eq,
    List.mem_filter]
  by_cases hxl : x ∈ t.liveKeys <;> simp [hxl]

/-- Amortized sequential-matching work bound for `removeBatchedTimed` (`main.tex:832`):
with `Φ(t) = potentialCoeff p q * t.potential`,
`work + Φ(t') ≤ Φ(t) + (330 * H + 480 + 2 * potentialCoeff p q) * ∑ seqSearchWork + 10`. -/
theorem work_removeBatchedTimed_le {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (hp : 0 < p) (hpq : p < q)
    (approxPos : List K → K → ℕ) (nodeCost : List K → K → ℕ)
    (hcost : ∀ rep x, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x)
    {t : IST K} (hm : IsMaintained H p q t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    let γ := potentialCoeff p q
    (removeBatchedTimed H p q approxPos t keys).dag.work +
        γ * (removeBatchedTimed H p q approxPos t keys).val.potential ≤
      γ * t.potential +
        (330 * H + 480 + 2 * γ) * (keys.map (seqSearchWork nodeCost t)).sum + 10 := by
  intro γ
  unfold removeBatchedTimed
  simp only [ForkJoin.work_seq]
  have hcb_w := work_containsBatchedTimed_le approxPos nodeCost hcost hm.valid hkeys
  have hcb_v := containsBatchedTimed_val approxPos hm.valid hkeys
  have hfilt_w := work_filterTimed_le
    (keys.zip (containsBatchedTimed approxPos t keys).val) Prod.snd
  have hzip_le : (keys.zip (containsBatchedTimed approxPos t keys).val).length ≤ keys.length := by
    simp [List.length_zip]
  set presKeys := ((filterTimed (keys.zip (containsBatchedTimed approxPos t keys).val)
    Prod.snd).val).map Prod.fst
  have hpk_eq : presKeys = keys.filter fun x ↦ decide (x ∈ t.liveKeys) := by
    simp only [presKeys, filterTimed_val, hcb_v, zip_map_eq_map_pair]
    clear hkeys hm hcb_w hcb_v hfilt_w hzip_le
    induction keys with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons]
      cases decide (a ∈ t.liveKeys) <;> simp [ih]
  have hpk_sub : presKeys.Sublist keys := by rw [hpk_eq]; exact List.filter_sublist
  have hpk_pw : presKeys.Pairwise (· < ·) := hkeys.sublist hpk_sub
  have hpk_in : ∀ x ∈ presKeys, x ∈ t.liveKeys := by
    intro x hx; rw [hpk_eq, List.mem_filter] at hx; simpa using hx.2
  have hsum_sub : (presKeys.map (seqSearchWork nodeCost t)).sum ≤
      (keys.map (seqSearchWork nodeCost t)).sum := sum_map_sublist_le hpk_sub _
  have hlen_le := length_le_sum_seqSearchWork nodeCost t keys
  by_cases hne : presKeys = []
  · rw [hne, removePresentTimed_nil]
    simp only [Timed.pure_val, Timed.pure_dag, ForkJoin.work_atomic]
    nlinarith
  · have hrem_w := work_removePresentTimed_le_nonempty hH hp hpq approxPos nodeCost hcost
      hm hpk_pw hpk_in hne
    nlinarith

/-- Polylogarithmic span bound for `removeBatchedTimed` (`main.tex:832, 836`):
`span ≤ (t.height + 1) * (190 * (clog₂(t.physSize + |keys| + 2) + 1)^2 + 60)`. -/
theorem span_removeBatchedTimed_le {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (approxPos : List K → K → ℕ)
    {t : IST K} (hv : IsValidIST t) {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    (removeBatchedTimed H p q approxPos t keys).dag.span ≤
      (t.height + 1) * (190 * (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 + 60) := by
  unfold removeBatchedTimed
  simp only [ForkJoin.span_seq]
  have hcb_s := span_containsBatchedTimed_le approxPos hv hkeys
  have hcb_v := containsBatchedTimed_val approxPos hv hkeys
  have hfilt_s := span_filterTimed_le
    (keys.zip (containsBatchedTimed approxPos t keys).val) Prod.snd
  set presKeys := ((filterTimed (keys.zip (containsBatchedTimed approxPos t keys).val)
    Prod.snd).val).map Prod.fst
  have hpk_eq : presKeys = keys.filter fun x ↦ decide (x ∈ t.liveKeys) := by
    simp only [presKeys, filterTimed_val, hcb_v, zip_map_eq_map_pair]
    clear hkeys hv hcb_s hcb_v hfilt_s
    induction keys with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons]
      cases decide (a ∈ t.liveKeys) <;> simp [ih]
  have hpk_sub : presKeys.Sublist keys := by rw [hpk_eq]; exact List.filter_sublist
  have hrem_s :=
    span_removePresentTimed_le (p := p) (q := q) hH approxPos hv (hkeys.sublist hpk_sub)
  set L := Nat.clog 2 (t.physSize + keys.length + 2)
  have hcl_z : Nat.clog 2 (keys.zip (containsBatchedTimed approxPos t keys).val).length ≤ L :=
    Nat.clog_mono_right 2 (by simp [List.length_zip]; omega)
  have hcl_pk : Nat.clog 2 (t.physSize + presKeys.length + 2) ≤ L :=
    Nat.clog_mono_right 2 (by have := hpk_sub.length_le; omega)
  have hrem_s' : (removePresentTimed H p q approxPos t presKeys).dag.span ≤
      (t.height + 1) * (130 * (L + 1) ^ 2 + 30) :=
    le_trans hrem_s (Nat.mul_le_mul_left _ (by
      have hpow := Nat.pow_le_pow_left (show
        Nat.clog 2 (t.physSize + presKeys.length + 2) + 1 ≤ L + 1 by omega) 2
      omega))
  have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
  have hht : 1 ≤ t.height + 1 := Nat.succ_pos _
  have hf_mul : 8 * L + 4 ≤ (t.height + 1) * (10 * (L + 1) ^ 2 + 10) := by
    have h1 : 8 * L + 4 ≤ 10 * (L + 1) ^ 2 + 10 := by nlinarith
    have h2 := Nat.mul_le_mul_right (10 * (L + 1) ^ 2 + 10) hht
    nlinarith
  nlinarith

/-- Definition 2 (`main.tex:159-161`): maintained parallel-batched ISTs (`3 ≤ H`, `p < q`)
implement `ParallelBatchedSet K (IST K)` with representation invariant `IsMaintained H p q` and
abstract set `IST.liveSet`. -/
def istParallelBatchedSet {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (approxPos : List K → K → ℕ) :
    ParallelBatchedSet K (IST K) where
  inv := IsMaintained H p q
  model := IST.liveSet
  containsBatched := containsBatchedTimed approxPos
  insertBatched := insertBatchedTimed H p q approxPos
  removeBatched := removeBatchedTimed H p q approxPos
  containsBatched_spec d ks hm hks := by
    rw [containsBatchedTimed_val approxPos hm.valid hks, batchedSetStep_contains_snd]
    exact List.map_congr_left fun x _ ↦ by simp [IST.mem_liveSet]
  insertBatched_spec d ks hm hks := insertBatchedTimed_spec hH approxPos hm hks
  removeBatched_spec d ks hm hks := removeBatchedTimed_spec hH approxPos hm hks

end

end Papers.arxiv_2306_13785
