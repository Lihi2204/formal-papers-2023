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
# Parallel-Batched `Insert` with Revival, Rebuilding, and Amortized Analysis (Sections 5–7)

This module formalizes `InsertBatched` (Section 5, `main.tex:580-613`), logical key revival
(Section 6, `main.tex:644-666`), and amortized subtree rebuilding (Section 7.1, `main.tex:684-703`)
for Kokorin, Aksenov, and Martsenyuk, *Parallel-batched Interpolation Search Tree*
(`arXiv:2306.13785`):

- `insertNewTimed`: recursive parallel insertion of strictly sorted keys disjoint from `t.liveKeys`,
  reviving logically deleted keys in `Rep` or leaf entries and triggering `rebuildWithInsertTimed`
  whenever `q * (t.modCnt + |keys|) > p * t.initSize`.
- `insertBatchedTimed`: top-level `InsertBatched` filtering already-present keys via
  `containsBatchedTimed` + `filterTimed`, then calling `insertNewTimed`.
- Full verification under standard Lean axioms:
  - exact set semantics `liveSet = t.liveSet ∪ keys.toFinset`,
  - preservation of `IsMaintained H p q` (`3 ≤ H`, `0 < p < q`),
  - amortized sequential-matching work bound using potential `Φ(t) = 160 * (q + p) * t.potential`,
  - polylogarithmic span `O((t.height + 1) * log^2(t.physSize + |keys| + 2))`.
-/

namespace Papers.arxiv_2306_13785

public section

/-! ### Parallel-Batched Insertion of New Keys (Sections 5, 6, 7.1) -/

/-- Recursive parallel insertion of a strictly sorted batch `keys` disjoint from `t.liveKeys`
(`main.tex:580-613, 644-666, 684-703`).
Triggers `rebuildWithInsertTimed` whenever `q * (t.modCnt + keys.length) > p * t.initSize`;
otherwise revives logically deleted keys in leaves or `Rep` arrays and recurses in parallel on
non-empty child runs. -/
def insertNewTimed {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (t : IST K) (keys : List K) : Timed (IST K) :=
  if keys.isEmpty then
    Timed.pure t
  else if p * t.initSize < q * (t.modCnt + keys.length) then
    rebuildWithInsertTimed H t keys
  else
    match t with
    | .leaf entries s i m =>
      let newPhysT := pmerge (entries.map Prod.fst) keys
      let oldLiveT := filterTimed entries Prod.snd
      let newLiveT := pmerge (oldLiveT.val.map Prod.fst) keys
      let ranksLiveT := prank newLiveT.val newPhysT.val
      let buildLeafT := Timed.pforMap (newPhysT.val.zip ranksLiveT.val) fun (y, r) ↦
        Timed.pure (y, if h : 0 < r ∧ r ≤ newLiveT.val.length then
          decide (newLiveT.val[r - 1]'(by omega) = y) else false)
      ⟨.leaf buildLeafT.val (s + keys.length) i (m + keys.length),
        .seq newPhysT.dag (.seq oldLiveT.dag (.seq newLiveT.dag
          (.seq ranksLiveT.dag buildLeafT.dag)))⟩
    | .node first rest s i m =>
      let rep := rest.map Prod.fst
      let ranksT := batchLocateTimed approxPos rep keys
      let tagged := keys.zip ranksT.val
      let hitsT := filterTimed tagged (updRepHit rest)
      let missT := filterTimed tagged (fun xr ↦ !updRepHit rest xr)
      let runsT := splitRunsTimed (missT.val.map fun xr ↦ (xr.2, xr.1))
      let recList : List (ℕ × Timed (IST K)) :=
        runsT.val.map fun rs ↦
          (rs.1, insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2)
      let parDag := ForkJoin.pforList (recList.map fun p ↦ p.2.dag)
      let writeHitsDag := ForkJoin.pfor (fun (_ : Fin hitsT.val.length) ↦ .atomic)
      let writeChildrenDag := ForkJoin.pfor (fun (_ : Fin runsT.val.length) ↦ .atomic)
      let updates := recList.map fun p ↦ (p.1, p.2.val)
      let first' := lookupChild updates 0 first
      let rest' := updateRest rest (hitsT.val.map Prod.snd) true updates
      ⟨.node first' rest' (s + keys.length) i (m + keys.length),
        .seq ranksT.dag (.seq hitsT.dag (.seq missT.dag (.seq runsT.dag
          (.seq parDag (.seq writeHitsDag writeChildrenDag)))))⟩
termination_by t.height
decreasing_by
  exact IST.height_child_lt (childAt_mem_children first rest _ _ _ rs.1)

private theorem insertNewTimed_nil {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (t : IST K) :
    insertNewTimed H p q approxPos t [] = Timed.pure t := by
  unfold insertNewTimed; rfl

private theorem insertNewTimed_cons_rebuild {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (t : IST K) (khd : K) (ktl : List K)
    (hreb : p * t.initSize < q * (t.modCnt + (khd :: ktl).length)) :
    insertNewTimed H p q approxPos t (khd :: ktl) = rebuildWithInsertTimed H t (khd :: ktl) := by
  conv_lhs => unfold insertNewTimed
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hreb]

private theorem insertNewTimed_cons_leaf {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (entries : List (K × Bool)) (s i m : ℕ)
    (khd : K) (ktl : List K)
    (hno : ¬ (p * i < q * (m + (khd :: ktl).length))) :
    insertNewTimed H p q approxPos (.leaf entries s i m) (khd :: ktl) =
      let ks := khd :: ktl
      let newPhysT := pmerge (entries.map Prod.fst) ks
      let oldLiveT := filterTimed entries Prod.snd
      let newLiveT := pmerge (oldLiveT.val.map Prod.fst) ks
      let ranksLiveT := prank newLiveT.val newPhysT.val
      let buildLeafT := Timed.pforMap (newPhysT.val.zip ranksLiveT.val) fun (y, r) ↦
        Timed.pure (y, if h : 0 < r ∧ r ≤ newLiveT.val.length then
          decide (newLiveT.val[r - 1]'(by omega) = y) else false)
      ⟨.leaf buildLeafT.val (s + ks.length) i (m + ks.length),
        .seq newPhysT.dag (.seq oldLiveT.dag (.seq newLiveT.dag
          (.seq ranksLiveT.dag buildLeafT.dag)))⟩ := by
  conv_lhs => unfold insertNewTimed
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, IST.initSize_leaf,
    IST.modCnt_leaf, hno]

private theorem insertNewTimed_cons_node {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (first : IST K) (rest : List (K × Bool × IST K)) (s i m : ℕ)
    (khd : K) (ktl : List K)
    (hno : ¬ (p * i < q * (m + (khd :: ktl).length))) :
    insertNewTimed H p q approxPos (.node first rest s i m) (khd :: ktl) =
      let ks := khd :: ktl
      let rep := rest.map Prod.fst
      let ranksT := batchLocateTimed approxPos rep ks
      let tagged := ks.zip ranksT.val
      let hitsT := filterTimed tagged (updRepHit rest)
      let missT := filterTimed tagged (fun xr ↦ !updRepHit rest xr)
      let runsT := splitRunsTimed (missT.val.map fun xr ↦ (xr.2, xr.1))
      let recList : List (ℕ × Timed (IST K)) :=
        runsT.val.map fun rs ↦
          (rs.1, insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2)
      let parDag := ForkJoin.pforList (recList.map fun p ↦ p.2.dag)
      let writeHitsDag := ForkJoin.pfor (fun (_ : Fin hitsT.val.length) ↦ .atomic)
      let writeChildrenDag := ForkJoin.pfor (fun (_ : Fin runsT.val.length) ↦ .atomic)
      let updates := recList.map fun p ↦ (p.1, p.2.val)
      let first' := lookupChild updates 0 first
      let rest' := updateRest rest (hitsT.val.map Prod.snd) true updates
      ⟨.node first' rest' (s + ks.length) i (m + ks.length),
        .seq ranksT.dag (.seq hitsT.dag (.seq missT.dag (.seq runsT.dag
          (.seq parDag (.seq writeHitsDag writeChildrenDag)))))⟩ := by
  conv_lhs => unfold insertNewTimed
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    IST.initSize_node, IST.modCnt_node, hno]

private theorem rebuildWithInsert_branch {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) {t : IST K} (hm : IsMaintained H p q t)
    {ks : List K} (hkeys : ks.Pairwise (· < ·)) :
    let t' := (rebuildWithInsertTimed H t ks).val
    IsMaintained H p q t' ∧
      (∀ x, x ∈ t'.liveKeys ↔ x ∈ t.liveKeys ∨ x ∈ ks) ∧
      (∀ x, x ∈ t'.physKeys → x ∈ t.physKeys ∨ x ∈ ks) ∧
      t'.physSize ≤ t.physSize + ks.length ∧
      t'.initSize + t'.modCnt ≤ t.initSize + t.modCnt + ks.length := by
  have hr := rebuildWithInsertTimed_spec hH hm.valid hkeys
  set t' := (rebuildWithInsertTimed H t ks).val
  have hm' : IsMaintained H p q t' := hr.2.2.1.isMaintained hH
  have hall : t'.AllLive := hr.2.2.1.allLive
  have hphys_eq : t'.physKeys = t'.liveKeys := (IST.liveKeys_eq_physKeys_of_allLive hall).symm
  have hphys_sub : ∀ x, x ∈ t'.physKeys → x ∈ t.physKeys ∨ x ∈ ks := by
    intro x hx
    rw [hphys_eq, hr.1] at hx
    rcases hx with hl | hk
    · exact Or.inl (t.liveKeys_sublist_physKeys.subset hl)
    · exact Or.inr hk
  have hlive_sz : t'.liveSize ≤ t.liveSize + ks.length := by
    have hcard : t'.liveSet.card = t'.liveSize := by
      simp only [IST.liveSet_eq_toFinset, IST.liveSize_eq_length_liveKeys]
      exact List.toFinset_card_of_nodup (nodup_of_pairwise_lt hm'.valid.pairwise_liveKeys)
    rw [← hcard, hr.2.1]
    calc (t.liveSet ∪ ks.toFinset).card
        ≤ t.liveSet.card + ks.toFinset.card := Finset.card_union_le _ _
      _ ≤ t.liveSize + ks.length :=
          Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
  have hphys_le : t'.physSize ≤ t.physSize + ks.length := by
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
invariants for `insertNewTimed`. -/
theorem insertNewTimed_spec {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (approxPos : List K → K → ℕ)
    {t : IST K} (hm : IsMaintained H p q t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·))
    (hdisj : ∀ x ∈ keys, x ∉ t.liveKeys) :
    let t' := (insertNewTimed H p q approxPos t keys).val
    IsMaintained H p q t' ∧
      (∀ x, x ∈ t'.liveKeys ↔ x ∈ t.liveKeys ∨ x ∈ keys) ∧
      (∀ x, x ∈ t'.physKeys → x ∈ t.physKeys ∨ x ∈ keys) ∧
      t'.physSize ≤ t.physSize + keys.length ∧
      t'.initSize + t'.modCnt ≤ t.initSize + t.modCnt + keys.length := by
  induction t using IST.induction generalizing keys with
  | hleaf entries s i m =>
    cases keys with
    | nil =>
      rw [insertNewTimed_nil]
      refine ⟨hm, fun x ↦ by simp, fun x hx ↦ Or.inl hx, by simp, by simp⟩
    | cons khd ktl =>
      set ks := khd :: ktl
      by_cases hreb : p * (IST.leaf entries s i m).initSize <
          q * ((IST.leaf entries s i m).modCnt + ks.length)
      · rw [insertNewTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact rebuildWithInsert_branch hH hm hkeys
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [insertNewTimed_cons_leaf H p q approxPos entries s i m khd ktl hno]
        dsimp only
        have hv := hm.valid
        have hpw_ent : (entries.map Prod.fst).Pairwise (· < ·) := by
          simpa [IST.physKeys_leaf] using hv.pairwise_physKeys
        have hpm_phys := pmerge_spec hpw_ent hkeys
        have hold_live_eq : ((filterTimed entries Prod.snd).val.map Prod.fst) =
            (IST.leaf entries s i m).liveKeys := by
          rw [filterTimed_val, IST.liveKeys_leaf]
        have hpw_old_live : ((filterTimed entries Prod.snd).val.map Prod.fst).Pairwise (· < ·) := by
          rw [hold_live_eq]; exact hv.pairwise_liveKeys
        have hpm_live := pmerge_spec hpw_old_live hkeys
        set newPhys := (pmerge (entries.map Prod.fst) ks).val
        set newLive := (pmerge ((filterTimed entries Prod.snd).val.map Prod.fst) ks).val
        set ranksLive := (prank newLive newPhys).val
        have hranks_eq : ranksLive = newPhys.map (elemRank newLive) :=
          prank_spec hpm_live.1 hpm_phys.1
        set entries' := (Timed.pforMap (newPhys.zip ranksLive) fun (y, r) ↦
          Timed.pure (y, if h : 0 < r ∧ r ≤ newLive.length then
            decide (newLive[r - 1]'(by omega) = y) else false)).val
        have hentries'_eq : entries' = newPhys.map fun y ↦ (y, decide (y ∈ newLive)) := by
          rw [show entries' = _ from Timed.pforMap_val _ _, hranks_eq,
            zip_map_eq_map_pair newPhys (elemRank newLive), List.map_map]
          refine List.map_congr_left fun y _ ↦ ?_
          simp only [Function.comp_apply, Timed.pure_val, Prod.mk.injEq, true_and]
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_eq, mem_iff_elemRank hpm_live.1 y]
          have hrle := elemRank_le_length newLive y
          by_cases hpos : 0 < elemRank newLive y
          · simp [hpos, hrle]
          · simp [hpos]
        have hphys'_eq : (IST.leaf entries' (s + ks.length) i (m + ks.length)).physKeys =
            newPhys := by
          rw [IST.physKeys_leaf, hentries'_eq, List.map_map]
          exact List.map_id'' (fun _ ↦ rfl) newPhys
        have hlive'_mem : ∀ x,
            x ∈ (IST.leaf entries' (s + ks.length) i (m + ks.length)).liveKeys ↔
              x ∈ (IST.leaf entries s i m).liveKeys ∨ x ∈ ks := by
          intro x
          rw [IST.liveKeys_leaf, hentries'_eq, List.mem_map]
          constructor
          · rintro ⟨⟨y, b⟩, hmem, rfl⟩
            rw [List.mem_filter] at hmem
            rcases List.mem_map.mp hmem.1 with ⟨z, _, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ((hpm_live.2 z).mp (of_decide_eq_true hmem.2)).imp
              (by rw [hold_live_eq]; exact id) id
          · intro hx
            have hx_nl : x ∈ newLive := (hpm_live.2 x).mpr (by rw [hold_live_eq]; exact hx)
            have hx_np : x ∈ newPhys := (hpm_phys.2 x).mpr <| by
              rcases hx with hl | hk
              · exact Or.inl <| by
                  have := (IST.leaf entries s i m).liveKeys_sublist_physKeys.subset hl
                  simpa [IST.physKeys_leaf] using this
              · exact Or.inr hk
            refine ⟨(x, true), ?_, rfl⟩
            rw [List.mem_filter]
            exact ⟨List.mem_map.mpr ⟨x, hx_np, by simp [hx_nl]⟩, rfl⟩
        have hpw_phys' : (IST.leaf entries' (s + ks.length) i (m + ks.length)).physKeys.Pairwise
            (· < ·) := by rw [hphys'_eq]; exact hpm_phys.1
        have hpw_live' : (IST.leaf entries' (s + ks.length) i (m + ks.length)).liveKeys.Pairwise
            (· < ·) := hpw_phys'.sublist (IST.liveKeys_sublist_physKeys _)
        have hlive_sz' : (IST.leaf entries' (s + ks.length) i (m + ks.length)).liveSize =
            s + ks.length := by
          have hcard1 : (IST.leaf entries' (s + ks.length) i (m + ks.length)).liveSize =
              (IST.leaf entries' (s + ks.length) i (m + ks.length)).liveSet.card :=
            (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hpw_live')).symm
          have hcard2 : (IST.leaf entries s i m).liveSize =
              (IST.leaf entries s i m).liveSet.card :=
            (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hv.pairwise_liveKeys)).symm
          have hcard3 : ks.length = ks.toFinset.card :=
            (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hkeys)).symm
          have hset_eq : (IST.leaf entries' (s + ks.length) i (m + ks.length)).liveSet =
              (IST.leaf entries s i m).liveSet ∪ ks.toFinset := by
            ext x; simp [IST.mem_liveSet, hlive'_mem]
          have hdisj_fs : Disjoint (IST.leaf entries s i m).liveSet ks.toFinset := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact hdisj x (List.mem_toFinset.mp hx2) ((IST.mem_liveSet _ x).mp hx1)
          have hs_eq : s = (IST.leaf entries s i m).liveSize := hv.sizeMatches.storedSize_eq
          rw [hcard1, hset_eq, Finset.card_union_of_disjoint hdisj_fs, ← hcard2, ← hcard3, ← hs_eq]
        have hv' : IsValidIST (.leaf entries' (s + ks.length) i (m + ks.length)) :=
          ⟨hpw_phys', IST.SizeMatches.leaf hlive_sz'.symm, IST.NonEmptyRep.leaf⟩
        have hphys_len' : newPhys.length ≤ entries.length + ks.length := by
          simpa using pmerge_length_le hpw_ent hkeys
        cases hm with
        | leaf _ _ hphys_old hlive_old hiH =>
          have hphys_old' : entries.length ≤ i + m := by
            simpa [IST.physSize_eq_length_physKeys, IST.physKeys_leaf] using hphys_old
          have hphys_sz' : (IST.leaf entries' (s + ks.length) i (m + ks.length)).physSize =
              newPhys.length := by simp [IST.physSize_eq_length_physKeys, hphys'_eq]
          have hm' : IsMaintained H p q (.leaf entries' (s + ks.length) i (m + ks.length)) :=
            IsMaintained.leaf hv' (by omega) (by omega) (by
              have hs_eq : s = (IST.leaf entries s i m).liveSize := hv.sizeMatches.storedSize_eq
              omega) hiH
          have hks_len : (khd :: ktl).length = ks.length := rfl
          refine ⟨hm', hlive'_mem, fun x hx ↦ ?_,
            by simp [IST.physSize_eq_length_physKeys, IST.physKeys_leaf, hks_len] at *; omega,
            by simp only [IST.initSize_leaf, IST.modCnt_leaf,
              hks_len]; omega⟩
          rw [hphys'_eq, hpm_phys.2] at hx
          simpa [IST.physKeys_leaf] using hx
  | hnode first rest s i m ihf ihr =>
    cases keys with
    | nil =>
      rw [insertNewTimed_nil]
      refine ⟨hm, fun x ↦ by simp, fun x hx ↦ Or.inl hx, by simp, by simp⟩
    | cons khd ktl =>
      set ks := khd :: ktl
      by_cases hreb : p * (IST.node first rest s i m).initSize <
          q * ((IST.node first rest s i m).modCnt + ks.length)
      · rw [insertNewTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact rebuildWithInsert_branch hH hm hkeys
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [insertNewTimed_cons_node H p q approxPos first rest s i m khd ktl hno]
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
              let c' := (insertNewTimed H p q approxPos c rs.2).val
              IsMaintained H p q c' ∧
                (∀ x, x ∈ c'.liveKeys ↔ x ∈ c.liveKeys ∨ x ∈ rs.2) ∧
                (∀ x, x ∈ c'.physKeys → x ∈ c.physKeys ∨ x ∈ rs.2) ∧
                c'.physSize ≤ c.physSize + rs.2.length ∧
                c'.initSize + c'.modCnt ≤ c.initSize + c.modCnt + rs.2.length := by
            intro rs hrs
            have hsub : rs.2.Sublist ks := run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)
            have hpw_sub : rs.2.Pairwise (· < ·) := hkeys.sublist hsub
            have hdisj_sub : ∀ x ∈ rs.2, x ∉ (childAt first rest rs.1).liveKeys := by
              intro x hx hxl
              rcases hrun_elem_miss rs hrs x hx with ⟨hrx, hmf_x⟩
              have hiff := miss_liveKeys_iff_child hv hmf_x
              rw [hrx] at hiff
              exact hdisj x (hsub.subset hx) (hiff.mpr hxl)
            cases hr_eq : rs.1 with
            | zero =>
              rw [hr_eq, childAt_zero] at hdisj_sub
              rw [childAt_zero]
              exact ihf hmf hpw_sub hdisj_sub
            | succ j =>
              rw [hr_eq, childAt_succ] at hdisj_sub
              rw [childAt_succ]
              split_ifs at hdisj_sub ⊢ with hj
              · exact ihr (rest[j]'hj) (List.getElem_mem hj)
                  (hmr _ (List.getElem_mem hj)) hpw_sub hdisj_sub
              · exact ihf hmf hpw_sub hdisj_sub
          set updates : List (ℕ × IST K) :=
            (runs.map fun rs ↦
              (rs.1, insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2)).map
                fun p ↦ (p.1, p.2.val)
          have hupd_eq : updates = runs.map fun rs ↦
              (rs.1, (insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2).val) := by
            simp [updates, List.map_map]
          have hupd_nd : (updates.map Prod.fst).Nodup := by
            rw [hupd_eq, List.map_map]; exact hruns_nd
          have hupd_bnd : ∀ p ∈ updates, p.1 ≤ rest.length := by
            intro p hp
            rw [hupd_eq, List.mem_map] at hp
            rcases hp with ⟨rs, hrs, rfl⟩
            exact hruns_bnd rs hrs
          set first' := lookupChild updates 0 first
          set rest' := updateRest rest (hits.map Prod.snd) true updates
          have hfeq : first' = lookupChild updates 0 first := rfl
          have hreq : rest' = updateRest rest (hits.map Prod.snd) true updates := rfl
          have hchild_prop : ∀ r (hr : r ≤ rest.length),
              let c := childAt first rest r
              let c' := lookupChild updates r c
              IsMaintained H p q c' ∧
                (∀ x ∈ c'.physKeys, x ∈ c.physKeys ∨
                  ∃ rs ∈ runs, rs.1 = r ∧ x ∈ rs.2) ∧
                c'.initSize + c'.modCnt ≤ c.initSize + c.modCnt + ks.length ∧
                (∀ x, (∃ rs ∈ runs, rs.1 = r ∧ x ∈ rs.2) → x ∈ c'.liveKeys) ∧
                (∀ x, (∀ rs ∈ runs, rs.1 = r → x ∉ rs.2) → (x ∈ c'.liveKeys ↔ x ∈ c.liveKeys)) := by
            intro r hr
            have hcm : IsMaintained H p q (childAt first rest r) := by
              cases r with
              | zero => rw [childAt_zero]; exact hmf
              | succ j =>
                rw [childAt_succ_of_lt _ _ (by omega)]
                exact hmr _ (List.getElem_mem (by omega))
            by_cases hex : ∃ rs ∈ runs, rs.1 = r
            · rcases hex with ⟨rs, hrs, rfl⟩
              have hmem_u : (rs.1, (insertNewTimed H p q approxPos
                  (childAt first rest rs.1) rs.2).val) ∈ updates := by
                rw [hupd_eq]; exact List.mem_map.mpr ⟨rs, hrs, rfl⟩
              have hlu : lookupChild updates rs.1 (childAt first rest rs.1) =
                  (insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2).val :=
                lookupChild_eq_of_mem hupd_nd hmem_u _
              have hih := hrun_ih rs hrs
              have hsub_len : rs.2.length ≤ ks.length :=
                (run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)).length_le
              dsimp only
              rw [hlu]
              refine ⟨hih.1, fun x hx ↦ ?_, by omega, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
              · rcases hih.2.2.1 x hx with hc | hxk
                · exact Or.inl hc
                · exact Or.inr ⟨rs, hrs, rfl, hxk⟩
              · rcases hx with ⟨rs', hrs', htag, hxm⟩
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
                subst heq_rs
                exact (hih.2.1 x).mpr (Or.inr hxm)
              · rw [hih.2.1 x]
                have hnot : x ∉ rs.2 := hx rs hrs rfl
                simp [hnot]
            · have hnot_u : ∀ p ∈ updates, p.1 ≠ r := by
                intro p hp heq
                rw [hupd_eq, List.mem_map] at hp
                rcases hp with ⟨rs, hrs, rfl⟩
                exact hex ⟨rs, hrs, heq⟩
              have hlu : lookupChild updates r (childAt first rest r) = childAt first rest r :=
                lookupChild_eq_default hnot_u _
              dsimp only
              rw [hlu]
              refine ⟨hcm, fun x hx ↦ Or.inl hx, by omega,
                fun x ⟨rs, hrs, htag, _⟩ ↦ False.elim (hex ⟨rs, hrs, htag⟩),
                fun _ _ ↦ Iff.rfl⟩
          have hfirst'_prop := hchild_prop 0 (Nat.zero_le _)
          dsimp only at hfirst'_prop
          rw [childAt_zero, ← hfeq] at hfirst'_prop
          have hrest'_ne : rest' ≠ [] := by
            intro h; apply hne_rest
            exact List.eq_nil_of_length_eq_zero (by
              have := updateRest_length rest (hits.map Prod.snd) true updates
              rw [← hreq, h] at this; exact this.symm)
          have hfirst'_lt : ∀ x ∈ first'.physKeys,
              x < (rest'[0]'(List.length_pos_of_ne_nil hrest'_ne)).1 := by
            intro x hx
            have h0 : 0 < rest.length := List.length_pos_of_ne_nil hne_rest
            have hr0 : (rest'[0]'(List.length_pos_of_ne_nil hrest'_ne)).1 = (rest[0]'h0).1 := by
              simpa [rest'] using
                congrArg Prod.fst (updateRest_getElem rest (hits.map Prod.snd) true updates h0)
            rw [hr0]
            rcases hfirst'_prop.2.1 x hx with hf | ⟨rs, hrs, hr0', hxrs⟩
            · exact hv.first_lt_rep0 h0 hf
            · rcases hrun_elem_miss rs hrs x hxrs with ⟨hrx, hmf_x⟩
              exact (routing_bounds_of_miss hpw_rep hmf_x).2.1 (hrx.trans hr0') h0
          have hrest'_gt : ∀ j (hj : j < rest'.length),
              ∀ x ∈ (rest'[j]'hj).2.2.physKeys, (rest'[j]'hj).1 < x := by
            intro j hj x hx
            have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
            have hget := updateRest_getElem rest (hits.map Prod.snd) true updates hj'
            simp only [rest', hget] at hx ⊢
            have hcp := hchild_prop (j + 1) (by omega)
            rw [childAt_succ_of_lt _ _ hj'] at hcp
            rcases hcp.2.1 x hx with hc | ⟨rs, hrs, hrj, hxrs⟩
            · exact hv.child_gt_rep hj' hc
            · rcases hrun_elem_miss rs hrs x hxrs with ⟨hrx, hmf_x⟩
              exact ((routing_bounds_of_miss hpw_rep hmf_x).2.2 j hj' (hrx.trans hrj)).1
          have hrest'_lt : ∀ j (hj : j + 1 < rest'.length),
              ∀ x ∈ (rest'[j]'(by omega)).2.2.physKeys, x < (rest'[j + 1]'hj).1 := by
            intro j hj x hx
            have hj1 : j + 1 < rest.length := by rwa [hreq, updateRest_length] at hj
            have hj' : j < rest.length := by omega
            have hget1 := updateRest_getElem rest (hits.map Prod.snd) true updates hj'
            have hget2 := updateRest_getElem rest (hits.map Prod.snd) true updates hj1
            simp only [rest', hget1, hget2] at hx ⊢
            have hcp := hchild_prop (j + 1) (by omega)
            rw [childAt_succ_of_lt _ _ hj'] at hcp
            rcases hcp.2.1 x hx with hc | ⟨rs, hrs, hrj, hxrs⟩
            · exact (hv.child_between_rep hj1 hc).2
            · rcases hrun_elem_miss rs hrs x hxrs with ⟨hrx, hmf_x⟩
              exact ((routing_bounds_of_miss hpw_rep hmf_x).2.2 j hj' (hrx.trans hrj)).2 hj1
          have hrest'_m : ∀ e ∈ rest', IsMaintained H p q e.2.2 := by
            intro e he
            rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
            have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
            have hget := updateRest_getElem rest (hits.map Prod.snd) true updates hj'
            simp only [rest', hget]
            have hcp := hchild_prop (j + 1) (by omega)
            rw [childAt_succ_of_lt _ _ hj'] at hcp
            exact hcp.1
          have hpw_phys' :
              (IST.node first' rest' (s + ks.length) i (m + ks.length)).physKeys.Pairwise (· < ·) :=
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
              x ∈ (IST.node first' rest' (s + ks.length) i (m + ks.length)).liveKeys ↔
                x ∈ (IST.node first rest s i m).liveKeys ∨ x ∈ ks := by
            intro x
            rw [mem_liveKeys_node_iff_or, mem_liveKeys_node_iff_or]
            constructor
            · rintro (hf | ⟨j, hj, hrest_j⟩)
              · by_cases hxk : x ∈ ks
                · exact Or.inr hxk
                · left; left
                  have hnot : ∀ rs ∈ runs, rs.1 = 0 → x ∉ rs.2 := fun rs hrs _ hxm ↦
                    hxk ((run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)).subset hxm)
                  exact (hfirst'_prop.2.2.2.2 x hnot).mp hf
              · have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
                have hget := updateRest_getElem rest (hits.map Prod.snd) true updates hj'
                simp only [rest', hget] at hrest_j
                rcases hrest_j with ⟨hfl, rfl⟩ | hc
                · by_cases hxk : (rest[j]'hj').1 ∈ ks
                  · exact Or.inr hxk
                  · have hnh : (j + 1) ∉ hits.map Prod.snd := mt (hhit_iff j hj').mp hxk
                    simp only [hnh, ↓reduceIte] at hfl
                    exact Or.inl (Or.inr ⟨j, hj', Or.inl ⟨hfl, rfl⟩⟩)
                · by_cases hxk : x ∈ ks
                  · exact Or.inr hxk
                  · have hcp := hchild_prop (j + 1) (by omega)
                    rw [childAt_succ_of_lt _ _ hj'] at hcp
                    have hnot : ∀ rs ∈ runs, rs.1 = j + 1 → x ∉ rs.2 := fun rs hrs _ hxm ↦
                      hxk ((run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)).subset hxm)
                    exact Or.inl (Or.inr ⟨j, hj', Or.inr ((hcp.2.2.2.2 x hnot).mp hc)⟩)
            · rintro ((hf | ⟨j, hj, hrest_j⟩) | hxk)
              · by_cases hxrs : ∃ rs ∈ runs, rs.1 = 0 ∧ x ∈ rs.2
                · exact Or.inl (hfirst'_prop.2.2.2.1 x hxrs)
                · push Not at hxrs
                  exact Or.inl ((hfirst'_prop.2.2.2.2 x hxrs).mpr hf)
              · right
                refine ⟨j, by rw [hreq, updateRest_length]; exact hj, ?_⟩
                have hget := updateRest_getElem rest (hits.map Prod.snd) true updates hj
                simp only [rest', hget]
                rcases hrest_j with ⟨hfl, rfl⟩ | hc
                · left; split_ifs <;> simp [hfl]
                · right
                  have hcp := hchild_prop (j + 1) (by omega)
                  rw [childAt_succ_of_lt _ _ hj] at hcp
                  by_cases hxrs : ∃ rs ∈ runs, rs.1 = j + 1 ∧ x ∈ rs.2
                  · exact hcp.2.2.2.1 x hxrs
                  · push Not at hxrs
                    exact (hcp.2.2.2.2 x hxrs).mpr hc
              · set r := elemRank rep x
                have hxt : (x, r) ∈ tagged := by
                  rw [htagged_eq, List.mem_map]; exact ⟨x, hxk, rfl⟩
                by_cases hhit : updRepHit rest (x, r) = true
                · have hmem_h : (x, r) ∈ hits := by
                    rw [hhits_eq, List.mem_filter]; exact ⟨hxt, hhit⟩
                  rcases updRepHit_eq_true_dest hhit with ⟨hpos, hle, hxeq⟩
                  have hj : r - 1 < rest.length := by omega
                  right
                  refine ⟨r - 1, by rw [hreq, updateRest_length]; exact hj, Or.inl ?_⟩
                  have hget := updateRest_getElem rest (hits.map Prod.snd) true updates hj
                  simp only [rest', hget]
                  have hr_mem : r - 1 + 1 ∈ hits.map Prod.snd := by
                    have : r - 1 + 1 = r := by omega
                    rw [this]; exact List.mem_map.mpr ⟨(x, r), hmem_h, rfl⟩
                  simp [hr_mem, hxeq]
                · have hmiss_f : updRepHit rest (x, r) = false := Bool.eq_false_iff.mpr hhit
                  have hmem_m : (x, r) ∈ miss := by
                    rw [hmiss_eq, List.mem_filter]; exact ⟨hxt, by simp [hmiss_f]⟩
                  have hfm := groupRuns_flatMap_tagged (miss.map fun xr ↦ (xr.2, xr.1))
                  have hmem_fm : (r, x) ∈
                      (groupRuns (miss.map fun xr ↦ (xr.2, xr.1))).flatMap
                        (fun p ↦ p.2.map fun y ↦ (p.1, y)) := by
                    rw [hfm]; exact List.mem_map.mpr ⟨(x, r), hmem_m, rfl⟩
                  rcases List.mem_flatMap.mp hmem_fm with ⟨rs, hrs, hxy⟩
                  rcases List.mem_map.mp hxy with ⟨y, hy, heq⟩
                  rcases Prod.mk.inj heq with ⟨hr_rs, hyx⟩
                  subst hyx
                  have hrs' : rs ∈ runs := hruns_eq.symm ▸ hrs
                  cases hr_eq : r with
                  | zero =>
                    left
                    exact hfirst'_prop.2.2.2.1 y ⟨rs, hrs', hr_rs.trans hr_eq, hy⟩
                  | succ j =>
                    have hj : j < rest.length := by
                      have := hruns_bnd rs hrs'; omega
                    right
                    refine ⟨j, by rw [hreq, updateRest_length]; exact hj, Or.inr ?_⟩
                    have hget := updateRest_getElem rest (hits.map Prod.snd) true updates hj
                    simp only [rest', hget]
                    have hcp := hchild_prop (j + 1) (by omega)
                    rw [childAt_succ_of_lt _ _ hj] at hcp
                    exact hcp.2.2.2.1 y ⟨rs, hrs', hr_rs.trans hr_eq, hy⟩
          have hpw_live' :
              (IST.node first' rest' (s + ks.length) i (m + ks.length)).liveKeys.Pairwise (· < ·) :=
            hpw_phys'.sublist (IST.liveKeys_sublist_physKeys _)
          have hlive_sz' : (IST.node first' rest' (s + ks.length) i (m + ks.length)).liveSize =
              s + ks.length := by
            have hcard1 : (IST.node first' rest' (s + ks.length) i (m + ks.length)).liveSize =
                (IST.node first' rest' (s + ks.length) i (m + ks.length)).liveSet.card :=
              (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hpw_live')).symm
            have hcard2 : (IST.node first rest s i m).liveSize =
                (IST.node first rest s i m).liveSet.card :=
              (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hv.pairwise_liveKeys)).symm
            have hcard3 : ks.length = ks.toFinset.card :=
              (List.toFinset_card_of_nodup (nodup_of_pairwise_lt hkeys)).symm
            have hset_eq : (IST.node first' rest' (s + ks.length) i (m + ks.length)).liveSet =
                (IST.node first rest s i m).liveSet ∪ ks.toFinset := by
              ext x; simp [IST.mem_liveSet, hlive'_mem]
            have hdisj_fs : Disjoint (IST.node first rest s i m).liveSet ks.toFinset := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact hdisj x (List.mem_toFinset.mp hx2) ((IST.mem_liveSet _ x).mp hx1)
            have hs_eq : s = (IST.node first rest s i m).liveSize := hv.sizeMatches.storedSize_eq
            rw [hcard1, hset_eq, Finset.card_union_of_disjoint hdisj_fs,
              ← hcard2, ← hcard3, ← hs_eq]
          have hv' : IsValidIST (.node first' rest' (s + ks.length) i (m + ks.length)) :=
            ⟨hpw_phys',
              IST.SizeMatches.node hlive_sz'.symm hfirst'_prop.1.valid.sizeMatches
                fun e he ↦ (hrest'_m e he).valid.sizeMatches,
              IST.NonEmptyRep.node hrest'_ne hfirst'_prop.1.valid.nonEmptyRep
                fun e he ↦ (hrest'_m e he).valid.nonEmptyRep⟩
          have hphys_le : (IST.node first' rest' (s + ks.length) i (m + ks.length)).physSize ≤
              (IST.node first rest s i m).physSize + ks.length := by
            have hlen_r : rest'.length = rest.length := by rw [hreq, updateRest_length]
            rw [IST.physSize_node, IST.physSize_node, hlen_r]
            have hsum := sum_updated_children IST.physSize first rest (hits.map Prod.snd) true
              updates hupd_nd hupd_bnd
            rw [← hfeq, ← hreq] at hsum
            have hdiff : (updates.map fun p ↦ p.2.physSize).sum ≤
                (updates.map fun p ↦ (childAt first rest p.1).physSize).sum +
                  (runs.map fun rs ↦ rs.2.length).sum := by
              rw [hupd_eq, List.map_map, List.map_map]
              have haux : ∀ l : List (ℕ × List K), (∀ rs ∈ l, rs ∈ runs) →
                  (l.map fun rs ↦
                    (insertNewTimed H p q approxPos
                      (childAt first rest rs.1) rs.2).val.physSize).sum ≤
                  (l.map fun rs ↦ (childAt first rest rs.1).physSize).sum +
                    (l.map fun rs ↦ rs.2.length).sum := by
                intro l hl
                induction l with
                | nil => simp
                | cons rs tl ihtl =>
                  simp only [List.map_cons, List.sum_cons]
                  have h1 := (hrun_ih rs (hl rs List.mem_cons_self)).2.2.2.1
                  have h2 := ihtl fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
                  omega
              exact haux runs fun _ h ↦ h
            have hruns_tot : (runs.map fun rs ↦ rs.2.length).sum ≤ ks.length := by
              rw [hruns_eq, groupRuns_sum_length, List.length_map]
              simpa using hmiss_keys_sub.length_le
            omega
          have hphys_sub : ∀ x,
              x ∈ (IST.node first' rest' (s + ks.length) i (m + ks.length)).physKeys →
                x ∈ (IST.node first rest s i m).physKeys ∨ x ∈ ks := by
            intro x hx
            rw [IST.physKeys_node, List.mem_append, List.mem_flatMap] at hx
            rcases hx with hf | ⟨e, he, hxe⟩
            · rcases hfirst'_prop.2.1 x hf with h1 | ⟨rs, hrs, _, hxrs⟩
              · exact Or.inl (by rw [IST.physKeys_node, List.mem_append]; exact Or.inl h1)
              · exact Or.inr ((run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)).subset hxrs)
            · rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
              have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
              have hget := updateRest_getElem rest (hits.map Prod.snd) true updates hj'
              simp only [rest', hget] at hxe
              rcases List.mem_cons.mp hxe with rfl | hxc
              · exact Or.inl (by
                  rw [IST.physKeys_node, List.mem_append, List.mem_flatMap]
                  exact Or.inr ⟨rest[j]'hj', List.getElem_mem hj', List.mem_cons_self⟩)
              · have hcp := hchild_prop (j + 1) (by omega)
                rw [childAt_succ_of_lt _ _ hj'] at hcp
                rcases hcp.2.1 x hxc with h1 | ⟨rs, hrs, _, hxrs⟩
                · exact Or.inl (by
                    rw [IST.physKeys_node, List.mem_append, List.mem_flatMap]
                    exact Or.inr ⟨rest[j]'hj', List.getElem_mem hj', List.mem_cons_of_mem _ h1⟩)
                · exact Or.inr
                    ((run_sublist_of_miss hmiss_keys_sub rs (hruns_eq ▸ hrs)).subset hxrs)
          have hm' : IsMaintained H p q (.node first' rest' (s + ks.length) i (m + ks.length)) := by
            have hfim := hfirst'_prop.2.2.1
            refine IsMaintained.node hv' (by omega) (by omega) (by
              have hs_eq : s = (IST.node first rest s i m).liveSize := hv.sizeMatches.storedSize_eq
              omega) hiH (by omega) (by omega) ?_ ?_ hfirst'_prop.1 hrest'_m
            · intro e he
              rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
              have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
              have hget := updateRest_getElem rest (hits.map Prod.snd) true updates hj'
              simp only [rest', hget]
              have hcp := hchild_prop (j + 1) (by omega)
              rw [childAt_succ_of_lt _ _ hj'] at hcp
              have h1 := hrc _ (List.getElem_mem hj')
              have h2 := hcp.2.2.1
              omega
            · intro e he
              rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
              have hj' : j < rest.length := by rwa [hreq, updateRest_length] at hj
              have hget := updateRest_getElem rest (hits.map Prod.snd) true updates hj'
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

/-! ### Amortized Work Bound for `insertNewTimed` (`main.tex:832`) -/

/-- Amortized sequential-matching work bound for `insertNewTimed` on non-empty batches
(`main.tex:832`): with potential `Φ(t) = potentialCoeff p q * t.potential`,
`work + Φ(t') ≤ Φ(t) + (330 * H + 300 + 2 * potentialCoeff p q) * ∑ seqSearchWork`. -/
theorem work_insertNewTimed_le_nonempty {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (hp : 0 < p) (hpq : p < q)
    (approxPos : List K → K → ℕ) (nodeCost : List K → K → ℕ)
    (hcost : ∀ rep x, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x)
    {t : IST K} (hm : IsMaintained H p q t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·))
    (hdisj : ∀ x ∈ keys, x ∉ t.liveKeys) (hne : keys ≠ []) :
    let γ := potentialCoeff p q
    let C := 330 * H + 300 + 2 * γ
    (insertNewTimed H p q approxPos t keys).dag.work +
        γ * (insertNewTimed H p q approxPos t keys).val.potential ≤
      γ * t.potential + C * (keys.map (seqSearchWork nodeCost t)).sum := by
  intro γ C
  have hγ_def : γ = 160 * (q + p) := rfl
  have hC_def : C = 330 * H + 300 + 2 * γ := rfl
  have hreb_work : ∀ (u : IST K) (ks : List K), IsMaintained H p q u → ks.Pairwise (· < ·) →
      1 ≤ ks.length → p * u.initSize < q * (u.modCnt + ks.length) →
      (rebuildWithInsertTimed H u ks).dag.work +
        γ * (rebuildWithInsertTimed H u ks).val.potential ≤
      γ * u.potential + C * (ks.map (seqSearchWork nodeCost u)).sum := by
    intro u ks hmu hks hk_pos hreb
    have hr := rebuildWithInsertTimed_spec hH hmu.valid hks
    have hpot0 : (rebuildWithInsertTimed H u ks).val.potential = 0 := hr.2.2.1.potential_eq_zero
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
      · rw [insertNewTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact hreb_work _ ks hm hkeys hk_pos hreb
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [insertNewTimed_cons_leaf H p q approxPos entries s i m khd ktl hno]
        simp only [ForkJoin.work_seq]
        rw [IST.potential_leaf, IST.potential_leaf]
        have hleaf_len : entries.length ≤ 2 * H := by
          have h1 := hm.leaf_length_le
          have h2 : q * entries.length ≤ q * (2 * H) := by nlinarith
          exact Nat.le_of_mul_le_mul_left h2 (by omega)
        have hv := hm.valid
        have hpw_ent : (entries.map Prod.fst).Pairwise (· < ·) := by
          simpa [IST.physKeys_leaf] using hv.pairwise_physKeys
        have hold_len : (filterTimed entries Prod.snd).val.length ≤ entries.length := by
          rw [filterTimed_val]; exact List.length_filter_le _ _
        have hpw_old_live : ((filterTimed entries Prod.snd).val.map Prod.fst).Pairwise (· < ·) := by
          rw [filterTimed_val]; simpa [IST.liveKeys_leaf] using hv.pairwise_liveKeys
        set newPhys := (pmerge (entries.map Prod.fst) ks).val
        set newLive := (pmerge ((filterTimed entries Prod.snd).val.map Prod.fst) ks).val
        have hnp_len : newPhys.length ≤ entries.length + ks.length := by
          simpa using pmerge_length_le hpw_ent hkeys
        have hnl_len : newLive.length ≤ entries.length + ks.length := by
          have h1 : newLive.length ≤
              ((filterTimed entries Prod.snd).val.map Prod.fst).length + ks.length :=
            pmerge_length_le hpw_old_live hkeys
          simp only [List.length_map] at h1
          omega
        have hw1 := work_pmerge_le (entries.map Prod.fst) ks
        simp only [List.length_map] at hw1
        have hw2 := work_filterTimed_le entries Prod.snd
        have hw3 := work_pmerge_le ((filterTimed entries Prod.snd).val.map Prod.fst) ks
        simp only [List.length_map] at hw3
        have hw4 := work_prank_le newLive newPhys
        have hw5 := Timed.work_pforMap_le (newPhys.zip (prank newLive newPhys).val)
          (fun xr ↦ Timed.pure (xr.1, if h : 0 < xr.2 ∧ xr.2 ≤ newLive.length then
            decide (newLive[xr.2 - 1]'(by omega) = xr.1) else false))
        have hsum5 : ((newPhys.zip (prank newLive newPhys).val).map fun xr ↦
            (Timed.pure (xr.1, if h : 0 < xr.2 ∧ xr.2 ≤ newLive.length then
              decide (newLive[xr.2 - 1]'(by omega) = xr.1) else false)).dag.work).sum =
            (newPhys.zip (prank newLive newPhys).val).length := by
          simp [Timed.pure_dag]
        have hzip_le : (newPhys.zip (prank newLive newPhys).val).length ≤ newPhys.length := by
          simp [List.length_zip]
        nlinarith
  | hnode first rest s i m ihf ihr =>
    cases keys with
    | nil => exact absurd rfl hne
    | cons khd ktl =>
      set ks := khd :: ktl
      have hk_pos : 1 ≤ ks.length := Nat.succ_pos _
      by_cases hreb : p * (IST.node first rest s i m).initSize <
          q * ((IST.node first rest s i m).modCnt + ks.length)
      · rw [insertNewTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact hreb_work _ ks hm hkeys hk_pos hreb
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [insertNewTimed_cons_node H p q approxPos first rest s i m khd ktl hno]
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
            (rs.1, insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2)
          have hmrp := miss_runs_props (rest := rest) hkeys
          dsimp only at hmrp
          have htagged_eq' : tagged = ks.map fun x ↦ (x, elemRank (rest.map Prod.fst) x) :=
            htagged_eq
          rw [← htagged_eq', ← hmiss_eq, ← hruns_eq] at hmrp
          rcases hmrp with ⟨hmiss_keys_sub, hmiss_rank, hruns_nd, hruns_bnd⟩
          set updates := recList.map fun p ↦ (p.1, p.2.val)
          have hupd_eq : updates = runs.map fun rs ↦
              (rs.1, (insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2).val) := by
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
                (updateRest rest (hits.map Prod.snd) true updates)
                (s + ks.length) i (m + ks.length)).potential +
                (runs.map fun rs ↦ (childAt first rest rs.1).potential).sum =
              (IST.node first rest s i m).potential + ks.length +
                (runs.map fun rs ↦
                  (insertNewTimed H p q approxPos
                    (childAt first rest rs.1) rs.2).val.potential).sum := by
            rw [IST.potential_node, IST.potential_node]
            have hsum := sum_updated_children IST.potential first rest (hits.map Prod.snd) true
              updates hupd_nd hupd_bnd
            have hm1 : (updates.map fun p ↦ (childAt first rest p.1).potential).sum =
                (runs.map fun rs ↦ (childAt first rest rs.1).potential).sum := by
              rw [hupd_eq, List.map_map]; rfl
            have hm2 : (updates.map fun p ↦ p.2.potential).sum =
                (runs.map fun rs ↦
                  (insertNewTimed H p q approxPos
                    (childAt first rest rs.1) rs.2).val.potential).sum := by
              rw [hupd_eq, List.map_map]; rfl
            rw [hm1, hm2] at hsum
            omega
          have hrec_sum :
              ((recList.map fun p ↦ p.2.dag).map ForkJoin.work).sum +
                γ * (runs.map fun rs ↦
                  (insertNewTimed H p q approxPos
                    (childAt first rest rs.1) rs.2).val.potential).sum ≤
              γ * (runs.map fun rs ↦ (childAt first rest rs.1).potential).sum +
                C * (miss.map fun xr ↦
                  seqSearchWork nodeCost (childAt first rest xr.2) xr.1).sum := by
            have h1 : ((recList.map fun p ↦ p.2.dag).map ForkJoin.work).sum =
                (runs.map fun rs ↦
                  (insertNewTimed H p q approxPos
                    (childAt first rest rs.1) rs.2).dag.work).sum := by
              simp [recList, List.map_map, Function.comp_def]
            rw [h1]
            have hsum_each : ∀ l : List (ℕ × List K), (∀ rs ∈ l, rs ∈ runs) →
                (l.map fun rs ↦
                  (insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2).dag.work).sum +
                  γ * (l.map fun rs ↦
                    (insertNewTimed H p q approxPos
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
                have hdisj_sub : ∀ x ∈ rs.2, x ∉ (childAt first rest rs.1).liveKeys := by
                  intro x hx hxl
                  have hmem := groupRuns_mem_tag _ rs hrs x hx
                  rcases List.mem_map.mp hmem with ⟨⟨x', r'⟩, hxr, heq⟩
                  rcases Prod.mk.inj heq with ⟨hr1, hx1⟩
                  dsimp only at hr1 hx1
                  subst hx1
                  rcases hmiss_rank (x', r') hxr with ⟨hr2, hmf_xr⟩
                  dsimp only [rep] at hr2
                  have hiff := miss_liveKeys_iff_child hv (hr2 ▸ hmf_xr)
                  rw [hr2.symm.trans hr1] at hiff
                  exact hdisj x' (hsub.subset hx) (hiff.mpr hxl)
                have hstep :
                    (insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2).dag.work +
                      γ * (insertNewTimed H p q approxPos
                        (childAt first rest rs.1) rs.2).val.potential ≤
                    γ * (childAt first rest rs.1).potential +
                      C * (rs.2.map (seqSearchWork nodeCost (childAt first rest rs.1))).sum := by
                  cases hr_eq : rs.1 with
                  | zero =>
                    rw [hr_eq, childAt_zero] at hdisj_sub
                    rw [childAt_zero]
                    exact ihf hmf hpw_sub hdisj_sub hrs_ne
                  | succ j =>
                    rw [hr_eq, childAt_succ] at hdisj_sub
                    rw [childAt_succ]
                    split_ifs at hdisj_sub ⊢ with hj
                    · exact ihr (rest[j]'hj) (List.getElem_mem hj)
                        (hmr _ (List.getElem_mem hj)) hpw_sub hdisj_sub hrs_ne
                    · exact ihf hmf hpw_sub hdisj_sub hrs_ne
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
                (updateRest rest (hits.map Prod.snd) true updates)
                (s + ks.length) i (m + ks.length)).potential ≤ _
          have hloc_w' : (batchLocateTimed approxPos rep ks).dag.work ≤
              90 * (ks.map fun x ↦ nodeCost rep x + 1).sum := hloc_w
          omega

/-! ### Polylogarithmic Span Bound for `insertNewTimed` (`main.tex:832, 836`) -/

/-- Polylogarithmic span bound for `insertNewTimed`:
`span ≤ (t.height + 1) * (130 * (clog₂(t.physSize + |keys| + 2) + 1)^2 + 30)`. -/
theorem span_insertNewTimed_le {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (approxPos : List K → K → ℕ)
    {t : IST K} (hv : IsValidIST t) {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    (insertNewTimed H p q approxPos t keys).dag.span ≤
      (t.height + 1) * (130 * (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 + 30) := by
  have hreb_bound : ∀ (u : IST K) (ks : List K), IsValidIST u → ks.Pairwise (· < ·) →
      (rebuildWithInsertTimed H u ks).dag.span ≤
        (u.height + 1) * (130 * (Nat.clog 2 (u.physSize + ks.length + 2) + 1) ^ 2 + 30) := by
    intro u ks hvu hks
    have hr := (rebuildWithInsertTimed_spec hH hvu hks).2.2.2.2
    set L := Nat.clog 2 (u.physSize + ks.length + 2)
    have hcl_u : Nat.clog 2 (u.physSize + 2) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hcl_log : Nat.clog 2 (L + 1) ≤ L := by
      have h1 : L + 1 ≤ 2 ^ L := by
        rcases eq_or_ne L 0 with h0 | hne
        · simp [h0]
        · have : L < 2 ^ L := Nat.lt_two_pow_self
          omega
      exact Nat.clog_le_of_le_pow h1
    have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
    have hflat_part : (u.height + 1) * (10 * Nat.clog 2 (u.physSize + 2) + 12) ≤
        (u.height + 1) * (12 * (L + 1) ^ 2) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have hbuild_part : (Nat.clog 2 (L + 1) + 6) * (4 * L + 4) ≤ 56 * (L + 1) ^ 2 := by
      have h1 : (Nat.clog 2 (L + 1) + 6) * (4 * L + 4) ≤ (L + 6) * (4 * L + 4) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hht_pos : 1 ≤ u.height + 1 := Nat.succ_pos _
    have h2 : 15 * (L + 1) ^ 2 + 56 * (L + 1) ^ 2 ≤
        (u.height + 1) * (71 * (L + 1) ^ 2) := by
      have := Nat.mul_le_mul_right (71 * (L + 1) ^ 2) hht_pos
      nlinarith
    nlinarith
  induction t using IST.induction generalizing keys with
  | hleaf entries s i m =>
    cases keys with
    | nil =>
      rw [insertNewTimed_nil]
      simp only [Timed.pure_dag, ForkJoin.span_atomic,
        IST.height_leaf]
      nlinarith
    | cons khd ktl =>
      set ks := khd :: ktl
      by_cases hreb : p * (IST.leaf entries s i m).initSize <
          q * ((IST.leaf entries s i m).modCnt + ks.length)
      · rw [insertNewTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact hreb_bound _ ks hv hkeys
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [insertNewTimed_cons_leaf H p q approxPos entries s i m khd ktl hno]
        simp only [ForkJoin.span_seq, IST.height_leaf]
        set L := Nat.clog 2 ((IST.leaf entries s i m).physSize + ks.length + 2)
        have hps_eq : (IST.leaf entries s i m).physSize = entries.length := by
          simp [IST.physSize_eq_length_physKeys, IST.physKeys_leaf]
        have hpw_ent : (entries.map Prod.fst).Pairwise (· < ·) := by
          simpa [IST.physKeys_leaf] using hv.pairwise_physKeys
        have hold_len : (filterTimed entries Prod.snd).val.length ≤ entries.length := by
          rw [filterTimed_val]; exact List.length_filter_le _ _
        have hpw_old_live : ((filterTimed entries Prod.snd).val.map Prod.fst).Pairwise (· < ·) := by
          rw [filterTimed_val]; simpa [IST.liveKeys_leaf] using hv.pairwise_liveKeys
        set newPhys := (pmerge (entries.map Prod.fst) ks).val
        set newLive := (pmerge ((filterTimed entries Prod.snd).val.map Prod.fst) ks).val
        have hnp_len : newPhys.length ≤ entries.length + ks.length := by
          simpa using pmerge_length_le hpw_ent hkeys
        have hnl_len : newLive.length ≤ entries.length + ks.length := by
          have h1 : newLive.length ≤
              ((filterTimed entries Prod.snd).val.map Prod.fst).length + ks.length :=
            pmerge_length_le hpw_old_live hkeys
          simp only [List.length_map] at h1
          omega
        have hs1 := span_pmerge_le (entries.map Prod.fst) ks
        simp only [List.length_map, ← hps_eq] at hs1
        have hs2 := span_filterTimed_le entries Prod.snd
        have hcl_e : Nat.clog 2 entries.length ≤ L := Nat.clog_mono_right 2 (by omega)
        have hs3 := span_pmerge_le ((filterTimed entries Prod.snd).val.map Prod.fst) ks
        have hcl3 : Nat.clog 2 (((filterTimed entries Prod.snd).val.map Prod.fst).length +
            ks.length + 2) ≤ L := Nat.clog_mono_right 2 (by simp; omega)
        have hs3' : (pmerge ((filterTimed entries Prod.snd).val.map Prod.fst) ks).dag.span ≤
            15 * (L + 1) ^ 2 :=
          le_trans hs3 (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left (by omega) 2))
        have hs4 := span_prank_le newLive newPhys
        have hcl4 : Nat.clog 2 (newLive.length + newPhys.length + 2) ≤ L + 1 := by
          have h2 : newLive.length + newPhys.length + 2 ≤
              2 * ((IST.leaf entries s i m).physSize + ks.length + 2) := by omega
          calc Nat.clog 2 (newLive.length + newPhys.length + 2)
              ≤ Nat.clog 2 (2 * ((IST.leaf entries s i m).physSize + ks.length + 2)) :=
                Nat.clog_mono_right 2 h2
            _ ≤ L + 1 := by
                have hpow : (IST.leaf entries s i m).physSize + ks.length + 2 ≤ 2 ^ L :=
                  Nat.le_pow_clog (by decide : 1 < 2) _
                exact Nat.clog_le_of_le_pow (by rw [Nat.pow_succ]; omega)
        have hs4' : (prank newLive newPhys).dag.span ≤ 80 * (L + 1) ^ 2 := by
          have hpow := Nat.pow_le_pow_left (show
            Nat.clog 2 (newLive.length + newPhys.length + 2) + 1 ≤ L + 2 by omega) 2
          have hle2 : (L + 2) ^ 2 ≤ 4 * (L + 1) ^ 2 := by nlinarith
          nlinarith
        have hs5 := Timed.span_pforMap_le (B := 1) le_rfl
          (newPhys.zip (prank newLive newPhys).val)
          (fun xr ↦ Timed.pure (xr.1, if h : 0 < xr.2 ∧ xr.2 ≤ newLive.length then
            decide (newLive[xr.2 - 1]'(by omega) = xr.1) else false))
          (fun _ _ ↦ le_rfl)
        have hcl5 : Nat.clog 2 (newPhys.zip (prank newLive newPhys).val).length ≤ L :=
          Nat.clog_mono_right 2 (by simp [List.length_zip]; omega)
        have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
        nlinarith
  | hnode first rest s i m ihf ihr =>
    cases keys with
    | nil =>
      rw [insertNewTimed_nil]
      simp only [Timed.pure_dag, ForkJoin.span_atomic]
      have : 1 ≤ (IST.node first rest s i m).height + 1 := Nat.succ_pos _
      nlinarith
    | cons khd ktl =>
      set ks := khd :: ktl
      by_cases hreb : p * (IST.node first rest s i m).initSize <
          q * ((IST.node first rest s i m).modCnt + ks.length)
      · rw [insertNewTimed_cons_rebuild H p q approxPos _ _ _ hreb]
        exact hreb_bound _ ks hv hkeys
      · have hno : ¬ (p * i < q * (m + ks.length)) := hreb
        rw [insertNewTimed_cons_node H p q approxPos first rest s i m khd ktl hno]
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
          (rs.1, insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2)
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
          have hih : (insertNewTimed H p q approxPos (childAt first rest rs.1) rs.2).dag.span ≤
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

/-! ### Top-Level `InsertBatched` (Section 5, `main.tex:590-592`) -/

/-- Parallel-batched `InsertBatched` (`main.tex:580-613, 644-666, 684-703`):
filters out keys already present in `t` via `containsBatchedTimed` and `filterTimed`, then calls
`insertNewTimed`. -/
def insertBatchedTimed {K : Type*} [LinearOrder K] (H p q : ℕ)
    (approxPos : List K → K → ℕ) (t : IST K) (keys : List K) : Timed (IST K) :=
  let containsT := containsBatchedTimed approxPos t keys
  let filtT := filterTimed (keys.zip containsT.val) fun p ↦ !p.2
  let newKeys := filtT.val.map Prod.fst
  let insT := insertNewTimed H p q approxPos t newKeys
  ⟨insT.val, .seq containsT.dag (.seq filtT.dag insT.dag)⟩

/-- Functional correctness and `IsMaintained` preservation of `insertBatchedTimed`
(`main.tex:150, 590-613`). -/
theorem insertBatchedTimed_spec {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (approxPos : List K → K → ℕ)
    {t : IST K} (hm : IsMaintained H p q t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    IsMaintained H p q (insertBatchedTimed H p q approxPos t keys).val ∧
      (insertBatchedTimed H p q approxPos t keys).val.liveSet = t.liveSet ∪ keys.toFinset := by
  unfold insertBatchedTimed
  dsimp only
  have hcb := containsBatchedTimed_val approxPos hm.valid hkeys
  rw [hcb, filterTimed_val, zip_map_eq_map_pair]
  set newKeys := ((keys.map fun x ↦ (x, decide (x ∈ t.liveKeys))).filter fun p ↦ !p.2).map Prod.fst
  have hnk_eq : newKeys = keys.filter fun x ↦ !decide (x ∈ t.liveKeys) := by
    simp only [newKeys]
    clear hkeys hm hcb
    induction keys with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons]
      cases decide (a ∈ t.liveKeys) <;> simp [ih]
  have hnk_pw : newKeys.Pairwise (· < ·) := by
    rw [hnk_eq]; exact hkeys.sublist List.filter_sublist
  have hnk_disj : ∀ x ∈ newKeys, x ∉ t.liveKeys := by
    intro x hx
    rw [hnk_eq, List.mem_filter] at hx
    simpa using hx.2
  have hins := insertNewTimed_spec hH approxPos hm hnk_pw hnk_disj
  refine ⟨hins.1, ?_⟩
  ext x
  rw [IST.mem_liveSet, hins.2.1, Finset.mem_union, IST.mem_liveSet, List.mem_toFinset, hnk_eq,
    List.mem_filter]
  by_cases hxl : x ∈ t.liveKeys <;> simp [hxl]

/-- Amortized sequential-matching work bound for `insertBatchedTimed` (`main.tex:832`):
with `Φ(t) = potentialCoeff p q * t.potential`,
`work + Φ(t') ≤ Φ(t) + (330 * H + 480 + 2 * potentialCoeff p q) * ∑ seqSearchWork + 10`. -/
theorem work_insertBatchedTimed_le {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (hp : 0 < p) (hpq : p < q)
    (approxPos : List K → K → ℕ) (nodeCost : List K → K → ℕ)
    (hcost : ∀ rep x, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x)
    {t : IST K} (hm : IsMaintained H p q t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    let γ := potentialCoeff p q
    (insertBatchedTimed H p q approxPos t keys).dag.work +
        γ * (insertBatchedTimed H p q approxPos t keys).val.potential ≤
      γ * t.potential +
        (330 * H + 480 + 2 * γ) * (keys.map (seqSearchWork nodeCost t)).sum + 10 := by
  intro γ
  unfold insertBatchedTimed
  simp only [ForkJoin.work_seq]
  have hcb_w := work_containsBatchedTimed_le approxPos nodeCost hcost hm.valid hkeys
  have hcb_v := containsBatchedTimed_val approxPos hm.valid hkeys
  have hfilt_w := work_filterTimed_le
    (keys.zip (containsBatchedTimed approxPos t keys).val) (fun p ↦ !p.2)
  have hzip_le : (keys.zip (containsBatchedTimed approxPos t keys).val).length ≤ keys.length := by
    simp [List.length_zip]
  set newKeys := ((filterTimed (keys.zip (containsBatchedTimed approxPos t keys).val)
    fun p ↦ !p.2).val).map Prod.fst
  have hnk_eq : newKeys = keys.filter fun x ↦ !decide (x ∈ t.liveKeys) := by
    simp only [newKeys, filterTimed_val, hcb_v, zip_map_eq_map_pair]
    clear hkeys hm hcb_w hcb_v hfilt_w hzip_le
    induction keys with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons]
      cases decide (a ∈ t.liveKeys) <;> simp [ih]
  have hnk_sub : newKeys.Sublist keys := by rw [hnk_eq]; exact List.filter_sublist
  have hnk_pw : newKeys.Pairwise (· < ·) := hkeys.sublist hnk_sub
  have hnk_disj : ∀ x ∈ newKeys, x ∉ t.liveKeys := by
    intro x hx; rw [hnk_eq, List.mem_filter] at hx; simpa using hx.2
  have hsum_sub : (newKeys.map (seqSearchWork nodeCost t)).sum ≤
      (keys.map (seqSearchWork nodeCost t)).sum := sum_map_sublist_le hnk_sub _
  have hlen_le := length_le_sum_seqSearchWork nodeCost t keys
  by_cases hne : newKeys = []
  · rw [hne, insertNewTimed_nil]
    simp only [Timed.pure_val, Timed.pure_dag, ForkJoin.work_atomic]
    nlinarith
  · have hins_w := work_insertNewTimed_le_nonempty hH hp hpq approxPos nodeCost hcost
      hm hnk_pw hnk_disj hne
    nlinarith

/-- Polylogarithmic span bound for `insertBatchedTimed` (`main.tex:832, 836`):
`span ≤ (t.height + 1) * (190 * (clog₂(t.physSize + |keys| + 2) + 1)^2 + 60)`. -/
theorem span_insertBatchedTimed_le {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (approxPos : List K → K → ℕ)
    {t : IST K} (hv : IsValidIST t) {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    (insertBatchedTimed H p q approxPos t keys).dag.span ≤
      (t.height + 1) * (190 * (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 + 60) := by
  unfold insertBatchedTimed
  simp only [ForkJoin.span_seq]
  have hcb_s := span_containsBatchedTimed_le approxPos hv hkeys
  have hcb_v := containsBatchedTimed_val approxPos hv hkeys
  have hfilt_s := span_filterTimed_le
    (keys.zip (containsBatchedTimed approxPos t keys).val) (fun p ↦ !p.2)
  set newKeys := ((filterTimed (keys.zip (containsBatchedTimed approxPos t keys).val)
    fun p ↦ !p.2).val).map Prod.fst
  have hnk_eq : newKeys = keys.filter fun x ↦ !decide (x ∈ t.liveKeys) := by
    simp only [newKeys, filterTimed_val, hcb_v, zip_map_eq_map_pair]
    clear hkeys hv hcb_s hcb_v hfilt_s
    induction keys with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons]
      cases decide (a ∈ t.liveKeys) <;> simp [ih]
  have hnk_sub : newKeys.Sublist keys := by rw [hnk_eq]; exact List.filter_sublist
  have hins_s := span_insertNewTimed_le (p := p) (q := q) hH approxPos hv (hkeys.sublist hnk_sub)
  set L := Nat.clog 2 (t.physSize + keys.length + 2)
  have hcl_z : Nat.clog 2 (keys.zip (containsBatchedTimed approxPos t keys).val).length ≤ L :=
    Nat.clog_mono_right 2 (by simp [List.length_zip]; omega)
  have hcl_nk : Nat.clog 2 (t.physSize + newKeys.length + 2) ≤ L :=
    Nat.clog_mono_right 2 (by have := hnk_sub.length_le; omega)
  have hins_s' : (insertNewTimed H p q approxPos t newKeys).dag.span ≤
      (t.height + 1) * (130 * (L + 1) ^ 2 + 30) :=
    le_trans hins_s (Nat.mul_le_mul_left _ (by
      have hpow := Nat.pow_le_pow_left (show
        Nat.clog 2 (t.physSize + newKeys.length + 2) + 1 ≤ L + 1 by omega) 2
      omega))
  have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
  have hht : 1 ≤ t.height + 1 := Nat.succ_pos _
  have hf_mul : 8 * L + 4 ≤ (t.height + 1) * (10 * (L + 1) ^ 2 + 10) := by
    have h1 : 8 * L + 4 ≤ 10 * (L + 1) ^ 2 + 10 := by nlinarith
    have h2 := Nat.mul_le_mul_right (10 * (L + 1) ^ 2 + 10) hht
    nlinarith
  nlinarith

end

end Papers.arxiv_2306_13785
