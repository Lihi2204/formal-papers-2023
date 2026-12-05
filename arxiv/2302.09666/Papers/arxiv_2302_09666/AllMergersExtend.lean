module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz,
   "Synchronizing Many Filesystems in Near Linear Time", arXiv:2302.09666 (v1),
   https://arxiv.org/abs/2302.09666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2302_09666.ConflictResolution
public import Papers.arxiv_2302_09666.RefluenceAlgorithm

/-!
# Greedy Merger Extension and Linear-Time Conflict Filtering

Formalization of the shared `up`-pointer map, greedy merger scan, two-pass linear-time conflict
filter against a canonical subset `C`, and randomized canonical-subset `C`-extension generator
(Section 5.1, lines 1554–1566; Section 6, lines 1910–1918) from `arXiv:2302.09666v1`, proved under
standard Lean axioms.

## Main declarations

* `upMap`, `upMap_eq_algAddUp`, `upMap_eq_parent_of_areJointlyRefluent`.
* `GreedyState`, `algGreedyStep`, `algGreedyMergerScan`, `algGreedyMerger`,
  `algGreedyMerger_subset`, `isConflictFree_algGreedyMerger`,
  `maximal_isConflictFree_algGreedyMerger`, `algGreedyMerger_eq_self_of_isConflictFree`.
* `algFilterUpMark`, `algFilterUpMarkSteps`, `algFilterUpMarkSteps_le`, `UpFlagClosed`,
  `algFilterUpScan`, `algFilterUpScan_steps_le`, `algFilterStep`, `algFilterAgainst`,
  `mem_algFilterAgainst_iff`, `algFilterAgainst_eq_filter`.
* `algExtendMerger`, `AlgRandExtendMerger`, `isMerger_algGreedyMerger`, `subset_algExtendMerger`,
  `isMerger_algExtendMerger`, `algExtendMerger_eq_self_of_isMerger`,
  `algRandExtendMerger_iff_isMerger`.

## Source correspondence

* `\label{sec:algorithms}` / `\label{alg:merger}` (Section 5.1, lines 1554–1566) and
  `\label{sec:all-mergers}` (Section 6, lines 1910–1918): `upMap`, `algGreedyMerger`,
  `algFilterUpScan`, `algFilterAgainst`, `algExtendMerger`, `AlgRandExtendMerger`,
  `algRandExtendMerger_iff_isMerger`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_09666

/-! ### 0. Shared Up-Pointer Map on Command Sets -/

/-- Lowest proper ancestor of `n` among the command nodes of `U`, matching `algAddUp`. -/
noncomputable def upMap {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (n : N) : Option N :=
  lowestProperAncestor (U.image Cmd.node) n

theorem upMap_def {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (n : N) :
    upMap U n = lowestProperAncestor (U.image Cmd.node) n := by unfold upMap; rfl

@[simp] theorem upMap_eq_none_iff {N C : Type*} [ForestNamespace N] [DecidableEq N]
    {U : Finset (Cmd N C)} {n : N} :
    upMap U n = none ↔ ∀ m ∈ U.image Cmd.node, ¬ IsProperAncestor m n := by
  rw [upMap_def, lowestProperAncestor_eq_none_iff]

@[simp] theorem upMap_eq_some_iff {N C : Type*} [ForestNamespace N] [DecidableEq N]
    {U : Finset (Cmd N C)} {n p : N} :
    upMap U n = some p ↔ p ∈ U.image Cmd.node ∧ IsProperAncestor p n ∧
      ∀ m ∈ U.image Cmd.node, IsProperAncestor m n → IsAncestor m p := by
  rw [upMap_def, lowestProperAncestor_eq_some_iff]

/-- On `sortCmdFinset U`, `upMap U` coincides with the node image of Tardos's `algAddUp`. -/
theorem upMap_eq_algAddUp {N C : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N]
    (U : Finset (Cmd N C)) (i : Fin (sortCmdFinset U).length) :
    upMap U (sortCmdFinset U)[i].node =
      (algAddUp (sortCmdFinset U) i).map (fun u ↦ (sortCmdFinset U)[u].node) := by
  classical
  rw [upMap_def, algAddUp_spec (pairwise_node_le_sortCmdFinset U) i, toFinset_sortCmdFinset]

/-- If `m` is in `U.image Cmd.node` and is a proper ancestor of `n`, then `upMap U n` returns
some node `p ∈ U.image Cmd.node` strictly above `n` and weakly below `m`. -/
theorem exists_upMap_of_mem_of_isProperAncestor {N C : Type*} [ForestNamespace N]
    [DecidableEq N] {U : Finset (Cmd N C)} {m n : N} (hm : m ∈ U.image Cmd.node)
    (hmn : IsProperAncestor m n) : ∃ p, upMap U n = some p ∧ p ∈ U.image Cmd.node ∧
      IsProperAncestor p n ∧ IsAncestor m p :=
  let ⟨p, h⟩ := Option.ne_none_iff_exists'.mp fun h0 ↦ (upMap_eq_none_iff.mp h0 m hm) hmn
  let h' := upMap_eq_some_iff.mp h; ⟨p, h, h'.1, h'.2.1, h'.2.2 m hm hmn⟩

/-- Guarded `upMap` ancestor characterization for `m ∈ U.image Cmd.node`. -/
theorem upMap_if_anc_iff {N C : Type*} [ForestNamespace N] [DecidableEq N]
    {U : Finset (Cmd N C)} (P : Prop) [Decidable P] {n m : N} (hm : m ∈ U.image Cmd.node) :
    (∃ q, (if P then upMap U n else none) = some q ∧ IsAncestor m q) ↔
      P ∧ IsProperAncestor m n := by
  split_ifs with hP
  · exact ⟨fun ⟨_, h, ha⟩ ↦ ⟨hP, isProperAncestor_of_isAncestor_of_isProperAncestor ha
        (upMap_eq_some_iff.mp h).2.1⟩, fun ⟨_, ha⟩ ↦
      let ⟨q, h, _, _, hmq⟩ := exists_upMap_of_mem_of_isProperAncestor hm ha; ⟨q, h, hmq⟩⟩
  · simp [hP]

/-- Boolean `upMap` membership check unpacked into an existential witness. -/
theorem upMap_hit_props {N C : Type*} [ForestNamespace N] [DecidableEq N]
    {U : Finset (Cmd N C)} {fl : Finset N} {n : N} :
    (match upMap U n with | none => false | some p => decide (p ∈ fl)) = true ↔
      ∃ p, upMap U n = some p ∧ p ∈ fl := by cases upMap U n <;> simp

/-- Well-foundedness termination measure decrease along `upMap U`. -/
theorem upMap_decreasing {N C : Type*} [ForestNamespace N] [DecidableEq N]
    {U : Finset (Cmd N C)} {p : N} :
    (match upMap U p with | none => 0 | some q => depth q + 1) < depth p + 1 := by
  cases h : upMap U p; exacts [Nat.zero_lt_succ _,
    Nat.succ_lt_succ (depth_lt_of_isProperAncestor (upMap_eq_some_iff.mp h).2.1)]

/-- Induction principle along `upMap U` pointers decreasing `depth`. -/
theorem upMap_rec {N C : Type*} [ForestNamespace N] [DecidableEq N] (U : Finset (Cmd N C))
    {P : Option N → Prop} (h0 : P none) (hs : ∀ p, P (upMap U p) → P (some p)) :
    ∀ cand, P cand := by
  intro cand
  induction hk : (match cand with | none => 0 | some p => depth p + 1)
      using Nat.strong_induction_on generalizing cand with
  | ind k ih =>
    rcases cand with _ | p
    · exact h0
    · refine hs p (ih (match upMap U p with | none => 0 | some q => depth q + 1) ?_
        (upMap U p) rfl)
      rw [← hk]; exact upMap_decreasing

/-- On jointly refluent canonical sets, any non-trivial ancestor in `⋃ᵢ Aᵢ` implies `upMap`
points to the immediate `ForestNamespace.parent`. -/
theorem upMap_eq_parent_of_areJointlyRefluent {ι N C : Type*} [ForestNamespace N]
    [DecidableEq N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {m n : N}
    (hm : m ∈ (Finset.univ.biUnion A).image Cmd.node)
    (hn : n ∈ (Finset.univ.biUnion A).image Cmd.node) (hmn : IsProperAncestor m n) :
    ∃ p, ForestNamespace.parent n = some p ∧ p ∈ (Finset.univ.biUnion A).image Cmd.node ∧
      upMap (Finset.univ.biUnion A) n = some p ∧ IsAncestor m p := by
  obtain ⟨p, hp, hmp⟩ := isProperAncestor_iff_exists_parent.mp hmn
  have hpU : p ∈ (Finset.univ.biUnion A).image Cmd.node :=
    (isAncestor_iff_isProperAncestor_or_eq.mp hmp).elim (fun hmp' ↦ by
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hσ
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hτ
      have hc := (areJointlyRefluent_iff.mp hjr).1
      obtain ⟨ρ, hρ, hρp⟩ := (claim2Cond_iff.mp ((areRefluent_iff_claim2Cond (hc i) (hc j)).mp
        (areRefluent_of_areJointlyRefluent hjr i j))).2.1 σ (Finset.mem_union_left _ hi) τ
        (Finset.mem_union_right _ hj) (comparable_iff.mpr (.inl (isAncestor_of_isProperAncestor
          hmn))) p hmp' (isProperAncestor_of_parent_eq_some hp)
      exact Finset.mem_image.mpr ⟨ρ, (Finset.mem_union.mp hρ).elim (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, ·⟩) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ·⟩), hρp⟩)
      (· ▸ hm)
  exact ⟨p, hp, hpU,
    by rw [upMap_def, lowestProperAncestor_eq_some_of_parent_eq_some hp hpU], hmp⟩

/-! ### 1. Greedy Merger on Arbitrary Command Sets and Canonical `C`-Extension -/

/-- State of the greedy merger scan on a sorted command list. -/
@[ext] structure GreedyState (N C : Type*) where
  /-- Accumulated conflict-free merger commands. -/
  merger : Finset (Cmd N C)
  /-- Node of the most recently accepted command, skipping same-node followers. -/
  deleteOnNode : Option N
  /-- Nodes whose strict descendants with non-empty output conflict with a chosen ancestor. -/
  delConflictsDown : Finset N

/-- One step of the Code 5 greedy scan using `upMap S`. -/
noncomputable def algGreedyStep {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (S : Finset (Cmd N C)) (st : GreedyState N C) (σ : Cmd N C) : GreedyState N C :=
  if st.deleteOnNode = some σ.node then st else
    let hit : Bool :=
      match upMap S σ.node with | none => false | some p => decide (p ∈ st.delConflictsDown)
    if hit then let down' := insert σ.node st.delConflictsDown
      if σ.output ≠ .empty then { st with delConflictsDown := down' }
      else { merger := insert σ st.merger, deleteOnNode := some σ.node,
             delConflictsDown := down' }
    else { merger := insert σ st.merger, deleteOnNode := some σ.node, delConflictsDown :=
      if σ.output ≠ .dir then insert σ.node st.delConflictsDown else st.delConflictsDown }

theorem algGreedyStep_def {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (S : Finset (Cmd N C)) (st : GreedyState N C) (σ : Cmd N C) :
    algGreedyStep S st σ = if st.deleteOnNode = some σ.node then st else
      let hit : Bool :=
        match upMap S σ.node with | none => false | some p => decide (p ∈ st.delConflictsDown)
      if hit then let down' := insert σ.node st.delConflictsDown
        if σ.output ≠ .empty then { st with delConflictsDown := down' }
        else { merger := insert σ st.merger, deleteOnNode := some σ.node,
               delConflictsDown := down' }
      else { merger := insert σ st.merger, deleteOnNode := some σ.node, delConflictsDown :=
        if σ.output ≠ .dir then insert σ.node st.delConflictsDown
        else st.delConflictsDown } := by unfold algGreedyStep; rfl

/-- Greedy scan of `seq` using up-pointers on `S`. -/
noncomputable def algGreedyMergerScan {N C : Type*} [ForestNamespace N] [DecidableEq N]
    [DecidableEq C] (S : Finset (Cmd N C)) (seq : List (Cmd N C)) : Finset (Cmd N C) :=
  (seq.foldl (algGreedyStep S) ⟨∅, none, ∅⟩).merger

theorem algGreedyMergerScan_def {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (S : Finset (Cmd N C)) (seq : List (Cmd N C)) :
    algGreedyMergerScan S seq =
      (seq.foldl (algGreedyStep S) ⟨∅, none, ∅⟩).merger := by unfold algGreedyMergerScan; rfl

/-- Code 5 greedy merger computed on an arbitrary finite command set `S`. -/
noncomputable def algGreedyMerger {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] (S : Finset (Cmd N C)) : Finset (Cmd N C) :=
  algGreedyMergerScan S (sortCmdFinset S)

theorem algGreedyMerger_def {N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    (S : Finset (Cmd N C)) :
    algGreedyMerger S = algGreedyMergerScan S (sortCmdFinset S) := by unfold algGreedyMerger; rfl

private def GreedyInv {N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    (pref : List (Cmd N C)) (st : GreedyState N C) : Prop :=
  st.merger ⊆ pref.toFinset ∧ IsConflictFree st.merger ∧
  (∀ x ∈ pref, x ∉ st.merger → ∃ w ∈ st.merger, InConflict w x) ∧
  (∀ m, st.deleteOnNode = some m → ∃ w ∈ st.merger, w.node = m) ∧
  (∀ w ∈ st.merger, st.deleteOnNode = some w.node ∨ ∃ ξ ∈ pref, w.node < ξ.node) ∧
  (∀ m ∈ st.delConflictsDown, ∃ w ∈ st.merger, IsAncestor w.node m ∧ w.output ≠ .dir) ∧
  (∀ m ∈ pref.map Cmd.node,
    (∃ w ∈ st.merger, IsAncestor w.node m ∧ w.output ≠ .dir) → m ∈ st.delConflictsDown)

private lemma pairwise_node_split {N C : Type*} [LinearOrder N]
    {S : Finset (Cmd N C)} {pref rem : List (Cmd N C)} {σ : Cmd N C}
    (hseq : pref ++ σ :: rem = sortCmdFinset S) :
    (∀ ξ ∈ pref, ξ.node ≤ σ.node) ∧ (∀ ξ ∈ rem, σ.node ≤ ξ.node) :=
  let hpw := List.pairwise_append.mp (hseq ▸ pairwise_node_le_sortCmdFinset S)
  ⟨fun ξ hξ ↦ hpw.2.2 ξ hξ σ List.mem_cons_self, (List.pairwise_cons.mp hpw.2.1).1⟩

private lemma mem_pref_of_upMap_eq_some {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] {S : Finset (Cmd N C)} {pref rem : List (Cmd N C)} {σ : Cmd N C} {p : N}
    (hseq : pref ++ σ :: rem = sortCmdFinset S) (hge : ∀ ξ ∈ rem, σ.node ≤ ξ.node)
    (hup : upMap S σ.node = some p) : p ∈ pref.map Cmd.node := by
  obtain ⟨hpS, hpσ, _⟩ := upMap_eq_some_iff.mp hup
  obtain ⟨ρ, hρS, hρp⟩ := Finset.mem_image.mp hpS
  have hlt : p < σ.node := IsLexConsistent.lt_of_isProperAncestor hpσ
  have hρmem : ρ ∈ pref ++ σ :: rem := hseq ▸ mem_sortCmdFinset.mpr hρS
  have hρpref : ρ ∈ pref := (List.mem_append.mp hρmem).resolve_right fun h ↦ by
    rcases List.mem_cons.mp h with rfl | h'
    · exact lt_irrefl p (hρp ▸ hlt)
    · exact not_le_of_gt hlt (hρp ▸ hge ρ h')
  exact List.mem_map.mpr ⟨ρ, hρpref, hρp⟩

private lemma foldl_take_inv {α β : Type*} (l : List α) (f : β → α → β) (init : β)
    (Inv : List α → β → Prop) (h0 : Inv [] init)
    (hstep : ∀ pref x rem st, pref ++ x :: rem = l → Inv pref st → Inv (pref ++ [x]) (f st x)) :
    Inv l (l.foldl f init) := by
  suffices ∀ r p st, p ++ r = l → Inv p st → Inv l (r.foldl f st) from this l [] init rfl h0
  intro r; induction r with
  | nil => intro p st h hp; simp only [List.append_nil] at h; simpa [h] using hp
  | cons x xs ih =>
    intro p st h hp; exact ih (p ++ [x]) (f st x) (by simpa using h) (hstep p x xs st h hp)

private lemma greedyInv_step {N C : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N]
    [DecidableEq C] {S : Finset (Cmd N C)} {pref rem : List (Cmd N C)} {σ : Cmd N C}
    {st : GreedyState N C} (hseq : pref ++ σ :: rem = sortCmdFinset S)
    (hinv : GreedyInv pref st) : GreedyInv (pref ++ [σ]) (algGreedyStep S st σ) := by
  obtain ⟨hle_pref, hge_rem⟩ := pairwise_node_split hseq
  rcases hinv with ⟨hsub, hcf, hdel, hdon, hdon_rev, hdown_s, hdown_c⟩
  have hsub_app : pref.toFinset ⊆ (pref ++ [σ]).toFinset := fun _ hx ↦
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
  have hkeep d' (hd : st.delConflictsDown ⊆ d')
      (hσd : σ ∉ st.merger → ∃ w ∈ st.merger, InConflict w σ)
      (hdon' : ∀ w ∈ st.merger, st.deleteOnNode = some w.node ∨ ∃ ξ ∈ pref ++ [σ],
        w.node < ξ.node)
      (hds : ∀ m ∈ d', m ∈ st.delConflictsDown ∨ ∃ w ∈ st.merger, IsAncestor w.node m ∧
        w.output ≠ .dir)
      (hdc : (∃ w ∈ st.merger, IsAncestor w.node σ.node ∧ w.output ≠ .dir) → σ.node ∈ d') :
      GreedyInv (pref ++ [σ]) { st with delConflictsDown := d' } :=
    ⟨hsub.trans hsub_app, hcf, fun x hx hxM ↦ (List.mem_append.mp hx).elim (hdel x · hxM) fun h ↦
        let e := List.mem_singleton.mp h; e ▸ hσd (e ▸ hxM), hdon, hdon',
      fun m hm ↦ (hds m hm).elim (hdown_s m) id, fun m hm hw ↦ by
        obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.mp hm; rcases List.mem_append.mp hξ with hp | hs
        exacts [hd (hdown_c _ (List.mem_map_of_mem hp) hw),
          List.mem_singleton.mp hs ▸ hdc (List.mem_singleton.mp hs ▸ hw)]⟩
  rw [algGreedyStep_def]; by_cases hnode : st.deleteOnNode = some σ.node
  · simp only [hnode, ↓reduceIte]; exact hkeep st.delConflictsDown Finset.Subset.rfl
      (fun hσM ↦ let ⟨w, hw, hwn⟩ := hdon σ.node hnode
        ⟨w, hw, inConflict_iff.mpr (.inl ⟨(hσM <| · ▸ hw), hwn⟩)⟩)
      (fun w hw ↦ (hdon_rev w hw).elim .inl fun ⟨ξ, hξ, lt⟩ ↦ .inr ⟨ξ, by simp [hξ], lt⟩)
      (fun _ ↦ .inl) fun hw ↦ let ⟨w₀, hw₀, hw₀n⟩ := hdon σ.node hnode
      hdown_c _ (List.mem_map.mpr ⟨w₀, List.mem_toFinset.mp (hsub hw₀), hw₀n⟩) hw
  · simp only [hnode, ↓reduceIte]
    have hno_node : ∀ w ∈ st.merger, w.node ≠ σ.node := fun w hw heq ↦
      (hdon_rev w hw).elim (fun h1 ↦ hnode (heq ▸ h1))
        fun ⟨ξ, hξ, hlt⟩ ↦ absurd (heq ▸ hle_pref ξ hξ) (not_le_of_gt hlt)
    let hit : Bool :=
      match upMap S σ.node with | none => false | some p => decide (p ∈ st.delConflictsDown)
    have hhit_iff :
        hit = true ↔ ∃ w ∈ st.merger, IsProperAncestor w.node σ.node ∧ w.output ≠ .dir :=
      upMap_hit_props.trans ⟨fun ⟨p, hup, hp⟩ ↦ let ⟨w, hw, hwp, ho⟩ := hdown_s p hp
          ⟨w, hw, isProperAncestor_of_isAncestor_of_isProperAncestor hwp
            (upMap_eq_some_iff.mp hup).2.1, ho⟩,
        fun ⟨w, hw, ha, ho⟩ ↦ by
          obtain ⟨p, hup, _, _, hwp⟩ := exists_upMap_of_mem_of_isProperAncestor
            (Finset.mem_image_of_mem Cmd.node (mem_sortCmdFinset.mp
              (hseq ▸ List.mem_append_left _ (List.mem_toFinset.mp (hsub hw))))) ha
          exact ⟨p, hup, hdown_c p (mem_pref_of_upMap_eq_some hseq hge_rem hup) ⟨w, hw, hwp, ho⟩⟩⟩
    have hgoal d' (hemp : hit = true → σ.output = .empty)
        (hds : ∀ m ∈ d', (m = σ.node ∧ (hit = true ∨ σ.output ≠ .dir)) ∨ m ∈ st.delConflictsDown)
        (hdc : (hit = true ∨ σ.output ≠ .dir) → σ.node ∈ d')
        (hd : st.delConflictsDown ⊆ d') :
        GreedyInv (pref ++ [σ]) ⟨insert σ st.merger, some σ.node, d'⟩ := by
      have hanc w (hw : w ∈ st.merger) (ha : IsProperAncestor w.node σ.node) :
          w.output = .dir ∨ σ.output = .empty := if hh : hit = true then .inr (hemp hh)
        else .inl (by_contra (hh <| hhit_iff.mpr ⟨w, hw, ha, ·⟩))
      have hns w (hw : w ∈ st.merger) (ha : IsProperAncestor σ.node w.node) : False :=
        absurd (hle_pref w (List.mem_toFinset.mp (hsub hw)))
          (not_le_of_gt (IsLexConsistent.lt_of_isProperAncestor ha))
      have hcf' : IsConflictFree (insert σ st.merger) :=
        isConflictFree_iff.mpr fun a b ha hb hc ↦ by
        rcases Finset.mem_insert.mp ha with rfl | haM <;>
          rcases Finset.mem_insert.mp hb with rfl | hbM
        · exact inConflict_irrefl _ hc
        · rcases inConflict_iff.mp hc with ⟨_, hn⟩ | ⟨h1, _⟩ | ⟨h1, ho2, ho1⟩
          exacts [hno_node b hbM hn.symm, hns b hbM h1, (hanc b hbM h1).elim ho2 ho1]
        · rcases inConflict_iff.mp hc with ⟨_, hn⟩ | ⟨h1, ho1, ho2⟩ | ⟨h1, _⟩
          exacts [hno_node a haM hn, (hanc a haM h1).elim ho1 ho2, hns a haM h1]
        · exact (isConflictFree_iff.mp hcf) haM hbM hc
      have hcond w (hw : w ∈ insert σ st.merger) (ha : IsAncestor w.node σ.node)
          (hwo : w.output ≠ .dir) : σ.node ∈ d' := hdc ((Finset.mem_insert.mp hw).elim
        (fun e ↦ .inr (e ▸ hwo)) fun hwM ↦ .inl (hhit_iff.mpr ⟨w, hwM,
          isProperAncestor_iff_isAncestor_and_ne.mpr ⟨ha, hno_node w hwM⟩, hwo⟩))
      refine ⟨Finset.insert_subset (by simp) (hsub.trans hsub_app), hcf', fun x hx hxM ↦
          (List.mem_append.mp hx).elim (fun hx' ↦ (hdel x hx'
            (hxM <| Finset.mem_insert_of_mem ·)).imp fun _ ⟨hw, hc⟩ ↦
              ⟨Finset.mem_insert_of_mem hw, hc⟩)
          (fun hxs ↦ absurd (Finset.mem_insert_self σ st.merger)
            (List.mem_singleton.mp hxs ▸ hxM)),
        fun _ hm ↦ ⟨σ, Finset.mem_insert_self _ _, Option.some.inj hm⟩, fun w hw ↦
          (Finset.mem_insert.mp hw).elim (fun e ↦ .inl (e ▸ rfl)) fun hw' ↦ .inr ⟨σ, by simp,
            lt_of_le_of_ne (hle_pref w (List.mem_toFinset.mp (hsub hw'))) (hno_node w hw')⟩,
        fun m hm ↦ (hds m hm).elim (fun h ↦ h.1.symm ▸ h.2.elim
          (fun hh ↦ (hhit_iff.mp hh).imp fun _ ⟨hw, ha, ho⟩ ↦
            ⟨Finset.mem_insert_of_mem hw, isAncestor_of_isProperAncestor ha, ho⟩)
          fun hσd ↦ ⟨σ, Finset.mem_insert_self _ _, isAncestor_refl _, hσd⟩)
          fun hm' ↦ (hdown_s m hm').imp fun _ ⟨hw, ha, ho⟩ ↦
            ⟨Finset.mem_insert_of_mem hw, ha, ho⟩,
        fun m hm ⟨w, hw, ha, ho⟩ ↦ by
          obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.mp hm; rcases List.mem_append.mp hξ with hξp | hξs
          · rcases Finset.mem_insert.mp hw with rfl | hw'
            exacts [le_antisymm (hle_pref ξ hξp) (le_of_isAncestor ha) ▸
              hcond _ (Finset.mem_insert_self _ _) (isAncestor_refl _) ho,
              hd (hdown_c ξ.node (List.mem_map_of_mem hξp) ⟨w, hw', ha, ho⟩)]
          · rw [List.mem_singleton.mp hξs] at ha ⊢; exact hcond w hw ha ho⟩
    split_ifs with hhit hne_emp hσd
    · obtain ⟨w, hw, ha, ho⟩ := hhit_iff.mp hhit
      exact hkeep _ (Finset.subset_insert _ _)
        (fun _ ↦ ⟨w, hw, inConflict_iff.mpr (.inr (.inl ⟨ha, ho, hne_emp⟩))⟩)
        (fun u hu ↦ .inr ⟨σ, by simp, lt_of_le_of_ne
          (hle_pref u (List.mem_toFinset.mp (hsub hu))) (hno_node u hu)⟩)
        (fun m hm ↦ (Finset.mem_insert.mp hm).elim (· ▸ .inr
          ⟨w, hw, isAncestor_of_isProperAncestor ha, ho⟩) .inl) fun _ ↦ Finset.mem_insert_self _ _
    · exact hgoal _ (fun _ ↦ of_not_not hne_emp) (fun _ hm ↦ (Finset.mem_insert.mp hm).elim
        (fun h ↦ .inl ⟨h, .inl hhit⟩) .inr) (fun _ ↦ Finset.mem_insert_self _ _)
        (Finset.subset_insert _ _)
    · exact hgoal _ (fun h ↦ absurd h hhit) (fun _ hm ↦ (Finset.mem_insert.mp hm).elim
        (fun h ↦ .inl ⟨h, .inr hσd⟩) .inr) (fun _ ↦ Finset.mem_insert_self _ _)
        (Finset.subset_insert _ _)
    · exact hgoal _ (fun h ↦ absurd h hhit) (fun _ ↦ .inr)
        (fun h ↦ absurd h (not_or.mpr ⟨hhit, hσd⟩)) Finset.Subset.rfl

private lemma algGreedyMerger_greedyInv {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] (S : Finset (Cmd N C)) :
    GreedyInv (sortCmdFinset S) ((sortCmdFinset S).foldl (algGreedyStep S) ⟨∅, none, ∅⟩) :=
  foldl_take_inv _ _ _ GreedyInv (by simp [GreedyInv]) fun _ _ _ _ ↦ greedyInv_step

/-- Every command in `algGreedyMerger S` belongs to `S`. -/
theorem algGreedyMerger_subset {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] (S : Finset (Cmd N C)) : algGreedyMerger S ⊆ S := by
  rw [algGreedyMerger_def, algGreedyMergerScan_def]
  exact fun _ hx ↦ mem_sortCmdFinset.mp (List.mem_toFinset.mp ((algGreedyMerger_greedyInv S).1 hx))

/-- `algGreedyMerger S` is conflict-free. -/
theorem isConflictFree_algGreedyMerger {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] (S : Finset (Cmd N C)) :
    IsConflictFree (algGreedyMerger S) := by
  rw [algGreedyMerger_def, algGreedyMergerScan_def]; exact (algGreedyMerger_greedyInv S).2.1

/-- Any command in `S \ algGreedyMerger S` conflicts with some command in `algGreedyMerger S`. -/
theorem exists_inConflict_of_not_mem_algGreedyMerger {N C : Type*} [ForestNamespace N]
    [LinearOrder N] [IsLexConsistent N] [DecidableEq C] {S : Finset (Cmd N C)} {x : Cmd N C}
    (hxS : x ∈ S) (hxM : x ∉ algGreedyMerger S) : ∃ w ∈ algGreedyMerger S, InConflict w x := by
  rw [algGreedyMerger_def, algGreedyMergerScan_def] at hxM ⊢
  exact (algGreedyMerger_greedyInv S).2.2.1 x (mem_sortCmdFinset.mpr hxS) hxM

/-- `algGreedyMerger S` is a maximal conflict-free subset of `S`. -/
theorem maximal_isConflictFree_algGreedyMerger {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] (S : Finset (Cmd N C)) :
    IsConflictFree (algGreedyMerger S) ∧
      ∀ M', M' ⊆ S → IsConflictFree M' → algGreedyMerger S ⊆ M' → M' = algGreedyMerger S := by
  refine ⟨isConflictFree_algGreedyMerger S, fun M' hM'S hM'cf hsub ↦
    Finset.Subset.antisymm (fun x hxM' ↦ by_contra fun hxM ↦ ?_) hsub⟩
  obtain ⟨w, hwM, hc⟩ := exists_inConflict_of_not_mem_algGreedyMerger (hM'S hxM') hxM
  exact (isConflictFree_iff.mp hM'cf) (hsub hwM) hxM' hc

/-- Any command in `S` that conflicts with no command in `S` belongs to `algGreedyMerger S`. -/
theorem subset_algGreedyMerger_of_no_conflict {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] {S C₀ : Finset (Cmd N C)} (hC₀S : C₀ ⊆ S)
    (hnc : ∀ c ∈ C₀, ∀ x ∈ S, ¬ InConflict c x) : C₀ ⊆ algGreedyMerger S := fun c hc ↦
  by_contra fun hcM ↦
    let ⟨w, hwM, hconf⟩ := exists_inConflict_of_not_mem_algGreedyMerger (hC₀S hc) hcM
    hnc c hc w (algGreedyMerger_subset S hwM) (inConflict_symm.mp hconf)

/-- On an already conflict-free set `S`, `algGreedyMerger S = S`. -/
theorem algGreedyMerger_eq_self_of_isConflictFree {N C : Type*} [ForestNamespace N]
    [LinearOrder N] [IsLexConsistent N] [DecidableEq C] {S : Finset (Cmd N C)}
    (hcf : IsConflictFree S) : algGreedyMerger S = S :=
  Finset.Subset.antisymm (algGreedyMerger_subset S) (subset_algGreedyMerger_of_no_conflict
    Finset.Subset.rfl fun _ hc _ hx ↦ (isConflictFree_iff.mp hcf) hc hx)

/-! ### 2. Linear Upward/Downward Conflict Filter and Randomized `C`-Extension -/

/-- Upward conflict-flag marking (`\label{sec:algorithms}`, lines 1561–1566): follows `upMap U`
upwards from `cand` and halts immediately when encountering a node already in `fl`. -/
noncomputable def algFilterUpMark {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (cand : Option N) (fl : Finset N) : Finset N :=
  match cand with
  | none => fl
  | some p => if p ∈ fl then fl else algFilterUpMark U (upMap U p) (insert p fl)
termination_by match cand with | none => 0 | some p => depth p + 1
decreasing_by exact upMap_decreasing

@[simp] theorem algFilterUpMark_none {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (fl : Finset N) : algFilterUpMark U none fl = fl := by
  rw [algFilterUpMark]

theorem algFilterUpMark_some {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (p : N) (fl : Finset N) :
    algFilterUpMark U (some p) fl =
      if p ∈ fl then fl else algFilterUpMark U (upMap U p) (insert p fl) := by
  conv_lhs => rw [algFilterUpMark]

theorem algFilterUpMark_def {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (cand : Option N) (fl : Finset N) :
    algFilterUpMark U cand fl = match cand with
      | none => fl
      | some p => if p ∈ fl then fl else algFilterUpMark U (upMap U p) (insert p fl) :=
  match cand with | none => algFilterUpMark_none U fl | some p => algFilterUpMark_some U p fl

/-- Exact number of `upMap` flag-checks performed by `algFilterUpMark`. -/
noncomputable def algFilterUpMarkSteps {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (cand : Option N) (fl : Finset N) : ℕ :=
  match cand with
  | none => 0
  | some p => if p ∈ fl then 1 else 1 + algFilterUpMarkSteps U (upMap U p) (insert p fl)
termination_by match cand with | none => 0 | some p => depth p + 1
decreasing_by exact upMap_decreasing

@[simp] theorem algFilterUpMarkSteps_none {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (fl : Finset N) : algFilterUpMarkSteps U none fl = 0 := by
  rw [algFilterUpMarkSteps]

theorem algFilterUpMarkSteps_some {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (p : N) (fl : Finset N) :
    algFilterUpMarkSteps U (some p) fl =
      if p ∈ fl then 1 else 1 + algFilterUpMarkSteps U (upMap U p) (insert p fl) := by
  conv_lhs => rw [algFilterUpMarkSteps]

theorem algFilterUpMarkSteps_def {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (cand : Option N) (fl : Finset N) :
    algFilterUpMarkSteps U cand fl = match cand with
      | none => 0
      | some p => if p ∈ fl then 1 else 1 + algFilterUpMarkSteps U (upMap U p) (insert p fl) :=
  match cand with
  | none => algFilterUpMarkSteps_none U fl | some p => algFilterUpMarkSteps_some U p fl

/-- Monotonicity of `algFilterUpMark` with respect to `fl`. -/
theorem subset_algFilterUpMark {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) :
    ∀ (cand : Option N) (fl : Finset N), fl ⊆ algFilterUpMark U cand fl :=
  upMap_rec U (fun _ ↦ by rw [algFilterUpMark_none]) fun p ih fl ↦ by
    rw [algFilterUpMark_some]; split_ifs
    exacts [Finset.Subset.rfl, (Finset.subset_insert p fl).trans (ih (insert p fl))]

private lemma algFilterUpMark_mem_anc {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) : ∀ (cand : Option N) (fl : Finset N) (m : N),
      m ∈ algFilterUpMark U cand fl → m ∈ fl ∨ ∃ q, cand = some q ∧ IsAncestor m q :=
  upMap_rec U (fun _ _ hm ↦ .inl (by rwa [algFilterUpMark_none] at hm)) fun p ih fl m hm ↦ by
    rw [algFilterUpMark_some] at hm; split_ifs at hm; · exact .inl hm
    exact (ih (insert p fl) m hm).elim (fun h ↦ (Finset.mem_insert.mp h).elim
        (fun e ↦ .inr ⟨m, e ▸ rfl, isAncestor_refl _⟩) .inl) fun ⟨q, hup, hmq⟩ ↦
      .inr ⟨p, rfl, isAncestor_trans hmq (isAncestor_of_isProperAncestor
        (upMap_eq_some_iff.mp hup).2.1)⟩

/-- `algFilterUpMark` stays within `U.image Cmd.node` whenever `fl` and `cand` do. -/
theorem algFilterUpMark_subset_image {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) : ∀ (cand : Option N) (fl : Finset N),
      fl ⊆ U.image Cmd.node → (∀ q, cand = some q → q ∈ U.image Cmd.node) →
      algFilterUpMark U cand fl ⊆ U.image Cmd.node :=
  upMap_rec U (fun _ hfl _ ↦ by rwa [algFilterUpMark_none]) fun p ih fl hfl hq ↦ by
    rw [algFilterUpMark_some]; split_ifs
    exacts [hfl, ih (insert p fl) (Finset.insert_subset (hq p rfl) hfl)
      fun _ hup ↦ (upMap_eq_some_iff.mp hup).1]

private lemma algFilterUpMark_insert_of_isProperAncestor {N C : Type*} [ForestNamespace N]
    [DecidableEq N] (U : Finset (Cmd N C)) :
    ∀ (cand : Option N) (fl : Finset N) (p : N), (∀ q, cand = some q → IsProperAncestor q p) →
      algFilterUpMark U cand (insert p fl) = insert p (algFilterUpMark U cand fl) :=
  upMap_rec U (fun _ _ _ ↦ by simp only [algFilterUpMark_none]) fun q ih fl p hqp ↦ by
    have hqp' := hqp q rfl; rw [algFilterUpMark_some, algFilterUpMark_some]
    simp only [Finset.mem_insert, (isProperAncestor_iff_isAncestor_and_ne.mp hqp').2, false_or]
    split_ifs; · rfl
    rw [Finset.insert_comm q p fl]; exact ih (insert q fl) p
      fun _ hup ↦ isProperAncestor_trans (upMap_eq_some_iff.mp hup).2.1 hqp'

/-- Amortized upper bound on `algFilterUpMarkSteps` in terms of newly inserted flags. -/
theorem algFilterUpMarkSteps_le {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) : ∀ (cand : Option N) (fl : Finset N),
      algFilterUpMarkSteps U cand fl ≤ ((algFilterUpMark U cand fl).card - fl.card) + 1 :=
  upMap_rec U (fun _ ↦ by rw [algFilterUpMarkSteps_none, algFilterUpMark_none]; omega)
    fun p ih fl ↦ by
      rw [algFilterUpMarkSteps_some, algFilterUpMark_some]; split_ifs with hp; · omega
      have := ih (insert p fl); have := Finset.card_insert_of_notMem hp
      have := Finset.card_le_card (subset_algFilterUpMark U (upMap U p) (insert p fl)); omega

/-- An upward flag set `fl` is `upMap U`-closed when every `upMap U`-ancestor of a flagged
node is also flagged. -/
def UpFlagClosed {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (fl : Finset N) : Prop :=
  ∀ a b, upMap U a = some b → a ∈ fl → b ∈ fl

theorem upFlagClosed_iff {N C : Type*} [ForestNamespace N] [DecidableEq N]
    {U : Finset (Cmd N C)} {fl : Finset N} :
    UpFlagClosed U fl ↔ ∀ a b, upMap U a = some b → a ∈ fl → b ∈ fl := Iff.rfl

/-- `algFilterUpMark` preserves `UpFlagClosed`. -/
theorem upFlagClosed_of_algFilterUpMark {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) : ∀ (cand : Option N) (fl : Finset N),
      UpFlagClosed U fl → UpFlagClosed U (algFilterUpMark U cand fl) :=
  upMap_rec U (fun _ hcl ↦ by rwa [algFilterUpMark_none]) fun p ih fl hcl ↦ by
    rw [algFilterUpMark_some]; split_ifs; · exact hcl
    rw [algFilterUpMark_insert_of_isProperAncestor U (upMap U p) fl p
      fun _ hup ↦ (upMap_eq_some_iff.mp hup).2.1]
    intro a b hab ha; refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rw [hab, algFilterUpMark_some]; split_ifs with hq
      exacts [hq, subset_algFilterUpMark U (upMap U b) (insert b fl) (Finset.mem_insert_self _ _)]
    · exact ih fl hcl a b hab ha'

private lemma mem_of_upFlagClosed_of_isAncestor {N C : Type*} [ForestNamespace N] [DecidableEq N]
    {U : Finset (Cmd N C)} {fl : Finset N} (hcl : UpFlagClosed U fl) :
    ∀ k (p m : N), depth p = k → p ∈ fl → m ∈ U.image Cmd.node → IsAncestor m p → m ∈ fl := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  rintro p m rfl hp hm hmp; rcases isAncestor_iff_isProperAncestor_or_eq.mp hmp with hmp' | rfl
  · obtain ⟨q, hup, _, hqp, hmq⟩ := exists_upMap_of_mem_of_isProperAncestor hm hmp'
    exact ih (depth q) (depth_lt_of_isProperAncestor hqp) q m rfl (hcl p q hup hp) hm hmq
  · exact hp

/-- Exact membership characterization of `algFilterUpMark` on `UpFlagClosed` sets. -/
theorem mem_algFilterUpMark_iff {N C : Type*} [ForestNamespace N] [DecidableEq N]
    {U : Finset (Cmd N C)} : ∀ (cand : Option N) (fl : Finset N),
      UpFlagClosed U fl → (∀ q, cand = some q → q ∈ U.image Cmd.node) →
      ∀ m ∈ U.image Cmd.node,
        m ∈ algFilterUpMark U cand fl ↔ m ∈ fl ∨ ∃ q, cand = some q ∧ IsAncestor m q :=
  upMap_rec U (fun _ _ _ m _ ↦ by rw [algFilterUpMark_none]; simp) fun p ih fl hcl _ m hm ↦ by
    refine ⟨fun h ↦ (algFilterUpMark_mem_anc U (some p) fl m h).elim .inl .inr, ?_⟩
    rintro (hmfl | ⟨q, hqp, hmq⟩); · exact subset_algFilterUpMark U (some p) fl hmfl
    rw [← Option.some.inj hqp] at hmq; rw [algFilterUpMark_some]; split_ifs with hp
    · exact mem_of_upFlagClosed_of_isAncestor hcl (depth p) p m rfl hp hm hmq
    · rw [algFilterUpMark_insert_of_isProperAncestor U (upMap U p) fl p
        fun _ hup ↦ (upMap_eq_some_iff.mp hup).2.1]
      rcases isAncestor_iff_isProperAncestor_or_eq.mp hmq with hmp' | rfl
      · obtain ⟨r, hup, _, _, hmr⟩ := exists_upMap_of_mem_of_isProperAncestor hm hmp'
        exact Finset.mem_insert_of_mem ((ih fl hcl
          (fun _ hs ↦ (upMap_eq_some_iff.mp hs).1) m hm).mpr (.inr ⟨r, hup, hmr⟩))
      · exact Finset.mem_insert_self _ _

/-- Upward conflict-flag pass over a sorted subset `C` against `U`, accumulating visited nodes and
step counts. -/
noncomputable def algFilterUpScan {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] (U C₀ : Finset (Cmd N C)) : Finset N × ℕ :=
  (sortCmdFinset C₀).foldl (fun acc c ↦
    if c.output ≠ .empty then
      (algFilterUpMark U (upMap U c.node) acc.1,
        acc.2 + algFilterUpMarkSteps U (upMap U c.node) acc.1)
    else acc) (∅, 0)

theorem algFilterUpScan_def {N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    (U C₀ : Finset (Cmd N C)) :
    algFilterUpScan U C₀ = (sortCmdFinset C₀).foldl (fun acc c ↦ if c.output ≠ .empty then
      (algFilterUpMark U (upMap U c.node) acc.1,
        acc.2 + algFilterUpMarkSteps U (upMap U c.node) acc.1)
      else acc) (∅, 0) := by unfold algFilterUpScan; rfl

private lemma algFilterUpScan_foldl_inv {N C : Type*} [ForestNamespace N] [DecidableEq N]
    [DecidableEq C] (U : Finset (Cmd N C)) :
    ∀ (l : List (Cmd N C)) (acc : Finset N × ℕ),
      UpFlagClosed U acc.1 → acc.1 ⊆ U.image Cmd.node →
      let res := l.foldl (fun acc c ↦ if c.output ≠ .empty then
        (algFilterUpMark U (upMap U c.node) acc.1,
          acc.2 + algFilterUpMarkSteps U (upMap U c.node) acc.1) else acc) acc
      UpFlagClosed U res.1 ∧ res.1 ⊆ U.image Cmd.node ∧ acc.1 ⊆ res.1 ∧
        res.2 - acc.2 ≤ (res.1.card - acc.1.card) + l.length ∧ acc.2 ≤ res.2 ∧
        ∀ m ∈ U.image Cmd.node, m ∈ res.1 ↔
          m ∈ acc.1 ∨ ∃ c ∈ l, c.output ≠ .empty ∧ IsProperAncestor m c.node
  | [], _, hcl, hsub => ⟨hcl, hsub, Finset.Subset.rfl, by simp, le_rfl, by simp⟩
  | c :: cs, acc, hcl, hsub => by
    dsimp only; rw [List.foldl_cons]; split_ifs with hco
    · obtain ⟨ic, isub, imono, istep, ige, imem⟩ := algFilterUpScan_foldl_inv U cs
        (algFilterUpMark U (upMap U c.node) acc.1,
          acc.2 + algFilterUpMarkSteps U (upMap U c.node) acc.1)
        (upFlagClosed_of_algFilterUpMark U _ _ hcl)
        (algFilterUpMark_subset_image U _ _ hsub fun _ hq ↦ (upMap_eq_some_iff.mp hq).1)
      have := Finset.card_le_card (subset_algFilterUpMark U (upMap U c.node) acc.1)
      have := Finset.card_le_card imono; have := algFilterUpMarkSteps_le U (upMap U c.node) acc.1
      refine ⟨ic, isub, (subset_algFilterUpMark U (upMap U c.node) acc.1).trans imono,
        by simp only [List.length_cons] at *; omega, by dsimp only at ige; omega, fun m hm ↦ ?_⟩
      have hanc : (∃ q, upMap U c.node = some q ∧ IsAncestor m q) ↔
          IsProperAncestor m c.node := by simpa using upMap_if_anc_iff (U := U) True hm
      rw [imem m hm, mem_algFilterUpMark_iff (upMap U c.node) acc.1 hcl
        (fun _ hq ↦ (upMap_eq_some_iff.mp hq).1) m hm, hanc]
      simp only [List.mem_cons]; aesop
    · obtain ⟨ic, isub, imono, istep, ige, imem⟩ := algFilterUpScan_foldl_inv U cs acc hcl hsub
      exact ⟨ic, isub, imono, by simp only [List.length_cons]; omega, ige,
        fun m hm ↦ by rw [imem m hm]; simp [List.mem_cons, hco]⟩

/-- Total upward flag-check steps in `algFilterUpScan U C₀` is at most `C₀.card + U.card`. -/
theorem algFilterUpScan_steps_le {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] (U C₀ : Finset (Cmd N C)) :
    (algFilterUpScan U C₀).2 ≤ C₀.card + (U.image Cmd.node).card ∧
      (algFilterUpScan U C₀).2 ≤ C₀.card + U.card := by
  obtain ⟨_, hsub, _, hsteps, _, _⟩ := algFilterUpScan_foldl_inv U (sortCmdFinset C₀) (∅, 0)
    (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)) (Finset.empty_subset _)
  have hlen : (sortCmdFinset C₀).length = C₀.card := by
    rw [← List.toFinset_card_of_nodup (nodup_sortCmdFinset C₀), toFinset_sortCmdFinset]
  have := Finset.card_le_card hsub; simp only [Finset.card_empty, Nat.sub_zero, hlen] at hsteps
  have hle1 : (algFilterUpScan U C₀).2 ≤ C₀.card + (U.image Cmd.node).card := by
    rw [algFilterUpScan_def]; omega
  exact ⟨hle1, hle1.trans (Nat.add_le_add_left Finset.card_image_le C₀.card)⟩

private lemma algFilterUpScan_spec {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] (U C₀ : Finset (Cmd N C)) :
    UpFlagClosed U (algFilterUpScan U C₀).1 ∧ (algFilterUpScan U C₀).1 ⊆ U.image Cmd.node ∧
      ∀ m ∈ U.image Cmd.node, m ∈ (algFilterUpScan U C₀).1 ↔
        ∃ c ∈ C₀, c.output ≠ .empty ∧ IsProperAncestor m c.node := by
  obtain ⟨hcl, hsub, _, _, _, hmem⟩ := algFilterUpScan_foldl_inv U (sortCmdFinset C₀) (∅, 0)
    (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)) (Finset.empty_subset _)
  rw [algFilterUpScan_def]
  exact ⟨hcl, hsub, fun m hm ↦ by simpa [mem_sortCmdFinset] using hmem m hm⟩

/-- Top-down linear conflict-filter step against `C₀`, using precomputed `upFl` and a
monotonically propagated `downFl`. -/
noncomputable def algFilterStep {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U C₀ : Finset (Cmd N C)) (upFl : Finset N) (st : Finset (Cmd N C) × Finset N)
    (τ : Cmd N C) : Finset (Cmd N C) × Finset N :=
  let downHit : Bool := match upMap U τ.node with | none => false | some p => decide (p ∈ st.2)
  let downFl' := if downHit = true ∨ ∃ c ∈ C₀, c.node = τ.node ∧ c.output ≠ .dir then
    insert τ.node st.2 else st.2
  let conflict : Bool := decide (∃ c ∈ C₀, c.node = τ.node ∧ c ≠ τ) ||
    (downHit && decide (τ.output ≠ .empty)) ||
    (decide (τ.node ∈ upFl) && decide (τ.output ≠ .dir))
  (if conflict then st.1 else insert τ st.1, downFl')

theorem algFilterStep_def {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U C₀ : Finset (Cmd N C)) (upFl : Finset N) (st : Finset (Cmd N C) × Finset N)
    (τ : Cmd N C) :
    algFilterStep U C₀ upFl st τ =
      let downHit : Bool :=
        match upMap U τ.node with | none => false | some p => decide (p ∈ st.2)
      let downFl' := if downHit = true ∨ ∃ c ∈ C₀, c.node = τ.node ∧ c.output ≠ .dir then
        insert τ.node st.2 else st.2
      let conflict : Bool := decide (∃ c ∈ C₀, c.node = τ.node ∧ c ≠ τ) ||
        (downHit && decide (τ.output ≠ .empty)) ||
        (decide (τ.node ∈ upFl) && decide (τ.output ≠ .dir))
      (if conflict then st.1 else insert τ st.1, downFl') := by unfold algFilterStep; rfl

/-- Two-pass linear-time filter retaining all commands in `U` compatible with every command in
`C₀` (`\label{sec:algorithms}`, lines 1558–1566). -/
noncomputable def algFilterAgainst {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] (U C₀ : Finset (Cmd N C)) : Finset (Cmd N C) :=
  let upFl := (algFilterUpScan U C₀).1
  ((sortCmdFinset U).foldl (algFilterStep U C₀ upFl) (∅, ∅)).1

theorem algFilterAgainst_def {N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    (U C₀ : Finset (Cmd N C)) :
    algFilterAgainst U C₀ =
      ((sortCmdFinset U).foldl (algFilterStep U C₀ (algFilterUpScan U C₀).1) (∅, ∅)).1 := by
  unfold algFilterAgainst; rfl

/-- Exact membership characterization of `algFilterAgainst`: when `C₀ ⊆ U`, a command `τ`
survives `algFilterAgainst U C₀` iff `τ ∈ U` and `τ` conflicts with no command in `C₀`. -/
theorem mem_algFilterAgainst_iff {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] {U C₀ : Finset (Cmd N C)} (hCU : C₀ ⊆ U)
    {τ : Cmd N C} : τ ∈ algFilterAgainst U C₀ ↔ τ ∈ U ∧ ∀ c ∈ C₀, ¬ InConflict c τ := by
  obtain ⟨_, _, hup_spec⟩ := algFilterUpScan_spec U C₀; let upFl := (algFilterUpScan U C₀).1
  let Inv : List (Cmd N C) → Finset (Cmd N C) × Finset N → Prop := fun pref st ↦
    (∀ x, x ∈ st.1 ↔ x ∈ pref ∧ ∀ c ∈ C₀, ¬ InConflict c x) ∧
    (∀ m ∈ st.2, ∃ c ∈ C₀, IsAncestor c.node m ∧ c.output ≠ .dir) ∧
    ∀ m ∈ pref.map Cmd.node, (∃ c ∈ C₀, IsAncestor c.node m ∧ c.output ≠ .dir) → m ∈ st.2
  have hstep pref τ rem st (hseq : pref ++ τ :: rem = sortCmdFinset U) (hi : Inv pref st) :
      Inv (pref ++ [τ]) (algFilterStep U C₀ upFl st τ) := by
    rcases hi with ⟨hres, hds, hdc⟩; obtain ⟨_, hge_rem⟩ := pairwise_node_split hseq
    have hτU : τ ∈ U := mem_sortCmdFinset.mp (hseq ▸ List.mem_append_right _ (by simp))
    have hdh : (match upMap U τ.node with | none => false | some p => decide (p ∈ st.2)) =
        true ↔ ∃ c ∈ C₀, IsProperAncestor c.node τ.node ∧ c.output ≠ .dir :=
      upMap_hit_props.trans ⟨fun ⟨p, hup, hp⟩ ↦ let ⟨c, hc, hcp, hco⟩ := hds p hp
          ⟨c, hc, isProperAncestor_of_isAncestor_of_isProperAncestor hcp
            (upMap_eq_some_iff.mp hup).2.1, hco⟩,
        fun ⟨c, hc, ha, ho⟩ ↦ by
          obtain ⟨p, hup, _, _, hcp⟩ := exists_upMap_of_mem_of_isProperAncestor
            (Finset.mem_image_of_mem Cmd.node (hCU hc)) ha
          exact ⟨p, hup, hdc p (mem_pref_of_upMap_eq_some hseq hge_rem hup) ⟨c, hc, hcp, ho⟩⟩⟩
    have huh : τ.node ∈ upFl ↔ ∃ c ∈ C₀, IsProperAncestor τ.node c.node ∧ c.output ≠ .empty :=
      (hup_spec τ.node (Finset.mem_image_of_mem Cmd.node hτU)).trans
        (exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm)
    have hcf : (decide (∃ c ∈ C₀, c.node = τ.node ∧ c ≠ τ) ||
        ((match upMap U τ.node with | none => false | some p => decide (p ∈ st.2)) &&
          decide (τ.output ≠ .empty)) || (decide (τ.node ∈ upFl) && decide (τ.output ≠ .dir))) =
        true ↔ ∃ c ∈ C₀, InConflict c τ := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hdh, huh, inConflict_iff]
      constructor
      · rintro ((⟨c, hc, h1, h2⟩ | ⟨⟨c, hc, h1, h2⟩, h3⟩) | ⟨⟨c, hc, h1, h2⟩, h3⟩)
        exacts [⟨c, hc, .inl ⟨h2, h1⟩⟩, ⟨c, hc, .inr (.inl ⟨h1, h2, h3⟩)⟩,
          ⟨c, hc, .inr (.inr ⟨h1, h3, h2⟩)⟩]
      · rintro ⟨c, hc, h | h | h⟩
        exacts [.inl (.inl ⟨c, hc, h.2, h.1⟩), .inl (.inr ⟨⟨c, hc, h.1, h.2.1⟩, h.2.2⟩),
          .inr ⟨⟨c, hc, h.1, h.2.2⟩, h.2.1⟩]
    rw [algFilterStep_def]; dsimp only
    refine ⟨fun x ↦ ?_, fun m hm ↦ ?_, fun m hm ⟨c, hc, ha, ho⟩ ↦ ?_⟩
    · dsimp only; split_ifs with hc
      · rw [hres x, List.mem_append, List.mem_singleton]
        exact ⟨fun ⟨hx, ha⟩ ↦ ⟨.inl hx, ha⟩, fun ⟨hx, ha⟩ ↦
          ⟨hx.elim id fun h ↦ let ⟨c, hcC, h'⟩ := hcf.mp hc; absurd h' (h ▸ ha c hcC), ha⟩⟩
      · rw [Finset.mem_insert, hres x, List.mem_append, List.mem_singleton]
        exact ⟨by rintro (rfl | ⟨hx, ha⟩); exacts [⟨.inr rfl, fun c hcC h' ↦
            hc (hcf.mpr ⟨c, hcC, h'⟩)⟩, ⟨.inl hx, ha⟩],
          fun ⟨hx, ha⟩ ↦ hx.elim (fun h ↦ .inr ⟨h, ha⟩) .inl⟩
    · dsimp only at hm; split_ifs at hm with hd; swap; · exact hds m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'; swap; · exact hds m hm'
      rcases hd with h | ⟨c, hc, hcn, ho⟩
      · obtain ⟨c, hc, ha, ho⟩ := hdh.mp h; exact ⟨c, hc, isAncestor_of_isProperAncestor ha, ho⟩
      · exact ⟨c, hc, hcn ▸ isAncestor_refl _, ho⟩
    · dsimp only; obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_append.mp hξ with hp | hs
      · have hm := hdc ξ.node (List.mem_map_of_mem hp) ⟨c, hc, ha, ho⟩
        split_ifs; exacts [Finset.mem_insert_of_mem hm, hm]
      · rw [List.mem_singleton.mp hs] at ha ⊢
        split_ifs with hd; · exact Finset.mem_insert_self _ _
        exact absurd ((isAncestor_iff_isProperAncestor_or_eq.mp ha).elim
          (fun h ↦ .inl (hdh.mpr ⟨c, hc, h, ho⟩)) fun h ↦ .inr ⟨c, hc, h, ho⟩) hd
  rw [algFilterAgainst_def]; simpa [mem_sortCmdFinset] using (foldl_take_inv (sortCmdFinset U)
    (algFilterStep U C₀ upFl) (∅, ∅) Inv ⟨fun _ ↦ by simp, by simp, by simp⟩ hstep).1 τ

/-- Exact correctness of `algFilterAgainst`: when `C₀ ⊆ U`, `algFilterAgainst U C₀` equals
`U.filter (fun τ ↦ ∀ c ∈ C₀, ¬ InConflict c τ)`. -/
theorem algFilterAgainst_eq_filter {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] {U C₀ : Finset (Cmd N C)} (hCU : C₀ ⊆ U)
    [DecidablePred (fun τ ↦ ∀ c ∈ C₀, ¬ InConflict c τ)] :
    algFilterAgainst U C₀ = U.filter (fun τ ↦ ∀ c ∈ C₀, ¬ InConflict c τ) := by
  ext x; simp [mem_algFilterAgainst_iff hCU]

/-- Canonical-subset extension merger algorithm (`\label{sec:algorithms}` /
`\label{sec:all-mergers}`, lines 1556–1566, 1911–1918): filters `⋃ᵢ Aᵢ` against `C₀` and runs the
greedy scan `algGreedyMerger`. -/
noncomputable def algExtendMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] [Fintype ι] (A : ι → Finset (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    Finset (Cmd N C) :=
  algGreedyMerger (algFilterAgainst (Finset.univ.biUnion A) C₀)

theorem algExtendMerger_def {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] (A : ι → Finset (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    algExtendMerger A C₀ =
      algGreedyMerger (algFilterAgainst (Finset.univ.biUnion A) C₀) := by
  unfold algExtendMerger; rfl

/-- Randomized canonical-subset `C`-extension characterization (`\label{sec:all-mergers}`, lines
1913–1918): guesses a subset `C₀ ⊆ ⋃ᵢ Aᵢ`, tests canonicity via `algCheckCanonicalSet`, and
extends `C₀` if canonical or falls back to `algGreedyMerger`. -/
def AlgRandExtendMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] (A : ι → Finset (Cmd N C)) (M : Finset (Cmd N C)) : Prop :=
  ∃ C₀ ⊆ Finset.univ.biUnion A,
    M = if algCheckCanonicalSet C₀ then algExtendMerger A C₀
        else algGreedyMerger (Finset.univ.biUnion A)

theorem algRandExtendMerger_def {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)} :
    AlgRandExtendMerger A M ↔ ∃ C₀ ⊆ Finset.univ.biUnion A,
      M = if algCheckCanonicalSet C₀ then algExtendMerger A C₀
          else algGreedyMerger (Finset.univ.biUnion A) := Iff.rfl

/-- `algGreedyMerger (⋃ᵢ Aᵢ)` always produces a valid merger when `A` is jointly refluent. -/
theorem isMerger_algGreedyMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) : IsMerger A (algGreedyMerger (Finset.univ.biUnion A)) :=
  (isMerger_iff_maximal_isConflictFree hjr (algGreedyMerger_subset _)).mpr
    (maximal_isConflictFree_algGreedyMerger _)

/-- Every canonical subset `C₀ ⊆ ⋃ᵢ Aᵢ` is extended to a merger by `algExtendMerger A C₀`. -/
theorem subset_algExtendMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] (A : ι → Finset (Cmd N C))
    {C₀ : Finset (Cmd N C)} (hCU : C₀ ⊆ Finset.univ.biUnion A) (hcan : IsCanonicalSet C₀) :
    C₀ ⊆ algExtendMerger A C₀ := by
  have hcf := isConflictFree_of_isCanonicalSet hcan; rw [algExtendMerger_def]
  exact subset_algGreedyMerger_of_no_conflict (fun c hc ↦ (mem_algFilterAgainst_iff hCU).mpr
      ⟨hCU hc, fun c' hc' ↦ (isConflictFree_iff.mp hcf) hc' hc⟩)
    fun c hc x hx ↦ ((mem_algFilterAgainst_iff hCU).mp hx).2 c hc

/-- For any canonical subset `C₀ ⊆ ⋃ᵢ Aᵢ` of jointly refluent `A`, `algExtendMerger A C₀` is a
merger of `A`. -/
theorem isMerger_algExtendMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {C₀ : Finset (Cmd N C)} (hCU : C₀ ⊆ Finset.univ.biUnion A)
    (hcan : IsCanonicalSet C₀) : IsMerger A (algExtendMerger A C₀) := by
  let U := Finset.univ.biUnion A; rw [algExtendMerger_def]
  refine (isMerger_iff_maximal_isConflictFree hjr fun x hx ↦ ((mem_algFilterAgainst_iff hCU).mp
    (algGreedyMerger_subset _ hx)).1).mpr ⟨isConflictFree_algGreedyMerger _,
    fun M' hM'U hM'cf hMM' ↦ Finset.Subset.antisymm (fun x hxM' ↦ by_contra fun hxM ↦ ?_) hMM'⟩
  by_cases hxf : x ∈ algFilterAgainst U C₀
  · obtain ⟨w, hw, hc⟩ := exists_inConflict_of_not_mem_algGreedyMerger hxf hxM
    exact (isConflictFree_iff.mp hM'cf) (hMM' hw) hxM' hc
  · have hex : ∃ c ∈ C₀, InConflict c x := by
      by_contra h; push Not at h
      exact hxf ((mem_algFilterAgainst_iff hCU).mpr ⟨hM'U hxM', h⟩)
    obtain ⟨c, hcC, hc⟩ := hex
    exact (isConflictFree_iff.mp hM'cf)
      (hMM' ((algExtendMerger_def A C₀ ▸ subset_algExtendMerger A hCU hcan) hcC)) hxM' hc

/-- When `M` is already a merger of `A`, `algExtendMerger A M = M`. -/
theorem algExtendMerger_eq_self_of_isMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {M : Finset (Cmd N C)} (hM : IsMerger A M) :
    algExtendMerger A M = M := by
  obtain ⟨hMU, _, _⟩ := isMerger_iff.mp hM
  obtain ⟨hMcf, hMmax⟩ := (isMerger_iff_maximal_isConflictFree hjr hMU).mp hM
  have hfilt : algFilterAgainst (Finset.univ.biUnion A) M = M := Finset.Subset.antisymm
    (fun x hx ↦ by
      obtain ⟨hxU, hno⟩ := (mem_algFilterAgainst_iff hMU).mp hx; by_contra hxM
      have hcf' : IsConflictFree (insert x M) := isConflictFree_iff.mpr fun a b ha hb hc ↦ by
        rcases Finset.mem_insert.mp ha with rfl | haM <;>
          rcases Finset.mem_insert.mp hb with rfl | hbM
        exacts [inConflict_irrefl _ hc, hno b hbM (inConflict_symm.mp hc),
          hno a haM hc, (isConflictFree_iff.mp hMcf) haM hbM hc]
      exact hxM (hMmax (insert x M) (Finset.insert_subset hxU hMU) hcf'
        (Finset.subset_insert _ _) ▸ Finset.mem_insert_self x M))
    (fun x hx ↦ (mem_algFilterAgainst_iff hMU).mpr ⟨hMU hx,
      fun w hw ↦ (isConflictFree_iff.mp hMcf) hw hx⟩)
  rw [algExtendMerger_def, hfilt]; exact algGreedyMerger_eq_self_of_isConflictFree hMcf

/-- `AlgRandExtendMerger A M` generates all and only the mergers of jointly refluent `A`. -/
theorem algRandExtendMerger_iff_isMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) (M : Finset (Cmd N C)) :
    AlgRandExtendMerger A M ↔ IsMerger A M := by
  constructor
  · rintro ⟨C₀, hCU, rfl⟩; by_cases hchk : algCheckCanonicalSet C₀ = true
    · simpa [hchk] using
        isMerger_algExtendMerger hjr hCU ((algCheckCanonicalSet_eq_true_iff C₀).mp hchk)
    · simpa [hchk] using isMerger_algGreedyMerger hjr
  · intro hM; obtain ⟨hMU, hMcan, _⟩ := isMerger_iff.mp hM
    exact ⟨M, hMU, by simp [(algCheckCanonicalSet_eq_true_iff M).mpr hMcan,
      algExtendMerger_eq_self_of_isMerger hjr hM]⟩

end Papers.arxiv_2302_09666
end
