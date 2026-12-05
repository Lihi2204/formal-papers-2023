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
public import Papers.arxiv_2302_09666.BasicAlgorithms
public import Papers.arxiv_2302_09666.OperationalSync

/-!
# Greedy Merger Generation, Non-Universality, and Extending a Canonical Subset

Section 4.4 (`\label{subsec:merger}`, lines 1467–1567) of `arXiv:2302.09666v1`, under standard
Lean axioms: Algorithm 5 (`algMerger`, `isMerger_of_algMerger`), non-universality on `ex3A`
(`AlgMergerWithChoice`, `eq_ex3M₁_of_algMergerWithChoice`, `algMergerWithChoice_ex3A_ne`), and the
two-pass `C`-extending variant (`algMarkUp`, `algConflictsUp`, `algConflictsUpSteps_le`,
`algConflictsDown`, `algFilterConflictsWith`, `algMergerExtend`, `isMerger_algMergerExtend`).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2302_09666
private lemma algAddUp_measure_lt {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (seq : List (Cmd N C)) (u : Fin seq.length) : (match algAddUp seq u with
      | none => 0 | some v => v.1 + 1) < u.1 + 1 := match h : algAddUp seq u with
  | none => Nat.zero_lt_succ _ | some _ => Nat.succ_lt_succ (algAddUp_lt h)
private lemma algAddUp_ind {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (seq : List (Cmd N C)) (P : Option (Fin seq.length) → Prop) (hnone : P none)
    (hsome : ∀ u, P (algAddUp seq u) → P (some u)) (c : Option (Fin seq.length)) : P c := by
  induction hn : (match c with | none => 0 | some u => u.1 + 1) using Nat.strongRecOn
    generalizing c with | ind _ ih => rcases c with _ | u; exacts [hnone, hsome u (ih _ (hn ▸
      algAddUp_measure_lt seq u) _ rfl)]
private lemma toFinset_take_succ {α : Type*} [DecidableEq α] {xs : List α} {k : ℕ} (hk : k <
    xs.length) : (xs.take (k + 1)).toFinset = insert xs[k] (xs.take k).toFinset := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]; ext
  simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
  exact or_comm
private lemma getElem_mem_take_toFinset {α : Type*} [DecidableEq α] {xs : List α} {k : ℕ}
    {j : Fin xs.length} (hj : j.1 < k) : xs[j] ∈ (xs.take k).toFinset :=
  List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨j, lt_min hj j.2, rfl⟩)
private lemma getElem_mem_image {N C : Type*} [DecidableEq N] [DecidableEq C]
    (seq : List (Cmd N C)) (u : Fin seq.length) : seq[u].node ∈ seq.toFinset.image Cmd.node :=
  Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.getElem_mem u.2))
private lemma node_le_of_pairwise {N C : Type*} [LinearOrder N] {seq : List (Cmd N C)}
    (hs : seq.Pairwise (·.node ≤ ·.node)) {i j : Fin seq.length} (hij : i ≤ j) :
    seq[i].node ≤ seq[j].node := (eq_or_lt_of_le hij).elim (· ▸ le_rfl)
  ((List.pairwise_iff_getElem.mp hs) _ _ i.2 j.2 ·)
private lemma node_le_of_mem_take {N C : Type*} [LinearOrder N] [DecidableEq N] [DecidableEq C]
    {seq : List (Cmd N C)} (hs : seq.Pairwise (·.node ≤ ·.node)) {k : ℕ} (hk : k < seq.length)
    {σ : Cmd N C} (hσ : σ ∈ (seq.take k).toFinset) : σ.node ≤ seq[k].node := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hσ)
  rw [List.length_take, min_eq_left hk.le] at hj; rw [List.getElem_take]
  exact node_le_of_pairwise hs (i := ⟨j, hj.trans hk⟩) (j := ⟨k, hk⟩) hj.le
private lemma isConflictFree_insert {N C : Type*} [ForestNamespace N] [DecidableEq N]
    [DecidableEq C] {M : Finset (Cmd N C)} {w : Cmd N C} (hcf : IsConflictFree M)
    (hw : ∀ τ ∈ M, ¬ InConflict τ w) : IsConflictFree (insert w M) := by
  simp only [isConflictFree_iff, Finset.mem_insert]; rintro _ _ (rfl | ha) (rfl | hb) hc
  exacts [inConflict_irrefl _ hc, hw _ hb (inConflict_symm.mp hc), hw _ ha hc,
    (isConflictFree_iff.mp hcf) ha hb hc]
section AncHelpers
variable {N C : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N] [DecidableEq C]
private lemma algAddUp_lpa {seq : List (Cmd N C)} (hs : seq.Pairwise (·.node ≤ ·.node))
    {i p : Fin seq.length} (hup : algAddUp seq i = some p) : IsProperAncestor seq[p].node
    seq[i].node ∧ ∀ m ∈ seq.toFinset.image Cmd.node, IsProperAncestor m seq[i].node →
    IsAncestor m seq[p].node := (lowestProperAncestor_eq_some_iff.mp
  (lowestProperAncestor_image_eq_some_of_algAddUp_eq_some hs hup).2).2
private lemma exists_algAddUp_anc_iff {seq : List (Cmd N C)} (hs : seq.Pairwise (·.node ≤ ·.node))
    (i : Fin seq.length) {m : N} (hm : m ∈ seq.toFinset.image Cmd.node) : (∃ u, algAddUp seq i =
    some u ∧ IsAncestor m seq[u].node) ↔ IsProperAncestor m seq[i].node := match hup :
    algAddUp seq i with
  | none => iff_of_false (by simp) (lowestProperAncestor_eq_none_iff.mp
      (lowestProperAncestor_image_eq_none_of_algAddUp_eq_none hs hup) m hm)
  | some p => let h := algAddUp_lpa hs hup; ⟨fun ⟨_, hu, hmu⟩ ↦
      isProperAncestor_of_isAncestor_of_isProperAncestor (Option.some.inj hu ▸ hmu) h.1,
      (⟨p, rfl, h.2 m hm ·⟩)⟩
private lemma mem_ite_insert_res_iff {α : Type*} [DecidableEq α] {b : Bool} {x : α}
    {S : Finset α} {P Q : Prop} (hb : b = true ↔ P ∨ Q) (m : α) :
    m ∈ (if b then insert x S else S) ↔ (m = x ∧ (P ∨ Q)) ∨ m ∈ S := by
  by_cases h : b = true <;> [simp [h, hb.mp h]; simp [h, mt hb.mpr h]]
private lemma match_algAddUp_take_iff {seq : List (Cmd N C)} (hs : seq.Pairwise (·.node ≤ ·.node))
    {k : ℕ} (idx : Fin seq.length) (hidx : idx.1 ≤ k) {S : Finset N} {T : Finset (Cmd N C)}
    {P : Cmd N C → Prop} (hT : T ⊆ (seq.take k).toFinset) (hS : ∀ m, m ∈ S ↔ m ∈
      (seq.take k).toFinset.image Cmd.node ∧ ∃ c ∈ T, IsAncestor c.node m ∧ P c) :
    (match algAddUp seq idx with | none => false | some u => decide (seq[u].node ∈ S)) = true ↔
      ∃ c ∈ T, IsProperAncestor c.node seq[idx].node ∧ P c := by
  have hTi {c} (hc : c ∈ T) := Finset.mem_image_of_mem Cmd.node (List.mem_toFinset.mpr
    (List.mem_of_mem_take (List.mem_toFinset.mp (hT hc))))
  rcases hup : algAddUp seq idx with _ | u
  · exact iff_of_false (by simp) fun ⟨c, hc, ha, _⟩ ↦ lowestProperAncestor_eq_none_iff.mp
      (lowestProperAncestor_image_eq_none_of_algAddUp_eq_none hs hup) _ (hTi hc) ha
  · have ⟨h1, h2⟩ := algAddUp_lpa hs hup; simp only [decide_eq_true_eq, hS]; exact ⟨fun ⟨_, c, hc,
      hu, hP⟩ ↦ ⟨c, hc, isProperAncestor_of_isAncestor_of_isProperAncestor hu h1, hP⟩, fun ⟨c, hc,
      ha, hP⟩ ↦ ⟨Finset.mem_image_of_mem _ (getElem_mem_take_toFinset (Nat.lt_of_lt_of_le
      (algAddUp_lt hup) hidx)), c, hc, h2 c.node (hTi hc) ha, hP⟩⟩
private lemma mem_insert_down_iff {seq : List (Cmd N C)} (hs : seq.Pairwise (·.node ≤ ·.node))
    {k : ℕ} (hk : k < seq.length) {S res : Finset N} {T₀ T₁ : Finset (Cmd N C)} {P : Cmd N C →
    Prop} {hc : Prop} (hT₀ : T₀ ⊆ (seq.take k).toFinset) (hdown : ∀ m, m ∈ S ↔ m ∈
    (seq.take k).toFinset.image Cmd.node ∧ ∃ τ ∈ T₀, IsAncestor τ.node m ∧ P τ) (hres : ∀ m,
    m ∈ res ↔ (m = seq[k].node ∧ ((∃ τ ∈ T₀, IsProperAncestor τ.node seq[k].node ∧ P τ) ∨ hc))
    ∨ m ∈ S) (hT₁ : ∀ τ, (τ ∈ T₁ ∧ P τ) ↔ (τ = seq[k] ∧ hc) ∨ (τ ∈ T₀ ∧ P τ)) (m : N) :
    m ∈ res ↔ m ∈ (seq.take (k + 1)).toFinset.image Cmd.node ∧ ∃ τ ∈ T₁, IsAncestor τ.node m ∧
      P τ := by
  have hin {τ} (hτ : τ ∈ T₀) (hP : P τ) := ((hT₁ τ).mpr (.inr ⟨hτ, hP⟩)).1
  rw [hres m, toFinset_take_succ hk, Finset.image_insert, Finset.mem_insert]
  by_cases hmn : m = seq[k].node
  · subst hmn; simp only [true_and, true_or, hdown]; refine ⟨fun h ↦ ?_, fun ⟨τ, hτ, ha, hP⟩ ↦
      ((hT₁ τ).mp ⟨hτ, hP⟩).elim (.inl ∘ .inr ∘ And.right) fun h₀ ↦
        (isAncestor_iff_isProperAncestor_or_eq.mp ha).elim (fun hp ↦ .inl (.inl ⟨τ, h₀.1, hp,
          h₀.2⟩)) (.inr ⟨Finset.mem_image.mpr ⟨τ, hT₀ h₀.1, ·⟩, τ, h₀.1, ha, h₀.2⟩)⟩
    rcases h with (⟨τ, hτ, ha, hP⟩ | hs') | ⟨_, τ, hτ, ha, hP⟩; exacts [⟨τ, hin hτ hP,
      isAncestor_of_isProperAncestor ha, hP⟩, ⟨_, ((hT₁ _).mpr (.inl ⟨rfl, hs'⟩)).1,
      isAncestor_refl _, ((hT₁ _).mpr (.inl ⟨rfl, hs'⟩)).2⟩, ⟨τ, hin hτ hP, ha, hP⟩]
  · simp only [eq_false hmn, false_and, false_or, hdown m]; exact and_congr_right fun hm ↦
      ⟨fun ⟨τ, hτ, ha, hP⟩ ↦ ⟨τ, hin hτ hP, ha, hP⟩, fun ⟨τ, hτ, ha, hP⟩ ↦ ((hT₁ τ).mp
        ⟨hτ, hP⟩).elim (fun ⟨e, _⟩ ↦ absurd ((Finset.mem_image.mp hm).elim fun _ ⟨hy, hyy⟩ ↦
          le_antisymm (hyy ▸ node_le_of_mem_take hs hk hy) (le_of_isAncestor (e ▸ ha))) hmn)
        fun h₀ ↦ ⟨τ, h₀.1, ha, h₀.2⟩⟩
end AncHelpers
/-! ### 1. Greedy Near-Linear Merger Generator -/
/-- Mutable state maintained across the single top-down pass of the greedy merger generator. -/
@[ext] structure AlgMergerState (N C : Type*) where
  /-- Commands selected into the merger so far. -/ merger : Finset (Cmd N C)
  /-- Node of the most recently selected command, used to skip duplicates on the same node. -/
  deleteOnNode : Option N
  /-- Nodes flagged as having a selected non-directory ancestor command. -/
  delConflictsDown : Finset N
section GreedyOps
variable {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
/-- One loop iteration of the greedy merger generator at index `i` of `seq`. -/
def algMergerStep (seq : List (Cmd N C)) (i : Fin seq.length) (st : AlgMergerState N C) :
    AlgMergerState N C :=
  let σ := seq[i]; if st.deleteOnNode = some σ.node then st else
    let pf : Bool := match algAddUp seq i with
      | none => false | some u => decide (seq[u].node ∈ st.delConflictsDown)
    if pf && decide (σ.output ≠ .empty) then
      ⟨st.merger, st.deleteOnNode, insert σ.node st.delConflictsDown⟩
    else ⟨insert σ st.merger, some σ.node, if pf || decide (σ.output ≠ .dir) then
      insert σ.node st.delConflictsDown else st.delConflictsDown⟩
theorem algMergerStep_def (seq : List (Cmd N C)) (i : Fin seq.length) (st : AlgMergerState N C) :
    algMergerStep seq i st = let σ := seq[i]; if st.deleteOnNode = some σ.node then st else
      let pf : Bool := match algAddUp seq i with
        | none => false | some u => decide (seq[u].node ∈ st.delConflictsDown)
      if pf && decide (σ.output ≠ .empty) then
        ⟨st.merger, st.deleteOnNode, insert σ.node st.delConflictsDown⟩
      else ⟨insert σ st.merger, some σ.node, if pf || decide (σ.output ≠ .dir) then
        insert σ.node st.delConflictsDown else st.delConflictsDown⟩ := by rfl
/-- Prefix execution of the greedy merger scan over the first `k` indices of `seq`. -/
def algMergerRun (seq : List (Cmd N C)) : (k : ℕ) → k ≤ seq.length → AlgMergerState N C
  | 0, _ => ⟨∅, none, ∅⟩
  | k + 1, hk => algMergerStep seq ⟨k, hk⟩ (algMergerRun seq k (Nat.le_of_lt hk))
@[simp] theorem algMergerRun_zero (seq : List (Cmd N C)) (hk : 0 ≤ seq.length) :
    algMergerRun seq 0 hk = ⟨∅, none, ∅⟩ := by rfl
@[simp] theorem algMergerRun_succ (seq : List (Cmd N C)) (k : ℕ) (hk : k + 1 ≤ seq.length) :
    algMergerRun seq (k + 1) hk =
      algMergerStep seq ⟨k, hk⟩ (algMergerRun seq k (Nat.le_of_lt hk)) := by
  conv_lhs => unfold algMergerRun
/-- Greedy merger generated by scanning a node-sorted command list `seq`. -/
def algMergerScan (seq : List (Cmd N C)) : Finset (Cmd N C) :=
  (algMergerRun seq seq.length le_rfl).merger
theorem algMergerScan_def (seq : List (Cmd N C)) :
    algMergerScan seq = (algMergerRun seq seq.length le_rfl).merger := by rfl
private lemma algMergerRun_merger_mono (seq : List (Cmd N C)) {j k : ℕ} (hjk : j ≤ k) :
    ∀ hk : k ≤ seq.length, (algMergerRun seq j (le_trans hjk hk)).merger ⊆
      (algMergerRun seq k hk).merger := Nat.le_induction (fun _ ↦ Finset.Subset.rfl)
  (fun _ _ ih hk' ↦ (ih (Nat.le_of_lt hk')).trans (by
    rw [algMergerRun_succ, algMergerStep_def]; dsimp only; split_ifs <;> simp)) k hjk
end GreedyOps
/-- Greedy merger generator: sort `⋃ᵢ Aᵢ` by node and run `algMergerScan`. -/
noncomputable def algMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] (A : ι → Finset (Cmd N C)) : Finset (Cmd N C) :=
  algMergerScan (sortCmdFinset (Finset.univ.biUnion A))
theorem algMerger_def {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] (A : ι → Finset (Cmd N C)) :
    algMerger A = algMergerScan (sortCmdFinset (Finset.univ.biUnion A)) := by rfl
section GreedyCorrectness
variable {N C : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N] [DecidableEq C]
private lemma algMergerRun_inv {seq : List (Cmd N C)} (hs : seq.Pairwise (·.node ≤ ·.node)) :
    ∀ (k : ℕ) (hk : k ≤ seq.length), let st := algMergerRun seq k hk; st.merger ⊆
      (seq.take k).toFinset ∧ IsConflictFree st.merger ∧ ((st.deleteOnNode = none → st.merger = ∅)
      ∧ ∀ x, st.deleteOnNode = some x → (∃ τ ∈ st.merger, τ.node = x) ∧ ∀ τ ∈ st.merger, τ.node ≤
        x) ∧ (∀ m, m ∈ st.delConflictsDown ↔ m ∈ (seq.take k).toFinset.image Cmd.node ∧
      ∃ τ ∈ st.merger, IsAncestor τ.node m ∧ τ.output ≠ .dir) ∧
      (∀ x ∈ (seq.take k).toFinset, x ∈ st.merger ∨ ∃ τ ∈ st.merger, InConflict τ x)
  | 0, _ => by simp [isConflictFree_empty]
  | k + 1, hk => by
    obtain ⟨hsub, hcf, ⟨hdel_none, hdel_some⟩, hdown, hskip⟩ :=
      algMergerRun_inv hs k (Nat.le_of_lt hk)
    rw [algMergerRun_succ, algMergerStep_def]; dsimp only
    set st := algMergerRun seq k (Nat.le_of_lt hk); set idx : Fin seq.length := ⟨k, hk⟩
    have htake := toFinset_take_succ hk; by_cases hdel : st.deleteOnNode = some seq[idx].node
    · rw [ite_eq_left_iff.mpr (absurd hdel)]; obtain ⟨⟨τ₀, hτ₀, hτ₀n⟩, _⟩ := hdel_some _ hdel
      refine ⟨hsub.trans (htake ▸ Finset.subset_insert _ _), hcf, ⟨hdel_none, hdel_some⟩, fun _ ↦
        by rw [htake, Finset.image_insert, Finset.insert_eq_of_mem (show seq[k].node ∈ _ from
          Finset.mem_image.mpr ⟨τ₀, hsub hτ₀, hτ₀n⟩), hdown], fun x hx ↦
        (Finset.mem_insert.mp (htake ▸ hx)).elim (fun e : x = seq[k] ↦ e ▸
          if hm : seq[k] ∈ st.merger then .inl hm else .inr ⟨τ₀, hτ₀, inConflict_iff.mpr
            (.inl ⟨(hm <| · ▸ hτ₀), hτ₀n⟩)⟩) (hskip x)⟩
    · rw [ite_eq_right_iff.mpr (absurd · hdel)]
      have hlt_n {τ} (hτ : τ ∈ st.merger) : τ.node < seq[idx].node := by
        rcases hd : st.deleteOnNode with _ | x; · exact absurd (hdel_none hd ▸ hτ) (by simp)
        obtain ⟨⟨μ, hμ, rfl⟩, hle⟩ := hdel_some x hd; exact (hle τ hτ).trans_lt
          ((node_le_of_mem_take hs hk (hsub hμ)).lt_of_ne (hdel <| · ▸ hd))
      have hpflag := match_algAddUp_take_iff hs idx le_rfl hsub hdown; split_ifs with h1 h2
      · rw [Bool.and_eq_true, decide_eq_true_eq] at h1; obtain ⟨τ₀, hτ₀, ha₀, hτ₀d⟩ :=
          hpflag.mp h1.1
        refine ⟨hsub.trans (htake ▸ Finset.subset_insert _ _), hcf, ⟨hdel_none, hdel_some⟩,
          mem_insert_down_iff hs hk (T₀ := st.merger) (T₁ := st.merger) (hc := False) hsub hdown
            (mem_ite_insert_res_iff (b := true) ⟨fun _ ↦ .inl ⟨τ₀, hτ₀, ha₀, hτ₀d⟩, fun _ ↦
              rfl⟩) (fun _ ↦ by simp), fun x hx ↦ (Finset.mem_insert.mp (htake ▸ hx)).elim
            (fun e ↦ by subst e; exact .inr ⟨τ₀, hτ₀, inConflict_iff.mpr (.inr (.inl ⟨ha₀,
              hτ₀d, h1.2⟩))⟩) (hskip x)⟩
      all_goals
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h1
        have hnc (τ) (hτ : τ ∈ st.merger) (hc : InConflict τ seq[idx]) : False := by
          rcases inConflict_iff.mp hc with ⟨_, hn⟩ | ⟨ha', htd, hσe⟩ | ⟨ha', _, _⟩
          exacts [(hlt_n hτ).ne hn, h1 (hpflag.mpr ⟨_, hτ, ha', htd⟩) hσe,
            (IsLexConsistent.lt_of_isProperAncestor ha').not_gt (hlt_n hτ)]
        refine ⟨htake ▸ Finset.insert_subset_insert _ hsub, isConflictFree_insert hcf hnc,
          ⟨by simp, fun x hx ↦ Option.some.inj hx ▸ ⟨⟨_, Finset.mem_insert_self _ _, rfl⟩,
            fun τ hτ ↦ (Finset.mem_insert.mp hτ).elim (· ▸ le_rfl) (hlt_n · |>.le)⟩⟩,
          mem_insert_down_iff hs hk (hc := seq[k].output ≠ .dir) hsub hdown ?_ (fun τ ↦ by
            by_cases h : τ = seq[k] <;> simp [h, idx]), fun x hx ↦ (Finset.mem_insert.mp
            (htake ▸ hx)).elim (fun e ↦ by subst e; exact .inl (Finset.mem_insert_self _ _))
            fun ht ↦ (hskip x ht).elim (.inl ∘ Finset.mem_insert_of_mem) fun ⟨τ, hτ, hc⟩ ↦
            .inr ⟨τ, Finset.mem_insert_of_mem hτ, hc⟩⟩
      · exact mem_ite_insert_res_iff (b := true) ⟨fun _ ↦ ((Bool.or_eq_true _ _).mp h2).imp
          hpflag.mp of_decide_eq_true, fun _ ↦ rfl⟩
      · exact mem_ite_insert_res_iff (b := false) ⟨fun h ↦ absurd h Bool.false_ne_true,
          fun h ↦ absurd (Bool.or_eq_true _ _ |>.mpr (Or.imp hpflag.mpr decide_eq_true h)) h2⟩
/-- `algMergerScan seq` is a subset of `seq.toFinset`. -/
theorem algMergerScan_subset {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) : algMergerScan seq ⊆ seq.toFinset := by
  rw [algMergerScan_def]; simpa using (algMergerRun_inv hsorted seq.length le_rfl).1
/-- `algMergerScan seq` is always conflict-free when `seq` is sorted by node. -/
theorem isConflictFree_algMergerScan {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) :
    IsConflictFree (algMergerScan seq) :=
  algMergerScan_def seq ▸ (algMergerRun_inv hsorted seq.length le_rfl).2.1
/-- Every command in `seq` omitted from `algMergerScan seq` conflicts with a chosen command. -/
theorem exists_inConflict_of_mem_sdiff_algMergerScan {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) {σ : Cmd N C}
    (hσ : σ ∈ seq.toFinset \ algMergerScan seq) : ∃ τ ∈ algMergerScan seq, InConflict τ σ := by
  rw [algMergerScan_def] at hσ ⊢; exact ((algMergerRun_inv hsorted seq.length le_rfl).2.2.2.2 σ
    (by simpa using (Finset.mem_sdiff.mp hσ).1)).resolve_left (Finset.mem_sdiff.mp hσ).2
/-- Exact greedy specification of `algMergerScan`. -/
theorem mem_algMergerScan_iff_greedy {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) (i : Fin seq.length) :
    seq[i] ∈ algMergerScan seq ↔ ∀ j : Fin seq.length,
      j < i → seq[j] ∈ algMergerScan seq → ¬ InConflict seq[j] seq[i] := by
  refine ⟨fun hiM j _ hjM ↦ (isConflictFree_iff.mp (isConflictFree_algMergerScan hsorted))
    hjM hiM, fun hall ↦ by_contra fun hi ↦ ?_⟩
  have hsub := algMergerScan_def seq ▸ algMergerRun_merger_mono seq i.2 le_rfl
  have hinv := algMergerRun_inv hsorted (i.1 + 1) i.2; obtain ⟨τ, hτ, hc⟩ := (hinv.2.2.2.2 seq[i]
    (getElem_mem_take_toFinset (Nat.lt_succ_self i.1))).resolve_left (hi ∘ (hsub ·))
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hinv.1 hτ))
  rw [List.length_take, min_eq_left i.2] at hj; rw [List.getElem_take] at hτ hc
  exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun hlt ↦ hall ⟨j, hlt.trans i.2⟩ hlt (hsub hτ)
    hc) (by rintro rfl; exact inConflict_irrefl _ hc)
/-- Joint refluence guarantees every non-`none` `algAddUp` pointer in `⋃ᵢ Aᵢ` is `parent`. -/
theorem parent_eq_some_of_algAddUp_eq_some {ι : Type*} [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node))
    (hset : seq.toFinset = Finset.univ.biUnion A) {i u : Fin seq.length}
    (hup : algAddUp seq i = some u) : ForestNamespace.parent seq[i].node = some seq[u].node := by
  have hsp := lowestProperAncestor_image_eq_some_of_algAddUp_eq_some hsorted hup
  have hanc := (lowestProperAncestor_eq_some_iff.mp hsp.2).2.1
  obtain ⟨p, hp, _⟩ := isProperAncestor_iff_exists_parent.mp hanc
  have hm {k : Fin seq.length} : (nodeIndexSet A seq[k].node).Nonempty := (Finset.mem_biUnion.mp
    (hset ▸ List.mem_toFinset.mpr (List.getElem_mem k.2))).elim fun _ h ↦ ⟨_,
      mem_nodeIndexSet_iff.mpr ⟨_, h.2, rfl⟩⟩
  obtain ⟨ρ, hρ, rfl⟩ := mem_nodeIndexSet_iff.mp (((checkRefluentCond_iff.mp
    ((areJointlyRefluent_iff_checkRefluentCond (areJointlyRefluent_iff.mp hjr).1).mp hjr)).2.1)
    seq[u].node seq[i].node p hanc hm hm hp).choose_spec
  exact (Option.some.inj (hsp.2.symm.trans (lowestProperAncestor_eq_some_of_parent_eq_some hp
    (Finset.mem_image_of_mem _ (hset ▸ Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hρ⟩))))) ▸ hp
/-- Soundness of `algMerger`: for any jointly refluent family `A`, `algMerger A` is a merger. -/
theorem isMerger_of_algMerger {ι : Type*} [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) : IsMerger A (algMerger A) := by
  let U := Finset.univ.biUnion A; have hs := pairwise_node_le_sortCmdFinset U; have hset :=
    toFinset_sortCmdFinset U; rw [algMerger_def]
  refine (isMerger_iff_maximal_isConflictFree hjr ((algMergerScan_subset hs).trans
    hset.le)).mpr ⟨isConflictFree_algMergerScan hs, fun M' hU hcf hsub ↦ Finset.Subset.antisymm
    (fun σ hσ ↦ by_contra fun hσM ↦ (exists_inConflict_of_mem_sdiff_algMergerScan hs
      (Finset.mem_sdiff.mpr ⟨hset.symm ▸ hU hσ, hσM⟩)).elim fun τ ⟨hτ, hc⟩ ↦
      (isConflictFree_iff.mp hcf) (hsub hτ) hσ hc) hsub⟩
end GreedyCorrectness
/-! ### 2. Non-Universality of Greedy Generation on the Four-Merger Example -/
section NonUnivDefs
variable {N C : Type*} [LinearOrder N]
/-- Deduplicated node-lexicographic list of all command nodes appearing in `U`. -/
noncomputable def lexSortedNodes (U : Finset (Cmd N C)) : List N :=
  ((sortCmdFinset U).map Cmd.node).dedup
theorem lexSortedNodes_def (U : Finset (Cmd N C)) :
    lexSortedNodes U = ((sortCmdFinset U).map Cmd.node).dedup := by rfl
@[simp] theorem mem_lexSortedNodes {U : Finset (Cmd N C)} {n : N} :
    n ∈ lexSortedNodes U ↔ ∃ σ ∈ U, σ.node = n := by
  rw [lexSortedNodes_def, List.mem_dedup, List.mem_map]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ mem_sortCmdFinset
theorem nodup_lexSortedNodes (U : Finset (Cmd N C)) :
    (lexSortedNodes U).Nodup := List.nodup_dedup _
theorem pairwise_lt_lexSortedNodes (U : Finset (Cmd N C)) :
    (lexSortedNodes U).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ lt_of_le_of_ne (List.pairwise_iff_getElem.mp
    ((List.pairwise_map.mpr (pairwise_node_le_sortCmdFinset U)).sublist (List.dedup_sublist _))
    i j hi hj hij) fun h ↦ Nat.ne_of_lt hij (congrArg Fin.val (List.nodup_iff_injective_getElem.mp
    (nodup_lexSortedNodes U) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h))
end NonUnivDefs
/-- Single node-level nondeterministic choice step of generalized greedy scanning at node `n`. -/
def GreedyNodeStep {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (n : N) (M M' : Finset (Cmd N C)) : Prop :=
  (∃ w ∈ U, w.node = n ∧ (∀ τ ∈ M, ¬ InConflict τ w) ∧ M' = insert w M) ∨
  ((∀ w ∈ U, w.node = n → ∃ τ ∈ M, InConflict τ w) ∧ M' = M)
theorem greedyNodeStep_iff {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    {U : Finset (Cmd N C)} {n : N} {M M' : Finset (Cmd N C)} :
    GreedyNodeStep U n M M' ↔
      (∃ w ∈ U, w.node = n ∧ (∀ τ ∈ M, ¬ InConflict τ w) ∧ M' = insert w M) ∨
      ((∀ w ∈ U, w.node = n → ∃ τ ∈ M, InConflict τ w) ∧ M' = M) := Iff.rfl
/-- Relational trace of `GreedyNodeStep` along a node list `ns`. -/
inductive GreedyNodePass {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) : List N → Finset (Cmd N C) → Finset (Cmd N C) → Prop
  | nil (M : Finset (Cmd N C)) : GreedyNodePass U [] M M
  | cons {n : N} {ns : List N} {M M₁ M₂ : Finset (Cmd N C)} :
      GreedyNodeStep U n M M₁ → GreedyNodePass U ns M₁ M₂ → GreedyNodePass U (n :: ns) M M₂
/-- Generalized nondeterministic greedy merger allowing arbitrary same-node tie-breaking. -/
def AlgMergerWithChoice {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] (A : ι → Finset (Cmd N C)) (M : Finset (Cmd N C)) : Prop :=
  GreedyNodePass (Finset.univ.biUnion A) (lexSortedNodes (Finset.univ.biUnion A)) ∅ M
theorem algMergerWithChoice_iff {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)} :
    AlgMergerWithChoice A M ↔
      GreedyNodePass (Finset.univ.biUnion A) (lexSortedNodes (Finset.univ.biUnion A)) ∅ M :=
  Iff.rfl
section NonUnivProofs
variable {N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
private lemma greedyNodePass_filter {U M : Finset (Cmd N C)} (hMU : M ⊆ U)
    (hMcf : IsConflictFree M) (hg : ∀ w ∈ U, w ∉ M → ∃ τ ∈ M, τ.node ≤ w.node ∧ InConflict τ w) :
    ∀ ns : List N, ns.Pairwise (· < ·) → (∀ τ ∈ M, τ.node ∈ ns ∨ ∀ x ∈ ns, τ.node < x) →
      GreedyNodePass U ns (M.filter fun τ ↦ ∀ x ∈ ns, τ.node < x) M
  | [], _, _ => by simpa [Finset.filter_true] using GreedyNodePass.nil M
  | n :: rest, hlt, hcov => by
    obtain ⟨hlt_r, hrest_lt⟩ := List.pairwise_cons.mp hlt
    have hstep {τ} (hτ : τ ∈ M) (hr : ∀ x ∈ rest, τ.node < x) : τ.node ≤ n := (hcov τ hτ).elim
      (fun h ↦ (List.mem_cons.mp h).elim le_of_eq fun hx ↦ absurd (hr _ hx) (lt_irrefl _))
      (· n List.mem_cons_self |>.le)
    refine .cons ?_ (greedyNodePass_filter hMU hMcf hg rest hrest_lt fun τ hτ ↦ (hcov τ hτ).elim
      (fun h ↦ (List.mem_cons.mp h).elim (fun e ↦ .inr (e ▸ hlt_r)) .inl) fun h ↦ .inr (h · <|
      .tail n ·))
    by_cases hex : ∃ w ∈ M, w.node = n
    · obtain ⟨w, hwM, hwn⟩ := hex; refine .inl ⟨w, hMU hwM, hwn, fun τ hτ ↦
        (isConflictFree_iff.mp hMcf) (Finset.mem_filter.mp hτ).1 hwM, Finset.ext fun τ ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨hτM, hτr⟩ ↦ (hstep hτM hτr).lt_or_eq.elim (.inr ⟨hτM, ·, hτr⟩) fun e ↦ .inl
        (by_contra fun hne ↦ (isConflictFree_iff.mp hMcf) hτM hwM (inConflict_iff.mpr (.inl ⟨hne,
        e.trans hwn.symm⟩))), (·.elim (· ▸ ⟨hwM, hwn ▸ hlt_r⟩) fun ⟨h, _, r⟩ ↦ ⟨h, r⟩)⟩
    · refine .inr ⟨fun w hwU hwn ↦ (hg w hwU (hex ⟨w, ·, hwn⟩)).elim fun τ ⟨hτ, hle, hc⟩ ↦ ⟨τ,
        Finset.mem_filter.mpr ⟨hτ, List.forall_mem_cons.mpr ⟨(hwn ▸ hle).lt_of_ne (hex ⟨τ, hτ,
          ·⟩), fun x hx ↦ ((hwn ▸ hle).lt_of_ne (hex ⟨τ, hτ, ·⟩)).trans (hlt_r x hx)⟩⟩, hc⟩,
        Finset.filter_congr fun τ hτ ↦ by simp only [List.mem_cons, forall_eq_or_imp]; exact
          ⟨fun r ↦ ⟨(hstep hτ r).lt_of_ne (hex ⟨τ, hτ, ·⟩), r⟩, And.right⟩⟩
/-- Any node-sorted enumeration `seq` of `⋃ᵢ Aᵢ` produces a valid `AlgMergerWithChoice` run. -/
theorem algMergerWithChoice_of_sort {ι : Type*} [Fintype ι] [IsLexConsistent N]
    {A : ι → Finset (Cmd N C)} {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node))
    (hset : seq.toFinset = Finset.univ.biUnion A) :
    AlgMergerWithChoice A (algMergerScan seq) := by
  have hMU := hset ▸ algMergerScan_subset hsorted
  refine algMergerWithChoice_iff.mpr ((Finset.filter_eq_empty_iff.mpr fun τ hτ h ↦ lt_irrefl _
    (h _ (mem_lexSortedNodes.mpr ⟨τ, hMU hτ, rfl⟩)) : (algMergerScan seq).filter (fun τ ↦ ∀ x ∈
      lexSortedNodes (Finset.univ.biUnion A), τ.node < x) = ∅) ▸ greedyNodePass_filter hMU
    (isConflictFree_algMergerScan hsorted) (fun w hwU hwM ↦ ?_) (lexSortedNodes _)
    (pairwise_lt_lexSortedNodes _) fun τ hτ ↦ .inl (mem_lexSortedNodes.mpr ⟨τ, hMU hτ, rfl⟩))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hset ▸ hwU)); have h' := mt
    (mem_algMergerScan_iff_greedy hsorted ⟨i, hi⟩).mpr hwM; push Not at h'; obtain ⟨j, hj, hjM,
    hc⟩ := h'; exact ⟨seq[j], hjM, node_le_of_pairwise hsorted hj.le, hc⟩
/-- The deterministic output `algMerger A` satisfies `AlgMergerWithChoice A`. -/
theorem algMergerWithChoice_of_algMerger {ι : Type*} [Fintype ι] [IsLexConsistent N]
    (A : ι → Finset (Cmd N C)) : AlgMergerWithChoice A (algMerger A) :=
  algMergerWithChoice_of_sort (pairwise_node_le_sortCmdFinset _) (toFinset_sortCmdFinset _)
private lemma greedyNodePass_sound {U : Finset (Cmd N C)} :
    ∀ {ns : List N} {M₀ M : Finset (Cmd N C)}, GreedyNodePass U ns M₀ M → ns.Pairwise (· < ·) →
      M₀ ⊆ U → IsConflictFree M₀ → (∀ τ ∈ M₀, ∀ x ∈ ns, τ.node < x) →
      (∀ σ ∈ U, σ.node ∉ ns → σ ∉ M₀ → ∃ τ ∈ M₀, InConflict τ σ) →
      M ⊆ U ∧ IsConflictFree M ∧ ∀ σ ∈ U \ M, ∃ τ ∈ M, InConflict τ σ
  | [], _, _, .nil _, _, hMU, hcf, _, hk =>
    ⟨hMU, hcf, fun σ hσ ↦ hk σ (Finset.mem_sdiff.mp hσ).1 (by simp) (Finset.mem_sdiff.mp hσ).2⟩
  | n :: _, _, _, .cons hs hr, hlt, hMU, hcf, hm, hk => by
    obtain ⟨hlt_r, hrest_lt⟩ := List.pairwise_cons.mp hlt
    rcases hs with ⟨w, hwU, hwn, hwno, rfl⟩ | ⟨hwall, rfl⟩
    · exact greedyNodePass_sound hr hrest_lt (Finset.insert_subset hwU hMU) (isConflictFree_insert
        hcf hwno) (fun τ hτ x hx ↦ (Finset.mem_insert.mp hτ).elim (· ▸ hwn ▸ hlt_r x hx) (hm τ ·
        x (.tail n hx))) fun σ hσU hnr hnM ↦ if hn : σ.node = n then ⟨w, Finset.mem_insert_self _
        _, inConflict_iff.mpr (.inl ⟨(hnM <| · ▸ Finset.mem_insert_self _ _), hwn.trans
        hn.symm⟩)⟩ else (hk σ hσU (by simp [hn, hnr]) (hnM ∘ Finset.mem_insert_of_mem)).elim
        fun τ ⟨h, c⟩ ↦ ⟨τ, Finset.mem_insert_of_mem h, c⟩
    · exact greedyNodePass_sound hr hrest_lt hMU hcf (fun τ hτ x hx ↦ hm τ hτ x (.tail n hx))
        fun σ hσU hnr hnM ↦ if hn : σ.node = n then hwall σ hσU hn else hk σ hσU (by simp [hn,
        hnr]) hnM
/-- Soundness of the generalized same-node-winner variant `AlgMergerWithChoice`. -/
theorem isMerger_of_algMergerWithChoice {ι : Type*} [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {M : Finset (Cmd N C)} (hM : AlgMergerWithChoice A M) :
    IsMerger A M := by
  obtain ⟨hMU, hMcf, hk⟩ := greedyNodePass_sound (algMergerWithChoice_iff.mp hM)
    (pairwise_lt_lexSortedNodes _) (Finset.empty_subset _) isConflictFree_empty (fun _ h ↦ absurd
    h (Finset.notMem_empty _)) (fun σ hU hn _ ↦ absurd (mem_lexSortedNodes.mpr ⟨σ, hU, rfl⟩) hn)
  exact (isMerger_iff_maximal_isConflictFree hjr hMU).mpr ⟨hMcf, fun M' hU' hcf' hsub ↦
    Finset.Subset.antisymm (fun σ hσ ↦ by_contra fun hσM ↦ (hk σ (Finset.mem_sdiff.mpr ⟨hU' hσ,
    hσM⟩)).elim fun _ ⟨hτM, hc⟩ ↦ (isConflictFree_iff.mp hcf') (hsub hτM) hσ hc) hsub⟩
end NonUnivProofs
private lemma greedyNodePass_subset {N C : Type*} [ForestNamespace N] [DecidableEq N]
    [DecidableEq C] {U : Finset (Cmd N C)} : ∀ {ns : List N} {M₀ M : Finset (Cmd N C)},
    GreedyNodePass U ns M₀ M → M₀ ⊆ M
  | _, _, _, .nil _ => Finset.Subset.rfl
  | _, _, _, .cons s r => (s.elim (fun ⟨_, _, _, _, h⟩ ↦ h ▸ Finset.subset_insert _ _)
      fun ⟨_, h⟩ ↦ h ▸ Finset.Subset.rfl).trans (greedyNodePass_subset r)
private lemma ex3_not_mem_other_mergers {C : Type*} [DecidableEq C] (f_o f_z f_u : C) :
    (ex3Sigma3 : Cmd PathNode C) ∉ ex3M₂ f_o f_u ∧ (ex3Sigma3 : Cmd PathNode C) ∉
      ex3M₃ f_o f_z f_u ∧ (ex3Sigma3 : Cmd PathNode C) ∉ ex3M₄ f_o f_u := by
  have h {x : Cmd PathNode C} (h : (PathNode.root.child "a").components ≠ x.node.components) :
      (ex3Sigma3 : Cmd PathNode C) ≠ x := fun e ↦ h (by rw [← e, ex3Sigma3_def, rmdir_node])
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [ex3M₂_def, ex3M₃_def, ex3M₄_def, Finset.mem_insert,
    Finset.mem_singleton, not_or]; refine ⟨h ?_, h ?_, h ?_⟩ <;> (simp only [ex3Sigma1_def,
      ex3Sigma2_def, ex3Tau_def, ex3Rho1_def, ex3Rho2_def, rmdir_node]; decide))
/-- Non-universality of greedy generation on `ex3A f_o f_z f_u`. -/
theorem eq_ex3M₁_of_algMergerWithChoice {C : Type*} [DecidableEq C] {f_o f_z f_u : C}
    {M : Finset (Cmd PathNode C)} (hM : AlgMergerWithChoice (ex3A f_o f_z f_u) M) :
    M = ex3M₁ f_o := by
  have hmrg := (isMerger_ex3A_iff f_o f_z f_u M).mp (by
    convert isMerger_of_algMergerWithChoice (by convert areJointlyRefluent_ex3A f_o f_z f_u) hM)
  let U := Finset.univ.biUnion (ex3A f_o f_z f_u); have hs3U : (ex3Sigma3 : Cmd PathNode C) ∈ U :=
    Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simp [ex3A_zero]⟩
  have ha {p : PathNode} (b t) (h : p.components.reverse = "a" :: b :: t) : PathNode.root.child
      "a" < p := IsLexConsistent.lt_of_isProperAncestor ((PathNode.isProperAncestor_iff _ _).mpr
    ⟨⟨b :: t, h.symm⟩, fun e ↦ by
      have h' := congrArg List.length (e ▸ h); change 1 = t.length + 2 at h'; omega⟩)
  have hlt_a {ξ : Cmd PathNode C} (hξ : ξ ∈ U) : ξ = ex3Sigma3 ∨
      PathNode.root.child "a" < ξ.node := by
    obtain ⟨i, _, hm⟩ := Finset.mem_biUnion.mp hξ
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [ex3A_zero, Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl |
        rfl | rfl; exacts [.inr (by rw [ex3Sigma1_def]; exact ha "b" ["c"] rfl),
        .inr (by rw [ex3Sigma2_def, rmdir_node]; exact ha "b" [] rfl), .inl rfl]
    · rw [ex3A_one, Finset.mem_singleton] at hm
      exact .inr (by rw [hm, ex3Tau_def]; exact ha "b" ["z"] rfl)
    · rw [ex3A_two, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun e ↦ .inr (by rw [e, ex3Rho1_def]; exact ha "z" [] rfl))
        (fun e ↦ .inr (by rw [e, ex3Rho2_def]; exact ha "b" ["z"] rfl))
  have hs3a : PathNode.root.child "a" ∈ lexSortedNodes U :=
    mem_lexSortedNodes.mpr ⟨ex3Sigma3, hs3U, by simp [ex3Sigma3_def]⟩
  rcases hns : lexSortedNodes U with _ | ⟨n₀, rest⟩; · simp [hns] at hs3a
  have hn₀ : n₀ = PathNode.root.child "a" := (List.mem_cons.mp (hns ▸ hs3a)).elim (·.symm) fun h ↦
    by obtain ⟨ξ, hξU, e⟩ := mem_lexSortedNodes.mp (hns ▸ List.mem_cons_self)
       have hlt := (List.pairwise_cons.mp (hns ▸ pairwise_lt_lexSortedNodes U)).1 _ h
       rcases hlt_a hξU with rfl | h2; · simp [← e, ex3Sigma3_def] at hlt
       exact absurd (e ▸ h2) (lt_asymm hlt)
  have hM' : GreedyNodePass U (n₀ :: rest) ∅ M := hns ▸ by
    rw [algMergerWithChoice_iff] at hM; convert hM
  rcases hM' with _ | ⟨⟨w, hwU, hwn, _, rfl⟩ | ⟨hwall, _⟩, hrest⟩
  · have hs3M : (ex3Sigma3 : Cmd PathNode C) ∈ M := (hlt_a hwU).elim (· ▸ greedyNodePass_subset
      hrest (Finset.mem_insert_self _ _)) (absurd (hn₀ ▸ hwn) ·.ne')
    obtain ⟨hn2, hn3, hn4⟩ := ex3_not_mem_other_mergers f_o f_z f_u; rcases hmrg with rfl | rfl |
      rfl | rfl; exacts [rfl, absurd hs3M hn2, absurd hs3M hn3, absurd hs3M hn4]
  · obtain ⟨_, hτ, _⟩ := hwall ex3Sigma3 hs3U (hn₀ ▸ by simp [ex3Sigma3_def]); simp at hτ
/-- On `ex3A f_o f_z f_u`, deterministic greedy generation returns `ex3M₁ f_o`. -/
theorem algMerger_ex3A_eq {C : Type*} [DecidableEq C] (f_o f_z f_u : C) :
    algMerger (ex3A f_o f_z f_u) = ex3M₁ f_o :=
  eq_ex3M₁_of_algMergerWithChoice (algMergerWithChoice_of_algMerger (ex3A f_o f_z f_u))
/-- Greedy generation cannot produce `ex3M₂`, `ex3M₃`, or `ex3M₄` on `ex3A f_o f_z f_u`. -/
theorem algMergerWithChoice_ex3A_ne {C : Type*} [DecidableEq C] {f_o f_z f_u : C}
    {M : Finset (Cmd PathNode C)} (hM : AlgMergerWithChoice (ex3A f_o f_z f_u) M) :
    M ≠ ex3M₂ f_o f_u ∧ M ≠ ex3M₃ f_o f_z f_u ∧ M ≠ ex3M₄ f_o f_u := by
  have h := eq_ex3M₁_of_algMergerWithChoice hM ▸ (by simp [ex3M₁_def] : ex3Sigma3 ∈ ex3M₁ f_o)
  let ⟨h2, h3, h4⟩ := ex3_not_mem_other_mergers f_o f_z f_u
  exact ⟨(h2 <| · ▸ h), (h3 <| · ▸ h), (h4 <| · ▸ h)⟩
/-! ### 3. Two-Pass `C`-Extending Merger Variant -/
section MarkUpCore
variable {N C : Type*} [ForestNamespace N] [DecidableEq N]
private def algMarkUpCore (seq : List (Cmd N C)) :
    Option (Fin seq.length) → Finset N → Finset N × List N × ℕ
  | none, fl => (fl, [], 0)
  | some u, fl => if seq[u].node ∈ fl then (fl, [], 1) else
      let r := algMarkUpCore seq (algAddUp seq u) (insert seq[u].node fl)
      (r.1, seq[u].node :: r.2.1, r.2.2 + 1)
termination_by cand => match cand with | none => 0 | some u => u.1 + 1
decreasing_by exact algAddUp_measure_lt seq u
/-- Upward conflict-marking chase with early abort along `algAddUp` pointers. -/
def algMarkUp (seq : List (Cmd N C)) (cand : Option (Fin seq.length)) (flagged : Finset N) :
    Finset N := (algMarkUpCore seq cand flagged).1
@[simp] theorem algMarkUp_none (seq : List (Cmd N C)) (fl : Finset N) :
    algMarkUp seq none fl = fl := by simp [algMarkUp, algMarkUpCore]
@[simp] theorem algMarkUp_some (seq : List (Cmd N C)) (u : Fin seq.length) (fl : Finset N) :
    algMarkUp seq (some u) fl = if seq[u].node ∈ fl then fl
      else algMarkUp seq (algAddUp seq u) (insert seq[u].node fl) := by
  simp only [algMarkUp]; (conv_lhs => unfold algMarkUpCore); split_ifs <;> rfl
private lemma algMarkUpCore_spec (seq : List (Cmd N C)) (cand : Option (Fin seq.length))
    (fl : Finset N) : let r := algMarkUpCore seq cand fl; r.1.card = fl.card + r.2.1.length ∧
    r.2.2 ≤ r.2.1.length + 1 ∧ r.2.1.Nodup ∧ (∀ x ∈ r.2.1, x ∉ fl) ∧ (∀ x ∈ r.2.1, ∃ v :
    Fin seq.length, seq[v].node = x) ∧ (∀ x : N, x ∈ r.1 ↔ x ∈ fl ∨ x ∈ r.2.1) := by
  induction cand using algAddUp_ind seq generalizing fl with
  | hnone => simp [algMarkUpCore]
  | hsome u ih =>
    unfold algMarkUpCore; split_ifs with hu; · simp
    obtain ⟨hc, _, hnd, hd, hi, hm⟩ := ih (insert seq[u].node fl)
    refine ⟨by rw [hc, Finset.card_insert_of_notMem hu, List.length_cons]; omega,
      by dsimp only; rw [List.length_cons]; omega,
      List.nodup_cons.mpr ⟨(hd _ · (Finset.mem_insert_self _ _)), hnd⟩,
      fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hu) (hd x · ∘ Finset.mem_insert_of_mem),
      fun x hx ↦ (List.mem_cons.mp hx).elim (⟨u, ·.symm⟩) (hi x),
      fun x ↦ by rw [hm x, Finset.mem_insert, List.mem_cons]; tauto⟩
/-- Closure predicate stating that `flagged` is closed upward along `algAddUp` pointers. -/
def UpwardClosed (seq : List (Cmd N C)) (flagged : Finset N) : Prop :=
  ∀ a b : Fin seq.length, algAddUp seq a = some b → seq[a].node ∈ flagged → seq[b].node ∈ flagged
theorem upwardClosed_empty (seq : List (Cmd N C)) : UpwardClosed seq ∅ :=
  fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)
end MarkUpCore
section MarkUpInv
variable {N C : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N]
private lemma algMarkUp_insert_of_properAnc {seq : List (Cmd N C)}
    (hs : seq.Pairwise (·.node ≤ ·.node)) (z : N) (cand : Option (Fin seq.length)) (fl : Finset N)
    (hanc : ∀ w, cand = some w → IsProperAncestor seq[w].node z) :
    algMarkUp seq cand (insert z fl) = insert z (algMarkUp seq cand fl) := by
  classical induction cand using algAddUp_ind seq generalizing fl with
  | hnone => simp
  | hsome u ih =>
    have hne : seq[u].node ≠ z := fun e ↦ isProperAncestor_irrefl z (e ▸ hanc u rfl)
    simp only [algMarkUp_some, Finset.mem_insert, hne, false_or]; split_ifs; · rfl
    rw [Finset.insert_comm]
    exact ih _ fun w hw ↦ isProperAncestor_trans (algAddUp_lpa hs hw).1 (hanc u rfl)
private lemma algMarkUp_mem_iff [DecidableEq C] {seq : List (Cmd N C)}
    (hs : seq.Pairwise (·.node ≤ ·.node)) (cand : Option (Fin seq.length)) (fl : Finset N)
    (hcl : UpwardClosed seq fl) (m : N) : m ∈ algMarkUp seq cand fl ↔ m ∈ fl ∨
      (m ∈ seq.toFinset.image Cmd.node ∧ ∃ u, cand = some u ∧ IsAncestor m seq[u].node) := by
  induction cand using algAddUp_ind seq generalizing fl m with
  | hnone => simp
  | hsome u ih =>
    simp only [algMarkUp_some]; split_ifs with hu
    · have heq : algMarkUp seq (algAddUp seq u) fl = fl := by rcases h : algAddUp seq u with
        _ | p <;> [simp; rw [algMarkUp_some, ite_eq_left_iff.mpr (absurd (hcl u p h hu))]]
      exact ⟨.inl, (·.elim id fun ⟨hm, _, e, ha⟩ ↦ (isAncestor_iff_isProperAncestor_or_eq.mp
        (Option.some.inj e ▸ ha)).elim (fun hp ↦ heq ▸ (ih fl hcl m).mpr (.inr ⟨hm,
          (exists_algAddUp_anc_iff hs u hm).mpr hp⟩)) (fun e : m = seq[u].node ↦ e ▸ hu))⟩
    · have hp {w} (hw : algAddUp seq u = some w) := (algAddUp_lpa hs hw).1
      rw [algMarkUp_insert_of_properAnc hs seq[u].node _ fl @hp, Finset.mem_insert, ih fl hcl m]
      refine ⟨by rintro (rfl | h | ⟨hm, p, hup, hmp⟩); exacts [.inr ⟨getElem_mem_image seq u, u,
        rfl, isAncestor_refl _⟩, .inl h, .inr ⟨hm, u, rfl, isAncestor_trans hmp
        (isAncestor_of_isProperAncestor (hp hup))⟩], (·.elim (.inr ∘ .inl) fun ⟨hm, _, e, h⟩ ↦
        (isAncestor_iff_isProperAncestor_or_eq.mp (Option.some.inj e ▸ h)).elim (fun q ↦ .inr
          (.inr ⟨hm, (exists_algAddUp_anc_iff hs u hm).mpr q⟩)) .inl)⟩
private lemma upwardClosed_algMarkUp {seq : List (Cmd N C)} (hs : seq.Pairwise (·.node ≤ ·.node))
    (cand : Option (Fin seq.length)) {fl : Finset N} (hcl : UpwardClosed seq fl) :
    UpwardClosed seq (algMarkUp seq cand fl) := by
  classical exact fun a b hab ha ↦ (algMarkUp_mem_iff hs cand fl hcl seq[b].node).mpr <|
    ((algMarkUp_mem_iff hs cand fl hcl seq[a].node).mp ha).elim (Or.inl ∘ hcl a b hab) fun ⟨_, u,
      hcu, hau⟩ ↦ Or.inr ⟨getElem_mem_image seq b, u, hcu, isAncestor_trans
      (isAncestor_of_isProperAncestor (algAddUp_lpa hs hab).1) hau⟩
end MarkUpInv
section ConflictsUpOps
variable {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
private def algConflictsUpCore (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    List (Fin seq.length) → Finset N → Finset N × List N × ℕ
  | [], fl => (fl, [], 0)
  | i :: is, fl => if seq[i] ∈ C₀ ∧ seq[i].output ≠ .empty then
      let mr := algMarkUpCore seq (algAddUp seq i) fl; let r := algConflictsUpCore seq C₀ is mr.1
      (r.1, mr.2.1 ++ r.2.1, mr.2.2 + r.2.2) else algConflictsUpCore seq C₀ is fl
/-- Set of nodes in `seq` having a strict descendant in `C₀` with non-empty output. -/
def algConflictsUp (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) : Finset N :=
  (algConflictsUpCore seq C₀ (List.finRange seq.length) ∅).1
/-- Full ordered trace of nodes flagged by `algConflictsUp seq C₀`. -/
def algConflictsUpTrace (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) : List N :=
  (algConflictsUpCore seq C₀ (List.finRange seq.length) ∅).2.1
/-- Total upward flag-insertion visits across the Pass 1 upward scan of `seq`. -/
def algConflictsUpVisits (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) : ℕ :=
  (algConflictsUpTrace seq C₀).length
/-- Total upward chase steps across the Pass 1 upward scan of `seq`. -/
def algConflictsUpSteps (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) : ℕ :=
  (algConflictsUpCore seq C₀ (List.finRange seq.length) ∅).2.2
private lemma algConflictsUpCore_spec (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    ∀ (is : List (Fin seq.length)) (fl : Finset N), let r := algConflictsUpCore seq C₀ is fl
      r.1.card = fl.card + r.2.1.length ∧ r.2.2 ≤ r.2.1.length + is.countP (fun i ↦
        decide (seq[i] ∈ C₀ ∧ seq[i].output ≠ .empty)) ∧ r.2.1.Nodup ∧ (∀ x ∈ r.2.1, x ∉ fl) ∧
      (∀ x ∈ r.2.1, ∃ v : Fin seq.length, seq[v].node = x) ∧
      (∀ x : N, x ∈ r.1 ↔ x ∈ fl ∨ x ∈ r.2.1)
  | [], fl => by simp [algConflictsUpCore]
  | i :: is, fl => by
    unfold algConflictsUpCore; split_ifs with hi
    · obtain ⟨hc, hs, hnd, hd, hi', hm⟩ := algConflictsUpCore_spec seq C₀ is
        (algMarkUpCore seq (algAddUp seq i) fl).1
      obtain ⟨hc1, _, hnd1, hd1, hi1, hm1⟩ := algMarkUpCore_spec seq (algAddUp seq i) fl
      refine ⟨by rw [hc, hc1, List.length_append]; omega,
        by dsimp only; rw [List.length_append, List.countP_cons,
            ite_eq_left_iff.mpr (absurd (decide_eq_true hi))]; omega,
        List.nodup_append.mpr ⟨hnd1, hnd, fun _ ha _ hb e ↦
          hd _ hb ((hm1 _).mpr (.inr (e ▸ ha)))⟩,
        fun x hx ↦ (List.mem_append.mp hx).elim (hd1 x) (hd x · ∘ (hm1 x).mpr ∘ .inl),
        fun x hx ↦ (List.mem_append.mp hx).elim (hi1 x) (hi' x),
        fun x ↦ by rw [hm x, hm1 x, List.mem_append]; tauto⟩
    · obtain ⟨hc, hs, hnd, hd, hi', hm⟩ := algConflictsUpCore_spec seq C₀ is fl
      exact ⟨hc, by rw [List.countP_cons]; omega, hnd, hd, hi', hm⟩
/-- Each node's upward conflict flag is set at most once. -/
theorem algConflictsUpTrace_spec (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    (algConflictsUpTrace seq C₀).length = algConflictsUpVisits seq C₀ ∧
    (algConflictsUpTrace seq C₀).Nodup ∧
    (algConflictsUp seq C₀).card = algConflictsUpVisits seq C₀ ∧
    ∀ x : N, x ∈ algConflictsUp seq C₀ ↔ x ∈ algConflictsUpTrace seq C₀ := by
  obtain ⟨hc, _, hnd, _, _, hm⟩ := algConflictsUpCore_spec seq C₀ (List.finRange seq.length) ∅
  simp only [Finset.card_empty, zero_add, Finset.notMem_empty, false_or] at hc hm
  exact ⟨rfl, hnd, hc, hm⟩
/-- Every node flagged by `algConflictsUp` appears in `seq`. -/
theorem algConflictsUp_subset_image_node (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    algConflictsUp seq C₀ ⊆ seq.toFinset.image Cmd.node := fun x hx ↦
  let ⟨v, hv⟩ := (algConflictsUpCore_spec seq C₀ (List.finRange seq.length) ∅).2.2.2.2.1 x
    (((algConflictsUpTrace_spec seq C₀).2.2.2 x).mp hx); hv ▸ getElem_mem_image seq v
/-- Total upward insertions are bounded by the number of distinct nodes in `seq`. -/
theorem algConflictsUpVisits_le (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    algConflictsUpVisits seq C₀ ≤ (seq.toFinset.image Cmd.node).card ∧
      algConflictsUpVisits seq C₀ ≤ seq.length := by
  have := (algConflictsUpTrace_spec seq C₀).2.2.1; have := List.toFinset_card_le seq
  have := Finset.card_le_card (algConflictsUp_subset_image_node seq C₀)
  have := Finset.card_image_le (s := seq.toFinset) (f := Cmd.node); omega
/-- Linear-time upward scan bound: total `algMarkUp` steps are at most `2 * seq.length`. -/
theorem algConflictsUpSteps_le (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    algConflictsUpSteps seq C₀ ≤ (seq.toFinset.image Cmd.node).card + seq.length ∧
      algConflictsUpSteps seq C₀ ≤ 2 * seq.length := by
  have h : algConflictsUpSteps seq C₀ ≤ algConflictsUpVisits seq C₀ + seq.length :=
    (algConflictsUpCore_spec seq C₀ (List.finRange seq.length) ∅).2.1.trans
      (Nat.add_le_add_left (List.countP_le_length.trans_eq List.length_finRange) _)
  have := algConflictsUpVisits_le seq C₀; omega
/-- Refined linear-time upward bound when `seq` is duplicate-free. -/
theorem algConflictsUpSteps_le_of_nodup {seq : List (Cmd N C)} (hnodup : seq.Nodup)
    (C₀ : Finset (Cmd N C)) : algConflictsUpSteps seq C₀ ≤
      (seq.toFinset.image Cmd.node).card + (C₀ ∩ seq.toFinset).card := by
  refine (algConflictsUpCore_spec seq C₀ (List.finRange seq.length) ∅).2.1.trans
    (Nat.add_le_add (algConflictsUpVisits_le seq C₀).1 ?_)
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange _).filter _)]
  exact Finset.card_le_card_of_injOn (fun i : Fin seq.length ↦ seq[i]) (fun i hi ↦
    Finset.mem_inter.mpr ⟨(of_decide_eq_true (List.mem_filter.mp
      (List.mem_toFinset.mp hi)).2).1, List.mem_toFinset.mpr (List.getElem_mem i.2)⟩)
    fun _ _ _ _ hab ↦ List.nodup_iff_injective_getElem.mp hnodup hab
private def algConflictsDownRun (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    (k : ℕ) → k ≤ seq.length → Finset N
  | 0, _ => ∅
  | k + 1, hk => let down := algConflictsDownRun seq C₀ k (Nat.le_of_lt hk)
    let idx : Fin seq.length := ⟨k, hk⟩; let pf := match algAddUp seq idx with
      | none => false | some u => decide (seq[u].node ∈ down)
    if pf || decide (seq[idx] ∈ C₀ ∧ seq[idx].output ≠ .dir)
    then insert seq[idx].node down else down
/-- Set of nodes in `seq` having an ancestor in `C₀` with non-directory output. -/
def algConflictsDown (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) : Finset N :=
  algConflictsDownRun seq C₀ seq.length le_rfl
end ConflictsUpOps
section ConflictsUpAndDown
variable {N C : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N] [DecidableEq C]
private lemma algConflictsUpCore_mem_iff {seq : List (Cmd N C)}
    (hs : seq.Pairwise (·.node ≤ ·.node)) (C₀ : Finset (Cmd N C)) :
    ∀ (is : List (Fin seq.length)) (fl : Finset N), UpwardClosed seq fl → ∀ m : N,
      m ∈ (algConflictsUpCore seq C₀ is fl).1 ↔ m ∈ fl ∨ (m ∈ seq.toFinset.image Cmd.node ∧
        ∃ i ∈ is, seq[i] ∈ C₀ ∧ seq[i].output ≠ .empty ∧ IsProperAncestor m seq[i].node)
  | [], _, _, _ => by simp [algConflictsUpCore]
  | i :: is, fl, hcl, m => by
    unfold algConflictsUpCore; split_ifs with hi <;> simp only [List.mem_cons, exists_eq_or_imp]
    · rw [← algMarkUp, algConflictsUpCore_mem_iff hs C₀ is _ (upwardClosed_algMarkUp hs _ hcl) m,
        algMarkUp_mem_iff hs (algAddUp seq i) fl hcl m]
      exact ⟨by rintro ((h | ⟨hm, u, hu, hmu⟩) | ⟨hm, j⟩); exacts [.inl h, .inr ⟨hm, .inl ⟨hi.1,
        hi.2, (exists_algAddUp_anc_iff hs i hm).mp ⟨u, hu, hmu⟩⟩⟩, .inr ⟨hm, .inr j⟩],
        by rintro (h | ⟨hm, ⟨_, _, hp⟩ | j⟩); exacts [.inl (.inl h), .inl (.inr ⟨hm,
          (exists_algAddUp_anc_iff hs i hm).mpr hp⟩), .inr ⟨hm, j⟩]⟩
    · rw [algConflictsUpCore_mem_iff hs C₀ is fl hcl m]; exact ⟨(·.imp_right fun ⟨hm, j⟩ ↦ ⟨hm,
        .inr j⟩), (·.imp_right fun ⟨hm, j⟩ ↦ ⟨hm, j.elim (fun h ↦ absurd ⟨h.1, h.2.1⟩ hi) id⟩)⟩
/-- Exact specification of `algConflictsUp`. -/
theorem mem_algConflictsUp_iff {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) (C₀ : Finset (Cmd N C)) (m : N) :
    m ∈ algConflictsUp seq C₀ ↔ m ∈ seq.toFinset.image Cmd.node ∧
      ∃ c ∈ C₀ ∩ seq.toFinset, IsProperAncestor m c.node ∧ c.output ≠ .empty := by
  rw [algConflictsUp, algConflictsUpCore_mem_iff hsorted C₀ _ ∅ (upwardClosed_empty seq)]
  simp only [Finset.notMem_empty, false_or, List.mem_finRange, true_and]
  exact and_congr_right fun _ ↦ ⟨fun ⟨i, hc, ho, ha⟩ ↦ ⟨seq[i], Finset.mem_inter.mpr ⟨hc,
    List.mem_toFinset.mpr (List.getElem_mem i.2)⟩, ha, ho⟩, fun ⟨c, hc, ha, ho⟩ ↦
    (List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_inter.mp hc).2)).elim fun i ⟨hi, e⟩ ↦
      ⟨⟨i, hi⟩, e ▸ (Finset.mem_inter.mp hc).1, e ▸ ho, e ▸ ha⟩⟩
private lemma algConflictsDownRun_inv {seq : List (Cmd N C)}
    (hs : seq.Pairwise (·.node ≤ ·.node)) (C₀ : Finset (Cmd N C)) :
    ∀ (k : ℕ) (hk : k ≤ seq.length) (m : N),
      m ∈ algConflictsDownRun seq C₀ k hk ↔ m ∈ (seq.take k).toFinset.image Cmd.node ∧
        (∃ c ∈ C₀ ∩ (seq.take k).toFinset, IsAncestor c.node m ∧ c.output ≠ .dir)
  | 0, _, _ => by simp [algConflictsDownRun]
  | k + 1, hk, m => by
    rw [algConflictsDownRun]; refine mem_insert_down_iff hs hk
      (hc := seq[k] ∈ C₀ ∧ seq[k].output ≠ .dir) Finset.inter_subset_right
      (algConflictsDownRun_inv hs C₀ k (Nat.le_of_lt hk)) (mem_ite_insert_res_iff
      ((Iff.of_eq (Bool.or_eq_true _ _)).trans (or_congr (match_algAddUp_take_iff hs ⟨k, hk⟩
      le_rfl Finset.inter_subset_right (algConflictsDownRun_inv hs C₀ k (Nat.le_of_lt hk)))
      ⟨of_decide_eq_true, decide_eq_true⟩))) (fun c ↦ ?_) m
    simp only [Finset.mem_inter, toFinset_take_succ hk, Finset.mem_insert]
    exact if hc : c = seq[k] then by rw [hc]; tauto else by simp only [hc, false_and, false_or]
/-- Exact specification of `algConflictsDown`. -/
theorem mem_algConflictsDown_iff {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) (C₀ : Finset (Cmd N C)) (m : N) :
    m ∈ algConflictsDown seq C₀ ↔ m ∈ seq.toFinset.image Cmd.node ∧
      ∃ c ∈ C₀ ∩ seq.toFinset, IsAncestor c.node m ∧ c.output ≠ .dir := by
  rw [algConflictsDown, algConflictsDownRun_inv hsorted C₀ seq.length le_rfl m, List.take_length]
end ConflictsUpAndDown
section FilterAndExtend
variable {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
/-- Pass 1 conflict-filtering scan deleting every command in `seq` that conflicts with `C₀`. -/
def algFilterConflictsWith (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) : List (Cmd N C) :=
  let cNodes := C₀.image Cmd.node; let down := algConflictsDown seq C₀
  let up := algConflictsUp seq C₀
  ((List.finRange seq.length).filter fun i ↦ let σ := seq[i]
    !(decide (σ.node ∈ cNodes ∧ σ ∉ C₀)) &&
    !((match algAddUp seq i with | none => false | some u => decide (seq[u].node ∈ down)) &&
      decide (σ.output ≠ .empty)) &&
    !(decide (σ.node ∈ up) && decide (σ.output ≠ .dir))).map (fun i ↦ seq[i])
theorem algFilterConflictsWith_def (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    algFilterConflictsWith seq C₀ =
      let cNodes := C₀.image Cmd.node; let down := algConflictsDown seq C₀
      let up := algConflictsUp seq C₀
      ((List.finRange seq.length).filter fun i ↦ let σ := seq[i]
        !(decide (σ.node ∈ cNodes ∧ σ ∉ C₀)) &&
        !((match algAddUp seq i with | none => false | some u => decide (seq[u].node ∈ down)) &&
          decide (σ.output ≠ .empty)) &&
        !(decide (σ.node ∈ up) && decide (σ.output ≠ .dir))).map (fun i ↦ seq[i]) := by rfl
/-- The filtered list `algFilterConflictsWith seq C₀` is a sublist of `seq`. -/
theorem algFilterConflictsWith_sublist (seq : List (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    List.Sublist (algFilterConflictsWith seq C₀) seq := by
  rw [algFilterConflictsWith_def]; (conv_rhs => rw [← (List.ext_getElem (by simp) (by simp) :
    (List.finRange seq.length).map (fun i ↦ seq[i]) = seq)]); exact List.filter_sublist.map _
end FilterAndExtend
/-- `algFilterConflictsWith seq C₀` preserves node-lexicographic ordering. -/
theorem pairwise_node_le_algFilterConflictsWith {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) (C₀ : Finset (Cmd N C)) :
    (algFilterConflictsWith seq C₀).Pairwise (fun σ τ ↦ σ.node ≤ τ.node) :=
  hsorted.sublist (algFilterConflictsWith_sublist seq C₀)
private lemma filter_pred_eq_true_iff {a c d e : Prop} [Decidable a] [Decidable c] [Decidable d]
    [Decidable e] {b : Bool} : (!(decide a) && !(b && decide c) && !(decide d && decide e)) =
      true ↔ ¬ a ∧ (b = true → ¬ c) ∧ (d → ¬ e) := by cases b <;> simp [imp_iff_not_or, and_assoc]
/-- Exact specification of conflict filtering when `C₀ ⊆ seq.toFinset` is canonical. -/
theorem mem_algFilterConflictsWith_iff {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) {C₀ : Finset (Cmd N C)}
    (hsub : C₀ ⊆ seq.toFinset) (hCcan : IsCanonicalSet C₀) (σ : Cmd N C) :
    σ ∈ algFilterConflictsWith seq C₀ ↔ σ ∈ seq ∧ ∀ c ∈ C₀, ¬ InConflict c σ := by
  have hd (i : Fin seq.length) := match_algAddUp_take_iff hsorted i i.2.le (T := C₀)
    (P := (·.output ≠ .dir)) ((List.take_length (l := seq)).symm ▸ hsub) fun m ↦ by
    simpa [Finset.inter_eq_left.mpr hsub] using mem_algConflictsDown_iff hsorted C₀ m
  rw [algFilterConflictsWith_def, List.mem_map]; dsimp only; simp only [List.mem_filter,
    List.mem_finRange, true_and, filter_pred_eq_true_iff, mem_algConflictsUp_iff hsorted C₀,
    Finset.inter_eq_left.mpr hsub]; refine ⟨?_, fun ⟨hm, hn⟩ ↦ ?_⟩
  · rintro ⟨i, ⟨h1, h2, h3⟩, rfl⟩; refine ⟨List.getElem_mem i.2, fun c hcC hc ↦ ?_⟩
    rcases inConflict_iff.mp hc with ⟨hne, hn⟩ | ⟨ha, hcd, hσe⟩ | ⟨ha, hσd, hce⟩
    exacts [hne ((isCanonicalSet_iff.mp hCcan).2.1 hcC (by_contra fun hnot ↦
      h1 ⟨Finset.mem_image.mpr ⟨c, hcC, hn⟩, hnot⟩) hn),
      h2 ((hd i).mpr ⟨c, hcC, ha, hcd⟩) hσe, h3 ⟨getElem_mem_image seq i, c, hcC, ha, hce⟩ hσd]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm; exact ⟨⟨i, hi⟩, ⟨fun ⟨hm, hnot⟩ ↦
      (Finset.mem_image.mp hm).elim fun c ⟨hcC, hcn⟩ ↦ hn c hcC (inConflict_iff.mpr (.inl ⟨(hnot
      <| · ▸ hcC), hcn⟩)), fun hm hσe ↦ ((hd ⟨i, hi⟩).mp hm).elim fun c ⟨hcC, ha, hcd⟩ ↦
      hn c hcC (inConflict_iff.mpr (.inr (.inl ⟨ha, hcd, hσe⟩))), fun ⟨_, c, hcC, ha, hce⟩ hσd ↦
      hn c hcC (inConflict_iff.mpr (.inr (.inr ⟨ha, hσd, hce⟩)))⟩, rfl⟩
/-- Two-pass `C₀`-extending merger generator: filter conflicts (pass 1), then `algMergerScan`. -/
noncomputable def algMergerExtend {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] [Fintype ι] (A : ι → Finset (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    Finset (Cmd N C) :=
  algMergerScan (algFilterConflictsWith (sortCmdFinset (Finset.univ.biUnion A)) C₀)
theorem algMergerExtend_def {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] (A : ι → Finset (Cmd N C)) (C₀ : Finset (Cmd N C)) :
    algMergerExtend A C₀ =
      algMergerScan (algFilterConflictsWith (sortCmdFinset (Finset.univ.biUnion A)) C₀) := by rfl
/-- Soundness of the two-pass `C₀`-extending variant: whenever `A` is jointly refluent and
`C₀ ⊆ ⋃ᵢ Aᵢ` is canonical, `algMergerExtend A C₀` extends `C₀` and is a merger of `A`. -/
theorem isMerger_algMergerExtend {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {C₀ : Finset (Cmd N C)}
    (hsub : C₀ ⊆ Finset.univ.biUnion A) (hCcan : IsCanonicalSet C₀) :
    C₀ ⊆ algMergerExtend A C₀ ∧ IsMerger A (algMergerExtend A C₀) := by
  let U := Finset.univ.biUnion A; let seq := sortCmdFinset U; rw [algMergerExtend_def]
  let M := algMergerScan (algFilterConflictsWith seq C₀)
  have hs := pairwise_node_le_sortCmdFinset U; have hset := toFinset_sortCmdFinset U
  have hs₁ := pairwise_node_le_algFilterConflictsWith hs C₀
  have hS₁ {σ} := List.mem_toFinset.trans ((mem_algFilterConflictsWith_iff hs (hset.symm ▸ hsub)
    hCcan σ).trans (and_congr_left fun _ ↦ by rw [← List.mem_toFinset, hset]))
  have hmiss {x} (hx : x ∈ U ∧ ∀ c ∈ C₀, ¬ InConflict c x) (hxM : x ∉ M) :=
    exists_inConflict_of_mem_sdiff_algMergerScan hs₁ (Finset.mem_sdiff.mpr ⟨hS₁.mpr hx, hxM⟩)
  have hC₀_sub : C₀ ⊆ M := fun c hc ↦ by_contra fun hcM ↦ (hmiss ⟨hsub hc, fun _ hc' ↦
    (isConflictFree_iff.mp (isConflictFree_of_isCanonicalSet hCcan)) hc' hc⟩ hcM).elim fun τ
    ⟨hτ, hc'⟩ ↦ (hS₁.mp (algMergerScan_subset hs₁ hτ)).2 c hc (inConflict_symm.mp hc')
  refine ⟨hC₀_sub, (isMerger_iff_maximal_isConflictFree hjr fun σ hσ ↦ (hS₁.mp
    (algMergerScan_subset hs₁ hσ)).1).mpr ⟨isConflictFree_algMergerScan hs₁, fun M' hU hcf
    hMM' ↦ Finset.Subset.antisymm (fun σ hσ ↦ by_contra fun hσM ↦ (hmiss ⟨hU hσ, fun _ hc ↦
    (isConflictFree_iff.mp hcf) (hMM' (hC₀_sub hc)) hσ⟩ hσM).elim fun τ ⟨hτ, hconf⟩ ↦
    (isConflictFree_iff.mp hcf) (hMM' hτ) hσ hconf) hMM'⟩⟩
end Papers.arxiv_2302_09666
end
