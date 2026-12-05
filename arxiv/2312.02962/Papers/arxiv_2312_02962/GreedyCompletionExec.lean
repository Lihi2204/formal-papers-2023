module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02962.GreedyChainSearch

/-!
# Step-Counted Execution of Greedy Tree Completion (Algorithm 2 and Theorem 8)

Implements the concrete step-instrumented execution `transferAdditionGreedy` of Algorithm 2 and
proves both its full functional correctness and its actual step-count
bounds in terms of `|𝒞|` and `|𝒮| = |L(T)|`:

- `Papers.arxiv_2312_02962.greedyCharStepExec`, `Papers.arxiv_2312_02962.greedyOuterLoopExec`,
  `Papers.arxiv_2312_02962.transferAdditionGreedy`: step-counted execution of Algorithm 2
  recording both flat `𝒯_G`-walk operation counts (`graphSteps`) and base-tree + binary-searched
  subdivision-chain operation counts (`indexedSteps`).
- `Papers.arxiv_2312_02962.transferAdditionGreedy_spec`: end-to-end correctness of
  `transferAdditionGreedy` (`IsBaseTreeEmbedding`, `IsTimeConsistentMap`, pre-labeling extension,
  `Explains`, transfer bound `∑ c, (|A_c| - 1)`, and exact vertex count `|V(T)| + 2 * |E_T|`).
- `Papers.arxiv_2312_02962.transferAdditionGreedy_graphSteps_le` and
  `Papers.arxiv_2312_02962.transferAdditionGreedy_indexedSteps_le`: Theorem 8 complexity bounds
  `O(|𝒞|² |𝒮|²)` (flat `𝒯_G` traversal, tightening `O(|𝒞| n²)` via `|X_c| ≤ |𝒮|`) and
  `O(|𝒞|² |𝒮| + |𝒞| |𝒮|²)` (binary-searched subdivision chains).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section OuterGreedyExecution

/-- Classical decidability of `timeOrder τ` for sorting `X_c` in `transferAdditionGreedy`. -/
noncomputable local instance instDecidableRelTimeOrderOuter {n : ℕ} (τ : Fin n → ℝ) :
    DecidableRel (timeOrder τ) := fun x y ↦
  inferInstanceAs (Decidable (τ y < τ x ∨ (τ y = τ x ∧ x ≤ y)))

local instance instIsTransTimeOrderOuter {n : ℕ} (τ : Fin n → ℝ) :
    IsTrans (Fin n) (timeOrder τ) where
  trans x y z hxy hyz := by
    rcases hxy with h1 | ⟨e1, l1⟩
    · rcases hyz with h2 | ⟨e2, _⟩
      · exact Or.inl (lt_trans h2 h1)
      · exact Or.inl (e2 ▸ h1)
    · rcases hyz with h2 | ⟨e2, l2⟩
      · exact Or.inl (e1 ▸ h2)
      · exact Or.inr ⟨e2.trans e1, le_trans l1 l2⟩

local instance instStdAntisymmTimeOrderOuter {n : ℕ} (τ : Fin n → ℝ) :
    Std.Antisymm (timeOrder τ) where
  antisymm x y hxy hyx := by
    rcases hxy with h1 | ⟨_, l1⟩
    · rcases hyx with h2 | ⟨_, _⟩
      · linarith
      · linarith
    · rcases hyx with h2 | ⟨_, l2⟩
      · linarith
      · exact le_antisymm l1 l2

local instance instStdTotalTimeOrderOuter {n : ℕ} (τ : Fin n → ℝ) :
    Std.Total (timeOrder τ) where
  total x y := by
    rcases lt_trichotomy (τ y) (τ x) with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · rcases le_total x y with hxy | hyx
      · exact Or.inl (Or.inr ⟨h2, hxy⟩)
      · exact Or.inr (Or.inr ⟨h2.symm, hyx⟩)
    · exact Or.inr (Or.inl h3)

/-- Single character iteration of `transferAdditionGreedy` (`\label{alg:greedy}`, lines 621–643):
computes `A_c`, sorts `X_c` by `timeOrder τ`, records scan and sort costs, and runs
`greedyInnerLoopExec`. -/
noncomputable def greedyCharStepExec {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (c : C) (st : GreedyState V C) : GreedyState V C :=
  let Xc : List (Fin st.numVerts) :=
    (firstAppearanceFinset st.net.support st.labeling c).sort (timeOrder st.timeMap)
  let st_scan : GreedyState V C := {
    st with
    graphSteps := st.graphSteps + 2 * st.numVerts + Xc.length ^ 2 + 1
    indexedSteps := st.indexedSteps + 2 * Fintype.card V + Xc.length ^ 2 + 1
  }
  match Xc with
  | [] => st_scan
  | a₁ :: tail =>
    greedyInnerLoopExec c tail st_scan a₁ a₁ id

/-- Outer loop of `transferAdditionGreedy` (`\label{alg:greedy}`, lines 620–644) over a character
list `cs`. -/
noncomputable def greedyOuterLoopExec {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] :
    List C → GreedyState V C → GreedyState V C
  | [], st => st
  | c :: cs, st => greedyOuterLoopExec cs (greedyCharStepExec c st)

/-- Executable step-counted Algorithm 2 (`TransferAdditionGreedy`):
initializes `G₀` from binary tree `T` without subdivision nodes and `τ₀` from
`exists_leafZero_timeMap`, iterates over all characters of `C`, and returns the completed network,
labeling, time map, base-tree embedding, and actual `graphSteps` / `indexedSteps` counts. -/
noncomputable def transferAdditionGreedy {V C : Type*} [Fintype V] [Fintype C]
    {T : Digraph V} (hT : IsBinaryTree T) (hT_noSub : HasNoSubdivisionNodes T)
    (_leafChars : V → Finset C) (lam : CharLabeling V C) :
    GreedyCompletionTrace V C := by
  classical
  let n₀ := Fintype.card V
  let e : V ≃ Fin n₀ := Fintype.equivFin V
  let G_raw : TreeBasedNetwork V := {
    support := T
    transfer := ⊥
    disjoint_edges := disjoint_bot_right
    isBinaryNetwork_digraph := by simpa [sup_bot_eq] using hT.1
    no_subdivision_digraph := by simpa [sup_bot_eq] using hT_noSub
    isRootedTree_support := hT.isRootedTree
    leaves_eq := by simp
  }
  let τ_T : V → ℝ := (exists_leafZero_timeMap hT).choose
  let st₀ : GreedyState V C := {
    numVerts := n₀
    net := transportTreeBasedNetwork G_raw e
    labeling := fun i ↦ lam (e.symm i)
    timeMap := fun i ↦ τ_T (e.symm i)
    baseEmb := e
    graphSteps := 2 * n₀ + Fintype.card C * n₀
    indexedSteps := 2 * n₀ + Fintype.card C * n₀
  }
  let st_fin := greedyOuterLoopExec (Finset.univ : Finset C).toList st₀
  exact {
    numVerts := st_fin.numVerts
    net := st_fin.net
    labeling := st_fin.labeling
    timeMap := st_fin.timeMap
    baseEmb := st_fin.baseEmb
    graphSteps := st_fin.graphSteps
    indexedSteps := st_fin.indexedSteps
  }

private lemma two_pow_bound_verts (k s : ℕ) :
    2 * (k + 1) * s ≤ 2 ^ (k + s + 2) := by
  have hk : k + 1 ≤ 2 ^ (k + 1) := by
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.pow_succ]
      omega
  have hs : s ≤ 2 ^ s := by
    induction s with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      omega
  calc
    2 * (k + 1) * s ≤ 2 * 2 ^ (k + 1) * 2 ^ s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hs
    _ = 2 ^ (k + s + 2) := by ring


private lemma greedyCharStepExec_spec {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {T : Digraph V} (hT : IsBinaryTree T) {lam : CharLabeling V C}
    (hnoLoss : IsNoLoss T lam) (hnonempty_char : ∀ c : C, ∃ v : V, c ∈ lam v)
    {d_pow : ℕ} (done : Finset C) (c : C) (hc_not_done : c ∉ done)
    (st : GreedyState V C)
    (hpow_bd : st.numVerts + 2 * ((firstAppearanceFinset T lam c).card - 1) ≤ 2 ^ d_pow)
    (hτ : IsTimeConsistentMap st.net st.timeMap)
    (hleaf0 : ∀ u ∈ networkLeaves st.net.support, st.timeMap u = 0)
    (hnonneg : ∀ u : Fin st.numVerts, 0 ≤ st.timeMap u)
    (hbase : IsBaseTreeEmbedding T st.net st.baseEmb)
    (hpres : ∀ v : V, st.labeling (st.baseEmb v) = lam v)
    (hnoLoss_G : IsNoLoss st.net.support st.labeling)
    (hdone : ∀ d ∈ done, HasUniqueOrigin st.net.digraph (charVerts st.labeling d))
    (hrem : ∀ d ∉ done, ∀ u : Fin st.numVerts,
      d ∈ st.labeling u ↔
        ∃ v : V, d ∈ lam v ∧ ReflTransGen st.net.support.Adj (st.baseEmb v) u) :
    let st' := greedyCharStepExec c st
    let ac := (firstAppearanceFinset T lam c).card
    IsTimeConsistentMap st'.net st'.timeMap ∧
    (∀ u ∈ networkLeaves st'.net.support, st'.timeMap u = 0) ∧
    (∀ u : Fin st'.numVerts, 0 ≤ st'.timeMap u) ∧
    IsBaseTreeEmbedding T st'.net st'.baseEmb ∧
    (∀ v : V, st'.labeling (st'.baseEmb v) = lam v) ∧
    IsNoLoss st'.net.support st'.labeling ∧
    (∀ d ∈ insert c done, HasUniqueOrigin st'.net.digraph (charVerts st'.labeling d)) ∧
    (∀ d ∉ insert c done, ∀ u : Fin st'.numVerts,
      d ∈ st'.labeling u ↔
        ∃ v : V, d ∈ lam v ∧ ReflTransGen st'.net.support.Adj (st'.baseEmb v) u) ∧
    st'.net.transfer.arcCount = st.net.transfer.arcCount + (ac - 1) ∧
    st'.numVerts = st.numVerts + 2 * (ac - 1) ∧
    st'.graphSteps ≤
      st.graphSteps + 2 * st.numVerts + ac ^ 2 + 1 +
        (ac - 1) * ((st.numVerts + 2 * (ac - 1)) + 2 * Fintype.card C + 1) ∧
    st'.indexedSteps ≤
      st.indexedSteps + 2 * Fintype.card V + ac ^ 2 + 1 +
        (ac - 1) * (Fintype.card V + (d_pow + 1) + 2 * Fintype.card C + 1) := by
  classical
  have hT_root : ∀ x : V, ReflTransGen T.Adj (networkRoot hT.1) x := by
    intro x
    obtain ⟨s, hs, hsx⟩ := Digraph.IsAcyclic.exists_isSource_reflTransGen hT.1.1 x
    have hs0 : T.inDegree s = 0 := Digraph.isSource_iff_inDegree_eq_zero.mp hs
    rwa [eq_networkRoot_of_inDegree_eq_zero hT.1 hs0] at hsx
  have hfa_card : (firstAppearanceFinset st.net.support st.labeling c).card =
      (firstAppearanceFinset T lam c).card := by
    have himg : firstAppearanceFinset st.net.support st.labeling c =
        (firstAppearanceFinset T lam c).image st.baseEmb := by
      ext u
      simp only [mem_firstAppearanceFinset_iff, Finset.mem_image]
      constructor
      · intro hu
        obtain ⟨q, hqu, hq_not⟩ := hu.1
        obtain ⟨v, hcv, hvu⟩ := (hrem c hc_not_done u).mp hu.mem_self
        have hu_eq : u = st.baseEmb v := by
          rcases reflTransGen_iff_eq_or_transGen.mp hvu with rfl | htr
          · rfl
          · obtain ⟨p, hvp, hpu⟩ := TransGen.tail'_iff.mp htr
            have hcp : c ∈ st.labeling p := (hrem c hc_not_done p).mpr ⟨v, hcv, hvp⟩
            rw [st.net.isRootedTree_support.isRootedForest.eq_of_adj_right hpu hqu] at hcp
            exact (hq_not hcp).elim
        subst hu_eq
        refine ⟨v, ⟨?_, ?_⟩, rfl⟩
        · rcases reflTransGen_iff_eq_or_transGen.mp (hT_root v) with heq | htr
          · exfalso
            have hroot_eq : st.baseEmb v = networkRoot st.net.isBinaryNetwork_digraph := by
              apply eq_networkRoot_of_inDegree_eq_zero st.net.isBinaryNetwork_digraph
              by_contra hne0
              have hpos_sup : 0 < st.net.support.inDegree (st.baseEmb v) :=
                Digraph.inDegree_pos_iff.mpr ⟨q, hqu⟩
              obtain ⟨z, hzv⟩ := Digraph.inDegree_pos_iff.mp hpos_sup
              have hreach_z := st.net.reflTransGen_support_networkRoot z
              have hnot_sub :
                  networkRoot st.net.isBinaryNetwork_digraph ∉ Set.range st.baseEmb := by
                rintro ⟨w₀, hw₀⟩
                have hvw₀ : ReflTransGen T.Adj v w₀ := heq ▸ hT_root w₀
                have hw₀v : ReflTransGen T.Adj w₀ v :=
                  (hbase.2.2.2.1 w₀ v).mpr (hw₀ ▸ (hreach_z.tail hzv))
                rcases reflTransGen_iff_eq_or_transGen.mp hw₀v with rfl | htr_w
                · exact st.net.isRootedTree_support.isAcyclic z
                    (TransGen.head' hzv (hw₀ ▸ hreach_z))
                · rcases reflTransGen_iff_eq_or_transGen.mp hvw₀ with rfl | htr_vw
                  · exact hT.1.1 w₀ htr_w
                  · exact hT.1.1 w₀ (htr_w.trans htr_vw)
              have hsub := hbase.2.2.2.2 (networkRoot st.net.isBinaryNetwork_digraph) hnot_sub
              rw [mem_subdivisionNodes_iff] at hsub
              obtain ⟨p, hp⟩ := Digraph.inDegree_pos_iff.mp
                (by omega : 0 < st.net.support.inDegree
                  (networkRoot st.net.isBinaryNetwork_digraph))
              exact st.net.networkRoot_isSource_support p hp
            rw [hroot_eq] at hqu
            exact st.net.networkRoot_isSource_support q hqu
          · obtain ⟨v', _, hv'v⟩ := TransGen.tail'_iff.mp htr
            refine ⟨v', hv'v, fun hcv' ↦ ?_⟩
            have hreach_emb : ReflTransGen st.net.support.Adj (st.baseEmb v') (st.baseEmb v) :=
              (hbase.2.2.2.1 v' v).mp (ReflTransGen.single hv'v)
            rcases reflTransGen_iff_eq_or_transGen.mp hreach_emb with heq_emb | htr_emb
            · have hvv' : v = v' := hbase.2.1 heq_emb
              rw [hvv'] at hv'v
              exact hT.1.1 v' (TransGen.single hv'v)
            · obtain ⟨p, hp_reach, hp_adj⟩ := TransGen.tail'_iff.mp htr_emb
              have hcp : c ∈ st.labeling p := (hrem c hc_not_done p).mpr ⟨v', hcv', hp_reach⟩
              rw [st.net.isRootedTree_support.isRootedForest.eq_of_adj_right hp_adj hqu] at hcp
              exact hq_not hcp
        · intro w hvw
          rw [← hpres w]
          exact hnoLoss_G.subset_of_reflTransGen ((hbase.2.2.2.1 v w).mp hvw) hu.mem_self
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨v', hv'v, hcv'_not⟩ := hv.1
        have hdesc_G : ∀ w : Fin st.numVerts,
            ReflTransGen st.net.support.Adj (st.baseEmb v) w → c ∈ st.labeling w :=
          fun w hvw ↦ (hrem c hc_not_done w).mpr ⟨v, hv.mem_self, hvw⟩
        rcases reflTransGen_iff_eq_or_transGen.mp
            (st.net.reflTransGen_support_networkRoot (st.baseEmb v)) with heq | htr
        · exfalso
          have hv_root : v = networkRoot hT.1 := by
            apply eq_networkRoot_of_inDegree_eq_zero hT.1
            by_contra hne0
            obtain ⟨z, hzv⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 < T.inDegree v)
            have hreach_z : ReflTransGen T.Adj (networkRoot hT.1) z := hT_root z
            have hreach_emb : ReflTransGen st.net.support.Adj
                (st.baseEmb (networkRoot hT.1)) (st.baseEmb v) :=
              (hbase.2.2.2.1 (networkRoot hT.1) v).mp (hreach_z.tail hzv)
            rcases reflTransGen_iff_eq_or_transGen.mp hreach_emb with heq_e | htr_e
            · exact hT.1.1 z (TransGen.head' hzv (hbase.2.1 heq_e ▸ hreach_z))
            · obtain ⟨p, _, hp_adj⟩ := TransGen.tail'_iff.mp htr_e
              rw [heq] at hp_adj
              exact st.net.networkRoot_isSource_support p hp_adj
          rw [hv_root] at hv'v
          exact (Digraph.isSource_iff_inDegree_eq_zero.mpr
            (inDegree_networkRoot hT.1)) v' hv'v
        · obtain ⟨p, _, hp_adj⟩ := TransGen.tail'_iff.mp htr
          refine ⟨⟨p, hp_adj, fun hcp ↦ ?_⟩, hdesc_G⟩
          obtain ⟨v₀, hcv₀, hv₀_p⟩ := (hrem c hc_not_done p).mp hcp
          have hv₀_v : ReflTransGen T.Adj v₀ v :=
            (hbase.2.2.2.1 v₀ v).mpr (hv₀_p.tail hp_adj)
          rcases reflTransGen_iff_eq_or_transGen.mp hv₀_v with rfl | htr_T
          · exact st.net.isRootedTree_support.isAcyclic p (TransGen.head' hp_adj hv₀_p)
          · obtain ⟨v₁, hv₀_v₁, hv₁v⟩ := TransGen.tail'_iff.mp htr_T
            have hcv₁ : c ∈ lam v₁ := hnoLoss.subset_of_reflTransGen hv₀_v₁ hcv₀
            rw [hT.isRootedTree.isRootedForest.eq_of_adj_right hv₁v hv'v] at hcv₁
            exact hcv'_not hcv₁
    rw [himg, Finset.card_image_of_injective _ hbase.2.1]
  dsimp only [greedyCharStepExec]
  set Xc : List (Fin st.numVerts) :=
    (firstAppearanceFinset st.net.support st.labeling c).sort (timeOrder st.timeMap)
  have hXc_nodup : Xc.Nodup := Finset.sort_nodup _ _
  have hXc_mem : ∀ x : Fin st.numVerts,
      x ∈ Xc ↔ IsFirstAppearance st.net.support st.labeling c x := by
    intro x
    simp [Xc, Finset.mem_sort, mem_firstAppearanceFinset_iff]
  have hXc_sorted : Xc.Pairwise (timeOrder st.timeMap) := Finset.pairwise_sort _ _
  have hXc_len : Xc.length = (firstAppearanceFinset T lam c).card := by
    rw [← hfa_card]
    exact Finset.length_sort _
  cases hXc_eq : Xc with
  | nil =>
    dsimp only
    have hac0 : (firstAppearanceFinset T lam c).card = 0 := by
      rw [← hXc_len, hXc_eq]
      rfl
    obtain ⟨v₀, hcv₀⟩ := hnonempty_char c
    let Anc : Finset (Fin st.numVerts) := Finset.univ.filter fun u ↦
      ReflTransGen st.net.support.Adj u (st.baseEmb v₀) ∧ c ∈ st.labeling u
    have hemb_mem : st.baseEmb v₀ ∈ Anc :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl,
        (hrem c hc_not_done (st.baseEmb v₀)).mpr ⟨v₀, hcv₀, ReflTransGen.refl⟩⟩
    let depth : Fin st.numVerts → ℕ := fun u ↦
      (Finset.univ.filter fun z ↦ ReflTransGen st.net.support.Adj z u).card
    obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := Finset.exists_min_image Anc depth ⟨st.baseEmb v₀, hemb_mem⟩
    simp only [Anc, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀_mem
    have ha₀_root : a₀ = networkRoot st.net.isBinaryNetwork_digraph := by
      rcases reflTransGen_iff_eq_or_transGen.mp
          (st.net.reflTransGen_support_networkRoot a₀) with heq | htr
      · exact heq
      · exfalso
        obtain ⟨p, _, hpa₀⟩ := TransGen.tail'_iff.mp htr
        have hcp_not : c ∉ st.labeling p := by
          intro hcp
          have hp_mem : p ∈ Anc := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ReflTransGen.head hpa₀ ha₀_mem.1, hcp⟩
          have hle_d := ha₀_min p hp_mem
          have hlt_d : depth p < depth a₀ := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, ?_⟩)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact hz.tail hpa₀
            · intro heq_s
              have ha_in : a₀ ∈ Finset.univ.filter
                  fun z ↦ ReflTransGen st.net.support.Adj z a₀ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl⟩
              rw [← heq_s] at ha_in
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_in
              exact st.net.isRootedTree_support.isAcyclic p (TransGen.head' hpa₀ ha_in)
          omega
        have ha₀_fa : IsFirstAppearance st.net.support st.labeling c a₀ :=
          ⟨⟨p, hpa₀, hcp_not⟩, fun w haw ↦ hnoLoss_G.subset_of_reflTransGen haw ha₀_mem.2⟩
        have ha₀_in : a₀ ∈ Xc := (hXc_mem a₀).mpr ha₀_fa
        rw [hXc_eq] at ha₀_in
        cases ha₀_in
    refine ⟨hτ, hleaf0, hnonneg, hbase, hpres, hnoLoss_G, ?_, ?_,
      by simp [hac0], by simp [hac0], by simp [hac0], by simp [hac0]⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with hdc | hd_old
      · rw [hdc]
        have ha₀_to : ∀ u : Fin st.numVerts, ∀ hu : c ∈ st.labeling u,
            ReflTransGen (st.net.digraph.induce (charVerts st.labeling c)).Adj
              ⟨a₀, ha₀_mem.2⟩ ⟨u, hu⟩ := by
          intro u _
          have hreach : ReflTransGen st.net.support.Adj a₀ u :=
            ha₀_root ▸ st.net.reflTransGen_support_networkRoot u
          induction hreach with
          | refl => exact ReflTransGen.refl
          | @tail x y hax hxy ih_p =>
            have hcx : c ∈ st.labeling x := hnoLoss_G.subset_of_reflTransGen hax ha₀_mem.2
            refine (ih_p hcx).tail ?_
            rw [Digraph.induce_adj]
            exact Or.inl hxy
        refine ⟨a₀, ⟨ha₀_mem.2, ha₀_to⟩, fun r' ⟨hr'_mem, hr'_reach⟩ ↦ ?_⟩
        rcases reflTransGen_iff_eq_or_transGen.mp (hr'_reach a₀ ha₀_mem.2) with heq | htr
        · exact (congrArg Subtype.val heq).symm
        · have hfrom_a₀ := ha₀_to r' hr'_mem
          have hcyc_ind : TransGen (st.net.digraph.induce (charVerts st.labeling c)).Adj
              ⟨a₀, ha₀_mem.2⟩ ⟨a₀, ha₀_mem.2⟩ := by
            rcases reflTransGen_iff_eq_or_transGen.mp hfrom_a₀ with heq_ab | htr_ab
            · exact heq_ab ▸ htr
            · exact htr_ab.trans htr
          have hcyc : TransGen st.net.digraph.Adj a₀ a₀ := by
            have hgen : ∀ a b : charVerts st.labeling c,
                TransGen (st.net.digraph.induce (charVerts st.labeling c)).Adj a b →
                TransGen st.net.digraph.Adj a.1 b.1 := by
              intro a b hab
              induction hab with
              | single h =>
                rw [Digraph.induce_adj] at h
                exact TransGen.single h
              | @tail _ _ _ hbc ih_c =>
                rw [Digraph.induce_adj] at hbc
                exact ih_c.tail hbc
            exact hgen _ _ hcyc_ind
          exact (st.net.isBinaryNetwork_digraph.isAcyclic a₀ hcyc).elim
      · exact hdone d hd_old
    · intro d hd_not u
      exact hrem d (fun h ↦ hd_not (Finset.mem_insert_of_mem h)) u
  | cons a₁ tail =>
    dsimp only
    rw [hXc_eq] at hXc_nodup hXc_mem hXc_sorted hXc_len
    have ha₁_fa : IsFirstAppearance st.net.support st.labeling c a₁ :=
      (hXc_mem a₁).mp (List.mem_cons_self ..)
    have htail_fa : ∀ x ∈ tail, IsFirstAppearance st.net.support st.labeling c x :=
      fun x hx ↦ (hXc_mem x).mp (List.mem_cons_of_mem _ hx)
    have htail_ne_a₁ : ∀ x ∈ tail, x ≠ a₁ := by
      intro x hx hxa
      subst hxa
      exact (List.nodup_cons.mp hXc_nodup).1 hx
    have htail_le_a₁ : ∀ x ∈ tail, st.timeMap x ≤ st.timeMap a₁ :=
      fun x hx ↦ timeOrder_le ((List.pairwise_cons.mp hXc_sorted).1 x hx)
    have htail_sorted : tail.Pairwise (timeOrder st.timeMap) :=
      (List.pairwise_cons.mp hXc_sorted).2
    have htail_nodup : tail.Nodup := (List.nodup_cons.mp hXc_nodup).2
    have hcover_c : ∀ u : Fin st.numVerts, c ∈ st.labeling u →
        ReflTransGen st.net.support.Adj a₁ u ∨
        ∃ x ∈ tail, ReflTransGen st.net.support.Adj x u := by
      intro u hcu
      obtain ⟨v, hcv, hvu⟩ := (hrem c hc_not_done u).mp hcu
      let Anc : Finset (Fin st.numVerts) := Finset.univ.filter fun z ↦
        ReflTransGen st.net.support.Adj z (st.baseEmb v) ∧ c ∈ st.labeling z
      have hemb_mem : st.baseEmb v ∈ Anc :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl,
          (hrem c hc_not_done (st.baseEmb v)).mpr ⟨v, hcv, ReflTransGen.refl⟩⟩
      let depth : Fin st.numVerts → ℕ := fun z ↦
        (Finset.univ.filter fun w ↦ ReflTransGen st.net.support.Adj w z).card
      obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image Anc depth ⟨st.baseEmb v, hemb_mem⟩
      simp only [Anc, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
      have ha_fa : IsFirstAppearance st.net.support st.labeling c a := by
        rcases reflTransGen_iff_eq_or_transGen.mp
            (st.net.reflTransGen_support_networkRoot a) with heq | htr
        · exfalso
          obtain ⟨p, _, hp_not⟩ := ha₁_fa.1
          have hcp : c ∈ st.labeling p := hnoLoss_G.subset_of_reflTransGen
            (heq ▸ st.net.reflTransGen_support_networkRoot p) ha_mem.2
          exact hp_not hcp
        · obtain ⟨p, _, hpa⟩ := TransGen.tail'_iff.mp htr
          refine ⟨⟨p, hpa, ?_⟩, fun w haw ↦ hnoLoss_G.subset_of_reflTransGen haw ha_mem.2⟩
          intro hcp
          have hp_mem : p ∈ Anc := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ReflTransGen.head hpa ha_mem.1, hcp⟩
          have hle_d := ha_min p hp_mem
          have hlt_d : depth p < depth a := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, ?_⟩)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact hz.tail hpa
            · intro heq_s
              have ha_in : a ∈ Finset.univ.filter
                  fun z ↦ ReflTransGen st.net.support.Adj z a :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl⟩
              rw [← heq_s] at ha_in
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_in
              exact st.net.isRootedTree_support.isAcyclic p (TransGen.head' hpa ha_in)
          omega
      have ha_in_Xc : a ∈ a₁ :: tail := (hXc_mem a).mpr ha_fa
      have hau : ReflTransGen st.net.support.Adj a u := ha_mem.1.trans hvu
      rcases List.mem_cons.mp ha_in_Xc with rfl | ha_tail
      · exact Or.inl hau
      · exact Or.inr ⟨a, ha_tail, hau⟩
    have htail_len : tail.length = (firstAppearanceFinset T lam c).card - 1 := by
      simp only [List.length_cons] at hXc_len
      omega
    let st_scan : GreedyState V C := {
      st with
      graphSteps := st.graphSteps + 2 * st.numVerts + (a₁ :: tail).length ^ 2 + 1
      indexedSteps := st.indexedSteps + 2 * Fintype.card V + (a₁ :: tail).length ^ 2 + 1
    }
    have hpow_tail : st_scan.numVerts + 2 * tail.length ≤ 2 ^ d_pow := by
      dsimp only [st_scan]
      rw [htail_len]
      exact hpow_bd
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      greedyInnerLoopExec_spec st.net st.timeMap done c hc_not_done
        tail st_scan a₁ a₁ id hpow_tail hτ hleaf0 hnonneg hbase hpres hnoLoss_G hdone
        (fun d hd u ↦ hrem d (fun h ↦ hd (Finset.mem_insert_of_mem h)) u)
        Function.injective_id (fun _ ↦ Iff.rfl) (fun _ ↦ rfl) ha₁_fa.mem_self ha₁_fa
        ReflTransGen.refl (Or.inl rfl) htail_fa htail_ne_a₁ htail_le_a₁ htail_nodup htail_sorted
        (fun u hu ↦ by
          rcases hcover_c u hu with ha₁u | ⟨x, hx_mem, hxu⟩
          · left
            induction ha₁u with
            | refl => exact ReflTransGen.refl
            | @tail d e had hde ih_p =>
              have hcd : c ∈ st.labeling d :=
                hnoLoss_G.subset_of_reflTransGen had ha₁_fa.mem_self
              refine (ih_p hcd).tail ?_
              rw [Digraph.induce_adj]
              exact Or.inl hde
          · exact Or.inr ⟨x, hx_mem, hxu⟩)
    rw [htail_len] at h9 h10 h11 h12
    have hlen_sq : (a₁ :: tail).length ^ 2 = (firstAppearanceFinset T lam c).card ^ 2 := by
      rw [hXc_len]
    have h9' : (greedyInnerLoopExec c tail st_scan a₁ a₁ id).net.transfer.arcCount =
        st.net.transfer.arcCount + ((firstAppearanceFinset T lam c).card - 1) := h9
    have h10' : (greedyInnerLoopExec c tail st_scan a₁ a₁ id).numVerts =
        st.numVerts + 2 * ((firstAppearanceFinset T lam c).card - 1) := h10
    have h11' : (greedyInnerLoopExec c tail st_scan a₁ a₁ id).graphSteps ≤
        st.graphSteps + 2 * st.numVerts + (firstAppearanceFinset T lam c).card ^ 2 + 1 +
          ((firstAppearanceFinset T lam c).card - 1) *
            ((st.numVerts + 2 * ((firstAppearanceFinset T lam c).card - 1)) +
              2 * Fintype.card C + 1) := by
      calc
        (greedyInnerLoopExec c tail st_scan a₁ a₁ id).graphSteps
            ≤ st_scan.graphSteps +
                ((firstAppearanceFinset T lam c).card - 1) *
                  ((st.numVerts + 2 * ((firstAppearanceFinset T lam c).card - 1)) +
                    2 * Fintype.card C + 1) := h11
        _ = st.graphSteps + 2 * st.numVerts + (firstAppearanceFinset T lam c).card ^ 2 + 1 +
              ((firstAppearanceFinset T lam c).card - 1) *
                ((st.numVerts + 2 * ((firstAppearanceFinset T lam c).card - 1)) +
                  2 * Fintype.card C + 1) := by
              dsimp only [st_scan]
              rw [hlen_sq]
    have h12' : (greedyInnerLoopExec c tail st_scan a₁ a₁ id).indexedSteps ≤
        st.indexedSteps + 2 * Fintype.card V + (firstAppearanceFinset T lam c).card ^ 2 + 1 +
          ((firstAppearanceFinset T lam c).card - 1) *
            (Fintype.card V + (d_pow + 1) + 2 * Fintype.card C + 1) := by
      calc
        (greedyInnerLoopExec c tail st_scan a₁ a₁ id).indexedSteps
            ≤ st_scan.indexedSteps +
                ((firstAppearanceFinset T lam c).card - 1) *
                  (Fintype.card V + (d_pow + 1) + 2 * Fintype.card C + 1) := h12
        _ = st.indexedSteps + 2 * Fintype.card V + (firstAppearanceFinset T lam c).card ^ 2 + 1 +
              ((firstAppearanceFinset T lam c).card - 1) *
                (Fintype.card V + (d_pow + 1) + 2 * Fintype.card C + 1) := by
              dsimp only [st_scan]
              rw [hlen_sq]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9', h10', h11', h12'⟩

private lemma greedyOuterLoopExec_spec {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {T : Digraph V} (hT : IsBinaryTree T) (_hT_noSub : HasNoSubdivisionNodes T)
    {lam : CharLabeling V C}
    (hnoLoss : IsNoLoss T lam) (hnonempty_char : ∀ c : C, ∃ v : V, c ∈ lam v) :
    let k := Fintype.card C
    let s := (networkLeaves T).ncard
    let m_max := 2 * (k + 1) * s
    let d_pow := k + s + 2
    ∀ (cs : List C) (done : Finset C) (st : GreedyState V C),
      cs.Nodup →
      Disjoint done cs.toFinset →
      st.numVerts + 2 * (∑ c ∈ cs.toFinset, ((firstAppearanceFinset T lam c).card - 1)) ≤ m_max →
      IsTimeConsistentMap st.net st.timeMap →
      (∀ u ∈ networkLeaves st.net.support, st.timeMap u = 0) →
      (∀ u : Fin st.numVerts, 0 ≤ st.timeMap u) →
      IsBaseTreeEmbedding T st.net st.baseEmb →
      (∀ v : V, st.labeling (st.baseEmb v) = lam v) →
      IsNoLoss st.net.support st.labeling →
      (∀ d ∈ done, HasUniqueOrigin st.net.digraph (charVerts st.labeling d)) →
      (∀ d ∉ done, ∀ u : Fin st.numVerts,
        d ∈ st.labeling u ↔
          ∃ v : V, d ∈ lam v ∧ ReflTransGen st.net.support.Adj (st.baseEmb v) u) →
      let st' := greedyOuterLoopExec cs st
      IsTimeConsistentMap st'.net st'.timeMap ∧
      IsBaseTreeEmbedding T st'.net st'.baseEmb ∧
      (∀ v : V, st'.labeling (st'.baseEmb v) = lam v) ∧
      IsNoLoss st'.net.support st'.labeling ∧
      (∀ d ∈ done ∪ cs.toFinset, HasUniqueOrigin st'.net.digraph (charVerts st'.labeling d)) ∧
      st'.net.transfer.arcCount =
        st.net.transfer.arcCount +
          ∑ c ∈ cs.toFinset, ((firstAppearanceFinset T lam c).card - 1) ∧
      st'.numVerts =
        st.numVerts + 2 * (∑ c ∈ cs.toFinset, ((firstAppearanceFinset T lam c).card - 1)) ∧
      st'.graphSteps ≤
        st.graphSteps +
          cs.length * (2 * m_max + s ^ 2 + 1 + s * (m_max + 2 * k + 1)) ∧
      st'.indexedSteps ≤
        st.indexedSteps +
          cs.length * (2 * Fintype.card V + s ^ 2 + 1 +
            s * (Fintype.card V + (d_pow + 1) + 2 * k + 1)) := by
  classical
  intro k s m_max d_pow cs
  induction cs with
  | nil =>
    intro done st _ _ _ hτ _ _ hbase hpres hnoLoss_G hdone _
    dsimp only [greedyOuterLoopExec]
    refine ⟨hτ, hbase, hpres, hnoLoss_G, ?_, by simp, by simp, by simp, by simp⟩
    simpa using hdone
  | cons c cs ih =>
    intro done st hnd hdisj hm_bd hτ hleaf0 hnonneg hbase hpres hnoLoss_G hdone hrem
    dsimp only [greedyOuterLoopExec]
    have hc_not_cs : c ∉ cs := (List.nodup_cons.mp hnd).1
    have hcs_nd : cs.Nodup := (List.nodup_cons.mp hnd).2
    have hc_not_done : c ∉ done :=
      Finset.disjoint_right.mp hdisj (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have htoFinset_cons : (c :: cs).toFinset = insert c cs.toFinset := List.toFinset_cons
    have hc_not_cs_fin : c ∉ cs.toFinset := by simpa using hc_not_cs
    rw [htoFinset_cons, Finset.sum_insert hc_not_cs_fin] at hm_bd
    have hm_c_le : st.numVerts + 2 * ((firstAppearanceFinset T lam c).card - 1) ≤ m_max := by
      omega
    have hpow_c : st.numVerts + 2 * ((firstAppearanceFinset T lam c).card - 1) ≤ 2 ^ d_pow :=
      le_trans hm_c_le (two_pow_bound_verts k s)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      greedyCharStepExec_spec hT hnoLoss hnonempty_char done c hc_not_done st
        hpow_c hτ hleaf0 hnonneg hbase hpres hnoLoss_G hdone hrem
    set st1 := greedyCharStepExec c st
    have hac_le_s : (firstAppearanceFinset T lam c).card ≤ s :=
      firstAppearanceFinset_card_le_leaves hT lam c
    have hac_sub_le_s : (firstAppearanceFinset T lam c).card - 1 ≤ s := by omega
    have hdisj' : Disjoint (insert c done) cs.toFinset := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hc_not_cs_fin,
        Finset.disjoint_of_subset_right
          (by
            intro x hx
            exact List.mem_toFinset.mpr (List.mem_cons_of_mem c (List.mem_toFinset.mp hx))) hdisj⟩
    have hm_bd' :
        st1.numVerts + 2 * (∑ d ∈ cs.toFinset, ((firstAppearanceFinset T lam d).card - 1)) ≤
          m_max := by
      omega
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ :=
      ih (insert c done) st1 hcs_nd hdisj' hm_bd' h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨o1, o2, o3, o4, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      rw [htoFinset_cons] at hd
      have hd' : d ∈ insert c done ∪ cs.toFinset := by
        simpa [Finset.insert_union, Finset.union_insert] using hd
      exact o5 d hd'
    · rw [htoFinset_cons, Finset.sum_insert hc_not_cs_fin]
      omega
    · rw [htoFinset_cons, Finset.sum_insert hc_not_cs_fin]
      omega
    · simp only [List.length_cons]
      have hst_le_mmax : st.numVerts ≤ m_max := by omega
      have hac_sq : (firstAppearanceFinset T lam c).card ^ 2 ≤ s ^ 2 :=
        Nat.pow_le_pow_left hac_le_s 2
      have hprod_g :
          ((firstAppearanceFinset T lam c).card - 1) *
            ((st.numVerts + 2 * ((firstAppearanceFinset T lam c).card - 1)) + 2 * k + 1) ≤
          s * (m_max + 2 * k + 1) :=
        Nat.mul_le_mul hac_sub_le_s (by omega)
      set Bg := 2 * m_max + s ^ 2 + 1 + s * (m_max + 2 * k + 1)
      have hstep_g : st1.graphSteps ≤ st.graphSteps + Bg := by
        dsimp only [Bg, k, st1] at hprod_g h11 ⊢
        omega
      calc
        (greedyOuterLoopExec cs st1).graphSteps
            ≤ st1.graphSteps + cs.length * Bg := o8
        _ ≤ (st.graphSteps + Bg) + cs.length * Bg := Nat.add_le_add_right hstep_g _
        _ = st.graphSteps + (cs.length + 1) * Bg := by ring
    · simp only [List.length_cons]
      have hac_sq : (firstAppearanceFinset T lam c).card ^ 2 ≤ s ^ 2 :=
        Nat.pow_le_pow_left hac_le_s 2
      have hprod_i :
          ((firstAppearanceFinset T lam c).card - 1) *
            (Fintype.card V + (d_pow + 1) + 2 * k + 1) ≤
          s * (Fintype.card V + (d_pow + 1) + 2 * k + 1) :=
        Nat.mul_le_mul_right _ hac_sub_le_s
      set Bi := 2 * Fintype.card V + s ^ 2 + 1 + s * (Fintype.card V + (d_pow + 1) + 2 * k + 1)
      have hstep_i : st1.indexedSteps ≤ st.indexedSteps + Bi := by
        dsimp only [Bi, k, st1] at hprod_i h12 ⊢
        omega
      calc
        (greedyOuterLoopExec cs st1).indexedSteps
            ≤ st1.indexedSteps + cs.length * Bi := o9
        _ ≤ (st.indexedSteps + Bi) + cs.length * Bi := Nat.add_le_add_right hstep_i _
        _ = st.indexedSteps + (cs.length + 1) * Bi := by ring

private lemma transferAdditionGreedy_run_spec {V C : Type*} [Fintype V] [Fintype C]
    {T : Digraph V} (hT : IsBinaryTree T) (hT_noSub : HasNoSubdivisionNodes T)
    (leafChars : V → Finset C) (lam : CharLabeling V C)
    (hnoLoss : IsNoLoss T lam) (hnonempty_char : ∀ c : C, ∃ v : V, c ∈ lam v) :
    let tr := transferAdditionGreedy hT hT_noSub leafChars lam
    let k := Fintype.card C
    let s := (networkLeaves T).ncard
    let m_max := 2 * (k + 1) * s
    let d_pow := k + s + 2
    IsTimeConsistentMap tr.net tr.timeMap ∧
    IsBaseTreeEmbedding T tr.net tr.baseEmb ∧
    (∀ v : V, tr.labeling (tr.baseEmb v) = lam v) ∧
    IsNoLoss tr.net.support tr.labeling ∧
    (∀ c : C, HasUniqueOrigin tr.net.digraph (charVerts tr.labeling c)) ∧
    tr.net.transfer.arcCount = ∑ c : C, ((firstAppearanceFinset T lam c).card - 1) ∧
    tr.numVerts = Fintype.card V + 2 * (∑ c : C, ((firstAppearanceFinset T lam c).card - 1)) ∧
    tr.graphSteps ≤ 2 * Fintype.card V + k * Fintype.card V +
      k * (2 * m_max + s ^ 2 + 1 + s * (m_max + 2 * k + 1)) ∧
    tr.indexedSteps ≤ 2 * Fintype.card V + k * Fintype.card V +
      k * (2 * Fintype.card V + s ^ 2 + 1 + s * (Fintype.card V + (d_pow + 1) + 2 * k + 1)) := by
  classical
  dsimp only [transferAdditionGreedy]
  let n₀ := Fintype.card V
  let e : V ≃ Fin n₀ := Fintype.equivFin V
  let G_raw : TreeBasedNetwork V := {
    support := T
    transfer := ⊥
    disjoint_edges := disjoint_bot_right
    isBinaryNetwork_digraph := by simpa [sup_bot_eq] using hT.1
    no_subdivision_digraph := by simpa [sup_bot_eq] using hT_noSub
    isRootedTree_support := hT.isRootedTree
    leaves_eq := by simp
  }
  have hτ_spec := (exists_leafZero_timeMap hT).choose_spec
  let τ_T : V → ℝ := (exists_leafZero_timeMap hT).choose
  let st₀ : GreedyState V C := {
    numVerts := n₀
    net := transportTreeBasedNetwork G_raw e
    labeling := fun i ↦ lam (e.symm i)
    timeMap := fun i ↦ τ_T (e.symm i)
    baseEmb := e
    graphSteps := 2 * n₀ + Fintype.card C * n₀
    indexedSteps := 2 * n₀ + Fintype.card C * n₀
  }
  let cs := (Finset.univ : Finset C).toList
  have hcs_fin : cs.toFinset = Finset.univ := Finset.toList_toFinset _
  have hcs_len : cs.length = Fintype.card C := by
    rw [Finset.length_toList, Finset.card_univ]
  have hverts_leaves := binaryTree_card_verts_add_one_eq_two_mul_leaves hT hT_noSub
  set k := Fintype.card C
  set s := (networkLeaves T).ncard
  have hsum_fa_le :
      ∑ c ∈ cs.toFinset, ((firstAppearanceFinset T lam c).card - 1) ≤ k * s := by
    rw [hcs_fin]
    calc
      ∑ c : C, ((firstAppearanceFinset T lam c).card - 1)
          ≤ ∑ _c : C, s := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            have hle := firstAppearanceFinset_card_le_leaves hT lam c
            omega
      _ = k * s := by simp [k]
  have hm_bd :
      st₀.numVerts + 2 * (∑ c ∈ cs.toFinset, ((firstAppearanceFinset T lam c).card - 1)) ≤
        2 * (k + 1) * s := by
    dsimp only [st₀, n₀]
    have hexp : 2 * (k + 1) * s = 2 * s + 2 * (k * s) := by ring
    omega
  have harc0 : st₀.net.transfer.arcCount = 0 := by
    dsimp only [st₀]
    rw [transport_arcCount, Digraph.arcCount_def]
    simp [G_raw, Digraph.arcSet_def]
  obtain ⟨o_tc, o_base, o_pres, o_noloss, o_orig, o_arc, o_verts, o_graph, o_idx⟩ :=
    greedyOuterLoopExec_spec hT hT_noSub hnoLoss hnonempty_char cs ∅ st₀
      (Finset.nodup_toList _) (Finset.disjoint_empty_left _) hm_bd
      ⟨fun _ _ h ↦ hτ_spec.1 h, fun _ _ h ↦ h.elim⟩
      (fun u hu ↦ by
        rw [transport_mem_leaves_iff] at hu
        exact hτ_spec.2.1 _ hu)
      (fun _ ↦ hτ_spec.2.2 _)
      ⟨hT, e.injective,
        fun w ↦ ((transport_mem_leaves_iff G_raw e (e w)).trans
          (by rw [e.symm_apply_apply])).symm,
        fun x y ↦ ((transport_support_reach_iff G_raw e (e x) (e y)).trans
          (by rw [e.symm_apply_apply, e.symm_apply_apply])).symm,
        fun i hi ↦ (hi ⟨e.symm i, e.apply_symm_apply i⟩).elim⟩
      (fun v ↦ by simp only [st₀, e.symm_apply_apply])
      (fun _ _ h ↦ hnoLoss h)
      (fun _ hd ↦ (Finset.notMem_empty _ hd).elim)
      (fun d _ u ↦ by
        dsimp only [st₀]
        refine ⟨fun hdu ↦ ⟨e.symm u, hdu, by rw [e.apply_symm_apply]⟩,
          fun ⟨v, hdv, hvu⟩ ↦ ?_⟩
        rw [transport_support_reach_iff, e.symm_apply_apply] at hvu
        exact hnoLoss.subset_of_reflTransGen hvu hdv)
  rw [hcs_fin, Finset.empty_union] at o_orig
  rw [hcs_fin, harc0, zero_add] at o_arc
  rw [hcs_fin] at o_verts
  rw [hcs_len] at o_graph o_idx
  exact ⟨o_tc, o_base, o_pres, o_noloss, fun c ↦ o_orig c (Finset.mem_univ c),
    o_arc, o_verts, o_graph, o_idx⟩

/-- Theorem 8, correctness of `transferAdditionGreedy`: on any
finite binary tree `T` without subdivision nodes and no-loss pre-labeling `λ` matching `leafChars`
on leaves (with each character of `C` present in at least one vertex), `transferAdditionGreedy`
produces a time-consistent PTN with base tree `T`, extending `λ`, explaining `leafChars`, using
`∑ c, (|A_c| - 1)` transfer edges, and having `|V(T)| + 2 * |E_T|` vertices. -/
theorem transferAdditionGreedy_spec {V C : Type*} [Fintype V] [Fintype C]
    {T : Digraph V} (hT : IsBinaryTree T) (hT_noSub : HasNoSubdivisionNodes T)
    (leafChars : V → Finset C) (lam : CharLabeling V C)
    (hnoLoss : IsNoLoss T lam) (hagree : ∀ v ∈ networkLeaves T, lam v = leafChars v)
    (hnonempty_char : ∀ c : C, ∃ v : V, c ∈ lam v) :
    let tr := transferAdditionGreedy hT hT_noSub leafChars lam
    IsBaseTreeEmbedding T tr.net tr.baseEmb ∧
    IsTimeConsistentMap tr.net tr.timeMap ∧
    (∀ v : V, tr.labeling (tr.baseEmb v) = lam v) ∧
    (∀ leafChars' : Fin tr.numVerts → Finset C,
      (∀ w ∈ networkLeaves T, leafChars' (tr.baseEmb w) = leafChars w) →
      Explains tr.net leafChars' tr.labeling) ∧
    tr.net.transfer.arcCount = ∑ c : C, ((firstAppearanceFinset T lam c).card - 1) ∧
    tr.numVerts = Fintype.card V + 2 * tr.net.transfer.arcCount := by
  obtain ⟨o_tc, o_base, o_pres, o_noloss, o_orig, o_arc, o_verts, _, _⟩ :=
    transferAdditionGreedy_run_spec hT hT_noSub leafChars lam hnoLoss hnonempty_char
  let tr := transferAdditionGreedy hT hT_noSub leafChars lam
  refine ⟨o_base, o_tc, o_pres, ?_, o_arc, ?_⟩
  · intro leafChars' hleaf_match
    refine ⟨?_, o_noloss, o_orig⟩
    intro u hu
    rw [← tr.net.leaves_eq] at hu
    have hu_range : u ∈ Set.range tr.baseEmb := by
      by_contra hnot
      have hsub := o_base.2.2.2.2 u hnot
      rw [mem_subdivisionNodes_iff] at hsub
      by_cases hcard1 : Fintype.card (Fin tr.numVerts) = 1
      · have hsub1 : Subsingleton (Fin tr.numVerts) :=
          Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
        exact hnot ⟨networkRoot hT.1, Subsingleton.elim _ _⟩
      · rw [mem_networkLeaves_iff_of_card_ne_one hcard1] at hu
        dsimp only [tr] at hu
        omega
    obtain ⟨w, rfl⟩ := hu_range
    have hw_leaf : w ∈ networkLeaves T := (o_base.2.2.1 w).mpr hu
    rw [o_pres w, hagree w hw_leaf, hleaf_match w hw_leaf]
  · rw [o_arc]
    exact o_verts

/-- Theorem 8, flat `𝒯_G`-traversal operation bound: for
`1 ≤ |𝒞|`, the actual number of primitive graph-walk, sorting, subdivision, and label-update
operations executed by `transferAdditionGreedy` on `(T, lam)` is at most
`24 * |𝒞|² * |L(T)|²` (`O(|𝒞|² |𝒮|²)`, tightening the `O(|𝒞| n²)` loop analysis via `|X_c| ≤ |𝒮|`).
-/
theorem transferAdditionGreedy_graphSteps_le {V C : Type*} [Fintype V] [Fintype C]
    {T : Digraph V} (hT : IsBinaryTree T) (hT_noSub : HasNoSubdivisionNodes T)
    (leafChars : V → Finset C) (lam : CharLabeling V C)
    (hnoLoss : IsNoLoss T lam) (hnonempty_char : ∀ c : C, ∃ v : V, c ∈ lam v)
    (hk : 1 ≤ Fintype.card C) :
    (transferAdditionGreedy hT hT_noSub leafChars lam).graphSteps ≤
      24 * (Fintype.card C) ^ 2 * ((networkLeaves T).ncard) ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, o_graph, _⟩ :=
    transferAdditionGreedy_run_spec hT hT_noSub leafChars lam hnoLoss hnonempty_char
  have hverts_leaves := binaryTree_card_verts_add_one_eq_two_mul_leaves hT hT_noSub
  let k := Fintype.card C
  let s := (networkLeaves T).ncard
  let n₀ := Fintype.card V
  let m_max := 2 * (k + 1) * s
  change (transferAdditionGreedy hT hT_noSub leafChars lam).graphSteps ≤
    2 * n₀ + k * n₀ + k * (2 * m_max + s ^ 2 + 1 + s * (m_max + 2 * k + 1)) at o_graph
  change (transferAdditionGreedy hT hT_noSub leafChars lam).graphSteps ≤ 24 * k ^ 2 * s ^ 2
  have hk' : 1 ≤ k := hk
  have hs_pos : 1 ≤ s := by
    have hv_pos : 1 ≤ n₀ := Fintype.card_pos_iff.mpr ⟨networkRoot hT.1⟩
    omega
  have hn0_le : n₀ ≤ 2 * s := by omega
  have hs2 : s ≤ s ^ 2 := by nlinarith
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hks_pos : 1 ≤ k * s := Nat.mul_le_mul hk' hs_pos
  have hks_le_ks2 : k * s ≤ k * s ^ 2 := Nat.mul_le_mul_left k hs2
  have hs2_le_ks2 : s ^ 2 ≤ k * s ^ 2 := by
    simpa [one_mul] using Nat.mul_le_mul_right (s ^ 2) hk'
  have h1_le_ks2 : 1 ≤ k * s ^ 2 := le_trans hks_pos hks_le_ks2
  have hm_le : m_max ≤ 4 * (k * s) := by
    dsimp only [m_max]
    nlinarith
  have hm_le_ks2 : m_max ≤ 4 * (k * s ^ 2) := le_trans hm_le (Nat.mul_le_mul_left 4 hks_le_ks2)
  have h2k1 : m_max + 2 * k + 1 ≤ 7 * (k * s) := by
    have hk_le_ks : k ≤ k * s := by simpa [mul_one] using Nat.mul_le_mul_left k hs_pos
    omega
  have hs_prod : s * (m_max + 2 * k + 1) ≤ 7 * (k * s ^ 2) := by
    calc
      s * (m_max + 2 * k + 1) ≤ s * (7 * (k * s)) := Nat.mul_le_mul_left s h2k1
      _ = 7 * (k * s ^ 2) := by ring
  have hinner : 2 * m_max + s ^ 2 + 1 + s * (m_max + 2 * k + 1) ≤ 17 * (k * s ^ 2) := by omega
  have hk_inner : k * (2 * m_max + s ^ 2 + 1 + s * (m_max + 2 * k + 1)) ≤ 17 * (k ^ 2 * s ^ 2) := by
    calc
      k * (2 * m_max + s ^ 2 + 1 + s * (m_max + 2 * k + 1))
          ≤ k * (17 * (k * s ^ 2)) := Nat.mul_le_mul_left k hinner
      _ = 17 * (k ^ 2 * s ^ 2) := by ring
  have hks2_le_k2s2 : k * s ^ 2 ≤ k ^ 2 * s ^ 2 := Nat.mul_le_mul_right (s ^ 2) hk2
  have hs_le_k2s2 : s ≤ k ^ 2 * s ^ 2 :=
    le_trans hs2 (le_trans hs2_le_ks2 hks2_le_k2s2)
  have hks_le_k2s2 : k * s ≤ k ^ 2 * s ^ 2 := le_trans hks_le_ks2 hks2_le_k2s2
  have hkn0 : k * n₀ ≤ 2 * (k * s) := by
    calc
      k * n₀ ≤ k * (2 * s) := Nat.mul_le_mul_left k hn0_le
      _ = 2 * (k * s) := by ring
  have h24 : 24 * k ^ 2 * s ^ 2 = 24 * (k ^ 2 * s ^ 2) := by ring
  omega

/-- Theorem 8, binary-searched subdivision-chain operation bound:
for `1 ≤ |𝒞|`, the actual number of operations `indexedSteps` executed by `transferAdditionGreedy`
on `(T, lam)` (computing `A_c` and base-tree paths on `T`, sorting `X_c`, and locating each
subdivision edge `(w', w)` via `bsearchChain`) is bounded by `24 * (|𝒞|² |L(T)| + |𝒞| |L(T)|²)`,
establishing the headline `O(|𝒞|² |𝒮| + |𝒞| |𝒮|²)` bound. -/
theorem transferAdditionGreedy_indexedSteps_le {V C : Type*} [Fintype V] [Fintype C]
    {T : Digraph V} (hT : IsBinaryTree T) (hT_noSub : HasNoSubdivisionNodes T)
    (leafChars : V → Finset C) (lam : CharLabeling V C)
    (hnoLoss : IsNoLoss T lam) (hnonempty_char : ∀ c : C, ∃ v : V, c ∈ lam v)
    (hk : 1 ≤ Fintype.card C) :
    (transferAdditionGreedy hT hT_noSub leafChars lam).indexedSteps ≤
      24 * ((Fintype.card C) ^ 2 * (networkLeaves T).ncard +
        Fintype.card C * ((networkLeaves T).ncard) ^ 2) := by
  obtain ⟨_, _, _, _, _, _, _, _, o_idx⟩ :=
    transferAdditionGreedy_run_spec hT hT_noSub leafChars lam hnoLoss hnonempty_char
  have hverts_leaves := binaryTree_card_verts_add_one_eq_two_mul_leaves hT hT_noSub
  let k := Fintype.card C
  let s := (networkLeaves T).ncard
  let n₀ := Fintype.card V
  let d_pow := k + s + 2
  change (transferAdditionGreedy hT hT_noSub leafChars lam).indexedSteps ≤
    2 * n₀ + k * n₀ +
      k * (2 * n₀ + s ^ 2 + 1 + s * (n₀ + (d_pow + 1) + 2 * k + 1)) at o_idx
  change (transferAdditionGreedy hT hT_noSub leafChars lam).indexedSteps ≤
    24 * (k ^ 2 * s + k * s ^ 2)
  have hk' : 1 ≤ k := hk
  have hs_pos : 1 ≤ s := by
    have hv_pos : 1 ≤ n₀ := Fintype.card_pos_iff.mpr ⟨networkRoot hT.1⟩
    omega
  have hn0_le : n₀ ≤ 2 * s := by omega
  have hs2 : s ≤ s ^ 2 := by nlinarith
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have h1_le_s2 : 1 ≤ s ^ 2 := le_trans hs_pos hs2
  have hd_le : n₀ + (d_pow + 1) + 2 * k + 1 ≤ 3 * k + 7 * s := by
    dsimp only [d_pow]
    omega
  have hs_prod : s * (n₀ + (d_pow + 1) + 2 * k + 1) ≤ 3 * (k * s) + 7 * s ^ 2 := by
    calc
      s * (n₀ + (d_pow + 1) + 2 * k + 1) ≤ s * (3 * k + 7 * s) := Nat.mul_le_mul_left s hd_le
      _ = 3 * (k * s) + 7 * s ^ 2 := by ring
  have hinner :
      2 * n₀ + s ^ 2 + 1 + s * (n₀ + (d_pow + 1) + 2 * k + 1) ≤ 3 * (k * s) + 13 * s ^ 2 := by
    omega
  have hk_inner :
      k * (2 * n₀ + s ^ 2 + 1 + s * (n₀ + (d_pow + 1) + 2 * k + 1)) ≤
        3 * (k ^ 2 * s) + 13 * (k * s ^ 2) := by
    calc
      k * (2 * n₀ + s ^ 2 + 1 + s * (n₀ + (d_pow + 1) + 2 * k + 1))
          ≤ k * (3 * (k * s) + 13 * s ^ 2) := Nat.mul_le_mul_left k hinner
      _ = 3 * (k ^ 2 * s) + 13 * (k * s ^ 2) := by ring
  have hs_le_ks2 : s ≤ k * s ^ 2 := by
    calc
      s ≤ s ^ 2 := hs2
      _ = 1 * s ^ 2 := (one_mul _).symm
      _ ≤ k * s ^ 2 := Nat.mul_le_mul_right (s ^ 2) hk'
  have hks_le_k2s : k * s ≤ k ^ 2 * s := Nat.mul_le_mul_right s hk2
  have hkn0 : k * n₀ ≤ 2 * (k * s) := by
    calc
      k * n₀ ≤ k * (2 * s) := Nat.mul_le_mul_left k hn0_le
      _ = 2 * (k * s) := by ring
  omega

end OuterGreedyExecution

end Papers.arxiv_2312_02962
