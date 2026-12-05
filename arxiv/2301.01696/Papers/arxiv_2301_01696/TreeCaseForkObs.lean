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

public import Papers.arxiv_2301_01696.TreeCaseForkDef
public import Papers.arxiv_2301_01696.TreeQuotientHost
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.3 (`TreeCaseForkObs`): Fork Observations, Sorting, and Witness Structure

This module establishes the structural and combinatorial foundation of Section 4.3
(`arXiv:2301.01696`, `sec:caseF`):
1. `obs_sources_nonadjacent` (`obs:sources_nonadjacent`): in any tree with at least `3` forks, no
   two distinct forks are adjacent.
2. `ForkWitness`: clean structural witness extracted from `findCaseFork k T`, with ray/source
   disjointness (`forkWitness_disjoint`), `deglBool_eq_degl`, and cross-edge characterization
   (`forkWitness_cross_only_at_sources`).
3. `forkCoreSpec_and_blocks`: `QuotientCoreSpec T (forkQ k a b) (forkCoreMap ...)` and
   `∀ q, (coreFracture hspec q).numBlocks ≤ 2` (`obs:iso_forks`, `def:tau_caseF`).
4. `findCaseFork_sound` and `findCaseFork_complete`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Observation `obs:sources_nonadjacent` and Ray Disjointness -/

section ForkObservations

/-- **Observation `obs:sources_nonadjacent`** (`arXiv:2301.01696`, `main.tex:1515`):
In any finite tree with at least three distinct forks, no two distinct forks are adjacent. -/
theorem obs_sources_nonadjacent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {s₁ s₂ s₃ : V} (hf₁ : IsFork G s₁) (hf₂ : IsFork G s₂) (hf₃ : IsFork G s₃)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃) : ¬G.Adj s₁ s₂ := by
  classical
  intro hadj
  have hnot_ray : ∀ {u v : V}, IsSource G v → G.Adj u v → ¬IsRayNbr G u v := by
    intro u v hsv huv hr
    rcases hr with ⟨a, ha⟩
    have hdeg2 := ((isRayNbrLen_iff_sector hG (by
      rcases ha with ⟨_, _, _, hray, _⟩; exact hray.2.1) huv a).mp ha).1 v (hG.isAncestor_refl u v)
    have h3 : 3 ≤ G.degree v := hsv
    omega
  have huniq_nl : ∀ {u v w : V}, IsFork G u → IsSource G v → G.Adj u v → G.Adj u w →
      w ≠ v → IsRayNbr G u w := by
    intro u v w hfu hsv huv huw hne
    by_contra hnr
    have h1 : degnl G u = 1 := hfu.2
    rw [degnl_eq_card_filter G u] at h1
    have hv_mem : v ∈ (G.neighborFinset u).filter (fun z => ¬IsRayNbr G u z) :=
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr huv,
        hnot_ray hsv huv⟩
    have hw_mem : w ∈ (G.neighborFinset u).filter (fun z => ¬IsRayNbr G u z) :=
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr huw, hnr⟩
    have hsub : ({v, w} : Finset V) ⊆ (G.neighborFinset u).filter (fun z => ¬IsRayNbr G u z) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne.symm, h1] at hle
    omega
  set P := hG.uniquePath s₁ s₃
  have hP := hG.uniquePath_isPath s₁ s₃
  have hP_pos : 0 < P.length := by
    rw [hG.uniquePath_length_eq_dist]; exact hG.1.pos_dist_of_ne h13
  have hadj1 : G.Adj s₁ (P.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using P.adj_getVert_succ hP_pos
  have hs3_sec1 : s₃ ∈ hG.sector s₁ (P.getVert 1) := by
    rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def]
    exact P.getVert_mem_support 1
  by_cases h1 : P.getVert 1 = s₂
  · have hP_ge2 : 2 ≤ P.length := by
      by_contra hlt
      have hlen1 : P.length = 1 := by omega
      have hs3_eq : s₃ = s₂ := by
        rw [← SimpleGraph.Walk.getVert_length P, hlen1, h1]
      exact h23 hs3_eq.symm
    have hadj2 : G.Adj s₂ (P.getVert 2) := by
      rw [← h1]; exact P.adj_getVert_succ (by omega)
    have hne2 : P.getVert 2 ≠ s₁ := by
      intro heq
      have := hP.getVert_injOn (by simp; omega) (by simp)
        (heq.trans (SimpleGraph.Walk.getVert_zero P).symm)
      omega
    obtain ⟨a, ha⟩ := huniq_nl hf₂ hf₁.1 hadj.symm hadj2 hne2
    -- `s₃ ∈ hG.sector s₂ (P.getVert 2)` since `P.dropUntil s₂` is `uniquePath s₂ s₃`!
    have hs3_sec2 : s₃ ∈ hG.sector s₂ (P.getVert 2) := by
      rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def]
      have hdrop : (P.dropUntil (P.getVert 1) (P.getVert_mem_support 1)).copy h1 rfl =
          hG.uniquePath s₂ s₃ :=
        hG.uniquePath_eq_of_isPath (by
          have hp := hP.dropUntil (P.getVert_mem_support 1)
          generalize h1 = h1'; subst h1'; exact hp)
      rw [← hdrop, SimpleGraph.Walk.support_copy]
      have hmem_s :
          P.getVert 2 ∈ (P.dropUntil (P.getVert 1) (P.getVert_mem_support 1)).support := by
        have happ := SimpleGraph.Walk.take_spec P (P.getVert_mem_support 1)
        have hlen_t : (P.takeUntil (P.getVert 1) (P.getVert_mem_support 1)).length = 1 := by
          have ht := hP.takeUntil (P.getVert_mem_support 1)
          have hcons_path : (SimpleGraph.Walk.cons hadj1 SimpleGraph.Walk.nil).IsPath :=
            SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
              (by rw [SimpleGraph.Walk.support_nil, List.mem_singleton]; exact G.ne_of_adj hadj1)
          have heq_t : P.takeUntil (P.getVert 1) (P.getVert_mem_support 1) =
              SimpleGraph.Walk.cons hadj1 SimpleGraph.Walk.nil :=
            (hG.uniquePath_eq_of_isPath ht).trans (hG.uniquePath_eq_of_isPath hcons_path).symm
          rw [heq_t]; rfl
        have hgv : P.getVert 2 =
            (P.dropUntil (P.getVert 1) (P.getVert_mem_support 1)).getVert 1 := by
          conv_lhs => rw [← happ]
          rw [SimpleGraph.Walk.getVert_append]
          simp [hlen_t]
        rw [hgv]; exact SimpleGraph.Walk.getVert_mem_support _ _
      exact hmem_s
    have hdeg2 := ((isRayNbrLen_iff_sector hG hf₂.1 hadj2 a).mp ha).1 s₃ hs3_sec2
    have h3 : 3 ≤ G.degree s₃ := hf₃.1
    omega
  · obtain ⟨a, ha⟩ := huniq_nl hf₁ hf₂.1 hadj hadj1 h1
    have hdeg2 := ((isRayNbrLen_iff_sector hG hf₁.1 hadj1 a).mp ha).1 s₃ hs3_sec1
    have h3 : 3 ≤ G.degree s₃ := hf₃.1
    omega

/-- Helper: `deglBool T s = degl T.induced ⟨s, hs⟩` on any finite tree `T`. -/
theorem deglBool_eq_degl {T : Graph} (hT : T.induced.IsTree) {s : ℕ} (hs : s ∈ T.vertices) :
    have : T.induced.LocallyFinite := by classical infer_instance
    deglBool T s = degl T.induced ⟨s, hs⟩ := by
  classical
  simp only [deglBool_def, degl_def, rayNbrs_def]
  rw [← List.toFinset_card_of_nodup ((treeNbrs_nodup T s).filter _)]
  refine Finset.card_bij
    (fun w hw =>
      ⟨w, ((mem_treeNbrs_iff T s w).mp (List.mem_filter.mp (List.mem_toFinset.mp hw)).1).1⟩)
    (fun w hw => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun w hw => ?_)
  · have hm := List.mem_filter.mp (List.mem_toFinset.mp hw)
    have hsp := (mem_treeNbrs_iff T s w).mp hm.1
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨hsp.2, (isRayNbrBool_eq_true_iff hT hs hsp.1).mp hm.2⟩
  · rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    refine ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(mem_treeNbrs_iff T s w.1).mpr ⟨w.2, hw.1⟩,
        (isRayNbrBool_eq_true_iff hT hs w.2).mpr hw.2⟩), rfl⟩

/-- Properties of `sortDescBy`: permutation (hence same length & `Nodup`), and descending
`Pairwise` order. -/
theorem sortDescBy_perm (key : ℕ → ℕ) (l : List ℕ) : (sortDescBy key l).Perm l := by
  simp only [sortDescBy_def]
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    set acc := xs.foldr (fun x acc =>
      acc.filter (fun y => decide (key x < key y)) ++ [x] ++
        acc.filter (fun y => decide (key y ≤ key x))) []
    have hsplit : ∀ l' : List ℕ, (l'.filter (fun y => decide (key x < key y)) ++
        l'.filter (fun y => decide (key y ≤ key x))).Perm l' := by
      intro l'
      induction l' with
      | nil => simp
      | cons y ys ihy =>
        by_cases h : key x < key y
        · have h2 : ¬key y ≤ key x := by omega
          simp only [List.filter_cons, decide_eq_true_eq.mpr h,
            decide_eq_false_iff_not.mpr h2, ↓reduceIte, List.cons_append]
          exact List.Perm.cons y ihy
        · have h2 : key y ≤ key x := by omega
          simp only [List.filter_cons, decide_eq_false_iff_not.mpr h,
            decide_eq_true_eq.mpr h2, ↓reduceIte]
          exact List.perm_middle.trans (List.Perm.cons y ihy)
    have h1 : (acc.filter (fun y => decide (key x < key y)) ++ [x] ++
        acc.filter (fun y => decide (key y ≤ key x))).Perm
        (x :: (acc.filter (fun y => decide (key x < key y)) ++
          acc.filter (fun y => decide (key y ≤ key x)))) := by
      rw [List.append_assoc, List.singleton_append]
      exact List.perm_middle
    exact h1.trans (List.Perm.cons x ((hsplit acc).trans ih))

theorem sortDescBy_pairwise (key : ℕ → ℕ) (l : List ℕ) :
    (sortDescBy key l).Pairwise fun a b => key b ≤ key a := by
  simp only [sortDescBy_def]
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    set acc := xs.foldr (fun x acc =>
      acc.filter (fun y => decide (key x < key y)) ++ [x] ++
        acc.filter (fun y => decide (key y ≤ key x))) []
    rw [List.append_assoc, List.singleton_append, List.pairwise_append]
    refine ⟨ih.filter _, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih.filter _⟩
      exact of_decide_eq_true (List.mem_filter.mp hb).2
    · intro a ha b hb
      have hxa : key x < key a := of_decide_eq_true (List.mem_filter.mp ha).2
      rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · have hbx : key b ≤ key x := of_decide_eq_true (List.mem_filter.mp hb').2
        omega

end ForkObservations

/-! ### 2. `ForkWitness` and Core Substitution Specification -/

section ForkWitnessSpec

/-- Structural witness produced by `findCaseFork k T` on a tree `T`: `2 * (2k)^2` distinct
`(a, b)`-forks sorted descending by `degl`, together with their chosen length-`a` and length-`b`
rays `raysA`, `raysB`. -/
structure ForkWitness (T : Graph) (k a b : ℕ) (sources : List ℕ)
    (raysA raysB : List (List ℕ)) : Prop where
  hk : 2 ≤ k
  ha : 1 ≤ a
  hab : a ≤ b
  hsrc_len : sources.length = 2 * (2 * k * (2 * k))
  hsrc_nodup : sources.Nodup
  hsrc_mem : ∀ s ∈ sources, s ∈ T.vertices
  hsrc_fork : ∀ s (hs : s ∈ sources),
    have : T.induced.LocallyFinite := by classical infer_instance
    IsABFork T.induced a b ⟨s, hsrc_mem s hs⟩
  hsrc_sorted : sources.Pairwise fun s₁ s₂ => deglBool T s₂ ≤ deglBool T s₁
  hrayA_len : raysA.length = 2 * (2 * k * (2 * k))
  hrayB_len : raysB.length = 2 * (2 * k * (2 * k))
  hrayA_at : ∀ idx < 2 * (2 * k * (2 * k)),
    ∃ w ∈ treeNbrs T (sources.getD idx 0),
      rayEndLen T (sources.getD idx 0) w = some (raysA.getD idx []) ∧
      (raysA.getD idx []).length = a + 1
  hrayB_at : ∀ idx < 2 * (2 * k * (2 * k)),
    ∃ w ∈ treeNbrs T (sources.getD idx 0),
      rayEndLen T (sources.getD idx 0) w = some (raysB.getD idx []) ∧
      (raysB.getD idx []).length = b + 1 ∧
      raysB.getD idx [] ≠ raysA.getD idx []

/-- Every vertex at index `≥ 1` along a `rayEndLen` ray has degree `≤ 2` in `T`, and its unique
adjacent vertex of degree `≥ 3` (if at index `1`) or sector root is its source `s` and ray-head `w`.
Hence two rays from `(s₁, w₁) ≠ (s₂, w₂)` in a tree are completely disjoint on indices `≥ 1`,
and no vertex at index `≥ 1` equals any source of degree `≥ 3`! -/
theorem rayEndLen_disjoint_of_ne {T : Graph} (hT : T.induced.IsTree)
    {s₁ w₁ s₂ w₂ : ℕ} {r₁ r₂ : List ℕ}
    (hs₁ : s₁ ∈ T.vertices) (hw₁ : w₁ ∈ T.vertices)
    (hs₂ : s₂ ∈ T.vertices) (hw₂ : w₂ ∈ T.vertices)
    (hr₁ : rayEndLen T s₁ w₁ = some r₁) (hr₂ : rayEndLen T s₂ w₂ = some r₂)
    (hne : (s₁, w₁) ≠ (s₂, w₂)) :
    ∀ t₁ t₂, 1 ≤ t₁ → (ht₁2 : t₁ < r₁.length) → 1 ≤ t₂ → (ht₂2 : t₂ < r₂.length) →
      r₁[t₁] ≠ r₂[t₂] := by
  classical
  have hp₁ := rayEndLen_eq_some_props hT hs₁ hw₁ hr₁
  have hp₂ := rayEndLen_eq_some_props hT hs₂ hw₂ hr₂
  have hsrc₁ : IsSource T.induced ⟨s₁, hs₁⟩ := by
    rcases hp₁.1.2 with ⟨_, _, hr, _⟩; exact hr.2.1
  have hsrc₂ : IsSource T.induced ⟨s₂, hs₂⟩ := by
    rcases hp₂.1.2 with ⟨_, _, hr, _⟩; exact hr.2.1
  have hadj₁ : T.induced.Adj ⟨s₁, hs₁⟩ ⟨w₁, hw₁⟩ := hp₁.1.1
  have hadj₂ : T.induced.Adj ⟨s₂, hs₂⟩ ⟨w₂, hw₂⟩ := hp₂.1.1
  -- Every vertex `r₁[t₁]` (`t₁ ≥ 1`) lies in `hT.sector ⟨s₁, hs₁⟩ ⟨w₁, hw₁⟩`!
  have hmem_sec : ∀ {s w : ℕ} {r : List ℕ} (hs : s ∈ T.vertices) (hw : w ∈ T.vertices)
      (hr : rayEndLen T s w = some r),
      ∀ t (ht1 : 1 ≤ t) (ht2 : t < r.length),
        ⟨r[t], (rayEndLen_eq_some_props hT hs hw hr).2.2.2.1 _ (List.getElem_mem _)⟩ ∈
          hT.sector ⟨s, hs⟩ ⟨w, hw⟩ := by
    intro s w r hs hw hr t ht1 ht2
    have hp := rayEndLen_eq_some_props hT hs hw hr
    let f : Fin (t + 1) → {v // v ∈ T.vertices} :=
      fun j => ⟨r[j.1]'(by omega), hp.2.2.2.1 _ (List.getElem_mem _)⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h =>
      Fin.ext (hp.2.2.1.getElem_inj_iff.mp (congrArg Subtype.val h))
    have hf_adj : ∀ j : Fin t, T.induced.Adj (f j.castSucc) (f j.succ) := fun j =>
      hp.2.2.2.2.2.2.1 j.1 (by omega)
    have hf0 : f 0 = ⟨s, hs⟩ := by
      have h0 := hp.2.2.2.2.1
      rw [List.getElem?_eq_getElem (by omega : 0 < r.length)] at h0
      exact Subtype.ext (Option.some.inj h0)
    have hf1 : f ⟨1, by omega⟩ = ⟨w, hw⟩ := by
      have h1 := hp.2.2.2.2.2.1
      rw [List.getElem?_eq_getElem (by omega : 1 < r.length)] at h1
      exact Subtype.ext (Option.some.inj h1)
    have hup := hT.uniquePath_eq_of_isPath (by
      have hp' := walkOfPath_isPath f hf_inj hf_adj
      have hc : ∀ {a a' b b' : {v // v ∈ T.vertices}} (h1 : a = a') (h2 : b = b')
          (W : T.induced.Walk a b), W.IsPath → (W.copy h1 h2).IsPath := by
        intros; subst_vars; assumption
      exact hc hf0 rfl _ hp')
    rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def, ← hup,
      SimpleGraph.Walk.support_copy, walkOfPath_support, List.mem_map]
    exact ⟨⟨1, by omega⟩, List.mem_finRange _, hf1⟩
  intro t₁ t₂ ht₁1 ht₁2 ht₂1 ht₂2 heq
  set x : {v // v ∈ T.vertices} := ⟨r₁[t₁], hp₁.2.2.2.1 _ (List.getElem_mem _)⟩
  have hx1 : x ∈ hT.sector ⟨s₁, hs₁⟩ ⟨w₁, hw₁⟩ := hmem_sec hs₁ hw₁ hr₁ t₁ ht₁1 ht₁2
  have hx2 : x ∈ hT.sector ⟨s₂, hs₂⟩ ⟨w₂, hw₂⟩ := by
    have : x = ⟨r₂[t₂], hp₂.2.2.2.1 _ (List.getElem_mem _)⟩ := Subtype.ext heq
    rw [this]; exact hmem_sec hs₂ hw₂ hr₂ t₂ ht₂1 ht₂2
  have hdeg1 : ∀ z ∈ hT.sector ⟨s₁, hs₁⟩ ⟨w₁, hw₁⟩, T.induced.degree z ≤ 2 :=
    ((isRayNbrLen_iff_sector hT hsrc₁ hadj₁ (r₁.length - 1)).mp hp₁.1).1
  have hdeg2 : ∀ z ∈ hT.sector ⟨s₂, hs₂⟩ ⟨w₂, hw₂⟩, T.induced.degree z ≤ 2 :=
    ((isRayNbrLen_iff_sector hT hsrc₂ hadj₂ (r₂.length - 1)).mp hp₂.1).1
  have hs2_not1 : ⟨s₂, hs₂⟩ ∉ hT.sector ⟨s₁, hs₁⟩ ⟨w₁, hw₁⟩ := fun h => by
    have := hdeg1 _ h; have : 3 ≤ T.induced.degree ⟨s₂, hs₂⟩ := hsrc₂; omega
  have hs1_not2 : ⟨s₁, hs₁⟩ ∉ hT.sector ⟨s₂, hs₂⟩ ⟨w₂, hw₂⟩ := fun h => by
    have := hdeg2 _ h; have : 3 ≤ T.induced.degree ⟨s₁, hs₁⟩ := hsrc₁; omega
  by_cases hs_eq : s₁ = s₂
  · have hw_ne : (⟨w₁, hw₁⟩ : {v // v ∈ T.vertices}) ≠ ⟨w₂, hw₂⟩ := fun h =>
      hne (Prod.ext hs_eq (congrArg Subtype.val h))
    have hse : (⟨s₁, hs₁⟩ : {v // v ∈ T.vertices}) = ⟨s₂, hs₂⟩ := Subtype.ext hs_eq
    rw [← hse] at hx2 hadj₂
    exact Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne ⟨hadj₁, hT.isAncestor_root _ _⟩
        ⟨hadj₂, hT.isAncestor_root _ _⟩ hw_ne) hx1 hx2
  · have hs1_on_W2 : ⟨s₁, hs₁⟩ ∈ (hT.uniquePath ⟨s₂, hs₂⟩ x).support := by
      by_contra hnot
      have hnot' : ⟨s₁, hs₁⟩ ∉ (hT.uniquePath x ⟨s₂, hs₂⟩).support := by
        rw [← hT.uniquePath_reverse, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hnot
      have hstay : ∀ {a b : {v // v ∈ T.vertices}} (W : T.induced.Walk a b),
          a ∈ hT.sector ⟨s₁, hs₁⟩ ⟨w₁, hw₁⟩ → ⟨s₁, hs₁⟩ ∉ W.support →
          b ∈ hT.sector ⟨s₁, hs₁⟩ ⟨w₁, hw₁⟩ := by
        intro a b W
        induction W with
        | nil => intro ha _; exact ha
        | @cons u v z huv W' ih =>
          intro hu hav
          have hvne : v ≠ ⟨s₁, hs₁⟩ := fun h =>
            hav (by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons]
              exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support W'))
          have hv : v ∈ hT.sector ⟨s₁, hs₁⟩ ⟨w₁, hw₁⟩ := by
            rcases (hT.adj_iff_isChild_or_isChild (o := ⟨s₁, hs₁⟩)).mp huv with hc | hp
            · exact hT.isAncestor_trans hu hc.isAncestor
            · obtain ⟨c, ⟨hxc, hcb⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child
                (o := ⟨s₁, hs₁⟩) (u := ⟨s₁, hs₁⟩) (v := v)).mp ⟨hT.isAncestor_root _ _, hvne⟩
              have hcw : c = ⟨w₁, hw₁⟩ := by
                by_contra hne'
                exact Set.disjoint_left.mp
                  (hT.disjoint_sector_of_isChild_ne hxc ⟨hadj₁, hT.isAncestor_root _ _⟩ hne')
                  (hT.isAncestor_trans hcb hp.isAncestor) hu
              rwa [← hcw]
          exact ih hv (fun h => hav (List.mem_cons_of_mem _ h))
      exact hs2_not1 (hstay (hT.uniquePath x ⟨s₂, hs₂⟩) hx1 hnot')
    have hs1_in2 : ⟨s₁, hs₁⟩ ∈ hT.sector ⟨s₂, hs₂⟩ ⟨w₂, hw₂⟩ := by
      have hne_sub : (⟨s₁, hs₁⟩ : {v // v ∈ T.vertices}) ≠ ⟨s₂, hs₂⟩ :=
        fun h => hs_eq (congrArg Subtype.val h)
      obtain ⟨c, ⟨hc_ch, hc_anc⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child
        (o := ⟨s₂, hs₂⟩) (u := ⟨s₂, hs₂⟩) (v := ⟨s₁, hs₁⟩)).mp
        ⟨hT.isAncestor_root _ _, hne_sub⟩
      have hx_anc : hT.IsAncestor ⟨s₂, hs₂⟩ ⟨s₁, hs₁⟩ x := by
        rw [SimpleGraph.IsTree.isAncestor_def]; exact hs1_on_W2
      have hx_c : x ∈ hT.sector ⟨s₂, hs₂⟩ c := hT.isAncestor_trans hc_anc hx_anc
      have hcw : c = ⟨w₂, hw₂⟩ := by
        by_contra hne'
        exact Set.disjoint_left.mp
          (hT.disjoint_sector_of_isChild_ne hc_ch ⟨hadj₂, hT.isAncestor_root _ _⟩ hne') hx_c hx2
      rwa [← hcw]
    exact hs1_not2 hs1_in2

/-- Every vertex at index `≥ 1` along a `rayEndLen` ray has degree `≤ 2`, hence cannot equal any
vertex of degree `≥ 3` (e.g., any source/fork). -/
theorem rayEndLen_tail_ne_source {T : Graph} (hT : T.induced.IsTree)
    {s w u : ℕ} {r : List ℕ} (hs : s ∈ T.vertices) (hw : w ∈ T.vertices) (hu : u ∈ T.vertices)
    (hr : rayEndLen T s w = some r)
    (hsrc : have : T.induced.LocallyFinite := (by classical infer_instance)
      IsSource T.induced ⟨u, hu⟩)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < r.length) : r[t] ≠ u := by
  classical
  have hp := rayEndLen_eq_some_props hT hs hw hr
  intro heq
  have hdeg : (treeNbrs T r[t]).length ≤ 2 := by
    by_cases hlast : t + 1 < r.length
    · rw [hp.2.2.2.2.2.2.2.1 t (by omega) hlast]
    · have hte : t = r.length - 1 := by omega
      have hrev : r.reverse.headD w = r[t] := by
        cases hlr : r.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hlr) (by intro h; simp [h] at ht2)
        | cons b bs =>
          have h1 : r = bs.reverse ++ [b] := by simpa using congrArg List.reverse hlr
          have hl : r.length = bs.reverse.length + 1 := by simp [h1]
          have hte' : t = bs.reverse.length := by omega
          simp [h1, hte']
      rw [← hrev, hp.2.2.2.2.2.2.2.2]; omega
  rw [heq, treeNbrs_length_eq_degree T ⟨u, hu⟩] at hdeg
  have h3 : 3 ≤ T.induced.degree ⟨u, hu⟩ := hsrc
  omega

/-- Every neighbour in `T` of an index-`≥ 1` vertex `r[t]` of a `rayEndLen` ray belongs to `r`
(specifically `r[t - 1]` or `r[t + 1]`). -/
theorem rayEndLen_tail_nbr_cases {T : Graph} (hT : T.induced.IsTree)
    {s w : ℕ} {r : List ℕ} (hs : s ∈ T.vertices) (hw : w ∈ T.vertices)
    (hr : rayEndLen T s w = some r) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < r.length)
    {y : ℕ} (hy : y ∈ T.vertices) (hadj : T.toSimpleGraph.Adj r[t] y) :
    y = r[t - 1]'(by omega) ∨ (∃ (ht' : t + 1 < r.length), y = r[t + 1]'ht') := by
  classical
  have hp := rayEndLen_eq_some_props hT hs hw hr
  have hy_mem : y ∈ treeNbrs T r[t] := (mem_treeNbrs_iff T r[t] y).mpr ⟨hy, hadj⟩
  have hprev_adj : T.toSimpleGraph.Adj r[t] (r[t - 1]'(by omega)) := by
    have h1 := (hp.2.2.2.2.2.2.1 (t - 1) (by omega)).symm
    have heq_el : r[t - 1 + 1]'(by omega) = r[t]'ht2 := by congr 1; omega
    rwa [heq_el] at h1
  have hprev_mem : r[t - 1]'(by omega) ∈ treeNbrs T r[t] :=
    (mem_treeNbrs_iff T r[t] _).mpr ⟨hp.2.2.2.1 _ (List.getElem_mem _), hprev_adj⟩
  by_cases hlast : t + 1 < r.length
  · have hdeg2 := hp.2.2.2.2.2.2.2.1 t (by omega) hlast
    have hnext_mem : r[t + 1]'hlast ∈ treeNbrs T r[t] :=
      (mem_treeNbrs_iff T r[t] _).mpr
        ⟨hp.2.2.2.1 _ (List.getElem_mem _), hp.2.2.2.2.2.2.1 t hlast⟩
    have hne : r[t - 1]'(by omega) ≠ r[t + 1]'hlast := fun h => by
      have := hp.2.2.1.getElem_inj_iff.mp h; omega
    have hsub : ({r[t - 1]'(by omega), r[t + 1]'hlast} : Finset ℕ) ⊆
        (treeNbrs T r[t]).toFinset := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [List.mem_toFinset]; rcases hz with rfl | rfl <;> assumption
    have heq_f : ({r[t - 1]'(by omega), r[t + 1]'hlast} : Finset ℕ) =
        (treeNbrs T r[t]).toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup (treeNbrs_nodup T _), hdeg2, Finset.card_pair hne])
    have hy_f : y ∈ ({r[t - 1]'(by omega), r[t + 1]'hlast} : Finset ℕ) := by
      rw [heq_f, List.mem_toFinset]; exact hy_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_f
    rcases hy_f with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨hlast, rfl⟩
  · have hrev : r.reverse.headD w = r[t] := by
      cases hlr : r.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hlr) (by intro h; simp [h] at ht2)
      | cons b bs =>
        have h1 : r = bs.reverse ++ [b] := by simpa using congrArg List.reverse hlr
        have hl : r.length = bs.reverse.length + 1 := by simp [h1]
        have hte' : t = bs.reverse.length := by omega
        simp [h1, hte']
    have hdeg1 : (treeNbrs T r[t]).length = 1 := by
      rw [← hrev]; exact hp.2.2.2.2.2.2.2.2
    rcases List.length_eq_one_iff.mp hdeg1 with ⟨a, ha⟩
    rw [ha] at hy_mem hprev_mem
    simp only [List.mem_singleton] at hy_mem hprev_mem
    exact Or.inl (hy_mem.trans hprev_mem.symm)

/-- Classification of `coreVerts (forkCoreMap ...)` and `coreVal` on a `ForkWitness`. -/
theorem forkWitness_mem_coreVerts_iff {T : Graph} {k a b : ℕ}
    {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (_hw : ForkWitness T k a b sources raysA raysB) (x : ℕ) :
    x ∈ coreVerts (forkCoreMap k a b sources raysA raysB) ↔
      ∃ v < 2 * k * (2 * k),
        x = sources.getD (2 * v) 0 ∨
        (∃ t < a, x = (raysA.getD (2 * v) []).getD (t + 1) 0) ∨
        (∃ t < b, x = (raysB.getD (2 * v) []).getD (t + 1) 0) ∨
        x = sources.getD (2 * v + 1) 0 ∨
        (∃ t < a, x = (raysA.getD (2 * v + 1) []).getD (t + 1) 0) ∨
        (∃ t < b, x = (raysB.getD (2 * v + 1) []).getD (t + 1) 0) := by
  simp only [coreVerts_def, forkCoreMap_def]
  simp only [List.map_flatMap, List.mem_flatMap, List.mem_range, List.map_append, List.mem_append,
    List.map_cons, List.map_nil, List.mem_singleton, List.map_map, List.mem_map, Function.comp_def]
  constructor
  · rintro ⟨v, hv, (((((h1 | ⟨t, ht, h2⟩) | ⟨t, ht, h3⟩) | h4) | ⟨t, ht, h5⟩) | ⟨t, ht, h6⟩)⟩
    · exact ⟨v, hv, Or.inl h1⟩
    · exact ⟨v, hv, Or.inr (Or.inl ⟨t, ht, h2.symm⟩)⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨t, ht, h3.symm⟩))⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, h5.symm⟩))))⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, h6.symm⟩))))⟩
  · rintro ⟨v, hv, rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
    · exact ⟨v, hv, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))⟩
    · exact ⟨v, hv, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))))⟩
    · exact ⟨v, hv, Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)))⟩
    · exact ⟨v, hv, Or.inl (Or.inl (Or.inr rfl))⟩
    · exact ⟨v, hv, Or.inl (Or.inr ⟨t, ht, rfl⟩)⟩
    · exact ⟨v, hv, Or.inr ⟨t, ht, rfl⟩⟩


end ForkWitnessSpec

end Papers.arxiv_2301_01696
