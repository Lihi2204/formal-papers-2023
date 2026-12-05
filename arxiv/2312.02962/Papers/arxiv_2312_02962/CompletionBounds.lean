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

public import Papers.arxiv_2312_02962.GreedyCompletion

/-!
# Minimum Perfect Transfer Completion Bounds and Suboptimality (Section 4.1)

Formalizes the Fitch-labeling, completion lower and upper bounds, approximation ratio, and
greedy suboptimality instance of López Sánchez and Lafond (`arXiv:2312.02962v1`, Section 4.1):

- `Papers.arxiv_2312_02962.fitchLabeling`: Fitch pre-labeling `λ` assigning character `c` to
  `v` iff all leaves descending from `v` contain `c`.
- `Papers.arxiv_2312_02962.min_transfers_completion_lower_bound`: Proposition 9
  (`\label{prop:completion-bounds}`, part 1): any PTN with base tree `T` explaining `leafChars`
  has at least `max_{c ∈ 𝒞} (|A_c| - 1)` transfer edges.
- `Papers.arxiv_2312_02962.min_transfers_completion_upper_bound`: Proposition 9
  (`\label{prop:completion-bounds}`, part 2): Algorithm 2 on the Fitch-labeling produces a
  time-consistent PTN with base tree `T` and at most `∑_{c ∈ 𝒞} (|A_c| - 1)` transfer edges.
- `Papers.arxiv_2312_02962.fitch_greedy_approximation_ratio`: Corollary 10: Algorithm 2 on the
  Fitch-labeling is a `|𝒞|`-approximation for Minimum Perfect Transfer Completion.
- `Papers.arxiv_2312_02962.exists_greedy_suboptimal_instance`: Figure 4
  (`\label{fig:greedy-subopt}`, `ptn-greedysubopt.pdf`): explicit 5-taxon instance on `|𝒞| = 2`
  characters where the Fitch greedy bound requires `3` transfers while an optimal PTN uses `2`
  transfers.

## Source correspondence

- `preprint_ptn.tex` (`arXiv:2312.02962v1`, Section 4.1:
  Definition 6, Proposition 9 `\label{prop:completion-bounds}`, Corollary 10, and Figure 4
  `\label{fig:greedy-subopt}`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section FitchAndCompletionBounds

/-- Definition 6 (`\label{def:fitch}`, Section 4.1): the Fitch-labeling `λ` of a tree `T` with
leaf character assignment `leafChars` assigns `c ∈ λ(v)` iff every leaf `u ∈ L(T)` reachable from
`v` satisfies `c ∈ leafChars(u)`. -/
noncomputable def fitchLabeling {V C : Type*} [Fintype V] [Fintype C]
    (T : Digraph V) (leafChars : V → Finset C) : CharLabeling V C :=
  fun v ↦
    @Finset.filter C
      (fun c : C ↦ ∀ u ∈ networkLeaves T, ReflTransGen T.Adj v u → c ∈ leafChars u)
      (Classical.decPred _) Finset.univ

/-- Characterization of membership in `fitchLabeling`. -/
@[simp, grind =]
theorem mem_fitchLabeling_iff {V C : Type*} [Fintype V] [Fintype C]
    {T : Digraph V} {leafChars : V → Finset C} {v : V} {c : C} :
    c ∈ fitchLabeling T leafChars v ↔
      ∀ u ∈ networkLeaves T, ReflTransGen T.Adj v u → c ∈ leafChars u := by
  classical
  simp [fitchLabeling]

/-- The Fitch-labeling is always a no-loss labeling on `T`. -/
theorem fitchLabeling_isNoLoss {V C : Type*} [Fintype V] [Fintype C]
    (T : Digraph V) (leafChars : V → Finset C) :
    IsNoLoss T (fitchLabeling T leafChars) := by
  intro u v huv c hcu
  rw [mem_fitchLabeling_iff] at hcu ⊢
  intro w hw hvw
  exact hcu w hw (ReflTransGen.head huv hvw)

/-- On any binary tree `T`, the Fitch-labeling agrees with `leafChars` on every leaf. -/
theorem fitchLabeling_eq_on_leaves {V C : Type*} [Fintype V] [Fintype C]
    {T : Digraph V} (_hT : IsBinaryTree T)
    (leafChars : V → Finset C) {v : V} (hv : v ∈ networkLeaves T) :
    fitchLabeling T leafChars v = leafChars v := by
  ext c
  rw [mem_fitchLabeling_iff]
  refine ⟨fun h ↦ h v hv ReflTransGen.refl, fun hcv u _ hvu ↦ ?_⟩
  by_cases hcard : Fintype.card V = 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    exact Subsingleton.elim u v ▸ hcv
  · rw [mem_networkLeaves_iff_of_card_ne_one hcard] at hv
    have hsink : T.IsSink v := Digraph.isSink_iff_outDegree_eq_zero.mpr hv.2
    rcases reflTransGen_iff_eq_or_transGen.mp hvu with rfl | htr
    · exact hcv
    · obtain ⟨z, hvz, _⟩ := TransGen.head'_iff.mp htr
      exact (hsink z hvz).elim

private lemma rootedTree_comparable_of_reach {W : Type*} {R : Digraph W} (hR : R.IsRootedTree)
    {u v w : W} (huw : ReflTransGen R.Adj u w) (hvw : ReflTransGen R.Adj v w) :
    ReflTransGen R.Adj u v ∨ ReflTransGen R.Adj v u := by
  induction hvw generalizing u with
  | refl => exact Or.inl huw
  | @tail y z hvy hyz ih =>
    by_cases huz : u = z
    · subst huz; exact Or.inr (hvy.tail hyz)
    · obtain ⟨x, hux, hxz⟩ := TransGen.tail'_iff.mp
        ((reflTransGen_iff_eq_or_transGen.mp huw).resolve_left (Ne.symm huz))
      have hxy : x = y := hR.isRootedForest.eq_of_adj_right hxz hyz
      subst x
      exact ih hux

private lemma rootedTree_comparable_of_path_outDegree_le_one {W : Type*} [Fintype W] {R : Digraph W}
    {u a b : W} (hua : ReflTransGen R.Adj u a) (hub : ReflTransGen R.Adj u b)
    (hout : ∀ w : W, ReflTransGen R.Adj u w → TransGen R.Adj w a → R.outDegree w ≤ 1) :
    ReflTransGen R.Adj a b ∨ ReflTransGen R.Adj b a := by
  induction hub with
  | refl => exact Or.inr hua
  | @tail y z huy hyz ih =>
    rcases ih with hay | hya
    · exact Or.inl (hay.tail hyz)
    · rcases reflTransGen_iff_eq_or_transGen.mp hya with rfl | htr
      · exact Or.inl (ReflTransGen.single hyz)
      · obtain ⟨w, hyw, hwa⟩ := TransGen.head'_iff.mp htr
        have hzw : z = w := by
          by_contra hne
          have hsub : ({z, w} : Set W) ⊆ R.outNeighborSet y := by
            intro x hx
            rcases hx with rfl | rfl
            · exact hyz
            · exact hyw
          have hle : 2 ≤ R.outDegree y := by
            rw [Digraph.outDegree_def, ← Set.ncard_pair hne]
            exact Set.ncard_le_ncard hsub (Set.toFinite _)
          have h1 := hout y huy htr
          omega
        subst hzw
        exact Or.inr hwa

private lemma digraph_exists_leaf_reachable {W : Type*} [Fintype W] {R : Digraph W}
    (hR : R.IsRootedTree) (v : W) :
    ∃ w ∈ networkLeaves R, ReflTransGen R.Adj v w := by
  obtain ⟨w, hwsink, hvw⟩ := Digraph.IsAcyclic.exists_isSink_reflTransGen hR.isAcyclic v
  refine ⟨w, ?_, hvw⟩
  by_cases hcard : Fintype.card W = 1
  · rw [networkLeaves_eq_univ_of_card_eq_one hcard]
    exact Set.mem_univ w
  · rw [mem_networkLeaves_iff_of_card_ne_one hcard]
    refine ⟨?_, Digraph.isSink_iff_outDegree_eq_zero.mp hwsink⟩
    have hle1 : R.inDegree w ≤ 1 := hR.isRootedForest.inDegree_le_one w
    by_cases h0 : R.inDegree w = 0
    · exfalso
      have : Nonempty W := ⟨v⟩
      obtain ⟨r, hr_root, _⟩ := hR.existsUnique_root
      have hrw : r = w := by
        rcases reflTransGen_iff_eq_or_transGen.mp (hr_root.2 w) with h_eq | htr_w
        · exact h_eq.symm
        · exfalso
          obtain ⟨p, _, hpw⟩ := TransGen.tail'_iff.mp htr_w
          have hpos : 0 < R.inDegree w := Digraph.inDegree_pos_iff.mpr ⟨p, hpw⟩
          omega
      subst hrw
      have hcard_le : Fintype.card W ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        have ha : r = a := by
          rcases reflTransGen_iff_eq_or_transGen.mp (hr_root.2 a) with h_eq | htr
          · exact h_eq.symm
          · obtain ⟨z, hrz, _⟩ := TransGen.head'_iff.mp htr
            exact (hwsink z hrz).elim
        have hb : r = b := by
          rcases reflTransGen_iff_eq_or_transGen.mp (hr_root.2 b) with h_eq | htr
          · exact h_eq.symm
          · obtain ⟨z, hrz, _⟩ := TransGen.head'_iff.mp htr
            exact (hwsink z hrz).elim
        exact ha.symm.trans hb
      have hcard_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    · omega

/-- Zone-disjointness lower bound for Proposition 9 (`\label{prop:completion-bounds}`, part 1) on
any finite vertex type `W`, requiring only `G.support.outDegree v ≤ 1` outside `range emb`. -/
theorem min_transfers_completion_lower_bound_of_outDegree_le_one {V W C : Type*} [Fintype V]
    [Fintype W] [Fintype C]
    {T : Digraph V} (hT : IsBinaryTree T)
    (leafChars : V → Finset C)
    (G : TreeBasedNetwork W) (emb : V → W)
    (hemb_inj : Function.Injective emb)
    (hemb_leaves : ∀ w : V, w ∈ networkLeaves T ↔ emb w ∈ networkLeaves G.support)
    (hemb_reach : ∀ x y : V, ReflTransGen T.Adj x y ↔ ReflTransGen G.support.Adj (emb x) (emb y))
    (hout_le : ∀ v : W, v ∉ Set.range emb → G.support.outDegree v ≤ 1)
    (leafChars' : W → Finset C) (l : CharLabeling W C)
    (hexp : Explains G leafChars' l)
    (hagree : ∀ w ∈ networkLeaves T, leafChars' (emb w) = leafChars w)
    (c : C) :
    (firstAppearanceFinset T (fitchLabeling T leafChars) c).card - 1 ≤ G.transfer.arcCount := by
  classical
  let lam := fitchLabeling T leafChars
  let Ac := firstAppearanceFinset T lam c
  change Ac.card - 1 ≤ G.transfer.arcCount
  by_cases hcard_le : Ac.card ≤ 1
  · omega
  have hfa_data : ∀ a ∈ Ac,
      ∃ (pa wa : V),
        T.Adj pa a ∧ c ∉ l (emb pa) ∧
        wa ∈ networkLeaves T ∧ ReflTransGen T.Adj a wa ∧ c ∈ l (emb wa) := by
    intro a ha
    have ha_fa : IsFirstAppearance T lam c a := mem_firstAppearanceFinset_iff.mp ha
    obtain ⟨pa, hpa_a, hc_pa_not⟩ := ha_fa.1
    rw [mem_fitchLabeling_iff, not_forall] at hc_pa_not
    obtain ⟨za, hza_rest⟩ := hc_pa_not
    rw [not_imp] at hza_rest
    obtain ⟨hza_leaf, hza_rest2⟩ := hza_rest
    rw [not_imp] at hza_rest2
    obtain ⟨hpa_za, hc_za_not⟩ := hza_rest2
    have hc_emb_za_not : c ∉ l (emb za) := by
      have hleaf_G : emb za ∈ networkLeaves G.digraph := by
        rw [← G.leaves_eq]
        exact (hemb_leaves za).mp hza_leaf
      rw [hexp.1 (emb za) hleaf_G, hagree za hza_leaf]
      exact hc_za_not
    have hc_emb_pa_not : c ∉ l (emb pa) := by
      intro hc_pa
      exact hc_emb_za_not (hexp.2.1.subset_of_reflTransGen
        ((hemb_reach pa za).mp hpa_za) hc_pa)
    obtain ⟨wa, hwa_leaf, ha_wa⟩ := digraph_exists_leaf_reachable hT.isRootedTree a
    have hc_wa : c ∈ leafChars wa := (mem_fitchLabeling_iff.mp ha_fa.mem_self) wa hwa_leaf ha_wa
    have hc_emb_wa : c ∈ l (emb wa) := by
      have hleaf_G : emb wa ∈ networkLeaves G.digraph := by
        rw [← G.leaves_eq]
        exact (hemb_leaves wa).mp hwa_leaf
      rw [hexp.1 (emb wa) hleaf_G, hagree wa hwa_leaf]
      exact hc_wa
    exact ⟨pa, wa, hpa_a, hc_emb_pa_not, hwa_leaf, ha_wa, hc_emb_wa⟩
  let paOf : ∀ a ∈ Ac, V := fun a ha ↦ (hfa_data a ha).choose
  let waOf : ∀ a ∈ Ac, V := fun a ha ↦ (hfa_data a ha).choose_spec.choose
  have hpa_spec : ∀ a (ha : a ∈ Ac), T.Adj (paOf a ha) a ∧ c ∉ l (emb (paOf a ha)) :=
    fun a ha ↦ ⟨(hfa_data a ha).choose_spec.choose_spec.1,
      (hfa_data a ha).choose_spec.choose_spec.2.1⟩
  have hwa_spec : ∀ a (ha : a ∈ Ac),
      waOf a ha ∈ networkLeaves T ∧ ReflTransGen T.Adj a (waOf a ha) ∧ c ∈ l (emb (waOf a ha)) :=
    fun a ha ↦ (hfa_data a ha).choose_spec.choose_spec.2.2
  let zone : ∀ a ∈ Ac, Set W := fun a ha ↦
    {u | ReflTransGen G.support.Adj (emb a) u ∨
      (ReflTransGen G.support.Adj (emb (paOf a ha)) u ∧
        ReflTransGen G.support.Adj u (emb a) ∧ u ≠ emb (paOf a ha))}
  have hzone_comp_a : ∀ a (ha : a ∈ Ac) (u : W), u ∈ zone a ha →
      ReflTransGen G.support.Adj (emb a) u ∨ ReflTransGen G.support.Adj u (emb a) := by
    intro a ha u hu
    rcases hu with hau | ⟨_, hua, _⟩
    · exact Or.inl hau
    · exact Or.inr hua
  have hzone_strict_subdiv : ∀ a (ha : a ∈ Ac) (u : W),
      u ∈ zone a ha → ¬ReflTransGen G.support.Adj (emb a) u → u ∉ Set.range emb := by
    rintro a ha u hu hnot_au ⟨x, hxu⟩
    subst hxu
    rcases hu with hau | ⟨hpax, hxa, hx_ne_pa⟩
    · exact hnot_au hau
    · have hpa_x_T : ReflTransGen T.Adj (paOf a ha) x := (hemb_reach _ _).mpr hpax
      have hx_a_T : ReflTransGen T.Adj x a := (hemb_reach _ _).mpr hxa
      rcases reflTransGen_iff_eq_or_transGen.mp hpa_x_T with rfl | htr
      · exact hx_ne_pa rfl
      · obtain ⟨y, hpay, hyx⟩ := TransGen.head'_iff.mp htr
        have hya : ReflTransGen T.Adj y a := hyx.trans hx_a_T
        rcases reflTransGen_iff_eq_or_transGen.mp hya with hy_eq | htr'
        · rw [← hy_eq] at hyx
          exact hnot_au ((hemb_reach _ _).mp hyx)
        · obtain ⟨p, hyp, hpa⟩ := TransGen.tail'_iff.mp htr'
          have hp : p = paOf a ha :=
            hT.isRootedTree.isRootedForest.eq_of_adj_right hpa (hpa_spec a ha).1
          exact (hT.1.1 (paOf a ha) (TransGen.head' hpay (hp ▸ hyp))).elim
  have hzone_disj : ∀ a (ha : a ∈ Ac) b (hb : b ∈ Ac), a ≠ b →
      Disjoint (zone a ha) (zone b hb) := by
    intro a ha b hb hab
    rw [Set.disjoint_left]
    intro u hua hub
    have hab_comp_G :
        ReflTransGen G.support.Adj (emb a) (emb b) ∨
        ReflTransGen G.support.Adj (emb b) (emb a) := by
      rcases hzone_comp_a a ha u hua with hau | hua'
      · rcases hzone_comp_a b hb u hub with hbu | hub'
        · exact rootedTree_comparable_of_reach G.isRootedTree_support hau hbu
        · exact Or.inl (hau.trans hub')
      · rcases hzone_comp_a b hb u hub with hbu | hub'
        · exact Or.inr (hbu.trans hua')
        · refine rootedTree_comparable_of_path_outDegree_le_one hua' hub' fun w huw hwa_tr ↦ ?_
          have hwa : ReflTransGen G.support.Adj w (emb a) := hwa_tr.to_reflTransGen
          have hw_in_zone : w ∈ zone a ha := by
            rcases hua with hau | ⟨hpau, _, hu_ne_pa⟩
            · exact Or.inl (hau.trans huw)
            · right
              refine ⟨hpau.trans huw, hwa, fun hwp ↦ ?_⟩
              have htr_wu : TransGen G.support.Adj w u :=
                hwp ▸ (reflTransGen_iff_eq_or_transGen.mp hpau).resolve_left hu_ne_pa
              exact G.isRootedTree_support.isAcyclic w (TransGen.trans_left htr_wu huw)
          have hw_not_range := hzone_strict_subdiv a ha w hw_in_zone fun haw ↦
            G.isRootedTree_support.isAcyclic w (TransGen.trans_left hwa_tr haw)
          exact hout_le w hw_not_range
    rcases hab_comp_G with habG | hbaG
    · exact (firstAppearance_pairwise_incomparable hT.isRootedTree.isRootedForest
        (mem_firstAppearanceFinset_iff.mp ha) (mem_firstAppearanceFinset_iff.mp hb) hab).1
        ((hemb_reach a b).mpr habG)
    · exact (firstAppearance_pairwise_incomparable hT.isRootedTree.isRootedForest
        (mem_firstAppearanceFinset_iff.mp hb) (mem_firstAppearanceFinset_iff.mp ha) hab.symm).1
        ((hemb_reach b a).mpr hbaG)
  obtain ⟨rc, ⟨hrc_mem, hrc_reach⟩, _⟩ := hexp.2.2 c
  have hcross : ∀ a (ha : a ∈ Ac), rc ∉ zone a ha →
      ∃ e ∈ G.transfer.arcSet, e.2 ∈ zone a ha := by
    intro a ha hrc_not
    have hpa_a_G : ReflTransGen G.support.Adj (emb (paOf a ha)) (emb a) :=
      (hemb_reach (paOf a ha) a).mp (ReflTransGen.single (hpa_spec a ha).1)
    have hpa_ne_a : emb (paOf a ha) ≠ emb a := by
      intro heq
      have h1 : paOf a ha = a := hemb_inj heq
      have hadj : T.Adj (paOf a ha) a := (hpa_spec a ha).1
      rw [h1] at hadj
      exact hT.1.1.isLoopless a hadj
    have hstep_cross : ∀ x y : charVerts l c,
        (G.digraph.induce (charVerts l c)).Adj x y →
        x.1 ∉ zone a ha → y.1 ∈ zone a ha → G.transfer.Adj x.1 y.1 := by
      intro x y hxy hx_not hy_in
      rw [Digraph.induce_adj] at hxy
      rcases hxy with hs | ht
      · exfalso
        apply hx_not
        rcases hy_in with hay | ⟨hpay, hya, hy_ne⟩
        · rcases reflTransGen_iff_eq_or_transGen.mp hay with hy_eq | htr
          · obtain ⟨z, hpaz, hza⟩ := TransGen.tail'_iff.mp
              ((reflTransGen_iff_eq_or_transGen.mp hpa_a_G).resolve_left (Ne.symm hpa_ne_a))
            rw [hy_eq] at hs
            have hxz : x.1 = z := G.isRootedTree_support.isRootedForest.eq_of_adj_right hs hza
            rw [hxz]
            refine Or.inr ⟨hpaz, ReflTransGen.single hza, fun hxp ↦ ?_⟩
            exact (hpa_spec a ha).2 ((hxz ▸ hxp) ▸ x.2)
          · obtain ⟨z, haz, hzy⟩ := TransGen.tail'_iff.mp htr
            have hxz : x.1 = z := G.isRootedTree_support.isRootedForest.eq_of_adj_right hs hzy
            rw [hxz]
            exact Or.inl haz
        · obtain ⟨z, hpaz, hzy⟩ := TransGen.tail'_iff.mp
            ((reflTransGen_iff_eq_or_transGen.mp hpay).resolve_left hy_ne)
          have hxz : x.1 = z := G.isRootedTree_support.isRootedForest.eq_of_adj_right hs hzy
          rw [hxz]
          refine Or.inr ⟨hpaz, ReflTransGen.head hzy hya, fun hxp ↦ ?_⟩
          exact (hpa_spec a ha).2 ((hxz ▸ hxp) ▸ x.2)
      · exact ht
    have hpath := hrc_reach (emb (waOf a ha)) (hwa_spec a ha).2.2
    have hwa_in : emb (waOf a ha) ∈ zone a ha :=
      Or.inl ((hemb_reach a (waOf a ha)).mp (hwa_spec a ha).2.1)
    suffices hgen : ∀ w : charVerts l c,
        ReflTransGen (G.digraph.induce (charVerts l c)).Adj ⟨rc, hrc_mem⟩ w →
        w.1 ∈ zone a ha → ∃ e ∈ G.transfer.arcSet, e.2 ∈ zone a ha from
      hgen ⟨emb (waOf a ha), (hwa_spec a ha).2.2⟩ hpath hwa_in
    intro w hpw hw_in
    induction hpw with
    | refl => exact (hrc_not hw_in).elim
    | @tail u v _ huv ih =>
      by_cases hu_in : u.1 ∈ zone a ha
      · exact ih hu_in
      · exact ⟨(u.1, v.1), hstep_cross u v huv hu_in hw_in, hw_in⟩
  let B := Ac.filter fun a ↦ ∃ ha : a ∈ Ac, rc ∉ zone a ha
  have hB_card : Ac.card - 1 ≤ B.card := by
    have hdiff : Ac \ B ⊆ {a ∈ Ac | ∃ ha : a ∈ Ac, rc ∈ zone a ha} := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      simp only [B, Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ha.1, ?_⟩
      by_contra hrc_not
      exact ha.2 ⟨ha.1, ha.1, hrc_not⟩
    have hsub_singleton : ({a ∈ Ac | ∃ ha : a ∈ Ac, rc ∈ zone a ha} : Finset V).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      obtain ⟨ha_mem, hrc_a⟩ := ha.2
      obtain ⟨hb_mem, hrc_b⟩ := hb.2
      by_contra hab
      exact Set.disjoint_left.mp (hzone_disj a ha_mem b hb_mem hab) hrc_a hrc_b
    have hAc_split : Ac.card = (Ac \ B).card + B.card :=
      (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Ac)).symm
    have hle1 : (Ac \ B).card ≤ 1 := le_trans (Finset.card_le_card hdiff) hsub_singleton
    omega
  have hB_exists : ∀ a ∈ B, ∃ e ∈ G.transfer.arcSet, ∃ ha : a ∈ Ac, e.2 ∈ zone a ha := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨ha_mem, hrc_not⟩ := ha.2
    obtain ⟨e, he_arc, he_zone⟩ := hcross a ha_mem hrc_not
    exact ⟨e, he_arc, ha_mem, he_zone⟩
  let f : V → W × W := fun a ↦
    if h : a ∈ B then (hB_exists a h).choose else (rc, rc)
  have hf_mem : ∀ a ∈ B, f a ∈ G.transfer.arcSet := by
    intro a ha
    have hfa : f a = (hB_exists a ha).choose := dite_eq_left ha
    rw [hfa]
    exact (hB_exists a ha).choose_spec.1
  have hf_inj : Set.InjOn f B := by
    intro a ha b hb hfab
    by_contra hab
    have hfa : f a = (hB_exists a ha).choose := dite_eq_left ha
    have hfb : f b = (hB_exists b hb).choose := dite_eq_left hb
    rw [hfa, hfb] at hfab
    obtain ⟨_, ha_mem, hza⟩ := (hB_exists a ha).choose_spec
    obtain ⟨_, hb_mem, hzb⟩ := (hB_exists b hb).choose_spec
    rw [hfab] at hza
    exact Set.disjoint_left.mp (hzone_disj a ha_mem b hb_mem hab) hza hzb
  have himg_sub : ((B.image f : Finset (W × W)) : Set (W × W)) ⊆
      G.transfer.arcSet := by
    rintro e he
    rw [Finset.mem_coe, Finset.mem_image] at he
    obtain ⟨a, ha, rfl⟩ := he
    exact hf_mem a ha
  rw [Digraph.arcCount_def]
  calc
    Ac.card - 1 ≤ B.card := hB_card
    _ = (B.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ = ((B.image f : Finset (W × W)) : Set (W × W)).ncard :=
      (Set.ncard_coe_finset _).symm
    _ ≤ G.transfer.arcSet.ncard := Set.ncard_le_ncard himg_sub (Set.toFinite _)

/-- Proposition 9 (`\label{prop:completion-bounds}`, part 1): let `T` be a binary tree with leaf
character map `leafChars`, and let `A_c` be the set of first-appearance nodes of `c` under the
Fitch-labeling. Any PTN `(G, leafChars')` with base tree `T` explaining `leafChars` has at
least `|A_c| - 1` transfer edges for every character `c ∈ 𝒞`. -/
theorem min_transfers_completion_lower_bound {V W C : Type*} [Fintype V] [Fintype W] [Fintype C]
    {T : Digraph V} (hT : IsBinaryTree T)
    (leafChars : V → Finset C)
    (G : TreeBasedNetwork W) (emb : V → W)
    (hbase : IsBaseTreeEmbedding T G emb)
    (leafChars' : W → Finset C) (l : CharLabeling W C)
    (hexp : Explains G leafChars' l)
    (hagree : ∀ w ∈ networkLeaves T, leafChars' (emb w) = leafChars w)
    (c : C) :
    (firstAppearanceFinset T (fitchLabeling T leafChars) c).card - 1 ≤ G.transfer.arcCount := by
  refine min_transfers_completion_lower_bound_of_outDegree_le_one hT leafChars G emb
    hbase.2.1 hbase.2.2.1 hbase.2.2.2.1 (fun v hv ↦ ?_) leafChars' l hexp hagree c
  have hsub := hbase.2.2.2.2 v hv
  rw [mem_subdivisionNodes_iff] at hsub
  omega

/-- Proposition 9 (`\label{prop:completion-bounds}`, part 2): given a finite binary tree `T`
without subdivision nodes and a leaf character assignment `leafChars` (with every character of
`𝒞` appearing in at least one leaf), Algorithm 2 run on the Fitch-labeling produces a
time-consistent PTN with base tree `T` explaining `leafChars` and using at most
`∑_{c ∈ 𝒞} (|A_c| - 1)` transfer edges. -/
theorem min_transfers_completion_upper_bound {V C : Type*} [Fintype V] [Fintype C]
    {T : Digraph V} (hT : IsBinaryTree T) (hT_noSub : HasNoSubdivisionNodes T)
    (leafChars : V → Finset C)
    (hnonempty_leaf : ∀ c : C, ∃ v ∈ networkLeaves T, c ∈ leafChars v) :
    ∃ out : GreedyCompletionOutput V C,
      IsBaseTreeEmbedding T out.net out.baseEmb ∧
      IsTimeConsistentMap out.net out.timeMap ∧
      (∀ leafChars' : Fin out.numVerts → Finset C,
        (∀ w ∈ networkLeaves T, leafChars' (out.baseEmb w) = leafChars w) →
        Explains out.net leafChars' out.labeling) ∧
      out.net.transfer.arcCount ≤
        ∑ c : C, ((firstAppearanceFinset T (fitchLabeling T leafChars) c).card - 1) := by
  let lam := fitchLabeling T leafChars
  have hnonempty_char : ∀ c : C, ∃ v : V, c ∈ lam v := by
    intro c
    obtain ⟨v, hv, hcv⟩ := hnonempty_leaf c
    refine ⟨v, ?_⟩
    dsimp only [lam]
    rw [fitchLabeling_eq_on_leaves hT leafChars hv]
    exact hcv
  obtain ⟨out, hbase, htc, _, hexp, harc⟩ :=
    exists_greedy_tree_completion hT hT_noSub leafChars lam
      (fitchLabeling_isNoLoss T leafChars)
      (fun v hv ↦ fitchLabeling_eq_on_leaves hT leafChars hv)
      hnonempty_char
  exact ⟨out, hbase, htc, hexp, harc⟩

/-- Corollary 10: Algorithm 2 run on the Fitch-labeling `λ` is a `|𝒞|`-approximation for the
Minimum Perfect Transfer Completion problem. -/
theorem fitch_greedy_approximation_ratio {V C : Type*} [Fintype V] [Fintype C]
    {T : Digraph V} (hT : IsBinaryTree T) (hT_noSub : HasNoSubdivisionNodes T)
    (leafChars : V → Finset C)
    (hnonempty_leaf : ∀ c : C, ∃ v ∈ networkLeaves T, c ∈ leafChars v)
    (opt : ℕ)
    (hopt : ∀ c : C,
      (firstAppearanceFinset T (fitchLabeling T leafChars) c).card - 1 ≤ opt) :
    ∃ out : GreedyCompletionOutput V C,
      IsBaseTreeEmbedding T out.net out.baseEmb ∧
      IsTimeConsistentMap out.net out.timeMap ∧
      (∀ leafChars' : Fin out.numVerts → Finset C,
        (∀ w ∈ networkLeaves T, leafChars' (out.baseEmb w) = leafChars w) →
        Explains out.net leafChars' out.labeling) ∧
      out.net.transfer.arcCount ≤ Fintype.card C * opt := by
  obtain ⟨out, hbase, htc, hexp, harc⟩ :=
    min_transfers_completion_upper_bound hT hT_noSub leafChars hnonempty_leaf
  refine ⟨out, hbase, htc, hexp, le_trans harc ?_⟩
  calc
    ∑ c : C, ((firstAppearanceFinset T (fitchLabeling T leafChars) c).card - 1)
        ≤ ∑ _c : C, opt := Finset.sum_le_sum fun c _ ↦ hopt c
    _ = Fintype.card C * opt := by simp

end FitchAndCompletionBounds

section GreedySuboptimalityExample

/-- The 9-vertex binary phylogenetic tree of Figure 4 (`\label{fig:greedy-subopt}`,
`ptn-greedysubopt.pdf`): root `0`, internal vertices `1, 2, 3`, and 5 leaves `4, 5, 6, 7, 8`. -/
def greedySuboptTree : Digraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 6)) ∨
    (u = 3 ∧ (v = 7 ∨ v = 8))

private instance : DecidableRel greedySuboptTree.Adj := fun u v ↦ by
  dsimp only [greedySuboptTree]
  infer_instance

/-- Leaf character assignment on `Fin 2` (`0 = a`, `1 = b`) for Figure 4: leaves `4, 5, 6 ↦ {a,
b}`, `7 ↦ {b}`, `8 ↦ ∅`. -/
def greedySuboptLeafChars : Fin 9 → Finset (Fin 2)
  | 4 => {0, 1}
  | 5 => {0, 1}
  | 6 => {0, 1}
  | 7 => {1}
  | _ => ∅

private lemma isAcyclic_undirected_of_parentMap {n : ℕ} (R : Digraph (Fin (n + 1)))
    (parent : Fin (n + 1) → Fin (n + 1)) (rank : Fin (n + 1) → ℕ)
    (hadj : ∀ u v : Fin (n + 1), R.Adj u v ↔ v ≠ 0 ∧ parent v = u)
    (hrank : ∀ u : Fin (n + 1), u ≠ 0 → rank (parent u) < rank u) :
    R.IsRootedTree ∧ R.toSimpleGraphInclusive.IsAcyclic := by
  have hrev2 : R.reverse.reverse.IsRootedTree := by
    refine Digraph.isRootedTree_reverse_of_parentMap R.reverse 0 parent rank ?_ ?_
    · intro u v; exact hadj v u
    · exact hrank
  have hrt : R.IsRootedTree := by simpa using hrev2
  exact ⟨hrt, hrt.isOrientedTree.2.2⟩

private lemma fin_inDegree_eq_zero {n : ℕ} {R : Digraph (Fin n)} {v : Fin n}
    (h : R.inNeighborSet v = ∅) : R.inDegree v = 0 := by
  rw [Digraph.inDegree_def, h, Set.ncard_empty]

private lemma fin_inDegree_eq_one {n : ℕ} {R : Digraph (Fin n)} {v : Fin n} (a : Fin n)
    (h : R.inNeighborSet v = {a}) : R.inDegree v = 1 := by
  rw [Digraph.inDegree_def, h, Set.ncard_singleton]

private lemma fin_inDegree_eq_two {n : ℕ} {R : Digraph (Fin n)} {v : Fin n} (a b : Fin n)
    (hab : a ≠ b) (h : R.inNeighborSet v = {a, b}) : R.inDegree v = 2 := by
  rw [Digraph.inDegree_def, h, Set.ncard_pair hab]

private lemma fin_outDegree_eq_zero {n : ℕ} {R : Digraph (Fin n)} {v : Fin n}
    (h : R.outNeighborSet v = ∅) : R.outDegree v = 0 := by
  rw [Digraph.outDegree_def, h, Set.ncard_empty]

private lemma fin_outDegree_eq_one {n : ℕ} {R : Digraph (Fin n)} {v : Fin n} (a : Fin n)
    (h : R.outNeighborSet v = {a}) : R.outDegree v = 1 := by
  rw [Digraph.outDegree_def, h, Set.ncard_singleton]

private lemma fin_outDegree_eq_two {n : ℕ} {R : Digraph (Fin n)} {v : Fin n} (a b : Fin n)
    (hab : a ≠ b) (h : R.outNeighborSet v = {a, b}) : R.outDegree v = 2 := by
  rw [Digraph.outDegree_def, h, Set.ncard_pair hab]

private def greedySuboptTreeParent : Fin 9 → Fin 9
  | 1 => 0 | 2 => 0 | 4 => 1 | 5 => 1 | 3 => 2 | 6 => 2 | 7 => 3 | 8 => 3 | _ => 0

private def greedySuboptTreeRank : Fin 9 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 4 => 2 | 5 => 2 | 3 => 2 | 6 => 2 | _ => 3

private lemma greedySuboptTree_deg_exact (v : Fin 9) :
    (v = 0 ∧ greedySuboptTree.inDegree v = 0 ∧ greedySuboptTree.outDegree v = 2) ∨
    ((v = 1 ∨ v = 2 ∨ v = 3) ∧
      greedySuboptTree.inDegree v = 1 ∧ greedySuboptTree.outDegree v = 2) ∨
    ((v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8) ∧
      greedySuboptTree.inDegree v = 1 ∧ greedySuboptTree.outDegree v = 0) := by
  fin_cases v
  · left
    refine ⟨rfl, fin_inDegree_eq_zero ?_, fin_outDegree_eq_two 1 2 (by decide) ?_⟩ <;>
      (ext x; fin_cases x <;>
        simp [Digraph.inNeighborSet_def, Digraph.outNeighborSet_def, greedySuboptTree])
  · right; left
    refine ⟨by decide, fin_inDegree_eq_one 0 ?_, fin_outDegree_eq_two 4 5 (by decide) ?_⟩ <;>
      (ext x; fin_cases x <;>
        simp [Digraph.inNeighborSet_def, Digraph.outNeighborSet_def, greedySuboptTree])
  · right; left
    refine ⟨by decide, fin_inDegree_eq_one 0 ?_, fin_outDegree_eq_two 3 6 (by decide) ?_⟩ <;>
      (ext x; fin_cases x <;>
        simp [Digraph.inNeighborSet_def, Digraph.outNeighborSet_def, greedySuboptTree])
  · right; left
    refine ⟨by decide, fin_inDegree_eq_one 2 ?_, fin_outDegree_eq_two 7 8 (by decide) ?_⟩ <;>
      (ext x; fin_cases x <;>
        simp [Digraph.inNeighborSet_def, Digraph.outNeighborSet_def, greedySuboptTree])
  · right; right
    refine ⟨by decide, fin_inDegree_eq_one 1 ?_, fin_outDegree_eq_zero ?_⟩ <;>
      (ext x; fin_cases x <;>
        simp [Digraph.inNeighborSet_def, Digraph.outNeighborSet_def, greedySuboptTree])
  · right; right
    refine ⟨by decide, fin_inDegree_eq_one 1 ?_, fin_outDegree_eq_zero ?_⟩ <;>
      (ext x; fin_cases x <;>
        simp [Digraph.inNeighborSet_def, Digraph.outNeighborSet_def, greedySuboptTree])
  · right; right
    refine ⟨by decide, fin_inDegree_eq_one 2 ?_, fin_outDegree_eq_zero ?_⟩ <;>
      (ext x; fin_cases x <;>
        simp [Digraph.inNeighborSet_def, Digraph.outNeighborSet_def, greedySuboptTree])
  · right; right
    refine ⟨by decide, fin_inDegree_eq_one 3 ?_, fin_outDegree_eq_zero ?_⟩ <;>
      (ext x; fin_cases x <;>
        simp [Digraph.inNeighborSet_def, Digraph.outNeighborSet_def, greedySuboptTree])
  · right; right
    refine ⟨by decide, fin_inDegree_eq_one 3 ?_, fin_outDegree_eq_zero ?_⟩ <;>
      (ext x; fin_cases x <;>
        simp [Digraph.inNeighborSet_def, Digraph.outNeighborSet_def, greedySuboptTree])

/-- `greedySuboptTree` is a binary tree without subdivision nodes. -/
theorem greedySuboptTree_isBinaryTree :
    IsBinaryTree greedySuboptTree ∧ HasNoSubdivisionNodes greedySuboptTree := by
  obtain ⟨hrt, hacyc_u⟩ := isAcyclic_undirected_of_parentMap greedySuboptTree
    greedySuboptTreeParent greedySuboptTreeRank
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> decide)
    (fun u hu ↦ by fin_cases u <;> revert hu <;> decide)
  have hdeg : ∀ v : Fin 9,
      (greedySuboptTree.inDegree v = 0 ∧ greedySuboptTree.outDegree v = 2) ∨
      (greedySuboptTree.inDegree v = 1 ∧ greedySuboptTree.outDegree v = 0) ∨
      (greedySuboptTree.inDegree v = 1 ∧ greedySuboptTree.outDegree v = 2) ∨
      (greedySuboptTree.inDegree v = 2 ∧ greedySuboptTree.outDegree v = 1) ∨
      (greedySuboptTree.inDegree v = 1 ∧ greedySuboptTree.outDegree v = 1) := by
    intro v
    rcases greedySuboptTree_deg_exact v with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  refine ⟨⟨⟨hrt.isAcyclic, Or.inr ⟨?_, hdeg⟩⟩, hacyc_u⟩, ?_⟩
  · obtain ⟨_, hin0, hout0⟩ :=
      (greedySuboptTree_deg_exact 0).resolve_right (by simp)
    refine ⟨0, ⟨hin0, hout0⟩, fun y ⟨hy_in, _⟩ ↦ ?_⟩
    rcases greedySuboptTree_deg_exact y with ⟨hy0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · exact hy0
    · omega
    · omega
  · rw [hasNoSubdivisionNodes_iff]
    intro v
    rcases greedySuboptTree_deg_exact v with ⟨_, h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> omega

private lemma greedySuboptTree_leaves :
    networkLeaves greedySuboptTree = ({4, 5, 6, 7, 8} : Finset (Fin 9)) := by
  ext w
  rw [mem_networkLeaves_iff_of_card_ne_one (by decide)]
  rcases greedySuboptTree_deg_exact w with ⟨rfl, h1, _⟩ | ⟨hw, _, h2⟩ | ⟨hw, h1, h2⟩
  · simp [h1]
  · rcases hw with rfl | rfl | rfl <;> simp [h2]
  · rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [h1, h2]

private lemma greedySuboptTree_reach_two {a b c : Fin 9}
    (h1 : greedySuboptTree.Adj a b) (h2 : greedySuboptTree.Adj b c) :
    ReflTransGen greedySuboptTree.Adj a c :=
  ReflTransGen.head h1 (ReflTransGen.single h2)

private lemma greedySuboptTree_reach_three {a b c d : Fin 9}
    (h1 : greedySuboptTree.Adj a b) (h2 : greedySuboptTree.Adj b c)
    (h3 : greedySuboptTree.Adj c d) :
    ReflTransGen greedySuboptTree.Adj a d :=
  ReflTransGen.head h1 (ReflTransGen.head h2 (ReflTransGen.single h3))

private lemma greedySuboptTree_reach_iff (u v : Fin 9) :
    ReflTransGen greedySuboptTree.Adj u v ↔
      u = v ∨
      (u = 0 ∧ v ≠ 0) ∨
      (u = 1 ∧ (v = 4 ∨ v = 5)) ∨
      (u = 2 ∧ (v = 3 ∨ v = 6 ∨ v = 7 ∨ v = 8)) ∨
      (u = 3 ∧ (v = 7 ∨ v = 8)) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail y z _ hyz ih =>
      rcases ih with rfl | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
      · fin_cases u <;> fin_cases z <;> revert hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
  · intro h
    fin_cases u <;> fin_cases v <;> simp at h <;>
      first
      | exact ReflTransGen.refl
      | exact ReflTransGen.single (by decide)
      | exact greedySuboptTree_reach_two (b := 1) (by decide) (by decide)
      | exact greedySuboptTree_reach_two (b := 2) (by decide) (by decide)
      | exact greedySuboptTree_reach_two (b := 3) (by decide) (by decide)
      | exact greedySuboptTree_reach_three (b := 2) (c := 3) (by decide) (by decide) (by decide)

/-- Under the Fitch-labeling on `greedySuboptTree`, the greedy upper bound
`∑ c, (|A_c| - 1)` equals `3` (`|A_0| = 2`, `|A_1| = 3`). -/
theorem greedySubopt_fitch_bound_eq_three :
    ∑ c : Fin 2,
      ((firstAppearanceFinset greedySuboptTree
        (fitchLabeling greedySuboptTree greedySuboptLeafChars) c).card - 1) = 3 := by
  have hA0 : firstAppearanceFinset greedySuboptTree
      (fitchLabeling greedySuboptTree greedySuboptLeafChars) 0 = {1, 6} := by
    ext v
    rw [mem_firstAppearanceFinset_iff]
    fin_cases v <;> constructor <;> intro h
    · obtain ⟨⟨u, huv, _⟩, _⟩ := h; fin_cases u <;> revert huv <;> decide
    · simp at h
    · decide
    · refine ⟨⟨0, by decide, ?_⟩, ?_⟩
      · rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]; push Not
        exact ⟨8, by decide, (greedySuboptTree_reach_iff 0 8).mpr (by decide), by decide⟩
      · intro w h1w
        rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]
        intro u hu hwu
        have h1u := h1w.trans hwu
        rw [greedySuboptTree_reach_iff] at h1u
        fin_cases u <;> revert hu h1u <;> decide
    · obtain ⟨_, hv⟩ := h; have hv' := hv 2 ReflTransGen.refl
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves] at hv'
      have h8 := hv' 8 (by decide) ((greedySuboptTree_reach_iff 2 8).mpr (by decide))
      revert h8; decide
    · simp at h
    · obtain ⟨_, hv⟩ := h; have hv' := hv 3 ReflTransGen.refl
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves] at hv'
      have h8 := hv' 8 (by decide) ((greedySuboptTree_reach_iff 3 8).mpr (by decide))
      revert h8; decide
    · simp at h
    · obtain ⟨⟨u, huv, hnu⟩, _⟩ := h
      have hu1 : u = 1 := by fin_cases u <;> revert huv <;> decide
      subst hu1; exfalso; apply hnu
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]
      intro w hw h1w; rw [greedySuboptTree_reach_iff] at h1w
      fin_cases w <;> revert hw h1w <;> decide
    · simp at h
    · obtain ⟨⟨u, huv, hnu⟩, _⟩ := h
      have hu1 : u = 1 := by fin_cases u <;> revert huv <;> decide
      subst hu1; exfalso; apply hnu
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]
      intro w hw h1w; rw [greedySuboptTree_reach_iff] at h1w
      fin_cases w <;> revert hw h1w <;> decide
    · simp at h
    · decide
    · refine ⟨⟨2, by decide, ?_⟩, ?_⟩
      · rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]; push Not
        exact ⟨8, by decide, (greedySuboptTree_reach_iff 2 8).mpr (by decide), by decide⟩
      · intro w h6w
        rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]
        intro u hu hwu
        have h6u := h6w.trans hwu
        rw [greedySuboptTree_reach_iff] at h6u
        fin_cases u <;> revert hu h6u <;> decide
    · obtain ⟨_, hv⟩ := h; have hv' := hv 7 ReflTransGen.refl
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves] at hv'
      have h7 := hv' 7 (by decide) ReflTransGen.refl; revert h7; decide
    · simp at h
    · obtain ⟨_, hv⟩ := h; have hv' := hv 8 ReflTransGen.refl
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves] at hv'
      have h8 := hv' 8 (by decide) ReflTransGen.refl; revert h8; decide
    · simp at h
  have hA1 : firstAppearanceFinset greedySuboptTree
      (fitchLabeling greedySuboptTree greedySuboptLeafChars) 1 = {1, 6, 7} := by
    ext v
    rw [mem_firstAppearanceFinset_iff]
    fin_cases v <;> constructor <;> intro h
    · obtain ⟨⟨u, huv, _⟩, _⟩ := h; fin_cases u <;> revert huv <;> decide
    · simp at h
    · decide
    · refine ⟨⟨0, by decide, ?_⟩, ?_⟩
      · rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]; push Not
        exact ⟨8, by decide, (greedySuboptTree_reach_iff 0 8).mpr (by decide), by decide⟩
      · intro w h1w
        rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]
        intro u hu hwu
        have h1u := h1w.trans hwu
        rw [greedySuboptTree_reach_iff] at h1u
        fin_cases u <;> revert hu h1u <;> decide
    · obtain ⟨_, hv⟩ := h; have hv' := hv 2 ReflTransGen.refl
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves] at hv'
      have h8 := hv' 8 (by decide) ((greedySuboptTree_reach_iff 2 8).mpr (by decide))
      revert h8; decide
    · simp at h
    · obtain ⟨_, hv⟩ := h; have hv' := hv 3 ReflTransGen.refl
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves] at hv'
      have h8 := hv' 8 (by decide) ((greedySuboptTree_reach_iff 3 8).mpr (by decide))
      revert h8; decide
    · simp at h
    · obtain ⟨⟨u, huv, hnu⟩, _⟩ := h
      have hu1 : u = 1 := by fin_cases u <;> revert huv <;> decide
      subst hu1; exfalso; apply hnu
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]
      intro w hw h1w; rw [greedySuboptTree_reach_iff] at h1w
      fin_cases w <;> revert hw h1w <;> decide
    · simp at h
    · obtain ⟨⟨u, huv, hnu⟩, _⟩ := h
      have hu1 : u = 1 := by fin_cases u <;> revert huv <;> decide
      subst hu1; exfalso; apply hnu
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]
      intro w hw h1w; rw [greedySuboptTree_reach_iff] at h1w
      fin_cases w <;> revert hw h1w <;> decide
    · simp at h
    · decide
    · refine ⟨⟨2, by decide, ?_⟩, ?_⟩
      · rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]; push Not
        exact ⟨8, by decide, (greedySuboptTree_reach_iff 2 8).mpr (by decide), by decide⟩
      · intro w h6w
        rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]
        intro u hu hwu
        have h6u := h6w.trans hwu
        rw [greedySuboptTree_reach_iff] at h6u
        fin_cases u <;> revert hu h6u <;> decide
    · decide
    · refine ⟨⟨3, by decide, ?_⟩, ?_⟩
      · rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]; push Not
        exact ⟨8, by decide, (greedySuboptTree_reach_iff 3 8).mpr (by decide), by decide⟩
      · intro w h7w
        rw [mem_fitchLabeling_iff, greedySuboptTree_leaves]
        intro u hu hwu
        have h7u := h7w.trans hwu
        rw [greedySuboptTree_reach_iff] at h7u
        fin_cases u <;> revert hu h7u <;> decide
    · obtain ⟨_, hv⟩ := h; have hv' := hv 8 ReflTransGen.refl
      rw [mem_fitchLabeling_iff, greedySuboptTree_leaves] at hv'
      have h8 := hv' 8 (by decide) ReflTransGen.refl; revert h8; decide
    · simp at h
  rw [Fin.sum_univ_two, hA0, hA1]
  decide

private def greedySuboptSupport : Digraph (Fin 13) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 9 ∨ v = 10)) ∨
    (u = 9 ∧ v = 4) ∨
    (u = 10 ∧ v = 5) ∨
    (u = 2 ∧ (v = 3 ∨ v = 11)) ∨
    (u = 11 ∧ v = 6) ∨
    (u = 3 ∧ (v = 12 ∨ v = 8)) ∨
    (u = 12 ∧ v = 7)

private instance : DecidableRel greedySuboptSupport.Adj := fun u v ↦ by
  dsimp only [greedySuboptSupport]; infer_instance

private def greedySuboptTransfer : Digraph (Fin 13) where
  Adj u v := (u = 9 ∧ v = 11) ∨ (u = 10 ∧ v = 12)

private instance : DecidableRel greedySuboptTransfer.Adj := fun u v ↦ by
  dsimp only [greedySuboptTransfer]; infer_instance

private def greedySuboptOptLabel : CharLabeling (Fin 13) (Fin 2)
  | 1 => {0, 1}
  | 9 => {0, 1}
  | 4 => {0, 1}
  | 10 => {0, 1}
  | 5 => {0, 1}
  | 11 => {0, 1}
  | 6 => {0, 1}
  | 12 => {1}
  | 7 => {1}
  | _ => ∅

private noncomputable def greedySuboptTime : Fin 13 → ℝ
  | 0 => 5
  | 1 => 4
  | 2 => 4
  | 9 => 3
  | 11 => 3
  | 3 => 2
  | 10 => 3 / 2
  | 12 => 3 / 2
  | _ => 0

private def greedySuboptSupParent : Fin 13 → Fin 13
  | 1 => 0 | 2 => 0 | 9 => 1 | 10 => 1 | 4 => 9 | 5 => 10
  | 3 => 2 | 11 => 2 | 6 => 11 | 12 => 3 | 8 => 3 | 7 => 12 | _ => 0

private def greedySuboptSupRank : Fin 13 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 9 => 2 | 10 => 2 | 3 => 2 | 11 => 2
  | 4 => 3 | 5 => 3 | 6 => 3 | 12 => 3 | 8 => 3 | _ => 4

private def greedySuboptCombRank : Fin 13 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 9 => 2 | 10 => 2 | 3 => 3 | 11 => 3
  | 4 => 4 | 5 => 4 | 6 => 4 | 12 => 4 | 8 => 4 | _ => 5

private abbrev greedySuboptComb : Digraph (Fin 13) :=
  greedySuboptSupport ⊔ greedySuboptTransfer

private lemma greedySuboptComb_acyclic : greedySuboptComb.IsAcyclic := by
  have hcomb_rank : ∀ u v : Fin 13, greedySuboptComb.Adj u v →
      greedySuboptCombRank u < greedySuboptCombRank v := by
    intro u v huv
    dsimp only [greedySuboptComb] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  intro v hv
  have hgen : ∀ a b : Fin 13, TransGen greedySuboptComb.Adj a b →
      greedySuboptCombRank a < greedySuboptCombRank b := by
    intro a b hab
    induction hab with
    | single h => exact hcomb_rank _ _ h
    | @tail _ c _ hbc ih => exact lt_trans ih (hcomb_rank _ _ hbc)
  exact lt_irrefl _ (hgen v v hv)

private lemma greedySuboptComb_inDegree_eq (v : Fin 13) :
    greedySuboptComb.inDegree v =
      if v = 0 then 0 else if v = 11 ∨ v = 12 then 2 else 1 := by
  fin_cases v
  · exact fin_inDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false] <;> decide)
  · exact fin_inDegree_eq_one 0 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 0 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 2 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 9 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 10 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 11 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 12 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 3 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 1 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 1 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_two 2 9 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_two 3 10 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)

private lemma greedySuboptComb_outDegree_eq (v : Fin 13) :
    greedySuboptComb.outDegree v =
      if v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 9 ∨ v = 10 then 2
      else if v = 11 ∨ v = 12 then 1 else 0 := by
  fin_cases v
  · exact fin_outDegree_eq_two 1 2 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_two 9 10 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_two 3 11 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_two 12 8 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false] <;> decide)
  · exact fin_outDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false] <;> decide)
  · exact fin_outDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false] <;> decide)
  · exact fin_outDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false] <;> decide)
  · exact fin_outDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false] <;> decide)
  · exact fin_outDegree_eq_two 4 11 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_two 5 12 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_one 6 (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_one 7 (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptComb,
        greedySuboptSupport, greedySuboptTransfer, Digraph.sup_adj, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] <;> decide)

private lemma greedySuboptComb_deg_exact (v : Fin 13) :
    (v = 0 ∧ greedySuboptComb.inDegree v = 0 ∧ greedySuboptComb.outDegree v = 2) ∨
    ((v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 9 ∨ v = 10) ∧
      greedySuboptComb.inDegree v = 1 ∧ greedySuboptComb.outDegree v = 2) ∨
    ((v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8) ∧
      greedySuboptComb.inDegree v = 1 ∧ greedySuboptComb.outDegree v = 0) ∨
    ((v = 11 ∨ v = 12) ∧
      greedySuboptComb.inDegree v = 2 ∧ greedySuboptComb.outDegree v = 1) := by
  rw [greedySuboptComb_inDegree_eq, greedySuboptComb_outDegree_eq]
  fin_cases v <;> decide

private lemma greedySuboptSupport_inDegree_eq (v : Fin 13) :
    greedySuboptSupport.inDegree v = if v = 0 then 0 else 1 := by
  fin_cases v
  · exact fin_inDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false] <;> decide)
  · exact fin_inDegree_eq_one 0 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 0 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 2 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 9 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 10 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 11 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 12 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 3 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 1 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 1 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 2 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_inDegree_eq_one 3 (by
      ext x; fin_cases x <;> simp only [Digraph.inNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)

private lemma greedySuboptSupport_outDegree_eq (v : Fin 13) :
    greedySuboptSupport.outDegree v =
      if v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 then 2
      else if v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 then 1 else 0 := by
  fin_cases v
  · exact fin_outDegree_eq_two 1 2 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_two 9 10 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_two 3 11 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_two 12 8 (by decide) (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false] <;> decide)
  · exact fin_outDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false] <;> decide)
  · exact fin_outDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false] <;> decide)
  · exact fin_outDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false] <;> decide)
  · exact fin_outDegree_eq_zero (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false] <;> decide)
  · exact fin_outDegree_eq_one 4 (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_one 5 (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_one 6 (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)
  · exact fin_outDegree_eq_one 7 (by
      ext x; fin_cases x <;> simp only [Digraph.outNeighborSet_def, greedySuboptSupport,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide)

private lemma greedySuboptSupport_deg_exact (v : Fin 13) :
    (v = 0 ∧ greedySuboptSupport.inDegree v = 0 ∧ greedySuboptSupport.outDegree v = 2) ∨
    ((v = 1 ∨ v = 2 ∨ v = 3) ∧
      greedySuboptSupport.inDegree v = 1 ∧ greedySuboptSupport.outDegree v = 2) ∨
    ((v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8) ∧
      greedySuboptSupport.inDegree v = 1 ∧ greedySuboptSupport.outDegree v = 0) ∨
    ((v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12) ∧
      greedySuboptSupport.inDegree v = 1 ∧ greedySuboptSupport.outDegree v = 1) := by
  rw [greedySuboptSupport_inDegree_eq, greedySuboptSupport_outDegree_eq]
  fin_cases v <;> decide

private lemma greedySuboptSupport_reach_two {a b c : Fin 13}
    (h1 : greedySuboptSupport.Adj a b) (h2 : greedySuboptSupport.Adj b c) :
    ReflTransGen greedySuboptSupport.Adj a c :=
  ReflTransGen.head h1 (ReflTransGen.single h2)

private lemma greedySuboptSupport_reach_three {a b c d : Fin 13}
    (h1 : greedySuboptSupport.Adj a b) (h2 : greedySuboptSupport.Adj b c)
    (h3 : greedySuboptSupport.Adj c d) :
    ReflTransGen greedySuboptSupport.Adj a d :=
  ReflTransGen.head h1 (ReflTransGen.head h2 (ReflTransGen.single h3))

private lemma greedySuboptSupport_reach_four {a b c d e : Fin 13}
    (h1 : greedySuboptSupport.Adj a b) (h2 : greedySuboptSupport.Adj b c)
    (h3 : greedySuboptSupport.Adj c d) (h4 : greedySuboptSupport.Adj d e) :
    ReflTransGen greedySuboptSupport.Adj a e :=
  ReflTransGen.head h1 (ReflTransGen.head h2 (ReflTransGen.head h3 (ReflTransGen.single h4)))

private lemma greedySuboptSupport_reach_iff (u v : Fin 13) :
    ReflTransGen greedySuboptSupport.Adj u v ↔
      u = v ∨
      (u = 0 ∧ v ≠ 0) ∨
      (u = 1 ∧ (v = 9 ∨ v = 10 ∨ v = 4 ∨ v = 5)) ∨
      (u = 9 ∧ v = 4) ∨
      (u = 10 ∧ v = 5) ∨
      (u = 2 ∧ (v = 3 ∨ v = 11 ∨ v = 6 ∨ v = 12 ∨ v = 7 ∨ v = 8)) ∨
      (u = 11 ∧ v = 6) ∨
      (u = 3 ∧ (v = 12 ∨ v = 7 ∨ v = 8)) ∨
      (u = 12 ∧ v = 7) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail y z _ hyz ih =>
      rcases ih with rfl | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ |
        ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
      · fin_cases u <;> fin_cases z <;> revert hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
      · fin_cases y <;> fin_cases z <;> revert hy hyz <;> decide
  · intro h
    fin_cases u <;> fin_cases v <;> simp at h <;>
      first
      | exact ReflTransGen.refl
      | exact ReflTransGen.single (by decide)
      | exact greedySuboptSupport_reach_two (b := 1) (by decide) (by decide)
      | exact greedySuboptSupport_reach_two (b := 2) (by decide) (by decide)
      | exact greedySuboptSupport_reach_two (b := 3) (by decide) (by decide)
      | exact greedySuboptSupport_reach_two (b := 9) (by decide) (by decide)
      | exact greedySuboptSupport_reach_two (b := 10) (by decide) (by decide)
      | exact greedySuboptSupport_reach_two (b := 11) (by decide) (by decide)
      | exact greedySuboptSupport_reach_two (b := 12) (by decide) (by decide)
      | exact greedySuboptSupport_reach_three (b := 1) (c := 9) (by decide) (by decide) (by decide)
      | exact greedySuboptSupport_reach_three (b := 1) (c := 10) (by decide) (by decide) (by decide)
      | exact greedySuboptSupport_reach_three (b := 2) (c := 3) (by decide) (by decide) (by decide)
      | exact greedySuboptSupport_reach_three (b := 2) (c := 11) (by decide) (by decide) (by decide)
      | exact greedySuboptSupport_reach_three (b := 3) (c := 12) (by decide) (by decide) (by decide)
      | exact greedySuboptSupport_reach_four (b := 2) (c := 3) (d := 12)
          (by decide) (by decide) (by decide) (by decide)

private lemma greedySubopt_emb_reach (x y : Fin 9) :
    ReflTransGen greedySuboptTree.Adj x y ↔
      ReflTransGen greedySuboptSupport.Adj (Fin.castAdd 4 x) (Fin.castAdd 4 y) := by
  rw [greedySuboptTree_reach_iff, greedySuboptSupport_reach_iff]
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> decide

private lemma greedySubopt_subdiv_of_not_range (v : Fin 13) (hv : v ∉ Set.range (Fin.castAdd 4)) :
    v ∈ subdivisionNodes greedySuboptSupport := by
  have hv_ge : 9 ≤ v.1 := by
    by_contra hlt
    exact hv ⟨⟨v.1, by omega⟩, Fin.ext rfl⟩
  clear hv
  have hv_cases : v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 := by
    fin_cases v <;> revert hv_ge <;> decide
  rw [mem_subdivisionNodes_iff, greedySuboptSupport_inDegree_eq,
    greedySuboptSupport_outDegree_eq]
  rcases hv_cases with rfl | rfl | rfl | rfl <;> decide

private lemma greedySubopt_time_support (u v : Fin 13) (huv : greedySuboptSupport.Adj u v) :
    greedySuboptTime v < greedySuboptTime u := by
  dsimp only [greedySuboptSupport] at huv
  rcases huv with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;>
    (subst h1 h2; dsimp only [greedySuboptTime]; norm_num)

private lemma greedySubopt_time_transfer (u v : Fin 13) (huv : greedySuboptTransfer.Adj u v) :
    greedySuboptTime u = greedySuboptTime v := by
  dsimp only [greedySuboptTransfer] at huv
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (subst h1 h2; dsimp only [greedySuboptTime]; norm_num)

private lemma greedySuboptComb_leaf_cases (u : Fin 13)
    (hu : greedySuboptComb.inDegree u = 1 ∧ greedySuboptComb.outDegree u = 0) :
    u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 := by
  rw [greedySuboptComb_inDegree_eq, greedySuboptComb_outDegree_eq] at hu
  fin_cases u <;> revert hu <;> decide

private lemma greedySubopt_optLabel_noLoss :
    IsNoLoss greedySuboptSupport greedySuboptOptLabel := by
  intro u v huv c hcu
  dsimp only [greedySuboptSupport] at huv
  rcases huv with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;>
    (subst h1 h2; fin_cases c <;> revert hcu <;> decide)

private lemma greedySubopt_induce_step {c : Fin 2} {a b : Fin 13}
    (ha : a ∈ charVerts greedySuboptOptLabel c) (hb : b ∈ charVerts greedySuboptOptLabel c)
    (hab : greedySuboptComb.Adj a b) :
    (greedySuboptComb.induce (charVerts greedySuboptOptLabel c)).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
  Digraph.induce_adj.mpr hab

private lemma greedySubopt_optLabel_uniqueOrigin (c : Fin 2) :
    HasUniqueOrigin greedySuboptComb (charVerts greedySuboptOptLabel c) := by
  have h1_mem : (1 : Fin 13) ∈ charVerts greedySuboptOptLabel c := by
    simp only [mem_charVerts_iff]
    fin_cases c <;> decide
  refine ⟨1, ⟨h1_mem, ?_⟩, ?_⟩
  · intro u hu
    simp only [mem_charVerts_iff] at hu
    fin_cases c
    · have hu_cases : u = 1 ∨ u = 9 ∨ u = 4 ∨ u = 10 ∨ u = 5 ∨ u = 11 ∨ u = 6 := by
        fin_cases u <;> revert hu <;> decide
      rcases hu_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ReflTransGen.refl
      · exact ReflTransGen.single (greedySubopt_induce_step h1_mem hu (by decide))
      · have h9 : (9 : Fin 13) ∈ charVerts greedySuboptOptLabel 0 := by
          simp only [mem_charVerts_iff]; decide
        exact ReflTransGen.head (greedySubopt_induce_step h1_mem h9 (by decide))
          (ReflTransGen.single (greedySubopt_induce_step h9 hu (by decide)))
      · exact ReflTransGen.single (greedySubopt_induce_step h1_mem hu (by decide))
      · have h10 : (10 : Fin 13) ∈ charVerts greedySuboptOptLabel 0 := by
          simp only [mem_charVerts_iff]; decide
        exact ReflTransGen.head (greedySubopt_induce_step h1_mem h10 (by decide))
          (ReflTransGen.single (greedySubopt_induce_step h10 hu (by decide)))
      · have h9 : (9 : Fin 13) ∈ charVerts greedySuboptOptLabel 0 := by
          simp only [mem_charVerts_iff]; decide
        exact ReflTransGen.head (greedySubopt_induce_step h1_mem h9 (by decide))
          (ReflTransGen.single (greedySubopt_induce_step h9 hu (by decide)))
      · have h9 : (9 : Fin 13) ∈ charVerts greedySuboptOptLabel 0 := by
          simp only [mem_charVerts_iff]; decide
        have h11 : (11 : Fin 13) ∈ charVerts greedySuboptOptLabel 0 := by
          simp only [mem_charVerts_iff]; decide
        exact ReflTransGen.head (greedySubopt_induce_step h1_mem h9 (by decide))
          (ReflTransGen.head (greedySubopt_induce_step h9 h11 (by decide))
            (ReflTransGen.single (greedySubopt_induce_step h11 hu (by decide))))
    · have hu_cases : u = 1 ∨ u = 9 ∨ u = 4 ∨ u = 10 ∨ u = 5 ∨
          u = 11 ∨ u = 6 ∨ u = 12 ∨ u = 7 := by
        fin_cases u <;> revert hu <;> decide
      rcases hu_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ReflTransGen.refl
      · exact ReflTransGen.single (greedySubopt_induce_step h1_mem hu (by decide))
      · have h9 : (9 : Fin 13) ∈ charVerts greedySuboptOptLabel 1 := by
          simp only [mem_charVerts_iff]; decide
        exact ReflTransGen.head (greedySubopt_induce_step h1_mem h9 (by decide))
          (ReflTransGen.single (greedySubopt_induce_step h9 hu (by decide)))
      · exact ReflTransGen.single (greedySubopt_induce_step h1_mem hu (by decide))
      · have h10 : (10 : Fin 13) ∈ charVerts greedySuboptOptLabel 1 := by
          simp only [mem_charVerts_iff]; decide
        exact ReflTransGen.head (greedySubopt_induce_step h1_mem h10 (by decide))
          (ReflTransGen.single (greedySubopt_induce_step h10 hu (by decide)))
      · have h9 : (9 : Fin 13) ∈ charVerts greedySuboptOptLabel 1 := by
          simp only [mem_charVerts_iff]; decide
        exact ReflTransGen.head (greedySubopt_induce_step h1_mem h9 (by decide))
          (ReflTransGen.single (greedySubopt_induce_step h9 hu (by decide)))
      · have h9 : (9 : Fin 13) ∈ charVerts greedySuboptOptLabel 1 := by
          simp only [mem_charVerts_iff]; decide
        have h11 : (11 : Fin 13) ∈ charVerts greedySuboptOptLabel 1 := by
          simp only [mem_charVerts_iff]; decide
        exact ReflTransGen.head (greedySubopt_induce_step h1_mem h9 (by decide))
          (ReflTransGen.head (greedySubopt_induce_step h9 h11 (by decide))
            (ReflTransGen.single (greedySubopt_induce_step h11 hu (by decide))))
      · have h10 : (10 : Fin 13) ∈ charVerts greedySuboptOptLabel 1 := by
          simp only [mem_charVerts_iff]; decide
        exact ReflTransGen.head (greedySubopt_induce_step h1_mem h10 (by decide))
          (ReflTransGen.single (greedySubopt_induce_step h10 hu (by decide)))
      · have h10 : (10 : Fin 13) ∈ charVerts greedySuboptOptLabel 1 := by
          simp only [mem_charVerts_iff]; decide
        have h12 : (12 : Fin 13) ∈ charVerts greedySuboptOptLabel 1 := by
          simp only [mem_charVerts_iff]; decide
        exact ReflTransGen.head (greedySubopt_induce_step h1_mem h10 (by decide))
          (ReflTransGen.head (greedySubopt_induce_step h10 h12 (by decide))
            (ReflTransGen.single (greedySubopt_induce_step h12 hu (by decide))))
  · rintro r' ⟨hr'_mem, hr'_reach⟩
    have hto : ReflTransGen greedySuboptComb.Adj r' 1 := by
      have hsub := hr'_reach 1 h1_mem
      have hlift : ∀ {x y : {v // v ∈ charVerts greedySuboptOptLabel c}},
          ReflTransGen (greedySuboptComb.induce (charVerts greedySuboptOptLabel c)).Adj x y →
          ReflTransGen greedySuboptComb.Adj x.1 y.1 := by
        intro x y hxy
        induction hxy with
        | refl => exact ReflTransGen.refl
        | @tail _ z _ hstep ih => exact ih.tail (Digraph.induce_adj.mp hstep)
      exact hlift hsub
    have hrk : greedySuboptCombRank r' ≤ greedySuboptCombRank 1 := by
      have hmono : ∀ {a b : Fin 13},
          ReflTransGen greedySuboptComb.Adj a b →
          greedySuboptCombRank a ≤ greedySuboptCombRank b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | @tail y z _ hyz ih =>
          have hlt : greedySuboptCombRank y < greedySuboptCombRank z := by
            dsimp only [greedySuboptComb] at hyz
            fin_cases y <;> fin_cases z <;> revert hyz <;> decide
          exact le_trans ih (le_of_lt hlt)
      exact hmono hto
    clear hr'_reach
    simp only [mem_charVerts_iff] at hr'_mem
    fin_cases c <;> fin_cases r' <;> revert hr'_mem hrk <;> decide

private lemma greedySuboptTransfer_arcCount : greedySuboptTransfer.arcCount = 2 := by
  rw [Digraph.arcCount_def]
  have harc : greedySuboptTransfer.arcSet = {(9, 11), (10, 12)} := by
    ext ⟨u, v⟩
    simp only [Digraph.arcSet_def, greedySuboptTransfer, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  rw [harc, Set.ncard_pair (by decide)]

/-- Figure 4 (`\label{fig:greedy-subopt}`, `ptn-greedysubopt.pdf`): Algorithm 2 on the
Fitch-labeling can be strictly suboptimal: on `(greedySuboptTree, greedySuboptLeafChars)`,
the Fitch greedy bound adds `3` transfer edges, whereas there exists a time-consistent PTN
with base tree `greedySuboptTree` explaining `greedySuboptLeafChars` using only `2` transfer
edges. -/
theorem exists_greedy_suboptimal_instance :
    ∃ (G : TreeBasedNetwork (Fin 13)) (emb : Fin 9 → Fin 13)
      (l : CharLabeling (Fin 13) (Fin 2)) (τ : Fin 13 → ℝ),
      IsBaseTreeEmbedding greedySuboptTree G emb ∧
      IsTimeConsistentMap G τ ∧
      (∀ leafChars' : Fin 13 → Finset (Fin 2),
        (∀ w ∈ networkLeaves greedySuboptTree, leafChars' (emb w) = greedySuboptLeafChars w) →
        Explains G leafChars' l) ∧
      G.transfer.arcCount = 2 ∧
      G.transfer.arcCount <
        ∑ c : Fin 2,
          ((firstAppearanceFinset greedySuboptTree
            (fitchLabeling greedySuboptTree greedySuboptLeafChars) c).card - 1) := by
  obtain ⟨hrt_sup, _⟩ := isAcyclic_undirected_of_parentMap greedySuboptSupport
    greedySuboptSupParent greedySuboptSupRank
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> decide)
    (fun u hu ↦ by fin_cases u <;> revert hu <;> decide)
  have hdeg_comb : ∀ v : Fin 13,
      (greedySuboptComb.inDegree v = 0 ∧ greedySuboptComb.outDegree v = 2) ∨
      (greedySuboptComb.inDegree v = 1 ∧ greedySuboptComb.outDegree v = 0) ∨
      (greedySuboptComb.inDegree v = 1 ∧ greedySuboptComb.outDegree v = 2) ∨
      (greedySuboptComb.inDegree v = 2 ∧ greedySuboptComb.outDegree v = 1) ∨
      (greedySuboptComb.inDegree v = 1 ∧ greedySuboptComb.outDegree v = 1) := by
    intro v
    rw [greedySuboptComb_inDegree_eq, greedySuboptComb_outDegree_eq]
    fin_cases v <;> decide
  let G : TreeBasedNetwork (Fin 13) := {
    support := greedySuboptSupport
    transfer := greedySuboptTransfer
    disjoint_edges := by
      rw [disjoint_iff]
      ext u v
      fin_cases u <;> fin_cases v <;> decide
    isBinaryNetwork_digraph := by
      refine ⟨greedySuboptComb_acyclic, Or.inr ⟨?_, hdeg_comb⟩⟩
      refine ⟨0, ?_, fun y ⟨hy_in, _⟩ ↦ ?_⟩
      · dsimp only
        rw [greedySuboptComb_inDegree_eq, greedySuboptComb_outDegree_eq]
        decide
      · rw [greedySuboptComb_inDegree_eq] at hy_in
        fin_cases y <;> revert hy_in <;> decide
    no_subdivision_digraph := by
      rw [hasNoSubdivisionNodes_iff]
      intro v
      rw [greedySuboptComb_inDegree_eq, greedySuboptComb_outDegree_eq]
      fin_cases v <;> decide
    isRootedTree_support := hrt_sup
    leaves_eq := by
      ext v
      rw [mem_networkLeaves_iff_of_card_ne_one (by decide),
        mem_networkLeaves_iff_of_card_ne_one (by decide)]
      change (greedySuboptSupport.inDegree v = 1 ∧ greedySuboptSupport.outDegree v = 0) ↔
        (greedySuboptComb.inDegree v = 1 ∧ greedySuboptComb.outDegree v = 0)
      rw [greedySuboptSupport_inDegree_eq, greedySuboptSupport_outDegree_eq,
        greedySuboptComb_inDegree_eq, greedySuboptComb_outDegree_eq]
      fin_cases v <;> decide }
  let emb : Fin 9 → Fin 13 := Fin.castAdd 4
  refine ⟨G, emb, greedySuboptOptLabel, greedySuboptTime, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨greedySuboptTree_isBinaryTree.1, Fin.castAdd_injective 9 4, ?_, ?_, ?_⟩
    · intro w
      rw [mem_networkLeaves_iff_of_card_ne_one (by decide),
        mem_networkLeaves_iff_of_card_ne_one (by decide),
        greedySuboptSupport_inDegree_eq, greedySuboptSupport_outDegree_eq]
      rcases greedySuboptTree_deg_exact w with ⟨rfl, ht1, _⟩ | ⟨hw, _, ht2⟩ | ⟨hw, ht1, ht2⟩
      · simp [emb, ht1]
      · rcases hw with rfl | rfl | rfl <;> simp [emb, ht2]
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [emb, ht1, ht2]
    · intro x y
      exact greedySubopt_emb_reach x y
    · intro v hv
      exact greedySubopt_subdiv_of_not_range v hv
  · exact ⟨fun u v huv ↦ greedySubopt_time_support u v huv,
      fun u v huv ↦ greedySubopt_time_transfer u v huv⟩
  · intro leafChars' hleaf_match
    refine ⟨?_, greedySubopt_optLabel_noLoss, greedySubopt_optLabel_uniqueOrigin⟩
    intro u hu
    rw [mem_networkLeaves_iff_of_card_ne_one (by decide)] at hu
    rcases greedySuboptComb_leaf_cases u hu with rfl | rfl | rfl | rfl | rfl
    · have h1 := hleaf_match 4 (by rw [greedySuboptTree_leaves]; decide)
      dsimp [emb] at h1; rw [h1]; decide
    · have h1 := hleaf_match 5 (by rw [greedySuboptTree_leaves]; decide)
      dsimp [emb] at h1; rw [h1]; decide
    · have h1 := hleaf_match 6 (by rw [greedySuboptTree_leaves]; decide)
      dsimp [emb] at h1; rw [h1]; decide
    · have h1 := hleaf_match 7 (by rw [greedySuboptTree_leaves]; decide)
      dsimp [emb] at h1; rw [h1]; decide
    · have h1 := hleaf_match 8 (by rw [greedySuboptTree_leaves]; decide)
      dsimp [emb] at h1; rw [h1]; decide
  · exact greedySuboptTransfer_arcCount
  · rw [greedySubopt_fitch_bound_eq_three, greedySuboptTransfer_arcCount]
    omega

end GreedySuboptimalityExample

end Papers.arxiv_2312_02962
