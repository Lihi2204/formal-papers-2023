module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.UCD
public import Papers.arxiv_2306_16899.ModuleBounds

import Mathlib.Tactic.Linarith

/-!
# General Kernelization Strategy and Quadratic Vertex Bound (Theorem 1)

This module formalizes **Theorem 1** (`thm:strategy`, [DPT23], proved in Section 3.4 of
Dumas and Perez 2023, `arXiv:2306.16899v2`) and its immediate corollary giving the explicit
`276k² + 58k` vertex bound for instances reduced under Rules 1–5:

* `thm_strategy`: If `(G, k)` is a YES-instance of Trivially Perfect Editing reduced under
  Rules 1 and 2, in which every trivially perfect module has size `≤ p(k)` and every comb has
  size `≤ c(k)`, then `|V(G)| ≤ 8k² + 10k + 4k(2p(k) + c(k))`.
* `reduced_vertex_bound`: Combining `thm_strategy` with Lemmas 6 and 8 (`p(k) = 11k + 2`,
  `c(k) = 45k + 8`), every YES-instance reduced under Rules 1–5 has `|V(G)| ≤ 276k² + 58k`.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph

universe u

/-! ### Rooted-forest path and ancestor helpers -/

/-- If `a` is a strict ancestor of `b` in a rooted forest, there exists a unique child `c` of `a`
on the path from `a` to `b`. -/
private theorem RootedForest.exists_child_anc {ι : Type u} (F : RootedForest ι) {a b : ι}
    (hab : F.IsAnc a b) (hne : a ≠ b) :
    ∃ c : ι, F.parent c = some a ∧ F.IsAnc c b := by
  induction hab with
  | refl => exact (hne rfl).elim
  | @step b' p hp hap ih =>
    by_cases hpa : a = p
    · subst hpa; exact ⟨b', hp, .refl b'⟩
    · obtain ⟨c, hc, hcp⟩ := ih hpa
      exact ⟨c, hc, .step hp hcp⟩

/-- Any two distinct strict ancestors of the same node are comparable by depth. -/
private theorem RootedForest.isAnc_of_depth_le {ι : Type u} {F : RootedForest ι} {a b c : ι}
    (hac : F.IsAnc a c) (hbc : F.IsAnc b c) (hle : F.depth a ≤ F.depth b) :
    F.IsAnc a b := by
  rcases RootedForest.IsAnc.total_of_common_desc hac hbc with h | h
  · exact h
  · have hle' := h.depth_le
    have heq : a = b := by
      cases h with
      | refl => rfl
      | step hp h' =>
        have := h'.depth_le
        have := F.depth_parent _ _ hp
        omega
    exact heq ▸ .refl a

/-- Along a strict ancestor chain `a < b` in a rooted forest, the child of `a` leading to `b` is
unique. -/
private theorem RootedForest.child_anc_unique {ι : Type u} {F : RootedForest ι} {a b c₁ c₂ : ι}
    (hp₁ : F.parent c₁ = some a) (h₁ : F.IsAnc c₁ b)
    (hp₂ : F.parent c₂ = some a) (h₂ : F.IsAnc c₂ b) : c₁ = c₂ := by
  have hd₁ : F.depth c₁ = F.depth a + 1 := F.depth_parent c₁ a hp₁
  have hd₂ : F.depth c₂ = F.depth a + 1 := F.depth_parent c₂ a hp₂
  have h12 := RootedForest.isAnc_of_depth_le h₁ h₂ (by omega)
  have h21 := RootedForest.isAnc_of_depth_le h₂ h₁ (by omega)
  exact h12.antisymm h21

/-- Walk up `k` parent steps from a node `b` whose depth is `≥ F.depth a + k` along `IsAnc a b`. -/
private theorem RootedForest.exists_anc_of_depth {ι : Type u} (F : RootedForest ι) {a b : ι}
    (hab : F.IsAnc a b) (d : ℕ) (hd1 : F.depth a ≤ d) (hd2 : d ≤ F.depth b) :
    ∃ t : ι, F.IsAnc a t ∧ F.IsAnc t b ∧ F.depth t = d := by
  induction hab with
  | refl => exact ⟨a, .refl a, .refl a, by omega⟩
  | @step b' p hp hap ih =>
    have hpd : F.depth b' = F.depth p + 1 := F.depth_parent b' p hp
    by_cases heq : d = F.depth b'
    · exact ⟨b', .step hp hap, .refl b', heq.symm⟩
    · obtain ⟨t, hat, htp, htd⟩ := ih (by omega)
      exact ⟨t, hat, .step hp htp, htd⟩

private theorem RootedForest.isAnc_iff_eq_or_parent {ι : Type u} {F : RootedForest ι} {a b : ι} :
    F.IsAnc a b ↔ a = b ∨ ∃ p, F.parent b = some p ∧ F.IsAnc a p := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step hp h' => exact Or.inr ⟨_, hp, h'⟩
  · rintro (rfl | ⟨p, hp, h'⟩)
    · exact .refl _
    · exact .step hp h'

private theorem RootedForest.depth_lt_of_isAnc_ne {ι : Type u} {F : RootedForest ι} {a b : ι}
    (hab : F.IsAnc a b) (hne : a ≠ b) : F.depth a < F.depth b := by
  rcases RootedForest.isAnc_iff_eq_or_parent.mp hab with rfl | ⟨p, hp, h'⟩
  · exact (hne rfl).elim
  · have := h'.depth_le; have := F.depth_parent _ _ hp; omega

/-- **Theorem 1** (`thm:strategy`, [DPT23]): Let `(G, k)` be a YES-instance of Trivially Perfect
Editing reduced under Rules 1 and 2, such that every trivially perfect module of `G` has size at
most `p(k)` and every comb `(C, R)` of `G` has size at most `c(k)`. Then
`|V(G)| ≤ 8k² + 10k + 4k(2p(k) + c(k))`. -/
theorem thm_strategy {V : Type u} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hR1 : ReducedRule1 G) (hR2 : ReducedRule2 G k)
    (p c : ℕ → ℕ)
    (hp : ∀ M : Set V, G.IsModule M → IsTriviallyPerfect (G.induce M) → M.ncard ≤ p k)
    (hc : ∀ C R : Set V, IsComb G C R → (C ∪ R).ncard ≤ c k)
    (hyes : HasKEditing G k) :
    Fintype.card V ≤ 8 * k ^ 2 + 10 * k + 4 * k * (2 * p k + c k) := by
  classical
  by_cases hVne : Nonempty V
  swap
  · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hVne)]; exact Nat.zero_le _
  obtain ⟨F, hF⟩ := hyes
  let H : SimpleGraph V := editGraph G F
  obtain ⟨n, ⟨U⟩⟩ := exists_ucf_of_isTriviallyPerfect H hF.2.2
  let ι := ULift.{u} (Fin n)
  let _ : Fintype ι := inferInstance
  let _ : DecidableEq ι := inferInstance
  -- Helper: unique node of U containing a vertex v.
  have hbag_unique : ∀ {s t : ι} {v : V}, v ∈ U.bag s → v ∈ U.bag t → s = t := by
    intro s t v hs ht
    by_contra hne; exact Set.disjoint_left.mp (U.bag_disjoint hne) hs ht
  -- Step 1: Set A of nodes whose bag contains an affected vertex; |A| ≤ 2k.
  let A : Finset ι := Finset.univ.filter fun t : ι ↦ ∃ v ∈ U.bag t, IsAffected F v
  have hA_card : A.card ≤ 2 * k := by
    set affV : Finset V := Finset.univ.filter fun v : V ↦ ∃ e ∈ F, v ∈ e
    have hchoose : ∀ t ∈ A, ∃ v ∈ affV, v ∈ U.bag t := by
      intro t ht
      obtain ⟨v, hvbag, hvaff⟩ := (Finset.mem_filter.mp ht).2
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvaff⟩, hvbag⟩
    have hle : A.card ≤ affV.card := by
      refine Finset.card_le_card_of_injOn
        (fun t ↦ if h : t ∈ A then Classical.choose (hchoose t h) else Classical.arbitrary V)
        ?_ ?_
      · intro t ht
        have htA : t ∈ A := ht
        change (if h : t ∈ A then Classical.choose (hchoose t h) else Classical.arbitrary V) ∈ affV
        simp only [htA, ↓reduceDIte]
        exact (Classical.choose_spec (hchoose t htA)).1
      · intro t₁ ht₁ t₂ ht₂ heq
        have ht₁A : t₁ ∈ A := ht₁
        have ht₂A : t₂ ∈ A := ht₂
        change (if h : t₁ ∈ A then Classical.choose (hchoose t₁ h) else Classical.arbitrary V) =
          (if h : t₂ ∈ A then Classical.choose (hchoose t₂ h) else Classical.arbitrary V) at heq
        simp only [ht₁A, ht₂A, ↓reduceDIte] at heq
        have h1 := (Classical.choose_spec (hchoose t₁ ht₁A)).2
        have h2 := (Classical.choose_spec (hchoose t₂ ht₂A)).2
        exact hbag_unique h1 (heq ▸ h2)
    have haff : affV.card ≤ 2 * F.card := card_affected_le F
    have hFk : F.card ≤ k := hF.2.1
    omega
  -- Helper: any subset of unaffected vertices in a single bag has size ≤ k + 1 (by Rule 2).
  have hunaff_bag_le : ∀ (t : ι) (S : Set V), S ⊆ U.bag t → (∀ v ∈ S, ¬ IsAffected F v) →
      S.ncard ≤ k + 1 := by
    intro t S hSsub hSunaff
    by_cases hSne : S.Nonempty
    · obtain ⟨u, hu⟩ := hSne
      have hsub : S ⊆ criticalCliqueOf G u := by
        intro v hv
        change TrueTwinEq G u v
        ext w
        simp only [mem_closedNeighborSet]
        rw [← adj_editGraph_of_not_affected (hSunaff u hu),
          ← adj_editGraph_of_not_affected (hSunaff v hv)]
        obtain ⟨sw, hsw⟩ := U.bag_cover w
        by_cases hwu : w = u
        · subst hwu
          by_cases huv : w = v
          · subst huv; simp
          · exact iff_of_true (Or.inl rfl)
              (Or.inr ((U.adj_iff (hSsub hv) (hSsub hu)).mpr ⟨Ne.symm huv, Or.inl (.refl t)⟩))
        · by_cases hwv : w = v
          · subst hwv
            exact iff_of_true
              (Or.inr ((U.adj_iff (hSsub hu) (hSsub hv)).mpr ⟨Ne.symm hwu, Or.inl (.refl t)⟩))
              (Or.inl rfl)
          · simp only [hwu, hwv, false_or]
            rw [U.adj_iff (hSsub hu) hsw, U.adj_iff (hSsub hv) hsw]
            simp [Ne.symm hwu, Ne.symm hwv]
      exact (Set.ncard_le_ncard hsub).trans (hR2 _ (isCriticalClique_iff_exists_eq.mpr ⟨u, rfl⟩))
    · rw [Set.not_nonempty_iff_eq_empty] at hSne; rw [hSne, Set.ncard_empty]; omega
  -- Step 2: Every root of U.forest has an A-descendant (by Rule 1!).
  have hroot_hasA : ∀ r : ι, U.forest.parent r = none → ∃ a ∈ A, U.forest.IsAnc r a := by
    intro r hr
    by_contra hno
    push Not at hno
    let W : Set V := ⋃ (s : ι) (_ : U.forest.IsAnc r s), U.bag s
    have hW_unaff : ∀ v ∈ W, ¬ IsAffected F v := by
      intro v hv hvaff
      simp only [W, Set.mem_iUnion, exists_prop] at hv
      rcases hv with ⟨s, hrs, hvs⟩
      exact hno s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvs, hvaff⟩) hrs
    obtain ⟨v₀, hv₀⟩ := U.bag_nonempty r
    have hv₀W : v₀ ∈ W := Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨.refl r, hv₀⟩⟩
    let C : G.ConnectedComponent := G.connectedComponentMk v₀
    have hC_eq : C.supp = W := by
      ext v
      constructor
      · intro hv
        obtain ⟨p⟩ := ConnectedComponent.exact hv.symm
        have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ W → y ∈ W := by
          intro x y q
          induction q with
          | nil => exact id
          | @cons x y z hxy _ ih =>
            intro hxW
            have hxyH : H.Adj x y := (adj_editGraph_of_not_affected (hW_unaff x hxW)).mpr hxy
            simp only [W, Set.mem_iUnion, exists_prop] at hxW
            rcases hxW with ⟨sx, hrsx, hxsx⟩
            obtain ⟨sy, hysy⟩ := U.bag_cover y
            have hyW : y ∈ W := by
              simp only [W, Set.mem_iUnion, exists_prop]
              rcases U.adj_comparable hxsx hysy hxyH with h1 | h2
              · exact ⟨sy, hrsx.trans h1, hysy⟩
              · rcases RootedForest.IsAnc.total_of_common_desc hrsx h2 with h3 | h3
                · exact ⟨sy, h3, hysy⟩
                · rcases RootedForest.isAnc_iff_eq_or_parent.mp h3 with rfl | ⟨p, hp, _⟩
                  · exact ⟨sy, .refl sy, hysy⟩
                  · rw [hr] at hp; cases hp
            exact ih hyW
        exact hwalk p hv₀W
      · intro hvW
        by_cases heq : v = v₀
        · subst heq; exact rfl
        · simp only [W, Set.mem_iUnion, exists_prop] at hvW
          rcases hvW with ⟨s, hrs, hvs⟩
          have hadjH : H.Adj v₀ v := (U.adj_iff hv₀ hvs).mpr ⟨Ne.symm heq, Or.inl hrs⟩
          have hadjG : G.Adj v₀ v := (adj_editGraph_of_not_affected (hW_unaff v₀ hv₀W)).mp hadjH
          exact ConnectedComponent.eq.mpr (Adj.reachable hadjG.symm)
    have hC_tp : IsTriviallyPerfect (G.induce C.supp) := by
      let emb : G.induce C.supp ↪g H :=
        { toFun := Subtype.val
          inj' := Subtype.val_injective
          map_rel_iff' := fun {x y} ↦
            adj_editGraph_of_not_affected (hW_unaff x.1 (hC_eq ▸ x.2)) }
      exact hF.2.2.of_embedding emb
    exact hR1 C hC_tp
  -- Step 3: Define the LCA + roots closure A' and prove |A'| ≤ 4k via double counting!
  let hasA (t : ι) : Prop := ∃ a ∈ A, U.forest.IsAnc t a
  let isBranch (t : ι) : Prop :=
    ∃ c₁ c₂ : ι, c₁ ≠ c₂ ∧ U.forest.parent c₁ = some t ∧ U.forest.parent c₂ = some t ∧
      hasA c₁ ∧ hasA c₂
  let A' : Finset ι := Finset.univ.filter fun t : ι ↦
    t ∈ A ∨ U.forest.parent t = none ∨ isBranch t
  have hA_sub_A' : A ⊆ A' := fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ht⟩
  have hroot_mem_A' : ∀ r : ι, U.forest.parent r = none → r ∈ A' := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl hr)⟩
  have hA'_hasA : ∀ t ∈ A', hasA t := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with htA | htR | ⟨c₁, _, _, hp₁, _, ⟨a, haA, hc₁a⟩, _⟩
    · exact ⟨t, htA, .refl t⟩
    · exact hroot_hasA t htR
    · exact ⟨a, haA, RootedForest.IsAnc.trans (.step hp₁ (.refl t)) hc₁a⟩
  have hA'_card : A'.card ≤ 4 * k := by
    let hasAF : Finset ι := Finset.univ.filter hasA
    let rootsF : Finset ι := hasAF.filter fun t ↦ U.forest.parent t = none
    let cnt (t : ι) : ℕ := (hasAF.filter fun c ↦ U.forest.parent c = some t).card
    have hsum_cnt : ∑ t ∈ hasAF, cnt t + rootsF.card = hasAF.card := by
      have hnonroots :
          ∑ t ∈ hasAF, cnt t = (hasAF.filter fun c ↦ U.forest.parent c ≠ none).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext c
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨t, _, hc, hpc⟩; exact ⟨hc, by rw [hpc]; simp⟩
          · rintro ⟨hc, hne⟩
            cases hpc : U.forest.parent c with
            | none => exact (hne hpc).elim
            | some p =>
              obtain ⟨a, haA, hca⟩ := (Finset.mem_filter.mp hc).2
              exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haA,
                RootedForest.IsAnc.trans (.step hpc (.refl p)) hca⟩, hc, rfl⟩
        · intro t₁ _ t₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro c hc₁ hc₂
          have h1 := (Finset.mem_filter.mp hc₁).2
          have h2 := (Finset.mem_filter.mp hc₂).2
          rw [h1] at h2
          exact hne (Option.some.inj h2)
      rw [hnonroots]
      have hpart := Finset.card_filter_add_card_filter_not (s := hasAF)
        (p := fun c ↦ U.forest.parent c = none)
      have hcomm :
          (hasAF.filter fun c ↦ U.forest.parent c ≠ none).card + rootsF.card = hasAF.card := by
        simpa [rootsF, add_comm] using hpart
      exact hcomm
    let L : Finset ι := hasAF.filter fun t ↦ cnt t = 0
    let M : Finset ι := hasAF.filter fun t ↦ cnt t = 1
    let B : Finset ι := hasAF.filter fun t ↦ 2 ≤ cnt t
    have hL_sub_A : L ⊆ A := by
      intro t ht
      have hthas : hasA t := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      have ht0 : cnt t = 0 := (Finset.mem_filter.mp ht).2
      obtain ⟨a, haA, hta⟩ := hthas
      by_cases heq : t = a
      · exact heq ▸ haA
      · obtain ⟨c, hpc, hca⟩ := U.forest.exists_child_anc hta heq
        have hc_in : c ∈ hasAF.filter fun c' ↦ U.forest.parent c' = some t :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haA, hca⟩, hpc⟩
        have hpos : 0 < cnt t := Finset.card_pos.mpr ⟨c, hc_in⟩
        omega
    have hdisj_LM : Disjoint L M := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj_LB : Disjoint L B := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj_MB : Disjoint M B := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hcov : hasAF = L ∪ M ∪ B := by
      ext t; simp only [L, M, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ht; by_cases h0 : cnt t = 0; · exact Or.inl (Or.inl ⟨ht, h0⟩)
        by_cases h1 : cnt t = 1; · exact Or.inl (Or.inr ⟨ht, h1⟩)
        exact Or.inr ⟨ht, by omega⟩
      · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
    have hhasAF_card : hasAF.card = L.card + M.card + B.card := by
      rw [hcov, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_LB, hdisj_MB⟩),
        Finset.card_union_of_disjoint hdisj_LM]
    have hsum_ge : M.card + 2 * B.card ≤ ∑ t ∈ hasAF, cnt t := by
      rw [hcov, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_LB, hdisj_MB⟩),
        Finset.sum_union hdisj_LM]
      have hM : M.card ≤ ∑ t ∈ M, cnt t := by
        calc M.card = ∑ _ ∈ M, 1 := by simp
          _ ≤ ∑ t ∈ M, cnt t := Finset.sum_le_sum fun t ht ↦ by
              have := (Finset.mem_filter.mp ht).2; omega
      have hB : 2 * B.card ≤ ∑ t ∈ B, cnt t := by
        calc 2 * B.card = ∑ _ ∈ B, 2 := by simp [mul_comm]
          _ ≤ ∑ t ∈ B, cnt t := Finset.sum_le_sum fun t ht ↦ (Finset.mem_filter.mp ht).2
      omega
    have hBR_le_A : B.card + rootsF.card ≤ A.card := by
      have hLA : L.card ≤ A.card := Finset.card_le_card hL_sub_A
      omega
    have hA'_sub : A' ⊆ A ∪ (B ∪ rootsF) := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with htA | htR | ⟨c₁, c₂, hne, hp₁, hp₂, hc₁, hc₂⟩
      · exact Finset.mem_union_left _ htA
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hroot_hasA t htR⟩, htR⟩))
      · refine Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hA'_hasA t ht⟩, ?_⟩))
        have h1 : c₁ ∈ hasAF.filter fun c ↦ U.forest.parent c = some t :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁⟩, hp₁⟩
        have h2 : c₂ ∈ hasAF.filter fun c ↦ U.forest.parent c = some t :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂⟩, hp₂⟩
        have hpair : ({c₁, c₂} : Finset ι) ⊆ hasAF.filter fun c ↦ U.forest.parent c = some t := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1
          · exact Finset.mem_singleton.mp hx' ▸ h2
        have hcard2 : ({c₁, c₂} : Finset ι).card = 2 := Finset.card_pair hne
        have hle := Finset.card_le_card hpair
        have h2le : 2 ≤ (hasAF.filter fun c ↦ U.forest.parent c = some t).card := hcard2 ▸ hle
        exact h2le
    have hle1 := (Finset.card_le_card hA'_sub).trans (Finset.card_union_le _ _)
    have hle2 := Finset.card_union_le B rootsF
    omega
  -- Step 4: Deepest strict A'-ancestor for any non-root node (in particular any t ∉ A').
  have hex_anc : ∀ t : ι, U.forest.parent t ≠ none →
      ∃ a ∈ A', U.forest.IsAnc a t ∧ a ≠ t ∧
        ∀ a' ∈ A', U.forest.IsAnc a' t → a' ≠ t → U.forest.IsAnc a' a := by
    intro t ht
    obtain ⟨r, hr, hrt⟩ := U.forest.exists_root_anc t
    have hrne : r ≠ t := fun h ↦ ht (h ▸ hr)
    let cands : Finset ι := A'.filter fun a ↦ U.forest.IsAnc a t ∧ a ≠ t
    have hne : cands.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hroot_mem_A' r hr, hrt, hrne⟩⟩
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image cands U.forest.depth hne
    have haspec := Finset.mem_filter.mp ha
    refine ⟨a, haspec.1, haspec.2.1, haspec.2.2, fun a' ha' ha't ha'ne ↦ ?_⟩
    have ha'_in : a' ∈ cands := Finset.mem_filter.mpr ⟨ha', ha't, ha'ne⟩
    exact RootedForest.isAnc_of_depth_le ha't haspec.2.1 (hmax a' ha'_in)
  -- Helper: deepest strict A'-ancestor function `anc t` and first child `cfirst t`.
  let anc (t : ι) (ht : U.forest.parent t ≠ none) : ι := Classical.choose (hex_anc t ht)
  have hanc_spec : ∀ t (ht : U.forest.parent t ≠ none),
      anc t ht ∈ A' ∧ U.forest.IsAnc (anc t ht) t ∧ anc t ht ≠ t ∧
        ∀ a' ∈ A', U.forest.IsAnc a' t → a' ≠ t → U.forest.IsAnc a' (anc t ht) :=
    fun t ht ↦ Classical.choose_spec (hex_anc t ht)
  have hnot_A'_nonroot : ∀ {t : ι}, t ∉ A' → U.forest.parent t ≠ none := fun ht hp ↦
    ht (hroot_mem_A' _ hp)
  have hex_cfirst : ∀ (t : ι) (ht : U.forest.parent t ≠ none),
      ∃ c : ι, U.forest.parent c = some (anc t ht) ∧ U.forest.IsAnc c t :=
    fun t ht ↦ U.forest.exists_child_anc (hanc_spec t ht).2.1 (hanc_spec t ht).2.2.1
  let cfirst (t : ι) (ht : U.forest.parent t ≠ none) : ι := Classical.choose (hex_cfirst t ht)
  have hcfirst_spec : ∀ (t : ι) (ht : U.forest.parent t ≠ none),
      U.forest.parent (cfirst t ht) = some (anc t ht) ∧ U.forest.IsAnc (cfirst t ht) t :=
    fun t ht ↦ Classical.choose_spec (hex_cfirst t ht)
  -- Helper: if `parent c = some a` with `a ∈ A'` and `c ∉ A'`, then `anc c = a` and `cfirst c = c`.
  have hchild_anc_cfirst : ∀ {a c : ι} (ha : a ∈ A') (hc : c ∉ A'),
      U.forest.parent c = some a →
      anc c (hnot_A'_nonroot hc) = a ∧ cfirst c (hnot_A'_nonroot hc) = c := by
    intro a c ha hc hpc
    have hanc_eq : anc c (hnot_A'_nonroot hc) = a := by
      have h1 := (hanc_spec c (hnot_A'_nonroot hc)).2.2.2 a ha (.step hpc (.refl a))
        (fun h ↦ hc (h ▸ ha))
      have h2 : U.forest.IsAnc (anc c (hnot_A'_nonroot hc)) a := by
        rcases RootedForest.isAnc_iff_eq_or_parent.mp
            (hanc_spec c (hnot_A'_nonroot hc)).2.1 with h | ⟨p, hp, h'⟩
        · exact ((hanc_spec c (hnot_A'_nonroot hc)).2.2.1 h).elim
        · rw [hpc] at hp; exact Option.some.inj hp ▸ h'
      exact h2.antisymm h1
    have hcf := hcfirst_spec c (hnot_A'_nonroot hc)
    exact ⟨hanc_eq, RootedForest.child_anc_unique (hanc_eq ▸ hcf.1) hcf.2 hpc (.refl c)⟩
  -- Step 5: Bound Type-1 sets W₁(a) for each a ∈ A' by p(k)!
  let Type1 (a : ι) : Set ι :=
    {t : ι | ∃ ht : t ∉ A', anc t (hnot_A'_nonroot ht) = a ∧
      ∀ b ∈ A', ¬ U.forest.IsAnc (cfirst t (hnot_A'_nonroot ht)) b}
  let W1 (a : ι) : Set V := ⋃ (t : ι) (_ : t ∈ Type1 a), U.bag t
  have hW1_le : ∀ a ∈ A', (W1 a).ncard ≤ p k := by
    intro a haA'
    have hW1_unaff : ∀ v ∈ W1 a, ¬ IsAffected F v := by
      intro v hv hvaff
      simp only [W1, Set.mem_iUnion, exists_prop] at hv
      rcases hv with ⟨t, ⟨ht, _, _⟩, hvt⟩
      exact ht (hA_sub_A' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvt, hvaff⟩))
    have hW1_tp : IsTriviallyPerfect (G.induce (W1 a)) := by
      let emb : G.induce (W1 a) ↪g H :=
        { toFun := Subtype.val
          inj' := Subtype.val_injective
          map_rel_iff' := fun {x y} ↦ adj_editGraph_of_not_affected (hW1_unaff x.1 x.2) }
      exact hF.2.2.of_embedding emb
    have hW1_mod : G.IsModule (W1 a) := by
      intro x hx u v hu hv
      have hu_mem : u ∈ W1 a := hu
      have hv_mem : v ∈ W1 a := hv
      rw [G.adj_comm, ← adj_editGraph_of_not_affected (hW1_unaff u hu_mem),
        G.adj_comm, ← adj_editGraph_of_not_affected (hW1_unaff v hv_mem)]
      simp only [W1, Set.mem_iUnion, exists_prop] at hu hv
      rcases hu with ⟨tu, htu, hut⟩; rcases hv with ⟨tv, htv, hvt⟩
      obtain ⟨sx, hsx⟩ := U.bag_cover x
      have hsx_not : sx ∉ Type1 a := fun h ↦
        hx (Set.mem_iUnion.mpr ⟨sx, Set.mem_iUnion.mpr ⟨h, hsx⟩⟩)
      have hcmp_iff : ∀ t ∈ Type1 a,
          (U.forest.IsAnc sx t ∨ U.forest.IsAnc t sx) ↔ U.forest.IsAnc sx a := by
        intro t ⟨ht, hanc_eq, hno_desc⟩
        have hcf := hcfirst_spec t (hnot_A'_nonroot ht)
        have ha_anc_t : U.forest.IsAnc a t := hanc_eq ▸ (hanc_spec t (hnot_A'_nonroot ht)).2.1
        have hcf_parent : U.forest.parent (cfirst t (hnot_A'_nonroot ht)) = some a :=
          hanc_eq ▸ hcf.1
        have hsx_not_desc : ¬ U.forest.IsAnc (cfirst t (hnot_A'_nonroot ht)) sx := by
          intro h2
          apply hsx_not
          have hsx_notA' : sx ∉ A' := fun h ↦ hno_desc sx h h2
          have hanc_sx : anc sx (hnot_A'_nonroot hsx_notA') = a := by
            have h1 := (hanc_spec sx (hnot_A'_nonroot hsx_notA')).2.2.2 a haA'
              (RootedForest.IsAnc.trans (.step hcf_parent (.refl a)) h2)
              (fun h ↦ hsx_notA' (h ▸ haA'))
            have h2' : U.forest.IsAnc (anc sx (hnot_A'_nonroot hsx_notA')) a := by
              rcases RootedForest.IsAnc.total_of_common_desc
                  (hanc_spec sx (hnot_A'_nonroot hsx_notA')).2.1 h2 with h3 | h3
              · rcases RootedForest.isAnc_iff_eq_or_parent.mp h3 with h3eq | ⟨p, hp, h'⟩
                · exact (hno_desc _ (hanc_spec sx (hnot_A'_nonroot hsx_notA')).1
                    (h3eq ▸ .refl _)).elim
                · rw [hcf_parent] at hp; exact Option.some.inj hp ▸ h'
              · exact (hno_desc _ (hanc_spec sx (hnot_A'_nonroot hsx_notA')).1 h3).elim
            exact h2'.antisymm h1
          refine ⟨hsx_notA', hanc_sx, fun b hb hcb ↦ ?_⟩
          have hcf2 := hcfirst_spec sx (hnot_A'_nonroot hsx_notA')
          have hcf_eq : cfirst sx (hnot_A'_nonroot hsx_notA') =
              cfirst t (hnot_A'_nonroot ht) :=
            RootedForest.child_anc_unique (hanc_sx ▸ hcf2.1) hcf2.2 hcf_parent h2
          exact hno_desc b hb (hcf_eq ▸ hcb)
        constructor
        · rintro (hsxt | htsx)
          · rcases RootedForest.IsAnc.total_of_common_desc hsxt hcf.2 with h1 | h2
            · rcases RootedForest.isAnc_iff_eq_or_parent.mp h1 with h1eq | ⟨p, hp, h'⟩
              · exact (hsx_not_desc (h1eq ▸ .refl _)).elim
              · rw [hcf_parent] at hp; exact Option.some.inj hp ▸ h'
            · exact (hsx_not_desc h2).elim
          · exact (hsx_not_desc (hcf.2.trans htsx)).elim
        · intro hsxa; exact Or.inl (hsxa.trans ha_anc_t)
      have hne_u : u ≠ x := fun h ↦ hx (h ▸ hu_mem)
      have hne_v : v ≠ x := fun h ↦ hx (h ▸ hv_mem)
      rw [U.adj_iff hut hsx, U.adj_iff hvt hsx]
      simp only [hne_u, hne_v, ne_eq, not_false_eq_true, true_and,
        or_comm (a := U.forest.IsAnc _ sx)]
      rw [hcmp_iff tu htu, hcmp_iff tv htv]
    exact hp (W1 a) hW1_mod hW1_tp
  -- Step 6: Bound Type-2 components D(b) for each non-root b ∈ A' by (k + 1) + p(k) + c(k)!
  let Type2 (b : ι) (hb : U.forest.parent b ≠ none) : Set ι :=
    {t : ι | ∃ ht : t ∉ A',
      anc t (hnot_A'_nonroot ht) = anc b hb ∧
      cfirst t (hnot_A'_nonroot ht) = cfirst b hb}
  let W2 (b : ι) (hb : U.forest.parent b ≠ none) : Set V :=
    ⋃ (t : ι) (_ : t ∈ Type2 b hb), U.bag t
  have hW2_le : ∀ (b : ι) (hbA' : b ∈ A') (hb : U.forest.parent b ≠ none),
      (W2 b hb).ncard ≤ (k + 1) + p k + c k := by
    intro b hbA' hb
    set a₁ := anc b hb
    set t₁ := cfirst b hb
    have ha₁_spec : a₁ ∈ A' ∧ U.forest.IsAnc a₁ b ∧ a₁ ≠ b ∧
        ∀ a' ∈ A', U.forest.IsAnc a' b → a' ≠ b → U.forest.IsAnc a' a₁ := hanc_spec b hb
    have ht₁_spec : U.forest.parent t₁ = some a₁ ∧ U.forest.IsAnc t₁ b := hcfirst_spec b hb
    by_cases ht₁b : t₁ = b
    · have hemp : W2 b hb = ∅ := by
        ext v; simp only [W2, Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false]
        rintro ⟨t, ⟨ht, hanc_eq, hcf⟩, _⟩
        have hbt : U.forest.IsAnc b t := by
          rw [← ht₁b]; change U.forest.IsAnc (cfirst b hb) t
          rw [← hcf]; exact (hcfirst_spec t (hnot_A'_nonroot ht)).2
        have hbt_ne : b ≠ t := fun h ↦ ht (h ▸ hbA')
        have hba₁ := (hanc_spec t (hnot_A'_nonroot ht)).2.2.2 b hbA' hbt hbt_ne
        rw [hanc_eq] at hba₁
        exact ha₁_spec.2.2.1 (ha₁_spec.2.1.antisymm hba₁)
      rw [hemp, Set.ncard_empty]; omega
    · have hdt₁_lt : U.forest.depth t₁ < U.forest.depth b :=
        RootedForest.depth_lt_of_isAnc_ne ht₁_spec.2 ht₁b
      let l : ℕ := U.forest.depth b - U.forest.depth t₁
      have hl : 1 ≤ l := by omega
      -- Key helper 1: no node descending from `t₁` without descending from `b` lies in `A'`.
      have hnot_A'_of_desc_t1 : ∀ {z : ι}, U.forest.IsAnc t₁ z → ¬ U.forest.IsAnc b z →
          z ∉ A' := by
        intro z ht₁z hnot_bz hzA'
        let common : Finset ι := Finset.univ.filter fun w ↦ U.forest.IsAnc w z ∧ U.forest.IsAnc w b
        have ht₁_in : t₁ ∈ common := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₁z, ht₁_spec.2⟩
        obtain ⟨w, hw, hwmax⟩ := Finset.exists_max_image common U.forest.depth ⟨t₁, ht₁_in⟩
        have ⟨hwz, hwb⟩ := (Finset.mem_filter.mp hw).2
        have hwb_ne : w ≠ b := fun h ↦ hnot_bz (h ▸ hwz)
        have hdt₁w : U.forest.depth t₁ ≤ U.forest.depth w := hwmax t₁ ht₁_in
        have hda₁t₁ : U.forest.depth t₁ = U.forest.depth a₁ + 1 :=
          U.forest.depth_parent t₁ a₁ ht₁_spec.1
        by_cases hwz_eq : w = z
        · have hza₁ := ha₁_spec.2.2.2 z hzA' (hwz_eq ▸ hwb) (hwz_eq ▸ hwb_ne)
          have := hza₁.depth_le; have := ht₁z.depth_le; omega
        · obtain ⟨c₁, hpc₁, hc₁z⟩ := U.forest.exists_child_anc hwz hwz_eq
          obtain ⟨c₂, hpc₂, hc₂b⟩ := U.forest.exists_child_anc hwb hwb_ne
          have hne_c : c₁ ≠ c₂ := fun heq ↦ by
            subst heq
            have := hwmax c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁z, hc₂b⟩)
            have := U.forest.depth_parent c₁ w hpc₁; omega
          obtain ⟨az, hazA, hzaz⟩ := hA'_hasA z hzA'
          obtain ⟨ab, habA, hbab⟩ := hA'_hasA b hbA'
          have hwA' : w ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inr ⟨c₁, c₂, hne_c, hpc₁, hpc₂,
              ⟨az, hazA, hc₁z.trans hzaz⟩, ⟨ab, habA, hc₂b.trans hbab⟩⟩)⟩
          have hwa₁ := ha₁_spec.2.2.2 w hwA' hwb hwb_ne
          have := hwa₁.depth_le; omega
      -- Key helper 2: every node descending from `t₁` without descending from `b` lies in `Type2`.
      have hType2_of_desc_t1 : ∀ {z : ι}, U.forest.IsAnc t₁ z → ¬ U.forest.IsAnc b z →
          z ∈ Type2 b hb := by
        intro z ht₁z hnot_bz
        have hz_notA' : z ∉ A' := hnot_A'_of_desc_t1 ht₁z hnot_bz
        have ht₁_notA' : t₁ ∉ A' :=
          hnot_A'_of_desc_t1 (.refl t₁) (fun h ↦ ht₁b (ht₁_spec.2.antisymm h))
        have hz_anc : anc z (hnot_A'_nonroot hz_notA') = a₁ := by
          have ha₁z : U.forest.IsAnc a₁ z :=
            RootedForest.IsAnc.trans (.step ht₁_spec.1 (.refl a₁)) ht₁z
          have h1 := (hanc_spec z (hnot_A'_nonroot hz_notA')).2.2.2 a₁ ha₁_spec.1 ha₁z
            (fun h ↦ hz_notA' (h ▸ ha₁_spec.1))
          have h2 : U.forest.IsAnc (anc z (hnot_A'_nonroot hz_notA')) a₁ := by
            rcases RootedForest.IsAnc.total_of_common_desc
                (hanc_spec z (hnot_A'_nonroot hz_notA')).2.1 ht₁z with h3 | h3
            · rcases RootedForest.isAnc_iff_eq_or_parent.mp h3 with h3eq | ⟨p, hp, h'⟩
              · exact (ht₁_notA' (h3eq ▸ (hanc_spec z (hnot_A'_nonroot hz_notA')).1)).elim
              · rw [ht₁_spec.1] at hp; exact Option.some.inj hp ▸ h'
            · exact (hnot_A'_of_desc_t1 h3
                (fun h ↦ hnot_bz (h.trans (hanc_spec z (hnot_A'_nonroot hz_notA')).2.1))
                (hanc_spec z (hnot_A'_nonroot hz_notA')).1).elim
          exact h2.antisymm h1
        have hz_cf : cfirst z (hnot_A'_nonroot hz_notA') = t₁ := by
          have hcf := hcfirst_spec z (hnot_A'_nonroot hz_notA')
          exact RootedForest.child_anc_unique (hz_anc ▸ hcf.1) hcf.2 ht₁_spec.1 ht₁z
        exact ⟨hz_notA', hz_anc, hz_cf⟩
      -- Path nodes `path i` (`i : Fin l`) of depth `depth t₁ + i.val`.
      have hpath_ex : ∀ i : Fin l, ∃ t : ι, U.forest.IsAnc t₁ t ∧ U.forest.IsAnc t b ∧
          U.forest.depth t = U.forest.depth t₁ + i.val := fun i ↦
        U.forest.exists_anc_of_depth ht₁_spec.2 (U.forest.depth t₁ + i.val) (by omega) (by omega)
      let path (i : Fin l) : ι := Classical.choose (hpath_ex i)
      have hpath_spec : ∀ i : Fin l, U.forest.IsAnc t₁ (path i) ∧ U.forest.IsAnc (path i) b ∧
          U.forest.depth (path i) = U.forest.depth t₁ + i.val :=
        fun i ↦ Classical.choose_spec (hpath_ex i)
      have hpath_zero : path ⟨0, hl⟩ = t₁ := by
        have h1 := (hpath_spec ⟨0, hl⟩).1
        have h2 := (hpath_spec ⟨0, hl⟩).2.2
        simp only [add_zero] at h2
        by_contra hne
        have := RootedForest.depth_lt_of_isAnc_ne h1 (Ne.symm hne); omega
      have hpath_mono : ∀ {i j : Fin l}, i ≤ j → U.forest.IsAnc (path i) (path j) := by
        intro i j hij
        exact RootedForest.isAnc_of_depth_le (hpath_spec i).2.1 (hpath_spec j).2.1
          (by rw [(hpath_spec i).2.2, (hpath_spec j).2.2]; exact Nat.add_le_add_left hij _)
      have hpath_inj : Function.Injective path := by
        intro i j heq
        have hd := congrArg U.forest.depth heq
        rw [(hpath_spec i).2.2, (hpath_spec j).2.2] at hd
        exact Fin.ext (by omega)
      have hpath_in_Type2 : ∀ i : Fin l, path i ∈ Type2 b hb := fun i ↦
        hType2_of_desc_t1 (hpath_spec i).1 fun h ↦ by
          have := h.depth_le; rw [(hpath_spec i).2.2] at this; omega
      have hpath_notA' : ∀ i : Fin l, path i ∉ A' := fun i ↦ (hpath_in_Type2 i).1
      -- Helper: any node strictly between `t₁` and `b` equals `path j` for some `j : Fin l`.
      have hpath_of_between : ∀ {z : ι}, U.forest.IsAnc t₁ z → U.forest.IsAnc z b → z ≠ b →
          ∃ j : Fin l, path j = z := by
        intro z ht₁z hzb hne
        have hlt_b : U.forest.depth z < U.forest.depth b :=
          RootedForest.depth_lt_of_isAnc_ne hzb hne
        have hge_t₁ : U.forest.depth t₁ ≤ U.forest.depth z := ht₁z.depth_le
        let j : Fin l := ⟨U.forest.depth z - U.forest.depth t₁, by omega⟩
        refine ⟨j, ?_⟩
        have h1 := RootedForest.isAnc_of_depth_le (hpath_spec j).2.1 hzb
          (by rw [(hpath_spec j).2.2]; simp only [j]; omega)
        have h2 := RootedForest.isAnc_of_depth_le hzb (hpath_spec j).2.1
          (by rw [(hpath_spec j).2.2]; simp only [j]; omega)
        exact h1.antisymm h2
      -- Teeth `Rset i` and `Rbag i`.
      let Rset (i : Fin l) : Set ι :=
        {s : ι | s ∈ Type2 b hb ∧ U.forest.IsAnc (path i) s ∧ s ≠ path i ∧
          ∀ j : Fin l, i < j → ¬ U.forest.IsAnc (path j) s}
      have hType2_part : ∀ s ∈ Type2 b hb,
          (∃ i : Fin l, s = path i) ∨ (∃ i : Fin l, s ∈ Rset i) := by
        intro s hs
        let onPath : Finset (Fin l) := Finset.univ.filter fun i ↦ U.forest.IsAnc (path i) s
        have hne_p : onPath.Nonempty := ⟨⟨0, hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hpath_zero]; change U.forest.IsAnc (cfirst b hb) s
          rw [← hs.2.2]; exact (hcfirst_spec s (hnot_A'_nonroot hs.1)).2⟩⟩
        obtain ⟨i, hi, himax⟩ := Finset.exists_max_image onPath Fin.val hne_p
        have his : U.forest.IsAnc (path i) s := (Finset.mem_filter.mp hi).2
        by_cases heq : s = path i
        · exact Or.inl ⟨i, heq⟩
        · right
          refine ⟨i, hs, his, heq, fun j hlt hjs ↦ ?_⟩
          exact not_le_of_gt hlt (himax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩))
      -- Key helper 3: no node `s ∈ Rset i` is an ancestor of `b` (or descendant of `b`).
      have hRset_not_anc_b : ∀ {i : Fin l} {s : ι}, s ∈ Rset i → ¬ U.forest.IsAnc s b := by
        intro i s hs hsb
        have hne_b : s ≠ b := fun h ↦ hs.1.1 (h ▸ hbA')
        obtain ⟨j, hj_eq⟩ := hpath_of_between ((hpath_spec i).1.trans hs.2.1) hsb hne_b
        have hgt : U.forest.depth (path i) < U.forest.depth s :=
          RootedForest.depth_lt_of_isAnc_ne hs.2.1 (Ne.symm hs.2.2.1)
        have hlt_ij : i < j := by
          rw [Fin.lt_def]
          have hd := (hpath_spec j).2.2; rw [hj_eq] at hd
          have hdi := (hpath_spec i).2.2; omega
        exact hs.2.2.2 j hlt_ij (by rw [hj_eq]; exact .refl s)
      have hType2_not_desc_b : ∀ {s : ι}, s ∈ Type2 b hb → ¬ U.forest.IsAnc b s := by
        intro s ⟨hs, hsanc, _⟩ hbs
        have hbne : b ≠ s := fun h ↦ hs (h ▸ hbA')
        have hba₁ := (hanc_spec s (hnot_A'_nonroot hs)).2.2.2 b hbA' hbs hbne
        rw [hsanc] at hba₁
        exact ha₁_spec.2.2.1 (ha₁_spec.2.1.antisymm hba₁)
      let Rbag (i : Fin l) : Set V := ⋃ (s : ι) (_ : s ∈ Rset i), U.bag s
      have hW2_unaff : ∀ v ∈ W2 b hb, ¬ IsAffected F v := by
        intro v hv hvaff
        simp only [W2, Set.mem_iUnion, exists_prop] at hv
        rcases hv with ⟨t, ⟨ht, _, _⟩, hvt⟩
        exact ht (hA_sub_A' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvt, hvaff⟩))
      have hRset_nonempty : ∀ i : Fin l, (Rset i).Nonempty := by
        intro i
        have hne_b : path i ≠ b := fun h ↦ hpath_notA' i (h ▸ hbA')
        obtain ⟨c₁, hpc₁, hc₁b⟩ := U.forest.exists_child_anc (hpath_spec i).2.1 hne_b
        obtain ⟨c₂, hne_c, hpc₂⟩ := U.exists_two_children hpc₁
        have hc₂_notb : ¬ U.forest.IsAnc c₂ b := fun h ↦
          hne_c (RootedForest.child_anc_unique hpc₂ h hpc₁ hc₁b)
        have hc₂_not_bc : ¬ U.forest.IsAnc b c₂ := fun h ↦ by
          rcases RootedForest.isAnc_iff_eq_or_parent.mp h with rfl | ⟨p, hp, h'⟩
          · exact hc₂_notb (.refl _)
          · rw [hpc₂] at hp
            have hbi : U.forest.IsAnc b (path i) := Option.some.inj hp ▸ h'
            exact hne_b ((hpath_spec i).2.1.antisymm hbi)
        have hc₂T : c₂ ∈ Type2 b hb :=
          hType2_of_desc_t1 ((hpath_spec i).1.trans (.step hpc₂ (.refl _))) hc₂_not_bc
        refine ⟨c₂, hc₂T, .step hpc₂ (.refl _),
          fun h ↦ by have := U.forest.depth_parent c₂ (path i) hpc₂; rw [h] at this; omega,
          fun j hlt hjc₂ ↦ ?_⟩
        rcases RootedForest.isAnc_iff_eq_or_parent.mp hjc₂ with heq | ⟨p, hp, h'⟩
        · exact hc₂_notb (heq ▸ (hpath_spec j).2.1)
        · rw [hpc₂] at hp
          have hji : U.forest.IsAnc (path j) (path i) := Option.some.inj hp ▸ h'
          have hd := hji.depth_le
          rw [(hpath_spec j).2.2, (hpath_spec i).2.2] at hd; omega
      have hRbag_nonempty : ∀ i : Fin l, (Rbag i).Nonempty := fun i ↦ by
        obtain ⟨s, hs⟩ := hRset_nonempty i
        obtain ⟨v, hv⟩ := U.bag_nonempty s
        exact ⟨v, Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hv⟩⟩⟩
      -- Key helper 4: `Rset i` is closed downward AND convex above `path i`.
      have hRset_down : ∀ {i : Fin l} {s s' : ι}, s ∈ Rset i → U.forest.IsAnc s s' →
          s' ∈ Rset i := by
        intro i s s' hs hss'
        have hnot_bs' : ¬ U.forest.IsAnc b s' := fun h ↦ by
          rcases RootedForest.IsAnc.total_of_common_desc h hss' with h1 | h1
          · exact hType2_not_desc_b hs.1 h1
          · exact hRset_not_anc_b hs h1
        have hs'T : s' ∈ Type2 b hb :=
          hType2_of_desc_t1 ((hpath_spec i).1.trans (hs.2.1.trans hss')) hnot_bs'
        refine ⟨hs'T, hs.2.1.trans hss', fun h ↦ hs.2.2.1 ((h ▸ hss').antisymm hs.2.1),
          fun j hlt hjs' ↦ ?_⟩
        rcases RootedForest.IsAnc.total_of_common_desc hjs' hss' with h1 | h1
        · exact hs.2.2.2 j hlt h1
        · exact hRset_not_anc_b hs (h1.trans (hpath_spec j).2.1)
      have hRset_between : ∀ {i : Fin l} {s z : ι}, s ∈ Rset i → U.forest.IsAnc (path i) z →
          z ≠ path i → U.forest.IsAnc z s → z ∈ Rset i := by
        intro i s z hs hpiz hzne hzs
        have hnot_bz : ¬ U.forest.IsAnc b z := fun h ↦ hType2_not_desc_b hs.1 (h.trans hzs)
        exact ⟨hType2_of_desc_t1 ((hpath_spec i).1.trans hpiz) hnot_bz, hpiz, hzne,
          fun j hlt hjz ↦ hs.2.2.2 j hlt (hjz.trans hzs)⟩
      -- Each `Rbag i` is a TP module of `G`.
      have hRbag_mod_tp :
          ∀ i : Fin l, G.IsModule (Rbag i) ∧ IsTriviallyPerfect (G.induce (Rbag i)) := by
        intro i
        have hsub : Rbag i ⊆ W2 b hb := by
          rintro v hv; simp only [Rbag, W2, Set.mem_iUnion, exists_prop] at hv ⊢
          rcases hv with ⟨s, hs, hvs⟩; exact ⟨s, hs.1, hvs⟩
        have htp : IsTriviallyPerfect (G.induce (Rbag i)) := by
          let emb : G.induce (Rbag i) ↪g H :=
            { toFun := Subtype.val
              inj' := Subtype.val_injective
              map_rel_iff' := fun {x y} ↦
                adj_editGraph_of_not_affected (hW2_unaff x.1 (hsub x.2)) }
          exact hF.2.2.of_embedding emb
        have hmod : G.IsModule (Rbag i) := by
          intro x hx u v hu hv
          have hu_mem : u ∈ Rbag i := hu
          have hv_mem : v ∈ Rbag i := hv
          rw [G.adj_comm, ← adj_editGraph_of_not_affected (hW2_unaff u (hsub hu_mem)),
            G.adj_comm, ← adj_editGraph_of_not_affected (hW2_unaff v (hsub hv_mem))]
          simp only [Rbag, Set.mem_iUnion, exists_prop] at hu hv
          rcases hu with ⟨su, hsu, hxu⟩; rcases hv with ⟨sv, hsv, hxv⟩
          obtain ⟨sx, hsx⟩ := U.bag_cover x
          have hsx_not : sx ∉ Rset i := fun h ↦
            hx (Set.mem_iUnion.mpr ⟨sx, Set.mem_iUnion.mpr ⟨h, hsx⟩⟩)
          have hcmp : ∀ s ∈ Rset i,
              (U.forest.IsAnc sx s ∨ U.forest.IsAnc s sx) ↔ U.forest.IsAnc sx (path i) := by
            intro s hs
            constructor
            · rintro (hsxs | hssx)
              · rcases RootedForest.IsAnc.total_of_common_desc hsxs hs.2.1 with h1 | h1
                · exact h1
                · by_cases heq : sx = path i
                  · exact heq ▸ .refl _
                  · exact (hsx_not (hRset_between hs h1 heq hsxs)).elim
              · exact (hsx_not (hRset_down hs hssx)).elim
            · intro h; exact Or.inl (h.trans hs.2.1)
          have hne_u : u ≠ x := fun h ↦ hx (h ▸ hu_mem)
          have hne_v : v ≠ x := fun h ↦ hx (h ▸ hv_mem)
          rw [U.adj_iff hxu hsx, U.adj_iff hxv hsx]
          simp only [hne_u, hne_v, ne_eq, not_false_eq_true, true_and,
            or_comm (a := U.forest.IsAnc _ sx)]
          rw [hcmp su hsu, hcmp sv hsv]
        exact ⟨hmod, htp⟩
      -- Peel off `i = 0` (`t₁` and `Rbag 0`): `|bag t₁| ≤ k + 1` and `|Rbag 0| ≤ p(k)`!
      have hbag0_le : (U.bag (path ⟨0, hl⟩)).ncard ≤ k + 1 :=
        hunaff_bag_le (path ⟨0, hl⟩) (U.bag (path ⟨0, hl⟩)) Set.Subset.rfl fun v hv ↦
          hW2_unaff v (Set.mem_iUnion.mpr ⟨path ⟨0, hl⟩,
            Set.mem_iUnion.mpr ⟨hpath_in_Type2 ⟨0, hl⟩, hv⟩⟩)
      have hR0_le : (Rbag ⟨0, hl⟩).ncard ≤ p k :=
        hp _ (hRbag_mod_tp ⟨0, hl⟩).1 (hRbag_mod_tp ⟨0, hl⟩).2
      -- Bound the tail `Ctail ∪ Rtail` by `c k`!
      let Ctail : Set V := ⋃ (i : Fin (l - 1)), U.bag (path ⟨i.val + 1, by omega⟩)
      let Rtail : Set V := ⋃ (i : Fin (l - 1)), Rbag ⟨i.val + 1, by omega⟩
      have hW2_sub : W2 b hb ⊆ (U.bag (path ⟨0, hl⟩) ∪ Rbag ⟨0, hl⟩) ∪ (Ctail ∪ Rtail) := by
        intro v hv
        simp only [W2, Set.mem_iUnion, exists_prop] at hv
        rcases hv with ⟨s, hs, hvs⟩
        rcases hType2_part s hs with ⟨i, rfl⟩ | ⟨i, hsi⟩
        · by_cases hi0 : i.val = 0
          · have heq : i = ⟨0, hl⟩ := Fin.ext hi0
            exact Or.inl (Or.inl (heq ▸ hvs))
          · right; left
            refine Set.mem_iUnion.mpr ⟨⟨i.val - 1, by omega⟩, ?_⟩
            have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin l) = i := Fin.ext (by dsimp; omega)
            rw [heq]; exact hvs
        · by_cases hi0 : i.val = 0
          · have heq : i = ⟨0, hl⟩ := Fin.ext hi0
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨heq ▸ hsi, hvs⟩⟩))
          · right; right
            refine Set.mem_iUnion.mpr ⟨⟨i.val - 1, by omega⟩, ?_⟩
            have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin l) = i := Fin.ext (by dsimp; omega)
            exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨by rw [heq]; exact hsi, hvs⟩⟩
      have htail_le : (Ctail ∪ Rtail).ncard ≤ c k := by
        by_cases hl1 : l = 1
        · have hemp : Ctail ∪ Rtail = ∅ := by
            ext v; simp only [Ctail, Rtail, Set.mem_union, Set.mem_iUnion,
              Set.mem_empty_iff_false, iff_false, not_or]
            refine ⟨?_, ?_⟩
            · rintro ⟨i, _⟩; exact absurd i.isLt (by omega)
            · rintro ⟨i, _⟩; exact absurd i.isLt (by omega)
          rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
        · have hl2 : 1 ≤ l - 1 := by omega
          let idx (i : Fin (l - 1)) : Fin l := ⟨i.val + 1, by omega⟩
          have hidx_inj : Function.Injective idx := fun i j h ↦ Fin.ext (by
            have := congrArg Fin.val h; simp only [idx] at this; omega)
          have hidx_le : ∀ {i j : Fin (l - 1)}, idx i ≤ idx j ↔ i ≤ j := fun {i j} ↦ by
            simp only [idx, Fin.le_def]; omega
          have hidx_pos : ∀ i : Fin (l - 1), (⟨0, hl⟩ : Fin l) < idx i := fun i ↦ by
            simp only [idx, Fin.lt_def]; omega
          have hCtail_unaff : ∀ v ∈ Ctail, ¬ IsAffected F v := fun v hv ↦ by
            simp only [Ctail, Set.mem_iUnion] at hv; rcases hv with ⟨i, hi⟩
            exact hW2_unaff v (Set.mem_iUnion.mpr ⟨path (idx i),
              Set.mem_iUnion.mpr ⟨hpath_in_Type2 (idx i), hi⟩⟩)
          have hRtail_unaff : ∀ v ∈ Rtail, ¬ IsAffected F v := fun v hv ↦ by
            simp only [Rtail, Rbag, Set.mem_iUnion, exists_prop] at hv
            rcases hv with ⟨i, s, hs, hvs⟩
            exact hW2_unaff v (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs.1, hvs⟩⟩)
          have hRset_incomp : ∀ {i j : Fin l}, i ≠ j → ∀ s ∈ Rset i, ∀ t ∈ Rset j,
              ¬ (U.forest.IsAnc s t ∨ U.forest.IsAnc t s) := by
            intro i j hne s hs t ht hcmp
            rcases hcmp with hst | hts
            · have ht' := hRset_down hs hst
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · exact ht'.2.2.2 j hlt ht.2.1
              · exact ht.2.2.2 i hlt ht'.2.1
            · have hs' := hRset_down ht hts
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · exact hs.2.2.2 j hlt hs'.2.1
              · exact hs'.2.2.2 i hlt hs.2.1
          have hbag_crit : ∀ i : Fin (l - 1), IsCriticalClique G (U.bag (path (idx i))) := by
            intro i
            obtain ⟨u, hu⟩ := U.bag_nonempty (path (idx i))
            have hu_unaff : ¬ IsAffected F u := hCtail_unaff u (Set.mem_iUnion.mpr ⟨i, hu⟩)
            rw [isCriticalClique_iff_exists_eq]
            refine ⟨u, ?_⟩
            ext v
            constructor
            · intro hv
              have hv_unaff : ¬ IsAffected F v := hCtail_unaff v (Set.mem_iUnion.mpr ⟨i, hv⟩)
              change TrueTwinEq G u v
              ext w
              simp only [mem_closedNeighborSet]
              rw [← adj_editGraph_of_not_affected hu_unaff,
                ← adj_editGraph_of_not_affected hv_unaff]
              obtain ⟨sw, hsw⟩ := U.bag_cover w
              by_cases hwu : w = u
              · subst hwu
                by_cases huv : w = v
                · subst huv; simp
                · exact iff_of_true (Or.inl rfl)
                    (Or.inr ((U.adj_iff hv hu).mpr ⟨Ne.symm huv, Or.inl (.refl _)⟩))
              · by_cases hwv : w = v
                · subst hwv
                  exact iff_of_true
                    (Or.inr ((U.adj_iff hu hv).mpr ⟨Ne.symm hwu, Or.inl (.refl _)⟩)) (Or.inl rfl)
                · simp only [hwu, hwv, false_or]
                  rw [U.adj_iff hu hsw, U.adj_iff hv hsw]
                  simp [Ne.symm hwu, Ne.symm hwv]
            · intro htwin
              obtain ⟨sv, hsv⟩ := U.bag_cover v
              by_contra hvnot
              have hne_s : sv ≠ path (idx i) := fun h ↦ hvnot (h ▸ hsv)
              have hvu : G.Adj u v := by
                have h1 : v ∈ closedNeighborSet G v := Or.inl rfl
                rw [← htwin] at h1
                exact h1.resolve_left (fun h ↦ hvnot (h ▸ hu))
              have hvuH : H.Adj u v := (adj_editGraph_of_not_affected hu_unaff).mpr hvu
              rcases U.adj_comparable hu hsv hvuH with h1 | h2
              · obtain ⟨si, hsi⟩ := hRset_nonempty (idx i)
                obtain ⟨ri, hri⟩ := U.bag_nonempty si
                have hri_unaff : ¬ IsAffected F ri := hW2_unaff ri
                  (Set.mem_iUnion.mpr ⟨si, Set.mem_iUnion.mpr ⟨hsi.1, hri⟩⟩)
                by_cases hcmp_ri : U.forest.IsAnc sv si ∨ U.forest.IsAnc si sv
                · have hsv_in_R : sv ∈ Rset (idx i) := by
                    rcases hcmp_ri with hsvsi | hsisv
                    · exact hRset_between hsi h1 hne_s hsvsi
                    · exact hRset_down hsi hsisv
                  have hv_unaff : ¬ IsAffected F v := hW2_unaff v
                    (Set.mem_iUnion.mpr ⟨sv, Set.mem_iUnion.mpr ⟨hsv_in_R.1, hsv⟩⟩)
                  obtain ⟨vb, hvb⟩ := U.bag_nonempty b
                  have hvb_ne_u : vb ≠ u := fun h ↦
                    hpath_notA' (idx i) (hbag_unique (h ▸ hvb) hu ▸ hbA')
                  have hvb_ne_v : vb ≠ v := fun h ↦
                    hsv_in_R.1.1 (hbag_unique (h ▸ hvb) hsv ▸ hbA')
                  have hub_G : G.Adj u vb := (adj_editGraph_of_not_affected hu_unaff).mp
                    ((U.adj_iff hu hvb).mpr ⟨hvb_ne_u.symm, Or.inl (hpath_spec (idx i)).2.1⟩)
                  have hvb_in : vb ∈ closedNeighborSet G v := by
                    rw [← htwin]; exact Or.inr hub_G
                  have hvb_G : G.Adj v vb := hvb_in.resolve_left hvb_ne_v
                  have hvb_H : H.Adj v vb := (adj_editGraph_of_not_affected hv_unaff).mpr hvb_G
                  rcases U.adj_comparable hsv hvb hvb_H with hsvb | hbsv
                  · exact hRset_not_anc_b hsv_in_R hsvb
                  · exact hType2_not_desc_b hsv_in_R.1 hbsv
                · have hri_ne_u : ri ≠ u := fun h ↦ hsi.2.2.1 (hbag_unique (h ▸ hri) hu)
                  have hri_ne_v : ri ≠ v := fun h ↦
                    hcmp_ri (Or.inl (hbag_unique (h ▸ hri) hsv ▸ .refl _))
                  have huri_G : G.Adj u ri := (adj_editGraph_of_not_affected hu_unaff).mp
                    ((U.adj_iff hu hri).mpr ⟨hri_ne_u.symm, Or.inl hsi.2.1⟩)
                  have hri_in : ri ∈ closedNeighborSet G v := by
                    rw [← htwin]; exact Or.inr huri_G
                  have hvri_G : G.Adj v ri := hri_in.resolve_left hri_ne_v
                  have hvri_H : H.Adj v ri :=
                    (adj_editGraph_of_not_affected hri_unaff).mpr hvri_G.symm |>.symm
                  exact hcmp_ri (U.adj_comparable hsv hri hvri_H)
              · have hex_j : ∃ j : Fin l, j < idx i ∧ U.forest.IsAnc sv (path j) := by
                  rcases RootedForest.IsAnc.total_of_common_desc h2 (hpath_spec (idx i)).1 with
                      h3 | h3
                  · exact ⟨⟨0, hl⟩, hidx_pos i, hpath_zero.symm ▸ h3⟩
                  · have hsv_neb : sv ≠ b := fun h ↦ by
                      have := (h ▸ h2).depth_le; rw [(hpath_spec (idx i)).2.2] at this; omega
                    obtain ⟨j, hj_eq⟩ := hpath_of_between h3 (h2.trans (hpath_spec (idx i)).2.1)
                      hsv_neb
                    have hlt_i : U.forest.depth sv < U.forest.depth (path (idx i)) :=
                      RootedForest.depth_lt_of_isAnc_ne h2 hne_s
                    have hj_lt : j < idx i := by
                      rw [Fin.lt_def]
                      have hd := (hpath_spec j).2.2; rw [hj_eq] at hd
                      have hdi := (hpath_spec (idx i)).2.2; omega
                    exact ⟨j, hj_lt, by rw [hj_eq]; exact .refl sv⟩
                obtain ⟨j, hj_lt, hsv_j⟩ := hex_j
                obtain ⟨sj, hsj⟩ := hRset_nonempty j
                obtain ⟨rj, hrj⟩ := U.bag_nonempty sj
                have hrj_unaff : ¬ IsAffected F rj := hW2_unaff rj
                  (Set.mem_iUnion.mpr ⟨sj, Set.mem_iUnion.mpr ⟨hsj.1, hrj⟩⟩)
                have hrj_ne_v : rj ≠ v := fun h ↦ by
                  have heq : sj = sv := hbag_unique (h ▸ hrj) hsv
                  exact hsj.2.2.1 (hsj.2.1.antisymm (heq ▸ hsv_j)).symm
                have hrj_ne_u : rj ≠ u := fun h ↦ by
                  have heq : sj = path (idx i) := hbag_unique (h ▸ hrj) hu
                  exact hsj.2.2.2 (idx i) hj_lt (by rw [← heq]; exact .refl sj)
                have hvrj_H : H.Adj v rj := (U.adj_iff hsv hrj).mpr
                  ⟨hrj_ne_v.symm, Or.inl (hsv_j.trans hsj.2.1)⟩
                have hvrj_G : G.Adj v rj :=
                  (adj_editGraph_of_not_affected hrj_unaff).mp hvrj_H.symm |>.symm
                have hrj_in : rj ∈ closedNeighborSet G u := by
                  rw [htwin]; exact Or.inr hvrj_G
                have hurj_G : G.Adj u rj := hrj_in.resolve_left hrj_ne_u
                have hurj_H : H.Adj u rj := (adj_editGraph_of_not_affected hu_unaff).mpr hurj_G
                rcases U.adj_comparable hu hrj hurj_H with h3 | h3
                · exact hsj.2.2.2 (idx i) hj_lt h3
                · exact hRset_not_anc_b hsj (h3.trans (hpath_spec (idx i)).2.1)
          -- Construct `CombDecomp G Ctail Rtail`!
          let Vp_t : Set V := ⋃ (s : ι) (_ : U.forest.IsAnc s t₁), U.bag s
          let Vf_t : Set V := ⋃ (s : ι) (_ : U.forest.IsAnc b s), U.bag s
          have hdisj_CR_t : Disjoint Ctail Rtail := by
            rw [Set.disjoint_left]
            intro v hvC hvR
            simp only [Ctail, Rtail, Rbag, Set.mem_iUnion, exists_prop] at hvC hvR
            rcases hvC with ⟨i, hi⟩; rcases hvR with ⟨j, s, hs, hvs⟩
            have heq : path (idx i) = s := hbag_unique hi hvs
            rcases lt_trichotomy (idx i) (idx j) with hlt | heq' | hgt
            · have h1 : U.forest.IsAnc (path (idx j)) (path (idx i)) := by
                rw [heq]; exact hs.2.1
              have hd := h1.depth_le
              rw [(hpath_spec (idx j)).2.2, (hpath_spec (idx i)).2.2] at hd
              have : (idx i).val < (idx j).val := hlt; omega
            · exact hs.2.2.1 (by rw [← heq, heq'])
            · exact hs.2.2.2 (idx i) hgt (by rw [heq]; exact .refl s)
          have hdisj_Vp_Vf : Disjoint Vp_t Vf_t := by
            rw [Set.disjoint_left]
            intro v h1 h2
            simp only [Vp_t, Vf_t, Set.mem_iUnion, exists_prop] at h1 h2
            rcases h1 with ⟨s₁, hs₁, hv₁⟩; rcases h2 with ⟨s₂, hs₂, hv₂⟩
            have heq : s₁ = s₂ := hbag_unique hv₁ hv₂
            subst heq
            have h1' := hs₁.depth_le; have h2' := hs₂.depth_le; omega
          have hdisj_Vp_CR : Disjoint Vp_t (Ctail ∪ Rtail) := by
            rw [Set.disjoint_left]
            intro v hVp hCR
            simp only [Vp_t, Set.mem_iUnion, exists_prop] at hVp
            rcases hVp with ⟨s₁, hs₁, hv₁⟩
            rcases hCR with hC | hR
            · simp only [Ctail, Set.mem_iUnion] at hC
              rcases hC with ⟨i, hi⟩
              have heq : s₁ = path (idx i) := hbag_unique hv₁ hi
              subst heq
              have := hs₁.depth_le; rw [(hpath_spec (idx i)).2.2] at this
              simp only [idx] at this; omega
            · simp only [Rtail, Rbag, Set.mem_iUnion, exists_prop] at hR
              rcases hR with ⟨i, s₂, hs₂, hv₂⟩
              have heq : s₁ = s₂ := hbag_unique hv₁ hv₂
              subst heq
              have := hs₁.depth_le; have := hs₂.2.1.depth_le
              rw [(hpath_spec (idx i)).2.2] at this; simp only [idx] at this; omega
          have hdisj_Vf_CR : Disjoint Vf_t (Ctail ∪ Rtail) := by
            rw [Set.disjoint_left]
            intro v hVf hCR
            simp only [Vf_t, Set.mem_iUnion, exists_prop] at hVf
            rcases hVf with ⟨s₁, hs₁, hv₁⟩
            rcases hCR with hC | hR
            · simp only [Ctail, Set.mem_iUnion] at hC
              rcases hC with ⟨i, hi⟩
              have heq : s₁ = path (idx i) := hbag_unique hv₁ hi
              subst heq
              have := hs₁.depth_le; rw [(hpath_spec (idx i)).2.2] at this; omega
            · simp only [Rtail, Rbag, Set.mem_iUnion, exists_prop] at hR
              rcases hR with ⟨i, s₂, hs₂, hv₂⟩
              have heq : s₁ = s₂ := hbag_unique hv₁ hv₂
              subst heq
              exact hType2_not_desc_b hs₂.1 hs₁
          -- Helper: any node `sw` with `t₁ < sw ≤ path (idx i)` lies in `Ctail`.
          have hCtail_of_between : ∀ {i : Fin (l - 1)} {sw : ι} {w : V},
              U.forest.IsAnc t₁ sw → sw ≠ t₁ → U.forest.IsAnc sw (path (idx i)) →
              w ∈ U.bag sw → w ∈ Ctail := by
            intro i sw w ht₁sw hne hswi hsw
            have hsw_neb : sw ≠ b := fun h ↦ by
              have := (h ▸ hswi).depth_le; rw [(hpath_spec (idx i)).2.2] at this; omega
            obtain ⟨j, hj_eq⟩ :=
              hpath_of_between ht₁sw (hswi.trans (hpath_spec (idx i)).2.1) hsw_neb
            have hgt0 : U.forest.depth t₁ < U.forest.depth sw :=
              RootedForest.depth_lt_of_isAnc_ne ht₁sw (Ne.symm hne)
            have hj_pos : 0 < j.val := by
              have := (hpath_spec j).2.2; rw [hj_eq] at this; omega
            refine Set.mem_iUnion.mpr ⟨⟨j.val - 1, by omega⟩, ?_⟩
            have hidx_eq : idx ⟨j.val - 1, by omega⟩ = j := Fin.ext (by simp only [idx]; omega)
            rw [show (⟨j.val - 1 + 1, by omega⟩ : Fin l) = j from hidx_eq, hj_eq]
            exact hsw
          let D : CombDecomp G Ctail Rtail := {
            l := l - 1
            hl := hl2
            Cpart := fun i ↦ U.bag (path (idx i))
            Rpart := fun i ↦ Rbag (idx i)
            Vp := Vp_t
            Vf := Vf_t
            disj_CR := hdisj_CR_t
            C_clique := by
              intro x hx y hy hne
              rw [← adj_editGraph_of_not_affected (hCtail_unaff x hx)]
              simp only [Ctail, Set.mem_iUnion] at hx hy
              rcases hx with ⟨i, hi⟩; rcases hy with ⟨j, hj⟩
              refine (U.adj_iff hi hj).mpr ⟨hne, ?_⟩
              rcases le_total i j with hle | hle
              · exact Or.inl (hpath_mono (hidx_le.mpr hle))
              · exact Or.inr (hpath_mono (hidx_le.mpr hle))
            Cpart_crit := hbag_crit
            Cpart_disj := fun i j hne ↦ U.bag_disjoint (fun h ↦ hne (hidx_inj (hpath_inj h)))
            C_eq := rfl
            Rpart_nonempty := fun i ↦ hRbag_nonempty (idx i)
            Rpart_disj := fun i j hne ↦ by
              change Disjoint _ _
              rw [Set.disjoint_left]
              intro v h1 h2
              simp only [Rbag, Set.mem_iUnion, exists_prop] at h1 h2
              rcases h1 with ⟨s₁, hs₁, hv₁⟩; rcases h2 with ⟨s₂, hs₂, hv₂⟩
              have heq : s₁ = s₂ := hbag_unique hv₁ hv₂
              exact hRset_incomp (hidx_inj.ne hne) s₁ hs₁ s₂ hs₂ (Or.inl (heq ▸ .refl s₁))
            Rpart_nonadj := fun hne u hu v hv hadj ↦ by
              have huR : u ∈ Rtail := Set.mem_iUnion.mpr ⟨_, hu⟩
              have hadjH : H.Adj u v :=
                (adj_editGraph_of_not_affected (hRtail_unaff u huR)).mpr hadj
              simp only [Rbag, Set.mem_iUnion, exists_prop] at hu hv
              rcases hu with ⟨su, hsu, hxu⟩; rcases hv with ⟨sv, hsv, hxv⟩
              exact hRset_incomp (hidx_inj.ne hne) su hsu sv hsv (U.adj_comparable hxu hxv hadjH)
            Rpart_tp := fun i ↦ (hRbag_mod_tp (idx i)).2
            Rpart_mod := fun i ↦ (hRbag_mod_tp (idx i)).1
            R_eq := rfl
            adj_C_R := fun i x hx j y hy ↦ by
              have hxC : x ∈ Ctail := Set.mem_iUnion.mpr ⟨i, hx⟩
              rw [← adj_editGraph_of_not_affected (hCtail_unaff x hxC)]
              simp only [Rbag, Set.mem_iUnion, exists_prop] at hy
              rcases hy with ⟨sy, hsy, hysy⟩
              rw [U.adj_iff hx hysy]
              have hne : x ≠ y := fun h ↦ Set.disjoint_left.mp hdisj_CR_t hxC
                (h ▸ Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨sy,
                  Set.mem_iUnion.mpr ⟨hsy, hysy⟩⟩⟩)
              simp only [hne, ne_eq, not_false_eq_true, true_and]
              constructor
              · rintro (h1 | h2)
                · by_contra hgt; push Not at hgt
                  have hlt_idx : idx j < idx i := by
                    simp only [idx, Fin.lt_def] at hgt ⊢; omega
                  exact hsy.2.2.2 (idx i) hlt_idx h1
                · exact (hRset_not_anc_b hsy (h2.trans (hpath_spec (idx i)).2.1)).elim
              · intro hij
                exact Or.inl ((hpath_mono (hidx_le.mpr hij)).trans hsy.2.1)
            disj_Vp_Vf := hdisj_Vp_Vf
            disj_Vp_CR := hdisj_Vp_CR
            disj_Vf_CR := hdisj_Vf_CR
            ext_C := fun x hx ↦ by
              ext w
              simp only [Set.mem_ofPred_eq, Set.mem_union]
              have hC_unaff := hCtail_unaff x hx
              simp only [Ctail, Set.mem_iUnion] at hx
              rcases hx with ⟨i, hi⟩
              obtain ⟨sw, hsw⟩ := U.bag_cover w
              constructor
              · rintro ⟨hwCR, hxw⟩
                have hxwH : H.Adj x w := (adj_editGraph_of_not_affected hC_unaff).mpr hxw
                rcases U.adj_comparable hi hsw hxwH with h1 | h2
                · by_cases hbsw : U.forest.IsAnc b sw
                  · exact Or.inr (Set.mem_iUnion.mpr ⟨sw, Set.mem_iUnion.mpr ⟨hbsw, hsw⟩⟩)
                  · exfalso
                    have hswT : sw ∈ Type2 b hb :=
                      hType2_of_desc_t1 ((hpath_spec (idx i)).1.trans h1) hbsw
                    rcases hType2_part sw hswT with ⟨j, rfl⟩ | ⟨j, hswj⟩
                    · have hle_ij : idx i ≤ j := by
                        have := h1.depth_le
                        rw [(hpath_spec (idx i)).2.2, (hpath_spec j).2.2] at this
                        exact Fin.le_def.mpr (by omega)
                      have hj_pos : 0 < j.val := by
                        have : (idx i).val ≤ j.val := hle_ij; simp only [idx] at this; omega
                      refine hwCR (Or.inl (Set.mem_iUnion.mpr ⟨⟨j.val - 1, by omega⟩, ?_⟩))
                      have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin l) = j :=
                        Fin.ext (by dsimp; omega)
                      rw [heq]; exact hsw
                    · have hle_ij : idx i ≤ j := by
                        by_contra hgt; push Not at hgt
                        exact hswj.2.2.2 (idx i) hgt h1
                      have hj_pos : 0 < j.val := by
                        have : (idx i).val ≤ j.val := hle_ij; simp only [idx] at this; omega
                      refine hwCR (Or.inr (Set.mem_iUnion.mpr ⟨⟨j.val - 1, by omega⟩,
                        Set.mem_iUnion.mpr ⟨sw, Set.mem_iUnion.mpr ⟨?_, hsw⟩⟩⟩))
                      have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin l) = j :=
                        Fin.ext (by dsimp; omega)
                      rw [heq]; exact hswj
                · rcases RootedForest.IsAnc.total_of_common_desc h2 (hpath_spec (idx i)).1 with
                      h3 | h3
                  · exact Or.inl (Set.mem_iUnion.mpr ⟨sw, Set.mem_iUnion.mpr ⟨h3, hsw⟩⟩)
                  · by_cases heq : sw = t₁
                    · exact Or.inl (Set.mem_iUnion.mpr ⟨sw, Set.mem_iUnion.mpr
                        ⟨heq ▸ .refl _, hsw⟩⟩)
                    · exact (hwCR (Or.inl (hCtail_of_between h3 heq h2 hsw))).elim
              · rintro (hVp | hVf)
                · refine ⟨fun h ↦ Set.disjoint_left.mp hdisj_Vp_CR hVp h, ?_⟩
                  have hVp' : w ∈ Vp_t := hVp
                  rw [← adj_editGraph_of_not_affected hC_unaff]
                  simp only [Vp_t, Set.mem_iUnion, exists_prop] at hVp
                  rcases hVp with ⟨s, hs, hws⟩
                  have hne : x ≠ w := fun h ↦ Set.disjoint_left.mp hdisj_Vp_CR hVp'
                    (by subst h; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩))
                  exact (U.adj_iff hi hws).mpr ⟨hne, Or.inr (hs.trans (hpath_spec (idx i)).1)⟩
                · refine ⟨fun h ↦ Set.disjoint_left.mp hdisj_Vf_CR hVf h, ?_⟩
                  have hVf' : w ∈ Vf_t := hVf
                  rw [← adj_editGraph_of_not_affected hC_unaff]
                  simp only [Vf_t, Set.mem_iUnion, exists_prop] at hVf
                  rcases hVf with ⟨s, hs, hws⟩
                  have hne : x ≠ w := fun h ↦ Set.disjoint_left.mp hdisj_Vf_CR hVf'
                    (by subst h; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩))
                  exact (U.adj_iff hi hws).mpr ⟨hne, Or.inl ((hpath_spec (idx i)).2.1.trans hs)⟩
            ext_R := fun y hy ↦ by
              ext w
              simp only [Set.mem_ofPred_eq]
              have hR_unaff := hRtail_unaff y hy
              simp only [Rtail, Rbag, Set.mem_iUnion, exists_prop] at hy
              rcases hy with ⟨i, sy, hsy, hysy⟩
              obtain ⟨sw, hsw⟩ := U.bag_cover w
              constructor
              · rintro ⟨hwCR, hyw⟩
                have hywH : H.Adj y w := (adj_editGraph_of_not_affected hR_unaff).mpr hyw
                rcases U.adj_comparable hysy hsw hywH with h1 | h2
                · exact (hwCR (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
                    ⟨sw, Set.mem_iUnion.mpr ⟨hRset_down hsy h1, hsw⟩⟩⟩))).elim
                · rcases RootedForest.IsAnc.total_of_common_desc h2 hsy.2.1 with h3 | h3
                  · rcases RootedForest.IsAnc.total_of_common_desc h3 (hpath_spec (idx i)).1 with
                        h4 | h4
                    · exact Set.mem_iUnion.mpr ⟨sw, Set.mem_iUnion.mpr ⟨h4, hsw⟩⟩
                    · by_cases heq : sw = t₁
                      · exact Set.mem_iUnion.mpr ⟨sw, Set.mem_iUnion.mpr ⟨heq ▸ .refl _, hsw⟩⟩
                      · exact (hwCR (Or.inl (hCtail_of_between h4 heq h3 hsw))).elim
                  · by_cases heq : sw = path (idx i)
                    · exact (hwCR (Or.inl (Set.mem_iUnion.mpr ⟨i, heq ▸ hsw⟩))).elim
                    · exact (hwCR (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
                        ⟨sw, Set.mem_iUnion.mpr ⟨hRset_between hsy h3 heq h2, hsw⟩⟩⟩))).elim
              · intro hVp
                refine ⟨fun h ↦ Set.disjoint_left.mp hdisj_Vp_CR hVp h, ?_⟩
                have hVp' : w ∈ Vp_t := hVp
                rw [← adj_editGraph_of_not_affected hR_unaff]
                simp only [Vp_t, Set.mem_iUnion, exists_prop] at hVp
                rcases hVp with ⟨s, hs, hws⟩
                have hne : y ≠ w := fun h ↦ Set.disjoint_left.mp hdisj_Vp_CR hVp'
                  (by
                    subst h
                    exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
                      ⟨sy, Set.mem_iUnion.mpr ⟨hsy, hysy⟩⟩⟩))
                exact (U.adj_iff hysy hws).mpr
                  ⟨hne, Or.inr (hs.trans ((hpath_spec (idx i)).1.trans hsy.2.1))⟩ }
          exact hc Ctail Rtail ⟨D⟩
      have h1 := (Set.ncard_le_ncard hW2_sub).trans (Set.ncard_union_le _ _)
      have h2 := Set.ncard_union_le (U.bag (path ⟨0, hl⟩)) (Rbag ⟨0, hl⟩)
      omega
  -- Step 7: Cover `V` by affected vertices, unaffected `A'`-bags, `W1 a`, and `W2 b hb`.
  let VAff : Set V := {v : V | IsAffected F v}
  let VA'_unaff : Set V := ⋃ (a : ι) (_ : a ∈ A'), {v ∈ U.bag a | ¬ IsAffected F v}
  let VType1 : Set V := ⋃ (a : ι) (_ : a ∈ A'), W1 a
  let VType2 : Set V := ⋃ (b : ι) (_ : b ∈ A') (hb : U.forest.parent b ≠ none), W2 b hb
  have hcover : (Set.univ : Set V) ⊆ VAff ∪ VA'_unaff ∪ VType1 ∪ VType2 := by
    intro v _
    by_cases hvaff : IsAffected F v
    · exact Or.inl (Or.inl (Or.inl hvaff))
    · obtain ⟨t, hvt⟩ := U.bag_cover v
      by_cases htA' : t ∈ A'
      · exact Or.inl (Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨htA', hvt, hvaff⟩⟩)))
      · set a := anc t (hnot_A'_nonroot htA')
        set cf := cfirst t (hnot_A'_nonroot htA')
        have haA' : a ∈ A' := (hanc_spec t (hnot_A'_nonroot htA')).1
        have hcf_t : U.forest.parent cf = some a ∧ U.forest.IsAnc cf t :=
          hcfirst_spec t (hnot_A'_nonroot htA')
        by_cases hex_b : ∃ b ∈ A', U.forest.IsAnc cf b
        · let cands : Finset ι := A'.filter fun b ↦ U.forest.IsAnc cf b
          have hne_c : cands.Nonempty := by
            rcases hex_b with ⟨b, hbA', hcfb⟩
            exact ⟨b, Finset.mem_filter.mpr ⟨hbA', hcfb⟩⟩
          obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image cands U.forest.depth hne_c
          have ⟨hbA', hcfb⟩ := Finset.mem_filter.mp hb
          have hb_nonroot : U.forest.parent b ≠ none := fun h ↦ by
            have hd1 := hcfb.depth_le
            have hd2 := U.forest.depth_parent cf a hcf_t.1
            have hd3 := U.forest.depth_root b h
            omega
          have hb_anc : anc b hb_nonroot = a := by
            have hab : U.forest.IsAnc a b :=
              RootedForest.IsAnc.trans (.step hcf_t.1 (.refl a)) hcfb
            have hne_ab : a ≠ b := fun h ↦ by
              have hd1 := hcfb.depth_le
              have hd2 := U.forest.depth_parent cf a hcf_t.1
              rw [h] at hd2; omega
            have h1 := (hanc_spec b hb_nonroot).2.2.2 a haA' hab hne_ab
            have h2 : U.forest.IsAnc (anc b hb_nonroot) a := by
              rcases RootedForest.IsAnc.total_of_common_desc (hanc_spec b hb_nonroot).2.1 hcfb
                with h3 | h3
              · rcases RootedForest.isAnc_iff_eq_or_parent.mp h3 with h3eq | ⟨p, hp, h'⟩
                · have hcf_in : cf ∈ cands :=
                    Finset.mem_filter.mpr ⟨h3eq ▸ (hanc_spec b hb_nonroot).1, .refl cf⟩
                  have hle := hbmin cf hcf_in
                  have hne_cfb : cf ≠ b := h3eq ▸ (hanc_spec b hb_nonroot).2.2.1
                  have := RootedForest.depth_lt_of_isAnc_ne hcfb hne_cfb; omega
                · rw [hcf_t.1] at hp
                  exact Option.some.inj hp ▸ h'
              · have h_in : anc b hb_nonroot ∈ cands :=
                  Finset.mem_filter.mpr ⟨(hanc_spec b hb_nonroot).1, h3⟩
                have hle := hbmin _ h_in
                have := RootedForest.depth_lt_of_isAnc_ne (hanc_spec b hb_nonroot).2.1
                  (hanc_spec b hb_nonroot).2.2.1
                omega
            exact h2.antisymm h1
          have hb_cf : cfirst b hb_nonroot = cf :=
            RootedForest.child_anc_unique (hb_anc ▸ (hcfirst_spec b hb_nonroot).1)
              (hcfirst_spec b hb_nonroot).2 hcf_t.1 hcfb
          exact Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hbA', Set.mem_iUnion.mpr
            ⟨hb_nonroot, Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr
              ⟨⟨htA', hb_anc.symm, hb_cf.symm⟩, hvt⟩⟩⟩⟩⟩)
        · push Not at hex_b
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨haA',
            Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨⟨htA', rfl, hex_b⟩, hvt⟩⟩⟩⟩))
  -- Step 8: Sum the four cardinality bounds!
  have hVAff_le : VAff.ncard ≤ 2 * k := by
    have h1 : VAff.ncard = (Finset.univ.filter fun v : V ↦ ∃ e ∈ F, v ∈ e).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [VAff, isAffected_iff]
    have := card_affected_le F
    have := hF.2.1
    omega
  have hbiUnion_le : ∀ (S : Finset ι) (f : ι → Set V) (B : ℕ),
      (∀ a ∈ S, (f a).ncard ≤ B) → (⋃ (a : ι) (_ : a ∈ S), f a).ncard ≤ S.card * B := by
    intro S f B hB
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      have heq : (⋃ (a : ι) (_ : a ∈ insert x s), f a) = f x ∪ ⋃ (a : ι) (_ : a ∈ s), f a := by
        ext v; simp
      rw [heq, Finset.card_insert_of_notMem hx, Nat.succ_mul]
      have h1 := Set.ncard_union_le (f x) (⋃ (a : ι) (_ : a ∈ s), f a)
      have h2 := hB x (Finset.mem_insert_self x s)
      have h3 := ih (fun a ha ↦ hB a (Finset.mem_insert_of_mem ha))
      omega
  have hVA'_le : VA'_unaff.ncard ≤ A'.card * (k + 1) :=
    hbiUnion_le A' (fun a ↦ {v ∈ U.bag a | ¬ IsAffected F v}) (k + 1)
      fun a _ ↦ hunaff_bag_le a _ (fun _ h ↦ h.1) (fun _ h ↦ h.2)
  have hVType1_le : VType1.ncard ≤ A'.card * p k :=
    hbiUnion_le A' W1 (p k) hW1_le
  have hVType2_le : VType2.ncard ≤ A'.card * ((k + 1) + p k + c k) := by
    let W2' (b : ι) : Set V := if hb : U.forest.parent b ≠ none then W2 b hb else ∅
    have heq : VType2 = ⋃ (b : ι) (_ : b ∈ A'), W2' b := by
      ext v; simp only [VType2, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨b, hbA', hb, hv⟩
        refine ⟨b, hbA', ?_⟩
        change v ∈ (if hb : U.forest.parent b ≠ none then W2 b hb else ∅)
        split_ifs
        exact hv
      · rintro ⟨b, hbA', hv⟩
        change v ∈ (if hb : U.forest.parent b ≠ none then W2 b hb else ∅) at hv
        split_ifs at hv with hb
        · exact ⟨b, hbA', hb, hv⟩
        · exact hv.elim
    rw [heq]
    refine hbiUnion_le A' W2' ((k + 1) + p k + c k) fun b hbA' ↦ ?_
    change (if hb : U.forest.parent b ≠ none then W2 b hb else ∅).ncard ≤ _
    split_ifs with hb
    · exact hW2_le b hbA' hb
    · rw [Set.ncard_empty]; exact Nat.zero_le _
  have htotal : Fintype.card V ≤ VAff.ncard + VA'_unaff.ncard + VType1.ncard + VType2.ncard := by
    calc Fintype.card V = (Set.univ : Set V).ncard := by
            rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ ≤ (VAff ∪ VA'_unaff ∪ VType1 ∪ VType2).ncard := Set.ncard_le_ncard hcover
      _ ≤ (VAff ∪ VA'_unaff ∪ VType1).ncard + VType2.ncard := Set.ncard_union_le _ _
      _ ≤ (VAff ∪ VA'_unaff).ncard + VType1.ncard + VType2.ncard :=
            Nat.add_le_add_right (Set.ncard_union_le _ _) _
      _ ≤ VAff.ncard + VA'_unaff.ncard + VType1.ncard + VType2.ncard :=
            Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _
  have hm1 : A'.card * (k + 1) ≤ (4 * k) * (k + 1) := Nat.mul_le_mul_right _ hA'_card
  have hm2 : A'.card * p k ≤ (4 * k) * p k := Nat.mul_le_mul_right _ hA'_card
  have hm3 : A'.card * ((k + 1) + p k + c k) ≤ (4 * k) * ((k + 1) + p k + c k) :=
    Nat.mul_le_mul_right _ hA'_card
  nlinarith

/-- **Quadratic vertex bound for reduced instances** (combining Theorem 1, Lemma 6, and Lemma 8):
Every YES-instance `(G, k)` of Trivially Perfect Editing (hence also of Deletion or Completion)
reduced under Rules 1–5 has at most `276k² + 58k` vertices. -/
theorem reduced_vertex_bound {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (hR1 : ReducedRule1 G) (hR2 : ReducedRule2 G k)
    (hR3 : ReducedRule3 G k) (hR4 : ReducedRule4 G k) (hR5 : ReducedRule5 G k)
    (hyes : HasKEditing G k) :
    Fintype.card V ≤ 276 * k ^ 2 + 58 * k := by
  have h := thm_strategy hR1 hR2 (fun k ↦ 11 * k + 2) (fun k ↦ 45 * k + 8)
    (fun _ hmod htp ↦ lem_reducedmodule hR2 hR3 hR4 hmod htp)
    (fun _ _ ⟨D⟩ ↦ lem_combs hR2 hR3 hR4 hR5 D) hyes
  nlinarith

end Papers.arxiv_2306_16899

end
