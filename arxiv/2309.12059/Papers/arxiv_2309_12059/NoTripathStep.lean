module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.NoTripathInv
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Non-recursive loop transition steps for Section 8 (`NoTripathDrain.lean`)

Factors out the four non-recursive cases of the `exists_drain_inside` inner loop (`deg = 0`,
`deg = 1`, `deg = 2` escaping `G`, and `deg = 2` charged at `gv = G`), each advancing
`(st, v :: rest, esc)` to a strictly smaller fuel state preserving `LoopInv`.
-/

public section

namespace Papers.arxiv_2309_12059.NoTripathInternal

variable {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}

/-- Fuel measure for the inner stack loop of `exists_drain_inside`. -/
@[expose] def loopFuel {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) (stack : List (Fin S.keyArity → α)) : ℕ :=
  3 * (blockKeys S D \ st.U).card + stack.length

theorem loopFuel_eq_weighted_card {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) (stack : List (Fin S.keyArity → α)) :
    loopFuel st stack = 3 * (blockKeys S D \ st.U).card + stack.length := rfl

/-- Case 1 (`|threats v| = 0`): pop `v` from the stack. -/
theorem step_deg0 {D : Database α S.arity}
    {U_base bg : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    {G : Finset α} {start_x v : Fin S.keyArity → α} {rest : List (Fin S.keyArity → α)}
    {st : EState S q (exploreK0 S) D} {esc : Option (EscData S α)}
    (hli : LoopInv U_base bg b_start G start_x st (v :: rest) esc)
    (hvU : v ∈ st.U)
    (hth0 : (threats S q D st.U (chosenFact st hvU)).card = 0) :
    ∃ (st' : EState S q (exploreK0 S) D) (stack' : List (Fin S.keyArity → α))
      (esc' : Option (EscData S α)),
      Extends st st' ∧ loopFuel st' stack' < loopFuel st (v :: rest) ∧
      LoopInv U_base bg b_start G start_x st' stack' esc' := by
  have hv_nodup := List.nodup_cons.mp hli.nodup
  have hv_dead := not_mem_actKeys_of_threats_empty st hvU (Finset.card_eq_zero.mp hth0)
  have hact' : actKeys st ⊆ bg ∪ rest.toFinset ∪ escNodes esc := by
    intro x hx
    have h1 := hli.act_sub hx
    simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at h1 ⊢
    rcases h1 with (hbgx | rfl | hrx) | hescx
    · exact Or.inl (Or.inl hbgx)
    · exact False.elim (hv_dead hx)
    · exact Or.inl (Or.inr hrx)
    · exact Or.inr hescx
  refine ⟨st, rest, esc, Extends.refl st, by simp [loopFuel],
    ⟨hli.round, hv_nodup.2, fun u hu => hli.nodes_ok u (List.mem_cons_of_mem _ hu),
     fun w hw => hli.tail_charged w (List.mem_of_mem_tail hw), hact',
     fun h => (hli.modeA h).tail,
     fun ed h => ⟨(hli.modeB ed h).1,
       fun u hu => (hli.modeB ed h).2 u (List.mem_cons_of_mem _ hu)⟩⟩⟩

/-- Case 2 (`|threats v| = 1`): visit unique threat `bk` and either push `bk` or enter Mode B. -/
theorem step_deg1 (htwd : TwoWayDet q) {D : Database α S.arity} (hnt : ¬ContainsTripath q D)
    {U_base bg : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    {G : Finset α} {start_x v : Fin S.keyArity → α} {rest : List (Fin S.keyArity → α)}
    {st : EState S q (exploreK0 S) D} {esc : Option (EscData S α)}
    (hli : LoopInv U_base bg b_start G start_x st (v :: rest) esc)
    (hact_card_lt : (actKeys st).card < exploreK0 S)
    (hvU : v ∈ st.U)
    (hth1 : (threats S q D st.U (chosenFact st hvU)).card = 1) :
    ∃ (st' : EState S q (exploreK0 S) D) (stack' : List (Fin S.keyArity → α))
      (esc' : Option (EscData S α)),
      Extends st st' ∧ loopFuel st' stack' < loopFuel st (v :: rest) ∧
      LoopInv U_base bg b_start G start_x st' stack' esc' := by
  classical
  obtain ⟨_, hv_not, _, _⟩ := hli.nodes_ok v List.mem_cons_self
  have hv_nodup := List.nodup_cons.mp hli.nodup
  rcases Finset.card_eq_one.mp hth1 with ⟨bk, hbk_eq⟩
  have hbk_th : bk ∈ threats S q D st.U (chosenFact st hvU) := by rw [hbk_eq]; simp
  rcases Finset.mem_filter.mp hbk_th with ⟨hbk_diff, b, hbB, hmatch⟩
  rcases Finset.mem_sdiff.mp hbk_diff with ⟨hbk_D, hbk_not⟩
  obtain ⟨st1, hext1, hU1, hpar1, hact1⟩ := exists_stepVisit st hbk_D hbk_not
    hact_card_lt (some (v, b)) (fun p b' hp => by
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      exact ⟨hvU, hbB, hmatch⟩)
  have hinv1 := hli.round.stepChild hext1 hU1 hpar1 hvU hv_not
  have hbk1 : bk ∈ st1.U := hU1 ▸ Finset.mem_insert_self _ _
  have hbk_notB : bk ∉ U_base := fun h => hbk_not (hli.round.base_sub h)
  have hv_anc_bk : v ∈ ancPath st1 bk hbk1 := mem_ancPath_parent st1 hbk1 hpar1
  have hstart_bk : start_x ∈ ancPath st1 bk hbk1 :=
    mem_ancPath_trans st1
      (by rw [hext1.ancPath_eq hvU]; exact (hli.nodes_ok v List.mem_cons_self).2.2.2) hv_anc_bk
  have hv_dead : threats S q D st1.U (chosenFact st1 (hext1.U_sub hvU)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro κ hκ
    have hκ0 : κ ∈ threats S q D st.U (chosenFact st hvU) := by
      rw [hext1.chosenFact_eq hvU] at hκ
      exact hext1.threats_sub _ hκ
    rw [hbk_eq, Finset.mem_singleton] at hκ0
    subst hκ0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 hbk1
  have hbk_not_rest : bk ∉ rest := fun h => hbk_not (hli.nodes_ok bk (List.mem_cons_of_mem _ h)).1
  have hlt_sdiff := card_sdiff_lt_of_mem hext1 hbk_D hbk_not hbk1
  by_cases hGbk : G ⊆ keyOfKey bk
  · have hact1_sub : actKeys st1 ⊆ bg ∪ (bk :: rest).toFinset ∪ escNodes esc := by
      intro x hx
      rcases Finset.mem_insert.mp (hact1 hx) with rfl | hx0
      · simp
      · have h1 := hli.act_sub hx0
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at h1 ⊢
        rcases h1 with (hbgx | rfl | hrx) | hescx
        · exact Or.inl (Or.inl hbgx)
        · exact False.elim (not_mem_actKeys_of_threats_empty st1 (hext1.U_sub hvU) hv_dead hx)
        · exact Or.inl (Or.inr (Or.inr hrx))
        · exact Or.inr hescx
    refine ⟨st1, bk :: rest, esc, hext1, by simp only [loopFuel, List.length_cons]; omega,
      ⟨hinv1, List.nodup_cons.mpr ⟨hbk_not_rest, hv_nodup.2⟩, ?_,
       fun w hw => (hli.tail_charged w hw).mono hext1, hact1_sub, ?_, ?_⟩⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨hbk1, hbk_notB, hGbk, hstart_bk⟩
      · obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u (List.mem_cons_of_mem _ hu')
        exact ⟨hext1.U_sub huU, hu_not, hGu, by rwa [hext1.ancPath_eq huU]⟩
    · intro hesc
      have hm := hli.modeA hesc
      cases rest with
      | nil => exact List.isChain_singleton bk
      | cons s1 rest' =>
        rw [List.isChain_cons_cons] at hm ⊢
        exact ⟨hm.1.of_desc hext1 hbk1 hv_anc_bk, hm.2.imp fun _ _ h => h.mono hext1⟩
    · intro ed hesc
      have hm := hli.modeB ed hesc
      refine ⟨hm.1.mono hext1, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ((hm.2 v List.mem_cons_self).child hext1 hbk1 hbk_not
          (parKey_of_parent_some hpar1)).2
      · exact (hm.2 u (List.mem_cons_of_mem _ hu')).mono hext1
  · cases hesc_eq : esc with
    | some ed =>
      exfalso
      exact hGbk (((hli.modeB ed hesc_eq).2 v List.mem_cons_self).child hext1 hbk1 hbk_not
        (parKey_of_parent_some hpar1)).1
    | none =>
      let ed : EscData S α := ⟨bk, none⟩
      have hact1_sub : actKeys st1 ⊆ bg ∪ rest.toFinset ∪ escNodes (some ed) := by
        intro x hx
        rcases Finset.mem_insert.mp (hact1 hx) with rfl | hx0
        · simp [ed]
        · have h1 := hli.act_sub hx0
          simp only [hesc_eq, escNodes_none, Finset.union_empty, Finset.mem_union,
            List.toFinset_cons, Finset.mem_insert] at h1
          rcases h1 with hbgx | rfl | hrx
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbgx)
          · exact False.elim (not_mem_actKeys_of_threats_empty st1 (hext1.U_sub hvU) hv_dead hx)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hrx)
      refine ⟨st1, rest, some ed, hext1, by simp only [loopFuel, List.length_cons]; omega,
        ⟨hinv1, hv_nodup.2, ?_,
         fun w hw => (hli.tail_charged w (List.mem_of_mem_tail hw)).mono hext1, hact1_sub,
         by simp, ?_⟩⟩
      · intro u hu
        obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u (List.mem_cons_of_mem _ hu)
        exact ⟨hext1.U_sub huU, hu_not, hGu, by rwa [hext1.ancPath_eq huU]⟩
      · intro ed' hed'
        simp only [Option.some.injEq] at hed'
        subst hed'
        exact ⟨⟨hbk1, hbk_notB, hGbk, hstart_bk, by simp [ed]⟩,
          modeA_chain_to_trapped htwd hnt st1 hinv1 hbk1 hGbk rest v
            ((hli.modeA hesc_eq).imp fun _ _ h => h.mono hext1) hv_anc_bk⟩

/-- Case 3a (`|threats v| = 2`, at least one threat escapes `G`): either visit both children
(`G ⊆ gv`, trapping the sibling) or escape via `c_g` recording `PendingParent v c_other`. -/
theorem step_deg2_escape (htwd : TwoWayDet q) {D : Database α S.arity} (hnt : ¬ContainsTripath q D)
    {U_base bg : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    {G : Finset α} {start_x v : Fin S.keyArity → α} {rest : List (Fin S.keyArity → α)}
    {m : ℕ} (hGcard : G.card ≤ S.keyArity) (hbg : bg.card ≤ bgBudget S m)
    {st : EState S q (exploreK0 S) D} {esc : Option (EscData S α)}
    (hli : LoopInv U_base bg b_start G start_x st (v :: rest) esc)
    (hact_card_lt : (actKeys st).card < exploreK0 S)
    {κL κR : Fin S.keyArity → α} {d_f f_f : Fact α S.arity}
    (hvU : v ∈ st.U)
    (hL_th : κL ∈ threats S q D st.U (chosenFact st hvU))
    (hR_th : κR ∈ threats S q D st.U (chosenFact st hvU))
    (hLR : κL ≠ κR)
    (hdB : d_f ∈ blockByKey S D κL) (hfB : f_f ∈ blockByKey S D κR)
    (hdv : MatchesPair q d_f (chosenFact st hvU)) (hvf : MatchesPair q (chosenFact st hvU) f_f)
    (hth_eq : threats S q D st.U (chosenFact st hvU) = {κL, κR})
    (hnot_both : ¬(G ⊆ keyOfKey κL ∧ G ⊆ keyOfKey κR)) :
    ∃ (st' : EState S q (exploreK0 S) D) (stack' : List (Fin S.keyArity → α))
      (esc' : Option (EscData S α)),
      Extends st st' ∧ loopFuel st' stack' < loopFuel st (v :: rest) ∧
      LoopInv U_base bg b_start G start_x st' stack' esc' := by
  classical
  obtain ⟨_, hv_not, hGv, hv_desc⟩ := hli.nodes_ok v List.mem_cons_self
  have hv_nodup := List.nodup_cons.mp hli.nodup
  have hL_D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL_th).1).1
  have hL_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL_th).1).2
  have hR_D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR_th).1).1
  have hR_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR_th).1).2
  have hL_notB : κL ∉ U_base := fun h => hL_not (hli.round.base_sub h)
  have hR_notB : κR ∉ U_base := fun h => hR_not (hli.round.base_sub h)
  have hL_not_rest : κL ∉ rest := fun h => hL_not (hli.nodes_ok κL (List.mem_cons_of_mem _ h)).1
  have hR_not_rest : κR ∉ rest := fun h => hR_not (hli.nodes_ok κR (List.mem_cons_of_mem _ h)).1
  let gv := gKey (keyOfKey κL) (keyOfKey v) (keyOfKey κR)
  by_cases hGgv : G ⊆ gv
  · have hchoose : ∃ (c_esc c_trap : Fin S.keyArity → α) (b_esc b_trap : Fact α S.arity),
        c_esc ∈ blockKeys S D ∧ c_esc ∉ st.U ∧ c_esc ∉ U_base ∧
        c_trap ∈ blockKeys S D ∧ c_trap ∉ st.U ∧ c_trap ∉ U_base ∧
        c_trap ∉ rest ∧ c_esc ≠ c_trap ∧
        b_esc ∈ blockByKey S D c_esc ∧ MatchesUnord q (chosenFact st hvU) b_esc ∧
        b_trap ∈ blockByKey S D c_trap ∧ MatchesUnord q (chosenFact st hvU) b_trap ∧
        ¬(G ⊆ keyOfKey c_esc) ∧
        gKey (keyOfKey c_esc) (keyOfKey v) (keyOfKey c_trap) = gv ∧
        threats S q D st.U (chosenFact st hvU) = {c_esc, c_trap} := by
      by_cases hGL : G ⊆ keyOfKey κL
      · exact ⟨κR, κL, f_f, d_f, hR_D, hR_not, hR_notB, hL_D, hL_not, hL_notB,
          hL_not_rest, hLR.symm, hfB, Or.inl hvf, hdB, Or.inr hdv, fun h => hnot_both ⟨hGL, h⟩,
          gKey_comm _ _ _, by rw [hth_eq, Finset.pair_comm]⟩
      · exact ⟨κL, κR, d_f, f_f, hL_D, hL_not, hL_notB, hR_D, hR_not, hR_notB,
          hR_not_rest, hLR, hdB, Or.inr hdv, hfB, Or.inl hvf, hGL, rfl, hth_eq⟩
    obtain ⟨c_esc, c_trap, b_esc, b_trap, hesc_D, hesc_not, hesc_notB, htrap_D, htrap_not,
      htrap_notB, htrap_not_rest, hne_et, hbesc_B, hbesc_m, hbtrap_B, hbtrap_m, hnesc,
      hgv_eq, hth_et⟩ := hchoose
    obtain ⟨st1, hext1, hU1, hpar1, hact1⟩ := exists_stepVisit st hesc_D hesc_not
      hact_card_lt (some (v, b_esc)) (fun p b hp => by
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        exact ⟨hvU, hbesc_B, hbesc_m⟩)
    have hesc1 : c_esc ∈ st1.U := hU1 ▸ Finset.mem_insert_self _ _
    cases hesc_eq : esc with
    | some ed =>
      exfalso
      exact hnesc (((hli.modeB ed hesc_eq).2 v List.mem_cons_self).child hext1 hesc1 hesc_not
        (parKey_of_parent_some hpar1)).1
    | none =>
      have hinv1 := hli.round.stepChild hext1 hU1 hpar1 hvU hv_not
      have htrap_not1 : c_trap ∉ st1.U := by rw [hU1]; simp [hne_et.symm, htrap_not]
      have hcard1 : (actKeys st1).card < exploreK0 S := by
        have hsub0 := hli.act_sub
        simp only [hesc_eq, escNodes_none, Finset.union_empty] at hsub0
        have h1 := Finset.card_le_card (hact1.trans (Finset.insert_subset_insert _ hsub0))
        have h2 := Finset.card_insert_le c_esc (bg ∪ (v :: rest).toFinset)
        have h3 := card_act_lt_of_loopInv hGcard hbg hli
        simp only [hesc_eq, escNodes_none, Finset.union_empty] at h3
        have h4 := bgBudget_add_five_lt S m
        omega
      obtain ⟨st2, hext2, hU2, hpar2, hact2⟩ := exists_stepVisit st1 htrap_D htrap_not1 hcard1
        (some (v, b_trap)) (fun p b hp => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩
          exact ⟨hext1.U_sub hvU, hbtrap_B, by rw [hext1.chosenFact_eq hvU]; exact hbtrap_m⟩)
      have hext02 := hext1.trans hext2
      have hinv2 := hinv1.stepChild hext2 hU2 hpar2 (hext1.U_sub hvU) hv_not
      have hesc2 : c_esc ∈ st2.U := hext2.U_sub hesc1
      have htrap2 : c_trap ∈ st2.U := hU2 ▸ Finset.mem_insert_self _ _
      have hv_dead : threats S q D st2.U (chosenFact st2 (hext02.U_sub hvU)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro κ hκ
        have hκ0 : κ ∈ threats S q D st.U (chosenFact st hvU) := by
          rw [hext02.chosenFact_eq hvU] at hκ
          exact hext02.threats_sub _ hκ
        rw [hth_et, Finset.mem_insert, Finset.mem_singleton] at hκ0
        rcases hκ0 with rfl | rfl
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 hesc2
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 htrap2
      have htrap_res := trapped_of_sibling_escape htwd hnt st2 hinv2 (hext02.U_sub hvU)
        hesc2 htrap2 hesc2 hv_not hesc_notB htrap_notB
        ((hext2.parent_eq c_esc hesc1).trans hpar1) hpar2 hne_et
        (mem_ancPath_self st2 hesc2) (G' := G) (hgv_eq ▸ hGgv) hnesc
      let ed : EscData S α := ⟨c_esc, none⟩
      have hv_anc_esc : v ∈ ancPath st2 c_esc hesc2 :=
        mem_ancPath_parent st2 hesc2 ((hext2.parent_eq c_esc hesc1).trans hpar1)
      have hv_anc_trap : v ∈ ancPath st2 c_trap htrap2 := mem_ancPath_parent st2 htrap2 hpar2
      have hstart_esc : start_x ∈ ancPath st2 c_esc hesc2 :=
        mem_ancPath_trans st2 (by rwa [hext02.ancPath_eq hvU]) hv_anc_esc
      have hstart_trap : start_x ∈ ancPath st2 c_trap htrap2 :=
        mem_ancPath_trans st2 (by rwa [hext02.ancPath_eq hvU]) hv_anc_trap
      have hact2_sub : actKeys st2 ⊆ bg ∪ (c_trap :: rest).toFinset ∪ escNodes (some ed) := by
        intro x hx
        rcases Finset.mem_insert.mp (hact2 hx) with rfl | hx1
        · simp
        · rcases Finset.mem_insert.mp (hact1 hx1) with rfl | hx0
          · simp [ed]
          · have h1 := hli.act_sub hx0
            simp only [hesc_eq, escNodes_none, Finset.union_empty, Finset.mem_union,
              List.toFinset_cons, Finset.mem_insert] at h1
            rcases h1 with hbgx | rfl | hrx
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbgx)
            · exact False.elim (not_mem_actKeys_of_threats_empty st2 (hext02.U_sub hvU) hv_dead hx)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hrx]))
      have hlt_sdiff := card_sdiff_lt_of_mem hext02 hesc_D hesc_not hesc2
      refine ⟨st2, c_trap :: rest, some ed, hext02,
        by simp only [loopFuel, List.length_cons]; omega,
        ⟨hinv2, List.nodup_cons.mpr ⟨htrap_not_rest, hv_nodup.2⟩, ?_,
         fun w hw => (hli.tail_charged w hw).mono hext02, hact2_sub, by simp, ?_⟩⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨htrap2, htrap_notB, htrap_res.2.1, hstart_trap⟩
        · obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u (List.mem_cons_of_mem _ hu')
          exact ⟨hext02.U_sub huU, hu_not, hGu, by rwa [hext02.ancPath_eq huU]⟩
      · intro ed' hed'
        simp only [Option.some.injEq] at hed'
        subst hed'
        refine ⟨⟨hesc2, hesc_notB, hnesc, hstart_esc, by simp [ed]⟩, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact htrap_res.2.2
        · exact modeA_chain_to_trapped htwd hnt st2 hinv2 hesc2 hnesc rest v
            ((hli.modeA hesc_eq).imp fun _ _ h => h.mono hext02) hv_anc_esc u hu'
  · have hchoose : ∃ (c_g c_other : Fin S.keyArity → α) (b_g b_other : Fact α S.arity),
        c_g ∈ blockKeys S D ∧ c_g ∉ st.U ∧ c_g ∉ U_base ∧
        c_other ∈ blockKeys S D ∧ c_other ∉ st.U ∧ c_other ∉ U_base ∧
        c_g ≠ c_other ∧
        b_g ∈ blockByKey S D c_g ∧ MatchesUnord q (chosenFact st hvU) b_g ∧
        b_other ∈ blockByKey S D c_other ∧ MatchesUnord q (chosenFact st hvU) b_other ∧
        ¬(G ⊆ keyOfKey c_g) ∧
        gKey (keyOfKey c_g) (keyOfKey v) (keyOfKey c_other) = keyOfKey c_g ∧
        threats S q D st.U (chosenFact st hvU) = {c_g, c_other} := by
      rcases gKey_eq_of_not_sub G (keyOfKey κL) (keyOfKey v) (keyOfKey κR) hGv hGgv
        with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨κL, κR, d_f, f_f, hL_D, hL_not, hL_notB, hR_D, hR_not, hR_notB,
          hLR, hdB, Or.inr hdv, hfB, Or.inl hvf, h2, h1, hth_eq⟩
      · exact ⟨κR, κL, f_f, d_f, hR_D, hR_not, hR_notB, hL_D, hL_not, hL_notB,
          hLR.symm, hfB, Or.inl hvf, hdB, Or.inr hdv, h2,
          (gKey_comm _ _ _).trans h1, by rw [hth_eq, Finset.pair_comm]⟩
    obtain ⟨c_g, c_other, b_g, b_other, hcg_D, hcg_not, hcg_notB, hco_D, _, hco_notB, hne_go,
      hbg_B, hbg_m, hbo_B, hbo_m, hncg, hgv_eq, hth_go⟩ := hchoose
    obtain ⟨st1, hext1, hU1, hpar1, hact1⟩ := exists_stepVisit st hcg_D hcg_not
      hact_card_lt (some (v, b_g)) (fun p b hp => by
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        exact ⟨hvU, hbg_B, hbg_m⟩)
    have hcg1 : c_g ∈ st1.U := hU1 ▸ Finset.mem_insert_self _ _
    cases hesc_eq : esc with
    | some ed =>
      exfalso
      exact hncg (((hli.modeB ed hesc_eq).2 v List.mem_cons_self).child hext1 hcg1 hcg_not
        (parKey_of_parent_some hpar1)).1
    | none =>
      have hinv1 := hli.round.stepChild hext1 hU1 hpar1 hvU hv_not
      let pp : PendingParent S α := ⟨v, c_other⟩
      let ed : EscData S α := ⟨c_g, some pp⟩
      have hpp_ok : PendingParentOk U_base st1 c_g pp := by
        refine ⟨hext1.U_sub hvU, hv_not, parKey_of_parent_some hpar1, hco_D, hne_go.symm,
          hco_notB, ?_, ⟨b_other, hbo_B, by rw [hext1.chosenFact_eq hvU]; exact hbo_m⟩, hgv_eq⟩
        intro κ hκ
        have hκ0 : κ ∈ threats S q D st.U (chosenFact st hvU) := by
          rw [hext1.chosenFact_eq hvU] at hκ
          exact hext1.threats_sub _ hκ
        rw [hth_go, Finset.mem_insert, Finset.mem_singleton] at hκ0
        rcases hκ0 with rfl | rfl
        · exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 hcg1)
        · exact Finset.mem_singleton_self _
      have hv_anc_cg : v ∈ ancPath st1 c_g hcg1 := mem_ancPath_parent st1 hcg1 hpar1
      have hstart_v1 : start_x ∈ ancPath st1 v (hext1.U_sub hvU) := by rwa [hext1.ancPath_eq hvU]
      have hed_ok : EscOk U_base st1 G start_x ed := by
        refine ⟨hcg1, hcg_notB, hncg, mem_ancPath_trans st1 hstart_v1 hv_anc_cg, ?_⟩
        intro pp' hpp'
        simp only [ed, Option.some.injEq] at hpp'
        subst hpp'
        exact ⟨hpp_ok, hext1.U_sub hvU, hstart_v1⟩
      have hact1_sub : actKeys st1 ⊆ bg ∪ rest.toFinset ∪ escNodes (some ed) := by
        intro x hx
        rcases Finset.mem_insert.mp (hact1 hx) with rfl | hx0
        · simp [ed, pp]
        · have h1 := hli.act_sub hx0
          simp only [hesc_eq, escNodes_none, Finset.union_empty, Finset.mem_union,
            List.toFinset_cons, Finset.mem_insert] at h1
          rcases h1 with hbgx | rfl | hrx
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbgx)
          · exact Finset.mem_union_right _ (by simp [ed, pp])
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hrx)
      have hlt_sdiff := card_sdiff_lt_of_mem hext1 hcg_D hcg_not hcg1
      refine ⟨st1, rest, some ed, hext1, by simp only [loopFuel, List.length_cons]; omega,
        ⟨hinv1, hv_nodup.2, ?_,
         fun w hw => (hli.tail_charged w (List.mem_of_mem_tail hw)).mono hext1, hact1_sub,
         by simp, ?_⟩⟩
      · intro u hu
        obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u (List.mem_cons_of_mem _ hu)
        exact ⟨hext1.U_sub huU, hu_not, hGu, by rwa [hext1.ancPath_eq huU]⟩
      · intro ed' hed'
        simp only [Option.some.injEq] at hed'
        subst hed'
        exact ⟨hed_ok, modeA_chain_to_trapped htwd hnt st1 hinv1 hcg1 hncg rest v
          ((hli.modeA hesc_eq).imp fun _ _ h => h.mono hext1) hv_anc_cg⟩

/-- Case 3b (`|threats v| = 2`, both threats inside `G`, `gv = G`): charge `v` to `G` and push
the charging child onto `v :: rest`. -/
theorem step_deg2_charge {D : Database α S.arity}
    {U_base bg : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    {G : Finset α} {start_x v : Fin S.keyArity → α} {rest : List (Fin S.keyArity → α)}
    {st : EState S q (exploreK0 S) D} {esc : Option (EscData S α)}
    (hli : LoopInv U_base bg b_start G start_x st (v :: rest) esc)
    (hact_card_lt : (actKeys st).card < exploreK0 S)
    {κL κR : Fin S.keyArity → α} {d_f f_f : Fact α S.arity}
    (hvU : v ∈ st.U)
    (hL_th : κL ∈ threats S q D st.U (chosenFact st hvU))
    (hR_th : κR ∈ threats S q D st.U (chosenFact st hvU))
    (hdB : d_f ∈ blockByKey S D κL) (hfB : f_f ∈ blockByKey S D κR)
    (hdv : MatchesPair q d_f (chosenFact st hvU)) (hvf : MatchesPair q (chosenFact st hvU) f_f)
    (hth_eq : threats S q D st.U (chosenFact st hvU) = {κL, κR})
    (hboth_in : G ⊆ keyOfKey κL ∧ G ⊆ keyOfKey κR)
    (hgv_eq_G : gKey (keyOfKey κL) (keyOfKey v) (keyOfKey κR) = G) :
    ∃ (st' : EState S q (exploreK0 S) D) (stack' : List (Fin S.keyArity → α))
      (esc' : Option (EscData S α)),
      Extends st st' ∧ loopFuel st' stack' < loopFuel st (v :: rest) ∧
      LoopInv U_base bg b_start G start_x st' stack' esc' := by
  classical
  obtain ⟨_, hv_not, _, hv_desc⟩ := hli.nodes_ok v List.mem_cons_self
  have hL_D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL_th).1).1
  have hL_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL_th).1).2
  have hR_D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR_th).1).1
  have hR_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR_th).1).2
  have hL_notB : κL ∉ U_base := fun h => hL_not (hli.round.base_sub h)
  have hR_notB : κR ∉ U_base := fun h => hR_not (hli.round.base_sub h)
  have hchoose : ∃ (c_ch c_rem : Fin S.keyArity → α) (b_ch : Fact α S.arity),
      c_ch ∈ blockKeys S D ∧ c_ch ∉ st.U ∧ c_ch ∉ U_base ∧
      G ⊆ keyOfKey c_ch ∧
      b_ch ∈ blockByKey S D c_ch ∧ MatchesUnord q (chosenFact st hvU) b_ch ∧
      (keyOfKey v = G ∨ keyOfKey c_ch = G) ∧
      gKey (keyOfKey c_ch) (keyOfKey v) (keyOfKey c_rem) = G ∧
      threats S q D st.U (chosenFact st hvU) = {c_ch, c_rem} := by
    rcases gKey_mem_triple (keyOfKey κL) (keyOfKey v) (keyOfKey κR) with h | h | h
    · exact ⟨κL, κR, d_f, hL_D, hL_not, hL_notB, hboth_in.1, hdB, Or.inr hdv,
        Or.inr (h.symm.trans hgv_eq_G), hgv_eq_G, hth_eq⟩
    · exact ⟨κL, κR, d_f, hL_D, hL_not, hL_notB, hboth_in.1, hdB, Or.inr hdv,
        Or.inl (h.symm.trans hgv_eq_G), hgv_eq_G, hth_eq⟩
    · exact ⟨κR, κL, f_f, hR_D, hR_not, hR_notB, hboth_in.2, hfB, Or.inl hvf,
        Or.inr (h.symm.trans hgv_eq_G), (gKey_comm _ _ _).trans hgv_eq_G,
        by rw [hth_eq, Finset.pair_comm]⟩
  obtain ⟨c_ch, c_rem, b_ch, hch_D, hch_not, hch_notB, hGch, hbch_B, hbch_m, hv_or_c,
    hgv_cr, hth_cr⟩ := hchoose
  obtain ⟨st1, hext1, hU1, hpar1, hact1⟩ := exists_stepVisit st hch_D hch_not
    hact_card_lt (some (v, b_ch)) (fun p b hp => by
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      exact ⟨hvU, hbch_B, hbch_m⟩)
  have hinv1 := hli.round.stepChild hext1 hU1 hpar1 hvU hv_not
  have hch1 : c_ch ∈ st1.U := hU1 ▸ Finset.mem_insert_self _ _
  have hch_not_stack : c_ch ∉ v :: rest := fun h => hch_not (hli.nodes_ok c_ch h).1
  have hstart_ch : start_x ∈ ancPath st1 c_ch hch1 :=
    mem_ancPath_trans st1 (by rwa [hext1.ancPath_eq hvU]) (mem_ancPath_parent st1 hch1 hpar1)
  have hact1_sub : actKeys st1 ⊆ bg ∪ (c_ch :: v :: rest).toFinset ∪ escNodes esc := by
    intro x hx
    rcases Finset.mem_insert.mp (hact1 hx) with rfl | hx0
    · simp
    · have h1 := hli.act_sub hx0
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at h1 ⊢
      rcases h1 with (hbgx | hrx) | hescx
      · exact Or.inl (Or.inl hbgx)
      · exact Or.inl (Or.inr (Or.inr hrx))
      · exact Or.inr hescx
  have hv_charged : ChargedToG st1 G v := by
    refine ⟨hext1.U_sub hvU, ?_⟩
    rcases hv_or_c with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨c_ch, hch1, parKey_of_parent_some hpar1, h2⟩
  have hlt_sdiff := card_sdiff_lt_of_mem hext1 hch_D hch_not hch1
  refine ⟨st1, c_ch :: v :: rest, esc, hext1, by simp only [loopFuel, List.length_cons]; omega,
    ⟨hinv1, List.nodup_cons.mpr ⟨hch_not_stack, hli.nodup⟩, ?_, ?_, hact1_sub, ?_, ?_⟩⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨hch1, hch_notB, hGch, hstart_ch⟩
    · obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u hu'
      exact ⟨hext1.U_sub huU, hu_not, hGu, by rwa [hext1.ancPath_eq huU]⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hv_charged
    · exact (hli.tail_charged w hw').mono hext1
  · intro hesc
    rw [List.isChain_cons_cons]
    refine ⟨⟨hch1, hext1.U_sub hvU, c_ch, hch1, b_ch, hv_not, hch_notB, hpar1,
      mem_ancPath_self st1 hch1, ?_⟩, (hli.modeA hesc).imp fun _ _ h => h.mono hext1⟩
    intro c₂ hc₂
    have hc₂0 : c₂ ∈ threats S q D st.U (chosenFact st hvU) := by
      rw [hext1.chosenFact_eq hvU] at hc₂
      exact hext1.threats_sub _ hc₂
    rw [hth_cr, Finset.mem_insert, Finset.mem_singleton] at hc₂0
    rcases hc₂0 with rfl | rfl
    · exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hc₂).1).2 hch1)
    · rw [hgv_cr]
  · intro ed hesc
    have hm := hli.modeB ed hesc
    refine ⟨hm.1.mono hext1, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ((hm.2 v List.mem_cons_self).child hext1 hch1 hch_not
        (parKey_of_parent_some hpar1)).2
    · exact (hm.2 u hu').mono hext1

end Papers.arxiv_2309_12059.NoTripathInternal
