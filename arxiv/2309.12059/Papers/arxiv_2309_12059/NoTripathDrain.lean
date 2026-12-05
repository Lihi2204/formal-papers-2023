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
import Papers.arxiv_2309_12059.NoTripathStep
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Pair-unwind step and `exists_drain_inside` for Section 8 (`NoTripath.lean`)

Implements the recursive pair-unwind transition (`step_deg2_unwind`) and the unified Mode A /
Mode B recursive draining theorem `exists_drain_inside`.
-/

public section

namespace Papers.arxiv_2309_12059.NoTripathInternal

variable {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}

/-- Inductive hypothesis for recursive `exists_drain_inside` calls at strictly larger key sets. -/
private abbrev DrainIH (q : Query S) (D : Database α S.arity)
    (U_base : Finset (Fin S.keyArity → α)) (b_start : Fin S.keyArity → α) (m : ℕ) : Prop :=
  ∀ m' < m, ∀ (G' : Finset α), G'.card ≤ S.keyArity → S.keyArity - G'.card = m' →
    ∀ (bg' : Finset (Fin S.keyArity → α)) (st0 : EState S q (exploreK0 S) D)
      (sx : Fin S.keyArity → α),
      bg'.card ≤ bgBudget S m' → RoundInv U_base b_start st0 →
      sx ∈ st0.U → sx ∉ U_base → G' ⊆ keyOfKey sx →
      actKeys st0 ⊆ insert sx bg' →
      ∃ (st' : EState S q (exploreK0 S) D) (res : Option (EscData S α)),
        Extends st0 st' ∧ RoundInv U_base b_start st' ∧
        actKeys st' ⊆ bg' ∪ escNodes res ∧
        (∀ ed, res = some ed → EscOk U_base st' G' sx ed)

/-- Helper for `step_deg2_unwind` when draining `cur_z` inside `cur_gv` returns `none`. -/
private theorem unwind_res_none (htwd : TwoWayDet q) {D : Database α S.arity}
    (hnt : ¬ContainsTripath q D)
    {U_base bg : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    {G : Finset α} {start_x v κL : Fin S.keyArity → α} {rest : List (Fin S.keyArity → α)}
    {m : ℕ} (hGcard : G.card ≤ S.keyArity) (hbg : bg.card ≤ bgBudget S m)
    {st st1 st_c st2 : EState S q (exploreK0 S) D} {esc : Option (EscData S α)}
    {d_f b_z b_R : Fact α S.arity}
    {cur_p cur_z cur_R : Fin S.keyArity → α}
    (hli : LoopInv U_base bg b_start G start_x st (v :: rest) esc)
    (hvU : v ∈ st.U)
    (hext1 : Extends st st1) (hext1c : Extends st1 st_c) (hext_c2 : Extends st_c st2)
    (hL_D : κL ∈ blockKeys S D) (hL_not : κL ∉ st.U) (hL1 : κL ∈ st1.U)
    (hpar1 : st1.parent κL = some (v, d_f))
    (hinv2 : RoundInv U_base b_start st2)
    (hcpU : cur_p ∈ st_c.U) (hcp_notB : cur_p ∉ U_base)
    (hczU : cur_z ∈ st_c.U) (hcz_par : st_c.parent cur_z = some (cur_p, b_z))
    (hcR_D : cur_R ∈ blockKeys S D) (hcR_notB : cur_R ∉ U_base)
    (hbR_B : b_R ∈ blockByKey S D cur_R)
    (hcp_spec : MatchesUnord q (chosenFact st_c hcpU) b_R ∧
      threats S q D st_c.U (chosenFact st_c hcpU) ⊆ {cur_R})
    (hv_anc_p : v ∈ ancPath st_c cur_p hcpU)
    (hL_anc_z : κL ∈ ancPath st_c cur_z hczU)
    (hact2 : actKeys st2 ⊆ bg ∪ rest.toFinset ∪ escNodes esc ∪ {cur_p}) :
    ∃ (st' : EState S q (exploreK0 S) D) (stack' : List (Fin S.keyArity → α))
      (esc' : Option (EscData S α)),
      Extends st_c st' ∧ loopFuel st' stack' < loopFuel st (v :: rest) ∧
      LoopInv U_base bg b_start G start_x st' stack' esc' := by
  classical
  have hv_nodup := List.nodup_cons.mp hli.nodup
  have htail_len : rest.length ≤ 2 * S.kappa :=
    length_le_two_kappa_of_charged st hGcard hv_nodup.2 hli.tail_charged
  have hext0c := hext1.trans hext1c
  have hext02 := hext0c.trans hext_c2
  by_cases hcR2 : cur_R ∈ st2.U
  · have hcp_dead : threats S q D st2.U (chosenFact st2 (hext_c2.U_sub hcpU)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro κ hκ
      have hκc : κ ∈ threats S q D st_c.U (chosenFact st_c hcpU) := by
        rw [hext_c2.chosenFact_eq hcpU] at hκ
        exact hext_c2.threats_sub _ hκ
      have hκR := Finset.mem_singleton.mp (hcp_spec.2 hκc)
      subst hκR
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 hcR2
    have hact2_sub : actKeys st2 ⊆ bg ∪ rest.toFinset ∪ escNodes esc := by
      intro x hx
      have h1 := hact2 hx
      simp only [Finset.mem_union, Finset.mem_singleton] at h1 ⊢
      rcases h1 with hok | rfl
      · exact hok
      · exact False.elim (not_mem_actKeys_of_threats_empty st2 (hext_c2.U_sub hcpU) hcp_dead hx)
    have hlt := card_sdiff_lt_of_mem hext02 hL_D hL_not (hext_c2.U_sub (hext1c.U_sub hL1))
    refine ⟨st2, rest, esc, hext_c2,
      by simp only [loopFuel_eq_weighted_card, List.length_cons]; omega,
      ⟨hinv2, hv_nodup.2, ?_,
       fun w hw => (hli.tail_charged w (List.mem_of_mem_tail hw)).mono hext02,
       hact2_sub, fun h => (hli.modeA h).tail.imp fun _ _ hl => hl.mono hext02,
       fun ed h => ⟨(hli.modeB ed h).1.mono hext02,
         fun u hu => ((hli.modeB ed h).2 u (List.mem_cons_of_mem _ hu)).mono hext02⟩⟩⟩
    intro u hu
    obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u (List.mem_cons_of_mem _ hu)
    exact ⟨hext02.U_sub huU, hu_not, hGu, by rwa [hext02.ancPath_eq huU]⟩
  · have hcard2 : (actKeys st2).card < exploreK0 S := by
      have h1 := Finset.card_le_card hact2
      have h2 := Finset.card_union_le (bg ∪ rest.toFinset ∪ escNodes esc) {cur_p}
      have h3 := Finset.card_union_le (bg ∪ rest.toFinset) (escNodes esc)
      have h4 := Finset.card_union_le bg rest.toFinset
      have h5 := (List.toFinset_card_le rest).trans htail_len
      have h6 := card_escNodes_le_two esc
      have h7 := bgBudget_add_five_lt S m
      simp only [Finset.card_singleton] at h2
      omega
    obtain ⟨st3, hext23, hU3, hpar3, hact3⟩ := exists_stepVisit st2 hcR_D hcR2 hcard2
      (some (cur_p, b_R)) (fun p b hp => by
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        exact ⟨hext_c2.U_sub hcpU, hbR_B, by rw [hext_c2.chosenFact_eq hcpU]; exact hcp_spec.1⟩)
    have hext_c3 := hext_c2.trans hext23
    have hext03 := hext02.trans hext23
    have hinv3 := hinv2.stepChild hext23 hU3 hpar3 (hext_c2.U_sub hcpU) hcp_notB
    have hcR3 : cur_R ∈ st3.U := hU3 ▸ Finset.mem_insert_self _ _
    have hcp_dead : threats S q D st3.U (chosenFact st3 (hext_c3.U_sub hcpU)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro κ hκ
      have hκc : κ ∈ threats S q D st_c.U (chosenFact st_c hcpU) := by
        rw [hext_c3.chosenFact_eq hcpU] at hκ
        exact hext_c3.threats_sub _ hκ
      have hκR := Finset.mem_singleton.mp (hcp_spec.2 hκc)
      subst hκR
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 hcR3
    have hv_anc_cR : v ∈ ancPath st3 cur_R hcR3 :=
      mem_ancPath_trans st3 (by rw [hext_c3.ancPath_eq hcpU]; exact hv_anc_p)
        (mem_ancPath_parent st3 hcR3 hpar3)
    have hstart_cR : start_x ∈ ancPath st3 cur_R hcR3 :=
      mem_ancPath_trans st3
        (by rw [hext03.ancPath_eq hvU]; exact (hli.nodes_ok v List.mem_cons_self).2.2.2) hv_anc_cR
    have hcR_not_rest : cur_R ∉ rest := fun h =>
      hcR2 (hext02.U_sub (hli.nodes_ok cur_R (List.mem_cons_of_mem _ h)).1)
    have hcR_trapped_in_B : ∀ ed, esc = some ed →
        G ⊆ keyOfKey cur_R ∧ IsTrappedThreats st3 G cur_R := by
      intro ed hed
      have hvt := (hli.modeB ed hed).2 v List.mem_cons_self
      by_cases hpv : cur_p = v
      · subst hpv
        exact hvt.desc_of_child hext03 hcR3 (fun h => hcR2 (hext02.U_sub h))
          (parKey_of_parent_some hpar3) hcR3 (mem_ancPath_self st3 hcR3)
      · have hL_anc_p : κL ∈ ancPath st_c cur_p hcpU := by
          have hmem := hL_anc_z
          rw [ancPath_eq_of_some st_c hczU hcz_par, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact h1
          · exfalso
            have hpar_L : st_c.parent κL = some (v, d_f) := (hext1c.parent_eq κL hL1).trans hpar1
            rw [← h2, hpar_L] at hcz_par
            simp only [Option.some.injEq, Prod.mk.injEq] at hcz_par
            exact hpv hcz_par.1.symm
        have hL_anc_cR : κL ∈ ancPath st3 cur_R hcR3 :=
          mem_ancPath_trans st3 (by rwa [hext_c3.ancPath_eq hcpU])
            (mem_ancPath_parent st3 hcR3 hpar3)
        exact hvt.desc_of_child hext03 (hext_c3.U_sub (hext1c.U_sub hL1)) hL_not
          (parKey_of_parent_some ((hext_c3.parent_eq κL (hext1c.U_sub hL1)).trans
            ((hext1c.parent_eq κL hL1).trans hpar1))) hcR3 hL_anc_cR
    have hlt := card_sdiff_lt_of_mem hext03 hL_D hL_not (hext_c3.U_sub (hext1c.U_sub hL1))
    by_cases hGcR : G ⊆ keyOfKey cur_R
    · have hact3_sub : actKeys st3 ⊆ bg ∪ (cur_R :: rest).toFinset ∪ escNodes esc := by
        intro x hx
        rcases Finset.mem_insert.mp (hact3 hx) with rfl | hx2
        · simp
        · have h1 := hact2 hx2
          simp only [Finset.mem_union, Finset.mem_singleton] at h1
          rcases h1 with ((hbgx | hrx) | hescx) | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbgx)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hrx]))
          · exact Finset.mem_union_right _ hescx
          · exact False.elim (not_mem_actKeys_of_threats_empty st3
              (hext_c3.U_sub hcpU) hcp_dead hx)
      refine ⟨st3, cur_R :: rest, esc, hext_c3,
        by simp only [loopFuel_eq_weighted_card, List.length_cons]; omega,
        ⟨hinv3, List.nodup_cons.mpr ⟨hcR_not_rest, hv_nodup.2⟩, ?_,
         fun w hw => (hli.tail_charged w hw).mono hext03, hact3_sub, ?_, ?_⟩⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨hcR3, hcR_notB, hGcR, hstart_cR⟩
        · obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u (List.mem_cons_of_mem _ hu')
          exact ⟨hext03.U_sub huU, hu_not, hGu, by rwa [hext03.ancPath_eq huU]⟩
      · intro hesc
        have hm := hli.modeA hesc
        cases rest with
        | nil => exact List.isChain_singleton cur_R
        | cons s1 rest' =>
          rw [List.isChain_cons_cons] at hm ⊢
          exact ⟨hm.1.of_desc hext03 hcR3 hv_anc_cR, hm.2.imp fun _ _ h => h.mono hext03⟩
      · intro ed hesc
        refine ⟨(hli.modeB ed hesc).1.mono hext03, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact (hcR_trapped_in_B ed hesc).2
        · exact ((hli.modeB ed hesc).2 u (List.mem_cons_of_mem _ hu')).mono hext03
    · cases hesc_eq : esc with
      | some ed => exact absurd (hcR_trapped_in_B ed hesc_eq).1 hGcR
      | none =>
        let ed : EscData S α := ⟨cur_R, none⟩
        have hact3_sub : actKeys st3 ⊆ bg ∪ rest.toFinset ∪ escNodes (some ed) := by
          intro x hx
          rcases Finset.mem_insert.mp (hact3 hx) with rfl | hx2
          · simp [ed]
          · have h1 := hact2 hx2
            simp only [hesc_eq, escNodes_none, Finset.union_empty, Finset.mem_union,
              Finset.mem_singleton] at h1
            rcases h1 with (hbgx | hrx) | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbgx)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hrx)
            · exact False.elim (not_mem_actKeys_of_threats_empty st3
                (hext_c3.U_sub hcpU) hcp_dead hx)
        refine ⟨st3, rest, some ed, hext_c3,
          by simp only [loopFuel_eq_weighted_card, List.length_cons]; omega,
          ⟨hinv3, hv_nodup.2, ?_,
           fun w hw => (hli.tail_charged w (List.mem_of_mem_tail hw)).mono hext03, hact3_sub,
           by simp, ?_⟩⟩
        · intro u hu
          obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u (List.mem_cons_of_mem _ hu)
          exact ⟨hext03.U_sub huU, hu_not, hGu, by rwa [hext03.ancPath_eq huU]⟩
        · intro ed' hed'
          simp only [Option.some.injEq] at hed'
          subst hed'
          exact ⟨⟨hcR3, hcR_notB, hGcR, hstart_cR, by simp [ed]⟩,
            modeA_chain_to_trapped htwd hnt st3 hinv3 hcR3 hGcR rest v
              ((hli.modeA hesc_eq).imp fun _ _ h => h.mono hext03) hv_anc_cR⟩

/-- Helper for `step_deg2_unwind`: after `cur_z` escapes `cur_gv` at `ed_z`, drain `cur_R` (which
is `cur_gv`-trapped by `trapped_of_sibling_escape` at `cur_p`) so `cur_p` becomes dead. -/
private theorem unwind_drain_R (htwd : TwoWayDet q) {D : Database α S.arity}
    (hnt : ¬ContainsTripath q D)
    {U_base bg : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    {rest : List (Fin S.keyArity → α)} {m : ℕ}
    (ihm : DrainIH q D U_base b_start m)
    (hm_le : m ≤ S.keyArity) (hbg : bg.card ≤ bgBudget S m) (htail_len : rest.length ≤ 2 * S.kappa)
    {st_c st2 : EState S q (exploreK0 S) D} {esc : Option (EscData S α)}
    {cur_p cur_z cur_R : Fin S.keyArity → α} {cur_gv : Finset α}
    {b_z b_R : Fact α S.arity} {ed_z : EscData S α}
    (hext_c2 : Extends st_c st2) (hinv2 : RoundInv U_base b_start st2)
    (hcpU : cur_p ∈ st_c.U) (hcp_notB : cur_p ∉ U_base)
    (hczU : cur_z ∈ st_c.U) (hcz_notB : cur_z ∉ U_base)
    (hcz_par : st_c.parent cur_z = some (cur_p, b_z))
    (hcR_D : cur_R ∈ blockKeys S D) (hcR_notB : cur_R ∉ U_base) (hcR_ne : cur_R ≠ cur_z)
    (hbR_B : b_R ∈ blockByKey S D cur_R)
    (hcp_spec : MatchesUnord q (chosenFact st_c hcpU) b_R ∧
      threats S q D st_c.U (chosenFact st_c hcpU) ⊆ {cur_R})
    (hcur_gv : gKey (keyOfKey cur_z) (keyOfKey cur_p) (keyOfKey cur_R) = cur_gv)
    (hgv_card : cur_gv.card ≤ S.keyArity) (hvg_lt : S.keyArity - cur_gv.card < m)
    (hed_z : EscOk U_base st2 cur_gv cur_z ed_z)
    (hact2 : actKeys st2 ⊆ bg ∪ rest.toFinset ∪ escNodes esc ∪ {cur_p} ∪ escNodes (some ed_z)) :
    ∃ st3 : EState S q (exploreK0 S) D,
      Extends st2 st3 ∧ RoundInv U_base b_start st3 ∧ cur_R ∈ st3.U ∧
      actKeys st3 ⊆ bg ∪ rest.toFinset ∪ escNodes esc ∪ escNodes (some ed_z) := by
  classical
  by_cases hcR2 : cur_R ∈ st2.U
  · have hcp_dead : threats S q D st2.U (chosenFact st2 (hext_c2.U_sub hcpU)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro κ hκ
      have hκc : κ ∈ threats S q D st_c.U (chosenFact st_c hcpU) := by
        rw [hext_c2.chosenFact_eq hcpU] at hκ
        exact hext_c2.threats_sub _ hκ
      have hκR := Finset.mem_singleton.mp (hcp_spec.2 hκc)
      subst hκR
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 hcR2
    refine ⟨st2, Extends.refl st2, hinv2, hcR2, ?_⟩
    intro x hx
    have h1 := hact2 hx
    simp only [Finset.mem_union, Finset.mem_singleton] at h1 ⊢
    rcases h1 with (hok | rfl) | hedzx
    · exact Or.inl hok
    · exact False.elim (not_mem_actKeys_of_threats_empty st2 (hext_c2.U_sub hcpU) hcp_dead hx)
    · exact Or.inr hedzx
  · have hcard2 : (actKeys st2).card < exploreK0 S := by
      have h1 := Finset.card_le_card hact2
      have h2 := Finset.card_union_le (bg ∪ rest.toFinset ∪ escNodes esc ∪ {cur_p})
        (escNodes (some ed_z))
      have h3 := Finset.card_union_le (bg ∪ rest.toFinset ∪ escNodes esc) {cur_p}
      have h4 := Finset.card_union_le (bg ∪ rest.toFinset) (escNodes esc)
      have h5 := Finset.card_union_le bg rest.toFinset
      have h6 := (List.toFinset_card_le rest).trans htail_len
      have h7 := card_escNodes_le_two esc
      have h8 := card_escNodes_le_two (some ed_z)
      have h9 := bgBudget_add_five_lt S m
      simp only [Finset.card_singleton] at h3
      omega
    obtain ⟨st3, hext23, hU3, hpar3, hact3⟩ := exists_stepVisit st2 hcR_D hcR2 hcard2
      (some (cur_p, b_R)) (fun p b hp => by
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        exact ⟨hext_c2.U_sub hcpU, hbR_B, by rw [hext_c2.chosenFact_eq hcpU]; exact hcp_spec.1⟩)
    have hext_c3 := hext_c2.trans hext23
    have hinv3 := hinv2.stepChild hext23 hU3 hpar3 (hext_c2.U_sub hcpU) hcp_notB
    have hcR3 : cur_R ∈ st3.U := hU3 ▸ Finset.mem_insert_self _ _
    have hcp_dead : threats S q D st3.U (chosenFact st3 (hext_c3.U_sub hcpU)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro κ hκ
      have hκc : κ ∈ threats S q D st_c.U (chosenFact st_c hcpU) := by
        rw [hext_c3.chosenFact_eq hcpU] at hκ
        exact hext_c3.threats_sub _ hκ
      have hκR := Finset.mem_singleton.mp (hcp_spec.2 hκc)
      subst hκR
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 hcR3
    have htrapR := trapped_of_sibling_escape htwd hnt st3 hinv3 (hext_c3.U_sub hcpU)
      (hext_c3.U_sub hczU) hcR3 (hext23.U_sub hed_z.z_mem) hcp_notB hcz_notB hcR_notB
      ((hext_c3.parent_eq cur_z hczU).trans hcz_par) hpar3 hcR_ne.symm
      (by rw [hext23.ancPath_eq hed_z.z_mem]; exact hed_z.z_desc)
      (G' := cur_gv) (by rw [hcur_gv]) hed_z.z_esc
    let bg_R := bg ∪ rest.toFinset ∪ escNodes esc ∪ escNodes (some ed_z)
    have hbg_R_card : bg_R.card ≤ bgBudget S (S.keyArity - cur_gv.card) := by
      have h0 : bg_R.card = (bg ∪ rest.toFinset ∪ escNodes esc ∪ escNodes (some ed_z)).card := rfl
      have h1 := Finset.card_union_le (bg ∪ rest.toFinset ∪ escNodes esc) (escNodes (some ed_z))
      have h2 := Finset.card_union_le (bg ∪ rest.toFinset) (escNodes esc)
      have h3 := Finset.card_union_le bg rest.toFinset
      have h4 := (List.toFinset_card_le rest).trans htail_len
      have h5 := card_escNodes_le_two esc
      have h6 := card_escNodes_le_two (some ed_z)
      have h7 := bgBudget_step S hvg_lt hm_le
      omega
    have hact3_sub : actKeys st3 ⊆ insert cur_R bg_R := by
      intro x hx
      rcases Finset.mem_insert.mp (hact3 hx) with rfl | hx2
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        have h1 := hact2 hx2
        simp only [bg_R, Finset.mem_union, Finset.mem_singleton] at h1 ⊢
        rcases h1 with (hok | rfl) | hedzx
        · exact Or.inl hok
        · exact False.elim (not_mem_actKeys_of_threats_empty st3 (hext_c3.U_sub hcpU) hcp_dead hx)
        · exact Or.inr hedzx
    obtain ⟨st4, res_R, hext34, hinv4, hact4, hres_R⟩ := ihm
      (S.keyArity - cur_gv.card) hvg_lt cur_gv hgv_card rfl
      bg_R st3 cur_R hbg_R_card hinv3 hcR3 hcR_notB htrapR.2.1 hact3_sub
    have hres_R_none : res_R = none := by
      cases hresR_eq : res_R with
      | none => rfl
      | some ed_R =>
        exfalso
        have hedR := hres_R ed_R hresR_eq
        exact hedR.z_esc (htrapR.1 st4 hext34 ed_R.z hedR.z_mem hedR.z_desc)
    subst hres_R_none
    exact ⟨st4, hext23.trans hext34, hinv4, hext34.U_sub hcR3,
      by simpa [bg_R] using hact4⟩

/-- Case 3c (`|threats v| = 2`, both inside `G`, `G ⊊ gv`): pair-unwind loop advancing `(v :: rest)`
to a strictly smaller fuel state preserving `LoopInv`. -/
private theorem step_deg2_unwind (htwd : TwoWayDet q) {D : Database α S.arity}
    (hnt : ¬ContainsTripath q D)
    {U_base bg : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    {G : Finset α} {start_x v : Fin S.keyArity → α} {rest : List (Fin S.keyArity → α)}
    {m : ℕ} (ihm : DrainIH q D U_base b_start m)
    (hGcard : G.card ≤ S.keyArity) (hGm : S.keyArity - G.card = m)
    (hbg : bg.card ≤ bgBudget S m)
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
    (hG_ss_gv : G ⊂ gKey (keyOfKey κL) (keyOfKey v) (keyOfKey κR)) :
    ∃ (st' : EState S q (exploreK0 S) D) (stack' : List (Fin S.keyArity → α))
      (esc' : Option (EscData S α)),
      Extends st st' ∧ loopFuel st' stack' < loopFuel st (v :: rest) ∧
      LoopInv U_base bg b_start G start_x st' stack' esc' := by
  classical
  obtain ⟨_, hv_not, _, hv_desc⟩ := hli.nodes_ok v List.mem_cons_self
  have hv_nodup := List.nodup_cons.mp hli.nodup
  have htail_len : rest.length ≤ 2 * S.kappa :=
    length_le_two_kappa_of_charged st hGcard hv_nodup.2 hli.tail_charged
  have hL_D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL_th).1).1
  have hL_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL_th).1).2
  have hR_D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR_th).1).1
  have hR_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR_th).1).2
  have hL_notB : κL ∉ U_base := fun h => hL_not (hli.round.base_sub h)
  have hR_notB : κR ∉ U_base := fun h => hR_not (hli.round.base_sub h)
  obtain ⟨st1, hext1, hU1, hpar1, hact1⟩ := exists_stepVisit st hL_D hL_not
    hact_card_lt (some (v, d_f)) (fun p b hp => by
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      exact ⟨hvU, hdB, Or.inr hdv⟩)
  have hinv1 := hli.round.stepChild hext1 hU1 hpar1 hvU hv_not
  have hL1 : κL ∈ st1.U := hU1 ▸ Finset.mem_insert_self _ _
  have hR_not1 : κR ∉ st1.U := by rw [hU1]; simp [hLR.symm, hR_not]
  have hunwind : ∀ (rem : ℕ) (st_c : EState S q (exploreK0 S) D)
      (cur_p cur_z cur_R : Fin S.keyArity → α) (cur_gv : Finset α)
      (b_z b_R : Fact α S.arity)
      (hcpU : cur_p ∈ st_c.U) (hczU : cur_z ∈ st_c.U),
      (blockKeys S D \ st_c.U).card = rem →
      Extends st1 st_c → RoundInv U_base b_start st_c →
      cur_p ∉ U_base → cur_z ∉ U_base →
      st_c.parent cur_z = some (cur_p, b_z) →
      cur_R ∈ blockKeys S D → cur_R ∉ st_c.U → cur_R ∉ U_base → cur_R ≠ cur_z →
      b_R ∈ blockByKey S D cur_R →
      MatchesUnord q (chosenFact st_c hcpU) b_R ∧
        threats S q D st_c.U (chosenFact st_c hcpU) ⊆ {cur_R} →
      gKey (keyOfKey cur_z) (keyOfKey cur_p) (keyOfKey cur_R) = cur_gv →
      G ⊂ cur_gv → cur_gv.card ≤ S.keyArity →
      v ∈ ancPath st_c cur_p hcpU → κL ∈ ancPath st_c cur_z hczU →
      actKeys st_c ⊆ bg ∪ rest.toFinset ∪ escNodes esc ∪ {cur_p, cur_z} →
      ∃ (st' : EState S q (exploreK0 S) D) (stack' : List (Fin S.keyArity → α))
        (esc' : Option (EscData S α)),
        Extends st_c st' ∧ loopFuel st' stack' < loopFuel st (v :: rest) ∧
        LoopInv U_base bg b_start G start_x st' stack' esc' := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ihu =>
      intro st_c cur_p cur_z cur_R cur_gv b_z b_R hcpU hczU hrem hext1c hinv_c
        hcp_notB hcz_notB hcz_par hcR_D hcR_not hcR_notB hcR_ne hbR_B hcp_spec
        hcur_gv hG_ss hgv_card hv_anc_p hL_anc_z hact_c
      have hext0c := hext1.trans hext1c
      have hstart_p : start_x ∈ ancPath st_c cur_p hcpU :=
        mem_ancPath_trans st_c (by rwa [hext0c.ancPath_eq hvU]) hv_anc_p
      have hstart_z : start_x ∈ ancPath st_c cur_z hczU :=
        mem_ancPath_trans st_c hstart_p (mem_ancPath_parent st_c hczU hcz_par)
      have hvg_lt : S.keyArity - cur_gv.card < m := by
        have := Finset.card_lt_card hG_ss; omega
      let bg_z := bg ∪ rest.toFinset ∪ escNodes esc ∪ {cur_p}
      have hbg_z_card : bg_z.card ≤ bgBudget S (S.keyArity - cur_gv.card) := by
        have h0 : bg_z.card = (bg ∪ rest.toFinset ∪ escNodes esc ∪ {cur_p}).card := rfl
        have h1 := Finset.card_union_le (bg ∪ rest.toFinset ∪ escNodes esc) {cur_p}
        have h2 := Finset.card_union_le (bg ∪ rest.toFinset) (escNodes esc)
        have h3 := Finset.card_union_le bg rest.toFinset
        have h4 := (List.toFinset_card_le rest).trans htail_len
        have h5 := card_escNodes_le_two esc
        have h6 := bgBudget_step S hvg_lt (by omega)
        simp only [Finset.card_singleton] at h1
        omega
      have hres_z_ex : ∃ (st2 : EState S q (exploreK0 S) D) (res_z : Option (EscData S α)),
          Extends st_c st2 ∧ RoundInv U_base b_start st2 ∧
          actKeys st2 ⊆ bg_z ∪ escNodes res_z ∧
          (∀ ed, res_z = some ed → EscOk U_base st2 cur_gv cur_z ed) := by
        by_cases hgv_z : cur_gv ⊆ keyOfKey cur_z
        · have hact_z : actKeys st_c ⊆ insert cur_z bg_z := by
            intro x hx
            have h1 := hact_c hx
            simp only [bg_z, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
            rcases h1 with hok | rfl | rfl
            · exact Or.inr (Or.inl hok)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
          exact ihm (S.keyArity - cur_gv.card) hvg_lt cur_gv hgv_card rfl
            bg_z st_c cur_z hbg_z_card hinv_c hczU hcz_notB hgv_z hact_z
        · let ed0 : EscData S α := ⟨cur_z, none⟩
          refine ⟨st_c, some ed0, Extends.refl st_c, hinv_c, ?_, ?_⟩
          · intro x hx
            have h1 := hact_c hx
            simp only [bg_z, ed0, escNodes_some_none, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton] at h1 ⊢
            rcases h1 with hok | rfl | rfl
            · exact Or.inl (Or.inl hok)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl
          · intro ed hed
            simp only [Option.some.injEq] at hed
            subst hed
            exact ⟨hczU, hcz_notB, hgv_z, mem_ancPath_self st_c hczU, by simp [ed0]⟩
      obtain ⟨st2, res_z, hext_c2, hinv2, hact2, hres_z⟩ := hres_z_ex
      cases res_z with
      | none =>
        exact unwind_res_none htwd hnt hGcard hbg hli hvU hext1 hext1c hext_c2 hL_D hL_not hL1
          hpar1 hinv2 hcpU hcp_notB hczU hcz_par hcR_D hcR_notB hbR_B hcp_spec hv_anc_p hL_anc_z
          (by simpa [bg_z] using hact2)
      | some ed_z =>
        have hed_z := hres_z ed_z rfl
        obtain ⟨st3, hext23, hinv3, hcR3, hact3⟩ := unwind_drain_R htwd hnt ihm (by omega) hbg
          htail_len hext_c2 hinv2 hcpU hcp_notB hczU hcz_notB hcz_par hcR_D hcR_notB hcR_ne
          hbR_B hcp_spec hcur_gv hgv_card hvg_lt hed_z hact2
        have hext_c3 := hext_c2.trans hext23
        have hext03 := (hext0c.trans hext_c2).trans hext23
        have hed_z3 := hed_z.mono hext23
        have hL_anc_zout : κL ∈ ancPath st3 ed_z.z hed_z3.z_mem :=
          mem_ancPath_trans st3 (by rwa [hext_c3.ancPath_eq hczU]) hed_z3.z_desc
        have hv_anc_zout : v ∈ ancPath st3 ed_z.z hed_z3.z_mem :=
          mem_ancPath_trans st3
            (by rw [(hext1c.trans hext_c3).ancPath_eq hL1]; exact mem_ancPath_parent st1 hL1 hpar1)
            hL_anc_zout
        have hstart_zout : start_x ∈ ancPath st3 ed_z.z hed_z3.z_mem :=
          mem_ancPath_trans st3 (by rwa [hext03.ancPath_eq hvU]) hv_anc_zout
        have hzout_not_rest : ed_z.z ∉ rest := by
          intro hmem
          have hwU := (hli.nodes_ok ed_z.z (List.mem_cons_of_mem _ hmem)).1
          have h1 := hL_anc_zout
          rw [hext03.ancPath_eq hwU] at h1
          exact hL_not (ancPath_sub_U st hwU κL h1)
        have hlt_sdiff0 := card_sdiff_lt_of_mem hext03 hL_D hL_not
          (hext_c3.U_sub (hext1c.U_sub hL1))
        have hdesc_L_trapped : ∀ (stx : EState S q (exploreK0 S) D)
            (hext3x : Extends st3 stx) (y : Fin S.keyArity → α) (hy : y ∈ stx.U),
            κL ∈ ancPath stx y hy →
            ∀ ed, esc = some ed → G ⊆ keyOfKey y ∧ IsTrappedThreats stx G y := by
          intro stx hext3x y hy hLy ed hed
          have hvt := (hli.modeB ed hed).2 v List.mem_cons_self
          have hL_x := hext3x.U_sub (hext_c3.U_sub (hext1c.U_sub hL1))
          exact hvt.desc_of_child (hext03.trans hext3x) hL_x hL_not
            (parKey_of_parent_some ((hext3x.parent_eq κL (hext_c3.U_sub (hext1c.U_sub hL1))).trans
              ((hext_c3.parent_eq κL (hext1c.U_sub hL1)).trans
                ((hext1c.parent_eq κL hL1).trans hpar1)))) hy hLy
        by_cases hGzout : G ⊆ keyOfKey ed_z.z
        swap
        · cases hesc_eq : esc with
          | some ed =>
            exact absurd (hdesc_L_trapped st3 (Extends.refl st3) ed_z.z hed_z3.z_mem
              hL_anc_zout ed hesc_eq).1 hGzout
          | none =>
            have hed_ok_G : EscOk U_base st3 G start_x ed_z := by
              refine ⟨hed_z3.z_mem, hed_z3.z_not_base, hGzout, hstart_zout, ?_⟩
              intro pp hpp
              obtain ⟨hpok, hp3, hcz_p⟩ := hed_z3.parent_ok pp hpp
              exact ⟨hpok, hp3, mem_ancPath_trans st3
                (by rwa [hext_c3.ancPath_eq hczU]) hcz_p⟩
            refine ⟨st3, rest, some ed_z, hext_c3,
              by simp only [loopFuel_eq_weighted_card, List.length_cons]; omega,
              ⟨hinv3, hv_nodup.2, ?_,
               fun w hw => (hli.tail_charged w (List.mem_of_mem_tail hw)).mono hext03,
               by simpa [hesc_eq] using hact3, by simp, ?_⟩⟩
            · intro u hu
              obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u (List.mem_cons_of_mem _ hu)
              exact ⟨hext03.U_sub huU, hu_not, hGu, by rwa [hext03.ancPath_eq huU]⟩
            · intro ed' hed'
              simp only [Option.some.injEq] at hed'
              subst hed'
              exact ⟨hed_ok_G, modeA_chain_to_trapped htwd hnt st3 hinv3 hed_z3.z_mem hGzout
                rest v ((hli.modeA hesc_eq).imp fun _ _ h => h.mono hext03) hv_anc_zout⟩
        · cases hpar_ed : ed_z.parent with
          | none =>
            have hact3_sub : actKeys st3 ⊆ bg ∪ (ed_z.z :: rest).toFinset ∪ escNodes esc := by
              intro x hx
              have h1 := hact3 hx
              rw [escNodes_some_of_parent_none ed_z hpar_ed] at h1
              simp only [Finset.mem_union, Finset.mem_singleton,
                List.toFinset_cons, Finset.mem_insert] at h1 ⊢
              rcases h1 with ((hbgx | hrx) | hescx) | rfl
              · exact Or.inl (Or.inl hbgx)
              · exact Or.inl (Or.inr (Or.inr hrx))
              · exact Or.inr hescx
              · exact Or.inl (Or.inr (Or.inl rfl))
            refine ⟨st3, ed_z.z :: rest, esc, hext_c3,
              by simp only [loopFuel_eq_weighted_card, List.length_cons]; omega,
              ⟨hinv3, List.nodup_cons.mpr ⟨hzout_not_rest, hv_nodup.2⟩, ?_,
               fun w hw => (hli.tail_charged w hw).mono hext03, hact3_sub, ?_, ?_⟩⟩
            · intro u hu
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact ⟨hed_z3.z_mem, hed_z3.z_not_base, hGzout, hstart_zout⟩
              · obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u (List.mem_cons_of_mem _ hu')
                exact ⟨hext03.U_sub huU, hu_not, hGu, by rwa [hext03.ancPath_eq huU]⟩
            · intro hesc
              have hm := hli.modeA hesc
              cases rest with
              | nil => exact List.isChain_singleton ed_z.z
              | cons s1 rest' =>
                rw [List.isChain_cons_cons] at hm ⊢
                exact ⟨hm.1.of_desc hext03 hed_z3.z_mem hv_anc_zout,
                  hm.2.imp fun _ _ h => h.mono hext03⟩
            · intro ed hesc
              refine ⟨(hli.modeB ed hesc).1.mono hext03, fun u hu => ?_⟩
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact (hdesc_L_trapped st3 (Extends.refl st3) ed_z.z hed_z3.z_mem
                  hL_anc_zout ed hesc).2
              · exact ((hli.modeB ed hesc).2 u (List.mem_cons_of_mem _ hu')).mono hext03
          | some pp =>
            obtain ⟨hpok, hp_mem3, hcz_anc_pout⟩ := hed_z3.parent_ok pp hpar_ed
            have hL_anc_pout : κL ∈ ancPath st3 pp.p hp_mem3 :=
              mem_ancPath_trans st3 (by rwa [hext_c3.ancPath_eq hczU]) hcz_anc_pout
            have hv_anc_pout : v ∈ ancPath st3 pp.p hp_mem3 :=
              mem_ancPath_trans st3
                (by rw [(hext1c.trans hext_c3).ancPath_eq hL1]
                    exact mem_ancPath_parent st1 hL1 hpar1) hL_anc_pout
            have hstart_pout : start_x ∈ ancPath st3 pp.p hp_mem3 :=
              mem_ancPath_trans st3 (by rwa [hext03.ancPath_eq hvU]) hv_anc_pout
            have hpout_not_rest : pp.p ∉ rest := by
              intro hmem
              have hwU := (hli.nodes_ok pp.p (List.mem_cons_of_mem _ hmem)).1
              have h1 := hL_anc_pout
              rw [hext03.ancPath_eq hwU] at h1
              exact hL_not (ancPath_sub_U st hwU κL h1)
            by_cases hnext_in : pp.nextR ∈ st3.U
            · have hpout_dead : threats S q D st3.U (chosenFact st3 hpok.p_mem) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro κ hκ
                have hκeq := Finset.mem_singleton.mp (hpok.threats_sub hκ)
                subst hκeq
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 hnext_in
              have hact3_sub : actKeys st3 ⊆ bg ∪ (ed_z.z :: rest).toFinset ∪ escNodes esc := by
                intro x hx
                have h1 := hact3 hx
                rw [escNodes_some_of_parent_some ed_z hpar_ed] at h1
                simp only [Finset.mem_union, Finset.mem_insert,
                  Finset.mem_singleton, List.toFinset_cons] at h1 ⊢
                rcases h1 with ((hbgx | hrx) | hescx) | rfl | rfl
                · exact Or.inl (Or.inl hbgx)
                · exact Or.inl (Or.inr (Or.inr hrx))
                · exact Or.inr hescx
                · exact Or.inl (Or.inr (Or.inl rfl))
                · exact False.elim (not_mem_actKeys_of_threats_empty st3 hpok.p_mem hpout_dead hx)
              refine ⟨st3, ed_z.z :: rest, esc, hext_c3,
                by simp only [loopFuel_eq_weighted_card, List.length_cons]; omega,
                ⟨hinv3, List.nodup_cons.mpr ⟨hzout_not_rest, hv_nodup.2⟩, ?_,
                 fun w hw => (hli.tail_charged w hw).mono hext03, hact3_sub, ?_, ?_⟩⟩
              · intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact ⟨hed_z3.z_mem, hed_z3.z_not_base, hGzout, hstart_zout⟩
                · obtain ⟨huU, hu_not, hGu, hu_desc⟩ := hli.nodes_ok u (List.mem_cons_of_mem _ hu')
                  exact ⟨hext03.U_sub huU, hu_not, hGu, by rwa [hext03.ancPath_eq huU]⟩
              · intro hesc
                have hm := hli.modeA hesc
                cases rest with
                | nil => exact List.isChain_singleton ed_z.z
                | cons s1 rest' =>
                  rw [List.isChain_cons_cons] at hm ⊢
                  exact ⟨hm.1.of_desc hext03 hed_z3.z_mem hv_anc_zout,
                    hm.2.imp fun _ _ h => h.mono hext03⟩
              · intro ed hesc
                refine ⟨(hli.modeB ed hesc).1.mono hext03, fun u hu => ?_⟩
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact (hdesc_L_trapped st3 (Extends.refl st3) ed_z.z hed_z3.z_mem
                    hL_anc_zout ed hesc).2
                · exact ((hli.modeB ed hesc).2 u (List.mem_cons_of_mem _ hu')).mono hext03
            · have hpar_zout_ex : ∃ b_zout, st3.parent ed_z.z = some (pp.p, b_zout) := by
                have hzp := hpok.z_par
                cases h : st3.parent ed_z.z with
                | none =>
                  rw [parKey_of_parent_none h] at hzp
                  cases hzp
                | some pb =>
                  rcases pb with ⟨p', b'⟩
                  rw [parKey_of_parent_some h] at hzp
                  have hp' := Option.some.inj hzp
                  subst p'; exact ⟨b', rfl⟩
              obtain ⟨b_zout, hpar_zout⟩ := hpar_zout_ex
              obtain ⟨b_nextR, hbnextR_B, hbnextR_m⟩ := hpok.nextR_match
              by_cases hGnext : G ⊆ keyOfKey pp.nextR
              swap
              · -- `WEIRD_NEXT_R`: visit `pp.nextR`, escape `G`, trap `ed_z.z`!
                have hcard3 : (actKeys st3).card < exploreK0 S := by
                  have h1 := Finset.card_le_card hact3
                  have h2 := Finset.card_union_le (bg ∪ rest.toFinset ∪ escNodes esc)
                    (escNodes (some ed_z))
                  have h3 := Finset.card_union_le (bg ∪ rest.toFinset) (escNodes esc)
                  have h4 := Finset.card_union_le bg rest.toFinset
                  have h5 := (List.toFinset_card_le rest).trans htail_len
                  have h6 := card_escNodes_le_two esc
                  have h7 := card_escNodes_le_two (some ed_z)
                  have h8 := bgBudget_add_five_lt S m
                  omega
                obtain ⟨st4, hext34, hU4, hpar4, hact4⟩ := exists_stepVisit st3 hpok.nextR_D
                  hnext_in hcard3 (some (pp.p, b_nextR)) (fun p b hp => by
                    simp only [Option.some.injEq, Prod.mk.injEq] at hp
                    rcases hp with ⟨rfl, rfl⟩
                    exact ⟨hpok.p_mem, hbnextR_B, hbnextR_m⟩)
                have hext_c4 := hext_c3.trans hext34
                have hext04 := hext03.trans hext34
                have hinv4 := hinv3.stepChild hext34 hU4 hpar4 hpok.p_mem hpok.p_not_base
                have hnext4 : pp.nextR ∈ st4.U := hU4 ▸ Finset.mem_insert_self _ _
                have hL_anc_next4 : κL ∈ ancPath st4 pp.nextR hnext4 :=
                  mem_ancPath_trans st4 (by rwa [hext34.ancPath_eq hp_mem3])
                    (mem_ancPath_parent st4 hnext4 hpar4)
                cases hesc_eq : esc with
                | some ed =>
                  exact absurd (hdesc_L_trapped st4 hext34 pp.nextR hnext4
                    hL_anc_next4 ed hesc_eq).1 hGnext
                | none =>
                  have hpout_dead : threats S q D st4.U
                      (chosenFact st4 (hext34.U_sub hpok.p_mem)) = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]
                    intro κ hκ
                    have hκ3 : κ ∈ threats S q D st3.U (chosenFact st3 hpok.p_mem) := by
                      rw [hext34.chosenFact_eq hpok.p_mem] at hκ
                      exact hext34.threats_sub _ hκ
                    have hκeq := Finset.mem_singleton.mp (hpok.threats_sub hκ3)
                    subst hκeq
                    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 hnext4
                  have hzout_trap := trapped_of_sibling_escape htwd hnt st4 hinv4
                    (hext34.U_sub hpok.p_mem) hnext4 (hext34.U_sub hed_z3.z_mem) hnext4
                    hpok.p_not_base hpok.nextR_not_base hed_z3.z_not_base hpar4
                    ((hext34.parent_eq ed_z.z hed_z3.z_mem).trans hpar_zout) hpok.nextR_ne
                    (mem_ancPath_self st4 hnext4) (G' := G)
                    (by rw [gKey_comm, hpok.gKey_eq]; exact hGzout) hGnext
                  let ed' : EscData S α := ⟨pp.nextR, none⟩
                  have hv_anc_next4 : v ∈ ancPath st4 pp.nextR hnext4 :=
                    mem_ancPath_trans st4 (by rwa [hext34.ancPath_eq hp_mem3])
                      (mem_ancPath_parent st4 hnext4 hpar4)
                  have hstart_next4 : start_x ∈ ancPath st4 pp.nextR hnext4 :=
                    mem_ancPath_trans st4 (by rwa [hext04.ancPath_eq hvU]) hv_anc_next4
                  have hact4_sub : actKeys st4 ⊆
                      bg ∪ (ed_z.z :: rest).toFinset ∪ escNodes (some ed') := by
                    intro x hx
                    rcases Finset.mem_insert.mp (hact4 hx) with rfl | hx3
                    · simp [ed']
                    · have h1 := hact3 hx3
                      rw [escNodes_some_of_parent_some ed_z hpar_ed] at h1
                      simp only [hesc_eq, escNodes_none, Finset.union_empty, Finset.mem_union,
                        Finset.mem_insert, Finset.mem_singleton] at h1
                      rcases h1 with (hbgx | hrx) | rfl | rfl
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbgx)
                      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hrx]))
                      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
                      · exact False.elim (not_mem_actKeys_of_threats_empty st4
                          (hext34.U_sub hpok.p_mem) hpout_dead hx)
                  have hlt4 := card_sdiff_lt_of_mem hext04 hL_D hL_not
                    (hext34.U_sub (hext_c3.U_sub (hext1c.U_sub hL1)))
                  refine ⟨st4, ed_z.z :: rest, some ed', hext_c4,
                    by simp only [loopFuel_eq_weighted_card, List.length_cons]; omega,
                    ⟨hinv4, List.nodup_cons.mpr ⟨hzout_not_rest, hv_nodup.2⟩, ?_,
                     fun w hw => (hli.tail_charged w hw).mono hext04, hact4_sub, by simp, ?_⟩⟩
                  · intro u hu
                    rcases List.mem_cons.mp hu with rfl | hu'
                    · exact ⟨hext34.U_sub hed_z3.z_mem, hed_z3.z_not_base, hGzout,
                        by rwa [hext34.ancPath_eq hed_z3.z_mem]⟩
                    · obtain ⟨huU, hu_not, hGu, hu_desc⟩ :=
                        hli.nodes_ok u (List.mem_cons_of_mem _ hu')
                      exact ⟨hext04.U_sub huU, hu_not, hGu, by rwa [hext04.ancPath_eq huU]⟩
                  · intro ed'' hed''
                    simp only [Option.some.injEq] at hed''
                    subst hed''
                    refine ⟨⟨hnext4, hpok.nextR_not_base, hGnext, hstart_next4, by simp [ed']⟩,
                      fun u hu => ?_⟩
                    rcases List.mem_cons.mp hu with rfl | hu'
                    · exact hzout_trap.2.2
                    · exact modeA_chain_to_trapped htwd hnt st4 hinv4 hnext4 hGnext rest v
                        ((hli.modeA hesc_eq).imp fun _ _ h => h.mono hext04) hv_anc_next4 u hu'
              · by_cases hkzG : keyOfKey ed_z.z = G
                · -- Push `pp.p` (charged via `ed_z.z`) and `ed_z.z` onto `rest`!
                  have hne_zp : ed_z.z ≠ pp.p := by
                    intro heq
                    have hlt := (st3.parent_spec ed_z.z hed_z3.z_mem pp.p b_zout hpar_zout).2.1
                    rw [heq] at hlt; omega
                  have hGpout : G ⊆ keyOfKey pp.p := by
                    have hsub := gKey_subset_mid (keyOfKey ed_z.z) (keyOfKey pp.p)
                      (keyOfKey pp.nextR)
                    rw [hpok.gKey_eq, hkzG] at hsub; exact hsub
                  have hact3_sub : actKeys st3 ⊆
                      bg ∪ (ed_z.z :: pp.p :: rest).toFinset ∪ escNodes esc := by
                    intro x hx
                    have h1 := hact3 hx
                    rw [escNodes_some_of_parent_some ed_z hpar_ed] at h1
                    simp only [Finset.mem_union, Finset.mem_insert,
                      Finset.mem_singleton, List.toFinset_cons] at h1 ⊢
                    rcases h1 with ((hbgx | hrx) | hescx) | rfl | rfl
                    · exact Or.inl (Or.inl hbgx)
                    · exact Or.inl (Or.inr (Or.inr (Or.inr hrx)))
                    · exact Or.inr hescx
                    · exact Or.inl (Or.inr (Or.inl rfl))
                    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                  refine ⟨st3, ed_z.z :: pp.p :: rest, esc, hext_c3,
                    by simp only [loopFuel_eq_weighted_card, List.length_cons]; omega,
                    ⟨hinv3, List.nodup_cons.mpr ⟨by simp [hne_zp, hzout_not_rest],
                      List.nodup_cons.mpr ⟨hpout_not_rest, hv_nodup.2⟩⟩, ?_, ?_, hact3_sub,
                     ?_, ?_⟩⟩
                  · intro u hu
                    rcases List.mem_cons.mp hu with rfl | hu1
                    · exact ⟨hed_z3.z_mem, hed_z3.z_not_base, hGzout, hstart_zout⟩
                    · rcases List.mem_cons.mp hu1 with rfl | hu'
                      · exact ⟨hp_mem3, hpok.p_not_base, hGpout, hstart_pout⟩
                      · obtain ⟨huU, hu_not, hGu, hu_desc⟩ :=
                          hli.nodes_ok u (List.mem_cons_of_mem _ hu')
                        exact ⟨hext03.U_sub huU, hu_not, hGu, by rwa [hext03.ancPath_eq huU]⟩
                  · intro w hw
                    rcases List.mem_cons.mp hw with rfl | hw'
                    · exact ⟨hpok.p_mem, Or.inr ⟨ed_z.z, hed_z3.z_mem, hpok.z_par, hkzG⟩⟩
                    · exact (hli.tail_charged w hw').mono hext03
                  · intro hesc
                    have hm := hli.modeA hesc
                    rw [List.isChain_cons_cons]
                    refine ⟨⟨hed_z3.z_mem, hp_mem3, ed_z.z, hed_z3.z_mem, b_zout, hpok.p_not_base,
                      hed_z3.z_not_base, hpar_zout, mem_ancPath_self st3 hed_z3.z_mem, ?_⟩, ?_⟩
                    · intro c₂ hc₂
                      have hc₂eq := Finset.mem_singleton.mp (hpok.threats_sub hc₂)
                      subst hc₂eq; rw [hpok.gKey_eq, hkzG]
                    · cases rest with
                      | nil => exact List.isChain_singleton pp.p
                      | cons s1 rest' =>
                        rw [List.isChain_cons_cons] at hm ⊢
                        exact ⟨hm.1.of_desc hext03 hp_mem3 hv_anc_pout,
                          hm.2.imp fun _ _ h => h.mono hext03⟩
                  · intro ed hesc
                    refine ⟨(hli.modeB ed hesc).1.mono hext03, fun u hu => ?_⟩
                    rcases List.mem_cons.mp hu with rfl | hu1
                    · exact (hdesc_L_trapped st3 (Extends.refl st3) ed_z.z hed_z3.z_mem
                        hL_anc_zout ed hesc).2
                    · rcases List.mem_cons.mp hu1 with rfl | hu'
                      · exact (hdesc_L_trapped st3 (Extends.refl st3) pp.p hp_mem3
                          hL_anc_pout ed hesc).2
                      · exact ((hli.modeB ed hesc).2 u (List.mem_cons_of_mem _ hu')).mono hext03
                · -- `G ⊊ keyOfKey ed_z.z`: iterate pair-unwind on `(pp.p, ed_z.z, pp.nextR)`!
                  have hlt_rem : (blockKeys S D \ st3.U).card < rem :=
                    hrem ▸ card_sdiff_lt_of_mem hext_c3 hcR_D hcR_not hcR3
                  have hact3_next : actKeys st3 ⊆
                      bg ∪ rest.toFinset ∪ escNodes esc ∪ {pp.p, ed_z.z} := by
                    intro x hx
                    have h1 := hact3 hx
                    rw [escNodes_some_of_parent_some ed_z hpar_ed] at h1
                    simp only [Finset.mem_union, Finset.mem_insert,
                      Finset.mem_singleton] at h1 ⊢
                    rcases h1 with hok | rfl | rfl
                    · exact Or.inl hok
                    · exact Or.inr (Or.inr rfl)
                    · exact Or.inr (Or.inl rfl)
                  obtain ⟨stF, stackF, escF, hext3F, hfuelF, hliF⟩ := ihu _ hlt_rem
                    st3 pp.p ed_z.z pp.nextR (keyOfKey ed_z.z) b_zout b_nextR hp_mem3 hed_z3.z_mem
                    rfl (hext1c.trans hext_c3) hinv3 hpok.p_not_base hed_z3.z_not_base hpar_zout
                    hpok.nextR_D hnext_in hpok.nextR_not_base hpok.nextR_ne hbnextR_B
                    ⟨hbnextR_m, hpok.threats_sub⟩ hpok.gKey_eq
                    (Finset.ssubset_iff_subset_ne.mpr ⟨hGzout, Ne.symm hkzG⟩)
                    (card_keyOfKey_le ed_z.z) hv_anc_pout hL_anc_zout hact3_next
                  exact ⟨stF, stackF, escF, hext_c3.trans hext3F, hfuelF, hliF⟩
  let gv := gKey (keyOfKey κL) (keyOfKey v) (keyOfKey κR)
  have hgv_card : gv.card ≤ S.keyArity := by
    rcases gKey_mem_triple (keyOfKey κL) (keyOfKey v) (keyOfKey κR) with h | h | h
      <;> rw [show gv = _ from h]
    · exact card_keyOfKey_le κL
    · exact card_keyOfKey_le v
    · exact card_keyOfKey_le κR
  have hact1_init : actKeys st1 ⊆ bg ∪ rest.toFinset ∪ escNodes esc ∪ {v, κL} := by
    intro x hx
    rcases Finset.mem_insert.mp (hact1 hx) with rfl | hx0
    · simp
    · have h1 := hli.act_sub hx0
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
        Finset.mem_singleton] at h1 ⊢
      rcases h1 with (hbgx | rfl | hrx) | hescx
      · exact Or.inl (Or.inl (Or.inl hbgx))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl (Or.inr hrx))
      · exact Or.inl (Or.inr hescx)
  have hv_th1 : MatchesUnord q (chosenFact st1 (hext1.U_sub hvU)) f_f ∧
      threats S q D st1.U (chosenFact st1 (hext1.U_sub hvU)) ⊆ {κR} := by
    refine ⟨by rw [hext1.chosenFact_eq hvU]; exact Or.inl hvf, ?_⟩
    intro κ hκ
    have hκ0 : κ ∈ threats S q D st.U (chosenFact st hvU) := by
      rw [hext1.chosenFact_eq hvU] at hκ
      exact hext1.threats_sub _ hκ
    rw [hth_eq, Finset.mem_insert, Finset.mem_singleton] at hκ0
    rcases hκ0 with rfl | rfl
    · exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2 hL1)
    · exact Finset.mem_singleton_self _
  obtain ⟨stF, stackF, escF, hext1F, hfuelF, hliF⟩ := hunwind _ st1 v κL κR gv d_f f_f
    (hext1.U_sub hvU) hL1 rfl (Extends.refl st1) hinv1 hv_not hL_notB hpar1 hR_D hR_not1 hR_notB
    hLR.symm hfB hv_th1 rfl hG_ss_gv hgv_card (mem_ancPath_self st1 (hext1.U_sub hvU))
    (mem_ancPath_self st1 hL1) hact1_init
  exact ⟨stF, stackF, escF, hext1.trans hext1F, hfuelF, hliF⟩

/-- Unified recursive draining procedure (`test_t2_final.py`): drains all threats reachable from
`start_x` inside `G`, returning `none` if no `G`-outside node is reached, or `some ed` with the
unique `G`-outside exit node (and optional `PendingParent`). -/
theorem exists_drain_inside (htwd : TwoWayDet q) {D : Database α S.arity}
    (hnt : ¬ContainsTripath q D)
    (U_base : Finset (Fin S.keyArity → α)) (b_start : Fin S.keyArity → α) :
    ∀ (m : ℕ) (G : Finset α), G.card ≤ S.keyArity → S.keyArity - G.card = m →
    ∀ (bg : Finset (Fin S.keyArity → α)) (st0 : EState S q (exploreK0 S) D)
      (start_x : Fin S.keyArity → α),
      bg.card ≤ bgBudget S m → RoundInv U_base b_start st0 →
      start_x ∈ st0.U → start_x ∉ U_base → G ⊆ keyOfKey start_x →
      actKeys st0 ⊆ insert start_x bg →
      ∃ (st' : EState S q (exploreK0 S) D) (res : Option (EscData S α)),
        Extends st0 st' ∧ RoundInv U_base b_start st' ∧
        actKeys st' ⊆ bg ∪ escNodes res ∧
        (∀ ed, res = some ed → EscOk U_base st' G start_x ed) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro G hGcard hGm bg st0 start_x hbg hinv0 hx0 hx0_not hGx0 hact0
    have hloop : ∀ (fuel : ℕ) (st : EState S q (exploreK0 S) D)
        (stack : List (Fin S.keyArity → α)) (esc : Option (EscData S α)),
        loopFuel st stack = fuel →
        LoopInv U_base bg b_start G start_x st stack esc →
        ∃ (st' : EState S q (exploreK0 S) D) (res : Option (EscData S α)),
          Extends st st' ∧ RoundInv U_base b_start st' ∧
          actKeys st' ⊆ bg ∪ escNodes res ∧
          (∀ ed, res = some ed → EscOk U_base st' G start_x ed) := by
      intro fuel
      induction fuel using Nat.strong_induction_on with
      | _ fuel ihf =>
        intro st stack esc hfuel hli
        cases stack with
        | nil =>
          exact ⟨st, esc, Extends.refl st, hli.round, by simpa using hli.act_sub,
            fun ed hed => (hli.modeB ed hed).1⟩
        | cons v rest =>
          obtain ⟨hvU, _, hGv, _⟩ := hli.nodes_ok v List.mem_cons_self
          have hact_card_lt : (actKeys st).card < exploreK0 S :=
            lt_of_le_of_lt (Finset.card_le_card hli.act_sub)
              (lt_of_le_of_lt (card_act_lt_of_loopInv hGcard hbg hli)
                (by have := bgBudget_add_five_lt S m; omega))
          have hstep : ∃ (st' : EState S q (exploreK0 S) D)
              (stack' : List (Fin S.keyArity → α)) (esc' : Option (EscData S α)),
              Extends st st' ∧ loopFuel st' stack' < loopFuel st (v :: rest) ∧
              LoopInv U_base bg b_start G start_x st' stack' esc' := by
            have hcard_th := card_threats_le_two htwd D st.U (chosenFact st hvU)
            by_cases hth0 : (threats S q D st.U (chosenFact st hvU)).card = 0
            · exact step_deg0 hli hvU hth0
            · by_cases hth1 : (threats S q D st.U (chosenFact st hvU)).card = 1
              · exact step_deg1 htwd hnt hli hact_card_lt hvU hth1
              · have hth2 : (threats S q D st.U (chosenFact st hvU)).card = 2 := by omega
                obtain ⟨κL, κR, d_f, f_f, hL_th, hR_th, hLR, hdB, hfB, hdv, hvf, hth_eq⟩ :=
                  threats_card_two_witness htwd D st.U (chosenFact st hvU) hth2
                by_cases hboth : G ⊆ keyOfKey κL ∧ G ⊆ keyOfKey κR
                · have hG_sub_gv := sub_gKey_of_sub_all G (keyOfKey κL) (keyOfKey v)
                    (keyOfKey κR) hboth.1 hGv hboth.2
                  by_cases hgvG : gKey (keyOfKey κL) (keyOfKey v) (keyOfKey κR) = G
                  · exact step_deg2_charge hli hact_card_lt hvU hL_th hR_th hdB hfB hdv hvf
                      hth_eq hboth hgvG
                  · exact step_deg2_unwind htwd hnt ihm hGcard hGm hbg hli hact_card_lt hvU hL_th
                      hR_th hLR hdB hfB hdv hvf hth_eq
                      (Finset.ssubset_iff_subset_ne.mpr ⟨hG_sub_gv, Ne.symm hgvG⟩)
                · exact step_deg2_escape htwd hnt hGcard hbg hli hact_card_lt hvU hL_th hR_th hLR
                    hdB hfB hdv hvf hth_eq hboth
          obtain ⟨st1, stack1, esc1, hext1, hlt1, hli1⟩ := hstep
          obtain ⟨st2, res, hext2, hinv2, hact2, hres⟩ :=
            ihf (loopFuel st1 stack1) (hfuel ▸ hlt1) st1 stack1 esc1 rfl hli1
          exact ⟨st2, res, hext1.trans hext2, hinv2, hact2, hres⟩
    have hli0 : LoopInv U_base bg b_start G start_x st0 [start_x] none := by
      refine ⟨hinv0, List.nodup_singleton start_x, ?_, by simp, ?_,
        fun _ => List.isChain_singleton start_x, by simp⟩
      · intro u hu
        simp only [List.mem_singleton] at hu
        subst hu
        exact ⟨hx0, hx0_not, hGx0, mem_ancPath_self st0 hx0⟩
      · intro x hx
        have h1 := hact0 hx
        simp only [Finset.mem_insert] at h1
        simp only [escNodes_none, Finset.union_empty, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert]
        rcases h1 with rfl | hbgx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hbgx
    exact hloop _ st0 [start_x] none rfl hli0

end Papers.arxiv_2309_12059.NoTripathInternal
