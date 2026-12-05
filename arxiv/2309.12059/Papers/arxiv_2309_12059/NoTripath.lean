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

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.Complexity
public import Papers.arxiv_2309_12059.TripathBase
import Papers.arxiv_2309_12059.NoTripathState
import Papers.arxiv_2309_12059.NoTripathInv
import Papers.arxiv_2309_12059.NoTripathDrain
import Mathlib.Data.Finset.Card

/-!
# Tripath-free databases and the greedy fixpoint algorithm `Cert_k`

This file formalizes Section 8 (`main.tex:832-930`) of Padmanabha, Segoufin, and Sirangelo
(`arXiv:2309.12059`): for any two-way deterministic query `q` and any database `D` containing no
tripath of `q`, the greedy fixpoint algorithm `Cert_k` with `k = 2^(2κ + 1) + κ - 1` computes
`Certain q D` exactly.

## Main results

* `lem_k_minimal_literal_false`: disproof of the literal parameter bound `k ≥ κ` and `|K| ≤ k` in
  `Lemma 8.3` (`lem-k-minimal`, `main.tex:865-875`) at `l = 1`, `k = κ = 1`.
* `lem_k_minimal`: repaired `Lemma 8.3` (`lem-k-minimal`) with `k = S.certBound` and
  `|K| ≤ S.kappa`.
* `lemma_k_minimal_or_tripath` (`Proposition 8.2` / `lemma-k minimal or tripath`): if `q` is
  `TwoWayDet` and `¬ContainsTripath q D`, then `Certain q D ↔ CertK q S.certBound D`.
* `corollary_no_tripath_implies_cqk` (`Theorem 8.1` / `corollary-no tripath implies cqk`): if `q`
  is `TwoWayDet` and `¬AdmitsTripath q`, then `CertainLang q ∈ P (encDB S.arity)`.
-/

public section

namespace Papers.arxiv_2309_12059

open Cslib.Complexity
open NoTripathInternal

/-! ### Disproof of the literal `k ≥ κ`, `|K| ≤ k` bound in `Lemma 8.3` -/

/-- Disproof of the literal statement of `Lemma 8.3` (`lem-k-minimal`, `main.tex:865-875`) when
`k = κ` and `|K| ≤ k`: for `S = [2, 1]` (`κ = 1`, `k = 1`) and the `TwoWayDet` query
`q = R(x; y) ∧ R(y; x)` on the two-fact database `D = {R(0; 1), R(1; 0)}`, `D` contains no
tripath, `r = D` is the unique repair with `r ⊨ q{a, b}`, `K = {a}` satisfies `rkey(a, r) ⊆ K`
and `|K| = 1 ≤ k`, yet `K ∉ Δ_1(q, D)` and no repair `r' ⊇ K` has `q(r') ⊂ q(r)`. -/
theorem lem_k_minimal_literal_false :
    ∃ (S : Schema) (q : Query S) (D r K : Database ℕ S.arity) (a b : Fact ℕ S.arity),
      TwoWayDet q ∧ ¬ContainsTripath q D ∧
      IsRepair S D r ∧ a ∈ r ∧ b ∈ r ∧ MatchesUnord q a b ∧
      K ⊆ r ∧ rkey S a r ⊆ K ∧ K.card ≤ S.kappa ∧
      ¬DeltaK q S.kappa D K ∧
      ¬∃ r', IsRepair S D r' ∧ K ⊆ r' ∧ Solutions q r' ⊂ Solutions q r := by
  let S : Schema := ⟨2, 1, by decide, by decide⟩
  let q : Query S := ⟨![0, 1], ![1, 0]⟩
  let a : Fact ℕ S.arity := ![0, 1]
  let b : Fact ℕ S.arity := ![1, 0]
  let D : Database ℕ S.arity := {a, b}
  let K : Database ℕ S.arity := {a}
  have hmatch_iff : ∀ u v : Fact ℕ S.arity,
      MatchesPair q u v ↔ u 0 = v 1 ∧ u 1 = v 0 := by
    intro u v
    constructor
    · rintro ⟨μ, hA, hB⟩
      exact ⟨(hA 0).symm.trans (hB 1), (hA 1).symm.trans (hB 0)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨fun n => if n = 0 then u 0 else u 1, fun i => ?_, fun i => ?_⟩
      · fin_cases i <;> simp [q]
      · fin_cases i <;> simp [q, h0, h1]
  have htwd : TwoWayDet q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h0 : (0 : ℕ) ∈ key S q.atomA :=
        Finset.mem_image.mpr ⟨(0 : Fin S.keyArity), Finset.mem_univ _, rfl⟩
      rcases Finset.mem_image.mp (h h0) with ⟨i, -, hi⟩
      fin_cases i
      simp [bkey_apply, q] at hi
    · intro h
      have h1 : (1 : ℕ) ∈ key S q.atomB :=
        Finset.mem_image.mpr ⟨(0 : Fin S.keyArity), Finset.mem_univ _, rfl⟩
      rcases Finset.mem_image.mp (h h1) with ⟨i, -, hi⟩
      fin_cases i
      simp [bkey_apply, q] at hi
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
      fin_cases i
      exact Finset.mem_image.mpr ⟨(1 : Fin S.arity), Finset.mem_univ _, rfl⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
      fin_cases i
      exact Finset.mem_image.mpr ⟨(1 : Fin S.arity), Finset.mem_univ _, rfl⟩
  have hnt : ¬ContainsTripath q D := by
    rintro ⟨T, -⟩
    have hbr := T.isBranching_center
    have hde := (hmatch_iff T.d T.e).mp hbr.1
    have hef := (hmatch_iff T.e T.f).mp hbr.2.1
    apply hbr.2.2.2.2
    funext i
    fin_cases i
    change T.d 0 = T.f 0
    exact hde.1.trans hef.2
  have hconD : Consistent S D := by
    intro x hx y hy hxy
    have h0 : x 0 = y 0 := congrFun hxy (0 : Fin S.keyArity)
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · simp [a, b] at h0
    · simp [a, b] at h0
    · rfl
  have hrD : IsRepair S D D := by
    rw [isRepair_iff]
    exact ⟨Finset.Subset.rfl, hconD, fun x hx => ⟨x, hx, KeyEq.refl x⟩⟩
  have hno_self : ∀ x ∈ D, ¬MatchesPair q x x := by
    intro x hx hm
    have h := (hmatch_iff x x).mp hm
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [a, b] at h
  have hdelta_empty : ∀ M, ¬DeltaK q S.kappa D M := by
    intro M hM
    induction hM with
    | base hK hsat =>
      rcases hsat with ⟨x, hx, y, hy, hm⟩
      have hcard : ({x, y} : Finset _).card ≤ 1 :=
        (Finset.card_le_card (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)).trans hK.2.1
      have hxy : x = y := by
        by_contra hne
        rw [Finset.card_pair hne] at hcard
        omega
      subst hxy
      exact hno_self x (hK.1 hx) hm
    | step κ _ _ hκ _ _ ih =>
      rcases Finset.mem_image.mp hκ with ⟨u, huD, rfl⟩
      exact ih u (Finset.mem_filter.mpr ⟨huD, KeyEq.refl u⟩)
  refine ⟨S, q, D, D, K, a, b, htwd, hnt, hrD, ?_, ?_, ?_, ?_, ?_, ?_, hdelta_empty K, ?_⟩
  · exact Finset.mem_insert_self a {b}
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  · exact Or.inl ((hmatch_iff a b).mpr ⟨rfl, rfl⟩)
  · intro x hx
    simp only [K, Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_insert_self a {b}
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxD, hsub⟩
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hxD
    rcases hxD with rfl | rfl
    · exact Finset.mem_singleton_self a
    · exfalso
      have h1 : (1 : ℕ) ∈ key S b :=
        Finset.mem_image.mpr ⟨(0 : Fin S.keyArity), Finset.mem_univ _, rfl⟩
      rcases Finset.mem_image.mp (hsub h1) with ⟨i, -, hi⟩
      fin_cases i
      simp [bkey_apply, a] at hi
  · simp [K, Schema.kappa_eq_pow, S]
  · rintro ⟨r', hr', -, hss⟩
    have hr'eq : r' = D := (hr'.2.2 D (isRepair_iff.mp hr').1 Finset.Subset.rfl hconD).symm
    subst hr'eq
    exact hss.2 Finset.Subset.rfl

/-! ### Key-arity 1 and general-arity completeness on tripath-free databases -/

section Completeness

variable {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}

private theorem keyOfKey_sub_iff_eq_of_one (h1 : S.keyArity = 1)
    (κ₁ κ₂ : Fin S.keyArity → α) :
    keyOfKey κ₁ ⊆ keyOfKey κ₂ ↔ κ₁ = κ₂ := by
  constructor
  · intro hsub
    funext i
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi0
    have hmem : κ₁ ⟨0, by omega⟩ ∈ keyOfKey κ₂ :=
      hsub (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
    rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hj0
    exact hj.symm
  · rintro rfl; exact Finset.Subset.rfl

private theorem not_certain_of_not_certK_keyArity_one
    (htwd : TwoWayDet q) (h1 : S.keyArity = 1) {D : Database α S.arity}
    (hnt : ¬ContainsTripath q D) (hnc : ¬CertK q 7 D) :
    ¬Certain q D := by
  classical
  have hdrain_chain : ∀ (n : ℕ) (U_base : Finset (Fin S.keyArity → α))
      (b_start : Fin S.keyArity → α) (st : EState S q 7 D) (cur : Fin S.keyArity → α),
      (blockKeys S D \ st.U).card = n → RoundInv U_base b_start st →
      cur ∈ st.U → cur ∉ U_base → actKeys st ⊆ {b_start, cur} →
      ∃ st' : EState S q 7 D, Extends st st' ∧ RoundInv U_base b_start st' ∧
        actKeys st' ⊆ {b_start} := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro U_base b_start st cur hn hinv hcur hcur_not hact
      have hcard_le := card_threats_le_two htwd D st.U (chosenFact st hcur)
      by_cases h0 : (threats S q D st.U (chosenFact st hcur)).card = 0
      · refine ⟨st, Extends.refl st, hinv, ?_⟩
        intro x hx
        have hmem := hact hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl
        · rfl
        · exact False.elim (not_mem_actKeys_of_threats_empty st hcur (Finset.card_eq_zero.mp h0) hx)
      · by_cases h2 : (threats S q D st.U (chosenFact st hcur)).card = 2
        · exfalso
          obtain ⟨κL, κR, d, f, hL_th, hR_th, hLR, hdB, hfB, hdx, hxf, -⟩ :=
            threats_card_two_witness htwd D st.U (chosenFact st hcur) h2
          have hL_D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL_th).1).1
          have hL_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL_th).1).2
          have hR_D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR_th).1).1
          have hR_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR_th).1).2
          have hcard1 : (actKeys st).card < 7 :=
            lt_of_le_of_lt (Finset.card_le_card hact)
              (lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp))
          obtain ⟨st1, hext1, hU1, hpar1, hact1⟩ := exists_stepVisit st hL_D hL_not hcard1
            (some (cur, d)) (fun p b hp => by
              simp only [Option.some.injEq, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩; exact ⟨hcur, hdB, Or.inr hdx⟩)
          have hinv1 := hinv.stepChild hext1 hU1 hpar1 hcur hcur_not
          have hR_not1 : κR ∉ st1.U := by rw [hU1]; simp [hLR.symm, hR_not]
          have hcard2 : (actKeys st1).card < 7 := by
            have := Finset.card_le_card (hact1.trans (Finset.insert_subset_insert κL hact))
            have := Finset.card_insert_le κL {b_start, cur}
            have := Finset.card_insert_le b_start {cur}
            simp at this; omega
          obtain ⟨st2, hext2, hU2, hpar2, -⟩ := exists_stepVisit st1 hR_D hR_not1 hcard2
            (some (cur, f)) (fun p b hp => by
              simp only [Option.some.injEq, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩
              exact ⟨hext1.U_sub hcur, hfB, by rw [hext1.chosenFact_eq hcur]; exact Or.inl hxf⟩)
          have hinv2 := hinv1.stepChild hext2 hU2 hpar2 (hext1.U_sub hcur) hcur_not
          have hL2 : κL ∈ st2.U := hext2.U_sub (hU1 ▸ Finset.mem_insert_self _ _)
          have hR2 : κR ∈ st2.U := hU2 ▸ Finset.mem_insert_self _ _
          have hcur_ne_L : κL ≠ cur := fun h => hL_not (h ▸ hcur)
          have hcur_ne_R : κR ≠ cur := fun h => hR_not (h ▸ hcur)
          have hg_eq : gKey (keyOfKey κL) (keyOfKey cur) (keyOfKey κR) = keyOfKey cur := by
            unfold gKey
            have h1' : ¬(keyOfKey κL ⊆ keyOfKey cur) := by
              rw [keyOfKey_sub_iff_eq_of_one h1]; exact hcur_ne_L
            have h2' : ¬(keyOfKey κR ⊆ keyOfKey cur) := by
              rw [keyOfKey_sub_iff_eq_of_one h1]; exact hcur_ne_R
            simp [h1', h2']
          exact false_of_branch_escapes htwd hnt st2 hinv2
            (hext2.U_sub (hext1.U_sub hcur)) hL2 hR2 hL2 hR2 hcur_not
            (fun h => hL_not (hinv.base_sub h)) (fun h => hR_not (hinv.base_sub h))
            ((hext2.parent_eq κL (hU1 ▸ Finset.mem_insert_self _ _)).trans hpar1) hpar2 hLR
            (mem_ancPath_self st2 hL2) (mem_ancPath_self st2 hR2) (G' := keyOfKey cur)
            (by rw [hg_eq])
            (by rw [keyOfKey_sub_iff_eq_of_one h1]; exact hcur_ne_L.symm)
            (by rw [keyOfKey_sub_iff_eq_of_one h1]; exact hcur_ne_R.symm)
        · have h1c : (threats S q D st.U (chosenFact st hcur)).card = 1 := by omega
          rcases Finset.card_eq_one.mp h1c with ⟨bk, hbk_eq⟩
          have hbk_th : bk ∈ threats S q D st.U (chosenFact st hcur) := by rw [hbk_eq]; simp
          rcases Finset.mem_filter.mp hbk_th with ⟨hbk_diff, b, hbB, hmatch⟩
          rcases Finset.mem_sdiff.mp hbk_diff with ⟨hbk_D, hbk_not⟩
          have hcard1 : (actKeys st).card < 7 :=
            lt_of_le_of_lt (Finset.card_le_card hact)
              (lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp))
          obtain ⟨st1, hext1, hU1, hpar1, hact1⟩ := exists_stepVisit st hbk_D hbk_not hcard1
            (some (cur, b)) (fun p b' hp => by
              simp only [Option.some.injEq, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩; exact ⟨hcur, hbB, hmatch⟩)
          have hinv1 := hinv.stepChild hext1 hU1 hpar1 hcur hcur_not
          have hcur_dead : threats S q D st1.U (chosenFact st1 (hext1.U_sub hcur)) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro κ hκ
            have hκ0 : κ ∈ threats S q D st.U (chosenFact st hcur) := by
              rw [hext1.chosenFact_eq hcur] at hκ; exact hext1.threats_sub _ hκ
            rw [hbk_eq, Finset.mem_singleton] at hκ0
            subst hκ0
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκ).1).2
              (hU1 ▸ Finset.mem_insert_self _ _)
          have hact1_sub : actKeys st1 ⊆ {b_start, bk} := by
            intro x hx
            rcases Finset.mem_insert.mp (hact1 hx) with rfl | hx0
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · rcases Finset.mem_insert.mp (hact hx0) with rfl | hxc
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton] at hxc; subst hxc
                exact False.elim (not_mem_actKeys_of_threats_empty st1 (hext1.U_sub hcur)
                  hcur_dead hx)
          have hlt := hn ▸ card_sdiff_lt_of_mem hext1 hbk_D hbk_not
            (hU1 ▸ Finset.mem_insert_self _ _)
          obtain ⟨st2, hext2, hinv2, hact2⟩ := ih _ hlt U_base b_start st1 bk rfl hinv1
            (hU1 ▸ Finset.mem_insert_self _ _) (fun h => hbk_not (hinv.base_sub h)) hact1_sub
          exact ⟨st2, hext1.trans hext2, hinv2, hact2⟩
  have houter : ∀ (n : ℕ) (st : EState S q 7 D),
      (blockKeys S D \ st.U).card = n → actKeys st = ∅ →
      ∃ st' : EState S q 7 D, Extends st st' ∧ st'.U = blockKeys S D := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro st hn hact0
      by_cases hrem : (blockKeys S D \ st.U).Nonempty
      · obtain ⟨b_start, hb_diff⟩ := hrem
        rcases Finset.mem_sdiff.mp hb_diff with ⟨hb_D, hb_not⟩
        have hcard0 : (actKeys st).card < 7 := by rw [hact0]; simp
        obtain ⟨st1, hext1, hU1, hpar1, hact1⟩ :=
          exists_stepVisit st hb_D hb_not hcard0 none (by simp)
        have hact1_sub : actKeys st1 ⊆ {b_start} := by simpa [hact0] using hact1
        have hinv1 : RoundInv st1.U b_start st1 := by
          refine ⟨Finset.Subset.rfl, fun κ _ hκU hsub => ?_, fun _ h _ => h,
            fun _ h hnot => absurd h hnot⟩
          have hκeq := (keyOfKey_sub_iff_eq_of_one h1 κ b_start).mp hsub
          subst hκeq; exact hκU (hU1 ▸ Finset.mem_insert_self _ _)
        have hdrain_root : ∀ (m : ℕ) (st_r : EState S q 7 D),
            (blockKeys S D \ st_r.U).card = m → Extends st1 st_r →
            RoundInv st1.U b_start st_r → actKeys st_r ⊆ {b_start} →
            ∃ st2 : EState S q 7 D, Extends st_r st2 ∧ actKeys st2 = ∅ := by
          intro m
          induction m using Nat.strong_induction_on with
          | _ m ihm =>
            intro st_r hm hext_r hinv_r hact_r
            have hb_r : b_start ∈ st_r.U := hext_r.U_sub (hU1 ▸ Finset.mem_insert_self _ _)
            by_cases hth : (threats S q D st_r.U (chosenFact st_r hb_r)).Nonempty
            · obtain ⟨u, hu_th⟩ := hth
              rcases Finset.mem_filter.mp hu_th with ⟨hu_diff, b, hbB, hmatch⟩
              rcases Finset.mem_sdiff.mp hu_diff with ⟨hu_D, hu_not⟩
              have hcard_r : (actKeys st_r).card < 7 :=
                lt_of_le_of_lt (Finset.card_le_card hact_r) (by simp)
              obtain ⟨st_u, hext_u, hU_u, hpar_u, hact_u⟩ :=
                exists_stepVisit st_r hu_D hu_not hcard_r (some (b_start, b)) (fun p b' hp => by
                  simp only [Option.some.injEq, Prod.mk.injEq] at hp
                  rcases hp with ⟨rfl, rfl⟩; exact ⟨hb_r, hbB, hmatch⟩)
              have hinv_u := hinv_r.stepRootChild hext_u hU_u hpar_u hb_r
                ((hext_r.parent_eq b_start (hU1 ▸ Finset.mem_insert_self _ _)).trans hpar1)
                Finset.Subset.rfl
              have hact_u_sub : actKeys st_u ⊆ {b_start, u} := by
                intro x hx
                rcases Finset.mem_insert.mp (hact_u hx) with rfl | hx'
                · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                · exact (Finset.mem_singleton.mp (hact_r hx')).symm ▸ Finset.mem_insert_self _ _
              obtain ⟨st_d, hext_d, hinv_d, hact_d⟩ := hdrain_chain _ st1.U b_start st_u u rfl
                hinv_u (hU_u ▸ Finset.mem_insert_self _ _)
                (fun h => hu_not (hinv_r.base_sub h)) hact_u_sub
              have hlt_m : (blockKeys S D \ st_d.U).card < m := by
                have := card_sdiff_lt_of_mem hext_u hu_D hu_not (hU_u ▸ Finset.mem_insert_self _ _)
                have := card_sdiff_le hext_d; omega
              obtain ⟨st_f, hext_f, hact_f⟩ := ihm _ hlt_m st_d rfl
                (hext_r.trans (hext_u.trans hext_d)) hinv_d hact_d
              exact ⟨st_f, hext_u.trans (hext_d.trans hext_f), hact_f⟩
            · refine ⟨st_r, Extends.refl st_r, ?_⟩
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              have hxb := Finset.mem_singleton.mp (hact_r hx)
              subst hxb; exact hth ((mem_actKeys_iff st_r hb_r).mp hx)
        obtain ⟨st2, hext2, hact2⟩ := hdrain_root _ st1 rfl (Extends.refl st1) hinv1 hact1_sub
        have hlt_n : (blockKeys S D \ st2.U).card < n := by
          have := card_sdiff_lt_of_mem hext1 hb_D hb_not (hU1 ▸ Finset.mem_insert_self _ _)
          have := card_sdiff_le hext2; omega
        obtain ⟨st3, hext3, hU3⟩ := ih _ hlt_n st2 rfl hact2
        exact ⟨st3, hext1.trans (hext2.trans hext3), hU3⟩
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
        exact ⟨st, Extends.refl st, Finset.Subset.antisymm st.U_sub hrem⟩
  obtain ⟨stF, -, hUF⟩ := houter _ (initEState hnc) rfl (actKeys_initEState hnc)
  intro hcert
  apply stF.P_nosat
  apply hcert stF.P
  rw [isRepair_iff]
  refine ⟨stF.P_sub, stF.P_con, fun x hx => ?_⟩
  have hmem : bkey S x ∈ stF.U := hUF ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
  obtain ⟨a, haP, hab⟩ := exists_fact_of_mem_U stF hmem
  exact ⟨a, haP, hab.symm⟩

private theorem kappa_lt_exploreK0 (S : Schema) : S.kappa < exploreK0 S := by
  have h := bgBudget_add_five_lt S S.keyArity
  unfold bgBudget at h
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at h
  omega

private theorem not_certain_of_not_certK_ge_two
    (htwd : TwoWayDet q) {D : Database α S.arity}
    (hnt : ¬ContainsTripath q D) (hnc : ¬CertK q (exploreK0 S) D) :
    ¬Certain q D := by
  classical
  have houter : ∀ (n : ℕ) (st : EState S q (exploreK0 S) D),
      (blockKeys S D \ st.U).card = n → actKeys st = ∅ →
      ∃ st' : EState S q (exploreK0 S) D, Extends st st' ∧ st'.U = blockKeys S D := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro st hn hact0
      by_cases hrem : (blockKeys S D \ st.U).Nonempty
      · obtain ⟨b_start, hb_diff⟩ := hrem
        rcases Finset.mem_sdiff.mp hb_diff with ⟨hb_D, hb_not⟩
        let R0 := (blockKeys S D \ st.U).filter fun κ => keyOfKey κ ⊆ keyOfKey b_start
        have hR0_card : R0.card ≤ S.kappa :=
          card_filter_keyOfKey_subset_le (blockKeys S D \ st.U) (keyOfKey b_start)
            (card_keyOfKey_le b_start)
        have hb_R0 : b_start ∈ R0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_D, hb_not⟩, Finset.Subset.rfl⟩
        have hvis_R0 : ∀ (l : List (Fin S.keyArity → α)) (st_a : EState S q (exploreK0 S) D),
            (∀ κ ∈ l, κ ∈ R0) → Extends st st_a → st_a.U ⊆ st.U ∪ R0 → actKeys st_a ⊆ R0 →
            (∀ κ ∈ st_a.U, κ ∈ R0 → st_a.parent κ = none) →
            ∃ st_b : EState S q (exploreK0 S) D,
              Extends st_a st_b ∧ st_b.U ⊆ st.U ∪ R0 ∧ (∀ κ ∈ l, κ ∈ st_b.U) ∧
              actKeys st_b ⊆ R0 ∧ (∀ κ ∈ st_b.U, κ ∈ R0 → st_b.parent κ = none) := by
          intro l
          induction l with
          | nil =>
            intro st_a _ _ hsub hact hpar
            exact ⟨st_a, Extends.refl st_a, hsub, by simp, hact, hpar⟩
          | cons κ rest ihl =>
            intro st_a hl hext_a hsub hact hpar
            have hκR0 : κ ∈ R0 := hl κ List.mem_cons_self
            by_cases hκa : κ ∈ st_a.U
            · obtain ⟨st_b, hext_b, hsub_b, hmem_b, hact_b, hpar_b⟩ :=
                ihl st_a (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hext_a hsub hact hpar
              exact ⟨st_b, hext_b, hsub_b, fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hext_b.U_sub hκa
                · exact hmem_b x hx', hact_b, hpar_b⟩
            · have hκD : κ ∈ blockKeys S D :=
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκR0).1).1
              have hcard_a : (actKeys st_a).card < exploreK0 S :=
                lt_of_le_of_lt ((Finset.card_le_card hact).trans hR0_card) (kappa_lt_exploreK0 S)
              obtain ⟨st_a1, hext1, hU1, hpar1, hact1⟩ :=
                exists_stepVisit st_a hκD hκa hcard_a none (by simp)
              have hsub1 : st_a1.U ⊆ st.U ∪ R0 := by
                rw [hU1]; exact Finset.insert_subset (Finset.mem_union_right _ hκR0) hsub
              have hact1_sub : actKeys st_a1 ⊆ R0 := hact1.trans (Finset.insert_subset hκR0 hact)
              have hpar1_all : ∀ x ∈ st_a1.U, x ∈ R0 → st_a1.parent x = none := by
                intro x hx hxR
                rw [hU1] at hx
                rcases Finset.mem_insert.mp hx with rfl | hxa
                · exact hpar1
                · exact (hext1.parent_eq x hxa).trans (hpar x hxa hxR)
              obtain ⟨st_b, hext_b, hsub_b, hmem_b, hact_b, hpar_b⟩ :=
                ihl st_a1 (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                  (hext_a.trans hext1) hsub1 hact1_sub hpar1_all
              exact ⟨st_b, hext1.trans hext_b, hsub_b, fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hext_b.U_sub (hU1 ▸ Finset.mem_insert_self _ _)
                · exact hmem_b x hx', hact_b, hpar_b⟩
        obtain ⟨st1, hext1, _, hR0_in1, hact1, hpar1⟩ := hvis_R0 R0.toList st
          (fun _ h => Finset.mem_toList.mp h) (Extends.refl st) Finset.subset_union_left
          (by simp [hact0]) (fun κ hκ hκR0 =>
            absurd hκ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hκR0).1).2)
        have hR0_sub1 : R0 ⊆ st1.U := fun κ hκ => hR0_in1 κ (Finset.mem_toList.mpr hκ)
        have hinv1 : RoundInv st1.U b_start st1 := by
          refine ⟨Finset.Subset.rfl, fun κ hκD hκU hsub => ?_, fun _ h _ => h,
            fun _ h hnot => absurd h hnot⟩
          have hκ_not : κ ∉ st.U := fun h => hκU (hext1.U_sub h)
          exact hκU (hR0_sub1 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hκD, hκ_not⟩, hsub⟩))
        have hdrain_R0 : ∀ (m : ℕ) (st_r : EState S q (exploreK0 S) D),
            (blockKeys S D \ st_r.U).card = m → Extends st1 st_r →
            RoundInv st1.U b_start st_r → actKeys st_r ⊆ R0 →
            ∃ st2 : EState S q (exploreK0 S) D, Extends st_r st2 ∧ actKeys st2 = ∅ := by
          intro m
          induction m using Nat.strong_induction_on with
          | _ m ihm =>
            intro st_r hm hext_r hinv_r hact_r
            by_cases hact_ne : (actKeys st_r).Nonempty
            · obtain ⟨r, hr_act⟩ := hact_ne
              have hr_R0 : r ∈ R0 := hact_r hr_act
              have hr_U1 : r ∈ st1.U := hR0_sub1 hr_R0
              have hr_Ur : r ∈ st_r.U := hext_r.U_sub hr_U1
              obtain ⟨u, hu_th⟩ := (mem_actKeys_iff st_r hr_Ur).mp hr_act
              rcases Finset.mem_filter.mp hu_th with ⟨hu_diff, b, hbB, hmatch⟩
              rcases Finset.mem_sdiff.mp hu_diff with ⟨hu_D, hu_not⟩
              have hcard_r : (actKeys st_r).card < exploreK0 S :=
                lt_of_le_of_lt ((Finset.card_le_card hact_r).trans hR0_card) (kappa_lt_exploreK0 S)
              obtain ⟨st_u, hext_u, hU_u, hpar_u, hact_u⟩ :=
                exists_stepVisit st_r hu_D hu_not hcard_r (some (r, b)) (fun p b' hp => by
                  simp only [Option.some.injEq, Prod.mk.injEq] at hp
                  rcases hp with ⟨rfl, rfl⟩; exact ⟨hr_Ur, hbB, hmatch⟩)
              have hinv_u := hinv_r.stepRootChild hext_u hU_u hpar_u hr_Ur
                ((hext_r.parent_eq r hr_U1).trans (hpar1 r hr_U1 hr_R0))
                (Finset.mem_filter.mp hr_R0).2
              have hact_u_sub : actKeys st_u ⊆ insert u R0 :=
                hact_u.trans (Finset.insert_subset_insert u hact_r)
              obtain ⟨st_d, res_d, hext_d, hinv_d, hact_d, hres_d⟩ :=
                exists_drain_inside htwd hnt st1.U b_start S.keyArity ∅ (by simp) (by simp) R0
                  st_u u (by simpa [bgBudget] using hR0_card) hinv_u
                  (hU_u ▸ Finset.mem_insert_self _ _) (fun h => hu_not (hinv_r.base_sub h))
                  (Finset.empty_subset _) hact_u_sub
              have hres_none : res_d = none := by
                cases hres_eq : res_d with
                | none => rfl
                | some ed => exact False.elim ((hres_d ed hres_eq).z_esc (Finset.empty_subset _))
              subst hres_none
              have hlt_m : (blockKeys S D \ st_d.U).card < m := by
                have := card_sdiff_lt_of_mem hext_u hu_D hu_not (hU_u ▸ Finset.mem_insert_self _ _)
                have := card_sdiff_le hext_d; omega
              obtain ⟨st_f, hext_f, hact_f⟩ := ihm _ hlt_m st_d rfl
                (hext_r.trans (hext_u.trans hext_d)) hinv_d (by simpa [escNodes] using hact_d)
              exact ⟨st_f, hext_u.trans (hext_d.trans hext_f), hact_f⟩
            · exact ⟨st_r, Extends.refl st_r, Finset.not_nonempty_iff_eq_empty.mp hact_ne⟩
        obtain ⟨st2, hext2, hact2⟩ := hdrain_R0 _ st1 rfl (Extends.refl st1) hinv1 hact1
        have hlt_n : (blockKeys S D \ st2.U).card < n := by
          have := card_sdiff_lt_of_mem hext1 hb_D hb_not (hR0_sub1 hb_R0)
          have := card_sdiff_le hext2; omega
        obtain ⟨st3, hext3, hU3⟩ := ih _ hlt_n st2 rfl hact2
        exact ⟨st3, hext1.trans (hext2.trans hext3), hU3⟩
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
        exact ⟨st, Extends.refl st, Finset.Subset.antisymm st.U_sub hrem⟩
  obtain ⟨stF, -, hUF⟩ := houter _ (initEState hnc) rfl (actKeys_initEState hnc)
  intro hcert
  apply stF.P_nosat
  apply hcert stF.P
  rw [isRepair_iff]
  refine ⟨stF.P_sub, stF.P_con, fun x hx => ?_⟩
  have hmem : bkey S x ∈ stF.U := hUF ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
  obtain ⟨a, haP, hab⟩ := exists_fact_of_mem_U stF hmem
  exact ⟨a, haP, hab.symm⟩

private theorem not_certain_of_not_certK_no_tripath
    (htwd : TwoWayDet q) {D : Database α S.arity}
    (hnt : ¬ContainsTripath q D) (hnc : ¬CertK q (2 ^ (2 * S.kappa + 1) - 1) D) :
    ¬Certain q D := by
  have hpos : 0 < S.keyArity := twoWayDet_keyArity_pos htwd
  by_cases h1 : S.keyArity = 1
  · have hk1 : 2 ^ (2 * S.kappa + 1) - 1 = 7 := by simp [Schema.kappa_eq_pow, h1]
    exact not_certain_of_not_certK_keyArity_one htwd h1 hnt (hk1 ▸ hnc)
  · have h2 : 2 ≤ S.keyArity := by omega
    have hnc0 : ¬CertK q (exploreK0 S) D := fun hc =>
      hnc (DeltaK.mono_k (exploreK0_le_pow_sub_one h2) hc)
    exact not_certain_of_not_certK_ge_two htwd hnt hnc0

/-! ### Frozen-block lifting (`Lemma 8.3`, `Proposition 8.2`, `Theorem 8.1`) -/

private def freezeDB (S : Schema) (D K : Database α S.arity) : Database α S.arity :=
  D.filter fun x => bkey S x ∉ K.image (bkey S) ∨ x ∈ K

private theorem freezeDB_subset (S : Schema) (D K : Database α S.arity) :
    freezeDB S D K ⊆ D :=
  Finset.filter_subset _ _

private theorem subset_freezeDB {S : Schema} {D K : Database α S.arity} (hKD : K ⊆ D) :
    K ⊆ freezeDB S D K :=
  fun _ hx => Finset.mem_filter.mpr ⟨hKD hx, Or.inr hx⟩

private theorem isRepair_freezeDB_iff {S : Schema} {D K r : Database α S.arity}
    (hKD : K ⊆ D) (hKcon : Consistent S K) :
    IsRepair S (freezeDB S D K) r ↔ IsRepair S D r ∧ K ⊆ r := by
  rw [isRepair_iff, isRepair_iff]
  constructor
  · rintro ⟨hrF, hrcon, hrcov⟩
    have hKr : K ⊆ r := by
      intro u hu
      obtain ⟨v, hvr, huv⟩ := hrcov u (subset_freezeDB hKD hu)
      rcases (Finset.mem_filter.mp (hrF hvr)).2 with hnot | hvK
      · exact False.elim (hnot (Finset.mem_image.mpr ⟨u, hu, huv⟩))
      · rwa [hKcon u hu v hvK huv]
    refine ⟨⟨hrF.trans (freezeDB_subset S D K), hrcon, fun x hx => ?_⟩, hKr⟩
    by_cases hmem : bkey S x ∈ K.image (bkey S)
    · rcases Finset.mem_image.mp hmem with ⟨u, huK, hux⟩
      exact ⟨u, hKr huK, hux.symm⟩
    · exact hrcov x (Finset.mem_filter.mpr ⟨hx, Or.inl hmem⟩)
  · rintro ⟨⟨hrD, hrcon, hrcov⟩, hKr⟩
    refine ⟨fun x hxr => Finset.mem_filter.mpr ⟨hrD hxr, ?_⟩, hrcon,
      fun x hx => hrcov x (freezeDB_subset S D K hx)⟩
    by_cases hmem : bkey S x ∈ K.image (bkey S)
    · rcases Finset.mem_image.mp hmem with ⟨u, huK, hux⟩
      right; rwa [hrcon x hxr u (hKr huK) hux.symm]
    · left; exact hmem

private theorem consistent_union_of_freezeDB {S : Schema} {D K M : Database α S.arity}
    (hKcon : Consistent S K) (hMF : M ⊆ freezeDB S D K) (hMcon : Consistent S M) :
    Consistent S (M ∪ K) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hxM | hxK <;> rcases Finset.mem_union.mp hy with hyM | hyK
  · exact hMcon x hxM y hyM hxy
  · rcases (Finset.mem_filter.mp (hMF hxM)).2 with hnot | hxK'
    · exact False.elim (hnot (Finset.mem_image.mpr ⟨y, hyK, hxy.symm⟩))
    · exact hKcon x hxK' y hyK hxy
  · rcases (Finset.mem_filter.mp (hMF hyM)).2 with hnot | hyK'
    · exact False.elim (hnot (Finset.mem_image.mpr ⟨x, hxK, hxy⟩))
    · exact hKcon x hxK y hyK' hxy
  · exact hKcon x hxK y hyK hxy

private theorem deltaK_lift_freezeDB {k₀ : ℕ} {D K M : Database α S.arity}
    (hKD : K ⊆ D) (hKcon : Consistent S K) (hM : DeltaK q k₀ (freezeDB S D K) M) :
    DeltaK q (k₀ + K.card) D (M ∪ K) := by
  induction hM with
  | @base M' hks hsat =>
    refine DeltaK.base ⟨Finset.union_subset (hks.1.trans (freezeDB_subset S D K)) hKD,
      (Finset.card_union_le M' K).trans (Nat.add_le_add_right hks.2.1 K.card),
      consistent_union_of_freezeDB hKcon hks.1 hks.2.2⟩ ?_
    rcases hsat with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, hab⟩
  | @step M' κ f hks hκ hsub _ ih =>
    have hM'K_ks : IsKSet S (k₀ + K.card) D (M' ∪ K) :=
      ⟨Finset.union_subset (hks.1.trans (freezeDB_subset S D K)) hKD,
       (Finset.card_union_le M' K).trans (Nat.add_le_add_right hks.2.1 K.card),
       consistent_union_of_freezeDB hKcon hks.1 hks.2.2⟩
    by_cases hκK : κ ∈ K.image (bkey S)
    · rcases Finset.mem_image.mp hκK with ⟨u, huK, rfl⟩
      have huB : u ∈ blockByKey S (freezeDB S D K) (bkey S u) :=
        Finset.mem_filter.mpr ⟨subset_freezeDB hKD huK, rfl⟩
      have hfu_sub : f u ∪ K ⊆ M' ∪ K := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxf | hxK
        · rcases Finset.mem_insert.mp (hsub u huB hxf) with rfl | hxM'
          · exact Finset.mem_union_right _ huK
          · exact Finset.mem_union_left _ hxM'
        · exact Finset.mem_union_right _ hxK
      exact DeltaK.mono_kSet (ih u huB) hfu_sub hM'K_ks
    · have hκD : κ ∈ blockKeys S D := Finset.image_subset_image (freezeDB_subset S D K) hκ
      have hblk_eq : blockByKey S D κ = blockByKey S (freezeDB S D K) κ := by
        ext u; simp only [mem_blockByKey_iff, freezeDB, Finset.mem_filter]
        exact ⟨fun ⟨huD, hbk⟩ => ⟨⟨huD, Or.inl (hbk ▸ hκK)⟩, hbk⟩,
          fun ⟨⟨huD, _⟩, hbk⟩ => ⟨huD, hbk⟩⟩
      refine DeltaK.step κ (fun u => f u ∪ K) hM'K_ks hκD (fun u hu => ?_) (fun u hu => ?_)
      · rw [hblk_eq] at hu
        intro x hx
        rcases Finset.mem_union.mp hx with hxf | hxK
        · rcases Finset.mem_insert.mp (hsub u hu hxf) with rfl | hxM'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hxM')
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hxK)
      · rw [hblk_eq] at hu; exact ih u hu

end Completeness

/-! ### Main Section 8 theorems (`Lemma 8.3`, `Proposition 8.2`, `Theorem 8.1`) -/

/-- Repaired `Lemma 8.3` (`lem-k-minimal`, `main.tex:865-875`): on any tripath-free database `D`
for a `TwoWayDet` query `q`, for any repair `r` satisfying `q{a, b}` and any subset `K ⊆ r` with
`|K| ≤ κ`, either `K ∈ Δ_k(q, D)` for `k = 2^(2κ + 1) + κ - 1`, or there exists a repair `r' ⊇ K`
with strictly fewer solutions (`q(r') ⊂ q(r)`). -/
theorem lem_k_minimal {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {D r K : Database α S.arity} {a b : Fact α S.arity}
    (hnt : ¬ContainsTripath q D)
    (hr : IsRepair S D r) (ha : a ∈ r) (hb : b ∈ r) (hab : MatchesUnord q a b)
    (hKr : K ⊆ r) (hKcard : K.card ≤ S.kappa) :
    DeltaK q S.certBound D K ∨
      ∃ r', IsRepair S D r' ∧ K ⊆ r' ∧ Solutions q r' ⊂ Solutions q r := by
  by_cases hdel : DeltaK q S.certBound D K
  · exact Or.inl hdel
  · right
    have hKD : K ⊆ D := hKr.trans (isRepair_iff.mp hr).1
    have hKcon : Consistent S K := fun x hx y hy =>
      (isRepair_iff.mp hr).2.1 x (hKr hx) y (hKr hy)
    let D' := freezeDB S D K
    have hnt' : ¬ContainsTripath q D' := fun ⟨T, hTD'⟩ =>
      hnt ⟨T, hTD'.trans (freezeDB_subset S D K)⟩
    have hnc' : ¬CertK q (2 ^ (2 * S.kappa + 1) - 1) D' := by
      intro hc
      have hlift := deltaK_lift_freezeDB hKD hKcon hc
      rw [Finset.empty_union] at hlift
      have hle : (2 ^ (2 * S.kappa + 1) - 1) + K.card ≤ S.certBound := by
        rw [Schema.certBound_eq_pow]
        have hpos : 1 ≤ 2 ^ (2 * S.kappa + 1) := Nat.one_le_pow _ _ (by omega)
        omega
      exact hdel (DeltaK.mono_k hle hlift)
    have hncert' := not_certain_of_not_certK_no_tripath htwd hnt' hnc'
    rw [certain_iff] at hncert'
    push Not at hncert'
    obtain ⟨r', hr', hnosat'⟩ := hncert'
    obtain ⟨hr'D, hKr'⟩ := (isRepair_freezeDB_iff hKD hKcon).mp hr'
    refine ⟨r', hr'D, hKr', ?_⟩
    have hsol0 : Solutions q r' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp', hpm⟩
      rcases Finset.mem_product.mp hp' with ⟨hp1, hp2⟩
      exact hnosat' ⟨p.1, hp1, p.2, hp2, hpm⟩
    rw [hsol0, Finset.ssubset_iff_of_subset (Finset.empty_subset _)]
    rcases hab with hab1 | hab2
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab1⟩,
        Finset.notMem_empty _⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hab2⟩,
        Finset.notMem_empty _⟩

/-- `Proposition 8.2` (`lemma-k minimal or tripath`, `main.tex:853-857`): if `q` is `TwoWayDet`
and `D` contains no tripath of `q`, then `Certain q D ↔ CertK q S.certBound D`. -/
theorem lemma_k_minimal_or_tripath {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {D : Database α S.arity} (hnt : ¬ContainsTripath q D) :
    Certain q D ↔ CertK q S.certBound D := by
  refine ⟨fun hcert => ?_, CertK.certain⟩
  by_contra hnc
  have hle : 2 ^ (2 * S.kappa + 1) - 1 ≤ S.certBound := by
    rw [Schema.certBound_eq_pow]
    have hpos : 1 ≤ 2 ^ (2 * S.kappa + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hnc0 : ¬CertK q (2 ^ (2 * S.kappa + 1) - 1) D :=
    fun hc => hnc (DeltaK.mono_k hle hc)
  exact not_certain_of_not_certK_no_tripath htwd hnt hnc0 hcert

/-- `Theorem 8.1` (`corollary-no tripath implies cqk`, `main.tex:842-845`): if `q` is `TwoWayDet`
and does not admit a tripath, then `CertainLang q ∈ P (encDB S.arity)`. -/
theorem corollary_no_tripath_implies_cqk {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (hnt : ¬AdmitsTripath q) :
    CertainLang q ∈ P (encDB S.arity) := by
  have heq : CertainLang q = CertKLang q S.certBound := by
    ext D
    exact lemma_k_minimal_or_tripath htwd fun ⟨T, _⟩ => hnt ⟨T⟩
  rw [heq]
  exact certK_mem_P q S.certBound

end Papers.arxiv_2309_12059
