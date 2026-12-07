module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danai Deligeorgaki, Daniel McGinnis, Andrés
   R. Vindas-Meléndez, "Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of
   Chain Forests", arXiv:2311.01640, https://arxiv.org/abs/2311.01640, DOI:
   https://doi.org/10.1137/25m1738103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2311_01640.PhiAlgorithm

import Mathlib.Data.Finset.Sort

/-!
# Bijectivity and Image Characterizations of $\phi$

Formalization of the reverse-step recovery theorem (Lemma 3.7), left- and right-invertibility of
$\phi$ via $\phi^{-1}$, and the bijectivity and image characterizations of $\phi$ on
$DCF(q, s, k, \ell, m)$ and $DCF^1(q, s, k, \ell, m)$ (Propositions 3.9, 3.10, 5.14, and 5.15)
from Sections 3 and 5 of Danai Deligeorgaki, Daniel McGinnis, and Andrés R. Vindas-Meléndez,
*"Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of Chain Forests"*
(`arXiv:2311.01640v3`), proved under standard Lean axioms.

## Main declarations

- **Reverse-step recovery and left-inverse**: `algRevStep_algIter_succ`, `phiInvMap_phiMap`.
- **Image characterization and uniqueness of $j$**: `IsInPhiImage`, `isInPhiImage_def`,
  `phiImageJ`, `phiImageJ_unique`.
- **Bijectivity and image on $DCF$**: `bijOn_phiMap_dcfSet`, `bijOn_phiMap_dcfRefinedSet`,
  `card_image_phiMap_dcfRefinedSet`, `mem_image_phiMap_dcfRefinedSet_iff`.
- **Bijectivity and image on $DCF^1$**: `IsInPhiOneImage`, `isInPhiOneImage_def`,
  `bijOn_phiMap_dcfOneSet`, `card_image_phiMap_dcfOneSet`, `mem_image_phiMap_dcfOneSet_iff`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v3`):

- Lines 1051–1091 (Lemma 3.7 `\label{lem:ReverseIteration}`): `algRevStep_algIter_succ`,
  `phiInvMap_phiMap`.
- Lines 1126–1178 (Propositions 3.9 `\label{prop:phi-bijection}` and 3.10
  `\label{prop:phi-image}`; note line 1148 writes lower index `j - r + 1` for `r - j + 1`,
  matching line 1058 and item (2)): `IsInPhiImage`, `phiImageJ`, `phiImageJ_unique`,
  `bijOn_phiMap_dcfSet`, `bijOn_phiMap_dcfRefinedSet`, `card_image_phiMap_dcfRefinedSet`,
  `mem_image_phiMap_dcfRefinedSet_iff`.
- Lines 1534–1560 (Propositions 5.14 `\label{prop:phi-bijection-upper}` and 5.15
  `\label{prop:phi0-image-upper}`; line 1553 likewise writes `j - r + 1` for `r - j + 1`):
  `IsInPhiOneImage`, `bijOn_phiMap_dcfOneSet`, `card_image_phiMap_dcfOneSet`,
  `mem_image_phiMap_dcfOneSet_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private lemma algRevStep_algStep_of_valid {L₀ : List ℕ} (hL₀_pw : L₀.Pairwise (· < ·))
    (hL₀_pos : ∀ x ∈ L₀, 1 ≤ x) {q₁ : ℕ} {st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ}
    (hv : IsValidAlgState L₀ q₁ st) {idx : ℕ}
    (hact : algActiveIdx st.1 st.2.1 st.2.2.1 = some idx) :
    algRevStep q₁ ((algStep st).1, (algStep st).2.1) = (st.1, st.2.1) := by
  have hstep_res := isValidAlgState_algStep hL₀_pw hv; have hv' := hstep_res.1
  rcases hstep_res.2 idx hact with ⟨haP, ha_gt_P⟩
  rcases validState_suffix_and_revState hL₀_pw hL₀_pos hv' with ⟨_, _, _, _, _, hrevState⟩
  rcases st with ⟨F₁, v₁, P, L⟩; rw [isValidAlgState_iff] at hv; dsimp only at hv
  rcases hv with ⟨hBne, hFperm, hvlen, _, hL, hpwL, hminL, _, _, _⟩
  have hL₀_nd : L₀.Nodup := hL₀_pw.imp ne_of_lt
  have hFnd : F₁.flatten.Nodup := hFperm.nodup_iff.mpr hL₀_nd
  have hLperm : L.Perm L₀ := hL ▸ splitFilter_perm hL₀_nd P
  have hLnd : L.Nodup := hLperm.nodup_iff.mpr hL₀_nd
  rw [algActiveIdx_def] at hact
  rcases find?_range_eq_some_iff.mp hact with ⟨hidx, hact_b, _⟩; dsimp only at hidx
  simp only [isActiveBlock_apply, Bool.and_eq_true, decide_eq_true_eq] at hact_b
  have hidx_v : idx < v₁.length := hvlen ▸ hidx
  have hgdF := getD_eq_getElem F₁ [] hidx; have hgdv := getD_eq_getElem v₁ 0 hidx_v
  rw [hgdF] at haP ha_gt_P; rw [hgdv] at hact_b
  set a := leader F₁[idx]; set S := (F₁.drop idx).flatten
  set U := L.filter fun x ↦ decide (x ∈ S); set f := cyclicShiftFwd U
  set F₁' := F₁.take idx ++ (F₁.drop idx).map (List.map f)
  set v₁' := v₁.set idx (v₁[idx] - 1); set P' := insert a P; set L' := L.erase a ++ [a]
  have hst'_eq : algStep (F₁, v₁, P, L) = (F₁', v₁', P', L') := by
    rw [algStep_def]; dsimp only; rw [algActiveIdx_def, hact]; dsimp only; rw [hgdF, hgdv]
  rw [hst'_eq] at hv' hrevState ⊢; dsimp only at hv' hrevState ⊢
  have hv'_iff := (isValidAlgState_iff L₀ q₁ (F₁', v₁', P', L')).mp hv'
  dsimp only at hv'_iff
  have hFsplit : F₁.flatten = (F₁.take idx).flatten ++ S := by
    rw [← List.flatten_append, List.take_append_drop]
  have hnd_split := List.nodup_append.mp (hFsplit ▸ hFnd)
  have haS : a ∈ S := List.mem_flatten.mpr ⟨F₁[idx],
    by rw [List.drop_eq_getElem_cons hidx]; exact List.mem_cons_self,
    leader_mem (hBne _ (List.getElem_mem hidx))⟩
  have haL₀ : a ∈ L₀ := hFperm.subset (hFsplit ▸ List.mem_append_right _ haS)
  have hmemU : ∀ x, x ∈ U ↔ x ∈ S := fun x ↦ by
    simp only [U, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hxS ↦ hLperm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_right _ hxS))
  have ha_min_S : ∀ x ∈ S, L.idxOf a ≤ L.idxOf x := drop_min_of_leaders_pairwise hidx hpwL hminL
  obtain ⟨rest, hUeq⟩ : ∃ rest, U = a :: rest := by
    cases hU : U with
    | nil => exact absurd (hU ▸ (hmemU a).mpr haS) List.not_mem_nil
    | cons u₀ rest =>
      refine ⟨rest, congrArg (· :: rest) ?_⟩; by_contra hne
      have hlt_u : (u₀ :: rest).idxOf u₀ < (u₀ :: rest).idxOf a := by
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne]; exact Nat.succ_pos _
      have := (nodup_sublist_idxOf_lt (hU ▸ List.filter_sublist) hLnd List.mem_cons_self
        (hU ▸ (hmemU a).mpr haS)).mp hlt_u
      have := ha_min_S u₀ ((hmemU u₀).mp (hU ▸ List.mem_cons_self)); omega
  have hnd_cons : (a :: rest).Nodup := hUeq ▸ hLnd.filter _
  have hS_perm_U : S.Perm (a :: rest) :=
    (List.perm_ext_iff_of_nodup hnd_split.2.1 hnd_cons).mpr fun z ↦ by rw [← hUeq, hmemU]
  have hSf_perm : (S.map f).Perm S := by
    have hp1 := hS_perm_U.map (cyclicShiftFwd (a :: rest))
    rw [map_cyclicShiftFwd_cons hnd_cons] at hp1
    simpa [f, hUeq] using hp1.trans ((List.perm_append_singleton a rest).trans hS_perm_U.symm)
  have hF'len : F₁'.length = F₁.length := by
    simp only [F₁', List.length_append, List.length_map]
    rw [← List.length_append, List.take_append_drop]
  have hlen_t : (F₁.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  have hgetLast : ((sortedForestElems F₁').filter fun x ↦ decide (x ∈ P')).getLast? = some a := by
    rw [sortedForestElems_eq hL₀_pw hL₀_pos hv'_iff.2.1,
      (splitFilter_insert_snoc hL₀_pw haL₀ haP ha_gt_P).2,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a [])]; rfl
  have hfind_v : ((List.range F₁'.length).find? fun u ↦
      decide ((a < leader (F₁'.getD u []) ∧ leader (F₁'.getD u []) ∉ P') ∨
        (leader (F₁'.getD u []) ≤ a ∧ leader (F₁'.getD u []) ∈ P'))) = some idx := by
    rw [find?_range_eq_some_iff]
    refine ⟨hF'len ▸ hidx, decide_eq_true_eq.mpr ?_, fun u hu ↦ decide_eq_false_iff_not.mpr ?_⟩
    · rw [getD_eq_getElem F₁' [] (hF'len ▸ hidx), List.getElem_append_right (by omega)]
      simp only [hlen_t, Nat.sub_self, List.getElem_map, List.getElem_drop, Nat.add_zero]
      rw [leader_map_of_ne_nil (hBne _ (List.getElem_mem hidx)) f]
      by_cases hfaP' : f a ∈ P'
      · exact Or.inr ⟨(Finset.mem_insert.mp hfaP').elim le_of_eq
          fun h ↦ le_of_lt (ha_gt_P _ h), hfaP'⟩
      · have hfaS : f a ∈ S := hSf_perm.subset (List.mem_map_of_mem haS)
        have hltL : ltL L a (f a) := by
          rw [ltL_iff]
          exact idxOf_lt_of_le_ne (hLperm.symm.subset haL₀) (ha_min_S _ hfaS)
            fun h ↦ hfaP' (by rw [← h]; exact Finset.mem_insert_self a P)
        rw [hL] at hltL
        exact Or.inl ⟨(splitFilter_ltL_iff_of_notMem hL₀_pw haL₀
          (hFperm.subset (hFsplit ▸ List.mem_append_right _ hfaS)) haP
          fun h ↦ hfaP' (Finset.mem_insert_of_mem h)).mp hltL, hfaP'⟩
    · have huF : u < F₁.length := by omega
      rw [getD_eq_getElem F₁' [] (hF'len ▸ huF), List.getElem_append_left (by omega),
        List.getElem_take]
      have hbu_lt_aL : L.idxOf (leader F₁[u]) < L.idxOf a := by
        have h := List.pairwise_iff_getElem.mp hpwL u idx
          (by simpa using huF) (by simpa using hidx) hu
        simpa [List.getElem_map, ltL_iff, a] using h
      rw [hL] at hbu_lt_aL
      have ⟨hbu_notP, _⟩ := splitFilter_idxOf_le_notMem hL₀_pw
        (hFperm.subset (List.mem_flatten.mpr
          ⟨_, List.getElem_mem huF, leader_mem (hBne _ (List.getElem_mem huF))⟩))
        haL₀ haP (le_of_lt hbu_lt_aL)
      have hbu_ne_a : leader F₁[u] ≠ a := fun h ↦ by rw [h] at hbu_lt_aL; omega
      rintro (⟨_, _⟩ | ⟨_, hmem⟩); · omega
      · exact (Finset.mem_insert.mp hmem).elim hbu_ne_a hbu_notP
  have hdropF' : F₁'.drop idx = (F₁.drop idx).map (List.map f) := by simp [F₁', hlen_t]
  have hU'_eq : L'.filter (fun x ↦ decide (x ∈ (F₁'.drop idx).flatten)) = rest ++ [a] := by
    have hmem_fl : ∀ x, x ∈ (F₁'.drop idx).flatten ↔ x ∈ S := fun x ↦ by
      rw [hdropF', flatten_map_map]; exact hSf_perm.mem_iff
    rw [List.filter_congr fun x _ ↦ decide_eq_decide.mpr (hmem_fl x)]
    exact filter_erase_snoc_eq hLnd haS hUeq
  have hstep_eq : algRevStep q₁ (F₁', v₁') =
      (F₁'.take idx ++ (F₁'.drop idx).map (List.map (cyclicShiftBwd
        (L'.filter fun x ↦ decide (x ∈ (F₁'.drop idx).flatten)))),
        v₁'.set idx (v₁'.getD idx 0 + 1)) := by
    rw [algRevStep_def]
    rw [show (algRevState q₁ (F₁', v₁').1 (F₁', v₁').2) = (P', L') from hrevState]
    dsimp only; rw [hgetLast]; dsimp only; rw [hfind_v]
  rw [hstep_eq, hU'_eq]; refine Prod.ext ?_ ?_
  · rw [show F₁'.take idx = F₁.take idx by simp [F₁', hlen_t], hdropF', List.map_map]
    have hid : List.map (List.map (cyclicShiftBwd (rest ++ [a])) ∘ List.map f)
        (F₁.drop idx) = F₁.drop idx :=
      List.ext_getElem (by simp) fun i _ _ ↦ by
        simp only [List.getElem_map, Function.comp_apply]
        exact List.ext_getElem (by simp) fun j _ _ ↦ by
          simp only [List.getElem_map]
          simpa [f, hUeq] using cyclicShiftBwd_cyclicShiftFwd hnd_cons _
    rw [hid, List.take_append_drop]
  · rw [getD_eq_getElem v₁' 0 (by simp [v₁', hidx_v]),
      List.getElem_set_self (by simpa using hidx_v),
      Nat.sub_add_cancel hact_b.2, List.set_set, List.set_getElem_self]

/-- **Lemma 3.7**: for any `(F, v, A) ∈ dcfSet q s` and any
active step `i` of the processing algorithm, applying one reverse step `algRevStep q₁` to the
`(i + 1)`-th state recovers the `i`-th `(F₁, v₁)` pair. -/
theorem algRevStep_algIter_succ {q s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : x ∈ dcfSet q s) (i idx : ℕ)
    (hact : algActiveIdx (algIter i (algInitState s x)).1
      (algIter i (algInitState s x)).2.1 (algIter i (algInitState s x)).2.2.1 = some idx) :
    let q₁ := (algInitState s x).2.1.sum
    let st := algIter i (algInitState s x)
    algRevStep q₁ ((algIter (i + 1) (algInitState s x)).1,
      (algIter (i + 1) (algInitState s x)).2.1) = (st.1, st.2.1) := by
  rw [algIter_succ]
  exact algRevStep_algStep_of_valid
    (by rw [initOrderList_def]; exact (List.pairwise_lt_range').filter _)
    (fun z hz ↦ by
      rw [initOrderList_def] at hz
      rcases List.mem_range'.mp (List.mem_filter.mp hz).1 with ⟨_, _, rfl⟩; omega)
    (isValidAlgState_algIter hx i) hact

private lemma algRevRun_algRun {L₀ : List ℕ} (hL₀_pw : L₀.Pairwise (· < ·))
    (hL₀_pos : ∀ x ∈ L₀, 1 ≤ x) {q₁ : ℕ} {st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ}
    (hv : IsValidAlgState L₀ q₁ st) (hP0 : st.2.2.1 = ∅) :
    algRevRun q₁ ((algRun st).1, (algRun st).2.1) = (st.1, st.2.1) := by
  have hiter : ∀ (n : ℕ) (s₀ : List (List ℕ) × List ℕ × Finset ℕ × List ℕ),
      IsValidAlgState L₀ q₁ s₀ → s₀.2.1.sum ≤ n →
      algRevIter q₁ (s₀.2.1.sum - (algIter n s₀).2.1.sum)
        ((algIter n s₀).1, (algIter n s₀).2.1) = (s₀.1, s₀.2.1) := by
    intro n; induction n with
    | zero => intro s₀ _ _; simp
    | succ n ih =>
      intro s₀ hvs hle; rw [← algIter_algStep]
      cases hact : algActiveIdx s₀.1 s₀.2.1 s₀.2.2.1 with
      | none =>
        have hfix : algStep s₀ = s₀ := by rw [algStep_def, hact]
        rw [hfix, algIter_eq_of_none hact n]; simp
      | some idx =>
        have hdec := algStep_sum_sub_one hact
        have hle_sum : (algIter n (algStep s₀)).2.1.sum ≤ (algStep s₀).2.1.sum := by
          have aux : ∀ (m : ℕ) (t : List (List ℕ) × List ℕ × Finset ℕ × List ℕ),
              (algIter m t).2.1.sum ≤ t.2.1.sum := by
            intro m; induction m with
            | zero => intro t; rw [algIter_zero]
            | succ m ihm =>
              intro t; rw [← algIter_algStep]; cases ha : algActiveIdx t.1 t.2.1 t.2.2.1 with
              | none => rw [show algStep t = t by rw [algStep_def, ha]]; exact ihm t
              | some i => have := algStep_sum_sub_one ha; have := ihm (algStep t); omega
          exact aux n _
        rw [show s₀.2.1.sum - (algIter n (algStep s₀)).2.1.sum =
          ((algStep s₀).2.1.sum - (algIter n (algStep s₀)).2.1.sum) + 1 by omega,
          algRevIter_succ, ih (algStep s₀) (isValidAlgState_algStep hL₀_pw hvs).1 (by omega),
          algRevStep_algStep_of_valid hL₀_pw hL₀_pos hvs hact]
  have hsum_q₁ : q₁ = st.2.1.sum := by
    have := ((isValidAlgState_iff L₀ q₁ st).mp hv).2.2.2.2.2.2.2.2.1
    rw [hP0, Finset.card_empty, Nat.zero_add] at this; exact this.symm
  rw [algRevRun_def, algRun_def]; dsimp only; rw [hsum_q₁, ← hsum_q₁]
  simpa [hsum_q₁] using hiter st.2.1.sum st hv le_rfl

/-- Left-inverse property: `phiInvMap q (phiMap s x) = x` for every `x ∈ dcfSet q s`. -/
theorem phiInvMap_phiMap {q s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : x ∈ dcfSet q s) : phiInvMap q (phiMap s x) = x := by
  rcases x with ⟨F, v, A⟩; have hx' := hx
  rw [mem_dcfSet_iff, isADistinguished_iff, isOrderedChainForest_iff] at hx'
  rcases hx' with ⟨⟨⟨hFne, _⟩, _, hsplit, _, _, _⟩, hvlen, hq⟩
  set F₁ := nonDistPart F A; set F₂ := distPart F A; set r := F₁.length
  set res := algRun (algInitState s (F, v, A))
  have hv_run := (isValidAlgState_iff (initOrderList s A)
    (algInitState s (F, v, A)).2.1.sum res).mp
    (by rw [show res = algIter (algInitState s (F, v, A)).2.1.sum (algInitState s (F, v, A)) from
      algRun_def _]; exact isValidAlgState_algIter hx _)
  dsimp only at hv_run
  have hres_disj : ∀ B ∈ res.1, ∀ z ∈ B, z ∉ A := fun B hB z hz ↦ by
    have hm := hv_run.2.1.subset (List.mem_flatten.mpr ⟨B, hB, hz⟩)
    rw [initOrderList_def] at hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hF₂_in : ∀ C ∈ F₂, ∀ z ∈ C, z ∈ A := fun C hC z hz ↦ by
    rw [show F₂ = F.filter (fun B ↦ decide (∀ y ∈ B, y ∈ A)) from distPart_def F A] at hC
    exact of_decide_eq_true (List.mem_filter.mp hC).2 z hz
  have hne_app : ∀ B ∈ res.1 ++ F₂, B ≠ [] := fun B hB ↦
    (List.mem_append.mp hB).elim (hv_run.1 B)
      fun h2 ↦ hFne B (hsplit ▸ List.mem_append_right _ h2)
  have ⟨hnd_phi, hd_phi⟩ := nonDistPart_distPart_of_split hne_app hres_disj hF₂_in
  have hres_len : res.1.length = r := by
    have h := congrArg List.length (algRun_map_length (algInitState s (F, v, A)))
    simp only [List.length_map] at h
    rw [show res.1.length = (algRun (algInitState s (F, v, A))).1.length from rfl, h,
      algInitState_def]
  have hres_vlen : res.2.1.length = r := by rw [hv_run.2.2.1, hres_len]
  have hq₁_eq : q - A.card - (v.drop r).sum = (v.take r).sum := by
    have : (v.take r).sum + (v.drop r).sum = v.sum := by
      rw [← List.sum_append, List.take_append_drop]
    dsimp only at hq; omega
  have hrev := algRevRun_algRun
    (by rw [initOrderList_def]; exact (List.pairwise_lt_range').filter _)
    (fun z hz ↦ by
      rw [initOrderList_def] at hz
      rcases List.mem_range'.mp (List.mem_filter.mp hz).1 with ⟨_, _, rfl⟩; omega)
    (isValidAlgState_algInitState hx) (by rw [algInitState_def])
  rw [phiInvMap_def, phiMap_def]
  dsimp only [F₁, F₂, r, res] at hnd_phi hd_phi hres_len hres_vlen hq₁_eq hrev ⊢
  rw [hnd_phi, hd_phi, hres_len, List.take_left' hres_vlen, List.drop_left' hres_vlen, hq₁_eq]
  have hinit_sum : (algInitState s (F, v, A)).2.1.sum = (v.take F₁.length).sum := by
    rw [algInitState_def]
  rw [hinit_sum] at hrev; rw [hrev, algInitState_def]; simp only [List.take_append_drop]
  exact Prod.ext hsplit.symm rfl

/-! ### Image characterization and bijectivity (Propositions 3.9, 3.10, 5.14, 5.15) -/

/-- Predicate characterizing elements of the image $\phi(DCF(q, s, k, \ell, m))$
(Proposition 3.10). -/
def IsInPhiImage (q s k l m : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) : Prop :=
  let F := x.1; let v := x.2.1; let A := x.2.2
  let F₁ := nonDistPart F A; let F₂ := distPart F A; let r := F₁.length
  let v₁ := v.take r; let v₂ := v.drop r
  IsOrderedChainForest s F ∧ v.length = F.length ∧ A ⊆ Finset.Icc 1 s ∧ F = F₁ ++ F₂ ∧
    (∀ C ∈ F₂, blockWeight C = 0) ∧ (F₂.map leader).Pairwise (· > ·) ∧
    F.length = k ∧ gamma F l = m ∧
    ∃ j ≤ r, IsNaturallyOrdered (F₁.drop (r - j)) ∧ (∀ B ∈ F₁.drop (r - j), blockWeight B = 0) ∧
      IsNaturallyOrdered (F₁.take (r - j)) ∧ (∀ β ∈ v₁.take (r - j), β = 0) ∧
      forestWeight (F₁.take (r - j)) +
        ((F₁.drop (r - j)).map List.length).sum + (v₁.drop (r - j)).sum + A.card + v₂.sum = q

theorem isInPhiImage_def (q s k l m : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    IsInPhiImage q s k l m x =
      (let F₁ := nonDistPart x.1 x.2.2; let F₂ := distPart x.1 x.2.2; let r := F₁.length
       let v₁ := x.2.1.take r; let v₂ := x.2.1.drop r
       IsOrderedChainForest s x.1 ∧ x.2.1.length = x.1.length ∧ x.2.2 ⊆ Finset.Icc 1 s ∧
         x.1 = F₁ ++ F₂ ∧ (∀ C ∈ F₂, blockWeight C = 0) ∧ (F₂.map leader).Pairwise (· > ·) ∧
         x.1.length = k ∧ gamma x.1 l = m ∧
         ∃ j ≤ r, IsNaturallyOrdered (F₁.drop (r - j)) ∧
           (∀ B ∈ F₁.drop (r - j), blockWeight B = 0) ∧
           IsNaturallyOrdered (F₁.take (r - j)) ∧ (∀ β ∈ v₁.take (r - j), β = 0) ∧
           forestWeight (F₁.take (r - j)) + ((F₁.drop (r - j)).map List.length).sum +
             (v₁.drop (r - j)).sum + x.2.2.card + v₂.sum = q) := by rfl

/-- Computable number `j` of all-processed suffix blocks for an element `x` in the image of
$\phi$ at total weight `q`. -/
def phiImageJ (q : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) : ℕ :=
  let F₁ := nonDistPart x.1 x.2.2; let r := F₁.length
  let q₁ := q - x.2.2.card - (x.2.1.drop r).sum
  ((List.range (r + 1)).find? fun j ↦ decide (revWeightSum F₁ (x.2.1.take r) j = q₁)).getD 0

/-- Uniqueness of the split parameter `j ≤ (nonDistPart x.1 x.2.2).length` in `IsInPhiImage`,
and agreement with `phiImageJ q x`. -/
theorem phiImageJ_unique {q s k l m : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : IsInPhiImage q s k l m x) {j : ℕ}
    (hj_le : j ≤ (nonDistPart x.1 x.2.2).length)
    (hv0 : ∀ β ∈ (x.2.1.take (nonDistPart x.1 x.2.2).length).take
      ((nonDistPart x.1 x.2.2).length - j), β = 0)
    (hsum : forestWeight ((nonDistPart x.1 x.2.2).take ((nonDistPart x.1 x.2.2).length - j)) +
      (((nonDistPart x.1 x.2.2).drop ((nonDistPart x.1 x.2.2).length - j)).map List.length).sum +
      ((x.2.1.take (nonDistPart x.1 x.2.2).length).drop
        ((nonDistPart x.1 x.2.2).length - j)).sum +
      x.2.2.card + (x.2.1.drop (nonDistPart x.1 x.2.2).length).sum = q) :
    j = phiImageJ q x := by
  set F₁ := nonDistPart x.1 x.2.2; set r := F₁.length
  set v₁ := x.2.1.take r; set v₂ := x.2.1.drop r
  have hx' := hx; rw [isInPhiImage_def] at hx'; dsimp only at hx'
  have hBne : ∀ B ∈ F₁, B ≠ [] := fun B hB ↦
    ((isOrderedChainForest_iff s x.1).mp hx'.1).1 B (hx'.2.2.2.1 ▸ List.mem_append_left _ hB)
  rcases hx'.2.2.2.2.2.2.2.2 with ⟨j₀, -, -, -, -, -, hsq⟩
  have htake0 : (v₁.take (r - j)).sum = 0 := List.sum_eq_zero_iff.mpr hv0
  have : (v₁.take (r - j)).sum + (v₁.drop (r - j)).sum = v₁.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hrev_eq : revWeightSum F₁ v₁ j = q - x.2.2.card - v₂.sum := by
    have hsum' : forestWeight (F₁.take (r - j)) + ((F₁.drop (r - j)).map List.length).sum +
        (v₁.drop (r - j)).sum + x.2.2.card + v₂.sum = q := hsum
    have hsq' : forestWeight (F₁.take (r - j₀)) + ((F₁.drop (r - j₀)).map List.length).sum +
        (v₁.drop (r - j₀)).sum + x.2.2.card + v₂.sum = q := hsq
    have hle_q : x.2.2.card + v₂.sum ≤ q := by omega
    have hr_eq : F₁.length = r := rfl
    rw [revWeightSum_def, hr_eq]
    omega
  have hfind : ((List.range (r + 1)).find? fun j' ↦
      decide (revWeightSum F₁ v₁ j' = q - x.2.2.card - v₂.sum)) = some j :=
    find?_range_eq_some_iff.mpr ⟨by omega, decide_eq_true_eq.mpr hrev_eq, fun j' hj' ↦
      decide_eq_false_iff_not.mpr
        (ne_of_lt (hrev_eq ▸ revWeightSum_strictMono hBne v₁ hj' hj_le))⟩
  dsimp only [phiImageJ]; rw [hfind]; rfl

private lemma isInPhiImage_of_mem_dcfRefinedSet {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : x ∈ dcfRefinedSet q s k l m) :
    IsInPhiImage q s k l m (phiMap s x) := by
  have hx_dcf : x ∈ dcfSet q s := by
    rw [mem_dcfRefinedSet_iff] at hx; rw [mem_dcfSet_iff]; exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  rcases x with ⟨F, v, A⟩
  rw [mem_dcfRefinedSet_iff, isADistinguished_iff, isOrderedChainForest_iff] at hx
  dsimp only at hx
  rcases hx with ⟨⟨⟨hFne, hFperm⟩, hAsub, hsplit, hwt0, _, hdec⟩, hvlen, hq, hFlen, hgam⟩
  set F₁ := nonDistPart F A
  set F₂ := distPart F A
  set r := F₁.length
  set L₀ := initOrderList s A
  set res := algRun (algInitState s (F, v, A))
  have hL₀_pw : L₀.Pairwise (· < ·) := by
    rw [show L₀ = (List.range' 1 s).filter (fun x ↦ decide (x ∉ A)) from initOrderList_def s A]
    exact (List.pairwise_lt_range').filter _
  have hL₀_pos : ∀ z ∈ L₀, 1 ≤ z := fun z hz ↦ by
    rw [show L₀ = (List.range' 1 s).filter (fun x ↦ decide (x ∉ A)) from
      initOrderList_def s A] at hz
    rcases List.mem_range'.mp (List.mem_filter.mp hz).1 with ⟨_, _, rfl⟩; omega
  have hv_run_st : IsValidAlgState L₀ (algInitState s (F, v, A)).2.1.sum res := by
    rw [show res = algIter (algInitState s (F, v, A)).2.1.sum (algInitState s (F, v, A)) from
      algRun_def _]
    exact isValidAlgState_algIter hx_dcf _
  have hv_run := (isValidAlgState_iff L₀ (algInitState s (F, v, A)).2.1.sum res).mp hv_run_st
  dsimp only at hv_run
  rcases validState_suffix_and_revState hL₀_pw hL₀_pos hv_run_st with
    ⟨j, hj_le, hall_cut, hsuff_wt0, hrev_eq, _⟩
  have hres_disj : ∀ B ∈ res.1, ∀ z ∈ B, z ∉ A := fun B hB z hz ↦ by
    have hm := hv_run.2.1.subset (List.mem_flatten.mpr ⟨B, hB, hz⟩)
    rw [show L₀ = (List.range' 1 s).filter (fun x ↦ decide (x ∉ A)) from
      initOrderList_def s A] at hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hF₂_in : ∀ C ∈ F₂, ∀ z ∈ C, z ∈ A := fun C hC z hz ↦ by
    rw [show F₂ = F.filter (fun B ↦ decide (∀ y ∈ B, y ∈ A)) from distPart_def F A] at hC
    exact of_decide_eq_true (List.mem_filter.mp hC).2 z hz
  have hne_app : ∀ B ∈ res.1 ++ F₂, B ≠ [] := fun B hB ↦
    (List.mem_append.mp hB).elim (hv_run.1 B)
      (fun h2 ↦ hFne B (hsplit ▸ List.mem_append_right _ h2))
  have ⟨hnd_phi, hd_phi⟩ := nonDistPart_distPart_of_split hne_app hres_disj hF₂_in
  have hres_len : res.1.length = r := by
    have h := congrArg List.length (algRun_map_length (algInitState s (F, v, A)))
    simp only [List.length_map] at h
    rw [show res.1.length = (algRun (algInitState s (F, v, A))).1.length from rfl, h,
      algInitState_def]
  have hres_vlen : res.2.1.length = r := by rw [hv_run.2.2.1, hres_len]
  have hperm_phi : (res.1 ++ F₂).flatten.Perm (List.range' 1 s) := by
    have hL₀_def : L₀ = (List.range' 1 s).filter (fun x ↦ decide (x ∉ A)) := initOrderList_def s A
    have hF₁_perm : (nonDistPart F A).flatten.Perm
        ((List.range' 1 s).filter fun x ↦ decide (x ∉ A)) := by
      rw [← initOrderList_def]; exact nonDistPart_flatten_perm hFperm hsplit
    rw [List.flatten_append]
    exact (((hL₀_def ▸ hv_run.2.1).trans hF₁_perm.symm).append_right
      F₂.flatten).trans (by rw [← List.flatten_append, ← hsplit]; exact hFperm)
  have hlen_phi : (res.1 ++ F₂).length = k := by
    rw [List.length_append, hres_len, ← List.length_append, ← hsplit, hFlen]
  have hvlen_phi : (res.2.1 ++ v.drop r).length = (res.1 ++ F₂).length := by
    have hr_le : r ≤ v.length := by rw [hvlen, hsplit, List.length_append]; omega
    have hFl : r + F₂.length = F.length := by rw [← List.length_append, ← hsplit]
    rw [List.length_append, hres_vlen, List.length_drop, List.length_append, hres_len]; omega
  have hterm : algActiveIdx res.1 res.2.1 res.2.2.1 = none := by
    have hfix : algStep res = res := algStep_algRun (algInitState s (F, v, A))
    cases hopt : algActiveIdx res.1 res.2.1 res.2.2.1 with
    | none => rfl
    | some idx =>
      have hdec := algStep_sum_sub_one hopt
      rw [hfix] at hdec; omega
  have hv_pref0 : ∀ β ∈ res.2.1.take (res.1.length - j), β = 0 := fun β hβ ↦ by
    rcases List.mem_iff_getElem.mp hβ with ⟨u, hu, rfl⟩
    have hu_r : u < res.1.length := by simp at hu; omega
    have hu_lt : u < res.1.length - j := by simp at hu; omega
    rw [List.getElem_take]
    have hnotall : ∃ z ∈ res.1[u], z ∉ res.2.2.1 := by
      by_contra hall; push Not at hall; have := (hall_cut u hu_r).mp hall; omega
    rw [algActiveIdx_def] at hterm
    have hnone := List.find?_eq_none.mp hterm u (List.mem_range.mpr hu_r)
    rw [getD_eq_getElem res.1 [] hu_r, getD_eq_getElem res.2.1 0 (hv_run.2.2.1 ▸ hu_r)] at hnone
    simp only [isActiveBlock_apply, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
      not_and, not_lt, Nat.le_zero] at hnone
    exact hnone hnotall
  have hL := hv_run.2.2.2.2.1
  have hpwL := hv_run.2.2.2.2.2.1
  have hminL := hv_run.2.2.2.2.2.2.1
  have hsuff_nat : IsNaturallyOrdered (res.1.drop (res.1.length - j)) := by
    rw [isNaturallyOrdered_iff, List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map, List.length_drop, List.getElem_map, List.getElem_drop] at ha hb ⊢
    have ha' : res.1.length - j + a < res.1.length := by omega
    have hb' : res.1.length - j + b < res.1.length := by omega
    have hltL : ltL res.2.2.2 (leader res.1[res.1.length - j + a])
        (leader res.1[res.1.length - j + b]) := by
      have := List.pairwise_iff_getElem.mp hpwL (res.1.length - j + a) (res.1.length - j + b)
        (by simpa using ha') (by simpa using hb') (by omega)
      simpa using this
    rw [hL] at hltL
    exact (splitFilter_ltL_iff_of_mem hL₀_pw
      (hv_run.2.1.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem ha', leader_mem (hv_run.1 _ (List.getElem_mem ha'))⟩))
      (hv_run.2.1.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem hb', leader_mem (hv_run.1 _ (List.getElem_mem hb'))⟩))
      ((hall_cut _ ha').mpr (by omega) _ (leader_mem (hv_run.1 _ (List.getElem_mem ha'))))
      ((hall_cut _ hb').mpr (by omega) _
        (leader_mem (hv_run.1 _ (List.getElem_mem hb'))))).mp hltL
  have hpref_nat : IsNaturallyOrdered (res.1.take (res.1.length - j)) := by
    rw [isNaturallyOrdered_iff, List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map, List.length_take, List.getElem_map, List.getElem_take] at ha hb ⊢
    have ha' : a < res.1.length := by omega
    have hb' : b < res.1.length := by omega
    have hltL : ltL res.2.2.2 (leader res.1[a]) (leader res.1[b]) := by
      have := List.pairwise_iff_getElem.mp hpwL a b (by simpa using ha') (by simpa using hb') hab
      simpa using this
    have hnotP : ∀ u (hu : u < res.1.length - j), leader res.1[u] ∉ res.2.2.1 :=
      fun u hu hmem ↦ by
        have hu' : u < res.1.length := by omega
        have hall : ∀ z ∈ res.1[u], z ∈ res.2.2.1 := fun z hz ↦ by
          by_contra hzP
          have hle := hminL _ (List.getElem_mem hu') z hz; rw [hL] at hle
          exact (splitFilter_idxOf_le_notMem hL₀_pw
            (hv_run.2.1.subset (List.mem_flatten.mpr
              ⟨_, List.getElem_mem hu', leader_mem (hv_run.1 _ (List.getElem_mem hu'))⟩))
            (hv_run.2.1.subset (List.mem_flatten.mpr ⟨_, List.getElem_mem hu', hz⟩))
            hzP hle).1 hmem
        have := (hall_cut u hu').mp hall; omega
    rw [hL] at hltL
    exact (splitFilter_ltL_iff_of_notMem hL₀_pw
      (hv_run.2.1.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem ha', leader_mem (hv_run.1 _ (List.getElem_mem ha'))⟩))
      (hv_run.2.1.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem hb', leader_mem (hv_run.1 _ (List.getElem_mem hb'))⟩))
      (hnotP a (by omega)) (hnotP b (by omega))).mp hltL
  have hwt_q : forestWeight (res.1.take (res.1.length - j)) +
      ((res.1.drop (res.1.length - j)).map List.length).sum +
      (res.2.1.drop (res.1.length - j)).sum + A.card + (v.drop r).sum = q := by
    have htake0 : (res.2.1.take (res.1.length - j)).sum = 0 := List.sum_eq_zero_iff.mpr hv_pref0
    have : (res.2.1.take (res.1.length - j)).sum + (res.2.1.drop (res.1.length - j)).sum =
        res.2.1.sum := by rw [← List.sum_append, List.take_append_drop]
    have hvsum : (v.take r).sum + (v.drop r).sum = v.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hinit_sum : (algInitState s (F, v, A)).2.1.sum = (v.take r).sum := by
      rw [algInitState_def]
    rw [hinit_sum, revWeightSum_def] at hrev_eq; omega
  have hgam_phi : gamma (res.1 ++ F₂) l = m := by
    have hgam_eq := gamma_phiMap (s := s) (x := (F, v, A)) hsplit l
    rw [phiMap_def] at hgam_eq; exact hgam_eq.trans hgam
  have hphi_eq : phiMap s (F, v, A) = (res.1 ++ F₂, res.2.1 ++ v.drop r, A) := by
    rw [phiMap_def]
  rw [hphi_eq, isInPhiImage_def]
  dsimp only
  rw [hnd_phi, hd_phi, hres_len, List.take_left' hres_vlen, List.drop_left' hres_vlen,
    isOrderedChainForest_iff]
  exact ⟨⟨hne_app, hperm_phi⟩, hvlen_phi, hAsub, rfl,
    fun C hC ↦ hwt0 C (hsplit ▸ List.mem_append_right _ hC), hdec, hlen_phi, hgam_phi,
    j, hres_len ▸ hj_le, hres_len ▸ hsuff_nat, hres_len ▸ hsuff_wt0, hres_len ▸ hpref_nat,
    hres_len ▸ hv_pref0, hres_len ▸ hwt_q⟩

private lemma isValidAlgState_of_isInPhiImage {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x) :
    let F₁ := nonDistPart x.1 x.2.2
    let v₁ := x.2.1.take F₁.length
    let q₁ := q - x.2.2.card - (x.2.1.drop F₁.length).sum
    let PL := algRevState q₁ F₁ v₁
    IsValidAlgState (initOrderList s x.2.2) q₁ (F₁, v₁, PL.1, PL.2) ∧
      algActiveIdx F₁ v₁ PL.1 = none := by
  rcases x with ⟨F, v, A⟩
  rw [isInPhiImage_def, isOrderedChainForest_iff] at hx
  dsimp only at hx
  rcases hx with ⟨⟨hFne, hFperm⟩, hvlen, _, hsplit, _, _, _, _,
    j, hj_le, hsuff_nat, hsuff_wt0, hpref_nat, hv_pref0, hsum_q⟩
  set F₁ := nonDistPart F A
  set r := F₁.length
  set v₁ := v.take r
  set v₂ := v.drop r
  set q₁ := q - A.card - v₂.sum
  set L₀ := initOrderList s A
  have hL₀_pw : L₀.Pairwise (· < ·) := by
    rw [show L₀ = (List.range' 1 s).filter (fun x ↦ decide (x ∉ A)) from initOrderList_def s A]
    exact (List.pairwise_lt_range').filter _
  have hL₀_nd : L₀.Nodup := hL₀_pw.imp ne_of_lt
  have hL₀_pos : ∀ z ∈ L₀, 1 ≤ z := fun z hz ↦ by
    rw [show L₀ = (List.range' 1 s).filter (fun x ↦ decide (x ∉ A)) from
      initOrderList_def s A] at hz
    rcases List.mem_range'.mp (List.mem_filter.mp hz).1 with ⟨_, _, rfl⟩; omega
  have hF₁ne : ∀ B ∈ F₁, B ≠ [] := fun B hB ↦ hFne B (hsplit ▸ List.mem_append_left _ hB)
  have hF₁perm : F₁.flatten.Perm L₀ := by
    rw [show L₀ = initOrderList s A from rfl]
    exact nonDistPart_flatten_perm hFperm hsplit
  have hF₁nd : F₁.flatten.Nodup := hF₁perm.nodup_iff.mpr hL₀_nd
  have hv₁len : v₁.length = r := by
    have : r ≤ v.length := by rw [hvlen, hsplit, List.length_append]; omega
    simp [v₁, this]
  have htake0 : (v₁.take (r - j)).sum = 0 := List.sum_eq_zero_iff.mpr hv_pref0
  have : (v₁.take (r - j)).sum + (v₁.drop (r - j)).sum = v₁.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hrev_eq : revWeightSum F₁ v₁ j = q₁ := by
    have hsum_q' : forestWeight (F₁.take (r - j)) + ((F₁.drop (r - j)).map List.length).sum +
        (v₁.drop (r - j)).sum + A.card + v₂.sum = q := hsum_q
    have hle_q : A.card + v₂.sum ≤ q := by omega
    have hr_eq : F₁.length = r := rfl
    rw [revWeightSum_def, hr_eq]
    omega
  have hfind_j : ((List.range (r + 1)).find? fun j' ↦ decide (revWeightSum F₁ v₁ j' = q₁)) =
      some j :=
    find?_range_eq_some_iff.mpr ⟨by omega, decide_eq_true_eq.mpr hrev_eq, fun j' hj' ↦
      decide_eq_false_iff_not.mpr
        (ne_of_lt (hrev_eq ▸ revWeightSum_strictMono hF₁ne v₁ hj' hj_le))⟩
  set rawPref := (F₁.take (r - j)).flatMap (fun B ↦ B.filter fun x ↦ decide (x < leader B))
  set rawSuff := (F₁.drop (r - j)).flatten
  have hraw_all_eq : F₁.flatMap (fun B ↦ B.filter fun x ↦ decide (x < leader B)) ++ rawSuff =
      rawPref ++ rawSuff := by
    congr 1; conv_lhs => rw [← List.take_append_drop (r - j) F₁]
    have hnil : (F₁.drop (r - j)).flatMap (fun B ↦ B.filter fun x ↦ decide (x < leader B)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun B hB ↦ by
        rw [← List.length_eq_zero_iff, ← blockWeight_eq_length_filter]; exact hsuff_wt0 B hB
    rw [List.flatMap_append, hnil, List.append_nil]
  set P := (rawPref ++ rawSuff).foldr insert (∅ : Finset ℕ)
  set L := L₀.filter (fun x ↦ decide (x ∉ P)) ++ L₀.filter (fun x ↦ decide (x ∈ P))
  have hPL_eq : algRevState q₁ F₁ v₁ = (P, L) := by
    rw [algRevState_def]; dsimp only
    rw [hfind_j, Option.getD_some, hraw_all_eq, sortedForestElems_eq hL₀_pw hL₀_pos hF₁perm]
  dsimp only
  rw [hPL_eq, isValidAlgState_iff]
  dsimp only
  have hspec := flatMap_filter_lt_spec (F₁.take (r - j))
  have hFsplit_j : F₁.flatten = (F₁.take (r - j)).flatten ++ rawSuff := by
    rw [← List.flatten_append, List.take_append_drop]
  have hraw_sub : (rawPref ++ rawSuff).Sublist F₁.flatten :=
    hFsplit_j ▸ hspec.1.append (List.Sublist.refl rawSuff)
  have hPsub : ∀ p ∈ P, p ∈ L₀ := fun p hp ↦
    hF₁perm.subset (hraw_sub.subset (mem_foldr_insert_iff.mp hp))
  have hnd_j := List.nodup_append.mp (hFsplit_j ▸ hF₁nd)
  have hP_pref : ∀ u (hu : u < r - j), ∀ x ∈ F₁[u]'(by omega),
      x ∈ P ↔ x < leader (F₁[u]'(by omega)) := fun u hu x hx ↦ by
    have hmem_t : F₁[u]'(by omega) ∈ F₁.take (r - j) := by
      have hgt : (F₁.take (r - j))[u]'(by simp [r]; omega) = F₁[u]'(by omega) := List.getElem_take
      rw [← hgt]; exact List.getElem_mem _
    have hx_t : x ∈ (F₁.take (r - j)).flatten := List.mem_flatten.mpr ⟨_, hmem_t, hx⟩
    rw [mem_foldr_insert_iff, List.mem_append]
    refine ⟨fun h ↦ h.elim (fun hp ↦ ?_) (fun hs ↦ absurd rfl (hnd_j.2.2 x hx_t x hs)),
      fun hlt ↦ Or.inl (List.mem_flatMap.mpr
        ⟨_, hmem_t, List.mem_filter.mpr ⟨hx, decide_eq_true_eq.mpr hlt⟩⟩)⟩
    rcases List.mem_flatMap.mp hp with ⟨B, hB, hfx⟩
    rcases List.mem_filter.mp hfx with ⟨hxB, hlt⟩
    rcases List.mem_iff_getElem.mp hB with ⟨w, hw, rfl⟩
    have hw' : w < r - j := by simp [r] at hw; omega
    rw [List.getElem_take] at hxB hlt
    have hwu : w = u := by
      by_contra hne; exact nodup_flatten_disjoint_idx hF₁nd (by omega) (by omega) hne hxB hx
    subst hwu; exact of_decide_eq_true hlt
  have hP_suff : ∀ u (hu : r - j ≤ u) (hu' : u < r), ∀ x ∈ F₁[u], x ∈ P := fun u hu hu' x hx ↦ by
    rw [mem_foldr_insert_iff]
    refine List.mem_append_right _ (List.mem_flatten.mpr ⟨F₁[u], ?_, hx⟩)
    have hgd : (F₁.drop (r - j))[u - (r - j)]'(by simp [r]; omega) = F₁[u] := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← hgd]; exact List.getElem_mem _
  have hPcard : P.card = (rawPref ++ rawSuff).length := by
    have hp : (rawPref ++ rawSuff).Perm (P.sort (· ≤ ·)) :=
      (List.perm_ext_iff_of_nodup (hraw_sub.nodup hF₁nd) (Finset.sort_nodup P (· ≤ ·))).mpr
        fun z ↦ by rw [Finset.mem_sort, mem_foldr_insert_iff]
    rw [hp.length_eq, Finset.length_sort]
  refine ⟨⟨hF₁ne, hF₁perm, hv₁len, hPsub, rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map, List.getElem_map] at ha hb ⊢
    have hma := hF₁perm.subset (List.mem_flatten.mpr
      ⟨_, List.getElem_mem ha, leader_mem (hF₁ne _ (List.getElem_mem ha))⟩)
    have hmb := hF₁perm.subset (List.mem_flatten.mpr
      ⟨_, List.getElem_mem hb, leader_mem (hF₁ne _ (List.getElem_mem hb))⟩)
    by_cases ha_lt : a < r - j
    · have haP : leader F₁[a] ∉ P := by
        rw [hP_pref a ha_lt _ (leader_mem (hF₁ne _ (List.getElem_mem ha)))]; exact lt_irrefl _
      by_cases hb_lt : b < r - j
      · have hbP : leader F₁[b] ∉ P := by
          rw [hP_pref b hb_lt _ (leader_mem (hF₁ne _ (List.getElem_mem hb)))]; exact lt_irrefl _
        rw [splitFilter_ltL_iff_of_notMem hL₀_pw hma hmb haP hbP]
        have := List.pairwise_iff_getElem.mp ((isNaturallyOrdered_iff _).mp hpref_nat) a b
          (by simp [r]; omega) (by simp [r]; omega) hab
        simpa [List.getElem_take] using this
      · exact splitFilter_ltL_of_notMem_mem hma haP
          (hP_suff b (by omega) hb _ (leader_mem (hF₁ne _ (List.getElem_mem hb))))
    · rw [splitFilter_ltL_iff_of_mem hL₀_pw hma hmb
        (hP_suff a (by omega) ha _ (leader_mem (hF₁ne _ (List.getElem_mem ha))))
        (hP_suff b (by omega) hb _ (leader_mem (hF₁ne _ (List.getElem_mem hb))))]
      have hlt_s := List.pairwise_iff_getElem.mp ((isNaturallyOrdered_iff _).mp hsuff_nat)
        (a - (r - j)) (b - (r - j)) (by simp [r]; omega) (by simp [r]; omega) (by omega)
      simp only [List.getElem_map, List.getElem_drop] at hlt_s
      have ha_eq : F₁[r - j + (a - (r - j))]'(by omega) = F₁[a] := by congr 1; omega
      have hb_eq : F₁[r - j + (b - (r - j))]'(by omega) = F₁[b] := by congr 1; omega
      rwa [ha_eq, hb_eq] at hlt_s
  · intro B hB y hy
    rcases eq_or_ne (leader B) y with heq | hne
    · rw [heq]
    · rcases List.mem_iff_getElem.mp hB with ⟨u, hu, rfl⟩
      have hml := hF₁perm.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem hu, leader_mem (hF₁ne _ (List.getElem_mem hu))⟩)
      have hmy := hF₁perm.subset (List.mem_flatten.mpr ⟨_, List.getElem_mem hu, hy⟩)
      by_cases hu_lt : u < r - j
      · have hlP : leader F₁[u] ∉ P := by
          rw [hP_pref u hu_lt _ (leader_mem (hF₁ne _ (List.getElem_mem hu)))]; exact lt_irrefl _
        by_cases hyP : y ∈ P
        · exact le_of_lt ((ltL_iff _ _ _).mp (splitFilter_ltL_of_notMem_mem hml hlP hyP))
        · have hy_ge : leader F₁[u] ≤ y := by
            by_contra hlt; exact hyP ((hP_pref u hu_lt y hy).mpr (Nat.lt_of_not_ge hlt))
          exact le_of_lt ((ltL_iff _ _ _).mp
            ((splitFilter_ltL_iff_of_notMem hL₀_pw hml hmy hlP hyP).mpr
              (lt_of_le_of_ne hy_ge hne)))
      · have hBdrop : F₁[u] ∈ F₁.drop (r - j) := by
          have hgd : (F₁.drop (r - j))[u - (r - j)]'(by simp [r]; omega) = F₁[u] := by
            rw [List.getElem_drop]; congr 1; omega
          rw [← hgd]; exact List.getElem_mem _
        exact le_of_lt ((ltL_iff _ _ _).mp ((splitFilter_ltL_iff_of_mem hL₀_pw hml hmy
          (hP_suff u (by omega) hu _ (leader_mem (hF₁ne _ (List.getElem_mem hu))))
          (hP_suff u (by omega) hu y hy)).mpr (lt_of_le_of_ne
            ((blockWeight_eq_zero_iff_forall_le (hF₁ne _ (List.getElem_mem hu))).mp
              (hsuff_wt0 _ hBdrop) y hy) hne)))
  · intro B hB ⟨z, hzB, hzP⟩ p hpB hpP
    rcases List.mem_iff_getElem.mp hB with ⟨u, hu, rfl⟩
    have hu_lt : u < r - j := by by_contra hge; exact hzP (hP_suff u (by omega) hu z hzB)
    exact (hP_pref u hu_lt p hpB).mp hpP
  · rw [hPcard, List.length_append, hspec.2,
      show rawSuff.length = ((F₁.drop (r - j)).map List.length).sum by
        simp [rawSuff, List.length_flatten]]
    change forestWeight (F₁.take (r - j)) + ((F₁.drop (r - j)).map List.length).sum + v₁.sum =
      q - A.card - v₂.sum
    omega
  · intro u hu hldr_notP _
    rw [getD_eq_getElem F₁ [] hu] at hldr_notP
    have hu_lt : u < r - j := by
      by_contra hge
      exact hldr_notP (hP_suff u (by omega) hu _ (leader_mem (hF₁ne _ (List.getElem_mem hu))))
    rw [getD_eq_getElem v₁ 0 (hv₁len ▸ hu)]
    have hvt : (v₁.take (r - j))[u]'(by simp [hv₁len]; omega) = v₁[u]'(hv₁len ▸ hu) :=
      List.getElem_take
    rw [← hvt]; exact hv_pref0 _ (List.getElem_mem _)
  · rw [algActiveIdx_def, List.find?_eq_none]
    intro u hu
    have hu' : u < r := List.mem_range.mp hu
    rw [getD_eq_getElem F₁ [] hu', getD_eq_getElem v₁ 0 (hv₁len ▸ hu')]
    simp only [isActiveBlock_apply, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
      not_and]
    rintro ⟨z, hzB, hzP⟩ hpos
    have hu_lt : u < r - j := by by_contra hge; exact hzP (hP_suff u (by omega) hu' z hzB)
    have hvt : (v₁.take (r - j))[u]'(by simp [hv₁len]; omega) = v₁[u]'(hv₁len ▸ hu') :=
      List.getElem_take
    have hv0 : v₁[u]'(hv₁len ▸ hu') = 0 := by rw [← hvt]; exact hv_pref0 _ (List.getElem_mem _)
    omega

private lemma algStep_algRevStep_of_valid {L₀ : List ℕ} (hL₀_pw : L₀.Pairwise (· < ·))
    (hL₀_pos : ∀ x ∈ L₀, 1 ≤ x) {q₁ : ℕ} {st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ}
    (hv : IsValidAlgState L₀ q₁ st) (hPne : st.2.2.1.Nonempty) :
    let fv' := algRevStep q₁ (st.1, st.2.1)
    ∃ st' : List (List ℕ) × List ℕ × Finset ℕ × List ℕ,
      st'.1 = fv'.1 ∧ st'.2.1 = fv'.2 ∧ IsValidAlgState L₀ q₁ st' ∧
        algStep st' = st ∧ st'.2.2.1.card + 1 = st.2.2.1.card := by
  rcases validState_suffix_and_revState hL₀_pw hL₀_pos hv with ⟨_, _, _, _, _, hrevState⟩
  rcases st with ⟨F₁, v₁, P, L⟩
  rw [isValidAlgState_iff] at hv; dsimp only at hv
  rcases hv with ⟨hBne, hFperm, hvlen, hPsub, hL, hpwL, hminL, hwtP, hsum, hzero⟩
  have hL₀_nd : L₀.Nodup := hL₀_pw.imp ne_of_lt
  have hFnd : F₁.flatten.Nodup := hFperm.nodup_iff.mpr hL₀_nd
  have hLperm : L.Perm L₀ := hL ▸ splitFilter_perm hL₀_nd P
  have hLnd : L.Nodup := hLperm.nodup_iff.mpr hL₀_nd
  have hbase : sortedForestElems F₁ = L₀ := sortedForestElems_eq hL₀_pw hL₀_pos hFperm
  set pList := L₀.filter fun x ↦ decide (x ∈ P)
  have hpList_ne : pList ≠ [] := by
    rcases hPne with ⟨x, hx⟩
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hPsub x hx, decide_eq_true_eq.mpr hx⟩)
  obtain ⟨pPref, p, hpList_eq⟩ := exists_concat_of_ne_nil hpList_ne
  have hp_mem : p ∈ pList := hpList_eq ▸ List.mem_append_right pPref List.mem_cons_self
  have hpP : p ∈ P := of_decide_eq_true (List.mem_filter.mp hp_mem).2
  have hpL₀ : p ∈ L₀ := hPsub p hpP
  have hp_max : ∀ q ∈ P, q ≤ p := fun q hq ↦ by
    have hq_in : q ∈ pList := List.mem_filter.mpr ⟨hPsub q hq, decide_eq_true_eq.mpr hq⟩
    have hpList_pw : pList.Pairwise (· < ·) := hL₀_pw.filter _
    rcases List.mem_append.mp (hpList_eq ▸ hq_in) with hq_pref | hq_s
    · exact le_of_lt ((List.pairwise_append.mp (hpList_eq ▸ hpList_pw)).2.2
        q hq_pref p List.mem_cons_self)
    · exact le_of_eq (List.mem_singleton.mp hq_s)
  set P₀ := P.erase p
  have hp_gt_P₀ : ∀ q ∈ P₀, q < p := fun q hq ↦
    lt_of_le_of_ne (hp_max q (Finset.mem_of_mem_erase hq)) (Finset.mem_erase.mp hq).1
  have hp_in_F : ∃ w, ∃ (hw : w < F₁.length), p ∈ F₁[w] := by
    rcases List.mem_flatten.mp (hFperm.symm.subset hpL₀) with ⟨B, hB, hpB⟩
    rcases List.mem_iff_getElem.mp hB with ⟨w, hw, rfl⟩
    exact ⟨w, hw, hpB⟩
  set pred : ℕ → Bool := fun u ↦
    decide ((p < leader (F₁.getD u []) ∧ leader (F₁.getD u []) ∉ P) ∨
      (leader (F₁.getD u []) ≤ p ∧ leader (F₁.getD u []) ∈ P))
  have hfind_some : ((List.range F₁.length).find? pred).isSome := by
    rcases hp_in_F with ⟨w, hw, hpw⟩
    rw [List.find?_isSome]
    refine ⟨w, List.mem_range.mpr hw, decide_eq_true_eq.mpr ?_⟩
    rw [getD_eq_getElem F₁ [] hw]
    by_cases hlP : leader F₁[w] ∈ P
    · exact Or.inr ⟨hp_max _ hlP, hlP⟩
    · exact Or.inl ⟨hwtP _ (List.getElem_mem hw)
        ⟨_, leader_mem (hBne _ (List.getElem_mem hw)), hlP⟩ p hpw hpP, hlP⟩
  rcases Option.isSome_iff_exists.mp hfind_some with ⟨v, hv_find⟩
  rcases find?_range_eq_some_iff.mp hv_find with ⟨hv_lt, hv_pred, hv_min⟩
  have hgetLast : ((sortedForestElems F₁).filter fun x ↦ decide (x ∈ P)).getLast? = some p := by
    rw [hbase, show L₀.filter (fun x ↦ decide (x ∈ P)) = pPref ++ [p] from hpList_eq,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil p [])]; rfl
  have hstep_eq : algRevStep q₁ (F₁, v₁) =
      (F₁.take v ++ (F₁.drop v).map (List.map (cyclicShiftBwd
        (L.filter fun x ↦ decide (x ∈ (F₁.drop v).flatten)))),
        v₁.set v (v₁.getD v 0 + 1)) := by
    rw [algRevStep_def]
    rw [show (algRevState q₁ (F₁, v₁).1 (F₁, v₁).2) = (P, L) from hrevState]
    dsimp only
    rw [hgetLast]; dsimp only; rw [hv_find]
  set S := (F₁.drop v).flatten
  set U' := L.filter fun x ↦ decide (x ∈ S)
  set g := cyclicShiftBwd U'
  set F₀ := F₁.take v ++ (F₁.drop v).map (List.map g)
  set v₀ := v₁.set v (v₁.getD v 0 + 1)
  set L₁ := L₀.filter (fun x ↦ decide (x ∉ P₀)) ++ L₀.filter (fun x ↦ decide (x ∈ P₀))
  have hFsplit : F₁.flatten = (F₁.take v).flatten ++ S := by
    rw [← List.flatten_append, List.take_append_drop]
  have hnd_split := List.nodup_append.mp (hFsplit ▸ hFnd)
  have hpS : p ∈ S := by
    rcases hp_in_F with ⟨w, hw, hpw⟩
    have hw_ge : v ≤ w := by
      by_contra hlt
      have hfl := hv_min w (Nat.lt_of_not_ge hlt)
      dsimp only [pred] at hfl
      rw [getD_eq_getElem F₁ [] hw] at hfl
      simp only [decide_eq_false_iff_not, not_or] at hfl
      by_cases hlP : leader F₁[w] ∈ P
      · exact hfl.2 ⟨hp_max _ hlP, hlP⟩
      · exact hfl.1 ⟨hwtP _ (List.getElem_mem hw)
          ⟨_, leader_mem (hBne _ (List.getElem_mem hw)), hlP⟩ p hpw hpP, hlP⟩
    refine List.mem_flatten.mpr ⟨F₁[w], ?_, hpw⟩
    rw [show F₁[w] = (F₁.drop v)[w - v]'(by simp; omega) by
      rw [List.getElem_drop]; congr 1; omega]
    exact List.getElem_mem _
  have hL_snoc : L = L₁.erase p ++ [p] := by
    have hsnoc := (splitFilter_insert_snoc hL₀_pw hpL₀ (Finset.notMem_erase p P) hp_gt_P₀).1
    rw [Finset.insert_erase hpP] at hsnoc
    exact hL.trans hsnoc.symm
  have hL₁perm : L₁.Perm L₀ := splitFilter_perm hL₀_nd P₀
  have hL₁nd : L₁.Nodup := hL₁perm.nodup_iff.mpr hL₀_nd
  have hmemU' : ∀ x, x ∈ U' ↔ x ∈ S := fun x ↦ by
    simp only [U', List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hxS ↦ hLperm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_right _ hxS))
  have hp_min_L₁ : ∀ x ∈ S, L₁.idxOf p ≤ L₁.idxOf x := fun x hxS ↦ by
    have hxL₀ := hFperm.subset (hFsplit ▸ List.mem_append_right _ hxS)
    by_cases hxP₀ : x ∈ P₀
    · exact le_of_lt ((ltL_iff _ _ _).mp
        (splitFilter_ltL_of_notMem_mem hpL₀ (Finset.notMem_erase p P) hxP₀))
    · rcases eq_or_ne p x with rfl | hne
      · exact le_rfl
      · refine le_of_lt ((ltL_iff _ _ _).mp ((splitFilter_ltL_iff_of_notMem hL₀_pw hpL₀ hxL₀
          (Finset.notMem_erase p P) hxP₀).mpr (lt_of_le_of_ne ?_ hne)))
        have hxP : x ∉ P := fun hx' ↦ hxP₀ (Finset.mem_erase.mpr ⟨hne.symm, hx'⟩)
        have hle_L := drop_min_of_leaders_pairwise hv_lt hpwL hminL x hxS
        have hlv_L₀ := hFperm.subset (List.mem_flatten.mpr
          ⟨F₁[v], List.getElem_mem hv_lt, leader_mem (hBne _ (List.getElem_mem hv_lt))⟩)
        rw [hL] at hle_L
        have ⟨hlv_notP, hlv_le_x⟩ := splitFilter_idxOf_le_notMem hL₀_pw hlv_L₀ hxL₀ hxP hle_L
        dsimp only [pred] at hv_pred
        rw [getD_eq_getElem F₁ [] hv_lt] at hv_pred
        exact (of_decide_eq_true hv_pred).elim (fun ⟨hp_lt, _⟩ ↦ by omega)
          (fun ⟨_, hlv_P⟩ ↦ absurd hlv_P hlv_notP)
  obtain ⟨rest, hL₁_filt⟩ : ∃ rest, L₁.filter (fun x ↦ decide (x ∈ S)) = p :: rest := by
    have hp_L₁ : p ∈ L₁ := hL₁perm.symm.subset hpL₀
    cases hU₁ : L₁.filter (fun x ↦ decide (x ∈ S)) with
    | nil =>
      exact absurd (hU₁ ▸ List.mem_filter.mpr ⟨hp_L₁, decide_eq_true_eq.mpr hpS⟩) List.not_mem_nil
    | cons u₀ rest =>
      refine ⟨rest, congrArg (· :: rest) ?_⟩
      by_contra hne
      have hlt_u : (u₀ :: rest).idxOf u₀ < (u₀ :: rest).idxOf p := by
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne]; exact Nat.succ_pos _
      have := (nodup_sublist_idxOf_lt (hU₁ ▸ List.filter_sublist) hL₁nd List.mem_cons_self
        (hU₁ ▸ List.mem_filter.mpr ⟨hp_L₁, decide_eq_true_eq.mpr hpS⟩)).mp hlt_u
      have hu₀_in : u₀ ∈ L₁.filter (fun x ↦ decide (x ∈ S)) := hU₁ ▸ List.mem_cons_self
      have := hp_min_L₁ u₀ (of_decide_eq_true (List.mem_filter.mp hu₀_in).2)
      omega
  have hU'eq : U' = rest ++ [p] := by
    dsimp only [U']; rw [hL_snoc]; exact filter_erase_snoc_eq hL₁nd hpS hL₁_filt
  have hnd_pr : (p :: rest).Nodup := hL₁_filt ▸ hL₁nd.filter _
  have hnd_U' : (rest ++ [p]).Nodup := (List.perm_append_singleton p rest).nodup_iff.mpr hnd_pr
  have hS_perm_U' : S.Perm (rest ++ [p]) :=
    (List.perm_ext_iff_of_nodup hnd_split.2.1 hnd_U').mpr fun z ↦ by rw [← hU'eq, hmemU']
  have hSg_perm : (S.map g).Perm S := by
    have hp1 := hS_perm_U'.map (cyclicShiftBwd (rest ++ [p]))
    rw [map_cyclicShiftBwd_snoc hnd_pr] at hp1
    simpa [g, hU'eq] using
      hp1.trans ((List.perm_append_singleton p rest).symm.trans hS_perm_U'.symm)
  have hg_mem : ∀ x ∈ rest ++ [p], g x ∈ p :: rest := fun x hx ↦ by
    have hmem := List.mem_map_of_mem (f := cyclicShiftBwd (rest ++ [p])) hx
    rw [map_cyclicShiftBwd_snoc hnd_pr] at hmem
    simpa [g, hU'eq] using hmem
  have hF₀ne : ∀ B ∈ F₀, B ≠ [] := fun B hB ↦ by
    rcases List.mem_append.mp hB with hBt | hBd
    · exact hBne B (List.take_subset v F₁ hBt)
    · rcases List.mem_map.mp hBd with ⟨B₀, hB₀, rfl⟩
      exact mt List.map_eq_nil_iff.mp (hBne B₀ (List.drop_subset v F₁ hB₀))
  have hF₀perm : F₀.flatten.Perm L₀ := by
    have hfl : F₀.flatten = (F₁.take v).flatten ++ S.map g := by
      simp [F₀, List.flatten_append, S]
    rw [hfl]
    exact ((hSg_perm.append_left _).trans (hFsplit ▸ List.Perm.refl _)).trans hFperm
  have hF₀len : F₀.length = F₁.length := by
    simp only [F₀, List.length_append, List.length_map]
    rw [← List.length_append, List.take_append_drop]
  have hlt_L₁_of_ne : ∀ {x y : ℕ}, x ∈ L₁ → y ∈ L₁ → x ≠ p → y ≠ p →
      (L₁.idxOf x < L₁.idxOf y ↔ L.idxOf x < L.idxOf y) := by
    intro x y hxL₁ hyL₁ hxp hyp
    have hx_er : x ∈ L₁.erase p := hL₁nd.mem_erase_iff.mpr ⟨hxp, hxL₁⟩
    have hy_er : y ∈ L₁.erase p := hL₁nd.mem_erase_iff.mpr ⟨hyp, hyL₁⟩
    rw [← nodup_sublist_idxOf_lt List.erase_sublist hL₁nd hx_er hy_er,
      nodup_sublist_idxOf_lt (hL_snoc ▸ List.sublist_append_left _ [p]) hLnd hx_er hy_er]
  have hldr_v_eq : leader (F₀.getD v []) = p := by
    rw [getD_eq_getElem F₀ [] (hF₀len ▸ hv_lt)]
    have hlen_t : (F₁.take v).length = v := List.length_take_of_le (Nat.le_of_lt hv_lt)
    rw [List.getElem_append_right (by omega)]
    simp only [hlen_t, Nat.sub_self, List.getElem_map, List.getElem_drop, Nat.add_zero]
    rw [leader_map_of_ne_nil (hBne _ (List.getElem_mem hv_lt)) g]
    have hl_in_U' : leader F₁[v] ∈ rest ++ [p] := hU'eq ▸ (hmemU' _).mpr
      (List.mem_flatten.mpr ⟨F₁[v],
        by rw [List.drop_eq_getElem_cons hv_lt]; exact List.mem_cons_self,
        leader_mem (hBne _ (List.getElem_mem hv_lt))⟩)
    have hidx0 : (rest ++ [p]).idxOf (leader F₁[v]) = 0 := by
      by_contra hne0
      have hlen_pos : 0 < (rest ++ [p]).length := by simp
      have hu₀_in_U' : (rest ++ [p])[0] ∈ U' := by rw [hU'eq]; exact List.getElem_mem hlen_pos
      have hlt_u' : (rest ++ [p]).idxOf ((rest ++ [p])[0]) <
          (rest ++ [p]).idxOf (leader F₁[v]) := by
        rw [hnd_U'.idxOf_getElem 0 hlen_pos]; exact Nat.pos_of_ne_zero hne0
      have hlt_L := (nodup_sublist_idxOf_lt (hU'eq ▸ List.filter_sublist) hLnd
        (List.getElem_mem hlen_pos) hl_in_U').mp hlt_u'
      have := drop_min_of_leaders_pairwise hv_lt hpwL hminL ((rest ++ [p])[0])
        ((hmemU' _).mp hu₀_in_U')
      omega
    have hi := List.idxOf_lt_length_of_mem hl_in_U'
    have h0 : leader F₁[v] = (rest ++ [p])[0]'(by simp) := by
      rw [← List.getElem_idxOf hi]; simp [hidx0]
    rw [h0, show g = cyclicShiftBwd (rest ++ [p]) by rw [← hU'eq],
      cyclicShiftBwd_snoc_getElem hnd_pr (by simp)]; rfl
  have hprefix_lt_p : ∀ u (hu : u < v), leader F₁[u] ∉ P ∧ leader F₁[u] < p := fun u hu ↦ by
    have huF : u < F₁.length := by omega
    have hfl := hv_min u hu
    dsimp only [pred] at hfl
    rw [getD_eq_getElem F₁ [] huF] at hfl
    simp only [decide_eq_false_iff_not, not_or] at hfl
    by_cases hlP : leader F₁[u] ∈ P
    · exact absurd ⟨hp_max _ hlP, hlP⟩ hfl.2
    · refine ⟨hlP, lt_of_le_of_ne ?_ fun h ↦ hlP (h ▸ hpP)⟩
      by_contra hgt
      exact hfl.1 ⟨Nat.lt_of_not_ge hgt, hlP⟩
  have hp_le_idx_pr : ∀ z ∈ p :: rest, L₁.idxOf p ≤ L₁.idxOf z := fun z hz ↦ by
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact le_rfl
    · have hp_ne_z : p ≠ z := fun h ↦ (List.nodup_cons.mp hnd_pr).1 (by rw [h]; exact hzr)
      have hlt_pr : (p :: rest).idxOf p < (p :: rest).idxOf z := by
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hp_ne_z]; exact Nat.succ_pos _
      exact le_of_lt ((nodup_sublist_idxOf_lt (hL₁_filt ▸ List.filter_sublist) hL₁nd
        List.mem_cons_self hz).mp hlt_pr)
  have ⟨hpwL₁, hminL₁⟩ := shift_preserves_order (F₁ := F₁) (k := v)
    (L := L) (L' := L₁) (U := rest ++ [p]) (U' := p :: rest) (f := g)
    hBne hLnd hL₁nd hpwL hminL (hU'eq ▸ List.filter_sublist) (hL₁_filt ▸ List.filter_sublist)
    (fun x hxS ↦ hU'eq ▸ (hmemU' x).mpr hxS)
    (fun x hx ↦ ⟨hg_mem x hx, by simpa [g, hU'eq] using idxOf_cyclicShiftBwd hnd_pr hx⟩)
    (fun x hx y hy hlt ↦ (hlt_L₁_of_ne
      (hL₁perm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_left _ hx)))
      (hL₁perm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_left _ hy)))
      (fun h ↦ hnd_split.2.2 _ hx _ hpS h) (fun h ↦ hnd_split.2.2 _ hy _ hpS h)).mpr hlt)
    (fun x hx ↦ hLperm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_left _ hx)))
    (fun B₁ hB₁ B₂ hB₂ ↦ by
      rcases List.mem_iff_getElem.mp hB₁ with ⟨u, hu, rfl⟩
      have hu_lt : u < v := by simp at hu; omega
      have huF : u < F₁.length := by omega
      rw [List.getElem_take]
      rcases hprefix_lt_p u hu_lt with ⟨hbu_notP, hbu_lt_p⟩
      have hlt_b₁_p : ltL L₁ (leader F₁[u]) p := (splitFilter_ltL_iff_of_notMem hL₀_pw
        (hFperm.subset (List.mem_flatten.mpr
          ⟨F₁[u], List.getElem_mem huF, leader_mem (hBne _ (List.getElem_mem huF))⟩))
        hpL₀ (fun h ↦ hbu_notP (Finset.mem_of_mem_erase h))
        (Finset.notMem_erase p P)).mpr hbu_lt_p
      have hp_le := hp_le_idx_pr _ (hg_mem _ (hU'eq ▸ (hmemU' _).mpr
        (List.mem_flatten.mpr ⟨B₂, hB₂, leader_mem (hBne _ (List.drop_subset _ _ hB₂))⟩)))
      rw [ltL_iff] at hlt_b₁_p ⊢; omega)
  have hv_valid : IsValidAlgState L₀ q₁ (F₀, v₀, P₀, L₁) := by
    rw [isValidAlgState_iff]; dsimp only
    refine ⟨hF₀ne, hF₀perm, by rw [hF₀len]; simp [v₀, hvlen],
      fun q hq ↦ hPsub q (Finset.mem_of_mem_erase hq), rfl, hpwL₁, hminL₁, ?_, ?_, ?_⟩
    · intro B' hB' ⟨z, hzB', hzP₀⟩ q hqB' hqP₀
      rcases List.mem_append.mp hB' with hBt | hBd
      · exact hwtP B' (List.take_subset _ _ hBt)
          ⟨z, hzB', fun hz' ↦ hzP₀ (Finset.mem_erase.mpr
            ⟨fun h ↦ hnd_split.2.2 z (List.mem_flatten.mpr ⟨B', hBt, hzB'⟩) p hpS h, hz'⟩)⟩
          q hqB' (Finset.mem_of_mem_erase hqP₀)
      · have hlb_L₀ := hF₀perm.subset (List.mem_flatten.mpr ⟨B', hB', leader_mem (hF₀ne B' hB')⟩)
        have hlb_notP₀ := (splitFilter_idxOf_le_notMem hL₀_pw hlb_L₀
          (hF₀perm.subset (List.mem_flatten.mpr ⟨B', hB', hzB'⟩)) hzP₀ (hminL₁ B' hB' z hzB')).1
        rcases List.mem_map.mp hBd with ⟨B, hB, rfl⟩
        have hlb_mem : leader (B.map g) ∈ p :: rest := by
          rw [leader_map_of_ne_nil (hBne _ (List.drop_subset _ _ hB)) g]
          exact hg_mem _ (hU'eq ▸ (hmemU' _).mpr
            (List.mem_flatten.mpr ⟨B, hB, leader_mem (hBne _ (List.drop_subset _ _ hB))⟩))
        have hp_le_lb : p ≤ leader (B.map g) := by
          rcases eq_or_ne p (leader (B.map g)) with heq | hne
          · exact le_of_eq heq
          · exact le_of_lt ((splitFilter_ltL_iff_of_notMem hL₀_pw hpL₀ hlb_L₀
              (Finset.notMem_erase p P) hlb_notP₀).mp ((ltL_iff _ _ _).mpr
              (idxOf_lt_of_le_ne (hL₁perm.symm.subset hpL₀) (hp_le_idx_pr _ hlb_mem) hne)))
        exact lt_of_lt_of_le (hp_gt_P₀ q hqP₀) hp_le_lb
    · have hv_lt_v : v < v₁.length := hvlen ▸ hv_lt
      have hcard : P₀.card + 1 = P.card := Finset.card_erase_add_one hpP
      have hsum_v₀ : v₀.sum = v₁.sum + 1 := by
        dsimp only [v₀]; rw [getD_eq_getElem v₁ 0 hv_lt_v]; exact sum_set_add_one hv_lt_v
      omega
    · intro u hu hldr_notP₀ ⟨q, hqP₀, hldr_lt_q⟩
      rw [hF₀len] at hu
      have hldr_lt_p : leader (F₀.getD u []) < p := hldr_lt_q.trans (hp_gt_P₀ q hqP₀)
      have hlen_t : (F₁.take v).length = v := List.length_take_of_le (Nat.le_of_lt hv_lt)
      have hu_lt_v : u < v := by
        by_contra hge
        have hF₀u_el : F₀[u]'(hF₀len ▸ hu) = F₁[u].map g := by
          rw [List.getElem_append_right (by omega)]
          simp only [hlen_t, List.getElem_map, List.getElem_drop]; congr 2; omega
        have hF₀u : F₀.getD u [] = F₁[u].map g := by
          rw [getD_eq_getElem F₀ [] (hF₀len ▸ hu), hF₀u_el]
        rw [hF₀u] at hldr_notP₀ hldr_lt_p
        have hlb_mem : leader (F₁[u].map g) ∈ p :: rest := by
          rw [leader_map_of_ne_nil (hBne _ (List.getElem_mem hu)) g]
          refine hg_mem _ (hU'eq ▸ (hmemU' _).mpr (List.mem_flatten.mpr ⟨F₁[u], ?_,
            leader_mem (hBne _ (List.getElem_mem hu))⟩))
          rw [show F₁[u] = (F₁.drop v)[u - v]'(by simp; omega) by
            rw [List.getElem_drop]; congr 1; omega]
          exact List.getElem_mem _
        rcases eq_or_ne p (leader (F₁[u].map g)) with heq | hne
        · omega
        · have hmem_u : F₁[u].map g ∈ F₀ := hF₀u_el ▸ List.getElem_mem (hF₀len ▸ hu)
          have hlb_L₀ := hF₀perm.subset
            (List.mem_flatten.mpr ⟨_, hmem_u, leader_mem (hF₀ne _ hmem_u)⟩)
          have := (splitFilter_ltL_iff_of_notMem hL₀_pw hpL₀ hlb_L₀
            (Finset.notMem_erase p P) hldr_notP₀).mp ((ltL_iff _ _ _).mpr
            (idxOf_lt_of_le_ne (hL₁perm.symm.subset hpL₀) (hp_le_idx_pr _ hlb_mem) hne))
          omega
      have hF₀u : F₀.getD u [] = F₁[u] := by
        rw [getD_eq_getElem F₀ [] (hF₀len ▸ hu), List.getElem_append_left (by omega),
          List.getElem_take]
      have hv₀u : v₀.getD u 0 = v₁.getD u 0 := by
        have huv : u < v₀.length := by simp [v₀, hvlen, hu]
        have hu1 : u < v₁.length := hvlen ▸ hu
        rw [getD_eq_getElem v₀ 0 huv, getD_eq_getElem v₁ 0 hu1]
        exact List.getElem_set_ne (ne_of_gt hu_lt_v) huv
      rw [hF₀u] at hldr_lt_q; rw [hv₀u]
      exact hzero u hu (by rw [getD_eq_getElem F₁ [] hu]; exact (hprefix_lt_p u hu_lt_v).1)
        ⟨q, Finset.mem_of_mem_erase hqP₀, by rw [getD_eq_getElem F₁ [] hu]; exact hldr_lt_q⟩
  have hact_v : algActiveIdx F₀ v₀ P₀ = some v := by
    rw [algActiveIdx_def, find?_range_eq_some_iff]
    refine ⟨hF₀len ▸ hv_lt, ?_, fun u hu ↦ ?_⟩
    · simp only [isActiveBlock_apply, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
      refine ⟨⟨p, ?_, Finset.notMem_erase p P⟩, ?_⟩
      · rw [← hldr_v_eq]
        exact leader_mem (hF₀ne _ (by
          rw [getD_eq_getElem F₀ [] (hF₀len ▸ hv_lt)]; exact List.getElem_mem _))
      · rw [getD_eq_getElem v₀ 0 (by simp [v₀, hvlen, hv_lt]),
          List.getElem_set_self (by simpa [hvlen] using hv_lt)]
        exact Nat.succ_pos _
    · have huF : u < F₁.length := by omega
      have hv₀u : v₀.getD u 0 = v₁.getD u 0 := by
        have huv : u < v₀.length := by simp [v₀, hvlen, huF]
        have hu1 : u < v₁.length := hvlen ▸ huF
        rw [getD_eq_getElem v₀ 0 huv, getD_eq_getElem v₁ 0 hu1]
        exact List.getElem_set_ne (ne_of_gt hu) huv
      have hvu0 : v₁.getD u 0 = 0 := hzero u huF
        (by rw [getD_eq_getElem F₁ [] huF]; exact (hprefix_lt_p u hu).1)
        ⟨p, hpP, by rw [getD_eq_getElem F₁ [] huF]; exact (hprefix_lt_p u hu).2⟩
      rw [isActiveBlock_apply, hv₀u, hvu0]; simp
  have hfwd : algStep (F₀, v₀, P₀, L₁) = (F₁, v₁, P, L) := by
    rw [algStep_def]; dsimp only; rw [hact_v]; dsimp only; rw [hldr_v_eq]
    have hlen_t : (F₁.take v).length = v := List.length_take_of_le (Nat.le_of_lt hv_lt)
    have htakeF₀ : F₀.take v = F₁.take v := by simp [F₀, hlen_t]
    have hdropF₀ : F₀.drop v = (F₁.drop v).map (List.map g) := by simp [F₀, hlen_t]
    have hU_eq : L₁.filter (fun x ↦ decide (x ∈ (F₀.drop v).flatten)) = p :: rest := by
      have hmem_fl : ∀ x, x ∈ (F₀.drop v).flatten ↔ x ∈ S := fun x ↦ by
        rw [hdropF₀, flatten_map_map]; exact hSg_perm.mem_iff
      rw [List.filter_congr fun x _ ↦ decide_eq_decide.mpr (hmem_fl x), hL₁_filt]
    rw [hU_eq, htakeF₀, hdropF₀]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Finset.insert_erase hpP) hL_snoc.symm))
    · have hid : ((F₁.drop v).map (List.map g)).map (List.map (cyclicShiftFwd (p :: rest))) =
          F₁.drop v := by
        rw [List.map_map]
        exact List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by
          simp only [List.getElem_map, Function.comp_apply]
          exact List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ by
            simp only [List.getElem_map]
            simpa [g, hU'eq] using cyclicShiftFwd_cyclicShiftBwd hnd_pr _
      rw [hid, List.take_append_drop]
    · have hv_lt_v : v < v₁.length := hvlen ▸ hv_lt
      rw [getD_eq_getElem v₀ 0 (by simp [v₀, hv_lt_v]),
        List.getElem_set_self (by simpa using hv_lt_v),
        Nat.add_sub_cancel, List.set_set, getD_eq_getElem v₁ 0 hv_lt_v, List.set_getElem_self]
  exact ⟨(F₀, v₀, P₀, L₁), by rw [hstep_eq], by rw [hstep_eq], hv_valid, hfwd,
    Finset.card_erase_add_one hpP⟩

private lemma phiInvMap_mem_and_phiMap_phiInvMap {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x) :
    phiInvMap q x ∈ dcfRefinedSet q s k l m ∧ phiMap s (phiInvMap q x) = x := by
  rcases isValidAlgState_of_isInPhiImage hx with ⟨hvalid_end, hterm_end⟩
  rcases x with ⟨F, v, A⟩
  rw [isInPhiImage_def, isOrderedChainForest_iff] at hx
  dsimp only at hx hvalid_end hterm_end
  rcases hx with ⟨⟨hFne, hFperm⟩, hvlen, hAsub, hsplit, hF₂wt0, hdec, hFlen, hgam, hex_j⟩
  set F₁ := nonDistPart F A
  set F₂ := distPart F A
  set r := F₁.length
  set v₁ := v.take r
  set v₂ := v.drop r
  set q₁ := q - A.card - v₂.sum
  set L₀ := initOrderList s A
  set PL := algRevState q₁ F₁ v₁
  have hL₀_pw : L₀.Pairwise (· < ·) := by
    rw [show L₀ = (List.range' 1 s).filter (fun x ↦ decide (x ∉ A)) from initOrderList_def s A]
    exact (List.pairwise_lt_range').filter _
  have hL₀_pos : ∀ z ∈ L₀, 1 ≤ z := fun z hz ↦ by
    rw [show L₀ = (List.range' 1 s).filter (fun x ↦ decide (x ∉ A)) from
      initOrderList_def s A] at hz
    rcases List.mem_range'.mp (List.mem_filter.mp hz).1 with ⟨_, _, rfl⟩; omega
  have hrev_shift : ∀ n fv, algRevIter q₁ (n + 1) fv = algRevIter q₁ n (algRevStep q₁ fv) := by
    intro n fv; induction n with
    | zero => rw [algRevIter_succ, algRevIter_zero, algRevIter_zero]
    | succ n ih => rw [algRevIter_succ, ih, ← algRevIter_succ]
  have hiter : ∀ n (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ),
      IsValidAlgState L₀ q₁ st → st.2.2.1.card = n →
      ∃ st₀ : List (List ℕ) × List ℕ × Finset ℕ × List ℕ,
        st₀.1 = (algRevIter q₁ n (st.1, st.2.1)).1 ∧
        st₀.2.1 = (algRevIter q₁ n (st.1, st.2.1)).2 ∧
        IsValidAlgState L₀ q₁ st₀ ∧
        st₀.2.2.1 = ∅ ∧
        algIter n st₀ = st ∧
        st₀.1.map List.length = st.1.map List.length := by
    intro n; induction n with
    | zero =>
      intro st hvs hcard0
      exact ⟨st, (congrArg Prod.fst (algRevIter_zero q₁ (st.1, st.2.1))).symm,
        (congrArg Prod.snd (algRevIter_zero q₁ (st.1, st.2.1))).symm,
        hvs, Finset.card_eq_zero.mp hcard0, algIter_zero st, rfl⟩
    | succ n ih =>
      intro st hvs hcard
      rcases algStep_algRevStep_of_valid hL₀_pw hL₀_pos hvs (Finset.card_pos.mp (by omega)) with
        ⟨st', h1, h2, hvs', hstep', hcard'⟩
      rcases ih st' hvs' (by omega) with ⟨st₀, hs1, hs2, hvs₀, hP₀, hit₀, hmap₀⟩
      have hrev_eq : algRevIter q₁ (n + 1) (st.1, st.2.1) =
          algRevIter q₁ n (st'.1, st'.2.1) := by
        rw [hrev_shift, show algRevStep q₁ (st.1, st.2.1) = (st'.1, st'.2.1) from
          Prod.ext h1.symm h2.symm]
      exact ⟨st₀, by rw [hrev_eq, hs1], by rw [hrev_eq, hs2], hvs₀, hP₀,
        by rw [algIter_succ, hit₀, hstep'],
        by rw [hmap₀, ← hstep', algStep_map_length]⟩
  have hcard_eq : PL.1.card = q₁ - v₁.sum := by
    have := ((isValidAlgState_iff L₀ q₁ (F₁, v₁, PL.1, PL.2)).mp hvalid_end).2.2.2.2.2.2.2.2.1
    dsimp only at this; omega
  rcases hiter (q₁ - v₁.sum) (F₁, v₁, PL.1, PL.2) hvalid_end hcard_eq with
    ⟨st₀, hst₀_1, hst₀_2, hvs₀_st, hP₀, hit₀, hmap₀⟩
  have hvs₀ := (isValidAlgState_iff L₀ q₁ st₀).mp hvs₀_st
  dsimp only at hvs₀
  have hst₀_L : st₀.2.2.2 = L₀ := by
    have hL := hvs₀.2.2.2.2.1; rw [hP₀] at hL; simpa using hL
  have hst₀_sum : st₀.2.1.sum = q₁ := by
    have := hvs₀.2.2.2.2.2.2.2.2.1; rw [hP₀, Finset.card_empty, Nat.zero_add] at this; exact this
  have halgRun_st₀ : algRun st₀ = (F₁, v₁, PL.1, PL.2) := by
    have hadd : ∀ a b t, algIter (a + b) t = algIter a (algIter b t) := by
      intro a b t; induction a with
      | zero => simp
      | succ a iha => rw [Nat.succ_add, algIter_succ, algIter_succ, iha]
    have hge : q₁ - v₁.sum ≤ st₀.2.1.sum := by omega
    rw [algRun_def, show st₀.2.1.sum = (st₀.2.1.sum - (q₁ - v₁.sum)) + (q₁ - v₁.sum) by omega,
      hadd, hit₀, algIter_eq_of_none hterm_end]
  set gw := algRevRun q₁ (F₁, v₁)
  have hgw_1 : st₀.1 = gw.1 := by rw [hst₀_1, show gw = _ from algRevRun_def q₁ (F₁, v₁)]
  have hgw_2 : st₀.2.1 = gw.2 := by rw [hst₀_2, show gw = _ from algRevRun_def q₁ (F₁, v₁)]
  have hgw_eq : st₀ = (gw.1, gw.2, ∅, L₀) :=
    Prod.ext hgw_1 (Prod.ext hgw_2 (Prod.ext hP₀ hst₀_L))
  have hgw_disj : ∀ B ∈ gw.1, ∀ z ∈ B, z ∉ A := fun B hB z hz ↦ by
    have hm := hvs₀.2.1.subset (List.mem_flatten.mpr ⟨B, hgw_1.symm ▸ hB, hz⟩)
    rw [show L₀ = (List.range' 1 s).filter (fun x ↦ decide (x ∉ A)) from
      initOrderList_def s A] at hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hF₂_in : ∀ C ∈ F₂, ∀ z ∈ C, z ∈ A := fun C hC z hz ↦ by
    rw [show F₂ = F.filter (fun B ↦ decide (∀ y ∈ B, y ∈ A)) from distPart_def F A] at hC
    exact of_decide_eq_true (List.mem_filter.mp hC).2 z hz
  have hne_gw : ∀ B ∈ gw.1 ++ F₂, B ≠ [] := fun B hB ↦
    (List.mem_append.mp hB).elim (fun h1 ↦ hvs₀.1 B (hgw_1.symm ▸ h1))
      (fun h2 ↦ hFne B (hsplit ▸ List.mem_append_right _ h2))
  have ⟨hnd_inv, hd_inv⟩ := nonDistPart_distPart_of_split hne_gw hgw_disj hF₂_in
  have hgw_map_len : (gw.1 ++ F₂).map List.length = F.map List.length := by
    rw [List.map_append, ← hgw_1, hmap₀, ← List.map_append, ← hsplit]
  have hgw_len : gw.1.length = r := by
    have := congrArg List.length hmap₀; simpa [hgw_1, r] using this
  have hgw_vlen : gw.2.length = r := by rw [← hgw_2, hvs₀.2.2.1, hgw_1, hgw_len]
  have hperm_inv : (gw.1 ++ F₂).flatten.Perm (List.range' 1 s) := by
    have hL₀_def : L₀ = (List.range' 1 s).filter (fun x ↦ decide (x ∉ A)) := initOrderList_def s A
    have hF₁_perm : (nonDistPart F A).flatten.Perm
        ((List.range' 1 s).filter fun x ↦ decide (x ∉ A)) := by
      rw [← initOrderList_def]; exact nonDistPart_flatten_perm hFperm hsplit
    rw [List.flatten_append, ← hgw_1]
    exact (((hL₀_def ▸ hvs₀.2.1).trans hF₁_perm.symm).append_right
      F₂.flatten).trans (by rw [← List.flatten_append, ← hsplit]; exact hFperm)
  have hgw_wt0 : ∀ B ∈ gw.1, blockWeight B = 0 := fun B hB ↦ by
    have hB₀ : B ∈ st₀.1 := hgw_1.symm ▸ hB
    have hBne₀ := hvs₀.1 B hB₀
    rw [blockWeight_eq_zero_iff_forall_le hBne₀]
    intro z hz
    rcases eq_or_ne (leader B) z with heq | hne
    · exact le_of_eq heq
    · have hmin := hvs₀.2.2.2.2.2.2.1 B hB₀ z hz
      rw [hst₀_L] at hmin
      exact le_of_lt ((pairwise_lt_idxOf_lt_iff hL₀_pw
        (hvs₀.2.1.subset (List.mem_flatten.mpr ⟨B, hB₀, leader_mem hBne₀⟩))
        (hvs₀.2.1.subset (List.mem_flatten.mpr ⟨B, hB₀, hz⟩))).mp
        (idxOf_lt_of_le_ne (hvs₀.2.1.subset (List.mem_flatten.mpr ⟨B, hB₀, leader_mem hBne₀⟩))
          hmin hne))
  have hgw_inc : (gw.1.map leader).Pairwise (· < ·) := by
    rw [← hgw_1, List.pairwise_iff_getElem]
    intro a b ha hb hab
    have hltL := List.pairwise_iff_getElem.mp hvs₀.2.2.2.2.2.1 a b ha hb hab
    simp only [List.length_map, List.getElem_map] at ha hb hltL ⊢
    rw [hst₀_L, ltL_iff] at hltL
    exact (pairwise_lt_idxOf_lt_iff hL₀_pw
      (hvs₀.2.1.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem ha, leader_mem (hvs₀.1 _ (List.getElem_mem ha))⟩))
      (hvs₀.2.1.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem hb, leader_mem (hvs₀.1 _ (List.getElem_mem hb))⟩))).mp hltL
  have hq_ge : A.card + v₂.sum ≤ q := by
    rcases hex_j with ⟨j, -, -, -, -, -, hsq⟩
    change forestWeight (F₁.take (r - j)) + ((F₁.drop (r - j)).map List.length).sum +
      (v₁.drop (r - j)).sum + A.card + v₂.sum = q at hsq
    omega
  have hinv_eq : phiInvMap q (F, v, A) = (gw.1 ++ F₂, gw.2 ++ v₂, A) := by
    rw [phiInvMap_def]
  refine ⟨?_, ?_⟩
  · rw [hinv_eq, mem_dcfRefinedSet_iff, isADistinguished_iff, isOrderedChainForest_iff]
    dsimp only
    rw [hnd_inv, hd_inv]
    have hr_le : r ≤ v.length := by rw [hvlen, hsplit, List.length_append]; omega
    have hFl : r + F₂.length = F.length := by rw [← List.length_append, ← hsplit]
    have hgw_sum_eq : gw.2.sum = q - A.card - v₂.sum := by
      rw [← hgw_2]; exact hst₀_sum
    refine ⟨⟨⟨hne_gw, hperm_inv⟩, hAsub, rfl,
      fun B hB ↦ (List.mem_append.mp hB).elim (hgw_wt0 B) (hF₂wt0 B), hgw_inc, hdec⟩,
      by rw [List.length_append, List.length_append, hgw_vlen, hgw_len, List.length_drop]; omega,
      by rw [List.sum_append, hgw_sum_eq]; omega,
      by rw [List.length_append, hgw_len, hFl, hFlen],
      (gamma_eq_of_map_length_eq hgw_map_len l).trans hgam⟩
  · rw [hinv_eq, phiMap_def]
    dsimp only
    rw [algInitState_def]
    dsimp only
    rw [hnd_inv, hd_inv, hgw_len, List.take_left' hgw_vlen, List.drop_left' hgw_vlen, ← hgw_eq,
      halgRun_st₀]
    exact Prod.ext hsplit.symm (Prod.ext (List.take_append_drop r v) rfl)

/-- **Proposition 3.9** (`\label{prop:phi-bijection}`, unrefined): `phiMap s` restricts to a
bijection from `dcfSet q s` onto its image `phiMap s '' dcfSet q s`. -/
theorem bijOn_phiMap_dcfSet (q s : ℕ) :
    Set.BijOn (phiMap s) (dcfSet q s : Set (List (List ℕ) × List ℕ × Finset ℕ))
      ((phiMap s) '' (dcfSet q s : Set (List (List ℕ) × List ℕ × Finset ℕ))) :=
  ⟨Set.mapsTo_image _ _, fun _ hx _ hy hxy ↦ by
    rw [← phiInvMap_phiMap (Finset.mem_coe.mp hx), hxy, phiInvMap_phiMap (Finset.mem_coe.mp hy)],
    Set.surjOn_image _ _⟩

/-- **Proposition 3.9** (`\label{prop:phi-bijection}`, refined): `phiMap s` restricts to a
bijection from `dcfRefinedSet q s k l m` onto its image. -/
theorem bijOn_phiMap_dcfRefinedSet (q s k l m : ℕ) :
    Set.BijOn (phiMap s) (dcfRefinedSet q s k l m : Set (List (List ℕ) × List ℕ × Finset ℕ))
      ((phiMap s) '' (dcfRefinedSet q s k l m : Set (List (List ℕ) × List ℕ × Finset ℕ))) :=
  ⟨Set.mapsTo_image _ _, fun _ hx _ hy hxy ↦ by
    have hx' := (Finset.mem_filter.mp (dcfRefinedSet_def q s k l m ▸ Finset.mem_coe.mp hx)).1
    have hy' := (Finset.mem_filter.mp (dcfRefinedSet_def q s k l m ▸ Finset.mem_coe.mp hy)).1
    rw [← phiInvMap_phiMap hx', hxy, phiInvMap_phiMap hy'], Set.surjOn_image _ _⟩

/-- Cardinality of the Finset image `(dcfRefinedSet q s k l m).image (phiMap s)`. -/
theorem card_image_phiMap_dcfRefinedSet (q s k l m : ℕ) :
    ((dcfRefinedSet q s k l m).image (phiMap s)).card = (dcfRefinedSet q s k l m).card :=
  Finset.card_image_of_injOn (bijOn_phiMap_dcfRefinedSet q s k l m).injOn

/-- **Proposition 3.10**: an element `x` belongs to the image
`(dcfRefinedSet q s k l m).image (phiMap s)` if and only if `IsInPhiImage q s k l m x`. -/
theorem mem_image_phiMap_dcfRefinedSet_iff {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} :
    x ∈ (dcfRefinedSet q s k l m).image (phiMap s) ↔ IsInPhiImage q s k l m x := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ isInPhiImage_of_mem_dcfRefinedSet hy,
    fun hx ↦ ⟨phiInvMap q x, phiInvMap_mem_and_phiMap_phiInvMap hx⟩⟩

/-- **Proposition 5.14**: `phiMap s` restricts to a bijection
from `dcfOneSet q s k l m` onto its image. -/
theorem bijOn_phiMap_dcfOneSet (q s k l m : ℕ) :
    Set.BijOn (phiMap s) (dcfOneSet q s k l m : Set (List (List ℕ) × List ℕ × Finset ℕ))
      ((phiMap s) '' (dcfOneSet q s k l m : Set (List (List ℕ) × List ℕ × Finset ℕ))) :=
  ⟨Set.mapsTo_image _ _, fun _ hx _ hy hxy ↦
    (bijOn_phiMap_dcfRefinedSet q s k l m).injOn
      (Finset.mem_coe.mpr (mem_dcfOneSet_iff.mp (Finset.mem_coe.mp hx)).1)
      (Finset.mem_coe.mpr (mem_dcfOneSet_iff.mp (Finset.mem_coe.mp hy)).1) hxy,
    Set.surjOn_image _ _⟩

/-- Cardinality of the Finset image `(dcfOneSet q s k l m).image (phiMap s)`. -/
theorem card_image_phiMap_dcfOneSet (q s k l m : ℕ) :
    ((dcfOneSet q s k l m).image (phiMap s)).card = (dcfOneSet q s k l m).card :=
  Finset.card_image_of_injOn (bijOn_phiMap_dcfOneSet q s k l m).injOn

/-- Predicate characterizing elements of the upper-bound image $\phi(DCF^1(q, s, k, \ell, m))$
(Proposition 5.15). When `x.2.1.getLastD 0 = 0` and `(distPart x.1 x.2.2) ≠ []` (guaranteed by
`1 ∈ (distPart x.1 x.2.2).getLastD []`), the final distinguished value $\gamma_p$ vanishes, so
$\sum_{i=1}^{p-1} \gamma_i = \sum_{i=1}^p \gamma_i$. -/
def IsInPhiOneImage (q s k l m : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) : Prop :=
  IsInPhiImage q s k l m x ∧ 1 ∈ (distPart x.1 x.2.2).getLastD [] ∧
    x.2.1.getLastD 0 = 0 ∧ HasLeaderAtPos x.1 k m l

theorem isInPhiOneImage_def (q s k l m : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    IsInPhiOneImage q s k l m x = (IsInPhiImage q s k l m x ∧
      1 ∈ (distPart x.1 x.2.2).getLastD [] ∧ x.2.1.getLastD 0 = 0 ∧
      HasLeaderAtPos x.1 k m l) := by rfl

private lemma one_in_last_dist_and_zero_iff {s : ℕ} {F : List (List ℕ)} {v : List ℕ}
    {A : Finset ℕ} (hF : IsOrderedChainForest s F) (hvlen : v.length = F.length)
    (hA : A ⊆ Finset.Icc 1 s) (hsplit : F = nonDistPart F A ++ distPart F A)
    (hF₂wt0 : ∀ C ∈ distPart F A, blockWeight C = 0)
    (hdec : ((distPart F A).map leader).Pairwise (· > ·)) :
    (1 ∈ A ∧ ∀ p ∈ F.zip v, 1 ∈ p.1 → p.2 = 0) ↔
      (1 ∈ (distPart F A).getLastD [] ∧ v.getLastD 0 = 0) := by
  have ⟨hFne, hFperm⟩ := (isOrderedChainForest_iff s F).mp hF
  have hFnd : F.flatten.Nodup := hF.nodup_flatten
  set F₁ := nonDistPart F A; set F₂ := distPart F A
  have hpos : ∀ B ∈ F, ∀ y ∈ B, 1 ≤ y := fun B hB y hy ↦ (Finset.mem_Icc.mp (hF.mem_Icc hB hy)).1
  constructor
  · rintro ⟨h1A, hzip0⟩
    have h1F : 1 ∈ F.flatten :=
      hFperm.symm.subset (List.mem_range'.mpr ⟨0, (Finset.mem_Icc.mp (hA h1A)).2, rfl⟩)
    rw [hsplit, List.flatten_append, List.mem_append] at h1F
    have h1F₂ : 1 ∈ F₂.flatten := h1F.resolve_left fun h1F₁ ↦ by
      rcases List.mem_flatten.mp h1F₁ with ⟨B, hB, h1B⟩
      rw [show F₁ = F.filter (fun B ↦ decide (∀ z ∈ B, z ∉ A)) from nonDistPart_def F A] at hB
      exact of_decide_eq_true (List.mem_filter.mp hB).2 1 h1B h1A
    rcases List.mem_flatten.mp h1F₂ with ⟨C, hC, h1C⟩
    rcases List.mem_iff_getElem.mp hC with ⟨t, ht, rfl⟩
    have hCne := hFne F₂[t] (hsplit ▸ List.mem_append_right _ (List.getElem_mem ht))
    have hldr1 : leader F₂[t] = 1 := by
      have := (blockWeight_eq_zero_iff_forall_le hCne).mp (hF₂wt0 _ (List.getElem_mem ht)) 1 h1C
      have := hpos _ (hsplit ▸ List.mem_append_right _ (List.getElem_mem ht)) _ (leader_mem hCne)
      omega
    have ht_last : t + 1 = F₂.length := by
      by_contra hne; have hlt_t : t + 1 < F₂.length := by omega
      have hgt := List.pairwise_iff_getElem.mp hdec t (t + 1)
        (by simpa using ht) (by simpa using hlt_t) (by omega)
      simp only [List.getElem_map] at hgt
      have := hpos _ (hsplit ▸ List.mem_append_right _ (List.getElem_mem hlt_t)) _
        (leader_mem (hFne _ (hsplit ▸ List.mem_append_right _ (List.getElem_mem hlt_t)))); omega
    have hF₂ne : F₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlastF₂ : F₂.getLastD [] = F₂[t] := by
      rw [getLastD_eq_getLast [] hF₂ne, List.getLast_eq_getElem]; congr 1; omega
    have hFl_eq : F.length = F₁.length + F₂.length := by rw [hsplit, List.length_append]
    have hvne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_idx : F₁.length + t = F.length - 1 := by omega
    have hFlast : F[v.length - 1]'(by omega) = F₂[t] := by
      have h1 : (F₁ ++ F₂)[F₁.length + t]'(by rw [List.length_append]; omega) = F₂[t] := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
      simpa [hvlen, ← hlast_idx, ← hsplit] using h1
    refine ⟨hlastF₂ ▸ h1C, ?_⟩
    rw [getLastD_eq_getLast 0 hvne, List.getLast_eq_getElem]
    refine hzip0 (F[v.length - 1]'(by omega), v[v.length - 1]'(by omega)) ?_ (hFlast ▸ h1C)
    have hzlen : v.length - 1 < (F.zip v).length := by simp [hvlen]; omega
    simpa [List.getElem_zip] using (List.getElem_mem hzlen)
  · rintro ⟨h1last, hvlast⟩
    have hF₂ne : F₂ ≠ [] := fun hnil ↦ by rw [hnil] at h1last; cases h1last
    have hlast_mem : F₂.getLastD [] ∈ F₂ := by
      rw [getLastD_eq_getLast [] hF₂ne]; exact List.getLast_mem hF₂ne
    have h1A : 1 ∈ A := by
      have hm : F₂.getLastD [] ∈ F.filter (fun B ↦ decide (∀ z ∈ B, z ∈ A)) := by
        rwa [← distPart_def]
      exact of_decide_eq_true (List.mem_filter.mp hm).2 1 h1last
    refine ⟨h1A, fun p hp h1p ↦ ?_⟩
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    simp only [List.length_zip, hvlen, min_self] at hi; simp only [List.getElem_zip] at h1p ⊢
    have hvne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlastF_eq : F[F.length - 1]'(by omega) = F₂.getLastD [] := by
      rw [getLastD_eq_getLast [] hF₂ne, List.getLast_eq_getElem]
      have hpos₂ := List.length_pos_of_ne_nil hF₂ne
      have h1 : (F₁ ++ F₂)[F₁.length + (F₂.length - 1)]'(by rw [List.length_append]; omega) =
          F₂[F₂.length - 1]'(by omega) := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
      have hidx_eq : F.length - 1 = F₁.length + (F₂.length - 1) := by
        rw [hsplit, List.length_append]; omega
      simpa [← hidx_eq, ← hsplit] using h1
    have hi_eq : i = F.length - 1 := by
      by_contra hne
      exact nodup_flatten_disjoint_idx hFnd hi (by omega) hne h1p (hlastF_eq ▸ h1last)
    rw [getLastD_eq_getLast 0 hvne, List.getLast_eq_getElem] at hvlast
    simpa [show i = v.length - 1 by omega] using hvlast

private lemma phiMap_dist_and_getLastD {q s : ℕ} {y : List (List ℕ) × List ℕ × Finset ℕ}
    (hy : y ∈ dcfSet q s) (hF₂ne : distPart y.1 y.2.2 ≠ []) :
    distPart (phiMap s y).1 (phiMap s y).2.2 = distPart y.1 y.2.2 ∧
      (phiMap s y).2.1.getLastD 0 = y.2.1.getLastD 0 := by
  rcases mem_dcfSet_iff.mp hy with ⟨hy_ad, hvlen, _⟩
  have hsplit_y := (isADistinguished_iff s y.1 y.2.2).mp hy_ad |>.2.2.1
  have hv_y := (isValidAlgState_iff (initOrderList s y.2.2) (algInitState s y).2.1.sum
    (algRun (algInitState s y))).mp
    (by rw [algRun_def]; exact isValidAlgState_algIter hy (algInitState s y).2.1.sum)
  dsimp only at hv_y
  have hne_app : ∀ B ∈ (algRun (algInitState s y)).1 ++ distPart y.1 y.2.2, B ≠ [] := fun B hB ↦
    (List.mem_append.mp hB).elim (hv_y.1 B) fun h2 ↦
      ((isOrderedChainForest_iff s y.1).mp ((isADistinguished_iff s y.1 y.2.2).mp hy_ad).1).1 B
        (hsplit_y ▸ List.mem_append_right _ h2)
  refine ⟨by
    rw [phiMap_def]; dsimp only
    exact (nonDistPart_distPart_of_split hne_app
      (fun B hB z hz ↦ by
        have hm := hv_y.2.1.subset (List.mem_flatten.mpr ⟨B, hB, hz⟩)
        rw [initOrderList_def] at hm
        exact of_decide_eq_true (List.mem_filter.mp hm).2)
      (fun C hC z hz ↦ by
        rw [distPart_def] at hC; exact of_decide_eq_true (List.mem_filter.mp hC).2 z hz)).2, ?_⟩
  have hlen_split :
      y.1.length = (nonDistPart y.1 y.2.2).length + (distPart y.1 y.2.2).length := by
    conv_lhs => rw [hsplit_y, List.length_append]
  have hv_drop_ne : y.2.1.drop (nonDistPart y.1 y.2.2).length ≠ [] :=
    List.ne_nil_of_length_pos (by
      rw [List.length_drop, hvlen, hlen_split]; have := List.length_pos_of_ne_nil hF₂ne; omega)
  rw [phiMap_def]; dsimp only
  conv_rhs => rw [← List.take_append_drop (nonDistPart y.1 y.2.2).length y.2.1]
  rw [getLastD_eq_getLast 0 (List.append_ne_nil_of_right_ne_nil _ hv_drop_ne),
    List.getLast_append_of_ne_nil _ hv_drop_ne,
    getLastD_eq_getLast 0 (List.append_ne_nil_of_right_ne_nil _ hv_drop_ne),
    List.getLast_append_of_ne_nil _ hv_drop_ne]

/-- **Proposition 5.15**: an element `x` belongs to the image
`(dcfOneSet q s k l m).image (phiMap s)` if and only if `IsInPhiOneImage q s k l m x`. -/
theorem mem_image_phiMap_dcfOneSet_iff {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} :
    x ∈ (dcfOneSet q s k l m).image (phiMap s) ↔ IsInPhiOneImage q s k l m x := by
  rw [Finset.mem_image, isInPhiOneImage_def]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases mem_dcfOneSet_iff.mp hy with ⟨hy_ref, h1A, hpos, hzip0⟩
    have hy_ad := (isADistinguished_iff s y.1 y.2.2).mp (mem_dcfRefinedSet_iff.mp hy_ref).1
    have ⟨h1last_y, hvlast_y⟩ := (one_in_last_dist_and_zero_iff hy_ad.1
      (mem_dcfRefinedSet_iff.mp hy_ref).2.1 hy_ad.2.1 hy_ad.2.2.1
      (fun C hC ↦ hy_ad.2.2.2.1 C (hy_ad.2.2.1 ▸ List.mem_append_right _ hC))
      hy_ad.2.2.2.2.2).mp ⟨h1A, hzip0⟩
    have hy_dcf := (Finset.mem_filter.mp (dcfRefinedSet_def q s k l m ▸ hy_ref)).1
    have ⟨hd_eq, hlast_eq⟩ := phiMap_dist_and_getLastD (s := s) hy_dcf
      (fun hnil ↦ by rw [hnil] at h1last_y; cases h1last_y)
    exact ⟨isInPhiImage_of_mem_dcfRefinedSet hy_ref, hd_eq ▸ h1last_y,
      hlast_eq.trans hvlast_y, (hasLeaderAtPos_phiMap_iff hy_ad.2.2.1).mpr hpos⟩
  · rintro ⟨hx_img, h1last, hvlast, hpos⟩
    rcases phiInvMap_mem_and_phiMap_phiInvMap hx_img with ⟨hinv_ref, hphi_inv⟩
    have hinv_dcf := (Finset.mem_filter.mp (dcfRefinedSet_def q s k l m ▸ hinv_ref)).1
    refine ⟨phiInvMap q x, mem_dcfOneSet_iff.mpr ⟨hinv_ref, ?_⟩, hphi_inv⟩
    have had_inv := (isADistinguished_iff s (phiInvMap q x).1 (phiInvMap q x).2.2).mp
      (mem_dcfRefinedSet_iff.mp hinv_ref).1
    have hF₂ne_inv : distPart (phiInvMap q x).1 (phiInvMap q x).2.2 ≠ [] := fun hnil ↦ by
      have hd_x : distPart x.1 x.2.2 = [] := by
        rw [← hphi_inv, phiMap_def]; dsimp only
        rw [hnil, List.append_nil, distPart_def, List.filter_eq_nil_iff]
        have hv_inv := (isValidAlgState_iff (initOrderList s (phiInvMap q x).2.2)
          (algInitState s (phiInvMap q x)).2.1.sum
          (algRun (algInitState s (phiInvMap q x)))).mp
          (by rw [algRun_def]; exact isValidAlgState_algIter (s := s) hinv_dcf _)
        dsimp only at hv_inv
        intro B hB; cases hBnil : B with
        | nil => exact absurd hBnil (hv_inv.1 B hB)
        | cons b bs =>
          simp only [decide_eq_true_eq, not_forall]
          have hm := hv_inv.2.1.subset (List.mem_flatten.mpr
            ⟨_, hBnil ▸ hB, List.mem_cons_self⟩)
          rw [initOrderList_def] at hm
          exact ⟨b, List.mem_cons_self, of_decide_eq_true (List.mem_filter.mp hm).2⟩
      rw [hd_x] at h1last; cases h1last
    have ⟨hd_eq, hlast_eq⟩ := phiMap_dist_and_getLastD (s := s) hinv_dcf hF₂ne_inv
    rw [hphi_inv] at hd_eq hlast_eq
    have ⟨h1A_inv, hzip0_inv⟩ := (one_in_last_dist_and_zero_iff had_inv.1
      (mem_dcfRefinedSet_iff.mp hinv_ref).2.1 had_inv.2.1 had_inv.2.2.1
      (fun C hC ↦ had_inv.2.2.2.1 C (had_inv.2.2.1 ▸ List.mem_append_right _ hC))
      had_inv.2.2.2.2.2).mpr ⟨hd_eq.symm ▸ h1last, hlast_eq.symm.trans hvlast⟩
    exact ⟨h1A_inv, by rwa [← hasLeaderAtPos_phiMap_iff (s := s) had_inv.2.2.1, hphi_inv],
      hzip0_inv⟩

end Papers.arxiv_2311_01640
