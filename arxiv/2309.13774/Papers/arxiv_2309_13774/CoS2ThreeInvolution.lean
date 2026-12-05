module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v1),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.CoS2ThreePool
import Mathlib.Tactic.Ring

/-!
# Right-to-Left Sign-Reversing Involution on 3-State CoS-2 Walks

Constructs the sign-reversing involution `cos2ThreeInvolution` (`main.tex:102`, `N = 1`) on
`WalkStepSeq n (2 * n - 1)` satisfying `IsCoS2ThreeWalk hn P`: scanning right-to-left via
`stepFromRightThree` and `transformHeadThree`, splitting or merging cycles at the first repeated
vertex and rescheduling the suffix pool via `schedulePool`.

## Main declarations

- `Papers.arxiv_2309_13774.cos2ThreeInvolutionList`: Right-to-left split/merge involution on
  cycle lists.
- `Papers.arxiv_2309_13774.cos2ThreeInvolution`, `cos2ThreeInvolution_isWalk`,
  `cos2ThreeInvolution_involutive`, `cos2ThreeInvolution_fixed_iff`,
  `cos2ThreeInvolution_weight`, `cos2ThreeInvolution_length`: Walk-level sign-reversing involution
  preserving propagator weight and flipping cycle-count parity on non-nodup walks.

## Source correspondence

- `main.tex` (`\label{subsec:approach2}`, line 102)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Head transformation (`transformHeadThree`) and right-to-left scan -/

private def transformHeadThree {n : ℕ} (P : Pairing n) (cnt : Fin n → ℕ)
    (c : List (Fin (2 * n))) (rest : List (List (Fin (2 * n)))) : List (List (Fin (2 * n))) :=
  match findFirstBadAux rest [] c with
  | none => c :: rest
  | some (Sum.inl (aPre, v, mid, b)) =>
    let c' := aPre ++ [v] ++ b
    c' :: schedulePool P (fun p ↦ cnt p + pairCount P c' p) (rest ++ [v :: mid])
  | some (Sum.inr (a, v, b, p1, q, p2)) =>
    let c' := a ++ rotateTo v q ++ [v] ++ b
    c' :: schedulePool P (fun p ↦ cnt p + pairCount P c' p) (p1 ++ p2)

private lemma transformHeadThree_weight {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (cnt : Fin n → ℕ)
    (c : List (Fin (2 * n))) (rest : List (List (Fin (2 * n)))) :
    cycleListWeight g (transformHeadThree P cnt c rest) = cycleListWeight g (c :: rest) := by
  dsimp [transformHeadThree]; cases hbad : findFirstBadAux rest [] c with
  | none => rfl
  | some w =>
    rcases w with ⟨aPre, v, mid, b⟩ | ⟨a, v, b, p1, q, p2⟩
    · obtain ⟨hc_eq, _, _⟩ := findFirstBadAux_inl rest List.nodup_nil (fun _ h ↦ nomatch h) hbad
      rw [List.nil_append] at hc_eq
      rw [cycleListWeight_cons, schedulePool_weight, cycleListWeight_def, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton, ← cycleListWeight_def,
        cycleListWeight_cons, hc_eq, singleCycleWeight_splice]; ring
    · obtain ⟨hc_eq, _, _, hpost_eq, hvq, _⟩ :=
        findFirstBadAux_inr rest List.nodup_nil (fun _ h ↦ nomatch h) hbad
      rw [List.nil_append] at hc_eq; set mid := (splitAtElem v q).2 ++ (splitAtElem v q).1
      have hq_w : singleCycleWeight g (v :: mid) = singleCycleWeight g q := by
        rw [← rotateTo_def v q, rotateTo_eq_rotate v q hvq, singleCycleWeight_rotate]
      have hc'_w : singleCycleWeight g (a ++ rotateTo v q ++ [v] ++ b) =
          singleCycleWeight g c * singleCycleWeight g q := by
        have hrot : a ++ rotateTo v q ++ [v] ++ b = a ++ [v] ++ mid ++ [v] ++ b := by
          rw [rotateTo_def v q]; simp [mid, List.append_assoc]
        rw [hrot, singleCycleWeight_splice g a v mid b, ← hc_eq, hq_w]
      have hpost_w : cycleListWeight g rest =
          singleCycleWeight g q * cycleListWeight g (p1 ++ p2) := by
        rw [hpost_eq, cycleListWeight_def, List.map_append, List.map_cons, List.prod_append,
          List.prod_cons, cycleListWeight_def, List.map_append, List.prod_append]; ring
      rw [cycleListWeight_cons, schedulePool_weight, hc'_w, cycleListWeight_cons, hpost_w]; ring

private lemma transformHeadThree_some_spec {n : ℕ} (P : Pairing n) (cnt : Fin n → ℕ)
    {c : List (Fin (2 * n))} {rest : List (List (Fin (2 * n)))} (hc_ne : c ≠ [])
    (hne : ∀ d ∈ rest, d ≠ []) (htot : ∀ p, cnt p + pairCount P (c :: rest).flatten p = 2)
    (hnd : rest.flatten.Nodup) (htail : IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P c p) rest)
    {w : BadWitnessThree (Fin (2 * n))} (hbad : findFirstBadAux rest [] c = some w) :
    ∃ c' post', ∃ hc' : c' ≠ [], transformHeadThree P cnt c rest = c' :: post' ∧
      c'.head hc' = c.head hc_ne ∧ (∀ d ∈ post', d ≠ []) ∧
      (∀ p, cnt p + pairCount P (c' :: post').flatten p = 2) ∧ post'.flatten.Nodup ∧
      IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P c' p) post' ∧
      ((c' :: post').length = (c :: rest).length + 1 ∨
        (c' :: post').length + 1 = (c :: rest).length) ∧
      ¬ (c :: rest).flatten.Nodup ∧ transformHeadThree P cnt c' post' = c :: rest := by
  rcases w with ⟨aPre, v, mid, b⟩ | ⟨a, v, b, p1, q, p2⟩
  · obtain ⟨hc_eq, hamid_nd, hamid_disj⟩ :=
      findFirstBadAux_inl rest List.nodup_nil (fun _ h ↦ nomatch h) hbad
    rw [List.nil_append] at hc_eq; let c' := aPre ++ [v] ++ b; let L := v :: mid
    let post' := schedulePool P (fun p ↦ cnt p + pairCount P c' p) (rest ++ [L])
    have hc'ne : c' ≠ [] := by simp [c']
    have hL_nd : L.Nodup := (List.nodup_append.mp (List.append_assoc aPre [v] mid ▸ hamid_nd)).2.1
    have hpool_nd : (rest ++ [L]).flatten.Nodup := by
      rw [List.flatten_append, List.flatten_singleton, List.nodup_append]
      exact ⟨hnd, hL_nd, fun x hx y hy hxy ↦ hamid_disj x
        (hxy ▸ by rcases List.mem_cons.mp hy with rfl | h; exacts [by simp, by simp [h]]) hx⟩
    have hpool_ne : ∀ d ∈ rest ++ [L], d ≠ [] := fun d hd ↦ (List.mem_append.mp hd).elim (hne d)
      fun h ↦ by simp only [List.mem_singleton] at h; simp [h, L]
    have hpc_split : ∀ p, pairCount P c p = pairCount P c' p + pairCount P L p := fun p ↦ by
      rw [hc_eq]; simp only [c', L, pairCount_append, pairCount_cons, pairCount_nil]; omega
    have hpool_tot : ∀ p, (cnt p + pairCount P c' p) + pairCount P (rest ++ [L]).flatten p = 2 :=
      fun p ↦ by
        have h1 := htot p; simp only [List.flatten_cons, List.flatten_append, List.flatten_nil,
          List.append_nil, pairCount_append, hpc_split p] at h1 ⊢; omega
    have hpool_step : ∀ done rem, (rest ++ [L]).Perm (done ++ rem) → rem ≠ [] →
        ∃ r, (cnt r + pairCount P c' r) + pairCount P done.flatten r = 1 :=
      fun done rem hperm hrem ↦ by
      have hsum2 : ∀ r, ((cnt r + pairCount P c' r) + pairCount P done.flatten r) +
          pairCount P rem.flatten r = 2 := fun r ↦ by
        have h1 := hpool_tot r; have h2 := pairCount_perm P hperm.flatten r
        rw [List.flatten_append (L₁ := done), pairCount_append] at h2; omega
      by_cases hL_rem : L ∈ rem
      · have := (one_le_pairCount_iff P c' (pairIdx P v)).mpr ⟨v, by simp [c'], rfl⟩
        have := (one_le_pairCount_iff P rem.flatten (pairIdx P v)).mpr
          ⟨v, List.mem_flatten.mpr ⟨L, hL_rem, by simp [L]⟩, rfl⟩
        exact ⟨pairIdx P v, by have := hsum2 (pairIdx P v); omega⟩
      · obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil rem hrem
        have hd₀_r : d₀ ∈ rest := (List.mem_append.mp (hperm.symm.subset
          (List.mem_append_right done hd₀))).resolve_right
            fun h ↦ hL_rem ((List.mem_singleton.mp h) ▸ hd₀)
        obtain ⟨before, d, after, hrest_eq, _, hbef, hd_ne, hnx1, hrem1⟩ :=
          tail_prefix_step P htail hd₀_r hd₀
        have hp_nd := nodup_of_flatten_nodup hpool_nd hpool_ne
        have hsub_nd : (before ++ [L]).Nodup := by
          rw [hrest_eq, List.append_assoc] at hp_nd
          exact hp_nd.sublist (List.Sublist.append (.refl _)
            ((List.sublist_append_right after [L]).trans (List.sublist_cons_self d _)))
        obtain ⟨rd, hrd⟩ := exists_perm_append_of_sub_disj
          (nodup_of_flatten_nodup hpool_nd hpool_ne) hperm hsub_nd fun x hx ↦
            (List.mem_append.mp hx).elim
              (fun h ↦ ⟨List.mem_append_left _ (hrest_eq ▸ List.mem_append_left _ h), hbef x h⟩)
              (fun h ↦ by rw [List.mem_singleton.mp h]; exact ⟨by simp, hL_rem⟩)
        set p₀ := pairIdx P (d.head hd_ne)
        have hle := pairCount_sub_le_of_perm P hrd p₀
        rw [List.flatten_append, List.flatten_singleton, pairCount_append] at hle
        exact ⟨p₀, by have := hsum2 p₀; have := hpc_split p₀; omega⟩
    obtain ⟨hrp, hpost'_ne, hpost'_tot, hpost'_nd, htail'⟩ :=
      schedulePool_post_props P cnt c' (rest ++ [L]) hpool_nd hpool_ne hpool_tot hpool_step
    have hnot_nd : ¬ (c :: rest).flatten.Nodup := fun hflat ↦ by
      have hc_nd := (List.nodup_append.mp (List.flatten_cons ▸ hflat)).1; rw [hc_eq] at hc_nd
      simp only [List.append_assoc, List.cons_append] at hc_nd
      exact (List.nodup_cons.mp (List.nodup_append.mp hc_nd).2.1).1 (by simp)
    have hback : transformHeadThree P cnt c' post' = c :: rest := by
      obtain ⟨m', hperm_m', hfor⟩ := rotPerm_dest hrp
      obtain ⟨m_rest, m_L, rfl, hfor_rest, hfor_L⟩ := forall₂_append_right_inv hfor
      cases hfor_L with
      | cons hqL hnil =>
        cases hnil; rename_i qNew
        have hamid_sp := List.nodup_append.mp (List.append_assoc aPre [v] mid ▸ hamid_nd)
        have ha_disj' : ∀ z ∈ aPre, z ∉ post'.flatten := fun z hz hmem ↦ by
          have hm := (rotPerm_flatten_perm (rotPerm_mk hperm_m'
            (forall₂_append hfor_rest (.cons hqL .nil)))).subset hmem
          simp only [List.flatten_append, List.flatten_singleton, List.mem_append] at hm
          exact hm.elim (hamid_disj z (by simp [hz])) (fun h ↦ hamid_sp.2.2 z hz z h rfl)
        obtain ⟨k, hk⟩ := hqL
        have hv_qNew : v ∈ qNew := hk ▸ (List.rotate_perm L k).symm.subset (by simp [L])
        have hbad' : ∃ p1 p2, findCycleContaining v post' = some (p1, qNew, p2) ∧
            (p1 ++ p2).Perm m_rest := by
          cases hfc : findCycleContaining v post' with
          | none => exact ((findCycleContaining_none_iff v post').mp hfc
              (List.mem_flatten.mpr ⟨qNew, hperm_m'.symm.subset (by simp), hv_qNew⟩)).elim
          | some pq =>
            rcases pq with ⟨p1, q₀, p2⟩; obtain ⟨hp_eq, hvq₀, _⟩ := findCycleContaining_some hfc
            dsimp only [post'] at hp_eq
            have hqd : q₀ = qNew := nodup_flatten_eq_of_mem hpost'_nd
              (hp_eq ▸ List.mem_append_right p1 List.mem_cons_self) hvq₀
              (hperm_m'.symm.subset (by simp)) hv_qNew
            subst q₀; rw [hp_eq] at hperm_m'
            exact ⟨p1, p2, rfl,
              (List.perm_middle.symm.trans (hperm_m'.trans List.perm_append_comm)).cons_inv⟩
        obtain ⟨p1, p2, hfc, hp12⟩ := hbad'
        have hv_not : v ∉ aPre := fun hm ↦ hamid_sp.2.2 v hm v List.mem_cons_self rfl
        have hfba : findFirstBadAux post' [] c' = some (Sum.inr (aPre, v, b, p1, qNew, p2)) := by
          rw [show c' = aPre ++ (v :: b) by simp [c'], findFirstBadAux_append_left post' aPre []
            (v :: b) (by simpa using hamid_sp.1) ha_disj', List.nil_append]
          rw [findFirstBadAux_cons_not_mem post' hv_not b, hfc]
        dsimp only [transformHeadThree]; rw [hfba]; dsimp only
        rw [show aPre ++ rotateTo v qNew ++ [v] ++ b = c by
          rw [hk, show rotateTo v (L.rotate k) = L from
            rotateTo_head_of_rotate L (by simp [L]) hL_nd k, hc_eq]; simp [L]]
        congr 1; exact schedulePool_eq_of_isValidTail P rest (p1 ++ p2)
          (fun p ↦ cnt p + pairCount P c p) hne hnd
          (fun p ↦ by
            have := htot p; simp only [List.flatten_cons, pairCount_append] at this; omega)
          htail (rotPerm_mk hp12 hfor_rest)
    exact ⟨c', post', hc'ne, by dsimp [transformHeadThree]; rw [hbad],
      by cases aPre <;> simp [c', hc_eq], hpost'_ne, hpost'_tot, hpost'_nd, htail',
      Or.inl (by have := rotPerm_length_eq hrp; simp [post', this]), hnot_nd, hback⟩
  · obtain ⟨hc_eq, ha_nd, ha_disj, hpost_eq, hvq, _⟩ :=
      findFirstBadAux_inr rest List.nodup_nil (fun _ h ↦ nomatch h) hbad
    rw [List.nil_append] at hc_eq; let mid := (splitAtElem v q).2 ++ (splitAtElem v q).1
    have hrot_eq : rotateTo v q = v :: mid := rotateTo_def v q
    let c' := a ++ rotateTo v q ++ [v] ++ b
    let post' := schedulePool P (fun p ↦ cnt p + pairCount P c' p) (p1 ++ p2)
    have hc'ne : c' ≠ [] := by simp [c', hrot_eq]
    have hq_mem : q ∈ rest := by rw [hpost_eq]; simp
    have hvmid_perm : (v :: mid).Perm q := hrot_eq ▸ rotateTo_perm v q hvq
    have hvmid_nd : (v :: mid).Nodup :=
      hvmid_perm.nodup_iff.mpr ((List.nodup_flatten.mp hnd).1 q hq_mem)
    have hpool_nd : (p1 ++ p2).flatten.Nodup := hnd.sublist (by
      rw [hpost_eq, List.flatten_append, List.flatten_append, List.flatten_cons]
      exact List.Sublist.append (.refl _) (List.sublist_append_right _ _))
    have hpool_ne : ∀ d ∈ p1 ++ p2, d ≠ [] := fun d hd ↦ hne d (hpost_eq ▸
      (List.mem_append.mp hd).elim (fun h ↦ List.mem_append_left _ h)
        (fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)))
    have hpc_split : ∀ p, pairCount P c' p = pairCount P c p + pairCount P q p := fun p ↦ by
      have hq_p := pairCount_perm P hvmid_perm p
      rw [hc_eq]; simp only [c', hrot_eq, pairCount_append, pairCount_cons, pairCount_nil] at hq_p ⊢
      omega
    have hpool_tot : ∀ p, (cnt p + pairCount P c' p) + pairCount P (p1 ++ p2).flatten p = 2 :=
      fun p ↦ by
        have h1 := htot p; have h2 := hpc_split p
        rw [List.flatten_cons, hpost_eq, List.flatten_append, List.flatten_cons] at h1
        simp only [List.flatten_append, pairCount_append] at h1 ⊢; omega
    have hpool_step : ∀ done rem, (p1 ++ p2).Perm (done ++ rem) → rem ≠ [] →
        ∃ r, (cnt r + pairCount P c' r) + pairCount P done.flatten r = 1 :=
      fun done rem hperm hrem ↦ by
      have hsum2 : ∀ r, ((cnt r + pairCount P c' r) + pairCount P done.flatten r) +
          pairCount P rem.flatten r = 2 := fun r ↦ by
        have h1 := hpool_tot r; have h2 := pairCount_perm P hperm.flatten r
        rw [List.flatten_append (L₁ := done), pairCount_append] at h2; omega
      obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil rem hrem
      have hd₀_r : d₀ ∈ rest := hpost_eq ▸ (List.mem_append.mp (hperm.symm.subset
        (List.mem_append_right done hd₀))).elim (fun h ↦ List.mem_append_left _ h)
        (fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h))
      obtain ⟨before, d, _, hrest_eq, _, hbef, hd_ne, hnx1, hrem1⟩ :=
        tail_prefix_step P htail hd₀_r hd₀
      have hnd_b : before.Nodup :=
        (hrest_eq ▸ nodup_of_flatten_nodup hnd hne).sublist (List.sublist_append_left _ _)
      obtain ⟨rd, hrd⟩ := exists_perm_append_of_sub_disj
        (nodup_of_flatten_nodup hpool_nd hpool_ne) hperm (hnd_b.erase q) fun x hx ↦ by
          have hx_b := List.mem_of_mem_erase hx
          have hxq : x ≠ q := fun e ↦ hnd_b.not_mem_erase (e ▸ hx)
          have hr := hrest_eq ▸ List.mem_append_left _ hx_b; rw [hpost_eq] at hr
          exact ⟨by simpa [hxq] using hr, hbef x hx_b⟩
      set p₀ := pairIdx P (d.head hd_ne)
      have hle := pairCount_sub_le_of_perm P hrd p₀
      have hq_le : pairCount P before.flatten p₀ ≤
          pairCount P q p₀ + pairCount P (before.erase q).flatten p₀ := by
        by_cases hqb : q ∈ before
        · have hpm := pairCount_perm P (List.perm_cons_erase hqb).flatten p₀
          rw [List.flatten_cons, pairCount_append] at hpm; omega
        · rw [List.erase_of_not_mem hqb]; omega
      exact ⟨p₀, by have := hsum2 p₀; have := hpc_split p₀; omega⟩
    obtain ⟨hrp, hpost'_ne, hpost'_tot, hpost'_nd, htail'⟩ :=
      schedulePool_post_props P cnt c' (p1 ++ p2) hpool_nd hpool_ne hpool_tot hpool_step
    have hnot_nd : ¬ (c :: rest).flatten.Nodup := fun hflat ↦
      (List.nodup_append.mp (List.flatten_cons ▸ hflat)).2.2 v
        (by rw [hc_eq]; simp) v (List.mem_flatten.mpr ⟨q, hq_mem, hvq⟩) rfl
    have hback : transformHeadThree P cnt c' post' = c :: rest := by
      have h_nd_avm : (a ++ [v] ++ mid).Nodup := by
        rw [List.append_assoc, List.nodup_append]
        exact ⟨ha_nd, hvmid_nd, fun x hx y hy hxy ↦
          ha_disj x hx (hxy ▸ List.mem_flatten.mpr ⟨q, hq_mem, hvmid_perm.subset hy⟩)⟩
      have h_disj_avm : ∀ z ∈ a ++ [v] ++ mid, z ∉ post'.flatten := fun z hz hmem ↦ by
        have hm := (rotPerm_flatten_perm hrp).subset hmem
        have hnq : z ∈ q → False := fun hzq ↦ by
          have hnd' := hpost_eq ▸ hnd
          rw [List.flatten_append, List.flatten_cons, List.nodup_append] at hnd'
          simp only [List.flatten_append, List.mem_append] at hm
          exact hm.elim (fun hm1 ↦ hnd'.2.2 z hm1 z (List.mem_append_left _ hzq) rfl)
            (fun hm2 ↦ (List.nodup_append.mp hnd'.2.1).2.2 z hzq z hm2 rfl)
        rcases List.mem_append.mp hz with hzv | hzm
        · rcases List.mem_append.mp hzv with hza | hzv'
          · rcases List.mem_flatten.mp hm with ⟨d, hd_p, hzd⟩
            exact ha_disj z hza (List.mem_flatten.mpr ⟨d, hpost_eq ▸ (List.mem_append.mp hd_p).elim
              (fun h ↦ List.mem_append_left _ h)
              (fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)), hzd⟩)
          · exact hnq ((List.mem_singleton.mp hzv') ▸ hvq)
        · exact hnq (hvmid_perm.subset (List.mem_cons_of_mem _ hzm))
      have hfba := findFirstBadAux_unique_inl post' a v mid b h_nd_avm h_disj_avm
      rw [show a ++ [v] ++ mid ++ [v] ++ b = c' by simp [c', hrot_eq, List.append_assoc]] at hfba
      dsimp only [transformHeadThree]; rw [hfba]; dsimp only; rw [← hc_eq]; congr 1
      have hperm_r : ((p1 ++ p2) ++ [q]).Perm rest := by
        rw [hpost_eq, List.append_assoc]; exact List.Perm.append_left p1 List.perm_append_comm
      obtain ⟨m', hm', hf'⟩ := rotPerm_dest hrp
      exact schedulePool_eq_of_isValidTail P rest (post' ++ [v :: mid])
        (fun p ↦ cnt p + pairCount P c p) hne hnd
        (fun p ↦ by have := htot p; simp only [List.flatten_cons, pairCount_append] at this; omega)
        htail (rotPerm_perm_right (rotPerm_mk (hm'.append (.refl _))
          (forall₂_append hf' (.cons ⟨_, hrot_eq ▸ rotateTo_eq_rotate v q hvq⟩ .nil))) hperm_r)
    exact ⟨c', post', hc'ne, by dsimp [transformHeadThree]; rw [hbad],
      by cases a <;> simp [c', hrot_eq, hc_eq], hpost'_ne, hpost'_tot, hpost'_nd, htail',
      Or.inr (by
        have := rotPerm_length_eq hrp
        simp only [post', hpost_eq, List.length_cons, List.length_append] at this ⊢; omega),
      hnot_nd, hback⟩

private def stepFromRightThree {n : ℕ} (P : Pairing n) (cnt : Fin n → ℕ) :
    List (List (Fin (2 * n))) → List (List (Fin (2 * n)))
  | [] => []
  | c :: rest =>
    let rest' := stepFromRightThree P (fun p ↦ cnt p + pairCount P c p) rest
    if rest' = rest then transformHeadThree P cnt c rest else c :: rest'

private lemma isCoS2ThreeTail_tl {n : ℕ} (P : Pairing n) (cnt : Fin n → ℕ) :
    ∀ cs, IsCoS2ThreeTail P cnt cs →
      match cs with | [] => True | d :: ds => IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P d p) ds
  | [], _ => trivial | _ :: _, h => h.2.2

private lemma stepFromRightThree_of_nodup {n : ℕ} (P : Pairing n) :
    ∀ (cs : List (List (Fin (2 * n)))) (cnt : Fin n → ℕ),
      cs.flatten.Nodup → stepFromRightThree P cnt cs = cs
  | [], _, _ => rfl
  | c :: rest, cnt, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    have ih := stepFromRightThree_of_nodup P rest (fun p ↦ cnt p + pairCount P c p) hnd.2.1
    have hfb : findFirstBadAux rest [] c = none := by
      simpa [findFirstBadAux_nil] using findFirstBadAux_append_left rest c [] [] hnd.1
        fun z hz hmem ↦ hnd.2.2 z hz z hmem rfl
    dsimp only [stepFromRightThree]; simp only [ih, ↓reduceIte]; dsimp only [transformHeadThree]
    rw [hfb]

private lemma stepFromRightThree_spec {n : ℕ} (P : Pairing n) :
    ∀ (cs : List (List (Fin (2 * n)))) (cnt : Fin n → ℕ),
      (∀ d ∈ cs, d ≠ []) → (∀ p, cnt p + pairCount P cs.flatten p = 2) →
      (match cs with
        | [] => True | c :: rest => IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P c p) rest) →
      (∀ d ∈ stepFromRightThree P cnt cs, d ≠ []) ∧
      (∀ p, cnt p + pairCount P (stepFromRightThree P cnt cs).flatten p = 2) ∧
      (match stepFromRightThree P cnt cs with
        | [] => True
        | c' :: post' =>
          (∃ h1 : c' ≠ [], match cs with
            | [] => True | c :: _ => ∃ hc : c ≠ [], c'.head h1 = c.head hc) ∧
          IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P c' p) post') ∧
      (stepFromRightThree P cnt cs = cs ↔ cs.flatten.Nodup) ∧
      (¬ cs.flatten.Nodup → (stepFromRightThree P cnt cs).length = cs.length + 1 ∨
        (stepFromRightThree P cnt cs).length + 1 = cs.length) ∧
      stepFromRightThree P cnt (stepFromRightThree P cnt cs) = cs
  | [], _, _, htot, _ => ⟨fun _ h ↦ (nomatch h), htot, trivial,
      ⟨fun _ ↦ List.nodup_nil, fun _ ↦ rfl⟩, fun h ↦ absurd List.nodup_nil h, rfl⟩
  | c :: rest, cnt, hne, htot, htail => by
    have hc_ne := hne c List.mem_cons_self
    have hne_r : ∀ d ∈ rest, d ≠ [] := fun d hd ↦ hne d (List.mem_cons_of_mem _ hd)
    have htot_r : ∀ p, (cnt p + pairCount P c p) + pairCount P rest.flatten p = 2 := fun p ↦ by
      have := htot p; simp only [List.flatten_cons, pairCount_append] at this; omega
    obtain ⟨ih_ne, ih_tot, ih_ht, ih_fix, ih_len, ih_inv⟩ := stepFromRightThree_spec P rest _
      hne_r htot_r (isCoS2ThreeTail_tl P (fun p ↦ cnt p + pairCount P c p) rest htail)
    have ih_tail : IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P c p)
        (stepFromRightThree P (fun p ↦ cnt p + pairCount P c p) rest) := by
      cases hsr : stepFromRightThree P (fun p ↦ cnt p + pairCount P c p) rest with
      | nil => trivial
      | cons d' ds' =>
        rw [hsr] at ih_ht; rcases ih_ht with ⟨⟨hd', hhd⟩, htl⟩; refine ⟨hd', ?_, htl⟩
        cases hrest : rest with
        | nil => rw [hrest, show stepFromRightThree P _ [] = [] from rfl] at hsr; cases hsr
        | cons d ds =>
          rw [hrest] at hhd htail; obtain ⟨hd, hhd_eq⟩ := hhd; obtain ⟨hd₀, hnx, _⟩ := htail
          rw [hhd_eq, List.head_eq_getElem, ← List.head_eq_getElem hd₀]; exact hnx
    dsimp only [stepFromRightThree]; split_ifs with hfix
    · have hnd_r : rest.flatten.Nodup := ih_fix.mp hfix
      cases hbad : findFirstBadAux rest [] c with
      | none =>
        have hc_nd := findFirstBadAux_none rest c [] List.nodup_nil (fun _ h ↦ nomatch h) hbad
        have hnd : (c :: rest).flatten.Nodup := List.flatten_cons ▸ List.nodup_append.mpr
          ⟨by simpa using hc_nd.1, hnd_r, fun x hx y hy heq ↦ hc_nd.2 x hx (heq ▸ hy)⟩
        have htr : transformHeadThree P cnt c rest = c :: rest := by
          dsimp [transformHeadThree]; rw [hbad]
        rw [htr]
        refine ⟨hne, htot, ⟨⟨hc_ne, ⟨hc_ne, rfl⟩⟩, htail⟩, ⟨fun _ ↦ hnd, fun _ ↦ rfl⟩,
          fun h ↦ absurd hnd h, ?_⟩
        change (if stepFromRightThree P _ rest = rest then transformHeadThree P cnt c rest
          else _) = _; simp only [hfix, ↓reduceIte]; exact htr
      | some w =>
        obtain ⟨c', post', hc'ne, htr, hchd, hne', htot', hnd', htail', hlen, hnot_nd, hback⟩ :=
          transformHeadThree_some_spec P cnt hc_ne hne_r htot hnd_r htail hbad
        rw [htr]
        have hfix' : stepFromRightThree P (fun p ↦ cnt p + pairCount P c' p) post' = post' :=
          stepFromRightThree_of_nodup P post' _ hnd'
        refine ⟨fun d hd ↦ (List.mem_cons.mp hd).elim (fun e ↦ e ▸ hc'ne) (hne' d), htot',
          ⟨⟨hc'ne, ⟨hc_ne, hchd⟩⟩, htail'⟩,
          ⟨fun heq ↦ by have := congrArg List.length heq; rcases hlen with h | h <;> omega,
            fun h ↦ absurd h hnot_nd⟩, fun _ ↦ hlen, ?_⟩
        change (if stepFromRightThree P _ post' = post' then transformHeadThree P cnt c' post'
          else _) = _; simp only [hfix', ↓reduceIte]; exact hback
    · have hnot_r : ¬ rest.flatten.Nodup := fun hnd ↦ hfix (ih_fix.mpr hnd)
      refine ⟨fun d hd ↦ (List.mem_cons.mp hd).elim (fun e ↦ e ▸ hc_ne) (ih_ne d),
        fun p ↦ by have := ih_tot p; simp only [List.flatten_cons, pairCount_append]; omega,
        ⟨⟨hc_ne, ⟨hc_ne, rfl⟩⟩, ih_tail⟩,
        ⟨fun heq ↦ absurd (List.cons.inj heq).2 hfix,
         fun hnd ↦ absurd (List.nodup_append.mp (List.flatten_cons ▸ hnd)).2.1 hnot_r⟩,
        fun _ ↦ by rcases ih_len hnot_r with h | h <;> [exact Or.inl (by simp [h]);
          exact Or.inr (by simp [h])], ?_⟩
      have hne_back : stepFromRightThree P (fun p ↦ cnt p + pairCount P c p)
          (stepFromRightThree P (fun p ↦ cnt p + pairCount P c p) rest) ≠
          stepFromRightThree P (fun p ↦ cnt p + pairCount P c p) rest := ih_inv.symm ▸ Ne.symm hfix
      dsimp only [stepFromRightThree]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_back), ih_inv]

private lemma stepFromRightThree_weight {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    ∀ (cs : List (List (Fin (2 * n)))) (cnt : Fin n → ℕ),
      cycleListWeight g (stepFromRightThree P cnt cs) = cycleListWeight g cs
  | [], _ => rfl
  | c :: rest, cnt => by
    dsimp only [stepFromRightThree]; split_ifs
    · exact transformHeadThree_weight P g cnt c rest
    · simp [stepFromRightThree_weight P g rest _]

/-- Right-to-left split/merge + greedy `schedulePool` involution on cycle lists. -/
def cos2ThreeInvolutionList {n : ℕ} (P : Pairing n) (cs : List (List (Fin (2 * n)))) :
    List (List (Fin (2 * n))) :=
  stepFromRightThree P (fun _ ↦ 0) cs

private lemma cos2ThreeInvolutionList_spec {n : ℕ} (hn : 0 < n) (P : Pairing n)
    {cs : List (List (Fin (2 * n)))} (hw : IsCoS2ThreeWalk hn P cs) :
    IsCoS2ThreeWalk hn P (cos2ThreeInvolutionList P cs) ∧
    (cos2ThreeInvolutionList P cs = cs ↔ cs.flatten.Nodup) ∧
    (¬ cs.flatten.Nodup → (cos2ThreeInvolutionList P cs).length = cs.length + 1 ∨
      (cos2ThreeInvolutionList P cs).length + 1 = cs.length) ∧
    cos2ThreeInvolutionList P (cos2ThreeInvolutionList P cs) = cs := by
  cases cs with
  | nil => cases hw.2.2
  | cons c₀ rest =>
    obtain ⟨hne, htot, ⟨hc₀_ne, hc₀_0⟩, htail⟩ := hw
    obtain ⟨hne', htot', hht', hfix, hlen, hinv⟩ := stepFromRightThree_spec P (c₀ :: rest)
      (fun _ ↦ 0) hne (fun p ↦ by simpa using htot p) (by simpa using htail)
    refine ⟨⟨hne', fun p ↦ by simpa [cos2ThreeInvolutionList] using htot' p, ?_⟩,
      hfix, hlen, hinv⟩
    cases hres : cos2ThreeInvolutionList P (c₀ :: rest) with
    | nil =>
      have hl : (cos2ThreeInvolutionList P (c₀ :: rest)).flatten.length = 2 * n := by
        have hsum := sum_pairCount P (cos2ThreeInvolutionList P (c₀ :: rest)).flatten
        have hp2 : ∀ p : Fin n,
            pairCount P (cos2ThreeInvolutionList P (c₀ :: rest)).flatten p = 2 :=
          fun p ↦ by simpa [cos2ThreeInvolutionList] using htot' p
        simp_rw [hp2] at hsum; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at hsum; omega
      rw [hres] at hl; simp at hl; omega
    | cons c' post' =>
      dsimp only [cos2ThreeInvolutionList] at hres
      rw [hres] at hht'; rcases hht' with ⟨⟨hc'ne, ⟨_, hchd⟩⟩, htl⟩
      exact ⟨⟨hc'ne, hchd.trans hc₀_0⟩, by simpa using htl⟩

/-- Sign-reversing involution on 3-state CoS-2 walk-step sequences `WalkStepSeq n (2 * n - 1)`. -/
def cos2ThreeInvolution {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (w : WalkStepSeq n (2 * n - 1)) : WalkStepSeq n (2 * n - 1) :=
  if hw : IsCoS2ThreeWalk hn P (walkCycles w) then
    have hspec := cos2ThreeInvolutionList_spec hn P hw
    have hlen : (cos2ThreeInvolutionList P (walkCycles w)).flatten.length = 2 * n - 1 + 1 := by
      have hsum := sum_pairCount P (cos2ThreeInvolutionList P (walkCycles w)).flatten
      simp_rw [hspec.1.2.1] at hsum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum; omega
    (cyclesToWalkSeq (2 * n - 1) (cos2ThreeInvolutionList P (walkCycles w)) hspec.1.1 hlen).1
  else w

private lemma walkCycles_cos2ThreeInvolution {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (w : WalkStepSeq n (2 * n - 1)) (hw : IsCoS2ThreeWalk hn P (walkCycles w)) :
    walkCycles (cos2ThreeInvolution hn P w) = cos2ThreeInvolutionList P (walkCycles w) := by
  dsimp only [cos2ThreeInvolution]; simp only [hw, ↓reduceDIte, (cyclesToWalkSeq _ _ _ _).2]

theorem cos2ThreeInvolution_isWalk {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (w : WalkStepSeq n (2 * n - 1)) (hw : IsCoS2ThreeWalk hn P (walkCycles w)) :
    IsCoS2ThreeWalk hn P (walkCycles (cos2ThreeInvolution hn P w)) := by
  rw [walkCycles_cos2ThreeInvolution hn P w hw]; exact (cos2ThreeInvolutionList_spec hn P hw).1

theorem cos2ThreeInvolution_involutive {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (w : WalkStepSeq n (2 * n - 1)) :
    cos2ThreeInvolution hn P (cos2ThreeInvolution hn P w) = w := by
  by_cases hw : IsCoS2ThreeWalk hn P (walkCycles w)
  · refine walkCycles_inj ?_
    rw [walkCycles_cos2ThreeInvolution hn P _ (cos2ThreeInvolution_isWalk hn P w hw),
      walkCycles_cos2ThreeInvolution hn P w hw]
    exact (cos2ThreeInvolutionList_spec hn P hw).2.2.2
  · dsimp only [cos2ThreeInvolution]; simp only [hw, ↓reduceDIte]

theorem cos2ThreeInvolution_fixed_iff {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (w : WalkStepSeq n (2 * n - 1)) (hw : IsCoS2ThreeWalk hn P (walkCycles w)) :
    cos2ThreeInvolution hn P w = w ↔ (walkCycles w).flatten.Nodup := by
  have hspec := (cos2ThreeInvolutionList_spec hn P hw).2.1
  refine ⟨fun h ↦ hspec.mp ?_, fun hnd ↦ walkCycles_inj ?_⟩
  · rw [← walkCycles_cos2ThreeInvolution hn P w hw, h]
  · rw [walkCycles_cos2ThreeInvolution hn P w hw]; exact hspec.mpr hnd

theorem cos2ThreeInvolution_weight {n : ℕ} (hn : 0 < n) (P : Pairing n)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (w : WalkStepSeq n (2 * n - 1)) :
    cycleListWeight g (walkCycles (cos2ThreeInvolution hn P w)) =
      cycleListWeight g (walkCycles w) := by
  by_cases hw : IsCoS2ThreeWalk hn P (walkCycles w)
  · rw [walkCycles_cos2ThreeInvolution hn P w hw]; exact stepFromRightThree_weight P g _ _
  · dsimp only [cos2ThreeInvolution]; simp only [hw, ↓reduceDIte]

theorem cos2ThreeInvolution_length {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (w : WalkStepSeq n (2 * n - 1)) (hw : IsCoS2ThreeWalk hn P (walkCycles w))
    (hdup : ¬ (walkCycles w).flatten.Nodup) :
    (walkCycles (cos2ThreeInvolution hn P w)).length = (walkCycles w).length + 1 ∨
    (walkCycles (cos2ThreeInvolution hn P w)).length + 1 = (walkCycles w).length := by
  rw [walkCycles_cos2ThreeInvolution hn P w hw]
  exact (cos2ThreeInvolutionList_spec hn P hw).2.2.1 hdup

end

end Papers.arxiv_2309_13774
