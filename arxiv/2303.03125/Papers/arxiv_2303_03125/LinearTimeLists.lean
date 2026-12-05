module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03125.LinearTimeInit
public import Papers.arxiv_2303_03125.LinearTimeProg

/-!
# Dynamic Doubly-Linked List Unlink, Vertex Addition, and Expansion Specifications

This module proves the functional, termination, and exact `memoryCost` specifications for
`unlinkHalfEdgeProg`, `addVertexProg`, and `expandProg` on top of `LinearTimeInit.lean` and
`LinearTimeProg.lean`.

## Main results

* `Papers.arxiv_2303_03125.addVertexProg_spec`: functional, `DynUInv`, queue-append, and
  `memoryCost ≤ 6 + 13 * d_G(v)` specification of `addVertexProg`.
* `Papers.arxiv_2303_03125.expandProg_spec`: functional, `ExpandTerminates`, `DynUInv`,
  `w2Arr`-append, and vertex-charged `memoryCost` specification of `expandProg`.
-/

public section

namespace Papers.arxiv_2303_03125

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### 6. Doubly-Linked Unlink (`unlinkHalfEdgeProg_spec`) -/

/-- Generalized `DynUInv` allowing a set `removed` of already-unlinked half-edges during
`addVertexProg`'s adjacency traversal. -/
private structure DynUInvPartial {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (c : WramCtx) (S : Set (Fin n)) (removed : Set (Fin (2 * c.m))) (s : Memory.State) : Prop where
  n_eq : c.n = n
  m_eq : c.m = inp.edges.length
  inU_spec : ∀ h : Fin (2 * c.m),
    ((heTargetSpec inp ⟨h.1, by omega⟩ ∉ S ∧ h ∉ removed) → s.mem (inUAddr c h.1) = 1) ∧
    (¬(heTargetSpec inp ⟨h.1, by omega⟩ ∉ S ∧ h ∉ removed) → s.mem (inUAddr c h.1) = 0)
  u_lists : ∀ w : Fin n, ∃ L : List (Fin (2 * c.m)),
    IsDList c s (2 * c.m) (s.mem (uHeadAddr c w.1)) L ∧ L.Nodup ∧
    (∀ h : Fin (2 * c.m), h ∈ L ↔
      heOwnerSpec inp ⟨h.1, by omega⟩ = w ∧
      heTargetSpec inp ⟨h.1, by omega⟩ ∉ S ∧ h ∉ removed) ∧
    s.mem (uDegAddr c w.1) = L.length

private theorem dynUInvPartial_empty_iff {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {S : Set (Fin n)} {s : Memory.State} :
    DynUInvPartial inp c S ∅ s ↔ DynUInv inp c S s := by
  constructor
  · intro hp
    have hm := hp.m_eq
    refine ⟨hp.n_eq, hm, fun h ↦ ?_, fun w ↦ ?_⟩
    · have h1 := hp.inU_spec ⟨h.1, by omega⟩
      exact ⟨fun hnot ↦ h1.1 ⟨hnot, Set.notMem_empty _⟩,
        fun hmem ↦ h1.2 (fun hc ↦ hc.1 hmem)⟩
    · obtain ⟨L, hD, hnd, hmem, hdeg⟩ := hp.u_lists w
      exact ⟨L, hD, hnd, fun h ↦ by simpa using hmem h, hdeg⟩
  · intro hd
    have hm := hd.m_eq
    refine ⟨hd.n_eq, hm, fun h ↦ ?_, fun w ↦ ?_⟩
    · have h1 := hd.inU_spec ⟨h.1, by omega⟩
      exact ⟨fun hc ↦ h1.1 hc.1, fun hc ↦ h1.2 (by
        by_contra hnot; exact hc ⟨hnot, Set.notMem_empty _⟩)⟩
    · obtain ⟨L, hD, hnd, hmem, hdeg⟩ := hd.u_lists w
      exact ⟨L, hD, hnd, fun h ↦ by simpa using hmem h, hdeg⟩

private theorem isDList_prev_eq_of_append {c : WramCtx} {s : Memory.State} :
    ∀ (pre suf : List (Fin (2 * c.m))) (prevPtr head : ℕ) (h : Fin (2 * c.m)),
      IsDList c s prevPtr head (pre ++ h :: suf) →
      (pre = [] ∧ s.mem (uPrevAddr c h.1) = prevPtr) ∨
      (∃ p ∈ pre, s.mem (uPrevAddr c h.1) = p.1)
  | [], _, _, _, _, hD => Or.inl ⟨rfl, hD.2.1⟩
  | [x], _, _, _, _, hD => Or.inr ⟨x, List.mem_cons_self, hD.2.2.2.1⟩
  | x :: y :: rest, suf, _, _, h, hD => by
    rcases isDList_prev_eq_of_append (y :: rest) suf x.1 (s.mem (uNextAddr c x.1)) h hD.2.2 with
      ⟨habs, _⟩ | ⟨p, hp, heq⟩
    · exact nomatch habs
    · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, heq⟩

private theorem isDList_next_eq_of_append {c : WramCtx} {s : Memory.State} :
    ∀ (pre suf : List (Fin (2 * c.m))) (prevPtr head : ℕ) (h : Fin (2 * c.m)),
      IsDList c s prevPtr head (pre ++ h :: suf) →
      (suf = [] ∧ s.mem (uNextAddr c h.1) = 2 * c.m) ∨
      (∃ z ∈ suf, s.mem (uNextAddr c h.1) = z.1)
  | [], [], _, _, _, hD => Or.inl ⟨rfl, hD.2.2⟩
  | [], z :: _, _, _, _, hD => Or.inr ⟨z, List.mem_cons_self, hD.2.2.1⟩
  | _ :: pre', suf, _, _, h, hD =>
    isDList_next_eq_of_append pre' suf _ _ h hD.2.2

private theorem isDList_mem_erase {c : WramCtx} {s s' : Memory.State} {h : Fin (2 * c.m)} :
    ∀ (pre suf : List (Fin (2 * c.m))) (prevPtr head : ℕ),
      (pre ++ h :: suf).Nodup →
      (∀ x ∈ pre ++ suf, x.1 ≠ prevPtr) →
      IsDList c s prevPtr head (pre ++ h :: suf) →
      let pr := s.mem (uPrevAddr c h.1)
      let nx := s.mem (uNextAddr c h.1)
      (∀ x ∈ pre ++ suf, s'.mem (uPrevAddr c x.1) =
        if nx < 2 * c.m ∧ x.1 = nx then pr else s.mem (uPrevAddr c x.1)) →
      (∀ x ∈ pre ++ suf, s'.mem (uNextAddr c x.1) =
        if pr < 2 * c.m ∧ x.1 = pr then nx else s.mem (uNextAddr c x.1)) →
      IsDList c s' prevPtr (if pre = [] then nx else head) (pre ++ suf) := by
  intro pre
  induction pre with
  | nil =>
    intro suf prevPtr head hnd hprev_ne hD pr nx hpr hnx
    simp only [List.nil_append, ↓reduceIte] at hnd hprev_ne hD hpr hnx ⊢
    rcases hD with ⟨rfl, hprev_h, hD_suf⟩
    cases suf with
    | nil => exact hD_suf
    | cons z zs =>
      rcases hD_suf with ⟨hz_head, hz_prev, hD_zs⟩
      have hz_lt : nx < 2 * c.m := by dsimp only [nx]; rw [hz_head]; exact z.2
      have hnd_z : z ∉ zs := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      refine ⟨hz_head, ?_, ?_⟩
      · rw [hpr z List.mem_cons_self, ite_eq_left ⟨hz_lt, hz_head.symm⟩]; exact hprev_h
      · have hz_nx : s'.mem (uNextAddr c z.1) = s.mem (uNextAddr c z.1) := by
          rw [hnx z List.mem_cons_self, ite_eq_right]
          rintro ⟨_, heq⟩
          exact hprev_ne z List.mem_cons_self (heq.trans hprev_h)
        rw [hz_nx]
        refine isDList_congr (fun y hy ↦ ?_) (fun y hy ↦ ?_) hD_zs
        · rw [hpr y (List.mem_cons_of_mem _ hy), ite_eq_right]
          rintro ⟨_, heq⟩
          exact hnd_z ((Fin.ext (heq.trans hz_head)) ▸ hy)
        · rw [hnx y (List.mem_cons_of_mem _ hy), ite_eq_right]
          rintro ⟨_, heq⟩
          exact hprev_ne y (List.mem_cons_of_mem _ hy) (heq.trans hprev_h)
  | cons x pre' ih =>
    intro suf prevPtr head hnd hprev_ne hD pr nx hpr hnx
    simp only [List.cons_append, List.cons_ne_nil, ↓reduceIte] at hnd hprev_ne hD hpr hnx ⊢
    rcases hD with ⟨rfl, hx_prev, hD_tail⟩
    have hx_not : x ∉ pre' ++ h :: suf := (List.nodup_cons.mp hnd).1
    have hnd_tail : (pre' ++ h :: suf).Nodup := (List.nodup_cons.mp hnd).2
    have hx_ne_nx : x.1 ≠ nx := by
      rcases isDList_next_eq_of_append pre' suf x.1 (s.mem (uNextAddr c x.1)) h hD_tail with
        ⟨_, heq⟩ | ⟨z, hz, heq⟩
      · dsimp only [nx]; rw [heq]; omega
      · intro hxz; exact hx_not (by
          have : x = z := Fin.ext (hxz.trans heq)
          rw [this]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    refine ⟨rfl, ?_, ?_⟩
    · rw [hpr x List.mem_cons_self, ite_eq_right (fun ⟨_, heq⟩ ↦ hx_ne_nx heq)]
      exact hx_prev
    · have hih := ih suf x.1 (s.mem (uNextAddr c x.1)) hnd_tail
        (fun y hy heq ↦ hx_not (by
          have : x = y := Fin.ext heq.symm
          rw [this]
          rcases List.mem_append.mp hy with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
        hD_tail
        (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
        (fun y hy ↦ hnx y (List.mem_cons_of_mem _ hy))
      cases pre' with
      | nil =>
        simp only [List.nil_append, ↓reduceIte] at hD_tail hih ⊢
        have hpr_eq : pr = x.1 := hD_tail.2.1
        rw [hnx x List.mem_cons_self, ite_eq_left ⟨by rw [hpr_eq]; exact x.2, hpr_eq.symm⟩]
        exact hih
      | cons y pre'' =>
        simp only [List.cons_append, List.cons_ne_nil, ↓reduceIte] at hD_tail hih ⊢
        have hx_ne_pr : x.1 ≠ pr := by
          rcases isDList_prev_eq_of_append (y :: pre'') suf x.1 (s.mem (uNextAddr c x.1)) h
            hD_tail with ⟨habs, _⟩ | ⟨p, hp, heq⟩
          · exact nomatch habs
          · intro hxp; exact hx_not (by
              have : x = p := Fin.ext (hxp.trans heq)
              rw [this]; exact List.mem_append_left _ hp)
        rw [hnx x List.mem_cons_self, ite_eq_right (fun ⟨_, heq⟩ ↦ hx_ne_pr heq)]
        exact hih

private theorem unlinkHalfEdgeProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {S : Set (Fin n)} {removed : Set (Fin (2 * c.m))} {s : Memory.State}
    (hs : StaticGraphInv inp c s) (hd : DynUInvPartial inp c S removed s)
    (h : Fin (2 * c.m)) :
    DynUInvPartial inp c S (insert h removed)
      ((Memory.spec 0).clientState s (unlinkHalfEdgeProg (c, h.1))) := by
  have hn := hd.n_eq
  have hm := hd.m_eq
  let s' := (Memory.spec 0).clientState s (unlinkHalfEdgeProg (c, h.1))
  by_cases hflag : heTargetSpec inp ⟨h.1, by omega⟩ ∉ S ∧ h ∉ removed
  · have hflag1 : s.mem (inUAddr c h.1) = 1 := (hd.inU_spec h).1 hflag
    let w : Fin n := heOwnerSpec inp ⟨h.1, by omega⟩
    have hw_mem : s.mem (heOwnerAddr c h.1) = w.1 := (hs.he_spec ⟨h.1, by omega⟩).1
    obtain ⟨Lw, hLwD, hLwNd, hLwMem, hLwDeg⟩ := hd.u_lists w
    have hh_in_Lw : h ∈ Lw := (hLwMem h).mpr ⟨rfl, hflag⟩
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hh_in_Lw
    have hdeg_pos : 0 < s.mem (uDegAddr c w.1) := by rw [hLwDeg]; simp
    let pr := s.mem (uPrevAddr c h.1)
    let nx := s.mem (uNextAddr c h.1)
    have hpr_cases := isDList_prev_eq_of_append pre suf (2 * c.m) (s.mem (uHeadAddr c w.1)) h hLwD
    have hnx_cases := isDList_next_eq_of_append pre suf (2 * c.m) (s.mem (uHeadAddr c w.1)) h hLwD
    have hpr_lt_iff : pr < 2 * c.m ↔ pre ≠ [] := by
      rcases hpr_cases with ⟨rfl, heq⟩ | ⟨p, hp, heq⟩
      · simp [pr, heq]
      · refine ⟨fun _ hnil ↦ by simp [hnil] at hp, fun _ ↦ by dsimp only [pr]; rw [heq]; exact p.2⟩
    have hpr_not_h : pr ≠ h.1 := by
      rcases hpr_cases with ⟨_, heq⟩ | ⟨p, hp, heq⟩
      · dsimp only [pr]; rw [heq]; omega
      · intro hph
        have hpeq : p = h := Fin.ext (heq.symm.trans hph)
        rw [hpeq] at hp
        exact (List.nodup_append.mp hLwNd).2.2 h hp h List.mem_cons_self rfl
    have hnx_not_h : nx ≠ h.1 := by
      rcases hnx_cases with ⟨_, heq⟩ | ⟨z, hz, heq⟩
      · dsimp only [nx]; rw [heq]; omega
      · intro hzh
        have hzeq : z = h := Fin.ext (heq.symm.trans hzh)
        rw [hzeq] at hz
        exact (List.nodup_cons.mp (List.nodup_append.mp hLwNd).2.1).1 hz
    -- Compute exact `s'.mem a` for every address `a`.
    have hs'_eq : ∀ a : ℕ, s'.mem a =
        if a = uDegAddr c w.1 then (pre ++ suf).length
        else if nx < 2 * c.m ∧ a = uPrevAddr c nx then pr
        else if pr < 2 * c.m ∧ a = uNextAddr c pr then nx
        else if ¬(pr < 2 * c.m) ∧ a = uHeadAddr c w.1 then nx
        else if a = inUAddr c h.1 then 0
        else s.mem a := fun a ↦ by
      have hlen_sub : s.mem (uDegAddr c w.1) - 1 = (pre ++ suf).length := by
        rw [hLwDeg]; simp
      have hmem := clientState_unlinkHalfEdgeProg_mem (c := c) (s := s) h.2 hflag1 hw_mem
        (by omega) hdeg_pos a
      dsimp only at hmem
      rw [hlen_sub] at hmem
      exact hmem
    refine ⟨hn, hm, fun x ↦ ?_, fun w' ↦ ?_⟩
    · rw [hs'_eq (inUAddr c x.1)]
      simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
      repeat (rw [ite_eq_right (by omega)])
      by_cases hxh : x = h
      · subst hxh
        rw [ite_eq_left rfl]
        exact ⟨fun hc ↦ (hc.2 (Set.mem_insert _ _)).elim, fun _ ↦ rfl⟩
      · have hne : c.sb + 16 + 8 * c.n + 12 * c.m + x.1 ≠
            c.sb + 16 + 8 * c.n + 12 * c.m + h.1 := by
          have := Fin.val_ne_of_ne hxh; omega
        rw [ite_eq_right hne]
        have hx0 := hd.inU_spec x
        refine ⟨fun hc ↦ hx0.1 ⟨hc.1, fun hr ↦ hc.2 (Set.mem_insert_of_mem _ hr)⟩,
          fun hc ↦ hx0.2 (fun hr ↦ hc ⟨hr.1, by
            intro hmem; rcases Set.mem_insert_iff.mp hmem with rfl | h'
            · exact hxh rfl
            · exact hr.2 h'⟩)⟩
    · by_cases hw' : w' = w
      · subst hw'
        refine ⟨pre ++ suf, ?_, ?_, ?_, ?_⟩
        · have hhead' : s'.mem (uHeadAddr c w.1) =
              if pre = [] then nx else s.mem (uHeadAddr c w.1) := by
            rw [hs'_eq (uHeadAddr c w.1)]
            simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            by_cases hpre : pre = []
            · have hnot : ¬(pr < 2 * c.m) := by rw [hpr_lt_iff]; exact not_not.mpr hpre
              rw [ite_eq_left ⟨hnot, trivial⟩, ite_eq_left hpre]
            · have hlt : pr < 2 * c.m := hpr_lt_iff.mpr hpre
              rw [ite_eq_right (by simp [hlt]), ite_eq_right (by omega), ite_eq_right hpre]
          rw [hhead']
          refine isDList_mem_erase pre suf (2 * c.m) (s.mem (uHeadAddr c w.1)) hLwNd
            (fun x _ ↦ by omega) hLwD (fun x _ ↦ ?_) (fun x _ ↦ ?_)
          · rw [hs'_eq (uPrevAddr c x.1)]
            simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
            rw [ite_eq_right (by omega)]
            by_cases hc : nx < 2 * c.m ∧ x.1 = nx
            · rw [ite_eq_left ⟨hc.1, by rw [hc.2]⟩, ite_eq_left hc]
            · rw [ite_eq_right (by intro ⟨h1, h2⟩; exact hc ⟨h1, by omega⟩),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right hc]
          · rw [hs'_eq (uNextAddr c x.1)]
            simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            by_cases hc : pr < 2 * c.m ∧ x.1 = pr
            · rw [ite_eq_left ⟨hc.1, by rw [hc.2]⟩, ite_eq_left hc]
            · rw [ite_eq_right (by intro ⟨h1, h2⟩; exact hc ⟨h1, by omega⟩),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hc]
        · exact hLwNd.sublist (List.Sublist.append (List.Sublist.refl pre)
            (List.sublist_cons_self h suf))
        · intro x
          have hmem0 := hLwMem x
          rw [List.mem_append, List.mem_cons] at hmem0
          rw [List.mem_append, Set.mem_insert_iff, not_or]
          constructor
          · intro hx
            have hxh : x ≠ h := by
              intro hEq
              rw [hEq] at hx
              rcases hx with hx1 | hx2
              · exact (List.nodup_append.mp hLwNd).2.2 h hx1 h List.mem_cons_self rfl
              · exact (List.nodup_cons.mp (List.nodup_append.mp hLwNd).2.1).1 hx2
            have hm' := hmem0.mp (by
              rcases hx with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inr h2))
            exact ⟨hm'.1, hm'.2.1, hxh, hm'.2.2⟩
          · rintro ⟨ho, hnotS, hxh, hnotR⟩
            rcases hmem0.mpr ⟨ho, hnotS, hnotR⟩ with h1 | rfl | h2
            · exact Or.inl h1
            · exact (hxh rfl).elim
            · exact Or.inr h2
        · rw [hs'_eq (uDegAddr c w.1), ite_eq_left rfl]
      · obtain ⟨Lw', hD', hnd', hmem', hdeg'⟩ := hd.u_lists w'
        have hne_w : w'.1 ≠ w.1 := Fin.val_ne_of_ne hw'
        have hdisj_pr : ∀ x ∈ Lw', x.1 ≠ pr := by
          intro x hx hxp
          rcases hpr_cases with ⟨_, heq⟩ | ⟨p, hp, heq⟩
          · dsimp only [pr] at hxp; rw [heq] at hxp; omega
          · have hxp' : x = p := Fin.ext (hxp.trans heq)
            have ho1 := ((hmem' x).mp hx).1
            have ho2 := ((hLwMem p).mp (List.mem_append_left _ hp)).1
            rw [hxp'] at ho1
            exact hw' (ho1.symm.trans ho2)
        have hdisj_nx : ∀ x ∈ Lw', x.1 ≠ nx := by
          intro x hx hxn
          rcases hnx_cases with ⟨_, heq⟩ | ⟨z, hz, heq⟩
          · dsimp only [nx] at hxn; rw [heq] at hxn; omega
          · have hxz' : x = z := Fin.ext (hxn.trans heq)
            have ho1 := ((hmem' x).mp hx).1
            have ho2 := ((hLwMem z).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hz))).1
            rw [hxz'] at ho1
            exact hw' (ho1.symm.trans ho2)
        refine ⟨Lw', ?_, hnd', ?_, ?_⟩
        · have hhead' : s'.mem (uHeadAddr c w'.1) = s.mem (uHeadAddr c w'.1) := by
            rw [hs'_eq (uHeadAddr c w'.1)]
            simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by intro ⟨_, heq⟩; omega), ite_eq_right (by omega)]
          rw [hhead']
          refine isDList_congr (fun x hx ↦ ?_) (fun x hx ↦ ?_) hD'
          · rw [hs'_eq (uPrevAddr c x.1)]
            simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
            rw [ite_eq_right (by omega),
              ite_eq_right (by intro ⟨_, heq⟩; exact hdisj_nx x hx (by omega)),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [hs'_eq (uNextAddr c x.1)]
            simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
            rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by intro ⟨_, heq⟩; exact hdisj_pr x hx (by omega)),
              ite_eq_right (by omega), ite_eq_right (by omega)]
        · intro x
          rw [hmem', Set.mem_insert_iff, not_or]
          constructor
          · rintro ⟨ho, hnotS, hnotR⟩
            refine ⟨ho, hnotS, ?_, hnotR⟩
            rintro rfl
            exact hw' ho.symm
          · rintro ⟨ho, hnotS, _, hnotR⟩; exact ⟨ho, hnotS, hnotR⟩
        · rw [hs'_eq (uDegAddr c w'.1)]
          simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
          rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hdeg'
  · -- `inU[h] = 0`: `unlinkHalfEdgeProg` is a no-op; `insert h removed` matches.
    have hflag0 : s.mem (inUAddr c h.1) = 0 := (hd.inU_spec h).2 hflag
    have hs'_eq : s' = s := clientState_unlinkHalfEdgeProg_of_zero h.2 hflag0
    change DynUInvPartial inp c S (insert h removed) s'
    rw [hs'_eq]
    refine ⟨hn, hm, fun x ↦ ?_, fun w ↦ ?_⟩
    · have hx0 := hd.inU_spec x
      by_cases hxh : x = h
      · subst hxh
        exact ⟨fun hc ↦ (hc.2 (Set.mem_insert _ _)).elim, fun _ ↦ hflag0⟩
      · exact ⟨fun hc ↦ hx0.1 ⟨hc.1, fun hr ↦ hc.2 (Set.mem_insert_of_mem _ hr)⟩,
          fun hc ↦ hx0.2 (fun hr ↦ hc ⟨hr.1, by
            intro hmem; rcases Set.mem_insert_iff.mp hmem with rfl | h'
            · exact hxh rfl
            · exact hr.2 h'⟩)⟩
    · obtain ⟨L, hD, hnd, hmem, hdeg⟩ := hd.u_lists w
      refine ⟨L, hD, hnd, fun x ↦ ?_, hdeg⟩
      rw [hmem x, Set.mem_insert_iff, not_or]
      constructor
      · rintro ⟨ho, hnotS, hnotR⟩
        refine ⟨ho, hnotS, fun hxh ↦ hflag ⟨hxh ▸ hnotS, hxh ▸ hnotR⟩, hnotR⟩
      · rintro ⟨ho, hnotS, _, hnotR⟩; exact ⟨ho, hnotS, hnotR⟩

/-! ### 7. Vertex Addition (`addVertexProg_spec`) and Expansion (`expandProg_spec`) -/

private theorem adjUnlink_loop_spec {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {S : Set (Fin n)} :
    ∀ (L : List (Fin (2 * c.m))) (k head : ℕ) (removed : Set (Fin (2 * c.m))) (s : Memory.State),
      L.length ≤ k →
      (hs : StaticGraphInv inp c s) →
      IsSList c s head L →
      DynUInvPartial inp c S removed s →
      let p := boundedWhile (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m) adjUnlinkStep c k head
      let s' := (Memory.spec 0).clientState s p
      DynUInvPartial inp c S (removed ∪ {h | ∃ e ∈ L, h.1 = (heTwinSpec (m := inp.edges.length)
        ⟨e.1, by have := hs.m_eq; omega⟩).1}) s' ∧
      memoryCost p s ≤ 13 * L.length ∧
      (∀ a, StaticAddr c a → s'.mem a = s.mem a) := by
  intro L
  induction L with
  | nil =>
    intro k head removed s _ hs hS hd
    have hge : ¬(head < 2 * c.m) := by rw [hS]; exact Nat.lt_irrefl _
    dsimp only
    rw [boundedWhile_of_not (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m)
      adjUnlinkStep c k head hge, clientState_pure, memoryCost_pure]
    refine ⟨by simpa using hd, Nat.zero_le _, fun _ _ ↦ rfl⟩
  | cons e es ih =>
    intro k head removed s hk hs hS hd
    cases k with
    | zero => simp at hk
    | succ k =>
      have hm := hs.m_eq
      rcases hS with ⟨rfl, hS_es⟩
      dsimp only
      rw [boundedWhile, ite_eq_left e.2, clientState_bind, memoryCost_bind']
      have htw_read : s.mem (heTwinAddr c e.1) =
          (heTwinSpec (m := inp.edges.length) ⟨e.1, by omega⟩).1 :=
        (hs.he_spec ⟨e.1, by omega⟩).2.2
      let tw : Fin (2 * c.m) := ⟨(heTwinSpec (m := inp.edges.length) ⟨e.1, by omega⟩).1,
        by have := (heTwinSpec (m := inp.edges.length) ⟨e.1, by omega⟩).2; omega⟩
      have hstep_st : (Memory.spec 0).clientState s (adjUnlinkStep (c, e.1)) =
          (Memory.spec 0).clientState s (unlinkHalfEdgeProg (c, tw.1)) := by
        rw [clientState_adjUnlinkStep_of_lt e.2, htw_read]
      have hstep_res : (Memory.spec 0).clientResult s (adjUnlinkStep (c, e.1)) =
          s.mem (adjNextAddr c e.1) :=
        clientResult_adjUnlinkStep_of_lt e.2
      rw [hstep_res, hstep_st]
      let s1 := (Memory.spec 0).clientState s (unlinkHalfEdgeProg (c, tw.1))
      have hpres1 : ∀ a, StaticAddr c a → s1.mem a = s.mem a :=
        fun a ha ↦ preservesAt_unlinkHalfEdgeProg ha s
      have hs1 : StaticGraphInv inp c s1 := hs.congr_immutable fun a ha ↦ hpres1 a ha.toStaticAddr
      have hS1 : IsSList c s1 (s.mem (adjNextAddr c e.1)) es :=
        isSList_congr (fun x _ ↦ hpres1 _ (Or.inr (Or.inl
          ⟨by simp only [vertexAddr_offsets, halfEdgeAddr_offsets]; omega,
            by simp only [halfEdgeAddr_offsets]; omega⟩))) hS_es
      have hd1 : DynUInvPartial inp c S (insert tw removed) s1 :=
        unlinkHalfEdgeProg_spec hs hd tw
      obtain ⟨hd_end, hcost_end, hpres_end⟩ := ih k (s.mem (adjNextAddr c e.1)) (insert tw removed)
        s1 (by simpa using hk) hs1 hS1 hd1
      have hset_eq : insert tw removed ∪ {h : Fin (2 * c.m) | ∃ e' ∈ es,
          h.1 = (heTwinSpec (m := inp.edges.length) ⟨e'.1, by omega⟩).1} =
          removed ∪ {h : Fin (2 * c.m) | ∃ e' ∈ e :: es,
            h.1 = (heTwinSpec (m := inp.edges.length) ⟨e'.1, by omega⟩).1} := by
        ext h
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro ((rfl | hr) | ⟨e', he', hh⟩)
          · exact Or.inr ⟨e, Or.inl rfl, rfl⟩
          · exact Or.inl hr
          · exact Or.inr ⟨e', Or.inr he', hh⟩
        · rintro (hr | ⟨e', rfl | he', hh⟩)
          · exact Or.inl (Or.inr hr)
          · exact Or.inl (Or.inl (Fin.ext hh))
          · exact Or.inr ⟨e', he', hh⟩
      rw [hset_eq] at hd_end
      have hcost1 := memoryCost_adjUnlinkStep_le (c, e.1) s
      refine ⟨hd_end, ?_, fun a ha ↦ (hpres_end a ha).trans (hpres1 a ha)⟩
      dsimp only [s1] at hcost_end
      simp only [List.length_cons]
      omega

/-- Full functional and cost specification of `addVertexProg (c, ((v.1, p.1), pushW2))`. -/
theorem addVertexProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {S : Set (Fin n)} {s : Memory.State}
    (hs : StaticGraphInv inp c s) (hd : DynUInv inp c S s)
    (v p : Fin n) (pushW2 : ℕ) (hw2t : pushW2 = 1 → s.mem (w2TailAddr c) < n) :
    let s' := (Memory.spec 0).clientState s (addVertexProg (c, ((v.1, p.1), pushW2)))
    StaticGraphInv inp c s' ∧
    DynUInv inp c (insert v S) s' ∧
    s'.mem (inTAddr c v.1) = 1 ∧
    s'.mem (parentAddr c v.1) = p.1 ∧
    (∀ x : Fin n, x ≠ v → s'.mem (inTAddr c x.1) = s.mem (inTAddr c x.1) ∧
      s'.mem (parentAddr c x.1) = s.mem (parentAddr c x.1)) ∧
    (pushW2 = 0 → ∀ a, (a < parentAddr c 0 ∨ (w2ArrAddr c 0 ≤ a ∧ a < uPrevAddr c 0)) →
      s'.mem a = s.mem a) ∧
    (pushW2 = 1 →
      s'.mem (w2TailAddr c) = s.mem (w2TailAddr c) + 1 ∧
      s'.mem (w2ArrAddr c (s.mem (w2TailAddr c))) = v.1 ∧
      (∀ i < n, i ≠ s.mem (w2TailAddr c) → s'.mem (w2ArrAddr c i) = s.mem (w2ArrAddr c i)) ∧
      s'.mem (w2HeadAddr c) = s.mem (w2HeadAddr c) ∧
      s'.mem (w1HeadAddr c) = s.mem (w1HeadAddr c) ∧
      s'.mem (w1TailAddr c) = s.mem (w1TailAddr c) ∧
      s'.mem (w0TopAddr c) = s.mem (w0TopAddr c) ∧
      (∀ i < n, s'.mem (w1ArrAddr c i) = s.mem (w1ArrAddr c i)) ∧
      (∀ i < n, s'.mem (w0ArrAddr c i) = s.mem (w0ArrAddr c i))) ∧
    memoryCost (addVertexProg (c, ((v.1, p.1), pushW2))) s ≤
      6 + 13 * (G.neighborSet v).ncard := by
  have hn := hs.n_eq
  have hm := hs.m_eq
  obtain ⟨Lv, hLvS, hLvNd, hLvMem⟩ := hs.adj_lists v
  have hLv_len : Lv.length = (G.neighborSet v).ncard := hs.adjList_length hLvNd hLvMem
  have hLv_le : Lv.length ≤ 2 * c.m := by
    have := hLvNd.length_le_card; simpa [Fintype.card_fin] using this
  -- Split `addVertexProg` into its pre-loop writes `sPre` and the `boundedWhile` adjacency loop.
  let preProg : Memory.Prog Unit := do
    Memory.write (inTAddr c v.1) 1
    Memory.write (parentAddr c v.1) p.1
    if pushW2 = 1 then
      let t ← Memory.read (w2TailAddr c)
      if t < c.n then
        Memory.write (w2ArrAddr c t) v.1
        Memory.write (w2TailAddr c) (t + 1)
      else pure ()
    else pure ()
  let sPre := (Memory.spec 0).clientState s preProg
  have hpre_eq : ∀ a : ℕ, sPre.mem a =
      if pushW2 = 1 ∧ a = w2TailAddr c then s.mem (w2TailAddr c) + 1
      else if pushW2 = 1 ∧ a = w2ArrAddr c (s.mem (w2TailAddr c)) then v.1
      else if a = parentAddr c v.1 then p.1
      else if a = inTAddr c v.1 then 1
      else s.mem a := by
    intro a
    dsimp only [sPre, preProg]
    rw [clientState_bind_write, clientState_bind_write, prog_clientState_ite]
    by_cases hp1 : pushW2 = 1
    · have ht_lt : s.mem (w2TailAddr c) < c.n := by rw [hn]; exact hw2t hp1
      rw [ite_eq_left hp1, clientState_bind_read]
      dsimp only
      have hw2t_r : Function.update (Function.update s.mem (inTAddr c v.1) 1) (parentAddr c v.1)
          p.1 (w2TailAddr c) = s.mem (w2TailAddr c) := by
        rw [Function.update_of_ne (by simp only [headerAddr_offsets, vertexAddr_offsets]; omega),
          Function.update_of_ne (by simp only [headerAddr_offsets, vertexAddr_offsets]; omega)]
      simp only [hw2t_r]
      rw [prog_clientState_ite, ite_eq_left ht_lt, clientState_bind_write, clientState_write]
      simp only [Function.update_apply, hp1, true_and]
    · rw [ite_eq_right hp1, clientState_pure]
      simp only [Function.update_apply, hp1, false_and, ↓reduceIte]
  have hpre_cost : memoryCost preProg s ≤ 5 := by
    dsimp only [preProg]
    refine memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
      memoryCost_ite_le (k := 3) (memoryCost_read_bind_le fun _ _ ↦
        memoryCost_ite_le (k := 2) (memoryCost_write_bind_le fun _ _ ↦ (memoryCost_write _ _ _).le)
          ((memoryCost_pure () _).le.trans (Nat.zero_le _)))
        ((memoryCost_pure () _).le.trans (Nat.zero_le _))
  have hsPre_static : StaticGraphInv inp c sPre := hs.congr_immutable fun a ha ↦ by
    rw [hpre_eq a]
    simp only [headerAddr_offsets, vertexAddr_offsets, immutableAddr_iff] at ha ⊢
    have hv_lt : v.1 < c.n := by omega
    by_cases hp1 : pushW2 = 1
    · have ht_lt : s.mem (w2TailAddr c) < c.n := by rw [hn]; exact hw2t hp1
      simp only [headerAddr_offsets] at ht_lt
      rcases ha with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 <;>
        repeat (rw [ite_eq_right (by omega)])
    · simp only [hp1, false_and, ↓reduceIte]
      rcases ha with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 <;>
        repeat (rw [ite_eq_right (by omega)])
  have hLvS_pre : IsSList c sPre (sPre.mem (adjHeadAddr c v.1)) Lv := by
    have hh : sPre.mem (adjHeadAddr c v.1) = s.mem (adjHeadAddr c v.1) := by
      rw [hpre_eq]
      simp only [headerAddr_offsets, vertexAddr_offsets]
      by_cases hp1 : pushW2 = 1
      · have := hw2t hp1; simp only [headerAddr_offsets] at this
        repeat (rw [ite_eq_right (by omega)])
      · simp only [hp1, false_and, ↓reduceIte]; repeat (rw [ite_eq_right (by omega)])
    rw [hh]
    refine isSList_congr (fun x _ ↦ ?_) hLvS
    rw [hpre_eq]
    simp only [headerAddr_offsets, vertexAddr_offsets, halfEdgeAddr_offsets]
    by_cases hp1 : pushW2 = 1
    · have := hw2t hp1; simp only [headerAddr_offsets] at this
      repeat (rw [ite_eq_right (by omega)])
    · simp only [hp1, false_and, ↓reduceIte]; repeat (rw [ite_eq_right (by omega)])
  have hdPre : DynUInvPartial inp c S ∅ sPre :=
    dynUInvPartial_empty_iff.mpr (hd.congr_u fun a ha ↦ by
      rw [hpre_eq a]
      simp only [headerAddr_offsets, vertexAddr_offsets, halfEdgeAddr_offsets, scratchSize_eq_add]
        at ha ⊢
      by_cases hp1 : pushW2 = 1
      · have := hw2t hp1; simp only [headerAddr_offsets] at this
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> repeat (rw [ite_eq_right (by omega)])
      · simp only [hp1, false_and, ↓reduceIte]
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> repeat (rw [ite_eq_right (by omega)]))
  have hprog_eq : addVertexProg (c, ((v.1, p.1), pushW2)) = (do
      preProg
      let head ← Memory.read (adjHeadAddr c v.1)
      let _ ← boundedWhile (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m)
        adjUnlinkStep c (2 * c.m) head
      pure ()) :=
    addVertexProg_eq_pre_loop (by omega) (by omega)
  obtain ⟨hdEnd, hcostLoop, hpresLoop⟩ := adjUnlink_loop_spec Lv (2 * c.m)
    (sPre.mem (adjHeadAddr c v.1)) ∅ sPre hLv_le hsPre_static hLvS_pre hdPre
  have hst_eq : (Memory.spec 0).clientState s (addVertexProg (c, ((v.1, p.1), pushW2))) =
      (Memory.spec 0).clientState sPre
        (boundedWhile (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m)
          adjUnlinkStep c (2 * c.m) (sPre.mem (adjHeadAddr c v.1))) := by
    rw [hprog_eq, clientState_bind, clientState_bind_read, clientState_bind, clientState_pure]
  have hdyn_insert : DynUInv inp c (insert v S)
      ((Memory.spec 0).clientState s (addVertexProg (c, ((v.1, p.1), pushW2)))) := by
    rw [hst_eq]
    have hrem_iff : ∀ h : Fin (2 * c.m),
        (h ∈ (∅ ∪ {h : Fin (2 * c.m) | ∃ e ∈ Lv,
          h.1 = (heTwinSpec (m := inp.edges.length) ⟨e.1, by omega⟩).1})) ↔
        heTargetSpec inp ⟨h.1, by omega⟩ = v := by
      intro h
      simp only [Set.empty_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e, he, hh⟩
        have ho : heOwnerSpec inp ⟨e.1, by omega⟩ = v := (hLvMem e).mp he
        have hEq : (⟨h.1, by omega⟩ : Fin (2 * inp.edges.length)) =
            heTwinSpec ⟨e.1, by omega⟩ := Fin.ext hh
        rw [hEq, heTargetSpec_twin, ho]
      · intro ht
        let tw : Fin (2 * inp.edges.length) := heTwinSpec ⟨h.1, by omega⟩
        refine ⟨⟨tw.1, by omega⟩, (hLvMem ⟨tw.1, by omega⟩).mpr ?_, ?_⟩
        · dsimp only [tw]; rw [heOwnerSpec_twin, ht]
        · have hinvol := heTwinSpec_invol (⟨h.1, by omega⟩ : Fin (2 * inp.edges.length))
          exact (congrArg Fin.val hinvol).symm
    refine ⟨hn, hm, fun h ↦ ?_, fun w ↦ ?_⟩
    · have h1 := hdEnd.inU_spec ⟨h.1, by omega⟩
      have hrem := hrem_iff ⟨h.1, by omega⟩
      exact ⟨fun hnot ↦ h1.1 ⟨fun hS ↦ hnot (Set.mem_insert_of_mem _ hS),
          fun hR ↦ hnot (hrem.mp hR ▸ Set.mem_insert _ _)⟩,
        fun hmem ↦ h1.2 (fun hc ↦ by
          rcases Set.mem_insert_iff.mp hmem with rfl | hS
          · exact hc.2 (hrem.mpr rfl)
          · exact hc.1 hS)⟩
    · obtain ⟨L, hD, hnd, hmem, hdeg⟩ := hdEnd.u_lists w
      refine ⟨L, hD, hnd, fun h ↦ ?_, hdeg⟩
      have h1 := hmem h
      rw [hrem_iff h] at h1
      rw [h1, Set.mem_insert_iff, not_or]
      tauto
  refine ⟨hs.congr_immutable (fun a ha ↦ preservesAt_addVertexProg ha s), hdyn_insert, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hst_eq, hpresLoop _ (Or.inl (by simp only [vertexAddr_offsets]; omega)), hpre_eq]
    simp only [headerAddr_offsets, vertexAddr_offsets]
    by_cases hp1 : pushW2 = 1
    · have := hw2t hp1; simp only [headerAddr_offsets] at this
      repeat (rw [ite_eq_right (by omega)])
      rw [ite_true]
    · simp only [hp1, false_and, ↓reduceIte]
      rw [ite_eq_right (by omega)]
  · rw [hst_eq, hpresLoop _ (Or.inl (by simp only [vertexAddr_offsets]; omega)), hpre_eq]
    simp only [headerAddr_offsets, vertexAddr_offsets]
    by_cases hp1 : pushW2 = 1
    · have := hw2t hp1; simp only [headerAddr_offsets] at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_true]
    · simp only [hp1, false_and, ↓reduceIte]
  · intro x hxv
    have hne : x.1 ≠ v.1 := Fin.val_ne_of_ne hxv
    refine ⟨?_, ?_⟩
    · rw [hst_eq, hpresLoop _ (Or.inl (by simp only [vertexAddr_offsets]; omega)), hpre_eq]
      simp only [headerAddr_offsets, vertexAddr_offsets]
      by_cases hp1 : pushW2 = 1
      · have := hw2t hp1; simp only [headerAddr_offsets] at this
        repeat (rw [ite_eq_right (by omega)])
      · simp only [hp1, false_and, ↓reduceIte]; repeat (rw [ite_eq_right (by omega)])
    · rw [hst_eq, hpresLoop _ (Or.inl (by simp only [vertexAddr_offsets]; omega)), hpre_eq]
      simp only [headerAddr_offsets, vertexAddr_offsets]
      by_cases hp1 : pushW2 = 1
      · have := hw2t hp1; simp only [headerAddr_offsets] at this
        repeat (rw [ite_eq_right (by omega)])
      · simp only [hp1, false_and, ↓reduceIte]; repeat (rw [ite_eq_right (by omega)])
  · intro hp0 a ha
    have hstat : StaticAddr c a := by
      rcases ha with h1 | ⟨h1, h2⟩
      · exact Or.inl (by simp only [vertexAddr_offsets] at h1 ⊢; omega)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
    rw [hst_eq, hpresLoop a hstat, hpre_eq a]
    simp only [hp0, show (0 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte]
    simp only [vertexAddr_offsets, halfEdgeAddr_offsets] at ha ⊢
    rcases ha with h1 | ⟨h1, h2⟩ <;> repeat (rw [ite_eq_right (by omega)])
  · intro hp1
    have ht_lt : s.mem (w2TailAddr c) < n := hw2t hp1
    refine ⟨?_, ?_, fun i hi hne ↦ ?_, ?_, ?_, ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hst_eq, hpresLoop _ (Or.inl
          (by simp only [headerAddr_offsets, vertexAddr_offsets]; omega)),
        hpre_eq, ite_eq_left ⟨hp1, rfl⟩]
    · rw [hst_eq, hpresLoop _ (Or.inr (Or.inl ⟨by simp only [vertexAddr_offsets]; omega,
        by simp only [vertexAddr_offsets, halfEdgeAddr_offsets]; omega⟩)), hpre_eq,
        ite_eq_right (by simp only [headerAddr_offsets, vertexAddr_offsets]; omega),
        ite_eq_left ⟨hp1, rfl⟩]
    · rw [hst_eq, hpresLoop _ (Or.inr (Or.inl ⟨by simp only [vertexAddr_offsets]; omega,
        by simp only [vertexAddr_offsets, halfEdgeAddr_offsets]; omega⟩)), hpre_eq]
      simp only [headerAddr_offsets, vertexAddr_offsets] at hne ⊢
      rw [ite_eq_right (by omega), ite_eq_right (by intro ⟨_, heq⟩; omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [hst_eq, hpresLoop _ (Or.inl
          (by simp only [headerAddr_offsets, vertexAddr_offsets]; omega)), hpre_eq]
      simp only [headerAddr_offsets, vertexAddr_offsets]
      repeat (rw [ite_eq_right (by omega)])
    · rw [hst_eq, hpresLoop _ (Or.inl
          (by simp only [headerAddr_offsets, vertexAddr_offsets]; omega)), hpre_eq]
      simp only [headerAddr_offsets, vertexAddr_offsets]
      repeat (rw [ite_eq_right (by omega)])
    · rw [hst_eq, hpresLoop _ (Or.inl
          (by simp only [headerAddr_offsets, vertexAddr_offsets]; omega)), hpre_eq]
      simp only [headerAddr_offsets, vertexAddr_offsets]
      repeat (rw [ite_eq_right (by omega)])
    · rw [hst_eq, hpresLoop _ (Or.inl
          (by simp only [headerAddr_offsets, vertexAddr_offsets]; omega)), hpre_eq]
      simp only [headerAddr_offsets, vertexAddr_offsets]
      repeat (rw [ite_eq_right (by omega)])
    · rw [hst_eq, hpresLoop _ (Or.inr (Or.inl ⟨by simp only [vertexAddr_offsets]; omega,
        by simp only [vertexAddr_offsets, halfEdgeAddr_offsets]; omega⟩)), hpre_eq]
      simp only [headerAddr_offsets, vertexAddr_offsets] at ht_lt ⊢
      repeat (rw [ite_eq_right (by omega)])
    · rw [hst_eq, hpresLoop _ (Or.inr (Or.inl ⟨by simp only [vertexAddr_offsets]; omega,
        by simp only [vertexAddr_offsets, halfEdgeAddr_offsets]; omega⟩)), hpre_eq]
      simp only [headerAddr_offsets, vertexAddr_offsets] at ht_lt ⊢
      repeat (rw [ite_eq_right (by omega)])
  · have hmc_tail : memoryCost (do
        let head ← Memory.read (adjHeadAddr c v.1)
        let _ ← boundedWhile (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m)
          adjUnlinkStep c (2 * c.m) head
        pure ()) sPre =
        1 + memoryCost (boundedWhile (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m)
          adjUnlinkStep c (2 * c.m) (sPre.mem (adjHeadAddr c v.1))) sPre := by
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_pure]
      omega
    rw [hprog_eq, memoryCost_bind']
    change memoryCost preProg s + memoryCost _ sPre ≤ _
    rw [hmc_tail, ← hLv_len]
    omega

/-- Full functional, termination (`ExpandTerminates`), and exact vertex-charged `memoryCost`
specification of `expandProg (c, u.1)`. -/
theorem expandProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {S : Set (Fin n)} {s : Memory.State}
    (hs : StaticGraphInv inp c s) (hd : DynUInv inp c S s)
    (u : Fin n) (huS : u ∈ S)
    (hw2t : s.mem (w2TailAddr c) + {x : Fin n | x ∉ S ∧ G.Adj u x}.ncard ≤ n) :
    let Vout : Set (Fin n) := {x : Fin n | x ∉ S ∧ G.Adj u x}
    let s' := (Memory.spec 0).clientState s (expandProg (c, u.1))
    ExpandTerminates c u.1 s ∧
    StaticGraphInv inp c s' ∧
    DynUInv inp c (S ∪ Vout) s' ∧
    (∃ newVerts : List (Fin n),
      newVerts.Nodup ∧
      (∀ x : Fin n, x ∈ newVerts ↔ x ∈ Vout) ∧
      s'.mem (w2TailAddr c) = s.mem (w2TailAddr c) + newVerts.length ∧
      (∀ (i : ℕ) (hi : i < newVerts.length),
        s'.mem (w2ArrAddr c (s.mem (w2TailAddr c) + i)) = (newVerts[i]).1) ∧
      (∀ i < s.mem (w2TailAddr c), s'.mem (w2ArrAddr c i) = s.mem (w2ArrAddr c i)) ∧
      memoryCost (expandProg (c, u.1)) s ≤
        1 + (newVerts.map fun x ↦ 8 + 13 * (G.neighborSet x).ncard).sum) ∧
    (∀ x ∈ Vout, s'.mem (inTAddr c x.1) = 1 ∧ s'.mem (parentAddr c x.1) = u.1) ∧
    (∀ x : Fin n, x ∉ Vout →
      s'.mem (inTAddr c x.1) = s.mem (inTAddr c x.1) ∧
      s'.mem (parentAddr c x.1) = s.mem (parentAddr c x.1)) ∧
    s'.mem (w2HeadAddr c) = s.mem (w2HeadAddr c) ∧
    s'.mem (w1HeadAddr c) = s.mem (w1HeadAddr c) ∧
    s'.mem (w1TailAddr c) = s.mem (w1TailAddr c) ∧
    s'.mem (w0TopAddr c) = s.mem (w0TopAddr c) ∧
    (∀ i < n, s'.mem (w1ArrAddr c i) = s.mem (w1ArrAddr c i)) ∧
    (∀ i < n, s'.mem (w0ArrAddr c i) = s.mem (w0ArrAddr c i)) := by
  have hn := hs.n_eq
  have hm := hs.m_eq
  -- Prove by induction on `k` (cutoff remaining) with `Vout.ncard ≤ k`.
  suffices hloop : ∀ (k : ℕ) (S₀ : Set (Fin n)) (s₀ : Memory.State),
      StaticGraphInv inp c s₀ →
      DynUInv inp c S₀ s₀ →
      u ∈ S₀ →
      {x : Fin n | x ∉ S₀ ∧ G.Adj u x}.ncard ≤ k →
      s₀.mem (w2TailAddr c) + {x : Fin n | x ∉ S₀ ∧ G.Adj u x}.ncard ≤ n →
      let V₀ : Set (Fin n) := {x : Fin n | x ∉ S₀ ∧ G.Adj u x}
      let p := boundedWhile (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m)
        expandStep (c, u.1) k (s₀.mem (uHeadAddr c u.1))
      let s₁ := (Memory.spec 0).clientState s₀ p
      whileSafe (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m) expandStep
        (fun _ _ _ => True) 0 (c, u.1) k (s₀.mem (uHeadAddr c u.1)) s₀ ∧
      StaticGraphInv inp c s₁ ∧
      DynUInv inp c (S₀ ∪ V₀) s₁ ∧
      (∃ newVerts : List (Fin n),
        newVerts.Nodup ∧
        (∀ x : Fin n, x ∈ newVerts ↔ x ∈ V₀) ∧
        s₁.mem (w2TailAddr c) = s₀.mem (w2TailAddr c) + newVerts.length ∧
        (∀ (i : ℕ) (hi : i < newVerts.length),
          s₁.mem (w2ArrAddr c (s₀.mem (w2TailAddr c) + i)) = (newVerts[i]).1) ∧
        (∀ i < s₀.mem (w2TailAddr c), s₁.mem (w2ArrAddr c i) = s₀.mem (w2ArrAddr c i)) ∧
        memoryCost p s₀ ≤ (newVerts.map fun x ↦ 8 + 13 * (G.neighborSet x).ncard).sum) ∧
      (∀ x ∈ V₀, s₁.mem (inTAddr c x.1) = 1 ∧ s₁.mem (parentAddr c x.1) = u.1) ∧
      (∀ x : Fin n, x ∉ V₀ →
        s₁.mem (inTAddr c x.1) = s₀.mem (inTAddr c x.1) ∧
        s₁.mem (parentAddr c x.1) = s₀.mem (parentAddr c x.1)) ∧
      s₁.mem (w2HeadAddr c) = s₀.mem (w2HeadAddr c) ∧
      s₁.mem (w1HeadAddr c) = s₀.mem (w1HeadAddr c) ∧
      s₁.mem (w1TailAddr c) = s₀.mem (w1TailAddr c) ∧
      s₁.mem (w0TopAddr c) = s₀.mem (w0TopAddr c) ∧
      (∀ i < n, s₁.mem (w1ArrAddr c i) = s₀.mem (w1ArrAddr c i)) ∧
      (∀ i < n, s₁.mem (w0ArrAddr c i) = s₀.mem (w0ArrAddr c i)) by
    have hV_le : {x : Fin n | x ∉ S ∧ G.Adj u x}.ncard ≤ c.n := by
      have hle : {x : Fin n | x ∉ S ∧ G.Adj u x}.ncard ≤ n := by
        calc
          {x : Fin n | x ∉ S ∧ G.Adj u x}.ncard ≤ (Set.univ : Set (Fin n)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
          _ = n := by rw [Set.ncard_univ, Nat.card_fin]
      omega
    obtain ⟨hws, hs', hd', ⟨nv, hnv1, hnv2, hnv3, hnv4, hnv5, hnv_cost⟩,
      hinT, hoth, hw2h, hw1h, hw1t, hw0t, hw1a, hw0a⟩ := hloop c.n S s hs hd huS hV_le hw2t
    obtain ⟨hexp_st, hexp_cost⟩ := expandProg_eval_of_lt (c := c) (u := u.1) (s := s) (by omega)
    rw [hexp_st, hexp_cost]
    exact ⟨fun _ ↦ hws, hs', hd',
      ⟨nv, hnv1, hnv2, hnv3, hnv4, hnv5, by omega⟩,
      hinT, hoth, hw2h, hw1h, hw1t, hw0t, hw1a, hw0a⟩
  intro k
  induction k with
  | zero =>
    intro S₀ s₀ hs₀ hd₀ _ hcard _
    have hV_empty : {x : Fin n | x ∉ S₀ ∧ G.Adj u x} = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hcard)
    have hdeg0 : s₀.mem (uDegAddr c u.1) = 0 := by
      rw [hd₀.uDeg_eq_ncard u, hV_empty, Set.ncard_empty]
    have hge : ¬(s₀.mem (uHeadAddr c u.1) < 2 * c.m) := by
      rw [hd₀.uHead_lt_iff_pos_uDeg u, hdeg0]; decide
    dsimp only
    rw [boundedWhile_of_not (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m)
      expandStep (c, u.1) 0 (s₀.mem (uHeadAddr c u.1)) hge, clientState_pure, memoryCost_pure]
    refine ⟨hge, hs₀, by simpa [hV_empty] using hd₀,
      ⟨[], List.nodup_nil, by simp [hV_empty], by simp, fun i hi ↦ by simp at hi, fun _ _ ↦ rfl,
        Nat.zero_le _⟩,
      fun x hx ↦ by simp [hV_empty] at hx, fun _ _ ↦ ⟨rfl, rfl⟩,
      rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ k ih =>
    intro S₀ s₀ hs₀ hd₀ huS₀ hcard hw2t₀
    by_cases hlt : s₀.mem (uHeadAddr c u.1) < 2 * c.m
    · obtain ⟨Lu, hLuD, hLuNd, hLuMem, hLuDeg⟩ := hd₀.u_lists u
      cases Lu with
      | nil => rw [hLuD] at hlt; exact (Nat.lt_irrefl _ hlt).elim
      | cons h0 hs_rest =>
        have hh0_eq : s₀.mem (uHeadAddr c u.1) = h0.1 := hLuD.1
        obtain ⟨h0_own, h0_notS⟩ := (hLuMem h0).mp List.mem_cons_self
        let v : Fin n := heTargetSpec inp ⟨h0.1, by omega⟩
        have hv_adj : G.Adj u v := (adj_iff_existsUnique_he inp u v).mpr
          ⟨⟨h0.1, by omega⟩, ⟨h0_own, rfl⟩, fun h' ⟨ho', ht'⟩ ↦
            heTargetSpec_injOn_owner inp ho' h0_own ht'⟩
        have hv_in_V : v ∈ ({x : Fin n | x ∉ S₀ ∧ G.Adj u x} : Set (Fin n)) := ⟨h0_notS, hv_adj⟩
        have hV_pos : 0 < ({x : Fin n | x ∉ S₀ ∧ G.Adj u x} : Set (Fin n)).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_in_V⟩
        have hw2_lt : s₀.mem (w2TailAddr c) < n := by omega
        have htgt_read : s₀.mem (heTargetAddr c (s₀.mem (uHeadAddr c u.1))) = v.1 := by
          rw [hh0_eq]; exact (hs₀.he_spec ⟨h0.1, by omega⟩).2.1
        obtain ⟨hstep_st, hstep_res, hstep_cost_eq⟩ :=
          expandStep_eval_of_lt (c := c) (u := u.1) (h := s₀.mem (uHeadAddr c u.1)) (v := v.1)
            (s := s₀) (by omega) hlt htgt_read
        let s₁ := (Memory.spec 0).clientState s₀ (addVertexProg (c, ((v.1, u.1), 1)))
        obtain ⟨hs₁, hd₁, hinTv, hparv, hother_v, _, hw2_1_imp, hadd_c⟩ :=
          addVertexProg_spec hs₀ hd₀ v u 1 (fun _ ↦ hw2_lt)
        have hw2_1 := hw2_1_imp rfl
        have hstep_cost : memoryCost (expandStep ((c, u.1), s₀.mem (uHeadAddr c u.1))) s₀ ≤
            8 + 13 * (G.neighborSet v).ncard := by
          rw [hstep_cost_eq]; omega
        have hV_next : {x : Fin n | x ∉ insert v S₀ ∧ G.Adj u x} =
            {x : Fin n | x ∉ S₀ ∧ G.Adj u x} \ {v} := by
          ext x; simp [Set.mem_insert_iff, not_or]; tauto
        have hV_card_next : {x : Fin n | x ∉ insert v S₀ ∧ G.Adj u x}.ncard + 1 =
            {x : Fin n | x ∉ S₀ ∧ G.Adj u x}.ncard := by
          rw [hV_next, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hv_in_V) (Set.toFinite _),
            Set.ncard_singleton]
          omega
        have hih := ih (insert v S₀) s₁ hs₁ hd₁ (Set.mem_insert_of_mem v huS₀) (by omega)
          (by rw [hw2_1.1]; omega)
        dsimp only at hih ⊢
        rw [whileSafe, ite_eq_left hlt, boundedWhile, ite_eq_left hlt, clientState_bind,
          memoryCost_bind', hstep_res, hstep_st]
        obtain ⟨hws_ih, hs_end, hd_end,
          ⟨nv, hnv_nd, hnv_mem, hnv_tail, hnv_arr, hnv_old, hcost_ih⟩,
          hinT_ih, hother_ih, hw2h_ih, hw1h_ih, hw1t_ih, hw0t_ih, hw1a_ih, hw0a_ih⟩ := hih
        have hunion_eq : insert v S₀ ∪ {x : Fin n | x ∉ insert v S₀ ∧ G.Adj u x} =
            S₀ ∪ {x : Fin n | x ∉ S₀ ∧ G.Adj u x} := by
          ext x
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, not_or]
          by_cases hxv : x = v
          · subst hxv
            refine ⟨fun _ ↦ ?_, fun _ ↦ Or.inl (Or.inl rfl)⟩
            by_cases hvS : v ∈ S₀
            · exact Or.inl hvS
            · exact Or.inr ⟨hvS, hv_adj⟩
          · simp [hxv]
        rw [hunion_eq] at hd_end
        refine ⟨⟨trivial, hws_ih⟩, hs_end, hd_end, ?_, ?_, ?_,
          hw2h_ih.trans hw2_1.2.2.2.1, hw1h_ih.trans hw2_1.2.2.2.2.1,
          hw1t_ih.trans hw2_1.2.2.2.2.2.1, hw0t_ih.trans hw2_1.2.2.2.2.2.2.1,
          fun i hi ↦ (hw1a_ih i hi).trans (hw2_1.2.2.2.2.2.2.2.1 i hi),
          fun i hi ↦ (hw0a_ih i hi).trans (hw2_1.2.2.2.2.2.2.2.2 i hi)⟩
        · refine ⟨v :: nv, List.nodup_cons.mpr
            ⟨fun hv_in ↦ ((hnv_mem v).mp hv_in).1 (Set.mem_insert v S₀), hnv_nd⟩,
            fun x ↦ ?_, by rw [hnv_tail, hw2_1.1]; simp; omega, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
          · rw [List.mem_cons, hnv_mem]
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, not_or]
            by_cases hxv : x = v
            · subst hxv; exact ⟨fun _ ↦ ⟨h0_notS, hv_adj⟩, fun _ ↦ Or.inl rfl⟩
            · simp [hxv]
          · cases i with
            | zero =>
              have h0lt : s₀.mem (w2TailAddr c) < s₁.mem (w2TailAddr c) := by rw [hw2_1.1]; omega
              simpa using (hnv_old (s₀.mem (w2TailAddr c)) h0lt).trans hw2_1.2.1
            | succ i =>
              have hidx : s₀.mem (w2TailAddr c) + (i + 1) = s₁.mem (w2TailAddr c) + i := by
                rw [hw2_1.1]; omega
              rw [hidx]
              exact hnv_arr i (by simpa using hi)
          · have hlt1 : i < s₁.mem (w2TailAddr c) := by rw [hw2_1.1]; omega
            exact (hnv_old i hlt1).trans (hw2_1.2.2.1 i (by omega) (by omega))
          · simp only [List.map_cons, List.sum_cons]
            dsimp only [s₁] at hcost_ih
            omega
        · intro x hx
          by_cases hxv : x = v
          · subst hxv
            have hnot : v ∉ ({x : Fin n | x ∉ insert v S₀ ∧ G.Adj u x} : Set (Fin n)) := by simp
            exact ⟨(hother_ih v hnot).1.trans hinTv, (hother_ih v hnot).2.trans hparv⟩
          · exact hinT_ih x ⟨fun h ↦ hx.1 (by simpa [hxv] using h), hx.2⟩
        · intro x hx
          have hxv : x ≠ v := fun h ↦ hx (h ▸ hv_in_V)
          have hnot : x ∉ ({x : Fin n | x ∉ insert v S₀ ∧ G.Adj u x} : Set (Fin n)) :=
            fun h ↦ hx ⟨fun hS ↦ h.1 (Set.mem_insert_of_mem v hS), h.2⟩
          exact ⟨(hother_ih x hnot).1.trans (hother_v x hxv).1,
            (hother_ih x hnot).2.trans (hother_v x hxv).2⟩
    · have hdeg0 : s₀.mem (uDegAddr c u.1) = 0 := by
        have := (hd₀.uHead_lt_iff_pos_uDeg u).not.mp hlt; omega
      have hV_empty : {x : Fin n | x ∉ S₀ ∧ G.Adj u x} = ∅ := by
        rw [hd₀.uDeg_eq_ncard u] at hdeg0
        exact (Set.ncard_eq_zero (Set.toFinite _)).mp hdeg0
      dsimp only
      rw [whileSafe, ite_eq_right hlt,
        boundedWhile_of_not (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m)
          expandStep (c, u.1) (k + 1) (s₀.mem (uHeadAddr c u.1)) hlt,
        clientState_pure, memoryCost_pure]
      refine ⟨trivial, hs₀, by simpa [hV_empty] using hd₀,
        ⟨[], List.nodup_nil, by simp [hV_empty], by simp, fun i hi ↦ by simp at hi, fun _ _ ↦ rfl,
          Nat.zero_le _⟩,
        fun x hx ↦ by simp [hV_empty] at hx, fun _ _ ↦ ⟨rfl, rfl⟩,
        rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end Papers.arxiv_2303_03125

