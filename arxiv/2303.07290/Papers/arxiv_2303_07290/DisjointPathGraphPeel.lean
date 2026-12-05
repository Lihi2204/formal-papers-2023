module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.DisjointPathGraphPeelBfs
import Mathlib.Tactic.Linarith

/-!
# Augmented `s`–`t` Path Graph Phase A: Path Peeling Correctness and Complexity

Proves functional correctness and `O(m * (λ + 1) + 1)` memory-operation complexity for Phase A of
`pgCore` (Lemma 4.10, `main.tex:1022-1036`): given any CSR-encoded digraph `(G, s, t)` with `s ≠ t`
and a maximum `0/1` flow `F` stored in `sat[0..m-1]`, Phase A peels `λ = minCutSize G s t`
pairwise arc-disjoint simple `s`–`t` dipaths `P_0, ..., P_{λ-1}` into `(pathOff, pathVerts)` (in
reverse order `t → ... → s`) and populates `usedArc[e] = 1 ↔ arcAt e ∈ pathArcSet P` and
`onPath[v] = 1 ↔ v ∈ pathVertSet P`.

## Main definitions

* `Papers.arxiv_2303_07290.PGPeelOuterInv`: Phase A outer-loop invariant and postcondition.

## Main results

* `Papers.arxiv_2303_07290.pgPhaseA_spec`: Phase A outputs `λ` arc-disjoint simple `s`–`t`
  dipaths with exact `usedArc`/`onPath` indicators and `≤ 1 + (18 * m + 14) * (λ + 1)` memory ops.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Context Matching and Memory Decoders -/
/-! ### Part 3: Phase A Backtrace Path Peeling (`pgPeelTraceLoop_spec`) -/

private theorem card_zip_tail_toFinset_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) : (l.zip l.tail).toFinset.card = l.length - 1 := by
  have hnd_zip : (l.zip l.tail).Nodup := by
    have hmap : ((l.zip l.tail).map Prod.fst).Nodup := by
      cases l with
      | nil => simp
      | cons a tl =>
        have hsub : List.Sublist (((a :: tl).zip (a :: tl).tail).map Prod.fst) (a :: tl) := by
          have : ∀ x (ys : List α), ((x :: ys).zip ys).map Prod.fst = (x :: ys).take ys.length := by
            intro x ys; induction ys generalizing x with
            | nil => rfl
            | cons y rest ih => simp [ih]
          simp only [List.tail_cons, this]
          exact List.take_sublist _ _
        exact hnd.sublist hsub
    exact List.Nodup.of_map Prod.fst hmap
  rw [List.toFinset_card_of_nodup hnd_zip, List.length_zip, List.length_tail]
  omega

/-- `minCutSize G s t ≤ (arcSet G).card` whenever `s ≠ t`. -/
theorem pgMinCutSize_le_card_arcSet {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) : minCutSize G s t ≤ (arcSet G).card := by
  have hcut : IsSTCut G s t (G.outArcs {s}) :=
    isSTCut_outArcs G (Finset.mem_singleton_self s) (by simp [hst.symm])
  have hsub : G.outArcs {s} ⊆ arcSet G := fun e he =>
    mem_arcSet.mpr (Digraph.mem_outArcs.mp he).2.2
  exact (minCutSize_le_card hcut).trans (Finset.card_le_card hsub)

private structure PGPeelTraceInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (F U0 : Finset (Fin n × Fin n)) (round qT kt pos0 : ℕ)
    (mem0 : ℕ → ℕ) (core : PGPeelBfsCore G s t c F U0 round qT mem0)
    (step pos : ℕ) (cur : Fin n) (kcur : ℕ) (acc : List (Fin n)) (mem : ℕ → ℕ) : Prop where
  hkcur_lt : kcur < qT
  hstep_le : step + kcur ≤ kt
  hpos_eq : pos = pos0 + step
  hpos0_le : pos0 ≤ 2 * U0.card
  hcur_eq : mem0 (pgQBase c + kcur) = cur.1
  hlen : acc.length = step
  hacc_idx : ∀ w ∈ acc, ∃ kw, kcur < kw ∧ kw < qT ∧ mem0 (pgQBase c + kw) = w.1
  hpath_nodup : (cur :: acc).Nodup
  hpath_last : (cur :: acc).getLast? = some t
  hpath_chain : (cur :: acc).IsChain G.Adj
  hverts_written : ∀ j (hj : j < acc.length),
    mem (pgPathVertsBase c + (pos0 + j)) =
      (acc.reverse[j]'(by rw [List.length_reverse]; exact hj)).1
  houtside : ∀ a,
    (a < pgUsedBase c ∨ (pgVisBase c ≤ a ∧ a < pgPathVertsBase c + pos0) ∨
      pgPathVertsBase c + (2 * (arcSet G).card + 1) ≤ a) →
    mem a = mem0 a
  hcsr : CSRValid G s t mem
  harc_eq : ∀ idx : Fin (arcSet G).card, hcsr.arcAt idx = core.hcsr.arcAt idx
  hflow : hcsr.flowSet c.satBase = F
  hused_sub : hcsr.flowSet (pgUsedBase c) ⊆ F
  hused_eq : hcsr.flowSet (pgUsedBase c) = U0 ∪ ((cur :: acc).zip (cur :: acc).tail).toFinset
  hdisj_U0 : Disjoint U0 ((cur :: acc).zip (cur :: acc).tail).toFinset
  honPath : ∀ v : Fin n,
    mem (pgOnPathBase c + v.1) ≠ 0 ↔ (mem0 (pgOnPathBase c + v.1) ≠ 0 ∨ v ∈ acc)
  hnet : ∀ x : Fin n,
    unitNetOut (F \ hcsr.flowSet (pgUsedBase c)) x =
      unitNetOut (F \ U0) x - (if x = cur then 1 else 0) + (if x = t then 1 else 0)

private theorem pgPeelTraceStep_preserves {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : PGCtx} (hcm : PGCtxMatch G s t c) {F U0 : Finset (Fin n × Fin n)}
    {round qT kt pos0 step pos kcur : ℕ} {cur : Fin n} {acc : List (Fin n)} {mem0 : ℕ → ℕ}
    {core : PGPeelBfsCore G s t c F U0 round qT mem0} {st : Memory.State}
    (hkt_lt : kt < qT) (hpos_lt : pos < 2 * (arcSet G).card + 1)
    (inv : PGPeelTraceInv G s t c F U0 round qT kt pos0 mem0 core step pos cur kcur acc st.mem) :
    let d := (c, ((step, 1), (cur.1, pos)))
    let res := (Memory.spec 0).clientResult st (pgPeelTraceStep d)
    let st' := (Memory.spec 0).clientState st (pgPeelTraceStep d)
    if hk0 : kcur = 0 then
      cur = s ∧ res.1.2 = 0 ∧ res.2.2 = pos + 1 ∧
      (∀ j (hj : j < (cur :: acc).length),
        st'.mem (pgPathVertsBase c + (pos0 + j)) =
          ((cur :: acc).reverse[j]'(by rw [List.length_reverse]; exact hj)).1) ∧
      (∀ a,
        (a < pgUsedBase c ∨ (pgVisBase c ≤ a ∧ a < pgPathVertsBase c + pos0) ∨
          pgPathVertsBase c + (2 * (arcSet G).card + 1) ≤ a) →
        st'.mem a = mem0 a) ∧
      ∃ hcsr' : CSRValid G s t st'.mem,
        hcsr'.flowSet c.satBase = F ∧
        hcsr'.flowSet (pgUsedBase c) = U0 ∪ ((cur :: acc).zip (cur :: acc).tail).toFinset ∧
        Disjoint U0 ((cur :: acc).zip (cur :: acc).tail).toFinset ∧
        (∀ v : Fin n, st'.mem (pgOnPathBase c + v.1) ≠ 0 ↔
          (mem0 (pgOnPathBase c + v.1) ≠ 0 ∨ v ∈ cur :: acc)) ∧
        (∀ x : Fin n,
          unitNetOut (F \ hcsr'.flowSet (pgUsedBase c)) x =
            unitNetOut (F \ U0) x - (if x = s then 1 else 0) + (if x = t then 1 else 0))
    else
      ∃ kp < kcur, ∃ p : Fin n,
        res.1.1 = step + 1 ∧ res.1.2 = 1 ∧ res.2.1 = p.1 ∧ res.2.2 = pos + 1 ∧
        PGPeelTraceInv G s t c F U0 round qT kt pos0 mem0 core
          (step + 1) (pos + 1) p kp (cur :: acc) st'.mem := by
  dsimp only
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  set m := (arcSet G).card
  have hc_cond : cur.1 < c.n ∧ pos < 2 * c.m + 1 := ⟨hn ▸ cur.2, hm ▸ hpos_lt⟩
  set mem1 := Function.update (Function.update st.mem (pgPathVertsBase c + pos) cur.1)
    (pgOnPathBase c + cur.1) 1
  have hmem1_written : ∀ j (hj : j < (cur :: acc).length),
      mem1 (pgPathVertsBase c + (pos0 + j)) =
        ((cur :: acc).reverse[j]'(by rw [List.length_reverse]; exact hj)).1 := by
    intro j hj
    dsimp only [mem1]; simp only [pgCtx_addrs]
    rw [Function.update_of_ne (by have := cur.2; omega)]
    by_cases hja : j < acc.length
    · have hne : pos0 + j ≠ pos := by have := inv.hpos_eq; have := inv.hlen; omega
      rw [Function.update_of_ne (by omega)]
      have hrev : (cur :: acc).reverse = acc.reverse ++ [cur] := List.reverse_cons
      have hidx : ((cur :: acc).reverse[j]'(by rw [List.length_reverse]; exact hj)) =
          (acc.reverse[j]'(by rw [List.length_reverse]; exact hja)) := by
        simp only [hrev, List.getElem_append_left (by rw [List.length_reverse]; exact hja)]
      rw [hidx]; exact inv.hverts_written j hja
    · have hjeq : j = acc.length := by simp at hj; omega
      subst hjeq
      have hpeq : pos0 + acc.length = pos := by have := inv.hpos_eq; have := inv.hlen; omega
      rw [hpeq, Function.update_self]
      have hrev : (cur :: acc).reverse = acc.reverse ++ [cur] := List.reverse_cons
      simp only [hrev]
      rw [List.getElem_append_right (by simp)]
      simp
  have hmem1_out : ∀ a,
      (a < pgUsedBase c ∨ (pgVisBase c ≤ a ∧ a < pgPathVertsBase c + pos0) ∨
        pgPathVertsBase c + (2 * m + 1) ≤ a) →
      mem1 a = mem0 a := fun a ha => by
    dsimp only [mem1]; simp only [pgCtx_addrs] at ha ⊢
    have hcur := cur.2; have hpos0_le : pos0 ≤ pos := by have := inv.hpos_eq; omega
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact inv.houtside a (by simp only [pgCtx_addrs]; exact ha)
  have hmem1_onPath : ∀ v : Fin n,
      mem1 (pgOnPathBase c + v.1) ≠ 0 ↔ (mem0 (pgOnPathBase c + v.1) ≠ 0 ∨ v ∈ cur :: acc) := by
    intro v
    dsimp only [mem1]; simp only [pgCtx_addrs]
    by_cases hv : v = cur
    · subst hv; rw [Function.update_self]; simp
    · rw [Function.update_of_ne (by intro h; exact hv (Fin.ext (by omega))),
        Function.update_of_ne (by have := v.2; omega)]
      have h0 := inv.honPath v
      simp only [pgCtx_addrs] at h0
      rw [h0]; simp [hv]
  have hmem1_used : ∀ e < m, mem1 (pgUsedBase c + e) = st.mem (pgUsedBase c + e) := fun e he => by
    dsimp only [mem1]; simp only [pgCtx_addrs]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hcsr1 : CSRValid G s t mem1 :=
    inv.hcsr.of_mem_eq fun a _ ha2 => by
      dsimp only [mem1]; simp only [pgCtx_addrs]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have harc1 : ∀ idx : Fin m, hcsr1.arcAt idx = core.hcsr.arcAt idx := fun idx => by
    refine (Prod.ext (Fin.ext ?_) (Fin.ext ?_)).trans (inv.harc_eq idx)
    · rw [CSRValid.arcAt_fst_val, CSRValid.arcAt_fst_val]
      dsimp only [mem1]; simp only [pgCtx_addrs, csrArc_addrs]
      rw [Function.update_of_ne (by have := idx.2; omega),
        Function.update_of_ne (by have := idx.2; omega)]
    · rw [CSRValid.arcAt_snd_val, CSRValid.arcAt_snd_val]
      dsimp only [mem1]; simp only [pgCtx_addrs, csrArc_addrs]
      rw [Function.update_of_ne (by have := idx.2; omega),
        Function.update_of_ne (by have := idx.2; omega)]
  have hflow1 : hcsr1.flowSet c.satBase = F :=
    (inv.hcsr.flowSet_congr hcsr1 c.satBase
      (fun idx => (harc1 idx).trans (inv.harc_eq idx).symm)
      fun idx hidx => by
        dsimp only [mem1]; simp only [pgCtx_addrs]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]).trans inv.hflow
  have hused1 : hcsr1.flowSet (pgUsedBase c) = inv.hcsr.flowSet (pgUsedBase c) :=
    inv.hcsr.flowSet_congr hcsr1 (pgUsedBase c)
      (fun idx => (harc1 idx).trans (inv.harc_eq idx).symm) hmem1_used
  obtain ⟨htr_stop, htr_adv⟩ :=
    pgPeelTraceStep_eval (c := c) (step := step) (act := 1) (cur := cur.1) (pos := pos) (st := st)
      hc_cond
  by_cases hk0 : kcur = 0
  · rw [dite_eq_left hk0]
    have hcur_s : cur = s := by
      apply Fin.ext; rw [← inv.hcur_eq, hk0, core.hq0]
    have hcur_cs : cur.1 = c.s := by rw [hcm.hs, hcur_s]
    obtain ⟨hres_s, hst_s⟩ := htr_stop hcur_cs
    rw [hres_s, hst_s]
    dsimp only
    refine ⟨hcur_s, rfl, rfl, hmem1_written, hmem1_out, hcsr1, hflow1,
      hused1.trans inv.hused_eq, inv.hdisj_U0, hmem1_onPath, fun x => ?_⟩
    rw [hused1, inv.hnet x, hcur_s]
  · rw [dite_eq_right hk0]
    have hcur_ne_s : cur.1 ≠ c.s := by
      rw [hcm.hs, ← core.hq0, ← inv.hcur_eq]
      intro heq
      exact hk0 (core.hq_inj kcur 0 inv.hkcur_lt core.hqT_pos heq)
    have hkcur_pos : 1 ≤ kcur := by omega
    obtain ⟨kp, hkp_lt, hpV, he_lt, harc_pcur, hF_pcur, hnotU0_pcur⟩ :=
      core.hpar kcur inv.hkcur_lt hkcur_pos
    dsimp only at hpV he_lt harc_pcur hF_pcur hnotU0_pcur
    set p : Fin n := ⟨mem0 (pgQBase c + kp), core.hq_lt kp (lt_trans hkp_lt inv.hkcur_lt)⟩
    have hcur_fin : (⟨mem0 (pgQBase c + kcur), core.hq_lt kcur inv.hkcur_lt⟩ : Fin n) = cur :=
      Fin.ext inv.hcur_eq
    rw [hcur_fin] at harc_pcur hF_pcur hnotU0_pcur
    set e : ℕ := mem0 (pgParEBase c + cur.1)
    have he_lt' : e < m := by dsimp only [e]; rw [← inv.hcur_eq]; exact he_lt
    have hparV_eq : mem1 (pgParVBase c + cur.1) = p.1 := by
      have h1 := hmem1_out (pgParVBase c + cur.1)
        (Or.inr (Or.inl ⟨by simp only [pgCtx_addrs]; omega,
          by simp only [pgCtx_addrs]; have := cur.2; omega⟩))
      rw [h1, ← inv.hcur_eq]; exact hpV
    have hparE_eq : mem1 (pgParEBase c + cur.1) = e :=
      hmem1_out (pgParEBase c + cur.1)
        (Or.inr (Or.inl ⟨by simp only [pgCtx_addrs]; omega,
          by simp only [pgCtx_addrs]; have := cur.2; omega⟩))
    have hstep_lt : step + 1 < c.n := by
      have := inv.hstep_le; have := core.hqT_le; omega
    dsimp only [mem1] at hparV_eq hparE_eq
    obtain ⟨hres_s, hst_s⟩ := htr_adv hcur_ne_s (by rw [hparE_eq, hm]; exact he_lt') hstep_lt
    rw [hparV_eq] at hres_s
    rw [hparE_eq] at hst_s
    rw [hres_s, hst_s]
    dsimp only
    set mem2 := Function.update mem1 (pgUsedBase c + e) 1
    have hcsr2_flow := hcsr1.flowSet_update_sat (satBase := pgUsedBase c) (val := 1)
      (by simp only [pgCtx_addrs]; omega) ⟨e, he_lt'⟩
    dsimp only at hcsr2_flow
    rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0)] at hcsr2_flow
    set hcsr2 : CSRValid G s t mem2 :=
      hcsr1.of_mem_eq fun a _ ha2 =>
        Function.update_of_ne (by simp only [pgCtx_addrs]; omega) _ _
    have harc2 : ∀ idx : Fin m, hcsr2.arcAt idx = core.hcsr.arcAt idx := fun idx => by
      refine (Prod.ext (Fin.ext ?_) (Fin.ext ?_)).trans (harc1 idx)
      · exact Function.update_of_ne (by simp only [pgCtx_addrs, csrArc_addrs]; omega) _ _
      · exact Function.update_of_ne (by simp only [pgCtx_addrs, csrArc_addrs]; omega) _ _
    have hflow2 : hcsr2.flowSet c.satBase = F :=
      (hcsr1.flowSet_congr hcsr2 c.satBase
        (fun idx => (harc2 idx).trans (harc1 idx).symm)
        fun idx hidx => Function.update_of_ne (by simp only [pgCtx_addrs]; omega) _ _).trans hflow1
    have harc_e_eq : hcsr1.arcAt ⟨e, he_lt'⟩ = (p, cur) := by
      rw [harc1]
      have : (⟨e, he_lt'⟩ : Fin m) = ⟨mem0 (pgParEBase c + mem0 (pgQBase c + kcur)), he_lt⟩ :=
        Fin.ext (by dsimp only [e]; rw [inv.hcur_eq])
      rw [this]; exact harc_pcur
    have hused2 : hcsr2.flowSet (pgUsedBase c) =
        insert (p, cur) (inv.hcsr.flowSet (pgUsedBase c)) := by
      rw [← hused1, ← harc_e_eq]; exact hcsr2_flow
    have hp_not_mem : p ∉ cur :: acc := by
      intro hmem
      rcases List.mem_cons.mp hmem with hpeq | hacc
      · exact Nat.ne_of_lt hkp_lt (core.hq_inj kp kcur (lt_trans hkp_lt inv.hkcur_lt)
          inv.hkcur_lt ((congrArg Fin.val hpeq).trans inv.hcur_eq.symm))
      · obtain ⟨kw, hkw_gt, hkw_lt, hqkw⟩ := inv.hacc_idx p hacc
        exact Nat.ne_of_lt (by omega : kp < kw)
          (core.hq_inj kp kw (lt_trans hkp_lt inv.hkcur_lt) hkw_lt hqkw.symm)
    have hpcur_not_zip : (p, cur) ∉ ((cur :: acc).zip (cur :: acc).tail).toFinset := by
      intro hmem
      rw [List.mem_toFinset] at hmem
      have hp_in : p ∈ cur :: acc := (List.of_mem_zip hmem).1
      exact hp_not_mem hp_in
    have hpcur_not_U : (p, cur) ∉ inv.hcsr.flowSet (pgUsedBase c) := by
      rw [inv.hused_eq, Finset.mem_union]; rintro (h | h)
      · exact hnotU0_pcur h
      · exact hpcur_not_zip h
    have hadj_pcur : G.Adj p cur := by
      have hsub := core.hcsr.flowSet_subset_arcSet c.satBase
      rw [core.hflow] at hsub
      exact mem_arcSet.mp (hsub hF_pcur)
    have hzip_cons : ((p :: cur :: acc).zip (p :: cur :: acc).tail).toFinset =
        insert (p, cur) ((cur :: acc).zip (cur :: acc).tail).toFinset := by
      simp [List.tail_cons, List.zip_cons_cons]
    refine ⟨kp, hkp_lt, p, rfl, rfl, rfl, rfl, ?_⟩
    refine { hkcur_lt := lt_trans hkp_lt inv.hkcur_lt
             hstep_le := by have := inv.hstep_le; omega
             hpos_eq := by have := inv.hpos_eq; omega
             hpos0_le := inv.hpos0_le
             hcur_eq := rfl
             hlen := by simp [inv.hlen]
             hacc_idx := fun w hw => by
               rcases List.mem_cons.mp hw with rfl | hacc
               · exact ⟨kcur, hkp_lt, inv.hkcur_lt, inv.hcur_eq⟩
               · obtain ⟨kw, h1, h2, h3⟩ := inv.hacc_idx w hacc
                 exact ⟨kw, by omega, h2, h3⟩
             hpath_nodup := List.nodup_cons.mpr ⟨hp_not_mem, inv.hpath_nodup⟩
             hpath_last := by
               rw [List.getLast?_cons_cons]; exact inv.hpath_last
             hpath_chain := List.IsChain.cons_cons hadj_pcur inv.hpath_chain
             hverts_written := fun j hj => by
               dsimp only [mem2]; simp only [pgCtx_addrs]
               rw [Function.update_of_ne (by omega)]
               exact hmem1_written j hj
             houtside := fun a ha => by
               dsimp only [mem2]; simp only [pgCtx_addrs] at ha ⊢
               rw [Function.update_of_ne (by omega)]
               exact hmem1_out a (by simp only [pgCtx_addrs]; exact ha)
             hcsr := hcsr2
             harc_eq := harc2
             hflow := hflow2
             hused_sub := by
               rw [hused2]; exact Finset.insert_subset_iff.mpr ⟨hF_pcur, inv.hused_sub⟩
             hused_eq := by
               rw [hused2, inv.hused_eq, hzip_cons, Finset.union_insert]
             hdisj_U0 := by
               rw [hzip_cons, Finset.disjoint_insert_right]
               exact ⟨hnotU0_pcur, inv.hdisj_U0⟩
             honPath := fun v => by
               dsimp only [mem2]; simp only [pgCtx_addrs]
               rw [Function.update_of_ne (by omega)]
               have h1 := hmem1_onPath v; simp only [pgCtx_addrs] at h1; exact h1
             hnet := fun x => by
               have hsdiff : F \ hcsr2.flowSet (pgUsedBase c) =
                   (F \ inv.hcsr.flowSet (pgUsedBase c)).erase (p, cur) := by
                 rw [hused2]; ext a; simp only [Finset.mem_sdiff, Finset.mem_insert,
                   Finset.mem_erase]; tauto
               have hmem_rem : (p, cur) ∈ F \ inv.hcsr.flowSet (pgUsedBase c) :=
                 Finset.mem_sdiff.mpr ⟨hF_pcur, hpcur_not_U⟩
               rw [hsdiff, unitNetOut_erase hmem_rem x, inv.hnet x]
               split_ifs <;> omega }

private theorem pgPeelTraceLoop_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : PGCtx} (hcm : PGCtxMatch G s t c)
    {F U0 : Finset (Fin n × Fin n)} {round qT pos0 : ℕ} {st : Memory.State}
    (core : PGPeelBfsCore G s t c F U0 round qT st.mem)
    (hU0_sub : U0 ⊆ F) (hpos0 : pos0 ≤ 2 * U0.card)
    (ht_vis : st.mem (pgVisBase c + t.1) = round) :
    let res := (Memory.spec 0).clientResult st (pgPeelTraceLoop (c, pos0))
    let st' := (Memory.spec 0).clientState st (pgPeelTraceLoop (c, pos0))
    ∃ path : List (Fin n),
      G.IsDipath s t path ∧
      2 ≤ path.length ∧
      res.2.2 = pos0 + path.length ∧
      res.2.2 ≤ 2 * (U0 ∪ (path.zip path.tail).toFinset).card ∧
      memoryCost (pgPeelTraceLoop (c, pos0)) st ≤ 6 * qT ∧
      (∀ j (hj : j < path.length),
        st'.mem (pgPathVertsBase c + (pos0 + j)) = (path.reverse[j]'(by simpa)).1) ∧
      (∀ a,
        (a < pgUsedBase c ∨ (pgVisBase c ≤ a ∧ a < pgPathVertsBase c + pos0) ∨
          pgPathVertsBase c + (2 * (arcSet G).card + 1) ≤ a) →
        st'.mem a = st.mem a) ∧
      ∃ hcsr' : CSRValid G s t st'.mem,
        hcsr'.flowSet c.satBase = F ∧
        hcsr'.flowSet (pgUsedBase c) = U0 ∪ (path.zip path.tail).toFinset ∧
        Disjoint U0 (path.zip path.tail).toFinset ∧
        hcsr'.flowSet (pgUsedBase c) ⊆ F ∧
        (∀ v : Fin n, st'.mem (pgOnPathBase c + v.1) ≠ 0 ↔
          (st.mem (pgOnPathBase c + v.1) ≠ 0 ∨ v ∈ path)) ∧
        (∀ x : Fin n,
          unitNetOut (F \ hcsr'.flowSet (pgUsedBase c)) x =
            unitNetOut (F \ U0) x - (if x = s then 1 else 0) + (if x = t then 1 else 0)) := by
  dsimp only
  obtain ⟨kt, hkt_lt, hqkt⟩ := (core.hq_iff t).mp ht_vis
  have hn_pos : 0 < c.n := hcm.hn ▸ Fin.pos s
  have hqT_m : qT - 1 ≤ (arcSet G).card :=
    qT_sub_one_le_m core.hcsr core.hq_lt core.hq_inj core.hq_deg
  have hgen : ∀ (fuel : ℕ) (step pos kcur : ℕ) (cur : Fin n) (acc : List (Fin n))
      (s_in : Memory.State),
      kcur < fuel →
      PGPeelTraceInv G s t c F U0 round qT kt pos0 st.mem core step pos cur kcur acc s_in.mem →
      let prog := boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c fuel
        ((step, 1), (cur.1, pos))
      let res := (Memory.spec 0).clientResult s_in prog
      let s_out := (Memory.spec 0).clientState s_in prog
      ∃ path : List (Fin n),
        G.IsDipath s t path ∧
        res.2.2 = pos0 + path.length ∧
        memoryCost prog s_in ≤ 6 * (kcur + 1) ∧
        (∀ j (hj : j < path.length),
          s_out.mem (pgPathVertsBase c + (pos0 + j)) = (path.reverse[j]'(by simpa)).1) ∧
        (∀ a,
          (a < pgUsedBase c ∨ (pgVisBase c ≤ a ∧ a < pgPathVertsBase c + pos0) ∨
            pgPathVertsBase c + (2 * (arcSet G).card + 1) ≤ a) →
          s_out.mem a = st.mem a) ∧
        ∃ hcsr' : CSRValid G s t s_out.mem,
          hcsr'.flowSet c.satBase = F ∧
          hcsr'.flowSet (pgUsedBase c) = U0 ∪ (path.zip path.tail).toFinset ∧
          Disjoint U0 (path.zip path.tail).toFinset ∧
          hcsr'.flowSet (pgUsedBase c) ⊆ F ∧
          (∀ v : Fin n, s_out.mem (pgOnPathBase c + v.1) ≠ 0 ↔
            (st.mem (pgOnPathBase c + v.1) ≠ 0 ∨ v ∈ path)) ∧
          (∀ x : Fin n,
            unitNetOut (F \ hcsr'.flowSet (pgUsedBase c)) x =
              unitNetOut (F \ U0) x - (if x = s then 1 else 0) + (if x = t then 1 else 0)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ h; omega
    | succ fuel ih =>
      intro step pos kcur cur acc s_in hk_lt hinv
      dsimp only
      set a1 := (Memory.spec 0).clientResult s_in (pgPeelTraceStep (c, ((step, 1), (cur.1, pos))))
      set s1 := (Memory.spec 0).clientState s_in (pgPeelTraceStep (c, ((step, 1), (cur.1, pos))))
      have hres_step : (Memory.spec 0).clientResult s_in
          (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c (fuel + 1)
            ((step, 1), (cur.1, pos))) =
          (Memory.spec 0).clientResult s1
            (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c fuel a1) := by
        conv_lhs => unfold boundedWhile; rw [ite_eq_left (by omega : (1 : ℕ) ≠
          0), clientResult_bind]
      have hst_step : (Memory.spec 0).clientState s_in
          (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c (fuel + 1)
            ((step, 1), (cur.1, pos))) =
          (Memory.spec 0).clientState s1
            (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c fuel a1) := by
        conv_lhs => unfold boundedWhile; rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0), clientState_bind]
      have hmc_step : memoryCost
          (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c (fuel + 1)
            ((step, 1), (cur.1, pos))) s_in =
          memoryCost (pgPeelTraceStep (c, ((step, 1), (cur.1, pos)))) s_in +
          memoryCost (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c fuel a1) s1 := by
        conv_lhs => unfold boundedWhile; rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0), memoryCost_bind']
      have hpos_lt : pos < 2 * (arcSet G).card + 1 := by
        have hcard_zip := card_zip_tail_toFinset_of_nodup hinv.hpath_nodup
        have hlen_cur : (cur :: acc).length - 1 = step := by simp [hinv.hlen]
        rw [hlen_cur] at hcard_zip
        have hcard_U : (hinv.hcsr.flowSet (pgUsedBase c)).card = U0.card + step := by
          rw [hinv.hused_eq, Finset.card_union_of_disjoint hinv.hdisj_U0, hcard_zip]
        have hU_m : (hinv.hcsr.flowSet (pgUsedBase c)).card ≤ (arcSet G).card :=
          Finset.card_le_card (hinv.hcsr.flowSet_subset_arcSet (pgUsedBase c))
        have := hinv.hpos_eq; have := hinv.hpos0_le; omega
      have hstep := pgPeelTraceStep_preserves hcm hkt_lt hpos_lt hinv
      have hmc1 := memoryCost_pgPeelTraceStep_le (c, ((step, 1), (cur.1, pos))) s_in
      by_cases hk0 : kcur = 0
      · rw [dite_eq_left hk0] at hstep
        obtain ⟨hcur_s, hact0, hpos1, hvw, hout, hcsr1, hflow1, hused1, hdisj1, hon1, hnet1⟩ :=
          hstep
        have hexit : ∀ f,
            (Memory.spec 0).clientResult s1
              (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c f a1) = a1 ∧
            (Memory.spec 0).clientState s1
              (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c f a1) = s1 ∧
            memoryCost (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c f a1) s1 = 0 := by
          intro f; cases f with
          | zero =>
            unfold boundedWhile; rw [clientResult_pure, clientState_pure, memoryCost_pure]
            exact ⟨rfl, rfl, rfl⟩
          | succ f =>
            unfold boundedWhile
            rw [ite_eq_right (not_not.mpr hact0), clientResult_pure, clientState_pure,
              memoryCost_pure]
            exact ⟨rfl, rfl, rfl⟩
        obtain ⟨hr_ex, hs_ex, hm_ex⟩ := hexit fuel
        rw [hres_step, hst_step, hmc_step, hr_ex, hs_ex, hm_ex]
        refine ⟨cur :: acc,
          ⟨hinv.hpath_nodup, by simp [hcur_s], hinv.hpath_last, hinv.hpath_chain⟩,
          by rw [hpos1, hinv.hpos_eq, ← hinv.hlen]; simp; omega, by omega, hvw, hout,
          hcsr1, hflow1, hused1, hdisj1, ?_, hon1, hnet1⟩
        rw [hused1]; exact hinv.hused_eq ▸ hinv.hused_sub
      · rw [dite_eq_right hk0] at hstep
        obtain ⟨kp, hkp_lt, p, hstep1, hact1, hp1, hpos1, hinv1⟩ := hstep
        have ha1 : a1 = ((step + 1, 1), (p.1, pos + 1)) :=
          Prod.ext (Prod.ext hstep1 hact1) (Prod.ext hp1 hpos1)
        obtain ⟨path, hdip, hpos_f, hmc_f, hvw, hout, hcsr_f, hrest⟩ :=
          ih (step + 1) (pos + 1) kp p (cur :: acc) s1 (by omega) hinv1
        rw [hres_step, hst_step, hmc_step, ha1]
        exact ⟨path, hdip, hpos_f, by omega, hvw, hout, hcsr_f, hrest⟩
  have hinit : PGPeelTraceInv G s t c F U0 round qT kt pos0 st.mem core 0 pos0 t kt [] st.mem :=
    { hkcur_lt := hkt_lt
      hstep_le := by omega
      hpos_eq := by omega
      hpos0_le := hpos0
      hcur_eq := hqkt
      hlen := rfl
      hacc_idx := fun _ h => absurd h (by simp)
      hpath_nodup := List.nodup_singleton t
      hpath_last := by simp
      hpath_chain := List.isChain_singleton t
      hverts_written := fun _ hj => by simp at hj
      houtside := fun _ _ => rfl
      hcsr := core.hcsr
      harc_eq := fun _ => rfl
      hflow := core.hflow
      hused_sub := by rw [core.hused]; exact hU0_sub
      hused_eq := by simp [core.hused]
      hdisj_U0 := by simp
      honPath := fun _ => by simp
      hnet := fun _ => by rw [core.hused]; omega }
  have hkt_lt_cn : kt < c.n := by have := core.hqT_le; rw [hcm.hn]; omega
  obtain ⟨path, hdip, hpos_f, hmc_f, hvw, hout, hcsr_f, hflow_f, hused_f, hdisj_f, hsub_f,
    hon_f, hnet_f⟩ := hgen c.n 0 pos0 kt t [] st hkt_lt_cn hinit
  have hlen2 : 2 ≤ path.length := by
    cases path with
    | nil => exact absurd hdip.2.1 (by simp)
    | cons a l =>
      cases l with
      | nil =>
        have ha1 : a = s := by simpa using hdip.2.1
        have ha2 : a = t := by simpa using hdip.2.2.1
        exact absurd (ha1.symm.trans ha2) hst
      | cons b rest => simp
  have hcard_zip := card_zip_tail_toFinset_of_nodup hdip.1
  have hpos_bound2 : pos0 + path.length ≤ 2 * (U0 ∪ (path.zip path.tail).toFinset).card := by
    rw [Finset.card_union_of_disjoint hdisj_f, hcard_zip]; omega
  rw [pgPeelTraceLoop_of_pos hn_pos, hcm.ht]
  refine ⟨path, hdip, hlen2, hpos_f, hpos_f ▸ hpos_bound2, by omega, hvw, hout,
    hcsr_f, hflow_f, hused_f, hdisj_f, hsub_f, hon_f, hnet_f⟩

/-! ### Part 4: Phase A Outer Peeling Loop (`pgPhaseA_spec`) -/

private theorem card_arcDisjoint_paths_le_minCutSize {n : ℕ} {G : Digraph (Fin n)}
    [DecidableRel G.Adj] {s t : Fin n} (hst : s ≠ t) {k : ℕ}
    (P : Fin k → List (Fin n)) (hP : ∀ i, G.IsDipath s t (P i))
    (hdisj : Digraph.ArcDisjoint P) : k ≤ minCutSize G s t := by
  obtain ⟨X, hX⟩ := exists_isMinSTCut G hst
  have hhit : ∀ i : Fin k, ∃ e ∈ (P i).zip (P i).tail, e ∈ X := by
    intro i
    have haux : ∀ (l : List (Fin n)), ∀ a : Fin n,
        a ∈ reachSet G X s → (a :: l).getLast? = some t → (a :: l).IsChain G.Adj →
        ∃ e ∈ (a :: l).zip (a :: l).tail, e ∈ X := by
      intro l
      induction l with
      | nil =>
        intro a ha hlast _
        have hat : a = t := by simpa using hlast
        exact absurd (hat ▸ ha) (not_mem_reachSet_of_isSTCut hX.isSTCut)
      | cons b rest ih =>
        intro a ha hlast hch
        rw [List.isChain_cons_cons] at hch
        by_cases hab : (a, b) ∈ X
        · exact ⟨(a, b), by simp, hab⟩
        · have hb : b ∈ reachSet G X s :=
            mem_reachSet.mpr ((mem_reachSet.mp ha).tail ⟨hch.1, hab⟩)
          have hlast' : (b :: rest).getLast? = some t := by
            rwa [List.getLast?_cons_cons] at hlast
          obtain ⟨e, he, heX⟩ := ih b hb hlast' hch.2
          exact ⟨e, List.mem_cons_of_mem _ he, heX⟩
    cases hp_eq : P i with
    | nil => exact absurd ((hP i).2.1) (by simp [hp_eq])
    | cons a l =>
      have has : a = s := by simpa [hp_eq] using (hP i).2.1
      have hlast : (a :: l).getLast? = some t := hp_eq ▸ (hP i).2.2.1
      have hch : (a :: l).IsChain G.Adj := hp_eq ▸ (hP i).2.2.2
      exact haux l a (has ▸ self_mem_reachSet G X s) hlast hch
  choose f hf_mem hf_X using hhit
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hdisj hne (f i) (hf_mem i) (hij ▸ hf_mem j)
  have hsub : Finset.univ.image f ⊆ X := by
    intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hf_X i
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hX.card_eq_minCutSize] at hle
  exact hle

/-- Outer Phase A invariant after peeling `k` arc-disjoint simple `s`–`t` dipaths (with all
`vis[v] ≤ visMax`). -/
structure PGPeelOuterInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (F : Finset (Fin n × Fin n)) (k pos visMax : ℕ)
    (mem : ℕ → ℕ) : Prop where
  hk_le : k ≤ minCutSize G s t
  hcsr : CSRValid G s t mem
  hflow : hcsr.flowSet c.satBase = F
  hvis_le : ∀ v : Fin n, mem (pgVisBase c + v.1) ≤ visMax
  hoff0 : mem (pgPathOffBase c + 0) = 0
  hoff_end : mem (pgPathOffBase c + k) = pos
  hoff_mono : ∀ i < k, mem (pgPathOffBase c + i) + 2 ≤ mem (pgPathOffBase c + (i + 1))
  hpos_le : pos ≤ 2 * (hcsr.flowSet (pgUsedBase c)).card
  hverts_lt : ∀ p < pos, mem (pgPathVertsBase c + p) < n
  hused_sub : hcsr.flowSet (pgUsedBase c) ⊆ F
  hpaths : ∀ i : Fin k, G.IsDipath s t
    (pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) mem i.1)
  hdisj : Digraph.ArcDisjoint
    (fun i : Fin k => pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) mem i.1)
  hused_eq : hcsr.flowSet (pgUsedBase c) =
    pathArcSet (fun i : Fin k => pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) mem i.1)
  honPath : ∀ v : Fin n, mem (pgOnPathBase c + v.1) ≠ 0 ↔
    v ∈ pathVertSet (fun i : Fin k => pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) mem i.1)
  hrem_flow : IsUnitFlow G s t (F \ hcsr.flowSet (pgUsedBase c))
  hrem_val : unitFlowVal (F \ hcsr.flowSet (pgUsedBase c)) s =
    (minCutSize G s t : ℤ) - (k : ℤ)

private theorem pgPeelOuterStep_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : PGCtx} (hcm : PGCtxMatch G s t c)
    {F : Finset (Fin n × Fin n)} {k pos : ℕ} {st : Memory.State}
    (inv : PGPeelOuterInv G s t c F k pos k st.mem) :
    let d := (c, ((k + 1, 1), pos))
    let res := (Memory.spec 0).clientResult st (pgPeelOuterStep d)
    let st' := (Memory.spec 0).clientState st (pgPeelOuterStep d)
    memoryCost (pgPeelOuterStep d) st ≤ 18 * (arcSet G).card + 14 ∧
    (∀ a, (a < pgUsedBase c ∨ pgPathVertsBase c + (2 * (arcSet G).card + 1) ≤ a) →
      st'.mem a = st.mem a) ∧
    if res.1.2 ≠ 0 then
      k < minCutSize G s t ∧ res.1.1 = k + 2 ∧ res.1.2 = 1 ∧
      PGPeelOuterInv G s t c F (k + 1) res.2 (k + 1) st'.mem
    else
      k = minCutSize G s t ∧ res.1.1 = k + 1 ∧ res.1.2 = 0 ∧ res.2 = pos ∧
      PGPeelOuterInv G s t c F k pos (k + 1) st'.mem := by
  dsimp only
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  set m := (arcSet G).card
  set U := inv.hcsr.flowSet (pgUsedBase c)
  have hst_lt : c.s < c.n ∧ c.t < c.n :=
    ⟨by rw [hcm.hs, hn]; exact s.2, by rw [hcm.ht, hn]; exact t.2⟩
  set st0 : Memory.State :=
    ⟨Function.update (Function.update st.mem (pgVisBase c + s.1) (k + 1)) (pgQBase c) s.1,
      st.frontier⟩
  set bfsProg := boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, k + 1) c.n (0, 1)
  set resBfs := (Memory.spec 0).clientResult st0 bfsProg
  set st1 := (Memory.spec 0).clientState st0 bfsProg
  obtain ⟨core1, hqT_m, hmc_bfs, hpres1, hclosed1⟩ :=
    pgPeelBfsLoop_spec hcm (by omega : 1 ≤ k + 1) inv.hcsr inv.hflow rfl
      (fun v => Nat.lt_succ_of_le (inv.hvis_le v))
  have hst1_pres_out : ∀ a,
      (a < pgUsedBase c ∨ pgPathVertsBase c + (2 * m + 1) ≤ a) → st1.mem a = st.mem a := by
    intro a ha; refine hpres1 a ?_
    rcases ha with h1 | h2
    · exact Or.inl (by simp only [pgCtx_addrs] at h1 ⊢; omega)
    · exact Or.inr (by simp only [pgCtx_addrs] at h2 ⊢; omega)
  have hlam_le_m : minCutSize G s t ≤ m := pgMinCutSize_le_card_arcSet G hst
  obtain ⟨hmc_outer, houter_hit, houter_miss⟩ :=
    pgPeelOuterStep_eval (c := c) (r := k + 1) (act := 1) (pos := pos) (st := st) hst_lt
  rw [hcm.hs, hcm.ht] at hmc_outer houter_hit houter_miss
  change memoryCost (pgPeelOuterStep (c, ((k + 1, 1), pos))) st =
    4 + memoryCost bfsProg st0 +
      (if st1.mem (pgVisBase c + t.1) = k + 1 then
        memoryCost (pgPeelTraceLoop (c, pos)) st1 + (if k + 1 ≤ c.m then 1 else 0)
      else 0) at hmc_outer
  set mc := memoryCost (pgPeelOuterStep (c, ((k + 1, 1), pos))) st
  by_cases hvt : st1.mem (pgVisBase c + t.1) = k + 1
  · obtain ⟨path, hdip, hlen2, hpos', hpos'_le, hmc_tr, hvw, hout_tr,
      hcsr2, hflow2, hused2, hdisj_U, hsub2, hon2, hnet2⟩ :=
      pgPeelTraceLoop_spec hst hcm core1 inv.hused_sub inv.hpos_le hvt
    set tr := (Memory.spec 0).clientResult st1 (pgPeelTraceLoop (c, pos))
    set st2 := (Memory.spec 0).clientState st1 (pgPeelTraceLoop (c, pos))
    have hPext_dip : ∀ i : Fin (k + 1), G.IsDipath s t
        (if hi : i.1 < k then
          pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st.mem i.1
        else path) := fun i => by
      by_cases hi : i.1 < k
      · rw [dite_eq_left hi]; exact inv.hpaths ⟨i.1, hi⟩
      · rw [dite_eq_right hi]; exact hdip
    have hPext_disj : Digraph.ArcDisjoint (fun i : Fin (k + 1) =>
        if hi : i.1 < k then
          pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st.mem i.1
        else path) := by
      intro i j hij e hei hej
      dsimp only at hei hej
      by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
      · rw [dite_eq_left hi] at hei; rw [dite_eq_left hj] at hej
        have hne : (⟨i.1, hi⟩ : Fin k) ≠ ⟨j.1, hj⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
        exact inv.hdisj hne e hei hej
      · rw [dite_eq_left hi] at hei; rw [dite_eq_right hj] at hej
        have heU : e ∈ U := by
          dsimp only [U]; rw [inv.hused_eq, mem_pathArcSet]; exact ⟨⟨i.1, hi⟩, hei⟩
        exact Finset.disjoint_left.mp hdisj_U heU (List.mem_toFinset.mpr hej)
      · rw [dite_eq_right hi] at hei; rw [dite_eq_left hj] at hej
        have heU : e ∈ U := by
          dsimp only [U]; rw [inv.hused_eq, mem_pathArcSet]; exact ⟨⟨j.1, hj⟩, hej⟩
        exact Finset.disjoint_left.mp hdisj_U heU (List.mem_toFinset.mpr hei)
      · exact hij (Fin.ext (by omega))
    have hk1_le_lam : k + 1 ≤ minCutSize G s t :=
      card_arcDisjoint_paths_le_minCutSize hst _ hPext_dip hPext_disj
    have hkm : k + 1 ≤ c.m := by rw [hm]; omega
    obtain ⟨hres_o, hst_o⟩ := houter_hit hvt hkm
    rw [hres_o, hst_o]
    dsimp only
    rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0)]
    set mem3 := Function.update st2.mem (pgPathOffBase c + (k + 1)) tr.2.2
    have hmem3_out : ∀ a, (a < pgUsedBase c ∨ pgPathVertsBase c + (2 * m + 1) ≤ a) →
        mem3 a = st.mem a := fun a ha => by
      have ha0 := ha
      dsimp only [mem3]; simp only [pgCtx_addrs] at ha ⊢
      rw [Function.update_of_ne (by omega)]
      exact (hout_tr a (ha0.imp id Or.inr)).trans (hst1_pres_out a ha0)
    have hcsr3 : CSRValid G s t mem3 :=
      hcsr2.of_mem_eq fun a _ ha2 =>
        Function.update_of_ne (by simp only [pgCtx_addrs]; omega) _ _
    have harc3 : ∀ idx : Fin m, hcsr3.arcAt idx = hcsr2.arcAt idx := fun idx => by
      apply Prod.ext <;> apply Fin.ext
      · exact Function.update_of_ne (by simp only [pgCtx_addrs, csrArc_addrs]; omega) _ _
      · exact Function.update_of_ne (by simp only [pgCtx_addrs, csrArc_addrs]; omega) _ _
    have hflow3 : hcsr3.flowSet c.satBase = F :=
      (hcsr2.flowSet_congr hcsr3 c.satBase harc3
        fun idx hidx => Function.update_of_ne (by simp only [pgCtx_addrs]; omega) _ _).trans hflow2
    have hused3 : hcsr3.flowSet (pgUsedBase c) = U ∪ (path.zip path.tail).toFinset :=
      (hcsr2.flowSet_congr hcsr3 (pgUsedBase c) harc3
        fun idx hidx => Function.update_of_ne (by simp only [pgCtx_addrs]; omega) _ _).trans
        hused2
    have hoff_old : ∀ i ≤ k, mem3 (pgPathOffBase c + i) = st.mem (pgPathOffBase c + i) := by
      intro i hi
      dsimp only [mem3]
      rw [Function.update_of_ne (by omega)]
      have h1 := hout_tr (pgPathOffBase c + i) (Or.inr (Or.inl ⟨
        by simp only [pgCtx_addrs]; omega,
        by simp only [pgCtx_addrs]; omega⟩))
      have h2 := hpres1 (pgPathOffBase c + i) (Or.inr (by simp only [pgCtx_addrs]; omega))
      exact h1.trans h2
    have hoff_new : mem3 (pgPathOffBase c + (k + 1)) = tr.2.2 := Function.update_self _ _ _
    have hverts_old : ∀ p < pos, mem3 (pgPathVertsBase c + p) = st.mem (pgPathVertsBase c + p) := by
      intro p hp
      dsimp only [mem3]
      rw [Function.update_of_ne (by simp only [pgCtx_addrs]; omega)]
      have h1 := hout_tr (pgPathVertsBase c + p) (Or.inr (Or.inl ⟨
        by simp only [pgCtx_addrs]; omega, by omega⟩))
      have h2 := hpres1 (pgPathVertsBase c + p) (Or.inr (by simp only [pgCtx_addrs]; omega))
      exact h1.trans h2
    have hverts_new : ∀ j (hj : j < path.length),
        mem3 (pgPathVertsBase c + (pos + j)) = (path.reverse[j]'(by simpa)).1 := fun j hj => by
      dsimp only [mem3]
      rw [Function.update_of_ne (by simp only [pgCtx_addrs]; omega)]
      exact hvw j hj
    have hdecode_eq : ∀ i : Fin (k + 1),
        pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) mem3 i.1 =
        if hi : i.1 < k then
          pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st.mem i.1
        else path := by
      intro i
      by_cases hi : i.1 < k
      · rw [dite_eq_left hi]
        have hpos_i : st.mem (pgPathOffBase c + (i.1 + 1)) ≤ pos := by
          rw [← inv.hoff_end]
          have hstep_le : ∀ a b, a ≤ b → b ≤ k →
              st.mem (pgPathOffBase c + a) ≤ st.mem (pgPathOffBase c + b) := by
            intro a b hab hbk
            induction hab with
            | refl => exact le_rfl
            | @step d _ ihd =>
              rw [Nat.succ_eq_add_one]
              exact (ihd (by omega)).trans (by have := inv.hoff_mono d (by omega); omega)
          exact hstep_le (i.1 + 1) k (by omega) le_rfl
        refine pgDecodePath_congr s (pgPathOffBase c) (pgPathVertsBase c)
          (hoff_old i.1 (by omega)) (hoff_old (i.1 + 1) (by omega)) ?_
        intro p _ hp
        rw [hoff_old (i.1 + 1) (by omega)] at hp
        exact hverts_old p (by omega)
      · rw [dite_eq_right hi]
        have hi_eq : i.1 = k := by omega
        rw [hi_eq]
        have hlen_dec : (pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) mem3 k).length =
            path.length := by
          rw [pgDecodePath_length, hoff_old k le_rfl, inv.hoff_end, hoff_new, hpos',
            Nat.add_sub_cancel_left]
        apply List.ext_getElem hlen_dec
        intro j h1 h2
        rw [pgDecodePath_getElem s (pgPathOffBase c) (pgPathVertsBase c) mem3 k j h1,
          hoff_new, hpos']
        have hj' : path.length - 1 - j < path.length := by omega
        have hidx : pos + path.length - 1 - j = pos + (path.length - 1 - j) := by omega
        rw [hidx]
        refine (pgVertAt_eq s (hverts_new (path.length - 1 - j) hj')).trans ?_
        rw [List.getElem_reverse]
        congr 1; omega
    have hmc_le : mc ≤ 18 * m + 14 := by
      rw [hmc_outer, ite_eq_left hvt, ite_eq_left hkm]
      have hbfs' : memoryCost bfsProg st0 ≤ 12 * m + 3 := hmc_bfs
      have htr' : memoryCost (pgPeelTraceLoop (c, pos)) st1 ≤ 6 * resBfs.2 := hmc_tr
      have hqT' : resBfs.2 - 1 ≤ m := hqT_m
      omega
    refine ⟨hmc_le, hmem3_out, by omega, rfl, rfl, ?_⟩
    refine { hk_le := hk1_le_lam
             hcsr := hcsr3
             hflow := hflow3
             hvis_le := fun v => by
               dsimp only [mem3]
               rw [Function.update_of_ne (by simp only [pgCtx_addrs]; have := v.2; omega)]
               have h1 := hout_tr (pgVisBase c + v.1) (Or.inr (Or.inl ⟨
                 by omega, by simp only [pgCtx_addrs]; have := v.2; omega⟩))
               rw [h1]; exact core1.hvis_le v
             hoff0 := (hoff_old 0 (Nat.zero_le _)).trans inv.hoff0
             hoff_end := hoff_new
             hoff_mono := fun i hi => by
               by_cases hik : i < k
               · rw [hoff_old i (by omega), hoff_old (i + 1) (by omega)]
                 exact inv.hoff_mono i hik
               · have hieq : i = k := by omega
                 rw [hieq, hoff_old k le_rfl, inv.hoff_end, hoff_new, hpos']; omega
             hpos_le := by rw [hused3]; exact hpos'_le
             hverts_lt := fun p hp => by
               by_cases hpp : p < pos
               · rw [hverts_old p hpp]; exact inv.hverts_lt p hpp
               · have hj : p - pos < path.length := by
                   have hpos'' : tr.2.2 = pos + path.length := hpos'
                   dsimp only [tr] at hpos''; omega
                 have hpeq : pos + (p - pos) = p := by omega
                 rw [← hpeq, hverts_new (p - pos) hj]
                 exact (path.reverse[p - pos]'(by rw [List.length_reverse]; exact hj)).2
             hused_sub := by rw [hused3, ← hused2]; exact hsub2
             hpaths := fun i => by rw [hdecode_eq i]; exact hPext_dip i
             hdisj := fun i j hij e hei hej => by
               dsimp only at hei hej
               rw [hdecode_eq i] at hei; rw [hdecode_eq j] at hej
               exact hPext_disj hij e hei hej
             hused_eq := by
               rw [hused3]
               ext e; simp only [Finset.mem_union, mem_pathArcSet, List.mem_toFinset]
               rw [show U = pathArcSet (fun i : Fin k =>
                 pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st.mem i.1) from inv.hused_eq,
                 mem_pathArcSet]
               constructor
               · rintro (⟨i, hi⟩ | hp)
                 · refine ⟨⟨i.1, by omega⟩, ?_⟩
                   rw [hdecode_eq ⟨i.1, by omega⟩, dite_eq_left i.2]; exact hi
                 · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
                   rw [hdecode_eq ⟨k, Nat.lt_succ_self k⟩,
                     dite_eq_right (Nat.lt_irrefl k)]; exact hp
               · rintro ⟨i, hi⟩
                 rw [hdecode_eq i] at hi
                 by_cases hik : i.1 < k
                 · rw [dite_eq_left hik] at hi; exact Or.inl ⟨⟨i.1, hik⟩, hi⟩
                 · rw [dite_eq_right hik] at hi; exact Or.inr hi
             honPath := fun v => by
               dsimp only [mem3]
               rw [Function.update_of_ne (by simp only [pgCtx_addrs]; have := v.2; omega),
                 hon2 v, hpres1 (pgOnPathBase c + v.1)
                   (Or.inl (by simp only [pgCtx_addrs]; have := v.2; omega)),
                 inv.honPath v, mem_pathVertSet, mem_pathVertSet]
               constructor
               · rintro (⟨i, hi⟩ | hp)
                 · refine ⟨⟨i.1, by omega⟩, ?_⟩
                   rw [hdecode_eq ⟨i.1, by omega⟩, dite_eq_left i.2]; exact hi
                 · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
                   rw [hdecode_eq ⟨k, Nat.lt_succ_self k⟩,
                     dite_eq_right (Nat.lt_irrefl k)]; exact hp
               · rintro ⟨i, hi⟩
                 rw [hdecode_eq i] at hi
                 by_cases hik : i.1 < k
                 · rw [dite_eq_left hik] at hi; exact Or.inl ⟨⟨i.1, hik⟩, hi⟩
                 · rw [dite_eq_right hik] at hi; exact Or.inr hi
             hrem_flow := by
               rw [isUnitFlow_iff]
               refine ⟨Finset.sdiff_subset.trans
                 (by have := inv.hcsr.flowSet_subset_arcSet c.satBase; rwa [inv.hflow] at this),
                 fun v hvs hvt => ?_⟩
               rw [hused3, ← hused2, hnet2 v, ite_eq_right hvs, ite_eq_right hvt,
                 inv.hrem_flow.conserve hvs hvt]; omega
             hrem_val := by
               rw [unitFlowVal_eq_unitNetOut, hused3, ← hused2, hnet2 s, ite_eq_left rfl,
                 ite_eq_right hst, ← unitFlowVal_eq_unitNetOut, inv.hrem_val]
               push_cast; omega }
  · obtain ⟨hres_o, hst_o⟩ := houter_miss hvt
    rw [hres_o, hst_o]
    dsimp only
    rw [ite_eq_right (not_not.mpr rfl)]
    -- Unreachable sink in `F \ U` certifies `unitFlowVal (F \ U) s ≤ 0`, hence `k = minCutSize`.
    set S : Finset (Fin n) := Finset.univ.filter fun v => st1.mem (pgVisBase c + v.1) = k + 1
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (core1.hq_iff s).mpr ⟨0, core1.hqT_pos, core1.hq0⟩⟩
    have htS : t ∉ S := fun h => hvt (Finset.mem_filter.mp h).2
    have hno_out : ((F \ U).filter fun e => e.1 ∈ S ∧ e.2 ∉ S) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨u, v⟩ he
      rw [Finset.mem_filter, Finset.mem_sdiff] at he
      have huS := (Finset.mem_filter.mp he.2.1).2
      exact he.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hclosed1 hvt u v huS he.1.1 he.1.2⟩)
    have hval_le0 : unitFlowVal (F \ U) s ≤ 0 := by
      rw [unitFlowVal_eq_cut_diff inv.hrem_flow hsS htS, hno_out, Finset.card_empty]
      omega
    have hk_eq : k = minCutSize G s t := by
      dsimp only [U] at hval_le0
      have := inv.hrem_val; have := inv.hk_le; omega
    have hmc_le : mc ≤ 18 * m + 14 := by
      rw [hmc_outer, ite_eq_right hvt]
      have hbfs' : memoryCost bfsProg st0 ≤ 12 * m + 3 := hmc_bfs
      omega
    have hpres_off : ∀ i ≤ k, st1.mem (pgPathOffBase c + i) = st.mem (pgPathOffBase c + i) :=
      fun i _ => hpres1 _ (Or.inr (by simp only [pgCtx_addrs]; omega))
    have hpres_verts : ∀ p < pos,
        st1.mem (pgPathVertsBase c + p) = st.mem (pgPathVertsBase c + p) :=
      fun p _ => hpres1 _ (Or.inr (by simp only [pgCtx_addrs]; omega))
    have hdec_eq : ∀ i : Fin k,
        pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st1.mem i.1 =
        pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st.mem i.1 := fun i =>
      pgDecodePath_congr s (pgPathOffBase c) (pgPathVertsBase c)
        (hpres_off i.1 (by omega)) (hpres_off (i.1 + 1) (by omega))
        (fun p _ hp => hpres_verts p (by
          rw [hpres_off (i.1 + 1) (by omega)] at hp
          have hstep_le : ∀ a b, a ≤ b → b ≤ k →
              st.mem (pgPathOffBase c + a) ≤ st.mem (pgPathOffBase c + b) := by
            intro a b hab hbk
            induction hab with
            | refl => exact le_rfl
            | @step d _ ihd =>
              rw [Nat.succ_eq_add_one]
              exact (ihd (by omega)).trans (by have := inv.hoff_mono d (by omega); omega)
          have := hstep_le (i.1 + 1) k (by omega) le_rfl
          rw [inv.hoff_end] at this; omega))
    have hfun_eq : (fun i : Fin k =>
        pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st1.mem i.1) =
        (fun i : Fin k => pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st.mem i.1) :=
      funext hdec_eq
    refine ⟨hmc_le, hst1_pres_out, hk_eq, rfl, rfl, rfl,
      { hk_le := inv.hk_le
        hcsr := core1.hcsr
        hflow := core1.hflow
        hvis_le := core1.hvis_le
        hoff0 := (hpres_off 0 (Nat.zero_le _)).trans inv.hoff0
        hoff_end := (hpres_off k le_rfl).trans inv.hoff_end
        hoff_mono := fun i hi => by
          rw [hpres_off i (by omega), hpres_off (i + 1) (by omega)]; exact inv.hoff_mono i hi
        hpos_le := by rw [core1.hused]; exact inv.hpos_le
        hverts_lt := fun p hp => by rw [hpres_verts p hp]; exact inv.hverts_lt p hp
        hused_sub := by rw [core1.hused]; exact inv.hused_sub
        hpaths := fun i => by rw [hdec_eq i]; exact inv.hpaths i
        hdisj := by rw [hfun_eq]; exact inv.hdisj
        hused_eq := by rw [core1.hused, hfun_eq]; exact inv.hused_eq
        honPath := fun v => by
          rw [hpres1 (pgOnPathBase c + v.1)
            (Or.inl (by simp only [pgCtx_addrs]; have := v.2; omega)),
            hfun_eq]; exact inv.honPath v
        hrem_flow := by rw [core1.hused]; exact inv.hrem_flow
        hrem_val := by rw [core1.hused]; exact inv.hrem_val }⟩

/-- Full Phase A path-peeling specification: starting from zero-initialized scratch memory and any
maximum `0/1` flow `F` in `sat[0..m-1]`, Phase A terminates with `rA.1.1 = minCutSize G s t + 1`
in `≤ 1 + (18 * m + 14) * (minCutSize G s t + 1)` memory ops, leaving `minCutSize G s t` pairwise
arc-disjoint simple `s`–`t` dipaths in `(pathOff, pathVerts)` and exact `usedArc`/`onPath` flags. -/
theorem pgPhaseA_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : PGCtx} (hcm : PGCtxMatch G s t c)
    {st : Memory.State} (hcsr : CSRValid G s t st.mem)
    (hmax : IsMaxUnitFlow G s t (hcsr.flowSet c.satBase))
    (hscr0 : ∀ a, c.scratchBase ≤ a → a < c.scratchBase + pgScratchSize n (arcSet G).card →
      st.mem a = 0) :
    let F := hcsr.flowSet c.satBase
    let s0 : Memory.State := ⟨Function.update st.mem (pgPathOffBase c) 0, st.frontier⟩
    let progA := boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c (c.m + 1) ((1, 1), 0)
    let rA := (Memory.spec 0).clientResult s0 progA
    let s1 := (Memory.spec 0).clientState s0 progA
    rA.1.1 = minCutSize G s t + 1 ∧
    memoryCost progA s0 ≤ (18 * (arcSet G).card + 14) * (minCutSize G s t + 1) ∧
    (∀ a, (a < pgUsedBase c ∨ pgPathVertsBase c + (2 * (arcSet G).card + 1) ≤ a) →
      s1.mem a = st.mem a) ∧
    PGPeelOuterInv G s t c F (minCutSize G s t) rA.2 (minCutSize G s t + 1) s1.mem := by
  dsimp only
  set F := hcsr.flowSet c.satBase
  set lam := minCutSize G s t
  set m := (arcSet G).card
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  set s0 : Memory.State := ⟨Function.update st.mem (pgPathOffBase c) 0, st.frontier⟩
  have hs0_out : ∀ a, (a < pgUsedBase c ∨ pgPathVertsBase c + (2 * m + 1) ≤ a) →
      s0.mem a = st.mem a := fun a ha => by
    dsimp only [s0]; simp only [pgCtx_addrs] at ha ⊢
    exact Function.update_of_ne (by omega) _ _
  have hcsr0 : CSRValid G s t s0.mem :=
    hcsr.of_mem_eq fun a _ ha2 =>
      Function.update_of_ne (by simp only [pgCtx_addrs]; omega) _ _
  have harc0 : ∀ idx : Fin m, hcsr0.arcAt idx = hcsr.arcAt idx := fun idx => by
    apply Prod.ext <;> apply Fin.ext
    · exact Function.update_of_ne (by simp only [pgCtx_addrs, csrArc_addrs]; omega) _ _
    · exact Function.update_of_ne (by simp only [pgCtx_addrs, csrArc_addrs]; omega) _ _
  have hflow0 : hcsr0.flowSet c.satBase = F :=
    hcsr.flowSet_congr hcsr0 c.satBase harc0 fun idx hidx =>
      Function.update_of_ne (by simp only [pgCtx_addrs]; omega) _ _
  have hused0 : hcsr0.flowSet (pgUsedBase c) = ∅ :=
    hcsr0.flowSet_eq_empty (pgUsedBase c) fun e he => by
      dsimp only [s0]; simp only [pgCtx_addrs]
      rw [Function.update_of_ne (by omega)]
      exact hscr0 _ (by omega) (by simp only [pgSize_addrs]; omega)
  have hinv0 : PGPeelOuterInv G s t c F 0 0 0 s0.mem :=
    { hk_le := Nat.zero_le _
      hcsr := hcsr0
      hflow := hflow0
      hvis_le := fun v => by
        dsimp only [s0]; simp only [pgCtx_addrs]
        rw [Function.update_of_ne (by have := v.2; omega),
          hscr0 _ (by omega) (by simp only [pgSize_addrs]; have := v.2; omega)]
      hoff0 := by dsimp only [s0]; rw [Nat.add_zero, Function.update_self]
      hoff_end := by dsimp only [s0]; rw [Nat.add_zero, Function.update_self]
      hoff_mono := fun _ hi => by omega
      hpos_le := Nat.zero_le _
      hverts_lt := fun _ hp => by omega
      hused_sub := by rw [hused0]; exact Finset.empty_subset _
      hpaths := fun i => Fin.elim0 i
      hdisj := fun i => Fin.elim0 i
      hused_eq := by rw [hused0]; ext e; simp [mem_pathArcSet]
      honPath := fun v => by
        dsimp only [s0]; simp only [pgCtx_addrs]
        rw [Function.update_of_ne (by have := v.2; omega),
          hscr0 _ (by omega) (by simp only [pgSize_addrs]; have := v.2; omega)]
        simp [mem_pathVertSet]
      hrem_flow := by rw [hused0, Finset.sdiff_empty]; exact hmax.isUnitFlow
      hrem_val := by rw [hused0, Finset.sdiff_empty, hmax.value_eq]; omega }
  have hloop : ∀ (fuel k pos : ℕ) (s_in : Memory.State),
      lam + 1 - k ≤ fuel →
      PGPeelOuterInv G s t c F k pos k s_in.mem →
      let prog := boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c fuel ((k + 1, 1), pos)
      let res := (Memory.spec 0).clientResult s_in prog
      let s_out := (Memory.spec 0).clientState s_in prog
      res.1.1 = lam + 1 ∧
      memoryCost prog s_in ≤ (18 * m + 14) * (lam + 1 - k) ∧
      (∀ a, (a < pgUsedBase c ∨ pgPathVertsBase c + (2 * m + 1) ≤ a) →
        s_out.mem a = s_in.mem a) ∧
      PGPeelOuterInv G s t c F lam res.2 (lam + 1) s_out.mem := by
    intro fuel
    induction fuel with
    | zero => intro k _ _ hle hinv; have := hinv.hk_le; omega
    | succ fuel ih =>
      intro k pos s_in hle hinv
      dsimp only
      set a1 := (Memory.spec 0).clientResult s_in (pgPeelOuterStep (c, ((k + 1, 1), pos)))
      set s1 := (Memory.spec 0).clientState s_in (pgPeelOuterStep (c, ((k + 1, 1), pos)))
      have hres_step : (Memory.spec 0).clientResult s_in
          (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c (fuel + 1) ((k + 1, 1), pos)) =
          (Memory.spec 0).clientResult s1
            (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c fuel a1) := by
        conv_lhs => unfold boundedWhile; rw [ite_eq_left (by omega : (1 : ℕ) ≠
          0), clientResult_bind]
      have hst_step : (Memory.spec 0).clientState s_in
          (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c (fuel + 1) ((k + 1, 1), pos)) =
          (Memory.spec 0).clientState s1
            (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c fuel a1) := by
        conv_lhs => unfold boundedWhile; rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0), clientState_bind]
      have hmc_step : memoryCost
          (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c (fuel + 1) ((k + 1, 1), pos))
            s_in =
          memoryCost (pgPeelOuterStep (c, ((k + 1, 1), pos))) s_in +
          memoryCost (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c fuel a1) s1 := by
        conv_lhs => unfold boundedWhile; rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0), memoryCost_bind']
      obtain ⟨hmc1, hpres1, hbranch⟩ := pgPeelOuterStep_spec hst hcm hinv
      by_cases hact : a1.1.2 ≠ 0
      · rw [ite_eq_left hact] at hbranch
        obtain ⟨hk_lt, hr1, hact1, hinv1⟩ := hbranch
        have ha1 : a1 = ((k + 1 + 1, 1), a1.2) := Prod.ext (Prod.ext hr1 hact1) rfl
        obtain ⟨hr_f, hmc_f, hpres_f, hinv_f⟩ := ih (k + 1) a1.2 s1 (by omega) hinv1
        rw [hres_step, hst_step, hmc_step, ha1]
        have hmul : (18 * m + 14) * (lam + 1 - k) =
            (18 * m + 14) + (18 * m + 14) * (lam + 1 - (k + 1)) := by
          have hsub : lam + 1 - k = 1 + (lam + 1 - (k + 1)) := by omega
          rw [hsub, Nat.mul_add, Nat.mul_one]
        exact ⟨hr_f, by omega, fun a ha => (hpres_f a ha).trans (hpres1 a ha), hinv_f⟩
      · rw [ite_eq_right hact] at hbranch
        obtain ⟨hk_eq, hr1, hact0, hpos1, hinv1⟩ := hbranch
        have hexit : ∀ f,
            (Memory.spec 0).clientResult s1
              (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c f a1) = a1 ∧
            (Memory.spec 0).clientState s1
              (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c f a1) = s1 ∧
            memoryCost (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c f a1) s1 = 0 := by
          intro f; cases f with
          | zero =>
            unfold boundedWhile; rw [clientResult_pure, clientState_pure, memoryCost_pure]
            exact ⟨rfl, rfl, rfl⟩
          | succ f =>
            unfold boundedWhile
            rw [ite_eq_right (not_not.mpr hact0), clientResult_pure, clientState_pure,
              memoryCost_pure]
            exact ⟨rfl, rfl, rfl⟩
        obtain ⟨hr_ex, hs_ex, hm_ex⟩ := hexit fuel
        rw [hres_step, hst_step, hmc_step, hr_ex, hs_ex, hm_ex]
        have hpos_diff : 1 ≤ lam + 1 - k := by omega
        have hle_mul : 18 * m + 14 ≤ (18 * m + 14) * (lam + 1 - k) :=
          Nat.le_mul_of_pos_right _ hpos_diff
        have hr1' : a1.1.1 = k + 1 := hr1
        refine ⟨by omega, by omega, hpres1, ?_⟩
        rw [hpos1]
        subst hk_eq
        exact hinv1
  have hlam_le_m : lam ≤ m := pgMinCutSize_le_card_arcSet G hst
  obtain ⟨hrA, hmcA, hpresA, hinvA⟩ := hloop (c.m + 1) 0 0 s0 (by omega) hinv0
  rw [Nat.sub_zero] at hmcA
  exact ⟨hrA, hmcA, fun a ha => (hpresA a ha).trans (hs0_out a ha), hinvA⟩

end Papers.arxiv_2303_07290
