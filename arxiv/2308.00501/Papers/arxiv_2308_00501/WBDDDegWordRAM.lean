module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.WBDDDegWordRAMCode

import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6: Linear-Time `O(n + m)` Word-RAM Proof for Lemma 16 (`WBDDDegWordRAM`)

Completes the Word-RAM execution and correctness proofs for `wbddDegCode` / `wbddDegProgram`
(defined in `WBDDDegWordRAMCode`), establishing **Lemma 16 (`lm:wbdd_deg_rules`,
`main.tex:808–839`)** in literal `O(n + m)` Word-RAM instructions (`≤ 210 * (G.n + G.m + 1)`).

## Main results

* `Papers.«arxiv-2308.00501».wbddDegCode_spec`: `wbddDegCode` executes within
  `210 * (G.n + G.m + 1)` Word-RAM instructions at every width `w` admitting `G.wordBound`.
* `Papers.«arxiv-2308.00501».computesListInTime_wbddDegProgram`: `Program.ComputesListInTime`
  witness with `O(n + m)` instruction bound `210 * (G.n + G.m + 1)`.
* `Papers.«arxiv-2308.00501».lemma_wbdd_deg_rules_wordRAM`: full `O(n + m)` Word-RAM
  correctness, reducedness, and `fesNum` monotonicity for Lemma 16 (`main.tex:808–839`).
* `Papers.«arxiv-2308.00501».lemma_wbdd_deg_rules_ofWBDDInstance`: bridge from arbitrary
  `WBDDInstance` via `WBDDCSRInstance.ofWBDDInstance`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open Cslib.WordRAM
open SimpleGraph
open WBDDDegReg

/-! ### Main loop step and termination specifications -/

private lemma findAliveNeighbor_unique_in_state (G : WBDDCSRInstance) (s : WState G.n)
    (v : Fin G.n) (hdeg : ∀ z : Fin G.n, s.alive z = true →
      s.deg z = ((G.adj z).filter fun x => s.alive x).length)
    (hval : s.alive v = true) (hd1 : s.deg v = 1) :
    let u := findAliveNeighbor (G.adj v) s.alive ⟨0, v.pos⟩
    u ∈ G.adj v ∧ s.alive u = true ∧ (∀ z ∈ G.adj v, s.alive z = true → z = u) := by
  have hlen : ((G.adj v).filter fun x => s.alive x).length = 1 := by
    rw [← hdeg v hval]; exact hd1
  have hgen : ∀ (l : List (Fin G.n)) (dflt : Fin G.n),
      l.Nodup → (l.filter fun x => s.alive x).length = 1 →
      let u := findAliveNeighbor l s.alive dflt
      u ∈ l ∧ s.alive u = true ∧ (∀ z ∈ l, s.alive z = true → z = u) := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons a as ih =>
      intro dflt hnd hlen1
      have hnda := (List.nodup_cons.mp hnd).2
      by_cases ha : s.alive a = true
      · simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons] at hlen1
        have hnone : ∀ z ∈ as, s.alive z = false := by
          intro z hz
          by_contra hza
          have hza' : s.alive z = true := Bool.eq_true_of_not_eq_false hza
          have hpos : 0 < (as.filter fun x => s.alive x).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hz, hza'⟩)
          omega
        have hfold : findAliveNeighbor as s.alive a = a := by
          clear ih hnd hlen1 hnda
          suffices ∀ as' acc, (∀ z ∈ as', s.alive z = false) →
              findAliveNeighbor as' s.alive acc = acc from
            this as a hnone
          intro as'
          induction as' with
          | nil => intro acc _; rw [findAliveNeighbor_nil]
          | cons b bs ihb =>
            intro acc hfn
            rw [findAliveNeighbor_cons]
            simp only [hfn b List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
            exact ihb acc (fun z hz => hfn z (List.mem_cons_of_mem _ hz))
        have heq : findAliveNeighbor (a :: as) s.alive dflt = a := by
          rw [findAliveNeighbor_cons]
          simp only [ha, ↓reduceIte]
          exact hfold
        rw [heq]
        refine ⟨List.mem_cons_self, ha, fun z hz hzal => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · rfl
        · exact absurd hzal (by simp [hnone z hz])
      · have haf : s.alive a = false := Bool.eq_false_iff.mpr ha
        simp only [List.filter_cons, haf, Bool.false_eq_true, ↓reduceIte] at hlen1
        obtain ⟨h1, h2, h3⟩ := ih dflt hnda hlen1
        have heq : findAliveNeighbor (a :: as) s.alive dflt =
            findAliveNeighbor as s.alive dflt := by
          rw [findAliveNeighbor_cons]; simp [haf]
        rw [heq]
        refine ⟨List.mem_cons_of_mem _ h1, h2, fun z hz hzal => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hzal (by simp [haf])
        · exact h3 z hz hzal
  exact hgen (G.adj v) ⟨0, v.pos⟩ (G.adj_nodup v) hlen

private theorem mainLoopAfter2_spec (G : WBDDCSRInstance) {w : ℕ} (hfit : Fits w G.wordBound)
    {s : WState G.n} {v : Fin G.n} {q' : List (Fin G.n)} {qh : ℕ} {x : Data 32}
    (hs : WInv G s) (hok_t : s.ok = true) (hq : s.queue = v :: q') (hval_t : s.alive v = true)
    (hcap_v : qh + 1 + q'.length +
      (∑ u : Fin G.n, if s.alive u then (G.adj u).length else 0) ≤ G.n + G.mDir)
    (hs3_st :
      let s1 : WState G.n := { s with queue := q' }
      let s2 : WState G.n := { s1 with inQ := Function.update s1.inQ v false }
      let d := s2.deg v
      let wv0 := s2.wt v
      let wv := if d + wv0 < G.r then G.r - d else wv0
      let s3 : WState G.n := { s2 with wt := Function.update s2.wt v wv }
      StateAt G s3 (qh + 1) x ∧
      x.regs vReg = v.val ∧ x.regs dReg = d ∧ x.regs wvReg = wv) :
    ∃ y qh',
      let d := s.deg v
      let wv0 := s.wt v
      let wv := if d + wv0 < G.r then G.r - d else wv0
      let T : ℕ :=
        if G.r < wv then
          if s.k = 0 then 5 else 20 * (G.adj v).length + 14
        else if d = 0 then 6
        else if d = 1 then
          if wv < G.r then 10 * (G.adj v).length + 30
          else if s.k = 0 then 10
          else 10 * (G.adj v).length +
            20 * (G.adj (findAliveNeighbor (G.adj v) s.alive ⟨0, v.pos⟩)).length + 28
        else 7
      ExecWithin w mainLoopAfter2Code x y T ∧
      StateAt G (wStep G s) qh' y := by
  have hfit_bound : Fits w (12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20) :=
    G.wordBound_eq ▸ hfit
  have hfit_al_v : Fits w (kAliveAddr G + v.val) :=
    hfit_bound.of_le (by have := v.isLt; simp only [kAliveAddr_eq, kOutAddr_eq]; omega)
  rcases (WInv_iff G s).mp hs with ⟨hk_le, hdeg_inv, hdeg_le, hwt_le, _, _, _, _⟩
  set s1 : WState G.n := { s with queue := q' }
  set s2 : WState G.n := { s1 with inQ := Function.update s1.inQ v false }
  set d := s2.deg v
  set wv0 := s2.wt v
  set wv := if d + wv0 < G.r then G.r - d else wv0
  set s3 : WState G.n := { s2 with wt := Function.update s2.wt v wv }
  rcases hs3_st with ⟨hst3, hv_reg, hd_reg, hwv_reg⟩
  have hregs := hst3.regs
  have hv_lt := v.isLt
  have hdeg_all_le : ∀ u : Fin G.n, s.deg u ≤ G.n := fun u =>
    (hdeg_le u).trans (adj_length_le_n G u)
  have hsum_v := sum_alive_update_false (fun u => (G.adj u).length) s.alive v hval_t
  suffices hmain :
      ∃ y,
        ExecWithin w mainLoopAfter2Code x y
          (let d := s.deg v
           let wv0 := s.wt v
           let wv := if d + wv0 < G.r then G.r - d else wv0
           if G.r < wv then
             if s.k = 0 then 5 else 20 * (G.adj v).length + 14
           else if d = 0 then 6
           else if d = 1 then
             if wv < G.r then 10 * (G.adj v).length + 30
             else if s.k = 0 then 10
             else 10 * (G.adj v).length +
               20 * (G.adj (findAliveNeighbor (G.adj v) s.alive ⟨0, v.pos⟩)).length + 28
           else 7) ∧
          ∃ qh', StateAt G (wStep G s) qh' y from
    let ⟨y, hy, qh', hst⟩ := hmain
    ⟨y, qh', hy, hst⟩
  by_cases hw_hi : G.r < wv
  · have hw_hi' : G.r < (if s.deg v + s.wt v < G.r then G.r - s.deg v else s.wt v) := hw_hi
    by_cases hk0 : s3.k = 0
    · have hk0' : s.k = 0 := hk0
      have hwstep_eq : wStep G s = { s3 with ok := false, queue := [] } := by
        rw [wStep_eq_def]
        simp [hok_t, hq, hval_t, hw_hi, hk0', s3, s2, s1, d, wv0, wv]
      rw [hwstep_eq]
      dsimp only
      simp only [hw_hi', hk0', ↓reduceIte]
      rw [mainLoopAfter2Code_def]
      wram_exec [hregs.c0, hregs.hr, hwv_reg, hst3.hk, hst3.hqh, hst3.hqt, hw_hi, hk0']
      refine ⟨qh + 1 + q'.length,
        ⟨staticRegs_of_frame hregs (fun r hr => by wram_simp),
         by wram_simp [hst3.hk]; rfl, by wram_simp; simp,
         by wram_simp [hst3.hqt]; rfl, by wram_simp [hst3.hqt]; simp [s1],
         by simpa using hst3.hcap, hst3.hcsr, hst3.hal, hst3.hdg, hst3.hwt, hst3.hiq,
         fun i hi => by simp at hi⟩⟩
    · have hk0' : s.k ≠ 0 := hk0
      have hk_pos : 1 ≤ s.k := Nat.one_le_iff_ne_zero.mpr hk0'
      have hwstep_eq : wStep G s = pushAliveNeighbors (G.adj v)
          { s3 with k := s3.k - 1, alive := Function.update s3.alive v false } := by
        rw [wStep_eq_def]
        simp [hok_t, hq, hval_t, hw_hi, hk0', s3, s2, s1, d, wv0, wv]
      rw [hwstep_eq]
      dsimp only
      simp only [hw_hi', hk0', ↓reduceIte]
      set s4 : WState G.n := { s3 with k := s3.k - 1, alive := Function.update s3.alive v false }
      have hcap4 : qh + 1 + s4.queue.length +
          (∑ u : Fin G.n, if s4.alive u then (G.adj u).length else 0) ≤ G.n + G.mDir := by
        have : s4.queue.length = q'.length := rfl
        have hsum4 : (∑ u : Fin G.n, if s4.alive u then (G.adj u).length else 0) +
            (G.adj v).length = ∑ u : Fin G.n, if s.alive u then (G.adj u).length else 0 :=
          hsum_v
        omega
      have hcap4_call : qh + 1 + s4.queue.length + (G.adj v).length +
          (∑ u : Fin G.n, if s4.alive u then (G.adj u).length else 0) ≤ G.n + G.mDir := by
        have hsum4 : (∑ u : Fin G.n, if s4.alive u then (G.adj u).length else 0) +
            (G.adj v).length = ∑ u : Fin G.n, if s.alive u then (G.adj u).length else 0 :=
          hsum_v
        have : s4.queue.length = q'.length := rfl
        omega
      have hdeg_pos4 : ∀ u ∈ G.adj v, s4.alive u = true → 1 ≤ s4.deg u := by
        intro u hu hual
        have huv : u ≠ v := fun h => by subst h; exact G.adj_irrefl u hu
        have hual_s : s.alive u = true := by
          simpa [s4, s3, s2, s1, Function.update_of_ne huv] using hual
        have hvu : v ∈ G.adj u := (G.adj_symm v u).mp hu
        have hpos : 0 < ((G.adj u).filter fun x => s.alive x).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hvu, hval_t⟩)
        change 1 ≤ s.deg u
        rw [hdeg_inv u hual_s]; exact hpos
      have hdeg_le4 : ∀ u, s4.deg u ≤ G.n := hdeg_all_le
      rw [mainLoopAfter2Code_def]
      wram_exec [hregs.c0, hregs.c1, hregs.hr, hregs.halive, hregs.hn, hregs.hm,
        hwv_reg, hst3.hk, hv_reg, hw_hi, hk0']
      refine WP.name fun x₀ hx₀ => ?_
      have hst4 : StateAt G s4 (qh + 1) x₀ :=
        ⟨staticRegs_of_frame hregs (fun r hr => by rw [hx₀]; wram_simp),
         by rw [hx₀]; wram_simp [hst3.hk]; rfl,
         by rw [hx₀]; wram_simp [hst3.hok]; rfl,
         by rw [hx₀]; wram_simp [hst3.hqh],
         by rw [hx₀]; wram_simp [hst3.hqt]; rfl, hcap4,
         csrAt_of_above hst3.hcsr (fun b hb => by
           have hne : b ≠ kAliveAddr G + v.val := by
             rw [kAliveAddr_eq]; omega
           rw [hx₀]; wram_simp [hne]),
         fun u => by
           by_cases huv : u = v
           · subst huv; rw [hx₀]; wram_simp [s4, Function.update_self]; simp
           · have hne : kAliveAddr G + u.val ≠ kAliveAddr G + v.val := by
               intro h; apply huv; exact Fin.ext (by omega)
             rw [hx₀]; wram_simp [hne, s4, Function.update_of_ne huv, hst3.hal u]; rfl,
         fun u => by
           have hne : kDegAddr G + u.val ≠ kAliveAddr G + v.val := by
             rw [kDegAddr_eq, kWtAddr_eq]; omega
           rw [hx₀]; wram_simp [hne, hst3.hdg u]; rfl,
         fun u => by
           have hne : kWtAddr G + u.val ≠ kAliveAddr G + v.val := by
             rw [kWtAddr_eq]; omega
           rw [hx₀]; wram_simp [hne, hst3.hwt u]; rfl,
         fun u => by
           have hne : kInQAddr G + u.val ≠ kAliveAddr G + v.val := by
             rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
           rw [hx₀]; wram_simp [hne, hst3.hiq u]; rfl,
         fun i hi => by
           have hne : kQAddr G + (qh + 1) + i ≠ kAliveAddr G + v.val := by
             rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
           rw [hx₀]; wram_simp [hne, hst3.hqu i hi]; rfl⟩
      have hcall := pushAliveNeighborsCode_spec G hfit v s4 (qh + 1)
        (by rw [hx₀]; wram_simp [hv_reg]) hdeg_pos4 hdeg_le4 hcap4_call hst4
      obtain ⟨y, hexy, hsty⟩ := hcall
      exact WP.of_execWithin hexy ⟨by omega, qh + 1, hsty⟩
  · have hw_hi' : ¬ G.r < (if s.deg v + s.wt v < G.r then G.r - s.deg v else s.wt v) := hw_hi
    have hw_le : wv ≤ G.r := Nat.le_of_not_lt hw_hi
    by_cases hd0 : d = 0
    · have hd0' : s.deg v = 0 := hd0
      have hwstep_eq : wStep G s = { s3 with alive := Function.update s3.alive v false } := by
        rw [wStep_eq_def]
        simp only [hok_t, hq, hval_t]
        simp only [hw_hi', ↓reduceIte]
        simp [hok_t, hd0', s3, s2, s1, d, wv0, wv]
      rw [hwstep_eq]
      dsimp only
      simp only [hw_hi', ↓reduceIte]
      simp only [hd0', ↓reduceIte]
      rw [mainLoopAfter2Code_def]
      wram_exec [hregs.c0, hregs.hr, hregs.halive, hregs.hn, hregs.hm,
        hwv_reg, hd_reg, hv_reg, hw_hi, hd0]
      refine ⟨qh + 1,
        ⟨staticRegs_of_frame hregs (fun r hr => by wram_simp),
         by wram_simp [hst3.hk]; rfl, by wram_simp [hst3.hok]; rfl,
         by wram_simp [hst3.hqh], by wram_simp [hst3.hqt]; rfl,
         ?_, ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun i hi => ?_⟩⟩
      · have hsum4 : (∑ u : Fin G.n,
            if Function.update s3.alive v false u then (G.adj u).length else 0) +
            (G.adj v).length =
            ∑ u : Fin G.n, if s.alive u then (G.adj u).length else 0 := hsum_v
        have hq4 : s3.queue.length = q'.length := rfl
        dsimp only at hsum4 ⊢
        omega
      · refine csrAt_of_above hst3.hcsr fun b hb => ?_
        have hne : b ≠ kAliveAddr G + v.val := by
          rw [kAliveAddr_eq]; omega
        wram_simp [hne]
      · by_cases huv : u = v
        · subst huv; wram_simp [Function.update_self]; simp
        · have hne : kAliveAddr G + u.val ≠ kAliveAddr G + v.val := by
            intro h; apply huv; exact Fin.ext (by omega)
          wram_simp [hne, Function.update_of_ne huv, hst3.hal u]; rfl
      · have hne : kDegAddr G + u.val ≠ kAliveAddr G + v.val := by
          rw [kDegAddr_eq, kWtAddr_eq]; omega
        wram_simp [hne, hst3.hdg u]; rfl
      · have hne : kWtAddr G + u.val ≠ kAliveAddr G + v.val := by
          rw [kWtAddr_eq]; omega
        wram_simp [hne, hst3.hwt u]; rfl
      · have hne : kInQAddr G + u.val ≠ kAliveAddr G + v.val := by
          rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
        wram_simp [hne, hst3.hiq u]; rfl
      · have hne : kQAddr G + (qh + 1) + i ≠ kAliveAddr G + v.val := by
          rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
        wram_simp [hne, hst3.hqu i hi]; rfl
    · have hd0' : s.deg v ≠ 0 := hd0
      by_cases hd1 : d = 1
      · have hd1' : s.deg v = 1 := hd1
        obtain ⟨hu_adj, hu_al, _⟩ :=
          findAliveNeighbor_unique_in_state G s v hdeg_inv hval_t hd1
        set u := findAliveNeighbor (G.adj v) s.alive ⟨0, v.pos⟩
        have hu_eq3 : findAliveNeighbor (G.adj v) s3.alive ⟨0, v.pos⟩ = u := rfl
        have huv : u ≠ v := fun h => G.adj_irrefl v (h ▸ hu_adj)
        have hvu_adj : v ∈ G.adj u := (G.adj_symm v u).mp hu_adj
        have hu_lt := u.isLt
        have hdeg_u_pos : 1 ≤ s.deg u := by
          rw [hdeg_inv u hu_al]
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hvu_adj, hval_t⟩)
        have hdeg_u_le : s.deg u ≤ G.n := hdeg_all_le u
        by_cases hwv_lt : wv < G.r
        · -- Rule 5a
          have hwt_u_le : s3.wt u + 1 < G.wordBound := by
            have h1 := hwt_le u
            have h2 := G.weight_le_maxWeight u
            have h3 : ((G.adj u).filter fun x => !s.alive x).length ≤ G.n :=
              (List.length_filter_le _ _).trans (adj_length_le_n G u)
            have hwt_u_eq : s3.wt u = s.wt u := by simp [s3, s2, s1, Function.update_of_ne huv]
            rw [WBDDCSRInstance.wordBound_eq]
            omega
          set s4 : WState G.n := { s3 with alive := Function.update s3.alive v false }
          set s5 : WState G.n := { s4 with
            deg := Function.update s4.deg u (s4.deg u - 1),
            wt := Function.update s4.wt u (s4.wt u + 1) }
          have hwv_lt' : (if s.deg v + s.wt v < G.r then G.r - s.deg v else s.wt v) < G.r :=
            hwv_lt
          have hwstep_eq : wStep G s =
              if s5.inQ u then s5
              else { s5 with inQ := Function.update s5.inQ u true, queue := s5.queue ++ [u] } := by
            rw [wStep_eq_def]
            simp only [hok_t, hq, hval_t]
            simp only [hw_hi', hwv_lt', ↓reduceIte]
            simp only [hd1', Nat.one_ne_zero, ↓reduceIte]
            simp [hok_t, hd1', s5, s4, s3, s2, s1, d, wv0, wv, hu_eq3]
          rw [hwstep_eq]
          dsimp only
          simp only [hw_hi', hwv_lt', ↓reduceIte]
          simp only [hd1', Nat.one_ne_zero, ↓reduceIte]
          have hdg_u := hst3.hdg u
          have hwt_u := hst3.hwt u
          have hiq_u := hst3.hiq u
          have hs5_iq_u : s5.inQ u = s3.inQ u := rfl
          have hqt_s5 : qh + 1 + q'.length + 1 ≤ G.n + G.mDir := by
            have hv_pos : 1 ≤ (G.adj v).length := List.length_pos_of_mem hu_adj
            have hsum4 : (∑ z : Fin G.n, if s4.alive z then (G.adj z).length else 0) +
                (G.adj v).length =
                ∑ z : Fin G.n, if s.alive z then (G.adj z).length else 0 := hsum_v
            omega
          have hcap5 : qh + 1 + q'.length +
              (∑ z : Fin G.n, if s5.alive z then (G.adj z).length else 0) ≤ G.n + G.mDir := by
            have hsum4 : (∑ z : Fin G.n, if s4.alive z then (G.adj z).length else 0) +
                (G.adj v).length =
                ∑ z : Fin G.n, if s.alive z then (G.adj z).length else 0 := hsum_v
            have heq : (∑ z : Fin G.n, if s5.alive z then (G.adj z).length else 0) =
                ∑ z : Fin G.n, if s4.alive z then (G.adj z).length else 0 := rfl
            omega
          have hcap5_push : qh + 1 + (q' ++ [u]).length +
              (∑ z : Fin G.n, if s5.alive z then (G.adj z).length else 0) ≤ G.n + G.mDir := by
            have hv_pos : 1 ≤ (G.adj v).length := List.length_pos_of_mem hu_adj
            have hsum4 : (∑ z : Fin G.n, if s4.alive z then (G.adj z).length else 0) +
                (G.adj v).length =
                ∑ z : Fin G.n, if s.alive z then (G.adj z).length else 0 := hsum_v
            have heq : (∑ z : Fin G.n, if s5.alive z then (G.adj z).length else 0) =
                ∑ z : Fin G.n, if s4.alive z then (G.adj z).length else 0 := rfl
            simp only [List.length_append, List.length_singleton]
            omega
          rw [mainLoopAfter2Code_def]
          wram_exec [hregs.c0, hregs.c1, hregs.hr, hregs.halive, hregs.hdeg, hregs.hwt,
            hregs.hinq, hregs.hq, hregs.hn, hregs.hm, hwv_reg, hd_reg, hv_reg, hw_hi, hd0, hd1,
            hwv_lt]
          have hfind := findAliveNeighborCode_spec G hfit v s3.alive hregs
            hst3.hcsr hst3.hal hv_reg
          obtain ⟨x₁, hex₁, hu₁, hmem₁, hfr₁⟩ := hfind
          rw [hu_eq3] at hu₁
          refine WP.of_execWithin hex₁ ?_
          have hregs₁ : WBDDStaticRegs G x₁ :=
            staticRegs_of_frame hregs (fun r hr => hfr₁ r (by omega))
          have hhk₁ : x₁.regs kReg = s3.k := (hfr₁ kReg (by decide)).trans hst3.hk
          have hok₁ : x₁.regs okReg = if s3.ok then 1 else 0 :=
            (hfr₁ okReg (by decide)).trans hst3.hok
          have hqh₁ : x₁.regs qHead = qh + 1 := (hfr₁ qHead (by decide)).trans hst3.hqh
          have hqt₁ : x₁.regs qTail = qh + 1 + q'.length :=
            (hfr₁ qTail (by decide)).trans hst3.hqt
          have hv₁ : x₁.regs vReg = v.val := (hfr₁ vReg (by decide)).trans hv_reg
          have hdg_u₁ : x₁.mem (kDegAddr G + u.val) = s3.deg u := hmem₁ ▸ hdg_u
          have hwt_u₁ : x₁.mem (kWtAddr G + u.val) = s3.wt u := hmem₁ ▸ hwt_u
          have hiq_u₁ : x₁.mem (kInQAddr G + u.val) = if s3.inQ u then 1 else 0 :=
            hmem₁ ▸ hiq_u
          have hdg_u_pos : 1 ≤ s3.deg u := hdeg_u_pos
          have hfit_deg_u : Fits w (kDegAddr G + u.val) :=
            hfit_bound.of_le (by
              simp only [kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
          have hfit_deg_u_val : Fits w (s3.deg u) :=
            hfit_bound.of_le (by have : s3.deg u = s.deg u := rfl; omega)
          have hfit_deg_u1 : Fits w (s3.deg u - 1) :=
            hfit_bound.of_le (by have : s3.deg u = s.deg u := rfl; omega)
          have hfit_wt_u : Fits w (kWtAddr G + u.val) :=
            hfit_bound.of_le (by simp only [kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
          have hfit_wt_u1 : Fits w (s3.wt u + 1) := hfit.of_le hwt_u_le.le
          have hfit_iq_u : Fits w (kInQAddr G + u.val) :=
            hfit_bound.of_le (by
              simp only [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
          have hfit_q_tail : Fits w (kQAddr G + (qh + 1 + q'.length)) :=
            hfit_bound.of_le (by
              simp only [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq,
                kOutAddr_eq]
              omega)
          have hne_al_deg : kDegAddr G + u.val ≠ kAliveAddr G + v.val := by
            rw [kDegAddr_eq, kWtAddr_eq]; omega
          have hne_al_wt : kWtAddr G + u.val ≠ kAliveAddr G + v.val := by
            rw [kWtAddr_eq]; omega
          have hne_deg_wt : kWtAddr G + u.val ≠ kDegAddr G + u.val := by
            rw [kDegAddr_eq]; omega
          have hne_al_iq : kInQAddr G + u.val ≠ kAliveAddr G + v.val := by
            rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
          have hne_deg_iq : kInQAddr G + u.val ≠ kDegAddr G + u.val := by
            rw [kInQAddr_eq]; omega
          have hne_wt_iq : kInQAddr G + u.val ≠ kWtAddr G + u.val := by
            rw [kInQAddr_eq, kDegAddr_eq]; omega
          by_cases hu_iq : s3.inQ u = true
          · simp only [hs5_iq_u, hu_iq, ↓reduceIte]
            wram_exec [hregs₁.c0, hregs₁.c1, hregs₁.halive, hregs₁.hdeg, hregs₁.hwt,
              hregs₁.hinq, hregs₁.hq, hregs₁.hn, hregs₁.hm, hhk₁, hok₁, hqh₁, hqt₁,
              hv₁, hu₁, hdg_u₁, hwt_u₁, hiq_u₁, hne_al_deg, hne_al_wt, hne_deg_wt,
              hne_al_iq, hne_deg_iq, hne_wt_iq, hu_iq]
            refine ⟨qh + 1, ?_⟩
            refine ⟨staticRegs_of_frame hregs₁ (fun r hr => by wram_simp),
              by wram_simp [hhk₁]; rfl, by wram_simp [hok₁]; rfl,
              by wram_simp [hqh₁], by wram_simp [hqt₁]; rfl, hcap5, ?_,
              fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun i hi => ?_⟩
            · refine csrAt_of_above (hmem₁ ▸ hst3.hcsr) fun b hb => ?_
              have h1 : b ≠ kAliveAddr G + v.val := by
                rw [kAliveAddr_eq]; omega
              have h2 : b ≠ kDegAddr G + u.val := by
                rw [kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
              have h3 : b ≠ kWtAddr G + u.val := by
                rw [kWtAddr_eq, kAliveAddr_eq]; omega
              wram_simp [h1, h2, h3]
            · have h2 : kAliveAddr G + z.val ≠ kDegAddr G + u.val := by
                rw [kDegAddr_eq, kWtAddr_eq]; omega
              have h3 : kAliveAddr G + z.val ≠ kWtAddr G + u.val := by
                rw [kWtAddr_eq]; omega
              by_cases hzv : z = v
              · subst hzv; wram_simp [h2, h3, s5, s4, Function.update_self]; simp
              · have h1 : kAliveAddr G + z.val ≠ kAliveAddr G + v.val := by
                  intro h; apply hzv; exact Fin.ext (by omega)
                wram_simp [h1, h2, h3, s5, s4, Function.update_of_ne hzv, hmem₁, hst3.hal z]; rfl
            · have h1 : kDegAddr G + z.val ≠ kAliveAddr G + v.val := by
                rw [kDegAddr_eq, kWtAddr_eq]; omega
              have h3 : kDegAddr G + z.val ≠ kWtAddr G + u.val := by
                rw [kDegAddr_eq]; omega
              by_cases hzu : z = u
              · subst hzu; wram_simp [h1, h3, s5, s4, Function.update_self]
              · have h2 : kDegAddr G + z.val ≠ kDegAddr G + u.val := by
                  intro h; apply hzu; exact Fin.ext (by omega)
                wram_simp [h1, h2, h3, s5, s4, Function.update_of_ne hzu, hmem₁, hst3.hdg z]; rfl
            · have h1 : kWtAddr G + z.val ≠ kAliveAddr G + v.val := by
                rw [kWtAddr_eq]; omega
              have h2 : kWtAddr G + z.val ≠ kDegAddr G + u.val := by
                rw [kDegAddr_eq]; omega
              by_cases hzu : z = u
              · subst hzu; wram_simp [h1, h2, s5, s4, Function.update_self]
              · have h3 : kWtAddr G + z.val ≠ kWtAddr G + u.val := by
                  intro h; apply hzu; exact Fin.ext (by omega)
                wram_simp [h1, h2, h3, s5, s4, Function.update_of_ne hzu, hmem₁, hst3.hwt z]; rfl
            · have h1 : kInQAddr G + z.val ≠ kAliveAddr G + v.val := by
                rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
              have h2 : kInQAddr G + z.val ≠ kDegAddr G + u.val := by
                rw [kInQAddr_eq]; omega
              have h3 : kInQAddr G + z.val ≠ kWtAddr G + u.val := by
                rw [kInQAddr_eq, kDegAddr_eq]; omega
              wram_simp [h1, h2, h3, hmem₁, hst3.hiq z]; rfl
            · have h1 : kQAddr G + (qh + 1) + i ≠ kAliveAddr G + v.val := by
                rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
              have h2 : kQAddr G + (qh + 1) + i ≠ kDegAddr G + u.val := by
                rw [kQAddr_eq, kInQAddr_eq]; omega
              have h3 : kQAddr G + (qh + 1) + i ≠ kWtAddr G + u.val := by
                rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq]; omega
              wram_simp [h1, h2, h3, hmem₁, hst3.hqu i hi]; rfl
          · have hu_iqf : s3.inQ u = false := Bool.eq_false_iff.mpr hu_iq
            simp only [hs5_iq_u, hu_iqf, Bool.false_eq_true, ↓reduceIte]
            wram_exec [hregs₁.c0, hregs₁.c1, hregs₁.halive, hregs₁.hdeg, hregs₁.hwt,
              hregs₁.hinq, hregs₁.hq, hregs₁.hn, hregs₁.hm, hhk₁, hok₁, hqh₁, hqt₁,
              hv₁, hu₁, hdg_u₁, hwt_u₁, hiq_u₁, hne_al_deg, hne_al_wt, hne_deg_wt,
              hne_al_iq, hne_deg_iq, hne_wt_iq, hu_iqf]
            refine ⟨qh + 1, ?_⟩
            refine ⟨staticRegs_of_frame hregs₁ (fun r hr => by wram_simp),
              by wram_simp [hhk₁]; rfl, by wram_simp [hok₁]; rfl,
              by wram_simp [hqh₁],
              by wram_simp [hqt₁, List.length_append]; rfl, hcap5_push, ?_,
              fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun i hi => ?_⟩
            · refine csrAt_of_above (hmem₁ ▸ hst3.hcsr) fun b hb => ?_
              have h1 : b ≠ kAliveAddr G + v.val := by rw [kAliveAddr_eq]; omega
              have h2 : b ≠ kDegAddr G + u.val := by
                rw [kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
              have h3 : b ≠ kWtAddr G + u.val := by
                rw [kWtAddr_eq, kAliveAddr_eq]; omega
              have h4 : b ≠ kInQAddr G + u.val := by
                rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
              have h5 : b ≠ kQAddr G + (qh + 1 + q'.length) := by
                rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
              wram_simp [h1, h2, h3, h4, h5]
            · have h2 : kAliveAddr G + z.val ≠ kDegAddr G + u.val := by
                rw [kDegAddr_eq, kWtAddr_eq]; omega
              have h3 : kAliveAddr G + z.val ≠ kWtAddr G + u.val := by
                rw [kWtAddr_eq]; omega
              have h4 : kAliveAddr G + z.val ≠ kInQAddr G + u.val := by
                rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
              have h5 : kAliveAddr G + z.val ≠ kQAddr G + (qh + 1 + q'.length) := by
                rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
              by_cases hzv : z = v
              · subst hzv; wram_simp [h2, h3, h4, h5, s5, s4, Function.update_self]; simp
              · have h1 : kAliveAddr G + z.val ≠ kAliveAddr G + v.val := by
                  intro h; apply hzv; exact Fin.ext (by omega)
                wram_simp [h1, h2, h3, h4, h5, s5, s4, Function.update_of_ne hzv, hmem₁,
                  hst3.hal z]; rfl
            · have h1 : kDegAddr G + z.val ≠ kAliveAddr G + v.val := by
                rw [kDegAddr_eq, kWtAddr_eq]; omega
              have h3 : kDegAddr G + z.val ≠ kWtAddr G + u.val := by
                rw [kDegAddr_eq]; omega
              have h4 : kDegAddr G + z.val ≠ kInQAddr G + u.val := by
                rw [kInQAddr_eq]; omega
              have h5 : kDegAddr G + z.val ≠ kQAddr G + (qh + 1 + q'.length) := by
                rw [kQAddr_eq, kInQAddr_eq]; omega
              by_cases hzu : z = u
              · subst hzu; wram_simp [h1, h3, h4, h5, s5, s4, Function.update_self]
              · have h2 : kDegAddr G + z.val ≠ kDegAddr G + u.val := by
                  intro h; apply hzu; exact Fin.ext (by omega)
                wram_simp [h1, h2, h3, h4, h5, s5, s4, Function.update_of_ne hzu, hmem₁,
                  hst3.hdg z]; rfl
            · have h1 : kWtAddr G + z.val ≠ kAliveAddr G + v.val := by
                rw [kWtAddr_eq]; omega
              have h2 : kWtAddr G + z.val ≠ kDegAddr G + u.val := by
                rw [kDegAddr_eq]; omega
              have h4 : kWtAddr G + z.val ≠ kInQAddr G + u.val := by
                rw [kInQAddr_eq, kDegAddr_eq]; omega
              have h5 : kWtAddr G + z.val ≠ kQAddr G + (qh + 1 + q'.length) := by
                rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq]; omega
              by_cases hzu : z = u
              · subst hzu; wram_simp [h1, h2, h4, h5, s5, s4, Function.update_self]
              · have h3 : kWtAddr G + z.val ≠ kWtAddr G + u.val := by
                  intro h; apply hzu; exact Fin.ext (by omega)
                wram_simp [h1, h2, h3, h4, h5, s5, s4, Function.update_of_ne hzu, hmem₁,
                  hst3.hwt z]; rfl
            · have h1 : kInQAddr G + z.val ≠ kAliveAddr G + v.val := by
                rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
              have h2 : kInQAddr G + z.val ≠ kDegAddr G + u.val := by
                rw [kInQAddr_eq]; omega
              have h3 : kInQAddr G + z.val ≠ kWtAddr G + u.val := by
                rw [kInQAddr_eq, kDegAddr_eq]; omega
              have h5 : kInQAddr G + z.val ≠ kQAddr G + (qh + 1 + q'.length) := by
                rw [kQAddr_eq]; omega
              by_cases hzu : z = u
              · subst hzu; wram_simp [h1, h2, h3, h5, Function.update_self]
              · have h4 : kInQAddr G + z.val ≠ kInQAddr G + u.val := by
                  intro h; apply hzu; exact Fin.ext (by omega)
                wram_simp [h1, h2, h3, h4, h5, Function.update_of_ne hzu, hmem₁, hst3.hiq z]; rfl
            · have hs5_q : s5.queue = q' := rfl
              simp only [hs5_q, List.length_append, List.length_singleton] at hi
              by_cases hilt : i < q'.length
              · have h1 : kQAddr G + (qh + 1) + i ≠ kAliveAddr G + v.val := by
                  rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
                have h2 : kQAddr G + (qh + 1) + i ≠ kDegAddr G + u.val := by
                  rw [kQAddr_eq, kInQAddr_eq]; omega
                have h3 : kQAddr G + (qh + 1) + i ≠ kWtAddr G + u.val := by
                  rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq]; omega
                have h4 : kQAddr G + (qh + 1) + i ≠ kInQAddr G + u.val := by
                  rw [kQAddr_eq]; omega
                have h5 : kQAddr G + (qh + 1) + i ≠ kQAddr G + (qh + 1 + q'.length) := by
                  omega
                simp only [hs5_q, List.getElem_append_left hilt]
                wram_simp [h1, h2, h3, h4, h5, hmem₁, hst3.hqu i hilt]; rfl
              · have hi_eq : i = q'.length := by omega
                subst hi_eq
                have haddr : kQAddr G + (qh + 1) + q'.length =
                    kQAddr G + (qh + 1 + q'.length) := by omega
                simp only [hs5_q, List.getElem_append_right (le_refl _), Nat.sub_self,
                  List.getElem_singleton]
                wram_simp [haddr]
        · -- Rule 5b
          have hwv_lt' :
              ¬ (if s.deg v + s.wt v < G.r then G.r - s.deg v else s.wt v) < G.r := hwv_lt
          by_cases hk0 : s3.k = 0
          · have hk0' : s.k = 0 := hk0
            have hwstep_eq : wStep G s = { s3 with ok := false, queue := [] } := by
              rw [wStep_eq_def]
              simp only [hok_t, hq, hval_t]
              simp only [hw_hi', hwv_lt', ↓reduceIte]
              simp only [hd1', hk0', Nat.one_ne_zero, ↓reduceIte]
              simp [hd1', hk0', s3, s2, s1, d, wv0, wv]
            rw [hwstep_eq]
            dsimp only
            simp only [hw_hi', hwv_lt', ↓reduceIte]
            simp only [hd1', hk0', Nat.one_ne_zero, ↓reduceIte]
            rw [mainLoopAfter2Code_def]
            wram_exec [hregs.c0, hregs.c1, hregs.hr, hwv_reg, hd_reg, hst3.hk, hst3.hqh,
              hst3.hqt, hw_hi, hd0, hd1, hwv_lt, hk0']
            refine ⟨qh + 1 + q'.length,
              ⟨staticRegs_of_frame hregs (fun r hr => by wram_simp),
               by wram_simp [hst3.hk]; rfl, by wram_simp; simp,
               by wram_simp [hst3.hqt]; rfl,
               by wram_simp [hst3.hqt]; simp [s1], by simpa using hst3.hcap,
               hst3.hcsr, hst3.hal, hst3.hdg, hst3.hwt, hst3.hiq,
               fun i hi => by simp at hi⟩⟩
          · have hk0' : s.k ≠ 0 := hk0
            have hk_pos : 1 ≤ s.k := Nat.one_le_iff_ne_zero.mpr hk0'
            set s4 : WState G.n := { s3 with alive := Function.update s3.alive v false }
            set s5 : WState G.n :=
              { s4 with k := s4.k - 1, alive := Function.update s4.alive u false }
            have hwstep_eq : wStep G s = pushAliveNeighbors (G.adj u) s5 := by
              rw [wStep_eq_def]
              simp only [hok_t, hq, hval_t]
              simp only [hw_hi', hwv_lt', ↓reduceIte]
              simp only [hd1', hk0', Nat.one_ne_zero, ↓reduceIte]
              simp [hok_t, hd1', s5, s4, s3, s2, s1, d, wv0, wv, hu_eq3]
            have hfan_len :
                (G.adj (findAliveNeighbor (G.adj v) s.alive ⟨0, v.pos⟩)).length =
                  (G.adj u).length := rfl
            rw [hwstep_eq]
            dsimp only
            simp only [hw_hi', hwv_lt', ↓reduceIte]
            simp only [hd1', hk0', Nat.one_ne_zero, ↓reduceIte]
            have hsum_u := sum_alive_update_false (fun x => (G.adj x).length)
              (Function.update s.alive v false) u
              (by simpa [Function.update_of_ne huv] using hu_al)
            have hcap5 : qh + 1 + s5.queue.length +
                (∑ z : Fin G.n, if s5.alive z then (G.adj z).length else 0) ≤ G.n + G.mDir := by
              have : s5.queue.length = q'.length := rfl
              have heq_al : (∑ z : Fin G.n, if s5.alive z then (G.adj z).length else 0) =
                  ∑ z : Fin G.n,
                    if Function.update (Function.update s.alive v false) u false z then
                      (G.adj z).length else 0 := rfl
              omega
            have hcap5_call : qh + 1 + s5.queue.length + (G.adj u).length +
                (∑ z : Fin G.n, if s5.alive z then (G.adj z).length else 0) ≤ G.n + G.mDir := by
              have : s5.queue.length = q'.length := rfl
              have heq_al : (∑ z : Fin G.n, if s5.alive z then (G.adj z).length else 0) =
                  ∑ z : Fin G.n,
                    if Function.update (Function.update s.alive v false) u false z then
                      (G.adj z).length else 0 := rfl
              omega
            have hdeg_pos5 : ∀ z ∈ G.adj u, s5.alive z = true → 1 ≤ s5.deg z := by
              intro z hz hzal
              have hzu : z ≠ u := fun h => by subst h; exact G.adj_irrefl _ hz
              have hzv : z ≠ v := fun h => by
                subst h; simp [s5, s4, Function.update_of_ne huv.symm] at hzal
              have hzal_s : s.alive z = true := by
                simpa [s5, s4, s3, s2, s1, Function.update_of_ne hzu, Function.update_of_ne hzv]
                  using hzal
              have huz : u ∈ G.adj z := (G.adj_symm u z).mp hz
              have hpos' : 0 < ((G.adj z).filter fun x => s.alive x).length :=
                List.length_pos_of_mem (List.mem_filter.mpr ⟨huz, hu_al⟩)
              change 1 ≤ s.deg z
              rw [hdeg_inv z hzal_s]; exact hpos'
            have hdeg_le5 : ∀ z, s5.deg z ≤ G.n := hdeg_all_le
            rw [mainLoopAfter2Code_def]
            wram_exec [hregs.c0, hregs.c1, hregs.hr, hregs.halive, hregs.hn, hregs.hm,
              hwv_reg, hd_reg, hst3.hk, hw_hi, hd0, hd1, hwv_lt, hk0']
            have hfind := findAliveNeighborCode_spec G hfit v s3.alive hregs
              hst3.hcsr hst3.hal hv_reg
            obtain ⟨x₁, hex₁, hu₁, hmem₁, hfr₁⟩ := hfind
            rw [hu_eq3] at hu₁
            refine WP.of_execWithin hex₁ ?_
            have hregs₁ : WBDDStaticRegs G x₁ :=
              staticRegs_of_frame hregs (fun r hr => hfr₁ r (by omega))
            have hhk₁ : x₁.regs kReg = s3.k := (hfr₁ kReg (by decide)).trans hst3.hk
            have hok₁ : x₁.regs okReg = if s3.ok then 1 else 0 :=
              (hfr₁ okReg (by decide)).trans hst3.hok
            have hqh₁ : x₁.regs qHead = qh + 1 := (hfr₁ qHead (by decide)).trans hst3.hqh
            have hqt₁ : x₁.regs qTail = qh + 1 + q'.length :=
              (hfr₁ qTail (by decide)).trans hst3.hqt
            have hv₁ : x₁.regs vReg = v.val := (hfr₁ vReg (by decide)).trans hv_reg
            have hfit_al_u : Fits w (kAliveAddr G + u.val) :=
              hfit_bound.of_le (by simp only [kAliveAddr_eq, kOutAddr_eq]; omega)
            have hne_al_uv : kAliveAddr G + u.val ≠ kAliveAddr G + v.val := by
              intro h; apply huv; exact Fin.ext (by omega)
            wram_exec [hregs₁.c0, hregs₁.c1, hregs₁.halive, hregs₁.hn, hregs₁.hm,
              hhk₁, hok₁, hqh₁, hqt₁, hv₁, hu₁, hk0']
            refine WP.name fun x₂ hx₂ => ?_
            have hst5 : StateAt G s5 (qh + 1) x₂ :=
              ⟨staticRegs_of_frame hregs₁ (fun r hr => by rw [hx₂]; wram_simp),
               by rw [hx₂]; wram_simp [hhk₁]; rfl,
               by rw [hx₂]; wram_simp [hok₁]; rfl,
               by rw [hx₂]; wram_simp [hqh₁],
               by rw [hx₂]; wram_simp [hqt₁]; rfl,
               hcap5,
               csrAt_of_above (hmem₁ ▸ hst3.hcsr) (fun b hb => by
                 have h1 : b ≠ kAliveAddr G + v.val := by rw [kAliveAddr_eq]; omega
                 have h2 : b ≠ kAliveAddr G + u.val := by rw [kAliveAddr_eq]; omega
                 rw [hx₂]; wram_simp [h1, h2]),
               fun z => by
                 by_cases hzu : z = u
                 · subst hzu; rw [hx₂]; wram_simp [s5, s4, Function.update_self]; simp
                 · have h2 : kAliveAddr G + z.val ≠ kAliveAddr G + u.val := by
                     intro h; apply hzu; exact Fin.ext (by omega)
                   by_cases hzv : z = v
                   · subst hzv; rw [hx₂]; wram_simp [h2, s5, s4, Function.update_of_ne huv.symm,
                       Function.update_self]; simp
                   · have h1 : kAliveAddr G + z.val ≠ kAliveAddr G + v.val := by
                       intro h; apply hzv; exact Fin.ext (by omega)
                     rw [hx₂]; wram_simp [h1, h2, s5, s4, Function.update_of_ne hzu,
                       Function.update_of_ne hzv, hmem₁, hst3.hal z]; rfl,
               fun z => by
                 have h1 : kDegAddr G + z.val ≠ kAliveAddr G + v.val := by
                   rw [kDegAddr_eq, kWtAddr_eq]; omega
                 have h2 : kDegAddr G + z.val ≠ kAliveAddr G + u.val := by
                   rw [kDegAddr_eq, kWtAddr_eq]; omega
                 rw [hx₂]; wram_simp [h1, h2, hmem₁, hst3.hdg z]; rfl,
               fun z => by
                 have h1 : kWtAddr G + z.val ≠ kAliveAddr G + v.val := by
                   rw [kWtAddr_eq]; omega
                 have h2 : kWtAddr G + z.val ≠ kAliveAddr G + u.val := by
                   rw [kWtAddr_eq]; omega
                 rw [hx₂]; wram_simp [h1, h2, hmem₁, hst3.hwt z]; rfl,
               fun z => by
                 have h1 : kInQAddr G + z.val ≠ kAliveAddr G + v.val := by
                   rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
                 have h2 : kInQAddr G + z.val ≠ kAliveAddr G + u.val := by
                   rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
                 rw [hx₂]; wram_simp [h1, h2, hmem₁, hst3.hiq z]; rfl,
               fun i hi => by
                 have h1 : kQAddr G + (qh + 1) + i ≠ kAliveAddr G + v.val := by
                   rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
                 have h2 : kQAddr G + (qh + 1) + i ≠ kAliveAddr G + u.val := by
                   rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
                 rw [hx₂]; wram_simp [h1, h2, hmem₁, hst3.hqu i hi]; rfl⟩
            have hcall := pushAliveNeighborsCode_spec G hfit u s5 (qh + 1)
              (by rw [hx₂]; wram_simp [hu₁]) hdeg_pos5 hdeg_le5 hcap5_call hst5
            obtain ⟨y, hexy, hsty⟩ := hcall
            exact WP.of_execWithin hexy ⟨by rw [hfan_len]; omega, qh + 1, hsty⟩
      · -- No-op branch (`2 ≤ d`)
        have hd1' : s.deg v ≠ 1 := hd1
        have hwstep_eq : wStep G s = s3 := by
          rw [wStep_eq_def]
          simp only [hok_t, hq, hval_t]
          simp only [hw_hi', ↓reduceIte]
          simp only [hd0', hd1', ↓reduceIte]
          simp [hok_t, s3, s2, s1, d, wv0, wv]
        rw [hwstep_eq]
        dsimp only
        simp only [hw_hi', ↓reduceIte]
        simp only [hd0', hd1', ↓reduceIte]
        rw [mainLoopAfter2Code_def]
        wram_exec [hregs.c0, hregs.c1, hregs.hr, hwv_reg, hd_reg, hw_hi, hd0, hd1]
        refine ⟨qh + 1,
          ⟨staticRegs_of_frame hregs (fun r hr => by wram_simp),
           by wram_simp [hst3.hk]; rfl, by wram_simp [hst3.hok]; rfl,
           by wram_simp [hst3.hqh], by wram_simp [hst3.hqt]; rfl,
           hst3.hcap, hst3.hcsr, hst3.hal, hst3.hdg, hst3.hwt, hst3.hiq, hst3.hqu⟩⟩

private theorem mainLoopBody_spec (G : WBDDCSRInstance) {w : ℕ} (hfit : Fits w G.wordBound)
    {s : WState G.n} {qh : ℕ} {x : Data 32} (hs : WInv G s)
    (hactive : s.ok = true ∧ s.queue ≠ []) (hst : StateAt G s qh x) :
    ∃ y qh', ExecWithin w mainLoopBody x y (wStepCharge 50 20 G s) ∧
      StateAt G (wStep G s) qh' y := by
  have hfit_bound : Fits w (12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20) :=
    G.wordBound_eq ▸ hfit
  have hs' := hs
  rcases (WInv_iff G s).mp hs with ⟨hk_le, hdeg_inv, hdeg_le, hwt_le, _, _, _, _⟩
  rcases hactive with ⟨hok_t, hqne⟩
  cases hq : s.queue with
  | nil => exact (hqne hq).elim
  | cons v q' =>
    have hregs := hst.regs
    have hqh_v : x.mem (kQAddr G + qh) = v.val := by
      simpa [hq] using hst.hqu 0 (by simp [hq])
    have hv_lt := v.isLt
    have hal_v := hst.hal v
    have hdg_v := hst.hdg v
    have hwt_v := hst.hwt v
    have hqt_eq : x.regs qTail = qh + (v :: q').length := by rw [hst.hqt, hq]
    have hcap_v : qh + (v :: q').length +
        (∑ u : Fin G.n, if s.alive u then (G.adj u).length else 0) ≤ G.n + G.mDir := by
      simpa [hq] using hst.hcap
    have hfit_q_qh : Fits w (kQAddr G + qh) :=
      hfit_bound.of_le (by
        simp only [List.length_cons] at hcap_v
        simp only [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]
        omega)
    have hfit_al_v : Fits w (kAliveAddr G + v.val) :=
      hfit_bound.of_le (by simp only [kAliveAddr_eq, kOutAddr_eq]; omega)
    suffices hmain : ∃ y, ExecWithin w mainLoopBody x y (wStepCharge 50 20 G s) ∧
        ∃ qh', StateAt G (wStep G s) qh' y from
      let ⟨y, hy, qh', hsty⟩ := hmain
      ⟨y, qh', hy, hsty⟩
    by_cases hval : s.alive v = false
    · have hwstep_eq : wStep G s = { s with queue := q' } := by
        rw [wStep_eq_def]; simp [hok_t, hq, hval]
      have hcharge_eq := wStepCharge_cons_dead 50 20 G s v q' hok_t hq hval
      rw [hwstep_eq, hcharge_eq]
      rw [mainLoopBody_def]
      wram_exec [hregs.c0, hregs.c1, hregs.hq, hregs.halive, hregs.hn, hregs.hm,
        hst.hqh, hqt_eq, hqh_v, hal_v, hval]
      refine ⟨qh + 1,
        ⟨staticRegs_of_frame hregs (fun r hr => by wram_simp),
         by wram_simp [hst.hk], by wram_simp [hst.hok],
         by wram_simp [hst.hqh],
         by wram_simp [hqt_eq]; simp only [List.length_cons]; omega,
         ?_, hst.hcsr, hst.hal, hst.hdg, hst.hwt, hst.hiq, fun i hi => ?_⟩⟩
      · have hq_len : ({ s with queue := q' } : WState G.n).queue.length = q'.length := rfl
        have hal_eq :
            (∑ u : Fin G.n, if ({ s with queue := q' } : WState G.n).alive u then
              (G.adj u).length else 0) =
            ∑ u : Fin G.n, if s.alive u then (G.adj u).length else 0 := rfl
        simp only [List.length_cons] at hcap_v
        omega
      · have hqu' := hst.hqu (i + 1) (by rw [hq]; simp; omega)
        simp only [hq, List.getElem_cons_succ] at hqu'
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hqu'
    · have hval_t : s.alive v = true := Bool.eq_true_of_not_eq_false hval
      set s1 : WState G.n := { s with queue := q' }
      set s2 : WState G.n := { s1 with inQ := Function.update s1.inQ v false }
      set d := s2.deg v
      set wv0 := s2.wt v
      set wv := if d + wv0 < G.r then G.r - d else wv0
      set s3 : WState G.n := { s2 with wt := Function.update s2.wt v wv }
      have hd_le_n : d ≤ G.n := (hdeg_le v).trans (adj_length_le_n G v)
      have hwv0_le : wv0 ≤ G.maxWeight + G.r + G.n := by
        have h1 := hwt_le v
        have h2 := G.weight_le_maxWeight v
        have h3 : ((G.adj v).filter fun u => !s.alive u).length ≤ G.n :=
          (List.length_filter_le _ _).trans (adj_length_le_n G v)
        have hwv0_eq : wv0 = s.wt v := rfl
        omega
      have hcap_s3 : qh + 1 + q'.length +
          (∑ u : Fin G.n, if s.alive u then (G.adj u).length else 0) ≤ G.n + G.mDir := by
        simp only [List.length_cons] at hcap_v; omega
      have hfit_iq_v : Fits w (kInQAddr G + v.val) :=
        hfit_bound.of_le (by
          simp only [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
      have hfit_deg_v : Fits w (kDegAddr G + v.val) :=
        hfit_bound.of_le (by
          simp only [kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
      have hfit_wt_v : Fits w (kWtAddr G + v.val) :=
        hfit_bound.of_le (by simp only [kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
      have hne_iq_wt : kWtAddr G + v.val ≠ kInQAddr G + v.val := by
        rw [kInQAddr_eq, kDegAddr_eq]; omega
      have hne_iq_deg : kDegAddr G + v.val ≠ kInQAddr G + v.val := by
        rw [kInQAddr_eq]; omega
      have htime := wStepCharge_50_20_ge_wordRAM G s v q' hok_t hq hval_t
      rw [mainLoopBody_def]
      wram_exec [hregs.c0, hregs.c1, hregs.hq, hregs.halive, hregs.hinq, hregs.hdeg,
        hregs.hwt, hregs.hr, hregs.hn, hregs.hm, hst.hqh, hqt_eq, hqh_v, hal_v, hdg_v, hwt_v,
        hne_iq_wt, hne_iq_deg, hval_t]
      · have hlt : d + wv0 < G.r := hc
        have hwv_eq : wv = G.r - d := by simp [wv, hlt]
        refine WP.name fun x₀ hx₀ => ?_
        have hst3₀ : StateAt G s3 (qh + 1) x₀ :=
          ⟨staticRegs_of_frame hregs (fun r hr => by rw [hx₀]; wram_simp),
           by rw [hx₀]; wram_simp [hst.hk]; rfl,
           by rw [hx₀]; wram_simp [hst.hok]; rfl,
           by rw [hx₀]; wram_simp [hst.hqh],
           by
             rw [hx₀]; wram_simp [hqt_eq]; simp only [List.length_cons]
             change qh + (q'.length + 1) = qh + 1 + q'.length; omega,
           hcap_s3,
           csrAt_of_above hst.hcsr (fun b hb => by
             have h1 : b ≠ kInQAddr G + v.val := by
               rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
             have h2 : b ≠ kWtAddr G + v.val := by
               rw [kWtAddr_eq, kAliveAddr_eq]; omega
             rw [hx₀]; wram_simp [h1, h2]),
           fun u => by
             have h1 : kAliveAddr G + u.val ≠ kInQAddr G + v.val := by
               rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
             have h2 : kAliveAddr G + u.val ≠ kWtAddr G + v.val := by
               rw [kWtAddr_eq]; omega
             rw [hx₀]; wram_simp [h1, h2]; exact hst.hal u,
           fun u => by
             have h1 : kDegAddr G + u.val ≠ kInQAddr G + v.val := by
               rw [kInQAddr_eq]; omega
             have h2 : kDegAddr G + u.val ≠ kWtAddr G + v.val := by
               rw [kDegAddr_eq]; omega
             rw [hx₀]; wram_simp [h1, h2]; exact hst.hdg u,
           fun u => by
             have h1 : kWtAddr G + u.val ≠ kInQAddr G + v.val := by
               rw [kInQAddr_eq, kDegAddr_eq]; omega
             by_cases huv : u = v
             · subst huv; rw [hx₀]; wram_simp [h1, s3, Function.update_self, hwv_eq]
             · have h2 : kWtAddr G + u.val ≠ kWtAddr G + v.val := by
                 intro h; apply huv; exact Fin.ext (by omega)
               rw [hx₀]; wram_simp [h1, h2, s3, s2, s1, Function.update_of_ne huv, hst.hwt u],
           fun u => by
             have h2 : kInQAddr G + u.val ≠ kWtAddr G + v.val := by
               rw [kInQAddr_eq, kDegAddr_eq]; omega
             by_cases huv : u = v
             · subst huv; rw [hx₀]; wram_simp [h2, s3, s2, Function.update_self]; simp
             · have h1 : kInQAddr G + u.val ≠ kInQAddr G + v.val := by
                 intro h; apply huv; exact Fin.ext (by omega)
               rw [hx₀]; wram_simp [h1, h2, s3, s2, s1, Function.update_of_ne huv, hst.hiq u],
           fun i hi => by
             have h1 : kQAddr G + (qh + 1) + i ≠ kInQAddr G + v.val := by
               rw [kQAddr_eq]; omega
             have h2 : kQAddr G + (qh + 1) + i ≠ kWtAddr G + v.val := by
               rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq]; omega
             have hqu' := hst.hqu (i + 1) (by rw [hq]; simp; omega)
             simp only [hq, List.getElem_cons_succ] at hqu'
             rw [hx₀]; wram_simp [h1, h2]
             simpa [Nat.add_assoc, Nat.add_comm 1 i] using hqu'⟩
        have hcall := mainLoopAfter2_spec G hfit hs' hok_t hq hval_t hcap_s3
          ⟨hst3₀, by rw [hx₀]; wram_simp, by rw [hx₀]; wram_simp; rfl,
           by rw [hx₀]; wram_simp; exact hwv_eq.symm⟩
        obtain ⟨y, qh', hexy, hsty⟩ := hcall
        exact WP.of_execWithin hexy ⟨by dsimp only at htime; omega, qh', hsty⟩
      · have hge : ¬ d + wv0 < G.r := hc
        have hwv_eq : wv = wv0 := by simp [wv, hge]
        refine WP.name fun x₀ hx₀ => ?_
        have hst3₀ : StateAt G s3 (qh + 1) x₀ :=
          ⟨staticRegs_of_frame hregs (fun r hr => by rw [hx₀]; wram_simp),
           by rw [hx₀]; wram_simp [hst.hk]; rfl,
           by rw [hx₀]; wram_simp [hst.hok]; rfl,
           by rw [hx₀]; wram_simp [hst.hqh],
           by
             rw [hx₀]; wram_simp [hqt_eq]; simp only [List.length_cons]
             change qh + (q'.length + 1) = qh + 1 + q'.length; omega,
           hcap_s3,
           csrAt_of_above hst.hcsr (fun b hb => by
             have h1 : b ≠ kInQAddr G + v.val := by
               rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
             rw [hx₀]; wram_simp [h1]),
           fun u => by
             have h1 : kAliveAddr G + u.val ≠ kInQAddr G + v.val := by
               rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
             rw [hx₀]; wram_simp [h1]; exact hst.hal u,
           fun u => by
             have h1 : kDegAddr G + u.val ≠ kInQAddr G + v.val := by
               rw [kInQAddr_eq]; omega
             rw [hx₀]; wram_simp [h1]; exact hst.hdg u,
           fun u => by
             have h1 : kWtAddr G + u.val ≠ kInQAddr G + v.val := by
               rw [kInQAddr_eq, kDegAddr_eq]; omega
             by_cases huv : u = v
             · subst huv
               rw [hx₀]
               wram_simp [h1, s3, s2, s1, Function.update_self, hwv_eq, wv0, hst.hwt u]
             · rw [hx₀]; wram_simp [h1, s3, s2, s1, Function.update_of_ne huv, hst.hwt u],
           fun u => by
             by_cases huv : u = v
             · subst huv; rw [hx₀]; wram_simp [s3, s2, Function.update_self]; simp
             · have h1 : kInQAddr G + u.val ≠ kInQAddr G + v.val := by
                 intro h; apply huv; exact Fin.ext (by omega)
               rw [hx₀]; wram_simp [h1, s3, s2, s1, Function.update_of_ne huv, hst.hiq u],
           fun i hi => by
             have h1 : kQAddr G + (qh + 1) + i ≠ kInQAddr G + v.val := by
               rw [kQAddr_eq]; omega
             have hqu' := hst.hqu (i + 1) (by rw [hq]; simp; omega)
             simp only [hq, List.getElem_cons_succ] at hqu'
             rw [hx₀]; wram_simp [h1]
             simpa [Nat.add_assoc, Nat.add_comm 1 i] using hqu'⟩
        have hcall := mainLoopAfter2_spec G hfit hs' hok_t hq hval_t hcap_s3
          ⟨hst3₀, by rw [hx₀]; wram_simp, by rw [hx₀]; wram_simp; rfl,
           by rw [hx₀]; wram_simp; exact hwv_eq.symm⟩
        obtain ⟨y, qh', hexy, hsty⟩ := hcall
        exact WP.of_execWithin hexy ⟨by dsimp only at htime; omega, qh', hsty⟩

private theorem mainLoopCode_spec_aux (G : WBDDCSRInstance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∀ (cap : ℕ) (s : WState G.n) (qh : ℕ) (x : Data 32),
      wQueueCap G s ≤ cap →
      WInv G s →
      (s.ok = false → s.queue = []) →
      StateAt G s qh x →
      ∃ y qh' s',
        ExecWithin w mainLoopCode x y (wPotential 52 72 G s + 2) ∧
        WInv G s' ∧
        (s'.ok = false ∨ s'.queue = []) ∧
        s' = (wStep G)^[cap] s ∧
        StateAt G s' qh' y := by
  intro cap
  induction cap with
  | zero =>
    intro s qh x hcap hs hs_ok hst
    have hq_nil : s.queue = [] := wQueueCap_eq_zero_queue (Nat.le_zero.mp hcap)
    have hcond : ¬ Cond.Holds (.lt qHead qTail) x := by
      simp only [Cond.holds_lt, hst.hqh, hst.hqt, hq_nil, List.length_nil, add_zero,
        lt_self_iff_false, not_false_eq_true]
    rw [mainLoopCode_def]
    refine ⟨x, qh, s, (ExecWithin.loop_exit hcond).mono (by omega), hs, Or.inr hq_nil, rfl, hst⟩
  | succ cap ih =>
    intro s qh x hcap hs hs_ok hst
    by_cases hq_nil : s.queue = []
    · have hcond : ¬ Cond.Holds (.lt qHead qTail) x := by
        simp only [Cond.holds_lt, hst.hqh, hst.hqt, hq_nil, List.length_nil, add_zero,
          lt_self_iff_false, not_false_eq_true]
      rw [mainLoopCode_def]
      refine ⟨x, qh, s, (ExecWithin.loop_exit hcond).mono (by omega), hs, Or.inr hq_nil,
        (wStep_iterate_fix G s (Or.inr hq_nil) (cap + 1)).symm, hst⟩
    · have hsok_t : s.ok = true := by
        by_contra h
        exact hq_nil (hs_ok (Bool.eq_false_of_not_eq_true h))
      have hactive : s.ok = true ∧ s.queue ≠ [] := ⟨hsok_t, hq_nil⟩
      have hq_pos : 0 < s.queue.length := List.length_pos_of_ne_nil hq_nil
      have hcond : Cond.Holds (.lt qHead qTail) x := by
        simp only [Cond.holds_lt, hst.hqh, hst.hqt]
        omega
      obtain ⟨x₁, qh₁, hex₁, hst₁⟩ := mainLoopBody_spec G hfit hs hactive hst
      have hcap₁ : wQueueCap G (wStep G s) ≤ cap := by
        have hle := wStep_queueCap_le G hs
        simp only [hsok_t, hq_nil, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hle
        omega
      have hs₁ := wStep_inv G hs
      have hs₁_ok := wStep_ok_false_queue G s hs_ok
      obtain ⟨y, qh', s', hex₂, hs', hterm', hiter', hsty⟩ :=
        ih (wStep G s) qh₁ x₁ hcap₁ hs₁ hs₁_ok hst₁
      have hpot := wStep_potential (K_pop := 50) (K_edge := 20) (C_pop := 52) (C_edge := 72)
        (by decide) (by decide) G hs hactive
      rw [mainLoopCode_def]
      rw [mainLoopCode_def] at hex₂
      refine ⟨y, qh', s', (ExecWithin.loop_iter hcond hex₁ hex₂).mono (by omega),
        hs', hterm', ?_, hsty⟩
      rw [hiter', ← Function.iterate_succ_apply]

private theorem finishCode_spec (G : WBDDCSRInstance) {w : ℕ} (hfit : Fits w G.wordBound)
    {s : WState G.n} {qh : ℕ} {x : Data 32} (hs : WInv G s) (hst : StateAt G s qh x) :
    ∃ y, ExecWithin w finishCode x y 7 ∧
      outputList y.mem (y.regs outB) = wbddDegOutput G s ∧
      Fits w (y.regs outB + (wbddDegOutput G s).length) := by
  have hfit_bound : Fits w (12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20) :=
    G.wordBound_eq ▸ hfit
  have hfit_2n : Fits w (2 * G.n) := hfit_bound.of_le (by omega)
  have hfit_2n2 : Fits w (2 * G.n + 2) := hfit_bound.of_le (by omega)
  have hfit_out0 : Fits w (kOutAddr G) :=
    hfit_bound.of_le (by simp only [kOutAddr_eq]; omega)
  have hfit_out1 : Fits w (kOutAddr G + 1) :=
    hfit_bound.of_le (by simp only [kOutAddr_eq]; omega)
  have hfit_out2 : Fits w (kOutAddr G + 2) :=
    hfit_bound.of_le (by simp only [kOutAddr_eq]; omega)
  have hregs := hst.regs
  have hk_le : s.k ≤ G.k := ((WInv_iff G s).mp hs).1
  have hlen : (wbddDegOutput G s).length = 2 * G.n + 2 := by
    rw [wbddDegOutput_eq]
    simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange]
    omega
  rw [finishCode_def]
  wram_exec [hregs.c1, hregs.c2, hregs.hn, hregs.hout, hregs.hm, hst.hok, hst.hk]
  refine ⟨?_, hfit.of_le
    (by rw [hlen, WBDDCSRInstance.wordBound_eq]; wram_simp [hregs.hout]; rw [kOutAddr_eq]; omega)⟩
  rw [outputList_eq_iff]
  refine ⟨?_, ?_⟩
  · wram_simp [hregs.hout, hlen]
  · wram_simp [hregs.hout]
    intro ⟨i, hi⟩
    dsimp only [Block.read, Block.length] at hi ⊢
    rw [hlen] at hi
    rcases i with _ | i
    · simp only [add_zero]
      rw [Function.update_of_ne (by omega), Function.update_self]
      simp [wbddDegOutput_eq]
    · rcases i with _ | i
      · simp only [Nat.zero_add]
        rw [Function.update_self]
        simp [wbddDegOutput_eq]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        by_cases hin : i < G.n
        · have heq : kOutAddr G + 1 + (i + 1 + 1) = kAliveAddr G + i := by
            rw [kAliveAddr_eq]; omega
          have hal_i := hst.hal ⟨i, hin⟩
          dsimp only at hal_i
          rw [heq, hal_i]
          simp [wbddDegOutput_eq, hin]
        · have heq : kOutAddr G + 1 + (i + 1 + 1) = kWtAddr G + (i - G.n) := by
            rw [kWtAddr_eq, kAliveAddr_eq]; omega
          have hi2 : i - G.n < G.n := by omega
          have hwt_i := hst.hwt ⟨i - G.n, hi2⟩
          dsimp only at hwt_i
          rw [heq, hwt_i]
          simp only [wbddDegOutput_eq, Fin.getElem_fin, List.getElem_cons_succ]
          rw [List.getElem_append_right (by simp; omega)]
          simp

/-! ### Main Word-RAM runtime and Lemma 16 correctness theorems -/

/-- `wbddDegCode` terminates on `Data.init G.encode` within `210 * (G.n + G.m) + 40`
Word-RAM instructions (`O(n + m)`), outputting `wbddDegResult G` at register `outB`. -/
theorem wbddDegCode_spec (G : WBDDCSRInstance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ y, ExecWithin w wbddDegCode (Data.init G.encode) y (210 * (G.n + G.m) + 40) ∧
      outputList y.mem (y.regs outB) = wbddDegResult G ∧
      Fits w (y.regs outB + (wbddDegResult G).length) := by
  obtain ⟨x₁, hex₁, hst₁⟩ := initCode_spec G hfit
  have hcap_init : wQueueCap G (wInit G) ≤ G.n + G.mDir := (wInit_queueCap G).le
  have hs_init := wInit_inv G
  have hs_init_ok : (wInit G).ok = false → (wInit G).queue = [] := fun h => by
    rw [wInit_ok] at h; cases h
  obtain ⟨x₂, qh₂, s₂, hex₂, hs₂, _, hiter₂, hst₂⟩ :=
    mainLoopCode_spec_aux G hfit (G.n + G.mDir) (wInit G) 0 x₁ hcap_init hs_init hs_init_ok hst₁
  have hs₂_eq : s₂ = wbddDegTermState G := by rw [wbddDegTermState_eq]; exact hiter₂
  subst hs₂_eq
  obtain ⟨y, hexy, hout, hfit_out⟩ := finishCode_spec G hfit hs₂ hst₂
  have hpot_init : wPotential 52 72 G (wInit G) + 2 = 176 * G.n + 72 * G.mDir + 2 := by
    rw [wInit_potential]
  have hm := G.mDir_eq_two_mul_m
  rw [wbddDegCode_def]
  refine ⟨y, (hex₁.seq (hex₂.seq hexy)).mono ?_, hout, hfit_out⟩
  rw [hpot_init]
  omega

/-- Uniform `O(n + m)` list computation witness for `wbddDegProgram`. -/
theorem computesListInTime_wbddDegProgram :
    wbddDegProgram.ComputesListInTime
      (fun _ (G : WBDDCSRInstance) => G.encode)
      (fun G _ => 210 * (G.n + G.m + 1))
      (fun G w => Fits w G.wordBound) wbddDegResult := by
  have hprog : wbddDegProgram.ComputesListInTime
      (fun _ (G : WBDDCSRInstance) => G.encode)
      (fun G _ => (210 * (G.n + G.m) + 40) + 1)
      (fun G w => Fits w G.wordBound) wbddDegResult := by
    rw [wbddDegProgram_def]
    exact Code.computesListInTime_program wbddDegCode outB fun G w hfit _ =>
      wbddDegCode_spec G hfit
  exact hprog.mono (fun G _ => by omega) (fun _ _ h => h)

/-- **Lemma 16 (`lm:wbdd_deg_rules`, `main.tex:808–839`)**, literal `O(n + m)` Word-RAM version:
Rules 2–5 can be applied exhaustively by a fixed `rand`-free, width-oblivious Word-RAM program
`wbddDegProgram` in at most `210 * (n + m + 1)` instructions at every fitting word width, producing
an equivalent reduced instance with `k' ≤ k`, `fesNum(G') ≤ fesNum(G)`, and every alive vertex
satisfying `r ≤ deg'(v) + w'(v)`, `w'(v) ≤ r`, and `2 ≤ deg'(v)`. -/
theorem lemma_wbdd_deg_rules_wordRAM :
    wbddDegProgram.ComputesListInTime
      (fun _ (G : WBDDCSRInstance) => G.encode)
      (fun G _ => 210 * (G.n + G.m + 1))
      (fun G w => Fits w G.wordBound) wbddDegResult ∧
    ¬ wbddDegProgram.ReadsWidth ∧
    wbddDegProgram.IsRandFree ∧
    ∀ G : WBDDCSRInstance,
      let s := wbddDegTermState G
      let G' := G.toSimpleGraph.induce {v : Fin G.n | s.alive v = true}
      s.k ≤ G.k ∧
      ((s.ok = true ∧ HasWBDDSolution G' G.r s.k (fun v => s.wt v.1)) ↔
        HasWBDDSolution G.toSimpleGraph G.r G.k G.weights) ∧
      (s.ok = true →
        ∀ v : {x : Fin G.n // s.alive x = true},
          G.r ≤ G'.degree v + s.wt v.1 ∧ s.wt v.1 ≤ G.r ∧ 2 ≤ G'.degree v) ∧
      SimpleGraph.fesNum G' ≤ SimpleGraph.fesNum G.toSimpleGraph := by
  refine ⟨computesListInTime_wbddDegProgram, not_readsWidth_wbddDegProgram,
    isRandFree_wbddDegProgram, fun G => ?_⟩
  have hcap_init : wQueueCap G (wInit G) ≤ G.n + G.mDir := (wInit_queueCap G).le
  have hs_init := wInit_inv G
  have hs_init_ok : (wInit G).ok = false → (wInit G).queue = [] := fun h => by
    rw [wInit_ok] at h; cases h
  have hterm : ∀ (cap : ℕ) (s : WState G.n),
      wQueueCap G s ≤ cap → WInv G s → (s.ok = false → s.queue = []) →
      WInv G ((wStep G)^[cap] s) ∧
        (((wStep G)^[cap] s).ok = false ∨ ((wStep G)^[cap] s).queue = []) := by
    intro cap
    induction cap with
    | zero =>
      intro s hcap hs _
      exact ⟨hs, Or.inr (wQueueCap_eq_zero_queue (Nat.le_zero.mp hcap))⟩
    | succ cap ih =>
      intro s hcap hs hs_ok
      by_cases hq_nil : s.queue = []
      · rw [wStep_iterate_fix G s (Or.inr hq_nil)]
        exact ⟨hs, Or.inr hq_nil⟩
      · have hsok_t : s.ok = true := by
          by_contra h
          exact hq_nil (hs_ok (Bool.eq_false_of_not_eq_true h))
        have hle := wStep_queueCap_le G hs
        simp only [hsok_t, hq_nil, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hle
        rw [Function.iterate_succ_apply]
        exact ih (wStep G s) (by omega) (wStep_inv G hs) (wStep_ok_false_queue G s hs_ok)
  obtain ⟨hs_term, hterm_cond⟩ := hterm (G.n + G.mDir) (wInit G) hcap_init hs_init hs_init_ok
  rw [← wbddDegTermState_eq] at hs_term hterm_cond
  exact wInv_terminal G hs_term hterm_cond

/-- Bridge of `lemma_wbdd_deg_rules_wordRAM` to arbitrary `WBDDInstance` inputs via
`WBDDCSRInstance.ofWBDDInstance`, preserving vertex count, edge count, feedback edge number,
and `WBDD` solution equivalence. -/
theorem lemma_wbdd_deg_rules_ofWBDDInstance (x : WBDDInstance) :
    let G := WBDDCSRInstance.ofWBDDInstance x
    let s := wbddDegTermState G
    let G' := G.toSimpleGraph.induce {v : Fin G.n | s.alive v = true}
    G.n = x.graph.distinctVertices.length ∧
    G.m = x.graph.induced.edgeFinset.card ∧
    s.k ≤ x.k ∧
    ((s.ok = true ∧ HasWBDDSolution G' x.r s.k (fun v => s.wt v.1)) ↔ x ∈ WBDD) ∧
    (s.ok = true →
      ∀ v : {u : Fin G.n // s.alive u = true},
        x.r ≤ G'.degree v + s.wt v.1 ∧ s.wt v.1 ≤ x.r ∧ 2 ≤ G'.degree v) ∧
    SimpleGraph.fesNum G' ≤ graphFEN x.graph := by
  dsimp only
  obtain ⟨hn, hm, hfen, hsol⟩ := WBDDCSRInstance.ofWBDDInstance_spec x
  obtain ⟨_, _, _, hall⟩ := lemma_wbdd_deg_rules_wordRAM
  obtain ⟨hk, hiff, hred, hfen'⟩ := hall (WBDDCSRInstance.ofWBDDInstance x)
  rw [WBDDCSRInstance.ofWBDDInstance_k] at hk
  rw [WBDDCSRInstance.ofWBDDInstance_r] at hred
  have hiff' := hiff.trans hsol
  rw [WBDDCSRInstance.ofWBDDInstance_r] at hiff'
  rw [← mem_WBDD_iff] at hiff'
  exact ⟨hn, hm, hk, hiff', hred, hfen'.trans hfen.le⟩

end Papers.arxiv_2308_00501
