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

public import Papers.arxiv_2303_07290.DisjointSweepBfs
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Full Sweeping Correctness, Claim 4.3, and Modular Corollary 4.11

Completes the outer-round correctness and amortized `O(m + 1)` complexity analysis of `sweepProg`
on top of `DisjointSweepBfs.lean`, proving:

* `sweepProg_spec`: exact return value `sweepLenFlow G hst hlam hF = k_max`, exact layer decoding
  for all `i < ℓ`, and `memoryCost ≤ 31 * m + 9`.
* `claim_4_3_sweepingAlgoComplexity` (**Claim 4.3**, `main.tex:899-901`): uniform `Basis.exact`
  Word-RAM solver for `STPathGraph` running in `O(m + 1)` (and `O((m + 1) * log (n + 2))`)
  instructions and returning `k_max` pairwise disjoint minimum `s`–`t` cuts satisfying Properties
  (i)–(iv) of Lemma 4.5.
* `corollary_4_11_disjointGeneral_of_maxFlow` (modular **Corollary 4.11**, `main.tex:1040-1042`):
  composes any `Basis.exact` unit-capacity max-flow `Memory.Prog` running in `T_flow` operations
  with `sweepProg` in `O(T_flow + m + 1)` Word-RAM instructions.

## Main definitions

* `Papers.arxiv_2303_07290.sweepComposedBody`, `sweepComposedProg`: modular composition of a
  unit-capacity max-flow `Memory.Prog` with `sweepProg`.

## Main results

* `Papers.arxiv_2303_07290.sweepProg_spec`: exact functional correctness and `≤ 31 * m + 9`
  amortized memory-operation bound for `sweepProg`.
* `Papers.arxiv_2303_07290.claim_4_3_sweepingAlgoComplexity`: Claim 4.3 (`main.tex:899-901`).
* `Papers.arxiv_2303_07290.corollary_4_11_disjointGeneral_of_maxFlow`: modular Corollary 4.11
  (`main.tex:1040-1042`).
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write runClient_allocDirty

/-! ### Part 1: Candidate-Arc Advance Loop, Outer Round, and `sweepProg_spec` -/

private structure SweepCandInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : SweepCtx) (F : Finset (Fin n × Fin n))
    (round qH qT cH cT : ℕ) (mem : ℕ → ℕ) : Prop where
  hround : 1 ≤ round
  core : SweepMemCore G s t c F (round + 1) qT cT mem
  hqH_le : qH ≤ qT
  hcH_le : cH ≤ cT
  hqH_iff : ∀ u : Fin n, u ∈ sweepVertSetFlow G F s (round - 1) ↔
    ∃ k < qH, mem (c.qBase + k) = u.1
  hpopped : ∀ k (hk : k < qH), ∀ v : Fin n,
    resRelFlow G F ⟨mem (c.qBase + k), core.hq_lt k (by omega)⟩ v → 0 < mem (c.layerBase + v.1)
  hcand_iff : ∀ e : Fin (arcSet G).card,
    (∃ k < cT, mem (c.candBase + k) = e.1) ↔
      (core.hcsr.arcAt e ∈ F ∧ ∃ k < qH, mem (c.qBase + k) = (core.hcsr.arcAt e).1.1)
  hcand_done : ∀ k < cH, ∀ (he : mem (c.candBase + k) < (arcSet G).card),
    0 < mem (c.layerBase + (core.hcsr.arcAt ⟨mem (c.candBase + k), he⟩).2.1)

private theorem sweepCandStep_preserves {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} (hcm : SweepCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    (hF_sub : F ⊆ arcSet G) {round qH qT cH cT : ℕ} {st : Memory.State}
    (inv : SweepCandInv G s t c F round qH qT cH cT st.mem) (hcH_lt : cH < cT) :
    let d := ((c, (round, cT)), (cH, qT))
    let res := (Memory.spec 0).clientResult st (sweepCandStep d)
    let st' := (Memory.spec 0).clientState st (sweepCandStep d)
    res.1 = cH + 1 ∧ qT ≤ res.2 ∧
    SweepCandInv G s t c F round qH res.2 (cH + 1) cT st'.mem ∧
    (∀ k < qT, st'.mem (c.qBase + k) = st.mem (c.qBase + k)) := by
  dsimp only
  set m := (arcSet G).card
  set e := st.mem (c.candBase + cH)
  have hem : e < m := inv.core.hcand_lt cH hcH_lt
  have hdst_lt : st.mem (csrArcDstBase n m + e) < n := (inv.core.hcsr.harc_lt e hem).2
  set v : Fin n := ⟨st.mem (csrArcDstBase n m + e), hdst_lt⟩
  obtain ⟨he_inF, k_u, hk_u, hqk_u⟩ := (inv.hcand_iff ⟨e, hem⟩).mp ⟨cH, hcH_lt, rfl⟩
  have hu_in : (inv.core.hcsr.arcAt ⟨e, hem⟩).1 ∈ sweepVertSetFlow G F s (round - 1) :=
    (inv.hqH_iff _).mpr ⟨k_u, hk_u, hqk_u⟩
  have hv_in : v ∈ sweepVertSetFlow G F s round := by
    have hprev_eq : (round + 1) - 1 = round := Nat.add_sub_cancel _ _
    rw [← hprev_eq, ← resClosureFlow_sweepSeedSet hF_sub s (by omega)]
    refine subset_resClosureFlow G F _ ?_
    have hr2 : round + 1 = (round - 1) + 2 := by have := inv.hround; omega
    rw [hr2, sweepSeedSet_succ_succ]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨inv.core.hcsr.arcAt ⟨e, hem⟩, Finset.mem_filter.mpr ⟨he_inF, hu_in⟩, rfl⟩)
  have hm : c.m = m := hcm.hm
  obtain ⟨hev_new, hev_seen⟩ :=
    sweepCandStep_eval (c := c) (r := round) (cE := cT) (cH := cH) (qT := qT) (st := st)
      (by rw [hm]; exact hem) (by rw [hcm.hn, hm]; exact hdst_lt)
  rw [hcm.hn, hm] at hev_new hev_seen
  by_cases hlv0 : st.mem (c.layerBase + st.mem (csrArcDstBase n m + e)) = 0
  · have hqT_lt : qT < n := inv.core.qT_lt_of_unmarked (v := v) hlv0
    obtain ⟨hres_s, hst_s⟩ := hev_new hlv0 hqT_lt
    rw [hres_s, hst_s]
    dsimp only
    obtain ⟨core', _, harc_eq, hq_old, _, hcand_old, hlay_eq, hlay_pres⟩ :=
      inv.core.push_vertex hcm (v := v) hlv0 hv_in (deg_pos_of_arcDst hcm inv.core.hcsr hem)
    refine ⟨rfl, Nat.le_succ _, ?_, hq_old⟩
    refine
      { hround := inv.hround
        core := core'
        hqH_le := by have := inv.hqH_le; omega
        hcH_le := by omega
        hqH_iff := fun u => by
          rw [inv.hqH_iff u]
          exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, (hq_old k (by have := inv.hqH_le; omega)).trans h⟩,
            fun ⟨k, hk, h⟩ => ⟨k, hk, (hq_old k (by have := inv.hqH_le; omega)).symm.trans h⟩⟩
        hpopped := fun k hk w hr => by
          have hqk := hq_old k (by have := inv.hqH_le; omega)
          have hpos := inv.hpopped k hk w (by convert hr using 1; exact Fin.ext hqk.symm)
          rw [hlay_pres w hpos]; exact hpos
        hcand_iff := fun idx => by
          rw [harc_eq idx]
          have hiff := inv.hcand_iff idx
          constructor
          · rintro ⟨k, hk, heq⟩
            rw [hcand_old k hk] at heq
            obtain ⟨hF, j, hj, hqj⟩ := hiff.mp ⟨k, hk, heq⟩
            exact ⟨hF, j, hj, (hq_old j (by have := inv.hqH_le; omega)).trans hqj⟩
          · rintro ⟨hF, j, hj, hqj⟩
            rw [hq_old j (by have := inv.hqH_le; omega)] at hqj
            obtain ⟨k, hk, heq⟩ := hiff.mpr ⟨hF, j, hj, hqj⟩
            exact ⟨k, hk, (hcand_old k hk).trans heq⟩
        hcand_done := fun k hk he' => by
          have hck := hcand_old k (by omega)
          have he'' : st.mem (c.candBase + k) < m := hck ▸ he'
          have hdst_eq : (core'.hcsr.arcAt ⟨_, he'⟩).2 =
              (inv.core.hcsr.arcAt ⟨st.mem (c.candBase + k), he''⟩).2 := by
            rw [harc_eq]; congr 2; exact Fin.ext hck
          rw [hdst_eq]
          by_cases hkl : k < cH
          · have hpos := inv.hcand_done k hkl he''
            rw [hlay_pres _ hpos]; exact hpos
          · have hk' : k = cH := by omega
            subst hk'
            have hv_eq : (inv.core.hcsr.arcAt ⟨st.mem (c.candBase + k), he''⟩).2 = v := rfl
            rw [hv_eq, hlay_eq v, ite_eq_left rfl]; omega }
  · have hv_pos : 0 < st.mem (c.layerBase + v.1) := Nat.pos_of_ne_zero hlv0
    obtain ⟨hres_s, hst_s⟩ := hev_seen hlv0
    rw [hres_s, hst_s]
    dsimp only
    refine ⟨rfl, le_rfl, ?_, fun _ _ => rfl⟩
    refine
      { inv with
        hcH_le := by omega
        hcand_done := fun k hk he' => by
          by_cases hkl : k < cH
          · exact inv.hcand_done k hkl he'
          · have hk' : k = cH := by omega
            subst hk'; exact hv_pos }

private theorem sweepOuterStep_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) (hlam : 0 < minCutSize G s t) {c : SweepCtx}
    (hcm : SweepCtxMatch G s t c) {F : Finset (Fin n × Fin n)} (hF : IsMaxUnitFlow G s t F)
    {round qH qT cH cT : ℕ} {st : Memory.State}
    (inv : SweepBfsInv G s t c F round qH qT cH cT st.mem) (hqH_lt : qH < qT)
    (hr_le : round ≤ sweepLenFlow G hst hlam hF + 1) :
    let d := (c, ((round, 1), ((qH, qT), (cH, cT))))
    let res := (Memory.spec 0).clientResult st (sweepOuterStep d)
    let st' := (Memory.spec 0).clientState st (sweepOuterStep d)
    memoryCost (sweepOuterStep d) st + sweepPot c res.2.1.1 res.2.2.1 st'.mem ≤
      sweepPot c qH cH st.mem ∧
    (if round ≤ sweepLenFlow G hst hlam hF then
      res.1.1 = round + 1 ∧ res.1.2 = 1 ∧ res.2.1.1 < res.2.1.2 ∧
      SweepBfsInv G s t c F (round + 1) res.2.1.1 res.2.1.2 res.2.2.1 res.2.2.2 st'.mem
    else
      res.1.1 = round ∧ res.1.2 = 0 ∧
      ∀ i < sweepLenFlow G hst hlam hF, ∀ v : Fin n,
        v ∈ sweepVertSetFlow G F s i ↔
          (0 < st'.mem (c.layerBase + v.1) ∧ st'.mem (c.layerBase + v.1) ≤ i + 1)) := by
  have hF_sub : F ⊆ arcSet G := hF.isUnitFlow.subset_arcSet
  set bfs := boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep (c, round) c.n (qH, (qT, cT))
  set r1 := (Memory.spec 0).clientResult st bfs
  set st1 := (Memory.spec 0).clientState st bfs
  obtain ⟨hq_eq, hinv1, hmarked1, hcost1⟩ := sweepBfsLoop_spec hcm hF_sub inv hqH_lt
  change r1.1 = r1.2.1 at hq_eq
  change SweepBfsInv G s t c F round r1.1 r1.2.1 cH r1.2.2 st1.mem at hinv1
  change ∀ v : Fin n, 0 < st1.mem (c.layerBase + v.1) ↔
    v ∈ sweepVertSetFlow G F s (round - 1) at hmarked1
  change memoryCost bfs st + 2 + sweepPot c r1.1 cH st1.mem ≤ sweepPot c qH cH st.mem at hcost1
  obtain ⟨hcost_outer_head, houter_adv, houter_stop⟩ :=
    sweepOuterStep_eval (c := c) (r := round) (act := 1)
      (qH := qH) (qT := qT) (cH := cH) (cT := cT) (st := st)
  change memoryCost (sweepOuterStep (c, ((round, 1), ((qH, qT), (cH, cT))))) st =
    1 + memoryCost bfs st + 1 +
      (if st1.mem (c.layerBase + c.t) = 0 ∧ round < c.n then
        memoryCost (sweepCandLoop ((c, (round, r1.2.2)), (cH, r1.2.1))) st1
      else 0) at hcost_outer_head
  by_cases hlt_len : round ≤ sweepLenFlow G hst hlam hF
  · have ht_not : t ∉ sweepVertSetFlow G F s (round - 1) :=
      target_not_mem_sweepVertSetFlow_of_lt G hst hlam hF (by have := inv.core.hcap; omega)
    have hlt0 : st1.mem (c.layerBase + c.t) = 0 := by
      rw [hcm.ht]; by_contra hne
      exact ht_not ((hmarked1 t).mp (Nat.pos_of_ne_zero hne))
    have hr_lt_n : round < c.n := by
      rw [hcm.hn]; have := sweepLenFlow_lt_card hst hlam hF; omega
    have hcand0 : SweepCandInv G s t c F round r1.1 r1.2.1 cH r1.2.2 st1.mem :=
      { hround := hinv1.core.hcap
        core :=
          { hinv1.core with
            hcap := by omega
            hlayer_le := fun v => (hinv1.core.hlayer_le v).trans (Nat.le_succ _)
            hprev := fun i hi v => by
              by_cases hil : i + 1 < round
              · exact hinv1.core.hprev i hil v
              · have hi_eq : i = round - 1 := by have := hinv1.core.hcap; omega
                subst hi_eq
                rw [← hmarked1 v]
                exact ⟨fun hpos => ⟨hpos, by
                  have h1 := hinv1.core.hlayer_le v; have h2 := hinv1.core.hcap; omega⟩,
                  fun h => h.1⟩
            hmarked_sub := fun v hv => by
              have h1 := hinv1.core.hmarked_sub v hv
              have hle : round - 1 ≤ round := Nat.sub_le _ _
              simpa [Nat.add_sub_cancel] using sweepVertSetFlow_mono G F s hle h1 }
        hqH_le := hinv1.hqH_le
        hcH_le := hinv1.hcH_le
        hqH_iff := fun u => by rw [← hmarked1 u, hinv1.core.hq_iff u, hq_eq]
        hpopped := hinv1.hpopped
        hcand_iff := hinv1.hcand_iff
        hcand_done := hinv1.hcand_done }
    set candProg := sweepCandLoop ((c, (round, r1.2.2)), (cH, r1.2.1))
    set r2 := (Memory.spec 0).clientResult st1 candProg
    set st2 := (Memory.spec 0).clientState st1 candProg
    have hcand_exit : r2.1 = r1.2.2 ∧ r1.2.1 ≤ r2.2 ∧
        SweepCandInv G s t c F round r1.1 r2.2 r1.2.2 r1.2.2 st2.mem ∧
        (∀ k < r1.2.1, st2.mem (c.qBase + k) = st1.mem (c.qBase + k)) := by
      have hrun := boundedWhile_range_exit Prod.fst (fun p : SweepCtx × (ℕ × ℕ) => p.2.2)
        sweepCandStep (c, (round, r1.2.2))
        (fun a s' => SweepCandInv G s t c F round r1.1 a.2 a.1 r1.2.2 s'.mem ∧
          r1.2.1 ≤ a.2 ∧ ∀ k < r1.2.1, s'.mem (c.qBase + k) = st1.mem (c.qBase + k))
        (fun a s' ⟨ha_inv, hqT_a, hq_pres⟩ hlt => by
          rcases a with ⟨c0, q0⟩
          obtain ⟨hinc, hq_le, ha', hq_p⟩ := sweepCandStep_preserves hcm hF_sub ha_inv hlt
          exact ⟨hinc, hinc ▸ ha', hqT_a.trans hq_le,
            fun k hk => (hq_p k (by omega)).trans (hq_pres k hk)⟩)
        r1.2.2 (cH, r1.2.1) st1 ⟨hcand0, le_rfl, fun _ _ => rfl⟩ (Nat.sub_le r1.2.2 cH)
      have hcond : cH ≤ r1.2.2 ∧ r1.2.2 ≤ c.m := ⟨hinv1.hcH_le, hcm.hm ▸ hinv1.core.hcT_le⟩
      have hres_eq : r2 = (Memory.spec 0).clientResult st1
          (boundedWhile (fun d x => x.1 < d.2.2) sweepCandStep (c, (round, r1.2.2)) r1.2.2
            (cH, r1.2.1)) := by
        dsimp only [r2, candProg]; rw [sweepCandLoop_of_bounds hcond]
      have hst_eq : st2 = (Memory.spec 0).clientState st1
          (boundedWhile (fun d x => x.1 < d.2.2) sweepCandStep (c, (round, r1.2.2)) r1.2.2
            (cH, r1.2.1)) := by
        dsimp only [st2, candProg]; rw [sweepCandLoop_of_bounds hcond]
      rw [hres_eq, hst_eq]
      have heq := le_antisymm hrun.2.1.hcH_le (Nat.le_of_not_lt hrun.1)
      have hfin := hrun.2.1
      rw [heq] at hfin
      exact ⟨heq, hrun.2.2.1, hfin, hrun.2.2.2⟩
    obtain ⟨hc_end, _, hcand_end, hq_pres2⟩ := hcand_exit
    have hseed_next : ∀ v : Fin n, v ∈ sweepSeedSet G F s (round + 1) →
        0 < st2.mem (c.layerBase + v.1) := by
      intro v hv
      have hr2 : round + 1 = (round - 1) + 2 := by have := inv.core.hcap; omega
      rw [hr2, sweepSeedSet_succ_succ] at hv
      rcases Finset.mem_union.mp hv with hv_prev | hv_img
      · exact ((hcand_end.core.hprev (round - 1) (by have := inv.core.hcap; omega) v).mp hv_prev).1
      · obtain ⟨⟨u, w⟩, huw, rfl⟩ := Finset.mem_image.mp hv_img
        obtain ⟨huw_F, hu_in⟩ := Finset.mem_filter.mp huw
        have hadj : G.Adj u w := mem_arcSet.mp (hF_sub huw_F)
        obtain ⟨idx, hidx, hsrc, hdst⟩ := hcand_end.core.hcsr.harc_surj u w hadj
        have harc_uw : hcand_end.core.hcsr.arcAt ⟨idx, hidx⟩ = (u, w) :=
          Prod.ext (Fin.ext hsrc) (Fin.ext hdst)
        obtain ⟨k_u, hk_u, hqk_u⟩ := (hcand_end.hqH_iff u).mp hu_in
        obtain ⟨k_c, hk_c, hck⟩ := (hcand_end.hcand_iff ⟨idx, hidx⟩).mpr
          ⟨harc_uw ▸ huw_F, k_u, hk_u, by rw [harc_uw]; exact hqk_u⟩
        have he' : st2.mem (c.candBase + k_c) < (arcSet G).card := hck.symm ▸ hidx
        have hpos := hcand_end.hcand_done k_c hk_c he'
        have hdst_eq : (hcand_end.core.hcsr.arcAt ⟨st2.mem (c.candBase + k_c), he'⟩).2 = w := by
          have : (⟨st2.mem (c.candBase + k_c), he'⟩ : Fin (arcSet G).card) = ⟨idx, hidx⟩ :=
            Fin.ext hck
          rw [this, harc_uw]
        simpa [hdst_eq] using hpos
    have hqH_lt_r2 : r1.1 < r2.2 := by
      have hminV : (unitNetwork G s t).IsMinCut (sweepVertSetFlow G F s (round - 1)) :=
        (isMinCut_iff_resRelFlow_closed hF
          (source_mem_sweepVertSetFlow G F s (round - 1)) ht_not).mpr
          (fun _ hu _ hrel => sweepVertSetFlow_closed G F s (round - 1) hu hrel)
      have hmin : IsMinSTCut G s t (G.outArcs (sweepVertSetFlow G F s (round - 1))) :=
        (isMinSTCut_outArcs_iff_isMinCut.mpr hminV).1
      obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp (by rw [hmin.card_eq_minCutSize]; exact hlam)
      have ⟨hu_in, hv_not, hadj⟩ := Digraph.mem_outArcs.mp huv
      have huv_F : (u, v) ∈ F := by
        by_contra hnotF
        exact hv_not (sweepVertSetFlow_closed G F s (round - 1) hu_in
          (resRelFlow_iff.mpr (Or.inl ⟨hadj, hnotF⟩)))
      have hv_seed : v ∈ sweepSeedSet G F s (round + 1) := by
        have hr2 : round + 1 = (round - 1) + 2 := by have := inv.core.hcap; omega
        rw [hr2, sweepSeedSet_succ_succ]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(u, v), Finset.mem_filter.mpr ⟨huv_F, hu_in⟩, rfl⟩)
      obtain ⟨k, hk, hqk⟩ := (hcand_end.core.hq_iff v).mp (hseed_next v hv_seed)
      by_contra hle
      have hk_lt : k < r1.1 := by omega
      exact hv_not ((hcand_end.hqH_iff v).mpr ⟨k, hk_lt, hqk⟩)
    have hinv_next : SweepBfsInv G s t c F (round + 1) r1.1 r2.2 r1.2.2 r1.2.2 st2.mem :=
      { core := hcand_end.core
        hqH_le := hqH_lt_r2.le
        hcH_le := le_rfl
        hseed_sub := hseed_next
        hpopped := hcand_end.hpopped
        hcand_iff := hcand_end.hcand_iff
        hcand_done := hcand_end.hcand_done }
    have hpre2 : ∀ a < c.layerBase, st2.mem a = st1.mem a := fun a ha =>
      preservesAt_sweepCandLoop (hcm.hn ▸ hcm.hq) (Or.inl ha) st1
    have hpot_eq2 : sweepRemDegPot c r1.1 st2.mem = sweepRemDegPot c r1.1 st1.mem :=
      sweepRemDegPot_congr (fun k hk => hq_pres2 k (hq_eq ▸ hk))
        (fun a ha1 ha2 => hpre2 a (by have := hcm.hn; have := hcm.hsat; have := hcm.hls; omega))
    have hcost2 := memoryCost_sweepCandLoop_le ((c, (round, r1.2.2)), (cH, r1.2.1)) st1
    dsimp only at hcost2
    obtain ⟨hres_outer, hst_outer⟩ := houter_adv ⟨hlt0, hr_lt_n⟩ hqH_lt_r2
    dsimp only
    rw [hres_outer, hst_outer, ite_eq_left hlt_len, hcost_outer_head, ite_eq_left ⟨hlt0, hr_lt_n⟩]
    dsimp only
    refine ⟨?_, rfl, rfl, hqH_lt_r2, hc_end ▸ hinv_next⟩
    change 1 + memoryCost bfs st + 1 +
        memoryCost (sweepCandLoop ((c, (round, r1.2.2)), (cH, r1.2.1))) st1 +
        sweepPot c r1.1 r2.1 st2.mem ≤ sweepPot c qH cH st.mem
    rw [hc_end]
    rw [sweepPot_eq, sweepPot_eq] at hcost1 ⊢
    rw [hpot_eq2]
    have hct_le : r1.2.2 ≤ c.m := hcm.hm ▸ hinv1.core.hcT_le
    have hch_le : cH ≤ r1.2.2 := hinv1.hcH_le
    omega
  · have hr_eq : round = sweepLenFlow G hst hlam hF + 1 := by omega
    have ht_in : t ∈ sweepVertSetFlow G F s (round - 1) := by
      rw [hr_eq, Nat.add_sub_cancel]; exact target_mem_sweepVertSetFlow_sweepLenFlow G hst hlam hF
    have hlt_pos : 0 < st1.mem (c.layerBase + c.t) := by rw [hcm.ht]; exact (hmarked1 t).mpr ht_in
    have hcond_false : ¬ (st1.mem (c.layerBase + c.t) = 0 ∧ round < c.n) := by omega
    obtain ⟨hres_outer, hst_outer⟩ := houter_stop hcond_false
    dsimp only
    rw [hres_outer, hst_outer, ite_eq_right hlt_len, hcost_outer_head, ite_eq_right hcond_false]
    dsimp only
    refine ⟨?_, rfl, rfl, fun i hi v => hinv1.core.hprev i (by omega) v⟩
    change 1 + memoryCost bfs st + 1 + 0 + sweepPot c r1.1 cH st1.mem ≤ sweepPot c qH cH st.mem
    omega

/-- **Exact functional correctness and amortized `O(m + 1)` complexity of `sweepProg`**:
on any valid CSR digraph `(G, s, t)` with `s ≠ t`, `0 < minCutSize G s t`, a maximum `0/1` flow
`F` encoded at `c.satBase`, and zero-initialized `layer[0..n-1]`, `sweepProg c` runs in at most
`31 * (arcSet G).card + 9` memory operations, returns `ℓ = sweepLenFlow G hst hlam hF`, and
populates `layer[0..n-1]` so that `sweepVertSetFlow G F s i` is decoded by
`0 < layer[v] ∧ layer[v] ≤ i + 1` for every `i < ℓ`. -/
theorem sweepProg_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) (hlam : 0 < minCutSize G s t) {c : SweepCtx}
    (hcm : SweepCtxMatch G s t c) {st : Memory.State}
    (hcsr : CSRValid G s t st.mem) {F : Finset (Fin n × Fin n)}
    (hflow : hcsr.flowSet c.satBase = F) (hF : IsMaxUnitFlow G s t F)
    (hlayer0 : ∀ v < n, st.mem (c.layerBase + v) = 0) :
    let res := (Memory.spec 0).clientResult st (sweepProg c)
    let st' := (Memory.spec 0).clientState st (sweepProg c)
    res = sweepLenFlow G hst hlam hF ∧
    memoryCost (sweepProg c) st ≤ 31 * (arcSet G).card + 9 ∧
    (∀ i < sweepLenFlow G hst hlam hF, ∀ v : Fin n,
      v ∈ sweepVertSetFlow G F s i ↔
        (0 < st'.mem (c.layerBase + v.1) ∧ st'.mem (c.layerBase + v.1) ≤ i + 1)) := by
  set ℓ := sweepLenFlow G hst hlam hF
  set m := (arcSet G).card
  set mem0 := Function.update (Function.update st.mem (c.layerBase + s.1) 1) c.qBase s.1
  set st0 : Memory.State := ⟨mem0, st.frontier⟩
  have hpre0 : ∀ a < c.layerBase, mem0 a = st.mem a := fun a ha => by
    change Function.update (Function.update st.mem (c.layerBase + s.1) 1) c.qBase s.1 a = st.mem a
    rw [Function.update_of_ne (by have := hcm.hq; omega), Function.update_of_ne (by omega)]
  have hcsr0 : CSRValid G s t mem0 :=
    hcsr.of_mem_eq fun a ha1 ha2 => hpre0 a (by have := hcm.hsat; have := hcm.hls; omega)
  have harc0 : ∀ e : Fin m, hcsr0.arcAt e = hcsr.arcAt e := fun e => by
    apply Prod.ext <;> apply Fin.ext
    · exact hpre0 _ (by simp only [csrArc_addrs]; have := hcm.hsat; have := hcm.hls; omega)
    · exact hpre0 _ (by simp only [csrArc_addrs]; have := hcm.hsat; have := hcm.hls; omega)
  have hflow0 : hcsr0.flowSet c.satBase = F :=
    (hcsr.flowSet_congr hcsr0 c.satBase harc0
      fun e he => hpre0 _ (by have := hcm.hls; omega)).trans hflow
  have hlay0 : ∀ v : Fin n, mem0 (c.layerBase + v.1) = if v = s then 1 else 0 := fun v => by
    change Function.update (Function.update st.mem (c.layerBase + s.1) 1) c.qBase s.1
      (c.layerBase + v.1) = _
    rw [Function.update_of_ne (by have := hcm.hq; have := v.2; omega)]
    by_cases hvs : v = s
    · subst v; simp
    · have hne : c.layerBase + v.1 ≠ c.layerBase + s.1 := fun h => hvs (Fin.ext (by omega))
      rw [Function.update_of_ne hne, hlayer0 v.1 v.2, ite_eq_right hvs]
  have hq0 : mem0 (c.qBase + 0) = s.1 := by
    rw [Nat.add_zero]
    exact Function.update_self c.qBase s.1 (Function.update st.mem (c.layerBase + s.1) 1)
  have hinv0 : SweepBfsInv G s t c F 1 0 1 0 0 mem0 :=
    { core :=
        { hcap := le_rfl
          hcsr := hcsr0
          hflow := hflow0
          hqT_le := Nat.succ_le_of_lt (Nat.zero_lt_of_lt s.2)
          hcT_le := Nat.zero_le _
          hq_lt := fun k hk => by have hk0 : k = 0 := by omega
                                  subst hk0; rw [hq0]; exact s.2
          hq_inj := fun k₁ k₂ h₁ h₂ _ => by omega
          hq_deg := fun k h1 h2 => by omega
          hq_iff := fun v => by
            rw [hlay0 v]
            constructor
            · intro hpos
              by_cases hvs : v = s
              · exact ⟨0, Nat.zero_lt_one, hq0.trans (congrArg Fin.val hvs.symm)⟩
              · simp [hvs] at hpos
            · rintro ⟨k, hk, heq⟩
              have hk0 : k = 0 := by omega
              subst hk0; rw [hq0] at heq
              have hvs : v = s := Fin.ext heq.symm
              rw [ite_eq_left hvs]; exact Nat.zero_lt_one
          hlayer_le := fun v => by rw [hlay0 v]; split_ifs <;> omega
          hprev := fun i hi => by omega
          hmarked_sub := fun v hv => by
            rw [hlay0 v] at hv
            by_cases hvs : v = s
            · rw [hvs]; exact source_mem_sweepVertSetFlow G F s 0
            · simp [hvs] at hv
          hcand_lt := fun _ hk => by omega
          hcand_inj := fun _ _ h₁ _ => by omega }
      hqH_le := Nat.zero_le _
      hcH_le := le_rfl
      hseed_sub := fun v hv => by
        rw [sweepSeedSet_one, Finset.mem_singleton] at hv
        rw [hv, hlay0 s, ite_eq_left rfl]; exact Nat.zero_lt_one
      hpopped := fun _ hk => by omega
      hcand_iff := fun _ => ⟨fun ⟨_, hk, _⟩ => by omega, fun ⟨_, _, hk, _⟩ => by omega⟩
      hcand_done := fun _ hk => by omega }
  have houter : ∀ (fuel : ℕ) (r qH qT cH cT : ℕ) (s_in : Memory.State),
      SweepBfsInv G s t c F r qH qT cH cT s_in.mem → qH < qT →
      r ≤ ℓ + 1 → ℓ + 1 - r < fuel →
      let loop := boundedWhile (fun _ a => a.1.2 ≠ 0) sweepOuterStep c fuel
        ((r, 1), ((qH, qT), (cH, cT)))
      let res := (Memory.spec 0).clientResult s_in loop
      let s_out := (Memory.spec 0).clientState s_in loop
      res.1.1 = ℓ + 1 ∧
      memoryCost loop s_in ≤ sweepPot c qH cH s_in.mem ∧
      (∀ i < ℓ, ∀ v : Fin n,
        v ∈ sweepVertSetFlow G F s i ↔
          (0 < s_out.mem (c.layerBase + v.1) ∧ s_out.mem (c.layerBase + v.1) ≤ i + 1)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ _ _ hf; omega
    | succ fuel ih =>
      intro r qH qT cH cT s_in hinv hlt hr_le hfuel
      dsimp only
      unfold boundedWhile
      rw [ite_eq_left (show (1 : ℕ) ≠ 0 by omega), clientResult_bind, clientState_bind,
        memoryCost_bind']
      obtain ⟨hcost_step, hbranch⟩ := sweepOuterStep_spec hst hlam hcm hF hinv hlt hr_le
      set a1 := (Memory.spec 0).clientResult s_in
        (sweepOuterStep (c, ((r, 1), ((qH, qT), (cH, cT)))))
      set s1 := (Memory.spec 0).clientState s_in
        (sweepOuterStep (c, ((r, 1), ((qH, qT), (cH, cT)))))
      by_cases hrl : r ≤ ℓ
      · rw [ite_eq_left hrl] at hbranch
        obtain ⟨hr1, hact1, hq1, hinv1⟩ := hbranch
        have ha1_eq : a1 = ((r + 1, 1), ((a1.2.1.1, a1.2.1.2), (a1.2.2.1, a1.2.2.2))) := by
          rcases a1 with ⟨⟨r', act'⟩, ⟨⟨qh', qt'⟩, ⟨ch', ct'⟩⟩⟩
          dsimp only at hr1 hact1; rw [hr1, hact1]
        have htail := ih (r + 1) a1.2.1.1 a1.2.1.2 a1.2.2.1 a1.2.2.2 s1 hinv1 hq1
          (by omega) (by omega)
        rw [← ha1_eq] at htail
        exact ⟨htail.1, by omega, htail.2.2⟩
      · rw [ite_eq_right hrl] at hbranch
        obtain ⟨hr1, hact1, hlay1⟩ := hbranch
        have hstep_exit : ∀ (f : ℕ),
            (Memory.spec 0).clientResult s1
              (boundedWhile (fun _ a => a.1.2 ≠ 0) sweepOuterStep c f a1) = a1 ∧
            (Memory.spec 0).clientState s1
              (boundedWhile (fun _ a => a.1.2 ≠ 0) sweepOuterStep c f a1) = s1 ∧
            memoryCost (boundedWhile (fun _ a => a.1.2 ≠ 0) sweepOuterStep c f a1) s1 = 0 := by
          intro f
          cases f with
          | zero =>
            unfold boundedWhile
            rw [clientResult_pure, clientState_pure, memoryCost_pure]
            exact ⟨rfl, rfl, rfl⟩
          | succ f =>
            unfold boundedWhile
            rw [ite_eq_right (not_not.mpr hact1), clientResult_pure, clientState_pure,
              memoryCost_pure]
            exact ⟨rfl, rfl, rfl⟩
        obtain ⟨hre, hse, hce⟩ := hstep_exit fuel
        rw [hre, hse, hce]
        exact ⟨by omega, by omega, hlay1⟩
  have hst_lt : c.s < c.n ∧ c.t < c.n := ⟨hcm.hs ▸ hcm.hn ▸ s.2, hcm.ht ▸ hcm.hn ▸ t.2⟩
  have hlen_lt : ℓ < n := sweepLenFlow_lt_card hst hlam hF
  obtain ⟨hr_end, hcost_loop, hlay_end⟩ :=
    houter (c.n + 1) 1 0 1 0 0 st0 hinv0 Nat.zero_lt_one (by omega) (by rw [hcm.hn]; omega)
  have hpot0 : sweepPot c 0 0 st0.mem ≤ 31 * m + 7 := by
    rw [sweepPot_eq]
    have hrem : sweepRemDegPot c 0 st0.mem ≤ 2 * c.m := sweepRemDegPot_zero_le hcm hcsr0
    simp only [↓reduceIte, Nat.sub_zero, hcm.hm] at hrem ⊢
    omega
  dsimp only
  obtain ⟨hres_p, hst_p, hmc_p⟩ := sweepProg_of_lt (c := c) (st := st) hst_lt
  have hst0_eq' :
      (⟨Function.update (Function.update st.mem (c.layerBase + c.s) 1) c.qBase c.s,
        st.frontier⟩ : Memory.State) = st0 := by
    rw [hcm.hs]
  rw [hst0_eq'] at hres_p hst_p hmc_p
  have hpos_r : 0 < ((Memory.spec 0).clientResult st0 (boundedWhile (fun _ a => a.1.2 ≠ 0)
      sweepOuterStep c (c.n + 1) ((1, 1), ((0, 1), (0, 0))))).1.1 := by rw [hr_end]; omega
  rw [hres_p, hst_p, hmc_p, ite_eq_left hpos_r, hr_end]
  exact ⟨Nat.add_sub_cancel _ _, by omega, hlay_end⟩

/-! ### Part 2: Claim 4.3 (`claim:sweepingAlgoComplexity`) -/

/-- **Claim 4.3 (`claim:sweepingAlgoComplexity`, `main.tex:899-901`)**: there is a uniform
`Basis.exact` Word-RAM algorithm that, given any `s`–`t` path graph `H : STPathGraph (Fin n)` with
`λ(H) > 0` in CSR+path-flow representation `encodeCSRWithFlow H.graph H.s H.t (pathArcSet H.paths)`,
halts in `≤ C * (m + 1)` instructions (in particular `≤ C * ((m + 1) * Nat.log 2 (n + 2))`),
returns `ℓ = k_max`, and encodes `ℓ` pairwise-disjoint minimum `s`–`t` cuts at
`sweepStandaloneLayerBase n m` satisfying Properties (i)–(iv) of Lemma 4.5. -/
theorem claim_4_3_sweepingAlgoComplexity :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n : ℕ} (H : STPathGraph (Fin n)) (w : ℕ),
        let _ := H.decAdj
        let m := (arcSet H.graph).card
        0 < minCutSize H.graph H.s H.t →
        Fits w (sweepWordBound n m) →
        ∃ (y : Data R) (steps ℓ : ℕ),
          let S : Fin ℓ → Finset (Fin n) := fun i =>
            Finset.univ.filter fun v =>
              0 < y.mem (sweepStandaloneLayerBase n m + v.1) ∧
              y.mem (sweepStandaloneLayerBase n m + v.1) ≤ i.1 + 1
          let X : Fin ℓ → Finset (Fin n × Fin n) := fun i => H.graph.outArcs (S i)
          Runs w prog (State.init (encodeCSRWithFlow H.graph H.s H.t (pathArcSet H.paths)))
            ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt ℓ ∧
          steps + 1 ≤ C * (m + 1) ∧
          steps + 1 ≤ C * ((m + 1) * Nat.log 2 (n + 2)) ∧
          0 < ℓ ∧
          (∀ i : Fin ℓ, IsMinSTCut H.graph H.s H.t (X i)) ∧
          (Pairwise fun i j : Fin ℓ => Disjoint (X i) (X j)) ∧
          (∀ (r : ℕ) (C_cuts : Fin r → MinCut H.graph H.s H.t),
            (Pairwise fun a b => Disjoint (C_cuts a).edges (C_cuts b).edges) → r ≤ ℓ) ∧
          (∀ i j : Fin ℓ, i ≤ j → CutLE H.graph H.s H.t (X i) (X j)) ∧
          (∀ h0 : 0 < ℓ,
            X ⟨0, h0⟩ = (leftmostMinCut H.graph H.hst).edges ∧
            (X ⟨ℓ - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩ ∩
              (rightmostMinCut H.graph H.hst).edges).Nonempty) := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    sweepStandaloneProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨R, 32 * C₀ + 16 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n H w
  let _ := H.decAdj
  dsimp only
  intro hlam hw
  set m := (arcSet H.graph).card
  have hF : IsMaxUnitFlow H.graph H.s H.t (pathArcSet H.paths) :=
    pathArcSet_isMaxUnitFlow H.hst H.isDipath H.arcDisjoint
  set L := encodeCSRWithFlow H.graph H.s H.t (pathArcSet H.paths)
  set st := Memory.State.init L
  have hlen : L.length = 2 * n + 4 * m + 6 :=
    length_encodeCSRWithFlow H.graph H.s H.t (pathArcSet H.paths)
  have hfr : st.frontier = sweepStandaloneLayerBase n m := by
    simp only [st, Memory.State.init, hlen, sweepLayout_addrs]; omega
  obtain ⟨hcsr, hflow, _⟩ :=
    csrValid_init_encodeCSRWithFlow H.graph H.s H.t hF.isUnitFlow.subset_arcSet
  have hinFits : InputFits w L :=
    inputFits_encodeCSRWithFlow H.graph H.s H.t (pathArcSet H.paths)
      (hw.of_le (by simp only [sweepLayout_addrs]; omega))
  have hlenFits : Fits w (L.length + 1) :=
    hw.of_le (by rw [hlen]; simp only [sweepLayout_addrs]; omega)
  set layerBase := sweepStandaloneLayerBase n m
  set c : SweepCtx := ⟨n, m, H.s.1, H.t.1, csrInputSatBase n m, layerBase,
    layerBase + n, layerBase + 2 * n + 1⟩
  set stAlloc : Memory.State := ⟨st.mem, layerBase + (2 * n + m + 2)⟩
  have hcm : SweepCtxMatch H.graph H.s H.t c :=
    ⟨rfl, rfl, rfl, rfl, le_rfl,
      by dsimp only [c, layerBase]; simp only [csrArc_addrs]; omega, rfl, rfl⟩
  have hlay : SweepLayout c stAlloc.frontier :=
    ⟨le_rfl, by dsimp only [c, layerBase]; simp only [csrArc_addrs]; omega,
      rfl, rfl, by dsimp only [c, layerBase, stAlloc]; omega⟩
  have hfits : SweepCtxFits w c :=
    ⟨hw.of_le (by dsimp only [c]; simp only [sweepLayout_addrs]; omega),
     hw.of_le (by dsimp only [c]; simp only [csrArc_addrs, sweepLayout_addrs]; omega),
     hw.of_le (by dsimp only [c, layerBase]; simp only [sweepLayout_addrs]; omega),
     hw.of_le (by dsimp only [c, layerBase]; simp only [sweepLayout_addrs]; omega),
     hw.of_le (by dsimp only [c, layerBase]; simp only [sweepLayout_addrs]; omega)⟩
  have hsafe : Fits w (st.frontier + (2 * st.mem 1 + st.mem 2 + 2) + 2) ∧
      Fits w (7 + 2 * st.mem 1 + 4 * st.mem 2 + 2) := by
    rw [hfr, hcsr.h_n, hcsr.h_m]
    exact ⟨hw.of_le (by simp only [layerBase, sweepLayout_addrs]; omega),
      hw.of_le (by simp only [sweepLayout_addrs]; omega)⟩
  obtain ⟨hres_eq, hst_eq, hmc_eq, hvh_of⟩ :=
    sweepStandaloneProg_run (w := w) hcsr.h_n hcsr.h_m hcsr.h_s hcsr.h_t hfr
  change memoryCost (sweepStandaloneProg ()) st = 5 + memoryCost (sweepProg c) stAlloc at hmc_eq
  have hvh : (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st (sweepStandaloneProg ())) :=
    hvh_of (hw.of_le (by simp only [sweepLayout_addrs]; omega)) hlay hfits
  obtain ⟨y, steps, hruns, hhalt, hmem_eq, _, hbound⟩ :=
    hprog w () L (fun j => Fin.elim0 j) (Nat.zero_le _) hlenFits hinFits hsafe hvh
  rw [clientState_width w (sweepStandaloneProg ())] at hmem_eq
  rw [clientResult_width w (sweepStandaloneProg ())] at hhalt
  have hlayer0 : ∀ v < n, stAlloc.mem (c.layerBase + v) = 0 := fun v _ =>
    init_mem_eq_zero_of_ge
      (by rw [hlen]; dsimp only [c, layerBase]; simp only [sweepLayout_addrs]; omega)
  obtain ⟨hres_len, hmc_sweep, hlay_spec⟩ :=
    sweepProg_spec (st := stAlloc) H.hst hlam hcm hcsr hflow hF hlayer0
  set ℓ := sweepLenFlow H.graph H.hst hlam hF
  have hymem : y.mem = ((Memory.spec 0).clientState stAlloc (sweepProg c)).mem := by
    rw [← hst_eq]; exact congrArg Memory.State.mem hmem_eq
  have hS_eq : ∀ i : Fin ℓ,
      (Finset.univ.filter fun v : Fin n =>
        0 < y.mem (sweepStandaloneLayerBase n m + v.1) ∧
        y.mem (sweepStandaloneLayerBase n m + v.1) ≤ i.1 + 1) =
      sweepVertSetFlow H.graph (pathArcSet H.paths) H.s i.1 := fun i => by
    ext v; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hymem]
    exact (hlay_spec i.1 i.2 v).symm
  obtain ⟨hpos, hmin, hpair, hmax, hmono, hfirst, hlast⟩ :=
    lemma_algorithmCorrectness_flow H.graph H.hst hlam hF
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hs0 : H.s.1 = 0 := by have := H.s.2; omega
    have ht0 : H.t.1 = 0 := by have := H.t.2; omega
    exact H.hst (Fin.ext (hs0.trans ht0.symm))
  have hlog : 1 ≤ Nat.log 2 (n + 2) :=
    Nat.le_log_of_pow_le (by omega) (by omega)
  have hsteps_m : steps + 1 ≤ (32 * C₀ + 16 * C₀ + 2) * (m + 1) := by
    calc steps + 1
        ≤ C₀ * (memoryCost (sweepStandaloneProg ()) st + 0 + 1) + 1 := hbound
      _ ≤ C₀ * (31 * m + 15) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
      _ ≤ (32 * C₀ + 16 * C₀ + 2) * (m + 1) := by nlinarith
  have hsteps_log : steps + 1 ≤ (32 * C₀ + 16 * C₀ + 2) * ((m + 1) * Nat.log 2 (n + 2)) :=
    hsteps_m.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hlog))
  refine ⟨y, steps, ℓ, hruns, by rw [hres_eq, hres_len] at hhalt; exact hhalt,
    hsteps_m, hsteps_log, hpos, ?_, ?_, hmax, ?_, ?_⟩
  · intro i; rw [hS_eq i]; exact hmin i
  · intro i j hij; rw [hS_eq i, hS_eq j]; exact hpair hij
  · intro i j hij; rw [hS_eq i, hS_eq j]; exact hmono i j hij
  · intro h0; rw [hS_eq ⟨0, h0⟩, hS_eq ⟨ℓ - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩]
    exact ⟨hfirst, hlast⟩

/-! ### Part 3: Modular Corollary 4.11 (`corollary:disjointGeneral`) -/

/-- Continuation after a unit-capacity max-flow subroutine returns `satBase`: allocates fresh
zeroed `layer`/`q`/`cand` scratch via `Memory.allocDirty` and runs `sweepProg`. -/
@[expose] def sweepComposedBody (d : (ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((n, m, s, t), satBase) := d
  let layerBase ← Memory.allocDirty (2 * n + m + 2)
  sweepProg ⟨n, m, s, t, satBase, layerBase, layerBase + n, layerBase + 2 * n + 1⟩

/-- Modular composition of any unit-capacity max-flow `Memory.Prog` (returning `satBase`) with
`sweepProg`. -/
@[expose] def sweepComposedProg (flowProg : Unit → Memory.Prog ℕ) (_ : Unit) : Memory.Prog ℕ := do
  let satBase ← flowProg ()
  let n ← Memory.read 1
  let m ← Memory.read 2
  let s ← Memory.read 3
  let t ← Memory.read 4
  sweepComposedBody ((n, m, s, t), satBase)

private theorem sweepComposedBody_realizes :
    Realizes .exact sweepComposedBody (WordEncoding.encode (α := (ℕ × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let ((n, m, _s, _t), satBase) := d
        Fits w (s.frontier + (2 * n + m + 2) + 2) ∧
        Fits w (7 + 2 * n + 3 * m + 2) ∧
        Fits w (satBase + m + 1))
      (fun _ _ => 0) := by
  unfold sweepComposedBody
  realize [sweepProg_realizes]
  all_goals
    rcases d with ⟨⟨n, m, sv, tv⟩, satBase⟩
    obtain ⟨hf, hcsr, hsat⟩ := h
    dsimp -failIfUnchanged only [Prod.fst, Prod.snd] at *
    try rw [sweepCtxFits_iff]
    dsimp -failIfUnchanged only at *
    first
    | exact ⟨hcsr.of_le (by omega), hsat.of_le (by omega), hf.of_le (by omega),
        hf.of_le (by omega), hf.of_le (by omega)⟩
    | exact hf.of_le (by omega)

/-- **Modular Corollary 4.11 (`corollary:disjointGeneral`, `main.tex:1040-1042`)**: given ANY
`Basis.exact` unit-capacity max-flow `Memory.Prog` `flowProg` that, on
`Memory.State.init (encodeCSRDigraph G s t)`, preserves CSR, writes a maximum `0/1` flow at
`satBase := clientResult`, preserves zero memory beyond `frontier`, runs in `≤ T_flow n m`
memory operations, and fits word bound `W_flow n m`, composing `flowProg` with `sweepProg` yields
a uniform `Basis.exact` Word-RAM solver running in `O(T_flow n m + m + 1)` instructions and
returning `ℓ = k_max` pairwise disjoint minimum `s`–`t` cuts satisfying Properties (i)–(iv). -/
theorem corollary_4_11_disjointGeneral_of_maxFlow
    (flowProg : Unit → Memory.Prog ℕ) (T_flow : ℕ → ℕ → ℕ → ℕ) (F_flow W_flow : ℕ → ℕ → ℕ)
    (safeFlow : ℕ → Unit → Memory.State → Prop)
    (hFlowReal : Realizes .exact flowProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ)) safeFlow (fun _ _ => 0))
    (hFlowSpec : ∀ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
      let m := (arcSet G).card
      let st0 := Memory.State.init (encodeCSRDigraph G s t)
      let satBase := (Memory.spec 0).clientResult st0 (flowProg ())
      let st1 := (Memory.spec 0).clientState st0 (flowProg ())
      s ≠ t → 0 < minCutSize G s t → Fits w (W_flow n m) →
      safeFlow w () st0 ∧
      (Memory.spec w).ValidHistory st0 ((Memory.spec w).clientHistory st0 (flowProg ())) ∧
      memoryCost (flowProg ()) st0 ≤ T_flow n m (minCutSize G s t) ∧
      7 + 2 * n + 3 * m ≤ satBase ∧
      satBase + m ≤ st1.frontier ∧
      st1.frontier ≤ F_flow n m ∧
      Fits w (F_flow n m + (2 * n + m + 2) + 2) ∧
      Fits w (7 + 2 * n + 3 * m + 2) ∧
      (∀ a, st1.frontier ≤ a → st1.mem a = 0) ∧
      ∃ hcsr1 : CSRValid G s t st1.mem, IsMaxUnitFlow G s t (hcsr1.flowSet satBase)) :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        let m := (arcSet G).card
        (hst : s ≠ t) → 0 < minCutSize G s t → Fits w (W_flow n m) →
        ∃ (y : Data R) (steps ℓ layerBase : ℕ),
          let S : Fin ℓ → Finset (Fin n) := fun i =>
            Finset.univ.filter fun v =>
              0 < y.mem (layerBase + v.1) ∧ y.mem (layerBase + v.1) ≤ i.1 + 1
          let X : Fin ℓ → Finset (Fin n × Fin n) := fun i => G.outArcs (S i)
          Runs w prog (State.init (encodeCSRDigraph G s t)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt ℓ ∧
          steps + 1 ≤ C * (T_flow n m (minCutSize G s t) + m + 1) ∧
          0 < ℓ ∧
          (∀ i : Fin ℓ, IsMinSTCut G s t (X i)) ∧
          (Pairwise fun i j : Fin ℓ => Disjoint (X i) (X j)) ∧
          (∀ (r : ℕ) (C_cuts : Fin r → MinCut G s t),
            (Pairwise fun a b => Disjoint (C_cuts a).edges (C_cuts b).edges) → r ≤ ℓ) ∧
          (∀ i j : Fin ℓ, i ≤ j → CutLE G s t (X i) (X j)) ∧
          (∀ h0 : 0 < ℓ,
            X ⟨0, h0⟩ = (leftmostMinCut G hst).edges ∧
            (X ⟨ℓ - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩ ∩
              (rightmostMinCut G hst).edges).Nonempty) := by
  have hcompReal : Realizes .exact (sweepComposedProg flowProg)
      (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w () st =>
        let satBase := (Memory.spec 0).clientResult st (flowProg ())
        let st1 := (Memory.spec 0).clientState st (flowProg ())
        safeFlow w () st ∧
        Fits w (st1.frontier + (2 * st1.mem 1 + st1.mem 2 + 2) + 2) ∧
        Fits w (7 + 2 * st1.mem 1 + 3 * st1.mem 2 + 2) ∧
        Fits w (satBase + st1.mem 2 + 1))
      (fun _ _ => 0) := by
    unfold sweepComposedProg
    realize [hFlowReal, sweepComposedBody_realizes]
    all_goals
      obtain ⟨hsf, hfr, hcsr, hsat⟩ := h
      first
      | exact hsf
      | exact hfr.of_le (by omega)
      | exact hcsr.of_le (by omega)
      | exact hsat.of_le (by omega)
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    hcompReal.exists_standard_init_program_state_from_words 0
  refine ⟨R, 32 * C₀ + 16 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n G _ s t w
  dsimp only
  intro hst hlam hw
  set m := (arcSet G).card
  set L := encodeCSRDigraph G s t
  set st0 := Memory.State.init L
  set satBase := (Memory.spec 0).clientResult st0 (flowProg ())
  set st1 := (Memory.spec 0).clientState st0 (flowProg ())
  obtain ⟨hsafe0, hvh0, hmc0, hsat_ge, hsat_le, hfr1_le, hfitF, hfitC, hzero1, hcsr1, hF⟩ :=
    hFlowSpec G s t w hst hlam hw
  change memoryCost (flowProg ()) st0 ≤ T_flow n m (minCutSize G s t) at hmc0
  change 7 + 2 * n + 3 * m ≤ satBase at hsat_ge
  change satBase + m ≤ st1.frontier at hsat_le
  change st1.frontier ≤ F_flow n m at hfr1_le
  change Fits w (F_flow n m + (2 * n + m + 2) + 2) at hfitF
  change ∀ a, st1.frontier ≤ a → st1.mem a = 0 at hzero1
  have hinFits : InputFits w L := inputFits_encodeCSRDigraph G s t (hfitC.of_le (by omega))
  have hlenFits : Fits w (L.length + 1) :=
    hfitC.of_le (by rw [length_encodeCSRDigraph]; omega)
  have hfit_fr1 : Fits w (st1.frontier + (2 * n + m + 2) + 2) := hfitF.of_le (by omega)
  have hfit_sat : Fits w (satBase + m + 1) := hfitF.of_le (by omega)
  have hsafe : safeFlow w () st0 ∧
      Fits w (st1.frontier + (2 * st1.mem 1 + st1.mem 2 + 2) + 2) ∧
      Fits w (7 + 2 * st1.mem 1 + 3 * st1.mem 2 + 2) ∧
      Fits w (satBase + st1.mem 2 + 1) := by
    rw [hcsr1.h_n, hcsr1.h_m]
    exact ⟨hsafe0, hfit_fr1, hfitC, hfit_sat⟩
  set layerBase := st1.frontier
  set c : SweepCtx := ⟨n, m, s.1, t.1, satBase, layerBase, layerBase + n, layerBase + 2 * n + 1⟩
  have hcm : SweepCtxMatch G s t c := ⟨rfl, rfl, rfl, rfl, hsat_ge, hsat_le, rfl, rfl⟩
  have hlay : SweepLayout c (st1.frontier + (2 * n + m + 2)) :=
    ⟨hsat_ge, hsat_le, rfl, rfl, by dsimp only [c, layerBase]; omega⟩
  have hfits : SweepCtxFits w c :=
    ⟨hfitC, hfit_sat, hfit_fr1.of_le (by dsimp only [c, layerBase]; omega),
      hfit_fr1.of_le (by dsimp only [c, layerBase]; omega),
      hfit_fr1.of_le (by dsimp only [c, layerBase]; omega)⟩
  have hvh : (Memory.spec w).ValidHistory st0
      ((Memory.spec w).clientHistory st0 (sweepComposedProg flowProg ())) := by
    unfold sweepComposedProg
    refine validHistory_bind_step hvh0 ?_
    change (Memory.spec w).ValidHistory st1 _
    refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)))
    rw [hcsr1.h_n, hcsr1.h_m, hcsr1.h_s, hcsr1.h_t]
    unfold sweepComposedBody
    refine validHistory_allocDirty_bind (hfit_fr1.of_le (by omega)) ?_
    exact validHistory_sweepProg hlay hfits
  obtain ⟨y, steps, hruns, hhalt, hmem_eq, _, hbound⟩ :=
    hprog w () L (fun j => Fin.elim0 j) (Nat.zero_le _) hlenFits hinFits hsafe hvh
  rw [clientState_width w (sweepComposedProg flowProg ())] at hmem_eq
  rw [clientResult_width w (sweepComposedProg flowProg ())] at hhalt
  set stAlloc : Memory.State := ⟨st1.mem, st1.frontier + (2 * n + m + 2)⟩
  have hlayer0 : ∀ v < n, stAlloc.mem (c.layerBase + v) = 0 := fun v _ =>
    hzero1 (layerBase + v) (by omega)
  have hres_eq : (Memory.spec 0).clientResult st0 (sweepComposedProg flowProg ()) =
      (Memory.spec 0).clientResult stAlloc (sweepProg c) := by
    unfold sweepComposedProg
    rw [clientResult_bind, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read, clientResult_bind_read, hcsr1.h_n, hcsr1.h_m, hcsr1.h_s, hcsr1.h_t]
    unfold sweepComposedBody
    rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty]
  have hst_eq : (Memory.spec 0).clientState st0 (sweepComposedProg flowProg ()) =
      (Memory.spec 0).clientState stAlloc (sweepProg c) := by
    unfold sweepComposedProg
    rw [clientState_bind, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, clientState_bind_read, hcsr1.h_n, hcsr1.h_m, hcsr1.h_s, hcsr1.h_t]
    unfold sweepComposedBody
    rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty]
  have hmc_eq : memoryCost (sweepComposedProg flowProg ()) st0 =
      memoryCost (flowProg ()) st0 + 5 + memoryCost (sweepProg c) stAlloc := by
    unfold sweepComposedProg
    rw [memoryCost_bind', memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      hcsr1.h_n, hcsr1.h_m, hcsr1.h_s, hcsr1.h_t]
    unfold sweepComposedBody
    rw [memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty, clientResult_allocDirty]
    change memoryCost (flowProg ()) st0 + (1 + (1 + (1 + (1 + (1 +
      memoryCost (sweepProg c) stAlloc))))) = _
    omega
  obtain ⟨hres_len, hmc_sweep, hlay_spec⟩ :=
    sweepProg_spec (st := stAlloc) hst hlam hcm hcsr1 rfl hF hlayer0
  set ℓ := sweepLenFlow G hst hlam hF
  have hymem : y.mem = ((Memory.spec 0).clientState stAlloc (sweepProg c)).mem := by
    rw [← hst_eq]; exact congrArg Memory.State.mem hmem_eq
  have hS_eq : ∀ i : Fin ℓ,
      (Finset.univ.filter fun v : Fin n =>
        0 < y.mem (layerBase + v.1) ∧ y.mem (layerBase + v.1) ≤ i.1 + 1) =
      sweepVertSetFlow G (hcsr1.flowSet satBase) s i.1 := fun i => by
    ext v; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hymem]
    exact (hlay_spec i.1 i.2 v).symm
  obtain ⟨hpos, hmin, hpair, hmax, hmono, hfirst, hlast⟩ :=
    lemma_algorithmCorrectness_flow G hst hlam hF
  have hsteps_le :
      steps + 1 ≤ (32 * C₀ + 16 * C₀ + 2) * (T_flow n m (minCutSize G s t) + m + 1) := by
    calc steps + 1
        ≤ C₀ * (memoryCost (sweepComposedProg flowProg ()) st0 + 0 + 1) + 1 := hbound
      _ ≤ C₀ * (T_flow n m (minCutSize G s t) + 31 * m + 15) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
      _ ≤ (32 * C₀ + 16 * C₀ + 2) * (T_flow n m (minCutSize G s t) + m + 1) := by nlinarith
  refine ⟨y, steps, ℓ, layerBase, hruns, by rw [hres_eq, hres_len] at hhalt; exact hhalt,
    hsteps_le, hpos, ?_, ?_, hmax, ?_, ?_⟩
  · intro i; rw [hS_eq i]; exact hmin i
  · intro i j hij; rw [hS_eq i, hS_eq j]; exact hpair hij
  · intro i j hij; rw [hS_eq i, hS_eq j]; exact hmono i j hij
  · intro h0; rw [hS_eq ⟨0, h0⟩, hS_eq ⟨ℓ - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩]
    exact ⟨hfirst, hlast⟩

end Papers.arxiv_2303_07290
