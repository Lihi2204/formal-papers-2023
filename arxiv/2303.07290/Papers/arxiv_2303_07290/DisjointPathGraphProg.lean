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

public import Papers.arxiv_2303_07290.DisjointPathGraphProp
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Augmented `s`–`t` Path Graph Construction: Lemma 4.10 (`lemma:stPathGraphConstruction`)

Combines Phase A path peeling (`DisjointPathGraphPeel.lean`) and Phase B single-path propagation
(`DisjointPathGraphProp.lean`) with `prunedAugPathGraph_same_minCuts` (`DisjointAlgoCore.lean`)
to formalize **Lemma 4.10** (`lemma:stPathGraphConstruction`, `main.tex:1022-1036`) of Mark de Berg,
Andrés López Martínez, and Frits Spieksma, *"Finding Diverse Minimum s-t Cuts"*
(`arXiv:2303.07290`):

* `pgCore_spec`: given any maximum `0/1` flow `sat[0..m-1]`, `pgCore` constructs a pruned
  augmented `s`–`t` path graph `H'` with `λ = minCutSize G s t` arc-disjoint `s`–`t` dipaths,
  `≤ m * λ` non-path shortcut arcs, and the exact same set of minimum `s`–`t` cuts as `G`, in
  `≤ 45 * (m * (λ + 1) + 1)` memory operations.
* `lemma_4_10_stPathGraphConstruction_of_maxFlow`: modular `Basis.exact` Word-RAM theorem
  parameterized by any unit-capacity max-flow subroutine running in `T_flow n m λ` steps, giving
  `O(T_flow n m λ + m * (λ + 1) + 1)` instructions.
* `lemma_4_10_stPathGraphConstruction`: unconditional concrete instantiation via `unitMaxFlowProg`
  running in `O(m * (λ + 1) + 1)` Word-RAM instructions at word bound `pgWordBound n m`.

## Main results

* `Papers.arxiv_2303_07290.pgCore_spec`: full specification of `pgCore`.
* `Papers.arxiv_2303_07290.lemma_4_10_stPathGraphConstruction_of_maxFlow`: modular Lemma 4.10.
* `Papers.arxiv_2303_07290.lemma_4_10_stPathGraphConstruction`: concrete Lemma 4.10.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Phase B Outer Path Loop (`pgPropPathLoop_spec`) and `pgCore_spec` -/

private structure PGPropPathInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (posEnd : ℕ) (memA : ℕ → ℕ)
    (snap : PGPhaseASnap G s t c posEnd memA) (idx np : ℕ) (mem : ℕ → ℕ) : Prop where
  hidx_le : idx ≤ minCutSize G s t
  hnp_le : np ≤ (arcSet G).card * idx
  hframe : ∀ a,
    (a < pgVisBase c ∨ (pgParVBase c ≤ a ∧ a < pgNpSrcBase c) ∨
      c.scratchBase + pgScratchSize n (arcSet G).card ≤ a) →
    mem a = memA a
  hvis_lt : ∀ v : Fin n, mem (pgVisBase c + v.1) < (arcSet G).card + 2 + idx
  hnp_lt : ∀ k < np, mem (pgNpSrcBase c + k) < n ∧ mem (pgNpDstBase c + k) < n
  hnp_valid : ∀ k < np,
    (pgVertAt s mem (pgNpSrcBase c + k), pgVertAt s mem (pgNpDstBase c + k)) ∈
      (augmentedPathGraph G (pgPathsOf G s t c memA)).nonPathArcs
  hright : ∀ (j : Fin (minCutSize G s t)), j.1 < idx →
    ∀ (u v : Fin n),
      (u, v) ∈ (augmentedPathGraph G (pgPathsOf G s t c memA)).nonPathArcs →
      ∀ (kv : ℕ) (hkv : kv < (pgPathsOf G s t c memA j).length),
        (pgPathsOf G s t c memA j)[kv]'hkv = v →
        ∃ (kv' : ℕ) (hkv' : kv' < (pgPathsOf G s t c memA j).length),
          kv ≤ kv' ∧
          ∃ k < np,
            pgVertAt s mem (pgNpSrcBase c + k) = u ∧
            pgVertAt s mem (pgNpDstBase c + k) = (pgPathsOf G s t c memA j)[kv']'hkv'

private theorem pgPropPathLoop_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : PGCtx} (hcm : PGCtxMatch G s t c) {posEnd : ℕ}
    {st1 : Memory.State} (snap : PGPhaseASnap G s t c posEnd st1.mem)
    (hvis1 : ∀ v : Fin n, st1.mem (pgVisBase c + v.1) ≤ minCutSize G s t + 1) :
    let lam := minCutSize G s t
    let prog := pgPropPathLoop (c, lam)
    let res := (Memory.spec 0).clientResult st1 prog
    let st2 := (Memory.spec 0).clientState st1 prog
    res.2 ≤ (arcSet G).card * lam ∧
    memoryCost prog st1 ≤ 11 * (arcSet G).card * (lam + 1) ∧
    (∀ a,
      (a < pgVisBase c ∨ (pgParVBase c ≤ a ∧ a < pgNpSrcBase c) ∨
        c.scratchBase + pgScratchSize n (arcSet G).card ≤ a) →
      st2.mem a = st1.mem a) ∧
    (∀ k < res.2,
      (pgVertAt s st2.mem (pgNpSrcBase c + k), pgVertAt s st2.mem (pgNpDstBase c + k)) ∈
        (augmentedPathGraph G (pgPathsOf G s t c st1.mem)).nonPathArcs) ∧
    (∀ (j : Fin lam) (u v : Fin n),
      (u, v) ∈ (augmentedPathGraph G (pgPathsOf G s t c st1.mem)).nonPathArcs →
      ∀ (kv : ℕ) (hkv : kv < (pgPathsOf G s t c st1.mem j).length),
        (pgPathsOf G s t c st1.mem j)[kv]'hkv = v →
        ∃ (kv' : ℕ) (hkv' : kv' < (pgPathsOf G s t c st1.mem j).length),
          kv ≤ kv' ∧
          ∃ k < res.2,
            pgVertAt s st2.mem (pgNpSrcBase c + k) = u ∧
            pgVertAt s st2.mem (pgNpDstBase c + k) =
              (pgPathsOf G s t c st1.mem j)[kv']'hkv') := by
  dsimp only
  set lam := minCutSize G s t
  set m := (arcSet G).card
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  have hlam_le_m : lam ≤ m := pgMinCutSize_le_card_arcSet G hst
  have hinv0 : PGPropPathInv G s t c posEnd st1.mem snap 0 0 st1.mem :=
    { hidx_le := Nat.zero_le _
      hnp_le := Nat.zero_le _
      hframe := fun _ _ => rfl
      hvis_lt := fun v => by have := hvis1 v; omega
      hnp_lt := fun _ h => by omega
      hnp_valid := fun _ h => by omega
      hright := fun _ h => by omega }
  have hloop : ∀ (fuel idx np : ℕ) (s_in : Memory.State),
      lam - idx ≤ fuel →
      PGPropPathInv G s t c posEnd st1.mem snap idx np s_in.mem →
      let prog := boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) fuel (idx, np)
      let res := (Memory.spec 0).clientResult s_in prog
      let s_out := (Memory.spec 0).clientState s_in prog
      memoryCost prog s_in ≤
        2 * (lam - idx) + 3 * (posEnd - st1.mem (pgPathOffBase c + idx)) +
          11 * m * (lam - idx) ∧
      PGPropPathInv G s t c posEnd st1.mem snap lam res.2 s_out.mem := by
    intro fuel
    induction fuel with
    | zero =>
      intro idx np s_in hle hinv
      dsimp only
      have heq : idx = lam := by have := hinv.hidx_le; omega
      subst idx
      unfold boundedWhile; rw [clientResult_pure, clientState_pure, memoryCost_pure]
      exact ⟨Nat.zero_le _, hinv⟩
    | succ fuel ih =>
      intro idx np s_in hle hinv
      dsimp only
      by_cases hlt : idx < lam
      · set a1 := (Memory.spec 0).clientResult s_in (pgPropPathStep ((c, lam), (idx, np)))
        set s1 := (Memory.spec 0).clientState s_in (pgPropPathStep ((c, lam), (idx, np)))
        have hstep_res : (Memory.spec 0).clientResult s_in
            (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) (fuel + 1) (idx, np)) =
            (Memory.spec 0).clientResult s1
              (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) fuel a1) := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, clientResult_bind]
        have hstep_st : (Memory.spec 0).clientState s_in
            (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) (fuel + 1) (idx, np)) =
            (Memory.spec 0).clientState s1
              (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) fuel a1) := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, clientState_bind]
        have hstep_mc : memoryCost
            (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) (fuel + 1) (idx, np))
              s_in =
            memoryCost (pgPropPathStep ((c, lam), (idx, np))) s_in +
            memoryCost (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c,
              lam) fuel a1) s1 := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, memoryCost_bind']
        have hposS_eq : s_in.mem (pgPathOffBase c + idx) = st1.mem (pgPathOffBase c + idx) :=
          hinv.hframe _ (Or.inr (Or.inl ⟨by simp only [pgCtx_addrs]; omega,
            by simp only [pgCtx_addrs]; omega⟩))
        have hposE_eq : s_in.mem (pgPathOffBase c + (idx + 1)) =
            st1.mem (pgPathOffBase c + (idx + 1)) :=
          hinv.hframe _ (Or.inr (Or.inl ⟨by simp only [pgCtx_addrs]; omega,
            by simp only [pgCtx_addrs]; omega⟩))
        set posS := st1.mem (pgPathOffBase c + idx)
        set posE := st1.mem (pgPathOffBase c + (idx + 1))
        set dPos := ((c, (m + 2 + idx, posE)), (posS, np))
        have hstep_eval :
            a1 = (idx + 1, ((Memory.spec 0).clientResult s_in (pgPropPosLoop dPos)).2.2.2) ∧
            s1 = (Memory.spec 0).clientState s_in (pgPropPosLoop dPos) ∧
            memoryCost (pgPropPathStep ((c, lam), (idx, np))) s_in =
              2 + memoryCost (pgPropPosLoop dPos) s_in := by
          obtain ⟨hr, hs, hmc_s⟩ :=
            pgPropPathStep_eval (c := c) (nP := lam) (i := idx) (np := np) (st := s_in)
          rw [hposS_eq, hposE_eq, hm] at hr hs hmc_s
          exact ⟨hr, hs, hmc_s⟩
        obtain ⟨hnp_ge, hnp_le1, hmc1, hframe1, hvis1', hnp_old1, hnp_lt1, hnp_val1, hright_i⟩ :=
          pgPropPosLoop_spec hst hcm snap ⟨idx, hlt⟩ hinv.hnp_le hinv.hframe hinv.hvis_lt
            hinv.hnp_lt hinv.hnp_valid
        have hnp_ge' : np ≤ ((Memory.spec 0).clientResult s_in (pgPropPosLoop dPos)).2.2.2 := hnp_ge
        have hinv1 : PGPropPathInv G s t c posEnd st1.mem snap (idx + 1) a1.2 s1.mem := by
          rw [hstep_eval.1, hstep_eval.2.1]; dsimp only
          refine ⟨by omega, hnp_le1, hframe1, ?_, hnp_lt1, hnp_val1, ?_⟩
          · intro v
            have hv1 : ((Memory.spec 0).clientState s_in (pgPropPosLoop dPos)).mem
                (pgVisBase c + v.1) ≤ m + 2 + idx := hvis1' v
            dsimp only [m] at hv1
            omega
          · intro j hj u v huv kv hkv hgetv
            by_cases hjlt : j.1 < idx
            · obtain ⟨kv', hkv', hle_kv, k, hk, hsk, hdk⟩ :=
                hinv.hright j hjlt u v huv kv hkv hgetv
              refine ⟨kv', hkv', hle_kv, k, by omega, ?_, ?_⟩
              · rw [pgVertAt_congr s (hnp_old1 k hk).1]; exact hsk
              · rw [pgVertAt_congr s (hnp_old1 k hk).2]; exact hdk
            · have hjeq : j = ⟨idx, hlt⟩ := Fin.ext (by dsimp only; omega)
              subst hjeq
              exact hright_i u v huv kv hkv hgetv
        have ha1_eq : a1 = (idx + 1, a1.2) := by rw [hstep_eval.1]
        obtain ⟨hmc2, hinv2⟩ := ih (idx + 1) a1.2 s1 (by omega) hinv1
        rw [hstep_res, hstep_st, hstep_mc, ha1_eq]
        refine ⟨?_, hinv2⟩
        have hmono1 : posS ≤ posE := by have := snap.hoff_mono idx hlt; omega
        have hmono2 : posE ≤ posEnd := by
          rw [← snap.hoff_end]; exact snap.off_mono_le (by omega) le_rfl
        have hmul : 11 * m * (lam - idx) = 11 * m + 11 * m * (lam - (idx + 1)) := by
          have hsub : lam - idx = 1 + (lam - (idx + 1)) := by omega
          rw [hsub, Nat.mul_add, Nat.mul_one]
        have hmc1' : memoryCost (pgPropPosLoop dPos) s_in ≤ 3 * (posE - posS) + 11 * m := hmc1
        have hmc2' : memoryCost
            (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) fuel (idx + 1, a1.2)) s1 ≤
            2 * (lam - (idx + 1)) + 3 * (posEnd - posE) + 11 * m * (lam - (idx + 1)) := hmc2
        change memoryCost (pgPropPathStep ((c, lam), (idx, np))) s_in +
            memoryCost (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) fuel
              (idx + 1, a1.2)) s1 ≤ _
        rw [hstep_eval.2.2]
        omega
      · have heq : idx = lam := by have := hinv.hidx_le; omega
        subst idx
        have hdone :
            (Memory.spec 0).clientResult s_in
              (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) (fuel + 1) (lam, np)) =
              (lam, np) ∧
            (Memory.spec 0).clientState s_in
              (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) (fuel + 1) (lam, np)) =
              s_in ∧
            memoryCost
              (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) (fuel + 1) (lam, np))
              s_in = 0 := by
          unfold boundedWhile
          rw [ite_eq_right hlt, clientResult_pure, clientState_pure, memoryCost_pure]
          exact ⟨rfl, rfl, rfl⟩
        rw [hdone.1, hdone.2.1, hdone.2.2]
        exact ⟨Nat.zero_le _, hinv⟩
  obtain ⟨hmc_all, hfin⟩ := hloop c.m 0 0 st1 (by omega) hinv0
  rw [pgPropPathLoop_of_le (hm ▸ hlam_le_m)]
  have hmc_le : memoryCost
      (boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, lam) c.m (0, 0)) st1 ≤
      11 * m * (lam + 1) := by
    have h0 := snap.hoff0
    have hpos := snap.hpos_le
    rw [h0, Nat.sub_zero, Nat.sub_zero] at hmc_all
    have h1 : 2 * lam + 3 * posEnd ≤ 11 * m := by omega
    nlinarith
  exact ⟨hfin.hnp_le, hmc_le, hfin.hframe, hfin.hnp_valid, fun j => hfin.hright j j.2⟩

/-- Full end-to-end specification of `pgCore c`: given any maximum `0/1` flow in `sat[0..m-1]` and
zero-initialized scratch memory, `pgCore c` returns `λ = minCutSize G s t` in
`≤ 45 * (m * (λ + 1) + 1)` memory operations, encoding a pruned augmented `s`–`t` path graph `H'`
with `≤ m * λ` non-path shortcut arcs that has the exact same set of minimum `s`–`t` cuts as `G`. -/
theorem pgCore_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : PGCtx} (hcm : PGCtxMatch G s t c)
    {st : Memory.State} (hcsr : CSRValid G s t st.mem)
    (hmax : IsMaxUnitFlow G s t (hcsr.flowSet c.satBase))
    (hscr0 : ∀ a, c.scratchBase ≤ a → a < c.scratchBase + pgScratchSize n (arcSet G).card →
      st.mem a = 0) :
    let lam := minCutSize G s t
    let m := (arcSet G).card
    let res := (Memory.spec 0).clientResult st (pgCore c)
    let st' := (Memory.spec 0).clientState st (pgCore c)
    let P : Fin lam → List (Fin n) := fun i =>
      pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st'.mem i.1
    let npCount := st'.mem (pgNpCountAddr c)
    let npArcs := pgDecodeNonPathArcs s npCount (pgNpSrcBase c) (pgNpDstBase c) st'.mem
    let H' : AugmentedPathGraph (Fin n) :=
      { verts := pathVertSet P, s := s, t := t, height := lam, paths := P, nonPathArcs := npArcs }
    res = lam ∧
    memoryCost (pgCore c) st ≤ 45 * (m * (lam + 1) + 1) ∧
    (∀ a < c.scratchBase, st'.mem a = st.mem a) ∧
    (∀ a, c.scratchBase + pgScratchSize n m ≤ a → st'.mem a = st.mem a) ∧
    (∀ i : Fin lam, G.IsDipath s t (P i)) ∧
    Digraph.ArcDisjoint P ∧
    npCount ≤ m * lam ∧
    H'.nonPathArcs ⊆ (augmentedPathGraph G P).nonPathArcs ∧
    (∀ X : Finset (Fin n × Fin n), IsMinSTCut G s t X ↔ H'.IsMinCut X) := by
  dsimp only
  set lam := minCutSize G s t
  set m := (arcSet G).card
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  set s0 : Memory.State := ⟨Function.update st.mem (pgPathOffBase c) 0, st.frontier⟩
  set progA := boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c (c.m + 1) ((1, 1), 0)
  set rA := (Memory.spec 0).clientResult s0 progA
  set s1 := (Memory.spec 0).clientState s0 progA
  obtain ⟨hrA, hmcA, hpresA, hinvA⟩ := pgPhaseA_spec hst hcm hcsr hmax hscr0
  change rA.1.1 = lam + 1 at hrA
  have hmcA' : memoryCost progA s0 ≤ (18 * m + 14) * (lam + 1) := hmcA
  have hsnap : PGPhaseASnap G s t c rA.2 s1.mem := pgPhaseASnap_of_outerInv hinvA
  have hnum_eq : rA.1.1 - 1 = lam := by omega
  set rB := (Memory.spec 0).clientResult s1 (pgPropPathLoop (c, lam))
  set s2 := (Memory.spec 0).clientState s1 (pgPropPathLoop (c, lam))
  obtain ⟨hnp_le, hmcB, hframeB, hnp_valid, hrightB⟩ :=
    pgPropPathLoop_spec hst hcm hsnap hinvA.hvis_le
  have hmcB' : memoryCost (pgPropPathLoop (c, lam)) s1 ≤ 11 * m * (lam + 1) := hmcB
  set st' : Memory.State := ⟨Function.update s2.mem (pgNpCountAddr c) rB.2, s2.frontier⟩
  have hcore_eval :
      (Memory.spec 0).clientResult st (pgCore c) = lam ∧
      (Memory.spec 0).clientState st (pgCore c) = st' ∧
      memoryCost (pgCore c) st =
        2 + memoryCost progA s0 + memoryCost (pgPropPathLoop (c, lam)) s1 := by
    obtain ⟨hres, hst_c, hmc⟩ := pgCore_eval c st
    change (Memory.spec 0).clientResult st (pgCore c) = rA.1.1 - 1 at hres
    change (Memory.spec 0).clientState st (pgCore c) =
      ⟨Function.update ((Memory.spec 0).clientState s1 (pgPropPathLoop (c, rA.1.1 - 1))).mem
          (pgNpCountAddr c)
          ((Memory.spec 0).clientResult s1 (pgPropPathLoop (c, rA.1.1 - 1))).2,
        ((Memory.spec 0).clientState s1 (pgPropPathLoop (c, rA.1.1 - 1))).frontier⟩ at hst_c
    change memoryCost (pgCore c) st =
      2 + memoryCost progA s0 + memoryCost (pgPropPathLoop (c, rA.1.1 - 1)) s1 at hmc
    rw [hnum_eq] at hres hst_c hmc
    exact ⟨hres, hst_c, hmc⟩
  have hnpCount_eq : st'.mem (pgNpCountAddr c) = rB.2 := Function.update_self _ _ _
  have hst'_eq_s1 : ∀ a,
      (pgParVBase c ≤ a ∧ a < pgNpSrcBase c) → st'.mem a = s1.mem a := fun a ha => by
    dsimp only [st']; simp only [pgCtx_addrs] at ha ⊢
    rw [Function.update_of_ne (by omega)]
    exact hframeB a (Or.inr (Or.inl (by simp only [pgCtx_addrs]; exact ha)))
  have hP_eq : ∀ i : Fin lam,
      pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st'.mem i.1 =
      pgPathsOf G s t c s1.mem i := fun i => by
    rw [pgPathsOf_apply]
    refine pgDecodePath_congr s (pgPathOffBase c) (pgPathVertsBase c)
      (hst'_eq_s1 _ ⟨by simp only [pgCtx_addrs]; omega,
        by simp only [pgCtx_addrs]; have := pgMinCutSize_le_card_arcSet G hst; omega⟩)
      (hst'_eq_s1 _ ⟨by simp only [pgCtx_addrs]; omega,
        by simp only [pgCtx_addrs]; have := pgMinCutSize_le_card_arcSet G hst; omega⟩)
      fun p _ hp => hst'_eq_s1 _ ⟨by simp only [pgCtx_addrs]; omega, ?_⟩
    have hp_eq : st'.mem (pgPathOffBase c + (i.1 + 1)) = s1.mem (pgPathOffBase c + (i.1 + 1)) :=
      hst'_eq_s1 _ ⟨by simp only [pgCtx_addrs]; omega,
        by simp only [pgCtx_addrs]; have := pgMinCutSize_le_card_arcSet G hst; omega⟩
    have hp_le : s1.mem (pgPathOffBase c + (i.1 + 1)) ≤ rA.2 := by
      rw [← hsnap.hoff_end]; exact hsnap.off_mono_le (by omega) le_rfl
    have hpos_le' : rA.2 ≤ 2 * m := hsnap.hpos_le
    simp only [pgCtx_addrs]; rw [hm]; omega
  have hP_fun : (fun i : Fin lam =>
      pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) st'.mem i.1) =
      pgPathsOf G s t c s1.mem := funext hP_eq
  have hnp_eq_s2 : ∀ k < rB.2,
      st'.mem (pgNpSrcBase c + k) = s2.mem (pgNpSrcBase c + k) ∧
      st'.mem (pgNpDstBase c + k) = s2.mem (pgNpDstBase c + k) := fun k _ =>
    ⟨Function.update_of_ne (by simp only [pgCtx_addrs]; omega) _ _,
     Function.update_of_ne (by simp only [pgCtx_addrs]; omega) _ _⟩
  have hlam_le_m : lam ≤ m := pgMinCutSize_le_card_arcSet G hst
  have hmc_le : memoryCost (pgCore c) st ≤ 45 * (m * (lam + 1) + 1) := by
    rw [hcore_eval.2.2]
    by_cases hm0 : m = 0
    · have hlam0 : lam = 0 := by omega
      have hA0 : memoryCost progA s0 ≤ 14 := by simpa [hm0, hlam0] using hmcA'
      have hB0 : memoryCost (pgPropPathLoop (c, lam)) s1 = 0 := by
        have := hmcB'; rw [hm0] at this; omega
      omega
    · have h14 : 14 * (lam + 1) ≤ 14 * m * (lam + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 14 (by omega))
      have hring1 : (18 * m + 14) * (lam + 1) + 11 * m * (lam + 1) =
          29 * (m * (lam + 1)) + 14 * (lam + 1) := by ring
      have hring2 : 14 * m * (lam + 1) = 14 * (m * (lam + 1)) := by ring
      omega
  have hpres_lo : ∀ a < c.scratchBase, st'.mem a = st.mem a := fun a ha => by
    dsimp only [st']; simp only [pgCtx_addrs]
    rw [Function.update_of_ne (by omega)]
    exact (hframeB a (Or.inl (by simp only [pgCtx_addrs]; omega))).trans
      (hpresA a (Or.inl (by simp only [pgCtx_addrs]; omega)))
  have hpres_hi : ∀ a, c.scratchBase + pgScratchSize n m ≤ a → st'.mem a = st.mem a :=
    fun a ha => by
      dsimp only [st']; simp only [pgCtx_addrs, pgSize_addrs] at ha ⊢
      rw [Function.update_of_ne (by omega)]
      exact (hframeB a (Or.inr (Or.inr (by simp only [pgSize_addrs]; omega)))).trans
        (hpresA a (Or.inr (by simp only [pgCtx_addrs]; omega)))
  rw [hcore_eval.1, hcore_eval.2.1]
  have hsub_np : pgDecodeNonPathArcs s (st'.mem (pgNpCountAddr c)) (pgNpSrcBase c)
      (pgNpDstBase c) st'.mem ⊆ (augmentedPathGraph G (pgPathsOf G s t c s1.mem)).nonPathArcs := by
    intro e he
    rw [hnpCount_eq, mem_pgDecodeNonPathArcs] at he
    obtain ⟨k, hk', rfl⟩ := he
    rw [pgVertAt_congr s (hnp_eq_s2 k hk').1, pgVertAt_congr s (hnp_eq_s2 k hk').2]
    exact hnp_valid k hk'
  have hsame : ∀ X : Finset (Fin n × Fin n),
      IsMinSTCut G s t X ↔
      ({ verts := pathVertSet (pgPathsOf G s t c s1.mem), s := s, t := t, height := lam,
         paths := pgPathsOf G s t c s1.mem,
         nonPathArcs := pgDecodeNonPathArcs s (st'.mem (pgNpCountAddr c)) (pgNpSrcBase c)
           (pgNpDstBase c) st'.mem } : AugmentedPathGraph (Fin n)).IsMinCut X := by
    refine prunedAugPathGraph_same_minCuts hsnap.hpaths hsnap.hdisj _ rfl rfl rfl rfl HEq.rfl
      hsub_np ?_
    intro u v huv j kv hkv hgetv
    obtain ⟨kv', hkv', hle, k, hk, hsk, hdk⟩ := hrightB j u v huv kv hkv hgetv
    refine ⟨kv', hkv', hle, ?_⟩
    rw [hnpCount_eq, mem_pgDecodeNonPathArcs]
    refine ⟨k, hk, Prod.ext ?_ ?_⟩
    · rw [pgVertAt_congr s (hnp_eq_s2 k hk).1]; exact hsk
    · rw [pgVertAt_congr s (hnp_eq_s2 k hk).2]; exact hdk
  rw [hP_fun]
  exact ⟨rfl, hmc_le, hpres_lo, hpres_hi,
    fun i => by rw [hP_eq i]; exact hsnap.hpaths i,
    hsnap.hdisj, hnpCount_eq ▸ hnp_le, hsub_np, hsame⟩

/-! ### Part 2: Modular & Concrete Lemma 4.10 (`lemma:stPathGraphConstruction`) -/

/-- **Modular Lemma 4.10 (`lemma:stPathGraphConstruction`, `main.tex:1022-1036`)**:
given any uniform `Basis.exact` Word-RAM unit-capacity max-flow subroutine `flowProg` running in
`T_flow n m λ` memory operations, composing `flowProg` with `pgCore` yields a uniform `Basis.exact`
Word-RAM algorithm running in `O(T_flow n m λ + m * (λ + 1) + 1)` instructions that constructs a
pruned augmented `s`–`t` path graph `H'` of `G` with `λ` arc-disjoint simple `s`–`t` dipaths,
`≤ m * λ` non-path shortcut arcs, and the exact same set of minimum `s`–`t` cuts as `G`. -/
theorem lemma_4_10_stPathGraphConstruction_of_maxFlow
    (flowProg : Unit → Memory.Prog ℕ)
    (T_flow : ℕ → ℕ → ℕ → ℕ)
    (frontierBound wordBound : ℕ → ℕ → ℕ)
    (P_flow : ℕ → Unit → Memory.State → Prop)
    (hFlowReal : Realizes .exact flowProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ)) P_flow (fun _ _ => 0))
    (hFlowSpec : ∀ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
      let m := (arcSet G).card
      let st0 := Memory.State.init (encodeCSRDigraph G s t)
      let satBase := (Memory.spec 0).clientResult st0 (flowProg ())
      let st1 := (Memory.spec 0).clientState st0 (flowProg ())
      s ≠ t → Fits w (wordBound n m) →
      P_flow w () st0 ∧
      (Memory.spec w).ValidHistory st0 ((Memory.spec w).clientHistory st0 (flowProg ())) ∧
      memoryCost (flowProg ()) st0 ≤ T_flow n m (minCutSize G s t) ∧
      7 + 2 * n + 3 * m ≤ satBase ∧
      satBase + m ≤ st1.frontier ∧
      st1.frontier ≤ frontierBound n m ∧
      Fits w (frontierBound n m + pgScratchSize n m + 4) ∧
      Fits w (7 + 2 * n + 3 * m + 2) ∧
      (∀ a, st1.frontier ≤ a → st1.mem a = 0) ∧
      ∃ hcsr1 : CSRValid G s t st1.mem, IsMaxUnitFlow G s t (hcsr1.flowSet satBase)) :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        let m := (arcSet G).card
        let lam := minCutSize G s t
        s ≠ t → Fits w (wordBound n m) →
        ∃ (y : Data R) (steps scratchBase : ℕ),
          let c : PGCtx := ⟨n, m, s.1, t.1, 0, scratchBase⟩
          let P : Fin lam → List (Fin n) := fun i =>
            pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) y.mem i.1
          let npCount := y.mem (pgNpCountAddr c)
          let H' : AugmentedPathGraph (Fin n) :=
            { verts := pathVertSet P, s := s, t := t, height := lam, paths := P,
              nonPathArcs :=
                pgDecodeNonPathArcs s npCount (pgNpSrcBase c) (pgNpDstBase c) y.mem }
          Runs w prog (State.init (encodeCSRDigraph G s t)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt lam ∧
          steps + 1 ≤ C * (T_flow n m lam + m * (lam + 1) + 1) ∧
          (∀ i : Fin lam, G.IsDipath s t (H'.paths i)) ∧
          Digraph.ArcDisjoint H'.paths ∧
          H'.nonPathArcs.card ≤ m * lam ∧
          H'.nonPathArcs ⊆ (augmentedPathGraph G H'.paths).nonPathArcs ∧
          (∀ X : Finset (Fin n × Fin n), IsMinSTCut G s t X ↔ H'.IsMinCut X) := by
  have hReal := pgComposedProg_realizes flowProg P_flow hFlowReal
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    hReal.exists_standard_init_program_state_from_words 0
  refine ⟨R, 52 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n G _ s t w
  dsimp only
  intro hst hw
  set m := (arcSet G).card
  set lam := minCutSize G s t
  set L := encodeCSRDigraph G s t
  set st0 := Memory.State.init L
  set satBase := (Memory.spec 0).clientResult st0 (flowProg ())
  set st1 := (Memory.spec 0).clientState st0 (flowProg ())
  obtain ⟨hPflow, hvhFlow, hmcFlow, hsat_ge, hsat_fr, hfr1_le, hfits_fr, hfits_csr, hzero1,
    hcsr1, hmax1⟩ := hFlowSpec G s t w hst hw
  change memoryCost (flowProg ()) st0 ≤ T_flow n m lam at hmcFlow
  change 7 + 2 * n + 3 * m ≤ satBase at hsat_ge
  change satBase + m ≤ st1.frontier at hsat_fr
  change st1.frontier ≤ frontierBound n m at hfr1_le
  change Fits w (frontierBound n m + pgScratchSize n m + 4) at hfits_fr
  change Fits w (7 + 2 * n + 3 * m + 2) at hfits_csr
  change ∀ a, st1.frontier ≤ a → st1.mem a = 0 at hzero1
  set c : PGCtx := ⟨n, m, s.1, t.1, satBase, st1.frontier⟩
  set stAlloc : Memory.State := ⟨st1.mem, st1.frontier + pgScratchSize n m⟩
  have hcm : PGCtxMatch G s t c := ⟨rfl, rfl, rfl, rfl, hsat_ge, hsat_fr⟩
  have hlay : PGLayout c stAlloc.frontier := ⟨hsat_ge, hsat_fr, le_rfl⟩
  have hfit_fr1 : Fits w (st1.frontier + pgScratchSize n m + 4) := hfits_fr.of_le (by omega)
  have hfit_sat : Fits w (satBase + m + 1) := hfits_fr.of_le (by omega)
  have hfits_c : PGCtxFits w c :=
    ⟨hfits_csr, hfit_sat, hfit_fr1.of_le (by dsimp only [c]; omega)⟩
  have hlenFits : Fits w (L.length + 1) :=
    hfits_csr.of_le (by rw [length_encodeCSRDigraph]; omega)
  have hinFits : InputFits w L := inputFits_encodeCSRDigraph G s t (hfits_csr.of_le (by omega))
  have hsafe :
      P_flow w () st0 ∧
      Fits w (st1.frontier + pgScratchSize (st1.mem 1) (st1.mem 2) + 4) ∧
      Fits w (7 + 2 * st1.mem 1 + 3 * st1.mem 2 + 2) ∧
      Fits w (satBase + st1.mem 2 + 1) := by
    rw [hcsr1.h_n, hcsr1.h_m]
    exact ⟨hPflow, hfit_fr1, hfits_csr, hfit_sat⟩
  obtain ⟨hres_eq, hst_eq, hmc_eq, hvh_of⟩ :=
    pgComposedProg_run (flowProg := flowProg) (w := w) (st0 := st0)
      hcsr1.h_n hcsr1.h_m hcsr1.h_s hcsr1.h_t
  change (Memory.spec 0).clientResult st0 (pgComposedProg flowProg ()) =
    (Memory.spec 0).clientResult stAlloc (pgCore c) at hres_eq
  change (Memory.spec 0).clientState st0 (pgComposedProg flowProg ()) =
    (Memory.spec 0).clientState stAlloc (pgCore c) at hst_eq
  change memoryCost (pgComposedProg flowProg ()) st0 =
    memoryCost (flowProg ()) st0 + 5 + memoryCost (pgCore c) stAlloc at hmc_eq
  have hvh : (Memory.spec w).ValidHistory st0
      ((Memory.spec w).clientHistory st0 (pgComposedProg flowProg ())) :=
    hvh_of hvhFlow (by change 4 < st1.frontier; omega)
      (hfit_fr1.of_le (by change st1.frontier + pgScratchSize n m ≤ _; omega)) hlay hfits_c
  obtain ⟨y, steps, hruns, hhalt, hmem_eq, _, hbound⟩ :=
    hprog w () L (fun j => Fin.elim0 j) (Nat.zero_le _) hlenFits hinFits hsafe hvh
  rw [clientState_width w (pgComposedProg flowProg ())] at hmem_eq
  rw [clientResult_width w (pgComposedProg flowProg ())] at hhalt
  obtain ⟨hres_core, hmc_core, _, _, hdip, hdisj, hnp_le, hsub_np, hsame⟩ :=
    pgCore_spec (st := stAlloc) hst hcm hcsr1 hmax1 (fun a ha _ => hzero1 a ha)
  have hmc_core' : memoryCost (pgCore c) stAlloc ≤ 45 * (m * (lam + 1) + 1) := hmc_core
  have hsteps : steps + 1 ≤ (52 * C₀ + 2) * (T_flow n m lam + m * (lam + 1) + 1) := by
    calc steps + 1
        ≤ C₀ * (memoryCost (pgComposedProg flowProg ()) st0 + 0 + 1) + 1 := hbound
      _ ≤ C₀ * (T_flow n m lam + 45 * (m * (lam + 1) + 1) + 6) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (by rw [hmc_eq]; omega)) 1
      _ ≤ (52 * C₀ + 2) * (T_flow n m lam + m * (lam + 1) + 1) := by nlinarith
  have hmem_core : y.mem = ((Memory.spec 0).clientState stAlloc (pgCore c)).mem := by
    rw [← hst_eq]; exact congrArg Memory.State.mem hmem_eq
  rw [hres_eq, hres_core] at hhalt
  refine ⟨y, steps, st1.frontier, hruns, hhalt, hsteps, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hmem_core, pgCtx_addrs, c] using hdip
  · simpa only [hmem_core, pgCtx_addrs, c] using hdisj
  · rw [hmem_core]
    refine (card_pgDecodeNonPathArcs_le s _ _ _ _).trans ?_
    simpa only [pgCtx_addrs, c] using hnp_le
  · simpa only [hmem_core, pgCtx_addrs, c] using hsub_np
  · simpa only [hmem_core, pgCtx_addrs, c] using hsame

/-- **Concrete Lemma 4.10 (`lemma:stPathGraphConstruction`, `main.tex:1022-1036`)**:
there is a uniform `Basis.exact` Word-RAM algorithm that, given any CSR-encoded digraph `(G, s, t)`
with `s ≠ t` at word bound `pgWordBound n m = 12 * n + 9 * m + 2 * m² + 20`, runs in
`O(m * (λ + 1) + 1)` instructions and outputs a pruned augmented `s`–`t` path graph `H'` of `G`
having `λ = minCutSize G s t` arc-disjoint simple `s`–`t` dipaths, `≤ m * λ` non-path shortcut
arcs, and the exact same set of minimum `s`–`t` cuts as `G`. -/
theorem lemma_4_10_stPathGraphConstruction :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        let m := (arcSet G).card
        let lam := minCutSize G s t
        s ≠ t → Fits w (pgWordBound n m) →
        ∃ (y : Data R) (steps scratchBase : ℕ),
          let c : PGCtx := ⟨n, m, s.1, t.1, 0, scratchBase⟩
          let P : Fin lam → List (Fin n) := fun i =>
            pgDecodePath s (pgPathOffBase c) (pgPathVertsBase c) y.mem i.1
          let npCount := y.mem (pgNpCountAddr c)
          let H' : AugmentedPathGraph (Fin n) :=
            { verts := pathVertSet P, s := s, t := t, height := lam, paths := P,
              nonPathArcs :=
                pgDecodeNonPathArcs s npCount (pgNpSrcBase c) (pgNpDstBase c) y.mem }
          Runs w prog (State.init (encodeCSRDigraph G s t)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt lam ∧
          steps + 1 ≤ C * (m * (lam + 1) + 1) ∧
          (∀ i : Fin lam, G.IsDipath s t (H'.paths i)) ∧
          Digraph.ArcDisjoint H'.paths ∧
          H'.nonPathArcs.card ≤ m * lam ∧
          H'.nonPathArcs ⊆ (augmentedPathGraph G H'.paths).nonPathArcs ∧
          (∀ X : Finset (Fin n × Fin n), IsMinSTCut G s t X ↔ H'.IsMinCut X) := by
  obtain ⟨R, C₀, pc, hC₀, prog, hspec⟩ :=
    lemma_4_10_stPathGraphConstruction_of_maxFlow unitMaxFlowProg
      (fun _ m lam => 55 * (m * (lam + 1) + 1))
      (fun n m => (7 + 2 * n + 3 * m) + mfScratchSize n m)
      pgWordBound
      (fun w _ s =>
        Fits w (s.frontier + mfScratchSize (s.mem 1) (s.mem 2) + 2) ∧
        Fits w (7 + 2 * s.mem 1 + 3 * s.mem 2 + 2))
      unitMaxFlowProg_realizes
      (fun {n} G _ s t w hst hw => by
        have hw' : Fits w (disjointWordBound n (arcSet G).card) :=
          hw.of_le (by simp only [mfSize_addrs, pgSize_addrs]; omega)
        obtain ⟨hsafe, hvh, hmc, hsat, hsat_fr, hfr_le, _, hfits_csr, hzero, hcsr1, hmax1⟩ :=
          unitMaxFlowProg_spec G s t w hst hw'
        exact ⟨hsafe, hvh, hmc, hsat, hsat_fr, hfr_le,
          hw.of_le (by simp only [mfSize_addrs, pgSize_addrs]; omega),
          hfits_csr, hzero, hcsr1, hmax1⟩)
  refine ⟨R, 56 * C₀, pc, by omega, prog, ?_⟩
  intro n G _ s t w
  dsimp only
  intro hst hw
  obtain ⟨y, steps, scratchBase, hruns, hhalt, hsteps, hdip, hdisj, hcard, hsub, hsame⟩ :=
    hspec G s t w hst hw
  refine ⟨y, steps, scratchBase, hruns, hhalt, ?_, hdip, hdisj, hcard, hsub, hsame⟩
  have h1 : 55 * ((arcSet G).card * (minCutSize G s t + 1) + 1) +
      (arcSet G).card * (minCutSize G s t + 1) + 1 ≤
      56 * ((arcSet G).card * (minCutSize G s t + 1) + 1) := by nlinarith
  have h2 := hsteps.trans (Nat.mul_le_mul_left C₀ h1)
  nlinarith

end Papers.arxiv_2303_07290
