module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.WordRAM.LCPTreePopProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM LCP-Interval Tree Construction (`lcpTreeProg`)

Certified `Memory.Prog` implementation (`Realizes .exact`, zero local work) of the single-pass
monotone-stack LCP-interval tree builder `buildLCPTree`, running in at most `33 * n + 9` memory
operations (amortized via `memoryCost_iterate_le_potential` with potential `Φ(st) = 3 * st.sp`).

## Main definitions

* `Papers.arxiv_2307_01967.lcpTreeProg`, `Papers.arxiv_2307_01967.LCPTreeSafe`:
  monotone-stack `Memory.Prog` returning `t.numNodes` and writing `depth`, `parent`, `lb`, `rb`,
  `rep`, and `leafOfRank` into memory.

## Main results

* `Papers.arxiv_2307_01967.lcpTreeProg_realizes`: `Realizes .exact` with zero local work.
* `Papers.arxiv_2307_01967.lcpTreeProg_spec`: exact 1-to-1 agreement with
  `buildLCPTree d.n sa lcp` in at most `33 * d.n + 9` memory operations.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Single rank step (`lcpStep`), prefix loop, flush loop, and `lcpTreeProg` -/

private structure LCPStepState where
  r : ℕ
  v : ℕ
  sp : ℕ

private word_enc_structure encLCPStepState : LCPStepState where
  r : wordWords, v : wordWords, sp : wordWords

private instance : WordEncoding LCPStepState := ⟨3, encLCPStepState⟩

private def lcpStep (x : LCPTreeArgs × LCPStepState) : Memory.Prog LCPStepState := do
  let d := x.1
  let st := x.2
  let pos ← Memory.read (d.saBase + st.r)
  let h ← Memory.read (d.lcpBase + st.r)
  let popRes ← lcpPopLoopProg (⟨d.depthBase, d.rbBase, d.stackBase, st.r, h⟩, st.sp)
  let mid ← lcpInternalProg (d, ⟨st.v, h, popRes.sp, popRes.lastPop⟩)
  Memory.write (d.depthBase + mid.v) (d.n - pos)
  Memory.write (d.parentBase + mid.v) mid.top
  Memory.write (d.lbBase + mid.v) st.r
  Memory.write (d.rbBase + mid.v) 0
  Memory.write (d.repBase + mid.v) pos
  Memory.write (d.leafBase + st.r) mid.v
  Memory.write (d.stackBase + mid.sp) mid.v
  pure ⟨st.r + 1, mid.v + 1, mid.sp + 1⟩

private abbrev LCPStepSafe (w : ℕ) (x : LCPTreeArgs × LCPStepState) (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let pos := s.mem (d.saBase + st.r)
  let h := s.mem (d.lcpBase + st.r)
  let pArgs : LCPPopArgs × ℕ := (⟨d.depthBase, d.rbBase, d.stackBase, st.r, h⟩, st.sp)
  let s₁ := (Memory.spec 0).clientState s (lcpPopLoopProg pArgs)
  let popRes := (Memory.spec 0).clientResult s (lcpPopLoopProg pArgs)
  let iArgs : LCPTreeArgs × LCPPopOut := (d, ⟨st.v, h, popRes.sp, popRes.lastPop⟩)
  let mid := (Memory.spec 0).clientResult s₁ (lcpInternalProg iArgs)
  pos ≤ d.n ∧ Fits w (d.saBase + st.r) ∧ Fits w (d.lcpBase + st.r) ∧
    LCPPopLoopSafe w pArgs s ∧ LCPInternalSafe w iArgs s₁ ∧
    Fits w (d.depthBase + mid.v) ∧ Fits w (d.parentBase + mid.v) ∧
    Fits w (d.lbBase + mid.v) ∧ Fits w (d.rbBase + mid.v) ∧
    Fits w (d.repBase + mid.v) ∧ Fits w (d.leafBase + st.r) ∧
    Fits w (d.stackBase + mid.sp) ∧ Fits w (st.r + 1) ∧
    Fits w (mid.v + 1) ∧ Fits w (mid.sp + 1)

private theorem lcpStep_realizes :
    Realizes .exact lcpStep (appendWords encLCPTreeArgs encLCPStepState) encLCPStepState
      LCPStepSafe (fun _ _ => 0) := by
  unfold lcpStep
  realize [lcpPopLoopProg_realizes, lcpInternalProg_realizes]
  all_goals
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    assumption

private def lcpPrefixProg (d : LCPTreeArgs) : Memory.Prog LCPStepState :=
  iterate lcpStep d d.n ⟨0, 1, 1⟩

private def LCPPrefixSafe (w : ℕ) (d : LCPTreeArgs) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe lcpStep LCPStepSafe w d d.n ⟨0, 1, 1⟩ s

private theorem lcpPrefixProg_realizes :
    Realizes .exact lcpPrefixProg encLCPTreeArgs encLCPStepState
      LCPPrefixSafe (fun _ _ => 0) := by
  unfold lcpPrefixProg
  realize [lcpStep_realizes]
  all_goals
    rcases h with ⟨h1, hit⟩
    first | exact h1 | exact hit

private def lcpFlushStep (x : LCPTreeArgs × ℕ) : Memory.Prog ℕ := do
  let u ← Memory.read (x.1.stackBase + (x.2 - 1))
  Memory.write (x.1.rbBase + u) (x.1.n - 1)
  pure (x.2 - 1)

private abbrev LCPFlushStepSafe (w : ℕ) (x : LCPTreeArgs × ℕ) (s : Memory.State) : Prop :=
  let u := s.mem (x.1.stackBase + (x.2 - 1))
  1 ≤ x.2 ∧ 1 ≤ x.1.n ∧ Fits w 1 ∧ Fits w (x.1.stackBase + (x.2 - 1)) ∧ Fits w (x.1.rbBase + u)

private theorem lcpFlushStep_realizes :
    Realizes .exact lcpFlushStep (appendWords encLCPTreeArgs wordWords) wordWords
      LCPFlushStepSafe (fun _ _ => 0) := by
  unfold lcpFlushStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _⟩
    assumption

private def lcpFlushProg (x : LCPTreeArgs × ℕ) : Memory.Prog ℕ :=
  iterate lcpFlushStep x.1 x.2 x.2

private def LCPFlushSafe (w : ℕ) (x : LCPTreeArgs × ℕ) (s : Memory.State) : Prop :=
  iterationSafe lcpFlushStep LCPFlushStepSafe w x.1 x.2 x.2 s

private theorem iterationSafe_fst_lcp {α β γ : Type} (step : α × γ → Memory.Prog γ)
    (safe : ℕ → α × γ → Memory.State → Prop) (w : ℕ) (x : α × β) (m : ℕ) (st : γ)
    (s : Memory.State) (h : iterationSafe step safe w x.1 m st s) :
    iterationSafe (fun p : (α × β) × γ => step (p.1.1, p.2))
      (fun w p s => safe w (p.1.1, p.2) s) w x m st s := by
  induction m generalizing st s with
  | zero => exact trivial
  | succ m ih => exact ⟨h.1, ih _ _ h.2⟩

private theorem lcpFlushProg_realizes :
    Realizes .exact lcpFlushProg (appendWords encLCPTreeArgs wordWords) wordWords
      LCPFlushSafe (fun _ _ => 0) := by
  unfold lcpFlushProg
  realize [lcpFlushStep_realizes]
  exact iterationSafe_fst_lcp lcpFlushStep LCPFlushStepSafe _ _ _ _ _ h

public section

/-- Linear-time monotone-stack `Memory.Prog` realizing `buildLCPTree`, returning `t.numNodes`
and storing `depth`, `parent`, `lb`, `rb`, `rep`, and `leafOfRank` in the output buffers. -/
def lcpTreeProg (d : LCPTreeArgs) : Memory.Prog ℕ := do
  if d.n = 0 then
    pure 1
  else
    Memory.write d.depthBase 0
    Memory.write d.parentBase 0
    Memory.write d.lbBase 0
    Memory.write d.rbBase 0
    Memory.write d.repBase 0
    Memory.write d.stackBase 0
    let stEnd ← lcpPrefixProg d
    let _ ← lcpFlushProg (d, stEnd.sp)
    pure stEnd.v

/-- Safety precondition for `lcpTreeProg`. -/
def LCPTreeSafe (w : ℕ) (d : LCPTreeArgs) (s : Memory.State) : Prop :=
  Fits w 1 ∧
    (d.n ≠ 0 →
      let s₀ : Memory.State :=
        ⟨Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update s.mem d.depthBase 0) d.parentBase 0)
            d.lbBase 0) d.rbBase 0) d.repBase 0) d.stackBase 0, s.frontier⟩
      let s₁ := (Memory.spec 0).clientState s₀ (lcpPrefixProg d)
      let stEnd := (Memory.spec 0).clientResult s₀ (lcpPrefixProg d)
      LCPPrefixSafe w d s₀ ∧ LCPFlushSafe w (d, stEnd.sp) s₁)

/-- `realize` certificate for `lcpTreeProg` (`Realizes .exact`, zero local work). -/
theorem lcpTreeProg_realizes :
    Realizes .exact lcpTreeProg encLCPTreeArgs wordWords LCPTreeSafe (fun _ _ => 0) := by
  unfold lcpTreeProg
  realize [lcpPrefixProg_realizes, lcpFlushProg_realizes]
  all_goals
    rcases h with ⟨h1, hne⟩
    first
    | exact h1
    | exact (hne (by assumption)).1
    | exact (hne (by assumption)).2

end

/-! ### Prefix-loop invariant, single-step specification, and `lcpTreeProg_spec` -/

private def LCPPrefixInv (d : LCPTreeArgs) (sa lcp : List ℕ) (s₀ : Memory.State)
    (rem : ℕ) (st : LCPStepState) (s : Memory.State) : Prop :=
  st.r + rem = d.n ∧
  (st.r = 0 → st.v = 1) ∧
  (0 < st.r → st.v ≤ 2 * st.r) ∧
  s.frontier = s₀.frontier ∧
  (∀ a, ¬(d.depthBase ≤ a ∧ a < d.stackBase + 2 * d.n) → s.mem a = s₀.mem a) ∧
  LCPStateMatches d (lcpTreePrefix d.n sa lcp st.r) st.r st.v st.sp s

private theorem lcpLeaf_upd7_props (d : LCPTreeArgs) (hl : LCPTreeLayout d)
    {r v sp depVal topVal posVal : ℕ} (hr : r < d.n) (hv : v < 2 * d.n) (hsp : sp ≤ v)
    (mem : ℕ → ℕ) :
    let m3 : ℕ → ℕ :=
      Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update mem
          (d.depthBase + v) depVal) (d.parentBase + v) topVal)
          (d.lbBase + v) r) (d.rbBase + v) 0)
          (d.repBase + v) posVal) (d.leafBase + r) v) (d.stackBase + sp) v
    (∀ a, ¬(d.depthBase ≤ a ∧ a < d.stackBase + 2 * d.n) → m3 a = mem a) ∧
    (∀ u < v + 1, m3 (d.depthBase + u) = if u = v then depVal else mem (d.depthBase + u)) ∧
    (∀ u < v + 1, m3 (d.parentBase + u) = if u = v then topVal else mem (d.parentBase + u)) ∧
    (∀ u < v + 1, m3 (d.lbBase + u) = if u = v then r else mem (d.lbBase + u)) ∧
    (∀ u < v + 1, m3 (d.rbBase + u) = if u = v then 0 else mem (d.rbBase + u)) ∧
    (∀ u < v + 1, m3 (d.repBase + u) = if u = v then posVal else mem (d.repBase + u)) ∧
    (∀ j < r + 1, m3 (d.leafBase + j) = if j = r then v else mem (d.leafBase + j)) ∧
    (∀ j < sp + 1, m3 (d.stackBase + j) = if j = sp then v else mem (d.stackBase + j)) := by
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ := hl
  intro m3
  have hne : ∀ a, a ≠ d.depthBase + v → a ≠ d.parentBase + v → a ≠ d.lbBase + v →
      a ≠ d.rbBase + v → a ≠ d.repBase + v → a ≠ d.leafBase + r → a ≠ d.stackBase + sp →
      m3 a = mem a := fun a h1 h2 h3 h4 h5 h6 h7 => by
    dsimp only [m3]
    rw [Function.update_of_ne h7, Function.update_of_ne h6, Function.update_of_ne h5,
      Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1]
  refine ⟨fun a ha =>
      hne a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun u hu => by
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, m3]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      · simp only [ite_eq_right huv]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun u hu => by
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, m3]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · simp only [ite_eq_right huv]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun u hu => by
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, m3]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      · simp only [ite_eq_right huv]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun u hu => by
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, m3]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · simp only [ite_eq_right huv]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun u hu => by
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, m3]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · simp only [ite_eq_right huv]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun j hj => by
      by_cases hjr : j = r
      · subst hjr; simp only [↓reduceIte, m3]
        rw [Function.update_of_ne (by omega), Function.update_self]
      · simp only [ite_eq_right hjr]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun j hj => by
      by_cases hjs : j = sp
      · subst hjs; simp only [↓reduceIte, m3]; exact Function.update_self _ _ _
      · simp only [ite_eq_right hjs]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

private theorem lcpStep_spec {w : ℕ} (d : LCPTreeArgs) {sa lcp : List ℕ} {s₀ : Memory.State}
    (hl : LCPTreeLayout d)
    (hsa_len : sa.length = d.n) (hlcp_len : lcp.length = d.n)
    (hlcp0 : lcp.getD 0 0 = 0)
    (hsa_le : ∀ i < d.n, sa.getD i 0 ≤ d.n)
    (hlcp_le : ∀ i < d.n, lcp.getD i 0 ≤ d.n)
    (hsa_mem : Block.HoldsList d.saBase sa s₀.mem)
    (hlcp_mem : Block.HoldsList d.lcpBase lcp s₀.mem)
    (hfr : d.stackBase + 2 * d.n ≤ s₀.frontier)
    (hfit_end : Fits w (d.stackBase + 2 * d.n))
    (hfit_n : Fits w (2 * d.n + 1)) :
    ∀ rem st s, LCPPrefixInv d sa lcp s₀ (rem + 1) st s →
      LCPStepSafe w (d, st) s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (lcpStep (d, st))) ∧
        LCPPrefixInv d sa lcp s₀ rem ((Memory.spec 0).clientResult s (lcpStep (d, st)))
          ((Memory.spec 0).clientState s (lcpStep (d, st))) ∧
        memoryCost (lcpStep (d, st)) s +
          3 * ((Memory.spec 0).clientResult s (lcpStep (d, st))).sp ≤
          28 + 3 * st.sp := by
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ := hl
  have hfit1 : Fits w 1 := hfit_n.of_le (by omega)
  have hfe : ∀ m ≤ d.stackBase + 2 * d.n, Fits w m := fun _ h => hfit_end.of_le h
  have hfn : ∀ m ≤ 2 * d.n + 1, Fits w m := fun _ h => hfit_n.of_le h
  intro rem st s ⟨hsum, hv0, hvr, hsfr, hframe, hmat⟩
  obtain ⟨hsd, hsp_s, hslb, hsrb, hsrep, hsleaf, hsp_len, hv1, hsp1, hspv, hd0, hlast, hmem, hbd,
    hm_d, hm_p, hm_lb, hm_rb, hm_rep, hm_leaf, hm_stk⟩ := hmat
  set stP := lcpTreePrefix d.n sa lcp st.r
  have hr_lt : st.r < d.n := by omega
  have hv_le2n : st.v ≤ 2 * d.n := by
    rcases Nat.eq_zero_or_pos st.r with hr0 | hrp
    · have := hv0 hr0; omega
    · have := hvr hrp; omega
  have hpos_m : s.mem (d.saBase + st.r) = sa.getD st.r 0 := by
    rw [hframe _ (by omega), hsa_mem.get st.r (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hh_m : s.mem (d.lcpBase + st.r) = lcp.getD st.r 0 := by
    rw [hframe _ (by omega), hlcp_mem.get st.r (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  set pos := sa.getD st.r 0
  set h := lcp.getD st.r 0
  have hpos_le : pos ≤ d.n := hsa_le st.r hr_lt
  have hh_le : h ≤ d.n := hlcp_le st.r hr_lt
  -- Substep A: `lcpPopLoopProg`
  let pArgs : LCPPopArgs := ⟨d.depthBase, d.rbBase, d.stackBase, st.r, h⟩
  have hr_pop : ∀ u ∈ stP.stack, h < stP.depth.getD u 0 → 1 ≤ st.r := by
    intro u hu hgt
    rcases Nat.eq_zero_or_pos st.r with hr0 | hrp
    · have hst0 : stP = lcpTreeInit d.n := by simp [stP, hr0, lcpTreePrefix_zero]
      have hu0 : u = 0 := by simpa [hst0, lcpTreeInit_stack] using hu
      subst hu0; omega
    · exact hrp
  obtain ⟨hsf_p, hv_p, hmc_p, hfr_p, hmod_p, hsp1_eq, hlp_eq, hsp1_ge, hsp1_le, hlp_lt,
    hpd, hpp, hplb, hprep, hpleaf, hprb_sz, hplast, hpmem, hm1_rb, hm1_stk⟩ :=
    lcpPopLoopProg_spec d hl hr_lt hv_le2n hfr hfit_end hfit1 (hfn _ (by omega))
      hsp_len hsp1 hspv (by omega) hr_pop hsd hsp_s hslb hsrb hsrep hsleaf
      hd0 hlast hmem hm_d hm_rb hm_stk hsfr
  set s₁ := (Memory.spec 0).clientState s (lcpPopLoopProg (pArgs, st.sp)) with hs₁_def
  set popRes := (Memory.spec 0).clientResult s (lcpPopLoopProg (pArgs, st.sp)) with hpop_def
  set st1 := (lcpTreePop st.r h 0 stP).1 with hst1_def
  set lp := (lcpTreePop st.r h 0 stP).2 with hlp_def
  change memoryCost (lcpPopLoopProg (pArgs, st.sp)) s + 3 * popRes.sp ≤ 3 * st.sp + 2 at hmc_p
  change s₁.frontier = s₀.frontier at hfr_p
  change ∀ a, ¬(d.rbBase ≤ a ∧ a < d.rbBase + 2 * d.n) → s₁.mem a = s.mem a at hmod_p
  change popRes.sp = st1.stack.length at hsp1_eq
  change popRes.lastPop = lp at hlp_eq
  change 1 ≤ popRes.sp at hsp1_ge
  change popRes.sp ≤ st.sp at hsp1_le
  change ∀ u < st.v, s₁.mem (d.rbBase + u) = st1.rb.getD u 0 at hm1_rb
  change ∀ j < popRes.sp, s₁.mem (d.stackBase + j) = st1.stack.reverse.getD j 0 at hm1_stk
  change st1.depth = stP.depth at hpd
  change st1.parent = stP.parent at hpp
  change st1.lb = stP.lb at hplb
  change st1.rep = stP.rep at hprep
  change st1.leafOfRank = stP.leafOfRank at hpleaf
  change st1.rb.size = st.v at hprb_sz
  change st1.stack.getLast? = some 0 at hplast
  change ∀ u ∈ st1.stack, u < st.v at hpmem
  have hmat1 : LCPStateMatches d st1 st.r st.v popRes.sp s₁ :=
    ⟨hpd.symm ▸ hsd, hpp.symm ▸ hsp_s, hplb.symm ▸ hslb, hprb_sz, hprep.symm ▸ hsrep,
      hpleaf.symm ▸ hsleaf, hsp1_eq.symm, hv1, hsp1_ge, hsp1_le.trans hspv, hpd.symm ▸ hd0,
      hplast, hpmem, fun u hu => by rw [hplb, hprep]; exact hbd u hu,
      fun u hu => by rw [hmod_p _ (by omega), hpd]; exact hm_d u hu,
      fun u hu => by rw [hmod_p _ (by omega), hpp]; exact hm_p u hu,
      fun u hu => by rw [hmod_p _ (by omega), hplb]; exact hm_lb u hu,
      hm1_rb,
      fun u hu => by rw [hmod_p _ (by omega), hprep]; exact hm_rep u hu,
      fun j hj => by rw [hmod_p _ (by omega), hpleaf]; exact hm_leaf j hj,
      hm1_stk⟩
  -- Substep B: `lcpInternalProg` via `lcpInternal_spec`
  set st2 := lcpTreePopAndInternal st.r h stP with hst2_def
  have hst3_eq : lcpTreePrefix d.n sa lcp (st.r + 1) = lcpTreePushLeaf d.n st.r pos st2 := rfl
  have hst2_eq : st2 =
      if st1.depth.getD (st1.stack.headD 0) 0 < h then
        { depth := st1.depth.push h
          parent := (st1.parent.push (st1.stack.headD 0)).setIfInBounds lp st.v
          lb := st1.lb.push (st1.lb.getD lp 0)
          rb := st1.rb.push 0
          rep := st1.rep.push (st1.rep.getD lp 0)
          leafOfRank := st1.leafOfRank
          stack := st.v :: st1.stack }
      else st1 := by
    simp only [st2, lcpTreePopAndInternal_eq, ← hst1_def, ← hlp_def, hpd, hsd]
  have hnot_lt_zero : st.r = 0 → ¬ st1.depth.getD (st1.stack.headD 0) 0 < h := fun hr0 => by
    have : h = 0 := by simpa [h, hr0] using hlcp0
    omega
  have hv_step_bound :
      (if st1.depth.getD (st1.stack.headD 0) 0 < h then st.v + 1 else st.v) + 1 ≤
        2 * (st.r + 1) := by
    split_ifs with hlt
    · have hr_pos : 0 < st.r := by
        rcases Nat.eq_zero_or_pos st.r with hr0 | hrp
        · exact absurd hlt (hnot_lt_zero hr0)
        · exact hrp
      have := hvr hr_pos; omega
    · rcases Nat.eq_zero_or_pos st.r with hr0 | hrp
      · have := hv0 hr0; omega
      · have := hvr hrp; omega
  clear hst1_def hlp_def hst2_def
  clear_value st1 lp st2 stP
  obtain ⟨hsf_int, hv_int, hmc_int, hfr2, hmod2, hmv_bd, hmsp_le, hmsp_pop, hmtop_eq, hmtop_lt,
    hmat2⟩ := lcpInternal_spec d hl hr_lt hh_le hv_le2n hlp_lt hfr hfr_p hfit_end hfit_n hmat1
      hv_step_bound hst2_eq
  let iArgs : LCPTreeArgs × LCPPopOut := (d, ⟨st.v, h, popRes.sp, popRes.lastPop⟩)
  rw [← hlp_eq] at hsf_int hv_int hmc_int hfr2 hmod2 hmv_bd hmsp_le hmsp_pop hmtop_eq hmtop_lt hmat2
  set s₂ := (Memory.spec 0).clientState s₁ (lcpInternalProg iArgs) with hs₂_def
  set mid := (Memory.spec 0).clientResult s₁ (lcpInternalProg iArgs) with hmid_def
  change memoryCost (lcpInternalProg iArgs) s₁ ≤ 11 at hmc_int
  change s₂.frontier = s₀.frontier at hfr2
  change ∀ a, ¬(d.depthBase ≤ a ∧ a < d.stackBase + 2 * d.n) → s₂.mem a = s₁.mem a at hmod2
  change mid.v + 1 ≤ 2 * (st.r + 1) at hmv_bd
  change mid.sp ≤ mid.v at hmsp_le
  change mid.sp ≤ popRes.sp + 1 at hmsp_pop
  change mid.top = st2.stack.headD 0 at hmtop_eq
  change mid.top < mid.v at hmtop_lt
  change LCPStateMatches d st2 st.r mid.v mid.sp s₂ at hmat2
  obtain ⟨hsd2, hsp2_s, hslb2, hsrb2, hsrep2, hsleaf2, hsp2_len, hmv1, hmsp1, _, hd02, hlast2,
    hmem2, hbd2, hm2_d, hm2_p, hm2_lb, hm2_rb, hm2_rep, hm2_leaf, hm2_stk⟩ := hmat2
  have hmv_lt2n : mid.v < 2 * d.n := by omega
  have hmsp_lt2n : mid.sp < 2 * d.n := by omega
  -- Substep C: 7 leaf writes matching `lcpTreePushLeaf`
  let m3 : ℕ → ℕ :=
    Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s₂.mem
        (d.depthBase + mid.v) (d.n - pos)) (d.parentBase + mid.v) mid.top)
        (d.lbBase + mid.v) st.r) (d.rbBase + mid.v) 0)
        (d.repBase + mid.v) pos) (d.leafBase + st.r) mid.v) (d.stackBase + mid.sp) mid.v
  have hst_all : (Memory.spec 0).clientState s (lcpStep (d, st)) = ⟨m3, s₂.frontier⟩ := by
    unfold lcpStep; dsimp only
    rw [clientState_bind_read, hpos_m, clientState_bind_read, hh_m,
      clientState_bind, ← hs₁_def, ← hpop_def, clientState_bind, ← hs₂_def, ← hmid_def,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s (lcpStep (d, st)) =
      ⟨st.r + 1, mid.v + 1, mid.sp + 1⟩ := by
    unfold lcpStep; dsimp only
    rw [clientResult_bind_read, hpos_m, clientResult_bind_read, hh_m,
      clientResult_bind, ← hs₁_def, ← hpop_def, clientResult_bind, ← hs₂_def, ← hmid_def,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_pure]
  have hsf_all : LCPStepSafe w (d, st) s := by
    unfold LCPStepSafe; dsimp only; rw [hpos_m, hh_m, ← hs₁_def, ← hpop_def, ← hmid_def]
    exact ⟨hpos_le, hfe _ (by omega), hfe _ (by omega), hsf_p,
      hsf_int, hfe _ (by omega), hfe _ (by omega), hfe _ (by omega), hfe _ (by omega),
      hfe _ (by omega), hfe _ (by omega), hfe _ (by omega), hfn _ (by omega),
      hfn _ (by omega), hfn _ (by omega)⟩
  have hv_all : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (lcpStep (d, st))) := by
    unfold lcpStep; dsimp only
    refine validHistory_read_bind (by omega) ?_; rw [hpos_m]
    refine validHistory_read_bind (by omega) ?_; rw [hh_m]
    refine validHistory_bind_step hv_p ?_; rw [← hs₁_def, ← hpop_def]
    refine validHistory_bind_step hv_int ?_; rw [← hs₂_def, ← hmid_def]
    refine validHistory_write_bind (by omega) (hfn _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfn _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfn _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfn _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfn _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfn _ (by omega)) ?_
    exact validHistory_pure w _ _
  have hmc_all : memoryCost (lcpStep (d, st)) s + 3 * (mid.sp + 1) ≤ 28 + 3 * st.sp := by
    unfold lcpStep; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hpos_m,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hh_m,
      memoryCost_bind', ← hs₁_def, ← hpop_def, memoryCost_bind', ← hs₂_def, ← hmid_def,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
    change 1 + (1 + (memoryCost (lcpPopLoopProg (pArgs, st.sp)) s +
      (memoryCost (lcpInternalProg iArgs) s₁ +
        (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) + 3 * (mid.sp + 1) ≤ 28 + 3 * st.sp
    omega
  obtain ⟨hm3_out, hm3_d, hm3_p, hm3_lb, hm3_rb, hm3_rep, hm3_lf, hm3_stk⟩ :=
    lcpLeaf_upd7_props d hl hr_lt hmv_lt2n hmsp_le s₂.mem
      (depVal := d.n - pos) (topVal := mid.top) (posVal := pos)
  change ∀ a, ¬(d.depthBase ≤ a ∧ a < d.stackBase + 2 * d.n) → m3 a = s₂.mem a at hm3_out
  change ∀ u < mid.v + 1, m3 (d.depthBase + u) =
    if u = mid.v then d.n - pos else s₂.mem (d.depthBase + u) at hm3_d
  change ∀ u < mid.v + 1, m3 (d.parentBase + u) =
    if u = mid.v then mid.top else s₂.mem (d.parentBase + u) at hm3_p
  change ∀ u < mid.v + 1, m3 (d.lbBase + u) =
    if u = mid.v then st.r else s₂.mem (d.lbBase + u) at hm3_lb
  change ∀ u < mid.v + 1, m3 (d.rbBase + u) =
    if u = mid.v then 0 else s₂.mem (d.rbBase + u) at hm3_rb
  change ∀ u < mid.v + 1, m3 (d.repBase + u) =
    if u = mid.v then pos else s₂.mem (d.repBase + u) at hm3_rep
  change ∀ j < st.r + 1, m3 (d.leafBase + j) =
    if j = st.r then mid.v else s₂.mem (d.leafBase + j) at hm3_lf
  change ∀ j < mid.sp + 1, m3 (d.stackBase + j) =
    if j = mid.sp then mid.v else s₂.mem (d.stackBase + j) at hm3_stk
  clear_value m3
  refine ⟨hsf_all, hv_all, ?_, by rw [hres_all]; exact hmc_all⟩
  clear hs₁_def hpop_def hs₂_def hmid_def hsf_p hv_p hmc_p hsf_int hv_int hmc_int
    hsf_all hv_all hmc_all
  clear_value s₁ popRes s₂ mid pArgs iArgs
  rw [hst_all, hres_all]
  refine ⟨by dsimp only; omega, fun h => by dsimp only at h; omega, fun _ => hmv_bd, hfr2,
    fun a ha =>
      (hm3_out a ha).trans ((hmod2 a ha).trans ((hmod_p a (by omega)).trans (hframe a ha))),
    ?_⟩
  rw [hst3_eq, LCPStateMatches_iff, lcpTreePushLeaf_depth, lcpTreePushLeaf_parent,
    lcpTreePushLeaf_lb, lcpTreePushLeaf_rb, lcpTreePushLeaf_rep, lcpTreePushLeaf_leafOfRank,
    lcpTreePushLeaf_stack, hsd2, ← hmtop_eq]
  dsimp only
  clear hst_all hres_all hst3_eq hl hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8
  refine ⟨by simp [hsd2], by simp [hsp2_s], by simp [hslb2], by simp [hsrb2], by simp [hsrep2],
    by simp [hsleaf2], by simp [hsp2_len], Nat.le_succ_of_le hmv1, Nat.le_succ_of_le hmsp1,
    Nat.add_le_add_right hmsp_le 1,
    by rw [array_getD_push, ite_eq_right (by omega), hd02],
    by rw [List.getLast?_cons, hlast2]; rfl,
    fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hm
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hmem2 u hm),
    fun u hu => by
      rw [array_getD_push, hslb2, array_getD_push, hsrep2]
      by_cases huv : u = mid.v
      · subst huv; simp only [↓reduceIte]; exact ⟨by omega, hpos_le⟩
      · simp only [ite_eq_right huv]; exact hbd2 u (by omega),
    fun u hu => by
      rw [hm3_d u hu, array_getD_push, hsd2]
      by_cases huv : u = mid.v
      · simp [huv]
      · simp only [ite_eq_right huv]; exact hm2_d u (by omega),
    fun u hu => by
      rw [hm3_p u hu, array_getD_push, hsp2_s]
      by_cases huv : u = mid.v
      · simp [huv]
      · simp only [ite_eq_right huv]; exact hm2_p u (by omega),
    fun u hu => by
      rw [hm3_lb u hu, array_getD_push, hslb2]
      by_cases huv : u = mid.v
      · simp [huv]
      · simp only [ite_eq_right huv]; exact hm2_lb u (by omega),
    fun u hu => by
      rw [hm3_rb u hu, array_getD_push, hsrb2]
      by_cases huv : u = mid.v
      · simp [huv]
      · simp only [ite_eq_right huv]; exact hm2_rb u (by omega),
    fun u hu => by
      rw [hm3_rep u hu, array_getD_push, hsrep2]
      by_cases huv : u = mid.v
      · simp [huv]
      · simp only [ite_eq_right huv]; exact hm2_rep u (by omega),
    fun j hj => by
      rw [hm3_lf j hj, array_getD_setIfInBounds _ _ _ _ _ (by omega)]
      by_cases hjr : j = st.r
      · simp [hjr]
      · simp only [ite_eq_right hjr]; exact hm2_leaf j (by omega),
    fun j hj => by
      rw [hm3_stk j hj, list_reverse_getD_cons (by rw [hsp2_len]; exact hj), hsp2_len]
      by_cases hjm : j = mid.sp
      · simp [hjm]
      · simp only [ite_eq_right hjm]; exact hm2_stk j (by omega)⟩

public section

/-- **Complete Linear-Time Specification of `lcpTreeProg`**:
Given `0 < d.n`, `sa` and `lcp` of length `d.n` stored at `d.saBase` and `d.lcpBase` with
`lcp.getD 0 0 = 0` and entries `≤ d.n`, `lcpTreeProg d` computes `t := buildLCPTree d.n sa lcp`
in at most `33 * d.n + 9` memory operations, returning `t.numNodes`, preserving `s₀.frontier`
and all memory outside `[d.depthBase, d.stackBase + 2 * d.n)`. -/
theorem lcpTreeProg_spec {w : ℕ} (d : LCPTreeArgs) {sa lcp : List ℕ} {s₀ : Memory.State}
    (hl : LCPTreeLayout d) (hn : 0 < d.n)
    (hsa_len : sa.length = d.n) (hlcp_len : lcp.length = d.n)
    (hlcp0 : lcp.getD 0 0 = 0)
    (hsa_le : ∀ i < d.n, sa.getD i 0 ≤ d.n)
    (hlcp_le : ∀ i < d.n, lcp.getD i 0 ≤ d.n)
    (hsa_mem : Block.HoldsList d.saBase sa s₀.mem)
    (hlcp_mem : Block.HoldsList d.lcpBase lcp s₀.mem)
    (hfr : d.stackBase + 2 * d.n ≤ s₀.frontier)
    (hfit_end : Fits w (d.stackBase + 2 * d.n))
    (hfit_n : Fits w (2 * d.n + 1)) :
    let t := buildLCPTree d.n sa lcp
    let s' := (Memory.spec 0).clientState s₀ (lcpTreeProg d)
    let res := (Memory.spec 0).clientResult s₀ (lcpTreeProg d)
    LCPTreeSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (lcpTreeProg d)) ∧
      memoryCost (lcpTreeProg d) s₀ ≤ 33 * d.n + 9 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.depthBase ≤ a ∧ a < d.stackBase + 2 * d.n) → s'.mem a = s₀.mem a) ∧
      res = t.numNodes ∧
      (∀ u < t.numNodes, s'.mem (d.depthBase + u) = t.depth.getD u 0) ∧
      (∀ u < t.numNodes, s'.mem (d.parentBase + u) = t.parent.getD u 0) ∧
      (∀ u < t.numNodes, s'.mem (d.lbBase + u) = t.lb.getD u 0) ∧
      (∀ u < t.numNodes, s'.mem (d.rbBase + u) = t.rb.getD u 0) ∧
      (∀ u < t.numNodes, s'.mem (d.repBase + u) = t.rep.getD u 0) ∧
      (∀ r < d.n, s'.mem (d.leafBase + r) = t.leafOfRank.getD r 0) := by
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ := hl
  have hn_ne : d.n ≠ 0 := Nat.ne_of_gt hn
  have hfit1 : Fits w 1 := hfit_n.of_le (by omega)
  have hfe : ∀ m ≤ d.stackBase + 2 * d.n, Fits w m := fun _ h => hfit_end.of_le h
  have hfn : ∀ m ≤ 2 * d.n + 1, Fits w m := fun _ h => hfit_n.of_le h
  let m0 : ℕ → ℕ :=
    Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s₀.mem d.depthBase 0) d.parentBase 0)
        d.lbBase 0) d.rbBase 0) d.repBase 0) d.stackBase 0
  let s_init : Memory.State := ⟨m0, s₀.frontier⟩
  have hm0_out : ∀ a, ¬(d.depthBase ≤ a ∧ a < d.stackBase + 2 * d.n) → m0 a = s₀.mem a :=
    fun a ha => by
      dsimp only [m0]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  let Inv := LCPPrefixInv d sa lcp s₀
  let Φ : LCPStepState → Memory.State → ℕ := fun st _ => 3 * st.sp
  have hstep_all := lcpStep_spec d hl hsa_len hlcp_len hlcp0 hsa_le hlcp_le hsa_mem hlcp_mem
    hfr hfit_end hfit_n
  have hInv0 : Inv d.n ⟨0, 1, 1⟩ s_init := by
    dsimp only [Inv, LCPPrefixInv]
    rw [LCPStateMatches_iff]
    refine ⟨Nat.zero_add d.n, fun _ => rfl, fun h => by omega, rfl, hm0_out,
      rfl, rfl, rfl, rfl, rfl, by simp [lcpTreePrefix_zero, lcpTreeInit_leafOfRank], rfl, le_rfl,
      le_rfl, le_rfl, rfl, rfl,
      fun u hu => by simp [lcpTreePrefix_zero, lcpTreeInit_stack] at hu; omega,
      fun u hu => by
        have : u = 0 := by omega
        subst this; exact ⟨Nat.zero_le _, Nat.zero_le _⟩,
      fun u hu => by
        have : u = 0 := by omega
        subst this; dsimp only [s_init, m0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Nat.add_zero, Function.update_self]; rfl,
      fun u hu => by
        have : u = 0 := by omega
        subst this; dsimp only [s_init, m0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Nat.add_zero, Function.update_self]; rfl,
      fun u hu => by
        have : u = 0 := by omega
        subst this; dsimp only [s_init, m0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Nat.add_zero, Function.update_self]; rfl,
      fun u hu => by
        have : u = 0 := by omega
        subst this; dsimp only [s_init, m0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Nat.add_zero, Function.update_self]; rfl,
      fun u hu => by
        have : u = 0 := by omega
        subst this; dsimp only [s_init, m0]
        rw [Function.update_of_ne (by omega), Nat.add_zero, Function.update_self]; rfl,
      fun j hj => by omega,
      fun j hj => by
        have : j = 0 := by omega
        subst this; dsimp only [s_init, m0]
        rw [Nat.add_zero, Function.update_self]; rfl⟩
  have hsf_pre : LCPPrefixSafe w d s_init :=
    ⟨hfit1, iterationSafe_of_stepInv lcpStep LCPStepSafe w d Inv
      (fun rem st s hi => let ⟨hsf, _, hinv, _⟩ := hstep_all rem st s hi; ⟨hsf, hinv⟩) hInv0⟩
  have hv_pre : (Memory.spec w).ValidHistory s_init
      ((Memory.spec w).clientHistory s_init (lcpPrefixProg d)) := by
    have haux : ∀ m st s, Inv m st s →
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (iterate lcpStep d m st)) := by
      intro m
      induction m with
      | zero => intro _ _ _; exact validHistory_pure w _ _
      | succ m ih =>
        intro st s hi
        obtain ⟨_, hv_s, hinv_s, _⟩ := hstep_all m st s hi
        exact validHistory_bind_step hv_s (ih _ _ hinv_s)
    exact haux d.n ⟨0, 1, 1⟩ s_init hInv0
  have hmc_pre : memoryCost (lcpPrefixProg d) s_init ≤ 28 * d.n + 3 := by
    have h := memoryCost_iterate_le_potential lcpStep d Inv Φ 28
      (fun rem st s hi => let ⟨_, _, hinv, hcost⟩ := hstep_all rem st s hi; ⟨hinv, hcost⟩)
      d.n ⟨0, 1, 1⟩ s_init hInv0
    dsimp only [Φ] at h
    unfold lcpPrefixProg; omega
  have hinv_pre := iterate_invariant_of lcpStep d Inv
    (fun rem st s hi => (hstep_all rem st s hi).2.2.1) hInv0
  set s_pre := (Memory.spec 0).clientState s_init (lcpPrefixProg d) with hs_pre_def
  set stEnd := (Memory.spec 0).clientResult s_init (lcpPrefixProg d) with hstEnd_def
  change Inv 0 stEnd s_pre at hinv_pre
  obtain ⟨hsum_e, _, hve_bd, hfr_pre, hframe_pre, hmat_pre⟩ := hinv_pre
  have hr_end : stEnd.r = d.n := by rw [Nat.add_zero] at hsum_e; exact hsum_e
  rw [hr_end] at hve_bd hmat_pre
  have hv_le2n : stEnd.v ≤ 2 * d.n := hve_bd hn
  -- Stage 2: Flush loop matching `lcpTreeFlush`
  have hflush_all : ∀ (k : ℕ) (stF : LCPTreeState) (s : Memory.State),
      stF.stack.length = k → k ≤ stEnd.v →
      stF.depth.size = stEnd.v → stF.rb.size = stEnd.v →
      (∀ u ∈ stF.stack, u < stEnd.v) →
      (∀ u < stEnd.v, s.mem (d.rbBase + u) = stF.rb.getD u 0) →
      (∀ j < k, s.mem (d.stackBase + j) = stF.stack.reverse.getD j 0) →
      s.frontier = s₀.frontier →
      let prog := iterate lcpFlushStep d k k
      let s' := (Memory.spec 0).clientState s prog
      let stOut := lcpTreeFlush d.n stF
      iterationSafe lcpFlushStep LCPFlushStepSafe w d k k s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
        memoryCost prog s ≤ 2 * k ∧
        s'.frontier = s₀.frontier ∧
        (∀ a, ¬(d.rbBase ≤ a ∧ a < d.rbBase + 2 * d.n) → s'.mem a = s.mem a) ∧
        stOut.depth = stF.depth ∧ stOut.parent = stF.parent ∧ stOut.lb = stF.lb ∧
        stOut.rep = stF.rep ∧ stOut.leafOfRank = stF.leafOfRank ∧
        (∀ u < stEnd.v, s'.mem (d.rbBase + u) = stOut.rb.getD u 0) := by
    intro k
    induction k with
    | zero =>
      intro stF s hlen _ _ _ _ hm_rb _ hsfr
      have hnil : stF.stack = [] := List.eq_nil_of_length_eq_zero hlen
      have hf_eq : lcpTreeFlush d.n stF = stF := lcpTreeFlush_of_nil hnil
      rw [hf_eq]
      exact ⟨trivial, validHistory_pure w _ _, by simp [iterate, memoryCost_pure],
        hsfr, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, hm_rb⟩
    | succ k ih =>
      intro stF s hlen hkv hsd_f hsrb_f hmem_f hm_rb hm_stk hsfr
      cases hstk : stF.stack with
      | nil => simp [hstk] at hlen
      | cons u rest =>
        have hrest_len : rest.length = k := by rw [hstk, List.length_cons] at hlen; omega
        have hu_lt : u < stEnd.v := hmem_f u (by simp [hstk])
        have htop_m : s.mem (d.stackBase + k) = u := by
          rw [hm_stk k (Nat.lt_succ_self k), hstk, list_reverse_getD_cons (by omega), hrest_len]
          simp
        let s1 : Memory.State := ⟨Function.update s.mem (d.rbBase + u) (d.n - 1), s.frontier⟩
        let stF1 : LCPTreeState :=
          { stF with rb := stF.rb.setIfInBounds u (d.n - 1), stack := rest }
        have hst_s : (Memory.spec 0).clientState s (lcpFlushStep (d, k + 1)) = s1 := by
          unfold lcpFlushStep; dsimp only; rw [Nat.add_sub_cancel, clientState_bind_read, htop_m,
            clientState_bind_write, clientState_pure]
        have hres_s : (Memory.spec 0).clientResult s (lcpFlushStep (d, k + 1)) = k := by
          unfold lcpFlushStep; dsimp only; rw [Nat.add_sub_cancel, clientResult_bind_read, htop_m,
            clientResult_bind_write, clientResult_pure]
        have hsf_s : LCPFlushStepSafe w (d, k + 1) s := by
          unfold LCPFlushStepSafe; dsimp only; rw [Nat.add_sub_cancel, htop_m]
          exact ⟨by omega, hn, hfit1, hfe _ (by omega), hfe _ (by omega)⟩
        have hv_s : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (lcpFlushStep (d, k + 1))) := by
          unfold lcpFlushStep; dsimp only; rw [Nat.add_sub_cancel]
          refine validHistory_read_bind (by omega) ?_; rw [htop_m]
          exact validHistory_write_bind (by omega) (hfn _ (by omega)) (validHistory_pure w _ _)
        have hmc_s : memoryCost (lcpFlushStep (d, k + 1)) s ≤ 2 := by
          unfold lcpFlushStep; dsimp only
          exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl
        have hfl_eq : lcpTreeFlush d.n stF = lcpTreeFlush d.n stF1 := lcpTreeFlush_of_cons hstk
        rw [hfl_eq]
        obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hd1, hp1, hlb1, hrep1, hlf1, hrb1⟩ :=
          ih stF1 s1 hrest_len (by omega) hsd_f (by simp [stF1, hsrb_f])
            (fun w hw => hmem_f w (by rw [hstk]; exact List.mem_cons_of_mem _ hw))
            (fun w hw => by
              dsimp only [s1, stF1]
              rw [array_getD_setIfInBounds _ _ _ _ _ (by omega)]
              by_cases hwu : w = u
              · subst hwu; simp
              · rw [Function.update_of_ne (by omega), ite_eq_right hwu]; exact hm_rb w hw)
            (fun j hj => by
              dsimp only [s1, stF1]
              rw [Function.update_of_ne (by omega), hm_stk j (by omega), hstk]
              exact list_reverse_getD_tail (by omega))
            hsfr
        dsimp only; rw [iterate, iterationSafe]
        refine ⟨⟨hsf_s, by rw [hst_s, hres_s]; exact hsf1⟩,
          by refine validHistory_bind_step hv_s ?_; rw [hst_s, hres_s]; exact hv1,
          by rw [memoryCost_bind', hst_s, hres_s]; omega,
          by rw [clientState_bind, hst_s, hres_s]; exact hfr1,
          fun a ha => by
            rw [clientState_bind, hst_s, hres_s]
            exact (hmod1 a ha).trans (Function.update_of_ne (by omega) _ _),
          hd1, hp1, hlb1, hrep1, hlf1,
          fun w hw => by rw [clientState_bind, hst_s, hres_s]; exact hrb1 w hw⟩
  obtain ⟨hsd_e, _, _, hsrb_e, _, _, hsp_e, _, _, hspv_e, _, _, hmem_e, _,
    hm_d_e, hm_p_e, hm_lb_e, hm_rb_e, hm_rep_e, hm_leaf_e, hm_stk_e⟩ := hmat_pre
  obtain ⟨hsf_fl, hv_fl, hmc_fl, hfr_fl, hmod_fl, hfl_d, hfl_p, hfl_lb, hfl_rep, hfl_lf,
    hm_rb_fl⟩ :=
    hflush_all stEnd.sp (lcpTreePrefix d.n sa lcp d.n) s_pre hsp_e hspv_e hsd_e hsrb_e hmem_e
      hm_rb_e hm_stk_e hfr_pre
  set s_end := (Memory.spec 0).clientState s_pre (lcpFlushProg (d, stEnd.sp)) with hs_end_def
  change s_end.frontier = s₀.frontier at hfr_fl
  change ∀ a, ¬(d.rbBase ≤ a ∧ a < d.rbBase + 2 * d.n) → s_end.mem a = s_pre.mem a at hmod_fl
  change ∀ u < stEnd.v, s_end.mem (d.rbBase + u) =
    (lcpTreeFlush d.n (lcpTreePrefix d.n sa lcp d.n)).rb.getD u 0 at hm_rb_fl
  -- Assemble `lcpTreeProg`
  have hst_prog : (Memory.spec 0).clientState s₀ (lcpTreeProg d) = s_end := by
    unfold lcpTreeProg
    rw [ite_eq_right hn_ne, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind, ← hs_pre_def, ← hstEnd_def,
      clientState_bind, ← hs_end_def, clientState_pure]
  have hres_prog : (Memory.spec 0).clientResult s₀ (lcpTreeProg d) = stEnd.v := by
    unfold lcpTreeProg
    rw [ite_eq_right hn_ne, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind, ← hs_pre_def, ← hstEnd_def,
      clientResult_bind, ← hs_end_def, clientResult_pure]
  have hsf_prog : LCPTreeSafe w d s₀ := ⟨hfit1, fun _ => by
    dsimp only; rw [← hs_pre_def, ← hstEnd_def]; exact ⟨hsf_pre, hsf_fl⟩⟩
  have hv_prog : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (lcpTreeProg d)) := by
    unfold lcpTreeProg; rw [ite_eq_right hn_ne]
    refine validHistory_write_bind (by omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
    refine validHistory_bind_step hv_pre ?_
    rw [← hs_pre_def, ← hstEnd_def]
    refine validHistory_bind_step hv_fl ?_
    rw [← hs_end_def]; exact validHistory_pure w _ _
  have hmc_prog : memoryCost (lcpTreeProg d) s₀ ≤ 33 * d.n + 9 := by
    unfold lcpTreeProg
    rw [ite_eq_right hn_ne,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', ← hs_pre_def, ← hstEnd_def,
      memoryCost_bind', ← hs_end_def, memoryCost_pure]
    change 1 + (1 + (1 + (1 + (1 + (1 + (memoryCost (lcpPrefixProg d) s_init +
      (memoryCost (iterate lcpFlushStep d stEnd.sp stEnd.sp) s_pre + 0))))))) ≤ _
    omega
  have ht_eq : buildLCPTree d.n sa lcp =
      let st := lcpTreeFlush d.n (lcpTreePrefix d.n sa lcp d.n)
      { numNodes := st.depth.size, depth := st.depth, parent := st.parent,
        lb := st.lb, rb := st.rb, rep := st.rep, leafOfRank := st.leafOfRank } :=
    buildLCPTree_of_ne_zero hn_ne sa lcp
  have hnum_eq : (buildLCPTree d.n sa lcp).numNodes = stEnd.v := by
    rw [ht_eq]; dsimp only; rw [hfl_d, hsd_e]
  refine ⟨hsf_prog, hv_prog, hmc_prog, by rw [hst_prog]; exact hfr_fl,
    fun a ha => by rw [hst_prog]; exact (hmod_fl a (by omega)).trans (hframe_pre a ha),
    by rw [hres_prog, hnum_eq],
    fun u hu => by
      rw [hnum_eq] at hu; rw [hst_prog, ht_eq]; dsimp only
      rw [hfl_d, hmod_fl _ (by omega)]; exact hm_d_e u hu,
    fun u hu => by
      rw [hnum_eq] at hu; rw [hst_prog, ht_eq]; dsimp only
      rw [hfl_p, hmod_fl _ (by omega)]; exact hm_p_e u hu,
    fun u hu => by
      rw [hnum_eq] at hu; rw [hst_prog, ht_eq]; dsimp only
      rw [hfl_lb, hmod_fl _ (by omega)]; exact hm_lb_e u hu,
    fun u hu => by
      rw [hnum_eq] at hu; rw [hst_prog, ht_eq]; dsimp only; exact hm_rb_fl u hu,
    fun u hu => by
      rw [hnum_eq] at hu; rw [hst_prog, ht_eq]; dsimp only
      rw [hfl_rep, hmod_fl _ (by omega)]; exact hm_rep_e u hu,
    fun r hr => by
      rw [hst_prog, ht_eq]; dsimp only
      rw [hfl_lf, hmod_fl _ (by omega)]; exact hm_leaf_e r hr⟩

end

end Papers.arxiv_2307_01967
