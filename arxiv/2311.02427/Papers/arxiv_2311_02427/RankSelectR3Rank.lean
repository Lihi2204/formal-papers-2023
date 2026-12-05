module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.RankSelectR3

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large-Alphabet Chunked Permutation Word-RAM `rank` (Lemma 8, Regime 3)

This module defines the `Cslib.WordRAM` `rank` program `r3RankCode` for Regime 3 of Lemma 8
(`lem:rankselect`, Golynski–Munro–Rao 2006) on top of the memory layout `R3At` from
`RankSelectR3`, and proves its worst-case `O(log log A)` execution specification.

## Main definitions

* `Papers.arxiv_2311_02427.r3RankCode`: fixed `Cslib.WordRAM.Code .standard 52` program
  computing `strRank S c i` via unary prefix sums, X-fast trie predecessor lookup, and bounded
  binary search.

## Main results

* `Papers.arxiv_2311_02427.r3RankCode_exec`: worst-case `O(log log A)` correctness and
  instruction-count theorem for `r3RankCode`.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-- Binary search loop body inside `r3RankCode` (`while rLo < rHi`). -/
private def r3RankLoopBody : Code .standard 52 :=
  open R3Reg in
  let b1 : Code .standard 52 := ram[
    rMid ← rLo + rHi; t1 ← #1; rMid ← rMid >>> t1;
    t1 ← #2; t1 ← rChunk + t1; pfBase ← *t1; pfIdx ← rLoC + rMid]
  let b2 : Code .standard 52 :=
    .branch (.lt pfOut rJ) (ram[t1 ← #1; rLo ← rMid + t1]) (ram[rHi ← rMid])
  b1.seq <| (permFwdCode.rename r3FwdMap).seq b2

/-- Large-bucket X-fast narrowing branch inside `r3RankCode`. -/
private def r3RankBigBranch : Code .standard 52 :=
  open R3Reg in
  let q1 : Code .standard 52 := ram[
    t1 ← #3; t1 ← rChunk + t1; xfBase ← *t1;
    t1 ← arg1 * rA; t2 ← #1; t2 ← rJ - t2; xfKey ← t1 + t2]
  let q2 : Code .standard 52 := ram[
    t1 ← #4; t1 ← rChunk + t1; rbBase ← *t1;
    t1 ← #5; t1 ← rChunk + t1; rbLen ← *t1; rbPos ← xfOut * rbLen]
  let q3 : Code .standard 52 := ram[
    rLo ← rbOut; t1 ← #3; t1 ← base + t1; t2 ← *t1; rHi ← rLo + t2]
  let qMin : Code .standard 52 := .branch (.lt rC rHi) (ram[rHi ← rC]) (ram[t1 ← #0])
  q1.seq <| (xfastPredCode.rename r3XFMap).seq <|
  q2.seq <| (readBitsCode.rename r3RBMap).seq <| q3.seq qMin

/-- Non-empty bucket continuation inside `r3RankCode`. -/
private def r3RankNonEmpty : Code .standard 52 :=
  open R3Reg in
  let f1 : Code .standard 52 := ram[t1 ← #2; t1 ← rChunk + t1; pfBase ← *t1; pfIdx ← rLoC]
  let brHasHit : Code .standard 52 :=
    let s1 : Code .standard 52 := ram[t1 ← #3; t1 ← base + t1; t2 ← *t1]
    let narrow : Code .standard 52 :=
      .branch (.lt t2 rC) r3RankBigBranch (ram[rLo ← #0; rHi ← rC])
    s1.seq <| narrow.seq <|
    (Code.loop (.lt rLo rHi) r3RankLoopBody).seq (ram[out ← rAux + rLo])
  f1.seq <| (permFwdCode.rename r3FwdMap).seq <|
  .branch (.lt pfOut rJ) brHasHit (ram[out ← rAux])

/-- `r3RankCode`: worst-case `O(log log A)` `rank(c, i)`. -/
def r3RankCode : Code .standard 52 :=
  open R3Reg in
  let p1 : Code .standard 52 := ram[
    rA ← *base; t1 ← #2; t1 ← base + t1; rC ← *t1;
    t1 ← #5; t1 ← base + t1; bsBase ← *t1;
    rAux ← arg1 * rC; t1 ← rAux]
  let pCheckN : Code .standard 52 := ram[rJ ← t2; t1 ← #1; t1 ← base + t1; rMid ← *t1]
  let brEnd : Code .standard 52 :=
    (ram[t1 ← rAux + rC; t2 ← #5; t2 ← base + t2; bsBase ← *t2]).seq <|
    r3PrefSumSub.seq (ram[out ← t2 - rJ])
  let pChunk1 : Code .standard 52 := ram[
    rR ← arg2 / rA; rMid ← arg2 % rA;
    t1 ← rAux + rR; t2 ← #5; t2 ← base + t2; bsBase ← *t2]
  let pChunk2 : Code .standard 52 := ram[
    rAux ← t2 - rJ; rJ ← rMid;
    t1 ← #6; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rR; rChunk ← *t1;
    t1 ← #1; t1 ← rChunk + t1; bsBase ← *t1; t1 ← arg1]
  let pChunk3 : Code .standard 52 := ram[
    rLoC ← t2; t2 ← #1; t1 ← arg1 + t2;
    t2 ← #1; t2 ← rChunk + t2; bsBase ← *t2]
  let pChunk4 : Code .standard 52 := ram[rC ← t2 - rLoC; t1 ← #0]
  let brInner : Code .standard 52 :=
    pChunk1.seq <| r3PrefSumSub.seq <| pChunk2.seq <| r3PrefSumSub.seq <|
    pChunk3.seq <| r3PrefSumSub.seq <| pChunk4.seq <|
    .branch (.eq rC t1) (ram[out ← rAux]) r3RankNonEmpty
  p1.seq <| r3PrefSumSub.seq <| pCheckN.seq <|
  .branch (.eq arg2 rMid) brEnd brInner


private lemma r3_chunk_hdr_bound {addr w A r : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A}
    (hr : r < r3NumChunks A S.length) :
    r3ChunkAddr addr w A S hS r + 6 ≤ addr + r3Words w A S hS + 64 := by
  have hsh := r3ChunkAddr_shift addr w A S hS (r3NumChunks A S.length)
  have hsu := r3ChunkAddr_succ addr w A S hS r
  have hm := r3ChunkAddr_mono addr w A S hS (show r + 1 ≤ r3NumChunks A S.length from hr)
  have hcw := r3ChunkWords_ge_six w A S hS r
  rw [r3Words_eq]; omega

/-- Binary search loop correctness inside `r3RankCode` (`while rLo < rHi`). -/
private theorem r3RankLoop_exec {w addr A c r j : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A}
    {mem : ℕ → ℕ} (hA : 2 ≤ A) (hfits : R3Fits addr w A S hS) (hc : c < A)
    (hr : r < r3NumChunks A S.length) (hlayout : R3At addr w A S hS mem) :
    ∀ s lo hi (u : Data 52), lo ≤ strRank (r3Chunk A S r) c j →
      strRank (r3Chunk A S r) c j ≤ hi → hi ≤ (r3Chunk A S r).count c →
      hi - lo < 2 ^ s → u.mem = mem →
      u.regs R3Reg.base = addr → u.regs R3Reg.arg1 = c →
      u.regs R3Reg.rChunk = r3ChunkAddr addr w A S hS r →
      u.regs R3Reg.rJ = j → u.regs R3Reg.rLo = lo → u.regs R3Reg.rHi = hi →
      u.regs R3Reg.rLoC = bucketLo A (r3Chunk A S r) c →
      ∃ v, ExecWithin w (Code.loop (.lt R3Reg.rLo R3Reg.rHi) r3RankLoopBody) u v (2 + 45 * s) ∧
        v.regs R3Reg.rLo = strRank (r3Chunk A S r) c j ∧
        (∀ r' : Fin 52, r'.val < 14 → r' ≠ R3Reg.rLo → r' ≠ R3Reg.rHi → r' ≠ R3Reg.rMid →
          v.regs r' = u.regs r') ∧ v.mem = mem := by
  have ⟨hw5, hfitW, hfitMax, _, _, _, _, _, _, _, hChunkFits⟩ := hfits
  have ⟨_, _, _, _, _, _, _, _, _, _, hCAt⟩ := hlayout
  have hfitB : ∀ v, v ≤ addr + r3Words w A S hS + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt hv hfitW
  have hfitM : ∀ v, v ≤ S.length + A * r3NumChunks A S.length + r3SampleStep A + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt (le_trans hv (le_max_right _ _)) hfitMax
  set cAddr := r3ChunkAddr addr w A S hS r
  set T := r3Chunk A S r
  obtain ⟨_, _, hc2m, _, _, _, _, _, hPermAt, _, _⟩ := hCAt r hr
  obtain ⟨_, _, _, _, _, _, hfitPF, _, hwTN, _, _, _, _, _, _, _⟩ := hChunkFits r hr
  have hcAddr_b : cAddr + 6 ≤ addr + r3Words w A S hS + 64 := r3_chunk_hdr_bound hr
  have hT_le_A : T.length ≤ A := r3Chunk_length_le A S r
  have hA_le_AC : A ≤ A * r3NumChunks A S.length := by
    have hC1 : 1 ≤ r3NumChunks A S.length := by omega
    exact Nat.le_mul_of_pos_right A hC1
  intro s; induction s with
  | zero =>
    intro lo hi u hlo hhi _ hspan hum _ _ _ _ huLo huHi _
    have h0 : hi - lo < 1 := by simpa using hspan
    have heq : lo = strRank T c j := by omega
    exact ⟨u, (ExecWithin.loop_exit (w := w) (cond := .lt R3Reg.rLo R3Reg.rHi)
        (body := r3RankLoopBody)
        (by change ¬ u.regs R3Reg.rLo < u.regs R3Reg.rHi; rw [huLo, huHi]; omega)).mono (by omega),
      huLo.trans heq, fun _ _ _ _ _ ↦ rfl, hum⟩
  | succ s ih =>
    intro lo hi u hlo hhi hcnt hspan hum hub hua1 huCh huJ huLo huHi huLoC
    by_cases hlt : lo < hi
    · set mid := (lo + hi) / 2
      have hmid_lo : lo ≤ mid := by omega
      have hmid_hi : mid < hi := by omega
      have hmid_cnt : mid < T.count c := by omega
      have hq_lt : bucketLo A T c + mid < T.length := by
        have h1' : bucketLo A T (c + 1) ≤ bucketLo A T A := prefixSum_mono _ hc
        rw [bucketLo_succ T hc, bucketLo_top (r3Chunk_lt hS r)] at h1'
        change bucketLo A T c + T.count c ≤ T.length at h1'; omega
      have hshr : (lo + hi) >>> 1 = mid := by rw [Nat.shiftRight_eq_div_pow, pow_one]
      have hb1 : ∃ u1, ExecWithin w (open R3Reg in ram[
          rMid ← rLo + rHi; t1 ← #1; rMid ← rMid >>> t1;
          t1 ← #2; t1 ← rChunk + t1; pfBase ← *t1; pfIdx ← rLoC + rMid]) u u1 7 ∧
          u1.regs R3Reg.rMid = mid ∧ u1.regs R3Reg.pfBase = r3ChunkPermAddr cAddr w A S r ∧
          u1.regs R3Reg.pfIdx = bucketLo A T c + mid ∧
          (∀ r' : Fin 52, r'.val < 14 → r' ≠ R3Reg.rMid → u1.regs r' = u.regs r') ∧
          u1.mem = mem := by
        have hsum_fit : Fits w (lo + hi) := by
          have hcT : T.count c ≤ T.length := List.count_le_length
          have hAA : A + A ≤ A * A := by have := Nat.mul_le_mul_right A hA; omega
          exact lt_of_le_of_lt
            (by clear * - hlo hhi hcnt hcT hT_le_A hAA; omega : lo + hi ≤ A * A + 64)
            (lt_of_le_of_lt (le_max_left _ _) hfitMax)
        have hf1 := hfitB 1 (by omega); have hf2 := hfitB 2 (by omega)
        have hfc2 := hfitB (cAddr + 2) (by omega)
        have hfq := hfitM (bucketLo A T c + mid) (by omega)
        have hc2m' : u.mem (cAddr + 2) = r3ChunkPermAddr cAddr w A S r := hum ▸ hc2m
        refine WP.exists_execWithin ?_
        wram_exec [huLo, huHi, huCh, huLoC, hc2m', hsum_fit, hf1, hf2, hfc2, hfq]
        refine ⟨by wram_simp [huLo, huHi, hshr], by wram_simp [huCh, hc2m'],
          by wram_simp [huLoC, huLo, huHi, hshr], fun r' hr' hne ↦ ?_, hum⟩
        have h1 : r' ≠ R3Reg.pfIdx := fun he ↦ by subst he; rw [R3Reg.pfIdx_val] at hr'; omega
        have h2 : r' ≠ R3Reg.pfBase := fun he ↦ by subst he; rw [R3Reg.pfBase_val] at hr'; omega
        have h3 : r' ≠ R3Reg.t1 := fun he ↦ by subst he; rw [R3Reg.t1_val] at hr'; omega
        wram_simp [hne, h1, h2, h3]
      rcases hb1 with ⟨u1, hu1, h1Mid, h1pfB, h1pfI, h1k, h1m⟩
      rcases permFwdCode_exec (by omega) hfitPF hwTN hq_lt (h1m ▸ hPermAt)
          (x := u1.comap r3FwdMap) h1pfB h1pfI with ⟨w2, hw2, hw2o, _, _, hw2m⟩
      set u2 := w2.extend r3FwdMap u1
      have hu2 : ExecWithin w (permFwdCode.rename r3FwdMap) u1 u2 30 := hw2.rename r3FwdMap_inj
      have h2o : u2.regs R3Reg.pfOut = strSelect T c mid := by
        change Function.extend r3FwdMap w2.regs u1.regs (r3FwdMap PermFwdReg.out) = _
        rw [r3FwdMap_inj.extend_apply, hw2o]
        exact bucketPerm_apply_eq (r3Chunk_lt hS r) hc hmid_cnt hq_lt
      have h2k : ∀ r' : Fin 52, r'.val < 16 → u2.regs r' = u1.regs r' :=
        r3_extend_lt16 (fun k ↦ by rw [r3FwdMap_val]; omega) w2 u1
      have h2m : u2.mem = mem := hw2m.trans h1m
      have h2Mid := (h2k _ (by decide)).trans h1Mid
      have h2J := (h2k _ (by decide)).trans ((h1k _ (by decide) (by decide)).trans huJ)
      have h2Lo := (h2k _ (by decide)).trans ((h1k _ (by decide) (by decide)).trans huLo)
      have h2Hi := (h2k _ (by decide)).trans ((h1k _ (by decide) (by decide)).trans huHi)
      have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
      by_cases hcmp : strSelect T c mid < j
      · have hmid_lt_ans : mid < strRank T c j := (strSelect_lt_iff_lt_strRank hmid_cnt).mp hcmp
        have hb2 : ∃ u3, ExecWithin w
            (open R3Reg in (ram[t1 ← #1; rLo ← rMid + t1] : Code .standard 52)) u2 u3 2 ∧
            u3.regs R3Reg.rLo = mid + 1 ∧ u3.regs R3Reg.rHi = hi ∧
            (∀ r' : Fin 52, r'.val < 14 → r' ≠ R3Reg.rLo → u3.regs r' = u2.regs r') ∧
            u3.mem = mem := by
          have hf1 := hfitB 1 (by omega)
          have hfm1 : Fits w (mid + 1) := hfitM _ (by
            have : T.count c ≤ T.length := List.count_le_length; omega)
          refine WP.exists_execWithin ?_
          wram_exec [h2Mid, hf1, hfm1]
          refine ⟨by wram_simp [h2Mid], by wram_simp [h2Hi], fun r' hr' hne ↦ ?_, h2m⟩
          have h1 : r' ≠ R3Reg.t1 := fun he ↦ by subst he; rw [R3Reg.t1_val] at hr'; omega
          rw [Data.set_regs_of_ne hne, Data.set_regs_of_ne h1]
        rcases hb2 with ⟨u3, hu3, h3Lo, h3Hi, h3k, h3m⟩
        have h3u : ∀ r' : Fin 52, r'.val < 14 → r' ≠ R3Reg.rLo → r' ≠ R3Reg.rHi →
            r' ≠ R3Reg.rMid → u3.regs r' = u.regs r' := fun r' hr' h1 _ h3 ↦
          (h3k r' hr' h1).trans ((h2k r' (by omega)).trans (h1k r' hr' h3))
        rcases ih (mid + 1) hi u3 (by omega) hhi hcnt (by omega) h3m
            ((h3u _ (by decide) (by decide) (by decide) (by decide)).trans hub)
            ((h3u _ (by decide) (by decide) (by decide) (by decide)).trans hua1)
            ((h3u _ (by decide) (by decide) (by decide) (by decide)).trans huCh)
            ((h3u _ (by decide) (by decide) (by decide) (by decide)).trans huJ)
            h3Lo h3Hi
            ((h3u _ (by decide) (by decide) (by decide) (by decide)).trans huLoC) with
          ⟨v, hv, hvLo, hvk, hvm⟩
        have hbody : ExecWithin w r3RankLoopBody u u3 41 :=
          (hu1.seq (hu2.seq (hu3.branch_pos (cond := .lt R3Reg.pfOut R3Reg.rJ)
            (by change u2.regs R3Reg.pfOut < u2.regs R3Reg.rJ; rw [h2o, h2J]; exact hcmp)))).mono
            (by decide)
        have hiter := ExecWithin.loop_iter (cond := .lt R3Reg.rLo R3Reg.rHi)
          (by change u.regs R3Reg.rLo < u.regs R3Reg.rHi; rw [huLo, huHi]; exact hlt) hbody hv
        exact ⟨v, hiter.mono (by omega), hvLo,
          fun r' hr' h1 h2 h3 ↦ (hvk r' hr' h1 h2 h3).trans (h3u r' hr' h1 h2 h3), hvm⟩
      · have hans_le_mid : strRank T c j ≤ mid :=
          Nat.le_of_not_lt ((strSelect_lt_iff_lt_strRank hmid_cnt).not.mp hcmp)
        have hb2 : ∃ u3, ExecWithin w
            (open R3Reg in (ram[rHi ← rMid] : Code .standard 52)) u2 u3 1 ∧
            u3.regs R3Reg.rLo = lo ∧ u3.regs R3Reg.rHi = mid ∧
            (∀ r' : Fin 52, r'.val < 14 → r' ≠ R3Reg.rHi → u3.regs r' = u2.regs r') ∧
            u3.mem = mem := by
          refine WP.exists_execWithin ?_
          wram_exec [h2Mid]
          exact ⟨by wram_simp [h2Lo], by wram_simp [h2Mid],
            fun r' _ hne ↦ by rw [Data.set_regs_of_ne hne], h2m⟩
        rcases hb2 with ⟨u3, hu3, h3Lo, h3Hi, h3k, h3m⟩
        have h3u : ∀ r' : Fin 52, r'.val < 14 → r' ≠ R3Reg.rLo → r' ≠ R3Reg.rHi →
            r' ≠ R3Reg.rMid → u3.regs r' = u.regs r' := fun r' hr' _ h2 h3 ↦
          (h3k r' hr' h2).trans ((h2k r' (by omega)).trans (h1k r' hr' h3))
        rcases ih lo mid u3 hlo hans_le_mid (by omega) (by omega) h3m
            ((h3u _ (by decide) (by decide) (by decide) (by decide)).trans hub)
            ((h3u _ (by decide) (by decide) (by decide) (by decide)).trans hua1)
            ((h3u _ (by decide) (by decide) (by decide) (by decide)).trans huCh)
            ((h3u _ (by decide) (by decide) (by decide) (by decide)).trans huJ)
            h3Lo h3Hi
            ((h3u _ (by decide) (by decide) (by decide) (by decide)).trans huLoC) with
          ⟨v, hv, hvLo, hvk, hvm⟩
        have hbody : ExecWithin w r3RankLoopBody u u3 41 :=
          (hu1.seq (hu2.seq (hu3.branch_neg (cond := .lt R3Reg.pfOut R3Reg.rJ)
            (by change ¬ u2.regs R3Reg.pfOut < u2.regs R3Reg.rJ; rw [h2o, h2J]; exact hcmp)))).mono
            (by decide)
        have hiter := ExecWithin.loop_iter (cond := .lt R3Reg.rLo R3Reg.rHi)
          (by change u.regs R3Reg.rLo < u.regs R3Reg.rHi; rw [huLo, huHi]; exact hlt) hbody hv
        exact ⟨v, hiter.mono (by omega), hvLo,
          fun r' hr' h1 h2 h3 ↦ (hvk r' hr' h1 h2 h3).trans (h3u r' hr' h1 h2 h3), hvm⟩
    · have heq : lo = strRank T c j := by omega
      exact ⟨u, (ExecWithin.loop_exit (w := w) (cond := .lt R3Reg.rLo R3Reg.rHi)
          (body := r3RankLoopBody)
          (by change ¬ u.regs R3Reg.rLo < u.regs R3Reg.rHi; rw [huLo,
            huHi]; omega)).mono (by omega),
        huLo.trans heq, fun _ _ _ _ _ ↦ rfl, hum⟩

/-- Large-bucket X-fast narrowing specification (`r3RankBigBranch`). -/
private theorem r3RankBigBranch_exec {w addr A c r j : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A}
    {u13 : Data 52} (hA : 2 ≤ A) (hfits : R3Fits addr w A S hS) (hc : c < A)
    (hr_lt : r < r3NumChunks A S.length) (hj0 : 0 < j) (hj_lt : j < (r3Chunk A S r).length)
    (hbig : r3SampleStep A < (r3Chunk A S r).count c)
    (hfirst : strSelect (r3Chunk A S r) c 0 < j)
    (hlayout : R3At addr w A S hS u13.mem)
    (h13b : u13.regs R3Reg.base = addr) (h13a1 : u13.regs R3Reg.arg1 = c)
    (h13A : u13.regs R3Reg.rA = A) (h13J : u13.regs R3Reg.rJ = j)
    (h13Ch : u13.regs R3Reg.rChunk = r3ChunkAddr addr w A S hS r)
    (h13C : u13.regs R3Reg.rC = (r3Chunk A S r).count c) :
    ∃ z6 lo hi, ExecWithin w r3RankBigBranch u13 z6
        (260 + 180 * (Nat.log 2 (r3XFastBits A) + 2)) ∧
      lo ≤ strRank (r3Chunk A S r) c j ∧ strRank (r3Chunk A S r) c j ≤ hi ∧
      hi ≤ (r3Chunk A S r).count c ∧ hi - lo ≤ r3SampleStep A ∧
      z6.regs R3Reg.rLo = lo ∧ z6.regs R3Reg.rHi = hi ∧
      (∀ r' : Fin 52, r'.val < 14 → r' ≠ R3Reg.rLo → r' ≠ R3Reg.rHi →
        z6.regs r' = u13.regs r') ∧ z6.mem = u13.mem := by
  have ⟨hw5, hfitW, hfitMax, _, _, _, _, _, _, hwA, hChunkFits⟩ := hfits
  have ⟨_, _, _, hm3, _, _, _, _, _, _, hCAt⟩ := hlayout
  have hfitB : ∀ v, v ≤ addr + r3Words w A S hS + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt hv hfitW
  have hfitM : ∀ v, v ≤ S.length + A * r3NumChunks A S.length + r3SampleStep A + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt (le_trans hv (le_max_right _ _)) hfitMax
  have hfitA2 : ∀ v, v ≤ A * A + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt (le_trans hv (le_max_left _ _)) hfitMax
  set cAddr := r3ChunkAddr addr w A S hS r
  set T := r3Chunk A S r
  have hT_le_A : T.length ≤ A := r3Chunk_length_le A S r
  have hA_le_AC : A ≤ A * r3NumChunks A S.length :=
    Nat.le_mul_of_pos_right A (by omega)
  have hcAddr_b : cAddr + 6 ≤ addr + r3Words w A S hS + 64 := r3_chunk_hdr_bound hr_lt
  obtain ⟨_, _, _, hc3m, hc4m, hc5m, _, _, _, hXFAt, hOffAt⟩ := hCAt r hr_lt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfitXF, hwDir, hwSlot, hfitOffs⟩ :=
    hChunkFits r hr_lt
  have hpred := r3Sample_pred_spec (by omega) hT_le_A hc hbig hj0 (le_of_lt hj_lt) hfirst
  obtain ⟨hK0_le, hqKey_lt, hpred_idx⟩ := hpred
  have hq1 : ∃ z1, ExecWithin w (open R3Reg in ram[
      t1 ← #3; t1 ← rChunk + t1; xfBase ← *t1;
      t1 ← arg1 * rA; t2 ← #1; t2 ← rJ - t2; xfKey ← t1 + t2]) u13 z1 7 ∧
      z1.regs R3Reg.xfBase = r3ChunkXFAddr cAddr w A S hS r ∧
      z1.regs R3Reg.xfKey = c * A + (j - 1) ∧
      (∀ r' : Fin 52, r'.val < 14 → z1.regs r' = u13.regs r') ∧ z1.mem = u13.mem := by
    have hf3 := hfitB 3 (by omega); have hf1 := hfitB 1 (by omega)
    have hfc3 := hfitB (cAddr + 3) (by omega)
    have hfcA : Fits w (c * A) := hfitA2 _ (by
      have : c * A ≤ A * A := Nat.mul_le_mul_right A (le_of_lt hc); omega)
    have hfj1 : Fits w (j - 1) := hfitA2 _ (by
      have : j < A := lt_of_lt_of_le hj_lt hT_le_A
      have : A ≤ A * A := Nat.le_mul_of_pos_right A (by omega); omega)
    have hfqk : Fits w (c * A + (j - 1)) := hfitA2 _ (by
      have : (c + 1) * A ≤ A * A := Nat.mul_le_mul_right A hc
      have : (c + 1) * A = c * A + A := by ring
      have : j < A := lt_of_lt_of_le hj_lt hT_le_A; omega)
    have hc3m13 : u13.mem (cAddr + 3) = r3ChunkXFAddr cAddr w A S hS r := hc3m
    refine WP.exists_execWithin ?_
    wram_exec [h13Ch, h13a1, h13A, h13J, hc3m13, hf3, hf1, hfc3, hfcA, hfj1, hfqk]
    refine ⟨by wram_simp [h13Ch, hc3m13], by wram_simp [h13a1, h13A, h13J],
      fun r' hr' ↦ ?_, rfl⟩
    have h1 : r' ≠ R3Reg.xfKey := fun he ↦ by subst he; rw [R3Reg.xfKey_val] at hr'; omega
    have h2 : r' ≠ R3Reg.xfBase := fun he ↦ by subst he; rw [R3Reg.xfBase_val] at hr'; omega
    have h3 : r' ≠ R3Reg.t1 := fun he ↦ by subst he; rw [R3Reg.t1_val] at hr'; omega
    have h4 : r' ≠ R3Reg.t2 := fun he ↦ by subst he; rw [R3Reg.t2_val] at hr'; omega
    wram_simp [h1, h2, h3, h4]
  rcases hq1 with ⟨z1, hz1, hz1B, hz1K, hz1k, hz1m⟩
  rcases xfastPredCode_exec (r3SampleKeys_nonempty A T) (r3SampleKeys_pairwise hT_le_A)
      (r3SampleKeys_lt hT_le_A) (by omega) hfitXF hwDir hwSlot hqKey_lt
      (hz1m ▸ hXFAt) (x := z1.comap r3XFMap) hz1B hz1K with
    ⟨w2, hw2, _, hpred_res, _, _, hw2m⟩
  obtain ⟨_, hidx_lt, hle_q, hgt_q⟩ := hpred_res hK0_le
  set idx := w2.regs XFastReg.out
  set z2 := w2.extend r3XFMap z1
  have hz2 : ExecWithin w (xfastPredCode.rename r3XFMap) z1 z2
      (220 + 180 * (Nat.log 2 (r3XFastBits A) + 2)) := hw2.rename r3XFMap_inj
  have hz2o : z2.regs R3Reg.xfOut = idx := by
    change Function.extend r3XFMap w2.regs z1.regs (r3XFMap XFastReg.out) = _
    rw [r3XFMap_inj.extend_apply]
  have hz2k : ∀ r' : Fin 52, r'.val < 16 → z2.regs r' = z1.regs r' :=
    r3_extend_lt16 (fun k ↦ by rw [r3XFMap_val]; omega) w2 z1
  have hz2m : z2.mem = u13.mem := hw2m.trans hz1m
  have hz2Ch := (hz2k _ (by decide)).trans ((hz1k _ (by decide)).trans h13Ch)
  have hidxO : idx < (r3SampleOffs A T).length := by rw [r3SampleOffs_length]; exact hidx_lt
  have hpos_bd : idx * bitWidth A + bitWidth A ≤
      (encodeArray (bitWidth A) (r3SampleOffs A T)).length := by
    rw [length_encodeArray]
    have h1 : (idx + 1) * bitWidth A ≤ (r3SampleOffs A T).length * bitWidth A :=
      Nat.mul_le_mul_right _ hidxO
    have h2 : (idx + 1) * bitWidth A = idx * bitWidth A + bitWidth A := by ring
    omega
  have hfitOffs' : Fits w (r3ChunkOffsAddr cAddr w A S hS r +
      (encodeArray (bitWidth A) (r3SampleOffs A T)).length + 16) := hfitOffs
  have hq2 : ∃ z3, ExecWithin w (open R3Reg in ram[
      t1 ← #4; t1 ← rChunk + t1; rbBase ← *t1;
      t1 ← #5; t1 ← rChunk + t1; rbLen ← *t1; rbPos ← xfOut * rbLen]) z2 z3 7 ∧
      z3.regs R3Reg.rbBase = r3ChunkOffsAddr cAddr w A S hS r ∧
      z3.regs R3Reg.rbLen = bitWidth A ∧ z3.regs R3Reg.rbPos = idx * bitWidth A ∧
      (∀ r' : Fin 52, r'.val < 14 → z3.regs r' = z2.regs r') ∧ z3.mem = u13.mem := by
    have hf4 := hfitB 4 (by omega); have hf5 := hfitB 5 (by omega)
    have hfc4 := hfitB (cAddr + 4) (by omega); have hfc5 := hfitB (cAddr + 5) (by omega)
    have hfpos : Fits w (idx * bitWidth A) := lt_of_le_of_lt (by omega) hfitOffs'
    have hc4m2 : z2.mem (cAddr + 4) = r3ChunkOffsAddr cAddr w A S hS r := hz2m ▸ hc4m
    have hc5m2 : z2.mem (cAddr + 5) = bitWidth A := hz2m ▸ hc5m
    refine WP.exists_execWithin ?_
    wram_exec [hz2Ch, hz2o, hc4m2, hc5m2, hf4, hf5, hfc4, hfc5, hfpos]
    refine ⟨by wram_simp [hz2Ch, hc4m2], by wram_simp [hz2Ch, hc5m2],
      by wram_simp [hz2Ch, hz2o, hc5m2], fun r' hr' ↦ ?_, hz2m⟩
    have h1 : r' ≠ R3Reg.rbPos := fun he ↦ by subst he; rw [R3Reg.rbPos_val] at hr'; omega
    have h2 : r' ≠ R3Reg.rbLen := fun he ↦ by subst he; rw [R3Reg.rbLen_val] at hr'; omega
    have h3 : r' ≠ R3Reg.rbBase := fun he ↦ by subst he; rw [R3Reg.rbBase_val] at hr'; omega
    have h4 : r' ≠ R3Reg.t1 := fun he ↦ by subst he; rw [R3Reg.t1_val] at hr'; omega
    wram_simp [h1, h2, h3, h4]
  rcases hq2 with ⟨z3, hz3, hz3B, hz3L, hz3P, hz3k, hz3m⟩
  have hfitOffAddr : Fits w (r3ChunkOffsAddr cAddr w A S hS r +
      wordCount w (encodeArray (bitWidth A) (r3SampleOffs A T)).length) :=
    lt_of_le_of_lt (by have := wordCount_le (nBits := (encodeArray (bitWidth A)
      (r3SampleOffs A T)).length) (by omega : 1 ≤ w); omega) hfitOffs'
  rcases readBitsCode_exec (w := w) (by omega) (one_le_bitWidth A) hwA hpos_bd
      (hz3m ▸ hOffAt) hfitOffAddr (lt_of_le_of_lt (by omega) hfitOffs')
      (x := z3.comap r3RBMap) hz3B hz3P hz3L with ⟨w4, hw4, hw4o, _, _, _, hw4m⟩
  set z4 := w4.extend r3RBMap z3
  have hz4 : ExecWithin w (readBitsCode.rename r3RBMap) z3 z4 18 := hw4.rename r3RBMap_inj
  set baseOff := (r3SampleOffs A T).getD idx 0
  have hbase_eq : bitsToNat (((encodeArray (bitWidth A) (r3SampleOffs A T)).drop
      (idx * bitWidth A)).take (bitWidth A)) = baseOff := by
    rw [bitsToNat_slice_encodeArray _ _ idx hidxO]
    have hltA : (r3SampleOffs A T)[idx]'hidxO < A :=
      r3SampleOffs_lt (by omega) hT_le_A _ (List.getElem_mem hidxO)
    rw [Nat.mod_eq_of_lt (lt_two_pow_bitWidth (le_of_lt hltA))]
    simp [baseOff, List.getD_eq_getElem?_getD, hidxO]
  have hz4o : z4.regs R3Reg.rbOut = baseOff := by
    change Function.extend r3RBMap w4.regs z3.regs (r3RBMap ReadBitsReg.out) = _
    rw [r3RBMap_inj.extend_apply, hw4o, hbase_eq]
  have hz4k : ∀ r' : Fin 52, r'.val < 16 → z4.regs r' = z3.regs r' :=
    r3_extend_lt16 (fun k ↦ by rw [r3RBMap_val]; omega) w4 z3
  have hz4m : z4.mem = u13.mem := hw4m.trans hz3m
  have hz4_13 : ∀ r' : Fin 52, r'.val < 14 → z4.regs r' = u13.regs r' := fun r' hr' ↦
    (hz4k r' (by omega)).trans ((hz3k r' hr').trans ((hz2k r' (by omega)).trans (hz1k r' hr')))
  have hbase_lt_A : baseOff < A := by
    have h1 : baseOff = (r3SampleOffs A T)[idx]'hidxO := by
      simp [baseOff, List.getD_eq_getElem?_getD, hidxO]
    rw [h1]; exact r3SampleOffs_lt (by omega) hT_le_A _ (List.getElem_mem hidxO)
  have hq3 : ∃ z5, ExecWithin w (open R3Reg in ram[
      rLo ← rbOut; t1 ← #3; t1 ← base + t1; t2 ← *t1; rHi ← rLo + t2]) z4 z5 5 ∧
      z5.regs R3Reg.rLo = baseOff ∧ z5.regs R3Reg.rHi = baseOff + r3SampleStep A ∧
      (∀ r' : Fin 52, r'.val < 14 → r' ≠ R3Reg.rLo → r' ≠ R3Reg.rHi →
        z5.regs r' = z4.regs r') ∧ z5.mem = u13.mem := by
    have hf3 := hfitB 3 (by omega); have hfa3 := hfitB (addr + 3) (by omega)
    have hfhi : Fits w (baseOff + r3SampleStep A) := hfitM _ (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hz4o, (hz4_13 _ (by decide)).trans h13b, hz4m ▸ hm3, hf3, hfa3, hfhi]
    refine ⟨by wram_simp [hz4o], by wram_simp [hz4o, (hz4_13 _ (by decide)).trans h13b,
      hz4m ▸ hm3], fun r' hr' h1 h2 ↦ ?_, hz4m⟩
    have h3 : r' ≠ R3Reg.t2 := fun he ↦ by subst he; rw [R3Reg.t2_val] at hr'; omega
    have h4 : r' ≠ R3Reg.t1 := fun he ↦ by subst he; rw [R3Reg.t1_val] at hr'; omega
    wram_simp [h1, h2, h3, h4]
  rcases hq3 with ⟨z5, hz5, hz5Lo, hz5Hi, hz5k, hz5m⟩
  have hz5C : z5.regs R3Reg.rC = T.count c :=
    (hz5k _ (by decide) (by decide) (by decide)).trans ((hz4_13 _ (by decide)).trans h13C)
  have hmin_ex : ∃ z6, ExecWithin w ((.branch (.lt R3Reg.rC R3Reg.rHi)
      (open R3Reg in ram[rHi ← rC]) (open R3Reg in ram[t1 ← #0])) : Code .standard 52) z5 z6 3 ∧
      z6.regs R3Reg.rLo = baseOff ∧
      z6.regs R3Reg.rHi = min (T.count c) (baseOff + r3SampleStep A) ∧
      (∀ r' : Fin 52, r'.val < 14 → r' ≠ R3Reg.rLo → r' ≠ R3Reg.rHi →
        z6.regs r' = z5.regs r') ∧ z6.mem = u13.mem := by
    by_cases hltC : T.count c < baseOff + r3SampleStep A
    · have hm : ∃ z6, ExecWithin w (open R3Reg in (ram[rHi ← rC] : Code .standard 52))
          z5 z6 1 ∧ z6.regs R3Reg.rLo = baseOff ∧ z6.regs R3Reg.rHi = T.count c ∧
          (∀ r' : Fin 52, r' ≠ R3Reg.rHi → z6.regs r' = z5.regs r') ∧ z6.mem = u13.mem := by
        refine WP.exists_execWithin ?_; wram_exec [hz5C]
        exact ⟨by wram_simp [hz5Lo], by wram_simp [hz5C],
          fun _ hne ↦ by rw [Data.set_regs_of_ne hne], hz5m⟩
      rcases hm with ⟨z6, hz6, h6lo, h6hi, h6k, h6m⟩
      exact ⟨z6, (hz6.branch_pos (cond := .lt R3Reg.rC R3Reg.rHi)
          (by change z5.regs R3Reg.rC < z5.regs R3Reg.rHi; rw [hz5C, hz5Hi]; exact hltC)).mono
          (by decide), h6lo, h6hi.trans (Nat.min_eq_left (le_of_lt hltC)).symm,
        fun r' _ _ h2 ↦ h6k r' h2, h6m⟩
    · have hm : ∃ z6, ExecWithin w (open R3Reg in (ram[t1 ← #0] : Code .standard 52))
          z5 z6 1 ∧ z6.regs R3Reg.rLo = baseOff ∧ z6.regs R3Reg.rHi = baseOff + r3SampleStep A ∧
          (∀ r' : Fin 52, r' ≠ R3Reg.t1 → z6.regs r' = z5.regs r') ∧ z6.mem = u13.mem := by
        have hf0 := hfitB 0 (by omega)
        refine WP.exists_execWithin ?_; wram_exec [hf0]
        exact ⟨by wram_simp [hz5Lo], by wram_simp [hz5Hi],
          fun _ hne ↦ by rw [Data.set_regs_of_ne hne], hz5m⟩
      rcases hm with ⟨z6, hz6, h6lo, h6hi, h6k, h6m⟩
      exact ⟨z6, (hz6.branch_neg (cond := .lt R3Reg.rC R3Reg.rHi)
          (by change ¬ z5.regs R3Reg.rC < z5.regs R3Reg.rHi; rw [hz5C, hz5Hi]; exact hltC)).mono
          (by decide), h6lo, h6hi.trans (Nat.min_eq_right (Nat.le_of_not_lt hltC)).symm,
        fun r' hr' _ _ ↦ h6k r' (fun he ↦ by subst he; rw [R3Reg.t1_val] at hr'; omega), h6m⟩
  rcases hmin_ex with ⟨z6, hz6, hz6Lo, hz6Hi, hz6k, hz6m⟩
  have h6_13 : ∀ r' : Fin 52, r'.val < 14 → r' ≠ R3Reg.rLo → r' ≠ R3Reg.rHi →
      z6.regs r' = u13.regs r' := fun r' hr' h1 h2 ↦
    (hz6k r' hr' h1 h2).trans ((hz5k r' hr' h1 h2).trans (hz4_13 r' hr'))
  obtain ⟨hlo_p, hhi_p⟩ := hpred_idx idx hidx_lt hle_q hgt_q
  unfold r3RankBigBranch
  exact ⟨z6, baseOff, min (T.count c) (baseOff + r3SampleStep A),
    (hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq hz6))))).mono (by omega),
    le_of_lt hlo_p, hhi_p, Nat.min_le_left _ _, by omega, hz6Lo, hz6Hi, h6_13, hz6m⟩

/-- Non-empty bucket continuation specification (`r3RankNonEmpty`). -/
private theorem r3RankNonEmpty_exec {w addr A c i r j : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A}
    {u10 : Data 52} (hA : 2 ≤ A) (hfits : R3Fits addr w A S hS) (hc : c < A)
    (hr_lt : r < r3NumChunks A S.length) (hj_lt : j < (r3Chunk A S r).length)
    (hcnt_pos : 0 < (r3Chunk A S r).count c)
    (hrk_decomp : strRank S c i = strRank S c (r * A) + strRank (r3Chunk A S r) c j)
    (hlayout : R3At addr w A S hS u10.mem)
    (h10b : u10.regs R3Reg.base = addr) (h10a1 : u10.regs R3Reg.arg1 = c)
    (h10a2 : u10.regs R3Reg.arg2 = i) (h10A : u10.regs R3Reg.rA = A)
    (h10Aux : u10.regs R3Reg.rAux = strRank S c (r * A)) (h10J : u10.regs R3Reg.rJ = j)
    (h10Ch : u10.regs R3Reg.rChunk = r3ChunkAddr addr w A S hS r)
    (h10LoC : u10.regs R3Reg.rLoC = bucketLo A (r3Chunk A S r) c)
    (h10C : u10.regs R3Reg.rC = (r3Chunk A S r).count c) :
    ∃ y, ExecWithin w r3RankNonEmpty u10 y
        (310 + 180 * (Nat.log 2 (r3XFastBits A) + 2) + 45 * (Nat.log 2 (r3SampleStep A) + 2)) ∧
      y.regs R3Reg.out = strRank S c i ∧
      y.regs R3Reg.base = addr ∧ y.regs R3Reg.arg1 = c ∧ y.regs R3Reg.arg2 = i ∧
      y.mem = u10.mem := by
  have ⟨hw5, hfitW, hfitMax, _, _, _, _, _, _, _, hChunkFits⟩ := hfits
  have ⟨_, _, _, hm3, _, _, _, _, _, _, hCAt⟩ := hlayout
  have hfitB : ∀ v, v ≤ addr + r3Words w A S hS + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt hv hfitW
  have hfitM : ∀ v, v ≤ S.length + A * r3NumChunks A S.length + r3SampleStep A + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt (le_trans hv (le_max_right _ _)) hfitMax
  set cAddr := r3ChunkAddr addr w A S hS r
  set T := r3Chunk A S r
  set prefX := strRank S c (r * A)
  have hcAddr_b : cAddr + 6 ≤ addr + r3Words w A S hS + 64 := r3_chunk_hdr_bound hr_lt
  obtain ⟨_, _, hc2m, _, _, _, _, _, hPermAt, _, _⟩ := hCAt r hr_lt
  obtain ⟨_, _, _, _, _, _, hfitPF, _, hwTN, _, _, _, _, _, _, _⟩ := hChunkFits r hr_lt
  have hq0_lt : bucketLo A T c < T.length := by
    have h1 : bucketLo A T (c + 1) ≤ bucketLo A T A := prefixSum_mono _ hc
    rw [bucketLo_succ T hc, bucketLo_top (r3Chunk_lt hS r)] at h1
    change bucketLo A T c + T.count c ≤ T.length at h1; omega
  have hf1_ex : ∃ u11, ExecWithin w (open R3Reg in ram[
      t1 ← #2; t1 ← rChunk + t1; pfBase ← *t1; pfIdx ← rLoC]) u10 u11 4 ∧
      u11.regs R3Reg.pfBase = r3ChunkPermAddr cAddr w A S r ∧
      u11.regs R3Reg.pfIdx = bucketLo A T c ∧
      (∀ r' : Fin 52, r'.val < 14 → u11.regs r' = u10.regs r') ∧ u11.mem = u10.mem := by
    have hf2 := hfitB 2 (by omega); have hfc2 := hfitB (cAddr + 2) (by omega)
    have hc2m10 : u10.mem (cAddr + 2) = r3ChunkPermAddr cAddr w A S r := hc2m
    refine WP.exists_execWithin ?_
    wram_exec [h10Ch, h10LoC, hc2m10, hf2, hfc2]
    refine ⟨by wram_simp [h10Ch, hc2m10], by wram_simp [h10LoC], fun r' hr' ↦ ?_, rfl⟩
    have h1 : r' ≠ R3Reg.pfIdx := fun he ↦ by subst he; rw [R3Reg.pfIdx_val] at hr'; omega
    have h2 : r' ≠ R3Reg.pfBase := fun he ↦ by subst he; rw [R3Reg.pfBase_val] at hr'; omega
    have h3 : r' ≠ R3Reg.t1 := fun he ↦ by subst he; rw [R3Reg.t1_val] at hr'; omega
    wram_simp [h1, h2, h3]
  rcases hf1_ex with ⟨u11, hu11, h11pfB, h11pfI, h11k, h11m⟩
  rcases permFwdCode_exec (by omega) hfitPF hwTN hq0_lt (h11m ▸ hPermAt)
      (x := u11.comap r3FwdMap) h11pfB h11pfI with ⟨w12, hw12, hw12o, _, _, hw12m⟩
  set u12 := w12.extend r3FwdMap u11
  have hu12 : ExecWithin w (permFwdCode.rename r3FwdMap) u11 u12 30 := hw12.rename r3FwdMap_inj
  have h12o : u12.regs R3Reg.pfOut = strSelect T c 0 := by
    change Function.extend r3FwdMap w12.regs u11.regs (r3FwdMap PermFwdReg.out) = _
    rw [r3FwdMap_inj.extend_apply, hw12o]
    have hq0' : bucketLo A T c + 0 < T.length := by simpa using hq0_lt
    have h1 := bucketPerm_apply_eq (r3Chunk_lt hS r) hc hcnt_pos hq0'
    simpa [r3ChunkPerm_eq, T] using h1
  have h12k : ∀ r' : Fin 52, r'.val < 16 → u12.regs r' = u11.regs r' :=
    r3_extend_lt16 (fun k ↦ by rw [r3FwdMap_val]; omega) w12 u11
  have h12m : u12.mem = u10.mem := hw12m.trans h11m
  have h12_10 : ∀ r' : Fin 52, r'.val < 14 → u12.regs r' = u10.regs r' :=
    fun r' hr' ↦ (h12k r' (by omega)).trans (h11k r' hr')
  have h12b := (h12_10 _ (by decide)).trans h10b
  have h12a1 := (h12_10 _ (by decide)).trans h10a1
  have h12a2 := (h12_10 _ (by decide)).trans h10a2
  have h12A := (h12_10 _ (by decide)).trans h10A
  have h12Aux := (h12_10 _ (by decide)).trans h10Aux
  have h12J := (h12_10 _ (by decide)).trans h10J
  have h12Ch := (h12_10 _ (by decide)).trans h10Ch
  have h12LoC := (h12_10 _ (by decide)).trans h10LoC
  have h12C := (h12_10 _ (by decide)).trans h10C
  unfold r3RankNonEmpty
  by_cases hfirst : strSelect T c 0 < j
  · have hj0 : 0 < j := by omega
    have hs1 : ∃ u13, ExecWithin w (open R3Reg in ram[
        t1 ← #3; t1 ← base + t1; t2 ← *t1]) u12 u13 3 ∧
        u13.regs R3Reg.t2 = r3SampleStep A ∧
        (∀ r' : Fin 52, r'.val < 14 → u13.regs r' = u12.regs r') ∧ u13.mem = u10.mem := by
      have hf3 := hfitB 3 (by omega); have hfa3 := hfitB (addr + 3) (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [h12b, h12m ▸ hm3, hf3, hfa3]
      refine ⟨by wram_simp [h12b, h12m ▸ hm3], fun r' hr' ↦ ?_, h12m⟩
      have h1 : r' ≠ R3Reg.t2 := fun he ↦ by subst he; rw [R3Reg.t2_val] at hr'; omega
      have h2 : r' ≠ R3Reg.t1 := fun he ↦ by subst he; rw [R3Reg.t1_val] at hr'; omega
      wram_simp [h1, h2]
    rcases hs1 with ⟨u13, hu13, h13t2, h13k, h13m⟩
    have h13b := (h13k _ (by decide)).trans h12b
    have h13a1 := (h13k _ (by decide)).trans h12a1
    have h13a2 := (h13k _ (by decide)).trans h12a2
    have h13A := (h13k _ (by decide)).trans h12A
    have h13Aux := (h13k _ (by decide)).trans h12Aux
    have h13J := (h13k _ (by decide)).trans h12J
    have h13Ch := (h13k _ (by decide)).trans h12Ch
    have h13LoC := (h13k _ (by decide)).trans h12LoC
    have h13C := (h13k _ (by decide)).trans h12C
    have hnarrow : ∃ u14 lo hi, ExecWithin w
        (.branch (.lt R3Reg.t2 R3Reg.rC) r3RankBigBranch
          (open R3Reg in ram[rLo ← #0; rHi ← rC])) u13 u14
          (262 + 180 * (Nat.log 2 (r3XFastBits A) + 2)) ∧
        lo ≤ strRank T c j ∧ strRank T c j ≤ hi ∧ hi ≤ T.count c ∧
        hi - lo ≤ r3SampleStep A ∧
        u14.regs R3Reg.base = addr ∧ u14.regs R3Reg.arg1 = c ∧ u14.regs R3Reg.arg2 = i ∧
        u14.regs R3Reg.rAux = prefX ∧ u14.regs R3Reg.rJ = j ∧ u14.regs R3Reg.rChunk = cAddr ∧
        u14.regs R3Reg.rLoC = bucketLo A T c ∧ u14.regs R3Reg.rLo = lo ∧
        u14.regs R3Reg.rHi = hi ∧ u14.mem = u10.mem := by
      by_cases hbig : r3SampleStep A < T.count c
      · rcases r3RankBigBranch_exec hA hfits hc hr_lt hj0 hj_lt hbig hfirst
            (h13m ▸ hlayout) h13b h13a1 h13A h13J h13Ch h13C with
          ⟨z6, lo, hi, hz6, hlo, hhi, hhiC, hsp, hz6Lo, hz6Hi, hz6k, hz6m⟩
        exact ⟨z6, lo, hi, (hz6.branch_pos (cond := .lt R3Reg.t2 R3Reg.rC)
            (by change u13.regs R3Reg.t2 < u13.regs R3Reg.rC; rw [h13t2, h13C]; exact hbig)).mono
            (by omega), hlo, hhi, hhiC, hsp,
          (hz6k _ (by decide) (by decide) (by decide)).trans h13b,
          (hz6k _ (by decide) (by decide) (by decide)).trans h13a1,
          (hz6k _ (by decide) (by decide) (by decide)).trans h13a2,
          (hz6k _ (by decide) (by decide) (by decide)).trans h13Aux,
          (hz6k _ (by decide) (by decide) (by decide)).trans h13J,
          (hz6k _ (by decide) (by decide) (by decide)).trans h13Ch,
          (hz6k _ (by decide) (by decide) (by decide)).trans h13LoC,
          hz6Lo, hz6Hi, hz6m.trans h13m⟩
      · have hsm : ∃ z, ExecWithin w
            (open R3Reg in (ram[rLo ← #0; rHi ← rC] : Code .standard 52)) u13 z 2 ∧
            z.regs R3Reg.base = addr ∧ z.regs R3Reg.arg1 = c ∧ z.regs R3Reg.arg2 = i ∧
            z.regs R3Reg.rAux = prefX ∧ z.regs R3Reg.rJ = j ∧ z.regs R3Reg.rChunk = cAddr ∧
            z.regs R3Reg.rLoC = bucketLo A T c ∧ z.regs R3Reg.rLo = 0 ∧
            z.regs R3Reg.rHi = T.count c ∧ z.mem = u10.mem := by
          have hf0 := hfitB 0 (by omega)
          refine WP.exists_execWithin ?_; wram_exec [h13C, hf0]
          wram_simp [h13b, h13a1, h13a2, h13Aux, h13J, h13Ch, h13LoC, h13C, h13m]
        rcases hsm with ⟨z, hz, zb, za1, za2, zAux, zJ, zCh, zLoC, zLo, zHi, zm⟩
        exact ⟨z, 0, T.count c, (hz.branch_neg (cond := .lt R3Reg.t2 R3Reg.rC)
            (by change ¬ u13.regs R3Reg.t2 < u13.regs R3Reg.rC; rw [h13t2, h13C]; exact hbig)).mono
            (by omega), Nat.zero_le _, strRank_le_count T c j, le_rfl, by omega,
          zb, za1, za2, zAux, zJ, zCh, zLoC, zLo, zHi, zm⟩
    rcases hnarrow with ⟨u14, lo, hi, hu14, hlo_a, hhi_a, hhi_c, hspan, h14b, h14a1, h14a2,
      h14Aux, h14J, h14Ch, h14LoC, h14Lo, h14Hi, h14m⟩
    have hpow_sp : hi - lo < 2 ^ (Nat.log 2 (r3SampleStep A) + 1) :=
      lt_of_le_of_lt hspan (Nat.lt_pow_succ_log_self (by omega) _)
    rcases r3RankLoop_exec hA hfits hc hr_lt hlayout
        (Nat.log 2 (r3SampleStep A) + 1) lo hi u14 hlo_a hhi_a hhi_c hpow_sp h14m
        h14b h14a1 h14Ch h14J h14Lo h14Hi h14LoC with ⟨u15, hu15, h15Lo, h15k, h15m⟩
    have h15b := (h15k _ (by decide) (by decide) (by decide) (by decide)).trans h14b
    have h15a1 := (h15k _ (by decide) (by decide) (by decide) (by decide)).trans h14a1
    have h15a2 := (h15k _ (by decide) (by decide) (by decide) (by decide)).trans h14a2
    have h15Aux := (h15k _ (by decide) (by decide) (by decide) (by decide)).trans h14Aux
    have hfin : ∃ y, ExecWithin w (open R3Reg in (ram[out ← rAux + rLo] : Code .standard 52))
        u15 y 1 ∧ y.regs R3Reg.out = strRank S c i ∧ y.regs R3Reg.base = addr ∧
        y.regs R3Reg.arg1 = c ∧ y.regs R3Reg.arg2 = i ∧ y.mem = u10.mem := by
      have hfout : Fits w (prefX + strRank T c j) := by
        rw [← hrk_decomp]
        exact hfitM _
          (le_trans (strRank_le_count S c i) (le_trans List.count_le_length (by omega)))
      refine WP.exists_execWithin ?_; wram_exec [h15Aux, h15Lo, hfout]
      exact ⟨by wram_simp [h15Aux, h15Lo]; exact hrk_decomp.symm, by wram_simp [h15b],
        by wram_simp [h15a1], by wram_simp [h15a2], h15m⟩
    rcases hfin with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    exact ⟨y, (hu11.seq (hu12.seq ((hu13.seq (hu14.seq (hu15.seq hy))).branch_pos
        (cond := .lt R3Reg.pfOut R3Reg.rJ)
        (by change u12.regs R3Reg.pfOut < u12.regs R3Reg.rJ; rw [h12o, h12J]; exact hfirst)))).mono
        (by clear * -; omega), hyo, hyb, hya1, hya2, hym⟩
  · have hloc0 : strRank T c j = 0 := by
      have := (strSelect_lt_iff_lt_strRank (j := j) hcnt_pos).not.mp hfirst; omega
    have hret : ∃ y, ExecWithin w (open R3Reg in (ram[out ← rAux] : Code .standard 52))
        u12 y 1 ∧ y.regs R3Reg.out = prefX ∧ y.regs R3Reg.base = addr ∧
        y.regs R3Reg.arg1 = c ∧ y.regs R3Reg.arg2 = i ∧ y.mem = u10.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h12Aux]
      wram_simp [h12b, h12a1, h12a2, h12Aux, h12m]
    rcases hret with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    exact ⟨y, (hu11.seq (hu12.seq (hy.branch_neg (cond := .lt R3Reg.pfOut R3Reg.rJ)
        (by
          change ¬ u12.regs R3Reg.pfOut < u12.regs R3Reg.rJ
          rw [h12o, h12J]; exact hfirst)))).mono (by clear * -; omega),
      by rw [hyo, hrk_decomp, hloc0, Nat.add_zero], hyb, hya1, hya2, hym⟩

/-- **`r3RankCode` correctness**: returns `strRank S c i` in at most
`1,700 + 180 * (Nat.log 2 (r3XFastBits A) + 2) + 45 * (Nat.log 2 (r3SampleStep A) + 2)` Word-RAM
instructions (`O(log log A)` time) without modifying memory or input registers. -/
theorem r3RankCode_exec {w addr A c i : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A} {x : Data 52}
    (hA : 2 ≤ A) (hfits : R3Fits addr w A S hS) (hc : c < A) (hi : i ≤ S.length)
    (hlayout : R3At addr w A S hS x.mem)
    (hbase : x.regs R3Reg.base = addr) (harg1 : x.regs R3Reg.arg1 = c)
    (harg2 : x.regs R3Reg.arg2 = i) :
    ∃ y, ExecWithin w r3RankCode x y
        (1700 + 180 * (Nat.log 2 (r3XFastBits A) + 2) + 45 * (Nat.log 2 (r3SampleStep A) + 2)) ∧
      y.regs R3Reg.out = strRank S c i ∧
      y.regs R3Reg.base = addr ∧ y.regs R3Reg.arg1 = c ∧ y.regs R3Reg.arg2 = i ∧
      y.mem = x.mem := by
  have ⟨hw5, hfitW, hfitMax, _, hfitX0, hwXN, hwXM, hwXB, hXb, hwA, hChunkFits⟩ := hfits
  have ⟨hm0, hm1, hm2, hm3, _, hm5, hm6, hmTab, _, hX0At, hCAt⟩ := hlayout
  have hfitB : ∀ v, v ≤ addr + r3Words w A S hS + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt hv hfitW
  have hfitM : ∀ v, v ≤ S.length + A * r3NumChunks A S.length + r3SampleStep A + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt (le_trans hv (le_max_right _ _)) hfitMax
  have hfitA2 : ∀ v, v ≤ A * A + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt (le_trans hv (le_max_left _ _)) hfitMax
  have hm0' : x.mem addr = A := by simpa using hm0
  set C := r3NumChunks A S.length
  set xs := r3GlobalCounts A S
  set gc := prefixSum xs (c * C)
  have hxs_len : xs.length = A * C := r3GlobalCounts_length A S
  have hxs_sum : xs.sum = S.length := r3GlobalCounts_sum (by omega) hS
  have hcC_le : c * C ≤ A * C := Nat.mul_le_mul_right C (le_of_lt hc)
  have hgc_eq : gc = ((List.range c).map fun c' ↦ S.count c').sum := by
    have h := r3GlobalCounts_prefixSum (by omega) S (c := c) (r := 0)
      (by omega) (le_of_lt hc) (Nat.zero_le C)
    simpa [gc, xs, C, strRank_eq] using h
  have hgc_le : gc ≤ S.length := by rw [← hxs_sum]; exact prefixSum_le_sum xs _
  -- Step 1: `p1` + `r3PrefSumSub` -> `t2 = gc`
  have hp1 : ∃ u1, ExecWithin w (open R3Reg in ram[
      rA ← *base; t1 ← #2; t1 ← base + t1; rC ← *t1;
      t1 ← #5; t1 ← base + t1; bsBase ← *t1; rAux ← arg1 * rC; t1 ← rAux]) x u1 9 ∧
      u1.regs R3Reg.base = addr ∧ u1.regs R3Reg.arg1 = c ∧ u1.regs R3Reg.arg2 = i ∧
      u1.regs R3Reg.rA = A ∧ u1.regs R3Reg.rC = C ∧ u1.regs R3Reg.rAux = c * C ∧
      u1.regs R3Reg.t1 = c * C ∧ u1.regs R3Reg.bsBase = r3X0Addr addr w A S ∧
      u1.mem = x.mem := by
    have hf2 := hfitB 2 (by omega); have hf5 := hfitB 5 (by omega)
    have hfa2 := hfitB (addr + 2) (by omega); have hfa5 := hfitB (addr + 5) (by omega)
    have hfcC := hfitM (c * C) (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hbase, harg1, harg2, hm0', hm2, hm5, hf2, hf5, hfa2, hfa5, hfcC]
    wram_simp [hbase, harg1, harg2, hm0', hm2, hm5]
  rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1a2, h1A, h1C, h1Aux, h1t1, h1bsB, h1m⟩
  rcases r3PrefSumSub_exec (xs := xs) hw5 hfitX0 hwXN hwXM hwXB hXb (by omega)
      (hfitM _ (by change gc + c * C + 1 ≤ S.length + A * C + r3SampleStep A + 64; omega))
      (h1m ▸ hX0At) h1bsB h1t1 with ⟨u2, hu2, h2t2, h2k, h2m⟩
  rw [h1m] at h2m
  have h2t2' : u2.regs R3Reg.t2 = gc := h2t2
  have h2b := (h2k R3Reg.base (by decide)).trans h1b
  have h2a1 := (h2k R3Reg.arg1 (by decide)).trans h1a1
  have h2a2 := (h2k R3Reg.arg2 (by decide)).trans h1a2
  have h2A := (h2k R3Reg.rA (by decide)).trans h1A
  have h2C := (h2k R3Reg.rC (by decide)).trans h1C
  have h2Aux := (h2k R3Reg.rAux (by decide)).trans h1Aux
  -- Step 2: `pCheckN` (`rJ ← gc`, `rMid ← N`)
  have hpCN : ∃ u3, ExecWithin w (open R3Reg in ram[
      rJ ← t2; t1 ← #1; t1 ← base + t1; rMid ← *t1]) u2 u3 4 ∧
      u3.regs R3Reg.base = addr ∧ u3.regs R3Reg.arg1 = c ∧ u3.regs R3Reg.arg2 = i ∧
      u3.regs R3Reg.rA = A ∧ u3.regs R3Reg.rC = C ∧ u3.regs R3Reg.rAux = c * C ∧
      u3.regs R3Reg.rJ = gc ∧ u3.regs R3Reg.rMid = S.length ∧ u3.mem = x.mem := by
    have hf1 := hfitB 1 (by omega); have hfa1 := hfitB (addr + 1) (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [h2t2', h2b, h2m ▸ hm1, hf1, hfa1]
    wram_simp [h2b, h2a1, h2a2, h2A, h2C, h2Aux, h2t2', h2m ▸ hm1, h2m]
  rcases hpCN with ⟨u3, hu3, h3b, h3a1, h3a2, h3A, h3C, h3Aux, h3J, h3Mid, h3m⟩
  unfold r3RankCode
  by_cases hiN : i = S.length
  · -- Branch `i = N`: return `prefixSum xs ((c + 1) * C) - gc = S.count c = strRank S c N`.
    have hc1C_le : c * C + C ≤ A * C := by
      have : (c + 1) * C ≤ A * C := Nat.mul_le_mul_right C hc
      have : (c + 1) * C = c * C + C := by ring
      omega
    have hgc1_eq : prefixSum xs (c * C + C) = gc + S.count c := by
      have h1 : c * C + C = (c + 1) * C := by ring
      rw [h1]
      have hle' : (c + 1) * r3NumChunks A S.length + 0 ≤ A * r3NumChunks A S.length := by
        simpa [C] using Nat.mul_le_mul_right C hc
      have h := r3GlobalCounts_prefixSum (by omega) S (c := c + 1) (r := 0)
        hle' hc (Nat.zero_le C)
      have h0 : (if c + 1 < A then strRank S (c + 1) (0 * A) else 0) = 0 := by
        split_ifs <;> simp [strRank_eq]
      rw [Nat.add_zero, h0, Nat.add_zero, List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton] at h
      rw [h, hgc_eq, Nat.add_zero]
    have hgc1_le : prefixSum xs (c * C + C) ≤ S.length := by
      rw [← hxs_sum]; exact prefixSum_le_sum xs _
    have hbe1 : ∃ u4, ExecWithin w (open R3Reg in ram[
        t1 ← rAux + rC; t2 ← #5; t2 ← base + t2; bsBase ← *t2]) u3 u4 4 ∧
        u4.regs R3Reg.base = addr ∧ u4.regs R3Reg.arg1 = c ∧ u4.regs R3Reg.arg2 = i ∧
        u4.regs R3Reg.rJ = gc ∧ u4.regs R3Reg.t1 = c * C + C ∧
        u4.regs R3Reg.bsBase = r3X0Addr addr w A S ∧ u4.mem = x.mem := by
      have hfc1 := hfitM (c * C + C) (by omega)
      have hf5 := hfitB 5 (by omega); have hfa5 := hfitB (addr + 5) (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [h3Aux, h3C, h3b, h3m ▸ hm5, hfc1, hf5, hfa5]
      wram_simp [h3b, h3a1, h3a2, h3J, h3Aux, h3C, h3m ▸ hm5, h3m]
    rcases hbe1 with ⟨u4, hu4, h4b, h4a1, h4a2, h4J, h4t1, h4bsB, h4m⟩
    rcases r3PrefSumSub_exec (xs := xs) hw5 hfitX0 hwXN hwXM hwXB hXb (by omega)
        (hfitM _ (by omega)) (h4m ▸ hX0At) h4bsB h4t1 with ⟨u5, hu5, h5t2, h5k, h5m⟩
    rw [h4m] at h5m
    have h5t2' : u5.regs R3Reg.t2 = prefixSum xs (c * C + C) := h5t2
    have h5b := (h5k R3Reg.base (by decide)).trans h4b
    have h5a1 := (h5k R3Reg.arg1 (by decide)).trans h4a1
    have h5a2 := (h5k R3Reg.arg2 (by decide)).trans h4a2
    have h5J := (h5k R3Reg.rJ (by decide)).trans h4J
    have hbe2 : ∃ y, ExecWithin w (open R3Reg in (ram[out ← t2 - rJ] : Code .standard 52))
        u5 y 1 ∧ y.regs R3Reg.out = S.count c ∧ y.regs R3Reg.base = addr ∧
        y.regs R3Reg.arg1 = c ∧ y.regs R3Reg.arg2 = i ∧ y.mem = x.mem := by
      have hfsub : Fits w (prefixSum xs (c * C + C) - gc) := by
        rw [hgc1_eq, Nat.add_sub_cancel_left]
        exact hfitM _ (le_trans List.count_le_length (by omega))
      refine WP.exists_execWithin ?_
      wram_exec [h5t2', h5J, hfsub]
      refine ⟨by wram_simp [h5t2', h5J, hgc1_eq], by wram_simp [h5b],
        by wram_simp [h5a1], by wram_simp [h5a2], h5m⟩
    rcases hbe2 with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    have hrk_eq : strRank S c i = S.count c := by rw [hiN]; simp [strRank_eq]
    exact ⟨y, (hu1.seq (hu2.seq (hu3.seq ((hu4.seq (hu5.seq hy)).branch_pos
        (cond := .eq R3Reg.arg2 R3Reg.rMid)
        (by change u3.regs R3Reg.arg2 = u3.regs R3Reg.rMid; rw [h3a2, h3Mid]; exact hiN))))).mono
        (by omega), hyo.trans hrk_eq.symm, hyb, hya1, hya2, hym⟩
  · -- Branch `i < N`: decompose into chunk `r = i / A` and local offset `j = i % A`.
    have hi_lt : i < S.length := by omega
    set r := i / A; set j := i % A
    have hdec := r3_rank_decomp (by omega : 1 ≤ A) S c hi_lt
    change r < C ∧ j < (r3Chunk A S r).length ∧
      strRank S c i = strRank S c (r * A) + strRank (r3Chunk A S r) c j at hdec
    obtain ⟨hr_lt, hj_lt, hrk_decomp⟩ := hdec
    have hC_pos : 1 ≤ C := r3NumChunks_pos (by omega) (by omega)
    have hcCr_le : c * C + r ≤ A * C := by
      have : (c + 1) * C ≤ A * C := Nat.mul_le_mul_right C hc
      have : (c + 1) * C = c * C + C := by ring
      omega
    have hprefR_eq : prefixSum xs (c * C + r) = gc + strRank S c (r * A) := by
      have h := r3GlobalCounts_prefixSum (by omega) S hcCr_le (le_of_lt hc) (le_of_lt hr_lt)
      simpa [xs, C, hgc_eq, hc] using h
    have hprefR_le : prefixSum xs (c * C + r) ≤ S.length := by
      rw [← hxs_sum]; exact prefixSum_le_sum xs _
    -- `pChunk1` + `r3PrefSumSub` -> `t2 = gc + strRank S c (r * A)`
    have hpc1 : ∃ u4, ExecWithin w (open R3Reg in ram[
        rR ← arg2 / rA; rMid ← arg2 % rA;
        t1 ← rAux + rR; t2 ← #5; t2 ← base + t2; bsBase ← *t2]) u3 u4 6 ∧
        u4.regs R3Reg.base = addr ∧ u4.regs R3Reg.arg1 = c ∧ u4.regs R3Reg.arg2 = i ∧
        u4.regs R3Reg.rA = A ∧ u4.regs R3Reg.rJ = gc ∧ u4.regs R3Reg.rR = r ∧
        u4.regs R3Reg.rMid = j ∧ u4.regs R3Reg.t1 = c * C + r ∧
        u4.regs R3Reg.bsBase = r3X0Addr addr w A S ∧ u4.mem = x.mem := by
      have hfr := hfitM r (le_trans (Nat.div_le_self i A) (by omega))
      have hfj := hfitM j (le_trans (Nat.mod_le i A) (by omega))
      have hfcr := hfitM (c * C + r) (by omega)
      have hf5 := hfitB 5 (by omega); have hfa5 := hfitB (addr + 5) (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [h3a2, h3A, h3Aux, h3b, h3m ▸ hm5, hfr, hfj, hfcr, hf5, hfa5]
      refine ⟨by wram_simp [h3b], by wram_simp [h3a1], by wram_simp [h3a2], by wram_simp [h3A],
        by wram_simp [h3J], by wram_simp [h3a2, h3A]; rfl, by wram_simp [h3a2, h3A]; rfl,
        by wram_simp [h3Aux, h3a2, h3A]; rfl, by wram_simp [h3b, h3m ▸ hm5], h3m⟩
    rcases hpc1 with ⟨u4, hu4, h4b, h4a1, h4a2, h4A, h4J, h4R, h4Mid, h4t1, h4bsB, h4m⟩
    rcases r3PrefSumSub_exec (xs := xs) hw5 hfitX0 hwXN hwXM hwXB hXb (by omega)
        (hfitM _ (by omega)) (h4m ▸ hX0At) h4bsB h4t1 with ⟨u5, hu5, h5t2, h5k, h5m⟩
    rw [h4m] at h5m
    have h5t2' : u5.regs R3Reg.t2 = prefixSum xs (c * C + r) := h5t2
    have h5b := (h5k R3Reg.base (by decide)).trans h4b
    have h5a1 := (h5k R3Reg.arg1 (by decide)).trans h4a1
    have h5a2 := (h5k R3Reg.arg2 (by decide)).trans h4a2
    have h5A := (h5k R3Reg.rA (by decide)).trans h4A
    have h5J := (h5k R3Reg.rJ (by decide)).trans h4J
    have h5R := (h5k R3Reg.rR (by decide)).trans h4R
    have h5Mid := (h5k R3Reg.rMid (by decide)).trans h4Mid
    -- `pChunk2` + `r3PrefSumSub` -> `rAux = strRank S c (r * A)`, `rJ = j`, `t2 = bucketLo A T c`
    set cAddr := r3ChunkAddr addr w A S hS r
    set T := r3Chunk A S r
    set Ar := r3ChunkA A S r
    set prefX := strRank S c (r * A)
    have hT_le_A : T.length ≤ A := r3Chunk_length_le A S r
    have hT_le_S : T.length ≤ S.length := by dsimp only [T]; rw [r3Chunk_eq]; simp
    have hA_le_AC : A ≤ A * C := Nat.le_mul_of_pos_right A hC_pos
    have htab_b : addr + 7 + r ≤ addr + r3Words w A S hS + 64 := by
      obtain ⟨hsh, h0, hX1, hX0, hc0⟩ := r3_layout_addr_eqs addr w A S hS
      omega
    have hcAddr_b : cAddr + 6 ≤ addr + r3Words w A S hS + 64 := r3_chunk_hdr_bound hr_lt
    obtain ⟨_, hc1m, hc2m, hc3m, hc4m, hc5m, _, hAr0At, hPermAt, hXFAt, hOffAt⟩ := hCAt r hr_lt
    obtain ⟨_, hfitA0, hwAN, hwAM, hwAB, hAb, hfitPF, _, hwTN, _, _, _,
      hfitXF, hwDir, hwSlot, hfitOffs⟩ := hChunkFits r hr_lt
    have hpc2 : ∃ u6, ExecWithin w (open R3Reg in ram[
        rAux ← t2 - rJ; rJ ← rMid;
        t1 ← #6; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rR; rChunk ← *t1;
        t1 ← #1; t1 ← rChunk + t1; bsBase ← *t1; t1 ← arg1]) u5 u6 11 ∧
        u6.regs R3Reg.base = addr ∧ u6.regs R3Reg.arg1 = c ∧ u6.regs R3Reg.arg2 = i ∧
        u6.regs R3Reg.rA = A ∧ u6.regs R3Reg.rAux = prefX ∧ u6.regs R3Reg.rJ = j ∧
        u6.regs R3Reg.rChunk = cAddr ∧ u6.regs R3Reg.bsBase = r3ChunkA0Addr cAddr w A S r ∧
        u6.regs R3Reg.t1 = c ∧ u6.mem = x.mem := by
      have hfpx : Fits w (prefixSum xs (c * C + r) - gc) := by
        rw [hprefR_eq, Nat.add_sub_cancel_left]
        exact hfitM _ (le_trans (strRank_le_count S c _) (le_trans List.count_le_length (by omega)))
      have hf6 := hfitB 6 (by omega); have hf1 := hfitB 1 (by omega)
      have hfa6 := hfitB (addr + 6) (by omega); have hfa7r := hfitB (addr + 7 + r) htab_b
      have hfc1 := hfitB (cAddr + 1) (by omega)
      have hmTab' : u5.mem (addr + 7 + r) = cAddr := h5m ▸ hmTab r hr_lt
      have hc1m' : u5.mem (cAddr + 1) = r3ChunkA0Addr cAddr w A S r := h5m ▸ hc1m
      refine WP.exists_execWithin ?_
      wram_exec [h5t2', h5J, h5Mid, h5b, h5R, h5a1, h5m ▸ hm6, hmTab', hc1m',
        hfpx, hf6, hf1, hfa6, hfa7r, hfc1]
      refine ⟨by wram_simp [h5b], by wram_simp [h5a1], by wram_simp [h5a2], by wram_simp [h5A],
        by wram_simp [h5t2', h5J, hprefR_eq], by wram_simp [h5Mid],
        by wram_simp [h5b, h5R, h5m ▸ hm6, hmTab'],
        by wram_simp [h5b, h5R, h5m ▸ hm6, hmTab', hc1m'],
        by wram_simp [h5a1], h5m⟩
    rcases hpc2 with ⟨u6, hu6, h6b, h6a1, h6a2, h6A, h6Aux, h6J, h6Ch, h6bsB, h6t1, h6m⟩
    have hlo_le : bucketLo A T c ≤ T.length := by
      have h1 := prefixSum_le_sum (r3ChunkCounts A S r) c; rwa [r3ChunkCounts_sum hS r] at h1
    rcases r3PrefSumSub_exec (xs := r3ChunkCounts A S r) hw5 hfitA0 hwAN hwAM hwAB hAb
        (by rw [r3ChunkCounts_length]; exact le_of_lt hc)
        (hfitM _ (by
          change bucketLo A T c + c + 1 ≤ S.length + A * C + r3SampleStep A + 64
          clear * - hlo_le hT_le_S hc hA_le_AC; omega))
        (h6m ▸ hAr0At) h6bsB h6t1 with ⟨u7, hu7, h7t2, h7k, h7m⟩
    rw [h6m] at h7m
    have h7t2' : u7.regs R3Reg.t2 = bucketLo A T c := h7t2
    have h7b := (h7k R3Reg.base (by decide)).trans h6b
    have h7a1 := (h7k R3Reg.arg1 (by decide)).trans h6a1
    have h7a2 := (h7k R3Reg.arg2 (by decide)).trans h6a2
    have h7A := (h7k R3Reg.rA (by decide)).trans h6A
    have h7Aux := (h7k R3Reg.rAux (by decide)).trans h6Aux
    have h7J := (h7k R3Reg.rJ (by decide)).trans h6J
    have h7Ch := (h7k R3Reg.rChunk (by decide)).trans h6Ch
    -- `pChunk3` + `r3PrefSumSub` -> `rLoC = bucketLo A T c`, `t2 = bucketLo A T (c + 1)`
    have hpc3 : ∃ u8, ExecWithin w (open R3Reg in ram[
        rLoC ← t2; t2 ← #1; t1 ← arg1 + t2;
        t2 ← #1; t2 ← rChunk + t2; bsBase ← *t2]) u7 u8 6 ∧
        u8.regs R3Reg.base = addr ∧ u8.regs R3Reg.arg1 = c ∧ u8.regs R3Reg.arg2 = i ∧
        u8.regs R3Reg.rA = A ∧ u8.regs R3Reg.rAux = prefX ∧ u8.regs R3Reg.rJ = j ∧
        u8.regs R3Reg.rChunk = cAddr ∧ u8.regs R3Reg.rLoC = bucketLo A T c ∧
        u8.regs R3Reg.t1 = c + 1 ∧ u8.regs R3Reg.bsBase = r3ChunkA0Addr cAddr w A S r ∧
        u8.mem = x.mem := by
      have hf1 := hfitB 1 (by omega); have hfc1 := hfitB (cAddr + 1) (by omega)
      have hfc1' := hfitM (c + 1) (by clear * - hc hA_le_AC; omega)
      have hc1m7 : u7.mem (cAddr + 1) = r3ChunkA0Addr cAddr w A S r := h7m ▸ hc1m
      refine WP.exists_execWithin ?_
      wram_exec [h7t2', h7a1, h7Ch, hc1m7, hf1, hfc1, hfc1']
      wram_simp [h7b, h7a1, h7a2, h7A, h7Aux, h7J, h7Ch, h7t2', hc1m7, h7m]
    rcases hpc3 with ⟨u8, hu8, h8b, h8a1, h8a2, h8A, h8Aux, h8J, h8Ch, h8LoC, h8t1, h8bsB, h8m⟩
    have hhi_le : bucketLo A T (c + 1) ≤ T.length := by
      have h1 := prefixSum_le_sum (r3ChunkCounts A S r) (c + 1); rwa [r3ChunkCounts_sum hS r] at h1
    rcases r3PrefSumSub_exec (xs := r3ChunkCounts A S r) hw5 hfitA0 hwAN hwAM hwAB hAb
        (by rw [r3ChunkCounts_length]; exact hc)
        (hfitM _ (by
          change bucketLo A T (c + 1) + (c + 1) + 1 ≤ S.length + A * C + r3SampleStep A + 64
          clear * - hhi_le hT_le_S hc hA_le_AC; omega))
        (h8m ▸ hAr0At) h8bsB h8t1 with ⟨u9, hu9, h9t2, h9k, h9m⟩
    rw [h8m] at h9m
    have h9t2' : u9.regs R3Reg.t2 = bucketLo A T (c + 1) := h9t2
    have h9b := (h9k R3Reg.base (by decide)).trans h8b
    have h9a1 := (h9k R3Reg.arg1 (by decide)).trans h8a1
    have h9a2 := (h9k R3Reg.arg2 (by decide)).trans h8a2
    have h9A := (h9k R3Reg.rA (by decide)).trans h8A
    have h9Aux := (h9k R3Reg.rAux (by decide)).trans h8Aux
    have h9J := (h9k R3Reg.rJ (by decide)).trans h8J
    have h9Ch := (h9k R3Reg.rChunk (by decide)).trans h8Ch
    have h9LoC := (h9k R3Reg.rLoC (by decide)).trans h8LoC
    -- `pChunk4` -> `rC = T.count c`, `t1 = 0`
    have hcnt_sub : bucketLo A T (c + 1) - bucketLo A T c = T.count c := by
      rw [bucketLo_succ T hc]; omega
    have hpc4 : ∃ u10, ExecWithin w (open R3Reg in ram[rC ← t2 - rLoC; t1 ← #0]) u9 u10 2 ∧
        u10.regs R3Reg.base = addr ∧ u10.regs R3Reg.arg1 = c ∧ u10.regs R3Reg.arg2 = i ∧
        u10.regs R3Reg.rA = A ∧ u10.regs R3Reg.rAux = prefX ∧ u10.regs R3Reg.rJ = j ∧
        u10.regs R3Reg.rChunk = cAddr ∧ u10.regs R3Reg.rLoC = bucketLo A T c ∧
        u10.regs R3Reg.rC = T.count c ∧ u10.regs R3Reg.t1 = 0 ∧ u10.mem = x.mem := by
      have hf0 := hfitB 0 (by omega)
      have hfcnt : Fits w (bucketLo A T (c + 1) - bucketLo A T c) := by
        rw [hcnt_sub]
        have hct : T.count c ≤ T.length := List.count_le_length
        exact hfitM _ (by clear * - hct hT_le_S; omega)
      refine WP.exists_execWithin ?_
      wram_exec [h9t2', h9LoC, hf0, hfcnt]
      refine ⟨by wram_simp [h9b], by wram_simp [h9a1], by wram_simp [h9a2], by wram_simp [h9A],
        by wram_simp [h9Aux], by wram_simp [h9J], by wram_simp [h9Ch], by wram_simp [h9LoC],
        by wram_simp [h9t2', h9LoC, hcnt_sub], by wram_simp, h9m⟩
    rcases hpc4 with ⟨u10, hu10, h10b, h10a1, h10a2, h10A, h10Aux, h10J, h10Ch, h10LoC, h10C,
      h10t1, h10m⟩
    by_cases hcnt0 : T.count c = 0
    · have hloc0 : strRank T c j = 0 := by have := strRank_le_count T c j; omega
      have hret : ∃ y, ExecWithin w (open R3Reg in (ram[out ← rAux] : Code .standard 52))
          u10 y 1 ∧ y.regs R3Reg.out = prefX ∧ y.regs R3Reg.base = addr ∧
          y.regs R3Reg.arg1 = c ∧ y.regs R3Reg.arg2 = i ∧ y.mem = x.mem := by
        refine WP.exists_execWithin ?_; wram_exec [h10Aux]
        wram_simp [h10b, h10a1, h10a2, h10Aux, h10m]
      rcases hret with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
      have hbr1 := hy.branch_pos (cond := .eq R3Reg.rC R3Reg.t1) (neg := r3RankNonEmpty)
        (by change u10.regs R3Reg.rC = u10.regs R3Reg.t1; rw [h10C, h10t1]; exact hcnt0)
      exact ⟨y, (hu1.seq (hu2.seq (hu3.seq
          ((hu4.seq (hu5.seq (hu6.seq (hu7.seq (hu8.seq (hu9.seq (hu10.seq hbr1))))))).branch_neg
            (cond := .eq R3Reg.arg2 R3Reg.rMid)
            (by change u3.regs R3Reg.arg2 ≠
              u3.regs R3Reg.rMid; rw [h3a2, h3Mid]; exact hiN))))).mono
          (by clear * -; omega),
        by rw [hyo, hrk_decomp, hloc0, Nat.add_zero], hyb, hya1, hya2, hym⟩
    · have hcnt_pos : 0 < T.count c := by omega
      rcases r3RankNonEmpty_exec hA hfits hc hr_lt hj_lt hcnt_pos hrk_decomp
          (h10m ▸ hlayout) h10b h10a1 h10a2 h10A h10Aux h10J h10Ch h10LoC h10C with
        ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
      have hne := hy.branch_neg (cond := .eq R3Reg.rC R3Reg.t1)
        (pos := open R3Reg in (ram[out ← rAux] : Code .standard 52))
        (by change u10.regs R3Reg.rC ≠ u10.regs R3Reg.t1; rw [h10C, h10t1]; exact hcnt0)
      exact ⟨y, (hu1.seq (hu2.seq (hu3.seq
          ((hu4.seq (hu5.seq (hu6.seq (hu7.seq (hu8.seq (hu9.seq (hu10.seq hne))))))).branch_neg
            (cond := .eq R3Reg.arg2 R3Reg.rMid)
            (by change u3.regs R3Reg.arg2 ≠
              u3.regs R3Reg.rMid; rw [h3a2, h3Mid]; exact hiN))))).mono
          (by clear * -; omega),
        hyo, hyb, hya1, hya2, hym.trans h10m⟩

end Papers.arxiv_2311_02427
