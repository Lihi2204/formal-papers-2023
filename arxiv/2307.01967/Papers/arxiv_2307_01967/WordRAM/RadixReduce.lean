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

public import Papers.arxiv_2307_01967.WordRAM.Primitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Polynomial-Alphabet Rank Reduction (`radixReduceProg`)

Certified `Memory.Prog` implementation (`Realizes .exact`, zero local work) of `O(c · n)`
base-`(n + 1)` LSD radix sort and dense 1-based rank assignment mapping any string `T` of length
`n` with characters `< (n + 1)^c` to an order-isomorphic string `R'` with entries in `{1, …, n}`.

## Main definitions

* `Papers.arxiv_2307_01967.RadixReduceArgs` and its `WordEncoding` instance.
* `Papers.arxiv_2307_01967.radixReduceProg`, `Papers.arxiv_2307_01967.RadixReduceSafe`.

## Main results

* `Papers.arxiv_2307_01967.radixReduceProg_realizes`, `radixReduceProg_spec`: `O(c · n)`
  exact order-isomorphic dense alphabet reduction to `[1, n]`.
* `Papers.arxiv_2307_01967.isSuffixArray_of_orderIso`, `lcpArray_of_orderIso`: suffix array
  and LCP invariance under any order-isomorphic alphabet map.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.CountingSort
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem nat_mod_mul_split (x a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    x % (a * b) = x % a + a * ((x / a) % b) := by
  have h1 := Nat.div_add_mod x a
  have h2 := Nat.div_add_mod (x / a) b
  have h3 : x = a * b * (x / a / b) + (x % a + a * ((x / a) % b)) := by nlinarith
  have hlt1 : x % a < a := Nat.mod_lt _ ha
  have hlt2 : (x / a) % b < b := Nat.mod_lt _ hb
  have hlt_s : x % a + a * ((x / a) % b) < a * b := by nlinarith
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_s]

private theorem nat_base_le_of_digit {r1 r2 d1 d2 M : ℕ} (hr1 : r1 < M)
    (h : d1 < d2 ∨ (d1 = d2 ∧ r1 ≤ r2)) :
    r1 + M * d1 ≤ r2 + M * d2 := by
  rcases h with hlt | ⟨rfl, hle⟩
  · have hstep : M * (d1 + 1) ≤ M * d2 := Nat.mul_le_mul_left M hlt
    rw [Nat.mul_add, Nat.mul_one] at hstep
    omega
  · omega

public section

/-- Any order-isomorphic alphabet transformation preserves `IsSuffixArray`. -/
theorem isSuffixArray_of_orderIso {A B sa : List ℕ} (hlen : A.length = B.length)
    (hiso : ∀ i j (hi : i < A.length) (hj : j < A.length),
      (A[i] < A[j] ↔ B[i] < B[j]) ∧ (A[i] = A[j] ↔ B[i] = B[j])) :
    IsSuffixArray A sa ↔ IsSuffixArray B sa := by
  rw [isSuffixArray_iff, isSuffixArray_iff, hlen]
  refine and_congr_right fun _ => ?_
  simp only [List.pairwise_iff_getElem]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => drop_lt_iff_of_orderIso hlen hiso

/-- Any order-isomorphic alphabet transformation preserves `lcpArray`. -/
theorem lcpArray_of_orderIso {A B sa : List ℕ} (hlen : A.length = B.length)
    (hiso : ∀ i j (hi : i < A.length) (hj : j < A.length),
      (A[i] < A[j] ↔ B[i] < B[j]) ∧ (A[i] = A[j] ↔ B[i] = B[j])) :
    lcpArray A sa = lcpArray B sa := by
  refine List.ext_getElem (by simp [length_lcpArray]) fun r hr₁ hr₂ => ?_
  rw [length_lcpArray] at hr₁
  cases r with
  | zero =>
    rw [getElem_lcpArray_zero, getElem_lcpArray_zero]
  | succ r =>
    rw [getElem_lcpArray_of_pos A sa _ (Nat.succ_pos r),
      getElem_lcpArray_of_pos B sa _ (Nat.succ_pos r)]
    exact lcpLen_eq_of_orderIso hlen (fun i j hi hj => (hiso i j hi hj).2) _ _

/-! ## Part 1: `O(c · n)` Polynomial-Alphabet Rank Reduction (`radixReduceProg`) -/

/-- Seven-word descriptor for `O(c · n)` dense 1-based alphabet reduction of `inBase[0..n)`
into `rankBase[0..n)` using disjoint scratch buffers `idxA[0..n)`, `idxB[0..n)`, `keyBuf[0..n)`,
and `cntBuf[0..n+1)`. -/
structure RadixReduceArgs where
  /-- Input text base address (length `n`). -/
  inBase : ℕ
  /-- Output 1-based dense rank array base address (length `n`). -/
  rankBase : ℕ
  /-- Scratch index permutation array A (length `n`). -/
  idxA : ℕ
  /-- Scratch index permutation array B (length `n`). -/
  idxB : ℕ
  /-- Scratch base-`(n + 1)` digit buffer (length `n`). -/
  keyBuf : ℕ
  /-- Scratch counting-sort histogram buffer (length `n + 1`). -/
  cntBuf : ℕ
  /-- Length `n` of the text. -/
  n : ℕ

/-- Faithful seven-word encoding of `RadixReduceArgs`. -/
word_enc_structure encRadixReduceArgs : RadixReduceArgs where
  inBase : wordWords, rankBase : wordWords, idxA : wordWords, idxB : wordWords,
  keyBuf : wordWords, cntBuf : wordWords, n : wordWords

/-- Registered `WordEncoding` for `RadixReduceArgs`. -/
instance : WordEncoding RadixReduceArgs := ⟨7, encRadixReduceArgs⟩

end

/-! ### Subroutines of `radixReduceProg` -/

private structure MaxScanState where
  idx : ℕ
  curMax : ℕ

private word_enc_structure encMaxScanState : MaxScanState where
  idx : wordWords, curMax : wordWords

private instance : WordEncoding MaxScanState := ⟨2, encMaxScanState⟩

private def scanMaxStep (x : ZeroFillArgs × MaxScanState) : Memory.Prog MaxScanState := do
  let v ← Memory.read (x.1.base + x.2.idx)
  if x.2.curMax < v then
    pure ⟨x.2.idx + 1, v⟩
  else
    pure ⟨x.2.idx + 1, x.2.curMax⟩

private abbrev ScanMaxStepSafe (w : ℕ) (x : ZeroFillArgs × MaxScanState)
    (_ : Memory.State) : Prop :=
  Fits w (x.1.base + x.2.idx) ∧ Fits w (x.2.idx + 1)

private theorem scanMaxStep_realizes :
    Realizes .exact scanMaxStep (appendWords encZeroFillArgs encMaxScanState) encMaxScanState
      ScanMaxStepSafe (fun _ _ => 0) := by
  unfold scanMaxStep
  realize
  all_goals
    rcases h with ⟨_, _⟩
    assumption

private def scanMaxProg (d : ZeroFillArgs) : Memory.Prog ℕ := do
  let st ← iterate scanMaxStep d d.len ⟨0, 0⟩
  pure st.curMax

private def ScanMaxSafe (w : ℕ) (d : ZeroFillArgs) (s : Memory.State) : Prop :=
  iterationSafe scanMaxStep ScanMaxStepSafe w d d.len ⟨0, 0⟩ s

private theorem scanMaxProg_realizes :
    Realizes .exact scanMaxProg encZeroFillArgs wordWords ScanMaxSafe (fun _ _ => 0) := by
  unfold scanMaxProg
  realize [scanMaxStep_realizes]
  exact h

private theorem scanMaxProg_spec {w base len : ℕ} {s₀ : Memory.State}
    (hfr : base + len ≤ s₀.frontier) (hfit : Fits w (base + len)) :
    let d : ZeroFillArgs := ⟨base, len⟩
    let M := (Memory.spec 0).clientResult s₀ (scanMaxProg d)
    ScanMaxSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (scanMaxProg d)) ∧
      memoryCost (scanMaxProg d) s₀ ≤ len ∧
      (Memory.spec 0).clientState s₀ (scanMaxProg d) = s₀ ∧
      (∀ i < len, s₀.mem (base + i) ≤ M) ∧
      (len = 0 → M = 0) ∧
      (0 < len → ∃ i < len, s₀.mem (base + i) = M) := by
  let d : ZeroFillArgs := ⟨base, len⟩
  obtain ⟨hsafe, hv, hmc, _, _, hs_eq, _, hge, hz, hex⟩ :=
    iterate_spec scanMaxStep ScanMaxStepSafe w d 1 len
      (fun k st s => s = s₀ ∧ st.idx = k ∧ (∀ i < k, s₀.mem (base + i) ≤ st.curMax) ∧
        (k = 0 → st.curMax = 0) ∧ (0 < k → ∃ i < k, s₀.mem (base + i) = st.curMax))
      (fun _ => False)
      (fun k hk st s ⟨hs, hidx, hge, hz, hex⟩ => by
        subst s; subst hidx
        have hst : (Memory.spec 0).clientState s₀ (scanMaxStep (d, st)) = s₀ := by
          unfold scanMaxStep; dsimp only [d]; rw [clientState_bind_read]
          split_ifs <;> rfl
        have hres : (Memory.spec 0).clientResult s₀ (scanMaxStep (d, st)) =
            ⟨st.idx + 1, max st.curMax (s₀.mem (base + st.idx))⟩ := by
          unfold scanMaxStep; dsimp only [d]; rw [clientResult_bind_read]
          split_ifs with hlt
          · rw [clientResult_pure, max_eq_right hlt.le]
          · rw [clientResult_pure, max_eq_left (Nat.le_of_not_lt hlt)]
        refine ⟨⟨hfit.of_le (by dsimp only [d]; omega), hfit.of_le (by dsimp only [d]; omega)⟩,
          validHistory_read_bind (by dsimp only [d]; omega)
            (validHistory_ite (fun _ => validHistory_pure w _ _)
              (fun _ => validHistory_pure w _ _)),
          memoryCost_read_bind_le fun _ _ => memoryCost_ite_le le_rfl le_rfl,
          by rw [hst], fun _ _ => by rw [hst],
          ⟨hst, by rw [hres], fun i hi => by
              rw [hres]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact (hge i hlt).trans (le_max_left _ _)
              · exact le_max_right _ _,
            fun h0 => absurd h0 (Nat.succ_ne_zero _),
            fun _ => by
              rw [hres]; dsimp only
              by_cases hlt : st.curMax < s₀.mem (base + st.idx)
              · exact ⟨st.idx, Nat.lt_succ_self _, (max_eq_right hlt.le).symm⟩
              · rcases Nat.eq_zero_or_pos st.idx with h0 | hp
                · have hcm0 := hz h0
                  have hv0 : s₀.mem (base + st.idx) = 0 := by omega
                  exact ⟨st.idx, Nat.lt_succ_self _, by rw [hcm0, hv0]; simp⟩
                · obtain ⟨i, hi, heq⟩ := hex hp
                  exact ⟨i, hi.trans (Nat.lt_succ_self _),
                    heq.trans (max_eq_left (Nat.le_of_not_lt hlt)).symm⟩⟩⟩)
      ⟨0, 0⟩ s₀ ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl,
        fun h => absurd h (Nat.lt_irrefl 0)⟩
  unfold scanMaxProg
  refine ⟨hsafe, validHistory_bind_step hv (validHistory_pure w _ _), ?_,
    by rw [clientState_bind, clientState_pure, hs_eq], ?_, ?_, ?_⟩
  · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    exact hmc.trans (by omega)
  · simpa only [clientResult_bind, clientResult_pure] using hge
  · simpa only [clientResult_bind, clientResult_pure] using hz
  · simpa only [clientResult_bind, clientResult_pure] using hex

private structure DigitKeyArgs where
  inBase : ℕ
  idxBase : ℕ
  keyBase : ℕ
  n : ℕ
  div : ℕ
  base : ℕ

private word_enc_structure encDigitKeyArgs : DigitKeyArgs where
  inBase : wordWords, idxBase : wordWords, keyBase : wordWords,
  n : wordWords, div : wordWords, base : wordWords

private instance : WordEncoding DigitKeyArgs := ⟨6, encDigitKeyArgs⟩

private def fillDigitStep (x : DigitKeyArgs × ℕ) : Memory.Prog ℕ := do
  let idx ← Memory.read (x.1.idxBase + x.2)
  let v ← Memory.read (x.1.inBase + idx)
  Memory.write (x.1.keyBase + x.2) ((v / x.1.div) % x.1.base)
  pure (x.2 + 1)

private abbrev FillDigitStepSafe (w : ℕ) (x : DigitKeyArgs × ℕ) (s : Memory.State) : Prop :=
  let idx := s.mem (x.1.idxBase + x.2)
  0 < x.1.div ∧ 0 < x.1.base ∧ Fits w (x.1.idxBase + x.2) ∧
    Fits w (x.1.inBase + idx) ∧ Fits w (x.1.keyBase + x.2) ∧ Fits w (x.2 + 1)

private theorem fillDigitStep_realizes :
    Realizes .exact fillDigitStep (appendWords encDigitKeyArgs wordWords) wordWords
      FillDigitStepSafe (fun _ _ => 0) := by
  unfold fillDigitStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _, _⟩
    first | assumption | omega

private def fillDigitProg (d : DigitKeyArgs) : Memory.Prog ℕ :=
  iterate fillDigitStep d d.n 0

private def FillDigitSafe (w : ℕ) (d : DigitKeyArgs) (s : Memory.State) : Prop :=
  iterationSafe fillDigitStep FillDigitStepSafe w d d.n 0 s

private theorem fillDigitProg_realizes :
    Realizes .exact fillDigitProg encDigitKeyArgs wordWords FillDigitSafe (fun _ _ => 0) := by
  unfold fillDigitProg
  realize [fillDigitStep_realizes]
  exact h

private theorem fillDigitProg_spec {w : ℕ} (d : DigitKeyArgs) {s₀ : Memory.State}
    (hdiv : 0 < d.div) (hbase : 0 < d.base)
    (hdisj_ik : d.inBase + d.n ≤ d.keyBase ∨ d.keyBase + d.n ≤ d.inBase)
    (hdisj_xk : d.idxBase + d.n ≤ d.keyBase ∨ d.keyBase + d.n ≤ d.idxBase)
    (hfr_in : d.inBase + d.n ≤ s₀.frontier)
    (hfr_idx : d.idxBase + d.n ≤ s₀.frontier)
    (hfr_key : d.keyBase + d.n ≤ s₀.frontier)
    (hfit_in : Fits w (d.inBase + d.n))
    (hfit_idx : Fits w (d.idxBase + d.n))
    (hfit_key : Fits w (d.keyBase + d.n))
    (hfit_base : Fits w d.base)
    (hidx_lt : ∀ i < d.n, s₀.mem (d.idxBase + i) < d.n) :
    let s' := (Memory.spec 0).clientState s₀ (fillDigitProg d)
    FillDigitSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fillDigitProg d)) ∧
      memoryCost (fillDigitProg d) s₀ ≤ 3 * d.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.keyBase ≤ a ∧ a < d.keyBase + d.n) → s'.mem a = s₀.mem a) ∧
      (∀ i < d.n, s'.mem (d.keyBase + i) =
        (s₀.mem (d.inBase + s₀.mem (d.idxBase + i)) / d.div) % d.base) := by
  obtain ⟨hsafe, hv, hmc, hfr', hmod, _, _, _, _, hres⟩ :=
    iterate_spec fillDigitStep FillDigitStepSafe w d 3 d.n
      (fun k idx s => idx = k ∧ s.frontier = s₀.frontier ∧
        (∀ i < d.n, s.mem (d.inBase + i) = s₀.mem (d.inBase + i)) ∧
        (∀ i < d.n, s.mem (d.idxBase + i) = s₀.mem (d.idxBase + i)) ∧
        (∀ j < k, s.mem (d.keyBase + j) =
          (s₀.mem (d.inBase + s₀.mem (d.idxBase + j)) / d.div) % d.base))
      (fun a => d.keyBase ≤ a ∧ a < d.keyBase + d.n)
      (fun k hk idx s ⟨hidx, hsfr, hin_s, hix_s, hprev⟩ => by
        subst idx
        have hix_k : s.mem (d.idxBase + k) = s₀.mem (d.idxBase + k) := hix_s k hk
        have hix_lt : s₀.mem (d.idxBase + k) < d.n := hidx_lt k hk
        have hin_k : s.mem (d.inBase + s₀.mem (d.idxBase + k)) =
            s₀.mem (d.inBase + s₀.mem (d.idxBase + k)) := hin_s _ hix_lt
        have hmod_lt : (s₀.mem (d.inBase + s₀.mem (d.idxBase + k)) / d.div) % d.base < d.base :=
          Nat.mod_lt _ hbase
        have hst : (Memory.spec 0).clientState s (fillDigitStep (d, k)) =
            ⟨Function.update s.mem (d.keyBase + k)
              ((s₀.mem (d.inBase + s₀.mem (d.idxBase + k)) / d.div) % d.base), s.frontier⟩ := by
          unfold fillDigitStep; dsimp only
          rw [clientState_bind_read, hix_k, clientState_bind_read, hin_k,
            clientState_bind_write, clientState_pure]
        have hres_k : (Memory.spec 0).clientResult s (fillDigitStep (d, k)) = k + 1 := by
          unfold fillDigitStep; dsimp only
          rw [clientResult_bind_read, hix_k, clientResult_bind_read, hin_k,
            clientResult_bind_write, clientResult_pure]
        refine ⟨⟨hdiv, hbase, hfit_idx.of_le (by dsimp only; omega),
            hfit_in.of_le (by dsimp only; rw [hix_k]; omega),
            hfit_key.of_le (by dsimp only; omega), hfit_in.of_le (by omega)⟩,
          validHistory_read_bind (by dsimp only; omega)
            (validHistory_read_bind (by dsimp only; rw [hix_k]; omega)
              (validHistory_write_bind (by dsimp only; omega)
                (hfit_base.of_le (by dsimp only; rw [hix_k, hin_k]; omega))
                (validHistory_pure w _ _))),
          memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun x hx => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
          ⟨hres_k, by rw [hst]; exact hsfr,
            fun i hi => by
              rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hin_s i hi,
            fun i hi => by
              rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hix_s i hi,
            fun j hj => by
              rw [hst]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · rw [Function.update_of_ne (by omega)]; exact hprev j hlt
              · rw [Function.update_self]⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsafe, hv, hmc, hfr', hmod, hres⟩

private structure RadixLoopState where
  rem : ℕ
  div : ℕ

private word_enc_structure encRadixLoopState : RadixLoopState where
  rem : wordWords, div : wordWords

private instance : WordEncoding RadixLoopState := ⟨2, encRadixLoopState⟩

private def radixPassStep (x : RadixReduceArgs × RadixLoopState) : Memory.Prog RadixLoopState := do
  let d := x.1
  let st := x.2
  let base := d.n + 1
  let _ ← fillDigitProg ⟨d.inBase, d.idxA, d.keyBuf, d.n, st.div, base⟩
  let _ ← countingSortKeysProg ⟨d.idxA, d.keyBuf, d.idxB, d.cntBuf, d.n, base⟩
  let _ ← copyProg ⟨d.idxB, d.idxA, d.n⟩
  let nextRem := st.rem / base
  if nextRem = 0 then
    pure ⟨0, st.div⟩
  else
    pure ⟨nextRem, st.div * base⟩

private abbrev RadixPassStepSafe (w : ℕ) (x : RadixReduceArgs × RadixLoopState)
    (s₀ : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let base := d.n + 1
  let s₁ := (Memory.spec 0).clientState s₀
    (fillDigitProg ⟨d.inBase, d.idxA, d.keyBuf, d.n, st.div, base⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (countingSortKeysProg ⟨d.idxA, d.keyBuf, d.idxB, d.cntBuf, d.n, base⟩)
  Fits w base ∧
    FillDigitSafe w ⟨d.inBase, d.idxA, d.keyBuf, d.n, st.div, base⟩ s₀ ∧
    CountSortSafe w ⟨d.idxA, d.keyBuf, d.idxB, d.cntBuf, d.n, base⟩ s₁ ∧
    CopySafe w ⟨d.idxB, d.idxA, d.n⟩ s₂ ∧
    (st.rem / base ≠ 0 → Fits w (st.div * base))

private theorem radixPassStep_realizes :
    Realizes .exact radixPassStep (appendWords encRadixReduceArgs encRadixLoopState)
      encRadixLoopState RadixPassStepSafe (fun _ _ => 0) := by
  unfold radixPassStep
  realize [fillDigitProg_realizes, countingSortKeysProg_realizes, copyProg_realizes]
  all_goals
    rcases h with ⟨_, _, _, _, hmul⟩
    first
    | assumption
    | omega
    | exact hmul (by assumption)

private theorem one_le_memoryCost_radixPassStep (x : RadixReduceArgs × RadixLoopState)
    (s : Memory.State) : 1 ≤ memoryCost (radixPassStep x) s := by
  unfold radixPassStep
  rw [memoryCost_bind', memoryCost_bind']
  have hcs := one_le_memoryCost_countingSortKeysProg_of_pos
    (d := ⟨x.1.idxA, x.1.keyBuf, x.1.idxB, x.1.cntBuf, x.1.n, x.1.n + 1⟩) (Nat.succ_pos x.1.n)
    ((Memory.spec 0).clientState s
      (fillDigitProg ⟨x.1.inBase, x.1.idxA, x.1.keyBuf, x.1.n, x.2.div, x.1.n + 1⟩))
  omega

private def radixLoopProg (x : RadixReduceArgs × ℕ) : Memory.Prog RadixLoopState :=
  boundedWhile (fun _ (st : RadixLoopState) => 0 < st.rem) radixPassStep x.1 (x.2 + 1) ⟨x.2, 1⟩

private def RadixLoopSafe (w : ℕ) (x : RadixReduceArgs × ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧
    ((Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (radixLoopProg x)) →
      whileSafe (fun _ (st : RadixLoopState) => 0 < st.rem) radixPassStep
        RadixPassStepSafe w x.1 (x.2 + 1) ⟨x.2, 1⟩ s)

private theorem radixLoopProg_realizes :
    Realizes .exact radixLoopProg (appendWords encRadixReduceArgs wordWords) encRadixLoopState
      RadixLoopSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact radixLoopProg (appendWords encRadixReduceArgs wordWords)
      encRadixLoopState RadixLoopSafe
      (fun x s => whileWork (fun _ (st : RadixLoopState) => 0 < st.rem) radixPassStep
        (fun _ _ => 0) x.1 (x.2 + 1) ⟨x.2, 1⟩ s) := by
    unfold radixLoopProg
    realize [radixPassStep_realizes]
    all_goals
      rcases h with ⟨_, hws⟩
      first
      | assumption
      | intro hv
        refine whileSafe_imp (safe := RadixPassStepSafe) _ _
          (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ hs => ?_) (hws hv)
        exact hs
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := whileWork_zero_le (fun _ (st : RadixLoopState) => 0 < st.rem) radixPassStep
    one_le_memoryCost_radixPassStep x.1 (x.2 + 1) ⟨x.2, 1⟩ s
  unfold radixLoopProg
  omega

private structure AssignRankArgs where
  inBase : ℕ
  idxA : ℕ
  rankBase : ℕ
  n : ℕ

private word_enc_structure encAssignRankArgs : AssignRankArgs where
  inBase : wordWords, idxA : wordWords, rankBase : wordWords, n : wordWords

private instance : WordEncoding AssignRankArgs := ⟨4, encAssignRankArgs⟩

private structure AssignRankState where
  pos : ℕ
  prevVal : ℕ
  curRank : ℕ

private word_enc_structure encAssignRankState : AssignRankState where
  pos : wordWords, prevVal : wordWords, curRank : wordWords

private instance : WordEncoding AssignRankState := ⟨3, encAssignRankState⟩

private structure AssignRankLoopArgs where
  inBase : ℕ
  idxA : ℕ
  rankBase : ℕ
  n : ℕ
  v0 : ℕ

private word_enc_structure encAssignRankLoopArgs : AssignRankLoopArgs where
  inBase : wordWords, idxA : wordWords, rankBase : wordWords, n : wordWords, v0 : wordWords

private instance : WordEncoding AssignRankLoopArgs := ⟨5, encAssignRankLoopArgs⟩

private def assignRankStep (x : AssignRankLoopArgs × AssignRankState) :
    Memory.Prog AssignRankState := do
  let idx ← Memory.read (x.1.idxA + x.2.pos)
  let val ← Memory.read (x.1.inBase + idx)
  if val = x.2.prevVal then
    Memory.write (x.1.rankBase + idx) x.2.curRank
    pure ⟨x.2.pos + 1, val, x.2.curRank⟩
  else
    Memory.write (x.1.rankBase + idx) (x.2.curRank + 1)
    pure ⟨x.2.pos + 1, val, x.2.curRank + 1⟩

private abbrev AssignRankStepSafe (w : ℕ) (x : AssignRankLoopArgs × AssignRankState)
    (s : Memory.State) : Prop :=
  let idx := s.mem (x.1.idxA + x.2.pos)
  Fits w (x.1.idxA + x.2.pos) ∧ Fits w (x.1.inBase + idx) ∧
    Fits w (x.1.rankBase + idx) ∧ Fits w (x.2.pos + 1) ∧ Fits w (x.2.curRank + 1)

private theorem assignRankStep_realizes :
    Realizes .exact assignRankStep (appendWords encAssignRankLoopArgs encAssignRankState)
      encAssignRankState AssignRankStepSafe (fun _ _ => 0) := by
  unfold assignRankStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _⟩
    assumption

private def assignRanksLoopProg (d : AssignRankLoopArgs) : Memory.Prog AssignRankState :=
  iterate assignRankStep d (d.n - 1) ⟨1, d.v0, 1⟩

private def AssignRanksLoopSafe (w : ℕ) (d : AssignRankLoopArgs) (s : Memory.State) : Prop :=
  1 ≤ d.n ∧ Fits w 1 ∧ iterationSafe assignRankStep AssignRankStepSafe w d (d.n - 1) ⟨1, d.v0, 1⟩ s

private theorem assignRanksLoopProg_realizes :
    Realizes .exact assignRanksLoopProg encAssignRankLoopArgs
      encAssignRankState AssignRanksLoopSafe (fun _ _ => 0) := by
  unfold assignRanksLoopProg
  realize [assignRankStep_realizes]
  all_goals
    rcases h with ⟨_, _, _⟩
    assumption

private def assignRanksProg (d : AssignRankArgs) : Memory.Prog ℕ := do
  if d.n = 0 then
    pure 0
  else
    let i0 ← Memory.read d.idxA
    let v0 ← Memory.read (d.inBase + i0)
    Memory.write (d.rankBase + i0) 1
    let st ← assignRanksLoopProg ⟨d.inBase, d.idxA, d.rankBase, d.n, v0⟩
    pure st.curRank

private def AssignRanksSafe (w : ℕ) (d : AssignRankArgs) (s₀ : Memory.State) : Prop :=
  d.n ≠ 0 →
    let i0 := s₀.mem d.idxA
    let v0 := s₀.mem (d.inBase + i0)
    let s₁ : Memory.State := ⟨Function.update s₀.mem (d.rankBase + i0) 1, s₀.frontier⟩
    Fits w 1 ∧ Fits w (d.inBase + i0) ∧ Fits w (d.rankBase + i0) ∧
      AssignRanksLoopSafe w ⟨d.inBase, d.idxA, d.rankBase, d.n, v0⟩ s₁

private theorem assignRanksProg_realizes :
    Realizes .exact assignRanksProg encAssignRankArgs wordWords
      AssignRanksSafe (fun _ _ => 0) := by
  unfold assignRanksProg
  realize [assignRanksLoopProg_realizes]
  all_goals
    rcases h (by assumption) with ⟨_, _, _, _⟩
    assumption

private theorem assignRanksProg_spec {w : ℕ} (d : AssignRankArgs) {s₀ : Memory.State}
    (hdisj_ir : d.inBase + d.n ≤ d.rankBase ∨ d.rankBase + d.n ≤ d.inBase)
    (hdisj_xr : d.idxA + d.n ≤ d.rankBase ∨ d.rankBase + d.n ≤ d.idxA)
    (hfr_in : d.inBase + d.n ≤ s₀.frontier)
    (hfr_idx : d.idxA + d.n ≤ s₀.frontier)
    (hfr_rank : d.rankBase + d.n ≤ s₀.frontier)
    (hfit1 : Fits w 1)
    (hfit_in : Fits w (d.inBase + d.n))
    (hfit_idx : Fits w (d.idxA + d.n))
    (hfit_rank : Fits w (d.rankBase + d.n))
    (hperm : (List.ofFn fun i : Fin d.n => s₀.mem (d.idxA + i.val)).Perm (List.range d.n))
    (hsorted : (List.ofFn fun i : Fin d.n => s₀.mem (d.idxA + i.val)).Pairwise
      (fun a b => s₀.mem (d.inBase + a) ≤ s₀.mem (d.inBase + b))) :
    let s' := (Memory.spec 0).clientState s₀ (assignRanksProg d)
    AssignRanksSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (assignRanksProg d)) ∧
      memoryCost (assignRanksProg d) s₀ ≤ 3 * d.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.rankBase ≤ a ∧ a < d.rankBase + d.n) → s'.mem a = s₀.mem a) ∧
      (∀ i < d.n, 1 ≤ s'.mem (d.rankBase + i) ∧ s'.mem (d.rankBase + i) ≤ d.n) ∧
      (∀ i < d.n, ∀ j < d.n,
        (s₀.mem (d.inBase + i) < s₀.mem (d.inBase + j) ↔
          s'.mem (d.rankBase + i) < s'.mem (d.rankBase + j)) ∧
        (s₀.mem (d.inBase + i) = s₀.mem (d.inBase + j) ↔
          s'.mem (d.rankBase + i) = s'.mem (d.rankBase + j))) := by
  have hidx_lt : ∀ p < d.n, s₀.mem (d.idxA + p) < d.n := by
    intro p hp
    have hmem : s₀.mem (d.idxA + p) ∈ List.range d.n := by
      rw [← hperm.mem_iff]
      exact List.mem_ofFn.mpr ⟨⟨p, hp⟩, rfl⟩
    exact List.mem_range.mp hmem
  have hnodup : (List.ofFn fun i : Fin d.n => s₀.mem (d.idxA + i.val)).Nodup :=
    hperm.nodup_iff.mpr List.nodup_range
  have hidx_inj : ∀ p < d.n, ∀ q < d.n, s₀.mem (d.idxA + p) = s₀.mem (d.idxA + q) → p = q := by
    intro p hp q hq heq
    have := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨p, by simp [hp]⟩) (a₂ := ⟨q, by simp [hq]⟩) (by simpa [List.getElem_ofFn] using heq)
    exact congrArg Fin.val this
  have hpw := List.pairwise_iff_getElem.mp hsorted
  have hmono : ∀ p < d.n, ∀ q < d.n, p < q →
      s₀.mem (d.inBase + s₀.mem (d.idxA + p)) ≤ s₀.mem (d.inBase + s₀.mem (d.idxA + q)) := by
    intro p hp q hq hpq
    have h := hpw p q (by simp [hp]) (by simp [hq]) hpq
    simpa only [List.getElem_ofFn] using h
  rcases Nat.eq_zero_or_pos d.n with hn0 | hn_pos
  · refine ⟨fun h => absurd hn0 h, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold assignRanksProg; simp only [hn0, ↓reduceIte]; exact validHistory_pure w _ _
    · unfold assignRanksProg; simp only [hn0, ↓reduceIte, memoryCost_pure, Nat.zero_le]
    · unfold assignRanksProg; simp only [hn0, ↓reduceIte]; rfl
    · intro a _; unfold assignRanksProg; simp only [hn0, ↓reduceIte]; rfl
    · intro i hi; omega
    · intro i hi; omega
  · have hne : d.n ≠ 0 := by omega
    let i0 := s₀.mem d.idxA
    have hi0_lt : i0 < d.n := by simpa [i0] using hidx_lt 0 hn_pos
    let v0 := s₀.mem (d.inBase + i0)
    let dl : AssignRankLoopArgs := ⟨d.inBase, d.idxA, d.rankBase, d.n, v0⟩
    set s₁ : Memory.State := ⟨Function.update s₀.mem (d.rankBase + i0) 1, s₀.frontier⟩ with hs₁_def
    have hstep_init : (Memory.spec 0).clientState s₀ (assignRanksProg d) =
        (Memory.spec 0).clientState s₁ (iterate assignRankStep dl (d.n - 1) ⟨1, v0, 1⟩) := by
      unfold assignRanksProg assignRanksLoopProg
      simp only [hne, ↓reduceIte]
      rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
        clientState_bind, clientState_pure]
    obtain ⟨hsafe_l, hv_l, hmc_l, hfr_l, hmod_l, _, _, _, hr_le, _, _, _, hpos_inv, _, hord_inv⟩ :=
      iterate_spec assignRankStep AssignRankStepSafe w dl 3 (d.n - 1)
        (fun m st s => st.pos = m + 1 ∧ st.prevVal = s₀.mem (d.inBase + s₀.mem (d.idxA + m)) ∧
          1 ≤ st.curRank ∧ st.curRank ≤ m + 1 ∧ s.frontier = s₀.frontier ∧
          (∀ i < d.n, s.mem (d.inBase + i) = s₀.mem (d.inBase + i)) ∧
          (∀ i < d.n, s.mem (d.idxA + i) = s₀.mem (d.idxA + i)) ∧
          (∀ p ≤ m, 1 ≤ s.mem (d.rankBase + s₀.mem (d.idxA + p)) ∧
            s.mem (d.rankBase + s₀.mem (d.idxA + p)) ≤ st.curRank) ∧
          (∀ p ≤ m, s.mem (d.rankBase + s₀.mem (d.idxA + p)) = st.curRank ↔
            s₀.mem (d.inBase + s₀.mem (d.idxA + p)) = st.prevVal) ∧
          (∀ p ≤ m, ∀ q ≤ m, p < q →
            (s₀.mem (d.inBase + s₀.mem (d.idxA + p)) < s₀.mem (d.inBase + s₀.mem (d.idxA + q)) ↔
              s.mem (d.rankBase + s₀.mem (d.idxA + p)) <
                s.mem (d.rankBase + s₀.mem (d.idxA + q))) ∧
            (s₀.mem (d.inBase + s₀.mem (d.idxA + p)) = s₀.mem (d.inBase + s₀.mem (d.idxA + q)) ↔
              s.mem (d.rankBase + s₀.mem (d.idxA + p)) =
                s.mem (d.rankBase + s₀.mem (d.idxA + q)))))
        (fun a => d.rankBase ≤ a ∧ a < d.rankBase + d.n)
        (fun m hm st s ⟨hpos, hprev, hr1, hrle, hsfr, hin_s, hix_s, hrb, htop, hord⟩ => by
          have hm1 : m + 1 < d.n := by omega
          have hix_m : s.mem (d.idxA + (m + 1)) = s₀.mem (d.idxA + (m + 1)) := hix_s (m + 1) hm1
          have hix_lt : s₀.mem (d.idxA + (m + 1)) < d.n := hidx_lt (m + 1) hm1
          have hin_m : s.mem (d.inBase + s₀.mem (d.idxA + (m + 1))) =
              s₀.mem (d.inBase + s₀.mem (d.idxA + (m + 1))) := hin_s _ hix_lt
          let idxM := s₀.mem (d.idxA + (m + 1))
          let valM := s₀.mem (d.inBase + idxM)
          let rNew := if valM = st.prevVal then st.curRank else st.curRank + 1
          have hst : (Memory.spec 0).clientState s (assignRankStep (dl, st)) =
              ⟨Function.update s.mem (d.rankBase + idxM) rNew, s.frontier⟩ := by
            unfold assignRankStep; dsimp only [dl, idxM, valM, rNew]
            rw [hpos, clientState_bind_read, hix_m, clientState_bind_read, hin_m]
            split_ifs <;> rw [clientState_bind_write, clientState_pure]
          have hres : (Memory.spec 0).clientResult s (assignRankStep (dl, st)) =
              ⟨m + 2, valM, rNew⟩ := by
            unfold assignRankStep; dsimp only [dl, idxM, valM, rNew]
            rw [hpos, clientResult_bind_read, hix_m, clientResult_bind_read, hin_m]
            split_ifs <;> rw [clientResult_bind_write, clientResult_pure]
          have hrNew_le : rNew ≤ m + 2 := by dsimp only [rNew]; split_ifs <;> omega
          have hne_prev : ∀ p ≤ m, s₀.mem (d.idxA + p) ≠ idxM := fun p hp heq =>
            absurd (hidx_inj p (by omega) (m + 1) hm1 heq) (by omega)
          refine ⟨⟨hfit_idx.of_le (by dsimp only [dl]; omega),
              hfit_in.of_le (by dsimp only [dl]; rw [hpos, hix_m]; omega),
              hfit_rank.of_le (by dsimp only [dl]; rw [hpos, hix_m]; omega),
              hfit_in.of_le (by dsimp only [dl]; omega),
              hfit_in.of_le (by dsimp only [dl]; omega)⟩,
            validHistory_read_bind (by dsimp only [dl]; omega)
              (validHistory_read_bind (by dsimp only [dl]; rw [hpos, hix_m]; omega)
                (validHistory_ite
                  (fun _ => validHistory_write_bind (by dsimp only [dl]; rw [hpos, hix_m]; omega)
                    (hfit_in.of_le (by dsimp only [dl]; omega)) (validHistory_pure w _ _))
                  (fun _ => validHistory_write_bind (by dsimp only [dl]; rw [hpos, hix_m]; omega)
                    (hfit_in.of_le (by dsimp only [dl]; omega)) (validHistory_pure w _ _)))),
            memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
              memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => le_rfl)
                (memoryCost_write_bind_le fun _ _ => le_rfl),
            by rw [hst],
            fun x hx => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
            ⟨by rw [hres], by rw [hres], by rw [hres]; dsimp only [rNew]; split_ifs <;> omega,
              by rw [hres]; exact hrNew_le, by rw [hst]; exact hsfr,
              fun i hi => by
                rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hin_s i hi,
              fun i hi => by
                rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hix_s i hi,
              fun p hp => by
                rw [hst, hres]; dsimp only
                rcases eq_or_lt_of_le hp with rfl | hlt
                · rw [Function.update_self]; dsimp only [rNew]; split_ifs <;> omega
                · have hp' : p ≤ m := by omega
                  rw [Function.update_of_ne (by have := hne_prev p hp'; omega)]
                  have := hrb p hp'; dsimp only [rNew]; split_ifs <;> omega,
              fun p hp => by
                rw [hst, hres]; dsimp only
                rcases eq_or_lt_of_le hp with rfl | hlt
                · rw [Function.update_self]; simp [valM, idxM]
                · have hp' : p ≤ m := by omega
                  rw [Function.update_of_ne (by have := hne_prev p hp'; omega)]
                  have hp_le_m : s₀.mem (d.inBase + s₀.mem (d.idxA + p)) ≤ st.prevVal := by
                    rw [hprev]; rcases eq_or_lt_of_le hp' with rfl | hlt'
                    · exact le_rfl
                    · exact hmono p (by omega) m (by omega) hlt'
                  have hm_le_M : st.prevVal ≤ valM := by
                    rw [hprev]; exact hmono m (by omega) (m + 1) hm1 (Nat.lt_succ_self m)
                  by_cases heqv : valM = st.prevVal
                  · simp only [rNew, heqv, ↓reduceIte]; exact htop p hp'
                  · simp only [rNew, heqv, ↓reduceIte]
                    have := (hrb p hp').2
                    constructor <;> intro h <;> omega,
              fun p hp q hq hpq => by
                rw [hst]; dsimp only
                rcases eq_or_lt_of_le hq with rfl | hq_lt
                · have hp' : p ≤ m := by omega
                  rw [Function.update_of_ne (by have := hne_prev p hp'; omega),
                    Function.update_self]
                  have hp_le_m : s₀.mem (d.inBase + s₀.mem (d.idxA + p)) ≤ st.prevVal := by
                    rw [hprev]; rcases eq_or_lt_of_le hp' with rfl | hlt
                    · exact le_rfl
                    · exact hmono p (by omega) m (by omega) hlt
                  have hm_le_M : st.prevVal ≤ valM := by
                    rw [hprev]; exact hmono m (by omega) (m + 1) hm1 (Nat.lt_succ_self m)
                  have hrb_p := hrb p hp'
                  have htop_p := htop p hp'
                  change (s₀.mem (d.inBase + s₀.mem (d.idxA + p)) < valM ↔
                      s.mem (d.rankBase + s₀.mem (d.idxA + p)) < rNew) ∧
                    (s₀.mem (d.inBase + s₀.mem (d.idxA + p)) = valM ↔
                      s.mem (d.rankBase + s₀.mem (d.idxA + p)) = rNew)
                  by_cases heqv : valM = st.prevVal
                  · simp only [rNew, heqv, ↓reduceIte]
                    constructor
                    · constructor
                      · intro h
                        exact lt_of_le_of_ne hrb_p.2 fun he => absurd (htop_p.mp he) (by omega)
                      · intro h
                        exact lt_of_le_of_ne hp_le_m fun he => absurd (htop_p.mpr he) (by omega)
                    · exact htop_p.symm
                  · simp only [rNew, heqv, ↓reduceIte]
                    constructor
                    · exact ⟨fun _ => by omega, fun _ => by omega⟩
                    · exact ⟨fun h => by omega, fun h => by omega⟩
                · have hp' : p ≤ m := by omega
                  have hq' : q ≤ m := by omega
                  rw [Function.update_of_ne (by have := hne_prev p hp'; omega),
                    Function.update_of_ne (by have := hne_prev q hq'; omega)]
                  exact hord p hp' q hq' hpq⟩⟩)
        ⟨1, v0, 1⟩ s₁ ⟨rfl, by simp [v0, i0], le_rfl, le_rfl, rfl,
          fun i hi => by dsimp only [s₁]; rw [Function.update_of_ne (by omega)],
          fun i hi => by dsimp only [s₁]; rw [Function.update_of_ne (by omega)],
          fun p hp => by
            have hp0 : p = 0 := by omega
            subst hp0; dsimp only [s₁, i0]
            rw [Nat.add_zero, Function.update_self]; exact ⟨le_rfl, le_rfl⟩,
          fun p hp => by
            have hp0 : p = 0 := by omega
            subst hp0; dsimp only [s₁, i0, v0]; rw [Nat.add_zero, Function.update_self]; simp,
          fun p hp q hq hpq => by omega⟩
    have hsurj : ∀ i < d.n, ∃ p < d.n, s₀.mem (d.idxA + p) = i := by
      intro i hi
      have hmem : i ∈ List.ofFn (fun j : Fin d.n => s₀.mem (d.idxA + j.val)) :=
        hperm.mem_iff.mpr (List.mem_range.mpr hi)
      obtain ⟨⟨p, hp⟩, heq⟩ := List.mem_ofFn.mp hmem
      exact ⟨p, hp, heq⟩
    refine ⟨fun _ => ⟨hfit1, hfit_in.of_le (by omega), hfit_rank.of_le (by omega),
        ⟨by dsimp only; omega, hfit1, hsafe_l⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold assignRanksProg assignRanksLoopProg
      simp only [hne, ↓reduceIte]
      refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
        (validHistory_write_bind (by omega) hfit1 ?_))
      rw [← hs₁_def]
      exact validHistory_bind_step hv_l (validHistory_pure w _ _)
    · unfold assignRanksProg assignRanksLoopProg
      simp only [hne, ↓reduceIte]
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_pure, Nat.add_zero]
      dsimp only [dl, i0, v0, s₁] at hmc_l ⊢
      omega
    · rw [hstep_init]; exact hfr_l
    · intro a ha
      rw [hstep_init]
      exact (hmod_l a ha).trans (by dsimp only [s₁]; exact Function.update_of_ne (by omega) _ _)
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := hsurj i hi
      rw [hstep_init]
      have h1 := hpos_inv p (by omega)
      omega
    · intro i hi j hj
      obtain ⟨p, hp, rfl⟩ := hsurj i hi
      obtain ⟨q, hq, rfl⟩ := hsurj j hj
      rw [hstep_init]
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · exact hord_inv p (by omega) q (by omega) hpq
      · simp
      · obtain ⟨hlt, heq⟩ := hord_inv q (by omega) p (by omega) hqp
        have hm := hmono q hq p hp hqp
        have hpos_p := hpos_inv p (by omega)
        have hpos_q := hpos_inv q (by omega)
        refine ⟨⟨fun h => by omega, fun h => ?_⟩,
          ⟨fun h => (heq.mp h.symm).symm, fun h => (heq.mpr h.symm).symm⟩⟩
        rcases eq_or_lt_of_le hm with he | hl
        · exact absurd (heq.mp he) (by omega)
        · exact absurd (hlt.mp hl) (by omega)

public section

/-- `O(c · n)` base-`(n + 1)` LSD radix rank reduction mapping `d.inBase[0..d.n)` to dense
1-based ranks in `d.rankBase[0..d.n)`. -/
def radixReduceProg (d : RadixReduceArgs) : Memory.Prog ℕ := do
  let maxVal ← scanMaxProg ⟨d.inBase, d.n⟩
  let _ ← initRangeProg ⟨d.idxA, d.n⟩
  let _ ← radixLoopProg (d, maxVal)
  assignRanksProg ⟨d.inBase, d.idxA, d.rankBase, d.n⟩

/-- Word-width safety predicate for `radixReduceProg`. -/
def RadixReduceSafe (w : ℕ) (d : RadixReduceArgs) (s₀ : Memory.State) : Prop :=
  let maxVal := (Memory.spec 0).clientResult s₀ (scanMaxProg ⟨d.inBase, d.n⟩)
  let s₁ := (Memory.spec 0).clientState s₀ (scanMaxProg ⟨d.inBase, d.n⟩)
  let s₂ := (Memory.spec 0).clientState s₁ (initRangeProg ⟨d.idxA, d.n⟩)
  let s₃ := (Memory.spec 0).clientState s₂ (radixLoopProg (d, maxVal))
  ScanMaxSafe w ⟨d.inBase, d.n⟩ s₀ ∧
    InitRangeSafe w ⟨d.idxA, d.n⟩ s₁ ∧
    RadixLoopSafe w (d, maxVal) s₂ ∧
    AssignRanksSafe w ⟨d.inBase, d.idxA, d.rankBase, d.n⟩ s₃

/-- `realize` certificate for `radixReduceProg`. -/
theorem radixReduceProg_realizes :
    Realizes .exact radixReduceProg encRadixReduceArgs wordWords
      RadixReduceSafe (fun _ _ => 0) := by
  unfold radixReduceProg
  realize [scanMaxProg_realizes, initRangeProg_realizes, radixLoopProg_realizes,
    assignRanksProg_realizes]
  all_goals
    rcases h with ⟨_, _, _, _⟩
    assumption

/-- Pairwise-disjointness bundle for the six arrays of `radixReduceProg`. -/
structure RadixDisjoint (d : RadixReduceArgs) : Prop where
  /-- `inBase` disjoint from `rankBase`. -/
  ir : d.inBase + d.n ≤ d.rankBase ∨ d.rankBase + d.n ≤ d.inBase
  /-- `inBase` disjoint from `idxA`. -/
  ia : d.inBase + d.n ≤ d.idxA ∨ d.idxA + d.n ≤ d.inBase
  /-- `inBase` disjoint from `idxB`. -/
  ib : d.inBase + d.n ≤ d.idxB ∨ d.idxB + d.n ≤ d.inBase
  /-- `inBase` disjoint from `keyBuf`. -/
  ik : d.inBase + d.n ≤ d.keyBuf ∨ d.keyBuf + d.n ≤ d.inBase
  /-- `inBase` disjoint from `cntBuf`. -/
  ic : d.inBase + d.n ≤ d.cntBuf ∨ d.cntBuf + (d.n + 1) ≤ d.inBase
  /-- `rankBase` disjoint from `idxA`. -/
  ra : d.rankBase + d.n ≤ d.idxA ∨ d.idxA + d.n ≤ d.rankBase
  /-- `rankBase` disjoint from `idxB`. -/
  rb : d.rankBase + d.n ≤ d.idxB ∨ d.idxB + d.n ≤ d.rankBase
  /-- `rankBase` disjoint from `keyBuf`. -/
  rk : d.rankBase + d.n ≤ d.keyBuf ∨ d.keyBuf + d.n ≤ d.rankBase
  /-- `rankBase` disjoint from `cntBuf`. -/
  rc : d.rankBase + d.n ≤ d.cntBuf ∨ d.cntBuf + (d.n + 1) ≤ d.rankBase
  /-- `idxA` disjoint from `idxB`. -/
  ab : d.idxA + d.n ≤ d.idxB ∨ d.idxB + d.n ≤ d.idxA
  /-- `idxA` disjoint from `keyBuf`. -/
  ak : d.idxA + d.n ≤ d.keyBuf ∨ d.keyBuf + d.n ≤ d.idxA
  /-- `idxA` disjoint from `cntBuf`. -/
  ac : d.idxA + d.n ≤ d.cntBuf ∨ d.cntBuf + (d.n + 1) ≤ d.idxA
  /-- `idxB` disjoint from `keyBuf`. -/
  bk : d.idxB + d.n ≤ d.keyBuf ∨ d.keyBuf + d.n ≤ d.idxB
  /-- `idxB` disjoint from `cntBuf`. -/
  bc : d.idxB + d.n ≤ d.cntBuf ∨ d.cntBuf + (d.n + 1) ≤ d.idxB
  /-- `keyBuf` disjoint from `cntBuf`. -/
  kc : d.keyBuf + d.n ≤ d.cntBuf ∨ d.cntBuf + (d.n + 1) ≤ d.keyBuf

/-- Specification of `radixReduceProg`: given any string `inBase[0..d.n)` with entries
`< (d.n + 1)^c`, computes an order-isomorphic 1-based dense rank array in `rankBase[0..d.n)`
within `(16 * d.n + 3) * c + 5 * d.n` memory operations, leaving `inBase` and all addresses
outside `rankBase ∪ idxA ∪ idxB ∪ keyBuf ∪ cntBuf` unchanged. -/
theorem radixReduceProg_spec {w c : ℕ} (d : RadixReduceArgs) {s₀ : Memory.State}
    (hd : RadixDisjoint d)
    (hfr_in : d.inBase + d.n ≤ s₀.frontier)
    (hfr_rank : d.rankBase + d.n ≤ s₀.frontier)
    (hfr_a : d.idxA + d.n ≤ s₀.frontier)
    (hfr_b : d.idxB + d.n ≤ s₀.frontier)
    (hfr_k : d.keyBuf + d.n ≤ s₀.frontier)
    (hfr_c : d.cntBuf + (d.n + 1) ≤ s₀.frontier)
    (hfit_in : Fits w (d.inBase + d.n))
    (hfit_rank : Fits w (d.rankBase + d.n))
    (hfit_a : Fits w (d.idxA + d.n))
    (hfit_b : Fits w (d.idxB + d.n))
    (hfit_k : Fits w (d.keyBuf + d.n))
    (hfit_c : Fits w (d.cntBuf + (d.n + 1)))
    (hfit_vals : ∀ i < d.n, Fits w (s₀.mem (d.inBase + i)))
    (hbound : ∀ i < d.n, s₀.mem (d.inBase + i) < (d.n + 1) ^ c) :
    let s' := (Memory.spec 0).clientState s₀ (radixReduceProg d)
    RadixReduceSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (radixReduceProg d)) ∧
      memoryCost (radixReduceProg d) s₀ ≤ (16 * d.n + 3) * c + 5 * d.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.rankBase ≤ a ∧ a < d.rankBase + d.n) →
        ¬(d.idxA ≤ a ∧ a < d.idxA + d.n) →
        ¬(d.idxB ≤ a ∧ a < d.idxB + d.n) →
        ¬(d.keyBuf ≤ a ∧ a < d.keyBuf + d.n) →
        ¬(d.cntBuf ≤ a ∧ a < d.cntBuf + (d.n + 1)) → s'.mem a = s₀.mem a) ∧
      (∀ i < d.n, 1 ≤ s'.mem (d.rankBase + i) ∧ s'.mem (d.rankBase + i) ≤ d.n) ∧
      (∀ i < d.n, ∀ j < d.n,
        (s₀.mem (d.inBase + i) < s₀.mem (d.inBase + j) ↔
          s'.mem (d.rankBase + i) < s'.mem (d.rankBase + j)) ∧
        (s₀.mem (d.inBase + i) = s₀.mem (d.inBase + j) ↔
          s'.mem (d.rankBase + i) = s'.mem (d.rankBase + j))) := by
  have hfit1 : Fits w 1 := hfit_c.of_le (by omega)
  have hfit_base : Fits w (d.n + 1) := hfit_c.of_le (by omega)
  let B := d.n + 1
  have hB_pos : 0 < B := Nat.succ_pos d.n
  -- Stage 1: scanMaxProg
  obtain ⟨hsafe_m, hv_m, hmc_m, hs₁_eq, hM_ge, hM_zero, hM_ex⟩ :=
    scanMaxProg_spec (w := w) (base := d.inBase) (len := d.n) (s₀ := s₀) hfr_in hfit_in
  set maxVal := (Memory.spec 0).clientResult s₀ (scanMaxProg ⟨d.inBase, d.n⟩) with hM_def
  clear_value maxVal
  have hM_lt : maxVal < B ^ c := by
    rcases Nat.eq_zero_or_pos d.n with hn0 | hnp
    · rw [hM_zero hn0]; exact Nat.pow_pos hB_pos
    · obtain ⟨i, hi, heq⟩ := hM_ex hnp
      exact heq ▸ hbound i hi
  -- Stage 2: initRangeProg
  obtain ⟨hsafe_ir, hv_ir, hmc_ir, hfr_ir, hmod_ir, hinit_a⟩ :=
    initRangeProg_spec (w := w) (base := d.idxA) (len := d.n) (s₀ := s₀) hfr_a hfit_a
  set s₂ := (Memory.spec 0).clientState s₀ (initRangeProg ⟨d.idxA, d.n⟩) with hs₂_def
  clear_value s₂
  -- Stage 3: boundedWhile LSD radix passes (induction on fuel)
  have hloop : ∀ (fuel k : ℕ) (st : RadixLoopState) (s : Memory.State),
      st.div = B ^ k →
      st.rem = maxVal / B ^ k →
      k ≤ c →
      st.rem < fuel →
      s.frontier = s₀.frontier →
      (∀ a, ¬(d.idxA ≤ a ∧ a < d.idxA + d.n) →
        ¬(d.idxB ≤ a ∧ a < d.idxB + d.n) →
        ¬(d.keyBuf ≤ a ∧ a < d.keyBuf + d.n) →
        ¬(d.cntBuf ≤ a ∧ a < d.cntBuf + B) → s.mem a = s₀.mem a) →
      (List.ofFn fun i : Fin d.n => s.mem (d.idxA + i.val)).Perm (List.range d.n) →
      (List.ofFn fun i : Fin d.n => s.mem (d.idxA + i.val)).Pairwise
        (fun a b => s₀.mem (d.inBase + a) % B ^ k ≤ s₀.mem (d.inBase + b) % B ^ k) →
      let bw := boundedWhile (fun _ (r : RadixLoopState) => 0 < r.rem) radixPassStep d fuel st
      let s_end := (Memory.spec 0).clientState s bw
      whileSafe (fun _ (r : RadixLoopState) => 0 < r.rem) radixPassStep
        RadixPassStepSafe w d fuel st s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s bw) ∧
        memoryCost bw s ≤ (16 * d.n + 3) * (c - k) ∧
        s_end.frontier = s₀.frontier ∧
        (∀ a, ¬(d.idxA ≤ a ∧ a < d.idxA + d.n) →
          ¬(d.idxB ≤ a ∧ a < d.idxB + d.n) →
          ¬(d.keyBuf ≤ a ∧ a < d.keyBuf + d.n) →
          ¬(d.cntBuf ≤ a ∧ a < d.cntBuf + B) → s_end.mem a = s₀.mem a) ∧
        (List.ofFn fun i : Fin d.n => s_end.mem (d.idxA + i.val)).Perm (List.range d.n) ∧
        (List.ofFn fun i : Fin d.n => s_end.mem (d.idxA + i.val)).Pairwise
          (fun a b => s₀.mem (d.inBase + a) ≤ s₀.mem (d.inBase + b)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ hlt; omega
    | succ fuel ih =>
      intro k st s hdiv hrem hkc hlt hsfr hframe hperm hpw
      by_cases hpos : 0 < st.rem
      · have hkc_lt : k < c := by
          by_contra hge
          have hkeq : k = c := by omega
          rw [hkeq, Nat.div_eq_of_lt hM_lt] at hrem; omega
        have hdiv_pos : 0 < st.div := hdiv ▸ Nat.pow_pos hB_pos
        have hidx_lt : ∀ i < d.n, s.mem (d.idxA + i) < d.n := fun i hi =>
          List.mem_range.mp (hperm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩))
        have hin_eq : ∀ i < d.n, s.mem (d.inBase + i) = s₀.mem (d.inBase + i) := fun i hi =>
          hframe _ (by have := hd.ia; omega) (by have := hd.ib; omega)
            (by have := hd.ik; omega) (by have := hd.ic; omega)
        -- Step 3a: fillDigitProg
        let d_fd : DigitKeyArgs := ⟨d.inBase, d.idxA, d.keyBuf, d.n, st.div, B⟩
        obtain ⟨hsf_fd, hv_fd, hmc_fd, hfr_fd, hmod_fd, hkey_fd⟩ :=
          fillDigitProg_spec (w := w) d_fd
            hdiv_pos hB_pos hd.ik hd.ak (by dsimp only [d_fd]; omega)
            (by dsimp only [d_fd]; omega) (by dsimp only [d_fd]; omega)
            hfit_in hfit_a hfit_k hfit_base hidx_lt
        dsimp only [d_fd] at hsf_fd hv_fd hmc_fd hfr_fd hmod_fd hkey_fd
        set s_a := (Memory.spec 0).clientState s
          (fillDigitProg ⟨d.inBase, d.idxA, d.keyBuf, d.n, st.div, B⟩) with hsa_def
        -- Step 3b: countingSortKeysProg
        have hvals_a : ∀ i < d.n, Fits w (s_a.mem (d.idxA + i)) := fun i hi => by
          rw [hmod_fd _ (by have := hd.ak; omega)]
          exact hfit_a.of_le (by have := hidx_lt i hi; omega)
        have hkeys_a : ∀ i < d.n, s_a.mem (d.keyBuf + i) < B := fun i hi => by
          rw [hkey_fd i hi]; exact Nat.mod_lt _ hB_pos
        let d_cs : CountSortArgs := ⟨d.idxA, d.keyBuf, d.idxB, d.cntBuf, d.n, B⟩
        obtain ⟨hsf_cs, hv_cs, hmc_cs, hfr_cs, hmod_cs, hout_cs⟩ :=
          countingSortKeysProg_spec (w := w) d_cs
            hd.kc hd.bk.symm hd.ac hd.ab hd.bc
            (by dsimp only [d_cs]; rw [hfr_fd]; omega)
            (by dsimp only [d_cs]; rw [hfr_fd]; omega)
            (by dsimp only [d_cs]; rw [hfr_fd]; omega)
            (by dsimp only [d_cs, B]; rw [hfr_fd]; omega)
            hfit_a hfit_k hfit_b hfit_c hvals_a hkeys_a
        dsimp only [d_cs] at hsf_cs hv_cs hmc_cs hfr_cs hmod_cs hout_cs
        set s_b := (Memory.spec 0).clientState s_a
          (countingSortKeysProg ⟨d.idxA, d.keyBuf, d.idxB, d.cntBuf, d.n, B⟩) with hsb_def
        -- Step 3c: copyProg
        have hvals_b : ∀ i < d.n, Fits w (s_b.mem (d.idxB + i)) := by
          intro p hp
          let keyFn : ℕ → ℕ := fun i => s_a.mem (d.keyBuf + i)
          obtain ⟨i, hi⟩ := (position_bijective keyFn d.n).surjective ⟨p, hp⟩
          have hpeq : position keyFn d.n i.val = p := congrArg Fin.val hi
          rw [← hpeq, hout_cs i.val i.isLt, hmod_fd _ (by have := hd.ak; omega)]
          exact hfit_a.of_le (by have := hidx_lt i.val i.isLt; omega)
        obtain ⟨hsf_cp, hv_cp, hmc_cp, hfr_cp, hmod_cp, hout_cp⟩ :=
          copyProg_spec (w := w) (src := d.idxB) (dst := d.idxA) (len := d.n) (s₀ := s_b)
            hd.ab.symm (by rw [hfr_cs, hfr_fd]; omega) (by rw [hfr_cs, hfr_fd]; omega)
            hfit_b hfit_a hvals_b
        set s_c := (Memory.spec 0).clientState s_b (copyProg ⟨d.idxB, d.idxA, d.n⟩) with hsc_def
        -- Fit check for st.div * B when st.rem / B ≠ 0
        have hM_fit : Fits w maxVal := by
          rcases Nat.eq_zero_or_pos d.n with hn0 | hnp
          · rw [hM_zero hn0]; exact fits_zero w
          · obtain ⟨i, hi, heq⟩ := hM_ex hnp
            exact heq ▸ hfit_vals i hi
        have hfit_mul : st.rem / B ≠ 0 → Fits w (st.div * B) := by
          intro hne
          have hdiv_le : st.div * B ≤ maxVal := by
            have h1 : 1 ≤ maxVal / (B ^ k * B) := by
              rw [← Nat.div_div_eq_div_mul, ← hrem]
              exact Nat.pos_of_ne_zero hne
            rw [hdiv]
            have h2 : B ^ k * B * 1 ≤ B ^ k * B * (maxVal / (B ^ k * B)) :=
              Nat.mul_le_mul_left _ h1
            have h3 : B ^ k * B * (maxVal / (B ^ k * B)) ≤ maxVal :=
              Nat.mul_div_le maxVal (B ^ k * B)
            omega
          exact hM_fit.of_le hdiv_le
        -- Exact state, result, cost, safety, validity of radixPassStep
        have hst_step : (Memory.spec 0).clientState s (radixPassStep (d, st)) = s_c := by
          unfold radixPassStep; dsimp only [B] at hsa_def hsb_def hsc_def ⊢
          rw [clientState_bind, ← hsa_def, clientState_bind, ← hsb_def, clientState_bind, ← hsc_def]
          split_ifs <;> rfl
        have hres_step : (Memory.spec 0).clientResult s (radixPassStep (d, st)) =
            if st.rem / B = 0 then ⟨0, st.div⟩ else ⟨st.rem / B, st.div * B⟩ := by
          unfold radixPassStep; dsimp only [B] at hsa_def hsb_def hsc_def ⊢
          rw [clientResult_bind, ← hsa_def, clientResult_bind, ← hsb_def,
            clientResult_bind, ← hsc_def]
          split_ifs <;> rfl
        have hsf_step : RadixPassStepSafe w (d, st) s := by
          unfold RadixPassStepSafe; dsimp only [B] at hsa_def hsb_def ⊢
          rw [← hsa_def, ← hsb_def]
          exact ⟨hfit_base, hsf_fd, hsf_cs, hsf_cp, hfit_mul⟩
        have hv_step : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (radixPassStep (d, st))) := by
          unfold radixPassStep; dsimp only [B] at hsa_def hsb_def hsc_def ⊢
          refine validHistory_bind_step hv_fd ?_
          rw [← hsa_def]
          refine validHistory_bind_step hv_cs ?_
          rw [← hsb_def]
          refine validHistory_bind_step hv_cp ?_
          rw [← hsc_def]
          exact validHistory_ite (fun _ => validHistory_pure w _ _)
            (fun _ => validHistory_pure w _ _)
        have hmc_step : memoryCost (radixPassStep (d, st)) s ≤ 16 * d.n + 3 := by
          unfold radixPassStep; dsimp only [B] at hsa_def hsb_def hsc_def hmc_fd hmc_cs ⊢
          rw [memoryCost_bind', ← hsa_def, memoryCost_bind', ← hsb_def,
            memoryCost_bind', ← hsc_def, memoryCost_ite]
          split_ifs <;> simp only [memoryCost_pure] <;> omega
        clear_value s_a s_b s_c
        -- Permutation and pairwise (mod B^(k+1)) preservation
        let xs : List ℕ := List.ofFn fun i : Fin d.n => s.mem (d.idxA + i.val)
        let kfn : ℕ → ℕ := fun a => (s₀.mem (d.inBase + a) / B ^ k) % B
        have hxlen : xs.length = d.n := List.length_ofFn
        have hkey_eq : ∀ i < d.n, s_a.mem (d.keyBuf + i) = kfn (xs.getD i 0) := by
          intro i hi
          rw [hkey_fd i hi, hin_eq _ (hidx_lt i hi), hdiv]
          have hget : xs.getD i 0 = s.mem (d.idxA + i) := by
            rw [list_getD_eq_getElem (by rw [hxlen]; exact hi)]
            exact List.getElem_ofFn _
          rw [hget]
        have hpos_eq : ∀ i < d.n,
            position (fun j => s_a.mem (d.keyBuf + j)) d.n i =
              position (fun j => kfn (xs.getD j 0)) xs.length i := by
          intro i hi
          rw [hxlen]
          simp only [position]
          have hc1 : ∀ m ≤ d.n,
              Nat.count (fun j => s_a.mem (d.keyBuf + j) < s_a.mem (d.keyBuf + i)) m =
              Nat.count (fun j => kfn (xs.getD j 0) < kfn (xs.getD i 0)) m := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ihm =>
              rw [Nat.count_succ, Nat.count_succ, ihm (by omega), hkey_eq m (by omega),
                hkey_eq i hi]
          have hc2 : ∀ m ≤ d.n,
              Nat.count (fun j => s_a.mem (d.keyBuf + j) = s_a.mem (d.keyBuf + i)) m =
              Nat.count (fun j => kfn (xs.getD j 0) = kfn (xs.getD i 0)) m := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ihm =>
              rw [Nat.count_succ, Nat.count_succ, ihm (by omega), hkey_eq m (by omega),
                hkey_eq i hi]
          rw [hc1 d.n le_rfl, hc2 i (by omega)]
        have hout_c : ∀ i (hi : i < xs.length),
            s_c.mem (d.idxA + position (fun j => kfn (xs.getD j 0)) xs.length i) = xs[i] := by
          intro i hi
          have hi' : i < d.n := hxlen ▸ hi
          rw [← hpos_eq i hi']
          have hplt := position_lt (fun j => s_a.mem (d.keyBuf + j)) hi'
          rw [hout_cp _ hplt, hout_cs i hi', hmod_fd _ (by have := hd.ak; omega)]
          dsimp only [xs]; rw [List.getElem_ofFn]
        obtain ⟨hperm_c, hpw_c⟩ :=
          ofFn_countingSort_perm_and_pairwise hpw kfn 0 (fun p => s_c.mem (d.idxA + p)) hout_c
        have hcast : (List.ofFn fun i : Fin d.n => s_c.mem (d.idxA + i.val)) =
            List.ofFn (fun i : Fin xs.length => s_c.mem (d.idxA + i.val)) := by
          refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn,
            hxlen]) fun j hj₁ hj₂ => ?_
          rw [List.getElem_ofFn, List.getElem_ofFn]
        have hperm_c' : (List.ofFn fun i : Fin d.n => s_c.mem (d.idxA + i.val)).Perm
            (List.range d.n) := by
          rw [hcast]; exact hperm_c.trans hperm
        have hpw_c' : (List.ofFn fun i : Fin d.n => s_c.mem (d.idxA + i.val)).Pairwise
            (fun a b => s₀.mem (d.inBase + a) % B ^ (k + 1) ≤
              s₀.mem (d.inBase + b) % B ^ (k + 1)) := by
          rw [hcast]
          refine hpw_c.imp fun {a b} h => ?_
          rw [Nat.pow_succ, nat_mod_mul_split _ _ _ (Nat.pow_pos hB_pos) hB_pos,
            nat_mod_mul_split _ _ _ (Nat.pow_pos hB_pos) hB_pos]
          exact nat_base_le_of_digit (Nat.mod_lt _ (Nat.pow_pos hB_pos)) h
        have hfr_c' : s_c.frontier = s₀.frontier :=
          hfr_cp.trans (hfr_cs.trans (hfr_fd.trans hsfr))
        have hframe_c' : ∀ a, ¬(d.idxA ≤ a ∧ a < d.idxA + d.n) →
            ¬(d.idxB ≤ a ∧ a < d.idxB + d.n) →
            ¬(d.keyBuf ≤ a ∧ a < d.keyBuf + d.n) →
            ¬(d.cntBuf ≤ a ∧ a < d.cntBuf + B) → s_c.mem a = s₀.mem a := fun a ha hb hk hc =>
          (hmod_cp a ha).trans ((hmod_cs a hb hc).trans
            ((hmod_fd a hk).trans (hframe a ha hb hk hc)))
        by_cases hnext0 : st.rem / B = 0
        · -- Terminates on next iteration
          have hM_lt_k1 : maxVal < B ^ (k + 1) := by
            by_contra hge; push Not at hge
            have h1 : 1 ≤ maxVal / B ^ (k + 1) := Nat.div_pos hge (Nat.pow_pos hB_pos)
            rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← hrem] at h1
            omega
          have hpw_done : (List.ofFn fun i : Fin d.n => s_c.mem (d.idxA + i.val)).Pairwise
              (fun a b => s₀.mem (d.inBase + a) ≤ s₀.mem (d.inBase + b)) := by
            refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_
            rw [List.length_ofFn] at hp hq
            have ha_lt : s_c.mem (d.idxA + p) < d.n :=
              List.mem_range.mp (hperm_c'.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨p, hp⟩, rfl⟩))
            have hb_lt : s_c.mem (d.idxA + q) < d.n :=
              List.mem_range.mp (hperm_c'.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨q, hq⟩, rfl⟩))
            have h1 := List.pairwise_iff_getElem.mp hpw_c' p q (by simp [hp]) (by simp [hq]) hpq
            simp only [List.getElem_ofFn] at h1 ⊢
            rw [Nat.mod_eq_of_lt ((hM_ge _ ha_lt).trans_lt hM_lt_k1),
              Nat.mod_eq_of_lt ((hM_ge _ hb_lt).trans_lt hM_lt_k1)] at h1
            exact h1
          have hbw_zero : ∀ f, boundedWhile (fun _ (r : RadixLoopState) => 0 < r.rem)
              radixPassStep d f ⟨0, st.div⟩ = pure ⟨0, st.div⟩ := fun f => by
            cases f <;> simp [boundedWhile]
          have hws_zero : ∀ f, whileSafe (fun _ (r : RadixLoopState) => 0 < r.rem)
              radixPassStep RadixPassStepSafe w d f ⟨0, st.div⟩ s_c := fun f => by
            cases f <;> simp [whileSafe]
          dsimp only
          rw [boundedWhile, ite_eq_left hpos, whileSafe, ite_eq_left hpos, hst_step, hres_step,
            ite_eq_left hnext0]
          refine ⟨⟨hsf_step, hws_zero fuel⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · refine validHistory_bind_step hv_step ?_
            rw [hst_step, hres_step, ite_eq_left hnext0, hbw_zero]
            exact validHistory_pure w _ _
          · rw [memoryCost_bind', hst_step, hres_step, ite_eq_left hnext0, hbw_zero,
            memoryCost_pure]
            have hmul := Nat.mul_le_mul_left (16 * d.n + 3) (show 1 ≤ c - k by omega)
            rw [Nat.mul_one] at hmul
            omega
          · rw [clientState_bind, hst_step, hres_step, ite_eq_left hnext0, hbw_zero,
            clientState_pure]
            exact hfr_c'
          · intro a ha hb hk hc
            rw [clientState_bind, hst_step, hres_step, ite_eq_left hnext0, hbw_zero,
              clientState_pure]
            exact hframe_c' a ha hb hk hc
          · rw [clientState_bind, hst_step, hres_step, ite_eq_left hnext0, hbw_zero,
            clientState_pure]
            exact hperm_c'
          · rw [clientState_bind, hst_step, hres_step, ite_eq_left hnext0, hbw_zero,
            clientState_pure]
            exact hpw_done
        · -- Continue with ih (k + 1)
          have hB_ge2 : 2 ≤ B := by
            by_contra hlt2
            have hn0 : d.n = 0 := by omega
            have hM0 := hM_zero hn0
            rw [hM0, Nat.zero_div] at hrem; omega
          have hdiv_lt : st.rem / B < st.rem := Nat.div_lt_self hpos (by omega)
          have hih := ih (k + 1) ⟨st.rem / B, st.div * B⟩ s_c
            (by rw [hdiv, Nat.pow_succ])
            (by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← hrem])
            (by omega) (by dsimp only; omega) hfr_c' hframe_c' hperm_c' hpw_c'
          obtain ⟨hws_ih, hv_ih, hmc_ih, hfr_ih, hframe_ih, hperm_ih, hpw_ih⟩ := hih
          dsimp only
          rw [boundedWhile, ite_eq_left hpos, whileSafe, ite_eq_left hpos, hst_step, hres_step,
            ite_eq_right hnext0]
          refine ⟨⟨hsf_step, hws_ih⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · refine validHistory_bind_step hv_step ?_
            rw [hst_step, hres_step, ite_eq_right hnext0]; exact hv_ih
          · rw [memoryCost_bind', hst_step, hres_step, ite_eq_right hnext0]
            have hck : (16 * d.n + 3) * (c - k) =
                (16 * d.n + 3) + (16 * d.n + 3) * (c - (k + 1)) := by
              rw [show c - k = 1 + (c - (k + 1)) by omega, Nat.mul_add, Nat.mul_one]
            omega
          · rw [clientState_bind, hst_step, hres_step, ite_eq_right hnext0]; exact hfr_ih
          · intro a ha hb hk hc
            rw [clientState_bind, hst_step, hres_step, ite_eq_right hnext0]
            exact hframe_ih a ha hb hk hc
          · rw [clientState_bind, hst_step, hres_step, ite_eq_right hnext0]; exact hperm_ih
          · rw [clientState_bind, hst_step, hres_step, ite_eq_right hnext0]; exact hpw_ih
      · -- Base case: st.rem = 0
        have hrem0 : st.rem = 0 := by omega
        have hM_lt_k : maxVal < B ^ k := by
          by_contra hge; push Not at hge
          have : 1 ≤ maxVal / B ^ k := Nat.div_pos hge (Nat.pow_pos hB_pos)
          omega
        have hpw_final : (List.ofFn fun i : Fin d.n => s.mem (d.idxA + i.val)).Pairwise
            (fun a b => s₀.mem (d.inBase + a) ≤ s₀.mem (d.inBase + b)) := by
          refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_
          rw [List.length_ofFn] at hp hq
          have ha_lt : s.mem (d.idxA + p) < d.n :=
            List.mem_range.mp (hperm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨p, hp⟩, rfl⟩))
          have hb_lt : s.mem (d.idxA + q) < d.n :=
            List.mem_range.mp (hperm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨q, hq⟩, rfl⟩))
          have h1 := List.pairwise_iff_getElem.mp hpw p q (by simp [hp]) (by simp [hq]) hpq
          simp only [List.getElem_ofFn] at h1 ⊢
          rw [Nat.mod_eq_of_lt ((hM_ge _ ha_lt).trans_lt hM_lt_k),
            Nat.mod_eq_of_lt ((hM_ge _ hb_lt).trans_lt hM_lt_k)] at h1
          exact h1
        dsimp only
        rw [boundedWhile, ite_eq_right hpos, whileSafe, ite_eq_right hpos]
        exact ⟨trivial, validHistory_pure w _ _, Nat.zero_le _, hsfr, hframe, hperm, hpw_final⟩
  -- Run Stage 3 from s₂
  have hinit_perm : (List.ofFn fun i : Fin d.n => s₂.mem (d.idxA +
    i.val)).Perm (List.range d.n) := by
    have heq : (List.ofFn fun i : Fin d.n => s₂.mem (d.idxA + i.val)) = List.range d.n := by
      refine List.ext_getElem (by simp) fun i hi _ => by
        rw [List.length_ofFn] at hi; simp [hinit_a i hi]
    rw [heq]
  have hinit_pw : (List.ofFn fun i : Fin d.n => s₂.mem (d.idxA + i.val)).Pairwise
      (fun a b => s₀.mem (d.inBase + a) % B ^ 0 ≤ s₀.mem (d.inBase + b) % B ^ 0) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => by simp only [pow_zero, Nat.mod_one, le_refl]
  obtain ⟨hws3, hv3, hmc3, hfr3, hframe3, hperm3, hpw3⟩ :=
    hloop (maxVal + 1) 0 ⟨maxVal, 1⟩ s₂ rfl (by simp) (Nat.zero_le c) (Nat.lt_succ_self _)
      hfr_ir (fun a ha _ _ _ => hmod_ir a ha) hinit_perm hinit_pw
  set s₃ := (Memory.spec 0).clientState s₂
    (boundedWhile (fun _ (r : RadixLoopState) => 0 < r.rem) radixPassStep d (maxVal + 1)
      ⟨maxVal, 1⟩) with hs₃_def
  -- Stage 4: assignRanksProg
  have hpw3_s3 : (List.ofFn fun i : Fin d.n => s₃.mem (d.idxA + i.val)).Pairwise
      (fun a b => s₃.mem (d.inBase + a) ≤ s₃.mem (d.inBase + b)) := by
    refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_
    rw [List.length_ofFn] at hp hq
    have ha_lt : s₃.mem (d.idxA + p) < d.n :=
      List.mem_range.mp (hperm3.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨p, hp⟩, rfl⟩))
    have hb_lt : s₃.mem (d.idxA + q) < d.n :=
      List.mem_range.mp (hperm3.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨q, hq⟩, rfl⟩))
    have h1 := List.pairwise_iff_getElem.mp hpw3 p q (by simp [hp]) (by simp [hq]) hpq
    simp only [List.getElem_ofFn] at h1 ⊢
    rw [hframe3 (d.inBase + s₃.mem (d.idxA + p)) (by have := hd.ia; omega) (by have := hd.ib; omega)
        (by have := hd.ik; omega) (by have := hd.ic; omega),
      hframe3 (d.inBase + s₃.mem (d.idxA + q)) (by have := hd.ia; omega) (by have := hd.ib; omega)
        (by have := hd.ik; omega) (by have := hd.ic; omega)]
    exact h1
  let d_ar : AssignRankArgs := ⟨d.inBase, d.idxA, d.rankBase, d.n⟩
  obtain ⟨hsf4, hv4, hmc4, hfr4, hmod4, hr4, hord4⟩ :=
    assignRanksProg_spec (w := w) d_ar
      hd.ir hd.ra.symm (by dsimp only [d_ar]; rw [hfr3]; omega)
      (by dsimp only [d_ar]; rw [hfr3]; omega) (by dsimp only [d_ar]; rw [hfr3]; omega)
      hfit1 hfit_in hfit_a hfit_rank hperm3 hpw3_s3
  dsimp only [d_ar] at hsf4 hv4 hmc4 hfr4 hmod4 hr4 hord4
  -- Combine all 4 stages
  have hst_all : (Memory.spec 0).clientState s₀ (radixReduceProg d) =
      (Memory.spec 0).clientState s₃ (assignRanksProg ⟨d.inBase, d.idxA, d.rankBase, d.n⟩) := by
    unfold radixReduceProg radixLoopProg
    rw [clientState_bind, ← hM_def, hs₁_eq, clientState_bind, ← hs₂_def,
      clientState_bind, ← hs₃_def]
  have hsf_all : RadixReduceSafe w d s₀ := by
    unfold RadixReduceSafe RadixLoopSafe radixLoopProg
    dsimp only
    rw [← hM_def, hs₁_eq, ← hs₂_def, ← hs₃_def]
    exact ⟨hsafe_m, hsafe_ir, ⟨hfit1, fun _ => hws3⟩, hsf4⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (radixReduceProg d)) := by
    unfold radixReduceProg radixLoopProg
    refine validHistory_bind_step hv_m ?_
    rw [← hM_def, hs₁_eq]
    refine validHistory_bind_step hv_ir ?_
    rw [← hs₂_def]
    refine validHistory_bind_step hv3 ?_
    rw [← hs₃_def]
    exact hv4
  have hmc_all : memoryCost (radixReduceProg d) s₀ ≤ (16 * d.n + 3) * c + 5 * d.n := by
    unfold radixReduceProg radixLoopProg
    rw [memoryCost_bind', ← hM_def, hs₁_eq, memoryCost_bind', ← hs₂_def,
      memoryCost_bind', ← hs₃_def]
    dsimp only at hmc3 ⊢
    rw [Nat.sub_zero] at hmc3
    omega
  clear_value s₃
  refine ⟨hsf_all, hv_all, hmc_all, ?_, ?_, ?_, ?_⟩
  · rw [hst_all]; exact hfr4.trans hfr3
  · intro a hnr hna hnb hnk hnc
    rw [hst_all]
    exact (hmod4 a hnr).trans (hframe3 a hna hnb hnk hnc)
  · intro i hi; rw [hst_all]; exact hr4 i hi
  · intro i hi j hj
    rw [hst_all]
    have hi_eq : s₃.mem (d.inBase + i) = s₀.mem (d.inBase + i) :=
      hframe3 _ (by have := hd.ia; omega) (by have := hd.ib; omega)
        (by have := hd.ik; omega) (by have := hd.ic; omega)
    have hj_eq : s₃.mem (d.inBase + j) = s₀.mem (d.inBase + j) :=
      hframe3 _ (by have := hd.ia; omega) (by have := hd.ib; omega)
        (by have := hd.ik; omega) (by have := hd.ic; omega)
    simpa [hi_eq, hj_eq] using hord4 i hi j hj

end

end Papers.arxiv_2307_01967
