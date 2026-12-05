module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Davide Cenzato, Sung-Hwan
   Kim, Bojana Kodric, Riccardo Maso, Nicola Prezza, "Random Wheeler Automata",
   arXiv:2307.07267, https://arxiv.org/abs/2307.07267. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07267.SeqShuffler
import Mathlib.Data.List.Sort

/-!
# Constant-Space Streaming WDFA Sampler (Section 3.2 and Algorithm 5)

This module formalizes Section 3.2 and Appendix A (Algorithm 5 `sample_D_constant_space`,
`main.tex:518-541, 700-764`) of *Random Wheeler Automata* (`arXiv:2307.07267`):

* Constant-space streaming machine `StreamState` (`streamWorkingSpaceWords = 11` fixed integer
  words, independent of `n, m, σ`) and on-the-fly execution `streamTrial` implementing Algorithm 5.
* Exact online-to-offline coupling (`streamTrial_eq_det`), per-trial step bound
  (`streamTrial_steps_le`: `≤ m` while-loop iterations per trial), exact rejection-probability
  equivalence with Algorithm 2 (`trialRejectProb_streamTrial_eq`), and exact streaming uniformity
  (`sampleDConstSpace_eq_uniform`).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2307_07267

open Cslib.Probability.PMF

/-! ## Algorithm 5 (`sample_D_constant_space`, `main.tex:700-750`) -/

/-- Constant-size working state of Algorithm 5 (`main.tex:702-715`): two 3-word sequential
shuffler iterators (`sO`, `sI`) plus five scalar integer registers (`wildcardIdx`, `destState`,
`nextOne`, `curCol`, `prevCol`). Total working space = `11` words, independent of `n, m, σ`. -/
@[ext]
structure StreamState where
  /-- Sequential shuffler `S_O` for the `m` nonzero coordinates of `O`. -/
  sO : SeqShufflerState
  /-- Sequential shuffler `S_I` for the `n - σ - 1` wildcard `1`-bits of `I`. -/
  sI : SeqShufflerState
  /-- Current wildcard index `i` (0-indexed; `i := 1` in 1-indexed Algorithm 5). -/
  wildcardIdx : ℕ
  /-- Current 0-indexed destination state `v` (`v := 1` in 1-indexed Algorithm 5). -/
  destState : ℕ
  /-- Next wildcard `1`-bit position `i'` popped from `S_I` (`none` once `S_I` is exhausted). -/
  nextOne : Option ℕ
  /-- Current 1-indexed column `j ∈ {0, ..., σ}` (`j := 0` initially). -/
  curCol : ℕ
  /-- Previous 1-indexed column `prev_j ∈ {0, ..., σ}` (`prev_j := 0` initially). -/
  prevCol : ℕ

/-- Constant number of machine words stored in `StreamState` (`3 + 3 + 5 = 11`), independent of
`n`, `m`, and `σ` (Theorem 1, `main.tex:235`). -/
@[expose]
def streamWorkingSpaceWords : ℕ := 11

/-- On-the-fly execution of the `while` loop of Algorithm 5 (`main.tex:719-749`), popping from
`st.sO` and `st.sI` lazily, streaming transitions `((u, j), v)` to `acc`, and counting exact
while-loop iterations `steps`. -/
@[expose]
noncomputable def streamLoopOnline (n m σ : ℕ) :
    ℕ → StreamState → List (Edge n σ) → ℕ → PMF (Option (List (Edge n σ)) × ℕ)
  | 0, st, acc, steps =>
      if st.curCol = σ then PMF.pure (some acc.reverse, steps)
      else PMF.pure (none, steps)
  | fuel + 1, st, acc, steps =>
      (seqPop st.sO).bind fun
        | none => PMF.pure (none, steps)
        | some (t, sO') =>
            let u := t % n
            let j := t / n + 1
            if j > st.prevCol + 1 then
              PMF.pure (none, steps + 1)
            else if j = st.prevCol + 1 then
              let v' := st.destState + 1
              if hb : u < n ∧ j - 1 < σ ∧ v' < n then
                streamLoopOnline n m σ fuel
                  ⟨sO', st.sI, st.wildcardIdx, v', st.nextOne, j, j⟩
                  (((⟨u, hb.1⟩, ⟨j - 1, hb.2.1⟩), ⟨v', hb.2.2⟩) :: acc)
                  (steps + 1)
              else
                PMF.pure (none, steps + 1)
            else if st.nextOne = some st.wildcardIdx then
              let v' := st.destState + 1
              if hb : u < n ∧ j - 1 < σ ∧ v' < n then
                (seqPop st.sI).bind fun resI ↦
                  let (nextOne', sI') :=
                    match resI with
                    | none => (none, st.sI)
                    | some (i', sI') => (some i', sI')
                  streamLoopOnline n m σ fuel
                    ⟨sO', sI', st.wildcardIdx + 1, v', nextOne', j, st.prevCol⟩
                    (((⟨u, hb.1⟩, ⟨j - 1, hb.2.1⟩), ⟨v', hb.2.2⟩) :: acc)
                    (steps + 1)
              else
                PMF.pure (none, steps + 1)
            else
              let v' := st.destState
              if hb : u < n ∧ j - 1 < σ ∧ v' < n then
                streamLoopOnline n m σ fuel
                  ⟨sO', st.sI, st.wildcardIdx + 1, v', st.nextOne, j, st.prevCol⟩
                  (((⟨u, hb.1⟩, ⟨j - 1, hb.2.1⟩), ⟨v', hb.2.2⟩) :: acc)
                  (steps + 1)
              else
                PMF.pure (none, steps + 1)

/-- Single trial of Algorithm 5 (`sample_D_constant_space`, `main.tex:700-750`): initializes the
two constant-space sequential shufflers `S_O` and `S_I`, pops the initial `i' := S_I.pop()`,
and runs `streamLoopOnline`, returning `(Option streamedEdges, loopIterations)`. -/
@[expose]
noncomputable def streamTrial (n m σ : ℕ) : PMF (Option (List (Edge n σ)) × ℕ) :=
  (seqPop (initSeqShuffler (m - σ) (n - σ - 1))).bind fun resI ↦
    let (nextOne0, sI0) :=
      match resI with
      | none => (none, initSeqShuffler (m - σ) (n - σ - 1))
      | some (i', sI') => (some i', sI')
    streamLoopOnline n m σ m
      ⟨initSeqShuffler (n * σ) m, sI0, 0, 0, nextOne0, 0, 0⟩ [] 0

/-- Deterministic list-driven counterpart of Algorithm 5's `while` loop, consuming the
pre-sampled ascending lists `ts` and `is`. -/
@[expose]
def streamLoopDet (n m σ : ℕ) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → List (Edge n σ) → ℕ → Option (List (Edge n σ)) × ℕ
  | [], _, _, _, curCol, _, acc, steps =>
      if curCol = σ then (some acc.reverse, steps) else (none, steps)
  | t :: ts, is, wIdx, dest, _, prevCol, acc, steps =>
      let u := t % n
      let j := t / n + 1
      if j > prevCol + 1 then
        (none, steps + 1)
      else if j = prevCol + 1 then
        let v' := dest + 1
        if hb : u < n ∧ j - 1 < σ ∧ v' < n then
          streamLoopDet n m σ ts is wIdx v' j j
            (((⟨u, hb.1⟩, ⟨j - 1, hb.2.1⟩), ⟨v', hb.2.2⟩) :: acc) (steps + 1)
        else
          (none, steps + 1)
      else if is.head? = some wIdx then
        let v' := dest + 1
        if hb : u < n ∧ j - 1 < σ ∧ v' < n then
          streamLoopDet n m σ ts is.tail (wIdx + 1) v' j prevCol
            (((⟨u, hb.1⟩, ⟨j - 1, hb.2.1⟩), ⟨v', hb.2.2⟩) :: acc) (steps + 1)
        else
          (none, steps + 1)
      else
        let v' := dest
        if hb : u < n ∧ j - 1 < σ ∧ v' < n then
          streamLoopDet n m σ ts is (wIdx + 1) v' j prevCol
            (((⟨u, hb.1⟩, ⟨j - 1, hb.2.1⟩), ⟨v', hb.2.2⟩) :: acc) (steps + 1)
        else
          (none, steps + 1)

private theorem pmf_map_const {α β : Type*} (p : PMF α) (c : β) :
    p.map (fun _ ↦ c) = PMF.pure c := by
  rw [PMF.map, Function.comp_def, PMF.bind_const]

/-- Online-to-offline coupling for `streamLoopOnline`: calling `seqPop` lazily inside Algorithm 5
yields the exact same distribution as sampling `ts ~ seqSampleFrom sO` and `isTail ~ seqSampleFrom
sI` upfront and running `streamLoopDet`. -/
private theorem streamLoopOnline_eq_det (n m σ : ℕ) :
    ∀ (fuel : ℕ) (st : StreamState) (acc : List (Edge n σ)) (steps : ℕ),
      st.sO.remK = fuel → st.sO.remK ≤ st.sO.remN →
      st.sI.remK ≤ st.sI.remN →
      (st.nextOne = none → st.sI.remK = 0) →
      streamLoopOnline n m σ fuel st acc steps =
        (seqSampleFrom st.sO.offset st.sO.remN fuel).bind fun ts ↦
          (seqSampleFrom st.sI.offset st.sI.remN st.sI.remK).map fun isTail ↦
            streamLoopDet n m σ ts
              (match st.nextOne with | none => [] | some i' => i' :: isTail)
              st.wildcardIdx st.destState st.curCol st.prevCol acc steps := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc steps _ _ _ _
    simp only [streamLoopOnline, seqSampleFrom_zero, PMF.pure_bind, streamLoopDet]
    split_ifs <;> exact (pmf_map_const _ _).symm
  | succ fuel ih =>
    intro st acc steps hremK hO_le hI_le hnone
    rcases st with ⟨⟨offO, remNO, kO⟩, ⟨offI, remNI, kI⟩, wIdx, dest, nextOne, curCol, prevCol⟩
    dsimp only at hremK hO_le hI_le hnone
    subst hremK
    simp only [streamLoopOnline, seqSampleFrom_succ]
    rw [PMF.bind_bind]
    refine pmf_bind_congr_support (seqPop ⟨offO, remNO, fuel + 1⟩) _ _ fun resO hresO ↦ ?_
    rcases seqPop_support_some (s := ⟨offO, remNO, fuel + 1⟩) (Nat.succ_pos fuel) hO_le hresO with
      ⟨t, sO', rfl, hsO'_k, hsO'_le⟩
    simp only [Nat.add_sub_cancel] at hsO'_k
    dsimp only
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    by_cases hgt : t / n + 1 > prevCol + 1
    · rw [ite_eq_left hgt]
      have hdet : ∀ ts isTail,
          streamLoopDet n m σ (t :: ts)
            (match nextOne with | none => [] | some i' => i' :: isTail)
            wIdx dest curCol prevCol acc steps = (none, steps + 1) := by
        intro ts isTail
        rw [streamLoopDet, ite_eq_left hgt]
      simp_rw [hdet, pmf_map_const]
      exact (PMF.bind_const _ _).symm
    · rw [ite_eq_right hgt]
      by_cases heqc : t / n + 1 = prevCol + 1
      · rw [ite_eq_left heqc]
        by_cases hb : t % n < n ∧ t / n + 1 - 1 < σ ∧ dest + 1 < n
        · rw [dite_eq_left hb]
          rw [ih ⟨sO', ⟨offI, remNI, kI⟩, wIdx, dest + 1, nextOne, t / n + 1, t / n + 1⟩
            (((⟨t % n, hb.1⟩, ⟨t / n + 1 - 1, hb.2.1⟩), ⟨dest + 1, hb.2.2⟩) :: acc)
            (steps + 1) hsO'_k hsO'_le hI_le hnone]
          congr 1
          funext ts
          congr 1
          funext isTail
          rw [streamLoopDet, ite_eq_right hgt, ite_eq_left heqc, dite_eq_left hb]
        · rw [dite_eq_right hb]
          have hdet : ∀ ts isTail,
              streamLoopDet n m σ (t :: ts)
                (match nextOne with | none => [] | some i' => i' :: isTail)
                wIdx dest curCol prevCol acc steps = (none, steps + 1) := by
            intro ts isTail
            rw [streamLoopDet, ite_eq_right hgt, ite_eq_left heqc, dite_eq_right hb]
          simp_rw [hdet, pmf_map_const]
          exact (PMF.bind_const _ _).symm
      · rw [ite_eq_right heqc]
        by_cases hhit : nextOne = some wIdx
        · rw [ite_eq_left hhit]
          by_cases hb : t % n < n ∧ t / n + 1 - 1 < σ ∧ dest + 1 < n
          · rw [dite_eq_left hb]
            have hdet_simp : ∀ ts isTail,
                streamLoopDet n m σ (t :: ts) (wIdx :: isTail) wIdx dest curCol prevCol acc steps =
                  streamLoopDet n m σ ts isTail (wIdx + 1) (dest + 1) (t / n + 1) prevCol
                    (((⟨t % n, hb.1⟩, ⟨t / n + 1 - 1, hb.2.1⟩), ⟨dest + 1, hb.2.2⟩) :: acc)
                    (steps + 1) := by
              intro ts isTail
              rw [streamLoopDet, ite_eq_right hgt, ite_eq_right heqc,
                ite_eq_left (List.head?_cons (a := wIdx) (l := isTail)), dite_eq_left hb]
              rfl
            simp_rw [hhit, hdet_simp]
            cases kI with
            | zero =>
              have hpop0 : seqPop ⟨offI, remNI, 0⟩ = PMF.pure none :=
                seqPop_eq_pure_none_of_zero rfl
              rw [hpop0, PMF.pure_bind]
              dsimp only
              rw [ih ⟨sO', ⟨offI, remNI, 0⟩, wIdx + 1, dest + 1, none, t / n + 1, prevCol⟩
                (((⟨t % n, hb.1⟩, ⟨t / n + 1 - 1, hb.2.1⟩), ⟨dest + 1, hb.2.2⟩) :: acc)
                (steps + 1) hsO'_k hsO'_le (Nat.zero_le _) (fun _ ↦ rfl)]
              simp [seqSampleFrom_zero, PMF.map, PMF.pure_bind]
            | succ kI' =>
              have hrhs :
                  ((seqSampleFrom sO'.offset sO'.remN fuel).bind fun ts ↦
                    (seqSampleFrom offI remNI (kI' + 1)).map fun isTail ↦
                      streamLoopDet n m σ ts isTail (wIdx + 1) (dest + 1) (t / n + 1) prevCol
                        (((⟨t % n, hb.1⟩, ⟨t / n + 1 - 1, hb.2.1⟩), ⟨dest + 1, hb.2.2⟩) :: acc)
                        (steps + 1)) =
                  (seqPop ⟨offI, remNI, kI' + 1⟩).bind fun resI ↦
                    (seqSampleFrom sO'.offset sO'.remN fuel).bind fun ts ↦
                      match resI with
                      | none =>
                          PMF.pure (streamLoopDet n m σ ts [] (wIdx + 1) (dest + 1) (t / n + 1)
                            prevCol (((⟨t % n, hb.1⟩, ⟨t / n + 1 - 1, hb.2.1⟩),
                              ⟨dest + 1, hb.2.2⟩) :: acc) (steps + 1))
                      | some (i', sI') =>
                          (seqSampleFrom sI'.offset sI'.remN kI').map fun isTail ↦
                            streamLoopDet n m σ ts (i' :: isTail) (wIdx + 1) (dest + 1)
                              (t / n + 1) prevCol (((⟨t % n, hb.1⟩, ⟨t / n + 1 - 1, hb.2.1⟩),
                                ⟨dest + 1, hb.2.2⟩) :: acc) (steps + 1) := by
                rw [PMF.bind_comm]
                congr 1
                funext ts
                rw [seqSampleFrom_succ, PMF.map_bind]
                congr 1
                funext resI
                cases resI with
                | none => simp [PMF.map, PMF.pure_bind]
                | some p =>
                  rw [PMF.map_comp]
                  rfl
              rw [hrhs]
              refine pmf_bind_congr_support (seqPop ⟨offI, remNI, kI' + 1⟩) _ _
                fun resI hresI ↦ ?_
              rcases seqPop_support_some (s := ⟨offI, remNI, kI' + 1⟩) (Nat.succ_pos kI') hI_le
                hresI with ⟨i', sI', rfl, hsI'_k, hsI'_le⟩
              simp only [Nat.add_sub_cancel] at hsI'_k
              dsimp only
              rw [ih ⟨sO', sI', wIdx + 1, dest + 1, some i', t / n + 1, prevCol⟩
                (((⟨t % n, hb.1⟩, ⟨t / n + 1 - 1, hb.2.1⟩), ⟨dest + 1, hb.2.2⟩) :: acc)
                (steps + 1) hsO'_k hsO'_le hsI'_le (by simp), hsI'_k]
          · rw [dite_eq_right hb]
            have hdet : ∀ ts isTail,
                streamLoopDet n m σ (t :: ts)
                  (match nextOne with | none => [] | some i' => i' :: isTail)
                  wIdx dest curCol prevCol acc steps = (none, steps + 1) := by
              intro ts isTail
              rw [hhit]
              rw [streamLoopDet, ite_eq_right hgt, ite_eq_right heqc,
                ite_eq_left (List.head?_cons (a := wIdx) (l := isTail)), dite_eq_right hb]
            simp_rw [hdet, pmf_map_const]
            exact (PMF.bind_const _ _).symm
        · rw [ite_eq_right hhit]
          have hhead : ∀ isTail : List ℕ,
              (match nextOne with | none => ([] : List ℕ) | some i' => i' :: isTail).head? ≠
                some wIdx := by
            intro isTail
            cases nextOne with
            | none => simp
            | some i' => simpa using hhit
          by_cases hb : t % n < n ∧ t / n + 1 - 1 < σ ∧ dest < n
          · rw [dite_eq_left hb]
            rw [ih ⟨sO', ⟨offI, remNI, kI⟩, wIdx + 1, dest, nextOne, t / n + 1, prevCol⟩
              (((⟨t % n, hb.1⟩, ⟨t / n + 1 - 1, hb.2.1⟩), ⟨dest, hb.2.2⟩) :: acc)
              (steps + 1) hsO'_k hsO'_le hI_le hnone]
            congr 1
            funext ts
            congr 1
            funext isTail
            rw [streamLoopDet, ite_eq_right hgt, ite_eq_right heqc,
              ite_eq_right (hhead isTail), dite_eq_left hb]
          · rw [dite_eq_right hb]
            have hdet : ∀ ts isTail,
                streamLoopDet n m σ (t :: ts)
                  (match nextOne with | none => [] | some i' => i' :: isTail)
                  wIdx dest curCol prevCol acc steps = (none, steps + 1) := by
              intro ts isTail
              rw [streamLoopDet, ite_eq_right hgt, ite_eq_right heqc,
                ite_eq_right (hhead isTail), dite_eq_right hb]
            simp_rw [hdet, pmf_map_const]
            exact (PMF.bind_const _ _).symm

/-- **Online-to-offline coupling for Algorithm 5**: a single trial `streamTrial n m σ` has the
exact same joint distribution of `(Option edgeStream, loopSteps)` as independently sampling
`ts ~ seqSampleList (n * σ) m`, `is ~ seqSampleList (m - σ) (n - σ - 1)` and running
`streamLoopDet`. -/
theorem streamTrial_eq_det {n m σ : ℕ} (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ) :
    streamTrial n m σ =
      (seqSampleList (n * σ) m).bind fun ts ↦
        (seqSampleList (m - σ) (n - σ - 1)).map fun is ↦
          streamLoopDet n m σ ts is 0 0 0 0 [] 0 := by
  have hI_le : n - σ - 1 ≤ m - σ := by omega
  unfold streamTrial
  cases hk : n - σ - 1 with
  | zero =>
    have hpop0 : seqPop (initSeqShuffler (m - σ) 0) = PMF.pure none :=
      seqPop_eq_pure_none_of_zero (initSeqShuffler_remK (m - σ) 0)
    rw [hpop0, PMF.pure_bind]
    dsimp only
    rw [streamLoopOnline_eq_det n m σ m
      ⟨initSeqShuffler (n * σ) m, initSeqShuffler (m - σ) 0, 0, 0, none, 0, 0⟩ [] 0
      (initSeqShuffler_remK _ _) (by rw [initSeqShuffler_remK, initSeqShuffler_remN]; exact hhi)
      (by rw [initSeqShuffler_remK]; exact Nat.zero_le _) (fun _ ↦ initSeqShuffler_remK _ _)]
    rw [seqSampleList_eq_from_init (n * σ) m, seqSampleList_zero,
      initSeqShuffler_remK (m - σ) 0, seqSampleFrom_zero]
    simp [PMF.map, PMF.pure_bind]
  | succ kI' =>
    have hrhs :
        ((seqSampleList (n * σ) m).bind fun ts ↦
          (seqSampleList (m - σ) (kI' + 1)).map fun is ↦
            streamLoopDet n m σ ts is 0 0 0 0 [] 0) =
        (seqPop (initSeqShuffler (m - σ) (kI' + 1))).bind fun resI ↦
          (seqSampleList (n * σ) m).bind fun ts ↦
            match resI with
            | none => PMF.pure (streamLoopDet n m σ ts [] 0 0 0 0 [] 0)
            | some (i', sI') =>
                (seqSampleFrom sI'.offset sI'.remN kI').map fun isTail ↦
                  streamLoopDet n m σ ts (i' :: isTail) 0 0 0 0 [] 0 := by
      rw [PMF.bind_comm]
      congr 1
      funext ts
      rw [seqSampleList_succ, PMF.map_bind]
      congr 1
      funext resI
      cases resI with
      | none => simp [PMF.map, PMF.pure_bind]
      | some p =>
        rw [PMF.map_comp]
        rfl
    rw [hrhs]
    refine pmf_bind_congr_support (seqPop (initSeqShuffler (m - σ) (kI' + 1))) _ _
      fun resI hresI ↦ ?_
    rcases seqPop_support_some (s := initSeqShuffler (m - σ) (kI' + 1))
      (by rw [initSeqShuffler_remK]; exact Nat.succ_pos kI')
      (by rw [initSeqShuffler_remK, initSeqShuffler_remN]; omega) hresI with
      ⟨i', sI', rfl, hsI'_k, hsI'_le⟩
    rw [initSeqShuffler_remK, Nat.add_sub_cancel] at hsI'_k
    dsimp only
    rw [streamLoopOnline_eq_det n m σ m
      ⟨initSeqShuffler (n * σ) m, sI', 0, 0, some i', 0, 0⟩ [] 0
      (initSeqShuffler_remK _ _) (by rw [initSeqShuffler_remK, initSeqShuffler_remN]; exact hhi)
      hsI'_le (by simp), hsI'_k, seqSampleList_eq_from_init (n * σ) m]

/-! ## Per-Trial Step Bound (`≤ m` While-Loop Iterations) -/

private theorem streamLoopOnline_steps_le (n m σ : ℕ) :
    ∀ (fuel : ℕ) (st : StreamState) (acc : List (Edge n σ)) (steps : ℕ)
      (res : Option (List (Edge n σ)) × ℕ),
      res ∈ (streamLoopOnline n m σ fuel st acc steps).support → res.2 ≤ steps + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc steps res hres
    simp only [streamLoopOnline] at hres
    split_ifs at hres
    · rw [PMF.mem_support_iff, PMF.pure_apply] at hres
      have heq : res = (some acc.reverse, steps) := by
        by_contra hne; simp [hne] at hres
      rw [heq]; omega
    · rw [PMF.mem_support_iff, PMF.pure_apply] at hres
      have heq : res = (none, steps) := by
        by_contra hne; simp [hne] at hres
      rw [heq]; omega
  | succ fuel ih =>
    intro st acc steps res hres
    simp only [streamLoopOnline, PMF.mem_support_bind_iff] at hres
    rcases hres with ⟨resO, _, hres⟩
    cases resO with
    | none =>
      rw [PMF.mem_support_iff, PMF.pure_apply] at hres
      have heq : res = (none, steps) := by by_contra hne; simp [hne] at hres
      rw [heq]; omega
    | some p =>
      rcases p with ⟨t, sO'⟩
      dsimp only at hres
      split_ifs at hres
      · rw [PMF.mem_support_iff, PMF.pure_apply] at hres
        have heq : res = (none, steps + 1) := by by_contra hne; simp [hne] at hres
        rw [heq]; omega
      · have hle := ih _ _ (steps + 1) res hres
        omega
      · rw [PMF.mem_support_iff, PMF.pure_apply] at hres
        have heq : res = (none, steps + 1) := by by_contra hne; simp [hne] at hres
        rw [heq]; omega
      · rw [PMF.mem_support_bind_iff] at hres
        rcases hres with ⟨resI, _, hresI⟩
        have hle := ih _ _ (steps + 1) res hresI
        omega
      · rw [PMF.mem_support_iff, PMF.pure_apply] at hres
        have heq : res = (none, steps + 1) := by by_contra hne; simp [hne] at hres
        rw [heq]; omega
      · have hle := ih _ _ (steps + 1) res hres
        omega
      · rw [PMF.mem_support_iff, PMF.pure_apply] at hres
        have heq : res = (none, steps + 1) := by by_contra hne; simp [hne] at hres
        rw [heq]; omega

/-- **Per-trial runtime bound (`main.tex:627`)**: every execution of a single trial of Algorithm 5
runs for at most `m` iterations of the `while` loop (`steps ≤ m`). -/
theorem streamTrial_steps_le {n m σ : ℕ} {res : Option (List (Edge n σ)) × ℕ}
    (hres : res ∈ (streamTrial n m σ).support) :
    res.2 ≤ m := by
  unfold streamTrial at hres
  rw [PMF.mem_support_bind_iff] at hres
  rcases hres with ⟨resI, _, hloop⟩
  have hle := streamLoopOnline_steps_le n m σ m _ [] 0 res hloop
  omega

/-! ## Equivalence Between Algorithm 5 and Basic Sampler (Algorithms 1–4) -/

/-- Rejection case of `streamLoopDet`: if column `c < σ` is empty (no `t ∈ ts` has `t / n = c`),
Algorithm 5 rejects (`result.1 = none`). -/
private theorem streamLoopDet_reject_of_empty_col (n m σ c : ℕ) (hc : c < σ) :
    ∀ (ts is : List ℕ) (wIdx dest curCol prevCol : ℕ) (acc : List (Edge n σ)) (steps : ℕ),
      ts.Pairwise (· < ·) →
      (∀ t ∈ ts, t / n ≠ c) →
      (∀ t ∈ ts, prevCol ≤ t / n + 1) →
      curCol ≤ c → prevCol ≤ c →
      (streamLoopDet n m σ ts is wIdx dest curCol prevCol acc steps).1 = none := by
  intro ts
  induction ts with
  | nil =>
    intro is wIdx dest curCol prevCol acc steps _ _ _ hcur _
    have hne : curCol ≠ σ := by omega
    simp [streamLoopDet, hne]
  | cons t rest ih =>
    intro is wIdx dest curCol prevCol acc steps hpair hne_c hge_prev _ hle_c
    rw [List.pairwise_cons] at hpair
    have ht_ne : t / n ≠ c := hne_c t (by simp)
    have ht_ge : prevCol ≤ t / n + 1 := hge_prev t (by simp)
    have hrest_ne : ∀ t' ∈ rest, t' / n ≠ c := fun t' ht' ↦ hne_c t' (by simp [ht'])
    rw [streamLoopDet]
    by_cases hgt : t / n + 1 > prevCol + 1
    · rw [ite_eq_left hgt]
    · rw [ite_eq_right hgt]
      have hj_le_c : t / n + 1 ≤ c := by omega
      have hrest_ge_j : ∀ t' ∈ rest, t / n + 1 ≤ t' / n + 1 := fun t' ht' ↦ by
        have hlt : t < t' := hpair.1 t' ht'
        exact Nat.add_le_add_right (Nat.div_le_div_right (le_of_lt hlt)) 1
      by_cases heqc : t / n + 1 = prevCol + 1
      · rw [ite_eq_left heqc]
        dsimp only
        split_ifs with hb
        · exact ih is wIdx (dest + 1) (t / n + 1) (t / n + 1) _ (steps + 1)
            hpair.2 hrest_ne hrest_ge_j hj_le_c hj_le_c
        · rfl
      · rw [ite_eq_right heqc]
        have hj_eq : t / n + 1 = prevCol := by omega
        have hrest_ge_prev : ∀ t' ∈ rest, prevCol ≤ t' / n + 1 := fun t' ht' ↦
          hj_eq ▸ hrest_ge_j t' ht'
        dsimp only
        split_ifs
        · exact ih is.tail (wIdx + 1) (dest + 1) (t / n + 1) prevCol _ (steps + 1)
            hpair.2 hrest_ne hrest_ge_prev hj_le_c hle_c
        · rfl
        · exact ih is (wIdx + 1) dest (t / n + 1) prevCol _ (steps + 1)
            hpair.2 hrest_ne hrest_ge_prev hj_le_c hle_c
        · rfl

/-- Column-major order compatibility of `colMajorEquiv`:
`(colMajorEquiv n σ p₁).val < (colMajorEquiv n σ p₂).val` iff `p₁.2 < p₂.2 ∨ (p₁.2 = p₂.2 ∧
p₁.1 < p₂.1)`. -/
private theorem colMajorEquiv_lt_iff {n σ : ℕ} (p₁ p₂ : Fin n × Fin σ) :
    (colMajorEquiv n σ p₁).val < (colMajorEquiv n σ p₂).val ↔
      p₁.2 < p₂.2 ∨ (p₁.2 = p₂.2 ∧ p₁.1 < p₂.1) := by
  simp only [colMajorEquiv_val, Fin.lt_def, Fin.ext_iff]
  constructor
  · intro h
    by_cases hj : p₁.2.val < p₂.2.val
    · exact Or.inl hj
    · by_cases heq : p₁.2.val = p₂.2.val
      · rw [heq] at h
        exact Or.inr ⟨heq, by omega⟩
      · exfalso
        have hgt : p₂.2.val + 1 ≤ p₁.2.val := by omega
        have h1 : p₂.2.val * n + p₂.1.val < (p₂.2.val + 1) * n := by
          rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left p₂.1.isLt _
        have h2 : (p₂.2.val + 1) * n ≤ p₁.2.val * n := Nat.mul_le_mul_right n hgt
        omega
  · rintro (hj | ⟨heq, hu⟩)
    · have h1 : p₁.2.val * n + p₁.1.val < (p₁.2.val + 1) * n := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left p₁.1.isLt _
      have h2 : (p₁.2.val + 1) * n ≤ p₂.2.val * n := Nat.mul_le_mul_right n hj
      omega
    · rw [heq]; omega

/-- For any `O : OutMatrix n σ m`, the inverse of `nonzeroEntriesEquiv O.val` lists the `m`
nonzero entries of `O` in strict column-major order, matching `ts`. -/
private theorem nonzeroEntries_entry_eq {n σ m : ℕ} (O : OutMatrix n σ m)
    {ts : List ℕ} (hts : IsValidSortedSample 0 (n * σ) m ts)
    (hOeq : O.val = reshape n σ (listToBitVec (n * σ) ts))
    (r : Fin m) :
    let p := ((nonzeroEntriesEquiv O.val).symm ⟨r.val, by rw [O.norm_eq]; exact r.isLt⟩).1
    ts[r.val]'(by rw [hts.1]; exact r.isLt) = (colMajorEquiv n σ p).val := by
  set L : List ℕ :=
    (List.finRange m).map fun k : Fin m ↦
      (colMajorEquiv n σ
        ((nonzeroEntriesEquiv O.val).symm ⟨k.val, by rw [O.norm_eq]; exact k.isLt⟩).1).val
  have hL_pair : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have him : i < m := by simpa [L] using hi
    have hjm : j < m := by simpa [L] using hj
    set pi := (nonzeroEntriesEquiv O.val).symm ⟨i, by rw [O.norm_eq]; exact him⟩
    set pj := (nonzeroEntriesEquiv O.val).symm ⟨j, by rw [O.norm_eq]; exact hjm⟩
    have hri : matRank O.val pi.1.1 pi.1.2 = i + 1 := by
      have h1 : (nonzeroEntriesEquiv O.val pi).val = i :=
        congrArg Fin.val ((nonzeroEntriesEquiv O.val).apply_symm_apply ⟨i, _⟩)
      rw [nonzeroEntriesEquiv_val] at h1
      have hp := matRank_pos O.val pi.2
      omega
    have hrj : matRank O.val pj.1.1 pj.1.2 = j + 1 := by
      have h1 : (nonzeroEntriesEquiv O.val pj).val = j :=
        congrArg Fin.val ((nonzeroEntriesEquiv O.val).apply_symm_apply ⟨j, _⟩)
      rw [nonzeroEntriesEquiv_val] at h1
      have hp := matRank_pos O.val pj.2
      omega
    have hlex : pi.1.2 < pj.1.2 ∨ (pi.1.2 = pj.1.2 ∧ pi.1.1 < pj.1.1) := by
      rcases lt_trichotomy pi.1.2 pj.1.2 with hcol | hcoleq | hcolgt
      · exact Or.inl hcol
      · refine Or.inr ⟨hcoleq, ?_⟩
        rcases lt_trichotomy pi.1.1 pj.1.1 with hu | hueq | hugt
        · exact hu
        · exfalso
          have hpeq : pi = pj := Subtype.ext (Prod.ext hueq hcoleq)
          have : i = j := by rw [← hpeq] at hrj; omega
          omega
        · exfalso
          have hlt_mr := matRank_lt_of_row_lt O.val (hcoleq ▸ pi.2) hugt
          rw [hcoleq] at hri
          omega
      · exfalso
        have := matRank_lt_of_col_lt O.val (u₁ := pj.1.1) pi.2 hcolgt
        omega
    simpa [L, pi, pj] using (colMajorEquiv_lt_iff pi.1 pj.1).mpr hlex
  have hL_eq : L = ts := by
    refine list_eq_of_pairwise_lt_of_mem_iff hL_pair hts.2.1 fun t ↦ ?_
    simp only [L, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      set pk := (nonzeroEntriesEquiv O.val).symm ⟨k.val, by rw [O.norm_eq]; exact k.isLt⟩
      set p := pk.1
      have htrue : O.val p.1 p.2 = true := pk.2
      rw [hOeq, reshape_apply, listToBitVec_eq_true_iff] at htrue
      exact htrue
    · intro ht
      have hlt : t < n * σ := by have := (hts.2.2 t ht).2; omega
      set p := (colMajorEquiv n σ).symm ⟨t, hlt⟩
      have htrue : O.val p.1 p.2 = true := by
        rw [hOeq, reshape_apply, listToBitVec_eq_true_iff]
        have happ : colMajorEquiv n σ (p.1, p.2) = ⟨t, hlt⟩ := by
          rw [Prod.mk.eta]; exact (colMajorEquiv n σ).apply_symm_apply ⟨t, hlt⟩
        rw [happ]
        exact ht
      set k' := nonzeroEntriesEquiv O.val ⟨p, htrue⟩
      refine ⟨⟨k'.val, by have h1 := k'.isLt; have h2 := O.norm_eq; omega⟩, ?_⟩
      change (colMajorEquiv n σ ((nonzeroEntriesEquiv O.val).symm k').1).val = t
      rw [(nonzeroEntriesEquiv O.val).symm_apply_apply]
      have happ : colMajorEquiv n σ p = ⟨t, hlt⟩ := (colMajorEquiv n σ).apply_symm_apply ⟨t, hlt⟩
      exact congrArg Fin.val happ
  have hget : L[r.val]'(by simp [L, r.isLt]) = ts[r.val]'(by rw [hts.1]; exact r.isLt) := by
    congr 1
  simpa [L] using hget.symm

/-- `toEdgeList (decode s)` equals the column-major list indexed by `nonzeroEntriesEquiv`. -/
private theorem toEdgeList_decode_eq {n m σ : ℕ} (s : Signature n m σ) :
    toEdgeList (decode s) =
      (List.finRange m).map fun r : Fin m ↦
        let p :=
          (nonzeroEntriesEquiv s.outMat.val).symm ⟨r.val, by rw [s.outMat.norm_eq]; exact r.isLt⟩
        (p.1, ⟨bitRank s.inVec.val (r.val + 1), by
          have hr : matRank s.outMat.val p.1.1 p.1.2 = r.val + 1 := by
            have h1 : (nonzeroEntriesEquiv s.outMat.val p).val = r.val :=
              congrArg Fin.val ((nonzeroEntriesEquiv s.outMat.val).apply_symm_apply _)
            rw [nonzeroEntriesEquiv_val] at h1
            have hp := matRank_pos s.outMat.val p.2
            omega
          rw [← hr]; exact (s.bitRank_bounds p.2).2⟩) := by
  set L₁ := toEdgeList (decode s)
  set L₂ : List (Edge n σ) :=
    (List.finRange m).map fun r : Fin m ↦
      let p :=
        (nonzeroEntriesEquiv s.outMat.val).symm ⟨r.val, by rw [s.outMat.norm_eq]; exact r.isLt⟩
      (p.1, ⟨bitRank s.inVec.val (r.val + 1), by
        have hr : matRank s.outMat.val p.1.1 p.1.2 = r.val + 1 := by
          have h1 : (nonzeroEntriesEquiv s.outMat.val p).val = r.val :=
            congrArg Fin.val ((nonzeroEntriesEquiv s.outMat.val).apply_symm_apply _)
          rw [nonzeroEntriesEquiv_val] at h1
          have hp := matRank_pos s.outMat.val p.2
          omega
        rw [← hr]; exact (s.bitRank_bounds p.2).2⟩)
  have hmem_L2 : ∀ e : Edge n σ, e ∈ L₂ ↔ (decode s).δ e.1.1 e.1.2 = some e.2 := by
    intro ⟨⟨u, j⟩, v⟩
    simp only [L₂, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨r, hr_eq⟩
      set p :=
        (nonzeroEntriesEquiv s.outMat.val).symm ⟨r.val, by rw [s.outMat.norm_eq]; exact r.isLt⟩
      have hp_eq : p.1 = (u, j) := congrArg Prod.fst hr_eq
      have hp1 : p.1.1 = u := congrArg Prod.fst hp_eq
      have hp2 : p.1.2 = j := congrArg Prod.snd hp_eq
      have hv_eq : bitRank s.inVec.val (r.val + 1) = v.val :=
        congrArg (fun e : Edge n σ ↦ e.2.val) hr_eq
      have hO : s.outMat.val u j = true := hp1 ▸ hp2 ▸ p.2
      have hrank : matRank s.outMat.val u j = r.val + 1 := by
        have h1 : (nonzeroEntriesEquiv s.outMat.val p).val = r.val :=
          congrArg Fin.val ((nonzeroEntriesEquiv s.outMat.val).apply_symm_apply _)
        rw [nonzeroEntriesEquiv_val] at h1
        have hp := matRank_pos s.outMat.val p.2
        have hmr : matRank s.outMat.val p.1.1 p.1.2 = matRank s.outMat.val u j := by
          rw [hp1, hp2]
        omega
      rw [decode_delta_of_true s hO, Option.some.injEq]
      exact Fin.ext (by simp only [hrank, hv_eq])
    · intro hδ
      by_cases hO : s.outMat.val u j = true
      · rw [decode_delta_of_true s hO, Option.some.injEq] at hδ
        set k := nonzeroEntriesEquiv s.outMat.val ⟨(u, j), hO⟩
        refine ⟨⟨k.val, by have h1 := k.isLt; have h2 := s.outMat.norm_eq; omega⟩, ?_⟩
        have hsym : (nonzeroEntriesEquiv s.outMat.val).symm k = ⟨(u, j), hO⟩ :=
          (nonzeroEntriesEquiv s.outMat.val).symm_apply_apply ⟨(u, j), hO⟩
        have hk_add : k.val + 1 = matRank s.outMat.val u j := by
          have hkval : k.val = matRank s.outMat.val u j - 1 :=
            nonzeroEntriesEquiv_val s.outMat.val ⟨(u, j), hO⟩
          have hp := matRank_pos s.outMat.val hO
          omega
        apply Prod.ext
        · exact congrArg Subtype.val hsym
        · apply Fin.ext
          have hv : bitRank s.inVec.val (matRank s.outMat.val u j) = v.val := congrArg Fin.val hδ
          simpa [hk_add] using hv
      · rw [decode_delta_of_false s (Bool.eq_false_iff.mpr hO)] at hδ
        simp at hδ
  have hkey_inj : ∀ e₁ e₂ : Edge n σ, e₁ ∈ L₁ → e₂ ∈ L₂ →
      (colMajorEquiv n σ e₁.1).val = (colMajorEquiv n σ e₂.1).val → e₁ = e₂ := by
    intro e₁ e₂ h1 h2 hval
    have he12 : e₁.1 = e₂.1 := (colMajorEquiv n σ).injective (Fin.ext hval)
    have hd1 : (decode s).δ e₁.1.1 e₁.1.2 = some e₁.2 := (mem_toEdgeList_iff _ _ _ _).mp h1
    have hd2 : (decode s).δ e₂.1.1 e₂.1.2 = some e₂.2 := (hmem_L2 e₂).mp h2
    rw [he12] at hd1
    rw [hd1] at hd2
    exact Prod.ext he12 (Option.some.inj hd2)
  have hkeys_eq :
      L₁.map (fun e ↦ (colMajorEquiv n σ e.1).val) =
        L₂.map (fun e ↦ (colMajorEquiv n σ e.1).val) := by
    have hp1 : (L₁.map (fun e ↦ (colMajorEquiv n σ e.1).val)).Pairwise (· < ·) := by
      have hflat :
          L₁.map (fun e ↦ (colMajorEquiv n σ e.1).val) =
            (List.finRange σ).flatMap fun j ↦
              ((List.finRange n).filterMap fun u ↦
                ((decode s).δ u j).map fun _ ↦ (colMajorEquiv n σ (u, j)).val) :=
        map_toEdgeList (decode s) (fun e ↦ (colMajorEquiv n σ e.1).val)
      rw [hflat, List.pairwise_flatMap]
      refine ⟨fun j _ ↦ ?_, ?_⟩
      · have hfn : (List.finRange n).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]; intro a b _ _ h; simp [Fin.lt_def, h]
        have hstep : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
            (l.filterMap fun u ↦
              ((decode s).δ u j).map fun _ ↦ (colMajorEquiv n σ (u, j)).val).Pairwise
              (· < ·) := by
          intro l hl
          induction l with
          | nil => simp
          | cons u us ih =>
            rw [List.pairwise_cons] at hl
            cases hδ : (decode s).δ u j with
            | none => simpa [hδ] using ih hl.2
            | some v =>
              simp only [List.filterMap_cons, hδ, Option.map_some, List.pairwise_cons]
              refine ⟨fun x hx ↦ ?_, ih hl.2⟩
              simp only [List.mem_filterMap, Option.map_eq_some_iff] at hx
              rcases hx with ⟨u', hu', _, _, rfl⟩
              exact (colMajorEquiv_lt_iff (u, j) (u', j)).mpr (Or.inr ⟨rfl, hl.1 u' hu'⟩)
        exact hstep (List.finRange n) hfn
      · have hfs : (List.finRange σ).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]; intro a b _ _ h; simp [Fin.lt_def, h]
        refine hfs.imp fun {j₁ j₂} hj x hx y hy ↦ ?_
        simp only [List.mem_filterMap, Option.map_eq_some_iff] at hx hy
        rcases hx with ⟨u₁, _, _, _, rfl⟩
        rcases hy with ⟨u₂, _, _, _, rfl⟩
        exact (colMajorEquiv_lt_iff (u₁, j₁) (u₂, j₂)).mpr (Or.inl hj)
    have hp2 : (L₂.map (fun e ↦ (colMajorEquiv n σ e.1).val)).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have him : i < m := by simpa [L₂] using hi
      have hjm : j < m := by simpa [L₂] using hj
      set pi := (nonzeroEntriesEquiv s.outMat.val).symm ⟨i, by rw [s.outMat.norm_eq]; exact him⟩
      set pj := (nonzeroEntriesEquiv s.outMat.val).symm ⟨j, by rw [s.outMat.norm_eq]; exact hjm⟩
      have hri : matRank s.outMat.val pi.1.1 pi.1.2 = i + 1 := by
        have h1 : (nonzeroEntriesEquiv s.outMat.val pi).val = i :=
          congrArg Fin.val ((nonzeroEntriesEquiv s.outMat.val).apply_symm_apply ⟨i, _⟩)
        rw [nonzeroEntriesEquiv_val] at h1
        have hp := matRank_pos s.outMat.val pi.2
        omega
      have hrj : matRank s.outMat.val pj.1.1 pj.1.2 = j + 1 := by
        have h1 : (nonzeroEntriesEquiv s.outMat.val pj).val = j :=
          congrArg Fin.val ((nonzeroEntriesEquiv s.outMat.val).apply_symm_apply ⟨j, _⟩)
        rw [nonzeroEntriesEquiv_val] at h1
        have hp := matRank_pos s.outMat.val pj.2
        omega
      have hlex : pi.1.2 < pj.1.2 ∨ (pi.1.2 = pj.1.2 ∧ pi.1.1 < pj.1.1) := by
        rcases lt_trichotomy pi.1.2 pj.1.2 with hcol | hcoleq | hcolgt
        · exact Or.inl hcol
        · refine Or.inr ⟨hcoleq, ?_⟩
          rcases lt_trichotomy pi.1.1 pj.1.1 with hu | hueq | hugt
          · exact hu
          · exfalso
            have hpeq : pi = pj := Subtype.ext (Prod.ext hueq hcoleq)
            have : i = j := by rw [← hpeq] at hrj; omega
            omega
          · exfalso
            have hlt_mr := matRank_lt_of_row_lt s.outMat.val (hcoleq ▸ pi.2) hugt
            rw [hcoleq] at hri
            omega
        · exfalso
          have := matRank_lt_of_col_lt s.outMat.val (u₁ := pj.1.1) pi.2 hcolgt
          omega
      simpa [L₂, pi, pj] using (colMajorEquiv_lt_iff pi.1 pj.1).mpr hlex
    refine list_eq_of_pairwise_lt_of_mem_iff hp1 hp2 fun t ↦ ?_
    simp only [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, (hmem_L2 e).mpr ((mem_toEdgeList_iff _ _ _ _).mp he), rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, (mem_toEdgeList_iff _ _ _ _).mpr ((hmem_L2 e).mp he), rfl⟩
  have hlen : L₁.length = L₂.length := by
    have := congrArg List.length hkeys_eq
    simpa using this
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hget := congrArg (fun l : List ℕ ↦ l[i]?) hkeys_eq
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
    Option.map_some, Option.some.injEq] at hget
  exact hkey_inj L₁[i] L₂[i] (List.getElem_mem hi₁) (List.getElem_mem hi₂) hget

/-- Acceptance case of `streamLoopDet`: when `O` has all columns nonempty, Algorithm 5 accepts and
streams the exact edge list `toEdgeList (decode ⟨O', I', _⟩)`. -/
private theorem streamLoopDet_accept_of_valid {n m σ : ℕ}
    (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ)
    {ts is : List ℕ}
    (hts : IsValidSortedSample 0 (n * σ) m ts)
    (his : IsValidSortedSample 0 (m - σ) (n - σ - 1) is)
    (O' : OutMatrix n σ m)
    (hOeq : O'.val = reshape n σ (listToBitVec (n * σ) ts)) :
    let b : Fin (m - σ) → Bool := listToBitVec (m - σ) is
    have hb_norm : bitNorm b = n - σ - 1 := by
      have hv := isValidSortedSample_bitVecToSortedList b
      rw [bitVecToSortedList_listToBitVec his] at hv
      rw [← hv.1, his.1]
    let I' : ValidInVec O' :=
      ⟨⟨fill O' b, by rw [bitNorm_fill, hb_norm]; omega⟩, fill_colStart O' b⟩
    let s : Signature n m σ := ⟨O', I'.inVec, I'.bit_colStart⟩
    (streamLoopDet n m σ ts is 0 0 0 0 [] 0).1 = some (toEdgeList (decode s)) := by
  intro b hb_norm I' s
  have hinv :
      ∀ (k : ℕ) (hk : k ≤ m) (acc : List (Edge n σ)) (steps : ℕ),
        acc.reverse = (toEdgeList (decode s)).take (m - k) →
        (streamLoopDet n m σ (ts.drop (m - k))
          (is.filter (fun x ↦ decide ((m - k) - bitRank (mask O') (m - k) ≤ x)))
          ((m - k) - bitRank (mask O') (m - k)) (bitRank s.inVec.val (m - k))
          (if hr : 0 < m - k then
            ((nonzeroEntriesEquiv O'.val).symm ⟨(m - k) - 1, by rw [O'.norm_eq]; omega⟩).1.2.val + 1
          else 0)
          (if hr : 0 < m - k then
            ((nonzeroEntriesEquiv O'.val).symm ⟨(m - k) - 1, by rw [O'.norm_eq]; omega⟩).1.2.val + 1
          else 0)
          acc steps).1 = some (toEdgeList (decode s)) := by
    intro k
    induction k with
    | zero =>
      intro _ acc steps hacc
      simp only [Nat.sub_zero] at hacc ⊢
      have hdrop : ts.drop m = [] := List.drop_eq_nil_of_le (by rw [hts.1])
      rw [hdrop]
      simp only [streamLoopDet]
      have hcol_eq :
          (if hr0 : 0 < m then
            ((nonzeroEntriesEquiv O'.val).symm ⟨m - 1, by rw [O'.norm_eq]; omega⟩).1.2.val + 1
          else 0) = σ := by
        by_cases hσ0 : σ = 0
        · subst hσ0
          have hm0 : m = 0 := by omega
          simp [hm0]
        · have hσ_pos : 0 < σ := Nat.pos_of_ne_zero hσ0
          have hm_pos : 0 < m := by omega
          simp only [hm_pos, ↓reduceDIte]
          set plast := (nonzeroEntriesEquiv O'.val).symm ⟨m - 1, by rw [O'.norm_eq]; omega⟩
          have hrlast : matRank O'.val plast.1.1 plast.1.2 = m := by
            have h1 : (nonzeroEntriesEquiv O'.val plast).val = m - 1 :=
              congrArg Fin.val ((nonzeroEntriesEquiv O'.val).apply_symm_apply _)
            rw [nonzeroEntriesEquiv_val] at h1
            have hp := matRank_pos O'.val plast.2
            omega
          have hge : σ - 1 ≤ plast.1.2.val := by
            by_contra hlt
            have hcol_lt : plast.1.2 < ⟨σ - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp only; omega)
            rcases (colNorm_pos_iff O'.val ⟨σ - 1, by omega⟩).mp
              (O'.colNorm_pos ⟨σ - 1, by omega⟩) with ⟨u', hu'⟩
            have hlt_mr := matRank_lt_of_col_lt O'.val (u₁ := plast.1.1) hu' hcol_lt
            have hle_m := matRank_le_matNorm O'.val u' ⟨σ - 1, by omega⟩
            rw [O'.norm_eq] at hle_m
            omega
          have hle : plast.1.2.val < σ := plast.1.2.isLt
          omega
      rw [ite_eq_left hcol_eq, hacc]
      have hlen : (toEdgeList (decode s)).length = m := by
        rw [toEdgeList_decode_eq]; simp
      rw [List.take_of_length_le (le_of_eq hlen)]
    | succ k ih =>
      intro hk acc steps hacc
      set r := m - (k + 1)
      have hr_lt : r < m := by omega
      have hr_succ : m - k = r + 1 := by omega
      have hdrop : ts.drop r = ts[r]'(by rw [hts.1]; exact hr_lt) :: ts.drop (r + 1) :=
        List.drop_eq_getElem_cons (by rw [hts.1]; exact hr_lt)
      rw [hdrop]
      set pr := (nonzeroEntriesEquiv O'.val).symm ⟨r, by rw [O'.norm_eq]; exact hr_lt⟩
      have ht_eq : ts[r]'(by rw [hts.1]; exact hr_lt) = (colMajorEquiv n σ pr.1).val :=
        nonzeroEntries_entry_eq O' hts hOeq ⟨r, hr_lt⟩
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ pr.1.1)
      have hu_eq : ts[r]'(by rw [hts.1]; exact hr_lt) % n = pr.1.1.val := by
        rw [ht_eq]
        change (pr.1.2.val * n + pr.1.1.val) % n = pr.1.1.val
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt pr.1.1.isLt]
      have hj_eq : ts[r]'(by rw [hts.1]; exact hr_lt) / n = pr.1.2.val := by
        rw [ht_eq]
        change (pr.1.2.val * n + pr.1.1.val) / n = pr.1.2.val
        rw [Nat.mul_comm pr.1.2.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt pr.1.1.isLt,
          add_zero]
      have hrank_r : matRank O'.val pr.1.1 pr.1.2 = r + 1 := by
        have h1 : (nonzeroEntriesEquiv O'.val pr).val = r :=
          congrArg Fin.val ((nonzeroEntriesEquiv O'.val).apply_symm_apply _)
        rw [nonzeroEntriesEquiv_val] at h1
        have hp := matRank_pos O'.val pr.2
        omega
      set prevCol :=
        if hr0 : 0 < r then
          ((nonzeroEntriesEquiv O'.val).symm ⟨r - 1, by rw [O'.norm_eq]; omega⟩).1.2.val + 1
        else 0
      have hprev_cases :
          (mask O' ⟨r, hr_lt⟩ = true ∧ pr.1.2.val + 1 = prevCol + 1) ∨
          (mask O' ⟨r, hr_lt⟩ = false ∧ pr.1.2.val + 1 = prevCol) := by
        by_cases hmask : mask O' ⟨r, hr_lt⟩ = true
        · left
          refine ⟨hmask, ?_⟩
          rcases (mask_eq_true_iff O' ⟨r, hr_lt⟩).mp hmask with ⟨j₀, hj₀⟩
          have hr_col : r = colPrefixSum O'.val j₀ := congrArg Fin.val hj₀.symm
          have hj_eq_j0 : pr.1.2 = j₀ := by
            rcases lt_trichotomy pr.1.2 j₀ with hlt | heq | hgt
            · have hle := matRank_le_colPrefixSum_add O'.val pr.1.1 pr.1.2
              have hle2 := colPrefixSum_add_colNorm_le_of_lt O'.val hlt
              omega
            · exact heq
            · have hlt1 := colPrefixSum_lt_matRank O'.val pr.2
              have hle2 := colPrefixSum_add_colNorm_le_of_lt O'.val hgt
              have hpos := O'.colNorm_pos j₀
              omega
          subst hj_eq_j0
          by_cases hr0 : 0 < r
          · simp only [prevCol, hr0, ↓reduceDIte]
            have hσ_pos : 0 < σ := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ pr.1.2)
            have hj_pos : 0 < pr.1.2.val := by
              by_contra h0
              have hj0' : pr.1.2 = ⟨0, hσ_pos⟩ := Fin.ext (by dsimp only; omega)
              rw [hj0', colPrefixSum_zero] at hr_col
              omega
            set pprev := (nonzeroEntriesEquiv O'.val).symm ⟨r - 1, by rw [O'.norm_eq]; omega⟩
            have hrprev : matRank O'.val pprev.1.1 pprev.1.2 = r := by
              have h1 : (nonzeroEntriesEquiv O'.val pprev).val = r - 1 :=
                congrArg Fin.val ((nonzeroEntriesEquiv O'.val).apply_symm_apply _)
              rw [nonzeroEntriesEquiv_val] at h1
              have hp := matRank_pos O'.val pprev.2
              omega
            have hprev_lt : pprev.1.2.val < pr.1.2.val := by
              by_contra hge
              have hle_col : pr.1.2 ≤ pprev.1.2 := Fin.le_def.mpr (by omega)
              rcases eq_or_lt_of_le hle_col with heq | hlt
              · have hlt_m := colPrefixSum_lt_matRank O'.val pprev.2
                have hcs_eq : colPrefixSum O'.val pprev.1.2 = colPrefixSum O'.val pr.1.2 :=
                  congrArg _ heq.symm
                omega
              · have := colPrefixSum_lt_matRank O'.val pprev.2
                have := colPrefixSum_add_colNorm_le_of_lt O'.val hlt
                omega
            have hprev_ge : pr.1.2.val - 1 ≤ pprev.1.2.val := by
              by_contra hlt
              have hj1_lt : pr.1.2.val - 1 < σ := by have := pr.1.2.isLt; omega
              let cprev : Fin σ := ⟨pr.1.2.val - 1, hj1_lt⟩
              have hcol_lt : pprev.1.2 < cprev := Fin.lt_def.mpr (by dsimp only [cprev]; omega)
              rcases (colNorm_pos_iff O'.val cprev).mp (O'.colNorm_pos cprev) with ⟨u', hu'⟩
              have hlt1 := matRank_lt_of_col_lt O'.val (u₁ := pprev.1.1) hu' hcol_lt
              have hle2 := matRank_le_colPrefixSum_add O'.val u' cprev
              have hle3 := colPrefixSum_add_colNorm_le_of_lt O'.val
                (show cprev < pr.1.2 from Fin.lt_def.mpr (by dsimp only [cprev]; omega))
              omega
            omega
          · have hr_zero : r = 0 := by omega
            simp only [prevCol, hr0, ↓reduceDIte]
            have hσ_pos : 0 < σ := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ pr.1.2)
            have hj_zero : pr.1.2.val = 0 := by
              by_contra hnz
              have h0lt : (⟨0, hσ_pos⟩ : Fin σ) < pr.1.2 :=
                Fin.lt_def.mpr (by dsimp only; omega)
              have hpos := O'.colNorm_pos ⟨0, hσ_pos⟩
              have hle := colPrefixSum_add_colNorm_le_of_lt O'.val h0lt
              omega
            omega
        · right
          have hmf : mask O' ⟨r, hr_lt⟩ = false := Bool.eq_false_iff.mpr hmask
          refine ⟨hmf, ?_⟩
          have hr_gt_cs : colPrefixSum O'.val pr.1.2 < r := by
            have hle := colPrefixSum_lt_matRank O'.val pr.2
            have hne : r ≠ colPrefixSum O'.val pr.1.2 := fun heq ↦
              hmask ((mask_eq_true_iff O' ⟨r, hr_lt⟩).mpr ⟨pr.1.2, Fin.ext heq.symm⟩)
            omega
          have hr0 : 0 < r := by omega
          simp only [prevCol, hr0, ↓reduceDIte]
          set pprev := (nonzeroEntriesEquiv O'.val).symm ⟨r - 1, by rw [O'.norm_eq]; omega⟩
          have hrprev : matRank O'.val pprev.1.1 pprev.1.2 = r := by
            have h1 : (nonzeroEntriesEquiv O'.val pprev).val = r - 1 :=
              congrArg Fin.val ((nonzeroEntriesEquiv O'.val).apply_symm_apply _)
            rw [nonzeroEntriesEquiv_val] at h1
            have hp := matRank_pos O'.val pprev.2
            omega
          have hcol_eq : pprev.1.2 = pr.1.2 := by
            rcases lt_trichotomy pprev.1.2 pr.1.2 with hlt | heq | hgt
            · have hle1 := matRank_le_colPrefixSum_add O'.val pprev.1.1 pprev.1.2
              have hle2 := colPrefixSum_add_colNorm_le_of_lt O'.val hlt
              omega
            · exact heq
            · have hlt1 := colPrefixSum_lt_matRank O'.val pprev.2
              have hle2 := colPrefixSum_add_colNorm_le_of_lt O'.val hgt
              have hle3 := matRank_le_colPrefixSum_add O'.val pr.1.1 pr.1.2
              omega
          rw [hcol_eq]
      have hbr_bounds := s.bitRank_bounds pr.2
      rw [hrank_r] at hbr_bounds
      have htake_next :
          ∀ (hb : pr.1.1.val < n ∧ pr.1.2.val + 1 - 1 < σ ∧ bitRank s.inVec.val (r + 1) < n),
            ((((⟨pr.1.1.val, hb.1⟩, ⟨pr.1.2.val + 1 - 1, hb.2.1⟩),
                ⟨bitRank s.inVec.val (r + 1), hb.2.2⟩) : Edge n σ) :: acc).reverse =
              (toEdgeList (decode s)).take (r + 1) := by
        intro hb
        have hlen_el : (toEdgeList (decode s)).length = m := by
          rw [toEdgeList_decode_eq]; simp
        rw [List.reverse_cons, hacc,
          List.take_succ_eq_append_getElem (by rw [hlen_el]; exact hr_lt)]
        congr 1
        simp only [List.cons.injEq, and_true]
        have hget :
            (toEdgeList (decode s))[r]'(by rw [hlen_el]; exact hr_lt) =
              (pr.1, ⟨bitRank s.inVec.val (r + 1), hbr_bounds.2⟩) := by
          simp only [toEdgeList_decode_eq, List.getElem_map, List.getElem_finRange]
          rfl
        rw [hget]
        apply Prod.ext
        · exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
        · exact Fin.ext rfl
      have hr_def : m - (k + 1) = r := rfl
      simp only [streamLoopDet, hu_eq, hj_eq]
      rcases hprev_cases with ⟨hmask_t, hcol_inc⟩ | ⟨hmask_f, hcol_same⟩
      · have hnotgt : ¬ (pr.1.2.val + 1 > prevCol + 1) := by omega
        have hI_true : s.inVec.val ⟨r, hr_lt⟩ = true := fill_of_mask_true O' b hmask_t
        have hdest_next : bitRank s.inVec.val r + 1 = bitRank s.inVec.val (r + 1) := by
          have := bitRank_succ s.inVec.val hr_lt
          simp only [hI_true, ↓reduceIte] at this
          omega
        have hwIdx_next : r - bitRank (mask O') r = r + 1 - bitRank (mask O') (r + 1) := by
          have := bitRank_succ (mask O') hr_lt
          simp only [hmask_t, ↓reduceIte] at this
          have hle := bitRank_le_self (mask O') r
          omega
        have hb : pr.1.1.val < n ∧ pr.1.2.val + 1 - 1 < σ ∧ bitRank s.inVec.val r + 1 < n :=
          ⟨pr.1.1.isLt, by omega, by rw [hdest_next]; exact hbr_bounds.2⟩
        rw [ite_eq_right hnotgt, ite_eq_left hcol_inc, dite_eq_left hb]
        have hih := ih (by omega)
          (((⟨pr.1.1.val, hb.1⟩, ⟨pr.1.2.val + 1 - 1, hb.2.1⟩),
            ⟨bitRank s.inVec.val r + 1, hb.2.2⟩) :: acc)
          (steps + 1)
          (by simpa [hr_succ, hdest_next] using
            htake_next ⟨hb.1, hb.2.1, by rw [← hdest_next]; exact hb.2.2⟩)
        have hnextCol :
            (if hr' : 0 < r + 1 then
              ((nonzeroEntriesEquiv O'.val).symm ⟨r + 1 - 1, by rw [O'.norm_eq]; omega⟩).1.2.val + 1
            else 0) = pr.1.2.val + 1 := by
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, pr]
        simpa only [hr_def, hr_succ, hdest_next, hwIdx_next, hnextCol] using hih
      · have hnotgt : ¬ (pr.1.2.val + 1 > prevCol + 1) := by omega
        have hnoteq : ¬ (pr.1.2.val + 1 = prevCol + 1) := by omega
        have hmask_step : bitRank (mask O') (r + 1) = bitRank (mask O') r := by
          have := bitRank_succ (mask O') hr_lt
          simp only [hmask_f, Bool.false_eq_true, ↓reduceIte, add_zero] at this
          exact this
        have hwIdx_next : r - bitRank (mask O') r + 1 = r + 1 - bitRank (mask O') (r + 1) := by
          have hle := bitRank_le_self (mask O') r
          omega
        set wIdx := r - bitRank (mask O') r
        have hwIdx_eq_wild :
            (wildcardIndexEquiv O' ⟨⟨r, hr_lt⟩, hmask_f⟩).val = wIdx := by
          change r - bitRank (mask O') (r + 1) = r - bitRank (mask O') r
          rw [hmask_step]
        have hhead_iff :
            (is.filter fun x ↦ decide (wIdx ≤ x)).head? = some wIdx ↔ wIdx ∈ is := by
          have hfp : (is.filter fun x ↦ decide (wIdx ≤ x)).Pairwise (· < ·) :=
            his.2.1.filter _
          cases hf : is.filter (fun x ↦ decide (wIdx ≤ x)) with
          | nil =>
            simp only [List.head?_nil, reduceCtorEq, false_iff]
            intro hmem
            have hmem' : wIdx ∈ is.filter (fun x ↦ decide (wIdx ≤ x)) :=
              List.mem_filter.mpr ⟨hmem, by simp⟩
            rw [hf] at hmem'
            simp at hmem'
          | cons a tail =>
            simp only [List.head?_cons, Option.some.injEq]
            constructor
            · rintro rfl
              have hmem : wIdx ∈ is.filter (fun x ↦ decide (wIdx ≤ x)) := by rw [hf]; simp
              exact (List.mem_filter.mp hmem).1
            · intro hmem
              have hmem_f : wIdx ∈ a :: tail := by
                rw [← hf]
                exact List.mem_filter.mpr ⟨hmem, by simp⟩
              have ha_ge : wIdx ≤ a := by
                have hmem_a : a ∈ is.filter (fun x ↦ decide (wIdx ≤ x)) := by rw [hf]; simp
                simpa using (List.mem_filter.mp hmem_a).2
              rw [hf, List.pairwise_cons] at hfp
              simp only [List.mem_cons] at hmem_f
              rcases hmem_f with rfl | htail
              · rfl
              · have := hfp.1 wIdx htail
                omega
        have hI_iff : s.inVec.val ⟨r, hr_lt⟩ = true ↔ wIdx ∈ is := by
          change fill O' b ⟨r, hr_lt⟩ = true ↔ wIdx ∈ is
          rw [fill_of_mask_false O' b hmask_f, listToBitVec_eq_true_iff, hwIdx_eq_wild]
        have hnextCol :
            (if hr' : 0 < r + 1 then
              ((nonzeroEntriesEquiv O'.val).symm ⟨r + 1 - 1, by rw [O'.norm_eq]; omega⟩).1.2.val + 1
            else 0) = pr.1.2.val + 1 := by
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, pr]
        rw [ite_eq_right hnotgt, ite_eq_right hnoteq]
        by_cases hhit : (is.filter fun x ↦ decide (wIdx ≤ x)).head? = some wIdx
        · have hw_mem : wIdx ∈ is := hhead_iff.mp hhit
          have hI_t : s.inVec.val ⟨r, hr_lt⟩ = true := hI_iff.mpr hw_mem
          have hdest_next : bitRank s.inVec.val r + 1 = bitRank s.inVec.val (r + 1) := by
            have := bitRank_succ s.inVec.val hr_lt
            simp only [hI_t, ↓reduceIte] at this
            omega
          have htail_eq :
              (is.filter fun x ↦ decide (wIdx ≤ x)).tail =
                is.filter fun x ↦ decide (wIdx + 1 ≤ x) := by
            have hfp : (is.filter fun x ↦ decide (wIdx ≤ x)).Pairwise (· < ·) :=
              his.2.1.filter _
            have hfp2 : (is.filter fun x ↦ decide (wIdx + 1 ≤ x)).Pairwise (· < ·) :=
              his.2.1.filter _
            cases hf : is.filter (fun x ↦ decide (wIdx ≤ x)) with
            | nil => rw [hf] at hhit; simp at hhit
            | cons a tail =>
              rw [hf] at hhit hfp
              simp only [List.head?_cons, Option.some.injEq] at hhit
              subst hhit
              rw [List.pairwise_cons] at hfp
              simp only [List.tail_cons]
              refine list_eq_of_pairwise_lt_of_mem_iff hfp.2 hfp2 fun x ↦ ?_
              simp only [List.mem_filter, decide_eq_true_eq]
              constructor
              · intro hx
                have hx_f : x ∈ is.filter fun x ↦ decide (wIdx ≤ x) := by
                  rw [hf]; exact List.mem_cons_of_mem wIdx hx
                have hgt := hfp.1 x hx
                exact ⟨(List.mem_filter.mp hx_f).1, by omega⟩
              · rintro ⟨hxis, hxge⟩
                have hx_f : x ∈ wIdx :: tail := by
                  rw [← hf]
                  exact List.mem_filter.mpr ⟨hxis, by simp; omega⟩
                simp only [List.mem_cons] at hx_f
                rcases hx_f with rfl | hxt
                · omega
                · exact hxt
          have hb : pr.1.1.val < n ∧ pr.1.2.val + 1 - 1 < σ ∧ bitRank s.inVec.val r + 1 < n :=
            ⟨pr.1.1.isLt, by omega, by rw [hdest_next]; exact hbr_bounds.2⟩
          rw [ite_eq_left hhit, dite_eq_left hb]
          have hih := ih (by omega)
            (((⟨pr.1.1.val, hb.1⟩, ⟨pr.1.2.val + 1 - 1, hb.2.1⟩),
              ⟨bitRank s.inVec.val r + 1, hb.2.2⟩) :: acc)
            (steps + 1)
            (by simpa [hr_succ, hdest_next] using
              htake_next ⟨hb.1, hb.2.1, by rw [← hdest_next]; exact hb.2.2⟩)
          simpa only [hr_def, hr_succ, hdest_next, hwIdx_next, hnextCol, ← hcol_same, htail_eq]
            using hih
        · have hw_nmem : wIdx ∉ is := fun hm ↦ hhit (hhead_iff.mpr hm)
          have hI_f : s.inVec.val ⟨r, hr_lt⟩ = false :=
            Bool.eq_false_iff.mpr fun ht ↦ hw_nmem (hI_iff.mp ht)
          have hdest_next : bitRank s.inVec.val r = bitRank s.inVec.val (r + 1) := by
            have := bitRank_succ s.inVec.val hr_lt
            simp only [hI_f, Bool.false_eq_true, ↓reduceIte, add_zero] at this
            exact this.symm
          have hfilt_eq :
              (is.filter fun x ↦ decide (wIdx ≤ x)) =
                is.filter fun x ↦ decide (wIdx + 1 ≤ x) := by
            refine list_eq_of_pairwise_lt_of_mem_iff (his.2.1.filter _) (his.2.1.filter _)
              fun x ↦ ?_
            simp only [List.mem_filter, decide_eq_true_eq]
            constructor
            · rintro ⟨hxis, hxge⟩
              have hne : x ≠ wIdx := fun h ↦ hw_nmem (h ▸ hxis)
              exact ⟨hxis, by omega⟩
            · rintro ⟨hxis, hxge⟩
              exact ⟨hxis, by omega⟩
          have hb : pr.1.1.val < n ∧ pr.1.2.val + 1 - 1 < σ ∧ bitRank s.inVec.val r < n :=
            ⟨pr.1.1.isLt, by omega, by rw [hdest_next]; exact hbr_bounds.2⟩
          rw [ite_eq_right hhit, dite_eq_left hb]
          have hih := ih (by omega)
            (((⟨pr.1.1.val, hb.1⟩, ⟨pr.1.2.val + 1 - 1, hb.2.1⟩),
              ⟨bitRank s.inVec.val r, hb.2.2⟩) :: acc)
            (steps + 1)
            (by simpa [hr_succ, hdest_next] using
              htake_next ⟨hb.1, hb.2.1, by rw [← hdest_next]; exact hb.2.2⟩)
          simpa only [hr_def, hr_succ, hdest_next, hwIdx_next, hnextCol, ← hcol_same, hfilt_eq]
            using hih
  have hfinal := hinv m (le_refl m) [] 0 (by simp)
  have hfilt0 : is.filter (fun x ↦ decide (0 ≤ x)) = is := by
    simp
  simpa only [Nat.sub_self, List.drop_zero, bitRank_zero, hfilt0, lt_irrefl, ↓reduceDIte] using
    hfinal

/-- Exact output-marginal equivalence: `(streamTrial n m σ).map Prod.fst` has the exact same
distribution as sampling `O ~ sampleOTrial`, then (if accepted) `I ~ sampleI O`, and emitting
`toEdgeList (buildD ⟨O, I⟩)`. -/
theorem streamTrial_fst_eq_basic {n m σ : ℕ}
    (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ) :
    (streamTrial n m σ).map Prod.fst =
      (sampleOTrial n σ m).bind fun
        | none => PMF.pure none
        | some O => (sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
            some (toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩)) := by
  have hI_le : n - σ - 1 ≤ m - σ := by omega
  rw [streamTrial_eq_det hσ hlo hhi, PMF.map_bind]
  have hrhs_eq :
      ((sampleOTrial n σ m).bind fun
        | none => PMF.pure none
        | some O => (sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
            some (toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩))) =
      (seqSampleList (n * σ) m).bind fun ts ↦
        (seqSampleList (m - σ) (n - σ - 1)).map fun is ↦
          let O := reshape n σ (listToBitVec (n * σ) ts)
          if hO : matNorm O = m ∧ ∀ j : Fin σ, 1 ≤ colNorm O j then
            let O' : OutMatrix n σ m := ⟨O, hO.1, hO.2⟩
            let b := listToBitVec (m - σ) is
            if hb : bitNorm b = n - σ - 1 then
              some (toEdgeList (buildD ⟨O', ⟨fill O' b, by rw [bitNorm_fill, hb]; omega⟩,
                fill_colStart O' b⟩))
            else
              some (toEdgeList (buildD ⟨O',
                (Classical.choice (nonempty_validInVec O' hσ hlo)).inVec,
                (Classical.choice (nonempty_validInVec O' hσ hlo)).bit_colStart⟩))
          else none := by
    rw [sampleOTrial_bind, ← seqSampleList_map_listToBitVec hhi, PMF.bind_map]
    congr 1
    funext ts
    dsimp only [Function.comp_def]
    split_ifs with hO
    · rw [sampleI_map, ← seqSampleList_map_listToBitVec hI_le, PMF.map_comp]
      rfl
    · exact (pmf_map_const _ _).symm
  rw [hrhs_eq]
  refine pmf_bind_congr_support (seqSampleList (n * σ) m) _ _ fun ts hts_supp ↦ ?_
  have hts : IsValidSortedSample 0 (n * σ) m ts := by
    by_contra hnot
    exact hts_supp (seqSampleFrom_apply_of_not_valid m 0 (n * σ) hhi ts hnot)
  rw [PMF.map_comp]
  have hO_norm : matNorm (reshape n σ (listToBitVec (n * σ) ts)) = m := by
    rw [matNorm_reshape]
    have hv := isValidSortedSample_bitVecToSortedList (listToBitVec (n * σ) ts)
    rw [bitVecToSortedList_listToBitVec hts] at hv
    rw [← hv.1, hts.1]
  refine pmf_map_congr_support (seqSampleList (m - σ) (n - σ - 1)) _ _ fun is his_supp ↦ ?_
  have his : IsValidSortedSample 0 (m - σ) (n - σ - 1) is := by
    by_contra hnot
    exact his_supp (seqSampleFrom_apply_of_not_valid (n - σ - 1) 0 (m - σ) hI_le is hnot)
  dsimp only [Function.comp_def]
  by_cases hcols : ∀ j : Fin σ, 1 ≤ colNorm (reshape n σ (listToBitVec (n * σ) ts)) j
  · have hOcond : matNorm (reshape n σ (listToBitVec (n * σ) ts)) = m ∧
        ∀ j : Fin σ, 1 ≤ colNorm (reshape n σ (listToBitVec (n * σ) ts)) j := ⟨hO_norm, hcols⟩
    have hb_norm : bitNorm (listToBitVec (m - σ) is) = n - σ - 1 := by
      have hv := isValidSortedSample_bitVecToSortedList (listToBitVec (m - σ) is)
      rw [bitVecToSortedList_listToBitVec his] at hv
      rw [← hv.1, his.1]
    rw [dite_eq_left hOcond, dite_eq_left hb_norm, buildD_eq_decode]
    exact streamLoopDet_accept_of_valid hσ hlo hhi hts his
      ⟨reshape n σ (listToBitVec (n * σ) ts), hO_norm, hcols⟩ rfl
  · have hOnot : ¬ (matNorm (reshape n σ (listToBitVec (n * σ) ts)) = m ∧
        ∀ j : Fin σ, 1 ≤ colNorm (reshape n σ (listToBitVec (n * σ) ts)) j) := fun h ↦ hcols h.2
    rw [dite_eq_right hOnot]
    push Not at hcols
    rcases hcols with ⟨c, hc0⟩
    refine streamLoopDet_reject_of_empty_col n m σ c.val c.isLt ts is 0 0 0 0 [] 0 hts.2.1
      ?_ (fun _ _ ↦ Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    intro t ht hdiv
    have hlt : t < n * σ := by have := (hts.2.2 t ht).2; omega
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      simp [hn0] at hlt
    have hu_lt : t % n < n := Nat.mod_lt t hn
    have hcol_true : reshape n σ (listToBitVec (n * σ) ts) ⟨t % n, hu_lt⟩ c = true := by
      change decide (c.val * n + t % n ∈ ts) = true
      rw [decide_eq_true_eq]
      have heq : c.val * n + t % n = t := by
        rw [← hdiv, Nat.mul_comm]
        exact Nat.div_add_mod t n
      rwa [heq]
    have hpos : 1 ≤ colNorm (reshape n σ (listToBitVec (n * σ) ts)) c :=
      (colNorm_pos_iff _ c).mpr ⟨⟨t % n, hu_lt⟩, hcol_true⟩
    omega

/-- Algorithm 5 has the exact same per-trial rejection probability as Algorithm 2 (`main.tex:617`).
-/
theorem trialRejectProb_streamTrial_eq {n m σ : ℕ}
    (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ) :
    trialRejectProb ((streamTrial n m σ).map Prod.fst) = trialRejectProb (sampleOTrial n σ m) := by
  rw [streamTrial_fst_eq_basic hσ hlo hhi]
  refine trialRejectProb_bind_post (sampleOTrial n σ m) _ rfl fun O ↦ ?_
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun _ ↦ by simp

/-- Algorithm 5 has the exact same per-trial acceptance probability as Algorithm 2. -/
theorem trialAcceptProb_streamTrial_eq {n m σ : ℕ}
    (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ) :
    trialAcceptProb ((streamTrial n m σ).map Prod.fst) = trialAcceptProb (sampleOTrial n σ m) := by
  rw [← one_sub_trialRejectProb, ← one_sub_trialRejectProb,
    trialRejectProb_streamTrial_eq hσ hlo hhi]

/-- Output distribution of Algorithm 5 (`sample_D_constant_space`, `main.tex:700-750`) repeating
`streamTrial` until acceptance, producing a streamed edge list. -/
@[expose]
noncomputable def sampleDConstSpace (n m σ : ℕ)
    (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ) : PMF (List (Edge n σ)) :=
  rejectionDist ((streamTrial n m σ).map Prod.fst) (by
    rw [trialAcceptProb_streamTrial_eq hσ hlo hhi]
    exact trialAcceptProb_sampleOTrial_ne_zero (le_trans hσ hlo) hhi)

/-- **Uniformity of Algorithm 5 (`main.tex:547-549, 606`)**: the constant-space streaming sampler
`sampleDConstSpace` outputs the edge stream of a uniformly distributed WDFA from
`\mathcal{D}_{n, m, \sigma}`. -/
theorem sampleDConstSpace_eq_uniform {n m σ : ℕ}
    (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ) :
    have : Nonempty (WDFA n m σ) := (nonempty_wdfa_iff n m σ).mpr ⟨hσ, hlo, hhi⟩
    sampleDConstSpace n m σ hσ hlo hhi = (uniformOfFintype (WDFA n m σ)).map toEdgeList := by
  have : Nonempty (WDFA n m σ) := (nonempty_wdfa_iff n m σ).mpr ⟨hσ, hlo, hhi⟩
  dsimp only
  rw [← sampleD_eq_uniform hσ hlo hhi]
  ext el
  rw [sampleDConstSpace, rejectionDist_apply, trialAcceptProb_streamTrial_eq hσ hlo hhi,
    streamTrial_fst_eq_basic hσ hlo hhi, sampleD_map]
  rw [PMF.bind_apply, PMF.bind_apply]
  have htsum_none :
      (sampleOTrial n σ m) none * (PMF.pure (none : Option (List (Edge n σ)))) (some el) = 0 := by
    simp
  rw [tsum_eq_add_tsum_ite none, htsum_none, zero_add]
  have hreidx :
      (∑' x : Option (OutMatrix n σ m),
        if x = none then 0
        else sampleOTrial n σ m x *
          (match x with
          | none => PMF.pure none
          | some O => (sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
              some (toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩))) (some el)) =
      ∑' O : OutMatrix n σ m,
        sampleOTrial n σ m (some O) *
          ((sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
            toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩)) el := by
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun a : Function.support (fun O : OutMatrix n σ m ↦
        sampleOTrial n σ m (some O) *
          ((sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
            toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩)) el) ↦ some a.1) ?_ ?_ ?_
    · intro a₁ a₂ h; exact Subtype.ext (Option.some.inj h)
    · intro x hx
      cases x with
      | none => simp at hx
      | some O =>
        simp only [Set.mem_range, Subtype.exists]
        refine ⟨O, ?_, rfl⟩
        simpa [PMF.map_apply] using hx
    · intro a
      simp only [reduceCtorEq, ↓reduceIte]
      congr 1
      simp only [PMF.map_apply, Option.some.injEq]
      congr 1
      funext I
      split_ifs <;> rfl
  have hdec_eq :
      (∑' x : Option (OutMatrix n σ m),
          @ite ℝ≥0∞ (x = none) (Classical.propDecidable (x = none)) 0
            (sampleOTrial n σ m x *
              (match x with
              | none => PMF.pure none
              | some O => (sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
                  some (toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩))) (some el))) =
      ∑' x : Option (OutMatrix n σ m),
          if x = none then 0
          else sampleOTrial n σ m x *
            (match x with
            | none => PMF.pure none
            | some O => (sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
                some (toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩))) (some el) := by
    congr 1
    funext x
    split_ifs <;> rfl
  calc
    (∑' x : Option (OutMatrix n σ m),
        @ite ℝ≥0∞ (x = none) (Classical.propDecidable (x = none)) 0
          (sampleOTrial n σ m x *
            (match x with
            | none => PMF.pure none
            | some O => (sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
                some (toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩))) (some el))) /
      trialAcceptProb (sampleOTrial n σ m)
      = (∑' O : OutMatrix n σ m,
          sampleOTrial n σ m (some O) *
            ((sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
              toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩)) el) /
        trialAcceptProb (sampleOTrial n σ m) := congrArg (· / _) (hdec_eq.trans hreidx)
    _ = ∑' O : OutMatrix n σ m,
          sampleOTrial n σ m (some O) / trialAcceptProb (sampleOTrial n σ m) *
            ((sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
              toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩)) el := by
        rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
        congr 1
        funext O
        rw [div_eq_mul_inv, mul_right_comm]
    _ = ∑' O : OutMatrix n σ m,
          sampleO n σ m (le_trans hσ hlo) hhi O *
            ((sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
              toEdgeList (buildD ⟨O, I.inVec, I.bit_colStart⟩)) el := rfl

end Papers.arxiv_2307_07267
