module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2310_13498.Encodings
public import Papers.arxiv_2310_13498.OneTokenGame
public import Papers.arxiv_2310_13498.SimulationNP
public import Papers.arxiv_2310_13498.TwoDimParityNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-Time Reduction for 1-Token Games and `OneTokenGameWin ∈ NP` (§4.2)

Formalizes the polynomial-time computability of `oneTokenToTwoDimParityGame` and derives
`OneTokenGameWin ∈ Cslib.Complexity.NP encParityAutomaton` (§4.2, `main.tex:477`, Theorem
`thm:HD-is-NP-hard` of Keya Prakash, *"Checking History-Determinism is NP-hard for Parity
Automata"*, `arXiv:2310.13498`).

## Main results

* `Papers.arxiv_2310_13498.computableInPolyTime_oneTokenToTwoDimParityGame`:
  `oneTokenToTwoDimParityGame` is computable in polynomial time.
* `Papers.arxiv_2310_13498.oneTokenGameWin_polyTimeReducible_twoDimParityGameWin`:
  polynomial-time reduction from `OneTokenGameWin` to `TwoDimParityGameWin`.
* `Papers.arxiv_2310_13498.oneTokenGameWin_mem_NP`:
  `OneTokenGameWin ∈ Cslib.Complexity.NP encParityAutomaton`.
-/

public section

namespace Papers.arxiv_2310_13498

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Polynomial-Time Computability and `OneTokenGameWin ∈ NP` -/

/-- `oneTokenToTwoDimParityGame` is computable in polynomial time. -/
theorem computableInPolyTime_oneTokenToTwoDimParityGame :
    ComputableInPolyTime oneTokenToTwoDimParityGame encParityAutomaton encTwoDimParityGame := by
  have hQ : ComputableInPolyTime ParityAutomaton.numStates encParityAutomaton encUnary := by
    fun_prop
  have hα : ComputableInPolyTime ParityAutomaton.alphabetSize encParityAutomaton encUnary := by
    fun_prop
  have hI : ComputableInPolyTime ParityAutomaton.init encParityAutomaton encUnary := by fun_prop
  have hT : ComputableInPolyTime ParityAutomaton.trans encParityAutomaton
      (encList encTransition) := by fun_prop
  have hMx : ComputableInPolyTime ParityAutomaton.maxPrio encParityAutomaton encNat := by fun_prop
  have hN := ComputableInPolyTime.unary_add' hQ (ComputableInPolyTime.const 1)
  have hNN := ComputableInPolyTime.unary_mul' hN hN
  have hM := ComputableInPolyTime.unary_mul' hNN hα
  have h1M := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hM
  have howner : ComputableInPolyTime (fun A : ParityAutomaton ↦
      List.replicate (1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize) false ++
        List.replicate ((A.numStates + 1) * (A.numStates + 1) * A.alphabetSize) true)
      encParityAutomaton encBits :=
    ComputableInPolyTime.bitsAppend (computableInPolyTime_replicateFalse.comp h1M)
      (hM.of_enc_eq fun _ ↦ rfl)
  have hmax : ComputableInPolyTime
      (fun A : ParityAutomaton ↦ if decide (A.maxPrio = 0) then 1 else A.maxPrio)
      encParityAutomaton encNat :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' hMx (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const 1) hMx
  have hstart : ComputableInPolyTime (fun A : ParityAutomaton ↦
      (List.range A.alphabetSize).map fun a ↦
        { src := 0,
          dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
            (A.init * (A.numStates + 1) + A.init) * A.alphabetSize + a,
          prio1 := 0, prio2 := 0 : TwoDimEdge })
      encParityAutomaton (encList encTwoDimEdge) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hα) ?_
    have hA := ComputableInPolyTime.fst encParityAutomaton encUnary
    have ha := ComputableInPolyTime.snd encParityAutomaton encUnary
    have hdst := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (h1M.comp hA)
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (hI.comp hA) (hN.comp hA)) (hI.comp hA))
          (hα.comp hA))) ha
    exact computableInPolyTime_twoDimEdge_mk (ComputableInPolyTime.const 0) hdst
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
  have hadam : ComputableInPolyTime (fun A : ParityAutomaton ↦
      (List.range (A.numStates + 1)).flatMap fun qE' ↦
        (List.range (A.numStates + 1)).flatMap fun qA ↦
          (List.range A.alphabetSize).flatMap fun a ↦
            let ts := A.trans.filter fun t ↦ decide (t.src = qA) && decide (t.sym = a)
            (List.range A.alphabetSize).flatMap fun aNext ↦
              if ts.isEmpty then
                [{ src := 1 + (qE' * (A.numStates + 1) + qA) * A.alphabetSize + a,
                   dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                     (qE' * (A.numStates + 1) + A.numStates) * A.alphabetSize + aNext,
                   prio1 := 1, prio2 := 0 }]
              else
                ts.map fun t ↦
                  { src := 1 + (qE' * (A.numStates + 1) + qA) * A.alphabetSize + a,
                    dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                      (qE' * (A.numStates + 1) + t.dst) * A.alphabetSize + aNext,
                    prio1 := t.prio, prio2 := 0 })
      encParityAutomaton (encList encTwoDimEdge) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hN.comp (ComputableInPolyTime.fst _ _))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (hα.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (hα.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
          (ComputableInPolyTime.fst _ _)))) ?_
    let enc4 := encPair (encPair (encPair (encPair encParityAutomaton encUnary) encUnary) encUnary)
      encUnary
    have hA : ComputableInPolyTime (fun s : (((ParityAutomaton × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.1)
        enc4 encParityAutomaton :=
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
    have hqE' : ComputableInPolyTime (fun s : (((ParityAutomaton × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.2)
        enc4 encUnary :=
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
    have hqA : ComputableInPolyTime (fun s : (((ParityAutomaton × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.2)
        enc4 encUnary :=
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have ha : ComputableInPolyTime (fun s : (((ParityAutomaton × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.2)
        enc4 encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have haNext : ComputableInPolyTime (fun s : (((ParityAutomaton × ℕ) × ℕ) × ℕ) × ℕ ↦ s.2)
        enc4 encUnary := ComputableInPolyTime.snd _ _
    have hts : ComputableInPolyTime (fun s : (((ParityAutomaton × ℕ) × ℕ) × ℕ) × ℕ ↦
        s.1.1.1.1.trans.filter fun t ↦ decide (t.src = s.1.1.2) && decide (t.sym = s.1.2))
        enc4 (encList encTransition) :=
      ComputableInPolyTime.filterWithInput (hT.comp hA)
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.decide_eq'
              (computableInPolyTime_transition_src (ComputableInPolyTime.snd _ _))
              (hqA.comp (ComputableInPolyTime.fst _ _))).prod
            (ComputableInPolyTime.decide_eq'
              (computableInPolyTime_transition_sym (ComputableInPolyTime.snd _ _))
              (ha.comp (ComputableInPolyTime.fst _ _)))))
    have hsrc : ComputableInPolyTime (fun s : (((ParityAutomaton × ℕ) × ℕ) × ℕ) × ℕ ↦
        1 + (s.1.1.1.2 * (s.1.1.1.1.numStates + 1) + s.1.1.2) * s.1.1.1.1.alphabetSize + s.1.2)
        enc4 encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' hqE' (hN.comp hA)) hqA)
            (hα.comp hA))) ha
    have hsink : ComputableInPolyTime (fun s : (((ParityAutomaton × ℕ) × ℕ) × ℕ) × ℕ ↦
        [{ src := 1 + (s.1.1.1.2 * (s.1.1.1.1.numStates + 1) + s.1.1.2) * s.1.1.1.1.alphabetSize +
             s.1.2,
           dst := 1 + (s.1.1.1.1.numStates + 1) * (s.1.1.1.1.numStates + 1) *
             s.1.1.1.1.alphabetSize +
             (s.1.1.1.2 * (s.1.1.1.1.numStates + 1) + s.1.1.1.1.numStates) *
               s.1.1.1.1.alphabetSize + s.2,
           prio1 := 1, prio2 := 0 }]) enc4 (encList encTwoDimEdge) := by
      have hdst := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (h1M.comp hA)
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' hqE' (hN.comp hA)) (hQ.comp hA))
            (hα.comp hA))) haNext
      exact ComputableInPolyTime.cons'
        (computableInPolyTime_twoDimEdge_mk hsrc hdst
          (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const [])
    have hmap : ComputableInPolyTime (fun s : (((ParityAutomaton × ℕ) × ℕ) × ℕ) × ℕ ↦
        (s.1.1.1.1.trans.filter fun t ↦ decide (t.src = s.1.1.2) && decide (t.sym = s.1.2)).map
          fun t ↦
            { src := 1 + (s.1.1.1.2 * (s.1.1.1.1.numStates + 1) + s.1.1.2) *
                s.1.1.1.1.alphabetSize + s.1.2,
              dst := 1 + (s.1.1.1.1.numStates + 1) * (s.1.1.1.1.numStates + 1) *
                s.1.1.1.1.alphabetSize +
                (s.1.1.1.2 * (s.1.1.1.1.numStates + 1) + t.dst) * s.1.1.1.1.alphabetSize + s.2,
              prio1 := t.prio, prio2 := 0 }) enc4 (encList encTwoDimEdge) := by
      refine ComputableInPolyTime.mapWithInput hts ?_
      have h1 := ComputableInPolyTime.fst enc4 encTransition
      have h2 := ComputableInPolyTime.snd enc4 encTransition
      have hdst := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' ((h1M.comp hA).comp h1)
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' (hqE'.comp h1) ((hN.comp hA).comp h1))
              (computableInPolyTime_transition_dst h2))
            ((hα.comp hA).comp h1)))
        (haNext.comp h1)
      exact computableInPolyTime_twoDimEdge_mk (hsrc.comp h1) hdst
        (computableInPolyTime_transition_prio h2) (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' encTransition).comp hts) hsink hmap
  have heve : ComputableInPolyTime (fun A : ParityAutomaton ↦
      (List.range (A.numStates + 1)).flatMap fun qE ↦
        (List.range (A.numStates + 1)).flatMap fun qA ↦
          (List.range A.alphabetSize).flatMap fun a ↦
            let ts := A.trans.filter fun t ↦ decide (t.src = qE) && decide (t.sym = a)
            if ts.isEmpty then
              [{ src := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                   (qE * (A.numStates + 1) + qA) * A.alphabetSize + a,
                 dst := 1 + (A.numStates * (A.numStates + 1) + qA) * A.alphabetSize + a,
                 prio1 := 0, prio2 := 1 }]
            else
              ts.map fun t ↦
                { src := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                    (qE * (A.numStates + 1) + qA) * A.alphabetSize + a,
                  dst := 1 + (t.dst * (A.numStates + 1) + qA) * A.alphabetSize + a,
                  prio1 := 0, prio2 := t.prio })
      encParityAutomaton (encList encTwoDimEdge) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hN.comp (ComputableInPolyTime.fst _ _))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (hα.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
    let enc3 := encPair (encPair (encPair encParityAutomaton encUnary) encUnary) encUnary
    have hA : ComputableInPolyTime (fun s : ((ParityAutomaton × ℕ) × ℕ) × ℕ ↦ s.1.1.1)
        enc3 encParityAutomaton :=
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hqE : ComputableInPolyTime (fun s : ((ParityAutomaton × ℕ) × ℕ) × ℕ ↦ s.1.1.2)
        enc3 encUnary :=
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hqA : ComputableInPolyTime (fun s : ((ParityAutomaton × ℕ) × ℕ) × ℕ ↦ s.1.2)
        enc3 encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have ha : ComputableInPolyTime (fun s : ((ParityAutomaton × ℕ) × ℕ) × ℕ ↦ s.2)
        enc3 encUnary := ComputableInPolyTime.snd _ _
    have hts : ComputableInPolyTime (fun s : ((ParityAutomaton × ℕ) × ℕ) × ℕ ↦
        s.1.1.1.trans.filter fun t ↦ decide (t.src = s.1.1.2) && decide (t.sym = s.2))
        enc3 (encList encTransition) :=
      ComputableInPolyTime.filterWithInput (hT.comp hA)
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.decide_eq'
              (computableInPolyTime_transition_src (ComputableInPolyTime.snd _ _))
              (hqE.comp (ComputableInPolyTime.fst _ _))).prod
            (ComputableInPolyTime.decide_eq'
              (computableInPolyTime_transition_sym (ComputableInPolyTime.snd _ _))
              (ha.comp (ComputableInPolyTime.fst _ _)))))
    have hsrc : ComputableInPolyTime (fun s : ((ParityAutomaton × ℕ) × ℕ) × ℕ ↦
        1 + (s.1.1.1.numStates + 1) * (s.1.1.1.numStates + 1) * s.1.1.1.alphabetSize +
          (s.1.1.2 * (s.1.1.1.numStates + 1) + s.1.2) * s.1.1.1.alphabetSize + s.2)
        enc3 encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (h1M.comp hA)
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' hqE (hN.comp hA)) hqA)
            (hα.comp hA))) ha
    have hsink : ComputableInPolyTime (fun s : ((ParityAutomaton × ℕ) × ℕ) × ℕ ↦
        [{ src := 1 + (s.1.1.1.numStates + 1) * (s.1.1.1.numStates + 1) * s.1.1.1.alphabetSize +
             (s.1.1.2 * (s.1.1.1.numStates + 1) + s.1.2) * s.1.1.1.alphabetSize + s.2,
           dst := 1 + (s.1.1.1.numStates * (s.1.1.1.numStates + 1) + s.1.2) *
             s.1.1.1.alphabetSize + s.2,
           prio1 := 0, prio2 := 1 }]) enc3 (encList encTwoDimEdge) := by
      have hdst := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' (hQ.comp hA) (hN.comp hA)) hqA)
            (hα.comp hA))) ha
      exact ComputableInPolyTime.cons'
        (computableInPolyTime_twoDimEdge_mk hsrc hdst
          (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const [])
    have hmap : ComputableInPolyTime (fun s : ((ParityAutomaton × ℕ) × ℕ) × ℕ ↦
        (s.1.1.1.trans.filter fun t ↦ decide (t.src = s.1.1.2) && decide (t.sym = s.2)).map
          fun t ↦
            { src := 1 + (s.1.1.1.numStates + 1) * (s.1.1.1.numStates + 1) * s.1.1.1.alphabetSize +
                (s.1.1.2 * (s.1.1.1.numStates + 1) + s.1.2) * s.1.1.1.alphabetSize + s.2,
              dst := 1 + (t.dst * (s.1.1.1.numStates + 1) + s.1.2) * s.1.1.1.alphabetSize + s.2,
              prio1 := 0, prio2 := t.prio }) enc3 (encList encTwoDimEdge) := by
      refine ComputableInPolyTime.mapWithInput hts ?_
      have h1 := ComputableInPolyTime.fst enc3 encTransition
      have h2 := ComputableInPolyTime.snd enc3 encTransition
      have hdst := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul'
                (computableInPolyTime_transition_dst h2) ((hN.comp hA).comp h1))
              (hqA.comp h1))
            ((hα.comp hA).comp h1)))
        (ha.comp h1)
      exact computableInPolyTime_twoDimEdge_mk (hsrc.comp h1) hdst
        (ComputableInPolyTime.const 0) (computableInPolyTime_transition_prio h2)
    exact ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' encTransition).comp hts) hsink hmap
  exact (computableInPolyTime_twoDimParityGame_mk howner (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hstart hadam) heve)
    hmax hmax).of_enc_eq fun A ↦ congrArg encTwoDimParityGame
      (TwoDimParityGame.ext (oneTokenToTwoDimParityGame_owner A).symm
        (oneTokenToTwoDimParityGame_init A).symm
        (oneTokenToTwoDimParityGame_edges A).symm
        (oneTokenToTwoDimParityGame_maxPrio1_eq A).symm
        (oneTokenToTwoDimParityGame_maxPrio2_eq A).symm)

/-- Polynomial-time reduction from `OneTokenGameWin` to `TwoDimParityGameWin` (§4.2). -/
theorem oneTokenGameWin_polyTimeReducible_twoDimParityGameWin :
    PolyTimeReducible encParityAutomaton encTwoDimParityGame
      OneTokenGameWin TwoDimParityGameWin := by
  let invalid : TwoDimParityGame :=
    { owner := [], init := 0, edges := [], maxPrio1 := 0, maxPrio2 := 0 }
  let f : ParityAutomaton → TwoDimParityGame := fun A ↦
    if A.isWellFormed then oneTokenToTwoDimParityGame A else invalid
  refine ⟨f, ComputableInPolyTime.ite' computableInPolyTime_parityAutomaton_isWellFormed
    computableInPolyTime_oneTokenToTwoDimParityGame (ComputableInPolyTime.const invalid), ?_⟩
  intro A
  simp only [mem_oneTokenGameWin_iff, mem_twoDimParityGameWin_iff, f]
  by_cases hA : A.WellFormed
  · have hw : A.isWellFormed = true := (ParityAutomaton.isWellFormed_eq_true_iff A).mpr hA
    simp only [hw, ↓reduceIte]
    constructor
    · rintro ⟨_, htok⟩
      exact ⟨oneTokenToTwoDimParityGame_wellFormed hA,
        (oneTokenToTwoDimParityGame_eveWins_iff hA).mpr htok⟩
    · rintro ⟨_, heve⟩
      exact ⟨hA, (oneTokenToTwoDimParityGame_eveWins_iff hA).mp heve⟩
  · have hw : A.isWellFormed = false := by
      cases h : A.isWellFormed with
      | false => rfl
      | true => exact absurd ((ParityAutomaton.isWellFormed_eq_true_iff A).mp h) hA
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; exact absurd h.1 hA
    · intro h; exact absurd h.1.1 (by simp [invalid])

/-- **`OneTokenGameWin` lies in `NP` (§4.2, Theorem `thm:HD-is-NP-hard`).** -/
theorem oneTokenGameWin_mem_NP : OneTokenGameWin ∈ NP encParityAutomaton :=
  oneTokenGameWin_polyTimeReducible_twoDimParityGameWin.mem_NP twoDimParityGameWin_mem_NP

end Papers.arxiv_2310_13498
