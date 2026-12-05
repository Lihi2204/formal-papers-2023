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
public import Papers.arxiv_2310_13498.SimulationGame
public import Papers.arxiv_2310_13498.TwoDimParityNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-Time Simulation Arena Construction and `Simulation ∈ NP` (§2.7, §3)

Proves polynomial-time computability of `ParityAutomaton.isWellFormed` and `simToTwoDimParityGame`,
establishing `Simulation ∈ Cslib.Complexity.NP encSimInstance` (§2.7 & §3 of Keya Prakash,
*"Checking History-Determinism is NP-hard for Parity Automata"*, `arXiv:2310.13498`).

## Main results

* `Papers.arxiv_2310_13498.computableInPolyTime_parityAutomaton_isWellFormed`: polynomial-time
  decidability of `ParityAutomaton.isWellFormed`.
* `Papers.arxiv_2310_13498.computableInPolyTime_simToTwoDimParityGame`: polynomial-time
  computability of `simToTwoDimParityGame`.
* `Papers.arxiv_2310_13498.simulation_polyTimeReducible_twoDimParityGameWin`: polynomial-time
  reduction from `Simulation` to `TwoDimParityGameWin`.
* `Papers.arxiv_2310_13498.simulation_mem_NP`: `Simulation ∈ Cslib.Complexity.NP encSimInstance`.
-/

public section

namespace Papers.arxiv_2310_13498

open Turing.MultiTapeTM Cslib.Complexity

private theorem nodup_trans_iff_zipIdx (l : List Transition) :
    (l.map fun t ↦ (t.src, t.sym, t.dst)).Nodup ↔
      l.zipIdx.all (fun p₁ ↦ l.zipIdx.all fun p₂ ↦
        decide (p₁.2 = p₂.2) ||
          !(decide (p₁.1.src = p₂.1.src) && decide (p₁.1.sym = p₂.1.sym) &&
            decide (p₁.1.dst = p₂.1.dst))) = true := by
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hinj p₁ hp₁ p₂ hp₂
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp₂
    simp only [List.length_zipIdx] at hi hj
    simp only [List.getElem_zipIdx, Nat.zero_add]
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      by_contra h
      push Not at h
      have heq : (l.map fun t ↦ (t.src, t.sym, t.dst))[i]'(by simpa using hi) =
          (l.map fun t ↦ (t.src, t.sym, t.dst))[j]'(by simpa using hj) := by
        simp only [List.getElem_map, Prod.mk.injEq]
        exact ⟨h.1.1, h.1.2, h.2⟩
      exact hij (Fin.mk.inj (@hinj ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ heq))
  · intro hall ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, Prod.mk.injEq] at heq
    have hp₁ : (l[i]'hi, i) ∈ l.zipIdx := by
      have hm := List.getElem_mem (l := l.zipIdx) (n := i) (by simpa using hi)
      rwa [List.getElem_zipIdx, Nat.zero_add] at hm
    have hp₂ : (l[j]'hj, j) ∈ l.zipIdx := by
      have hm := List.getElem_mem (l := l.zipIdx) (n := j) (by simpa using hj)
      rwa [List.getElem_zipIdx, Nat.zero_add] at hm
    rcases hall _ hp₁ _ hp₂ with hij | hne
    · exact Fin.ext hij
    · exfalso
      rcases hne with (h1 | h2) | h3
      · exact h1 heq.1
      · exact h2 heq.2.1
      · exact h3 heq.2.2

/-- Replicating `false` `n` times is computable in polynomial time on unary input. -/
theorem computableInPolyTime_replicateFalse :
    ComputableInPolyTime (fun n : ℕ ↦ List.replicate n false) encUnary encBits := by
  have hfold : ComputableInPolyTime
      (fun n : ℕ ↦ (List.replicate n true).foldl (fun acc _ ↦ false :: acc) [])
      encUnary encBits :=
    ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits) (encB := encBits)
      (ComputableInPolyTime.of_eq fun _ ↦ rfl) (ComputableInPolyTime.const [])
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
        (ComputableInPolyTime.fst encBits encBool))
      (B := fun n ↦ n)
      (PolyBounded.of_forall_le 1 1 fun n ↦ by simp [encUnary_apply])
      (fun n i _ ↦ by
        have hlen : ∀ (l : List Bool) (acc : List Bool),
            (l.foldl (fun a _ ↦ false :: a) acc).length = acc.length + l.length := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons _ ls ih => intro acc; rw [List.foldl_cons, ih]; simp; omega
        simp only [encBits_apply, hlen, List.length_nil, Nat.zero_add, List.length_take,
          List.length_replicate]
        exact min_le_right _ _)
  refine hfold.of_enc_eq fun n ↦ ?_
  have haux : ∀ k (acc : List Bool),
      (List.replicate k true).foldl (fun a _ ↦ false :: a) acc = List.replicate k false ++ acc := by
    intro k; induction k with
    | zero => intro acc; rfl
    | succ k ih =>
      intro acc
      simp only [List.replicate_succ, List.foldl_cons, ih]
      have : List.replicate k false ++ false :: acc =
          (List.replicate k false ++ [false]) ++ acc := by simp
      rw [this, ← List.replicate_succ', List.replicate_succ]
  have h0 := haux n []
  simp only [List.append_nil] at h0
  exact congrArg encBits h0.symm

/-- Deciding `ParityAutomaton.isWellFormed` is computable in polynomial time. -/
theorem computableInPolyTime_parityAutomaton_isWellFormed :
    ComputableInPolyTime ParityAutomaton.isWellFormed encParityAutomaton encBool := by
  let f : ParityAutomaton → Bool := fun A ↦
    decide (0 < A.numStates) && decide (0 < A.alphabetSize) &&
      decide (A.init < A.numStates) && decide (A.minPrio ≤ A.maxPrio) &&
      A.trans.all (fun t ↦
        decide (t.src < A.numStates) && decide (t.sym < A.alphabetSize) &&
          decide (t.dst < A.numStates) &&
          decide (A.minPrio ≤ t.prio) && decide (t.prio ≤ A.maxPrio)) &&
      A.trans.zipIdx.all (fun p₁ ↦ A.trans.zipIdx.all fun p₂ ↦
        decide (p₁.2 = p₂.2) ||
          !(decide (p₁.1.src = p₂.1.src) && decide (p₁.1.sym = p₂.1.sym) &&
            decide (p₁.1.dst = p₂.1.dst)))
  have heq : ParityAutomaton.isWellFormed = f := by
    funext A
    apply Bool.eq_iff_iff.mpr
    rw [ParityAutomaton.isWellFormed_eq_true_iff, ParityAutomaton.wellFormed_iff]
    simp only [f, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      nodup_trans_iff_zipIdx, and_assoc]
  rw [heq]
  have hQ : ComputableInPolyTime ParityAutomaton.numStates encParityAutomaton encUnary := by
    fun_prop
  have hA : ComputableInPolyTime ParityAutomaton.alphabetSize encParityAutomaton encUnary := by
    fun_prop
  have hI : ComputableInPolyTime ParityAutomaton.init encParityAutomaton encUnary := by fun_prop
  have hT : ComputableInPolyTime ParityAutomaton.trans encParityAutomaton
      (encList encTransition) := by fun_prop
  have hMn : ComputableInPolyTime ParityAutomaton.minPrio encParityAutomaton encNat := by fun_prop
  have hMx : ComputableInPolyTime ParityAutomaton.maxPrio encParityAutomaton encNat := by fun_prop
  have h1 : ComputableInPolyTime (fun A : ParityAutomaton ↦ decide (0 < A.numStates))
      encParityAutomaton encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun A : ParityAutomaton ↦ decide (0 < A.alphabetSize))
      encParityAutomaton encBool := by fun_prop
  have h3 : ComputableInPolyTime (fun A : ParityAutomaton ↦ decide (A.init < A.numStates))
      encParityAutomaton encBool := by fun_prop
  have h4 : ComputableInPolyTime (fun A : ParityAutomaton ↦ decide (A.minPrio ≤ A.maxPrio))
      encParityAutomaton encBool := ComputableInPolyTime.binary_le' hMn hMx
  have h5 : ComputableInPolyTime (fun A : ParityAutomaton ↦
      A.trans.all fun t ↦
        decide (t.src < A.numStates) && decide (t.sym < A.alphabetSize) &&
          decide (t.dst < A.numStates) &&
          decide (A.minPrio ≤ t.prio) && decide (t.prio ≤ A.maxPrio))
      encParityAutomaton encBool := by
    refine ComputableInPolyTime.allWithInput hT ?_
    have hq := hQ.comp (ComputableInPolyTime.fst encParityAutomaton encTransition)
    have ha := hA.comp (ComputableInPolyTime.fst encParityAutomaton encTransition)
    have hmn := hMn.comp (ComputableInPolyTime.fst encParityAutomaton encTransition)
    have hmx := hMx.comp (ComputableInPolyTime.fst encParityAutomaton encTransition)
    have hs := computableInPolyTime_transition_src
      (ComputableInPolyTime.snd encParityAutomaton encTransition)
    have hsy := computableInPolyTime_transition_sym
      (ComputableInPolyTime.snd encParityAutomaton encTransition)
    have hd := computableInPolyTime_transition_dst
      (ComputableInPolyTime.snd encParityAutomaton encTransition)
    have hp := computableInPolyTime_transition_prio
      (ComputableInPolyTime.snd encParityAutomaton encTransition)
    have hc1 : ComputableInPolyTime
        (fun p : ParityAutomaton × Transition ↦ decide (p.2.src < p.1.numStates))
        (encPair encParityAutomaton encTransition) encBool := by fun_prop
    have hc2 : ComputableInPolyTime
        (fun p : ParityAutomaton × Transition ↦ decide (p.2.sym < p.1.alphabetSize))
        (encPair encParityAutomaton encTransition) encBool := by fun_prop
    have hc3 : ComputableInPolyTime
        (fun p : ParityAutomaton × Transition ↦ decide (p.2.dst < p.1.numStates))
        (encPair encParityAutomaton encTransition) encBool := by fun_prop
    have hc4 : ComputableInPolyTime
        (fun p : ParityAutomaton × Transition ↦ decide (p.1.minPrio ≤ p.2.prio))
        (encPair encParityAutomaton encTransition) encBool :=
      ComputableInPolyTime.binary_le' hmn hp
    have hc5 : ComputableInPolyTime
        (fun p : ParityAutomaton × Transition ↦ decide (p.2.prio ≤ p.1.maxPrio))
        (encPair encParityAutomaton encTransition) encBool :=
      ComputableInPolyTime.binary_le' hp hmx
    fun_prop
  have h6 : ComputableInPolyTime (fun A : ParityAutomaton ↦
      A.trans.zipIdx.all fun p₁ ↦ A.trans.zipIdx.all fun p₂ ↦
        decide (p₁.2 = p₂.2) ||
          !(decide (p₁.1.src = p₂.1.src) && decide (p₁.1.sym = p₂.1.sym) &&
            decide (p₁.1.dst = p₂.1.dst)))
      encParityAutomaton encBool := by
    let encZI := encPair encTransition encUnary
    have hzi : ComputableInPolyTime (fun A : ParityAutomaton ↦ A.trans.zipIdx)
        encParityAutomaton (encList encZI) :=
      (ComputableInPolyTime.zipIdx encTransition).comp hT
    refine ComputableInPolyTime.allWithInput hzi ?_
    refine ComputableInPolyTime.allWithInput
      (hzi.comp (ComputableInPolyTime.fst encParityAutomaton encZI)) ?_
    let encOuter := encPair (encPair encParityAutomaton encZI) encZI
    have hp1 : ComputableInPolyTime
        (fun p : (ParityAutomaton × (Transition × ℕ)) × (Transition × ℕ) ↦ p.1.2)
        encOuter encZI :=
      (ComputableInPolyTime.snd encParityAutomaton encZI).comp
        (ComputableInPolyTime.fst (encPair encParityAutomaton encZI) encZI)
    have hp2 : ComputableInPolyTime
        (fun p : (ParityAutomaton × (Transition × ℕ)) × (Transition × ℕ) ↦ p.2)
        encOuter encZI :=
      ComputableInPolyTime.snd (encPair encParityAutomaton encZI) encZI
    have heq_idx := ComputableInPolyTime.decide_eq' hp1.snd' hp2.snd'
    have heq_src := ComputableInPolyTime.decide_eq'
      (computableInPolyTime_transition_src hp1.fst')
      (computableInPolyTime_transition_src hp2.fst')
    have heq_sym := ComputableInPolyTime.decide_eq'
      (computableInPolyTime_transition_sym hp1.fst')
      (computableInPolyTime_transition_sym hp2.fst')
    have heq_dst := ComputableInPolyTime.decide_eq'
      (computableInPolyTime_transition_dst hp1.fst')
      (computableInPolyTime_transition_dst hp2.fst')
    have hnot : ComputableInPolyTime
        (fun p : (ParityAutomaton × (Transition × ℕ)) × (Transition × ℕ) ↦
          !(decide (p.1.2.1.src = p.2.1.src) && decide (p.1.2.1.sym = p.2.1.sym) &&
            decide (p.1.2.1.dst = p.2.1.dst)))
        encOuter encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (heq_src.prod heq_sym)).prod heq_dst))
    exact ComputableInPolyTime.bool_or.comp (heq_idx.prod hnot)
  fun_prop

/-- Constructing `simToTwoDimParityGame x.sim x.target` is computable in polynomial time. -/
theorem computableInPolyTime_simToTwoDimParityGame :
    ComputableInPolyTime (fun x : SimInstance ↦ simToTwoDimParityGame x.sim x.target)
      encSimInstance encTwoDimParityGame := by
  have hA : ComputableInPolyTime SimInstance.sim encSimInstance encParityAutomaton := by fun_prop
  have hB : ComputableInPolyTime SimInstance.target encSimInstance encParityAutomaton := by fun_prop
  have hN1 : ComputableInPolyTime (fun x : SimInstance ↦ x.target.numStates + 1)
      encSimInstance encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_parityAutomaton_numStates hB)
      (ComputableInPolyTime.const 1)
  have hN2 : ComputableInPolyTime (fun x : SimInstance ↦ x.sim.numStates + 1)
      encSimInstance encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_parityAutomaton_numStates hA)
      (ComputableInPolyTime.const 1)
  have hα : ComputableInPolyTime (fun x : SimInstance ↦ x.sim.alphabetSize)
      encSimInstance encUnary := computableInPolyTime_parityAutomaton_alphabetSize hA
  have hNA : ComputableInPolyTime
      (fun x : SimInstance ↦ (x.target.numStates + 1) * (x.sim.numStates + 1))
      encSimInstance encUnary := ComputableInPolyTime.unary_mul' hN1 hN2
  have hNE : ComputableInPolyTime
      (fun x : SimInstance ↦ (x.target.numStates + 1) * (x.sim.numStates + 1) * x.sim.alphabetSize)
      encSimInstance encUnary := ComputableInPolyTime.unary_mul' hNA hα
  have howner : ComputableInPolyTime (fun x : SimInstance ↦
      List.replicate ((x.target.numStates + 1) * (x.sim.numStates + 1)) false ++
        List.replicate ((x.target.numStates + 1) * (x.sim.numStates + 1) * x.sim.alphabetSize) true)
      encSimInstance encBits :=
    ComputableInPolyTime.bitsAppend (computableInPolyTime_replicateFalse.comp hNA)
      (hNE.of_enc_eq fun _ ↦ rfl)
  have hinit : ComputableInPolyTime
      (fun x : SimInstance ↦ x.target.init * (x.sim.numStates + 1) + x.sim.init)
      encSimInstance encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (computableInPolyTime_parityAutomaton_init hB) hN2)
      (computableInPolyTime_parityAutomaton_init hA)
  have hmax1 : ComputableInPolyTime
      (fun x : SimInstance ↦ if decide (x.target.maxPrio = 0) then 1 else x.target.maxPrio)
      encSimInstance encNat :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' (computableInPolyTime_parityAutomaton_maxPrio hB)
        (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const 1)
      (computableInPolyTime_parityAutomaton_maxPrio hB)
  have hmax2 : ComputableInPolyTime
      (fun x : SimInstance ↦ if decide (x.sim.maxPrio = 0) then 1 else x.sim.maxPrio)
      encSimInstance encNat :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' (computableInPolyTime_parityAutomaton_maxPrio hA)
        (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const 1)
      (computableInPolyTime_parityAutomaton_maxPrio hA)
  have hpad1 : ComputableInPolyTime
      (fun x : SimInstance ↦ if decide (x.target.minPrio = 0) then 0 else 1)
      encSimInstance encNat :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' (computableInPolyTime_parityAutomaton_minPrio hB)
        (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 1)
  have hadamEdges : ComputableInPolyTime (fun x : SimInstance ↦
      (List.range (x.target.numStates + 1)).flatMap fun p ↦
        (List.range (x.sim.numStates + 1)).flatMap fun q ↦
          (List.range x.sim.alphabetSize).flatMap fun a ↦
            let ts := x.target.trans.filter fun t ↦ decide (t.src = p) && decide (t.sym = a)
            if ts.isEmpty then
              [{ src := p * (x.sim.numStates + 1) + q,
                 dst := (x.target.numStates + 1) * (x.sim.numStates + 1) +
                   (x.target.numStates * (x.sim.numStates + 1) + q) * x.sim.alphabetSize + a,
                 prio1 := 1, prio2 := 0 }]
            else
              ts.map fun t ↦
                { src := p * (x.sim.numStates + 1) + q,
                  dst := (x.target.numStates + 1) * (x.sim.numStates + 1) +
                    (t.dst * (x.sim.numStates + 1) + q) * x.sim.alphabetSize + a,
                  prio1 := t.prio, prio2 := 0 })
      encSimInstance (encList encTwoDimEdge) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN1) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hN2.comp (ComputableInPolyTime.fst _ _))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (hα.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
    let enc3 := encPair (encPair (encPair encSimInstance encUnary) encUnary) encUnary
    have hx : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦ s.1.1.1)
        enc3 encSimInstance :=
      ((ComputableInPolyTime.fst encSimInstance encUnary).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
    have hp : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦ s.1.1.2)
        enc3 encUnary :=
      ((ComputableInPolyTime.snd encSimInstance encUnary).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
    have hq : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦ s.1.2)
        enc3 encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have ha : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦ s.2)
        enc3 encUnary := ComputableInPolyTime.snd _ _
    have hts : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦
        s.1.1.1.target.trans.filter fun t ↦ decide (t.src = s.1.1.2) && decide (t.sym = s.2))
        enc3 (encList encTransition) :=
      ComputableInPolyTime.filterWithInput
        (computableInPolyTime_parityAutomaton_trans (hB.comp hx))
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.decide_eq'
              (computableInPolyTime_transition_src (ComputableInPolyTime.snd _ _))
              (hp.comp (ComputableInPolyTime.fst _ _))).prod
            (ComputableInPolyTime.decide_eq'
              (computableInPolyTime_transition_sym (ComputableInPolyTime.snd _ _))
              (ha.comp (ComputableInPolyTime.fst _ _)))))
    have hsrc : ComputableInPolyTime
        (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦ s.1.1.2 * (s.1.1.1.sim.numStates + 1) + s.1.2)
        enc3 encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hp (hN2.comp hx)) hq
    have hsink : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦
        [{ src := s.1.1.2 * (s.1.1.1.sim.numStates + 1) + s.1.2,
           dst := (s.1.1.1.target.numStates + 1) * (s.1.1.1.sim.numStates + 1) +
             (s.1.1.1.target.numStates * (s.1.1.1.sim.numStates + 1) + s.1.2) *
               s.1.1.1.sim.alphabetSize + s.2,
           prio1 := 1, prio2 := 0 }])
        enc3 (encList encTwoDimEdge) := by
      have hdst : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦
          (s.1.1.1.target.numStates + 1) * (s.1.1.1.sim.numStates + 1) +
            (s.1.1.1.target.numStates * (s.1.1.1.sim.numStates + 1) + s.1.2) *
              s.1.1.1.sim.alphabetSize + s.2) enc3 encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (hNA.comp hx)
            (ComputableInPolyTime.unary_mul'
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_mul'
                  (computableInPolyTime_parityAutomaton_numStates (hB.comp hx))
                  (hN2.comp hx)) hq)
              (hα.comp hx))) ha
      exact ComputableInPolyTime.cons'
        (computableInPolyTime_twoDimEdge_mk hsrc hdst
          (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const [])
    have hmap : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦
        (s.1.1.1.target.trans.filter fun t ↦ decide (t.src = s.1.1.2) && decide (t.sym = s.2)).map
          fun t ↦
            { src := s.1.1.2 * (s.1.1.1.sim.numStates + 1) + s.1.2,
              dst := (s.1.1.1.target.numStates + 1) * (s.1.1.1.sim.numStates + 1) +
                (t.dst * (s.1.1.1.sim.numStates + 1) + s.1.2) * s.1.1.1.sim.alphabetSize + s.2,
              prio1 := t.prio, prio2 := 0 })
        enc3 (encList encTwoDimEdge) := by
      refine ComputableInPolyTime.mapWithInput hts ?_
      have h1 := ComputableInPolyTime.fst enc3 encTransition
      have h2 := ComputableInPolyTime.snd enc3 encTransition
      have hdst : ComputableInPolyTime (fun p : (((SimInstance × ℕ) × ℕ) × ℕ) × Transition ↦
          (p.1.1.1.1.target.numStates + 1) * (p.1.1.1.1.sim.numStates + 1) +
            (p.2.dst * (p.1.1.1.1.sim.numStates + 1) + p.1.1.2) *
              p.1.1.1.1.sim.alphabetSize + p.1.2) (encPair enc3 encTransition) encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' ((hNA.comp hx).comp h1)
            (ComputableInPolyTime.unary_mul'
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_mul'
                  (computableInPolyTime_transition_dst h2)
                  ((hN2.comp hx).comp h1))
                (hq.comp h1))
              ((hα.comp hx).comp h1)))
          (ha.comp h1)
      exact computableInPolyTime_twoDimEdge_mk (hsrc.comp h1) hdst
        (computableInPolyTime_transition_prio h2) (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' encTransition).comp hts) hsink hmap
  have heveEdges : ComputableInPolyTime (fun x : SimInstance ↦
      (List.range (x.target.numStates + 1)).flatMap fun p' ↦
        (List.range (x.sim.numStates + 1)).flatMap fun q ↦
          (List.range x.sim.alphabetSize).flatMap fun a ↦
            let ts := x.sim.trans.filter fun t ↦ decide (t.src = q) && decide (t.sym = a)
            if ts.isEmpty then
              [{ src := (x.target.numStates + 1) * (x.sim.numStates + 1) +
                   (p' * (x.sim.numStates + 1) + q) * x.sim.alphabetSize + a,
                 dst := p' * (x.sim.numStates + 1) + x.sim.numStates,
                 prio1 := if decide (x.target.minPrio = 0) then 0 else 1, prio2 := 1 }]
            else
              ts.map fun t ↦
                { src := (x.target.numStates + 1) * (x.sim.numStates + 1) +
                    (p' * (x.sim.numStates + 1) + q) * x.sim.alphabetSize + a,
                  dst := p' * (x.sim.numStates + 1) + t.dst,
                  prio1 := if decide (x.target.minPrio = 0) then 0 else 1, prio2 := t.prio })
      encSimInstance (encList encTwoDimEdge) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN1) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hN2.comp (ComputableInPolyTime.fst _ _))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (hα.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
    let enc3 := encPair (encPair (encPair encSimInstance encUnary) encUnary) encUnary
    have hx : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦ s.1.1.1)
        enc3 encSimInstance :=
      ((ComputableInPolyTime.fst encSimInstance encUnary).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
    have hp : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦ s.1.1.2)
        enc3 encUnary :=
      ((ComputableInPolyTime.snd encSimInstance encUnary).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
    have hq : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦ s.1.2)
        enc3 encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have ha : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦ s.2)
        enc3 encUnary := ComputableInPolyTime.snd _ _
    have hts : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦
        s.1.1.1.sim.trans.filter fun t ↦ decide (t.src = s.1.2) && decide (t.sym = s.2))
        enc3 (encList encTransition) :=
      ComputableInPolyTime.filterWithInput
        (computableInPolyTime_parityAutomaton_trans (hA.comp hx))
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.decide_eq'
              (computableInPolyTime_transition_src (ComputableInPolyTime.snd _ _))
              (hq.comp (ComputableInPolyTime.fst _ _))).prod
            (ComputableInPolyTime.decide_eq'
              (computableInPolyTime_transition_sym (ComputableInPolyTime.snd _ _))
              (ha.comp (ComputableInPolyTime.fst _ _)))))
    have hsrc : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦
        (s.1.1.1.target.numStates + 1) * (s.1.1.1.sim.numStates + 1) +
          (s.1.1.2 * (s.1.1.1.sim.numStates + 1) + s.1.2) * s.1.1.1.sim.alphabetSize + s.2)
        enc3 encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hNA.comp hx)
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' hp (hN2.comp hx)) hq)
            (hα.comp hx))) ha
    have hsink : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦
        [{ src := (s.1.1.1.target.numStates + 1) * (s.1.1.1.sim.numStates + 1) +
             (s.1.1.2 * (s.1.1.1.sim.numStates + 1) + s.1.2) * s.1.1.1.sim.alphabetSize + s.2,
           dst := s.1.1.2 * (s.1.1.1.sim.numStates + 1) + s.1.1.1.sim.numStates,
           prio1 := if decide (s.1.1.1.target.minPrio = 0) then 0 else 1, prio2 := 1 }])
        enc3 (encList encTwoDimEdge) := by
      have hdst : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦
          s.1.1.2 * (s.1.1.1.sim.numStates + 1) + s.1.1.1.sim.numStates) enc3 encUnary :=
        ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hp (hN2.comp hx))
          (computableInPolyTime_parityAutomaton_numStates (hA.comp hx))
      exact ComputableInPolyTime.cons'
        (computableInPolyTime_twoDimEdge_mk hsrc hdst (hpad1.comp hx)
          (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const [])
    have hmap : ComputableInPolyTime (fun s : ((SimInstance × ℕ) × ℕ) × ℕ ↦
        (s.1.1.1.sim.trans.filter fun t ↦ decide (t.src = s.1.2) && decide (t.sym = s.2)).map
          fun t ↦
            { src := (s.1.1.1.target.numStates + 1) * (s.1.1.1.sim.numStates + 1) +
                (s.1.1.2 * (s.1.1.1.sim.numStates + 1) + s.1.2) * s.1.1.1.sim.alphabetSize + s.2,
              dst := s.1.1.2 * (s.1.1.1.sim.numStates + 1) + t.dst,
              prio1 := if decide (s.1.1.1.target.minPrio = 0) then 0 else 1, prio2 := t.prio })
        enc3 (encList encTwoDimEdge) := by
      refine ComputableInPolyTime.mapWithInput hts ?_
      have h1 := ComputableInPolyTime.fst enc3 encTransition
      have h2 := ComputableInPolyTime.snd enc3 encTransition
      have hdst : ComputableInPolyTime (fun p : (((SimInstance × ℕ) × ℕ) × ℕ) × Transition ↦
          p.1.1.1.2 * (p.1.1.1.1.sim.numStates + 1) + p.2.dst)
          (encPair enc3 encTransition) encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (hp.comp h1) ((hN2.comp hx).comp h1))
          (computableInPolyTime_transition_dst h2)
      exact computableInPolyTime_twoDimEdge_mk (hsrc.comp h1) hdst
        ((hpad1.comp hx).comp h1) (computableInPolyTime_transition_prio h2)
    exact ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' encTransition).comp hts) hsink hmap
  have hmk := computableInPolyTime_twoDimParityGame_mk howner hinit
    (ComputableInPolyTime.listAppend' hadamEdges heveEdges) hmax1 hmax2
  exact hmk.of_enc_eq fun x ↦ congrArg encTwoDimParityGame (TwoDimParityGame.ext
    (simToTwoDimParityGame_owner _ _).symm (simToTwoDimParityGame_init _ _).symm
    (simToTwoDimParityGame_edges _ _).symm (simToTwoDimParityGame_maxPrio1_eq _ _).symm
    (simToTwoDimParityGame_maxPrio2_eq _ _).symm)

/-- **Polynomial-time reduction from `Simulation` to `TwoDimParityGameWin` (§2.7, §3).** -/
theorem simulation_polyTimeReducible_twoDimParityGameWin :
    PolyTimeReducible encSimInstance encTwoDimParityGame Simulation TwoDimParityGameWin := by
  let invalid : TwoDimParityGame :=
    { owner := [], init := 0, edges := [], maxPrio1 := 0, maxPrio2 := 0 }
  let f : SimInstance → TwoDimParityGame := fun x ↦
    if x.sim.isWellFormed && x.target.isWellFormed &&
        decide (x.sim.alphabetSize = x.target.alphabetSize) then
      simToTwoDimParityGame x.sim x.target
    else invalid
  refine ⟨f, ?_, ?_⟩
  · have hA : ComputableInPolyTime SimInstance.sim encSimInstance encParityAutomaton := by fun_prop
    have hB : ComputableInPolyTime SimInstance.target encSimInstance encParityAutomaton := by
      fun_prop
    have hcond : ComputableInPolyTime (fun x : SimInstance ↦
        x.sim.isWellFormed && x.target.isWellFormed &&
          decide (x.sim.alphabetSize = x.target.alphabetSize))
        encSimInstance encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
            ((computableInPolyTime_parityAutomaton_isWellFormed.comp hA).prod
              (computableInPolyTime_parityAutomaton_isWellFormed.comp hB))).prod
          (ComputableInPolyTime.decide_eq'
            (computableInPolyTime_parityAutomaton_alphabetSize hA)
            (computableInPolyTime_parityAutomaton_alphabetSize hB)))
    exact ComputableInPolyTime.ite' hcond computableInPolyTime_simToTwoDimParityGame
      (ComputableInPolyTime.const invalid)
  · intro x
    simp only [mem_simulation_iff, mem_twoDimParityGameWin_iff, f]
    by_cases h : x.sim.WellFormed ∧ x.target.WellFormed ∧
        x.sim.alphabetSize = x.target.alphabetSize
    · have hcond : (x.sim.isWellFormed && x.target.isWellFormed &&
          decide (x.sim.alphabetSize = x.target.alphabetSize)) = true := by
        simp [ParityAutomaton.isWellFormed_eq_true_iff, h]
      simp only [hcond, ↓reduceIte]
      constructor
      · rintro ⟨_, _, _, hsim⟩
        exact ⟨simToTwoDimParityGame_wellFormed h.1 h.2.1,
          (simToTwoDimParityGame_eveWins_iff h.1 h.2.1 h.2.2).mpr hsim⟩
      · rintro ⟨_, heve⟩
        exact ⟨h.1, h.2.1, h.2.2,
          (simToTwoDimParityGame_eveWins_iff h.1 h.2.1 h.2.2).mp heve⟩
    · have hcond : (x.sim.isWellFormed && x.target.isWellFormed &&
          decide (x.sim.alphabetSize = x.target.alphabetSize)) = false := by
        cases hc : (x.sim.isWellFormed && x.target.isWellFormed &&
            decide (x.sim.alphabetSize = x.target.alphabetSize)) with
        | false => rfl
        | true =>
          exfalso
          simp only [Bool.and_eq_true, ParityAutomaton.isWellFormed_eq_true_iff,
            decide_eq_true_eq] at hc
          exact h ⟨hc.1.1, hc.1.2, hc.2⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hx; exact absurd ⟨hx.1, hx.2.1, hx.2.2.1⟩ h
      · intro hinv; exact absurd hinv.1.1 (by simp [invalid])

/-- **`Simulation` lies in `NP` (§2.7, §3):** Deciding whether a parity automaton simulates another
lies in `NP`. -/
theorem simulation_mem_NP : Simulation ∈ NP encSimInstance :=
  simulation_polyTimeReducible_twoDimParityGameWin.mem_NP twoDimParityGameWin_mem_NP

end Papers.arxiv_2310_13498
