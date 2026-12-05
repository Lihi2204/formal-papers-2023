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

public import Papers.arxiv_2310_13498.Defs
public import Papers.arxiv_2310_13498.SimulationGame
import Mathlib.Tactic.Linarith
import Papers.arxiv_2310_13498.TwoDimParityDeterminacy

/-!
# 1-Token Games as Bipartite 2-D Parity Games (§4.2)

Formalizes the reduction from the 1-token game of a parity automaton `A` to a bipartite 2-D parity
game (§4.2, `main.tex:477`, Theorem `thm:HD-is-NP-hard` of Keya Prakash, *"Checking
History-Determinism is NP-hard for Parity Automata"*, `arXiv:2310.13498`).

## Main definitions

* `Papers.arxiv_2310_13498.oneTokenToTwoDimParityGame`: explicit bipartite 2-D parity game
  encoding the 1-token game of `A` by merging Adam's token transition and next letter choice into a
  single Adam turn.

## Main results

* `Papers.arxiv_2310_13498.oneTokenToTwoDimParityGame_wellFormed`: well-formedness.
* `Papers.arxiv_2310_13498.oneTokenToTwoDimParityGame_eveWins_iff`:
  `(oneTokenToTwoDimParityGame A).EveWins ↔ EveWinsTokenGame 1 A`.
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Cslib

/-! ### Bipartite 2-D Parity Game for the 1-Token Game (§4.2) -/

/-- Bipartite 2-D parity game encoding the 1-token game of a parity automaton `A` (§4.2).
Adam vertices are the start vertex `0` and triples `1 + (qE' * N + qA) * α + a`; Eve vertices are
triples `1 + M + (qE * N + qA) * α + a` where `N = A.numStates + 1`, `α = A.alphabetSize`,
`M = N * N * α`. -/
@[expose] def oneTokenToTwoDimParityGame (A : ParityAutomaton) : TwoDimParityGame :=
  let N := A.numStates + 1
  let α := A.alphabetSize
  let M := N * N * α
  let startEdges : List TwoDimEdge :=
    (List.range α).map fun a ↦
      { src := 0, dst := 1 + M + (A.init * N + A.init) * α + a, prio1 := 0, prio2 := 0 }
  let adamEdges : List TwoDimEdge :=
    (List.range N).flatMap fun qE' ↦
      (List.range N).flatMap fun qA ↦
        (List.range α).flatMap fun a ↦
          let ts := A.trans.filter fun t ↦ decide (t.src = qA) && decide (t.sym = a)
          (List.range α).flatMap fun aNext ↦
            if ts.isEmpty then
              [{ src := 1 + (qE' * N + qA) * α + a,
                 dst := 1 + M + (qE' * N + A.numStates) * α + aNext,
                 prio1 := 1, prio2 := 0 }]
            else
              ts.map fun t ↦
                { src := 1 + (qE' * N + qA) * α + a,
                  dst := 1 + M + (qE' * N + t.dst) * α + aNext,
                  prio1 := t.prio, prio2 := 0 }
  let eveEdges : List TwoDimEdge :=
    (List.range N).flatMap fun qE ↦
      (List.range N).flatMap fun qA ↦
        (List.range α).flatMap fun a ↦
          let ts := A.trans.filter fun t ↦ decide (t.src = qE) && decide (t.sym = a)
          if ts.isEmpty then
            [{ src := 1 + M + (qE * N + qA) * α + a,
               dst := 1 + (A.numStates * N + qA) * α + a,
               prio1 := 0, prio2 := 1 }]
          else
            ts.map fun t ↦
              { src := 1 + M + (qE * N + qA) * α + a,
                dst := 1 + (t.dst * N + qA) * α + a,
                prio1 := 0, prio2 := t.prio }
  { owner := List.replicate (1 + M) false ++ List.replicate M true
    init := 0
    edges := startEdges ++ adamEdges ++ eveEdges
    maxPrio1 := if decide (A.maxPrio = 0) then 1 else A.maxPrio
    maxPrio2 := if decide (A.maxPrio = 0) then 1 else A.maxPrio }

/-- Owner vector of `oneTokenToTwoDimParityGame A`. -/
theorem oneTokenToTwoDimParityGame_owner (A : ParityAutomaton) :
    (oneTokenToTwoDimParityGame A).owner =
      List.replicate (1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize) false ++
        List.replicate ((A.numStates + 1) * (A.numStates + 1) * A.alphabetSize) true := rfl

/-- Initial vertex of `oneTokenToTwoDimParityGame A`. -/
theorem oneTokenToTwoDimParityGame_init (A : ParityAutomaton) :
    (oneTokenToTwoDimParityGame A).init = 0 := rfl

/-- Edge list of `oneTokenToTwoDimParityGame A`. -/
theorem oneTokenToTwoDimParityGame_edges (A : ParityAutomaton) :
    (oneTokenToTwoDimParityGame A).edges =
      ((List.range A.alphabetSize).map fun a ↦
        { src := 0,
          dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
            (A.init * (A.numStates + 1) + A.init) * A.alphabetSize + a,
          prio1 := 0, prio2 := 0 : TwoDimEdge }) ++
      ((List.range (A.numStates + 1)).flatMap fun qE' ↦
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
                    prio1 := t.prio, prio2 := 0 }) ++
      ((List.range (A.numStates + 1)).flatMap fun qE ↦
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
                  prio1 := 0, prio2 := t.prio }) := rfl

/-- First-coordinate priority bound of `oneTokenToTwoDimParityGame A`. -/
theorem oneTokenToTwoDimParityGame_maxPrio1_eq (A : ParityAutomaton) :
    (oneTokenToTwoDimParityGame A).maxPrio1 =
      if decide (A.maxPrio = 0) then 1 else A.maxPrio := rfl

/-- Second-coordinate priority bound of `oneTokenToTwoDimParityGame A`. -/
theorem oneTokenToTwoDimParityGame_maxPrio2_eq (A : ParityAutomaton) :
    (oneTokenToTwoDimParityGame A).maxPrio2 =
      if decide (A.maxPrio = 0) then 1 else A.maxPrio := rfl

private theorem otTriple_lt {N α p q a : ℕ} (hp : p < N) (hq : q < N) (ha : a < α) :
    (p * N + q) * α + a < N * N * α := by
  have h1 : p * N + q < N * N := by
    have : (p + 1) * N ≤ N * N := Nat.mul_le_mul_right N hp; nlinarith
  have h2 : (p * N + q + 1) * α ≤ N * N * α := Nat.mul_le_mul_right α h1
  nlinarith

private theorem otTriple_inj {N α p₁ q₁ a₁ p₂ q₂ a₂ : ℕ}
    (hq₁ : q₁ < N) (hq₂ : q₂ < N) (ha₁ : a₁ < α) (ha₂ : a₂ < α)
    (heq : (p₁ * N + q₁) * α + a₁ = (p₂ * N + q₂) * α + a₂) :
    p₁ = p₂ ∧ q₁ = q₂ ∧ a₁ = a₂ := by
  have hdiv : ∀ x y z : ℕ, z < α → (x * α + z) / α = x := fun x y z hz ↦ by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hz, Nat.zero_add]
  have h1 : p₁ * N + q₁ = p₂ * N + q₂ := by
    rw [← hdiv (p₁ * N + q₁) 0 a₁ ha₁, heq, hdiv (p₂ * N + q₂) 0 a₂ ha₂]
  have ha : a₁ = a₂ := by rw [h1] at heq; omega
  have hp : p₁ = p₂ := by
    have d1 : (p₁ * N + q₁) / N = p₁ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq₁, Nat.zero_add]
    have d2 : (p₂ * N + q₂) / N = p₂ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq₂, Nat.zero_add]
    rw [← d1, h1, d2]
  exact ⟨hp, by subst hp; omega, ha⟩

private theorem ot_opt_nat {n : ℕ} {q : Option ℕ} (hq : ∀ k, q = some k → k < n) :
    natToOptState n (optStateToNat n q) = q := by
  cases q with
  | none => simp
  | some k => rw [optStateToNat_some, natToOptState_of_lt (hq k rfl)]

private theorem ot_opt_le {n : ℕ} {q : Option ℕ} (hq : ∀ k, q = some k → k < n) :
    optStateToNat n q ≤ n := by
  cases q with
  | none => exact le_rfl
  | some k => exact Nat.le_of_lt (hq k rfl)

private theorem ot_step_unique {A : ParityAutomaton} (hA : A.WellFormed)
    {q : Option ℕ} {a : ℕ} {s₁ s₂ : A.Step}
    (h1 : s₁.ValidFrom q a) (h2 : s₂.ValidFrom q a)
    (hd : optStateToNat A.numStates s₁.dst = optStateToNat A.numStates s₂.dst) :
    s₁ = s₂ := by
  cases s₁ with
  | sink =>
    cases s₂ with
    | sink => rfl
    | trans j =>
      exfalso
      have hlt := (hA.2.2.2.2.1 (A.trans[j]) (List.getElem_mem j.2)).2.2.1
      simp only [ParityAutomaton.Step.dst_sink, ParityAutomaton.Step.dst_trans,
        optStateToNat_none, optStateToNat_some] at hd
      omega
  | trans i =>
    cases s₂ with
    | sink =>
      exfalso
      have hlt := (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
      simp only [ParityAutomaton.Step.dst_sink, ParityAutomaton.Step.dst_trans,
        optStateToNat_none, optStateToNat_some] at hd
      omega
    | trans j =>
      simp only [ParityAutomaton.Step.dst_trans, optStateToNat_some] at hd
      have hnod := hA.2.2.2.2.2
      have hlen : (A.trans.map fun t ↦ (t.src, t.sym, t.dst)).length = A.trans.length :=
        List.length_map _
      have heq : (A.trans.map fun t ↦ (t.src, t.sym, t.dst))[i.1]'(by rw [hlen]; exact i.2) =
          (A.trans.map fun t ↦ (t.src, t.sym, t.dst))[j.1]'(by rw [hlen]; exact j.2) := by
        simp only [List.getElem_map, Prod.mk.injEq]
        exact ⟨Option.some.inj (h1.1.symm.trans h2.1), h1.2.trans h2.2.symm, hd⟩
      exact congrArg ParityAutomaton.Step.trans (Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp heq))

private theorem ot_owner_getD (A : ParityAutomaton) {v : ℕ}
    (hv : v < (oneTokenToTwoDimParityGame A).owner.length) (d : Bool) :
    (oneTokenToTwoDimParityGame A).owner.getD v d =
      decide (1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize ≤ v) := by
  set M := (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize
  change (List.replicate (1 + M) false ++ List.replicate M true).getD v d = decide (1 + M ≤ v)
  have hlen : (List.replicate (1 + M) false ++ List.replicate M true).length = 1 + M + M := by simp
  have hv' : v < 1 + M + M := by simpa [oneTokenToTwoDimParityGame, M] using hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases hlt : v < 1 + M
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
    simp [show ¬ (1 + M ≤ v) by omega]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    simp [show 1 + M ≤ v by omega]

private theorem ot_mem_edges_iff (A : ParityAutomaton) (hA : A.WellFormed) (e : TwoDimEdge) :
    let N := A.numStates + 1
    let α := A.alphabetSize
    let M := N * N * α
    e ∈ (oneTokenToTwoDimParityGame A).edges ↔
      (∃ a < α, e = { src := 0, dst := 1 + M + (A.init * N + A.init) * α + a,
                      prio1 := 0, prio2 := 0 }) ∨
      (∃ qE' < N, ∃ qA < N, ∃ a < α, ∃ aNext < α, ∃ sA : A.Step,
        sA.ValidFrom (natToOptState A.numStates qA) a ∧
        e = { src := 1 + (qE' * N + qA) * α + a,
              dst := 1 + M + (qE' * N + optStateToNat A.numStates sA.dst) * α + aNext,
              prio1 := sA.prio, prio2 := 0 }) ∨
      (∃ qE < N, ∃ qA < N, ∃ a < α, ∃ sE : A.Step,
        sE.ValidFrom (natToOptState A.numStates qE) a ∧
        e = { src := 1 + M + (qE * N + qA) * α + a,
              dst := 1 + (optStateToNat A.numStates sE.dst * N + qA) * α + a,
              prio1 := 0, prio2 := sE.prio }) := by
  intro N α M
  unfold oneTokenToTwoDimParityGame
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, or_assoc]
  have hstep_list : ∀ (q a : ℕ) (f : Transition → TwoDimEdge) (sinkE : TwoDimEdge),
      (let ts := A.trans.filter fun t ↦ decide (t.src = q) && decide (t.sym = a)
       e ∈ if ts.isEmpty then [sinkE] else ts.map f) ↔
      ∃ s : A.Step, s.ValidFrom (natToOptState A.numStates q) a ∧
        e = match s with | .sink => sinkE | .trans i => f (A.trans[i]) := by
    intro q a f sinkE
    set ts := A.trans.filter fun t ↦ decide (t.src = q) && decide (t.sym = a)
    constructor
    · intro he
      by_cases hemp : ts.isEmpty = true
      · simp only [hemp, ↓reduceIte, List.mem_singleton] at he
        refine ⟨.sink, ?_, he⟩
        by_cases hqlt : q < A.numStates
        · rw [natToOptState_of_lt hqlt, ParityAutomaton.Step.validFrom_some_sink_iff]
          intro t ht ⟨hsrc, hsym⟩
          have hm : t ∈ ts := List.mem_filter.mpr ⟨ht, by simp [hsrc, hsym]⟩
          rw [List.isEmpty_iff] at hemp; simp [hemp] at hm
        · rw [natToOptState_of_not_lt hqlt, ParityAutomaton.Step.validFrom_none_iff]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_map] at he
        obtain ⟨t, ht_ts, rfl⟩ := he
        obtain ⟨ht_mem, ht_pred⟩ := List.mem_filter.mp ht_ts
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_pred
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht_mem
        have hqlt : q < A.numStates := ht_pred.1 ▸ (hA.2.2.2.2.1 _ ht_mem).1
        refine ⟨.trans ⟨i, hi⟩, ?_, rfl⟩
        rw [natToOptState_of_lt hqlt, ParityAutomaton.Step.validFrom_trans_iff]
        exact ⟨congrArg some ht_pred.1.symm, ht_pred.2⟩
    · rintro ⟨s, hval, rfl⟩
      cases s with
      | sink =>
        have hemp : ts.isEmpty = true := by
          rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
          intro t ht
          obtain ⟨ht_mem, ht_pred⟩ := List.mem_filter.mp ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_pred
          have hqlt : q < A.numStates := ht_pred.1 ▸ (hA.2.2.2.2.1 _ ht_mem).1
          rw [natToOptState_of_lt hqlt, ParityAutomaton.Step.validFrom_some_sink_iff] at hval
          exact hval t ht_mem ht_pred
        simp [hemp]
      | trans i =>
        have hqlt : q < A.numStates := by
          by_cases h : q < A.numStates
          · exact h
          · rw [natToOptState_of_not_lt h, ParityAutomaton.Step.validFrom_trans_iff] at hval
            exact nomatch hval.1
        rw [natToOptState_of_lt hqlt, ParityAutomaton.Step.validFrom_trans_iff] at hval
        have hsrc : (A.trans[i]).src = q := (Option.some.inj hval.1).symm
        have hsym : (A.trans[i]).sym = a := hval.2
        have hm : A.trans[i] ∈ ts := List.mem_filter.mpr
          ⟨List.getElem_mem i.2, by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hsrc, hsym⟩⟩
        have hne : ts.isEmpty = false := by
          cases h : ts.isEmpty with
          | false => rfl
          | true => rw [List.isEmpty_iff] at h; simp [h] at hm
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_map]
        exact ⟨A.trans[i], hm, rfl⟩
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨qE', hqE', qA, hqA, a, ha, aNext, haNext, he⟩ |
      ⟨qE, hqE, qA, hqA, a, ha, he⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · right; left
      obtain ⟨sA, hval, heq⟩ := (hstep_list qA a _ _).mp he
      refine ⟨qE', hqE', qA, hqA, a, ha, aNext, haNext, sA, hval, ?_⟩
      cases sA <;> exact heq
    · right; right
      obtain ⟨sE, hval, heq⟩ := (hstep_list qE a _ _).mp he
      refine ⟨qE, hqE, qA, hqA, a, ha, sE, hval, ?_⟩
      cases sE <;> exact heq
  · rintro (⟨a, ha, rfl⟩ | ⟨qE', hqE', qA, hqA, a, ha, aNext, haNext, sA, hval, rfl⟩ |
      ⟨qE, hqE, qA, hqA, a, ha, sE, hval, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · right; left
      refine ⟨qE', hqE', qA, hqA, a, ha, aNext, haNext, (hstep_list qA a _ _).mpr ⟨sA, hval, ?_⟩⟩
      cases sA <;> rfl
    · right; right
      refine ⟨qE, hqE, qA, hqA, a, ha, (hstep_list qE a _ _).mpr ⟨sE, hval, ?_⟩⟩
      cases sE <;> rfl

/-- `oneTokenToTwoDimParityGame A` is well-formed whenever `A` is well-formed. -/
theorem oneTokenToTwoDimParityGame_wellFormed {A : ParityAutomaton} (hA : A.WellFormed) :
    (oneTokenToTwoDimParityGame A).WellFormed := by
  set N := A.numStates + 1
  set α := A.alphabetSize
  set M := N * N * α
  have hlen : (oneTokenToTwoDimParityGame A).owner.length = 1 + M + M := by
    simp [oneTokenToTwoDimParityGame, M, N, α]
  have hmax : (oneTokenToTwoDimParityGame A).maxPrio1 = max A.maxPrio 1 ∧
      (oneTokenToTwoDimParityGame A).maxPrio2 = max A.maxPrio 1 := by
    unfold oneTokenToTwoDimParityGame; dsimp only
    by_cases h0 : A.maxPrio = 0
    · simp [h0]
    · simp [h0]; omega
  have hstep_dst : ∀ s : A.Step, optStateToNat A.numStates s.dst < N := fun s ↦ by
    cases s with
    | sink => simp [N]
    | trans i =>
      have := (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
      simp only [ParityAutomaton.Step.dst_trans, optStateToNat_some, N]; omega
  have hstep_prio : ∀ s : A.Step, s.prio ≤ max A.maxPrio 1 := fun s ↦ by
    cases s with
    | sink => simp
    | trans i => exact le_max_of_le_left (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.2.2
  refine ⟨by rw [hlen]; change 0 < 1 + M + M; omega, ?_, ?_, ?_⟩
  · have h0lt : 0 < (oneTokenToTwoDimParityGame A).owner.length := by rw [hlen]; omega
    change (oneTokenToTwoDimParityGame A).owner.getD 0 true = false
    rw [ot_owner_getD A h0lt true]
    change decide (1 + M ≤ 0) = false; simp
  · intro e he
    rcases (ot_mem_edges_iff A hA e).mp he with ⟨a, ha, rfl⟩ |
      ⟨qE', hqE', qA, hqA, a, ha, aNext, haNext, sA, _, rfl⟩ |
      ⟨qE, hqE, qA, hqA, a, ha, sE, _, rfl⟩
    · have hdst_t : (A.init * N + A.init) * α + a < M :=
        otTriple_lt (by have := hA.2.2.1; omega) (by have := hA.2.2.1; omega) ha
      have h0len : 0 < (oneTokenToTwoDimParityGame A).owner.length := by rw [hlen]; omega
      have hdlen : 1 + M + (A.init * N + A.init) * α + a <
          (oneTokenToTwoDimParityGame A).owner.length := by rw [hlen]; omega
      refine ⟨h0len, hdlen, ?_, Nat.zero_le _, Nat.zero_le _⟩
      dsimp only
      rw [ot_owner_getD A h0len false, ot_owner_getD A hdlen false]
      change decide (1 + M ≤ 0) ≠ decide (1 + M ≤ 1 + M + (A.init * N + A.init) * α + a)
      simp [show 1 + M ≤ 1 + M + (A.init * N + A.init) * α + a by omega]
    · have hsrc_t : (qE' * N + qA) * α + a < M := otTriple_lt hqE' hqA ha
      have hdst_t : (qE' * N + optStateToNat A.numStates sA.dst) * α + aNext < M :=
        otTriple_lt hqE' (hstep_dst sA) haNext
      have hslen : 1 + (qE' * N + qA) * α + a < (oneTokenToTwoDimParityGame A).owner.length := by
        rw [hlen]; omega
      have hdlen : 1 + M + (qE' * N + optStateToNat A.numStates sA.dst) * α + aNext <
          (oneTokenToTwoDimParityGame A).owner.length := by rw [hlen]; omega
      refine ⟨hslen, hdlen, ?_, hmax.1 ▸ hstep_prio sA, Nat.zero_le _⟩
      dsimp only
      rw [ot_owner_getD A hslen false, ot_owner_getD A hdlen false]
      change decide (1 + M ≤ 1 + (qE' * N + qA) * α + a) ≠
        decide (1 + M ≤ 1 + M + (qE' * N + optStateToNat A.numStates sA.dst) * α + aNext)
      simp [show ¬ (1 + M ≤ 1 + (qE' * N + qA) * α + a) by omega,
        show 1 + M ≤ 1 + M + (qE' * N + optStateToNat A.numStates sA.dst) * α + aNext by omega]
    · have hsrc_t : (qE * N + qA) * α + a < M := otTriple_lt hqE hqA ha
      have hdst_t : (optStateToNat A.numStates sE.dst * N + qA) * α + a < M :=
        otTriple_lt (hstep_dst sE) hqA ha
      have hslen : 1 + M + (qE * N + qA) * α + a <
          (oneTokenToTwoDimParityGame A).owner.length := by rw [hlen]; omega
      have hdlen : 1 + (optStateToNat A.numStates sE.dst * N + qA) * α + a <
          (oneTokenToTwoDimParityGame A).owner.length := by rw [hlen]; omega
      refine ⟨hslen, hdlen, ?_, Nat.zero_le _, hmax.2 ▸ hstep_prio sE⟩
      dsimp only
      rw [ot_owner_getD A hslen false, ot_owner_getD A hdlen false]
      change decide (1 + M ≤ 1 + M + (qE * N + qA) * α + a) ≠
        decide (1 + M ≤ 1 + (optStateToNat A.numStates sE.dst * N + qA) * α + a)
      simp [show 1 + M ≤ 1 + M + (qE * N + qA) * α + a by omega,
        show ¬ (1 + M ≤ 1 + (optStateToNat A.numStates sE.dst * N + qA) * α + a) by omega]
  · intro v hv
    rw [hlen] at hv
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨_, (ot_mem_edges_iff A hA _).mpr (Or.inl ⟨0, hA.2.1, rfl⟩), rfl⟩
    · by_cases hlt : v < 1 + M
      · set u := v - 1
        have hu : u < M := by omega
        set a := u % α
        set pq := u / α
        have ha : a < α := Nat.mod_lt u hA.2.1
        have hpq : pq < N * N := Nat.div_lt_of_lt_mul (by change u < N * N * α at hu; linarith)
        set qE' := pq / N
        set qA := pq % N
        have hqE' : qE' < N := Nat.div_lt_of_lt_mul (by linarith)
        have hqA : qA < N := Nat.mod_lt pq (by omega)
        have hv_eq : 1 + (qE' * N + qA) * α + a = v := by
          have h1 : qE' * N + qA = pq := by rw [Nat.mul_comm]; exact Nat.div_add_mod pq N
          have h2 : pq * α + a = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod u α
          rw [h1, Nat.add_assoc, h2]; omega
        obtain ⟨sA, hsA⟩ := ParityAutomaton.Step.exists_validFrom A (natToOptState A.numStates qA) a
        exact ⟨_, (ot_mem_edges_iff A hA _).mpr
          (Or.inr (Or.inl ⟨qE', hqE', qA, hqA, a, ha, 0, hA.2.1, sA, hsA, rfl⟩)), hv_eq⟩
      · set u := v - (1 + M)
        have hu : u < M := by omega
        set a := u % α
        set pq := u / α
        have ha : a < α := Nat.mod_lt u hA.2.1
        have hpq : pq < N * N := Nat.div_lt_of_lt_mul (by change u < N * N * α at hu; linarith)
        set qE := pq / N
        set qA := pq % N
        have hqE : qE < N := Nat.div_lt_of_lt_mul (by linarith)
        have hqA : qA < N := Nat.mod_lt pq (by omega)
        have hv_eq : 1 + M + (qE * N + qA) * α + a = v := by
          have h1 : qE * N + qA = pq := by rw [Nat.mul_comm]; exact Nat.div_add_mod pq N
          have h2 : pq * α + a = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod u α
          rw [h1, Nat.add_assoc, h2]; omega
        obtain ⟨sE, hsE⟩ := ParityAutomaton.Step.exists_validFrom A (natToOptState A.numStates qE) a
        exact ⟨_, (ot_mem_edges_iff A hA _).mpr
          (Or.inr (Or.inr ⟨qE, hqE, qA, hqA, a, ha, sE, hsE, rfl⟩)), hv_eq⟩

/-! ### Exact Game Equivalence (`EveWins ↔ EveWinsTokenGame 1`) -/

private theorem ot_getElem_fin_congr {α : Type*} {l : List α} {i j : Fin l.length} (h : i = j) :
    l[i] = l[j] := by subst h; rfl

private theorem ot_satisfiesParity_evenOdd {p q : ℕ → ℕ} {d : ℕ}
    (hp : ∀ n, p n ≤ d)
    (hmatch : (∀ n, q (2 * n) = 0 ∧ q (2 * n + 1) = p n) ∨
      (q 0 = 0 ∧ ∀ n, q (2 * n + 1) = 0 ∧ q (2 * n + 2) = p n)) :
    SatisfiesParity q ↔ SatisfiesParity p := by
  have hzero : ∀ (r : ℕ → ℕ), (∀ n, r (2 * n) = 0 ∧ r (2 * n + 1) = p n) →
      (SatisfiesParity r ↔ SatisfiesParity p) := by
    intro r hr
    have hr_bdd : ∀ k, r k ≤ d := fun k ↦ by
      by_cases hev : k % 2 = 0
      · rw [show k = 2 * (k / 2) by omega, (hr (k / 2)).1]; exact Nat.zero_le _
      · rw [show k = 2 * (k / 2) + 1 by omega, (hr (k / 2)).2]; exact hp _
    refine satisfiesParity_of_infOcc_pad hp hr_bdd (fun _ ↦ Nat.zero_le _) ?_ ?_
    · intro m hmf; rw [frequently_atTop] at hmf ⊢; intro K
      obtain ⟨n, hn, hpn⟩ := hmf K; exact ⟨2 * n + 1, by omega, by rw [(hr n).2]; exact hpn⟩
    · intro m hmf; by_cases hm : m = 0
      · exact Or.inr hm
      · left; rw [frequently_atTop] at hmf ⊢; intro K
        obtain ⟨k, hk, hrk⟩ := hmf (2 * K + 1)
        by_cases hev : k % 2 = 0
        · exfalso; have := (hr (k / 2)).1; rw [show 2 * (k / 2) = k by omega] at this; omega
        · refine ⟨k / 2, by omega, ?_⟩
          have := (hr (k / 2)).2; rw [show 2 * (k / 2) + 1 = k by omega] at this; omega
  rcases hmatch with h | ⟨_, h⟩
  · exact hzero q h
  · rw [← satisfiesParity_shift q 1]
    exact hzero (fun n ↦ q (n + 1)) fun n ↦ ⟨(h n).1, (h n).2⟩

private theorem oneToken_eveWins_mp {A : ParityAutomaton} {G : TwoDimParityGame}
    (hA : A.WellFormed) (hwf : G.WellFormed)
    (hlen : G.owner.length = 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
      (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize)
    (hinit : G.init = 0)
    (hown : ∀ v < G.owner.length, ∀ d,
      G.owner.getD v d = decide (1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize ≤ v))
    (hmem_eve : ∀ e ∈ G.edges, 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize ≤ e.src →
      ∃ qE < A.numStates + 1, ∃ qA < A.numStates + 1, ∃ a < A.alphabetSize, ∃ sE : A.Step,
        sE.ValidFrom (natToOptState A.numStates qE) a ∧
        e = { src := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                (qE * (A.numStates + 1) + qA) * A.alphabetSize + a,
              dst := 1 + (optStateToNat A.numStates sE.dst * (A.numStates + 1) + qA) *
                A.alphabetSize + a,
              prio1 := 0, prio2 := sE.prio })
    (hex_start : ∀ a < A.alphabetSize, ∃ idx : Fin G.edges.length,
      G.edges[idx] = { src := 0,
                       dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                         (A.init * (A.numStates + 1) + A.init) * A.alphabetSize + a,
                       prio1 := 0, prio2 := 0 })
    (hex_adam : ∀ qE' < A.numStates + 1, ∀ qA < A.numStates + 1, ∀ a < A.alphabetSize,
      ∀ aNext < A.alphabetSize, ∀ sA : A.Step,
      sA.ValidFrom (natToOptState A.numStates qA) a →
      ∃ idx : Fin G.edges.length,
        G.edges[idx] = { src := 1 + (qE' * (A.numStates + 1) + qA) * A.alphabetSize + a,
                         dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                           (qE' * (A.numStates + 1) + optStateToNat A.numStates sA.dst) *
                             A.alphabetSize + aNext,
                         prio1 := sA.prio, prio2 := 0 })
    (heve : G.EveWins) : EveWinsTokenGame 1 A := by
  classical
  set N := A.numStates + 1
  set α := A.alphabetSize
  set M := N * N * α
  obtain ⟨σG, hσGv, hσGw⟩ := (G.eveWins_iff_exists_positional hwf).mp heve
  have hstep_prio : ∀ s : A.Step, s.prio ≤ max A.maxPrio 1 := fun s ↦ by
    cases s with
    | sink => simp
    | trans i => exact le_max_of_le_left (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.2.2
  have hex_step : ∀ qE < N, ∀ qA < N, ∀ a < α,
      ∃ sE : A.Step, sE.ValidFrom (natToOptState A.numStates qE) a ∧
        G.edges[σG (1 + M + (qE * N + qA) * α + a)] =
          { src := 1 + M + (qE * N + qA) * α + a,
            dst := 1 + (optStateToNat A.numStates sE.dst * N + qA) * α + a,
            prio1 := 0, prio2 := sE.prio } := by
    intro qE hqE qA hqA a ha
    set v := 1 + M + (qE * N + qA) * α + a
    have hv_lt : v < G.owner.length := by rw [hlen]; have := otTriple_lt hqE hqA ha; omega
    have hvo : G.owner.getD v false = true := by rw [hown v hv_lt false, decide_eq_true_eq]; omega
    have hsrc : (G.edges[σG v]).src = v := hσGv v hv_lt hvo
    obtain ⟨qE', hqE', qA', hqA', a', ha', sE, hval, heq⟩ :=
      hmem_eve (G.edges[σG v]) (List.getElem_mem (σG v).2) (by omega)
    have hsrc' : (qE' * N + qA') * α + a' = (qE * N + qA) * α + a := by
      rw [heq] at hsrc; dsimp only [v] at hsrc; omega
    obtain ⟨rfl, rfl, rfl⟩ := otTriple_inj hqA' hqA ha' ha hsrc'
    exact ⟨sE, hval, heq⟩
  let σ : TokenEveStrategy 1 A := fun hist a ↦
    let qE := optStateToNat A.numStates (A.stepsState (hist.map fun r ↦ r.2.1))
    let qA := optStateToNat A.numStates (A.stepsState (hist.map fun r ↦ r.2.2 ⟨0, by decide⟩))
    if h : qE < N ∧ qA < N then
      (hex_step qE h.1 qA h.2 a.1 a.2).choose
    else .sink
  have hsteps_bdd : ∀ (l : List A.Step) x, A.stepsState l = some x → x < A.numStates := by
    intro l x hx
    cases hl : l.getLast? with
    | none =>
      rw [ParityAutomaton.stepsState_of_getLast?_eq_none hl] at hx
      exact (Option.some.inj hx) ▸ hA.2.2.1
    | some s =>
      rw [ParityAutomaton.stepsState_of_getLast?_eq_some hl] at hx
      cases s with
      | sink => simp at hx
      | trans i =>
        exact (Option.some.inj hx) ▸ (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
  refine ⟨σ, ?_, ?_⟩
  · intro hist a
    set qEOpt := A.stepsState (hist.map fun r ↦ r.2.1)
    set qAOpt := A.stepsState (hist.map fun r ↦ r.2.2 ⟨0, by decide⟩)
    set qE := optStateToNat A.numStates qEOpt
    set qA := optStateToNat A.numStates qAOpt
    have hqE : qE < N := Nat.lt_succ_of_le (ot_opt_le (hsteps_bdd _))
    have hqA : qA < N := Nat.lt_succ_of_le (ot_opt_le (hsteps_bdd _))
    have hcond : qE < N ∧ qA < N := ⟨hqE, hqA⟩
    have hval : (hex_step qE hqE qA hqA a.1 a.2).choose.ValidFrom qEOpt a.1 := by
      set s := (hex_step qE hqE qA hqA a.1 a.2).choose
      have hv : s.ValidFrom (natToOptState A.numStates qE) a.1 :=
        (hex_step qE hqE qA hqA a.1 a.2).choose_spec.1
      rwa [ot_opt_nat (hsteps_bdd _)] at hv
    simpa only [σ, qE, qA, qEOpt, qAOpt, dite_eq_left hcond] using hval
  · intro w ρE ρA hplay hfol ⟨j0, hparA⟩
    have hj0 : j0 = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hj0
    let stE : ℕ → Option ℕ := fun n ↦ match n with | 0 => some A.init | k + 1 => (ρE k).dst
    let stA : ℕ → Option ℕ := fun n ↦ match n with | 0 => some A.init | k + 1 => (ρA 0 k).dst
    have hstE_bdd : ∀ n x, stE n = some x → x < A.numStates := fun n x hx ↦ by
      cases n with
      | zero => exact (Option.some.inj hx) ▸ hA.2.2.1
      | succ k =>
        cases h : ρE k with
        | sink => simp [stE, h] at hx
        | trans i =>
          simp only [stE, h, ParityAutomaton.Step.dst_trans, Option.some.injEq] at hx
          exact hx ▸ (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
    have hstA_bdd : ∀ n x, stA n = some x → x < A.numStates := fun n x hx ↦ by
      cases n with
      | zero => exact (Option.some.inj hx) ▸ hA.2.2.1
      | succ k =>
        cases h : ρA 0 k with
        | sink => simp [stA, h] at hx
        | trans i =>
          simp only [stA, h, ParityAutomaton.Step.dst_trans, Option.some.injEq] at hx
          exact hx ▸ (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
    let qEOf : ℕ → ℕ := fun n ↦ optStateToNat A.numStates (stE n)
    let qAOf : ℕ → ℕ := fun n ↦ optStateToNat A.numStates (stA n)
    have hqE_lt : ∀ n, qEOf n < N := fun n ↦ Nat.lt_succ_of_le (ot_opt_le (hstE_bdd n))
    have hqA_lt : ∀ n, qAOf n < N := fun n ↦ Nat.lt_succ_of_le (ot_opt_le (hstA_bdd n))
    have hvalA : ∀ n, (ρA 0 n).ValidFrom (natToOptState A.numStates (qAOf n)) (w n).1 := fun n ↦ by
      dsimp only [qAOf]; rw [ot_opt_nat (hstA_bdd n)]
      cases n with | zero => exact (hplay.2 0).1 | succ k => exact (hplay.2 0).2 k
    let ρ : ℕ → Fin G.edges.length := fun k ↦
      if k = 0 then (hex_start (w 0).1 (w 0).2).choose
      else if k % 2 = 1 then
        let n := k / 2
        σG (1 + M + (qEOf n * N + qAOf n) * α + (w n).1)
      else
        let n := k / 2 - 1
        (hex_adam (qEOf (n + 1)) (hqE_lt (n + 1)) (qAOf n) (hqA_lt n) (w n).1 (w n).2
          (w (n + 1)).1 (w (n + 1)).2 (ρA 0 n) (hvalA n)).choose
    have hρ0 : G.edges[ρ 0] =
        { src := 0, dst := 1 + M + (A.init * N + A.init) * α + (w 0).1,
          prio1 := 0, prio2 := 0 } := by
      have h : ρ 0 = (hex_start (w 0).1 (w 0).2).choose := rfl
      rw [ot_getElem_fin_congr h]; exact (hex_start (w 0).1 (w 0).2).choose_spec
    have hρ_odd_eq : ∀ n, ρ (2 * n + 1) =
        σG (1 + M + (qEOf n * N + qAOf n) * α + (w n).1) := fun n ↦ by
      have h1 : 2 * n + 1 ≠ 0 := by omega
      have h2 : (2 * n + 1) % 2 = 1 := by omega
      have h3 : (2 * n + 1) / 2 = n := by omega
      simp only [ρ, h1, ↓reduceIte, h2, h3]
    have hρ_odd : ∀ n, G.edges[ρ (2 * n + 1)] =
        { src := 1 + M + (qEOf n * N + qAOf n) * α + (w n).1,
          dst := 1 + (qEOf (n + 1) * N + qAOf n) * α + (w n).1,
          prio1 := 0, prio2 := (ρE n).prio } := fun n ↦ by
      have hstepsE : A.stepsState ((List.ofFn fun i : Fin n ↦
          (w i.1, ρE i.1, fun j ↦ ρA j i.1)).map fun r ↦ r.2.1) = stE n := by
        cases n with
        | zero => rfl
        | succ k =>
          rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
            ParityAutomaton.stepsState_append_singleton]; rfl
      have hstepsA : A.stepsState ((List.ofFn fun i : Fin n ↦
          (w i.1, ρE i.1, fun j ↦ ρA j i.1)).map fun r ↦ r.2.2 ⟨0, by decide⟩) = stA n := by
        cases n with
        | zero => rfl
        | succ k =>
          rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
            ParityAutomaton.stepsState_append_singleton]; rfl
      have hcond : qEOf n < N ∧ qAOf n < N := ⟨hqE_lt n, hqA_lt n⟩
      have hρEn : ρE n =
          (hex_step (qEOf n) (hqE_lt n) (qAOf n) (hqA_lt n) (w n).1 (w n).2).choose := by
        have hf := hfol n
        simp only [σ, hstepsE, hstepsA] at hf
        simpa only [qEOf, qAOf, dite_eq_left hcond] using hf
      have hspec := (hex_step (qEOf n) (hqE_lt n) (qAOf n) (hqA_lt n) (w n).1 (w n).2).choose_spec.2
      rw [ot_getElem_fin_congr (hρ_odd_eq n), hspec, ← hρEn]
    have hρ_ev : ∀ n, G.edges[ρ (2 * n + 2)] =
        { src := 1 + (qEOf (n + 1) * N + qAOf n) * α + (w n).1,
          dst := 1 + M + (qEOf (n + 1) * N + qAOf (n + 1)) * α + (w (n + 1)).1,
          prio1 := (ρA 0 n).prio, prio2 := 0 } := fun n ↦ by
      have h1 : 2 * n + 2 ≠ 0 := by omega
      have h2 : (2 * n + 2) % 2 ≠ 1 := by omega
      have h3 : (2 * n + 2) / 2 - 1 = n := by omega
      have hdef : ρ (2 * n + 2) =
          (hex_adam (qEOf (n + 1)) (hqE_lt (n + 1)) (qAOf n) (hqA_lt n) (w n).1 (w n).2
            (w (n + 1)).1 (w (n + 1)).2 (ρA 0 n) (hvalA n)).choose := by
        simp only [ρ, h1, ↓reduceIte, h2, h3]
      rw [ot_getElem_fin_congr hdef]
      exact (hex_adam (qEOf (n + 1)) (hqE_lt (n + 1)) (qAOf n) (hqA_lt n) (w n).1 (w n).2
        (w (n + 1)).1 (w (n + 1)).2 (ρA 0 n) (hvalA n)).choose_spec
    have hGplay : G.IsPlay ρ := by
      refine ⟨by rw [hρ0, hinit], fun k ↦ ?_⟩
      by_cases hk0 : k = 0
      · subst hk0; rw [hρ_odd 0, hρ0]; rfl
      · by_cases hodd : k % 2 = 1
        · have hk : k = 2 * (k / 2) + 1 := by omega
          rw [ot_getElem_fin_congr (congrArg ρ (show k + 1 = 2 * (k / 2) + 2 by omega)),
            ot_getElem_fin_congr (congrArg ρ hk), hρ_ev (k / 2), hρ_odd (k / 2)]
        · have hk : k = 2 * (k / 2 - 1) + 2 := by omega
          rw [ot_getElem_fin_congr (congrArg ρ (show k + 1 = 2 * (k / 2) + 1 by omega)),
            ot_getElem_fin_congr (congrArg ρ hk), hρ_odd (k / 2), hρ_ev (k / 2 - 1)]
          have : k / 2 - 1 + 1 = k / 2 := by omega
          rw [this]
    have hGfol : ∀ k, G.owner.getD (G.edges[ρ k]).src false = true →
        ρ k = σG (G.edges[ρ k]).src := by
      intro k ho
      by_cases hk0 : k = 0
      · exfalso; subst hk0; rw [hρ0] at ho
        have h0lt : 0 < G.owner.length := by rw [hlen]; omega
        rw [hown 0 h0lt false, decide_eq_true_eq] at ho; omega
      · by_cases hodd : k % 2 = 1
        · have hk : k = 2 * (k / 2) + 1 := by omega
          rw [ot_getElem_fin_congr (congrArg ρ hk), hρ_odd (k / 2)]
          exact (congrArg ρ hk).trans (hρ_odd_eq (k / 2))
        · exfalso
          have hk : k = 2 * (k / 2 - 1) + 2 := by omega
          rw [ot_getElem_fin_congr (congrArg ρ hk), hρ_ev (k / 2 - 1)] at ho
          dsimp only at ho
          have hlt : (qEOf (k / 2 - 1 + 1) * N + qAOf (k / 2 - 1)) * α + (w (k / 2 - 1)).1 < M :=
            otTriple_lt (hqE_lt (k / 2 - 1 + 1)) (hqA_lt (k / 2 - 1)) (w (k / 2 - 1)).2
          have hsrc_len : 1 + (qEOf (k / 2 - 1 + 1) * N + qAOf (k / 2 - 1)) * α +
              (w (k / 2 - 1)).1 < G.owner.length := by rw [hlen]; omega
          rw [hown _ hsrc_len false, decide_eq_true_eq] at ho; omega
    have hsat1 : SatisfiesParity fun k ↦ (G.edges[ρ k]).prio1 :=
      (ot_satisfiesParity_evenOdd (d := max A.maxPrio 1) (fun n ↦ hstep_prio (ρA 0 n))
        (Or.inr ⟨by rw [hρ0], fun n ↦ ⟨by rw [hρ_odd n], by rw [hρ_ev n]⟩⟩)).mpr hparA
    have hsat2 := hσGw ρ hGplay hGfol hsat1
    have hp2_ev : ∀ n, (G.edges[ρ (2 * n)]).prio2 = 0 := fun n ↦ by
      cases n with
      | zero => rw [hρ0]
      | succ k =>
        rw [ot_getElem_fin_congr (congrArg ρ (show 2 * (k + 1) = 2 * k + 2 by omega)), hρ_ev k]
    exact (ot_satisfiesParity_evenOdd (d := max A.maxPrio 1) (fun n ↦ hstep_prio (ρE n))
      (Or.inl fun n ↦ ⟨hp2_ev n, by rw [hρ_odd n]⟩)).mp hsat2

private def otDecodeRounds {A : ParityAutomaton} {G : TwoDimParityGame}
    (decStart : TwoDimEdge → Fin A.alphabetSize)
    (decEve : TwoDimEdge → A.Step)
    (decAdam : TwoDimEdge → A.Step × Fin A.alphabetSize)
    (h : List (Fin G.edges.length)) : List (TokenRound 1 A) :=
  List.ofFn fun i : Fin ((h.length - 1) / 2) ↦
    let a : Fin A.alphabetSize :=
      if hi0 : i.1 = 0 then decStart (G.edges[h[0]'(by omega)])
      else (decAdam (G.edges[h[2 * i.1]'(by omega)])).2
    let sE := decEve (G.edges[h[2 * i.1 + 1]'(by omega)])
    let sA := (decAdam (G.edges[h[2 * i.1 + 2]'(by omega)])).1
    (a, sE, fun _ ↦ sA)

private theorem oneToken_hist_alt {A : ParityAutomaton} {G : TwoDimParityGame}
    (hA : A.WellFormed) (hinit : G.init = 0)
    (decStart : TwoDimEdge → Fin A.alphabetSize)
    (decEve : TwoDimEdge → A.Step)
    (decAdam : TwoDimEdge → A.Step × Fin A.alphabetSize)
    (hdecStart : ∀ e ∈ G.edges, e.src = 0 →
      e = { src := 0,
            dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
              (A.init * (A.numStates + 1) + A.init) * A.alphabetSize + (decStart e).1,
            prio1 := 0, prio2 := 0 })
    (hdecAdam : ∀ e ∈ G.edges, 0 < e.src →
      e.src < 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize →
      let r := decAdam e
      ∃ qE' < A.numStates + 1, ∃ qA < A.numStates + 1, ∃ a < A.alphabetSize,
        r.1.ValidFrom (natToOptState A.numStates qA) a ∧
        e = { src := 1 + (qE' * (A.numStates + 1) + qA) * A.alphabetSize + a,
              dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                (qE' * (A.numStates + 1) + optStateToNat A.numStates r.1.dst) * A.alphabetSize +
                  r.2.1,
              prio1 := r.1.prio, prio2 := 0 })
    (hdecEve : ∀ e ∈ G.edges,
      1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize ≤ e.src →
      ∃ qE < A.numStates + 1, ∃ qA < A.numStates + 1, ∃ a < A.alphabetSize,
        (decEve e).ValidFrom (natToOptState A.numStates qE) a ∧
        e = { src := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                (qE * (A.numStates + 1) + qA) * A.alphabetSize + a,
              dst := 1 + (optStateToNat A.numStates (decEve e).dst * (A.numStates + 1) + qA) *
                A.alphabetSize + a,
              prio1 := 0, prio2 := (decEve e).prio })
    (h : List (Fin G.edges.length)) (hh : G.IsHistory h) :
    let M := (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize
    ∀ k (hk : k < h.length),
      (k = 0 → (G.edges[h[k]]).src = 0 ∧ 1 + M ≤ (G.edges[h[k]]).dst) ∧
      (0 < k → k % 2 = 0 → 0 < (G.edges[h[k]]).src ∧ (G.edges[h[k]]).src < 1 + M ∧
        1 + M ≤ (G.edges[h[k]]).dst) ∧
      (k % 2 = 1 → 1 + M ≤ (G.edges[h[k]]).src ∧ 0 < (G.edges[h[k]]).dst ∧
        (G.edges[h[k]]).dst < 1 + M) := by
  let N := A.numStates + 1
  let α := A.alphabetSize
  let M := N * N * α
  have hstep_dst : ∀ s : A.Step, optStateToNat A.numStates s.dst < N := fun s ↦ by
    cases s with
    | sink => simp [N]
    | trans i =>
      have := (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
      simp only [ParityAutomaton.Step.dst_trans, optStateToNat_some, N]; omega
  intro M k
  induction k with
  | zero =>
    intro hk
    have h0 : (G.edges[h[0]'hk]).src = 0 := (hh 0 hk).trans hinit
    have heq := hdecStart (G.edges[h[0]'hk]) (List.getElem_mem _) h0
    exact ⟨fun _ ↦ ⟨h0, by rw [heq]; dsimp only [M, N, α]; omega⟩,
      fun h _ ↦ by omega, fun h ↦ by omega⟩
  | succ k ih =>
    intro hk
    have hlink := hh (k + 1) hk
    have ihk := ih (by omega)
    by_cases hev : k % 2 = 0
    · have hge : 1 + M ≤ (G.edges[h[k + 1]'hk]).src := by
        rw [hlink]
        by_cases hk0 : k = 0
        · exact (ihk.1 hk0).2
        · exact (ihk.2.1 (by omega) hev).2.2
      obtain ⟨_, _, qA, hqA, a, ha, _, heq⟩ :=
        hdecEve (G.edges[h[k + 1]'hk]) (List.getElem_mem _) hge
      have ht := otTriple_lt (hstep_dst (decEve (G.edges[h[k + 1]'hk]))) hqA ha
      exact ⟨fun h ↦ by omega, fun _ h ↦ by omega,
        fun _ ↦ ⟨hge, by rw [heq]; dsimp only [M, N, α]; omega,
          by rw [heq]; dsimp only [M, N, α] at ht ⊢; omega⟩⟩
    · have hpos : 0 < (G.edges[h[k + 1]'hk]).src := hlink ▸ (ihk.2.2 (by omega)).2.1
      have hlt : (G.edges[h[k + 1]'hk]).src < 1 + M := hlink ▸ (ihk.2.2 (by omega)).2.2
      obtain ⟨_, _, _, _, _, _, _, heq⟩ :=
        hdecAdam (G.edges[h[k + 1]'hk]) (List.getElem_mem _) hpos hlt
      exact ⟨fun h ↦ by omega, fun _ _ ↦ ⟨hpos, hlt, by rw [heq]; dsimp only [M, N, α]; omega⟩,
        fun h ↦ by omega⟩

private theorem oneToken_hist_inv {A : ParityAutomaton} {G : TwoDimParityGame}
    (hA : A.WellFormed) (hinit : G.init = 0)
    (decStart : TwoDimEdge → Fin A.alphabetSize)
    (decEve : TwoDimEdge → A.Step)
    (decAdam : TwoDimEdge → A.Step × Fin A.alphabetSize)
    (hdecStart : ∀ e ∈ G.edges, e.src = 0 →
      e = { src := 0,
            dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
              (A.init * (A.numStates + 1) + A.init) * A.alphabetSize + (decStart e).1,
            prio1 := 0, prio2 := 0 })
    (hdecAdam : ∀ e ∈ G.edges, 0 < e.src →
      e.src < 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize →
      let r := decAdam e
      ∃ qE' < A.numStates + 1, ∃ qA < A.numStates + 1, ∃ a < A.alphabetSize,
        r.1.ValidFrom (natToOptState A.numStates qA) a ∧
        e = { src := 1 + (qE' * (A.numStates + 1) + qA) * A.alphabetSize + a,
              dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                (qE' * (A.numStates + 1) + optStateToNat A.numStates r.1.dst) * A.alphabetSize +
                  r.2.1,
              prio1 := r.1.prio, prio2 := 0 })
    (hdecEve : ∀ e ∈ G.edges,
      1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize ≤ e.src →
      ∃ qE < A.numStates + 1, ∃ qA < A.numStates + 1, ∃ a < A.alphabetSize,
        (decEve e).ValidFrom (natToOptState A.numStates qE) a ∧
        e = { src := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                (qE * (A.numStates + 1) + qA) * A.alphabetSize + a,
              dst := 1 + (optStateToNat A.numStates (decEve e).dst * (A.numStates + 1) + qA) *
                A.alphabetSize + a,
              prio1 := 0, prio2 := (decEve e).prio })
    (h : List (Fin G.edges.length)) (hh : G.IsHistory h) :
    let N := A.numStates + 1
    let α := A.alphabetSize
    let M := N * N * α
    (∀ k (hk : k < h.length),
      (k = 0 → (G.edges[h[k]]).src = 0 ∧ 1 + M ≤ (G.edges[h[k]]).dst) ∧
      (0 < k → k % 2 = 0 → 0 < (G.edges[h[k]]).src ∧ (G.edges[h[k]]).src < 1 + M ∧
        1 + M ≤ (G.edges[h[k]]).dst) ∧
      (k % 2 = 1 → 1 + M ≤ (G.edges[h[k]]).src ∧ 0 < (G.edges[h[k]]).dst ∧
        (G.edges[h[k]]).dst < 1 + M)) ∧
    (∀ (hodd : h.length % 2 = 1),
      let hist := otDecodeRounds decStart decEve decAdam h
      let a : Fin A.alphabetSize :=
        if h1 : h.length = 1 then decStart (G.edges[h[0]'(by omega)])
        else (decAdam (G.edges[h[h.length - 1]'(by omega)])).2
      G.lastVertex h =
        1 + M + (optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.1)) * N +
          optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.2 ⟨0, by decide⟩))) * α +
          a.1 ∧
      (∀ x, A.stepsState (hist.map fun y ↦ y.2.1) = some x → x < A.numStates) ∧
      (∀ x, A.stepsState (hist.map fun y ↦ y.2.2 ⟨0, by decide⟩) = some x → x < A.numStates) ∧
      (h.length > 1 →
        (decAdam (G.edges[h[h.length - 1]'(by omega)])).1.ValidFrom
          (A.stepsState ((otDecodeRounds decStart decEve decAdam (h.take (h.length - 2))).map
            fun x ↦ x.2.2 ⟨0, by decide⟩))
          (if h3 : h.length = 3 then (decStart (G.edges[h[0]'(by omega)])).1
           else (decAdam (G.edges[h[h.length - 3]'(by omega)])).2.1))) := by
  let N := A.numStates + 1
  let α := A.alphabetSize
  let M := N * N * α
  have hstep_dst : ∀ s : A.Step, optStateToNat A.numStates s.dst < N := fun s ↦ by
    cases s with
    | sink => simp [N]
    | trans i =>
      have := (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
      simp only [ParityAutomaton.Step.dst_trans, optStateToNat_some, N]; omega
  have hstep_bdd : ∀ (s : A.Step) x, s.dst = some x → x < A.numStates := by
    intro s x hx
    cases s with
    | sink => simp at hx
    | trans i =>
      exact (Option.some.inj hx) ▸ (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.1
  have halt := oneToken_hist_alt hA hinit decStart decEve decAdam hdecStart hdecAdam hdecEve h hh
  refine ⟨halt, fun hodd ↦ ?_⟩
  set k := (h.length - 1) / 2
  have hlen_eq : h.length = 2 * k + 1 := by omega
  have hgl : h.getLast? = some (h[2 * k]'(by omega)) := by
    rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_eq_add_one hlen_eq),
      List.getLast_eq_getElem]
    exact congrArg some (by congr 1; omega)
  have hlast_eq : h[h.length - 1]'(by omega) = h[2 * k]'(by omega) := by congr 1; omega
  by_cases hk0 : k = 0
  · have hlen1 : h.length = 1 := by omega
    have hdec0 : otDecodeRounds decStart decEve decAdam h = [] :=
      List.eq_nil_of_length_eq_zero (by simp [otDecodeRounds, hlen1])
    have h0eq : h[2 * k]'(by omega) = h[0]'(by omega) := by congr 1; omega
    have h0src : (G.edges[h[0]'(by omega)]).src = 0 := (hh 0 (by omega)).trans hinit
    have heq0 := hdecStart (G.edges[h[0]'(by omega)]) (List.getElem_mem _) h0src
    refine ⟨?_, ?_, ?_, fun hgt ↦ by omega⟩
    · rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl]
      rw [ot_getElem_fin_congr h0eq, heq0, hdec0]
      simp [hlen1]
    · rw [hdec0]; intro x hx
      simp only [List.map_nil, ParityAutomaton.stepsState_nil, Option.some.injEq] at hx
      exact hx ▸ hA.2.2.1
    · rw [hdec0]; intro x hx
      simp only [List.map_nil, ParityAutomaton.stepsState_nil, Option.some.injEq] at hx
      exact hx ▸ hA.2.2.1
  · set j := k - 1
    have hkj : (h.length - 1) / 2 = j + 1 := by omega
    have hne1 : h.length ≠ 1 := by omega
    have hE_eq : A.stepsState ((otDecodeRounds decStart decEve decAdam h).map fun x ↦ x.2.1) =
        (decEve (G.edges[h[2 * j + 1]'(by omega)])).dst := by
      have h1 : ((otDecodeRounds decStart decEve decAdam h).map fun x ↦ x.2.1) =
          List.ofFn fun i : Fin (j + 1) ↦ decEve (G.edges[h[2 * i.1 + 1]'(by omega)]) := by
        apply List.ext_getElem
        · simp [otDecodeRounds, hkj]
        · intro i h1 h2; simp only [otDecodeRounds, List.getElem_map, List.getElem_ofFn]
      rw [h1, List.ofFn_succ', List.concat_eq_append,
        ParityAutomaton.stepsState_append_singleton]; rfl
    have hA_eq : A.stepsState
        ((otDecodeRounds decStart decEve decAdam h).map fun x ↦ x.2.2 ⟨0, by decide⟩) =
        (decAdam (G.edges[h[2 * j + 2]'(by omega)])).1.dst := by
      have h1 : ((otDecodeRounds decStart decEve decAdam h).map fun x ↦ x.2.2 ⟨0, by decide⟩) =
          List.ofFn fun i : Fin (j + 1) ↦ (decAdam (G.edges[h[2 * i.1 + 2]'(by omega)])).1 := by
        apply List.ext_getElem
        · simp [otDecodeRounds, hkj]
        · intro i h1 h2; simp only [otDecodeRounds, List.getElem_map, List.getElem_ofFn]
      rw [h1, List.ofFn_succ', List.concat_eq_append,
        ParityAutomaton.stepsState_append_singleton]; rfl
    have h2k_eq : h[2 * k]'(by omega) = h[2 * j + 2]'(by omega) := by congr 1; omega
    have hE_ge := (halt (2 * j + 1) (by omega)).2.2 (by omega) |>.1
    have hA_pos := (halt (2 * j + 2) (by omega)).2.1 (by omega) (by omega) |>.1
    have hA_lt := (halt (2 * j + 2) (by omega)).2.1 (by omega) (by omega) |>.2.1
    obtain ⟨qE, hqE, qA, hqA, a, ha, _, heqE⟩ :=
      hdecEve (G.edges[h[2 * j + 1]'(by omega)]) (List.getElem_mem _) hE_ge
    obtain ⟨qE', hqE', qA', hqA', a', ha', hvalA, heqA⟩ :=
      hdecAdam (G.edges[h[2 * j + 2]'(by omega)]) (List.getElem_mem _) hA_pos hA_lt
    have hlinkEA : (G.edges[h[2 * j + 2]'(by omega)]).src =
        (G.edges[h[2 * j + 1]'(by omega)]).dst := hh (2 * j + 2) (by omega)
    rw [heqA, heqE] at hlinkEA
    have hlinEA : (qE' * N + qA') * α + a' =
        (optStateToNat A.numStates (decEve (G.edges[h[2 * j + 1]'(by omega)])).dst * N + qA) * α +
          a := by dsimp only [M, N, α] at hlinkEA ⊢; omega
    obtain ⟨hqE'_eq, hqA'_eq, ha'_eq⟩ := otTriple_inj hqA' hqA ha' ha hlinEA
    refine ⟨?_, ?_, ?_, fun _ ↦ ?_⟩
    · rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl]
      rw [ot_getElem_fin_congr h2k_eq, dite_eq_right hne1,
        ot_getElem_fin_congr (hlast_eq.trans h2k_eq), hE_eq, hA_eq]
      conv_lhs => rw [heqA]
      dsimp only
      rw [hqE'_eq]
    · rw [hE_eq]; exact hstep_bdd _
    · rw [hA_eq]; exact hstep_bdd _
    · -- Validity of the last Adam step from the previous Adam state and letter.
      have hlink_prev : (G.edges[h[2 * j + 1]'(by omega)]).src =
          (G.edges[h[2 * j]'(by omega)]).dst := hh (2 * j + 1) (by omega)
      rw [ot_getElem_fin_congr (hlast_eq.trans h2k_eq)]
      by_cases hj0 : j = 0
      · have hlen3 : h.length = 3 := by omega
        have htake_len : (h.take (h.length - 2)).length = 1 := by simp; omega
        have hdec_take : otDecodeRounds decStart decEve decAdam (h.take (h.length - 2)) = [] :=
          List.eq_nil_of_length_eq_zero (by simp [otDecodeRounds, htake_len])
        rw [dite_eq_left hlen3, hdec_take]
        simp only [List.map_nil, ParityAutomaton.stepsState_nil]
        have h0eq : h[2 * j]'(by omega) = h[0]'(by omega) := by congr 1; omega
        have h0src : (G.edges[h[0]'(by omega)]).src = 0 := (hh 0 (by omega)).trans hinit
        have heq0 := hdecStart (G.edges[h[0]'(by omega)]) (List.getElem_mem _) h0src
        rw [ot_getElem_fin_congr h0eq, heq0, heqE] at hlink_prev
        have hlin0 : (qE * N + qA) * α + a =
            (A.init * N + A.init) * α + (decStart (G.edges[h[0]'(by omega)])).1 := by
          dsimp only [M, N, α] at hlink_prev ⊢; omega
        obtain ⟨_, hqA_eq, ha_eq⟩ := otTriple_inj hqA (by have := hA.2.2.1; omega)
          ha (decStart (G.edges[h[0]'(by omega)])).2 hlin0
        rw [← ha_eq, ← ha'_eq]
        have hnat : natToOptState A.numStates qA' = some A.init := by
          rw [hqA'_eq, hqA_eq, natToOptState_of_lt hA.2.2.1]
        rw [← hnat]; exact hvalA
      · have hne3 : h.length ≠ 3 := by omega
        rw [dite_eq_right hne3]
        have hprev_eq : h[h.length - 3]'(by omega) = h[2 * j]'(by omega) := by congr 1; omega
        rw [ot_getElem_fin_congr hprev_eq]
        have hprev_pos := (halt (2 * j) (by omega)).2.1 (by omega) (by omega) |>.1
        have hprev_lt := (halt (2 * j) (by omega)).2.1 (by omega) (by omega) |>.2.1
        obtain ⟨qEprev, _, _, _, _, _, _, heqPrev⟩ :=
          hdecAdam (G.edges[h[2 * j]'(by omega)]) (List.getElem_mem _) hprev_pos hprev_lt
        rw [heqPrev, heqE] at hlink_prev
        have hlinPrev : (qE * N + qA) * α + a =
            (qEprev * N +
              optStateToNat A.numStates (decAdam (G.edges[h[2 * j]'(by omega)])).1.dst) *
              α + (decAdam (G.edges[h[2 * j]'(by omega)])).2.1 := by
          dsimp only [M, N, α] at hlink_prev ⊢; omega
        obtain ⟨_, hqA_eq, ha_eq⟩ := otTriple_inj hqA (hstep_dst _) ha
          (decAdam (G.edges[h[2 * j]'(by omega)])).2.2 hlinPrev
        have htake_A : A.stepsState ((otDecodeRounds decStart decEve decAdam
            (h.take (h.length - 2))).map fun x ↦ x.2.2 ⟨0, by decide⟩) =
            (decAdam (G.edges[h[2 * j]'(by omega)])).1.dst := by
          set j' := j - 1
          have h1 : ((otDecodeRounds decStart decEve decAdam
              (h.take (h.length - 2))).map fun x ↦ x.2.2 ⟨0, by decide⟩) =
              List.ofFn fun i : Fin (j' + 1) ↦
                (decAdam (G.edges[h[2 * i.1 + 2]'(by omega)])).1 := by
            apply List.ext_getElem
            · simp only [List.length_map, List.length_ofFn, otDecodeRounds, List.length_take]; omega
            · intro i h1 h2
              simp only [otDecodeRounds, List.getElem_map, List.getElem_ofFn, List.getElem_take]
          rw [h1, List.ofFn_succ', List.concat_eq_append,
            ParityAutomaton.stepsState_append_singleton]
          simp only [Fin.val_last]
          have hidx_eq : h[2 * j' + 2]'(by omega) = h[2 * j]'(by omega) := by congr 1; omega
          rw [ot_getElem_fin_congr hidx_eq]
        rw [htake_A, ← ha_eq, ← ha'_eq]
        have hnat : natToOptState A.numStates qA' =
            (decAdam (G.edges[h[2 * j]'(by omega)])).1.dst := by
          rw [hqA'_eq, hqA_eq]; exact ot_opt_nat (hstep_bdd _)
        rw [← hnat]; exact hvalA

private theorem oneToken_eveWins_mpr {A : ParityAutomaton} {G : TwoDimParityGame}
    (hA : A.WellFormed) (hwf : G.WellFormed)
    (hlen : G.owner.length = 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
      (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize)
    (hinit : G.init = 0)
    (hown : ∀ v < G.owner.length, ∀ d,
      G.owner.getD v d = decide (1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize ≤ v))
    (hmem_start : ∀ e ∈ G.edges, e.src = 0 →
      ∃ a < A.alphabetSize,
        e = { src := 0,
              dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                (A.init * (A.numStates + 1) + A.init) * A.alphabetSize + a,
              prio1 := 0, prio2 := 0 })
    (hmem_adam : ∀ e ∈ G.edges, 0 < e.src →
      e.src < 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize →
      ∃ qE' < A.numStates + 1, ∃ qA < A.numStates + 1, ∃ a < A.alphabetSize,
        ∃ aNext < A.alphabetSize, ∃ sA : A.Step,
        sA.ValidFrom (natToOptState A.numStates qA) a ∧
        e = { src := 1 + (qE' * (A.numStates + 1) + qA) * A.alphabetSize + a,
              dst := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                (qE' * (A.numStates + 1) + optStateToNat A.numStates sA.dst) * A.alphabetSize +
                  aNext,
              prio1 := sA.prio, prio2 := 0 })
    (hmem_eve : ∀ e ∈ G.edges, 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize ≤ e.src →
      ∃ qE < A.numStates + 1, ∃ qA < A.numStates + 1, ∃ a < A.alphabetSize, ∃ sE : A.Step,
        sE.ValidFrom (natToOptState A.numStates qE) a ∧
        e = { src := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                (qE * (A.numStates + 1) + qA) * A.alphabetSize + a,
              dst := 1 + (optStateToNat A.numStates sE.dst * (A.numStates + 1) + qA) *
                A.alphabetSize + a,
              prio1 := 0, prio2 := sE.prio })
    (hex_eve : ∀ qE < A.numStates + 1, ∀ qA < A.numStates + 1, ∀ a < A.alphabetSize,
      ∀ sE : A.Step, sE.ValidFrom (natToOptState A.numStates qE) a →
      ∃ idx : Fin G.edges.length,
        G.edges[idx] = { src := 1 + (A.numStates + 1) * (A.numStates + 1) * A.alphabetSize +
                           (qE * (A.numStates + 1) + qA) * A.alphabetSize + a,
                         dst := 1 + (optStateToNat A.numStates sE.dst * (A.numStates + 1) + qA) *
                           A.alphabetSize + a,
                         prio1 := 0, prio2 := sE.prio })
    (htok : EveWinsTokenGame 1 A) : G.EveWins := by
  classical
  set N := A.numStates + 1
  set α := A.alphabetSize
  set M := N * N * α
  obtain ⟨σ, hσv, hσw⟩ := htok
  have hdef_edge : 0 < G.edges.length := by
    obtain ⟨e, he, _⟩ := hwf.2.2.2 0 (by rw [hlen]; omega)
    exact List.length_pos_of_mem he
  have hstep_prio : ∀ s : A.Step, s.prio ≤ max A.maxPrio 1 := fun s ↦ by
    cases s with
    | sink => simp
    | trans i => exact le_max_of_le_left (hA.2.2.2.2.1 (A.trans[i]) (List.getElem_mem i.2)).2.2.2.2
  obtain ⟨decStart, hdecStart⟩ :
      ∃ decStart : TwoDimEdge → Fin A.alphabetSize,
        ∀ e ∈ G.edges, e.src = 0 →
          e = { src := 0, dst := 1 + M + (A.init * N + A.init) * α + (decStart e).1,
                prio1 := 0, prio2 := 0 } := by
    refine ⟨fun e ↦
      if h : ∃ a < α, e = { src := 0, dst := 1 + M + (A.init * N + A.init) * α + a,
                            prio1 := 0, prio2 := 0 } then ⟨h.choose, h.choose_spec.1⟩
      else ⟨0, hA.2.1⟩, fun e he h0 ↦ ?_⟩
    have hex := hmem_start e he h0
    dsimp only; rw [dite_eq_left hex]; exact hex.choose_spec.2
  obtain ⟨decAdam, hdecAdam⟩ :
      ∃ decAdam : TwoDimEdge → A.Step × Fin A.alphabetSize,
        ∀ e ∈ G.edges, 0 < e.src → e.src < 1 + M →
          let r := decAdam e
          ∃ qE' < N, ∃ qA < N, ∃ a < α,
            r.1.ValidFrom (natToOptState A.numStates qA) a ∧
            e = { src := 1 + (qE' * N + qA) * α + a,
                  dst := 1 + M + (qE' * N + optStateToNat A.numStates r.1.dst) * α + r.2.1,
                  prio1 := r.1.prio, prio2 := 0 } := by
    refine ⟨fun e ↦
      if h : ∃ qE' < N, ∃ qA < N, ∃ a < α, ∃ aNext < α, ∃ sA : A.Step,
          sA.ValidFrom (natToOptState A.numStates qA) a ∧
          e = { src := 1 + (qE' * N + qA) * α + a,
                dst := 1 + M + (qE' * N + optStateToNat A.numStates sA.dst) * α + aNext,
                prio1 := sA.prio, prio2 := 0 } then
        (h.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2.choose,
         ⟨h.choose_spec.2.choose_spec.2.choose_spec.2.choose,
          h.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.1⟩)
      else (.sink, ⟨0, hA.2.1⟩), fun e he hpos hlt ↦ ?_⟩
    have hex := hmem_adam e he hpos hlt
    dsimp only; rw [dite_eq_left hex]
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.choose,
      hex.choose_spec.2.choose_spec.1, hex.choose_spec.2.choose_spec.2.choose,
      hex.choose_spec.2.choose_spec.2.choose_spec.1,
      hex.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.1,
      hex.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2⟩
  obtain ⟨decEve, hdecEve⟩ :
      ∃ decEve : TwoDimEdge → A.Step,
        ∀ e ∈ G.edges, 1 + M ≤ e.src →
          ∃ qE < N, ∃ qA < N, ∃ a < α,
            (decEve e).ValidFrom (natToOptState A.numStates qE) a ∧
            e = { src := 1 + M + (qE * N + qA) * α + a,
                  dst := 1 + (optStateToNat A.numStates (decEve e).dst * N + qA) * α + a,
                  prio1 := 0, prio2 := (decEve e).prio } := by
    refine ⟨fun e ↦
      if h : ∃ qE < N, ∃ qA < N, ∃ a < α, ∃ sE : A.Step,
          sE.ValidFrom (natToOptState A.numStates qE) a ∧
          e = { src := 1 + M + (qE * N + qA) * α + a,
                dst := 1 + (optStateToNat A.numStates sE.dst * N + qA) * α + a,
                prio1 := 0, prio2 := sE.prio } then
        h.choose_spec.2.choose_spec.2.choose_spec.2.choose
      else .sink, fun e he hge ↦ ?_⟩
    have hex := hmem_eve e he hge
    dsimp only; rw [dite_eq_left hex]
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.choose,
      hex.choose_spec.2.choose_spec.1, hex.choose_spec.2.choose_spec.2.choose,
      hex.choose_spec.2.choose_spec.2.choose_spec.1,
      hex.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.1,
      hex.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2⟩
  have hdecEve_eq : ∀ {e : TwoDimEdge} {qE qA a : ℕ} {sE : A.Step},
      qE < N → qA < N → a < α → sE.ValidFrom (natToOptState A.numStates qE) a →
      e = { src := 1 + M + (qE * N + qA) * α + a,
            dst := 1 + (optStateToNat A.numStates sE.dst * N + qA) * α + a,
            prio1 := 0, prio2 := sE.prio } → decEve e = sE := by
    intro e qE qA a sE hqE hqA ha hval heq
    obtain ⟨idx, hidx⟩ := hex_eve qE hqE qA hqA a ha sE hval
    have hmem : e ∈ G.edges := by rw [heq, ← hidx]; exact List.getElem_mem idx.2
    obtain ⟨qE', hqE', qA', hqA', a', ha', hval', heq'⟩ :=
      hdecEve e hmem (by rw [heq]; dsimp only; omega)
    have hsrc : (qE' * N + qA') * α + a' = (qE * N + qA) * α + a := by
      have := congrArg TwoDimEdge.src (heq'.symm.trans heq); dsimp only at this; omega
    obtain ⟨rfl, rfl, rfl⟩ := otTriple_inj hqA' hqA ha' ha hsrc
    have hdst : (optStateToNat A.numStates (decEve e).dst * N + qA') * α + a' =
        (optStateToNat A.numStates sE.dst * N + qA') * α + a' := by
      have := congrArg TwoDimEdge.dst (heq'.symm.trans heq); dsimp only at this; omega
    have hd_eq : optStateToNat A.numStates (decEve e).dst = optStateToNat A.numStates sE.dst :=
      (otTriple_inj hqA' hqA' ha' ha' hdst).1
    exact ot_step_unique hA hval' hval hd_eq
  have hinv := fun h hh ↦
    oneToken_hist_inv hA hinit decStart decEve decAdam hdecStart hdecAdam hdecEve h hh
  let σG : G.Strategy := fun h ↦
    if hh : h.length % 2 = 1 then
      let hist := otDecodeRounds decStart decEve decAdam h
      let a : Fin A.alphabetSize :=
        if h1 : h.length = 1 then decStart (G.edges[h[0]'(by omega)])
        else (decAdam (G.edges[h[h.length - 1]'(by omega)])).2
      let sE := σ hist a
      let qE := optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.1))
      let qA := optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.2 ⟨0, by decide⟩))
      if hex : qE < N ∧ qA < N ∧ sE.ValidFrom (natToOptState A.numStates qE) a.1 then
        (hex_eve qE hex.1 qA hex.2.1 a.1 a.2 sE hex.2.2).choose
      else ⟨0, hdef_edge⟩
    else ⟨0, hdef_edge⟩
  refine ⟨σG, ?_, ?_⟩
  · intro h hh ho
    have hodd : h.length % 2 = 1 := by
      by_contra hev
      have hlt_last : G.lastVertex h < 1 + M := by
        cases hlen0 : h.length with
        | zero =>
          have hemp : h = [] := List.eq_nil_of_length_eq_zero hlen0
          simp only [hemp, TwoDimParityGame.lastVertex_nil, hinit]; omega
        | succ m =>
          have hgl : h.getLast? = some (h[m]'(by omega)) := by
            rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_eq_add_one hlen0),
              List.getLast_eq_getElem]; simp [hlen0]
          rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl]
          exact ((hinv h hh).1 m (by omega)).2.2 (by omega) |>.2.2
      have hlt_len : G.lastVertex h < G.owner.length := by rw [hlen]; omega
      rw [hown _ hlt_len false, decide_eq_true_eq] at ho; omega
    obtain ⟨hlastV, hqEBdd, hqABdd, _⟩ := (hinv h hh).2 hodd
    set hist := otDecodeRounds decStart decEve decAdam h
    set a : Fin A.alphabetSize :=
      if h1 : h.length = 1 then decStart (G.edges[h[0]'(by omega)])
      else (decAdam (G.edges[h[h.length - 1]'(by omega)])).2
    set sE := σ hist a
    set qE := optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.1))
    set qA := optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.2 ⟨0, by decide⟩))
    have hqE : qE < N := Nat.lt_succ_of_le (ot_opt_le hqEBdd)
    have hqA : qA < N := Nat.lt_succ_of_le (ot_opt_le hqABdd)
    have hvalE : sE.ValidFrom (natToOptState A.numStates qE) a.1 := by
      have hnat : natToOptState A.numStates qE = A.stepsState (hist.map fun x ↦ x.2.1) :=
        ot_opt_nat hqEBdd
      rw [hnat]; exact hσv hist a
    have hcond : qE < N ∧ qA < N ∧ sE.ValidFrom (natToOptState A.numStates qE) a.1 :=
      ⟨hqE, hqA, hvalE⟩
    have hσG_eq : σG h = (hex_eve qE hcond.1 qA hcond.2.1 a.1 a.2 sE hcond.2.2).choose := by
      simp only [σG, dite_eq_left hodd, hist, a, sE, qE, qA, dite_eq_left hcond]
    rw [ot_getElem_fin_congr hσG_eq,
      (hex_eve qE hcond.1 qA hcond.2.1 a.1 a.2 sE hcond.2.2).choose_spec]
    exact hlastV.symm
  · intro ρ hplay hfol hsat1
    have hpref_hist : ∀ m, G.IsHistory (List.ofFn fun i : Fin m ↦ ρ i.1) := fun m k hk ↦ by
      simp only [List.length_ofFn] at hk; simp only [List.getElem_ofFn]
      cases k with | zero => exact hplay.1 | succ j => exact hplay.2 j
    let w : ωSequence (Fin A.alphabetSize) := ⟨fun n ↦
      if n = 0 then decStart (G.edges[ρ 0]) else (decAdam (G.edges[ρ (2 * n)])).2⟩
    let ρE : ℕ → A.Step := fun n ↦ decEve (G.edges[ρ (2 * n + 1)])
    let ρA : Fin 1 → ℕ → A.Step := fun _ n ↦ (decAdam (G.edges[ρ (2 * n + 2)])).1
    have hdec_pref : ∀ n,
        otDecodeRounds decStart decEve decAdam (List.ofFn fun i : Fin (2 * n + 1) ↦ ρ i.1) =
          List.ofFn fun i : Fin n ↦ (w i.1, ρE i.1, fun j ↦ ρA j i.1) := fun n ↦ by
      apply List.ext_getElem
      · simp only [otDecodeRounds, List.length_ofFn]; omega
      · intro i h1 h2
        simp only [otDecodeRounds, List.getElem_ofFn, w, ρE, ρA]
        by_cases hi0 : i = 0 <;> simp [hi0]
    have hprios : (G.edges[ρ 0]).prio1 = 0 ∧ (G.edges[ρ 0]).prio2 = 0 ∧
        ∀ n, (G.edges[ρ (2 * n + 1)]).prio1 = 0 ∧ (G.edges[ρ (2 * n + 1)]).prio2 = (ρE n).prio ∧
          (G.edges[ρ (2 * n + 2)]).prio1 = (ρA 0 n).prio ∧ (G.edges[ρ (2 * n + 2)]).prio2 = 0 := by
      have h0src : (G.edges[ρ 0]).src = 0 := hplay.1.trans hinit
      have heq0 := hdecStart (G.edges[ρ 0]) (List.getElem_mem _) h0src
      refine ⟨by rw [heq0], by rw [heq0], fun n ↦ ?_⟩
      have hE_ge := ((hinv _ (hpref_hist (2 * n + 3))).1 (2 * n + 1) (by simp)).2.2 (by omega) |>.1
      have hA_info := ((hinv _ (hpref_hist (2 * n + 3))).1 (2 * n + 2) (by simp)).2.1
        (by omega) (by omega)
      simp only [List.getElem_ofFn] at hE_ge hA_info
      obtain ⟨_, _, _, _, _, _, _, heqE⟩ :=
        hdecEve (G.edges[ρ (2 * n + 1)]) (List.getElem_mem _) hE_ge
      obtain ⟨_, _, _, _, _, _, _, heqA⟩ :=
        hdecAdam (G.edges[ρ (2 * n + 2)]) (List.getElem_mem _) hA_info.1 hA_info.2.1
      exact ⟨by rw [heqE], by rw [heqE], by rw [heqA], by rw [heqA]⟩
    have htok_fol : FollowsTokenEveStrategy 1 A σ w ρE ρA := fun n ↦ by
      set h := List.ofFn fun i : Fin (2 * n + 1) ↦ ρ i.1
      have hh : G.IsHistory h := hpref_hist (2 * n + 1)
      have hodd : h.length % 2 = 1 := by simp [h]
      obtain ⟨_, hqEBdd, hqABdd, _⟩ := (hinv h hh).2 hodd
      have hge : 1 + M ≤ (G.edges[ρ (2 * n + 1)]).src := by
        have := ((hinv _ (hpref_hist (2 * n + 2))).1 (2 * n + 1) (by simp)).2.2 (by omega)
        simpa only [List.getElem_ofFn] using this.1
      have hsrc_lt : (G.edges[ρ (2 * n + 1)]).src < G.owner.length :=
        (hwf.2.2.1 (G.edges[ρ (2 * n + 1)]) (List.getElem_mem _)).1
      have ho : G.owner.getD (G.edges[ρ (2 * n + 1)]).src false = true := by
        rw [hown _ hsrc_lt false, decide_eq_true_eq]; exact hge
      have hρ_eq : ρ (2 * n + 1) = σG h := hfol (2 * n + 1) ho
      set hist := otDecodeRounds decStart decEve decAdam h
      set a : Fin A.alphabetSize :=
        if h1 : h.length = 1 then decStart (G.edges[h[0]'(by omega)])
        else (decAdam (G.edges[h[h.length - 1]'(by omega)])).2
      have ha_eq : a = w n := by
        dsimp only [a, w]
        by_cases hn0 : n = 0
        · subst hn0; have h1 : h.length = 1 := by simp [h]
          rw [dite_eq_left h1]; simp [h]
        · have hne1 : h.length ≠ 1 := by simp [h]; omega
          rw [dite_eq_right hne1]
          have hlast : h[h.length - 1]'(by omega) = ρ (2 * n) := by
            simp only [h, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
          rw [ot_getElem_fin_congr hlast]
          change (decAdam (G.edges[ρ (2 * n)])).2 =
            if n = 0 then decStart (G.edges[ρ 0]) else (decAdam (G.edges[ρ (2 * n)])).2
          simp [hn0]
      set sE := σ hist a
      set qE := optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.1))
      set qA := optStateToNat A.numStates (A.stepsState (hist.map fun x ↦ x.2.2 ⟨0, by decide⟩))
      have hqE : qE < N := Nat.lt_succ_of_le (ot_opt_le hqEBdd)
      have hqA : qA < N := Nat.lt_succ_of_le (ot_opt_le hqABdd)
      have hvalE : sE.ValidFrom (natToOptState A.numStates qE) a.1 := by
        have hnat : natToOptState A.numStates qE = A.stepsState (hist.map fun x ↦ x.2.1) :=
          ot_opt_nat hqEBdd
        rw [hnat]; exact hσv hist a
      have hcond : qE < N ∧ qA < N ∧ sE.ValidFrom (natToOptState A.numStates qE) a.1 :=
        ⟨hqE, hqA, hvalE⟩
      have hσG_eq : σG h = (hex_eve qE hcond.1 qA hcond.2.1 a.1 a.2 sE hcond.2.2).choose := by
        simp only [σG, dite_eq_left hodd, hist, a, sE, qE, qA, dite_eq_left hcond]
      have hedge_eq : G.edges[ρ (2 * n + 1)] =
          { src := 1 + M + (qE * N + qA) * α + a.1,
            dst := 1 + (optStateToNat A.numStates sE.dst * N + qA) * α + a.1,
            prio1 := 0, prio2 := sE.prio } := by
        rw [ot_getElem_fin_congr (hρ_eq.trans hσG_eq)]
        exact (hex_eve qE hcond.1 qA hcond.2.1 a.1 a.2 sE hcond.2.2).choose_spec
      have hdec := hdecEve_eq hcond.1 hcond.2.1 a.2 hcond.2.2 hedge_eq
      have hhist_eq : hist = List.ofFn fun i : Fin n ↦ (w i.1, ρE i.1, fun j ↦ ρA j i.1) :=
        hdec_pref n
      exact hdec.trans (by rw [show sE = σ hist a from rfl, hhist_eq, ha_eq])
    have htok_play : IsTokenPlay 1 A w ρE ρA := by
      have hstepE : ∀ n, (ρE n).ValidFrom
          (match n with | 0 => some A.init | k + 1 => (ρE k).dst) (w n).1 := fun n ↦ by
        rw [htok_fol n]
        have hv := hσv (List.ofFn fun i : Fin n ↦ (w i.1, ρE i.1, fun j ↦ ρA j i.1)) (w n)
        cases n with
        | zero => simpa using hv
        | succ k =>
          rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
            ParityAutomaton.stepsState_append_singleton] at hv
          exact hv
      have hstepA : ∀ n, (ρA 0 n).ValidFrom
          (match n with | 0 => some A.init | k + 1 => (ρA 0 k).dst) (w n).1 := fun n ↦ by
        set h := List.ofFn fun i : Fin (2 * n + 3) ↦ ρ i.1
        have hvalA := ((hinv h (hpref_hist (2 * n + 3))).2 (by simp [h]; omega)).2.2.2
          (by simp [h])
        have hlast_idx : h[h.length - 1]'(by simp [h]) = ρ (2 * n + 2) := by
          simp only [h, List.length_ofFn, List.getElem_ofFn]; congr 1
        have htake_eq : h.take (h.length - 2) = List.ofFn fun i : Fin (2 * n + 1) ↦ ρ i.1 := by
          apply List.ext_getElem
          · simp [h]; omega
          · intro i h1 h2; simp only [h, List.getElem_take, List.getElem_ofFn]
        rw [ot_getElem_fin_congr hlast_idx, htake_eq, hdec_pref n] at hvalA
        cases n with
        | zero =>
          have h3 : h.length = 3 := by simp [h]
          rw [dite_eq_left h3] at hvalA
          have h0idx : h[0]'(by simp [h]) = ρ 0 := by simp [h]
          rw [ot_getElem_fin_congr h0idx] at hvalA
          simpa [w, ρA] using hvalA
        | succ k =>
          have hne3 : h.length ≠ 3 := by simp [h]
          rw [dite_eq_right hne3] at hvalA
          have h3idx : h[h.length - 3]'(by simp [h]) = ρ (2 * (k + 1)) := by
            simp only [h, List.length_ofFn, List.getElem_ofFn]; exact congrArg ρ (by omega)
          rw [ot_getElem_fin_congr h3idx] at hvalA
          rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
            ParityAutomaton.stepsState_append_singleton] at hvalA
          simpa [w, ρA] using hvalA
      exact ⟨⟨hstepE 0, fun n ↦ hstepE (n + 1)⟩,
        fun j ↦ by
          have hj : j = 0 := Fin.ext (by omega); subst hj
          exact ⟨hstepA 0, fun n ↦ hstepA (n + 1)⟩⟩
    have hparA : SatisfiesParity fun n ↦ (ρA 0 n).prio :=
      (ot_satisfiesParity_evenOdd (d := max A.maxPrio 1) (fun n ↦ hstep_prio (ρA 0 n))
        (Or.inr ⟨hprios.1, fun n ↦ ⟨(hprios.2.2 n).1, (hprios.2.2 n).2.2.1⟩⟩)).mp hsat1
    have hparE := hσw w ρE ρA htok_play htok_fol ⟨0, hparA⟩
    have hp2_ev : ∀ n, (G.edges[ρ (2 * n)]).prio2 = 0 := fun n ↦ by
      cases n with
      | zero => exact hprios.2.1
      | succ k => exact (hprios.2.2 k).2.2.2
    exact (ot_satisfiesParity_evenOdd (d := max A.maxPrio 1) (fun n ↦ hstep_prio (ρE n))
      (Or.inl fun n ↦ ⟨hp2_ev n, (hprios.2.2 n).2.1⟩)).mpr hparE

/-- Eve wins `oneTokenToTwoDimParityGame A` if and only if Eve wins the 1-token game of `A`. -/
theorem oneTokenToTwoDimParityGame_eveWins_iff {A : ParityAutomaton} (hA : A.WellFormed) :
    (oneTokenToTwoDimParityGame A).EveWins ↔ EveWinsTokenGame 1 A := by
  have hwf := oneTokenToTwoDimParityGame_wellFormed hA
  set N := A.numStates + 1
  set α := A.alphabetSize
  set M := N * N * α
  have hlen : (oneTokenToTwoDimParityGame A).owner.length = 1 + M + M := by
    simp [oneTokenToTwoDimParityGame, M, N, α]
  have hown : ∀ v < (oneTokenToTwoDimParityGame A).owner.length, ∀ d,
      (oneTokenToTwoDimParityGame A).owner.getD v d = decide (1 + M ≤ v) :=
    fun v hv d ↦ ot_owner_getD A hv d
  have hmem_start : ∀ e ∈ (oneTokenToTwoDimParityGame A).edges, e.src = 0 →
      ∃ a < α, e = { src := 0, dst := 1 + M + (A.init * N + A.init) * α + a,
                     prio1 := 0, prio2 := 0 } := by
    intro e he h0
    rcases (ot_mem_edges_iff A hA e).mp he with h | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl⟩
    · exact h
    · dsimp only at h0; omega
    · dsimp only at h0; omega
  have hmem_adam : ∀ e ∈ (oneTokenToTwoDimParityGame A).edges, 0 < e.src → e.src < 1 + M →
      ∃ qE' < N, ∃ qA < N, ∃ a < α, ∃ aNext < α, ∃ sA : A.Step,
        sA.ValidFrom (natToOptState A.numStates qA) a ∧
        e = { src := 1 + (qE' * N + qA) * α + a,
              dst := 1 + M + (qE' * N + optStateToNat A.numStates sA.dst) * α + aNext,
              prio1 := sA.prio, prio2 := 0 } := by
    intro e he hpos hlt
    rcases (ot_mem_edges_iff A hA e).mp he with ⟨_, _, rfl⟩ | h | ⟨_, _, _, _, _, _, _, _, rfl⟩
    · dsimp only at hpos; omega
    · exact h
    · dsimp only [M, N, α] at hlt; omega
  have hmem_eve : ∀ e ∈ (oneTokenToTwoDimParityGame A).edges, 1 + M ≤ e.src →
      ∃ qE < N, ∃ qA < N, ∃ a < α, ∃ sE : A.Step,
        sE.ValidFrom (natToOptState A.numStates qE) a ∧
        e = { src := 1 + M + (qE * N + qA) * α + a,
              dst := 1 + (optStateToNat A.numStates sE.dst * N + qA) * α + a,
              prio1 := 0, prio2 := sE.prio } := by
    intro e he hge
    rcases (ot_mem_edges_iff A hA e).mp he with ⟨_, _, rfl⟩ |
      ⟨qE', hqE', qA, hqA, a, ha, _, _, _, _, rfl⟩ | h
    · dsimp only at hge; omega
    · have : (qE' * N + qA) * α + a < M := otTriple_lt hqE' hqA ha
      dsimp only [M, N, α] at hge this; omega
    · exact h
  have hex_start : ∀ a < α, ∃ idx : Fin (oneTokenToTwoDimParityGame A).edges.length,
      (oneTokenToTwoDimParityGame A).edges[idx] =
        { src := 0, dst := 1 + M + (A.init * N + A.init) * α + a, prio1 := 0, prio2 := 0 } := by
    intro a ha
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((ot_mem_edges_iff A hA _).mpr (Or.inl ⟨a, ha, rfl⟩))
    exact ⟨⟨i, hi⟩, heq⟩
  have hex_adam : ∀ qE' < N, ∀ qA < N, ∀ a < α, ∀ aNext < α, ∀ sA : A.Step,
      sA.ValidFrom (natToOptState A.numStates qA) a →
      ∃ idx : Fin (oneTokenToTwoDimParityGame A).edges.length,
        (oneTokenToTwoDimParityGame A).edges[idx] =
          { src := 1 + (qE' * N + qA) * α + a,
            dst := 1 + M + (qE' * N + optStateToNat A.numStates sA.dst) * α + aNext,
            prio1 := sA.prio, prio2 := 0 } := by
    intro qE' hqE' qA hqA a ha aNext haNext sA hval
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((ot_mem_edges_iff A hA _).mpr
      (Or.inr (Or.inl ⟨qE', hqE', qA, hqA, a, ha, aNext, haNext, sA, hval, rfl⟩)))
    exact ⟨⟨i, hi⟩, heq⟩
  have hex_eve : ∀ qE < N, ∀ qA < N, ∀ a < α, ∀ sE : A.Step,
      sE.ValidFrom (natToOptState A.numStates qE) a →
      ∃ idx : Fin (oneTokenToTwoDimParityGame A).edges.length,
        (oneTokenToTwoDimParityGame A).edges[idx] =
          { src := 1 + M + (qE * N + qA) * α + a,
            dst := 1 + (optStateToNat A.numStates sE.dst * N + qA) * α + a,
            prio1 := 0, prio2 := sE.prio } := by
    intro qE hqE qA hqA a ha sE hval
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((ot_mem_edges_iff A hA _).mpr
      (Or.inr (Or.inr ⟨qE, hqE, qA, hqA, a, ha, sE, hval, rfl⟩)))
    exact ⟨⟨i, hi⟩, heq⟩
  exact ⟨oneToken_eveWins_mp hA hwf hlen rfl hown hmem_eve hex_start hex_adam,
    oneToken_eveWins_mpr hA hwf hlen rfl hown hmem_start hmem_adam hmem_eve hex_eve⟩


end Papers.arxiv_2310_13498
