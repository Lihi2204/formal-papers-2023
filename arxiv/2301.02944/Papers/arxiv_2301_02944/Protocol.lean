module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Edwards, "Quantum Honest Byzantine
   Agreement as a Distributed Quantum Algorithm", arXiv:2301.02944,
   https://arxiv.org/abs/2301.02944. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.Byzantine.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2301_02944.Timing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# QHBA Coincidence Agreement, Grover/BBBV Speedup Bridge, and Non-Vacuity Witnesses

This module formalizes the high-level consensus-via-coincidence properties and distributed
quantum speedup discussion in Sections 1, 2, 3, and 5 of `arXiv:2301.02944` (*Quantum Honest
Byzantine Agreement as a Distributed Quantum Algorithm*, Marcus Edwards,
`main.tex:55-98, 193-206, 400-413`), bridging directly to `CslibFrontier`'s upstream
`Cslib.Quantum.grover_success` (Grover [3]), `Cslib.Quantum.card_sub_two_le` (BBBV [4]), and
`Cslib.Distributed.Byzantine.Protocol.SolvesByzantineAgreement`.

## Main definitions

* `coincidenceMajorityProtocol`: classical synchronous majority-coincidence protocol
  instantiating `Cslib.Distributed.Byzantine.Protocol` on any finite nonempty participant set.

## Main results

* `honest_majority_dominates_receiver_output`: when an honest non-zero basis state
  `v_honest ≠ 0^l` has strictly larger input multiplicity (`≥ 2`) than every competing
  non-zero input and exceeds the neuron bias threshold, it is the **unique** strict maximizer
  of the associative measuring neuron's measurement probability (`main.tex:57, 88-97`).
* `zero_coincidence_outputs_null_only`: when no inputs coincide and `b ≠ 0`, every non-zero
  output has probability `0` and $|0^{\otimes l}\rangle$ carries the entire squared norm
  `b ^ 2 > 0` (`main.tex:57, 97, 193`).
* `coincidenceMajorityProtocol_solves_honest`: in the honest regime (`t = 0`), single-round
  coincidence-majority satisfies `SolvesByzantineAgreement 0 1`; against `t` Byzantine faults
  with `2 * t < |P|`, validity holds unconditionally in 1 round.
* `grover_quadratic_speedup_bridge`, `bbbv_quadratic_lower_bound_bridge`: direct 1:1
  re-exports of `CslibFrontier`'s Grover [3] upper bound (`main.tex:169, 400`) and BBBV [4]
  lower bound (`main.tex:400`).
* `intended_domain_six_qubit_witness`: unconditional joint non-vacuity witness on a genuine
  6-qubit IBM Q 16 Melbourne register (`l = 6`, `ID_{ki} = {0, 2}`, non-constant weights,
  coinciding honest inputs, and concrete hardware parameters).
-/

public section

namespace Papers.arxiv_2301_02944

open Finset Cslib.Quantum Cslib.Distributed.Byzantine

/-! ### 1. Consensus-via-Coincidence Dominance (`main.tex:57, 88-97, 193`) -/

/-- Honest-coincidence dominance (`main.tex:57, 88-97`): if a receiver neuron receives non-zero
inputs with uniform non-zero weight `c`, and the honest target `v₀ ≠ 0^l` occurs with
multiplicity at least `2`, strictly exceeding every other non-zero basis state's multiplicity
and overcoming the bias threshold `|b| < cnt(v₀)(cnt(v₀) - 1) c²`, then `v₀` is the unique
strict maximizer of `neuronOutputProb` over all `2^l` computational basis states. -/
theorem honest_majority_dominates_receiver_output {l m : ℕ} (b c : ℝ) (hc : c ≠ 0)
    (x : Fin m → (Fin l → Bool)) (hne0 : ∀ i : Fin m, x i ≠ allZeroBits l)
    {v₀ : Fin l → Bool} (hv₀ : v₀ ≠ allZeroBits l)
    (h2 : 2 ≤ (Finset.univ.filter fun i : Fin m ↦ x i = v₀).card)
    (hdom : ∀ v : Fin l → Bool, v ≠ v₀ → v ≠ allZeroBits l →
      (Finset.univ.filter fun i : Fin m ↦ x i = v).card <
        (Finset.univ.filter fun i : Fin m ↦ x i = v₀).card)
    (hbias : |b| < (((Finset.univ.filter fun i : Fin m ↦ x i = v₀).card *
      ((Finset.univ.filter fun i : Fin m ↦ x i = v₀).card - 1) : ℕ) : ℝ) * c ^ 2) :
    ∀ v : Fin l → Bool, v ≠ v₀ →
      neuronOutputProb (receiverState b x (fun _ ↦ c)) v <
        neuronOutputProb (receiverState b x (fun _ ↦ c)) v₀ := by
  intro v hvv₀
  by_cases hv : v = allZeroBits l
  · subst hv
    exact (receiverState_overcomes_bias_iff b c x hne0 hv₀).mpr hbias
  · exact receiverState_equal_weights_mono b c hc x hv hv₀ (hdom v hvv₀ hv) h2

/-- Lack-of-coincidence null output (`main.tex:57, 97, 193`): if all inputs are pairwise distinct
and `b ≠ 0`, then every non-zero output has probability `0`, while $|0^{\otimes l}\rangle$
carries the entire squared norm `b ^ 2 > 0`. -/
theorem zero_coincidence_outputs_null_only {l m : ℕ} {b : ℝ} (hb : b ≠ 0)
    {x : Fin m → (Fin l → Bool)} (hinj : Function.Injective x) (w : Fin m → ℝ) :
    0 < neuronOutputProb (receiverState b x w) (allZeroBits l) ∧
      ∀ v : Fin l → Bool, v ≠ allZeroBits l →
        neuronOutputProb (receiverState b x w) v = 0 := by
  have hst := receiverState_of_injective b hinj w
  constructor
  · rw [hst, neuronOutputProb_eq_norm_sq, WithLp.ofLp_smul, Pi.smul_apply, ket_apply]
    simp only [↓reduceIte, smul_eq_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact sq_pos_of_ne_zero hb
  · intro v hv
    rw [hst, neuronOutputProb_eq_norm_sq, WithLp.ofLp_smul, Pi.smul_apply, ket_apply]
    simp only [hv, ↓reduceIte, smul_eq_mul, mul_zero, norm_zero, zero_pow two_ne_zero]

/-! ### 2. Classical Majority-Coincidence Byzantine Protocol (`CslibFrontier` Bridge) -/

/-- Single-round synchronous majority-coincidence protocol on a finite participant set `P`
(`Cslib.Distributed.Byzantine.Protocol`): each participant broadcasts its bit and decides `true`
iff strictly more than half of the received bits are `true`. -/
def coincidenceMajorityProtocol (P : Type*) [Fintype P] :
    Protocol P Bool Bool where
  init _ b := b
  send _ _ s _ := s
  update _ _ _ m := decide (Fintype.card P < 2 * (Finset.univ.filter fun j : P ↦ m j = true).card)
  output _ s := s

/-- In the honest setting (`t = 0`), `coincidenceMajorityProtocol` solves Byzantine agreement in
one round (`SolvesByzantineAgreement 0 1`) on every finite participant set `P`. -/
theorem coincidenceMajorityProtocol_solves_honest (P : Type*) [Fintype P] [DecidableEq P] :
    (coincidenceMajorityProtocol P).SolvesByzantineAgreement 0 1 where
  agreement F hF adv x i _ j _ := by
    have hFempty : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    subst hFempty
    simp [Protocol.decision, Protocol.state, coincidenceMajorityProtocol]
  validity F hF adv x v hx i _ := by
    have hFempty : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    subst hFempty
    have hxv : ∀ j : P, x j = v := fun j ↦ hx j (Finset.notMem_empty j)
    simp only [Protocol.decision, Protocol.state, coincidenceMajorityProtocol,
      Finset.notMem_empty, ↓reduceIte, hxv]
    cases v
    · simp
    · simp only [Finset.filter_true, Finset.card_univ, decide_eq_true_eq]
      have hne : Nonempty P := ⟨i⟩
      have hpos : 0 < Fintype.card P := Fintype.card_pos
      omega

/-- Majority-coincidence validity under `t` Byzantine faults (`2 * t < |P|`): whenever all honest
participants hold the same vote bit `v`, one round of `coincidenceMajorityProtocol` causes every
honest participant to decide `v`, regardless of Byzantine messages. -/
theorem coincidenceMajorityProtocol_validity_of_two_mul_lt {P : Type*} [Fintype P] [DecidableEq P]
    {t : ℕ} (ht : 2 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    (adv : ℕ → P → P → Bool) (x : P → Bool) (v : Bool) (hx : ∀ j ∉ F, x j = v)
    {i : P} :
    (coincidenceMajorityProtocol P).decision F adv x 1 i = v := by
  simp only [Protocol.decision, Protocol.state, coincidenceMajorityProtocol]
  cases v
  · simp only [decide_eq_false_iff_not, not_lt]
    have hsub : (Finset.univ.filter fun j : P ↦
        (if j ∈ F then adv 0 j i else x j) = true) ⊆ F := by
      intro j hj
      by_contra hjF
      have htrue := (Finset.mem_filter.mp hj).2
      simp only [hjF, ↓reduceIte, hx j hjF] at htrue
      exact Bool.false_ne_true htrue
    have hcard : (Finset.univ.filter fun j : P ↦
        (if j ∈ F then adv 0 j i else x j) = true).card ≤ F.card :=
      Finset.card_le_card hsub
    omega
  · simp only [decide_eq_true_eq]
    have hsub : Fᶜ ⊆ Finset.univ.filter fun j : P ↦
        (if j ∈ F then adv 0 j i else x j) = true := by
      intro j hj
      have hjF : j ∉ F := Finset.mem_compl.mp hj
      simp [hjF, hx j hjF]
    have hcard : Fᶜ.card ≤ (Finset.univ.filter fun j : P ↦
        (if j ∈ F then adv 0 j i else x j) = true).card :=
      Finset.card_le_card hsub
    have hcompl : Fᶜ.card = Fintype.card P - F.card := Finset.card_compl F
    omega

/-! ### 3. Grover [3] and BBBV [4] Quadratic Speedup Bridge (`main.tex:169, 400, 423-425`) -/

/-- Direct bridge to `CslibFrontier`'s Grover search theorem (`Cslib.Quantum.grover_success`,
Grover [3], `main.tex:169, 400, 423`): for `N ≥ 2`, `⌊π / (4 θ)⌋ ≤ π √N / 4` iterations find any
marked basis item `z : Fin N` with probability at least `1 - 1 / N`. -/
theorem grover_quadratic_speedup_bridge {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
        regProb (run (grover N) (uniform N) (marked z) ⌊Real.pi / (4 * groverAngle N)⌋₊) z ∧
      (⌊Real.pi / (4 * groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  Cslib.Quantum.grover_success hN z

/-- Direct bridge to `CslibFrontier`'s BBBV quantum query lower bound
(`Cslib.Quantum.card_sub_two_le`, Bennett–Bernstein–Brassard–Vazirani [4],
`main.tex:400, 425`): any `T`-query quantum search algorithm succeeding with probability at
least `2/3` on every marked item satisfies `N - 2 ≤ 144 T²`, i.e., `T = Ω(√N)`. -/
theorem bbbv_quadratic_lower_bound_bridge {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z : Fin N, 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z) :
    (N : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 := by
  classical
  exact Cslib.Quantum.card_sub_two_le U hψ₀ T hsucc

/-! ### 4. Unconditional Joint Non-Vacuity Witness on the Intended 6-Qubit Domain -/

/-- Unconditional joint non-vacuity witness on the paper's intended `l = 6` IBM Q 16 Melbourne
domain (`main.tex:127, 209`): exhibits a concrete nonempty qubit index set `ID = {0, 2}`, a
matching target state tagged by `oracleU`, a non-constant 6-entry weight vector with positive
standard deviation and valid Samuelson bound, a sender trit list with `2` entries encoded into
uniform `{0,1}` outcomes, an honest majority of 3 coinciding receiver inputs strictly dominating
every other basis state (including `|0^6⟩`), and valid `melbourneParams` hardware timings. -/
theorem intended_domain_six_qubit_witness :
    ∃ (idSet : Finset (Fin 6)) (vHonest vBad : Fin 6 → Bool)
      (xInputs : Fin 4 → (Fin 6 → Bool)) (w : Fin 6 → ℝ) (L : Fin 6 → Fin 3),
      idSet.Nonempty ∧
      vHonest ≠ vBad ∧
      vHonest ≠ allZeroBits 6 ∧
      unitaryEquiv (oracleU idSet true) (ket (joinBits vHonest vHonest)) =
        -(ket (joinBits vHonest vHonest)) ∧
      unitaryEquiv (oracleU idSet true) (ket (joinBits vBad vHonest)) =
        ket (joinBits vBad vHonest) ∧
      0 < weightStdDev w ∧
      |weightZScore w 0| ≤ Real.sqrt 5 ∧
      neuronOutputProb (senderEncodeState L true) (fun q ↦ q = 1) = (1 / 2 : ℝ) ^ 4 ∧
      (∀ v : Fin 6 → Bool, v ≠ vHonest →
        neuronOutputProb (receiverState (1 : ℝ) xInputs (fun _ ↦ (1 : ℝ))) v <
          neuronOutputProb (receiverState (1 : ℝ) xInputs (fun _ ↦ (1 : ℝ))) vHonest) ∧
      timeEq5 melbourneParams = 2100 ∧
      timeEq6 melbourneParams = 630 ∧
      0 < capacityMaxNTrue melbourneParams.t2 timeRepPaper 6 := by
  let idSet : Finset (Fin 6) := {0, 2}
  let vHonest : Fin 6 → Bool := fun q ↦ q = 0 || q = 2
  let vBad : Fin 6 → Bool := fun q ↦ q = 1
  let xInputs : Fin 4 → (Fin 6 → Bool) := fun i ↦ if i.val < 3 then vHonest else vBad
  let w : Fin 6 → ℝ := fun q ↦ if q.val < 3 then 2 else 1
  let L : Fin 6 → Fin 3 := fun q ↦ if q = 0 then 0 else if q = 1 then 1 else 2
  have hv_ne : vHonest ≠ vBad := fun h ↦ by
    have := congrFun h 0; simp [vHonest, vBad] at this
  have hid_ne : idSet.Nonempty := ⟨0, by simp [idSet]⟩
  have hmatch : ∀ q ∈ idSet, vHonest q = true := by
    intro q hq
    simp only [idSet, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide
  have hmis : ∃ q ∈ idSet, vBad q ≠ true := ⟨0, by simp [idSet], by decide⟩
  have hsd : 0 < weightStdDev w := by
    rw [weightStdDev_pos_iff (by omega)]
    exact ⟨0, 3, by norm_num [w]⟩
  have hsam : |weightZScore w 0| ≤ Real.sqrt 5 := by
    have h := abs_weightZScore_le_sqrt_pred w hsd 0
    norm_num at h
    exact h
  have hsnd : neuronOutputProb (senderEncodeState L true) (fun q ↦ q = 1) = (1 / 2 : ℝ) ^ 4 := by
    rw [senderEncode_measureProb]
    have hcond : ∀ j : Fin 6, L j ≠ 2 →
        (decide (j = 1)) = senderInitBits L true j := by
      intro j hj
      fin_cases j
      · change decide ((0 : Fin 6) = 1) = senderInitBits L true 0
        have h0 : L 0 = 0 := rfl
        rw [senderInitBits_of_zero L true h0]; rfl
      · change decide ((1 : Fin 6) = 1) = senderInitBits L true 1
        have h1 : L 1 = 1 := rfl
        rw [senderInitBits_of_one L true h1]; rfl
      · exact (hj rfl).elim
      · exact (hj rfl).elim
      · exact (hj rfl).elim
      · exact (hj rfl).elim
    have hcard : (Finset.univ.filter fun i : Fin 6 ↦ L i = 2).card = 4 := by
      decide
    simp only [eq_true hcond, ↓reduceIte, hcard]
  have hv0 : vHonest ≠ allZeroBits 6 := ne_allZeroBits_of_eq_true (q := 0) rfl
  have hvBad : vBad ≠ allZeroBits 6 := ne_allZeroBits_of_eq_true (q := 1) rfl
  have hne0 : ∀ i : Fin 4, xInputs i ≠ allZeroBits 6 := by
    intro i
    fin_cases i
    · exact hv0
    · exact hv0
    · exact hv0
    · exact hvBad
  have hcnt_honest : (Finset.univ.filter fun i : Fin 4 ↦ xInputs i = vHonest).card = 3 := by
    decide
  have hdom : ∀ v : Fin 6 → Bool, v ≠ vHonest → v ≠ allZeroBits 6 →
      (Finset.univ.filter fun i : Fin 4 ↦ xInputs i = v).card <
        (Finset.univ.filter fun i : Fin 4 ↦ xInputs i = vHonest).card := by
    intro v hvv _
    rw [hcnt_honest]
    have hsub : (Finset.univ.filter fun i : Fin 4 ↦ xInputs i = v) ⊆ {(3 : Fin 4)} := by
      intro i hi
      have hxi : xInputs i = v := (Finset.mem_filter.mp hi).2
      fin_cases i
      · exact (hvv hxi.symm).elim
      · exact (hvv hxi.symm).elim
      · exact (hvv hxi.symm).elim
      · simp
    calc
      (Finset.univ.filter fun i : Fin 4 ↦ xInputs i = v).card ≤ ({(3 : Fin 4)} : Finset _).card :=
        Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ < 3 := by omega
  have hhonest : ∀ v : Fin 6 → Bool, v ≠ vHonest →
      neuronOutputProb (receiverState (1 : ℝ) xInputs (fun _ ↦ (1 : ℝ))) v <
        neuronOutputProb (receiverState (1 : ℝ) xInputs (fun _ ↦ (1 : ℝ))) vHonest := by
    refine honest_majority_dominates_receiver_output (1 : ℝ) (1 : ℝ) one_ne_zero xInputs hne0 hv0
      (by omega) hdom ?_
    rw [hcnt_honest]
    norm_num
  exact ⟨idSet, vHonest, vBad, xInputs, w, L, hid_ne, hv_ne, hv0,
    oracleU_tags_matching_state hid_ne hmatch hmatch,
    oracleU_fixes_mismatched_input hmis, hsd, hsam, hsnd, hhonest,
    timeEq5_melbourne, timeEq6_melbourne_eq, capacityMaxNTrue_melbourne_six_pos⟩

end Papers.arxiv_2301_02944

end
