module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Jie Liu, Yong Xu, James C. N. Yang,
   Wen-Bin Yu, Lian-Hua Chi, "Privacy-Preserving Quantum Two-Party Geometric Intersection",
   arXiv:2309.12605v1, https://arxiv.org/abs/2309.12605, DOI:
   https://doi.org/10.32604/cmc.2019.03551. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import Papers.arxiv_2309_12605.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Protocol Correctness, Quantum Counting, and Worked Example (`arXiv:2309.12605v1`)

This module proves the exact state evolution for Steps 1–4 of the PQGI protocol (Section 3,
Eqs. (1)–(4), `paper.md:73-129`), the Brassard–Høyer–Tapp (1998) quantum-counting circuit directly
on `|ψ_AB'⟩` via Grover iteration and Quantum Phase Estimation (`QuantumQuery.qftUnitary`,
`QuantumQuery.grover_qpe_slice_norm_sq`, and `QuantumQuery.bhmt_qpe_prob_ge`), as well as the
Grover rotation relation on `Cslib.Quantum.grover`, and the Section 3.1 worked example (Eqs.
(5)–(9), `paper.md:136-189`), including the exact verification that `6 ⊕ 10 = 12 ≠ 13` at
`(i, j) = (3, 2)` in Eqs. (8)–(9).

## Main definitions

* `interOraclePred`: pair-marking Boolean predicate on `Fin (M * N)` identifying `a_i ⊕ b_j = 0`.
* `psiAB'Good`, `psiAB'Bad`, `dataBZeroPhaseFlip`, `step4GroverOp`, `step4QpeState`,
  `step4CountEstimate`: direct Step 4 Grover and Quantum Phase Estimation (QPE) counting circuit on
  `|ψ_AB'⟩` (`paper.md:128`).
* `gridOfNat`, `exampleA`, `exampleB`: Section 3.1 worked-example inputs (`paper.md:136`).

## Main results

* `step1_oracle_initialState`: Eq. (1)–(2), `O_A |ψ_A⟩ = |ψ_A'⟩` (`paper.md:76, 82`).
* `step2_psiAB_eq_sum`: Eq. (3), `|ψ_AB⟩ = (MN)^{-1/2} ∑_{i,j} |i⟩|a_i⟩|j⟩|a_i ⊕ b_j⟩`
  (`paper.md:102`).
* `step3_psiAB'_eq_sum`, `step3_honest_check_prob_eq_one`: Eq. (4) and honest check passing with
  probability `1` (`paper.md:115-120`).
* `step3_tampered_dataA_detected`: positive soundness of the Step 3 check against `D_a` tampering.
* `step4_measureProb_dataB_zero`, `step4_grover_marked_prob`, `gridIntersectionCount_eq_mul_sin_sq`,
  `step4_qpe_counting_prob_ge`, `step4_qpe_intersection_decision`: Step 4 counting probability,
  direct QPE quantum counting error bound (`≥ 8/π²`), intersection decision criterion, Grover
  rotation, and `t = M N sin² θ` (`paper.md:128`).
* `example_qubit_counts`, `example_count_eq_one`, `example_eq8_xor_6_10_ne_13`:
  Section 3.1 verification and counterexample to the printed `|13⟩` typo (`paper.md:136, 175, 185`).
-/

public section

namespace Papers.arxiv_2309_12605

open scoped BigOperators
open Cslib Cslib.BitString Cslib.Quantum Finset

/-! ### Steps 1–3: Exact Quantum State Evolution (Eqs. (1)–(4)) -/

/-- **Step 1 (Eqs. (1) and (2), `paper.md:76, 82`)**: applying `O_A` (or `O_B`) to the initial
uniform superposition `|ψ⟩` produces the encoded state `|ψ'⟩`. -/
theorem step1_oracle_initialState {M r : ℕ} (a : Fin M → BitString r) :
    oracleOp a (initialState M r) = encodedState a := by
  rw [initialState_eq_sum, encodedState_eq_sum, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact oracleOp_ket_zero a i

/-- Amplitude formula for `prodState (encodedState a) (encodedState b)`. -/
theorem prodState_encodedState_apply {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) (p : JointReg M N r) :
    (prodState (encodedState a) (encodedState b)).ofLp p =
      if (∃ i : Fin M, indexBits i = p.1.1 ∧ a i = p.1.2) ∧
         (∃ j : Fin N, indexBits j = p.2.1 ∧ b j = p.2.2) then
        (((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [prodState_apply, encodedState_apply, encodedState_apply]
  by_cases hA : ∃ i : Fin M, indexBits i = p.1.1 ∧ a i = p.1.2 <;>
    by_cases hB : ∃ j : Fin N, indexBits j = p.2.1 ∧ b j = p.2.2
  · simp only [hA, hB, and_self, ↓reduceIte]
    have hmul : (Real.sqrt M)⁻¹ * (Real.sqrt N)⁻¹ = (Real.sqrt ((M : ℝ) * N))⁻¹ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg M), mul_inv]
    simpa [Complex.ofReal_mul] using congrArg (Complex.ofReal : ℝ → ℂ) hmul
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

/-- Explicit superposition expansion of `|ψ_A'⟩ ⊗ |ψ_B'⟩` (`paper.md:102, 160`). -/
theorem step2_prodState_eq_sum {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    prodState (encodedState a) (encodedState b) =
      (((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin M, ∑ j : Fin N, ket ((indexBits i, a i), (indexBits j, b j)) := by
  ext p
  rw [prodState_encodedState_apply]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
  by_cases h : (∃ i : Fin M, indexBits i = p.1.1 ∧ a i = p.1.2) ∧
      (∃ j : Fin N, indexBits j = p.2.1 ∧ b j = p.2.2)
  · rcases h with ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩
    have hex : (∃ i : Fin M, indexBits i = p.1.1 ∧ a i = p.1.2) ∧
        (∃ j : Fin N, indexBits j = p.2.1 ∧ b j = p.2.2) := ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩
    simp only [hex]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [hi1, hi2, hj1, hj2]
      · intro j' _ hj'
        have hne : p ≠ ((indexBits i, a i), (indexBits j', b j')) := by
          intro heq
          apply hj'
          exact indexBits_injective ((congrArg (fun q => q.2.1) heq).symm.trans hj1.symm)
        simp [hne]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hne : p ≠ ((indexBits i', a i'), (indexBits j', b j')) := by
        intro heq
        apply hi'
        exact indexBits_injective ((congrArg (fun q => q.1.1) heq).symm.trans hi1.symm)
      simp [hne]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · simp only [h, ↓reduceIte]
    have hsum :
        (∑ i : Fin M, ∑ j : Fin N,
          if p = ((indexBits i, a i), (indexBits j, b j)) then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hne : p ≠ ((indexBits i, a i), (indexBits j, b j)) := by
        intro heq
        apply h
        exact ⟨⟨i, (congrArg (fun q => q.1.1) heq).symm, (congrArg (fun q => q.1.2) heq).symm⟩,
          ⟨j, (congrArg (fun q => q.2.1) heq).symm, (congrArg (fun q => q.2.2) heq).symm⟩⟩
      simp [hne]
    rw [hsum, mul_zero]

/-- **Step 2 (Eq. (3), `paper.md:102-105`)**: applying the XOR oracle `O_f` to `|ψ_A'⟩ ⊗ |ψ_B'⟩`
produces `|ψ_AB⟩ = (MN)^{-1/2} ∑_{i,j} |i⟩|a_i⟩|j⟩|a_i ⊕ b_j⟩`. -/
theorem step2_psiAB_eq_sum {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    psiAB a b =
      (((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin M, ∑ j : Fin N, ket ((indexBits i, a i), (indexBits j, a i + b j)) := by
  rw [psiAB_eq_xorOracle, step2_prodState_eq_sum, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact xorOracleOp_ket (indexBits i) (a i) (indexBits j) (b j)

/-- Amplitude formula for `|ψ_AB⟩`. -/
theorem psiAB_apply {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) (p : JointReg M N r) :
    (psiAB a b).ofLp p =
      if ∃ i : Fin M, ∃ j : Fin N,
          indexBits i = p.1.1 ∧ a i = p.1.2 ∧ indexBits j = p.2.1 ∧ a i + b j = p.2.2 then
        (((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [psiAB_eq_xorOracle, xorOracleOp_apply, prodState_encodedState_apply]
  by_cases h : (∃ i : Fin M, indexBits i = p.1.1 ∧ a i = p.1.2) ∧
      (∃ j : Fin N, indexBits j = p.2.1 ∧ b j = p.1.2 + p.2.2)
  · rcases h with ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩
    have h1 : (∃ i : Fin M, indexBits i = p.1.1 ∧ a i = p.1.2) ∧
        (∃ j : Fin N, indexBits j = p.2.1 ∧ b j = p.1.2 + p.2.2) :=
      ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩
    have h2 : ∃ i : Fin M, ∃ j : Fin N,
        indexBits i = p.1.1 ∧ a i = p.1.2 ∧ indexBits j = p.2.1 ∧ a i + b j = p.2.2 := by
      refine ⟨i, j, hi1, hi2, hj1, ?_⟩
      rw [hi2, hj2, BitString.add_cancel_left]
    simp only [h1, h2, and_self, ↓reduceIte]
  · have h2 : ¬∃ i : Fin M, ∃ j : Fin N,
        indexBits i = p.1.1 ∧ a i = p.1.2 ∧ indexBits j = p.2.1 ∧ a i + b j = p.2.2 := by
      rintro ⟨i, j, hi1, hi2, hj1, hxor⟩
      apply h
      refine ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, ?_⟩⟩
      rw [← hi2, ← hxor, BitString.add_cancel_left]
    simp only [h, h2, ↓reduceIte]

/-- `|ψ_AB⟩` has unit norm whenever `0 < M` and `0 < N`. -/
theorem norm_psiAB {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    ‖psiAB a b‖ = 1 := by
  rw [psiAB_eq_xorOracle, LinearIsometryEquiv.norm_map, norm_prodState,
    norm_encodedState hM, norm_encodedState hN, mul_one]

/-- **Step 3 (Eq. (4), `paper.md:115-120`)**: applying `O_A ⊗ I` to the honest state `|ψ_AB⟩`
uncomputes `D_a` to `|0⟩^{⊗ r}`, yielding
`|ψ_AB'⟩ = (MN)^{-1/2} ∑_{i,j} |i⟩|0⟩|j⟩|a_i ⊕ b_j⟩`. -/
theorem step3_psiAB'_eq_sum {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    psiAB' a b =
      (((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin M, ∑ j : Fin N,
          ket ((indexBits i, (0 : BitString r)), (indexBits j, a i + b j)) := by
  rw [psiAB'_eq_checkOp, step2_psiAB_eq_sum, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [checkOp_ket, addrLookup_indexBits, BitString.add_self]

/-- Amplitude formula for `|ψ_AB'⟩`. -/
theorem psiAB'_apply {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) (p : JointReg M N r) :
    (psiAB' a b).ofLp p =
      if ∃ i : Fin M, ∃ j : Fin N,
          indexBits i = p.1.1 ∧ p.1.2 = 0 ∧ indexBits j = p.2.1 ∧ a i + b j = p.2.2 then
        (((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [psiAB'_eq_checkOp, checkOp_apply, psiAB_apply]
  by_cases h : ∃ i : Fin M, ∃ j : Fin N,
      indexBits i = p.1.1 ∧ a i = p.1.2 + addrLookup a p.1.1 ∧
      indexBits j = p.2.1 ∧ a i + b j = p.2.2
  · rcases h with ⟨i, j, hi1, hi2, hj1, hxor⟩
    have h1 : ∃ i : Fin M, ∃ j : Fin N,
        indexBits i = p.1.1 ∧ a i = p.1.2 + addrLookup a p.1.1 ∧
        indexBits j = p.2.1 ∧ a i + b j = p.2.2 := ⟨i, j, hi1, hi2, hj1, hxor⟩
    have hp12 : p.1.2 = 0 := by
      rw [← hi1, addrLookup_indexBits] at hi2
      have h0 : p.1.2 + a i + a i = a i + a i := congrArg (· + a i) hi2.symm
      simpa using h0
    have h2 : ∃ i : Fin M, ∃ j : Fin N,
        indexBits i = p.1.1 ∧ p.1.2 = 0 ∧ indexBits j = p.2.1 ∧ a i + b j = p.2.2 :=
      ⟨i, j, hi1, hp12, hj1, hxor⟩
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬∃ i : Fin M, ∃ j : Fin N,
        indexBits i = p.1.1 ∧ p.1.2 = 0 ∧ indexBits j = p.2.1 ∧ a i + b j = p.2.2 := by
      rintro ⟨i, j, hi1, hp12, hj1, hxor⟩
      apply h
      refine ⟨i, j, hi1, ?_, hj1, hxor⟩
      rw [hp12, zero_add, ← hi1, addrLookup_indexBits]
    simp only [h, h2, ↓reduceIte]

/-- `|ψ_AB'⟩` has unit norm whenever `0 < M` and `0 < N`. -/
theorem norm_psiAB' {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    ‖psiAB' a b‖ = 1 := by
  rw [psiAB'_eq_checkOp, LinearIsometryEquiv.norm_map, norm_psiAB hM hN]

/-- **Honest Step 3 verification passes with probability `1` (`paper.md:120`)**: measuring Alice's
data register `D_a` on `|ψ_AB'⟩` yields `|0⟩^{⊗ r}` with certainty. -/
theorem step3_honest_check_prob_eq_one {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    measureProb (psiAB' a b) (dataAZeroSet M N r) = 1 := by
  have hcompl : measureProb (psiAB' a b) (dataAZeroSet M N r)ᶜ = 0 := by
    rw [measureProb]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp0 : p.1.2 ≠ 0 := by
      intro h0
      exact (Finset.mem_compl.mp hp) ((mem_dataAZeroSet p).mpr h0)
    have hnot : ¬∃ i : Fin M, ∃ j : Fin N,
        indexBits i = p.1.1 ∧ p.1.2 = 0 ∧ indexBits j = p.2.1 ∧ a i + b j = p.2.2 := by
      rintro ⟨_, _, _, h0, _, _⟩
      exact hp0 h0
    rw [psiAB'_apply]
    simp only [hnot, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
  have hc := measureProb_compl (psiAB' a b) (dataAZeroSet M N r)
  rw [hcompl, norm_psiAB' hM hN, one_pow] at hc
  linarith

/-- **Positive soundness of Step 3 against `D_a`-tampering**: if the returned state `ψ` has zero
amplitude on the encoded graph subspace `{(addr, a[addr])}` (every basis component has
`da ≠ addrLookup a ia`), then after `O_A ⊗ I` Alice measures `D_a = |0⟩^{⊗ r}` with probability
`0` (hence detects tampering with probability `‖ψ‖²`). -/
theorem step3_tampered_dataA_detected {M N r : ℕ} (a : Fin M → BitString r)
    (ψ : EuclideanSpace ℂ (JointReg M N r))
    (htamper : ∀ p : JointReg M N r, p.1.2 = addrLookup a p.1.1 → ψ.ofLp p = 0) :
    measureProb (checkOp a N ψ) (dataAZeroSet M N r) = 0 := by
  rw [measureProb]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp0 : p.1.2 = 0 := (mem_dataAZeroSet p).mp hp
  rw [checkOp_apply, hp0, zero_add, htamper _ rfl, norm_zero, zero_pow two_ne_zero]

/-! ### Step 4: Exact Counting Probability and Quantum Counting Angle -/

/-- **Step 4 measurement probability (`paper.md:128`)**: the total probability mass of basis states
with `D_b = |0⟩^{⊗ r}` in `|ψ_AB'⟩` equals `t / (M * N)`, where `t = gridIntersectionCount a b`. -/
theorem step4_measureProb_dataB_zero {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    measureProb (psiAB' a b) (dataBZeroSet M N r) =
      (gridIntersectionCount a b : ℝ) / ((M : ℝ) * N) := by
  let f : Fin M × Fin N → JointReg M N r :=
    fun q => ((indexBits q.1, (0 : BitString r)), (indexBits q.2, a q.1 + b q.2))
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hi : i₁ = i₂ := indexBits_injective (congrArg (fun p => p.1.1) h)
    have hj : j₁ = j₂ := indexBits_injective (congrArg (fun p => p.2.1) h)
    exact Prod.ext hi hj
  let S : Finset (Fin M × Fin N) :=
    Finset.univ.filter fun q : Fin M × Fin N => a q.1 = b q.2
  have hsub : S.image f ⊆ dataBZeroSet M N r := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact (mem_dataBZeroSet _).mpr ((bitString_add_eq_zero_iff _ _).mpr (Finset.mem_filter.mp hq).2)
  rw [measureProb, ← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
    have hterm : ∀ q ∈ S, ‖(psiAB' a b).ofLp (f q)‖ ^ 2 = ((M : ℝ) * N)⁻¹ := by
      intro q _
      have hex : ∃ i : Fin M, ∃ j : Fin N,
          indexBits i = (f q).1.1 ∧ (f q).1.2 = 0 ∧ indexBits j = (f q).2.1 ∧
          a i + b j = (f q).2.2 := ⟨q.1, q.2, rfl, rfl, rfl, rfl⟩
      rw [psiAB'_apply]
      simp only [hex, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (M : ℝ) * N)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
      gridIntersectionCount_eq_card_eq]
  · intro p hp hnot
    have hp2 : p.2.2 = 0 := (mem_dataBZeroSet p).mp hp
    have hzero : ¬∃ i : Fin M, ∃ j : Fin N,
        indexBits i = p.1.1 ∧ p.1.2 = 0 ∧ indexBits j = p.2.1 ∧ a i + b j = p.2.2 := by
      rintro ⟨i, j, hi1, hp12, hj1, hxor⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨(i, j), ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (bitString_add_eq_zero_iff _ _).mp (hxor.trans hp2)⟩
      · exact Prod.ext (Prod.ext hi1 hp12.symm) (Prod.ext hj1 hxor)
    rw [psiAB'_apply]
    simp only [hzero, ↓reduceIte, norm_zero, zero_pow two_ne_zero]

/-- **Step 4 intersection criterion (`paper.md:128`)**: `D_b = |0⟩^{⊗ r}` has positive probability
in `|ψ_AB'⟩` if and only if the grid sets `Set.range a` and `Set.range b` intersect. -/
theorem step4_intersection_iff_prob_pos {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    0 < measureProb (psiAB' a b) (dataBZeroSet M N r) ↔
      geometricIntersection (Set.range a) (Set.range b) := by
  rw [step4_measureProb_dataB_zero hM hN,
    div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (M : ℝ) * N),
    Nat.cast_pos, gridIntersectionCount_pos_iff_geometricIntersection]

/-- Boolean marking oracle on `Fin (M * N)` identifying pairs `(i, j)` with `a_i ⊕ b_j = 0`,
matching the quantum-counting search space of Step 4 (`paper.md:128`). -/
def interOraclePred {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) : Fin (M * N) → Bool :=
  fun k => decide (a (finProdFinEquiv.symm k).1 + b (finProdFinEquiv.symm k).2 = 0)

/-- The Hamming weight of `interOraclePred a b` equals `gridIntersectionCount a b`. -/
theorem weight_interOraclePred {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    BitString.weight (interOraclePred a b) = gridIntersectionCount a b := by
  rw [BitString.weight, gridIntersectionCount_eq_card_eq]
  refine Finset.card_bij (fun k _ => finProdFinEquiv.symm k) ?_ ?_ ?_
  · intro k hk
    have h := (Finset.mem_filter.mp hk).2
    simp only [interOraclePred, decide_eq_true_eq, bitString_add_eq_zero_iff] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  · intro k₁ _ k₂ _ h
    exact finProdFinEquiv.symm.injective h
  · intro q hq
    refine ⟨finProdFinEquiv q, ?_, finProdFinEquiv.symm_apply_apply q⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [interOraclePred, Equiv.symm_apply_apply, decide_eq_true_eq,
      bitString_add_eq_zero_iff]
    exact (Finset.mem_filter.mp hq).2

/-- **Quantum counting angle identity (`paper.md:128`, Brassard–Høyer–Tapp 1998)**:
`sin² θ = t / (M * N)` for the Grover/quantum-counting angle `θ = searchAngle (M * N) t`. -/
theorem sin_sq_searchAngle_inter {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    Real.sin (searchAngle (M * N) (gridIntersectionCount a b)) ^ 2 =
      (gridIntersectionCount a b : ℝ) / ((M : ℝ) * N) := by
  rw [sin_searchAngle (gridIntersectionCount_le a b), Real.sq_sqrt (by positivity), Nat.cast_mul]

/-- **Exact Brassard–Høyer–Tapp count recovery formula**:
`t = M * N * sin² θ`, where `θ = searchAngle (M * N) t`. -/
theorem gridIntersectionCount_eq_mul_sin_sq {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    (gridIntersectionCount a b : ℝ) =
      ((M : ℝ) * N) * Real.sin (searchAngle (M * N) (gridIntersectionCount a b)) ^ 2 := by
  rw [sin_sq_searchAngle_inter]
  have hMN : (M : ℝ) * N ≠ 0 := by positivity
  field_simp [hMN]

/-- The quantum-counting angle `θ` is strictly positive if and only if the two grid sets
intersect. -/
theorem searchAngle_inter_pos_iff {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    0 < searchAngle (M * N) (gridIntersectionCount a b) ↔
      geometricIntersection (Set.range a) (Set.range b) := by
  rw [← gridIntersectionCount_pos_iff_geometricIntersection, searchAngle]
  have hMN : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by positivity
  constructor
  · intro hpos
    by_contra h0
    have hzero : gridIntersectionCount a b = 0 := Nat.eq_zero_of_not_pos h0
    simp [hzero] at hpos
  · intro ht
    have hsqrt : 0 < Real.sqrt ((gridIntersectionCount a b : ℝ) / ((M * N : ℕ) : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr ht) hMN)
    exact Real.arcsin_pos.mpr hsqrt

/-- **Step 4 Grover rotation probability (`paper.md:128`)**: after `k` Grover iterations on the
`M * N`-state search space with marking predicate `interOraclePred a b`, the total probability of
measuring a matching pair `(i, j)` (`a_i ⊕ b_j = 0`) equals `sin²((2k + 1) θ)`. -/
theorem step4_grover_marked_prob {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) (k : ℕ) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin (M * N) => interOraclePred a b idx = true),
        regProb (Cslib.Quantum.run (grover (M * N)) (uniform (M * N)) (interOraclePred a b) k)
          idx) =
      Real.sin ((2 * k + 1) * searchAngle (M * N) (gridIntersectionCount a b)) ^ 2 := by
  have hMN : 0 < M * N := Nat.mul_pos hM hN
  set x := interOraclePred a b
  have hw : BitString.weight x = gridIntersectionCount a b := weight_interOraclePred a b
  by_cases ht : gridIntersectionCount a b = 0
  · have hemp : Finset.univ.filter (fun idx : Fin (M * N) => x idx = true) = ∅ := by
      rw [← Finset.card_eq_zero]
      exact hw.trans ht
    rw [hemp, Finset.sum_empty, ht, searchAngle_zero, mul_zero, Real.sin_zero, zero_pow two_ne_zero]
  · have ht_pos : 0 < gridIntersectionCount a b := Nat.pos_of_ne_zero ht
    have hterm : ∀ idx ∈ Finset.univ.filter (fun idx : Fin (M * N) => x idx = true),
        regProb (Cslib.Quantum.run (grover (M * N)) (uniform (M * N)) x k) idx =
          Real.sin ((2 * k + 1) * searchAngle (M * N) (gridIntersectionCount a b)) ^ 2 /
            (gridIntersectionCount a b : ℝ) := by
      intro idx hidx
      have hx : x idx = true := (Finset.mem_filter.mp hidx).2
      rw [regProb_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit,
        Finset.sum_singleton]
      simp only [run_grover_of_weight hMN x k, groverControl_mk, ite_true, Bool.false_eq_true,
        ite_false, norm_zero, zero_pow two_ne_zero, hx, hw, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Finset.sum_const_zero, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    have hcard : #(Finset.univ.filter (fun idx : Fin (M * N) => x idx = true)) =
        gridIntersectionCount a b := hw
    rw [hcard, nsmul_eq_mul]
    have hne : (gridIntersectionCount a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
    field_simp [hne]

/-- Orthogonal good-subspace projection of `|ψ_AB'⟩` onto `D_b = |0⟩^{⊗ r}` (`dataBZeroSet`). -/
noncomputable def psiAB'Good {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    EuclideanSpace ℂ (JointReg M N r) :=
  WithLp.toLp 2 fun p : JointReg M N r => if p.2.2 = 0 then (psiAB' a b).ofLp p else 0

/-- Orthogonal bad-subspace projection of `|ψ_AB'⟩` onto `(dataBZeroSet)ᶜ` (`D_b ≠ |0⟩^{⊗ r}`). -/
noncomputable def psiAB'Bad {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    EuclideanSpace ℂ (JointReg M N r) :=
  WithLp.toLp 2 fun p : JointReg M N r => if p.2.2 = 0 then 0 else (psiAB' a b).ofLp p

/-- Orthogonal decomposition `|ψ_AB'⟩ = |ψ_bad⟩ + |ψ_good⟩` with respect to `D_b = |0⟩^{⊗ r}`. -/
theorem psiAB'_eq_bad_add_good {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    psiAB' a b = psiAB'Bad a b + psiAB'Good a b := by
  ext p
  simp only [psiAB'Bad, psiAB'Good, PiLp.add_apply]
  split_ifs <;> ring

/-- The good and bad projections of `|ψ_AB'⟩` are orthogonal. -/
theorem inner_psiAB'Bad_psiAB'Good {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    inner ℂ (psiAB'Bad a b) (psiAB'Good a b) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [psiAB'Bad, psiAB'Good, WithLp.ofLp_toLp, RCLike.inner_apply]
  split_ifs <;> simp

/-- Squared norm of the good projection `psiAB'Good a b` equals `t / (M * N)`. -/
theorem norm_sq_psiAB'Good {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    ‖psiAB'Good a b‖ ^ 2 = (gridIntersectionCount a b : ℝ) / ((M : ℝ) * N) := by
  rw [← step4_measureProb_dataB_zero hM hN a b, measureProb, EuclideanSpace.norm_sq_eq]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : JointReg M N r => p.2.2 = 0)]
  have hzero :
      ∑ p ∈ Finset.univ.filter (fun p : JointReg M N r => ¬p.2.2 = 0),
          ‖(psiAB'Good a b).ofLp p‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hne : p.2.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    simp [psiAB'Good, hne]
  rw [hzero, add_zero]
  have hsub : Finset.univ.filter (fun p : JointReg M N r => p.2.2 = 0) = dataBZeroSet M N r := by
    ext p
    simp [mem_dataBZeroSet]
  rw [hsub]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : p.2.2 = 0 := (mem_dataBZeroSet p).mp hp
  simp [psiAB'Good, hp0]

theorem psiAB'Good_apply {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) (p : JointReg M N r) :
    (psiAB'Good a b).ofLp p = if p.2.2 = 0 then (psiAB' a b).ofLp p else 0 := by
  simp [psiAB'Good]

theorem psiAB'Bad_apply {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) (p : JointReg M N r) :
    (psiAB'Bad a b).ofLp p = if p.2.2 = 0 then 0 else (psiAB' a b).ofLp p := by
  simp [psiAB'Bad]

/-- Phase-flip oracle `S_χ` on `JointReg M N r` negating basis states with `D_b = |0⟩^{⊗ r}`. -/
noncomputable def dataBZeroPhaseFlip (M N r : ℕ) :
    EuclideanSpace ℂ (JointReg M N r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (JointReg M N r) :=
  QuantumQuery.phaseFlip (fun p : JointReg M N r => p.2.2 = 0)

theorem dataBZeroPhaseFlip_apply (M N r : ℕ)
    (v : EuclideanSpace ℂ (JointReg M N r)) (p : JointReg M N r) :
    (dataBZeroPhaseFlip M N r v).ofLp p = if p.2.2 = 0 then -v.ofLp p else v.ofLp p := by
  simp only [dataBZeroPhaseFlip, QuantumQuery.phaseFlip_apply]

theorem dataBZeroPhaseFlip_psiAB'Bad {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    dataBZeroPhaseFlip M N r (psiAB'Bad a b) = psiAB'Bad a b := by
  ext p
  simp only [dataBZeroPhaseFlip, QuantumQuery.phaseFlip_apply, psiAB'Bad, WithLp.ofLp_toLp]
  split_ifs <;> simp

theorem dataBZeroPhaseFlip_psiAB'Good {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    dataBZeroPhaseFlip M N r (psiAB'Good a b) = -psiAB'Good a b := by
  ext p
  simp only [dataBZeroPhaseFlip, QuantumQuery.phaseFlip_apply, psiAB'Good, PiLp.neg_apply]
  split_ifs <;> simp

/-- **Direct Step 4 Grover iterate** on `|ψ_AB'⟩` (`paper.md:128`):
`G = (2 |ψ_AB'⟩⟨ψ_AB'| - I) ∘ S_{D_b = 0}`. -/
noncomputable def step4GroverOp {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    EuclideanSpace ℂ (JointReg M N r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (JointReg M N r) :=
  (dataBZeroPhaseFlip M N r).trans
    (QuantumQuery.reflectUnitVec (psiAB' a b) (norm_psiAB' hM hN a b))

theorem step4GroverOp_def {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    step4GroverOp hM hN a b =
      (dataBZeroPhaseFlip M N r).trans
        (QuantumQuery.reflectUnitVec (psiAB' a b) (norm_psiAB' hM hN a b)) := by
  rfl

/-- **Direct Step 4 Grover amplitude amplification on `|ψ_AB'⟩`**: after `k` applications of
`step4GroverOp` directly on `|ψ_AB'⟩`, measuring `D_b = |0⟩^{⊗ r}` succeeds with probability
`sin²((2k + 1) θ)`. -/
theorem step4GroverOp_pow_measureProb {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) (k : ℕ) :
    measureProb (((step4GroverOp hM hN a b) ^ k) (psiAB' a b)) (dataBZeroSet M N r) =
      Real.sin ((2 * k + 1) * searchAngle (M * N) (gridIntersectionCount a b)) ^ 2 := by
  set t := gridIntersectionCount a b
  have ht_le : t ≤ M * N := gridIntersectionCount_le a b
  have hprob : (t : ℝ) / ((M : ℝ) * N) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast ht_le
  by_cases ht0 : t = 0
  · have hgood0 : psiAB'Good a b = 0 := by
      have hsq : ‖psiAB'Good a b‖ ^ 2 = 0 := by
        rw [norm_sq_psiAB'Good hM hN a b]
        change (t : ℝ) / ((M : ℝ) * N) = 0
        rw [ht0]
        simp
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (psiAB'Good a b)])
    have hS : dataBZeroPhaseFlip M N r (psiAB' a b) = psiAB' a b := by
      rw [psiAB'_eq_bad_add_good, hgood0, add_zero, dataBZeroPhaseFlip_psiAB'Bad]
    have hG : step4GroverOp hM hN a b (psiAB' a b) = psiAB' a b := by
      rw [step4GroverOp, LinearIsometryEquiv.trans_apply, hS, QuantumQuery.reflectUnitVec_self]
    have hpow : ∀ m : ℕ, ((step4GroverOp hM hN a b) ^ m) (psiAB' a b) = psiAB' a b := by
      intro m
      induction m with
      | zero => rfl
      | succ s ih =>
        rw [pow_succ']
        change step4GroverOp hM hN a b (((step4GroverOp hM hN a b) ^ s) (psiAB' a b)) = psiAB' a b
        rw [ih, hG]
    rw [hpow k, step4_measureProb_dataB_zero hM hN a b]
    change (t : ℝ) / ((M : ℝ) * N) =
      Real.sin ((2 * k + 1) * searchAngle (M * N) t) ^ 2
    rw [ht0, searchAngle_zero]
    simp
  · by_cases htMN : t = M * N
    · have hbad0 : psiAB'Bad a b = 0 := by
        have hsq_bad : ‖psiAB'Bad a b‖ ^ 2 = 0 := by
          have hpyth : ‖psiAB' a b‖ ^ 2 = ‖psiAB'Bad a b‖ ^ 2 + ‖psiAB'Good a b‖ ^ 2 := by
            have horth' : inner ℂ (psiAB'Good a b) (psiAB'Bad a b) = 0 := by
              rw [← inner_conj_symm, inner_psiAB'Bad_psiAB'Good, map_zero]
            have hc : (inner ℂ (psiAB' a b) (psiAB' a b) : ℂ) =
                (inner ℂ (psiAB'Bad a b) (psiAB'Bad a b) : ℂ) +
                  (inner ℂ (psiAB'Good a b) (psiAB'Good a b) : ℂ) := by
              rw [psiAB'_eq_bad_add_good a b, inner_add_left, inner_add_right, inner_add_right,
                inner_psiAB'Bad_psiAB'Good, horth']
              ring
            have hr := congrArg Complex.re hc
            simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
              ← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re] at hr
            exact hr
          rw [norm_psiAB' hM hN a b, one_pow, norm_sq_psiAB'Good hM hN a b] at hpyth
          have hone : (t : ℝ) / ((M : ℝ) * N) = 1 := by
            rw [htMN, Nat.cast_mul, div_self (by positivity)]
          change 1 = ‖psiAB'Bad a b‖ ^ 2 + (t : ℝ) / ((M : ℝ) * N) at hpyth
          linarith
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (psiAB'Bad a b)])
      have hS : dataBZeroPhaseFlip M N r (psiAB' a b) = -psiAB' a b := by
        rw [psiAB'_eq_bad_add_good, hbad0, zero_add, dataBZeroPhaseFlip_psiAB'Good]
      have hG : step4GroverOp hM hN a b (psiAB' a b) = -psiAB' a b := by
        rw [step4GroverOp, LinearIsometryEquiv.trans_apply, hS, map_neg,
          QuantumQuery.reflectUnitVec_self]
      have hpow : ∀ m : ℕ, ((step4GroverOp hM hN a b) ^ m) (psiAB' a b) =
          ((-1 : ℂ) ^ m) • psiAB' a b := by
        intro m
        induction m with
        | zero => simp
        | succ s ih =>
          rw [pow_succ']
          change step4GroverOp hM hN a b (((step4GroverOp hM hN a b) ^ s) (psiAB' a b)) = _
          rw [ih, map_smul, hG, smul_neg, pow_succ', neg_one_mul, neg_smul]
      rw [hpow k, measureProb]
      have hterm : ∀ p : JointReg M N r,
          ‖(((-1 : ℂ) ^ k) • psiAB' a b).ofLp p‖ ^ 2 = ‖(psiAB' a b).ofLp p‖ ^ 2 := by
        intro p
        simp [PiLp.smul_apply, norm_pow]
      rw [Finset.sum_congr rfl fun p _ => hterm p, ← measureProb,
        step4_measureProb_dataB_zero hM hN a b]
      change (t : ℝ) / ((M : ℝ) * N) =
        Real.sin ((2 * k + 1) * searchAngle (M * N) t) ^ 2
      rw [htMN, searchAngle_self (Nat.mul_pos hM hN),
        show ((2 * (k : ℝ) + 1) * (Real.pi / 2)) = Real.pi / 2 + (k : ℝ) * Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_pow, one_pow, mul_one,
        show ((-1 : ℝ) ^ k) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        Nat.cast_mul, div_self (by positivity)]
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have ht_lt : t < M * N := lt_of_le_of_ne ht_le htMN
      have hgood_sq : ‖psiAB'Good a b‖ ^ 2 = (t : ℝ) / ((M : ℝ) * N) :=
        norm_sq_psiAB'Good hM hN a b
      have hbad_sq : ‖psiAB'Bad a b‖ ^ 2 = 1 - (t : ℝ) / ((M : ℝ) * N) := by
        have hpyth : ‖psiAB' a b‖ ^ 2 = ‖psiAB'Bad a b‖ ^ 2 + ‖psiAB'Good a b‖ ^ 2 := by
          have horth' : inner ℂ (psiAB'Good a b) (psiAB'Bad a b) = 0 := by
            rw [← inner_conj_symm, inner_psiAB'Bad_psiAB'Good, map_zero]
          have hc : (inner ℂ (psiAB' a b) (psiAB' a b) : ℂ) =
              (inner ℂ (psiAB'Bad a b) (psiAB'Bad a b) : ℂ) +
                (inner ℂ (psiAB'Good a b) (psiAB'Good a b) : ℂ) := by
            rw [psiAB'_eq_bad_add_good a b, inner_add_left, inner_add_right, inner_add_right,
              inner_psiAB'Bad_psiAB'Good, horth']
            ring
          have hr := congrArg Complex.re hc
          simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
            ← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re] at hr
          exact hr
        rw [norm_psiAB' hM hN a b, one_pow, hgood_sq] at hpyth
        linarith
      have hc_pos : 0 < Real.sqrt (1 - (t : ℝ) / ((M : ℝ) * N)) :=
        Real.sqrt_pos.mpr (by
          rw [sub_pos, div_lt_one (by positivity)]
          exact_mod_cast ht_lt)
      have hs_pos : 0 < Real.sqrt ((t : ℝ) / ((M : ℝ) * N)) :=
        Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr ht_pos) (by positivity))
      let ψ₀ : EuclideanSpace ℂ (JointReg M N r) :=
        (((Real.sqrt (1 - (t : ℝ) / ((M : ℝ) * N)))⁻¹ : ℝ) : ℂ) • psiAB'Bad a b
      let ψ₁ : EuclideanSpace ℂ (JointReg M N r) :=
        (((Real.sqrt ((t : ℝ) / ((M : ℝ) * N)))⁻¹ : ℝ) : ℂ) • psiAB'Good a b
      have hψ0_norm : ‖ψ₀‖ = 1 := by
        have hbad_norm : ‖psiAB'Bad a b‖ = Real.sqrt (1 - (t : ℝ) / ((M : ℝ) * N)) := by
          have := Real.sqrt_sq (norm_nonneg (psiAB'Bad a b))
          rw [hbad_sq] at this
          exact this.symm
        dsimp only [ψ₀]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hbad_norm,
          inv_mul_cancel₀ hc_pos.ne']
      have hψ1_norm : ‖ψ₁‖ = 1 := by
        have hgood_norm : ‖psiAB'Good a b‖ = Real.sqrt ((t : ℝ) / ((M : ℝ) * N)) := by
          have := Real.sqrt_sq (norm_nonneg (psiAB'Good a b))
          rw [hgood_sq] at this
          exact this.symm
        dsimp only [ψ₁]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hgood_norm,
          inv_mul_cancel₀ hs_pos.ne']
      have hψ01_orth : inner ℂ ψ₀ ψ₁ = 0 := by
        dsimp only [ψ₀, ψ₁]
        rw [inner_smul_left, inner_smul_right, inner_psiAB'Bad_psiAB'Good, mul_zero, mul_zero]
      have hS0 : dataBZeroPhaseFlip M N r ψ₀ = ψ₀ := by
        dsimp only [ψ₀]
        rw [map_smul, dataBZeroPhaseFlip_psiAB'Bad]
      have hS1 : dataBZeroPhaseFlip M N r ψ₁ = -ψ₁ := by
        dsimp only [ψ₁]
        rw [map_smul, dataBZeroPhaseFlip_psiAB'Good, smul_neg]
      let θ := searchAngle (M * N) t
      have hθ_sin : Real.sin θ = Real.sqrt ((t : ℝ) / ((M : ℝ) * N)) := by
        dsimp only [θ]
        rw [sin_searchAngle ht_le, Nat.cast_mul]
      have hθ_cos : Real.cos θ = Real.sqrt (1 - (t : ℝ) / ((M : ℝ) * N)) := by
        dsimp only [θ]
        rw [cos_searchAngle, Nat.cast_mul]
      have ha0_eq : psiAB' a b = (Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁ := by
        dsimp only [ψ₀, ψ₁]
        rw [hθ_cos, hθ_sin, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hc_pos.ne', mul_inv_cancel₀ hs_pos.ne',
          Complex.ofReal_one, one_smul, one_smul, ← psiAB'_eq_bad_add_good]
      have hgrover := QuantumQuery.grover_iterate_pow ψ₀ ψ₁ θ hψ0_norm hψ1_norm hψ01_orth
        (dataBZeroPhaseFlip M N r) hS0 hS1
      dsimp only at hgrover
      let a0' : EuclideanSpace ℂ (JointReg M N r) :=
        (Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁
      have ha0' : ‖a0'‖ = 1 := by dsimp only [a0']; rw [← ha0_eq]; exact norm_psiAB' hM hN a b
      have hG_match : step4GroverOp hM hN a b =
          (dataBZeroPhaseFlip M N r).trans (QuantumQuery.reflectUnitVec a0' ha0') := by
        dsimp only [step4GroverOp]
        congr 1
        ext v p
        simp [QuantumQuery.reflectUnitVec_apply, a0', ha0_eq]
      have hpow_state : ((step4GroverOp hM hN a b) ^ k) (psiAB' a b) =
          (Real.cos ((2 * k + 1 : ℝ) * θ) : ℂ) • ψ₀ +
            (Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • ψ₁ := by
        calc ((step4GroverOp hM hN a b) ^ k) (psiAB' a b)
            = ((dataBZeroPhaseFlip M N r).trans (QuantumQuery.reflectUnitVec a0' ha0') ^ k)
                (psiAB' a b) := by rw [hG_match]
          _ = ((dataBZeroPhaseFlip M N r).trans (QuantumQuery.reflectUnitVec a0' ha0') ^ k) a0' :=
              congrArg _ ha0_eq
          _ = _ := hgrover k
      have hψ0_bad : ∀ p ∈ dataBZeroSet M N r, ψ₀.ofLp p = 0 := by
        intro p hp
        have hp0 : p.2.2 = 0 := (mem_dataBZeroSet p).mp hp
        simp [ψ₀, psiAB'Bad, hp0]
      have hψ1_good : ∀ p ∉ dataBZeroSet M N r, ψ₁.ofLp p = 0 := by
        intro p hp
        have hpne : p.2.2 ≠ 0 := fun h0 => hp ((mem_dataBZeroSet p).mpr h0)
        simp [ψ₁, psiAB'Good, hpne]
      rw [hpow_state, measureProb]
      have hmatch :
          ∑ p ∈ dataBZeroSet M N r,
              ‖((Real.cos ((2 * k + 1 : ℝ) * θ) : ℂ) • ψ₀ +
                (Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • ψ₁).ofLp p‖ ^ 2 =
            ∑ p ∈ dataBZeroSet M N r,
              ‖((Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • ψ₁).ofLp p‖ ^ 2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp [PiLp.add_apply, PiLp.smul_apply, hψ0_bad p hp]
      have hcompl_zero :
          ∑ p ∈ Finset.univ.filter (fun p : JointReg M N r => ¬p.2.2 = 0),
              ‖((Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • ψ₁).ofLp p‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpne : p ∉ dataBZeroSet M N r := by
          intro hmem
          exact (Finset.mem_filter.mp hp).2 ((mem_dataBZeroSet p).mp hmem)
        simp [PiLp.smul_apply, hψ1_good p hpne]
      have hfilt : Finset.univ.filter (fun p : JointReg M N r => p.2.2 = 0) =
          dataBZeroSet M N r := by
        ext p
        simp [mem_dataBZeroSet]
      have hfull :
          (∑ p ∈ dataBZeroSet M N r,
              ‖((Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • ψ₁).ofLp p‖ ^ 2) +
            ∑ p ∈ Finset.univ.filter (fun p : JointReg M N r => ¬p.2.2 = 0),
              ‖((Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • ψ₁).ofLp p‖ ^ 2 =
            ‖(Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • ψ₁‖ ^ 2 := by
        rw [← hfilt, Finset.sum_filter_add_sum_filter_not, ← EuclideanSpace.norm_sq_eq]
      rw [hcompl_zero, add_zero] at hfull
      rw [hmatch, hfull, norm_smul, hψ1_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private noncomputable def ctrlApply {P : ℕ} {ι : Type*} [Fintype ι]
    (U : Fin P → (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)) :
    EuclideanSpace ℂ (Fin P × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin P × ι) where
  toFun v := WithLp.toLp 2 fun pq =>
    ((U pq.1) (WithLp.toLp 2 fun q => v.ofLp (pq.1, q))).ofLp pq.2
  invFun v := WithLp.toLp 2 fun pq =>
    (((U pq.1).symm) (WithLp.toLp 2 fun q => v.ofLp (pq.1, q))).ofLp pq.2
  map_add' v w := by
    ext ⟨j, q⟩
    simp only [PiLp.add_apply]
    rw [show (WithLp.toLp 2 fun q' => v.ofLp (j, q') + w.ofLp (j, q')) =
        (WithLp.toLp 2 fun q' => v.ofLp (j, q')) +
          (WithLp.toLp 2 fun q' => w.ofLp (j, q')) by ext q'; simp,
      map_add, PiLp.add_apply]
  map_smul' c v := by
    ext ⟨j, q⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (WithLp.toLp 2 fun q' => c * v.ofLp (j, q')) =
        c • (WithLp.toLp 2 fun q' => v.ofLp (j, q')) by ext q'; simp,
      map_smul, PiLp.smul_apply, smul_eq_mul]
  left_inv v := by
    ext ⟨j, q⟩
    have hsub : (WithLp.toLp 2 fun q' =>
        ((U j) (WithLp.toLp 2 fun q'' => v.ofLp (j, q''))).ofLp q') =
        (U j) (WithLp.toLp 2 fun q'' => v.ofLp (j, q'')) := by ext q'; simp
    simp [hsub]
  right_inv v := by
    ext ⟨j, q⟩
    have hsub : (WithLp.toLp 2 fun q' =>
        (((U j).symm) (WithLp.toLp 2 fun q'' => v.ofLp (j, q''))).ofLp q') =
        ((U j).symm) (WithLp.toLp 2 fun q'' => v.ofLp (j, q'')) := by ext q'; simp
    simp [hsub]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    let vj : EuclideanSpace ℂ ι := WithLp.toLp 2 fun q => v.ofLp (j, q)
    have hnorm : ∑ q : ι, ‖(U j vj).ofLp q‖ ^ 2 = ∑ q : ι, ‖vj.ofLp q‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
    simpa [vj] using hnorm

private noncomputable def qftInvLeftOp {P : ℕ} (hP : 1 ≤ P) (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ (Fin P × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin P × ι) where
  toFun v := WithLp.toLp 2 fun pq =>
    ((QuantumQuery.qftUnitary hP).symm (WithLp.toLp 2 fun j => v.ofLp (j, pq.2))).ofLp pq.1
  invFun v := WithLp.toLp 2 fun pq =>
    (QuantumQuery.qftUnitary hP (WithLp.toLp 2 fun j => v.ofLp (j, pq.2))).ofLp pq.1
  map_add' v w := by
    ext ⟨y, q⟩
    simp only [PiLp.add_apply]
    rw [show (WithLp.toLp 2 fun j => v.ofLp (j, q) + w.ofLp (j, q)) =
        (WithLp.toLp 2 fun j => v.ofLp (j, q)) +
          (WithLp.toLp 2 fun j => w.ofLp (j, q)) by ext j; simp,
      map_add, PiLp.add_apply]
  map_smul' c v := by
    ext ⟨y, q⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (WithLp.toLp 2 fun j => c * v.ofLp (j, q)) =
        c • (WithLp.toLp 2 fun j => v.ofLp (j, q)) by ext j; simp,
      map_smul, PiLp.smul_apply, smul_eq_mul]
  left_inv v := by
    ext ⟨y, q⟩
    have hsub : (WithLp.toLp 2 fun j =>
        ((QuantumQuery.qftUnitary hP).symm (WithLp.toLp 2 fun j' => v.ofLp (j', q))).ofLp j) =
        (QuantumQuery.qftUnitary hP).symm (WithLp.toLp 2 fun j' => v.ofLp (j', q)) := by
      ext j; simp
    simp [hsub]
  right_inv v := by
    ext ⟨y, q⟩
    have hsub : (WithLp.toLp 2 fun j =>
        (QuantumQuery.qftUnitary hP (WithLp.toLp 2 fun j' => v.ofLp (j', q))).ofLp j) =
        QuantumQuery.qftUnitary hP (WithLp.toLp 2 fun j' => v.ofLp (j', q)) := by
      ext j; simp
    simp [hsub]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    let vq : EuclideanSpace ℂ (Fin P) := WithLp.toLp 2 fun j => v.ofLp (j, q)
    have hnorm :
        ∑ y : Fin P, ‖((QuantumQuery.qftUnitary hP).symm vq).ofLp y‖ ^ 2 =
          ∑ y : Fin P, ‖vq.ofLp y‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
    simpa [vq] using hnorm

/-- **Direct Step 4 Quantum Phase Estimation (QPE) state** on `Fin P × JointReg M N r`:
prepares `(qftUnitary hP |0⟩) ⊗ |ψ_AB'⟩`, applies controlled powers `step4GroverOp ^ j`, and
applies the inverse QFT `(qftUnitary hP).symm ⊗ I` to the `P`-state counting register
(`paper.md:128`). -/
noncomputable def step4QpeState {M N r P : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) (hP : 1 ≤ P) :
    EuclideanSpace ℂ (Fin P × JointReg M N r) :=
  let initCount : EuclideanSpace ℂ (Fin P) :=
    QuantumQuery.qftUnitary hP (EuclideanSpace.single ⟨0, hP⟩ 1)
  let ctrlG := ctrlApply (fun j : Fin P => (step4GroverOp hM hN a b) ^ j.val)
  qftInvLeftOp hP (JointReg M N r) (ctrlG (prodState initCount (psiAB' a b)))

/-- Classical BHT count estimate `M * N * sin²(π y / P)` decoded from QPE counting outcome
`y : Fin P` (`paper.md:128`). -/
noncomputable def step4CountEstimate (M N P : ℕ) (y : Fin P) : ℝ :=
  (M : ℝ) * N * Real.sin (Real.pi * (y.val : ℝ) / P) ^ 2

theorem step4CountEstimate_def (M N P : ℕ) (y : Fin P) :
    step4CountEstimate M N P y = (M : ℝ) * N * Real.sin (Real.pi * (y.val : ℝ) / P) ^ 2 := by
  rfl

theorem step4QpeState_apply {M N r P : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) (hP : 1 ≤ P)
    (y : Fin P) (q : JointReg M N r) :
    (step4QpeState hM hN a b hP).ofLp (y, q) =
      (((P : ℝ)⁻¹ : ℂ) •
        ∑ j : Fin P, star (QuantumQuery.qftPhase P y.val j.val) •
          ((step4GroverOp hM hN a b) ^ j.val) (psiAB' a b)).ofLp q := by
  unfold step4QpeState
  simp only [qftInvLeftOp, ctrlApply, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    QuantumQuery.qftUnitary_symm_apply]
  have hprod : ∀ j : Fin P,
      (WithLp.toLp 2 fun q' =>
        (prodState (QuantumQuery.qftUnitary hP (EuclideanSpace.single ⟨0, hP⟩ 1))
          (psiAB' a b)).ofLp (j, q')) =
        (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • psiAB' a b := by
    intro j
    ext q'
    rw [WithLp.ofLp_toLp, prodState_apply, QuantumQuery.qftUnitary_single_zero, PiLp.smul_apply,
      smul_eq_mul]
  have hscale :
      (((Real.sqrt P)⁻¹ : ℝ) : ℂ) * (((Real.sqrt P)⁻¹ : ℝ) : ℂ) = ((P : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg P), Complex.ofReal_inv,
      Complex.ofReal_natCast]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ j : Fin P,
      star (QuantumQuery.qftPhase P y.val j.val) *
        (((step4GroverOp hM hN a b ^ j.val)
          (WithLp.toLp 2 fun q' =>
            (prodState (QuantumQuery.qftUnitary hP (EuclideanSpace.single ⟨0, hP⟩ 1))
              (psiAB' a b)).ofLp (j, q'))).ofLp q) =
        (((Real.sqrt P)⁻¹ : ℝ) : ℂ) *
          (star (QuantumQuery.qftPhase P y.val j.val) *
            ((step4GroverOp hM hN a b ^ j.val) (psiAB' a b)).ofLp q) := by
    intro j
    rw [hprod j, map_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, ← mul_assoc, hscale]

/-- **Direct Step 4 Quantum Counting theorem (Brassard–Høyer–Tapp 1998, `paper.md:128`)**:
running Quantum Phase Estimation on `step4GroverOp` applied directly to `|ψ_AB'⟩` with any
`P ≥ 1`-state counting register produces an estimate `step4CountEstimate M N P y` within
`2π √(t M N) / P + π² M N / P²` of the exact intersection count `t = gridIntersectionCount a b`
with probability at least `8 / π²`. -/
theorem step4_qpe_counting_prob_ge {M N r P : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) (hP : 1 ≤ P) :
    8 / Real.pi ^ 2 ≤
      measureProb (step4QpeState hM hN a b hP)
        (Finset.univ.filter fun pq : Fin P × JointReg M N r =>
          |step4CountEstimate M N P pq.1 - (gridIntersectionCount a b : ℝ)| ≤
            2 * Real.pi * Real.sqrt ((gridIntersectionCount a b : ℝ) * ((M : ℝ) * N)) / P +
              Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2) := by
  let _ : DecidableEq (Fin P × JointReg M N r) := instDecidableEqProd
  set t := gridIntersectionCount a b
  have ht_le : t ≤ M * N := gridIntersectionCount_le a b
  set probA : ℝ := (t : ℝ) / ((M : ℝ) * N)
  have ha_nn : 0 ≤ probA := by positivity
  have ha_le : probA ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast ht_le
  set θ : ℝ := Real.arcsin (Real.sqrt probA)
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hθ_sin : Real.sin θ = Real.sqrt probA :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg probA]) (Real.sqrt_le_one.mpr ha_le)
  have hθ_sin_sq : Real.sin θ ^ 2 = probA := by
    rw [hθ_sin, Real.sq_sqrt ha_nn]
  have hker := QuantumQuery.bhmt_qpe_prob_ge hP hθ0 hθpi
  dsimp only at hker
  simp only [Complex.ofReal_one, mul_one] at hker
  have hslice : ∀ y : Fin P,
      ∑ q : JointReg M N r, ‖(step4QpeState hM hN a b hP).ofLp (y, q)‖ ^ 2 =
        (1 / 2) * ((P : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin P,
            Complex.exp (Complex.I * (2 * (j.val : ℝ) * θ)) *
              star (QuantumQuery.qftPhase P y.val j.val)‖ ^ 2 +
          (P : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin P,
            Complex.exp (Complex.I * (2 * (-1 : ℝ) * (j.val : ℝ) * θ)) *
              star (QuantumQuery.qftPhase P y.val j.val)‖ ^ 2) := by
    intro y
    have hsum :
        ∑ q : JointReg M N r, ‖(step4QpeState hM hN a b hP).ofLp (y, q)‖ ^ 2 =
          ‖(((P : ℝ)⁻¹ : ℂ) • ∑ j : Fin P, star (QuantumQuery.qftPhase P y.val j.val) •
            ((step4GroverOp hM hN a b) ^ j.val) (psiAB' a b))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [step4QpeState_apply]
    rw [hsum]
    exact QuantumQuery.grover_qpe_slice_norm_sq (psiAB' a b) (psiAB'Bad a b) (psiAB'Good a b)
      (norm_psiAB' hM hN a b) (psiAB'_eq_bad_add_good a b) (inner_psiAB'Bad_psiAB'Good a b)
      (dataBZeroPhaseFlip M N r) (dataBZeroPhaseFlip_psiAB'Bad a b)
      (dataBZeroPhaseFlip_psiAB'Good a b) ha_nn ha_le (norm_sq_psiAB'Good hM hN a b) hP y
  let goodY : Finset (Fin P) := Finset.univ.filter fun y : Fin P =>
    |Real.sin (Real.pi * (y.val : ℝ) / P) ^ 2 - Real.sin θ ^ 2| ≤
      2 * Real.pi * Real.sin θ / P + Real.pi ^ 2 / (P : ℝ) ^ 2
  have hband : ∀ y ∈ goodY,
      |step4CountEstimate M N P y - (t : ℝ)| ≤
        2 * Real.pi * Real.sqrt ((t : ℝ) * ((M : ℝ) * N)) / P +
          Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2 := by
    intro y hy
    have hle := (Finset.mem_filter.mp hy).2
    have hMN : (0 : ℝ) < (M : ℝ) * N := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hMN.le
    have hlhs : (M : ℝ) * N * |Real.sin (Real.pi * (y.val : ℝ) / P) ^ 2 - Real.sin θ ^ 2| =
        |step4CountEstimate M N P y - (t : ℝ)| := by
      calc
        (M : ℝ) * N * |Real.sin (Real.pi * (y.val : ℝ) / P) ^ 2 - Real.sin θ ^ 2|
            = |(M : ℝ) * N| * |Real.sin (Real.pi * (y.val : ℝ) / P) ^ 2 - Real.sin θ ^ 2| := by
              rw [abs_of_nonneg hMN.le]
        _ = |(M : ℝ) * N * (Real.sin (Real.pi * (y.val : ℝ) / P) ^ 2 - Real.sin θ ^ 2)| := by
              rw [← abs_mul]
        _ = |step4CountEstimate M N P y - (t : ℝ)| := by
              congr 1
              rw [mul_sub, step4CountEstimate, hθ_sin_sq]
              dsimp only [probA]
              field_simp [hMN.ne']
    have hrhs :
        (M : ℝ) * N * (2 * Real.pi * Real.sin θ / P + Real.pi ^ 2 / (P : ℝ) ^ 2) =
          2 * Real.pi * Real.sqrt ((t : ℝ) * ((M : ℝ) * N)) / P +
            Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2 := by
      rw [hθ_sin]
      dsimp only [probA]
      rw [Real.sqrt_div (Nat.cast_nonneg t), mul_add]
      have hsqrt_mn :
          (M : ℝ) * N * (Real.sqrt t / Real.sqrt ((M : ℝ) * N)) =
            Real.sqrt ((t : ℝ) * ((M : ℝ) * N)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg t)]
        have hpos_s : Real.sqrt ((M : ℝ) * N) ≠ 0 := (Real.sqrt_pos.mpr hMN).ne'
        calc
          (M : ℝ) * N * (Real.sqrt t / Real.sqrt ((M : ℝ) * N))
              = (Real.sqrt ((M : ℝ) * N) * Real.sqrt ((M : ℝ) * N)) *
                  (Real.sqrt t / Real.sqrt ((M : ℝ) * N)) := by
                rw [Real.mul_self_sqrt hMN.le]
          _ = Real.sqrt t * Real.sqrt ((M : ℝ) * N) := by field_simp [hpos_s]
      calc
        (M : ℝ) * N * (2 * Real.pi * (Real.sqrt t / Real.sqrt ((M : ℝ) * N)) / P) +
            (M : ℝ) * N * (Real.pi ^ 2 / (P : ℝ) ^ 2)
            = 2 * Real.pi * ((M : ℝ) * N * (Real.sqrt t / Real.sqrt ((M : ℝ) * N))) / P +
                Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2 := by ring
        _ = 2 * Real.pi * Real.sqrt ((t : ℝ) * ((M : ℝ) * N)) / P +
              Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2 := by rw [hsqrt_mn]
    rw [← hlhs, ← hrhs]
    exact hmul
  have hsub : goodY ×ˢ (Finset.univ : Finset (JointReg M N r)) ⊆
      Finset.univ.filter fun pq : Fin P × JointReg M N r =>
        |step4CountEstimate M N P pq.1 - (t : ℝ)| ≤
          2 * Real.pi * Real.sqrt ((t : ℝ) * ((M : ℝ) * N)) / P +
            Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2 := by
    intro pq hpq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hband pq.1 (Finset.mem_product.mp hpq).1⟩
  refine hker.trans ?_
  calc
    ∑ y ∈ goodY,
        (1 / 2) * ((P : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin P,
            Complex.exp (Complex.I * (2 * (j.val : ℝ) * θ)) *
              star (QuantumQuery.qftPhase P y.val j.val)‖ ^ 2 +
          (P : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin P,
            Complex.exp (Complex.I * (2 * (-1 : ℝ) * (j.val : ℝ) * θ)) *
              star (QuantumQuery.qftPhase P y.val j.val)‖ ^ 2)
        = ∑ y ∈ goodY, ∑ q : JointReg M N r, ‖(step4QpeState hM hN a b hP).ofLp (y, q)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => (hslice y).symm
    _ = ∑ pq ∈ goodY ×ˢ (Finset.univ : Finset (JointReg M N r)),
          ‖(step4QpeState hM hN a b hP).ofLp pq‖ ^ 2 := by
          rw [Finset.sum_product]
    _ ≤ measureProb (step4QpeState hM hN a b hP) _ := by
          rw [measureProb]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- **Step 4 QPE intersection decision criterion (`paper.md:128`)**: for `P` with
`100 * M * N ≤ P ^ 2`, any counting outcome `y` in the QPE accuracy band separates `t = 0` from
`t ≥ 1` at the threshold `π² M N / P²`: `π² M N / P² < step4CountEstimate M N P y` if and only
if `G_A` and `G_B` intersect. -/
theorem step4_qpe_intersection_decision {M N r P : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) (hP : 1 ≤ P)
    (hP_large : 100 * (M * N) ≤ P ^ 2) (y : Fin P)
    (hy : |step4CountEstimate M N P y - (gridIntersectionCount a b : ℝ)| ≤
      2 * Real.pi * Real.sqrt ((gridIntersectionCount a b : ℝ) * ((M : ℝ) * N)) / P +
        Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2) :
    Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2 < step4CountEstimate M N P y ↔
      geometricIntersection (Set.range a) (Set.range b) := by
  rw [← gridIntersectionCount_pos_iff_geometricIntersection]
  set t := gridIntersectionCount a b
  have hMN : (0 : ℝ) < (M : ℝ) * N := by positivity
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hratio : Real.sqrt ((M : ℝ) * N) / P ≤ 1 / 10 := by
    rw [div_le_iff₀ hPpos]
    have hsq : (Real.sqrt ((M : ℝ) * N)) ^ 2 ≤ ((1 / 10 : ℝ) * P) ^ 2 := by
      rw [Real.sq_sqrt hMN.le, mul_pow]
      have hcast : (100 : ℝ) * ((M : ℝ) * N) ≤ (P : ℝ) ^ 2 := by exact_mod_cast hP_large
      linarith
    nlinarith [Real.sqrt_nonneg ((M : ℝ) * N)]
  have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  constructor
  · intro hlt
    by_contra ht0
    have htz : t = 0 := Nat.eq_zero_of_not_pos ht0
    change |step4CountEstimate M N P y - (t : ℝ)| ≤ _ at hy
    rw [htz, Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_div, zero_add, sub_zero,
      abs_le] at hy
    linarith [hy.2]
  · intro htpos
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast htpos
    have hsqrt_t : 1 ≤ Real.sqrt t := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ht1
    have hlower :
        (t : ℝ) - (2 * Real.pi * Real.sqrt ((t : ℝ) * ((M : ℝ) * N)) / P +
          Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2) ≤ step4CountEstimate M N P y := by
      change |step4CountEstimate M N P y - (t : ℝ)| ≤ _ at hy
      linarith [(abs_le.mp hy).1]
    have hquad :
        1 - 2 * Real.pi / 10 - Real.pi ^ 2 / 100 ≤
          (t : ℝ) - (2 * Real.pi * Real.sqrt ((t : ℝ) * ((M : ℝ) * N)) / P +
            Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2) := by
      have hterm1 :
          2 * Real.pi * Real.sqrt ((t : ℝ) * ((M : ℝ) * N)) / P ≤
            (2 * Real.pi / 10) * Real.sqrt t := by
        rw [Real.sqrt_mul (Nat.cast_nonneg t)]
        calc
          2 * Real.pi * (Real.sqrt t * Real.sqrt ((M : ℝ) * N)) / P
              = 2 * Real.pi * Real.sqrt t * (Real.sqrt ((M : ℝ) * N) / P) := by ring
          _ ≤ 2 * Real.pi * Real.sqrt t * (1 / 10) := by
              exact mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = (2 * Real.pi / 10) * Real.sqrt t := by ring
      have hterm2 : Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2 ≤ Real.pi ^ 2 / 100 := by
        have hsq_ratio : ((M : ℝ) * N) / (P : ℝ) ^ 2 ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hcast : (100 : ℝ) * ((M : ℝ) * N) ≤ (P : ℝ) ^ 2 := by exact_mod_cast hP_large
          linarith
        calc
          Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2
              = Real.pi ^ 2 * (((M : ℝ) * N) / (P : ℝ) ^ 2) := by ring
          _ ≤ Real.pi ^ 2 * (1 / 100) := by
              exact mul_le_mul_of_nonneg_left hsq_ratio (by positivity)
          _ = Real.pi ^ 2 / 100 := by ring
      have htsq : (t : ℝ) = Real.sqrt t * Real.sqrt t :=
        (Real.mul_self_sqrt (Nat.cast_nonneg t)).symm
      have hmono : 1 - 2 * Real.pi / 10 ≤ (t : ℝ) - (2 * Real.pi / 10) * Real.sqrt t := by
        have hdiff :
            ((t : ℝ) - (2 * Real.pi / 10) * Real.sqrt t) - (1 - 2 * Real.pi / 10) =
              (Real.sqrt t - 1) * (Real.sqrt t + 1 - 2 * Real.pi / 10) := by
          nth_rw 1 [htsq]
          ring
        have hf1 : 0 ≤ Real.sqrt t - 1 := sub_nonneg.mpr hsqrt_t
        have hf2 : 0 ≤ Real.sqrt t + 1 - 2 * Real.pi / 10 := by linarith [Real.pi_gt_three]
        linarith [mul_nonneg hf1 hf2]
      linarith
    have hgap : Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2 ≤ Real.pi ^ 2 / 100 := by
      have hsq_ratio : ((M : ℝ) * N) / (P : ℝ) ^ 2 ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hcast : (100 : ℝ) * ((M : ℝ) * N) ≤ (P : ℝ) ^ 2 := by exact_mod_cast hP_large
        linarith
      calc
        Real.pi ^ 2 * ((M : ℝ) * N) / (P : ℝ) ^ 2
            = Real.pi ^ 2 * (((M : ℝ) * N) / (P : ℝ) ^ 2) := by ring
        _ ≤ Real.pi ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left hsq_ratio (by positivity)
        _ = Real.pi ^ 2 / 100 := by ring
    have hnum : Real.pi ^ 2 / 100 < 1 - 2 * Real.pi / 10 - Real.pi ^ 2 / 100 := by
      nlinarith [Real.pi_gt_three, hpi_lt]
    linarith

/-! ### Section 3.1: Worked Correctness Example (Eqs. (5)–(9), `paper.md:136-189`) -/

/-- Convert a natural number `k < 2 ^ r` to its canonical `r`-bit binary representation. -/
def gridOfNat {r : ℕ} (k : ℕ) (hk : k < 2 ^ r) : BitString r :=
  (BitString.equivFin r).symm ⟨k, hk⟩

/-- Unsigned value of `gridOfNat k hk` is `k`. -/
@[simp] theorem val_equivFin_gridOfNat {r : ℕ} (k : ℕ) (hk : k < 2 ^ r) :
    (BitString.equivFin r (gridOfNat k hk) : ℕ) = k := by
  simp [gridOfNat]

/-- Alice's worked-example grid set `S_A = (1, 2, 5, 6)` with `M = 4, R = 16, r = 4`
(`paper.md:136, 148`). -/
def exampleA : Fin 4 → BitString 4
  | ⟨0, _⟩ => gridOfNat 1 (by decide)
  | ⟨1, _⟩ => gridOfNat 2 (by decide)
  | ⟨2, _⟩ => gridOfNat 5 (by decide)
  | ⟨3, _⟩ => gridOfNat 6 (by decide)

/-- Bob's worked-example grid set `S_B = (6, 7, 10, 11)` with `N = 4, R = 16, r = 4`
(`paper.md:136, 154`). -/
def exampleB : Fin 4 → BitString 4
  | ⟨0, _⟩ => gridOfNat 6 (by decide)
  | ⟨1, _⟩ => gridOfNat 7 (by decide)
  | ⟨2, _⟩ => gridOfNat 10 (by decide)
  | ⟨3, _⟩ => gridOfNat 11 (by decide)

/-- Qubit parameters of Section 3.1: `m = ⌈log₂ 4⌉ = 2`, `n = ⌈log₂ 4⌉ = 2`,
`r = ⌈log₂ 16⌉ = 4` (`paper.md:136`). -/
theorem example_qubit_counts : Nat.clog 2 4 = 2 ∧ Nat.clog 2 16 = 4 := by
  decide

/-- Both worked-example lists `exampleA` and `exampleB` consist of distinct nonzero serial
numbers in `[1, 16]` (`paper.md:65, 136`). -/
theorem example_standing_hypotheses :
    Function.Injective exampleA ∧ Function.Injective exampleB ∧
      (∀ i : Fin 4, 1 ≤ (BitString.equivFin 4 (exampleA i) : ℕ) ∧
        (BitString.equivFin 4 (exampleA i) : ℕ) ≤ 16) ∧
      (∀ j : Fin 4, 1 ≤ (BitString.equivFin 4 (exampleB j) : ℕ) ∧
        (BitString.equivFin 4 (exampleB j) : ℕ) ≤ 16) := by
  decide

/-- **Complete 16-entry XOR table for Section 3.1, Eqs. (8)–(9) (`paper.md:172-185`)**:
verifies all 16 pairwise XORs `a_i ⊕ b_j`, confirming 15 entries match Eqs. (8)–(9) verbatim
while `(i, j) = (3, 2)` evaluates to `6 ⊕ 10 = 12` (not `13`). -/
theorem example_xor_table :
    (BitString.equivFin 4 (exampleA 0 + exampleB 0) : ℕ) = 7 ∧
    (BitString.equivFin 4 (exampleA 0 + exampleB 1) : ℕ) = 6 ∧
    (BitString.equivFin 4 (exampleA 0 + exampleB 2) : ℕ) = 11 ∧
    (BitString.equivFin 4 (exampleA 0 + exampleB 3) : ℕ) = 10 ∧
    (BitString.equivFin 4 (exampleA 1 + exampleB 0) : ℕ) = 4 ∧
    (BitString.equivFin 4 (exampleA 1 + exampleB 1) : ℕ) = 5 ∧
    (BitString.equivFin 4 (exampleA 1 + exampleB 2) : ℕ) = 8 ∧
    (BitString.equivFin 4 (exampleA 1 + exampleB 3) : ℕ) = 9 ∧
    (BitString.equivFin 4 (exampleA 2 + exampleB 0) : ℕ) = 3 ∧
    (BitString.equivFin 4 (exampleA 2 + exampleB 1) : ℕ) = 2 ∧
    (BitString.equivFin 4 (exampleA 2 + exampleB 2) : ℕ) = 15 ∧
    (BitString.equivFin 4 (exampleA 2 + exampleB 3) : ℕ) = 14 ∧
    (BitString.equivFin 4 (exampleA 3 + exampleB 0) : ℕ) = 0 ∧
    (BitString.equivFin 4 (exampleA 3 + exampleB 1) : ℕ) = 1 ∧
    (BitString.equivFin 4 (exampleA 3 + exampleB 2) : ℕ) = 12 ∧
    (BitString.equivFin 4 (exampleA 3 + exampleB 3) : ℕ) = 13 := by
  decide

/-- **Formalization note witness (Eqs. (8)–(9), `paper.md:175, 185`)**: for `a_3 = 6` and
`b_2 = 10`, the bitwise XOR is `6 ⊕ 10 = 12 ≠ 13`, correcting the printed `|3⟩|6⟩|2⟩|13⟩` and
`|3⟩|0⟩|2⟩|13⟩` terms. -/
theorem example_eq8_xor_6_10_ne_13 :
    (BitString.equivFin 4 (exampleA 3 + exampleB 2) : ℕ) ≠ 13 := by
  decide

/-- In the worked example of Section 3.1, the exact intersection count is `t = 1`
(`paper.md:189`). -/
theorem example_count_eq_one : gridIntersectionCount exampleA exampleB = 1 := by
  rw [gridIntersectionCount_eq_card_eq]
  decide

/-- In `|ψ_AB'⟩` for the Section 3.1 example, the unique matching term `|3⟩|0⟩|0⟩|0⟩` carries
amplitude `1/4` (`paper.md:185`). -/
theorem example_psiAB'_matching_amplitude :
    (psiAB' exampleA exampleB).ofLp
      ((indexBits (3 : Fin 4), (0 : BitString 4)),
        (indexBits (0 : Fin 4), (0 : BitString 4))) =
      ((4⁻¹ : ℝ) : ℂ) := by
  have hex : ∃ i : Fin 4, ∃ j : Fin 4,
      indexBits i = indexBits (3 : Fin 4) ∧ (0 : BitString 4) = 0 ∧
      indexBits j = indexBits (0 : Fin 4) ∧ exampleA i + exampleB j = 0 :=
    ⟨3, 0, rfl, rfl, rfl, by decide⟩
  rw [psiAB'_apply, ite_eq_left_iff.mpr fun h => absurd hex h]
  simp only [Nat.cast_ofNat]
  rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 4)]

/-- In the Section 3.1 example, Step 4 yields `D_b = |0⟩` with probability `1/16` and confirms
that `G_A` and `G_B` intersect (`paper.md:189`). -/
theorem example_step4_prob_and_intersection :
    measureProb (psiAB' exampleA exampleB) (dataBZeroSet 4 4 4) = 1 / 16 ∧
      geometricIntersection (Set.range exampleA) (Set.range exampleB) := by
  refine ⟨?_, ?_⟩
  · rw [step4_measureProb_dataB_zero (by decide) (by decide), example_count_eq_one]
    norm_num
  · rw [← gridIntersectionCount_pos_iff_geometricIntersection, example_count_eq_one]
    decide

end Papers.arxiv_2309_12605
