module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Jie Liu, Yong Xu, James C. N. Yang,
   Wen-Bin Yu, Lian-Hua Chi, "Privacy-Preserving Quantum Two-Party Geometric Intersection",
   arXiv:2309.12605, https://arxiv.org/abs/2309.12605, DOI:
   https://doi.org/10.32604/cmc.2019.03551. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2309_12605.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Protocol Correctness, Quantum Counting, and Worked Example (`arXiv:2309.12605`)

This module proves the exact state evolution for Steps 1–4 of the PQGI protocol (Section 3,
Eqs. (1)–(4), `paper.md:73-129`), the quantum-counting angle and Grover marked-probability
relations (Brassard–Høyer–Tapp 1998 via `Cslib.Quantum.grover` and `Cslib.Quantum.searchAngle`),
and the complete Section 3.1 worked example (Eqs. (5)–(9), `paper.md:136-189`), including the
exact verification that `6 ⊕ 10 = 12 ≠ 13` at `(i, j) = (3, 2)` in Eqs. (8)–(9).

## Main definitions

* `interOraclePred`: pair-marking Boolean predicate on `Fin (M * N)` identifying `a_i ⊕ b_j = 0`.
* `gridOfNat`, `exampleA`, `exampleB`: Section 3.1 worked-example inputs (`paper.md:136`).

## Main results

* `step1_oracle_initialState`: Eq. (1)–(2), `O_A |ψ_A⟩ = |ψ_A'⟩` (`paper.md:76, 82`).
* `step2_psiAB_eq_sum`: Eq. (3), `|ψ_AB⟩ = (MN)^{-1/2} ∑_{i,j} |i⟩|a_i⟩|j⟩|a_i ⊕ b_j⟩`
  (`paper.md:102`).
* `step3_psiAB'_eq_sum`, `step3_honest_check_prob_eq_one`: Eq. (4) and honest check passing with
  probability `1` (`paper.md:115-120`).
* `step3_tampered_dataA_detected`: positive soundness of the Step 3 check against `D_a` tampering.
* `step4_measureProb_dataB_zero`, `step4_grover_marked_prob`, `gridIntersectionCount_eq_mul_sin_sq`:
  Step 4 counting probability, Grover rotation, and `t = M N sin² θ` (`paper.md:128`).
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
