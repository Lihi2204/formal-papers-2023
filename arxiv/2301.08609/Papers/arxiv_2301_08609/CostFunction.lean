module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Approximate Quantum Compiling for Quantum Simulation: A Tensor Network
   based approach", arXiv:2301.08609, https://arxiv.org/abs/2301.08609, DOI:
   https://doi.org/10.1145/3731251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08609.Defs
public import Papers.arxiv_2301_08609.Trotter
public import Papers.arxiv_2301_08609.MPS
public import Papers.arxiv_2301_08609.CircuitAnsatz

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert–Schmidt, local, and truncated local cost functions (§3, App. A)

This module formalizes the global Hilbert–Schmidt state-preparation cost `C_hs^state` (Eq. (7),
`main.tex:196–200`), the full local Hilbert–Schmidt cost `C_lhs^state` (Eq. (13),
`main.tex:288–294`), the truncated `k`-local cost `C_L^{(k)}(α)` and `1`-local cost `C_L^{(1)}(α)`
(Eq. (8), Eq. (14), `main.tex:204–209, 297–302`), their faithfulness and two-sided comparison
inequalities, the sharpness counterexample at `α = 1`, and a joint non-vacuity witness on a
non-degenerate 4-qubit XYZ chain with entangled bond-dimension-2 MPS.

## Main results

* **Exact bit-flip overlap reduction**: `bitFlipOverlapSq_eq_norm_sq_apply`,
  `sum_bitFlipOverlapSq_eq_norm_sq`, and `bitFlipOverlapSq_empty_eq_stateFidelity`.
* **Global Hilbert–Schmidt cost (Eq. (7), `main.tex:196–200`)**:
  `hilbertSchmidtStateCost_eq_one_sub_fidelity`, `hilbertSchmidtStateCost_nonneg`,
  `hilbertSchmidtStateCost_le_one`, and `hilbertSchmidtStateCost_eq_zero_iff`
  (`C_hs = 0 ↔ V |0⟩ = e^{i Φ} |ψ⟩`).
* **Full local Hilbert–Schmidt cost (Eq. (13), `main.tex:288–294`)**:
  `localHilbertSchmidtCost_eq_weighted_sum`, `localHilbertSchmidtCost_le_hs`,
  `hs_le_mul_localHilbertSchmidtCost` (`(1/n) C_hs ≤ C_lhs ≤ C_hs`), and
  `localHilbertSchmidtCost_eq_zero_iff`.
* **Truncated `k`-local and `1`-local cost functions (Eq. (8), Eq. (14))**:
  `truncatedLocalCost_zero_eq_hs`, `truncatedLocalCost_one_eq`,
  `truncatedLocalCost_full_eq_lhs`, `truncatedLocalCost_le_hs`,
  `one_sub_max_mul_hs_le_truncatedLocalCost`, `truncatedLocalCost_eq_zero_iff`,
  `truncatedLocalCost1_eq_zero_iff`, and sharpness `truncatedLocalCost1_one_not_faithful`.
* **Joint non-vacuity witness**: `joint_nonvacuity_witness_four_qubits`.
-/

public section

namespace Papers.arxiv_2301_08609

open Matrix Finset Cslib.Quantum

/-! ### Bit-flip overlap probabilities and Parseval normalization -/

/-- Exact computational-basis formula for the bit-flip overlap probability:
`|⟨0| (∏_{j ∈ S} X_j) V† |ψ⟩|² = |(V† |ψ⟩)_{1_S}|²`. -/
theorem bitFlipOverlapSq_eq_norm_sq_apply {n : ℕ} (S : Finset (Fin n))
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    bitFlipOverlapSq S V ψ =
      ‖(Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (V : Matrix _ _ ℂ)ᴴ ψ).ofLp
        (fun j => decide (j ∈ S))‖ ^ 2 := by
  rw [bitFlipOverlapSq_eq, zeroState_eq]
  have hinner :
      @inner ℂ _ _ (ket (fun _ : Fin n => false))
        (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (bitFlipOp n S * (V : Matrix _ _ ℂ)ᴴ) ψ) =
      (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (V : Matrix _ _ ℂ)ᴴ ψ).ofLp
        (fun j => decide (j ∈ S)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · rw [Pi.star_apply, ket_apply, ite_eq_left rfl, star_one, mul_one, map_mul, mul_apply_eq_comp]
      change (bitFlipOp n S *ᵥ
        (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (V : Matrix _ _ ℂ)ᴴ ψ).ofLp)
          (fun _ => false) = _
      rw [mulVec, dotProduct, bitFlipOp_eq]
      rw [Finset.sum_eq_single (fun j : Fin n => decide (j ∈ S))]
      · rw [pauliXPow_apply]
        have hadd : (fun _ : Fin n => false) + (fun j : Fin n => decide (j ∈ S)) =
            fun j : Fin n => decide (j ∈ S) := by
          funext j; change (false ^^ decide (j ∈ S)) = decide (j ∈ S); simp
        rw [hadd, ite_eq_left rfl, one_mul]
      · intro z _ hz
        rw [pauliXPow_apply]
        have hadd : (fun _ : Fin n => false) + (fun j : Fin n => decide (j ∈ S)) =
            fun j : Fin n => decide (j ∈ S) := by
          funext j; change (false ^^ decide (j ∈ S)) = decide (j ∈ S); simp
        rw [hadd, ite_eq_right hz, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      rw [Pi.star_apply, ket_apply, ite_eq_right hx, star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinner]

/-- Every bit-flip overlap probability is nonnegative. -/
theorem bitFlipOverlapSq_nonneg {n : ℕ} (S : Finset (Fin n))
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    0 ≤ bitFlipOverlapSq S V ψ := by
  rw [bitFlipOverlapSq_eq]; positivity

/-- Bijection between subsets `S : Finset (Fin n)` and bitstrings `Fin n → Bool`. -/
private def subsetEquivBitstring (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun S j := decide (j ∈ S)
  invFun x := Finset.univ.filter fun j => x j = true
  left_inv S := by ext j; simp
  right_inv x := by funext j; cases h : x j <;> simp [h]

/-- Parseval identity across all `2^n` bit-flip subsets:
`∑_{S ⊆ [n]} |⟨0| (∏_{j ∈ S} X_j) V† |ψ⟩|² = ‖ψ‖²`. -/
theorem sum_bitFlipOverlapSq_eq_norm_sq {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    ∑ S : Finset (Fin n), bitFlipOverlapSq S V ψ = ‖ψ‖ ^ 2 := by
  set φ : Qubits n := Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (V : Matrix _ _ ℂ)ᴴ ψ
  have h1 : ∑ S : Finset (Fin n), bitFlipOverlapSq S V ψ = ∑ x : Fin n → Bool, ‖φ.ofLp x‖ ^ 2 := by
    refine Fintype.sum_equiv (subsetEquivBitstring n) _ _ fun S => ?_
    exact bitFlipOverlapSq_eq_norm_sq_apply S V ψ
  rw [h1, ← EuclideanSpace.norm_sq_eq]
  have hVstar : (V : Matrix _ _ ℂ)ᴴ ∈ unitaryGroup (Fin n → Bool) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem V.2
  rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hVstar ψ]

/-- Decomposition of `∑_{S} bitFlipOverlapSq S V ψ` by Hamming weight `r ∈ {0, ..., n}`. -/
theorem sum_powersetCard_bitFlipOverlapSq {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    ∑ r ∈ Finset.range (n + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ =
      ‖ψ‖ ^ 2 := by
  rw [← sum_bitFlipOverlapSq_eq_norm_sq V ψ]
  have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := Finset.card)
    (fun S _ => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
    (fun S => bitFlipOverlapSq S V ψ)
  rw [← h1]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr ?_ (fun _ _ => rfl)
  ext S
  simp [Finset.mem_powersetCard]

/-- The `∅` bit-flip overlap equals the pure-state fidelity `f(V |0⟩, |ψ⟩)`. -/
theorem bitFlipOverlapSq_empty_eq_stateFidelity {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    bitFlipOverlapSq ∅ V ψ =
      stateFidelity (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (V : Matrix _ _ ℂ)
        (zeroState n)) ψ := by
  rw [bitFlipOverlapSq_eq, stateFidelity_eq]
  have hbit : bitFlipOp n ∅ = 1 := by
    ext y x
    rw [bitFlipOp_eq, pauliXPow_apply, Matrix.one_apply]
    have hadd : y + (fun j : Fin n => decide (j ∈ (∅ : Finset (Fin n)))) = y := by
      funext j; change (y j ^^ decide (j ∈ (∅ : Finset (Fin n)))) = y j; simp
    rw [hadd]
    by_cases h : y = x
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [hbit, one_mul]
  have hadj : @inner ℂ _ _ (zeroState n)
      (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (V : Matrix _ _ ℂ)ᴴ ψ) =
      @inner ℂ _ _
        (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (V : Matrix _ _ ℂ) (zeroState n)) ψ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    change ∑ x : Fin n → Bool,
        (((V : Matrix _ _ ℂ)ᴴ *ᵥ ψ.ofLp) x) * star ((zeroState n).ofLp x) =
      ∑ y : Fin n → Bool,
        ψ.ofLp y * star (((V : Matrix _ _ ℂ) *ᵥ (zeroState n).ofLp) y)
    simp only [mulVec, dotProduct]
    calc ∑ x : Fin n → Bool,
            (∑ y : Fin n → Bool, (V : Matrix _ _ ℂ)ᴴ x y * ψ.ofLp y) * star ((zeroState n).ofLp x)
        = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (V : Matrix _ _ ℂ)ᴴ x y * ψ.ofLp y * star ((zeroState n).ofLp x) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _
      _ = ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
            ψ.ofLp y * (star ((V : Matrix _ _ ℂ) y x) * star ((zeroState n).ofLp x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [conjTranspose_apply]; ring
      _ = ∑ y : Fin n → Bool,
            ψ.ofLp y * star
              (∑ x : Fin n → Bool, (V : Matrix _ _ ℂ) y x * (zeroState n).ofLp x) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_mul, mul_comm (star ((zeroState n).ofLp x))]
  rw [hadj]

/-! ### Global Hilbert–Schmidt state-preparation cost `C_hs^state` (Eq. (7)) -/

/-- `C_hs^state(V, ψ) = 1 - f(V |0⟩, |ψ⟩)` (Eq. (7), `main.tex:196–200`). -/
theorem hilbertSchmidtStateCost_eq_one_sub_fidelity {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    hilbertSchmidtStateCost V ψ =
      1 - stateFidelity
        (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (V : Matrix _ _ ℂ) (zeroState n)) ψ := by
  rw [hilbertSchmidtStateCost_eq, bitFlipOverlapSq_empty_eq_stateFidelity]

/-- `C_hs^state(V, ψ)` equals the sum of bit-flip overlaps over all nonempty subsets `S ≠ ∅`. -/
theorem hilbertSchmidtStateCost_eq_sum_nonempty {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    hilbertSchmidtStateCost V ψ =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, bitFlipOverlapSq S V ψ := by
  have htot := sum_bitFlipOverlapSq_eq_norm_sq V ψ
  rw [hψ, one_pow] at htot
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext S; simp
  rw [hilbertSchmidtStateCost_eq, ← htot, ← hpow,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  ring

/-- `0 ≤ C_hs^state(V, ψ)` for every normalized state `ψ`. -/
theorem hilbertSchmidtStateCost_nonneg {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    0 ≤ hilbertSchmidtStateCost V ψ := by
  rw [hilbertSchmidtStateCost_eq_sum_nonempty V ψ hψ]
  exact Finset.sum_nonneg fun S _ => bitFlipOverlapSq_nonneg S V ψ

/-- `C_hs^state(V, ψ) ≤ 1` for every state `ψ`. -/
theorem hilbertSchmidtStateCost_le_one {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    hilbertSchmidtStateCost V ψ ≤ 1 := by
  rw [hilbertSchmidtStateCost_eq]
  linarith [bitFlipOverlapSq_nonneg (∅ : Finset (Fin n)) V ψ]

/-- **Faithfulness of `C_hs^state`** (Eq. (7), `main.tex:196–200`):
for normalized `|ψ⟩`, `C_hs^state(V, ψ) = 0` iff `V |0⟩ = e^{i Φ} |ψ⟩` for some global phase `Φ`. -/
theorem hilbertSchmidtStateCost_eq_zero_iff {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    hilbertSchmidtStateCost V ψ = 0 ↔
      ∃ Φ : ℝ,
        Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (V : Matrix _ _ ℂ) (zeroState n) =
          Complex.exp (Complex.I * (Φ : ℂ)) • ψ := by
  rw [hilbertSchmidtStateCost_eq_one_sub_fidelity, sub_eq_zero, eq_comm]
  have hV0 : ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (V : Matrix _ _ ℂ)
      (zeroState n)‖ = 1 := by
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp V.2, zeroState_eq, norm_ket]
  exact stateFidelity_eq_one_iff hV0 hψ

/-! ### Full local Hilbert–Schmidt cost `C_lhs^state` (App. A, Eq. (13)) -/

/-- Exact Hamming-weight representation of `C_lhs^state` (Eq. (13), `main.tex:288–294`):
for `1 ≤ n` and normalized `|ψ⟩`,
`C_lhs^state(V, ψ) = (1 / n) ∑_{S ⊆ [n]} |S| · |⟨0| (∏_{j ∈ S} X_j) V† |ψ⟩|²`. -/
theorem localHilbertSchmidtCost_eq_weighted_sum {n : ℕ} (hn : 1 ≤ n)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    localHilbertSchmidtCost V ψ =
      (1 / (n : ℝ)) * ∑ S : Finset (Fin n), (S.card : ℝ) * bitFlipOverlapSq S V ψ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h1 : (1 : ℝ) = ∑ r ∈ Finset.range (n + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ := by
    rw [sum_powersetCard_bitFlipOverlapSq, hψ, one_pow]
  have hdiff :
      localHilbertSchmidtCost V ψ =
        ∑ r ∈ Finset.range (n + 1),
          ((r : ℝ) / (n : ℝ)) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ := by
    rw [localHilbertSchmidtCost_eq, h1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast : ((n : ℝ) / (n : ℝ)) = 1 := div_self hn_ne
    rw [hlast, one_mul, add_sub_assoc]
    have hsub : (∑ r ∈ Finset.range n,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ) -
        ∑ r ∈ Finset.range n,
          (((n - r : ℕ) : ℝ) / (n : ℝ)) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ =
        ∑ r ∈ Finset.range n,
          ((r : ℝ) / (n : ℝ)) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hle : r ≤ n := le_of_lt (Finset.mem_range.mp hr)
      have hsub_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hle
      rw [hsub_cast]
      field_simp [hn_ne]
      ring
    linarith
  have hfiber :
      ∑ S : Finset (Fin n), (S.card : ℝ) * bitFlipOverlapSq S V ψ =
        ∑ r ∈ Finset.range (n + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (r : ℝ) * bitFlipOverlapSq S V ψ := by
    refine (Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := Finset.card)
      (fun S _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
      (fun S => (S.card : ℝ) * bitFlipOverlapSq S V ψ)).symm.trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    have hset : Finset.univ.filter (fun S : Finset (Fin n) => S.card = r) =
        (Finset.univ : Finset (Fin n)).powersetCard r := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hset]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hdiff, hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum]
  ring

/-- Upper comparison bound `C_lhs^state ≤ C_hs^state` for `1 ≤ n` and normalized `|ψ⟩`. -/
theorem localHilbertSchmidtCost_le_hs {n : ℕ} (hn : 1 ≤ n)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    localHilbertSchmidtCost V ψ ≤ hilbertSchmidtStateCost V ψ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [localHilbertSchmidtCost_eq_weighted_sum hn V ψ hψ,
    hilbertSchmidtStateCost_eq_sum_nonempty V ψ hψ]
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext S; simp
  rw [← hpow, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  have hle : (S.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ n)
  have hnn : 0 ≤ bitFlipOverlapSq S V ψ := bitFlipOverlapSq_nonneg S V ψ
  calc (1 / (n : ℝ)) * ((S.card : ℝ) * bitFlipOverlapSq S V ψ)
      = ((S.card : ℝ) / (n : ℝ)) * bitFlipOverlapSq S V ψ := by ring
    _ ≤ 1 * bitFlipOverlapSq S V ψ := by
        gcongr
        exact (div_le_one hn_pos).mpr hle
    _ = bitFlipOverlapSq S V ψ := one_mul _

/-- Lower comparison bound `(1 / n) C_hs^state ≤ C_lhs^state` for `1 ≤ n` and normalized `|ψ⟩`. -/
theorem hs_le_mul_localHilbertSchmidtCost {n : ℕ} (hn : 1 ≤ n)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (1 / (n : ℝ)) * hilbertSchmidtStateCost V ψ ≤ localHilbertSchmidtCost V ψ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [localHilbertSchmidtCost_eq_weighted_sum hn V ψ hψ,
    hilbertSchmidtStateCost_eq_sum_nonempty V ψ hψ]
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext S; simp
  rw [← hpow, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun S hS => ?_
  have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
  have hge1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hnn : 0 ≤ bitFlipOverlapSq S V ψ := bitFlipOverlapSq_nonneg S V ψ
  calc bitFlipOverlapSq S V ψ = 1 * bitFlipOverlapSq S V ψ := (one_mul _).symm
    _ ≤ (S.card : ℝ) * bitFlipOverlapSq S V ψ := mul_le_mul_of_nonneg_right hge1 hnn

/-- **Faithfulness of `C_lhs^state`** (App. A, Eq. (13)):
for `1 ≤ n` and normalized `|ψ⟩`, `C_lhs^state(V, ψ) = 0 ↔ C_hs^state(V, ψ) = 0`. -/
theorem localHilbertSchmidtCost_eq_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    localHilbertSchmidtCost V ψ = 0 ↔ hilbertSchmidtStateCost V ψ = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo := hs_le_mul_localHilbertSchmidtCost hn V ψ hψ
  have hhi := localHilbertSchmidtCost_le_hs hn V ψ hψ
  have hnn := hilbertSchmidtStateCost_nonneg V ψ hψ
  constructor
  · intro hz
    rw [hz] at hlo
    have hmul : (1 / (n : ℝ)) * hilbertSchmidtStateCost V ψ = 0 :=
      le_antisymm hlo (by positivity)
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd h1 (by positivity)
    · exact h2
  · intro hz
    rw [hz] at hlo hhi
    linarith

/-! ### Truncated `k`-local and `1`-local cost functions (Eq. (8), Eq. (14)) -/

/-- `k = 0` specialization: `C_L^{(0)}(α) = C_hs^state`. -/
theorem truncatedLocalCost_zero_eq_hs {n : ℕ} (α : ℕ → ℝ)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    truncatedLocalCost 0 α V ψ = hilbertSchmidtStateCost V ψ := by
  rw [truncatedLocalCost_eq, hilbertSchmidtStateCost_eq]
  simp

/-- `k = 1` specialization: `C_L^{(1)}(α) = truncatedLocalCost1 (α 1)`
(Eq. (8), `main.tex:206`). -/
theorem truncatedLocalCost_one_eq {n : ℕ} (α : ℕ → ℝ)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    truncatedLocalCost 1 α V ψ = truncatedLocalCost1 (α 1) V ψ := by
  rw [truncatedLocalCost_eq, truncatedLocalCost1_eq]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc, Finset.sum_singleton]
  congr 2
  have h1 : (Finset.univ : Finset (Fin n)).powersetCard 1 =
      (Finset.univ : Finset (Fin n)).image (fun j => ({j} : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
      Finset.mem_univ, Finset.card_eq_one, eq_comm]
  rw [h1, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]

/-- Full-range specialization (`k = n - 1`, `α_r = (n - r) / n`):
`C_L^{(n - 1)}((n - r) / n) = C_lhs^state` (Eq. (13)–(14), `main.tex:292–302`). -/
theorem truncatedLocalCost_full_eq_lhs {n : ℕ} (hn : 1 ≤ n)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    truncatedLocalCost (n - 1) (fun r => ((n - r : ℕ) : ℝ) / (n : ℝ)) V ψ =
      localHilbertSchmidtCost V ψ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [truncatedLocalCost_eq, localHilbertSchmidtCost_eq]
  have hsplit : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : ((n - 0 : ℕ) : ℝ) / (n : ℝ) = 1 := by simp [div_self hn_ne]
  rw [h0, one_mul, Finset.powersetCard_zero, Finset.sum_singleton]
  ring

/-- Upper bound `C_L^{(k)}(α) ≤ C_hs^state` whenever `α_r ≥ 0` for `1 ≤ r ≤ k`. -/
theorem truncatedLocalCost_le_hs {n : ℕ} (k : ℕ) (α : ℕ → ℝ)
    (hα : ∀ r ∈ Finset.Icc 1 k, 0 ≤ α r)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    truncatedLocalCost k α V ψ ≤ hilbertSchmidtStateCost V ψ := by
  rw [truncatedLocalCost_eq, hilbertSchmidtStateCost_eq]
  have hnonneg : 0 ≤ ∑ r ∈ Finset.Icc 1 k,
      α r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ :=
    Finset.sum_nonneg fun r hr =>
      mul_nonneg (hα r hr) (Finset.sum_nonneg fun S _ => bitFlipOverlapSq_nonneg S V ψ)
  linarith

/-- Lower bound `(1 - M) C_hs^state ≤ C_L^{(k)}(α)` whenever `α_r ≤ M` for all `1 ≤ r ≤ k`
and `‖ψ‖ = 1` (Eq. (14), `main.tex:300–302`). -/
theorem one_sub_max_mul_hs_le_truncatedLocalCost {n : ℕ} (k : ℕ) (α : ℕ → ℝ) (M : ℝ)
    (hM0 : 0 ≤ M) (hαM : ∀ r ∈ Finset.Icc 1 k, α r ≤ M)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (1 - M) * hilbertSchmidtStateCost V ψ ≤ truncatedLocalCost k α V ψ := by
  rw [truncatedLocalCost_eq, hilbertSchmidtStateCost_eq]
  have hsum_le :
      ∑ r ∈ Finset.Icc 1 k,
        α r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ ≤
      M * (1 - bitFlipOverlapSq ∅ V ψ) := by
    have h1 :
        ∑ r ∈ Finset.Icc 1 k,
          α r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ ≤
        M * ∑ r ∈ Finset.Icc 1 k,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr =>
        mul_le_mul_of_nonneg_right (hαM r hr)
          (Finset.sum_nonneg fun S _ => bitFlipOverlapSq_nonneg S V ψ)
    have h2 :
        ∑ r ∈ Finset.Icc 1 k,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ ≤
        1 - bitFlipOverlapSq ∅ V ψ := by
      have htot := sum_powersetCard_bitFlipOverlapSq V ψ
      rw [hψ, one_pow] at htot
      have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.powersetCard_zero,
        Finset.sum_singleton] at htot
      have hsub_le :
          ∑ r ∈ Finset.Icc 1 k,
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ ≤
          ∑ r ∈ Finset.Icc 1 n,
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ := by
        by_cases hkn : k ≤ n
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hkn)
            fun r _ _ => Finset.sum_nonneg fun S _ => bitFlipOverlapSq_nonneg S V ψ
        · have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc_right (by omega)
          rw [← Finset.sum_subset hsub]
          intro r hr hnot
          have hgt : n < r := by
            simp only [Finset.mem_Icc] at hr hnot; omega
          have hempty : (Finset.univ : Finset (Fin n)).powersetCard r = ∅ := by
            rw [Finset.powersetCard_eq_empty]
            simpa using hgt
          rw [hempty, Finset.sum_empty]
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hM0)
  linarith

/-- **Faithfulness of `C_L^{(k)}(α)`** (Eq. (14), `main.tex:297–302`):
whenever `0 ≤ α_r ≤ M < 1` for all `1 ≤ r ≤ k` and `‖ψ‖ = 1`,
`0 ≤ C_L^{(k)}(α)` and `C_L^{(k)}(α) = 0 ↔ C_hs^state = 0`. -/
theorem truncatedLocalCost_eq_zero_iff {n : ℕ} (k : ℕ) (α : ℕ → ℝ) (M : ℝ)
    (hM0 : 0 ≤ M) (hM1 : M < 1) (hα0 : ∀ r ∈ Finset.Icc 1 k, 0 ≤ α r)
    (hαM : ∀ r ∈ Finset.Icc 1 k, α r ≤ M)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    truncatedLocalCost k α V ψ = 0 ↔ hilbertSchmidtStateCost V ψ = 0 := by
  have hlo := one_sub_max_mul_hs_le_truncatedLocalCost k α M hM0 hαM V ψ hψ
  have hhi := truncatedLocalCost_le_hs k α hα0 V ψ
  have hnn := hilbertSchmidtStateCost_nonneg V ψ hψ
  constructor
  · intro hz
    rw [hz] at hlo
    nlinarith
  · intro hz
    rw [hz] at hlo hhi
    linarith

/-- **Faithfulness of `C_L^{(1)}(α)`** (Eq. (8), `main.tex:204–209`):
for `0 ≤ α < 1` and normalized `|ψ⟩`, `C_L^{(1)}(α)(V, ψ) = 0 ↔ C_hs^state(V, ψ) = 0`. -/
theorem truncatedLocalCost1_eq_zero_iff {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    truncatedLocalCost1 α V ψ = 0 ↔ hilbertSchmidtStateCost V ψ = 0 := by
  rw [← truncatedLocalCost_one_eq (fun _ => α)]
  exact truncatedLocalCost_eq_zero_iff 1 (fun _ => α) α hα0 hα1
    (fun _ _ => hα0) (fun _ _ => le_rfl) V ψ hψ

/-- **Sharpness of `α < 1` in Eq. (8) (`main.tex:207`)**:
at `α = 1`, for every `n ≥ 1`, the orthogonal 1-bit-flip state `|ψ⟩ = X_0 |0⟩` with `V = I`
achieves `C_L^{(1)}(1)(I, |ψ⟩) = 0` despite `C_hs^state(I, |ψ⟩) = 1`. -/
theorem truncatedLocalCost1_one_not_faithful {n : ℕ} (hn : 1 ≤ n) :
    ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧
      truncatedLocalCost1 1 (1 : unitaryGroup (Fin n → Bool) ℂ) ψ = 0 ∧
      hilbertSchmidtStateCost (1 : unitaryGroup (Fin n → Bool) ℂ) ψ = 1 := by
  let q0 : Fin n := ⟨0, by omega⟩
  let x0 : Fin n → Bool := fun j => decide (j = q0)
  refine ⟨ket x0, norm_ket x0, ?_, ?_⟩
  · have hov : ∀ S : Finset (Fin n),
        bitFlipOverlapSq S (1 : unitaryGroup (Fin n → Bool) ℂ) (ket x0) =
          if S = {q0} then 1 else 0 := by
      intro S
      rw [bitFlipOverlapSq_eq_norm_sq_apply]
      have h1 : Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          ((1 : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ)ᴴ (ket x0) = ket x0 := by
        simp [Matrix.conjTranspose_one]
      rw [h1, ket_apply]
      have hiff : ((fun j : Fin n => decide (j ∈ S)) = x0) ↔ (S = {q0}) := by
        constructor
        · intro h
          ext j
          have hj := congr_fun h j
          simpa [x0] using hj
        · intro h; subst h; funext j; simp [x0]
      by_cases hS : S = {q0}
      · rw [ite_eq_left (hiff.mpr hS), ite_eq_left hS]; simp
      · rw [ite_eq_right (mt hiff.mp hS), ite_eq_right hS]; simp
    rw [truncatedLocalCost1_eq, hov ∅,
      ite_eq_right (Finset.singleton_ne_empty q0).symm]
    have hsum : ∑ j : Fin n, bitFlipOverlapSq {j} (1 : unitaryGroup (Fin n → Bool) ℂ) (ket x0) =
        1 := by
      rw [Finset.sum_eq_single q0]
      · rw [hov {q0}, ite_eq_left rfl]
      · intro j _ hj
        rw [hov {j}, ite_eq_right (fun h => hj (Finset.singleton_injective h))]
      · intro h; exact absurd (Finset.mem_univ q0) h
    rw [hsum]
    ring
  · rw [hilbertSchmidtStateCost_eq, bitFlipOverlapSq_eq_norm_sq_apply]
    have h1 : Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
        ((1 : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ)ᴴ (ket x0) = ket x0 := by
      simp [Matrix.conjTranspose_one]
    rw [h1, ket_apply]
    have hne : (fun j : Fin n => decide (j ∈ (∅ : Finset (Fin n)))) ≠ x0 := by
      intro h
      have := congr_fun h q0
      simp [x0] at this
    rw [ite_eq_right hne]
    simp

/-! ### Joint non-vacuity witness on a non-degenerate 4-qubit XYZ chain with entangled MPS -/

/-- **Joint non-vacuity witness** on the Figure 7 benchmark (`n = 4` qubits, `m = 2, l = 2`):
there simultaneously exist a non-degenerate anisotropic XYZ chain `p` with distinct nonzero
couplings `α = 1, β = 2, Δ = 3` and nonzero site-dependent fields `h_j = j + 1`, a brickwork
Trotter-initialized circuit of 108 parameters and depth `≤ 16`, a normalized entangled
bond-dimension-2 MPS (`maxBondDim = 2`), and valid faithful local cost evaluation `C_L^{(1)}(1/2)`
on the time-evolved Néel state. -/
theorem joint_nonvacuity_witness_four_qubits :
    ∃ (p : XYZParams 4)
      (initA : Fin 4 → Fin 3 → ℝ)
      (blockA : Fin (brickworkCnotLayout 2 2).length → Fin 4 → ℝ)
      (Φ : ℝ)
      (A : MatrixProductState 4),
      p.alpha ⟨0, by omega⟩ = 1 ∧ p.beta ⟨0, by omega⟩ = 2 ∧ p.delta ⟨0, by omega⟩ = 3 ∧
      p.field ⟨0, by omega⟩ = 1 ∧
      paramCount 4 (brickworkCnotLayout 2 2) = 108 ∧
      (Circuit.matrix (paramCircuit 4 (brickworkCnotLayout 2 2) initA blockA) :
        Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) =
        Complex.exp (Complex.I * (Φ : ℂ)) • (suzukiTrotter2 (m := 2) p (1 / 10)) ^ 2 ∧
      circuitDepth (paramCircuit 4 (brickworkCnotLayout 2 2) initA blockA) ≤ 16 ∧
      maxBondDim A = 2 ∧ ‖mpsState A‖ = 1 ∧
      0 ≤ truncatedLocalCost1 (1 / 2)
        (Circuit.matrix (paramCircuit 4 (brickworkCnotLayout 2 2) initA blockA))
        (schrodingerState p (1 / 5) (neelState 4)) ∧
      truncatedLocalCost1 (1 / 2)
        (Circuit.matrix (paramCircuit 4 (brickworkCnotLayout 2 2) initA blockA))
        (schrodingerState p (1 / 5) (neelState 4)) ≤
      hilbertSchmidtStateCost
        (Circuit.matrix (paramCircuit 4 (brickworkCnotLayout 2 2) initA blockA))
        (schrodingerState p (1 / 5) (neelState 4)) := by
  let p : XYZParams 4 :=
    { alpha := fun _ => 1
      beta := fun _ => 2
      delta := fun _ => 3
      field := fun j => (j.1 + 1 : ℝ) }
  obtain ⟨initA, blockA, Φ, hmat⟩ :=
    exists_trotter_init_brickwork (m := 2) (l := 2) (by omega) (by omega) p (1 / 10)
  -- Entangled bond-dimension-2 MPS representing `((|00⟩ + |11⟩)/√2) ⊗ |00⟩`:
  let invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let bd : ℕ → ℕ := fun k => if k = 1 then 2 else 1
  let A : MatrixProductState 4 :=
    { bondDim := bd
      leftBound := rfl
      rightBound := rfl
      tensor := fun k b =>
        match k with
        | ⟨0, _⟩ => fun _ β =>
            if b = false then (if β.1 = 0 then invSqrt2 else 0)
            else (if β.1 = 1 then invSqrt2 else 0)
        | ⟨1, _⟩ => fun α _ =>
            if b = false then (if α.1 = 0 then 1 else 0)
            else (if α.1 = 1 then 1 else 0)
        | ⟨2, _⟩ => fun _ _ => if b = false then 1 else 0
        | ⟨3, _⟩ => fun _ _ => if b = false then 1 else 0 }
  have hmax : maxBondDim A = 2 := by
    rw [maxBondDim_eq]
    decide
  have hamp : ∀ x : Fin 4 → Bool,
      mpsAmplitude A x =
        if x 0 = x 1 ∧ x 2 = false ∧ x 3 = false then invSqrt2 else 0 := by
    intro x
    rw [mpsAmplitude_eq]
    simp only [mpsPrefixVec_succ, mpsPrefixVec_zero, one_mul, A, bd]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> cases hx3 : x 3 <;>
      simp [hx0, hx1, hx2, hx3]
  have hAnorm : ‖mpsState A‖ = 1 := by
    have hsq : ‖mpsState A‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      let x00 : Fin 4 → Bool := ![false, false, false, false]
      let x11 : Fin 4 → Bool := ![true, true, false, false]
      have hne : x00 ≠ x11 := by decide
      rw [Finset.sum_eq_add x00 x11 hne]
      · simp only [mpsState_ofLp, hamp, x00, x11, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, ↓reduceIte, and_self]
        have hnorm_inv : ‖invSqrt2‖ ^ 2 = (1 / 2 : ℝ) := by
          simp only [invSqrt2, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [hnorm_inv]
        norm_num
      · intro x _ ⟨h0, h1⟩
        rw [mpsState_ofLp, hamp]
        have hnot : ¬(x 0 = x 1 ∧ x 2 = false ∧ x 3 = false) := by
          rintro ⟨h01, h2, h3⟩
          cases hx0 : x 0
          · apply h0; funext k; fin_cases k <;> simp [x00, hx0, ← h01, h2, h3]
          · apply h1; funext k; fin_cases k <;> simp [x11, hx0, ← h01, h2, h3]
        rw [ite_eq_right hnot, norm_zero, zero_pow (by norm_num)]
      · intro h; exact absurd (Finset.mem_univ x00) h
      · intro h; exact absurd (Finset.mem_univ x11) h
    have hnn : 0 ≤ ‖mpsState A‖ := norm_nonneg _
    nlinarith
  have hψ_norm : ‖schrodingerState p (1 / 5) (neelState 4)‖ = 1 := by
    rw [norm_schrodingerState, norm_neelState]
  have hdepth := circuitDepth_brickwork_le 2 2 initA blockA
  let V := Circuit.matrix (paramCircuit 4 (brickworkCnotLayout 2 2) initA blockA)
  have hlo : 0 ≤ truncatedLocalCost1 (1 / 2) V (schrodingerState p (1 / 5) (neelState 4)) := by
    rw [← truncatedLocalCost_one_eq (fun _ => (1 / 2 : ℝ))]
    have h1 := one_sub_max_mul_hs_le_truncatedLocalCost 1 (fun _ => (1 / 2 : ℝ)) (1 / 2)
      (by norm_num) (fun _ _ => le_rfl) V (schrodingerState p (1 / 5) (neelState 4)) hψ_norm
    have h2 := hilbertSchmidtStateCost_nonneg V (schrodingerState p (1 / 5) (neelState 4)) hψ_norm
    linarith
  have hhi : truncatedLocalCost1 (1 / 2) V (schrodingerState p (1 / 5) (neelState 4)) ≤
      hilbertSchmidtStateCost V (schrodingerState p (1 / 5) (neelState 4)) := by
    rw [← truncatedLocalCost_one_eq (fun _ => (1 / 2 : ℝ))]
    exact truncatedLocalCost_le_hs 1 (fun _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num) V _
  refine ⟨p, initA, blockA, Φ, A, rfl, rfl, rfl, ?_, paramCount_brickwork_fig8, hmat,
    by omega, hmax, hAnorm, hlo, hhi⟩
  simp [p]

end Papers.arxiv_2301_08609
