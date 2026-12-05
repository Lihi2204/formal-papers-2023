module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Eryganov, Jaroslav Hrdina, Aleš
   Návrat, "Quantization of Two- and Three-player Cooperative Games Based on QRA",
   arXiv:2310.18067, https://arxiv.org/abs/2310.18067. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18067.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantization of Two-Player Cooperative Games and Boundary Parameter Analysis

This module formalizes Section 3.1 (`article.tex`, lines 141–224), Section 5.1 (lines 575–612),
and the two-player probability benchmark of Section 6 (lines 758–765) of Eryganov, Hrdina, and
Návrat, *"Quantization of Two- and Three-player Cooperative Games Based on QRA"*
(`arXiv:2310.18067v1`) under standard Lean axioms:

1. **Two-Player Protocol Operators and Final State (`article.tex:154-175, 578-586`)**:
   - `twoPlayerEntangleOp`: the two-qubit EWL entanglement operator `\hat{J}(γ)` on `QubitSpace 2`,
     recovering `LinearMap.id` at `γ = 0` and mapping `|00⟩` to `(|00⟩ + i|11⟩) / √2` at
     `γ = π / 2` with Born-rule coalition probabilities `1 / 2` on `∅` and `Finset.univ`.
   - `twoPlayerStrategyOp`: the local strategy product `\hat{U}_1(p₁) ⊗ \hat{U}_2(p₂)` on
     `QubitSpace 2`, its wire commutativity, and its tensor-product matrix elements.
   - `twoPlayerFinalState`: the protocol final state `|ψ_f⟩` (`\eqref{psif}`), its normalization,
     its exact expansion `\eqref{psif2}` in the four coalition kets, and its four Born-rule
     coalition probabilities.
2. **Two-Player Quantum Shapley Value and Closed Formula (`article.tex:178-181, 588-609`)**:
   - `twoPlayerQuantumShapley` and its parametric closed forms `twoPlayerQuantumShapley_zero`,
     `twoPlayerQuantumShapley_one`, and `twoPlayerQuantumShapley_eq_closed_form`
     (`\eqref{shapley2}`).
3. **Boundary Tables 3, 4, and 5 (`article.tex:184-222`)**:
   - Exact evaluations across `(p₁, p₂) ∈ {0, π/4, π/2}²` for `γ = 0` (`table3_row_*`),
     `γ = π / 4` (`table4_row_*`), and `γ = π / 2` (`table5_row_*`).
4. **Qualitative Comparisons and Numerical Benchmarks (`article.tex:223, 758-765`)**:
   - Classical recovery at `(0, π/2, π/2)`, strict payoff penalty under deviations for strictly
     superadditive games (`v {0} + v {1} < v Finset.univ`), strict payoff gain for strictly
     subadditive games (`v Finset.univ < v {0} + v {1}`), the `64%` (`(6 + 3√2) / 16`) quantum
     Shapley value in Example 1 at `(π/4, π/2, π/4)`, and the Section 6 coalition probability
     benchmark at `(0, 3π/8, π/8)`.

## Source correspondence

- `article.tex` (`arXiv:2310.18067v1`):
  - Section 3.1, equations and prose (lines 154–181): `twoPlayerEntangleOp`, `twoPlayerStrategyOp`,
    `twoPlayerFinalState`, `twoPlayerQuantumShapley`.
  - Section 3.1, Tables 3–5 (`\label{hodnoty1}`,
    lines 184–222): `table3_row_zero`, `table3_row_pi_div_four`, `table3_row_pi_div_two`,
    `table4_row_zero`, `table4_row_pi_div_four`, `table4_row_pi_div_two`, `table5_row_zero`,
    `table5_row_pi_div_four`, `table5_row_pi_div_two`.
  - Section 3.1, qualitative regimes and Example 1 evaluation (line 223):
    `twoPlayerQuantumShapley_classical_recovery`, `twoPlayerQuantumShapley_lt_of_superadditive`,
    `twoPlayerQuantumShapley_lt_of_superadditive_of_nonneg`,
    `twoPlayerQuantumShapley_lt_of_superadditive_witness`,
    `twoPlayerQuantumShapley_lt_of_superadditive_counterexample`,
    `twoPlayerQuantumShapley_gt_of_subadditive_zero`,
    `twoPlayerQuantumShapley_gt_of_subadditive_one`,
    `twoPlayerQuantumShapley_ge_of_subadditive_zero`,
    `twoPlayerQuantumShapley_le_of_additive_nonneg`,
    `twoPlayerQuantumShapley_example1`, `twoPlayerQuantumShapley_example1_bounds`.
  - Section 5.1, Equations `\eqref{psif2}` and `\eqref{shapley2}` (lines 578–609):
    `twoPlayerFinalState_eq_ket_sum`, `twoPlayerQuantumShapley_zero`,
    `twoPlayerQuantumShapley_one`, `twoPlayerQuantumShapley_eq_closed_form`.
  - Section 6, two-player probability benchmark at `(0, 3π/8, π/8)` (lines 758–764):
    `coalitionProb_section6_benchmark`, `coalitionProb_section6_benchmark_bounds`.

## Formalization notes

1. **Bell-state relative phase (`article.tex`, line 162)**: Prose states that `\hat{J}(π/2)` maps
   `|00⟩` to `(|00⟩ + |11⟩) / √2`. For the matrix `\hat{J}(γ)` defined in lines 155–160,
   `\hat{J}(π/2)|00⟩ = (|00⟩ + i|11⟩) / √2` (`twoPlayerEntangleOp_pi_div_two_ket00` and
   `twoPlayerEntangleOp_pi_div_two_ne_real_bell`); the Born-rule coalition probabilities `1 / 2`
   for `∅` and `N` stated on line 163 hold unchanged (`|i|² = 1`).
2. **Table 4 off-diagonal corners (`article.tex`, Table 4 `\label{hodnoty2}`, lines 202 & 204)**:
   At `γ = π / 4`, the cells `(p₁, p₂) = (0, π/2)` and `(p₁, p₂) = (π/2, 0)` print
   `0.146 φ₁(N, v)` and `0.854 φ₁(N, v)`, whereas the definition of `\tilde{φ}_1` (line 179) and
   Equation `\eqref{shapley2}` (lines 604–609) yield `sin²(π/8) v({1}) = ((2 - √2) / 4) v({1}) ≈
   0.146 v({1})` and `cos²(π/8) v({1}) = ((2 + √2) / 4) v({1}) ≈ 0.854 v({1})`
   (`table4_row_zero`, `table4_row_pi_div_two`, `table4_off_diagonal_discrepancy`).
3. **Superadditive deviation penalty (`article.tex`, line 223)**: Under Section 2's general
   TU-game assumptions (`v : 2^N → ℝ`, `v(∅) = 0`), strict penalty at every deviation from
   `(0, π/2, π/2)` in `[0, π/2]³` holds iff `0 < φ_i(N, v)` (which holds automatically when
   `0 ≤ v({i})`, as formalized in `twoPlayerQuantumShapley_lt_of_superadditive_of_nonneg`). Without
   positivity, e.g. `v(∅) = 0, v({0}) = -2, v({1}) = 0, v(N) = 0`, we have `v({0}) + v({1}) < v(N)`
   while `φ₀(N, v) = -1 < 0 = \tilde{φ}_0(N, v, 0, 0, 0)`
   (`twoPlayerQuantumShapley_lt_of_superadditive_counterexample`).
-/

public section

namespace Papers.arxiv_2310_18067

open GameTheory.Coalition
open scoped InnerProductSpace

/-! ### 1. Auxiliary 2-qubit bitstrings, complex norm-squares, and `π / 8` trigonometry -/

private lemma coalitionToBits_fin2_empty :
    coalitionToBits (∅ : Finset (Fin 2)) = ![false, false] := by
  ext i
  fin_cases i <;> simp

private lemma coalitionToBits_fin2_singleton_zero :
    coalitionToBits ({0} : Finset (Fin 2)) = ![true, false] := by
  ext i
  fin_cases i <;> simp

private lemma coalitionToBits_fin2_singleton_one :
    coalitionToBits ({1} : Finset (Fin 2)) = ![false, true] := by
  ext i
  fin_cases i <;> simp

private lemma coalitionToBits_fin2_univ :
    coalitionToBits (Finset.univ : Finset (Fin 2)) = ![true, true] := by
  ext i
  fin_cases i <;> simp

private lemma bitFlip_pair_fin2_empty :
    QuantumInformation.bitFlip 1
      (QuantumInformation.bitFlip 0 (coalitionToBits (∅ : Finset (Fin 2)))) =
      coalitionToBits (Finset.univ : Finset (Fin 2)) := by
  ext i
  fin_cases i <;> simp [QuantumInformation.bitFlip_apply]

private lemma norm_sq_real_add_I_mul (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, one_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  ring

private lemma sqrt_two_div_two_eq_inv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith

private lemma sq_sqrt_two_div_two : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith [show (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 / 4 by ring]

private lemma cos_sq_pi_div_eight :
    Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have h2 : Real.cos (2 * (Real.pi / 8)) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 :=
    Real.cos_two_mul (Real.pi / 8)
  have harg : (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [harg, Real.cos_pi_div_four] at h2
  linarith

private lemma sin_sq_pi_div_eight :
    Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / 8)
  rw [cos_sq_pi_div_eight] at hcs
  linarith

private lemma cos_three_pi_div_eight :
    Real.cos (3 * Real.pi / 8) = Real.sin (Real.pi / 8) := by
  have harg : 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 := by ring
  rw [harg, Real.cos_pi_div_two_sub]

private lemma sin_three_pi_div_eight :
    Real.sin (3 * Real.pi / 8) = Real.cos (Real.pi / 8) := by
  have harg : 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 := by ring
  rw [harg, Real.sin_pi_div_two_sub]

private lemma sqrt_two_bounds :
    (14142 / 10000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 := by
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-! ### 2. Two-player entanglement, strategy operators, and protocol final state -/

/-- Two-qubit EWL entanglement operator `\hat{J}(γ)` on `QubitSpace 2` (`article.tex:155-160`). -/
noncomputable def twoPlayerEntangleOp (γ : ℝ) :
    QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2 :=
  entanglePairOp 0 1 γ

theorem twoPlayerEntangleOp_def (γ : ℝ) :
    twoPlayerEntangleOp γ = entanglePairOp 0 1 γ := by
  rfl

@[simp, grind =]
theorem twoPlayerEntangleOp_apply (γ : ℝ) (ψ : QuantumInformation.QubitSpace 2)
    (x : Fin 2 → Bool) :
    (twoPlayerEntangleOp γ ψ).ofLp x = (entanglePairOp 0 1 γ ψ).ofLp x := by
  rfl

@[simp]
theorem norm_twoPlayerEntangleOp (γ : ℝ) (ψ : QuantumInformation.QubitSpace 2) :
    ‖twoPlayerEntangleOp γ ψ‖ = ‖ψ‖ :=
  norm_entanglePairOp 0 1 γ ψ

/-- At zero entanglement `γ = 0`, `\hat{J}(0)` is the identity operator (`article.tex:162`). -/
@[simp]
theorem twoPlayerEntangleOp_zero :
    twoPlayerEntangleOp 0 = LinearMap.id := by
  ext ψ x
  simp [twoPlayerEntangleOp_apply]

/-- At maximal entanglement `γ = π / 2`, `\hat{J}(π/2)` maps `|00⟩` (`coalitionKet ∅`) to the
maximally entangled Bell-type state `(|00⟩ + i|11⟩) / √2` (`article.tex:155-162`). -/
theorem twoPlayerEntangleOp_pi_div_two_ket00 :
    twoPlayerEntangleOp (Real.pi / 2) (coalitionKet ∅) =
      ((Real.sqrt 2)⁻¹ : ℂ) • (coalitionKet ∅ + Complex.I • coalitionKet Finset.univ) := by
  rw [twoPlayerEntangleOp_def, coalitionKet_def, coalitionKet_def,
    entanglePairOp_ket (by decide : (0 : Fin 2) ≠ 1)]
  have harg : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [harg, Real.cos_pi_div_four, Real.sin_pi_div_four, sqrt_two_div_two_eq_inv,
    bitFlip_pair_fin2_empty]
  ext x
  simp only [coalitionToBits_empty, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Discrepancy witness for `article.tex:162`: because the `(1, 4)` entry of `\hat{J}(γ)` is
`i sin(γ / 2)`, `\hat{J}(π/2)|00⟩` carries a relative factor `i` on `|11⟩` and does not equal the
real-amplitude Bell state `(|00⟩ + |11⟩) / √2`. -/
theorem twoPlayerEntangleOp_pi_div_two_ne_real_bell :
    twoPlayerEntangleOp (Real.pi / 2) (coalitionKet ∅) ≠
      ((Real.sqrt 2)⁻¹ : ℂ) • (coalitionKet ∅ + coalitionKet Finset.univ) := by
  intro h
  rw [twoPlayerEntangleOp_pi_div_two_ket00] at h
  have him := congrArg (fun z : ℂ ↦ z.im)
    (congrFun (congrArg WithLp.ofLp h) (coalitionToBits (Finset.univ : Finset (Fin 2))))
  simp only [PiLp.smul_apply, PiLp.add_apply, coalitionKet_def, QuantumInformation.ket_apply,
    coalitionToBits_univ, coalitionToBits_empty, funext_iff, Fin.forall_fin_two,
    Bool.true_eq_false, and_self, ↓reduceIte, zero_add, smul_eq_mul, mul_one,
    ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
    Complex.I_re, mul_zero, add_zero] at him
  have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  linarith

/-- Born-rule coalition probabilities of the maximally entangled initial state
`\hat{J}(π/2)|00⟩`, confirming `p(∅) = 1 / 2`, `p(N) = 1 / 2`, and `p({0}) = p({1}) = 0`
(`article.tex:163`). -/
theorem coalitionProb_twoPlayerEntangleOp_pi_div_two :
    coalitionProb (twoPlayerEntangleOp (Real.pi / 2) (coalitionKet ∅)) ∅ = 1 / 2 ∧
      coalitionProb (twoPlayerEntangleOp (Real.pi / 2) (coalitionKet ∅)) Finset.univ = 1 / 2 ∧
      coalitionProb (twoPlayerEntangleOp (Real.pi / 2) (coalitionKet ∅)) {0} = 0 ∧
      coalitionProb (twoPlayerEntangleOp (Real.pi / 2) (coalitionKet ∅)) {1} = 0 := by
  rw [twoPlayerEntangleOp_pi_div_two_ket00]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [coalitionProb_eq_norm_sq_ofLp, coalitionKet_def, QuantumInformation.ket_apply,
      funext_iff]
  · simp [coalitionProb_eq_norm_sq_ofLp, coalitionKet_def, QuantumInformation.ket_apply,
      funext_iff]
  · simp [coalitionProb_eq_norm_sq_ofLp, coalitionKet_def, QuantumInformation.ket_apply,
      coalitionToBits_fin2_singleton_zero, funext_iff, Fin.forall_fin_two]
  · simp [coalitionProb_eq_norm_sq_ofLp, coalitionKet_def, QuantumInformation.ket_apply,
      coalitionToBits_fin2_singleton_one, funext_iff, Fin.forall_fin_two]

/-- Two-player local strategy operator `\hat{U}_1(p₁) ⊗ \hat{U}_2(p₂)` on `QubitSpace 2`
(`article.tex:165-173`). -/
noncomputable def twoPlayerStrategyOp (p₁ p₂ : ℝ) :
    QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2 :=
  (strategyGateOp 0 p₁).comp (strategyGateOp 1 p₂)

theorem twoPlayerStrategyOp_def (p₁ p₂ : ℝ) :
    twoPlayerStrategyOp p₁ p₂ = (strategyGateOp 0 p₁).comp (strategyGateOp 1 p₂) := by
  rfl

@[simp]
theorem twoPlayerStrategyOp_apply_state (p₁ p₂ : ℝ) (ψ : QuantumInformation.QubitSpace 2) :
    twoPlayerStrategyOp p₁ p₂ ψ = strategyGateOp 0 p₁ (strategyGateOp 1 p₂ ψ) := by
  rfl

theorem norm_twoPlayerStrategyOp (p₁ p₂ : ℝ) (ψ : QuantumInformation.QubitSpace 2) :
    ‖twoPlayerStrategyOp p₁ p₂ ψ‖ = ‖ψ‖ := by
  rw [twoPlayerStrategyOp_apply_state, norm_strategyGateOp, norm_strategyGateOp]

/-- Single-qubit strategy operators on wires `0` and `1` of `QubitSpace 2` commute. -/
theorem strategyGateOp_zero_comp_one (p₁ p₂ : ℝ) :
    (strategyGateOp (n := 2) 0 p₁).comp (strategyGateOp 1 p₂) =
      (strategyGateOp 1 p₂).comp (strategyGateOp 0 p₁) := by
  ext ψ x
  simp only [LinearMap.comp_apply, strategyGateOp_apply]
  have hf10 : QuantumInformation.bitFlip (1 : Fin 2) x 0 = x 0 :=
    QuantumInformation.bitFlip_ne x (by decide)
  have hf01 : QuantumInformation.bitFlip (0 : Fin 2) x 1 = x 1 :=
    QuantumInformation.bitFlip_ne x (by decide)
  have hcomm : QuantumInformation.bitFlip (1 : Fin 2) (QuantumInformation.bitFlip 0 x) =
      QuantumInformation.bitFlip 0 (QuantumInformation.bitFlip 1 x) := by
    ext k
    fin_cases k <;> simp [QuantumInformation.bitFlip_eval]
  rw [hf10, hf01, hcomm]
  cases x 0 <;> cases x 1 <;> simp <;> ring

/-- Tensor-product matrix elements of `twoPlayerStrategyOp p₁ p₂` factor as products of the
single-qubit `2 × 2` matrices `strategyMat p₁` and `strategyMat p₂` (`article.tex:165-173`). -/
theorem inner_ket_twoPlayerStrategyOp_eq_mul_strategyMat (p₁ p₂ : ℝ) (r₁ r₂ c₁ c₂ : Fin 2) :
    ⟪QuantumInformation.ket ![decide (r₁ = 1), decide (r₂ = 1)],
      twoPlayerStrategyOp p₁ p₂
        (QuantumInformation.ket ![decide (c₁ = 1), decide (c₂ = 1)])⟫_ℂ =
      strategyMat p₁ r₁ c₁ * strategyMat p₂ r₂ c₂ := by
  rw [QuantumInformation.inner_ket_left, twoPlayerStrategyOp_apply_state, strategyGateOp_apply,
    strategyGateOp_apply, strategyGateOp_apply]
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [QuantumInformation.ket_apply, QuantumInformation.bitFlip_apply, funext_iff,
      Fin.forall_fin_two]

/-- Final 2-qubit protocol state `|ψ_f⟩ = (\hat{U}_1(p₁) ⊗ \hat{U}_2(p₂)) \hat{J}(γ) |00⟩`
(`\eqref{psif}`, `article.tex:173`). -/
noncomputable def twoPlayerFinalState (γ p₁ p₂ : ℝ) : QuantumInformation.QubitSpace 2 :=
  twoPlayerStrategyOp p₁ p₂ (twoPlayerEntangleOp γ (coalitionKet ∅))

theorem twoPlayerFinalState_def (γ p₁ p₂ : ℝ) :
    twoPlayerFinalState γ p₁ p₂ =
      twoPlayerStrategyOp p₁ p₂ (twoPlayerEntangleOp γ (coalitionKet ∅)) := by
  rfl

/-- `twoPlayerFinalState γ p₁ p₂` is a normalized quantum state for all `(γ, p₁, p₂)`. -/
theorem isNormalizedState_twoPlayerFinalState (γ p₁ p₂ : ℝ) :
    QuantumInformation.IsNormalizedState (twoPlayerFinalState γ p₁ p₂) := by
  have h0 := isNormalizedState_coalitionKet (∅ : Finset (Fin 2))
  rw [QuantumInformation.isNormalizedState_iff] at h0 ⊢
  rw [twoPlayerFinalState_def, norm_twoPlayerStrategyOp, norm_twoPlayerEntangleOp, h0]

private lemma twoPlayerFinalState_ofLp_eq (γ p₁ p₂ : ℝ) (b₀ b₁ : Bool) :
    (twoPlayerFinalState γ p₁ p₂).ofLp ![b₀, b₁] =
      (if b₀ then -(Real.sin p₁ : ℂ) else (Real.cos p₁ : ℂ)) *
          (if b₁ then -(Real.sin p₂ : ℂ) else (Real.cos p₂ : ℂ)) *
          (Real.cos (γ / 2) : ℂ) +
        Complex.I * (Real.sin (γ / 2) : ℂ) *
          (if b₀ then (Real.cos p₁ : ℂ) else (Real.sin p₁ : ℂ)) *
          (if b₁ then (Real.cos p₂ : ℂ) else (Real.sin p₂ : ℂ)) := by
  simp only [twoPlayerFinalState_def, twoPlayerStrategyOp_apply_state, strategyGateOp_apply,
    twoPlayerEntangleOp_apply, entanglePairOp_apply, coalitionKet_def,
    QuantumInformation.ket_apply, coalitionToBits_empty, QuantumInformation.bitFlip_apply,
    Function.update_apply, funext_iff, Fin.forall_fin_two, Fin.isValue]
  cases b₀ <;> cases b₁ <;> simp <;> ring

/-- Amplitude of `twoPlayerFinalState γ p₁ p₂` at `|00⟩` (`![false, false]`, `∅`), matching
Equation `\eqref{psif2}` (`article.tex:580, 582`). -/
theorem twoPlayerFinalState_apply_ff (γ p₁ p₂ : ℝ) :
    (twoPlayerFinalState γ p₁ p₂).ofLp ![false, false] =
      (Real.cos (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.cos p₂ : ℂ)) +
        Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.sin p₂ : ℂ)) := by
  rw [twoPlayerFinalState_ofLp_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Amplitude of `twoPlayerFinalState γ p₁ p₂` at `|01⟩` (`![false, true]`, `{1}`), matching
Equation `\eqref{psif2}` (`article.tex:581, 583`). -/
theorem twoPlayerFinalState_apply_ft (γ p₁ p₂ : ℝ) :
    (twoPlayerFinalState γ p₁ p₂).ofLp ![false, true] =
      -(Real.cos (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.sin p₂ : ℂ)) +
        Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.cos p₂ : ℂ)) := by
  rw [twoPlayerFinalState_ofLp_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Amplitude of `twoPlayerFinalState γ p₁ p₂` at `|10⟩` (`![true, false]`, `{0}`), matching
Equation `\eqref{psif2}` (`article.tex:581, 583`). -/
theorem twoPlayerFinalState_apply_tf (γ p₁ p₂ : ℝ) :
    (twoPlayerFinalState γ p₁ p₂).ofLp ![true, false] =
      -(Real.cos (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.cos p₂ : ℂ)) +
        Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.sin p₂ : ℂ)) := by
  rw [twoPlayerFinalState_ofLp_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Amplitude of `twoPlayerFinalState γ p₁ p₂` at `|11⟩` (`![true, true]`, `Finset.univ`),
matching Equation `\eqref{psif2}` (`article.tex:582, 584`). -/
theorem twoPlayerFinalState_apply_tt (γ p₁ p₂ : ℝ) :
    (twoPlayerFinalState γ p₁ p₂).ofLp ![true, true] =
      (Real.cos (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.sin p₂ : ℂ)) +
        Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.cos p₂ : ℂ)) := by
  rw [twoPlayerFinalState_ofLp_eq]
  simp only [↓reduceIte]
  ring

/-- Exact coalition-ket expansion of `twoPlayerFinalState γ p₁ p₂` (`\eqref{psif2}`,
`article.tex:578-586`). -/
theorem twoPlayerFinalState_eq_ket_sum (γ p₁ p₂ : ℝ) :
    twoPlayerFinalState γ p₁ p₂ =
      ((Real.cos (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.cos p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.sin p₂ : ℂ))) •
            coalitionKet ∅ +
      (-(Real.cos (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.sin p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.cos p₂ : ℂ))) •
            coalitionKet {1} +
      (-(Real.cos (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.cos p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.sin p₂ : ℂ))) •
            coalitionKet {0} +
      ((Real.cos (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.sin p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.cos p₂ : ℂ))) •
            coalitionKet Finset.univ := by
  ext x
  have hx : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hx, twoPlayerFinalState_ofLp_eq]
  cases x 0 <;> cases x 1 <;>
    simp [coalitionKet_def, QuantumInformation.ket_apply, coalitionToBits_fin2_singleton_one,
      coalitionToBits_fin2_singleton_zero, funext_iff, Fin.forall_fin_two] <;>
    ring

/-- Born-rule probability of the empty coalition `∅` (`|00⟩`) in `twoPlayerFinalState γ p₁ p₂`. -/
theorem coalitionProb_twoPlayerFinalState_empty (γ p₁ p₂ : ℝ) :
    coalitionProb (twoPlayerFinalState γ p₁ p₂) ∅ =
      Real.cos (γ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.cos p₂ ^ 2 +
        Real.sin (γ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.sin p₂ ^ 2 := by
  rw [coalitionProb_eq_norm_sq_ofLp, coalitionToBits_fin2_empty, twoPlayerFinalState_apply_ff]
  have hcast :
      (Real.cos (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.cos p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.sin p₂ : ℂ)) =
        ((Real.cos (γ / 2) * (Real.cos p₁ * Real.cos p₂) : ℝ) : ℂ) +
          Complex.I * ((Real.sin (γ / 2) * (Real.sin p₁ * Real.sin p₂) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul]
    ring
  rw [hcast, norm_sq_real_add_I_mul]
  ring

/-- Born-rule probability of singleton coalition `{0}` (`|10⟩`, Player 1) in
`twoPlayerFinalState γ p₁ p₂`. -/
theorem coalitionProb_twoPlayerFinalState_singleton_zero (γ p₁ p₂ : ℝ) :
    coalitionProb (twoPlayerFinalState γ p₁ p₂) {0} =
      Real.cos (γ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.cos p₂ ^ 2 +
        Real.sin (γ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.sin p₂ ^ 2 := by
  rw [coalitionProb_eq_norm_sq_ofLp, coalitionToBits_fin2_singleton_zero,
    twoPlayerFinalState_apply_tf]
  have hcast :
      -(Real.cos (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.cos p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.sin p₂ : ℂ)) =
        ((-Real.cos (γ / 2) * (Real.sin p₁ * Real.cos p₂) : ℝ) : ℂ) +
          Complex.I * ((Real.sin (γ / 2) * (Real.cos p₁ * Real.sin p₂) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [hcast, norm_sq_real_add_I_mul]
  ring

/-- Born-rule probability of singleton coalition `{1}` (`|01⟩`, Player 2) in
`twoPlayerFinalState γ p₁ p₂`. -/
theorem coalitionProb_twoPlayerFinalState_singleton_one (γ p₁ p₂ : ℝ) :
    coalitionProb (twoPlayerFinalState γ p₁ p₂) {1} =
      Real.cos (γ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.sin p₂ ^ 2 +
        Real.sin (γ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.cos p₂ ^ 2 := by
  rw [coalitionProb_eq_norm_sq_ofLp, coalitionToBits_fin2_singleton_one,
    twoPlayerFinalState_apply_ft]
  have hcast :
      -(Real.cos (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.sin p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.cos p₂ : ℂ)) =
        ((-Real.cos (γ / 2) * (Real.cos p₁ * Real.sin p₂) : ℝ) : ℂ) +
          Complex.I * ((Real.sin (γ / 2) * (Real.sin p₁ * Real.cos p₂) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [hcast, norm_sq_real_add_I_mul]
  ring

/-- Born-rule probability of the grand coalition `Finset.univ` (`|11⟩`, `{0, 1}`) in
`twoPlayerFinalState γ p₁ p₂`. -/
theorem coalitionProb_twoPlayerFinalState_univ (γ p₁ p₂ : ℝ) :
    coalitionProb (twoPlayerFinalState γ p₁ p₂) Finset.univ =
      Real.cos (γ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.sin p₂ ^ 2 +
        Real.sin (γ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.cos p₂ ^ 2 := by
  rw [coalitionProb_eq_norm_sq_ofLp, coalitionToBits_fin2_univ, twoPlayerFinalState_apply_tt]
  have hcast :
      (Real.cos (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.sin p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.cos p₂ : ℂ)) =
        ((Real.cos (γ / 2) * (Real.sin p₁ * Real.sin p₂) : ℝ) : ℂ) +
          Complex.I * ((Real.sin (γ / 2) * (Real.cos p₁ * Real.cos p₂) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul]
    ring
  rw [hcast, norm_sq_real_add_I_mul]
  ring

/-! ### 3. Two-player quantum Shapley value and parametric formula `\eqref{shapley2}` -/

/-- Quantum Shapley value `\tilde{φ}_i(N, v, γ, p₁, p₂)` of player `i` in the two-player quantum
cooperative game (`article.tex:178-181`). -/
noncomputable def twoPlayerQuantumShapley (v : Finset (Fin 2) → ℝ) (γ p₁ p₂ : ℝ)
    (i : Fin 2) : ℝ :=
  quantumShapleyValue v (twoPlayerFinalState γ p₁ p₂) i

theorem twoPlayerQuantumShapley_def (v : Finset (Fin 2) → ℝ) (γ p₁ p₂ : ℝ) (i : Fin 2) :
    twoPlayerQuantumShapley v γ p₁ p₂ i =
      quantumShapleyValue v (twoPlayerFinalState γ p₁ p₂) i := by
  rfl

/-- Closed-form expression for player `0` (`\tilde{φ}_1`, `article.tex:590-592`). -/
theorem twoPlayerQuantumShapley_zero {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0)
    (γ p₁ p₂ : ℝ) :
    twoPlayerQuantumShapley v γ p₁ p₂ 0 =
      (Real.cos (γ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.cos p₂ ^ 2 +
          Real.sin (γ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.sin p₂ ^ 2) * v {0} +
        (Real.cos (γ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.sin p₂ ^ 2 +
          Real.sin (γ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.cos p₂ ^ 2) * shapleyValue v 0 := by
  rw [twoPlayerQuantumShapley_def, quantumShapleyValue_fin_two h0,
    coalitionProb_twoPlayerFinalState_singleton_zero, coalitionProb_twoPlayerFinalState_univ]

/-- Closed-form expression for player `1` (`\tilde{φ}_2`, `article.tex:597-599`). -/
theorem twoPlayerQuantumShapley_one {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0)
    (γ p₁ p₂ : ℝ) :
    twoPlayerQuantumShapley v γ p₁ p₂ 1 =
      (Real.cos (γ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.sin p₂ ^ 2 +
          Real.sin (γ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.cos p₂ ^ 2) * v {1} +
        (Real.cos (γ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.sin p₂ ^ 2 +
          Real.sin (γ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.cos p₂ ^ 2) * shapleyValue v 1 := by
  rw [twoPlayerQuantumShapley_def, quantumShapleyValue_fin_two h0,
    coalitionProb_twoPlayerFinalState_singleton_one, coalitionProb_twoPlayerFinalState_univ]

/-- Unified closed-form Equation `\eqref{shapley2}` (`article.tex:604-609`) for player `i ∈ Fin 2`
in any zero-normalized two-player cooperative game (`v ∅ = 0`). -/
theorem twoPlayerQuantumShapley_eq_closed_form {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0)
    (γ p₁ p₂ : ℝ) (i : Fin 2) :
    twoPlayerQuantumShapley v γ p₁ p₂ i =
      (Real.cos (γ / 2) ^ 2 * Real.sin (![p₁, p₂] i) ^ 2 * Real.cos (![p₁, p₂] (1 - i)) ^ 2 +
          Real.sin (γ / 2) ^ 2 * Real.cos (![p₁, p₂] i) ^ 2 *
            Real.sin (![p₁, p₂] (1 - i)) ^ 2) * v {i} +
        (Real.cos (γ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.sin p₂ ^ 2 +
          Real.sin (γ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.cos p₂ ^ 2) *
          (v {i} / 2 + (v Finset.univ - v (Finset.univ.erase i)) / 2) := by
  fin_cases i
  · rw [Fin.zero_eta, twoPlayerQuantumShapley_zero h0, shapleyValue_fin_two_of_empty_eq_zero h0]
    simp
  · rw [Fin.mk_one, twoPlayerQuantumShapley_one h0, shapleyValue_fin_two_of_empty_eq_zero h0]
    have hsub : (1 : Fin 2) - 1 = 0 := by decide
    rw [hsub]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-! ### 4. Boundary Tables 3, 4, and 5 -/

/-- Table 3 (`\label{hodnoty1}`, `article.tex:189`), row `p₁ = 0` at `γ = 0`. -/
theorem table3_row_zero {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0) :
    twoPlayerQuantumShapley v 0 0 0 0 = 0 ∧
      twoPlayerQuantumShapley v 0 0 (Real.pi / 4) 0 = 0 ∧
      twoPlayerQuantumShapley v 0 0 (Real.pi / 2) 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [twoPlayerQuantumShapley_zero h0]

/-- Table 3 (`\label{hodnoty1}`, `article.tex:190`), row `p₁ = π / 4` at `γ = 0`. -/
theorem table3_row_pi_div_four {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0) :
    twoPlayerQuantumShapley v 0 (Real.pi / 4) 0 0 = (1 / 2 : ℝ) * v {0} ∧
      twoPlayerQuantumShapley v 0 (Real.pi / 4) (Real.pi / 4) 0 =
        (1 / 4 : ℝ) * v {0} + (1 / 4 : ℝ) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v 0 (Real.pi / 4) (Real.pi / 2) 0 =
        (1 / 2 : ℝ) * shapleyValue v 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [twoPlayerQuantumShapley_zero h0]
     simp only [zero_div, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four,
       Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two, sq_sqrt_two_div_two]
     ring)

/-- Table 3 (`\label{hodnoty1}`, `article.tex:191`), row `p₁ = π / 2` at `γ = 0`. -/
theorem table3_row_pi_div_two {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0) :
    twoPlayerQuantumShapley v 0 (Real.pi / 2) 0 0 = v {0} ∧
      twoPlayerQuantumShapley v 0 (Real.pi / 2) (Real.pi / 4) 0 =
        (1 / 2 : ℝ) * v {0} + (1 / 2 : ℝ) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v 0 (Real.pi / 2) (Real.pi / 2) 0 = shapleyValue v 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [twoPlayerQuantumShapley_zero h0]
  · rw [twoPlayerQuantumShapley_zero h0]
    simp only [zero_div, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.cos_pi_div_two, Real.sin_pi_div_two, sq_sqrt_two_div_two]
    ring
  · simp [twoPlayerQuantumShapley_zero h0]

/-- Table 4 (`\label{hodnoty2}`, `article.tex:202`), row `p₁ = 0` at `γ = π / 4` (exact
mathematical values; note `(0, π/2)` equals `sin²(π/8) v({0}) = ((2 - √2) / 4) v({0})`). -/
theorem table4_row_zero {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0) :
    twoPlayerQuantumShapley v (Real.pi / 4) 0 0 0 =
        ((2 - Real.sqrt 2) / 4) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v (Real.pi / 4) 0 (Real.pi / 4) 0 =
        ((2 - Real.sqrt 2) / 8) * v {0} + ((2 - Real.sqrt 2) / 8) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v (Real.pi / 4) 0 (Real.pi / 2) 0 =
        ((2 - Real.sqrt 2) / 4) * v {0} := by
  have harg : Real.pi / 4 / 2 = Real.pi / 8 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [twoPlayerQuantumShapley_zero h0, harg, sin_sq_pi_div_eight]
    simp
  · rw [twoPlayerQuantumShapley_zero h0, harg, sin_sq_pi_div_eight]
    simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_four, Real.cos_pi_div_four,
      sq_sqrt_two_div_two]
    ring
  · rw [twoPlayerQuantumShapley_zero h0, harg, sin_sq_pi_div_eight]
    simp

/-- Table 4 (`\label{hodnoty2}`, `article.tex:203`), row `p₁ = π / 4` at `γ = π / 4`. -/
theorem table4_row_pi_div_four {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0) :
    twoPlayerQuantumShapley v (Real.pi / 4) (Real.pi / 4) 0 0 =
        ((2 + Real.sqrt 2) / 8) * v {0} + ((2 - Real.sqrt 2) / 8) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) 0 =
        (1 / 4 : ℝ) * v {0} + (1 / 4 : ℝ) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) 0 =
        ((2 - Real.sqrt 2) / 8) * v {0} + ((2 + Real.sqrt 2) / 8) * shapleyValue v 0 := by
  have harg : Real.pi / 4 / 2 = Real.pi / 8 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [twoPlayerQuantumShapley_zero h0, harg, cos_sq_pi_div_eight, sin_sq_pi_div_eight]
    simp only [Real.sin_pi_div_four, Real.cos_pi_div_four, sq_sqrt_two_div_two, Real.cos_zero,
      Real.sin_zero]
    ring
  · rw [twoPlayerQuantumShapley_zero h0, harg, cos_sq_pi_div_eight, sin_sq_pi_div_eight]
    simp only [Real.sin_pi_div_four, Real.cos_pi_div_four, sq_sqrt_two_div_two]
    ring
  · rw [twoPlayerQuantumShapley_zero h0, harg, cos_sq_pi_div_eight, sin_sq_pi_div_eight]
    simp only [Real.sin_pi_div_four, Real.cos_pi_div_four, sq_sqrt_two_div_two,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring

/-- Table 4 (`\label{hodnoty2}`, `article.tex:204`), row `p₁ = π / 2` at `γ = π / 4` (exact
mathematical values; note `(π/2, 0)` equals `cos²(π/8) v({0}) = ((2 + √2) / 4) v({0})`). -/
theorem table4_row_pi_div_two {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0) :
    twoPlayerQuantumShapley v (Real.pi / 4) (Real.pi / 2) 0 0 =
        ((2 + Real.sqrt 2) / 4) * v {0} ∧
      twoPlayerQuantumShapley v (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0 =
        ((2 + Real.sqrt 2) / 8) * v {0} + ((2 + Real.sqrt 2) / 8) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v (Real.pi / 4) (Real.pi / 2) (Real.pi / 2) 0 =
        ((2 + Real.sqrt 2) / 4) * shapleyValue v 0 := by
  have harg : Real.pi / 4 / 2 = Real.pi / 8 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [twoPlayerQuantumShapley_zero h0, harg, cos_sq_pi_div_eight]
    simp
  · rw [twoPlayerQuantumShapley_zero h0, harg, cos_sq_pi_div_eight]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four,
      Real.cos_pi_div_four, sq_sqrt_two_div_two]
    ring
  · rw [twoPlayerQuantumShapley_zero h0, harg, cos_sq_pi_div_eight]
    simp

/-- Genuine-game counterexample to the printed off-diagonal corner cells `(0, π/2)` and `(π/2, 0)`
of Table 4 (`\label{hodnoty2}`, `article.tex:202, 204`) on `example1Game.toGame`: the true
quantum Shapley values multiply `v {0} = 1` rather than `shapleyValue v 0 = 1 / 2`. -/
theorem table4_off_diagonal_discrepancy :
    twoPlayerQuantumShapley example1Game.toGame (Real.pi / 4) 0 (Real.pi / 2) 0 ≠
        Real.sin (Real.pi / 8) ^ 2 * shapleyValue example1Game.toGame 0 ∧
      twoPlayerQuantumShapley example1Game.toGame (Real.pi / 4) (Real.pi / 2) 0 0 ≠
        Real.cos (Real.pi / 8) ^ 2 * shapleyValue example1Game.toGame 0 := by
  have hv0 : example1Game.toGame {0} = 1 :=
    SimpleGame.toGame_of_mem
      (mem_example1Game_winning_iff_nonempty.mpr (Finset.singleton_nonempty 0))
  have hsh : shapleyValue example1Game.toGame 0 = 1 / 2 := by
    rw [← SimpleGame.shapleyShubikIndex_def]
    exact example1Game_shapleyShubikIndex_zero
  have hb := sqrt_two_bounds
  constructor
  · rw [(table4_row_zero example1Game.toGame_empty).2.2, sin_sq_pi_div_eight, hv0, hsh]
    intro h
    linarith
  · rw [(table4_row_pi_div_two example1Game.toGame_empty).1, cos_sq_pi_div_eight, hv0, hsh]
    intro h
    linarith

private lemma twoPlayerQuantumShapley_pi_div_two_zero {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0)
    (p₁ p₂ : ℝ) :
    twoPlayerQuantumShapley v (Real.pi / 2) p₁ p₂ 0 =
      (1 / 2 : ℝ) * (Real.sin p₁ ^ 2 * Real.cos p₂ ^ 2 + Real.cos p₁ ^ 2 * Real.sin p₂ ^ 2) *
          v {0} +
        (1 / 2 : ℝ) * (Real.sin p₁ ^ 2 * Real.sin p₂ ^ 2 + Real.cos p₁ ^ 2 * Real.cos p₂ ^ 2) *
          shapleyValue v 0 := by
  have harg : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [twoPlayerQuantumShapley_zero h0, harg]
  simp only [Real.sin_pi_div_four, Real.cos_pi_div_four, sq_sqrt_two_div_two]
  ring

/-- Table 5 (`\label{hodnoty3}`, `article.tex:215`), row `p₁ = 0` at `γ = π / 2`. -/
theorem table5_row_zero {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0) :
    twoPlayerQuantumShapley v (Real.pi / 2) 0 0 0 =
        (1 / 2 : ℝ) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v (Real.pi / 2) 0 (Real.pi / 4) 0 =
        (1 / 4 : ℝ) * v {0} + (1 / 4 : ℝ) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v (Real.pi / 2) 0 (Real.pi / 2) 0 =
        (1 / 2 : ℝ) * v {0} := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [twoPlayerQuantumShapley_pi_div_two_zero h0]
     simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_four, Real.cos_pi_div_four,
       sq_sqrt_two_div_two, Real.sin_pi_div_two, Real.cos_pi_div_two]
     ring)

/-- Table 5 (`\label{hodnoty3}`, `article.tex:216`), row `p₁ = π / 4` at `γ = π / 2`. -/
theorem table5_row_pi_div_four {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0) :
    twoPlayerQuantumShapley v (Real.pi / 2) (Real.pi / 4) 0 0 =
        (1 / 4 : ℝ) * v {0} + (1 / 4 : ℝ) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v (Real.pi / 2) (Real.pi / 4) (Real.pi / 4) 0 =
        (1 / 4 : ℝ) * v {0} + (1 / 4 : ℝ) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v (Real.pi / 2) (Real.pi / 4) (Real.pi / 2) 0 =
        (1 / 4 : ℝ) * v {0} + (1 / 4 : ℝ) * shapleyValue v 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [twoPlayerQuantumShapley_pi_div_two_zero h0]
     simp only [Real.sin_pi_div_four, Real.cos_pi_div_four, sq_sqrt_two_div_two, Real.sin_zero,
       Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two]
     ring)

/-- Table 5 (`\label{hodnoty3}`, `article.tex:217`), row `p₁ = π / 2` at `γ = π / 2`. -/
theorem table5_row_pi_div_two {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0) :
    twoPlayerQuantumShapley v (Real.pi / 2) (Real.pi / 2) 0 0 =
        (1 / 2 : ℝ) * v {0} ∧
      twoPlayerQuantumShapley v (Real.pi / 2) (Real.pi / 2) (Real.pi / 4) 0 =
        (1 / 4 : ℝ) * v {0} + (1 / 4 : ℝ) * shapleyValue v 0 ∧
      twoPlayerQuantumShapley v (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 =
        (1 / 2 : ℝ) * shapleyValue v 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [twoPlayerQuantumShapley_pi_div_two_zero h0]
     simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero,
       Real.sin_pi_div_four, Real.cos_pi_div_four, sq_sqrt_two_div_two]
     ring)

/-! ### 5. Classical recovery, superadditive penalty vs. subadditive gain, and benchmarks -/

/-- Classical recovery (`article.tex:223`): at `(γ, p₁, p₂) = (0, π/2, π/2)`, the two-player
quantum Shapley value coincides with the classical `shapleyValue` for both players. -/
theorem twoPlayerQuantumShapley_classical_recovery {v : Finset (Fin 2) → ℝ} (h0 : v ∅ = 0)
    (i : Fin 2) :
    twoPlayerQuantumShapley v 0 (Real.pi / 2) (Real.pi / 2) i = shapleyValue v i := by
  fin_cases i
  · exact (table3_row_pi_div_two h0).2.2
  · simp [twoPlayerQuantumShapley_one h0]

private lemma coalitionProb_univ_eq_one_iff_classical {γ p₁ p₂ : ℝ}
    (hγ : γ ∈ Set.Icc 0 (Real.pi / 2))
    (hp₁ : p₁ ∈ Set.Icc 0 (Real.pi / 2))
    (hp₂ : p₂ ∈ Set.Icc 0 (Real.pi / 2))
    (huniv : coalitionProb (twoPlayerFinalState γ p₁ p₂) Finset.univ = 1) :
    γ = 0 ∧ p₁ = Real.pi / 2 ∧ p₂ = Real.pi / 2 := by
  rw [coalitionProb_twoPlayerFinalState_univ] at huniv
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcγ_pos : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have hcγ2_pos : 0 < Real.cos (γ / 2) ^ 2 := sq_pos_of_pos hcγ_pos
  have hsγ2_nn : 0 ≤ Real.sin (γ / 2) ^ 2 := sq_nonneg _
  have hcsγ : Real.cos (γ / 2) ^ 2 + Real.sin (γ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (γ / 2)
  have hs1_le : Real.sin p₁ ^ 2 ≤ 1 := Real.sin_sq_le_one p₁
  have hs2_le : Real.sin p₂ ^ 2 ≤ 1 := Real.sin_sq_le_one p₂
  have hc1_le : Real.cos p₁ ^ 2 ≤ 1 := Real.cos_sq_le_one p₁
  have hc2_le : Real.cos p₂ ^ 2 ≤ 1 := Real.cos_sq_le_one p₂
  have hs1_nn : 0 ≤ Real.sin p₁ ^ 2 := sq_nonneg _
  have hs2_nn : 0 ≤ Real.sin p₂ ^ 2 := sq_nonneg _
  have hc1_nn : 0 ≤ Real.cos p₁ ^ 2 := sq_nonneg _
  have hc2_nn : 0 ≤ Real.cos p₂ ^ 2 := sq_nonneg _
  have hprod_s_le : Real.sin p₁ ^ 2 * Real.sin p₂ ^ 2 ≤ 1 := by nlinarith
  have hprod_c_le : Real.cos p₁ ^ 2 * Real.cos p₂ ^ 2 ≤ 1 := by nlinarith
  have hs_prod_eq : Real.sin p₁ ^ 2 * Real.sin p₂ ^ 2 = 1 := by
    nlinarith
  have hs1_eq : Real.sin p₁ ^ 2 = 1 := by nlinarith
  have hs2_eq : Real.sin p₂ ^ 2 = 1 := by nlinarith
  have hc1_eq : Real.cos p₁ ^ 2 = 0 := by
    linarith [Real.cos_sq_add_sin_sq p₁]
  have hc2_eq : Real.cos p₂ ^ 2 = 0 := by
    linarith [Real.cos_sq_add_sin_sq p₂]
  have hsγ_eq : Real.sin (γ / 2) ^ 2 = 0 := by
    rw [hs1_eq, hs2_eq, hc1_eq] at huniv
    linarith
  have hγ0 : γ = 0 := by
    by_contra hne
    have hγpos : 0 < γ / 2 := by
      have : 0 < γ := lt_of_le_of_ne hγ.1 (Ne.symm hne)
      linarith
    have hspos : 0 < Real.sin (γ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hγpos (by linarith [hγ.2])
    have : 0 < Real.sin (γ / 2) ^ 2 := sq_pos_of_pos hspos
    linarith
  have hp1_eq : p₁ = Real.pi / 2 := by
    by_contra hne
    have hlt : p₁ < Real.pi / 2 := lt_of_le_of_ne hp₁.2 hne
    have hcpos : 0 < Real.cos p₁ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hp₁.1], hlt⟩
    have : 0 < Real.cos p₁ ^ 2 := sq_pos_of_pos hcpos
    linarith
  have hp2_eq : p₂ = Real.pi / 2 := by
    by_contra hne
    have hlt : p₂ < Real.pi / 2 := lt_of_le_of_ne hp₂.2 hne
    have hcpos : 0 < Real.cos p₂ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hp₂.1], hlt⟩
    have : 0 < Real.cos p₂ ^ 2 := sq_pos_of_pos hcpos
    linarith
  exact ⟨hγ0, hp1_eq, hp2_eq⟩

/-- Strict superadditive deviation penalty (`article.tex:223`): when `v ∅ = 0`,
`0 < shapleyValue v i`, and `v {0} + v {1} < v Finset.univ`, every parameter triple
`(γ, p₁, p₂) ∈ [0, π/2]³` distinct from the classical point `(0, π/2, π/2)` strictly lowers
player `i`'s quantum Shapley value below `shapleyValue v i`. -/
theorem twoPlayerQuantumShapley_lt_of_superadditive {v : Finset (Fin 2) → ℝ}
    (h0 : v ∅ = 0) {i : Fin 2} (hpos : 0 < shapleyValue v i)
    (hsup : v {0} + v {1} < v Finset.univ)
    {γ p₁ p₂ : ℝ} (hγ : γ ∈ Set.Icc 0 (Real.pi / 2))
    (hp₁ : p₁ ∈ Set.Icc 0 (Real.pi / 2)) (hp₂ : p₂ ∈ Set.Icc 0 (Real.pi / 2))
    (hne : (γ, p₁, p₂) ≠ (0, Real.pi / 2, Real.pi / 2)) :
    twoPlayerQuantumShapley v γ p₁ p₂ i < shapleyValue v i := by
  set ψ := twoPlayerFinalState γ p₁ p₂
  have hsum : coalitionProb ψ ∅ + coalitionProb ψ {0} + coalitionProb ψ {1} +
      coalitionProb ψ Finset.univ = 1 := by
    have hs := sum_coalitionProb_eq_one (isNormalizedState_twoPlayerFinalState γ p₁ p₂)
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hs
    linarith
  have hp_empty : 0 ≤ coalitionProb ψ ∅ := coalitionProb_nonneg ψ ∅
  have hp_0 : 0 ≤ coalitionProb ψ {0} := coalitionProb_nonneg ψ {0}
  have hp_1 : 0 ≤ coalitionProb ψ {1} := coalitionProb_nonneg ψ {1}
  have huniv_ne : coalitionProb ψ Finset.univ ≠ 1 := by
    intro hu
    rcases coalitionProb_univ_eq_one_iff_classical hγ hp₁ hp₂ hu with ⟨rfl, rfl, rfl⟩
    exact hne rfl
  have hnot_all_zero : ¬ (coalitionProb ψ ∅ = 0 ∧ coalitionProb ψ {0} = 0 ∧
      coalitionProb ψ {1} = 0) := by
    rintro ⟨ze, z0, z1⟩
    apply huniv_ne
    linarith
  rw [twoPlayerQuantumShapley_def, quantumShapleyValue_fin_two h0]
  fin_cases i
  · dsimp only at hpos ⊢
    rw [Fin.zero_eta] at hpos ⊢
    have hsh0 : shapleyValue v 0 = v {0} / 2 + (v Finset.univ - v {1}) / 2 := by
      have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have h := shapleyValue_fin_two_of_empty_eq_zero h0 0
      rw [herase] at h
      exact h
    have hdiff : shapleyValue v 0 -
        (coalitionProb ψ {0} * v {0} + coalitionProb ψ Finset.univ * shapleyValue v 0) =
        (coalitionProb ψ ∅ + coalitionProb ψ {1}) * shapleyValue v 0 +
          coalitionProb ψ {0} * ((v Finset.univ - v {0} - v {1}) / 2) := by
      linear_combination -(shapleyValue v 0) * hsum + (coalitionProb ψ {0}) * hsh0
    have hpos_diff : 0 < (coalitionProb ψ ∅ + coalitionProb ψ {1}) * shapleyValue v 0 +
        coalitionProb ψ {0} * ((v Finset.univ - v {0} - v {1}) / 2) := by
      by_cases h0z : coalitionProb ψ {0} = 0
      · have hsum_pos : 0 < coalitionProb ψ ∅ + coalitionProb ψ {1} := by
          by_contra hle
          apply hnot_all_zero
          exact ⟨by linarith, h0z, by linarith⟩
        nlinarith
      · have h0pos : 0 < coalitionProb ψ {0} := lt_of_le_of_ne hp_0 (Ne.symm h0z)
        nlinarith
    linarith
  · dsimp only at hpos ⊢
    rw [Fin.mk_one] at hpos ⊢
    have hsh1 : shapleyValue v 1 = v {1} / 2 + (v Finset.univ - v {0}) / 2 := by
      have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      have h := shapleyValue_fin_two_of_empty_eq_zero h0 1
      rw [herase] at h
      exact h
    have hdiff : shapleyValue v 1 -
        (coalitionProb ψ {1} * v {1} + coalitionProb ψ Finset.univ * shapleyValue v 1) =
        (coalitionProb ψ ∅ + coalitionProb ψ {0}) * shapleyValue v 1 +
          coalitionProb ψ {1} * ((v Finset.univ - v {0} - v {1}) / 2) := by
      linear_combination -(shapleyValue v 1) * hsum + (coalitionProb ψ {1}) * hsh1
    have hpos_diff : 0 < (coalitionProb ψ ∅ + coalitionProb ψ {0}) * shapleyValue v 1 +
        coalitionProb ψ {1} * ((v Finset.univ - v {0} - v {1}) / 2) := by
      by_cases h1z : coalitionProb ψ {1} = 0
      · have hsum_pos : 0 < coalitionProb ψ ∅ + coalitionProb ψ {0} := by
          by_contra hle
          apply hnot_all_zero
          exact ⟨by linarith, by linarith, h1z⟩
        nlinarith
      · have h1pos : 0 < coalitionProb ψ {1} := lt_of_le_of_ne hp_1 (Ne.symm h1z)
        nlinarith
    linarith

/-- Nonnegative-singleton specialization of `twoPlayerQuantumShapley_lt_of_superadditive`
(`article.tex:223`): when `v ∅ = 0`, `0 ≤ v {i}`, and `v {0} + v {1} < v Finset.univ`,
every `(γ, p₁, p₂) ∈ [0, π/2]³` distinct from `(0, π/2, π/2)` satisfies
`twoPlayerQuantumShapley v γ p₁ p₂ i < shapleyValue v i`. -/
theorem twoPlayerQuantumShapley_lt_of_superadditive_of_nonneg {v : Finset (Fin 2) → ℝ}
    (h0 : v ∅ = 0) {i : Fin 2} (hi : 0 ≤ v {i}) (hsup : v {0} + v {1} < v Finset.univ)
    {γ p₁ p₂ : ℝ} (hγ : γ ∈ Set.Icc 0 (Real.pi / 2))
    (hp₁ : p₁ ∈ Set.Icc 0 (Real.pi / 2)) (hp₂ : p₂ ∈ Set.Icc 0 (Real.pi / 2))
    (hne : (γ, p₁, p₂) ≠ (0, Real.pi / 2, Real.pi / 2)) :
    twoPlayerQuantumShapley v γ p₁ p₂ i < shapleyValue v i := by
  have hpos : 0 < shapleyValue v i := by
    rw [shapleyValue_fin_two_of_empty_eq_zero h0]
    fin_cases i
    · dsimp only at hi ⊢
      rw [Fin.zero_eta] at hi ⊢
      have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [he]
      linarith
    · dsimp only at hi ⊢
      rw [Fin.mk_one] at hi ⊢
      have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [he]
      linarith
  exact twoPlayerQuantumShapley_lt_of_superadditive h0 hpos hsup hγ hp₁ hp₂ hne

/-- Non-degenerate joint satisfiability witness for `twoPlayerQuantumShapley_lt_of_superadditive`
(`article.tex:223`): for the superadditive unanimity game `v(S) = 1` if `S = N` else `0`, player
`0` has `shapleyValue v 0 = 1 / 2 > 0`, `v {0} + v {1} = 0 < 1 = v N`, and at `(0, 0, 0) ∈
[0, π/2]³` distinct from `(0, π/2, π/2)` satisfies `twoPlayerQuantumShapley v 0 0 0 0 = 0 <
1 / 2 = shapleyValue v 0`. -/
theorem twoPlayerQuantumShapley_lt_of_superadditive_witness :
    ∃ v : Finset (Fin 2) → ℝ, v ∅ = 0 ∧ 0 < shapleyValue v 0 ∧
      v {0} + v {1} < v Finset.univ ∧ (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) ∧
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ≠ (0, Real.pi / 2, Real.pi / 2) ∧
      twoPlayerQuantumShapley v 0 0 0 0 < shapleyValue v 0 := by
  let v : Finset (Fin 2) → ℝ := fun S ↦ if S = Finset.univ then 1 else 0
  have hne_e : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hne_0 : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hne_1 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h0 : v ∅ = 0 := by simp [v, hne_e]
  have hsup : v {0} + v {1} < v Finset.univ := by simp [v, hne_0, hne_1]
  have hpos : 0 < shapleyValue v 0 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [shapleyValue_fin_two_of_empty_eq_zero h0 0, he]
    simp [v, hne_0, hne_1]
  have hpi : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hne : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ≠ (0, Real.pi / 2, Real.pi / 2) := fun h ↦ by
    have h2 := congrArg (fun t : ℝ × ℝ × ℝ ↦ t.2.1) h
    dsimp only at h2
    linarith [Real.pi_pos]
  exact ⟨v, h0, hpos, hsup, hpi, hne,
    twoPlayerQuantumShapley_lt_of_superadditive h0 hpos hsup hpi hpi hpi hne⟩

/-- Counterexample showing that `0 < shapleyValue v i` (or `0 ≤ v {i}`) cannot be dropped from
`twoPlayerQuantumShapley_lt_of_superadditive` (`article.tex:223`): for `v(∅) = 0, v({0}) = -2,
v({1}) = 0, v(N) = 0`, we have `v({0}) + v({1}) < v N` while `(0, 0, 0) ∈ [0, π/2]³` strictly
improves `twoPlayerQuantumShapley v 0 0 0 0 = 0 > -1 = shapleyValue v 0`. -/
theorem twoPlayerQuantumShapley_lt_of_superadditive_counterexample :
    ∃ v : Finset (Fin 2) → ℝ, v ∅ = 0 ∧ v {0} + v {1} < v Finset.univ ∧
      (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) ∧
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ≠ (0, Real.pi / 2, Real.pi / 2) ∧
      shapleyValue v 0 < twoPlayerQuantumShapley v 0 0 0 0 := by
  let v : Finset (Fin 2) → ℝ := fun S ↦ if S = {0} then -2 else 0
  have h0 : v ∅ = 0 := by simp [v]
  have hne1 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  have hneu : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
  have hsup : v {0} + v {1} < v Finset.univ := by simp [v, hne1, hneu]
  have hsh : shapleyValue v 0 = -1 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [shapleyValue_fin_two_of_empty_eq_zero h0 0, he]
    simp [v, hne1, hneu]
  have hpi : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hne : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ≠ (0, Real.pi / 2, Real.pi / 2) := fun h ↦ by
    have h2 := congrArg (fun t : ℝ × ℝ × ℝ ↦ t.2.1) h
    dsimp only at h2
    linarith [Real.pi_pos]
  refine ⟨v, h0, hsup, hpi, hne, ?_⟩
  rw [(table3_row_zero h0).1, hsh]
  norm_num

/-- Subadditive advantage (`article.tex:223`): when `v ∅ = 0` and `v Finset.univ < v {0} + v {1}`,
player `0` achieves `v {0}` at `(γ, p₁, p₂) = (0, π/2, 0)`, strictly exceeding the classical
`shapleyValue v 0`. -/
theorem twoPlayerQuantumShapley_gt_of_subadditive_zero {v : Finset (Fin 2) → ℝ}
    (h0 : v ∅ = 0) (hsub : v Finset.univ < v {0} + v {1}) :
    twoPlayerQuantumShapley v 0 (Real.pi / 2) 0 0 = v {0} ∧
      shapleyValue v 0 < twoPlayerQuantumShapley v 0 (Real.pi / 2) 0 0 := by
  have heq : twoPlayerQuantumShapley v 0 (Real.pi / 2) 0 0 = v {0} :=
    (table3_row_pi_div_two h0).1
  have hsh0 : shapleyValue v 0 = v {0} / 2 + (v Finset.univ - v {1}) / 2 := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h := shapleyValue_fin_two_of_empty_eq_zero h0 0
    rw [herase] at h
    exact h
  exact ⟨heq, by linarith⟩

/-- Subadditive advantage for player `1` (`article.tex:223`): when `v ∅ = 0` and
`v Finset.univ < v {0} + v {1}`, player `1` achieves `v {1}` at `(γ, p₁, p₂) = (0, 0, π/2)`,
strictly exceeding the classical `shapleyValue v 1`. -/
theorem twoPlayerQuantumShapley_gt_of_subadditive_one {v : Finset (Fin 2) → ℝ}
    (h0 : v ∅ = 0) (hsub : v Finset.univ < v {0} + v {1}) :
    twoPlayerQuantumShapley v 0 0 (Real.pi / 2) 1 = v {1} ∧
      shapleyValue v 1 < twoPlayerQuantumShapley v 0 0 (Real.pi / 2) 1 := by
  have heq : twoPlayerQuantumShapley v 0 0 (Real.pi / 2) 1 = v {1} := by
    simp [twoPlayerQuantumShapley_one h0]
  have hsh1 : shapleyValue v 1 = v {1} / 2 + (v Finset.univ - v {0}) / 2 := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have h := shapleyValue_fin_two_of_empty_eq_zero h0 1
    rw [herase] at h
    exact h
  exact ⟨heq, by linarith⟩

/-- Weakly subadditive non-strict advantage (`article.tex:223`): when `v ∅ = 0` and
`v Finset.univ ≤ v {0} + v {1}`, `shapleyValue v 0 ≤ twoPlayerQuantumShapley v 0 (π/2) 0 0`. -/
theorem twoPlayerQuantumShapley_ge_of_subadditive_zero {v : Finset (Fin 2) → ℝ}
    (h0 : v ∅ = 0) (hsub : v Finset.univ ≤ v {0} + v {1}) :
    shapleyValue v 0 ≤ twoPlayerQuantumShapley v 0 (Real.pi / 2) 0 0 := by
  rw [(table3_row_pi_div_two h0).1]
  have hsh0 : shapleyValue v 0 = v {0} / 2 + (v Finset.univ - v {1}) / 2 := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h := shapleyValue_fin_two_of_empty_eq_zero h0 0
    rw [herase] at h
    exact h
  linarith

/-- Boundary additive-game bound (`article.tex:223`): when `v ∅ = 0`, `v Finset.univ = v {0} +
v {1}`, and `0 ≤ v {i}`, no protocol parameters yield a strict payoff gain over `shapleyValue v i`,
so strict subadditivity `v Finset.univ < v {0} + v {1}` is required for strict improvement. -/
theorem twoPlayerQuantumShapley_le_of_additive_nonneg {v : Finset (Fin 2) → ℝ}
    (h0 : v ∅ = 0) (hadd : v Finset.univ = v {0} + v {1}) {i : Fin 2} (hi : 0 ≤ v {i})
    (γ p₁ p₂ : ℝ) :
    twoPlayerQuantumShapley v γ p₁ p₂ i ≤ shapleyValue v i := by
  set ψ := twoPlayerFinalState γ p₁ p₂
  have hsum : coalitionProb ψ ∅ + coalitionProb ψ {0} + coalitionProb ψ {1} +
      coalitionProb ψ Finset.univ = 1 := by
    have hs := sum_coalitionProb_eq_one (isNormalizedState_twoPlayerFinalState γ p₁ p₂)
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
      decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hs
    linarith
  have hp_empty : 0 ≤ coalitionProb ψ ∅ := coalitionProb_nonneg ψ ∅
  have hp_0 : 0 ≤ coalitionProb ψ {0} := coalitionProb_nonneg ψ {0}
  have hp_1 : 0 ≤ coalitionProb ψ {1} := coalitionProb_nonneg ψ {1}
  have hsh_eq : shapleyValue v i = v {i} := by
    rw [shapleyValue_fin_two_of_empty_eq_zero h0]
    fin_cases i
    · dsimp only
      have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [Fin.zero_eta, he]
      linarith
    · dsimp only
      have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [Fin.mk_one, he]
      linarith
  rw [twoPlayerQuantumShapley_def, quantumShapleyValue_fin_two h0, hsh_eq]
  have hcoeff_le : coalitionProb ψ {i} + coalitionProb ψ Finset.univ ≤ 1 := by
    fin_cases i
    · dsimp only
      rw [Fin.zero_eta]
      linarith
    · dsimp only
      rw [Fin.mk_one]
      linarith
  nlinarith

/-- Exact quantum Shapley value `(6 + 3√2) / 16` of player `0` in Example 1
at `(γ, p₁, p₂) = (π/4, π/2, π/4)` (`article.tex:223`). -/
theorem twoPlayerQuantumShapley_example1 :
    twoPlayerQuantumShapley example1Game.toGame (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0 =
      (6 + 3 * Real.sqrt 2) / 16 := by
  rw [(table4_row_pi_div_two example1Game.toGame_empty).2.1]
  have hv0 : example1Game.toGame {0} = 1 :=
    SimpleGame.toGame_of_mem
      (mem_example1Game_winning_iff_nonempty.mpr (Finset.singleton_nonempty 0))
  have hsh : shapleyValue example1Game.toGame 0 = 1 / 2 := by
    rw [← SimpleGame.shapleyShubikIndex_def]
    exact example1Game_shapleyShubikIndex_zero
  rw [hv0, hsh]
  ring

/-- Numerical enclosure confirming the `64%` (`0.6401... > 0.50`) payoff reported in
`article.tex:223` for Example 1 at `(γ, p₁, p₂) = (π/4, π/2, π/4)`. -/
theorem twoPlayerQuantumShapley_example1_bounds :
    (64 / 100 : ℝ) <
        twoPlayerQuantumShapley example1Game.toGame
          (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0 ∧
      twoPlayerQuantumShapley example1Game.toGame
          (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0 < (641 / 1000 : ℝ) := by
  rw [twoPlayerQuantumShapley_example1]
  have hb := sqrt_two_bounds
  constructor <;> linarith

/-- Section 6 two-player probability benchmark at `(γ, p₁, p₂) = (0, 3π/8, π/8)`
(`article.tex:758-764`): exact symbolic coalition probabilities `1 / 8`, `(3 + 2√2) / 8`,
`1 / 8`, and `(3 - 2√2) / 8`. -/
theorem coalitionProb_section6_benchmark :
    coalitionProb (twoPlayerFinalState 0 (3 * Real.pi / 8) (Real.pi / 8)) ∅ = 1 / 8 ∧
      coalitionProb (twoPlayerFinalState 0 (3 * Real.pi / 8) (Real.pi / 8)) {0} =
        (3 + 2 * Real.sqrt 2) / 8 ∧
      coalitionProb (twoPlayerFinalState 0 (3 * Real.pi / 8) (Real.pi / 8)) Finset.univ = 1 / 8 ∧
      coalitionProb (twoPlayerFinalState 0 (3 * Real.pi / 8) (Real.pi / 8)) {1} =
        (3 - 2 * Real.sqrt 2) / 8 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coalitionProb_twoPlayerFinalState_empty, cos_three_pi_div_eight, sin_sq_pi_div_eight,
      cos_sq_pi_div_eight]
    simp only [zero_div, Real.cos_zero, one_pow, one_mul, Real.sin_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    nlinarith
  · rw [coalitionProb_twoPlayerFinalState_singleton_zero, sin_three_pi_div_eight,
      cos_sq_pi_div_eight]
    simp only [zero_div, Real.cos_zero, one_pow, one_mul, Real.sin_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    nlinarith
  · rw [coalitionProb_twoPlayerFinalState_univ, sin_three_pi_div_eight, cos_sq_pi_div_eight,
      sin_sq_pi_div_eight]
    simp only [zero_div, Real.cos_zero, one_pow, one_mul, Real.sin_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    nlinarith
  · rw [coalitionProb_twoPlayerFinalState_singleton_one, cos_three_pi_div_eight,
      sin_sq_pi_div_eight]
    simp only [zero_div, Real.cos_zero, one_pow, one_mul, Real.sin_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    nlinarith

/-- Four-decimal numerical enclosures matching the computer-algebra listing in Section 6
(`0.1250`, `0.7286`, `0.1250`, `0.0214`, `article.tex:760-763`). -/
theorem coalitionProb_section6_benchmark_bounds :
    (7285 / 10000 : ℝ) <
        coalitionProb (twoPlayerFinalState 0 (3 * Real.pi / 8) (Real.pi / 8)) {0} ∧
      coalitionProb (twoPlayerFinalState 0 (3 * Real.pi / 8) (Real.pi / 8)) {0} <
        (7286 / 10000 : ℝ) ∧
      (214 / 10000 : ℝ) <
        coalitionProb (twoPlayerFinalState 0 (3 * Real.pi / 8) (Real.pi / 8)) {1} ∧
      coalitionProb (twoPlayerFinalState 0 (3 * Real.pi / 8) (Real.pi / 8)) {1} <
        (215 / 10000 : ℝ) := by
  rw [coalitionProb_section6_benchmark.2.1, coalitionProb_section6_benchmark.2.2.2]
  have hb := sqrt_two_bounds
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2310_18067
