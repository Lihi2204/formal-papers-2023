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

public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2310_18067.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Player Quantum Cooperative Game Protocol, Gate Symmetry, and Section 6 Regimes

This module formalizes the three-player quantum cooperative game protocol and its parametric
analysis (`article.tex`, Sections 3.2, 4, 5.2, and 6) from Eryganov, Hrdina, and Návrat,
*"Quantization of Two- and Three-player Cooperative Games Based on QRA"* (`arXiv:2310.18067v1`)
under standard Lean axioms:

1. **Section 3.2 & Section 4 Pairwise Entanglement Gates and Ordering Symmetry**:
   the three two-qubit entanglement operators `entangle12Op`, `entangle23Op`, and the
   SWAP-conjugated gate `entangle13ViaSwapOp` on `QubitSpace 3`, the identity
   `entangle13ViaSwapOp γ₁₃ = entanglePairOp 0 2 γ₁₃`, pairwise commutativity for arbitrary
   real parameters, and ordering invariance of `threePlayerJ2Op` across all `3! = 6` gate
   permutations (`article.tex:234, 267, 272, 530-568`).
2. **Section 3.2 & Section 5.2.1 GHZ Gate, 4-Term Entangled State, and Classical Recovery**:
   the discrete three-qubit GHZ operator `threePlayerJ3Op`, the explicit 4-term computational-basis
   state `\hat{J}_3(0)\hat{J}_2(\gamma_{12}, \gamma_{13}, \gamma_{23})\ket{000}` supported on
   even-cardinality coalitions (`article.tex:676-680`), the parallel strategy layer
   `threePlayerStrategyOp`, normalized final state `threePlayerFinalState` (`\eqref{3hraci}`),
   `threePlayerQuantumShapley`, and recovery of the classical Shapley value at
   `(\gamma_{123}, \gamma_{12}, \gamma_{13}, \gamma_{23}, p_1, p_2, p_3) =
   (false, 0, 0, 0, \pi/2, \pi/2, \pi/2)`.
3. **Section 6 Parameter Regimes for Example 2 (`\label{1}`–`\label{5}`, Figures 3–7)**:
   closed-form expressions, exact corner evaluations, player symmetry, global upper bounds, and
   strict interior superiority at `(p_1, p_3) = (\pi/6, \pi/3) \in (0, \pi/2)^2` (for
   `\gamma_{123} = true`) and `(p_1, p_3) = (\pi/6, \pi/6) \in (0, \pi/2)^2` (for
   `\gamma_{123} = false`, corresponding to the surface plotted in `51.png`) over all four
   boundary corners for the 3-player weighted majority game `example2Game` (`article.tex:834-882`).

## Main declarations

- `Papers.arxiv_2310_18067.entangle12Op`, `Papers.arxiv_2310_18067.entangle23Op`,
  `Papers.arxiv_2310_18067.entangle13ViaSwapOp`,
  `Papers.arxiv_2310_18067.entangle13ViaSwapOp_eq_entanglePairOp`.
- `Papers.arxiv_2310_18067.threePlayerJ2Op`,
  `Papers.arxiv_2310_18067.entangle12Op_comm_entangle23Op`,
  `Papers.arxiv_2310_18067.entangle12Op_comm_entangle13ViaSwapOp`,
  `Papers.arxiv_2310_18067.entangle23Op_comm_entangle13ViaSwapOp`,
  `Papers.arxiv_2310_18067.threePlayerJ2Op_ordering_invariance`.
- `Papers.arxiv_2310_18067.threePlayerJ3Op`,
  `Papers.arxiv_2310_18067.threePlayerJ3Op_true_ket000`,
  `Papers.arxiv_2310_18067.threePlayerJ3Op_false_threePlayerJ2Op_ket000`.
- `Papers.arxiv_2310_18067.threePlayerStrategyOp`,
  `Papers.arxiv_2310_18067.threePlayerFinalState`,
  `Papers.arxiv_2310_18067.isNormalizedState_threePlayerFinalState`,
  `Papers.arxiv_2310_18067.threePlayerQuantumShapley`,
  `Papers.arxiv_2310_18067.threePlayerQuantumShapley_classical_recovery`.
- `Papers.arxiv_2310_18067.ex2QShapley`,
  `Papers.arxiv_2310_18067.ex2QShapley_regime1`,
  `Papers.arxiv_2310_18067.ex2QShapley_regime2`,
  `Papers.arxiv_2310_18067.ex2QShapley_regime3`,
  `Papers.arxiv_2310_18067.ex2QShapley_regime4`,
  `Papers.arxiv_2310_18067.ex2QShapley_regime5`,
  `Papers.arxiv_2310_18067.ex2QShapley_regime5_interior_strict_gt_corners`,
  `Papers.arxiv_2310_18067.ex2QShapley_regime5_false`,
  `Papers.arxiv_2310_18067.ex2QShapley_regime5_false_corners`,
  `Papers.arxiv_2310_18067.ex2QShapley_regime5_false_at_interior_point`,
  `Papers.arxiv_2310_18067.ex2QShapley_regime5_false_interior_strict_gt_corners`.

## Source correspondence

- `article.tex` (`arXiv:2310.18067v1`):
  - Section 3.2, three-player protocol (`\label{3hraci}`, lines 225–268): `entangle12Op`,
    `entangle23Op`, `entangle13ViaSwapOp`, `entangle13ViaSwapOp_eq_entanglePairOp`,
    `threePlayerJ2Op`, `threePlayerJ3Op`, `threePlayerJ3Op_false`, `threePlayerJ3Op_true_ket000`,
    `threePlayerStrategyOp`, `threePlayerFinalState`, `isNormalizedState_threePlayerFinalState`,
    `threePlayerQuantumShapley`, `threePlayerQuantumShapley_classical_recovery`.
  - Section 4, pairwise entanglement gate ordering invariance (lines 267, 272, 530–568):
    `entangle12Op_comm_entangle23Op`, `entangle12Op_comm_entangle13ViaSwapOp`,
    `entangle23Op_comm_entangle13ViaSwapOp`, `threePlayerJ2Op_ordering_invariance`.
  - Section 5.2.1, intermediate entangled state for `\gamma_{123} = 0` (lines 660–682):
    `threePlayerJ2Op_ket000`, `threePlayerJ3Op_false_threePlayerJ2Op_ket000`.
  - Section 6, quantized Example 2 regimes (`\label{1}`–`\label{5}`, lines 834–882):
    `ex2QShapley`, `ex2QShapley_regime1`, `ex2QShapley_regime1_at_zero`,
    `ex2QShapley_regime1_at_pi_div_two`, `ex2QShapley_regime1_gt_classical`,
    `ex2QShapley_regime1_le`, `ex2QShapley_regime1_player_symm`, `ex2QShapley_regime2`,
    `ex2QShapley_regime2_at_zero`, `ex2QShapley_regime2_at_pi_div_two`, `ex2QShapley_regime2_le`,
    `ex2QShapley_regime3`, `ex2QShapley_regime3_at_corners`, `ex2QShapley_regime3_le`,
    `ex2QShapley_regime3_lt_of_mem_Ioo`, `ex2QShapley_regime4`, `ex2QShapley_regime4_at_zero`,
    `ex2QShapley_regime4_at_pi_div_two`, `ex2QShapley_regime4_le`, `ex2QShapley_regime5`,
    `ex2QShapley_regime5_corners`, `ex2QShapley_regime5_at_interior_point`,
    `ex2QShapley_regime5_interior_strict_gt_corners`, `ex2QShapley_regime5_false`,
    `ex2QShapley_regime5_false_corners`, `ex2QShapley_regime5_false_at_interior_point`,
    `ex2QShapley_regime5_false_interior_strict_gt_corners`.

## Formalization notes

- **Figure 7 (`\label{5}`, `51.png`, `article.tex:874`, `arXiv:2310.18067v1`)**: The caption of
  Figure 7 specifies `(\gamma_{123}, \gamma_{12}, \gamma_{13}, \gamma_{23}, p_2) =
  (1, \pi/3, 3\pi/4, \pi/3, 3\pi/4)`, whereas the surface actually plotted in `51.png`—with
  boundary corner values `\approx 0.1631` at `(0, 0)`, `0.0625` at `(0, \pi/2)` and `(\pi/2, 0)`,
  `\approx 0.0452` at `(\pi/2, \pi/2)`, and an interior peak `> 0.20`—corresponds to
  `\gamma_{123} = 0` (`false`) with the same `(\gamma_{12}, \gamma_{13}, \gamma_{23}, p_2) =
  (\pi/3, 3\pi/4, \pi/3, 3\pi/4)`. Both parameterizations exhibit the strict interior maximum
  phenomenon (`article.tex:844-845`), and both are formalized here: `ex2QShapley_regime5*` treats
  the literal caption (`\gamma_{123} = true`), while `ex2QShapley_regime5_false*` treats the
  surface plotted in `51.png` (`\gamma_{123} = false`).
-/

public section

namespace Papers.arxiv_2310_18067

open GameTheory.Coalition QuantumInformation

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-! ### 1. Pairwise entanglement gates and all-6-permutations ordering invariance -/

/-- Pairwise entanglement gate `\hat{J}(\gamma_{12}) \otimes \mathrm{Id}` acting on players `0`
and `1` in `QubitSpace 3` (`article.tex:234`). -/
noncomputable def entangle12Op (γ₁₂ : ℝ) : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 :=
  entanglePairOp 0 1 γ₁₂

theorem entangle12Op_def (γ₁₂ : ℝ) : entangle12Op γ₁₂ = entanglePairOp 0 1 γ₁₂ := by
  rfl

/-- Pairwise entanglement gate `\mathrm{Id} \otimes \hat{J}(\gamma_{23})` acting on players `1`
and `2` in `QubitSpace 3` (`article.tex:234`). -/
noncomputable def entangle23Op (γ₂₃ : ℝ) : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 :=
  entanglePairOp 1 2 γ₂₃

theorem entangle23Op_def (γ₂₃ : ℝ) : entangle23Op γ₂₃ = entanglePairOp 1 2 γ₂₃ := by
  rfl

/-- Pairwise entanglement gate
`(\mathrm{SWAP} \otimes \mathrm{Id})(\mathrm{Id} \otimes \hat{J}(\gamma_{13}))
(\mathrm{SWAP} \otimes \mathrm{Id})` entangling players `0` and `2` via wire transposition in
`QubitSpace 3` (`article.tex:234`). -/
noncomputable def entangle13ViaSwapOp (γ₁₃ : ℝ) : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 :=
  (swapWireOp 0 1).comp ((entanglePairOp 1 2 γ₁₃).comp (swapWireOp 0 1))

theorem entangle13ViaSwapOp_def (γ₁₃ : ℝ) :
    entangle13ViaSwapOp γ₁₃ =
      (swapWireOp 0 1).comp ((entanglePairOp 1 2 γ₁₃).comp (swapWireOp 0 1)) := by
  rfl

/-- Conjugating `\mathrm{Id} \otimes \hat{J}(\gamma_{13})` by `\mathrm{SWAP}(0, 1)` realizes the
direct two-wire entanglement operator `entanglePairOp 0 2 γ₁₃` (`article.tex:234, 656`). -/
theorem entangle13ViaSwapOp_eq_entanglePairOp (γ₁₃ : ℝ) :
    entangle13ViaSwapOp γ₁₃ = entanglePairOp 0 2 γ₁₃ := by
  ext ψ : 1
  ext x
  rw [entangle13ViaSwapOp_def]
  simp only [LinearMap.comp_apply, swapWireOp_apply, entanglePairOp_apply]
  have hid : (x ∘ Equiv.swap (0 : Fin 3) 1) ∘ Equiv.swap (0 : Fin 3) 1 = x := by ext k; simp
  have hs0 : (x ∘ Equiv.swap (0 : Fin 3) 1) 1 = x 0 := by
    change x (Equiv.swap (0 : Fin 3) 1 1) = x 0; decide +revert
  have hs2 : (x ∘ Equiv.swap (0 : Fin 3) 1) 2 = x 2 := by
    change x (Equiv.swap (0 : Fin 3) 1 2) = x 2; decide +revert
  have hflip :
      bitFlip 2 (bitFlip 1 (x ∘ Equiv.swap (0 : Fin 3) 1)) ∘ Equiv.swap (0 : Fin 3) 1 =
        bitFlip 2 (bitFlip 0 x) := by
    ext k
    fin_cases k
    · change bitFlip 2 (bitFlip 1 (x ∘ Equiv.swap (0 : Fin 3) 1)) (Equiv.swap (0 : Fin 3) 1 0) = _
      have he0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
      rw [he0]; simp [bitFlip_eval]
    · change bitFlip 2 (bitFlip 1 (x ∘ Equiv.swap (0 : Fin 3) 1)) (Equiv.swap (0 : Fin 3) 1 1) = _
      have he1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
      rw [he1]; simp [bitFlip_eval]
    · change bitFlip 2 (bitFlip 1 (x ∘ Equiv.swap (0 : Fin 3) 1)) (Equiv.swap (0 : Fin 3) 1 2) = _
      have he2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      rw [he2]; simp [bitFlip_eval, he2]
  rw [hid, hs0, hs2, hflip]

private lemma bitFlip_comm_apply {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip j x) = bitFlip j (bitFlip i x) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext k
    by_cases hki : k = i
    · subst hki; simp [bitFlip_eval, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [bitFlip_eval, Ne.symm hij]
      · simp [bitFlip_eval, hki, hkj]

/-- Wire symmetry `entanglePairOp i j γ = entanglePairOp j i γ` on `QubitSpace n`. -/
theorem entanglePairOp_symm {n : ℕ} (i j : Fin n) (γ : ℝ) :
    entanglePairOp i j γ = entanglePairOp j i γ := by
  ext ψ : 1
  ext x
  simp only [entanglePairOp_apply, bitFlip_comm_apply i j x]
  rw [if_congr eq_comm rfl rfl]

private lemma entanglePairOp_comm_shared {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (α β : ℝ) :
    (entanglePairOp i j α).comp (entanglePairOp j k β) =
      (entanglePairOp j k β).comp (entanglePairOp i j α) := by
  ext ψ : 1
  ext x
  simp only [LinearMap.comp_apply, entanglePairOp_apply]
  have h4 : bitFlip j (bitFlip i (bitFlip k (bitFlip j x))) = bitFlip k (bitFlip i x) := by
    rw [bitFlip_comm_apply k j x, bitFlip_comm_apply i j (bitFlip k x), bitFlip_bitFlip,
      bitFlip_comm_apply i k x]
  have h4' : bitFlip k (bitFlip j (bitFlip j (bitFlip i x))) = bitFlip k (bitFlip i x) := by
    rw [bitFlip_bitFlip]
  have hsign1 :
      (bitFlip k (bitFlip j x) i = bitFlip k (bitFlip j x) j) ↔ ¬ (x i = x j) := by
    have hi' : bitFlip k (bitFlip j x) i = x i := by simp [bitFlip_eval, hij, hik]
    have hj' : bitFlip k (bitFlip j x) j = !x j := by simp [bitFlip_eval, hjk]
    rw [hi', hj']; cases x i <;> cases x j <;> decide
  have hsign2 :
      (bitFlip j (bitFlip i x) j = bitFlip j (bitFlip i x) k) ↔ ¬ (x j = x k) := by
    have hj' : bitFlip j (bitFlip i x) j = !x j := by simp [bitFlip_eval, Ne.symm hij]
    have hk' : bitFlip j (bitFlip i x) k = x k := by simp [bitFlip_eval, Ne.symm hjk, Ne.symm hik]
    rw [hj', hk']; cases x j <;> cases x k <;> decide
  rw [h4, h4', if_congr hsign1 rfl rfl, if_congr hsign2 rfl rfl]
  cases x i <;> cases x j <;> cases x k <;>
    (apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring)

/-- Three-player pairwise entanglement operator `\hat{J}_2(\gamma_{12}, \gamma_{13}, \gamma_{23})`
on `QubitSpace 3` (`article.tex:234`). -/
noncomputable def threePlayerJ2Op (γ₁₂ γ₁₃ γ₂₃ : ℝ) : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 :=
  (entangle13ViaSwapOp γ₁₃).comp ((entangle23Op γ₂₃).comp (entangle12Op γ₁₂))

theorem threePlayerJ2Op_def (γ₁₂ γ₁₃ γ₂₃ : ℝ) :
    threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ =
      (entangle13ViaSwapOp γ₁₃).comp ((entangle23Op γ₂₃).comp (entangle12Op γ₁₂)) := by
  rfl

/-- Pairwise commutativity of `entangle12Op γ₁₂` and `entangle23Op γ₂₃` (`article.tex:267, 530`). -/
theorem entangle12Op_comm_entangle23Op (γ₁₂ γ₂₃ : ℝ) :
    (entangle12Op γ₁₂).comp (entangle23Op γ₂₃) =
      (entangle23Op γ₂₃).comp (entangle12Op γ₁₂) := by
  rw [entangle12Op_def, entangle23Op_def]
  exact entanglePairOp_comm_shared (by decide) (by decide) (by decide) γ₁₂ γ₂₃

/-- Pairwise commutativity of `entangle12Op γ₁₂` and `entangle13ViaSwapOp γ₁₃`
(`article.tex:267, 530`). -/
theorem entangle12Op_comm_entangle13ViaSwapOp (γ₁₂ γ₁₃ : ℝ) :
    (entangle12Op γ₁₂).comp (entangle13ViaSwapOp γ₁₃) =
      (entangle13ViaSwapOp γ₁₃).comp (entangle12Op γ₁₂) := by
  rw [entangle12Op_def, entangle13ViaSwapOp_eq_entanglePairOp, entanglePairOp_symm 0 1]
  exact entanglePairOp_comm_shared (by decide) (by decide) (by decide) γ₁₂ γ₁₃

/-- Pairwise commutativity of `entangle23Op γ₂₃` and `entangle13ViaSwapOp γ₁₃`
(`article.tex:267, 530`). -/
theorem entangle23Op_comm_entangle13ViaSwapOp (γ₂₃ γ₁₃ : ℝ) :
    (entangle23Op γ₂₃).comp (entangle13ViaSwapOp γ₁₃) =
      (entangle13ViaSwapOp γ₁₃).comp (entangle23Op γ₂₃) := by
  rw [entangle23Op_def, entangle13ViaSwapOp_eq_entanglePairOp, entanglePairOp_symm 0 2]
  exact entanglePairOp_comm_shared (by decide) (by decide) (by decide) γ₂₃ γ₁₃

/-- Ordering invariance of `\hat{J}_2(\gamma_{12}, \gamma_{13}, \gamma_{23})`: all `3! = 6`
orderings of the three pairwise entanglement gates `entangle12Op γ₁₂`, `entangle13ViaSwapOp γ₁₃`,
and `entangle23Op γ₂₃` define the identical linear operator `threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃`
(`article.tex:267, 272, 530-568`). -/
theorem threePlayerJ2Op_ordering_invariance (γ₁₂ γ₁₃ γ₂₃ : ℝ) :
    (entangle13ViaSwapOp γ₁₃).comp ((entangle12Op γ₁₂).comp (entangle23Op γ₂₃)) =
        threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ ∧
      (entangle23Op γ₂₃).comp ((entangle13ViaSwapOp γ₁₃).comp (entangle12Op γ₁₂)) =
        threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ ∧
      (entangle23Op γ₂₃).comp ((entangle12Op γ₁₂).comp (entangle13ViaSwapOp γ₁₃)) =
        threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ ∧
      (entangle12Op γ₁₂).comp ((entangle13ViaSwapOp γ₁₃).comp (entangle23Op γ₂₃)) =
        threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ ∧
      (entangle12Op γ₁₂).comp ((entangle23Op γ₂₃).comp (entangle13ViaSwapOp γ₁₃)) =
        threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ := by
  have c12_23 := entangle12Op_comm_entangle23Op γ₁₂ γ₂₃
  have c12_13 := entangle12Op_comm_entangle13ViaSwapOp γ₁₂ γ₁₃
  have c23_13 := entangle23Op_comm_entangle13ViaSwapOp γ₂₃ γ₁₃
  rw [threePlayerJ2Op_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [c12_23]
  · rw [← LinearMap.comp_assoc, c23_13, LinearMap.comp_assoc]
  · rw [c12_13, ← LinearMap.comp_assoc, c23_13, LinearMap.comp_assoc]
  · rw [← LinearMap.comp_assoc, c12_13, LinearMap.comp_assoc, c12_23]
  · rw [c23_13, ← LinearMap.comp_assoc, c12_13, LinearMap.comp_assoc, c12_23]

/-- Unitarity (norm preservation) of `threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃` on `QubitSpace 3`. -/
@[simp]
theorem norm_threePlayerJ2Op (γ₁₂ γ₁₃ γ₂₃ : ℝ) (ψ : QubitSpace 3) :
    ‖threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ ψ‖ = ‖ψ‖ := by
  rw [threePlayerJ2Op_def, entangle13ViaSwapOp_eq_entanglePairOp, entangle23Op_def,
    entangle12Op_def, LinearMap.comp_apply, LinearMap.comp_apply, norm_entanglePairOp,
    norm_entanglePairOp, norm_entanglePairOp]

/-! ### 2. Three-qubit GHZ gate, 4-term entangled state, final state, and classical recovery -/

/-- Three-qubit discrete GHZ entanglement gate `\hat{J}_3(\gamma_{123})` on `QubitSpace 3`
(`article.tex:243-246`), identifying `false` with `\gamma_{123} = 0` (identity) and `true` with
`\gamma_{123} = 1` (`(\mathrm{Id} \otimes \mathrm{CNOT})(\mathrm{CNOT} \otimes \mathrm{Id})
(\mathrm{H} \otimes \mathrm{Id} \otimes \mathrm{Id})`). -/
noncomputable def threePlayerJ3Op (γ₁₂₃ : Bool) : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 :=
  if γ₁₂₃ then (cnotWireOp 1 2).comp ((cnotWireOp 0 1).comp (hadamardWireOp 0))
  else LinearMap.id

theorem threePlayerJ3Op_def (γ₁₂₃ : Bool) :
    threePlayerJ3Op γ₁₂₃ =
      if γ₁₂₃ then (cnotWireOp 1 2).comp ((cnotWireOp 0 1).comp (hadamardWireOp 0))
      else LinearMap.id := by
  rfl

@[simp]
theorem threePlayerJ3Op_false : threePlayerJ3Op false = LinearMap.id := by
  rfl

@[simp]
theorem threePlayerJ3Op_true :
    threePlayerJ3Op true = (cnotWireOp 1 2).comp ((cnotWireOp 0 1).comp (hadamardWireOp 0)) := by
  rfl

/-- Applying `threePlayerJ3Op true` (`\hat{J}_3(1)`) to `\ket{000}` prepares the 3-qubit GHZ state
`(\ket{000} + \ket{111}) / \sqrt{2}` (`article.tex:258`). -/
theorem threePlayerJ3Op_true_ket000 :
    threePlayerJ3Op true (coalitionKet ∅) =
      ((Real.sqrt 2)⁻¹ : ℂ) • (coalitionKet ∅ + coalitionKet Finset.univ) := by
  rw [threePlayerJ3Op_true, LinearMap.comp_apply, LinearMap.comp_apply, coalitionKet_def,
    coalitionToBits_empty, ghz_three_ket, coalitionKet_def, coalitionToBits_univ]

/-- Unitarity (norm preservation) of `threePlayerJ3Op γ₁₂₃` on `QubitSpace 3`. -/
@[simp]
theorem norm_threePlayerJ3Op (γ₁₂₃ : Bool) (ψ : QubitSpace 3) :
    ‖threePlayerJ3Op γ₁₂₃ ψ‖ = ‖ψ‖ := by
  cases γ₁₂₃
  · simp
  · rw [threePlayerJ3Op_true, LinearMap.comp_apply, LinearMap.comp_apply,
      norm_cnotWireOp (by decide : (1 : Fin 3) ≠ 2),
      norm_cnotWireOp (by decide : (0 : Fin 3) ≠ 1), norm_hadamardWireOp]

/-- Explicit 4-term computational-basis expansion of `\hat{J}_2(\gamma_{12}, \gamma_{13},
\gamma_{23})\ket{000}` (`article.tex:676-680`), supported on `\emptyset`, `\{1, 2\}`, `\{0, 2\}`,
and `\{0, 1\}`. -/
theorem threePlayerJ2Op_ket000 (γ₁₂ γ₁₃ γ₂₃ : ℝ) :
    threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ (coalitionKet ∅) =
      (Real.cos (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.cos (γ₂₃ / 2) +
          Complex.I * Real.sin (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.sin (γ₂₃ / 2)) •
        coalitionKet ∅ +
      (Real.sin (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.cos (γ₂₃ / 2) +
          Complex.I * Real.cos (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.sin (γ₂₃ / 2)) •
        coalitionKet {1, 2} +
      (Real.sin (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.sin (γ₂₃ / 2) +
          Complex.I * Real.cos (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.cos (γ₂₃ / 2)) •
        coalitionKet {0, 2} +
      (Real.cos (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.sin (γ₂₃ / 2) +
          Complex.I * Real.sin (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.cos (γ₂₃ / 2)) •
        coalitionKet {0, 1} := by
  ext x
  rw [threePlayerJ2Op_def, entangle13ViaSwapOp_eq_entanglePairOp, entangle23Op_def,
    entangle12Op_def, LinearMap.comp_apply, LinearMap.comp_apply]
  have hx : x = ![x 0, x 1, x 2] := by ext k; fin_cases k <;> rfl
  rw [hx]
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    (apply Complex.ext <;>
      simp [entanglePairOp_apply, coalitionKet_def, ket_apply, bitFlip_eval, coalitionToBits_apply,
        funext_iff, forall_fin_three, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
      ring)

/-- Explicit 4-term computational-basis expansion of `\hat{J}_3(0)\hat{J}_2(\gamma_{12},
\gamma_{13}, \gamma_{23})\ket{000}` (`article.tex:676-680`). -/
theorem threePlayerJ3Op_false_threePlayerJ2Op_ket000 (γ₁₂ γ₁₃ γ₂₃ : ℝ) :
    threePlayerJ3Op false (threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ (coalitionKet ∅)) =
      (Real.cos (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.cos (γ₂₃ / 2) +
          Complex.I * Real.sin (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.sin (γ₂₃ / 2)) •
        coalitionKet ∅ +
      (Real.sin (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.cos (γ₂₃ / 2) +
          Complex.I * Real.cos (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.sin (γ₂₃ / 2)) •
        coalitionKet {1, 2} +
      (Real.sin (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.sin (γ₂₃ / 2) +
          Complex.I * Real.cos (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.cos (γ₂₃ / 2)) •
        coalitionKet {0, 2} +
      (Real.cos (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.sin (γ₂₃ / 2) +
          Complex.I * Real.sin (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.cos (γ₂₃ / 2)) •
        coalitionKet {0, 1} := by
  rw [threePlayerJ3Op_false, LinearMap.id_apply, threePlayerJ2Op_ket000]

/-- Parallel three-qubit strategy operator `\hat{U}_1(p_1) \otimes \hat{U}_2(p_2) \otimes
\hat{U}_3(p_3)` on `QubitSpace 3` (`article.tex:262, 684`). -/
noncomputable def threePlayerStrategyOp (p₁ p₂ p₃ : ℝ) : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 :=
  (strategyGateOp 0 p₁).comp ((strategyGateOp 1 p₂).comp (strategyGateOp 2 p₃))

theorem threePlayerStrategyOp_def (p₁ p₂ p₃ : ℝ) :
    threePlayerStrategyOp p₁ p₂ p₃ =
      (strategyGateOp 0 p₁).comp ((strategyGateOp 1 p₂).comp (strategyGateOp 2 p₃)) := by
  rfl

/-- Unitarity (norm preservation) of `threePlayerStrategyOp p₁ p₂ p₃` on `QubitSpace 3`. -/
@[simp]
theorem norm_threePlayerStrategyOp (p₁ p₂ p₃ : ℝ) (ψ : QubitSpace 3) :
    ‖threePlayerStrategyOp p₁ p₂ p₃ ψ‖ = ‖ψ‖ := by
  rw [threePlayerStrategyOp_def, LinearMap.comp_apply, LinearMap.comp_apply, norm_strategyGateOp,
    norm_strategyGateOp, norm_strategyGateOp]

/-- Final quantum state `\ket{\psi_f}` of the three-player quantum cooperative game protocol
(`\eqref{3hraci}`, `article.tex:262`). -/
noncomputable def threePlayerFinalState (γ₁₂₃ : Bool) (γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ : ℝ) :
    QubitSpace 3 :=
  threePlayerStrategyOp p₁ p₂ p₃
    (threePlayerJ3Op γ₁₂₃ (threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ (coalitionKet ∅)))

theorem threePlayerFinalState_def (γ₁₂₃ : Bool) (γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ : ℝ) :
    threePlayerFinalState γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ =
      threePlayerStrategyOp p₁ p₂ p₃
        (threePlayerJ3Op γ₁₂₃ (threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ (coalitionKet ∅))) := by
  rfl

/-- For all protocol parameters, `threePlayerFinalState` is a normalized state in `QubitSpace 3`. -/
theorem isNormalizedState_threePlayerFinalState (γ₁₂₃ : Bool) (γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ : ℝ) :
    IsNormalizedState (threePlayerFinalState γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃) := by
  have h0 : IsNormalizedState (coalitionKet (n := 3) ∅) := isNormalizedState_coalitionKet ∅
  rw [isNormalizedState_iff] at h0 ⊢
  rw [threePlayerFinalState_def, norm_threePlayerStrategyOp, norm_threePlayerJ3Op,
    norm_threePlayerJ2Op, h0]

/-- Quantum Shapley value `\tilde{\phi}_i(N, v, \gamma_{123}, \gamma_{12}, \gamma_{13},
\gamma_{23}, p_1, p_2, p_3)` of player `i : Fin 3` in a three-player quantum cooperative game
(`article.tex:265`). -/
noncomputable def threePlayerQuantumShapley (v : Finset (Fin 3) → ℝ) (γ₁₂₃ : Bool)
    (γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ : ℝ) (i : Fin 3) : ℝ :=
  quantumShapleyValue v (threePlayerFinalState γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃) i

theorem threePlayerQuantumShapley_def (v : Finset (Fin 3) → ℝ) (γ₁₂₃ : Bool)
    (γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ : ℝ) (i : Fin 3) :
    threePlayerQuantumShapley v γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ i =
      quantumShapleyValue v (threePlayerFinalState γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃) i := by
  rfl

private noncomputable def qubitProdVec (f₀ f₁ f₂ : Bool → ℂ) : QubitSpace 3 :=
  WithLp.toLp 2 fun x ↦ f₀ (x 0) * f₁ (x 1) * f₂ (x 2)

private noncomputable def stratReal (p : ℝ) : Bool → Bool → ℝ
  | false, false => Real.cos p
  | false, true => Real.sin p
  | true, false => -Real.sin p
  | true, true => Real.cos p

private lemma ket_eq_qubitProdVec (a : Fin 3 → Bool) :
    ket a = qubitProdVec (fun b ↦ if b = a 0 then 1 else 0)
      (fun b ↦ if b = a 1 then 1 else 0) (fun b ↦ if b = a 2 then 1 else 0) := by
  ext x
  simp only [ket_apply, qubitProdVec, funext_iff, forall_fin_three]
  by_cases h0 : x 0 = a 0 <;> by_cases h1 : x 1 = a 1 <;> by_cases h2 : x 2 = a 2 <;>
    simp [h0, h1, h2]

private lemma strategyGateOp_two_qubitProdVec (p : ℝ) (f₀ f₁ f₂ : Bool → ℂ) :
    strategyGateOp 2 p (qubitProdVec f₀ f₁ f₂) =
      qubitProdVec f₀ f₁
        (fun b ↦ (Real.cos p : ℂ) * f₂ b +
          (if b then -(Real.sin p : ℂ) else Real.sin p) * f₂ (!b)) := by
  ext x
  simp only [strategyGateOp_apply, qubitProdVec, bitFlip_eval, Fin.isValue]
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  simp only [h0, h1, ↓reduceIte]
  cases x 2 <;> ring

private lemma strategyGateOp_one_qubitProdVec (p : ℝ) (f₀ f₁ f₂ : Bool → ℂ) :
    strategyGateOp 1 p (qubitProdVec f₀ f₁ f₂) =
      qubitProdVec f₀
        (fun b ↦ (Real.cos p : ℂ) * f₁ b +
          (if b then -(Real.sin p : ℂ) else Real.sin p) * f₁ (!b)) f₂ := by
  ext x
  simp only [strategyGateOp_apply, qubitProdVec, bitFlip_eval, Fin.isValue]
  have h0 : (0 : Fin 3) ≠ 1 := by decide
  have h2 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h0, h2, ↓reduceIte]
  cases x 1 <;> ring

private lemma strategyGateOp_zero_qubitProdVec (p : ℝ) (f₀ f₁ f₂ : Bool → ℂ) :
    strategyGateOp 0 p (qubitProdVec f₀ f₁ f₂) =
      qubitProdVec
        (fun b ↦ (Real.cos p : ℂ) * f₀ b +
          (if b then -(Real.sin p : ℂ) else Real.sin p) * f₀ (!b)) f₁ f₂ := by
  ext x
  simp only [strategyGateOp_apply, qubitProdVec, bitFlip_eval, Fin.isValue]
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  simp only [h1, h2, ↓reduceIte]
  cases x 0 <;> ring

private lemma strat_step_delta (p : ℝ) (xb ab : Bool) :
    (Real.cos p : ℂ) * (if xb = ab then 1 else 0) +
      (if xb then -(Real.sin p : ℂ) else Real.sin p) * (if (!xb) = ab then 1 else 0) =
      (stratReal p xb ab : ℂ) := by
  cases xb <;> cases ab <;> simp [stratReal]

private lemma threePlayerStrategyOp_coalitionKet_ofLp (p₁ p₂ p₃ : ℝ)
    (S : Finset (Fin 3)) (x : Fin 3 → Bool) :
    (threePlayerStrategyOp p₁ p₂ p₃ (coalitionKet S)).ofLp x =
      ((stratReal p₁ (x 0) (coalitionToBits S 0) *
        stratReal p₂ (x 1) (coalitionToBits S 1) *
        stratReal p₃ (x 2) (coalitionToBits S 2) : ℝ) : ℂ) := by
  rw [threePlayerStrategyOp_def, coalitionKet_def, ket_eq_qubitProdVec, LinearMap.comp_apply,
    LinearMap.comp_apply, strategyGateOp_two_qubitProdVec, strategyGateOp_one_qubitProdVec,
    strategyGateOp_zero_qubitProdVec]
  simp only [qubitProdVec, strat_step_delta, Complex.ofReal_mul]

private lemma bits3_eval :
    coalitionToBits (∅ : Finset (Fin 3)) = ![false, false, false] ∧
      coalitionToBits ({0} : Finset (Fin 3)) = ![true, false, false] ∧
      coalitionToBits ({1} : Finset (Fin 3)) = ![false, true, false] ∧
      coalitionToBits ({2} : Finset (Fin 3)) = ![false, false, true] ∧
      coalitionToBits ({0, 1} : Finset (Fin 3)) = ![true, true, false] ∧
      coalitionToBits ({0, 2} : Finset (Fin 3)) = ![true, false, true] ∧
      coalitionToBits ({1, 2} : Finset (Fin 3)) = ![false, true, true] ∧
      coalitionToBits (Finset.univ : Finset (Fin 3)) = ![true, true, true] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [coalitionToBits_apply])

/-- At zero entanglement (`\gamma_{123} = false`, `\gamma_{12} = \gamma_{13} = \gamma_{23} = 0`)
and full cooperation (`p_1 = p_2 = p_3 = \pi / 2`), `threePlayerFinalState` equals
`-\ket{111} = (-1) \cdot \mathrm{coalitionKet}\ \mathrm{Finset.univ}`. -/
theorem threePlayerFinalState_classical :
    threePlayerFinalState false 0 0 0 (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) =
      (-1 : ℂ) • coalitionKet Finset.univ := by
  ext x
  rw [threePlayerFinalState_def, threePlayerJ3Op_false_threePlayerJ2Op_ket000]
  simp only [zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
    mul_one, mul_zero, add_zero, one_smul, zero_smul]
  rw [threePlayerStrategyOp_coalitionKet_ofLp]
  have hx : x = ![x 0, x 1, x 2] := by ext k; fin_cases k <;> rfl
  rw [hx]
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    simp [stratReal, coalitionKet_def, ket_apply, funext_iff, forall_fin_three]

/-- Three-player classical Shapley recovery: with zero entanglement and `p_1 = p_2 = p_3 = \pi / 2`,
`threePlayerQuantumShapley` equals the classical `shapleyValue` for every player `i : Fin 3`. -/
theorem threePlayerQuantumShapley_classical_recovery (v : Finset (Fin 3) → ℝ) (i : Fin 3) :
    threePlayerQuantumShapley v false 0 0 0 (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) i =
      shapleyValue v i := by
  rw [threePlayerQuantumShapley_def, threePlayerFinalState_classical]
  exact quantumShapleyValue_coalitionKet_univ v (by norm_num : ‖(-1 : ℂ)‖ = 1) i

/-! ### 3. Section 6 parameter regimes for Example 2 (`\label{1}`–`\label{5}`, Figures 3–7) -/

/-- Quantum Shapley value `\tilde{\phi}_i` specialized to the 3-player weighted majority game
`example2Game` (`q = 2, w = (1, 2, 1)`) from Section 2, Example 2 (`article.tex:834-882`). -/
noncomputable def ex2QShapley (γ₁₂₃ : Bool) (γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ : ℝ) (i : Fin 3) : ℝ :=
  threePlayerQuantumShapley example2Game.toGame γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ i

theorem ex2QShapley_def (γ₁₂₃ : Bool) (γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ : ℝ) (i : Fin 3) :
    ex2QShapley γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ i =
      threePlayerQuantumShapley example2Game.toGame γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ i := by
  rfl

private lemma shapleyValue_restrictGame_example2_singleton_two
    (h2 : (2 : Fin 3) ∈ ({2} : Finset (Fin 3))) :
    shapleyValue (restrictGame example2Game.toGame {2}) ⟨2, h2⟩ = 0 := by
  have h2' : (⟨2, h2⟩ : ({2} : Finset (Fin 3))) = ⟨2, Finset.mem_singleton_self 2⟩ := rfl
  rw [h2', shapleyValue_restrictGame_singleton_of_empty_eq_zero example2Game.toGame_empty]
  exact SimpleGame.toGame_of_notMem (by rw [mem_example2Game_winning_iff_mem]; decide)

private lemma shapleyValue_restrictGame_example2_pair_one_two
    (h2 : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) :
    shapleyValue (restrictGame example2Game.toGame {1, 2}) ⟨2, h2⟩ = 0 := by
  refine shapleyValue_eq_zero_of_forall_insert_eq fun U hU ↦ ?_
  simp only [restrictGame_apply, Finset.map_insert, Function.Embedding.coe_subtype]
  set T := U.map (Function.Embedding.subtype (· ∈ ({1, 2} : Finset (Fin 3))))
  have h2T : (2 : Fin 3) ∉ T := by simpa [T] using hU
  have hTsub : T ⊆ {1} := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
    rcases Finset.mem_insert.mp hy with rfl | hy2
    · exact Finset.mem_singleton_self 1
    · exact (h2T ((Finset.mem_singleton.mp hy2) ▸ hx)).elim
  rcases Finset.subset_singleton_iff.mp hTsub with hT | hT
  · have hn2 : insert (2 : Fin 3) ∅ ∉ example2Game.winning := by
      rw [mem_example2Game_winning_iff_mem]; decide
    rw [hT, SimpleGame.toGame_of_notMem hn2, SimpleGame.toGame_empty]
  · have hw1 : ({1} : Finset (Fin 3)) ∈ example2Game.winning := by
      rw [mem_example2Game_winning_iff_mem]; decide
    have hw12 : insert (2 : Fin 3) {1} ∈ example2Game.winning :=
      example2Game.mono (Finset.subset_insert 2 {1}) hw1
    rw [hT, SimpleGame.toGame_of_mem hw12, SimpleGame.toGame_of_mem hw1]

private lemma shapleyValue_restrictGame_example2_pair_zero_two_player_two
    (h2 : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) :
    shapleyValue (restrictGame example2Game.toGame {0, 2}) ⟨2, h2⟩ = 1 / 2 := by
  let S : Finset (Fin 3) := {0, 2}
  let x0 : S := ⟨0, by decide⟩
  let x2 : S := ⟨2, h2⟩
  have hsum := sum_shapleyValue (restrictGame example2Game.toGame S)
  have huniv_S : (Finset.univ : Finset S) = {x0, x2} := by
    ext ⟨y, hy⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    simpa [S, x0, x2] using hy
  have hne : x0 ≠ x2 := fun h ↦ by
    have hv := congrArg Subtype.val h; norm_num [x0, x2] at hv
  have hwS : S ∈ example2Game.winning := by
    rw [mem_example2Game_winning_iff_mem]; exact Or.inr ⟨by decide, by decide⟩
  rw [restrictGame_univ, restrictGame_empty, SimpleGame.toGame_of_mem hwS,
    SimpleGame.toGame_empty, sub_zero, huniv_S, Finset.sum_pair hne,
    shapleyValue_restrictGame_example2_pair_zero_two] at hsum
  linarith

/-- Three-player Example 2 expansion of `quantumShapleyValue` at player `2` (Player 3):
`quantumShapleyValue example2Game.toGame ψ 2 = (1/2) * p({0, 2}) + (1/6) * p(Finset.univ)`. -/
theorem quantumShapleyValue_example2_two (ψ : QubitSpace 3) :
    quantumShapleyValue example2Game.toGame ψ 2 =
      (1 / 2 : ℝ) * coalitionProb ψ {0, 2} + (1 / 6 : ℝ) * coalitionProb ψ Finset.univ := by
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, Finset.univ} := by decide
  rw [quantumShapleyValue_def, huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hn0 : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have hn1 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hm2 : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)) := by decide
  have hn01 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  have hm02 : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
  have hm12 : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
  have huniv2 : shapleyValue (restrictGame example2Game.toGame Finset.univ)
      ⟨2, Finset.mem_univ 2⟩ = 1 / 6 := by
    rw [shapleyValue_restrictGame_univ, ← SimpleGame.shapleyShubikIndex_def]
    exact example2Game_shapleyShubikIndex_two
  simp only [Finset.notMem_empty, ↓reduceDIte, hn0, hn1, hm2, hn01, hm02, hm12, Finset.mem_univ,
    shapleyValue_restrictGame_example2_singleton_two,
    shapleyValue_restrictGame_example2_pair_zero_two_player_two,
    shapleyValue_restrictGame_example2_pair_one_two, huniv2]
  ring

private lemma cos_pi_div_eight_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have h1 := Real.cos_sq_add_sin_sq (Real.pi / 8)
  have h2 := Real.cos_two_mul' (Real.pi / 8)
  have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [harg, Real.cos_pi_div_four] at h2
  linarith

private lemma sin_pi_div_eight_sq : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
  have h1 := Real.cos_sq_add_sin_sq (Real.pi / 8)
  rw [cos_pi_div_eight_sq] at h1
  linarith

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Master closed form for `ex2QShapley` at `\gamma_{123} = false`, `\gamma_{12} = \gamma_{23} = 0`,
and `p_2 = 0`, unifying Section 6 Regimes 1, 2, and 3 (`article.tex:834-860`). -/
theorem ex2QShapley_false_zero_mid_zero (γ₁₃ p₁ p₃ : ℝ) :
    ex2QShapley false 0 γ₁₃ 0 p₁ 0 p₃ 0 =
      (1 / 2 : ℝ) * (Real.cos (γ₁₃ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.sin p₃ ^ 2 +
        Real.sin (γ₁₃ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.cos p₃ ^ 2) := by
  rw [ex2QShapley_def, threePlayerQuantumShapley_def, quantumShapleyValue_example2_zero]
  set ψ := threePlayerFinalState false 0 γ₁₃ 0 p₁ 0 p₃
  obtain ⟨hb0, _, _, _, _, hb02, _, hbu⟩ := bits3_eval
  have hψ : ψ = (Real.cos (γ₁₃ / 2) : ℂ) • threePlayerStrategyOp p₁ 0 p₃ (coalitionKet ∅) +
      (Complex.I * (Real.sin (γ₁₃ / 2) : ℂ)) •
        threePlayerStrategyOp p₁ 0 p₃ (coalitionKet {0, 2}) := by
    rw [← map_smul, ← map_smul, ← map_add]
    refine congrArg (threePlayerStrategyOp p₁ 0 p₃) ?_
    rw [threePlayerJ3Op_false_threePlayerJ2Op_ket000]
    simp [zero_div, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hp02 : coalitionProb ψ {0, 2} =
      Real.cos (γ₁₃ / 2) ^ 2 * Real.sin p₁ ^ 2 * Real.sin p₃ ^ 2 +
        Real.sin (γ₁₃ / 2) ^ 2 * Real.cos p₁ ^ 2 * Real.cos p₃ ^ 2 := by
    rw [coalitionProb_eq_norm_sq_ofLp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hψ,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, threePlayerStrategyOp_coalitionKet_ofLp,
      threePlayerStrategyOp_coalitionKet_ofLp, hb02, hb0]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  have hpuniv : coalitionProb ψ Finset.univ = 0 := by
    rw [coalitionProb_eq_norm_sq_ofLp, hψ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, threePlayerStrategyOp_coalitionKet_ofLp,
      hbu, hb0, hb02]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [hp02, hpuniv]
  ring

/-- **Regime 1 closed form** (`\label{1}`, Figure 3, `article.tex:836-843`): at
`\gamma_{123} = false`, `\gamma_{12} = \gamma_{13} = \gamma_{23} = 0`, and `p_2 = 0`,
`\tilde{\phi}_1 = (1/2) \sin^2(p_1) \sin^2(p_3)`. -/
theorem ex2QShapley_regime1 (p₁ p₃ : ℝ) :
    ex2QShapley false 0 0 0 p₁ 0 p₃ 0 = (1 / 2 : ℝ) * (Real.sin p₁ ^ 2 * Real.sin p₃ ^ 2) := by
  rw [ex2QShapley_false_zero_mid_zero]
  simp [zero_div]

/-- In Regime 1, player `0` receives payoff `0` at `(p_1, p_3) = (0, 0)`. -/
theorem ex2QShapley_regime1_at_zero :
    ex2QShapley false 0 0 0 0 0 0 0 = 0 := by
  rw [ex2QShapley_regime1]
  simp

/-- In Regime 1, player `0` attains payoff `1 / 2` at
`(p_1, p_3) = (\pi/2, \pi/2)`. -/
theorem ex2QShapley_regime1_at_pi_div_two :
    ex2QShapley false 0 0 0 (Real.pi / 2) 0 (Real.pi / 2) 0 = 1 / 2 := by
  rw [ex2QShapley_regime1, Real.sin_pi_div_two]
  norm_num

/-- In Regime 1, cooperative strategy `(p_1, p_3) = (\pi/2, \pi/2)` strictly exceeds
the classical Shapley–Shubik index `1 / 6` of player `0` (`article.tex:843`). -/
theorem ex2QShapley_regime1_gt_classical :
    example2Game.shapleyShubikIndex 0 <
      ex2QShapley false 0 0 0 (Real.pi / 2) 0 (Real.pi / 2) 0 := by
  rw [example2Game_shapleyShubikIndex_zero, ex2QShapley_regime1_at_pi_div_two]
  norm_num

/-- Global upper bound `ex2QShapley false 0 0 0 p₁ 0 p₃ 0 ≤ 1 / 2` in Regime 1. -/
theorem ex2QShapley_regime1_le (p₁ p₃ : ℝ) :
    ex2QShapley false 0 0 0 p₁ 0 p₃ 0 ≤ 1 / 2 := by
  rw [ex2QShapley_regime1]
  have hs1 : Real.sin p₁ ^ 2 ≤ 1 := Real.sin_sq_le_one p₁
  have hs3 : Real.sin p₃ ^ 2 ≤ 1 := Real.sin_sq_le_one p₃
  have h01 : 0 ≤ Real.sin p₁ ^ 2 := sq_nonneg _
  nlinarith

/-- Player symmetry in Regime 1 (`\label{1}`, `article.tex:843`): player `2` (Player 3) at
`(p_1, p_3)` receives the exact same payoff as player `0` (Player 1) at `(p_3, p_1)`. -/
theorem ex2QShapley_regime1_player_symm (p₁ p₃ : ℝ) :
    ex2QShapley false 0 0 0 p₁ 0 p₃ 2 = ex2QShapley false 0 0 0 p₃ 0 p₁ 0 := by
  rw [ex2QShapley_def, threePlayerQuantumShapley_def, quantumShapleyValue_example2_two,
    ← quantumShapleyValue_example2_zero, ← threePlayerQuantumShapley_def, ← ex2QShapley_def,
    ex2QShapley_regime1, ex2QShapley_regime1]
  ring

/-- **Regime 2 closed form** (`\label{2}`, Figure 4, `article.tex:843, 846-851`): at
`\gamma_{123} = false`, `\gamma_{12} = 0`, `\gamma_{13} = \pi / 4`, `\gamma_{23} = 0`, and
`p_2 = 0`. -/
theorem ex2QShapley_regime2 (p₁ p₃ : ℝ) :
    ex2QShapley false 0 (Real.pi / 4) 0 p₁ 0 p₃ 0 =
      (1 / 2 : ℝ) * (Real.cos (Real.pi / 8) ^ 2 * Real.sin p₁ ^ 2 * Real.sin p₃ ^ 2 +
        Real.sin (Real.pi / 8) ^ 2 * Real.cos p₁ ^ 2 * Real.cos p₃ ^ 2) := by
  have harg : (Real.pi / 4) / 2 = Real.pi / 8 := by ring
  rw [ex2QShapley_false_zero_mid_zero, harg]

/-- In Regime 2 (`\label{2}`, `article.tex:843`), at `(p_1, p_3) = (0, 0)` player `0` achieves
strictly positive payoff `(2 - \sqrt{2}) / 8 > 0` without changing state. -/
theorem ex2QShapley_regime2_at_zero :
    ex2QShapley false 0 (Real.pi / 4) 0 0 0 0 0 = (2 - Real.sqrt 2) / 8 ∧
      0 < ex2QShapley false 0 (Real.pi / 4) 0 0 0 0 0 := by
  have hval : ex2QShapley false 0 (Real.pi / 4) 0 0 0 0 0 = (2 - Real.sqrt 2) / 8 := by
    rw [ex2QShapley_regime2, Real.sin_zero, Real.cos_zero, sin_pi_div_eight_sq]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  linarith [sqrt_two_lt_two]

/-- In Regime 2 (`\label{2}`, `article.tex:843`), at `(p_1, p_3) = (\pi/2, \pi/2)` player `0`
attains `(2 + \sqrt{2}) / 8`, which is strictly smaller than the Regime 1 maximum `1 / 2`. -/
theorem ex2QShapley_regime2_at_pi_div_two :
    ex2QShapley false 0 (Real.pi / 4) 0 (Real.pi / 2) 0 (Real.pi / 2) 0 =
        (2 + Real.sqrt 2) / 8 ∧
      ex2QShapley false 0 (Real.pi / 4) 0 (Real.pi / 2) 0 (Real.pi / 2) 0 < 1 / 2 := by
  have hval : ex2QShapley false 0 (Real.pi / 4) 0 (Real.pi / 2) 0 (Real.pi / 2) 0 =
      (2 + Real.sqrt 2) / 8 := by
    rw [ex2QShapley_regime2, Real.sin_pi_div_two, Real.cos_pi_div_two, cos_pi_div_eight_sq]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  linarith [sqrt_two_lt_two]

/-- Global maximum bound `ex2QShapley false 0 (π/4) 0 p₁ 0 p₃ 0 ≤ (2 + √2) / 8` in Regime 2. -/
theorem ex2QShapley_regime2_le (p₁ p₃ : ℝ) :
    ex2QShapley false 0 (Real.pi / 4) 0 p₁ 0 p₃ 0 ≤ (2 + Real.sqrt 2) / 8 := by
  rw [ex2QShapley_regime2]
  have hb1 : Real.sin p₁ ^ 2 * Real.sin p₃ ^ 2 ≤ Real.sin p₁ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one p₃)
  have hb2 : Real.cos p₁ ^ 2 * Real.cos p₃ ^ 2 ≤ Real.cos p₁ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one p₃)
  have hcs8 : Real.sin (Real.pi / 8) ^ 2 ≤ Real.cos (Real.pi / 8) ^ 2 := by
    rw [cos_pi_div_eight_sq, sin_pi_div_eight_sq]
    linarith [Real.sqrt_nonneg 2]
  have hc8_pos : 0 ≤ Real.cos (Real.pi / 8) ^ 2 := sq_nonneg _
  have hs8_pos : 0 ≤ Real.sin (Real.pi / 8) ^ 2 := sq_nonneg _
  have hcp1 : 0 ≤ Real.cos p₁ ^ 2 := sq_nonneg _
  have hsum1 : Real.sin p₁ ^ 2 + Real.cos p₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₁
  have hc8 := cos_pi_div_eight_sq
  nlinarith

/-- **Regime 3 closed form** (`\label{3}`, Figure 5, `article.tex:843, 854-859`): at maximal
pairwise bond `\gamma_{13} = \pi / 2` (`\gamma_{123} = false`, `\gamma_{12} = \gamma_{23} = 0`,
`p_2 = 0`). -/
theorem ex2QShapley_regime3 (p₁ p₃ : ℝ) :
    ex2QShapley false 0 (Real.pi / 2) 0 p₁ 0 p₃ 0 =
      (1 / 4 : ℝ) * (Real.sin p₁ ^ 2 * Real.sin p₃ ^ 2 + Real.cos p₁ ^ 2 * Real.cos p₃ ^ 2) := by
  have harg : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have hcs4 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsn4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [ex2QShapley_false_zero_mid_zero, harg, hcs4, hsn4]
  ring

/-- In Regime 3 (`\label{3}`, `article.tex:843`), player `0` attains `1 / 4` both at `(0, 0)`
(neither operates on the state) and at `(\pi/2, \pi/2)` (both completely flip the state). -/
theorem ex2QShapley_regime3_at_corners :
    ex2QShapley false 0 (Real.pi / 2) 0 0 0 0 0 = 1 / 4 ∧
      ex2QShapley false 0 (Real.pi / 2) 0 (Real.pi / 2) 0 (Real.pi / 2) 0 = 1 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [ex2QShapley_regime3, Real.sin_zero, Real.cos_zero]; norm_num
  · rw [ex2QShapley_regime3, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num

/-- Global upper bound `ex2QShapley false 0 (π/2) 0 p₁ 0 p₃ 0 ≤ 1 / 4` in Regime 3. -/
theorem ex2QShapley_regime3_le (p₁ p₃ : ℝ) :
    ex2QShapley false 0 (Real.pi / 2) 0 p₁ 0 p₃ 0 ≤ 1 / 4 := by
  rw [ex2QShapley_regime3]
  have h1 : Real.sin p₁ ^ 2 + Real.cos p₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₁
  have h3 : Real.sin p₃ ^ 2 + Real.cos p₃ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₃
  have hcross : 0 ≤ Real.sin p₁ ^ 2 * Real.cos p₃ ^ 2 + Real.cos p₁ ^ 2 * Real.sin p₃ ^ 2 := by
    positivity
  nlinarith

/-- Strict interior suboptimality in Regime 3 (`\label{3}`, `article.tex:843`): whenever
`p₁ ∈ (0, π/2)`, `ex2QShapley false 0 (π/2) 0 p₁ 0 p₃ 0 < 1 / 4` for every `p₃ : ℝ`. -/
theorem ex2QShapley_regime3_lt_of_mem_Ioo {p₁ : ℝ} (hp₁ : p₁ ∈ Set.Ioo 0 (Real.pi / 2))
    (p₃ : ℝ) :
    ex2QShapley false 0 (Real.pi / 2) 0 p₁ 0 p₃ 0 < 1 / 4 := by
  rw [ex2QShapley_regime3]
  have hsin_pos : 0 < Real.sin p₁ :=
    Real.sin_pos_of_pos_of_lt_pi hp₁.1 (by linarith [hp₁.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos p₁ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hp₁.1, Real.pi_pos], hp₁.2⟩
  have h1 : Real.sin p₁ ^ 2 + Real.cos p₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₁
  have h3 : Real.sin p₃ ^ 2 + Real.cos p₃ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₃
  have hcross : 0 < Real.sin p₁ ^ 2 * Real.cos p₃ ^ 2 + Real.cos p₁ ^ 2 * Real.sin p₃ ^ 2 := by
    by_cases hs3 : Real.sin p₃ = 0
    · have hc3 : Real.cos p₃ ^ 2 = 1 := by rw [hs3] at h3; linarith
      rw [hs3, hc3]; positivity
    · have hs3_pos : 0 < Real.sin p₃ ^ 2 := sq_pos_of_ne_zero hs3
      have hterm1 : 0 ≤ Real.sin p₁ ^ 2 * Real.cos p₃ ^ 2 := by positivity
      have hterm2 : 0 < Real.cos p₁ ^ 2 * Real.sin p₃ ^ 2 :=
        mul_pos (sq_pos_of_pos hcos_pos) hs3_pos
      linarith
  nlinarith

private lemma threePlayerJ3Op_true_coalitionKets :
    threePlayerJ3Op true (coalitionKet ∅) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (coalitionKet ∅ + coalitionKet Finset.univ) ∧
      threePlayerJ3Op true (coalitionKet {1, 2}) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (coalitionKet {1} + coalitionKet {0, 2}) ∧
      threePlayerJ3Op true (coalitionKet {0, 2}) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (coalitionKet {2} - coalitionKet {0, 1}) ∧
      threePlayerJ3Op true (coalitionKet {0, 1}) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (coalitionKet {1, 2} - coalitionKet {0}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Complex.ofReal_inv]; exact threePlayerJ3Op_true_ket000
  all_goals
    ext x
    have hx : x = ![x 0, x 1, x 2] := by ext k; fin_cases k <;> rfl
    rw [hx, threePlayerJ3Op_true, LinearMap.comp_apply, LinearMap.comp_apply, Complex.ofReal_inv]
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
      simp [cnotWireOp_apply, hadamardWireOp_apply, coalitionKet_def, ket_apply, bitFlip_eval,
        coalitionToBits_apply, funext_iff, forall_fin_three]

/-- **Regime 4 closed form** (`\label{4}`, Figure 6, `article.tex:843-844, 862-867`): with full
3-qubit GHZ entanglement `\gamma_{123} = true`, `\gamma_{12} = 0`, `\gamma_{13} = \pi / 4`,
`\gamma_{23} = 0`, and `p_2 = 0`. -/
theorem ex2QShapley_regime4 (p₁ p₃ : ℝ) :
    ex2QShapley true 0 (Real.pi / 4) 0 p₁ 0 p₃ 0 =
      (1 / 4 : ℝ) * Real.sin p₁ ^ 2 *
          (Real.cos (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2 +
            Real.sin (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2) +
        (1 / 12 : ℝ) * Real.cos p₁ ^ 2 *
          (Real.cos (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2 +
            Real.sin (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2) := by
  rw [ex2QShapley_def, threePlayerQuantumShapley_def, quantumShapleyValue_example2_zero]
  set ψ := threePlayerFinalState true 0 (Real.pi / 4) 0 p₁ 0 p₃
  have harg : (Real.pi / 4) / 2 = Real.pi / 8 := by ring
  obtain ⟨hk0, _, hk02, _⟩ := threePlayerJ3Op_true_coalitionKets
  obtain ⟨hb0, _, _, hb2, hb01, hb02, _, hbu⟩ := bits3_eval
  have hψ : ψ = threePlayerStrategyOp p₁ 0 p₃
      ((Real.cos (Real.pi / 8) : ℂ) •
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (coalitionKet ∅ + coalitionKet Finset.univ)) +
        (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) •
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (coalitionKet {2} - coalitionKet {0, 1}))) := by
    refine congrArg (threePlayerStrategyOp p₁ 0 p₃) ?_
    rw [threePlayerJ2Op_ket000, harg]
    simp only [zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
      one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, zero_smul, map_add, map_smul,
      hk0, hk02]
  have hsq2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
  have hp02 : coalitionProb ψ {0, 2} =
      (1 / 2 : ℝ) * Real.sin p₁ ^ 2 *
        (Real.cos (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2 +
          Real.sin (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2) := by
    rw [coalitionProb_eq_norm_sq_ofLp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hψ]
    simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, hb02, hb0, hbu, hb2, hb01]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Real.cos_zero, Real.sin_zero, smul_eq_mul, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination
      Real.sin p₁ ^ 2 *
        (Real.cos (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2 +
          Real.sin (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2) * hsq2
  have hpuniv : coalitionProb ψ Finset.univ =
      (1 / 2 : ℝ) * Real.cos p₁ ^ 2 *
        (Real.cos (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2 +
          Real.sin (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2) := by
    rw [coalitionProb_eq_norm_sq_ofLp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hψ]
    simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, hbu, hb0, hb2, hb01]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Real.cos_zero, Real.sin_zero, smul_eq_mul, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination
      Real.cos p₁ ^ 2 *
        (Real.cos (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2 +
          Real.sin (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2) * hsq2
  rw [hp02, hpuniv]
  ring

/-- In Regime 4 (`\label{4}`, `article.tex:843-844`), at `(p_1, p_3) = (0, 0)` player `0` receives
positive payoff `(2 + \sqrt{2}) / 48 > 0` via the GHZ grand-coalition component. -/
theorem ex2QShapley_regime4_at_zero :
    ex2QShapley true 0 (Real.pi / 4) 0 0 0 0 0 = (2 + Real.sqrt 2) / 48 ∧
      0 < ex2QShapley true 0 (Real.pi / 4) 0 0 0 0 0 := by
  have hval : ex2QShapley true 0 (Real.pi / 4) 0 0 0 0 0 = (2 + Real.sqrt 2) / 48 := by
    rw [ex2QShapley_regime4, Real.sin_zero, Real.cos_zero, cos_pi_div_eight_sq]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  positivity

/-- In Regime 4, at `(p_1, p_3) = (\pi/2, \pi/2)` player `0` attains
`(2 + \sqrt{2}) / 16`. -/
theorem ex2QShapley_regime4_at_pi_div_two :
    ex2QShapley true 0 (Real.pi / 4) 0 (Real.pi / 2) 0 (Real.pi / 2) 0 =
      (2 + Real.sqrt 2) / 16 := by
  rw [ex2QShapley_regime4, Real.sin_pi_div_two, Real.cos_pi_div_two, cos_pi_div_eight_sq]
  ring

/-- Global upper bound `ex2QShapley true 0 (π/4) 0 p₁ 0 p₃ 0 ≤ (2 + √2) / 16` in Regime 4. -/
theorem ex2QShapley_regime4_le (p₁ p₃ : ℝ) :
    ex2QShapley true 0 (Real.pi / 4) 0 p₁ 0 p₃ 0 ≤ (2 + Real.sqrt 2) / 16 := by
  rw [ex2QShapley_regime4]
  have hcs8 : Real.sin (Real.pi / 8) ^ 2 ≤ Real.cos (Real.pi / 8) ^ 2 := by
    rw [cos_pi_div_eight_sq, sin_pi_div_eight_sq]; linarith [Real.sqrt_nonneg 2]
  have h3 : Real.sin p₃ ^ 2 + Real.cos p₃ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₃
  have hb1 : Real.cos (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2 +
      Real.sin (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2 ≤ (2 + Real.sqrt 2) / 4 := by
    have hc3 : 0 ≤ Real.cos p₃ ^ 2 := sq_nonneg _
    have hc8 := cos_pi_div_eight_sq
    nlinarith
  have hb2 : Real.cos (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2 +
      Real.sin (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2 ≤ (2 + Real.sqrt 2) / 4 := by
    have hs3 : 0 ≤ Real.sin p₃ ^ 2 := sq_nonneg _
    have hc8 := cos_pi_div_eight_sq
    nlinarith
  have hterm1 : (1 / 4 : ℝ) * Real.sin p₁ ^ 2 *
      (Real.cos (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2 +
        Real.sin (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2) ≤
      (1 / 4 : ℝ) * Real.sin p₁ ^ 2 * ((2 + Real.sqrt 2) / 4) :=
    mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hterm2 : (1 / 12 : ℝ) * Real.cos p₁ ^ 2 *
      (Real.cos (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2 +
        Real.sin (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2) ≤
      (1 / 4 : ℝ) * Real.cos p₁ ^ 2 * ((2 + Real.sqrt 2) / 4) := by
    have ht2 := mul_le_mul_of_nonneg_left hb2 (by positivity : (0 : ℝ) ≤ (1 / 12) * Real.cos p₁ ^ 2)
    have hpos : 0 ≤ Real.cos p₁ ^ 2 * ((2 + Real.sqrt 2) / 4) := by positivity
    linarith
  calc (1 / 4 : ℝ) * Real.sin p₁ ^ 2 *
        (Real.cos (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2 +
          Real.sin (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2) +
      (1 / 12 : ℝ) * Real.cos p₁ ^ 2 *
        (Real.cos (Real.pi / 8) ^ 2 * Real.cos p₃ ^ 2 +
          Real.sin (Real.pi / 8) ^ 2 * Real.sin p₃ ^ 2)
    _ ≤ (1 / 4 : ℝ) * Real.sin p₁ ^ 2 * ((2 + Real.sqrt 2) / 4) +
        (1 / 4 : ℝ) * Real.cos p₁ ^ 2 * ((2 + Real.sqrt 2) / 4) := by linarith
    _ = (Real.sin p₁ ^ 2 + Real.cos p₁ ^ 2) * ((2 + Real.sqrt 2) / 16) := by ring
    _ = (2 + Real.sqrt 2) / 16 := by rw [Real.sin_sq_add_cos_sq, one_mul]

private lemma three_pi_div_eight_trig :
    Real.cos (3 * Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 ∧
      Real.sin (3 * Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 ∧
      Real.cos (3 * Real.pi / 8) * Real.sin (3 * Real.pi / 8) = Real.sqrt 2 / 4 ∧
      Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) ∧
      Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  have hc34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have hsub : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have hsub : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [hsub, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hsum := Real.cos_sq_add_sin_sq (3 * Real.pi / 8)
  have hdiff := Real.cos_two_mul' (3 * Real.pi / 8)
  have hprod := Real.sin_two_mul (3 * Real.pi / 8)
  have h2arg : 2 * (3 * Real.pi / 8) = 3 * Real.pi / 4 := by ring
  rw [h2arg, hc34] at hdiff
  rw [h2arg, hs34] at hprod
  refine ⟨by linarith, by linarith, by linarith, hc34, hs34⟩

/-- **Regime 5 closed form** (`\label{5}`, Figure 7, `article.tex:844-845, 871-876`): at
`\gamma_{123} = true`, `\gamma_{12} = \pi / 3`, `\gamma_{13} = 3\pi / 4`,
`\gamma_{23} = \pi / 3`, and `p_2 = 3\pi / 4`. -/
theorem ex2QShapley_regime5 (p₁ p₃ : ℝ) :
    ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) p₁ (3 * Real.pi / 4) p₃ 0 =
      (1 / 64 : ℝ) * (4 - Real.sqrt 6 + (3 - Real.sqrt 6) * Real.sin (2 * p₁ + 2 * p₃) -
          Real.sqrt 2 * Real.cos (2 * p₁ + 2 * p₃)) +
        (1 / 192 : ℝ) * (4 + Real.sqrt 6 - (3 + Real.sqrt 6) * Real.sin (2 * p₁ - 2 * p₃) -
          Real.sqrt 2 * Real.cos (2 * p₁ - 2 * p₃)) := by
  rw [ex2QShapley_def, threePlayerQuantumShapley_def, quantumShapleyValue_example2_zero]
  set ψ := threePlayerFinalState true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3)
    p₁ (3 * Real.pi / 4) p₃
  obtain ⟨hc38, hs38, hcs38, hc34, hs34⟩ := three_pi_div_eight_trig
  obtain ⟨hk0, hk12, hk02, hk01⟩ := threePlayerJ3Op_true_coalitionKets
  obtain ⟨hb0, hb_0, hb1, hb2, hb01, hb02, hb12, hbu⟩ := bits3_eval
  have ha1 : (Real.pi / 3) / 2 = Real.pi / 6 := by ring
  have ha2 : (3 * Real.pi / 4) / 2 = 3 * Real.pi / 8 := by ring
  have hsq2_inv : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
    inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hsq6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set c := Real.cos (3 * Real.pi / 8)
  set s := Real.sin (3 * Real.pi / 8)
  set c₁ := Real.cos p₁
  set s₁ := Real.sin p₁
  set c₃ := Real.cos p₃
  set s₃ := Real.sin p₃
  have hψ : ψ = threePlayerStrategyOp p₁ (3 * Real.pi / 4) p₃
      ((((Real.sqrt 3 / 2 * c * (Real.sqrt 3 / 2) : ℝ) : ℂ) +
          Complex.I * (((1 / 2) * s * (1 / 2) : ℝ) : ℂ)) •
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (coalitionKet ∅ + coalitionKet Finset.univ)) +
      ((((1 / 2) * s * (Real.sqrt 3 / 2) : ℝ) : ℂ) +
          Complex.I * (((Real.sqrt 3 / 2) * c * (1 / 2) : ℝ) : ℂ)) •
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (coalitionKet {1} + coalitionKet {0, 2})) +
      ((((1 / 2) * c * (1 / 2) : ℝ) : ℂ) +
          Complex.I * (((Real.sqrt 3 / 2) * s * (Real.sqrt 3 / 2) : ℝ) : ℂ)) •
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (coalitionKet {2} - coalitionKet {0, 1})) +
      ((((Real.sqrt 3 / 2) * s * (1 / 2) : ℝ) : ℂ) +
          Complex.I * (((1 / 2) * c * (Real.sqrt 3 / 2) : ℝ) : ℂ)) •
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (coalitionKet {1, 2} - coalitionKet {0}))) := by
    refine congrArg (threePlayerStrategyOp p₁ (3 * Real.pi / 4) p₃) ?_
    rw [threePlayerJ2Op_ket000, ha1, ha2, Real.cos_pi_div_six, Real.sin_pi_div_six,
      map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hk0, hk12, hk02, hk01]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one,
      mul_assoc]
    rfl
  set r₀₂ := (3 * c * c₁ * c₃ + c * c₁ * s₃ + c * c₃ * s₁ - 3 * c * s₁ * s₃ -
    Real.sqrt 3 * c₁ * c₃ * s - Real.sqrt 3 * c₁ * s * s₃ -
    Real.sqrt 3 * c₃ * s * s₁ + Real.sqrt 3 * s * s₁ * s₃) / 8
  set m₀₂ := -(Real.sqrt 3 * c * c₁ * c₃ + Real.sqrt 3 * c * c₁ * s₃ +
    Real.sqrt 3 * c * c₃ * s₁ - Real.sqrt 3 * c * s₁ * s₃ -
    c₁ * c₃ * s - 3 * c₁ * s * s₃ - 3 * c₃ * s * s₁ + s * s₁ * s₃) / 8
  set r₁₁₁ := -(3 * c * c₁ * c₃ + c * c₁ * s₃ - c * c₃ * s₁ + 3 * c * s₁ * s₃ +
    Real.sqrt 3 * c₁ * c₃ * s + Real.sqrt 3 * c₁ * s * s₃ -
    Real.sqrt 3 * c₃ * s * s₁ + Real.sqrt 3 * s * s₁ * s₃) / 8
  set m₁₁₁ := -(Real.sqrt 3 * c * c₁ * c₃ + Real.sqrt 3 * c * c₁ * s₃ -
    Real.sqrt 3 * c * c₃ * s₁ + Real.sqrt 3 * c * s₁ * s₃ +
    c₁ * c₃ * s + 3 * c₁ * s * s₃ - 3 * c₃ * s * s₁ + s * s₁ * s₃) / 8
  have hre02 : (ψ.ofLp (coalitionToBits {0, 2})).re = r₀₂ := by
    rw [hψ]
    simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, hb02, hb0, hbu, hb1, hb2, hb01, hb12, hb_0]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [hc34, hs34, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination
      ((c * c₁ * c₃ - c * s₁ * s₃) * (Real.sqrt 2)⁻¹ * Real.sqrt 2 / 8) * hsq3_sq + r₀₂ * hsq2_inv
  have him02 : (ψ.ofLp (coalitionToBits {0, 2})).im = m₀₂ := by
    rw [hψ]
    simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, hb02, hb0, hbu, hb1, hb2, hb01, hb12, hb_0]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [hc34, hs34, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination
      ((s * c₁ * s₃ + s * c₃ * s₁) * (Real.sqrt 2)⁻¹ * Real.sqrt 2 / 8) * hsq3_sq + m₀₂ * hsq2_inv
  have hre111 : (ψ.ofLp (coalitionToBits Finset.univ)).re = r₁₁₁ := by
    rw [hψ]
    simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, hbu, hb0, hb1, hb02, hb2, hb01, hb12, hb_0]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [hc34, hs34, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination
      ((-c * c₁ * c₃ - c * s₁ * s₃) * (Real.sqrt 2)⁻¹ * Real.sqrt 2 / 8) * hsq3_sq +
        r₁₁₁ * hsq2_inv
  have him111 : (ψ.ofLp (coalitionToBits Finset.univ)).im = m₁₁₁ := by
    rw [hψ]
    simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, hbu, hb0, hb1, hb02, hb2, hb01, hb12, hb_0]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [hc34, hs34, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination
      ((-s * c₁ * s₃ + s * c₃ * s₁) * (Real.sqrt 2)⁻¹ * Real.sqrt 2 / 8) * hsq3_sq +
        m₁₁₁ * hsq2_inv
  have htrig_sp : Real.sin (2 * p₁ + 2 * p₃) = 2 * (s₁ * c₃ + c₁ * s₃) * (c₁ * c₃ - s₁ * s₃) := by
    have h2 : 2 * p₁ + 2 * p₃ = 2 * (p₁ + p₃) := by ring
    rw [h2, Real.sin_two_mul, Real.sin_add, Real.cos_add]
  have htrig_cp : Real.cos (2 * p₁ + 2 * p₃) =
      (c₁ * c₃ - s₁ * s₃) ^ 2 - (s₁ * c₃ + c₁ * s₃) ^ 2 := by
    have h2 : 2 * p₁ + 2 * p₃ = 2 * (p₁ + p₃) := by ring
    rw [h2, Real.cos_two_mul', Real.cos_add, Real.sin_add]
  have htrig_sm : Real.sin (2 * p₁ - 2 * p₃) = 2 * (s₁ * c₃ - c₁ * s₃) * (c₁ * c₃ + s₁ * s₃) := by
    have h2 : 2 * p₁ - 2 * p₃ = 2 * (p₁ - p₃) := by ring
    rw [h2, Real.sin_two_mul, Real.sin_sub, Real.cos_sub]
  have htrig_cm : Real.cos (2 * p₁ - 2 * p₃) =
      (c₁ * c₃ + s₁ * s₃) ^ 2 - (s₁ * c₃ - c₁ * s₃) ^ 2 := by
    have h2 : 2 * p₁ - 2 * p₃ = 2 * (p₁ - p₃) := by ring
    rw [h2, Real.cos_two_mul', Real.cos_sub, Real.sin_sub]
  have hp1_id : c₁ ^ 2 + s₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq p₁
  have hp3_id : c₃ ^ 2 + s₃ ^ 2 = 1 := Real.cos_sq_add_sin_sq p₃
  rw [coalitionProb_eq_norm_sq_ofLp, coalitionProb_eq_norm_sq_ofLp,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, hre02, him02, hre111, him111,
    htrig_sp, htrig_cp, htrig_sm, htrig_cm, ← hsq6]
  have hp02_eq : r₀₂ * r₀₂ + m₀₂ * m₀₂ =
      (1 / 32 : ℝ) *
        ((4 - Real.sqrt 2 * Real.sqrt 3) * (c₁ ^ 2 + s₁ ^ 2) * (c₃ ^ 2 + s₃ ^ 2) +
          (3 - Real.sqrt 2 * Real.sqrt 3) * (2 * (s₁ * c₃ + c₁ * s₃) * (c₁ * c₃ - s₁ * s₃)) -
          Real.sqrt 2 * ((c₁ * c₃ - s₁ * s₃) ^ 2 - (s₁ * c₃ + c₁ * s₃) ^ 2)) := by
    linear_combination
      ((c ^ 2 + s ^ 2) * (-c₁ * c₃ - c₁ * s₃ - c₃ * s₁ + s₁ * s₃) ^ 2 / 64) * hsq3_sq +
      ((3 * c₁ ^ 2 * c₃ ^ 2 + 3 * c₁ ^ 2 * c₃ * s₃ + c₁ ^ 2 * s₃ ^ 2 +
          3 * c₁ * c₃ ^ 2 * s₁ - 4 * c₁ * c₃ * s₁ * s₃ - 3 * c₁ * s₁ * s₃ ^ 2 +
          c₃ ^ 2 * s₁ ^ 2 - 3 * c₃ * s₁ ^ 2 * s₃ + 3 * s₁ ^ 2 * s₃ ^ 2) / 16) * hc38 +
      ((c₁ ^ 2 * c₃ ^ 2 + 3 * c₁ ^ 2 * c₃ * s₃ + 3 * c₁ ^ 2 * s₃ ^ 2 +
          3 * c₁ * c₃ ^ 2 * s₁ + 4 * c₁ * c₃ * s₁ * s₃ - 3 * c₁ * s₁ * s₃ ^ 2 +
          3 * c₃ ^ 2 * s₁ ^ 2 - 3 * c₃ * s₁ ^ 2 * s₃ + s₁ ^ 2 * s₃ ^ 2) / 16) * hs38 +
      (-Real.sqrt 3 * (-c₁ * c₃ - c₁ * s₃ - c₃ * s₁ + s₁ * s₃) ^ 2 / 8) * hcs38
  have hp111_eq : r₁₁₁ * r₁₁₁ + m₁₁₁ * m₁₁₁ =
      (1 / 32 : ℝ) *
        ((4 + Real.sqrt 2 * Real.sqrt 3) * (c₁ ^ 2 + s₁ ^ 2) * (c₃ ^ 2 + s₃ ^ 2) -
          (3 + Real.sqrt 2 * Real.sqrt 3) * (2 * (s₁ * c₃ - c₁ * s₃) * (c₁ * c₃ + s₁ * s₃)) -
          Real.sqrt 2 * ((c₁ * c₃ + s₁ * s₃) ^ 2 - (s₁ * c₃ - c₁ * s₃) ^ 2)) := by
    linear_combination
      ((c ^ 2 + s ^ 2) * (c₁ * c₃ + c₁ * s₃ - c₃ * s₁ + s₁ * s₃) ^ 2 / 64) * hsq3_sq +
      ((3 * c₁ ^ 2 * c₃ ^ 2 + 3 * c₁ ^ 2 * c₃ * s₃ + c₁ ^ 2 * s₃ ^ 2 -
          3 * c₁ * c₃ ^ 2 * s₁ + 4 * c₁ * c₃ * s₁ * s₃ + 3 * c₁ * s₁ * s₃ ^ 2 +
          c₃ ^ 2 * s₁ ^ 2 - 3 * c₃ * s₁ ^ 2 * s₃ + 3 * s₁ ^ 2 * s₃ ^ 2) / 16) * hc38 +
      ((c₁ ^ 2 * c₃ ^ 2 + 3 * c₁ ^ 2 * c₃ * s₃ + 3 * c₁ ^ 2 * s₃ ^ 2 -
          3 * c₁ * c₃ ^ 2 * s₁ - 4 * c₁ * c₃ * s₁ * s₃ + 3 * c₁ * s₁ * s₃ ^ 2 +
          3 * c₃ ^ 2 * s₁ ^ 2 - 3 * c₃ * s₁ ^ 2 * s₃ + s₁ ^ 2 * s₃ ^ 2) / 16) * hs38 +
      (Real.sqrt 3 * (c₁ * c₃ + c₁ * s₃ - c₃ * s₁ + s₁ * s₃) ^ 2 / 8) * hcs38
  rw [hp02_eq, hp111_eq, hp1_id, hp3_id]
  ring

/-- Exact values of `ex2QShapley` at all four boundary corners `(0, 0)`, `(0, \pi/2)`,
`(\pi/2, 0)`, and `(\pi/2, \pi/2)` in Regime 5 (`\label{5}`, `article.tex:844-845`). -/
theorem ex2QShapley_regime5_corners :
    ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) 0 (3 * Real.pi / 4) 0 0 =
        1 / 12 - Real.sqrt 6 / 96 - Real.sqrt 2 / 48 ∧
      ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) 0 (3 * Real.pi / 4)
          (Real.pi / 2) 0 =
        1 / 12 - Real.sqrt 6 / 96 + Real.sqrt 2 / 48 ∧
      ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 2)
          (3 * Real.pi / 4) 0 0 =
        1 / 12 - Real.sqrt 6 / 96 + Real.sqrt 2 / 48 ∧
      ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 2)
          (3 * Real.pi / 4) (Real.pi / 2) 0 =
        1 / 12 - Real.sqrt 6 / 96 - Real.sqrt 2 / 48 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex2QShapley_regime5]; simp; ring
  · rw [ex2QShapley_regime5]
    have h1 : 2 * (0 : ℝ) + 2 * (Real.pi / 2) = Real.pi := by ring
    have h2 : 2 * (0 : ℝ) - 2 * (Real.pi / 2) = -Real.pi := by ring
    rw [h1, h2, Real.sin_pi, Real.cos_pi, Real.sin_neg, Real.cos_neg, Real.sin_pi, Real.cos_pi]
    ring
  · rw [ex2QShapley_regime5]
    have h1 : 2 * (Real.pi / 2) + 2 * (0 : ℝ) = Real.pi := by ring
    have h2 : 2 * (Real.pi / 2) - 2 * (0 : ℝ) = Real.pi := by ring
    rw [h1, h2, Real.sin_pi, Real.cos_pi]; ring
  · rw [ex2QShapley_regime5]
    have h1 : 2 * (Real.pi / 2) + 2 * (Real.pi / 2) = 2 * Real.pi := by ring
    have h2 : 2 * (Real.pi / 2) - 2 * (Real.pi / 2) = 0 := by ring
    rw [h1, h2, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]; ring

/-- Exact value of `ex2QShapley` at the interior strategy pair `(p_1, p_3) = (\pi/6, \pi/3)` in
Regime 5 (`\label{5}`, `article.tex:844-845`). -/
theorem ex2QShapley_regime5_at_interior_point :
    ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 6)
        (3 * Real.pi / 4) (Real.pi / 3) 0 =
      1 / 12 - Real.sqrt 6 / 96 + Real.sqrt 2 / 48 + Real.sqrt 3 / 128 := by
  rw [ex2QShapley_regime5]
  have h1 : 2 * (Real.pi / 6) + 2 * (Real.pi / 3) = Real.pi := by ring
  have h2 : 2 * (Real.pi / 6) - 2 * (Real.pi / 3) = -(Real.pi / 3) := by ring
  have hsq63 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h6, mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
  rw [h1, h2, Real.sin_pi, Real.cos_pi, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_three,
    Real.cos_pi_div_three]
  linear_combination (1 / 384 : ℝ) * hsq63

/-- **Interior maximum phenomenon in Regime 5** (`\label{5}`, Figure 7, `article.tex:844-845`):
at the interior strategy pair `(p_1, p_3) = (\pi/6, \pi/3) \in (0, \pi/2)^2`, player `0`'s quantum
Shapley value strictly exceeds its values at all four boundary corners `(0, 0)`, `(0, \pi/2)`,
`(\pi/2, 0)`, and `(\pi/2, \pi/2)`. -/
theorem ex2QShapley_regime5_interior_strict_gt_corners :
    Real.pi / 6 ∈ Set.Ioo 0 (Real.pi / 2) ∧
      Real.pi / 3 ∈ Set.Ioo 0 (Real.pi / 2) ∧
      ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) 0 (3 * Real.pi / 4) 0 0 <
        ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 6)
          (3 * Real.pi / 4) (Real.pi / 3) 0 ∧
      ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) 0 (3 * Real.pi / 4)
          (Real.pi / 2) 0 <
        ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 6)
          (3 * Real.pi / 4) (Real.pi / 3) 0 ∧
      ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 2)
          (3 * Real.pi / 4) 0 0 <
        ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 6)
          (3 * Real.pi / 4) (Real.pi / 3) 0 ∧
      ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 2)
          (3 * Real.pi / 4) (Real.pi / 2) 0 <
        ex2QShapley true (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 6)
          (3 * Real.pi / 4) (Real.pi / 3) 0 := by
  obtain ⟨hc00, hc01, hc10, hc11⟩ := ex2QShapley_regime5_corners
  have hint := ex2QShapley_regime5_at_interior_point
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · rw [hc00, hint]; linarith
  · rw [hc01, hint]; linarith
  · rw [hc10, hint]; linarith
  · rw [hc11, hint]; linarith

/-- **Regime 5 (`\gamma_{123} = false`, Figure 7 surface `51.png`) closed form** (`\label{5}`,
`article.tex:844-845, 871-876`): at `\gamma_{123} = false`, `\gamma_{12} = \pi / 3`,
`\gamma_{13} = 3\pi / 4`, `\gamma_{23} = \pi / 3`, and `p_2 = 3\pi / 4`. -/
theorem ex2QShapley_regime5_false (p₁ p₃ : ℝ) :
    ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) p₁ (3 * Real.pi / 4) p₃ 0 =
      (1 / 12 : ℝ) +
        (Real.sqrt 6 / 96 : ℝ) * (Real.sin (2 * p₁) + Real.sin (2 * p₃)) +
        (Real.sqrt 2 / 48 : ℝ) * (Real.cos (2 * p₁) + Real.cos (2 * p₃)) +
        (1 / 24 : ℝ) * Real.cos (2 * p₁ - 2 * p₃) -
        (1 / 48 : ℝ) * Real.cos (2 * p₁ + 2 * p₃) := by
  rw [ex2QShapley_def, threePlayerQuantumShapley_def, quantumShapleyValue_example2_zero]
  set ψ := threePlayerFinalState false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3)
    p₁ (3 * Real.pi / 4) p₃
  obtain ⟨hc38, hs38, hcs38, hc34, hs34⟩ := three_pi_div_eight_trig
  obtain ⟨hb0, _, _, _, hb01, hb02, hb12, hbu⟩ := bits3_eval
  have ha1 : (Real.pi / 3) / 2 = Real.pi / 6 := by ring
  have ha2 : (3 * Real.pi / 4) / 2 = 3 * Real.pi / 8 := by ring
  have hsq6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set c := Real.cos (3 * Real.pi / 8)
  set s := Real.sin (3 * Real.pi / 8)
  set c₁ := Real.cos p₁
  set s₁ := Real.sin p₁
  set c₃ := Real.cos p₃
  set s₃ := Real.sin p₃
  have hψ : ψ = threePlayerStrategyOp p₁ (3 * Real.pi / 4) p₃
      ((((Real.sqrt 3 / 2 * c * (Real.sqrt 3 / 2) : ℝ) : ℂ) +
          Complex.I * (((1 / 2) * s * (1 / 2) : ℝ) : ℂ)) • coalitionKet ∅ +
      ((((1 / 2) * s * (Real.sqrt 3 / 2) : ℝ) : ℂ) +
          Complex.I * (((Real.sqrt 3 / 2) * c * (1 / 2) : ℝ) : ℂ)) • coalitionKet {1, 2} +
      ((((1 / 2) * c * (1 / 2) : ℝ) : ℂ) +
          Complex.I * (((Real.sqrt 3 / 2) * s * (Real.sqrt 3 / 2) : ℝ) : ℂ)) • coalitionKet {0, 2} +
      ((((Real.sqrt 3 / 2) * s * (1 / 2) : ℝ) : ℂ) +
          Complex.I * (((1 / 2) * c * (Real.sqrt 3 / 2) : ℝ) : ℂ)) • coalitionKet {0, 1}) := by
    refine congrArg (threePlayerStrategyOp p₁ (3 * Real.pi / 4) p₃) ?_
    rw [threePlayerJ3Op_false_threePlayerJ2Op_ket000, ha1, ha2, Real.cos_pi_div_six,
      Real.sin_pi_div_six]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one,
      mul_assoc]
    rfl
  set r₀₂ := -(c * c₁ * c₃ + 3 * c * s₁ * s₃ + Real.sqrt 3 * s * c₁ * s₃ +
    Real.sqrt 3 * s * c₃ * s₁) * Real.sqrt 2 / 8
  set m₀₂ := -(Real.sqrt 3 * c * c₁ * s₃ + Real.sqrt 3 * c * c₃ * s₁ + 3 * s * c₁ * c₃ +
    s * s₁ * s₃) * Real.sqrt 2 / 8
  set r₁₁₁ := (-c * c₁ * c₃ - 3 * c * s₁ * s₃ + Real.sqrt 3 * s * c₁ * s₃ +
    Real.sqrt 3 * s * c₃ * s₁) * Real.sqrt 2 / 8
  set m₁₁₁ := (Real.sqrt 3 * c * c₁ * s₃ + Real.sqrt 3 * c * c₃ * s₁ - 3 * s * c₁ * c₃ -
    s * s₁ * s₃) * Real.sqrt 2 / 8
  have hre02 : (ψ.ofLp (coalitionToBits {0, 2})).re = r₀₂ := by
    rw [hψ]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, hb02, hb0, hb12, hb01]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [hc34, hs34, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (-c * s₁ * s₃ * Real.sqrt 2 / 8) * hsq3_sq
  have him02 : (ψ.ofLp (coalitionToBits {0, 2})).im = m₀₂ := by
    rw [hψ]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, hb02, hb0, hb12, hb01]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [hc34, hs34, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (-c₁ * c₃ * s * Real.sqrt 2 / 8) * hsq3_sq
  have hre111 : (ψ.ofLp (coalitionToBits Finset.univ)).re = r₁₁₁ := by
    rw [hψ]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, hbu, hb0, hb12, hb02, hb01]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [hc34, hs34, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (-c * s₁ * s₃ * Real.sqrt 2 / 8) * hsq3_sq
  have him111 : (ψ.ofLp (coalitionToBits Finset.univ)).im = m₁₁₁ := by
    rw [hψ]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      threePlayerStrategyOp_coalitionKet_ofLp, hbu, hb0, hb12, hb02, hb01]
    dsimp only [stratReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [hc34, hs34, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (-c₁ * c₃ * s * Real.sqrt 2 / 8) * hsq3_sq
  have htrig_s1 : Real.sin (2 * p₁) = 2 * s₁ * c₁ := Real.sin_two_mul p₁
  have htrig_s3 : Real.sin (2 * p₃) = 2 * s₃ * c₃ := Real.sin_two_mul p₃
  have htrig_c1 : Real.cos (2 * p₁) = c₁ ^ 2 - s₁ ^ 2 := Real.cos_two_mul' p₁
  have htrig_c3 : Real.cos (2 * p₃) = c₃ ^ 2 - s₃ ^ 2 := Real.cos_two_mul' p₃
  have htrig_cp : Real.cos (2 * p₁ + 2 * p₃) =
      (c₁ * c₃ - s₁ * s₃) ^ 2 - (s₁ * c₃ + c₁ * s₃) ^ 2 := by
    have h2 : 2 * p₁ + 2 * p₃ = 2 * (p₁ + p₃) := by ring
    rw [h2, Real.cos_two_mul', Real.cos_add, Real.sin_add]
  have htrig_cm : Real.cos (2 * p₁ - 2 * p₃) =
      (c₁ * c₃ + s₁ * s₃) ^ 2 - (s₁ * c₃ - c₁ * s₃) ^ 2 := by
    have h2 : 2 * p₁ - 2 * p₃ = 2 * (p₁ - p₃) := by ring
    rw [h2, Real.cos_two_mul', Real.cos_sub, Real.sin_sub]
  have hp1_id : c₁ ^ 2 + s₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq p₁
  have hp3_id : c₃ ^ 2 + s₃ ^ 2 = 1 := Real.cos_sq_add_sin_sq p₃
  rw [coalitionProb_eq_norm_sq_ofLp, coalitionProb_eq_norm_sq_ofLp,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, hre02, him02, hre111, him111,
    htrig_s1, htrig_s3, htrig_c1, htrig_c3, htrig_cp, htrig_cm, ← hsq6]
  set q₀₂ := ((c * c₁ * c₃ + 3 * c * s₁ * s₃ + Real.sqrt 3 * s * c₁ * s₃ +
      Real.sqrt 3 * s * c₃ * s₁) ^ 2 +
    (Real.sqrt 3 * c * c₁ * s₃ + Real.sqrt 3 * c * c₃ * s₁ + 3 * s * c₁ * c₃ +
      s * s₁ * s₃) ^ 2) / 64
  set q₁₁₁ := ((-c * c₁ * c₃ - 3 * c * s₁ * s₃ + Real.sqrt 3 * s * c₁ * s₃ +
      Real.sqrt 3 * s * c₃ * s₁) ^ 2 +
    (Real.sqrt 3 * c * c₁ * s₃ + Real.sqrt 3 * c * c₃ * s₁ - 3 * s * c₁ * c₃ -
      s * s₁ * s₃) ^ 2) / 64
  have hp02_eq : r₀₂ * r₀₂ + m₀₂ * m₀₂ =
      Real.sqrt 2 * (s₁ * c₁ * Real.sqrt 3 + (c₁ ^ 2 - s₁ ^ 2) / 2) * (c₃ ^ 2 + s₃ ^ 2) / 16 +
        Real.sqrt 2 * (s₃ * c₃ * Real.sqrt 3 + (c₃ ^ 2 - s₃ ^ 2) / 2) * (c₁ ^ 2 + s₁ ^ 2) / 16 +
        ((c₁ * c₃ + s₁ * s₃) ^ 2 - (s₁ * c₃ - c₁ * s₃) ^ 2) / 16 -
        ((c₁ * c₃ - s₁ * s₃) ^ 2 - (s₁ * c₃ + c₁ * s₃) ^ 2) / 32 +
        (1 / 8 : ℝ) * (c₁ ^ 2 + s₁ ^ 2) * (c₃ ^ 2 + s₃ ^ 2) := by
    linear_combination
      q₀₂ * hsq2_sq +
      ((c ^ 2 + s ^ 2) * (c₁ * s₃ + c₃ * s₁) ^ 2 / 32) * hsq3_sq +
      ((c₁ ^ 2 * c₃ ^ 2 + 3 * c₁ ^ 2 * s₃ ^ 2 + 12 * c₁ * c₃ * s₁ * s₃ +
        3 * c₃ ^ 2 * s₁ ^ 2 + 9 * s₁ ^ 2 * s₃ ^ 2) / 32) * hc38 +
      ((9 * c₁ ^ 2 * c₃ ^ 2 + 3 * c₁ ^ 2 * s₃ ^ 2 + 12 * c₁ * c₃ * s₁ * s₃ +
        3 * c₃ ^ 2 * s₁ ^ 2 + s₁ ^ 2 * s₃ ^ 2) / 32) * hs38 +
      (Real.sqrt 3 * (c₁ * c₃ + s₁ * s₃) * (c₁ * s₃ + c₃ * s₁) / 4) * hcs38
  have hp111_eq : r₁₁₁ * r₁₁₁ + m₁₁₁ * m₁₁₁ =
      Real.sqrt 2 * ((c₁ ^ 2 - s₁ ^ 2) / 2 - s₁ * c₁ * Real.sqrt 3) * (c₃ ^ 2 + s₃ ^ 2) / 16 +
        Real.sqrt 2 * ((c₃ ^ 2 - s₃ ^ 2) / 2 - s₃ * c₃ * Real.sqrt 3) * (c₁ ^ 2 + s₁ ^ 2) / 16 +
        ((c₁ * c₃ + s₁ * s₃) ^ 2 - (s₁ * c₃ - c₁ * s₃) ^ 2) / 16 -
        ((c₁ * c₃ - s₁ * s₃) ^ 2 - (s₁ * c₃ + c₁ * s₃) ^ 2) / 32 +
        (1 / 8 : ℝ) * (c₁ ^ 2 + s₁ ^ 2) * (c₃ ^ 2 + s₃ ^ 2) := by
    linear_combination
      q₁₁₁ * hsq2_sq +
      ((c ^ 2 + s ^ 2) * (c₁ * s₃ + c₃ * s₁) ^ 2 / 32) * hsq3_sq +
      ((c₁ ^ 2 * c₃ ^ 2 + 3 * c₁ ^ 2 * s₃ ^ 2 + 12 * c₁ * c₃ * s₁ * s₃ +
        3 * c₃ ^ 2 * s₁ ^ 2 + 9 * s₁ ^ 2 * s₃ ^ 2) / 32) * hc38 +
      ((9 * c₁ ^ 2 * c₃ ^ 2 + 3 * c₁ ^ 2 * s₃ ^ 2 + 12 * c₁ * c₃ * s₁ * s₃ +
        3 * c₃ ^ 2 * s₁ ^ 2 + s₁ ^ 2 * s₃ ^ 2) / 32) * hs38 +
      (-(Real.sqrt 3 * (c₁ * c₃ + s₁ * s₃) * (c₁ * s₃ + c₃ * s₁) / 4)) * hcs38
  rw [hp02_eq, hp111_eq, hp1_id, hp3_id]
  ring

/-- Exact values of `ex2QShapley` at all four boundary corners `(0, 0)`, `(0, \pi/2)`,
`(\pi/2, 0)`, and `(\pi/2, \pi/2)` in Regime 5 with `\gamma_{123} = false` (`51.png`,
`article.tex:844-845`). -/
theorem ex2QShapley_regime5_false_corners :
    ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) 0 (3 * Real.pi / 4) 0 0 =
        5 / 48 + Real.sqrt 2 / 24 ∧
      ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) 0 (3 * Real.pi / 4)
          (Real.pi / 2) 0 =
        1 / 16 ∧
      ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 2)
          (3 * Real.pi / 4) 0 0 =
        1 / 16 ∧
      ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 2)
          (3 * Real.pi / 4) (Real.pi / 2) 0 =
        5 / 48 - Real.sqrt 2 / 24 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex2QShapley_regime5_false]; simp; ring
  · rw [ex2QShapley_regime5_false]
    have h1 : 2 * (0 : ℝ) + 2 * (Real.pi / 2) = Real.pi := by ring
    have h2 : 2 * (0 : ℝ) - 2 * (Real.pi / 2) = -Real.pi := by ring
    have h3 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h1, h2, h3, mul_zero, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi,
      Real.cos_neg, Real.cos_pi]
    ring
  · rw [ex2QShapley_regime5_false]
    have h1 : 2 * (Real.pi / 2) + 2 * (0 : ℝ) = Real.pi := by ring
    have h2 : 2 * (Real.pi / 2) - 2 * (0 : ℝ) = Real.pi := by ring
    have h3 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h1, h2, h3, mul_zero, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]
    ring
  · rw [ex2QShapley_regime5_false]
    have h1 : 2 * (Real.pi / 2) + 2 * (Real.pi / 2) = 2 * Real.pi := by ring
    have h2 : 2 * (Real.pi / 2) - 2 * (Real.pi / 2) = 0 := by ring
    have h3 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h1, h2, h3, Real.sin_pi, Real.cos_pi, Real.cos_two_pi, Real.cos_zero]
    ring

/-- Exact value of `ex2QShapley` at the interior strategy pair `(p_1, p_3) = (\pi/6, \pi/6)` in
Regime 5 with `\gamma_{123} = false` (`51.png`, `article.tex:844-845`). -/
theorem ex2QShapley_regime5_false_at_interior_point :
    ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 6)
        (3 * Real.pi / 4) (Real.pi / 6) 0 =
      13 / 96 + 5 * Real.sqrt 2 / 96 := by
  rw [ex2QShapley_regime5_false]
  have h1 : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
  have h2 : Real.pi / 3 - Real.pi / 3 = 0 := by ring
  have h3 : Real.pi / 3 + Real.pi / 3 = 2 * Real.pi / 3 := by ring
  have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have hs : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hs, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsq63 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h6, mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
  rw [h1, h2, h3, Real.sin_pi_div_three, Real.cos_pi_div_three, Real.cos_zero, hc23]
  linear_combination (1 / 96 : ℝ) * hsq63

/-- **Interior maximum phenomenon in Regime 5 (`\gamma_{123} = false`, Figure 7 surface `51.png`)**
(`\label{5}`, `article.tex:844-845`): at `(p_1, p_3) = (\pi/6, \pi/6) \in (0, \pi/2)^2`, player
`0`'s quantum Shapley value strictly exceeds its values at all four boundary corners `(0, 0)`,
`(0, \pi/2)`, `(\pi/2, 0)`, and `(\pi/2, \pi/2)`. -/
theorem ex2QShapley_regime5_false_interior_strict_gt_corners :
    Real.pi / 6 ∈ Set.Ioo 0 (Real.pi / 2) ∧
      ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) 0 (3 * Real.pi / 4) 0 0 <
        ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 6)
          (3 * Real.pi / 4) (Real.pi / 6) 0 ∧
      ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) 0 (3 * Real.pi / 4)
          (Real.pi / 2) 0 <
        ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 6)
          (3 * Real.pi / 4) (Real.pi / 6) 0 ∧
      ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 2)
          (3 * Real.pi / 4) 0 0 <
        ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 6)
          (3 * Real.pi / 4) (Real.pi / 6) 0 ∧
      ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 2)
          (3 * Real.pi / 4) (Real.pi / 2) 0 <
        ex2QShapley false (Real.pi / 3) (3 * Real.pi / 4) (Real.pi / 3) (Real.pi / 6)
          (3 * Real.pi / 4) (Real.pi / 6) 0 := by
  obtain ⟨hc00, hc01, hc10, hc11⟩ := ex2QShapley_regime5_false_corners
  have hint := ex2QShapley_regime5_false_at_interior_point
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · rw [hc00, hint]; linarith
  · rw [hc01, hint]; linarith
  · rw [hc10, hint]; linarith
  · rw [hc11, hint]; linarith

end Papers.arxiv_2310_18067
