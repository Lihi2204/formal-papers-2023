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
public import Papers.arxiv_2310_18067.QuantumRegisterAlgebra
public import Papers.arxiv_2310_18067.TwoPlayerGame
public import Papers.arxiv_2310_18067.ThreePlayerGame

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# QRA Representations of Two- and Three-Player Quantum Cooperative Games

This module formalizes the Quantum Register Algebra (`QRA 2` and `QRA 3`) representations of the
two- and three-player quantum cooperative games from Eryganov, Hrdina, and Návrat, *"Quantization
of Two- and Three-player Cooperative Games Based on QRA"* (`arXiv:2310.18067v1`, Sections 4.2,
5.1, 5.2, and 6) under standard Lean axioms:

1. **Two-Player QRA Protocol and GAALOP Measurement (`article.tex:575-586, 733-757`)**:
   `qraEntangle2`, `qraStrategyTensor2`, `qraTwoPlayerFinal`, minimal-left-ideal identification
   `qraTwoPlayerFinal_eq_qraStateEmbed`, verbatim `\eqref{psif2}` expansion
   `qraTwoPlayerFinal_eq_psif2`, and the four GAALOP `4 * qraBladeNormSq 2` probability formulas.
2. **Three-Player QRA Gates, Ordering Symmetry, and GHZ State (`article.tex:530-568, 621-729`)**:
   `qraIdWire`, `qraEntangle12_Id3`, `qraId1_Entangle23`, `qraSwap12_Id3`, `qraEntangle13ViaSwap`,
   `qraJ2`, all-6-permutations ordering invariance `qraJ2_ordering_invariance`, `qraJ3Zero`, the
   4-term entangled state `qraJ3Zero_mul_qraJ2_mul_qraVac`, `qraH1_Id2_Id3`, `qraCNOT12_Id3`,
   `qraId1_CNOT23`, `qraJ3One`, GHZ preparation `qraJ3One_mul_qraVac`, `qraJ3`, and the
   64-monomial parallel strategy gate `qraStrategyTensor3`.
3. **Three-Player Final State and GAALOP Measurement (`article.tex:815-831`)**:
   `qraThreePlayerFinal`, `qraThreePlayerFinal_eq_qraStateEmbed`, the general Born-rule identity
   `gaalop_threePlayer_prob` (`8 * qraBladeNormSq 3`), and all 8 coalition bra expansions
   `qraBra_three_coalitions`.

## Main declarations

- `Papers.arxiv_2310_18067.qraEntangle2`, `Papers.arxiv_2310_18067.qraStrategyTensor2`,
  `Papers.arxiv_2310_18067.qraTwoPlayerFinal`,
  `Papers.arxiv_2310_18067.qraTwoPlayerFinal_eq_qraStateEmbed`,
  `Papers.arxiv_2310_18067.qraTwoPlayerFinal_eq_psif2`,
  `Papers.arxiv_2310_18067.gaalop_twoPlayer_prob_empty`,
  `Papers.arxiv_2310_18067.gaalop_twoPlayer_prob_one`,
  `Papers.arxiv_2310_18067.gaalop_twoPlayer_prob_zero`,
  `Papers.arxiv_2310_18067.gaalop_twoPlayer_prob_univ`.
- `Papers.arxiv_2310_18067.qraIdWire`, `Papers.arxiv_2310_18067.qraEntangle12_Id3`,
  `Papers.arxiv_2310_18067.qraId1_Entangle23`, `Papers.arxiv_2310_18067.qraSwap12_Id3`,
  `Papers.arxiv_2310_18067.qraEntangle13ViaSwap`, `Papers.arxiv_2310_18067.qraJ2`,
  `Papers.arxiv_2310_18067.qraJ2_ordering_invariance`.
- `Papers.arxiv_2310_18067.qraJ3Zero`, `Papers.arxiv_2310_18067.qraJ3Zero_mul_qraJ2_mul_qraVac`,
  `Papers.arxiv_2310_18067.qraH1_Id2_Id3`, `Papers.arxiv_2310_18067.qraCNOT12_Id3`,
  `Papers.arxiv_2310_18067.qraId1_CNOT23`, `Papers.arxiv_2310_18067.qraJ3One`,
  `Papers.arxiv_2310_18067.qraJ3One_mul_qraVac`, `Papers.arxiv_2310_18067.qraJ3`,
  `Papers.arxiv_2310_18067.qraStrategyTensor3`,
  `Papers.arxiv_2310_18067.qraThreePlayerFinal`,
  `Papers.arxiv_2310_18067.gaalop_threePlayer_prob`.

## Source correspondence

- `article.tex` (`arXiv:2310.18067v1`):
  - Section 4.2, Listing 1–2 (`article.tex:530-568`): `qraJ2_ordering_invariance`.
  - Section 5.1, Equation `\eqref{psif2}` (`article.tex:575-586`): `qraTwoPlayerFinal_eq_psif2`,
    `qraTwoPlayerFinal_eq_psif2_ket`.
  - Section 5.2, three-player QRA gates and intermediate state (`article.tex:621-729`):
    `qraIdWire`, `qraEntangle12_Id3`, `qraId1_Entangle23`, `qraSwap12_Id3`,
    `qraEntangle13ViaSwap`, `qraJ2`, `qraJ3Zero`, `qraJ3Zero_mul_qraJ2_mul_qraVac`,
    `qraH1_Id2_Id3`, `qraCNOT12_Id3`, `qraId1_CNOT23`, `qraJ3One`, `qraJ3One_mul_qraVac`.
  - Section 6, Listings 3–6 (`article.tex:733-757, 767-832`): `qraEntangle2`, `qraStrategyTensor2`,
    `qraTwoPlayerFinal`, `gaalop_twoPlayer_prob_*`, `qraJ3`, `qraStrategyTensor3`,
    `qraThreePlayerFinal`, `gaalop_threePlayer_prob`, `qraBra_three_coalitions`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_18067

open QuantumInformation

/-! ### 1. Spinor-bridge helpers on `QubitSpace 2` and `QubitSpace 3` -/

private lemma qubitSpace_eq_sum_ket {n : ℕ} (ψ : QubitSpace n) :
    ψ = ∑ c : Fin n → Bool, ψ.ofLp c • ket c := by
  ext x; simp [ket_apply]

private lemma qubitEnd_ext_ket {n : ℕ} {A B : Module.End ℂ (QubitSpace n)}
    (h : ∀ c : Fin n → Bool, A (ket c) = B (ket c)) : A = B := by
  ext ψ x; rw [qubitSpace_eq_sum_ket ψ, map_sum, map_sum]; simp only [map_smul, h]

private lemma mul_apply_eq_comp {n : ℕ} (A B : Module.End ℂ (QubitSpace n)) (ψ : QubitSpace n) :
    (A * B) ψ = A (B ψ) := rfl

private lemma finset_card_lt0 {n : ℕ} [NeZero n] (P : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin n ↦ j < 0 ∧ P j = true).card = 0 := by
  have h : (Finset.univ.filter fun j : Fin n ↦ j < 0 ∧ P j = true) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    exact fun hlt _ ↦ Fin.not_lt_zero j hlt
  simp only [h, Finset.card_empty]

private lemma finset_card_lt1_fin2 (b₀ b₁ : Bool) :
    (Finset.univ.filter fun j : Fin 2 ↦ j < 1 ∧ ![b₀, b₁] j = true).card =
      if b₀ then 1 else 0 := by
  have hset : (Finset.univ.filter fun j : Fin 2 ↦ j < 1 ∧ ![b₀, b₁] j = true) =
      if b₀ then {0} else ∅ := by
    ext j; fin_cases j <;> cases b₀ <;> simp
  rw [hset]; cases b₀ <;> simp

private lemma finset_card_lt1_fin3 (b₀ b₁ b₂ : Bool) :
    (Finset.univ.filter fun j : Fin 3 ↦ j < 1 ∧ ![b₀, b₁, b₂] j = true).card =
      if b₀ then 1 else 0 := by
  have hset : (Finset.univ.filter fun j : Fin 3 ↦ j < 1 ∧ ![b₀, b₁, b₂] j = true) =
      if b₀ then {0} else ∅ := by
    ext j; fin_cases j <;> cases b₀ <;> simp
  rw [hset]; cases b₀ <;> simp

private lemma finset_card_lt2_fin3 (b₀ b₁ b₂ : Bool) :
    (Finset.univ.filter fun j : Fin 3 ↦ j < 2 ∧ ![b₀, b₁, b₂] j = true).card =
      (if b₀ then 1 else 0) + (if b₁ then 1 else 0) := by
  have hset : (Finset.univ.filter fun j : Fin 3 ↦ j < 2 ∧ ![b₀, b₁, b₂] j = true) =
      (if b₀ then {0} else ∅) ∪ (if b₁ then {1} else ∅) := by
    ext j; fin_cases j <;> cases b₀ <;> cases b₁ <;> simp
  rw [hset]; cases b₀ <;> cases b₁ <;> simp

private lemma fa2_0_ket (b₀ b₁ : Bool) :
    fermionAnnihilate 2 0 (ket ![b₀, b₁]) = if b₀ then ket ![false, b₁] else 0 := by
  rw [fermionAnnihilate_ket]; cases b₀
  · simp
  · have hupd : Function.update (![true, b₁] : Fin 2 → Bool) 0 false = ![false, b₁] := by
      ext k; fin_cases k <;> rfl
    rw [finset_card_lt0, hupd]; simp

private lemma fc2_0_ket (b₀ b₁ : Bool) :
    fermionCreate 2 0 (ket ![b₀, b₁]) = if b₀ then 0 else ket ![true, b₁] := by
  rw [fermionCreate_ket]; cases b₀
  · have hupd : Function.update (![false, b₁] : Fin 2 → Bool) 0 true = ![true, b₁] := by
      ext k; fin_cases k <;> rfl
    rw [finset_card_lt0, hupd]; simp
  · simp

private lemma fa2_1_ket (b₀ b₁ : Bool) :
    fermionAnnihilate 2 1 (ket ![b₀, b₁]) =
      if b₁ then (if b₀ then (-1 : ℂ) else 1) • ket ![b₀, false] else 0 := by
  rw [fermionAnnihilate_ket]; cases b₁
  · simp
  · have hupd : Function.update (![b₀, true] : Fin 2 → Bool) 1 false = ![b₀, false] := by
      ext k; fin_cases k <;> rfl
    rw [finset_card_lt1_fin2, hupd]; cases b₀ <;> simp

private lemma fc2_1_ket (b₀ b₁ : Bool) :
    fermionCreate 2 1 (ket ![b₀, b₁]) =
      if b₁ then 0 else (if b₀ then (-1 : ℂ) else 1) • ket ![b₀, true] := by
  rw [fermionCreate_ket]; cases b₁
  · have hupd : Function.update (![b₀, false] : Fin 2 → Bool) 1 true = ![b₀, true] := by
      ext k; fin_cases k <;> rfl
    rw [finset_card_lt1_fin2, hupd]; cases b₀ <;> simp
  · simp

private lemma fa3_0_ket (b₀ b₁ b₂ : Bool) :
    fermionAnnihilate 3 0 (ket ![b₀, b₁, b₂]) = if b₀ then ket ![false, b₁, b₂] else 0 := by
  rw [fermionAnnihilate_ket]; cases b₀
  · simp
  · have hupd : Function.update (![true, b₁, b₂] : Fin 3 → Bool) 0 false = ![false, b₁, b₂] := by
      ext k; fin_cases k <;> rfl
    rw [finset_card_lt0, hupd]; simp

private lemma fc3_0_ket (b₀ b₁ b₂ : Bool) :
    fermionCreate 3 0 (ket ![b₀, b₁, b₂]) = if b₀ then 0 else ket ![true, b₁, b₂] := by
  rw [fermionCreate_ket]; cases b₀
  · have hupd : Function.update (![false, b₁, b₂] : Fin 3 → Bool) 0 true = ![true, b₁, b₂] := by
      ext k; fin_cases k <;> rfl
    rw [finset_card_lt0, hupd]; simp
  · simp

private lemma fa3_1_ket (b₀ b₁ b₂ : Bool) :
    fermionAnnihilate 3 1 (ket ![b₀, b₁, b₂]) =
      if b₁ then (if b₀ then (-1 : ℂ) else 1) • ket ![b₀, false, b₂] else 0 := by
  rw [fermionAnnihilate_ket]; cases b₁
  · simp
  · have hupd : Function.update (![b₀, true, b₂] : Fin 3 → Bool) 1 false = ![b₀, false, b₂] := by
      ext k; fin_cases k <;> rfl
    rw [finset_card_lt1_fin3, hupd]; cases b₀ <;> simp

private lemma fc3_1_ket (b₀ b₁ b₂ : Bool) :
    fermionCreate 3 1 (ket ![b₀, b₁, b₂]) =
      if b₁ then 0 else (if b₀ then (-1 : ℂ) else 1) • ket ![b₀, true, b₂] := by
  rw [fermionCreate_ket]; cases b₁
  · have hupd : Function.update (![b₀, false, b₂] : Fin 3 → Bool) 1 true = ![b₀, true, b₂] := by
      ext k; fin_cases k <;> rfl
    rw [finset_card_lt1_fin3, hupd]; cases b₀ <;> simp
  · simp

private lemma fa3_2_ket (b₀ b₁ b₂ : Bool) :
    fermionAnnihilate 3 2 (ket ![b₀, b₁, b₂]) =
      if b₂ then (if b₀ = b₁ then (1 : ℂ) else -1) • ket ![b₀, b₁, false] else 0 := by
  rw [fermionAnnihilate_ket]; cases b₂
  · simp
  · have hupd : Function.update (![b₀, b₁, true] : Fin 3 → Bool) 2 false = ![b₀, b₁, false] := by
      ext k; fin_cases k <;> rfl
    rw [finset_card_lt2_fin3, hupd]; cases b₀ <;> cases b₁ <;> simp

private lemma fc3_2_ket (b₀ b₁ b₂ : Bool) :
    fermionCreate 3 2 (ket ![b₀, b₁, b₂]) =
      if b₂ then 0 else (if b₀ = b₁ then (1 : ℂ) else -1) • ket ![b₀, b₁, true] := by
  rw [fermionCreate_ket]; cases b₂
  · have hupd : Function.update (![b₀, b₁, false] : Fin 3 → Bool) 2 true = ![b₀, b₁, true] := by
      ext k; fin_cases k <;> rfl
    rw [finset_card_lt2_fin3, hupd]; cases b₀ <;> cases b₁ <;> simp
  · simp

private lemma bitFlip2_0 (b₀ b₁ : Bool) : bitFlip 0 ![b₀, b₁] = ![!b₀, b₁] := by
  ext k; fin_cases k <;> simp [bitFlip_eval]

private lemma bitFlip2_1 (b₀ b₁ : Bool) : bitFlip 1 ![b₀, b₁] = ![b₀, !b₁] := by
  ext k; fin_cases k <;> simp [bitFlip_eval]

private lemma bitFlip3_0 (b₀ b₁ b₂ : Bool) : bitFlip 0 ![b₀, b₁, b₂] = ![!b₀, b₁, b₂] := by
  ext k; fin_cases k <;> simp [bitFlip_eval]

private lemma bitFlip3_1 (b₀ b₁ b₂ : Bool) : bitFlip 1 ![b₀, b₁, b₂] = ![b₀, !b₁, b₂] := by
  ext k; fin_cases k <;> simp [bitFlip_eval]

private lemma bitFlip3_2 (b₀ b₁ b₂ : Bool) : bitFlip 2 ![b₀, b₁, b₂] = ![b₀, b₁, !b₂] := by
  ext k; fin_cases k <;> simp [bitFlip_eval]

private lemma swap01_three_vec (b₀ b₁ b₂ : Bool) :
    ![b₀, b₁, b₂] ∘ Equiv.swap 0 1 = ![b₁, b₀, b₂] := by
  ext k; fin_cases k <;> simp [Equiv.swap_apply_def]

/-! ### 2. Two-Player QRA Protocol and GAALOP Measurement (`article.tex:575-586, 733-757`) -/

/-- QRA representation of the two-qubit entanglement gate `\hat{J}(\gamma)` in `QRA 2`
(`article.tex:740-744`). -/
noncomputable def qraEntangle2 (γ : ℝ) : QRA 2 :=
  (Real.cos (γ / 2) : ℂ) •
      (wittF 2 0 * wittFDag 2 0 * wittF 2 1 * wittFDag 2 1 +
        wittFDag 2 0 * wittF 2 0 * wittF 2 1 * wittFDag 2 1 +
        wittF 2 0 * wittFDag 2 0 * wittFDag 2 1 * wittF 2 1 +
        wittFDag 2 0 * wittF 2 0 * wittFDag 2 1 * wittF 2 1) +
    (Complex.I * (Real.sin (γ / 2) : ℂ)) •
      (-(wittF 2 0 * wittF 2 1) - wittFDag 2 0 * wittF 2 1 +
        wittF 2 0 * wittFDag 2 1 + wittFDag 2 0 * wittFDag 2 1)

/-- Under the spinor isomorphism `qraEndAlgEquiv 2`, `qraEntangle2 γ` realizes
`twoPlayerEntangleOp γ`. -/
theorem qraEndAlgEquiv_qraEntangle2 (γ : ℝ) :
    qraEndAlgEquiv 2 (qraEntangle2 γ) = twoPlayerEntangleOp γ := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;>
    · simp only [qraEntangle2, twoPlayerEntangleOp_def,
        entanglePairOp_ket (by decide : (0 : Fin 2) ≠ 1), bitFlip2_0, bitFlip2_1, Bool.not_false,
        Bool.not_true, map_add, map_sub, map_neg, map_smul, map_mul, qraEndAlgEquiv_wittF,
        qraEndAlgEquiv_wittFDag, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, mul_apply_eq_comp, fa2_0_ket, fc2_0_ket, fa2_1_ket, fc2_1_ket,
        Bool.false_eq_true, ↓reduceIte, map_zero, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
        zero_sub]
      simp [neg_smul, smul_neg]

/-- QRA representation of the two-player parallel strategy operator `\hat{U}_1(p_1) \otimes
\hat{U}_2(p_2)` in `QRA 2`, obtained by expanding the GAALOP sign-changing rule `a, b ↦ 1`,
`ab ↦ -1` (`article.tex:745-747`). -/
noncomputable def qraStrategyTensor2 (p₁ p₂ : ℝ) : QRA 2 :=
  (Real.sin p₁ * Real.sin p₂ : ℂ) •
      (-(wittF 2 0 * wittF 2 1) + wittF 2 0 * wittFDag 2 1 -
        wittFDag 2 0 * wittF 2 1 + wittFDag 2 0 * wittFDag 2 1) +
    (Real.sin p₁ * Real.cos p₂ : ℂ) •
      (wittF 2 0 * (wittF 2 1 * wittFDag 2 1 + wittFDag 2 1 * wittF 2 1) -
        wittFDag 2 0 * (wittF 2 1 * wittFDag 2 1 + wittFDag 2 1 * wittF 2 1)) +
    (Real.cos p₁ * Real.sin p₂ : ℂ) •
      (wittF 2 0 * wittFDag 2 0 * (wittF 2 1 - wittFDag 2 1) -
        wittFDag 2 0 * wittF 2 0 * (wittF 2 1 - wittFDag 2 1)) +
    (Real.cos p₁ * Real.cos p₂ : ℂ) •
      ((wittF 2 0 * wittFDag 2 0 + wittFDag 2 0 * wittF 2 0) *
        (wittF 2 1 * wittFDag 2 1 + wittFDag 2 1 * wittF 2 1))

private lemma strategyGateOp_ket_cond {n : ℕ} (i : Fin n) (p : ℝ) (a : Fin n → Bool) :
    strategyGateOp i p (ket a) =
      (Real.cos p : ℂ) • ket a +
        (cond (a i) (Real.sin p : ℂ) (-(Real.sin p : ℂ))) • ket (bitFlip i a) := by
  rw [strategyGateOp_ket]; cases a i <;> simp

/-- Under the spinor isomorphism `qraEndAlgEquiv 2`, `qraStrategyTensor2 p₁ p₂` realizes
`twoPlayerStrategyOp p₁ p₂` (`article.tex:745-747`). -/
theorem qraEndAlgEquiv_qraStrategyTensor2 (p₁ p₂ : ℝ) :
    qraEndAlgEquiv 2 (qraStrategyTensor2 p₁ p₂) = twoPlayerStrategyOp p₁ p₂ := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;>
    · simp only [qraStrategyTensor2, twoPlayerStrategyOp_def, LinearMap.comp_apply,
        strategyGateOp_ket_cond, bitFlip2_0, bitFlip2_1, Bool.not_false, Bool.not_true, map_add,
        map_sub, map_neg, map_smul, map_mul, qraEndAlgEquiv_wittF, qraEndAlgEquiv_wittFDag,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        mul_apply_eq_comp, fa2_0_ket, fc2_0_ket, fa2_1_ket, fc2_1_ket, Bool.false_eq_true,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.cond_true, Bool.cond_false,
        map_zero, smul_zero, neg_zero, add_zero, zero_add, sub_zero, zero_sub]
      ext k
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast; ring

/-- Final two-player game state in the minimal left ideal `QRA 2 * I` (`article.tex:748`). -/
noncomputable def qraTwoPlayerFinal (γ p₁ p₂ : ℝ) : QRA 2 :=
  qraStrategyTensor2 p₁ p₂ * qraEntangle2 γ * qraVac 2

/-- `qraTwoPlayerFinal γ p₁ p₂` equals the QRA minimal-left-ideal embedding
`qraStateEmbed 2 (twoPlayerFinalState γ p₁ p₂)`. -/
theorem qraTwoPlayerFinal_eq_qraStateEmbed (γ p₁ p₂ : ℝ) :
    qraTwoPlayerFinal γ p₁ p₂ = qraStateEmbed 2 (twoPlayerFinalState γ p₁ p₂) := by
  have h0 : qraVac 2 = qraStateEmbed 2 (coalitionKet (∅ : Finset (Fin 2))) := by
    rw [coalitionKet_def, coalitionToBits_empty, qraStateEmbed_ket, qraKet_false]
  rw [qraTwoPlayerFinal, mul_assoc, h0, mul_qraStateEmbed, qraEndAlgEquiv_qraEntangle2,
    mul_qraStateEmbed, qraEndAlgEquiv_qraStrategyTensor2, twoPlayerFinalState_def]

/-- Computational-basis ket expansion of `qraTwoPlayerFinal γ p₁ p₂` matching Equation
`\eqref{psif2}` (`article.tex:580-585`). -/
theorem qraTwoPlayerFinal_eq_psif2_ket (γ p₁ p₂ : ℝ) :
    qraTwoPlayerFinal γ p₁ p₂ =
      ((Real.cos (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.cos p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.sin p₂ : ℂ))) •
            qraKet 2 ![false, false] +
      (-(Real.cos (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.sin p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.cos p₂ : ℂ))) •
            qraKet 2 ![false, true] +
      (-(Real.cos (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.cos p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.sin p₂ : ℂ))) •
            qraKet 2 ![true, false] +
      ((Real.cos (γ / 2) : ℂ) * ((Real.sin p₁ : ℂ) * (Real.sin p₂ : ℂ)) +
          Complex.I * (Real.sin (γ / 2) : ℂ) * ((Real.cos p₁ : ℂ) * (Real.cos p₂ : ℂ))) •
            qraKet 2 ![true, true] := by
  rw [qraTwoPlayerFinal_eq_qraStateEmbed, twoPlayerFinalState_eq_ket_sum]
  simp only [map_add, map_smul, coalitionKet_def, qraStateEmbed_ket, coalitionToBits_empty,
    coalitionToBits_univ]
  have hf : (fun _ : Fin 2 ↦ false) = ![false, false] := by ext k; fin_cases k <;> rfl
  have ht : (fun _ : Fin 2 ↦ true) = ![true, true] := by ext k; fin_cases k <;> rfl
  have h1 : coalitionToBits ({1} : Finset (Fin 2)) = ![false, true] := by
    ext k; fin_cases k <;> simp
  have h0 : coalitionToBits ({0} : Finset (Fin 2)) = ![true, false] := by
    ext k; fin_cases k <;> simp
  rw [hf, ht, h1, h0]

private lemma eq_const_false_two (b₀ b₁ : Bool) :
    (![b₀, b₁] = fun _ : Fin 2 ↦ false) ↔ (b₀ = false ∧ b₁ = false) := by
  simp [funext_iff, Fin.forall_fin_two]

private lemma eq_const_false_three (b₀ b₁ b₂ : Bool) :
    (![b₀, b₁, b₂] = fun _ : Fin 3 ↦ false) ↔ (b₀ = false ∧ b₁ = false ∧ b₂ = false) := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext k; fin_cases k <;> rfl

private lemma qraKet_two_ff :
    qraKet 2 ![false, false] = wittF 2 0 * wittFDag 2 0 * wittF 2 1 * wittFDag 2 1 := by
  apply (qraEndAlgEquiv 2).injective; refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;>
    simp [qraEndAlgEquiv_qraKet_ket, eq_const_false_two, map_mul,
      fa2_0_ket, fc2_0_ket, fa2_1_ket, fc2_1_ket]

private lemma qraKet_two_ft :
    qraKet 2 ![false, true] = wittF 2 0 * wittFDag 2 0 * wittFDag 2 1 := by
  apply (qraEndAlgEquiv 2).injective; refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;>
    simp [qraEndAlgEquiv_qraKet_ket, eq_const_false_two, map_mul,
      fa2_0_ket, fc2_0_ket, fc2_1_ket]

private lemma qraKet_two_tf :
    qraKet 2 ![true, false] = wittFDag 2 0 * wittF 2 1 * wittFDag 2 1 := by
  apply (qraEndAlgEquiv 2).injective; refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;>
    simp [qraEndAlgEquiv_qraKet_ket, eq_const_false_two, map_mul,
      fc2_0_ket, fa2_1_ket, fc2_1_ket]

private lemma qraKet_two_tt :
    qraKet 2 ![true, true] = wittFDag 2 0 * wittFDag 2 1 := by
  apply (qraEndAlgEquiv 2).injective; refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;>
    simp [qraEndAlgEquiv_qraKet_ket, eq_const_false_two, map_mul,
      fc2_0_ket, fc2_1_ket]

/-- Verbatim QRA multivector form of Equation `\eqref{psif2}` (`article.tex:580-585`), showing that
all four basis components in `QRA 2` absorb the trailing vacuum projector `I` identically. -/
theorem qraTwoPlayerFinal_eq_psif2 (γ p₁ p₂ : ℝ) :
    qraTwoPlayerFinal γ p₁ p₂ =
      (Real.cos (γ / 2) : ℂ) •
        ((Real.cos p₁ * Real.cos p₂ : ℂ) •
            (wittF 2 0 * wittFDag 2 0 * wittF 2 1 * wittFDag 2 1) -
          (Real.cos p₁ * Real.sin p₂ : ℂ) • (wittF 2 0 * wittFDag 2 0 * wittFDag 2 1) -
          (Real.sin p₁ * Real.cos p₂ : ℂ) • (wittFDag 2 0 * wittF 2 1 * wittFDag 2 1) +
          (Real.sin p₁ * Real.sin p₂ : ℂ) • (wittFDag 2 0 * wittFDag 2 1)) +
      (Complex.I * (Real.sin (γ / 2) : ℂ)) •
        ((Real.sin p₁ * Real.sin p₂ : ℂ) •
            (wittF 2 0 * wittFDag 2 0 * wittF 2 1 * wittFDag 2 1) +
          (Real.sin p₁ * Real.cos p₂ : ℂ) • (wittF 2 0 * wittFDag 2 0 * wittFDag 2 1) +
          (Real.cos p₁ * Real.sin p₂ : ℂ) • (wittFDag 2 0 * wittF 2 1 * wittFDag 2 1) +
          (Real.cos p₁ * Real.cos p₂ : ℂ) • (wittFDag 2 0 * wittFDag 2 1)) := by
  rw [qraTwoPlayerFinal_eq_psif2_ket, qraKet_two_ff, qraKet_two_ft, qraKet_two_tf, qraKet_two_tt]
  set k00 := wittF 2 0 * wittFDag 2 0 * wittF 2 1 * wittFDag 2 1
  set k01 := wittF 2 0 * wittFDag 2 0 * wittFDag 2 1
  set k10 := wittFDag 2 0 * wittF 2 1 * wittFDag 2 1
  set k11 := wittFDag 2 0 * wittFDag 2 1
  module

private lemma gaalop_twoPlayer_prob_of_bra (γ p₁ p₂ : ℝ) (S : Finset (Fin 2)) (b : QRA 2)
    (hb : b = qraBra 2 (coalitionToBits S)) :
    4 * qraBladeNormSq 2 (b * qraTwoPlayerFinal γ p₁ p₂) =
      coalitionProb (twoPlayerFinalState γ p₁ p₂) S := by
  rw [hb, qraTwoPlayerFinal_eq_qraStateEmbed, coalitionProb_def, coalitionKet_def]
  have hr := qra_born_rule 2 (coalitionToBits S) (twoPlayerFinalState γ p₁ p₂)
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hr
  simpa only [mul_qraStateEmbed] using hr

/-- GAALOP Born-rule formula for coalition `∅` (`|00⟩`) in the two-player game
(`article.tex:749-750`). -/
theorem gaalop_twoPlayer_prob_empty (γ p₁ p₂ : ℝ) :
    4 * qraBladeNormSq 2 (qraVac 2 * qraTwoPlayerFinal γ p₁ p₂) =
      coalitionProb (twoPlayerFinalState γ p₁ p₂) ∅ :=
  gaalop_twoPlayer_prob_of_bra γ p₁ p₂ ∅ (qraVac 2)
    (by rw [coalitionToBits_empty, qraBra_false])

/-- GAALOP Born-rule formula for coalition `{1}` (`|01⟩`, Player 2) in the two-player game
(`article.tex:751-752`). -/
theorem gaalop_twoPlayer_prob_one (γ p₁ p₂ : ℝ) :
    4 * qraBladeNormSq 2 (qraVac 2 * wittF 2 1 * qraTwoPlayerFinal γ p₁ p₂) =
      coalitionProb (twoPlayerFinalState γ p₁ p₂) {1} :=
  gaalop_twoPlayer_prob_of_bra γ p₁ p₂ {1} (qraVac 2 * wittF 2 1) (by
    rw [show coalitionToBits ({1} : Finset (Fin 2)) = ![false, true] by
      ext k; fin_cases k <;> simp, qraBra_two]; simp)

/-- GAALOP Born-rule formula for coalition `{0}` (`|10⟩`, Player 1) in the two-player game
(`article.tex:753-754`). -/
theorem gaalop_twoPlayer_prob_zero (γ p₁ p₂ : ℝ) :
    4 * qraBladeNormSq 2 (qraVac 2 * wittF 2 0 * qraTwoPlayerFinal γ p₁ p₂) =
      coalitionProb (twoPlayerFinalState γ p₁ p₂) {0} :=
  gaalop_twoPlayer_prob_of_bra γ p₁ p₂ {0} (qraVac 2 * wittF 2 0) (by
    rw [show coalitionToBits ({0} : Finset (Fin 2)) = ![true, false] by
      ext k; fin_cases k <;> simp, qraBra_two]; simp)

/-- GAALOP Born-rule formula for the grand coalition `Finset.univ` (`|11⟩`) in the two-player game
(`article.tex:755-756`). -/
theorem gaalop_twoPlayer_prob_univ (γ p₁ p₂ : ℝ) :
    4 * qraBladeNormSq 2 (qraVac 2 * wittF 2 1 * wittF 2 0 * qraTwoPlayerFinal γ p₁ p₂) =
      coalitionProb (twoPlayerFinalState γ p₁ p₂) Finset.univ :=
  gaalop_twoPlayer_prob_of_bra γ p₁ p₂ Finset.univ (qraVac 2 * wittF 2 1 * wittF 2 0) (by
    rw [show coalitionToBits (Finset.univ : Finset (Fin 2)) = ![true, true] by
      ext k; fin_cases k <;> simp, qraBra_two]; simp)

/-! ### 3. Three-Player QRA Gates, Symmetry, and GHZ State (`article.tex:530-568, 621-729`) -/

/-- Single-wire identity resolution `f_k f_k^\dagger + f_k^\dagger f_k` on wire `k : Fin 3` in
`QRA 3` (`article.tex:544, 549, 628, 776-778`). -/
noncomputable def qraIdWire (k : Fin 3) : QRA 3 :=
  wittF 3 k * wittFDag 3 k + wittFDag 3 k * wittF 3 k

@[simp] theorem qraIdWire_eq_one (k : Fin 3) : qraIdWire k = 1 :=
  wittF_mul_wittFDag_add_comm 3 k

private noncomputable def qraPairEntangleCore (i j : Fin 3) (γ : ℝ) : QRA 3 :=
  (Real.cos (γ / 2) : ℂ) •
      (wittF 3 i * wittFDag 3 i * wittF 3 j * wittFDag 3 j +
        wittFDag 3 i * wittF 3 i * wittF 3 j * wittFDag 3 j +
        wittF 3 i * wittFDag 3 i * wittFDag 3 j * wittF 3 j +
        wittFDag 3 i * wittF 3 i * wittFDag 3 j * wittF 3 j) +
    (Complex.I * (Real.sin (γ / 2) : ℂ)) •
      (-(wittF 3 i * wittF 3 j) - wittFDag 3 i * wittF 3 j +
        wittF 3 i * wittFDag 3 j + wittFDag 3 i * wittFDag 3 j)

/-- QRA representation of `\hat{J}(\gamma_{12}) \otimes \mathrm{Id}(3)` in `QRA 3`
(`article.tex:632-633, 785-787`). -/
noncomputable def qraEntangle12_Id3 (γ₁₂ : ℝ) : QRA 3 :=
  qraPairEntangleCore 0 1 γ₁₂ * qraIdWire 2

/-- QRA representation of `\mathrm{Id}(1) \otimes \hat{J}(\gamma_{23})` in `QRA 3`
(`article.tex:639-640, 791-793`). -/
noncomputable def qraId1_Entangle23 (γ₂₃ : ℝ) : QRA 3 :=
  qraIdWire 0 * qraPairEntangleCore 1 2 γ₂₃

/-- QRA representation of `\mathrm{SWAP}(1,2) \otimes \mathrm{Id}(3)` in `QRA 3`
(`article.tex:650-653, 779`). -/
noncomputable def qraSwap12_Id3 : QRA 3 :=
  (wittF 3 0 * wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 + wittFDag 3 0 * wittF 3 1 -
    wittF 3 0 * wittFDag 3 1 + wittFDag 3 0 * wittF 3 0 * wittFDag 3 1 * wittF 3 1) * qraIdWire 2

/-- QRA representation of `\mathrm{SWAP}(1,2)\text{--}(\mathrm{Id}(1) \otimes \hat{J}(\gamma_{13}))`
conjugation in `QRA 3` (`article.tex:555, 624, 794`). -/
noncomputable def qraEntangle13ViaSwap (γ₁₃ : ℝ) : QRA 3 :=
  qraSwap12_Id3 * qraId1_Entangle23 γ₁₃ * qraSwap12_Id3

/-- Three-player pairwise entanglement element `\hat{J}_2(\gamma_{12}, \gamma_{13}, \gamma_{23})` in
`QRA 3` (`article.tex:624, 794`). -/
noncomputable def qraJ2 (γ₁₂ γ₁₃ γ₂₃ : ℝ) : QRA 3 :=
  qraEntangle13ViaSwap γ₁₃ * qraId1_Entangle23 γ₂₃ * qraEntangle12_Id3 γ₁₂

/-- Under `qraEndAlgEquiv 3`, `qraEntangle12_Id3 γ₁₂` realizes `entangle12Op γ₁₂`. -/
theorem qraEndAlgEquiv_qraEntangle12_Id3 (γ₁₂ : ℝ) :
    qraEndAlgEquiv 3 (qraEntangle12_Id3 γ₁₂) = entangle12Op γ₁₂ := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    · simp only [qraEntangle12_Id3, qraPairEntangleCore, qraIdWire_eq_one, mul_one,
        entangle12Op_def, entanglePairOp_ket (by decide : (0 : Fin 3) ≠ 1), bitFlip3_0,
        bitFlip3_1, Bool.not_false, Bool.not_true, map_add, map_sub, map_neg, map_smul, map_mul,
        qraEndAlgEquiv_wittF, qraEndAlgEquiv_wittFDag, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, mul_apply_eq_comp, fa3_0_ket, fc3_0_ket,
        fa3_1_ket, fc3_1_ket, Bool.false_eq_true, ↓reduceIte, map_zero, smul_zero, neg_zero,
        add_zero, zero_add, sub_zero, zero_sub]
      simp [neg_smul, smul_neg]

/-- Under `qraEndAlgEquiv 3`, `qraId1_Entangle23 γ₂₃` realizes `entangle23Op γ₂₃`. -/
theorem qraEndAlgEquiv_qraId1_Entangle23 (γ₂₃ : ℝ) :
    qraEndAlgEquiv 3 (qraId1_Entangle23 γ₂₃) = entangle23Op γ₂₃ := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    · simp only [qraId1_Entangle23, qraPairEntangleCore, qraIdWire_eq_one, one_mul,
        entangle23Op_def, entanglePairOp_ket (by decide : (1 : Fin 3) ≠ 2), bitFlip3_1,
        bitFlip3_2, Bool.not_false, Bool.not_true, map_add, map_sub, map_neg, map_smul, map_mul,
        qraEndAlgEquiv_wittF, qraEndAlgEquiv_wittFDag, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, mul_apply_eq_comp, fa3_1_ket, fc3_1_ket,
        fa3_2_ket, fc3_2_ket, Bool.false_eq_true, ↓reduceIte, map_zero, smul_zero, neg_zero,
        add_zero, zero_add, sub_zero, zero_sub]
      simp [neg_smul, smul_neg]

/-- Under `qraEndAlgEquiv 3`, `qraSwap12_Id3` realizes `swapWireOp 0 1` (`article.tex:650-653`). -/
theorem qraEndAlgEquiv_qraSwap12_Id3 :
    qraEndAlgEquiv 3 qraSwap12_Id3 = swapWireOp 0 1 := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    simp only [qraSwap12_Id3, qraIdWire_eq_one, mul_one, swapWireOp_ket, swap01_three_vec,
      map_add, map_sub, map_mul, qraEndAlgEquiv_wittF, qraEndAlgEquiv_wittFDag,
      LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, fa3_0_ket, fc3_0_ket,
      fa3_1_ket, fc3_1_ket, Bool.false_eq_true, ↓reduceIte, map_zero, map_neg, add_zero, zero_add,
      sub_zero, sub_neg_eq_add, neg_zero, neg_smul, one_smul, neg_neg]

/-- Under `qraEndAlgEquiv 3`, `qraEntangle13ViaSwap γ₁₃` realizes `entangle13ViaSwapOp γ₁₃`. -/
theorem qraEndAlgEquiv_qraEntangle13ViaSwap (γ₁₃ : ℝ) :
    qraEndAlgEquiv 3 (qraEntangle13ViaSwap γ₁₃) = entangle13ViaSwapOp γ₁₃ := by
  rw [qraEntangle13ViaSwap, map_mul, map_mul, qraEndAlgEquiv_qraSwap12_Id3,
    qraEndAlgEquiv_qraId1_Entangle23, entangle13ViaSwapOp_def, entangle23Op_def]; rfl

/-- Under `qraEndAlgEquiv 3`, `qraJ2 γ₁₂ γ₁₃ γ₂₃` realizes `threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃`. -/
theorem qraEndAlgEquiv_qraJ2 (γ₁₂ γ₁₃ γ₂₃ : ℝ) :
    qraEndAlgEquiv 3 (qraJ2 γ₁₂ γ₁₃ γ₂₃) = threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ := by
  rw [qraJ2, map_mul, map_mul, qraEndAlgEquiv_qraEntangle13ViaSwap,
    qraEndAlgEquiv_qraId1_Entangle23, qraEndAlgEquiv_qraEntangle12_Id3, threePlayerJ2Op_def]; rfl

/-- Entanglement ordering symmetry directly in `QRA 3` (`article.tex:530-568`): all `6` orderings
of `qraEntangle12_Id3 γ₁₂`, `qraId1_Entangle23 γ₂₃`, and `qraEntangle13ViaSwap γ₁₃` produce the
exact same multivector `qraJ2 γ₁₂ γ₁₃ γ₂₃`. -/
theorem qraJ2_ordering_invariance (γ₁₂ γ₁₃ γ₂₃ : ℝ) :
    qraEntangle13ViaSwap γ₁₃ * qraEntangle12_Id3 γ₁₂ * qraId1_Entangle23 γ₂₃ =
        qraJ2 γ₁₂ γ₁₃ γ₂₃ ∧
      qraId1_Entangle23 γ₂₃ * qraEntangle13ViaSwap γ₁₃ * qraEntangle12_Id3 γ₁₂ =
        qraJ2 γ₁₂ γ₁₃ γ₂₃ ∧
      qraId1_Entangle23 γ₂₃ * qraEntangle12_Id3 γ₁₂ * qraEntangle13ViaSwap γ₁₃ =
        qraJ2 γ₁₂ γ₁₃ γ₂₃ ∧
      qraEntangle12_Id3 γ₁₂ * qraEntangle13ViaSwap γ₁₃ * qraId1_Entangle23 γ₂₃ =
        qraJ2 γ₁₂ γ₁₃ γ₂₃ ∧
      qraEntangle12_Id3 γ₁₂ * qraId1_Entangle23 γ₂₃ * qraEntangle13ViaSwap γ₁₃ =
        qraJ2 γ₁₂ γ₁₃ γ₂₃ := by
  have hinj := (qraEndAlgEquiv 3).injective
  obtain ⟨h1, h2, h3, h4, h5⟩ := threePlayerJ2Op_ordering_invariance γ₁₂ γ₁₃ γ₂₃
  refine ⟨hinj ?_, hinj ?_, hinj ?_, hinj ?_, hinj ?_⟩ <;>
    simp only [map_mul, qraEndAlgEquiv_qraJ2, qraEndAlgEquiv_qraEntangle13ViaSwap,
      qraEndAlgEquiv_qraEntangle12_Id3, qraEndAlgEquiv_qraId1_Entangle23, mul_assoc]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- Eight-monomial QRA expansion of `\hat{J}_3(0) = \mathrm{Id}(1) \otimes \mathrm{Id}(2) \otimes
\mathrm{Id}(3)` (`article.tex:665-666`). -/
noncomputable def qraJ3Zero : QRA 3 :=
  wittF 3 0 * wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 * wittF 3 2 * wittFDag 3 2 +
    wittF 3 0 * wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 * wittFDag 3 2 * wittF 3 2 +
    wittF 3 0 * wittFDag 3 0 * wittFDag 3 1 * wittF 3 1 * wittF 3 2 * wittFDag 3 2 +
    wittF 3 0 * wittFDag 3 0 * wittFDag 3 1 * wittF 3 1 * wittFDag 3 2 * wittF 3 2 +
    wittFDag 3 0 * wittF 3 0 * wittF 3 1 * wittFDag 3 1 * wittF 3 2 * wittFDag 3 2 +
    wittFDag 3 0 * wittF 3 0 * wittF 3 1 * wittFDag 3 1 * wittFDag 3 2 * wittF 3 2 +
    wittFDag 3 0 * wittF 3 0 * wittFDag 3 1 * wittF 3 1 * wittF 3 2 * wittFDag 3 2 +
    wittFDag 3 0 * wittF 3 0 * wittFDag 3 1 * wittF 3 1 * wittFDag 3 2 * wittF 3 2

@[simp] theorem qraJ3Zero_eq_one : qraJ3Zero = 1 := by
  have hprod : qraIdWire 0 * qraIdWire 1 * qraIdWire 2 = 1 := by simp
  have hexp : qraIdWire 0 * qraIdWire 1 * qraIdWire 2 = qraJ3Zero := by
    simp only [qraIdWire, qraJ3Zero, add_mul, mul_add, mul_assoc]; abel
  exact hexp.symm.trans hprod

theorem qraEndAlgEquiv_qraJ3Zero : qraEndAlgEquiv 3 qraJ3Zero = threePlayerJ3Op false := by
  simp [threePlayerJ3Op_false]; rfl

private lemma qraKet_three_000_absorbed :
    qraKet 3 ![false, false, false] =
      wittF 3 0 * wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 * wittF 3 2 * wittFDag 3 2 := by
  apply (qraEndAlgEquiv 3).injective; refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    simp [qraEndAlgEquiv_qraKet_ket, eq_const_false_three, map_mul, fa3_0_ket, fc3_0_ket,
      fa3_1_ket, fc3_1_ket, fa3_2_ket, fc3_2_ket]

private lemma qraKet_three_011_absorbed :
    qraKet 3 ![false, true, true] = wittF 3 0 * wittFDag 3 0 * wittFDag 3 1 * wittFDag 3 2 := by
  apply (qraEndAlgEquiv 3).injective; refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    simp [qraEndAlgEquiv_qraKet_ket, eq_const_false_three, map_mul, fa3_0_ket, fc3_0_ket,
      fc3_1_ket, fc3_2_ket]

private lemma qraKet_three_101_absorbed :
    qraKet 3 ![true, false, true] = wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 * wittFDag 3 2 := by
  apply (qraEndAlgEquiv 3).injective; refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    simp [qraEndAlgEquiv_qraKet_ket, eq_const_false_three, map_mul, fc3_0_ket, fa3_1_ket,
      fc3_1_ket, fc3_2_ket]

private lemma qraKet_three_110_absorbed :
    qraKet 3 ![true, true, false] = wittFDag 3 0 * wittFDag 3 1 * wittF 3 2 * wittFDag 3 2 := by
  apply (qraEndAlgEquiv 3).injective; refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    simp [qraEndAlgEquiv_qraKet_ket, eq_const_false_three, map_mul, fc3_0_ket, fc3_1_ket,
      fa3_2_ket, fc3_2_ket]

/-- Explicit 4-term QRA entangled state `\hat{J}_3(0)\hat{J}_2(\gamma_{12}, \gamma_{13},
\gamma_{23})\ket{000}` (`article.tex:676-680`), with absorbed vacuum projectors. -/
theorem qraJ3Zero_mul_qraJ2_mul_qraVac (γ₁₂ γ₁₃ γ₂₃ : ℝ) :
    qraJ3Zero * qraJ2 γ₁₂ γ₁₃ γ₂₃ * qraVac 3 =
      (Real.cos (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.cos (γ₂₃ / 2) +
          Complex.I * Real.sin (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.sin (γ₂₃ / 2)) •
            (wittF 3 0 * wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 * wittF 3 2 * wittFDag 3 2) +
      (Real.sin (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.cos (γ₂₃ / 2) +
          Complex.I * Real.cos (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.sin (γ₂₃ / 2)) •
            (wittF 3 0 * wittFDag 3 0 * wittFDag 3 1 * wittFDag 3 2) +
      (Real.sin (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.sin (γ₂₃ / 2) +
          Complex.I * Real.cos (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.cos (γ₂₃ / 2)) •
            (wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 * wittFDag 3 2) +
      (Real.cos (γ₁₂ / 2) * Real.sin (γ₁₃ / 2) * Real.sin (γ₂₃ / 2) +
          Complex.I * Real.sin (γ₁₂ / 2) * Real.cos (γ₁₃ / 2) * Real.cos (γ₂₃ / 2)) •
            (wittFDag 3 0 * wittFDag 3 1 * wittF 3 2 * wittFDag 3 2) := by
  have hvac : qraVac 3 = qraStateEmbed 3 (coalitionKet (∅ : Finset (Fin 3))) := by
    rw [coalitionKet_def, coalitionToBits_empty, qraStateEmbed_ket, qraKet_false]
  have hstate : qraJ3Zero * qraJ2 γ₁₂ γ₁₃ γ₂₃ * qraVac 3 =
      qraStateEmbed 3 (threePlayerJ3Op false (threePlayerJ2Op γ₁₂ γ₁₃ γ₂₃ (coalitionKet ∅))) := by
    rw [mul_assoc, hvac, mul_qraStateEmbed, qraEndAlgEquiv_qraJ2, mul_qraStateEmbed,
      qraEndAlgEquiv_qraJ3Zero]
  have hb000 : coalitionToBits (∅ : Finset (Fin 3)) = ![false, false, false] := by
    ext k; fin_cases k <;> simp
  have hb011 : coalitionToBits ({1, 2} : Finset (Fin 3)) = ![false, true, true] := by
    ext k; fin_cases k <;> simp
  have hb101 : coalitionToBits ({0, 2} : Finset (Fin 3)) = ![true, false, true] := by
    ext k; fin_cases k <;> simp
  have hb110 : coalitionToBits ({0, 1} : Finset (Fin 3)) = ![true, true, false] := by
    ext k; fin_cases k <;> simp
  rw [hstate, threePlayerJ3Op_false_threePlayerJ2Op_ket000]
  simp only [map_add, map_smul, coalitionKet_def, qraStateEmbed_ket, hb000, hb011, hb101, hb110,
    qraKet_three_000_absorbed, qraKet_three_011_absorbed, qraKet_three_101_absorbed,
    qraKet_three_110_absorbed]

/-- QRA representation of `\mathrm{H}(1) \otimes \mathrm{Id}(2) \otimes \mathrm{Id}(3)` in
`QRA 3` (`article.tex:713, 781`). -/
noncomputable def qraH1_Id2_Id3 : QRA 3 :=
  ((Real.sqrt 2)⁻¹ : ℂ) •
      (wittF 3 0 * wittFDag 3 0 + wittF 3 0 + wittFDag 3 0 - wittFDag 3 0 * wittF 3 0) *
    qraIdWire 1 * qraIdWire 2

/-- QRA representation of `\mathrm{CNOT}(1,2) \otimes \mathrm{Id}(3)` in `QRA 3`
(`article.tex:718, 780`). -/
noncomputable def qraCNOT12_Id3 : QRA 3 :=
  (wittF 3 0 * wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 +
      wittF 3 0 * wittFDag 3 0 * wittFDag 3 1 * wittF 3 1 -
      wittFDag 3 0 * wittF 3 0 * wittF 3 1 -
      wittFDag 3 0 * wittF 3 0 * wittFDag 3 1) * qraIdWire 2

/-- Eight-monomial QRA representation of `\mathrm{Id}(1) \otimes \mathrm{CNOT}(2,3)` in `QRA 3`
(`article.tex:725-726, 782-784`). -/
noncomputable def qraId1_CNOT23 : QRA 3 :=
  wittF 3 0 * wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 * wittF 3 2 * wittFDag 3 2 +
    wittF 3 0 * wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 * wittFDag 3 2 * wittF 3 2 -
    wittF 3 0 * wittFDag 3 0 * wittFDag 3 1 * wittF 3 1 * wittF 3 2 -
    wittF 3 0 * wittFDag 3 0 * wittFDag 3 1 * wittF 3 1 * wittFDag 3 2 +
    wittFDag 3 0 * wittF 3 0 * wittF 3 1 * wittFDag 3 1 * wittF 3 2 * wittFDag 3 2 +
    wittFDag 3 0 * wittF 3 0 * wittF 3 1 * wittFDag 3 1 * wittFDag 3 2 * wittF 3 2 +
    wittFDag 3 0 * wittF 3 0 * wittFDag 3 1 * wittF 3 1 * wittF 3 2 +
    wittFDag 3 0 * wittF 3 0 * wittFDag 3 1 * wittF 3 1 * wittFDag 3 2

/-- QRA representation of `\hat{J}_3(1)` in `QRA 3` (`article.tex:709, 795-796`). -/
noncomputable def qraJ3One : QRA 3 :=
  qraId1_CNOT23 * qraCNOT12_Id3 * qraH1_Id2_Id3

theorem qraEndAlgEquiv_qraH1_Id2_Id3 :
    qraEndAlgEquiv 3 qraH1_Id2_Id3 = hadamardWireOp 0 := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    · simp only [qraH1_Id2_Id3, qraIdWire_eq_one, mul_one, hadamardWireOp_ket, bitFlip3_0,
        Bool.not_false, Bool.not_true, map_add, map_sub, map_smul, map_mul, qraEndAlgEquiv_wittF,
        qraEndAlgEquiv_wittFDag, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        mul_apply_eq_comp, fa3_0_ket, fc3_0_ket, Bool.false_eq_true, ↓reduceIte, map_zero,
        add_zero, zero_add, sub_zero]
      simp [sub_eq_add_neg, smul_add, add_comm]

theorem qraEndAlgEquiv_qraCNOT12_Id3 :
    qraEndAlgEquiv 3 qraCNOT12_Id3 = cnotWireOp 0 1 := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    simp [qraCNOT12_Id3, cnotWireOp_ket (by decide : (0 : Fin 3) ≠ 1), bitFlip3_1, map_sub,
      map_mul, fa3_0_ket, fc3_0_ket, fa3_1_ket, fc3_1_ket]

theorem qraEndAlgEquiv_qraId1_CNOT23 :
    qraEndAlgEquiv 3 qraId1_CNOT23 = cnotWireOp 1 2 := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    simp [qraId1_CNOT23, cnotWireOp_ket (by decide : (1 : Fin 3) ≠ 2), bitFlip3_2, map_sub,
      map_mul, fa3_0_ket, fc3_0_ket, fa3_1_ket, fc3_1_ket, fa3_2_ket, fc3_2_ket]

theorem qraEndAlgEquiv_qraJ3One :
    qraEndAlgEquiv 3 qraJ3One = threePlayerJ3Op true := by
  rw [qraJ3One, map_mul, map_mul, qraEndAlgEquiv_qraId1_CNOT23, qraEndAlgEquiv_qraCNOT12_Id3,
    qraEndAlgEquiv_qraH1_Id2_Id3, threePlayerJ3Op_true]; rfl

/-- Applying `qraJ3One` (`\hat{J}_3(1)`) to `qraVac 3` (`|000⟩`) prepares the three-qubit GHZ state
`(|000⟩ + |111⟩) / √2` directly in `QRA 3` (`article.tex:258`). -/
theorem qraJ3One_mul_qraVac :
    qraJ3One * qraVac 3 =
      ((Real.sqrt 2)⁻¹ : ℂ) • (qraKet 3 ![false, false, false] + qraKet 3 ![true, true, true]) := by
  have hvac : qraVac 3 = qraStateEmbed 3 (coalitionKet (∅ : Finset (Fin 3))) := by
    rw [coalitionKet_def, coalitionToBits_empty, qraStateEmbed_ket, qraKet_false]
  rw [hvac, mul_qraStateEmbed, qraEndAlgEquiv_qraJ3One, threePlayerJ3Op_true_ket000, map_smul,
    map_add, coalitionKet_def, coalitionKet_def, qraStateEmbed_ket, qraStateEmbed_ket,
    coalitionToBits_empty, coalitionToBits_univ]
  have hf : (fun _ : Fin 3 ↦ false) = ![false, false, false] := by ext k; fin_cases k <;> rfl
  have ht : (fun _ : Fin 3 ↦ true) = ![true, true, true] := by ext k; fin_cases k <;> rfl
  rw [hf, ht]

/-- Discrete three-qubit GHZ gate `\hat{J}_3(\gamma_{123})` in `QRA 3` (`article.tex:795-796`). -/
noncomputable def qraJ3 (γ₁₂₃ : Bool) : QRA 3 :=
  if γ₁₂₃ then qraJ3One else qraJ3Zero

theorem qraEndAlgEquiv_qraJ3 (γ₁₂₃ : Bool) :
    qraEndAlgEquiv 3 (qraJ3 γ₁₂₃) = threePlayerJ3Op γ₁₂₃ := by
  cases γ₁₂₃
  · simpa [qraJ3] using qraEndAlgEquiv_qraJ3Zero
  · simpa [qraJ3] using qraEndAlgEquiv_qraJ3One

/-- Exact 64-monomial GAALOP representation of the three-player parallel strategy gate
`\hat{U}_1(p_1) \otimes \hat{U}_2(p_2) \otimes \hat{U}_3(p_3)` in `QRA 3`
(`article.tex:797-814`). -/
noncomputable def qraStrategyTensor3 (p₁ p₂ p₃ : ℝ) : QRA 3 :=
  let s₁ : ℂ := Real.sin p₁
  let c₁ : ℂ := Real.cos p₁
  let s₂ : ℂ := Real.sin p₂
  let c₂ : ℂ := Real.cos p₂
  let s₃ : ℂ := Real.sin p₃
  let c₃ : ℂ := Real.cos p₃
  let f₁ := wittF 3 0
  let f₁d := wittFDag 3 0
  let f₂ := wittF 3 1
  let f₂d := wittFDag 3 1
  let f₃ := wittF 3 2
  let f₃d := wittFDag 3 2
  ((-(s₁ * s₂) • (f₁ * f₂) + (s₁ * s₂) • (f₁ * f₂d) +
      (s₁ * c₂) • (f₁ * f₂d * f₂) + (s₁ * c₂) • (f₁ * f₂ * f₂d) -
      (s₁ * s₂) • (f₁d * f₂) + (s₁ * s₂) • (f₁d * f₂d) -
      (s₁ * c₂) • (f₁d * f₂d * f₂) - (s₁ * c₂) • (f₁d * f₂ * f₂d)) +
    ((c₁ * s₂) • (f₁ * f₁d * f₂) - (c₁ * s₂) • (f₁ * f₁d * f₂d) +
      (c₁ * c₂) • (f₁ * f₁d * f₂d * f₂) + (c₁ * c₂) • (f₁ * f₁d * f₂ * f₂d) -
      (c₁ * s₂) • (f₁d * f₁ * f₂) + (c₁ * s₂) • (f₁d * f₁ * f₂d) +
      (c₁ * c₂) • (f₁d * f₁ * f₂d * f₂) + (c₁ * c₂) • (f₁d * f₁ * f₂ * f₂d))) *
      (c₃ • (f₃ * f₃d + f₃d * f₃)) +
  ((-(s₁ * s₂) • (f₁ * f₂) + (s₁ * c₂) • (f₁ * f₂d * f₂) +
      (s₁ * s₂) • (f₁d * f₂d) - (s₁ * c₂) • (f₁d * f₂ * f₂d) -
      (c₁ * s₂) • (f₁ * f₁d * f₂d) + (c₁ * c₂) • (f₁ * f₁d * f₂ * f₂d) -
      (c₁ * s₂) • (f₁d * f₁ * f₂) + (c₁ * c₂) • (f₁d * f₁ * f₂d * f₂)) +
    (-(s₁ * s₂) • (f₁ * f₂d) - (s₁ * c₂) • (f₁ * f₂ * f₂d) +
      (s₁ * s₂) • (f₁d * f₂) + (s₁ * c₂) • (f₁d * f₂d * f₂) -
      (c₁ * s₂) • (f₁ * f₁d * f₂) - (c₁ * c₂) • (f₁ * f₁d * f₂d * f₂) -
      (c₁ * s₂) • (f₁d * f₁ * f₂d) - (c₁ * c₂) • (f₁d * f₁ * f₂ * f₂d))) *
      (s₃ • (f₃ - f₃d))

private lemma vec3_0 (b₀ b₁ b₂ : Bool) : ![b₀, b₁, b₂] 0 = b₀ := rfl
private lemma vec3_1 (b₀ b₁ b₂ : Bool) : ![b₀, b₁, b₂] 1 = b₁ := rfl
private lemma vec3_2 (b₀ b₁ b₂ : Bool) : ![b₀, b₁, b₂] 2 = b₂ := rfl

/-- Under `qraEndAlgEquiv 3`, the 64-monomial element `qraStrategyTensor3 p₁ p₂ p₃` realizes
`threePlayerStrategyOp p₁ p₂ p₃` (`article.tex:797-814`). -/
theorem qraEndAlgEquiv_qraStrategyTensor3 (p₁ p₂ p₃ : ℝ) :
    qraEndAlgEquiv 3 (qraStrategyTensor3 p₁ p₂ p₃) = threePlayerStrategyOp p₁ p₂ p₃ := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
  rw [hc]; cases c 0 <;> cases c 1 <;> cases c 2 <;>
    · simp only [qraStrategyTensor3, threePlayerStrategyOp_def, LinearMap.comp_apply,
        strategyGateOp_ket_cond, bitFlip3_0, bitFlip3_1, bitFlip3_2, Bool.not_false, Bool.not_true,
        map_add, map_sub, map_neg, map_smul, map_mul, qraEndAlgEquiv_wittF, qraEndAlgEquiv_wittFDag,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        fa3_0_ket, fc3_0_ket, fa3_1_ket, fc3_1_ket, fa3_2_ket, fc3_2_ket, Bool.false_eq_true,
        ↓reduceIte, vec3_0, vec3_1, vec3_2, Bool.cond_true, Bool.cond_false,
        map_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub]
      ext k
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast; ring

/-! ### 4. Three-Player Final State and GAALOP Measurement (`article.tex:815-831`) -/

/-- Final three-player game state in the minimal left ideal `QRA 3 * I` (`article.tex:815`). -/
noncomputable def qraThreePlayerFinal (γ₁₂₃ : Bool) (γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ : ℝ) : QRA 3 :=
  qraStrategyTensor3 p₁ p₂ p₃ * qraJ3 γ₁₂₃ * qraJ2 γ₁₂ γ₁₃ γ₂₃ * qraVac 3

/-- `qraThreePlayerFinal` equals `qraStateEmbed 3 (threePlayerFinalState ...)`. -/
theorem qraThreePlayerFinal_eq_qraStateEmbed (γ₁₂₃ : Bool) (γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ : ℝ) :
    qraThreePlayerFinal γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ =
      qraStateEmbed 3 (threePlayerFinalState γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃) := by
  have hvac : qraVac 3 = qraStateEmbed 3 (coalitionKet (∅ : Finset (Fin 3))) := by
    rw [coalitionKet_def, coalitionToBits_empty, qraStateEmbed_ket, qraKet_false]
  rw [qraThreePlayerFinal, mul_assoc, mul_assoc, hvac, mul_qraStateEmbed, qraEndAlgEquiv_qraJ2,
    mul_qraStateEmbed, qraEndAlgEquiv_qraJ3, mul_qraStateEmbed,
    qraEndAlgEquiv_qraStrategyTensor3, threePlayerFinalState_def]

/-- General GAALOP Born-rule probability extraction in the three-player quantum cooperative game:
for every coalition `S : Finset (Fin 3)`, `8 * qraBladeNormSq 3 (qraBra 3 (coalitionToBits S) *
qraThreePlayerFinal ...)` equals `coalitionProb (threePlayerFinalState ...) S`
(`article.tex:816-831`). -/
theorem gaalop_threePlayer_prob (γ₁₂₃ : Bool) (γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃ : ℝ)
    (S : Finset (Fin 3)) :
    8 * qraBladeNormSq 3
        (qraBra 3 (coalitionToBits S) * qraThreePlayerFinal γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃) =
      coalitionProb (threePlayerFinalState γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃) S := by
  rw [qraThreePlayerFinal_eq_qraStateEmbed, coalitionProb_def, coalitionKet_def]
  have hb := qra_born_rule 3 (coalitionToBits S)
    (threePlayerFinalState γ₁₂₃ γ₁₂ γ₁₃ γ₂₃ p₁ p₂ p₃)
  rw [show (2 : ℝ) ^ 3 = 8 by norm_num] at hb
  simpa only [mul_qraStateEmbed] using hb

/-- Exact verification that `qraBra 3 (coalitionToBits S)` reproduces all 8 GAALOP measurement bras
`ket000`, `ket000*f1`, `ket000*f2`, `ket000*f3`, `ket000*f2*f1`, `ket000*f3*f1`, `ket000*f3*f2`,
and `ket000*f3*f2*f1` (`article.tex:816-831`). -/
theorem qraBra_three_coalitions :
    qraBra 3 (coalitionToBits (∅ : Finset (Fin 3))) = qraVac 3 ∧
      qraBra 3 (coalitionToBits ({0} : Finset (Fin 3))) = qraVac 3 * wittF 3 0 ∧
      qraBra 3 (coalitionToBits ({1} : Finset (Fin 3))) = qraVac 3 * wittF 3 1 ∧
      qraBra 3 (coalitionToBits ({2} : Finset (Fin 3))) = qraVac 3 * wittF 3 2 ∧
      qraBra 3 (coalitionToBits ({0, 1} : Finset (Fin 3))) = qraVac 3 * wittF 3 1 * wittF 3 0 ∧
      qraBra 3 (coalitionToBits ({0, 2} : Finset (Fin 3))) = qraVac 3 * wittF 3 2 * wittF 3 0 ∧
      qraBra 3 (coalitionToBits ({1, 2} : Finset (Fin 3))) = qraVac 3 * wittF 3 2 * wittF 3 1 ∧
      qraBra 3 (coalitionToBits (Finset.univ : Finset (Fin 3))) =
        qraVac 3 * wittF 3 2 * wittF 3 1 * wittF 3 0 := by
  refine ⟨by rw [coalitionToBits_empty, qraBra_false], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show coalitionToBits ({0} : Finset (Fin 3)) = ![true, false, false] by
      ext k; fin_cases k <;> simp, qraBra_three]; simp
  · rw [show coalitionToBits ({1} : Finset (Fin 3)) = ![false, true, false] by
      ext k; fin_cases k <;> simp, qraBra_three]; simp
  · rw [show coalitionToBits ({2} : Finset (Fin 3)) = ![false, false, true] by
      ext k; fin_cases k <;> simp, qraBra_three]; simp
  · rw [show coalitionToBits ({0, 1} : Finset (Fin 3)) = ![true, true, false] by
      ext k; fin_cases k <;> simp, qraBra_three]; simp
  · rw [show coalitionToBits ({0, 2} : Finset (Fin 3)) = ![true, false, true] by
      ext k; fin_cases k <;> simp, qraBra_three]; simp
  · rw [show coalitionToBits ({1, 2} : Finset (Fin 3)) = ![false, true, true] by
      ext k; fin_cases k <;> simp, qraBra_three]; simp
  · rw [show coalitionToBits (Finset.univ : Finset (Fin 3)) = ![true, true, true] by
      ext k; fin_cases k <;> simp, qraBra_three]; simp

end Papers.arxiv_2310_18067
