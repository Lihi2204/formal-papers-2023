module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Controlled Rotation Gates and Modular `Prepare` Architecture (Section 3.1)

This module formalizes the single-qubit rotation gates, multi-controlled gates, and modular
hierarchical state-preparation circuit architecture of Tables 1, 2, and 3 from
Section 3.1 of Luogen Xu and James K. Freericks,
*Efficient application of the factorized form of the unitary coupled-cluster ansatz for the
variational quantum eigensolver algorithm by using linear combination of unitaries*
(`arXiv:2302.08679`, `main.tex`, lines 206–279), built on
`Cslib.Quantum.Gate` and `Cslib.Quantum.Circuit` from
`CslibFrontier.Computability.Circuit.Quantum.Basic`.

## Main definitions

* `Papers.arxiv_2302_08679.gateRX`, `gateRY`: single-qubit rotation gates `e^(-i θ X)` and
  `e^(-i θ Y)` in `Cslib.Quantum.Gate 1`.
* `Papers.arxiv_2302_08679.multiCtrlGate`: `(k + 1)`-qubit multi-controlled gate applying
  `U : Cslib.Quantum.Gate 1` on the target wire whenever the `k` control wires match a Boolean
  pattern `ctrl : Fin k → Bool`.
* `Papers.arxiv_2302_08679.prefixTargetEmb`, `ctrlHadamardLayer`, `prepareModule`,
  `hierarchicalPreparePrefix`, `hierarchicalPrepareCircuit`: modular Table 2–3 `Prepare` circuit.

## Main results

* `Papers.arxiv_2302_08679.eval_place_multiCtrlGate`, `eval_place_single`: exact evaluation of
  placed multi-controlled and single-qubit gates.
* `Papers.arxiv_2302_08679.eval_ctrlHadamardLayer`: exact uniform fan-out of a controlled
  Hadamard layer on zero-initialized trailing qubits.
* `Papers.arxiv_2302_08679.hierarchicalPrepareCircuit_run_zero`: exact closed-form amplitudes
  of all `2^m` computational basis states produced by `hierarchicalPrepareCircuit` on `|0⋯0⟩`.
-/

public section

namespace Papers.arxiv_2302_08679

open Matrix Cslib.Quantum

/-! ### 1. Rotation gates and multi-controlled single-qubit gates -/

/-- Single-qubit `X`-rotation gate `e^(-i θ X) = [[cos θ, -i sin θ], [-i sin θ, cos θ]]`
in `Cslib.Quantum.Gate 1`, mapping `|0⟩ ↦ cos θ |0⟩ - i sin θ |1⟩`. -/
noncomputable def gateRX (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (Real.cos θ : ℂ) else -Complex.I * (Real.sin θ : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (Real.cos θ : ℂ) else -Complex.I * (Real.sin θ : ℂ)) *
        star (if x 0 = z 0 then (Real.cos θ : ℂ) else -Complex.I * (Real.sin θ : ℂ))) =
        ∑ b : Bool,
        (if y 0 = b then (Real.cos θ : ℂ) else -Complex.I * (Real.sin θ : ℂ)) *
        star (if x 0 = b then (Real.cos θ : ℂ) else -Complex.I * (Real.sin θ : ℂ)) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ => rfl
    change (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (Real.cos θ : ℂ) else -Complex.I * (Real.sin θ : ℂ)) *
        star (if x 0 = z 0 then (Real.cos θ : ℂ) else -Complex.I * (Real.sin θ : ℂ))) = _
    rw [hsum, Fintype.sum_bool]
    have hyx : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hyx rfl rfl]
    have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    cases y 0 <;> cases x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, star_mul', star_neg,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg]
      linear_combination hsc - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_mul', star_neg,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg]; ring
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_mul', star_neg,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg]; ring
    · simp only [Bool.true_eq_false, ↓reduceIte, star_mul', star_neg,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg]
      linear_combination hsc - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq⟩

/-- Single-qubit `Y`-rotation gate `e^(-i θ Y) = [[cos θ, -sin θ], [sin θ, cos θ]]`
in `Cslib.Quantum.Gate 1`, mapping `|0⟩ ↦ cos θ |0⟩ + sin θ |1⟩`. -/
noncomputable def gateRY (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (Real.cos θ : ℂ)
      else if y 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (Real.cos θ : ℂ)
         else if y 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ)) *
        star (if x 0 = z 0 then (Real.cos θ : ℂ)
         else if x 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ))) =
        ∑ b : Bool,
        (if y 0 = b then (Real.cos θ : ℂ)
         else if y 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ)) *
        star (if x 0 = b then (Real.cos θ : ℂ)
         else if x 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ)) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ => rfl
    change (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (Real.cos θ : ℂ)
         else if y 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ)) *
        star (if x 0 = z 0 then (Real.cos θ : ℂ)
         else if x 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ))) = _
    rw [hsum, Fintype.sum_bool]
    have hyx : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hyx rfl rfl]
    have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    cases y 0 <;> cases x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, star_neg, Complex.star_def,
        Complex.conj_ofReal]
      linear_combination hsc
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Complex.star_def,
        Complex.conj_ofReal]
      ring
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_neg, Complex.star_def,
        Complex.conj_ofReal]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte, Complex.star_def,
        Complex.conj_ofReal]
      linear_combination hsc⟩

/-- Entry formula for `gateRX`. -/
theorem gateRX_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRX θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos θ : ℂ) else -Complex.I * (Real.sin θ : ℂ) := by rfl

/-- Entry formula for `gateRY`. -/
theorem gateRY_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos θ : ℂ)
      else if y 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ) := by rfl

/-- Multi-controlled single-qubit gate in `Cslib.Quantum.Gate (k + 1)`: applies `U` to wire
`Fin.last k` when control wires `0, …, k - 1` match `ctrl : Fin k → Bool`, and acts as identity
otherwise. -/
noncomputable def multiCtrlGate (k : ℕ) (ctrl : Fin k → Bool) (U : Gate 1) : Gate (k + 1) :=
  ⟨Matrix.of fun y x ↦
      if ∀ i : Fin k, y i.castSucc = x i.castSucc then
        if ∀ i : Fin k, x i.castSucc = ctrl i then
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y (Fin.last k))
            (fun _ ↦ x (Fin.last k))
        else if y (Fin.last k) = x (Fin.last k) then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        star (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    have hunit (a c : Bool) :
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) (fun _ ↦ true) *
          star ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ true)) +
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) (fun _ ↦ false) *
          star ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ false)) =
          if a = c then 1 else 0 := by
      have h1 := congrFun (congrFun hU (fun _ ↦ a)) (fun _ ↦ c)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [Matrix.star_apply] at h1
      have heq1 : ((fun _ : Fin 1 ↦ a) = fun _ ↦ c) ↔ a = c :=
        ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
      have hsum1 : (∑ z : Fin 1 → Bool,
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) z *
          star ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) z)) =
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) (fun _ ↦ true) *
            star ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ true)) +
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) (fun _ ↦ false) *
            star ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ false)) := by
        rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm
          (fun b => (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) (fun _ ↦ b) *
            star ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ b)))
          _ (fun _ => rfl), Fintype.sum_bool]
      rw [← hsum1]
      exact h1.trans (if_congr heq1 rfl rfl)
    let splitLast : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun z ↦ (fun i ↦ z i.castSucc, z (Fin.last k))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun z => by
          funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp
          · simp
        right_inv := fun ⟨v, b⟩ => by
          ext i
          · simp
          · simp }
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hsum : (∑ z : Fin (k + 1) → Bool,
        (if ∀ i : Fin k, y i.castSucc = z i.castSucc then
          if ∀ i : Fin k, z i.castSucc = ctrl i then
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y (Fin.last k))
              (fun _ ↦ z (Fin.last k))
          else if y (Fin.last k) = z (Fin.last k) then 1 else 0
        else 0) *
        star (if ∀ i : Fin k, x i.castSucc = z i.castSucc then
          if ∀ i : Fin k, z i.castSucc = ctrl i then
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x (Fin.last k))
              (fun _ ↦ z (Fin.last k))
          else if x (Fin.last k) = z (Fin.last k) then 1 else 0
        else 0)) =
        ∑ p : (Fin k → Bool) × Bool,
        (if (fun i ↦ y i.castSucc) = p.1 then
          if p.1 = ctrl then
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y (Fin.last k)) (fun _ ↦ p.2)
          else if y (Fin.last k) = p.2 then 1 else 0
        else 0) *
        star (if (fun i ↦ x i.castSucc) = p.1 then
          if p.1 = ctrl then
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x (Fin.last k)) (fun _ ↦ p.2)
          else if x (Fin.last k) = p.2 then 1 else 0
        else 0) :=
      Fintype.sum_equiv splitLast _ _ fun z => by
        simp [splitLast, funext_iff]
    change (∑ z : Fin (k + 1) → Bool, _) = _
    rw [hsum, Fintype.sum_prod_type]
    have hyx_iff : (y = x) ↔ (fun i : Fin k ↦ y i.castSucc) = (fun i ↦ x i.castSucc) ∧
        y (Fin.last k) = x (Fin.last k) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext j
        refine Fin.lastCases h2 (fun i => congrFun h1 i) j
    rw [if_congr hyx_iff rfl rfl]
    rw [Finset.sum_eq_single (fun i : Fin k ↦ y i.castSucc)]
    · dsimp only
      by_cases hpre : (fun i : Fin k ↦ y i.castSucc) = (fun i : Fin k ↦ x i.castSucc)
      · simp only [hpre, ↓reduceIte, true_and]
        by_cases hctrl : (fun i : Fin k ↦ x i.castSucc) = ctrl
        · simp only [hctrl, ↓reduceIte, Fintype.sum_bool]
          exact hunit (y (Fin.last k)) (x (Fin.last k))
        · simp only [hctrl, ↓reduceIte, Fintype.sum_bool]
          cases y (Fin.last k) <;> cases x (Fin.last k) <;> simp
      · have hne : (fun i : Fin k ↦ x i.castSucc) ≠ (fun i : Fin k ↦ y i.castSucc) := Ne.symm hpre
        simp [hpre, hne]
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Entry formula for `multiCtrlGate`. -/
theorem multiCtrlGate_apply (k : ℕ) (ctrl : Fin k → Bool) (U : Gate 1)
    (y x : Fin (k + 1) → Bool) :
    (multiCtrlGate k ctrl U : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ) y x =
      if ∀ i : Fin k, y i.castSucc = x i.castSucc then
        if ∀ i : Fin k, x i.castSucc = ctrl i then
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y (Fin.last k))
            (fun _ ↦ x (Fin.last k))
        else if y (Fin.last k) = x (Fin.last k) then 1 else 0
      else 0 := by rfl

/-- Action of a placed `multiCtrlGate` on an arbitrary `m`-qubit state `ψ`: when the control wires
match `ctrl`, it applies `U` to the target wire `w (Fin.last k)`; otherwise it leaves the amplitude
unchanged. -/
theorem eval_place_multiCtrlGate {m k : ℕ} (ctrl : Fin k → Bool) (U : Gate 1)
    (w : Fin (k + 1) ↪ Fin m) (ψ : Qubits m) (y : Fin m → Bool) :
    ((PlacedGate.mk (k + 1) (multiCtrlGate k ctrl U) w).eval ψ).ofLp y =
      if ∀ i : Fin k, y (w i.castSucc) = ctrl i then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y (w (Fin.last k))) (fun _ ↦ false) *
          ψ.ofLp (Function.update y (w (Fin.last k)) false) +
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y (w (Fin.last k))) (fun _ ↦ true) *
          ψ.ofLp (Function.update y (w (Fin.last k)) true)
      else ψ.ofLp y := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply, multiCtrlGate_apply, Function.comp_apply]
  let t := w (Fin.last k)
  have hagree (x : Fin m → Bool) :
      ((∀ j : Fin m, (¬∃ r : Fin (k + 1), w r = j) → y j = x j) ∧
        (∀ i : Fin k, y (w i.castSucc) = x (w i.castSucc))) ↔
      (x = Function.update y t false ∨ x = Function.update y t true) := by
    constructor
    · rintro ⟨hoff, hctrl⟩
      cases hxt : x t
      · left
        funext j
        by_cases hjt : j = t
        · subst hjt; simp [hxt]
        · rw [Function.update_of_ne hjt]
          by_cases hex : ∃ r : Fin (k + 1), w r = j
          · obtain ⟨r, rfl⟩ := hex
            refine Fin.lastCases (fun h => absurd rfl h) (fun i _ => (hctrl i).symm) r hjt
          · exact (hoff j hex).symm
      · right
        funext j
        by_cases hjt : j = t
        · subst hjt; simp [hxt]
        · rw [Function.update_of_ne hjt]
          by_cases hex : ∃ r : Fin (k + 1), w r = j
          · obtain ⟨r, rfl⟩ := hex
            refine Fin.lastCases (fun h => absurd rfl h) (fun i _ => (hctrl i).symm) r hjt
          · exact (hoff j hex).symm
    · rintro (rfl | rfl)
      · refine ⟨fun j hj => ?_, fun i => ?_⟩
        · have hjt : j ≠ t := fun h => hj ⟨Fin.last k, h.symm⟩
          rw [Function.update_of_ne hjt]
        · have hne : w i.castSucc ≠ t := fun h =>
            Fin.castSucc_ne_last i (w.injective h)
          rw [Function.update_of_ne hne]
      · refine ⟨fun j hj => ?_, fun i => ?_⟩
        · have hjt : j ≠ t := fun h => hj ⟨Fin.last k, h.symm⟩
          rw [Function.update_of_ne hjt]
        · have hne : w i.castSucc ≠ t := fun h =>
            Fin.castSucc_ne_last i (w.injective h)
          rw [Function.update_of_ne hne]
  have hne_ft : Function.update y t false ≠ Function.update y t true := fun h => by
    have := congrFun h t; simp at this
  have hsum_pair : ∀ f : (Fin m → Bool) → ℂ,
      (∀ x, x ≠ Function.update y t false → x ≠ Function.update y t true → f x = 0) →
      ∑ x : Fin m → Bool, f x = f (Function.update y t false) + f (Function.update y t true) := by
    intro f hf
    rw [← Finset.sum_subset (s₁ := {Function.update y t false, Function.update y t true})
      (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne_ft]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2
  rw [hsum_pair]
  · have hwf (i : Fin k) : Function.update y t false (w i.castSucc) = y (w i.castSucc) := by
      rw [Function.update_of_ne (fun h => Fin.castSucc_ne_last i (w.injective h))]
    have hwt (i : Fin k) : Function.update y t true (w i.castSucc) = y (w i.castSucc) := by
      rw [Function.update_of_ne (fun h => Fin.castSucc_ne_last i (w.injective h))]
    have h1 := (hagree (Function.update y t false)).mpr (Or.inl rfl)
    have h2 := (hagree (Function.update y t true)).mpr (Or.inr rfl)
    have htf : Function.update y t false (w (Fin.last k)) = false := Function.update_self t false y
    have htt : Function.update y t true (w (Fin.last k)) = true := Function.update_self t true y
    rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left h2.1, ite_eq_left h2.2]
    simp only [hwf, hwt, htf, htt]
    by_cases hctrl : ∀ i : Fin k, y (w i.castSucc) = ctrl i
    · rw [ite_eq_left hctrl, ite_eq_left hctrl, ite_eq_left hctrl]
    · rw [ite_eq_right hctrl, ite_eq_right hctrl, ite_eq_right hctrl]
      cases hy : y (w (Fin.last k))
      · have hupd : Function.update y t false = y := by
          change Function.update y (w (Fin.last k)) false = y
          rw [← hy]; exact Function.update_eq_self _ _
        simp [hupd]
      · have hupd : Function.update y t true = y := by
          change Function.update y (w (Fin.last k)) true = y
          rw [← hy]; exact Function.update_eq_self _ _
        simp [hupd]
  · intro x hx1 hx2
    have hnot : ¬((∀ j : Fin m, (¬∃ r : Fin (k + 1), w r = j) → y j = x j) ∧
        (∀ i : Fin k, y (w i.castSucc) = x (w i.castSucc))) := by
      rw [hagree x]; push Not; exact ⟨hx1, hx2⟩
    by_cases h1 : ∀ j : Fin m, (¬∃ r : Fin (k + 1), w r = j) → y j = x j
    · have h2 : ¬∀ i : Fin k, y (w i.castSucc) = x (w i.castSucc) := fun h2 => hnot ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_right h2, zero_mul]
    · rw [ite_eq_right h1, zero_mul]

/-- Action of a placed single-qubit gate `U : Gate 1` on wire `w₀ : Fin m`. -/
theorem eval_place_single {m : ℕ} (U : Gate 1) (w₀ : Fin m) (ψ : Qubits m) (y : Fin m → Bool) :
    ((PlacedGate.mk 1 U ⟨fun _ ↦ w₀, fun a b _ => Fin.ext (by omega)⟩).eval ψ).ofLp y =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y w₀) (fun _ ↦ false) *
        ψ.ofLp (Function.update y w₀ false) +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y w₀) (fun _ ↦ true) *
        ψ.ofLp (Function.update y w₀ true) := by
  have h := eval_place_multiCtrlGate (k := 0) (fun i => Fin.elim0 i) U
    ⟨fun _ ↦ w₀, fun a b _ => Fin.ext (by omega)⟩ ψ y
  have hgate : multiCtrlGate 0 (fun i => Fin.elim0 i) U = U := by
    apply Subtype.ext; ext a b
    simp only [multiCtrlGate_apply, IsEmpty.forall_iff, ↓reduceIte]
    have ha : (fun _ : Fin 1 ↦ a (Fin.last 0)) = a := funext fun i => by rw [Fin.eq_zero i]; rfl
    have hb : (fun _ : Fin 1 ↦ b (Fin.last 0)) = b := funext fun i => by rw [Fin.eq_zero i]; rfl
    rw [ha, hb]
  rw [hgate] at h
  simp only [IsEmpty.forall_iff, ↓reduceIte] at h
  exact h

/-! ### 2. Table 2–3 hierarchical `Prepare` circuit architecture -/

/-- Wire embedding `(0, 1, …, k - 1, t) ↪ Fin m` for `k ≤ t.val < m`. -/
def prefixTargetEmb {m : ℕ} (k : ℕ) (t : Fin m) (ht : k ≤ t.val) : Fin (k + 1) ↪ Fin m where
  toFun i := if h : i.val < k then ⟨i.val, by omega⟩ else t
  inj' a b hab := by
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab; exact Fin.ext hab
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val hab; simp at this; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val hab; simp at this; omega
    · exact Fin.ext (by omega)

/-- `prefixTargetEmb` maps control index `i.castSucc` (`i : Fin k`) to wire `i`. -/
theorem prefixTargetEmb_castSucc {m k : ℕ} (t : Fin m) (ht : k ≤ t.val) (i : Fin k) :
    prefixTargetEmb k t ht i.castSucc = ⟨i.val, by omega⟩ := by
  change (if h : i.castSucc.val < k then ⟨i.castSucc.val, by omega⟩ else t) = _
  rw [dite_eq_left (by simp [i.isLt])]
  rfl

/-- `prefixTargetEmb` maps the target index `Fin.last k` to wire `t`. -/
theorem prefixTargetEmb_last {m k : ℕ} (t : Fin m) (ht : k ≤ t.val) :
    prefixTargetEmb k t ht (Fin.last k) = t := by
  change (if h : (Fin.last k).val < k then ⟨(Fin.last k).val, by omega⟩ else t) = t
  rw [dite_eq_right (by simp)]

/-- Controlled multi-target Hadamard layer applying `multiCtrlGate k ctrl Gate.hadamard`
to targets `k, k + 1, …, m - 1` (left half of Table 2). -/
noncomputable def ctrlHadamardLayer (m k : ℕ) (hk : k ≤ m) (ctrl : Fin k → Bool) : Circuit m :=
  List.ofFn fun i : Fin (m - k) ↦
    PlacedGate.mk (k + 1) (multiCtrlGate k ctrl Gate.hadamard)
      (prefixTargetEmb k ⟨k + i.val, by omega⟩ (Nat.le_add_right k i.val))

/-- Single Table 2 module `ℳ(|q⟩_{k+2})` (`\label{table:module}`, `main.tex:249–260`) on an
`m`-qubit ancilla bank for `k + 1 < m`: applies multi-controlled Hadamards on wires
`k + 1, …, m - 1` conditioned on `0⋯01` on wires `0, …, k`, followed by `R_Y(θ)` on wire `k + 1`
anti-controlled on `0⋯0` on wires `0, …, k`. -/
noncomputable def prepareModule (m k : ℕ) (hk : k + 1 < m) (θ : ℝ) : Circuit m :=
  ctrlHadamardLayer m (k + 1) (by omega) (fun i ↦ decide (i.val = k)) ++
  [PlacedGate.mk (k + 2) (multiCtrlGate (k + 1) (fun _ ↦ false) (gateRY θ))
    (prefixTargetEmb (k + 1) ⟨k + 1, hk⟩ le_rfl)]

/-- Prefix of the Table 3 hierarchical `Prepare` circuit (`\label{table:generalwithmodules}`,
`main.tex:266–277`) through its first `r` modules (`0 ≤ r ≤ m - 1`). -/
noncomputable def hierarchicalPreparePrefix (m : ℕ) (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) : (r : ℕ) → r ≤ m - 1 → Circuit m
  | 0, _ =>
    [PlacedGate.mk 1 (if rxInit then gateRX θ₁ else gateRY θ₁)
      ⟨fun _ ↦ ⟨0, hm⟩, fun a b _ => Fin.ext (by omega)⟩]
  | r + 1, hr =>
    hierarchicalPreparePrefix m hm rxInit θ₁ θs r (by omega) ++
      prepareModule m r (by omega) (θs ⟨r, by omega⟩)

/-- Full `m`-qubit hierarchical `Prepare` circuit of Tables 1 and 3. -/
noncomputable def hierarchicalPrepareCircuit (m : ℕ) (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) : Circuit m :=
  hierarchicalPreparePrefix m hm rxInit θ₁ θs (m - 1) le_rfl

/-- List representation of `ctrlHadamardLayer`. -/
theorem ctrlHadamardLayer_eq_ofFn (m k : ℕ) (hk : k ≤ m) (ctrl : Fin k → Bool) :
    ctrlHadamardLayer m k hk ctrl =
      List.ofFn fun i : Fin (m - k) ↦
        PlacedGate.mk (k + 1) (multiCtrlGate k ctrl Gate.hadamard)
          (prefixTargetEmb k ⟨k + i.val, by omega⟩ (Nat.le_add_right k i.val)) := by rfl

/-- Decomposition of `prepareModule` into its controlled Hadamard layer and controlled `R_Y`. -/
theorem prepareModule_eq_append (m k : ℕ) (hk : k + 1 < m) (θ : ℝ) :
    prepareModule m k hk θ =
      ctrlHadamardLayer m (k + 1) (by omega) (fun i ↦ decide (i.val = k)) ++
      [PlacedGate.mk (k + 2) (multiCtrlGate (k + 1) (fun _ ↦ false) (gateRY θ))
        (prefixTargetEmb (k + 1) ⟨k + 1, hk⟩ le_rfl)] := by rfl

/-- Base step `r = 0` of `hierarchicalPreparePrefix`. -/
theorem hierarchicalPreparePrefix_zero (m : ℕ) (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) :
    hierarchicalPreparePrefix m hm rxInit θ₁ θs 0 (Nat.zero_le _) =
      [PlacedGate.mk 1 (if rxInit then gateRX θ₁ else gateRY θ₁)
        ⟨fun _ ↦ ⟨0, hm⟩, fun a b _ => Fin.ext (by omega)⟩] := by rfl

/-- Inductive step `r + 1` of `hierarchicalPreparePrefix`. -/
theorem hierarchicalPreparePrefix_succ (m : ℕ) (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) (r : ℕ) (hr : r + 1 ≤ m - 1) :
    hierarchicalPreparePrefix m hm rxInit θ₁ θs (r + 1) hr =
      hierarchicalPreparePrefix m hm rxInit θ₁ θs r (by omega) ++
        prepareModule m r (by omega) (θs ⟨r, by omega⟩) := by rfl

/-- `hierarchicalPrepareCircuit` equals the full `m - 1`-module prefix. -/
theorem hierarchicalPrepareCircuit_eq_prefix (m : ℕ) (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) :
    hierarchicalPrepareCircuit m hm rxInit θ₁ θs =
      hierarchicalPreparePrefix m hm rxInit θ₁ θs (m - 1) le_rfl := by rfl

/-- Exact action of `ctrlHadamardLayer` on any state supported on `y_t = false` (`t ≥ k`) inside
the control sector `ctrl`. -/
theorem eval_ctrlHadamardLayer {m k : ℕ} (hk : k ≤ m) (ctrl : Fin k → Bool)
    (ψ : Qubits m)
    (hsupp : ∀ y : Fin m → Bool, (∀ i : Fin k, y ⟨i.val, by omega⟩ = ctrl i) →
      (∃ t : Fin m, k ≤ t.val ∧ y t = true) → ψ.ofLp y = 0)
    (y : Fin m → Bool) :
    (Circuit.eval (ctrlHadamardLayer m k hk ctrl) ψ).ofLp y =
      if ∀ i : Fin k, y ⟨i.val, by omega⟩ = ctrl i then
        ((((Real.sqrt 2)⁻¹ : ℝ) ^ (m - k) : ℝ) : ℂ) *
          ψ.ofLp (fun j ↦ if j.val < k then y j else false)
      else ψ.ofLp y := by
  have haux : ∀ (d : ℕ) (hd : d ≤ m - k) (y : Fin m → Bool),
      (Circuit.eval (List.ofFn fun i : Fin d ↦
          PlacedGate.mk (k + 1) (multiCtrlGate k ctrl Gate.hadamard)
            (prefixTargetEmb k ⟨k + i.val, by omega⟩ (Nat.le_add_right k i.val))) ψ).ofLp y =
        if ∀ i : Fin k, y ⟨i.val, by omega⟩ = ctrl i then
          if ∀ t : Fin m, k + d ≤ t.val → y t = false then
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ d : ℝ) : ℂ) *
              ψ.ofLp (fun j ↦ if j.val < k then y j else false)
          else 0
        else ψ.ofLp y := by
    intro d
    induction d with
    | zero =>
      intro _ y
      simp only [List.ofFn_zero, Circuit.eval_nil, pow_zero, Complex.ofReal_one, one_mul, add_zero]
      by_cases hctrl : ∀ i : Fin k, y ⟨i.val, by omega⟩ = ctrl i
      · rw [ite_eq_left hctrl]
        by_cases htail : ∀ t : Fin m, k ≤ t.val → y t = false
        · rw [ite_eq_left htail]
          exact congrArg ψ.ofLp (funext fun j => by
            by_cases hjk : j.val < k
            · simp [hjk]
            · simp [hjk, htail j (by omega)])
        · rw [ite_eq_right htail]
          apply hsupp y hctrl
          push Not at htail
          obtain ⟨t, ht1, ht2⟩ := htail
          exact ⟨t, ht1, by cases hy : y t <;> simp_all⟩
      · rw [ite_eq_right hctrl]
    | succ d ih =>
      intro hd y
      have hsplit : (List.ofFn fun i : Fin (d + 1) ↦
          PlacedGate.mk (k + 1) (multiCtrlGate k ctrl Gate.hadamard)
            (prefixTargetEmb (m := m) k ⟨k + i.val, by omega⟩ (Nat.le_add_right k i.val))) =
          (List.ofFn fun i : Fin d ↦
            PlacedGate.mk (k + 1) (multiCtrlGate k ctrl Gate.hadamard)
              (prefixTargetEmb (m := m) k ⟨k + i.val, by omega⟩ (Nat.le_add_right k i.val))) ++
          [PlacedGate.mk (k + 1) (multiCtrlGate k ctrl Gate.hadamard)
            (prefixTargetEmb (m := m) k ⟨k + d, by omega⟩ (Nat.le_add_right k d))] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hsplit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
        eval_place_multiCtrlGate]
      simp only [prefixTargetEmb_castSucc, prefixTargetEmb_last]
      by_cases hctrl : ∀ i : Fin k, y ⟨i.val, by omega⟩ = ctrl i
      · rw [ite_eq_left hctrl, ite_eq_left hctrl]
        rw [ih (by omega), ih (by omega)]
        have hctrl_upd (b : Bool) (i : Fin k) :
            Function.update y ⟨k + d, by omega⟩ b ⟨i.val, by omega⟩ = ctrl i := by
          rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega)]
          exact hctrl i
        rw [ite_eq_left (hctrl_upd false), ite_eq_left (hctrl_upd true)]
        have htrue_fail : ¬∀ t : Fin m, k + d ≤ t.val →
            Function.update y ⟨k + d, by omega⟩ true t = false := by
          intro h
          have := h ⟨k + d, by omega⟩ le_rfl
          simp at this
        rw [ite_eq_right htrue_fail, mul_zero, add_zero]
        have hiff : (∀ t : Fin m, k + d ≤ t.val →
            Function.update y ⟨k + d, by omega⟩ false t = false) ↔
            (∀ t : Fin m, k + (d + 1) ≤ t.val → y t = false) := by
          constructor
          · intro h t ht
            have hne : t ≠ ⟨k + d, by omega⟩ := fun heq => by
              have hv := congrArg Fin.val heq; simp at hv; omega
            have := h t (by omega)
            rwa [Function.update_of_ne hne] at this
          · intro h t ht
            by_cases heq : t = ⟨k + d, by omega⟩
            · rw [heq]; simp
            · rw [Function.update_of_ne heq]
              exact h t (by have : t.val ≠ k + d := fun hv => heq (Fin.ext hv); omega)
        by_cases htail : ∀ t : Fin m, k + (d + 1) ≤ t.val → y t = false
        · rw [ite_eq_left (hiff.mpr htail), ite_eq_left htail, Gate.hadamard_apply]
          have hzero : (fun j : Fin m ↦
              if j.val < k then Function.update y ⟨k + d, by omega⟩ false j else false) =
              fun j : Fin m ↦ if j.val < k then y j else false := by
            funext j
            by_cases hjk : j.val < k
            · rw [ite_eq_left hjk, ite_eq_left hjk,
                Function.update_of_ne (by intro h; subst h; simp at hjk)]
            · simp [hjk]
          rw [hzero]
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul, pow_succ,
            Complex.ofReal_mul]
          ring
        · rw [ite_eq_right (fun h => htail (hiff.mp h)), ite_eq_right htail, mul_zero]
      · rw [ite_eq_right hctrl, ite_eq_right hctrl, ih (by omega), ite_eq_right hctrl]
  have h := haux (m - k) le_rfl y
  have hall : ∀ t : Fin m, k + (m - k) ≤ t.val → y t = false := fun t ht => by omega
  rw [ctrlHadamardLayer, h, ite_eq_left hall]

private noncomputable def prepareStageAmp (m : ℕ) (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) (r : ℕ) (y : Fin m → Bool) : ℂ :=
  let s₀ : ℂ := if rxInit then -Complex.I * (Real.sin θ₁ : ℂ) else (Real.sin θ₁ : ℂ)
  if y = (fun _ ↦ false) then
    (Real.cos θ₁ : ℂ) *
      ∏ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < r), (Real.cos (θs j) : ℂ)
  else if y ⟨0, hm⟩ = true then
    if r = 0 then
      if ∀ t : Fin m, 1 ≤ t.val → y t = false then s₀ else 0
    else s₀ * ((((Real.sqrt 2)⁻¹ : ℝ) ^ (m - 1) : ℝ) : ℂ)
  else
    ∑ k : Fin (m - 1),
      if (∀ j : Fin (m - 1), j < k → y ⟨j.val + 1, by omega⟩ = false) ∧
          y ⟨k.val + 1, by omega⟩ = true then
        if k.val + 1 < r then
          (Real.cos θ₁ : ℂ) *
            (∏ j ∈ Finset.univ.filter (· < k), (Real.cos (θs j) : ℂ)) *
            (Real.sin (θs k) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ (m - 2 - k.val) : ℝ) : ℂ)
        else if k.val + 1 = r then
          if ∀ t : Fin m, r + 1 ≤ t.val → y t = false then
            (Real.cos θ₁ : ℂ) *
              (∏ j ∈ Finset.univ.filter (· < k), (Real.cos (θs j) : ℂ)) *
              (Real.sin (θs k) : ℂ)
          else 0
        else 0
      else 0

private theorem prepareStageAmp_supp {m : ℕ} (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) {r : ℕ} (hr : r + 1 ≤ m - 1) (z : Fin m → Bool)
    (hctrl : ∀ i : Fin (r + 1), z ⟨i.val, by omega⟩ = decide (i.val = r))
    (ht : ∃ t : Fin m, r + 1 ≤ t.val ∧ z t = true) :
    prepareStageAmp m hm rxInit θ₁ θs r z = 0 := by
  obtain ⟨t, ht1, ht2⟩ := ht
  unfold prepareStageAmp
  have hzne : z ≠ fun _ ↦ false := fun h => by have := congrFun h t; simp [ht2] at this
  rw [ite_eq_right hzne]
  by_cases hr0 : r = 0
  · subst hr0
    have hz0 : z ⟨0, hm⟩ = true := by simpa using hctrl ⟨0, by omega⟩
    rw [ite_eq_left hz0, ite_eq_left rfl, ite_eq_right]
    intro hall; have := hall t ht1; simp [ht2] at this
  · have hz0 : z ⟨0, hm⟩ = false := by
      have := hctrl ⟨0, by omega⟩; simpa [Ne.symm hr0] using this
    rw [ite_eq_right (by rw [hz0]; decide)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (∀ j : Fin (m - 1), j < k → z ⟨j.val + 1, by omega⟩ = false) ∧
        z ⟨k.val + 1, by omega⟩ = true
    · rw [ite_eq_left hk]
      have hkr : k.val + 1 = r := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hctrl ⟨k.val + 1, by omega⟩
          have hne' : k.val + 1 ≠ r := ne_of_lt hlt
          simp only [hne', decide_false] at this
          rw [hk.2] at this; simp at this
        · have hzero := hk.1 ⟨r - 1, by omega⟩ (Fin.lt_def.mpr (by simp; omega))
          have hone := hctrl ⟨r, by omega⟩
          simp only [decide_true] at hone
          have hidx : (⟨r - 1 + 1, by omega⟩ : Fin m) = ⟨r, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hidx, hone] at hzero; simp at hzero
      have hnotlt : ¬k.val + 1 < r := by omega
      rw [ite_eq_right hnotlt, ite_eq_left hkr, ite_eq_right]
      intro hall; have := hall t ht1; simp [ht2] at this
    · rw [ite_eq_right hk]

private theorem prepareStageAmp_step_anti {m : ℕ} (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) {r : ℕ} (hr : r + 1 ≤ m - 1) (y : Fin m → Bool)
    (hanti : ∀ i : Fin (r + 1), y ⟨i.val, by omega⟩ = false) :
    (gateRY (θs ⟨r, by omega⟩) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ y ⟨r + 1, by omega⟩) (fun _ ↦ false) *
        prepareStageAmp m hm rxInit θ₁ θs r (Function.update y ⟨r + 1, by omega⟩ false) +
      (gateRY (θs ⟨r, by omega⟩) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ y ⟨r + 1, by omega⟩) (fun _ ↦ true) *
        prepareStageAmp m hm rxInit θ₁ θs r (Function.update y ⟨r + 1, by omega⟩ true) =
      prepareStageAmp m hm rxInit θ₁ θs (r + 1) y := by
  have htrue_zero : prepareStageAmp m hm rxInit θ₁ θs r
      (Function.update y ⟨r + 1, by omega⟩ true) = 0 := by
    unfold prepareStageAmp
    have hne0 : Function.update y ⟨r + 1, by omega⟩ true ≠ fun _ ↦ false := by
      intro h; have := congrFun h ⟨r + 1, by omega⟩; simp at this
    have hhead0 : Function.update y ⟨r + 1, by omega⟩ true ⟨0, hm⟩ = false := by
      rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hanti ⟨0, by omega⟩
    rw [ite_eq_right hne0, ite_eq_right (by rw [hhead0]; decide)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hlt : k.val < r
    · rw [ite_eq_right]
      rintro ⟨_, htrue⟩
      rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega)] at htrue
      have := hanti ⟨k.val + 1, by omega⟩
      rw [this] at htrue; simp at htrue
    · split_ifs <;> first | rfl | omega
  rw [htrue_zero, mul_zero, add_zero]
  have hfalse : prepareStageAmp m hm rxInit θ₁ θs r
      (Function.update y ⟨r + 1, by omega⟩ false) =
      if ∀ t : Fin m, r + 2 ≤ t.val → y t = false then
        (Real.cos θ₁ : ℂ) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < r), (Real.cos (θs j) : ℂ)
      else 0 := by
    unfold prepareStageAmp
    have hiff0 : (Function.update y ⟨r + 1, by omega⟩ false = fun _ ↦ false) ↔
        ∀ t : Fin m, r + 2 ≤ t.val → y t = false := by
      constructor
      · intro h t ht
        have hne : t ≠ ⟨r + 1, by omega⟩ := fun heq => by
          have hv := congrArg Fin.val heq; simp at hv; omega
        have := congrFun h t
        rwa [Function.update_of_ne hne] at this
      · intro h
        funext t
        by_cases ht1 : t.val < r + 1
        · rw [Function.update_of_ne (fun heq => by
            have hv := congrArg Fin.val heq; simp at hv; omega)]
          exact hanti ⟨t.val, ht1⟩
        · by_cases ht2 : t.val = r + 1
          · rw [(Fin.ext ht2 : t = ⟨r + 1, by omega⟩)]; simp
          · rw [Function.update_of_ne (fun heq => by
              have hv := congrArg Fin.val heq; simp at hv; omega)]
            exact h t (by omega)
    by_cases htail : ∀ t : Fin m, r + 2 ≤ t.val → y t = false
    · rw [ite_eq_left (hiff0.mpr htail), ite_eq_left htail]
    · rw [ite_eq_right (fun h => htail (hiff0.mp h)), ite_eq_right htail]
      have hhead0 : Function.update y ⟨r + 1, by omega⟩ false ⟨0, hm⟩ = false := by
        rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hanti ⟨0, by omega⟩
      rw [ite_eq_right (by rw [hhead0]; decide)]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hlt : k.val < r
      · rw [ite_eq_right]
        rintro ⟨_, htrue⟩
        rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega)] at htrue
        have := hanti ⟨k.val + 1, by omega⟩
        rw [this] at htrue; simp at htrue
      · split_ifs <;> first | rfl | omega
  rw [hfalse]
  unfold prepareStageAmp
  by_cases hy0 : y = fun _ ↦ false
  · subst hy0
    simp only [↓reduceIte, gateRY_apply, implies_true]
    have hfilt : (Finset.univ.filter fun j : Fin (m - 1) ↦ j.val < r + 1) =
        insert ⟨r, by omega⟩ (Finset.univ.filter fun j : Fin (m - 1) ↦ j.val < r) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.prod_insert (by simp)]
    ring
  · rw [ite_eq_right hy0]
    have hhead_ne : y ⟨0, hm⟩ ≠ true := by rw [hanti ⟨0, by omega⟩]; decide
    rw [ite_eq_right hhead_ne]
    by_cases hyr : y ⟨r + 1, by omega⟩ = true
    · rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (m - 1))]
      · have hpre : ∀ j : Fin (m - 1), j < ⟨r, by omega⟩ → y ⟨j.val + 1, by omega⟩ = false :=
          fun j hj => hanti ⟨j.val + 1, by simp [Fin.lt_def] at hj; omega⟩
        have hfilt : (Finset.univ.filter (· < (⟨r, by omega⟩ : Fin (m - 1)))) =
            Finset.univ.filter fun j : Fin (m - 1) ↦ j.val < r := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        have hlt_f : ¬(⟨r, by omega⟩ : Fin (m - 1)).val + 1 < r + 1 := by simp
        have heq_t : (⟨r, by omega⟩ : Fin (m - 1)).val + 1 = r + 1 := by simp
        have hcond : (∀ j : Fin (m - 1), j < ⟨r, by omega⟩ → y ⟨j.val + 1, by omega⟩ = false) ∧
            y ⟨(⟨r, by omega⟩ : Fin (m - 1)).val + 1, by omega⟩ = true := ⟨hpre, hyr⟩
        rw [ite_eq_left hcond, ite_eq_right hlt_f, ite_eq_left heq_t, hfilt, gateRY_apply, hyr]
        simp only [Bool.true_eq_false, ↓reduceIte]
        have htail_iff : (∀ t : Fin m, r + 1 + 1 ≤ t.val → y t = false) ↔
            ∀ t : Fin m, r + 2 ≤ t.val → y t = false := Iff.rfl
        by_cases htail : ∀ t : Fin m, r + 2 ≤ t.val → y t = false
        · rw [ite_eq_left htail, ite_eq_left (htail_iff.mpr htail)]; ring
        · rw [ite_eq_right htail, ite_eq_right (fun h => htail (htail_iff.mp h)), mul_zero]
      · intro k _ hk
        by_cases hlt : k.val < r
        · rw [ite_eq_right]
          rintro ⟨_, htrue⟩
          have := hanti ⟨k.val + 1, by omega⟩
          rw [this] at htrue; simp at htrue
        · have hgt : r < k.val := by
            have : k.val ≠ r := fun hv => hk (Fin.ext hv); omega
          rw [ite_eq_right]
          rintro ⟨hpre, _⟩
          have := hpre ⟨r, by omega⟩ (Fin.lt_def.mpr hgt)
          rw [hyr] at this; simp at this
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hyr_f : y ⟨r + 1, by omega⟩ = false := by
        cases hy : y ⟨r + 1, by omega⟩ <;> simp_all
      have hnot_tail : ¬∀ t : Fin m, r + 2 ≤ t.val → y t = false := by
        intro htail
        apply hy0; funext t
        by_cases ht1 : t.val < r + 1
        · exact hanti ⟨t.val, ht1⟩
        · by_cases ht2 : t.val = r + 1
          · exact (Fin.ext ht2 : t = ⟨r + 1, by omega⟩) ▸ hyr_f
          · exact htail t (by omega)
      rw [ite_eq_right hnot_tail, mul_zero]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hlt : k.val ≤ r
      · rw [ite_eq_right]
        rintro ⟨_, htrue⟩
        by_cases heq : k.val = r
        · have : (⟨k.val + 1, by omega⟩ : Fin m) = ⟨r + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, hyr_f] at htrue; simp at htrue
        · have := hanti ⟨k.val + 1, by omega⟩
          rw [this] at htrue; simp at htrue
      · split_ifs <;> first | rfl | omega

private theorem prepareStageAmp_step_not_anti {m : ℕ} (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) {r : ℕ} (hr : r + 1 ≤ m - 1) (y : Fin m → Bool)
    (hanti : ¬∀ i : Fin (r + 1), y ⟨i.val, by omega⟩ = false) :
    (if ∀ i : Fin (r + 1), y ⟨i.val, by omega⟩ = decide (i.val = r) then
        ((((Real.sqrt 2)⁻¹ : ℝ) ^ (m - (r + 1)) : ℝ) : ℂ) *
          prepareStageAmp m hm rxInit θ₁ θs r (fun j ↦ if j.val < r + 1 then y j else false)
      else prepareStageAmp m hm rxInit θ₁ θs r y) =
      prepareStageAmp m hm rxInit θ₁ θs (r + 1) y := by
  have hyne0 : y ≠ fun _ ↦ false := fun h => hanti fun i => by rw [h]
  by_cases hmatchH : ∀ i : Fin (r + 1), y ⟨i.val, by omega⟩ = decide (i.val = r)
  · rw [ite_eq_left hmatchH]
    let y0 : Fin m → Bool := fun j ↦ if j.val < r + 1 then y j else false
    have hy0_ne : y0 ≠ fun _ ↦ false := by
      intro h
      have := congrFun h ⟨r, by omega⟩
      have hr1 := hmatchH ⟨r, by omega⟩
      simp [y0, hr1] at this
    unfold prepareStageAmp
    rw [ite_eq_right hy0_ne, ite_eq_right hyne0]
    by_cases hr0 : r = 0
    · subst hr0
      have hy_head : y ⟨0, hm⟩ = true := by simpa using hmatchH ⟨0, by omega⟩
      have hy0_head : y0 ⟨0, hm⟩ = true := by simp [y0, hy_head]
      have hy0_tail : ∀ t : Fin m, 1 ≤ t.val → y0 t = false := fun t ht => by
        simp [y0]; omega
      rw [ite_eq_left hy_head, ite_eq_left hy0_head, ite_eq_left rfl, ite_eq_left hy0_tail]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      ring
    · have hy_head : y ⟨0, hm⟩ = false := by
        have := hmatchH ⟨0, by omega⟩; simpa [Ne.symm hr0] using this
      have hy0_head : y0 ⟨0, hm⟩ = false := by simp [y0, hy_head]
      have hy_head_ne : y ⟨0, hm⟩ ≠ true := by rw [hy_head]; decide
      have hy0_head_ne : y0 ⟨0, hm⟩ ≠ true := by rw [hy0_head]; decide
      rw [ite_eq_right hy0_head_ne, ite_eq_right hy_head_ne]
      let k₀ : Fin (m - 1) := ⟨r - 1, by omega⟩
      have hk₀_pre_y : ∀ j : Fin (m - 1), j < k₀ → y ⟨j.val + 1, by omega⟩ = false := by
        intro j hj
        have hjr : j.val + 1 < r := by simp [k₀, Fin.lt_def] at hj; omega
        have := hmatchH ⟨j.val + 1, by omega⟩
        simpa [ne_of_lt hjr] using this
      have hk₀_val_y : y ⟨k₀.val + 1, by omega⟩ = true := by
        have hidx : (⟨k₀.val + 1, by omega⟩ : Fin m) = ⟨r, by omega⟩ :=
          Fin.ext (by simp [k₀]; omega)
        rw [hidx]; simpa using hmatchH ⟨r, by omega⟩
      have hk₀_pre_y0 : ∀ j : Fin (m - 1), j < k₀ → y0 ⟨j.val + 1, by omega⟩ = false := by
        intro j hj
        have hjr : j.val + 1 < r := by simp [k₀, Fin.lt_def] at hj; omega
        simp [y0, hk₀_pre_y j hj]
      have hk₀_val_y0 : y0 ⟨k₀.val + 1, by omega⟩ = true := by
        simp [y0, hk₀_val_y]; simp [k₀]; omega
      rw [Finset.sum_eq_single k₀, Finset.sum_eq_single k₀]
      · have hlt1 : ¬k₀.val + 1 < r := by simp [k₀]; omega
        have heq1 : k₀.val + 1 = r := by simp [k₀]; omega
        have hlt2 : k₀.val + 1 < r + 1 := by simp [k₀]; omega
        have hy0_tail : ∀ t : Fin m, r + 1 ≤ t.val → y0 t = false := fun t ht => by
          simp [y0]; omega
        have hexp : m - (r + 1) = m - 2 - k₀.val := by simp [k₀]; omega
        rw [ite_eq_left ⟨hk₀_pre_y0, hk₀_val_y0⟩, ite_eq_right hlt1, ite_eq_left heq1,
          ite_eq_left hy0_tail, ite_eq_left ⟨hk₀_pre_y, hk₀_val_y⟩, ite_eq_left hlt2, hexp]
        ring
      · intro k _ hkne
        by_cases hlt : k < k₀
        · rw [ite_eq_right]; rintro ⟨_, htrue⟩
          rw [hk₀_pre_y k hlt] at htrue; simp at htrue
        · have hgt : k₀ < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkne)
          rw [ite_eq_right]; rintro ⟨hpre, _⟩
          have := hpre k₀ hgt; rw [hk₀_val_y] at this; simp at this
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hkne
        by_cases hlt : k < k₀
        · rw [ite_eq_right]; rintro ⟨_, htrue⟩
          change y0 _ = true at htrue
          rw [hk₀_pre_y0 k hlt] at htrue; simp at htrue
        · have hgt : k₀ < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkne)
          rw [ite_eq_right]; rintro ⟨hpre, _⟩
          have := hpre k₀ hgt
          change y0 _ = false at this
          rw [hk₀_val_y0] at this; simp at this
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hmatchH]
    unfold prepareStageAmp
    rw [ite_eq_right hyne0, ite_eq_right hyne0]
    by_cases hhead : y ⟨0, hm⟩ = true
    · rw [ite_eq_left hhead, ite_eq_left hhead]
      have hrne0 : r ≠ 0 := by
        intro hr0; subst hr0
        apply hmatchH; intro i
        rw [Fin.eq_zero i]; simpa using hhead
      simp [hrne0]
    · rw [ite_eq_right hhead, ite_eq_right hhead]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : (∀ j : Fin (m - 1), j < k → y ⟨j.val + 1, by omega⟩ = false) ∧
          y ⟨k.val + 1, by omega⟩ = true
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hklt : k.val + 1 < r := by
          by_contra hge
          rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
          · apply hanti; intro i
            by_cases hi0 : i.val = 0
            · have : (⟨i.val, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hi0
              rw [this]; cases hy0' : y ⟨0, hm⟩ <;> simp_all
            · have h := hk.1 ⟨i.val - 1, by omega⟩ (Fin.lt_def.mpr (by simp; omega))
              have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ :=
                Fin.ext (by simp; omega)
              rwa [hidx] at h
          · apply hmatchH; intro i
            by_cases hi0 : i.val = 0
            · have : (⟨i.val, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hi0
              have hne : i.val ≠ r := by omega
              rw [this]; simp [hne]; cases hy0' : y ⟨0, hm⟩ <;> simp_all
            · by_cases hir : i.val = r
              · have hidx : (⟨i.val, by omega⟩ : Fin m) = ⟨k.val + 1, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [hidx, hk.2]; simp [hir]
              · have hlti : i.val - 1 < k.val := by omega
                have h := hk.1 ⟨i.val - 1, by omega⟩ (Fin.lt_def.mpr hlti)
                have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [hidx] at h; simp [h, hir]
        simp [hklt, show k.val + 1 < r + 1 by omega]
      · rw [ite_eq_right hk, ite_eq_right hk]

private theorem hierarchicalPreparePrefix_run_zero {m : ℕ} (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) :
    ∀ (r : ℕ) (hr : r ≤ m - 1) (y : Fin m → Bool),
      (Circuit.run (hierarchicalPreparePrefix m hm rxInit θ₁ θs r hr) (fun _ ↦ false)).ofLp y =
        prepareStageAmp m hm rxInit θ₁ θs r y := by
  intro r
  induction r with
  | zero =>
    intro _ y
    simp only [Circuit.run, hierarchicalPreparePrefix, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_place_single]
    have hket_f : (ket (fun _ : Fin m ↦ false)).ofLp (Function.update y ⟨0, hm⟩ false) =
        if ∀ t : Fin m, 1 ≤ t.val → y t = false then 1 else 0 := by
      rw [ket_apply]
      have hiff : (Function.update y ⟨0, hm⟩ false = fun _ ↦ false) ↔
          ∀ t : Fin m, 1 ≤ t.val → y t = false := by
        constructor
        · intro h t ht
          have hne : t ≠ ⟨0, hm⟩ := fun heq => by
            have hv := congrArg Fin.val heq; simp at hv; omega
          have := congrFun h t
          rwa [Function.update_of_ne hne] at this
        · intro h
          funext t
          by_cases ht : t = ⟨0, hm⟩
          · rw [ht]; simp
          · rw [Function.update_of_ne ht]
            exact h t (by have : t.val ≠ 0 := fun hv => ht (Fin.ext hv); omega)
      exact if_congr hiff rfl rfl
    have hket_t : (ket (fun _ : Fin m ↦ false)).ofLp (Function.update y ⟨0, hm⟩ true) = 0 := by
      rw [ket_apply, ite_eq_right]
      intro h; have := congrFun h ⟨0, hm⟩; simp at this
    rw [hket_f, hket_t, mul_zero, add_zero]
    unfold prepareStageAmp
    by_cases hy0 : y = fun _ ↦ false
    · subst hy0
      simp only [↓reduceIte, mul_one, Finset.filter_false_of_mem (fun _ _ => Nat.not_lt_zero _),
        Finset.prod_empty]
      cases rxInit <;> simp [gateRX_apply, gateRY_apply]
    · rw [ite_eq_right hy0]
      by_cases hhead : y ⟨0, hm⟩ = true
      · simp only [hhead, ↓reduceIte]
        by_cases htail : ∀ t : Fin m, 1 ≤ t.val → y t = false
        · rw [ite_eq_left htail, ite_eq_left htail, mul_one]
          cases rxInit <;> simp [gateRX_apply, gateRY_apply]
        · rw [ite_eq_right htail, ite_eq_right htail, mul_zero]
      · rw [ite_eq_right hhead]
        have hnot_all : ¬∀ t : Fin m, 1 ≤ t.val → y t = false := by
          intro h
          apply hy0
          funext t
          by_cases ht : t = ⟨0, hm⟩
          · rw [ht]; cases hy : y ⟨0, hm⟩ <;> simp_all
          · exact h t (by have : t.val ≠ 0 := fun hv => ht (Fin.ext hv); omega)
        rw [ite_eq_right hnot_all, mul_zero]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs <;> first | rfl | omega
  | succ r ih =>
    intro hr y
    simp only [Circuit.run, hierarchicalPreparePrefix, prepareModule, Circuit.eval_append,
      Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_place_multiCtrlGate]
    simp only [prefixTargetEmb_castSucc, prefixTargetEmb_last]
    set ψr := (hierarchicalPreparePrefix m hm rxInit θ₁ θs r (by omega)).eval (ket fun _ ↦ false)
    have hψr_eq : ∀ z, ψr.ofLp z = prepareStageAmp m hm rxInit θ₁ θs r z := fun z =>
      ih (by omega) z
    have hsupp : ∀ z : Fin m → Bool,
        (∀ i : Fin (r + 1), z ⟨i.val, by omega⟩ = decide (i.val = r)) →
        (∃ t : Fin m, r + 1 ≤ t.val ∧ z t = true) → ψr.ofLp z = 0 := fun z hc ht => by
      rw [hψr_eq]; exact prepareStageAmp_supp hm rxInit θ₁ θs hr z hc ht
    have hψH_eval (z : Fin m → Bool) :
        ((ctrlHadamardLayer m (r + 1) (by omega) (fun i ↦ decide (i.val = r))).eval ψr).ofLp z =
          if ∀ i : Fin (r + 1), z ⟨i.val, by omega⟩ = decide (i.val = r) then
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ (m - (r + 1)) : ℝ) : ℂ) *
              prepareStageAmp m hm rxInit θ₁ θs r (fun j ↦ if j.val < r + 1 then z j else false)
          else prepareStageAmp m hm rxInit θ₁ θs r z := by
      rw [eval_ctrlHadamardLayer (by omega) _ ψr hsupp z, hψr_eq, hψr_eq]
    by_cases hanti : ∀ i : Fin (r + 1), y ⟨i.val, by omega⟩ = false
    · rw [ite_eq_left hanti, hψH_eval, hψH_eval]
      have hnotH (b : Bool) : ¬∀ i : Fin (r + 1),
          Function.update y ⟨r + 1, by omega⟩ b ⟨i.val, by omega⟩ = decide (i.val = r) := by
        intro h
        have hr_eq := h ⟨r, by omega⟩
        rw [Function.update_of_ne (by simp [Fin.ext_iff])] at hr_eq
        have h0 := hanti ⟨r, by omega⟩
        simp [h0] at hr_eq
      rw [ite_eq_right (hnotH false), ite_eq_right (hnotH true)]
      exact prepareStageAmp_step_anti hm rxInit θ₁ θs hr y hanti
    · rw [ite_eq_right hanti, hψH_eval]
      exact prepareStageAmp_step_not_anti hm rxInit θ₁ θs hr y hanti

/-- **Master amplitude formula for `hierarchicalPrepareCircuit`** (Tables 1, 2, and 3):
computes the exact amplitude of every basis state `y : Fin m → Bool` produced on `|0⋯0⟩`. -/
theorem hierarchicalPrepareCircuit_run_zero {m : ℕ} (hm : 1 ≤ m) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (m - 1) → ℝ) (y : Fin m → Bool) :
    (Circuit.run (hierarchicalPrepareCircuit m hm rxInit θ₁ θs) (fun _ ↦ false)).ofLp y =
      if y = (fun _ ↦ false) then
        (Real.cos θ₁ : ℂ) * ∏ j : Fin (m - 1), (Real.cos (θs j) : ℂ)
      else if y ⟨0, hm⟩ = true then
        (if rxInit then -Complex.I * (Real.sin θ₁ : ℂ) else (Real.sin θ₁ : ℂ)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) ^ (m - 1) : ℝ) : ℂ)
      else
        ∑ k : Fin (m - 1),
          if (∀ j : Fin (m - 1), j < k → y ⟨j.val + 1, by omega⟩ = false) ∧
              y ⟨k.val + 1, by omega⟩ = true then
            (Real.cos θ₁ : ℂ) *
              (∏ j ∈ Finset.univ.filter (· < k), (Real.cos (θs j) : ℂ)) *
              (Real.sin (θs k) : ℂ) *
              ((((Real.sqrt 2)⁻¹ : ℝ) ^ (m - 2 - k.val) : ℝ) : ℂ)
          else 0 := by
  rw [hierarchicalPrepareCircuit, hierarchicalPreparePrefix_run_zero]
  unfold prepareStageAmp
  by_cases hy0 : y = fun _ ↦ false
  · rw [ite_eq_left hy0, ite_eq_left hy0]
    congr 2; ext j; simp
  · rw [ite_eq_right hy0, ite_eq_right hy0]
    by_cases hhead : y ⟨0, hm⟩ = true
    · rw [ite_eq_left hhead, ite_eq_left hhead]
      by_cases hm1 : m = 1
      · subst hm1
        have hall : ∀ t : Fin 1, 1 ≤ t.val → y t = false := fun t ht => by omega
        rw [ite_eq_left rfl, ite_eq_left hall]; simp
      · have hne0 : m - 1 ≠ 0 := by omega
        simp [hne0]
    · rw [ite_eq_right hhead, ite_eq_right hhead]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : (∀ j : Fin (m - 1), j < k → y ⟨j.val + 1, by omega⟩ = false) ∧
          y ⟨k.val + 1, by omega⟩ = true
      · rw [ite_eq_left hk, ite_eq_left hk]
        by_cases hlast : k.val + 1 < m - 1
        · simp [hlast]
        · have heq : k.val + 1 = m - 1 := by omega
          have hpow0 : m - 2 - k.val = 0 := by omega
          have hall : ∀ t : Fin m, (m - 1) + 1 ≤ t.val → y t = false := fun t ht => by omega
          rw [ite_eq_right hlast, ite_eq_left heq, ite_eq_left hall, hpow0]
          simp
      · rw [ite_eq_right hk, ite_eq_right hk]

end Papers.arxiv_2302_08679
