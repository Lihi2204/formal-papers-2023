module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Wu Lvzhou Li, "Asymptotically optimal
   synthesis of reversible circuits", arXiv:2302.06074, https://arxiv.org/abs/2302.06074, DOI:
   https://doi.org/10.1016/j.ic.2024.105235. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06074.MultiControlled

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Ancilla `C^{n-1} NOT` Gates and Two-State Swaps (Lemma 3 `m = n - 1` and Lemma 4)

This module completes Lemma 3 (`\label{costofCNOT}`, `main.tex:200-212`) for the zero-ancilla
`C^{n-1} NOT` gate via Barenco Lemma 7.5 (`O(n^2)` elementary gates, exact global phase `1` over
`mainGateLibrary n` and up to global phase over `sec4GateLibrary`) and proves Lemma 4
(`\label{lemma2.2}`, `main.tex:221-242`) for swapping any two distinct basis states `a ≠ b`.

## Main results

* `Papers.arxiv_2302_06074.mcnot_cost_full_main`,
  `Papers.arxiv_2302_06074.generalMcnot_cost_full_main`: exact `O(n^2)` zero-ancilla
  `C^{n-1} NOT` and general `C^{n-1} NOT` over `mainGateLibrary n` (Lemma 3).
* `Papers.arxiv_2302_06074.generalMcnot_cost_full_sec4`: up-to-global-phase `O(n^2)` zero-ancilla
  general `C^{n-1} NOT` over `sec4GateLibrary`.
* `Papers.arxiv_2302_06074.swap_two_states_main`,
  `Papers.arxiv_2302_06074.swap_two_states_sec4`: **Lemma 4** (`\label{lemma2.2}`,
  `main.tex:221-242`) swapping any two distinct basis states `a ≠ b` in `O(n^2)` elementary gates.
-/

namespace Papers.arxiv_2302_06074

open Cslib.Quantum

public section

/-! ### Barenco Lemma 7.5: `O(n^2)` zero-ancilla `C^{n-1} NOT` (exact in `mainGateLibrary n`) -/

private lemma ctrlV_main_aux {n : ℕ} :
    ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, j + k ≤ n - 1 →
      ∀ (cs : Fin k ↪ Fin n) (t : Fin n), t ∉ Set.range cs →
      ∃ C : Circuit n, C.IsOver (mainGateLibrary n) ∧ C.length ≤ 40 * k ^ 2 ∧
        ∀ (U : Gate 1) (x : Fin n → Bool),
          C.eval ((placeSingle U t).eval (ket x)) =
            if ∀ i : Fin k, x (cs i) = true then
              (placeSingle (gateV j * U) t).eval (ket x)
            else
              (placeSingle U t).eval (ket x) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ j hjk cs t ht
    cases k with
    | zero =>
      have hct : cs 0 ≠ t := fun h ↦ ht ⟨0, h⟩
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨[placeCnot (cs 0) t hct], ?_, by norm_num, ?_⟩
        · intro g hg
          rw [List.mem_singleton.mp hg, placeCnot_sig]
          exact cnot_mem_mainGateLibrary n
        · intro U x
          simp only [Circuit.eval_cons, Circuit.eval_nil, placeCnot_eq_placeControlled,
            eval_placeControlled_of_placeSingle, gateV_zero]
          have hiff : (x (cs 0) = true) ↔ (∀ i : Fin (0 + 1), x (cs i) = true) :=
            ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
          cases h1 : x (cs 0)
          · have h2 : ¬∀ i : Fin (0 + 1), x (cs i) = true := fun h ↦ by
              have := hiff.mpr h; rw [h1] at this; exact Bool.noConfusion this
            simp only [Bool.false_eq_true, h2, ↓reduceIte]
          · simp only [hiff.mp h1, implies_true, ↓reduceIte]
      · have hj1 : 1 ≤ j := by omega
        have hj2 : j ≤ n - 2 := by omega
        refine ⟨[placeControlled (gateV j) (cs 0) t hct], ?_, by norm_num, ?_⟩
        · intro g hg
          rw [List.mem_singleton.mp hg, placeControlled_sig]
          exact controlled_gateV_mem_mainGateLibrary hj1 hj2
        · intro U x
          simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeControlled_of_placeSingle]
          have hiff : (x (cs 0) = true) ↔ (∀ i : Fin (0 + 1), x (cs i) = true) :=
            ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
          cases h1 : x (cs 0)
          · have h2 : ¬∀ i : Fin (0 + 1), x (cs i) = true := fun h ↦ by
              have := hiff.mpr h; rw [h1] at this; exact Bool.noConfusion this
            simp only [Bool.false_eq_true, h2, ↓reduceIte]
          · simp only [hiff.mp h1, implies_true, ↓reduceIte]
    | succ k' =>
      let m := k' + 1
      have hm1 : 1 ≤ m := by omega
      have hj1 : 1 ≤ j + 1 := by omega
      have hj2 : j + 1 ≤ n - 2 := by omega
      let cs' : Fin m ↪ Fin n :=
        ⟨fun i ↦ cs ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (cs.injective h))⟩
      let clast : Fin n := cs ⟨m, by omega⟩
      have hclast_t : clast ≠ t := fun h ↦ ht ⟨⟨m, by omega⟩, h⟩
      have hclast_cs' : clast ∉ Set.range cs' := by
        rintro ⟨i, hi⟩
        have h' : i.val = m := congrArg Fin.val (cs.injective hi)
        omega
      have ht_cs' : t ∉ Set.range cs' := by
        rintro ⟨i, hi⟩
        exact ht ⟨⟨i.val, by omega⟩, hi⟩
      rcases ih hm1 (j + 1) (by omega) cs' t ht_cs' with ⟨Crec, hLrec, hlenrec, hevalrec⟩
      rcases mcnot_cost_linear_main (n := n) (m := m) cs' clast hclast_cs' (by omega) with
        ⟨M, hLM, hlenM, hcompM⟩
      let gPos := placeControlled (gateV (j + 1)) clast t hclast_t
      let gNeg := placeControlled (gateV (j + 1))⁻¹ clast t hclast_t
      have hgPos : Circuit.IsOver (mainGateLibrary n) [gPos] := by
        intro g hg
        rw [List.mem_singleton.mp hg]
        dsimp only [gPos]
        rw [placeControlled_sig]
        exact controlled_gateV_mem_mainGateLibrary hj1 hj2
      have hgNeg : Circuit.IsOver (mainGateLibrary n) [gNeg] := by
        intro g hg
        rw [List.mem_singleton.mp hg]
        dsimp only [gNeg]
        rw [placeControlled_sig]
        exact controlled_gateV_inv_mem_mainGateLibrary hj1 hj2
      refine ⟨[gPos] ++ M ++ [gNeg] ++ M ++ Crec,
        isOver_append (isOver_append (isOver_append (isOver_append hgPos hLM) hgNeg) hLM) hLrec,
        ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        have hrec : Crec.length ≤ 40 * m ^ 2 := hlenrec
        calc 1 + M.length + 1 + M.length + Crec.length
            ≤ 1 + (40 * m + 5) + 1 + (40 * m + 5) + 40 * m ^ 2 := by omega
          _ = 40 * m ^ 2 + 80 * m + 12 := by ring
          _ ≤ 40 * (m + 1) ^ 2 := by nlinarith
      · intro U x
        have hM_comm : ∀ (W : Gate 1) (y : Fin n → Bool),
            M.eval ((placeSingle W t).eval (ket y)) =
              (placeSingle W t).eval (ket (mcnotPerm cs' clast hclast_cs' y)) := by
          intro W y
          refine eval_circuit_perm_of_placeSingle hcompM W t (fun z b ↦ ?_) (fun z ↦ ?_) y
          · ext i
            by_cases hi : i = clast
            · subst hi
              rw [mcnotPerm_apply, Function.update_self, Function.update_of_ne hclast_t,
                Function.update_of_ne hclast_t, mcnotPerm_apply, Function.update_self]
              congr 2
              apply propext
              refine forall_congr' fun r ↦ ?_
              have hrt : cs' r ≠ t := fun h ↦ ht_cs' ⟨r, h⟩
              simp [hrt]
            · by_cases hit : i = t
              · subst hit
                rw [mcnotPerm_apply, Function.update_of_ne hclast_t.symm, Function.update_self,
                  Function.update_self]
              · rw [mcnotPerm_apply, Function.update_of_ne hi, Function.update_of_ne hit,
                  Function.update_of_ne hit, mcnotPerm_apply, Function.update_of_ne hi]
          · rw [mcnotPerm_apply, Function.update_of_ne hclast_t.symm]
        have hM_sq : mcnotPerm cs' clast hclast_cs' (mcnotPerm cs' clast hclast_cs' x) = x := by
          have h := congrArg (fun p : Equiv.Perm (Fin n → Bool) ↦ p x)
            (mcnotPerm_sq cs' clast hclast_cs')
          exact h
        have hM_clast : mcnotPerm cs' clast hclast_cs' x clast =
            xor (x clast) (decide (∀ i : Fin m, x (cs' i) = true)) := by
          rw [mcnotPerm_apply, Function.update_self]
        have hall_iff : (∀ i : Fin (k' + 1 + 1), x (cs i) = true) ↔
            ((∀ i : Fin m, x (cs' i) = true) ∧ x clast = true) := by
          constructor
          · intro h
            exact ⟨fun i ↦ h ⟨i.val, by omega⟩, h ⟨m, by omega⟩⟩
          · rintro ⟨h1, h2⟩ i
            by_cases hi : i.val < m
            · exact h1 ⟨i.val, hi⟩
            · have : i = ⟨m, by omega⟩ := Fin.ext (show i.val = m by dsimp only [m]; omega)
              rwa [this]
        simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
        dsimp only [gPos, gNeg]
        rw [eval_placeControlled_of_placeSingle]
        by_cases hA : ∀ i : Fin m, x (cs' i) = true
        · have hdecT : decide (∀ i : Fin m, x (cs' i) = true) = true := decide_eq_true hA
          by_cases hb : x clast = true
          · simp only [hb, ↓reduceIte]
            rw [hM_comm, eval_placeControlled_of_placeSingle, hM_clast, hb, hdecT]
            simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
            rw [hM_comm, hM_sq, hevalrec]
            have hA' : ∀ i : Fin (k' + 1), x (cs' i) = true := hA
            simp only [hA', hall_iff.mpr ⟨hA, hb⟩, implies_true, ↓reduceIte, ← mul_assoc,
              gateV_succ_sq]
          · have hbf : x clast = false := Bool.eq_false_iff.mpr hb
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            rw [hM_comm, eval_placeControlled_of_placeSingle, hM_clast, hbf, hdecT]
            simp only [Bool.false_xor, ↓reduceIte]
            rw [hM_comm, hM_sq, hevalrec]
            have hA' : ∀ i : Fin (k' + 1), x (cs' i) = true := hA
            have hnot : ¬∀ i : Fin (k' + 1 + 1), x (cs i) = true := by
              rw [hall_iff]; intro h; exact hb h.2
            simp only [hA', hnot, implies_true, ↓reduceIte, ← mul_assoc, mul_inv_cancel, one_mul]
        · have hdecF : decide (∀ i : Fin m, x (cs' i) = true) = false := decide_eq_false hA
          have hA' : ¬∀ i : Fin (k' + 1), x (cs' i) = true := hA
          have hnot : ¬∀ i : Fin (k' + 1 + 1), x (cs i) = true := by
            rw [hall_iff]; intro h; exact hA h.1
          by_cases hb : x clast = true
          · simp only [hb, ↓reduceIte]
            rw [hM_comm, eval_placeControlled_of_placeSingle, hM_clast, hb, hdecF]
            simp only [Bool.xor_false, ↓reduceIte, ← mul_assoc, inv_mul_cancel, one_mul]
            rw [hM_comm, hM_sq, hevalrec]
            simp only [hA', hnot, ↓reduceIte]
          · have hbf : x clast = false := Bool.eq_false_iff.mpr hb
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            rw [hM_comm, eval_placeControlled_of_placeSingle, hM_clast, hbf, hdecF]
            simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
            rw [hM_comm, hM_sq, hevalrec]
            simp only [hA', hnot, ↓reduceIte]

/-! ### Up-to-global-phase `C^{n-1} NOT` over `sec4GateLibrary` -/

private noncomputable def ctrlPhaseSec4Circuit {n : ℕ} (φ : ℝ) (c t : Fin n) (h : c ≠ t) :
    Circuit n :=
  [ placeSingle (gateRz (φ / 2)) c,
    placeSingle (gateRz (φ / 2)) t,
    placeCnot c t h,
    placeSingle (gateRz (2 * Real.pi - φ / 2)) t,
    placeCnot c t h ]

private noncomputable def ctrlVSec4PosCircuit {n : ℕ} (j : ℕ) (c t : Fin n) (h : c ≠ t) :
    Circuit n :=
  [placeSingle Gate.hadamard t] ++
  ctrlPhaseSec4Circuit (Real.pi / (2 : ℝ) ^ j) c t h ++
  [placeSingle Gate.hadamard t]

private noncomputable def ctrlVSec4NegCircuit {n : ℕ} (j : ℕ) (c t : Fin n) (h : c ≠ t) :
    Circuit n :=
  let φ := Real.pi / (2 : ℝ) ^ j
  [ placeSingle Gate.hadamard t,
    placeSingle (gateRz (2 * Real.pi - φ / 2)) c,
    placeSingle (gateRz (2 * Real.pi - φ / 2)) t,
    placeCnot c t h,
    placeSingle (gateRz (φ / 2)) t,
    placeCnot c t h,
    placeSingle Gate.hadamard t ]

private lemma ctrlVSec4PosCircuit_isOver {n : ℕ} (j : ℕ) (c t : Fin n) (h : c ≠ t) :
    (ctrlVSec4PosCircuit j c t h).IsOver sec4GateLibrary := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hdiv : Real.pi / (2 : ℝ) ^ j / 2 ≤ Real.pi / 2 := by
    have : Real.pi / (2 : ℝ) ^ j ≤ Real.pi := div_le_self (le_of_lt hpi) h2
    linarith
  have hpos : 0 ≤ Real.pi / (2 : ℝ) ^ j / 2 := by positivity
  intro g hg
  simp only [ctrlVSec4PosCircuit, ctrlPhaseSec4Circuit, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [placeSingle_sig]; exact hadamard_mem_sec4GateLibrary
  · rw [placeSingle_sig]; exact gateRz_mem_sec4GateLibrary hpos (by linarith)
  · rw [placeSingle_sig]; exact gateRz_mem_sec4GateLibrary hpos (by linarith)
  · rw [placeCnot_sig]; exact cnot_mem_sec4GateLibrary
  · rw [placeSingle_sig]; exact gateRz_mem_sec4GateLibrary (by linarith) (by linarith)
  · rw [placeCnot_sig]; exact cnot_mem_sec4GateLibrary
  · rw [placeSingle_sig]; exact hadamard_mem_sec4GateLibrary

private lemma ctrlVSec4NegCircuit_isOver {n : ℕ} (j : ℕ) (c t : Fin n) (h : c ≠ t) :
    (ctrlVSec4NegCircuit j c t h).IsOver sec4GateLibrary := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hdiv : Real.pi / (2 : ℝ) ^ j / 2 ≤ Real.pi / 2 := by
    have : Real.pi / (2 : ℝ) ^ j ≤ Real.pi := div_le_self (le_of_lt hpi) h2
    linarith
  have hpos : 0 ≤ Real.pi / (2 : ℝ) ^ j / 2 := by positivity
  intro g hg
  simp only [ctrlVSec4NegCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [placeSingle_sig]; exact hadamard_mem_sec4GateLibrary
  · rw [placeSingle_sig]; exact gateRz_mem_sec4GateLibrary (by linarith) (by linarith)
  · rw [placeSingle_sig]; exact gateRz_mem_sec4GateLibrary (by linarith) (by linarith)
  · rw [placeCnot_sig]; exact cnot_mem_sec4GateLibrary
  · rw [placeSingle_sig]; exact gateRz_mem_sec4GateLibrary hpos (by linarith)
  · rw [placeCnot_sig]; exact cnot_mem_sec4GateLibrary
  · rw [placeSingle_sig]; exact hadamard_mem_sec4GateLibrary

private lemma eval_placeSingle_rz_two_pi_sub_ket {n : ℕ} (θ : ℝ) (w : Fin n) (x : Fin n → Bool) :
    (placeSingle (gateRz (2 * Real.pi - θ)) w).eval (ket x) =
      (-1 : ℂ) • (placeSingle (gateRz (-θ)) w).eval (ket x) := by
  rw [eval_placeSingle_rz_ket, eval_placeSingle_rz_ket, smul_smul]
  congr 1
  cases x w
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have harg : -(Complex.I * (((2 * Real.pi - θ : ℝ) : ℂ) / 2)) =
        -((Real.pi : ℂ) * Complex.I) + -(Complex.I * (((-θ : ℝ) : ℂ) / 2)) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  · simp only [↓reduceIte]
    have harg : Complex.I * (((2 * Real.pi - θ : ℝ) : ℂ) / 2) =
        (Real.pi : ℂ) * Complex.I + Complex.I * (((-θ : ℝ) : ℂ) / 2) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]

private lemma eval_ctrlPhaseSec4_ket {n : ℕ} (φ : ℝ) (c t : Fin n) (h : c ≠ t)
    (x : Fin n → Bool) :
    (ctrlPhaseSec4Circuit φ c t h).eval (ket x) =
      Complex.exp (Complex.I * ((Real.pi - φ / 4 : ℝ) : ℂ)) •
        (placeControlled (gatePhase φ) c t h).eval (ket x) := by
  have hret : cnotPerm c t h (cnotPerm c t h x) = x := by
    ext i
    by_cases hi : i = t
    · subst hi; simp [cnotPerm_apply, h]
    · simp [cnotPerm_apply, hi]
  simp only [ctrlPhaseSec4Circuit, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placeSingle_rz_ket]; simp only [map_smul]
  rw [eval_placeSingle_rz_ket]; simp only [map_smul]
  rw [eval_placeCnot_ket]
  rw [eval_placeSingle_rz_two_pi_sub_ket, eval_placeSingle_rz_ket]; simp only [map_smul]
  rw [eval_placeCnot_ket, hret]
  have hct : cnotPerm c t h x t = xor (x t) (x c) := by simp [cnotPerm_apply]
  rw [hct]
  have hneg1 : (-1 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
    rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  cases hxc : x c
  · rw [eval_placeControlled_ket_false _ c t h x hxc]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, smul_smul, hneg1]
    cases hxt : x t
    · simp only [Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
      congr 2; push_cast; ring
    · simp only [↓reduceIte, ← Complex.exp_add]
      congr 2; push_cast; ring
  · rw [eval_placeControlled_ket_true _ c t h x hxc, eval_placeSingle_phase_ket]
    simp only [↓reduceIte, Bool.xor_true, smul_smul, hneg1]
    cases hxt : x t
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
      congr 2; push_cast; ring

private lemma eval_ctrlVSec4Pos_of_placeSingle {n : ℕ} (j : ℕ) (U : Gate 1) (c t : Fin n)
    (h : c ≠ t) (x : Fin n → Bool) :
    (ctrlVSec4PosCircuit j c t h).eval ((placeSingle U t).eval (ket x)) =
      Complex.exp (Complex.I * ((Real.pi - Real.pi / (2 : ℝ) ^ j / 4 : ℝ) : ℂ)) •
        (placeControlled (gateV j) c t h).eval ((placeSingle U t).eval (ket x)) := by
  let α : ℂ := Complex.exp (Complex.I * ((Real.pi - Real.pi / (2 : ℝ) ^ j / 4 : ℝ) : ℂ))
  have hcore : ∀ z : Fin n → Bool,
      (ctrlPhaseSec4Circuit (Real.pi / (2 : ℝ) ^ j) c t h).eval (ket z) =
        α • (placeControlled (gatePhase (Real.pi / (2 : ℝ) ^ j)) c t h).eval (ket z) :=
    eval_ctrlPhaseSec4_ket (Real.pi / (2 : ℝ) ^ j) c t h
  have h1 : ∀ y : Fin n → Bool,
      (ctrlVSec4PosCircuit j c t h).eval (ket y) =
        α • (placeControlled (gateV j) c t h).eval (ket y) := by
    intro y
    rw [ctrlVSec4PosCircuit, Circuit.eval_append, Circuit.eval_append]
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_placeSingle_ket_eq_sum Gate.hadamard t y]
    simp only [map_add, map_smul, hcore]
    have h0 : (Function.update y t false) c = y c := by simp [h]
    have h1 : (Function.update y t true) c = y c := by simp [h]
    cases hyc : y c
    · rw [eval_placeControlled_ket_false _ c t h _ (h0.trans hyc),
        eval_placeControlled_ket_false _ c t h _ (h1.trans hyc),
        eval_placeControlled_ket_false _ c t h _ hyc]
      simp only [smul_comm _ α, ← smul_add]
      congr 1
      rw [← map_smul, ← map_smul, ← map_add, ← eval_placeSingle_ket_eq_sum,
        eval_placeSingle_of_placeSingle, Gate.hadamard_mul_self, eval_placeSingle_one]
    · rw [eval_placeControlled_ket_true _ c t h _ (h0.trans hyc),
        eval_placeControlled_ket_true _ c t h _ (h1.trans hyc),
        eval_placeControlled_ket_true _ c t h _ hyc]
      simp only [eval_placeSingle_of_placeSingle, smul_comm _ α, ← smul_add]
      congr 1
      rw [← map_smul, ← map_smul, ← map_add, ← eval_placeSingle_ket_eq_sum,
        eval_placeSingle_of_placeSingle, ← gateV_eq]
  rw [eval_placeSingle_ket_eq_sum U t x]
  simp only [map_add, map_smul, h1, smul_comm _ α, ← smul_add]
  rfl

private lemma eval_ctrlVSec4Neg_of_placeSingle {n : ℕ} (j : ℕ) (U : Gate 1) (c t : Fin n)
    (h : c ≠ t) (x : Fin n → Bool) :
    (ctrlVSec4NegCircuit j c t h).eval ((placeSingle U t).eval (ket x)) =
      Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ j / 4 : ℝ) : ℂ)) •
        (placeControlled (gateV j)⁻¹ c t h).eval ((placeSingle U t).eval (ket x)) := by
  let φ := Real.pi / (2 : ℝ) ^ j
  let α : ℂ := Complex.exp (Complex.I * ((φ / 4 : ℝ) : ℂ))
  have hv_inv : (gateV j)⁻¹ = Gate.hadamard * gatePhase (-φ) * Gate.hadamard := by
    rw [gateV_inv]
  have h1 : ∀ y : Fin n → Bool,
      (ctrlVSec4NegCircuit j c t h).eval (ket y) =
        α • (placeControlled (gateV j)⁻¹ c t h).eval (ket y) := by
    intro y
    let core : Circuit n :=
      [placeSingle (gateRz (2 * Real.pi - φ / 2)) c,
       placeSingle (gateRz (2 * Real.pi - φ / 2)) t,
       placeCnot c t h,
       placeSingle (gateRz (φ / 2)) t,
       placeCnot c t h]
    have hcore : ∀ z : Fin n → Bool,
        core.eval (ket z) = α • (placeControlled (gatePhase (-φ)) c t h).eval (ket z) := by
      intro z
      have hret : cnotPerm c t h (cnotPerm c t h z) = z := by
        ext i
        by_cases hi : i = t
        · subst hi; simp [cnotPerm_apply, h]
        · simp [cnotPerm_apply, hi]
      simp only [core, Circuit.eval_cons, Circuit.eval_nil]
      rw [eval_placeSingle_rz_two_pi_sub_ket, eval_placeSingle_rz_ket]; simp only [map_smul]
      rw [eval_placeSingle_rz_two_pi_sub_ket, eval_placeSingle_rz_ket]; simp only [map_smul]
      rw [eval_placeCnot_ket]
      rw [eval_placeSingle_rz_ket]; simp only [map_smul]
      rw [eval_placeCnot_ket, hret]
      have hct : cnotPerm c t h z t = xor (z t) (z c) := by simp [cnotPerm_apply]
      rw [hct]
      cases hzc : z c
      · rw [eval_placeControlled_ket_false _ c t h z hzc]
        dsimp only [α]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, smul_smul]
        cases hzt : z t
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, mul_neg, neg_neg,
            ← Complex.exp_add]
          congr 2; push_cast; ring
        · simp only [↓reduceIte, neg_mul, one_mul, mul_neg, neg_neg, ← Complex.exp_add]
          congr 2; push_cast; ring
      · rw [eval_placeControlled_ket_true _ c t h z hzc, eval_placeSingle_phase_ket]
        dsimp only [α]
        simp only [↓reduceIte, Bool.xor_true, smul_smul]
        cases hzt : z t
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one, neg_mul, one_mul,
            mul_neg, neg_neg, ← Complex.exp_add]
          congr 2; push_cast; ring
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, mul_neg,
            neg_neg, ← Complex.exp_add]
          congr 2; push_cast; ring
    have hsplit : ctrlVSec4NegCircuit j c t h =
        [placeSingle Gate.hadamard t] ++ core ++ [placeSingle Gate.hadamard t] := rfl
    rw [hsplit, Circuit.eval_append, Circuit.eval_append]
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_placeSingle_ket_eq_sum Gate.hadamard t y]
    simp only [map_add, map_smul, hcore]
    have h0 : (Function.update y t false) c = y c := by simp [h]
    have h1 : (Function.update y t true) c = y c := by simp [h]
    cases hyc : y c
    · rw [eval_placeControlled_ket_false _ c t h _ (h0.trans hyc),
        eval_placeControlled_ket_false _ c t h _ (h1.trans hyc),
        eval_placeControlled_ket_false _ c t h _ hyc]
      simp only [smul_comm _ α, ← smul_add]
      congr 1
      rw [← map_smul, ← map_smul, ← map_add, ← eval_placeSingle_ket_eq_sum,
        eval_placeSingle_of_placeSingle, Gate.hadamard_mul_self, eval_placeSingle_one]
    · rw [eval_placeControlled_ket_true _ c t h _ (h0.trans hyc),
        eval_placeControlled_ket_true _ c t h _ (h1.trans hyc),
        eval_placeControlled_ket_true _ c t h _ hyc]
      simp only [eval_placeSingle_of_placeSingle, smul_comm _ α, ← smul_add]
      congr 1
      rw [← map_smul, ← map_smul, ← map_add, ← eval_placeSingle_ket_eq_sum,
        eval_placeSingle_of_placeSingle, hv_inv]
  rw [eval_placeSingle_ket_eq_sum U t x]
  simp only [map_add, map_smul, h1, smul_comm _ α, ← smul_add]
  rfl

private lemma ctrlV_sec4_aux {n : ℕ} :
    ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, j + k ≤ n - 1 →
      ∀ (cs : Fin k ↪ Fin n) (t : Fin n), t ∉ Set.range cs →
      ∃ (C : Circuit n) (φ : ℝ), C.IsOver sec4GateLibrary ∧ C.length ≤ 60 * k ^ 2 ∧
        ∀ (U : Gate 1) (x : Fin n → Bool),
          C.eval ((placeSingle U t).eval (ket x)) =
            Complex.exp (Complex.I * (φ : ℂ)) •
              if ∀ i : Fin k, x (cs i) = true then
                (placeSingle (gateV j * U) t).eval (ket x)
              else
                (placeSingle U t).eval (ket x) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ j hjk cs t ht
    cases k with
    | zero =>
      have hct : cs 0 ≠ t := fun h ↦ ht ⟨0, h⟩
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨[placeCnot (cs 0) t hct], 0, ?_, by norm_num, ?_⟩
        · intro g hg
          rw [List.mem_singleton.mp hg, placeCnot_sig]
          exact cnot_mem_sec4GateLibrary
        · intro U x
          simp only [Circuit.eval_cons, Circuit.eval_nil, placeCnot_eq_placeControlled,
            eval_placeControlled_of_placeSingle, gateV_zero, Complex.ofReal_zero, mul_zero,
            Complex.exp_zero, one_smul]
          have hiff : (x (cs 0) = true) ↔ (∀ i : Fin (0 + 1), x (cs i) = true) :=
            ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
          cases h1 : x (cs 0)
          · have h2 : ¬∀ i : Fin (0 + 1), x (cs i) = true := fun h ↦ by
              have := hiff.mpr h; rw [h1] at this; exact Bool.noConfusion this
            simp only [Bool.false_eq_true, h2, ↓reduceIte]
          · simp only [hiff.mp h1, implies_true, ↓reduceIte]
      · refine ⟨ctrlVSec4PosCircuit j (cs 0) t hct, Real.pi - Real.pi / (2 : ℝ) ^ j / 4,
          ctrlVSec4PosCircuit_isOver j (cs 0) t hct, by norm_num [ctrlVSec4PosCircuit,
            ctrlPhaseSec4Circuit], ?_⟩
        intro U x
        rw [eval_ctrlVSec4Pos_of_placeSingle, eval_placeControlled_of_placeSingle]
        have hiff : (x (cs 0) = true) ↔ (∀ i : Fin (0 + 1), x (cs i) = true) :=
          ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
        cases h1 : x (cs 0)
        · have h2 : ¬∀ i : Fin (0 + 1), x (cs i) = true := fun h ↦ by
            have := hiff.mpr h; rw [h1] at this; exact Bool.noConfusion this
          simp only [Bool.false_eq_true, h2, ↓reduceIte]
        · simp only [hiff.mp h1, implies_true, ↓reduceIte]
    | succ k' =>
      let m := k' + 1
      have hm1 : 1 ≤ m := by omega
      let cs' : Fin m ↪ Fin n :=
        ⟨fun i ↦ cs ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (cs.injective h))⟩
      let clast : Fin n := cs ⟨m, by omega⟩
      have hclast_t : clast ≠ t := fun h ↦ ht ⟨⟨m, by omega⟩, h⟩
      have hclast_cs' : clast ∉ Set.range cs' := by
        rintro ⟨i, hi⟩
        have h' : i.val = m := congrArg Fin.val (cs.injective hi)
        omega
      have ht_cs' : t ∉ Set.range cs' := by
        rintro ⟨i, hi⟩
        exact ht ⟨⟨i.val, by omega⟩, hi⟩
      rcases ih hm1 (j + 1) (by omega) cs' t ht_cs' with ⟨Crec, φrec, hLrec, hlenrec, hevalrec⟩
      have hToffSec4 : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁w : c₁ ≠ w) (h₂w : c₂ ≠ w),
          ∃ C : Circuit n, C.IsOver sec4GateLibrary ∧ C.length ≤ 7 ∧
            ComputesPerm C (toffoliPerm c₁ c₂ w h₁w h₂w) :=
        fun c₁ c₂ w h₁₂ h₁w h₂w ↦
          let h := toffoli_sec4_synthesis c₁ c₂ w h₁₂ h₁w h₂w
          ⟨toffoliCircuitSec4 c₁ c₂ w h₁₂ h₁w h₂w, h.1, le_of_eq h.2.1, h.2.2⟩
      rcases mcnot_cost_linear (n := n) (m := m) (K := 7) (by omega)
          not_mem_sec4GateLibrary cnot_mem_sec4GateLibrary hToffSec4
          cs' clast hclast_cs' (by omega) with ⟨M, hLM, hlenM, hcompM⟩
      let Gpos := ctrlVSec4PosCircuit (j + 1) clast t hclast_t
      let Gneg := ctrlVSec4NegCircuit (j + 1) clast t hclast_t
      refine ⟨Gpos ++ M ++ Gneg ++ M ++ Crec, Real.pi + φrec,
        isOver_append (isOver_append (isOver_append
          (isOver_append (ctrlVSec4PosCircuit_isOver (j + 1) clast t hclast_t) hLM)
          (ctrlVSec4NegCircuit_isOver (j + 1) clast t hclast_t)) hLM) hLrec,
        ?_, ?_⟩
      · have hGp : Gpos.length = 7 := rfl
        have hGn : Gneg.length = 7 := rfl
        have hrec : Crec.length ≤ 60 * m ^ 2 := hlenrec
        simp only [List.length_append, hGp, hGn]
        calc 7 + M.length + 7 + M.length + Crec.length
            ≤ 7 + (8 * m + 1) * 7 + 7 + (8 * m + 1) * 7 + 60 * m ^ 2 := by omega
          _ = 60 * m ^ 2 + 112 * m + 28 := by ring
          _ ≤ 60 * (m + 1) ^ 2 := by nlinarith
      · intro U x
        have hM_comm : ∀ (W : Gate 1) (y : Fin n → Bool),
            M.eval ((placeSingle W t).eval (ket y)) =
              (placeSingle W t).eval (ket (mcnotPerm cs' clast hclast_cs' y)) := by
          intro W y
          refine eval_circuit_perm_of_placeSingle hcompM W t (fun z b ↦ ?_) (fun z ↦ ?_) y
          · ext i
            by_cases hi : i = clast
            · subst hi
              rw [mcnotPerm_apply, Function.update_self, Function.update_of_ne hclast_t,
                Function.update_of_ne hclast_t, mcnotPerm_apply, Function.update_self]
              congr 2
              apply propext
              refine forall_congr' fun r ↦ ?_
              have hrt : cs' r ≠ t := fun h ↦ ht_cs' ⟨r, h⟩
              simp [hrt]
            · by_cases hit : i = t
              · subst hit
                rw [mcnotPerm_apply, Function.update_of_ne hclast_t.symm, Function.update_self,
                  Function.update_self]
              · rw [mcnotPerm_apply, Function.update_of_ne hi, Function.update_of_ne hit,
                  Function.update_of_ne hit, mcnotPerm_apply, Function.update_of_ne hi]
          · rw [mcnotPerm_apply, Function.update_of_ne hclast_t.symm]
        have hM_sq : mcnotPerm cs' clast hclast_cs' (mcnotPerm cs' clast hclast_cs' x) = x := by
          have h := congrArg (fun p : Equiv.Perm (Fin n → Bool) ↦ p x)
            (mcnotPerm_sq cs' clast hclast_cs')
          exact h
        have hM_clast : mcnotPerm cs' clast hclast_cs' x clast =
            xor (x clast) (decide (∀ i : Fin m, x (cs' i) = true)) := by
          rw [mcnotPerm_apply, Function.update_self]
        have hall_iff : (∀ i : Fin (k' + 1 + 1), x (cs i) = true) ↔
            ((∀ i : Fin m, x (cs' i) = true) ∧ x clast = true) := by
          constructor
          · intro h
            exact ⟨fun i ↦ h ⟨i.val, by omega⟩, h ⟨m, by omega⟩⟩
          · rintro ⟨h1, h2⟩ i
            by_cases hi : i.val < m
            · exact h1 ⟨i.val, hi⟩
            · have : i = ⟨m, by omega⟩ := Fin.ext (show i.val = m by dsimp only [m]; omega)
              rwa [this]
        have hphase_eq :
            Complex.exp (Complex.I * ((Real.pi - Real.pi / (2 : ℝ) ^ (j + 1) / 4 : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ (j + 1) / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (φrec : ℂ))) =
              Complex.exp (Complex.I * ((Real.pi + φrec : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        simp only [Circuit.eval_append]
        dsimp only [Gpos, Gneg]
        rw [eval_ctrlVSec4Pos_of_placeSingle, eval_placeControlled_of_placeSingle]
        by_cases hA : ∀ i : Fin m, x (cs' i) = true
        · have hdecT : decide (∀ i : Fin m, x (cs' i) = true) = true := decide_eq_true hA
          have hA' : ∀ i : Fin (k' + 1), x (cs' i) = true := hA
          by_cases hb : x clast = true
          · simp only [hb, ↓reduceIte, map_smul]
            rw [hM_comm, eval_ctrlVSec4Neg_of_placeSingle, eval_placeControlled_of_placeSingle,
              hM_clast, hb, hdecT]
            simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, map_smul]
            rw [hM_comm, hM_sq, hevalrec]
            simp only [hA', hall_iff.mpr ⟨hA, hb⟩, implies_true, ↓reduceIte, ← mul_assoc,
              gateV_succ_sq, smul_smul, hphase_eq]
          · have hbf : x clast = false := Bool.eq_false_iff.mpr hb
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, map_smul]
            rw [hM_comm, eval_ctrlVSec4Neg_of_placeSingle, eval_placeControlled_of_placeSingle,
              hM_clast, hbf, hdecT]
            simp only [Bool.false_xor, ↓reduceIte, map_smul]
            rw [hM_comm, hM_sq, hevalrec]
            have hnot : ¬∀ i : Fin (k' + 1 + 1), x (cs i) = true := by
              rw [hall_iff]; intro h; exact hb h.2
            simp only [hA', hnot, implies_true, ↓reduceIte, ← mul_assoc, mul_inv_cancel, one_mul,
              smul_smul, hphase_eq]
        · have hdecF : decide (∀ i : Fin m, x (cs' i) = true) = false := decide_eq_false hA
          have hA' : ¬∀ i : Fin (k' + 1), x (cs' i) = true := hA
          have hnot : ¬∀ i : Fin (k' + 1 + 1), x (cs i) = true := by
            rw [hall_iff]; intro h; exact hA h.1
          by_cases hb : x clast = true
          · simp only [hb, ↓reduceIte, map_smul]
            rw [hM_comm, eval_ctrlVSec4Neg_of_placeSingle, eval_placeControlled_of_placeSingle,
              hM_clast, hb, hdecF]
            simp only [Bool.xor_false, ↓reduceIte, ← mul_assoc, inv_mul_cancel, one_mul, map_smul]
            rw [hM_comm, hM_sq, hevalrec]
            simp only [hA', hnot, ↓reduceIte, smul_smul, hphase_eq]
          · have hbf : x clast = false := Bool.eq_false_iff.mpr hb
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, map_smul]
            rw [hM_comm, eval_ctrlVSec4Neg_of_placeSingle, eval_placeControlled_of_placeSingle,
              hM_clast, hbf, hdecF]
            simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, map_smul]
            rw [hM_comm, hM_sq, hevalrec]
            simp only [hA', hnot, ↓reduceIte, smul_smul, hphase_eq]

/-! ### Lemma 3 (zero-ancilla `C^{n-1} NOT`, `main.tex:200-212`) -/

/-- **Lemma 3 (Part 2, `C^{n-1} NOT`, `main.tex:200-207`)**: over `mainGateLibrary n` (`n ≥ 1`),
any `C^{n-1} NOT` gate is implemented exactly (zero ancillas, exact global phase `1`) in at most
`40 * n ^ 2` elementary gates. -/
theorem mcnot_cost_full_main {n : ℕ} (hn : 1 ≤ n) (cs : Fin (n - 1) ↪ Fin n) (t : Fin n)
    (ht : t ∉ Set.range cs) :
    ∃ C : Circuit n, C.IsOver (mainGateLibrary n) ∧ C.length ≤ 40 * n ^ 2 ∧
      ComputesPerm C (mcnotPerm cs t ht) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨[placeNot t], ?_, by norm_num, ?_⟩
    · intro g hg
      rw [List.mem_singleton.mp hg, placeNot_sig]
      exact not_mem_mainGateLibrary 1
    · apply computesPerm_singleton
      intro x
      rw [eval_placeNot_ket]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [mcnotPerm_apply, notPerm_apply]
      · simp [mcnotPerm_apply, notPerm_apply, hi]
  · have hk : 1 ≤ n - 1 := by omega
    rcases ctrlV_main_aux (n := n) (n - 1) hk 0 (by omega) cs t ht with ⟨C, hL, hlen, heval⟩
    have hsub : n - 1 ≤ n := Nat.sub_le n 1
    refine ⟨C, hL, le_trans hlen (by nlinarith), ?_⟩
    rw [computesPerm_iff]
    intro x
    have h := heval 1 x
    rw [eval_placeSingle_one, mul_one, gateV_zero, eval_placeSingle_not] at h
    rw [h]
    by_cases hall : ∀ i : Fin (n - 1), x (cs i) = true
    · simp only [hall, implies_true, ↓reduceIte]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [mcnotPerm_apply, notPerm_apply, hall]
      · simp [mcnotPerm_apply, notPerm_apply, hi]
    · simp only [hall, ↓reduceIte]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [mcnotPerm_apply, hall]
      · simp [mcnotPerm_apply, hi]

/-- **Lemma 3 (Part 2, general `C^{n-1} NOT`, `main.tex:200-212`)**: over `mainGateLibrary n`
(`n ≥ 1`), any general `C^{n-1} NOT` gate is implemented exactly in at most `42 * n ^ 2` gates. -/
theorem generalMcnot_cost_full_main {n : ℕ} (hn : 1 ≤ n) (cs : Fin (n - 1) ↪ Fin n)
    (pol : Fin (n - 1) → Bool) (t : Fin n) (ht : t ∉ Set.range cs) :
    ∃ C : Circuit n, C.IsOver (mainGateLibrary n) ∧ C.length ≤ 42 * n ^ 2 ∧
      ComputesPerm C (generalMcnotPerm cs pol t ht) := by
  rcases mcnot_cost_full_main hn cs t ht with ⟨C, hL, hlen, hcomp⟩
  rcases generalMcnot_of_mcnot (not_mem_mainGateLibrary n) cs pol t ht hL hcomp with
    ⟨D, hLD, hlenD, hcompD⟩
  have hsub : n - 1 ≤ n := Nat.sub_le n 1
  exact ⟨D, hLD, by nlinarith, hcompD⟩

/-- Section 4 companion of Lemma 3 (`C^{n-1} NOT`, up to global phase): over `sec4GateLibrary`
(`n ≥ 1`), any general `C^{n-1} NOT` gate is implemented up to global phase in at most `62 * n ^ 2`
elementary gates. -/
theorem generalMcnot_cost_full_sec4 {n : ℕ} (hn : 1 ≤ n) (cs : Fin (n - 1) ↪ Fin n)
    (pol : Fin (n - 1) → Bool) (t : Fin n) (ht : t ∉ Set.range cs) :
    ∃ C : Circuit n, C.IsOver sec4GateLibrary ∧ C.length ≤ 62 * n ^ 2 ∧
      ComputesPermUpToPhase C (generalMcnotPerm cs pol t ht) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨[placeNot t], ?_, by norm_num, ?_⟩
    · intro g hg
      rw [List.mem_singleton.mp hg, placeNot_sig]
      exact not_mem_sec4GateLibrary
    · apply ComputesPerm.toUpToPhase
      apply computesPerm_singleton
      intro x
      rw [eval_placeNot_ket]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [generalMcnotPerm_apply, notPerm_apply]
      · simp [generalMcnotPerm_apply, notPerm_apply, hi]
  · have hk : 1 ≤ n - 1 := by omega
    rcases ctrlV_sec4_aux (n := n) (n - 1) hk 0 (by omega) cs t ht with ⟨C, φ, hL, hlen, heval⟩
    have hcomp : ComputesPermUpToPhase C (mcnotPerm cs t ht) := by
      rw [computesPermUpToPhase_iff]
      refine ⟨φ, fun x ↦ ?_⟩
      have h := heval 1 x
      rw [eval_placeSingle_one, mul_one, gateV_zero, eval_placeSingle_not] at h
      rw [h]
      congr 1
      by_cases hall : ∀ i : Fin (n - 1), x (cs i) = true
      · simp only [hall, implies_true, ↓reduceIte]
        congr 1; ext i
        by_cases hi : i = t
        · subst hi; simp [mcnotPerm_apply, notPerm_apply, hall]
        · simp [mcnotPerm_apply, notPerm_apply, hi]
      · simp only [hall, ↓reduceIte]
        congr 1; ext i
        by_cases hi : i = t
        · subst hi; simp [mcnotPerm_apply, hall]
        · simp [mcnotPerm_apply, hi]
    rcases generalMcnot_of_mcnot_upToPhase not_mem_sec4GateLibrary cs pol t ht hL hcomp with
      ⟨D, hLD, hlenD, hcompD⟩
    have hsub : n - 1 ≤ n := Nat.sub_le n 1
    exact ⟨D, hLD, by nlinarith, hcompD⟩

/-! ### Lemma 4 (`\label{lemma2.2}`, `main.tex:221-242`): swapping two distinct basis states -/

private lemma fanoutCnot_circuit {n : ℕ} (t : Fin n) (mask : Fin n → Bool) (hmt : mask t = false) :
    ∃ (E : Circuit n) (e : Equiv.Perm (Fin n → Bool)),
      E.IsOver {⟨2, Gate.cnot⟩} ∧ E.length ≤ n ∧ ComputesPerm E e ∧
      (∀ x i, e x i = xor (x i) (x t && mask i)) := by
  let wires : List (Fin n) := (List.finRange n).filter (fun s ↦ mask s)
  have hnd : wires.Nodup := (List.nodup_finRange n).filter _
  have hnt : t ∉ wires := by
    simp [wires, hmt]
  have haux : ∀ (l : List (Fin n)), l.Nodup → t ∉ l →
      ∃ (E : Circuit n) (e : Equiv.Perm (Fin n → Bool)),
        E.IsOver {⟨2, Gate.cnot⟩} ∧ E.length = l.length ∧ ComputesPerm E e ∧
        (∀ x i, e x i = xor (x i) (x t && decide (i ∈ l))) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      refine ⟨[], 1, fun _ h ↦ False.elim (List.not_mem_nil h), rfl, computesPerm_nil n,
        fun x i ↦ by simp⟩
    | cons s rest ih =>
      intro hnod hnot
      rw [List.nodup_cons] at hnod
      have hts : t ≠ s := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
      have hnot' : t ∉ rest := fun h ↦ hnot (List.mem_cons_of_mem s h)
      rcases ih hnod.2 hnot' with ⟨Er, er, hLr, hlenr, hcompr, hactr⟩
      let g := placeCnot t s hts
      refine ⟨g :: Er, er * cnotPerm t s hts, ?_, by simp [hlenr],
        (computesPerm_singleton (eval_placeCnot_ket t s hts)).append hcompr, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · dsimp only [g]; rw [placeCnot_sig]; rfl
        · exact hLr u hu
      · intro x i
        change er (cnotPerm t s hts x) i = _
        rw [hactr]
        have hct : cnotPerm t s hts x t = x t := by simp [cnotPerm_apply, hts]
        rw [hct]
        by_cases his : i = s
        · subst his
          simp [cnotPerm_apply, hnod.1]
        · simp [cnotPerm_apply, his]
  rcases haux wires hnd hnt with ⟨E, e, hL, hlen, hcomp, hact⟩
  refine ⟨E, e, hL, ?_, hcomp, fun x i ↦ ?_⟩
  · rw [hlen]
    calc wires.length ≤ (List.finRange n).length := List.length_filter_le _ _
      _ = n := List.length_finRange
  · rw [hact]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp [wires, List.mem_finRange]

private lemma swap_two_states_aux {n : ℕ} (a b : Fin n → Bool) (hab : a ≠ b) :
    ∃ (t : Fin n) (cs : Fin (n - 1) ↪ Fin n) (ht : t ∉ Set.range cs)
      (E : Circuit n) (e : Equiv.Perm (Fin n → Bool)),
      E.IsOver {⟨2, Gate.cnot⟩} ∧ E.length ≤ n ∧ ComputesPerm E e ∧
      e * generalMcnotPerm cs (fun j ↦ e a (cs j)) t ht * e = Equiv.swap a b := by
  have hex : ∃ t : Fin n, a t ≠ b t := by
    by_contra h
    push Not at h
    exact hab (funext h)
  rcases hex with ⟨t, hatb⟩
  let mask : Fin n → Bool := fun s ↦ decide (s ≠ t ∧ a s ≠ b s)
  have hmt : mask t = false := by simp [mask]
  rcases fanoutCnot_circuit t mask hmt with ⟨E, e, hLE, hlenE, hcompE, hactE⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; exact Fin.elim0 t
  let cs : Fin (n - 1) ↪ Fin n :=
    ⟨fun j ↦ if hj : j.val < t.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩, by
      intro x y hxy
      by_cases hx : x.val < t.val <;> by_cases hy : y.val < t.val
      · simp only [hx, hy, ↓reduceDIte] at hxy
        exact Fin.ext (Fin.mk.inj hxy)
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have := Fin.mk.inj hxy; omega
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have := Fin.mk.inj hxy; omega
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have := Fin.mk.inj hxy; omega⟩
  have ht : t ∉ Set.range cs := by
    rintro ⟨j, hjt_eq⟩
    have h1 : (cs j).val = t.val := congrArg Fin.val hjt_eq
    by_cases hlt : j.val < t.val
    · have h2 : (cs j).val = j.val := by
        change (if hj : j.val < t.val then (⟨j.val, by omega⟩ : Fin n) else
          ⟨j.val + 1, by omega⟩).val = j.val
        simp only [hlt, ↓reduceDIte]
      omega
    · have h2 : (cs j).val = j.val + 1 := by
        change (if hj : j.val < t.val then (⟨j.val, by omega⟩ : Fin n) else
          ⟨j.val + 1, by omega⟩).val = j.val + 1
        simp only [hlt, ↓reduceDIte]
      omega
  have hsurj : ∀ s : Fin n, s ≠ t → s ∈ Set.range cs := by
    intro s hs
    by_cases hlt : s.val < t.val
    · refine ⟨⟨s.val, by omega⟩, ?_⟩
      change (if h : s.val < t.val then ⟨s.val, by omega⟩ else ⟨s.val + 1, by omega⟩) = s
      simp only [hlt, ↓reduceDIte]
    · have hgt : t.val < s.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (fun h ↦ hs (Fin.ext h.symm))
      refine ⟨⟨s.val - 1, by omega⟩, ?_⟩
      have hnot : ¬s.val - 1 < t.val := by omega
      change (if h : s.val - 1 < t.val then ⟨s.val - 1, by omega⟩
        else ⟨s.val - 1 + 1, by omega⟩) = s
      simp only [hnot, ↓reduceDIte]
      exact Fin.ext (show s.val - 1 + 1 = s.val by omega)
  have he_sq : ∀ x, e (e x) = x := by
    intro x
    ext i
    rw [hactE, hactE, hactE, hmt, Bool.and_false, Bool.xor_false]
    cases x i <;> cases x t <;> cases mask i <;> rfl
  have he_eq : ∀ s : Fin n, s ≠ t → e a s = e b s := by
    intro s hs
    rw [hactE, hactE]
    by_cases habs : a s = b s
    · simp [mask, hs, habs]
    · simp only [mask, hs, habs, ne_eq, not_false_eq_true, and_self, decide_true, Bool.and_true]
      cases ha : a t <;> cases hb : b t <;> cases has : a s <;> cases hbs : b s <;> simp_all
  have he_t : e a t = !e b t := by
    rw [hactE, hactE, hmt, Bool.and_false, Bool.and_false, Bool.xor_false, Bool.xor_false]
    cases ha : a t <;> cases hb : b t <;> simp_all
  have hM : generalMcnotPerm cs (fun j ↦ e a (cs j)) t ht = Equiv.swap (e a) (e b) := by
    ext y i
    by_cases hya : y = e a
    · subst hya
      rw [Equiv.swap_apply_left, generalMcnotPerm_apply]
      by_cases hit : i = t
      · subst hit; simp [he_t]
      · simp [hit, he_eq i hit]
    · by_cases hyb : y = e b
      · subst hyb
        rw [Equiv.swap_apply_right, generalMcnotPerm_apply]
        have hall : ∀ j : Fin (n - 1), e b (cs j) = e a (cs j) := fun j ↦
          (he_eq (cs j) fun h ↦ ht ⟨j, h⟩).symm
        by_cases hit : i = t
        · subst hit; simp [hall, he_t]
        · simp [hit, he_eq i hit]
      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb, generalMcnotPerm_apply]
        have hnot : ¬∀ j : Fin (n - 1), y (cs j) = e a (cs j) := by
          intro hall
          have hagree : ∀ s : Fin n, s ≠ t → y s = e a s := by
            intro s hs
            rcases hsurj s hs with ⟨j, rfl⟩
            exact hall j
          by_cases hyt : y t = e a t
          · apply hya; ext s
            by_cases hs : s = t
            · subst s; exact hyt
            · exact hagree s hs
          · apply hyb; ext s
            by_cases hs : s = t
            · subst s
              cases h1 : y t <;> cases h2 : e b t <;> simp_all
            · rw [hagree s hs, he_eq s hs]
        by_cases hit : i = t
        · subst hit; simp [hnot]
        · simp [hit]
  refine ⟨t, cs, ht, E, e, hLE, hlenE, hcompE, ?_⟩
  rw [hM]
  ext x i
  change e (Equiv.swap (e a) (e b) (e x)) i = Equiv.swap a b x i
  by_cases hxa : x = a
  · subst hxa; rw [Equiv.swap_apply_left, Equiv.swap_apply_left, he_sq]
  · by_cases hxb : x = b
    · subst hxb; rw [Equiv.swap_apply_right, Equiv.swap_apply_right, he_sq]
    · have h1 : e x ≠ e a := fun h ↦ hxa (e.injective h)
      have h2 : e x ≠ e b := fun h ↦ hxb (e.injective h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hxa hxb, he_sq]

/-- **Lemma 4 (`\label{lemma2.2}`, `main.tex:221-242`)**: for any two distinct `n`-bit strings
`a ≠ b`, there exists an `n`-qubit circuit over `mainGateLibrary n` of length at most `44 * n ^ 2`
that exactly swaps `|a⟩` and `|b⟩` and fixes every other basis state. -/
theorem swap_two_states_main {n : ℕ} (a b : Fin n → Bool) (hab : a ≠ b) :
    ∃ C : Circuit n, C.IsOver (mainGateLibrary n) ∧ C.length ≤ 44 * n ^ 2 ∧
      ComputesPerm C (Equiv.swap a b) := by
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact hab (funext fun i ↦ Fin.elim0 i)
  rcases swap_two_states_aux a b hab with ⟨t, cs, ht, E, e, hLE, hlenE, hcompE, hperm⟩
  rcases generalMcnot_cost_full_main hn cs (fun j ↦ e a (cs j)) t ht with ⟨M, hLM, hlenM, hcompM⟩
  have hLE' : E.IsOver (mainGateLibrary n) :=
    isOver_mono (by intro g hg; rw [Set.mem_singleton_iff.mp hg]; exact cnot_mem_mainGateLibrary n)
      hLE
  refine ⟨E ++ M ++ E, isOver_append (isOver_append hLE' hLM) hLE', ?_, ?_⟩
  · rw [List.length_append, List.length_append]
    nlinarith
  · rw [← hperm]
    exact (hcompE.append hcompM).append hcompE

/-- **Lemma 4 (Section 4 gate library companion)**: for any two distinct `n`-bit strings `a ≠ b`,
there exists an `n`-qubit circuit over `sec4GateLibrary` of length at most `64 * n ^ 2` computing
`Equiv.swap a b` up to global phase (hence with deterministic measurement outcome `Equiv.swap a b x`
on every basis state `|x⟩`). -/
theorem swap_two_states_sec4 {n : ℕ} (a b : Fin n → Bool) (hab : a ≠ b) :
    ∃ C : Circuit n, C.IsOver sec4GateLibrary ∧ C.length ≤ 64 * n ^ 2 ∧
      ComputesPermUpToPhase C (Equiv.swap a b) := by
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact hab (funext fun i ↦ Fin.elim0 i)
  rcases swap_two_states_aux a b hab with ⟨t, cs, ht, E, e, hLE, hlenE, hcompE, hperm⟩
  rcases generalMcnot_cost_full_sec4 hn cs (fun j ↦ e a (cs j)) t ht with ⟨M, hLM, hlenM, hcompM⟩
  have hLE' : E.IsOver sec4GateLibrary :=
    isOver_mono
      (by intro g hg; rw [Set.mem_singleton_iff.mp hg]; exact cnot_mem_sec4GateLibrary) hLE
  refine ⟨E ++ M ++ E, isOver_append (isOver_append hLE' hLM) hLE', ?_, ?_⟩
  · rw [List.length_append, List.length_append]
    nlinarith
  · rw [← hperm]
    exact (hcompE.toUpToPhase.append hcompM).append hcompE.toUpToPhase

end

end Papers.arxiv_2302_06074
