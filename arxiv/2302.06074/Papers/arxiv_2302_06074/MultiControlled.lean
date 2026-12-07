module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Wu Lvzhou Li, "Asymptotically optimal
   synthesis of reversible circuits", arXiv:2302.06074v3, https://arxiv.org/abs/2302.06074, DOI:
   https://doi.org/10.1016/j.ic.2024.105235. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06074.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Cost Multi-Controlled NOT Gates (Lemma 4, `m ≤ n - 2`)

This module formalizes the constant-cost Toffoli decompositions and linear-cost multi-controlled
`NOT` (`C^m NOT` and general `C^m NOT`, `m ≤ n - 2`) part of Lemma 4 (`main.tex:200-212`) of
arXiv:2302.06074v3 ("Asymptotically optimal synthesis of reversible circuits" by Xian Wu Lvzhou
Li), proved unconditionally under standard Lean axioms. The zero-ancilla `C^{n-1} NOT`
construction and Lemma 5 (`swap_two_states_*`) live in `FullControlSwap.lean`.

## Main results

* `Papers.arxiv_2302_06074.toffoli_main_synthesis`: exact 5-gate Barenco Toffoli decomposition
  over `mainGateLibrary n` (`n ≥ 3`).
* `Papers.arxiv_2302_06074.toffoli_sec4_synthesis`: exact 7-gate Barenco Toffoli decomposition
  over `sec4GateLibrary`.
* `Papers.arxiv_2302_06074.toffoli_cliffordT_synthesis`: exact 25-gate Clifford+T Toffoli
  decomposition over `{S, T, H, CNOT} ⊆ mainGateLibrary n` (`main.tex:204`).
* `Papers.arxiv_2302_06074.mcnot_cost_half_ancilla`,
  `Papers.arxiv_2302_06074.mcnot_cost_linear`: Barenco Lemmas 7.2 and 7.3 giving linear-cost
  `C^m NOT` circuits (`m ≤ n - 2`) from any constant-cost Toffoli synthesizer.
* `Papers.arxiv_2302_06074.mcnot_cost_linear_main`,
  `Papers.arxiv_2302_06074.generalMcnot_cost_linear_main`,
  `Papers.arxiv_2302_06074.generalMcnot_cost_half_sec4`,
  `Papers.arxiv_2302_06074.generalMcnot_cost_linear_sec4`: linear-cost `C^m NOT` and general
  `C^m NOT` gates (`m ≤ n - 2`) over `mainGateLibrary n` and `sec4GateLibrary`.
-/

namespace Papers.arxiv_2302_06074

open Cslib.Quantum

public section

/-! ### Single-qubit and controlled-gate composition helpers -/

/-- `placeSingle 1 t` acts as the identity on computational basis kets. -/
theorem eval_placeSingle_one {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (placeSingle (1 : Gate 1) t).eval (ket x) = ket x := by
  rw [PlacedGate.eval, placeSingle_matrix_one, unitaryEquiv_one]

/-- `placeSingle Gate.not t` flips bit `t` on computational basis kets. -/
theorem eval_placeSingle_not {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (placeSingle Gate.not t).eval (ket x) = ket (notPerm t x) := by
  rw [← placeNot_eq_placeSingle]
  exact eval_placeNot_ket t x

/-- Composing two `placeSingle` gates on the same wire `t` multiplies their `1`-qubit matrices. -/
theorem eval_placeSingle_of_placeSingle {n : ℕ} (U V : Gate 1) (t : Fin n)
    (x : Fin n → Bool) :
    (placeSingle U t).eval ((placeSingle V t).eval (ket x)) =
      (placeSingle (U * V) t).eval (ket x) := by
  rw [PlacedGate.eval, PlacedGate.eval, ← unitaryEquiv_mul, placeSingle_matrix_mul]
  rfl

/-- Applying `placeControlled U c t h` after `placeSingle V t` multiplies `V` on the left by `U`
iff bit `c` is `true`. -/
theorem eval_placeControlled_of_placeSingle {n : ℕ} (U V : Gate 1) (c t : Fin n)
    (h : c ≠ t) (x : Fin n → Bool) :
    (placeControlled U c t h).eval ((placeSingle V t).eval (ket x)) =
      if x c then (placeSingle (U * V) t).eval (ket x) else (placeSingle V t).eval (ket x) := by
  rw [eval_placeSingle_ket_eq_sum V t x]
  simp only [map_add, map_smul]
  cases hxc : x c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : (Function.update x t false) c = false := by simp [h, hxc]
    have h1 : (Function.update x t true) c = false := by simp [h, hxc]
    rw [eval_placeControlled_ket_false U c t h _ h0,
      eval_placeControlled_ket_false U c t h _ h1, ← eval_placeSingle_ket_eq_sum]
  · simp only [↓reduceIte]
    have h0 : (Function.update x t false) c = true := by simp [h, hxc]
    have h1 : (Function.update x t true) c = true := by simp [h, hxc]
    rw [eval_placeControlled_ket_true U c t h _ h0,
      eval_placeControlled_ket_true U c t h _ h1]
    simp only [← map_smul, ← map_add, ← eval_placeSingle_ket_eq_sum]
    exact eval_placeSingle_of_placeSingle U V t x

/-- Any permutation circuit that fixes wire `t` and does not depend on wire `t` commutes with
`placeSingle U t`. -/
theorem eval_circuit_perm_of_placeSingle {n : ℕ} {C : Circuit n}
    {f : Equiv.Perm (Fin n → Bool)} (hC : ComputesPerm C f) (U : Gate 1) (t : Fin n)
    (hf : ∀ x b, f (Function.update x t b) = Function.update (f x) t b)
    (hft : ∀ x, f x t = x t) (x : Fin n → Bool) :
    C.eval ((placeSingle U t).eval (ket x)) = (placeSingle U t).eval (ket (f x)) := by
  rw [eval_placeSingle_ket_eq_sum U t x]
  simp only [map_add, map_smul, hC.eval_ket, hf, ← hft x]
  rw [← eval_placeSingle_ket_eq_sum U t (f x)]

private lemma eval_placeCnot_of_placeSingle {n : ℕ} (U : Gate 1) (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (x : Fin n → Bool) :
    (placeCnot c₁ c₂ h₁₂).eval ((placeSingle U t).eval (ket x)) =
      (placeSingle U t).eval (ket (cnotPerm c₁ c₂ h₁₂ x)) := by
  have h1 : ComputesPerm [placeCnot c₁ c₂ h₁₂] (cnotPerm c₁ c₂ h₁₂) :=
    computesPerm_singleton (eval_placeCnot_ket c₁ c₂ h₁₂)
  have h := eval_circuit_perm_of_placeSingle h1 U t
    (fun y b ↦ by
      ext i
      by_cases hi : i = t
      · subst hi; simp [cnotPerm_apply, h₂t.symm]
      · by_cases hi2 : i = c₂
        · subst hi2; simp [cnotPerm_apply, hi, h₁t]
        · simp [cnotPerm_apply, hi, hi2])
    (fun y ↦ by simp [cnotPerm_apply, h₂t.symm]) x
  simpa only [Circuit.eval_cons, Circuit.eval_nil] using h

/-- Diagonal action of `placeSingle (gatePhase φ) w` on basis kets. -/
theorem eval_placeSingle_phase_ket {n : ℕ} (φ : ℝ) (w : Fin n) (x : Fin n → Bool) :
    (placeSingle (gatePhase φ) w).eval (ket x) =
      (if x w then Complex.exp (Complex.I * (φ : ℂ)) else 1) • ket x := by
  rw [eval_placeSingle_ket_eq_sum]
  cases hxw : x w
  · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, gatePhase_apply, zero_smul,
      add_zero, one_smul]
    congr 1
    ext i
    by_cases hi : i = w
    · subst hi; simp [hxw]
    · simp [hi]
  · simp only [Bool.false_eq_true, ↓reduceIte, gatePhase_apply, zero_smul, zero_add]
    congr 2
    ext i
    by_cases hi : i = w
    · subst hi; simp [hxw]
    · simp [hi]

/-- Diagonal action of `placeSingle (gateRz θ) w` on basis kets. -/
theorem eval_placeSingle_rz_ket {n : ℕ} (θ : ℝ) (w : Fin n) (x : Fin n → Bool) :
    (placeSingle (gateRz θ) w).eval (ket x) =
      (if x w then Complex.exp (Complex.I * ((θ : ℂ) / 2))
       else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) • ket x := by
  rw [eval_placeSingle_ket_eq_sum]
  cases hxw : x w
  · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, gateRz_apply, zero_smul,
      add_zero]
    congr 2
    ext i
    by_cases hi : i = w
    · subst hi; simp [hxw]
    · simp [hi]
  · simp only [Bool.false_eq_true, ↓reduceIte, gateRz_apply, zero_smul, zero_add]
    congr 2
    ext i
    by_cases hi : i = w
    · subst hi; simp [hxw]
    · simp [hi]

private lemma three_le_of_distinct3 {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ n := by
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hle : ({a, b, c} : Finset (Fin n)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [hcard, Fintype.card_fin] at hle
  exact hle

/-! ### Constant-cost Toffoli decompositions -/

/-- Exact 5-gate Barenco Toffoli circuit over `mainGateLibrary n` (`cV_1, CNOT, cV_1†, CNOT, cV_1`).
-/
@[nolint defsWithUnderscore]
noncomputable def toffoliCircuitMain {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : Circuit n :=
  [ placeControlled (gateV 1) c₂ t h₂t,
    placeCnot c₁ c₂ h₁₂,
    placeControlled (gateV 1)⁻¹ c₂ t h₂t,
    placeCnot c₁ c₂ h₁₂,
    placeControlled (gateV 1) c₁ t h₁t ]

/-- **5-gate Barenco Toffoli synthesis over `mainGateLibrary n`**: exact (`ComputesPerm`) with
length `5`. -/
theorem toffoli_main_synthesis {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (toffoliCircuitMain c₁ c₂ t h₁₂ h₁t h₂t).IsOver (mainGateLibrary n) ∧
    (toffoliCircuitMain c₁ c₂ t h₁₂ h₁t h₂t).length = 5 ∧
    ComputesPerm (toffoliCircuitMain c₁ c₂ t h₁₂ h₁t h₂t) (toffoliPerm c₁ c₂ t h₁t h₂t) := by
  have hn3 : 3 ≤ n := three_le_of_distinct3 h₁₂ h₁t h₂t
  refine ⟨?_, rfl, ?_⟩
  · intro g hg
    simp only [toffoliCircuitMain, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · rw [placeControlled_sig]; exact controlled_gateV_mem_mainGateLibrary le_rfl (by omega)
    · rw [placeCnot_sig]; exact cnot_mem_mainGateLibrary n
    · rw [placeControlled_sig]; exact controlled_gateV_inv_mem_mainGateLibrary le_rfl (by omega)
    · rw [placeCnot_sig]; exact cnot_mem_mainGateLibrary n
    · rw [placeControlled_sig]; exact controlled_gateV_mem_mainGateLibrary le_rfl (by omega)
  · rw [computesPerm_iff]
    intro x
    have hv2 : gateV 1 * gateV 1 = Gate.not := by
      have h := gateV_succ_sq 0
      rw [gateV_zero] at h
      exact h
    simp only [toffoliCircuitMain, Circuit.eval_cons, Circuit.eval_nil]
    rw [← eval_placeSingle_one t x, eval_placeControlled_of_placeSingle]
    have hc1 : cnotPerm c₁ c₂ h₁₂ x c₁ = x c₁ := by simp [cnotPerm_apply, h₁₂]
    have hc2 : cnotPerm c₁ c₂ h₁₂ x c₂ = xor (x c₂) (x c₁) := by simp [cnotPerm_apply]
    have hinv : cnotPerm c₁ c₂ h₁₂ (cnotPerm c₁ c₂ h₁₂ x) = x := by
      ext i
      by_cases hi : i = c₂
      · subst hi; simp [cnotPerm_apply, h₁₂]
      · simp [cnotPerm_apply, hi]
    cases hx1 : x c₁ <;> cases hx2 : x c₂
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eval_placeCnot_of_placeSingle _ c₁ c₂ t h₁₂ h₁t h₂t, eval_placeControlled_of_placeSingle]
      simp only [hc2, hx1, hx2, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
      rw [eval_placeCnot_of_placeSingle _ c₁ c₂ t h₁₂ h₁t h₂t, hinv,
        eval_placeControlled_of_placeSingle]
      simp only [hx1, Bool.false_eq_true, ↓reduceIte, eval_placeSingle_one]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [toffoliPerm_apply, hx1]
      · simp [toffoliPerm_apply, hi]
    · simp only [↓reduceIte, mul_one]
      rw [eval_placeCnot_of_placeSingle _ c₁ c₂ t h₁₂ h₁t h₂t, eval_placeControlled_of_placeSingle]
      simp only [hc2, hx1, hx2, Bool.xor_false, ↓reduceIte, inv_mul_cancel]
      rw [eval_placeCnot_of_placeSingle _ c₁ c₂ t h₁₂ h₁t h₂t, hinv,
        eval_placeControlled_of_placeSingle]
      simp only [hx1, Bool.false_eq_true, ↓reduceIte, eval_placeSingle_one]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [toffoliPerm_apply, hx1]
      · simp [toffoliPerm_apply, hi]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eval_placeCnot_of_placeSingle _ c₁ c₂ t h₁₂ h₁t h₂t, eval_placeControlled_of_placeSingle]
      simp only [hc2, hx1, hx2, Bool.false_xor, ↓reduceIte, mul_one]
      rw [eval_placeCnot_of_placeSingle _ c₁ c₂ t h₁₂ h₁t h₂t, hinv,
        eval_placeControlled_of_placeSingle]
      simp only [hx1, ↓reduceIte, mul_inv_cancel, eval_placeSingle_one]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [toffoliPerm_apply, hx2]
      · simp [toffoliPerm_apply, hi]
    · simp only [↓reduceIte, mul_one]
      rw [eval_placeCnot_of_placeSingle _ c₁ c₂ t h₁₂ h₁t h₂t, eval_placeControlled_of_placeSingle]
      simp only [hc2, hx1, hx2, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
      rw [eval_placeCnot_of_placeSingle _ c₁ c₂ t h₁₂ h₁t h₂t, hinv,
        eval_placeControlled_of_placeSingle]
      simp only [hx1, ↓reduceIte, hv2, eval_placeSingle_not]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [toffoliPerm_apply, notPerm_apply, hx1, hx2]
      · simp [toffoliPerm_apply, notPerm_apply, hi]

/-- **5-gate Barenco Toffoli synthesis over `{CNOT, controlled-V_1, controlled-V_1†}`**. -/
theorem toffoli_core_isOver {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (toffoliCircuitMain c₁ c₂ t h₁₂ h₁t h₂t).IsOver
      {⟨2, Gate.cnot⟩, ⟨2, Gate.controlled (gateV 1)⟩, ⟨2, Gate.controlled (gateV 1)⁻¹⟩} := by
  intro g hg
  simp only [toffoliCircuitMain, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp [placeControlled_sig, placeCnot_sig]

/-- Exact 7-gate Barenco Toffoli circuit over `sec4GateLibrary`, replacing `cV_1†` with three
applications of `cV_1` (`gateV 1 ^ 3 = (gateV 1)⁻¹`). -/
@[nolint defsWithUnderscore]
noncomputable def toffoliCircuitSec4 {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : Circuit n :=
  [ placeControlled (gateV 1) c₂ t h₂t,
    placeCnot c₁ c₂ h₁₂,
    placeControlled (gateV 1) c₂ t h₂t,
    placeControlled (gateV 1) c₂ t h₂t,
    placeControlled (gateV 1) c₂ t h₂t,
    placeCnot c₁ c₂ h₁₂,
    placeControlled (gateV 1) c₁ t h₁t ]

/-- **7-gate Barenco Toffoli synthesis over `sec4GateLibrary`**: exact (`ComputesPerm`) with
length `7`. -/
theorem toffoli_sec4_synthesis {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (toffoliCircuitSec4 c₁ c₂ t h₁₂ h₁t h₂t).IsOver sec4GateLibrary ∧
    (toffoliCircuitSec4 c₁ c₂ t h₁₂ h₁t h₂t).length = 7 ∧
    ComputesPerm (toffoliCircuitSec4 c₁ c₂ t h₁₂ h₁t h₂t) (toffoliPerm c₁ c₂ t h₁t h₂t) := by
  refine ⟨?_, rfl, ?_⟩
  · intro g hg
    simp only [toffoliCircuitSec4, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [placeControlled_sig]; exact controlled_gateV_one_mem_sec4GateLibrary
    · rw [placeCnot_sig]; exact cnot_mem_sec4GateLibrary
    · rw [placeControlled_sig]; exact controlled_gateV_one_mem_sec4GateLibrary
    · rw [placeControlled_sig]; exact controlled_gateV_one_mem_sec4GateLibrary
    · rw [placeControlled_sig]; exact controlled_gateV_one_mem_sec4GateLibrary
    · rw [placeCnot_sig]; exact cnot_mem_sec4GateLibrary
    · rw [placeControlled_sig]; exact controlled_gateV_one_mem_sec4GateLibrary
  · have hmat : (toffoliCircuitSec4 c₁ c₂ t h₁₂ h₁t h₂t).matrix =
        (toffoliCircuitMain c₁ c₂ t h₁₂ h₁t h₂t).matrix := by
      have h3 : (placeControlled (gateV 1) c₂ t h₂t).matrix *
          ((placeControlled (gateV 1) c₂ t h₂t).matrix *
            (placeControlled (gateV 1) c₂ t h₂t).matrix) =
          (placeControlled (gateV 1)⁻¹ c₂ t h₂t).matrix := by
        rw [placeControlled_matrix_mul, placeControlled_matrix_mul]
        have hv : gateV 1 * (gateV 1 * gateV 1) = (gateV 1)⁻¹ := by
          rw [← gateV_one_pow_three, pow_succ, pow_succ, pow_one, mul_assoc]
        rw [hv]
      simp only [toffoliCircuitSec4, toffoliCircuitMain, Circuit.matrix_cons, Circuit.matrix_nil,
        one_mul]
      calc _ = (placeControlled (gateV 1) c₁ t h₁t).matrix *
              ((placeCnot c₁ c₂ h₁₂).matrix *
                (((placeControlled (gateV 1) c₂ t h₂t).matrix *
                  ((placeControlled (gateV 1) c₂ t h₂t).matrix *
                    (placeControlled (gateV 1) c₂ t h₂t).matrix)) *
                  ((placeCnot c₁ c₂ h₁₂).matrix *
                    (placeControlled (gateV 1) c₂ t h₂t).matrix))) := by simp [mul_assoc]
        _ = _ := by rw [h3]; simp [mul_assoc]
    rw [computesPerm_iff_matrix_eq, hmat, ← computesPerm_iff_matrix_eq]
    exact (toffoli_main_synthesis c₁ c₂ t h₁₂ h₁t h₂t).2.2

/-- Exact 25-gate Clifford+T Toffoli circuit over `{S, T, H, CNOT} ⊆ mainGateLibrary n`
(`main.tex:204`), expanding each `T†` as `[S, S, S, T]`. -/
@[nolint defsWithUnderscore]
noncomputable def toffoliCircuitCliffordT {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : Circuit n :=
  let tDag (w : Fin n) : Circuit n :=
    [placeSingle gateS w, placeSingle gateS w, placeSingle gateS w, placeSingle Gate.phaseT w]
  [placeSingle Gate.hadamard t,
   placeSingle Gate.phaseT c₁,
   placeSingle Gate.phaseT c₂,
   placeSingle Gate.phaseT t,
   placeCnot c₁ c₂ h₁₂] ++
  tDag c₂ ++
  [placeCnot c₂ t h₂t,
   placeSingle Gate.phaseT t,
   placeCnot c₁ c₂ h₁₂,
   placeCnot c₂ t h₂t] ++
  tDag t ++
  [placeCnot c₁ t h₁t,
   placeCnot c₂ t h₂t] ++
  tDag t ++
  [placeCnot c₂ t h₂t,
   placeSingle Gate.hadamard t]

private lemma gateS_cube_mul_T :
    Gate.phaseT * (gateS * (gateS * gateS)) = gatePhase (-(Real.pi / 4)) := by
  apply Subtype.ext
  ext y x
  rw [← gatePhase_pi_div_four, gateS_eq_gatePhase, gatePhase_mul, gatePhase_mul, gatePhase_mul]
  simp only [gatePhase_apply]
  by_cases h : y 0 = x 0
  · simp only [h, ↓reduceIte]
    cases x 0
    · simp
    · simp only [↓reduceIte]
      have harg : Complex.I * (((Real.pi / 4 + (Real.pi / 2 + (Real.pi / 2 + Real.pi / 2)) : ℝ) :
          ℂ)) = (2 * Real.pi : ℂ) * Complex.I + Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  · simp [h]

private lemma eval_tDag_ket {n : ℕ} (w : Fin n) (x : Fin n → Bool) :
    Circuit.eval [placeSingle gateS w, placeSingle gateS w, placeSingle gateS w,
      placeSingle Gate.phaseT w] (ket x) =
      (if x w then Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ)) else 1) • ket x := by
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placeSingle_of_placeSingle, eval_placeSingle_of_placeSingle,
    eval_placeSingle_of_placeSingle, gateS_cube_mul_T, eval_placeSingle_phase_ket]

/-- **Clifford+T Toffoli synthesis (`main.tex:204`)**: every Toffoli gate is implemented exactly
by `25` elementary gates from `{S, T, H, CNOT} ⊆ mainGateLibrary n`. -/
theorem toffoli_cliffordT_synthesis {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (toffoliCircuitCliffordT c₁ c₂ t h₁₂ h₁t h₂t).IsOver
      {⟨1, gateS⟩, ⟨1, Gate.phaseT⟩, ⟨1, Gate.hadamard⟩, ⟨2, Gate.cnot⟩} ∧
    (toffoliCircuitCliffordT c₁ c₂ t h₁₂ h₁t h₂t).length = 25 ∧
    ComputesPerm (toffoliCircuitCliffordT c₁ c₂ t h₁₂ h₁t h₂t) (toffoliPerm c₁ c₂ t h₁t h₂t) := by
  refine ⟨?_, rfl, ?_⟩
  · intro g hg
    simp only [toffoliCircuitCliffordT, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [placeSingle_sig, placeCnot_sig]
  · rw [computesPerm_iff]
    intro x
    let mid : Circuit n :=
      [placeSingle Gate.phaseT c₁, placeSingle Gate.phaseT c₂, placeSingle Gate.phaseT t,
       placeCnot c₁ c₂ h₁₂,
       placeSingle gateS c₂, placeSingle gateS c₂, placeSingle gateS c₂,
       placeSingle Gate.phaseT c₂,
       placeCnot c₂ t h₂t, placeSingle Gate.phaseT t, placeCnot c₁ c₂ h₁₂, placeCnot c₂ t h₂t,
       placeSingle gateS t, placeSingle gateS t, placeSingle gateS t, placeSingle Gate.phaseT t,
       placeCnot c₁ t h₁t, placeCnot c₂ t h₂t,
       placeSingle gateS t, placeSingle gateS t, placeSingle gateS t, placeSingle Gate.phaseT t,
       placeCnot c₂ t h₂t]
    have hccz : ∀ y : Fin n → Bool,
        mid.eval (ket y) = (if y c₁ && y c₂ && y t then (-1 : ℂ) else 1) • ket y := by
      intro y
      have hphase : ∀ b : Bool, (if b then Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) else 1) =
          Complex.exp (Complex.I * ((if b then (1 : ℝ) else 0) * (Real.pi / 4))) := by
        intro b; cases b <;> simp
      have hphaseN : ∀ b : Bool,
          (if b then Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ)) else 1) =
          Complex.exp (Complex.I * ((if b then (-1 : ℝ) else 0) * (Real.pi / 4))) := by
        intro b; cases b <;> simp
      have hT : ∀ (w : Fin n) (z : Fin n → Bool),
          (placeSingle Gate.phaseT w).eval (ket z) =
            (if z w then Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) else 1) • ket z := by
        intro w z
        rw [← gatePhase_pi_div_four, eval_placeSingle_phase_ket]
      have htd : ∀ (w : Fin n) (z : Fin n → Bool),
          (placeSingle Gate.phaseT w).eval
            ((placeSingle gateS w).eval
              ((placeSingle gateS w).eval ((placeSingle gateS w).eval (ket z)))) =
            (if z w then Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ)) else 1) • ket z := by
        intro w z
        simpa [Circuit.eval_cons, Circuit.eval_nil] using eval_tDag_ket w z
      let y1 := cnotPerm c₁ c₂ h₁₂ y
      let y2 := cnotPerm c₂ t h₂t y1
      let y3 := cnotPerm c₁ c₂ h₁₂ y2
      let y4 := cnotPerm c₂ t h₂t y3
      let y5 := cnotPerm c₁ t h₁t y4
      let y6 := cnotPerm c₂ t h₂t y5
      let y7 := cnotPerm c₂ t h₂t y6
      have hy1_c1 : y1 c₁ = y c₁ := by simp [y1, cnotPerm_apply, h₁₂]
      have hy1_c2 : y1 c₂ = xor (y c₁) (y c₂) := by simp [y1, cnotPerm_apply, Bool.xor_comm]
      have hy1_t : y1 t = y t := by simp [y1, cnotPerm_apply, h₂t.symm]
      have hy2_c1 : y2 c₁ = y c₁ := by simp [y2, cnotPerm_apply, h₁t, hy1_c1]
      have hy2_c2 : y2 c₂ = xor (y c₁) (y c₂) := by simp [y2, cnotPerm_apply, h₂t, hy1_c2]
      have hy2_t : y2 t = xor (xor (y c₁) (y c₂)) (y t) := by
        simp [y2, cnotPerm_apply, hy1_t, hy1_c2, Bool.xor_comm]
      have hy3_c1 : y3 c₁ = y c₁ := by simp [y3, cnotPerm_apply, h₁₂, hy2_c1]
      have hy3_c2 : y3 c₂ = y c₂ := by
        simp only [y3, cnotPerm_apply, Function.update_self, hy2_c2, hy2_c1]
        cases y c₁ <;> cases y c₂ <;> rfl
      have hy3_t : y3 t = xor (xor (y c₁) (y c₂)) (y t) := by
        simp [y3, cnotPerm_apply, h₂t.symm, hy2_t]
      have hy4_c1 : y4 c₁ = y c₁ := by simp [y4, cnotPerm_apply, h₁t, hy3_c1]
      have hy4_c2 : y4 c₂ = y c₂ := by simp [y4, cnotPerm_apply, h₂t, hy3_c2]
      have hy4_t : y4 t = xor (y c₁) (y t) := by
        simp only [y4, cnotPerm_apply, Function.update_self, hy3_t, hy3_c2]
        cases y c₁ <;> cases y c₂ <;> cases y t <;> rfl
      have hy5_c1 : y5 c₁ = y c₁ := by simp [y5, cnotPerm_apply, h₁t, hy4_c1]
      have hy5_c2 : y5 c₂ = y c₂ := by simp [y5, cnotPerm_apply, h₂t, hy4_c2]
      have hy5_t : y5 t = y t := by
        simp only [y5, cnotPerm_apply, Function.update_self, hy4_t, hy4_c1]
        cases y c₁ <;> cases y t <;> rfl
      have hy6_c2 : y6 c₂ = y c₂ := by simp [y6, cnotPerm_apply, h₂t, hy5_c2]
      have hy6_t : y6 t = xor (y c₂) (y t) := by
        simp [y6, cnotPerm_apply, hy5_t, hy5_c2, Bool.xor_comm]
      have hret : y7 = y := by
        ext i
        by_cases hit : i = t
        · subst i
          simp only [y7, cnotPerm_apply, Function.update_self, hy6_t, hy6_c2]
          cases y c₂ <;> cases y t <;> rfl
        · by_cases hi2 : i = c₂
          · subst i; simp [y7, cnotPerm_apply, hit, hy6_c2]
          · simp [y7, y6, y5, y4, y3, y2, y1, cnotPerm_apply, hit, hi2]
      have hstep : mid.eval (ket y) =
          (if y c₁ then Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) else 1) •
          ((if y c₂ then Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) else 1) •
          ((if y t then Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) else 1) •
          ((if xor (y c₁) (y c₂) then Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ)) else 1) •
          ((if xor (xor (y c₁) (y c₂)) (y t) then Complex.exp (Complex.I * (Real.pi / 4 : ℝ))
            else 1) •
          ((if xor (y c₁) (y t) then Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ)) else 1) •
          ((if xor (y c₂) (y t) then Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ)) else 1) •
            ket y)))))) := by
        simp only [mid, Circuit.eval_cons, Circuit.eval_nil, hT, htd, eval_placeCnot_ket, map_smul]
        change _ • (_ • (_ • (_ • (_ • (_ • (_ • ket y7)))))) = _
        rw [hret]
        change (if y c₁ then _ else 1) • ((if y c₂ then _ else 1) • ((if y t then _ else 1) •
          ((if y1 c₂ then _ else 1) • ((if y2 t then _ else 1) • ((if y4 t then _ else 1) •
          ((if y6 t then _ else 1) • ket y)))))) = _
        rw [hy1_c2, hy2_t, hy4_t, hy6_t]
      rw [hstep]
      simp only [smul_smul, hphase, hphaseN, ← Complex.exp_add]
      congr 1
      cases y c₁ <;> cases y c₂ <;> cases y t
      all_goals
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, Bool.and_false,
          Bool.and_true, ↓reduceIte, Bool.false_eq_true]
        first
        | (rw [← Complex.exp_pi_mul_I]; congr 1; push_cast; ring)
        | (rw [← Complex.exp_zero]; congr 1; push_cast; ring)
    have hsplit : toffoliCircuitCliffordT c₁ c₂ t h₁₂ h₁t h₂t =
        [placeSingle Gate.hadamard t] ++ mid ++ [placeSingle Gate.hadamard t] := rfl
    rw [hsplit, Circuit.eval_append, Circuit.eval_append]
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_placeSingle_ket_eq_sum Gate.hadamard t x]
    simp only [map_add, map_smul, hccz]
    have h0 : Function.update x t false c₁ = x c₁ := by simp [h₁t]
    have h1 : Function.update x t false c₂ = x c₂ := by simp [h₂t]
    have h2 : Function.update x t true c₁ = x c₁ := by simp [h₁t]
    have h3 : Function.update x t true c₂ = x c₂ := by simp [h₂t]
    simp only [h0, h1, h2, h3, Function.update_self, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, one_smul]
    cases hx1 : x c₁ <;> cases hx2 : x c₂
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul,
        ← map_smul, ← map_add, ← eval_placeSingle_ket_eq_sum, eval_placeSingle_of_placeSingle,
        Gate.hadamard_mul_self, eval_placeSingle_one]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [toffoliPerm_apply, hx1]
      · simp [toffoliPerm_apply, hi]
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul, ← map_smul, ← map_add,
        ← eval_placeSingle_ket_eq_sum, eval_placeSingle_of_placeSingle, Gate.hadamard_mul_self,
        eval_placeSingle_one]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [toffoliPerm_apply, hx1]
      · simp [toffoliPerm_apply, hi]
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_smul, ← map_smul, ← map_add,
        ← eval_placeSingle_ket_eq_sum, eval_placeSingle_of_placeSingle, Gate.hadamard_mul_self,
        eval_placeSingle_one]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [toffoliPerm_apply, hx2]
      · simp [toffoliPerm_apply, hi]
    · simp only [Bool.and_true, ↓reduceIte]
      have hz_act : ∀ b : Bool,
          (if b then (-1 : ℂ) else 1) • ket (Function.update x t b) =
            (placeSingle Gate.pauliZ t).eval (ket (Function.update x t b)) := by
        intro b
        rw [← gatePhase_pi, eval_placeSingle_phase_ket, Function.update_self]
        cases b
        · simp
        · simp [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      have hcomb :
          (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x t) •
              ket (Function.update x t false) +
            (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x t) •
              ((-1 : ℂ) • ket (Function.update x t true)) =
            (placeSingle Gate.pauliZ t).eval ((placeSingle Gate.hadamard t).eval (ket x)) := by
        rw [eval_placeSingle_ket_eq_sum Gate.hadamard t x, map_add, map_smul, map_smul,
          ← hz_act false, ← hz_act true]
        simp
      have hlhs :
          (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x t) •
              (placeSingle Gate.hadamard t).eval (ket (Function.update x t false)) +
            (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x t) •
              ((-1 : ℂ) • (placeSingle Gate.hadamard t).eval (ket (Function.update x t true))) =
            (placeSingle Gate.hadamard t).eval
              ((placeSingle Gate.pauliZ t).eval ((placeSingle Gate.hadamard t).eval (ket x))) := by
        rw [← hcomb, map_add, map_smul, map_smul, map_smul]
      rw [hlhs, eval_placeSingle_of_placeSingle, eval_placeSingle_of_placeSingle, ← mul_assoc,
        hadamard_mul_pauliZ_mul_hadamard, eval_placeSingle_not]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [toffoliPerm_apply, notPerm_apply, hx1, hx2]
      · simp [toffoliPerm_apply, notPerm_apply, hi]

/-! ### Generic linear-cost `C^m NOT` from any constant-cost Toffoli synthesizer -/

private lemma exists_disjoint_wires {n m k : ℕ} (cs : Fin m ↪ Fin n) (t : Fin n)
    (ht : t ∉ Set.range cs) (hcap : m + 1 + k ≤ n) :
    ∃ ws : Fin k ↪ Fin n, (∀ j, ws j ∉ Set.range cs) ∧ (∀ j, ws j ≠ t) := by
  classical
  let used : Finset (Fin n) := insert t (Finset.univ.image cs)
  have hused : used.card = m + 1 := by
    have ht_not : t ∉ Finset.univ.image cs := by
      intro hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨j, _, rfl⟩
      exact ht ⟨j, rfl⟩
    rw [Finset.card_insert_of_notMem ht_not, Finset.card_image_of_injective _ cs.injective,
      Finset.card_fin]
  let avail : Finset (Fin n) := Finset.univ \ used
  have havail : k ≤ avail.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hused]
    omega
  let e : Fin avail.card ≃ avail := avail.equivFin.symm
  let ws : Fin k ↪ Fin n :=
    ⟨fun j ↦ (e ⟨j.val, Nat.lt_of_lt_of_le j.isLt havail⟩).1, by
      intro a b hab
      have hsub : e ⟨a.val, Nat.lt_of_lt_of_le a.isLt havail⟩ =
          e ⟨b.val, Nat.lt_of_lt_of_le b.isLt havail⟩ := Subtype.ext hab
      have hfin := e.injective hsub
      exact Fin.ext (Fin.mk.inj hfin)⟩
  refine ⟨ws, fun j hj ↦ ?_, fun j hjeq ↦ ?_⟩
  · have hmem : ws j ∈ avail := (e ⟨j.val, Nat.lt_of_lt_of_le j.isLt havail⟩).2
    rw [Finset.mem_sdiff] at hmem
    apply hmem.2
    rcases hj with ⟨i, hi⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  · have hmem : ws j ∈ avail := (e ⟨j.val, Nat.lt_of_lt_of_le j.isLt havail⟩).2
    rw [Finset.mem_sdiff] at hmem
    apply hmem.2
    rw [hjeq]
    exact Finset.mem_insert_self t _

private lemma barenco_vBlock {n m k : ℕ} {L : Set (Σ a, Gate a)} {K : ℕ}
    (hToff : ∀ c₁ c₂ t : Fin n, c₁ ≠ c₂ → ∀ (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t),
      ∃ C : Circuit n, C.IsOver L ∧ C.length ≤ K ∧ ComputesPerm C (toffoliPerm c₁ c₂ t h₁t h₂t))
    (cs : Fin m ↪ Fin n) (ws : Fin k ↪ Fin n)
    (hdisj : ∀ j, ws j ∉ Set.range cs) (hm : k + 2 ≤ m) :
    ∀ r : ℕ, (hr : r < k) →
      ∃ (C : Circuit n) (f : Equiv.Perm (Fin n → Bool)),
        C.IsOver L ∧ C.length ≤ (2 * r + 1) * K ∧ ComputesPerm C f ∧
        (∀ x (i : Fin n), (∀ j : Fin k, j.val ≤ r → i ≠ ws j) → f x i = x i) ∧
        (∀ x (j : Fin k), j.val ≤ r →
          f x (ws j) =
            xor (x (ws j)) (decide (∀ i : Fin m, i.val ≤ j.val + 1 → x (cs i) = true))) := by
  intro r
  induction r with
  | zero =>
    intro hr
    let c0 := cs ⟨0, by omega⟩
    let c1 := cs ⟨1, by omega⟩
    let w0 := ws ⟨0, hr⟩
    have hc01 : c0 ≠ c1 := fun h ↦ by
      have h' : (0 : ℕ) = 1 := congrArg Fin.val (cs.injective h)
      omega
    have hc0w : c0 ≠ w0 := fun h ↦ hdisj ⟨0, hr⟩ ⟨⟨0, by omega⟩, h⟩
    have hc1w : c1 ≠ w0 := fun h ↦ hdisj ⟨0, hr⟩ ⟨⟨1, by omega⟩, h⟩
    rcases hToff c0 c1 w0 hc01 hc0w hc1w with ⟨C, hL, hlen, hcomp⟩
    refine ⟨C, toffoliPerm c0 c1 w0 hc0w hc1w, hL, by simpa using hlen, hcomp, ?_, ?_⟩
    · intro x i hi
      have hiw : i ≠ w0 := hi ⟨0, hr⟩ le_rfl
      simp [toffoliPerm_apply, hiw]
    · intro x j hj
      have hj0 : j = ⟨0, hr⟩ := Fin.ext (show j.val = 0 by omega)
      subst hj0
      rw [toffoliPerm_apply, Function.update_self]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h0, h1⟩ i hi
        have hi_cases : i.val = 0 ∨ i.val = 1 := by omega
        rcases hi_cases with h | h
        · have : i = ⟨0, by omega⟩ := Fin.ext h; rwa [this]
        · have : i = ⟨1, by omega⟩ := Fin.ext h; rwa [this]
      · intro hall
        exact ⟨hall ⟨0, by omega⟩ (Nat.zero_le 1), hall ⟨1, by omega⟩ le_rfl⟩
  | succ r ih =>
    intro hr
    have hr_prev : r < k := by omega
    rcases ih hr_prev with ⟨Cr, fr, hLr, hlenr, hcompr, hfixr, hactr⟩
    let cr2 := cs ⟨r + 2, by omega⟩
    let wr := ws ⟨r, hr_prev⟩
    let wr1 := ws ⟨r + 1, hr⟩
    have hc_wr : cr2 ≠ wr := fun h ↦ hdisj ⟨r, hr_prev⟩ ⟨⟨r + 2, by omega⟩, h⟩
    have hc_wr1 : cr2 ≠ wr1 := fun h ↦ hdisj ⟨r + 1, hr⟩ ⟨⟨r + 2, by omega⟩, h⟩
    have hwr_wr1 : wr ≠ wr1 := fun h ↦ by
      have h' : r = r + 1 := congrArg Fin.val (ws.injective h)
      omega
    rcases hToff cr2 wr wr1 hc_wr hc_wr1 hwr_wr1 with ⟨G, hLG, hlenG, hcompG⟩
    let g := toffoliPerm cr2 wr wr1 hc_wr1 hwr_wr1
    refine ⟨G ++ Cr ++ G, g * fr * g,
      isOver_append (isOver_append hLG hLr) hLG, ?_,
      (hcompG.append hcompr).append hcompG, ?_, ?_⟩
    · rw [List.length_append, List.length_append]
      calc G.length + Cr.length + G.length
          ≤ K + (2 * r + 1) * K + K := by omega
        _ = (2 * (r + 1) + 1) * K := by ring
    · intro x i hi
      have hi_wr1 : i ≠ wr1 := hi ⟨r + 1, hr⟩ le_rfl
      have hfix_r : ∀ y, fr y i = y i := fun y ↦ hfixr y i fun j hj ↦ hi j (by omega)
      change g (fr (g x)) i = x i
      rw [toffoliPerm_apply, Function.update_of_ne hi_wr1, hfix_r, toffoliPerm_apply,
        Function.update_of_ne hi_wr1]
    · intro x j hj
      change g (fr (g x)) (ws j) = _
      by_cases hj_eq : j.val = r + 1
      · have hj' : j = ⟨r + 1, hr⟩ := Fin.ext hj_eq
        subst hj'
        have hfr_cr2 : fr (g x) cr2 = x cr2 := by
          rw [hfixr (g x) cr2 (fun j' _ h ↦ hdisj j' ⟨⟨r + 2, by omega⟩, h⟩),
            toffoliPerm_apply, Function.update_of_ne hc_wr1]
        have hfr_wr1 : fr (g x) wr1 = xor (x wr1) (x cr2 && x wr) := by
          rw [hfixr (g x) wr1 (fun j' hj' h ↦ by
            have h' : r + 1 = j'.val := congrArg Fin.val (ws.injective h)
            omega),
            toffoliPerm_apply, Function.update_self]
        have hfr_wr : fr (g x) wr =
            xor (x wr) (decide (∀ i : Fin m, i.val ≤ r + 1 → x (cs i) = true)) := by
          have hg_wr : g x wr = x wr := by
            rw [toffoliPerm_apply, Function.update_of_ne hwr_wr1]
          have hg_cs : ∀ i : Fin m, g x (cs i) = x (cs i) := fun i ↦ by
            rw [toffoliPerm_apply, Function.update_of_ne (fun h ↦ hdisj ⟨r + 1, hr⟩ ⟨i, h⟩)]
          rw [hactr (g x) ⟨r, hr_prev⟩ le_rfl, hg_wr]
          congr 2
          apply propext
          exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ by rw [hg_cs i]
        change g (fr (g x)) wr1 = _
        rw [toffoliPerm_apply, Function.update_self, hfr_wr1, hfr_cr2, hfr_wr]
        have hcond : (x cr2 && decide (∀ i : Fin m, i.val ≤ r + 1 → x (cs i) = true)) =
            decide (∀ i : Fin m, i.val ≤ r + 1 + 1 → x (cs i) = true) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hc, hall⟩ i hi
            by_cases hi2 : i.val ≤ r + 1
            · exact hall i hi2
            · have : i = ⟨r + 2, by omega⟩ := Fin.ext (show i.val = r + 2 by omega)
              rwa [this]
          · intro hall
            exact ⟨hall ⟨r + 2, by omega⟩ le_rfl, fun i hi ↦ hall i (by omega)⟩
        rw [← hcond]
        cases x wr1 <;> cases x cr2 <;> cases x wr <;>
          cases decide (∀ i : Fin m, i.val ≤ r + 1 → x (cs i) = true) <;> rfl
      · have hj_le : j.val ≤ r := by omega
        have hj_ne : ws j ≠ wr1 := fun h ↦ by
          have h' : j.val = r + 1 := congrArg Fin.val (ws.injective h)
          omega
        have hg_cs : ∀ i : Fin m, g x (cs i) = x (cs i) := fun i ↦ by
          rw [toffoliPerm_apply, Function.update_of_ne (fun h ↦ hdisj ⟨r + 1, hr⟩ ⟨i, h⟩)]
        have hg_ws : g x (ws j) = x (ws j) := by
          rw [toffoliPerm_apply, Function.update_of_ne hj_ne]
        rw [toffoliPerm_apply, Function.update_of_ne hj_ne, hactr (g x) j hj_le, hg_ws]
        congr 2
        apply propext
        exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ by rw [hg_cs i]

/-- **Barenco Lemma 7.2**: given a Toffoli synthesizer of cost `≤ K` over `L` (`K ≥ 1`,
`NOT, CNOT ∈ L`), any `C^m NOT` gate with `2 * m - 1 ≤ n` (`m ≥ 2`, or `m ≤ 1`) is implemented
exactly with at most `(4 * m - 7) * K` gates (for `m ≥ 2`; and `1` gate for `m ≤ 1`). -/
theorem mcnot_cost_half_ancilla {n m : ℕ} {L : Set (Σ a, Gate a)} {K : ℕ}
    (hNot : (⟨1, Gate.not⟩ : Σ a, Gate a) ∈ L)
    (hCnot : (⟨2, Gate.cnot⟩ : Σ a, Gate a) ∈ L)
    (hToff : ∀ c₁ c₂ t : Fin n, c₁ ≠ c₂ → ∀ (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t),
      ∃ C : Circuit n, C.IsOver L ∧ C.length ≤ K ∧ ComputesPerm C (toffoliPerm c₁ c₂ t h₁t h₂t))
    (cs : Fin m ↪ Fin n) (t : Fin n) (ht : t ∉ Set.range cs) (hcap : 2 * m - 1 ≤ n) :
    ∃ C : Circuit n, C.IsOver L ∧
      C.length ≤ (if m ≤ 1 then 1 else (4 * m - 7) * K) ∧
      ComputesPerm C (mcnotPerm cs t ht) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨[placeNot t], ?_, by simp, ?_⟩
    · intro g hg
      rw [List.mem_singleton.mp hg, placeNot_sig]
      exact hNot
    · apply computesPerm_singleton
      intro x
      rw [eval_placeNot_ket]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi; simp [mcnotPerm_apply, notPerm_apply]
      · simp [mcnotPerm_apply, notPerm_apply, hi]
  · by_cases hm1 : m = 1
    · subst hm1
      have hct : cs 0 ≠ t := fun h ↦ ht ⟨0, h⟩
      refine ⟨[placeCnot (cs 0) t hct], ?_, by simp, ?_⟩
      · intro g hg
        rw [List.mem_singleton.mp hg, placeCnot_sig]
        exact hCnot
      · apply computesPerm_singleton
        intro x
        rw [eval_placeCnot_ket]
        congr 1; ext i
        by_cases hi : i = t
        · subst hi
          simp only [cnotPerm_apply, mcnotPerm_apply, Function.update_self]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Fin.forall_fin_one]
        · simp [cnotPerm_apply, mcnotPerm_apply, hi]
    · by_cases hm2 : m = 2
      · subst hm2
        have h01 : cs 0 ≠ cs 1 := fun h ↦ by
          have := cs.injective h; exact absurd this (by decide)
        have h0t : cs 0 ≠ t := fun h ↦ ht ⟨0, h⟩
        have h1t : cs 1 ≠ t := fun h ↦ ht ⟨1, h⟩
        rcases hToff (cs 0) (cs 1) t h01 h0t h1t with ⟨C, hL, hlen, hcomp⟩
        refine ⟨C, hL, by simpa using hlen, ?_⟩
        rw [computesPerm_iff]
        intro x
        rw [hcomp.eval_ket]
        congr 1; ext i
        by_cases hi : i = t
        · subst hi
          simp only [toffoliPerm_apply, mcnotPerm_apply, Function.update_self]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.forall_fin_two]
        · simp [toffoliPerm_apply, mcnotPerm_apply, hi]
      · have hm3 : 3 ≤ m := by omega
        let k := m - 2
        have hk_pos : 1 ≤ k := by omega
        rcases exists_disjoint_wires cs t ht (k := k) (by omega) with ⟨ws, hws_cs, hws_t⟩
        rcases barenco_vBlock hToff cs ws hws_cs (by omega) (k - 1) (by omega) with
          ⟨V, fV, hLV, hlenV, hcompV, hfixV, hactV⟩
        let clast := cs ⟨m - 1, by omega⟩
        let wlast := ws ⟨k - 1, by omega⟩
        have hc_w : clast ≠ wlast := fun h ↦ hws_cs ⟨k - 1, by omega⟩ ⟨⟨m - 1, by omega⟩, h⟩
        have hc_t : clast ≠ t := fun h ↦ ht ⟨⟨m - 1, by omega⟩, h⟩
        have hw_t : wlast ≠ t := hws_t ⟨k - 1, by omega⟩
        rcases hToff clast wlast t hc_w hc_t hw_t with ⟨G, hLG, hlenG, hcompG⟩
        let g := toffoliPerm clast wlast t hc_t hw_t
        have hnot_le1 : ¬m ≤ 1 := by omega
        refine ⟨G ++ V ++ G ++ V,
          isOver_append (isOver_append (isOver_append hLG hLV) hLG) hLV, ?_, ?_⟩
        · simp only [hnot_le1, ↓reduceIte, List.length_append]
          have h1 : 2 * (k - 1) + 1 = 2 * m - 5 := by dsimp only [k]; omega
          rw [h1] at hlenV
          calc G.length + V.length + G.length + V.length
              ≤ K + (2 * m - 5) * K + K + (2 * m - 5) * K := by omega
            _ = (2 + 2 * (2 * m - 5)) * K := by ring
            _ ≤ (4 * m - 7) * K := Nat.mul_le_mul_right K (by omega)
        · have hcomp : ComputesPerm (G ++ V ++ G ++ V) (fV * g * fV * g) :=
            ((hcompG.append hcompV).append hcompG).append hcompV
          rw [computesPerm_iff]
          intro x
          rw [hcomp.eval_ket]
          congr 1
          change fV (g (fV (g x))) = mcnotPerm cs t ht x
          have hfv_t : ∀ y, fV y t = y t := fun y ↦ hfixV y t fun j _ ↦ (hws_t j).symm
          have hfv_cs : ∀ y (i : Fin m), fV y (cs i) = y (cs i) :=
            fun y i ↦ hfixV y (cs i) fun j _ h ↦ hws_cs j ⟨i, h⟩
          have hg_cs : ∀ y (i : Fin m), g y (cs i) = y (cs i) :=
            fun y i ↦ by rw [toffoliPerm_apply, Function.update_of_ne (fun h ↦ ht ⟨i, h⟩)]
          have hg_ws : ∀ y (j : Fin k), g y (ws j) = y (ws j) :=
            fun y j ↦ by rw [toffoliPerm_apply, Function.update_of_ne (hws_t j)]
          ext i
          by_cases hit : i = t
          · subst i
            have hg_t : ∀ y, g y t = xor (y t) (y clast && y wlast) :=
              fun y ↦ by rw [toffoliPerm_apply, Function.update_self]
            rw [hfv_t, hg_t, hfv_t, hg_t, hfv_cs, hg_cs, hactV (g x) ⟨k - 1, by omega⟩ le_rfl,
              hg_ws]
            have hcond : (x clast && decide (∀ r : Fin m, r.val ≤ k - 1 + 1 →
                g x (cs r) = true)) = decide (∀ r : Fin m, x (cs r) = true) := by
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true, decide_eq_true_eq, hg_cs]
              constructor
              · rintro ⟨hl, hall⟩ r
                by_cases hr : r.val ≤ k - 1 + 1
                · exact hall r hr
                · have : r = ⟨m - 1, by omega⟩ :=
                    Fin.ext (show r.val = m - 1 by dsimp only [k] at hr; omega)
                  rwa [this]
              · intro hall
                exact ⟨hall ⟨m - 1, by omega⟩, fun r _ ↦ hall r⟩
            rw [mcnotPerm_apply, Function.update_self, ← hcond]
            cases x t <;> cases x clast <;> cases x wlast <;>
              cases decide (∀ r : Fin m, r.val ≤ k - 1 + 1 → g x (cs r) = true) <;> rfl
          · by_cases hiw : ∃ j : Fin k, i = ws j
            · rcases hiw with ⟨j, rfl⟩
              have hjle : j.val ≤ k - 1 := by omega
              rw [hactV (g (fV (g x))) j hjle, hg_ws, hactV (g x) j hjle, hg_ws]
              have hsame : (∀ r : Fin m, r.val ≤ j.val + 1 → g (fV (g x)) (cs r) = true) ↔
                  (∀ r : Fin m, r.val ≤ j.val + 1 → g x (cs r) = true) := by
                refine forall_congr' fun r ↦ imp_congr_right fun _ ↦ ?_
                rw [hg_cs, hfv_cs, hg_cs]
              rw [decide_eq_decide.mpr hsame, mcnotPerm_apply, Function.update_of_ne hit]
              cases x (ws j) <;>
                cases decide (∀ r : Fin m, r.val ≤ j.val + 1 → g x (cs r) = true) <;> rfl
            · push Not at hiw
              have hfv_i : ∀ y, fV y i = y i := fun y ↦ hfixV y i fun j _ ↦ hiw j
              rw [hfv_i, toffoliPerm_apply, Function.update_of_ne hit, hfv_i, toffoliPerm_apply,
                Function.update_of_ne hit, mcnotPerm_apply, Function.update_of_ne hit]

/-- **Barenco Lemma 7.3**: given a Toffoli synthesizer of cost `≤ K` over `L` (`K ≥ 1`,
`NOT, CNOT ∈ L`), every `C^m NOT` gate with `m ≤ n - 2` (at least one dirty ancilla) is
implemented exactly with at most `(8 * m + 1) * K` gates (and `1` gate for `m ≤ 1`). -/
theorem mcnot_cost_linear {n m : ℕ} {L : Set (Σ a, Gate a)} {K : ℕ} (hK : 1 ≤ K)
    (hNot : (⟨1, Gate.not⟩ : Σ a, Gate a) ∈ L)
    (hCnot : (⟨2, Gate.cnot⟩ : Σ a, Gate a) ∈ L)
    (hToff : ∀ c₁ c₂ t : Fin n, c₁ ≠ c₂ → ∀ (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t),
      ∃ C : Circuit n, C.IsOver L ∧ C.length ≤ K ∧ ComputesPerm C (toffoliPerm c₁ c₂ t h₁t h₂t))
    (cs : Fin m ↪ Fin n) (t : Fin n) (ht : t ∉ Set.range cs) (hm : m + 2 ≤ n) :
    ∃ C : Circuit n, C.IsOver L ∧ C.length ≤ (8 * m + 1) * K ∧
      ComputesPerm C (mcnotPerm cs t ht) := by
  by_cases hhalf : 2 * m - 1 ≤ n
  · rcases mcnot_cost_half_ancilla hNot hCnot hToff cs t ht hhalf with ⟨C, hL, hlen, hcomp⟩
    refine ⟨C, hL, le_trans hlen ?_, hcomp⟩
    split_ifs
    · have : 1 ≤ (8 * m + 1) * K := by nlinarith
      exact this
    · exact Nat.mul_le_mul_right K (by omega)
  · have hm3 : 3 ≤ m := by omega
    rcases exists_disjoint_wires cs t ht (k := 1) (by omega) with ⟨ws, hws_cs, hws_t⟩
    let w : Fin n := ws 0
    have hw_cs : w ∉ Set.range cs := hws_cs 0
    have hw_t : w ≠ t := hws_t 0
    let m₁ : ℕ := m / 2 + 1
    let m₂ : ℕ := m - m₁ + 1
    have hm1_ge : 2 ≤ m₁ := by omega
    have hm2_ge : 2 ≤ m₂ := by omega
    have hcap1 : 2 * m₁ - 1 ≤ n := by omega
    have hcap2 : 2 * m₂ - 1 ≤ n := by omega
    let cs₁ : Fin m₁ ↪ Fin n :=
      ⟨fun i ↦ cs ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (cs.injective h))⟩
    have hw_cs1 : w ∉ Set.range cs₁ := by
      rintro ⟨i, hi⟩
      exact hw_cs ⟨⟨i.val, by omega⟩, hi⟩
    let cs₂ : Fin m₂ ↪ Fin n :=
      ⟨fun i ↦ if hi : i.val = 0 then w else cs ⟨m₁ + (i.val - 1), by omega⟩, by
        intro a b hab
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
        · exact Fin.ext (by omega)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact False.elim (hw_cs ⟨⟨m₁ + (b.val - 1), by omega⟩, hab.symm⟩)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact False.elim (hw_cs ⟨⟨m₁ + (a.val - 1), by omega⟩, hab⟩)
        · simp only [ha, hb, ↓reduceDIte] at hab
          have := Fin.mk.inj (cs.injective hab)
          exact Fin.ext (by omega)⟩
    have ht_cs2 : t ∉ Set.range cs₂ := by
      rintro ⟨i, hi⟩
      change (if h0 : i.val = 0 then w else cs ⟨m₁ + (i.val - 1), by omega⟩) = t at hi
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte] at hi
        exact hw_t hi
      · simp only [hi0, ↓reduceDIte] at hi
        exact ht ⟨⟨m₁ + (i.val - 1), by omega⟩, hi⟩
    rcases mcnot_cost_half_ancilla hNot hCnot hToff cs₁ w hw_cs1 hcap1 with ⟨C₁, hL1, hlen1, hcomp1⟩
    rcases mcnot_cost_half_ancilla hNot hCnot hToff cs₂ t ht_cs2 hcap2 with ⟨C₂, hL2, hlen2, hcomp2⟩
    let f₁ := mcnotPerm cs₁ w hw_cs1
    let f₂ := mcnotPerm cs₂ t ht_cs2
    refine ⟨C₂ ++ C₁ ++ C₂ ++ C₁,
      isOver_append (isOver_append (isOver_append hL2 hL1) hL2) hL1, ?_, ?_⟩
    · have h1 : ¬m₁ ≤ 1 := by omega
      have h2 : ¬m₂ ≤ 1 := by omega
      simp only [h1, h2, ↓reduceIte] at hlen1 hlen2
      rw [List.length_append, List.length_append, List.length_append]
      have hsum : (4 * m₂ - 7) + (4 * m₁ - 7) + (4 * m₂ - 7) + (4 * m₁ - 7) ≤ 8 * m + 1 := by
        dsimp only [m₁, m₂]; omega
      calc C₂.length + C₁.length + C₂.length + C₁.length
          ≤ (4 * m₂ - 7) * K + (4 * m₁ - 7) * K + (4 * m₂ - 7) * K + (4 * m₁ - 7) * K := by omega
        _ = ((4 * m₂ - 7) + (4 * m₁ - 7) + (4 * m₂ - 7) + (4 * m₁ - 7)) * K := by ring
        _ ≤ (8 * m + 1) * K := Nat.mul_le_mul_right K hsum
    · have hcomp : ComputesPerm (C₂ ++ C₁ ++ C₂ ++ C₁) (f₁ * f₂ * f₁ * f₂) :=
        ((hcomp2.append hcomp1).append hcomp2).append hcomp1
      rw [computesPerm_iff]
      intro x
      rw [hcomp.eval_ket]
      congr 1
      change f₁ (f₂ (f₁ (f₂ x))) = mcnotPerm cs t ht x
      have hf1_ne : ∀ y (i : Fin n), i ≠ w → f₁ y i = y i :=
        fun y i hi ↦ by rw [mcnotPerm_apply, Function.update_of_ne hi]
      have hf2_ne : ∀ y (i : Fin n), i ≠ t → f₂ y i = y i :=
        fun y i hi ↦ by rw [mcnotPerm_apply, Function.update_of_ne hi]
      have hcs_ne_w : ∀ r : Fin m, cs r ≠ w := fun r h ↦ hw_cs ⟨r, h⟩
      have hcs_ne_t : ∀ r : Fin m, cs r ≠ t := fun r h ↦ ht ⟨r, h⟩
      have hcond1 : ∀ y : Fin n → Bool, (∀ j : Fin m₁, y (cs₁ j) = true) ↔
          (∀ r : Fin m, r.val < m₁ → y (cs r) = true) := fun y ↦
        ⟨fun h r hr ↦ h ⟨r.val, hr⟩, fun h j ↦ h ⟨j.val, by omega⟩ j.isLt⟩
      have hcond2 : ∀ y : Fin n → Bool, (∀ j : Fin m₂, y (cs₂ j) = true) ↔
          (y w = true ∧ ∀ r : Fin m, m₁ ≤ r.val → y (cs r) = true) := by
        intro y
        constructor
        · intro h
          refine ⟨?_, fun r hr ↦ ?_⟩
          · have h0 := h ⟨0, by omega⟩
            simpa [cs₂] using h0
          · have hidx : r.val - m₁ + 1 < m₂ := by omega
            have hi := h ⟨r.val - m₁ + 1, hidx⟩
            have hne0 : r.val - m₁ + 1 ≠ 0 := by omega
            change y (if h0 : r.val - m₁ + 1 = 0 then w else
              cs ⟨m₁ + (r.val - m₁ + 1 - 1), by omega⟩) = true at hi
            simp only [hne0, ↓reduceDIte] at hi
            have heq : (⟨m₁ + (r.val - m₁ + 1 - 1), by omega⟩ : Fin m) = r :=
              Fin.ext (show m₁ + (r.val - m₁ + 1 - 1) = r.val by omega)
            rwa [heq] at hi
        · rintro ⟨hw, hrest⟩ j
          change y (if h0 : j.val = 0 then w else cs ⟨m₁ + (j.val - 1), by omega⟩) = true
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceDIte]; exact hw
          · simp only [hj0, ↓reduceDIte]
            exact hrest ⟨m₁ + (j.val - 1), by omega⟩ (show m₁ ≤ m₁ + (j.val - 1) by omega)
      ext i
      by_cases hit : i = t
      · subst i
        have hf2_t : ∀ y : Fin n → Bool,
            f₂ y t = xor (y t) (decide (∀ j : Fin m₂, y (cs₂ j) = true)) :=
          fun y ↦ by rw [mcnotPerm_apply, Function.update_self]
        rw [hf1_ne _ t hw_t.symm, hf2_t, hf1_ne _ t hw_t.symm, hf2_t]
        conv_rhs => rw [mcnotPerm_apply, Function.update_self]
        have hf1_w : f₁ (f₂ x) w =
            xor (x w) (decide (∀ r : Fin m, r.val < m₁ → x (cs r) = true)) := by
          rw [mcnotPerm_apply, Function.update_self, hf2_ne _ w hw_t]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, hcond1]
          exact forall_congr' fun r ↦ imp_congr_right fun _ ↦ by rw [hf2_ne _ (cs r) (hcs_ne_t r)]
        have htail1 : (∀ r : Fin m, m₁ ≤ r.val → f₁ (f₂ x) (cs r) = true) ↔
            (∀ r : Fin m, m₁ ≤ r.val → x (cs r) = true) :=
          forall_congr' fun r ↦ imp_congr_right fun _ ↦ by
            rw [hf1_ne _ (cs r) (hcs_ne_w r), hf2_ne _ (cs r) (hcs_ne_t r)]
        have hd1 : decide (∀ j : Fin m₂, x (cs₂ j) = true) =
            (x w && decide (∀ r : Fin m, m₁ ≤ r.val → x (cs r) = true)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq, hcond2]
        have hd2 : decide (∀ j : Fin m₂, f₁ (f₂ x) (cs₂ j) = true) =
            (f₁ (f₂ x) w && decide (∀ r : Fin m, m₁ ≤ r.val → x (cs r) = true)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq, hcond2, htail1]
        have hsplit : (decide (∀ r : Fin m, r.val < m₁ → x (cs r) = true) &&
            decide (∀ r : Fin m, m₁ ≤ r.val → x (cs r) = true)) =
            decide (∀ r : Fin m, x (cs r) = true) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2⟩ r
            by_cases hr : r.val < m₁
            · exact h1 r hr
            · exact h2 r (by omega)
          · intro hall; exact ⟨fun r _ ↦ hall r, fun r _ ↦ hall r⟩
        rw [hd1, hd2, hf1_w, ← hsplit]
        cases x t <;> cases x w <;>
          cases decide (∀ r : Fin m, r.val < m₁ → x (cs r) = true) <;>
          cases decide (∀ r : Fin m, m₁ ≤ r.val → x (cs r) = true) <;> rfl
      · by_cases hiw : i = w
        · subst i
          have hf1_w : ∀ y : Fin n → Bool,
              f₁ y w = xor (y w) (decide (∀ j : Fin m₁, y (cs₁ j) = true)) :=
            fun y ↦ by rw [mcnotPerm_apply, Function.update_self]
          rw [hf1_w, hf2_ne _ w hw_t, hf1_w, hf2_ne _ w hw_t]
          conv_rhs => rw [mcnotPerm_apply, Function.update_of_ne hw_t]
          have hsame : (∀ j : Fin m₁, f₂ (f₁ (f₂ x)) (cs₁ j) = true) ↔
              (∀ j : Fin m₁, f₂ x (cs₁ j) = true) := by
            refine forall_congr' fun j ↦ ?_
            have h1 : cs₁ j ≠ t := hcs_ne_t ⟨j.val, by omega⟩
            have h2 : cs₁ j ≠ w := hcs_ne_w ⟨j.val, by omega⟩
            rw [hf2_ne _ _ h1, hf1_ne _ _ h2]
          rw [decide_eq_decide.mpr hsame]
          cases x w <;> cases decide (∀ j : Fin m₁, f₂ x (cs₁ j) = true) <;> rfl
        · rw [hf1_ne _ i hiw, hf2_ne _ i hit, hf1_ne _ i hiw, hf2_ne _ i hit,
            mcnotPerm_apply, Function.update_of_ne hit]

/-! ### General `C^m NOT` wrapper (`+ 2m` `NOT` gates) -/

private noncomputable def negMaskCircuit {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool) :
    Circuit n :=
  ((List.finRange m).filter (fun j ↦ !pol j)).map fun j ↦ placeNot (cs j)

private lemma negMaskCircuit_isOver {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool)
    {L : Set (Σ a, Gate a)} (hNot : (⟨1, Gate.not⟩ : Σ a, Gate a) ∈ L) :
    (negMaskCircuit cs pol).IsOver L := by
  intro g hg
  simp only [negMaskCircuit, List.mem_map, List.mem_filter] at hg
  rcases hg with ⟨j, _, rfl⟩
  rw [placeNot_sig]
  exact hNot

private lemma negMaskCircuit_length_le {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool) :
    (negMaskCircuit cs pol).length ≤ m := by
  calc (negMaskCircuit cs pol).length
      = ((List.finRange m).filter (fun j ↦ !pol j)).length := List.length_map _
    _ ≤ (List.finRange m).length := List.length_filter_le _ _
    _ = m := List.length_finRange

private noncomputable def negMaskPerm {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool) :
    Equiv.Perm (Fin n → Bool) :=
  let flip (i : Fin n) : Bool :=
    if h : ∃ j : Fin m, cs j = i then !pol h.choose else false
  Function.Involutive.toPerm (fun x i ↦ xor (x i) (flip i)) fun x ↦ by
    ext i; simp

private lemma negMaskPerm_apply_cs {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool)
    (x : Fin n → Bool) (j : Fin m) :
    negMaskPerm cs pol x (cs j) = xor (x (cs j)) (!pol j) := by
  change xor (x (cs j)) (if h : ∃ j', cs j' = cs j then !pol h.choose else false) = _
  have hex : ∃ j', cs j' = cs j := ⟨j, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : hex.choose = j := cs.injective hex.choose_spec
  rw [hch]

private lemma negMaskPerm_apply_of_notMem {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool)
    (x : Fin n → Bool) {i : Fin n} (hi : i ∉ Set.range cs) :
    negMaskPerm cs pol x i = x i := by
  change xor (x i) (if h : ∃ j', cs j' = i then !pol h.choose else false) = x i
  have hne : ¬∃ j', cs j' = i := hi
  simp [hne]

private lemma negMaskCircuit_computesPerm {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool) :
    ComputesPerm (negMaskCircuit cs pol) (negMaskPerm cs pol) := by
  have haux : ∀ (l : List (Fin m)), l.Nodup → ∀ y : Fin n → Bool,
      Circuit.eval (l.map fun j ↦ placeNot (cs j)) (ket y) =
        ket (fun i ↦ xor (y i) (decide (∃ j ∈ l, cs j = i))) := by
    intro l
    induction l with
    | nil =>
      intro _ y; simp
    | cons a l ih =>
      intro hnd y
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, Circuit.eval_cons, eval_placeNot_ket, ih hnd.2]
      congr 1; ext i
      by_cases hi : i = cs a
      · subst hi
        have hnot : ¬∃ j ∈ l, cs j = cs a := by
          rintro ⟨j, hjl, hjeq⟩
          exact hnd.1 (cs.injective hjeq ▸ hjl)
        have hyes : ∃ j ∈ a :: l, cs j = cs a := ⟨a, List.mem_cons_self .., rfl⟩
        rw [notPerm_apply, Function.update_self, decide_eq_false hnot, decide_eq_true hyes]
        cases y (cs a) <;> rfl
      · have hiff : (∃ j ∈ a :: l, cs j = i) ↔ (∃ j ∈ l, cs j = i) := by
          simp only [List.mem_cons]
          constructor
          · rintro ⟨j, rfl | hjl, hjeq⟩
            · exact False.elim (hi hjeq.symm)
            · exact ⟨j, hjl, hjeq⟩
          · rintro ⟨j, hjl, hjeq⟩; exact ⟨j, Or.inr hjl, hjeq⟩
        rw [notPerm_apply, Function.update_of_ne hi, decide_eq_decide.mpr hiff]
  rw [computesPerm_iff]
  intro x
  have hnd : ((List.finRange m).filter (fun j ↦ !pol j)).Nodup :=
    (List.nodup_finRange m).filter _
  rw [negMaskCircuit, haux _ hnd x]
  congr 1; ext i
  by_cases hi : i ∈ Set.range cs
  · rcases hi with ⟨j, rfl⟩
    rw [negMaskPerm_apply_cs]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.mem_filter, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j', hj', hjeq⟩
      rwa [cs.injective hjeq] at hj'
    · intro hp
      exact ⟨j, hp, rfl⟩
  · rw [negMaskPerm_apply_of_notMem cs pol x hi]
    have hnot : ¬∃ j : Fin m, pol j = false ∧ cs j = i := by
      rintro ⟨j, _, hjeq⟩
      exact hi ⟨j, hjeq⟩
    simp [List.mem_filter, List.mem_finRange, hnot]

/-- Conjugating a positive `C^m NOT` circuit by `negMaskCircuit cs pol` on both sides yields a
general `C^m NOT` circuit adding at most `2 * m` `NOT` gates (`main.tex:211`). -/
theorem generalMcnot_of_mcnot {n m : ℕ} {L : Set (Σ a, Gate a)}
    (hNot : (⟨1, Gate.not⟩ : Σ a, Gate a) ∈ L)
    (cs : Fin m ↪ Fin n) (pol : Fin m → Bool) (t : Fin n) (ht : t ∉ Set.range cs)
    {C : Circuit n} (hL : C.IsOver L) (hcomp : ComputesPerm C (mcnotPerm cs t ht)) :
    ∃ D : Circuit n, D.IsOver L ∧ D.length ≤ C.length + 2 * m ∧
      ComputesPerm D (generalMcnotPerm cs pol t ht) := by
  let N := negMaskCircuit cs pol
  refine ⟨N ++ C ++ N,
    isOver_append (isOver_append (negMaskCircuit_isOver cs pol hNot) hL)
      (negMaskCircuit_isOver cs pol hNot), ?_, ?_⟩
  · have hN := negMaskCircuit_length_le cs pol
    dsimp only [N]
    rw [List.length_append, List.length_append]
    omega
  · have hD : ComputesPerm (N ++ C ++ N)
        (negMaskPerm cs pol * mcnotPerm cs t ht * negMaskPerm cs pol) :=
      ((negMaskCircuit_computesPerm cs pol).append hcomp).append
        (negMaskCircuit_computesPerm cs pol)
    rw [computesPerm_iff]
    intro x
    rw [hD.eval_ket]
    congr 1; ext i
    change negMaskPerm cs pol (mcnotPerm cs t ht (negMaskPerm cs pol x)) i =
      generalMcnotPerm cs pol t ht x i
    by_cases hit : i = t
    · subst hit
      rw [negMaskPerm_apply_of_notMem cs pol _ ht, mcnotPerm_apply,
        Function.update_self, negMaskPerm_apply_of_notMem cs pol x ht,
        generalMcnotPerm_apply, Function.update_self]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      refine forall_congr' fun j ↦ ?_
      rw [negMaskPerm_apply_cs]
      cases x (cs j) <;> cases pol j <;> decide
    · by_cases hi : i ∈ Set.range cs
      · rcases hi with ⟨j, rfl⟩
        rw [negMaskPerm_apply_cs, mcnotPerm_apply, Function.update_of_ne hit,
          negMaskPerm_apply_cs, generalMcnotPerm_apply, Function.update_of_ne hit]
        cases x (cs j) <;> cases pol j <;> rfl
      · rw [negMaskPerm_apply_of_notMem cs pol _ hi, mcnotPerm_apply,
          Function.update_of_ne hit, negMaskPerm_apply_of_notMem cs pol x hi,
          generalMcnotPerm_apply, Function.update_of_ne hit]

/-- Conjugating an up-to-global-phase positive `C^m NOT` circuit by `negMaskCircuit cs pol` yields
an up-to-global-phase general `C^m NOT` circuit adding at most `2 * m` `NOT` gates. -/
theorem generalMcnot_of_mcnot_upToPhase {n m : ℕ} {L : Set (Σ a, Gate a)}
    (hNot : (⟨1, Gate.not⟩ : Σ a, Gate a) ∈ L)
    (cs : Fin m ↪ Fin n) (pol : Fin m → Bool) (t : Fin n) (ht : t ∉ Set.range cs)
    {C : Circuit n} (hL : C.IsOver L) (hcomp : ComputesPermUpToPhase C (mcnotPerm cs t ht)) :
    ∃ D : Circuit n, D.IsOver L ∧ D.length ≤ C.length + 2 * m ∧
      ComputesPermUpToPhase D (generalMcnotPerm cs pol t ht) := by
  let N := negMaskCircuit cs pol
  refine ⟨N ++ C ++ N,
    isOver_append (isOver_append (negMaskCircuit_isOver cs pol hNot) hL)
      (negMaskCircuit_isOver cs pol hNot), ?_, ?_⟩
  · have hN := negMaskCircuit_length_le cs pol
    dsimp only [N]
    rw [List.length_append, List.length_append]
    omega
  · have hD : ComputesPermUpToPhase (N ++ C ++ N)
        (negMaskPerm cs pol * mcnotPerm cs t ht * negMaskPerm cs pol) :=
      (((negMaskCircuit_computesPerm cs pol).toUpToPhase).append hcomp).append
        (negMaskCircuit_computesPerm cs pol).toUpToPhase
    have hperm : negMaskPerm cs pol * mcnotPerm cs t ht * negMaskPerm cs pol =
        generalMcnotPerm cs pol t ht := by
      ext x i
      change negMaskPerm cs pol (mcnotPerm cs t ht (negMaskPerm cs pol x)) i =
        generalMcnotPerm cs pol t ht x i
      by_cases hit : i = t
      · subst hit
        rw [negMaskPerm_apply_of_notMem cs pol _ ht, mcnotPerm_apply,
          Function.update_self, negMaskPerm_apply_of_notMem cs pol x ht,
          generalMcnotPerm_apply, Function.update_self]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        refine forall_congr' fun j ↦ ?_
        rw [negMaskPerm_apply_cs]
        cases x (cs j) <;> cases pol j <;> decide
      · by_cases hi : i ∈ Set.range cs
        · rcases hi with ⟨j, rfl⟩
          rw [negMaskPerm_apply_cs, mcnotPerm_apply, Function.update_of_ne hit,
            negMaskPerm_apply_cs, generalMcnotPerm_apply, Function.update_of_ne hit]
          cases x (cs j) <;> cases pol j <;> rfl
        · rw [negMaskPerm_apply_of_notMem cs pol _ hi, mcnotPerm_apply,
            Function.update_of_ne hit, negMaskPerm_apply_of_notMem cs pol x hi,
            generalMcnotPerm_apply, Function.update_of_ne hit]
    rwa [hperm] at hD

/-! ### Lemma 4 (linear-cost part, `m ≤ n - 2`, `main.tex:200-212`) -/

/-- **Lemma 4 (Part 1, `m ≤ n - 2`, `main.tex:200-204`)**: over `mainGateLibrary n`, any `C^m NOT`
gate with `m ≤ n - 2` is implemented exactly in at most `40 * m + 5` elementary gates. -/
theorem mcnot_cost_linear_main {n m : ℕ} (cs : Fin m ↪ Fin n) (t : Fin n) (ht : t ∉ Set.range cs)
    (hm : m + 2 ≤ n) :
    ∃ C : Circuit n, C.IsOver (mainGateLibrary n) ∧ C.length ≤ 40 * m + 5 ∧
      ComputesPerm C (mcnotPerm cs t ht) := by
  have hToff : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁w : c₁ ≠ w) (h₂w : c₂ ≠ w),
      ∃ C : Circuit n, C.IsOver (mainGateLibrary n) ∧ C.length ≤ 5 ∧
        ComputesPerm C (toffoliPerm c₁ c₂ w h₁w h₂w) :=
    fun c₁ c₂ w h₁₂ h₁w h₂w ↦
      let h := toffoli_main_synthesis c₁ c₂ w h₁₂ h₁w h₂w
      ⟨toffoliCircuitMain c₁ c₂ w h₁₂ h₁w h₂w, h.1, le_of_eq h.2.1, h.2.2⟩
  rcases mcnot_cost_linear (K := 5) (by omega) (not_mem_mainGateLibrary n)
      (cnot_mem_mainGateLibrary n) hToff cs t ht hm with ⟨C, hL, hlen, hcomp⟩
  exact ⟨C, hL, by omega, hcomp⟩

/-- **Lemma 4 (Part 1, general `C^m NOT`, `main.tex:200-212`)**: over `mainGateLibrary n`, any
general `C^m NOT` gate with `m ≤ n - 2` is implemented exactly in at most `42 * m + 5` gates. -/
theorem generalMcnot_cost_linear_main {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool)
    (t : Fin n) (ht : t ∉ Set.range cs) (hm : m + 2 ≤ n) :
    ∃ C : Circuit n, C.IsOver (mainGateLibrary n) ∧ C.length ≤ 42 * m + 5 ∧
      ComputesPerm C (generalMcnotPerm cs pol t ht) := by
  rcases mcnot_cost_linear_main cs t ht hm with ⟨C, hL, hlen, hcomp⟩
  rcases generalMcnot_of_mcnot (not_mem_mainGateLibrary n) cs pol t ht hL hcomp with
    ⟨D, hLD, hlenD, hcompD⟩
  exact ⟨D, hLD, by omega, hcompD⟩

/-- Section 4 companion of Lemma 4 (`2 * m - 1 ≤ n`, `m ≥ 2`): exact general `C^m NOT` over
`sec4GateLibrary` in at most `30 * m` gates (`28m - 49 + 2m`). -/
theorem generalMcnot_cost_half_sec4 {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool)
    (t : Fin n) (ht : t ∉ Set.range cs) (hm : 2 ≤ m) (hcap : 2 * m - 1 ≤ n) :
    ∃ C : Circuit n, C.IsOver sec4GateLibrary ∧ C.length ≤ 30 * m ∧
      ComputesPerm C (generalMcnotPerm cs pol t ht) := by
  have hToff : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁w : c₁ ≠ w) (h₂w : c₂ ≠ w),
      ∃ C : Circuit n, C.IsOver sec4GateLibrary ∧ C.length ≤ 7 ∧
        ComputesPerm C (toffoliPerm c₁ c₂ w h₁w h₂w) :=
    fun c₁ c₂ w h₁₂ h₁w h₂w ↦
      let h := toffoli_sec4_synthesis c₁ c₂ w h₁₂ h₁w h₂w
      ⟨toffoliCircuitSec4 c₁ c₂ w h₁₂ h₁w h₂w, h.1, le_of_eq h.2.1, h.2.2⟩
  rcases mcnot_cost_half_ancilla not_mem_sec4GateLibrary cnot_mem_sec4GateLibrary hToff
      cs t ht hcap with ⟨C, hL, hlen, hcomp⟩
  have hnot1 : ¬m ≤ 1 := by omega
  simp only [hnot1, ↓reduceIte] at hlen
  rcases generalMcnot_of_mcnot not_mem_sec4GateLibrary cs pol t ht hL hcomp with
    ⟨D, hLD, hlenD, hcompD⟩
  exact ⟨D, hLD, by omega, hcompD⟩

/-- Section 4 companion of Lemma 4 (`m ≤ n - 2`): exact general `C^m NOT` over `sec4GateLibrary`
in at most `58 * m + 7` gates. -/
theorem generalMcnot_cost_linear_sec4 {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool)
    (t : Fin n) (ht : t ∉ Set.range cs) (hm : m + 2 ≤ n) :
    ∃ C : Circuit n, C.IsOver sec4GateLibrary ∧ C.length ≤ 58 * m + 7 ∧
      ComputesPerm C (generalMcnotPerm cs pol t ht) := by
  have hToff : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁w : c₁ ≠ w) (h₂w : c₂ ≠ w),
      ∃ C : Circuit n, C.IsOver sec4GateLibrary ∧ C.length ≤ 7 ∧
        ComputesPerm C (toffoliPerm c₁ c₂ w h₁w h₂w) :=
    fun c₁ c₂ w h₁₂ h₁w h₂w ↦
      let h := toffoli_sec4_synthesis c₁ c₂ w h₁₂ h₁w h₂w
      ⟨toffoliCircuitSec4 c₁ c₂ w h₁₂ h₁w h₂w, h.1, le_of_eq h.2.1, h.2.2⟩
  rcases mcnot_cost_linear (K := 7) (by omega) not_mem_sec4GateLibrary cnot_mem_sec4GateLibrary
      hToff cs t ht hm with ⟨C, hL, hlen, hcomp⟩
  rcases generalMcnot_of_mcnot not_mem_sec4GateLibrary cs pol t ht hL hcomp with
    ⟨D, hLD, hlenD, hcompD⟩
  exact ⟨D, hLD, by omega, hcompD⟩

end

end Papers.arxiv_2302_06074
