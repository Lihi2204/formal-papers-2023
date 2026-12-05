module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingsheng Ying, Zhicheng Zhang, "Quantum
   Recursive Programming with Quantum Case Statements", arXiv:2311.01725,
   https://arxiv.org/abs/2311.01725. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01725.QuantumArrays
public import Papers.arxiv_2311_01725.ControlledUnitary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Quantum State Preparation (Section 6.3.2, Example 6.2)

This module formalizes Section 6.3.2 (Example 6.2) of Ying and Zhang,
*Quantum Recursive Programming with Quantum Case Statements* (`arXiv:2311.01725`):

* **Parameters `S_{l,r}`, `γ_{k,x}`, `β_{k,x}`, single-qubit gates `U_{k,x}`, and target state**:
  given `a : Fin (2 ^ n) → ℂ` with polar phases `θ : Fin (2 ^ n) → ℝ` (`a_j = e^{i θ_j} |a_j|`)
  and positive total norm `A = ∑_j |a_j| > 0`, defines `qspSubSum`, `qspGamma`, `qspBeta`,
  the unitary single-qubit gate `qspGate` satisfying
  `qspGate γ β |0⟩ = √γ |0⟩ + e^{i β / 2} √(1 - γ) |1⟩` (`main.tex:391`), and the target state
  `qspTargetState n a θ = (1 / √A) ∑_j e^{i θ_j / 2} √(|a_j|) |j⟩`.
* **Counterexample to literal `QSP(0, n)` (`main.tex:395`)**:
  `example62_literal_qsp_ne_target` proves that the literal program at line 395
  (`if k = 0 then U_{0,0}[q[1]] else ...`) terminates after applying only `U_{0,0}[q[1]]` and
  leaves qubits `q[2], …, q[n]` untouched, failing to prepare `|01⟩` (even up to any global
  phase) for `n = 2`.
* **Repaired recursive `QSP` in `RQC⁺⁺` using single-coin `qif` (Remark 6.1)**:
  `qspTreeEnv` implements binary-tree recursion `QSP_tree(k, x)` on `q[1:n]` using ONLY
  single-coin `qif[q[k+1]]` statements (strictly disjoint coin and branch registers at every
  step, resolving both the line-395 early termination and the line-397 coin-disjointness
  violation).
* **Full operational correctness (`example62_repaired_qsp_multiStep`,
  `example62_repaired_qsp_exact_of_theta_zero`)**: proves for all `n : ℕ`, all `a` with
  `∑_j |a_j| > 0`, all `θ`, and all stores `σ` that calling `QSP_tree(0, 0)` on `|0⟩^{⊗ n}`
  terminates, preserves `σ`, and prepares `e^{-i θ_0 / 2} • qspTargetState n a θ` (and equals
  `qspTargetState n a θ` literally when `θ 0 = 0`).

## Main definitions

* `Papers.arxiv_2311_01725.qspSubSum`, `qspGamma`, `qspBeta`, `qspGate`, `qspGateStep`:
  Section 6.3.2 QSP parameters and unitary single-qubit gates `U_{k, x}`.
* `Papers.arxiv_2311_01725.qspTargetState`: target `n`-qubit quantum state on `q[1:n]`.
* `Papers.arxiv_2311_01725.qspLiteral2Env`: literal `n = 2` program from `main.tex:394–401`.
* `Papers.arxiv_2311_01725.qspTreeEnv`: repaired single-coin recursive `RQC⁺⁺` program.

## Main results

* `Papers.arxiv_2311_01725.qspGate_ket_zero`: `U_{k, x} |0⟩ = √γ |0⟩ + e^{i β / 2} √(1 - γ) |1⟩`.
* `Papers.arxiv_2311_01725.example62_literal_qsp_ne_target`: counterexample to literal
  `main.tex:395`.
* `Papers.arxiv_2311_01725.example62_repaired_qsp_multiStep`,
  `example62_repaired_qsp_exact_of_theta_zero`: full operational correctness of repaired
  recursive QSP for all `n`.
-/

public section

namespace Papers.arxiv_2311_01725

open scoped BigOperators Matrix
open Cslib.Quantum

/-! ### QSP Parameters `S_{l,r}`, `γ_{k,x}`, `β_{k,x}` and Single-Qubit Gates `U_{k,x}` -/

/-- Partial amplitude-norm sum `S_{l, r} = ∑_{j = l}^{r - 1} |a_j|` (Section 6.3.2, line 383). -/
noncomputable def qspSubSum (n : ℕ) (a : Fin (2 ^ n) → ℂ) (l r : ℕ) : ℝ :=
  ∑ j : Fin (2 ^ n), if l ≤ j.1 ∧ j.1 < r then ‖a j‖ else 0

/-- Total norm sum `a = ∑_{j=0}^{2^n - 1} |a_j| = S_{0, 2^n}` (Section 6.3.2, line 381). -/
noncomputable def qspTotalNorm (n : ℕ) (a : Fin (2 ^ n) → ℂ) : ℝ :=
  ∑ j : Fin (2 ^ n), ‖a j‖

/-- `S_{0, 2^n} = qspTotalNorm n a`. -/
theorem qspSubSum_zero_two_pow (n : ℕ) (a : Fin (2 ^ n) → ℂ) :
    qspSubSum n a 0 (2 ^ n) = qspTotalNorm n a := by
  unfold qspSubSum qspTotalNorm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.2]

/-- `S_{l, r} ≥ 0`. -/
theorem qspSubSum_nonneg (n : ℕ) (a : Fin (2 ^ n) → ℂ) (l r : ℕ) :
    0 ≤ qspSubSum n a l r := by
  unfold qspSubSum
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases h : l ≤ j.1 ∧ j.1 < r <;> simp [h]

/-- Interval additivity `S_{l, r} = S_{l, m} + S_{m, r}` for `l ≤ m ≤ r`. -/
theorem qspSubSum_add (n : ℕ) (a : Fin (2 ^ n) → ℂ) {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    qspSubSum n a l r = qspSubSum n a l m + qspSubSum n a m r := by
  unfold qspSubSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : l ≤ j.1 ∧ j.1 < m
  · have h2 : l ≤ j.1 ∧ j.1 < r := ⟨h1.1, lt_of_lt_of_le h1.2 hmr⟩
    have h3 : ¬ (m ≤ j.1 ∧ j.1 < r) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim), add_zero]
  · by_cases h3 : m ≤ j.1 ∧ j.1 < r
    · have h2 : l ≤ j.1 ∧ j.1 < r := ⟨le_trans hlm h3.1, h3.2⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h h3).elim), zero_add]
    · have h2 : ¬ (l ≤ j.1 ∧ j.1 < r) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim), add_zero]

/-- Singleton interval `S_{j, j+1} = ‖a j‖`. -/
theorem qspSubSum_singleton (n : ℕ) (a : Fin (2 ^ n) → ℂ) (j : Fin (2 ^ n)) :
    qspSubSum n a j.1 (j.1 + 1) = ‖a j‖ := by
  unfold qspSubSum
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hnot : ¬ (j.1 ≤ i.1 ∧ i.1 < j.1 + 1) := by
      intro h; apply hij; exact Fin.ext (by omega)
    exact ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Probability ratio `γ_{k, x} = S_{u, w} / S_{u, v}` (defaulting to `1` on zero-weight
subtrees where `S_{u, v} = 0`, where the incoming amplitude is `0`; Section 6.3.2, line 392). -/
noncomputable def qspGamma (n : ℕ) (a : Fin (2 ^ n) → ℂ) (k x : ℕ) : ℝ :=
  let u := 2 ^ (n - k) * x
  let v := 2 ^ (n - k) * x + 2 ^ (n - k)
  let w := (u + v) / 2
  if qspSubSum n a u v = 0 then 1 else qspSubSum n a u w / qspSubSum n a u v

/-- `qspGamma` always lies in `[0, 1]`. -/
theorem qspGamma_mem_unit (n : ℕ) (a : Fin (2 ^ n) → ℂ) (k x : ℕ) :
    0 ≤ qspGamma n a k x ∧ qspGamma n a k x ≤ 1 := by
  unfold qspGamma
  dsimp only
  set u := 2 ^ (n - k) * x
  set v := 2 ^ (n - k) * x + 2 ^ (n - k)
  set w := (u + v) / 2
  by_cases h0 : qspSubSum n a u v = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have huv_pos : 0 < qspSubSum n a u v := lt_of_le_of_ne (qspSubSum_nonneg n a u v) (Ne.symm h0)
    have hsum_uv : u + v = 2 * u + 2 ^ (n - k) := by dsimp only [u, v]; ring
    have hlu : u ≤ w :=
      Nat.le_div_iff_mul_le (by norm_num) |>.mpr
        (by rw [hsum_uv, mul_comm]; exact Nat.le_add_right _ _)
    have hwr : w ≤ v := by dsimp only [w, u, v] at hsum_uv ⊢; omega
    have hadd := qspSubSum_add n a hlu hwr
    have huw_nn := qspSubSum_nonneg n a u w
    have hwv_nn := qspSubSum_nonneg n a w v
    refine ⟨div_nonneg huw_nn (le_of_lt huv_pos), (div_le_one huv_pos).mpr (by linarith)⟩

/-- Relative phase difference `β_{k, x} = θ_w - θ_u` (Section 6.3.2, line 392). -/
noncomputable def qspBeta (n : ℕ) (θ : Fin (2 ^ n) → ℝ) (k x : ℕ) : ℝ :=
  let u := 2 ^ (n - k) * x
  let v := 2 ^ (n - k) * x + 2 ^ (n - k)
  let w := (u + v) / 2
  if h : u < 2 ^ n ∧ w < 2 ^ n then θ ⟨w, h.2⟩ - θ ⟨u, h.1⟩ else 0

private noncomputable def qspGateMatrix (γ β : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  fun y x ↦
    match y 0, x 0 with
    | false, false => (Real.sqrt γ : ℂ)
    | false, true =>
        -(Complex.exp (-(Complex.I * ((β / 2 : ℝ) : ℂ))) * (Real.sqrt (1 - γ) : ℂ))
    | true, false =>
        Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) * (Real.sqrt (1 - γ) : ℂ)
    | true, true => (Real.sqrt γ : ℂ)

/-- Single-qubit unitary gate `U(γ, β)` with `γ ∈ [0, 1]` satisfying
`U(γ, β) |0⟩ = √γ |0⟩ + e^{i β / 2} √(1 - γ) |1⟩` (Section 6.3.2, line 391). -/
noncomputable def qspGate (γ β : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : Gate 1 := by
  let c : ℂ := (Real.sqrt γ : ℂ)
  let s : ℂ := (Real.sqrt (1 - γ) : ℂ)
  let ePos : ℂ := Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ))
  let eNeg : ℂ := Complex.exp (-(Complex.I * ((β / 2 : ℝ) : ℂ)))
  have hcs : c * star c + s * star s = 1 := by
    have h1 : c * star c = (γ : ℂ) := by
      simp only [c, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt hγ0
    have h2 : s * star s = ((1 - γ : ℝ) : ℂ) := by
      simp only [s, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt (by linarith)
    rw [h1, h2]
    push_cast; ring
  have hePos_star : star ePos = eNeg := by
    change starRingEnd ℂ (Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ))) = _
    rw [← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have heNeg_star : star eNeg = ePos := by
    change starRingEnd ℂ (Complex.exp (-(Complex.I * ((β / 2 : ℝ) : ℂ)))) = _
    rw [← Complex.exp_conj]
    congr 1
    rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  have heMul : ePos * eNeg = 1 := by
    simp only [ePos, eNeg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have heMul' : eNeg * ePos = 1 := by
    rw [mul_comm]; exact heMul
  refine ⟨qspGateMatrix γ β, ?_⟩
  change qspGateMatrix γ β ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ z, qspGateMatrix γ β y z * star (qspGateMatrix γ β x z)) = if y = x then 1 else 0
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← e.sum_comp, Fintype.sum_bool]
  have hiff : y = x ↔ y 0 = x 0 :=
    ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h⟩
  simp only [hiff, qspGateMatrix, e, Equiv.funUnique_symm_apply]
  change (match y 0, true with
      | false, false => c | false, true => -(eNeg * s)
      | true, false => ePos * s | true, true => c) *
    star (match x 0, true with
      | false, false => c | false, true => -(eNeg * s)
      | true, false => ePos * s | true, true => c) +
    (match y 0, false with
      | false, false => c | false, true => -(eNeg * s)
      | true, false => ePos * s | true, true => c) *
    star (match x 0, false with
      | false, false => c | false, true => -(eNeg * s)
      | true, false => ePos * s | true, true => c) =
    if y 0 = x 0 then 1 else 0
  cases hy : y 0 <;> cases hx : x 0
  · simp only [↓reduceIte, star_neg, star_mul', neg_mul, mul_neg, neg_neg, heNeg_star]
    calc (eNeg * s) * (ePos * star s) + c * star c
        = (eNeg * ePos) * (s * star s) + c * star c := by ring
      _ = c * star c + s * star s := by rw [heMul', one_mul]; ring
      _ = 1 := hcs
  · simp only [Bool.false_eq_true, ↓reduceIte, star_mul', hePos_star]
    have hsc : star c = c := by simp [c]
    have hss : star s = s := by simp [s]
    rw [hsc, hss]; ring
  · simp only [Bool.true_eq_false, ↓reduceIte, star_neg, star_mul', heNeg_star]
    have hsc : star c = c := by simp [c]
    have hss : star s = s := by simp [s]
    rw [hsc, hss]; ring
  · simp only [↓reduceIte, star_mul', hePos_star]
    calc c * star c + (ePos * s) * (eNeg * star s)
        = c * star c + (ePos * eNeg) * (s * star s) := by ring
      _ = c * star c + s * star s := by rw [heMul, one_mul]
      _ = 1 := hcs

/-- Action of `qspGate γ β` on `|0⟩` (Section 6.3.2, line 391):
`U(γ, β) |0⟩ = √γ |0⟩ + e^{i β / 2} √(1 - γ) |1⟩`. -/
theorem qspGate_apply_zero (γ β : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (y : Fin 1 → Bool) :
    (qspGate γ β hγ0 hγ1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ ↦ false) =
      if y 0 then Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) * (Real.sqrt (1 - γ) : ℂ)
      else (Real.sqrt γ : ℂ) := by
  change qspGateMatrix γ β y (fun _ ↦ false) = _
  unfold qspGateMatrix
  cases y 0 <;> rfl

/-- Step-`(k, x)` single-qubit gate `U_{k, x}` in the QSP algorithm (Section 6.3.2, line 391). -/
noncomputable def qspGateStep (n : ℕ) (a : Fin (2 ^ n) → ℂ) (θ : Fin (2 ^ n) → ℝ)
    (k x : ℕ) : Gate 1 :=
  qspGate (qspGamma n a k x) (qspBeta n θ k x)
    (qspGamma_mem_unit n a k x).1 (qspGamma_mem_unit n a k x).2

/-- Target `n`-qubit state `(1 / √a) ∑_{j=0}^{2^n - 1} e^{i θ_j / 2} √(|a_j|) |j⟩` on qubit
section `q[1:n]` (Section 6.3.2, line 381). -/
noncomputable def qspTargetState (n : ℕ) (a : Fin (2 ^ n) → ℂ) (θ : Fin (2 ^ n) → ℝ) :
    QState intQubitTyOf qubitBasisFam (Finset.Icc (1 : ℤ) n) :=
  WithLp.toLp 2 fun x : QConfig intQubitTyOf qubitBasisFam (Finset.Icc (1 : ℤ) n) ↦
    let b : Fin n → Bool := fun j ↦ x ⟨(j.1 : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let j : Fin (2 ^ n) := ⟨bitsToNat b, bitsToNat_lt b⟩
    ((Real.sqrt (qspTotalNorm n a) : ℝ) : ℂ)⁻¹ *
      (Complex.exp (Complex.I * ((θ j / 2 : ℝ) : ℂ)) * (Real.sqrt ‖a j‖ : ℂ))

/-- The all-zero computational basis state `|0⟩^{⊗ n}` on `q[1:n]`. -/
noncomputable def qspZeroState (n : ℕ) :
    QState intQubitTyOf qubitBasisFam (Finset.Icc (1 : ℤ) n) :=
  ket (fun _ ↦ false)

/-! ### Counterexample to Literal `QSP(0, n)` (`main.tex:395`) -/

/-- Classical parameter variables `(k, n)` for Example 6.2 (`main.tex:394–401`). -/
inductive QSPLitCVar : Type where
  | k
  | n
  deriving DecidableEq

/-- Procedure identifier `QSP` of arity 2 for the literal `n = 2` counterexample. -/
inductive QSPLitProc : Type where
  | qsp
  deriving DecidableEq

/-- Embedding of formal parameter tuple `(k, n)`. -/
@[expose] public def qspLitVarsEmb : Fin 2 ↪ QSPLitCVar :=
  ⟨fun i ↦ if i = 0 then .k else .n, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Literal `QSP(k, n)` declaration from `main.tex:394–401` instantiated for `n = 2`
(where `1 ≤ k < 2` fixes `k = 1`, so `qif[q[1:1]]` is single-coin):
```
QSP(k, n) ⇐
  if k = 0 then U_{0,0}[q[1]]
  else if 1 ≤ k < n then
    qif[q[1]] |0⟩ → U_{1,0}[q[2]]; QSP(k + 1, n)
            □ |1⟩ → U_{1,1}[q[2]]; QSP(k + 1, n)
    fiq
  fi
  fi
```
Notice the `k = 0` branch terminates immediately without calling `QSP(1, n)`. -/
noncomputable def qspLiteral2Env (a : Fin (2 ^ 2) → ℂ) (θ : Fin (2 ^ 2) → ℝ) :
    ProcEnv (CVar := QSPLitCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam
      (fun _ : QSPLitProc ↦ 2) :=
  fun _ ↦
    { params := qspLitVarsEmb
      body :=
        .ite (fun σ ↦ decide (σ .k = 0))
          (intGate1 (fun _ ↦ 1) (fun _ ↦ qspGateStep 2 a θ 0 0))
          (RQCProg.iteSkip intQubitTyOf qubitBasisFam (fun _ : QSPLitProc ↦ 2)
            (fun σ ↦ decide (1 ≤ σ .k ∧ σ .k < σ .n))
            (compQif1 (fun _ ↦ 1)
              (.seq (intGate1 (fun _ ↦ 2) (fun _ ↦ qspGateStep 2 a θ 1 0))
                (.call .qsp (fun i σ ↦ if i = 0 then σ .k + 1 else σ .n)))
              (.seq (intGate1 (fun _ ↦ 2) (fun _ ↦ qspGateStep 2 a θ 1 1))
                (.call .qsp (fun i σ ↦ if i = 0 then σ .k + 1 else σ .n))))) }

/-- Counterexample to literal Example 6.2 (`main.tex:395`): for `n = 2` and target amplitude
vector `a = (0, 1, 0, 0)` (target state `|01⟩`, `θ = 0`, `qspTotalNorm 2 a = 1 > 0`),
calling `QSP(0, 2)` on `|00⟩` terminates in `|00⟩`, which does NOT equal `c • qspTargetState 2 a θ`
for any global phase `c : ℂ`. -/
theorem example62_literal_qsp_ne_target (σ : Store QSPLitCVar ℤ) :
    let a : Fin (2 ^ 2) → ℂ := fun j ↦ if j.1 = 1 then 1 else 0
    let θ : Fin (2 ^ 2) → ℝ := fun _ ↦ 0
    0 < qspTotalNorm 2 a ∧
      (∃ ψ',
        RQCMultiStep intQubitTyOf qubitBasisFam (fun _ : QSPLitProc ↦ 2) .param
          (qspLiteral2Env a θ) (Finset.Icc (1 : ℤ) 2)
          (some (.call .qsp (fun i _ ↦ if i = 0 then 0 else 2)), σ, qspZeroState 2)
          (none, σ, ψ') ∧
        ∀ c : ℂ, ψ' ≠ c • qspTargetState 2 a θ) := by
  intro a θ
  have hnorm : qspTotalNorm 2 a = 1 := by
    unfold qspTotalNorm
    rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin (2 ^ 2))]
    · simp [a]
    · intro j _ hj
      have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h)
      simp [a, hj1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨by rw [hnorm]; norm_num, ?_⟩
  let X : Finset ℤ := Finset.Icc 1 2
  have h1X : (1 : ℤ) ∈ X := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2X : (2 : ℤ) ∈ X := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  let σ₁ := updateSimul σ qspLitVarsEmb (fun i ↦ if i = 0 then 0 else 2)
  have hk1 : σ₁ .k = 0 := by
    have h := updateSimul_apply_eq σ qspLitVarsEmb (fun i ↦ if i = 0 then 0 else 2) 0
    change σ₁ .k = (if (0 : Fin 2) = 0 then (0 : ℤ) else 2) at h
    simpa using h
  have hb : decide (σ₁ .k = 0) = true := by simp [hk1]
  have hgate :
      RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QSPLitProc ↦ 2) .param (qspLiteral2Env a θ) X
        (intGate1 (fun _ ↦ 1) (fun _ ↦ qspGateStep 2 a θ 0 0)) σ₁ σ₁
        (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 1) (fun _ ↦ rfl)
          (regFinset_intReg1_subset h1X) (qspGateStep 2 a θ 0 0)) :=
    RQCUnitEval.intGate1 (fun _ ↦ 1) (fun _ ↦ qspGateStep 2 a θ 0 0) σ₁ h1X
  have heval :
      RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QSPLitProc ↦ 2) .param (qspLiteral2Env a θ) X
        (.call .qsp (fun i _ ↦ if i = 0 then 0 else 2)) σ σ
        (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 1) (fun _ ↦ rfl)
          (regFinset_intReg1_subset h1X) (qspGateStep 2 a θ 0 0)) :=
    .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QSPLitProc ↦ 2) (.ite_true hb hgate)
  refine ⟨_, rqcMultiStep_of_unitEval intQubitTyOf qubitBasisFam (fun _ : QSPLitProc ↦ 2) heval
    (qspZeroState 2), ?_⟩
  intro c hc
  let x00 : QConfig intQubitTyOf qubitBasisFam X := fun _ ↦ false
  have hγ : qspGamma 2 a 0 0 = 1 := by
    unfold qspGamma qspSubSum
    dsimp only
    have h4 : (∑ j : Fin (2 ^ 2), if 0 ≤ j.1 ∧ j.1 < 4 then ‖a j‖ else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin (2 ^ 2))]
      · simp [a]
      · intro j _ hj; have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h); simp [a, hj1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : (∑ j : Fin (2 ^ 2), if 0 ≤ j.1 ∧ j.1 < 2 then ‖a j‖ else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin (2 ^ 2))]
      · simp [a]
      · intro j _ hj; have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h); simp [a, hj1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [Nat.sub_zero, mul_zero, zero_add]
    change (if (∑ j : Fin (2 ^ 2), if 0 ≤ j.1 ∧ j.1 < 4 then ‖a j‖ else 0) = 0 then 1
      else (∑ j : Fin (2 ^ 2), if 0 ≤ j.1 ∧ j.1 < 2 then ‖a j‖ else 0) /
        (∑ j : Fin (2 ^ 2), if 0 ≤ j.1 ∧ j.1 < 4 then ‖a j‖ else 0)) = 1
    rw [h4, h2]; norm_num
  have hentry := congr_arg (fun φ : QState intQubitTyOf qubitBasisFam X ↦ φ.ofLp x00) hc
  have hL : (unitaryEquiv (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 1) (fun _ ↦ rfl)
      (regFinset_intReg1_subset h1X) (qspGateStep 2 a θ 0 0)) (qspZeroState 2)).ofLp x00 = 1 := by
    unfold qspZeroState
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [liftUnitary_intReg1_apply]
    have hall : ∀ q : X, q.1 ≠ 1 → x00 q = x00 q := fun _ _ ↦ rfl
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hall).elim)]
    change (qspGateStep 2 a θ 0 0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ false) (fun _ ↦ false) = 1
    unfold qspGateStep
    rw [qspGate_apply_zero]
    simp [hγ]
  have hR : (c • qspTargetState 2 a θ).ofLp x00 = 0 := by
    change c * (qspTargetState 2 a θ).ofLp x00 = 0
    unfold qspTargetState
    dsimp only [WithLp.ofLp_toLp]
    have hb0 : bitsToNat (fun j : Fin 2 ↦
        x00 ⟨(j.1 : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) = 0 := by
      rw [bitsToNat_succ, bitsToNat_succ, bitsToNat_zero]; rfl
    simp [hb0, a]
  rw [hL, hR] at hentry
  exact one_ne_zero hentry

/-! ### Repaired Single-Coin Recursive `QSP` in `RQC⁺⁺` (Example 6.2 + Remark 6.1) -/

/-- Classical parameter variables `(k, x)` for the repaired binary-tree QSP recursion. -/
inductive QSPTreeCVar : Type where
  | k
  | x
  deriving DecidableEq

/-- Procedure identifier `QSP_tree` of arity 2 for repaired recursive QSP in `RQC⁺⁺`. -/
inductive QSPTreeProc : Type where
  | qspTree
  deriving DecidableEq

/-- Embedding of formal parameter tuple `(k, x)`. -/
@[expose] public def qspTreeVarsEmb : Fin 2 ↪ QSPTreeCVar :=
  ⟨fun i ↦ if i = 0 then .k else .x, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Repaired recursive QSP program in `RQC⁺⁺` (Example 6.2 + Remark 6.1):
```
QSP_tree(k, x) ⇐
  if k < n then
    U_{k, x}[q[k + 1]];
    qif[q[k + 1]] |0⟩ → QSP_tree(k + 1, 2 * x)
                □ |1⟩ → QSP_tree(k + 1, 2 * x + 1)
    fiq
  fi
```
This uses ONLY single-coin `qif[q[k+1]]` statements, satisfies strict coin disjointness at
every recursion level, and recurses through all `n` qubits starting from `QSP_tree(0, 0)`. -/
noncomputable def qspTreeEnv (n : ℕ) (a : Fin (2 ^ n) → ℂ) (θ : Fin (2 ^ n) → ℝ) :
    ProcEnv (CVar := QSPTreeCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam
      (fun _ : QSPTreeProc ↦ 2) :=
  fun _ ↦
    { params := qspTreeVarsEmb
      body :=
        RQCProg.iteSkip intQubitTyOf qubitBasisFam (fun _ : QSPTreeProc ↦ 2)
          (fun σ ↦ decide (σ .k < (n : ℤ)))
          (.seq
            (intGate1 (fun σ ↦ σ .k + 1)
              (fun σ ↦ qspGateStep n a θ (σ .k).toNat (σ .x).toNat))
            (compQif1 (fun σ ↦ σ .k + 1)
              (.call .qspTree (fun i σ ↦ if i = 0 then σ .k + 1 else 2 * σ .x))
              (.call .qspTree (fun i σ ↦ if i = 0 then σ .k + 1 else 2 * σ .x + 1)))) }

/-- Subtree state prepared on `q[k+1:n]` by `QSP_tree(k, x)` from `|0⟩^{⊗(n-k)}`, multiplied by
`√(S_{u,v})`: equals `∑_{suf} e^{i (θ(u + suf) - θ(u)) / 2} √(|a(u + suf)|) |suf⟩`. -/
private theorem qspTree_unitEval_aux (n : ℕ) (a : Fin (2 ^ n) → ℂ) (θ : Fin (2 ^ n) → ℝ) :
    ∀ (r : ℕ) (k : ℕ) (hk : k + r = n) (x : ℕ) (hx : x < 2 ^ k)
      (X : Finset ℤ) (hsub : Finset.Icc ((k : ℤ) + 1) (n : ℤ) ⊆ X)
      (σ : Store QSPTreeCVar ℤ) (args : Fin 2 → Store QSPTreeCVar ℤ → ℤ),
      args 0 σ = (k : ℤ) → args 1 σ = (x : ℤ) →
      ∃ U : Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ,
        RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QSPTreeProc ↦ 2) .param
          (qspTreeEnv n a θ) X (.call .qspTree args) σ σ U ∧
        ∀ y : QConfig intQubitTyOf qubitBasisFam X,
          (Real.sqrt (qspSubSum n a (2 ^ r * x) (2 ^ r * x + 2 ^ r)) : ℂ) *
            (U : Matrix (QConfig intQubitTyOf qubitBasisFam X)
              (QConfig intQubitTyOf qubitBasisFam X) ℂ) y (fun _ ↦ false) =
          if ∀ q : X, q.1 ∉ Finset.Icc ((k : ℤ) + 1) (n : ℤ) → y q = false then
            let suf : Fin r → Bool := fun j ↦
              y ⟨(k : ℤ) + (j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
            have hu : 2 ^ r * x < 2 ^ n := by
              have h1 : 2 ^ r * x < 2 ^ r * 2 ^ k :=
                Nat.mul_lt_mul_of_pos_left hx (Nat.two_pow_pos r)
              rwa [← pow_add, add_comm, hk] at h1
            have hj : 2 ^ r * x + bitsToNat suf < 2 ^ n := by
              have h2 := bitsToNat_lt suf
              have h3 : 2 ^ r * (x + 1) ≤ 2 ^ n := by
                have h4 : 2 ^ r * (x + 1) ≤ 2 ^ r * 2 ^ k :=
                  Nat.mul_le_mul_left (2 ^ r) hx
                rwa [← pow_add, add_comm r k, hk] at h4
              rw [Nat.mul_add, Nat.mul_one] at h3
              omega
            Complex.exp (Complex.I * (((θ ⟨2 ^ r * x + bitsToNat suf, hj⟩ -
                θ ⟨2 ^ r * x, hu⟩) / 2 : ℝ) : ℂ)) *
              (Real.sqrt ‖a ⟨2 ^ r * x + bitsToNat suf, hj⟩‖ : ℂ)
          else 0
  | 0, k, hk, x, hx, X, hsub, σ, args, ha0, ha1 => by
      have hkn : k = n := by omega
      let σ₁ := updateSimul σ qspTreeVarsEmb (fun i ↦ args i σ)
      have hk1 : σ₁ .k = (k : ℤ) := by
        have h := updateSimul_apply_eq σ qspTreeVarsEmb (fun i ↦ args i σ) 0
        change σ₁ .k = args 0 σ at h
        exact h.trans ha0
      have hb : decide (σ₁ .k < (n : ℤ)) = false := by
        simp only [hk1, hkn, lt_self_iff_false, decide_false]
      refine ⟨1, .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QSPTreeProc ↦ 2)
        (.iteSkip_false intQubitTyOf qubitBasisFam (fun _ : QSPTreeProc ↦ 2) hb), ?_⟩
      intro y
      rw [Submonoid.coe_one, Matrix.one_apply]
      have hempty : Finset.Icc ((k : ℤ) + 1) (n : ℤ) = ∅ := by
        ext z; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have hall_iff : (y = fun _ ↦ false) ↔
          (∀ q : X, q.1 ∉ Finset.Icc ((k : ℤ) + 1) (n : ℤ) → y q = false) := by
        rw [hempty]
        exact ⟨fun h q _ ↦ by rw [h], fun h ↦ funext fun q ↦ h q (Finset.notMem_empty _)⟩
      have hx' : x < 2 ^ n := by rwa [← hkn]
      by_cases hy0 : y = fun _ ↦ false
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hy0).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (hall_iff.mp hy0)).elim)]
        simp only [pow_zero, one_mul, mul_one, bitsToNat_zero, add_zero, sub_self, zero_div,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
        rw [qspSubSum_singleton n a ⟨x, hx'⟩]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hy0 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hy0 (hall_iff.mpr h)).elim), mul_zero]
  | r + 1, k, hk, x, hx, X, hsub, σ, args, ha0, ha1 => by
      let σ₁ := updateSimul σ qspTreeVarsEmb (fun i ↦ args i σ)
      have hk1 : σ₁ .k = (k : ℤ) := by
        have h := updateSimul_apply_eq σ qspTreeVarsEmb (fun i ↦ args i σ) 0
        change σ₁ .k = args 0 σ at h
        exact h.trans ha0
      have hx1 : σ₁ .x = (x : ℤ) := by
        have h := updateSimul_apply_eq σ qspTreeVarsEmb (fun i ↦ args i σ) 1
        change σ₁ .x = args 1 σ at h
        exact h.trans ha1
      have hb : decide (σ₁ .k < (n : ℤ)) = true := by
        simp only [hk1, decide_eq_true_eq]; omega
      have hkp1 : ((k : ℤ) + 1) ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hkp1' : σ₁ .k + 1 ∈ X := by rwa [hk1]
      have hsub' : Finset.Icc (((k + 1 : ℕ) : ℤ) + 1) (n : ℤ) ⊆
          X \ regFinset (intReg1 (σ₁ .k + 1)) := by
        intro z hz
        rw [Finset.mem_sdiff, mem_regFinset_intReg1, hk1]
        have h1 := (Finset.mem_Icc.mp hz).1
        have h2 := (Finset.mem_Icc.mp hz).2
        exact ⟨hsub (Finset.mem_Icc.mpr ⟨by omega, h2⟩), by omega⟩
      have hgate :
          RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QSPTreeProc ↦ 2) .param
            (qspTreeEnv n a θ) X
            (intGate1 (fun s ↦ s .k + 1)
              (fun s ↦ qspGateStep n a θ (s .k).toNat (s .x).toNat)) σ₁ σ₁
            (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 (σ₁ .k + 1)) (fun _ ↦ rfl)
              (regFinset_intReg1_subset hkp1')
              (qspGateStep n a θ (σ₁ .k).toNat (σ₁ .x).toNat)) :=
        RQCUnitEval.intGate1 (fun s ↦ s .k + 1)
          (fun s ↦ qspGateStep n a θ (s .k).toNat (s .x).toNat) σ₁ hkp1'
      obtain ⟨U₀, hU₀_eval, hU₀_spec⟩ :=
        qspTree_unitEval_aux n a θ r (k + 1) (by omega) (2 * x)
          (by rw [pow_succ]; omega) (X \ regFinset (intReg1 (σ₁ .k + 1))) hsub' σ₁
          (fun i s ↦ if i = 0 then s .k + 1 else 2 * s .x)
          (by simp [hk1, Nat.cast_add]) (by simp [hx1])
      obtain ⟨U₁, hU₁_eval, hU₁_spec⟩ :=
        qspTree_unitEval_aux n a θ r (k + 1) (by omega) (2 * x + 1)
          (by rw [pow_succ]; omega) (X \ regFinset (intReg1 (σ₁ .k + 1))) hsub' σ₁
          (fun i s ↦ if i = 0 then s .k + 1 else 2 * s .x + 1)
          (by simp [hk1, Nat.cast_add]) (by simp [hx1])
      have hqif := RQCUnitEval.compQif1 (fun s : Store QSPTreeCVar ℤ ↦ s .k + 1) hkp1'
        hU₀_eval hU₁_eval
      refine ⟨_, .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QSPTreeProc ↦ 2)
        (.iteSkip_true intQubitTyOf qubitBasisFam (fun _ : QSPTreeProc ↦ 2) hb
          (.seq hgate hqif)), ?_⟩
      intro y
      rw [Submonoid.coe_mul, Matrix.mul_apply]
      let z0 : QConfig intQubitTyOf qubitBasisFam X := fun _ ↦ false
      let z1 : QConfig intQubitTyOf qubitBasisFam X :=
        Function.update z0 ⟨σ₁ .k + 1, hkp1'⟩ (y ⟨σ₁ .k + 1, hkp1'⟩)
      have hsum_single :
          (∑ z : QConfig intQubitTyOf qubitBasisFam X,
            (compMultiplexor1 X (σ₁ .k + 1) hkp1' U₀ U₁ : Matrix _ _ ℂ) y z *
            (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 (σ₁ .k + 1)) (fun _ ↦ rfl)
                (regFinset_intReg1_subset hkp1')
                (qspGateStep n a θ (σ₁ .k).toNat (σ₁ .x).toNat) : Matrix _ _ ℂ) z z0) =
          (compMultiplexor1 X (σ₁ .k + 1) hkp1' U₀ U₁ : Matrix _ _ ℂ) y z1 *
          (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 (σ₁ .k + 1)) (fun _ ↦ rfl)
              (regFinset_intReg1_subset hkp1')
              (qspGateStep n a θ (σ₁ .k).toNat (σ₁ .x).toNat) : Matrix _ _ ℂ) z1 z0 := by
        rw [Finset.sum_eq_single z1]
        · intro z _ hzz1
          rw [compMultiplexor1_apply, liftUnitary_intReg1_apply]
          by_cases hzm : y ⟨σ₁ .k + 1, hkp1'⟩ = z ⟨σ₁ .k + 1, hkp1'⟩
          · have hnot : ¬ ∀ q : X, q.1 ≠ σ₁ .k + 1 → z q = z0 q := by
              intro hall
              apply hzz1
              funext q
              by_cases hqk : q = ⟨σ₁ .k + 1, hkp1'⟩
              · subst hqk; simp [z1, hzm]
              · simpa [z1, hqk] using hall q (fun h ↦ hqk (Subtype.ext h))
            rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hzm h).elim), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum_single, compMultiplexor1_apply, liftUnitary_intReg1_apply]
      have hz1_m : z1 ⟨σ₁ .k + 1, hkp1'⟩ = y ⟨σ₁ .k + 1, hkp1'⟩ := by simp [z1]
      have hz1_rest : ∀ q : X, q.1 ≠ σ₁ .k + 1 → z1 q = z0 q := by
        intro q hqk
        have hne : q ≠ ⟨σ₁ .k + 1, hkp1'⟩ := fun h ↦ hqk (congr_arg Subtype.val h)
        simp [z1, hne]
      have hz1_sub :
          (fun q : ↑(X \ regFinset (intReg1 (σ₁ .k + 1))) ↦ z1 ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) =
            fun _ ↦ false := by
        funext ⟨q, hq⟩
        have hne : q ≠ σ₁ .k + 1 := by
          intro h; exact (Finset.mem_sdiff.mp hq).2 ((mem_regFinset_intReg1 _ _).mpr h)
        exact hz1_rest ⟨q, (Finset.mem_sdiff.mp hq).1⟩ hne
      rw [hz1_m, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hz1_rest).elim), hz1_sub]
      have hy_cast : y ⟨σ₁ .k + 1, hkp1'⟩ = y ⟨(k : ℤ) + 1, hkp1⟩ :=
        congr_arg y (Subtype.ext (by simp [hk1]))
      have hgate_eval :
          (qspGateStep n a θ (σ₁ .k).toNat (σ₁ .x).toNat :
              Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ y ⟨σ₁ .k + 1, hkp1'⟩) (fun _ ↦ z0 ⟨σ₁ .k + 1, hkp1'⟩) =
            if y ⟨(k : ℤ) + 1, hkp1⟩ then
              Complex.exp (Complex.I * ((qspBeta n θ k x / 2 : ℝ) : ℂ)) *
                (Real.sqrt (1 - qspGamma n a k x) : ℂ)
            else (Real.sqrt (qspGamma n a k x) : ℂ) := by
        have hy_fn : (fun _ : Fin 1 ↦ y ⟨σ₁ .k + 1, hkp1'⟩) =
            (fun _ : Fin 1 ↦ y ⟨(k : ℤ) + 1, hkp1⟩) := funext fun _ ↦ hy_cast
        have hz_fn : (fun _ : Fin 1 ↦ z0 ⟨σ₁ .k + 1, hkp1'⟩) = (fun _ : Fin 1 ↦ false) := rfl
        rw [hy_fn, hz_fn, hk1, hx1, Int.toNat_natCast, Int.toNat_natCast]
        exact qspGate_apply_zero _ _ (qspGamma_mem_unit n a k x).1 (qspGamma_mem_unit n a k x).2
          (fun _ ↦ y ⟨(k : ℤ) + 1, hkp1⟩)
      rw [hgate_eval, hy_cast]
      set u := 2 ^ (r + 1) * x
      set v := 2 ^ (r + 1) * x + 2 ^ (r + 1)
      set w := 2 ^ (r + 1) * x + 2 ^ r
      have hnk : n - k = r + 1 := by omega
      have hu_eq : 2 ^ (n - k) * x = u := by rw [hnk]
      have hv_eq : 2 ^ (n - k) * x + 2 ^ (n - k) = v := by rw [hnk]
      have hw_eq : (u + v) / 2 = w := by
        dsimp only [u, v, w]; rw [pow_succ]; omega
      have h2x_u : 2 ^ r * (2 * x) = u := by dsimp only [u]; rw [pow_succ]; ring
      have h2x_v : 2 ^ r * (2 * x) + 2 ^ r = w := by
        dsimp only [w]; rw [pow_succ]; ring
      have h2x1_u : 2 ^ r * (2 * x + 1) = w := by
        dsimp only [w]; rw [pow_succ]; ring
      have h2x1_v : 2 ^ r * (2 * x + 1) + 2 ^ r = v := by
        dsimp only [v]; rw [pow_succ]; ring
      have hadd_uv : qspSubSum n a u v = qspSubSum n a u w + qspSubSum n a w v :=
        qspSubSum_add n a (Nat.le_add_right u (2 ^ r)) (by dsimp only [w, v]; rw [pow_succ]; omega)
      have hout_iff :
          (∀ q : ↑(X \ regFinset (intReg1 (σ₁ .k + 1))),
              q.1 ∉ Finset.Icc (((k + 1 : ℕ) : ℤ) + 1) (n : ℤ) →
              y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ = false) ↔
            ∀ q : X, q.1 ∉ Finset.Icc ((k : ℤ) + 1) (n : ℤ) → y q = false := by
        constructor
        · intro h ⟨q, hq⟩ hnot
          dsimp only at hnot
          have hne : q ≠ σ₁ .k + 1 := by
            rw [hk1]; intro hc; exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hmem : q ∈ X \ regFinset (intReg1 (σ₁ .k + 1)) :=
            Finset.mem_sdiff.mpr ⟨hq, by rw [mem_regFinset_intReg1]; exact hne⟩
          have hnot1 : q ∉ Finset.Icc (((k + 1 : ℕ) : ℤ) + 1) (n : ℤ) := by
            rw [Finset.mem_Icc] at hnot ⊢; omega
          exact h ⟨q, hmem⟩ hnot1
        · intro h ⟨q, hq⟩ hnot1
          dsimp only at hnot1
          have hne : q ≠ (k : ℤ) + 1 := by
            rw [← hk1]; intro hc
            exact (Finset.mem_sdiff.mp hq).2 ((mem_regFinset_intReg1 _ _).mpr hc)
          have hnot : q ∉ Finset.Icc ((k : ℤ) + 1) (n : ℤ) := by
            rw [Finset.mem_Icc] at hnot1 ⊢; omega
          exact h ⟨q, (Finset.mem_sdiff.mp hq).1⟩ hnot
      have hu_lt : u < 2 ^ n := by
        have h1 : 2 ^ (r + 1) * x < 2 ^ (r + 1) * 2 ^ k :=
          Nat.mul_lt_mul_of_pos_left hx (Nat.two_pow_pos (r + 1))
        rwa [← pow_add, add_comm (r + 1) k, hk] at h1
      have hw_lt : w < 2 ^ n := by
        have h1 : 2 ^ (r + 1) * (x + 1) ≤ 2 ^ n := by
          have h2 : 2 ^ (r + 1) * (x + 1) ≤ 2 ^ (r + 1) * 2 ^ k :=
            Nat.mul_le_mul_left (2 ^ (r + 1)) hx
          rwa [← pow_add, add_comm (r + 1) k, hk] at h2
        have h1' : w + 2 ^ r ≤ 2 ^ n := by
          calc w + 2 ^ r = 2 ^ (r + 1) * (x + 1) := by dsimp only [w]; rw [pow_succ]; ring
            _ ≤ 2 ^ n := h1
        have hpos2 : 0 < 2 ^ r := Nat.two_pow_pos r
        omega
      let yRest : QConfig intQubitTyOf qubitBasisFam (X \ regFinset (intReg1 (σ₁ .k + 1))) :=
        fun q ↦ y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩
      have hsuf_split :
          bitsToNat (fun j : Fin (r + 1) ↦
              y ⟨(k : ℤ) + (j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) =
            (if y ⟨(k : ℤ) + 1, hkp1⟩ then 2 ^ r else 0) +
            bitsToNat (fun j : Fin r ↦
              yRest ⟨((k + 1 : ℕ) : ℤ) + (j.1 : ℤ) + 1,
                hsub' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) := by
        rw [bitsToNat_succ]
        congr 1
        congr 1
        funext j
        dsimp only [yRest]
        congr 1; apply Subtype.ext; simp; omega
      cases hyk : y ⟨(k : ℤ) + 1, hkp1⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hspec := hU₀_spec yRest
        conv_lhs at hspec => rw [h2x_v, h2x_u]
        have hsqrt_mul :
            (Real.sqrt (qspSubSum n a u v) : ℂ) * (Real.sqrt (qspGamma n a k x) : ℂ) =
              (Real.sqrt (qspSubSum n a u w) : ℂ) := by
          unfold qspGamma
          dsimp only
          rw [hv_eq, hu_eq, hw_eq]
          by_cases h0 : qspSubSum n a u v = 0
          · have huw0 : qspSubSum n a u w = 0 := by
              have h1 := qspSubSum_nonneg n a u w
              have h2 := qspSubSum_nonneg n a w v
              linarith
            simp [h0, huw0]
          · simp only [h0, ↓reduceIte]
            have huv_pos : 0 < qspSubSum n a u v :=
              lt_of_le_of_ne (qspSubSum_nonneg n a u v) (Ne.symm h0)
            have hr : Real.sqrt (qspSubSum n a u v) *
                Real.sqrt (qspSubSum n a u w / qspSubSum n a u v) =
                Real.sqrt (qspSubSum n a u w) := by
              rw [← Real.sqrt_mul (le_of_lt huv_pos), mul_div_cancel₀ _ h0]
            exact_mod_cast hr
        let T := QConfig intQubitTyOf qubitBasisFam (X \ regFinset (intReg1 (σ₁ .k + 1)))
        calc (Real.sqrt (qspSubSum n a u v) : ℂ) *
              ((U₀ : Matrix T T ℂ) yRest (fun _ ↦ false) * (Real.sqrt (qspGamma n a k x) : ℂ))
            = ((Real.sqrt (qspSubSum n a u v) : ℂ) * (Real.sqrt (qspGamma n a k x) : ℂ)) *
                (U₀ : Matrix T T ℂ) yRest (fun _ ↦ false) := by ring
          _ = (Real.sqrt (qspSubSum n a u w) : ℂ) * (U₀ : Matrix T T ℂ) yRest (fun _ ↦ false) := by
                rw [hsqrt_mul]
          _ = _ := by
                rw [hspec]
                by_cases hout : ∀ q : X, q.1 ∉ Finset.Icc ((k : ℤ) + 1) (n : ℤ) → y q = false
                · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hout_iff.mpr hout)).elim),
                    ite_eq_left_iff.mpr (fun h ↦ (h hout).elim)]
                  simp only [hsuf_split, hyk, Bool.false_eq_true, ↓reduceIte, zero_add]
                  let suf : Fin r → Bool := fun j ↦
                    yRest ⟨((k + 1 : ℕ) : ℤ) + (j.1 : ℤ) + 1,
                      hsub' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
                  have h1lt : u + bitsToNat suf < 2 ^ n := by
                    have hs := bitsToNat_lt suf
                    have h2 : 2 ^ (r + 1) * (x + 1) ≤ 2 ^ n := by
                      have h3 : 2 ^ (r + 1) * (x + 1) ≤ 2 ^ (r + 1) * 2 ^ k :=
                        Nat.mul_le_mul_left (2 ^ (r + 1)) hx
                      rwa [← pow_add, add_comm (r + 1) k, hk] at h3
                    have h4 : u + 2 ^ r ≤ 2 ^ n := by
                      calc u + 2 ^ r ≤ u + 2 ^ (r + 1) := by rw [pow_succ]; omega
                        _ = 2 ^ (r + 1) * (x + 1) := by dsimp only [u]; ring
                        _ ≤ 2 ^ n := h2
                    omega
                  have h2lt : 2 ^ r * (2 * x) + bitsToNat suf < 2 ^ n := by rwa [h2x_u]
                  have h3lt : 2 ^ r * (2 * x) < 2 ^ n := by rwa [h2x_u]
                  have hidx : (⟨u + bitsToNat suf, h1lt⟩ : Fin (2 ^ n)) =
                      ⟨2 ^ r * (2 * x) + bitsToNat suf, h2lt⟩ :=
                    Fin.ext (by dsimp; rw [h2x_u])
                  have hu_idx : (⟨u, hu_lt⟩ : Fin (2 ^ n)) = ⟨2 ^ r * (2 * x), h3lt⟩ :=
                    Fin.ext (by dsimp; rw [h2x_u])
                  rw [← hidx, ← hu_idx]
                · rw [ite_eq_right_iff.mpr (fun h ↦ (hout (hout_iff.mp h)).elim),
                    ite_eq_right_iff.mpr (fun h ↦ (hout h).elim)]
      · simp only [↓reduceIte]
        have hspec := hU₁_spec yRest
        conv_lhs at hspec => rw [h2x1_v, h2x1_u]
        have hsqrt_mul :
            (Real.sqrt (qspSubSum n a u v) : ℂ) * (Real.sqrt (1 - qspGamma n a k x) : ℂ) =
              (Real.sqrt (qspSubSum n a w v) : ℂ) := by
          unfold qspGamma
          dsimp only
          rw [hv_eq, hu_eq, hw_eq]
          by_cases h0 : qspSubSum n a u v = 0
          · have hwv0 : qspSubSum n a w v = 0 := by
              have h1 := qspSubSum_nonneg n a u w
              have h2 := qspSubSum_nonneg n a w v
              linarith
            simp [h0, hwv0]
          · simp only [h0, ↓reduceIte]
            have huv_pos : 0 < qspSubSum n a u v :=
              lt_of_le_of_ne (qspSubSum_nonneg n a u v) (Ne.symm h0)
            have h1sub : 1 - qspSubSum n a u w / qspSubSum n a u v =
                qspSubSum n a w v / qspSubSum n a u v := by
              rw [hadd_uv]
              have hne : qspSubSum n a u w + qspSubSum n a w v ≠ 0 := by linarith
              field_simp [hne]; ring
            rw [h1sub]
            have hr : Real.sqrt (qspSubSum n a u v) *
                Real.sqrt (qspSubSum n a w v / qspSubSum n a u v) =
                Real.sqrt (qspSubSum n a w v) := by
              rw [← Real.sqrt_mul (le_of_lt huv_pos), mul_div_cancel₀ _ h0]
            exact_mod_cast hr
        have hbeta : qspBeta n θ k x = θ ⟨w, hw_lt⟩ - θ ⟨u, hu_lt⟩ := by
          unfold qspBeta
          dsimp only
          have hcond : 2 ^ (n - k) * x < 2 ^ n ∧
              (2 ^ (n - k) * x + (2 ^ (n - k) * x + 2 ^ (n - k))) / 2 < 2 ^ n := by
            rw [hv_eq, hu_eq, hw_eq]
            exact ⟨hu_lt, hw_lt⟩
          split_ifs
          congr 1
          · congr 1; apply Fin.ext; dsimp only; rw [hv_eq, hu_eq, hw_eq]
          · congr 1; apply Fin.ext; dsimp only; rw [hu_eq]
        let T := QConfig intQubitTyOf qubitBasisFam (X \ regFinset (intReg1 (σ₁ .k + 1)))
        calc (Real.sqrt (qspSubSum n a u v) : ℂ) *
              ((U₁ : Matrix T T ℂ) yRest (fun _ ↦ false) *
                (Complex.exp (Complex.I * ((qspBeta n θ k x / 2 : ℝ) : ℂ)) *
                  (Real.sqrt (1 - qspGamma n a k x) : ℂ)))
            = Complex.exp (Complex.I * ((qspBeta n θ k x / 2 : ℝ) : ℂ)) *
                (((Real.sqrt (qspSubSum n a u v) : ℂ) *
                    (Real.sqrt (1 - qspGamma n a k x) : ℂ)) *
                  (U₁ : Matrix T T ℂ) yRest (fun _ ↦ false)) := by ring
          _ = Complex.exp (Complex.I * ((qspBeta n θ k x / 2 : ℝ) : ℂ)) *
                ((Real.sqrt (qspSubSum n a w v) : ℂ) *
                  (U₁ : Matrix T T ℂ) yRest (fun _ ↦ false)) := by rw [hsqrt_mul]
          _ = _ := by
                rw [hspec]
                by_cases hout : ∀ q : X, q.1 ∉ Finset.Icc ((k : ℤ) + 1) (n : ℤ) → y q = false
                · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hout_iff.mpr hout)).elim),
                    ite_eq_left_iff.mpr (fun h ↦ (h hout).elim)]
                  simp only [hsuf_split, hyk, ↓reduceIte, hbeta]
                  let suf : Fin r → Bool := fun j ↦
                    yRest ⟨((k + 1 : ℕ) : ℤ) + (j.1 : ℤ) + 1,
                      hsub' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
                  have h1lt : u + (2 ^ r + bitsToNat suf) < 2 ^ n := by
                    have hs := bitsToNat_lt suf
                    have h2 : 2 ^ (r + 1) * (x + 1) ≤ 2 ^ n := by
                      have h3 : 2 ^ (r + 1) * (x + 1) ≤ 2 ^ (r + 1) * 2 ^ k :=
                        Nat.mul_le_mul_left (2 ^ (r + 1)) hx
                      rwa [← pow_add, add_comm (r + 1) k, hk] at h3
                    have h4 : u + (2 ^ r + 2 ^ r) ≤ 2 ^ n := by
                      calc u + (2 ^ r + 2 ^ r) = 2 ^ (r + 1) * (x + 1) := by
                            dsimp only [u]; rw [pow_succ]; ring
                        _ ≤ 2 ^ n := h2
                    omega
                  have h2lt : 2 ^ r * (2 * x + 1) + bitsToNat suf < 2 ^ n := by
                    have heq : 2 ^ r * (2 * x + 1) + bitsToNat suf =
                        u + (2 ^ r + bitsToNat suf) := by
                      rw [h2x1_u]; dsimp only [w, u]; omega
                    rwa [heq]
                  have h3lt : 2 ^ r * (2 * x + 1) < 2 ^ n := by rwa [h2x1_u]
                  have hidx : (⟨u + (2 ^ r + bitsToNat suf), h1lt⟩ : Fin (2 ^ n)) =
                      ⟨2 ^ r * (2 * x + 1) + bitsToNat suf, h2lt⟩ :=
                    Fin.ext (by dsimp; rw [h2x1_u]; dsimp only [w]; omega)
                  have hw_idx : (⟨w, hw_lt⟩ : Fin (2 ^ n)) = ⟨2 ^ r * (2 * x + 1), h3lt⟩ :=
                    Fin.ext (by dsimp; rw [h2x1_u])
                  rw [← mul_assoc, ← Complex.exp_add, hidx, hw_idx]
                  congr 2
                  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
                  ring
                · rw [ite_eq_right_iff.mpr (fun h ↦ (hout (hout_iff.mp h)).elim),
                    ite_eq_right_iff.mpr (fun h ↦ (hout h).elim), mul_zero]

/-- Repaired Example 6.2 (with Remark 6.1 single-coin reduction): full small-step operational
correctness of `QSP_tree(0, 0)` in `RQC⁺⁺`. For all `n : ℕ`, all `a : Fin (2 ^ n) → ℂ` with
`qspTotalNorm n a > 0`, all polar phase vectors `θ`, and all classical stores `σ`, executing
`QSP_tree(0, 0)` on `|0⟩^{⊗ n}` terminates, preserves `σ`, and prepares
`e^{-i θ_0 / 2} • qspTargetState n a θ`. -/
theorem example62_repaired_qsp_multiStep (n : ℕ) (a : Fin (2 ^ n) → ℂ) (θ : Fin (2 ^ n) → ℝ)
    (hpos : 0 < qspTotalNorm n a) (σ : Store QSPTreeCVar ℤ) :
    RQCMultiStep intQubitTyOf qubitBasisFam (fun _ : QSPTreeProc ↦ 2) .param
      (qspTreeEnv n a θ) (Finset.Icc (1 : ℤ) n)
      (some (.call .qspTree (fun _ _ ↦ 0)), σ, qspZeroState n)
      (none, σ,
        Complex.exp (-(Complex.I * ((θ ⟨0, Nat.two_pow_pos n⟩ / 2 : ℝ) : ℂ))) •
          qspTargetState n a θ) := by
  have hsub0 : Finset.Icc (((0 : ℕ) : ℤ) + 1) (n : ℤ) ⊆ Finset.Icc (1 : ℤ) n := by simp
  obtain ⟨U, hU_eval, hU_spec⟩ :=
    qspTree_unitEval_aux n a θ n 0 (zero_add n) 0 (by simp)
      (Finset.Icc (1 : ℤ) n) hsub0 σ (fun _ _ ↦ 0) rfl rfl
  have hstate :
      unitaryEquiv U (qspZeroState n) =
        Complex.exp (-(Complex.I * ((θ ⟨0, Nat.two_pow_pos n⟩ / 2 : ℝ) : ℂ))) •
          qspTargetState n a θ := by
    ext y
    unfold qspZeroState
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsqrt_ne : (Real.sqrt (qspTotalNorm n a) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hsp := hU_spec y
    simp only [mul_zero, zero_add, qspSubSum_zero_two_pow] at hsp
    have hall : ∀ q : Finset.Icc (1 : ℤ) n, q.1 ∉ Finset.Icc (((0 : ℕ) : ℤ) + 1) (n : ℤ) →
        y q = false := by
      intro q hnot; exfalso; apply hnot; simp [q.2]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hall).elim)] at hsp
    have hU_y :
        (U : Matrix (QConfig intQubitTyOf qubitBasisFam (Finset.Icc (1 : ℤ) n))
          (QConfig intQubitTyOf qubitBasisFam (Finset.Icc (1 : ℤ) n)) ℂ) y (fun _ ↦ false) =
        ((Real.sqrt (qspTotalNorm n a) : ℝ) : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (((θ ⟨bitsToNat (fun j : Fin n ↦
              y ⟨(j.1 : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩), bitsToNat_lt _⟩ -
              θ ⟨0, Nat.two_pow_pos n⟩) / 2 : ℝ) : ℂ)) *
            (Real.sqrt ‖a ⟨bitsToNat (fun j : Fin n ↦
              y ⟨(j.1 : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩),
              bitsToNat_lt _⟩‖ : ℂ)) := by
      have h1 := congr_arg (fun z : ℂ ↦ ((Real.sqrt (qspTotalNorm n a) : ℝ) : ℂ)⁻¹ * z) hsp
      rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul] at h1
      have hfn :
          (fun j : Fin n ↦
              y ⟨((0 : ℕ) : ℤ) + (j.1 : ℤ) + 1,
                hsub0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) =
            (fun j : Fin n ↦
              y ⟨(j.1 : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) := by
        funext j; congr 1; apply Subtype.ext; simp
      simpa only [hfn] using h1
    rw [hU_y]
    change _ = Complex.exp (-(Complex.I * ((θ ⟨0, Nat.two_pow_pos n⟩ / 2 : ℝ) : ℂ))) *
      (qspTargetState n a θ).ofLp y
    unfold qspTargetState
    dsimp only [WithLp.ofLp_toLp]
    have hexp :
        Complex.exp (Complex.I * (((θ ⟨bitsToNat (fun j : Fin n ↦
            y ⟨(j.1 : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩), bitsToNat_lt _⟩ -
            θ ⟨0, Nat.two_pow_pos n⟩) / 2 : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * ((θ ⟨0, Nat.two_pow_pos n⟩ / 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((θ ⟨bitsToNat (fun j : Fin n ↦
            y ⟨(j.1 : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩),
            bitsToNat_lt _⟩ / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp]; ring
  rw [← hstate]
  exact rqcMultiStep_of_unitEval intQubitTyOf qubitBasisFam (fun _ : QSPTreeProc ↦ 2) hU_eval
    (qspZeroState n)

/-- When the initial polar phase vanishes (`θ 0 = 0`, which always holds up to normalizing the
global phase of `a`), repaired `QSP_tree(0, 0)` prepares `qspTargetState n a θ` literally with
global phase `1`. -/
theorem example62_repaired_qsp_exact_of_theta_zero (n : ℕ) (a : Fin (2 ^ n) → ℂ)
    (θ : Fin (2 ^ n) → ℝ) (hpos : 0 < qspTotalNorm n a)
    (hθ0 : θ ⟨0, Nat.two_pow_pos n⟩ = 0) (σ : Store QSPTreeCVar ℤ) :
    RQCMultiStep intQubitTyOf qubitBasisFam (fun _ : QSPTreeProc ↦ 2) .param
      (qspTreeEnv n a θ) (Finset.Icc (1 : ℤ) n)
      (some (.call .qspTree (fun _ _ ↦ 0)), σ, qspZeroState n)
      (none, σ, qspTargetState n a θ) := by
  have h := example62_repaired_qsp_multiStep n a θ hpos σ
  rw [hθ0, zero_div, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul] at h
  exact h

end Papers.arxiv_2311_01725
