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
public import Papers.arxiv_2311_01725.QFT

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example 5.2: Recursive QFT Counterexamples and Repaired `RQC⁺⁺` Program

This module formalizes the recursive `RQC⁺⁺` program for Example 5.2 (`main.tex:326–340`) of
Ying and Zhang, *Quantum Recursive Programming with Quantum Case Statements* (`arXiv:2311.01725`),
building on the mathematical QFT and Table 4 decompositions in `QFT.lean`:

* **Counterexamples to the three literal discrepancies in Example 5.2 (`main.tex:326–340`)**:
  1. `example52_literal_rotate_nonterminating`: the unguarded recursion
     `Rotate(m, n) ⇐ Rotate(m, n - 1); qif ...` (line 333) diverges unconditionally.
  2. `example52_literal_phase_index_ne`: applying `R_n[q[m]]` instead of `R_{n-m+1}[q[m]]`
     (line 334) yields the wrong gate already at `m = 2, n = 3` (`R_3 ≠ R_2`).
  3. `example52_literal_nested_reverse_ne`: placing `Reverse(m, n)` inside recursive `QFT(m, n)`
     (lines 328–331) composes `Reverse(1, 3) * Reverse(2, 3) ≠ Reverse(1, 3)` at `n = 3`.
* **Repaired recursive `QFT` in `RQC⁺⁺`**: guarding `Rotate(m, n)` with `if m < n`, indexing
  `R_{n-m+1}`, and factoring `QFTBody(m, n)` before a single top-level `Reverse(m, n)`
  recovers `QFT(n)` exactly for all `m ≤ n` (`example52_repaired_qft_multiStep`).

## Main definitions

* `Papers.arxiv_2311_01725.litRotateEnv`: literal unguarded `Rotate(m, n)` from `main.tex:333`.
* `Papers.arxiv_2311_01725.qftRepairedEnv`: repaired recursive `QFT` environment in `RQC⁺⁺`.

## Main results

* `Papers.arxiv_2311_01725.example52_literal_rotate_nonterminating`,
  `example52_literal_phase_index_ne`, `example52_literal_nested_reverse_ne`:
  verified counterexamples to literal Example 5.2.
* `Papers.arxiv_2311_01725.example52_repaired_qft_unitEval`,
  `example52_repaired_qft_multiStep`: full operational correctness of repaired recursive
  `QFT(m, n)` in `RQC⁺⁺` for all `m ≤ n`.
-/

public section

namespace Papers.arxiv_2311_01725

open scoped BigOperators Matrix Real
open Cslib.Quantum

private lemma qftProg_ite_true_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)

private lemma qftProg_ite_false_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)

/-! ### Counterexamples to the Three Literal Discrepancies in Example 5.2 (`main.tex:326–340`) -/

/-- Classical parameter variables `(m, n)` for Example 5.2 (`QFT`, `Rotate`, `Reverse`). -/
inductive QFTCVar : Type where
  | m
  | n
  deriving DecidableEq

/-- Embedding of formal parameter tuple `(m, n)`. -/
@[expose] public def qftVarsEmb : Fin 2 ↪ QFTCVar :=
  ⟨fun i ↦ if i = 0 then .m else .n, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma updateSimul_qft_m (σ : Store QFTCVar ℤ) (vals : Fin 2 → ℤ) :
    updateSimul σ qftVarsEmb vals .m = vals 0 := by
  have h := updateSimul_apply_eq σ qftVarsEmb vals 0
  exact h

private lemma updateSimul_qft_n (σ : Store QFTCVar ℤ) (vals : Fin 2 → ℤ) :
    updateSimul σ qftVarsEmb vals .n = vals 1 := by
  have h := updateSimul_apply_eq σ qftVarsEmb vals 1
  exact h

/-- Procedure identifier for the literal unguarded `Rotate(m, n)` from `main.tex:333–336`. -/
inductive LitRotateProc : Type where
  | rotate
  deriving DecidableEq

/-- Literal `Rotate(m, n)` declaration from `main.tex:333–336`:
`Rotate(m, n) ⇐ Rotate(m, n - 1); qif[q[n]] (|0⟩ → skip □ |1⟩ → R_n[q[m]]) fiq`,
missing any base-case guard `if m < n`. -/
noncomputable def litRotateEnv :
    ProcEnv (CVar := QFTCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam
      (fun _ : LitRotateProc ↦ 2) :=
  fun _ ↦
    { params := qftVarsEmb
      body :=
        .seq (.call .rotate (fun i σ ↦ if i = 0 then σ .m else σ .n - 1))
          (compQif1 (fun σ ↦ σ .n) .skip
            (intGate1 (fun σ ↦ σ .m) (fun σ ↦ phaseR (σ .n).toNat))) }

/-- Counterexample 1 to literal Example 5.2 (`main.tex:333`): the unguarded recursive procedure
`Rotate(m, n) ⇐ Rotate(m, n - 1); qif ...` has NO terminating execution in `RQC⁺⁺` for any
variable set `X`, parameters `(m, n)`, classical store `σ`, or input quantum state `|ψ⟩`. -/
theorem example52_literal_rotate_nonterminating (X : Finset ℤ) (m n : ℤ)
    (σ σ' : Store QFTCVar ℤ) (ψ ψ' : QState intQubitTyOf qubitBasisFam X) :
    ¬ RQCMultiStep intQubitTyOf qubitBasisFam (fun _ : LitRotateProc ↦ 2) .param litRotateEnv X
      (some (.call .rotate (fun i _ ↦ if i = 0 then m else n)), σ, ψ) (none, σ', ψ') := by
  intro hms
  obtain ⟨U, hU, _⟩ := rqcUnitEval_of_multiStep intQubitTyOf qubitBasisFam _ hms
  have hno : ∀ (Y : Finset ℤ)
      (C : RQCProg (CVar := QFTCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam
        (fun _ : LitRotateProc ↦ 2))
      (s s' : Store QFTCVar ℤ)
      (V : Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam Y) ℂ),
      RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : LitRotateProc ↦ 2) .param litRotateEnv
        Y C s s' V →
      (∀ a, C ≠ .call .rotate a) ∧
        (∀ a, C ≠ .block qftVarsEmb a (litRotateEnv .rotate).body) ∧
        C ≠ (litRotateEnv .rotate).body := by
    intro Y C s s' V h
    induction h with
    | seq _ _ ih1 _ =>
        refine ⟨?_, ?_, ?_⟩
        · intro _ hc; cases hc
        · intro _ hc; cases hc
        · intro hc
          change _ = RQCProg.seq (.call LitRotateProc.rotate _) _ at hc
          cases hc
          exact ih1.1 _ rfl
    | block _ _ _ ih =>
        refine ⟨?_, ?_, ?_⟩
        · intro _ hc; cases hc
        · intro a hc; cases hc; exact ih.2.2 rfl
        · intro hc; cases hc
    | call_copy hmode _ _ => cases hmode
    | call_param _ _ ih =>
        refine ⟨?_, ?_, ?_⟩
        · intro a hc; cases hc; exact ih.2.1 _ rfl
        · intro _ hc; cases hc
        · intro hc; cases hc
    | _ =>
        refine ⟨?_, ?_, ?_⟩
        · intro _ hc; cases hc
        · intro _ hc; cases hc
        · intro hc; cases hc
  exact (hno X _ σ σ' U hU).1 _ rfl

/-- Counterexample 2 to literal Example 5.2 (`main.tex:334`): at `m = 2, n = 3`, Table 4
requires `C(R_2)[q_3, q_2]` (`R_{n - m + 1} = R_2`), whereas literal line 334 applies `R_n = R_3`,
and `R_3 ≠ R_2`. -/
theorem example52_literal_phase_index_ne : phaseR 3 ≠ phaseR (3 - 2 + 1) := by
  intro h
  have hentry := congr_fun (congr_fun (congr_arg Subtype.val h) (fun _ ↦ true)) (fun _ ↦ true)
  simp only [phaseR_apply, ↓reduceIte] at hentry
  have hL : Complex.exp (2 * Real.pi * Complex.I / ((2 ^ 3 : ℕ) : ℂ)) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have hR : Complex.exp (2 * Real.pi * Complex.I / ((2 ^ 2 : ℕ) : ℂ)) =
      Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [hL, hR] at hentry
  have hre := congr_arg Complex.re hentry
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four,
    Real.cos_pi_div_two] at hre
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

/-- Counterexample 3 to literal Example 5.2 (`main.tex:328–331`): placing `Reverse(m, n)` inside
recursive `QFT(m, n)` composes `Reverse(1, 3)` after `Reverse(2, 3)` at `n = 3`, which permutes
qubits `(1, 2, 3) ↦ (2, 3, 1)` rather than `(3, 2, 1)`, so
`Reverse(1, 3) * Reverse(2, 3) ≠ Reverse(1, 3)`. -/
theorem example52_literal_nested_reverse_ne :
    let X : Finset ℤ := Finset.Icc 1 3
    reverseUnitary X 1 3 le_rfl *
      reverseUnitary X 2 3 (Finset.Icc_subset_Icc_left (by omega)) ≠
    reverseUnitary X 1 3 le_rfl := by
  intro X h
  have h23_one : reverseUnitary X 2 3 (Finset.Icc_subset_Icc_left (by omega)) = 1 := by
    have h' : reverseUnitary X 1 3 le_rfl *
        reverseUnitary X 2 3 (Finset.Icc_subset_Icc_left (by omega)) =
        reverseUnitary X 1 3 le_rfl * 1 := by simpa using h
    exact mul_left_cancel h'
  have hstep := reverseUnitary_step X 2 3 (by omega) (Finset.Icc_subset_Icc_left (by omega))
  dsimp only at hstep
  rw [reverseUnitary_eq_one_of_le X (2 + 1) (3 - 1) (by omega), one_mul] at hstep
  rw [hstep] at h23_one
  let x : QConfig intQubitTyOf qubitBasisFam X := fun q ↦ decide (q.1 = 2)
  have hentry := congr_fun (congr_fun (congr_arg Subtype.val h23_one) x) x
  rw [liftUnitary_intReg2_apply, swapGate_apply, Submonoid.coe_one, Matrix.one_apply] at hentry
  have hrest : ∀ q : X, q.1 ≠ 2 → q.1 ≠ 3 → x q = x q := fun _ _ _ ↦ rfl
  rw [qftProg_ite_true_of hrest, qftProg_ite_true_of rfl] at hentry
  simp [x] at hentry

/-! ### Repaired Recursive `QFT` in `RQC⁺⁺` (Example 5.2) -/

/-- Procedure identifiers for the repaired recursive `QFT` in `RQC⁺⁺`:
`qft`, `qftBody`, `rotate`, and `reverse`, each of arity `2`. -/
inductive QFTProc : Type where
  | qft
  | qftBody
  | rotate
  | reverse
  deriving DecidableEq

/-- Repaired recursive `QFT` declarations in `RQC⁺⁺` (fixing the three discrepancies of
`main.tex:326–340`):
* `Rotate(m, n) ⇐ if m < n then Rotate(m, n - 1); qif[q[n]] (|0⟩ → skip □ |1⟩ → R_{n-m+1}[q[m]])`
* `QFTBody(m, n) ⇐ H[q[m]]; if m < n then Rotate(m, n); QFTBody(m + 1, n) fi`
* `Reverse(m, n) ⇐ if m < n then SWAP[q[m], q[n]]; if m + 2 ≤ n then Reverse(m + 1, n - 1) fi fi`
* `QFT(m, n) ⇐ QFTBody(m, n); Reverse(m, n)` -/
noncomputable def qftRepairedEnv :
    ProcEnv (CVar := QFTCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
  | .rotate =>
      { params := qftVarsEmb
        body :=
          RQCProg.iteSkip intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
            (fun σ ↦ decide (σ .m < σ .n))
            (.seq
              (.call .rotate (fun i σ ↦ if i = 0 then σ .m else σ .n - 1))
              (compQif1 (fun σ ↦ σ .n) .skip
                (intGate1 (fun σ ↦ σ .m) (fun σ ↦ phaseR ((σ .n - σ .m).toNat + 1))))) }
  | .qftBody =>
      { params := qftVarsEmb
        body :=
          .seq (intGate1 (fun σ ↦ σ .m) (fun _ ↦ Gate.hadamard))
            (RQCProg.iteSkip intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
              (fun σ ↦ decide (σ .m < σ .n))
              (.seq
                (.call .rotate (fun i σ ↦ if i = 0 then σ .m else σ .n))
                (.call .qftBody (fun i σ ↦ if i = 0 then σ .m + 1 else σ .n)))) }
  | .reverse =>
      { params := qftVarsEmb
        body :=
          RQCProg.iteSkip intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
            (fun σ ↦ decide (σ .m < σ .n))
            (.seq
              (intGate2 (fun σ ↦ σ .m) (fun σ ↦ σ .n) (fun _ ↦ swapGate))
              (RQCProg.iteSkip intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
                (fun σ ↦ decide (σ .m + 2 ≤ σ .n))
                (.call .reverse (fun i σ ↦ if i = 0 then σ .m + 1 else σ .n - 1)))) }
  | .qft =>
      { params := qftVarsEmb
        body :=
          .seq (.call .qftBody (fun i σ ↦ if i = 0 then σ .m else σ .n))
            (.call .reverse (fun i σ ↦ if i = 0 then σ .m else σ .n)) }

private lemma liftUnitary_intReg1_congr_qft {X : Finset ℤ} {z₁ z₂ : ℤ} (hz : z₁ = z₂)
    (hs1 : regFinset (intReg1 z₁) ⊆ X) (hs2 : regFinset (intReg1 z₂) ⊆ X) (U : Gate 1) :
    liftUnitary intQubitTyOf qubitBasisFam X (intReg1 z₁) (fun _ ↦ rfl) hs1 U =
      liftUnitary intQubitTyOf qubitBasisFam X (intReg1 z₂) (fun _ ↦ rfl) hs2 U := by
  subst hz; rfl

/-- Big-step correctness of repaired `Rotate(m, n)` in `RQC⁺⁺`. -/
theorem example52_repaired_rotate_unitEval :
    ∀ (d : ℕ) (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n),
      (n - m).toNat = d →
      ∀ (hsub : Finset.Icc m n ⊆ X) (σ : Store QFTCVar ℤ)
        (args : Fin 2 → Store QFTCVar ℤ → ℤ),
        args 0 σ = m → args 1 σ = n →
        RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) .param qftRepairedEnv X
          (.call .rotate args) σ σ (rotateUnitary X m n hmn hsub)
  | 0, X, m, n, hmn, hd, hsub, σ, args, ha0, ha1 => by
      have heq : m = n := by omega
      let σ₁ := updateSimul σ qftVarsEmb (fun i ↦ args i σ)
      have hm1 : σ₁ .m = m := (updateSimul_qft_m σ _).trans ha0
      have hn1 : σ₁ .n = n := (updateSimul_qft_n σ _).trans ha1
      have hb : decide (σ₁ .m < σ₁ .n) = false := by simp [hm1, hn1, heq]
      have h1 : rotateUnitary X m n hmn hsub = 1 := by
        apply Subtype.ext; ext y x
        rw [rotateUnitary_apply, Submonoid.coe_one, Matrix.one_apply]
        by_cases hyx : y = x
        · rw [qftProg_ite_true_of hyx, qftProg_ite_true_of hyx]
          exact Finset.prod_eq_one fun k _ ↦ by
            have := Finset.mem_Ioc.mp k.2; omega
        · rw [qftProg_ite_false_of hyx, qftProg_ite_false_of hyx]
      rw [h1]
      exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
        (.iteSkip_false intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) hb)
  | d + 1, X, m, n, hmn, hd, hsub, σ, args, ha0, ha1 => by
      have hlt : m < n := by omega
      let σ₁ := updateSimul σ qftVarsEmb (fun i ↦ args i σ)
      have hm1 : σ₁ .m = m := (updateSimul_qft_m σ _).trans ha0
      have hn1 : σ₁ .n = n := (updateSimul_qft_n σ _).trans ha1
      have hb : decide (σ₁ .m < σ₁ .n) = true := by simp [hm1, hn1, hlt]
      have hsub_prev : Finset.Icc m (n - 1) ⊆ X :=
        Finset.Subset.trans (Finset.Icc_subset_Icc_right (by omega)) hsub
      have hrec := example52_repaired_rotate_unitEval d X m (n - 1) (by omega) (by omega)
        hsub_prev σ₁ (fun i s ↦ if i = 0 then s .m else s .n - 1)
        (by simp [hm1]) (by simp [hn1])
      have hn : n ∈ X := hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)
      have hn₁ : σ₁ .n ∈ X := by rwa [hn1]
      have hm' : m ∈ X \ regFinset (intReg1 n) := by
        rw [Finset.mem_sdiff, mem_regFinset_intReg1]
        exact ⟨hsub (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩), ne_of_lt hlt⟩
      have hm'₁ : σ₁ .m ∈ X \ regFinset (intReg1 (σ₁ .n)) := by simpa [hm1, hn1] using hm'
      have hgate := RQCUnitEval.intGate1 (mode := .param) (env := qftRepairedEnv)
        (fun s ↦ s .m) (fun s ↦ phaseR ((s .n - s .m).toNat + 1)) σ₁ hm'₁
      have hqif := RQCUnitEval.compQif1 (fun s : Store QFTCVar ℤ ↦ s .n) hn₁ (.skip σ₁) hgate
      have hUeq :
          rotateUnitary X m n hmn hsub =
            compMultiplexor1 X (σ₁ .n) hn₁ 1
              (liftUnitary intQubitTyOf qubitBasisFam (X \ regFinset (intReg1 (σ₁ .n)))
                (intReg1 (σ₁ .m)) (fun _ ↦ rfl) (regFinset_intReg1_subset hm'₁)
                (phaseR ((σ₁ .n - σ₁ .m).toNat + 1))) *
            rotateUnitary X m (n - 1) (by omega) hsub_prev := by
        rw [rotateUnitary_step X m n hlt hsub]
        congr 1
        apply Subtype.ext; ext y x
        rw [compMultiplexor1_apply, compMultiplexor1_apply]
        have hy_cast : y ⟨σ₁ .n, hn₁⟩ = y ⟨n, hn⟩ := congr_arg y (Subtype.ext hn1)
        have hx_cast : x ⟨σ₁ .n, hn₁⟩ = x ⟨n, hn⟩ := congr_arg x (Subtype.ext hn1)
        rw [hy_cast, hx_cast]
        by_cases hyn : y ⟨n, hn⟩ = x ⟨n, hn⟩
        · rw [qftProg_ite_true_of hyn, qftProg_ite_true_of hyn]
          cases hxn : x ⟨n, hn⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            change (1 : Matrix _ _ ℂ) _ _ = (1 : Matrix _ _ ℂ) _ _
            rw [Matrix.one_apply, Matrix.one_apply]
            have hiff :
                (fun q : ↑(X \ regFinset (intReg1 n)) ↦ y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) =
                  (fun q : ↑(X \ regFinset (intReg1 n)) ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) ↔
                (fun q : ↑(X \ regFinset (intReg1 (σ₁ .n))) ↦
                    y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) =
                  (fun q : ↑(X \ regFinset (intReg1 (σ₁ .n))) ↦
                    x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) := by
              constructor
              · intro h; funext ⟨q, hq⟩
                exact congr_fun h ⟨q, by rwa [hn1] at hq⟩
              · intro h; funext ⟨q, hq⟩
                exact congr_fun h ⟨q, by rwa [← hn1] at hq⟩
            by_cases heq :
                (fun q : ↑(X \ regFinset (intReg1 n)) ↦ y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) =
                  (fun q : ↑(X \ regFinset (intReg1 n)) ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)
            · rw [qftProg_ite_true_of heq, qftProg_ite_true_of (hiff.mp heq)]
            · rw [qftProg_ite_false_of heq, qftProg_ite_false_of (mt hiff.mpr heq)]
          · simp only [↓reduceIte]
            rw [liftUnitary_intReg1_apply, liftUnitary_intReg1_apply]
            have hrest_iff :
                (∀ q : ↑(X \ regFinset (intReg1 n)), q.1 ≠ m →
                    y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ = x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) ↔
                  ∀ q : ↑(X \ regFinset (intReg1 (σ₁ .n))), q.1 ≠ σ₁ .m →
                    y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ =
                      x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ := by
              constructor
              · intro h ⟨q, hq⟩ hqm
                exact h ⟨q, by rwa [hn1] at hq⟩ (by rwa [hm1] at hqm)
              · intro h ⟨q, hq⟩ hqm
                exact h ⟨q, by rwa [← hn1] at hq⟩ (by rwa [← hm1] at hqm)
            have hym_c : y ⟨(⟨σ₁ .m, hm'₁⟩ : ↑(X \ regFinset (intReg1 (σ₁ .n)))).1,
                (Finset.mem_sdiff.mp hm'₁).1⟩ =
                y ⟨(⟨m, hm'⟩ : ↑(X \ regFinset (intReg1 n))).1, (Finset.mem_sdiff.mp hm').1⟩ :=
              congr_arg y (Subtype.ext hm1)
            have hxm_c : x ⟨(⟨σ₁ .m, hm'₁⟩ : ↑(X \ regFinset (intReg1 (σ₁ .n)))).1,
                (Finset.mem_sdiff.mp hm'₁).1⟩ =
                x ⟨(⟨m, hm'⟩ : ↑(X \ regFinset (intReg1 n))).1, (Finset.mem_sdiff.mp hm').1⟩ :=
              congr_arg x (Subtype.ext hm1)
            by_cases hrest : ∀ q : ↑(X \ regFinset (intReg1 n)), q.1 ≠ m →
                y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ = x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩
            · rw [qftProg_ite_true_of hrest, qftProg_ite_true_of (hrest_iff.mp hrest)]
              dsimp only at hym_c hxm_c ⊢
              rw [hym_c, hxm_c, hm1, hn1]
            · rw [qftProg_ite_false_of hrest, qftProg_ite_false_of (mt hrest_iff.mpr hrest)]
        · rw [qftProg_ite_false_of hyn, qftProg_ite_false_of hyn]
      rw [hUeq]
      exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
        (.iteSkip_true intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) hb (.seq hrec hqif))

/-- Big-step correctness of `Reverse(m, n)` in `RQC⁺⁺`. -/
theorem example52_repaired_reverse_unitEval :
    ∀ (d : ℕ) (X : Finset ℤ) (m n : ℤ),
      (n - m).toNat ≤ d →
      ∀ (hsub : Finset.Icc m n ⊆ X) (σ : Store QFTCVar ℤ)
        (args : Fin 2 → Store QFTCVar ℤ → ℤ),
        args 0 σ = m → args 1 σ = n →
        RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) .param qftRepairedEnv X
          (.call .reverse args) σ σ (reverseUnitary X m n hsub)
  | 0, X, m, n, hd, hsub, σ, args, ha0, ha1 => by
      have hnm : n ≤ m := by omega
      let σ₁ := updateSimul σ qftVarsEmb (fun i ↦ args i σ)
      have hm1 : σ₁ .m = m := (updateSimul_qft_m σ _).trans ha0
      have hn1 : σ₁ .n = n := (updateSimul_qft_n σ _).trans ha1
      have hb : decide (σ₁ .m < σ₁ .n) = false := by
        simp only [hm1, hn1, decide_eq_false_iff_not]; omega
      rw [reverseUnitary_eq_one_of_le X m n hnm hsub]
      exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
        (.iteSkip_false intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) hb)
  | d + 1, X, m, n, hd, hsub, σ, args, ha0, ha1 => by
      let σ₁ := updateSimul σ qftVarsEmb (fun i ↦ args i σ)
      have hm1 : σ₁ .m = m := (updateSimul_qft_m σ _).trans ha0
      have hn1 : σ₁ .n = n := (updateSimul_qft_n σ _).trans ha1
      by_cases hlt : m < n
      · have hb : decide (σ₁ .m < σ₁ .n) = true := by simp [hm1, hn1, hlt]
        have hm : m ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hlt⟩)
        have hn : n ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_of_lt hlt, le_rfl⟩)
        have hne1 : σ₁ .m ≠ σ₁ .n := by rw [hm1, hn1]; exact ne_of_lt hlt
        have hswap :
            RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) .param qftRepairedEnv X
              (intGate2 (fun s ↦ s .m) (fun s ↦ s .n) (fun _ ↦ swapGate)) σ₁ σ₁
              (liftUnitary intQubitTyOf qubitBasisFam X (intReg2 (ne_of_lt hlt)) (fun _ ↦ rfl)
                (regFinset_intReg2_subset (ne_of_lt hlt) hm hn) swapGate) := by
          have hg := RQCUnitEval.intGate2 (mode := .param) (env := qftRepairedEnv)
            (fun s ↦ s .m) (fun s ↦ s .n) (fun _ ↦ swapGate) σ₁ hne1
            (by rwa [hm1]) (by rwa [hn1])
          have hUeq :
              liftUnitary intQubitTyOf qubitBasisFam X (intReg2 hne1) (fun _ ↦ rfl)
                  (regFinset_intReg2_subset hne1 (by rwa [hm1]) (by rwa [hn1])) swapGate =
                liftUnitary intQubitTyOf qubitBasisFam X (intReg2 (ne_of_lt hlt)) (fun _ ↦ rfl)
                  (regFinset_intReg2_subset (ne_of_lt hlt) hm hn) swapGate := by
            apply Subtype.ext; ext y x
            rw [liftUnitary_intReg2_apply, liftUnitary_intReg2_apply]
            have hrest_iff :
                (∀ q : X, q.1 ≠ σ₁ .m → q.1 ≠ σ₁ .n → y q = x q) ↔
                  ∀ q : X, q.1 ≠ m → q.1 ≠ n → y q = x q := by
              simp only [hm1, hn1]
            have hym : y ⟨σ₁ .m, by rwa [hm1]⟩ = y ⟨m, hm⟩ := congr_arg y (Subtype.ext hm1)
            have hyn : y ⟨σ₁ .n, by rwa [hn1]⟩ = y ⟨n, hn⟩ := congr_arg y (Subtype.ext hn1)
            have hxm : x ⟨σ₁ .m, by rwa [hm1]⟩ = x ⟨m, hm⟩ := congr_arg x (Subtype.ext hm1)
            have hxn : x ⟨σ₁ .n, by rwa [hn1]⟩ = x ⟨n, hn⟩ := congr_arg x (Subtype.ext hn1)
            by_cases hrest : ∀ q : X, q.1 ≠ m → q.1 ≠ n → y q = x q
            · rw [qftProg_ite_true_of (hrest_iff.mpr hrest), qftProg_ite_true_of hrest]
              have hyf :
                  (fun i : Fin 2 ↦ if i = 0 then y ⟨σ₁ .m, by rwa [hm1]⟩
                      else y ⟨σ₁ .n, by rwa [hn1]⟩) =
                    (fun i : Fin 2 ↦ if i = 0 then y ⟨m, hm⟩ else y ⟨n, hn⟩) := by
                funext i; fin_cases i <;> [exact hym; exact hyn]
              have hxf :
                  (fun i : Fin 2 ↦ if i = 0 then x ⟨σ₁ .m, by rwa [hm1]⟩
                      else x ⟨σ₁ .n, by rwa [hn1]⟩) =
                    (fun i : Fin 2 ↦ if i = 0 then x ⟨m, hm⟩ else x ⟨n, hn⟩) := by
                funext i; fin_cases i <;> [exact hxm; exact hxn]
              rw [hyf, hxf]
            · rw [qftProg_ite_false_of (mt hrest_iff.mp hrest), qftProg_ite_false_of hrest]
          rwa [hUeq] at hg
        have hsub_in : Finset.Icc (m + 1) (n - 1) ⊆ X :=
          Finset.Subset.trans (Finset.Icc_subset_Icc (by omega) (by omega)) hsub
        by_cases h2 : m + 2 ≤ n
        · have hb2 : decide (σ₁ .m + 2 ≤ σ₁ .n) = true := by simp [hm1, hn1, h2]
          have hrec := example52_repaired_reverse_unitEval d X (m + 1) (n - 1) (by omega)
            hsub_in σ₁ (fun i s ↦ if i = 0 then s .m + 1 else s .n - 1)
            (by simp [hm1]) (by simp [hn1])
          rw [reverseUnitary_step X m n hlt hsub]
          exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
            (.iteSkip_true intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) hb
              (.seq hswap
                (.iteSkip_true intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) hb2 hrec)))
        · have hb2 : decide (σ₁ .m + 2 ≤ σ₁ .n) = false := by
            simp only [hm1, hn1, decide_eq_false_iff_not]; omega
          rw [reverseUnitary_step X m n hlt hsub,
            reverseUnitary_eq_one_of_le X (m + 1) (n - 1) (by omega) hsub_in]
          exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
            (.iteSkip_true intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) hb
              (.seq hswap (.iteSkip_false intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) hb2)))
      · have hb : decide (σ₁ .m < σ₁ .n) = false := by
          simp only [hm1, hn1, decide_eq_false_iff_not]; omega
        rw [reverseUnitary_eq_one_of_le X m n (by omega) hsub]
        exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
          (.iteSkip_false intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) hb)

/-- Big-step correctness of repaired `QFTBody(m, n)` in `RQC⁺⁺`. -/
theorem example52_repaired_qftBody_unitEval :
    ∀ (d : ℕ) (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n),
      (n - m).toNat = d →
      ∀ (hsub : Finset.Icc m n ⊆ X) (σ : Store QFTCVar ℤ)
        (args : Fin 2 → Store QFTCVar ℤ → ℤ),
        args 0 σ = m → args 1 σ = n →
        RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) .param qftRepairedEnv X
          (.call .qftBody args) σ σ (qftBodyUnitary X m n hmn hsub)
  | 0, X, m, n, hmn, hd, hsub, σ, args, ha0, ha1 => by
      have heq : m = n := by omega
      let σ₁ := updateSimul σ qftVarsEmb (fun i ↦ args i σ)
      have hm1 : σ₁ .m = m := (updateSimul_qft_m σ _).trans ha0
      have hn1 : σ₁ .n = n := (updateSimul_qft_n σ _).trans ha1
      have hb : decide (σ₁ .m < σ₁ .n) = false := by simp [hm1, hn1, heq]
      have hm : m ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)
      have hmσ₁ : σ₁ .m ∈ X := by rwa [hm1]
      have hH := RQCUnitEval.intGate1 (mode := .param) (env := qftRepairedEnv)
        (fun s ↦ s .m) (fun _ ↦ Gate.hadamard) σ₁ hmσ₁
      have hUeq :
          qftBodyUnitary X m n hmn hsub =
            1 * liftUnitary intQubitTyOf qubitBasisFam X (intReg1 (σ₁ .m)) (fun _ ↦ rfl)
              (regFinset_intReg1_subset hmσ₁) Gate.hadamard := by
        subst heq
        rw [one_mul, qftBodyUnitary_base]
        exact liftUnitary_intReg1_congr_qft hm1.symm _ _ Gate.hadamard
      rw [hUeq]
      exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
        (.seq hH (.iteSkip_false intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) hb))
  | d + 1, X, m, n, hmn, hd, hsub, σ, args, ha0, ha1 => by
      have hlt : m < n := by omega
      let σ₁ := updateSimul σ qftVarsEmb (fun i ↦ args i σ)
      have hm1 : σ₁ .m = m := (updateSimul_qft_m σ _).trans ha0
      have hn1 : σ₁ .n = n := (updateSimul_qft_n σ _).trans ha1
      have hb : decide (σ₁ .m < σ₁ .n) = true := by simp [hm1, hn1, hlt]
      have hm : m ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)
      have hmσ₁ : σ₁ .m ∈ X := by rwa [hm1]
      have hH :
          RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) .param qftRepairedEnv X
            (intGate1 (fun s ↦ s .m) (fun _ ↦ Gate.hadamard)) σ₁ σ₁
            (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 m) (fun _ ↦ rfl)
              (regFinset_intReg1_subset hm) Gate.hadamard) := by
        have hg := RQCUnitEval.intGate1 (mode := .param) (env := qftRepairedEnv)
          (fun s ↦ s .m) (fun _ ↦ Gate.hadamard) σ₁ hmσ₁
        rw [liftUnitary_intReg1_congr_qft hm1 _ _ Gate.hadamard] at hg
        exact hg
      have hrot := example52_repaired_rotate_unitEval (d + 1) X m n hmn hd hsub σ₁
        (fun i s ↦ if i = 0 then s .m else s .n) (by simp [hm1]) (by simp [hn1])
      have hsub1 : Finset.Icc (m + 1) n ⊆ X :=
        Finset.Subset.trans (Finset.Icc_subset_Icc_left (by omega)) hsub
      have hrec := example52_repaired_qftBody_unitEval d X (m + 1) n (by omega) (by omega)
        hsub1 σ₁ (fun i s ↦ if i = 0 then s .m + 1 else s .n) (by simp [hm1]) (by simp [hn1])
      have hUeq :
          qftBodyUnitary X m n hmn hsub =
            (qftBodyUnitary X (m + 1) n (by omega) hsub1 * rotateUnitary X m n hmn hsub) *
              liftUnitary intQubitTyOf qubitBasisFam X (intReg1 m) (fun _ ↦ rfl)
                (regFinset_intReg1_subset hm) Gate.hadamard := by
        rw [qftBodyUnitary_step X m n hlt hsub, mul_assoc]
      rw [hUeq]
      exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
        (.seq hH (.iteSkip_true intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) hb
          (.seq hrot hrec)))

/-- Repaired Example 5.2: big-step unitary correctness of `QFT(m, n)` in `RQC⁺⁺`. -/
theorem example52_repaired_qft_unitEval (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (σ : Store QFTCVar ℤ) :
    RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) .param qftRepairedEnv X
      (.call .qft (fun i _ ↦ if i = 0 then m else n)) σ σ (qftSectionUnitary X m n hmn hsub) := by
  let σ₁ := updateSimul σ qftVarsEmb (fun i ↦ if i = 0 then m else n)
  have hm1 : σ₁ .m = m := updateSimul_qft_m σ _
  have hn1 : σ₁ .n = n := updateSimul_qft_n σ _
  have hbody := example52_repaired_qftBody_unitEval (n - m).toNat X m n hmn rfl hsub σ₁
    (fun i s ↦ if i = 0 then s .m else s .n) (by simp [hm1]) (by simp [hn1])
  have hrev := example52_repaired_reverse_unitEval (n - m).toNat X m n le_rfl hsub σ₁
    (fun i s ↦ if i = 0 then s .m else s .n) (by simp [hm1]) (by simp [hn1])
  rw [← reverseUnitary_mul_qftBodyUnitary X m n hmn hsub]
  exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) (.seq hbody hrev)

/-- Repaired Example 5.2: full small-step operational correctness of recursive `QFT(m, n)` in
`RQC⁺⁺` for all `m ≤ n` and all `|ψ⟩ ∈ ℋ_X`. -/
theorem example52_repaired_qft_multiStep (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (σ : Store QFTCVar ℤ)
    (ψ : QState intQubitTyOf qubitBasisFam X) :
    RQCMultiStep intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2) .param qftRepairedEnv X
      (some (.call .qft (fun i _ ↦ if i = 0 then m else n)), σ, ψ)
      (none, σ, unitaryEquiv (qftSectionUnitary X m n hmn hsub) ψ) :=
  rqcMultiStep_of_unitEval intQubitTyOf qubitBasisFam (fun _ : QFTProc ↦ 2)
    (example52_repaired_qft_unitEval X m n hmn hsub σ) ψ

end Papers.arxiv_2311_01725
