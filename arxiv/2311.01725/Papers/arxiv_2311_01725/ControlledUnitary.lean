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
public import Papers.arxiv_2311_01725.QC
public import Papers.arxiv_2311_01725.QCExamples
public import Papers.arxiv_2311_01725.RQC

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Recursive Controlled Unitary Transformations and Multi-Coin `qif` Reduction

This module formalizes Section 5.3.1 (Example 5.1), Section 6.3.1 (Example 6.1), and Remark 6.1
of Ying and Zhang, *Quantum Recursive Programming with Quantum Case Statements*
(`arXiv:2311.01725`):

* **Integer-indexed qubit-array helpers**: `intQubitTyOf`, `intReg1`, `intReg2`, `compQif1`,
  `liftUnitary_intReg1_apply`, `liftUnitary_intReg2_apply`, and
  `multiplexorUnitary_compBasis1_apply` (shared by `QFT`, `QSP`, and `QRAM`).
* **Multi-controlled unitary `C^{(n)}(U)`**: `multiCtrlUnitary` over an integer qubit section
  `q[m:n]` (`m ≤ n`), with exact basis-state action matching Section 5.3.1 (lines 292–294).
* **Example 5.1**: parameterless recursive program `C^{(*)}(U)` in
  `RQC⁺` using a local variable block `begin local first := first + 1; C^{(*)}(U) end` under
  copy rule `(CR)` (`example51_ctrlU_multiStep`).
* **Example 6.1**: parameterized recursive program `C^{(*)}(U)(m, n)` in `RQC⁺⁺` without explicit
  local-variable blocks under recursive call rule `(RC)` (`example61_paramCtrlU_multiStep`).
* **Remark 6.1**: recursive reduction of a
  `k`-coin quantum case statement `qif[q[1:k]] (□_{x ∈ {0,1}^k} |x⟩ → U_x[q[k+1]]) fiq` to
  single-coin `qif` statements in `RQC⁺⁺` (`remark61_multiCoin_multiStep`).

## Main definitions

* `Papers.arxiv_2311_01725.multiCtrlUnitary`: controlled-`U` gate on section `q[m:n]`.
* `Papers.arxiv_2311_01725.ctrlUEnv`: Example 5.1 parameterless `RQC⁺` declaration.
* `Papers.arxiv_2311_01725.paramCtrlUEnv`: Example 6.1 parameterized `RQC⁺⁺` declaration.
* `Papers.arxiv_2311_01725.kCoinMultiplexorUnitary`, `multiCoinEnv`: Remark 6.1 `k`-coin
  multiplexor and its single-coin recursive `RQC⁺⁺` implementation.

## Main results

* `Papers.arxiv_2311_01725.unitaryEquiv_multiCtrlUnitary_ket_all_true`,
  `unitaryEquiv_multiCtrlUnitary_ket_exists_false`: basis action of `C^{(n)}(U)`.
* `Papers.arxiv_2311_01725.example51_ctrlU_multiStep`: full operational correctness of
  Example 5.1 under `(CR)`.
* `Papers.arxiv_2311_01725.example61_paramCtrlU_multiStep`: full operational correctness of
  Example 6.1 under `(RC)`.
* `Papers.arxiv_2311_01725.remark61_multiCoin_multiStep`: full operational equivalence of the
  Remark 6.1 single-coin recursive program with the `k`-coin multiplexor.
-/

public section

namespace Papers.arxiv_2311_01725

open scoped BigOperators Matrix
open Cslib.Quantum

/-! ### Shared Integer-Indexed Qubit-Array Helpers -/

/-- Constant qubit-type assignment on an integer-indexed qubit array `q : ℤ → ℋ_2`. -/
public abbrev intQubitTyOf : ℤ → Unit := fun _ ↦ ()

/-- A typed qubit expression selecting `q[idx(σ)]` from the integer-indexed qubit array. -/
public abbrev intQubitExpr (CVar CVal : Type) (idx : Store CVar CVal → ℤ) :
    TypedQVarExpr CVar CVal intQubitTyOf () :=
  ⟨idx, fun _ ↦ rfl⟩

/-- Single-qubit register embedding selecting `q[z]` in the integer-indexed qubit array. -/
@[expose] public def intReg1 (z : ℤ) : Fin 1 ↪ ℤ :=
  ⟨fun _ ↦ z, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Applying `intReg1 z` returns `z`. -/
theorem intReg1_apply (z : ℤ) (i : Fin 1) : intReg1 z i = z := by rfl

/-- Membership in `regFinset (intReg1 z)` is equality with `z`. -/
theorem mem_regFinset_intReg1 (z w : ℤ) : w ∈ regFinset (intReg1 z) ↔ w = z := by
  rw [mem_regFinset]
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨0, rfl⟩

/-- Subset condition for `regFinset (intReg1 z) ⊆ X`. -/
theorem regFinset_intReg1_subset {X : Finset ℤ} {z : ℤ} (hz : z ∈ X) :
    regFinset (intReg1 z) ⊆ X := by
  intro w hw
  rw [mem_regFinset_intReg1] at hw
  exact hw ▸ hz

/-- Two-qubit register embedding selecting `(q[z₁], q[z₂])` for distinct `z₁ ≠ z₂`. -/
@[expose] public def intReg2 {z₁ z₂ : ℤ} (hne : z₁ ≠ z₂) : Fin 2 ↪ ℤ :=
  ⟨fun i ↦ if i = 0 then z₁ else z₂, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Applying `intReg2` at index `0` returns `z₁`. -/
theorem intReg2_apply_zero {z₁ z₂ : ℤ} (hne : z₁ ≠ z₂) : intReg2 hne 0 = z₁ := by rfl

/-- Applying `intReg2` at index `1` returns `z₂`. -/
theorem intReg2_apply_one {z₁ z₂ : ℤ} (hne : z₁ ≠ z₂) : intReg2 hne 1 = z₂ := by rfl

/-- Membership in `regFinset (intReg2 hne)` is `w = z₁ ∨ w = z₂`. -/
theorem mem_regFinset_intReg2 {z₁ z₂ : ℤ} (hne : z₁ ≠ z₂) (w : ℤ) :
    w ∈ regFinset (intReg2 hne) ↔ w = z₁ ∨ w = z₂ := by
  rw [mem_regFinset]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Subset condition for `regFinset (intReg2 hne) ⊆ X`. -/
theorem regFinset_intReg2_subset {X : Finset ℤ} {z₁ z₂ : ℤ} (hne : z₁ ≠ z₂)
    (h₁ : z₁ ∈ X) (h₂ : z₂ ∈ X) : regFinset (intReg2 hne) ⊆ X := by
  intro w hw
  rw [mem_regFinset_intReg2] at hw
  rcases hw with rfl | rfl <;> assumption

/-- Single-coin computational-basis `qif` on `q[idx(σ)]`:
`qif[q[idx]] (|0⟩ → C₀ □ |1⟩ → C₁) fiq`. -/
noncomputable def compQif1 {CVar CVal Proc : Type} {arity : Proc → ℕ}
    (idx : Store CVar CVal → ℤ)
    (C₀ C₁ : RQCProg (CVar := CVar) (CVal := CVal) intQubitTyOf qubitBasisFam arity) :
    RQCProg (CVar := CVar) (CVal := CVal) intQubitTyOf qubitBasisFam arity :=
  .qif (k := 1) (τs := fun _ ↦ ()) (fun _ ↦ intQubitExpr CVar CVal idx) compBasis1
    (fun i ↦ if i = 0 then C₀ else C₁)

/-- Single-qubit gate `U[q[idx]]` in `RQCProg`. -/
noncomputable def intGate1 {CVar CVal Proc : Type} {arity : Proc → ℕ}
    (idx : Store CVar CVal → ℤ) (U : Store CVar CVal → Gate 1) :
    RQCProg (CVar := CVar) (CVal := CVal) intQubitTyOf qubitBasisFam arity :=
  .gate (k := 1) (τs := fun _ ↦ ()) (fun _ ↦ intQubitExpr CVar CVal idx) U

/-- Two-qubit gate `U[q[idx₁], q[idx₂]]` in `RQCProg`. -/
noncomputable def intGate2 {CVar CVal Proc : Type} {arity : Proc → ℕ}
    (idx₁ idx₂ : Store CVar CVal → ℤ) (U : Store CVar CVal → Gate 2) :
    RQCProg (CVar := CVar) (CVal := CVal) intQubitTyOf qubitBasisFam arity :=
  .gate (k := 2) (τs := fun _ ↦ ())
    (fun i ↦ if i = 0 then intQubitExpr CVar CVal idx₁ else intQubitExpr CVar CVal idx₂) U

/-- Matrix entry formula for lifting a single-qubit gate `U` to `q[z]` inside `X`. -/
theorem liftUnitary_intReg1_apply (X : Finset ℤ) (z : ℤ)
    (hsub : regFinset (intReg1 z) ⊆ X) (U : Gate 1)
    (y x : QConfig intQubitTyOf qubitBasisFam X) :
    (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl) hsub U :
        Matrix _ _ ℂ) y x =
      if ∀ q : X, q.1 ≠ z → y q = x q then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ y ⟨z, hsub ((mem_regFinset_intReg1 z z).mpr rfl)⟩)
          (fun _ ↦ x ⟨z, hsub ((mem_regFinset_intReg1 z z).mpr rfl)⟩)
      else 0 := by
  have hz : z ∈ X := hsub ((mem_regFinset_intReg1 z z).mpr rfl)
  rw [liftUnitary_apply]
  have hiff :
      (splitConfig intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl) hsub y).2 =
        (splitConfig intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl) hsub x).2 ↔
      ∀ q : X, q.1 ≠ z → y q = x q := by
    constructor
    · intro h ⟨q, hq⟩ hqz
      have hmem : q ∈ X \ regFinset (intReg1 z) :=
        Finset.mem_sdiff.mpr ⟨hq, by rw [mem_regFinset_intReg1]; exact hqz⟩
      have := congr_fun h ⟨q, hmem⟩
      simpa only [splitConfig_apply_snd] using this
    · intro h
      funext ⟨q, hq⟩
      have hmem := Finset.mem_sdiff.mp hq
      have hqz : q ≠ z := by
        intro hc; exact hmem.2 ((mem_regFinset_intReg1 z q).mpr hc)
      simpa only [splitConfig_apply_snd] using h ⟨q, hmem.1⟩ hqz
  have hy1 : (splitConfig intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl) hsub y).1 =
      fun _ ↦ y ⟨z, hz⟩ := by
    funext i
    rw [splitConfig_apply_fst]
    rfl
  have hx1 : (splitConfig intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl) hsub x).1 =
      fun _ ↦ x ⟨z, hz⟩ := by
    funext i
    rw [splitConfig_apply_fst]
    rfl
  rw [hy1, hx1]
  by_cases h : ∀ q : X, q.1 ≠ z → y q = x q
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]

/-- Matrix entry formula for lifting a two-qubit gate `U` to `(q[z₁], q[z₂])` inside `X`. -/
theorem liftUnitary_intReg2_apply (X : Finset ℤ) {z₁ z₂ : ℤ} (hne : z₁ ≠ z₂)
    (hsub : regFinset (intReg2 hne) ⊆ X) (U : Gate 2)
    (y x : QConfig intQubitTyOf qubitBasisFam X) :
    (liftUnitary intQubitTyOf qubitBasisFam X (intReg2 hne) (fun _ ↦ rfl) hsub U :
        Matrix _ _ ℂ) y x =
      if ∀ q : X, q.1 ≠ z₁ → q.1 ≠ z₂ → y q = x q then
        (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (fun i ↦ if i = 0 then y ⟨z₁, hsub ((mem_regFinset_intReg2 hne z₁).mpr (Or.inl rfl))⟩
            else y ⟨z₂, hsub ((mem_regFinset_intReg2 hne z₂).mpr (Or.inr rfl))⟩)
          (fun i ↦ if i = 0 then x ⟨z₁, hsub ((mem_regFinset_intReg2 hne z₁).mpr (Or.inl rfl))⟩
            else x ⟨z₂, hsub ((mem_regFinset_intReg2 hne z₂).mpr (Or.inr rfl))⟩)
      else 0 := by
  have h₁ : z₁ ∈ X := hsub ((mem_regFinset_intReg2 hne z₁).mpr (Or.inl rfl))
  have h₂ : z₂ ∈ X := hsub ((mem_regFinset_intReg2 hne z₂).mpr (Or.inr rfl))
  rw [liftUnitary_apply]
  have hiff :
      (splitConfig intQubitTyOf qubitBasisFam X (intReg2 hne) (fun _ ↦ rfl) hsub y).2 =
        (splitConfig intQubitTyOf qubitBasisFam X (intReg2 hne) (fun _ ↦ rfl) hsub x).2 ↔
      ∀ q : X, q.1 ≠ z₁ → q.1 ≠ z₂ → y q = x q := by
    constructor
    · intro h ⟨q, hq⟩ hq1 hq2
      have hmem : q ∈ X \ regFinset (intReg2 hne) :=
        Finset.mem_sdiff.mpr ⟨hq, by rw [mem_regFinset_intReg2]; exact not_or.mpr ⟨hq1, hq2⟩⟩
      have := congr_fun h ⟨q, hmem⟩
      simpa only [splitConfig_apply_snd] using this
    · intro h
      funext ⟨q, hq⟩
      have hmem := Finset.mem_sdiff.mp hq
      have hnot : q ≠ z₁ ∧ q ≠ z₂ :=
        not_or.mp (by intro hc; exact hmem.2 ((mem_regFinset_intReg2 hne q).mpr hc))
      simpa only [splitConfig_apply_snd] using h ⟨q, hmem.1⟩ hnot.1 hnot.2
  have hy1 : (splitConfig intQubitTyOf qubitBasisFam X (intReg2 hne) (fun _ ↦ rfl) hsub y).1 =
      fun i ↦ if i = 0 then y ⟨z₁, h₁⟩ else y ⟨z₂, h₂⟩ := by
    funext i
    rw [splitConfig_apply_fst]
    fin_cases i <;> rfl
  have hx1 : (splitConfig intQubitTyOf qubitBasisFam X (intReg2 hne) (fun _ ↦ rfl) hsub x).1 =
      fun i ↦ if i = 0 then x ⟨z₁, h₁⟩ else x ⟨z₂, h₂⟩ := by
    funext i
    rw [splitConfig_apply_fst]
    fin_cases i <;> rfl
  rw [hy1, hx1]
  by_cases h : ∀ q : X, q.1 ≠ z₁ → q.1 ≠ z₂ → y q = x q
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]

/-- Matrix entry formula for a single-coin computational-basis `qif` multiplexor on `q[z]`. -/
theorem multiplexorUnitary_compBasis1_apply (X : Finset ℤ) (z : ℤ)
    (hsub : regFinset (intReg1 z) ⊆ X)
    (Us : Fin 2 → Matrix.unitaryGroup
      (QConfig intQubitTyOf qubitBasisFam (X \ regFinset (intReg1 z))) ℂ)
    (y x : QConfig intQubitTyOf qubitBasisFam X) :
    (multiplexorUnitary intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl)
        hsub compBasis1 Us : Matrix _ _ ℂ) y x =
      if y ⟨z, hsub ((mem_regFinset_intReg1 z z).mpr rfl)⟩ =
          x ⟨z, hsub ((mem_regFinset_intReg1 z z).mpr rfl)⟩ then
        (Us (if x ⟨z, hsub ((mem_regFinset_intReg1 z z).mpr rfl)⟩ then 1 else 0) :
            Matrix _ _ ℂ)
          (fun q : ↑(X \ regFinset (intReg1 z)) ↦ y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)
          (fun q : ↑(X \ regFinset (intReg1 z)) ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)
      else 0 := by
  have hz : z ∈ X := hsub ((mem_regFinset_intReg1 z z).mpr rfl)
  rw [multiplexorUnitary_apply, multiplexorRawMatrix_apply, Fin.sum_univ_two]
  have hy1 : (splitConfig intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl) hsub y).1 =
      fun _ ↦ y ⟨z, hz⟩ := by
    funext i; rw [splitConfig_apply_fst]; rfl
  have hx1 : (splitConfig intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl) hsub x).1 =
      fun _ ↦ x ⟨z, hz⟩ := by
    funext i; rw [splitConfig_apply_fst]; rfl
  have hy2 : (splitConfig intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl) hsub y).2 =
      fun q : ↑(X \ regFinset (intReg1 z)) ↦ y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ := by
    funext q; simp [splitConfig_apply_snd]
  have hx2 : (splitConfig intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl) hsub x).2 =
      fun q : ↑(X \ regFinset (intReg1 z)) ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ := by
    funext q; simp [splitConfig_apply_snd]
  rw [hy1, hx1, hy2, hx2]
  simp only [compBasis1_apply]
  cases hyz : y ⟨z, hz⟩ <;> cases hxz : x ⟨z, hz⟩ <;> simp

private lemma ite_true_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)

private lemma ite_false_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)

/-- Single-coin computational-basis multiplexor `|0⟩⟨0| ⊗ U₀ + |1⟩⟨1| ⊗ U₁` on `q[z]`. -/
noncomputable def compMultiplexor1 (X : Finset ℤ) (z : ℤ) (hz : z ∈ X)
    (U₀ U₁ : Matrix.unitaryGroup
      (QConfig intQubitTyOf qubitBasisFam (X \ regFinset (intReg1 z))) ℂ) :
    Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
  multiplexorUnitary intQubitTyOf qubitBasisFam X (intReg1 z) (fun _ ↦ rfl)
    (regFinset_intReg1_subset hz) compBasis1 (fun i ↦ if i = 0 then U₀ else U₁)

/-- Matrix entry evaluation of `compMultiplexor1`. -/
theorem compMultiplexor1_apply (X : Finset ℤ) (z : ℤ) (hz : z ∈ X)
    (U₀ U₁ : Matrix.unitaryGroup
      (QConfig intQubitTyOf qubitBasisFam (X \ regFinset (intReg1 z))) ℂ)
    (y x : QConfig intQubitTyOf qubitBasisFam X) :
    (compMultiplexor1 X z hz U₀ U₁ : Matrix _ _ ℂ) y x =
      if y ⟨z, hz⟩ = x ⟨z, hz⟩ then
        ((if x ⟨z, hz⟩ then U₁ else U₀) : Matrix _ _ ℂ)
          (fun q : ↑(X \ regFinset (intReg1 z)) ↦ y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)
          (fun q : ↑(X \ regFinset (intReg1 z)) ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)
      else 0 := by
  unfold compMultiplexor1
  rw [multiplexorUnitary_compBasis1_apply]
  by_cases h : y ⟨z, hz⟩ = x ⟨z, hz⟩
  · rw [ite_true_of h, ite_true_of h]
    cases x ⟨z, hz⟩ <;> simp
  · rw [ite_false_of h, ite_false_of h]

/-- Restricting `RQCUnitEval.gate` to single-qubit `intGate1` on `q[idx(σ)]`. -/
theorem RQCUnitEval.intGate1 {CVar CVal Proc : Type} {arity : Proc → ℕ} {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) intQubitTyOf qubitBasisFam arity}
    {X : Finset ℤ} (idx : Store CVar CVal → ℤ) (U : Store CVar CVal → Gate 1)
    (σ : Store CVar CVal) (hz : idx σ ∈ X) :
    RQCUnitEval intQubitTyOf qubitBasisFam arity mode env X
      (Papers.arxiv_2311_01725.intGate1 idx U) σ σ
      (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 (idx σ)) (fun _ ↦ rfl)
        (regFinset_intReg1_subset hz) (U σ)) := by
  unfold Papers.arxiv_2311_01725.intGate1
  exact RQCUnitEval.gate (B := qubitBasisFam) (fun _ ↦ intQubitExpr CVar CVal idx) U σ
    (fun i j _ ↦ Subsingleton.elim i j) (regFinset_intReg1_subset hz)

/-- Restricting `RQCUnitEval.gate` to two-qubit `intGate2` on `(q[idx₁(σ)], q[idx₂(σ)])`. -/
theorem RQCUnitEval.intGate2 {CVar CVal Proc : Type} {arity : Proc → ℕ} {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) intQubitTyOf qubitBasisFam arity}
    {X : Finset ℤ} (idx₁ idx₂ : Store CVar CVal → ℤ) (U : Store CVar CVal → Gate 2)
    (σ : Store CVar CVal) (hne : idx₁ σ ≠ idx₂ σ) (h₁ : idx₁ σ ∈ X) (h₂ : idx₂ σ ∈ X) :
    RQCUnitEval intQubitTyOf qubitBasisFam arity mode env X
      (Papers.arxiv_2311_01725.intGate2 idx₁ idx₂ U) σ σ
      (liftUnitary intQubitTyOf qubitBasisFam X (intReg2 hne) (fun _ ↦ rfl)
        (regFinset_intReg2_subset hne h₁ h₂) (U σ)) := by
  have hinj : Function.Injective (fun i : Fin 2 ↦
      (if i = 0 then intQubitExpr CVar CVal idx₁ else intQubitExpr CVar CVal idx₂).eval σ) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl
  have hreg : (⟨fun i : Fin 2 ↦
      (if i = 0 then intQubitExpr CVar CVal idx₁ else intQubitExpr CVar CVal idx₂).eval σ,
      hinj⟩ : Fin 2 ↪ ℤ) = intReg2 hne := by
    ext i; fin_cases i <;> rfl
  have hsub : regFinset ⟨fun i : Fin 2 ↦
      (if i = 0 then intQubitExpr CVar CVal idx₁ else intQubitExpr CVar CVal idx₂).eval σ,
      hinj⟩ ⊆ X := by
    rw [hreg]; exact regFinset_intReg2_subset hne h₁ h₂
  have hg := RQCUnitEval.gate (mode := mode) (env := env)
    (fun i : Fin 2 ↦ if i = 0 then intQubitExpr CVar CVal idx₁ else intQubitExpr CVar CVal idx₂)
    U σ hinj hsub
  have hEq :
      liftUnitary intQubitTyOf qubitBasisFam X ⟨_, hinj⟩ (fun _ ↦ rfl) hsub (U σ) =
        liftUnitary intQubitTyOf qubitBasisFam X (intReg2 hne) (fun _ ↦ rfl)
          (regFinset_intReg2_subset hne h₁ h₂) (U σ) := by
    congr 1
  rwa [hEq] at hg

/-- Restricting `RQCUnitEval.qif` to single-coin computational-basis `compQif1` on `q[idx(σ)]`. -/
theorem RQCUnitEval.compQif1 {CVar CVal Proc : Type} {arity : Proc → ℕ}
    {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) intQubitTyOf qubitBasisFam arity}
    {X : Finset ℤ} (idx : Store CVar CVal → ℤ)
    {C₀ C₁ : RQCProg (CVar := CVar) (CVal := CVal) intQubitTyOf qubitBasisFam arity}
    {σ σ' : Store CVar CVal} (hz : idx σ ∈ X)
    {U₀ U₁ : Matrix.unitaryGroup
      (QConfig intQubitTyOf qubitBasisFam (X \ regFinset (intReg1 (idx σ)))) ℂ}
    (h₀ : RQCUnitEval intQubitTyOf qubitBasisFam arity mode env
      (X \ regFinset (intReg1 (idx σ))) C₀ σ σ' U₀)
    (h₁ : RQCUnitEval intQubitTyOf qubitBasisFam arity mode env
      (X \ regFinset (intReg1 (idx σ))) C₁ σ σ' U₁) :
    RQCUnitEval intQubitTyOf qubitBasisFam arity mode env X
      (Papers.arxiv_2311_01725.compQif1 idx C₀ C₁) σ σ'
      (compMultiplexor1 X (idx σ) hz U₀ U₁) := by
  refine RQCUnitEval.qif (fun _ ↦ intQubitExpr CVar CVal idx) compBasis1
    (fun i ↦ if i = 0 then C₀ else C₁)
    (fun i j _ ↦ Subsingleton.elim i j) (regFinset_intReg1_subset hz)
    (fun i ↦ if i = 0 then U₀ else U₁) ?_
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

/-! ### Shared Unitarity Lemma for Controlled Single-Qubit Target Gates -/

private lemma targetGateMatrix_mem_unitaryGroup (X : Finset ℤ) (t : ℤ) (ht : t ∈ X)
    (G : QConfig intQubitTyOf qubitBasisFam X → Gate 1)
    (hG : ∀ y x, (∀ q : X, q.1 ≠ t → y q = x q) → G y = G x) :
    (fun y x : QConfig intQubitTyOf qubitBasisFam X ↦
        if ∀ q : X, q.1 ≠ t → y q = x q then
          (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y ⟨t, ht⟩) (fun _ ↦ x ⟨t, ht⟩)
        else 0) ∈ Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ := by
  let M : Matrix (QConfig intQubitTyOf qubitBasisFam X)
      (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
    fun y x ↦ if ∀ q : X, q.1 ≠ t → y q = x q then
      (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y ⟨t, ht⟩) (fun _ ↦ x ⟨t, ht⟩)
    else 0
  change M ∈ Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ z, M y z * star (M x z)) = if y = x then 1 else 0
  by_cases hrest : ∀ q : X, q.1 ≠ t → y q = x q
  · let zf : QConfig intQubitTyOf qubitBasisFam X := Function.update x ⟨t, ht⟩ false
    let zt : QConfig intQubitTyOf qubitBasisFam X := Function.update x ⟨t, ht⟩ true
    have hne_ft : zf ≠ zt := by
      intro hc
      have := congr_fun hc ⟨t, ht⟩
      simp [zf, zt] at this
    have hsum :
        (∑ z, M y z * star (M x z)) = ∑ z ∈ ({zf, zt} : Finset _), M y z * star (M x z) := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro z _ hz
      have hnot : ¬ ∀ q : X, q.1 ≠ t → x q = z q := by
        intro hall
        apply hz
        cases hzt : z ⟨t, ht⟩
        · refine Finset.mem_insert.mpr (Or.inl ?_)
          funext q
          by_cases hqt : q = ⟨t, ht⟩
          · subst hqt; simp [zf, hzt]
          · simpa [zf, hqt] using (hall q (fun h ↦ hqt (Subtype.ext h))).symm
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
          funext q
          by_cases hqt : q = ⟨t, ht⟩
          · subst hqt; simp [zt, hzt]
          · simpa [zt, hqt] using (hall q (fun h ↦ hqt (Subtype.ext h))).symm
      have hMx : M x z = 0 := by
        dsimp only [M]
        exact ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)
      rw [hMx, star_zero, mul_zero]
    rw [hsum, Finset.sum_pair hne_ft]
    have hxzf : ∀ q : X, q.1 ≠ t → x q = zf q := by
      intro q hqt
      have hne : q ≠ ⟨t, ht⟩ := fun h ↦ hqt (congr_arg Subtype.val h)
      simp [zf, hne]
    have hxzt : ∀ q : X, q.1 ≠ t → x q = zt q := by
      intro q hqt
      have hne : q ≠ ⟨t, ht⟩ := fun h ↦ hqt (congr_arg Subtype.val h)
      simp [zt, hne]
    have hyzf : ∀ q : X, q.1 ≠ t → y q = zf q := fun q hq ↦ (hrest q hq).trans (hxzf q hq)
    have hyzt : ∀ q : X, q.1 ≠ t → y q = zt q := fun q hq ↦ (hrest q hq).trans (hxzt q hq)
    have hGzf : G zf = G x := (hG x zf hxzf).symm
    have hGzt : G zt = G x := (hG x zt hxzt).symm
    have hMzf_y : M y zf =
        (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y ⟨t, ht⟩) (fun _ ↦ false) := by
      dsimp only [M]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hyzf).elim), hGzf]
      simp [zf]
    have hMzf_x : M x zf =
        (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x ⟨t, ht⟩) (fun _ ↦ false) := by
      dsimp only [M]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hxzf).elim), hGzf]
      simp [zf]
    have hMzt_y : M y zt =
        (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y ⟨t, ht⟩) (fun _ ↦ true) := by
      dsimp only [M]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hyzt).elim), hGzt]
      simp [zt]
    have hMzt_x : M x zt =
        (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x ⟨t, ht⟩) (fun _ ↦ true) := by
      dsimp only [M]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hxzt).elim), hGzt]
      simp [zt]
    rw [hMzf_y, hMzf_x, hMzt_y, hMzt_x]
    have hUU : (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (G x).2
    have hentry := congr_fun (congr_fun hUU (fun _ ↦ y ⟨t, ht⟩)) (fun _ ↦ x ⟨t, ht⟩)
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    simp_rw [Matrix.conjTranspose_apply] at hentry
    have hsum1 :
        (∑ b : Fin 1 → Bool,
          (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y ⟨t, ht⟩) b *
            star ((G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x ⟨t, ht⟩) b)) =
        (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y ⟨t, ht⟩) (fun _ ↦ false) *
          star ((G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x ⟨t, ht⟩)
            (fun _ ↦ false)) +
        (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y ⟨t, ht⟩) (fun _ ↦ true) *
          star ((G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x ⟨t, ht⟩)
            (fun _ ↦ true)) := by
      let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      rw [← e.sum_comp, Fintype.sum_bool, add_comm]
      rfl
    rw [← hsum1, hentry]
    have hiff : ((fun _ : Fin 1 ↦ y ⟨t, ht⟩) = (fun _ ↦ x ⟨t, ht⟩)) ↔ y = x := by
      constructor
      · intro h
        funext q
        by_cases hqt : q = ⟨t, ht⟩
        · subst hqt; exact congr_fun h 0
        · exact hrest q (fun hc ↦ hqt (Subtype.ext hc))
      · intro h; rw [h]
    by_cases hyx : y = x
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hiff.mpr hyx)).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hyx).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hyx (hiff.mp h)).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim)]
  · have hne : y ≠ x := fun h ↦ hrest (fun q _ ↦ by rw [h])
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hyz : ∀ q : X, q.1 ≠ t → y q = z q
    · have hxz : ¬ ∀ q : X, q.1 ≠ t → x q = z q :=
        fun h ↦ hrest (fun q hq ↦ (hyz q hq).trans (h q hq).symm)
      have hMx : M x z = 0 := by
        dsimp only [M]; exact ite_eq_right_iff.mpr (fun h ↦ (hxz h).elim)
      rw [hMx, star_zero, mul_zero]
    · have hMy : M y z = 0 := by
        dsimp only [M]; exact ite_eq_right_iff.mpr (fun h ↦ (hyz h).elim)
      rw [hMy, zero_mul]

/-! ### Mathematical Definition of Multi-Controlled Unitary `C^{(n)}(U)` (Section 5.3.1) -/

/-- Matrix of the multi-controlled single-qubit unitary `C^{(n-m)}(U)` acting on integer section
`q[m:n] ⊆ X`, with controls `q[m], …, q[n-1]` and target `q[n]` (Section 5.3.1, lines 292–294). -/
noncomputable def multiCtrlMatrix (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (U : Gate 1) :
    Matrix (QConfig intQubitTyOf qubitBasisFam X)
      (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
  have hn : n ∈ X := hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)
  fun y x ↦
    if ∀ q : X, q.1 ≠ n → y q = x q then
      if ∀ k (hk : k ∈ Finset.Ico m n),
          x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y ⟨n, hn⟩) (fun _ ↦ x ⟨n, hn⟩)
      else if y ⟨n, hn⟩ = x ⟨n, hn⟩ then 1 else 0
    else 0

private lemma multiCtrlMatrix_mem_unitaryGroup (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (U : Gate 1) :
    multiCtrlMatrix X m n hmn hsub U ∈
      Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ := by
  have hn : n ∈ X := hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)
  let G : QConfig intQubitTyOf qubitBasisFam X → Gate 1 := fun x ↦
    if ∀ k (hk : k ∈ Finset.Ico m n),
        x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true then U else 1
  have hG : ∀ y x, (∀ q : X, q.1 ≠ n → y q = x q) → G y = G x := by
    intro y x hrest
    dsimp only [G]
    have hiff :
        (∀ k (hk : k ∈ Finset.Ico m n), y ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true) ↔
          (∀ k (hk : k ∈ Finset.Ico m n), x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true) := by
      refine forall₂_congr fun k hk ↦ ?_
      rw [hrest ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ (ne_of_lt (Finset.mem_Ico.mp hk).2)]
    by_cases h : ∀ k (hk : k ∈ Finset.Ico m n),
        x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true
    · rw [ite_eq_left_iff.mpr (fun hn' ↦ (hn' (hiff.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hn' ↦ (hn' h).elim)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
  have hEq : multiCtrlMatrix X m n hmn hsub U =
      fun y x ↦ if ∀ q : X, q.1 ≠ n → y q = x q then
        (G x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y ⟨n, hn⟩) (fun _ ↦ x ⟨n, hn⟩)
      else 0 := by
    ext y x
    dsimp only [multiCtrlMatrix, G]
    by_cases hrest : ∀ q : X, q.1 ≠ n → y q = x q
    · rw [ite_true_of hrest, ite_true_of hrest]
      by_cases hctrl : ∀ k (hk : k ∈ Finset.Ico m n),
          x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true
      · rw [ite_true_of hctrl, ite_true_of hctrl]
      · rw [ite_false_of hctrl, ite_false_of hctrl]
        simp only [Submonoid.coe_one, Matrix.one_apply]
        have hfun : ((fun _ : Fin 1 ↦ y ⟨n, hn⟩) = (fun _ ↦ x ⟨n, hn⟩)) ↔
            y ⟨n, hn⟩ = x ⟨n, hn⟩ := ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun _ ↦ h⟩
        by_cases hyn : y ⟨n, hn⟩ = x ⟨n, hn⟩
        · rw [ite_true_of hyn, ite_true_of (hfun.mpr hyn)]
        · rw [ite_false_of hyn, ite_false_of (mt hfun.mp hyn)]
    · rw [ite_false_of hrest, ite_false_of hrest]
  rw [hEq]
  exact targetGateMatrix_mem_unitaryGroup X n hn G hG

/-- Unitary operator `C^{(n-m)}(U)` on `ℋ_X` (`q[m:n] ⊆ X`, `m ≤ n`). -/
noncomputable def multiCtrlUnitary (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (U : Gate 1) :
    Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
  ⟨multiCtrlMatrix X m n hmn hsub U, multiCtrlMatrix_mem_unitaryGroup X m n hmn hsub U⟩

/-- Matrix entry evaluation of `multiCtrlUnitary`. -/
theorem multiCtrlUnitary_apply (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (U : Gate 1)
    (y x : QConfig intQubitTyOf qubitBasisFam X) :
    (multiCtrlUnitary X m n hmn hsub U : Matrix _ _ ℂ) y x =
      if ∀ q : X, q.1 ≠ n → y q = x q then
        if ∀ k (hk : k ∈ Finset.Ico m n),
            x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true then
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ y ⟨n, hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)⟩)
            (fun _ ↦ x ⟨n, hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)⟩)
        else if y ⟨n, hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)⟩ =
            x ⟨n, hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)⟩ then 1 else 0
      else 0 := by
  rfl

/-- Section 5.3.1 (lines 292–294): when all control qubits `q[m], …, q[n-1]` are in state `|1⟩`,
`C^{(n-m)}(U)` applies `U` to target qubit `q[n]` and leaves all other qubits unchanged. -/
theorem unitaryEquiv_multiCtrlUnitary_ket_all_true (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (U : Gate 1)
    (x : QConfig intQubitTyOf qubitBasisFam X)
    (hctrl : ∀ k (hk : k ∈ Finset.Ico m n),
      x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true) :
    unitaryEquiv (multiCtrlUnitary X m n hmn hsub U) (ket x) =
      unitaryEquiv (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 n) (fun _ ↦ rfl)
        (regFinset_intReg1_subset (hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩))) U) (ket x) := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [multiCtrlUnitary_apply, liftUnitary_intReg1_apply]
  by_cases hrest : ∀ q : X, q.1 ≠ n → y q = x q
  · rw [ite_true_of hrest, ite_true_of hrest, ite_true_of hctrl]
  · rw [ite_false_of hrest, ite_false_of hrest]

/-- Section 5.3.1 (lines 292–294): when at least one control qubit `q[k]` (`m ≤ k < n`) is in
state `|0⟩`, `C^{(n-m)}(U)` acts as the identity on `|x⟩`. -/
theorem unitaryEquiv_multiCtrlUnitary_ket_exists_false (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (U : Gate 1)
    (x : QConfig intQubitTyOf qubitBasisFam X)
    (k : ℤ) (hk : k ∈ Finset.Ico m n)
    (hzero : x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = false) :
    unitaryEquiv (multiCtrlUnitary X m n hmn hsub U) (ket x) = ket x := by
  have hn : n ∈ X := hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [multiCtrlUnitary_apply]
  have hnot : ¬ ∀ j (hj : j ∈ Finset.Ico m n),
      x ⟨j, hsub (Finset.Ico_subset_Icc_self hj)⟩ = true := by
    intro h
    have := h k hk
    rw [hzero] at this
    cases this
  by_cases hyx : y = x
  · subst hyx
    rw [ite_true_of (fun _ _ ↦ rfl), ite_false_of hnot, ite_true_of rfl, ite_true_of rfl]
  · rw [ite_false_of hyx]
    by_cases hrest : ∀ q : X, q.1 ≠ n → y q = x q
    · have hne_n : y ⟨n, hn⟩ ≠ x ⟨n, hn⟩ := by
        intro heq
        apply hyx
        funext q
        by_cases hqn : q = ⟨n, hn⟩
        · subst hqn; exact heq
        · exact hrest q (fun hc ↦ hqn (Subtype.ext hc))
      rw [ite_true_of hrest, ite_false_of hnot, ite_false_of hne_n]
    · rw [ite_false_of hrest]

/-- Base case (`m = n`): `multiCtrlUnitary X n n` is `U[q[n]]`. -/
theorem multiCtrlUnitary_eq_liftUnitary (X : Finset ℤ) (n : ℤ)
    (hsub : Finset.Icc n n ⊆ X) (U : Gate 1) :
    multiCtrlUnitary X n n le_rfl hsub U =
      liftUnitary intQubitTyOf qubitBasisFam X (intReg1 n) (fun _ ↦ rfl)
        (regFinset_intReg1_subset (hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))) U := by
  apply Subtype.ext
  ext y x
  rw [multiCtrlUnitary_apply, liftUnitary_intReg1_apply]
  have hvac : ∀ k (hk : k ∈ Finset.Ico n n),
      x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true := by
    intro k hk; simp at hk
  by_cases hrest : ∀ q : X, q.1 ≠ n → y q = x q
  · rw [ite_true_of hrest, ite_true_of hrest, ite_true_of hvac]
  · rw [ite_false_of hrest, ite_false_of hrest]

/-- Recursive step (`m < n`): `multiCtrlUnitary X m n` decomposes as a single-coin `qif` on
`q[m]` with `|0⟩ → I` and `|1⟩ → multiCtrlUnitary (X \ {m}) (m+1) n`. -/
theorem multiCtrlUnitary_step (X : Finset ℤ) (m n : ℤ) (hmn : m < n)
    (hsub : Finset.Icc m n ⊆ X) (U : Gate 1)
    (hsub' : Finset.Icc (m + 1) n ⊆ X \ regFinset (intReg1 m)) :
    multiCtrlUnitary X m n (le_of_lt hmn) hsub U =
      compMultiplexor1 X m (hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hmn⟩)) 1
        (multiCtrlUnitary (X \ regFinset (intReg1 m)) (m + 1) n (by omega) hsub' U) := by
  have hm : m ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hmn⟩)
  have hn : n ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_of_lt hmn, le_rfl⟩)
  have hn' : n ∈ X \ regFinset (intReg1 m) := hsub' (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  apply Subtype.ext
  ext y x
  rw [multiCtrlUnitary_apply, compMultiplexor1_apply]
  by_cases hmy : y ⟨m, hm⟩ = x ⟨m, hm⟩
  · rw [ite_true_of hmy]
    cases hxm : x ⟨m, hm⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ ∀ k (hk : k ∈ Finset.Ico m n),
          x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true := by
        intro h
        have hm_ico : m ∈ Finset.Ico m n := Finset.mem_Ico.mpr ⟨le_rfl, hmn⟩
        have := h m hm_ico
        rw [hxm] at this
        cases this
      change _ = (1 : Matrix _ _ ℂ) _ _
      rw [Matrix.one_apply]
      have hiff :
          (fun q : ↑(X \ regFinset (intReg1 m)) ↦ y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) =
            (fun q : ↑(X \ regFinset (intReg1 m)) ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) ↔
          (∀ q : X, q.1 ≠ n → y q = x q) ∧ y ⟨n, hn⟩ = x ⟨n, hn⟩ := by
        constructor
        · intro heq
          refine ⟨fun ⟨q, hq⟩ _ ↦ ?_, ?_⟩
          · by_cases hqm : q = m
            · subst hqm; exact hmy
            · have hmem : q ∈ X \ regFinset (intReg1 m) :=
                Finset.mem_sdiff.mpr ⟨hq, by rw [mem_regFinset_intReg1]; exact hqm⟩
              exact congr_fun heq ⟨q, hmem⟩
          · exact congr_fun heq ⟨n, hn'⟩
        · rintro ⟨hrest, hne⟩
          funext ⟨q, hq⟩
          by_cases hqn : q = n
          · subst hqn; exact hne
          · exact hrest ⟨q, (Finset.mem_sdiff.mp hq).1⟩ hqn
      by_cases hrest : ∀ q : X, q.1 ≠ n → y q = x q
      · rw [ite_true_of hrest, ite_false_of hnot]
        by_cases hyn : y ⟨n, hn⟩ = x ⟨n, hn⟩
        · rw [ite_true_of hyn, ite_true_of (hiff.mpr ⟨hrest, hyn⟩)]
        · rw [ite_false_of hyn, ite_false_of (fun hp ↦ hyn (hiff.mp hp).2)]
      · rw [ite_false_of hrest, ite_false_of (fun hp ↦ hrest (hiff.mp hp).1)]
    · simp only [↓reduceIte]
      rw [multiCtrlUnitary_apply]
      have hrest_iff :
          (∀ q : ↑(X \ regFinset (intReg1 m)), q.1 ≠ n →
              y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ = x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) ↔
            ∀ q : X, q.1 ≠ n → y q = x q := by
        constructor
        · intro h ⟨q, hq⟩ hqn
          by_cases hqm : q = m
          · subst hqm; exact hmy
          · have hmem : q ∈ X \ regFinset (intReg1 m) :=
              Finset.mem_sdiff.mpr ⟨hq, by rw [mem_regFinset_intReg1]; exact hqm⟩
            exact h ⟨q, hmem⟩ hqn
        · intro h ⟨q, hq⟩ hqn
          exact h ⟨q, (Finset.mem_sdiff.mp hq).1⟩ hqn
      have hctrl_iff :
          (∀ k (hk : k ∈ Finset.Ico (m + 1) n),
              x ⟨k, (Finset.mem_sdiff.mp (hsub' (Finset.Ico_subset_Icc_self hk))).1⟩ = true) ↔
            (∀ k (hk : k ∈ Finset.Ico m n),
              x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true) := by
        constructor
        · intro h k hk
          rcases Finset.mem_Ico.mp hk with ⟨hmk, hkn⟩
          by_cases hkm : k = m
          · subst hkm; exact hxm
          · exact h k (Finset.mem_Ico.mpr ⟨by omega, hkn⟩)
        · intro h k hk
          rcases Finset.mem_Ico.mp hk with ⟨hmk, hkn⟩
          exact h k (Finset.mem_Ico.mpr ⟨by omega, hkn⟩)
      by_cases hrest : ∀ q : X, q.1 ≠ n → y q = x q
      · rw [ite_true_of hrest, ite_true_of (hrest_iff.mpr hrest)]
        by_cases hctrl : ∀ k (hk : k ∈ Finset.Ico m n),
            x ⟨k, hsub (Finset.Ico_subset_Icc_self hk)⟩ = true
        · rw [ite_true_of hctrl, ite_true_of (hctrl_iff.mpr hctrl)]
        · rw [ite_false_of hctrl, ite_false_of (mt hctrl_iff.mp hctrl)]
      · rw [ite_false_of hrest, ite_false_of (mt hrest_iff.mp hrest)]
  · rw [ite_false_of hmy]
    have hnot : ¬ ∀ q : X, q.1 ≠ n → y q = x q :=
      fun h ↦ hmy (h ⟨m, hm⟩ (ne_of_lt hmn))
    rw [ite_false_of hnot]

private lemma multiCtrlUnitary_congr {X : Finset ℤ} {a b c d : ℤ}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : a = c) (hb : b = d)
    (hs1 : Finset.Icc a b ⊆ X) (hs2 : Finset.Icc c d ⊆ X) (U : Gate 1) :
    multiCtrlUnitary X a b hab hs1 U = multiCtrlUnitary X c d hcd hs2 U := by
  subst ha; subst hb; rfl

private lemma liftUnitary_intReg1_congr {X : Finset ℤ} {z₁ z₂ : ℤ} (hz : z₁ = z₂)
    (hs1 : regFinset (intReg1 z₁) ⊆ X) (hs2 : regFinset (intReg1 z₂) ⊆ X) (U : Gate 1) :
    liftUnitary intQubitTyOf qubitBasisFam X (intReg1 z₁) (fun _ ↦ rfl) hs1 U =
      liftUnitary intQubitTyOf qubitBasisFam X (intReg1 z₂) (fun _ ↦ rfl) hs2 U := by
  subst hz; rfl

/-! ### Example 5.1: Parameterless `C^{(*)}(U)` in `RQC⁺` -/

/-- Classical variables `first`, `last` used in Example 5.1. -/
inductive CtrlCVar : Type where
  | first
  | last
  deriving DecidableEq

/-- Single parameterless procedure identifier `C^{(*)}(U)` for Example 5.1 (`RQC⁺`). -/
inductive CtrlProc : Type where
  | ctrlU
  deriving DecidableEq

/-- Single-variable embedding for `first : CtrlCVar`. -/
@[expose] public def firstVarEmb : Fin 1 ↪ CtrlCVar :=
  ⟨fun _ ↦ .first, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Example 5.1 (`\label{exam-control}`, `main.tex:298–304`): parameterless recursive declaration
```
C^{(*)}(U) ⇐
  if first = last then U[q[last]]
  else qif[q[first]] |0⟩ → skip
                   □ |1⟩ → begin local first := first + 1; C^{(*)}(U) end
       fiq
  fi
```
in `RQC⁺`. -/
noncomputable def ctrlUEnv (U : Gate 1) :
    ProcEnv (CVar := CtrlCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam (fun _ : CtrlProc ↦ 0) :=
  fun _ ↦
    { params := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
      body :=
        .ite (fun σ ↦ decide (σ .first = σ .last))
          (intGate1 (fun σ ↦ σ .last) (fun _ ↦ U))
          (compQif1 (fun σ ↦ σ .first)
            .skip
            (.block firstVarEmb (fun _ σ ↦ σ .first + 1) (.call .ctrlU Fin.elim0))) }

/-- Big-step unitary correctness of Example 5.1 (`C^{(*)}(U)` in `RQC⁺` under copy rule `(CR)`):
for every store `σ` with `σ first ≤ σ last` and `q[first:last] ⊆ X`, `C^{(*)}(U)` terminates,
preserves `σ`, and implements `multiCtrlUnitary X (σ first) (σ last) U`. -/
theorem example51_ctrlU_unitEval (U : Gate 1) :
    ∀ (d : ℕ) (X : Finset ℤ) (σ : Store CtrlCVar ℤ) (hmn : σ .first ≤ σ .last),
      (σ .last - σ .first).toNat = d →
      ∀ (hsub : Finset.Icc (σ .first) (σ .last) ⊆ X),
        RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : CtrlProc ↦ 0) .copy (ctrlUEnv U) X
          (.call .ctrlU Fin.elim0) σ σ (multiCtrlUnitary X (σ .first) (σ .last) hmn hsub U)
  | 0, X, σ, hmn, hd, hsub => by
      have heq : σ .first = σ .last := by omega
      have hb : decide (σ .first = σ .last) = true := by simp [heq]
      have hgate :
          RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : CtrlProc ↦ 0) .copy (ctrlUEnv U) X
            (intGate1 (fun s ↦ s .last) (fun _ ↦ U)) σ σ
            (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 (σ .last)) (fun _ ↦ rfl)
              (regFinset_intReg1_subset (hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩))) U) :=
        .gate _ _ σ (fun i j _ ↦ Subsingleton.elim i j)
          (regFinset_intReg1_subset (hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)))
      have hsub' : Finset.Icc (σ .last) (σ .last) ⊆ X := heq ▸ hsub
      have hUeq :
          multiCtrlUnitary X (σ .first) (σ .last) hmn hsub U =
            liftUnitary intQubitTyOf qubitBasisFam X (intReg1 (σ .last)) (fun _ ↦ rfl)
              (regFinset_intReg1_subset (hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩))) U := by
        rw [multiCtrlUnitary_congr hmn le_rfl heq rfl hsub hsub' U,
          multiCtrlUnitary_eq_liftUnitary]
      rw [hUeq]
      exact .call_copy rfl rfl (.ite_true hb hgate)
  | d + 1, X, σ, hmn, hd, hsub => by
      have hlt : σ .first < σ .last := by omega
      have hb : decide (σ .first = σ .last) = false := by simp [ne_of_lt hlt]
      have hm : σ .first ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)
      have hsub' : Finset.Icc (σ .first + 1) (σ .last) ⊆ X \ regFinset (intReg1 (σ .first)) := by
        intro z hz
        rw [Finset.mem_sdiff, mem_regFinset_intReg1]
        have hzm := (Finset.mem_Icc.mp hz).1
        exact ⟨hsub (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hz).2⟩), by omega⟩
      let σ₁ := updateSimul σ firstVarEmb (fun _ ↦ σ .first + 1)
      have hσ₁_first : σ₁ .first = σ .first + 1 :=
        updateSimul_apply_eq σ firstVarEmb (fun _ ↦ σ .first + 1) 0
      have hσ₁_last : σ₁ .last = σ .last :=
        updateSimul_apply_ne σ firstVarEmb (fun _ ↦ σ .first + 1)
          (fun _ ↦ by change CtrlCVar.first ≠ CtrlCVar.last; decide)
      have hmn₁ : σ₁ .first ≤ σ₁ .last := by omega
      have hd₁ : (σ₁ .last - σ₁ .first).toNat = d := by omega
      have hsub₁ : Finset.Icc (σ₁ .first) (σ₁ .last) ⊆ X \ regFinset (intReg1 (σ .first)) := by
        simpa [hσ₁_first, hσ₁_last] using hsub'
      have hrec := example51_ctrlU_unitEval U d (X \ regFinset (intReg1 (σ .first)))
        σ₁ hmn₁ hd₁ hsub₁
      rw [multiCtrlUnitary_congr hmn₁ (by omega) hσ₁_first hσ₁_last hsub₁ hsub' U] at hrec
      have hblock :
          RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : CtrlProc ↦ 0) .copy (ctrlUEnv U)
            (X \ regFinset (intReg1 (σ .first)))
            (.block firstVarEmb (fun _ s ↦ s .first + 1) (.call .ctrlU Fin.elim0)) σ σ
            (multiCtrlUnitary (X \ regFinset (intReg1 (σ .first))) (σ .first + 1) (σ .last)
              (by omega) hsub' U) :=
        .block_preserve intQubitTyOf qubitBasisFam (fun _ : CtrlProc ↦ 0)
          firstVarEmb (fun _ s ↦ s .first + 1) hrec
      have hqif := RQCUnitEval.compQif1 (fun s : Store CtrlCVar ℤ ↦ s .first) hm (.skip σ) hblock
      rw [multiCtrlUnitary_step X (σ .first) (σ .last) hlt hsub U hsub']
      exact .call_copy rfl rfl (.ite_false hb hqif)

/-- Example 5.1: full small-step operational correctness of the
parameterless recursive program `C^{(*)}(U)` in `RQC⁺` under `(CR)`. -/
theorem example51_ctrlU_multiStep (U : Gate 1) (X : Finset ℤ) (σ : Store CtrlCVar ℤ)
    (hmn : σ .first ≤ σ .last) (hsub : Finset.Icc (σ .first) (σ .last) ⊆ X)
    (ψ : QState intQubitTyOf qubitBasisFam X) :
    RQCMultiStep intQubitTyOf qubitBasisFam (fun _ : CtrlProc ↦ 0) .copy (ctrlUEnv U) X
      (some (.call .ctrlU Fin.elim0), σ, ψ)
      (none, σ, unitaryEquiv (multiCtrlUnitary X (σ .first) (σ .last) hmn hsub U) ψ) :=
  rqcMultiStep_of_unitEval intQubitTyOf qubitBasisFam (fun _ : CtrlProc ↦ 0)
    (example51_ctrlU_unitEval U (σ .last - σ .first).toNat X σ hmn rfl hsub) ψ

/-! ### Example 6.1: Parameterized `C^{(*)}(U)(m, n)` in `RQC⁺⁺` -/

/-- Formal parameter variables `m`, `n` for Example 6.1 (`main.tex:364–371`). -/
inductive ParamCtrlCVar : Type where
  | m
  | n
  deriving DecidableEq

/-- Procedure identifier `C^{(*)}(U)` of arity 2 for Example 6.1 (`RQC⁺⁺`). -/
inductive ParamCtrlProc : Type where
  | ctrlU
  deriving DecidableEq

/-- Embedding of formal parameter list `(m, n)` for Example 6.1. -/
@[expose] public def paramCtrlVarsEmb : Fin 2 ↪ ParamCtrlCVar :=
  ⟨fun i ↦ if i = 0 then .m else .n, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Example 6.1 (`main.tex:364–371`): parameterized recursive declaration
```
C^{(*)}(U)(m, n) ⇐
  if m = n then U[q[n]]
  else qif[q[m]] |0⟩ → skip
               □ |1⟩ → C^{(*)}(U)(m + 1, n)
       fiq
  fi
```
in `RQC⁺⁺` without explicit local-variable blocks. -/
noncomputable def paramCtrlUEnv (U : Gate 1) :
    ProcEnv (CVar := ParamCtrlCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam
      (fun _ : ParamCtrlProc ↦ 2) :=
  fun _ ↦
    { params := paramCtrlVarsEmb
      body :=
        .ite (fun σ ↦ decide (σ .m = σ .n))
          (intGate1 (fun σ ↦ σ .n) (fun _ ↦ U))
          (compQif1 (fun σ ↦ σ .m)
            .skip
            (.call .ctrlU (fun i σ ↦ if i = 0 then σ .m + 1 else σ .n))) }

/-- Big-step unitary correctness of Example 6.1 (`C^{(*)}(U)(m, n)` in `RQC⁺⁺` under `(RC)`). -/
theorem example61_paramCtrlU_unitEval (U : Gate 1) :
    ∀ (d : ℕ) (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n),
      (n - m).toNat = d →
      ∀ (hsub : Finset.Icc m n ⊆ X) (σ : Store ParamCtrlCVar ℤ)
        (args : Fin 2 → Store ParamCtrlCVar ℤ → ℤ),
        args 0 σ = m → args 1 σ = n →
        RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : ParamCtrlProc ↦ 2) .param
          (paramCtrlUEnv U) X (.call .ctrlU args) σ σ (multiCtrlUnitary X m n hmn hsub U)
  | 0, X, m, n, hmn, hd, hsub, σ, args, ha0, ha1 => by
      have heq : m = n := by omega
      let σ₁ := updateSimul σ paramCtrlVarsEmb (fun i ↦ args i σ)
      have hm1 : σ₁ .m = m := by
        have h := updateSimul_apply_eq σ paramCtrlVarsEmb (fun i ↦ args i σ) 0
        change σ₁ .m = args 0 σ at h
        exact h.trans ha0
      have hn1 : σ₁ .n = n := by
        have h := updateSimul_apply_eq σ paramCtrlVarsEmb (fun i ↦ args i σ) 1
        change σ₁ .n = args 1 σ at h
        exact h.trans ha1
      have hb : decide (σ₁ .m = σ₁ .n) = true := by simp [hm1, hn1, heq]
      have hnσ₁ : σ₁ .n ∈ X := by
        rw [hn1]; exact hsub (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)
      have hgate :
          RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : ParamCtrlProc ↦ 2) .param
            (paramCtrlUEnv U) X (intGate1 (fun s ↦ s .n) (fun _ ↦ U)) σ₁ σ₁
            (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 (σ₁ .n)) (fun _ ↦ rfl)
              (regFinset_intReg1_subset hnσ₁) U) :=
        .gate _ _ σ₁ (fun i j _ ↦ Subsingleton.elim i j) (regFinset_intReg1_subset hnσ₁)
      have hUeq :
          multiCtrlUnitary X m n hmn hsub U =
            liftUnitary intQubitTyOf qubitBasisFam X (intReg1 (σ₁ .n)) (fun _ ↦ rfl)
              (regFinset_intReg1_subset hnσ₁) U := by
        subst heq
        rw [multiCtrlUnitary_eq_liftUnitary]
        exact liftUnitary_intReg1_congr hn1.symm _ _ U
      rw [hUeq]
      exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : ParamCtrlProc ↦ 2)
        (.ite_true hb hgate)
  | d + 1, X, m, n, hmn, hd, hsub, σ, args, ha0, ha1 => by
      have hlt : m < n := by omega
      let σ₁ := updateSimul σ paramCtrlVarsEmb (fun i ↦ args i σ)
      have hm1 : σ₁ .m = m := by
        have h := updateSimul_apply_eq σ paramCtrlVarsEmb (fun i ↦ args i σ) 0
        change σ₁ .m = args 0 σ at h
        exact h.trans ha0
      have hn1 : σ₁ .n = n := by
        have h := updateSimul_apply_eq σ paramCtrlVarsEmb (fun i ↦ args i σ) 1
        change σ₁ .n = args 1 σ at h
        exact h.trans ha1
      have hb : decide (σ₁ .m = σ₁ .n) = false := by simp [hm1, hn1, ne_of_lt hlt]
      have hm : m ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)
      have hmσ₁ : σ₁ .m ∈ X := by rwa [hm1]
      have hsub' : Finset.Icc (m + 1) n ⊆ X \ regFinset (intReg1 m) := by
        intro z hz
        rw [Finset.mem_sdiff, mem_regFinset_intReg1]
        have hzm := (Finset.mem_Icc.mp hz).1
        exact ⟨hsub (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hz).2⟩), by omega⟩
      have hsub'₁ : Finset.Icc (m + 1) n ⊆ X \ regFinset (intReg1 (σ₁ .m)) := by
        simpa [hm1] using hsub'
      have hrec := example61_paramCtrlU_unitEval U d (X \ regFinset (intReg1 (σ₁ .m)))
        (m + 1) n (by omega) (by omega) hsub'₁ σ₁
        (fun i s ↦ if i = 0 then s .m + 1 else s .n)
        (by simp [hm1]) (by simp [hn1])
      have hqif := RQCUnitEval.compQif1 (fun s : Store ParamCtrlCVar ℤ ↦ s .m) hmσ₁ (.skip σ₁) hrec
      have hUeq :
          multiCtrlUnitary X m n hmn hsub U =
            compMultiplexor1 X (σ₁ .m) hmσ₁ 1
              (multiCtrlUnitary (X \ regFinset (intReg1 (σ₁ .m))) (m + 1) n (by omega)
                hsub'₁ U) := by
        rw [multiCtrlUnitary_step X m n hlt hsub U hsub']
        apply Subtype.ext
        ext y x
        rw [compMultiplexor1_apply, compMultiplexor1_apply]
        have hy_cast : y ⟨σ₁ .m, hmσ₁⟩ = y ⟨m, hm⟩ := congr_arg y (Subtype.ext hm1)
        have hx_cast : x ⟨σ₁ .m, hmσ₁⟩ = x ⟨m, hm⟩ := congr_arg x (Subtype.ext hm1)
        rw [hy_cast, hx_cast]
        by_cases hmy : y ⟨m, hm⟩ = x ⟨m, hm⟩
        · rw [ite_true_of hmy, ite_true_of hmy]
          cases hxm : x ⟨m, hm⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            change (1 : Matrix _ _ ℂ) _ _ = (1 : Matrix _ _ ℂ) _ _
            rw [Matrix.one_apply, Matrix.one_apply]
            have hiff :
                (fun q : ↑(X \ regFinset (intReg1 m)) ↦ y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) =
                  (fun q : ↑(X \ regFinset (intReg1 m)) ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) ↔
                (fun q : ↑(X \ regFinset (intReg1 (σ₁ .m))) ↦
                    y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) =
                  (fun q : ↑(X \ regFinset (intReg1 (σ₁ .m))) ↦
                    x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) := by
              constructor
              · intro h; funext ⟨q, hq⟩
                exact congr_fun h ⟨q, by rwa [hm1] at hq⟩
              · intro h; funext ⟨q, hq⟩
                exact congr_fun h ⟨q, by rwa [← hm1] at hq⟩
            by_cases heq :
                (fun q : ↑(X \ regFinset (intReg1 m)) ↦ y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) =
                  (fun q : ↑(X \ regFinset (intReg1 m)) ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)
            · rw [ite_true_of heq, ite_true_of (hiff.mp heq)]
            · rw [ite_false_of heq, ite_false_of (mt hiff.mpr heq)]
          · simp only [↓reduceIte]
            rw [multiCtrlUnitary_apply, multiCtrlUnitary_apply]
            have hrest_iff :
                (∀ q : ↑(X \ regFinset (intReg1 m)), q.1 ≠ n →
                    y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ = x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) ↔
                  ∀ q : ↑(X \ regFinset (intReg1 (σ₁ .m))), q.1 ≠ n →
                    y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ =
                      x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ := by
              constructor
              · intro h ⟨q, hq⟩ hqn
                exact h ⟨q, by rwa [hm1] at hq⟩ hqn
              · intro h ⟨q, hq⟩ hqn
                exact h ⟨q, by rwa [← hm1] at hq⟩ hqn
            by_cases hrest : ∀ q : ↑(X \ regFinset (intReg1 m)), q.1 ≠ n →
                y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ = x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩
            · rw [ite_true_of hrest, ite_true_of (hrest_iff.mp hrest)]
            · rw [ite_false_of hrest, ite_false_of (mt hrest_iff.mpr hrest)]
        · rw [ite_false_of hmy, ite_false_of hmy]
      rw [hUeq]
      exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : ParamCtrlProc ↦ 2)
        (.ite_false hb hqif)

/-- Example 6.1 (`main.tex:364–371`): full small-step operational correctness of the
parameterized recursive program `C^{(*)}(U)(m, n)` in `RQC⁺⁺` under `(RC)`. -/
theorem example61_paramCtrlU_multiStep (U : Gate 1) (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (σ : Store ParamCtrlCVar ℤ)
    (ψ : QState intQubitTyOf qubitBasisFam X) :
    RQCMultiStep intQubitTyOf qubitBasisFam (fun _ : ParamCtrlProc ↦ 2) .param
      (paramCtrlUEnv U) X
      (some (.call .ctrlU (fun i _ ↦ if i = 0 then m else n)), σ, ψ)
      (none, σ, unitaryEquiv (multiCtrlUnitary X m n hmn hsub U) ψ) :=
  rqcMultiStep_of_unitEval intQubitTyOf qubitBasisFam (fun _ : ParamCtrlProc ↦ 2)
    (example61_paramCtrlU_unitEval U (n - m).toNat X m n hmn rfl hsub σ
      (fun i _ ↦ if i = 0 then m else n) rfl rfl) ψ

/-! ### Remark 6.1: Single-Coin Recursive Reduction of `k`-Coin `qif` -/

/-- Big-endian bit-vector value `∑_{j=0}^{k-1} b_j 2^{k-1-j}` in `ℕ`. -/
def bitsToNat : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, b =>
      (if b 0 then 2 ^ k else 0) + bitsToNat (fun j ↦ b j.succ)

/-- Decoding a natural number into `k` big-endian bits. -/
def natToBits (k : ℕ) (n : ℕ) : Fin k → Bool :=
  fun j ↦ Nat.testBit n (k - 1 - j.1)

/-- `bitsToNat` strictly bounded by `2 ^ k`. -/
theorem bitsToNat_lt : ∀ {k : ℕ} (b : Fin k → Bool), bitsToNat b < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, b => by
      have ih := bitsToNat_lt (fun j : Fin k ↦ b j.succ)
      simp only [bitsToNat, pow_succ]
      cases b 0 <;> simp <;> omega

/-- `bitsToNat` on the empty bit-vector is `0`. -/
theorem bitsToNat_zero (b : Fin 0 → Bool) : bitsToNat b = 0 := by rfl

/-- Evaluation of `natToBits k n` at position `j`. -/
theorem natToBits_apply (k n : ℕ) (j : Fin k) :
    natToBits k n j = Nat.testBit n (k - 1 - j.1) := by rfl

/-- Splitting `bitsToNat` at bit `0`. -/
theorem bitsToNat_succ {k : ℕ} (b : Fin (k + 1) → Bool) :
    bitsToNat b = (if b 0 then 2 ^ k else 0) + bitsToNat (fun j : Fin k ↦ b j.succ) := by
  rfl

private lemma bitsToNat_cast {a b : ℕ} (h : a = b) (f : Fin a → Bool) :
    bitsToNat f = bitsToNat (fun j : Fin b ↦ f (Fin.cast h.symm j)) := by
  subst h; rfl

private lemma bitsToNat_eq_zero_of_eq_zero {m : ℕ} (hm : m = 0) (f : Fin m → Bool) :
    bitsToNat f = 0 := by
  subst hm; rfl

/-- `natToBits k (bitsToNat b) = b` (exact left-inverse on `k`-bit strings). -/
theorem natToBits_bitsToNat : ∀ {k : ℕ} (b : Fin k → Bool), natToBits k (bitsToNat b) = b
  | 0, b => funext fun j ↦ Fin.elim0 j
  | k + 1, b => by
      funext j
      simp only [natToBits, bitsToNat]
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
        have hlt := bitsToNat_lt (fun i : Fin k ↦ b i.succ)
        cases hb0 : b 0
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          exact Nat.testBit_lt_two_pow hlt
        · simp only [↓reduceIte]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_left _ (Nat.two_pow_pos k),
            Nat.div_eq_of_lt hlt]
          simp
      · intro i
        have hi : k + 1 - 1 - i.succ.1 = k - 1 - i.1 := by
          simp only [Fin.val_succ]; omega
        rw [hi]
        cases hb0 : b 0
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          exact congr_fun (natToBits_bitsToNat (fun l : Fin k ↦ b l.succ)) i
        · simp only [↓reduceIte]
          have hpow : 2 ^ k = 2 ^ (k - 1 - i.1) * 2 ^ (i.1 + 1) := by
            rw [← pow_add]; congr 1; omega
          have hadd : Nat.testBit (2 ^ k + bitsToNat (fun l : Fin k ↦ b l.succ)) (k - 1 - i.1) =
              Nat.testBit (bitsToNat (fun l : Fin k ↦ b l.succ)) (k - 1 - i.1) := by
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              hpow, Nat.mul_add_div (Nat.two_pow_pos _), pow_succ, Nat.mul_comm _ 2,
              Nat.and_comm 1 _, Nat.and_comm 1 _,
              Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.mul_add_mod]
          rw [hadd]
          exact congr_fun (natToBits_bitsToNat (fun l : Fin k ↦ b l.succ)) i

/-- Matrix of the `k`-coin multiplexor unitary on `q[1:k+1] ⊆ X` (Remark 6.1, Equation (16)):
for each `x ∈ {0, 1}^k` on coins `q[1], …, q[k]`, applies `Us x` to target qubit `q[k+1]`. -/
noncomputable def kCoinMultiplexorMatrix (X : Finset ℤ) (k : ℕ)
    (hsub : Finset.Icc (1 : ℤ) (k + 1) ⊆ X) (Us : (Fin k → Bool) → Gate 1) :
    Matrix (QConfig intQubitTyOf qubitBasisFam X)
      (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
  have ht : ((k : ℤ) + 1) ∈ X := hsub (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  fun y x ↦
    if ∀ q : X, q.1 ≠ (k : ℤ) + 1 → y q = x q then
      (Us (fun j : Fin k ↦ x ⟨(j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ y ⟨(k : ℤ) + 1, ht⟩) (fun _ ↦ x ⟨(k : ℤ) + 1, ht⟩)
    else 0

private lemma kCoinMultiplexorMatrix_mem_unitaryGroup (X : Finset ℤ) (k : ℕ)
    (hsub : Finset.Icc (1 : ℤ) (k + 1) ⊆ X) (Us : (Fin k → Bool) → Gate 1) :
    kCoinMultiplexorMatrix X k hsub Us ∈
      Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ := by
  have ht : ((k : ℤ) + 1) ∈ X := hsub (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  refine targetGateMatrix_mem_unitaryGroup X ((k : ℤ) + 1) ht
    (fun x ↦ Us (fun j : Fin k ↦
      x ⟨(j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩)) ?_
  intro y x hrest
  congr 1
  funext j
  have hj := j.2
  exact hrest ⟨(j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ (by dsimp; omega)

/-- Unitary operator of the `k`-coin quantum case statement
`qif[q[1:k]] (□_{x ∈ {0,1}^k} |x⟩ → U_x[q[k+1]]) fiq` (Remark 6.1, Equation (16)). -/
noncomputable def kCoinMultiplexorUnitary (X : Finset ℤ) (k : ℕ)
    (hsub : Finset.Icc (1 : ℤ) (k + 1) ⊆ X) (Us : (Fin k → Bool) → Gate 1) :
    Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
  ⟨kCoinMultiplexorMatrix X k hsub Us, kCoinMultiplexorMatrix_mem_unitaryGroup X k hsub Us⟩

/-- Matrix entry evaluation of `kCoinMultiplexorUnitary`. -/
theorem kCoinMultiplexorUnitary_apply (X : Finset ℤ) (k : ℕ)
    (hsub : Finset.Icc (1 : ℤ) (k + 1) ⊆ X) (Us : (Fin k → Bool) → Gate 1)
    (y x : QConfig intQubitTyOf qubitBasisFam X) :
    (kCoinMultiplexorUnitary X k hsub Us : Matrix _ _ ℂ) y x =
      if ∀ q : X, q.1 ≠ (k : ℤ) + 1 → y q = x q then
        (Us (fun j : Fin k ↦ x ⟨(j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ y ⟨(k : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩)
          (fun _ ↦ x ⟨(k : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩)
      else 0 := by
  rfl

/-- Classical parameter variables `(i, acc)` for the Remark 6.1 single-coin reduction. -/
inductive MultiCoinCVar : Type where
  | idx
  | acc
  deriving DecidableEq

/-- Procedure identifier `MultiCoin` of arity 2 for Remark 6.1 (`RQC⁺⁺`). -/
inductive MultiCoinProc : Type where
  | multiCoin
  deriving DecidableEq

/-- Embedding of formal parameters `(idx, acc)` for Remark 6.1. -/
@[expose] public def multiCoinVarsEmb : Fin 2 ↪ MultiCoinCVar :=
  ⟨fun i ↦ if i = 0 then .idx else .acc, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Remark 6.1: recursive reduction of a `k`-coin quantum case statement
`qif[q[1:k]] (□_{x ∈ {0,1}^k} |x⟩ → U_x[q[k+1]]) fiq` using ONLY single-coin `qif` statements
with 2 branches (`|0⟩` and `|1⟩`):
```
MultiCoin(i, acc) ⇐
  if i = k + 1 then U_{decode(acc)}[q[k + 1]]
  else qif[q[i]] |0⟩ → MultiCoin(i + 1, 2 * acc)
               □ |1⟩ → MultiCoin(i + 1, 2 * acc + 1)
       fiq
  fi
``` -/
noncomputable def multiCoinEnv (k : ℕ) (Us : (Fin k → Bool) → Gate 1) :
    ProcEnv (CVar := MultiCoinCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam
      (fun _ : MultiCoinProc ↦ 2) :=
  fun _ ↦
    { params := multiCoinVarsEmb
      body :=
        .ite (fun σ ↦ decide (σ .idx = (k : ℤ) + 1))
          (intGate1 (fun _ ↦ (k : ℤ) + 1) (fun σ ↦ Us (natToBits k (σ .acc).toNat)))
          (compQif1 (fun σ ↦ σ .idx)
            (.call .multiCoin (fun i σ ↦ if i = 0 then σ .idx + 1 else 2 * σ .acc))
            (.call .multiCoin (fun i σ ↦ if i = 0 then σ .idx + 1 else 2 * σ .acc + 1))) }

private noncomputable def suffixMultiplexorMatrix (X : Finset ℤ) (k : ℕ)
    (i : ℕ) (hi : i ≤ k) (acc : ℕ)
    (hsub : Finset.Icc ((i : ℤ) + 1) ((k : ℤ) + 1) ⊆ X)
    (Us : (Fin k → Bool) → Gate 1) :
    Matrix (QConfig intQubitTyOf qubitBasisFam X)
      (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
  have ht : ((k : ℤ) + 1) ∈ X := hsub (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  fun y x ↦
    if ∀ q : X, q.1 ≠ (k : ℤ) + 1 → y q = x q then
      let suf : Fin (k - i) → Bool :=
        fun j ↦ x ⟨(i : ℤ) + (j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
      (Us (natToBits k (acc * 2 ^ (k - i) + bitsToNat suf)) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ y ⟨(k : ℤ) + 1, ht⟩) (fun _ ↦ x ⟨(k : ℤ) + 1, ht⟩)
    else 0

private theorem multiCoin_unitEval_aux (k : ℕ) (Us : (Fin k → Bool) → Gate 1) :
    ∀ (r : ℕ) (i : ℕ) (hi : i + r = k) (X : Finset ℤ)
      (hsub : Finset.Icc ((i : ℤ) + 1) ((k : ℤ) + 1) ⊆ X)
      (acc : ℕ) (σ : Store MultiCoinCVar ℤ)
      (args : Fin 2 → Store MultiCoinCVar ℤ → ℤ),
      args 0 σ = (i : ℤ) + 1 → args 1 σ = (acc : ℤ) →
      ∃ U : Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ,
        RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : MultiCoinProc ↦ 2) .param
          (multiCoinEnv k Us) X (.call .multiCoin args) σ σ U ∧
        (U : Matrix _ _ ℂ) = suffixMultiplexorMatrix X k i (by omega) acc hsub Us
  | 0, i, hi, X, hsub, acc, σ, args, ha0, ha1 => by
      have hik : i = k := by omega
      let σ₁ := updateSimul σ multiCoinVarsEmb (fun j ↦ args j σ)
      have hidx1 : σ₁ .idx = (k : ℤ) + 1 := by
        have h := updateSimul_apply_eq σ multiCoinVarsEmb (fun j ↦ args j σ) 0
        change σ₁ .idx = args 0 σ at h
        rw [h, ha0, hik]
      have hacc1 : σ₁ .acc = (acc : ℤ) := by
        have h := updateSimul_apply_eq σ multiCoinVarsEmb (fun j ↦ args j σ) 1
        change σ₁ .acc = args 1 σ at h
        exact h.trans ha1
      have hb : decide (σ₁ .idx = (k : ℤ) + 1) = true := by simp [hidx1]
      have ht : ((k : ℤ) + 1) ∈ X := hsub (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hgate :
          RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : MultiCoinProc ↦ 2) .param
            (multiCoinEnv k Us) X
            (intGate1 (fun _ ↦ (k : ℤ) + 1) (fun s ↦ Us (natToBits k (s .acc).toNat))) σ₁ σ₁
            (liftUnitary intQubitTyOf qubitBasisFam X (intReg1 ((k : ℤ) + 1)) (fun _ ↦ rfl)
              (regFinset_intReg1_subset ht) (Us (natToBits k (σ₁ .acc).toNat))) :=
        .gate _ _ σ₁ (fun a b _ ↦ Subsingleton.elim a b) (regFinset_intReg1_subset ht)
      refine ⟨_, .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : MultiCoinProc ↦ 2)
        (.ite_true hb hgate), ?_⟩
      ext y x
      rw [liftUnitary_intReg1_apply]
      dsimp only [suffixMultiplexorMatrix]
      have hki : k - i = 0 := by omega
      have hbits0 : ∀ (f : Fin (k - i) → Bool), bitsToNat f = 0 :=
        bitsToNat_eq_zero_of_eq_zero hki
      by_cases hrest : ∀ q : X, q.1 ≠ (k : ℤ) + 1 → y q = x q
      · rw [ite_true_of hrest, ite_true_of hrest, hacc1, Int.toNat_natCast, hbits0, add_zero, hki,
          pow_zero, mul_one]
      · rw [ite_false_of hrest, ite_false_of hrest]
  | r + 1, i, hi, X, hsub, acc, σ, args, ha0, ha1 => by
      let σ₁ := updateSimul σ multiCoinVarsEmb (fun j ↦ args j σ)
      have hidx1 : σ₁ .idx = (i : ℤ) + 1 := by
        have h := updateSimul_apply_eq σ multiCoinVarsEmb (fun j ↦ args j σ) 0
        change σ₁ .idx = args 0 σ at h
        exact h.trans ha0
      have hacc1 : σ₁ .acc = (acc : ℤ) := by
        have h := updateSimul_apply_eq σ multiCoinVarsEmb (fun j ↦ args j σ) 1
        change σ₁ .acc = args 1 σ at h
        exact h.trans ha1
      have hb : decide (σ₁ .idx = (k : ℤ) + 1) = false := by
        simp only [hidx1, decide_eq_false_iff_not]; omega
      have hm : ((i : ℤ) + 1) ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hm₁ : σ₁ .idx ∈ X := by rwa [hidx1]
      have hsub' : Finset.Icc (((i + 1 : ℕ) : ℤ) + 1) ((k : ℤ) + 1) ⊆
          X \ regFinset (intReg1 (σ₁ .idx)) := by
        intro z hz
        rw [Finset.mem_sdiff, mem_regFinset_intReg1, hidx1]
        have h1 := (Finset.mem_Icc.mp hz).1
        have h2 := (Finset.mem_Icc.mp hz).2
        exact ⟨hsub (Finset.mem_Icc.mpr ⟨by omega, h2⟩), by omega⟩
      obtain ⟨U₀, hU₀_eval, hU₀_mat⟩ :=
        multiCoin_unitEval_aux k Us r (i + 1) (by omega)
          (X \ regFinset (intReg1 (σ₁ .idx))) hsub' (2 * acc) σ₁
          (fun j s ↦ if j = 0 then s .idx + 1 else 2 * s .acc)
          (by simp [hidx1, Nat.cast_add]) (by simp [hacc1])
      obtain ⟨U₁, hU₁_eval, hU₁_mat⟩ :=
        multiCoin_unitEval_aux k Us r (i + 1) (by omega)
          (X \ regFinset (intReg1 (σ₁ .idx))) hsub' (2 * acc + 1) σ₁
          (fun j s ↦ if j = 0 then s .idx + 1 else 2 * s .acc + 1)
          (by simp [hidx1, Nat.cast_add]) (by simp [hacc1])
      have hqif := RQCUnitEval.compQif1 (fun s : Store MultiCoinCVar ℤ ↦ s .idx) hm₁
        hU₀_eval hU₁_eval
      refine ⟨_, .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : MultiCoinProc ↦ 2)
        (.ite_false hb hqif), ?_⟩
      ext y x
      rw [compMultiplexor1_apply]
      dsimp only [suffixMultiplexorMatrix]
      have hki : k - i = r + 1 := by omega
      have hki1 : k - (i + 1) = r := by omega
      have hy_cast : y ⟨σ₁ .idx, hm₁⟩ = y ⟨(i : ℤ) + 1, hm⟩ := congr_arg y (Subtype.ext hidx1)
      have hx_cast : x ⟨σ₁ .idx, hm₁⟩ = x ⟨(i : ℤ) + 1, hm⟩ := congr_arg x (Subtype.ext hidx1)
      rw [hy_cast, hx_cast]
      by_cases hmy : y ⟨(i : ℤ) + 1, hm⟩ = x ⟨(i : ℤ) + 1, hm⟩
      · rw [ite_true_of hmy]
        have hrest_iff :
            (∀ q : ↑(X \ regFinset (intReg1 (σ₁ .idx))), q.1 ≠ (k : ℤ) + 1 →
                y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ = x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) ↔
              ∀ q : X, q.1 ≠ (k : ℤ) + 1 → y q = x q := by
          constructor
          · intro h ⟨q, hq⟩ hqk
            by_cases hqi : q = (i : ℤ) + 1
            · subst hqi; exact hmy
            · have hmem : q ∈ X \ regFinset (intReg1 (σ₁ .idx)) :=
                Finset.mem_sdiff.mpr ⟨hq, by rw [mem_regFinset_intReg1, hidx1]; exact hqi⟩
              exact h ⟨q, hmem⟩ hqk
          · intro h ⟨q, hq⟩ hqk
            exact h ⟨q, (Finset.mem_sdiff.mp hq).1⟩ hqk
        have hbits_split :
            bitsToNat (fun j : Fin (k - i) ↦
                x ⟨(i : ℤ) + (j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) =
              (if x ⟨(i : ℤ) + 1, hm⟩ then 2 ^ (k - (i + 1)) else 0) +
              bitsToNat (fun j : Fin (k - (i + 1)) ↦
                x ⟨((i + 1 : ℕ) : ℤ) + (j.1 : ℤ) + 1,
                  (Finset.mem_sdiff.mp (hsub' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).1⟩) := by
          have hsub_eq : k - i = (k - (i + 1)) + 1 := by omega
          let f : Fin (k - i) → Bool := fun j ↦
            x ⟨(i : ℤ) + (j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
          let g : Fin ((k - (i + 1)) + 1) → Bool := fun j ↦ f (Fin.cast hsub_eq.symm j)
          have hfg : bitsToNat f = bitsToNat g := bitsToNat_cast hsub_eq f
          rw [hfg, bitsToNat_succ]
          have hg0 : g 0 = x ⟨(i : ℤ) + 1, hm⟩ := by
            dsimp only [g, f, Fin.cast]
            exact congr_arg x (Subtype.ext (by simp))
          have hgtail : (fun j : Fin (k - (i + 1)) ↦ g j.succ) =
              fun j : Fin (k - (i + 1)) ↦
                x ⟨((i + 1 : ℕ) : ℤ) + (j.1 : ℤ) + 1,
                  (Finset.mem_sdiff.mp (hsub' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).1⟩ := by
            funext j
            dsimp only [g, f, Fin.cast]
            exact congr_arg x (Subtype.ext (by simp [Nat.cast_add]; ring))
          rw [hg0, hgtail]
        cases hxm : x ⟨(i : ℤ) + 1, hm⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hU₀_mat]
          dsimp only [suffixMultiplexorMatrix]
          by_cases hrest : ∀ q : X, q.1 ≠ (k : ℤ) + 1 → y q = x q
          · rw [ite_true_of (hrest_iff.mpr hrest), ite_true_of hrest, hbits_split, hxm]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            have harith : 2 * acc * 2 ^ (k - (i + 1)) = acc * 2 ^ (k - i) := by
              rw [hki, hki1, pow_succ]; ring
            rw [harith]
          · rw [ite_false_of (mt hrest_iff.mp hrest), ite_false_of hrest]
        · simp only [↓reduceIte]
          rw [hU₁_mat]
          dsimp only [suffixMultiplexorMatrix]
          by_cases hrest : ∀ q : X, q.1 ≠ (k : ℤ) + 1 → y q = x q
          · rw [ite_true_of (hrest_iff.mpr hrest), ite_true_of hrest, hbits_split, hxm]
            simp only [↓reduceIte]
            have harith : (2 * acc + 1) * 2 ^ (k - (i + 1)) =
                acc * 2 ^ (k - i) + 2 ^ (k - (i + 1)) := by
              rw [hki, hki1, pow_succ]; ring
            rw [harith, add_assoc]
          · rw [ite_false_of (mt hrest_iff.mp hrest), ite_false_of hrest]
      · rw [ite_false_of hmy]
        have hne : (i : ℤ) + 1 ≠ (k : ℤ) + 1 := by omega
        have hnot : ¬ ∀ q : X, q.1 ≠ (k : ℤ) + 1 → y q = x q :=
          fun h ↦ hmy (h ⟨(i : ℤ) + 1, hm⟩ hne)
        rw [ite_false_of hnot]

/-- Remark 6.1: big-step unitary correctness of the single-coin recursive
program `MultiCoin(1, 0)` implementing `qif[q[1:k]] (□_{x ∈ {0,1}^k} |x⟩ → U_x[q[k+1]]) fiq`. -/
theorem remark61_multiCoin_unitEval (k : ℕ) (Us : (Fin k → Bool) → Gate 1) (X : Finset ℤ)
    (hsub : Finset.Icc (1 : ℤ) (k + 1) ⊆ X) (σ : Store MultiCoinCVar ℤ) :
    RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : MultiCoinProc ↦ 2) .param
      (multiCoinEnv k Us) X
      (.call .multiCoin (fun i _ ↦ if i = 0 then 1 else 0)) σ σ
      (kCoinMultiplexorUnitary X k hsub Us) := by
  have hsub0 : Finset.Icc (((0 : ℕ) : ℤ) + 1) ((k : ℤ) + 1) ⊆ X := by simpa using hsub
  obtain ⟨U, hU_eval, hU_mat⟩ :=
    multiCoin_unitEval_aux k Us k 0 (zero_add k) X hsub0 0 σ
      (fun i _ ↦ if i = 0 then 1 else 0) (by simp) (by simp)
  have hEq : U = kCoinMultiplexorUnitary X k hsub Us := by
    apply Subtype.ext
    ext y x
    rw [hU_mat, kCoinMultiplexorUnitary_apply]
    dsimp only [suffixMultiplexorMatrix]
    by_cases hrest : ∀ q : X, q.1 ≠ (k : ℤ) + 1 → y q = x q
    · rw [ite_true_of hrest, ite_true_of hrest, Nat.zero_mul, zero_add]
      have hbits :
          natToBits k (bitsToNat (fun j : Fin (k - 0) ↦
              x ⟨((0 : ℕ) : ℤ) + (j.1 : ℤ) + 1,
                hsub0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩)) =
            fun j : Fin k ↦ x ⟨(j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ := by
        have hf : (fun j : Fin (k - 0) ↦
            x ⟨((0 : ℕ) : ℤ) + (j.1 : ℤ) + 1,
              hsub0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) =
            fun j : Fin k ↦ x ⟨(j.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ := by
          funext j; congr 1; apply Subtype.ext; simp
        rw [hf, natToBits_bitsToNat]
      rw [hbits]
    · rw [ite_false_of hrest, ite_false_of hrest]
  rwa [hEq] at hU_eval

/-- Remark 6.1: full operational correctness of the
single-coin recursive `RQC⁺⁺` reduction of a `k`-coin quantum case statement. -/
theorem remark61_multiCoin_multiStep (k : ℕ) (Us : (Fin k → Bool) → Gate 1) (X : Finset ℤ)
    (hsub : Finset.Icc (1 : ℤ) (k + 1) ⊆ X) (σ : Store MultiCoinCVar ℤ)
    (ψ : QState intQubitTyOf qubitBasisFam X) :
    RQCMultiStep intQubitTyOf qubitBasisFam (fun _ : MultiCoinProc ↦ 2) .param
      (multiCoinEnv k Us) X
      (some (.call .multiCoin (fun i _ ↦ if i = 0 then 1 else 0)), σ, ψ)
      (none, σ, unitaryEquiv (kCoinMultiplexorUnitary X k hsub Us) ψ) :=
  rqcMultiStep_of_unitEval intQubitTyOf qubitBasisFam (fun _ : MultiCoinProc ↦ 2)
    (remark61_multiCoin_unitEval k Us X hsub σ) ψ

end Papers.arxiv_2311_01725
