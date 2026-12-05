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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_01725.QC
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative Quantum Circuit Examples in `QC` (Section 3.3)

This module formalizes Section 3.3 ("Illustrative Examples", Examples 3.1 and 3.2) of
Mingsheng Ying and Zhicheng Zhang, *Quantum Recursive Programming with Quantum Case Statements*
(`arXiv:2311.01725`), verifying CNOT, Toffoli, Deutsch, SWAP, Fredkin, and the Hadamard-basis
phase-kickback circuit equivalence directly against `Cslib.Quantum.Gate` and `denoteQC`.

## Main definitions

* `Papers.arxiv_2311_01725.compBasis1`, `compBasis2`, `hadamardBasis1`: computational and
  Hadamard orthonormal bases for single- and two-qubit coin registers.
* `Papers.arxiv_2311_01725.rxStd`, `rxBar`, `rxPaper`, `rxBarPaper`: standard `x`-axis
  rotation `R_x(θ) = exp(-i θ X / 2)` with `R̄_x(θ) = i R_x(2θ)`, alongside the literal
  line-191 matrix from `main.tex` that carries an extra factor of `i`.
* `Papers.arxiv_2311_01725.cnotCircuit`, `toffoliCircuit`, `deutschCircuit`,
  `deutschPaperCircuit`, `swapCircuit`, `fredkinCircuit`: the five `QC` circuits of Example 3.1.
* `Papers.arxiv_2311_01725.ex32LHS`, `ex32LiteralRHS`, `ex32RepairedRHS`: the two circuits of
  Example 3.2 (both literal `X[q₂]` and repaired `X[q₁]`).

## Main results

* `Papers.arxiv_2311_01725.denoteQC_cnotCircuit_eq_cnot`,
  `denoteQC_toffoliCircuit_eq_toffoli`, `denoteQC_swapCircuit_apply`,
  `denoteQC_fredkinCircuit_apply`: exact verification of CNOT, Toffoli, SWAP, and Fredkin.
* `Papers.arxiv_2311_01725.deutschCircuit_pi_div_two_eq_toffoli`,
  `deutschPaperCircuit_pi_div_two_ne_toffoli`: proof that `Deutsch(π/2) = Toffoli` under the
  standard `R_x(θ)` matrix, and counterexample showing the literal line-191 matrix yields
  `i X ≠ X` at `|110⟩`.
* `Papers.arxiv_2311_01725.ex32LiteralRHS_not_wellFormed`, `ex32Repaired_equiv`: proof that
  the literal line-213 `X[q₂]` violates coin disjointness (Equation (6)), while the repaired
  `X[q₁]` is one-step operationally equivalent to the Hadamard-basis `qif` circuit.
-/

public section

namespace Papers.arxiv_2311_01725

open scoped BigOperators Matrix
open Cslib.Quantum

/-- Homogeneous qubit type-assignment `tyOf _ = ()` for `n`-qubit circuits. -/
public abbrev qubitTyOf (n : ℕ) : Fin n → Unit :=
  fun _ ↦ ()

/-- Homogeneous qubit computational basis family `B () = Bool`. -/
public abbrev qubitBasisFam : Unit → Type :=
  fun _ ↦ Bool

/-- Type of homogeneous `n`-qubit circuits in `QC`. -/
public abbrev QubitCircuit (n : ℕ) : Type :=
  QCircuit (qubitTyOf n) qubitBasisFam

/-- Canonical equivalence identifying `QConfig (qubitTyOf n) qubitBasisFam Finset.univ`
with `Fin n → Bool`. -/
@[expose] public def univConfigEquiv (n : ℕ) :
    QConfig (qubitTyOf n) qubitBasisFam (Finset.univ : Finset (Fin n)) ≃ (Fin n → Bool) where
  toFun x i := x ⟨i, Finset.mem_univ i⟩
  invFun f i := f i.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Single-qubit register embedding selecting wire `q : Fin n`. -/
@[expose] public def reg1 {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩

@[simp] theorem reg1_apply {n : ℕ} (q : Fin n) (i : Fin 1) : reg1 q i = q := rfl

/-- Two-qubit register embedding selecting distinct wires `q₁ ≠ q₂ : Fin n`. -/
@[expose] public def reg2 {n : ℕ} {q₁ q₂ : Fin n} (h : q₁ ≠ q₂) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then q₁ else q₂, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem reg2_apply_zero {n : ℕ} {q₁ q₂ : Fin n} (h : q₁ ≠ q₂) : reg2 h 0 = q₁ := rfl

@[simp] theorem reg2_apply_one {n : ℕ} {q₁ q₂ : Fin n} (h : q₁ ≠ q₂) : reg2 h 1 = q₂ := rfl

private def fin2ToBit1 : Fin 2 ≃ (Fin 1 → Bool) where
  toFun i _ := decide (i.1 = 1)
  invFun f := if f 0 then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv f := by
    funext j; fin_cases j; cases h0 : f 0 <;> simp [h0]

private def fin4ToBit2 : Fin 4 ≃ (Fin 2 → Bool) where
  toFun i j := if j = 0 then decide (i.1 / 2 = 1) else decide (i.1 % 2 = 1)
  invFun f := ⟨(if f 0 then 2 else 0) + (if f 1 then 1 else 0), by
    cases f 0 <;> cases f 1 <;> decide⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv f := by
    funext j; fin_cases j <;> cases h0 : f 0 <;> cases h1 : f 1 <;> simp [h0, h1]

/-- Single-qubit computational orthonormal basis `{|0⟩, |1⟩}` indexed by `Fin 2`. -/
noncomputable def compBasis1 :
    OrthonormalBasis (Fin 2) ℂ (RegHilbert qubitBasisFam (fun _ : Fin 1 ↦ ())) :=
  (EuclideanSpace.basisFun (Fin 1 → Bool) ℂ).reindex fin2ToBit1.symm

theorem compBasis1_apply (i : Fin 2) (a : Fin 1 → Bool) :
    (compBasis1 i).ofLp a = if a 0 = decide (i.1 = 1) then 1 else 0 := by
  have heq : compBasis1 i = ket (fin2ToBit1 i) := by
    ext x
    simp only [compBasis1, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
      ket_apply, Equiv.symm_symm]
    by_cases hx : x = fin2ToBit1 i
    · subst hx; simp
    · simp [hx]
  rw [heq, ket_apply]
  have hiff : a = fin2ToBit1 i ↔ a 0 = decide (i.1 = 1) := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; funext j; fin_cases j; exact h
  by_cases ha : a 0 = decide (i.1 = 1)
  · simp [hiff, ha]
  · simp [hiff, ha]

/-- Two-qubit computational orthonormal basis `{|00⟩, |01⟩, |10⟩, |11⟩}` indexed by `Fin 4`. -/
noncomputable def compBasis2 :
    OrthonormalBasis (Fin 4) ℂ (RegHilbert qubitBasisFam (fun _ : Fin 2 ↦ ())) :=
  (EuclideanSpace.basisFun (Fin 2 → Bool) ℂ).reindex fin4ToBit2.symm

theorem compBasis2_apply (i : Fin 4) (a : Fin 2 → Bool) :
    (compBasis2 i).ofLp a =
      if a 0 = decide (i.1 / 2 = 1) ∧ a 1 = decide (i.1 % 2 = 1) then 1 else 0 := by
  have heq : compBasis2 i = ket (fin4ToBit2 i) := by
    ext x
    simp only [compBasis2, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
      ket_apply, Equiv.symm_symm]
    by_cases hx : x = fin4ToBit2 i
    · subst hx; simp
    · simp [hx]
  rw [heq, ket_apply]
  have hiff : a = fin4ToBit2 i ↔ a 0 = decide (i.1 / 2 = 1) ∧ a 1 = decide (i.1 % 2 = 1) := by
    constructor
    · intro h; rw [h]; simp [fin4ToBit2]
    · rintro ⟨h0, h1⟩; funext j; fin_cases j <;> simp [fin4ToBit2, h0, h1]
  by_cases ha : a 0 = decide (i.1 / 2 = 1) ∧ a 1 = decide (i.1 % 2 = 1)
  · simp [hiff, ha]
  · simp [hiff, ha]

/-- Single-qubit Hadamard orthonormal basis `{|+⟩, |-⟩}` indexed by `Fin 2`. -/
noncomputable def hadamardBasis1 :
    OrthonormalBasis (Fin 2) ℂ (RegHilbert qubitBasisFam (fun _ : Fin 1 ↦ ())) :=
  compBasis1.map (unitaryEquiv Gate.hadamard)

theorem hadamardBasis1_apply (i : Fin 2) (a : Fin 1 → Bool) :
    (hadamardBasis1 i).ofLp a =
      (if a 0 && decide (i.1 = 1) then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp only [hadamardBasis1, OrthonormalBasis.map_apply, unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, Gate.hadamard_apply]
  rw [Finset.sum_eq_single (fin2ToBit1 i)]
  · have h1 : (compBasis1 i).ofLp (fin2ToBit1 i) = 1 := by
      rw [compBasis1_apply]; simp [fin2ToBit1]
    rw [h1, mul_one]
    rfl
  · intro b _ hb
    have h0 : (compBasis1 i).ofLp b = 0 := by
      rw [compBasis1_apply]
      have hne : b 0 ≠ decide (i.1 = 1) := by
        intro heq
        apply hb
        funext j; fin_cases j; exact heq
      simp [hne]
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Single-Qubit Gates and Rotation Matrices (Example 3.1) -/

/-- Single-qubit identity gate `I`. -/
noncomputable def gateI : Gate 1 := 1

/-- Single-qubit Pauli-`X` (NOT) gate, reusing `Cslib.Quantum.Gate.not`. -/
noncomputable def gateX : Gate 1 := Gate.not

/-- Single-qubit Pauli-`Z` gate, reusing `Cslib.Quantum.Gate.pauliZ`. -/
noncomputable def gateZ : Gate 1 := Gate.pauliZ

private lemma sin_sq_add_cos_sq_complex (θ : ℝ) :
    (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq θ

/-- Standard `x`-axis rotation matrix
`R_x(θ) = [[cos(θ/2), -i sin(θ/2)], [-i sin(θ/2), cos(θ/2)]]`. -/
noncomputable def rxStdMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x ↦
    if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)

/-- Standard `x`-axis rotation gate `R_x(θ) ∈ unitaryGroup`. -/
noncomputable def rxStd (θ : ℝ) : Gate 1 :=
  ⟨rxStdMatrix θ, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, rxStdMatrix, Matrix.of_apply]
    have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
        (∑ z : Fin 1 → Bool, f z) = f (fun _ ↦ false) + f (fun _ ↦ true) := fun f ↦ by
      rw [← Equiv.sum_comp fin2ToBit1, Fin.sum_univ_two]
      rfl
    rw [hsum]
    have hy : y = (fun _ ↦ y 0) := by funext j; fin_cases j; rfl
    have hx : x = (fun _ ↦ x 0) := by funext j; fin_cases j; rfl
    have hcs := sin_sq_add_cos_sq_complex (θ / 2)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    cases h0 : y 0 <;> cases h1 : x 0
    · have hyx : y = x := by rw [hy, hx, h0, h1]
      simp only [hyx, ↓reduceIte, Bool.false_eq_true, Complex.star_def, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal]
      linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * hI2
    · have hyx : y ≠ x := fun h ↦ by rw [h, h1] at h0; cases h0
      simp only [hyx, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Complex.star_def,
        map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    · have hyx : y ≠ x := fun h ↦ by rw [h, h1] at h0; cases h0
      simp only [hyx, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Complex.star_def,
        map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    · have hyx : y = x := by rw [hy, hx, h0, h1]
      simp only [hyx, ↓reduceIte, Bool.true_eq_false, Complex.star_def, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal]
      linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * hI2⟩

/-- Standard Deutsch target gate `R̄_x(θ) = i R_x(2θ) = [[i cos θ, sin θ], [sin θ, i cos θ]]`. -/
noncomputable def rxBar (θ : ℝ) : Gate 1 :=
  ⟨Complex.I • (rxStd (2 * θ) : Matrix _ _ ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : Complex.I * star Complex.I = 1 := by simp
    rw [hI, one_smul]
    have hmem := Matrix.mem_unitaryGroup_iff.mp (rxStd (2 * θ)).2
    rwa [Matrix.star_eq_conjTranspose] at hmem⟩

theorem rxBar_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rxBar θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then Complex.I * (Real.cos θ : ℂ) else (Real.sin θ : ℂ) := by
  change Complex.I * rxStdMatrix (2 * θ) y x = _
  simp only [rxStdMatrix, Matrix.of_apply, mul_div_cancel_left₀ θ two_ne_zero]
  split_ifs
  · rfl
  · ring_nf; simp [Complex.I_sq]

/-- Under standard `R_x(θ)`, `R̄_x(π/2) = X` (Example 3.1 (3)). -/
theorem rxBar_pi_div_two : rxBar (Real.pi / 2) = gateX := by
  apply Subtype.ext
  ext y x
  rw [rxBar_apply, gateX, Gate.not_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hiff : y = (fun _ ↦ !x 0) ↔ y 0 ≠ x 0 := by
    constructor
    · intro h; rw [h]; cases x 0 <;> decide
    · intro h; funext j; fin_cases j; cases hy : y 0 <;> cases hx : x 0 <;> simp_all
  by_cases h : y 0 = x 0
  · have hne : y ≠ (fun _ ↦ !x 0) := fun heq ↦ (hiff.mp heq) h
    simp [h, hne]
  · have heq : y = (fun _ ↦ !x 0) := hiff.mpr h
    simp [heq]

/-- Literal matrix printed on line 191 of `main.tex`:
`R_x^{paper}(θ) = [[i cos(θ/2), sin(θ/2)], [sin(θ/2), i cos(θ/2)]] = i R_x(θ)`. -/
noncomputable def rxPaper (θ : ℝ) : Gate 1 :=
  rxBar (θ / 2)

/-- Literal `R̄_x^{paper}(θ) = i R_x^{paper}(2θ)` obtained from lines 190–191 of `main.tex`,
which multiplies by `i` twice and evaluates to `[[-cos θ, i sin θ], [i sin θ, -cos θ]]`. -/
noncomputable def rxBarPaper (θ : ℝ) : Gate 1 :=
  ⟨Complex.I • (rxPaper (2 * θ) : Matrix _ _ ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : Complex.I * star Complex.I = 1 := by simp
    rw [hI, one_smul]
    have hmem := Matrix.mem_unitaryGroup_iff.mp (rxPaper (2 * θ)).2
    rwa [Matrix.star_eq_conjTranspose] at hmem⟩

theorem rxBarPaper_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rxBarPaper θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then -(Real.cos θ : ℂ) else Complex.I * (Real.sin θ : ℂ) := by
  change Complex.I * (rxBar (2 * θ / 2) : Matrix _ _ ℂ) y x = _
  rw [mul_div_cancel_left₀ θ two_ne_zero, rxBar_apply]
  split_ifs
  · ring_nf; simp [Complex.I_sq]
  · rfl

/-- Counterexample to the literal line-191 formula: `R̄_x^{paper}(π/2) = i X ≠ X`. -/
theorem rxBarPaper_pi_div_two_ne_gateX : rxBarPaper (Real.pi / 2) ≠ gateX := by
  intro h
  have hentry := congr_fun (congr_fun (congr_arg Subtype.val h) (fun _ ↦ true)) (fun _ ↦ false)
  rw [rxBarPaper_apply, gateX, Gate.not_apply, Real.sin_pi_div_two] at hentry
  simp only [Bool.true_eq_false, ↓reduceIte, Complex.ofReal_one, mul_one, Bool.not_false] at hentry
  have hI : Complex.I ≠ 1 := by
    intro hc
    have := congr_arg Complex.im hc
    norm_num at this
  exact hI hentry

/-! ### Example 3.1: CNOT, Toffoli, Deutsch, SWAP, and Fredkin Circuits -/

/-- Helper lemma evaluating `denoteQC` of a single-qubit `qif` in `compBasis1`. -/
private lemma denoteQC_qif1_apply {n : ℕ} (q : Fin n)
    (b0 b1 : QubitCircuit n) (hC : (QCircuit.qif (reg1 q) (fun _ ↦ rfl) compBasis1
      (fun i ↦ if i = 0 then b0 else b1)).WellFormed)
    (hsub : (QCircuit.qif (reg1 q) (fun _ ↦ rfl) compBasis1
      (fun i ↦ if i = 0 then b0 else b1)).qv ⊆ Finset.univ)
    (y x : QConfig (qubitTyOf n) qubitBasisFam (Finset.univ : Finset (Fin n))) :
    (denoteQC (qubitTyOf n) qubitBasisFam Finset.univ
        (.qif (reg1 q) (fun _ ↦ rfl) compBasis1 (fun i ↦ if i = 0 then b0 else b1)) hC hsub :
        Matrix _ _ ℂ) y x =
      if y ⟨q, Finset.mem_univ q⟩ = x ⟨q, Finset.mem_univ q⟩ then
        if x ⟨q, Finset.mem_univ q⟩ then
          (denoteQC (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q)) b1
            (by simpa using hC.2 1)
            (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, (by simpa using (hC.1 1).symm)⟩) :
            Matrix _ _ ℂ)
            (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q) (fun _ ↦ rfl)
              (Finset.subset_univ _) y).2
            (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q) (fun _ ↦ rfl)
              (Finset.subset_univ _) x).2
        else
          (denoteQC (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q)) b0
            (by simpa using hC.2 0)
            (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, (by simpa using (hC.1 0).symm)⟩) :
            Matrix _ _ ℂ)
            (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q) (fun _ ↦ rfl)
              (Finset.subset_univ _) y).2
            (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q) (fun _ ↦ rfl)
              (Finset.subset_univ _) x).2
      else 0 := by
  rw [denoteQC_qif_eq_multiplexor, multiplexorUnitary_apply, multiplexorRawMatrix_apply,
    Fin.sum_univ_two]
  simp only [compBasis1_apply, splitConfig_apply_fst, Equiv.cast_refl, Equiv.refl_apply,
    reg1_apply, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, decide_false, decide_true,
    ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
  cases hy : y ⟨q, Finset.mem_univ q⟩ <;> cases hx : x ⟨q, Finset.mem_univ q⟩ <;> simp

/-- Example 3.1 (1): `CNOT[q₁, q₂] := qif[q₁] (|0⟩ → I[q₂] □ |1⟩ → X[q₂]) fiq`. -/
noncomputable def cnotCircuit {n : ℕ} (q₁ q₂ : Fin n) : QubitCircuit n :=
  .qif (reg1 q₁) (fun _ ↦ rfl) compBasis1
    (fun i ↦ if i = 0 then .gate (reg1 q₂) (fun _ ↦ rfl) gateI
      else .gate (reg1 q₂) (fun _ ↦ rfl) gateX)

theorem cnotCircuit_wellFormed {n : ℕ} {q₁ q₂ : Fin n} (hne : q₁ ≠ q₂) :
    (cnotCircuit q₁ q₂).WellFormed := by
  refine ⟨fun i ↦ ?_, fun i ↦ by fin_cases i <;> trivial⟩
  fin_cases i <;>
    simp [Finset.disjoint_left, mem_regFinset, reg1_apply, hne.symm]

/-- Exact action of `CNOT[q₁, q₂]` on computational basis states in `n` qubits:
`⟦CNOT[q₁, q₂]⟧ |x⟩ = |x[q₂ ↦ x(q₂) ⊕ x(q₁)]⟩`. -/
theorem denoteQC_cnotCircuit_apply {n : ℕ} {q₁ q₂ : Fin n} (hne : q₁ ≠ q₂)
    (y x : QConfig (qubitTyOf n) qubitBasisFam (Finset.univ : Finset (Fin n))) :
    (denoteQC (qubitTyOf n) qubitBasisFam Finset.univ (cnotCircuit q₁ q₂)
        (cnotCircuit_wellFormed hne) (Finset.subset_univ _) : Matrix _ _ ℂ) y x =
      if y = Function.update x ⟨q₂, Finset.mem_univ q₂⟩
          (x ⟨q₂, Finset.mem_univ q₂⟩ ^^ x ⟨q₁, Finset.mem_univ q₁⟩) then 1 else 0 := by
  have hwf_raw : (QCircuit.qif (tyOf := qubitTyOf n) (B := qubitBasisFam) (reg1 q₁) (fun _ ↦ rfl)
      compBasis1 (fun i ↦ if i = 0 then .gate (reg1 q₂) (fun _ ↦ rfl) gateI
        else .gate (reg1 q₂) (fun _ ↦ rfl) gateX)).WellFormed := cnotCircuit_wellFormed hne
  change (denoteQC (qubitTyOf n) qubitBasisFam Finset.univ
      (.qif (reg1 q₁) (fun _ ↦ rfl) compBasis1
        (fun i ↦ if i = 0 then .gate (reg1 q₂) (fun _ ↦ rfl) gateI
          else .gate (reg1 q₂) (fun _ ↦ rfl) gateX)) hwf_raw (Finset.subset_univ _) :
      Matrix _ _ ℂ) y x = _
  rw [denoteQC_qif1_apply]
  have hsub2 : regFinset (reg1 q₂) ⊆ Finset.univ \ regFinset (reg1 q₁) := by
    intro z hz
    simp only [mem_regFinset, reg1_apply, exists_const] at hz
    subst hz
    simp [Finset.mem_sdiff, mem_regFinset, hne]
  have hgateI :
      (denoteQC (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
          (.gate (reg1 q₂) (fun _ ↦ rfl) gateI)
          (show (QCircuit.gate (tyOf := qubitTyOf n) (B := qubitBasisFam)
            (reg1 q₂) (fun _ ↦ rfl) gateI).WellFormed from trivial)
          (show (QCircuit.gate (tyOf := qubitTyOf n) (B := qubitBasisFam)
            (reg1 q₂) (fun _ ↦ rfl) gateI).qv ⊆ _ from hsub2)).val =
        (1 : Matrix _ _ ℂ) := by
    rw [denoteQC_gate]
    have h1 : gateI = 1 := rfl
    rw [h1, liftUnitary_one]; rfl
  have hrest_eq :
      y ⟨q₁, Finset.mem_univ q₁⟩ = x ⟨q₁, Finset.mem_univ q₁⟩ →
      ((splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q₁) (fun _ ↦ rfl)
        (Finset.subset_univ _) y).2 =
      (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q₁) (fun _ ↦ rfl)
        (Finset.subset_univ _) x).2 ↔ y = x) := by
    intro hq1
    constructor
    · intro h
      funext ⟨j, hj⟩
      by_cases hj1 : j = q₁
      · subst hj1; exact hq1
      · have hmem : j ∈ Finset.univ \ regFinset (reg1 q₁) := by
          simp [Finset.mem_sdiff, mem_regFinset, Ne.symm hj1]
        have := congr_fun h ⟨j, hmem⟩
        simpa only [splitConfig_apply_snd] using this
    · intro h; subst h; rfl
  by_cases hq1 : y ⟨q₁, Finset.mem_univ q₁⟩ = x ⟨q₁, Finset.mem_univ q₁⟩
  · simp only [hq1, ↓reduceIte]
    cases hx1 : x ⟨q₁, Finset.mem_univ q₁⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Function.update_eq_self]
      rw [hgateI, Matrix.one_apply]
      have heq := hrest_eq hq1
      by_cases hyx : y = x
      · simp [hyx]
      · simp [heq, hyx]
    · simp only [↓reduceIte, Bool.xor_true]
      have hgateX :
          denoteQC (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
              (.gate (reg1 q₂) (fun _ ↦ rfl) gateX) (hwf_raw.2 1)
              (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, (hwf_raw.1 1).symm⟩) =
            liftUnitary (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
              (reg1 q₂) (fun _ ↦ rfl) hsub2 gateX :=
        denoteQC_gate (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
          (reg1 q₂) (fun _ ↦ rfl) gateX (hwf_raw.2 1) _
      rw [hgateX, liftUnitary_apply, gateX, Gate.not_apply]
      have hupd_iff :
          (splitConfig (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
              (reg1 q₂) (fun _ ↦ rfl) hsub2
              (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q₁) (fun _ ↦ rfl)
                (Finset.subset_univ _) y).2).2 =
            (splitConfig (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
              (reg1 q₂) (fun _ ↦ rfl) hsub2
              (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q₁) (fun _ ↦ rfl)
                (Finset.subset_univ _) x).2).2 ∧
          (splitConfig (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
              (reg1 q₂) (fun _ ↦ rfl) hsub2
              (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q₁) (fun _ ↦ rfl)
                (Finset.subset_univ _) y).2).1 =
            (fun _ ↦ !(splitConfig (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
              (reg1 q₂) (fun _ ↦ rfl) hsub2
              (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q₁) (fun _ ↦ rfl)
                (Finset.subset_univ _) x).2).1 0) ↔
          y = Function.update x ⟨q₂, Finset.mem_univ q₂⟩ (!x ⟨q₂, Finset.mem_univ q₂⟩) := by
        constructor
        · rintro ⟨hother, h2⟩
          funext ⟨j, hj⟩
          by_cases hj2 : j = q₂
          · subst hj2
            have h2' := congr_fun h2 0
            simp only [splitConfig_apply_fst, splitConfig_apply_snd, Equiv.cast_refl,
              Equiv.refl_apply, reg1_apply] at h2'
            simpa [Function.update] using h2'
          · by_cases hj1 : j = q₁
            · subst hj1
              have hne' : (⟨j, hj⟩ : ↑(Finset.univ : Finset (Fin n))) ≠
                  ⟨q₂, Finset.mem_univ q₂⟩ := fun hc ↦ hne (congr_arg Subtype.val hc)
              simp [Function.update, hne', hq1]
            · have hmem : j ∈ (Finset.univ \ regFinset (reg1 q₁)) \ regFinset (reg1 q₂) := by
                simp [Finset.mem_sdiff, mem_regFinset, Ne.symm hj1, Ne.symm hj2]
              have hq := congr_fun hother ⟨j, hmem⟩
              simp only [splitConfig_apply_snd] at hq
              have hne' : (⟨j, hj⟩ : ↑(Finset.univ : Finset (Fin n))) ≠
                  ⟨q₂, Finset.mem_univ q₂⟩ := fun hc ↦ hj2 (congr_arg Subtype.val hc)
              simpa [Function.update, hne'] using hq
        · intro hy
          subst hy
          refine ⟨?_, ?_⟩
          · funext ⟨j, hj⟩
            have hj2 : j ≠ q₂ := by
              intro h; subst h
              have := (Finset.mem_sdiff.mp hj).2
              simp [mem_regFinset] at this
            have hne' : (⟨j, Finset.mem_univ j⟩ : ↑(Finset.univ : Finset (Fin n))) ≠
                ⟨q₂, Finset.mem_univ q₂⟩ := fun hc ↦ hj2 (congr_arg Subtype.val hc)
            simp [splitConfig_apply_snd, Function.update, hne']
          · funext i
            simp [splitConfig_apply_fst, splitConfig_apply_snd, Function.update]
      by_cases hupd :
          y = Function.update x ⟨q₂, Finset.mem_univ q₂⟩ (!x ⟨q₂, Finset.mem_univ q₂⟩)
      · rcases hupd_iff.mpr hupd with ⟨h1, h2⟩
        rw [h1, h2]
        simp [hupd]
      · simp only [hupd, ↓reduceIte]
        by_cases h1 :
            (splitConfig (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
                (reg1 q₂) (fun _ ↦ rfl) hsub2
                (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q₁) (fun _ ↦ rfl)
                  (Finset.subset_univ _) y).2).2 =
              (splitConfig (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
                (reg1 q₂) (fun _ ↦ rfl) hsub2
                (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q₁) (fun _ ↦ rfl)
                  (Finset.subset_univ _) x).2).2
        · have h2 : ¬((splitConfig (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
                (reg1 q₂) (fun _ ↦ rfl) hsub2
                (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q₁) (fun _ ↦ rfl)
                  (Finset.subset_univ _) y).2).1 =
              fun _ ↦ !(splitConfig (qubitTyOf n) qubitBasisFam (Finset.univ \ regFinset (reg1 q₁))
                (reg1 q₂) (fun _ ↦ rfl) hsub2
                (splitConfig (qubitTyOf n) qubitBasisFam Finset.univ (reg1 q₁) (fun _ ↦ rfl)
                  (Finset.subset_univ _) x).2).1 0) :=
            fun h2 ↦ hupd (hupd_iff.mp ⟨h1, h2⟩)
          simp [h1, h2]
        · simp [h1]
  · simp only [hq1, ↓reduceIte]
    have hne_upd : y ≠ Function.update x ⟨q₂, Finset.mem_univ q₂⟩
        (x ⟨q₂, Finset.mem_univ q₂⟩ ^^ x ⟨q₁, Finset.mem_univ q₁⟩) := by
      intro hy
      have hval := congr_fun hy ⟨q₁, Finset.mem_univ q₁⟩
      have h12 : (⟨q₁, Finset.mem_univ q₁⟩ : ↑(Finset.univ : Finset (Fin n))) ≠
          ⟨q₂, Finset.mem_univ q₂⟩ := fun hc ↦ hne (congr_arg Subtype.val hc)
      simp only [Function.update, h12, ↓reduceDIte] at hval
      exact hq1 hval
    simp [hne_upd]

/-- Example 3.1 (1): `CNOT[0, 1]` on 2 qubits agrees exactly with `Cslib.Quantum.Gate.cnot`. -/
theorem denoteQC_cnotCircuit_eq_cnot (y x : Fin 2 → Bool) :
    (denoteQC (qubitTyOf 2) qubitBasisFam Finset.univ (cnotCircuit (0 : Fin 2) 1)
        (cnotCircuit_wellFormed (by decide)) (Finset.subset_univ _) : Matrix _ _ ℂ)
        ((univConfigEquiv 2).symm y) ((univConfigEquiv 2).symm x) =
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x := by
  rw [denoteQC_cnotCircuit_apply (by decide), Gate.cnot_apply]
  have hiff :
      (univConfigEquiv 2).symm y =
        Function.update ((univConfigEquiv 2).symm x) ⟨1, Finset.mem_univ 1⟩
          ((univConfigEquiv 2).symm x ⟨1, Finset.mem_univ 1⟩ ^^
            (univConfigEquiv 2).symm x ⟨0, Finset.mem_univ 0⟩) ↔
      y = Function.update x 1 (x 1 ^^ x 0) := by
    constructor
    · intro h
      funext i
      have := congr_fun h ⟨i, Finset.mem_univ i⟩
      fin_cases i <;> simpa [univConfigEquiv, Function.update] using this
    · intro h
      funext ⟨i, _⟩
      have := congr_fun h i
      fin_cases i <;> simpa [univConfigEquiv, Function.update] using this
  by_cases h : y = Function.update x 1 (x 1 ^^ x 0)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]

/-- Generic 2-control / 1-target quantum case circuit on `Fin 3` applying `I` on
`|00⟩, |01⟩, |10⟩` and `U` on `|11⟩`. -/
noncomputable def ctrl2Circuit (U : Gate 1) : QubitCircuit 3 :=
  .qif (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)) (fun _ ↦ rfl) compBasis2
    (fun i ↦ if i = 3 then .gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) U
      else .gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI)

theorem ctrl2Circuit_wellFormed (U : Gate 1) : (ctrl2Circuit U).WellFormed := by
  refine ⟨fun i ↦ ?_, fun i ↦ by fin_cases i <;> trivial⟩
  have hdisj : Disjoint (regFinset (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)))
      (regFinset (reg1 (2 : Fin 3))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [mem_regFinset, reg1_apply, exists_const] at hz2
    subst hz2
    rcases (mem_regFinset _ _).mp hz1 with ⟨j, hj⟩
    fin_cases j <;> simp at hj
  fin_cases i <;> exact hdisj

/-- Example 3.1 (2): `Toffoli[q₁, q₂, q₃]`. -/
noncomputable def toffoliCircuit : QubitCircuit 3 :=
  ctrl2Circuit gateX

theorem toffoliCircuit_wellFormed : toffoliCircuit.WellFormed :=
  ctrl2Circuit_wellFormed gateX

/-- Example 3.1 (3): `Deutsch(θ)[q₁, q₂, q₃]` with standard `R̄_x(θ) = i R_x(2θ)`. -/
noncomputable def deutschCircuit (θ : ℝ) : QubitCircuit 3 :=
  ctrl2Circuit (rxBar θ)

theorem deutschCircuit_wellFormed (θ : ℝ) : (deutschCircuit θ).WellFormed :=
  ctrl2Circuit_wellFormed (rxBar θ)

/-- Literal `Deutsch^{paper}(θ)[q₁, q₂, q₃]` using the line-191 matrix `R_x^{paper}` from
`main.tex`. -/
noncomputable def deutschPaperCircuit (θ : ℝ) : QubitCircuit 3 :=
  ctrl2Circuit (rxBarPaper θ)

theorem deutschPaperCircuit_wellFormed (θ : ℝ) : (deutschPaperCircuit θ).WellFormed :=
  ctrl2Circuit_wellFormed (rxBarPaper θ)

/-- Matrix entries of `ctrl2Circuit U` on 3 qubits. -/
theorem denoteQC_ctrl2Circuit_apply (U : Gate 1) (y x : Fin 3 → Bool) :
    (denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ (ctrl2Circuit U)
        (ctrl2Circuit_wellFormed U) (Finset.subset_univ _) : Matrix _ _ ℂ)
        ((univConfigEquiv 3).symm y) ((univConfigEquiv 3).symm x) =
      if y 0 = x 0 ∧ y 1 = x 1 then
        if x 0 && x 1 then U.val (fun _ ↦ y 2) (fun _ ↦ x 2)
        else if y 2 = x 2 then 1 else 0
      else 0 := by
  have hsub2 : regFinset (reg1 (2 : Fin 3)) ⊆
      Finset.univ \ regFinset (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)) := by
    intro z hz
    simp only [mem_regFinset, reg1_apply, exists_const] at hz
    subst hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, mem_regFinset, true_and, not_exists]
    intro i; fin_cases i <;> decide
  have hwf_raw : (QCircuit.qif (tyOf := qubitTyOf 3) (B := qubitBasisFam)
      (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)) (fun _ ↦ rfl) compBasis2
      (fun i ↦ if i = 3 then .gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) U
        else .gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI)).WellFormed :=
    ctrl2Circuit_wellFormed U
  change (denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ
      (.qif (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)) (fun _ ↦ rfl) compBasis2
        (fun i ↦ if i = 3 then .gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) U
          else .gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI)) hwf_raw (Finset.subset_univ _) :
      Matrix _ _ ℂ) ((univConfigEquiv 3).symm y) ((univConfigEquiv 3).symm x) = _
  rw [denoteQC_qif_eq_multiplexor, multiplexorUnitary_apply,
    multiplexorRawMatrix_apply, Fin.sum_univ_four]
  simp only [compBasis2_apply, splitConfig_apply_fst, Equiv.cast_refl, Equiv.refl_apply,
    reg2_apply_zero, reg2_apply_one, univConfigEquiv, Equiv.coe_fn_symm_mk]
  have hgateU : ∀ (G : Gate 1)
      (a b : QConfig (qubitTyOf 3) qubitBasisFam (Finset.univ : Finset (Fin 3)))
      (hGwf : (QCircuit.gate (tyOf := qubitTyOf 3) (B := qubitBasisFam)
        (reg1 (2 : Fin 3)) (fun _ ↦ rfl) G).WellFormed)
      (hGsub : (QCircuit.gate (tyOf := qubitTyOf 3) (B := qubitBasisFam)
        (reg1 (2 : Fin 3)) (fun _ ↦ rfl) G).qv ⊆
        Finset.univ \ regFinset (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide))),
      (denoteQC (qubitTyOf 3) qubitBasisFam
          (Finset.univ \ regFinset (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)))
          (.gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) G) hGwf hGsub).val
        (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ
          (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)) (fun _ ↦ rfl)
          (Finset.subset_univ _) a).2
        (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ
          (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)) (fun _ ↦ rfl)
          (Finset.subset_univ _) b).2 =
        G.val (fun _ ↦ a ⟨2, Finset.mem_univ 2⟩) (fun _ ↦ b ⟨2, Finset.mem_univ 2⟩) := by
    intro G a b hGwf hGsub
    rw [denoteQC_gate, liftUnitary_apply]
    have hempty :
        (splitConfig (qubitTyOf 3) qubitBasisFam
            (Finset.univ \ regFinset (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)))
            (reg1 (2 : Fin 3)) (fun _ ↦ rfl) hsub2
            (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ
              (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)) (fun _ ↦ rfl)
              (Finset.subset_univ _) a).2).2 =
          (splitConfig (qubitTyOf 3) qubitBasisFam
            (Finset.univ \ regFinset (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)))
            (reg1 (2 : Fin 3)) (fun _ ↦ rfl) hsub2
            (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ
              (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)) (fun _ ↦ rfl)
              (Finset.subset_univ _) b).2).2 := by
      funext ⟨j, hj⟩
      exfalso
      have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
      have h2 := (Finset.mem_sdiff.mp hj).2
      fin_cases j
      · exact h1 ((mem_regFinset _ _).mpr ⟨0, rfl⟩)
      · exact h1 ((mem_regFinset _ _).mpr ⟨1, rfl⟩)
      · exact h2 ((mem_regFinset _ _).mpr ⟨0, rfl⟩)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hempty).elim)]
    have ha : (splitConfig (qubitTyOf 3) qubitBasisFam _ (reg1 (2 : Fin 3)) (fun _ ↦ rfl) hsub2
        (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ
          (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)) (fun _ ↦ rfl)
          (Finset.subset_univ _) a).2).1 = fun _ ↦ a ⟨2, Finset.mem_univ 2⟩ := by
      funext j; simp [splitConfig_apply_fst, splitConfig_apply_snd]
    have hb : (splitConfig (qubitTyOf 3) qubitBasisFam _ (reg1 (2 : Fin 3)) (fun _ ↦ rfl) hsub2
        (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ
          (reg2 (q₁ := (0 : Fin 3)) (q₂ := 1) (by decide)) (fun _ ↦ rfl)
          (Finset.subset_univ _) b).2).1 = fun _ ↦ b ⟨2, Finset.mem_univ 2⟩ := by
      funext j; simp [splitConfig_apply_fst, splitConfig_apply_snd]
    rw [ha, hb]
  have hI_val : gateI.val (fun _ ↦ y 2) (fun _ ↦ x 2) =
      if y 2 = x 2 then 1 else 0 := by
    change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 2) (fun _ ↦ x 2) = _
    rw [Matrix.one_apply]
    have hiff : (fun _ : Fin 1 ↦ y 2) = (fun _ : Fin 1 ↦ x 2) ↔ y 2 = x 2 :=
      ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun _ ↦ h⟩
    by_cases h2 : y 2 = x 2 <;> simp [hiff, h2]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [hgateU, hI_val]

/-- Example 3.1 (2): `Toffoli[0, 1, 2]` agrees exactly with `Cslib.Quantum.Gate.toffoli`. -/
theorem denoteQC_toffoliCircuit_eq_toffoli (y x : Fin 3 → Bool) :
    (denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ toffoliCircuit
        toffoliCircuit_wellFormed (Finset.subset_univ _) : Matrix _ _ ℂ)
        ((univConfigEquiv 3).symm y) ((univConfigEquiv 3).symm x) =
      (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x := by
  change (denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ (ctrl2Circuit gateX)
      (ctrl2Circuit_wellFormed gateX) (Finset.subset_univ _)).val
      ((univConfigEquiv 3).symm y) ((univConfigEquiv 3).symm x) = _
  rw [denoteQC_ctrl2Circuit_apply]
  have htof : (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := by
    unfold Gate.toffoli Gate.ofInvolutive
    rw [Gate.ofPerm_apply]
    rfl
  rw [htof]
  have hiff :
      y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) ↔
        y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = (x 2 ^^ (x 0 && x 1)) := by
    constructor
    · intro h; subst h; simp [Function.update]
    · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [Function.update, h0, h1, h2]
  have hX : gateX.val (fun _ ↦ y 2) (fun _ ↦ x 2) = if y 2 = !x 2 then 1 else 0 := by
    change (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 2) (fun _ ↦ x 2) = _
    rw [Gate.not_apply]
    have hnot : (fun _ : Fin 1 ↦ y 2) = (fun _ : Fin 1 ↦ !x 2) ↔ y 2 = !x 2 :=
      ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun _ ↦ h⟩
    by_cases h2 : y 2 = !x 2 <;> simp [hnot, h2]
  rw [hX]
  simp only [hiff]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    cases hy2 : y 2 <;> cases hx2 : x 2 <;>
    simp

/-- Example 3.1 (3): under standard `R_x(θ)`, `Deutsch(π/2) = Toffoli`. -/
theorem deutschCircuit_pi_div_two_eq_toffoli :
    denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ (deutschCircuit (Real.pi / 2))
        (deutschCircuit_wellFormed (Real.pi / 2)) (Finset.subset_univ _) =
      denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ toffoliCircuit
        toffoliCircuit_wellFormed (Finset.subset_univ _) := by
  apply Subtype.ext
  ext y x
  have hy : y = (univConfigEquiv 3).symm (univConfigEquiv 3 y) :=
    ((univConfigEquiv 3).symm_apply_apply y).symm
  have hx : x = (univConfigEquiv 3).symm (univConfigEquiv 3 x) :=
    ((univConfigEquiv 3).symm_apply_apply x).symm
  rw [hy, hx]
  change (denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ (ctrl2Circuit (rxBar (Real.pi / 2)))
      (ctrl2Circuit_wellFormed _) (Finset.subset_univ _)).val _ _ =
    (denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ (ctrl2Circuit gateX)
      (ctrl2Circuit_wellFormed _) (Finset.subset_univ _)).val _ _
  rw [denoteQC_ctrl2Circuit_apply, denoteQC_ctrl2Circuit_apply, rxBar_pi_div_two]

/-- Counterexample to literal Example 3.1 (3) (`main.tex:191,204`): with the literal line-191
matrix `R_x^{paper}(θ)`, `Deutsch^{paper}(π/2) ≠ Toffoli` (at `|110⟩`, it produces `i|111⟩`). -/
theorem deutschPaperCircuit_pi_div_two_ne_toffoli :
    denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ (deutschPaperCircuit (Real.pi / 2))
        (deutschPaperCircuit_wellFormed (Real.pi / 2)) (Finset.subset_univ _) ≠
      denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ toffoliCircuit
        toffoliCircuit_wellFormed (Finset.subset_univ _) := by
  intro h
  let x : Fin 3 → Bool := fun i ↦ if i = 2 then false else true
  let y : Fin 3 → Bool := fun _ ↦ true
  have hentry := congr_fun (congr_fun (congr_arg Subtype.val h)
    ((univConfigEquiv 3).symm y)) ((univConfigEquiv 3).symm x)
  change (denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ
      (ctrl2Circuit (rxBarPaper (Real.pi / 2))) (ctrl2Circuit_wellFormed _)
      (Finset.subset_univ _)).val _ _ =
    (denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ (ctrl2Circuit gateX)
      (ctrl2Circuit_wellFormed _) (Finset.subset_univ _)).val _ _ at hentry
  rw [denoteQC_ctrl2Circuit_apply, denoteQC_ctrl2Circuit_apply] at hentry
  have hL : (rxBarPaper (Real.pi / 2)).val (fun _ ↦ y 2) (fun _ ↦ x 2) = Complex.I := by
    have heq := rxBarPaper_apply (Real.pi / 2) (fun _ ↦ y 2) (fun _ ↦ x 2)
    simpa [x, y, Real.sin_pi_div_two] using heq
  have hR : gateX.val (fun _ ↦ y 2) (fun _ ↦ x 2) = 1 := by
    have heq := Gate.not_apply (fun _ ↦ y 2) (fun _ ↦ x 2)
    simpa [gateX, x, y] using heq
  rw [hL, hR] at hentry
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [x, y, h02, h12, ↓reduceIte, and_self, Bool.and_self] at hentry
  have hI : Complex.I ≠ 1 := by
    intro hc; have := congr_arg Complex.im hc; norm_num at this
  exact hI hentry

/-- Example 3.1 (4): `SWAP[q₁, q₂] := CNOT[q₁, q₂]; CNOT[q₂, q₁]; CNOT[q₁, q₂]`. -/
noncomputable def swapCircuit {n : ℕ} (q₁ q₂ : Fin n) : QubitCircuit n :=
  .seq (.seq (cnotCircuit q₁ q₂) (cnotCircuit q₂ q₁)) (cnotCircuit q₁ q₂)

theorem swapCircuit_wellFormed {n : ℕ} {q₁ q₂ : Fin n} (hne : q₁ ≠ q₂) :
    (swapCircuit q₁ q₂).WellFormed :=
  ⟨⟨cnotCircuit_wellFormed hne, cnotCircuit_wellFormed hne.symm⟩, cnotCircuit_wellFormed hne⟩

/-- Example 3.1 (4): `SWAP[q₁, q₂]` swaps the basis states of qubits `q₁` and `q₂`. -/
theorem denoteQC_swapCircuit_apply {n : ℕ} {q₁ q₂ : Fin n} (hne : q₁ ≠ q₂)
    (y x : QConfig (qubitTyOf n) qubitBasisFam (Finset.univ : Finset (Fin n))) :
    (denoteQC (qubitTyOf n) qubitBasisFam Finset.univ (swapCircuit q₁ q₂)
        (swapCircuit_wellFormed hne) (Finset.subset_univ _) : Matrix _ _ ℂ) y x =
      if y = Function.update (Function.update x ⟨q₁, Finset.mem_univ q₁⟩
          (x ⟨q₂, Finset.mem_univ q₂⟩)) ⟨q₂, Finset.mem_univ q₂⟩
          (x ⟨q₁, Finset.mem_univ q₁⟩) then 1 else 0 := by
  let x1 := Function.update x ⟨q₂, Finset.mem_univ q₂⟩
    (x ⟨q₂, Finset.mem_univ q₂⟩ ^^ x ⟨q₁, Finset.mem_univ q₁⟩)
  let x2 := Function.update x1 ⟨q₁, Finset.mem_univ q₁⟩
    (x1 ⟨q₁, Finset.mem_univ q₁⟩ ^^ x1 ⟨q₂, Finset.mem_univ q₂⟩)
  let x3 := Function.update x2 ⟨q₂, Finset.mem_univ q₂⟩
    (x2 ⟨q₂, Finset.mem_univ q₂⟩ ^^ x2 ⟨q₁, Finset.mem_univ q₁⟩)
  have hx3 : x3 = Function.update (Function.update x ⟨q₁, Finset.mem_univ q₁⟩
      (x ⟨q₂, Finset.mem_univ q₂⟩)) ⟨q₂, Finset.mem_univ q₂⟩ (x ⟨q₁, Finset.mem_univ q₁⟩) := by
    funext ⟨j, hj⟩
    have h12 : (⟨q₁, Finset.mem_univ q₁⟩ : ↑(Finset.univ : Finset (Fin n))) ≠
        ⟨q₂, Finset.mem_univ q₂⟩ := fun hc ↦ hne (congr_arg Subtype.val hc)
    by_cases hj2 : j = q₂
    · subst hj2
      simp only [x3, x2, x1, Function.update, ↓reduceDIte, h12, h12.symm]
      cases x ⟨q₁, Finset.mem_univ q₁⟩ <;> cases x ⟨j, Finset.mem_univ j⟩ <;> rfl
    · by_cases hj1 : j = q₁
      · subst hj1
        simp only [x3, x2, x1, Function.update, ↓reduceDIte, h12, h12.symm]
        cases x ⟨j, Finset.mem_univ j⟩ <;> cases x ⟨q₂, Finset.mem_univ q₂⟩ <;> rfl
      · have hj1' : (⟨j, hj⟩ : ↑(Finset.univ : Finset (Fin n))) ≠ ⟨q₁, Finset.mem_univ q₁⟩ :=
          fun hc ↦ hj1 (congr_arg Subtype.val hc)
        have hj2' : (⟨j, hj⟩ : ↑(Finset.univ : Finset (Fin n))) ≠ ⟨q₂, Finset.mem_univ q₂⟩ :=
          fun hc ↦ hj2 (congr_arg Subtype.val hc)
        simp [x3, x2, x1, Function.update, hj1', hj2']
  rw [← hx3]
  have hmul :
      denoteQC (qubitTyOf n) qubitBasisFam Finset.univ (swapCircuit q₁ q₂)
          (swapCircuit_wellFormed hne) (Finset.subset_univ _) =
        denoteQC (qubitTyOf n) qubitBasisFam Finset.univ (cnotCircuit q₁ q₂)
            (cnotCircuit_wellFormed hne) (Finset.subset_univ _) *
          (denoteQC (qubitTyOf n) qubitBasisFam Finset.univ (cnotCircuit q₂ q₁)
              (cnotCircuit_wellFormed hne.symm) (Finset.subset_univ _) *
            denoteQC (qubitTyOf n) qubitBasisFam Finset.univ (cnotCircuit q₁ q₂)
              (cnotCircuit_wellFormed hne) (Finset.subset_univ _)) := by
    have hwf_raw :
        (QCircuit.seq (.seq (cnotCircuit q₁ q₂) (cnotCircuit q₂ q₁))
          (cnotCircuit q₁ q₂)).WellFormed := swapCircuit_wellFormed hne
    change denoteQC (qubitTyOf n) qubitBasisFam Finset.univ
        (.seq (.seq (cnotCircuit q₁ q₂) (cnotCircuit q₂ q₁)) (cnotCircuit q₁ q₂))
        hwf_raw (Finset.subset_univ _) = _
    rw [denoteQC_seq, denoteQC_seq]
  rw [hmul, Submonoid.coe_mul, Submonoid.coe_mul]
  simp only [Matrix.mul_apply]
  have h12 := fun a b ↦ denoteQC_cnotCircuit_apply hne a b
  have h21 := fun a b ↦ denoteQC_cnotCircuit_apply hne.symm a b
  simp_rw [h12, h21]
  rw [Finset.sum_eq_single x2]
  · rw [Finset.sum_eq_single x1]
    · simp [x1, x2, x3]
    · intro w _ hw
      have hw' : w ≠ Function.update x ⟨q₂, Finset.mem_univ q₂⟩
          (x ⟨q₂, Finset.mem_univ q₂⟩ ^^ x ⟨q₁, Finset.mem_univ q₁⟩) := hw
      simp [hw']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz
    have hinner :
        (∑ w : QConfig (qubitTyOf n) qubitBasisFam Finset.univ,
          (if z = Function.update w ⟨q₁, Finset.mem_univ q₁⟩
              (w ⟨q₁, Finset.mem_univ q₁⟩ ^^ w ⟨q₂, Finset.mem_univ q₂⟩) then (1 : ℂ) else 0) *
          (if w = x1 then 1 else 0)) = 0 := by
      rw [Finset.sum_eq_single x1]
      · simp [x2, hz]
      · intro w _ hw; simp [hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hinner, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Example 3.1 (4):
`Fredkin[q₁, q₂, q₃] := qif[q₁] (|0⟩ → I[q₂]; I[q₃] □ |1⟩ → SWAP[q₂, q₃]) fiq`. -/
noncomputable def fredkinCircuit : QubitCircuit 3 :=
  .qif (reg1 (0 : Fin 3)) (fun _ ↦ rfl) compBasis1
    (fun i ↦ if i = 0 then
        .seq (.gate (reg1 (1 : Fin 3)) (fun _ ↦ rfl) gateI)
          (.gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI)
      else swapCircuit (1 : Fin 3) 2)

theorem fredkinCircuit_wellFormed : fredkinCircuit.WellFormed := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [mem_regFinset, reg1_apply, exists_const] at hz1
      subst hz1
      simp [mem_regFinset, reg1_apply] at hz2
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [mem_regFinset, reg1_apply, exists_const] at hz1
      subst hz1
      simp [swapCircuit, cnotCircuit, mem_regFinset, reg1_apply] at hz2
  · fin_cases i
    · exact ⟨trivial, trivial⟩
    · exact swapCircuit_wellFormed (by decide)

/-- Example 3.1 (4): `Fredkin[0, 1, 2]` leaves `|0, a, b⟩` fixed and swaps
`|1, a, b⟩ ↦ |1, b, a⟩`. -/
theorem denoteQC_fredkinCircuit_apply (y x : Fin 3 → Bool) :
    (denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ fredkinCircuit
        fredkinCircuit_wellFormed (Finset.subset_univ _) : Matrix _ _ ℂ)
        ((univConfigEquiv 3).symm y) ((univConfigEquiv 3).symm x) =
      if y 0 = x 0 ∧ (if x 0 then y 1 = x 2 ∧ y 2 = x 1 else y 1 = x 1 ∧ y 2 = x 2) then 1
      else 0 := by
  have hwf_raw : (QCircuit.qif (tyOf := qubitTyOf 3) (B := qubitBasisFam)
      (reg1 (0 : Fin 3)) (fun _ ↦ rfl) compBasis1
      (fun i ↦ if i = 0 then
          .seq (.gate (reg1 (1 : Fin 3)) (fun _ ↦ rfl) gateI)
            (.gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI)
        else swapCircuit (1 : Fin 3) 2)).WellFormed := fredkinCircuit_wellFormed
  change (denoteQC (qubitTyOf 3) qubitBasisFam Finset.univ
      (.qif (reg1 (0 : Fin 3)) (fun _ ↦ rfl) compBasis1
        (fun i ↦ if i = 0 then
            .seq (.gate (reg1 (1 : Fin 3)) (fun _ ↦ rfl) gateI)
              (.gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI)
          else swapCircuit (1 : Fin 3) 2)) hwf_raw (Finset.subset_univ _) : Matrix _ _ ℂ)
      ((univConfigEquiv 3).symm y) ((univConfigEquiv 3).symm x) = _
  rw [denoteQC_qif1_apply]
  have h0sub : Finset.univ \ regFinset (reg1 (0 : Fin 3)) ⊆ (Finset.univ : Finset (Fin 3)) :=
    Finset.subset_univ _
  have hsub1_0 : regFinset (reg1 (1 : Fin 3)) ⊆ Finset.univ \ regFinset (reg1 (0 : Fin 3)) := by
    intro z hz
    simp only [mem_regFinset, reg1_apply, exists_const] at hz
    subst hz; simp [Finset.mem_sdiff, mem_regFinset]
  have hsub2_0 : regFinset (reg1 (2 : Fin 3)) ⊆ Finset.univ \ regFinset (reg1 (0 : Fin 3)) := by
    intro z hz
    simp only [mem_regFinset, reg1_apply, exists_const] at hz
    subst hz; simp [Finset.mem_sdiff, mem_regFinset]
  have hbranch0 :
      denoteQC (qubitTyOf 3) qubitBasisFam (Finset.univ \ regFinset (reg1 (0 : Fin 3)))
        (.seq (.gate (reg1 (1 : Fin 3)) (fun _ ↦ rfl) gateI)
          (.gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI))
        ⟨show (QCircuit.gate (tyOf := qubitTyOf 3) (B := qubitBasisFam)
            (reg1 (1 : Fin 3)) (fun _ ↦ rfl) gateI).WellFormed from trivial,
         show (QCircuit.gate (tyOf := qubitTyOf 3) (B := qubitBasisFam)
            (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI).WellFormed from trivial⟩
        (Finset.union_subset hsub1_0 hsub2_0) = 1 := by
    have hwf0 : (QCircuit.seq (tyOf := qubitTyOf 3) (B := qubitBasisFam)
        (.gate (reg1 (1 : Fin 3)) (fun _ ↦ rfl) gateI)
        (.gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI)).WellFormed := ⟨trivial, trivial⟩
    have hsub0 : (QCircuit.seq (tyOf := qubitTyOf 3) (B := qubitBasisFam)
        (.gate (reg1 (1 : Fin 3)) (fun _ ↦ rfl) gateI)
        (.gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI)).qv ⊆
        Finset.univ \ regFinset (reg1 (0 : Fin 3)) := Finset.union_subset hsub1_0 hsub2_0
    have hmul :
        denoteQC (qubitTyOf 3) qubitBasisFam (Finset.univ \ regFinset (reg1 (0 : Fin 3)))
          (.seq (.gate (reg1 (1 : Fin 3)) (fun _ ↦ rfl) gateI)
            (.gate (reg1 (2 : Fin 3)) (fun _ ↦ rfl) gateI)) hwf0 hsub0 =
        liftUnitary (qubitTyOf 3) qubitBasisFam (Finset.univ \ regFinset (reg1 (0 : Fin 3)))
          (reg1 (2 : Fin 3)) (fun _ ↦ rfl) hsub2_0 gateI *
        liftUnitary (qubitTyOf 3) qubitBasisFam (Finset.univ \ regFinset (reg1 (0 : Fin 3)))
          (reg1 (1 : Fin 3)) (fun _ ↦ rfl) hsub1_0 gateI := by
      rw [denoteQC_seq, denoteQC_gate, denoteQC_gate]
    rw [hmul]
    have h1 : gateI = 1 := rfl
    rw [h1, liftUnitary_one, liftUnitary_one, mul_one]
  have hbranch1_lift := denoteQC_eq_liftSubUnitary (qubitTyOf 3) qubitBasisFam
    (swapCircuit (1 : Fin 3) 2) Finset.univ (Finset.univ \ regFinset (reg1 (0 : Fin 3)))
    (swapCircuit_wellFormed (by decide))
    (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,
      (by simpa [fredkinCircuit] using (fredkinCircuit_wellFormed.1 1).symm)⟩)
    h0sub
  have hbranch1_apply : ∀ a b : Fin 3 → Bool, a 0 = b 0 →
      (denoteQC (qubitTyOf 3) qubitBasisFam (Finset.univ \ regFinset (reg1 (0 : Fin 3)))
          (swapCircuit (1 : Fin 3) 2) (swapCircuit_wellFormed (by decide))
          (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,
            (by simpa [fredkinCircuit] using (fredkinCircuit_wellFormed.1 1).symm)⟩) :
          Matrix _ _ ℂ)
        (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ (reg1 (0 : Fin 3)) (fun _ ↦ rfl)
          (Finset.subset_univ _) ((univConfigEquiv 3).symm a)).2
        (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ (reg1 (0 : Fin 3)) (fun _ ↦ rfl)
          (Finset.subset_univ _) ((univConfigEquiv 3).symm b)).2 =
        if a 1 = b 2 ∧ a 2 = b 1 then 1 else 0 := by
    intro a b hab0
    have hmat := congr_fun (congr_fun (congr_arg Subtype.val hbranch1_lift)
      ((univConfigEquiv 3).symm a)) ((univConfigEquiv 3).symm b)
    rw [denoteQC_swapCircuit_apply (by decide), liftSubUnitary_apply] at hmat
    have hsnd_eq :
        (splitSubsetConfig (qubitTyOf 3) qubitBasisFam Finset.univ
            (Finset.univ \ regFinset (reg1 (0 : Fin 3))) h0sub ((univConfigEquiv 3).symm a)).2 =
          (splitSubsetConfig (qubitTyOf 3) qubitBasisFam Finset.univ
            (Finset.univ \ regFinset (reg1 (0 : Fin 3))) h0sub ((univConfigEquiv 3).symm b)).2 := by
      funext ⟨j, hj⟩
      have hj0 : j = 0 := by
        have hnot := (Finset.mem_sdiff.mp hj).2
        fin_cases j
        · rfl
        · exfalso; apply hnot; simp [Finset.mem_sdiff, mem_regFinset]
        · exfalso; apply hnot; simp [Finset.mem_sdiff, mem_regFinset]
      subst hj0
      simpa [splitSubsetConfig_apply_snd, univConfigEquiv] using hab0
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hsnd_eq).elim)] at hmat
    have hfsta :
        (splitSubsetConfig (qubitTyOf 3) qubitBasisFam Finset.univ
            (Finset.univ \ regFinset (reg1 (0 : Fin 3))) h0sub ((univConfigEquiv 3).symm a)).1 =
          (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ (reg1 (0 : Fin 3)) (fun _ ↦ rfl)
            (Finset.subset_univ _) ((univConfigEquiv 3).symm a)).2 := by
      funext q; simp [splitSubsetConfig_apply_fst, splitConfig_apply_snd]
    have hfstb :
        (splitSubsetConfig (qubitTyOf 3) qubitBasisFam Finset.univ
            (Finset.univ \ regFinset (reg1 (0 : Fin 3))) h0sub ((univConfigEquiv 3).symm b)).1 =
          (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ (reg1 (0 : Fin 3)) (fun _ ↦ rfl)
            (Finset.subset_univ _) ((univConfigEquiv 3).symm b)).2 := by
      funext q; simp [splitSubsetConfig_apply_fst, splitConfig_apply_snd]
    rw [hfsta, hfstb] at hmat
    rw [← hmat]
    have hiff :
        (univConfigEquiv 3).symm a =
          Function.update (Function.update ((univConfigEquiv 3).symm b) ⟨1, Finset.mem_univ 1⟩
            ((univConfigEquiv 3).symm b ⟨2, Finset.mem_univ 2⟩)) ⟨2, Finset.mem_univ 2⟩
            ((univConfigEquiv 3).symm b ⟨1, Finset.mem_univ 1⟩) ↔
          a 1 = b 2 ∧ a 2 = b 1 := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have := congr_fun h ⟨1, Finset.mem_univ 1⟩
          simpa [univConfigEquiv, Function.update] using this
        · have := congr_fun h ⟨2, Finset.mem_univ 2⟩
          simpa [univConfigEquiv, Function.update] using this
      · rintro ⟨h1, h2⟩
        funext ⟨j, _⟩
        fin_cases j
        · simpa [univConfigEquiv, Function.update] using hab0
        · simpa [univConfigEquiv, Function.update] using h1
        · simpa [univConfigEquiv, Function.update] using h2
    by_cases h : a 1 = b 2 ∧ a 2 = b 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
  by_cases h0 : y 0 = x 0
  · simp only [univConfigEquiv, Equiv.coe_fn_symm_mk, h0, ↓reduceIte, true_and]
    by_cases hx0 : x 0 = true
    · simp only [hx0, ↓reduceIte]
      exact hbranch1_apply y x h0
    · simp only [hx0]
      rw [hbranch0]
      change (1 : Matrix _ _ ℂ) _ _ = _
      rw [Matrix.one_apply]
      have hiff :
          (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ (reg1 (0 : Fin 3)) (fun _ ↦ rfl)
              (Finset.subset_univ _) (fun i ↦ y i.val)).2 =
            (splitConfig (qubitTyOf 3) qubitBasisFam Finset.univ (reg1 (0 : Fin 3)) (fun _ ↦ rfl)
              (Finset.subset_univ _) (fun i ↦ x i.val)).2 ↔
          y 1 = x 1 ∧ y 2 = x 2 := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · have h1 := congr_fun h ⟨1, by simp [Finset.mem_sdiff, mem_regFinset]⟩
            simpa [splitConfig_apply_snd] using h1
          · have h2 := congr_fun h ⟨2, by simp [Finset.mem_sdiff, mem_regFinset]⟩
            simpa [splitConfig_apply_snd] using h2
        · rintro ⟨h1, h2⟩
          funext ⟨j, hj⟩
          fin_cases j
          · exfalso; exact (Finset.mem_sdiff.mp hj).2 ((mem_regFinset _ _).mpr ⟨0, rfl⟩)
          · simpa [splitConfig_apply_snd] using h1
          · simpa [splitConfig_apply_snd] using h2
      by_cases h12 : y 1 = x 1 ∧ y 2 = x 2
      · simp [hiff, h12]
      · simp [hiff, h12]
  · simp [univConfigEquiv, h0]

/-! ### Example 3.2: Hadamard-Basis Quantum Case Equivalence -/

/-- LHS of Example 3.2 (`main.tex:212`):
`qif[q₁] (|+⟩ → I[q₂] □ |-⟩ → Z[q₂]) fiq`. -/
noncomputable def ex32LHS : QubitCircuit 2 :=
  .qif (reg1 (0 : Fin 2)) (fun _ ↦ rfl) hadamardBasis1
    (fun i ↦ if i = 0 then .gate (reg1 (1 : Fin 2)) (fun _ ↦ rfl) gateI
      else .gate (reg1 (1 : Fin 2)) (fun _ ↦ rfl) gateZ)

theorem ex32LHS_wellFormed : ex32LHS.WellFormed := by
  refine ⟨fun i ↦ ?_, fun i ↦ by fin_cases i <;> trivial⟩
  fin_cases i <;> simp [Finset.disjoint_left, mem_regFinset, reg1_apply]

/-- Literal RHS printed in Example 3.2 (`main.tex:213`):
`qif[q₂] (|0⟩ → I[q₁] □ |1⟩ → X[q₂]) fiq`, which targets the coin qubit `q₂` inside the `|1⟩`
branch and therefore violates the external-coin disjointness condition (Equation (6)). -/
noncomputable def ex32LiteralRHS : QubitCircuit 2 :=
  .qif (reg1 (1 : Fin 2)) (fun _ ↦ rfl) compBasis1
    (fun i ↦ if i = 0 then .gate (reg1 (0 : Fin 2)) (fun _ ↦ rfl) gateI
      else .gate (reg1 (1 : Fin 2)) (fun _ ↦ rfl) gateX)

/-- Counterexample to the literal line-213 RHS of Example 3.2: it violates Definition 3.1 (3)
(`q₂ ∈ {q₂} ∩ qv(X[q₂])`). -/
theorem ex32LiteralRHS_not_wellFormed : ¬ ex32LiteralRHS.WellFormed := by
  intro h
  have hdisj := h.1 1
  simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, QCircuit.qv_gate] at hdisj
  have hmem : (1 : Fin 2) ∈ regFinset (reg1 (1 : Fin 2)) := (mem_regFinset _ _).mpr ⟨0, rfl⟩
  exact Finset.disjoint_left.mp hdisj hmem hmem

/-- Repaired RHS of Example 3.2 (`X[q₁]` in place of `X[q₂]`):
`qif[q₂] (|0⟩ → I[q₁] □ |1⟩ → X[q₁]) fiq` (`CNOT[q₂, q₁]`). -/
noncomputable def ex32RepairedRHS : QubitCircuit 2 :=
  cnotCircuit (1 : Fin 2) 0

theorem ex32RepairedRHS_wellFormed : ex32RepairedRHS.WellFormed :=
  cnotCircuit_wellFormed (by decide)

/-- Example 3.2 (repaired): the Hadamard-basis `qif` on `q₁` with `{I, Z}` on `q₂` has the
exact same unitary semantics as the computational-basis `qif` on `q₂` with `{I, X}` on `q₁`. -/
theorem denoteQC_ex32LHS_eq_repairedRHS :
    denoteQC (qubitTyOf 2) qubitBasisFam Finset.univ ex32LHS ex32LHS_wellFormed
        (Finset.subset_univ _) =
      denoteQC (qubitTyOf 2) qubitBasisFam Finset.univ ex32RepairedRHS
        ex32RepairedRHS_wellFormed (Finset.subset_univ _) := by
  apply Subtype.ext
  ext y x
  have hwfL : (QCircuit.qif (tyOf := qubitTyOf 2) (B := qubitBasisFam)
      (reg1 (0 : Fin 2)) (fun _ ↦ rfl) hadamardBasis1
      (fun i ↦ if i = 0 then .gate (reg1 (1 : Fin 2)) (fun _ ↦ rfl) gateI
        else .gate (reg1 (1 : Fin 2)) (fun _ ↦ rfl) gateZ)).WellFormed := ex32LHS_wellFormed
  change (denoteQC (qubitTyOf 2) qubitBasisFam Finset.univ
      (.qif (reg1 (0 : Fin 2)) (fun _ ↦ rfl) hadamardBasis1
        (fun i ↦ if i = 0 then .gate (reg1 (1 : Fin 2)) (fun _ ↦ rfl) gateI
          else .gate (reg1 (1 : Fin 2)) (fun _ ↦ rfl) gateZ)) hwfL (Finset.subset_univ _) :
      Matrix _ _ ℂ) y x =
    (denoteQC (qubitTyOf 2) qubitBasisFam Finset.univ (cnotCircuit (1 : Fin 2) 0)
      (cnotCircuit_wellFormed (by decide)) (Finset.subset_univ _) : Matrix _ _ ℂ) y x
  rw [denoteQC_qif_eq_multiplexor, multiplexorUnitary_apply, multiplexorRawMatrix_apply,
    Fin.sum_univ_two, denoteQC_cnotCircuit_apply (by decide)]
  simp only [hadamardBasis1_apply, splitConfig_apply_fst, Equiv.cast_refl, Equiv.refl_apply,
    reg1_apply, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, decide_false, decide_true,
    ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Bool.and_false, Bool.and_true]
  have hsub1 : regFinset (reg1 (1 : Fin 2)) ⊆ Finset.univ \ regFinset (reg1 (0 : Fin 2)) := by
    intro z hz
    simp only [mem_regFinset, reg1_apply, exists_const] at hz
    subst hz
    simp [Finset.mem_sdiff, mem_regFinset]
  have hgateEval : ∀ (G : Gate 1)
      (hGwf : (QCircuit.gate (tyOf := qubitTyOf 2) (B := qubitBasisFam)
        (reg1 (1 : Fin 2)) (fun _ ↦ rfl) G).WellFormed)
      (hGsub : (QCircuit.gate (tyOf := qubitTyOf 2) (B := qubitBasisFam)
        (reg1 (1 : Fin 2)) (fun _ ↦ rfl) G).qv ⊆ Finset.univ \ regFinset (reg1 (0 : Fin 2))),
      (denoteQC (qubitTyOf 2) qubitBasisFam (Finset.univ \ regFinset (reg1 (0 : Fin 2)))
          (.gate (reg1 (1 : Fin 2)) (fun _ ↦ rfl) G) hGwf hGsub).val
        (splitConfig (qubitTyOf 2) qubitBasisFam Finset.univ (reg1 (0 : Fin 2)) (fun _ ↦ rfl)
          (Finset.subset_univ _) y).2
        (splitConfig (qubitTyOf 2) qubitBasisFam Finset.univ (reg1 (0 : Fin 2)) (fun _ ↦ rfl)
          (Finset.subset_univ _) x).2 =
        G.val (fun _ ↦ y ⟨1, Finset.mem_univ 1⟩)
          (fun _ ↦ x ⟨1, Finset.mem_univ 1⟩) := by
    intro G hGwf hGsub
    rw [denoteQC_gate, liftUnitary_apply]
    have hempty :
        (splitConfig (qubitTyOf 2) qubitBasisFam (Finset.univ \ regFinset (reg1 (0 : Fin 2)))
            (reg1 (1 : Fin 2)) (fun _ ↦ rfl) hsub1
            (splitConfig (qubitTyOf 2) qubitBasisFam Finset.univ (reg1 (0 : Fin 2)) (fun _ ↦ rfl)
              (Finset.subset_univ _) y).2).2 =
          (splitConfig (qubitTyOf 2) qubitBasisFam (Finset.univ \ regFinset (reg1 (0 : Fin 2)))
            (reg1 (1 : Fin 2)) (fun _ ↦ rfl) hsub1
            (splitConfig (qubitTyOf 2) qubitBasisFam Finset.univ (reg1 (0 : Fin 2)) (fun _ ↦ rfl)
              (Finset.subset_univ _) x).2).2 := by
      funext ⟨j, hj⟩
      exfalso
      have h0 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
      have h1 := (Finset.mem_sdiff.mp hj).2
      fin_cases j
      · exact h0 ((mem_regFinset _ _).mpr ⟨0, rfl⟩)
      · exact h1 ((mem_regFinset _ _).mpr ⟨0, rfl⟩)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hempty).elim)]
    have hy1 : (splitConfig (qubitTyOf 2) qubitBasisFam _ (reg1 (1 : Fin 2)) (fun _ ↦ rfl) hsub1
        (splitConfig (qubitTyOf 2) qubitBasisFam Finset.univ (reg1 (0 : Fin 2)) (fun _ ↦ rfl)
          (Finset.subset_univ _) y).2).1 = fun _ ↦ y ⟨1, Finset.mem_univ 1⟩ := by
      funext j; simp [splitConfig_apply_fst, splitConfig_apply_snd]
    have hx1 : (splitConfig (qubitTyOf 2) qubitBasisFam _ (reg1 (1 : Fin 2)) (fun _ ↦ rfl) hsub1
        (splitConfig (qubitTyOf 2) qubitBasisFam Finset.univ (reg1 (0 : Fin 2)) (fun _ ↦ rfl)
          (Finset.subset_univ _) x).2).1 = fun _ ↦ x ⟨1, Finset.mem_univ 1⟩ := by
      funext j; simp [splitConfig_apply_fst, splitConfig_apply_snd]
    rw [hy1, hx1]
  rw [hgateEval gateI, hgateEval gateZ]
  have hI : gateI.val (fun _ ↦ y ⟨1, Finset.mem_univ 1⟩)
      (fun _ ↦ x ⟨1, Finset.mem_univ 1⟩) =
      if y ⟨1, Finset.mem_univ 1⟩ = x ⟨1, Finset.mem_univ 1⟩ then 1 else 0 := by
    change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) _ _ = _
    rw [Matrix.one_apply]
    have hiff : (fun _ : Fin 1 ↦ y ⟨1, Finset.mem_univ 1⟩) =
        (fun _ : Fin 1 ↦ x ⟨1, Finset.mem_univ 1⟩) ↔
        y ⟨1, Finset.mem_univ 1⟩ = x ⟨1, Finset.mem_univ 1⟩ :=
      ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun _ ↦ h⟩
    by_cases h1 : y ⟨1, Finset.mem_univ 1⟩ = x ⟨1, Finset.mem_univ 1⟩ <;> simp [hiff, h1]
  have hZ : gateZ.val (fun _ ↦ y ⟨1, Finset.mem_univ 1⟩)
      (fun _ ↦ x ⟨1, Finset.mem_univ 1⟩) =
      if y ⟨1, Finset.mem_univ 1⟩ = x ⟨1, Finset.mem_univ 1⟩ then
        if y ⟨1, Finset.mem_univ 1⟩ then -1 else 1
      else 0 := by
    have hZeq := Gate.pauliZ_apply (fun _ ↦ y ⟨1, Finset.mem_univ 1⟩)
      (fun _ ↦ x ⟨1, Finset.mem_univ 1⟩)
    change (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) _ _ = _
    rw [hZeq]
  rw [hI, hZ]
  have hsq :
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← sq, inv_pow, h2]
    rw [hinv]
    norm_num
  have hupd_iff :
      y = Function.update x ⟨0, Finset.mem_univ 0⟩
          (x ⟨0, Finset.mem_univ 0⟩ ^^ x ⟨1, Finset.mem_univ 1⟩) ↔
        y ⟨0, Finset.mem_univ 0⟩ = (x ⟨0, Finset.mem_univ 0⟩ ^^ x ⟨1, Finset.mem_univ 1⟩) ∧
        y ⟨1, Finset.mem_univ 1⟩ = x ⟨1, Finset.mem_univ 1⟩ := by
    constructor
    · intro h; subst h; simp [Function.update]
    · rintro ⟨h0, h1⟩
      funext ⟨j, _⟩
      fin_cases j
      · simpa [Function.update] using h0
      · simpa [Function.update] using h1
  simp only [hupd_iff]
  cases hy0 : y ⟨0, Finset.mem_univ 0⟩ <;> cases hy1 : y ⟨1, Finset.mem_univ 1⟩ <;>
    cases hx0 : x ⟨0, Finset.mem_univ 0⟩ <;> cases hx1 : x ⟨1, Finset.mem_univ 1⟩ <;>
    simp [hsq]

/-- Example 3.2 (repaired): one-step operational circuit equivalence
`qif[q₁] (|+⟩ → I[q₂] □ |-⟩ → Z[q₂]) fiq ≡ qif[q₂] (|0⟩ → I[q₁] □ |1⟩ → X[q₁]) fiq`. -/
theorem ex32Repaired_equiv :
    QCircuitEquiv (qubitTyOf 2) qubitBasisFam Finset.univ ex32LHS ex32RepairedRHS := by
  rw [qCircuitEquiv_iff]
  intro ψ ψ'
  have hL : QCStep (qubitTyOf 2) qubitBasisFam Finset.univ (some ex32LHS, ψ) (none, ψ') ↔
      QCMultiStep (qubitTyOf 2) qubitBasisFam Finset.univ (some ex32LHS, ψ) (none, ψ') :=
    qcStep_qif_iff_multiStep (qubitTyOf 2) qubitBasisFam Finset.univ
      (reg1 (0 : Fin 2)) (fun _ ↦ rfl) hadamardBasis1 _ ψ ψ'
  have hR : QCStep (qubitTyOf 2) qubitBasisFam Finset.univ (some ex32RepairedRHS, ψ) (none, ψ') ↔
      QCMultiStep (qubitTyOf 2) qubitBasisFam Finset.univ (some ex32RepairedRHS, ψ) (none, ψ') :=
    qcStep_qif_iff_multiStep (qubitTyOf 2) qubitBasisFam Finset.univ
      (reg1 (1 : Fin 2)) (fun _ ↦ rfl) compBasis1 _ ψ ψ'
  rw [hL, hR,
    qcMultiStep_iff_denoteQC (qubitTyOf 2) qubitBasisFam Finset.univ ex32LHS ex32LHS_wellFormed
      (Finset.subset_univ _),
    qcMultiStep_iff_denoteQC (qubitTyOf 2) qubitBasisFam Finset.univ ex32RepairedRHS
      ex32RepairedRHS_wellFormed (Finset.subset_univ _),
    denoteQC_ex32LHS_eq_repairedRHS]

end Papers.arxiv_2311_01725
