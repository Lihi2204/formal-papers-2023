module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Learning $t$-Doped Stabilizer States (`arXiv:2308.07014`)

This module establishes the core mathematical definitions for our Lean 4 formalization of
Nai-Hui Chia, Ching-Yi Lai, and Han-Hsuan Lin, *"Efficient learning of $t$-doped stabilizer states
with single-copy measurements"* (`arXiv:2308.07014`), built directly on the canonical multi-qubit
Pauli group and stabilizer-code carriers of `PaperLib.InformationTheory.Coding.StabilizerCode.Defs`
and the density-matrix, trace-distance, and POVM carriers of `CslibFrontier.Foundations.Quantum`.

## Main definitions

* `Papers.arxiv_2308_07014.CliffordGate`, `CliffordCircuit`: elementary Clifford gates
  (`H`, `S`, `CNOT`) and circuits on `n` qubits, with unitary matrix semantics (`toMatrix`),
  isometric state action (`eval`), circuit inversion (`inv`), and Pauli conjugation (`conjPauli`).
* `Papers.arxiv_2308_07014.DopedGate`, `DopedCircuit`, `IsTDopedStabilizerState`: $t$-doped
  stabilizer circuits (Clifford gates plus at most $t$ arbitrary single-qubit unitaries) and the
  states they produce on computational basis inputs (`main.tex:239`).
* `Papers.arxiv_2308_07014.stabilizerRank`, `stabilizerDim`, `stateStabilizer`: stabilizer rank,
  stabilizer dimension (Definition 2, `main.tex:325-328`), and the maximal stabilizer group of a
  pure state.
* `Papers.arxiv_2308_07014.stateGroupDist`: trace distance $D(|\psi\rangle, \mathcal{S})$ from a
  pure state to a stabilizer code space (`main.tex:340-347`).
* `Papers.arxiv_2308_07014.pauliProj`, `postMeasureState`, `padZeroKet`: Pauli eigenspace
  projectors $\frac{I + g}{2}$, post-measurement states, and ancilla-padded states
  $|0\rangle^{\otimes r} \otimes |\phi\rangle$ (`main.tex:316, 354, 364`).
* `Papers.arxiv_2308_07014.stabilizerInter`: phase-insensitive stabilizer intersection
  $\mathcal{S} \cap \mathcal{T} = \{g \in \mathcal{S} : g \in \mathcal{T} \lor -g \in \mathcal{T}\}$
  (`main.tex:422`).
* `Papers.arxiv_2308_07014.SingleCopyAlgo`: adaptive single-copy Clifford-measurement quantum
  algorithms with Born-rule PMF semantics (`run`), exact sample complexity (`sampleCount`), and
  explicit quantum + classical operation cost (`timeCost`).
-/

public section

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding Cslib.Quantum Matrix Finset Submodule
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

/-! ### 1. Elementary `ZMod 2` / `ZMod 4` and unitary helpers -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2_add_self, hv1]

private lemma prod_neg_one_pow_zmod2 {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod2_add, ih]

private lemma I_pow_mod_four (k : ℕ) : (Complex.I : ℂ) ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_zmod4_add (α β : ZMod 4) :
    (Complex.I : ℂ) ^ (α + β).val = Complex.I ^ α.val * Complex.I ^ β.val := by
  rw [← pow_add, I_pow_mod_four (α + β).val, I_pow_mod_four (α.val + β.val)]
  congr 1; revert α β; decide

private lemma I_pow_two_mul_zmod2 (a : ZMod 2) :
    (Complex.I : ℂ) ^ (2 * (a.val : ZMod 4)).val = (-1 : ℂ) ^ a.val := by
  rcases zmod2_cases a with rfl | rfl
  · simp
  · have h2 : (2 * ((1 : ZMod 2).val : ZMod 4)).val = 2 := by decide
    rw [h2, ZMod.val_one, pow_one, Complex.I_sq]

/-- A unitary matrix acting as a linear isometric equivalence of `EuclideanSpace ℂ ι`. -/
def unitaryLinearIsometryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (U : Matrix ι ι ℂ), Unitary.map_mem _ U.2⟩

theorem unitaryLinearIsometryEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (unitaryLinearIsometryEquiv U ψ).ofLp = (U : Matrix ι ι ℂ) *ᵥ ψ.ofLp := by
  rfl

/-! ### 2. Elementary Clifford gates and circuits -/

/-- An elementary Clifford gate on `n` qubits: Hadamard `H`, Phase `S`, or controlled-NOT `CNOT`
(`main.tex:229, 311`). -/
inductive CliffordGate (n : ℕ) where
  /-- Single-qubit Hadamard gate on qubit `q`. -/
  | hadamard (q : Fin n) : CliffordGate n
  /-- Single-qubit Phase gate `S = diag(1, i)` on qubit `q`. -/
  | phase (q : Fin n) : CliffordGate n
  /-- Two-qubit controlled-NOT gate with control `c` and target `t` (`c ≠ t`). -/
  | cnot (c t : Fin n) (hct : c ≠ t) : CliffordGate n
  deriving DecidableEq

/-- A Clifford circuit on `n` qubits: a sequence of elementary Clifford gates applied first to
last (`main.tex:229, 311`). -/
abbrev CliffordCircuit (n : ℕ) := List (CliffordGate n)

namespace CliffordGate

variable {n : ℕ}

/-- The `2^n × 2^n` complex matrix of an elementary Clifford gate on `Fin n → ZMod 2`. -/
def toMatrix : CliffordGate n → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
  | .hadamard q =>
      Matrix.of fun u v ↦
        if ∀ j, j ≠ q → u j = v j then
          ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q * v q).val
        else 0
  | .phase q =>
      Matrix.of fun u v ↦
        if u = v then Complex.I ^ (v q).val else 0
  | .cnot c t _ =>
      Matrix.of fun u v ↦
        if u = Function.update v t (v t + v c) then 1 else 0

@[simp] theorem toMatrix_hadamard_apply (q : Fin n) (u v : Fin n → ZMod 2) :
    (hadamard q).toMatrix u v =
      if ∀ j, j ≠ q → u j = v j then
        ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q * v q).val
      else 0 := by rfl

@[simp] theorem toMatrix_phase_apply (q : Fin n) (u v : Fin n → ZMod 2) :
    (phase q).toMatrix u v = if u = v then Complex.I ^ (v q).val else 0 := by rfl

@[simp] theorem toMatrix_cnot_apply (c t : Fin n) (hct : c ≠ t) (u v : Fin n → ZMod 2) :
    (cnot c t hct).toMatrix u v =
      if u = Function.update v t (v t + v c) then 1 else 0 := by rfl

private lemma update_cnot_invol {c t : Fin n} (hct : c ≠ t) (v : Fin n → ZMod 2) :
    Function.update (Function.update v t (v t + v c)) t
      (Function.update v t (v t + v c) t + Function.update v t (v t + v c) c) = v := by
  ext j
  by_cases hj : j = t
  · subst hj
    simp only [Function.update_self, Function.update_of_ne hct]
    rw [add_assoc, zmod2_add_self, add_zero]
  · simp [Function.update_of_ne hj]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast; rfl

/-- Every elementary Clifford gate is unitary (`toMatrix ∈ unitaryGroup _ ℂ`). -/
theorem toMatrix_mem_unitaryGroup (g : CliffordGate n) :
    g.toMatrix ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  cases g with
  | hadamard q =>
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hrest : ∀ j, j ≠ q → u j = v j
    · let e0 : Fin n → ZMod 2 := Function.update u q 0
      let e1 : Fin n → ZMod 2 := Function.update u q 1
      have hne01 : e0 ≠ e1 := by
        intro h
        have hq : e0 q = e1 q := congrFun h q
        simp [e0, e1] at hq
      have hsupp : ∀ w : Fin n → ZMod 2,
          w ≠ e0 → w ≠ e1 → (hadamard q).toMatrixᴴ u w * (hadamard q).toMatrix w v = 0 := by
        intro w hw0 hw1
        have hnot : ¬ ∀ j, j ≠ q → w j = u j := by
          intro h
          rcases zmod2_cases (w q) with hq0 | hq1
          · exact hw0 (funext fun j ↦ by
              by_cases hj : j = q
              · subst hj; simp [e0, hq0]
              · simp [e0, hj, h j hj])
          · exact hw1 (funext fun j ↦ by
              by_cases hj : j = q
              · subst hj; simp [e1, hq1]
              · simp [e1, hj, h j hj])
        simp [Matrix.conjTranspose_apply, hnot]
      have hsum :
          (∑ w : Fin n → ZMod 2, (hadamard q).toMatrixᴴ u w * (hadamard q).toMatrix w v) =
            (hadamard q).toMatrixᴴ u e0 * (hadamard q).toMatrix e0 v +
              (hadamard q).toMatrixᴴ u e1 * (hadamard q).toMatrix e1 v := by
        rw [← Finset.sum_subset (s₁ := {e0, e1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne01]
        · intro w _ hw
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          exact hsupp w hw.1 hw.2
      rw [hsum]
      have he0u : ∀ j, j ≠ q → e0 j = u j := fun j hj ↦ by simp [e0, hj]
      have he1u : ∀ j, j ≠ q → e1 j = u j := fun j hj ↦ by simp [e1, hj]
      have he0v : ∀ j, j ≠ q → e0 j = v j := fun j hj ↦ (he0u j hj).trans (hrest j hj)
      have he1v : ∀ j, j ≠ q → e1 j = v j := fun j hj ↦ (he1u j hj).trans (hrest j hj)
      simp only [Matrix.conjTranspose_apply, toMatrix_hadamard_apply]
      rw [ite_eq_left he0u, ite_eq_left he0v, ite_eq_left he1u, ite_eq_left he1v]
      have he0q : e0 q = 0 := by simp [e0]
      have he1q : e1 q = 1 := by simp [e1]
      rw [he0q, he1q]
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ :=
        inv_sqrt_two_mul_self
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      by_cases huq : u q = v q
      · have huv : u = v := funext fun j ↦ by
          by_cases hj : j = q
          · exact hj ▸ huq
          · exact hrest j hj
        rw [ite_eq_left huv, ← huq]
        rcases zmod2_cases (u q) with h0 | h1
        · simp only [h0, mul_zero, ZMod.val_zero, pow_zero, mul_one, star_inv₀,
            Complex.star_def, Complex.conj_ofReal]
          linear_combination 2 * hsq
        · simp only [h1, ZMod.val_zero, hv1, pow_zero, pow_one, mul_one, mul_neg_one, star_neg,
            star_inv₀, Complex.star_def, Complex.conj_ofReal]
          linear_combination 2 * hsq
      · have huv : u ≠ v := fun h ↦ huq (congrFun h q)
        rw [ite_eq_right huv]
        rcases zmod2_cases (u q) with h0 | h1 <;> rcases zmod2_cases (v q) with h0' | h1'
        · exact (huq (h0.trans h0'.symm)).elim
        · simp only [h0, h1', mul_zero, ZMod.val_zero, hv1, pow_zero, pow_one, mul_one,
            mul_neg_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          ring
        · simp only [h1, h0', mul_zero, ZMod.val_zero, hv1, pow_zero, pow_one, mul_one,
            mul_neg_one, star_neg, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          ring
        · exact (huq (h1.trans h1'.symm)).elim
    · have huv : u ≠ v := fun h ↦ hrest (fun j _ ↦ congrFun h j)
      rw [ite_eq_right huv]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hwu : ∀ j, j ≠ q → w j = u j
      · have hwv : ¬ ∀ j, j ≠ q → w j = v j := fun h ↦
          hrest fun j hj ↦ (hwu j hj).symm.trans (h j hj)
        simp [Matrix.conjTranspose_apply, hwv]
      · simp [Matrix.conjTranspose_apply, hwu]
  | phase q =>
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v
      · subst huv
        simp only [Matrix.conjTranspose_apply, toMatrix_phase_apply, ↓reduceIte, star_pow]
        rw [← mul_pow]; simp
      · simp [Matrix.conjTranspose_apply, huv]
    · intro w _ hwu; simp [Matrix.conjTranspose_apply, hwu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | cnot c t hct =>
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    let f : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun w ↦ Function.update w t (w t + w c)
    have hf_inv : ∀ w, f (f w) = w := update_cnot_invol hct
    rw [Finset.sum_eq_single (f u)]
    · simp only [Matrix.conjTranspose_apply, toMatrix_cnot_apply]
      have hiff : (f u = f v) ↔ u = v :=
        ⟨fun h ↦ by simpa [hf_inv] using congrArg f h, fun h ↦ congrArg f h⟩
      simp [f, hiff]
    · intro w _ hw
      have hne : w ≠ Function.update u t (u t + u c) := hw
      simp [Matrix.conjTranspose_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- The unitary action of an elementary Clifford gate on `QubitHilbert (Fin n)`. -/
def eval (g : CliffordGate n) : QubitHilbert (Fin n) ≃ₗᵢ[ℂ] QubitHilbert (Fin n) :=
  unitaryLinearIsometryEquiv ⟨g.toMatrix, g.toMatrix_mem_unitaryGroup⟩

theorem eval_apply (g : CliffordGate n) (ψ : QubitHilbert (Fin n)) :
    (g.eval ψ).ofLp = g.toMatrix *ᵥ ψ.ofLp := by rfl

/-- Exact inverse of an elementary Clifford gate as a short Clifford circuit (`≤ 3` gates). -/
def inv : CliffordGate n → CliffordCircuit n
  | .hadamard q => [.hadamard q]
  | .phase q => [.phase q, .phase q, .phase q]
  | .cnot c t hct => [.cnot c t hct]

theorem length_inv_le (g : CliffordGate n) : g.inv.length ≤ 3 := by
  cases g <;> simp [inv]

/-- Explicit Pauli conjugation `g P g†` on `PauliOp (Fin n)`. -/
def conjPauli : CliffordGate n → PauliOp (Fin n) → PauliOp (Fin n)
  | .hadamard q, P =>
      ⟨P.phase + 2 * ((P.xVec q * P.zVec q).val : ZMod 4),
        Function.update P.xVec q (P.zVec q),
        Function.update P.zVec q (P.xVec q)⟩
  | .phase q, P =>
      ⟨P.phase + ((P.xVec q).val : ZMod 4),
        P.xVec,
        Function.update P.zVec q (P.xVec q + P.zVec q)⟩
  | .cnot c t _, P =>
      ⟨P.phase,
        Function.update P.xVec t (P.xVec t + P.xVec c),
        Function.update P.zVec c (P.zVec c + P.zVec t)⟩

@[simp] theorem conjPauli_hadamard_phase (q : Fin n) (P : PauliOp (Fin n)) :
    ((hadamard q).conjPauli P).phase = P.phase + 2 * ((P.xVec q * P.zVec q).val : ZMod 4) := by rfl
@[simp] theorem conjPauli_hadamard_xVec (q : Fin n) (P : PauliOp (Fin n)) :
    ((hadamard q).conjPauli P).xVec = Function.update P.xVec q (P.zVec q) := by rfl
@[simp] theorem conjPauli_hadamard_zVec (q : Fin n) (P : PauliOp (Fin n)) :
    ((hadamard q).conjPauli P).zVec = Function.update P.zVec q (P.xVec q) := by rfl
@[simp] theorem conjPauli_phase_phase (q : Fin n) (P : PauliOp (Fin n)) :
    ((phase q).conjPauli P).phase = P.phase + ((P.xVec q).val : ZMod 4) := by rfl
@[simp] theorem conjPauli_phase_xVec (q : Fin n) (P : PauliOp (Fin n)) :
    ((phase q).conjPauli P).xVec = P.xVec := by rfl
@[simp] theorem conjPauli_phase_zVec (q : Fin n) (P : PauliOp (Fin n)) :
    ((phase q).conjPauli P).zVec = Function.update P.zVec q (P.xVec q + P.zVec q) := by rfl
@[simp] theorem conjPauli_cnot_phase (c t : Fin n) (hct : c ≠ t) (P : PauliOp (Fin n)) :
    ((cnot c t hct).conjPauli P).phase = P.phase := by rfl
@[simp] theorem conjPauli_cnot_xVec (c t : Fin n) (hct : c ≠ t) (P : PauliOp (Fin n)) :
    ((cnot c t hct).conjPauli P).xVec = Function.update P.xVec t (P.xVec t + P.xVec c) := by rfl
@[simp] theorem conjPauli_cnot_zVec (c t : Fin n) (hct : c ≠ t) (P : PauliOp (Fin n)) :
    ((cnot c t hct).conjPauli P).zVec = Function.update P.zVec c (P.zVec c + P.zVec t) := by rfl

/-- Elementary Clifford conjugation agrees with matrix conjugation
`g * P * gᴴ = (g.conjPauli P)`. -/
theorem toMatrix_mul_pauli_mul_conjTranspose (g : CliffordGate n) (P : PauliOp (Fin n)) :
    g.toMatrix * P.toMatrix * g.toMatrixᴴ = (g.conjPauli P).toMatrix := by
  have hunit : g.toMatrix * g.toMatrixᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp g.toMatrix_mem_unitaryGroup
  suffices h : g.toMatrix * P.toMatrix = (g.conjPauli P).toMatrix * g.toMatrix by
    rw [h, Matrix.mul_assoc, hunit, Matrix.mul_one]
  cases g with
  | hadamard q =>
    ext u w
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs :
        (∑ y : Fin n → ZMod 2, (hadamard q).toMatrix u y * P.toMatrix y w) =
          (hadamard q).toMatrix u (w + P.xVec) * P.toMatrix (w + P.xVec) w :=
      Finset.sum_eq_single (w + P.xVec) (fun y _ hy ↦ by simp [PauliOp.toMatrix_apply, hy])
        (fun h ↦ (h (Finset.mem_univ _)).elim)
    let Q := (hadamard q).conjPauli P
    have hrhs :
        (∑ y : Fin n → ZMod 2, Q.toMatrix u y * (hadamard q).toMatrix y w) =
          Q.toMatrix u (u + Q.xVec) * (hadamard q).toMatrix (u + Q.xVec) w := by
      refine Finset.sum_eq_single (u + Q.xVec) (fun y _ hy ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)
      have hne : u ≠ y + Q.xVec := fun heq ↦ hy (by
        have := congrArg (· + Q.xVec) heq
        ext j
        have := congrFun this j
        simp only [Pi.add_apply] at this
        rw [add_assoc, zmod2_add_self, add_zero] at this
        exact this.symm)
      simp [PauliOp.toMatrix_apply, hne]
    rw [hlhs, hrhs]
    have hcond : (∀ j, j ≠ q → u j = (w + P.xVec) j) ↔
        (∀ j, j ≠ q → (u + Q.xVec) j = w j) := by
      constructor <;> intro h j hj
      · have h1 := h j hj
        have hQx : Q.xVec j = P.xVec j := by simp [Q, conjPauli, Function.update_of_ne hj]
        simp only [Pi.add_apply, hQx] at h1 ⊢
        rw [h1, add_assoc, zmod2_add_self, add_zero]
      · have h1 := h j hj
        have hQx : Q.xVec j = P.xVec j := by simp [Q, conjPauli, Function.update_of_ne hj]
        simp only [Pi.add_apply, hQx] at h1 ⊢
        rw [← h1, add_assoc, zmod2_add_self, add_zero]
    by_cases hc : ∀ j, j ≠ q → u j = (w + P.xVec) j
    · have hc' : ∀ j, j ≠ q → (u + Q.xVec) j = w j := hcond.mp hc
      have huq : u = u + Q.xVec + Q.xVec := by
        ext j; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
      simp only [toMatrix_hadamard_apply, PauliOp.toMatrix_apply, ↓reduceIte]
      rw [ite_eq_left hc, ite_eq_left huq, ite_eq_left hc']
      rw [prod_neg_one_pow_zmod2, prod_neg_one_pow_zmod2]
      have hsum_eq :
          (∑ j : Fin n, Q.zVec j * (u + Q.xVec) j) =
            (∑ j : Fin n, P.zVec j * w j) + P.zVec q * w q + P.xVec q * (u q + P.zVec q) := by
        have hsplit (f : Fin n → ZMod 2) :
            ∑ j : Fin n, f j = f q + ∑ j ∈ Finset.univ.erase q, f j :=
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ q)).symm
        rw [hsplit (fun j ↦ Q.zVec j * (u + Q.xVec) j), hsplit (fun j ↦ P.zVec j * w j)]
        have herase :
            (∑ j ∈ Finset.univ.erase q, Q.zVec j * (u + Q.xVec) j) =
              ∑ j ∈ Finset.univ.erase q, P.zVec j * w j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjne : j ≠ q := Finset.ne_of_mem_erase hj
          have hQz : Q.zVec j = P.zVec j := by simp [Q, conjPauli, Function.update_of_ne hjne]
          rw [hQz, hc' j hjne]
        rw [herase]
        have hQzq : Q.zVec q = P.xVec q := by simp [Q, conjPauli]
        have hQxq : Q.xVec q = P.zVec q := by simp [Q, conjPauli]
        simp only [Pi.add_apply, hQzq, hQxq]
        have hzz : P.zVec q * w q + P.zVec q * w q = 0 := zmod2_add_self _
        calc P.xVec q * (u q + P.zVec q) + ∑ j ∈ Finset.univ.erase q, P.zVec j * w j
            = (0 + ∑ j ∈ Finset.univ.erase q, P.zVec j * w j) + P.xVec q * (u q + P.zVec q) := by
                ring
          _ = ((P.zVec q * w q + P.zVec q * w q) +
                ∑ j ∈ Finset.univ.erase q, P.zVec j * w j) + P.xVec q * (u q + P.zVec q) := by
                rw [hzz]
          _ = (P.zVec q * w q + ∑ j ∈ Finset.univ.erase q, P.zVec j * w j) +
                P.zVec q * w q + P.xVec q * (u q + P.zVec q) := by ring
      have hphase : Q.phase = P.phase + 2 * ((P.xVec q * P.zVec q).val : ZMod 4) := rfl
      have hQxq : Q.xVec q = P.zVec q := by simp [Q, conjPauli]
      rw [hphase, I_pow_zmod4_add, I_pow_two_mul_zmod2, hsum_eq]
      simp only [Pi.add_apply, hQxq]
      rw [neg_one_pow_zmod2_add, neg_one_pow_zmod2_add]
      have hcomb :
          (-1 : ℂ) ^ (u q * (w q + P.xVec q)).val =
            (-1 : ℂ) ^ (P.xVec q * P.zVec q).val *
              ((-1 : ℂ) ^ (P.zVec q * w q).val *
                (-1 : ℂ) ^ (P.xVec q * (u q + P.zVec q)).val) *
              (-1 : ℂ) ^ ((u q + P.zVec q) * w q).val := by
        rw [← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add]
        congr 2
        calc u q * (w q + P.xVec q)
            = u q * w q + P.xVec q * u q := by ring
          _ = u q * w q + P.xVec q * u q +
                (P.xVec q * P.zVec q + P.xVec q * P.zVec q) +
                (P.zVec q * w q + P.zVec q * w q) := by
                  rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = P.xVec q * P.zVec q +
                (P.zVec q * w q + P.xVec q * (u q + P.zVec q)) +
                (u q + P.zVec q) * w q := by ring
      linear_combination
        ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I ^ P.phase.val *
          (-1 : ℂ) ^ (∑ j : Fin n, P.zVec j * w j).val) * hcomb
    · have hc' : ¬ ∀ j, j ≠ q → (u + Q.xVec) j = w j := fun h ↦ hc (hcond.mpr h)
      simp only [toMatrix_hadamard_apply]
      rw [ite_eq_right hc, ite_eq_right hc', zero_mul, mul_zero]
  | phase q =>
    ext u w
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single u (fun y _ hy ↦ by simp [Ne.symm hy])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single w (fun y _ hy ↦ by simp [hy])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    let Q := (phase q).conjPauli P
    have hQx : Q.xVec = P.xVec := rfl
    simp only [toMatrix_phase_apply, PauliOp.toMatrix_apply, ↓reduceIte]
    rw [hQx]
    by_cases hu : u = w + P.xVec
    · subst hu
      simp only [↓reduceIte, Pi.add_apply]
      rw [prod_neg_one_pow_zmod2, prod_neg_one_pow_zmod2]
      have hQz_sum :
          (∑ j : Fin n, Q.zVec j * w j) = (∑ j : Fin n, P.zVec j * w j) + P.xVec q * w q := by
        have hsplit (f : Fin n → ZMod 2) :
            ∑ j : Fin n, f j = f q + ∑ j ∈ Finset.univ.erase q, f j :=
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ q)).symm
        rw [hsplit (fun j ↦ Q.zVec j * w j), hsplit (fun j ↦ P.zVec j * w j)]
        have herase :
            (∑ j ∈ Finset.univ.erase q, Q.zVec j * w j) =
              ∑ j ∈ Finset.univ.erase q, P.zVec j * w j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjne : j ≠ q := Finset.ne_of_mem_erase hj
          simp [Q, conjPauli, Function.update_of_ne hjne]
        rw [herase]
        have hQzq : Q.zVec q = P.xVec q + P.zVec q := by simp [Q, conjPauli]
        rw [hQzq]; ring
      have hphase : Q.phase = P.phase + ((P.xVec q).val : ZMod 4) := rfl
      have hval4 : (((P.xVec q).val : ZMod 4).val) = (P.xVec q).val := by
        generalize P.xVec q = a; revert a; decide
      rw [hphase, I_pow_zmod4_add, hval4, hQz_sum, neg_one_pow_zmod2_add]
      have hI :
          (Complex.I : ℂ) ^ (w q + P.xVec q).val =
            Complex.I ^ (P.xVec q).val * (-1 : ℂ) ^ (P.xVec q * w q).val *
              Complex.I ^ (w q).val := by
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        rcases zmod2_cases (w q) with hw | hw <;> rcases zmod2_cases (P.xVec q) with hx | hx
        · simp [hw, hx]
        · simp [hw, hx, hv1]
        · simp [hw, hx, hv1]
        · simp only [hw, hx, zmod2_add_self, ZMod.val_zero, pow_zero, one_mul, hv1, pow_one]
          linear_combination Complex.I_sq
      linear_combination
        (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ j : Fin n, P.zVec j * w j).val) * hI
    · simp only [hu, ↓reduceIte, mul_zero, zero_mul]
  | cnot c t hct =>
    ext u w
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let f : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun v ↦ Function.update v t (v t + v c)
    have hf_inv : ∀ v, f (f v) = v := update_cnot_invol hct
    have hf_add : ∀ a b, f (a + b) = f a + f b := fun a b ↦ by
      ext j
      by_cases hj : j = t
      · subst hj; simp [f]; ring
      · simp [f, hj]
    rw [Finset.sum_eq_single (f u) (fun y _ hy ↦ by
      have hne : u ≠ f y := fun h ↦ hy (by simpa [hf_inv] using (congrArg f h).symm)
      simp [f, hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (f w) (fun y _ hy ↦ by
      simp [f, hy]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    let Q := (cnot c t hct).conjPauli P
    have hQx : Q.xVec = f P.xVec := rfl
    have hcond : (f u = w + P.xVec) ↔ (u = f w + Q.xVec) := by
      rw [hQx, ← hf_add]
      exact ⟨fun h ↦ by simpa [hf_inv] using congrArg f h,
        fun h ↦ by simpa [hf_inv] using congrArg f h⟩
    have hu_eq : u = f (f u) := (hf_inv u).symm
    simp only [toMatrix_cnot_apply, PauliOp.toMatrix_apply]
    rw [ite_eq_left (show u = f (f u) from hu_eq), ite_eq_left rfl, one_mul, mul_one]
    by_cases hc : f u = w + P.xVec
    · have hc' : u = f w + Q.xVec := hcond.mp hc
      rw [ite_eq_left hc, ite_eq_left hc']
      rw [prod_neg_one_pow_zmod2, prod_neg_one_pow_zmod2]
      have hQph : Q.phase = P.phase := rfl
      have hsum : (∑ j : Fin n, P.zVec j * w j) = ∑ j : Fin n, Q.zVec j * f w j := by
        have hpair : ∀ (g : Fin n → ZMod 2),
            (∑ j : Fin n, g j) =
              g c + g t + ∑ j ∈ (Finset.univ.erase c).erase t, g j := fun g ↦ by
          rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ c)]
          have ht : t ∈ Finset.univ.erase c :=
            Finset.mem_erase.mpr ⟨hct.symm, Finset.mem_univ t⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase c) g ht, add_assoc]
        rw [hpair (fun j ↦ P.zVec j * w j), hpair (fun j ↦ Q.zVec j * f w j)]
        have herase :
            (∑ j ∈ (Finset.univ.erase c).erase t, P.zVec j * w j) =
              ∑ j ∈ (Finset.univ.erase c).erase t, Q.zVec j * f w j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjt : j ≠ t := Finset.ne_of_mem_erase hj
          have hjc : j ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [Q, conjPauli, f, Function.update_of_ne hjc, Function.update_of_ne hjt]
        rw [herase]
        have hQc : Q.zVec c = P.zVec c + P.zVec t := by simp [Q, conjPauli]
        have hQt : Q.zVec t = P.zVec t := by simp [Q, conjPauli, Function.update_of_ne hct.symm]
        have hfc : f w c = w c := by simp [f, Function.update_of_ne hct]
        have hft : f w t = w t + w c := by simp [f]
        rw [hQc, hQt, hfc, hft]
        have h2 : P.zVec t * w c + P.zVec t * w c = 0 := zmod2_add_self _
        calc P.zVec c * w c + P.zVec t * w t +
              ∑ j ∈ (Finset.univ.erase c).erase t, Q.zVec j * f w j
            = P.zVec c * w c + P.zVec t * w t + 0 +
              ∑ j ∈ (Finset.univ.erase c).erase t, Q.zVec j * f w j := by ring
          _ = P.zVec c * w c + P.zVec t * w t + (P.zVec t * w c + P.zVec t * w c) +
              ∑ j ∈ (Finset.univ.erase c).erase t, Q.zVec j * f w j := by rw [h2]
          _ = (P.zVec c + P.zVec t) * w c + P.zVec t * (w t + w c) +
              ∑ j ∈ (Finset.univ.erase c).erase t, Q.zVec j * f w j := by ring
      rw [hQph, hsum]
    · have hc' : u ≠ f w + Q.xVec := fun h ↦ hc (hcond.mpr h)
      rw [ite_eq_right hc, ite_eq_right hc']

/-- `conjPauli` is a group homomorphism on `PauliOp (Fin n)`. -/
theorem conjPauli_mul (g : CliffordGate n) (P Q : PauliOp (Fin n)) :
    g.conjPauli (P * Q) = g.conjPauli P * g.conjPauli Q := by
  apply PauliOp.toMatrix_injective
  rw [PauliOp.toMatrix_mul, ← toMatrix_mul_pauli_mul_conjTranspose,
    ← toMatrix_mul_pauli_mul_conjTranspose, ← toMatrix_mul_pauli_mul_conjTranspose,
    PauliOp.toMatrix_mul]
  have hunit : g.toMatrixᴴ * g.toMatrix = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp g.toMatrix_mem_unitaryGroup
  calc g.toMatrix * (P.toMatrix * Q.toMatrix) * g.toMatrixᴴ
      = g.toMatrix * P.toMatrix * (1 * Q.toMatrix) * g.toMatrixᴴ := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = g.toMatrix * P.toMatrix * ((g.toMatrixᴴ * g.toMatrix) * Q.toMatrix) * g.toMatrixᴴ := by
          rw [hunit]
    _ = (g.toMatrix * P.toMatrix * g.toMatrixᴴ) * (g.toMatrix * Q.toMatrix * g.toMatrixᴴ) := by
          simp only [Matrix.mul_assoc]

@[simp] theorem conjPauli_one (g : CliffordGate n) : g.conjPauli 1 = 1 := by
  cases g <;> ext j <;> simp [conjPauli]

@[simp] theorem conjPauli_negOne (g : CliffordGate n) :
    g.conjPauli PauliOp.negOne = PauliOp.negOne := by
  cases g <;> ext j <;> simp [conjPauli]

end CliffordGate

namespace CliffordCircuit

variable {n : ℕ}

/-- The `2^n × 2^n` unitary matrix of a Clifford circuit, applied first gate to last. -/
def toMatrix : CliffordCircuit n → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
  | [] => 1
  | g :: C => toMatrix C * g.toMatrix

@[simp] theorem toMatrix_nil : toMatrix ([] : CliffordCircuit n) = 1 := by rfl

@[simp] theorem toMatrix_cons (g : CliffordGate n) (C : CliffordCircuit n) :
    toMatrix (g :: C) = toMatrix C * g.toMatrix := by rfl

@[simp] theorem toMatrix_append (C D : CliffordCircuit n) :
    toMatrix (C ++ D) = toMatrix D * toMatrix C := by
  induction C with
  | nil => simp
  | cons g C ih => simp [ih, Matrix.mul_assoc]

/-- Every Clifford circuit defines a unitary matrix. -/
theorem toMatrix_mem_unitaryGroup (C : CliffordCircuit n) :
    toMatrix C ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  induction C with
  | nil => exact one_mem _
  | cons g C ih => exact mul_mem ih g.toMatrix_mem_unitaryGroup

/-- The linear isometric action of a Clifford circuit on `QubitHilbert (Fin n)`. -/
def eval (C : CliffordCircuit n) : QubitHilbert (Fin n) ≃ₗᵢ[ℂ] QubitHilbert (Fin n) :=
  unitaryLinearIsometryEquiv ⟨toMatrix C, toMatrix_mem_unitaryGroup C⟩

theorem eval_apply (C : CliffordCircuit n) (ψ : QubitHilbert (Fin n)) :
    (eval C ψ).ofLp = toMatrix C *ᵥ ψ.ofLp := by rfl

@[simp] theorem eval_nil (ψ : QubitHilbert (Fin n)) : eval ([] : CliffordCircuit n) ψ = ψ := by
  ext x; simp [eval_apply]

@[simp] theorem eval_cons (g : CliffordGate n) (C : CliffordCircuit n) (ψ : QubitHilbert (Fin n)) :
    eval (g :: C) ψ = eval C (g.eval ψ) := by
  ext x; simp [eval_apply, CliffordGate.eval_apply, Matrix.mulVec_mulVec]

@[simp] theorem eval_append (C D : CliffordCircuit n) (ψ : QubitHilbert (Fin n)) :
    eval (C ++ D) ψ = eval D (eval C ψ) := by
  ext x; simp [eval_apply, Matrix.mulVec_mulVec]

theorem norm_eval (C : CliffordCircuit n) (ψ : QubitHilbert (Fin n)) :
    ‖eval C ψ‖ = ‖ψ‖ :=
  (eval C).norm_map ψ

/-- Explicit Pauli conjugation `C P C†` through a Clifford circuit. -/
def conjPauli : CliffordCircuit n → PauliOp (Fin n) → PauliOp (Fin n)
  | [], P => P
  | g :: C, P => conjPauli C (g.conjPauli P)

@[simp] theorem conjPauli_nil (P : PauliOp (Fin n)) :
    conjPauli ([] : CliffordCircuit n) P = P := by rfl

@[simp] theorem conjPauli_cons (g : CliffordGate n) (C : CliffordCircuit n) (P : PauliOp (Fin n)) :
    conjPauli (g :: C) P = conjPauli C (g.conjPauli P) := by rfl

@[simp] theorem conjPauli_append (C D : CliffordCircuit n) (P : PauliOp (Fin n)) :
    conjPauli (C ++ D) P = conjPauli D (conjPauli C P) := by
  induction C generalizing P with
  | nil => rfl
  | cons g C ih => simp [ih]

theorem toMatrix_mul_pauli_mul_conjTranspose (C : CliffordCircuit n) (P : PauliOp (Fin n)) :
    toMatrix C * P.toMatrix * (toMatrix C)ᴴ = (conjPauli C P).toMatrix := by
  induction C generalizing P with
  | nil => simp
  | cons g C ih =>
    simp only [toMatrix_cons, conjPauli_cons, Matrix.conjTranspose_mul]
    calc toMatrix C * g.toMatrix * P.toMatrix * (g.toMatrixᴴ * (toMatrix C)ᴴ)
        = toMatrix C * (g.toMatrix * P.toMatrix * g.toMatrixᴴ) * (toMatrix C)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = toMatrix C * (g.conjPauli P).toMatrix * (toMatrix C)ᴴ := by
            rw [g.toMatrix_mul_pauli_mul_conjTranspose]
      _ = (conjPauli C (g.conjPauli P)).toMatrix := ih _

theorem conjPauli_mul (C : CliffordCircuit n) (P Q : PauliOp (Fin n)) :
    conjPauli C (P * Q) = conjPauli C P * conjPauli C Q := by
  induction C generalizing P Q with
  | nil => rfl
  | cons g C ih => simp [g.conjPauli_mul, ih]

@[simp] theorem conjPauli_one (C : CliffordCircuit n) : conjPauli C 1 = 1 := by
  induction C with
  | nil => rfl
  | cons g C ih => simp [ih]

@[simp] theorem conjPauli_negOne (C : CliffordCircuit n) :
    conjPauli C PauliOp.negOne = PauliOp.negOne := by
  induction C with
  | nil => rfl
  | cons g C ih => simp [ih]

/-- Inverse of a Clifford circuit as a Clifford circuit (at most `3 * C.length` gates). -/
def inv (C : CliffordCircuit n) : CliffordCircuit n :=
  (C.reverse.map CliffordGate.inv).flatten

theorem toMatrix_gate_inv (g : CliffordGate n) :
    toMatrix g.inv = g.toMatrixᴴ := by
  cases g with
  | hadamard q =>
    simp only [CliffordGate.inv, toMatrix_cons, toMatrix_nil, Matrix.one_mul]
    ext u v
    simp only [Matrix.conjTranspose_apply, CliffordGate.toMatrix_hadamard_apply]
    have hcomm : (∀ j, j ≠ q → v j = u j) ↔ (∀ j, j ≠ q → u j = v j) :=
      ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
    by_cases h : ∀ j, j ≠ q → u j = v j
    · rw [ite_eq_left h, ite_eq_left (hcomm.mpr h), mul_comm (u q) (v q)]
      simp
    · rw [ite_eq_right h, ite_eq_right (fun hv ↦ h (hcomm.mp hv)), star_zero]
  | phase q =>
    simp only [CliffordGate.inv, toMatrix_cons, toMatrix_nil, Matrix.one_mul]
    ext u v
    rw [Matrix.mul_apply, Finset.sum_eq_single v (fun y _ hy ↦ by simp [hy])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Matrix.mul_apply, Finset.sum_eq_single u (fun y _ hy ↦ by simp [Ne.symm hy])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    by_cases huv : u = v
    · subst huv
      simp only [CliffordGate.toMatrix_phase_apply, Matrix.conjTranspose_apply, ↓reduceIte]
      rcases zmod2_cases (u q) with h0 | h1
      · simp [h0]
      · simp [h1, hv1]
    · simp [CliffordGate.toMatrix_phase_apply, Matrix.conjTranspose_apply, huv, Ne.symm huv]
  | cnot c t hct =>
    simp only [CliffordGate.inv, toMatrix_cons, toMatrix_nil, Matrix.one_mul]
    ext u v
    simp only [Matrix.conjTranspose_apply, CliffordGate.toMatrix_cnot_apply]
    have hiff : (u = Function.update v t (v t + v c)) ↔ (v = Function.update u t (u t + u c)) := by
      let f : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun w ↦ Function.update w t (w t + w c)
      have hinv := CliffordGate.update_cnot_invol hct
      exact ⟨fun h ↦ by simpa [f, hinv] using (congrArg f h).symm,
        fun h ↦ by simpa [f, hinv] using (congrArg f h).symm⟩
    simp [hiff]

@[simp] theorem toMatrix_inv (C : CliffordCircuit n) :
    toMatrix (inv C) = (toMatrix C)ᴴ := by
  induction C with
  | nil => simp [inv]
  | cons g C ih =>
    simp only [inv, List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, toMatrix_append, toMatrix_cons, Matrix.conjTranspose_mul]
    rw [toMatrix_gate_inv]
    simpa [inv] using congrArg (g.toMatrixᴴ * ·) ih

@[simp] theorem inv_nil : inv ([] : CliffordCircuit n) = [] := by rfl

theorem length_inv_le (C : CliffordCircuit n) : (inv C).length ≤ 3 * C.length := by
  induction C with
  | nil => simp [inv]
  | cons g C ih =>
    simp only [inv, List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append, List.length_cons] at ih ⊢
    have hg := g.length_inv_le
    omega

@[simp] theorem eval_inv_eval (C : CliffordCircuit n) (ψ : QubitHilbert (Fin n)) :
    eval (inv C) (eval C ψ) = ψ := by
  ext x
  rw [eval_apply, eval_apply, Matrix.mulVec_mulVec, toMatrix_inv]
  have hunit : (toMatrix C)ᴴ * toMatrix C = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (toMatrix_mem_unitaryGroup C)
  rw [hunit, Matrix.one_mulVec]

@[simp] theorem eval_eval_inv (C : CliffordCircuit n) (ψ : QubitHilbert (Fin n)) :
    eval C (eval (inv C) ψ) = ψ := by
  ext x
  rw [eval_apply, eval_apply, Matrix.mulVec_mulVec, toMatrix_inv]
  have hunit : toMatrix C * (toMatrix C)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp (toMatrix_mem_unitaryGroup C)
  rw [hunit, Matrix.one_mulVec]

@[simp] theorem conjPauli_inv_conjPauli (C : CliffordCircuit n) (P : PauliOp (Fin n)) :
    conjPauli (inv C) (conjPauli C P) = P := by
  apply PauliOp.toMatrix_injective
  rw [← toMatrix_mul_pauli_mul_conjTranspose, ← toMatrix_mul_pauli_mul_conjTranspose,
    toMatrix_inv, Matrix.conjTranspose_conjTranspose]
  have hunit : (toMatrix C)ᴴ * toMatrix C = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (toMatrix_mem_unitaryGroup C)
  calc (toMatrix C)ᴴ * (toMatrix C * P.toMatrix * (toMatrix C)ᴴ) * toMatrix C
      = ((toMatrix C)ᴴ * toMatrix C) * P.toMatrix * ((toMatrix C)ᴴ * toMatrix C) := by
          simp only [Matrix.mul_assoc]
    _ = P.toMatrix := by rw [hunit, Matrix.one_mul, Matrix.mul_one]

@[simp] theorem conjPauli_conjPauli_inv (C : CliffordCircuit n) (P : PauliOp (Fin n)) :
    conjPauli C (conjPauli (inv C) P) = P := by
  apply PauliOp.toMatrix_injective
  rw [← toMatrix_mul_pauli_mul_conjTranspose, ← toMatrix_mul_pauli_mul_conjTranspose,
    toMatrix_inv, Matrix.conjTranspose_conjTranspose]
  have hunit : toMatrix C * (toMatrix C)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp (toMatrix_mem_unitaryGroup C)
  calc toMatrix C * ((toMatrix C)ᴴ * P.toMatrix * toMatrix C) * (toMatrix C)ᴴ
      = (toMatrix C * (toMatrix C)ᴴ) * P.toMatrix * (toMatrix C * (toMatrix C)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = P.toMatrix := by rw [hunit, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation by a Clifford circuit maps any stabilizer code to a stabilizer code of the same
rank. -/
def conjStabilizer (C : CliffordCircuit n) (S : StabilizerCode (Fin n)) :
    StabilizerCode (Fin n) where
  stabilizer :=
    { carrier := conjPauli C '' (S.stabilizer : Set (PauliOp (Fin n)))
      mul_mem' := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact ⟨P * Q, S.stabilizer.mul_mem hP hQ, conjPauli_mul C P Q⟩
      one_mem' := ⟨1, S.stabilizer.one_mem, conjPauli_one C⟩
      inv_mem' := by
        rintro _ ⟨P, hP, rfl⟩
        refine ⟨P⁻¹, S.stabilizer.inv_mem hP, ?_⟩
        exact (inv_eq_of_mul_eq_one_right (by
          rw [← conjPauli_mul, mul_inv_cancel, conjPauli_one])).symm }
  comm_stabilizer := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    rw [commute_iff_eq, ← conjPauli_mul, ← conjPauli_mul, (S.comm_stabilizer hP hQ).eq]
  negOne_notMem := by
    rintro ⟨P, hP, hneg⟩
    have hPneg : P = PauliOp.negOne := by
      have := congrArg (conjPauli (inv C)) hneg
      simpa using this
    exact S.negOne_notMem (hPneg ▸ hP)

theorem mem_conjStabilizer_iff (C : CliffordCircuit n) (S : StabilizerCode (Fin n))
    (Q : PauliOp (Fin n)) :
    Q ∈ (conjStabilizer C S).stabilizer ↔ conjPauli (inv C) Q ∈ S.stabilizer := by
  constructor
  · rintro ⟨P, hP, rfl⟩; simpa using hP
  · intro h; exact ⟨conjPauli (inv C) Q, h, conjPauli_conjPauli_inv C Q⟩

end CliffordCircuit

/-! ### 3. $t$-doped stabilizer circuits and states (`main.tex:239`) -/

/-- A gate in a $t$-doped stabilizer circuit: either an elementary Clifford gate or an arbitrary
single-qubit unitary acting on one qubit `q` (`main.tex:239`). -/
inductive DopedGate (n : ℕ) where
  /-- Elementary Clifford gate (`H`, `S`, or `CNOT`). -/
  | clifford (g : CliffordGate n) : DopedGate n
  /-- Arbitrary single-qubit unitary `U ∈ U(2)` placed on qubit `q`. -/
  | singleQubit (q : Fin n) (U : Matrix.unitaryGroup (ZMod 2) ℂ) : DopedGate n

/-- A $t$-doped stabilizer circuit on `n` qubits (`main.tex:239`). -/
abbrev DopedCircuit (n : ℕ) := List (DopedGate n)

namespace DopedGate

variable {n : ℕ}

/-- Matrix of a single-qubit unitary `U` placed on qubit `q` of an `n`-qubit register. -/
def placeSingleQubit (q : Fin n) (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ if ∀ j, j ≠ q → u j = v j then U (u q) (v q) else 0

theorem placeSingleQubit_apply (q : Fin n) (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (u v : Fin n → ZMod 2) :
    placeSingleQubit q U u v = if ∀ j, j ≠ q → u j = v j then U (u q) (v q) else 0 := by rfl

theorem placeSingleQubit_mem_unitaryGroup (q : Fin n) (U : Matrix.unitaryGroup (ZMod 2) ℂ) :
    placeSingleQubit q (U : Matrix (ZMod 2) (ZMod 2) ℂ) ∈
      Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hU : (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hrest : ∀ j, j ≠ q → u j = v j
  · let e0 : Fin n → ZMod 2 := Function.update u q 0
    let e1 : Fin n → ZMod 2 := Function.update u q 1
    have hne01 : e0 ≠ e1 := fun h ↦ by
      have hq := congrFun h q; simp [e0, e1] at hq
    have hsum :
        (∑ w : Fin n → ZMod 2,
            (placeSingleQubit q U)ᴴ u w * placeSingleQubit q U w v) =
          (placeSingleQubit q U)ᴴ u e0 * placeSingleQubit q U e0 v +
            (placeSingleQubit q U)ᴴ u e1 * placeSingleQubit q U e1 v := by
      rw [← Finset.sum_subset (s₁ := {e0, e1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne01]
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        have hnot : ¬ ∀ j, j ≠ q → w j = u j := fun h ↦ by
          rcases zmod2_cases (w q) with hq0 | hq1
          · exact hw.1 (funext fun j ↦ by
              by_cases hj : j = q
              · subst hj; simp [e0, hq0]
              · simp [e0, hj, h j hj])
          · exact hw.2 (funext fun j ↦ by
              by_cases hj : j = q
              · subst hj; simp [e1, hq1]
              · simp [e1, hj, h j hj])
        simp [Matrix.conjTranspose_apply, placeSingleQubit_apply, hnot]
    rw [hsum]
    have he0u : ∀ j, j ≠ q → e0 j = u j := fun j hj ↦ by simp [e0, hj]
    have he1u : ∀ j, j ≠ q → e1 j = u j := fun j hj ↦ by simp [e1, hj]
    have he0v : ∀ j, j ≠ q → e0 j = v j := fun j hj ↦ (he0u j hj).trans (hrest j hj)
    have he1v : ∀ j, j ≠ q → e1 j = v j := fun j hj ↦ (he1u j hj).trans (hrest j hj)
    simp only [Matrix.conjTranspose_apply, placeSingleQubit_apply]
    rw [ite_eq_left he0u, ite_eq_left he0v, ite_eq_left he1u, ite_eq_left he1v]
    have he0q : e0 q = 0 := by simp [e0]
    have he1q : e1 q = 1 := by simp [e1]
    rw [he0q, he1q]
    have h1 := congrFun₂ hU (u q) (v q)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have hsum2 :
        (∑ a : ZMod 2, (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ (u q) a *
            (U : Matrix (ZMod 2) (ZMod 2) ℂ) a (v q)) =
          star ((U : Matrix (ZMod 2) (ZMod 2) ℂ) 0 (u q)) *
            (U : Matrix (ZMod 2) (ZMod 2) ℂ) 0 (v q) +
          star ((U : Matrix (ZMod 2) (ZMod 2) ℂ) 1 (u q)) *
            (U : Matrix (ZMod 2) (ZMod 2) ℂ) 1 (v q) := by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp [Matrix.conjTranspose_apply]
    rw [hsum2] at h1
    have huv_iff : (u = v) ↔ u q = v q :=
      ⟨fun h ↦ congrFun h q, fun h ↦ funext fun j ↦ by
        by_cases hj : j = q
        · exact hj ▸ h
        · exact hrest j hj⟩
    rw [if_congr huv_iff rfl rfl]
    exact h1
  · have huv : u ≠ v := fun h ↦ hrest (fun j _ ↦ congrFun h j)
    rw [ite_eq_right huv]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwu : ∀ j, j ≠ q → w j = u j
    · have hwv : ¬ ∀ j, j ≠ q → w j = v j := fun h ↦
        hrest fun j hj ↦ (hwu j hj).symm.trans (h j hj)
      simp [Matrix.conjTranspose_apply, placeSingleQubit_apply, hwv]
    · simp [Matrix.conjTranspose_apply, placeSingleQubit_apply, hwu]

/-- The `2^n × 2^n` unitary matrix of a gate in a $t$-doped circuit. -/
def toMatrix : DopedGate n → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
  | .clifford g => g.toMatrix
  | .singleQubit q U => placeSingleQubit q (U : Matrix (ZMod 2) (ZMod 2) ℂ)

theorem toMatrix_mem_unitaryGroup (g : DopedGate n) :
    g.toMatrix ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  cases g with
  | clifford g => exact g.toMatrix_mem_unitaryGroup
  | singleQubit q U => exact placeSingleQubit_mem_unitaryGroup q U

/-- Isometric action of a gate in a $t$-doped circuit on `QubitHilbert (Fin n)`. -/
def eval (g : DopedGate n) : QubitHilbert (Fin n) ≃ₗᵢ[ℂ] QubitHilbert (Fin n) :=
  unitaryLinearIsometryEquiv ⟨g.toMatrix, g.toMatrix_mem_unitaryGroup⟩

theorem eval_apply (g : DopedGate n) (ψ : QubitHilbert (Fin n)) :
    (g.eval ψ).ofLp = g.toMatrix *ᵥ ψ.ofLp := by rfl

@[simp] theorem eval_clifford (cg : CliffordGate n) (ψ : QubitHilbert (Fin n)) :
    (DopedGate.clifford cg).eval ψ = cg.eval ψ := by rfl

theorem eval_singleQubit_ofLp (q : Fin n) (U : Matrix.unitaryGroup (ZMod 2) ℂ)
    (ψ : QubitHilbert (Fin n)) :
    ((DopedGate.singleQubit q U).eval ψ).ofLp =
      placeSingleQubit q (U : Matrix (ZMod 2) (ZMod 2) ℂ) *ᵥ ψ.ofLp := by rfl

end DopedGate

namespace DopedCircuit

variable {n : ℕ}

/-- Number of non-Clifford single-qubit gates in a doped circuit. -/
def nonCliffordCount : DopedCircuit n → ℕ
  | [] => 0
  | .clifford _ :: C => nonCliffordCount C
  | .singleQubit _ _ :: C => nonCliffordCount C + 1

@[simp] theorem nonCliffordCount_nil : nonCliffordCount ([] : DopedCircuit n) = 0 := by rfl
@[simp] theorem nonCliffordCount_cons_clifford (g : CliffordGate n) (C : DopedCircuit n) :
    nonCliffordCount (.clifford g :: C) = nonCliffordCount C := by rfl
@[simp] theorem nonCliffordCount_cons_singleQubit (q : Fin n)
    (U : Matrix.unitaryGroup (ZMod 2) ℂ) (C : DopedCircuit n) :
    nonCliffordCount (.singleQubit q U :: C) = nonCliffordCount C + 1 := by rfl

/-- The `2^n × 2^n` unitary matrix of a $t$-doped circuit, applied first gate to last. -/
def toMatrix : DopedCircuit n → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
  | [] => 1
  | g :: C => toMatrix C * g.toMatrix

theorem toMatrix_mem_unitaryGroup (C : DopedCircuit n) :
    toMatrix C ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  induction C with
  | nil => exact one_mem _
  | cons g C ih => exact mul_mem ih g.toMatrix_mem_unitaryGroup

/-- Isometric action of a $t$-doped circuit on `QubitHilbert (Fin n)`. -/
def eval (C : DopedCircuit n) : QubitHilbert (Fin n) ≃ₗᵢ[ℂ] QubitHilbert (Fin n) :=
  unitaryLinearIsometryEquiv ⟨toMatrix C, toMatrix_mem_unitaryGroup C⟩

theorem eval_apply (C : DopedCircuit n) (ψ : QubitHilbert (Fin n)) :
    (eval C ψ).ofLp = toMatrix C *ᵥ ψ.ofLp := by rfl

@[simp] theorem eval_nil (ψ : QubitHilbert (Fin n)) : eval ([] : DopedCircuit n) ψ = ψ := by
  ext x; simp [eval_apply, toMatrix]

@[simp] theorem eval_cons (g : DopedGate n) (C : DopedCircuit n) (ψ : QubitHilbert (Fin n)) :
    eval (g :: C) ψ = eval C (g.eval ψ) := by
  ext x; simp [eval_apply, DopedGate.eval_apply, toMatrix, Matrix.mulVec_mulVec]

theorem norm_eval (C : DopedCircuit n) (ψ : QubitHilbert (Fin n)) :
    ‖eval C ψ‖ = ‖ψ‖ :=
  (eval C).norm_map ψ

end DopedCircuit

/-- An $n$-qubit state `ψ` is a **$t$-doped stabilizer state** if it is obtained by applying a
circuit of Clifford gates and at most `t` single-qubit non-Clifford gates to a computational basis
state `|x⟩` (`main.tex:239`). -/
def IsTDopedStabilizerState (n t : ℕ) (ψ : QubitHilbert (Fin n)) : Prop :=
  ∃ (C : DopedCircuit n) (x : Fin n → ZMod 2),
    DopedCircuit.nonCliffordCount C ≤ t ∧ ψ = DopedCircuit.eval C (Cslib.Quantum.ket x)

theorem isTDopedStabilizerState_iff {n t : ℕ} {ψ : QubitHilbert (Fin n)} :
    IsTDopedStabilizerState n t ψ ↔
      ∃ (C : DopedCircuit n) (x : Fin n → ZMod 2),
        DopedCircuit.nonCliffordCount C ≤ t ∧ ψ = DopedCircuit.eval C (Cslib.Quantum.ket x) := by
  exact Iff.rfl

theorem IsTDopedStabilizerState.norm_eq_one {n t : ℕ} {ψ : QubitHilbert (Fin n)}
    (h : IsTDopedStabilizerState n t ψ) : ‖ψ‖ = 1 := by
  rcases h with ⟨C, x, _, rfl⟩
  simp

/-! ### 4. Stabilizer rank, stabilizer dimension, and state-to-group distance -/

/-- The rank of a stabilizer group `S` (binary dimension of its symplectic subspace, satisfying
`|S| = 2 ^ rank S`; `main.tex:291, 295`). -/
abbrev stabilizerRank {n : ℕ} (S : StabilizerCode (Fin n)) : ℕ :=
  Module.finrank (ZMod 2) S.symplecticSubspace

theorem stabilizerRank_le {n : ℕ} (S : StabilizerCode (Fin n)) :
    stabilizerRank S ≤ n := by
  simpa using S.finrank_symplecticSubspace_le_card

theorem natCard_stabilizer_eq_two_pow_rank {n : ℕ} (S : StabilizerCode (Fin n)) :
    Nat.card S.stabilizer = 2 ^ stabilizerRank S :=
  S.natCard_stabilizer

private lemma toLin_negOne_apply {n : ℕ} (ψ : QubitHilbert (Fin n)) :
    (PauliOp.negOne (ι := Fin n)).toLin ψ = -ψ := by
  have h1 : (PauliOp.negOne (ι := Fin n)).toLin = -(1 : PauliOp (Fin n)).toLin := by
    rw [PauliOp.toLin_def, PauliOp.toLin_def, PauliOp.toMatrix_negOne, PauliOp.toMatrix_one,
      map_neg]
  rw [h1, LinearMap.neg_apply, PauliOp.toLin_one, LinearMap.id_apply]

/-- The maximal stabilizer group `𝒮(ψ) = {g ∈ 𝒢_n : g|ψ⟩ = |ψ⟩}` of a unit state `ψ`. -/
def stateStabilizer {n : ℕ} (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    StabilizerCode (Fin n) where
  stabilizer :=
    { carrier := {P : PauliOp (Fin n) | P.toLin ψ = ψ}
      mul_mem' := fun {P Q} hP hQ ↦ by
        change P.toLin ψ = ψ at hP
        change Q.toLin ψ = ψ at hQ
        change (P * Q).toLin ψ = ψ
        rw [PauliOp.toLin_mul, LinearMap.comp_apply, hQ, hP]
      one_mem' := by simp
      inv_mem' := fun {P} hP ↦ by
        change P.toLin ψ = ψ at hP
        change P⁻¹.toLin ψ = ψ
        have h1 : (P⁻¹ * P).toLin ψ = ψ := by simp
        rw [PauliOp.toLin_mul, LinearMap.comp_apply, hP] at h1
        exact h1 }
  comm_stabilizer := fun P Q hP hQ ↦ by
    change P.toLin ψ = ψ at hP
    change Q.toLin ψ = ψ at hQ
    rw [PauliOp.commute_iff_symplecticInner_eq_zero]
    by_contra hne
    have h1 : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 :=
      (zmod2_cases _).resolve_left hne
    have hanti : P * Q = PauliOp.negOne * (Q * P) := by
      ext
      · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
          mul_zero, add_zero]
        have hsum :
            (∑ q : Fin n, P.zVec q * Q.xVec q) + (∑ q : Fin n, Q.zVec q * P.xVec q) = 1 := by
          rw [← Finset.sum_add_distrib, ← h1, PauliOp.symplecticInner_def]
          exact Finset.sum_congr rfl fun q _ ↦ by simp [PauliOp.symplecticVec_apply]; ring
        have hstep : ∀ a b : ZMod 2, a + b = 1 →
            2 * (a.val : ZMod 4) = 2 + 2 * (b.val : ZMod 4) := by decide
        have h2 := hstep (∑ q : Fin n, P.zVec q * Q.xVec q)
          (∑ q : Fin n, Q.zVec q * P.xVec q) hsum
        rw [h2]; ring
      · simp [add_comm]
      · simp [add_comm]
    have hPQ : (P * Q).toLin ψ = ψ := by simp [PauliOp.toLin_mul, hQ, hP]
    have hQP : (Q * P).toLin ψ = ψ := by simp [PauliOp.toLin_mul, hP, hQ]
    have hcontra : ψ = -ψ := by
      calc ψ = (P * Q).toLin ψ := hPQ.symm
        _ = (PauliOp.negOne * (Q * P)).toLin ψ := by rw [hanti]
        _ = (PauliOp.negOne (ι := Fin n)).toLin ((Q * P).toLin ψ) := by simp [PauliOp.toLin_mul]
        _ = -ψ := by rw [hQP, toLin_negOne_apply]
    have hψ0 : ψ = 0 := by
      have : (2 : ℂ) • ψ = 0 := by
        calc (2 : ℂ) • ψ = ψ + ψ := two_smul ℂ ψ
          _ = ψ + (-ψ) := by conv_rhs => rw [← hcontra]
          _ = 0 := add_neg_cancel ψ
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hψ0, norm_zero] at hψ
    norm_num at hψ
  negOne_notMem := fun h ↦ by
    change (PauliOp.negOne (ι := Fin n)).toLin ψ = ψ at h
    rw [toLin_negOne_apply] at h
    have hψ0 : ψ = 0 := by
      have : (2 : ℂ) • ψ = 0 := by
        calc (2 : ℂ) • ψ = ψ + ψ := two_smul ℂ ψ
          _ = (-ψ) + ψ := by rw [h]
          _ = 0 := neg_add_cancel ψ
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hψ0, norm_zero] at hψ
    norm_num at hψ

@[simp] theorem mem_stateStabilizer_iff {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    {P : PauliOp (Fin n)} :
    P ∈ (stateStabilizer ψ hψ).stabilizer ↔ P.toLin ψ = ψ := by exact Iff.rfl

/-- **Definition 2** (`main.tex:325-328`): the *stabilizer dimension* of an `n`-qubit state `ψ`
is the maximum integer `r` such that `ψ ∈ C(𝒮)` for some stabilizer group `𝒮 ⊂ 𝒢_n` of rank `r`.
-/
def stabilizerDim {n : ℕ} (ψ : QubitHilbert (Fin n)) : ℕ :=
  sSup {r : ℕ | ∃ S : StabilizerCode (Fin n), stabilizerRank S = r ∧ ψ ∈ S.codeSubspace}

theorem stabilizerDim_eq_rank_stateStabilizer {n : ℕ} (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    stabilizerDim ψ = stabilizerRank (stateStabilizer ψ hψ) := by
  have hmem : stabilizerRank (stateStabilizer ψ hψ) ∈
      {r : ℕ | ∃ S : StabilizerCode (Fin n), stabilizerRank S = r ∧ ψ ∈ S.codeSubspace} :=
    ⟨stateStabilizer ψ hψ, rfl, StabilizerCode.mem_codeSubspace_iff.mpr fun P hP ↦ hP⟩
  have hbdd : BddAbove
      {r : ℕ | ∃ S : StabilizerCode (Fin n), stabilizerRank S = r ∧ ψ ∈ S.codeSubspace} :=
    ⟨n, by rintro r ⟨S, rfl, _⟩; exact stabilizerRank_le S⟩
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  refine csSup_le ⟨_, hmem⟩ ?_
  rintro r ⟨S, rfl, hψS⟩
  refine Submodule.finrank_mono fun v hv ↦ ?_
  rcases S.mem_symplecticSubspace_iff.mp hv with ⟨P, hP, rfl⟩
  exact (stateStabilizer ψ hψ).mem_symplecticSubspace_iff.mpr
    ⟨P, StabilizerCode.mem_codeSubspace_iff.mp hψS P hP, rfl⟩

/-- Distance $D(|\psi\rangle, \mathcal{S}) = \inf_{|\phi\rangle \in C(\mathcal{S}), \|\phi\|=1}
D(|\psi\rangle, |\phi\rangle)$ from an $n$-qubit state to a stabilizer group (`main.tex:342`). -/
def stateGroupDist {n : ℕ} (ψ : QubitHilbert (Fin n)) (S : StabilizerCode (Fin n)) : ℝ :=
  sInf {d : ℝ | ∃ φ : QubitHilbert (Fin n), ‖φ‖ = 1 ∧ φ ∈ S.codeSubspace ∧
    d = Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ)}

theorem stateGroupDist_eq {n : ℕ} (ψ : QubitHilbert (Fin n)) (S : StabilizerCode (Fin n)) :
    stateGroupDist ψ S =
      sInf {d : ℝ | ∃ φ : QubitHilbert (Fin n), ‖φ‖ = 1 ∧ φ ∈ S.codeSubspace ∧
        d = Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState φ)} := by rfl

/-! ### 5. Pauli projectors, post-measurement states, and ancilla padding -/

/-- The Pauli eigenspace projector $\frac{I + g}{2}$ (`main.tex:354`). -/
def pauliProj {n : ℕ} (g : PauliOp (Fin n)) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  (2⁻¹ : ℂ) • (1 + g.toMatrix)

theorem pauliProj_eq {n : ℕ} (g : PauliOp (Fin n)) :
    pauliProj g = (2⁻¹ : ℂ) • (1 + g.toMatrix) := by rfl

/-- The normalized post-measurement density matrix
$\frac{\sqrt{M} |\psi\rangle\langle\psi| \sqrt{M}}{\mathrm{tr}(M |\psi\rangle\langle\psi|)}$
after observing outcome `M` on pure state `ψ` (`main.tex:364-368`). -/
def postMeasureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  (((M * Cslib.Quantum.pureState ψ).trace.re : ℝ) : ℂ)⁻¹ •
    (CFC.sqrt M * Cslib.Quantum.pureState ψ * CFC.sqrt M)

theorem postMeasureState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    postMeasureState M ψ =
      (((M * Cslib.Quantum.pureState ψ).trace.re : ℝ) : ℂ)⁻¹ •
        (CFC.sqrt M * Cslib.Quantum.pureState ψ * CFC.sqrt M) := by rfl

/-- The ancilla-padded $n$-qubit state $|0\rangle^{\otimes r} \otimes |\phi\rangle$ for $r \le n$
and an $(n-r)$-qubit state $|\phi\rangle$ (`main.tex:316`). -/
def padZeroKet {n : ℕ} (r : ℕ) (hr : r ≤ n) (φ : QubitHilbert (Fin (n - r))) :
    QubitHilbert (Fin n) :=
  WithLp.toLp 2 fun x : Fin n → ZMod 2 ↦
    if ∀ i : Fin r, x (Fin.castLE hr i) = 0 then
      φ.ofLp fun j : Fin (n - r) ↦ x ⟨r + j.1, by omega⟩
    else 0

theorem padZeroKet_apply {n : ℕ} (r : ℕ) (hr : r ≤ n) (φ : QubitHilbert (Fin (n - r)))
    (x : Fin n → ZMod 2) :
    (padZeroKet r hr φ).ofLp x =
      if ∀ i : Fin r, x (Fin.castLE hr i) = 0 then
        φ.ofLp fun j : Fin (n - r) ↦ x ⟨r + j.1, by omega⟩
      else 0 := by rfl

theorem norm_padZeroKet {n : ℕ} (r : ℕ) (hr : r ≤ n) (φ : QubitHilbert (Fin (n - r))) :
    ‖padZeroKet r hr φ‖ = ‖φ‖ := by
  have hsq : ‖padZeroKet r hr φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : (Fin n → ZMod 2) ≃ (Fin r → ZMod 2) × (Fin (n - r) → ZMod 2) :=
      { toFun := fun x ↦ (fun i ↦ x (Fin.castLE hr i), fun j ↦ x ⟨r + j.1, by omega⟩)
        invFun := fun p k ↦
          if hk : k.1 < r then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - r, by omega⟩
        left_inv := fun x ↦ by
          ext k
          by_cases hk : k.1 < r
          · simp [hk]
          · simp only [hk, ↓reduceDIte]
            congr 1; ext; dsimp; omega
        right_inv := fun ⟨a, b⟩ ↦ by
          ext k
          · simp [k.2]
          · have hnot : ¬ (r + k.1 < r) := by omega
            simp [hnot] }
    rw [Fintype.sum_equiv e _ (fun p ↦
      if p.1 = 0 then ‖φ.ofLp p.2‖ ^ 2 else 0) (fun x ↦ by
        simp only [padZeroKet, e, Equiv.coe_fn_mk, funext_iff, Pi.zero_apply]
        split_ifs <;> simp)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin r → ZMod 2) (fun a _ ha ↦ by simp [ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  nlinarith [norm_nonneg (padZeroKet r hr φ), norm_nonneg φ]

/-! ### 6. Phase-insensitive intersection of stabilizer groups (`main.tex:422`) -/

/-- Phase-insensitive stabilizer intersection
$\mathcal{S} \cap \mathcal{T} = \{g \in \mathcal{G}_n : g \in \mathcal{S},\ g \in \mathcal{T}
\lor -g \in \mathcal{T}\}$ (`main.tex:422`). -/
def stabilizerInter {n : ℕ} (S T : StabilizerCode (Fin n)) : Set (PauliOp (Fin n)) :=
  {g : PauliOp (Fin n) | g ∈ S.stabilizer ∧ (g ∈ T.stabilizer ∨ PauliOp.negOne * g ∈ T.stabilizer)}

theorem mem_stabilizerInter_iff {n : ℕ} (S T : StabilizerCode (Fin n)) (g : PauliOp (Fin n)) :
    g ∈ stabilizerInter S T ↔
      g ∈ S.stabilizer ∧ (g ∈ T.stabilizer ∨ PauliOp.negOne * g ∈ T.stabilizer) := by exact Iff.rfl

theorem stabilizerInter_ne_one_iff_symplectic {n : ℕ} (S T : StabilizerCode (Fin n)) :
    stabilizerInter S T ≠ {1} ↔
      (S.symplecticSubspace ⊓ T.symplecticSubspace) ≠ ⊥ := by
  have h1mem : (1 : PauliOp (Fin n)) ∈ stabilizerInter S T :=
    ⟨S.stabilizer.one_mem, Or.inl T.stabilizer.one_mem⟩
  constructor
  · intro hne hbot
    apply hne
    ext g
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ h1mem⟩
    have hvS : g.symplecticVec ∈ S.symplecticSubspace :=
      S.mem_symplecticSubspace_iff.mpr ⟨g, hg.1, rfl⟩
    have hvT : g.symplecticVec ∈ T.symplecticSubspace := by
      rcases hg.2 with hT | hT
      · exact T.mem_symplecticSubspace_iff.mpr ⟨g, hT, rfl⟩
      · exact T.mem_symplecticSubspace_iff.mpr ⟨PauliOp.negOne * g, hT, by simp⟩
    have hv0 : g.symplecticVec = 0 := by
      have : g.symplecticVec ∈ (S.symplecticSubspace ⊓ T.symplecticSubspace) := ⟨hvS, hvT⟩
      rw [hbot] at this
      exact this
    exact S.eq_one_of_symplecticVec_eq_zero hg.1 hv0
  · intro hne heq
    apply hne
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvS, hvT⟩
    rcases S.mem_symplecticSubspace_iff.mp hvS with ⟨g, hgS, rfl⟩
    rcases T.mem_symplecticSubspace_iff.mp hvT with ⟨h, hhT, hhvec⟩
    have hgh : g = h ∨ PauliOp.negOne * g = h := by
      have hx : g.xVec = h.xVec := funext fun q ↦ by
        have hq := congrArg Prod.fst (congrFun hhvec q)
        simpa only [PauliOp.symplecticVec_apply] using hq.symm
      have hz : g.zVec = h.zVec := funext fun q ↦ by
        have hq := congrArg Prod.snd (congrFun hhvec q)
        simpa only [PauliOp.symplecticVec_apply] using hq.symm
      have hsq_g := congrArg PauliOp.phase (S.mul_self_eq_one hgS)
      have hsq_h := congrArg PauliOp.phase (T.mul_self_eq_one hhT)
      simp only [PauliOp.phase_mul, PauliOp.phase_one, hx, hz] at hsq_g hsq_h
      have hdiff : 2 * (g.phase - h.phase) = 0 := by linear_combination hsq_g - hsq_h
      have hcases : g.phase - h.phase = 0 ∨ g.phase - h.phase = 2 := by
        revert hdiff
        generalize g.phase - h.phase = d
        revert d; decide
      rcases hcases with hd | hd
      · left; ext
        · exact sub_eq_zero.mp hd
        · exact congrFun hx _
        · exact congrFun hz _
      · right; ext
        · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
            Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
            mul_zero, add_zero]
          have h22 : (2 : ZMod 4) + 2 = 0 := by decide
          have : g.phase = h.phase + 2 := eq_add_of_sub_eq' hd
          rw [this]; linear_combination h22
        · simp [hx]
        · simp [hz]
    have hg_inter : g ∈ stabilizerInter S T :=
      ⟨hgS, by rcases hgh with rfl | hneg <;> [exact Or.inl hhT; exact Or.inr (hneg ▸ hhT)]⟩
    rw [heq, Set.mem_singleton_iff] at hg_inter
    simp [hg_inter]

/-! ### 7. Cost-tracked classical computation -/

/-- A classical computation value paired with its explicit elementary-operation count. -/
structure Costed (α : Type*) where
  /-- Computed output value. -/
  val : α
  /-- Exact count of elementary bit/arithmetic operations executed. -/
  ops : ℕ

end

end Papers.arxiv_2308_07014
