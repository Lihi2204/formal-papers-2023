module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisca Vasconcelos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Panayotis Mertikopoulos, Georgios Piliouras, Michael I. Jordan, "A
   Quadratic Speedup in Finding Nash Equilibria of Quantum Zero-Sum Games", arXiv:2311.10859
   (v1), https://arxiv.org/abs/2311.10859, DOI: https://doi.org/10.22331/q-2025-05-06-1737.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenDuhamel
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_2311_10859.GameProperties
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Pauli Decomposition and Lipschitz Bounds for Quantum Zero-Sum Games (`arXiv:2311.10859v1`)

This module establishes the multi-qubit Pauli decomposition and Lipschitz continuity bounds for
the payoff gradient operator `F` of finite-valued quantum zero-sum games from Vasconcelos–
Vlatakis-Gkaragkounis–Mertikopoulos–Piliouras–Jordan (*A Quadratic Speedup in Finding Nash
Equilibria of Quantum Zero-Sum Games*, `arXiv:2311.10859v1`, Section 4 and Appendix C.2), proved
under standard Lean axioms:

- **Multi-qubit Pauli basis and gradient decomposition (Appendix C.2)**: single-qubit and
  `n`-qubit Pauli tensor products, Hilbert–Schmidt orthogonality, basis expansion, explicit Pauli
  expansions of `F_α` and `F_β`, and the Pauli cancellation proof of exact skew-symmetry;
- **Lipschitz continuity (`lemma:lipschitz`, Section 4 and Appendix C.2)**: sharp Frobenius
  `(F, F)` Lipschitz bounds (general and `d`-qubit `2^d ‖U‖`, `2^d`) and dimension-independent
  Schatten `(∞, 1)` Lipschitz bounds (`‖U‖_∞` and `1`).
-/

public section

namespace Papers.arxiv_2311_10859

open Matrix
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix.Norms.L2Operator

/-! ### Section 1: Pauli Basis and Multi-Qubit Gradient Decomposition -/

/-- The four single-qubit Pauli basis matrices `{I, X, Y, Z}` indexed by `Fin 4`. -/
def pauliBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => TauCeti.pauli ![1, 0, 0]
  | 2 => TauCeti.pauli ![0, 1, 0]
  | 3 => TauCeti.pauli ![0, 0, 1]

theorem pauliBasis_def (k : Fin 4) :
    pauliBasis k = match k with
      | 0 => 1
      | 1 => TauCeti.pauli ![1, 0, 0]
      | 2 => TauCeti.pauli ![0, 1, 0]
      | 3 => TauCeti.pauli ![0, 0, 1] := by
  fin_cases k <;> rfl

/-- Each single-qubit Pauli basis matrix is Hermitian. -/
theorem pauliBasis_isHermitian (k : Fin 4) : (pauliBasis k).IsHermitian := by
  fin_cases k
  · exact Matrix.isHermitian_one
  · exact TauCeti.isHermitian_pauli _
  · exact TauCeti.isHermitian_pauli _
  · exact TauCeti.isHermitian_pauli _

/-- Orthogonality of the single-qubit Pauli basis under the Hilbert–Schmidt inner product. -/
theorem trace_pauliBasis_mul_pauliBasis (j k : Fin 4) :
    ((pauliBasis j)ᴴ * pauliBasis k).trace = if j = k then (2 : ℂ) else 0 := by
  rw [(pauliBasis_isHermitian j).eq]
  fin_cases j <;> fin_cases k
  · simp [pauliBasis_def, Matrix.trace_one]
  · simp [pauliBasis_def, TauCeti.trace_pauli]
  · simp [pauliBasis_def, TauCeti.trace_pauli]
  · simp [pauliBasis_def, TauCeti.trace_pauli]
  · simp [pauliBasis_def, TauCeti.trace_pauli]
  · simp [pauliBasis_def, TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]
  · simp [pauliBasis_def, TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]
  · simp [pauliBasis_def, TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]
  · simp [pauliBasis_def, TauCeti.trace_pauli]
  · simp [pauliBasis_def, TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]
  · simp [pauliBasis_def, TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]
  · simp [pauliBasis_def, TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]
  · simp [pauliBasis_def, TauCeti.trace_pauli]
  · simp [pauliBasis_def, TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]
  · simp [pauliBasis_def, TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]
  · simp [pauliBasis_def, TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]

/-- An `n`-qubit Pauli tensor product `P_1 ⊗ ⋯ ⊗ P_n` on `QubitIdx n`. -/
def pauliTensor {n : ℕ} (P : Fin n → Fin 4) : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  Matrix.piKronecker fun i ↦ pauliBasis (P i)

theorem pauliTensor_def {n : ℕ} (P : Fin n → Fin 4) :
    pauliTensor P = Matrix.piKronecker fun i ↦ pauliBasis (P i) := by rfl

/-- The normalized Pauli coefficient `M̂(P) = 2⁻ⁿ Tr(Pᴴ M)` of an `n`-qubit matrix `M`. -/
noncomputable def pauliCoeff {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (P : Fin n → Fin 4) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ((pauliTensor P)ᴴ * M).trace

theorem pauliCoeff_def {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) (P : Fin n → Fin 4) :
    pauliCoeff M P = ((2 : ℂ) ^ n)⁻¹ * ((pauliTensor P)ᴴ * M).trace := by rfl

/-- Bipartite Pauli coefficient `Û(P, Q) = 2⁻⁽ⁿ⁺ᵐ⁾ Tr((P ⊗ Q)ᴴ U)` on `n + m` qubits. -/
noncomputable def pauliCoeffProd {n m : ℕ}
    (U : Matrix (QubitIdx n × QubitIdx m) (QubitIdx n × QubitIdx m) ℂ)
    (P : Fin n → Fin 4) (Q : Fin m → Fin 4) : ℂ :=
  ((2 : ℂ) ^ (n + m))⁻¹ * ((pauliTensor P ⊗ₖ pauliTensor Q)ᴴ * U).trace

theorem pauliCoeffProd_def {n m : ℕ}
    (U : Matrix (QubitIdx n × QubitIdx m) (QubitIdx n × QubitIdx m) ℂ)
    (P : Fin n → Fin 4) (Q : Fin m → Fin 4) :
    pauliCoeffProd U P Q =
      ((2 : ℂ) ^ (n + m))⁻¹ * ((pauliTensor P ⊗ₖ pauliTensor Q)ᴴ * U).trace := by rfl

/-- Every `n`-qubit Pauli tensor product is Hermitian. -/
theorem pauliTensor_isHermitian {n : ℕ} (P : Fin n → Fin 4) : (pauliTensor P).IsHermitian := by
  rw [pauliTensor_def]
  exact Matrix.IsHermitian.piKronecker fun i ↦ pauliBasis_isHermitian (P i)

/-- Orthogonality of `n`-qubit Pauli tensor products: `Tr(Pᴴ Q) = 2^n` if `P = Q`, else `0`. -/
theorem trace_pauliTensor_mul_pauliTensor {n : ℕ} (P Q : Fin n → Fin 4) :
    ((pauliTensor P)ᴴ * pauliTensor Q).trace = if P = Q then (2 : ℂ) ^ n else 0 := by
  rw [(pauliTensor_isHermitian P).eq, pauliTensor_def, pauliTensor_def,
    Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  have hterm : ∀ i : Fin n, (pauliBasis (P i) * pauliBasis (Q i)).trace =
      if P i = Q i then (2 : ℂ) else 0 := fun i ↦ by
    rw [← (pauliBasis_isHermitian (P i)).eq]
    exact trace_pauliBasis_mul_pauliBasis (P i) (Q i)
  simp_rw [hterm]
  by_cases hPQ : P = Q
  · subst hPQ
    simp
  · simp only [hPQ, ↓reduceIte]
    have hex : ∃ i : Fin n, P i ≠ Q i := by
      by_contra hall
      push Not at hall
      exact hPQ (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma linearIndependent_pauliTensor (n : ℕ) :
    LinearIndependent ℂ (pauliTensor (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc Q
  have h0 : ((pauliTensor Q)ᴴ * ∑ P : Fin n → Fin 4, c P • pauliTensor P).trace = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    trace_pauliTensor_mul_pauliTensor] at h0
  rw [Finset.sum_eq_single Q] at h0
  · simp only [↓reduceIte] at h0
    have hpow : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    exact (mul_eq_zero.mp h0).resolve_right hpow
  · intro P _ hPQ; simp [Ne.symm hPQ]
  · intro hQ; exact absurd (Finset.mem_univ Q) hQ

/-- Every `n`-qubit matrix expands uniquely in the Pauli tensor basis. -/
theorem eq_sum_pauliCoeff_smul_pauliTensor {n : ℕ} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    M = ∑ P : Fin n → Fin 4, pauliCoeff M P • pauliTensor P := by
  have hcard : Module.finrank ℂ (Matrix (QubitIdx n) (QubitIdx n) ℂ) =
      Fintype.card (Fin n → Fin 4) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, card_qubitIdx, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliTensor n) hcard.symm
  have hM : M = ∑ P : Fin n → Fin 4, b.repr M P • pauliTensor P := by
    simpa [b] using (b.sum_repr M).symm
  conv_lhs => rw [hM]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  congr 1
  have htr : ((pauliTensor P)ᴴ * M).trace = b.repr M P * (2 : ℂ) ^ n := by
    conv_lhs => rw [hM]
    simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      trace_pauliTensor_mul_pauliTensor]
    rw [Finset.sum_eq_single P]
    · simp
    · intro Q _ hQP; simp [Ne.symm hQP]
    · intro hP; exact absurd (Finset.mem_univ P) hP
  rw [pauliCoeff_def, htr]
  have hpow : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [hpow]

private lemma eq_sum_pauliCoeffProd_smul {n m : ℕ}
    (U : Matrix (QubitIdx n × QubitIdx m) (QubitIdx n × QubitIdx m) ℂ) :
    U = ∑ P : Fin n → Fin 4, ∑ Q : Fin m → Fin 4,
      pauliCoeffProd U P Q • (pauliTensor P ⊗ₖ pauliTensor Q) := by
  let f : (Fin n → Fin 4) × (Fin m → Fin 4) →
      Matrix (QubitIdx n × QubitIdx m) (QubitIdx n × QubitIdx m) ℂ :=
    fun p ↦ pauliTensor p.1 ⊗ₖ pauliTensor p.2
  have hortho : ∀ p q, ((f p)ᴴ * f q).trace =
      if p = q then (2 : ℂ) ^ (n + m) else 0 := fun p q ↦ by
    simp only [f, Matrix.conjTranspose_kronecker]
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_pauliTensor_mul_pauliTensor,
      trace_pauliTensor_mul_pauliTensor]
    by_cases hpq : p = q
    · subst hpq; simp [pow_add]
    · simp only [hpq, ↓reduceIte]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have h0 : ((f q)ᴴ * ∑ p, c p • f p).trace = 0 := by
      rw [hc, Matrix.mul_zero, Matrix.trace_zero]
    simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      hortho] at h0
    rw [Finset.sum_eq_single q] at h0
    · simp only [↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero (n + m) two_ne_zero)
    · intro p _ hpq; simp [Ne.symm hpq]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hcard : Module.finrank ℂ
        (Matrix (QubitIdx n × QubitIdx m) (QubitIdx n × QubitIdx m) ℂ) =
      Fintype.card ((Fin n → Fin 4) × (Fin m → Fin 4)) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod, Fintype.card_prod,
      card_qubitIdx, card_qubitIdx, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    have h4 : ∀ k : ℕ, 4 ^ k = 2 ^ k * 2 ^ k := fun k ↦ by
      rw [← mul_pow]; norm_num
    rw [h4 n, h4 m]
    ring
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard.symm
  have hU : U = ∑ p, b.repr U p • f p := by simpa [b] using (b.sum_repr U).symm
  rw [← Fintype.sum_prod_type']
  conv_lhs => rw [hU]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  have htr : ((f p)ᴴ * U).trace = b.repr U p * (2 : ℂ) ^ (n + m) := by
    conv_lhs => rw [hU]
    simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      hortho]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [pauliCoeffProd_def]
  change b.repr U p = ((2 : ℂ) ^ (n + m))⁻¹ * ((f p)ᴴ * U).trace
  rw [htr]
  have hpow : (2 : ℂ) ^ (n + m) ≠ 0 := pow_ne_zero (n + m) two_ne_zero
  field_simp [hpow]

private lemma partialTraceRight_sum {ι α β : Type*} [Fintype β]
    (s : Finset ι) (g : ι → Matrix (α × β) (α × β) ℂ) :
    (∑ i ∈ s, g i).partialTraceRight = ∑ i ∈ s, (g i).partialTraceRight := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Matrix.partialTraceRight_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Matrix.partialTraceRight_add, ih]

private lemma partialTraceLeft_sum {ι α β : Type*} [Fintype α]
    (s : Finset ι) (g : ι → Matrix (α × β) (α × β) ℂ) :
    (∑ i ∈ s, g i).partialTraceLeft = ∑ i ∈ s, (g i).partialTraceLeft := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Matrix.partialTraceLeft_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Matrix.partialTraceLeft_add, ih]

/-- Pauli decomposition of Alice's payoff gradient. -/
theorem QuantumZeroSumGame.aliceGrad_pauli_decomp {n m : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx n) (QubitIdx m) Ω)
    (β : Matrix (QubitIdx m) (QubitIdx m) ℂ) :
    G.aliceGrad β =
      ∑ P : Fin n → Fin 4, ∑ Q : Fin m → Fin 4,
        ((2 : ℂ) ^ m * star (pauliCoeffProd G.payoffObservable P Q) * pauliCoeff β Q) •
          (pauliTensor P)ᴴ := by
  rw [QuantumZeroSumGame.aliceGrad_def]
  conv_lhs => rw [eq_sum_pauliCoeffProd_smul G.payoffObservable]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
    Finset.sum_mul, Matrix.smul_mul]
  rw [partialTraceRight_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [partialTraceRight_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Matrix.partialTraceRight_smul, ← Matrix.mul_kronecker_mul, mul_one,
    Matrix.partialTraceRight_kronecker, smul_smul, pauliCoeff_def]
  congr 1
  have hpow : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  field_simp [hpow]

/-- Pauli decomposition of Bob's payoff gradient. -/
theorem QuantumZeroSumGame.bobGrad_pauli_decomp {n m : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx n) (QubitIdx m) Ω)
    (α : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    G.bobGrad α =
      -(∑ P : Fin n → Fin 4, ∑ Q : Fin m → Fin 4,
        ((2 : ℂ) ^ n * star (pauliCoeffProd G.payoffObservable P Q) * pauliCoeff α P) •
          (pauliTensor Q)ᴴ) := by
  rw [QuantumZeroSumGame.bobGrad_def]
  congr 1
  conv_lhs => rw [eq_sum_pauliCoeffProd_smul G.payoffObservable]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
    Finset.sum_mul, Matrix.smul_mul]
  rw [partialTraceLeft_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [partialTraceLeft_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Matrix.partialTraceLeft_smul, ← Matrix.mul_kronecker_mul, mul_one,
    Matrix.partialTraceLeft_kronecker, smul_smul, pauliCoeff_def]
  congr 1
  have hpow : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [hpow]

/-- Multi-qubit Pauli cancellation proof of exact skew-symmetry:
`Tr((F(X) - F(Y))₁ (X - Y)₁) + Tr((F(X) - F(Y))₂ (X - Y)₂) = 0`. -/
theorem QuantumZeroSumGame.trace_jointGrad_sub_mul_sub_eq_zero_pauli
    {n m : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx n) (QubitIdx m) Ω)
    (X Y : Matrix (QubitIdx n) (QubitIdx n) ℂ × Matrix (QubitIdx m) (QubitIdx m) ℂ) :
    ((G.jointGrad X - G.jointGrad Y).1 * (X - Y).1).trace +
      ((G.jointGrad X - G.jointGrad Y).2 * (X - Y).2).trace = 0 := by
  rw [← G.jointGrad_sub, G.jointGrad_fst, G.jointGrad_snd, G.aliceGrad_pauli_decomp,
    G.bobGrad_pauli_decomp, Matrix.neg_mul, Matrix.trace_neg, ← sub_eq_add_neg]
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  have h1 : ((pauliTensor P)ᴴ * (X - Y).1).trace = (2 : ℂ) ^ n * pauliCoeff (X - Y).1 P := by
    rw [pauliCoeff_def]
    have hpow : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    field_simp [hpow]
  have h2 : ((pauliTensor Q)ᴴ * (X - Y).2).trace = (2 : ℂ) ^ m * pauliCoeff (X - Y).2 Q := by
    rw [pauliCoeff_def]
    have hpow : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    field_simp [hpow]
  rw [h1, h2]
  ring

/-! ### Section 2: Lemma `lemma:lipschitz` — Frobenius `(F, F)` and Schatten `(∞, 1)` Bounds -/

section Lipschitz

variable {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype Ω]

private lemma schattenNorm_two_sq_eq_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    Matrix.schattenNorm 2 A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum,
    RCLike.re_eq_complex_re]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma schattenNorm_two_aliceGrad_le (G : QuantumZeroSumGame ιA ιB Ω)
    (β : Matrix ιB ιB ℂ) :
    Matrix.schattenNorm 2 (G.aliceGrad β) ≤
      Matrix.schattenNorm 2 G.payoffObservable * Matrix.schattenNorm 2 β := by
  have hsq : Matrix.schattenNorm 2 (G.aliceGrad β) ^ 2 ≤
      (Matrix.schattenNorm 2 G.payoffObservable * Matrix.schattenNorm 2 β) ^ 2 := by
    rw [mul_pow, schattenNorm_two_sq_eq_sum_norm_sq,
      ← Matrix.schattenNorm_conjTranspose (by norm_num : (0 : ℝ) < 2) G.payoffObservable,
      schattenNorm_two_sq_eq_sum_norm_sq, schattenNorm_two_sq_eq_sum_norm_sq]
    have hentry : ∀ i j : ιA,
        ‖G.aliceGrad β i j‖ ^ 2 ≤
          (∑ k : ιB, ∑ b : ιB, ‖G.payoffObservableᴴ (i, k) (j, b)‖ ^ 2) *
            (∑ b : ιB, ∑ k : ιB, ‖β b k‖ ^ 2) := fun i j ↦ by
      have hval : G.aliceGrad β i j =
          ∑ p : ιB × ιB, G.payoffObservableᴴ (i, p.1) (j, p.2) * β p.2 p.1 := by
        rw [QuantumZeroSumGame.aliceGrad_def, Matrix.partialTraceRight_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [hxj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hval]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ιB × ιB))
        (fun p ↦ ‖G.payoffObservableᴴ (i, p.1) (j, p.2)‖) (fun p ↦ ‖β p.2 p.1‖)
      have hnorm : ‖∑ p : ιB × ιB, G.payoffObservableᴴ (i, p.1) (j, p.2) * β p.2 p.1‖ ^ 2 ≤
          (∑ p : ιB × ιB, ‖G.payoffObservableᴴ (i, p.1) (j, p.2)‖ * ‖β p.2 p.1‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc ‖∑ p : ιB × ιB, G.payoffObservableᴴ (i, p.1) (j, p.2) * β p.2 p.1‖
            ≤ ∑ p : ιB × ιB, ‖G.payoffObservableᴴ (i, p.1) (j, p.2) * β p.2 p.1‖ :=
              norm_sum_le _ _
          _ = ∑ p : ιB × ιB, ‖G.payoffObservableᴴ (i, p.1) (j, p.2)‖ * ‖β p.2 p.1‖ := by
              simp_rw [norm_mul]
      refine le_trans hnorm (le_trans hcs ?_)
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm (s := (Finset.univ : Finset ιB)) (f := fun k b ↦ ‖β b k‖ ^ 2)]
    calc ∑ i : ιA, ∑ j : ιA, ‖G.aliceGrad β i j‖ ^ 2
        ≤ ∑ i : ιA, ∑ j : ιA,
            (∑ k : ιB, ∑ b : ιB, ‖G.payoffObservableᴴ (i, k) (j, b)‖ ^ 2) *
              (∑ b : ιB, ∑ k : ιB, ‖β b k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (∑ i : ιA, ∑ j : ιA, ∑ k : ιB, ∑ b : ιB, ‖G.payoffObservableᴴ (i, k) (j, b)‖ ^ 2) *
            (∑ b : ιB, ∑ k : ιB, ‖β b k‖ ^ 2) := by
          simp_rw [← Finset.sum_mul]
      _ = (∑ x : ιA × ιB, ∑ y : ιA × ιB, ‖G.payoffObservableᴴ x y‖ ^ 2) *
            (∑ b : ιB, ∑ k : ιB, ‖β b k‖ ^ 2) := by
          congr 1
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
  exact le_of_sq_le_sq hsq
    (mul_nonneg (Matrix.schattenNorm_nonneg 2 _) (Matrix.schattenNorm_nonneg 2 _))

private lemma schattenNorm_two_bobGrad_le (G : QuantumZeroSumGame ιA ιB Ω)
    (α : Matrix ιA ιA ℂ) :
    Matrix.schattenNorm 2 (G.bobGrad α) ≤
      Matrix.schattenNorm 2 G.payoffObservable * Matrix.schattenNorm 2 α := by
  have hsq : Matrix.schattenNorm 2 (G.bobGrad α) ^ 2 ≤
      (Matrix.schattenNorm 2 G.payoffObservable * Matrix.schattenNorm 2 α) ^ 2 := by
    rw [mul_pow, schattenNorm_two_sq_eq_sum_norm_sq,
      ← Matrix.schattenNorm_conjTranspose (by norm_num : (0 : ℝ) < 2) G.payoffObservable,
      schattenNorm_two_sq_eq_sum_norm_sq, schattenNorm_two_sq_eq_sum_norm_sq]
    have hentry : ∀ i j : ιB,
        ‖G.bobGrad α i j‖ ^ 2 ≤
          (∑ k : ιA, ∑ a : ιA, ‖G.payoffObservableᴴ (k, i) (a, j)‖ ^ 2) *
            (∑ a : ιA, ∑ k : ιA, ‖α a k‖ ^ 2) := fun i j ↦ by
      have hval : G.bobGrad α i j =
          -(∑ p : ιA × ιA, G.payoffObservableᴴ (p.1, i) (p.2, j) * α p.2 p.1) := by
        rw [QuantumZeroSumGame.bobGrad_def, Matrix.neg_apply, Matrix.partialTraceLeft_apply,
          Fintype.sum_prod_type]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro y _ hyj; simp [hyj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hval, norm_neg]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ιA × ιA))
        (fun p ↦ ‖G.payoffObservableᴴ (p.1, i) (p.2, j)‖) (fun p ↦ ‖α p.2 p.1‖)
      have hnorm : ‖∑ p : ιA × ιA, G.payoffObservableᴴ (p.1, i) (p.2, j) * α p.2 p.1‖ ^ 2 ≤
          (∑ p : ιA × ιA, ‖G.payoffObservableᴴ (p.1, i) (p.2, j)‖ * ‖α p.2 p.1‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc ‖∑ p : ιA × ιA, G.payoffObservableᴴ (p.1, i) (p.2, j) * α p.2 p.1‖
            ≤ ∑ p : ιA × ιA, ‖G.payoffObservableᴴ (p.1, i) (p.2, j) * α p.2 p.1‖ :=
              norm_sum_le _ _
          _ = ∑ p : ιA × ιA, ‖G.payoffObservableᴴ (p.1, i) (p.2, j)‖ * ‖α p.2 p.1‖ := by
              simp_rw [norm_mul]
      refine le_trans hnorm (le_trans hcs ?_)
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm (s := (Finset.univ : Finset ιA)) (f := fun k a ↦ ‖α a k‖ ^ 2)]
    calc ∑ i : ιB, ∑ j : ιB, ‖G.bobGrad α i j‖ ^ 2
        ≤ ∑ i : ιB, ∑ j : ιB,
            (∑ k : ιA, ∑ a : ιA, ‖G.payoffObservableᴴ (k, i) (a, j)‖ ^ 2) *
              (∑ a : ιA, ∑ k : ιA, ‖α a k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (∑ i : ιB, ∑ j : ιB, ∑ k : ιA, ∑ a : ιA, ‖G.payoffObservableᴴ (k, i) (a, j)‖ ^ 2) *
            (∑ a : ιA, ∑ k : ιA, ‖α a k‖ ^ 2) := by
          simp_rw [← Finset.sum_mul]
      _ = (∑ x : ιA × ιB, ∑ y : ιA × ιB, ‖G.payoffObservableᴴ x y‖ ^ 2) *
            (∑ a : ιA, ∑ k : ιA, ‖α a k‖ ^ 2) := by
          congr 1
          simp only [Fintype.sum_prod_type]
          calc ∑ i : ιB, ∑ j : ιB, ∑ k : ιA, ∑ a : ιA, ‖G.payoffObservableᴴ (k, i) (a, j)‖ ^ 2
              = ∑ i : ιB, ∑ k : ιA, ∑ j : ιB, ∑ a : ιA,
                  ‖G.payoffObservableᴴ (k, i) (a, j)‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                exact Finset.sum_comm
            _ = ∑ k : ιA, ∑ i : ιB, ∑ j : ιB, ∑ a : ιA,
                  ‖G.payoffObservableᴴ (k, i) (a, j)‖ ^ 2 := Finset.sum_comm
            _ = ∑ k : ιA, ∑ i : ιB, ∑ a : ιA, ∑ j : ιB,
                  ‖G.payoffObservableᴴ (k, i) (a, j)‖ ^ 2 := by
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
                exact Finset.sum_comm
  exact le_of_sq_le_sq hsq
    (mul_nonneg (Matrix.schattenNorm_nonneg 2 _) (Matrix.schattenNorm_nonneg 2 _))

/-- Frobenius-norm Lipschitz bound for `F`:
`‖F(Z) - F(Z')‖_F ≤ ‖U‖_2 * ‖Z - Z'‖_F`. -/
theorem QuantumZeroSumGame.jointFrobNorm_jointGrad_sub_le (G : QuantumZeroSumGame ιA ιB Ω)
    (Z Z' : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointFrobNorm (G.jointGrad Z - G.jointGrad Z') ≤
      Matrix.schattenNorm 2 G.payoffObservable * jointFrobNorm (Z - Z') := by
  rw [← G.jointGrad_sub, jointFrobNorm_def, jointFrobNorm_def, jointFrobNormSq_def,
    jointFrobNormSq_def, G.jointGrad_fst, G.jointGrad_snd]
  have h1 : Matrix.schattenNorm 2 (G.aliceGrad (Z - Z').2) ^ 2 ≤
      Matrix.schattenNorm 2 G.payoffObservable ^ 2 * Matrix.schattenNorm 2 (Z - Z').2 ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 _) (schattenNorm_two_aliceGrad_le G _) 2
  have h2 : Matrix.schattenNorm 2 (G.bobGrad (Z - Z').1) ^ 2 ≤
      Matrix.schattenNorm 2 G.payoffObservable ^ 2 * Matrix.schattenNorm 2 (Z - Z').1 ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 _) (schattenNorm_two_bobGrad_le G _) 2
  calc Real.sqrt (Matrix.schattenNorm 2 (G.aliceGrad (Z - Z').2) ^ 2 +
          Matrix.schattenNorm 2 (G.bobGrad (Z - Z').1) ^ 2)
      ≤ Real.sqrt (Matrix.schattenNorm 2 G.payoffObservable ^ 2 *
          (Matrix.schattenNorm 2 (Z - Z').1 ^ 2 + Matrix.schattenNorm 2 (Z - Z').2 ^ 2)) := by
        refine Real.sqrt_le_sqrt ?_; linarith
    _ = Matrix.schattenNorm 2 G.payoffObservable *
          Real.sqrt (Matrix.schattenNorm 2 (Z - Z').1 ^ 2 +
            Matrix.schattenNorm 2 (Z - Z').2 ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Matrix.schattenNorm_nonneg 2 _)]

/-- Bound on the Hilbert–Schmidt norm of `U` in terms of dimension and spectral norm. -/
theorem QuantumZeroSumGame.schattenNorm_two_payoffObservable_le (G : QuantumZeroSumGame ιA ιB Ω) :
    Matrix.schattenNorm 2 G.payoffObservable ≤
      Real.sqrt ((Fintype.card ιA : ℝ) * Fintype.card ιB) * ‖G.payoffObservable‖ := by
  have h := Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm (by norm_num : (0 : ℝ) < 2)
    G.payoffObservable
  rwa [Fintype.card_prod, Nat.cast_mul, ← Real.sqrt_eq_rpow] at h

/-- Dimension bound on the Hilbert–Schmidt norm of `U`. -/
theorem QuantumZeroSumGame.schattenNorm_two_payoffObservable_le_sqrt_card
    (G : QuantumZeroSumGame ιA ιB Ω) :
    Matrix.schattenNorm 2 G.payoffObservable ≤
      Real.sqrt ((Fintype.card ιA : ℝ) * Fintype.card ιB) := by
  calc Matrix.schattenNorm 2 G.payoffObservable
      ≤ Real.sqrt ((Fintype.card ιA : ℝ) * Fintype.card ιB) * ‖G.payoffObservable‖ :=
        G.schattenNorm_two_payoffObservable_le
    _ ≤ Real.sqrt ((Fintype.card ιA : ℝ) * Fintype.card ιB) * 1 :=
        mul_le_mul_of_nonneg_left G.l2_opNorm_payoffObservable_le_one (Real.sqrt_nonneg _)
    _ = Real.sqrt ((Fintype.card ιA : ℝ) * Fintype.card ιB) := mul_one _

/-- Multi-qubit Frobenius Lipschitz bound (`lemma:lipschitz`):
`‖F(Z) - F(Z')‖_F ≤ 2^d ‖U‖ ‖Z - Z'‖_F`. -/
theorem QuantumZeroSumGame.jointFrobNorm_jointGrad_sub_le_qubit {d : ℕ}
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω)
    (Z Z' : Matrix (QubitIdx d) (QubitIdx d) ℂ × Matrix (QubitIdx d) (QubitIdx d) ℂ) :
    jointFrobNorm (G.jointGrad Z - G.jointGrad Z') ≤
      (2 : ℝ) ^ d * ‖G.payoffObservable‖ * jointFrobNorm (Z - Z') := by
  have hU : Matrix.schattenNorm 2 G.payoffObservable ≤ (2 : ℝ) ^ d * ‖G.payoffObservable‖ := by
    have h := G.schattenNorm_two_payoffObservable_le
    rw [card_qubitIdx, Nat.cast_pow, Nat.cast_ofNat, ← sq, Real.sqrt_sq (by positivity)] at h
    exact h
  exact (G.jointFrobNorm_jointGrad_sub_le Z Z').trans
    (mul_le_mul_of_nonneg_right hU (jointFrobNorm_nonneg _))

/-- Multi-qubit Frobenius Lipschitz bound with `‖U‖ ≤ 1`:
`‖F(Z) - F(Z')‖_F ≤ 2^d ‖Z - Z'‖_F`. -/
theorem QuantumZeroSumGame.jointFrobNorm_jointGrad_sub_le_two_pow_qubit {d : ℕ}
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω)
    (Z Z' : Matrix (QubitIdx d) (QubitIdx d) ℂ × Matrix (QubitIdx d) (QubitIdx d) ℂ) :
    jointFrobNorm (G.jointGrad Z - G.jointGrad Z') ≤ (2 : ℝ) ^ d * jointFrobNorm (Z - Z') := by
  calc jointFrobNorm (G.jointGrad Z - G.jointGrad Z')
      ≤ (2 : ℝ) ^ d * ‖G.payoffObservable‖ * jointFrobNorm (Z - Z') :=
        G.jointFrobNorm_jointGrad_sub_le_qubit Z Z'
    _ ≤ (2 : ℝ) ^ d * 1 * jointFrobNorm (Z - Z') := by
        refine mul_le_mul_of_nonneg_right ?_ (jointFrobNorm_nonneg _)
        exact mul_le_mul_of_nonneg_left G.l2_opNorm_payoffObservable_le_one (by positivity)
    _ = (2 : ℝ) ^ d * jointFrobNorm (Z - Z') := by rw [mul_one]

private lemma l2_opNorm_leftTensorLift_le {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (y : EuclideanSpace ℂ m) :
    ‖Matrix.of (fun (p : m × n) (l : n) ↦ y p.1 * (1 : Matrix n n ℂ) p.2 l)‖ ≤ ‖y‖ := by
  let Y : Matrix (m × n) n ℂ :=
    Matrix.of fun (p : m × n) (l : n) ↦ y p.1 * (1 : Matrix n n ℂ) p.2 l
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun v ↦ ?_
  have hsq : ‖Y.toEuclideanLin v‖ ^ 2 = ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hval : (Y.toEuclideanLin v) (i, k) = y i * v k := by
      change (Y *ᵥ v.ofLp) (i, k) = y i * v k
      simp only [Matrix.mulVec, dotProduct, Y, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hval, norm_mul, mul_pow]
  have hle : ‖Y.toEuclideanLin v‖ ^ 2 ≤ (‖y‖ * ‖v‖) ^ 2 := by rw [mul_pow, hsq]
  exact le_of_sq_le_sq hle (mul_nonneg (norm_nonneg y) (norm_nonneg v))

private lemma l2_opNorm_rightTensorLift_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (y : EuclideanSpace ℂ n) :
    ‖Matrix.of (fun (p : m × n) (l : m) ↦ (1 : Matrix m m ℂ) p.1 l * y p.2)‖ ≤ ‖y‖ := by
  let Y : Matrix (m × n) m ℂ :=
    Matrix.of fun (p : m × n) (l : m) ↦ (1 : Matrix m m ℂ) p.1 l * y p.2
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun v ↦ ?_
  have hsq : ‖Y.toEuclideanLin v‖ ^ 2 = ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hval : (Y.toEuclideanLin v) (i, k) = y k * v i := by
      change (Y *ᵥ v.ofLp) (i, k) = y k * v i
      simp only [Matrix.mulVec, dotProduct, Y, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hval, norm_mul, mul_pow]
  have hle : ‖Y.toEuclideanLin v‖ ^ 2 ≤ (‖y‖ * ‖v‖) ^ 2 := by rw [mul_pow, hsq]
  exact le_of_sq_le_sq hle (mul_nonneg (norm_nonneg y) (norm_nonneg v))

private lemma l2_opNorm_le_of_inner_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : EuclideanSpace ℂ n, ‖⟪x, A.toEuclideanLin y⟫_ℂ‖ ≤ c * ‖x‖ * ‖y‖) :
    ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun y ↦ ?_
  change ‖A.toEuclideanLin y‖ ≤ c * ‖y‖
  by_cases hAy : A.toEuclideanLin y = 0
  · rw [hAy, norm_zero]; exact mul_nonneg hc (norm_nonneg y)
  · have hpos : 0 < ‖A.toEuclideanLin y‖ := norm_pos_iff.mpr hAy
    have h1 := h (A.toEuclideanLin y) y
    have hnorm : ‖⟪A.toEuclideanLin y, A.toEuclideanLin y⟫_ℂ‖ =
        ‖A.toEuclideanLin y‖ * ‖A.toEuclideanLin y‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), sq]
    rw [hnorm] at h1
    nlinarith

/-- Spectral-to-trace-norm Lipschitz bound for Alice's gradient:
`‖F_α(β)‖_∞ ≤ ‖U‖_∞ * ‖β‖_1`. -/
theorem QuantumZeroSumGame.l2_opNorm_aliceGrad_le (G : QuantumZeroSumGame ιA ιB Ω)
    (β : Matrix ιB ιB ℂ) :
    ‖G.aliceGrad β‖ ≤ ‖G.payoffObservable‖ * Matrix.schattenNorm 1 β := by
  refine l2_opNorm_le_of_inner_le
    (mul_nonneg (norm_nonneg _) (Matrix.schattenNorm_nonneg 1 _)) fun x y ↦ ?_
  let R : Matrix ιA ιA ℂ := Matrix.of fun i j ↦ y i * star (x j)
  have hinner : ⟪x, (G.aliceGrad β).toEuclideanLin y⟫_ℂ = (G.aliceGrad β * R).trace := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (G.aliceGrad β *ᵥ y.ofLp) ⬝ᵥ star x.ofLp = (G.aliceGrad β * R).trace
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, R,
      Matrix.of_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact mul_assoc _ _ _
  have htr : (G.aliceGrad β * R).trace = (G.payoffObservableᴴ * (R ⊗ₖ β)).trace := by
    rw [QuantumZeroSumGame.aliceGrad_def, ← Matrix.partialTraceRight_mul_kronecker_one,
      Matrix.trace_partialTraceRight, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, one_mul,
      mul_one]
  let Y : Matrix (ιA × ιB) ιB ℂ :=
    Matrix.of fun (p : ιA × ιB) (l : ιB) ↦ y p.1 * (1 : Matrix ιB ιB ℂ) p.2 l
  let X : Matrix (ιA × ιB) ιB ℂ :=
    Matrix.of fun (p : ιA × ιB) (l : ιB) ↦ x p.1 * (1 : Matrix ιB ιB ℂ) p.2 l
  have hfac : R ⊗ₖ β = Y * β * Xᴴ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kroneckerMap_apply, R, Matrix.of_apply, Matrix.mul_apply, Y, X,
      Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]
        ring
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro a _ hal; simp [Ne.symm hal]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hY : ‖Y‖ ≤ ‖y‖ := l2_opNorm_leftTensorLift_le y
  have hX : ‖Xᴴ‖ ≤ ‖x‖ := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_opNorm_leftTensorLift_le x
  rw [hinner, htr, hfac]
  calc ‖(G.payoffObservableᴴ * (Y * β * Xᴴ)).trace‖
      ≤ Matrix.schattenNorm 1 (G.payoffObservableᴴ * (Y * β * Xᴴ)) :=
        Matrix.norm_trace_le_schattenNorm_one _
    _ ≤ ‖G.payoffObservableᴴ‖ * Matrix.schattenNorm 1 (Y * β * Xᴴ) :=
        Matrix.schattenNorm_mul_le_l2_opNorm_mul one_pos _ _
    _ = ‖G.payoffObservable‖ * Matrix.schattenNorm 1 (Y * β * Xᴴ) := by
        rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ ‖G.payoffObservable‖ * (Matrix.schattenNorm 1 (Y * β) * ‖Xᴴ‖) :=
        mul_le_mul_of_nonneg_left
          (Matrix.schattenNorm_mul_le_mul_l2_opNorm one_pos _ _) (norm_nonneg _)
    _ ≤ ‖G.payoffObservable‖ * ((‖Y‖ * Matrix.schattenNorm 1 β) * ‖Xᴴ‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (Matrix.schattenNorm_mul_le_l2_opNorm_mul one_pos _ _) (norm_nonneg _))
          (norm_nonneg _)
    _ ≤ ‖G.payoffObservable‖ * ((‖y‖ * Matrix.schattenNorm 1 β) * ‖x‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hY (Matrix.schattenNorm_nonneg 1 _)) hX
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Matrix.schattenNorm_nonneg 1 _))
    _ = ‖G.payoffObservable‖ * Matrix.schattenNorm 1 β * ‖x‖ * ‖y‖ := by ring

/-- Spectral-to-trace-norm Lipschitz bound for Bob's gradient:
`‖F_β(α)‖_∞ ≤ ‖U‖_∞ * ‖α‖_1`. -/
theorem QuantumZeroSumGame.l2_opNorm_bobGrad_le (G : QuantumZeroSumGame ιA ιB Ω)
    (α : Matrix ιA ιA ℂ) :
    ‖G.bobGrad α‖ ≤ ‖G.payoffObservable‖ * Matrix.schattenNorm 1 α := by
  refine l2_opNorm_le_of_inner_le
    (mul_nonneg (norm_nonneg _) (Matrix.schattenNorm_nonneg 1 _)) fun x y ↦ ?_
  let R : Matrix ιB ιB ℂ := Matrix.of fun i j ↦ y i * star (x j)
  have hinner : ⟪x, (G.bobGrad α).toEuclideanLin y⟫_ℂ = (G.bobGrad α * R).trace := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (G.bobGrad α *ᵥ y.ofLp) ⬝ᵥ star x.ofLp = (G.bobGrad α * R).trace
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, R,
      Matrix.of_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact mul_assoc _ _ _
  have htr : (G.bobGrad α * R).trace = -(G.payoffObservableᴴ * (α ⊗ₖ R)).trace := by
    rw [QuantumZeroSumGame.bobGrad_def, Matrix.neg_mul, Matrix.trace_neg,
      ← Matrix.partialTraceLeft_mul_one_kronecker, Matrix.trace_partialTraceLeft,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  let Y : Matrix (ιA × ιB) ιA ℂ :=
    Matrix.of fun (p : ιA × ιB) (l : ιA) ↦ (1 : Matrix ιA ιA ℂ) p.1 l * y p.2
  let X : Matrix (ιA × ιB) ιA ℂ :=
    Matrix.of fun (p : ιA × ιB) (l : ιA) ↦ (1 : Matrix ιA ιA ℂ) p.1 l * x p.2
  have hfac : α ⊗ₖ R = Y * α * Xᴴ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kroneckerMap_apply, R, Matrix.of_apply, Matrix.mul_apply, Y, X,
      Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul]
        ring
      · intro b _ hbi; simp [Ne.symm hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro a _ haj; simp [Ne.symm haj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hY : ‖Y‖ ≤ ‖y‖ := l2_opNorm_rightTensorLift_le y
  have hX : ‖Xᴴ‖ ≤ ‖x‖ := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_opNorm_rightTensorLift_le x
  rw [hinner, htr, norm_neg, hfac]
  calc ‖(G.payoffObservableᴴ * (Y * α * Xᴴ)).trace‖
      ≤ Matrix.schattenNorm 1 (G.payoffObservableᴴ * (Y * α * Xᴴ)) :=
        Matrix.norm_trace_le_schattenNorm_one _
    _ ≤ ‖G.payoffObservableᴴ‖ * Matrix.schattenNorm 1 (Y * α * Xᴴ) :=
        Matrix.schattenNorm_mul_le_l2_opNorm_mul one_pos _ _
    _ = ‖G.payoffObservable‖ * Matrix.schattenNorm 1 (Y * α * Xᴴ) := by
        rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ ‖G.payoffObservable‖ * (Matrix.schattenNorm 1 (Y * α) * ‖Xᴴ‖) :=
        mul_le_mul_of_nonneg_left
          (Matrix.schattenNorm_mul_le_mul_l2_opNorm one_pos _ _) (norm_nonneg _)
    _ ≤ ‖G.payoffObservable‖ * ((‖Y‖ * Matrix.schattenNorm 1 α) * ‖Xᴴ‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (Matrix.schattenNorm_mul_le_l2_opNorm_mul one_pos _ _) (norm_nonneg _))
          (norm_nonneg _)
    _ ≤ ‖G.payoffObservable‖ * ((‖y‖ * Matrix.schattenNorm 1 α) * ‖x‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hY (Matrix.schattenNorm_nonneg 1 _)) hX
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Matrix.schattenNorm_nonneg 1 _))
    _ = ‖G.payoffObservable‖ * Matrix.schattenNorm 1 α * ‖x‖ * ‖y‖ := by ring

/-- Schatten `(∞, 1)` Lipschitz bound for `F` (`lemma:lipschitz`):
`‖F(Z) - F(Z')‖_(∞) ≤ ‖U‖_∞ * ‖Z - Z'‖_(1)`. -/
theorem QuantumZeroSumGame.jointOpNorm_jointGrad_sub_le (G : QuantumZeroSumGame ιA ιB Ω)
    (Z Z' : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointOpNorm (G.jointGrad Z - G.jointGrad Z') ≤
      ‖G.payoffObservable‖ * jointSchattenOneNorm (Z - Z') := by
  rw [← G.jointGrad_sub, jointOpNorm_def, jointSchattenOneNorm_def,
    G.jointGrad_fst, G.jointGrad_snd]
  have h1 : ‖G.aliceGrad (Z - Z').2‖ ^ 2 ≤
      ‖G.payoffObservable‖ ^ 2 * Matrix.schattenNorm 1 (Z - Z').2 ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (G.l2_opNorm_aliceGrad_le _) 2
  have h2 : ‖G.bobGrad (Z - Z').1‖ ^ 2 ≤
      ‖G.payoffObservable‖ ^ 2 * Matrix.schattenNorm 1 (Z - Z').1 ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (G.l2_opNorm_bobGrad_le _) 2
  calc Real.sqrt (‖G.aliceGrad (Z - Z').2‖ ^ 2 + ‖G.bobGrad (Z - Z').1‖ ^ 2)
      ≤ Real.sqrt (‖G.payoffObservable‖ ^ 2 *
          (Matrix.schattenNorm 1 (Z - Z').1 ^ 2 + Matrix.schattenNorm 1 (Z - Z').2 ^ 2)) := by
        refine Real.sqrt_le_sqrt ?_; linarith
    _ = ‖G.payoffObservable‖ *
          Real.sqrt (Matrix.schattenNorm 1 (Z - Z').1 ^ 2 +
            Matrix.schattenNorm 1 (Z - Z').2 ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Dimension-independent Schatten `(∞, 1)` Lipschitz bound with `‖U‖ ≤ 1`:
`‖F(Z) - F(Z')‖_(∞) ≤ ‖Z - Z'‖_(1)`. -/
theorem QuantumZeroSumGame.jointOpNorm_jointGrad_sub_le_one (G : QuantumZeroSumGame ιA ιB Ω)
    (Z Z' : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointOpNorm (G.jointGrad Z - G.jointGrad Z') ≤ jointSchattenOneNorm (Z - Z') := by
  calc jointOpNorm (G.jointGrad Z - G.jointGrad Z')
      ≤ ‖G.payoffObservable‖ * jointSchattenOneNorm (Z - Z') :=
        G.jointOpNorm_jointGrad_sub_le Z Z'
    _ ≤ 1 * jointSchattenOneNorm (Z - Z') :=
        mul_le_mul_of_nonneg_right G.l2_opNorm_payoffObservable_le_one
          (jointSchattenOneNorm_nonneg _)
    _ = jointSchattenOneNorm (Z - Z') := one_mul _

end Lipschitz

end Papers.arxiv_2311_10859

end
