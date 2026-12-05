module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Yao, Waleed Abu Laban, Christian
   Häger, Alexandre Graell i Amat, Henry D. Pfister, "Belief Propagation Decoding of Quantum
   LDPC Codes with Guided Decimation", arXiv:2312.10950 (v1), https://arxiv.org/abs/2312.10950v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.QuantumCode.CSSCode
public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Tactic.FinCases

/-!
# Preliminaries: Binary Linear Codes, Stabilizer Formalism, CSS Codes, and Syndrome Decoding

This module formalizes Sections 2.1–2.3 of Yao, Abu Laban, Häger,
Graell i Amat, and Pfister, *Belief Propagation Decoding of Quantum LDPC Codes with Guided
Decimation* (`arXiv:2312.10950v1`), under standard Lean axioms on top of canonical `TauCeti`
and `PaperLib` carriers (`TauCeti.LinearCode`, `Matrix.pauliI`/`X`/`Z`/`Y`, `Matrix.pauliOp`,
`Matrix.pauliGroup`, `QuantumCode.symplecticPairing`, `QuantumCode.IsStabilizerSubgroup`,
`QuantumCode.stabilizerCodespace`, `QuantumCode.stabilizerMinDist`, `QuantumCode.IsCSSPair`,
`QuantumCode.cssStabilizerSubgroup`, `QuantumCode.cssSyndrome`, and `QuantumCode.cssMinDist`).

## Main declarations

* **Section 2.1 — Binary Linear Codes and Classical Syndrome Decoding**:
  * `Papers.arxiv_2312_10950.classicalSyndrome`, `Papers.arxiv_2312_10950.syndromeCoset`,
    `Papers.arxiv_2312_10950.classicalSyndrome_add_of_mem_checkedBy`,
    `Papers.arxiv_2312_10950.isCosetLeader_checkedBy_iff_forall_mem_syndromeCoset`.
* **Section 2.2 — Pauli Operators, Symplectic Formalism, Stabilizer and CSS Codes**:
  * Single-qubit Pauli Hermiticity and complex matrix basis (`pauliBasisMatrix`,
    `linearIndependent_pauliBasisMatrix`, `span_pauliBasisMatrix_eq_top`), $n$-qubit Pauli
    Kronecker formula (`pauliOp_eq_piKronecker_pow`), multiplication and commutation phase laws
    (`pauliOp_mul_eq`, `pauliOp_comm_phase`), and symplectic matrix `symplecticLambda`.
  * Stabilizer matrix `stabilizerMatrix`, commutativity `symplecticCommuteCondition`
    ($H \Lambda H^T = 0$), symplectic stabilizer subspace `stabilizerSubspace`, symplectic
    normalizer `symplecticNormalizer`, code-space dimension (`finrank_stabilizerCodespace_eq_pow`),
    minimum stabilizer weight `minStabilizerWeight`, and degeneracy `IsDegenerateStabilizerCode`.
  * CSS parity-check blocks `cssHx`, `cssHz`, commutativity equivalence with
    `QuantumCode.IsCSSPair G2 H1` and `G2.generatedBy ≤ H1.checkedBy`, and CSS stabilizer
    subspace/normalizer characterizations.
* **Section 2.3 — Syndrome Decoding, Error Classification, and Decoding Outcomes**:
  * `pauliSyndrome`, `pauliSyndrome_eq_vecMul_symplecticLambda_mul_transpose`,
    `pauliSyndrome_css_eq_cssSyndrome`, error categories `IsDetectableError`,
    `IsUndetectableError`, `IsDegenerateError`, `IsLogicalError`, and decoding outcome
    classification `DecodingOutcome`, `classifyDecodingOutcome`, `IsSuccessfulDecoding`.

## Source correspondence

* Section 2.1 (lines 170–195, Eq. (1)): `classicalSyndrome`, `syndromeCoset`,
  `classicalSyndrome_add_of_mem_checkedBy`, `isCosetLeader_checkedBy_iff_forall_mem_syndromeCoset`.
* Section 2.2 (lines 196–300, Eqs. (2)–(11)): `pauliBasisMatrix`, `pauliOp_eq_piKronecker_pow`,
  `symplecticLambda`, `stabilizerMatrix`, `symplecticCommuteCondition`, `stabilizerSubspace`,
  `symplecticNormalizer`, `finrank_stabilizerCodespace_eq_pow`, `minStabilizerWeight`,
  `IsDegenerateStabilizerCode`, `cssHx`, `cssHz`.
* Section 2.3 (lines 301–409, Eqs. (12)–(14)): `pauliSyndrome`, `IsDetectableError`,
  `IsUndetectableError`, `IsDegenerateError`, `IsLogicalError`, `DecodingOutcome`,
  `classifyDecodingOutcome`, `IsSuccessfulDecoding`.

## Formalization notes

None in Sections 2.1–2.3.
-/

public section
noncomputable section

open Finset Function Matrix PaperLib PaperLib.QuantumCode QuantumCode Set
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2312_10950

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl
@[simp] private lemma zmod2_one_add_one : (1 + 1 : ZMod 2) = 0 := rfl

/-! ### 1. Binary Linear Codes and Classical Syndrome Decoding (Section 2.1) -/

section BinaryLinearCodes

variable {r : Type*} {n : ℕ}

/-- Classical syndrome vector $s = H y \in \mathbb{F}_2^r$ of a binary vector $y \in \mathbb{F}_2^n$
with respect to a parity-check matrix $H \in \mathbb{F}_2^{r \times n}$. -/
def classicalSyndrome (H : Matrix r (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) : r → ZMod 2 :=
  H.mulVec y

theorem classicalSyndrome_def (H : Matrix r (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    classicalSyndrome H y = H.mulVec y := by rfl

@[simp, grind =]
theorem classicalSyndrome_apply (H : Matrix r (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) (i : r) :
    classicalSyndrome H y i = H.row i ⬝ᵥ y := by rfl

@[simp]
theorem classicalSyndrome_zero (H : Matrix r (Fin n) (ZMod 2)) :
    classicalSyndrome H 0 = 0 := by
  simp [classicalSyndrome_def]

theorem classicalSyndrome_add (H : Matrix r (Fin n) (ZMod 2)) (x z : Fin n → ZMod 2) :
    classicalSyndrome H (x + z) = classicalSyndrome H x + classicalSyndrome H z := by
  simp [classicalSyndrome_def, Matrix.mulVec_add]

theorem classicalSyndrome_eq_zero_iff_mem_checkedBy
    (H : Matrix r (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    classicalSyndrome H x = 0 ↔ x ∈ H.checkedBy := by
  rw [classicalSyndrome_def, Matrix.mem_checkedBy_iff]

/-- Equation (1): for any codeword $x \in \mathcal{C} = \ker(H)$ and error vector $z$, the received
vector $y = x + z$ has syndrome $H(x + z) = H z$. -/
theorem classicalSyndrome_add_of_mem_checkedBy (H : Matrix r (Fin n) (ZMod 2))
    {x : Fin n → ZMod 2} (hx : x ∈ H.checkedBy) (z : Fin n → ZMod 2) :
    classicalSyndrome H (x + z) = classicalSyndrome H z := by
  rw [classicalSyndrome_add, (classicalSyndrome_eq_zero_iff_mem_checkedBy H x).mpr hx, zero_add]

/-- The coset $\{e \in \mathbb{F}_2^n \mid H e = s\}$ of all error patterns matching
syndrome $s$. -/
def syndromeCoset (H : Matrix r (Fin n) (ZMod 2)) (s : r → ZMod 2) : Set (Fin n → ZMod 2) :=
  {e | classicalSyndrome H e = s}

theorem syndromeCoset_def (H : Matrix r (Fin n) (ZMod 2)) (s : r → ZMod 2) :
    syndromeCoset H s = {e | classicalSyndrome H e = s} := by rfl

@[simp, grind =]
theorem mem_syndromeCoset_iff (H : Matrix r (Fin n) (ZMod 2)) (s : r → ZMod 2)
    (e : Fin n → ZMod 2) :
    e ∈ syndromeCoset H s ↔ classicalSyndrome H e = s := by rfl

theorem mem_syndromeCoset_classicalSyndrome_add (H : Matrix r (Fin n) (ZMod 2))
    {x : Fin n → ZMod 2} (hx : x ∈ H.checkedBy) (z : Fin n → ZMod 2) :
    x + z ∈ syndromeCoset H (classicalSyndrome H z) :=
  classicalSyndrome_add_of_mem_checkedBy H hx z

theorem mem_syndromeCoset_iff_sub_mem_checkedBy (H : Matrix r (Fin n) (ZMod 2))
    (e e' : Fin n → ZMod 2) :
    e' ∈ syndromeCoset H (classicalSyndrome H e) ↔ e' - e ∈ H.checkedBy := by
  rw [mem_syndromeCoset_iff, Matrix.mem_checkedBy_iff, Matrix.mulVec_sub,
    sub_eq_zero, classicalSyndrome_def, classicalSyndrome_def]

/-- Minimum-weight syndrome decoding characterizes coset leaders of $\mathcal{C} = \ker(H)$. -/
theorem isCosetLeader_checkedBy_iff_forall_mem_syndromeCoset
    (H : Matrix r (Fin n) (ZMod 2)) (e : Fin n → ZMod 2) :
    TauCeti.LinearCode.IsCosetLeader H.checkedBy e ↔
      ∀ e' ∈ syndromeCoset H (classicalSyndrome H e), hammingNorm e ≤ hammingNorm e' := by
  rw [TauCeti.LinearCode.isCosetLeader_iff]
  constructor
  · intro he e' he'
    have hsub : e' - e ∈ H.checkedBy :=
      (mem_syndromeCoset_iff_sub_mem_checkedBy H e e').mp he'
    have hsum : e + (e' - e) = e' := add_sub_cancel e e'
    simpa [hsum] using he (e' - e) hsub
  · intro hmin c hc
    have hmem : e + c ∈ syndromeCoset H (classicalSyndrome H e) := by
      rw [mem_syndromeCoset_iff, add_comm]
      exact classicalSyndrome_add_of_mem_checkedBy H hc e
    exact hmin (e + c) hmem

end BinaryLinearCodes

/-! ### 2. Pauli Operators, Pauli Group, and Symplectic Algebra (Section 2.2) -/

section PauliOperators

theorem pauliI_isHermitian : Matrix.pauliI.IsHermitian := by
  ext y x; rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp

theorem pauliX_isHermitian : Matrix.pauliX.IsHermitian := by
  ext y x; rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [Matrix.pauliX_apply]

theorem pauliZ_isHermitian : Matrix.pauliZ.IsHermitian := by
  ext y x; rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [Matrix.pauliZ_apply]

theorem pauliY_isHermitian : Matrix.pauliY.IsHermitian := by
  ext y x; rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [Matrix.pauliY_apply]

/-- The ordered 4-tuple $(I, X, Z, Y)$ of canonical single-qubit Pauli matrices (Eq. 2). -/
def pauliBasisMatrix : Fin 4 → Matrix (ZMod 2) (ZMod 2) ℂ
  | 0 => Matrix.pauliI
  | 1 => Matrix.pauliX
  | 2 => Matrix.pauliZ
  | 3 => Matrix.pauliY

theorem pauliBasisMatrix_def (k : Fin 4) :
    pauliBasisMatrix k = match k with
      | 0 => Matrix.pauliI
      | 1 => Matrix.pauliX
      | 2 => Matrix.pauliZ
      | 3 => Matrix.pauliY := by rfl

@[simp] theorem pauliBasisMatrix_zero : pauliBasisMatrix 0 = Matrix.pauliI := by rfl
@[simp] theorem pauliBasisMatrix_one : pauliBasisMatrix 1 = Matrix.pauliX := by rfl
@[simp] theorem pauliBasisMatrix_two : pauliBasisMatrix 2 = Matrix.pauliZ := by rfl
@[simp] theorem pauliBasisMatrix_three : pauliBasisMatrix 3 = Matrix.pauliY := by rfl

/-- The four single-qubit Pauli matrices are linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_pauliBasisMatrix : LinearIndependent ℂ pauliBasisMatrix := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h00 := congr_fun₂ hg 0 0
  have h11 := congr_fun₂ hg 1 1
  have h01 := congr_fun₂ hg 0 1
  have h10 := congr_fun₂ hg 1 0
  simp only [Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul, pauliBasisMatrix_zero, pauliBasisMatrix_one, pauliBasisMatrix_two,
    pauliBasisMatrix_three, Matrix.pauliI_entries, Matrix.pauliX_entries,
    Matrix.pauliZ_entries, Matrix.pauliY_entries, mul_zero, mul_one, mul_neg,
    add_zero, zero_add] at h00 h11 h01 h10
  have hg0 : g 0 = 0 := by linear_combination (h00 + h11) / 2
  have hg2 : g 2 = 0 := by linear_combination (h00 - h11) / 2
  have hg1 : g 1 = 0 := by linear_combination (h01 + h10) / 2
  have hg3 : g 3 = 0 := by
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hdiff : 2 * Complex.I * g 3 = 0 := by linear_combination h10 - h01
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero hI)
  intro i; fin_cases i <;> assumption

/-- The four single-qubit Pauli matrices span all $2 \times 2$ complex matrices (Section 2.2). -/
theorem span_pauliBasisMatrix_eq_top :
    Submodule.span ℂ (Set.range pauliBasisMatrix) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  let c0 : ℂ := (M 0 0 + M 1 1) / 2
  let c1 : ℂ := (M 0 1 + M 1 0) / 2
  let c2 : ℂ := (M 0 0 - M 1 1) / 2
  let c3 : ℂ := (M 1 0 - M 0 1) / (2 * Complex.I)
  have hM : M = c0 • pauliBasisMatrix 0 + c1 • pauliBasisMatrix 1 +
      c2 • pauliBasisMatrix 2 + c3 • pauliBasisMatrix 3 := by
    ext y x
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliBasisMatrix_zero,
        pauliBasisMatrix_one, pauliBasisMatrix_two, pauliBasisMatrix_three,
        Matrix.pauliI_entries, Matrix.pauliX_entries, Matrix.pauliZ_entries,
        Matrix.pauliY_entries, mul_zero, mul_one, add_zero, c0, c2]
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliBasisMatrix_zero,
        pauliBasisMatrix_one, pauliBasisMatrix_two, pauliBasisMatrix_three,
        Matrix.pauliI_entries, Matrix.pauliX_entries, Matrix.pauliZ_entries,
        Matrix.pauliY_entries, mul_zero, mul_one, mul_neg, add_zero, zero_add, c1, c3]
      field_simp [h2I]
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliBasisMatrix_zero,
        pauliBasisMatrix_one, pauliBasisMatrix_two, pauliBasisMatrix_three,
        Matrix.pauliI_entries, Matrix.pauliX_entries, Matrix.pauliZ_entries,
        Matrix.pauliY_entries, mul_zero, mul_one, add_zero, zero_add, c1, c3]
      field_simp [h2I]
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliBasisMatrix_zero,
        pauliBasisMatrix_one, pauliBasisMatrix_two, pauliBasisMatrix_three,
        Matrix.pauliI_entries, Matrix.pauliX_entries, Matrix.pauliZ_entries,
        Matrix.pauliY_entries, mul_zero, mul_one, mul_neg, add_zero, c0, c2]
      ring
  rw [hM]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))

private lemma weylHeisenberg_eq_pauliX_pow_mul_pauliZ_pow (u v : ZMod 2) :
    Matrix.weylHeisenberg u v = Matrix.pauliX ^ u.val * Matrix.pauliZ ^ v.val := by
  ext y x
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · simp [Matrix.one_apply]
  · simp [Matrix.weylHeisenberg_apply, Matrix.rootOfUnity_zmod_two, Matrix.pauliZ_apply]
  · simp [Matrix.weylHeisenberg_apply, Matrix.pauliX_apply]
  · rw [zmod2_val_one, pow_one, pow_one, Matrix.mul_apply,
      Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) (fun a ⟨h0, h1⟩ ↦ by
        rcases zmod2_cases a with rfl | rfl <;> contradiction)]
    rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
      simp [Matrix.weylHeisenberg_apply, Matrix.rootOfUnity_zmod_two,
        Matrix.pauliX_apply, Matrix.pauliZ_apply]

/-- Equation (3): $D(a, b) = \bigotimes_{i=1}^n X^{a_i} Z^{b_i}$ coincides with the canonical
`Matrix.pauliOp a b` operator on $\mathbb{C}_2^{\otimes n}$. -/
theorem pauliOp_eq_piKronecker_pow {n : ℕ} (a b : Fin n → ZMod 2) :
    Matrix.pauliOp a b =
      Matrix.piKronecker fun i ↦ Matrix.pauliX ^ (a i).val * Matrix.pauliZ ^ (b i).val := by
  rw [Matrix.pauliOp_def]
  exact congrArg Matrix.piKronecker (funext fun i ↦ weylHeisenberg_eq_pauliX_pow_mul_pauliZ_pow _ _)

/-- Equation (4a): $D(a,b) D(a',b') = (-1)^{a' \cdot b} D(a+a', b+b')$. -/
theorem pauliOp_mul_eq {n : ℕ} (a b a' b' : Fin n → ZMod 2) :
    Matrix.pauliOp a b * Matrix.pauliOp a' b' =
      (-1 : ℂ) ^ (a' ⬝ᵥ b).val • Matrix.pauliOp (a + a') (b + b') := by
  rw [Matrix.pauliOp_mul, dotProduct_comm]

/-- Equation (4b): $D(a,b) D(a',b') = (-1)^{\langle(a,b),(a',b')\rangle_s} D(a',b') D(a,b)$. -/
theorem pauliOp_comm_phase {n : ℕ} (a b a' b' : Fin n → ZMod 2) :
    Matrix.pauliOp a b * Matrix.pauliOp a' b' =
      (-1 : ℂ) ^ (symplecticPairing a b a' b').val •
        (Matrix.pauliOp a' b' * Matrix.pauliOp a b) :=
  Matrix.pauliOp_mul_comm a b a' b'

/-- The $n$-qubit Pauli group $\mathcal{P}_n = \{\imath^k D(a,b)\}$ has order $4 \cdot 2^{2n}$. -/
theorem natCard_pauliGroup_fin (n : ℕ) :
    Nat.card (Matrix.pauliGroup (Fin n)) = 4 * 2 ^ (2 * n) := by
  simpa using Matrix.natCard_pauliGroup (Fin n)

/-- Equation (6): the $2n \times 2n$ binary symplectic form matrix
$\Lambda = \begin{bmatrix} 0 & I_n \\ I_n & 0 \end{bmatrix}$. -/
def symplecticLambda (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks 0 1 1 0

theorem symplecticLambda_def (n : ℕ) :
    symplecticLambda n = Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) (ZMod 2)) 1 1 0 := by rfl

@[simp]
theorem symplecticLambda_transpose (n : ℕ) : (symplecticLambda n)ᵀ = symplecticLambda n := by
  simp [symplecticLambda_def, Matrix.fromBlocks_transpose]

@[simp]
theorem symplecticLambda_mul_self (n : ℕ) : symplecticLambda n * symplecticLambda n = 1 := by
  simp [symplecticLambda_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Equation (5): $\langle (a,b), (a',b') \rangle_s = (a',b') \Lambda (a,b)^T \pmod 2$. -/
theorem symplecticPairing_eq_dotProduct_mulVec_symplecticLambda {n : ℕ}
    (a b a' b' : Fin n → ZMod 2) :
    symplecticPairing a b a' b' =
      Sum.elim a' b' ⬝ᵥ (symplecticLambda n).mulVec (Sum.elim a b) := by
  simp [symplecticLambda_def, Matrix.fromBlocks_mulVec, symplecticPairing_def,
    dotProduct_comm, add_comm]

private lemma pauliOp_mul_ne_zero {n : ℕ} (a b a' b' : Fin n → ZMod 2) :
    Matrix.pauliOp a' b' * Matrix.pauliOp a b ≠ 0 := by
  intro h0
  have hmul := congrArg (fun M ↦ (Matrix.pauliOp a' b')ᴴ * M * (Matrix.pauliOp a b)ᴴ) h0
  simp only [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc,
    Matrix.pauliOp_conjTranspose_mul_self, Matrix.one_mul,
    Matrix.pauliOp_mul_conjTranspose_self] at hmul
  have h1 := congr_fun₂ hmul 0 0
  simp at h1

/-- $D(a,b)$ and $D(a',b')$ commute iff $\langle (a,b), (a',b') \rangle_s = 0$. -/
theorem pauliOp_commute_iff_symplecticPairing_eq_zero {n : ℕ} (a b a' b' : Fin n → ZMod 2) :
    Matrix.pauliOp a b * Matrix.pauliOp a' b' = Matrix.pauliOp a' b' * Matrix.pauliOp a b ↔
      symplecticPairing a b a' b' = 0 := by
  rw [Matrix.pauliOp_mul_comm]
  rcases zmod2_cases (symplecticPairing a b a' b') with h | h <;> rw [h]
  · simp
  · simp only [zmod2_val_one, pow_one, neg_smul, one_smul, one_ne_zero, iff_false]
    intro hneg
    have h2 : (2 : ℂ) • (Matrix.pauliOp a' b' * Matrix.pauliOp a b) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr hneg
    exact pauliOp_mul_ne_zero a b a' b' ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- $D(a,b)$ and $D(a',b')$ anticommute iff $\langle (a,b), (a',b') \rangle_s = 1$. -/
theorem pauliOp_anticommute_iff_symplecticPairing_eq_one {n : ℕ} (a b a' b' : Fin n → ZMod 2) :
    Matrix.pauliOp a b * Matrix.pauliOp a' b' = -(Matrix.pauliOp a' b' * Matrix.pauliOp a b) ↔
      symplecticPairing a b a' b' = 1 := by
  rw [Matrix.pauliOp_mul_comm]
  rcases zmod2_cases (symplecticPairing a b a' b') with h | h <;> rw [h]
  · simp only [ZMod.val_zero, pow_zero, one_smul, zero_ne_one, iff_false]
    intro hneg
    have h2 : (2 : ℂ) • (Matrix.pauliOp a' b' * Matrix.pauliOp a b) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
    exact pauliOp_mul_ne_zero a b a' b' ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  · simp

end PauliOperators

/-! ### 3. Stabilizer Codes, Code Space Dimension, Distance, Degeneracy, and CSS Codes -/

section StabilizerAndCSS

variable {r : Type*} {n : ℕ}

/-- Section 2.2: if a stabilizer group $\mathcal{S} \le \mathcal{P}_n$ has $n - k$ independent
generators (so $|\mathcal{S}| = 2^{n - k}$), the code space $\mathcal{C}$ has complex dimension
$2^k$ (encoding $k$ logical qubits). -/
theorem finrank_stabilizerCodespace_eq_pow {S : Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {k : ℕ} (hk : k ≤ n) (hcard : Nat.card S = 2 ^ (n - k)) :
    Module.finrank ℂ (stabilizerCodespace S) = 2 ^ k := by
  have hmul := natCard_mul_finrank_stabilizerCodespace hS
  rw [Fintype.card_fin, hcard] at hmul
  have hpow : 2 ^ (n - k) * 2 ^ k = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (n - k)) (hmul.trans hpow.symm)

/-- Minimum Pauli weight among all non-identity elements of a stabilizer subgroup $\mathcal{S}$. -/
def minStabilizerWeight (S : Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)) : ℕ :=
  sInf {w : ℕ | ∃ U : Matrix.pauliGroup (Fin n), U.1 ∈ S ∧ U.1 ≠ 1 ∧ pauliWeight U = w}

theorem minStabilizerWeight_def (S : Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)) :
    minStabilizerWeight S =
      sInf {w : ℕ | ∃ U : Matrix.pauliGroup (Fin n), U.1 ∈ S ∧ U.1 ≠ 1 ∧ pauliWeight U = w} := by
  rfl

/-- A stabilizer code $\mathcal{C}$ defined by $\mathcal{S}$ is *degenerate* if $\mathcal{S}$
contains a non-identity stabilizer and its distance $d$ exceeds the minimum weight of its
non-identity stabilizers (Section 2.2). -/
def IsDegenerateStabilizerCode (S : Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)) : Prop :=
  (∃ U : Matrix.pauliGroup (Fin n), U.1 ∈ S ∧ U.1 ≠ 1) ∧
    minStabilizerWeight S < stabilizerMinDist S

theorem isDegenerateStabilizerCode_def (S : Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)) :
    IsDegenerateStabilizerCode S ↔
      (∃ U : Matrix.pauliGroup (Fin n), U.1 ∈ S ∧ U.1 ≠ 1) ∧
        minStabilizerWeight S < stabilizerMinDist S := by rfl

/-- The trivial stabilizer subgroup $\mathcal{S} = \{I\}$ has no non-identity stabilizers and is
therefore not degenerate (guarding against `Nat.sInf ∅ = 0`). -/
theorem not_isDegenerateStabilizerCode_bot :
    ¬ IsDegenerateStabilizerCode (⊥ : Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)) := by
  rintro ⟨⟨U, hmem, hne⟩, _⟩
  exact hne (Subgroup.mem_bot.mp hmem)

/-- Equation (8): the $r \times 2n$ binary stabilizer matrix $H = [H_x, H_z]$. -/
def stabilizerMatrix (Hx Hz : Matrix r (Fin n) (ZMod 2)) :
    Matrix r (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.of fun i ↦ Sum.elim (Hx i) (Hz i)

theorem stabilizerMatrix_def (Hx Hz : Matrix r (Fin n) (ZMod 2)) :
    stabilizerMatrix Hx Hz = Matrix.of fun i ↦ Sum.elim (Hx i) (Hz i) := by rfl

@[simp, grind =]
theorem stabilizerMatrix_apply_inl (Hx Hz : Matrix r (Fin n) (ZMod 2)) (i : r) (j : Fin n) :
    stabilizerMatrix Hx Hz i (Sum.inl j) = Hx i j := by rfl

@[simp, grind =]
theorem stabilizerMatrix_apply_inr (Hx Hz : Matrix r (Fin n) (ZMod 2)) (i : r) (j : Fin n) :
    stabilizerMatrix Hx Hz i (Sum.inr j) = Hz i j := by rfl

/-- The row generator $(H_x(i), H_z(i)) \in \mathbb{F}_2^n \times \mathbb{F}_2^n$ of row $i$. -/
def stabilizerRow (Hx Hz : Matrix r (Fin n) (ZMod 2)) (i : r) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (Hx.row i, Hz.row i)

@[simp]
theorem stabilizerRow_fst (Hx Hz : Matrix r (Fin n) (ZMod 2)) (i : r) :
    (stabilizerRow Hx Hz i).1 = Hx.row i := by rfl

@[simp]
theorem stabilizerRow_snd (Hx Hz : Matrix r (Fin n) (ZMod 2)) (i : r) :
    (stabilizerRow Hx Hz i).2 = Hz.row i := by rfl

/-- The symplectic stabilizer subspace spanned by the rows of $H = [H_x, H_z]$ in
$\mathbb{F}_2^n \times \mathbb{F}_2^n$. -/
def stabilizerSubspace (Hx Hz : Matrix r (Fin n) (ZMod 2)) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range (stabilizerRow Hx Hz))

theorem stabilizerSubspace_def (Hx Hz : Matrix r (Fin n) (ZMod 2)) :
    stabilizerSubspace Hx Hz =
      Submodule.span (ZMod 2) (Set.range (stabilizerRow Hx Hz)) := by rfl

theorem stabilizerRow_mem_stabilizerSubspace (Hx Hz : Matrix r (Fin n) (ZMod 2)) (i : r) :
    stabilizerRow Hx Hz i ∈ stabilizerSubspace Hx Hz :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The symplectic normalizer $N(\mathcal{S})$ in binary representation: all pairs $(x, z)$
symplectically orthogonal to every row of $H = [H_x, H_z]$. -/
def symplecticNormalizer (Hx Hz : Matrix r (Fin n) (ZMod 2)) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  carrier := {e | ∀ i : r, symplecticPairing (Hx.row i) (Hz.row i) e.1 e.2 = 0}
  zero_mem' := fun i ↦ by simp [symplecticPairing_def]
  add_mem' := by
    intro e₁ e₂ h₁ h₂ i
    simp only [Prod.fst_add, Prod.snd_add, symplecticPairing_def, dotProduct_add]
    have hi1 := h₁ i; have hi2 := h₂ i
    simp only [symplecticPairing_def] at hi1 hi2
    calc Hx.row i ⬝ᵥ e₁.2 + Hx.row i ⬝ᵥ e₂.2 + (Hz.row i ⬝ᵥ e₁.1 + Hz.row i ⬝ᵥ e₂.1)
        = (Hx.row i ⬝ᵥ e₁.2 + Hz.row i ⬝ᵥ e₁.1) + (Hx.row i ⬝ᵥ e₂.2 + Hz.row i ⬝ᵥ e₂.1) := by ring
      _ = 0 + 0 := by rw [hi1, hi2]
      _ = 0 := zero_add 0
  smul_mem' := by
    intro c e he i
    rcases zmod2_cases c with rfl | rfl
    · simp [symplecticPairing_def]
    · simpa using he i

@[simp]
theorem mem_symplecticNormalizer_iff (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    e ∈ symplecticNormalizer Hx Hz ↔
      ∀ i : r, symplecticPairing (Hx.row i) (Hz.row i) e.1 e.2 = 0 := by rfl

/-- Equation (9): the stabilizer commutativity constraint $H \Lambda H^T = 0$. -/
def symplecticCommuteCondition (Hx Hz : Matrix r (Fin n) (ZMod 2)) : Prop :=
  stabilizerMatrix Hx Hz * symplecticLambda n * (stabilizerMatrix Hx Hz)ᵀ = 0

theorem symplecticCommuteCondition_def (Hx Hz : Matrix r (Fin n) (ZMod 2)) :
    symplecticCommuteCondition Hx Hz ↔
      stabilizerMatrix Hx Hz * symplecticLambda n * (stabilizerMatrix Hx Hz)ᵀ = 0 := by rfl

/-- Entrywise expansion of $H \Lambda H^T$: its $(i, j)$ entry is the symplectic inner product
of rows $i$ and $j$. -/
theorem stabilizerMatrix_mul_symplecticLambda_mul_transpose_apply
    (Hx Hz : Matrix r (Fin n) (ZMod 2)) (i j : r) :
    (stabilizerMatrix Hx Hz * symplecticLambda n * (stabilizerMatrix Hx Hz)ᵀ) i j =
      symplecticPairing (Hx.row i) (Hz.row i) (Hx.row j) (Hz.row j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h1 : ∀ k : Fin n ⊕ Fin n,
      (symplecticLambda n * (stabilizerMatrix Hx Hz)ᵀ) k j =
        ((symplecticLambda n).mulVec (Sum.elim (Hx.row j) (Hz.row j))) k := by
    intro k
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rfl
  simp_rw [h1]
  change Sum.elim (Hx.row i) (Hz.row i) ⬝ᵥ
      (symplecticLambda n).mulVec (Sum.elim (Hx.row j) (Hz.row j)) =
    symplecticPairing (Hx.row i) (Hz.row i) (Hx.row j) (Hz.row j)
  rw [← symplecticPairing_eq_dotProduct_mulVec_symplecticLambda, symplecticPairing_comm]

/-- Equation (9): $H \Lambda H^T = 0 \iff H_x H_z^T + H_z H_x^T = 0$. -/
theorem symplecticCommuteCondition_iff_mul_transpose_add_eq_zero
    (Hx Hz : Matrix r (Fin n) (ZMod 2)) :
    symplecticCommuteCondition Hx Hz ↔ Hx * Hzᵀ + Hz * Hxᵀ = 0 := by
  constructor <;> intro h <;> ext i j
  · have hij := congr_fun₂ h i j
    rw [stabilizerMatrix_mul_symplecticLambda_mul_transpose_apply, symplecticPairing_def] at hij
    simpa [Matrix.mul_apply, dotProduct, Matrix.row] using hij
  · have hij := congr_fun₂ h i j
    rw [stabilizerMatrix_mul_symplecticLambda_mul_transpose_apply, symplecticPairing_def]
    simpa [Matrix.mul_apply, dotProduct, Matrix.row] using hij

theorem symplecticCommuteCondition_iff_forall_symplecticPairing
    (Hx Hz : Matrix r (Fin n) (ZMod 2)) :
    symplecticCommuteCondition Hx Hz ↔
      ∀ i j : r, symplecticPairing (Hx.row i) (Hz.row i) (Hx.row j) (Hz.row j) = 0 := by
  constructor
  · intro h i j
    have hij := congr_fun₂ h i j
    rwa [stabilizerMatrix_mul_symplecticLambda_mul_transpose_apply] at hij
  · intro h; ext i j
    rw [stabilizerMatrix_mul_symplecticLambda_mul_transpose_apply]
    exact h i j

theorem stabilizerSubspace_le_symplecticNormalizer_iff
    (Hx Hz : Matrix r (Fin n) (ZMod 2)) :
    stabilizerSubspace Hx Hz ≤ symplecticNormalizer Hx Hz ↔
      symplecticCommuteCondition Hx Hz := by
  rw [stabilizerSubspace_def, Submodule.span_le,
    symplecticCommuteCondition_iff_forall_symplecticPairing]
  constructor
  · intro h i j
    have hj : stabilizerRow Hx Hz j ∈ symplecticNormalizer Hx Hz := h ⟨j, rfl⟩
    exact hj i
  · rintro h e ⟨j, rfl⟩ i
    exact h i j

/-- Equation (10): the $X$-block $H_x = \begin{bmatrix} 0 \\ G_2 \end{bmatrix}$ of a CSS
stabilizer matrix. -/
def cssHx {m1 m2 : ℕ} (_H1 : Matrix (Fin m1) (Fin n) (ZMod 2))
    (G2 : Matrix (Fin m2) (Fin n) (ZMod 2)) :
    Matrix (Fin m1 ⊕ Fin m2) (Fin n) (ZMod 2) :=
  Matrix.of (Sum.elim (fun _ _ ↦ 0) G2)

/-- Equation (10): the $Z$-block $H_z = \begin{bmatrix} H_1 \\ 0 \end{bmatrix}$ of a CSS
stabilizer matrix. -/
def cssHz {m1 m2 : ℕ} (H1 : Matrix (Fin m1) (Fin n) (ZMod 2))
    (_G2 : Matrix (Fin m2) (Fin n) (ZMod 2)) :
    Matrix (Fin m1 ⊕ Fin m2) (Fin n) (ZMod 2) :=
  Matrix.of (Sum.elim H1 (fun _ _ ↦ 0))

@[simp]
theorem cssHx_inl {m1 m2 : ℕ} (H1 : Matrix (Fin m1) (Fin n) (ZMod 2))
    (G2 : Matrix (Fin m2) (Fin n) (ZMod 2)) (i : Fin m1) (j : Fin n) :
    cssHx H1 G2 (Sum.inl i) j = 0 := by rfl

@[simp]
theorem cssHx_inr {m1 m2 : ℕ} (H1 : Matrix (Fin m1) (Fin n) (ZMod 2))
    (G2 : Matrix (Fin m2) (Fin n) (ZMod 2)) (i : Fin m2) (j : Fin n) :
    cssHx H1 G2 (Sum.inr i) j = G2 i j := by rfl

@[simp]
theorem cssHz_inl {m1 m2 : ℕ} (H1 : Matrix (Fin m1) (Fin n) (ZMod 2))
    (G2 : Matrix (Fin m2) (Fin n) (ZMod 2)) (i : Fin m1) (j : Fin n) :
    cssHz H1 G2 (Sum.inl i) j = H1 i j := by rfl

@[simp]
theorem cssHz_inr {m1 m2 : ℕ} (H1 : Matrix (Fin m1) (Fin n) (ZMod 2))
    (G2 : Matrix (Fin m2) (Fin n) (ZMod 2)) (i : Fin m2) (j : Fin n) :
    cssHz H1 G2 (Sum.inr i) j = 0 := by rfl

/-- Equation (11): the CSS stabilizer matrix has block form
$H = \begin{bmatrix} 0 & H_1 \\ G_2 & 0 \end{bmatrix}$. -/
theorem stabilizerMatrix_css_eq_fromBlocks {m1 m2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n) (ZMod 2)) (G2 : Matrix (Fin m2) (Fin n) (ZMod 2)) :
    stabilizerMatrix (cssHx H1 G2) (cssHz H1 G2) = Matrix.fromBlocks 0 H1 G2 0 := by
  ext i j; cases i <;> cases j <;> rfl

/-- For CSS codes, $H \Lambda H^T = 0$ is equivalent to `QuantumCode.IsCSSPair G2 H1`
($G_2 H_1^T = 0$). -/
theorem symplecticCommuteCondition_css_iff {m1 m2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n) (ZMod 2)) (G2 : Matrix (Fin m2) (Fin n) (ZMod 2)) :
    symplecticCommuteCondition (cssHx H1 G2) (cssHz H1 G2) ↔ IsCSSPair G2 H1 := by
  rw [symplecticCommuteCondition_iff_forall_symplecticPairing, isCSSPair_iff]
  constructor
  · intro h; ext i j
    have hij := h (Sum.inr i) (Sum.inl j)
    simpa [symplecticPairing_def, Matrix.mul_apply, dotProduct, Matrix.row] using hij
  · intro h i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [symplecticPairing_def, Matrix.row, dotProduct]
      | inr j =>
        have hji := congr_fun₂ h j i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hji
        simpa [symplecticPairing_def, Matrix.row, dotProduct, mul_comm] using hji
    | inr i =>
      cases j with
      | inl j =>
        have hij := congr_fun₂ h i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
        simpa [symplecticPairing_def, Matrix.row, dotProduct] using hij
      | inr j => simp [symplecticPairing_def, Matrix.row, dotProduct]

/-- Section 2.2: CSS commutativity $H \Lambda H^T = 0 \iff G_2 H_1^T = 0 \iff
\mathcal{C}_2 \subseteq \mathcal{C}_1$. -/
theorem css_commute_iff_generatedBy_le_checkedBy {m1 m2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n) (ZMod 2)) (G2 : Matrix (Fin m2) (Fin n) (ZMod 2)) :
    symplecticCommuteCondition (cssHx H1 G2) (cssHz H1 G2) ↔
      G2.generatedBy ≤ H1.checkedBy := by
  rw [symplecticCommuteCondition_css_iff]
  constructor
  · intro h; exact h.symm.generatedBy_le_checkedBy
  · intro h
    rw [isCSSPair_iff]; ext i j
    have hrow : G2.row i ∈ H1.checkedBy := h (Matrix.row_mem_generatedBy G2 i)
    have hj := congrFun (Matrix.mem_checkedBy_iff.mp hrow) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.row, mul_comm] using hj

/-- Membership in the symplectic CSS stabilizer subspace splits into $x \in \mathrm{row}(G_2)$
and $z \in \mathrm{row}(H_1)$. -/
theorem mem_stabilizerSubspace_css_iff {m1 m2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n) (ZMod 2)) (G2 : Matrix (Fin m2) (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    e ∈ stabilizerSubspace (cssHx H1 G2) (cssHz H1 G2) ↔
      e.1 ∈ G2.generatedBy ∧ e.2 ∈ H1.generatedBy := by
  constructor
  · intro he
    refine Submodule.span_induction ?_ ?_ ?_ ?_ he
    · rintro _ ⟨i | i, rfl⟩
      · refine ⟨?_, ?_⟩
        · have h0 : (cssHx H1 G2).row (Sum.inl i) = 0 := funext fun j ↦ cssHx_inl H1 G2 i j
          simp [stabilizerRow, h0]
        · have hrow : (cssHz H1 G2).row (Sum.inl i) = H1.row i := funext fun j ↦ cssHz_inl H1 G2 i j
          simpa [stabilizerRow, hrow] using Matrix.row_mem_generatedBy H1 i
      · refine ⟨?_, ?_⟩
        · have hrow : (cssHx H1 G2).row (Sum.inr i) = G2.row i := funext fun j ↦ cssHx_inr H1 G2 i j
          simpa [stabilizerRow, hrow] using Matrix.row_mem_generatedBy G2 i
        · have h0 : (cssHz H1 G2).row (Sum.inr i) = 0 := funext fun j ↦ cssHz_inr H1 G2 i j
          simp [stabilizerRow, h0]
    · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rintro _ _ _ _ ⟨h1x, h1z⟩ ⟨h2x, h2z⟩
      exact ⟨Submodule.add_mem _ h1x h2x, Submodule.add_mem _ h1z h2z⟩
    · rintro c _ _ ⟨hx, hz⟩
      exact ⟨Submodule.smul_mem _ c hx, Submodule.smul_mem _ c hz⟩
  · rintro ⟨hx, hz⟩
    obtain ⟨u, hu⟩ := Matrix.mem_generatedBy_iff.mp hx
    obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp hz
    have h1 : (e.1, (0 : Fin n → ZMod 2)) ∈ stabilizerSubspace (cssHx H1 G2) (cssHz H1 G2) := by
      have hsum : (e.1, (0 : Fin n → ZMod 2)) =
          ∑ i : Fin m2, u i • stabilizerRow (cssHx H1 G2) (cssHz H1 G2) (Sum.inr i) := by
        rw [← hu, Matrix.vecMul_eq_sum]
        apply Prod.ext
        · ext j; simp [stabilizerRow, Matrix.row, Prod.fst_sum, Finset.sum_apply]
        · ext j; simp [stabilizerRow, Matrix.row, Prod.snd_sum, Finset.sum_apply]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (stabilizerRow_mem_stabilizerSubspace _ _ (Sum.inr i))
    have h2 : ((0 : Fin n → ZMod 2), e.2) ∈ stabilizerSubspace (cssHx H1 G2) (cssHz H1 G2) := by
      have hsum : ((0 : Fin n → ZMod 2), e.2) =
          ∑ i : Fin m1, v i • stabilizerRow (cssHx H1 G2) (cssHz H1 G2) (Sum.inl i) := by
        rw [← hv, Matrix.vecMul_eq_sum]
        apply Prod.ext
        · ext j; simp [stabilizerRow, Matrix.row, Prod.fst_sum, Finset.sum_apply]
        · ext j; simp [stabilizerRow, Matrix.row, Prod.snd_sum, Finset.sum_apply]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (stabilizerRow_mem_stabilizerSubspace _ _ (Sum.inl i))
    have hadd : (e.1, (0 : Fin n → ZMod 2)) + ((0 : Fin n → ZMod 2), e.2) = e := by
      ext <;> simp
    rw [← hadd]
    exact Submodule.add_mem _ h1 h2

/-- Membership in the CSS symplectic normalizer splits into $x \in \ker(H_1)$ and
$z \in \ker(G_2)$. -/
theorem mem_symplecticNormalizer_css_iff {m1 m2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n) (ZMod 2)) (G2 : Matrix (Fin m2) (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    e ∈ symplecticNormalizer (cssHx H1 G2) (cssHz H1 G2) ↔
      e.1 ∈ H1.checkedBy ∧ e.2 ∈ G2.checkedBy := by
  rw [mem_symplecticNormalizer_iff, Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa [symplecticPairing_def, Matrix.mulVec, Matrix.row, dotProduct] using h (Sum.inl i)
    · simpa [symplecticPairing_def, Matrix.mulVec, Matrix.row, dotProduct] using h (Sum.inr i)
  · rintro ⟨hx, hz⟩ (i | i)
    · simpa [symplecticPairing_def, Matrix.mulVec, Matrix.row, dotProduct] using congrFun hx i
    · simpa [symplecticPairing_def, Matrix.mulVec, Matrix.row, dotProduct] using congrFun hz i

/-- Bridge to canonical `QuantumCode.cssStabilizerSubgroup`: when $G_2 H_1^T = 0$, the CSS code
space has complex dimension $2^{n - \mathrm{rank}(G_2) - \mathrm{rank}(H_1)}$ and
minimum distance $\min(d_X, d_Z)$. -/
theorem cssStabilizerSubgroup_finrank_and_dist {m1 m2 : ℕ}
    {H1 : Matrix (Fin m1) (Fin n) (ZMod 2)} {G2 : Matrix (Fin m2) (Fin n) (ZMod 2)}
    (hcss : IsCSSPair G2 H1)
    (hneX : ∃ x : Fin n → ZMod 2, x ∈ H1.checkedBy ∧ x ∉ G2.generatedBy)
    (hneZ : ∃ z : Fin n → ZMod 2, z ∈ G2.checkedBy ∧ z ∉ H1.generatedBy) :
    Module.finrank ℂ (stabilizerCodespace (cssStabilizerSubgroup G2 H1)) =
        2 ^ (n - G2.rank - H1.rank) ∧
      stabilizerMinDist (cssStabilizerSubgroup G2 H1) = cssMinDist G2 H1 := by
  refine ⟨?_, stabilizerMinDist_cssStabilizerSubgroup_eq_cssMinDist hcss hneX hneZ⟩
  have hfin := finrank_stabilizerCodespace_cssStabilizerSubgroup hcss
  rw [Matrix.finrank_checkedBy, Matrix.finrank_checkedBy, Fintype.card_fin] at hfin
  have hG2 : G2.rank ≤ n := by
    simpa [Fintype.card_fin] using Submodule.finrank_le G2.generatedBy
  have hH1 : H1.rank ≤ n := by
    simpa [Fintype.card_fin] using Submodule.finrank_le H1.generatedBy
  rw [hfin]; congr 1; omega

end StabilizerAndCSS

/-! ### 4. Quantum Syndrome Decoding, Error Classification, and Outcomes (Section 2.3) -/

section SyndromeDecoding

variable {r : Type*} {n : ℕ}

/-- Equation (12): the Pauli error syndrome $s = (x, z) \Lambda H^T \in \mathbb{F}_2^r$, whose
$i$-th bit is $\langle (H_x(i), H_z(i)), (x, z) \rangle_s$. -/
def pauliSyndrome (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : r → ZMod 2 :=
  fun i ↦ symplecticPairing (Hx.row i) (Hz.row i) e.1 e.2

theorem pauliSyndrome_def (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliSyndrome Hx Hz e = fun i ↦ symplecticPairing (Hx.row i) (Hz.row i) e.1 e.2 := by rfl

@[simp, grind =]
theorem pauliSyndrome_apply (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : r) :
    pauliSyndrome Hx Hz e i = symplecticPairing (Hx.row i) (Hz.row i) e.1 e.2 := by rfl

theorem pauliSyndrome_eq_add_mulVec (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliSyndrome Hx Hz e = Hx.mulVec e.2 + Hz.mulVec e.1 := by
  ext i; simp [pauliSyndrome_apply, symplecticPairing_def, Matrix.mulVec, Matrix.row]

/-- Equation (12) in row-vector form: $s = (x, z) \Lambda H^T$. -/
theorem pauliSyndrome_eq_vecMul_symplecticLambda_mul_transpose
    (Hx Hz : Matrix r (Fin n) (ZMod 2)) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliSyndrome Hx Hz e =
      Matrix.vecMul (Sum.elim e.1 e.2) (symplecticLambda n * (stabilizerMatrix Hx Hz)ᵀ) := by
  ext i
  rw [pauliSyndrome_apply, symplecticPairing_eq_dotProduct_mulVec_symplecticLambda]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change Sum.elim e.1 e.2 j * (symplecticLambda n j k * Sum.elim (Hx.row i) (Hz.row i) k) =
    Sum.elim e.1 e.2 j * (symplecticLambda n j k * stabilizerMatrix Hx Hz i k)
  cases k <;> rfl

@[simp]
theorem pauliSyndrome_zero (Hx Hz : Matrix r (Fin n) (ZMod 2)) :
    pauliSyndrome Hx Hz 0 = 0 := by
  ext i; simp [pauliSyndrome_apply, symplecticPairing_def]

theorem pauliSyndrome_add (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliSyndrome Hx Hz (e₁ + e₂) = pauliSyndrome Hx Hz e₁ + pauliSyndrome Hx Hz e₂ := by
  rw [pauliSyndrome_eq_add_mulVec, pauliSyndrome_eq_add_mulVec, pauliSyndrome_eq_add_mulVec,
    Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Matrix.mulVec_add]
  abel

theorem pauliSyndrome_eq_zero_iff_mem_symplecticNormalizer
    (Hx Hz : Matrix r (Fin n) (ZMod 2)) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliSyndrome Hx Hz e = 0 ↔ e ∈ symplecticNormalizer Hx Hz := by
  simp [funext_iff, pauliSyndrome_apply, mem_symplecticNormalizer_iff]

theorem pauliSyndrome_eq_iff_add_mem_symplecticNormalizer
    (Hx Hz : Matrix r (Fin n) (ZMod 2)) (e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliSyndrome Hx Hz e₁ = pauliSyndrome Hx Hz e₂ ↔
      e₁ + e₂ ∈ symplecticNormalizer Hx Hz := by
  rw [← pauliSyndrome_eq_zero_iff_mem_symplecticNormalizer, pauliSyndrome_add]
  constructor
  · intro h; rw [h]; ext i; exact CharTwo.add_self_eq_zero (pauliSyndrome Hx Hz e₂ i)
  · intro h; ext i
    exact CharTwo.add_eq_zero.mp (congrFun h i)

/-- Section 2.3: for CSS codes, the syndrome splits into $s_x = H_1 x$ and $s_z = G_2 z$,
matching `QuantumCode.cssSyndrome G2 H1 e`. -/
theorem pauliSyndrome_css_eq_cssSyndrome {m1 m2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n) (ZMod 2)) (G2 : Matrix (Fin m2) (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliSyndrome (cssHx H1 G2) (cssHz H1 G2) e =
      Sum.elim (cssSyndrome G2 H1 e).1 (cssSyndrome G2 H1 e).2 := by
  ext (i | i) <;>
    simp [pauliSyndrome_apply, symplecticPairing_def, cssSyndrome_def,
      Matrix.mulVec, Matrix.row, dotProduct]

/-- Section 2.3 (1): $e$ is detectable iff its syndrome is nonzero. -/
def IsDetectableError (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Prop :=
  pauliSyndrome Hx Hz e ≠ 0

theorem isDetectableError_def (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    IsDetectableError Hx Hz e ↔ pauliSyndrome Hx Hz e ≠ 0 := by rfl

/-- Section 2.3 (1): $e$ is undetectable iff its syndrome is zero ($e \in N(\mathcal{S})$). -/
def IsUndetectableError (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Prop :=
  pauliSyndrome Hx Hz e = 0

theorem isUndetectableError_def (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    IsUndetectableError Hx Hz e ↔ pauliSyndrome Hx Hz e = 0 := by rfl

/-- Section 2.3 (2): $e$ is a degenerate error iff it is undetectable and lies in $\mathcal{S}$. -/
def IsDegenerateError (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Prop :=
  IsUndetectableError Hx Hz e ∧ e ∈ stabilizerSubspace Hx Hz

theorem isDegenerateError_def (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    IsDegenerateError Hx Hz e ↔
      IsUndetectableError Hx Hz e ∧ e ∈ stabilizerSubspace Hx Hz := by rfl

/-- Section 2.3 (3): $e$ is a logical error iff $e \in N(\mathcal{S}) \setminus \mathcal{S}$. -/
def IsLogicalError (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Prop :=
  IsUndetectableError Hx Hz e ∧ e ∉ stabilizerSubspace Hx Hz

theorem isLogicalError_def (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    IsLogicalError Hx Hz e ↔
      IsUndetectableError Hx Hz e ∧ e ∉ stabilizerSubspace Hx Hz := by rfl

theorem isDetectableError_iff_not_undetectable (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    IsDetectableError Hx Hz e ↔ ¬ IsUndetectableError Hx Hz e := by rfl

theorem isUndetectableError_iff_mem_symplecticNormalizer (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    IsUndetectableError Hx Hz e ↔ e ∈ symplecticNormalizer Hx Hz := by
  exact pauliSyndrome_eq_zero_iff_mem_symplecticNormalizer Hx Hz e

theorem isDegenerateError_iff_mem_stabilizerSubspace {Hx Hz : Matrix r (Fin n) (ZMod 2)}
    (hcomm : symplecticCommuteCondition Hx Hz) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    IsDegenerateError Hx Hz e ↔ e ∈ stabilizerSubspace Hx Hz := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [isUndetectableError_iff_mem_symplecticNormalizer]
  exact (stabilizerSubspace_le_symplecticNormalizer_iff Hx Hz).mpr hcomm h

theorem isUndetectableError_iff_isDegenerate_or_isLogical (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    IsUndetectableError Hx Hz e ↔ IsDegenerateError Hx Hz e ∨ IsLogicalError Hx Hz e := by
  by_cases hs : e ∈ stabilizerSubspace Hx Hz <;> simp [IsDegenerateError, IsLogicalError, hs]

theorem not_isDegenerateError_and_isLogicalError (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ¬ (IsDegenerateError Hx Hz e ∧ IsLogicalError Hx Hz e) := by
  rintro ⟨h1, h2⟩; exact h2.2 h1.2

/-- The four decoding outcomes of Section 2.3 (lines 351–366) when correcting an error $e$ with
an estimate $\hat{e}$ (applying $\hat{e} e$, which adds $(x, z)$ mod 2). -/
inductive DecodingOutcome
  | failure
  | exactMatch
  | degenerateSuccess
  | logicalError
  deriving DecidableEq, Repr

/-- Classifies a decoder estimate `eHat : Option ((Fin n → ZMod 2) × (Fin n → ZMod 2))` against a
channel error `e` according to the four cases of Section 2.3. -/
def classifyDecodingOutcome (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (eHat : Option ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : DecodingOutcome := by
  classical
  exact match eHat with
    | none => DecodingOutcome.failure
    | some e' =>
      if pauliSyndrome Hx Hz e' ≠ pauliSyndrome Hx Hz e then DecodingOutcome.failure
      else if e' = e then DecodingOutcome.exactMatch
      else if e' + e ∈ stabilizerSubspace Hx Hz then DecodingOutcome.degenerateSuccess
      else DecodingOutcome.logicalError

/-- Decoding succeeds iff the decoder returns an estimate $\hat{e}$ with the same syndrome whose
residual $\hat{e} + e$ lies in the stabilizer subspace $\mathcal{S}$. -/
def IsSuccessfulDecoding (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (eHat : Option ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : Prop :=
  ∃ e', eHat = some e' ∧ pauliSyndrome Hx Hz e' = pauliSyndrome Hx Hz e ∧
    e' + e ∈ stabilizerSubspace Hx Hz

theorem isSuccessfulDecoding_def (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (eHat : Option ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    IsSuccessfulDecoding Hx Hz e eHat ↔
      ∃ e', eHat = some e' ∧ pauliSyndrome Hx Hz e' = pauliSyndrome Hx Hz e ∧
        e' + e ∈ stabilizerSubspace Hx Hz := by rfl

theorem classifyDecodingOutcome_eq_exactMatch_iff (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (eHat : Option ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    classifyDecodingOutcome Hx Hz e eHat = DecodingOutcome.exactMatch ↔ eHat = some e := by
  cases eHat with
  | none => simp [classifyDecodingOutcome]
  | some e' =>
    by_cases hs : pauliSyndrome Hx Hz e' = pauliSyndrome Hx Hz e
    · by_cases heq : e' = e
      · subst heq; simp [classifyDecodingOutcome]
      · simp only [classifyDecodingOutcome, ne_eq, hs, not_true_eq_false, ↓reduceIte, heq,
          Option.some.injEq, iff_false]
        split_ifs <;> decide
    · simp [classifyDecodingOutcome, hs, show e' ≠ e from fun h ↦ hs (h ▸ rfl)]

theorem classifyDecodingOutcome_eq_degenerateSuccess_iff (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (eHat : Option ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    classifyDecodingOutcome Hx Hz e eHat = DecodingOutcome.degenerateSuccess ↔
      ∃ e', eHat = some e' ∧ pauliSyndrome Hx Hz e' = pauliSyndrome Hx Hz e ∧
        e' ≠ e ∧ e' + e ∈ stabilizerSubspace Hx Hz := by
  cases eHat with
  | none => simp [classifyDecodingOutcome]
  | some e' =>
    by_cases hs : pauliSyndrome Hx Hz e' = pauliSyndrome Hx Hz e
    · by_cases heq : e' = e
      · subst heq; simp [classifyDecodingOutcome]
      · by_cases hmem : e' + e ∈ stabilizerSubspace Hx Hz
        · simp [classifyDecodingOutcome, hs, heq, hmem]
        · simp [classifyDecodingOutcome, hs, heq, hmem]
    · simp [classifyDecodingOutcome, hs]

theorem classifyDecodingOutcome_eq_logicalError_iff (Hx Hz : Matrix r (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (eHat : Option ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    classifyDecodingOutcome Hx Hz e eHat = DecodingOutcome.logicalError ↔
      ∃ e', eHat = some e' ∧ IsLogicalError Hx Hz (e' + e) := by
  cases eHat with
  | none => simp [classifyDecodingOutcome]
  | some e' =>
    have hsyn : pauliSyndrome Hx Hz e' = pauliSyndrome Hx Hz e ↔
        IsUndetectableError Hx Hz (e' + e) := by
      rw [pauliSyndrome_eq_iff_add_mem_symplecticNormalizer,
        isUndetectableError_iff_mem_symplecticNormalizer]
    by_cases hs : pauliSyndrome Hx Hz e' = pauliSyndrome Hx Hz e
    · by_cases heq : e' = e
      · subst heq
        have hzero : e' + e' = 0 := by ext i <;> exact CharTwo.add_self_eq_zero _
        simp [classifyDecodingOutcome, IsLogicalError, hzero]
      · by_cases hmem : e' + e ∈ stabilizerSubspace Hx Hz
        · simp [classifyDecodingOutcome, hs, heq, hmem, IsLogicalError]
        · simp [classifyDecodingOutcome, hs, heq, hmem, IsLogicalError, hsyn.mp hs]
    · simp [classifyDecodingOutcome, hs, IsLogicalError, mt hsyn.mpr hs]

theorem isSuccessfulDecoding_iff_classify_exact_or_degenerate
    (Hx Hz : Matrix r (Fin n) (ZMod 2)) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (eHat : Option ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    IsSuccessfulDecoding Hx Hz e eHat ↔
      classifyDecodingOutcome Hx Hz e eHat = DecodingOutcome.exactMatch ∨
        classifyDecodingOutcome Hx Hz e eHat = DecodingOutcome.degenerateSuccess := by
  rw [classifyDecodingOutcome_eq_exactMatch_iff, classifyDecodingOutcome_eq_degenerateSuccess_iff]
  constructor
  · rintro ⟨e', rfl, hs, hmem⟩
    by_cases heq : e' = e
    · exact Or.inl (congrArg some heq)
    · exact Or.inr ⟨e', rfl, hs, heq, hmem⟩
  · rintro (rfl | ⟨e', rfl, hs, _, hmem⟩)
    · refine ⟨e, rfl, rfl, ?_⟩
      have hzero : e + e = 0 := by ext i <;> exact CharTwo.add_self_eq_zero _
      rw [hzero]; exact Submodule.zero_mem _
    · exact ⟨e', rfl, hs, hmem⟩

end SyndromeDecoding

end Papers.arxiv_2312_10950
end
end
