module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro C. S. Costa, Dong An, Ryan Babbush,
   Dominic Berry, "The discrete adiabatic quantum linear system solver has lower constant
   factors than the randomized adiabatic solver", arXiv:2312.07690,
   https://arxiv.org/abs/2312.07690, DOI: https://doi.org/10.22331/q-2025-10-20-1887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07690.Defs
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Encodings and Qubitized Walk Operators (Appendix B of arXiv:2312.07690)

Formalization of the block-encoding circuit constructions and qubitized quantum walk operators in
Appendix B (`app:block`, L816–990) of Costa, An, Babbush, and Berry, `arXiv:2312.07690`:

* Factorizations of the positive-definite Hamiltonians `H_0`, `H_1`, `H(s)` (Eqs. 34–36,
  `eq:Hs`) and reflection decomposition of `diag(I, Q_b)` (Eq. 42).
* Single-qubit rotation `R(s)` (Eq. 31, `eq:C-rot`), controlled rotation `CR(s)` (Eq. 44),
  select operator `U_{A(f)}` (Eq. 41, `eq:sel_2`), repaired controlled reflection `CU_{Q_b}`
  (Eq. 43), Hadamard-conjugated projector block `P_2`, and full Hermitian unitary block
  encoding `U_block(s) = P_2 · CR(s) · U_{A(f)} · CR(s) · P_2` using a single shared ancilla
  qubit `a_2`.
* Exact block-encoding identity: projecting `U_block(s)` onto `|0⟩_{a_1, a_2, a}` yields
  `H(s) / √(2 [(1 - f(s))² + f(s)²])` (L953), with prefactor bounds `1/√2 ≤ · ≤ 1` (L954).
* Qubitized walk operator `W(s) = R_anc · U_block(s)` (L956): unitarity and action
  `W(s)² (|0⟩_anc ⊗ |v⟩) = -(|0⟩_anc ⊗ |v⟩)` on every zero-eigenstate `|v⟩` of `H(s)`.
* Formalization-note disproofs of the two typos in literal Eq. (43) (L942–946): duplicate
  `|0⟩⟨0|_{a_h}` breaks unitarity, and swapped `U_b†`/`U_b` fails to encode `Q_b`.
* Complete block encoding of the non-Hermitian adiabatic Hamiltonian `H(s)` (Appendix B.2,
  L965–990) for arbitrary non-Hermitian `A` with the same prefactor.
-/

public section

namespace Papers.arxiv_2312_07690

open Matrix Finset Real
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Private Sum-Collapse Helpers -/

private lemma sum_of_equiv_eq_single {γ δ σ : Type*} [Fintype γ] [Fintype σ]
    (e : γ ≃ δ × σ) (d₀ : δ) (F : γ → ℂ) (hF : ∀ q, (e q).1 ≠ d₀ → F q = 0) :
    ∑ q : γ, F q = ∑ s : σ, F (e.symm (d₀, s)) := by
  by_cases hσ : Nonempty σ
  · rcases hσ with ⟨s₀⟩
    classical
    have : Finite δ := Finite.of_surjective (fun q ↦ (e q).1) fun d ↦ ⟨e.symm (d, s₀), by simp⟩
    have : Fintype δ := Fintype.ofFinite δ
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single d₀]
    · intro d _ hd
      refine Finset.sum_eq_zero fun s _ ↦ hF (e.symm (d, s)) (by simp [hd])
    · intro h; exact absurd (Finset.mem_univ d₀) h
  · have : IsEmpty γ := ⟨fun q ↦ hσ ⟨(e q).2⟩⟩
    have : IsEmpty σ := not_nonempty_iff.mp hσ
    simp

private def equivA1 (α ι : Type*) :
    ((Bool × Bool × α) × (Bool × ι)) ≃ ((Bool × α) × (Bool × ι)) × Bool where
  toFun p := ((p.1.2, p.2), p.1.1)
  invFun p := ((p.2, p.1.1), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def equivA2 (α ι : Type*) :
    ((Bool × Bool × α) × (Bool × ι)) ≃ (Bool × α × (Bool × ι)) × Bool where
  toFun p := ((p.1.1, p.1.2.2, p.2), p.1.2.1)
  invFun p := ((p.1.1, p.2, p.1.2.1), p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def equivSysI (α ι : Type*) :
    ((Bool × Bool × α) × (Bool × ι)) ≃ ((Bool × Bool × α) × Bool) × ι where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun p := (p.1.1, (p.1.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivAI (α ι : Type*) :
    ((Bool × Bool × α) × (Bool × ι)) ≃ (Bool × Bool × Bool) × (α × ι) where
  toFun p := ((p.1.1, p.1.2.1, p.2.1), (p.1.2.2, p.2.2))
  invFun p := ((p.1.1, p.1.2.1, p.2.1), (p.1.2.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivA2I (α ι : Type*) :
    ((Bool × Bool × α) × (Bool × ι)) ≃ (Bool × α × Bool) × (Bool × ι) where
  toFun p := ((p.1.1, p.1.2.2, p.2.1), (p.1.2.1, p.2.2))
  invFun p := ((p.1.1, p.2.1, p.1.2.1), (p.1.2.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivNonHermAI (α ι : Type*) :
    ((Bool × Bool × α) × (Bool × Bool × ι)) ≃ (Bool × Bool × Bool × Bool) × (α × ι) where
  toFun p := ((p.1.1, p.1.2.1, p.2.1, p.2.2.1), (p.1.2.2, p.2.2.2))
  invFun p := ((p.1.1, p.1.2.1, p.2.1), (p.1.2.2.1, p.1.2.2.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Block Projection and Hamiltonian Factorizations (Eqs. 32, 34–36, 42) -/

/-- The top-left ancilla-`g₀` block `${}_γ\langle g_0 | U | g_0 \rangle_γ$` of a matrix on
`γ × σ` (Eq. 32, L838). -/
def blockProject {γ σ : Type*} (U : Matrix (γ × σ) (γ × σ) ℂ) (g₀ : γ) : Matrix σ σ ℂ :=
  Matrix.of fun x y ↦ U (g₀, x) (g₀, y)

/-- Entrywise formula for `blockProject`. -/
theorem blockProject_apply {γ σ : Type*} (U : Matrix (γ × σ) (γ × σ) ℂ) (g₀ : γ) (x y : σ) :
    blockProject U g₀ x y = U (g₀, x) (g₀, y) := by rfl

/-- `blockProject` commutes with conjugate transpose. -/
theorem blockProject_conjTranspose {γ σ : Type*} (U : Matrix (γ × σ) (γ × σ) ℂ) (g₀ : γ) :
    blockProject Uᴴ g₀ = (blockProject U g₀)ᴴ := by
  ext x y
  simp [blockProject_apply, Matrix.conjTranspose_apply]

/-- Block-diagonal projector `diag(I, Q_b) = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ Q_b` (Eqs. 34–36, 42). -/
noncomputable def diagProjQb {ι : Type*} [DecidableEq ι] (b : EuclideanSpace ℂ ι) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  ketBraBit false false ⊗ₖ (1 : Matrix ι ι ℂ) + ketBraBit true true ⊗ₖ projPerp b

/-- Factorization of `H_1` (Eq. 34, L856–866). -/
theorem pdH1_eq_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    pdH1 A b =
      diagProjQb b * (Cslib.Quantum.pauliX ⊗ₖ (1 : Matrix ι ι ℂ)) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ A) * diagProjQb b := by
  rw [pdH1_eq_blocks, diagProjQb, pauliX_eq_ketBraBit, ← ketBraBit_add_compl]
  simp only [Matrix.add_kronecker, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
    ketBraBit_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    Matrix.zero_kronecker, add_zero, zero_add, one_mul, mul_one]
  exact add_comm _ _

/-- Factorization of `H_0` (Eq. 35, L868–878). -/
theorem pdH0_eq_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℂ ι) :
    pdH0 b = diagProjQb b * (Cslib.Quantum.pauliX ⊗ₖ (1 : Matrix ι ι ℂ)) * diagProjQb b := by
  rw [pdH0_eq_blocks, diagProjQb, pauliX_eq_ketBraBit]
  simp only [Matrix.add_kronecker, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
    ketBraBit_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    Matrix.zero_kronecker, add_zero, zero_add, one_mul, mul_one]
  exact add_comm _ _

/-- Factorization of `H(s)` (Eq. 36, `eq:Hs`, L880–894). -/
theorem pdHamiltonian_eq_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (f : ℝ) :
    pdHamiltonian A b f =
      diagProjQb b *
        (((1 - f : ℝ) : ℂ) • (Cslib.Quantum.pauliX ⊗ₖ (1 : Matrix ι ι ℂ)) +
          (f : ℂ) • ((Cslib.Quantum.pauliX ⊗ₖ (1 : Matrix ι ι ℂ)) *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ A))) *
      diagProjQb b := by
  rw [pdHamiltonian_eq_linear, pdH0_eq_factorization, pdH1_eq_factorization]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Decomposition of `diag(I, Q_b)` via the state-preparation unitary `U_b` (Eq. 42, L931–940). -/
theorem diagProjQb_eq_reflection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U_b : Matrix ι ι ℂ) (i₀ : ι) (b : EuclideanSpace ℂ ι)
    (hUb : U_b *ᵥ (Cslib.Quantum.ket i₀).ofLp = b.ofLp) :
    diagProjQb b =
      ketBraBit false false ⊗ₖ (1 : Matrix ι ι ℂ) +
        ((1 / 2 : ℝ) : ℂ) •
          (ketBraBit true true ⊗ₖ
            ((1 : Matrix ι ι ℂ) +
              ((1 : Matrix ι ι ℂ) - (2 : ℂ) • (U_b * ketBra (Cslib.Quantum.ket i₀) * U_bᴴ)))) := by
  rw [diagProjQb, unitary_mul_ketBra_ket_mul_conjTranspose U_b i₀ b hUb, projPerp_eq_one_sub]
  congr 1
  rw [← Matrix.kronecker_smul]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-! ### Rotation `R(s)` and Controlled Rotation `CR(s)` (Eqs. 31, 44) -/

/-- Single-qubit rotation `R(s)` interpolating between `H_0` and `H_1` (Eq. 31, `eq:C-rot`,
L830). -/
noncomputable def rotMatrix (f : ℝ) : Matrix Bool Bool ℂ :=
  (((Real.sqrt ((1 - f) ^ 2 + f ^ 2))⁻¹ : ℝ) : ℂ) •
    Matrix.of fun a b ↦
      match a, b with
      | false, false => ((1 - f : ℝ) : ℂ)
      | false, true => (f : ℂ)
      | true, false => (f : ℂ)
      | true, true => (-((1 - f : ℝ) : ℂ))

private lemma rotDenom_pos (f : ℝ) : 0 < (1 - f) ^ 2 + f ^ 2 := by
  nlinarith [sq_nonneg (2 * f - 1)]

/-- `R(s)` is Hermitian (real symmetric). -/
theorem rotMatrix_isHermitian (f : ℝ) : (rotMatrix f).IsHermitian := by
  ext a b
  simp only [rotMatrix, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  cases a <;> cases b <;> simp [RCLike.star_def]

/-- `R(s)` is involutive: `R(s) * R(s) = 1`. -/
theorem rotMatrix_mul_self (f : ℝ) : rotMatrix f * rotMatrix f = 1 := by
  have hpos : 0 < (1 - f) ^ 2 + f ^ 2 := rotDenom_pos f
  have hsq : Real.sqrt ((1 - f) ^ 2 + f ^ 2) ^ 2 = (1 - f) ^ 2 + f ^ 2 := Real.sq_sqrt hpos.le
  have hinv_sq : ((Real.sqrt ((1 - f) ^ 2 + f ^ 2))⁻¹ : ℝ) ^ 2 * ((1 - f) ^ 2 + f ^ 2) = 1 := by
    rw [inv_pow, hsq, inv_mul_cancel₀ hpos.ne']
  have hinv_c : ((((Real.sqrt ((1 - f) ^ 2 + f ^ 2))⁻¹ : ℝ) ^ 2 *
      ((1 - f) ^ 2 + f ^ 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hinv_sq
  ext a b
  simp only [rotMatrix, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_bool, smul_eq_mul]
  cases a <;> cases b
  · simp only [↓reduceIte]; rw [← hinv_c]; push_cast; ring
  · simp; ring
  · simp; ring
  · simp only [↓reduceIte]; rw [← hinv_c]; push_cast; ring

/-- `R(s)` is unitary. -/
theorem rotMatrix_mem_unitaryGroup (f : ℝ) : rotMatrix f ∈ Matrix.unitaryGroup Bool ℂ :=
  (rotMatrix_isHermitian f).mem_unitaryGroup_of_mul_self (rotMatrix_mul_self f)

private lemma hadamardMatrix_isHermitian : Cslib.Quantum.Gate.hadamardMatrix.IsHermitian :=
  Cslib.Quantum.Gate.star_hadamardMatrix

private lemma hadamardMatrix_mul_self :
    Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.Gate.hadamardMatrix = 1 := by
  have hu := Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff] at hu
  simpa [Cslib.Quantum.Gate.star_hadamardMatrix] using hu

private lemma hadamard_inv_sqrt2_sq :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcast : ((((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) := congrArg Complex.ofReal hsq
  simpa using hcast

/-- Prefactor `1 / √(2 [(1 - f)² + f²])` produced by the `CR(s)` block encoding (L953). -/
noncomputable def blockEncodingPrefactor (f : ℝ) : ℝ :=
  (Real.sqrt (2 * ((1 - f) ^ 2 + f ^ 2)))⁻¹

/-- **Prefactor bounds** (L954): for `f ∈ [0, 1]`, the block-encoding prefactor lies in
`[1 / √2, 1]`. -/
theorem blockEncodingPrefactor_mem_Icc {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    blockEncodingPrefactor f ∈ Set.Icc (Real.sqrt 2)⁻¹ 1 := by
  rw [blockEncodingPrefactor]
  have hlo : (1 : ℝ) ≤ 2 * ((1 - f) ^ 2 + f ^ 2) := by nlinarith [sq_nonneg (2 * f - 1)]
  have hhi : 2 * ((1 - f) ^ 2 + f ^ 2) ≤ 2 := by nlinarith
  constructor
  · exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hhi)
  · rw [inv_le_one₀ (Real.sqrt_pos.mpr (by linarith))]
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * ((1 - f) ^ 2 + f ^ 2)) := Real.sqrt_le_sqrt hlo

private lemma prefactor_eq_mul (f : ℝ) :
    (((Real.sqrt ((1 - f) ^ 2 + f ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      ((blockEncodingPrefactor f : ℝ) : ℂ) := by
  rw [blockEncodingPrefactor]
  have hreal : (Real.sqrt ((1 - f) ^ 2 + f ^ 2))⁻¹ * (Real.sqrt 2)⁻¹ =
      (Real.sqrt (2 * ((1 - f) ^ 2 + f ^ 2)))⁻¹ := by
    rw [← mul_inv, mul_comm (Real.sqrt _), ← Real.sqrt_mul (by norm_num)]
  exact_mod_cast hreal

/-! ### Positive-Definite Block Encoding Circuit (Appendix B.1, Eqs. 39–44) -/

/-- Controlled rotation `CR(s) = |0⟩⟨0|_{a_h} ⊗ R(s)_{a_1} + |1⟩⟨1|_{a_h} ⊗ H_{a_1}` acting on
ancilla `(a_1, a_2, a)` and system `(a_h, i)` (Eq. 44, L951). -/
noncomputable def ctrlRotOp {α ι : Type*} [DecidableEq α] [DecidableEq ι] (f : ℝ) :
    Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  Matrix.of fun p q ↦
    if (p.1.2, p.2) = (q.1.2, q.2) then
      if p.2.1 = false then rotMatrix f p.1.1 q.1.1
      else Cslib.Quantum.Gate.hadamardMatrix p.1.1 q.1.1
    else 0

/-- `CR(s)` is Hermitian. -/
theorem ctrlRotOp_isHermitian {α ι : Type*} [DecidableEq α] [DecidableEq ι] (f : ℝ) :
    (ctrlRotOp (α := α) (ι := ι) f).IsHermitian := by
  ext ⟨⟨a1, a2, a⟩, ⟨ah, i⟩⟩ ⟨⟨b1, b2, b⟩, ⟨bh, j⟩⟩
  simp only [ctrlRotOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : ((a2, a), (ah, i)) = ((b2, b), (bh, j))
  · have hah : bh = ah := congrArg (fun x ↦ x.2.1) h.symm
    simp only [h, hah, ↓reduceIte]
    cases ah
    · have hR := congrFun (congrFun (rotMatrix_isHermitian f) a1) b1
      simpa [Matrix.conjTranspose_apply] using hR
    · have hH := congrFun (congrFun hadamardMatrix_isHermitian a1) b1
      simpa [Matrix.conjTranspose_apply] using hH
  · have hsym : ((b2, b), (bh, j)) ≠ ((a2, a), (ah, i)) := fun hs ↦ h hs.symm
    simp [h, hsym]

/-- `CR(s)` is involutive: `CR(s) * CR(s) = 1`. -/
theorem ctrlRotOp_mul_self {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (f : ℝ) :
    ctrlRotOp (α := α) (ι := ι) f * ctrlRotOp f = 1 := by
  ext ⟨⟨a1, a2, a⟩, ⟨ah, i⟩⟩ ⟨⟨b1, b2, b⟩, ⟨bh, j⟩⟩
  rw [Matrix.mul_apply,
    sum_of_equiv_eq_single (equivA1 α ι) ((a2, a), (ah, i)) _ (fun q hq ↦ by
      simp only [equivA1, Equiv.coe_fn_mk] at hq
      simp only [ctrlRotOp, Matrix.of_apply, hq.symm, ↓reduceIte, zero_mul])]
  simp only [equivA1, Equiv.coe_fn_symm_mk, ctrlRotOp, Matrix.of_apply, Matrix.one_apply,
    ↓reduceIte]
  by_cases h : ((a2, a), (ah, i)) = ((b2, b), (bh, j))
  · have h1 : ((a1, a2, a), (ah, i)) = ((b1, b2, b), (bh, j)) ↔ a1 = b1 := by
      constructor
      · intro heq; exact congrArg (fun x ↦ x.1.1) heq
      · rintro rfl
        have h12 := congrArg Prod.fst h
        have h34 := congrArg Prod.snd h
        rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h34 with ⟨rfl, rfl⟩
        rfl
    simp only [h, ↓reduceIte, h1]
    cases ah
    · have hR := congrFun (congrFun (rotMatrix_mul_self f) a1) b1
      simpa [Matrix.mul_apply, Matrix.one_apply] using hR
    · have hH := congrFun (congrFun hadamardMatrix_mul_self a1) b1
      simpa [Matrix.mul_apply, Matrix.one_apply] using hH
  · have hne : ((a1, a2, a), (ah, i)) ≠ ((b1, b2, b), (bh, j)) := fun heq ↦
      h (by cases heq; rfl)
    simp [h, hne]

/-- `CR(s)` is unitary. -/
theorem ctrlRotOp_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (f : ℝ) :
    ctrlRotOp (α := α) (ι := ι) f ∈ Matrix.unitaryGroup ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  (ctrlRotOp_isHermitian f).mem_unitaryGroup_of_mul_self (ctrlRotOp_mul_self f)

/-- Select operator `U_{A(f)}` (Eq. 41, `eq:sel_2`, L926–927) acting on ancilla `(a_1, a_2, a)`
and system `(a_h, i)`: selects `σ^x_{a_h} ⊗ I` when `a_1 = 0` and
`|0⟩⟨1|_{a_h} ⊗ U_A + |1⟩⟨0|_{a_h} ⊗ U_A†` when `a_1 = 1`. -/
def selectAfOp {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U_A : Matrix (α × ι) (α × ι) ℂ) :
    Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  Matrix.of fun p q ↦
    if (p.1.1, p.1.2.1, p.2.1) = (q.1.1, q.1.2.1, !q.2.1) then
      if p.1.1 = false then
        if (p.1.2.2, p.2.2) = (q.1.2.2, q.2.2) then 1 else 0
      else
        if p.2.1 = false then U_A (p.1.2.2, p.2.2) (q.1.2.2, q.2.2)
        else U_Aᴴ (p.1.2.2, p.2.2) (q.1.2.2, q.2.2)
    else 0

/-- `U_{A(f)}` is Hermitian for any `U_A` (Eqs. 39, 41). -/
theorem selectAfOp_isHermitian {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U_A : Matrix (α × ι) (α × ι) ℂ) :
    (selectAfOp U_A).IsHermitian := by
  ext ⟨⟨a1, a2, a⟩, ⟨ah, i⟩⟩ ⟨⟨b1, b2, b⟩, ⟨bh, j⟩⟩
  simp only [selectAfOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  cases a1 <;> cases b1 <;> cases ah <;> cases bh <;>
    simp [eq_comm, apply_ite (starRingEnd ℂ)]

/-- `U_{A(f)}` is involutive whenever `U_A` is unitary. -/
theorem selectAfOp_mul_self {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_A : Matrix (α × ι) (α × ι) ℂ}
    (hU : U_A ∈ Matrix.unitaryGroup (α × ι) ℂ) :
    selectAfOp U_A * selectAfOp U_A = 1 := by
  have hUU : U_A * U_Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : U_Aᴴ * U_A = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  ext ⟨⟨a1, a2, a⟩, ⟨ah, i⟩⟩ ⟨⟨b1, b2, b⟩, ⟨bh, j⟩⟩
  rw [Matrix.mul_apply,
    sum_of_equiv_eq_single (equivAI α ι) (a1, a2, !ah) _ (fun q hq ↦ by
      have hne : (a1, a2, ah) ≠ (q.1.1, q.1.2.1, !q.2.1) := by
        intro heq; apply hq
        simp only [equivAI, Equiv.coe_fn_mk]
        rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        simp [h3]
      simp only [selectAfOp, Matrix.of_apply, hne, ↓reduceIte, zero_mul])]
  simp only [equivAI, Equiv.coe_fn_symm_mk, selectAfOp, Matrix.of_apply, Matrix.one_apply,
    Bool.not_not, ↓reduceIte]
  by_cases h : (a1, a2, !ah) = (b1, b2, !bh)
  · rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
    have hah : ah = bh := by cases ah <;> cases bh <;> simp_all
    subst hah
    have hidx : ((a1, a2, a), (ah, i)) = ((a1, a2, b), (ah, j)) ↔ (a, i) = (b, j) := by
      constructor
      · intro heq; exact Prod.ext (congrArg (fun x ↦ x.1.2.2) heq) (congrArg (fun x ↦ x.2.2) heq)
      · intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    simp only [↓reduceIte, hidx]
    cases a1
    · simp [Prod.mk.eta, Finset.sum_ite_eq']
    · cases ah
      · have h1 := congrFun (congrFun hUU (a, i)) (b, j)
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      · have h1 := congrFun (congrFun hUU' (a, i)) (b, j)
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  · have hne : ((a1, a2, a), (ah, i)) ≠ ((b1, b2, b), (bh, j)) := fun heq ↦
      h (by cases heq; rfl)
    simp [h, hne]

/-- `U_{A(f)}` is unitary whenever `U_A` is unitary. -/
theorem selectAfOp_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_A : Matrix (α × ι) (α × ι) ℂ}
    (hU : U_A ∈ Matrix.unitaryGroup (α × ι) ℂ) :
    selectAfOp U_A ∈ Matrix.unitaryGroup ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  (selectAfOp_isHermitian U_A).mem_unitaryGroup_of_mul_self (selectAfOp_mul_self hU)

/-- Reflection matrix `R_0 = I - 2 |i_0⟩⟨i_0|` about `|i_0⟩`. -/
noncomputable def reflectKet {ι : Type*} [DecidableEq ι] (i₀ : ι) : Matrix ι ι ℂ :=
  1 - (2 : ℂ) • ketBra (Cslib.Quantum.ket i₀)

/-- Repaired controlled reflection `CU_{Q_b}` (Eq. 43, L942–946, with `|1⟩⟨1|_{a_h}` on the
second branch and `U_b` on the left / `U_b†` on the right). -/
noncomputable def ctrlProjQbOp {α ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (U_b : Matrix ι ι ℂ) (i₀ : ι) :
    Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  Matrix.of fun p q ↦
    if (p.1, p.2.1) = (q.1, q.2.1) then
      if p.2.1 = true ∧ p.1.2.1 = true then
        (U_b * reflectKet i₀ * U_bᴴ) p.2.2 q.2.2
      else if p.2.2 = q.2.2 then 1 else 0
    else 0

private lemma reflectKet_isHermitian {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    (reflectKet i₀).IsHermitian := by
  rw [reflectKet, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, ketBra_isHermitian]
  simp

private lemma reflectKet_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    reflectKet i₀ * reflectKet i₀ = 1 := by
  have hk : ‖Cslib.Quantum.ket i₀‖ = 1 := Cslib.Quantum.norm_ket i₀
  rw [reflectKet, sub_mul, mul_sub, mul_sub]
  simp only [one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ketBra_mul_self hk]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma conj_reflectKet_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U_b : Matrix ι ι ℂ) (i₀ : ι) :
    (U_b * reflectKet i₀ * U_bᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, reflectKet_isHermitian, Matrix.mul_assoc]

private lemma conj_reflectKet_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U_b : Matrix ι ι ℂ} (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) :
    (U_b * reflectKet i₀ * U_bᴴ) * (U_b * reflectKet i₀ * U_bᴴ) = 1 := by
  have h1 : U_bᴴ * U_b = 1 := Matrix.mem_unitaryGroup_iff'.mp hUb
  have h2 : U_b * U_bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUb
  calc
    (U_b * reflectKet i₀ * U_bᴴ) * (U_b * reflectKet i₀ * U_bᴴ)
      = U_b * reflectKet i₀ * (U_bᴴ * U_b) * reflectKet i₀ * U_bᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U_b * (reflectKet i₀ * reflectKet i₀) * U_bᴴ := by
        rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [reflectKet_mul_self, Matrix.mul_one, h2]

/-- Repaired `CU_{Q_b}` is Hermitian. -/
theorem ctrlProjQbOp_isHermitian {α ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (U_b : Matrix ι ι ℂ) (i₀ : ι) :
    (ctrlProjQbOp (α := α) U_b i₀).IsHermitian := by
  ext ⟨⟨a1, a2, a⟩, ⟨ah, i⟩⟩ ⟨⟨b1, b2, b⟩, ⟨bh, j⟩⟩
  simp only [ctrlProjQbOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : ((a1, a2, a), ah) = ((b1, b2, b), bh)
  · rcases Prod.mk.inj h with ⟨h1, rfl⟩
    cases h1
    simp only [↓reduceIte]
    by_cases hact : ah = true ∧ a2 = true
    · simp only [hact]
      have hH := congrFun (congrFun (conj_reflectKet_isHermitian U_b i₀) i) j
      simpa [Matrix.conjTranspose_apply] using hH
    · simp only [hact, ↓reduceIte]
      by_cases hij : i = j <;> simp [hij, eq_comm]
  · have hsym : ((b1, b2, b), bh) ≠ ((a1, a2, a), ah) := fun hs ↦ h hs.symm
    simp [h, hsym]

/-- Repaired `CU_{Q_b}` is involutive whenever `U_b` is unitary. -/
theorem ctrlProjQbOp_mul_self {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_b : Matrix ι ι ℂ}
    (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) :
    ctrlProjQbOp (α := α) U_b i₀ * ctrlProjQbOp U_b i₀ = 1 := by
  ext ⟨⟨a1, a2, a⟩, ⟨ah, i⟩⟩ ⟨⟨b1, b2, b⟩, ⟨bh, j⟩⟩
  rw [Matrix.mul_apply,
    sum_of_equiv_eq_single (equivSysI α ι) ((a1, a2, a), ah) _ (fun q hq ↦ by
      simp only [equivSysI, Equiv.coe_fn_mk] at hq
      simp only [ctrlProjQbOp, Matrix.of_apply, hq.symm, ↓reduceIte, zero_mul])]
  simp only [equivSysI, Equiv.coe_fn_symm_mk, ctrlProjQbOp, Matrix.of_apply, Matrix.one_apply,
    ↓reduceIte]
  by_cases h : ((a1, a2, a), ah) = ((b1, b2, b), bh)
  · rcases Prod.mk.inj h with ⟨h1, rfl⟩
    cases h1
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    by_cases hact : ah = true ∧ a2 = true
    · simp only [hact]
      have hsq := congrFun (congrFun (conj_reflectKet_mul_self hUb i₀) i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using hsq
    · simp [hact]
  · have hne : ((a1, a2, a), (ah, i)) ≠ ((b1, b2, b), (bh, j)) := fun heq ↦
      h (by cases heq; rfl)
    simp [h, hne]

/-- Repaired `CU_{Q_b}` is unitary whenever `U_b` is unitary. -/
theorem ctrlProjQbOp_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_b : Matrix ι ι ℂ}
    (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) :
    ctrlProjQbOp (α := α) U_b i₀ ∈
      Matrix.unitaryGroup ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  (ctrlProjQbOp_isHermitian U_b i₀).mem_unitaryGroup_of_mul_self (ctrlProjQbOp_mul_self hUb i₀)

/-- Hadamard gate applied on the `a_2` ancilla qubit. -/
noncomputable def hadamardA2Op {α ι : Type*} [DecidableEq α] [DecidableEq ι] :
    Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  Matrix.of fun p q ↦
    if (p.1.1, p.1.2.2, p.2) = (q.1.1, q.1.2.2, q.2) then
      Cslib.Quantum.Gate.hadamardMatrix p.1.2.1 q.1.2.1
    else 0

/-- `H_{a_2}` is Hermitian. -/
theorem hadamardA2Op_isHermitian {α ι : Type*} [DecidableEq α] [DecidableEq ι] :
    (hadamardA2Op (α := α) (ι := ι)).IsHermitian := by
  ext ⟨⟨a1, a2, a⟩, ⟨ah, i⟩⟩ ⟨⟨b1, b2, b⟩, ⟨bh, j⟩⟩
  simp only [hadamardA2Op, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : (a1, a, (ah, i)) = (b1, b, (bh, j))
  · simp only [h, ↓reduceIte]
    have hH := congrFun (congrFun hadamardMatrix_isHermitian a2) b2
    simpa [Matrix.conjTranspose_apply] using hH
  · have hsym : (b1, b, (bh, j)) ≠ (a1, a, (ah, i)) := fun hs ↦ h hs.symm
    simp [h, hsym]

/-- `H_{a_2}` is involutive. -/
theorem hadamardA2Op_mul_self {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] :
    hadamardA2Op (α := α) (ι := ι) * hadamardA2Op = 1 := by
  ext ⟨⟨a1, a2, a⟩, ⟨ah, i⟩⟩ ⟨⟨b1, b2, b⟩, ⟨bh, j⟩⟩
  rw [Matrix.mul_apply,
    sum_of_equiv_eq_single (equivA2 α ι) (a1, a, (ah, i)) _ (fun q hq ↦ by
      simp only [equivA2, Equiv.coe_fn_mk] at hq
      simp only [hadamardA2Op, Matrix.of_apply, hq.symm, ↓reduceIte, zero_mul])]
  simp only [equivA2, Equiv.coe_fn_symm_mk, hadamardA2Op, Matrix.of_apply, Matrix.one_apply,
    ↓reduceIte]
  by_cases h : (a1, a, (ah, i)) = (b1, b, (bh, j))
  · have h1 : ((a1, a2, a), (ah, i)) = ((b1, b2, b), (bh, j)) ↔ a2 = b2 := by
      constructor
      · intro heq; exact congrArg (fun x ↦ x.1.2.1) heq
      · rintro rfl
        rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        rfl
    simp only [h, ↓reduceIte, h1]
    have hH := congrFun (congrFun hadamardMatrix_mul_self a2) b2
    simpa [Matrix.mul_apply, Matrix.one_apply] using hH
  · have hne : ((a1, a2, a), (ah, i)) ≠ ((b1, b2, b), (bh, j)) := fun heq ↦
      h (by cases heq; rfl)
    simp [h, hne]

/-- Hadamard-conjugated projector block `P_2 = H_{a_2} · CU_{Q_b} · H_{a_2}`. -/
noncomputable def projBlockOp {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (U_b : Matrix ι ι ℂ) (i₀ : ι) :
    Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  hadamardA2Op * ctrlProjQbOp U_b i₀ * hadamardA2Op

/-- `P_2` is Hermitian. -/
theorem projBlockOp_isHermitian {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (U_b : Matrix ι ι ℂ) (i₀ : ι) :
    (projBlockOp (α := α) U_b i₀).IsHermitian := by
  rw [projBlockOp, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hadamardA2Op_isHermitian, ctrlProjQbOp_isHermitian, Matrix.mul_assoc]

/-- `P_2` is involutive whenever `U_b` is unitary. -/
theorem projBlockOp_mul_self {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_b : Matrix ι ι ℂ}
    (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) :
    projBlockOp (α := α) U_b i₀ * projBlockOp U_b i₀ = 1 := by
  calc
    projBlockOp (α := α) U_b i₀ * projBlockOp U_b i₀
      = hadamardA2Op * ctrlProjQbOp U_b i₀ * (hadamardA2Op * hadamardA2Op) *
          ctrlProjQbOp U_b i₀ * hadamardA2Op := by
        simp only [projBlockOp, Matrix.mul_assoc]
    _ = hadamardA2Op * (ctrlProjQbOp U_b i₀ * ctrlProjQbOp U_b i₀) * hadamardA2Op := by
        rw [hadamardA2Op_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [ctrlProjQbOp_mul_self hUb i₀, Matrix.mul_one, hadamardA2Op_mul_self]

/-- Complete positive-definite block-encoding unitary
`U_block(s) = P_2 · CR(s) · U_{A(f)} · CR(s) · P_2` (Appendix B.1, Fig. `fig:block`,
L947–956). -/
noncomputable def pdBlockEncoding {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (U_A : Matrix (α × ι) (α × ι) ℂ)
    (U_b : Matrix ι ι ℂ) (i₀ : ι) (f : ℝ) :
    Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  projBlockOp U_b i₀ * ctrlRotOp f * selectAfOp U_A * ctrlRotOp f * projBlockOp U_b i₀

/-- `pdBlockEncoding` is Hermitian. -/
theorem pdBlockEncoding_isHermitian {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (U_A : Matrix (α × ι) (α × ι) ℂ)
    (U_b : Matrix ι ι ℂ) (i₀ : ι) (f : ℝ) :
    (pdBlockEncoding U_A U_b i₀ f).IsHermitian := by
  rw [pdBlockEncoding, Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_mul, (projBlockOp_isHermitian U_b i₀).eq,
    (ctrlRotOp_isHermitian f).eq, (selectAfOp_isHermitian U_A).eq, Matrix.mul_assoc]

/-- `pdBlockEncoding` is involutive whenever `U_A` and `U_b` are unitary. -/
theorem pdBlockEncoding_mul_self {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_A : Matrix (α × ι) (α × ι) ℂ}
    (hUA : U_A ∈ Matrix.unitaryGroup (α × ι) ℂ)
    {U_b : Matrix ι ι ℂ} (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) (f : ℝ) :
    pdBlockEncoding U_A U_b i₀ f * pdBlockEncoding U_A U_b i₀ f = 1 := by
  set P := projBlockOp (α := α) U_b i₀
  set R := ctrlRotOp (α := α) (ι := ι) f
  set S := selectAfOp U_A
  have hP : P * P = 1 := projBlockOp_mul_self hUb i₀
  have hR : R * R = 1 := ctrlRotOp_mul_self f
  have hS : S * S = 1 := selectAfOp_mul_self hUA
  calc
    (P * R * S * R * P) * (P * R * S * R * P)
      = P * R * S * R * (P * P) * R * S * R * P := by simp only [Matrix.mul_assoc]
    _ = P * R * S * (R * R) * S * R * P := by rw [hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = P * R * (S * S) * R * P := by rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = P * (R * R) * P := by rw [hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hR, Matrix.mul_one, hP]

/-- `pdBlockEncoding` is unitary whenever `U_A` and `U_b` are unitary. -/
theorem pdBlockEncoding_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_A : Matrix (α × ι) (α × ι) ℂ}
    (hUA : U_A ∈ Matrix.unitaryGroup (α × ι) ℂ)
    {U_b : Matrix ι ι ℂ} (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) (f : ℝ) :
    pdBlockEncoding U_A U_b i₀ f ∈
      Matrix.unitaryGroup ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  (pdBlockEncoding_isHermitian U_A U_b i₀ f).mem_unitaryGroup_of_mul_self
    (pdBlockEncoding_mul_self hUA hUb i₀ f)

private lemma projBlockOp_apply_explicit {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_b : Matrix ι ι ℂ}
    (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) (b : EuclideanSpace ℂ ι)
    (hUb_ket : U_b *ᵥ (Cslib.Quantum.ket i₀).ofLp = b.ofLp)
    (a1 b1 a2 b2 : Bool) (a c : α) (ah bh : Bool) (i j : ι) :
    projBlockOp U_b i₀ ((a1, a2, a), (ah, i)) ((b1, b2, c), (bh, j)) =
      if (a1, a, ah) = (b1, c, bh) then
        if ah = false then
          if a2 = b2 ∧ i = j then 1 else 0
        else
          if a2 = b2 then projPerp b i j else ketBra b i j
      else 0 := by
  have hconj : U_b * reflectKet i₀ * U_bᴴ = 1 - (2 : ℂ) • ketBra b := by
    have hUU : U_b * U_bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUb
    rw [reflectKet, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU,
      Matrix.mul_smul, Matrix.smul_mul,
      unitary_mul_ketBra_ket_mul_conjTranspose U_b i₀ b hUb_ket]
  rw [projBlockOp]
  set M : Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
    hadamardA2Op * ctrlProjQbOp U_b i₀
  rw [Matrix.mul_apply,
    sum_of_equiv_eq_single (equivA2 α ι) (b1, c, (bh, j)) _ (fun q hq ↦ by
      simp only [equivA2, Equiv.coe_fn_mk] at hq
      simp only [hadamardA2Op, Matrix.of_apply, hq, ↓reduceIte, mul_zero])]
  simp only [equivA2, Equiv.coe_fn_symm_mk, hadamardA2Op, Matrix.of_apply, ↓reduceIte]
  have hfirst : ∀ d2 : Bool,
      M ((a1, a2, a), (ah, i)) ((b1, d2, c), (bh, j)) =
      if (a1, a, ah) = (b1, c, bh) then
        Cslib.Quantum.Gate.hadamardMatrix a2 d2 *
          (if ah = true ∧ d2 = true then (1 - (2 : ℂ) • ketBra b) i j
            else if i = j then 1 else 0)
      else 0 := by
    intro d2
    dsimp only [M]
    rw [Matrix.mul_apply,
      sum_of_equiv_eq_single (equivA2 α ι) (a1, a, (ah, i)) _ (fun q hq ↦ by
        simp only [equivA2, Equiv.coe_fn_mk] at hq
        simp only [hadamardA2Op, Matrix.of_apply, hq.symm, ↓reduceIte, zero_mul])]
    simp only [equivA2, Equiv.coe_fn_symm_mk, hadamardA2Op, ctrlProjQbOp, Matrix.of_apply,
      ↓reduceIte]
    rw [Finset.sum_eq_single d2]
    · by_cases h : (a1, a, ah) = (b1, c, bh)
      · rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        simp [hconj]
      · have hne : ((a1, d2, a), ah) ≠ ((b1, d2, c), bh) := fun heq ↦ by
          apply h
          rcases Prod.mk.inj heq with ⟨h1, rfl⟩
          rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨_, rfl⟩
          rfl
        simp [h, hne]
    · intro e2 _ he2
      have hne : ((a1, e2, a), ah) ≠ ((b1, d2, c), bh) := fun heq ↦
        he2 (congrArg (fun x ↦ x.1.2.1) heq)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ d2) h
  simp only [hfirst]
  by_cases h : (a1, a, ah) = (b1, c, bh)
  · have h2' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
      rw [sq, hadamard_inv_sqrt2_sq]
    simp only [h, ↓reduceIte, Fintype.sum_bool, Cslib.Quantum.Gate.hadamardMatrix,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, projPerp_apply,
      ketBra_apply]
    cases ah <;> cases a2 <;> cases b2 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, true_and,
        false_and, Bool.and_false, Bool.and_true, ↓reduceIte] <;>
      (by_cases hij : i = j <;>
        simp only [hij, ↓reduceIte, zero_mul, mul_zero, add_zero] <;>
        ring_nf)
    all_goals (simp only [h2']; ring)
  · simp [h]

private lemma blockProject_sandwich {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι]
    {U_b : Matrix ι ι ℂ} (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι)
    {b : EuclideanSpace ℂ ι} (hUb_ket : U_b *ᵥ (Cslib.Quantum.ket i₀).ofLp = b.ofLp)
    (a₀ : α) (M : Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ)
    (K : Matrix ι ι ℂ) (c : ℂ)
    (hM : ∀ b2 d2 ah bh : Bool, ∀ i j : ι,
      M ((false, b2, a₀), (ah, i)) ((false, d2, a₀), (bh, j)) =
      if b2 = d2 ∧ ah = !bh then c * K i j else 0) :
    blockProject (projBlockOp U_b i₀ * M * projBlockOp U_b i₀) (false, false, a₀) =
      c • (ketBraBit false true ⊗ₖ (K * projPerp b) +
           ketBraBit true false ⊗ₖ (projPerp b * K)) := by
  ext ⟨ah, i⟩ ⟨bh, j⟩
  rw [blockProject_apply, Matrix.mul_apply,
    sum_of_equiv_eq_single (equivA2I α ι) (false, a₀, bh) _ (fun q hq ↦ by
      simp only [equivA2I, Equiv.coe_fn_mk] at hq
      rw [projBlockOp_apply_explicit hUb i₀ b hUb_ket]
      simp only [hq, ↓reduceIte, mul_zero])]
  have hinner : ∀ (b2 : Bool) (k : ι),
      (projBlockOp (α := α) U_b i₀ * M) ((false, false, a₀), (ah, i)) ((false, b2, a₀), (bh, k)) =
      ∑ l : ι,
        projBlockOp U_b i₀ ((false, false, a₀), (ah, i)) ((false, b2, a₀), (ah, l)) *
        M ((false, b2, a₀), (ah, l)) ((false, b2, a₀), (bh, k)) := by
    intro b2 k
    rw [Matrix.mul_apply,
      sum_of_equiv_eq_single (equivA2I α ι) (false, a₀, ah) _ (fun q hq ↦ by
        simp only [equivA2I, Equiv.coe_fn_mk] at hq
        rw [projBlockOp_apply_explicit hUb i₀ b hUb_ket]
        simp only [hq.symm, ↓reduceIte, zero_mul])]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b2]
    · rfl
    · intro c2 _ hc2
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [equivA2I, hM, hc2]
    · intro h; exact absurd (Finset.mem_univ b2) h
  rw [Fintype.sum_prod_type]
  simp only [equivA2I, Equiv.coe_fn_symm_mk, hinner, hM,
    projBlockOp_apply_explicit hUb i₀ b hUb_ket, Matrix.smul_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, ketBraBit_apply, Matrix.mul_apply, smul_eq_mul, Fintype.sum_bool]
  cases ah <;> cases bh
  · simp
  · simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, and_false, and_true,
      true_and, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      one_mul, ite_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, and_false, and_true,
      true_and, false_and, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
      one_mul, mul_one, mul_ite]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · simp

/-- **Main Positive-Definite Block Encoding Theorem** (Appendix B.1, Eq. 44, L953):
if `U_A` is a unitary block encoding of Hermitian `A` (`blockProject U_A a₀ = A`) and `U_b` is a
unitary preparing `|b⟩ = U_b |i₀⟩`, then projecting `pdBlockEncoding U_A U_b i₀ f` onto
`|0, 0, a₀⟩` yields `H(s) / √(2 [(1 - f)² + f²])` exactly, using a single shared ancilla qubit
`a_2`. -/
theorem blockProject_pdBlockEncoding {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {U_A : Matrix (α × ι) (α × ι) ℂ} (a₀ : α) (hUA_block : blockProject U_A a₀ = A)
    {U_b : Matrix ι ι ℂ} (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι)
    {b : EuclideanSpace ℂ ι} (hUb_ket : U_b *ᵥ (Cslib.Quantum.ket i₀).ofLp = b.ofLp)
    (f : ℝ) :
    blockProject (pdBlockEncoding U_A U_b i₀ f) (false, false, a₀) =
      ((blockEncodingPrefactor f : ℝ) : ℂ) • pdHamiltonian A b f := by
  have hUA_entry : ∀ i j, U_A (a₀, i) (a₀, j) = A i j := fun i j ↦
    congrFun (congrFun hUA_block i) j
  have hUAstar_entry : ∀ i j, U_Aᴴ (a₀, i) (a₀, j) = A i j := fun i j ↦ by
    have h1 := congrFun (congrFun (blockProject_conjTranspose U_A a₀) i) j
    rw [hUA_block, hA] at h1
    exact h1
  set L : Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
    ctrlRotOp f * selectAfOp U_A
  set M : Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
    L * ctrlRotOp f
  have hmid : ∀ b2 d2 ah bh : Bool, ∀ i j : ι,
      M ((false, b2, a₀), (ah, i)) ((false, d2, a₀), (bh, j)) =
      if b2 = d2 ∧ ah = !bh then
        ((blockEncodingPrefactor f : ℝ) : ℂ) *
          ((((1 - f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (f : ℂ) • A) i j)
      else 0 := by
    intro b2 d2 ah bh i j
    dsimp only [M]
    rw [Matrix.mul_apply,
      sum_of_equiv_eq_single (equivA1 α ι) ((d2, a₀), (bh, j)) _ (fun q hq ↦ by
        simp only [equivA1, Equiv.coe_fn_mk] at hq
        simp only [ctrlRotOp, Matrix.of_apply, hq, ↓reduceIte, mul_zero])]
    have hleft : ∀ c1 : Bool,
        L ((false, b2, a₀), (ah, i)) ((c1, d2, a₀), (bh, j)) =
        if b2 = d2 ∧ ah = !bh then
          (if ah = false then rotMatrix f false c1
            else Cslib.Quantum.Gate.hadamardMatrix false c1) *
          (if c1 = false then if i = j then 1 else 0
            else if ah = false then U_A (a₀, i) (a₀, j) else U_Aᴴ (a₀, i) (a₀, j))
        else 0 := by
      intro c1
      dsimp only [L]
      rw [Matrix.mul_apply,
        sum_of_equiv_eq_single (equivA1 α ι) ((b2, a₀), (ah, i)) _ (fun q hq ↦ by
          simp only [equivA1, Equiv.coe_fn_mk] at hq
          simp only [ctrlRotOp, Matrix.of_apply, hq.symm, ↓reduceIte, zero_mul])]
      rw [Finset.sum_eq_single c1]
      · simp only [equivA1, Equiv.coe_fn_symm_mk, ctrlRotOp, selectAfOp, Matrix.of_apply,
          ↓reduceIte, Prod.mk.injEq, true_and]
        by_cases hbd : b2 = d2 ∧ ah = !bh <;> simp [hbd]
      · intro e1 _ he1
        simp [equivA1, selectAfOp, he1]
      · intro h; exact absurd (Finset.mem_univ c1) h
    simp only [equivA1, Equiv.coe_fn_symm_mk, hleft, ctrlRotOp, Matrix.of_apply, ↓reduceIte]
    by_cases hbd : b2 = d2 ∧ ah = !bh
    · rcases hbd with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Fintype.sum_bool, hUA_entry, hUAstar_entry,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Cslib.Quantum.Gate.hadamardMatrix, rotMatrix, Matrix.of_apply]
      cases bh <;> simp only [Bool.not_false, Bool.not_true, Bool.true_eq_false,
        Bool.false_eq_true, Bool.false_and, Bool.and_false, ↓reduceIte, ← prefactor_eq_mul] <;>
        ring
    · simp [hbd]
  have hsand := blockProject_sandwich hUb i₀ hUb_ket a₀ M
    (((1 - f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (f : ℂ) • A)
    ((blockEncodingPrefactor f : ℝ) : ℂ) hmid
  rw [pdBlockEncoding, pdHamiltonian_eq_blocks]
  have hassoc :
      projBlockOp U_b i₀ * ctrlRotOp f * selectAfOp U_A * ctrlRotOp f * projBlockOp U_b i₀ =
      projBlockOp U_b i₀ * M * projBlockOp U_b i₀ := by
    simp only [M, L, Matrix.mul_assoc]
  rw [hassoc, hsand]

/-! ### Qubitized Quantum Walk Operator (Appendix B.1, L956) -/

/-- Reflection operator `R_anc = (2 |0⟩⟨0|_{a_1,a_2,a} - I) ⊗ I_{a_h, ψ}` about the zero state
of all ancilla registers except `a_h` (L956). -/
noncomputable def ancillaReflection {α ι : Type*} [DecidableEq α] [DecidableEq ι] (a₀ : α) :
    Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  ((2 : ℂ) • ketBra (Cslib.Quantum.ket (false, false, a₀)) - 1) ⊗ₖ
    (1 : Matrix (Bool × ι) (Bool × ι) ℂ)

/-- `ancillaReflection` is Hermitian. -/
theorem ancillaReflection_isHermitian {α ι : Type*} [DecidableEq α] [DecidableEq ι] (a₀ : α) :
    (ancillaReflection (ι := ι) a₀).IsHermitian := by
  rw [ancillaReflection, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, ketBra_isHermitian]
  simp

/-- `ancillaReflection` is involutive. -/
theorem ancillaReflection_mul_self {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (a₀ : α) :
    ancillaReflection (ι := ι) a₀ * ancillaReflection a₀ = 1 := by
  have hk : ‖Cslib.Quantum.ket (false, false, a₀)‖ = 1 := Cslib.Quantum.norm_ket _
  rw [ancillaReflection, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hleft : ((2 : ℂ) • ketBra (Cslib.Quantum.ket (false, false, a₀)) - 1) *
      ((2 : ℂ) • ketBra (Cslib.Quantum.ket (false, false, a₀)) - 1) = 1 := by
    rw [sub_mul, mul_sub, mul_sub]
    simp only [one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ketBra_mul_self hk]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hleft, Matrix.one_kronecker_one]

/-- `ancillaReflection` is unitary. -/
theorem ancillaReflection_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (a₀ : α) :
    ancillaReflection (ι := ι) a₀ ∈
      Matrix.unitaryGroup ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  (ancillaReflection_isHermitian a₀).mem_unitaryGroup_of_mul_self
    (ancillaReflection_mul_self a₀)

/-- Qubitized quantum walk operator `W(s) = R_anc · U_block(s)` (Appendix B.1, L956). -/
noncomputable def pdWalkOperator {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (U_A : Matrix (α × ι) (α × ι) ℂ)
    (U_b : Matrix ι ι ℂ) (i₀ : ι) (a₀ : α) (f : ℝ) :
    Matrix ((Bool × Bool × α) × (Bool × ι)) ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  ancillaReflection a₀ * pdBlockEncoding U_A U_b i₀ f

/-- `pdWalkOperator` is unitary whenever `U_A` and `U_b` are unitary. -/
theorem pdWalkOperator_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_A : Matrix (α × ι) (α × ι) ℂ}
    (hUA : U_A ∈ Matrix.unitaryGroup (α × ι) ℂ)
    {U_b : Matrix ι ι ℂ} (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) (a₀ : α) (f : ℝ) :
    pdWalkOperator U_A U_b i₀ a₀ f ∈
      Matrix.unitaryGroup ((Bool × Bool × α) × (Bool × ι)) ℂ :=
  mul_mem (ancillaReflection_mem_unitaryGroup a₀) (pdBlockEncoding_mem_unitaryGroup hUA hUb i₀ f)

/-- Tensor embedding `|0, 0, a₀⟩ ⊗ |v⟩` into the full block-encoding register. -/
noncomputable def ancZeroEmbed {α ι : Type*} [DecidableEq α] (a₀ : α)
    (v : EuclideanSpace ℂ (Bool × ι)) :
    EuclideanSpace ℂ ((Bool × Bool × α) × (Bool × ι)) :=
  WithLp.toLp 2 fun p ↦ if p.1 = (false, false, a₀) then v.ofLp p.2 else 0

/-- **Qubitization action on zero-eigenstates**: for any zero-eigenstate `v` of `H(s)`,
applying the qubitized walk operator twice negates `|0⟩_anc ⊗ |v⟩` (corresponding to walk
eigenvalues `±i = e^{±i arccos(0)}`). -/
theorem pdWalkOperator_sq_mulVec_zeroEigenstate {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {U_A : Matrix (α × ι) (α × ι) ℂ} (hUA : U_A ∈ Matrix.unitaryGroup (α × ι) ℂ)
    (a₀ : α) (hUA_block : blockProject U_A a₀ = A)
    {U_b : Matrix ι ι ℂ} (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι)
    {b : EuclideanSpace ℂ ι} (hUb_ket : U_b *ᵥ (Cslib.Quantum.ket i₀).ofLp = b.ofLp)
    (f : ℝ) (v : EuclideanSpace ℂ (Bool × ι))
    (hv : pdHamiltonian A b f *ᵥ v.ofLp = 0) :
    (pdWalkOperator U_A U_b i₀ a₀ f * pdWalkOperator U_A U_b i₀ a₀ f) *ᵥ
      (ancZeroEmbed a₀ v).ofLp = -((ancZeroEmbed a₀ v).ofLp) := by
  set U := pdBlockEncoding U_A U_b i₀ f
  set R := ancillaReflection (ι := ι) a₀
  set ψ₀ : (Bool × Bool × α) × (Bool × ι) → ℂ := (ancZeroEmbed a₀ v).ofLp
  have hRψ₀ : R *ᵥ ψ₀ = ψ₀ := by
    ext ⟨g, x⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [R, ancillaReflection, ψ₀, ancZeroEmbed, Matrix.kroneckerMap_apply,
      Matrix.sub_apply, Matrix.smul_apply, ketBra_apply, Cslib.Quantum.ket_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (false, false, a₀)]
    · rw [Finset.sum_eq_single x]
      · by_cases hg : g = (false, false, a₀)
        · simp [hg]; ring
        · simp [hg]
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro g' _ hg'; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hg']
    · intro h; exact absurd (Finset.mem_univ (false, false, a₀)) h
  have hUψ₀_zero : ∀ x : Bool × ι, (U *ᵥ ψ₀) ((false, false, a₀), x) = 0 := by
    intro x
    have hproj := blockProject_pdBlockEncoding hA a₀ hUA_block hUb i₀ hUb_ket f
    have hcalc : (U *ᵥ ψ₀) ((false, false, a₀), x) =
        (blockProject U (false, false, a₀) *ᵥ v.ofLp) x := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
      simp only [blockProject_apply, ψ₀, ancZeroEmbed]
      rw [Finset.sum_eq_single (false, false, a₀)]
      · simp
      · intro g' _ hg'; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hg']
      · intro h; exact absurd (Finset.mem_univ (false, false, a₀)) h
    rw [hcalc, hproj, Matrix.smul_mulVec, hv, smul_zero, Pi.zero_apply]
  have hRUψ₀ : R *ᵥ (U *ᵥ ψ₀) = -(U *ᵥ ψ₀) := by
    ext ⟨g, x⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [R, ancillaReflection, Matrix.kroneckerMap_apply, Matrix.sub_apply,
      Matrix.smul_apply, ketBra_apply, Cslib.Quantum.ket_apply, Matrix.one_apply, smul_eq_mul,
      Pi.neg_apply]
    have hsum_y : ∀ g' : Bool × Bool × α,
        (∑ y : Bool × ι,
          (((2 : ℂ) * ((if g = (false, false, a₀) then 1 else 0) *
              star (if g' = (false, false, a₀) then (1 : ℂ) else 0)) -
            if g = g' then 1 else 0) * if x = y then 1 else 0) *
          (U *ᵥ ψ₀) (g', y)) =
        ((2 : ℂ) * ((if g = (false, false, a₀) then 1 else 0) *
            star (if g' = (false, false, a₀) then (1 : ℂ) else 0)) -
          if g = g' then 1 else 0) * (U *ᵥ ψ₀) (g', x) := by
      intro g'
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hstep1 :
        (∑ g' : Bool × Bool × α, ∑ y : Bool × ι,
          (((2 : ℂ) * ((if g = (false, false, a₀) then 1 else 0) *
              star (if g' = (false, false, a₀) then (1 : ℂ) else 0)) -
            if g = g' then 1 else 0) * if x = y then 1 else 0) *
          (U *ᵥ ψ₀) (g', y)) =
        ∑ g' : Bool × Bool × α,
          ((2 : ℂ) * ((if g = (false, false, a₀) then 1 else 0) *
              star (if g' = (false, false, a₀) then (1 : ℂ) else 0)) -
            if g = g' then 1 else 0) * (U *ᵥ ψ₀) (g', x) :=
      Finset.sum_congr rfl fun g' _ ↦ hsum_y g'
    rw [hstep1]
    have hterm :
        (∑ g' : Bool × Bool × α,
          ((2 : ℂ) * ((if g = (false, false, a₀) then 1 else 0) *
              star (if g' = (false, false, a₀) then (1 : ℂ) else 0)) -
            if g = g' then 1 else 0) * (U *ᵥ ψ₀) (g', x)) =
        ∑ g' : Bool × Bool × α, -(if g = g' then (1 : ℂ) else 0) * (U *ᵥ ψ₀) (g', x) := by
      refine Finset.sum_congr rfl fun g' _ ↦ ?_
      by_cases hg' : g' = (false, false, a₀)
      · subst hg'; simp [hUψ₀_zero x]
      · simp [hg']
    rw [hterm, Finset.sum_eq_single g]
    · simp
    · intro g' _ hg'; simp [hg'.symm]
    · intro h; exact absurd (Finset.mem_univ g) h
  have hU2 : U * U = 1 := pdBlockEncoding_mul_self hUA hUb i₀ f
  calc
    (pdWalkOperator U_A U_b i₀ a₀ f * pdWalkOperator U_A U_b i₀ a₀ f) *ᵥ ψ₀
      = R *ᵥ (U *ᵥ (R *ᵥ (U *ᵥ ψ₀))) := by
        simp only [pdWalkOperator, U, R, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = R *ᵥ (U *ᵥ (-(U *ᵥ ψ₀))) := by rw [hRUψ₀]
    _ = -(R *ᵥ ((U * U) *ᵥ ψ₀)) := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]
    _ = -(R *ᵥ ψ₀) := by rw [hU2, Matrix.one_mulVec]
    _ = -ψ₀ := by rw [hRψ₀]

/-! ### Formalization-Note Counterexamples for Literal Eq. (43) (L942–946) -/

/-- Literal Eq. (43) (L943–945) with duplicate `|0⟩⟨0|_{a_h}` and swapped `U_b†`/`U_b`. -/
noncomputable def ctrlProjQbLiteral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U_b : Matrix ι ι ℂ) (i₀ : ι) :
    Matrix (Bool × Bool × ι) (Bool × Bool × ι) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_bᴴ)) *
    (ketBraBit false false ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) +
      ketBraBit false false ⊗ₖ
        (ketBraBit false false ⊗ₖ (1 : Matrix ι ι ℂ) +
          ketBraBit true true ⊗ₖ reflectKet i₀)) *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b))

/-- **Formalization-note counterexample 1 (Eq. 43 duplicate `|0⟩⟨0|_{a_h}`)**: literal Eq. (43)
is not unitary even for `ι = Unit` and `U_b = 1` (its `|0, 0⟩` diagonal entry is `2`). -/
theorem ctrlProjQbLiteral_not_mem_unitaryGroup :
    ctrlProjQbLiteral (1 : Matrix Unit Unit ℂ) () ∉
      Matrix.unitaryGroup (Bool × Bool × Unit) ℂ := by
  intro hu
  have hUU : ctrlProjQbLiteral (1 : Matrix Unit Unit ℂ) () *
      (ctrlProjQbLiteral (1 : Matrix Unit Unit ℂ) ())ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hu
  have h1 := congrFun (congrFun hUU (false, false, ())) (false, false, ())
  simp only [ctrlProjQbLiteral, reflectKet, Matrix.mul_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, ketBraBit_apply, ketBra_apply, Cslib.Quantum.ket_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, smul_eq_mul] at h1
  norm_num at h1

/-- **Formalization-note counterexample 2 (Eq. 43 swapped `U_b†`/`U_b`)**: for the `3 × 3` cyclic
shift unitary `U_b |0⟩ = |1⟩, U_b |1⟩ = |2⟩, U_b |2⟩ = |0⟩`, conjugating `I - 2 |0⟩⟨0|` by
`U_b† (·) U_b` projects onto `|2⟩⊥` instead of `|1⟩⊥ = Q_b`. -/
theorem ctrlProjQbSwapped_ne_projPerp :
    let U_b : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if i = j + 1 then 1 else 0
    let b : EuclideanSpace ℂ (Fin 3) := Cslib.Quantum.ket (1 : Fin 3)
    U_b ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      U_b *ᵥ (Cslib.Quantum.ket (0 : Fin 3)).ofLp = b.ofLp ∧
      ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 3) (Fin 3) ℂ) + U_bᴴ * reflectKet (0 : Fin 3) * U_b) ≠
        projPerp b := by
  intro U_b b
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [U_b, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  · ext i
    simp only [U_b, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Cslib.Quantum.ket_apply,
      Fin.sum_univ_three]
    fin_cases i <;> simp
  · intro h
    have hentry := congrFun (congrFun h 1) 1
    simp only [U_b, b, reflectKet, projPerp_apply, ketBra_apply, Cslib.Quantum.ket_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_three,
      smul_eq_mul] at hentry
    norm_num at hentry

/-! ### Non-Hermitian Block Encoding (Appendix B.2, L965–990) -/

/-- Select operator for the non-Hermitian adiabatic Hamiltonian `H(s)` (Appendix B.2, L965–990),
acting on ancilla `(a_1, a_2, a)` and system `(a_{h2}, a_{h1}, i)`:
selects `σ^x_{a_{h2}} ⊗ σ^z_{a_{h1}} ⊗ I` when `a_1 = 0`, and
`σ^x_{a_{h2}} ⊗ (|0⟩⟨1|_{a_{h1}} ⊗ U_A + |1⟩⟨0|_{a_{h1}} ⊗ U_A†)` when `a_1 = 1`. -/
def selectNonHermAfOp {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U_A : Matrix (α × ι) (α × ι) ℂ) :
    Matrix ((Bool × Bool × α) × (Bool × Bool × ι))
      ((Bool × Bool × α) × (Bool × Bool × ι)) ℂ :=
  Matrix.of fun p q ↦
    if (p.1.1, p.1.2.1, p.2.1) = (q.1.1, q.1.2.1, !q.2.1) then
      if p.1.1 = false then
        if (p.2.2.1, p.1.2.2, p.2.2.2) = (q.2.2.1, q.1.2.2, q.2.2.2) then
          if p.2.2.1 = true then -1 else 1
        else 0
      else
        if p.2.2.1 = !q.2.2.1 then
          if p.2.2.1 = false then U_A (p.1.2.2, p.2.2.2) (q.1.2.2, q.2.2.2)
          else U_Aᴴ (p.1.2.2, p.2.2.2) (q.1.2.2, q.2.2.2)
        else 0
    else 0

/-- `selectNonHermAfOp` is Hermitian for any `U_A`. -/
theorem selectNonHermAfOp_isHermitian {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U_A : Matrix (α × ι) (α × ι) ℂ) :
    (selectNonHermAfOp U_A).IsHermitian := by
  ext ⟨⟨a1, a2, a⟩, ⟨ah2, ah1, i⟩⟩ ⟨⟨b1, b2, b⟩, ⟨bh2, bh1, j⟩⟩
  simp only [selectNonHermAfOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  cases a1 <;> cases b1 <;> cases ah2 <;> cases bh2 <;> cases ah1 <;> cases bh1 <;>
    simp [eq_comm, apply_ite (starRingEnd ℂ)]

/-- `selectNonHermAfOp` is involutive whenever `U_A` is unitary. -/
theorem selectNonHermAfOp_mul_self {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_A : Matrix (α × ι) (α × ι) ℂ}
    (hUA : U_A ∈ Matrix.unitaryGroup (α × ι) ℂ) :
    selectNonHermAfOp U_A * selectNonHermAfOp U_A = 1 := by
  have hUU : U_A * U_Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUA
  have hUU' : U_Aᴴ * U_A = 1 := Matrix.mem_unitaryGroup_iff'.mp hUA
  ext ⟨⟨a1, a2, a⟩, ⟨ah2, ah1, i⟩⟩ ⟨⟨b1, b2, b⟩, ⟨bh2, bh1, j⟩⟩
  let d₀ : Bool × Bool × Bool × Bool := (a1, a2, !ah2, if a1 = false then ah1 else !ah1)
  rw [Matrix.mul_apply,
    sum_of_equiv_eq_single (equivNonHermAI α ι) d₀ _ (fun q hq ↦ by
      cases a1
      · have hne : ¬ ((false, a2, ah2) = (q.1.1, q.1.2.1, !q.2.1) ∧ ah1 = q.2.2.1) := by
          rintro ⟨h1, h2⟩; apply hq
          rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
          rcases Prod.mk.inj h1b with ⟨h1c, h1d⟩
          simp [equivNonHermAI, d₀, h1a.symm, h1c.symm, h1d, h2.symm]
        by_cases h1 : (false, a2, ah2) = (q.1.1, q.1.2.1, !q.2.1)
        · have h2 : (ah1, a, i) ≠ (q.2.2.1, q.1.2.2, q.2.2.2) := fun heq ↦
            hne ⟨h1, congrArg Prod.fst heq⟩
          simp only [selectNonHermAfOp, Matrix.of_apply, h1, h2, ↓reduceIte, zero_mul]
        · simp only [selectNonHermAfOp, Matrix.of_apply, h1, ↓reduceIte, zero_mul]
      · have hne : ¬ ((true, a2, ah2) = (q.1.1, q.1.2.1, !q.2.1) ∧ ah1 = !q.2.2.1) := by
          rintro ⟨h1, h2⟩; apply hq
          rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
          rcases Prod.mk.inj h1b with ⟨h1c, h1d⟩
          simp [equivNonHermAI, d₀, h1a.symm, h1c.symm, h1d, h2]
        by_cases h1 : (true, a2, ah2) = (q.1.1, q.1.2.1, !q.2.1)
        · have h2 : ah1 ≠ !q.2.2.1 := fun h2 ↦ hne ⟨h1, h2⟩
          simp only [selectNonHermAfOp, Matrix.of_apply, h1, h2, Bool.true_eq_false, ↓reduceIte,
            zero_mul]
        · simp only [selectNonHermAfOp, Matrix.of_apply, h1, ↓reduceIte, zero_mul])]
  simp only [equivNonHermAI, Equiv.coe_fn_symm_mk, d₀, selectNonHermAfOp, Matrix.of_apply,
    Matrix.one_apply, Bool.not_not]
  by_cases h : (a1, a2, ah2, ah1) = (b1, b2, bh2, bh1)
  · rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
    rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
    have hidx : ((a1, a2, a), (ah2, ah1, i)) = ((a1, a2, b), (ah2, ah1, j)) ↔
        (a, i) = (b, j) := by
      constructor
      · intro heq; exact Prod.ext (congrArg (fun x ↦ x.1.2.2) heq) (congrArg (fun x ↦ x.2.2.2) heq)
      · intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    simp only [hidx]
    cases a1
    · cases ah1
      · simp [Prod.mk.eta, Finset.sum_ite_eq']
      · simp [Prod.mk.eta, Finset.sum_ite_eq']
        split_ifs <;> norm_num
    · cases ah1
      · have h1 := congrFun (congrFun hUU (a, i)) (b, j)
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      · have h1 := congrFun (congrFun hUU' (a, i)) (b, j)
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  · have hne : ((a1, a2, a), (ah2, ah1, i)) ≠ ((b1, b2, b), (bh2, bh1, j)) := fun heq ↦
      h (by cases heq; rfl)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    cases a1
    · by_cases h1 : (false, a2, !ah2) = (b1, b2, !bh2)
      · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        have hbh : ah2 = bh2 := by cases ah2 <;> cases bh2 <;> simp_all
        subst hbh
        have hah : ah1 ≠ bh1 := fun hah ↦ h (by rw [hah])
        simp [hah]
      · simp [h1]
    · by_cases h1 : (true, a2, !ah2) = (b1, b2, !bh2)
      · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        have hbh : ah2 = bh2 := by cases ah2 <;> cases bh2 <;> simp_all
        subst hbh
        have hah : (!ah1) ≠ !bh1 := fun hah ↦ h (by cases ah1 <;> cases bh1 <;> simp_all)
        simp [hah]
      · simp [h1]

/-- Complete non-Hermitian block-encoding unitary (Appendix B.2, Fig. `fig:block2`, L965–990)
using ancillas `(a_1, a_2, a)` and enlarged system `(a_{h2}, a_{h1}, i)`, with state-preparation
unitary `I_{a_{h1}} ⊗ U_b` preparing `|0, b⟩`. -/
noncomputable def nonHermBlockEncoding {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (U_A : Matrix (α × ι) (α × ι) ℂ)
    (U_b : Matrix ι ι ℂ) (i₀ : ι) (f : ℝ) :
    Matrix ((Bool × Bool × α) × (Bool × Bool × ι))
      ((Bool × Bool × α) × (Bool × Bool × ι)) ℂ :=
  projBlockOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) (false, i₀) *
    ctrlRotOp f * selectNonHermAfOp U_A * ctrlRotOp f *
    projBlockOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) (false, i₀)

/-- `nonHermBlockEncoding` is Hermitian for arbitrary (non-Hermitian) `A`. -/
theorem nonHermBlockEncoding_isHermitian {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (U_A : Matrix (α × ι) (α × ι) ℂ)
    (U_b : Matrix ι ι ℂ) (i₀ : ι) (f : ℝ) :
    (nonHermBlockEncoding U_A U_b i₀ f).IsHermitian := by
  rw [nonHermBlockEncoding, Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_mul,
    (projBlockOp_isHermitian ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) (false, i₀)).eq,
    (ctrlRotOp_isHermitian f).eq, (selectNonHermAfOp_isHermitian U_A).eq, Matrix.mul_assoc]

/-- `nonHermBlockEncoding` is unitary whenever `U_A` and `U_b` are unitary. -/
theorem nonHermBlockEncoding_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {U_A : Matrix (α × ι) (α × ι) ℂ}
    (hUA : U_A ∈ Matrix.unitaryGroup (α × ι) ℂ)
    {U_b : Matrix ι ι ℂ} (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) (f : ℝ) :
    nonHermBlockEncoding U_A U_b i₀ f ∈
      Matrix.unitaryGroup ((Bool × Bool × α) × (Bool × Bool × ι)) ℂ := by
  have hUb2 : ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hUb,
      Matrix.one_kronecker_one]
  refine (nonHermBlockEncoding_isHermitian U_A U_b i₀ f).mem_unitaryGroup_of_mul_self ?_
  set P := projBlockOp (α := α) ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) (false, i₀)
  set R := ctrlRotOp (α := α) (ι := Bool × ι) f
  set S := selectNonHermAfOp U_A
  have hP : P * P = 1 := projBlockOp_mul_self hUb2 (false, i₀)
  have hR : R * R = 1 := ctrlRotOp_mul_self f
  have hS : S * S = 1 := selectNonHermAfOp_mul_self hUA
  calc
    (P * R * S * R * P) * (P * R * S * R * P)
      = P * R * S * R * (P * P) * R * S * R * P := by simp only [Matrix.mul_assoc]
    _ = P * R * S * (R * R) * S * R * P := by rw [hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = P * R * (S * S) * R * P := by rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = P * (R * R) * P := by rw [hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hR, Matrix.mul_one, hP]

/-- **Main Non-Hermitian Block Encoding Theorem** (Appendix B.2, L965–990): for an arbitrary
(not necessarily Hermitian) matrix `A` with unitary block encoding `U_A` (`blockProject U_A a₀ = A`)
and state-preparation unitary `U_b` (`U_b |i₀⟩ = |b⟩`), projecting `nonHermBlockEncoding` onto
`|0, 0, a₀⟩` yields `nonHermHamiltonian A b f / √(2 [(1 - f)² + f²])` exactly. -/
theorem blockProject_nonHermBlockEncoding {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {U_A : Matrix (α × ι) (α × ι) ℂ}
    (a₀ : α) (hUA_block : blockProject U_A a₀ = A)
    {U_b : Matrix ι ι ℂ} (hUb : U_b ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι)
    {b : EuclideanSpace ℂ ι} (hUb_ket : U_b *ᵥ (Cslib.Quantum.ket i₀).ofLp = b.ofLp)
    (f : ℝ) :
    blockProject (nonHermBlockEncoding U_A U_b i₀ f) (false, false, a₀) =
      ((blockEncodingPrefactor f : ℝ) : ℂ) • nonHermHamiltonian A b f := by
  have hUb2 : ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hUb,
      Matrix.one_kronecker_one]
  have hUb2_ket : ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) *ᵥ
      (Cslib.Quantum.ket (false, i₀)).ofLp = (zeroKetProd b).ofLp := by
    ext ⟨d, i⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Cslib.Quantum.ket_apply, zeroKetProd_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single false]
    · cases d
      · have h := congrFun hUb_ket i
        simpa [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply] using h
      · simp
    · intro e _ he; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [he]
    · intro h; exact absurd (Finset.mem_univ false) h
  have hUA_entry : ∀ i j, U_A (a₀, i) (a₀, j) = A i j := fun i j ↦
    congrFun (congrFun hUA_block i) j
  have hUAstar_entry : ∀ i j, U_Aᴴ (a₀, i) (a₀, j) = Aᴴ i j := fun i j ↦ by
    have h1 := congrFun (congrFun (blockProject_conjTranspose U_A a₀) i) j
    rw [hUA_block] at h1
    exact h1
  set L : Matrix ((Bool × Bool × α) × (Bool × Bool × ι))
      ((Bool × Bool × α) × (Bool × Bool × ι)) ℂ :=
    ctrlRotOp f * selectNonHermAfOp U_A
  set M : Matrix ((Bool × Bool × α) × (Bool × Bool × ι))
      ((Bool × Bool × α) × (Bool × Bool × ι)) ℂ :=
    L * ctrlRotOp f
  have hmid : ∀ b2 d2 ah2 bh2 : Bool, ∀ x y : Bool × ι,
      M ((false, b2, a₀), (ah2, x)) ((false, d2, a₀), (bh2, y)) =
      if b2 = d2 ∧ ah2 = !bh2 then
        ((blockEncodingPrefactor f : ℝ) : ℂ) * nonHermAf A f x y
      else 0 := by
    intro b2 d2 ah2 bh2 ⟨ah1, i⟩ ⟨bh1, j⟩
    dsimp only [M]
    rw [Matrix.mul_apply,
      sum_of_equiv_eq_single (equivA1 α (Bool × ι)) ((d2, a₀), (bh2, (bh1, j))) _ (fun q hq ↦ by
        simp only [equivA1, Equiv.coe_fn_mk] at hq
        simp only [ctrlRotOp, Matrix.of_apply, hq, ↓reduceIte, mul_zero])]
    have hleft : ∀ c1 : Bool,
        L ((false, b2, a₀), (ah2, ah1, i)) ((c1, d2, a₀), (bh2, bh1, j)) =
        if b2 = d2 ∧ ah2 = !bh2 then
          (if ah2 = false then rotMatrix f false c1
            else Cslib.Quantum.Gate.hadamardMatrix false c1) *
          (if c1 = false then
            if ah1 = bh1 ∧ i = j then (if ah1 = true then (-1 : ℂ) else 1) else 0
          else if ah1 = !bh1 then
            if ah1 = false then U_A (a₀, i) (a₀, j) else U_Aᴴ (a₀, i) (a₀, j)
          else 0)
        else 0 := by
      intro c1
      dsimp only [L]
      rw [Matrix.mul_apply,
        sum_of_equiv_eq_single (equivA1 α (Bool × ι)) ((b2, a₀), (ah2, (ah1, i))) _ (fun q hq ↦ by
          simp only [equivA1, Equiv.coe_fn_mk] at hq
          simp only [ctrlRotOp, Matrix.of_apply, hq.symm, ↓reduceIte, zero_mul])]
      rw [Finset.sum_eq_single c1]
      · simp only [equivA1, Equiv.coe_fn_symm_mk, ctrlRotOp, selectNonHermAfOp, Matrix.of_apply,
          ↓reduceIte, Prod.mk.injEq, true_and]
        by_cases hbd : b2 = d2 ∧ ah2 = !bh2 <;> simp [hbd]
      · intro e1 _ he1; simp [equivA1, selectNonHermAfOp, he1]
      · intro h; exact absurd (Finset.mem_univ c1) h
    simp only [equivA1, Equiv.coe_fn_symm_mk, hleft, ctrlRotOp, Matrix.of_apply, ↓reduceIte]
    by_cases hbd : b2 = d2 ∧ ah2 = !bh2
    · rcases hbd with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Fintype.sum_bool, hUA_entry, hUAstar_entry,
        nonHermAf_eq_blocks, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.one_apply, ketBraBit_apply, smul_eq_mul,
        Cslib.Quantum.Gate.hadamardMatrix, rotMatrix, Matrix.of_apply]
      cases bh2 <;> cases ah1 <;> cases bh1 <;>
        simp only [Bool.not_false, Bool.not_true, Bool.true_eq_false, Bool.false_eq_true,
          Bool.false_and, Bool.and_false, and_false, and_true, true_and, false_and, ↓reduceIte,
          zero_mul, mul_zero, add_zero, zero_add, one_mul, ← prefactor_eq_mul] <;>
        ((try split_ifs) <;> ring)
    · simp [hbd]
  have hsand := blockProject_sandwich hUb2 (false, i₀) hUb2_ket a₀ M
    (nonHermAf A f) ((blockEncodingPrefactor f : ℝ) : ℂ) hmid
  rw [nonHermBlockEncoding, nonHermHamiltonian_eq_blocks]
  have hassoc :
      projBlockOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) (false, i₀) *
        ctrlRotOp f * selectNonHermAfOp U_A * ctrlRotOp f *
        projBlockOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) (false, i₀) =
      projBlockOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) (false, i₀) * M *
        projBlockOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_b) (false, i₀) := by
    simp only [M, L, Matrix.mul_assoc]
  rw [hassoc, hsand]

/-- **Unconditional non-degenerate witness** for `blockProject_pdBlockEncoding`,
`pdWalkOperator_sq_mulVec_zeroEigenstate`, and `blockProject_nonHermBlockEncoding`:
instantiates a `2 × 2` positive-definite matrix `A = diag(1, 1/2)` with a non-trivial unitary
block encoding `U_A` on `Bool × Bool`, state-preparation unitary `U_b = σ_x` (`|b⟩ = |0⟩`),
zero-eigenstate `|v⟩ = |0, 0⟩` at `f = 1/2`, and a non-Hermitian `2 × 2` matrix
`B = [[0, -1], [1, 0]]`. -/
theorem blockEncoding_nondegenerate_witness :
    ∃ (A : Matrix Bool Bool ℂ) (U_A : Matrix (Bool × Bool) (Bool × Bool) ℂ)
      (U_b : Matrix Bool Bool ℂ) (b : EuclideanSpace ℂ Bool)
      (v : EuclideanSpace ℂ (Bool × Bool))
      (B : Matrix Bool Bool ℂ) (U_B : Matrix (Bool × Bool) (Bool × Bool) ℂ),
      A.IsHermitian ∧ A ≠ 1 ∧
      U_A ∈ Matrix.unitaryGroup (Bool × Bool) ℂ ∧ blockProject U_A false = A ∧
      U_b ∈ Matrix.unitaryGroup Bool ℂ ∧
      U_b *ᵥ (Cslib.Quantum.ket true).ofLp = b.ofLp ∧
      ‖v‖ = 1 ∧ pdHamiltonian A b (1 / 2) *ᵥ v.ofLp = 0 ∧
      ¬ B.IsHermitian ∧ U_B ∈ Matrix.unitaryGroup (Bool × Bool) ℂ ∧
      blockProject U_B false = B := by
  let A : Matrix Bool Bool ℂ :=
    Matrix.diagonal fun i ↦ if i = false then 1 else (1 / 2 : ℂ)
  let s3 : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  let U_A : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.of fun p q ↦
      if p.2 = q.2 then
        if p.2 = false then
          if p.1 = q.1 then (if p.1 = false then 1 else -1) else 0
        else
          match p.1, q.1 with
          | false, false => (1 / 2 : ℂ)
          | false, true => s3
          | true, false => s3
          | true, true => -(1 / 2 : ℂ)
      else 0
  let U_b : Matrix Bool Bool ℂ := Cslib.Quantum.pauliX
  let b : EuclideanSpace ℂ Bool := Cslib.Quantum.ket false
  let v : EuclideanSpace ℂ (Bool × Bool) := zeroKetProd b
  let B : Matrix Bool Bool ℂ :=
    Matrix.of fun i j ↦
      match i, j with
      | false, true => -1
      | true, false => 1
      | _, _ => 0
  let U_B : Matrix (Bool × Bool) (Bool × Bool) ℂ := (1 : Matrix Bool Bool ℂ) ⊗ₖ B
  have hs3_star : star s3 = s3 := Complex.conj_ofReal _
  have hs3_sq : s3 ^ 2 = (3 / 4 : ℂ) := by
    rw [show s3 = ((Real.sqrt 3 / 2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow]
    have hreal : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hreal]; norm_num
  have hB_unit : B ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_bool]
    cases i <;> cases j <;> simp
  refine ⟨A, U_A, U_b, b, v, B, U_B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    cases i <;> cases j <;> norm_num
  · intro h
    have h1 := congrFun (congrFun h true) true
    simp [A] at h1
  · rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨a1, i⟩ ⟨a2, j⟩
    simp only [U_A, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases a1 <;> cases a2 <;> cases i <;> cases j <;>
      simp only [hs3_star, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Prod.mk.injEq,
        and_true, and_false, star_zero, star_one, star_neg, star_div₀, star_ofNat,
        mul_zero, zero_mul, add_zero, zero_add] <;>
      ring_nf
    all_goals (simp only [hs3_sq]; ring)
  · ext i j
    simp only [blockProject_apply, U_A, A, Matrix.of_apply, Matrix.diagonal_apply]
    cases i <;> cases j <;> simp
  · exact Cslib.Quantum.pauliX_mem_unitaryGroup
  · ext i
    simp only [U_b, b, Cslib.Quantum.pauliX_mulVec, Cslib.Quantum.ket_apply]
    cases i <;> simp
  · rw [norm_zeroKetProd]; exact Cslib.Quantum.norm_ket false
  · ext ⟨ah, i⟩
    simp only [pdHamiltonian_eq_blocks, v, A, b, Matrix.add_mulVec, ketBraBit_kronecker_mulVec,
      zeroKetProd_apply, Pi.add_apply, Pi.zero_apply]
    cases ah
    · simp [Matrix.mulVec, dotProduct]
    · simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, projPerp_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Cslib.Quantum.ket_apply, Fintype.sum_bool, smul_eq_mul]
      cases i <;> simp
  · intro h
    have h1 := congrFun (congrFun h false) true
    simp [B, Matrix.conjTranspose_apply] at h1
    norm_num at h1
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hB_unit,
      Matrix.one_kronecker_one]
  · ext i j
    simp [U_B, blockProject_apply, Matrix.kroneckerMap_apply]

end Papers.arxiv_2312_07690
